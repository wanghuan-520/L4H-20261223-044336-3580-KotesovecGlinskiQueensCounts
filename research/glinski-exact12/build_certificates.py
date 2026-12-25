"""Strictly compile independent groups; keep completed modules across interruptions."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from time import monotonic


def build_group(list_path):
    modules = Path(list_path).read_text().splitlines()
    logs = Path("check-logs")
    logs.mkdir(exist_ok=True)
    start = monotonic()
    for index, module in enumerate(modules, 1):
        source = Path(module + ".lean")
        compiled = Path(module + ".olean")
        if compiled.is_file() and compiled.stat().st_mtime >= source.stat().st_mtime:
            continue
        with (logs / (module + ".log")).open("wb") as log:
            result = subprocess.run(
                ["lean", "--trust=0", "-M", "4500", "-j", "1",
                 "-DwarningAsError=true", "-o", str(compiled), str(source)],
                stdout=log, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise RuntimeError(f"{module} failed; see {logs / (module + '.log')}")
        print(f"{list_path}: {index}/{len(modules)} {module} "
              f"({monotonic()-start:.1f} s for this group)", flush=True)
    return list_path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("groups", nargs="+")
    options = parser.parse_args()
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:
        for completed in pool.map(build_group, options.groups):
            print(f"Completed {completed}", flush=True)


if __name__ == "__main__":
    main()
