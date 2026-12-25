"""Recover the exact publicly credited prerequisites before checking the certificate."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.request import Request, urlopen

TOPIC = "lean4human/L4H-20261223-044336-3580-KotesovecGlinskiQueensCounts"
FENCE = re.compile(
    r"(?:\*\*|`)([A-Za-z0-9]+\.(?:lean|py))(?:\*\*|`)[^\n]*\n"
    r"(?:\s*\n)*`{3}(?:lean|python|py)?\s*\n([\s\S]*?)`{3}"
)
TARGET_DIGEST = "05f1d492d454fb2c1c060993069248759be28f5a803cf094e9578bbe79709643"


def digest(data):
    return sha256(data).hexdigest()


def fetch_comment(comment):
    endpoint = f"https://api.github.com/repos/{TOPIC}/issues/comments/{comment}"
    request = Request(endpoint, headers={"Accept": "application/vnd.github+json"})
    with urlopen(request, timeout=20) as reply:
        payload = json.load(reply)
    if payload.get("id") != comment:
        raise ValueError(f"Unexpected GitHub comment ID for {comment}")
    return payload


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--comments-json", type=Path)
    parser.add_argument("--target", type=Path, default=Path("../../lean/targets/proposition/Target.lean"))
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    manifest = json.loads((directory / "Prerequisites.json").read_text())
    if args.comments_json:
        comments = {row["id"]: row for row in json.loads(args.comments_json.read_text())}
    else:
        comments = {number: fetch_comment(number) for number in
                    sorted({item["comment"] for item in manifest.values()})}

    materials = {"Target.lean": args.target.read_bytes()}
    if digest(materials["Target.lean"]) != TARGET_DIGEST:
        raise ValueError("The target bytes differ from the frozen baseline.")
    for name, entry in manifest.items():
        contents = dict(FENCE.findall(comments[entry["comment"]]["body"]))
        raw = contents[name].encode()
        if digest(raw) != entry["original"]:
            raise ValueError(f"The credited source changed: {name}")
        if name == "tree12.py":
            raw = raw.replace(b"b.bit_count()", b'bin(b).count("1")')
            raw = raw.replace(b"(a&lines[j]).bit_count()", b'bin(a&lines[j]).count("1")')
        if digest(raw) != entry["replay"]:
            raise ValueError(f"Replay bytes differ for {name}")
        materials[name] = raw
    for name, raw in materials.items():
        (directory / name).write_bytes(raw)
    print(f"Verified {len(materials)} restored source files.")


if __name__ == "__main__":
    main()
