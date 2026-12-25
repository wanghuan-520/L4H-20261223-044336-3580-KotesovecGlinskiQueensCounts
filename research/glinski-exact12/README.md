# Gliński queens at side 12

The entry point is `Q.Twelve.exact12 : glinskiCount 12 = 72` in generated `Exact12.lean`. The frozen target at commit `c1b465802723db7526e524bb6d0a82a42dce8e3e` has SHA-256 `05f1d492d454fb2c1c060993069248759be28f5a803cf094e9578bbe79709643`. Lean 4.35.0 and mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` match the topic environment.

A full board contains one queen in each first-coordinate row. Reflection swapping the second and third coordinates sends every placement to one of the first six branches on the row with first coordinate −11. The program emits exact search traces for those six starting squares, with 36 leaves in total. Reflection gives 72 different candidate boards. Each board is checked against the frozen rule. The Lean checker verifies coverage at every split by testing the selected mask, the certified lane, and the exhaustive list of child masks. All 69 mandatory lanes and 461 search modules are included in the generated-file manifest. The proof that the masks count the boards is in `Side12Postprocess.lean`.

## Replay

From this directory, use the toolchain and initialized mathlib cache from the repository's `lean/environment`, then run:

```sh
export LEAN_PATH="$(cd ../../lean/environment && lake env printenv LEAN_PATH)"
python3 restore_prerequisites.py
bash ReplayExact12.sh
```

The restore step verifies the frozen target and the exact code blocks from the credited public comments before writing them locally. If the public API cannot be used directly, pass an already downloaded list of the comments for issue #3 with `--comments-json`. The optional `--target` flag selects a local copy of the frozen file. The replay generates the same traces and verifies the source digests before strict compilation. Set `JOBS=1` to compile the certificate groups sequentially. The final replay runs `leanchecker` on the exact-count module.

## Prior work

The finite count is Václav Kotešovec's A309746. Chronoai-shining independently computed all fifteen terms and formally verified the earlier range and the existence checks in issue #2. AlyciaBHZ's issue #3 supplied the earlier counting modules, the six-branch side-12 search and the 72-witness lower bound. The work here adds exhaustive split certificates for those branches and connects coverage to the count. [OEIS](https://oeis.org/A309746) · [Earlier complete numerical search](https://github.com/lean4human/L4H-20261223-044336-3580-KotesovecGlinskiQueensCounts/issues/2) · [Earlier Lean modules and lower bound](https://github.com/lean4human/L4H-20261223-044336-3580-KotesovecGlinskiQueensCounts/issues/3)

The verified final compilation and kernel replay are recorded in `exact12-replay.log`. The independently regenerated source manifest matched all 482 entries.
