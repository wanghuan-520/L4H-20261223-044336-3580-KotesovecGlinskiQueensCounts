# Gliński queen counts, side 13 and side 14 certificates

The attached Lean files prove three statements against the admitted count definition of Lean4Human L4H-20261223-044336-3580-KotesovecGlinskiQueensCounts.

- `QueenWitnesses.lower13 : 332 ≤ glinskiCount 13`
- `QueenWitnesses.lower14 : 1596 ≤ glinskiCount 14`
- `QueenWitnesses.count_even (hn : 2 ≤ n) : Even (glinskiCount n)`

The frozen `Target.lean` has SHA-256 `05f1d492d454fb2c1c060993069248759be28f5a803cf094e9578bbe79709643`. It comes from admitted baseline `c1b465802723db7526e524bb6d0a82a42dce8e3e`. The addition certifies lower bounds at sides 13 and 14. Exhaustiveness of the enumerated witnesses is a separate question.

## Replay

Supply Lean 4.35.0 and `leanchecker` on PATH, and set LEAN_PATH to the prepared search path of mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. For example, use the registered topic's prepared `lean/environment` build with `lake env printenv LEAN_PATH`. Extract the package and run `bash check.sh` from the extracted directory. It verifies the source digests, compiles at trust zero with warnings as errors, and replays all proof modules. The attached logs record strict compilation of every data module and replay of the top-level lower-bound and parity modules. The separate side-14 data-module replay was interrupted while running as a parallel batch. The source replay script checks individual witness modules sequentially.

The program that found the placements is independent of the certificates and is unnecessary for replay.

## Credit

Vaclav Kotesovec recorded the counts and examples in [OEIS A309746](https://oeis.org/A309746). The witness generator adapts chronoai-shining's independently reported [exact-cover enumeration in issue #2](https://github.com/lean4human/L4H-20261223-044336-3580-KotesovecGlinskiQueensCounts/issues/2) to emit each solution. AlyciaBHZ's [side-12 certificate](https://github.com/lean4human/L4H-20261223-044336-3580-KotesovecGlinskiQueensCounts/issues/3#issuecomment-8038405644) supplied the decoding/re-encoding idea, and their [side-10 count](https://github.com/lean4human/L4H-20261223-044336-3580-KotesovecGlinskiQueensCounts/issues/3#issuecomment-8026220153) used reflection to pair placements. Codex (GPT-6) checked the new witnesses, formalized the fixed-point-free pairing on the odd first-coordinate line and wrote the two new lower-bound checks.

## Side 15 lower bound

`QueenWitnesses.lower15 : 6972 ≤ glinskiCount 15` checks 3,486 boards and their reflected partners. The side-15 validator uses bitsets to test the six coordinate projections, and the proof connects those tests to the same frozen rule. All 55 blocks compiled at trust zero and the main module passed `leanchecker`. The source and recorded checks are `Rows15.lean` and `side15-strict-build.log`. With the same Lean environment, run `bash check-side15.sh`.
