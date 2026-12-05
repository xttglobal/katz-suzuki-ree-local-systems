# Supplements to Katz’s Suzuki and Ree local systems

- [A. The fourth moment at 32](A-suzuki-32.md)
- [B. A lower bound for the fourth moment at 128](B-suzuki-128.md)
- [C. Stable reduction of the Suzuki-shaped Witt curves](C-suzuki-stable-reduction.md) and [exact centers and scalar phases](C1-suzuki-centers.md)
- [D. Ree critical centers and their complete scalar characters](D-ree-centers.md)
- [E. The sign of Gross’s coordinate in the Ree comparison](E-ree-marked-coordinate.md)

The notes cite Katz, Gross, Alpöge–Katz–Navarro–O’Brien–Tiep and the sources for the geometry where their results enter. The results, source code and field specifications for the two moment calculations are in the directories `results`, `src` and `data`. The scripts use this `supplements` directory as their working directory. For the producer commands in A and B, first run `mkdir -p work/tmp work/sage-cache`.

To verify the saturation weights, direct-check entries and both exclusion inequalities at 128 from the supplied tables, run `python3 src/suzuki_uniform_partial_audit_finalize.py`. It needs only the Python standard library. The audit programs of A and B also record the SHA-256 of the published paper. For those programs place the [authors’ copy of the 2024 paper](https://web.math.princeton.edu/~nmk/suz.pdf) at `sources/exponential_sums/suzuki_witt_2024.pdf`. The reference digest is `0948e808ca5d3a8bcb53041e7e5f8e4c508de976a8635c5ea1f7ccddfaa619d3`.

Two sources are not run by the commands in A and B. `src/audit_witt_airy.py` supplies the field and Witt-trace classes imported by `src/audit_suzuki32_moment.py`; its own `main` is a degree-18 Sz(8) control whose input tables are not included. `src/suzuki_uniform_partial_audit_multiply.cpp` checks the Sz(128) producer's field multiplication on all 35 × 35 pairs of basis elements against an independent shift-and-add multiplication; its SHA-256 is recorded in `results/suzuki_uniform_partial_audit_final.json`.

Two independent checks for the Ree family, not part of any proof. `python3 src/check_ree_f729_remark.py` recomputes the remark on `F_{27^2}` in §2 for both nontrivial characters of `F_3`: at `t = 1` the normalized trace is 1 and the fibre expression is 7; the trace frequencies are 280, 225, 196, 28 for −1, 0, 1, 3, with 499 pointwise failures of the fibre formula. `gap -q src/ward_ree27_ctbllib.g` reads the character table of `2G2(27)` from GAP's CTblLib and prints the values of its unique irreducible of degree 703, `{−26, −1, 0, 1, 3, 703}`, as in Ward's table (hypothesis P1).
