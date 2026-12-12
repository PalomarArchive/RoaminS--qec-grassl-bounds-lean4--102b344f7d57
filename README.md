# Formal Lean 4 Upper Bounds for Binary Quantum Stabilizer Codes ($n \le 256$)

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization by **Romain Kocupyr**, accompanying [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) and certifying **1,355 tightened upper bounds** for general (including **degenerate**) binary quantum stabilizer codes $[[n, k, d]]_2$ up to $n = 256$ qubits, relative to Markus Grassl's public binary QECC table ([`codetables.de`](https://www.codetables.de/), snapshot 2026-12-12).

## Summary of Certified Results

- **146 comparator-checked theorems** in [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean):
  - `QEC.macWilliams`: exact binary quantum MacWilliams identity for any isotropic Pauli subgroup $S \subseteq \mathbb{F}_2^{2n}$.
  - `QEC.rains`: exact Rains quantum shadow enumerator non-negativity for any isotropic Pauli subgroup $S$.
  - `QEC.not_code_of_next_n`, `QEC.not_code_of_le_d`: length and distance propagation valid for all (including degenerate) stabilizer codes.
  - `QEC.no101_5_34`, `QEC.no107_5_36`, `QEC.no107_6_36`, `QEC.no109_6_37`, `QEC.no110_6_37`, `QEC.no115_6_39`, plus `QEC.no_batch_001` .. `QEC.no_batch_136`: explicit `¬ IsStabilizerCode n k (d_new + 1)` exclusions covering **1,355 distinct cells** across 154 lengths (`deliverable/grassl_updates_v2.csv`).
- **Highlights vs `codetables.de` (2026-12-12 snapshot, cumulative upper-bound reduction: `3,366`):**
  - `[[251, 19, d]]`: `44–85` → **`44–78`** (−7)
  - `[[256, 20, d]]`: `45–86` → **`45–80`** (−6)
  - `[[109, 6, d]]`: `22–37` → **`22–35`** (−2)
  - `[[115, 6, d]]`: `22–39` → **`22–37`** (−2)
  - Direct formal proofs resolving 4 table monotonicity anomalies (`[[68, 16]]`, `[[96, 50]]`, `[[113, 73]]`, `[[252, 216]]`).

### Definition & Honest Scope

In [`Challenge.lean`](Challenge.lean), `IsStabilizerCode n k d` requires an isotropic subgroup $S \subseteq \mathbb{F}_2^{2n}$ of cardinality $2^{n-k}$ such that `∀ e ∈ centralizer S, pauliWeight e < d → e ∈ S`. This strictly includes **all degenerate binary stabilizer codes** (no purity restriction). Improvements are measured against the 2026-12-12 `codetables.de` snapshot; no interval is closed (lower bounds are cited from `codetables.de`), and no exhaustive bibliographic priority is claimed over results not yet merged into `codetables.de`.

## Independent Verification

Pinned environment in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json):
- Lean **`v4.36.0`** (`leanprover/lean4:v4.36.0`, full `module` system across all 12 `.lean` files)
- Mathlib **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
python3 -B deliverable/verify_v2.py
```

- **`Challenge.lean`** (202 lines, 53.7 KiB): intentionally contains **146 deliberate `sorry` placeholders** as the Palomar audit surface.
- **`Solution.lean`, `QuantumCodes.lean`, `QuantumCodes/*.lean`**: **0 `sorry`**, **0 custom axioms**, all **146/146** declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, accepted by `lake comparator --config comparator.json` (pre-checked on Colab without `bwrap` via `--inadvisably-no-sandbox`; full Bubblewrap-sandboxed verification is performed by Palomar's CI).
- **`deliverable/verify_v2.py`**: independently verifies all **399 integer dual certificates** across **80,914 weight inequalities**, rejects **1,995/1,995 mutations**, and checks all **1,355** CSV rows in [`deliverable/grassl_updates_v2.csv`](deliverable/grassl_updates_v2.csv).

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
