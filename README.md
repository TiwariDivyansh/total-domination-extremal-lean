# An exact finite-order repair of a total domination conjecture

**Proof and reproducibility source — 27 December 2026.** This repository accompanies a manuscript in preparation for preprint deposit; it does not represent journal acceptance or human peer review. The human contributor is Divyansh Tiwari (ORCID [0009-0001-1828-7762](https://orcid.org/0009-0001-1828-7762)), an IIT Madras BS student pursuing independent research.

## Statement

For connected finite simple undirected graphs of girth at least five, write b(G) for the mean distance from all minimum-degree vertices and t(G) for the minimum total domination number. The exact maximum of b(G)-t(G) is given, for every even n >= 42 and odd n >= 59, by

- U(n) - 1 - (1 + rho^2/2)/(n-1) for even n;
- U(n) - 5/4 - (17/8 + rho^2/2)/(n-1) for odd n,

where U(n)=(n-2)^2/(8(n-1)), and rho is the distance from n/2 (even) or (n+1)/2 (odd) to the integers congruent to 3 modulo 4. The upper bound also covers trees; equality is attained by cyclic graphs of girth five with a unique leaf. These order thresholds are sufficient and are not claimed minimal. The original conjecture, its disproof, and the earlier pendant-tail amplification mechanism are credited in the companion manuscript; the contribution studied here is the exact finite-order maximum.

## Verify the formal proof

Install Lean 4.19.0 ([official installation instructions](https://lean-lang.org/install/)). No mathlib or other proof dependencies are used. With elan, the root `lean-toolchain` pins the version. From the repository root:

```bash
cd lean
set -o pipefail
bash verify.sh 2>&1 | tee rebuilt.log
python3 check_proof_log.py rebuilt.log
```

Set `LEAN` to an absolute path to the Lean 4.19.0 binary if necessary. The script compiles 48 modules in dependency order to a new temporary directory, deleting the generated files afterwards. Python 3 is used only for validating the log. `lean/lean_verification_results.txt` records the fresh build and `lean/axiom_audit.txt` records its audit. The 323 printed theorem reports have only the permitted ordinary Lean logical dependencies (`propext`, `Classical.choice`, `Quot.sound`, or none); the main theorem has no unfinished proof dependencies. There are nonfatal unused-variable and one deprecated-lemma warning in the log. The result is certified within the supplied formal definitions.

The endpoint is `TotalDomination.sharp_extremal_theorem`, in [lean/SharpTheorem.lean](lean/SharpTheorem.lean). [THEOREM_MAP.md](THEOREM_MAP.md) explains how the main theorem and the manuscript correspond. No third-party formal-verification service registration or certificate is claimed.

## Computational checks (optional)

The separate `experiments/` directory contains the original Python/C++ tests and their saved outputs. They corroborate the result rather than replace the formal proof.

From the repository root, create an isolated virtual environment with Python 3 and install NumPy, SciPy and SymPy (the standard-library-only Lean proof does not require these packages). Then:
```bash
cd experiments
python verify_final.py
python classification_witnesses.py
python stress.py
python new_witness.py
python astra_bounded_audit.py
python check_arithmetic.py
g++ -O3 -std=c++17 exhaustive.cpp -o exhaustive
./exhaustive 8
```
The last command requires a C++17 compiler. Some commands may take time and replace their corresponding output files. The `lean/threshold_scan.py` script reproduces exact numerical parameter screening; `lean/generate_threshold_arithmetic.py` regenerates one Lean source file and is not required for replay.

## Contributions and limitations

Divyansh Tiwari initiated and directed the project, requested verification and participated in guided review of the mathematical ideas. Research exploration, mathematical proofs, formalization, experiments and drafting were conducted predominantly with OpenAI ChatGPT (GPT-6.2 and GPT-6.3 Astra, December 2026). Independent human proof review and conventional journal authorship eligibility have not been established. The earlier separate model audit is not human peer review. The literature search did not identify a matching exact theorem, but cannot guarantee absolute priority.

The proof code and supplementary files are distributed under the [MIT License](LICENSE). The SHA-256 manifest identifies the exact release files; verify it before making any changes or releasing a new snapshot.
