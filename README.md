# `route-chart-ddp-lean4`

Pure-kernel `Lean 4` (`v4.35.0` + `Mathlib v4.35.0`) formalization and standalone CPU/C++ all-pairs BFS verification suite accompanying:

> **Generalized Route-Chart Lifts, Algebraic Universality Obstructions, and Infinite Families for the Degree--Diameter Problem**  
> Katsutoshi Hashimoto (Independent Researcher, Kyoto, Japan; ORCID `0009-0009-8292-5085`)  
> - **Preprint DOI (Zenodo)**: [`10.5281/zenodo.24732729`](https://doi.org/10.5281/zenodo.24732729)  
> - **Lean 4 Software & Certificate Archive DOI (Zenodo)**: [`10.5281/zenodo.24732795`](https://doi.org/10.5281/zenodo.24732795) (Concept DOI: [`10.5281/zenodo.24732794`](https://doi.org/10.5281/zenodo.24732794))

---

## 1. Five New World-Record Lower Bounds on $N(\Delta, D)$ (as of December 2026)

Every graph below is strictly $\Delta$-regular, simple, and undirected, and improves upon both published literature and the live December 2026 online tables of Comellas and `Leaps in Bounds` (verified across all $|V(G)|^2$ ordered vertex pairs via 64-source bitwise C++ BFS — $385{,}064{,}499{,}412$ pairs total):

| $\Delta$ | $D$ | Prior Literature | Live Nov./Dec. 2026 | **New Order** | Gain vs. Live | Construction Regime |
| :---: | :---: | ---: | ---: | ---: | ---: | :--- |
| **20** | **3** | $2{,}394$ (PolarStar '24) | $2{,}796$ (Rajiv Oct '26) | **$2{,}816$** | $+20$ ($+0.72\%$) | Odd-$\rho = 5$ rank-1 universal $\mathbb{F}_4^3$ chart + $C_{44}$ |
| **16** | **5** | $147{,}456$ (Mizuno '26) | $159{,}744$ (Yugeswardeenoo Nov '26) | **$172{,}032$** | $+12{,}288$ ($+7.69\%$) | Universal $\mathbb{F}_4^5$ chart + multibase $C_{168}$ |
| **17** | **5** | $133{,}144$ (Wiki) | $167{,}680$ (Badaoui--Vaughan Nov '26) | **$172{,}032$** | $+4{,}352$ ($+2.60\%$) | Strictly $17$-regular passive Klein $1$-factor lift of $(16, 5)$ |
| **18** | **5** | $171{,}828$ (Loz--PV '10) | $197{,}316$ (Rajiv Sep '26) | **$204{,}120$** | $+6{,}804$ ($+3.45\%$) | Non-universal $\rho = 6 > q + 1 = 4$ $\mathcal{W}_{\mathrm{ctrl}}$ ($2{,}978/3{,}750$) + $\mathrm{PSL}_2(7) \times \mathbb{Z}_5$ |
| **20** | **5** | $281{,}820$ (Loz--PV '10) | $450{,}000$ (Rajiv Aug '26) | **$525{,}000$** | $+75{,}000$ ($+16.67\%$) | Universal $\mathbb{F}_5^5$ chart + multibase $C_{168}$ |

---

## 2. Pure-Kernel `Lean 4` Module Overview (15 Audited Declarations)

| Module | Contents |
| :--- | :--- |
| `RouteChartDdp/Basic.lean` | **Proposition 2.3 & Theorem 2.5**: Looplessness (`liftAdj_irrefl`), port injectivity and exact degree (`evalPort_injective`), sufficiency over any `CommRing R` (`liftAdj_symm`), exact necessity (`rank_one_perturbation_of_line_bundle_symm`) and controller-level `iff` (`liftAdj_symm_iff_symmetricChartData`) over any `Field K`, controllable word-subset diameter bound (`diameter_le_of_controllable_subset`), and controllability matrix criterion (`isControllableWord_of_isUnit_det`). |
| `RouteChartDdp/Obstructions.lean` | **Proposition 2.7 & Theorem 3.1**: Exact `iff` unit-determinant criterion over `CommRing R` (`isControllableWord_iff_isUnit_det`), commutator non-abelianity obstruction (`abelian_commutator_obstruction`), characteristic-2 even-degree zero-sum parity obstruction (`char2_zero_sum_parity_obstruction`), and explicit order-4 rank-one quasi-involution over `ZMod 2` (`rank1_quasi_involution_order_four_char2`). |
| `RouteChartDdp/InfiniteFamilies.lean` | **Theorem 4.1**: Functorial base-change under `R ->+* R'` (`mapChart_symmetric`, `controllabilityMatrix_mapChart`), integral route-chart reduction modulo `m` (`int_chart_controllable_zmod`), and direct-product / Chinese Remainder controllability (`prodChart_controllable`). |
| `RouteChartDdp/CayleySemidirect.lean` | **Theorem 5.1**: Explicit semidirect group structure `SemidirectVec R s Gamma Phi` and graph isomorphism onto the right Cayley graph `Cay(R^s |x_Phi Gamma, S_tilde)` (`cayley_semidirect_isomorphism`) for any group homomorphism `Phi : Gamma ->* GL_s(R)`. |
| `RouteChartDdp/Certificates.lean` | **Theorem 4.2**: Pure-kernel (`decide`, without `native_decide`) verification of the explicit signed-permutation hyperoctahedral chart `int_B4_rho3_D4` (`|det M_w| | 32` across all 24 reduced words, `chartIntB4Rho3_zmod_universal`) and unconditional infinite family of diameter-4 graphs over `ZMod m` for all odd integers `m` (`infinite_family_odd_moduli_diameter_four`). |

---

## 3. Build, Axiom Audit & Standalone All-Pairs BFS Verification

### `Lean 4` Formal Proof Build & Axiom Check
```bash
lake build
lake env lean scripts/verify_axioms.lean
```
All 15 audited declarations compile with `0 sorry`, `0 native_decide` (`0 Lean.ofReduceBool`), `0` compiler warnings, and depend solely on `[propext, Classical.choice, Quot.sound]`.

### Standalone CPU Verification of All Finite Certificates (`artifacts/`)
```bash
python artifacts/verify_all_final_records.py
```
Compiles `artifacts/bfs_verify.cpp` (`cl` or `g++ -O3 -fopenmp`), verifies all 5 integral hyperoctahedral universal charts over $\mathbb{Z}$, and runs explicit 64-source bitwise BFS across all $n^2$ vertex pairs of all 5 world-record graphs and 3 $\mathcal{W}_{\mathrm{ctrl}}$ witnesses ($385{,}064{,}499{,}412$ pairs total, ~90s on an 8-core CPU with 0% GPU).
