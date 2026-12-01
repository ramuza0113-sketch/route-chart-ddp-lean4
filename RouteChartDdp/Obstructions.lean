module

public import RouteChartDdp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Algebraic and Parity Obstructions to Universal Route Charts (Theorem 2)

This module proves three foundational structural theorems explaining the exact algebraic
regimes in which full universality fails and controllable word-subset routing (`W_ctrl`)
or rank-one perturbation (`r ≠ 0`) becomes strictly necessary:

1. **Exact Determinant Characterization (`isControllableWord_iff_isUnit_det`)**:
   Over *every* commutative ring `R`, an all-active word `w` of length `s` is controllable
   if and only if `det (controllabilityMatrix ch w hw)` is a unit in `R`.
2. **Commutator Non-Abelianity Obstruction (`abelian_commutator_obstruction`)**:
   Over *every* nontrivial commutative ring `R` and in *every* fiber dimension `s ≥ 5`,
   if two paired unperturbed symbol pairs `(a, ai)` and `(b, bi)` commute (`A a * A b = A b * A a`),
   then for every tail `w_tail` of length `s - 5`, the cyclically reduced word
   `[a, b, ai, bi, a] ++ w_tail` has identical 1st and 5th controllability columns,
   hence `det = 0` and is **not controllable**.
3. **Characteristic-2 Zero-Sum Parity Obstruction (`char2_zero_sum_parity_obstruction`) &
   Order-4 Rank-One Quasi-Involution Witness (`rank1_quasi_involution_order_four_char2`)**.
-/

@[expose] public section

namespace RouteChartDdp

open Matrix

/-- Over every commutative ring `R`, `IsControllableWord ch w` for an all-active word `w`
    of length `s` holds **if and only if** `det (controllabilityMatrix ch w hw)` is a unit in `R`. -/
theorem isControllableWord_iff_isUnit_det {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) (hw : w.length = s)
    (hact : ∀ t ∈ w, ch.isActive t = true) :
    IsControllableWord ch w ↔ IsUnit (controllabilityMatrix ch w hw).det := by
  constructor
  · intro hc
    classical
    choose u hu_len hu_val using fun k : Fin s => hc (Pi.single k 1)
    let M := controllabilityMatrix ch w hw
    let N : Matrix (Fin s) (Fin s) R :=
      fun j k => (u k).get (j.cast (by rw [hu_len k, hw]))
    have hMN : M * N = 1 := by
      ext i k
      have hcol : (M *ᵥ fun j => N j k) = Pi.single k 1 := by
        rw [controllabilityMatrix_mulVec ch w hw hact (fun j => N j k)]
        have hlist : List.ofFn (fun j : Fin w.length => N (j.cast hw) k) = u k := by
          apply List.ext_get
          · simp [hu_len k]
          · intro n hn1 hn2
            simp [N]
        rw [hlist, hu_val k]
      have hi := congr_fun hcol i
      simpa [mul_apply, mulVec, dotProduct, one_apply, Pi.single_apply, eq_comm] using hi
    have hdet1 : M.det * N.det = 1 := by
      rw [← det_mul, hMN, det_one]
    exact ⟨⟨M.det, N.det, hdet1, by rw [mul_comm, hdet1]⟩, rfl⟩
  · exact isControllableWord_of_isUnit_det ch w hw hact

/-- Composition rule for `evalWalkLinear` along concatenated words. -/
lemma evalWalkLinear_append {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) :
    ∀ (w₁ w₂ : List S) (x : Fin s → R),
      evalWalkLinear ch (w₁ ++ w₂) x = evalWalkLinear ch w₂ (evalWalkLinear ch w₁ x)
  | [], _, _ => rfl
  | t :: ws, w₂, x => by
      simp only [List.cons_append, evalWalkLinear]
      exact evalWalkLinear_append ch ws w₂ (ch.A t *ᵥ x)

/-- Trivial commutator holonomy identity: if `A a` and `A b` commute with two-sided inverses
    `A ai` and `A bi`, then `evalWalkLinear ch [b, ai, bi, a] x = x` for every `x`. -/
lemma evalWalkLinear_commutator_eq_self {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (a ai b bi : S)
    (ha₁ : ch.A a * ch.A ai = 1) (hbi₁ : ch.A bi * ch.A b = 1) (hb₁ : ch.A b * ch.A bi = 1)
    (hcomm : ch.A a * ch.A b = ch.A b * ch.A a) (x : Fin s → R) :
    evalWalkLinear ch [b, ai, bi, a] x = x := by
  have hcomm_bi : ch.A bi * ch.A a = ch.A a * ch.A bi := by
    calc
      ch.A bi * ch.A a
        = ch.A bi * ch.A a * (ch.A b * ch.A bi) := by rw [hb₁, Matrix.mul_one]
      _ = ch.A bi * (ch.A a * ch.A b) * ch.A bi := by simp only [Matrix.mul_assoc]
      _ = ch.A bi * (ch.A b * ch.A a) * ch.A bi := by rw [hcomm]
      _ = (ch.A bi * ch.A b) * ch.A a * ch.A bi := by simp only [Matrix.mul_assoc]
      _ = ch.A a * ch.A bi := by rw [hbi₁, Matrix.one_mul]
  have hprod : ch.A a * (ch.A bi * (ch.A ai * ch.A b)) = 1 := by
    calc
      ch.A a * (ch.A bi * (ch.A ai * ch.A b))
        = (ch.A a * ch.A bi) * ch.A ai * ch.A b := by simp only [Matrix.mul_assoc]
      _ = (ch.A bi * ch.A a) * ch.A ai * ch.A b := by rw [hcomm_bi]
      _ = ch.A bi * (ch.A a * ch.A ai) * ch.A b := by simp only [Matrix.mul_assoc]
      _ = ch.A bi * ch.A b := by rw [ha₁, Matrix.mul_one]
      _ = 1 := hbi₁
  simp only [evalWalkLinear, mulVec_mulVec]
  rw [hprod, one_mulVec]

/-- Theorem 2.1 (Commutator Non-Abelianity Obstruction for All `s ≥ 5` over Any Nontrivial Ring):
    If paired unperturbed symbols `(a, ai)` and `(b, bi)` commute, then for every tail `w_tail`
    with `5 + w_tail.length = s`, the word `w = [a, b, ai, bi, a] ++ w_tail` has singular
    controllability matrix (`det = 0`) and is **not controllable** (`¬ IsControllableWord ch w`). -/
theorem abelian_commutator_obstruction {S R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (a ai b bi : S) (w_tail : List S)
    (hw : ([a, b, ai, bi, a] ++ w_tail).length = s)
    (hact : ∀ t ∈ ([a, b, ai, bi, a] ++ w_tail), ch.isActive t = true)
    (ha₁ : ch.A a * ch.A ai = 1) (hbi₁ : ch.A bi * ch.A b = 1) (hb₁ : ch.A b * ch.A bi = 1)
    (hcomm : ch.A a * ch.A b = ch.A b * ch.A a) :
    (controllabilityMatrix ch ([a, b, ai, bi, a] ++ w_tail) hw).det = 0 ∧
      ¬ IsControllableWord ch ([a, b, ai, bi, a] ++ w_tail) := by
  let w := [a, b, ai, bi, a] ++ w_tail
  have hs5 : 5 ≤ s := by
    have hlen : s = w_tail.length + 5 := by
      rw [← hw]
      simp
    omega
  let j₀ : Fin s := ⟨0, by omega⟩
  let j₄ : Fin s := ⟨4, by omega⟩
  have hj_ne : j₀ ≠ j₄ := by
    intro h
    have := congr_arg Fin.val h
    norm_num [j₀, j₄] at this
  have hcol_eq : ∀ i : Fin s,
      controllabilityMatrix ch w hw i j₀ = controllabilityMatrix ch w hw i j₄ := by
    intro i
    simp only [controllabilityMatrix]
    have hc0 : (wordColumns ch w).get (j₀.cast (by rw [wordColumns_length, hw])) =
        evalWalkLinear ch ([b, ai, bi, a] ++ w_tail) (ch.b a) := rfl
    have hc4 : (wordColumns ch w).get (j₄.cast (by rw [wordColumns_length, hw])) =
        evalWalkLinear ch w_tail (ch.b a) := rfl
    rw [hc0, hc4, evalWalkLinear_append, evalWalkLinear_commutator_eq_self ch a ai b bi ha₁ hbi₁ hb₁ hcomm]
  have hdet0 : (controllabilityMatrix ch w hw).det = 0 :=
    det_zero_of_column_eq hj_ne hcol_eq
  refine ⟨hdet0, ?_⟩
  rw [isControllableWord_iff_isUnit_det ch w hw hact, hdet0]
  exact not_isUnit_zero

/-- Linearity of `evalWalkLinear` with respect to addition. -/
lemma evalWalkLinear_add {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S) (x y : Fin s → R),
      evalWalkLinear ch w (x + y) = evalWalkLinear ch w x + evalWalkLinear ch w y
  | [], x, y => rfl
  | t :: ws, x, y => by
      simp only [evalWalkLinear, mulVec_add]
      exact evalWalkLinear_add ch ws (ch.A t *ᵥ x) (ch.A t *ᵥ y)

lemma evalWalkLinear_zero {S R : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) :
    ∀ (w : List S), evalWalkLinear ch w 0 = 0
  | [] => rfl
  | t :: ws => by
      simp only [evalWalkLinear, mulVec_zero]
      exact evalWalkLinear_zero ch ws

lemma evalWalkLinear_sum {S R ι : Type*} [CommRing R] {s : ℕ}
    (ch : GeneralizedRouteChart S R s) (w : List S) (I : Finset ι) (f : ι → (Fin s → R)) :
    evalWalkLinear ch w (∑ x ∈ I, f x) = ∑ x ∈ I, evalWalkLinear ch w (f x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [evalWalkLinear_zero]
  | insert a I ha ih =>
      rw [Finset.sum_insert ha, evalWalkLinear_add, ih, Finset.sum_insert ha]

/-- Additivity of `det (M.updateCol j ·)` over finite sums. -/
lemma det_updateCol_finset_sum {R ι : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) (j : Fin s) (I : Finset ι) (f : ι → (Fin s → R)) :
    (M.updateCol j (∑ x ∈ I, f x)).det = ∑ x ∈ I, (M.updateCol j (f x)).det := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact det_eq_zero_of_column_eq_zero j (fun i => by simp)
  | insert a I ha ih =>
      rw [Finset.sum_insert ha, det_updateCol_add, ih, Finset.sum_insert ha]

/-- Over `ZMod 2`, any unit equals `1`. -/
lemma zmod2_unit_eq_one : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide

/-- Theorem 2.2 (Even-Degree Zero-Sum Parity Obstruction over `𝔽₂` in Every Dimension `s ≥ 2`):
    Let `S = Fin (2 * (k + 1))` be any non-empty even-sized alphabet over `ZMod 2`, and let
    `ch` be an all-active symmetric route chart of dimension `s = m + 2` satisfying
    `∑ t : S, ch.b t = 0`. Then for **every** suffix `t₂ :: ws` of length `m + 1`,
    there exists a valid reduced first step `t₁ ≠ α.iota t₂` whose extension `t₁ :: t₂ :: ws`
    is **not controllable**! -/
theorem char2_zero_sum_parity_obstruction {k m : ℕ}
    (α : InvolutionAlphabet (Fin (2 * (k + 1))))
    (ch : GeneralizedRouteChart (Fin (2 * (k + 1))) (ZMod 2) (m + 2))
    (hact_all : ∀ t, ch.isActive t = true)
    (hsym : SymmetricChartData α ch)
    (hsum_zero : ∑ t : Fin (2 * (k + 1)), ch.b t = 0)
    (t₂ : Fin (2 * (k + 1))) (ws : List (Fin (2 * (k + 1)))) (hws : ws.length = m) :
    ∃ t₁ : Fin (2 * (k + 1)), t₁ ≠ α.iota t₂ ∧ ¬ IsControllableWord ch (t₁ :: t₂ :: ws) := by
  classical
  by_contra h_none
  have h_all : ∀ t₁ : Fin (2 * (k + 1)), t₁ ≠ α.iota t₂ →
      IsControllableWord ch (t₁ :: t₂ :: ws) :=
    fun t₁ ht₁ => Classical.not_not.mp fun hnc => h_none ⟨t₁, ht₁, hnc⟩
  have hlen : ∀ t : Fin (2 * (k + 1)), (t :: t₂ :: ws).length = m + 2 := by
    intro t; simp [hws]
  let M_base : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2) :=
    controllabilityMatrix ch (α.iota t₂ :: t₂ :: ws) (hlen (α.iota t₂))
  let u_col : Fin (2 * (k + 1)) → (Fin (m + 2) → ZMod 2) :=
    fun t => evalWalkLinear ch (t₂ :: ws) (ch.b t)
  have hM_eq : ∀ t : Fin (2 * (k + 1)),
      controllabilityMatrix ch (t :: t₂ :: ws) (hlen t) = M_base.updateCol 0 (u_col t) := by
    intro t
    ext i j
    refine Fin.cases ?_ ?_ j
    · simp only [updateCol_self]
      rfl
    · intro j'
      rw [updateCol_ne (Fin.succ_ne_zero j')]
      rfl
  -- 1. Sum of u_col over all t is 0!
  have hu_sum : ∑ t : Fin (2 * (k + 1)), u_col t = 0 := by
    dsimp [u_col]
    rw [← evalWalkLinear_sum ch (t₂ :: ws) Finset.univ ch.b, hsum_zero, evalWalkLinear_zero]
  -- 2. Sum of det(M_t) over all t is 0!
  have hdet_sum : ∑ t : Fin (2 * (k + 1)),
      (controllabilityMatrix ch (t :: t₂ :: ws) (hlen t)).det = 0 := by
    simp_rw [hM_eq]
    rw [← det_updateCol_finset_sum M_base 0 Finset.univ u_col, hu_sum]
    exact det_eq_zero_of_column_eq_zero 0 (fun i => by simp)
  -- 3. At t = α.iota t₂, column 0 and column 1 of M_base are equal by SymmetricChartData!
  have hdet_iota : (controllabilityMatrix ch (α.iota t₂ :: t₂ :: ws) (hlen (α.iota t₂))).det = 0 := by
    obtain ⟨u_unit, _, hb_sym, _⟩ := hsym.active_symm (α.iota t₂) (hact_all _)
    rw [α.involutive t₂, zmod2_unit_eq_one u_unit, one_smul] at hb_sym
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by
      intro h
      have := congr_arg Fin.val h
      simp at this
    apply det_zero_of_column_eq h01
    intro i
    have hc0 : controllabilityMatrix ch (α.iota t₂ :: t₂ :: ws) (hlen (α.iota t₂)) i 0 =
        evalWalkLinear ch ws (ch.A t₂ *ᵥ ch.b (α.iota t₂)) i := rfl
    have hc1 : controllabilityMatrix ch (α.iota t₂ :: t₂ :: ws) (hlen (α.iota t₂)) i 1 =
        evalWalkLinear ch ws (ch.b t₂) i := rfl
    rw [hc0, hc1, hb_sym]
  -- 4. For every t ≠ α.iota t₂, `h_all` gives IsUnit det, so det = 1 in ZMod 2!
  have hdet_one : ∀ t : Fin (2 * (k + 1)), t ≠ α.iota t₂ →
      (controllabilityMatrix ch (t :: t₂ :: ws) (hlen t)).det = 1 := by
    intro t ht
    have hc := h_all t ht
    rw [isControllableWord_iff_isUnit_det ch _ (hlen t) (fun x _ => hact_all x)] at hc
    rcases hc with ⟨u, hu⟩
    rw [← hu]
    exact zmod2_unit_eq_one u
  -- 5. Evaluate the sum over Finset.univ = insert (α.iota t₂) (Finset.univ.erase (α.iota t₂)):
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun t => (controllabilityMatrix ch (t :: t₂ :: ws) (hlen t)).det) (Finset.mem_univ (α.iota t₂))
  rw [hdet_iota, zero_add] at hsplit
  have herase_val : ∑ x ∈ Finset.univ.erase (α.iota t₂),
      (controllabilityMatrix ch (x :: t₂ :: ws) (hlen x)).det =
      ∑ _x ∈ Finset.univ.erase (α.iota t₂), (1 : ZMod 2) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    exact hdet_one x (Finset.ne_of_mem_erase hx)
  rw [herase_val, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin] at hsplit
  have hcard : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hcard, hdet_sum] at hsplit
  have h2zero : (2 : ZMod 2) = 0 := rfl
  have hmod2 : ((2 * k + 1 : ℕ) • (1 : ZMod 2)) = 1 := by
    simp [nsmul_eq_mul, h2zero]
  rw [hmod2] at hsplit
  exact zero_ne_one hsplit.symm

/-- Explicit order-4 rank-one quasi-involution over `𝔽₂³` (`s = 3`). -/
def witnessA_char2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 1, 1; 0, 0, 1]

def witnessB_char2 : Fin 3 → ZMod 2 := ![1, 0, 0]
def witnessR_char2 : Fin 3 → ZMod 2 := ![0, 0, 1]

theorem rank1_quasi_involution_order_four_char2 :
    witnessA_char2 *ᵥ witnessB_char2 = witnessB_char2 ∧
    witnessA_char2 * witnessA_char2 = 1 + vecMulVec witnessB_char2 witnessR_char2 ∧
    witnessA_char2 * witnessA_char2 ≠ 1 ∧
    witnessA_char2 ^ 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end RouteChartDdp
