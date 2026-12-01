module

public import RouteChartDdp.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Cayley Semidirect Realization of Generalized Route-Chart Lifts (Theorem 5.1)

Whenever the controller `C` is a right Cayley graph `Cay(Γ, S)` of an arbitrary group `Γ`
and there is a group homomorphism `Φ : Γ →* GL_s(R)` (**not** assumed injective, thereby
covering direct-product controllers `Γ = Q × H → Q ≤ GL_s(R)`) such that
`ch.A t = (Φ (gen t)⁻¹).val`, the explicit map
  `psi (g, x) = ((Φ g).val *ᵥ x, g)`
is a graph isomorphism from the route-chart lift `G` onto the right Cayley graph
`Cay(R^s ⋊_Φ Γ, S_tilde)` of the semidirect product `R^s ⋊_Φ Γ`.
-/

@[expose] public section

namespace RouteChartDdp

open Matrix

/-- The semidirect product `R^s ⋊_Φ Γ` modeled on `(Fin s → R) × Γ` with group law
    `(v, g) * (w, h) = (v + (Φ g) *ᵥ w, g * h)`. -/
structure SemidirectVec (R : Type*) [CommRing R] (s : ℕ) (Γ : Type*) [Group Γ]
    (Φ : Γ →* Matrix.GeneralLinearGroup (Fin s) R) where
  vec : Fin s → R
  grp : Γ

namespace SemidirectVec

variable {R : Type*} [CommRing R] {s : ℕ} {Γ : Type*} [Group Γ]
variable {Φ : Γ →* Matrix.GeneralLinearGroup (Fin s) R}

@[ext]
lemma ext {x y : SemidirectVec R s Γ Φ} (hv : x.vec = y.vec) (hg : x.grp = y.grp) : x = y := by
  cases x; cases y; congr

lemma phi_one_mulVec (v : Fin s → R) : (Φ 1).val *ᵥ v = v := by
  have h1 : (Φ 1).val = (1 : Matrix (Fin s) (Fin s) R) := by
    rw [map_one]; rfl
  rw [h1, one_mulVec]

lemma phi_mul_mulVec (g h : Γ) (v : Fin s → R) :
    (Φ (g * h)).val *ᵥ v = (Φ g).val *ᵥ ((Φ h).val *ᵥ v) := by
  have hm : (Φ (g * h)).val = (Φ g).val * (Φ h).val := by
    rw [map_mul]; rfl
  rw [hm, mulVec_mulVec]

instance : Group (SemidirectVec R s Γ Φ) where
  mul x y := ⟨x.vec + (Φ x.grp).val *ᵥ y.vec, x.grp * y.grp⟩
  one := ⟨0, 1⟩
  inv x := ⟨-((Φ x.grp⁻¹).val *ᵥ x.vec), x.grp⁻¹⟩
  mul_assoc x y z := by
    ext1
    · change (x.vec + (Φ x.grp).val *ᵥ y.vec) + (Φ (x.grp * y.grp)).val *ᵥ z.vec =
        x.vec + (Φ x.grp).val *ᵥ (y.vec + (Φ y.grp).val *ᵥ z.vec)
      rw [phi_mul_mulVec, mulVec_add, add_assoc]
    · exact _root_.mul_assoc x.grp y.grp z.grp
  one_mul x := by
    ext1
    · change 0 + (Φ 1).val *ᵥ x.vec = x.vec
      rw [zero_add, phi_one_mulVec]
    · exact _root_.one_mul x.grp
  mul_one x := by
    ext1
    · change x.vec + (Φ x.grp).val *ᵥ 0 = x.vec
      rw [mulVec_zero, add_zero]
    · exact _root_.mul_one x.grp
  inv_mul_cancel x := by
    ext1
    · change -((Φ x.grp⁻¹).val *ᵥ x.vec) + (Φ x.grp⁻¹).val *ᵥ x.vec = 0
      exact neg_add_cancel _
    · exact _root_.inv_mul_cancel x.grp

@[simp] lemma mul_vec (x y : SemidirectVec R s Γ Φ) :
    (x * y).vec = x.vec + (Φ x.grp).val *ᵥ y.vec := rfl
@[simp] lemma mul_grp (x y : SemidirectVec R s Γ Φ) :
    (x * y).grp = x.grp * y.grp := rfl
@[simp] lemma inv_vec (x : SemidirectVec R s Γ Φ) :
    (x⁻¹).vec = -((Φ x.grp⁻¹).val *ᵥ x.vec) := rfl
@[simp] lemma inv_grp (x : SemidirectVec R s Γ Φ) :
    (x⁻¹).grp = x.grp⁻¹ := rfl

end SemidirectVec

/-- Right Cayley graph adjacency `y = x * γ` (`γ ∈ S_gen`) on a group `G`. -/
def CayleyAdj {G : Type*} [Group G] (S_gen : Set G) (x y : G) : Prop :=
  ∃ γ ∈ S_gen, y = x * γ

theorem cayleyAdj_symm {G : Type*} [Group G] {S_gen : Set G}
    (hsym : ∀ γ ∈ S_gen, γ⁻¹ ∈ S_gen) {x y : G} (h : CayleyAdj S_gen x y) :
    CayleyAdj S_gen y x := by
  rcases h with ⟨γ, hγ, rfl⟩
  exact ⟨γ⁻¹, hsym γ hγ, by group⟩

/-- Bijection `psi : Γ × (Fin s → R) ≃ SemidirectVec R s Γ Φ` sending `(g, x) ↦ ((Φ g) x, g)`. -/
def semidirectPsi {R : Type*} [CommRing R] {s : ℕ} {Γ : Type*} [Group Γ]
    (Φ : Γ →* Matrix.GeneralLinearGroup (Fin s) R) :
    (Γ × (Fin s → R)) ≃ SemidirectVec R s Γ Φ where
  toFun p := ⟨(Φ p.1).val *ᵥ p.2, p.1⟩
  invFun q := (q.grp, (Φ q.grp⁻¹).val *ᵥ q.vec)
  left_inv := by
    rintro ⟨g, x⟩
    simp only [Prod.mk.injEq, true_and]
    rw [← SemidirectVec.phi_mul_mulVec, inv_mul_cancel, SemidirectVec.phi_one_mulVec]
  right_inv := by
    rintro ⟨v, g⟩
    ext1
    · dsimp
      rw [← SemidirectVec.phi_mul_mulVec, mul_inv_cancel, SemidirectVec.phi_one_mulVec]
    · rfl

/-- Generating set `S_tilde ⊆ R^s ⋊_Φ Γ` realizing an all-active semidirect route-chart lift. -/
def semidirectGenSet {S R : Type*} [CommRing R] {s : ℕ} {Γ : Type*} [Group Γ]
    (Φ : Γ →* Matrix.GeneralLinearGroup (Fin s) R)
    (gen : S → Γ) (b : S → (Fin s → R)) : Set (SemidirectVec R s Γ Φ) :=
  { γ | ∃ (t : S) (lam : R), γ = ⟨lam • ((Φ (gen t)).val *ᵥ b t), gen t⟩ }

/-- Inverse-closure of `semidirectGenSet` under chart symmetry `b (iota t) = u_t • (Φ (gen t) *ᵥ b t)`. -/
theorem semidirectGenSet_inv_mem {S R : Type*} [CommRing R] {s : ℕ} {Γ : Type*} [Group Γ]
    (α : InvolutionAlphabet S)
    (Φ : Γ →* Matrix.GeneralLinearGroup (Fin s) R)
    (gen : S → Γ) (b : S → (Fin s → R))
    (hgen_inv : ∀ t, gen (α.iota t) = (gen t)⁻¹)
    (hb_sym : ∀ t, ∃ u : Rˣ, b (α.iota t) = (u : R) • ((Φ (gen t)).val *ᵥ b t)) :
    ∀ γ ∈ semidirectGenSet Φ gen b, γ⁻¹ ∈ semidirectGenSet Φ gen b := by
  rintro _ ⟨t, lam, rfl⟩
  obtain ⟨u, hu⟩ := hb_sym t
  refine ⟨α.iota t, -(lam * ↑(u⁻¹)), ?_⟩
  ext1
  · simp only [SemidirectVec.inv_vec, mulVec_smul, hgen_inv]
    have hb_eq : (Φ (gen t)⁻¹).val *ᵥ b (α.iota t) = (u : R) • b t := by
      rw [hu, mulVec_smul, ← SemidirectVec.phi_mul_mulVec, inv_mul_cancel, SemidirectVec.phi_one_mulVec]
    rw [hb_eq, smul_smul]
    funext i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have hu_inv : ↑(u⁻¹) * (u : R) = 1 := Units.inv_mul u
    calc
      -(lam * ((Φ (gen t)⁻¹).val *ᵥ ((Φ (gen t)).val *ᵥ b t)) i)
        = -(lam * b t i) := by
            rw [← SemidirectVec.phi_mul_mulVec, inv_mul_cancel, SemidirectVec.phi_one_mulVec]
      _ = -(lam * (↑(u⁻¹) * (u : R)) * b t i) := by rw [hu_inv, mul_one]
      _ = -(lam * ↑(u⁻¹)) * (u : R) * b t i := by ring
  · simp [hgen_inv]

/-- Theorem 4 (Cayley Semidirect Realization Isomorphism):
    For **any** group homomorphism `Φ : Γ →* GL_s(R)` (not required to be injective),
    if `C` has step function `C.step g t = g * gen t` and `ch` is an all-active chart with
    `ch.A t = (Φ (gen t)⁻¹).val`, then `semidirectPsi Φ` is a strict graph isomorphism
    between `LiftAdj C ch` and `CayleyAdj (semidirectGenSet Φ gen ch.b)`. -/
theorem cayley_semidirect_isomorphism {S R : Type*} [CommRing R] {s : ℕ}
    {Γ : Type*} [Group Γ] {α : InvolutionAlphabet S}
    (C : LabeledController Γ S α) (ch : GeneralizedRouteChart S R s)
    (Φ : Γ →* Matrix.GeneralLinearGroup (Fin s) R) (gen : S → Γ)
    (hstep : ∀ g t, C.step g t = g * gen t)
    (hact : ∀ t, ch.isActive t = true)
    (hA : ∀ t, ch.A t = (Φ (gen t)⁻¹).val)
    (p q : Γ × (Fin s → R)) :
    LiftAdj C ch p q ↔
      CayleyAdj (semidirectGenSet Φ gen ch.b) (semidirectPsi Φ p) (semidirectPsi Φ q) := by
  rcases p with ⟨g, x⟩
  rcases q with ⟨h, y⟩
  constructor
  · rintro ⟨t, hh, hfib⟩
    dsimp only at hh hfib
    simp only [hact t, ↓reduceIte] at hfib
    rcases hfib with ⟨lam, hy⟩
    rw [hstep] at hh
    refine ⟨⟨lam • ((Φ (gen t)).val *ᵥ ch.b t), gen t⟩, ⟨t, lam, rfl⟩, ?_⟩
    ext1
    · change (Φ h).val *ᵥ y =
        (Φ g).val *ᵥ x + (Φ g).val *ᵥ (lam • ((Φ (gen t)).val *ᵥ ch.b t))
      rw [hh, hy, hA, SemidirectVec.phi_mul_mulVec, mulVec_add, mulVec_add, mulVec_smul]
      congr 2
      rw [← SemidirectVec.phi_mul_mulVec, mul_inv_cancel, SemidirectVec.phi_one_mulVec]
    · exact hh
  · rintro ⟨_, ⟨t, lam, rfl⟩, hmul⟩
    have hh : h = g * gen t := congr_arg SemidirectVec.grp hmul
    have hvec : (Φ h).val *ᵥ y =
        (Φ g).val *ᵥ x + (Φ g).val *ᵥ (lam • ((Φ (gen t)).val *ᵥ ch.b t)) :=
      congr_arg SemidirectVec.vec hmul
    refine ⟨t, by dsimp only; rw [hstep, hh], ?_⟩
    dsimp only
    simp only [hact t, ↓reduceIte]
    refine ⟨lam, ?_⟩
    rw [hA]
    have hy_eq : y = (Φ h⁻¹).val *ᵥ ((Φ h).val *ᵥ y) := by
      rw [← SemidirectVec.phi_mul_mulVec, inv_mul_cancel, SemidirectVec.phi_one_mulVec]
    rw [hy_eq, hvec, hh, _root_.mul_inv_rev, mulVec_add, mulVec_smul]
    congr 1
    · rw [SemidirectVec.phi_mul_mulVec, ← SemidirectVec.phi_mul_mulVec g⁻¹ g,
        inv_mul_cancel, SemidirectVec.phi_one_mulVec]
    · rw [mulVec_smul, ← SemidirectVec.phi_mul_mulVec ((gen t)⁻¹ * g⁻¹) g, _root_.mul_assoc,
        inv_mul_cancel, _root_.mul_one, ← SemidirectVec.phi_mul_mulVec (gen t)⁻¹ (gen t),
        inv_mul_cancel, SemidirectVec.phi_one_mulVec]

end RouteChartDdp
