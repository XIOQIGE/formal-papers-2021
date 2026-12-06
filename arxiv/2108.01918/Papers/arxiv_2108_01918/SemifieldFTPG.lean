module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Kumar Tewari, "Fundamental Theorem of
   Projective Geometry over Semirings", arXiv:2108.01918, https://arxiv.org/abs/2108.01918.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.LinearAlgebra.Projectivization.Semifield
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Fundamental Theorem of Projective Geometry over Commutative Semifields

This module formalizes Section 3 of Ayush Kumar Tewari, *Fundamental Theorem of Projective
Geometry over Semirings* (`arXiv:2108.01918`):

* Extreme-point characterization (`IsExtremePoint`, `isExtremePoint_iff_exists_single`,
  `not_isExtremePoint_of_add_eq_zero`, `not_isCollineation_field_to_zeroSumFree`).
* Subtraction-free 10-lemma proof chain (`lem1_span_image`, `lem1_span_image_iff`,
  `lem1_span_image_iff_of_basis`, `basisImage`, `lem2_unique_basis_scaling`, `rescaledBasis`,
  `lem3_unique_coord_map`, `lem4_coord_map_indep`, `lem5_first_coord_one`,
  `lem6_first_coord_zero`, `lem7_map_add`, `lem8_map_mul`, `lem9RingEquiv`,
  `lem10SemilinearEquiv`, `lem10_semilinearEquiv_induces`).
* Unified main theorems (`thm_tropicalfund`, `thm_tropicalfund_smul`, `thm_tropicalfund_unique`)
  over all commutative semifields, plus instantiation on `MaxTropical (WithBot ℝ)` in rank `3`.
* Projective automorphism groups (`SemifieldCollineationAut`, `SemifieldSemilinearAut`,
  `semifieldScalarSubgroup`, `ProjectiveSemifieldSemilinearAut`) and `thmAlternatefundTrop`.

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section
namespace Papers.arxiv_2108_01918
open Projectivization (SemifieldProjectivization)
open Projectivization.SemifieldProjectivization

section ScopedInstances
/-- Scoped `RingHomInvPair` instance for `RingEquiv.toRingHom` over semirings. -/
scoped instance (priority := low) instSemiringRingHomInvPairToRingHom
    {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.toRingHom e.symm.toRingHom :=
  ⟨by ext x; exact e.symm_apply_apply x, by ext x; exact e.apply_symm_apply x⟩
/-- Scoped `RingHomInvPair` instance for `(RingEquiv.symm e).toRingHom` over semirings. -/
scoped instance (priority := low) instSemiringRingHomInvPairSymmToRingHom
    {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.symm.toRingHom e.toRingHom :=
  ⟨by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩
end ScopedInstances

section BasicHelpers
/-- Standard basis vector `Pi.single i 1` in `Fin n → R` is nonzero over any semifield. -/
theorem piSingle_ne_zero {R : Type*} [Semifield R] {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : R) : Fin n → R) ≠ 0 := fun h ↦ by have hi := congrFun h i; simp at hi
/-- A linear combination `eᵢ + c • eⱼ` (`i ≠ j`) in `Fin n → R` is nonzero. -/
theorem piSingle_add_ne_zero {R : Type*} [Semifield R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (c : R) :
    (Pi.single i (1 : R) + c • Pi.single j (1 : R) : Fin n → R) ≠ 0 := fun h0 ↦ by
  have hi := congrFun h0 i; simp [hij] at hi
/-- For any basis `B` of `Fin n → R'`, `B i + c • B j ≠ 0` whenever `i ≠ j`. -/
theorem basis_add_smul_ne_zero {R' : Type*} [Semifield R'] {n : ℕ}
    (B : Module.Basis (Fin n) R' (Fin n → R')) {i j : Fin n} (hij : i ≠ j) (c : R') :
    B i + c • B j ≠ 0 := fun h0 ↦ by
  have hi := congrArg (fun x ↦ B.equivFun x i) h0; simp [map_add, map_smul, hij] at hi
/-- Composition of two collineations between semifield projective spaces is a collineation. -/
theorem isCollineation_trans {R₁ R₂ R₃ M₁ M₂ M₃ : Type*} [Semifield R₁] [Semifield R₂]
    [Semifield R₃] [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
    [AddCommMonoid M₃] [Module R₃ M₃]
    {T₁ : SemifieldProjectivization R₁ M₁ ≃ SemifieldProjectivization R₂ M₂}
    {T₂ : SemifieldProjectivization R₂ M₂ ≃ SemifieldProjectivization R₃ M₃}
    (h₁ : IsCollineation T₁) (h₂ : IsCollineation T₂) : IsCollineation (T₁.trans T₂) :=
  isCollineation_iff.mpr fun p₁ p₂ p₃ h12 h13 h23 hc ↦
    h₂.collinear_all ((isCollineation_iff.mp h₁) p₁ p₂ p₃ h12 h13 h23 hc)
/-- The identity permutation on `SemifieldProjectivization R M` is a collineation. -/
theorem isCollineation_refl {R M : Type*} [Semifield R] [AddCommMonoid M] [Module R M] :
    IsCollineation (Equiv.refl (SemifieldProjectivization R M)) :=
  isCollineation_iff.mpr fun _ _ _ _ _ _ hc ↦ hc
private lemma equivFun_sum_basis {R' : Type*} [Semifield R'] {n : ℕ}
    (B' : Module.Basis (Fin n) R' (Fin n → R')) (f : Fin n → R') (k : Fin n) :
    B'.equivFun (∑ i : Fin n, f i • B' i) k = f k := by
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.equivFun_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
/-- A linear combination of basis vectors with at least one nonzero coefficient is nonzero. -/
theorem sum_basis_ne_zero {R' : Type*} [Semifield R'] {n : ℕ}
    (B' : Module.Basis (Fin n) R' (Fin n → R')) {f : Fin n → R'} {k : Fin n} (hk : f k ≠ 0) :
    (∑ i : Fin n, f i • B' i) ≠ 0 := fun h0 ↦ hk <| by
  simpa [equivFun_sum_basis] using congrArg (fun x ↦ B'.equivFun x k) h0
private lemma eq_of_mk_add_smul_eq {R' : Type*} [Semifield R'] {n : ℕ}
    (B' : Module.Basis (Fin n) R' (Fin n → R')) {i0 i : Fin n} (hi : i ≠ i0) {d₁ d₂ : R'}
    (h : mk R' (B' i0 + d₁ • B' i) (basis_add_smul_ne_zero B' hi.symm d₁) =
      mk R' (B' i0 + d₂ • B' i) (basis_add_smul_ne_zero B' hi.symm d₂)) : d₁ = d₂ := by
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 h; let e := B'.equivFun
  have h0 := congrArg (e · i0) ht; have h1 := congrArg (e · i) ht
  simp only [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.equivFun_self, hi, hi.symm, ↓reduceIte, mul_one, mul_zero, add_zero,
    zero_add] at h0 h1
  rw [h0, one_mul] at h1; exact h1.symm
private lemma fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun he ↦ h (congrArg Fin.val he)
end BasicHelpers

section ExtremePointsDef
variable {R M : Type*} [Semifield R] [AddCommMonoid M] [Module R M]
/-- A point `p` in `SemifieldProjectivization R M` is extreme if it does not lie in the join of
any two other pairwise distinct points. -/
def IsExtremePoint (p : SemifieldProjectivization R M) : Prop :=
  ∀ q r : SemifieldProjectivization R M, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r
/-- Definitional unfolding of `IsExtremePoint`. -/
theorem isExtremePoint_def (p : SemifieldProjectivization R M) :
    IsExtremePoint p = ∀ q r, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r := by rfl
/-- Characterization of `IsExtremePoint`. -/
@[simp] theorem isExtremePoint_iff {p : SemifieldProjectivization R M} :
    IsExtremePoint p ↔ ∀ q r, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r := by rfl
end ExtremePointsDef

section ExtremePoints

/-- Over a zero-sum-free commutative semifield `R`, a point in `SemifieldProjectivization R
(Fin n → R)` is extreme if and only if it is represented by a standard basis vector. -/
theorem isExtremePoint_iff_exists_single {R : Type*} [Semifield R] [IsZeroSumFree R] {n : ℕ}
    (p : SemifieldProjectivization R (Fin n → R)) :
    IsExtremePoint p ↔ ∃ i : Fin n, p = mk R (Pi.single i 1) (piSingle_ne_zero i) := by
  induction p using SemifieldProjectivization.ind with | h v hv =>
  constructor
  · intro hext
    have ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    refine ⟨i, ?_⟩
    have hzero : ∀ j : Fin n, j ≠ i → v j = 0 := fun j hji ↦ by
      by_contra hj
      let w : Fin n → R := Function.update v i 0
      have hw : w ≠ 0 := fun h0 ↦ hj (by simpa [w, hji] using congrFun h0 j)
      have hne1 : mk R v hv ≠ mk R (Pi.single i 1) (piSingle_ne_zero i) := fun heq ↦ by
        obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq
        have hj' := congrFun ha j; simp [hji] at hj'; exact hj hj'.symm
      have hne2 : mk R v hv ≠ mk R w hw := fun heq ↦ by
        obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq
        have hi' := congrFun ha i; simp [w] at hi'; exact hi hi'.symm
      have hne3 : mk R (Pi.single i 1) (piSingle_ne_zero i) ≠ mk R w hw := fun heq ↦ by
        obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq
        have hi' := congrFun ha i; simp [w] at hi'
      refine hext _ _ hne1 hne2 hne3 ?_
      rw [collinear_mk_iff]
      exact ⟨v i, 1, funext fun k ↦ by by_cases hki : k = i <;> simp [w, hki]⟩
    exact (mk_eq_mk_iff' _ _ _ _).2 ⟨v i, funext fun k ↦ by
      by_cases hki : k = i <;> simp [hki, hzero]⟩
  · rintro ⟨i, heq⟩; rw [heq]; intro q r hne1 hne2 _ hcol
    induction q using SemifieldProjectivization.ind with | h u hu =>
    induction r using SemifieldProjectivization.ind with | h w hw =>
    rw [collinear_mk_iff] at hcol; rcases hcol with ⟨a, b, hab⟩
    have hcoord : ∀ k : Fin n, a * u k + b * w k = (Pi.single i (1 : R) : Fin n → R) k :=
      fun k ↦ by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hab k
    have hi1 : a * u i + b * w i = 1 := by simpa using hcoord i
    have hcases : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h
      rw [h.1, h.2, zero_mul, zero_mul, add_zero] at hi1; exact zero_ne_one hi1
    rcases hcases with ha | hb
    · apply hne1
      have huk : ∀ k, k ≠ i → u k = 0 := fun k hki ↦ by
        have hk := hcoord k; rw [Pi.single_eq_of_ne hki] at hk
        exact (mul_eq_zero.mp (IsZeroSumFree.eq_zero_of_add_eq_zero_left hk)).resolve_left ha
      exact ((mk_eq_mk_iff' _ _ _ _).2 ⟨u i, funext fun k ↦ by
        by_cases hki : k = i <;> simp [hki, huk]⟩).symm
    · apply hne2
      have hwk : ∀ k, k ≠ i → w k = 0 := fun k hki ↦ by
        have hk := hcoord k; rw [Pi.single_eq_of_ne hki] at hk
        exact (mul_eq_zero.mp (IsZeroSumFree.eq_zero_of_add_eq_zero_right hk)).resolve_left hb
      exact ((mk_eq_mk_iff' _ _ _ _).2 ⟨w i, funext fun k ↦ by
        by_cases hki : k = i <;> simp [hki, hwk]⟩).symm

/-- Over a commutative semifield with an additive inverse of `1` (i.e., a field) and dimension
`n ≥ 2`, no point of `SemifieldProjectivization R (Fin n → R)` is extreme. -/
theorem not_isExtremePoint_of_add_eq_zero {R : Type*} [Semifield R] {a : R} (ha : 1 + a = 0)
    {n : ℕ} (hn : 2 ≤ n) (p : SemifieldProjectivization R (Fin n → R)) : ¬ IsExtremePoint p := by
  induction p using SemifieldProjectivization.ind with | h v hv =>
  intro hext
  have ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  have ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have hv' : (1 : ℕ) = 0 := congrArg Fin.val (h.trans h0.symm); omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  let u : Fin n → R := Pi.single j 1; have hu : u ≠ 0 := piSingle_ne_zero j
  have hvu : v + u ≠ 0 := fun h0 ↦ hi (by simpa [u, hji.symm] using congrFun h0 i)
  have hne1 : mk R v hv ≠ mk R (v + u) hvu := fun heq ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq
    have hci : c * v i = v i := by simpa [u, hji.symm] using congrFun hc i
    have hc1 : c = 1 := mul_right_cancel₀ hi (by simpa using hci)
    have hcj : v j + 1 = v j := by simpa [u, hc1] using congrFun hc j
    have hcancel : a * v j + v j = 0 := by
      calc a * v j + v j = (1 + a) * v j := by rw [add_mul, one_mul, add_comm]
        _ = 0 := by rw [ha, zero_mul]
    have h2 : a * v j + (v j + 1) = a * v j + v j := congrArg (a * v j + ·) hcj
    rw [← add_assoc, hcancel, zero_add] at h2; exact one_ne_zero h2
  have hne2 : mk R v hv ≠ mk R u hu := fun heq ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq
    have hci := congrFun hc i; simp [u, hji.symm] at hci; exact hi hci.symm
  have hne3 : mk R (v + u) hvu ≠ mk R u hu := fun heq ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq
    have hci := congrFun hc i; simp [u, hji.symm] at hci; exact hi hci.symm
  refine hext _ _ hne1 hne2 hne3 ?_; rw [collinear_mk_iff]; refine ⟨1, a, funext fun k ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  calc v k + u k + a * u k = v k + (1 + a) * u k := by rw [add_mul, one_mul, add_assoc]
    _ = v k := by rw [ha, zero_mul, add_zero]

/-- There is no collineation from a projective space of dimension `n ≥ 2` over a field to a
projective space over a zero-sum-free commutative semifield. -/
theorem not_isCollineation_field_to_zeroSumFree {R R' : Type*} [Semifield R] [Semifield R']
    {a : R} (ha : 1 + a = 0) [IsZeroSumFree R'] {n : ℕ} (hn : 2 ≤ n)
    (σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')) :
    ¬ IsCollineation σ := by
  intro hσ
  let p' : SemifieldProjectivization R' (Fin n → R') :=
    mk R' (Pi.single ⟨0, by omega⟩ 1) (piSingle_ne_zero ⟨0, by omega⟩)
  have hp'_ext : IsExtremePoint p' := (isExtremePoint_iff_exists_single p').2 ⟨⟨0, by omega⟩, rfl⟩
  have hnot := not_isExtremePoint_of_add_eq_zero ha hn (σ.symm p')
  rw [isExtremePoint_iff] at hnot; push Not at hnot; rcases hnot with ⟨q, r, h1, h2, h3, hcol⟩
  have hcol' : Collinear p' (σ q) (σ r) := by
    simpa only [Equiv.apply_symm_apply] using
      (isCollineation_iff.mp hσ) (σ.symm p') q r h1 h2 h3 hcol
  exact hp'_ext (σ q) (σ r)
    (fun h ↦ h1 (σ.injective (by rw [Equiv.apply_symm_apply, h])))
    (fun h ↦ h2 (σ.injective (by rw [Equiv.apply_symm_apply, h])))
    (fun h ↦ h3 (σ.injective h)) hcol'

end ExtremePoints

/-! ### Subtraction-Free 10-Lemma Proof Chain over Commutative Semifields -/

section TenLemmaChain

/-- **Lemma 1 (`lem:lem1`)**: A collineation between semifield projective spaces maps the span
of any finite set of points into the span of their images. -/
theorem lem1_span_image {R R' V V' : Type*} [Semifield R] [Semifield R']
    [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R' V']
    {σ : SemifieldProjectivization R V ≃ SemifieldProjectivization R' V'} (hσ : IsCollineation σ)
    (S : Finset (SemifieldProjectivization R V)) {p : SemifieldProjectivization R V}
    (hp : p.rep ∈ Submodule.span R
      (SemifieldProjectivization.rep '' (S : Set (SemifieldProjectivization R V)))) :
    (σ p).rep ∈ Submodule.span R'
      (SemifieldProjectivization.rep '' (σ '' (S : Set (SemifieldProjectivization R V)))) := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hp
    exact absurd hp p.rep_ne_zero
  | @insert a S ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, Submodule.mem_sup] at hp
    rcases hp with ⟨u, hu, v, hv, huv⟩
    let M := Submodule.span R'
      (SemifieldProjectivization.rep '' (σ '' ((insert a S : Finset _) : Set _)))
    have hsub_le : Submodule.span R' (SemifieldProjectivization.rep '' (σ '' (S : Set _))) ≤ M :=
      Submodule.span_mono (Set.image_mono (Set.image_mono (by simp [Finset.coe_insert])))
    have ha_mem : (σ a).rep ∈ M :=
      Submodule.subset_span ⟨σ a, ⟨a, by simp [Finset.coe_insert], rfl⟩, rfl⟩
    by_cases hu0 : u = 0
    · rw [hu0, zero_add] at huv; exact hsub_le (ih (huv ▸ hv))
    · by_cases hv0 : v = 0
      · rw [hv0, add_zero] at huv; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
        have hpa : p = a := by
          rw [← mk_rep p, ← mk_rep a]; exact (mk_eq_mk_iff' _ _ _ _).2 ⟨c, hc.trans huv⟩
        rw [hpa]; exact ha_mem
      · let q : SemifieldProjectivization R V := mk R v hv0
        obtain ⟨t, ht⟩ := exists_smul_eq_mk_rep (R := R) v hv0
        have hσq : (σ q).rep ∈ M :=
          hsub_le (ih (by rw [← ht, Units.smul_def]; exact Submodule.smul_mem _ _ hv))
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
        have hcol' := hσ.collinear_all (by
          rw [← mk_rep p, ← mk_rep a, ← mk_rep q, collinear_mk_iff]
          exact ⟨c, (t⁻¹ : Rˣ), by rw [hc, ← Units.smul_def, ← ht, inv_smul_smul, huv]⟩ :
          Collinear p a q)
        rw [collinear_iff, submodule_eq, submodule_eq, submodule_eq] at hcol'
        exact (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hσq)))
          (hcol' (Submodule.subset_span rfl))

/-- **Lemma 1 (`lem:lem1`, two-way equivalence)**: For any two-way collineation `σ` between
semifield projective spaces, `(σ p).rep` lies in the span of `σ '' S` iff `p.rep` lies in `S`. -/
theorem lem1_span_image_iff {R R' V V' : Type*} [Semifield R] [Semifield R']
    [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R' V']
    {σ : SemifieldProjectivization R V ≃ SemifieldProjectivization R' V'}
    (hσ : IsCollineation σ) (hσ_symm : IsCollineation σ.symm)
    (S : Finset (SemifieldProjectivization R V)) (p : SemifieldProjectivization R V) :
    (σ p).rep ∈ Submodule.span R' (rep '' (σ '' (S : Set (SemifieldProjectivization R V)))) ↔
    p.rep ∈ Submodule.span R (rep '' (S : Set (SemifieldProjectivization R V))) := by
  classical
  refine ⟨fun h ↦ ?_, fun hp ↦ lem1_span_image hσ S hp⟩
  have h1 := lem1_span_image hσ_symm (S.image σ) (p := σ p)
  rw [Finset.coe_image, σ.symm_apply_apply] at h1
  have himg : σ.symm '' (σ '' (S : Set (SemifieldProjectivization R V))) = S := by ext x; simp
  rw [himg] at h1; exact h1 h

private lemma span_image_single_eq_top {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ}
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) :
    Submodule.span R'
      (Set.range fun i : Fin n ↦ (σ (mk R (Pi.single i 1) (piSingle_ne_zero i))).rep) = ⊤ := by
  classical
  let pt : Fin n → SemifieldProjectivization R (Fin n → R) :=
    fun i ↦ mk R (Pi.single i 1) (piSingle_ne_zero i)
  let S : Finset (SemifieldProjectivization R (Fin n → R)) := Finset.univ.image pt
  let Sset : Set (SemifieldProjectivization R (Fin n → R)) := S
  have hS_span : Submodule.span R (SemifieldProjectivization.rep '' Sset) = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : R) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨t, ht⟩ :=
      exists_smul_eq_mk_rep (R := R) (Pi.single i (1 : R) : Fin n → R) (piSingle_ne_zero i)
    have hmem : (pt i).rep ∈ Submodule.span R (SemifieldProjectivization.rep '' Sset) :=
      Submodule.subset_span ⟨pt i, by simp [Sset, S], rfl⟩
    rw [show (Pi.single i (1 : R) : Fin n → R) = ((t⁻¹ : Rˣ) : R) • (pt i).rep by
      rw [← Units.smul_def, ← ht, inv_smul_smul], smul_smul]
    exact Submodule.smul_mem _ _ hmem
  have himg_eq : SemifieldProjectivization.rep '' (σ '' Sset) =
      Set.range fun i : Fin n ↦ (σ (pt i)).rep := by
    ext x; constructor
    · rintro ⟨_, ⟨_, hS, rfl⟩, rfl⟩
      simp only [Sset, S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hS
      rcases hS with ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ (pt i), ⟨pt i, by simp [Sset, S], rfl⟩, rfl⟩
  refine eq_top_iff.mpr fun w _ ↦ ?_; by_cases hw : w = 0
  · subst hw; exact Submodule.zero_mem _
  · let p : SemifieldProjectivization R (Fin n → R) := σ.symm (mk R' w hw)
    have hrep : (σ p).rep ∈ Submodule.span R' (Set.range fun i : Fin n ↦ (σ (pt i)).rep) := by
      rw [← himg_eq]; exact lem1_span_image hσ S (hS_span.symm ▸ Submodule.mem_top)
    rw [show σ p = mk R' w hw from σ.apply_symm_apply _] at hrep
    obtain ⟨t, ht⟩ := exists_smul_eq_mk_rep (R := R') w hw
    rw [show w = ((t⁻¹ : R'ˣ) : R') • (mk R' w hw).rep by
      rw [← Units.smul_def, ← ht, inv_smul_smul]]
    exact Submodule.smul_mem _ _ hrep

private lemma linearIndependent_of_span_top_zeroSumFree {R' : Type*} [Semifield R']
    [IsZeroSumFree R'] {n : ℕ} {w : Fin n → (Fin n → R')}
    (hspan : Submodule.span R' (Set.range w) = ⊤) : LinearIndependent R' w := by
  classical
  have hex : ∀ j : Fin n, ∃ i : Fin n, ∃ c : R', c ≠ 0 ∧ w i = c • Pi.single j 1 := fun j ↦ by
    have hj : (Pi.single j (1 : R') : Fin n → R') ∈ Submodule.span R' (Set.range w) :=
      hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hj; rcases hj with ⟨c, hc⟩
    have hcoord : ∀ k : Fin n, ∑ i : Fin n, c i * w i k = (Pi.single j (1 : R') : Fin n → R') k :=
      fun k ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc k
    have hj1 : ∑ i : Fin n, c i * w i j = 1 := by simpa using hcoord j
    have ⟨i, hi⟩ : ∃ i : Fin n, c i * w i j ≠ 0 := by
      by_contra h; push Not at h
      exact zero_ne_one ((Finset.sum_eq_zero fun i _ ↦ h i).symm.trans hj1)
    refine ⟨i, w i j, right_ne_zero_of_mul hi, funext fun k ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj; simp
    · have hk0 : ∑ l : Fin n, c l * w l k = 0 := by simpa [hkj] using hcoord k
      have hmul0 : c i * w i k = 0 :=
        (Finset.sum_eq_zero_iff_of_isZeroSumFree Finset.univ _).mp hk0 i (Finset.mem_univ i)
      simp [hkj, (mul_eq_zero.mp hmul0).resolve_left (left_ne_zero_of_mul hi)]
  choose φ d hd hwφ using hex
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h12 ↦ by
    by_contra hne
    have heq : d j₁ • (Pi.single j₁ (1 : R') : Fin n → R') =
        d j₂ • (Pi.single j₂ (1 : R') : Fin n → R') := by rw [← hwφ j₁, ← hwφ j₂, h12]
    have hval := congrFun heq j₁
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      mul_one, mul_zero] at hval; exact hd j₁ hval
  let e := Equiv.ofBijective φ ⟨hφ_inj, Finite.injective_iff_surjective.mp hφ_inj⟩
  rw [Fintype.linearIndependent_iffₛ]; intro f g hfg i
  have hcoord := congrFun hfg (e.symm i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
  have hterm : ∀ k : Fin n, w k (e.symm i) = if k = i then d (e.symm i) else 0 := fun k ↦ by
    have hk : φ (e.symm k) = k := e.apply_symm_apply k; rw [← hk, hwφ (e.symm k)]
    by_cases hki : k = i
    · subst hki; simp [hk]
    · have hne : e.symm i ≠ e.symm k := fun h ↦ hki (e.symm.injective h).symm
      simp [hki, hne, hk]
  simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
  exact mul_right_cancel₀ (hd (e.symm i)) hcoord

/-- The images of the standard basis points under any collineation of semifield projective spaces
form a basis of `Fin n → R'`. -/
noncomputable def basisImage {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ}
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) : Module.Basis (Fin n) R' (Fin n → R') :=
  let w : Fin n → (Fin n → R') := fun i ↦ (σ (mk R (Pi.single i 1) (piSingle_ne_zero i))).rep
  have hspan : Submodule.span R' (Set.range w) = ⊤ := span_image_single_eq_top hσ
  have hli : LinearIndependent R' w := by
    rcases exists_add_eq_zero_or_isZeroSumFree R' with ⟨a, ha⟩ | hZSF
    · let _ : Field R' := toFieldOfAddEqZero ha
      exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan.symm) (by simp)
    · exact linearIndependent_of_span_top_zeroSumFree hspan
  Module.Basis.mk hli (le_of_eq hspan.symm)

/-- Evaluation of `basisImage` on a basis index. -/
@[simp] theorem basisImage_apply {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ}
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) (i : Fin n) :
    basisImage hσ i = (σ (mk R (Pi.single i 1) (piSingle_ne_zero i))).rep := by simp [basisImage]

/-- **Lemma 2 (`lem2_unique_basis_scaling`)**: Given a representative `v'₀` of `σ ⟨e₀⟩`, for every
`i ≠ 0` there is a unique nonzero vector `v'ᵢ` representing `σ ⟨eᵢ⟩` such that
`σ ⟨e₀ + eᵢ⟩ = ⟨v'₀ + v'ᵢ⟩`. -/
theorem lem2_unique_basis_scaling {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ}
    (hn : 1 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) {v'₀ : Fin n → R'} (hv'₀ : v'₀ ≠ 0)
    (h0 : σ (mk R (Pi.single ⟨0, by omega⟩ 1) (piSingle_ne_zero _)) = mk R' v'₀ hv'₀)
    (i : Fin n) (hi : i ≠ ⟨0, by omega⟩) :
    ∃! v'ᵢ : Fin n → R', ∃ (hv'ᵢ : v'ᵢ ≠ 0) (hsum : v'₀ + v'ᵢ ≠ 0),
      σ (mk R (Pi.single i 1) (piSingle_ne_zero i)) = mk R' v'ᵢ hv'ᵢ ∧
      σ (mk R (Pi.single ⟨0, by omega⟩ 1 + Pi.single i 1)
          (by simpa using piSingle_add_ne_zero hi.symm (1 : R))) = mk R' (v'₀ + v'ᵢ) hsum := by
  let i0 : Fin n := ⟨0, by omega⟩; have hi0 : i ≠ i0 := hi; let B := basisImage hσ
  have hsum_ne : (Pi.single i0 (1 : R) + Pi.single i 1 : Fin n → R) ≠ 0 := by
    simpa using piSingle_add_ne_zero hi0.symm (1 : R)
  let p := mk R (Pi.single i0 1 + Pi.single i 1) hsum_ne
  let pi := mk R (Pi.single i (1 : R) : Fin n → R) (piSingle_ne_zero i)
  have hcol' := hσ.collinear_all (by
    rw [collinear_mk_iff]; exact ⟨1, 1, by simp⟩ :
    Collinear p (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) pi)
  rw [h0, ← mk_rep (σ pi), ← mk_rep (σ p), collinear_mk_iff] at hcol'
  rcases hcol' with ⟨a, b, hab⟩
  have hBi : B i = (σ pi).rep := basisImage_apply hσ i
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [zero_smul, zero_add] at hab
    have heq : σ p = σ pi := by
      rw [← mk_rep (σ p), ← mk_rep (σ pi)]; exact (mk_eq_mk_iff' _ _ _ _).2 ⟨b, hab⟩
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (σ.injective heq)
    have h0' := congrFun ht i0; simp [hi0.symm] at h0'
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [zero_smul, add_zero] at hab
    have heq : σ p = σ (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) := by
      rw [h0, ← mk_rep (σ p)]; exact (mk_eq_mk_iff' _ _ _ _).2 ⟨a, hab⟩
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (σ.injective heq)
    have hi' := congrFun ht i; simp [hi0] at hi'
  let v'ᵢ : Fin n → R' := (a⁻¹ * b) • B i
  have hv'ᵢ : v'ᵢ ≠ 0 := smul_ne_zero (mul_ne_zero (inv_ne_zero ha0) hb0) (B.ne_zero i)
  have hmul_eq : a • (v'₀ + v'ᵢ) = (σ p).rep := by
    rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha0, hBi]; exact hab
  have hsum' : v'₀ + v'ᵢ ≠ 0 := fun hzero ↦ by
    rw [hzero, smul_zero] at hmul_eq; exact (σ p).rep_ne_zero hmul_eq.symm
  have hmk_sum : σ p = mk R' (v'₀ + v'ᵢ) hsum' := by
    rw [← mk_rep (σ p)]; exact (mk_eq_mk_iff' _ _ _ _).2 ⟨a, hmul_eq⟩
  refine ⟨v'ᵢ, ⟨hv'ᵢ, hsum', ?_, hmk_sum⟩, ?_⟩
  · rw [← mk_rep (σ pi)]; exact ((mk_eq_mk_iff' _ _ _ _).2 ⟨a⁻¹ * b, by simp [v'ᵢ, hBi]⟩).symm
  · rintro w' ⟨hw', hsumw, hwi, hwsum⟩
    have ⟨c₀, hc₀, hv0_eq⟩ : ∃ c₀ : R', c₀ ≠ 0 ∧ v'₀ = c₀ • B i0 := by
      have heq : mk R' v'₀ hv'₀ = mk R' (B i0) (B.ne_zero i0) := by
        rw [← h0, ← mk_rep (σ (mk R (Pi.single i0 1) (piSingle_ne_zero i0)))]
        congr 1; exact (basisImage_apply hσ i0).symm
      obtain ⟨c₀, hc₀⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq
      exact ⟨c₀, fun h ↦ hv'₀ (by rw [← hc₀, h, zero_smul]), hc₀.symm⟩
    have ⟨d, hw'_eq⟩ : ∃ d : R', w' = d • B i := by
      have heq : mk R' w' hw' = mk R' (B i) (B.ne_zero i) := by
        rw [← hwi, ← mk_rep (σ pi)]; congr 1; exact (basisImage_apply hσ i).symm
      obtain ⟨d, hd⟩ := (mk_eq_mk_iff' _ _ _ _).1 heq; exact ⟨d, hd.symm⟩
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (hwsum.symm.trans hmk_sum)
    have ht0 := congrArg (fun x ↦ B.equivFun x i0) ht
    have hti := congrArg (fun x ↦ B.equivFun x i) ht
    simp only [hv0_eq, hw'_eq, v'ᵢ, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, hi0, hi0.symm, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at ht0 hti
    have ht1 : t = 1 := mul_right_cancel₀ hc₀ (by simpa using ht0)
    rw [ht1, one_mul] at hti; rw [hw'_eq, ← hti]

private lemma exists_rescaled_unit {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ}
    (hn : 1 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) (i : Fin n) :
    ∃ u : R'ˣ, (i = ⟨0, by omega⟩ → u = 1) ∧ ∀ hi : i ≠ ⟨0, by omega⟩,
      ∃ hsum : basisImage hσ ⟨0, by omega⟩ + (u : R') • basisImage hσ i ≠ 0,
        σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + Pi.single i 1)
            (by simpa using piSingle_add_ne_zero hi.symm (1 : R))) =
          mk R' (basisImage hσ ⟨0, by omega⟩ + (u : R') • basisImage hσ i) hsum := by
  let i0 : Fin n := ⟨0, by omega⟩
  by_cases hi : i = i0
  · exact ⟨1, fun _ ↦ rfl, fun h ↦ absurd hi h⟩
  · have h0 : σ (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) =
        mk R' (basisImage hσ i0) ((basisImage hσ).ne_zero i0) := by simp
    obtain ⟨v'ᵢ, ⟨hv'ᵢ, hsum, hvi, hvsum⟩, _⟩ :=
      lem2_unique_basis_scaling hn hσ ((basisImage hσ).ne_zero i0) h0 i hi
    have hbi : mk R' v'ᵢ hv'ᵢ = mk R' (basisImage hσ i) ((basisImage hσ).ne_zero i) := by
      rw [← hvi]; simp
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff _ _ _ _).1 hbi; rw [Units.smul_def] at hu
    refine ⟨u, fun h ↦ absurd h hi, fun _ ↦ ⟨hu.symm ▸ hsum, ?_⟩⟩
    exact hvsum.trans (by congr 1; exact congrArg (basisImage hσ i0 + ·) hu.symm)

/-- Construct the rescaled basis `B'` from Lemma 2 satisfying `σ ⟨eᵢ⟩ = ⟨B' i⟩` and
`σ ⟨e₀ + eᵢ⟩ = ⟨B' 0 + B' i⟩` for all `i ≠ 0`. -/
noncomputable def rescaledBasis {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ} (hn : 1 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) : Module.Basis (Fin n) R' (Fin n → R') :=
  (basisImage hσ).unitsSMul fun i ↦ (exists_rescaled_unit hn hσ i).choose

/-- Every vector of `rescaledBasis` represents the image of the corresponding standard basis
point under `σ`. -/
theorem rescaledBasis_mk {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ} (hn : 1 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) (i : Fin n) :
    σ (mk R (Pi.single i 1) (piSingle_ne_zero i)) =
      mk R' (rescaledBasis hn hσ i) ((rescaledBasis hn hσ).ne_zero i) := by
  have hu : rescaledBasis hn hσ i = (exists_rescaled_unit hn hσ i).choose • basisImage hσ i := by
    rw [rescaledBasis, Module.Basis.unitsSMul_apply]
  have hmk : mk R' (rescaledBasis hn hσ i) ((rescaledBasis hn hσ).ne_zero i) =
      mk R' (basisImage hσ i) ((basisImage hσ).ne_zero i) :=
    (mk_eq_mk_iff _ _ _ _).2 ⟨(exists_rescaled_unit hn hσ i).choose, hu.symm⟩
  rw [hmk]; simp

/-- For every `i ≠ 0`, `rescaledBasis` maps `⟨e₀ + eᵢ⟩` to `⟨v'₀ + v'ᵢ⟩`. -/
theorem rescaledBasis_add_mk {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ} (hn : 1 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + Pi.single i 1)
        (by simpa using piSingle_add_ne_zero hi.symm (1 : R))) =
      mk R' (rescaledBasis hn hσ ⟨0, by omega⟩ + rescaledBasis hn hσ i)
        (by simpa using basis_add_smul_ne_zero (rescaledBasis hn hσ) hi.symm (1 : R')) := by
  have h0 : (exists_rescaled_unit hn hσ ⟨0, by omega⟩).choose = 1 :=
    (exists_rescaled_unit hn hσ ⟨0, by omega⟩).choose_spec.1 rfl
  obtain ⟨hsum, hσsum⟩ := (exists_rescaled_unit hn hσ i).choose_spec.2 hi
  have hv0 : rescaledBasis hn hσ ⟨0, by omega⟩ = basisImage hσ ⟨0, by omega⟩ := by
    rw [rescaledBasis, Module.Basis.unitsSMul_apply, h0, one_smul]
  have hvi : rescaledBasis hn hσ i =
      ((exists_rescaled_unit hn hσ i).choose : R') • basisImage hσ i := by
    rw [rescaledBasis, Module.Basis.unitsSMul_apply, Units.smul_def]
  simp only [hv0, hvi]; exact hσsum

/-- **Lemma 3 (`lem3_unique_coord_map`)**: Given a rescaled basis `B'` satisfying the Lemma 2
identities, for each `i ≠ 0` there is a unique map `μᵢ : R → R'` with
`σ ⟨e₀ + c • eᵢ⟩ = ⟨B' 0 + μᵢ c • B' i⟩` for all `c : R`. -/
theorem lem3_unique_coord_map {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ} (hn : 1 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) (B' : Module.Basis (Fin n) R' (Fin n → R'))
    (hB'_mk : ∀ k : Fin n, σ (mk R (Pi.single k 1) (piSingle_ne_zero k)) =
      mk R' (B' k) (B'.ne_zero k))
    (i : Fin n) (hi : i ≠ ⟨0, by omega⟩) :
    ∃! μᵢ : R → R', ∀ c : R,
      σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + c • Pi.single i 1)
          (piSingle_add_ne_zero hi.symm c)) =
        mk R' (B' ⟨0, by omega⟩ + μᵢ c • B' i) (basis_add_smul_ne_zero B' hi.symm (μᵢ c)) := by
  let i0 : Fin n := ⟨0, by omega⟩; have hi0 : i ≠ i0 := hi
  have hpoint : ∀ c : R, ∃! d : R',
      σ (mk R (Pi.single i0 1 + c • Pi.single i 1) (piSingle_add_ne_zero hi0.symm c)) =
        mk R' (B' i0 + d • B' i) (basis_add_smul_ne_zero B' hi0.symm d) := fun c ↦ by
    let p := mk R (Pi.single i0 1 + c • Pi.single i 1) (piSingle_add_ne_zero hi0.symm c)
    have hcol' := hσ.collinear_all (by
      rw [collinear_mk_iff]; exact ⟨1, c, by simp⟩ : Collinear p
        (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) (mk R (Pi.single i 1) (piSingle_ne_zero i)))
    rw [hB'_mk i0, hB'_mk i, ← mk_rep (σ p), collinear_mk_iff] at hcol'
    rcases hcol' with ⟨a, b, hab⟩
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hab
      have heq : σ p = σ (mk R (Pi.single i 1) (piSingle_ne_zero i)) := by
        rw [hB'_mk i, ← mk_rep (σ p)]; exact (mk_eq_mk_iff' _ _ _ _).2 ⟨b, hab⟩
      obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (σ.injective heq)
      have h0' := congrFun ht i0; simp [hi0.symm] at h0'
    have hmk : σ p = mk R' (B' i0 + (a⁻¹ * b) • B' i)
        (basis_add_smul_ne_zero B' hi0.symm (a⁻¹ * b)) := by
      rw [← mk_rep (σ p)]
      exact (mk_eq_mk_iff' _ _ _ _).2 ⟨a, by
        rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha0]; exact hab⟩
    exact ⟨a⁻¹ * b, hmk, fun d hd ↦ eq_of_mk_add_smul_eq B' hi0 (hd.symm.trans hmk)⟩
  refine ⟨fun c ↦ (hpoint c).choose, fun c ↦ (hpoint c).choose_spec.1, fun μ' hμ' ↦ ?_⟩
  funext c; exact (hpoint c).choose_spec.2 (μ' c) (hμ' c)

private lemma coord_map_zero_one_eq_zero {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ}
    (hn : 1 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (B' : Module.Basis (Fin n) R' (Fin n → R'))
    (hB'_mk : ∀ k : Fin n, σ (mk R (Pi.single k 1) (piSingle_ne_zero k)) =
      mk R' (B' k) (B'.ne_zero k))
    (hB'_add : ∀ k : Fin n, (hk : k ≠ ⟨0, by omega⟩) →
      σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + Pi.single k 1)
          (by simpa using piSingle_add_ne_zero hk.symm (1 : R))) =
        mk R' (B' ⟨0, by omega⟩ + B' k) (by simpa using basis_add_smul_ne_zero B' hk.symm (1 : R')))
    {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) {μᵢ : R → R'}
    (hμ : ∀ c : R,
      σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + c • Pi.single i 1)
          (piSingle_add_ne_zero hi.symm c)) =
        mk R' (B' ⟨0, by omega⟩ + μᵢ c • B' i) (basis_add_smul_ne_zero B' hi.symm (μᵢ c))) :
    μᵢ 0 = 0 ∧ μᵢ 1 = 1 ∧ ∀ c : R, μᵢ c = 0 ↔ c = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩; have hi0 : i ≠ i0 := hi
  have hzero : μᵢ 0 = 0 := by
    have h2 : mk R (Pi.single i0 1 + (0 : R) • Pi.single i 1) (piSingle_add_ne_zero hi0.symm 0) =
        mk R (Pi.single i0 1) (piSingle_ne_zero i0) := by congr 1; simp
    have h3 : mk R' (B' i0) (B'.ne_zero i0) =
        mk R' (B' i0 + (0 : R') • B' i) (basis_add_smul_ne_zero B' hi0.symm 0) := by congr 1; simp
    exact eq_of_mk_add_smul_eq B' hi0 ((hμ 0).symm.trans (by rw [h2, hB'_mk i0, h3]))
  have hone : μᵢ 1 = 1 := by
    have h2 : mk R (Pi.single i0 1 + (1 : R) • Pi.single i 1) (piSingle_add_ne_zero hi0.symm 1) =
        mk R (Pi.single i0 1 + Pi.single i 1)
          (by simpa using piSingle_add_ne_zero hi0.symm (1 : R)) := by congr 1; simp
    have h3 : mk R' (B' i0 + B' i) (by simpa using basis_add_smul_ne_zero B' hi0.symm (1 : R')) =
        mk R' (B' i0 + (1 : R') • B' i) (basis_add_smul_ne_zero B' hi0.symm 1) := by congr 1; simp
    exact eq_of_mk_add_smul_eq B' hi0 ((hμ 1).symm.trans (by rw [h2, hB'_add i hi0, h3]))
  refine ⟨hzero, hone, fun c ↦ ⟨fun hc0 ↦ ?_, fun hc0 ↦ hc0 ▸ hzero⟩⟩
  have h1 := hμ c
  have h2 : mk R' (B' i0 + μᵢ c • B' i) (basis_add_smul_ne_zero B' hi0.symm (μᵢ c)) =
      mk R' (B' i0) (B'.ne_zero i0) := by congr 1; simp [hc0]
  rw [h2, ← hB'_mk i0] at h1
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (σ.injective h1)
  have hti := congrFun ht i; simp [i0, hi] at hti; exact hti.symm

/-- **Lemma 4 (`lem4_coord_map_indep`)**: Without using subtraction, the coordinate maps `μᵢ` and
`μⱼ` agree for all distinct `i, j ≠ 0`. -/
theorem lem4_coord_map_indep {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ} (hn : 3 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) (B' : Module.Basis (Fin n) R' (Fin n → R'))
    (hB'_mk : ∀ k : Fin n, σ (mk R (Pi.single k 1) (piSingle_ne_zero k)) =
      mk R' (B' k) (B'.ne_zero k))
    (hB'_add : ∀ k : Fin n, (hk : k ≠ ⟨0, by omega⟩) →
      σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + Pi.single k 1)
          (by simpa using piSingle_add_ne_zero hk.symm (1 : R))) =
        mk R' (B' ⟨0, by omega⟩ + B' k) (by simpa using basis_add_smul_ne_zero B' hk.symm (1 : R')))
    {i j : Fin n} (hi : i ≠ ⟨0, by omega⟩) (hj : j ≠ ⟨0, by omega⟩) (hij : i ≠ j)
    {μᵢ μⱼ : R → R'}
    (hμᵢ : ∀ c : R,
      σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + c • Pi.single i 1)
          (piSingle_add_ne_zero hi.symm c)) =
        mk R' (B' ⟨0, by omega⟩ + μᵢ c • B' i) (basis_add_smul_ne_zero B' hi.symm (μᵢ c)))
    (hμⱼ : ∀ c : R,
      σ (mk R (Pi.single (⟨0, by omega⟩ : Fin n) 1 + c • Pi.single j 1)
          (piSingle_add_ne_zero hj.symm c)) =
        mk R' (B' ⟨0, by omega⟩ + μⱼ c • B' j) (basis_add_smul_ne_zero B' hj.symm (μⱼ c))) :
    μᵢ = μⱼ := by
  let i0 : Fin n := ⟨0, by omega⟩; have hi0 : i ≠ i0 := hi; have hj0 : j ≠ i0 := hj
  have h1i := (coord_map_zero_one_eq_zero (by omega) B' hB'_mk hB'_add hi0 hμᵢ).2.1
  have h1j := (coord_map_zero_one_eq_zero (by omega) B' hB'_mk hB'_add hj0 hμⱼ).2.1
  have htriple : ∀ c : R,
      let u : Fin n → R := Pi.single i0 1 + c • Pi.single i 1 + c • Pi.single j 1
      let u' : Fin n → R' := B' i0 + μᵢ c • B' i + μⱼ c • B' j
      ∃ (hu : u ≠ 0) (hu' : u' ≠ 0), σ (mk R u hu) = mk R' u' hu' := fun c ↦ by
    let u : Fin n → R := Pi.single i0 1 + c • Pi.single i 1 + c • Pi.single j 1
    let u' : Fin n → R' := B' i0 + μᵢ c • B' i + μⱼ c • B' j
    have hu : u ≠ 0 := fun h0 ↦ by have := congrFun h0 i0; simp [u, hi0.symm, hj0.symm] at this
    have hu' : u' ≠ 0 := fun h0 ↦ by
      have := congrArg (fun x ↦ B'.equivFun x i0) h0
      simp only [u', map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, Module.Basis.equivFun_self, hi0, hj0, ↓reduceIte, mul_zero, add_zero] at this
      exact one_ne_zero this
    refine ⟨hu, hu', ?_⟩
    have hcol1' := hσ.collinear_all (by
      rw [collinear_mk_iff]; exact ⟨1, c, by simp [u]⟩ : Collinear (mk R u hu)
        (mk R (Pi.single i0 1 + c • Pi.single i 1) (piSingle_add_ne_zero hi0.symm c))
        (mk R (Pi.single j 1) (piSingle_ne_zero j)))
    have hcol2' := hσ.collinear_all (by
      rw [collinear_mk_iff]; exact ⟨1, c, by simp only [one_smul, u]; rw [add_right_comm]⟩ :
      Collinear (mk R u hu)
        (mk R (Pi.single i0 1 + c • Pi.single j 1) (piSingle_add_ne_zero hj0.symm c))
        (mk R (Pi.single i 1) (piSingle_ne_zero i)))
    rw [hμᵢ c, hB'_mk j, ← mk_rep (σ (mk R u hu)), collinear_mk_iff] at hcol1'
    rw [hμⱼ c, hB'_mk i, ← mk_rep (σ (mk R u hu)), collinear_mk_iff] at hcol2'
    rcases hcol1' with ⟨a₁, b₁, hab₁⟩; rcases hcol2' with ⟨a₂, b₂, hab₂⟩
    have hEq := hab₁.trans hab₂.symm
    have h0' := congrArg (fun x ↦ B'.equivFun x i0) hEq
    have hj' := congrArg (fun x ↦ B'.equivFun x j) hEq
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, i0, hi, hj, hj.symm, hij, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h0' hj'
    rw [← h0'] at hj'; rw [← mk_rep (σ (mk R u hu))]
    refine (mk_eq_mk_iff' _ _ _ _).2 ⟨a₁, ?_⟩
    rw [← hab₁, hj']; simp only [smul_add, smul_smul]; rfl
  have hij_ne : (Pi.single i (1 : R) + Pi.single j 1 : Fin n → R) ≠ 0 := by
    simpa using piSingle_add_ne_zero hij (1 : R)
  have hij'_ne : B' i + B' j ≠ 0 := by simpa using basis_add_smul_ne_zero B' hij (1 : R')
  let pij := mk R (Pi.single i 1 + Pi.single j 1) hij_ne
  have hσ_ij : σ pij = mk R' (B' i + B' j) hij'_ne := by
    have hcol_ij' := hσ.collinear_all (by
      rw [collinear_mk_iff]; exact ⟨1, 1, by simp⟩ : Collinear pij
        (mk R (Pi.single i 1) (piSingle_ne_zero i)) (mk R (Pi.single j 1) (piSingle_ne_zero j)))
    rw [hB'_mk i, hB'_mk j, ← mk_rep (σ pij), collinear_mk_iff] at hcol_ij'
    rcases hcol_ij' with ⟨r, s, hrs⟩
    obtain ⟨hu1, hu1', hσ1⟩ := htriple 1
    have hcol_1' := hσ.collinear_all (by
      rw [collinear_mk_iff]; exact ⟨1, 1, by simp [add_assoc]⟩ : Collinear
        (mk R (Pi.single i0 1 + (1 : R) • Pi.single i 1 + (1 : R) • Pi.single j 1) hu1)
        (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) pij)
    rw [hσ1, hB'_mk i0, ← mk_rep (σ pij), collinear_mk_iff] at hcol_1'
    rcases hcol_1' with ⟨a, b, hab⟩; rw [← hrs] at hab
    have hci := congrArg (fun x ↦ B'.equivFun x i) hab
    have hcj := congrArg (fun x ↦ B'.equivFun x j) hab
    simp only [h1i, h1j, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, hi0.symm, hj0.symm, hij, hij.symm, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at hci hcj
    have hrs_eq : r = s :=
      mul_left_cancel₀ (left_ne_zero_of_mul (hci.symm ▸ one_ne_zero)) (hci.trans hcj.symm)
    rw [← mk_rep (σ pij)]
    refine (mk_eq_mk_iff' _ _ _ _).2 ⟨r, ?_⟩
    rw [smul_add]; rwa [← hrs_eq] at hrs
  funext c; obtain ⟨hu, hu', hσc⟩ := htriple c
  have hcol_c' := hσ.collinear_all (by
    rw [collinear_mk_iff]; exact ⟨1, c, by simp [smul_add, add_assoc]⟩ : Collinear
      (mk R (Pi.single i0 1 + c • Pi.single i 1 + c • Pi.single j 1) hu)
      (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) pij)
  rw [hσc, hB'_mk i0, hσ_ij, collinear_mk_iff] at hcol_c'
  rcases hcol_c' with ⟨a, b, hab⟩
  have hci := congrArg (fun x ↦ B'.equivFun x i) hab
  have hcj := congrArg (fun x ↦ B'.equivFun x j) hab
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.equivFun_self, hi0.symm, hj0.symm, hij, hij.symm, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add] at hci hcj
  exact hci.symm.trans hcj

section SharedCoordMap
variable {R R' : Type*} [Semifield R] [Semifield R'] {n : ℕ} (hn : 3 ≤ n)
variable {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
variable (hσ : IsCollineation σ) (B' : Module.Basis (Fin n) R' (Fin n → R'))
variable (hB'_mk : ∀ k : Fin n, σ (mk R (Pi.single k 1) (piSingle_ne_zero k)) =
  mk R' (B' k) (B'.ne_zero k))
variable (μ : R → R') (hμ0 : μ 0 = 0) (hμ1 : μ 1 = 1)
variable (hμ : ∀ (i : Fin n) (hi : i ≠ ⟨0, by omega⟩) (c : R),
  σ (mk R (Pi.single ⟨0, by omega⟩ 1 + c • Pi.single i 1) (piSingle_add_ne_zero hi.symm c)) =
    mk R' (B' ⟨0, by omega⟩ + μ c • B' i) (basis_add_smul_ne_zero B' hi.symm (μ c)))
include hn hσ hB'_mk hμ0 hμ1 hμ

/-- **Lemma 5 (`lem5_first_coord_one`)**: For any vector `c : Fin n → R` with `c 0 = 1`,
`σ ⟨c⟩ = ⟨∑ k, μ (c k) • B' k⟩`. -/
theorem lem5_first_coord_one (c : Fin n → R) (hc0 : c ⟨0, by omega⟩ = 1) :
    let hc : c ≠ 0 := fun h ↦ one_ne_zero (hc0 ▸ congrFun h ⟨0, by omega⟩)
    let hc' : (∑ k : Fin n, μ (c k) • B' k) ≠ 0 :=
      sum_basis_ne_zero B' (k := ⟨0, by omega⟩) (by rw [hc0, hμ1]; exact one_ne_zero)
    σ (mk R c hc) = mk R' (∑ k : Fin n, μ (c k) • B' k) hc' := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  suffices h : ∀ m : ℕ, ∀ c : Fin n → R, c i0 = 1 →
      (Finset.univ.filter fun k : Fin n ↦ k ≠ i0 ∧ c k ≠ 0).card = m →
      ∀ (hc : c ≠ 0) (hc' : (∑ k : Fin n, μ (c k) • B' k) ≠ 0),
        σ (mk R c hc) = mk R' (∑ k : Fin n, μ (c k) • B' k) hc' from h _ c hc0 rfl _ _
  intro m; induction m with
  | zero =>
    intro c hc0 hcard hc hc'
    have hcz : ∀ k : Fin n, k ≠ i0 → c k = 0 := fun k hk ↦ by
      by_contra hck
      exact absurd hcard (Finset.card_pos.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hck⟩⟩).ne'
    have hceq : c = Pi.single i0 1 := funext fun k ↦ by
      by_cases hk : k = i0
      · subst hk; simp [hc0]
      · simp [hk, hcz k hk]
    have hsum : (∑ k : Fin n, μ (c k) • B' k) = B' i0 := by
      rw [Finset.sum_eq_single i0 (fun k _ hk ↦ by rw [hcz k hk, hμ0, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ i0) h), hc0, hμ1, one_smul]
    rw [show mk R c hc = mk R (Pi.single i0 1) (piSingle_ne_zero i0) by congr 1,
      show mk R' (∑ k : Fin n, μ (c k) • B' k) hc' = mk R' (B' i0) (B'.ne_zero i0) by congr 1,
      hB'_mk i0]
  | succ m ih =>
    intro c hc0 hcard hc hc'
    let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k ≠ i0 ∧ c k ≠ 0
    have hScard : S.card = m + 1 := hcard
    by_cases hm : m = 0
    · subst hm; rcases Finset.card_eq_one.mp hScard with ⟨p, hpS⟩
      have hp0 : p ≠ i0 := (Finset.mem_filter.mp (hpS ▸ Finset.mem_singleton_self p)).2.1
      have hcz : ∀ k : Fin n, k ≠ i0 → k ≠ p → c k = 0 := fun k hk0 hkp ↦ by
        by_contra hck
        exact hkp (Finset.mem_singleton.mp
          (hpS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hck⟩))
      have hceq : c = Pi.single i0 1 + c p • Pi.single p 1 := funext fun k ↦ by
        by_cases hk0 : k = i0
        · subst hk0; simp [hc0, hp0.symm]
        · by_cases hkp : k = p
          · subst hkp; simp [hk0]
          · simp [hk0, hkp, hcz k hk0 hkp]
      have hsum : (∑ k : Fin n, μ (c k) • B' k) = B' i0 + μ (c p) • B' p := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hc0, hμ1, one_smul]; congr 1
        exact Finset.sum_eq_single p
          (fun k hk hkp ↦ by rw [hcz k (Finset.mem_erase.mp hk).1 hkp, hμ0, zero_smul])
          (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩) h)
      rw [show mk R c hc = mk R (Pi.single i0 1 + c p • Pi.single p 1)
            (piSingle_add_ne_zero hp0.symm (c p)) by congr 1,
        show mk R' (∑ k : Fin n, μ (c k) • B' k) hc' = mk R' (B' i0 + μ (c p) • B' p)
            (basis_add_smul_ne_zero B' hp0.symm (μ (c p))) by congr 1]
      exact hμ p hp0 (c p)
    · rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨p, hpS, q, hqS, hpq⟩
      have step : ∀ r ∈ S, ∃ d : R', ∃ hne :
          (∑ k : Fin n, μ (Function.update c r 0 k) • B' k) + d • B' r ≠ 0,
          σ (mk R c hc) =
            mk R' ((∑ k : Fin n, μ (Function.update c r 0 k) • B' k) + d • B' r) hne := by
        intro r hrS
        have hr0 : r ≠ i0 := (Finset.mem_filter.mp hrS).2.1
        let cr : Fin n → R := Function.update c r 0
        have hcr0 : cr i0 = 1 := by simp [cr, hr0.symm, hc0]
        have hcr_ne : cr ≠ 0 := fun h ↦ one_ne_zero (hcr0 ▸ congrFun h i0)
        have hcr'_ne : (∑ k : Fin n, μ (cr k) • B' k) ≠ 0 :=
          sum_basis_ne_zero B' (k := i0) (by rw [hcr0, hμ1]; exact one_ne_zero)
        have hSr : Finset.univ.filter (fun k : Fin n ↦ k ≠ i0 ∧ cr k ≠ 0) = S.erase r := by
          ext k; by_cases hkr : k = r <;> simp [S, cr, hkr]
        have hih_r : σ (mk R cr hcr_ne) = mk R' (∑ k : Fin n, μ (cr k) • B' k) hcr'_ne :=
          ih cr hcr0 (by rw [hSr, Finset.card_erase_of_mem hrS, hScard]; omega) hcr_ne hcr'_ne
        have hcol_r' := hσ.collinear_all (by
          rw [collinear_mk_iff]
          exact ⟨1, c r, funext fun k ↦ by by_cases hkr : k = r <;> simp [cr, hkr]⟩ :
          Collinear (mk R c hc) (mk R cr hcr_ne) (mk R (Pi.single r 1) (piSingle_ne_zero r)))
        rw [hih_r, hB'_mk r, ← mk_rep (σ (mk R c hc)), collinear_mk_iff] at hcol_r'
        rcases hcol_r' with ⟨a, b, hab⟩
        have ha0 : a ≠ 0 := by
          rintro rfl; rw [zero_smul, zero_add] at hab
          have heq : σ (mk R c hc) = σ (mk R (Pi.single r 1) (piSingle_ne_zero r)) := by
            rw [hB'_mk r, ← mk_rep (σ (mk R c hc))]; exact (mk_eq_mk_iff' _ _ _ _).2 ⟨b, hab⟩
          obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (σ.injective heq)
          have h0' := congrFun ht i0; simp [hr0.symm, hc0] at h0'
        have hmul : a • ((∑ k : Fin n, μ (cr k) • B' k) + (a⁻¹ * b) • B' r) =
            (σ (mk R c hc)).rep := by rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha0]; exact hab
        have hne : (∑ k : Fin n, μ (cr k) • B' k) + (a⁻¹ * b) • B' r ≠ 0 := fun h0 ↦ by
          rw [h0, smul_zero] at hmul; exact (σ (mk R c hc)).rep_ne_zero hmul.symm
        exact ⟨a⁻¹ * b, hne, by
          rw [← mk_rep (σ (mk R c hc))]; exact (mk_eq_mk_iff' _ _ _ _).2 ⟨a, hmul⟩⟩
      rcases step p hpS with ⟨dp, hnep, hσp⟩; rcases step q hqS with ⟨dq, hneq, hσq⟩
      have hp0 : p ≠ i0 := (Finset.mem_filter.mp hpS).2.1
      have hq0 : q ≠ i0 := (Finset.mem_filter.mp hqS).2.1
      obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (hσp.symm.trans hσq)
      have ht0 := congrArg (fun x ↦ B'.equivFun x i0) ht
      have htp := congrArg (fun x ↦ B'.equivFun x p) ht
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, equivFun_sum_basis,
        Module.Basis.equivFun_self, hp0, hq0, hpq.symm, Function.update_self,
        Function.update_of_ne hp0.symm, Function.update_of_ne hq0.symm, Function.update_of_ne hpq,
        hc0, hμ0, hμ1, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at ht0 htp
      rw [ht0, one_mul] at htp
      have hvec : (∑ k : Fin n, μ (Function.update c p 0 k) • B' k) + dp • B' p =
          ∑ k : Fin n, μ (c k) • B' k := by
        apply B'.equivFun.injective; ext k
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          equivFun_sum_basis, Module.Basis.equivFun_self]
        by_cases hkp : k = p
        · subst hkp; simp [hμ0, htp]
        · simp [hkp, Ne.symm hkp]
      rw [hσp]; congr 1

/-- **Lemma 6 (`lem6_first_coord_zero`)**: For any nonzero `c : Fin n → R` with `c 0 = 0`,
`σ ⟨c⟩ = ⟨∑ k, μ (c k) • B' k⟩`. -/
theorem lem6_first_coord_zero (hμ_eq0 : ∀ r : R, μ r = 0 ↔ r = 0)
    (c : Fin n → R) (hc : c ≠ 0) (hc0 : c ⟨0, by omega⟩ = 0) :
    ∃ hc' : (∑ k : Fin n, μ (c k) • B' k) ≠ 0,
      σ (mk R c hc) = mk R' (∑ k : Fin n, μ (c k) • B' k) hc' := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  have ⟨j, hj⟩ : ∃ j : Fin n, c j ≠ 0 := by by_contra h; push Not at h; exact hc (funext h)
  refine ⟨sum_basis_ne_zero B' (k := j) (fun h ↦ hj ((hμ_eq0 (c j)).1 h)), ?_⟩
  let S : Finset (SemifieldProjectivization R (Fin n → R)) :=
    (Finset.univ.erase i0).image fun k ↦ mk R (Pi.single k 1) (piSingle_ne_zero k)
  have hrep_in : (mk R c hc).rep ∈ Submodule.span R
      (SemifieldProjectivization.rep '' (S : Set (SemifieldProjectivization R (Fin n → R)))) := by
    obtain ⟨t, ht⟩ := exists_smul_eq_mk_rep (R := R) c hc
    rw [← ht, Units.smul_def]; refine Submodule.smul_mem _ _ ?_
    have hc_sum : c = ∑ k ∈ Finset.univ.erase i0, c k • Pi.single k (1 : R) := by
      ext m; by_cases hm : m = i0
      · subst hm; rw [hc0]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        exact (Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1.symm]).symm
      · simp [Finset.sum_apply, Pi.single_apply, Finset.mem_erase, hm]
    rw [hc_sum]; refine Submodule.sum_mem _ fun k hk ↦ ?_
    let pk := mk R (Pi.single k (1 : R) : Fin n → R) (piSingle_ne_zero k)
    obtain ⟨u, hu⟩ :=
      exists_smul_eq_mk_rep (R := R) (Pi.single k (1 : R) : Fin n → R) (piSingle_ne_zero k)
    have hmem : pk.rep ∈ Submodule.span R (SemifieldProjectivization.rep '' (↑S : Set _)) :=
      Submodule.subset_span ⟨pk,
        by simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨k, hk, rfl⟩, rfl⟩
    rw [show (Pi.single k (1 : R) : Fin n → R) = ((u⁻¹ : Rˣ) : R) • pk.rep by
      rw [← Units.smul_def, ← hu, inv_smul_smul], smul_smul]
    exact Submodule.smul_mem _ _ hmem
  have himg_le : Submodule.span R' (SemifieldProjectivization.rep '' (σ '' (↑S : Set _))) ≤
      Submodule.span R' (B' '' ((Finset.univ.erase i0 : Finset (Fin n)) : Set (Fin n))) := by
    rw [Submodule.span_le]; rintro x ⟨p', ⟨p, hpS, rfl⟩, rfl⟩
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hpS
    rcases hpS with ⟨k, hk, rfl⟩; rw [hB'_mk k]
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep (R := R') (B' k) (B'.ne_zero k)
    rw [← hu, Units.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hw0 : B'.equivFun (σ (mk R c hc)).rep i0 = 0 := by
    have hmem := himg_le (lem1_span_image hσ S hrep_in)
    rw [Submodule.mem_span_image_iff_exists_fun] at hmem
    rcases hmem with ⟨t, ht, f, hf⟩; rw [← hf]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp (ht k.2)).1), mul_zero]
  let c1 : Fin n → R := Function.update c i0 1; have hc1_0 : c1 i0 = 1 := by simp [c1]
  have hc1_ne : c1 ≠ 0 := fun h ↦ one_ne_zero (hc1_0 ▸ congrFun h i0)
  have h5 := lem5_first_coord_one hn hσ B' hB'_mk μ hμ0 hμ1 hμ c1 hc1_0
  have hcol' := hσ.collinear_all (by
    rw [collinear_mk_iff]; refine ⟨1, 1, funext fun k ↦ ?_⟩
    by_cases hk : k = i0
    · subst hk; simp [c1, show c i0 = 0 from hc0]
    · simp [c1, hk] :
    Collinear (mk R c1 hc1_ne) (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) (mk R c hc))
  rw [h5, hB'_mk i0, ← mk_rep (σ (mk R c hc)), collinear_mk_iff] at hcol'
  rcases hcol' with ⟨a, b, hab⟩
  have hvec : b • (σ (mk R c hc)).rep = ∑ k : Fin n, μ (c k) • B' k := by
    apply B'.equivFun.injective; ext k
    rw [map_smul, Pi.smul_apply, smul_eq_mul, equivFun_sum_basis]
    by_cases hk : k = i0
    · subst hk; rw [hw0, mul_zero, hc0, hμ0]
    · simpa [map_add, map_smul, equivFun_sum_basis, hk, c1] using
        congrArg (fun x ↦ B'.equivFun x k) hab
  rw [← mk_rep (σ (mk R c hc))]; exact ((mk_eq_mk_iff' _ _ _ _).2 ⟨b, hvec⟩).symm

/-- **Lemma 7 (`lem7_map_add`)**: The coordinate map `μ` preserves addition. -/
theorem lem7_map_add (hμ_eq0 : ∀ r : R, μ r = 0 ↔ r = 0) (c d : R) : μ (c + d) = μ c + μ d := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fin_mk_ne (by omega) (by omega) (by decide)
  have h02 : i0 ≠ i2 := fin_mk_ne (by omega) (by omega) (by decide)
  have h12 : i1 ≠ i2 := fin_mk_ne (by omega) (by omega) (by decide)
  let u : Fin n → R := Pi.single i0 1 + (c + d) • Pi.single i1 1 + Pi.single i2 1
  let v : Fin n → R := Pi.single i0 1 + c • Pi.single i1 1
  let w : Fin n → R := d • Pi.single i1 1 + Pi.single i2 1
  have hu0 : u i0 = 1 := by simp [u, h01, h02]
  have hv0 : v i0 = 1 := by simp [v, h01]
  have hw0 : w i0 = 0 := by simp [w, h01, h02]
  have hu : u ≠ 0 := fun h ↦ one_ne_zero (hu0 ▸ congrFun h i0)
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (hv0 ▸ congrFun h i0)
  have hw : w ≠ 0 := fun h ↦ by have := congrFun h i2; simp [w, h12.symm] at this
  have h5u := lem5_first_coord_one hn hσ B' hB'_mk μ hμ0 hμ1 hμ u hu0
  have h5v := lem5_first_coord_one hn hσ B' hB'_mk μ hμ0 hμ1 hμ v hv0
  obtain ⟨_, h6w⟩ := lem6_first_coord_zero hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0 w hw hw0
  have hcol' := hσ.collinear_all (by
    rw [collinear_mk_iff]; refine ⟨1, 1, funext fun k ↦ ?_⟩
    simp only [u, v, w, one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, add_assoc] :
    Collinear (mk R u hu) (mk R v hv) (mk R w hw))
  rw [h5u, h5v, h6w, collinear_mk_iff] at hcol'; rcases hcol' with ⟨a, b, hab⟩
  have h0' := congrArg (fun x ↦ B'.equivFun x i0) hab
  have h1' := congrArg (fun x ↦ B'.equivFun x i1) hab
  have h2' := congrArg (fun x ↦ B'.equivFun x i2) hab
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    equivFun_sum_basis] at h0' h1' h2'
  have hv1 : v i1 = c := by simp [v, h01.symm]
  have hv2 : v i2 = 0 := by simp [v, h02.symm, h12.symm]
  have hw1 : w i1 = d := by simp [w, h12]
  have hw2 : w i2 = 1 := by simp [w, h12.symm]
  have hu1 : u i1 = c + d := by simp [u, h01.symm, h12]
  have hu2 : u i2 = 1 := by simp [u, h02.symm, h12.symm]
  rw [hv0, hw0, hu0, hμ1, hμ0, mul_one, mul_zero, add_zero] at h0'
  rw [hv2, hw2, hu2, hμ0, hμ1, mul_zero, mul_one, zero_add] at h2'
  rw [hv1, hw1, hu1, h0', h2', one_mul, one_mul] at h1'; exact h1'.symm

/-- **Lemma 8 (`lem8_map_mul`)**: The coordinate map `μ` preserves multiplication. -/
theorem lem8_map_mul (hμ_eq0 : ∀ r : R, μ r = 0 ↔ r = 0) (c d : R) : μ (c * d) = μ c * μ d := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fin_mk_ne (by omega) (by omega) (by decide)
  have h02 : i0 ≠ i2 := fin_mk_ne (by omega) (by omega) (by decide)
  have h12 : i1 ≠ i2 := fin_mk_ne (by omega) (by omega) (by decide)
  let u : Fin n → R := Pi.single i0 1 + (c * d) • Pi.single i1 1 + c • Pi.single i2 1
  let w : Fin n → R := d • Pi.single i1 1 + Pi.single i2 1
  have hu0 : u i0 = 1 := by simp [u, h01, h02]
  have hw0 : w i0 = 0 := by simp [w, h01, h02]
  have hu : u ≠ 0 := fun h ↦ one_ne_zero (hu0 ▸ congrFun h i0)
  have hw : w ≠ 0 := fun h ↦ by have := congrFun h i2; simp [w, h12.symm] at this
  have h5u := lem5_first_coord_one hn hσ B' hB'_mk μ hμ0 hμ1 hμ u hu0
  obtain ⟨_, h6w⟩ := lem6_first_coord_zero hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0 w hw hw0
  have hcol' := hσ.collinear_all (by
    rw [collinear_mk_iff]; refine ⟨1, c, funext fun k ↦ ?_⟩
    simp only [u, w, one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_assoc]
    rw [add_assoc] :
    Collinear (mk R u hu) (mk R (Pi.single i0 1) (piSingle_ne_zero i0)) (mk R w hw))
  rw [h5u, hB'_mk i0, h6w, collinear_mk_iff] at hcol'; rcases hcol' with ⟨a, b, hab⟩
  have h1' := congrArg (fun x ↦ B'.equivFun x i1) hab
  have h2' := congrArg (fun x ↦ B'.equivFun x i2) hab
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, equivFun_sum_basis,
    Module.Basis.equivFun_self, h01, h02, ↓reduceIte, mul_zero, zero_add] at h1' h2'
  have hw1 : w i1 = d := by simp [w, h12]
  have hw2 : w i2 = 1 := by simp [w, h12.symm]
  have hu1 : u i1 = c * d := by simp [u, h01.symm, h12]
  have hu2 : u i2 = c := by simp [u, h02.symm, h12.symm]
  rw [hw2, hu2, hμ1, mul_one] at h2'; rw [hw1, hu1, h2'] at h1'; exact h1'.symm

/-- **Lemma 9 (`lem9RingEquiv`)**: The coordinate map `μ` is a semiring isomorphism `R ≃+* R'`. -/
noncomputable def lem9RingEquiv (hμ_eq0 : ∀ r : R, μ r = 0 ↔ r = 0) : R ≃+* R' :=
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fin_mk_ne (by omega) (by omega) (by decide)
  let φ : R →+* R' :=
    { toFun := μ, map_zero' := hμ0, map_one' := hμ1,
      map_add' := lem7_map_add hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0,
      map_mul' := lem8_map_mul hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0 }
  have hbij : Function.Bijective φ := by
    refine ⟨fun c d hcd ↦ ?_, fun r' ↦ ?_⟩
    · change μ c = μ d at hcd
      have heq : σ (mk R (Pi.single i0 1 + c • Pi.single i1 1) (piSingle_add_ne_zero h10.symm c)) =
          σ (mk R (Pi.single i0 1 + d • Pi.single i1 1) (piSingle_add_ne_zero h10.symm d)) := by
        rw [hμ i1 h10 c, hμ i1 h10 d]; congr 1; simp [hcd]
      obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (σ.injective heq)
      have ht0 := congrFun ht i0; have ht1 := congrFun ht i1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h10.symm, mul_one, mul_zero,
        add_zero, zero_add] at ht0 ht1
      rw [ht0, one_mul] at ht1; exact ht1.symm
    · let p' : SemifieldProjectivization R' (Fin n → R') :=
        mk R' (B' i0 + r' • B' i1) (basis_add_smul_ne_zero B' h10.symm r')
      let p := σ.symm p'
      have hσu : σ (mk R p.rep p.rep_ne_zero) = p' := by rw [mk_rep]; exact σ.apply_symm_apply p'
      by_cases hu0 : p.rep i0 = 0
      · obtain ⟨hne', h6⟩ :=
          lem6_first_coord_zero hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0 p.rep p.rep_ne_zero hu0
        obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (h6.symm.trans hσu)
        have h0' := congrArg (fun x ↦ B'.equivFun x i0) ht
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, equivFun_sum_basis,
          Module.Basis.equivFun_self, h10, ↓reduceIte, mul_one, mul_zero, add_zero, hu0, hμ0] at h0'
        rw [h0', zero_smul] at ht; exact absurd ht.symm hne'
      · let c : Fin n → R := (p.rep i0)⁻¹ • p.rep
        have hc0 : c i0 = 1 := by simp [c, inv_mul_cancel₀ hu0]
        have hc : c ≠ 0 := fun h ↦ one_ne_zero (hc0 ▸ congrFun h i0)
        have hmk : mk R c hc = mk R p.rep p.rep_ne_zero :=
          mk_smul_of_ne_zero (inv_ne_zero hu0) p.rep p.rep_ne_zero
        have h5 := lem5_first_coord_one hn hσ B' hB'_mk μ hμ0 hμ1 hμ c hc0
        obtain ⟨t, ht⟩ := (mk_eq_mk_iff' _ _ _ _).1 (h5.symm.trans (by rw [hmk, hσu]))
        have h0' := congrArg (fun x ↦ B'.equivFun x i0) ht
        have h1' := congrArg (fun x ↦ B'.equivFun x i1) ht
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, equivFun_sum_basis,
          Module.Basis.equivFun_self, h10, h10.symm, ↓reduceIte, mul_one, mul_zero, add_zero,
          zero_add, hc0, hμ1] at h0' h1'
        rw [h0', one_mul] at h1'; exact ⟨c i1, h1'.symm⟩
  RingEquiv.ofBijective φ hbij

/-- Evaluation of `lem9RingEquiv` agrees with `μ`. -/
@[simp] theorem lem9_ringEquiv_apply (hμ_eq0 : ∀ r : R, μ r = 0 ↔ r = 0) (c : R) :
    lem9RingEquiv hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0 c = μ c :=
  RingEquiv.ofBijective_apply _ _ c

omit hn σ hσ hB'_mk μ hμ0 hμ1 hμ in
/-- **Lemma 10**: The semiring semi-linear equivalence `c ↦ ∑ k, μEquiv (c k) • B' k`. -/
noncomputable def lem10SemilinearEquiv (μEquiv : R ≃+* R') :
    (Fin n → R) ≃ₛₗ[μEquiv.toRingHom] (Fin n → R') where
  toFun c := ∑ k : Fin n, μEquiv (c k) • B' k
  invFun w k := μEquiv.symm (B'.equivFun w k)
  left_inv c := funext fun k ↦ by
    dsimp only; rw [equivFun_sum_basis, RingEquiv.symm_apply_apply]
  right_inv w := by simp only [RingEquiv.apply_symm_apply]; exact B'.sum_equivFun w
  map_add' c₁ c₂ := by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe,
      mul_smul, Finset.smul_sum]

omit hn σ hσ hB'_mk μ hμ0 hμ1 hμ in
/-- Evaluation of `lem10SemilinearEquiv`. -/
@[simp] theorem lem10_semilinearEquiv_apply (μEquiv : R ≃+* R') (c : Fin n → R) :
    lem10SemilinearEquiv B' μEquiv c = ∑ k : Fin n, μEquiv (c k) • B' k := by rfl

/-- **Lemma 10 (`lem10_semilinearEquiv_induces`)**: `lem10SemilinearEquiv` induces `σ` on
`SemifieldProjectivization`. -/
theorem lem10_semilinearEquiv_induces (hμ_eq0 : ∀ r : R, μ r = 0 ↔ r = 0) :
    semilinearMapEquiv
      (lem10SemilinearEquiv B' (lem9RingEquiv hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0)) = σ := by
  let μEquiv := lem9RingEquiv hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0
  let i0 : Fin n := ⟨0, by omega⟩
  ext p; induction p using SemifieldProjectivization.ind with | h u hu =>
  rw [semilinearMapEquiv_mk]
  by_cases hu0 : u i0 = 0
  · obtain ⟨_, h6⟩ := lem6_first_coord_zero hn hσ B' hB'_mk μ hμ0 hμ1 hμ hμ_eq0 u hu hu0
    have hvec : lem10SemilinearEquiv B' μEquiv u = ∑ k : Fin n, μ (u k) • B' k := by
      simp only [lem10_semilinearEquiv_apply, μEquiv, lem9_ringEquiv_apply]
    rw [h6]; congr 1
  · let c : Fin n → R := (u i0)⁻¹ • u
    have hc0 : c i0 = 1 := by simp [c, inv_mul_cancel₀ hu0]
    have hc : c ≠ 0 := fun h ↦ one_ne_zero (hc0 ▸ congrFun h i0)
    have hmk : mk R c hc = mk R u hu := mk_smul_of_ne_zero (inv_ne_zero hu0) u hu
    rw [← hmk, lem5_first_coord_one hn hσ B' hB'_mk μ hμ0 hμ1 hμ c hc0]
    refine (mk_eq_mk_iff' _ _ _ _).2 ⟨μEquiv (u i0), ?_⟩
    have hvec : ∑ k : Fin n, μ (c k) • B' k = lem10SemilinearEquiv B' μEquiv c := by
      simp only [lem10_semilinearEquiv_apply, μEquiv, lem9_ringEquiv_apply]
    rw [hvec, show μEquiv (u i0) = μEquiv.toRingHom (u i0) from rfl,
      ← (lem10SemilinearEquiv B' μEquiv).map_smulₛₗ (u i0) c]
    congr 1; simp [c, smul_smul, mul_inv_cancel₀ hu0]

end SharedCoordMap

end TenLemmaChain

/-! ### Unified Fundamental Theorem of Projective Geometry over Commutative Semifields -/

section MainTheorem

variable {R R' V V' : Type*} [Semifield R] [Semifield R']
variable [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R' V']

private lemma exists_semilinearEquiv_pi {n : ℕ} (hn : 3 ≤ n)
    {σ : SemifieldProjectivization R (Fin n → R) ≃ SemifieldProjectivization R' (Fin n → R')}
    (hσ : IsCollineation σ) :
    ∃ (μ : R ≃+* R') (e : (Fin n → R) ≃ₛₗ[μ.toRingHom] (Fin n → R')),
      semilinearMapEquiv e = σ := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fin_mk_ne (by omega) (by omega) (by decide)
  let B' := rescaledBasis (by omega) hσ; have hB'_mk := rescaledBasis_mk (by omega) hσ
  have hB'_add : ∀ k : Fin n, (hk : k ≠ i0) →
      σ (mk R (Pi.single i0 1 + Pi.single k 1)
          (by simpa using piSingle_add_ne_zero hk.symm (1 : R))) =
        mk R' (B' i0 + B' k) (by simpa using basis_add_smul_ne_zero B' hk.symm (1 : R')) :=
    fun k hk ↦ rescaledBasis_add_mk (by omega) hσ hk
  obtain ⟨μ, hμ1_prop, _⟩ := lem3_unique_coord_map (by omega) hσ B' hB'_mk i1 h10
  have hμ_all : ∀ (i : Fin n) (hi : i ≠ i0) (c : R),
      σ (mk R (Pi.single i0 1 + c • Pi.single i 1) (piSingle_add_ne_zero hi.symm c)) =
        mk R' (B' i0 + μ c • B' i) (basis_add_smul_ne_zero B' hi.symm (μ c)) := by
    intro i hi c; by_cases hi1 : i = i1
    · subst hi1; exact hμ1_prop c
    · obtain ⟨μᵢ, hμᵢ, _⟩ := lem3_unique_coord_map (by omega) hσ B' hB'_mk i hi
      rw [← lem4_coord_map_indep hn hσ B' hB'_mk hB'_add hi h10 hi1 hμᵢ hμ1_prop]; exact hμᵢ c
  rcases coord_map_zero_one_eq_zero (by omega) B' hB'_mk hB'_add h10 hμ1_prop with
    ⟨hμ0, hμ1, hμ_eq0⟩
  let μEquiv := lem9RingEquiv hn hσ B' hB'_mk μ hμ0 hμ1 hμ_all hμ_eq0
  exact ⟨μEquiv, lem10SemilinearEquiv B' μEquiv,
    lem10_semilinearEquiv_induces hn hσ B' hB'_mk μ hμ0 hμ1 hμ_all hμ_eq0⟩

/-- **Fundamental Theorem of Projective Geometry over Commutative Semifields**
(`thm:tropicalfund`): Every one-way collineation `σ` between projective spaces of equal finite
free rank `n ≥ 3` over commutative semifields `R` and `R'` is induced by a semiring isomorphism
`μ : R ≃+* R'` and a semiring semi-linear equivalence `e : V ≃ₛₗ[μ.toRingHom] V'` (definitionally
`SemiringSemilinearEquiv μ V V'`). -/
theorem thm_tropicalfund {n : ℕ} (hn : 3 ≤ n)
    (b : Module.Basis (Fin n) R V) (b' : Module.Basis (Fin n) R' V')
    {σ : SemifieldProjectivization R V ≃ SemifieldProjectivization R' V'}
    (hσ : IsCollineation σ) :
    ∃ (μ : R ≃+* R') (e : V ≃ₛₗ[μ.toRingHom] V'), semilinearMapEquiv e = σ := by
  let Φ₁ := semilinearMapEquiv b.equivFun.symm; let Φ₂ := semilinearMapEquiv b'.equivFun
  let σ' := (Φ₁.trans σ).trans Φ₂
  have hσ' : IsCollineation σ' := isCollineation_trans
    (isCollineation_trans (semilinearMapEquiv_isCollineation b.equivFun.symm) hσ)
    (semilinearMapEquiv_isCollineation b'.equivFun)
  obtain ⟨μ, e', he'⟩ := exists_semilinearEquiv_pi hn hσ'
  let e : V ≃ₛₗ[μ.toRingHom] V' := (b.equivFun.trans e').trans b'.equivFun.symm
  refine ⟨μ, e, ?_⟩; ext p; induction p using SemifieldProjectivization.ind with | h v hv =>
  have hbv : b.equivFun v ≠ 0 := by simpa using b.equivFun.injective.ne hv
  have h1 := congrArg (fun T ↦ T (mk R (b.equivFun v) hbv)) he'
  have hΦ₁ : Φ₁ (mk R (b.equivFun v) hbv) = mk R v hv := by simp [Φ₁]
  have hσ'_app : σ' (mk R (b.equivFun v) hbv) = Φ₂ (σ (mk R v hv)) := by
    simp only [σ', Equiv.trans_apply, hΦ₁]
  rw [hσ'_app, semilinearMapEquiv_mk] at h1
  have h2 := congrArg Φ₂.symm h1; rw [Equiv.symm_apply_apply] at h2
  rw [← h2, semilinearMapEquiv_mk]
  simp only [Φ₂, semilinearMapEquiv_symm, semilinearMapEquiv_mk, e, LinearEquiv.trans_apply]

/-- Scaling a semiring semi-linear equivalence on the domain by a unit `α : Rˣ` yields a semiring
semi-linear equivalence with respect to the same `μ`. -/
def smulSemiringSemilinearEquiv {μ : R ≃+* R'} (e : V ≃ₛₗ[μ.toRingHom] V') (α : Rˣ) :
    V ≃ₛₗ[μ.toRingHom] V' := (LinearEquiv.smulOfUnit α (M := V)).trans e

/-- Evaluation of `smulSemiringSemilinearEquiv`. -/
@[simp] theorem smulSemiringSemilinearEquiv_apply {μ : R ≃+* R'} (e : V ≃ₛₗ[μ.toRingHom] V')
    (α : Rˣ) (v : V) : smulSemiringSemilinearEquiv e α v = e ((α : R) • v) := by rfl

/-- **Scalar invariance (`thm_tropicalfund_smul`)**: For every unit `α : Rˣ`, scaling `e` by `α`
yields a semiring semi-linear equivalence inducing the same collineation on
`SemifieldProjectivization`. -/
theorem thm_tropicalfund_smul {μ : R ≃+* R'} (e : V ≃ₛₗ[μ.toRingHom] V') (α : Rˣ) :
    semilinearMapEquiv (smulSemiringSemilinearEquiv e α) = semilinearMapEquiv e :=
  semilinearMapEquiv_smul_unit e α

/-- **Uniqueness (`thm_tropicalfund_unique`)**: Over any commutative semifields `R, R'` with a
basis of rank `n ≥ 2` (in particular `n ≥ 3`), two semiring semi-linear equivalences `(μ₁, e₁)`
and `(μ₂, e₂)` inducing the same collineation satisfy `μ₁ = μ₂` and `e₂ v = e₁ (α • v)` for a
fixed unit `α : Rˣ`. -/
theorem thm_tropicalfund_unique {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) R V)
    {μ₁ μ₂ : R ≃+* R'} {e₁ : V ≃ₛₗ[μ₁.toRingHom] V'} {e₂ : V ≃ₛₗ[μ₂.toRingHom] V'}
    (heq : semilinearMapEquiv e₁ = semilinearMapEquiv e₂) :
    μ₁ = μ₂ ∧ ∃ α : Rˣ, ∀ v : V, e₂ v = e₁ ((α : R) • v) := by
  let τ : R ≃+* R := μ₂.trans μ₁.symm; let f : V → V := fun v ↦ e₁.symm (e₂ v)
  have hf_add : ∀ x y : V, f (x + y) = f x + f y := fun x y ↦ by simp only [f, map_add]
  have hf_smul : ∀ (r : R) (x : V), f (r • x) = τ r • f x := fun r x ↦ by
    simp only [f, τ, RingEquiv.trans_apply]; rw [e₂.map_smulₛₗ, e₁.symm.map_smulₛₗ]; rfl
  have hf_prop : ∀ v : V, v ≠ 0 → ∃ c : Rˣ, f v = (c : R) • v := fun v hv ↦ by
    have h1 := congrArg (fun T ↦ T (mk R v hv)) heq
    rw [semilinearMapEquiv_mk, semilinearMapEquiv_mk] at h1
    obtain ⟨u', hu'⟩ := (mk_eq_mk_iff _ _ _ _).1 h1
    have he2 : e₂ v = (u'⁻¹ : R'ˣ) • e₁ v := by rw [← hu', inv_smul_smul]
    refine ⟨Units.map μ₁.symm.toMonoidHom u'⁻¹, ?_⟩
    simp only [f, he2, Units.smul_def, Units.coe_map]
    rw [e₁.symm.map_smulₛₗ, e₁.symm_apply_apply]; rfl
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fin_mk_ne (by omega) (by omega) (by decide)
  choose c hc using fun i : Fin n ↦ hf_prop (b i) (b.ne_zero i)
  have hc_const : ∀ i : Fin n, c i = c i0 := fun i ↦ by
    by_cases hi : i = i0
    · rw [hi]
    · have hsum_ne : b i0 + b i ≠ 0 := fun h0 ↦ by
        have h := congrArg (fun x ↦ b.equivFun x i0) h0
        simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply, Module.Basis.equivFun_self,
          hi, ↓reduceIte, add_zero] at h; exact one_ne_zero h
      obtain ⟨d, hd⟩ := hf_prop (b i0 + b i) hsum_ne
      have hEq : (c i0 : R) • b i0 + (c i : R) • b i = (d : R) • (b i0 + b i) := by
        rw [← hc i0, ← hc i, ← hf_add, hd]
      have h0' := congrArg (fun x ↦ b.equivFun x i0) hEq
      have hi' := congrArg (fun x ↦ b.equivFun x i) hEq
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Module.Basis.equivFun_self, hi, Ne.symm hi, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add] at h0' hi'
      exact Units.ext (hi'.trans h0'.symm)
  have hτ : ∀ r : R, τ r = r := fun r ↦ by
    have hsum_ne : b i0 + r • b i1 ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun x ↦ b.equivFun x i0) h0
      simp only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Module.Basis.equivFun_self, h10, ↓reduceIte, mul_zero, add_zero] at h
      exact one_ne_zero h
    obtain ⟨d, hd⟩ := hf_prop (b i0 + r • b i1) hsum_ne
    have hEq : (c i0 : R) • b i0 + (τ r * (c i0 : R)) • b i1 =
        (d : R) • b i0 + ((d : R) * r) • b i1 := by
      calc (c i0 : R) • b i0 + (τ r * (c i0 : R)) • b i1
          = f (b i0) + τ r • f (b i1) := by rw [hc i0, hc i1, hc_const i1, mul_smul]
        _ = f (b i0 + r • b i1) := by rw [hf_add, hf_smul]
        _ = (d : R) • (b i0 + r • b i1) := hd
        _ = (d : R) • b i0 + ((d : R) * r) • b i1 := by rw [smul_add, smul_smul]
    have h0' := congrArg (fun x ↦ b.equivFun x i0) hEq
    have h1' := congrArg (fun x ↦ b.equivFun x i1) hEq
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, h10, h10.symm, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h0' h1'
    rw [← h0', mul_comm (τ r)] at h1'; exact mul_left_cancel₀ (c i0).ne_zero h1'
  have hμ_eq : μ₁ = μ₂ := by ext r; simpa [τ] using (congrArg μ₁ (hτ r)).symm
  refine ⟨hμ_eq, c i0, fun v ↦ ?_⟩
  have hfv : f v = (c i0 : R) • v := by
    conv_lhs => rw [← b.sum_equivFun v]
    have hsum_f : ∀ s : Finset (Fin n), f (∑ i ∈ s, b.equivFun v i • b i) =
        ∑ i ∈ s, (b.equivFun v i * (c i0 : R)) • b i := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, f, map_zero]
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, hf_add, ih, hf_smul, hτ, hc k,
          hc_const k, smul_smul]
    rw [hsum_f Finset.univ]; conv_rhs => rw [← b.sum_equivFun v, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  have h := congrArg e₁ hfv; dsimp only [f] at h; rwa [e₁.apply_symm_apply] at h

/-- Every one-way collineation of a free semifield projective space of rank `n ≥ 3` has a
collineation inverse. -/
theorem isCollineation_symm_of_basis {n : ℕ} (hn : 3 ≤ n)
    (b : Module.Basis (Fin n) R V) (b' : Module.Basis (Fin n) R' V')
    {σ : SemifieldProjectivization R V ≃ SemifieldProjectivization R' V'}
    (hσ : IsCollineation σ) : IsCollineation σ.symm := by
  obtain ⟨μ, e, rfl⟩ := thm_tropicalfund hn b b' hσ
  rw [semilinearMapEquiv_symm]; exact semilinearMapEquiv_isCollineation e.symm

/-- **Lemma 1 (`lem:lem1`) for free semifield projective spaces of equal rank `n ≥ 3`**:
`σ` preserves and reflects membership in finite spans. -/
theorem lem1_span_image_iff_of_basis {n : ℕ} (hn : 3 ≤ n)
    (b : Module.Basis (Fin n) R V) (b' : Module.Basis (Fin n) R' V')
    {σ : SemifieldProjectivization R V ≃ SemifieldProjectivization R' V'}
    (hσ : IsCollineation σ)
    (S : Finset (SemifieldProjectivization R V)) (p : SemifieldProjectivization R V) :
    (σ p).rep ∈ Submodule.span R' (rep '' (σ '' (S : Set (SemifieldProjectivization R V)))) ↔
    p.rep ∈ Submodule.span R (rep '' (S : Set (SemifieldProjectivization R V))) :=
  lem1_span_image_iff hσ (isCollineation_symm_of_basis hn b b' hσ) S p

/-- Non-vacuity instantiation of `thm_tropicalfund` on the tropical projective plane
`SemifieldProjectivization (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ))`. -/
theorem thm_tropicalfund_tropical_plane
    {σ : SemifieldProjectivization (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ)) ≃
      SemifieldProjectivization (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ))}
    (hσ : IsCollineation σ) :
    ∃ (μ : MaxTropical (WithBot ℝ) ≃+* MaxTropical (WithBot ℝ))
      (e : (Fin 3 → MaxTropical (WithBot ℝ)) ≃ₛₗ[μ.toRingHom]
        (Fin 3 → MaxTropical (WithBot ℝ))),
      semilinearMapEquiv e = σ :=
  thm_tropicalfund (le_refl 3) (Pi.basisFun (MaxTropical (WithBot ℝ)) (Fin 3))
    (Pi.basisFun (MaxTropical (WithBot ℝ)) (Fin 3)) hσ
end MainTheorem

section SemifieldProjectiveGroups
variable (R V : Type*) [Semifield R] [AddCommMonoid V] [Module R V]
/-- The group `Aut(ℙ(V))` of two-way collineations of `SemifieldProjectivization R V`.
For free semimodules of rank `n ≥ 3`, `isCollineation_symm_of_basis` shows that every one-way
collineation automatically lies in `SemifieldCollineationAut R V`. -/
@[ext] structure SemifieldCollineationAut where
  /-- The underlying permutation of `SemifieldProjectivization R V`. -/
  toEquiv : Equiv.Perm (SemifieldProjectivization R V)
  /-- Forward collinearity preservation. -/
  isCollineation : IsCollineation toEquiv
  /-- Backward collinearity preservation. -/
  symm_isCollineation : IsCollineation toEquiv.symm
variable {R V}
instance SemifieldCollineationAut.instGroup : Group (SemifieldCollineationAut R V) where
  mul g₁ g₂ := ⟨g₁.toEquiv * g₂.toEquiv, isCollineation_trans g₂.isCollineation g₁.isCollineation,
    isCollineation_trans g₁.symm_isCollineation g₂.symm_isCollineation⟩
  one := ⟨1, isCollineation_refl, isCollineation_refl⟩
  inv g := ⟨g.toEquiv⁻¹, g.symm_isCollineation, g.isCollineation⟩
  mul_assoc _ _ _ := SemifieldCollineationAut.ext (mul_assoc _ _ _)
  one_mul _ := SemifieldCollineationAut.ext (one_mul _)
  mul_one _ := SemifieldCollineationAut.ext (mul_one _)
  inv_mul_cancel _ := SemifieldCollineationAut.ext (inv_mul_cancel _)

/-- Multiplication in `SemifieldCollineationAut` acts on underlying permutations. -/
@[simp] theorem SemifieldCollineationAut.toEquiv_mul (g₁ g₂ : SemifieldCollineationAut R V) :
    (g₁ * g₂).toEquiv = g₁.toEquiv * g₂.toEquiv := by rfl
/-- The identity of `SemifieldCollineationAut` has underlying permutation `1`. -/
@[simp] theorem SemifieldCollineationAut.toEquiv_one :
    (1 : SemifieldCollineationAut R V).toEquiv = 1 := by rfl
/-- Inversion in `SemifieldCollineationAut` is permutation inversion. -/
@[simp] theorem SemifieldCollineationAut.toEquiv_inv (g : SemifieldCollineationAut R V) :
    g⁻¹.toEquiv = g.toEquiv⁻¹ := by rfl

/-- Construct a `SemifieldCollineationAut` from any one-way collineation on a free semimodule of
rank `n ≥ 3`. -/
def SemifieldCollineationAut.ofOneWayOfBasis {n : ℕ} (hn : 3 ≤ n)
    (b : Module.Basis (Fin n) R V) (σ : Equiv.Perm (SemifieldProjectivization R V))
    (hσ : IsCollineation σ) : SemifieldCollineationAut R V :=
  ⟨σ, hσ, isCollineation_symm_of_basis hn b b hσ⟩

variable (R V)

/-- The group `π'(V)` of semiring semi-linear automorphisms of `V` over `R`. -/
structure SemifieldSemilinearAut where
  /-- The underlying semiring automorphism `μ : R ≃+* R`. -/
  ringEquiv : R ≃+* R
  /-- The underlying semiring semi-linear equivalence `V ≃ₛₗ[μ.toRingHom] V`. -/
  linearEquiv : V ≃ₛₗ[ringEquiv.toRingHom] V

variable {R V}

/-- Extensionality for `SemifieldSemilinearAut`. -/
@[ext] theorem SemifieldSemilinearAut.ext {g₁ g₂ : SemifieldSemilinearAut R V}
    (hμ : g₁.ringEquiv = g₂.ringEquiv)
    (hf : ∀ x : V, g₁.linearEquiv x = g₂.linearEquiv x) : g₁ = g₂ := by
  cases g₁; cases g₂; dsimp only at hμ hf; subst hμ; congr; exact LinearEquiv.ext hf

/-- Composition of semiring semi-linear automorphisms `(g₁, g₂) ↦ g₁ ∘ g₂`. -/
def SemifieldSemilinearAut.comp (g₁ g₂ : SemifieldSemilinearAut R V) :
    SemifieldSemilinearAut R V :=
  ⟨g₂.ringEquiv.trans g₁.ringEquiv,
    { toFun := fun x ↦ g₁.linearEquiv (g₂.linearEquiv x)
      invFun := fun y ↦ g₂.linearEquiv.symm (g₁.linearEquiv.symm y)
      left_inv := fun x ↦ by
        dsimp only; rw [g₁.linearEquiv.symm_apply_apply, g₂.linearEquiv.symm_apply_apply]
      right_inv := fun y ↦ by
        dsimp only; rw [g₂.linearEquiv.apply_symm_apply, g₁.linearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by rw [g₂.linearEquiv.map_smulₛₗ, g₁.linearEquiv.map_smulₛₗ]; rfl }⟩

/-- The semiring automorphism of `SemifieldSemilinearAut.comp g₁ g₂`. -/
@[simp] theorem SemifieldSemilinearAut.comp_ringEquiv (g₁ g₂ : SemifieldSemilinearAut R V) :
    (SemifieldSemilinearAut.comp g₁ g₂).ringEquiv = g₂.ringEquiv.trans g₁.ringEquiv := by rfl
/-- The underlying map of `SemifieldSemilinearAut.comp g₁ g₂`. -/
@[simp] theorem SemifieldSemilinearAut.comp_linearEquiv_apply (g₁ g₂ : SemifieldSemilinearAut R V)
    (x : V) : (SemifieldSemilinearAut.comp g₁ g₂).linearEquiv x =
      g₁.linearEquiv (g₂.linearEquiv x) := by rfl

instance SemifieldSemilinearAut.instGroup : Group (SemifieldSemilinearAut R V) where
  mul := SemifieldSemilinearAut.comp
  one := ⟨RingEquiv.refl R, LinearEquiv.refl R V⟩
  inv g := ⟨g.ringEquiv.symm, g.linearEquiv.symm⟩
  mul_assoc g₁ g₂ g₃ := SemifieldSemilinearAut.ext
    (by change ((g₁.comp g₂).comp g₃).ringEquiv = (g₁.comp (g₂.comp g₃)).ringEquiv
        ext c; simp [SemifieldSemilinearAut.comp_ringEquiv])
    (fun x ↦ by
      change ((g₁.comp g₂).comp g₃).linearEquiv x = (g₁.comp (g₂.comp g₃)).linearEquiv x
      repeat rw [SemifieldSemilinearAut.comp_linearEquiv_apply])
  one_mul g := SemifieldSemilinearAut.ext
    (by change (comp ⟨RingEquiv.refl R, LinearEquiv.refl R V⟩ g).ringEquiv = _
        ext c; simp [SemifieldSemilinearAut.comp_ringEquiv])
    (fun x ↦ by change (comp ⟨RingEquiv.refl R, LinearEquiv.refl R V⟩ g).linearEquiv x = _
                rw [SemifieldSemilinearAut.comp_linearEquiv_apply]; rfl)
  mul_one g := SemifieldSemilinearAut.ext
    (by change (comp g ⟨RingEquiv.refl R, LinearEquiv.refl R V⟩).ringEquiv = _
        ext c; simp [SemifieldSemilinearAut.comp_ringEquiv])
    (fun x ↦ by change (comp g ⟨RingEquiv.refl R, LinearEquiv.refl R V⟩).linearEquiv x = _
                rw [SemifieldSemilinearAut.comp_linearEquiv_apply]; rfl)
  inv_mul_cancel g := SemifieldSemilinearAut.ext
    (by change (comp ⟨g.ringEquiv.symm, g.linearEquiv.symm⟩ g).ringEquiv = _
        ext c; rw [SemifieldSemilinearAut.comp_ringEquiv]; exact g.ringEquiv.symm_apply_apply c)
    (fun x ↦ by change (comp ⟨g.ringEquiv.symm, g.linearEquiv.symm⟩ g).linearEquiv x = _
                rw [SemifieldSemilinearAut.comp_linearEquiv_apply]
                exact g.linearEquiv.symm_apply_apply x)

/-- The semiring automorphism of a product in `SemifieldSemilinearAut`. -/
@[simp] theorem SemifieldSemilinearAut.ringEquiv_mul (g₁ g₂ : SemifieldSemilinearAut R V) :
    (g₁ * g₂).ringEquiv = g₂.ringEquiv.trans g₁.ringEquiv := by rfl
/-- The underlying map of a product in `SemifieldSemilinearAut`. -/
@[simp] theorem SemifieldSemilinearAut.linearEquiv_mul_apply (g₁ g₂ : SemifieldSemilinearAut R V)
    (x : V) : (g₁ * g₂).linearEquiv x = g₁.linearEquiv (g₂.linearEquiv x) := by rfl
/-- The identity of `SemifieldSemilinearAut` has trivial semiring automorphism. -/
@[simp] theorem SemifieldSemilinearAut.ringEquiv_one :
    (1 : SemifieldSemilinearAut R V).ringEquiv = RingEquiv.refl R := by rfl
/-- The identity of `SemifieldSemilinearAut` acts as the identity on `V`. -/
@[simp] theorem SemifieldSemilinearAut.linearEquiv_one_apply (x : V) :
    (1 : SemifieldSemilinearAut R V).linearEquiv x = x := by rfl
/-- The inverse in `SemifieldSemilinearAut` has the inverse semiring automorphism. -/
@[simp] theorem SemifieldSemilinearAut.ringEquiv_inv (g : SemifieldSemilinearAut R V) :
    g⁻¹.ringEquiv = g.ringEquiv.symm := by rfl
/-- The inverse in `SemifieldSemilinearAut` acts as the inverse map on `V`. -/
@[simp] theorem SemifieldSemilinearAut.linearEquiv_inv_apply (g : SemifieldSemilinearAut R V)
    (x : V) : g⁻¹.linearEquiv x = g.linearEquiv.symm x := by rfl

variable (R V)

/-- The group homomorphism `Rˣ →* SemifieldSemilinearAut R V` sending a unit `α` to the scalar
homothety `x ↦ α • x`. -/
def semifieldScalarAut : Rˣ →* SemifieldSemilinearAut R V where
  toFun u := ⟨RingEquiv.refl R, LinearEquiv.smulOfUnit u (M := V)⟩
  map_one' := SemifieldSemilinearAut.ext (by simp) fun x ↦ by
    rw [SemifieldSemilinearAut.linearEquiv_one_apply]; exact one_smul R x
  map_mul' u v := SemifieldSemilinearAut.ext (by ext; simp) fun x ↦ by
    rw [SemifieldSemilinearAut.linearEquiv_mul_apply]; exact mul_smul (u : R) (v : R) x

/-- The semiring automorphism of `semifieldScalarAut R V u` is `RingEquiv.refl R`. -/
@[simp] theorem semifieldScalarAut_ringEquiv (u : Rˣ) :
    (semifieldScalarAut R V u).ringEquiv = RingEquiv.refl R := by rfl
/-- Evaluation of `semifieldScalarAut R V u` on a vector `x : V`. -/
@[simp] theorem semifieldScalarAut_linearEquiv_apply (u : Rˣ) (x : V) :
    (semifieldScalarAut R V u).linearEquiv x = (u : R) • x := by rfl

/-- The normal subgroup of `SemifieldSemilinearAut R V` consisting of unit scalar homotheties. -/
def semifieldScalarSubgroup : Subgroup (SemifieldSemilinearAut R V) :=
  (semifieldScalarAut R V).range
/-- Unfolding lemma for `semifieldScalarSubgroup`. -/
theorem semifieldScalarSubgroup_def :
    semifieldScalarSubgroup R V = (semifieldScalarAut R V).range := by rfl
/-- Membership characterization for `semifieldScalarSubgroup R V`. -/
@[simp] theorem mem_semifieldScalarSubgroup_iff {g : SemifieldSemilinearAut R V} :
    g ∈ semifieldScalarSubgroup R V ↔ ∃ u : Rˣ, semifieldScalarAut R V u = g := by rfl

instance semifieldScalarSubgroup.instNormal : (semifieldScalarSubgroup R V).Normal where
  conj_mem h hh g := by
    rcases hh with ⟨u, rfl⟩
    refine ⟨Units.map g.ringEquiv.toMonoidHom u,
      SemifieldSemilinearAut.ext (by ext c; simp) fun x ↦ ?_⟩
    simp only [semifieldScalarAut_linearEquiv_apply, SemifieldSemilinearAut.linearEquiv_mul_apply,
      SemifieldSemilinearAut.linearEquiv_inv_apply, Units.coe_map]
    rw [g.linearEquiv.map_smulₛₗ, g.linearEquiv.apply_symm_apply]; rfl

/-- The projective semiring semi-linear automorphism group `Pπ'(V) = π'(V) ⧸ Rˣ`. -/
abbrev ProjectiveSemifieldSemilinearAut : Type _ :=
  SemifieldSemilinearAut R V ⧸ semifieldScalarSubgroup R V

/-- The canonical group homomorphism `π'(V) →* Aut(ℙ(V))` sending a semiring semi-linear
automorphism to the collineation it induces on `SemifieldProjectivization R V`. -/
def toSemifieldCollineationAut : SemifieldSemilinearAut R V →* SemifieldCollineationAut R V where
  toFun g := ⟨semilinearMapEquiv g.linearEquiv, semilinearMapEquiv_isCollineation g.linearEquiv,
    by rw [semilinearMapEquiv_symm]; exact semilinearMapEquiv_isCollineation g.linearEquiv.symm⟩
  map_one' := SemifieldCollineationAut.ext (semilinearMapEquiv_refl (R := R) (M := V))
  map_mul' g₁ g₂ := by
    apply SemifieldCollineationAut.ext; ext p
    induction p using SemifieldProjectivization.ind with | h v hv =>
    simp only [SemifieldCollineationAut.toEquiv_mul, Equiv.Perm.mul_apply]
    change semilinearMapEquiv (g₁ * g₂).linearEquiv (mk R v hv) =
      semilinearMapEquiv g₁.linearEquiv (semilinearMapEquiv g₂.linearEquiv (mk R v hv))
    rw [semilinearMapEquiv_mk, semilinearMapEquiv_mk, semilinearMapEquiv_mk]; rfl

/-- Evaluation of `toSemifieldCollineationAut` on the underlying equivalence. -/
@[simp] theorem toSemifieldCollineationAut_toEquiv (g : SemifieldSemilinearAut R V) :
    (toSemifieldCollineationAut R V g).toEquiv = semilinearMapEquiv g.linearEquiv := by rfl

/-- For a free semimodule with a basis of rank `n ≥ 2`, the kernel of
`toSemifieldCollineationAut R V` is `semifieldScalarSubgroup R V`. -/
theorem ker_toSemifieldCollineationAut {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) R V) :
    (toSemifieldCollineationAut R V).ker = semifieldScalarSubgroup R V := by
  ext g; rw [MonoidHom.mem_ker, mem_semifieldScalarSubgroup_iff]; constructor
  · intro hg
    have heq : semilinearMapEquiv (LinearEquiv.refl R V) = semilinearMapEquiv g.linearEquiv := by
      rw [semilinearMapEquiv_refl]; exact (congrArg SemifieldCollineationAut.toEquiv hg).symm
    obtain ⟨hμ, u, hu⟩ := thm_tropicalfund_unique hn b (μ₁ := RingEquiv.refl R) heq
    exact ⟨u, SemifieldSemilinearAut.ext hμ fun x ↦ (hu x).symm⟩
  · rintro ⟨u, rfl⟩; apply SemifieldCollineationAut.ext; ext p
    induction p using SemifieldProjectivization.ind with | h v hv =>
    simp only [toSemifieldCollineationAut_toEquiv, SemifieldCollineationAut.toEquiv_one,
      Equiv.Perm.one_apply, semilinearMapEquiv_mk]
    exact (mk_eq_mk_iff' _ _ _ _).2 ⟨(u : R), rfl⟩

/-- For a free semimodule with a basis of rank `n ≥ 3`, `toSemifieldCollineationAut R V` is
surjective. -/
theorem surjective_toSemifieldCollineationAut {n : ℕ} (hn : 3 ≤ n) (b : Module.Basis (Fin n) R V) :
    Function.Surjective (toSemifieldCollineationAut R V) := fun σ ↦ by
  obtain ⟨μ, e, he⟩ := thm_tropicalfund hn b b σ.isCollineation
  exact ⟨⟨μ, e⟩, SemifieldCollineationAut.ext he⟩

/-- General version of the alternate Fundamental Theorem of Projective Geometry over commutative
semifields: for a free semimodule `V` of rank `n ≥ 3`, `Aut(ℙ(V)) ≃* Pπ'(V)`. -/
noncomputable def semifieldCollineationAutEquivProjectiveSemilinearAut {n : ℕ} (hn : 3 ≤ n)
    (b : Module.Basis (Fin n) R V) :
    SemifieldCollineationAut R V ≃* ProjectiveSemifieldSemilinearAut R V :=
  ((QuotientGroup.quotientMulEquivOfEq
      (ker_toSemifieldCollineationAut R V (le_trans (by decide) hn) b)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective (toSemifieldCollineationAut R V)
      (surjective_toSemifieldCollineationAut R V hn b))).symm

/-- The inverse of `semifieldCollineationAutEquivProjectiveSemilinearAut` maps the coset of `g` to
`toSemifieldCollineationAut R V g`. -/
@[simp] theorem semifieldCollineationAutEquivProjectiveSemilinearAut_symm_mk {n : ℕ} (hn : 3 ≤ n)
    (b : Module.Basis (Fin n) R V) (g : SemifieldSemilinearAut R V) :
    (semifieldCollineationAutEquivProjectiveSemilinearAut R V hn b).symm (QuotientGroup.mk g) =
      toSemifieldCollineationAut R V g := by rfl
end SemifieldProjectiveGroups

/-- **Alternate Fundamental Theorem of Projective Geometry over Commutative Semifields**
(`thm:alternatefund_trop`): For every commutative semifield `R` and `n ≥ 3`,
`Aut(ℙ(Rⁿ)) ≃* Pπ'(Rⁿ)` where `Pπ'(Rⁿ) = π'(Rⁿ) ⧸ Rˣ`. -/
noncomputable def thmAlternatefundTrop (R : Type*) [Semifield R] {n : ℕ} (hn : 3 ≤ n) :
    SemifieldCollineationAut R (Fin n → R) ≃* ProjectiveSemifieldSemilinearAut R (Fin n → R) :=
  semifieldCollineationAutEquivProjectiveSemilinearAut R (Fin n → R) hn (Pi.basisFun R (Fin n))
/-- The inverse of `thmAlternatefundTrop` sends the coset of `g` to
`toSemifieldCollineationAut R (Fin n → R) g`. -/
@[simp] theorem thm_alternatefund_trop_symm_mk (R : Type*) [Semifield R] {n : ℕ} (hn : 3 ≤ n)
    (g : SemifieldSemilinearAut R (Fin n → R)) :
    (thmAlternatefundTrop R hn).symm (QuotientGroup.mk g) =
      toSemifieldCollineationAut R (Fin n → R) g := by rfl
end Papers.arxiv_2108_01918
