module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03247.CyclicDecomp
public import Papers.arxiv_2106_03247.TrivialQuotient

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal Projections, `arrowProj`, and `O(D)` Equivariance

Projections and `O(D)`/`Mp2Z` equivariance properties for isotropic induction `arrowOp` and its
adjoint projection `arrowProj`, used in the irreducible decomposition of cyclic Weil
representations (Theorem 2.8 `\label{cycdecom}` of Shaul Zemel, *Integral Bases and Invariant
Vectors for Weil Representations*, `arXiv:2106.03247`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real TensorProduct MonoidAlgebra InnerProductSpace

universe u

/-! ## Inner-product complements and `arrowProj` -/

section InnerProjAndArrow

/-- Orthogonal complement of `K₁` inside `K₂` with respect to `A.weilInner`. -/
noncomputable def weilInnerOrth (A : FiniteQuadraticModule.{u})
    (K₁ K₂ : Submodule ℂ (A → ℂ)) : Submodule ℂ (A → ℂ) where
  carrier := {v ∈ K₂ | ∀ w ∈ K₁, A.weilInner w v = 0}
  zero_mem' := ⟨K₂.zero_mem, fun _ _ ↦ A.weilInner_zero_right _⟩
  add_mem' {u v} hu hv := ⟨K₂.add_mem hu.1 hv.1, fun w hw ↦ by
    rw [A.weilInner_add_right, hu.2 w hw, hv.2 w hw, add_zero]⟩
  smul_mem' c {v} hv := ⟨K₂.smul_mem c hv.1, fun w hw ↦ by
    rw [A.weilInner_smul_right, hv.2 w hw, mul_zero]⟩

/-- Membership criterion for `weilInnerOrth`. -/
@[simp] theorem mem_weilInnerOrth_iff (A : FiniteQuadraticModule.{u})
    (K₁ K₂ : Submodule ℂ (A → ℂ)) (v : A → ℂ) :
    v ∈ weilInnerOrth A K₁ K₂ ↔ v ∈ K₂ ∧ ∀ w ∈ K₁, A.weilInner w v = 0 := Iff.rfl

/-- Left orthogonal kernel `{u | A.weilInner u v = 0}` as a `ℂ`-submodule. -/
noncomputable def weilInnerLeftNull (A : FiniteQuadraticModule.{u}) (v : A → ℂ) :
    Submodule ℂ (A → ℂ) where
  carrier := {u | A.weilInner u v = 0}
  zero_mem' := A.weilInner_zero_left v
  add_mem' {a b} ha hb := by
    change A.weilInner (a + b) v = 0
    rw [A.weilInner_add_left, ha, hb, add_zero]
  smul_mem' c {u} hu := by
    change A.weilInner (c • u) v = 0
    rw [A.weilInner_smul_left, hu, mul_zero]

/-- Membership criterion for `weilInnerLeftNull`. -/
@[simp] theorem mem_weilInnerLeftNull_iff (A : FiniteQuadraticModule.{u}) (v u : A → ℂ) :
    u ∈ weilInnerLeftNull A v ↔ A.weilInner u v = 0 := Iff.rfl

/-- Linearity of `A.weilInner` in the right finite-sum argument. -/
theorem weilInner_sum_right {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (w : A → ℂ) (f : ι → A → ℂ) :
    A.weilInner w (∑ i ∈ s, f i) = ∑ i ∈ s, A.weilInner w (f i) := by
  cases nonempty_fintype A
  simpa only [A.weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using Finset.sum_comm

/-- Conjugate-linearity of `A.weilInner` in the left finite-sum argument. -/
theorem weilInner_sum_left {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → A → ℂ) (v : A → ℂ) :
    A.weilInner (∑ i ∈ s, f i) v = ∑ i ∈ s, A.weilInner (f i) v := by
  rw [← A.conj_weilInner, weilInner_sum_right, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ A.conj_weilInner v (f i)

/-- Orthogonal splitting `K₁ ⊔ weilInnerOrth A K₁ K₂ = K₂` when `K₁ ≤ K₂`. -/
theorem sup_weilInnerOrth_eq (A : FiniteQuadraticModule.{u})
    {K₁ K₂ : Submodule ℂ (A → ℂ)} (h : K₁ ≤ K₂) :
    K₁ ⊔ weilInnerOrth A K₁ K₂ = K₂ := by
  cases nonempty_fintype A
  refine le_antisymm (sup_le h fun _ hv ↦ hv.1) fun v hv ↦ ?_
  let e : EuclideanSpace ℂ A ≃ₗ[ℂ] (A → ℂ) := WithLp.linearEquiv 2 ℂ (A → ℂ)
  let E₁ : Submodule ℂ (EuclideanSpace ℂ A) := K₁.comap e.toLinearMap
  let E₂ : Submodule ℂ (EuclideanSpace ℂ A) := K₂.comap e.toLinearMap
  have hE : E₁ ≤ E₂ := Submodule.comap_mono h
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hE
  have hvE₂ : WithLp.toLp 2 v ∈ E₂ := by simpa [E₂, e] using hv
  rw [← hsup, Submodule.mem_sup] at hvE₂
  obtain ⟨y, hy, z, hz, hyz⟩ := hvE₂
  have heyz : e y + e z = v := by rw [← map_add, hyz]; rfl
  rw [← heyz]
  refine Submodule.add_mem_sup hy ⟨hz.2, fun w hw ↦ ?_⟩
  have hwE₁ : WithLp.toLp 2 w ∈ E₁ := by simpa [E₁, e] using hw
  have h0 : ⟪WithLp.toLp 2 w, z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' E₁ z).mp hz.1 _ hwE₁)
  have hinner : ⟪WithLp.toLp 2 w, z⟫_ℂ = A.weilInner w (e z) := by
    rw [show z = WithLp.toLp 2 (e z) from rfl, EuclideanSpace.inner_toLp_toLp, A.weilInner_eq_sum]
    dsimp [e]; simp [dotProduct, mul_comm]
  exact hinner ▸ h0

/-- Orthogonal projection onto `LinearMap.range (arrowOp A hH)` via `arrowOp` and
`isotropicRes`. -/
noncomputable def arrowProj (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  arrowOp A hH ∘ₗ ((√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH)

/-- Definitional formula expressing `arrowProj` in terms of `arrowOp` and `isotropicRes`. -/
theorem arrowProj_def (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) :
    arrowProj A hH = arrowOp A hH ∘ₗ ((√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH) := rfl

private lemma inv_sqrt_card_mul_inv_sqrt_mul_card (G : Type*) [Finite G] [Nonempty G] :
    (√(Nat.card G) : ℂ)⁻¹ * ((√(Nat.card G) : ℂ)⁻¹ * (Nat.card G : ℂ)) = 1 := by
  have hsq : (√(Nat.card G) : ℂ) * (√(Nat.card G) : ℂ) = (Nat.card G : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
  have hne : (√(Nat.card G) : ℂ) ≠ 0 := by simp [Nat.card_pos.ne']
  rw [← hsq]; field_simp

/-- Evaluation of `arrowProj A hH v` at `x ∈ H⊥` as the `H`-coset average. -/
theorem arrowProj_apply_of_mem (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    [Fintype H] (hH : A.IsIsotropic H) (v : A → ℂ)
    {x : A} (hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    arrowProj A hH v x = (Nat.card H : ℂ)⁻¹ * ∑ γ : H, v (x + γ) := by
  rw [arrowProj_def, LinearMap.comp_apply, arrowOp_def, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, A.isotropicInd_apply_of_mem hH _ hx, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, A.isotropicRes_orthogonalQuotientMk_eq_sum hH v ⟨x, hx⟩, ← mul_assoc,
    ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]

/-- Evaluation of `arrowProj A hH v` outside `H⊥` is `0`. -/
@[simp] theorem arrowProj_apply_of_notMem (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (v : A → ℂ)
    {x : A} (hx : x ∉ A.toFiniteBilinearModule.orthogonalComplement H) :
    arrowProj A hH v x = 0 := by
  rw [arrowProj_def, LinearMap.comp_apply, arrowOp_def, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, A.isotropicInd_apply_of_notMem hH _ hx, mul_zero]

/-- `arrowOp A hH` is injective. -/
theorem arrowOp_injective (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) : Function.Injective (arrowOp A hH) := by
  have hne : (√(Nat.card H) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by simp [Nat.card_pos.ne'])
  intro φ ψ h
  rw [arrowOp_def, LinearMap.smul_apply, LinearMap.smul_apply] at h
  exact A.isotropicInd_injective hH (smul_right_injective (A → ℂ) hne h)

/-- Adjoint relation for `arrowOp` on the left of `weilInner`. -/
theorem weilInner_arrowOp_left (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (φ : A.orthogonalQuotient H hH → ℂ) (v : A → ℂ) :
    A.weilInner (arrowOp A hH φ) v =
      (A.orthogonalQuotient H hH).weilInner φ ((√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH v) := by
  rw [arrowOp_def, LinearMap.smul_apply, weilInner_smul_left, A.weilInner_isotropicInd,
    map_inv₀, conj_ofReal, weilInner_smul_right]

/-- `arrowProj A hH` is self-adjoint with respect to `A.weilInner`. -/
theorem weilInner_arrowProj_left (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (u v : A → ℂ) :
    A.weilInner (arrowProj A hH u) v = A.weilInner u (arrowProj A hH v) := by
  have h1 : A.weilInner (arrowProj A hH u) v =
      (A.orthogonalQuotient H hH).weilInner ((√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH u)
        ((√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH v) :=
    weilInner_arrowOp_left A hH _ v
  have h2 : A.weilInner (arrowProj A hH v) u =
      (A.orthogonalQuotient H hH).weilInner ((√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH v)
        ((√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH u) :=
    weilInner_arrowOp_left A hH _ u
  rw [h1, ← (A.orthogonalQuotient H hH).conj_weilInner, ← h2, A.conj_weilInner]

/-- `arrowProj A hH ∘ₗ arrowOp A hH = arrowOp A hH`. -/
@[simp] theorem arrowProj_comp_arrowOp (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) : arrowProj A hH ∘ₗ arrowOp A hH = arrowOp A hH := by
  ext φ x
  have hres := DFunLike.congr_fun (A.isotropicRes_comp_isotropicInd hH) φ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hres
  let : Nonempty H := ⟨0⟩
  conv_lhs =>
    rw [LinearMap.comp_apply, arrowProj_def, LinearMap.comp_apply, LinearMap.smul_apply,
      arrowOp_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul (A.isotropicRes hH),
      hres, map_smul (A.isotropicInd hH), map_smul (A.isotropicInd hH),
      map_smul (A.isotropicInd hH), smul_smul, smul_smul, smul_smul, mul_assoc, mul_assoc,
      inv_sqrt_card_mul_inv_sqrt_mul_card, mul_one]
  rw [arrowOp_def, LinearMap.smul_apply]

/-- `arrowProj A hH v = v` if and only if `v ∈ LinearMap.range (arrowOp A hH)`. -/
theorem arrowProj_eq_self_iff (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (v : A → ℂ) :
    arrowProj A hH v = v ↔ v ∈ LinearMap.range (arrowOp A hH) := by
  refine ⟨fun h ↦ ⟨(√(Nat.card H) : ℂ)⁻¹ • A.isotropicRes hH v, h⟩, ?_⟩
  rintro ⟨φ, rfl⟩
  exact DFunLike.congr_fun (arrowProj_comp_arrowOp A hH) φ

/-- Explicit function-level characterization of `LinearMap.range (arrowOp A hH)`. -/
theorem mem_range_arrowOp_iff (A : FiniteQuadraticModule.{u}) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (v : A → ℂ) :
    v ∈ LinearMap.range (arrowOp A hH) ↔
      (∀ x ∉ A.toFiniteBilinearModule.orthogonalComplement H, v x = 0) ∧
        (∀ x : A, ∀ γ ∈ H, v (x + γ) = v x) := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨fun x hx ↦ ?_, fun x γ hγ ↦ ?_⟩
    · rw [arrowOp_def, LinearMap.smul_apply, Pi.smul_apply, A.isotropicInd_apply_of_notMem hH _ hx,
        smul_zero]
    · simp only [arrowOp_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
      · have hxγ : x + γ ∈ A.toFiniteBilinearModule.orthogonalComplement H :=
          (A.toFiniteBilinearModule.orthogonalComplement H).add_mem hx
            (hH.le_orthogonalComplement A hγ)
        rw [A.isotropicInd_apply_of_mem hH _ hxγ, A.isotropicInd_apply_of_mem hH _ hx]
        have hmk : A.orthogonalQuotientMk H hH ⟨x + γ, hxγ⟩ =
            A.orthogonalQuotientMk H hH ⟨x, hx⟩ := by
          rw [A.orthogonalQuotientMk_eq_iff H hH]
          simpa only [add_sub_cancel_left] using hγ
        rw [hmk]
      · have hxγ : x + γ ∉ A.toFiniteBilinearModule.orthogonalComplement H := fun hm ↦ hx <| by
          simpa only [add_sub_cancel_right] using
            (A.toFiniteBilinearModule.orthogonalComplement H).sub_mem hm
              (hH.le_orthogonalComplement A hγ)
        rw [A.isotropicInd_apply_of_notMem hH _ hxγ, A.isotropicInd_apply_of_notMem hH _ hx]
  · rintro ⟨hsupp, hinv⟩
    rw [← arrowProj_eq_self_iff]
    cases nonempty_fintype H
    ext x
    by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
    · rw [arrowProj_apply_of_mem A hH v hx]
      have hconst : ∀ h : H, v (x + h) = v x := fun h ↦ hinv x h.1 h.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    · rw [arrowProj_apply_of_notMem A hH v hx, hsupp x hx]

/-- For `H = ⊥`, `arrowOp A A.isIsotropic_bot` is surjective (`range = ⊤`). -/
@[simp] theorem range_arrowOp_bot (A : FiniteQuadraticModule.{u}) :
    LinearMap.range (arrowOp A A.isIsotropic_bot) = ⊤ := by
  rw [eq_top_iff]; intro v _
  rw [mem_range_arrowOp_iff]; refine ⟨fun x hx ↦ ?_, fun x γ hγ ↦ ?_⟩
  · exfalso; exact hx (by simp)
  · rw [AddSubgroup.mem_bot.mp hγ, add_zero]

/-- `cyclicSubgroup A 1` is quadratically isotropic. -/
theorem isIsotropic_cyclicSubgroup_one (A : FiniteQuadraticModule.{u}) :
    A.IsIsotropic (cyclicSubgroup A 1) := by
  rw [cyclicSubgroup_one]; exact A.isIsotropic_bot

/-- Monotonicity of `LinearMap.range (arrowOp A ·)`: if `J ≤ H`, then
`range (↑_H) ≤ range (↑_J)`. -/
theorem range_arrowOp_mono (A : FiniteQuadraticModule.{u}) {J H : AddSubgroup A}
    (hJ : A.IsIsotropic J) (hH : A.IsIsotropic H) (hJH : J ≤ H) :
    LinearMap.range (arrowOp A hH) ≤ LinearMap.range (arrowOp A hJ) := by
  intro v hv
  rw [mem_range_arrowOp_iff] at hv ⊢
  exact ⟨fun x hx ↦
      hv.1 x fun hxH ↦ hx (A.toFiniteBilinearModule.orthogonalComplement_anti hJH hxH),
    fun x γ hγ ↦ hv.2 x γ (hJH hγ)⟩

/-- `arrowProj A hH` commutes with `weilRep hA ξ`. -/
theorem weilRep_comp_arrowProj {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) (ξ : Mp2Z) :
    weilRep hA ξ ∘ₗ arrowProj A hH = arrowProj A hH ∘ₗ weilRep hA ξ := by
  rw [arrowProj_def, ← LinearMap.comp_assoc, weilRep_comp_arrowOp hA hH ξ, LinearMap.comp_assoc,
    LinearMap.comp_smul, ← A.isotropicRes_comp_weilRep hA hH ξ, ← LinearMap.smul_comp,
    ← LinearMap.comp_assoc]

/-- `A.orthogonalAction g` is unitary with respect to `A.weilInner`. -/
theorem weilInner_orthogonalAction (A : FiniteQuadraticModule.{u})
    (g : orthogonalGroup A) (u v : A → ℂ) :
    A.weilInner (A.orthogonalAction g u) (A.orthogonalAction g v) = A.weilInner u v := by
  cases nonempty_fintype A
  rw [weilInner_eq_sum, weilInner_eq_sum]
  exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x ↦ by
    simp [MulAction.toPerm_apply]

/-- Adjoint relation for `A.orthogonalAction g` on `A.weilInner`. -/
theorem weilInner_orthogonalAction_right (A : FiniteQuadraticModule.{u})
    (g : orthogonalGroup A) (u v : A → ℂ) :
    A.weilInner u (A.orthogonalAction g v) = A.weilInner (A.orthogonalAction g⁻¹ u) v := by
  rw [← weilInner_orthogonalAction A g⁻¹ u (A.orthogonalAction g v), ← LinearMap.comp_apply,
    ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id,
    LinearMap.id_apply]

/-- `A.orthogonalAction g` acts on `A.weilE x` as `A.weilE (g • x)`. -/
theorem orthogonalAction_weilE (A : FiniteQuadraticModule.{u})
    (g : orthogonalGroup A) (x : A) :
    A.orthogonalAction g (A.weilE x) = A.weilE (g • x) := by
  classical
  ext y
  rw [orthogonalAction_apply, A.weilE_apply, A.weilE_apply, inv_smul_eq_iff]

/-- Vectors transforming under distinct `O(D)` characters on cyclic `D` are orthogonal. -/
theorem weilInner_eq_zero_of_orthoChar_ne {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {φ₁ φ₂ : orthogonalGroup D →* ℂˣ} (hne : φ₁ ≠ φ₂)
    {v₁ v₂ : D → ℂ}
    (h₁ : ∀ g, D.orthogonalAction g v₁ = (φ₁ g : ℂ) • v₁)
    (h₂ : ∀ g, D.orthogonalAction g v₂ = (φ₂ g : ℂ) • v₂) :
    D.weilInner v₁ v₂ = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, φ₁ g ≠ φ₂ g := by
    by_contra h; push Not at h; exact hne (MonoidHom.ext h)
  have hinner := weilInner_orthogonalAction D g v₁ v₂
  rw [h₁ g, h₂ g, D.weilInner_smul_left, D.weilInner_smul_right] at hinner
  have hsq₁ := orthogonalGroup_char_sq_eq_one hD φ₁ g
  have hreal : starRingEnd ℂ (φ₁ g : ℂ) = (φ₁ g : ℂ) := by
    have hsqc : (φ₁ g : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq₁, Units.val_one]
    rcases sq_eq_one_iff.mp hsqc with h | h <;> simp [h]
  rw [hreal] at hinner
  have hmul_ne : (φ₁ g : ℂ) * (φ₂ g : ℂ) ≠ 1 := fun hm ↦ by
    have hu : φ₁ g * φ₂ g = 1 := Units.ext (by simpa using hm)
    have hinv : φ₂ g = (φ₁ g)⁻¹ := eq_inv_of_mul_eq_one_right hu
    have hinv1 : (φ₁ g)⁻¹ = φ₁ g := inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq₁)
    exact hg (hinv.trans hinv1).symm
  have hz : ((φ₁ g : ℂ) * (φ₂ g : ℂ) - 1) * D.weilInner v₁ v₂ = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hinner, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hmul_ne)

/-- Every `g : orthogonalGroup D` preserves `cyclicSubgroup D M` setwise. -/
theorem ortho_smul_mem_cyclicSubgroup_iff {D : FiniteQuadraticModule.{u}}
    (g : orthogonalGroup D) (M : ℕ) (x : D) :
    g • x ∈ cyclicSubgroup D M ↔ x ∈ cyclicSubgroup D M := by
  rw [mem_cyclicSubgroup_iff, mem_cyclicSubgroup_iff,
    show M • (g • x) = g.1 (M • x) from (map_nsmul g.1 M x).symm]
  exact g.1.map_eq_zero_iff

/-- Intertwining of `O(D)` with `arrowOp D hM_iso` along `orthoQuotientHom`. -/
theorem orthogonalAction_arrowOp {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    {M : ℕ} (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (g : orthogonalGroup D)
    (φ : D.orthogonalQuotient (cyclicSubgroup D M) hM_iso → ℂ) :
    D.orthogonalAction g (arrowOp D hM_iso φ) =
      arrowOp D hM_iso ((D.orthogonalQuotient (cyclicSubgroup D M) hM_iso).orthogonalAction
        (orthoQuotientHom hM_iso g) φ) := by
  ext x
  simp only [orthogonalAction_apply, arrowOp_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hgperp : g⁻¹ • x ∈ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M) ↔
      x ∈ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M) := by
    rw [D.toFiniteBilinearModule.mem_orthogonalComplement_iff,
      D.toFiniteBilinearModule.mem_orthogonalComplement_iff]
    constructor
    · intro hx γ hγ
      have h1 := hx (g⁻¹ • γ) ((ortho_smul_mem_cyclicSubgroup_iff g⁻¹ M γ).mpr hγ)
      rwa [D.pairing_smul] at h1
    · intro hx γ hγ
      have h1 := hx (g • γ) ((ortho_smul_mem_cyclicSubgroup_iff g M γ).mpr hγ)
      rw [← D.pairing_smul g (g⁻¹ • x) γ, smul_inv_smul]
      exact h1
  by_cases hx : x ∈ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M)
  · rw [D.isotropicInd_apply_of_mem hM_iso _ (hgperp.mpr hx),
      D.isotropicInd_apply_of_mem hM_iso _ hx, orthogonalAction_apply]
    congr 2; rw [← map_inv]
    change _ = (orthoQuotientHom hM_iso g⁻¹).1 _
    rw [orthoQuotientHom_mk]; rfl
  · rw [D.isotropicInd_apply_of_notMem hM_iso _ (mt hgperp.mp hx),
      D.isotropicInd_apply_of_notMem hM_iso _ hx]

/-- `D.orthogonalAction g` commutes with `arrowProj D hM_iso`. -/
theorem orthogonalAction_comp_arrowProj {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    {M : ℕ} (hM_iso : D.IsIsotropic (cyclicSubgroup D M)) (g : orthogonalGroup D) :
    D.orthogonalAction g ∘ₗ arrowProj D hM_iso = arrowProj D hM_iso ∘ₗ D.orthogonalAction g := by
  refine LinearMap.ext fun f ↦ eq_of_forall_weilInner_left_eq fun w ↦ ?_
  have hmem : ∀ (h : orthogonalGroup D) (u : D → ℂ),
      D.orthogonalAction h (arrowProj D hM_iso u) ∈ LinearMap.range (arrowOp D hM_iso) := by
    intro h u; rw [arrowProj_def, LinearMap.comp_apply, orthogonalAction_arrowOp]; exact ⟨_, rfl⟩
  calc D.weilInner w (D.orthogonalAction g (arrowProj D hM_iso f))
      = D.weilInner (arrowProj D hM_iso w) (D.orthogonalAction g (arrowProj D hM_iso f)) := by
          rw [weilInner_arrowProj_left, (arrowProj_eq_self_iff D hM_iso _).mpr (hmem g f)]
    _ = D.weilInner (D.orthogonalAction g⁻¹ (arrowProj D hM_iso w)) (arrowProj D hM_iso f) :=
          weilInner_orthogonalAction_right D g _ _
    _ = D.weilInner (D.orthogonalAction g⁻¹ (arrowProj D hM_iso w)) f := by
          rw [← weilInner_arrowProj_left, (arrowProj_eq_self_iff D hM_iso _).mpr (hmem g⁻¹ w)]
    _ = D.weilInner w (arrowProj D hM_iso (D.orthogonalAction g f)) := by
          rw [← weilInner_orthogonalAction_right D g, weilInner_arrowProj_left]

end InnerProjAndArrow

/-! ## Isometry, tensor, and product subgroup helpers -/

section TensorIsometryHelpers

/-- `isometryLinearEquiv e` preserves `weilInner`. -/
theorem weilInner_isometryLinearEquiv {A B : FiniteQuadraticModule.{u}}
    (e : Isometry A B) (f g : A → ℂ) :
    B.weilInner (isometryLinearEquiv e f) (isometryLinearEquiv e g) = A.weilInner f g := by
  cases nonempty_fintype A; cases nonempty_fintype B
  simp only [B.weilInner_eq_sum, A.weilInner_eq_sum, isometryLinearEquiv_apply]
  exact Fintype.sum_equiv e.symm.toLinearEquiv.toEquiv _ _ fun _ ↦ rfl

/-- Conjugation isomorphism `orthogonalGroup A ≃* orthogonalGroup B` along an isometry `e`. -/
noncomputable def orthoConjIso {A B : FiniteQuadraticModule.{u}} (e : Isometry A B) :
    orthogonalGroup A ≃* orthogonalGroup B where
  toFun g :=
    ⟨e.toLinearEquiv.symm.trans (g.1.trans e.toLinearEquiv),
     TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun y ↦ by
       rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
         QuadraticMap.IsometryEquiv.coe_toLinearEquiv, e.map_app,
         TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup g.2]
       exact e.symm.map_app y⟩
  invFun h :=
    ⟨e.toLinearEquiv.trans (h.1.trans e.toLinearEquiv.symm),
     TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ by
       rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
         show e.toLinearEquiv.symm _ = e.symm _ from rfl, e.symm.map_app,
         TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup h.2]
       exact e.map_app x⟩
  left_inv g := by ext x; simp [LinearEquiv.trans_apply]
  right_inv h := by ext y; simp [LinearEquiv.trans_apply]
  map_mul' g₁ g₂ := by
    ext y
    change e.toLinearEquiv ((g₁ * g₂).1 (e.toLinearEquiv.symm y)) =
      ((e.toLinearEquiv.symm.trans (g₁.1.trans e.toLinearEquiv)) *
        (e.toLinearEquiv.symm.trans (g₂.1.trans e.toLinearEquiv))) y
    rw [Subgroup.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    simp [LinearEquiv.trans_apply]

/-- `isometryLinearEquiv e` intertwines `orthogonalAction` along `orthoConjIso e`. -/
theorem orthogonalAction_isometryLinearEquiv {A B : FiniteQuadraticModule.{u}}
    (e : Isometry A B) (g : orthogonalGroup A) (f : A → ℂ) :
    B.orthogonalAction (orthoConjIso e g) (isometryLinearEquiv e f) =
      isometryLinearEquiv e (A.orthogonalAction g f) := by
  ext y; simp only [orthogonalAction_apply, isometryLinearEquiv_apply]
  have hinv : (orthoConjIso e g)⁻¹ • y = e (g⁻¹ • e.symm y) := by
    rw [← map_inv (orthoConjIso e) g]
    rfl
  rw [hinv, e.symm_apply_apply]

/-- `prodTensorEquiv D₁ D₂` intertwines `orthogonalAction` on `D₁.prod D₂`. -/
theorem orthogonalAction_prodTensorEquiv {D₁ D₂ : FiniteQuadraticModule.{u}}
    (hcop : Nat.Coprime (Nat.card D₁) (Nat.card D₂))
    (g₁ : orthogonalGroup D₁) (g₂ : orthogonalGroup D₂) (f₁ : D₁ → ℂ) (f₂ : D₂ → ℂ) :
    (D₁.prod D₂).orthogonalAction ((orthoGroupProdEquiv hcop).symm (g₁, g₂))
        (prodTensorEquiv D₁ D₂ (f₁ ⊗ₜ[ℂ] f₂)) =
      prodTensorEquiv D₁ D₂ ((D₁.orthogonalAction g₁ f₁) ⊗ₜ[ℂ] (D₂.orthogonalAction g₂ f₂)) := by
  ext ⟨x, y⟩
  have hinv : ((orthoGroupProdEquiv hcop).symm (g₁, g₂))⁻¹ • (x, y) = (g₁⁻¹ • x, g₂⁻¹ • y) := by
    change (((orthoGroupProdEquiv hcop).symm (g₁, g₂))⁻¹).1 (x, y) = (g₁⁻¹.1 x, g₂⁻¹.1 y)
    rw [← map_inv, Prod.inv_mk, orthoGroupProdEquiv_symm_apply]
  rw [orthogonalAction_apply, prodTensorEquiv_tmul, hinv, prodTensorEquiv_tmul,
    orthogonalAction_apply, orthogonalAction_apply]

/-- Tensor-product span of two submodules `S₁ ≤ V₁` and `S₂ ≤ V₂`. -/
noncomputable def tensorSub {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (S₁ : Submodule ℂ V₁) (S₂ : Submodule ℂ V₂) :
    Submodule ℂ (V₁ ⊗[ℂ] V₂) :=
  Submodule.span ℂ { z | ∃ v₁ ∈ S₁, ∃ v₂ ∈ S₂, z = v₁ ⊗ₜ[ℂ] v₂ }

/-- Definitional formula for `tensorSub`. -/
theorem tensorSub_def {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (S₁ : Submodule ℂ V₁) (S₂ : Submodule ℂ V₂) :
    tensorSub S₁ S₂ = Submodule.span ℂ { z | ∃ v₁ ∈ S₁, ∃ v₂ ∈ S₂, z = v₁ ⊗ₜ[ℂ] v₂ } := rfl

/-- Membership in `cyclicSubgroup D (M₁ * M₂)` splits across `isometryProdCyclicSubgroup`. -/
theorem mem_isometryProd_cyclicSubgroup_iff {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {m₁ m₂ : ℕ} (hm : m₁ * m₂ = Nat.card D) (hcop : Nat.Coprime m₁ m₂)
    {M₁ M₂ : ℕ} (hM₁ : M₁ ∣ m₁) (hM₂ : M₂ ∣ m₂)
    (x₁ : D.restrict (cyclicSubgroup D m₁)) (x₂ : D.restrict (cyclicSubgroup D m₂)) :
    isometryProdCyclicSubgroup D hD hm hcop (x₁, x₂) ∈ cyclicSubgroup D (M₁ * M₂) ↔
      x₁ ∈ cyclicSubgroup (D.restrict (cyclicSubgroup D m₁)) M₁ ∧
        x₂ ∈ cyclicSubgroup (D.restrict (cyclicSubgroup D m₂)) M₂ := by
  let eIso := isometryProdCyclicSubgroup D hD hm hcop
  have hgcd₁ : (M₁ * M₂).gcd m₁ = M₁ := by
    rw [mul_comm, Nat.gcd_mul_of_coprime_of_dvd (hcop.symm.coprime_dvd_left hM₂) hM₁]
  have hgcd₂ : (M₁ * M₂).gcd m₂ = M₂ := by
    rw [Nat.gcd_mul_of_coprime_of_dvd (hcop.coprime_dvd_left hM₁) hM₂]
  have h0 : (M₁ * M₂) • eIso (x₁, x₂) = 0 ↔ (M₁ * M₂) • (x₁, x₂) = 0 := by
    rw [← map_nsmul]
    exact ⟨fun h ↦ eIso.injective (h.trans (map_zero eIso).symm), fun h ↦ by rw [h, map_zero]⟩
  have hprod := cyclicSubgroup_prod_eq D m₁ m₂ (M₁ * M₂)
  dsimp only at hprod; rw [hgcd₁, hgcd₂] at hprod
  change (M₁ * M₂) • eIso (x₁, x₂) = 0 ↔ _; rw [h0]
  change (x₁, x₂) ∈ cyclicSubgroup
    ((D.restrict (cyclicSubgroup D m₁)).prod (D.restrict (cyclicSubgroup D m₂))) (M₁ * M₂) ↔ _
  rw [hprod]; rfl

/-- Isotropy of `cyclicSubgroup D (M₁ * M₂)` splits across coprime factors `m₁ * m₂ = |D|`. -/
theorem isIsotropic_prod_cyclicSubgroup_iff {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) {m₁ m₂ : ℕ} (hm : m₁ * m₂ = Nat.card D) (hcop : Nat.Coprime m₁ m₂)
    {M₁ M₂ : ℕ} (hM₁ : M₁ ∣ m₁) (hM₂ : M₂ ∣ m₂) :
    let D₁ := D.restrict (cyclicSubgroup D m₁)
    let D₂ := D.restrict (cyclicSubgroup D m₂)
    (D₁.IsIsotropic (cyclicSubgroup D₁ M₁) ∧ D₂.IsIsotropic (cyclicSubgroup D₂ M₂)) ↔
      D.IsIsotropic (cyclicSubgroup D (M₁ * M₂)) := by
  intro D₁ D₂
  let eIso := isometryProdCyclicSubgroup D hD hm hcop
  have hmem := mem_isometryProd_cyclicSubgroup_iff hD hm hcop hM₁ hM₂
  constructor
  · rintro ⟨h₁, h₂⟩; rw [D.isIsotropic_def]; intro z hz
    obtain ⟨⟨x₁, x₂⟩, hxz⟩ := eIso.surjective z
    change eIso (x₁, x₂) = z at hxz; subst hxz
    obtain ⟨hx₁, hx₂⟩ := (hmem x₁ x₂).mp hz
    rw [eIso.map_app, prod_quadratic, D₁.isIsotropic_def.mp h₁ x₁ hx₁,
      D₂.isIsotropic_def.mp h₂ x₂ hx₂, add_zero]
  · intro hL; rw [D₁.isIsotropic_def, D₂.isIsotropic_def]; refine ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩
    · have h1 := D.isIsotropic_def.mp hL (eIso (x₁, 0)) ((hmem x₁ 0).mpr ⟨hx₁, zero_mem _⟩)
      simpa [eIso.map_app] using h1
    · have h2 := D.isIsotropic_def.mp hL (eIso (0, x₂)) ((hmem 0 x₂).mpr ⟨zero_mem _, hx₂⟩)
      simpa [eIso.map_app] using h2

end TensorIsometryHelpers

end Papers.arxiv_2106_03247
