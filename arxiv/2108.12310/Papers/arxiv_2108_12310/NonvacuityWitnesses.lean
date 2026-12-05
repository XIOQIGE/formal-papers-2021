module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12310.WeylUnion
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Joint Non-Vacuity Witnesses for Sections 3 and 4

This module constructs genuine, non-`Subsingleton`, infinite-dimensional Banach/Hilbert space
witnesses verifying that all uniform-in-`μ` hypotheses (complements condition / relative regularity,
`IsEmbedded`, `IsStronglyEmbedded`, `IsIsoUpToFiniteDim`, guarded `IsEssentiallyEmbedded`, and
guarded infinite-deficiency / infinite-nullity conditions) across Sections 3 and 4 of
`arXiv:2108.12310` are jointly satisfiable on non-trivial operators with non-empty essential and
Weyl spectra `{0, 1}`:

- `nonvacuity_section3_joint_witness`: jointly witnesses Theorems 3.1, 3.3, 3.5, 3.7 and
  Corollaries 3.2, 3.4, 3.6, 3.8, 3.9, 3.10, 3.11 on $X_0 = X_1 = \ell^2(\mathbb{N}) \times
  \ell^2(\mathbb{N})$ with $D_0 = D_1 = P_{\ell^2(\mathbb{N})}$.
- `nonvacuity_section4_same_space_witness`: jointly witnesses Theorems 4.3, 4.7 and
  Corollaries 4.4, 4.8 on $X_0 = X_1 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$.
- `nonvacuity_leftWeyl_joint_witness`: jointly witnesses Theorem 4.1 and Corollaries 4.2, 4.9 on
  $X_0 = \ell^2(\mathbb{R}) \times \ell^2(\mathbb{R})$ and
  $X_1 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$.
- `nonvacuity_rightWeyl_joint_witness`: jointly witnesses Theorem 4.5 and Corollaries 4.6, 4.10 on
  $X_0 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ and
  $X_1 = \ell^2(\mathbb{R}) \times \ell^2(\mathbb{R})$.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open scoped ENNReal
open ContinuousLinearMap Filter Module Submodule

section NonvacuityHelpers

/-- Coordinate projection $(x, y) \mapsto (x, 0)$ on $H \times H$. -/
noncomputable def projFst (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (H × H) →L[ℂ] (H × H) :=
  (ContinuousLinearMap.id ℂ H).prodMap (0 : H →L[ℂ] H)

@[simp] private lemma projFst_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (x y : H) : projFst H (x, y) = (x, 0) := rfl

private lemma isRelativelyRegular_projFst_sub
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (μ : ℂ) :
    IsRelativelyRegular (projFst H - μ • 1) := by
  by_cases h0 : μ = 0
  · subst h0
    refine ⟨projFst H, ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
    simp
  · by_cases h1 : μ = 1
    · subst h1
      refine ⟨(0 : H →L[ℂ] H).prodMap (-(1 : H →L[ℂ] H)), ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
      simp [sub_eq_add_neg]
    · have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hnm : -μ ≠ 0 := neg_ne_zero.mpr h0
      refine ⟨((1 - μ)⁻¹ • ContinuousLinearMap.id ℂ H).prodMap
        ((-μ)⁻¹ • ContinuousLinearMap.id ℂ H), ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_⟩
      · change (1 - μ)⁻¹ • (x - μ • x) - μ • ((1 - μ)⁻¹ • (x - μ • x)) = x - μ • x
        calc (1 - μ)⁻¹ • (x - μ • x) - μ • ((1 - μ)⁻¹ • (x - μ • x))
            = (1 - μ) • ((1 - μ)⁻¹ • (x - μ • x)) := by rw [sub_smul, one_smul]
          _ = x - μ • x := by rw [smul_smul, mul_inv_cancel₀ h1m, one_smul]
      · change 0 - μ • ((-μ)⁻¹ • (0 - μ • y)) = 0 - μ • y
        rw [zero_sub, ← neg_smul, smul_smul, mul_inv_cancel₀ hnm, one_smul, zero_sub]

private noncomputable def kerEquivProjFstZero
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (projFst H - (0 : ℂ) • 1).ker ≃L[ℂ] H :=
  { toFun := fun v ↦ v.1.2
    invFun := fun y ↦ ⟨(0, y), by simp [LinearMap.mem_ker]⟩
    left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
      have hx0 : (x, (0 : H)) = (0, 0) := by simpa [LinearMap.mem_ker] using hx
      have hx' : x = 0 := congrArg Prod.fst hx0
      subst hx'; rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_snd.comp continuous_subtype_val
    continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _ }

private noncomputable def kerEquivProjFstOne
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (projFst H - (1 : ℂ) • 1).ker ≃L[ℂ] H :=
  { toFun := fun v ↦ v.1.1
    invFun := fun x ↦ ⟨(x, 0), by simp [LinearMap.mem_ker]⟩
    left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
      have hy0 : ((0 : H), -y) = (0, 0) := by
        simpa [LinearMap.mem_ker, sub_eq_add_neg] using hx
      have hy' : y = 0 := neg_eq_zero.mp (congrArg Prod.snd hy0)
      subst hy'; rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_fst.comp continuous_subtype_val
    continuous_invFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _ }

private noncomputable def cokerEquivProjFstZero
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ((H × H) ⧸ (projFst H - (0 : ℂ) • 1).range) ≃L[ℂ] H := by
  have hr : (projFst H - (0 : ℂ) • 1).range = (ContinuousLinearMap.snd ℂ H H).ker := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, coe_coe, zero_smul, sub_zero, LinearMap.mem_ker]
    exact ⟨by rintro ⟨⟨a, b⟩, h⟩; simpa using (congrArg Prod.snd h).symm,
      fun hy ↦ ⟨(x, 0), Prod.ext rfl hy.symm⟩⟩
  have hidem : IsIdempotentElem (projFst H - (0 : ℂ) • 1) := by
    ext x <;> simp
  have hcompl : (projFst H - (0 : ℂ) • 1).range.IsTopCompl (projFst H - (0 : ℂ) • 1).ker :=
    hidem.isTopCompl
  exact ((projFst H - (0 : ℂ) • 1).range.quotientEquivOfIsTopCompl
    (projFst H - (0 : ℂ) • 1).ker hcompl).trans (kerEquivProjFstZero H)

private noncomputable def cokerEquivProjFstOne
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ((H × H) ⧸ (projFst H - (1 : ℂ) • 1).range) ≃L[ℂ] H := by
  have hidem : IsIdempotentElem (-(projFst H - (1 : ℂ) • 1)) := by
    ext x <;> simp
  have hcompl0 := hidem.isTopCompl
  have hrange_eq : (-(projFst H - (1 : ℂ) • 1)).range = (projFst H - (1 : ℂ) • 1).range := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, neg_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [map_neg, hx]⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by rw [map_neg, hx, neg_neg]⟩⟩
  have hker_eq : (-(projFst H - (1 : ℂ) • 1)).ker = (projFst H - (1 : ℂ) • 1).ker := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe, neg_apply, neg_eq_zero]
  have hcompl : (projFst H - (1 : ℂ) • 1).range.IsTopCompl (projFst H - (1 : ℂ) • 1).ker := by
    simpa only [hrange_eq, hker_eq] using hcompl0
  exact ((projFst H - (1 : ℂ) • 1).range.quotientEquivOfIsTopCompl
    (projFst H - (1 : ℂ) • 1).ker hcompl).trans (kerEquivProjFstOne H)

private lemma ker_projFst_sub_eq_bot_and_range_eq_top
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    {μ : ℂ} (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    (projFst H - μ • 1).ker = ⊥ ∧ (projFst H - μ • 1).range = ⊤ := by
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hnm : -μ ≠ 0 := neg_ne_zero.mpr h0
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [LinearMap.mem_ker, coe_coe, Submodule.mem_bot]
    change (x - μ • x, 0 - μ • y) = (0, 0) ↔ (x, y) = (0, 0)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy⟩
      have hx' : (1 - μ) • x = 0 := by rw [sub_smul, one_smul]; exact hx
      have hy' : (-μ) • y = 0 := by rw [zero_sub] at hy; rw [neg_smul]; exact hy
      exact ⟨(smul_eq_zero.mp hx').resolve_left h1m, (smul_eq_zero.mp hy').resolve_left hnm⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · ext ⟨x, y⟩
    simp only [LinearMap.mem_range, coe_coe, Submodule.mem_top, iff_true]
    refine ⟨((1 - μ)⁻¹ • x, (-μ)⁻¹ • y), Prod.ext ?_ ?_⟩
    · change (1 - μ)⁻¹ • x - μ • ((1 - μ)⁻¹ • x) = x
      have hx : (1 - μ)⁻¹ • x - μ • ((1 - μ)⁻¹ • x) = (1 - μ) • ((1 - μ)⁻¹ • x) := by
        rw [sub_smul, one_smul]
      rw [hx, smul_smul, mul_inv_cancel₀ h1m, one_smul]
    · change 0 - μ • ((-μ)⁻¹ • y) = y
      rw [zero_sub, ← neg_smul, smul_smul, mul_inv_cancel₀ hnm, one_smul]

private lemma isEmbedded_congr {E₁ E₂ F₁ F₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [SeminormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (eE : E₁ ≃L[ℂ] E₂) (eF : F₁ ≃L[ℂ] F₂)
    (h : IsEmbedded E₁ F₁) : IsEmbedded E₂ F₂ := by
  obtain ⟨J, R, hRJ⟩ := isEmbedded_iff.mp h
  refine isEmbedded_iff.mpr ⟨eF.toContinuousLinearMap.comp (J.comp eE.symm.toContinuousLinearMap),
    eE.toContinuousLinearMap.comp (R.comp eF.symm.toContinuousLinearMap), fun x ↦ ?_⟩
  simp [hRJ (eE.symm x)]

private lemma isStronglyEmbedded_congr {E₁ E₂ F₁ F₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [SeminormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (eE : E₁ ≃L[ℂ] E₂) (eF : F₁ ≃L[ℂ] F₂)
    (h : IsStronglyEmbedded E₁ F₁) : IsStronglyEmbedded E₂ F₂ := by
  obtain ⟨J, ⟨R, hRJ⟩, hcofg⟩ := h
  let J' : E₂ →L[ℂ] F₂ := eF.toContinuousLinearMap.comp (J.comp eE.symm.toContinuousLinearMap)
  let R' : F₂ →L[ℂ] E₂ := eE.toContinuousLinearMap.comp (R.comp eF.symm.toContinuousLinearMap)
  have hR'J' : Function.LeftInverse R' J' := fun x ↦ by simp [J', R', hRJ (eE.symm x)]
  have : FiniteDimensional ℂ (F₁ ⧸ J.range) := hcofg
  let q : (F₁ ⧸ J.range) →ₗ[ℂ] (F₂ ⧸ J'.range) :=
    Submodule.liftQ J.range (J'.range.mkQ.comp eF.toLinearMap) fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hy
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, coe_coe, J']
      exact ⟨eE x, by simp⟩
  have hsurj : Function.Surjective q := by
    intro w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J'.range w
    refine ⟨Submodule.Quotient.mk (eF.symm z), ?_⟩
    change J'.range.mkQ (eF (eF.symm z)) = J'.range.mkQ z
    rw [eF.apply_symm_apply]
  exact ⟨J', ⟨R', hR'J'⟩, Module.Finite.of_surjective q hsurj⟩

private lemma isEssentiallyEmbedded_congr {E₁ E₂ F₁ F₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [SeminormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (eE : E₁ ≃L[ℂ] E₂) (eF : F₁ ≃L[ℂ] F₂)
    (h : IsEssentiallyEmbedded E₁ F₁) : IsEssentiallyEmbedded E₂ F₂ := by
  refine ⟨isEmbedded_congr eE eF h.1, fun T hcofg ↦ ?_⟩
  let T' : E₁ →L[ℂ] F₁ := eF.symm.toContinuousLinearMap.comp (T.comp eE.toContinuousLinearMap)
  have : FiniteDimensional ℂ (F₂ ⧸ T.range) := hcofg
  let q : (F₂ ⧸ T.range) →ₗ[ℂ] (F₁ ⧸ T'.range) :=
    Submodule.liftQ T.range (T'.range.mkQ.comp eF.symm.toLinearMap) fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hy
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, coe_coe, T']
      exact ⟨eE.symm x, by simp⟩
  have hsurj : Function.Surjective q := by
    intro w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective T'.range w
    refine ⟨Submodule.Quotient.mk (eF z), ?_⟩
    change T'.range.mkQ (eF.symm (eF z)) = T'.range.mkQ z
    rw [eF.symm_apply_apply]
  exact h.2 T' (Module.Finite.of_surjective q hsurj)

private lemma isIsoUpToFiniteDim_of_equiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) : IsIsoUpToFiniteDim E F := by
  have hcE : (⊤ : Submodule ℂ E).IsTopCompl ⊥ := isTopCompl_top_bot
  have hcF : (⊤ : Submodule ℂ F).IsTopCompl ⊥ := isTopCompl_top_bot
  let eTop : (⊤ : Submodule ℂ E) ≃L[ℂ] (⊤ : Submodule ℂ F) :=
    { toFun := fun x ↦ ⟨e x.1, Submodule.mem_top⟩
      invFun := fun y ↦ ⟨e.symm y.1, Submodule.mem_top⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1)
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _ }
  exact ⟨⊤, ⊥, ⊤, ⊥, hcE, hcF, inferInstance, inferInstance, ⟨eTop⟩⟩

private lemma isEmbedded_of_subsingleton {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [Subsingleton E] : IsEmbedded E F :=
  isEmbedded_iff.mpr ⟨0, ⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩

private lemma isStronglyEmbedded_of_subsingleton {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [Subsingleton E] [Subsingleton F] : IsStronglyEmbedded E F :=
  ⟨0, ⟨0, fun _ ↦ Subsingleton.elim _ _⟩, inferInstance⟩

private lemma isIsoUpToFiniteDim_of_subsingleton' {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [Subsingleton E] [Subsingleton F] : IsIsoUpToFiniteDim E F := by
  have hbotE : (⊥ : Submodule ℂ E) = ⊤ :=
    Submodule.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩
  have hbotF : (⊥ : Submodule ℂ F) = ⊤ :=
    Submodule.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩
  have hcE : (⊥ : Submodule ℂ E).IsTopCompl ⊥ := by
    conv_lhs => rw [hbotE]
    exact isTopCompl_top_bot
  have hcF : (⊥ : Submodule ℂ F).IsTopCompl ⊥ := by
    conv_lhs => rw [hbotF]
    exact isTopCompl_top_bot
  let e0 : (⊥ : Submodule ℂ E) ≃L[ℂ] (⊥ : Submodule ℂ F) :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨⊥, ⊥, ⊥, ⊥, hcE, hcF, inferInstance, inferInstance, ⟨e0⟩⟩

private noncomputable def lpNatToRealFun (f : lp (fun _ : ℕ ↦ ℂ) 2) : ℝ → ℂ :=
  Function.extend (Nat.cast : ℕ → ℝ) (fun n : ℕ ↦ f n) (fun _ : ℝ ↦ (0 : ℂ))

private lemma lpNatToRealFun_nat (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpNatToRealFun f (n : ℝ) = f n :=
  Nat.cast_injective.extend_apply _ _ n

private lemma lpNatToRealFun_not_range (f : lp (fun _ : ℕ ↦ ℂ) 2)
    {r : ℝ} (hr : r ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    lpNatToRealFun f r = 0 :=
  Function.extend_apply' _ _ _ hr

private lemma memℓp_lpNatToReal (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (lpNatToRealFun f) 2 := by
  have hf := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  refine memℓp_gen ⟨‖f‖ ^ (2 : ℝ≥0∞).toReal, ?_⟩
  have hinj : Function.Injective (Nat.cast : ℕ → ℝ) := Nat.cast_injective
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro r hr
    rw [lpNatToRealFun_not_range f hr, norm_zero, Real.zero_rpow (by norm_num)]
  · convert hf using 1
    ext n
    dsimp only [Function.comp_apply]
    rw [lpNatToRealFun_nat]

private lemma isEssentiallyEmbedded_lpNat_lpReal :
    IsEssentiallyEmbedded (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℝ ↦ ℂ) 2) := by
  classical
  let J : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨lpNatToRealFun f, memℓp_lpNatToReal f⟩
        map_add' := fun f g ↦ lp.ext <| funext fun r ↦ by
          by_cases h : r ∈ Set.range (Nat.cast : ℕ → ℝ)
          · rcases h with ⟨n, rfl⟩
            change lpNatToRealFun (f + g) (n : ℝ) =
              lpNatToRealFun f (n : ℝ) + lpNatToRealFun g (n : ℝ)
            rw [lpNatToRealFun_nat, lpNatToRealFun_nat, lpNatToRealFun_nat,
              lp.coeFn_add, Pi.add_apply]
          · change lpNatToRealFun (f + g) r = lpNatToRealFun f r + lpNatToRealFun g r
            rw [lpNatToRealFun_not_range _ h, lpNatToRealFun_not_range _ h,
              lpNatToRealFun_not_range _ h, add_zero]
        map_smul' := fun c f ↦ lp.ext <| funext fun r ↦ by
          by_cases h : r ∈ Set.range (Nat.cast : ℕ → ℝ)
          · rcases h with ⟨n, rfl⟩
            change lpNatToRealFun (c • f) (n : ℝ) = c • lpNatToRealFun f (n : ℝ)
            rw [lpNatToRealFun_nat, lpNatToRealFun_nat, lp.coeFn_smul, Pi.smul_apply]
          · change lpNatToRealFun (c • f) r = c • lpNatToRealFun f r
            rw [lpNatToRealFun_not_range _ h, lpNatToRealFun_not_range _ h, smul_zero] }
      1
      (fun f ↦ by
        rw [one_mul]
        have hsum : HasSum
            (fun r : ℝ ↦ ‖(⟨lpNatToRealFun f, memℓp_lpNatToReal f⟩ : lp (fun _ : ℝ ↦ ℂ) 2) r‖ ^
              (2 : ℝ≥0∞).toReal) (‖f‖ ^ (2 : ℝ≥0∞).toReal) := by
          refine (Nat.cast_injective.hasSum_iff ?_).1 ?_
          · intro r hr
            change ‖lpNatToRealFun f r‖ ^ (2 : ℝ≥0∞).toReal = 0
            rw [lpNatToRealFun_not_range f hr, norm_zero, Real.zero_rpow (by norm_num)]
          · convert lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f using 1
            ext n
            change ‖lpNatToRealFun f (n : ℝ)‖ ^ (2 : ℝ≥0∞).toReal = ‖f n‖ ^ (2 : ℝ≥0∞).toReal
            rw [lpNatToRealFun_nat]
        have hnorm : ‖(⟨lpNatToRealFun f, memℓp_lpNatToReal f⟩ : lp (fun _ : ℝ ↦ ℂ) 2)‖ = ‖f‖ :=
          (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
            (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp
              ((lp.hasSum_norm (by norm_num) _).unique hsum)
        exact hnorm.le)
  have hmem_ext : ∀ g : lp (fun _ : ℝ ↦ ℂ) 2, Memℓp (fun n : ℕ ↦ g (n : ℝ)) 2 := fun g ↦
    memℓp_gen
      (((lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g).summable).comp_injective
        Nat.cast_injective)
  let R : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨fun n ↦ g (n : ℝ), hmem_ext g⟩
        map_add' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl }
      1
      (fun g ↦ by
        rw [one_mul]
        have hle : ‖(⟨fun n ↦ g (n : ℝ), hmem_ext g⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^
            (2 : ℝ≥0∞).toReal ≤ ‖g‖ ^ (2 : ℝ≥0∞).toReal := by
          calc ‖(⟨fun n ↦ g (n : ℝ), hmem_ext g⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^
                (2 : ℝ≥0∞).toReal
              = ∑' n : ℕ, ‖g (n : ℝ)‖ ^ (2 : ℝ≥0∞).toReal :=
                  (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) _).tsum_eq.symm
            _ ≤ ∑' r : ℝ, ‖g r‖ ^ (2 : ℝ≥0∞).toReal :=
                  tsum_comp_le_tsum_of_inj
                    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g).summable
                    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) Nat.cast_injective
            _ = ‖g‖ ^ (2 : ℝ≥0∞).toReal :=
                  (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g).tsum_eq
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
          (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hle)
  have hRJ : Function.LeftInverse R J := by
    intro f
    refine lp.ext (funext fun n ↦ ?_)
    change lpNatToRealFun f (n : ℝ) = f n
    rw [lpNatToRealFun_nat]
  refine ⟨isEmbedded_iff.mpr ⟨J, R, hRJ⟩, fun T hT_cofg ↦ ?_⟩
  let S : Set ℝ := ⋃ n : ℕ, {r : ℝ | (T (lp.single 2 n (1 : ℂ))) r ≠ 0}
  have hS_count : S.Countable := Set.countable_iUnion fun n ↦ by
    have hsum : Summable (fun r : ℝ ↦
        ‖(T (lp.single 2 n (1 : ℂ))) r‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) _).summable
    have hsub : {r : ℝ | (T (lp.single 2 n (1 : ℂ))) r ≠ 0} ⊆
        (fun r : ℝ ↦ ‖(T (lp.single 2 n (1 : ℂ))) r‖ ^ (2 : ℝ≥0∞).toReal).support := by
      intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      rw [Function.mem_support]
      exact (Real.rpow_ne_zero (norm_nonneg _) (by norm_num)).mpr (norm_ne_zero_iff.mpr hr)
    exact hsum.countable_support.mono hsub
  have hSc_inf : Sᶜ.Infinite := by
    intro hfin
    have huniv : (Set.univ : Set ℝ) = S ∪ Sᶜ := (Set.union_compl_self S).symm
    exact Cardinal.not_countable_real (huniv ▸ hS_count.union hfin.countable)
  have h_eval_zero : ∀ (f : lp (fun _ : ℕ ↦ ℂ) 2) (r : ℝ), r ∉ S → (T f) r = 0 := by
    intro f r hr
    let ev : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℝ ↦ ℂ) 2 r
    have hsum : HasSum (fun n : ℕ ↦ ev (T (lp.single 2 n (f n)))) (ev (T f)) :=
      (ev.comp T).hasSum (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f)
    have h0 : (fun n : ℕ ↦ ev (T (lp.single 2 n (f n)))) = fun _ ↦ (0 : ℂ) := by
      funext n
      have hsingle : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (f n) =
          f n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsingle, map_smul, map_smul]
      have hnot : (T (lp.single 2 n (1 : ℂ))) r = 0 := by
        by_contra hne
        exact hr (Set.mem_iUnion.mpr ⟨n, hne⟩)
      change f n • (T (lp.single 2 n (1 : ℂ))) r = 0
      rw [hnot, smul_zero]
    rw [h0] at hsum
    exact hsum.unique hasSum_zero
  have : Infinite (Sᶜ : Set ℝ) := Set.infinite_coe_iff.mpr hSc_inf
  let embNat : ℕ ↪ (Sᶜ : Set ℝ) := Infinite.natEmbedding (Sᶜ : Set ℝ)
  let u : ℕ → ℝ := fun k ↦ (embNat k).1
  have hu_inj : Function.Injective u := fun _ _ h ↦ embNat.injective (Subtype.ext h)
  have hu_mem : ∀ k : ℕ, u k ∉ S := fun k ↦ (embNat k).2
  let φ₀ : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 :=
    Finsupp.linearCombination ℂ fun k ↦ lp.single 2 (u k) (1 : ℂ)
  have hφ₀_eval : ∀ (v : ℕ →₀ ℂ) (k : ℕ), (φ₀ v) (u k) = v k := by
    intro v k
    induction v using Finsupp.induction_linear with
    | zero => simp [φ₀]
    | add a b ha hb => simp [φ₀, map_add, ha, hb]
    | single m c =>
      have hs : φ₀ (Finsupp.single m c) = lp.single 2 (u m) c := by
        simp only [φ₀, Finsupp.linearCombination_single]
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hs, lp.single_apply, Pi.single_apply, Finsupp.single_apply]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hukm : u k ≠ u m := fun h ↦ hkm (hu_inj h)
        simp [hukm, Ne.symm hkm]
  let φ : (ℕ →₀ ℂ) →ₗ[ℂ] (lp (fun _ : ℝ ↦ ℂ) 2 ⧸ T.range) := T.range.mkQ.comp φ₀
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨f, hf⟩ := hv
    ext k
    have hTf : (T f) (u k) = (φ₀ v) (u k) :=
      congrArg (fun g : lp (fun _ : ℝ ↦ ℂ) 2 ↦ g (u k)) hf
    rw [← hφ₀_eval v k, ← hTf, h_eval_zero f (u k) (hu_mem k), Finsupp.coe_zero, Pi.zero_apply]
  have : FiniteDimensional ℂ (lp (fun _ : ℝ ↦ ℂ) 2 ⧸ T.range) := hT_cofg
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective φ hinj
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

private lemma not_finiteDimensional_lp (ι : Type*) [Infinite ι] :
    ¬ FiniteDimensional ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
  classical
  exact fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ι) (p := 2) (𝕜 := ℂ)).finite

private lemma not_finiteDimensional_prod_lp (ι : Type*) [Infinite ι] :
    ¬ FiniteDimensional ℂ (lp (fun _ : ι ↦ ℂ) 2 × lp (fun _ : ι ↦ ℂ) 2) := by
  intro hfin
  have hinj : Function.Injective
      (LinearMap.inl ℂ (lp (fun _ : ι ↦ ℂ) 2) (lp (fun _ : ι ↦ ℂ) 2)) :=
    fun _ _ h ↦ congrArg Prod.fst h
  exact not_finiteDimensional_lp ι (FiniteDimensional.of_injective _ hinj)

end NonvacuityHelpers

section JointWitnesses

/-- **Joint Non-Vacuity Witness for Section 3 (Theorems 3.1, 3.3, 3.5, 3.7 and Corollaries 3.2,
3.4, 3.6, 3.8, 3.9, 3.10, 3.11)**: on the infinite-dimensional separable Hilbert space
$X_0 = X_1 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ with
$D_0 = D_1 = P_{\ell^2(\mathbb{N})}$, all uniform-in-$\mu$ hypotheses of Section 3 hold
simultaneously while $\sigma_e(D_i) = \sigma_{le}(D_i) = \sigma_{re}(D_i) = \{0, 1\}$. -/
theorem nonvacuity_section3_joint_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let X : Fin 2 → Type := fun _ ↦ H × H
    let D : ∀ i : Fin 2, X i →L[ℂ] X i := fun _ ↦ projFst H
    (∀ i : Fin 2, ¬ FiniteDimensional ℂ (X i)) ∧
      (∀ (i : Fin 2) (μ : ℂ), IsRelativelyRegular (D i - μ • 1)) ∧
      (∀ (i : Fin 2) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1)) ∧
      (∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
        IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) ∧
      (∀ (k j : Fin 2), k < j → ∀ μ : ℂ,
        IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) ∧
      (∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
        IsStronglyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) ∧
      (∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
        IsIsoUpToFiniteDim (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) ∧
      ((0 : ℂ) ∈ leftEssentialSpectrum (D (0 : Fin 2)) ∧
        (1 : ℂ) ∈ rightEssentialSpectrum (D (1 : Fin 2))) := by
  intro H X D
  have h_nfin : ∀ i : Fin 2, ¬ FiniteDimensional ℂ (X i) := fun _ ↦
    not_finiteDimensional_prod_lp ℕ
  have h_reg : ∀ (i : Fin 2) (μ : ℂ), IsRelativelyRegular (D i - μ • 1) := fun _ μ ↦
    isRelativelyRegular_projFst_sub H μ
  have h_comp : ∀ (i : Fin 2) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1) := fun i μ ↦
    (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)
  have h_iso : ∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
      IsIsoUpToFiniteDim (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range) := by
    intro j k _ μ
    by_cases h0 : μ = 0
    · subst h0
      exact isIsoUpToFiniteDim_of_equiv
        ((kerEquivProjFstZero H).trans (cokerEquivProjFstZero H).symm)
    · by_cases h1 : μ = 1
      · subst h1
        exact isIsoUpToFiniteDim_of_equiv
          ((kerEquivProjFstOne H).trans (cokerEquivProjFstOne H).symm)
      · obtain ⟨hker, hrange⟩ := ker_projFst_sub_eq_bot_and_range_eq_top H h0 h1
        have : Subsingleton (D k - μ • 1).ker := by
          change Subsingleton (projFst H - μ • 1).ker
          rw [hker]; infer_instance
        have : Subsingleton (X j ⧸ (D j - μ • 1).range) := by
          change Subsingleton ((H × H) ⧸ (projFst H - μ • 1).range)
          rw [hrange]
          exact Submodule.Quotient.subsingleton_iff.mpr rfl
        exact isIsoUpToFiniteDim_of_subsingleton'
  have h_strong : ∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
      IsStronglyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range) := by
    intro j k _ μ
    by_cases h0 : μ = 0
    · subst h0
      exact isStronglyEmbedded_congr (kerEquivProjFstZero H).symm (cokerEquivProjFstZero H).symm
        ⟨ContinuousLinearMap.id ℂ H, ⟨ContinuousLinearMap.id ℂ H, fun _ ↦ rfl⟩,
          by
            unfold Submodule.CoFG
            rw [ContinuousLinearMap.coe_id, LinearMap.range_id]
            have : Subsingleton (H ⧸ (⊤ : Submodule ℂ H)) :=
              Submodule.Quotient.subsingleton_iff.mpr rfl
            infer_instance⟩
    · by_cases h1 : μ = 1
      · subst h1
        exact isStronglyEmbedded_congr (kerEquivProjFstOne H).symm (cokerEquivProjFstOne H).symm
          ⟨ContinuousLinearMap.id ℂ H, ⟨ContinuousLinearMap.id ℂ H, fun _ ↦ rfl⟩,
            by
              unfold Submodule.CoFG
              rw [ContinuousLinearMap.coe_id, LinearMap.range_id]
              have : Subsingleton (H ⧸ (⊤ : Submodule ℂ H)) :=
                Submodule.Quotient.subsingleton_iff.mpr rfl
              infer_instance⟩
      · obtain ⟨hker, hrange⟩ := ker_projFst_sub_eq_bot_and_range_eq_top H h0 h1
        have : Subsingleton (D k - μ • 1).ker := by
          change Subsingleton (projFst H - μ • 1).ker; rw [hker]; infer_instance
        have : Subsingleton (X j ⧸ (D j - μ • 1).range) := by
          change Subsingleton ((H × H) ⧸ (projFst H - μ • 1).range)
          rw [hrange]
          exact Submodule.Quotient.subsingleton_iff.mpr rfl
        exact isStronglyEmbedded_of_subsingleton
  have h_emb : ∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range) := fun j k hjk μ ↦
    (h_strong j k hjk μ).isWeaklyStronglyEmbedded.1
  have h_emb_dual : ∀ (k j : Fin 2), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker := by
    intro k j _ μ
    by_cases h0 : μ = 0
    · subst h0
      exact isEmbedded_congr (cokerEquivProjFstZero H).symm (kerEquivProjFstZero H).symm
        (isEmbedded_iff.mpr ⟨ContinuousLinearMap.id ℂ H, ContinuousLinearMap.id ℂ H, fun _ ↦ rfl⟩)
    · by_cases h1 : μ = 1
      · subst h1
        exact isEmbedded_congr (cokerEquivProjFstOne H).symm (kerEquivProjFstOne H).symm
          (isEmbedded_iff.mpr ⟨ContinuousLinearMap.id ℂ H, ContinuousLinearMap.id ℂ H, fun _ ↦ rfl⟩)
      · obtain ⟨_, hrange⟩ := ker_projFst_sub_eq_bot_and_range_eq_top H h0 h1
        have : Subsingleton (X k ⧸ (D k - μ • 1).range) := by
          change Subsingleton ((H × H) ⧸ (projFst H - μ • 1).range)
          rw [hrange]
          exact Submodule.Quotient.subsingleton_iff.mpr rfl
        exact isEmbedded_of_subsingleton
  have h0_le : (0 : ℂ) ∈ leftEssentialSpectrum (D (0 : Fin 2)) := by
    rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff, isLeftFredholm_iff]
    intro ⟨hfin, _⟩
    have : FiniteDimensional ℂ H := (kerEquivProjFstZero H).toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_lp ℕ this
  have h1_re : (1 : ℂ) ∈ rightEssentialSpectrum (D (1 : Fin 2)) := by
    rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff, isRightFredholm_iff]
    intro hcofg
    have : FiniteDimensional ℂ ((H × H) ⧸ (projFst H - (1 : ℂ) • 1).range) := hcofg
    have : FiniteDimensional ℂ H := (cokerEquivProjFstOne H).toLinearEquiv.finiteDimensional
    exact not_finiteDimensional_lp ℕ this
  exact ⟨h_nfin, h_reg, h_comp, h_emb, h_emb_dual, h_strong, h_iso, h0_le, h1_re⟩

/-- **Joint Non-Vacuity Witness for Section 4 (Theorems 4.3, 4.7 and Corollaries 4.4, 4.8)**:
on $X_0 = X_1 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ with
$D_0 = D_1 = P_{\ell^2(\mathbb{N})}$, all uniform-in-$\mu$ hypotheses of Theorems 4.3, 4.7 and
Corollaries 4.4, 4.8 hold simultaneously, with $\beta(D_1) = \infty$ and $\alpha(D_0) = \infty$
non-trivially at $\mu = 0, 1$. -/
theorem nonvacuity_section4_same_space_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let X : Fin 2 → Type := fun _ ↦ H × H
    let D : ∀ i : Fin 2, X i →L[ℂ] X i := fun _ ↦ projFst H
    (∀ (i : Fin 2) (μ : ℂ), IsRelativelyRegular (D i - μ • 1)) ∧
      (∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
        IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) ∧
      (∀ μ : ℂ, (∃ j : Fin 2, ¬ (D j - μ • 1).range.CoFG) →
        ¬ (D (1 : Fin 2) - μ • 1).range.CoFG) ∧
      (∀ (k j : Fin 2), k < j → ∀ μ : ℂ,
        IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) ∧
      (∀ μ : ℂ, (∃ j : Fin 2, ¬ FiniteDimensional ℂ (D j - μ • 1).ker) →
        ¬ FiniteDimensional ℂ (D (0 : Fin 2) - μ • 1).ker) ∧
      (¬ (D (1 : Fin 2) - (0 : ℂ) • 1).range.CoFG ∧
        ¬ FiniteDimensional ℂ (D (0 : Fin 2) - (0 : ℂ) • 1).ker) := by
  intro H X D
  obtain ⟨_, h_reg, _, h_emb, h_emb_dual, _, _, _, _⟩ := nonvacuity_section3_joint_witness
  have h_inf_coker0 : ¬ (D (1 : Fin 2) - (0 : ℂ) • 1).range.CoFG := fun hcofg ↦ by
    have : FiniteDimensional ℂ ((H × H) ⧸ (projFst H - (0 : ℂ) • 1).range) := hcofg
    exact not_finiteDimensional_lp ℕ (cokerEquivProjFstZero H).toLinearEquiv.finiteDimensional
  have h_inf_ker0 : ¬ FiniteDimensional ℂ (D (0 : Fin 2) - (0 : ℂ) • 1).ker := fun hfin ↦
    not_finiteDimensional_lp ℕ (kerEquivProjFstZero H).toLinearEquiv.finiteDimensional
  have h_inf_last : ∀ μ : ℂ, (∃ j : Fin 2, ¬ (D j - μ • 1).range.CoFG) →
      ¬ (D (1 : Fin 2) - μ • 1).range.CoFG := by
    intro μ ⟨j, hj⟩ hcofg
    exact hj (by simpa [D] using hcofg)
  have h_inf_fst : ∀ μ : ℂ, (∃ j : Fin 2, ¬ FiniteDimensional ℂ (D j - μ • 1).ker) →
      ¬ FiniteDimensional ℂ (D (0 : Fin 2) - μ • 1).ker := by
    intro μ ⟨j, hj⟩ hfin
    exact hj (by simpa [D] using hfin)
  exact ⟨h_reg, h_emb, h_inf_last, h_emb_dual, h_inf_fst, h_inf_coker0, h_inf_ker0⟩

/-- Coordinate Hilbert space family for `nonvacuity_leftWeyl_joint_witness`:
$X_0 = \ell^2(\mathbb{R}) \times \ell^2(\mathbb{R})$,
$X_1 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
abbrev LeftWeylWitnessSpace (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => lp (fun _ : ℝ ↦ ℂ) 2 × lp (fun _ : ℝ ↦ ℂ) 2
  | ⟨1, _⟩ => lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2

noncomputable instance instNormedAddCommGroupLeftWeylWitness (i : Fin 2) :
    NormedAddCommGroup (LeftWeylWitnessSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

noncomputable instance instNormedSpaceLeftWeylWitness (i : Fin 2) :
    NormedSpace ℂ (LeftWeylWitnessSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

instance instCompleteSpaceLeftWeylWitness (i : Fin 2) :
    CompleteSpace (LeftWeylWitnessSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- **Joint Non-Vacuity Witness for Theorem 4.1 and Corollaries 4.2, 4.9**:
on $X_0 = \ell^2(\mathbb{R}) \times \ell^2(\mathbb{R})$ and
$X_1 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ with $D_i = P_{H_i}$, all uniform-in-$\mu$
hypotheses of Theorem 4.1, Corollary 4.2, and Corollary 4.9 hold simultaneously, with
$\beta(D_0 - 0 \cdot I) = \infty$ genuinely triggering the essential-embedding premise. -/
theorem nonvacuity_leftWeyl_joint_witness :
    let D : ∀ i : Fin 2, LeftWeylWitnessSpace i →L[ℂ] LeftWeylWitnessSpace i := fun i ↦
      match i with
      | ⟨0, _⟩ => projFst (lp (fun _ : ℝ ↦ ℂ) 2)
      | ⟨1, _⟩ => projFst (lp (fun _ : ℕ ↦ ℂ) 2)
    (∀ (i : Fin 2) (μ : ℂ), IsRelativelyRegular (D i - μ • 1)) ∧
      (∀ (i : Fin 2) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1)) ∧
      (∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
        IsEmbedded (D k - μ • 1).ker (LeftWeylWitnessSpace j ⧸ (D j - μ • 1).range)) ∧
      (∀ (j k : Fin 2), j < k → ∀ μ : ℂ, ¬ (D j - μ • 1).range.CoFG →
        IsEssentiallyEmbedded (D k - μ • 1).ker
          (LeftWeylWitnessSpace j ⧸ (D j - μ • 1).range)) ∧
      ¬ (D (0 : Fin 2) - (0 : ℂ) • 1).range.CoFG := by
  intro D
  have h_reg : ∀ (i : Fin 2) (μ : ℂ), IsRelativelyRegular (D i - μ • 1) := by
    intro i μ
    fin_cases i
    · exact isRelativelyRegular_projFst_sub _ μ
    · exact isRelativelyRegular_projFst_sub _ μ
  have h_comp : ∀ (i : Fin 2) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1) := fun i μ ↦
    (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)
  have h_ess : ∀ (j k : Fin 2), j < k → ∀ μ : ℂ, ¬ (D j - μ • 1).range.CoFG →
      IsEssentiallyEmbedded (D k - μ • 1).ker
        (LeftWeylWitnessSpace j ⧸ (D j - μ • 1).range) := by
    intro j k hjk μ hj_ncofg
    have hj0 : j = (0 : Fin 2) := by fin_cases j <;> fin_cases k <;> first | rfl | omega
    have hk1 : k = (1 : Fin 2) := by fin_cases j <;> fin_cases k <;> first | rfl | omega
    subst hj0; subst hk1
    by_cases h0 : μ = 0
    · subst h0
      exact isEssentiallyEmbedded_congr
        (kerEquivProjFstZero (lp (fun _ : ℕ ↦ ℂ) 2)).symm
        (cokerEquivProjFstZero (lp (fun _ : ℝ ↦ ℂ) 2)).symm
        isEssentiallyEmbedded_lpNat_lpReal
    · by_cases h1 : μ = 1
      · subst h1
        exact isEssentiallyEmbedded_congr
          (kerEquivProjFstOne (lp (fun _ : ℕ ↦ ℂ) 2)).symm
          (cokerEquivProjFstOne (lp (fun _ : ℝ ↦ ℂ) 2)).symm
          isEssentiallyEmbedded_lpNat_lpReal
      · exfalso
        have hrange := (ker_projFst_sub_eq_bot_and_range_eq_top
          (lp (fun _ : ℝ ↦ ℂ) 2) h0 h1).2
        have : Subsingleton (LeftWeylWitnessSpace (0 : Fin 2) ⧸ (D (0 : Fin 2) - μ • 1).range) := by
          change Subsingleton
            ((lp (fun _ : ℝ ↦ ℂ) 2 × lp (fun _ : ℝ ↦ ℂ) 2) ⧸
              (projFst (lp (fun _ : ℝ ↦ ℂ) 2) - μ • 1).range)
          rw [hrange]
          exact Submodule.Quotient.subsingleton_iff.mpr rfl
        exact hj_ncofg inferInstance
  have h_emb : ∀ (j k : Fin 2), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (LeftWeylWitnessSpace j ⧸ (D j - μ • 1).range) := by
    intro j k hjk μ
    by_cases hcofg : (D j - μ • 1).range.CoFG
    · have hj0 : j = (0 : Fin 2) := by fin_cases j <;> fin_cases k <;> first | rfl | omega
      have hk1 : k = (1 : Fin 2) := by fin_cases j <;> fin_cases k <;> first | rfl | omega
      subst hj0; subst hk1
      by_cases h0 : μ = 0
      · subst h0
        exfalso
        have : FiniteDimensional ℂ ((lp (fun _ : ℝ ↦ ℂ) 2 × lp (fun _ : ℝ ↦ ℂ) 2) ⧸
            (projFst (lp (fun _ : ℝ ↦ ℂ) 2) - (0 : ℂ) • 1).range) := hcofg
        exact not_finiteDimensional_lp ℝ
          (cokerEquivProjFstZero (lp (fun _ : ℝ ↦ ℂ) 2)).toLinearEquiv.finiteDimensional
      · by_cases h1 : μ = 1
        · subst h1
          exfalso
          have : FiniteDimensional ℂ ((lp (fun _ : ℝ ↦ ℂ) 2 × lp (fun _ : ℝ ↦ ℂ) 2) ⧸
              (projFst (lp (fun _ : ℝ ↦ ℂ) 2) - (1 : ℂ) • 1).range) := hcofg
          exact not_finiteDimensional_lp ℝ
            (cokerEquivProjFstOne (lp (fun _ : ℝ ↦ ℂ) 2)).toLinearEquiv.finiteDimensional
        · have hker := (ker_projFst_sub_eq_bot_and_range_eq_top
            (lp (fun _ : ℕ ↦ ℂ) 2) h0 h1).1
          have : Subsingleton (D (1 : Fin 2) - μ • 1).ker := by
            change Subsingleton (projFst (lp (fun _ : ℕ ↦ ℂ) 2) - μ • 1).ker
            rw [hker]; infer_instance
          exact isEmbedded_of_subsingleton
    · exact (h_ess j k hjk μ hcofg).1
  have h_ncofg0 : ¬ (D (0 : Fin 2) - (0 : ℂ) • 1).range.CoFG := fun hcofg ↦ by
    have : FiniteDimensional ℂ ((lp (fun _ : ℝ ↦ ℂ) 2 × lp (fun _ : ℝ ↦ ℂ) 2) ⧸
        (projFst (lp (fun _ : ℝ ↦ ℂ) 2) - (0 : ℂ) • 1).range) := hcofg
    exact not_finiteDimensional_lp ℝ
      (cokerEquivProjFstZero (lp (fun _ : ℝ ↦ ℂ) 2)).toLinearEquiv.finiteDimensional
  exact ⟨h_reg, h_comp, h_emb, h_ess, h_ncofg0⟩

/-- Coordinate Hilbert space family for `nonvacuity_rightWeyl_joint_witness`:
$X_0 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$,
$X_1 = \ell^2(\mathbb{R}) \times \ell^2(\mathbb{R})$. -/
abbrev RightWeylWitnessSpace (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2
  | ⟨1, _⟩ => lp (fun _ : ℝ ↦ ℂ) 2 × lp (fun _ : ℝ ↦ ℂ) 2

noncomputable instance instNormedAddCommGroupRightWeylWitness (i : Fin 2) :
    NormedAddCommGroup (RightWeylWitnessSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

noncomputable instance instNormedSpaceRightWeylWitness (i : Fin 2) :
    NormedSpace ℂ (RightWeylWitnessSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

instance instCompleteSpaceRightWeylWitness (i : Fin 2) :
    CompleteSpace (RightWeylWitnessSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- **Joint Non-Vacuity Witness for Theorem 4.5 and Corollaries 4.6, 4.10**:
on $X_0 = \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ and
$X_1 = \ell^2(\mathbb{R}) \times \ell^2(\mathbb{R})$ with $D_i = P_{H_i}$, all uniform-in-$\mu$
hypotheses of Theorem 4.5, Corollary 4.6, and Corollary 4.10 hold simultaneously, with
$\alpha(D_1 - 0 \cdot I) = \infty$ genuinely triggering the essential-embedding premise. -/
theorem nonvacuity_rightWeyl_joint_witness :
    let D : ∀ i : Fin 2, RightWeylWitnessSpace i →L[ℂ] RightWeylWitnessSpace i := fun i ↦
      match i with
      | ⟨0, _⟩ => projFst (lp (fun _ : ℕ ↦ ℂ) 2)
      | ⟨1, _⟩ => projFst (lp (fun _ : ℝ ↦ ℂ) 2)
    (∀ (i : Fin 2) (μ : ℂ), IsRelativelyRegular (D i - μ • 1)) ∧
      (∀ (i : Fin 2) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1)) ∧
      (∀ (k j : Fin 2), k < j → ∀ μ : ℂ,
        IsEmbedded (RightWeylWitnessSpace k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) ∧
      (∀ (k j : Fin 2), k < j → ∀ μ : ℂ, ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
        IsEssentiallyEmbedded (RightWeylWitnessSpace k ⧸ (D k - μ • 1).range)
          (D j - μ • 1).ker) ∧
      ¬ FiniteDimensional ℂ (D (1 : Fin 2) - (0 : ℂ) • 1).ker := by
  intro D
  have h_reg : ∀ (i : Fin 2) (μ : ℂ), IsRelativelyRegular (D i - μ • 1) := by
    intro i μ
    fin_cases i
    · exact isRelativelyRegular_projFst_sub _ μ
    · exact isRelativelyRegular_projFst_sub _ μ
  have h_comp : ∀ (i : Fin 2) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1) := fun i μ ↦
    (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)
  have h_ess : ∀ (k j : Fin 2), k < j → ∀ μ : ℂ, ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
      IsEssentiallyEmbedded (RightWeylWitnessSpace k ⧸ (D k - μ • 1).range)
        (D j - μ • 1).ker := by
    intro k j hkj μ hj_nfin
    have hk0 : k = (0 : Fin 2) := by fin_cases k <;> fin_cases j <;> first | rfl | omega
    have hj1 : j = (1 : Fin 2) := by fin_cases k <;> fin_cases j <;> first | rfl | omega
    subst hk0; subst hj1
    by_cases h0 : μ = 0
    · subst h0
      exact isEssentiallyEmbedded_congr
        (cokerEquivProjFstZero (lp (fun _ : ℕ ↦ ℂ) 2)).symm
        (kerEquivProjFstZero (lp (fun _ : ℝ ↦ ℂ) 2)).symm
        isEssentiallyEmbedded_lpNat_lpReal
    · by_cases h1 : μ = 1
      · subst h1
        exact isEssentiallyEmbedded_congr
          (cokerEquivProjFstOne (lp (fun _ : ℕ ↦ ℂ) 2)).symm
          (kerEquivProjFstOne (lp (fun _ : ℝ ↦ ℂ) 2)).symm
          isEssentiallyEmbedded_lpNat_lpReal
      · exfalso
        have hker := (ker_projFst_sub_eq_bot_and_range_eq_top
          (lp (fun _ : ℝ ↦ ℂ) 2) h0 h1).1
        have : Subsingleton (D (1 : Fin 2) - μ • 1).ker := by
          change Subsingleton (projFst (lp (fun _ : ℝ ↦ ℂ) 2) - μ • 1).ker
          rw [hker]; infer_instance
        exact hj_nfin inferInstance
  have h_emb : ∀ (k j : Fin 2), k < j → ∀ μ : ℂ,
      IsEmbedded (RightWeylWitnessSpace k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker := by
    intro k j hkj μ
    by_cases hfin : FiniteDimensional ℂ (D j - μ • 1).ker
    · have hk0 : k = (0 : Fin 2) := by fin_cases k <;> fin_cases j <;> first | rfl | omega
      have hj1 : j = (1 : Fin 2) := by fin_cases k <;> fin_cases j <;> first | rfl | omega
      subst hk0; subst hj1
      by_cases h0 : μ = 0
      · subst h0
        exfalso
        have : FiniteDimensional ℂ (projFst (lp (fun _ : ℝ ↦ ℂ) 2) - (0 : ℂ) • 1).ker := hfin
        exact not_finiteDimensional_lp ℝ
          (kerEquivProjFstZero (lp (fun _ : ℝ ↦ ℂ) 2)).toLinearEquiv.finiteDimensional
      · by_cases h1 : μ = 1
        · subst h1
          exfalso
          have : FiniteDimensional ℂ (projFst (lp (fun _ : ℝ ↦ ℂ) 2) - (1 : ℂ) • 1).ker := hfin
          exact not_finiteDimensional_lp ℝ
            (kerEquivProjFstOne (lp (fun _ : ℝ ↦ ℂ) 2)).toLinearEquiv.finiteDimensional
        · have hrange := (ker_projFst_sub_eq_bot_and_range_eq_top
            (lp (fun _ : ℕ ↦ ℂ) 2) h0 h1).2
          have : Subsingleton (RightWeylWitnessSpace (0 : Fin 2) ⧸
              (D (0 : Fin 2) - μ • 1).range) := by
            change Subsingleton
              ((lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ⧸
                (projFst (lp (fun _ : ℕ ↦ ℂ) 2) - μ • 1).range)
            rw [hrange]
            exact Submodule.Quotient.subsingleton_iff.mpr rfl
          exact isEmbedded_of_subsingleton
    · exact (h_ess k j hkj μ hfin).1
  have h_nfin1 : ¬ FiniteDimensional ℂ (D (1 : Fin 2) - (0 : ℂ) • 1).ker := fun _ ↦
    not_finiteDimensional_lp ℝ
      (kerEquivProjFstZero (lp (fun _ : ℝ ↦ ℂ) 2)).toLinearEquiv.finiteDimensional
  exact ⟨h_reg, h_comp, h_emb, h_ess, h_nfin1⟩

end JointWitnesses

end Papers.arxiv_2108_12310
