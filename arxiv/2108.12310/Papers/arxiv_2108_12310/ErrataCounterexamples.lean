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
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Counterexamples for Source Discrepancies

This module supplies concrete infinite-dimensional Hilbert space counterexamples demonstrating the
first three source discrepancies in `arXiv:2108.12310v1` documented in
`README.md#formalization-notes` (see `Papers/arxiv_2108_12310/Erratum4Counterexample.lean`
for Erratum 4 and `Papers/arxiv_2108_12310/NonvacuityWitnesses.lean` for joint non-vacuity
witnesses):

- `erratum1_unshifted_hypotheses_counterexample`: assuming complements/regularity and
  kernel-to-quotient embeddings only at $\lambda = 0$ fails at $\lambda = 2$.
- `erratum2_cor46_omitted_delta_counterexample`: omitting $\cup \Delta_{n+1}$ in Corollary 4.6
  fails at $\lambda = 2$.
- `erratum3_union_without_embedding_counterexample`: omitting Banach-space embedding hypotheses
  in Subsections 3.1 and 4.1 violates the necessity direction of Corollary 3.9.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

section Helpers

/-- Raw coordinate formula for the unilateral right shift on `ℕ → ℂ`. -/
def lpRightShiftRaw (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  match n with | 0 => 0 | k + 1 => f k

/-- Summability of squared norms for `lpRightShiftRaw`. -/
lemma hasSum_lpRightShiftRaw (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ‖lpRightShiftRaw f n‖ ^ (2 : ℝ≥0∞).toReal)
      (‖f‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hf := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  refine (Nat.succ_injective.hasSum_iff ?_).1 hf
  rintro (_ | k) h
  · simp [lpRightShiftRaw]
  · exfalso; exact h ⟨k, rfl⟩

/-- Underlying $\ell^2(\mathbb{N}; \mathbb{C})$ vector of the unilateral right shift. -/
noncomputable def lpRightShiftVec (f : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨lpRightShiftRaw f, memℓp_gen ⟨_, hasSum_lpRightShiftRaw f⟩⟩

private lemma norm_lpRightShiftVec (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖lpRightShiftVec f‖ = ‖f‖ :=
  (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
    (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp
      ((lp.hasSum_norm (by norm_num) (lpRightShiftVec f)).unique (hasSum_lpRightShiftRaw f))

/-- The standard unilateral right shift on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
noncomputable def lpRightShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := lpRightShiftVec
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
        rw [lp.coeFn_add, Pi.add_apply]
        cases n <;> simp [lpRightShiftVec, lpRightShiftRaw]
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        cases n <;> simp [lpRightShiftVec, lpRightShiftRaw] }
    1
    (fun f ↦ by rw [one_mul]; exact (norm_lpRightShiftVec f).le)

private lemma lpRightShift_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpRightShift f 0 = 0 := rfl

private lemma lpRightShift_apply_succ (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    lpRightShift f (k + 1) = f k := rfl

private lemma norm_lpRightShift_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖lpRightShift f‖ = ‖f‖ := norm_lpRightShiftVec f

private lemma opNorm_lpRightShift_le_one : ‖lpRightShift‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [norm_lpRightShift_apply, one_mul]

private lemma opNorm_lpDoubleShift_le_one : ‖ContinuousLinearMap.lpDoubleShift‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [norm_lpDoubleShift_apply, one_mul]

private lemma ker_lpRightShift_eq_bot : lpRightShift.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro f g hfg
  refine lp.ext (funext fun k ↦ ?_)
  have h := congrFun (lp.ext_iff.mp hfg) (k + 1)
  simpa [lpRightShift_apply_succ] using h

private lemma nullity_lpRightShift : lpRightShift.nullity = 0 :=
  (nullity_eq_zero_iff lpRightShift).mpr ker_lpRightShift_eq_bot

private lemma finrank_coker_lpRightShift :
    Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ lpRightShift.range) = 1 := by
  let eval0 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f 0
      map_add' := fun f g ↦ by rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c f ↦ by rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
  have hker : LinearMap.ker eval0 = lpRightShift.range := by
    ext g
    simp only [LinearMap.mem_ker, eval0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_range,
      coe_coe]
    refine ⟨fun hg0 ↦ ?_, ?_⟩
    · let fRaw : ℕ → ℂ := fun k ↦ g (k + 1)
      have hfSum : HasSum (fun k : ℕ ↦ ‖fRaw k‖ ^ (2 : ℝ≥0∞).toReal)
          (‖g‖ ^ (2 : ℝ≥0∞).toReal) := by
        have hg := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
        refine (Nat.succ_injective.hasSum_iff ?_).2 hg
        rintro (_ | k) h
        · simp [hg0]
        · exfalso; exact h ⟨k, rfl⟩
      refine ⟨⟨fRaw, memℓp_gen ⟨_, hfSum⟩⟩, lp.ext <| funext fun n ↦ ?_⟩
      cases n with
      | zero => exact hg0.symm
      | succ k => rfl
    · rintro ⟨f, rfl⟩; rfl
  have hsurj : Function.Surjective eval0 := fun c ↦
    ⟨lp.single 2 0 c, by simp [eval0, lp.single_apply]⟩
  have hequiv : (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ lpRightShift.range) ≃ₗ[ℂ] ℂ :=
    (Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℂ _) (by simp [hker])).trans
      (LinearMap.quotKerEquivOfSurjective eval0 hsurj)
  rw [hequiv.finrank_eq, Module.finrank_self]

private lemma cofg_range_lpRightShift : lpRightShift.range.CoFG := by
  have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ lpRightShift.range) :=
    Module.finite_of_finrank_pos (by rw [finrank_coker_lpRightShift]; exact Nat.one_pos)
  infer_instance

private lemma deficiency_lpRightShift : lpRightShift.deficiency = 1 := by
  rw [← ENat.natCast_toNat ((deficiency_lt_top_iff lpRightShift).mpr cofg_range_lpRightShift).ne,
    ContinuousLinearMap.deficiency_def, LinearMap.toNat_deficiency_eq_finrank,
    finrank_coker_lpRightShift, Nat.cast_one]

private lemma isFredholm_lpRightShift : lpRightShift.IsFredholm := by
  refine IsFredholm.of_finite_ker_coker _ ?_ cofg_range_lpRightShift
  rw [ker_lpRightShift_eq_bot]; infer_instance

private lemma isUnit_smul_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℂ} (hc : c ≠ 0) : IsUnit (c • (1 : E →L[ℂ] E)) :=
  ⟨⟨c • (1 : E →L[ℂ] E), c⁻¹ • (1 : E →L[ℂ] E),
    by ext x; simp [smul_smul, hc],
    by ext x; simp [smul_smul, hc]⟩, rfl⟩

private lemma isRelativelyRegular_of_isUnit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hu : IsUnit T) : IsRelativelyRegular T := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨(u⁻¹ : (E →L[ℂ] E)ˣ).val, ?_⟩
  ext x
  have h1 : ((u : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ).val * (u : E →L[ℂ] E))) x =
      (u : E →L[ℂ] E) x := by
    rw [← mul_assoc, u.mul_inv, one_mul]
  exact h1

private lemma ker_eq_bot_and_range_eq_top_of_isUnit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hu : IsUnit T) : T.ker = ⊥ ∧ T.range = ⊤ := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_ker, coe_coe, Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
    have h1 : (u⁻¹ : (E →L[ℂ] E)ˣ).val ((u : E →L[ℂ] E) x) = x := by
      change (((u⁻¹ : (E →L[ℂ] E)ˣ).val) * (u : E →L[ℂ] E)) x = x
      rw [u.inv_mul]; rfl
    rw [← h1, hx, map_zero]
  · ext y
    simp only [LinearMap.mem_range, coe_coe, Submodule.mem_top, iff_true]
    refine ⟨(u⁻¹ : (E →L[ℂ] E)ˣ).val y, ?_⟩
    have h1 : ((u : E →L[ℂ] E) * (u⁻¹ : (E →L[ℂ] E)ˣ).val) y = y := by
      rw [u.mul_inv]; rfl
    exact h1

private lemma isUnit_two_add_of_opNorm_le_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) : IsUnit ((2 : ℂ) • 1 + T) := by
  let S : E →L[ℂ] E := (-(1 / 2 : ℂ)) • T
  have hS : ‖S‖ < 1 := by
    calc ‖S‖ = ‖-(1 / 2 : ℂ)‖ * ‖T‖ := norm_smul _ _
      _ ≤ (1 / 2 : ℝ) * 1 := by
        have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf]
        exact mul_le_mul_of_nonneg_left hT (by norm_num)
      _ < 1 := by norm_num
  let u := Units.oneSub S hS
  have hu : IsUnit ((2 : ℂ) • (1 - S)) :=
    ⟨⟨(2 : ℂ) • (1 - S), (1 / 2 : ℂ) • (u⁻¹ : (E →L[ℂ] E)ˣ).val,
      by
        ext x
        have huv : (u : E →L[ℂ] E) ((u⁻¹ : (E →L[ℂ] E)ˣ).val x) = x := by
          change ((u : E →L[ℂ] E) * (u⁻¹ : (E →L[ℂ] E)ˣ).val) x = x
          rw [u.mul_inv]; rfl
        calc ((2 : ℂ) • (1 - S)) ((1 / 2 : ℂ) • (u⁻¹ : (E →L[ℂ] E)ˣ).val x)
            = (2 : ℂ) • ((u : E →L[ℂ] E) ((1 / 2 : ℂ) • (u⁻¹ : (E →L[ℂ] E)ˣ).val x)) := rfl
          _ = ((2 : ℂ) * (1 / 2 : ℂ)) • ((u : E →L[ℂ] E) ((u⁻¹ : (E →L[ℂ] E)ˣ).val x)) := by
                rw [map_smul, smul_smul]
          _ = x := by rw [huv]; norm_num,
      by
        ext x
        have hvu : (u⁻¹ : (E →L[ℂ] E)ˣ).val ((u : E →L[ℂ] E) x) = x := by
          change ((u⁻¹ : (E →L[ℂ] E)ˣ).val * (u : E →L[ℂ] E)) x = x
          rw [u.inv_mul]; rfl
        calc ((1 / 2 : ℂ) • (u⁻¹ : (E →L[ℂ] E)ˣ).val) (((2 : ℂ) • (1 - S)) x)
            = (1 / 2 : ℂ) • ((u⁻¹ : (E →L[ℂ] E)ˣ).val ((2 : ℂ) • (u : E →L[ℂ] E) x)) := rfl
          _ = ((1 / 2 : ℂ) * (2 : ℂ)) • ((u⁻¹ : (E →L[ℂ] E)ˣ).val ((u : E →L[ℂ] E) x)) := by
                rw [map_smul, smul_smul]
          _ = x := by rw [hvu]; norm_num⟩, rfl⟩
  have heq : (2 : ℂ) • (1 - S) = (2 : ℂ) • 1 + T := by
    ext x
    simp only [S, sub_apply, smul_apply, add_apply, smul_sub, smul_smul]
    norm_num
  rwa [heq] at hu

private lemma countable_support_lpReal (y : lp (fun _ : ℝ ↦ ℂ) 2) :
    {r : ℝ | y r ≠ 0}.Countable := by
  have hsum : Summable (fun r : ℝ ↦ ‖y r‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y).summable
  have hsub : {r : ℝ | y r ≠ 0} ⊆ (fun r : ℝ ↦ ‖y r‖ ^ (2 : ℝ≥0∞).toReal).support := by
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    rw [Function.mem_support]
    exact (Real.rpow_ne_zero (norm_nonneg _) (by norm_num)).mpr (norm_ne_zero_iff.mpr hr)
  exact hsum.countable_support.mono hsub

private lemma not_finiteDimensional_ker_lpReal_to_lpNatProd
    (T : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :
    ¬ FiniteDimensional ℂ T.ker := by
  classical
  intro hfin
  let bad : Set ℝ :=
    ⋃ p : ℕ × ℕ, {r : ℝ | (ContinuousLinearMap.adjoint T (lp.single 2 p (1 : ℂ))) r ≠ 0}
  have hbad_count : bad.Countable :=
    Set.countable_iUnion fun p ↦
      countable_support_lpReal (ContinuousLinearMap.adjoint T (lp.single 2 p (1 : ℂ)))
  have hcompl_inf : badᶜ.Infinite := by
    intro hfin_c
    have huniv : (Set.univ : Set ℝ) = bad ∪ badᶜ := (Set.union_compl_self bad).symm
    have hcount_univ : (Set.univ : Set ℝ).Countable :=
      huniv ▸ hbad_count.union hfin_c.countable
    exact Cardinal.not_countable_real hcount_univ
  have : Infinite (badᶜ : Set ℝ) := Set.infinite_coe_iff.mpr hcompl_inf
  let embNat : ℕ ↪ (badᶜ : Set ℝ) := Infinite.natEmbedding (badᶜ : Set ℝ)
  let u : ℕ → ℝ := fun k ↦ (embNat k).1
  have hu_mem : ∀ k : ℕ, u k ∈ badᶜ := fun k ↦ (embNat k).2
  have hu_inj : Function.Injective u := fun _ _ hab ↦ embNat.injective (Subtype.ext hab)
  have hker_single : ∀ k : ℕ, lp.single 2 (u k) (1 : ℂ) ∈ T.ker := by
    intro k
    change T (lp.single 2 (u k) (1 : ℂ)) = 0
    refine lp.ext (funext fun p ↦ ?_)
    have hcoord : (T (lp.single 2 (u k) (1 : ℂ))) p =
        star ((ContinuousLinearMap.adjoint T (lp.single 2 p (1 : ℂ))) (u k)) := by
      calc (T (lp.single 2 (u k) (1 : ℂ))) p
          = inner ℂ (lp.single 2 p (1 : ℂ)) (T (lp.single 2 (u k) (1 : ℂ))) := by
            rw [lp.inner_single_left]; simp
        _ = inner ℂ (ContinuousLinearMap.adjoint T (lp.single 2 p (1 : ℂ)))
              (lp.single 2 (u k) (1 : ℂ)) :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = star ((ContinuousLinearMap.adjoint T (lp.single 2 p (1 : ℂ))) (u k)) := by
            rw [lp.inner_single_right]; simp
    rw [hcoord, lp.coeFn_zero, Pi.zero_apply, star_eq_zero]
    have hnot_bad := hu_mem k
    simp only [bad, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not]
      at hnot_bad
    exact hnot_bad p
  let b : ℕ → T.ker := fun k ↦ ⟨lp.single 2 (u k) (1 : ℂ), hker_single k⟩
  let e : (ℕ →₀ ℂ) →ₗ[ℂ] T.ker := Finsupp.linearCombination ℂ b
  have he_eval (v : ℕ →₀ ℂ) (k : ℕ) : (e v : lp (fun _ : ℝ ↦ ℂ) 2) (u k) = v k := by
    induction v using Finsupp.induction_linear with
    | zero => simp [e]
    | add f g hf hg => simp [map_add, hf, hg]
    | single m c =>
      have hsingle : (e (Finsupp.single m c) : lp (fun _ : ℝ ↦ ℂ) 2) =
          lp.single 2 (u m) c := by
        rw [Finsupp.linearCombination_single, Submodule.coe_smul]
        simpa [b] using (lp.single_smul (E := fun _ : ℝ ↦ ℂ) 2 (u m) c (1 : ℂ)).symm
      rw [hsingle, lp.single_apply, Pi.single_apply, Finsupp.single_apply]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hukm : u k ≠ u m := fun h ↦ hkm (hu_inj h)
        simp [hukm, Ne.symm hkm]
  have hinj : Function.Injective e := fun v₁ v₂ hv ↦ Finsupp.ext fun k ↦
    (he_eval v₁ k).symm.trans
      ((congrArg (fun x : lp (fun _ : ℝ ↦ ℂ) 2 ↦ x (u k)) (congrArg Subtype.val hv)).trans
        (he_eval v₂ k))
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective e hinj
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

private lemma range_eq_bot_of_subsingleton_domain
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [Subsingleton E] (T : E →L[ℂ] F) : T.range = ⊥ := by
  ext y
  simp only [LinearMap.mem_range, coe_coe, Submodule.mem_bot]
  exact ⟨by rintro ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero],
    fun hy ↦ ⟨0, by rw [map_zero, hy]⟩⟩

private lemma isIsoUpToFiniteDim_of_subsingleton
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [Subsingleton E] [Subsingleton F] : IsIsoUpToFiniteDim E F := by
  let e0 : (⊥ : Submodule ℂ E) ≃ₗ[ℂ] (⊥ : Submodule ℂ F) :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
  let e : (⊥ : Submodule ℂ E) ≃L[ℂ] (⊥ : Submodule ℂ F) :=
    { e0 with
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have hbotE : (⊥ : Submodule ℂ E) = ⊤ :=
    Submodule.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩
  have hbotF : (⊥ : Submodule ℂ F) = ⊤ :=
    Submodule.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩
  have hcE : IsCompl (⊥ : Submodule ℂ E) (⊥ : Submodule ℂ E) :=
    ⟨disjoint_bot_left, fun _ hac _ ↦ hbotE.symm.trans_le hac⟩
  have hcF : IsCompl (⊥ : Submodule ℂ F) (⊥ : Submodule ℂ F) :=
    ⟨disjoint_bot_left, fun _ hac _ ↦ hbotF.symm.trans_le hac⟩
  refine ⟨⊥, ⊥, ⊥, ⊥, ⟨hcE, ?_⟩, ⟨hcF, ?_⟩, inferInstance, inferInstance, ⟨e⟩⟩
  · have hfn : ⇑((⊥ : Submodule ℂ E).projection (⊥ : Submodule ℂ E) hcE) = fun _ ↦ (0 : E) :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hfn]
    exact continuous_const
  · have hfn : ⇑((⊥ : Submodule ℂ F).projection (⊥ : Submodule ℂ F) hcF) = fun _ ↦ (0 : F) :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hfn]
    exact continuous_const

end Helpers

section WitnessesAndCounterexamples

/-- Coordinate Hilbert space family for `erratum1_unshifted_hypotheses_counterexample`:
$X_0 = \ell^2(\mathbb{N} \times \mathbb{N})$ and $X_1 = \ell^2(\mathbb{R})$. -/
abbrev Erratum1Space (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => lp (fun _ : ℕ × ℕ ↦ ℂ) 2
  | ⟨1, _⟩ => lp (fun _ : ℝ ↦ ℂ) 2

noncomputable instance instNormedAddCommGroupErratum1Space (i : Fin 2) :
    NormedAddCommGroup (Erratum1Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

noncomputable instance instNormedSpaceErratum1Space (i : Fin 2) :
    NormedSpace ℂ (Erratum1Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

instance instCompleteSpaceErratum1Space (i : Fin 2) :
    CompleteSpace (Erratum1Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- Coordinate Hilbert space family for `erratum2_cor46_omitted_delta_counterexample`:
$X_0 = \ell^2(\mathbb{N})$ and $X_1 = \mathbb{C} \times \ell^2(\mathbb{N} \times \mathbb{N})$. -/
abbrev Erratum2Space (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => lp (fun _ : ℕ ↦ ℂ) 2
  | ⟨1, _⟩ => ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2

noncomputable instance instNormedAddCommGroupErratum2Space (i : Fin 2) :
    NormedAddCommGroup (Erratum2Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

noncomputable instance instNormedSpaceErratum2Space (i : Fin 2) :
    NormedSpace ℂ (Erratum2Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

instance instCompleteSpaceErratum2Space (i : Fin 2) :
    CompleteSpace (Erratum2Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

private lemma isRelativelyRegular_lpDoubleShift :
    IsRelativelyRegular
      (ContinuousLinearMap.lpDoubleShift :
        lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2) := by
  let V : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
    ContinuousLinearMap.lpDoubleShift
  have hV_left : V.HasLeftInverse := by
    refine ⟨ContinuousLinearMap.adjoint V, fun f ↦ ?_⟩
    refine lp.ext (funext fun p ↦ ?_)
    calc ((ContinuousLinearMap.adjoint V) (V f)) p
        = inner ℂ (lp.single 2 p (1 : ℂ)) ((ContinuousLinearMap.adjoint V) (V f)) := by
            rw [lp.inner_single_left]; simp
      _ = inner ℂ (V (lp.single 2 p (1 : ℂ))) (V f) :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = inner ℂ (lp.single 2 (p.1, p.2 + 1) (1 : ℂ)) (V f) := by
          rw [lpDoubleShift_single]
      _ = (V f) (p.1, p.2 + 1) := by rw [lp.inner_single_left]; simp
      _ = f p := lpDoubleShift_apply_succ f p.1 p.2
  obtain ⟨L, hL⟩ := hV_left
  exact ⟨L, ContinuousLinearMap.ext fun x ↦ by
    change V (L (V x)) = V x
    rw [hL x]⟩

/-- **Counterexample to Erratum 1 (`arXiv:2108.12310v1`, Sections 3 and 4)**:
With $X_0 = \ell^2(\mathbb{N} \times \mathbb{N})$, $X_1 = \ell^2(\mathbb{R})$,
$D_0 = 2I + \mathrm{lpDoubleShift}$, and $D_1 = 2I$, the unshifted ($\lambda = 0$) hypotheses of
Theorems 3.1, 3.5, 3.7, 4.1, 4.3 and Corollaries 3.2, 3.6, 3.8, 4.2, 4.4 all hold, yet at
$\lambda = 2$ we have $2 \notin \sigma_{le}(D_0) \cup \Delta_2$ while
$2 \in \bigcap_{A \in \mathcal{B}_2} \sigma_{le}(T_2^d(A))$. -/
theorem erratum1_unshifted_hypotheses_counterexample :
    let D : ∀ i : Fin 2, Erratum1Space i →L[ℂ] Erratum1Space i := fun i ↦
      match i with
      | ⟨0, _⟩ => (2 : ℂ) • 1 + ContinuousLinearMap.lpDoubleShift
      | ⟨1, _⟩ => (2 : ℂ) • 1
    (∀ i : Fin 2, IsRelativelyRegular (D i - (0 : ℂ) • 1)) ∧
      IsEmbedded (D (1 : Fin 2) - (0 : ℂ) • 1).ker
        (Erratum1Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) ∧
      IsStronglyEmbedded (D (1 : Fin 2) - (0 : ℂ) • 1).ker
        (Erratum1Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) ∧
      IsIsoUpToFiniteDim (D (1 : Fin 2) - (0 : ℂ) • 1).ker
        (Erratum1Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) ∧
      (2 : ℂ) ∉ leftEssentialSpectrum (D (0 : Fin 2)) ∪
        { μ ∈ leftEssentialSpectrum (D (1 : Fin 2)) |
          (D (0 : Fin 2) - μ • 1).range.CoFG } ∧
      (∀ A : UpperTriangularTuple Erratum1Space,
        (2 : ℂ) ∈ leftEssentialSpectrum (upperTriangularOp D A)) := by
  intro D
  have hu0 : IsUnit (D (0 : Fin 2) - (0 : ℂ) • 1) := by
    simpa [D] using isUnit_two_add_of_opNorm_le_one opNorm_lpDoubleShift_le_one
  have hu1 : IsUnit (D (1 : Fin 2) - (0 : ℂ) • 1) := by
    have : D (1 : Fin 2) - (0 : ℂ) • 1 =
        (2 : ℂ) • (1 : Erratum1Space (1 : Fin 2) →L[ℂ] Erratum1Space (1 : Fin 2)) := by
      simp [D]
    rw [this]
    exact isUnit_smul_one two_ne_zero
  have hreg : ∀ i : Fin 2, IsRelativelyRegular (D i - (0 : ℂ) • 1) := by
    intro i
    fin_cases i
    · exact isRelativelyRegular_of_isUnit hu0
    · exact isRelativelyRegular_of_isUnit hu1
  have hker1 : (D (1 : Fin 2) - (0 : ℂ) • 1).ker = ⊥ :=
    (ker_eq_bot_and_range_eq_top_of_isUnit hu1).1
  have hrange0 : (D (0 : Fin 2) - (0 : ℂ) • 1).range = ⊤ :=
    (ker_eq_bot_and_range_eq_top_of_isUnit hu0).2
  have : Subsingleton (D (1 : Fin 2) - (0 : ℂ) • 1).ker := by rw [hker1]; infer_instance
  have : Subsingleton (Erratum1Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) := by
    rw [hrange0]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  have hemb : IsEmbedded (D (1 : Fin 2) - (0 : ℂ) • 1).ker
      (Erratum1Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) :=
    isEmbedded_iff.mpr ⟨0, ⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩
  have hstrong : IsStronglyEmbedded (D (1 : Fin 2) - (0 : ℂ) • 1).ker
      (Erratum1Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) :=
    ⟨0, ⟨0, fun _ ↦ Subsingleton.elim _ _⟩, inferInstance⟩
  have hiso : IsIsoUpToFiniteDim (D (1 : Fin 2) - (0 : ℂ) • 1).ker
      (Erratum1Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) :=
    isIsoUpToFiniteDim_of_subsingleton
  have hD0_sub2 : D (0 : Fin 2) - (2 : ℂ) • 1 = ContinuousLinearMap.lpDoubleShift := by
    ext x; simp [D]
  have hnot_rhs : (2 : ℂ) ∉ leftEssentialSpectrum (D (0 : Fin 2)) ∪
      { μ ∈ leftEssentialSpectrum (D (1 : Fin 2)) |
        (D (0 : Fin 2) - μ • 1).range.CoFG } := by
    rintro (h1 | ⟨_, h2⟩)
    · rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff] at h1
      apply h1
      rw [hD0_sub2]
      exact (isLeftFredholm_iff_isUpperSemiFredholm _).mpr isUpperSemiFredholm_lpDoubleShift
    · rw [hD0_sub2] at h2
      exact (deficiency_eq_top_iff _).mp deficiency_lpDoubleShift h2
  have hall_lhs : ∀ A : UpperTriangularTuple Erratum1Space,
      (2 : ℂ) ∈ leftEssentialSpectrum (upperTriangularOp D A) := by
    intro A hle
    have hfin_ker : FiniteDimensional ℂ (shiftOp (upperTriangularOp D A) (2 : ℂ)).ker :=
      ((isLeftFredholm_iff _).mp hle).1
    let A01 : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
      A (0 : Fin 2) (1 : Fin 2) (by decide)
    let ι : A01.ker →ₗ[ℂ] (shiftOp (upperTriangularOp D A) (2 : ℂ)).ker :=
      { toFun := fun v ↦ ⟨fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => v.1, by
          ext i
          rcases i with ⟨_ | _ | _, hi⟩
          · have hv : A01 v.1 = 0 := v.2
            simp [shiftOp_apply, upperTriangularOp_apply, Fin.sum_univ_two, A01, hv]
          · simp [shiftOp_apply, upperTriangularOp_apply, D, Fin.sum_univ_two]
          · omega⟩
        map_add' := fun _ _ ↦ by
          apply Subtype.ext; ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by
          apply Subtype.ext; ext i; fin_cases i <;> simp }
    have hinj : Function.Injective ι := by
      intro u v h
      apply Subtype.ext
      exact congrArg
        (fun w : (shiftOp (upperTriangularOp D A) (2 : ℂ)).ker ↦ w.1 (1 : Fin 2)) h
    exact not_finiteDimensional_ker_lpReal_to_lpNatProd A01
      (FiniteDimensional.of_injective ι hinj)
  exact ⟨hreg, hemb, hstrong, hiso, hnot_rhs, hall_lhs⟩

private lemma index_erratum2_D1 :
    let D1 : (ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) →L[ℂ] (ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
      ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)).prodMap (0 : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] _)
    (D1 - (2 : ℂ) • 1).IsFredholm ∧ (D1 - (2 : ℂ) • 1).index = 0 := by
  intro D1
  have hD1_sub2 : D1 - (2 : ℂ) • 1 =
      (0 : ℂ →L[ℂ] ℂ).prodMap ((-2 : ℂ) • (1 : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] _)) := by
    ext ⟨c, f⟩ <;> simp [D1, sub_eq_add_neg]
  have hD1_fred : (D1 - (2 : ℂ) • 1).IsFredholm := by
    refine IsFredholm.of_finite_ker_coker _ ?_ ?_
    · have hker_le :
          (D1 - (2 : ℂ) • 1).ker ≤ LinearMap.ker (LinearMap.snd ℂ ℂ _) := by
        rintro ⟨c, f⟩ h
        have hf : ((D1 - (2 : ℂ) • 1) (c, f)).2 = 0 :=
          congrArg (Prod.snd : ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2 → _) h
        rw [hD1_sub2] at hf
        change (-2 : ℂ) • f = 0 at hf
        exact (smul_eq_zero.mp hf).resolve_left (by norm_num)
      let ψ : (D1 - (2 : ℂ) • 1).ker →ₗ[ℂ] ℂ :=
        (LinearMap.fst ℂ ℂ _).comp (D1 - (2 : ℂ) • 1).ker.subtype
      have hinj : Function.Injective ψ := by
        rintro ⟨⟨c₁, f₁⟩, h₁⟩ ⟨⟨c₂, f₂⟩, h₂⟩ hc
        have hf₁ : f₁ = 0 := hker_le h₁
        have hf₂ : f₂ = 0 := hker_le h₂
        have hc' : c₁ = c₂ := hc
        subst hf₁; subst hf₂; subst hc'; rfl
      exact FiniteDimensional.of_injective ψ hinj
    · let π₁ : (ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ _
      have hker_le : LinearMap.ker π₁ ≤ (D1 - (2 : ℂ) • 1).range := by
        rintro ⟨c, f⟩ hc
        have hc0 : c = 0 := hc
        subst hc0
        refine ⟨(0, (-(1 / 2 : ℂ)) • f), ?_⟩
        ext <;> simp [hD1_sub2, smul_smul]
      let q : ((ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ⧸ LinearMap.ker π₁) →ₗ[ℂ]
          ((ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ⧸ (D1 - (2 : ℂ) • 1).range) :=
        Submodule.factor hker_le
      have : FiniteDimensional ℂ ((ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ⧸ LinearMap.ker π₁) :=
        (LinearMap.quotKerEquivRange π₁).symm.finiteDimensional
      exact Module.Finite.of_surjective q (Submodule.factor_surjective hker_le)
  refine ⟨hD1_fred, ?_⟩
  have hnull1 : (D1 - (2 : ℂ) • 1).nullity = 1 := by
    have hker_eq : (D1 - (2 : ℂ) • 1).ker =
        LinearMap.ker (LinearMap.snd ℂ ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)) := by
      ext ⟨c, f⟩
      simp only [LinearMap.mem_ker, coe_coe, LinearMap.snd_apply]
      rw [hD1_sub2]
      change (0, (-2 : ℂ) • f) = (0, 0) ↔ f = 0
      simp only [Prod.mk.injEq, true_and]
      exact ⟨fun hf ↦ (smul_eq_zero.mp hf).resolve_left (by norm_num), fun hf ↦ by simp [hf]⟩
    have heq : (D1 - (2 : ℂ) • 1).ker ≃ₗ[ℂ] ℂ :=
      (LinearEquiv.ofEq _ _ hker_eq).trans
        { toFun := fun v ↦ v.1.1
          invFun := fun c ↦ ⟨(c, 0), rfl⟩
          left_inv := fun ⟨⟨c, f⟩, hf⟩ ↦ by
            have hf0 : f = 0 := hf
            subst hf0; rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hcofg : FiniteDimensional ℂ (D1 - (2 : ℂ) • 1).ker := hD1_fred.finite_ker
    rw [← ENat.natCast_toNat ((nullity_lt_top_iff _).mpr hcofg).ne,
      ContinuousLinearMap.nullity_def, LinearMap.toNat_nullity_eq_finrank,
      heq.finrank_eq, Module.finrank_self, Nat.cast_one]
  have hdef1 : (D1 - (2 : ℂ) • 1).deficiency = 1 := by
    have hrange_eq : (D1 - (2 : ℂ) • 1).range =
        LinearMap.ker (LinearMap.fst ℂ ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)) := by
      ext ⟨c, f⟩
      simp only [LinearMap.mem_range, coe_coe, LinearMap.mem_ker, LinearMap.fst_apply]
      rw [hD1_sub2]
      change (∃ p : ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2, (0, (-2 : ℂ) • p.2) = (c, f)) ↔ c = 0
      simp only [Prod.mk.injEq]
      refine ⟨by rintro ⟨⟨_, _⟩, rfl, _⟩; rfl, fun hc ↦ ?_⟩
      exact ⟨(0, (-(1 / 2 : ℂ)) • f), hc.symm, by simp [smul_smul]⟩
    have heq : ((ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ⧸ (D1 - (2 : ℂ) • 1).range) ≃ₗ[ℂ] ℂ :=
      (Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℂ _) (by simpa using hrange_eq)).trans
        (LinearMap.quotKerEquivOfSurjective (LinearMap.fst ℂ ℂ _) fun c ↦ ⟨(c, 0), rfl⟩)
    have hcofg : (D1 - (2 : ℂ) • 1).range.CoFG := hD1_fred.finite_coker
    rw [← ENat.natCast_toNat ((deficiency_lt_top_iff _).mpr hcofg).ne,
      ContinuousLinearMap.deficiency_def, LinearMap.toNat_deficiency_eq_finrank,
      heq.finrank_eq, Module.finrank_self, Nat.cast_one]
  have : FiniteDimensional ℂ (D1 - (2 : ℂ) • 1).ker := hD1_fred.finite_ker
  have : FiniteDimensional ℂ ((ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ⧸ (D1 - (2 : ℂ) • 1).range) :=
    hD1_fred.finite_coker
  rw [(D1 - (2 : ℂ) • 1).index_def, LinearMap.index_eq_finrank_sub]
  have hfin1 : Module.finrank ℂ (D1 - (2 : ℂ) • 1).ker = 1 := by
    have h1 := congrArg ENat.toNat hnull1
    rw [ContinuousLinearMap.nullity_def, LinearMap.toNat_nullity_eq_finrank] at h1
    simpa using h1
  have hfin2 :
      Module.finrank ℂ ((ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ⧸ (D1 - (2 : ℂ) • 1).range) = 1 := by
    have h2 := congrArg ENat.toNat hdef1
    rw [ContinuousLinearMap.deficiency_def, LinearMap.toNat_deficiency_eq_finrank] at h2
    simpa using h2
  rw [hfin1, hfin2, sub_self]

/-- **Counterexample to Erratum 2 (`arXiv:2108.12310v1`, Corollary 4.6)**:
With $X_0 = \ell^2(\mathbb{N})$, $X_1 = \mathbb{C} \times \ell^2(\mathbb{N} \times \mathbb{N})$,
$D_0 = 2I + \mathrm{lpRightShift}$, and $D_1(c, f) = (2c, 0)$, both $D_0$ and $D_1$ are regular at
$\lambda = 0$ with
$X_0/\mathcal{R}(D_0) = \{0\} \prec \mathcal{N}(D_1) \cong \ell^2(\mathbb{N} \times \mathbb{N})$,
yet at $\lambda = 2$ we have $2 \notin \sigma_{re}(D_1) \cup \Delta_1$ while
$2 \in \Delta_3 \subseteq \bigcap_{A \in \mathcal{B}_2} \sigma_{rw}(T_2^d(A))$. -/
theorem erratum2_cor46_omitted_delta_counterexample :
    let D1 : (ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) →L[ℂ] (ℂ × lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
      ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)).prodMap (0 : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] _)
    let D : ∀ i : Fin 2, Erratum2Space i →L[ℂ] Erratum2Space i := fun i ↦
      match i with
      | ⟨0, _⟩ => (2 : ℂ) • 1 + lpRightShift
      | ⟨1, _⟩ => D1
    (∀ i : Fin 2, IsRelativelyRegular (D i - (0 : ℂ) • 1)) ∧
      IsEssentiallyEmbedded (Erratum2Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range)
        (D (1 : Fin 2) - (0 : ℂ) • 1).ker ∧
      (2 : ℂ) ∉ rightEssentialSpectrum (D (1 : Fin 2)) ∪
        { μ ∈ rightEssentialSpectrum (D (0 : Fin 2)) |
          (D (1 : Fin 2) - μ • 1).nullity < ⊤ } ∧
      (∀ A : UpperTriangularTuple Erratum2Space,
        (2 : ℂ) ∈ rightWeylSpectrum (upperTriangularOp D A)) := by
  intro D1 D
  have hu0 : IsUnit (D (0 : Fin 2) - (0 : ℂ) • 1) := by
    simpa [D] using isUnit_two_add_of_opNorm_le_one opNorm_lpRightShift_le_one
  have hreg : ∀ i : Fin 2, IsRelativelyRegular (D i - (0 : ℂ) • 1) := by
    intro i
    fin_cases i
    · exact isRelativelyRegular_of_isUnit hu0
    · refine ⟨((1 / 4 : ℂ) • D1), ?_⟩
      refine ContinuousLinearMap.ext fun ⟨c, f⟩ ↦ Prod.ext ?_ ?_
      · simp [D, D1]; ring
      · simp [D, D1]
  have hrange0 : (D (0 : Fin 2) - (0 : ℂ) • 1).range = ⊤ :=
    (ker_eq_bot_and_range_eq_top_of_isUnit hu0).2
  have : Subsingleton (Erratum2Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range) := by
    rw [hrange0]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  have hess : IsEssentiallyEmbedded
      (Erratum2Space (0 : Fin 2) ⧸ (D (0 : Fin 2) - (0 : ℂ) • 1).range)
      (D (1 : Fin 2) - (0 : ℂ) • 1).ker := by
    refine ⟨isEmbedded_iff.mpr ⟨0, ⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩, fun T hfin ↦ ?_⟩
    have hTrange : T.range = ⊥ := range_eq_bot_of_subsingleton_domain T
    have : FiniteDimensional ℂ ((D (1 : Fin 2) - (0 : ℂ) • 1).ker ⧸ T.range) := hfin
    have : FiniteDimensional ℂ (D (1 : Fin 2) - (0 : ℂ) • 1).ker :=
      (Submodule.quotEquivOfEqBot T.range hTrange).finiteDimensional
    let emb : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →ₗ[ℂ] (D (1 : Fin 2) - (0 : ℂ) • 1).ker :=
      { toFun := fun f ↦ ⟨(0, f), by simp [D, D1]⟩
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
        map_smul' := fun c _ ↦ Subtype.ext (Prod.ext (smul_zero c).symm rfl) }
    have hinj : Function.Injective emb := fun _ _ h ↦
      congrArg (fun z : (D (1 : Fin 2) - (0 : ℂ) • 1).ker ↦ z.1.2) h
    have : FiniteDimensional ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
      FiniteDimensional.of_injective emb hinj
    have hnot_cofg := (deficiency_eq_top_iff ContinuousLinearMap.lpDoubleShift).mp
      deficiency_lpDoubleShift
    exact hnot_cofg inferInstance
  have hD0_sub2 : D (0 : Fin 2) - (2 : ℂ) • 1 = lpRightShift := by
    ext x; simp [D]
  obtain ⟨hD1_fred, hidx1⟩ := index_erratum2_D1
  have hnot_rhs : (2 : ℂ) ∉ rightEssentialSpectrum (D (1 : Fin 2)) ∪
      { μ ∈ rightEssentialSpectrum (D (0 : Fin 2)) |
        (D (1 : Fin 2) - μ • 1).nullity < ⊤ } := by
    rintro (h1 | ⟨h0, _⟩)
    · rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff] at h1
      exact h1 ((isRightFredholm_iff_hasClosedFiniteCoker _).mpr hD1_fred.hasClosedFiniteCoker)
    · rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff, hD0_sub2] at h0
      exact h0 ((isRightFredholm_iff_hasClosedFiniteCoker _).mpr
        isFredholm_lpRightShift.hasClosedFiniteCoker)
  have hall_rw : ∀ A : UpperTriangularTuple Erratum2Space,
      (2 : ℂ) ∈ rightWeylSpectrum (upperTriangularOp D A) := by
    intro A hrw
    have hD0_fred : (D (0 : Fin 2) - (2 : ℂ) • 1).IsFredholm := by
      rw [hD0_sub2]; exact isFredholm_lpRightShift
    have hT_fred : (shiftOp (upperTriangularOp D A) (2 : ℂ)).IsFredholm := by
      have hshift : shiftOp (upperTriangularOp D A) (2 : ℂ) =
          -(upperTriangularOp (fun i ↦ D i - (2 : ℂ) • 1) A) := by
        ext x i; simp [shiftOp_apply, upperTriangularOp_apply]; abel
      rw [hshift]
      refine (isFredholm_upperTriangularOp_and_index_eq_sum
        (fun i ↦ D i - (2 : ℂ) • 1) A ?_).1.neg
      intro i; fin_cases i
      · exact hD0_fred
      · exact hD1_fred
    have hsum_idx : (shiftOp (upperTriangularOp D A) (2 : ℂ)).index =
        (D (0 : Fin 2) - (2 : ℂ) • 1).index + (D (1 : Fin 2) - (2 : ℂ) • 1).index := by
      have hshift : shiftOp (upperTriangularOp D A) (2 : ℂ) =
          -(upperTriangularOp (fun i ↦ D i - (2 : ℂ) • 1) A) := by
        ext x i; simp [shiftOp_apply, upperTriangularOp_apply]; abel
      rw [hshift, ContinuousLinearMap.index_neg]
      have h := (isFredholm_upperTriangularOp_and_index_eq_sum
        (fun i ↦ D i - (2 : ℂ) • 1) A (fun i ↦ by fin_cases i <;> assumption)).2
      simpa [Fin.sum_univ_two] using h
    have hidx0 : (D (0 : Fin 2) - (2 : ℂ) • 1).index = -1 := by
      rw [hD0_sub2]
      have : FiniteDimensional ℂ lpRightShift.ker := isFredholm_lpRightShift.finite_ker
      have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ lpRightShift.range) :=
        isFredholm_lpRightShift.finite_coker
      rw [lpRightShift.index_def, LinearMap.index_eq_finrank_sub]
      have h1 : Module.finrank ℂ lpRightShift.ker = 0 := by
        have h := congrArg ENat.toNat nullity_lpRightShift
        rw [ContinuousLinearMap.nullity_def, LinearMap.toNat_nullity_eq_finrank] at h
        simpa using h
      rw [h1, finrank_coker_lpRightShift]
      omega
    have hRW : IsRightWeyl (shiftOp (upperTriangularOp D A) (2 : ℂ)) := hrw
    rw [isRightWeyl_iff_zero_le_extendedIndex, extendedIndex_of_isFredholm hT_fred,
      EReal.coe_nonneg, Int.cast_nonneg_iff] at hRW
    have hnonneg : 0 ≤ (shiftOp (upperTriangularOp D A) (2 : ℂ)).index := hRW.2
    have hidx1' : (D (1 : Fin 2) - (2 : ℂ) • 1).index = 0 := hidx1
    omega
  exact ⟨hreg, hess, hnot_rhs, hall_rw⟩

/-- **Counterexample to Erratum 3 (`arXiv:2108.12310v1`, Subsections 3.1 and 4.1)**:
With $X_0 = \ell^2(\mathbb{N} \times \mathbb{N})$ (separable), $X_1 = \ell^2(\mathbb{R})$
(non-separable), $D_0 = \mathrm{lpDoubleShift}$, and $D_1 = 0$, both $D_0$ and $D_1$ are relatively
regular at $\lambda = 0$, and
$\sigma_{le}(T_2^d(A)) = \sigma_{le}(D_0) \cup \sigma_{le}(D_1)$ holds for every
$A \in \mathcal{B}_2$, even though $0 \in \sigma_{le}(D_1) \setminus \sigma_{le}(D_0)$ and
$\beta(D_0) = \infty$ violates the printed necessity condition of Corollary 3.9 when embedding
hypotheses are omitted. -/
theorem erratum3_union_without_embedding_counterexample :
    let D : ∀ i : Fin 2, Erratum1Space i →L[ℂ] Erratum1Space i := fun i ↦
      match i with
      | ⟨0, _⟩ => ContinuousLinearMap.lpDoubleShift
      | ⟨1, _⟩ => 0
    (∀ i : Fin 2, IsRelativelyRegular (D i - (0 : ℂ) • 1)) ∧
      (∀ A : UpperTriangularTuple Erratum1Space,
        leftEssentialSpectrum (upperTriangularOp D A) =
          leftEssentialSpectrum (D (0 : Fin 2)) ∪ leftEssentialSpectrum (D (1 : Fin 2))) ∧
      (0 : ℂ) ∈ leftEssentialSpectrum (D (1 : Fin 2)) \
        leftEssentialSpectrum (D (0 : Fin 2)) ∧
      ¬ (D (0 : Fin 2) - (0 : ℂ) • 1).range.CoFG := by
  intro D
  have h0_not_le : (0 : ℂ) ∉ leftEssentialSpectrum (D (0 : Fin 2)) := by
    rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff, not_not]
    have : D (0 : Fin 2) - (0 : ℂ) • 1 = ContinuousLinearMap.lpDoubleShift := by simp [D]
    rw [this]
    exact (isLeftFredholm_iff_isUpperSemiFredholm _).mpr isUpperSemiFredholm_lpDoubleShift
  have h0_in_le1 : (0 : ℂ) ∈ leftEssentialSpectrum (D (1 : Fin 2)) := by
    rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]
    intro hle
    have hker : (D (1 : Fin 2) - (0 : ℂ) • 1).ker = ⊤ := by
      ext x; simp [D]
    have hfin : FiniteDimensional ℂ (lp (fun _ : ℝ ↦ ℂ) 2) := by
      have : FiniteDimensional ℂ (D (1 : Fin 2) - (0 : ℂ) • 1).ker :=
        ((isLeftFredholm_iff _).mp hle).1
      rw [hker] at this
      exact (Submodule.topEquiv (R := ℂ) (M := lp (fun _ : ℝ ↦ ℂ) 2)).finiteDimensional
    exact not_finiteDimensional_ker_lpReal_to_lpNatProd 0 (by
      have : (0 : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2).ker = ⊤ := by
        ext x; simp
      rw [this]
      exact (Submodule.topEquiv (R := ℂ) (M := lp (fun _ : ℝ ↦ ℂ) 2)).symm.finiteDimensional)
  have hnot_cofg0 : ¬ (D (0 : Fin 2) - (0 : ℂ) • 1).range.CoFG := by
    have : D (0 : Fin 2) - (0 : ℂ) • 1 = ContinuousLinearMap.lpDoubleShift := by simp [D]
    rw [this]
    exact (deficiency_eq_top_iff _).mp deficiency_lpDoubleShift
  have hreg : ∀ i : Fin 2, IsRelativelyRegular (D i - (0 : ℂ) • 1) := by
    intro i
    fin_cases i
    · have : D (0 : Fin 2) - (0 : ℂ) • 1 = ContinuousLinearMap.lpDoubleShift := by simp [D]
      rw [this]
      exact isRelativelyRegular_lpDoubleShift
    · exact ⟨0, by ext x; simp [D]⟩
  have hunion : ∀ A : UpperTriangularTuple Erratum1Space,
      leftEssentialSpectrum (upperTriangularOp D A) =
        leftEssentialSpectrum (D (0 : Fin 2)) ∪ leftEssentialSpectrum (D (1 : Fin 2)) := by
    intro A
    apply Set.Subset.antisymm
    · intro μ hμ
      have hsub := leftEssentialSpectrum_subset_iUnion D A hμ
      rcases Set.mem_iUnion.mp hsub with ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro μ (hμ0 | hμ1)
      · exact leftEssentialSpectrum_fst_subset (by omega) D A hμ0
      · have hμ_eq : μ = 0 := by
          by_contra hne
          rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff] at hμ1
          apply hμ1
          have hinv : IsUnit (D (1 : Fin 2) - μ • 1) := by
            have : D (1 : Fin 2) - μ • 1 =
                (-μ) • (1 : Erratum1Space (1 : Fin 2) →L[ℂ] Erratum1Space (1 : Fin 2)) := by
              ext x; simp [D, sub_eq_add_neg]
            rw [this]
            exact isUnit_smul_one (neg_ne_zero.mpr hne)
          obtain ⟨hker_bot, hrange_top⟩ := ker_eq_bot_and_range_eq_top_of_isUnit hinv
          refine (isLeftFredholm_iff _).mpr ⟨?_, ?_⟩
          · rw [hker_bot]; infer_instance
          · rw [hrange_top, Submodule.top_coe]
            exact isClosed_univ
        subst hμ_eq
        rw [mem_leftEssentialSpectrum_iff]
        intro hle
        have hfin_ker : FiniteDimensional ℂ (shiftOp (upperTriangularOp D A) (0 : ℂ)).ker :=
          ((isLeftFredholm_iff _).mp hle).1
        let A01 : lp (fun _ : ℝ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
          A (0 : Fin 2) (1 : Fin 2) (by decide)
        let ι : A01.ker →ₗ[ℂ] (shiftOp (upperTriangularOp D A) (0 : ℂ)).ker :=
          { toFun := fun v ↦ ⟨fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => v.1, by
              ext i
              rcases i with ⟨_ | _ | _, hi⟩
              · have hv : A01 v.1 = 0 := v.2
                simp [shiftOp_apply, upperTriangularOp_apply, Fin.sum_univ_two, A01, hv]
              · simp [shiftOp_apply, upperTriangularOp_apply, D, Fin.sum_univ_two]
              · omega⟩
            map_add' := fun _ _ ↦ by
              apply Subtype.ext; ext i; fin_cases i <;> simp
            map_smul' := fun _ _ ↦ by
              apply Subtype.ext; ext i; fin_cases i <;> simp }
        have hinj : Function.Injective ι := by
          intro u v h
          apply Subtype.ext
          exact congrArg
            (fun w : (shiftOp (upperTriangularOp D A) (0 : ℂ)).ker ↦ w.1 (1 : Fin 2)) h
        exact not_finiteDimensional_ker_lpReal_to_lpNatProd A01
          (FiniteDimensional.of_injective ι hinj)
  exact ⟨hreg, hunion, ⟨h0_in_le1, h0_not_le⟩, hnot_cofg0⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2108_12310
