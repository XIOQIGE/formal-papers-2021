module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Moment and exponential tail estimations for norms of random variables and random operators
   in mixed (anisotropic) Lebesgue-Riesz spaces", arXiv:2110.03430,
   https://arxiv.org/abs/2110.03430. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03430.AnisotropicLpBase

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Anisotropic Lebesgue–Riesz Spaces: Factorization, Hölder, and Permutation Inequalities

This module builds on `Papers.arxiv_2110_03430.AnisotropicLpBase` to establish the remaining
Section 1 properties of mixed (anisotropic) Lebesgue–Riesz spaces from Formica, Ostrovsky, and
Sirota (`arXiv:2110.03430v1`) under standard Lean axioms: tensor factorization, exponent-order
non-commutativity witnesses, algebraic closure and `Submodule` structure, anisotropic Hölder and
integral pairing inequalities, and the Benedek–Panzone / generalized Minkowski permutation
inequality.

## Main declarations

* `Papers.arxiv_2110_03430.eAnisotropicNorm_two_mul`,
  `Papers.arxiv_2110_03430.anisotropicNorm_two_mul`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_prod`,
  `Papers.arxiv_2110_03430.anisotropicNorm_prod`,
  `Papers.arxiv_2110_03430.MemAnisotropicLp.prod`:
  `2`-variable and `l`-variable tensor factorization formulas.
* `Papers.arxiv_2110_03430.exists_eAnisotropicNorm_two_ne_swap_exp`,
  `Papers.arxiv_2110_03430.exists_anisotropicNorm_two_ne_swap_exp`,
  `Papers.arxiv_2110_03430.exists_anisotropicNorm_two_ne_swap_vars`:
  non-commutativity witnesses on `(0, 1)²` and `Bool × Bool`.
* `Papers.arxiv_2110_03430.eAnisotropicNorm_add_le`,
  `Papers.arxiv_2110_03430.anisotropicNorm_add_le`,
  `Papers.arxiv_2110_03430.anisotropicLpSubmodule`:
  Minkowski triangle inequality and vector subspace structure for `∀ k, 1 ≤ p k`.
* `Papers.arxiv_2110_03430.eAnisotropicNorm_mul_le`,
  `Papers.arxiv_2110_03430.anisotropicNorm_mul_le`,
  `Papers.arxiv_2110_03430.lintegral_mul_le_eAnisotropicNorm_mul`,
  `Papers.arxiv_2110_03430.abs_integral_mul_le_anisotropicNorm_mul`:
  `l`-tuple anisotropic Hölder and integral pairing inequalities.
* `Papers.arxiv_2110_03430.eLpNorm_eLpNorm_le`,
  `Papers.arxiv_2110_03430.eLpNorm_eAnisotropicNorm_le`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_eLpNorm_le`,
  `Papers.arxiv_2110_03430.lpNorm_anisotropicNorm_le`,
  `Papers.arxiv_2110_03430.lpNorm_anisotropicNorm_le_of_maxExp_le`:
  generalized Minkowski / Benedek–Panzone permutation inequalities in `ℝ≥0∞` and `ℝ`.

## Source correspondence

Corresponds to Section 1 (`main.tex`, lines 166–231) and Remark D in
Section 4 (line 562).

## Formalization Notes

None in Section 1 (note the minor typographical `d` for `l` in `\overline{p} := \max_{k=1}^d p_k`
on line 217 of `arXiv:2110.03430v1`, where `X = \bigotimes_{k=1}^l X_k` has `l` factors).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology

namespace Papers.arxiv_2110_03430

open scoped Papers.arxiv_2110_03430

/-! ### 1. Tensor Factorization and Non-Commutativity Witnesses -/

section FactorizationAndNonCommutativity

/-- **Two-variable factorization formula** in `ℝ≥0∞`. -/
theorem eAnisotropicNorm_two_mul {X : Fin 2 → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedField 𝕜] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {g₀ : X 0 → 𝕜} {g₁ : X 1 → 𝕜}
    (hg₀ : AEStronglyMeasurable g₀ (μ 0)) (hg₁ : AEStronglyMeasurable g₁ (μ 1))
    (p : Fin 2 → ℝ≥0∞) :
    eAnisotropicNorm 2 (fun x ↦ g₀ (x 0) * g₁ (x 1)) p μ =
      eLpNorm g₀ (p 0) (μ 0) * eLpNorm g₁ (p 1) (μ 1) := by
  have hf : AEStronglyMeasurable (fun x : ∀ k, X k ↦ g₀ (x 0) * g₁ (x 1)) (Measure.pi μ) :=
    (hg₀.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval μ 0)).mul
      (hg₁.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval μ 1))
  rw [eAnisotropicNorm_two hf p]
  exact MeasureTheory.eMixedLpNorm_prod_mul hg₁ (p 0) (p 1)

/-- Real-valued two-variable factorization formula
`‖g₀(x₀) * g₁(x₁)‖_{p_0, p_1} = ‖g₀‖_{p_0} * ‖g₁‖_{p_1}`. -/
theorem anisotropicNorm_two_mul {X : Fin 2 → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedField 𝕜] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {g₀ : X 0 → 𝕜} {g₁ : X 1 → 𝕜}
    (hg₀ : AEStronglyMeasurable g₀ (μ 0)) (hg₁ : AEStronglyMeasurable g₁ (μ 1))
    (p : Fin 2 → ℝ≥0∞) :
    anisotropicNorm 2 (fun x ↦ g₀ (x 0) * g₁ (x 1)) p μ =
      lpNorm g₀ (p 0) (μ 0) * lpNorm g₁ (p 1) (μ 1) := by
  rw [anisotropicNorm_def, eAnisotropicNorm_two_mul hg₀ hg₁ p, ENNReal.toReal_mul, lpNorm, lpNorm]

private theorem eAnisotropicNorm_ennreal_mul_const_of_measurable (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {μ : ∀ k, Measure (X k)} [∀ k, SFinite (μ k)]
    {u : (∀ k, X k) → ℝ≥0∞} (hu : Measurable u) (c : ℝ≥0∞) (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l (fun x ↦ u x * c) p μ = c * eAnisotropicNorm l u p μ := by
  induction l with
  | zero => simp [mul_comm]
  | succ l ih =>
    simp only [eAnisotropicNorm_succ]
    have h_in : ∀ x_last, eAnisotropicNorm l
        (fun x_init ↦ u (Fin.snoc x_init x_last) * c) (Fin.init p) (Fin.init μ) =
        c * eAnisotropicNorm l (fun x_init ↦ u (Fin.snoc x_init x_last))
          (Fin.init p) (Fin.init μ) := fun x_last ↦
      ih (hu.comp ((measurableEquivSnoc X).measurable.comp
        (measurable_id.prodMk measurable_const))) (Fin.init p)
    simp_rw [h_in]
    exact eLpNorm_const_mul_ennreal
      (measurable_eAnisotropicNorm_prod_left l
        (hu.comp (measurableEquivSnoc X).measurable) (Fin.init p) (Fin.init μ)).aestronglyMeasurable

/-- **`l`-variable product factorization**: for `x ↦ ∏ k, g k (x k)`,
`eAnisotropicNorm l (fun x ↦ ∏ k, g k (x k)) p μ = ∏ k, eLpNorm (g k) (p k) (μ k)`. -/
theorem eAnisotropicNorm_prod (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedField 𝕜] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {g : ∀ k, X k → 𝕜} (hg : ∀ k, AEStronglyMeasurable (g k) (μ k)) (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l (fun x ↦ ∏ k, g k (x k)) p μ =
      ∏ k, eLpNorm (g k) (p k) (μ k) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [eAnisotropicNorm_succ, Fin.prod_univ_castSucc]
    let u₀ : (∀ k : Fin l, X k.castSucc) → 𝕜 := fun x_init ↦ ∏ k : Fin l, g k.castSucc (x_init k)
    have hu₀ : AEStronglyMeasurable u₀ (Measure.pi (Fin.init μ)) :=
      Finset.univ.aestronglyMeasurable_fun_prod fun k _ ↦
        (hg k.castSucc).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval (Fin.init μ) k)
    have h_sec : ∀ x_last : X (Fin.last l),
        eAnisotropicNorm l (fun x_init ↦ ∏ k : Fin (l + 1), g k (Fin.snoc x_init x_last k))
          (Fin.init p) (Fin.init μ) =
        ‖g (Fin.last l) x_last‖ₑ *
          ∏ k : Fin l, eLpNorm (g k.castSucc) (p k.castSucc) (μ k.castSucc) := by
      intro x_last
      set c : ℝ≥0∞ := ‖g (Fin.last l) x_last‖ₑ
      have h_rew : (fun x_init : ∀ k : Fin l, X k.castSucc ↦
          ‖∏ k : Fin (l + 1), g k (Fin.snoc x_init x_last k)‖ₑ) =
          fun x_init ↦ ‖u₀ x_init‖ₑ * c := by
        funext x_init
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, eNorm_mul]
        rfl
      have h_mk := hu₀.eNorm.ae_eq_mk
      have h_mk_mul : (fun x_init ↦ ‖u₀ x_init‖ₑ * c) =ᵐ[Measure.pi (Fin.init μ)]
          fun x_init ↦ hu₀.eNorm.mk _ x_init * c :=
        h_mk.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
      rw [← eAnisotropicNorm_enorm l _ (Fin.init p) (Fin.init μ), h_rew,
        eAnisotropicNorm_congr_ae l h_mk_mul,
        eAnisotropicNorm_ennreal_mul_const_of_measurable l hu₀.eNorm.measurable_mk c (Fin.init p),
        ← eAnisotropicNorm_congr_ae l h_mk, eAnisotropicNorm_enorm]
      have h_ih : eAnisotropicNorm l u₀ (Fin.init p) (Fin.init μ) =
          ∏ k : Fin l, eLpNorm (g k.castSucc) (p k.castSucc) (μ k.castSucc) :=
        ih (fun k ↦ hg k.castSucc) (Fin.init p)
      exact congrArg (c * ·) h_ih
    simp_rw [h_sec, mul_comm _ (∏ k : Fin l, eLpNorm (g k.castSucc) (p k.castSucc) (μ k.castSucc))]
    rw [eLpNorm_const_mul_ennreal (hg (Fin.last l)).eNorm.aestronglyMeasurable,
      eLpNorm_eNorm _ (hg (Fin.last l))]

/-- Real-valued `l`-variable product factorization. -/
theorem anisotropicNorm_prod (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedField 𝕜] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {g : ∀ k, X k → 𝕜} (hg : ∀ k, AEStronglyMeasurable (g k) (μ k)) (p : Fin l → ℝ≥0∞) :
    anisotropicNorm l (fun x ↦ ∏ k, g k (x k)) p μ =
      ∏ k, lpNorm (g k) (p k) (μ k) := by
  rw [anisotropicNorm_def, eAnisotropicNorm_prod l hg p, ENNReal.toReal_prod]
  rfl

/-- Coordinatewise `MemLp` factors multiply into `MemAnisotropicLp`. -/
theorem MemAnisotropicLp.prod (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedField 𝕜] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {g : ∀ k, X k → 𝕜} {p : Fin l → ℝ≥0∞} (hg : ∀ k, MemLp (g k) (p k) (μ k)) :
    MemAnisotropicLp l (fun x ↦ ∏ k, g k (x k)) p μ := by
  refine ⟨Finset.univ.aestronglyMeasurable_fun_prod fun k _ ↦
    (hg k).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval μ k), ?_⟩
  rw [eAnisotropicNorm_prod l (fun k ↦ (hg k).aestronglyMeasurable) p]
  exact ENNReal.prod_lt_top fun k _ ↦ (hg k).eLpNorm_lt_top

/-- **Non-commutativity with respect to exponent order (`l = 2`)** on `(0, 1)²` in `ℝ≥0∞`. -/
theorem exists_eAnisotropicNorm_two_ne_swap_exp {p₁ p₂ : ℝ≥0∞}
    (hp₁0 : p₁ ≠ 0) (hp₁top : p₁ ≠ ∞) (hp₂0 : p₂ ≠ 0) (hp₂top : p₂ ≠ ∞) (hne : p₁ ≠ p₂) :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    ∃ f : (Fin 2 → ℝ) → ℝ,
      MemAnisotropicLp 2 f ![p₁, p₂] (fun _ ↦ μ₀) ∧
      MemAnisotropicLp 2 f ![p₂, p₁] (fun _ ↦ μ₀) ∧
      eAnisotropicNorm 2 f ![p₁, p₂] (fun _ ↦ μ₀) ≠
        eAnisotropicNorm 2 f ![p₂, p₁] (fun _ ↦ μ₀) := by
  intro μ₀
  let g₀ : ℝ → ℝ := (Set.Ioo (0 : ℝ) (1 / 2)).indicator fun _ ↦ 1
  let g₁ : ℝ → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ g₀ (x 0) * g₁ (x 1)
  have hg₀_meas : Measurable g₀ := measurable_const.indicator measurableSet_Ioo
  have hg₁_meas : Measurable g₁ := measurable_const
  have hμ₀_half : μ₀ (Set.Ioo 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (by norm_num)), Real.volume_Ioo]
    norm_num
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    norm_num
  have hg₀_norm : ∀ q : ℝ≥0∞, q ≠ 0 → q ≠ ∞ →
      eLpNorm g₀ q μ₀ = ENNReal.ofReal (1 / 2) ^ (1 / q.toReal) := fun q hq0 hqtop ↦ by
    rw [eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet hq0 hqtop,
      eNorm_one, one_mul, hμ₀_half]
  have hg₁_norm : ∀ q : ℝ≥0∞, q ≠ 0 → q ≠ ∞ → eLpNorm g₁ q μ₀ = 1 := fun q hq0 hqtop ↦ by
    have h_ind : g₁ = Set.univ.indicator fun _ ↦ (1 : ℝ) := by ext; simp [g₁]
    rw [h_ind, eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet hq0 hqtop,
      eNorm_one, one_mul, hμ₀_univ, ENNReal.one_rpow]
  have hf_p12 : eAnisotropicNorm 2 f ![p₁, p₂] (fun _ ↦ μ₀) =
      ENNReal.ofReal (1 / 2) ^ (1 / p₁.toReal) := by
    rw [eAnisotropicNorm_two_mul hg₀_meas.aestronglyMeasurable hg₁_meas.aestronglyMeasurable,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      hg₀_norm p₁ hp₁0 hp₁top, hg₁_norm p₂ hp₂0 hp₂top, mul_one]
  have hf_p21 : eAnisotropicNorm 2 f ![p₂, p₁] (fun _ ↦ μ₀) =
      ENNReal.ofReal (1 / 2) ^ (1 / p₂.toReal) := by
    rw [eAnisotropicNorm_two_mul hg₀_meas.aestronglyMeasurable hg₁_meas.aestronglyMeasurable,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      hg₀_norm p₂ hp₂0 hp₂top, hg₁_norm p₁ hp₁0 hp₁top, mul_one]
  have hf_meas : AEStronglyMeasurable f (Measure.pi fun _ ↦ μ₀) :=
    ((hg₀_meas.comp (measurable_pi_apply 0)).mul
      (hg₁_meas.comp (measurable_pi_apply 1))).aestronglyMeasurable
  refine ⟨f, ⟨hf_meas, ?_⟩, ⟨hf_meas, ?_⟩, ?_⟩
  · rw [hf_p12]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
      ENNReal.ofReal_ne_top
  · rw [hf_p21]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
      ENNReal.ofReal_ne_top
  · rw [hf_p12, hf_p21]
    intro heq
    have h_half_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have h_real := congrArg ENNReal.toReal heq
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h_half_pos.le]
      at h_real
    have h_exp : 1 / p₁.toReal = 1 / p₂.toReal :=
      (Real.rpow_right_inj h_half_pos (by norm_num)).mp h_real
    have h_toReal : p₁.toReal = p₂.toReal := by simpa using congrArg Inv.inv h_exp
    exact hne ((ENNReal.toReal_eq_toReal_iff' hp₁top hp₂top).mp h_toReal)

/-- Real-valued non-commutativity with respect to exponent order (`l = 2`) on `(0, 1)²`. -/
theorem exists_anisotropicNorm_two_ne_swap_exp {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hne : p₁ ≠ p₂) :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    ∃ f : (Fin 2 → ℝ) → ℝ,
      MemAnisotropicLp 2 f (ofRealVec ![p₁, p₂]) (fun _ ↦ μ₀) ∧
      MemAnisotropicLp 2 f (ofRealVec ![p₂, p₁]) (fun _ ↦ μ₀) ∧
      anisotropicNorm 2 f (ofRealVec ![p₁, p₂]) (fun _ ↦ μ₀) ≠
        anisotropicNorm 2 f (ofRealVec ![p₂, p₁]) (fun _ ↦ μ₀) := by
  intro μ₀
  have hp₁0 : ENNReal.ofReal p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁).ne'
  have hp₂0 : ENNReal.ofReal p₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₂).ne'
  have hne' : ENNReal.ofReal p₁ ≠ ENNReal.ofReal p₂ := fun h ↦ by
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal hp₁.le, ENNReal.toReal_ofReal hp₂.le] at this
    exact hne this
  obtain ⟨f, hmem12, hmem21, hne_e⟩ := exists_eAnisotropicNorm_two_ne_swap_exp
    hp₁0 ENNReal.ofReal_ne_top hp₂0 ENNReal.ofReal_ne_top hne'
  have hvec12 : ofRealVec ![p₁, p₂] = ![ENNReal.ofReal p₁, ENNReal.ofReal p₂] := by
    ext k; fin_cases k <;> rfl
  have hvec21 : ofRealVec ![p₂, p₁] = ![ENNReal.ofReal p₂, ENNReal.ofReal p₁] := by
    ext k; fin_cases k <;> rfl
  refine ⟨f, hvec12 ▸ hmem12, hvec21 ▸ hmem21, ?_⟩
  rw [hvec12, hvec21, anisotropicNorm_def, anisotropicNorm_def]
  exact fun h_eq ↦ hne_e ((ENNReal.toReal_eq_toReal_iff'
    hmem12.eAnisotropicNorm_ne_top hmem21.eAnisotropicNorm_ne_top).mp h_eq)

/-- **Non-commutativity of integration order (`l = 2`)**: on `Bool × Bool` with counting measure,
there exists `f` such that `‖f‖_{1, X_1; 2, X_2} < ‖f‖_{2, X_2; 1, X_1}`. -/
theorem exists_anisotropicNorm_two_ne_swap_vars :
    ∃ f : (Fin 2 → Bool) → ℝ,
      anisotropicNorm 2 f ![1, 2] (fun _ ↦ Measure.count) <
        anisotropicNorm 2 (fun x : Fin 2 → Bool ↦ f ![x 1, x 0]) ![2, 1]
          (fun _ ↦ Measure.count) := by
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 && x 1 then 0 else 1
  refine ⟨f, ?_⟩
  have hf_meas : AEStronglyMeasurable f (Measure.pi fun _ : Fin 2 ↦ Measure.count) :=
    (measurable_of_finite f).aestronglyMeasurable
  have hf_swap_meas : AEStronglyMeasurable (fun x : Fin 2 → Bool ↦ f ![x 1, x 0])
      (Measure.pi fun _ : Fin 2 ↦ Measure.count) :=
    (measurable_of_finite _).aestronglyMeasurable
  have h_count_pair : ∀ u : Bool → ℝ≥0∞, ∫⁻ b : Bool, u b ∂Measure.count = u false + u true := by
    intro u; rw [lintegral_fintype]; simp [add_comm]
  have h_init12 : Fin.init ![1, 2] (Fin.last 0) = (1 : ℝ≥0∞) := rfl
  have h_last12 : (![1, 2] : Fin 2 → ℝ≥0∞) (Fin.last 1) = (2 : ℝ≥0∞) := rfl
  have h_init21 : Fin.init ![2, 1] (Fin.last 0) = (2 : ℝ≥0∞) := rfl
  have h_last21 : (![2, 1] : Fin 2 → ℝ≥0∞) (Fin.last 1) = (1 : ℝ≥0∞) := rfl
  have hL : eAnisotropicNorm 2 f ![1, 2] (fun _ ↦ Measure.count) =
      ENNReal.ofReal (Real.sqrt 5) := by
    rw [eAnisotropicNorm_succ_eq_lintegral_rpow 1 hf_meas (by rw [h_last12]; simp)
      (by rw [h_last12]; simp), h_last12, ENNReal.toReal_ofNat, h_count_pair]
    have h_eval : ∀ b₁ : Bool,
        eAnisotropicNorm 1 (fun x_init ↦ f (Fin.snoc x_init b₁))
          (Fin.init ![1, 2]) (Fin.init fun _ ↦ Measure.count) =
          ‖f ![false, b₁]‖ₑ + ‖f ![true, b₁]‖ₑ := fun b₁ ↦ by
      rw [eAnisotropicNorm_succ_eq_lintegral_rpow 0
        (measurable_of_finite _).aestronglyMeasurable (by rw [h_init12]; simp)
        (by rw [h_init12]; simp), h_init12, ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]
      have h_integrand :
          (fun x_last : Bool ↦
            eAnisotropicNorm 0 (fun x_init ↦ f (Fin.snoc (Fin.snoc x_init x_last) b₁))
              (Fin.init (Fin.init ![1, 2])) (Fin.init (Fin.init fun _ ↦ Measure.count)) ^
              (1 : ℝ)) = fun x_last : Bool ↦ ‖f ![x_last, b₁]‖ₑ := by
        funext x_last
        simp only [eAnisotropicNorm_zero, ENNReal.rpow_one]
        congr 2; ext k; fin_cases k <;> rfl
      rw [h_integrand]
      exact h_count_pair (fun x_last ↦ ‖f ![x_last, b₁]‖ₑ)
    rw [h_eval false, h_eval true]
    have hf00 : ‖f ![false, false]‖ₑ = 1 := by simp [f]
    have hf10 : ‖f ![true, false]‖ₑ = 1 := by simp [f]
    have hf01 : ‖f ![false, true]‖ₑ = 1 := by simp [f]
    have hf11 : ‖f ![true, true]‖ₑ = 0 := by simp [f]
    rw [hf00, hf10, hf01, hf11, add_zero, one_add_one_eq_two]
    have h5 : (2 : ℝ≥0∞) ^ (2 : ℝ) + (1 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 5 := by norm_num
    rw [h5, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  have hR : eAnisotropicNorm 2 (fun x : Fin 2 → Bool ↦ f ![x 1, x 0]) ![2, 1]
      (fun _ ↦ Measure.count) = ENNReal.ofReal (Real.sqrt 2 + 1) := by
    rw [eAnisotropicNorm_succ_eq_lintegral_rpow 1 hf_swap_meas (by rw [h_last21]; simp)
      (by rw [h_last21]; simp), h_last21, ENNReal.toReal_one, one_div_one, ENNReal.rpow_one,
      h_count_pair]
    have h_eval : ∀ b₁ : Bool,
        eAnisotropicNorm 1 (fun x_init : Fin 1 → Bool ↦
          f ![(Fin.snoc x_init b₁ : Fin 2 → Bool) 1, (Fin.snoc x_init b₁ : Fin 2 → Bool) 0])
          (Fin.init ![2, 1]) (Fin.init fun _ ↦ Measure.count) =
          (‖f ![b₁, false]‖ₑ ^ (2 : ℝ) + ‖f ![b₁, true]‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun b₁ ↦ by
      rw [eAnisotropicNorm_succ_eq_lintegral_rpow 0
        (measurable_of_finite _).aestronglyMeasurable (by rw [h_init21]; simp)
        (by rw [h_init21]; simp), h_init21, ENNReal.toReal_ofNat]
      have h_integrand :
          (fun x_last : Bool ↦
            eAnisotropicNorm 0
              (fun x_init ↦
                f ![(Fin.snoc (Fin.snoc x_init x_last) b₁ : Fin 2 → Bool) 1,
                  (Fin.snoc (Fin.snoc x_init x_last) b₁ : Fin 2 → Bool) 0])
              (Fin.init (Fin.init ![2, 1])) (Fin.init (Fin.init fun _ ↦ Measure.count)) ^
              (2 : ℝ)) = fun x_last : Bool ↦ ‖f ![b₁, x_last]‖ₑ ^ (2 : ℝ) := by
        funext x_last
        simp only [eAnisotropicNorm_zero]
        have h_vec : ![(Fin.snoc (Fin.snoc (isEmptyElim : Fin 0 → Bool) x_last) b₁ :
            Fin 2 → Bool) 1,
            (Fin.snoc (Fin.snoc (isEmptyElim : Fin 0 → Bool) x_last) b₁ : Fin 2 → Bool) 0] =
            ![b₁, x_last] := by
          ext k; fin_cases k <;> rfl
        rw [h_vec]
      rw [h_integrand]
      exact congrArg (· ^ (1 / (2 : ℝ))) (h_count_pair (fun x_last ↦ ‖f ![b₁, x_last]‖ₑ ^ (2 : ℝ)))
    rw [h_eval false, h_eval true]
    have hf00 : ‖f ![false, false]‖ₑ = 1 := by simp [f]
    have hf01 : ‖f ![false, true]‖ₑ = 1 := by simp [f]
    have hf10 : ‖f ![true, false]‖ₑ = 1 := by simp [f]
    have hf11 : ‖f ![true, true]‖ₑ = 0 := by simp [f]
    rw [hf00, hf01, hf10, hf11, ENNReal.one_rpow, ENNReal.zero_rpow_of_pos (by norm_num),
      add_zero, ENNReal.one_rpow, one_add_one_eq_two, ENNReal.rpow_one, ENNReal.rpow_one]
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_add (Real.rpow_nonneg (by norm_num) _) zero_le_one,
      ← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  rw [anisotropicNorm_def, anisotropicNorm_def, hL, hR,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg 5), ENNReal.toReal_ofReal (by positivity)]
  have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : (Real.sqrt 5) ^ 2 < (Real.sqrt 2 + 1) ^ 2 := by
    have h_lt : (5 : ℝ) < 3 + 2 * Real.sqrt 2 := by linarith
    have h_sq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h_sq2 : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by
      calc (Real.sqrt 2 + 1) ^ 2
          = (Real.sqrt 2) ^ 2 + 2 * Real.sqrt 2 + 1 := by ring
        _ = 2 + 2 * Real.sqrt 2 + 1 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 3 + 2 * Real.sqrt 2 := by ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

end FactorizationAndNonCommutativity

/-! ### 2. Algebraic Closure, Monotonicity, and Anisotropic Hölder Inequalities -/

section AlgebraAndHolder

@[simp]
theorem eAnisotropicNorm_zero_fun (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eAnisotropicNorm l (0 : (∀ k, X k) → ε) p μ = 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [eAnisotropicNorm_succ]
    have h0 : (fun x_last ↦ eAnisotropicNorm l
        (fun x_init ↦ (0 : (∀ k, X k) → ε) (Fin.snoc x_init x_last))
        (Fin.init p) (Fin.init μ)) = 0 :=
      funext fun _ ↦ ih (Fin.init p) (Fin.init μ)
    rw [h0, eLpNorm_zero]

@[simp]
theorem anisotropicNorm_zero_fun (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    anisotropicNorm l (0 : (∀ k, X k) → ε) p μ = 0 := by
  simp [anisotropicNorm_def]

@[simp]
theorem eAnisotropicNorm_neg (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E : Type*} [NormedAddCommGroup E]
    (f : (∀ k, X k) → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eAnisotropicNorm l (-f) p μ = eAnisotropicNorm l f p μ := by
  rw [← eAnisotropicNorm_enorm l (-f), ← eAnisotropicNorm_enorm l f]
  simp

@[simp]
theorem anisotropicNorm_neg (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E : Type*} [NormedAddCommGroup E]
    (f : (∀ k, X k) → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    anisotropicNorm l (-f) p μ = anisotropicNorm l f p μ := by
  simp [anisotropicNorm_def]

@[simp]
theorem eAnisotropicNorm_norm (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E : Type*} [NormedAddCommGroup E]
    (f : (∀ k, X k) → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eAnisotropicNorm l (fun x ↦ ‖f x‖) p μ = eAnisotropicNorm l f p μ := by
  rw [← eAnisotropicNorm_enorm l (fun x ↦ ‖f x‖), ← eAnisotropicNorm_enorm l f]
  simp

@[simp]
theorem anisotropicNorm_norm (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E : Type*} [NormedAddCommGroup E]
    (f : (∀ k, X k) → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    anisotropicNorm l (fun x ↦ ‖f x‖) p μ = anisotropicNorm l f p μ := by
  simp [anisotropicNorm_def]

@[simp]
theorem eAnisotropicNorm_abs (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    (f : (∀ k, X k) → ℝ) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eAnisotropicNorm l (fun x ↦ |f x|) p μ = eAnisotropicNorm l f p μ := by
  simpa [Real.norm_eq_abs] using eAnisotropicNorm_norm l f p μ

@[simp]
theorem anisotropicNorm_abs (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    (f : (∀ k, X k) → ℝ) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    anisotropicNorm l (fun x ↦ |f x|) p μ = anisotropicNorm l f p μ := by
  simp [anisotropicNorm_def]

/-- Monotonicity of `eAnisotropicNorm` under almost-everywhere extended-norm domination. -/
theorem eAnisotropicNorm_mono_enorm_ae (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε ε' : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace ε'] [ENorm ε']
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → ε} {g : (∀ k, X k) → ε'}
    (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hfg : ∀ᵐ x ∂Measure.pi μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l f p μ ≤ eAnisotropicNorm l g p μ := by
  induction l with
  | zero =>
    rw [Measure.pi_of_empty μ isEmptyElim] at hfg
    exact ae_dirac_pi_zero_iff.mp hfg
  | succ l ih =>
    rw [eAnisotropicNorm_succ, eAnisotropicNorm_succ]
    have hf_prod := hf.comp_measurePreserving (measurePreserving_snoc μ)
    have h_le_prod : ∀ᵐ w ∂(Measure.pi (Fin.init μ)).prod (μ (Fin.last l)),
        ‖f (measurableEquivSnoc X w)‖ₑ ≤ ‖g (measurableEquivSnoc X w)‖ₑ :=
      (measurePreserving_snoc μ).quasiMeasurePreserving.ae hfg
    have h_swap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_le_prod
    refine eLpNorm_mono_eNorm_ae (aestronglyMeasurable_eAnisotropicNorm_snoc hf (Fin.init p)) ?_
    filter_upwards [hf_prod.prodMk_right, Measure.ae_ae_of_ae_prod h_swap] with x_last hx_meas hx_le
    simp only [eNorm_eq_self]
    exact ih hx_meas hx_le (Fin.init p)

/-- Monotonicity of `eAnisotropicNorm` under almost-everywhere norm domination. -/
theorem eAnisotropicNorm_mono_ae (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → E} {g : (∀ k, X k) → F}
    (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hfg : ∀ᵐ x ∂Measure.pi μ, ‖f x‖ ≤ ‖g x‖) (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l f p μ ≤ eAnisotropicNorm l g p μ :=
  eAnisotropicNorm_mono_enorm_ae l hf (by simpa only [eNorm_le_iff_norm_le] using hfg) p

theorem MemAnisotropicLp.of_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → E} {g : (∀ k, X k) → F} {p : Fin l → ℝ≥0∞}
    (hg : MemAnisotropicLp l g p μ) (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hfg : ∀ᵐ x ∂Measure.pi μ, ‖f x‖ ≤ ‖g x‖) :
    MemAnisotropicLp l f p μ :=
  ⟨hf, (eAnisotropicNorm_mono_ae l hf hfg p).trans_lt hg.2⟩

theorem anisotropicNorm_mono_ae (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → E} {g : (∀ k, X k) → F} {p : Fin l → ℝ≥0∞}
    (hg : MemAnisotropicLp l g p μ) (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hfg : ∀ᵐ x ∂Measure.pi μ, ‖f x‖ ≤ ‖g x‖) :
    anisotropicNorm l f p μ ≤ anisotropicNorm l g p μ :=
  ENNReal.toReal_mono hg.eAnisotropicNorm_ne_top (eAnisotropicNorm_mono_ae l hf hfg p)

/-- Scalar homogeneity `eAnisotropicNorm l (c • f) p μ = ‖c‖ₑ * eAnisotropicNorm l f p μ`. -/
theorem eAnisotropicNorm_const_smul (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    (c : 𝕜) {f : (∀ k, X k) → E} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l (c • f) p μ = ‖c‖ₑ * eAnisotropicNorm l f p μ := by
  induction l with
  | zero => simp [eNorm_smul]
  | succ l ih =>
    rw [eAnisotropicNorm_succ, eAnisotropicNorm_succ]
    have hf_prod := hf.comp_measurePreserving (measurePreserving_snoc μ)
    have h_sec : (fun x_last ↦ eAnisotropicNorm l
        (fun x_init ↦ (c • f) (Fin.snoc x_init x_last)) (Fin.init p) (Fin.init μ))
        =ᵐ[μ (Fin.last l)]
        fun x_last ↦ ‖c‖ₑ * eAnisotropicNorm l
          (fun x_init ↦ f (Fin.snoc x_init x_last)) (Fin.init p) (Fin.init μ) := by
      filter_upwards [hf_prod.prodMk_right] with x_last hx
      exact ih hx (Fin.init p)
    rw [eLpNorm_congr_ae h_sec,
      eLpNorm_const_mul_ennreal (aestronglyMeasurable_eAnisotropicNorm_snoc hf (Fin.init p))]

/-- Real-valued scalar homogeneity `anisotropicNorm l (c • f) p μ = ‖c‖ * anisotropicNorm l f p μ`.
-/
theorem anisotropicNorm_const_smul (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    (c : 𝕜) {f : (∀ k, X k) → E} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (p : Fin l → ℝ≥0∞) :
    anisotropicNorm l (c • f) p μ = ‖c‖ * anisotropicNorm l f p μ := by
  simp only [anisotropicNorm_def, eAnisotropicNorm_const_smul l c hf p,
    ENNReal.toReal_mul, toReal_eNorm]

/-- Scalar multiplication bound for `eAnisotropicNorm` over a `NormedRing`. -/
theorem eAnisotropicNorm_const_smul_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    (c : 𝕜) {f : (∀ k, X k) → E} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l (c • f) p μ ≤ ‖c‖ₑ * eAnisotropicNorm l f p μ := by
  induction l with
  | zero => simp [eNorm_smul_le]
  | succ l ih =>
    rw [eAnisotropicNorm_succ, eAnisotropicNorm_succ]
    have hf_prod := hf.comp_measurePreserving (measurePreserving_snoc μ)
    refine (eLpNorm_mono_eNorm_ae
      (aestronglyMeasurable_eAnisotropicNorm_snoc (hf.const_smul c) (Fin.init p)) ?_).trans
      (eLpNorm_const_mul_ennreal (aestronglyMeasurable_eAnisotropicNorm_snoc hf (Fin.init p))).le
    filter_upwards [hf_prod.prodMk_right] with x_last hx
    simp only [eNorm_eq_self]
    exact ih hx (Fin.init p)

/-- Constant-multiple extraction for `ℝ≥0∞`-valued functions under `eAnisotropicNorm`. -/
theorem eAnisotropicNorm_ennreal_const_mul (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    (c : ℝ≥0∞) {f : (∀ k, X k) → ℝ≥0∞} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (p : Fin l → ℝ≥0∞) :
    eAnisotropicNorm l (fun x ↦ c * f x) p μ = c * eAnisotropicNorm l f p μ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [eAnisotropicNorm_succ, eAnisotropicNorm_succ]
    have hf_prod := hf.comp_measurePreserving (measurePreserving_snoc μ)
    have h_sec : (fun x_last ↦ eAnisotropicNorm l
        (fun x_init ↦ c * f (Fin.snoc x_init x_last)) (Fin.init p) (Fin.init μ)) =ᵐ[μ (Fin.last l)]
        fun x_last ↦ c * eAnisotropicNorm l
          (fun x_init ↦ f (Fin.snoc x_init x_last)) (Fin.init p) (Fin.init μ) := by
      filter_upwards [hf_prod.prodMk_right] with x_last hx
      exact ih hx (Fin.init p)
    rw [eLpNorm_congr_ae h_sec,
      eLpNorm_const_mul_ennreal (aestronglyMeasurable_eAnisotropicNorm_snoc hf (Fin.init p))]

/-- Minkowski triangle inequality for `eAnisotropicNorm` when `∀ k, 1 ≤ p k`. -/
theorem eAnisotropicNorm_add_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f g : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞} (hp : ∀ k, 1 ≤ p k)
    (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hg : AEStronglyMeasurable g (Measure.pi μ)) :
    eAnisotropicNorm l (f + g) p μ ≤
      eAnisotropicNorm l f p μ + eAnisotropicNorm l g p μ := by
  induction l with
  | zero => simp [eNorm_add_le]
  | succ l ih =>
    rw [eAnisotropicNorm_succ, eAnisotropicNorm_succ, eAnisotropicNorm_succ]
    have hf_prod := hf.comp_measurePreserving (measurePreserving_snoc μ)
    have hg_prod := hg.comp_measurePreserving (measurePreserving_snoc μ)
    refine (eLpNorm_mono_eNorm_ae
      (aestronglyMeasurable_eAnisotropicNorm_snoc (hf.add hg) (Fin.init p)) ?_).trans
      (eLpNorm_add_le (hp (Fin.last l)))
    filter_upwards [hf_prod.prodMk_right, hg_prod.prodMk_right] with x_last hfx hgx
    simp only [eNorm_eq_self]
    exact ih (p := Fin.init p) (fun k ↦ hp k.castSucc) hfx hgx

theorem MemAnisotropicLp.zero (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {p : Fin l → ℝ≥0∞} {μ : ∀ k, Measure (X k)} :
    MemAnisotropicLp l (0 : (∀ k, X k) → ε) p μ :=
  ⟨aestronglyMeasurable_zero, by simp⟩

theorem MemAnisotropicLp.neg {l : ℕ} {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E : Type*} [NormedAddCommGroup E] {f : (∀ k, X k) → E}
    {p : Fin l → ℝ≥0∞} {μ : ∀ k, Measure (X k)} (hf : MemAnisotropicLp l f p μ) :
    MemAnisotropicLp l (-f) p μ :=
  ⟨hf.1.neg, by simpa using hf.2⟩

theorem MemAnisotropicLp.const_smul {l : ℕ} {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f : (∀ k, X k) → E} {p : Fin l → ℝ≥0∞} (hf : MemAnisotropicLp l f p μ) (c : 𝕜) :
    MemAnisotropicLp l (c • f) p μ :=
  ⟨hf.1.const_smul c, (eAnisotropicNorm_const_smul_le l c hf.1 p).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩

theorem MemAnisotropicLp.add {l : ℕ} {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f g : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞} (hp : ∀ k, 1 ≤ p k)
    (hf : MemAnisotropicLp l f p μ) (hg : MemAnisotropicLp l g p μ) :
    MemAnisotropicLp l (f + g) p μ :=
  ⟨hf.1.add hg.1,
    (eAnisotropicNorm_add_le l hp hf.1 hg.1).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

theorem MemAnisotropicLp.sub {l : ℕ} {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {E : Type*} [NormedAddCommGroup E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f g : (∀ k, X k) → E} {p : Fin l → ℝ≥0∞} (hp : ∀ k, 1 ≤ p k)
    (hf : MemAnisotropicLp l f p μ) (hg : MemAnisotropicLp l g p μ) :
    MemAnisotropicLp l (f - g) p μ := by
  rw [sub_eq_add_neg]
  exact hf.add hp hg.neg

/-- Real-valued Minkowski triangle inequality for `anisotropicNorm` when `∀ k, 1 ≤ p k`. -/
theorem anisotropicNorm_add_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f g : (∀ k, X k) → ε} {p : Fin l → ℝ≥0∞} (hp : ∀ k, 1 ≤ p k)
    (hf : MemAnisotropicLp l f p μ) (hg : MemAnisotropicLp l g p μ) :
    anisotropicNorm l (f + g) p μ ≤
      anisotropicNorm l f p μ + anisotropicNorm l g p μ := by
  rw [anisotropicNorm_def, anisotropicNorm_def, anisotropicNorm_def,
    ← ENNReal.toReal_add hf.eAnisotropicNorm_ne_top hg.eAnisotropicNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hf.eAnisotropicNorm_ne_top, hg.eAnisotropicNorm_ne_top⟩)
    (eAnisotropicNorm_add_le l hp hf.1 hg.1)

/-- For `∀ k, 1 ≤ p k`, functions satisfying `MemAnisotropicLp l · p μ` form a `𝕜`-submodule. -/
def anisotropicLpSubmodule (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] (p : Fin l → ℝ≥0∞) (hp : ∀ k, 1 ≤ p k)
    (μ : ∀ k, Measure (X k)) [∀ k, SigmaFinite (μ k)] :
    Submodule 𝕜 ((∀ k, X k) → E) where
  carrier := {f | MemAnisotropicLp l f p μ}
  zero_mem' := MemAnisotropicLp.zero l
  add_mem' hf hg := hf.add hp hg
  smul_mem' c _ hf := hf.const_smul c

/-- Lifting `Real.HolderConjugate p q` to `ENNReal.HolderConjugate`. -/
theorem holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

/-- `ℝ≥0∞`-valued anisotropic Hölder inequality under coordinatewise `ENNReal.HolderTriple`. -/
theorem eAnisotropicNorm_ennreal_mul_le (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {p₁ p₂ p : Fin l → ℝ≥0∞}
    [hp : ∀ k, ENNReal.HolderTriple (p₁ k) (p₂ k) (p k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {u v : (∀ k, X k) → ℝ≥0∞} (hu : AEStronglyMeasurable u (Measure.pi μ))
    (hv : AEStronglyMeasurable v (Measure.pi μ)) :
    eAnisotropicNorm l (fun x ↦ u x * v x) p μ ≤
      eAnisotropicNorm l u p₁ μ * eAnisotropicNorm l v p₂ μ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [eAnisotropicNorm_succ, eAnisotropicNorm_succ, eAnisotropicNorm_succ]
    let _ : ∀ k : Fin l, ENNReal.HolderTriple (Fin.init p₁ k) (Fin.init p₂ k) (Fin.init p k) :=
      fun k ↦ hp k.castSucc
    have _ : ENNReal.HolderTriple (p₁ (Fin.last l)) (p₂ (Fin.last l)) (p (Fin.last l)) :=
      hp (Fin.last l)
    have hu_prod := hu.comp_measurePreserving (measurePreserving_snoc μ)
    have hv_prod := hv.comp_measurePreserving (measurePreserving_snoc μ)
    have huv : AEStronglyMeasurable (fun x ↦ u x * v x) (Measure.pi μ) :=
      (hu.aemeasurable.mul hv.aemeasurable).aestronglyMeasurable
    refine (eLpNorm_mono_eNorm_ae
      (aestronglyMeasurable_eAnisotropicNorm_snoc huv (Fin.init p)) ?_).trans
      (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
        (aestronglyMeasurable_eAnisotropicNorm_snoc hu (Fin.init p₁))
        (aestronglyMeasurable_eAnisotropicNorm_snoc hv (Fin.init p₂)))
    filter_upwards [hu_prod.prodMk_right, hv_prod.prodMk_right] with x_last hux hvx
    simp only [eNorm_eq_self, Pi.mul_apply]
    exact ih (p₁ := Fin.init p₁) (p₂ := Fin.init p₂) (p := Fin.init p) hux hvx

/-- **Anisotropic `l`-tuple Hölder inequality** for `eAnisotropicNorm` under coordinatewise
`ENNReal.HolderTriple` (including `∞`). -/
theorem eAnisotropicNorm_mul_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedRing 𝕜] {p₁ p₂ p : Fin l → ℝ≥0∞}
    [∀ k, ENNReal.HolderTriple (p₁ k) (p₂ k) (p k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f g : (∀ k, X k) → 𝕜} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hg : AEStronglyMeasurable g (Measure.pi μ)) :
    eAnisotropicNorm l (fun x ↦ f x * g x) p μ ≤
      eAnisotropicNorm l f p₁ μ * eAnisotropicNorm l g p₂ μ := by
  calc eAnisotropicNorm l (fun x ↦ f x * g x) p μ
      ≤ eAnisotropicNorm l (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) p μ := by
        refine eAnisotropicNorm_mono_enorm_ae l (hf.mul hg)
          (Eventually.of_forall fun x ↦ ?_) p
        simp only [eNorm_eq_self, eNorm_eq_nnNorm, ← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.mpr (nnNorm_mul_le (f x) (g x))
    _ ≤ eAnisotropicNorm l (fun x ↦ ‖f x‖ₑ) p₁ μ * eAnisotropicNorm l (fun x ↦ ‖g x‖ₑ) p₂ μ :=
        eAnisotropicNorm_ennreal_mul_le l
          hf.eNorm.aestronglyMeasurable hg.eNorm.aestronglyMeasurable
    _ = eAnisotropicNorm l f p₁ μ * eAnisotropicNorm l g p₂ μ := by
        rw [eAnisotropicNorm_enorm, eAnisotropicNorm_enorm]

theorem MemAnisotropicLp.mul {l : ℕ} {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedRing 𝕜] {p₁ p₂ p : Fin l → ℝ≥0∞}
    [∀ k, ENNReal.HolderTriple (p₁ k) (p₂ k) (p k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f g : (∀ k, X k) → 𝕜} (hf : MemAnisotropicLp l f p₁ μ) (hg : MemAnisotropicLp l g p₂ μ) :
    MemAnisotropicLp l (fun x ↦ f x * g x) p μ :=
  ⟨hf.1.mul hg.1, (eAnisotropicNorm_mul_le l hf.1 hg.1).trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩

/-- Real-valued anisotropic `l`-tuple Hölder inequality for `anisotropicNorm`. -/
theorem anisotropicNorm_mul_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {𝕜 : Type*} [NormedRing 𝕜] {p₁ p₂ p : Fin l → ℝ≥0∞}
    [∀ k, ENNReal.HolderTriple (p₁ k) (p₂ k) (p k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {f g : (∀ k, X k) → 𝕜} (hf : MemAnisotropicLp l f p₁ μ) (hg : MemAnisotropicLp l g p₂ μ) :
    anisotropicNorm l (fun x ↦ f x * g x) p μ ≤
      anisotropicNorm l f p₁ μ * anisotropicNorm l g p₂ μ := by
  rw [anisotropicNorm_def, anisotropicNorm_def, anisotropicNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eAnisotropicNorm_ne_top hg.eAnisotropicNorm_ne_top)
    (eAnisotropicNorm_mul_le l hf.1 hg.1)

/-- **`ℝ≥0∞` anisotropic Hölder pairing inequality** on `Measure.pi ν` under coordinatewise
conjugate exponents `[∀ j, ENNReal.HolderConjugate (p j) (q j)]`, with zero finiteness hypotheses.
-/
theorem lintegral_mul_le_eAnisotropicNorm_mul (d : ℕ) {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] {ε₁ ε₂ : Type*}
    [TopologicalSpace ε₁] [ContinuousENorm ε₁] [TopologicalSpace ε₂] [ContinuousENorm ε₂]
    {p q : Fin d → ℝ≥0∞} [hpq : ∀ j, ENNReal.HolderConjugate (p j) (q j)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {F : (∀ j, Y j) → ε₁} {g : (∀ j, Y j) → ε₂}
    (hF : AEStronglyMeasurable F (Measure.pi ν))
    (hg : AEStronglyMeasurable g (Measure.pi ν)) :
    ∫⁻ y, ‖F y‖ₑ * ‖g y‖ₑ ∂Measure.pi ν ≤
      eAnisotropicNorm d F q ν * eAnisotropicNorm d g p ν := by
  let _ : ∀ j : Fin d, ENNReal.HolderTriple (q j) (p j) 1 := fun j ↦ (hpq j).symm
  have h_meas : AEStronglyMeasurable (fun y ↦ ‖F y‖ₑ * ‖g y‖ₑ) (Measure.pi ν) :=
    (hF.eNorm.mul hg.eNorm).aestronglyMeasurable
  calc ∫⁻ y, ‖F y‖ₑ * ‖g y‖ₑ ∂Measure.pi ν
      = eLpNorm (fun y ↦ ‖F y‖ₑ * ‖g y‖ₑ) 1 (Measure.pi ν) := by
        simpa only [eNorm_eq_self] using (eLpNorm_one_eq_lintegral_eNorm h_meas).symm
    _ = eAnisotropicNorm d (fun y ↦ ‖F y‖ₑ * ‖g y‖ₑ) (fun _ ↦ 1) ν :=
        (eAnisotropicNorm_const_eq_eLpNorm_pi d h_meas one_ne_zero).symm
    _ ≤ eAnisotropicNorm d (fun y ↦ ‖F y‖ₑ) q ν * eAnisotropicNorm d (fun y ↦ ‖g y‖ₑ) p ν :=
        eAnisotropicNorm_ennreal_mul_le d
          hF.eNorm.aestronglyMeasurable hg.eNorm.aestronglyMeasurable
    _ = eAnisotropicNorm d F q ν * eAnisotropicNorm d g p ν := by
        rw [eAnisotropicNorm_enorm, eAnisotropicNorm_enorm]

/-- Real-exponent specialization of `lintegral_mul_le_eAnisotropicNorm_mul`. -/
theorem lintegral_mul_le_eAnisotropicNorm_mul_ofReal (d : ℕ) {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] {ε₁ ε₂ : Type*}
    [TopologicalSpace ε₁] [ContinuousENorm ε₁] [TopologicalSpace ε₂] [ContinuousENorm ε₂]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {F : (∀ j, Y j) → ε₁} {g : (∀ j, Y j) → ε₂}
    (hF : AEStronglyMeasurable F (Measure.pi ν))
    (hg : AEStronglyMeasurable g (Measure.pi ν)) :
    ∫⁻ y, ‖F y‖ₑ * ‖g y‖ₑ ∂Measure.pi ν ≤
      eAnisotropicNorm d F (ofRealVec q) ν * eAnisotropicNorm d g (ofRealVec p) ν := by
  let _ : ∀ j : Fin d, ENNReal.HolderConjugate (ofRealVec p j) (ofRealVec q j) :=
    fun j ↦ holderConjugate_ofReal (hpq j)
  exact lintegral_mul_le_eAnisotropicNorm_mul d hF hg

/-- For conjugate exponent vectors `(p, q)`, `F * g` is Bochner integrable on `Measure.pi ν`. -/
theorem MemAnisotropicLp.integrable_mul {d : ℕ} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] {𝕜 : Type*} [NormedRing 𝕜]
    {p q : Fin d → ℝ≥0∞} [hpq : ∀ j, ENNReal.HolderConjugate (p j) (q j)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {F g : (∀ j, Y j) → 𝕜} (hF : MemAnisotropicLp d F q ν) (hg : MemAnisotropicLp d g p ν) :
    Integrable (fun y ↦ F y * g y) (Measure.pi ν) := by
  let _ : ∀ j : Fin d, ENNReal.HolderTriple (q j) (p j) 1 := fun j ↦ (hpq j).symm
  have hmem : MemAnisotropicLp d (fun y ↦ F y * g y) (fun _ ↦ 1) ν := hF.mul hg
  rw [← memLp_one_iff_integrable, memLp_iff,
    ← eAnisotropicNorm_const_eq_eLpNorm_pi d hmem.1 one_ne_zero]
  exact hmem.2

/-- **Anisotropic Hölder pairing inequality** for `∫ y, |F y * g y| ∂Measure.pi ν`. -/
theorem integral_abs_mul_le_anisotropicNorm_mul (d : ℕ) {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] {p q : Fin d → ℝ≥0∞}
    [hpq : ∀ j, ENNReal.HolderConjugate (p j) (q j)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {F g : (∀ j, Y j) → ℝ} (hF : MemAnisotropicLp d F q ν) (hg : MemAnisotropicLp d g p ν) :
    ∫ y, |F y * g y| ∂Measure.pi ν ≤
      anisotropicNorm d F q ν * anisotropicNorm d g p ν := by
  let _ : ∀ j : Fin d, ENNReal.HolderTriple (q j) (p j) 1 := fun j ↦ (hpq j).symm
  have hprod : AEStronglyMeasurable (fun y ↦ F y * g y) (Measure.pi ν) := hF.1.mul hg.1
  calc ∫ y, |F y * g y| ∂Measure.pi ν
      = lpNorm (fun y ↦ F y * g y) 1 (Measure.pi ν) := by
        simpa only [Real.norm_eq_abs] using (lpNorm_one_eq_integral_norm hprod).symm
    _ = (eLpNorm (fun y ↦ F y * g y) 1 (Measure.pi ν)).toReal := rfl
    _ = anisotropicNorm d (fun y ↦ F y * g y) (fun _ ↦ 1) ν := by
        rw [anisotropicNorm_def, eAnisotropicNorm_const_eq_eLpNorm_pi d hprod one_ne_zero]
    _ ≤ anisotropicNorm d F q ν * anisotropicNorm d g p ν :=
        anisotropicNorm_mul_le d hF hg

/-- **Anisotropic Hölder pairing inequality** for `|∫ y, F y * g y ∂Measure.pi ν|`. -/
theorem abs_integral_mul_le_anisotropicNorm_mul (d : ℕ) {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] {p q : Fin d → ℝ≥0∞}
    [∀ j, ENNReal.HolderConjugate (p j) (q j)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {F g : (∀ j, Y j) → ℝ} (hF : MemAnisotropicLp d F q ν) (hg : MemAnisotropicLp d g p ν) :
    |∫ y, F y * g y ∂Measure.pi ν| ≤
      anisotropicNorm d F q ν * anisotropicNorm d g p ν :=
  abs_integral_le_integral_abs.trans (integral_abs_mul_le_anisotropicNorm_mul d hF hg)

/-- Real-exponent specialization of `abs_integral_mul_le_anisotropicNorm_mul`. -/
theorem abs_integral_mul_le_anisotropicNorm_mul_ofReal (d : ℕ) {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] {p q : Fin d → ℝ}
    (hpq : ∀ j, (p j).HolderConjugate (q j))
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {F g : (∀ j, Y j) → ℝ}
    (hF : MemAnisotropicLp d F (ofRealVec q) ν)
    (hg : MemAnisotropicLp d g (ofRealVec p) ν) :
    |∫ y, F y * g y ∂Measure.pi ν| ≤
      anisotropicNorm d F (ofRealVec q) ν * anisotropicNorm d g (ofRealVec p) ν := by
  let _ : ∀ j : Fin d, ENNReal.HolderConjugate (ofRealVec p j) (ofRealVec q j) :=
    fun j ↦ holderConjugate_ofReal (hpq j)
  exact abs_integral_mul_le_anisotropicNorm_mul d hF hg

end AlgebraAndHolder

/-! ### 3. Generalized Minkowski / Benedek–Panzone Permutation Inequality -/

section PermutationInequality

private theorem eLpNorm_eLpNorm_le_of_measurable {α Z : Type*} [MeasurableSpace α]
    [MeasurableSpace Z] {μ : Measure α} {ν : Measure Z} [SFinite μ] [SFinite ν]
    {g : α × Z → ℝ≥0∞} (hg : Measurable g) {p r : ℝ≥0∞} (hpr : p ≤ r) :
    eLpNorm (fun z ↦ eLpNorm (fun x ↦ g (x, z)) p μ) r ν ≤
      eLpNorm (fun x ↦ eLpNorm (fun z ↦ g (x, z)) r ν) p μ := by
  have hx (z : Z) : AEStronglyMeasurable (fun x ↦ g (x, z)) μ :=
    (hg.comp measurable_prodMk_right).aestronglyMeasurable
  have hz (x : α) : AEStronglyMeasurable (fun z ↦ g (x, z)) ν :=
    (hg.comp measurable_prodMk_left).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero (hx _)]
  have hr0 : r ≠ 0 := (pos_iff_ne_zero.mpr hp0 |>.trans_le hpr).ne'
  have houtL : AEStronglyMeasurable (fun z ↦ eLpNorm (fun x ↦ g (x, z)) p μ) ν :=
    ((hg.comp measurable_swap).eLpNorm_prod_right).aestronglyMeasurable
  have houtR : AEStronglyMeasurable (fun x ↦ eLpNorm (fun z ↦ g (x, z)) r ν) μ :=
    hg.eLpNorm_prod_right.aestronglyMeasurable
  rcases eq_or_ne r ∞ with rfl | hrtop
  · rw [eLpNorm_exponent_top houtL]
    set G : α → ℝ≥0∞ := fun x ↦ eLpNorm (fun z ↦ g (x, z)) ∞ ν
    have hG_meas : Measurable G := hg.eLpNorm_prod_right
    have h_ae_prod : ∀ᵐ w ∂μ.prod ν, g w ≤ G w.1 := by
      refine (Measure.ae_prod_iff_ae_ae
        (measurableSet_le hg (hG_meas.comp measurable_fst))).2 ?_
      refine Eventually.of_forall fun x ↦ ?_
      simpa [G, eLpNorm_exponent_top (hz x)] using
        ae_le_eLpNormEssSup (f := fun z ↦ g (x, z)) (μ := ν)
    have h_swap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_ae_prod
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [Measure.ae_ae_of_ae_prod h_swap] with z hz_le
    simpa only [eNorm_eq_self] using eLpNorm_mono_eNorm_ae (hx z)
      (hz_le.mono fun x hx_le ↦ by simpa using hx_le)
  · have hptop : p ≠ ∞ := (hpr.trans_lt (lt_top_iff_ne_top.mpr hrtop)).ne
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    set q : ℝ := r.toReal / p.toReal
    have hq1 : 1 ≤ q := (one_le_div hp_pos).mpr (ENNReal.toReal_mono hrtop hpr)
    have hf_meas : AEMeasurable
        (Function.uncurry fun z x ↦ g (x, z) ^ p.toReal) (ν.prod μ) :=
      ((hg.comp measurable_swap).pow_const p.toReal).aemeasurable
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := ν) (ν := μ) hf_meas hq1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop houtL,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop houtR]
    simp only [eNorm_eq_self]
    have hL_rew : (∫⁻ z, eLpNorm (fun x ↦ g (x, z)) p μ ^ r.toReal ∂ν) ^ (1 / r.toReal) =
        ((∫⁻ z, (∫⁻ x, g (x, z) ^ p.toReal ∂μ) ^ q ∂ν) ^ (1 / q)) ^ (1 / p.toReal) := by
      rw [← ENNReal.rpow_mul]
      have hexp : (1 / q) * (1 / p.toReal) = 1 / r.toReal := by
        simp only [q]; field_simp [hp_pos.ne', hr_pos.ne']
      rw [hexp]
      congr 1
      refine lintegral_congr fun z ↦ ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hx z)]
      simp only [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_eq_div, q]
    have hR_rew : ∫⁻ x, (∫⁻ z, (g (x, z) ^ p.toReal) ^ q ∂ν) ^ (1 / q) ∂μ =
        ∫⁻ x, eLpNorm (fun z ↦ g (x, z)) r ν ^ p.toReal ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop (hz x)]
      simp only [eNorm_eq_self, ← ENNReal.rpow_mul]
      have hmul1 : p.toReal * q = r.toReal := mul_div_cancel₀ _ hp_pos.ne'
      have hmul2 : (1 / r.toReal) * p.toReal = 1 / q := by
        simp only [q]; field_simp [hp_pos.ne', hr_pos.ne']
      simp_rw [hmul1, hmul2]
    rw [hL_rew, ← hR_rew]
    exact ENNReal.rpow_le_rpow hmink (one_div_nonneg.mpr hp_pos.le)

/-- **Two-space `eLpNorm` Minkowski / permutation inequality**: for `0 ≤ p ≤ r ≤ ∞` and
a.e. strongly measurable `φ : α × Z → ε` on s-finite spaces `(α, μ)` and `(Z, ν)`,
`‖z ↦ ‖φ(·, z)‖_{p, μ}‖_{r, ν} ≤ ‖x ↦ ‖φ(x, ·)‖_{r, ν}‖_{p, μ}`. -/
theorem eLpNorm_eLpNorm_le {α Z ε : Type*} [MeasurableSpace α] [MeasurableSpace Z]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : Measure α} {ν : Measure Z} [SFinite μ] [SFinite ν]
    {φ : α × Z → ε} (hφ : AEStronglyMeasurable φ (μ.prod ν))
    {p r : ℝ≥0∞} (hpr : p ≤ r) :
    eLpNorm (fun z ↦ eLpNorm (fun x ↦ φ (x, z)) p μ) r ν ≤
      eLpNorm (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) p μ := by
  set g := hφ.eNorm.mk _
  have hg : Measurable g := hφ.eNorm.measurable_mk
  have hfg : (fun w ↦ ‖φ w‖ₑ) =ᵐ[μ.prod ν] g := hφ.eNorm.ae_eq_mk
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hfg
  have hL : (fun z ↦ eLpNorm (fun x ↦ φ (x, z)) p μ) =ᵐ[ν]
      fun z ↦ eLpNorm (fun x ↦ g (x, z)) p μ := by
    filter_upwards [hφ.prodMk_right, Measure.ae_ae_of_ae_prod hswap] with z hz hzg
    rw [← eLpNorm_eNorm _ hz]
    exact eLpNorm_congr_ae hzg
  have hR : (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) =ᵐ[μ]
      fun x ↦ eLpNorm (fun z ↦ g (x, z)) r ν := by
    filter_upwards [hφ.prodMk_left, Measure.ae_ae_of_ae_prod hfg] with x hx hxg
    rw [← eLpNorm_eNorm _ hx]
    exact eLpNorm_congr_ae hxg
  rw [eLpNorm_congr_ae hL, eLpNorm_congr_ae hR]
  exact eLpNorm_eLpNorm_le_of_measurable hg hpr

private theorem eLpNorm_eAnisotropicNorm_le_of_measurable (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Z : Type*} [MeasurableSpace Z]
    {μ : ∀ k, Measure (X k)} [∀ k, SFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {g : (∀ k, X k) × Z → ℝ≥0∞} (hg : Measurable g)
    {p : Fin l → ℝ≥0∞} {r : ℝ≥0∞} (hpr : ∀ k, p k ≤ r) :
    eLpNorm (fun z ↦ eAnisotropicNorm l (fun x ↦ g (x, z)) p μ) r ν ≤
      eAnisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ g (x, z)) r ν) p μ := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [eAnisotropicNorm_succ]
    let H : X (Fin.last l) × Z → ℝ≥0∞ := fun u ↦
      eAnisotropicNorm l (fun x_init ↦ g (Fin.snoc x_init u.1, u.2)) (Fin.init p) (Fin.init μ)
    have hH_meas : Measurable H := by
      let g' : (∀ k : Fin l, X k.castSucc) × (X (Fin.last l) × Z) → ℝ≥0∞ :=
        fun w ↦ g (Fin.snoc w.1 w.2.1, w.2.2)
      have hg' : Measurable g' :=
        hg.comp (((measurableEquivSnoc X).measurable.comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
      exact measurable_eAnisotropicNorm_prod_left l hg' (Fin.init p) (Fin.init μ)
    calc eLpNorm (fun z ↦ eLpNorm (fun x_last ↦ H (x_last, z))
            (p (Fin.last l)) (μ (Fin.last l))) r ν
        ≤ eLpNorm (fun x_last ↦ eLpNorm (fun z ↦ H (x_last, z)) r ν)
            (p (Fin.last l)) (μ (Fin.last l)) :=
          eLpNorm_eLpNorm_le_of_measurable hH_meas (hpr (Fin.last l))
      _ ≤ eLpNorm (fun x_last ↦ eAnisotropicNorm l
            (fun x_init ↦ eLpNorm (fun z ↦ g (Fin.snoc x_init x_last, z)) r ν)
            (Fin.init p) (Fin.init μ))
            (p (Fin.last l)) (μ (Fin.last l)) := by
          refine eLpNorm_mono_eNorm hH_meas.eLpNorm_prod_right.aestronglyMeasurable
            fun x_last ↦ ?_
          have hg_sec : Measurable fun w : (∀ k : Fin l, X k.castSucc) × Z ↦
              g (Fin.snoc w.1 x_last, w.2) :=
            hg.comp (((measurableEquivSnoc X).measurable.comp
              (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
          simp only [eNorm_eq_self, H]
          exact ih (p := Fin.init p) hg_sec (fun k ↦ hpr k.castSucc)

/-- **Benedek–Panzone Permutation Inequality (`ℝ≥0∞` form)**: for any almost-everywhere strongly
measurable `φ : (∀ k, X k) × Z → ε` on `(Measure.pi μ).prod ν` and `∀ k, p k ≤ r` (equivalently
`eMaxExp p ≤ r`, including `r = ∞`),
`‖z ↦ ‖φ(·, z)‖_{p, X}‖_{r, Z} ≤ ‖x ↦ ‖φ(x, ·)‖_{r, Z}‖_{p, X}`, with zero finiteness hypotheses.
-/
theorem eLpNorm_eAnisotropicNorm_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {Z ε : Type*} [MeasurableSpace Z] [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {φ : (∀ k, X k) × Z → ε} (hφ : AEStronglyMeasurable φ ((Measure.pi μ).prod ν))
    {p : Fin l → ℝ≥0∞} {r : ℝ≥0∞} (hpr : ∀ k, p k ≤ r) :
    eLpNorm (fun z ↦ eAnisotropicNorm l (fun x ↦ φ (x, z)) p μ) r ν ≤
      eAnisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) p μ := by
  set g := hφ.eNorm.mk _
  have hg : Measurable g := hφ.eNorm.measurable_mk
  have hfg : (fun w ↦ ‖φ w‖ₑ) =ᵐ[(Measure.pi μ).prod ν] g := hφ.eNorm.ae_eq_mk
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hfg
  have hL : (fun z ↦ eAnisotropicNorm l (fun x ↦ φ (x, z)) p μ) =ᵐ[ν]
      fun z ↦ eAnisotropicNorm l (fun x ↦ g (x, z)) p μ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with z hz
    rw [← eAnisotropicNorm_enorm l (fun x ↦ φ (x, z)) p μ]
    exact eAnisotropicNorm_congr_ae l hz p
  have hR : (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) =ᵐ[Measure.pi μ]
      fun x ↦ eLpNorm (fun z ↦ g (x, z)) r ν := by
    filter_upwards [hφ.prodMk_left, Measure.ae_ae_of_ae_prod hfg] with x hx hxg
    rw [← eLpNorm_eNorm _ hx]
    exact eLpNorm_congr_ae hxg
  rw [eLpNorm_congr_ae hL, eAnisotropicNorm_congr_ae l hR p]
  exact eLpNorm_eAnisotropicNorm_le_of_measurable l hg hpr

/-- Dual orientation of the `ℝ≥0∞` permutation inequality when an inner `eLpNorm` over `(Z, ν)` has
exponent `q` smaller than or equal to every coordinate exponent `p k`:
`‖x ↦ ‖ψ(x, ·)‖_{q, Z}‖_{p, X} ≤ ‖z ↦ ‖ψ(·, z)‖_{p, X}‖_{q, Z}`. -/
theorem eAnisotropicNorm_eLpNorm_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {Z ε : Type*} [MeasurableSpace Z] [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {ψ : (∀ k, X k) × Z → ε} (hψ : AEStronglyMeasurable ψ ((Measure.pi μ).prod ν))
    {q : ℝ≥0∞} {p : Fin l → ℝ≥0∞} (hqp : ∀ k, q ≤ p k) :
    eAnisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ ψ (x, z)) q ν) p μ ≤
      eLpNorm (fun z ↦ eAnisotropicNorm l (fun x ↦ ψ (x, z)) p μ) q ν := by
  induction l with
  | zero =>
    have hψ_0 : AEStronglyMeasurable (fun z ↦ ψ (isEmptyElim, z)) ν := by
      have h_dirac : (Measure.pi μ) = Measure.dirac (isEmptyElim : ∀ k : Fin 0, X k) :=
        Measure.pi_of_empty μ isEmptyElim
      have h_base : AEStronglyMeasurable ψ ((Measure.dirac isEmptyElim).prod ν) := by
        rwa [← h_dirac]
      exact ae_dirac_pi_zero_iff.mp h_base.prodMk_left
    simp only [eAnisotropicNorm_zero]
    exact (eLpNorm_eNorm (fun z ↦ ψ (isEmptyElim, z)) hψ_0).symm.le
  | succ l ih =>
    rw [eAnisotropicNorm_succ]
    have hψ_snoc : AEStronglyMeasurable
        (fun w : ((∀ k : Fin l, X k.castSucc) × X (Fin.last l)) × Z ↦
          ψ (measurableEquivSnoc X w.1, w.2))
        (((Measure.pi (Fin.init μ)).prod (μ (Fin.last l))).prod ν) :=
      hψ.comp_measurePreserving ((measurePreserving_snoc μ).prod (MeasurePreserving.id ν))
    have h_assoc :=
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)).comp
        (MeasureTheory.measurePreserving_prodAssoc
          (μ (Fin.last l)) (Measure.pi (Fin.init μ)) ν).symm
    have hψ_reord : AEStronglyMeasurable
        (fun w : X (Fin.last l) × ((∀ k : Fin l, X k.castSucc) × Z) ↦
          ψ (Fin.snoc w.2.1 w.1, w.2.2))
        ((μ (Fin.last l)).prod ((Measure.pi (Fin.init μ)).prod ν)) :=
      hψ_snoc.comp_measurePreserving h_assoc
    have hH_meas : AEStronglyMeasurable
        (fun u : X (Fin.last l) × Z ↦ eAnisotropicNorm l
          (fun x_init ↦ ψ (Fin.snoc x_init u.1, u.2)) (Fin.init p) (Fin.init μ))
        ((μ (Fin.last l)).prod ν) := by
      have h_inner_reord :=
        (MeasureTheory.measurePreserving_prodAssoc
          (μ (Fin.last l)) (Measure.pi (Fin.init μ)) ν).comp
          ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)).comp
            (MeasureTheory.measurePreserving_prodAssoc
              (Measure.pi (Fin.init μ)) (μ (Fin.last l)) ν).symm)
      exact aestronglyMeasurable_eAnisotropicNorm_prod_left l
        (hψ_reord.comp_measurePreserving h_inner_reord) (Fin.init p)
    have h_ae_last := hψ_reord.prodMk_left
    have h_in_meas : AEStronglyMeasurable
        (fun x_last ↦ eAnisotropicNorm l
          (fun x_init ↦ eLpNorm (fun z ↦ ψ (Fin.snoc x_init x_last, z)) q ν)
          (Fin.init p) (Fin.init μ))
        (μ (Fin.last l)) :=
      aestronglyMeasurable_eAnisotropicNorm_snoc (hψ.eLpNorm_prod_right (p := q)) (Fin.init p)
    calc eLpNorm (fun x_last ↦ eAnisotropicNorm l
            (fun x_init ↦ eLpNorm (fun z ↦ ψ (Fin.snoc x_init x_last, z)) q ν)
            (Fin.init p) (Fin.init μ))
            (p (Fin.last l)) (μ (Fin.last l))
        ≤ eLpNorm (fun x_last ↦ eLpNorm
            (fun z ↦ eAnisotropicNorm l
              (fun x_init ↦ ψ (Fin.snoc x_init x_last, z)) (Fin.init p) (Fin.init μ)) q ν)
            (p (Fin.last l)) (μ (Fin.last l)) := by
          refine eLpNorm_mono_eNorm_ae h_in_meas ?_
          filter_upwards [h_ae_last] with x_last hx_last
          simp only [eNorm_eq_self]
          exact ih (p := Fin.init p) hx_last (fun k ↦ hqp k.castSucc)
      _ ≤ eLpNorm (fun z ↦ eLpNorm
            (fun x_last ↦ eAnisotropicNorm l
              (fun x_init ↦ ψ (Fin.snoc x_init x_last, z)) (Fin.init p) (Fin.init μ))
            (p (Fin.last l)) (μ (Fin.last l))) q ν :=
          eLpNorm_eLpNorm_le (μ := ν) (ν := μ (Fin.last l)) hH_meas.prod_swap (hqp (Fin.last l))

/-- Real-valued `.toReal` Benedek–Panzone permutation inequality for arbitrary `[ContinuousENorm ε]`
targets when the right-hand iterated norm is finite. -/
theorem toReal_eLpNorm_anisotropicNorm_le (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Z ε : Type*} [MeasurableSpace Z]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {φ : (∀ k, X k) × Z → ε} (hφ : AEStronglyMeasurable φ ((Measure.pi μ).prod ν))
    {p : Fin l → ℝ≥0∞} {r : ℝ≥0∞} (hpr : ∀ k, p k ≤ r)
    (hfin : eAnisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) p μ < ∞) :
    MemLp (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) p μ) r ν ∧
      lpNorm (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) p μ) r ν ≤
        anisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) p μ := by
  have hL_meas := aestronglyMeasurable_anisotropicNorm_prod_left l hφ p
  have hL_le : eLpNorm (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) p μ) r ν ≤
      eLpNorm (fun z ↦ eAnisotropicNorm l (fun x ↦ φ (x, z)) p μ) r ν := by
    refine eLpNorm_mono_eNorm hL_meas fun z ↦ ?_
    simp [anisotropicNorm_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal_le]
  have h_chain := hL_le.trans (eLpNorm_eAnisotropicNorm_le l hφ hpr)
  exact ⟨h_chain.trans_lt hfin, ENNReal.toReal_mono hfin.ne h_chain⟩

/-- **Real-valued Benedek–Panzone Permutation Inequality (`lpNorm` / `anisotropicNorm` form)**:
for `φ : (∀ k, X k) × Z → E` (`[NormedAddCommGroup E]`), `∀ k, p k ≠ 0`, `∀ k, p k ≤ r`, and
finite right-hand iterated norm, `z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) p μ` belongs to
`MemLp · r ν` and satisfies
`‖z ↦ ‖φ(·, z)‖_{p, X}‖_{r, Z} ≤ ‖x ↦ ‖φ(x, ·)‖_{r, Z}‖_{p, X}`. -/
theorem lpNorm_anisotropicNorm_le (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {φ : (∀ k, X k) × Z → E} (hφ : AEStronglyMeasurable φ ((Measure.pi μ).prod ν))
    {p : Fin l → ℝ≥0∞} {r : ℝ≥0∞} (hp0 : ∀ k, p k ≠ 0) (hpr : ∀ k, p k ≤ r)
    (hfin : eAnisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) p μ < ∞) :
    MemLp (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) p μ) r ν ∧
      MemAnisotropicLp l (fun x ↦ lpNorm (fun z ↦ φ (x, z)) r ν) p μ ∧
      lpNorm (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) p μ) r ν ≤
        anisotropicNorm l (fun x ↦ lpNorm (fun z ↦ φ (x, z)) r ν) p μ := by
  obtain ⟨hmem_L, hle⟩ := toReal_eLpNorm_anisotropicNorm_le l hφ hpr hfin
  have hH_meas : AEStronglyMeasurable (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) (Measure.pi μ) :=
    hφ.eLpNorm_prod_right
  have hH_ae_fin : ∀ᵐ x ∂Measure.pi μ, eLpNorm (fun z ↦ φ (x, z)) r ν < ∞ :=
    ae_lt_top_of_eAnisotropicNorm_lt_top l hH_meas.aemeasurable hp0 hfin
  have hG_meas : AEStronglyMeasurable (fun x ↦ lpNorm (fun z ↦ φ (x, z)) r ν) (Measure.pi μ) :=
    (ENNReal.measurable_toReal.comp_aemeasurable hH_meas.aemeasurable).aestronglyMeasurable
  have hR_eq : eAnisotropicNorm l (fun x ↦ lpNorm (fun z ↦ φ (x, z)) r ν) p μ =
      eAnisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) r ν) p μ := by
    rw [← eAnisotropicNorm_enorm l (fun x ↦ lpNorm (fun z ↦ φ (x, z)) r ν) p μ]
    refine eAnisotropicNorm_congr_ae l ?_ p
    filter_upwards [hH_ae_fin] with x hx
    simp [lpNorm, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  refine ⟨hmem_L, ⟨hG_meas, hR_eq.trans_lt hfin⟩, ?_⟩
  rwa [anisotropicNorm_def, hR_eq]

/-- Real-exponent specialization of `lpNorm_anisotropicNorm_le` for `[NeZero l]`, `∀ k, 1 ≤ p k`,
and `maxExp p ≤ r`. -/
theorem lpNorm_anisotropicNorm_le_of_maxExp_le (l : ℕ) [NeZero l] {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {ν : Measure Z} [SFinite ν]
    {φ : (∀ k, X k) × Z → E} (hφ : AEStronglyMeasurable φ ((Measure.pi μ).prod ν))
    {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) {r : ℝ} (hr : maxExp p ≤ r)
    (hfin : eAnisotropicNorm l (fun x ↦ eLpNorm (fun z ↦ φ (x, z)) (ENNReal.ofReal r) ν)
      (ofRealVec p) μ < ∞) :
    MemLp (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) (ofRealVec p) μ)
        (ENNReal.ofReal r) ν ∧
      MemAnisotropicLp l (fun x ↦ lpNorm (fun z ↦ φ (x, z)) (ENNReal.ofReal r) ν)
        (ofRealVec p) μ ∧
      lpNorm (fun z ↦ anisotropicNorm l (fun x ↦ φ (x, z)) (ofRealVec p) μ)
        (ENNReal.ofReal r) ν ≤
        anisotropicNorm l (fun x ↦ lpNorm (fun z ↦ φ (x, z)) (ENNReal.ofReal r) ν)
          (ofRealVec p) μ :=
  lpNorm_anisotropicNorm_le l hφ
    (fun k ↦ ofRealVec_ne_zero (fun j ↦ zero_lt_one.trans_le (hp j)) k)
    (fun k ↦ ENNReal.ofReal_le_ofReal ((le_maxExp p k).trans hr))
    hfin

end PermutationInequality

end Papers.arxiv_2110_03430
