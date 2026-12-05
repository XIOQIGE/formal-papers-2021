module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Michael Penrod, Scott
   Rodney, "Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting",
   arXiv:2108.09514v1, https://arxiv.org/abs/2108.09514. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.BrowderMinty
public import Papers.arxiv_2108_09514.NeumannOperators

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Variable-Exponent Poincaré Implies Neumann (`Section \ref{section:PC->N}`)

Completes Section 4 (`main.tex:1321–1745`) of Cruz-Uribe, Penrod, and Rodney
(`arXiv:2108.09514v1`), proving that the variable-exponent Poincaré property implies the
degenerate `p(\cdot)`-Neumann property on `\tilde{H}_Q^{1, p(\cdot)}(v; E)`:
* `minty_surjective_separable`: Minty's theorem (`Theorem \ref{minty}`, `main.tex:1321–1348`)
  specialized to the reflexive, separable Banach space `\tilde{H}_Q^{1, p(\cdot)}(v; E)`.
* `neumannOperatorT_self_lower_bound`: coercive lower bound `\eqref{lower-bound:Tu,u}`
  (`main.tex:1658–1661`).
* `isAlmostCoercive_neumannOperatorT`: almost coercivity of `\mathcal{T}` relative to `\Gamma_f`
  (`Lemma \ref{coercive}`, `main.tex:1621–1703`).
* `exists_weakSolution_of_poincare`: weak-solution existence under `HasPoincareProperty`
  (`main.tex:1707–1708`).
* `poincare_weakSolution_reg_bound`: regularity estimate `Lemma \ref{p*r*:reg-ineq}`
  (`main.tex:1713–1744`).
* `poincare_implies_neumann`: `HasPoincareProperty` implies `HasNeumannProperty`
  (`Theorem \ref{main-result}` reverse direction, Section 4).

## Source correspondence
* `main.tex` (`arXiv:2108.09514v1`), Section 4, lines 1321–1745.

## Formalization Notes
None.
-/

public section

open MeasureTheory Set Filter ENNReal MeasureTheory.VariableLebesgue
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2108_09514

section PoincareToNeumann

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
  {E : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} [hp : Fact (IsDomExponent E p)]

omit hp in
private lemma neZero_restrict_of_integral_ne_zero' (hv_ne : ∫ x in E, v x ≠ 0) :
    NeZero (volume.restrict E) :=
  ⟨fun hμ ↦ hv_ne (by rw [hμ, integral_zero_measure])⟩

omit hp in
private lemma domEssInf_bounds' [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    1 < (domEssInf p E).toReal ∧ (domEssInf p E).toReal ≤ (domEssSup p E).toReal ∧
      domEssInf p E < ⊤ := by
  have hle : domEssInf p E ≤ domEssSup p E := ((ae_essInf_le (f := p)).mp
    ((ENNReal.ae_le_essSup p).mono fun _ h2 h1 ↦ h1.trans h2)).exists.choose_spec
  have hfin : domEssInf p E < ⊤ := hle.trans_lt hsup
  exact ⟨by simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfin.ne).mpr hinf,
    ENNReal.toReal_mono hsup.ne hle, hfin⟩

omit hp in
private lemma domEssInf_le_neumannPExp' [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (g : MatrixWeightedVarLp p Q E) :
    (domEssInf p E).toReal ≤ neumannPExp p E g := by
  obtain ⟨_, hp_le, _⟩ := domEssInf_bounds' (p := p) (E := E) hinf hsup
  rw [show neumannPExp p E g =
      if ‖g‖ < 1 then (domEssSup p E).toReal else (domEssInf p E).toReal from rfl]
  split_ifs; exacts [hp_le, le_rfl]

private lemma domLpNorm_rpow_sub_one_weighted_le' [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E) :
    (domLpNorm (ennConj ∘ p) E (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal ≤
      ‖f‖ ^ (neumannRExp p E f - 1) := by
  obtain ⟨hp_min1, _, hfin⟩ := domEssInf_bounds' (p := p) (E := E) hinf hsup
  have hbound := domLpNorm_rpow_sub_one_le hp.out hp_min1
    (ENNReal.ofReal_toReal hfin.ne).le (ENNReal.ofReal_toReal hsup.ne).ge
    f.toVarLp.aestronglyMeasurable (VarLp.domLpNorm_lt_top f.toVarLp)
  have hnorm_eq : (domLpNorm p E f.toVarLp).toReal = ‖f‖ := by
    rw [← VarLp.norm_def, WeightedVarLp.norm_def]
  rw [hnorm_eq] at hbound
  refine hbound.trans ?_
  rcases lt_trichotomy ‖f‖ 1 with hlt1 | heq1 | hgt1
  · have hdom_lt : domLpNorm p E f.toVarLp < 1 := by
      rw [VarLp.domLpNorm_eq_ofReal_norm, ← WeightedVarLp.norm_def, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1
    have hrexp : neumannRExp p E f = (domEssInf p E).toReal :=
      ite_eq_right (not_le.mpr hlt1)
    rw [ite_eq_left hdom_lt, hrexp]
  · rw [heq1, Real.one_rpow, Real.one_rpow]
  · have hdom_not_lt : ¬ domLpNorm p E f.toVarLp < 1 := by
      rw [VarLp.domLpNorm_eq_ofReal_norm, ← WeightedVarLp.norm_def, not_lt, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hgt1.le
    have hrexp : neumannRExp p E f = (domEssSup p E).toReal := ite_eq_left hgt1.le
    rw [ite_eq_right hdom_not_lt, hrexp]

private lemma norm_grad_rpow_neumannPExp_le_modular' [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (g : MatrixWeightedVarLp p Q E) :
    ‖g‖ ^ neumannPExp p E g ≤ ∫ x in E, ‖g.toSqrtAEEqFun x‖ ^ (p x).toReal := by
  obtain ⟨hp_min1, hp_max_ge, hinf_fin⟩ := domEssInf_bounds' (p := p) (E := E) hinf hsup
  have hinf_le : ENNReal.ofReal (domEssInf p E).toReal ≤ domEssInf p E :=
    (ENNReal.ofReal_toReal hinf_fin.ne).le
  have hsup_le : domEssSup p E ≤ ENNReal.ofReal (domEssSup p E).toReal :=
    (ENNReal.ofReal_toReal hsup.ne).ge
  have hsplit := restrict_domFinSet_add_restrict_domInfSet hp.out.1
  rw [restrict_domInfSet_eq_zero_of_domEssSup_lt_top hp.out.1 hsup, add_zero] at hsplit
  have hmod_lin : domModular p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) =
      ∫⁻ x in E, ENNReal.ofReal |‖g.toSqrtAEEqFun x‖| ^ (p x).toReal := by
    rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.out.1 hsup, hsplit]
  have h_enorm : (fun x ↦ ENNReal.ofReal |‖g.toSqrtAEEqFun x‖| ^ (p x).toReal) =
      fun x ↦ ‖‖g.toSqrtAEEqFun x‖ ^ (p x).toReal‖ₑ := by
    ext x
    rw [abs_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
  have hmod_lt : domModular p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) < ⊤ := by
    rcases le_or_gt (domLpNorm p E (fun x ↦ ‖g.toSqrtAEEqFun x‖)) 1 with hle1 | hgt1
    · exact (domModular_le_domLpNorm_rpow_of_le_one hp.out hsup hp_min1.le hinf_le hsup_le
        g.toSqrtAEEqFun.aestronglyMeasurable.norm hle1).trans_lt ENNReal.ofReal_lt_top
    · exact (domModular_le_domLpNorm_rpow_of_one_le hp.out hsup hp_min1.le hinf_le hsup_le
        g.toSqrtAEEqFun.aestronglyMeasurable.norm hgt1.le g.domLpNorm_lt_top).trans_lt
        ENNReal.ofReal_lt_top
  have h_int : Integrable (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ (p x).toReal) (volume.restrict E) := by
    refine ⟨(g.toSqrtAEEqFun.aestronglyMeasurable.norm.aemeasurable.pow
      hp.out.1.ennreal_toReal).aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_eNorm, ← h_enorm, ← hmod_lin]
  have hmod_eq : (domModular p E (fun x ↦ ‖g.toSqrtAEEqFun x‖)).toReal =
      ∫ x in E, ‖g.toSqrtAEEqFun x‖ ^ (p x).toReal := by
    rw [hmod_lin, h_enorm, ← integral_norm_eq_lintegral_eNorm h_int.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (g.toSqrtAEEqFun x)) _))
  rw [← hmod_eq]
  have hnorm_dom : (domLpNorm p E (fun x ↦ ‖g.toSqrtAEEqFun x‖)).toReal = ‖g‖ := rfl
  rw [show neumannPExp p E g =
      if ‖g‖ < 1 then (domEssSup p E).toReal else (domEssInf p E).toReal from rfl]
  split_ifs with hlt1
  · have hle1 : domLpNorm p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) ≤ 1 := by
      rw [MatrixWeightedVarLp.domLpNorm_eq_ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hlt1.le
    have hpow := domLpNorm_rpow_le_domModular_of_le_one hp.out hsup hp_min1.le hp_max_ge
      hinf_le hsup_le g.toSqrtAEEqFun.aestronglyMeasurable.norm hle1
    have hreal := ENNReal.toReal_mono hmod_lt.ne hpow
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _), hnorm_dom] at hreal
  · have hone_le : 1 ≤ domLpNorm p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) := by
      rw [MatrixWeightedVarLp.domLpNorm_eq_ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (not_lt.mp hlt1)
    have hpow := domLpNorm_rpow_le_domModular_of_one_le hp.out hsup hp_min1.le hinf_le hsup_le
      g.toSqrtAEEqFun.aestronglyMeasurable.norm hone_le g.domLpNorm_lt_top
    have hreal := ENNReal.toReal_mono hmod_lt.ne hpow
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _), hnorm_dom] at hreal

omit hp in
private lemma two_rpow_one_sub_mul_add_rpow_le {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (2 : ℝ) ^ (1 - q) * (a + b) ^ q ≤ a ^ q + b ^ q := by
  have hmid := (convexOn_rpow hq).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hmid
  have hlhs : (1 / 2 * a + 1 / 2 * b) ^ q = (2 : ℝ) ^ (-q) * (a + b) ^ q := by
    have h1 : 1 / 2 * a + 1 / 2 * b = (2 : ℝ)⁻¹ * (a + b) := by ring
    rw [h1, Real.mul_rpow (by positivity) (add_nonneg ha hb), Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two]
  have hpow2 : (2 : ℝ) ^ (1 - q) = 2 * (2 : ℝ) ^ (-q) := by
    rw [show 1 - q = (1 : ℝ) + (-q) by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [hlhs] at hmid
  rw [hpow2]
  linarith

/-- **Minty's theorem on `\tilde{H}_Q^{1, p(\cdot)}(v; E)`** (`Theorem \ref{minty}` combined with
`Theorem \ref{TildeHQpp-complete}`, `main.tex:1321–1348`): since
`\tilde{H}_Q^{1, p(\cdot)}(v; E)` is a reflexive, separable Banach space when
`1 < p_-` and `p_+ < ∞`, every bounded, monotone, hemicontinuous operator `T` that is almost
coercive relative to `Γ` attains `Γ`. -/
theorem minty_surjective_separable (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    {T : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ →
      StrongDual ℝ (MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ)}
    {Γ : StrongDual ℝ (MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ)}
    (hBdd : MonotoneOperator.IsBoundedOperator T) (hMono : MonotoneOperator.IsMonotone T)
    (hHemi : MonotoneOperator.IsHemicontinuous T)
    (hCoerc : MonotoneOperator.IsAlmostCoercive T Γ) :
    ∃ u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ, T u = Γ := by
  have : CompleteSpace (MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :=
    completeSpace_meanZeroDegenerateSobolev hEo hEb hQ_meas hQ_psd hv hγ
  have : TopologicalSpace.SeparableSpace
      (MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :=
    separableSpace_meanZeroDegenerateSobolev hEo hEb hQ_meas hQ_psd hv hγ hsup
  exact MonotoneOperator.exists_eq_of_isMonotone_of_isHemicontinuous_separable
    (surjective_inclusionInDoubleDual_meanZeroDegenerateSobolev
      hEo hEb hQ_meas hQ_psd hv hγ hinf hsup)
    hMono hBdd hHemi hCoerc

/-- **Coercive diagonal lower bound `\eqref{lower-bound:Tu,u}`** (`main.tex:1658–1661`):
given a Poincaré constant `C₀ > 0` on `E`, every `u ∈ \tilde{H}_Q^{1, p(\cdot)}(v; E)` with
`1 + C₀ < ‖u‖` satisfies `2^{1 - p_-} ‖u‖^{p_-} ≤ ‖g‖^{p_-} + ‖u_{\mathrm{fn}}‖^{p_-}` and
`‖g‖^{p_-} + ‖u_{\mathrm{fn}}‖^{p_-} ≤ (C₀^{p_-} + 1) \langle \mathcal{T}(u), u \rangle`. -/
theorem neumannOperatorT_self_lower_bound (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_ne : ∫ x in E, v x ≠ 0)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hPC : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsC1Closure E f),
      let fW := WeightedVarLp.ofFun (p := p) (v := v) (E := E) f
        (memDomVarLp_c1_mul_weight hEo hEb hv hf)
      let gQ := MatrixWeightedVarLp.ofFun (p := p) hQ_psd (gradient f)
        (memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hf)
      ‖fW - weightedAvg E v fW • WeightedVarLp.constOne hv‖ ≤ C₀ * ‖gQ‖)
    {u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ} (hu : 1 + C₀ < ‖u‖) :
    let p_min := (domEssInf p E).toReal
    (2 : ℝ) ^ (1 - p_min) * ‖u‖ ^ p_min ≤ ‖u.1.grad‖ ^ p_min + ‖u.1.fn‖ ^ p_min ∧
      ‖u.1.grad‖ ^ p_min + ‖u.1.fn‖ ^ p_min ≤
        (C₀ ^ p_min + 1) * neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u := by
  intro p_min
  have : NeZero (volume.restrict E) := neZero_restrict_of_integral_ne_zero' hv_ne
  obtain ⟨hp_min1, _, _⟩ := domEssInf_bounds' (p := p) (E := E) hinf hsup
  have hu_pc : ‖u.1.fn‖ ≤ C₀ * ‖u.1.grad‖ :=
    poincare_on_meanZeroDegenerateSobolev hEo hEb hQ_meas hQ_psd hv hγ hv_ne hPC u
  have hu_norm : ‖u‖ = ‖u.1.fn‖ + ‖u.1.grad‖ := u.1.norm_eq
  have hgrad_gt1 : 1 < ‖u.1.grad‖ := by nlinarith
  have hp_exp_eq : neumannPExp p E u.1.grad = p_min :=
    ite_eq_right (not_lt.mpr hgrad_gt1.le)
  have hgrad_le_T : ‖u.1.grad‖ ^ p_min ≤
      neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u := by
    rw [neumannOperatorT_self, ← hp_exp_eq]
    exact norm_grad_rpow_neumannPExp_le_modular' hinf hsup u.1.grad
  have hfn_le_T : ‖u.1.fn‖ ^ p_min ≤
      C₀ ^ p_min * neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u := by
    calc ‖u.1.fn‖ ^ p_min
        ≤ (C₀ * ‖u.1.grad‖) ^ p_min :=
          Real.rpow_le_rpow (norm_nonneg _) hu_pc (zero_lt_one.trans hp_min1).le
      _ = C₀ ^ p_min * ‖u.1.grad‖ ^ p_min := Real.mul_rpow hC₀_pos.le (norm_nonneg _)
      _ ≤ C₀ ^ p_min * neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u :=
          mul_le_mul_of_nonneg_left hgrad_le_T (Real.rpow_nonneg hC₀_pos.le _)
  refine ⟨?_, by linarith⟩
  rw [hu_norm, add_comm ‖u.1.fn‖ ‖u.1.grad‖]
  exact two_rpow_one_sub_mul_add_rpow_le hp_min1.le (norm_nonneg _) (norm_nonneg _)

/-- **Almost coercivity of `\mathcal{T}`** (`Lemma \ref{coercive}`, `main.tex:1621–1703`). -/
theorem isAlmostCoercive_neumannOperatorT (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (hPC : HasPoincareProperty hEo hEb hQ_meas hQ_psd hv hγ) (f : WeightedVarLp p v E) :
    MonotoneOperator.IsAlmostCoercive
      (neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup)
      (neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f) := by
  have : NeZero (volume.restrict E) := neZero_restrict_of_integral_ne_zero' hv_ne
  obtain ⟨hp_min1, _, _⟩ := domEssInf_bounds' (p := p) (E := E) hinf hsup
  obtain ⟨C₀, hC₀_pos, hPC_ineq⟩ := hPC
  set p_min : ℝ := (domEssInf p E).toReal
  have hp_sub1_pos : 0 < p_min - 1 := sub_pos.mpr hp_min1
  let Cf : ℝ :=
    4 * (domLpNorm (ennConj ∘ p) E (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal
  have hCf_nn : 0 ≤ Cf := by positivity
  let K_coerc : ℝ := (2 : ℝ) ^ (1 - p_min) / (C₀ ^ p_min + 1)
  have hK_pos : 0 < K_coerc := div_pos (Real.rpow_pos_of_pos two_pos _) (by positivity)
  let C_cal : ℝ := Cf / K_coerc
  have hC_cal_nn : 0 ≤ C_cal := div_nonneg hCf_nn hK_pos.le
  let R : ℝ := max (1 + C₀) ((C_cal + 1) ^ (1 / (p_min - 1)))
  have hR_pos : 0 < R := (by linarith : (0 : ℝ) < 1 + C₀).trans_le (le_max_left _ _)
  rw [MonotoneOperator.isAlmostCoercive_iff]
  refine ⟨R, hR_pos, fun u hu ↦ ?_⟩
  have hu_gt_1C : 1 + C₀ < ‖u‖ := (le_max_left _ _).trans_lt hu
  have hu_pos : 0 < ‖u‖ := (by linarith : (0 : ℝ) < 1 + C₀).trans hu_gt_1C
  have hu_gt_pow : (C_cal + 1) ^ (1 / (p_min - 1)) < ‖u‖ := (le_max_right _ _).trans_lt hu
  have hC_cal_lt : C_cal < ‖u‖ ^ (p_min - 1) := by
    have hpow_lt := Real.rpow_lt_rpow (by positivity) hu_gt_pow hp_sub1_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_sub1_pos.ne',
      Real.rpow_one] at hpow_lt
    linarith
  have hCf_lt : Cf < K_coerc * ‖u‖ ^ (p_min - 1) := by
    have := mul_lt_mul_of_pos_left hC_cal_lt hK_pos
    rwa [show K_coerc * C_cal = Cf from mul_div_cancel₀ Cf hK_pos.ne'] at this
  obtain ⟨hlb1, hlb2⟩ := neumannOperatorT_self_lower_bound
    hEo hEb hQ_meas hQ_psd hv hv_ne hγ hinf hsup hC₀_pos hPC_ineq hu_gt_1C
  have hK_le_T : K_coerc * ‖u‖ ^ p_min ≤
      neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u := by
    have hsum := hlb1.trans hlb2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hpow_split : ‖u‖ ^ p_min = ‖u‖ ^ (p_min - 1) * ‖u‖ := by
    rw [← Real.rpow_add_one hu_pos.ne' (p_min - 1)]; ring_nf
  have hΓ_le : neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f u ≤
      Cf * ‖u‖ :=
    (le_abs_self _).trans <|
      (abs_neumannRHSFunctional_apply_le_fn
        hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f u).trans
        (mul_le_mul_of_nonneg_left u.1.norm_fn_le hCf_nn)
  calc neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f u
      ≤ Cf * ‖u‖ := hΓ_le
    _ < (K_coerc * ‖u‖ ^ (p_min - 1)) * ‖u‖ := mul_lt_mul_of_pos_right hCf_lt hu_pos
    _ = K_coerc * ‖u‖ ^ p_min := by rw [hpow_split]; ring
    _ ≤ neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u := hK_le_T

/-- **Existence of weak solutions under the Poincaré property** (`main.tex:1707–1708`). -/
theorem exists_weakSolution_of_poincare (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (hPC : HasPoincareProperty hEo hEb hQ_meas hQ_psd hv hγ) (f : WeightedVarLp p v E) :
    ∃ u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ,
      IsWeakSolution hEo hEb hQ_meas hQ_psd hv hγ f u := by
  obtain ⟨u, hu⟩ := minty_surjective_separable hEo hEb hQ_meas hQ_psd hv hγ hinf hsup
    (isBoundedOperator_neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup)
    (isMonotone_neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup)
    (isHemicontinuous_neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup)
    (isAlmostCoercive_neumannOperatorT hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup hPC f)
  exact ⟨u, (isWeakSolution_iff_neumannOperatorT_eq
    hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup f u).mpr hu⟩

/-- **Regularity estimate for weak solutions** (`Lemma \ref{p*r*:reg-ineq}`,
`main.tex:1713–1744`). -/
theorem poincare_weakSolution_reg_bound (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (hPC : HasPoincareProperty hEo hEb hQ_meas hQ_psd hv hγ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : WeightedVarLp p v E)
        (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ),
        IsWeakSolution hEo hEb hQ_meas hQ_psd hv hγ f u →
        ‖u.1.fn‖ ≤ C * ‖f‖ ^ ((neumannRExp p E f - 1) / (neumannPExp p E u.1.grad - 1)) := by
  have : NeZero (volume.restrict E) := neZero_restrict_of_integral_ne_zero' hv_ne
  obtain ⟨hp_min1, _, _⟩ := domEssInf_bounds' (p := p) (E := E) hinf hsup
  obtain ⟨C₀, hC₀_pos, hPC_ineq⟩ := hPC
  set p_min : ℝ := (domEssInf p E).toReal
  have hp_min_sub1 : 0 < p_min - 1 := sub_pos.mpr hp_min1
  let M : ℝ := max 1 (4 * C₀)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let C : ℝ := C₀ * M ^ (1 / (p_min - 1))
  have hC_pos : 0 < C := mul_pos hC₀_pos (Real.rpow_pos_of_pos hM_pos _)
  refine ⟨C, hC_pos, fun f u hu ↦ ?_⟩
  let p_star := neumannPExp p E u.1.grad
  let r_star := neumannRExp p E f
  have hp_min_le : p_min ≤ p_star := domEssInf_le_neumannPExp' hinf hsup u.1.grad
  have hp_star_sub1 : 0 < p_star - 1 := hp_min_sub1.trans_le (sub_le_sub_right hp_min_le 1)
  have hu_pc : ‖u.1.fn‖ ≤ C₀ * ‖u.1.grad‖ :=
    poincare_on_meanZeroDegenerateSobolev hEo hEb hQ_meas hQ_psd hv hγ hv_ne hPC_ineq u
  rcases eq_or_lt_of_le (norm_nonneg u.1.grad) with hg0 | hg_pos
  · exact hu_pc.trans <| (by rw [← hg0, mul_zero] : C₀ * ‖u.1.grad‖ = 0).le.trans
      (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg f) _))
  · have hT_eq := (isWeakSolution_iff_neumannOperatorT_eq
      hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup f u).mp hu
    have hT_eval : neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u =
        neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f u :=
      congrArg (fun L ↦ L u) hT_eq
    have hmod_le : ‖u.1.grad‖ ^ p_star ≤
        neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u := by
      rw [neumannOperatorT_self]
      exact norm_grad_rpow_neumannPExp_le_modular' hinf hsup u.1.grad
    have hconj_le := domLpNorm_rpow_sub_one_weighted_le' hinf hsup f
    have h4C₀_le : 4 * C₀ ≤ M := le_max_right 1 _
    have hchain : ‖u.1.grad‖ ^ (p_star - 1) * ‖u.1.grad‖ ≤
        (M * ‖f‖ ^ (r_star - 1)) * ‖u.1.grad‖ := by
      calc ‖u.1.grad‖ ^ (p_star - 1) * ‖u.1.grad‖
          = ‖u.1.grad‖ ^ p_star := by
            rw [← Real.rpow_add_one hg_pos.ne' (p_star - 1)]; ring_nf
        _ ≤ neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u := hmod_le
        _ ≤ |neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f u| := by
            rw [hT_eval]; exact le_abs_self _
        _ ≤ 4 * (domLpNorm (ennConj ∘ p) E
              (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal * ‖u.1.fn‖ :=
            abs_neumannRHSFunctional_apply_le_fn
              hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f u
        _ ≤ 4 * ‖f‖ ^ (r_star - 1) * (C₀ * ‖u.1.grad‖) := by gcongr
        _ = (4 * C₀) * ‖f‖ ^ (r_star - 1) * ‖u.1.grad‖ := by ring
        _ ≤ M * ‖f‖ ^ (r_star - 1) * ‖u.1.grad‖ := by gcongr
    have hgrad_pow : ‖u.1.grad‖ ^ (p_star - 1) ≤ M * ‖f‖ ^ (r_star - 1) :=
      le_of_mul_le_mul_right hchain hg_pos
    have hexp_le : 1 / (p_star - 1) ≤ 1 / (p_min - 1) :=
      one_div_le_one_div_of_le hp_min_sub1 (sub_le_sub_right hp_min_le 1)
    have hM_pow : M ^ (1 / (p_star - 1)) ≤ M ^ (1 / (p_min - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp_le
    have hgrad_le : ‖u.1.grad‖ ≤
        M ^ (1 / (p_min - 1)) * ‖f‖ ^ ((r_star - 1) / (p_star - 1)) := by
      have hrpow := Real.rpow_le_rpow (z := 1 / (p_star - 1))
        (Real.rpow_nonneg hg_pos.le _) hgrad_pow (by positivity)
      rw [← Real.rpow_mul hg_pos.le, mul_one_div_cancel hp_star_sub1.ne', Real.rpow_one,
        Real.mul_rpow hM_pos.le (Real.rpow_nonneg (norm_nonneg f) _),
        ← Real.rpow_mul (norm_nonneg f), mul_one_div] at hrpow
      exact hrpow.trans (mul_le_mul_of_nonneg_right hM_pow (Real.rpow_nonneg (norm_nonneg f) _))
    calc ‖u.1.fn‖
        ≤ C₀ * ‖u.1.grad‖ := hu_pc
      _ ≤ C₀ * (M ^ (1 / (p_min - 1)) * ‖f‖ ^ ((r_star - 1) / (p_star - 1))) :=
          mul_le_mul_of_nonneg_left hgrad_le hC₀_pos.le
      _ = C * ‖f‖ ^ ((r_star - 1) / (p_star - 1)) := by dsimp only [C]; ring

/-- **Poincaré property implies Neumann property** (`Theorem \ref{main-result}`, Section 4,
`main.tex:1312–1745`). -/
theorem poincare_implies_neumann (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (hPC : HasPoincareProperty hEo hEb hQ_meas hQ_psd hv hγ) :
    HasNeumannProperty hEo hEb hQ_meas hQ_psd hv hγ :=
  ⟨exists_weakSolution_of_poincare
      hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup hPC,
    poincare_weakSolution_reg_bound
      hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup hPC⟩

end PoincareToNeumann

end Papers.arxiv_2108_09514
