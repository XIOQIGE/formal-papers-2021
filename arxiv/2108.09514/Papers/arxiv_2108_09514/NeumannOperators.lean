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

public import PaperLib.Optimization.MonotoneOperator.Basic
public import Papers.arxiv_2108_09514.NeumannToPoincare

import Papers.arxiv_2108_09514.PLaplacianContinuity

/-!
# Nonlinear Neumann Operators `\Gamma_f` and `\mathcal{T}` (`Section \ref{section:PC->N}`)

Formalizes Section 4 (`main.tex:1352–1618`) of Cruz-Uribe, Penrod, and Rodney
(`arXiv:2108.09514v1`) on `\tilde{H}_Q^{1, p(\cdot)}(v; E)` (`MeanZeroDegenerateSobolev`):
* `neumannRHSFunctional`, `abs_neumannRHSFunctional_apply_le_fn`, `norm_neumannRHSFunctional_le`:
  bounded linear functional `\Gamma_f` (`Definition \ref{Gamma}`, `\eqref{eqn:gamma-bdd}`).
* `neumannOperatorT`, `neumannOperatorT_apply_eq_quadratic`, `neumannOperatorT_self`,
  `isWeakSolution_iff_neumannOperatorT_eq`: nonlinear operator `\mathcal{T}`
  (`Definition \ref{oper-T}`) and weak-solution characterization (`main.tex:1372–1374`).
* `abs_neumannOperatorT_apply_le`, `norm_neumannOperatorT_le`, `abs_neumannOperatorT_apply_le_four`,
  `isBoundedOperator_neumannOperatorT`, `isMonotone_neumannOperatorT`,
  `isHemicontinuous_neumannOperatorT`: boundedness, monotonicity, and hemicontinuity of
  `\mathcal{T}` (`main.tex:1422–1618`).

## Source correspondence
* `main.tex` (`arXiv:2108.09514v1`), Section 4, lines 1352–1618.

## Formalization Notes
None.
-/

public section

open MeasureTheory Set Filter ENNReal MeasureTheory.VariableLebesgue
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2108_09514

section NeumannOperators

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
  {E : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} [hp : Fact (IsDomExponent E p)]

omit hp in
private lemma abs_integral_le_abs {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (F : EuclideanSpace ℝ (Fin n) → ℝ) : |∫ x, F x ∂μ| ≤ ∫ x, |F x| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F

omit hp in
private lemma ae_one_lt_p_toReal' (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    ∀ᵐ x ∂(volume.restrict E), 1 < (p x).toReal := by
  filter_upwards [ae_lt_of_lt_essInf hinf, ae_lt_of_essSup_lt hsup] with x hx1 hx2
  simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hx2.ne).mpr hx1

omit hp in
private lemma domEssInf_bounds_of_ne_zero (hE0 : volume E ≠ 0)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    1 < (domEssInf p E).toReal ∧ (domEssInf p E).toReal ≤ (domEssSup p E).toReal ∧
      domEssInf p E < ⊤ := by
  have : NeZero (volume.restrict E) :=
    ⟨fun h0 ↦ hE0 (by rw [← Measure.restrict_apply_univ, h0]; rfl)⟩
  have hle : domEssInf p E ≤ domEssSup p E := ((ae_essInf_le (f := p)).mp
    ((ENNReal.ae_le_essSup p).mono fun _ h2 h1 ↦ h1.trans h2)).exists.choose_spec
  have hfin : domEssInf p E < ⊤ := hle.trans_lt hsup
  exact ⟨by simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfin.ne).mpr hinf,
    ENNReal.toReal_mono hsup.ne hle, hfin⟩

private lemma domLpNorm_rpow_sub_one_le_of_ne_zero (hE0 : volume E ≠ 0)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_meas : AEStronglyMeasurable F (volume.restrict E)) (hF_fin : domLpNorm p E F < ⊤) :
    (domLpNorm (ennConj ∘ p) E (fun x ↦ |F x| ^ ((p x).toReal - 1))).toReal ≤
      (domLpNorm p E F).toReal ^ ((if domLpNorm p E F < 1 then (domEssInf p E).toReal
        else (domEssSup p E).toReal) - 1) := by
  obtain ⟨hp_min1, _, hfin⟩ := domEssInf_bounds_of_ne_zero hE0 hinf hsup
  exact domLpNorm_rpow_sub_one_le hp.out hp_min1
    (ENNReal.ofReal_toReal hfin.ne).le (ENNReal.ofReal_toReal hsup.ne).ge hF_meas hF_fin

omit hp in
private lemma abs_rhs_integrand_eq_ae' (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (f w : WeightedVarLp p v E) :
    (fun x ↦ |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)|)
      =ᵐ[volume.restrict E] fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1) * |w.toVarLp x| := by
  filter_upwards [ae_one_lt_p_toReal' hinf hsup, hv_nonneg, f.mul_weight_ae_eq,
    w.mul_weight_ae_eq] with x hp1 hvx hfv hwv
  have hf_pow : |f x| ^ ((p x).toReal - 2) * |f x| = |f x| ^ ((p x).toReal - 1) := by
    rcases eq_or_ne (f x) 0 with hf0 | hfne
    · change f.toFun x = 0 at hf0
      rw [hf0, abs_zero, mul_zero, Real.zero_rpow (sub_pos.mpr hp1).ne']
    · rw [← Real.rpow_add_one (abs_pos.mpr hfne).ne' ((p x).toReal - 2)]; ring_nf
  have hv_pow : v x ^ ((p x).toReal - 1) * v x = v x ^ (p x).toReal := by
    rcases eq_or_lt_of_le hvx with hv0 | hvpos
    · simp [← hv0, Real.zero_rpow (zero_lt_one.trans hp1).ne']
    · rw [← Real.rpow_add_one hvpos.ne' ((p x).toReal - 1)]; ring_nf
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg hvx _), mul_assoc (|f x| ^ _), ← mul_assoc _ _ |w x|,
    hf_pow, ← hv_pow, ← hfv, ← hwv, abs_mul, abs_mul, abs_of_nonneg hvx,
    Real.mul_rpow (abs_nonneg _) hvx]
  ring

private lemma memDomVarLp_rpow_sub_one_weighted'
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E) :
    MemDomVarLp (ennConj ∘ p) E (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1)) :=
  (memDomVarLp_rpow_sub_one_iff hp.out hinf hsup f.toVarLp.aestronglyMeasurable).mpr
    ⟨f.toVarLp.aestronglyMeasurable, VarLp.domLpNorm_lt_top f.toVarLp⟩

omit hp in
private lemma memDomVarLp_abs_toVarLp' (f : WeightedVarLp p v E) :
    MemDomVarLp p E (fun x ↦ |f.toVarLp x|) :=
  ⟨f.toVarLp.aestronglyMeasurable.norm,
    by simpa only [domLpNorm_def, abs_abs] using VarLp.domLpNorm_lt_top f.toVarLp⟩

private lemma integrable_rhs_weighted (hv : MemDomVarLp p E v)
    (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (f w : WeightedVarLp p v E) :
    Integrable (fun x ↦ |f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)
      (volume.restrict E) := by
  have hf_meas := f.aestronglyMeasurable hv.1
  have hw_meas := w.aestronglyMeasurable hv.1
  have hp_meas := hp.out.1.ennreal_toReal
  refine ⟨((((hf_meas.norm.aemeasurable.pow (hp_meas.sub aemeasurable_const)).mul
    hf_meas.aemeasurable).mul hw_meas.aemeasurable).mul
      (hv.1.aemeasurable.pow hp_meas)).aestronglyMeasurable, ?_⟩
  have hae : (fun x ↦ ‖|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal‖ₑ)
      =ᵐ[volume.restrict E] fun x ↦ ‖|w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1)‖ₑ :=
    (abs_rhs_integrand_eq_ae' hv_nonneg hinf hsup f w).mono fun _ hx ↦ by
      dsimp only at hx ⊢
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, hx,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)), mul_comm]
  rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae]
  exact hasFiniteIntegral_iff_eNorm.mp (integrable_mul_of_memDomVarLp hp.out
    (memDomVarLp_abs_toVarLp' w)
    (memDomVarLp_rpow_sub_one_weighted' hinf hsup f)).hasFiniteIntegral

private lemma abs_integral_rhs_weighted_le (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (f w : WeightedVarLp p v E) :
    |∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal| ≤
      4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal * ‖w‖ := by
  have hholder := abs_integral_mul_le_domLpNorm hp.out
    (memDomVarLp_abs_toVarLp' w) (memDomVarLp_rpow_sub_one_weighted' hinf hsup f)
  have hnorm_w : (domLpNorm p E (fun x ↦ |w.toVarLp x|)).toReal = ‖w‖ := by
    have h1 : domLpNorm p E (fun x ↦ |w.toVarLp x|) = domLpNorm p E w.toVarLp := by
      simp only [domLpNorm_def, abs_abs]
    rw [h1, ← VarLp.norm_def, WeightedVarLp.norm_def]
  have hint_eq : (∫ x in E, |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)|) =
      ∫ x in E, |w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1) :=
    integral_congr_ae ((abs_rhs_integrand_eq_ae' hv_nonneg hinf hsup f w).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx, mul_comm])
  have hnn : 0 ≤ ∫ x in E, |w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1) :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  exact (abs_integral_le_abs _).trans <| (hint_eq.trans (abs_of_nonneg hnn).symm).le.trans <|
    hholder.trans_eq (by rw [hnorm_w]; ring)

/-- **Right-hand side functional `\Gamma_f`** (`Definition \ref{Gamma}`, `main.tex:1352–1418`). -/
noncomputable def neumannRHSFunctional (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E) :
    StrongDual ℝ (MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        - ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal
      map_add' := fun w₁ w₂ ↦ by
        rw [integral_congr_ae (g := fun x ↦
            |f x| ^ ((p x).toReal - 2) * f x * w₁.1.fn x * v x ^ (p x).toReal +
              |f x| ^ ((p x).toReal - 2) * f x * w₂.1.fn x * v x ^ (p x).toReal)
          ((VarLp.coeFn_add w₁.1.fn.toVarLp w₂.1.fn.toVarLp).mono fun x hx ↦ by
            have hfn : (w₁ + w₂).1.fn x = w₁.1.fn x + w₂.1.fn x := by
              change ((w₁.1.fn.toVarLp + w₂.1.fn.toVarLp : VarLp p E) x) / v x =
                w₁.1.fn.toVarLp x / v x + w₂.1.fn.toVarLp x / v x
              rw [hx, Pi.add_apply, add_div]
            dsimp only; rw [hfn]; ring),
          integral_add (integrable_rhs_weighted hv hv_nonneg hinf hsup f w₁.1.fn)
            (integrable_rhs_weighted hv hv_nonneg hinf hsup f w₂.1.fn)]; ring
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae (g := fun x ↦
            c * (|f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal))
          ((VarLp.coeFn_smul c w.1.fn.toVarLp).mono fun x hx ↦ by
            have hfn : (c • w).1.fn x = c * w.1.fn x := by
              change ((c • w.1.fn.toVarLp : VarLp p E) x) / v x = c * (w.1.fn.toVarLp x / v x)
              rw [hx, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
            dsimp only; rw [hfn]; ring), integral_const_mul]; ring }
    (4 * (domLpNorm (ennConj ∘ p) E (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal)
    fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs, abs_neg]
      exact (abs_integral_rhs_weighted_le hv_nonneg hinf hsup f w.1.fn).trans
        (mul_le_mul_of_nonneg_left w.1.norm_fn_le (by positivity))

/-- Function-level unfolding of `neumannRHSFunctional`. -/
theorem neumannRHSFunctional_def
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)) (hinf : 1 < domEssInf p E)
    (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E) :
    ⇑(neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f) = fun w ↦
      - ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal := by rfl

/-- Evaluation of `\Gamma_f` (`Definition \ref{Gamma}`, `main.tex:1352–1358`). -/
@[simp]
theorem neumannRHSFunctional_apply
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)) (hinf : 1 < domEssInf p E)
    (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E)
    (w : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f w =
      - ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal := by rfl

/-- Weighted `L^{p(\cdot)}(v; E)` boundedness inequality `\eqref{eqn:gamma-bdd}`
(`main.tex:1397`) for `\Gamma_f`. -/
theorem abs_neumannRHSFunctional_apply_le_fn
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)) (hinf : 1 < domEssInf p E)
    (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E)
    (w : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    |neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f w| ≤
      4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal * ‖w.1.fn‖ := by
  rw [neumannRHSFunctional_apply, abs_neg]
  exact abs_integral_rhs_weighted_le hv_nonneg hinf hsup f w.1.fn

/-- Operator norm bound for `\Gamma_f` (`main.tex:1378–1418`). -/
theorem norm_neumannRHSFunctional_le
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)) (hinf : 1 < domEssInf p E)
    (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E) :
    ‖neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f‖ ≤
      4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma memDomVarLp_rpow_sub_one_grad'
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (g : MatrixWeightedVarLp p Q E) :
    MemDomVarLp (ennConj ∘ p) E (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1)) := by
  simpa only [abs_norm] using (memDomVarLp_rpow_sub_one_iff hp.out hinf hsup
    g.toSqrtAEEqFun.aestronglyMeasurable.norm).mpr
      ⟨g.toSqrtAEEqFun.aestronglyMeasurable.norm, g.domLpNorm_lt_top⟩

omit hp in
private lemma memDomVarLp_norm_grad' (g : MatrixWeightedVarLp p Q E) :
    MemDomVarLp p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) :=
  ⟨g.toSqrtAEEqFun.aestronglyMeasurable.norm, g.domLpNorm_lt_top⟩

private lemma integrable_lhs_grad (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (g h : MatrixWeightedVarLp p Q E) :
    Integrable (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
      h.toSqrtAEEqFun x⟫_ℝ) (volume.restrict E) := by
  have hg_meas := g.toSqrtAEEqFun.aestronglyMeasurable
  have hh_meas := h.toSqrtAEEqFun.aestronglyMeasurable
  have h_inner : AEStronglyMeasurable
      (fun x ↦ ⟪g.toSqrtAEEqFun x, h.toSqrtAEEqFun x⟫_ℝ) (volume.restrict E) :=
    continuous_inner.comp_aestronglyMeasurable (hg_meas.prodMk hh_meas)
  have h_aem : AEStronglyMeasurable
      (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
        h.toSqrtAEEqFun x⟫_ℝ) (volume.restrict E) := by
    have heq : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
        h.toSqrtAEEqFun x⟫_ℝ) = fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 2) *
          ⟪g.toSqrtAEEqFun x, h.toSqrtAEEqFun x⟫_ℝ := by
      ext x; rw [TauCeti.PDE.pLaplaceVec_def, real_inner_smul_left]
    rw [heq]
    exact ((hg_meas.norm.aemeasurable.pow (hp.out.1.ennreal_toReal.sub aemeasurable_const)).mul
      h_inner.aemeasurable).aestronglyMeasurable
  refine ⟨h_aem, (lintegral_mono_ae ?_).trans_lt (integrable_mul_of_memDomVarLp hp.out
    (memDomVarLp_norm_grad' h) (memDomVarLp_rpow_sub_one_grad' hinf hsup g)).hasFiniteIntegral⟩
  filter_upwards [ae_one_lt_p_toReal' hinf hsup] with x hp1
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  have hcs := abs_real_inner_le_norm
    (TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x)) (h.toSqrtAEEqFun x)
  rw [TauCeti.PDE.norm_pLaplaceVec hp1, mul_comm] at hcs
  exact ENNReal.ofReal_le_ofReal (hcs.trans (le_abs_self _))

private lemma abs_integral_lhs_grad_le (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (g h : MatrixWeightedVarLp p Q E) :
    |∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
      h.toSqrtAEEqFun x⟫_ℝ| ≤ 4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal * ‖h‖ := by
  have hint := integrable_lhs_grad hinf hsup g h
  have hint_maj := integrable_mul_of_memDomVarLp hp.out
    (memDomVarLp_norm_grad' h) (memDomVarLp_rpow_sub_one_grad' hinf hsup g)
  have hholder := abs_integral_mul_le_domLpNorm hp.out
    (memDomVarLp_norm_grad' h) (memDomVarLp_rpow_sub_one_grad' hinf hsup g)
  have h_pt : (fun x ↦ |⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
      h.toSqrtAEEqFun x⟫_ℝ|) ≤ᵐ[volume.restrict E]
      fun x ↦ ‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) :=
    (ae_one_lt_p_toReal' hinf hsup).mono fun x hp1 ↦ by
      have hcs := abs_real_inner_le_norm
        (TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x)) (h.toSqrtAEEqFun x)
      rwa [TauCeti.PDE.norm_pLaplaceVec hp1, mul_comm] at hcs
  have hnn : 0 ≤ ∫ x in E, ‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  exact (abs_integral_le_abs _).trans <| (integral_mono_ae hint.norm hint_maj h_pt).trans <|
    (abs_of_nonneg hnn).symm.le.trans <| hholder.trans_eq (by rw [← h.norm_def]; ring)

/-- **Nonlinear degenerate `p(\cdot)`-Laplace operator `\mathcal{T}`**
(`Definition \ref{oper-T}`, `main.tex:1365–1370`). -/
noncomputable def neumannOperatorT (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    StrongDual ℝ (MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal
        (u.1.grad.toSqrtAEEqFun x), w.1.grad.toSqrtAEEqFun x⟫_ℝ
      map_add' := fun w₁ w₂ ↦ by
        rw [integral_congr_ae (g := fun x ↦
            ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
              w₁.1.grad.toSqrtAEEqFun x⟫_ℝ +
            ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
              w₂.1.grad.toSqrtAEEqFun x⟫_ℝ)
          ((AEEqFun.coeFn_add w₁.1.grad.toSqrtAEEqFun w₂.1.grad.toSqrtAEEqFun).mono fun x hx ↦ by
            change ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
              (w₁.1.grad.toSqrtAEEqFun + w₂.1.grad.toSqrtAEEqFun) x⟫_ℝ = _
            rw [hx, Pi.add_apply, inner_add_right]),
          integral_add (integrable_lhs_grad hinf hsup u.1.grad w₁.1.grad)
            (integrable_lhs_grad hinf hsup u.1.grad w₂.1.grad)]
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae (g := fun x ↦ c *
            ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
              w.1.grad.toSqrtAEEqFun x⟫_ℝ)
          ((AEEqFun.coeFn_smul c w.1.grad.toSqrtAEEqFun).mono fun x hx ↦ by
            change ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
              (c • w.1.grad.toSqrtAEEqFun) x⟫_ℝ = _
            rw [hx, Pi.smul_apply, real_inner_smul_right]), integral_const_mul] }
    (4 * (domLpNorm (ennConj ∘ p) E
      (fun x ↦ ‖u.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal)
    fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
      exact (abs_integral_lhs_grad_le hinf hsup u.1.grad w.1.grad).trans
        (mul_le_mul_of_nonneg_left w.1.norm_grad_le (by positivity))

/-- Function-level unfolding of `neumannOperatorT u`. -/
theorem neumannOperatorT_def (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    ⇑(neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u) = fun w ↦ ∫ x in E,
      ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
        w.1.grad.toSqrtAEEqFun x⟫_ℝ := by rfl

/-- Evaluation of `\mathcal{T}(u)` (`Definition \ref{oper-T}`, `main.tex:1365–1370`). -/
@[simp]
theorem neumannOperatorT_apply (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (u w : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u w =
      ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
        w.1.grad.toSqrtAEEqFun x⟫_ℝ := by rfl

/-- Quadratic-form representation of `\langle \mathcal{T}(u), w \rangle` matching
`Definition \ref{oper-T}` (`main.tex:1368`). -/
theorem neumannOperatorT_apply_eq_quadratic (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (u w : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u w =
      ∫ x in E, ‖(CFC.sqrt (Q x)).toEuclideanLin (u.1.grad x)‖ ^ ((p x).toReal - 2) *
        ⟪w.1.grad x, (Q x).toEuclideanLin (u.1.grad x)⟫_ℝ := by
  rw [neumannOperatorT_apply]; refine integral_congr_ae ?_
  filter_upwards [hQ_psd, u.1.grad.cfc_sqrt_coeFn_ae hQ_psd,
    w.1.grad.cfc_sqrt_coeFn_ae hQ_psd] with x hQx hu hw
  rw [← hu, ← hw, inner_pLaplaceVec_cfc_sqrt_eq_quadratic hQx]

/-- Diagonal evaluation `\langle \mathcal{T}(u), u \rangle = \int_E |\sqrt{Q} g|^{p(x)}\,dx`. -/
theorem neumannOperatorT_self (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u u =
      ∫ x in E, ‖u.1.grad.toSqrtAEEqFun x‖ ^ (p x).toReal := by
  rw [neumannOperatorT_apply]
  exact integral_congr_ae ((ae_one_lt_p_toReal' hinf hsup).mono fun _ hp1 ↦
    TauCeti.PDE.inner_pLaplaceVec_self hp1 _)

/-- **Operator characterization of weak solutions** (`main.tex:1372–1374`):
`u ∈ \tilde{H}_Q^{1, p(\cdot)}(v; E)` is a weak solution of `\eqref{nprob}` with datum `f`
if and only if `\mathcal{T}(u) = \Gamma_f` in `(\tilde{H}_Q^{1, p(\cdot)}(v; E))^*`. -/
theorem isWeakSolution_iff_neumannOperatorT_eq (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) (f : WeightedVarLp p v E)
    (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    IsWeakSolution hEo hEb hQ_meas hQ_psd hv hγ f u ↔
      neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u =
        neumannRHSFunctional hEo hEb hQ_meas hQ_psd hv hv_nonneg hγ hinf hsup f := by
  refine ⟨fun hu ↦ ?_, fun hEq φ hφ hφ_avg ↦ ?_⟩
  · ext w; rw [neumannOperatorT_apply, neumannRHSFunctional_apply]
    exact isWeakSolution_eval_meanZero hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup hu w
  · let φEmb := DegenerateSobolev.ofC1 (p := p) hEo hEb hQ_meas hQ_psd hv hγ φ hφ
    have hfn_mem := memDomVarLp_c1_mul_weight hEo hEb hv hφ
    have hgrad_mem := memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hφ
    have hφ_mem : φEmb ∈ MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ := by
      rw [mem_meanZeroDegenerateSobolev_iff hEo hEb hQ_meas hQ_psd hv hγ hv_ne]
      have hfn_ae : (fun x ↦ φEmb.fn x * v x) =ᵐ[volume.restrict E] fun x ↦ φ x * v x := by
        rw [DegenerateSobolev.fn_ofC1]; exact WeightedVarLp.mul_weight_ofFun_ae φ hfn_mem
      rwa [integral_congr_ae hfn_ae]
    have hval := congrArg (fun L ↦ L ⟨φEmb, hφ_mem⟩) hEq
    simp only [neumannOperatorT_apply, neumannRHSFunctional_apply] at hval
    have hlhs : (∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
        φEmb.grad.toSqrtAEEqFun x⟫_ℝ) = ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal
          (u.1.grad.toSqrtAEEqFun x), (CFC.sqrt (Q x)).toEuclideanLin (gradient φ x)⟫_ℝ :=
      integral_congr_ae ((MatrixWeightedVarLp.toSqrtAEEqFun_ofFun (p := p) hQ_psd (gradient φ)
        hgrad_mem).mono fun _ hx ↦ by dsimp only; rw [DegenerateSobolev.grad_ofC1, hx])
    have hrhs : (∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * φEmb.fn x * v x ^ (p x).toReal) =
        ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * φ x * v x ^ (p x).toReal := by
      refine integral_congr_ae ?_
      filter_upwards [WeightedVarLp.mul_weight_ofFun_ae φ hfn_mem,
        ae_one_lt_p_toReal' hinf hsup] with x hφx hp1
      rw [DegenerateSobolev.fn_ofC1]
      rcases eq_or_ne (v x) 0 with hv0 | hvne
      · simp [hv0, Real.zero_rpow (zero_lt_one.trans hp1).ne']
      · rw [mul_right_cancel₀ hvne hφx]
    rwa [← hlhs, ← hrhs]

/-- Hölder boundedness estimate for `\langle \mathcal{T}(u), w \rangle` (`main.tex:1448–1451`). -/
theorem abs_neumannOperatorT_apply_le
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (u w : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    |neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u w| ≤
      4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ ‖u.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal * ‖w.1.grad‖ := by
  rw [neumannOperatorT_apply]; exact abs_integral_lhs_grad_le hinf hsup u.1.grad w.1.grad

/-- Operator norm bound for `\mathcal{T}(u)` in terms of `|\sqrt{Q} g|^{p(\cdot) - 1}`. -/
theorem norm_neumannOperatorT_le
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    ‖neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u‖ ≤
      4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ ‖u.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Unit-ball pairing bound `|\langle \mathcal{T}(u), w \rangle| ≤ 4` for `‖u‖ ≤ 1`, `‖w‖ ≤ 1`
(`main.tex:1438–1455`, with Hölder constant `K_{p(\cdot)} = 4`). -/
theorem abs_neumannOperatorT_apply_le_four (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    {u w : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ}
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u w| ≤ 4 := by
  by_cases hE0 : volume E = 0
  · rw [neumannOperatorT_apply, setIntegral_measure_zero _ hE0, abs_zero]; norm_num
  · obtain ⟨hp_min1, hp_le, _⟩ := domEssInf_bounds_of_ne_zero hE0 hinf hsup
    have hpow := domLpNorm_rpow_sub_one_le_of_ne_zero hE0 hinf hsup
      u.1.grad.toSqrtAEEqFun.aestronglyMeasurable.norm u.1.grad.domLpNorm_lt_top
    simp only [abs_norm] at hpow; rw [← u.1.grad.norm_def] at hpow
    have hu_grad : ‖u.1.grad‖ ≤ 1 := u.1.norm_grad_le.trans hu
    have hw_grad : ‖w.1.grad‖ ≤ 1 := w.1.norm_grad_le.trans hw
    have hb_gt1 : 1 < (if domLpNorm p E (fun x ↦ ‖u.1.grad.toSqrtAEEqFun x‖) < 1
        then (domEssInf p E).toReal else (domEssSup p E).toReal) := by
      split_ifs; exacts [hp_min1, hp_min1.trans_le hp_le]
    have hconj_le1 := hpow.trans (Real.rpow_le_one (norm_nonneg _) hu_grad (sub_pos.mpr hb_gt1).le)
    exact (abs_neumannOperatorT_apply_le hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u w).trans
      (by nlinarith [norm_nonneg w.1.grad])

/-- **Boundedness of `\mathcal{T}`** (`Lemma` at `main.tex:1422–1457`). -/
theorem isBoundedOperator_neumannOperatorT (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    MonotoneOperator.IsBoundedOperator
      (neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup) := by
  rw [MonotoneOperator.isBoundedOperator_iff_exists_norm_le]; intro r _
  by_cases hE0 : volume E = 0
  · refine ⟨0, le_rfl, fun u _ ↦ ?_⟩
    have hzero : neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u = 0 := by
      ext w; rw [neumannOperatorT_apply, zero_apply, setIntegral_measure_zero _ hE0]
    rw [hzero, norm_zero]
  · obtain ⟨hp_min1, hp_le, _⟩ := domEssInf_bounds_of_ne_zero hE0 hinf hsup
    set p_min : ℝ := (domEssInf p E).toReal
    set p_max : ℝ := (domEssSup p E).toReal
    set R : ℝ := max 1 r
    refine ⟨4 * R ^ (p_max - 1), by positivity, fun u hu ↦ ?_⟩
    have hpow := domLpNorm_rpow_sub_one_le_of_ne_zero hE0 hinf hsup
      u.1.grad.toSqrtAEEqFun.aestronglyMeasurable.norm u.1.grad.domLpNorm_lt_top
    simp only [abs_norm] at hpow; rw [← u.1.grad.norm_def] at hpow
    have hu_grad : ‖u.1.grad‖ ≤ R := (u.1.norm_grad_le.trans hu).trans (le_max_right 1 r)
    set b : ℝ := if domLpNorm p E (fun x ↦ ‖u.1.grad.toSqrtAEEqFun x‖) < 1 then p_min else p_max
    have hb_gt1 : 1 < b := by dsimp only [b]; split_ifs; exacts [hp_min1, hp_min1.trans_le hp_le]
    have hb_le_max : b ≤ p_max := by dsimp only [b]; split_ifs; exacts [hp_le, le_rfl]
    have hpow_R : ‖u.1.grad‖ ^ (b - 1) ≤ R ^ (p_max - 1) :=
      (Real.rpow_le_rpow (norm_nonneg _) hu_grad (sub_pos.mpr hb_gt1).le).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 r) (sub_le_sub_right hb_le_max 1))
    exact (norm_neumannOperatorT_le hEo hEb hQ_meas hQ_psd hv hγ hinf hsup u).trans
      (by linarith [hpow.trans hpow_R])

/-- **Monotonicity of `\mathcal{T}`** (`Lemma` at `main.tex:1459–1483`). -/
theorem isMonotone_neumannOperatorT (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    MonotoneOperator.IsMonotone (neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup) := by
  rw [MonotoneOperator.isMonotone_iff]; intro u w
  rw [sub_apply, neumannOperatorT_apply, neumannOperatorT_apply,
    ← integral_sub (integrable_lhs_grad hinf hsup u.1.grad (u - w).1.grad)
      (integrable_lhs_grad hinf hsup w.1.grad (u - w).1.grad)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_one_lt_p_toReal' hinf hsup,
    AEEqFun.coeFn_sub u.1.grad.toSqrtAEEqFun w.1.grad.toSqrtAEEqFun] with x hp1 hsub
  change 0 ≤ ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
      (u.1.grad.toSqrtAEEqFun - w.1.grad.toSqrtAEEqFun) x⟫_ℝ -
    ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (w.1.grad.toSqrtAEEqFun x),
      (u.1.grad.toSqrtAEEqFun - w.1.grad.toSqrtAEEqFun) x⟫_ℝ
  rw [hsub, Pi.sub_apply, ← inner_sub_left]
  exact TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hp1 _ _

omit hp in
private lemma memDomVarLp_of_lintegral_rpow_lt_top
    {r : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hr : IsDomExponent S r) (hr_fin : ∀ x, r x ≠ ⊤) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_meas : AEStronglyMeasurable F (volume.restrict S))
    (hF_int : ∫⁻ x in S, ENNReal.ofReal |F x| ^ (r x).toReal < ⊤) :
    MemDomVarLp r S F := by
  refine ⟨hF_meas, ?_⟩
  set I := ∫⁻ x in S, ENNReal.ofReal |F x| ^ (r x).toReal
  set η : ℝ := max 1 I.toReal
  have hη1 : 1 ≤ η := le_max_left 1 _
  have hη_pos : 0 < η := zero_lt_one.trans_le hη1
  have hη_inv_pos : 0 < η⁻¹ := inv_pos.mpr hη_pos
  have hInf : domInfSet r S = ∅ := by
    ext x; simp only [mem_domInfSet, mem_empty_iff_false, iff_false, not_and]
    exact fun _ ↦ hr_fin x
  have hFin : domFinSet r S = S := by
    ext x; simp only [mem_domFinSet, and_iff_left_iff_imp]; exact fun _ ↦ hr_fin x
  have hae_le : ∀ᵐ x ∂(volume.restrict S), ENNReal.ofReal |F x / η| ^ (r x).toReal ≤
      ENNReal.ofReal η⁻¹ * ENNReal.ofReal |F x| ^ (r x).toReal :=
    hr.2.mono fun x hrx1 ↦ by
      have hrx_real : 1 ≤ (r x).toReal := by
        simpa only [ENNReal.toReal_one] using
          (ENNReal.toReal_le_toReal ENNReal.one_ne_top (hr_fin x)).mpr hrx1
      have hrx0 : 0 ≤ (r x).toReal := zero_le_one.trans hrx_real
      have hpow_inv : ENNReal.ofReal (η⁻¹ ^ (r x).toReal) ≤ ENNReal.ofReal η⁻¹ := by
        have hle :=
          Real.rpow_le_rpow_of_exponent_ge hη_inv_pos (inv_le_one_of_one_le₀ hη1) hrx_real
        rw [Real.rpow_one] at hle; exact ENNReal.ofReal_le_ofReal hle
      rw [abs_div, abs_of_pos hη_pos, div_eq_inv_mul, ENNReal.ofReal_mul hη_inv_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hrx0, ENNReal.ofReal_rpow_of_nonneg hη_inv_pos.le hrx0]
      gcongr
  have hmod_le : domModular r S (fun x ↦ F x / η) ≤ 1 := by
    rw [domModular_def, domModularENNReal_def, hFin, hInf, Measure.restrict_empty,
      essSup_measure_zero, bot_eq_zero', add_zero]
    have hF_pow_meas : AEMeasurable (fun x ↦ ENNReal.ofReal |F x| ^ (r x).toReal)
        (volume.restrict S) := (ENNReal.measurable_ofReal.comp_aemeasurable
          hF_meas.norm.aemeasurable).pow hr.1.ennreal_toReal
    calc ∫⁻ x in S, ENNReal.ofReal |F x / η| ^ (r x).toReal
        ≤ ENNReal.ofReal η⁻¹ * I :=
          (lintegral_mono_ae hae_le).trans_eq (lintegral_const_mul'' _ hF_pow_meas)
      _ ≤ ENNReal.ofReal η⁻¹ * ENNReal.ofReal η := by
          gcongr; rw [← ENNReal.ofReal_toReal hF_int.ne]
          exact ENNReal.ofReal_le_ofReal (le_max_right 1 _)
      _ = 1 := by
          rw [← ENNReal.ofReal_mul hη_inv_pos.le, inv_mul_cancel₀ hη_pos.ne', ENNReal.ofReal_one]
  exact (domLpNorm_le_of_domModular_le_one hη_pos hmod_le).trans_lt ENNReal.ofReal_lt_top

private lemma lintegral_subset_rpow_lt_top_of_memDomVarLp
    (hsup : domEssSup p E < ⊤) {S : Set (EuclideanSpace ℝ (Fin n))} (hSE : S ⊆ E)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : MemDomVarLp p E F) :
    ∫⁻ x in S, ENNReal.ofReal |F x| ^ (p x).toReal < ⊤ := by
  have hfin_eq : volume.restrict (domFinSet p E) = volume.restrict E := by
    have h1 := restrict_domFinSet_add_restrict_domInfSet hp.out.1
    rwa [restrict_domInfSet_eq_zero_of_domEssSup_lt_top hp.out.1 hsup, add_zero] at h1
  have hmod := domModular_div_lt_top_of_domEssSup_lt_top hp.out hsup hF.1 hF.2 one_pos
  have hdiv1 : (fun x ↦ F x / (1 : ℝ)) = F := by ext x; simp
  rw [hdiv1] at hmod
  exact ((lintegral_mono' (Measure.restrict_mono hSE le_rfl) le_rfl).trans_eq
    (by rw [hfin_eq])).trans_lt (le_self_add.trans_lt hmod)

private lemma measure_restrict_eplus_add_eminus :
    let p_mk := hp.out.1.mk p
    volume.restrict (E ∩ {x | 2 < (p_mk x).toReal}) +
      volume.restrict (E \ (E ∩ {x | 2 < (p_mk x).toReal})) = volume.restrict E := by
  intro p_mk
  have hS : MeasurableSet {x | 2 < (p_mk x).toReal} :=
    measurableSet_Ioi.preimage hp.out.1.measurable_mk.ennreal_toReal
  have h1 : (volume.restrict E).restrict {x | 2 < (p_mk x).toReal} =
      volume.restrict (E ∩ {x | 2 < (p_mk x).toReal}) := by
    rw [Measure.restrict_restrict hS, Set.inter_comm]
  have h2 : (volume.restrict E).restrict {x | 2 < (p_mk x).toReal}ᶜ =
      volume.restrict (E \ (E ∩ {x | 2 < (p_mk x).toReal})) := by
    rw [Measure.restrict_restrict hS.compl]
    congr 1; ext x; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
  rw [← h1, ← h2, Measure.restrict_add_restrict_compl hS]

private lemma integrable_superquadratic_majorant (hEo : IsOpen E) (hsup : domEssSup p E < ⊤)
    {ξ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ : MemDomVarLp p E (fun x ↦ ‖ξ x‖)) (hη : MemDomVarLp p E (fun x ↦ ‖η x‖)) (y : ℝ) :
    let p_mk := hp.out.1.mk p
    let E_plus := E ∩ {x | 2 < (p_mk x).toReal}
    let M := fun x ↦ 2 * (‖ξ x‖ + (|y| + 1) * ‖η x‖)
    Integrable (fun x ↦ ‖η x‖ ^ 2 * M x ^ ((p x).toReal - 2)) (volume.restrict E_plus) := by
  intro p_mk E_plus M
  have hp_mk_meas : Measurable p_mk := hp.out.1.measurable_mk
  have hE_plus_meas : MeasurableSet E_plus :=
    hEo.measurableSet.inter (measurableSet_Ioi.preimage hp_mk_meas.ennreal_toReal)
  have hμ_plus : volume.restrict E_plus ≤ volume.restrict E :=
    Measure.restrict_mono Set.inter_subset_left le_rfl
  have hM_mem : MemDomVarLp p E M := by
    have hsm1 : MemDomVarLp p E (fun x ↦ (|y| + 1) * ‖η x‖) :=
      ⟨hη.1.const_mul _, (domLpNorm_smul hp.out (|y| + 1) (fun x ↦ ‖η x‖)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hη.2)⟩
    have hadd : MemDomVarLp p E (fun x ↦ ‖ξ x‖ + (|y| + 1) * ‖η x‖) :=
      ⟨hξ.1.add hsm1.1, (domLpNorm_add_le hp.out hξ.1 hsm1.1).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hξ.2, hsm1.2⟩)⟩
    exact ⟨hadd.1.const_mul 2,
      (domLpNorm_smul hp.out 2 (fun x ↦ ‖ξ x‖ + (|y| + 1) * ‖η x‖)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hadd.2)⟩
  let q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ if 2 < (p_mk x).toReal then ENNReal.ofReal ((p_mk x).toReal / 2) else 2
  have hq_meas : Measurable q :=
    Measurable.ite (measurableSet_Ioi.preimage hp_mk_meas.ennreal_toReal)
      (ENNReal.measurable_ofReal.comp (hp_mk_meas.ennreal_toReal.div_const 2)) measurable_const
  have hq_gt1 : ∀ x, 1 < q x := fun x ↦ by
    dsimp only [q]; split_ifs with hx
    · exact ENNReal.one_lt_ofReal.mpr (by linarith)
    · exact ENNReal.one_lt_two
  have hq_lt_top : ∀ x, q x < ⊤ := fun x ↦ by
    dsimp only [q]; split_ifs <;> [exact ENNReal.ofReal_lt_top; exact ENNReal.ofNat_lt_top]
  have hq_exp : IsDomExponent E_plus q :=
    ⟨hq_meas.aemeasurable, ae_of_all _ fun x ↦ (hq_gt1 x).le⟩
  have hp_ae_plus : p =ᵐ[volume.restrict E_plus] p_mk :=
    hp.out.1.ae_eq_mk.filter_mono (ae_mono hμ_plus)
  have hf₁_ae : (fun x ↦ ENNReal.ofReal |‖η x‖ ^ 2| ^ (q x).toReal) =ᵐ[volume.restrict E_plus]
      fun x ↦ ENNReal.ofReal |‖η x‖| ^ (p x).toReal := by
    filter_upwards [ae_restrict_mem hE_plus_meas, hp_ae_plus] with x hx hpx
    have hx2 : 2 < (p_mk x).toReal := hx.2
    have hqx : (q x).toReal = (p x).toReal / 2 := by
      simp only [q, hx2, ↓reduceIte, ENNReal.toReal_ofReal (by linarith : 0 ≤ (p_mk x).toReal / 2),
        hpx]
    rw [hqx, abs_of_nonneg (sq_nonneg _), abs_norm,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
    congr 1; rw [← Real.rpow_natCast ‖η x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hf₁_mem : MemDomVarLp q E_plus (fun x ↦ ‖η x‖ ^ 2) :=
    memDomVarLp_of_lintegral_rpow_lt_top hq_exp (fun x ↦ (hq_lt_top x).ne)
      ((hη.1.mono_measure hμ_plus).pow 2) ((lintegral_congr_ae hf₁_ae).trans_lt
        (lintegral_subset_rpow_lt_top_of_memDomVarLp hsup Set.inter_subset_left hη))
  have hf₂_meas : AEStronglyMeasurable (fun x ↦ M x ^ ((p x).toReal - 2))
      (volume.restrict E_plus) :=
    ((hM_mem.1.mono_measure hμ_plus).aemeasurable.pow
      ((hp.out.1.mono_measure hμ_plus).ennreal_toReal.sub aemeasurable_const)).aestronglyMeasurable
  have hf₂_ae : (fun x ↦ ENNReal.ofReal |M x ^ ((p x).toReal - 2)| ^ ((ennConj ∘ q) x).toReal)
      =ᵐ[volume.restrict E_plus] fun x ↦ ENNReal.ofReal |M x| ^ (p x).toReal := by
    filter_upwards [ae_restrict_mem hE_plus_meas, hp_ae_plus] with x hx hpx
    have hx2 : 2 < (p_mk x).toReal := hx.2
    have hpx2 : 2 < (p x).toReal := by rwa [hpx]
    have hM_nn : 0 ≤ M x := by dsimp only [M]; positivity
    have hqx : (q x).toReal = (p x).toReal / 2 := by
      simp only [q, hx2, ↓reduceIte, ENNReal.toReal_ofReal (by linarith : 0 ≤ (p_mk x).toReal / 2),
        hpx]
    have hq'x : ((ennConj ∘ q) x).toReal = (p x).toReal / ((p x).toReal - 2) := by
      rw [Function.comp_apply, toReal_ennConj (hq_gt1 x) (hq_lt_top x), hqx]
      have : (p x).toReal - 2 ≠ 0 := (sub_pos.mpr hpx2).ne'; field_simp
    rw [hq'x, abs_of_nonneg (Real.rpow_nonneg hM_nn _), abs_of_nonneg hM_nn,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM_nn _) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hM_nn ENNReal.toReal_nonneg]
    congr 1; rw [← Real.rpow_mul hM_nn, mul_div_cancel₀ _ (sub_pos.mpr hpx2).ne']
  have hf₂_mem : MemDomVarLp (ennConj ∘ q) E_plus (fun x ↦ M x ^ ((p x).toReal - 2)) :=
    memDomVarLp_of_lintegral_rpow_lt_top hq_exp.ennConj
      (fun x ↦ (ennConj_lt_top_iff.mpr (hq_gt1 x)).ne) hf₂_meas
      ((lintegral_congr_ae hf₂_ae).trans_lt
        (lintegral_subset_rpow_lt_top_of_memDomVarLp hsup Set.inter_subset_left hM_mem))
  exact integrable_mul_of_memDomVarLp hq_exp hf₁_mem hf₂_mem

/-- **Hemicontinuity of `\mathcal{T}`** (`Lemma` at `main.tex:1485–1618`). -/
theorem isHemicontinuous_neumannOperatorT
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E) (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    MonotoneOperator.IsHemicontinuous
      (neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup) := by
  rw [MonotoneOperator.isHemicontinuous_iff]; intro u w; rw [continuous_iff_continuousAt]; intro y
  by_cases hE0 : volume E = 0
  · have hzero : (fun z : ℝ ↦ neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup
        (u + z • w) w) = fun _ ↦ 0 := by
      ext z; rw [neumannOperatorT_apply, setIntegral_measure_zero _ hE0]
    rw [hzero]; exact continuousAt_const
  · obtain ⟨hp_min1, _, _⟩ := domEssInf_bounds_of_ne_zero hE0 hinf hsup
    set p_min : ℝ := (domEssInf p E).toReal; set p_max : ℝ := (domEssSup p E).toReal
    let ξ := u.1.grad.toSqrtAEEqFun; let η := w.1.grad.toSqrtAEEqFun
    let r : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z x ↦ ξ x + z • η x
    let s := r y
    let D : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun z x ↦
      ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (r z x) -
        TauCeti.PDE.pLaplaceVec (p x).toReal (s x), η x⟫_ℝ
    have hnorm_rs : ∀ z x, ‖r z x - s x‖ = |z - y| * ‖η x‖ := fun z x ↦ by
      have hsub_rs : r z x - s x = (z - y) • η x := by dsimp only [r, s]; rw [sub_smul]; abel
      rw [hsub_rs, norm_smul, Real.norm_eq_abs]
    have hr_ae : ∀ z : ℝ, ((u + z • w).1.grad.toSqrtAEEqFun :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict E] r z :=
      fun z ↦ (AEEqFun.coeFn_add ξ (z • η)).mp ((AEEqFun.coeFn_smul z η).mono fun x hsm hadd ↦ by
        change (ξ + z • η) x = ξ x + z • η x; rw [hadd, Pi.add_apply, hsm, Pi.smul_apply])
    have hT_eq : ∀ z : ℝ, neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup (u + z • w) w =
        ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (r z x), η x⟫_ℝ := fun z ↦ by
      rw [neumannOperatorT_apply]
      exact integral_congr_ae ((hr_ae z).mono fun _ hx ↦ by dsimp only; rw [hx])
    have hr_int : ∀ z : ℝ, Integrable (fun x ↦
        ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (r z x), η x⟫_ℝ) (volume.restrict E) := fun z ↦
      (integrable_lhs_grad hinf hsup (u + z • w).1.grad w.1.grad).congr
        ((hr_ae z).mono fun _ hx ↦ by dsimp only; rw [hx])
    have hD_int : ∀ z : ℝ, Integrable (D z) (volume.restrict E) := fun z ↦
      ((hr_int z).sub (hr_int y)).congr (ae_of_all _ fun x ↦ by
        dsimp only [D, s, Pi.sub_apply]; rw [← inner_sub_left])
    have hdiff_eq : ∀ z : ℝ, neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup (u + z • w) w -
        neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup (u + y • w) w = ∫ x in E, D z x :=
      fun z ↦ by
        rw [hT_eq z, hT_eq y, ← integral_sub (hr_int z) (hr_int y)]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ (inner_sub_left _ _ _).symm)
    let p_mk := hp.out.1.mk p; have hp_ae_mk : p =ᵐ[volume.restrict E] p_mk := hp.out.1.ae_eq_mk
    let E_plus := E ∩ {x | 2 < (p_mk x).toReal}; let E_minus := E \ E_plus
    have hE_plus_meas : MeasurableSet E_plus :=
      hEo.measurableSet.inter (measurableSet_Ioi.preimage hp.out.1.measurable_mk.ennreal_toReal)
    have hE_minus_meas : MeasurableSet E_minus := hEo.measurableSet.diff hE_plus_meas
    have hμ_plus : volume.restrict E_plus ≤ volume.restrict E :=
      Measure.restrict_mono Set.inter_subset_left le_rfl
    have hμ_minus : volume.restrict E_minus ≤ volume.restrict E :=
      Measure.restrict_mono Set.sdiff_subset le_rfl
    let M := fun x ↦ 2 * (‖ξ x‖ + (|y| + 1) * ‖η x‖)
    let G := fun x ↦ ‖η x‖ ^ 2 * M x ^ ((p x).toReal - 2)
    have hG_int : Integrable G (volume.restrict E_plus) := integrable_superquadratic_majorant
      hEo hsup (memDomVarLp_norm_grad' u.1.grad) (memDomVarLp_norm_grad' w.1.grad) y
    have hplus_bd : ∀ z : ℝ, |z - y| ≤ 1 →
        |∫ x in E_plus, D z x| ≤ |z - y| * (p_max - 1) * ∫ x in E_plus, G x := by
      intro z hzy
      have hD_plus_int : Integrable (D z) (volume.restrict E_plus) :=
        (hD_int z).mono_measure hμ_plus
      have hae_pt : (fun x ↦ |D z x|) ≤ᵐ[volume.restrict E_plus]
          fun x ↦ |z - y| * (p_max - 1) * G x := by
        filter_upwards [ae_restrict_mem hE_plus_meas, hp_ae_mk.filter_mono (ae_mono hμ_plus),
          (ae_toReal_le_domEssSup hsup).filter_mono (ae_mono hμ_plus)] with x hx hpx hpsup
        have hpx2 : 2 ≤ (p x).toReal := by
          have : 2 < (p_mk x).toReal := hx.2; rw [hpx]; linarith
        have hz_abs : |z| ≤ |y| + 1 := by linarith [abs_sub_abs_le_abs_sub z y]
        have hr_le : ‖r z x‖ ≤ ‖ξ x‖ + (|y| + 1) * ‖η x‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)
        have hs_le : ‖s x‖ ≤ ‖ξ x‖ + (|y| + 1) * ‖η x‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr; linarith)
        have hsum_le_M : ‖r z x‖ + ‖s x‖ ≤ M x := by dsimp only [M]; linarith
        have hcs := abs_real_inner_le_norm
          (TauCeti.PDE.pLaplaceVec (p x).toReal (r z x) -
            TauCeti.PDE.pLaplaceVec (p x).toReal (s x)) (η x)
        have hlip := norm_pLaplaceVec_sub_le_of_two_le hpx2 (r z x) (s x)
        have hrpow_M := Real.rpow_le_rpow (by positivity) hsum_le_M (sub_nonneg.mpr hpx2)
        calc |D z x|
            ≤ (((p x).toReal - 1) * (‖r z x‖ + ‖s x‖) ^ ((p x).toReal - 2) *
                ‖r z x - s x‖) * ‖η x‖ :=
              hcs.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
          _ ≤ ((p_max - 1) * M x ^ ((p x).toReal - 2) * (|z - y| * ‖η x‖)) * ‖η x‖ := by
              rw [hnorm_rs]; gcongr; linarith
          _ = |z - y| * (p_max - 1) * G x := by dsimp only [G]; ring
      exact (abs_integral_le_abs _).trans <|
        (integral_mono_ae hD_plus_int.norm (hG_int.const_mul _) hae_pt).trans_eq
          (integral_const_mul _ _)
    have hminus_bd : ∀ z : ℝ, |z - y| * ‖w.1.grad‖ < 1 →
        |∫ x in E_minus, D z x| ≤
          16 * ‖w.1.grad‖ * (|z - y| * ‖w.1.grad‖) ^ (p_min - 1) := by
      intro z hzy_lt1
      have hD_minus_int : Integrable (D z) (volume.restrict E_minus) :=
        (hD_int z).mono_measure hμ_minus
      let scaledη : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |z - y| * ‖η x‖
      have habs_scaled : (fun x ↦ |scaledη x| ^ ((p x).toReal - 1)) =
          fun x ↦ scaledη x ^ ((p x).toReal - 1) := by
        ext x; rw [abs_of_nonneg (by dsimp only [scaledη]; positivity)]
      have hscaled_mem : MemDomVarLp p E scaledη :=
        ⟨(memDomVarLp_norm_grad' w.1.grad).1.const_mul _,
          (domLpNorm_smul hp.out (|z - y|) (fun x ↦ ‖η x‖)).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w.1.grad.domLpNorm_lt_top)⟩
      have hscaled_pow_mem :
          MemDomVarLp (ennConj ∘ p) E (fun x ↦ scaledη x ^ ((p x).toReal - 1)) := by
        simpa only [habs_scaled] using
          (memDomVarLp_rpow_sub_one_iff hp.out hinf hsup hscaled_mem.1).mpr hscaled_mem
      let K : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖η x‖ * scaledη x ^ ((p x).toReal - 1)
      have hK_int : Integrable K (volume.restrict E) :=
        integrable_mul_of_memDomVarLp hp.out (memDomVarLp_norm_grad' w.1.grad) hscaled_pow_mem
      have hae_pt : (fun x ↦ |D z x|) ≤ᵐ[volume.restrict E_minus] fun x ↦ 4 * K x := by
        filter_upwards [ae_restrict_mem hE_minus_meas, hp_ae_mk.filter_mono (ae_mono hμ_minus),
          (ae_one_lt_p_toReal' hinf hsup).filter_mono (ae_mono hμ_minus)] with x hx hpx hp1
        have hpx_le2 : (p x).toReal ≤ 2 := by
          have : ¬ 2 < (p_mk x).toReal := fun hgt ↦ hx.2 ⟨hx.1, hgt⟩
          have hle : (p_mk x).toReal ≤ 2 := not_lt.mp this
          rw [hpx]; exact hle
        have hcs := abs_real_inner_le_norm
          (TauCeti.PDE.pLaplaceVec (p x).toReal (r z x) -
            TauCeti.PDE.pLaplaceVec (p x).toReal (s x)) (η x)
        have hsubq := norm_pLaplaceVec_sub_le_of_le_two hp1 hpx_le2 (r z x) (s x)
        exact (hcs.trans (mul_le_mul_of_nonneg_right hsubq (norm_nonneg _))).trans_eq
          (by rw [hnorm_rs]; dsimp only [K, scaledη]; ring)
      have hK_E_nn : 0 ≤ ∫ x in E, K x :=
        integral_nonneg fun _ ↦ by dsimp only [K, scaledη]; positivity
      have hholder := abs_integral_mul_le_domLpNorm hp.out
        (memDomVarLp_norm_grad' w.1.grad) hscaled_pow_mem
      have hscaled_norm_enn : domLpNorm p E scaledη = ENNReal.ofReal (|z - y| * ‖w.1.grad‖) := by
        change domLpNorm p E (|z - y| • fun x ↦ ‖η x‖) = _
        rw [domLpNorm_smul hp.out (|z - y|), abs_abs, w.1.grad.domLpNorm_eq_ofReal_norm,
          ← ENNReal.ofReal_mul (abs_nonneg _)]
      have hscaled_lt1 : domLpNorm p E scaledη < 1 := by
        rw [hscaled_norm_enn, ENNReal.ofReal_lt_one]; exact hzy_lt1
      have hpow := domLpNorm_rpow_sub_one_le_of_ne_zero hE0 hinf hsup hscaled_mem.1 hscaled_mem.2
      rw [habs_scaled] at hpow; split_ifs at hpow
      rw [hscaled_norm_enn, ENNReal.toReal_ofReal (by positivity)] at hpow
      have hnorm_w : (domLpNorm p E (fun x ↦ ‖η x‖)).toReal = ‖w.1.grad‖ := rfl
      calc |∫ x in E_minus, D z x|
          ≤ ∫ x in E_minus, 4 * K x :=
            (abs_integral_le_abs _).trans
              (integral_mono_ae hD_minus_int.norm ((hK_int.const_mul 4).mono_measure hμ_minus)
                hae_pt)
        _ ≤ 4 * |∫ x in E, K x| := by
            rw [abs_of_nonneg hK_E_nn, ← integral_const_mul 4 K]
            exact integral_mono_measure hμ_minus
              (ae_of_all _ fun _ ↦ by dsimp only [K, scaledη]; positivity) (hK_int.const_mul 4)
        _ ≤ 4 * (4 * (domLpNorm p E (fun x ↦ ‖η x‖)).toReal *
              (domLpNorm (ennConj ∘ p) E
                (fun x ↦ scaledη x ^ ((p x).toReal - 1))).toReal) := by gcongr
        _ ≤ 4 * (4 * ‖w.1.grad‖ * (|z - y| * ‖w.1.grad‖) ^ (p_min - 1)) := by
            rw [hnorm_w]; gcongr
        _ = 16 * ‖w.1.grad‖ * (|z - y| * ‖w.1.grad‖) ^ (p_min - 1) := by ring
    let C_plus : ℝ := (p_max - 1) * ∫ x in E_plus, G x
    let Φ : ℝ → ℝ := fun t ↦ C_plus * |t| + 16 * ‖w.1.grad‖ * (|t| * ‖w.1.grad‖) ^ (p_min - 1)
    have hΦ_cont : Continuous (fun z : ℝ ↦ Φ (z - y)) := by
      have hsub_cont : Continuous (fun z : ℝ ↦ |z - y|) := (continuous_id.sub continuous_const).abs
      exact (continuous_const.mul hsub_cont).add (continuous_const.mul
        ((hsub_cont.mul continuous_const).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp_min1).le))
    have hΦ0 : Φ (y - y) = 0 := by
      dsimp only [Φ]
      rw [sub_self, abs_zero, mul_zero, zero_mul, Real.zero_rpow (sub_pos.mpr hp_min1).ne',
        mul_zero, add_zero]
    have hΦ_tendsto : Tendsto (fun z : ℝ ↦ Φ (z - y)) (𝓝 y) (𝓝 0) :=
      hΦ0 ▸ hΦ_cont.continuousAt.tendsto
    have hδ_pos : 0 < min (1 : ℝ) (1 / (‖w.1.grad‖ + 1)) :=
      lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
    have hev : ∀ᶠ z : ℝ in 𝓝 y,
        ‖neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup (u + z • w) w -
          neumannOperatorT hEo hEb hQ_meas hQ_psd hv hγ hinf hsup (u + y • w) w‖ ≤ Φ (z - y) := by
      filter_upwards [Metric.ball_mem_nhds y hδ_pos] with z hz
      rw [Metric.mem_ball, Real.dist_eq] at hz
      have hzy1 : |z - y| ≤ 1 := (hz.trans_le (min_le_left _ _)).le
      have hzy_grad : |z - y| * ‖w.1.grad‖ < 1 := by
        have := (lt_div_iff₀ (by positivity)).mp (hz.trans_le (min_le_right _ _))
        nlinarith [abs_nonneg (z - y)]
      have hsplit : (∫ x in E, D z x) = (∫ x in E_plus, D z x) + ∫ x in E_minus, D z x := by
        conv_lhs => rw [← measure_restrict_eplus_add_eminus (p := p)]
        exact integral_add_measure ((hD_int z).mono_measure hμ_plus)
          ((hD_int z).mono_measure hμ_minus)
      rw [hdiff_eq z, Real.norm_eq_abs, hsplit]
      exact (abs_add_le _ _).trans ((add_le_add (hplus_bd z hzy1) (hminus_bd z hzy_grad)).trans_eq
        (by dsimp only [Φ, C_plus]; ring))
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hev hΦ_tendsto)

end NeumannOperators

end Papers.arxiv_2108_09514
