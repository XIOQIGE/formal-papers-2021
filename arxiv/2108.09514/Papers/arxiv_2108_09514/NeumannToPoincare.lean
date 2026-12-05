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

public import Papers.arxiv_2108_09514.DegenerateSobolev

/-!
# Variable-Exponent Neumann Implies Poincaré (`Section \ref{section:N->PC}`)

This file formalizes Section 3 of Cruz-Uribe, Penrod, and Rodney (`arXiv:2108.09514v1`):

* `isWeakSolution_eval_meanZero`: density extension of the weak Neumann identity
  (`Definition \ref{weaksol}`) from `C^1(\overline{E}) \cap \tilde{H}_Q^{1, p(·)}(v; E)` to all
  test pairs `(w, h) \in \tilde{H}_Q^{1, p(·)}(v; E)`.
* `neumann_grad_norm_bound` (`Lemma \ref{N->PC:p*r*}`):
  `‖g‖_{L_Q^{p(·)}(E)}^{p_* - 1} ≤ C ‖f‖_{L^{p(·)}(v; E)}^{r_* - 1}` for any weak solution
  `(u, g)_f`.
* `neumann_implies_poincare`: `HasNeumannProperty` implies `HasPoincareProperty`.
-/

@[expose] public section

open MeasureTheory Set Filter ENNReal
open MeasureTheory.VariableLebesgue
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2108_09514

section NeumannToPoincare

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
  {E : Set (EuclideanSpace ℝ (Fin n))}
  {v : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  [hp : Fact (IsDomExponent E p)]

private lemma neZero_restrict_of_integral_ne_zero
    (hv_ne : ∫ x in E, v x ≠ 0) :
    NeZero (volume.restrict E) := by
  refine ⟨fun hμ ↦ hv_ne ?_⟩
  rw [hμ, integral_zero_measure]

omit hp in
private lemma domEssInf_le_domEssSup [hμ : NeZero (volume.restrict E)] :
    domEssInf p E ≤ domEssSup p E := by
  have hae : ∀ᵐ x ∂(volume.restrict E), domEssInf p E ≤ domEssSup p E := by
    filter_upwards [ae_essInf_le (f := p), ENNReal.ae_le_essSup p] with x h1 h2
    exact h1.trans h2
  exact hae.exists.choose_spec

omit hp in
private lemma domEssInf_lt_top [NeZero (volume.restrict E)] (hsup : domEssSup p E < ⊤) :
    domEssInf p E < ⊤ :=
  domEssInf_le_domEssSup.trans_lt hsup

omit hp in
private lemma toReal_domEssInf_gt_one [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    1 < (domEssInf p E).toReal := by
  have hinf_fin := domEssInf_lt_top hsup
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hinf_fin.ne).mpr hinf

omit hp in
private lemma toReal_domEssInf_le_toReal_domEssSup [NeZero (volume.restrict E)]
    (hsup : domEssSup p E < ⊤) :
    (domEssInf p E).toReal ≤ (domEssSup p E).toReal :=
  ENNReal.toReal_mono hsup.ne domEssInf_le_domEssSup

omit hp in
private lemma one_lt_neumannPExp [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (g : MatrixWeightedVarLp p Q E) :
    1 < neumannPExp p E g := by
  rw [show neumannPExp p E g =
      if ‖g‖ < 1 then (domEssSup p E).toReal else (domEssInf p E).toReal from rfl]
  split_ifs
  · exact (toReal_domEssInf_gt_one hinf hsup).trans_le
      (toReal_domEssInf_le_toReal_domEssSup hsup)
  · exact toReal_domEssInf_gt_one hinf hsup

omit hp in
private lemma one_lt_neumannRExp [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (f : WeightedVarLp p v E) :
    1 < neumannRExp p E f := by
  rw [show neumannRExp p E f =
      if 1 ≤ ‖f‖ then (domEssSup p E).toReal else (domEssInf p E).toReal from rfl]
  split_ifs
  · exact (toReal_domEssInf_gt_one hinf hsup).trans_le
      (toReal_domEssInf_le_toReal_domEssSup hsup)
  · exact toReal_domEssInf_gt_one hinf hsup

omit hp in
private lemma ae_one_lt_p_toReal (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    ∀ᵐ x ∂(volume.restrict E), 1 < (p x).toReal := by
  have hlt_top : ∀ᵐ x ∂(volume.restrict E), p x < ⊤ := ae_lt_of_essSup_lt hsup
  filter_upwards [ae_lt_of_lt_essInf hinf, hlt_top] with x hx1 hx2
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hx2.ne).mpr hx1

omit hp in
private lemma abs_rhs_integrand_eq_ae
    (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (f w : WeightedVarLp p v E) :
    (fun x ↦ |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)|)
      =ᵐ[volume.restrict E]
      fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1) * |w.toVarLp x| := by
  filter_upwards [ae_one_lt_p_toReal hinf hsup, hv_nonneg, f.mul_weight_ae_eq,
    w.mul_weight_ae_eq] with x hp1 hvx hfv hwv
  have hp0 : 0 < (p x).toReal := zero_lt_one.trans hp1
  have hp_sub1_pos : 0 < (p x).toReal - 1 := sub_pos.mpr hp1
  have hf_pow : |f x| ^ ((p x).toReal - 2) * |f x| = |f x| ^ ((p x).toReal - 1) := by
    rcases eq_or_ne (f x) 0 with hf0 | hfne
    · change f.toFun x = 0 at hf0
      rw [hf0, abs_zero, mul_zero, Real.zero_rpow hp_sub1_pos.ne']
    · have habs : 0 < |f x| := abs_pos.mpr hfne
      calc |f x| ^ ((p x).toReal - 2) * |f x|
          = |f x| ^ ((p x).toReal - 2) * |f x| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |f x| ^ (((p x).toReal - 2) + 1) := (Real.rpow_add habs _ _).symm
        _ = |f x| ^ ((p x).toReal - 1) := by ring_nf
  have hv_pow : v x ^ ((p x).toReal - 1) * v x = v x ^ (p x).toReal := by
    rcases eq_or_lt_of_le hvx with hv0 | hvpos
    · simp [← hv0, Real.zero_rpow hp0.ne']
    · calc v x ^ ((p x).toReal - 1) * v x
          = v x ^ ((p x).toReal - 1) * v x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = v x ^ (((p x).toReal - 1) + 1) := (Real.rpow_add hvpos _ _).symm
        _ = v x ^ (p x).toReal := by ring_nf
  have habs_v : |v x ^ (p x).toReal| = v x ^ (p x).toReal :=
    abs_of_nonneg (Real.rpow_nonneg hvx _)
  calc |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)|
      = (|f x| ^ ((p x).toReal - 2) * |f x|) * |w x| * |v x ^ (p x).toReal| := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    _ = |f x| ^ ((p x).toReal - 1) * |w x| * (v x ^ ((p x).toReal - 1) * v x) := by
          rw [hf_pow, habs_v, ← hv_pow]
    _ = (|f x| * v x) ^ ((p x).toReal - 1) * (|w x| * v x) := by
          rw [Real.mul_rpow (abs_nonneg _) hvx]
          ring
    _ = |f x * v x| ^ ((p x).toReal - 1) * |w x * v x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hvx]
    _ = |f.toVarLp x| ^ ((p x).toReal - 1) * |w.toVarLp x| := by
          rw [hfv, hwv]

private lemma memDomVarLp_rpow_sub_one_weighted
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (f : WeightedVarLp p v E) :
    MemDomVarLp (ennConj ∘ p) E (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1)) :=
  (memDomVarLp_rpow_sub_one_iff hp.out hinf hsup f.toVarLp.aestronglyMeasurable).mpr
    ⟨f.toVarLp.aestronglyMeasurable, VarLp.domLpNorm_lt_top f.toVarLp⟩

omit hp in
private lemma memDomVarLp_abs_toVarLp (f : WeightedVarLp p v E) :
    MemDomVarLp p E (fun x ↦ |f.toVarLp x|) := by
  refine ⟨f.toVarLp.aestronglyMeasurable.norm, ?_⟩
  have hnorm_eq : domLpNorm p E (fun x ↦ |f.toVarLp x|) = domLpNorm p E f.toVarLp := by
    simp only [domLpNorm_def, abs_abs]
  rw [hnorm_eq]
  exact VarLp.domLpNorm_lt_top f.toVarLp

private lemma integrable_rhs_of_weightedVarLp
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (f w : WeightedVarLp p v E) :
    Integrable (fun x ↦ |f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)
      (volume.restrict E) := by
  have hf_meas : AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℝ) (volume.restrict E) :=
    f.aestronglyMeasurable hv.1
  have hw_meas : AEStronglyMeasurable (w : EuclideanSpace ℝ (Fin n) → ℝ) (volume.restrict E) :=
    w.aestronglyMeasurable hv.1
  have hp_meas : AEMeasurable (fun x ↦ (p x).toReal) (volume.restrict E) :=
    hp.out.1.ennreal_toReal
  have h_aem : AEStronglyMeasurable
      (fun x ↦ |f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)
      (volume.restrict E) :=
    ((((hf_meas.norm.aemeasurable.pow (hp_meas.sub aemeasurable_const)).mul
      hf_meas.aemeasurable).mul hw_meas.aemeasurable).mul
        (hv.1.aemeasurable.pow hp_meas)).aestronglyMeasurable
  have hint_maj := integrable_mul_of_memDomVarLp hp.out
    (memDomVarLp_abs_toVarLp w) (memDomVarLp_rpow_sub_one_weighted hinf hsup f)
  refine ⟨h_aem, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_enorm1 : (fun x ↦ ‖|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal‖ₑ) =
      fun x ↦ ENNReal.ofReal |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)| :=
    funext fun x ↦ Real.eNorm_eq_ofReal_abs _
  have h_ae_enorm :
      (fun x ↦ ENNReal.ofReal |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)|)
        =ᵐ[volume.restrict E]
      fun x ↦ ENNReal.ofReal (|f.toVarLp x| ^ ((p x).toReal - 1) * |w.toVarLp x|) :=
    (abs_rhs_integrand_eq_ae hv_nonneg hinf hsup f w).mono fun _ hx ↦ congrArg ENNReal.ofReal hx
  rw [h_enorm1, lintegral_congr_ae h_ae_enorm]
  have h_eq : (fun x ↦ ENNReal.ofReal (|f.toVarLp x| ^ ((p x).toReal - 1) * |w.toVarLp x|)) =
      fun x ↦ ‖|w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1)‖ₑ := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)),
      mul_comm]
  rw [h_eq]
  exact hint_maj.hasFiniteIntegral

private lemma abs_integral_rhs_le
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (f w : WeightedVarLp p v E) :
    |∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal| ≤
      4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal * ‖w‖ := by
  have hint := integrable_rhs_of_weightedVarLp hv hv_nonneg hinf hsup f w
  have hint_maj := integrable_mul_of_memDomVarLp hp.out
    (memDomVarLp_abs_toVarLp w) (memDomVarLp_rpow_sub_one_weighted hinf hsup f)
  have hholder := abs_integral_mul_le_domLpNorm hp.out
    (memDomVarLp_abs_toVarLp w) (memDomVarLp_rpow_sub_one_weighted hinf hsup f)
  have hnorm_w : (domLpNorm p E (fun x ↦ |w.toVarLp x|)).toReal = ‖w‖ := by
    have h1 : domLpNorm p E (fun x ↦ |w.toVarLp x|) = domLpNorm p E w.toVarLp := by
      simp only [domLpNorm_def, abs_abs]
    rw [h1, ← VarLp.norm_def, WeightedVarLp.norm_def]
  have hint_eq : (∫ x in E, |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)|) =
      ∫ x in E, |w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1) := by
    refine integral_congr_ae ?_
    filter_upwards [abs_rhs_integrand_eq_ae hv_nonneg hinf hsup f w] with x hx
    rw [hx, mul_comm]
  have hnonneg_maj : 0 ≤ ∫ x in E, |w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1) :=
    integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  calc |∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal|
      = ‖∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in E, ‖|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ x in E, |(|f x| ^ ((p x).toReal - 2) * f x * w x * v x ^ (p x).toReal)| := by
          simp only [Real.norm_eq_abs]
    _ = ∫ x in E, |w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1) := hint_eq
    _ = |∫ x in E, |w.toVarLp x| * |f.toVarLp x| ^ ((p x).toReal - 1)| :=
          (abs_of_nonneg hnonneg_maj).symm
    _ ≤ 4 * (domLpNorm p E (fun x ↦ |w.toVarLp x|)).toReal *
          (domLpNorm (ennConj ∘ p) E
            (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal := hholder
    _ = 4 * (domLpNorm (ennConj ∘ p) E
          (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal * ‖w‖ := by
          rw [hnorm_w]; ring

private lemma memDomVarLp_rpow_sub_one_grad
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (g : MatrixWeightedVarLp p Q E) :
    MemDomVarLp (ennConj ∘ p) E (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1)) := by
  have h1 := (memDomVarLp_rpow_sub_one_iff hp.out hinf hsup
    g.toSqrtAEEqFun.aestronglyMeasurable.norm).mpr
      ⟨g.toSqrtAEEqFun.aestronglyMeasurable.norm, g.domLpNorm_lt_top⟩
  have h2 : (fun x ↦ |‖g.toSqrtAEEqFun x‖| ^ ((p x).toReal - 1)) =
      fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) := by
    ext x; rw [abs_norm]
  rwa [h2] at h1

omit hp in
private lemma memDomVarLp_norm_grad (g : MatrixWeightedVarLp p Q E) :
    MemDomVarLp p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) :=
  ⟨g.toSqrtAEEqFun.aestronglyMeasurable.norm, g.domLpNorm_lt_top⟩

private lemma integrable_lhs_of_matrixWeightedVarLp
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (g h : MatrixWeightedVarLp p Q E) :
    Integrable
      (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
        h.toSqrtAEEqFun x⟫_ℝ) (volume.restrict E) := by
  have hg_meas := g.toSqrtAEEqFun.aestronglyMeasurable
  have hh_meas := h.toSqrtAEEqFun.aestronglyMeasurable
  have hp_meas : AEMeasurable (fun x ↦ (p x).toReal) (volume.restrict E) :=
    hp.out.1.ennreal_toReal
  have h_inner_meas : AEStronglyMeasurable
      (fun x ↦ ⟪g.toSqrtAEEqFun x, h.toSqrtAEEqFun x⟫_ℝ) (volume.restrict E) :=
    continuous_inner.comp_aestronglyMeasurable (hg_meas.prodMk hh_meas)
  have h_eq_prod : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
      h.toSqrtAEEqFun x⟫_ℝ) =
      fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 2) *
        ⟪g.toSqrtAEEqFun x, h.toSqrtAEEqFun x⟫_ℝ := by
    ext x
    rw [TauCeti.PDE.pLaplaceVec_def, real_inner_smul_left]
  have h_aem : AEStronglyMeasurable
      (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
        h.toSqrtAEEqFun x⟫_ℝ) (volume.restrict E) := by
    rw [h_eq_prod]
    exact ((hg_meas.norm.aemeasurable.pow (hp_meas.sub aemeasurable_const)).mul
      h_inner_meas.aemeasurable).aestronglyMeasurable
  have hint_maj := integrable_mul_of_memDomVarLp hp.out
    (memDomVarLp_norm_grad h) (memDomVarLp_rpow_sub_one_grad hinf hsup g)
  refine ⟨h_aem, ?_⟩
  have h_dom : ∀ᵐ x ∂(volume.restrict E),
      ‖⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
        h.toSqrtAEEqFun x⟫_ℝ‖ₑ ≤
      ‖‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1)‖ₑ := by
    filter_upwards [ae_one_lt_p_toReal hinf hsup] with x hp1
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcs := abs_real_inner_le_norm
      (TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x)) (h.toSqrtAEEqFun x)
    rw [TauCeti.PDE.norm_pLaplaceVec hp1] at hcs
    calc |⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
            h.toSqrtAEEqFun x⟫_ℝ|
        ≤ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) * ‖h.toSqrtAEEqFun x‖ := hcs
      _ ≤ |‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1)| := by
          rw [mul_comm]; exact le_abs_self _
  exact (lintegral_mono_ae h_dom).trans_lt hint_maj.hasFiniteIntegral

private lemma abs_integral_lhs_le
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (g h : MatrixWeightedVarLp p Q E) :
    |∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
      h.toSqrtAEEqFun x⟫_ℝ| ≤
      4 * (domLpNorm (ennConj ∘ p) E
        (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal * ‖h‖ := by
  have hint := integrable_lhs_of_matrixWeightedVarLp hinf hsup g h
  have hint_maj := integrable_mul_of_memDomVarLp hp.out
    (memDomVarLp_norm_grad h) (memDomVarLp_rpow_sub_one_grad hinf hsup g)
  have hholder := abs_integral_mul_le_domLpNorm hp.out
    (memDomVarLp_norm_grad h) (memDomVarLp_rpow_sub_one_grad hinf hsup g)
  have hnorm_h : (domLpNorm p E (fun x ↦ ‖h.toSqrtAEEqFun x‖)).toReal = ‖h‖ := rfl
  have h_pt : (fun x ↦ |⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
      h.toSqrtAEEqFun x⟫_ℝ|) ≤ᵐ[volume.restrict E]
      fun x ↦ ‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) := by
    filter_upwards [ae_one_lt_p_toReal hinf hsup] with x hp1
    have hcs := abs_real_inner_le_norm
      (TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x)) (h.toSqrtAEEqFun x)
    rw [TauCeti.PDE.norm_pLaplaceVec hp1, mul_comm] at hcs
    exact hcs
  have hnonneg_maj : 0 ≤ ∫ x in E, ‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) :=
    integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc |∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
          h.toSqrtAEEqFun x⟫_ℝ|
      = ‖∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
          h.toSqrtAEEqFun x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in E, ‖⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
          h.toSqrtAEEqFun x⟫_ℝ‖ := norm_integral_le_integral_norm _
    _ = ∫ x in E, |⟪TauCeti.PDE.pLaplaceVec (p x).toReal (g.toSqrtAEEqFun x),
          h.toSqrtAEEqFun x⟫_ℝ| := by simp only [Real.norm_eq_abs]
    _ ≤ ∫ x in E, ‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) :=
          integral_mono_ae hint.norm hint_maj h_pt
    _ = |∫ x in E, ‖h.toSqrtAEEqFun x‖ * ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1)| :=
          (abs_of_nonneg hnonneg_maj).symm
    _ ≤ 4 * (domLpNorm p E (fun x ↦ ‖h.toSqrtAEEqFun x‖)).toReal *
          (domLpNorm (ennConj ∘ p) E
            (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal := hholder
    _ = 4 * (domLpNorm (ennConj ∘ p) E
          (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal * ‖h‖ := by
          rw [hnorm_h]; ring

/-- **Density extension of weak Neumann solutions (`Definition \ref{weaksol}`)**:
if `(u, g) ∈ \tilde{H}_Q^{1, p(·)}(v; E)` is a weak solution of `\eqref{nprob}` with datum `f`,
then the weak variational identity holds for every test pair
`(w, h) ∈ \tilde{H}_Q^{1, p(·)}(v; E)`, not only for `C^1(\overline{E})` test functions. -/
theorem isWeakSolution_eval_meanZero
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    {f : WeightedVarLp p v E}
    {u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ}
    (hu : IsWeakSolution hEo hEb hQ_meas hQ_psd hv hγ f u)
    (w : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ) :
    ∫ x in E,
      ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
        w.1.grad.toSqrtAEEqFun x⟫_ℝ =
      - ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal := by
  let Clhs := 4 * (domLpNorm (ennConj ∘ p) E
    (fun x ↦ ‖u.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal
  let Crhs := 4 * (domLpNorm (ennConj ∘ p) E
    (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal
  have hClhs_nonneg : 0 ≤ Clhs := by positivity
  have hCrhs_nonneg : 0 ≤ Crhs := by positivity
  suffices hzero :
      |(∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
          w.1.grad.toSqrtAEEqFun x⟫_ℝ) -
        (- ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal)| ≤ 0 by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let δ := ε / (1 + Clhs + Crhs)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨φ, hφ, hφ_mem, hφ_close⟩ :=
    dense_c1_in_meanZeroDegenerateSobolev hEo hEb hQ_meas hQ_psd hv hγ hv_ne w hδ
  let φEmb := DegenerateSobolev.ofC1 (p := p) hEo hEb hQ_meas hQ_psd hv hγ φ hφ
  have hφ_avg0 : ∫ x in E, φ x * v x = 0 := by
    rw [mem_meanZeroDegenerateSobolev_iff hEo hEb hQ_meas hQ_psd hv hγ hv_ne] at hφ_mem
    have hfn_ae : (fun x ↦ φEmb.fn x * v x) =ᵐ[volume.restrict E] fun x ↦ φ x * v x := by
      rw [DegenerateSobolev.fn_ofC1]
      exact WeightedVarLp.mul_weight_ofFun_ae φ (memDomVarLp_c1_mul_weight hEo hEb hv hφ)
    rw [← integral_congr_ae hfn_ae]
    exact hφ_mem
  have hweak_φ := hu φ hφ hφ_avg0
  have hlhs_φ : (∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
      φEmb.grad.toSqrtAEEqFun x⟫_ℝ) =
      ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
        (CFC.sqrt (Q x)).toEuclideanLin (gradient φ x)⟫_ℝ := by
    refine integral_congr_ae ?_
    have hgrad_mem := memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hφ
    filter_upwards [MatrixWeightedVarLp.toSqrtAEEqFun_ofFun (p := p) hQ_psd (gradient φ) hgrad_mem]
      with x hx
    rw [DegenerateSobolev.grad_ofC1, hx]
  have hrhs_φ : (∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * φEmb.fn x * v x ^ (p x).toReal) =
      ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * φ x * v x ^ (p x).toReal := by
    refine integral_congr_ae ?_
    have hfn_mem := memDomVarLp_c1_mul_weight hEo hEb hv hφ
    filter_upwards [hv_nonneg, f.ae_zero_of_weight_zero,
      WeightedVarLp.mul_weight_ofFun_ae φ hfn_mem,
      ae_one_lt_p_toReal hinf hsup] with x hvx hf0 hφx hp1
    rw [DegenerateSobolev.fn_ofC1]
    rcases eq_or_ne (v x) 0 with hv0 | hvne
    · have hp0 : 0 < (p x).toReal := zero_lt_one.trans hp1
      simp [hv0, Real.zero_rpow hp0.ne']
    · have hφ_eq : WeightedVarLp.ofFun φ hfn_mem x = φ x :=
        mul_right_cancel₀ hvne hφx
      rw [hφ_eq]
  have hlhs_diff :
      |(∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
          w.1.grad.toSqrtAEEqFun x⟫_ℝ) -
        (∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
          φEmb.grad.toSqrtAEEqFun x⟫_ℝ)| ≤ Clhs * ‖w.1.grad - φEmb.grad‖ := by
    have hint_w := integrable_lhs_of_matrixWeightedVarLp hinf hsup u.1.grad w.1.grad
    have hint_φ := integrable_lhs_of_matrixWeightedVarLp hinf hsup u.1.grad φEmb.grad
    have hsub_int :
        (∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
          w.1.grad.toSqrtAEEqFun x⟫_ℝ) -
        (∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
          φEmb.grad.toSqrtAEEqFun x⟫_ℝ) =
        ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
          (w.1.grad - φEmb.grad).toSqrtAEEqFun x⟫_ℝ := by
      rw [← integral_sub hint_w hint_φ]
      refine integral_congr_ae ?_
      filter_upwards [AEEqFun.coeFn_sub w.1.grad.toSqrtAEEqFun φEmb.grad.toSqrtAEEqFun] with x hsub
      rw [MatrixWeightedVarLp.toSqrtAEEqFun_sub, hsub, Pi.sub_apply, inner_sub_right]
    rw [hsub_int]
    exact abs_integral_lhs_le hinf hsup u.1.grad (w.1.grad - φEmb.grad)
  have hrhs_diff :
      |(∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * φEmb.fn x * v x ^ (p x).toReal) -
        (∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal)| ≤
        Crhs * ‖φEmb.fn - w.1.fn‖ := by
    have hint_φ := integrable_rhs_of_weightedVarLp hv hv_nonneg hinf hsup f φEmb.fn
    have hint_w := integrable_rhs_of_weightedVarLp hv hv_nonneg hinf hsup f w.1.fn
    have hsub_int :
        (∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * φEmb.fn x * v x ^ (p x).toReal) -
        (∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal) =
        ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * (φEmb.fn - w.1.fn) x * v x ^ (p x).toReal := by
      rw [← integral_sub hint_φ hint_w]
      refine integral_congr_ae ?_
      filter_upwards [(φEmb.fn - w.1.fn).mul_weight_ae_eq, φEmb.fn.mul_weight_ae_eq,
        w.1.fn.mul_weight_ae_eq,
        VarLp.coeFn_sub φEmb.fn.toVarLp w.1.fn.toVarLp,
        ae_one_lt_p_toReal hinf hsup] with x h1 h2 h3 h5 hp1
      rcases eq_or_ne (v x) 0 with hv0 | hvne
      · have hp0 : 0 < (p x).toReal := zero_lt_one.trans hp1
        simp [hv0, Real.zero_rpow hp0.ne']
      · have hdiff_pt : (φEmb.fn - w.1.fn) x = φEmb.fn x - w.1.fn x := by
          apply mul_right_cancel₀ hvne
          rw [h1, WeightedVarLp.toVarLp_sub, h5, Pi.sub_apply, ← h2, ← h3, sub_mul]
        rw [hdiff_pt]
        ring
    rw [hsub_int]
    exact abs_integral_rhs_le hv hv_nonneg hinf hsup f (φEmb.fn - w.1.fn)
  have hnorm_grad_le : ‖w.1.grad - φEmb.grad‖ ≤ ‖φEmb - w.1‖ := by
    rw [norm_sub_rev]
    exact (φEmb - w.1).norm_grad_le
  have hnorm_fn_le : ‖φEmb.fn - w.1.fn‖ ≤ ‖φEmb - w.1‖ := (φEmb - w.1).norm_fn_le
  set I1 := ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
    w.1.grad.toSqrtAEEqFun x⟫_ℝ
  set I2 := ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
    φEmb.grad.toSqrtAEEqFun x⟫_ℝ
  set I3 := ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * φEmb.fn x * v x ^ (p x).toReal
  set I4 := ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * w.1.fn x * v x ^ (p x).toReal
  have hI23 : I2 = -I3 := by rw [hlhs_φ, hrhs_φ, hweak_φ]
  calc |I1 - (-I4)|
      = |(I1 - I2) + (I4 - I3)| := by
          congr 1; rw [hI23]; ring
    _ ≤ |I1 - I2| + |I4 - I3| := abs_add_le _ _
    _ = |I1 - I2| + |I3 - I4| := by rw [abs_sub_comm I4 I3]
    _ ≤ Clhs * ‖w.1.grad - φEmb.grad‖ + Crhs * ‖φEmb.fn - w.1.fn‖ :=
          add_le_add hlhs_diff hrhs_diff
    _ ≤ Clhs * ‖φEmb - w.1‖ + Crhs * ‖φEmb - w.1‖ := by gcongr
    _ ≤ (1 + Clhs + Crhs) * ‖φEmb - w.1‖ := by
          nlinarith [norm_nonneg (φEmb - w.1)]
    _ ≤ (1 + Clhs + Crhs) * δ := by gcongr
    _ = ε := by dsimp only [δ]; field_simp

private lemma domLpNorm_rpow_sub_one_weighted_le [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (f : WeightedVarLp p v E) :
    (domLpNorm (ennConj ∘ p) E (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal ≤
      ‖f‖ ^ (neumannRExp p E f - 1) := by
  have hp_min1 := toReal_domEssInf_gt_one hinf hsup
  have hinf_le : ENNReal.ofReal (domEssInf p E).toReal ≤ domEssInf p E :=
    (ENNReal.ofReal_toReal (domEssInf_lt_top hsup).ne).le
  have hsup_le : domEssSup p E ≤ ENNReal.ofReal (domEssSup p E).toReal :=
    (ENNReal.ofReal_toReal hsup.ne).ge
  have hbound := domLpNorm_rpow_sub_one_le hp.out hp_min1 hinf_le hsup_le
    f.toVarLp.aestronglyMeasurable (VarLp.domLpNorm_lt_top f.toVarLp)
  have hnorm_eq : (domLpNorm p E f.toVarLp).toReal = ‖f‖ := by
    rw [← VarLp.norm_def, WeightedVarLp.norm_def]
  rw [hnorm_eq] at hbound
  refine hbound.trans ?_
  rcases lt_trichotomy ‖f‖ 1 with hlt1 | heq1 | hgt1
  · have hdom_lt : domLpNorm p E f.toVarLp < 1 := by
      rw [VarLp.domLpNorm_eq_ofReal_norm, ← WeightedVarLp.norm_def, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1
    have hrexp : neumannRExp p E f = (domEssInf p E).toReal := by
      rw [show neumannRExp p E f =
          if 1 ≤ ‖f‖ then (domEssSup p E).toReal else (domEssInf p E).toReal from rfl]
      exact ite_eq_right (not_le.mpr hlt1)
    rw [ite_eq_left hdom_lt, hrexp]
  · rw [heq1, Real.one_rpow, Real.one_rpow]
  · have hdom_not_lt : ¬ domLpNorm p E f.toVarLp < 1 := by
      rw [VarLp.domLpNorm_eq_ofReal_norm, ← WeightedVarLp.norm_def, not_lt, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hgt1.le
    have hrexp : neumannRExp p E f = (domEssSup p E).toReal := by
      rw [show neumannRExp p E f =
          if 1 ≤ ‖f‖ then (domEssSup p E).toReal else (domEssInf p E).toReal from rfl]
      exact ite_eq_left hgt1.le
    rw [ite_eq_right hdom_not_lt, hrexp]

private lemma norm_grad_rpow_neumannPExp_le_modular [NeZero (volume.restrict E)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (g : MatrixWeightedVarLp p Q E) :
    ‖g‖ ^ neumannPExp p E g ≤
      ∫ x in E, ‖g.toSqrtAEEqFun x‖ ^ (p x).toReal := by
  have hp_min1 := toReal_domEssInf_gt_one hinf hsup
  have hinf_fin := domEssInf_lt_top hsup
  have hinf_le : ENNReal.ofReal (domEssInf p E).toReal ≤ domEssInf p E :=
    (ENNReal.ofReal_toReal hinf_fin.ne).le
  have hsup_le : domEssSup p E ≤ ENNReal.ofReal (domEssSup p E).toReal :=
    (ENNReal.ofReal_toReal hsup.ne).ge
  have hp_max_ge := toReal_domEssInf_le_toReal_domEssSup hsup
  have hsplit := restrict_domFinSet_add_restrict_domInfSet hp.out.1
  rw [restrict_domInfSet_eq_zero_of_domEssSup_lt_top hp.out.1 hsup, add_zero] at hsplit
  have hmod_lin : domModular p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) =
      ∫⁻ x in E, ENNReal.ofReal |‖g.toSqrtAEEqFun x‖| ^ (p x).toReal := by
    rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.out.1 hsup, hsplit]
  have h_enorm : (fun x ↦ ENNReal.ofReal |‖g.toSqrtAEEqFun x‖| ^ (p x).toReal) =
      fun x ↦ ‖‖g.toSqrtAEEqFun x‖ ^ (p x).toReal‖ₑ := by
    ext x
    rw [abs_norm, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
  have hmod_lt : domModular p E (fun x ↦ ‖g.toSqrtAEEqFun x‖) < ⊤ := by
    have hfin := g.domLpNorm_lt_top
    rcases le_or_gt (domLpNorm p E (fun x ↦ ‖g.toSqrtAEEqFun x‖)) 1 with hle1 | hgt1
    · exact (domModular_le_domLpNorm_rpow_of_le_one hp.out hsup hp_min1.le hinf_le hsup_le
        g.toSqrtAEEqFun.aestronglyMeasurable.norm hle1).trans_lt ENNReal.ofReal_lt_top
    · exact (domModular_le_domLpNorm_rpow_of_one_le hp.out hsup hp_min1.le hinf_le hsup_le
        g.toSqrtAEEqFun.aestronglyMeasurable.norm hgt1.le hfin).trans_lt ENNReal.ofReal_lt_top
  have h_int : Integrable (fun x ↦ ‖g.toSqrtAEEqFun x‖ ^ (p x).toReal) (volume.restrict E) := by
    have hg_meas := g.toSqrtAEEqFun.aestronglyMeasurable.norm
    have hp_meas : AEMeasurable (fun x ↦ (p x).toReal) (volume.restrict E) :=
      hp.out.1.ennreal_toReal
    refine ⟨(hg_meas.aemeasurable.pow hp_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← h_enorm, ← hmod_lin]
    exact hmod_lt
  have hmod_eq : (domModular p E (fun x ↦ ‖g.toSqrtAEEqFun x‖)).toReal =
      ∫ x in E, ‖g.toSqrtAEEqFun x‖ ^ (p x).toReal := by
    rw [hmod_lin, h_enorm, ← integral_norm_eq_lintegral_eNorm h_int.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (g.toSqrtAEEqFun x)) _)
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

/-- **Gradient regularity estimate (`Lemma \ref{N->PC:p*r*}`)**:
under the regularity bound of `Definition \ref{N-prop}` with constant `C₁ > 0`, there exists
`C > 0` independent of `f` and `u` such that every weak solution `(u, g)_f` satisfies
`‖g‖_{L_Q^{p(·)}(E)}^{p_* - 1} ≤ C ‖f‖_{L^{p(·)}(v; E)}^{r_* - 1}`. -/
theorem neumann_grad_norm_bound
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hReg : ∀ (f : WeightedVarLp p v E)
      (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ),
      IsWeakSolution hEo hEb hQ_meas hQ_psd hv hγ f u →
      ‖u.1.fn‖ ≤ C₁ * ‖f‖ ^ ((neumannRExp p E f - 1) / (neumannPExp p E u.1.grad - 1))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : WeightedVarLp p v E)
        (u : MeanZeroDegenerateSobolev (p := p) hEo hEb hQ_meas hQ_psd hv hγ),
        IsWeakSolution hEo hEb hQ_meas hQ_psd hv hγ f u →
        ‖u.1.grad‖ ^ (neumannPExp p E u.1.grad - 1) ≤
          C * ‖f‖ ^ (neumannRExp p E f - 1) := by
  have : NeZero (volume.restrict E) := neZero_restrict_of_integral_ne_zero hv_ne
  let C := max 1 (4 * C₁)
  have hC_ge1 : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  refine ⟨C, hC_pos, fun f u hu ↦ ?_⟩
  let p_star := neumannPExp p E u.1.grad
  let r_star := neumannRExp p E f
  have hp_gt1 : 1 < p_star := one_lt_neumannPExp hinf hsup u.1.grad
  have hr_gt1 : 1 < r_star := one_lt_neumannRExp hinf hsup f
  have hp0 : 0 < p_star := zero_lt_one.trans hp_gt1
  have hp1_pos : 0 < p_star - 1 := sub_pos.mpr hp_gt1
  have hr1_pos : 0 < r_star - 1 := sub_pos.mpr hr_gt1
  rcases eq_or_lt_of_le (norm_nonneg u.1.grad) with hg0 | hg_pos
  · rw [← hg0, Real.zero_rpow hp1_pos.ne']
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg f) _)
  · have hmod_le := norm_grad_rpow_neumannPExp_le_modular hinf hsup u.1.grad
    have hweak_u := isWeakSolution_eval_meanZero hEo hEb hQ_meas hQ_psd hv hv_nonneg
      hv_ne hγ hinf hsup hu u
    have hinner_eq : (∫ x in E, ‖u.1.grad.toSqrtAEEqFun x‖ ^ (p x).toReal) =
        ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u.1.grad.toSqrtAEEqFun x),
          u.1.grad.toSqrtAEEqFun x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_one_lt_p_toReal hinf hsup] with x hp1
      rw [TauCeti.PDE.inner_pLaplaceVec_self hp1]
    have hrhs_le := abs_integral_rhs_le hv hv_nonneg hinf hsup f u.1.fn
    have hconj_le := domLpNorm_rpow_sub_one_weighted_le hinf hsup f
    have hreg_u := hReg f u hu
    have hchain : ‖u.1.grad‖ ^ p_star ≤
        (4 * C₁) * (‖f‖ ^ (r_star - 1) * ‖f‖ ^ ((r_star - 1) / (p_star - 1))) := by
      calc ‖u.1.grad‖ ^ p_star
          ≤ ∫ x in E, ‖u.1.grad.toSqrtAEEqFun x‖ ^ (p x).toReal := hmod_le
        _ = - ∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * u.1.fn x * v x ^ (p x).toReal := by
            rw [hinner_eq, hweak_u]
        _ ≤ |∫ x in E, |f x| ^ ((p x).toReal - 2) * f x * u.1.fn x * v x ^ (p x).toReal| :=
            neg_le_abs _
        _ ≤ 4 * (domLpNorm (ennConj ∘ p) E
              (fun x ↦ |f.toVarLp x| ^ ((p x).toReal - 1))).toReal * ‖u.1.fn‖ := hrhs_le
        _ ≤ 4 * ‖f‖ ^ (r_star - 1) * (C₁ * ‖f‖ ^ ((r_star - 1) / (p_star - 1))) := by
            gcongr
        _ = (4 * C₁) * (‖f‖ ^ (r_star - 1) * ‖f‖ ^ ((r_star - 1) / (p_star - 1))) := by ring
    have hf_pos : 0 < ‖f‖ := by
      rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hfp
      · rw [← hf0, Real.zero_rpow hr1_pos.ne', zero_mul, mul_zero] at hchain
        exact absurd (Real.rpow_pos_of_pos hg_pos p_star) (not_lt_of_ge hchain)
      · exact hfp
    have hexp_sum : (r_star - 1) + (r_star - 1) / (p_star - 1) =
        (r_star - 1) * (p_star / (p_star - 1)) := by
      field_simp [hp1_pos.ne']
      ring
    have hpow_comb : ‖f‖ ^ (r_star - 1) * ‖f‖ ^ ((r_star - 1) / (p_star - 1)) =
        ‖f‖ ^ ((r_star - 1) * (p_star / (p_star - 1))) := by
      rw [← Real.rpow_add hf_pos, hexp_sum]
    rw [hpow_comb] at hchain
    have hratio_pos : 0 < (p_star - 1) / p_star := div_pos hp1_pos hp0
    have hratio_le1 : (p_star - 1) / p_star ≤ 1 := by
      rw [div_le_one hp0]; linarith
    calc ‖u.1.grad‖ ^ (p_star - 1)
        = (‖u.1.grad‖ ^ p_star) ^ ((p_star - 1) / p_star) := by
            rw [← Real.rpow_mul hg_pos.le]
            congr 1; field_simp [hp0.ne']
      _ ≤ ((4 * C₁) * ‖f‖ ^ ((r_star - 1) * (p_star / (p_star - 1)))) ^
            ((p_star - 1) / p_star) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hg_pos.le _) hchain hratio_pos.le
      _ = (4 * C₁) ^ ((p_star - 1) / p_star) *
            (‖f‖ ^ ((r_star - 1) * (p_star / (p_star - 1)))) ^ ((p_star - 1) / p_star) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hf_pos.le _)
      _ ≤ C * ‖f‖ ^ (r_star - 1) := by
            have hC_pow : (4 * C₁) ^ ((p_star - 1) / p_star) ≤ C := by
              calc (4 * C₁) ^ ((p_star - 1) / p_star)
                  ≤ C ^ ((p_star - 1) / p_star) :=
                    Real.rpow_le_rpow (by positivity) (le_max_right 1 _) hratio_pos.le
                _ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC_ge1 hratio_le1
                _ = C := Real.rpow_one C
            have hf_pow : (‖f‖ ^ ((r_star - 1) * (p_star / (p_star - 1)))) ^
                ((p_star - 1) / p_star) = ‖f‖ ^ (r_star - 1) := by
              rw [← Real.rpow_mul hf_pos.le]
              congr 1; field_simp [hp0.ne', hp1_pos.ne']
            rw [hf_pow]
            exact mul_le_mul_of_nonneg_right hC_pow (Real.rpow_nonneg hf_pos.le _)

/-- **Theorem (`Section \ref{section:N->PC}`): `p(·)`-Neumann implies `p(·)`-Poincaré**.
If `(v, Q)` has the `p(·)`-Neumann property on `E` (`Definition \ref{N-prop}`), then `(v, Q)` has
the `p(·)`-Poincaré property on `E` (`Definition \ref{PC-prop}`). -/
theorem neumann_implies_poincare
    (hEo : IsOpen E) (hEb : Bornology.IsBounded E)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hv : MemDomVarLp p E v) (hv_nonneg : ∀ᵐ x ∂(volume.restrict E), 0 ≤ v x)
    (hv_ne : ∫ x in E, v x ≠ 0)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (hN : HasNeumannProperty hEo hEb hQ_meas hQ_psd hv hγ) :
    HasPoincareProperty hEo hEb hQ_meas hQ_psd hv hγ := by
  have : NeZero (volume.restrict E) := neZero_restrict_of_integral_ne_zero hv_ne
  rcases hN with ⟨hExist, C₁, hC₁, hReg⟩
  obtain ⟨C_grad, hC_grad_pos, hGrad⟩ :=
    neumann_grad_norm_bound hEo hEb hQ_meas hQ_psd hv hv_nonneg hv_ne hγ hinf hsup hC₁ hReg
  let C_base := max 1 C_grad
  have hC_base_ge1 : 1 ≤ C_base := le_max_left 1 _
  let p_min := (domEssInf p E).toReal
  let p_max := (domEssSup p E).toReal
  have hp_min1 : 1 < p_min := toReal_domEssInf_gt_one hinf hsup
  have hp_max_ge : p_min ≤ p_max := toReal_domEssInf_le_toReal_domEssSup hsup
  have hp_min_sub1 : 0 < p_min - 1 := sub_pos.mpr hp_min1
  have hp_max_sub1 : 0 < p_max - 1 := sub_pos.mpr (hp_min1.trans_le hp_max_ge)
  let C₀ := 4 * C_base ^ ((p_max - 1) / (p_min - 1))
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun f hf ↦ ?_⟩
  let fW := WeightedVarLp.ofFun (p := p) (v := v) (E := E) f
    (memDomVarLp_c1_mul_weight hEo hEb hv hf)
  let gQ := MatrixWeightedVarLp.ofFun (p := p) hQ_psd (gradient f)
    (memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hf)
  let c := weightedAvg E v fW
  let f₀W := fW - c • WeightedVarLp.constOne hv
  change ‖f₀W‖ ≤ C₀ * ‖gQ‖
  rcases eq_or_lt_of_le (norm_nonneg f₀W) with hf₀0 | hf₀_pos
  · rw [← hf₀0]
    exact mul_nonneg hC₀_pos.le (norm_nonneg gQ)
  · let r := ‖f₀W‖
    have hr_pos : 0 < r := hf₀_pos
    let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ r⁻¹ * (f x - c)
    have hf₁ : IsC1Closure E f₁ := (hf.sub (isC1Closure_const E c)).smul r⁻¹
    let f₁W := WeightedVarLp.ofFun (p := p) (v := v) (E := E) f₁
      (memDomVarLp_c1_mul_weight hEo hEb hv hf₁)
    let g₁Q := MatrixWeightedVarLp.ofFun (p := p) hQ_psd (gradient f₁)
      (memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hf₁)
    have hf₁W_eq : f₁W = r⁻¹ • f₀W := by
      have hconst : WeightedVarLp.constOne (p := p) (E := E) hv =
          WeightedVarLp.ofFun (fun _ ↦ (1 : ℝ)) (by simpa only [one_mul] using hv) := rfl
      apply WeightedVarLp.ext_ae
      rw [WeightedVarLp.toVarLp_ofFun f₁ _, WeightedVarLp.toVarLp_smul,
        WeightedVarLp.toVarLp_sub, WeightedVarLp.toVarLp_ofFun f _,
        WeightedVarLp.toVarLp_smul, hconst,
        WeightedVarLp.toVarLp_ofFun (fun _ ↦ (1 : ℝ)) (by simpa only [one_mul] using hv)]
      let hv1 : MemDomVarLp p E (fun x ↦ (1 : ℝ) * v x) := by simpa only [one_mul] using hv
      filter_upwards [VarLp.coeFn_ofFun (p := p) (E := E) (fun x ↦ f₁ x * v x)
          (memDomVarLp_c1_mul_weight hEo hEb hv hf₁),
        VarLp.coeFn_smul r⁻¹ (VarLp.ofFun (fun x ↦ f x * v x)
            (memDomVarLp_c1_mul_weight hEo hEb hv hf) -
          c • VarLp.ofFun (fun x ↦ (1 : ℝ) * v x) hv1),
        VarLp.coeFn_sub (VarLp.ofFun (fun x ↦ f x * v x)
            (memDomVarLp_c1_mul_weight hEo hEb hv hf))
          (c • VarLp.ofFun (fun x ↦ (1 : ℝ) * v x) hv1),
        VarLp.coeFn_ofFun (p := p) (E := E) (fun x ↦ f x * v x)
          (memDomVarLp_c1_mul_weight hEo hEb hv hf),
        VarLp.coeFn_smul c (VarLp.ofFun (fun x ↦ (1 : ℝ) * v x) hv1),
        VarLp.coeFn_ofFun (p := p) (E := E) (fun x ↦ (1 : ℝ) * v x) hv1]
        with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, Pi.smul_apply,
        smul_eq_mul, h6, one_mul]
      dsimp only [f₁]
      ring
    have hg₁Q_eq : g₁Q = r⁻¹ • gQ := by
      apply MatrixWeightedVarLp.ext_ae
      have hg₁_mem := memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hf₁
      have hg_mem := memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hf
      filter_upwards [MatrixWeightedVarLp.toSqrtAEEqFun_ofFun (p := p) hQ_psd (gradient f₁) hg₁_mem,
        MatrixWeightedVarLp.toSqrtAEEqFun_ofFun (p := p) hQ_psd (gradient f) hg_mem,
        AEEqFun.coeFn_smul r⁻¹ gQ.toSqrtAEEqFun,
        ae_restrict_mem hEo.measurableSet] with x h1 h2 hsmul hx
      have hdiff : DifferentiableAt ℝ f x := by
        rcases hf with ⟨U, hU, hsub, hd⟩
        exact (hd.contDiffAt (hU.mem_nhds (hsub (subset_closure hx)))).differentiableAt (by decide)
      have hgrad_f₁ : gradient f₁ x = r⁻¹ • gradient f x := by
        have hf₁_fun : f₁ = (fun y ↦ r⁻¹ * f y) - (fun _ ↦ r⁻¹ * c) := by
          ext y; dsimp only [f₁, Pi.sub_apply]; ring
        have hd1 : DifferentiableAt ℝ (fun y ↦ r⁻¹ * f y) x :=
          (differentiableAt_const r⁻¹).mul hdiff
        have hfd : fderiv ℝ f₁ x = r⁻¹ • fderiv ℝ f x := by
          rw [hf₁_fun, fderiv_sub hd1 (differentiableAt_const (r⁻¹ * c)),
            fderiv_const_mul hdiff, (hasFDerivAt_const (r⁻¹ * c) x).fderiv, sub_zero]
        simp only [gradient, hfd, map_smul]
      rw [h1, MatrixWeightedVarLp.toSqrtAEEqFun_smul, hsmul, Pi.smul_apply, h2, hgrad_f₁, map_smul]
    have hf₁W_norm : ‖f₁W‖ = 1 := by
      rw [hf₁W_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    have hf₁_avg0 : ∫ x in E, f₁ x * v x = 0 := by
      have hmem0 := ofC1_sub_weightedAvg_mem_meanZero hEo hEb hQ_meas hQ_psd hv hγ hv_ne f hf
      rw [mem_meanZeroDegenerateSobolev_iff hEo hEb hQ_meas hQ_psd hv hγ hv_ne] at hmem0
      have h_int0 : ∫ x in E, (f x - c) * v x = 0 := by
        have hae : (fun x ↦ (f x - c) * v x) =ᵐ[volume.restrict E]
            fun x ↦ (DegenerateSobolev.ofC1 hEo hEb hQ_meas hQ_psd hv hγ
              (fun y ↦ f y - c) (hf.sub (isC1Closure_const E c))).fn x * v x := by
          rw [DegenerateSobolev.fn_ofC1]
          exact (WeightedVarLp.mul_weight_ofFun_ae (fun y ↦ f y - c)
            (memDomVarLp_c1_mul_weight hEo hEb hv (hf.sub (isC1Closure_const E c)))).symm
        rw [integral_congr_ae hae]
        exact hmem0
      have h_eq_smul : (fun x ↦ f₁ x * v x) = fun x ↦ r⁻¹ * ((f x - c) * v x) := by
        ext x; dsimp only [f₁]; ring
      rw [h_eq_smul, integral_const_mul, h_int0, mul_zero]
    obtain ⟨u₁, hu₁⟩ := hExist f₁W
    have hweak₁ := hu₁ f₁ hf₁ hf₁_avg0
    have hmod_one : (∫ x in E, |f₁ x * v x| ^ (p x).toReal) = 1 := by
      have hf₁_mem := memDomVarLp_c1_mul_weight hEo hEb hv hf₁
      have hdom_one : domLpNorm p E (fun x ↦ f₁ x * v x) = 1 := by
        rw [domLpNorm_congr_ae (VarLp.coeFn_ofFun (fun x ↦ f₁ x * v x) hf₁_mem).symm,
          VarLp.domLpNorm_eq_ofReal_norm, ← WeightedVarLp.toVarLp_ofFun f₁ hf₁_mem,
          ← WeightedVarLp.norm_def, hf₁W_norm, ENNReal.ofReal_one]
      have hmod := domModular_div_norm_eq_one hp.out hsup hf₁_mem.1
        (by rw [hdom_one]; exact zero_lt_one) (by rw [hdom_one]; exact ENNReal.one_lt_top)
      rw [hdom_one, ENNReal.toReal_one] at hmod
      simp only [div_one] at hmod
      have hsplit := restrict_domFinSet_add_restrict_domInfSet hp.out.1
      rw [restrict_domInfSet_eq_zero_of_domEssSup_lt_top hp.out.1 hsup, add_zero] at hsplit
      rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.out.1 hsup, hsplit] at hmod
      have h_enorm : (fun x ↦ ENNReal.ofReal |f₁ x * v x| ^ (p x).toReal) =
          fun x ↦ ‖|f₁ x * v x| ^ (p x).toReal‖ₑ := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
      rw [h_enorm] at hmod
      have h_int : Integrable (fun x ↦ |f₁ x * v x| ^ (p x).toReal) (volume.restrict E) := by
        have hp_meas : AEMeasurable (fun x ↦ (p x).toReal) (volume.restrict E) :=
          hp.out.1.ennreal_toReal
        refine ⟨(hf₁_mem.1.norm.aemeasurable.pow hp_meas).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, hmod]
        exact ENNReal.one_lt_top
      have h_toReal := congrArg ENNReal.toReal hmod
      rw [← integral_norm_eq_lintegral_eNorm h_int.aestronglyMeasurable,
        ENNReal.toReal_one] at h_toReal
      rw [← h_toReal]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).symm
    have hrhs_one :
        (∫ x in E, |f₁W x| ^ ((p x).toReal - 2) * f₁W x * f₁ x * v x ^ (p x).toReal) = 1 := by
      rw [← hmod_one]
      refine integral_congr_ae ?_
      have hf₁_mem := memDomVarLp_c1_mul_weight hEo hEb hv hf₁
      filter_upwards [ae_one_lt_p_toReal hinf hsup, hv_nonneg,
        WeightedVarLp.mul_weight_ofFun_ae f₁ hf₁_mem] with x hp1 hvx hf₁w
      have hp0 : 0 < (p x).toReal := zero_lt_one.trans hp1
      rcases eq_or_ne (v x) 0 with hv0 | hvne
      · simp [hv0, Real.zero_rpow hp0.ne']
      · have hf₁W_eq_pt : f₁W x = f₁ x := mul_right_cancel₀ hvne hf₁w
        rw [hf₁W_eq_pt]
        have hsq : f₁ x * f₁ x = |f₁ x| ^ (2 : ℝ) := by
          rw [← sq, ← sq_abs]
          norm_cast
        have hf_pow : |f₁ x| ^ ((p x).toReal - 2) * |f₁ x| ^ (2 : ℝ) = |f₁ x| ^ (p x).toReal := by
          rcases eq_or_ne (f₁ x) 0 with h0 | hne
          · simp [h0, Real.zero_rpow hp0.ne']
          · rw [← Real.rpow_add (abs_pos.mpr hne)]
            congr 1; ring
        calc |f₁ x| ^ ((p x).toReal - 2) * f₁ x * f₁ x * v x ^ (p x).toReal
            = (|f₁ x| ^ ((p x).toReal - 2) * (f₁ x * f₁ x)) * v x ^ (p x).toReal := by ring
          _ = |f₁ x| ^ (p x).toReal * v x ^ (p x).toReal := by rw [hsq, hf_pow]
          _ = (|f₁ x| * v x) ^ (p x).toReal := by
              rw [Real.mul_rpow (abs_nonneg _) hvx]
          _ = (|f₁ x| * |v x|) ^ (p x).toReal := by
              rw [abs_of_nonneg hvx]
          _ = |f₁ x * v x| ^ (p x).toReal := by
              rw [← abs_mul]
    have h1_le_lhs : 1 ≤
        |∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u₁.1.grad.toSqrtAEEqFun x),
          g₁Q.toSqrtAEEqFun x⟫_ℝ| := by
      have hint_eq :
          (∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u₁.1.grad.toSqrtAEEqFun x),
            g₁Q.toSqrtAEEqFun x⟫_ℝ) =
          ∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u₁.1.grad.toSqrtAEEqFun x),
            (CFC.sqrt (Q x)).toEuclideanLin (gradient f₁ x)⟫_ℝ := by
        refine integral_congr_ae ?_
        have hg₁_mem := memDomVarLp_cfc_sqrt_gradient hEo hEb hQ_meas hQ_psd hγ hf₁
        filter_upwards [MatrixWeightedVarLp.toSqrtAEEqFun_ofFun
            (p := p) hQ_psd (gradient f₁) hg₁_mem] with x hx
        rw [hx]
      rw [hint_eq, hweak₁, hrhs_one]
      norm_num
    have hholder₁ := abs_integral_lhs_le hinf hsup u₁.1.grad g₁Q
    have hgrad_power : (domLpNorm (ennConj ∘ p) E
        (fun x ↦ ‖u₁.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal ≤
        C_base ^ ((p_max - 1) / (p_min - 1)) := by
      have hinf_fin := domEssInf_lt_top hsup
      have hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E :=
        (ENNReal.ofReal_toReal hinf_fin.ne).le
      have hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max :=
        (ENNReal.ofReal_toReal hsup.ne).ge
      have hconj_bound := domLpNorm_rpow_sub_one_le hp.out hp_min1 hinf_le hsup_le
        u₁.1.grad.toSqrtAEEqFun.aestronglyMeasurable.norm u₁.1.grad.domLpNorm_lt_top
      have hnorm_u₁ : (domLpNorm p E (fun x ↦ ‖u₁.1.grad.toSqrtAEEqFun x‖)).toReal =
          ‖u₁.1.grad‖ := rfl
      have h_abs_eq : (fun x ↦ |‖u₁.1.grad.toSqrtAEEqFun x‖| ^ ((p x).toReal - 1)) =
          fun x ↦ ‖u₁.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1) := by
        ext x; rw [abs_norm]
      rw [h_abs_eq, hnorm_u₁] at hconj_bound
      have hp_star_gt1 : 1 < neumannPExp p E u₁.1.grad := one_lt_neumannPExp hinf hsup u₁.1.grad
      have hp_star_sub1 : 0 < neumannPExp p E u₁.1.grad - 1 := sub_pos.mpr hp_star_gt1
      have hp_star_ge : p_min ≤ neumannPExp p E u₁.1.grad := by
        rw [show neumannPExp p E u₁.1.grad =
            if ‖u₁.1.grad‖ < 1 then (domEssSup p E).toReal else (domEssInf p E).toReal from rfl]
        split_ifs
        · exact hp_max_ge
        · exact le_rfl
      have hgrad_est := hGrad f₁W u₁ hu₁
      rw [hf₁W_norm, Real.one_rpow, mul_one] at hgrad_est
      have hgrad_le_base : ‖u₁.1.grad‖ ^ (neumannPExp p E u₁.1.grad - 1) ≤ C_base :=
        hgrad_est.trans (le_max_right 1 _)
      let b_star := if domLpNorm p E (fun x ↦ ‖u₁.1.grad.toSqrtAEEqFun x‖) < 1
        then p_min else p_max
      have hb_sub1_pos : 0 < b_star - 1 := by
        dsimp only [b_star]; split_ifs
        · exact hp_min_sub1
        · exact hp_max_sub1
      have hb_sub1_le : b_star - 1 ≤ p_max - 1 := by
        dsimp only [b_star]; split_ifs
        · linarith
        · exact le_rfl
      have hexp_le : (b_star - 1) / (neumannPExp p E u₁.1.grad - 1) ≤
          (p_max - 1) / (p_min - 1) := by
        calc (b_star - 1) / (neumannPExp p E u₁.1.grad - 1)
            ≤ (p_max - 1) / (neumannPExp p E u₁.1.grad - 1) :=
              div_le_div_of_nonneg_right hb_sub1_le hp_star_sub1.le
          _ ≤ (p_max - 1) / (p_min - 1) :=
              div_le_div_of_nonneg_left hp_max_sub1.le hp_min_sub1 (by linarith)
      calc (domLpNorm (ennConj ∘ p) E
              (fun x ↦ ‖u₁.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal
          ≤ ‖u₁.1.grad‖ ^ (b_star - 1) := hconj_bound
        _ = (‖u₁.1.grad‖ ^ (neumannPExp p E u₁.1.grad - 1)) ^
              ((b_star - 1) / (neumannPExp p E u₁.1.grad - 1)) := by
            rw [← Real.rpow_mul (norm_nonneg _)]
            congr 1; field_simp [hp_star_sub1.ne']
        _ ≤ C_base ^ ((b_star - 1) / (neumannPExp p E u₁.1.grad - 1)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hgrad_le_base
              (div_nonneg hb_sub1_pos.le hp_star_sub1.le)
        _ ≤ C_base ^ ((p_max - 1) / (p_min - 1)) :=
            Real.rpow_le_rpow_of_exponent_le hC_base_ge1 hexp_le
    have h1_le_scaled : 1 ≤ C₀ * (r⁻¹ * ‖gQ‖) := by
      have hg₁_norm : ‖g₁Q‖ = r⁻¹ * ‖gQ‖ := by
        rw [hg₁Q_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      calc (1 : ℝ)
          ≤ |∫ x in E, ⟪TauCeti.PDE.pLaplaceVec (p x).toReal (u₁.1.grad.toSqrtAEEqFun x),
              g₁Q.toSqrtAEEqFun x⟫_ℝ| := h1_le_lhs
        _ ≤ 4 * (domLpNorm (ennConj ∘ p) E
              (fun x ↦ ‖u₁.1.grad.toSqrtAEEqFun x‖ ^ ((p x).toReal - 1))).toReal * ‖g₁Q‖ :=
            hholder₁
        _ ≤ (4 * C_base ^ ((p_max - 1) / (p_min - 1))) * ‖g₁Q‖ := by gcongr
        _ = C₀ * (r⁻¹ * ‖gQ‖) := by rw [hg₁_norm]
    have hmul := mul_le_mul_of_nonneg_left h1_le_scaled hr_pos.le
    rw [mul_one] at hmul
    calc ‖f₀W‖ = r := rfl
      _ ≤ r * (C₀ * (r⁻¹ * ‖gQ‖)) := hmul
      _ = C₀ * ‖gQ‖ := by
          have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
          calc r * (C₀ * (r⁻¹ * ‖gQ‖)) = C₀ * ((r * r⁻¹) * ‖gQ‖) := by ring
            _ = C₀ * ‖gQ‖ := by rw [this, one_mul]

end NeumannToPoincare

end Papers.arxiv_2108_09514
