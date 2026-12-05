module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: F.
   Bakharev, A. Enin, Yu. Petrova, N. Rastegaev, "Impact of dissipation ratio on vanishing viscosity
   solutions of the Riemann problem for chemical flooding model", arXiv:2111.15001,
   https://arxiv.org/abs/2111.15001, DOI: https://doi.org/10.1142/S0219891623500121. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2111_15001.OrbitAndSlope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.LiminfLimsup
/-! # Critical-Point Linearization and Trajectory Dichotomy (`\label{rm:critical_points}`, Prop 1)
Formalizes Remark `\label{rm:critical_points}` (`04-Dyn-system.tex` §4.2.1) and Proposition 1 A, C
(`04-Dyn-system.tex` §4.3, `06-Appendix.tex` Appendix A; Type 0 sharpness in
`README.md#formalization-notes`). -/
open Filter Metric Set Topology
noncomputable section
public section
namespace Papers.arxiv_2111_15001
/-- Upper-triangular Jacobian `\label{rm:critical_points}` at `(s₀, c₀) ∈ [0, 1] × {c±}`. -/
@[expose] def critLin (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let d₁ := adsorptionChordSlope a cMinus cPlus; LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (((partialS f s₀ c₀ - v) * z.1 + partialC f s₀ c₀ * z.2) / A (s₀, c₀),
        κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c₀) * z.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp [Prod.fst_add, Prod.snd_add]; ring)
        (by simp [Prod.snd_add]; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring) }
theorem critLin_apply (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ : ℝ) (z : ℝ × ℝ) : critLin sys f a A cMinus cPlus κ v s₀ c₀ z =
      (((partialS f s₀ c₀ - v) * z.1 + partialC f s₀ c₀ * z.2) / A (s₀, c₀),
        κ⁻¹ * cFactor sys (adsorptionChordSlope a cMinus cPlus) v *
          (adsorptionChordSlope a cMinus cPlus - derivWithin a (Icc 0 1) c₀) * z.2) := rfl
private lemma fderiv_extendFlux_eq {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f) {s₀ c₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1) (z : ℝ × ℝ) :
    fderiv ℝ (extendFlux f) (s₀, c₀) z = partialS f s₀ c₀ * z.1 + partialC f s₀ c₀ * z.2 := by
  have hdiff := (contDiff_extendFlux hf.1).differentiable (by decide) (s₀, c₀)
  have h1 : HasDerivAt (fun t ↦ extendFlux f (t, c₀)) (fderiv ℝ (extendFlux f) (s₀, c₀) (1, 0))
      s₀ := by simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp s₀
    ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ c₀))).hasDerivAt
  have h2 : HasDerivAt (fun y ↦ extendFlux f (s₀, y)) (fderiv ℝ (extendFlux f) (s₀, c₀) (0, 1))
      c₀ := by simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp c₀
    ((hasDerivAt_const c₀ s₀).prodMk (hasDerivAt_id c₀))).hasDerivAt
  have hs := (h1.hasDerivWithinAt.congr (fun _ ht ↦ (extendFlux_eq_on ⟨ht, hc₀⟩).symm)
    (extendFlux_eq_on ⟨hs₀, hc₀⟩).symm).derivWithin (uniqueDiffOn_Icc zero_lt_one s₀ hs₀)
  have hc := (h2.hasDerivWithinAt.congr (fun _ hy ↦ (extendFlux_eq_on ⟨hs₀, hy⟩).symm)
    (extendFlux_eq_on ⟨hs₀, hc₀⟩).symm).derivWithin (uniqueDiffOn_Icc zero_lt_one c₀ hc₀)
  conv_lhs => rw [show z = z.1 • (1, 0) + z.2 • (0, 1) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hs, ← hc, partialS_apply,
    partialC_apply]; ring
/-- On `[0, 1] × {c±}` solving `f(s₀, c₀) = v(s₀ + d₁)`, `extVectorField` is `0` with `critLin`. -/
theorem hasFDerivAt_extVectorField_at_crit (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (κ v : ℝ) {s₀ c₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hc₀ : c₀ = cPlus ∨ c₀ = cMinus)
    (heq : f (s₀, c₀) = v * (s₀ + adsorptionChordSlope a cMinus cPlus)) :
    extVectorField sys f a A hA cMinus cPlus κ v (s₀, c₀) = 0 ∧
      HasFDerivAt (extVectorField sys f a A hA cMinus cPlus κ v)
        (critLin sys f a A cMinus cPlus κ v s₀ c₀) (s₀, c₀) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; set d₂ := adsorptionIntercept a cMinus cPlus
  have hc₀_Icc : c₀ ∈ Icc (0 : ℝ) 1 :=
    hc₀.elim (fun h ↦ h ▸ ⟨hcP0, hcPM.le.trans hcM1⟩) (fun h ↦ h ▸ ⟨hcP0.trans hcPM.le, hcM1⟩)
  have hch₀ : d₁ * c₀ - d₂ - a c₀ = 0 := by
    rcases hc₀ with rfl | rfl <;> simp [d₁, d₂, adsorptionChordSlope_apply,
      adsorptionIntercept_apply] <;> have := sub_ne_zero.mpr hcPM.ne' <;> grind
  have hp : (s₀, c₀) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hs₀, hc₀_Icc⟩
  refine ⟨by
    rw [extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v hp, systemField_def]
    exact Prod.ext (by change (f (s₀, c₀) - v * (s₀ + d₁)) / A (s₀, c₀) = 0; rw [heq, sub_self,
      zero_div]) (by simp only [Prod.snd_zero, d₁, d₂] at hch₀ ⊢; rw [hch₀, mul_zero]), ?_⟩
  let w : ℝ × ℝ → ℝ := fun p ↦ unitBump p.1 * unitBump p.2 * (extCapillaryFn A hA p)⁻¹
  let num : ℝ × ℝ → ℝ := fun p ↦ extendFlux f p - v * (p.1 + d₁)
  have hb : ContDiff ℝ 1 unitBump := unitBump.contDiff (n := (1 : ℕ∞))
  have hw_diff : DifferentiableAt ℝ w (s₀, c₀) :=
    (((hb.comp contDiff_fst).mul (hb.comp contDiff_snd)).mul ((contDiff_extCapillaryFn hA).inv
      fun p ↦ (extCapillaryFn_pos hA p).ne')).differentiable one_ne_zero (s₀, c₀)
  have hnum : HasFDerivAt num
      (fderiv ℝ (extendFlux f) (s₀, c₀) - v • ContinuousLinearMap.fst ℝ ℝ ℝ) (s₀, c₀) :=
    ((contDiff_extendFlux hf.1).differentiable (by decide) (s₀, c₀)).hasFDerivAt.sub (by
      simpa [smul_eq_mul] using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add
        (hasFDerivAt_const d₁ (s₀, c₀))).const_mul v)
  have hm : HasFDerivAt (fun p ↦ w p * num p) ((A (s₀, c₀))⁻¹ •
      (fderiv ℝ (extendFlux f) (s₀, c₀) - v • ContinuousLinearMap.fst ℝ ℝ ℝ)) (s₀, c₀) :=
    (hw_diff.hasFDerivAt.mul hnum).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp [w, num, extendFlux_eq_on hp, heq, unitBump_eq_one_Icc hs₀,
        unitBump_eq_one_Icc hc₀_Icc, extCapillaryFn_eq_on hA hp, smul_eq_mul])
  rw [show (fun p ↦ w p * num p) = fun p ↦ unitBump p.1 * unitBump p.2 *
    (num p / extCapillaryFn A hA p) from funext fun p ↦ by dsimp [w]; ring] at hm
  have ha_d := (contDiff_extendAdsorption ha.1).differentiable (by decide) c₀
  have ha_eq := ((ha_d.hasDerivAt.hasDerivWithinAt.congr
    (fun _ hy ↦ (extendAdsorption_eq_on hy).symm) (extendAdsorption_eq_on hc₀_Icc).symm).derivWithin
    (uniqueDiffOn_Icc zero_lt_one c₀ hc₀_Icc)).symm
  have hc1 : HasDerivAt (extCField a cMinus cPlus) (d₁ - derivWithin a (Icc 0 1) c₀) c₀ :=
    ((hb.differentiable one_ne_zero c₀).hasDerivAt.mul
      ((((hasDerivAt_id c₀).const_mul d₁).sub_const d₂).sub ha_d.hasDerivAt)).congr_deriv
      (by simp [unitBump_eq_one_Icc hc₀_Icc, extendAdsorption_eq_on hc₀_Icc, hch₀, ha_eq])
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ κ⁻¹ * cFactor sys d₁ v * extCField a cMinus cPlus p.2)
      ((κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c₀)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (s₀, c₀) := by
    refine ((hc1.const_mul (κ⁻¹ * cFactor sys d₁ v)).hasFDerivAt.comp (s₀, c₀)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
    change z.2 * (κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c₀)) =
      κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c₀) * z.2; ring
  refine (hm.prodMk hsnd).congr_fderiv (ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ rfl)
  change ((A (s₀, c₀))⁻¹ * (fderiv ℝ (extendFlux f) (s₀, c₀) z - v * z.1)) =
    ((partialS f s₀ c₀ - v) * z.1 + partialC f s₀ c₀ * z.2) / A (s₀, c₀)
  rw [fderiv_extendFlux_eq hf hs₀ hc₀_Icc z, div_eq_inv_mul]; ring
/-- Exact eigenpair formulas for `critLin`. -/
theorem critLin_eigenpairs (sys : SystemKind) (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (cMinus cPlus κ v s₀ c₀ : ℝ) :
    let d₁ := adsorptionChordSlope a cMinus cPlus; let eigS := (partialS f s₀ c₀ - v) / A (s₀, c₀)
    let eigC := κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c₀)
    let β := partialC f s₀ c₀ / A (s₀, c₀)
    critLin sys f a A cMinus cPlus κ v s₀ c₀ (1, 0) = eigS • (1, 0) ∧
      (eigS ≠ eigC → critLin sys f a A cMinus cPlus κ v s₀ c₀ (β / (eigC - eigS), 1) =
        eigC • (β / (eigC - eigS), 1)) := by
  intro d₁ eigS eigC β
  refine ⟨by apply Prod.ext <;> simp [critLin_apply, eigS, smul_eq_mul], fun hne ↦ Prod.ext ?_ rfl⟩
  change ((partialS f s₀ c₀ - v) * (β / (eigC - eigS)) + partialC f s₀ c₀ * 1) / A (s₀, c₀) =
    eigC * (β / (eigC - eigS))
  rw [show ((partialS f s₀ c₀ - v) * (β / (eigC - eigS)) + partialC f s₀ c₀ * 1) / A (s₀, c₀) =
    eigS * (β / (eigC - eigS)) + β by dsimp only [eigS, β]; ring]
  (conv_lhs => arg 2; rw [← mul_div_cancel₀ β (sub_ne_zero.mpr hne.symm)]); ring
/-- **Remark**: eigenvalue signs at `u₁,₂±(v)` and `v = vTan`. -/
theorem critical_points_eigenvalues (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    let eigS := fun s c ↦ (partialS f s c - v) / A (s, c)
    let eigC := fun c ↦ κ⁻¹ * cFactor sys d₁ v * (d₁ - derivWithin a (Icc 0 1) c)
    (0 < eigC cMinus ∧ eigC cPlus < 0) ∧
      (v < vTan f d₁ cMinus → 0 < eigS (sLower f d₁ cMinus v) cMinus) ∧
      (1 / (1 + d₁) ≤ v → v < vTan f d₁ cMinus → eigS (sUpper f d₁ cMinus v) cMinus < 0) ∧
      (v < vTan f d₁ cPlus → 0 < eigS (sLower f d₁ cPlus v) cPlus) ∧
      (1 / (1 + d₁) ≤ v → v < vTan f d₁ cPlus → eigS (sUpper f d₁ cPlus v) cPlus < 0) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, v = vTan f d₁ c → eigS (sTan f d₁ c) c = 0) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; obtain ⟨hd1, _, hdM, hdP⟩ :=
    adsorption_chord_inequalities ha hcP0 hcPM hcM1
  have hfac := mul_pos (inv_pos.mpr hκ) (cFactor_pos sys hd1 hv)
  have hL : ∀ {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1), v < vTan f d₁ c →
      0 < (partialS f (sLower f d₁ c v) c - v) / A (sLower f d₁ c v, c) := fun {c} hc hvc ↦ by
    have h := sLower_spec hf hd1 hc hv hvc.le; exact div_pos (sub_pos.mpr (h.2.2.2.2.1 hvc).2)
      (hA.2 _ ⟨⟨h.1.1.le, h.1.2.trans (raySlope_unimodal hf hd1 hc).1.2.le⟩, hc⟩)
  have hU : ∀ {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1), 1 / (1 + d₁) ≤ v → v < vTan f d₁ c →
      (partialS f (sUpper f d₁ c v) c - v) / A (sUpper f d₁ c v, c) < 0 := fun {c} hc hv1 hvc ↦ by
    have h := sUpper_spec hf hd1 hc hv1 hvc.le; exact div_neg_of_neg_of_pos
      (sub_neg.mpr (h.2.2.2.2.2.1 hvc).2)
      (hA.2 _ ⟨(Icc_subset_Icc_left (raySlope_unimodal hf hd1 hc).1.1.le) h.1, hc⟩)
  refine ⟨⟨mul_pos hfac (sub_pos.mpr hdM), mul_neg_of_pos_of_neg hfac (sub_neg.mpr hdP)⟩,
    hL ⟨hcP0.trans hcPM.le, hcM1⟩, hU ⟨hcP0.trans hcPM.le, hcM1⟩,
    hL ⟨hcP0, hcPM.le.trans hcM1⟩, hU ⟨hcP0, hcPM.le.trans hcM1⟩, fun c hc hveq ↦ ?_⟩
  obtain ⟨hst, hN, _, _, _, _, hvT⟩ := raySlope_unimodal hf hd1 hc; dsimp only [d₁] at *
  rw [rayNumer_apply, show f (sTan f (adsorptionChordSlope a cMinus cPlus) c, c) =
    v * (sTan f (adsorptionChordSlope a cMinus cPlus) c + adsorptionChordSlope a cMinus cPlus) by
    rw [hveq, hvT, raySlope_apply, div_mul_cancel₀ _ (by linarith [hst.1])]] at hN
  have hmul : (partialS f (sTan f (adsorptionChordSlope a cMinus cPlus) c) c - v) *
      (sTan f (adsorptionChordSlope a cMinus cPlus) c + adsorptionChordSlope a cMinus cPlus) =
      0 := by linarith
  have hps := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by linarith [hst.1]))
  change (partialS f _ c - v) / A _ = 0; rw [hps, sub_self, zero_div]
private lemma exists_last_le_on_Icc {g : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a ≤ y) (hb : y < g b) :
    ∃ t₀ ∈ Ico a b, g t₀ = y ∧ ∀ t ∈ Ioc t₀ b, y < g t := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Iic y; have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  obtain ⟨u, hu_closed, hpre⟩ := continuousOn_iff_isClosed.mp hg (Iic y) isClosed_Iic
  have hS_closed : IsClosed S := by
    change IsClosed (Icc a b ∩ _); rw [inter_comm, hpre]; exact hu_closed.inter isClosed_Icc
  set t₀ := sSup S; have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, ha⟩ hS_bdd
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦
    hb.not_ge (by have := ht₀_mem.2; rwa [mem_preimage, mem_Iic, h] at this)
  have hgt : ∀ t ∈ Ioc t₀ b, y < g t := fun t ht ↦ not_le.mp fun hle ↦
    ht.1.not_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  refine ⟨t₀, ⟨ht₀_mem.1.1, ht₀_lt⟩, le_antisymm ht₀_mem.2 ?_, hgt⟩; by_contra hlt; push Not at hlt
  obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ :=
    ((isConnected_Icc ht₀_lt.le).image g (hg.mono (Icc_subset_Icc_left ht₀_mem.1.1))).Icc_subset
      (mem_image_of_mem g (left_mem_Icc.mpr ht₀_lt.le))
      (mem_image_of_mem g (right_mem_Icc.mpr ht₀_lt.le)) ⟨hlt.le, hb.le⟩
  exact (hgt t₁ ⟨lt_of_le_of_ne ht₁_Icc.1 fun h ↦ by rw [← h] at ht₁_eq; linarith,
    ht₁_Icc.2⟩).ne' ht₁_eq
private lemma exists_first_ge_on_Icc {g : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a < y) (hb : y ≤ g b) :
    ∃ t₀ ∈ Ioc a b, g t₀ = y ∧ ∀ t ∈ Ico a t₀, g t < y := by
  have hneg : ContinuousOn (fun x ↦ -g (a + b - x)) (Icc a b) :=
    (hg.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
      ⟨by change a ≤ a + b - x; linarith [hx.2], by change a + b - x ≤ b; linarith [hx.1]⟩).neg
  obtain ⟨s₀, hs₀, heq, hafter⟩ := exists_last_le_on_Icc (y := -y) hab hneg
    (by rw [add_sub_cancel_left]; linarith) (by rw [add_sub_cancel_right]; linarith)
  refine ⟨a + b - s₀, ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩, by linarith, fun t ht ↦ ?_⟩
  have h1 : -y < -g (a + b - (a + b - t)) :=
    hafter (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩; rw [sub_sub_cancel] at h1; linarith
private lemma continuous_traj_time (sys : SystemKind) {f A : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) (p₀ : ℝ × ℝ) :
    Continuous (traj sys hf ha hA cMinus cPlus κ v p₀) :=
  (continuous_traj_arg sys hf ha hA cMinus cPlus κ v).comp (continuous_const.prodMk continuous_id)
private lemma traj_fst_hasDerivAt (sys : SystemKind) {f A : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    (hA : CapillaryAssumptions A) (cMinus cPlus κ v : ℝ) (p₀ : ℝ × ℝ) (ξ : ℝ)
    (hmem : traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ t).1)
      ((f (traj sys hf ha hA cMinus cPlus κ v p₀ ξ) -
        v * ((traj sys hf ha hA cMinus cPlus κ v p₀ ξ).1 + adsorptionChordSlope a cMinus cPlus)) /
        A (traj sys hf ha hA cMinus cPlus κ v p₀ ξ)) ξ := by
  let q := traj sys hf ha hA cMinus cPlus κ v p₀ ξ
  have heq : (extVectorField sys f a A hA cMinus cPlus κ v q).1 =
      (f q - v * (q.1 + adsorptionChordSlope a cMinus cPlus)) / A q := by
    rw [extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v hmem, systemField_def]
  rw [← heq]; convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
    (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v p₀ ξ) <;> rfl
private lemma traj_fst_pos_of_nonpos (sys : SystemKind) {f A : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀1 : 0 < p₀.1) (hp₀2 : p₀.2 ∈ Ioo cPlus cMinus) {ξ : ℝ}
    (hξ : ξ ≤ 0) : 0 < (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).1 := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 (hp₀2.1.trans hp₀2.2) hcM1).1
  set s : ℝ → ℝ := fun t ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ t).1
  have hs_cont : Continuous s :=
    continuous_fst.comp (continuous_traj_time sys hf ha hA cMinus cPlus κ v p₀)
  by_contra hle; push Not at hle; obtain ⟨t₀, ht₀, hs_t₀, hpos_after⟩ :=
    exists_last_le_on_Icc hξ hs_cont.continuousOn hle (by simpa [s] using hp₀1)
  have hc_t₀ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v hp₀2 t₀
  have hc_01 : _ ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc_t₀.1.le, hc_t₀.2.le.trans hcM1⟩
  have hp_mem : traj sys hf ha hA cMinus cPlus κ v p₀ t₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨by change s t₀ ∈ Icc (0 : ℝ) 1; rw [hs_t₀]; exact left_mem_Icc.mpr zero_le_one, hc_01⟩
  have hderiv := traj_fst_hasDerivAt sys hf ha hA cMinus cPlus κ v p₀ t₀ hp_mem
  have hp : traj sys hf ha hA cMinus cPlus κ v p₀ t₀ =
      (0, (traj sys hf ha hA cMinus cPlus κ v p₀ t₀).2) := Prod.ext hs_t₀ rfl
  have hd_neg : (f (traj sys hf ha hA cMinus cPlus κ v p₀ t₀) -
      v * ((traj sys hf ha hA cMinus cPlus κ v p₀ t₀).1 + adsorptionChordSlope a cMinus cPlus)) /
      A (traj sys hf ha hA cMinus cPlus κ v p₀ t₀) < 0 := by
    change (f _ - v * (s t₀ + _)) / A _ < 0; rw [hp, (hf.2.1 _ hc_01).1, hs_t₀, zero_add, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hv hd1)) (hp ▸ hA.2 _ hp_mem)
  obtain ⟨h, hh_pos, hh_neg, hh_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi 0))
    (((hderiv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).eventually
      (Iio_mem_nhds hd_neg)).and (nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.mpr ht₀.2))))).exists
  linarith [hs_t₀, neg_of_mul_neg_right hh_neg (inv_pos.mpr hh_pos).le,
    hpos_after (t₀ + h) ⟨by linarith, by linarith⟩]
/-- When `v = 1 / (1 + d₁)`, `{1} × (c⁺, c⁻)` is invariant under the flow (`Type 0-I` border). -/
theorem traj_one_c_of_eq_one_div (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus)
    (hv : v = 1 / (1 + adsorptionChordSlope a cMinus cPlus)) (ξ : ℝ) :
    (traj sys hf ha hA cMinus cPlus κ v (1, c₀) ξ).1 = 1 := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 (hc₀.1.trans hc₀.2) hcM1).1
  set d₁ := adsorptionChordSlope a cMinus cPlus; set α := κ⁻¹ * cFactor sys d₁ v
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (1, cFlow a ha cMinus cPlus c₀ (α * t))
  have hγ₁_mem : ∀ t : ℝ, γ₁ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun t ↦ by
    have hc := cFlow_mem_Ioo ha hcP0 hcM1 hc₀ (α * t)
    exact ⟨right_mem_Icc.mpr zero_le_one, hcP0.trans hc.1.le, hc.2.le.trans hcM1⟩
  have hγ₁_d : ∀ t, HasDerivAt γ₁ (systemField sys f a A cMinus cPlus κ v (γ₁ t)) t := fun t ↦ by
    have h2 : HasDerivAt (fun x ↦ cFlow a ha cMinus cPlus c₀ (α * x))
        (α * extCField a cMinus cPlus (cFlow a ha cMinus cPlus c₀ (α * t))) t := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using
        (hasDerivAt_cFlow a ha cMinus cPlus c₀ (α * t)).scomp t ((hasDerivAt_id t).const_mul α)
    have h12 : HasDerivAt γ₁ (0, α * extCField a cMinus cPlus (γ₁ t).2) t := by
      simpa [γ₁] using ((hasDerivAt_const t (1 : ℝ)).hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
    refine h12.congr_deriv ?_; rw [systemField_def]; refine Prod.ext ?_ (by
      change α * extCField _ _ _ (γ₁ t).2 = _; rw [extCField_eq_on (hγ₁_mem t).2])
    change (0 : ℝ) = (f (1, (γ₁ t).2) - v * (1 + d₁)) / A (1, (γ₁ t).2)
    rw [(hf.2.1 _ (hγ₁_mem t).2).2, hv, one_div_mul_cancel (by linarith), sub_self, zero_div]
  have heq := eq_traj_of_mem_Icc sys hf ha hA (a₀ := min 0 ξ) (b₀ := max 0 ξ)
    ⟨min_le_left 0 ξ, le_max_left 0 ξ⟩ (fun t _ ↦ hγ₁_mem t)
    (fun t _ ↦ (hγ₁_d t).hasDerivWithinAt) ⟨min_le_right 0 ξ, le_max_right 0 ξ⟩
  simp only [γ₁, mul_zero, cFlow_zero, sub_zero] at heq; exact congrArg Prod.fst heq.symm
/-- For `1 / (1 + d₁) ≤ v`, trajectories starting in `Ω` never reach `{s = 1}` for `ξ ≥ 0`. -/
theorem traj_fst_lt_one_of_nonneg (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcM1 : cMinus ≤ 1) (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ omega cPlus cMinus) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).1 < 1 := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 (hp₀.2.1.trans hp₀.2.2) hcM1).1
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set s : ℝ → ℝ := fun t ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ t).1
  have hs_cont : Continuous s :=
    continuous_fst.comp (continuous_traj_time sys hf ha hA cMinus cPlus κ v p₀)
  by_contra hge; push Not at hge; obtain ⟨t₀, ht₀, hs_t₀, hlt_before⟩ :=
    exists_first_ge_on_Icc hξ hs_cont.continuousOn (by simpa [s] using hp₀.1.2) hge
  have hc_t₀ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v hp₀.2 t₀
  have hpt : traj sys hf ha hA cMinus cPlus κ v p₀ t₀ =
      (1, (traj sys hf ha hA cMinus cPlus κ v p₀ t₀).2) := Prod.ext hs_t₀ rfl
  rcases eq_or_lt_of_le hv1 with hveq | hvgt
  · have hp1 : p₀.1 = 1 := by
      rw [show p₀ = traj sys hf ha hA cMinus cPlus κ v (1, (traj sys hf ha hA cMinus cPlus κ v
        p₀ t₀).2) (-t₀) by rw [← hpt, ← traj_add, add_neg_cancel, traj_zero]]
      exact traj_one_c_of_eq_one_div sys hf ha hA hcP0 hcM1 hc_t₀ hveq.symm (-t₀)
    linarith [hp₀.1.2]
  · have hc_01 : _ ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc_t₀.1.le, hc_t₀.2.le.trans hcM1⟩
    have hp_mem : traj sys hf ha hA cMinus cPlus κ v p₀ t₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨by change s t₀ ∈ Icc (0 : ℝ) 1; rw [hs_t₀]; exact right_mem_Icc.mpr zero_le_one, hc_01⟩
    have hderiv := traj_fst_hasDerivAt sys hf ha hA cMinus cPlus κ v p₀ t₀ hp_mem
    have hd_neg : (f (traj sys hf ha hA cMinus cPlus κ v p₀ t₀) -
        v * ((traj sys hf ha hA cMinus cPlus κ v p₀ t₀).1 + d₁)) /
        A (traj sys hf ha hA cMinus cPlus κ v p₀ t₀) < 0 := by
      change (f _ - v * (s t₀ + d₁)) / A _ < 0; rw [hpt, (hf.2.1 _ hc_01).2, hs_t₀]
      exact div_neg_of_neg_of_pos (by linarith [(div_lt_iff₀ (by linarith)).mp hvgt])
        (hpt ▸ hA.2 _ hp_mem)
    obtain ⟨h, hh_neg, hh_slope, hh_gt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio 0))
      (((hderiv.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE 0)).eventually (Iio_mem_nhds
        hd_neg)).and (nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr ht₀.1))))).exists
    linarith [hs_t₀, pos_of_mul_neg_right hh_slope (inv_lt_zero.mpr hh_neg).le,
      hlt_before (t₀ + h) ⟨by linarith, by linarith⟩]
/-- **Proposition 1 A** (`04-Dyn-system.tex` §4.3): `C¹` smoothness and continuity of `traj`. -/
theorem prop1_A (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    (cMinus cPlus : ℝ) :
    (∀ κ v : ℝ, 0 < κ → 0 < v → ∀ p₀ ∈ omega cPlus cMinus,
      ContDiff ℝ 1 (traj sys hf ha hA cMinus cPlus κ v p₀) ∧
        traj sys hf ha hA cMinus cPlus κ v p₀ 0 = p₀ ∧
        (∀ ξ : ℝ, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
          HasDerivAt (traj sys hf ha hA cMinus cPlus κ v p₀)
            (systemField sys f a A cMinus cPlus κ v (traj sys hf ha hA cMinus cPlus κ v p₀ ξ)) ξ)) ∧
      ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦
        traj sys hf ha hA cMinus cPlus q.1.1 q.1.2 q.2.1 q.2.2)
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (univ ×ˢ univ)) := by
  refine ⟨fun κ v _ _ p₀ _ ↦ ⟨contDiff_one_iff_deriv.mpr ⟨fun ξ ↦
    (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v p₀ ξ).differentiableAt, ?_⟩,
    traj_zero sys hf ha hA cMinus cPlus κ v p₀, fun ξ hmem ↦ ?_⟩,
    continuousOn_traj sys hf ha hA cMinus cPlus⟩
  · rw [show deriv (traj sys hf ha hA cMinus cPlus κ v p₀) = fun ξ ↦
      extVectorField sys f a A hA cMinus cPlus κ v (traj sys hf ha hA cMinus cPlus κ v p₀ ξ) from
      funext fun ξ ↦ (hasDerivAt_traj sys hf ha hA cMinus cPlus κ v p₀ ξ).deriv]
    exact (contDiff_extVectorField sys hf ha hA cMinus cPlus κ v).continuous.comp
      (continuous_traj_time sys hf ha hA cMinus cPlus κ v p₀)
  · have h := hasDerivAt_traj sys hf ha hA cMinus cPlus κ v p₀ ξ
    rwa [extVectorField_eq_systemField_of_mem sys f a hA cMinus cPlus κ v hmem] at h
private lemma exists_nonroot_in_Ioo {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f) {d₁ c v : ℝ}
    (hd1 : 0 < d₁) (hc : c ∈ Icc (0 : ℝ) 1) (hv : 0 < v) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hab : a < b) : ∃ s ∈ Ioo a b, f (s, c) ≠ v * (s + d₁) := by
  let x₁ := (3 * a + b) / 4; let x₂ := (a + b) / 2; let x₃ := (a + 3 * b) / 4
  have hx₁ : x₁ ∈ Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hx₃ : x₃ ∈ Ioo a b := ⟨by dsimp [x₃]; linarith, by dsimp [x₃]; linarith⟩
  have hsub : Ioo a b ⊆ Icc 0 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hb1)
  by_contra hall; push Not at hall
  have hr1 := nullcline_slice_dichotomy hf hd1 hc hv (hsub hx₁) (hall x₁ hx₁)
  have hr2 := nullcline_slice_dichotomy hf hd1 hc hv (hsub hx₂) (hall x₂ hx₂)
  have hr3 := nullcline_slice_dichotomy hf hd1 hc hv (hsub hx₃) (hall x₃ hx₃)
  have ⟨h12, h23⟩ : x₁ < x₂ ∧ x₂ < x₃ := ⟨by dsimp [x₁, x₂]; linarith, by dsimp [x₂, x₃]; linarith⟩
  have hvt0 := one_div_one_add_lt_vTan hf hd1 hc
  rcases hr1 with ⟨_, _⟩ | ⟨_, _, e1⟩ | ⟨_, _⟩ <;>
    rcases hr2 with ⟨_, _⟩ | ⟨_, _, e2⟩ | ⟨_, _⟩ <;> try linarith
  rcases hr3 with ⟨_, _⟩ | ⟨_, _, e3⟩ | ⟨_, _⟩ <;> try linarith
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> linarith
private lemma not_crossing_of_sign_deriv {g : ℝ → ℝ} {δ₂ s₀ r τ : ℝ} (hδ₂ : 0 < δ₂) (hr : 0 < r)
    (hτ : τ = 1 ∨ τ = -1) (hg_diff : ∀ t ∈ Ioc 0 δ₂, HasDerivAt g (deriv g t) t)
    (hsl : ∀ t ∈ Ioc 0 δ₂, |g t - s₀| ≤ r → 0 < τ * deriv g t) (hlo : ∃ᶠ t in 𝓝[>] 0, g t < s₀ - r)
    (hhi : ∃ᶠ t in 𝓝[>] 0, s₀ + r < g t) : False := by
  let u : ℝ → ℝ := fun t ↦ τ * g t; let y₀ := τ * s₀
  have hu_lo : ∃ᶠ t in 𝓝[>] 0, u t < y₀ - r := hτ.elim
    (fun h ↦ hlo.mono fun _ ht ↦ by simp [u, y₀, h]; linarith)
    (fun h ↦ hhi.mono fun _ ht ↦ by simp [u, y₀, h]; linarith)
  have hu_hi : ∃ᶠ t in 𝓝[>] 0, y₀ + r < u t := hτ.elim
    (fun h ↦ hhi.mono fun _ ht ↦ by simp [u, y₀, h]; linarith)
    (fun h ↦ hlo.mono fun _ ht ↦ by simp [u, y₀, h]; linarith)
  have hev : ∀ {b : ℝ}, 0 < b → ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 b := fun hb ↦
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb))
  obtain ⟨t₂, _, ht₂⟩ := (hu_hi.and_eventually (hev hδ₂)).exists
  obtain ⟨t₁, ht₁_lo, ht₁⟩ := (hu_lo.and_eventually (hev ht₂.1)).exists
  obtain ⟨t₀, ht₀_hi, ht₀⟩ := (hu_hi.and_eventually (hev ht₁.1)).exists
  have hsub : Icc t₀ t₁ ⊆ Ioc 0 δ₂ := fun _ hx ↦
    ⟨ht₀.1.trans_le hx.1, hx.2.trans (ht₁.2.le.trans ht₂.2.le)⟩
  have hu_c : ContinuousOn (fun x ↦ -u x) (Icc t₀ t₁) := ContinuousOn.neg fun x hx ↦
    ((hg_diff x (hsub hx)).const_mul τ).continuousAt.continuousWithinAt
  obtain ⟨xStar, hx_Ico, hux_eq, hafter⟩ :=
    exists_last_le_on_Icc (y := -y₀) ht₀.2.le hu_c (by linarith) (by linarith)
  have hg0 : g xStar = s₀ := by rcases hτ with rfl | rfl <;> dsimp [u, y₀] at hux_eq <;> linarith
  have hx_mem : xStar ∈ Ioc 0 δ₂ := hsub ⟨hx_Ico.1, hx_Ico.2.le⟩
  have hd_pos := hsl xStar hx_mem (by rw [hg0, sub_self, abs_zero]; exact hr.le)
  obtain ⟨h, hh_pos, hh_sl, hh_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi 0))
    (((((hg_diff xStar hx_mem).const_mul τ).tendsto_slope_zero.mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))).eventually (Ioi_mem_nhds hd_pos)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hx_Ico.2))))).exists
  linarith [hux_eq, hafter (xStar + h) ⟨by linarith, by linarith⟩,
    pos_of_mul_pos_right hh_sl (inv_pos.mpr hh_pos).le]
private lemma not_log_blowup_sign {g : ℝ → ℝ} {δ₃ c₀ τ : ℝ} (hδ₃ : 0 < δ₃) (hc₀ : 0 < c₀)
    (hτ : τ = 1 ∨ τ = -1) (hg_bd : ∀ t ∈ Ioc 0 δ₃, g t ∈ Ioo (0 : ℝ) 1)
    (hg_der : ∀ t ∈ Ioc 0 δ₃, HasDerivAt g (deriv g t) t)
    (hsl : ∀ t ∈ Ioc 0 δ₃, c₀ / t ≤ τ * deriv g t) : False := by
  let u : ℝ → ℝ := fun t ↦ τ * g t
  have hmono_pt : ∀ t ∈ Ioo 0 δ₃, u t - c₀ * Real.log t ≤ u δ₃ - c₀ * Real.log δ₃ := fun t ht ↦ by
    have hφ : ∀ x ∈ Icc t δ₃, HasDerivAt (fun x ↦ u x - c₀ * Real.log x)
        (τ * deriv g x - c₀ * x⁻¹) x := fun x hx ↦
      ((hg_der x ⟨ht.1.trans_le hx.1, hx.2⟩).const_mul τ).sub
        ((Real.hasDerivAt_log (ht.1.trans_le hx.1).ne').const_mul c₀)
    exact monotoneOn_of_deriv_nonneg (convex_Icc t δ₃)
      (fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact
        (hφ x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hφ x (Ioo_subset_Icc_self hx)).deriv]
        have h1 := hsl x ⟨ht.1.trans hx.1, hx.2.le⟩; rw [div_eq_mul_inv] at h1; linarith)
      (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le) ht.2.le
  obtain ⟨t, ht_log, ht_Ioo⟩ := ((Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot ((-1 - u δ₃ + c₀ * Real.log δ₃) / c₀))).and
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ₃)))).exists
  have h1 := hg_bd t ⟨ht_Ioo.1, ht_Ioo.2.le⟩
  have hu_ge : -1 ≤ u t := by rcases hτ with rfl | rfl <;> dsimp [u] <;> linarith [h1.1, h1.2]
  linarith [hmono_pt t ht_Ioo, mul_comm (Real.log t) c₀ ▸ (lt_div_iff₀ hc₀).mp ht_log]
private lemma orbitS_limit_at_boundary (sys : SystemKind) {f A : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    (hA : CapillaryAssumptions A) {cPlus cMinus κ v s₀ c₀ δ σ cB : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hδ : 0 < δ)
    (hc_mode : cB = cPlus ∧ σ = -1 ∧ c₀ - cPlus = δ ∨ cB = cMinus ∧ σ = 1 ∧ cMinus - c₀ = δ)
    (hS_Ioo : ∀ t ∈ Ioc 0 δ,
      orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ (cB - σ * t) ∈ Ioo (0 : ℝ) 1) :
    ∃ sLim ∈ Icc (0 : ℝ) 1, f (sLim, cB) = v * (sLim + adsorptionChordSlope a cMinus cPlus) ∧
      Tendsto (fun t ↦ orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ (cB - σ * t))
        (𝓝[>] 0) (𝓝 sLim) := by
  obtain ⟨hd1, hchord, _⟩ := adsorption_chord_inequalities ha hcP0 hcPM hcM1
  obtain ⟨mA, MA, hmA, hAbd⟩ := exists_bounds_of_capillaryAssumptions hA
  have hMA_pos : 0 < MA := lt_of_lt_of_le hmA
    ((hAbd (0, 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩).1.trans
      (hAbd (0, 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩).2)
  set d₁ := adsorptionChordSlope a cMinus cPlus; set d₂ := adsorptionIntercept a cMinus cPlus
  let ψ : ℝ → ℝ := fun c ↦ extendAdsorption a c - d₁ * c + d₂
  have hψ_cd : ContDiff ℝ 1 ψ := (((contDiff_extendAdsorption ha.1).of_le one_le_two).sub
    (contDiff_const.mul contDiff_id)).add contDiff_const
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, zero_le_one⟩ :
    (Icc (0 : ℝ) 1).Nonempty) (hψ_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  set L := ‖fderiv ℝ ψ x_max‖ + 1; have hL : 0 < L := by dsimp [L]; positivity
  have hψ_eq : ∀ c ∈ Icc (0 : ℝ) 1, ψ c = a c - d₁ * c + d₂ :=
    fun c hc ↦ by dsimp [ψ]; rw [extendAdsorption_eq_on hc]
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖ :=
    fun x hx y hy ↦ (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hψ_cd.differentiable one_ne_zero z)
      (fun z hz ↦ (hmax hz).trans (by dsimp [L]; linarith)) hy hx
  have hcf := cFactor_pos sys hd1 hv
  set g : ℝ → ℝ := fun t ↦ orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ (cB - σ * t)
  have hcB : cB ∈ Icc (0 : ℝ) 1 := hc_mode.elim (fun h ↦ h.1 ▸ ⟨hcP0, hcPM.le.trans hcM1⟩)
    (fun h ↦ h.1 ▸ ⟨hcP0.trans hcPM.le, hcM1⟩)
  have hσ : σ = 1 ∨ σ = -1 := hc_mode.elim (fun h ↦ Or.inr h.2.1) (fun h ↦ Or.inl h.2.1)
  have hc_mem : ∀ t ∈ Ioc 0 δ, cB - σ * t ∈ Ioo cPlus cMinus := fun t ht ↦ by
    rcases hc_mode with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.2, hc₀.2]⟩
    · exact ⟨by linarith [ht.2, hc₀.1], by linarith [ht.1]⟩
  have hc_01 : ∀ t ∈ Ioc 0 δ, cB - σ * t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨hcP0.trans (hc_mem t ht).1.le, (hc_mem t ht).2.le.trans hcM1⟩
  have hg_der : ∀ t ∈ Ioc 0 δ,
      HasDerivAt g (-σ * sSlope sys f a A cMinus cPlus κ v (g t, cB - σ * t)) t := fun t ht ↦ by
    simpa [g, Function.comp_def, smul_eq_mul] using
      (hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv s₀ hc₀ (hc_mem t ht)
        (Ioo_subset_Icc_self (hS_Ioo t ht))).scomp t
        ((hasDerivAt_const t cB).sub ((hasDerivAt_id t).const_mul σ))
  have hg_diff : ∀ t ∈ Ioc 0 δ, HasDerivAt g (deriv g t) t :=
    fun t ht ↦ (hg_der t ht).deriv ▸ hg_der t ht
  set K := κ / (MA * cFactor sys d₁ v * L); have hK := div_pos hκ (mul_pos (mul_pos hMA_pos hcf) hL)
  let d : ℝ → ℝ := fun t ↦
    κ / (A (g t, cB - σ * t) * cFactor sys d₁ v * (a (cB - σ * t) - d₁ * (cB - σ * t) + d₂))
  have hψB : ψ cB = 0 := by
    rw [hψ_eq cB hcB]; rcases hc_mode with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [d₁, d₂,
      adsorptionChordSlope_apply, adsorptionIntercept_apply] <;> have := hcPM.ne' <;> grind
  have hd_ge : ∀ t ∈ Ioc 0 δ, K / t ≤ d t := fun t ht ↦ by
    have hp : (g t, cB - σ * t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self (hS_Ioo t ht), hc_01 t ht⟩
    have hch : 0 < a (cB - σ * t) - d₁ * (cB - σ * t) + d₂ := by linarith [hchord _ (hc_mem t ht)]
    have h1 := hlip (cB - σ * t) (hc_01 t ht) cB hcB
    rw [hψB, sub_zero, hψ_eq _ (hc_01 t ht), Real.norm_eq_abs, Real.norm_eq_abs,
      show cB - σ * t - cB = -σ * t by ring, abs_mul,
      show |-σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_of_pos ht.1] at h1
    rw [show K / t = κ / ((MA * cFactor sys d₁ v) * (L * t)) by dsimp [K]; ring]
    exact div_le_div_of_nonneg_left hκ.le (mul_pos (mul_pos (hA.2 _ hp) hcf) hch) (mul_le_mul
      (mul_le_mul_of_nonneg_right (hAbd _ hp).2 hcf.le) ((le_abs_self _).trans h1) hch.le
      (mul_nonneg hMA_pos.le hcf.le))
  have hder_eq : ∀ t ∈ Ioc 0 δ, σ * deriv g t = d t * (f (g t, cB - σ * t) - v * (g t + d₁)) :=
    fun t ht ↦ by
      rw [(hg_der t ht).deriv, sSlope_def]
      have hσ2 : σ * -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
      have hneg : d₁ * (cB - σ * t) - d₂ - a (cB - σ * t) =
          -(a (cB - σ * t) - d₁ * (cB - σ * t) + d₂) := by ring
      change σ * (-σ * (κ * ((f (g t, cB - σ * t) - v * (g t + d₁)) / (A (g t, cB - σ * t) *
        cFactor sys d₁ v * (d₁ * (cB - σ * t) - d₂ - a (cB - σ * t)))))) = _
      dsimp [d]; rw [← mul_assoc, hσ2, hneg, mul_neg, div_neg, mul_neg, neg_one_mul, neg_neg]; ring
  have hIoc_ev : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioc 0 δ :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hδ))
  have hev_01 := hIoc_ev.mono fun t ht ↦ Ioo_subset_Icc_self (hS_Ioo t ht)
  have hbdd_le := isBoundedUnder_of_eventually_le (hev_01.mono fun _ ht ↦ ht.2)
  have hbdd_ge := isBoundedUnder_of_eventually_ge (hev_01.mono fun _ ht ↦ ht.1)
  set aL := liminf g (𝓝[>] 0); set bL := limsup g (𝓝[>] 0)
  have ha0 : 0 ≤ aL := le_liminf_of_le hbdd_le.isCoboundedUnder_ge (hev_01.mono fun _ ht ↦ ht.1)
  have hb1 : bL ≤ 1 := limsup_le_of_le hbdd_ge.isCoboundedUnder_le (hev_01.mono fun _ ht ↦ ht.2)
  let F : ℝ × ℝ → ℝ := fun p ↦ extendFlux f p - v * (p.1 + d₁)
  have hF_cont : Continuous F := (contDiff_extendFlux hf.1).continuous.sub
    (continuous_const.mul (continuous_fst.add continuous_const))
  have hsl_bound : ∀ {y : ℝ}, y ≠ 0 → ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ t ∈ Ioc 0 δ,
      |F (g t, cB - σ * t) - y| < |y| / 2 → K * (|y| / 2) / t ≤ τ * deriv g t := fun {y} hy ↦ by
    let τ₀ : ℝ := if 0 < y then 1 else -1
    have hτ₀_or : τ₀ = 1 ∨ τ₀ = -1 := by dsimp [τ₀]; split_ifs <;> [exact .inl rfl; exact .inr rfl]
    have hτ₀_abs : τ₀ * y = |y| := by
      dsimp [τ₀]; split_ifs with hp
      · rw [one_mul, abs_of_pos hp]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hy)]
    refine ⟨τ₀ * σ, by rcases hτ₀_or with h1 | h1 <;> rcases hσ with rfl | rfl <;> rw [h1] <;>
      norm_num, fun t ht hdist ↦ ?_⟩
    have hd_abs := abs_lt.mp hdist
    have hmem_F : (g t, cB - σ * t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self (hS_Ioo t ht), hc_01 t ht⟩
    rw [show F (g t, cB - σ * t) = f (g t, cB - σ * t) - v * (g t + d₁) by
      dsimp [F]; rw [extendFlux_eq_on hmem_F]] at hd_abs
    have hge : |y| / 2 ≤ τ₀ * (f (g t, cB - σ * t) - v * (g t + d₁)) := by
      rcases hτ₀_or with h1 | h1 <;> rw [h1] at hτ₀_abs ⊢ <;> linarith
    rw [show (τ₀ * σ) * deriv g t = d t * (τ₀ * (f (g t, cB - σ * t) - v * (g t + d₁))) by
      rw [mul_assoc, hder_eq t ht]; ring, mul_div_right_comm]
    exact mul_le_mul (hd_ge t ht) hge (half_pos (abs_pos.mpr hy)).le
      ((div_pos hK ht.1).le.trans (hd_ge t ht))
  have hab_eq : aL = bL := by
    refine le_antisymm (liminf_le_limsup hbdd_le hbdd_ge) ?_; by_contra hlt; push Not at hlt
    obtain ⟨s₁, hs₁_ab, hs₁_ne⟩ := exists_nonroot_in_Ioo hf hd1 hcB hv ha0 hb1 hlt
    have hF0 : F (s₁, cB) ≠ 0 := by
      dsimp [F]; rw [extendFlux_eq_on ⟨⟨ha0.trans hs₁_ab.1.le, hs₁_ab.2.le.trans hb1⟩, hcB⟩]
      exact sub_ne_zero.mpr hs₁_ne
    obtain ⟨τ, hτ, hτ_sl⟩ := hsl_bound hF0; have hε := half_pos (abs_pos.mpr hF0)
    obtain ⟨η₀, hη₀, hball⟩ := Metric.continuousAt_iff.mp
      (hF_cont.continuousAt (x := (s₁, cB))) (|F (s₁, cB)| / 2) hε
    set r := min (min (η₀ / 2) ((s₁ - aL) / 2)) ((bL - s₁) / 2)
    have hr : 0 < r :=
      lt_min (lt_min (half_pos hη₀) (by linarith [hs₁_ab.1])) (by linarith [hs₁_ab.2])
    refine not_crossing_of_sign_deriv (lt_min hδ (half_pos hη₀)) hr hτ
      (fun t ht ↦ hg_diff t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
      (fun t ht hgr ↦ lt_of_lt_of_le (div_pos (mul_pos hK hε) ht.1)
        (hτ_sl t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ ?_))
      (frequently_lt_of_liminf_lt hbdd_le.isCoboundedUnder_ge (by
        change aL < s₁ - r; linarith [min_le_right (η₀ / 2) ((s₁ - aL) / 2),
          min_le_left (min (η₀ / 2) ((s₁ - aL) / 2)) ((bL - s₁) / 2)]))
      (frequently_lt_of_lt_limsup hbdd_ge.isCoboundedUnder_le (by
        change s₁ + r < bL; linarith [min_le_right (min (η₀ / 2) ((s₁ - aL) / 2)) ((bL - s₁) / 2)]))
    have hc_dist : dist (cB - σ * t) cB < η₀ := by
      rw [Real.dist_eq, show cB - σ * t - cB = -σ * t by ring, abs_mul,
        show |-σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_of_pos ht.1]
      exact (ht.2.trans (min_le_right _ _)).trans_lt (by linarith)
    have hs_dist : dist (g t) s₁ < η₀ := Real.dist_eq (g t) s₁ ▸
      hgr.trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))
    simpa [Real.dist_eq] using hball (Prod.dist_eq (x := (g t, cB - σ * t)) (y := (s₁, cB)) ▸
      max_lt hs_dist hc_dist)
  have htend := tendsto_of_liminf_eq_limsup rfl hab_eq.symm hbdd_le hbdd_ge
  have ha_01 : aL ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab_eq ▸ hb1⟩; refine ⟨aL, ha_01, ?_, htend⟩
  by_contra hne; have hF0 : F (aL, cB) ≠ 0 :=
    by dsimp [F]; rw [extendFlux_eq_on ⟨ha_01, hcB⟩]; exact sub_ne_zero.mpr hne
  obtain ⟨τ, hτ, hτ_sl⟩ := hsl_bound hF0; have hε₀ := half_pos (abs_pos.mpr hF0)
  have hcAt_cont : Continuous fun t : ℝ ↦ cB - σ * t := by fun_prop
  have hcAt_tend : Tendsto (fun t ↦ cB - σ * t) (𝓝[>] 0) (𝓝 cB) := by
    simpa using (hcAt_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hFtend := (hF_cont.continuousAt (x := (aL, cB))).tendsto.comp (htend.prodMk_nhds hcAt_tend)
  obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hFtend _ hε₀).and hIoc_ev))
  have h_on_δ₃ : ∀ t ∈ Ioc 0 (min δ (r₀ / 2)),
      |F (g t, cB - σ * t) - F (aL, cB)| < |F (aL, cB)| / 2 ∧ t ∈ Ioc 0 δ := fun t ht ↦ by
    simpa [Real.dist_eq] using hball_r₀ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt (by linarith [min_le_right δ (r₀ / 2)])) ht.1
  exact not_log_blowup_sign (lt_min hδ (half_pos hr₀)) (mul_pos hK hε₀) hτ
    (fun t ht ↦ hS_Ioo t (h_on_δ₃ t ht).2) (fun t ht ↦ hg_diff t (h_on_δ₃ t ht).2)
    (fun t ht ↦ hτ_sl t (h_on_δ₃ t ht).2 (h_on_δ₃ t ht).1)
private lemma continuousOn_orbitS_slice (sys : SystemKind) {f A : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    (hA : CapillaryAssumptions A) {cPlus cMinus κ v c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v) (s₀ : ℝ)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    ContinuousOn (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (Ioo cPlus cMinus) := by
  have harg : ContinuousOn (fun c : ℝ ↦ ((κ, v), (s₀, c₀, c))) (Ioo cPlus cMinus) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk
      (continuousOn_const.prodMk continuousOn_id))
  exact (continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).comp harg
    fun _ hc ↦ ⟨⟨hκ, hv⟩, trivial, hc₀, hc⟩
/-- **Proposition 1 C (orbit-graph forward)**: as `c → (c⁺)⁺`, `orbitS` hits `0` or `→ s⁺`. -/
theorem prop1_C_orbitS_forward (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v s₀ c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ)
    (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    (∃ c₁ ∈ Ioo cPlus c₀, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₁ = 0 ∧
        ∀ c ∈ Ioc c₁ c₀, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) ∨
      ((∀ c ∈ Ioc cPlus c₀, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
        ∃ sPlus ∈ Icc (0 : ℝ) 1,
          f (sPlus, cPlus) = v * (sPlus + adsorptionChordSlope a cMinus cPlus) ∧
          Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[>] cPlus) (𝓝 sPlus)) := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv1
  let S : ℝ → ℝ := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
  have hS_lt1 : ∀ c ∈ Ioc cPlus c₀, S c < 1 := fun c hc ↦
    traj_fst_lt_one_of_nonneg sys hf ha hA hcP0 hcM1 hv1 ⟨hs₀, hc₀⟩ (not_lt.mp fun hneg ↦ by
      have hgt : (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) 0).2 < (traj sys hf ha hA cMinus
          cPlus κ v (s₀, c₀) (cTimeScaled sys a ha cMinus cPlus κ v c₀ c)).2 :=
        traj_snd_strictAnti sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₀, c₀)) hc₀ hneg
      rw [traj_zero, traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv s₀ hc₀
        ⟨hc.1, hc.2.trans_lt hc₀.2⟩] at hgt; exact hgt.not_ge hc.2)
  have hS_cont := continuousOn_orbitS_slice sys hf ha hA hcP0 hcPM hcM1 hκ hv s₀ hc₀
  by_cases hex : ∃ c ∈ Ioc cPlus c₀, S c ≤ 0
  · rcases hex with ⟨c_ex, hc_ex, hSc_le⟩
    obtain ⟨c₁, hc₁, hSc₁, hpos_after⟩ := exists_last_le_on_Icc hc_ex.2
      (hS_cont.mono fun _ hx ↦ ⟨hc_ex.1.trans_le hx.1, hx.2.trans_lt hc₀.2⟩) hSc_le
      (by rw [orbitS_self sys hf ha hA hcP0 hcM1 κ v s₀ hc₀]; exact hs₀.1)
    exact Or.inl ⟨c₁, ⟨hc_ex.1.trans_le hc₁.1, hc₁.2⟩, hSc₁, fun c hc ↦
      ⟨hpos_after c hc, hS_lt1 c ⟨(hc_ex.1.trans_le hc₁.1).trans hc.1, hc.2⟩⟩⟩
  · push Not at hex; have hS_Ioo : ∀ c ∈ Ioc cPlus c₀, S c ∈ Ioo (0 : ℝ) 1 :=
      fun c hc ↦ ⟨hex c hc, hS_lt1 c hc⟩
    obtain ⟨sPlus, hsP_Icc, hsP_eq, hgtend⟩ := orbitS_limit_at_boundary sys hf ha hA hcP0 hcPM hcM1
      hκ hv hc₀ (sub_pos.mpr hc₀.1) (Or.inl ⟨rfl, rfl, rfl⟩)
      (fun _ ht ↦ hS_Ioo _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hsub_cont : Continuous fun c : ℝ ↦ c - cPlus := continuous_id.sub continuous_const
    have hsub_tend : Tendsto (fun c ↦ c - cPlus) (𝓝[>] cPlus) (𝓝 0) := by
      simpa [sub_self] using (hsub_cont.continuousAt (x := cPlus)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact Or.inr ⟨hS_Ioo, sPlus, hsP_Icc, hsP_eq, (hgtend.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hsub_tend, Filter.Eventually.mono (self_mem_nhdsWithin (s := Ioi cPlus)) fun _ ↦
        sub_pos.mpr⟩)).congr fun _ ↦ congrArg S (by ring)⟩
/-- **Proposition 1 C (orbit-graph backward)**: as `c → (c⁻)⁻`, `orbitS` hits `1` or `→ s⁻`. -/
theorem prop1_C_orbitS_backward (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v s₀ c₀ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    (∃ c₁ ∈ Ioo c₀ cMinus, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₁ = 1 ∧
        ∀ c ∈ Ico c₀ c₁, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) ∨
      ((∀ c ∈ Ico c₀ cMinus, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) ∧
        ∃ sMinus ∈ Icc (0 : ℝ) 1,
          f (sMinus, cMinus) = v * (sMinus + adsorptionChordSlope a cMinus cPlus) ∧
          Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (𝓝[<] cMinus) (𝓝 sMinus)) := by
  let S : ℝ → ℝ := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
  have hS_pos : ∀ c ∈ Ico c₀ cMinus, 0 < S c := fun c hc ↦
    traj_fst_pos_of_nonpos sys hf ha hA hcP0 hcM1 hv hs₀.1 hc₀ (not_lt.mp fun hpos ↦ by
      have hlt : (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) (cTimeScaled sys a ha cMinus cPlus
          κ v c₀ c)).2 < (traj sys hf ha hA cMinus cPlus κ v (s₀, c₀) 0).2 :=
        traj_snd_strictAnti sys hf ha hA hcP0 hcM1 hκ hv (p₀ := (s₀, c₀)) hc₀ hpos
      rw [traj_zero, traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv s₀ hc₀
        ⟨hc₀.1.trans_le hc.1, hc.2⟩] at hlt; exact hlt.not_ge hc.1)
  have hS_cont := continuousOn_orbitS_slice sys hf ha hA hcP0 hcPM hcM1 hκ hv s₀ hc₀
  by_cases hex : ∃ c ∈ Ico c₀ cMinus, 1 ≤ S c
  · rcases hex with ⟨c_ex, hc_ex, hSc_ge⟩
    obtain ⟨c₁, hc₁, hSc₁, hlt_before⟩ := exists_first_ge_on_Icc hc_ex.1
      (hS_cont.mono fun _ hx ↦ ⟨hc₀.1.trans_le hx.1, hx.2.trans_lt hc_ex.2⟩)
      (by rw [orbitS_self sys hf ha hA hcP0 hcM1 κ v s₀ hc₀]; exact hs₀.2) hSc_ge
    exact Or.inl ⟨c₁, ⟨hc₁.1, hc₁.2.trans_lt hc_ex.2⟩, hSc₁, fun c hc ↦
      ⟨hS_pos c ⟨hc.1, hc.2.trans (hc₁.2.trans_lt hc_ex.2)⟩, hlt_before c hc⟩⟩
  · push Not at hex; have hS_Ioo : ∀ c ∈ Ico c₀ cMinus, S c ∈ Ioo (0 : ℝ) 1 :=
      fun c hc ↦ ⟨hS_pos c hc, hex c hc⟩
    obtain ⟨sMinus, hsM_Icc, hsM_eq, hgtend⟩ := orbitS_limit_at_boundary sys hf ha hA hcP0 hcPM hcM1
      hκ hv hc₀ (sub_pos.mpr hc₀.2) (Or.inr ⟨rfl, rfl, rfl⟩)
      (fun _ ht ↦ hS_Ioo _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hsub_cont : Continuous fun c : ℝ ↦ cMinus - c := continuous_const.sub continuous_id
    have hsub_tend : Tendsto (fun c ↦ cMinus - c) (𝓝[<] cMinus) (𝓝 0) := by
      simpa [sub_self] using (hsub_cont.continuousAt (x := cMinus)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact Or.inr ⟨hS_Ioo, sMinus, hsM_Icc, hsM_eq, (hgtend.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hsub_tend, Filter.Eventually.mono (self_mem_nhdsWithin (s := Iio cMinus)) fun _ ↦
        sub_pos.mpr⟩)).congr fun _ ↦ congrArg S (by ring)⟩
/-- **Proposition 1 C (forward)**: for `1 / (1 + d₁) ≤ v`, `traj` hits `s = 0` or `→ (s⁺, c⁺)`. -/
theorem prop1_C_forward (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ omega cPlus cMinus) :
    (∃ ξ₀ > 0, (traj sys hf ha hA cMinus cPlus κ v p₀ ξ₀).1 = 0 ∧
        ∀ ξ ∈ Ico 0 ξ₀, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ omega cPlus cMinus) ∨
      ((∀ ξ ≥ 0, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ omega cPlus cMinus) ∧
        ∃ sPlus ∈ Icc (0 : ℝ) 1,
          f (sPlus, cPlus) = v * (sPlus + adsorptionChordSlope a cMinus cPlus) ∧
          Tendsto (traj sys hf ha hA cMinus cPlus κ v p₀) atTop (𝓝 (sPlus, cPlus))) := by
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hv1
  have hanti := traj_snd_strictAnti sys hf ha hA hcP0 hcM1 hκ hv hp₀.2
  have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v hp₀.2
  rcases prop1_C_orbitS_forward sys hf ha hA hcP0 hcPM hcM1 hκ hv1 hp₀.1 hp₀.2 with
    ⟨c₁, hc₁, hSc₁, hIoo⟩ | ⟨hIoo, sPlus, hsP_Icc, hsP_eq, hStend⟩
  · set ξ₀ := cTimeScaled sys a ha cMinus cPlus κ v p₀.2 c₁
    have hc_ξ₀ : (traj sys hf ha hA cMinus cPlus κ v p₀ ξ₀).2 = c₁ := by
      simpa only [Prod.mk.eta] using
        traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv p₀.1 hp₀.2 ⟨hc₁.1, hc₁.2.trans hp₀.2.2⟩
    refine Or.inl ⟨ξ₀, not_le.mp fun hle ↦ hc₁.2.not_ge
      (by have hge := hanti.antitone hle; rwa [traj_zero, hc_ξ₀] at hge),
      by rw [orbitS_def, Prod.mk.eta] at hSc₁; exact hSc₁, fun ξ hξ ↦ ⟨?_, hcξ ξ⟩⟩
    have hle := hanti.antitone hξ.1; rw [traj_zero] at hle
    rw [orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv hp₀.2 (hcξ ξ) rfl]
    exact hIoo _ ⟨hc_ξ₀ ▸ hanti hξ.2, hle⟩
  · refine Or.inr ⟨fun ξ hξ ↦ ⟨?_, hcξ ξ⟩, sPlus, hsP_Icc, hsP_eq, ?_⟩
    · have hle := hanti.antitone hξ; rw [traj_zero] at hle
      rw [orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv hp₀.2 (hcξ ξ) rfl]
      exact hIoo _ ⟨(hcξ ξ).1, hle⟩
    · have hc_tend := traj_snd_tendsto_atTop sys hf ha hA hcP0 hcM1 hκ hv hp₀.2
      exact ((hStend.comp (tendsto_nhdsWithin_iff.mpr ⟨hc_tend, Eventually.of_forall fun ξ ↦
        (hcξ ξ).1⟩)).congr fun ξ ↦
        (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv hp₀.2 (hcξ ξ) rfl).symm).prodMk_nhds hc_tend
/-- **Proposition 1 C (backward)**: for `v, κ > 0`, `traj` hits `s = 1` or `→ (s⁻, c⁻)`. -/
theorem prop1_C_backward (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ omega cPlus cMinus) :
    (∃ ξ₀ < 0, (traj sys hf ha hA cMinus cPlus κ v p₀ ξ₀).1 = 1 ∧
        ∀ ξ ∈ Ioc ξ₀ 0, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ omega cPlus cMinus) ∨
      ((∀ ξ ≤ 0, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ omega cPlus cMinus) ∧
        ∃ sMinus ∈ Icc (0 : ℝ) 1,
          f (sMinus, cMinus) = v * (sMinus + adsorptionChordSlope a cMinus cPlus) ∧
          Tendsto (traj sys hf ha hA cMinus cPlus κ v p₀) atBot (𝓝 (sMinus, cMinus))) := by
  have hanti := traj_snd_strictAnti sys hf ha hA hcP0 hcM1 hκ hv hp₀.2
  have hcξ := traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v hp₀.2
  rcases prop1_C_orbitS_backward sys hf ha hA hcP0 hcPM hcM1 hκ hv hp₀.1 hp₀.2 with
    ⟨c₁, hc₁, hSc₁, hIoo⟩ | ⟨hIoo, sMinus, hsM_Icc, hsM_eq, hStend⟩
  · set ξ₀ := cTimeScaled sys a ha cMinus cPlus κ v p₀.2 c₁
    have hc_ξ₀ : (traj sys hf ha hA cMinus cPlus κ v p₀ ξ₀).2 = c₁ := by
      simpa only [Prod.mk.eta] using
        traj_cTimeScaled_snd sys hf ha hA hcP0 hcM1 hκ hv p₀.1 hp₀.2 ⟨hp₀.2.1.trans hc₁.1, hc₁.2⟩
    refine Or.inl ⟨ξ₀, not_le.mp fun hge ↦ hc₁.1.not_ge
      (by have hle := hanti.antitone hge; rwa [traj_zero, hc_ξ₀] at hle),
      by rw [orbitS_def, Prod.mk.eta] at hSc₁; exact hSc₁, fun ξ hξ ↦ ⟨?_, hcξ ξ⟩⟩
    have hle := hanti.antitone hξ.2; rw [traj_zero] at hle
    rw [orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv hp₀.2 (hcξ ξ) rfl]
    exact hIoo _ ⟨hle, hc_ξ₀ ▸ hanti hξ.1⟩
  · refine Or.inr ⟨fun ξ hξ ↦ ⟨?_, hcξ ξ⟩, sMinus, hsM_Icc, hsM_eq, ?_⟩
    · have hle := hanti.antitone hξ; rw [traj_zero] at hle
      rw [orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv hp₀.2 (hcξ ξ) rfl]
      exact hIoo _ ⟨hle, (hcξ ξ).2⟩
    · have hc_tend := traj_snd_tendsto_atBot sys hf ha hA hcP0 hcM1 hκ hv hp₀.2
      exact ((hStend.comp (tendsto_nhdsWithin_iff.mpr ⟨hc_tend, Eventually.of_forall fun ξ ↦
        (hcξ ξ).2⟩)).congr fun ξ ↦
        (orbitS_eq_of_traj sys hf ha hA hcP0 hcM1 hκ hv hp₀.2 (hcξ ξ) rfl).symm).prodMk_nhds hc_tend
/-- **Type 0 counterexample**: for `0 < v < 1 / (1 + d₁)`, some `Ω`-trajectory hits `s = 1`. -/
theorem prop1_C_counterexample_type0 (sys : SystemKind) {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv0 : 0 < v)
    (hv_lt : v < 1 / (1 + adsorptionChordSlope a cMinus cPlus)) :
    ∃ p₀ ∈ omega cPlus cMinus, ∃ ξ₀ > 0, (traj sys hf ha hA cMinus cPlus κ v p₀ ξ₀).1 = 1 ∧
      ∀ ξ ∈ Ico 0 ξ₀, traj sys hf ha hA cMinus cPlus κ v p₀ ξ ∈ omega cPlus cMinus := by
  have _ := hκ; have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  let q : ℝ × ℝ := (1, (cPlus + cMinus) / 2)
  have hq2_Ioo : q.2 ∈ Ioo cPlus cMinus := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hq2_01 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hq2_Ioo.1.le, hq2_Ioo.2.le.trans hcM1⟩
  have hq_mem : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨right_mem_Icc.mpr zero_le_one, hq2_01⟩
  set s : ℝ → ℝ := fun t ↦ (traj sys hf ha hA cMinus cPlus κ v q t).1
  have hderiv0 := traj_fst_hasDerivAt sys hf ha hA cMinus cPlus κ v q 0 (by simpa using hq_mem)
  have hd_pos : 0 < (f (traj sys hf ha hA cMinus cPlus κ v q 0) -
      v * ((traj sys hf ha hA cMinus cPlus κ v q 0).1 + adsorptionChordSlope a cMinus cPlus)) /
      A (traj sys hf ha hA cMinus cPlus κ v q 0) := by
    rw [traj_zero]; have hm := (lt_div_iff₀ (by linarith)).mp hv_lt
    exact div_pos (by change 0 < f q - _; linarith [(hf.2.1 q.2 hq2_01).2]) (hA.2 q hq_mem)
  obtain ⟨h, hh_neg, hh_sl⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio 0))
    ((hderiv0.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))).eventually
      (Ioi_mem_nhds hd_pos))).exists
  set δ := -h; have hδ_pos : 0 < δ := neg_pos.mpr hh_neg
  have hs_lt1 : s (-δ) < 1 := by
    have hsub : s (0 + h) - s 0 < 0 := neg_of_mul_pos_right hh_sl (inv_lt_zero.mpr hh_neg).le
    rw [show 0 + h = -δ by dsimp [δ]; ring, show s 0 = 1 by simp [s, q]] at hsub; linarith
  have hs_gt0 := traj_fst_pos_of_nonpos (κ := κ) sys hf ha hA hcP0 hcM1 hv0
    (by dsimp [q]; norm_num) hq2_Ioo (neg_nonpos.mpr hδ_pos.le)
  let p₀ := traj sys hf ha hA cMinus cPlus κ v q (-δ)
  have hp₀_om : p₀ ∈ omega cPlus cMinus :=
    ⟨⟨hs_gt0, hs_lt1⟩, traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v hq2_Ioo (-δ)⟩
  let u : ℝ → ℝ := fun t ↦ (traj sys hf ha hA cMinus cPlus κ v p₀ t).1
  have huδ : u δ = 1 := by dsimp [u, p₀]; rw [← traj_add, neg_add_cancel, traj_zero]
  obtain ⟨ξ₀, hξ₀, hu_ξ₀, hlt_before⟩ := exists_first_ge_on_Icc hδ_pos.le
    (continuous_fst.comp (continuous_traj_time sys hf ha hA cMinus cPlus κ v p₀)).continuousOn
    (by simpa [u] using hp₀_om.1.2) huδ.ge
  refine ⟨p₀, hp₀_om, ξ₀, hξ₀.1, hu_ξ₀, fun ξ hξ ↦
    ⟨⟨?_, hlt_before ξ hξ⟩, traj_snd_mem_Ioo sys hf ha hA hcP0 hcM1 κ v hp₀_om.2 ξ⟩⟩
  rw [show (traj sys hf ha hA cMinus cPlus κ v p₀ ξ).1 =
    (traj sys hf ha hA cMinus cPlus κ v q (-δ + ξ)).1 by dsimp [p₀]; rw [← traj_add]]
  exact traj_fst_pos_of_nonpos (κ := κ) sys hf ha hA hcP0 hcM1 hv0 (by dsimp [q]; norm_num) hq2_Ioo
    (by linarith [hξ.2, hξ₀.2])
end Papers.arxiv_2111_15001
end
end
