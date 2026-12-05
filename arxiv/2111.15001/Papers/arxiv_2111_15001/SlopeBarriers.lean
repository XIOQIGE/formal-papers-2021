module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.ConnectingOrbits

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wave-Speed Uniqueness and Linear Slope Barriers

Formalizes wave-speed uniqueness (`lemma4_unique_v_of_hasSaddleConnection`), `{s ≤ 0}` leftward
invariance and the large-`κ` barrier (`orbitS_nonpos_of_nonpos_left`, `exists_upper_barrier_kappa`,
`upper_barrier_separation`), the small-`κ` affine barrier (`lower_barrier_separation`), and uniform
`v → v_max⁻` bounds (`exists_kappa_le_mul_gap_of_hasSaddleConnection`,
`exists_pos_kappa_le_of_hasSaddleConnection_typeII_IV`) of `arXiv:2111.15001v1` (`05-Proof.tex`).
-/

open Filter Metric Set Topology
open scoped ContDiff

noncomputable section
namespace Papers.arxiv_2111_15001

private lemma exists_first_zero_up {S : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a < 0) (hb : 0 ≤ S b) :
    ∃ c₁ ∈ Ioc a b, S c₁ = 0 ∧ ∀ d : ℝ, HasDerivAt S d c₁ → 0 ≤ d := by
  let E : Set ℝ := Icc a b ∩ S ⁻¹' Ici 0; let c₁ := sInf E
  have hE_bdd : BddBelow E := bddBelow_Icc.mono inter_subset_left
  have hc₁ : c₁ ∈ E := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨b, right_mem_Icc.mpr hab.le, hb⟩ hE_bdd
  have ha_lt : a < c₁ := lt_of_le_of_ne hc₁.1.1 fun heq ↦ ha.not_ge (heq ▸ hc₁.2)
  have hlt : ∀ c ∈ Ico a c₁, S c < 0 := fun c hc ↦
    lt_of_not_ge fun hge ↦ hc.2.not_ge (csInf_le hE_bdd ⟨⟨hc.1, hc.2.le.trans hc₁.1.2⟩, hge⟩)
  have hSc₁ : S c₁ = 0 := le_antisymm (le_of_not_gt fun hgt ↦ by
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc ha_lt.le
      (hcont.mono (Icc_subset_Icc_right hc₁.1.2)) ⟨ha.le, hgt.le⟩
    exact (hlt x ⟨hx.1, lt_of_le_of_ne hx.2 fun h ↦ (h ▸ hxeq).not_gt hgt⟩).ne hxeq) hc₁.2
  refine ⟨c₁, ⟨ha_lt, hc₁.1.2⟩, hSc₁, fun d hd ↦ ge_of_tendsto hd.tendsto_slope_zero_left ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ha_lt)] with t ht; rw [smul_eq_mul, hSc₁, sub_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
    (hlt (c₁ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
private lemma exists_first_zero_down {S : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : 0 < S a) (hb : S b ≤ 0) :
    ∃ c₁ ∈ Ioc a b, S c₁ = 0 ∧ ∀ d : ℝ, HasDerivAt S d c₁ → d ≤ 0 := by
  obtain ⟨c₁, hc₁, heq, hd⟩ :=
    exists_first_zero_up hab hcont.neg (neg_neg_of_pos ha) (neg_nonneg.mpr hb)
  exact ⟨c₁, hc₁, neg_eq_zero.mp heq, fun d h ↦ neg_nonneg.mp (hd (-d) h.neg)⟩
private lemma exists_last_zero_up {S : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a ≤ 0) (hb : 0 < S b) :
    ∃ c₁ ∈ Ico a b, S c₁ = 0 ∧ ∀ d : ℝ, HasDerivAt S d c₁ → 0 ≤ d := by
  let R : ℝ → ℝ := fun x ↦ S (a + b - x)
  obtain ⟨x₁, hx₁, heq, hd⟩ := exists_first_zero_down (S := R) hab
    (hcont.comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (by dsimp only [R]; simpa using hb) (by dsimp only [R]; simpa using ha)
  refine ⟨a + b - x₁, ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩, heq, fun d h ↦ ?_⟩
  have hcomp := h.scomp x₁ ((hasDerivAt_const x₁ (a + b)).sub (hasDerivAt_id x₁))
  exact neg_nonpos.mp (hd (-d) (by simpa [R, Function.comp_def, smul_eq_mul] using hcomp))
private lemma exists_crossing_nhdsGT_nhdsLT {F G F' G' : ℝ → ℝ} {cPlus cMinus fP gP fM gM : ℝ}
    (hcPM : cPlus < cMinus) (hdF : ∀ x ∈ Ioo cPlus cMinus, HasDerivAt F (F' x) x)
    (hdG : ∀ x ∈ Ioo cPlus cMinus, HasDerivAt G (G' x) x)
    (hFP : Tendsto F (𝓝[>] cPlus) (𝓝 fP)) (hGP : Tendsto G (𝓝[>] cPlus) (𝓝 gP)) (hP : fP < gP)
    (hFM : Tendsto F (𝓝[<] cMinus) (𝓝 fM)) (hGM : Tendsto G (𝓝[<] cMinus) (𝓝 gM)) (hM : gM < fM) :
    ∃ x ∈ Ioo cPlus cMinus, F x = G x ∧ G' x ≤ F' x := by
  obtain ⟨a₀, ha₀_d, ha₀_m⟩ :=
    (((hGP.sub hFP).eventually (Ioi_mem_nhds (sub_pos.mpr hP))).and (Ioo_mem_nhdsGT hcPM)).exists
  obtain ⟨b₀, hb₀_d, hb₀_m⟩ := (((hFM.sub hGM).eventually (Ioi_mem_nhds (sub_pos.mpr hM))).and
    (Ioo_mem_nhdsLT ha₀_m.2)).exists
  have hsub : Icc a₀ b₀ ⊆ Ioo _ _ := fun _ hx ↦ ⟨ha₀_m.1.trans_le hx.1, hx.2.trans_lt hb₀_m.2⟩
  obtain ⟨x, hx, heq, hd⟩ := exists_first_zero_up (S := fun t ↦ F t - G t) hb₀_m.1
    (fun t ht ↦ ((hdF t (hsub ht)).sub (hdG t (hsub ht))).continuousAt.continuousWithinAt)
    (by linarith [ha₀_d]) (by linarith [hb₀_d])
  have hx_Ioo : x ∈ Ioo cPlus cMinus := hsub (Ioc_subset_Icc_self hx)
  exact ⟨x, hx_Ioo, sub_eq_zero.mp heq, sub_nonneg.mp (hd _ ((hdF x hx_Ioo).sub (hdG x hx_Ioo)))⟩

private def affineChord (cPlus cMinus s₁ s₂ c : ℝ) : ℝ :=
  s₁ + (s₂ - s₁) / (cMinus - cPlus) * (c - cPlus)
private lemma affineChord_props {cPlus cMinus s₁ s₂ : ℝ} (hcPM : cPlus < cMinus) (hs12 : s₁ < s₂) :
    let m := (s₂ - s₁) / (cMinus - cPlus); let L := affineChord cPlus cMinus s₁ s₂
    0 < m ∧ L cPlus = s₁ ∧ L cMinus = s₂ ∧ Continuous L ∧ (∀ c : ℝ, HasDerivAt L m c) ∧
      Tendsto L (𝓝[>] cPlus) (𝓝 s₁) ∧ Tendsto L (𝓝[<] cMinus) (𝓝 s₂) ∧
      (∀ c : ℝ, L c - s₁ = m * (c - cPlus)) ∧ (∀ c : ℝ, s₂ - L c = m * (cMinus - c)) ∧
      (∀ c ∈ Ioo cPlus cMinus, L c ∈ Ioo s₁ s₂) ∧ (∀ c ∈ Icc cPlus cMinus, L c ∈ Icc s₁ s₂) := by
  set m := (s₂ - s₁) / (cMinus - cPlus); have hm := div_pos (sub_pos.mpr hs12) (sub_pos.mpr hcPM)
  have hM : s₁ + m * (cMinus - cPlus) = s₂ := by
    dsimp only [m]; rw [div_mul_cancel₀ _ (sub_pos.mpr hcPM).ne', add_sub_cancel]
  have hP : affineChord cPlus cMinus s₁ s₂ cPlus = s₁ := by simp [affineChord]
  have hM' : affineChord cPlus cMinus s₁ s₂ cMinus = s₂ := by simpa only [affineChord] using hM
  have hcont : Continuous (affineChord cPlus cMinus s₁ s₂) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hdL : ∀ c, affineChord cPlus cMinus s₁ s₂ c - s₁ = m * (c - cPlus) :=
    fun c ↦ by change (s₁ + m * (c - cPlus)) - s₁ = _; ring
  have hdR : ∀ c, s₂ - affineChord cPlus cMinus s₁ s₂ c = m * (cMinus - c) :=
    fun c ↦ by change s₂ - (s₁ + m * (c - cPlus)) = _; rw [← hM]; ring
  exact ⟨hm, hP, hM', hcont,
    fun c ↦ ((((hasDerivAt_id c).sub_const _).const_mul m).const_add s₁).congr_deriv (mul_one m),
    by simpa only [hP] using (hcont.tendsto cPlus).mono_left nhdsWithin_le_nhds,
    by simpa only [hM'] using (hcont.tendsto cMinus).mono_left nhdsWithin_le_nhds, hdL, hdR,
    fun c hc ↦ ⟨by linarith [hdL c, mul_pos hm (sub_pos.mpr hc.1)],
      by linarith [hdR c, mul_pos hm (sub_pos.mpr hc.2)]⟩,
    fun c hc ↦ ⟨by linarith [hdL c, mul_nonneg hm.le (sub_nonneg.mpr hc.1)],
      by linarith [hdR c, mul_nonneg hm.le (sub_nonneg.mpr hc.2)]⟩⟩

private lemma adsorption_chord_tent_lower {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) :
    ∃ c_tent > 0, ∀ c ∈ Ioo cPlus cMinus, c_tent * min (c - cPlus) (cMinus - c) ≤
      a c - adsorptionChordSlope a cMinus cPlus * c + adsorptionIntercept a cMinus cPlus := by
  obtain ⟨ha_cd, _, _, ha_d2⟩ := adsorptionAssumptions_iff.mp ha
  have ha_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) a :=
    (strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) ha_cd.continuousOn fun c hc ↦ by
      rw [interior_Icc] at hc; exact ha_d2 c hc).concaveOn
  set d₁ := adsorptionChordSlope a cMinus cPlus; set d₂ := adsorptionIntercept a cMinus cPlus
  let g : ℝ → ℝ := fun c ↦ a c - d₁ * c + d₂
  set cMid := (cPlus + cMinus) / 2 with hcMid_def; set r := (cMinus - cPlus) / 2 with hr_def
  have hr : 0 < r := (by linarith); have hne : cMinus - cPlus ≠ 0 := (sub_pos.mpr hcPM).ne'
  have hcMid_Ioo : cMid ∈ Ioo cPlus cMinus := ⟨by linarith, by linarith⟩
  have hgMid_pos : 0 < g cMid := by
    dsimp only [g]; linarith [(adsorption_chord_inequalities ha hcP0 hcPM hcM1).2.1 cMid hcMid_Ioo]
  have hseg : ∀ {x c δ : ℝ}, x ∈ Icc (0 : ℝ) 1 → g x = 0 → 0 ≤ δ → δ ≤ r →
      (1 - δ / r) * x + δ / r * cMid = c → g cMid / r * δ ≤ g c :=
    fun {x c δ} hx hgx hδ0 hδr heq ↦ by
      have h := ha_conc.2 hx ⟨hcP0.trans hcMid_Ioo.1.le, hcMid_Ioo.2.le.trans hcM1⟩
        (sub_nonneg.mpr ((div_le_one hr).mpr hδr)) (div_nonneg hδ0 hr.le) (by ring)
      simp only [smul_eq_mul] at h; rw [heq] at h
      have hid : (1 - δ / r) * a x + δ / r * a cMid - d₁ * c + d₂ =
          (1 - δ / r) * g x + δ / r * g cMid := by dsimp only [g]; rw [← heq]; ring
      rw [hgx, mul_zero, zero_add] at hid
      dsimp only [g]; linarith [show g cMid / r * δ = δ / r * g cMid by ring]
  have hg0 : ∀ {x : ℝ}, x = cPlus ∨ x = cMinus → g x = 0 := by
    rintro _ (rfl | rfl) <;> {
      simp only [g, d₁, d₂, adsorptionChordSlope_apply, adsorptionIntercept_apply]
      field_simp [hne]; ring }
  refine ⟨g cMid / r, div_pos hgMid_pos hr, fun c hc ↦ ?_⟩
  rcases le_or_gt c cMid with hcL | hcR
  · rw [min_eq_left (by linarith)]; exact hseg ⟨hcP0, hcPM.le.trans hcM1⟩ (hg0 (Or.inl rfl))
      (sub_nonneg.mpr hc.1.le) (by linarith) (by rw [hcMid_def, hr_def]; field_simp [hne]; ring)
  · rw [min_eq_right (by linarith)]; exact hseg ⟨hcP0.trans hcPM.le, hcM1⟩ (hg0 (Or.inr rfl))
      (sub_nonneg.mpr hc.2.le) (by linarith) (by rw [hcMid_def, hr_def]; field_simp [hne]; ring)

private lemma exists_slice_quad_bound {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ c vM s₀ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hφ0 : vM * (s₀ + d₁) - f (s₀, c) = 0) :
    ∃ K : NNReal, ∀ s ∈ Ioo (0 : ℝ) 1, (vM - partialS f s₀ c) * (s - s₀) ≤ 0 →
      vM * (s + d₁) - f (s, c) ≤ (K : ℝ) * (s - s₀) ^ 2 := by
  have hcd2 : ContDiffOn ℝ 2 (fun x ↦ f (x, c)) (Icc 0 1) :=
    (fractionalFlowAssumptions_iff.mp hf).1.comp
      ((contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)).prodMk contDiffOn_const)
      fun _ hs ↦ ⟨hs, hc⟩
  obtain ⟨K, hLip⟩ := (hcd2.derivWithin (uniqueDiffOn_Icc zero_lt_one)
    (by decide)).exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨K, fun s hs hsign ↦ ?_⟩; let φ : ℝ → ℝ := fun x ↦ vM * (x + d₁) - f (x, c)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (vM - partialS f t c) t := fun t ht ↦ by
    have hdf : HasDerivAt (fun x ↦ f (x, c)) (partialS f t c) t := by
      rw [partialS_apply, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact ((hcd2.differentiableOn (by decide) t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    exact ((((hasDerivAt_id t).add_const d₁).const_mul vM).sub hdf).congr_deriv (by simp)
  have hmvt : ∀ {x y : ℝ}, x < y → Icc x y ⊆ Ioo 0 1 →
      ∃ ξ ∈ Ioo x y, φ y - φ x = (vM - partialS f ξ c) * (y - x) := fun {x y} hxy hsub ↦ by
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ vM - partialS f t c) hxy
      (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht))
    exact ⟨ξ, hξ, (div_eq_iff (sub_pos.mpr hxy).ne').mp hsl.symm⟩
  obtain ⟨ξ, hξ, hφ_eq, hξ_le⟩ :
      ∃ ξ ∈ Ioo (0 : ℝ) 1, φ s = (vM - partialS f ξ c) * (s - s₀) ∧ |ξ - s₀| ≤ |s - s₀| := by
    rcases lt_trichotomy s s₀ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, heq⟩ := hmvt hlt fun t ht ↦ ⟨hs.1.trans_le ht.1, ht.2.trans_lt hs₀.2⟩
      exact ⟨ξ, ⟨hs.1.trans hξ.1, hξ.2.trans hs₀.2⟩, by dsimp only [φ] at heq ⊢; linarith [hφ0],
        by rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hξ.1]⟩
    · exact ⟨s, hs, by simp [φ, hφ0], by simp⟩
    · obtain ⟨ξ, hξ, heq⟩ := hmvt hgt fun t ht ↦ ⟨hs₀.1.trans_le ht.1, ht.2.trans_lt hs.2⟩
      exact ⟨ξ, ⟨hs₀.1.trans hξ.1, hξ.2.trans hs.2⟩, by dsimp only [φ] at heq ⊢; linarith [hφ0],
        by rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hξ.2]⟩
  have hps_lip : |partialS f s₀ c - partialS f ξ c| ≤ (K : ℝ) * |ξ - s₀| := by
    simpa [partialS_apply, Real.dist_eq, abs_sub_comm] using lipschitzOnWith_iff_dist_le_mul.mp hLip
      s₀ (Ioo_subset_Icc_self hs₀) ξ (Ioo_subset_Icc_self hξ)
  have h1 := mul_le_mul_of_nonneg_right
    (hps_lip.trans (mul_le_mul_of_nonneg_left hξ_le K.coe_nonneg)) (abs_nonneg (s - s₀))
  have h2 := (le_abs_self ((partialS f s₀ c - partialS f ξ c) * (s - s₀))).trans_eq (abs_mul _ _)
  rw [mul_assoc, ← sq, sq_abs] at h1; dsimp only [φ] at hφ_eq; linarith

variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)

private lemma continuousOn_orbitS_c {cPlus cMinus κ v : ℝ} (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv : 0 < v) (s₀ : ℝ) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo cPlus cMinus) :
    ContinuousOn (orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀) (Ioo cPlus cMinus) := by
  have harg : ContinuousOn (fun x : ℝ ↦ ((κ, v), (s₀, (c₀, x)))) (Ioo cPlus cMinus) :=
    continuousOn_const.prodMk
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
  exact (continuousOn_orbitS sys hf ha hA hcP0 (hc₀.1.trans hc₀.2) hcM1).comp harg
    fun _ hx ↦ ⟨⟨hκ, hv⟩, trivial, hc₀, hx⟩

include hf ha hA in
private lemma continuousOn_sSlope_one {cPlus cMinus : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ sSlope sys f a A cMinus cPlus 1 q.1 q.2)
      (Ioi 0 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo cPlus cMinus)) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; set d₂ := adsorptionIntercept a cMinus cPlus
  obtain ⟨hd1, hchord, _⟩ := adsorption_chord_inequalities ha hcP0 hcPM hcM1
  let U : Set (ℝ × (ℝ × ℝ)) := Ioi 0 ×ˢ (Icc 0 1 ×ˢ Ioo cPlus cMinus)
  have hq01 : ∀ q ∈ U, q.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hq ↦ ⟨hq.2.1, hcP0.trans hq.2.2.1.le, hq.2.2.2.le.trans hcM1⟩
  have hnum : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ f q.2 - q.1 * (q.2.1 + d₁)) U :=
    ((fractionalFlowAssumptions_iff.mp hf).1.continuousOn.comp continuous_snd.continuousOn hq01).sub
      (continuous_fst.continuousOn.mul
        ((continuous_fst.comp continuous_snd).continuousOn.add continuousOn_const))
  have hcf : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ cFactor sys d₁ q.1) U := by
    cases sys with
    | nonEq => simp only [cFactor_nonEq]; exact (continuous_fst.continuousOn.mul
        continuousOn_const).inv₀ fun q hq ↦ mul_ne_zero (ne_of_gt hq.1) hd1.ne'
    | diff => simp only [cFactor_diff]; exact continuous_fst.continuousOn
  have hch : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ d₁ * q.2.2 - d₂ - a q.2.2) U :=
    ((continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn).sub
      continuousOn_const).sub ((adsorptionAssumptions_iff.mp ha).1.continuousOn.comp
      (continuous_snd.comp continuous_snd).continuousOn fun q hq ↦ (hq01 q hq).2)
  exact (hnum.div ((((capillaryAssumptions_iff.mp hA).1.continuousOn.comp
    continuous_snd.continuousOn hq01).mul hcf).mul hch) fun q hq ↦
      mul_ne_zero (mul_ne_zero ((capillaryAssumptions_iff.mp hA).2 q.2 (hq01 q hq)).ne'
        (cFactor_pos sys hd1 hq.1).ne') (hchord q.2.2 hq.2.2).ne).congr fun _ _ ↦ by
    simp only [sSlope_def, one_mul, Pi.mul_apply, Pi.div_apply, Function.comp_apply]; rfl

include hf ha hA in
private lemma exists_affineChord_sSlope_upper {cPlus cMinus v_lo vM s_a s_b : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1)
    (hv_lo : 0 < v_lo) (hvM : 0 < vM) (hsa : s_a ∈ Ioo (0 : ℝ) 1) (hsb : s_b ∈ Ioo (0 : ℝ) 1)
    (hgap : s_a < s_b)
    (hsa_eq : f (s_a, cPlus) = vM * (s_a + adsorptionChordSlope a cMinus cPlus))
    (hsb_eq : f (s_b, cMinus) = vM * (s_b + adsorptionChordSlope a cMinus cPlus))
    (hpsP : vM - partialS f s_a cPlus ≤ 0) (hpsM : 0 ≤ vM - partialS f s_b cMinus) :
    ∃ M_tot > 0, ∀ ⦃v : ℝ⦄, v ∈ Ico v_lo vM → ∀ c ∈ Ioo cPlus cMinus,
      sSlope sys f a A cMinus cPlus 1 v (affineChord cPlus cMinus s_a s_b c, c) ≤ M_tot := by
  have hcP_mem : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM_mem : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  obtain ⟨hd1, hchord_pos, _⟩ := adsorption_chord_inequalities ha hcP0 hcPM hcM1
  obtain ⟨_, _, _, _, _, _, _, hdL, hdR, hℓ_bounds, _⟩ := affineChord_props hcPM hgap
  obtain ⟨c_tent, hc_tent, htent⟩ := adsorption_chord_tent_lower ha hcP0 hcPM hcM1
  obtain ⟨K_c, hLip_f⟩ := (fractionalFlowAssumptions_iff.mp hf).1.exists_lipschitzOnWith
    (by decide) ((convex_Icc 0 1).prod (convex_Icc 0 1)) (isCompact_Icc.prod isCompact_Icc)
  have hlip_c : ∀ ⦃s c₁ c₂ : ℝ⦄, s ∈ Ioo (0 : ℝ) 1 → c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 →
      c₁ ≤ c₂ → |f (s, c₂) - f (s, c₁)| ≤ (K_c : ℝ) * (c₂ - c₁) := fun s c₁ c₂ hs hc₁ hc₂ h12 ↦ by
    simpa [Real.dist_eq, Prod.dist_eq, abs_of_nonneg (sub_nonneg.mpr h12),
      max_eq_right (sub_nonneg.mpr h12)] using lipschitzOnWith_iff_dist_le_mul.mp hLip_f
        (s, c₂) ⟨Ioo_subset_Icc_self hs, hc₂⟩ (s, c₁) ⟨Ioo_subset_Icc_self hs, hc₁⟩
  obtain ⟨K_P, hqP⟩ := exists_slice_quad_bound hf hcP_mem hsa (sub_eq_zero.mpr hsa_eq.symm)
  obtain ⟨K_M, hqM⟩ := exists_slice_quad_bound hf hcM_mem hsb (sub_eq_zero.mpr hsb_eq.symm)
  obtain ⟨m_A, _, hm_A_pos, hA_bd⟩ := exists_bounds_of_capillaryAssumptions hA
  set d₁ := adsorptionChordSlope a cMinus cPlus; set d₂ := adsorptionIntercept a cMinus cPlus
  set ℓ := affineChord cPlus cMinus s_a s_b; set μ := (s_b - s_a) / (cMinus - cPlus)
  let m_cf := min ((vM * d₁)⁻¹) v_lo; let K₂ : ℝ := max K_P K_M
  have hm_cf_pos : 0 < m_cf := lt_min (inv_pos.mpr (mul_pos hvM hd1)) hv_lo
  let d_den := m_A * m_cf * c_tent; let C_num := K₂ * μ ^ 2 + K_c
  have hd_den_pos : 0 < d_den := mul_pos (mul_pos hm_A_pos hm_cf_pos) hc_tent
  have hM_tot_pos : 0 < max 1 (C_num / d_den) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 (C_num / d_den), hM_tot_pos, fun v hv c hc ↦ ?_⟩
  have hℓ_Ioo : ℓ c ∈ Ioo (0 : ℝ) 1 :=
    ⟨hsa.1.trans (hℓ_bounds c hc).1, (hℓ_bounds c hc).2.trans hsb.2⟩
  have hc_01 : c ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hc.1.le, hc.2.le.trans hcM1⟩
  have hAp_ge : m_A ≤ A (ℓ c, c) := (hA_bd (ℓ c, c) ⟨Ioo_subset_Icc_self hℓ_Ioo, hc_01⟩).1
  have hcf_ge : m_cf ≤ cFactor sys d₁ v := by
    cases sys with
    | nonEq =>
      exact (cFactor_nonEq d₁ v).symm ▸ (min_le_left _ _).trans
        (inv_anti₀ (mul_pos (hv_lo.trans_le hv.1) hd1) (mul_le_mul_of_nonneg_right hv.2.le hd1.le))
    | diff => exact (cFactor_diff d₁ v).symm ▸ (min_le_right _ _).trans hv.1
  let g_c := a c - d₁ * c + d₂
  rw [show sSlope sys f a A cMinus cPlus 1 v (ℓ c, c) =
      (v * (ℓ c + d₁) - f (ℓ c, c)) / (A (ℓ c, c) * cFactor sys d₁ v * g_c) by
    rw [sSlope_def, one_mul, ← neg_div_neg_eq]; congr 1 <;> [ring; (dsimp only [g_c]; ring)]]
  have hden_pos : 0 < A (ℓ c, c) * cFactor sys d₁ v * g_c :=
    mul_pos (mul_pos (hm_A_pos.trans_le hAp_ge) (hm_cf_pos.trans_le hcf_ge))
      (by dsimp only [g_c]; linarith [hchord_pos c hc])
  rcases le_or_gt (v * (ℓ c + d₁) - f (ℓ c, c)) 0 with hnum_le | hnum_pos
  · exact (div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le).trans hM_tot_pos.le
  · set δ := min (c - cPlus) (cMinus - c) with hδ_def
    have hδ : 0 < δ := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
    have hv_le := mul_le_mul_of_nonneg_right hv.2.le (by linarith [hℓ_Ioo.1] : 0 ≤ ℓ c + d₁)
    have hK₂_nn : 0 ≤ K₂ := le_max_of_le_left K_P.coe_nonneg
    have hnum_ub : v * (ℓ c + d₁) - f (ℓ c, c) ≤ C_num * δ := by
      dsimp only [C_num]; rcases min_cases (c - cPlus) (cMinus - c) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hsq : (ℓ c - s_a) ^ 2 ≤ μ ^ 2 * (c - cPlus) := by
          rw [hdL c, mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hcP0, hc.2, hcM1]) (sq_nonneg μ)
        have hq := (hqP _ hℓ_Ioo (mul_nonpos_of_nonpos_of_nonneg hpsP
          (sub_nonneg.mpr (hℓ_bounds c hc).1.le))).trans
          (mul_le_mul_of_nonneg_right (le_max_left (K_P : ℝ) (K_M : ℝ)) (sq_nonneg _))
        rw [hδ_def, hmin]; linarith [(abs_le.mp (hlip_c hℓ_Ioo hcP_mem hc_01 hc.1.le)).1,
          mul_le_mul_of_nonneg_left hsq hK₂_nn]
      · have hsq : (ℓ c - s_b) ^ 2 ≤ μ ^ 2 * (cMinus - c) := by
          rw [← neg_sub s_b, neg_sq, hdR c, mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hcP0, hc.1, hcM1]) (sq_nonneg μ)
        have hq := (hqM _ hℓ_Ioo (mul_nonpos_of_nonneg_of_nonpos hpsM
          (sub_nonpos.mpr (hℓ_bounds c hc).2.le))).trans
          (mul_le_mul_of_nonneg_right (le_max_right (K_P : ℝ) (K_M : ℝ)) (sq_nonneg _))
        rw [hδ_def, hmin]; linarith [(abs_le.mp (hlip_c hℓ_Ioo hc_01 hcM_mem hc.2.le)).2,
          mul_le_mul_of_nonneg_left hsq hK₂_nn]
    have hden_lb : d_den * δ ≤ A (ℓ c, c) * cFactor sys d₁ v * g_c := by
      have hm_prod := mul_le_mul hAp_ge hcf_ge hm_cf_pos.le (hm_A_pos.le.trans hAp_ge)
      dsimp only [d_den]; linarith [mul_le_mul hm_prod (htent c hc) (mul_nonneg hc_tent.le hδ.le)
        (mul_nonneg (hm_A_pos.le.trans hAp_ge) (hm_cf_pos.le.trans hcf_ge))]
    exact ((div_le_div_of_nonneg_left hnum_pos.le (mul_pos hd_den_pos hδ) hden_lb).trans
      (div_le_div_of_nonneg_right hnum_ub (mul_pos hd_den_pos hδ).le)).trans
      ((mul_div_mul_right C_num d_den hδ.ne').trans_le (le_max_right _ _))

public section

/-- Leftward invariance of `{s ≤ 0}` along trajectories on `(c⁺, c⁻)`: once `orbitS` is
non-positive at `c_hit ∈ (c⁺, c⁻)`, it remains non-positive at every `c ∈ (c⁺, c_hit]`. -/
theorem orbitS_nonpos_of_nonpos_left {cPlus cMinus κ v s₀ c₀ c_hit c : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcM1 : cMinus ≤ 1) (hκ : 0 < κ) (hv : 0 < v)
    (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hc_hit : c_hit ∈ Ioo cPlus cMinus)
    (hhit : orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c_hit ≤ 0) (hc : c ∈ Ioc cPlus c_hit) :
    orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ≤ 0 := by
  rcases eq_or_lt_of_le hc.2 with rfl | hlt
  · exact hhit
  · by_contra hgt; push Not at hgt; have hcPM : cPlus < cMinus := hc₀.1.trans hc₀.2
    set S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
    obtain ⟨c0, hc0, hS0, hd_le⟩ := exists_first_zero_down (S := S) hlt
      ((continuousOn_orbitS_c sys hf ha hA hcP0 hcM1 hκ hv s₀ hc₀).mono
        fun x (hx : x ∈ Icc c c_hit) ↦ ⟨hc.1.trans_le hx.1, hx.2.trans_lt hc_hit.2⟩) hgt hhit
    have hc0_Ioo : c0 ∈ Ioo cPlus cMinus := ⟨hc.1.trans hc0.1, hc0.2.trans_lt hc_hit.2⟩
    have hder : HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S c0, c0)) c0 :=
      hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv s₀ hc₀ hc0_Ioo
        (by change S c0 ∈ Icc (0 : ℝ) 1; rw [hS0]; exact left_mem_Icc.mpr zero_le_one)
    have hle0 := hd_le _ hder; rw [hS0] at hle0
    have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
    have hf0 := ((fractionalFlowAssumptions_iff.mp hf).2.1 c0
      ⟨hcP0.trans hc0_Ioo.1.le, hc0_Ioo.2.le.trans hcM1⟩).1
    exact ((sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv (p := (0, c0))
      (left_mem_Icc.mpr zero_le_one) hc0_Ioo).mpr (by rw [hf0, zero_add]; positivity)).not_ge hle0

end

variable {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
  (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
  (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
include hf ha hcP0 hcP_lt hcM_gt hcM1

private lemma chord_saddle_bounds :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    cPlus < cMinus ∧ 0 < d₁ ∧ cPlus ∈ Icc (0 : ℝ) 1 ∧ cMinus ∈ Icc (0 : ℝ) 1 ∧
      1 / (1 + d₁) < vMin f d₁ ∧
      vMax f d₁ cPlus cMinus ≤ min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := by
  have hcPM := hcP_lt.trans hcM_gt; have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcP : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  exact ⟨hcPM, hd1, hcP, hcM, (vMin_and_cStar_spec hf hd1).2.2.1,
    (vMax_spec hf hd1 hcP hcM hcP_lt hcM_gt).2.1⟩

include hA in
private lemma exists_orbitS_sub_ge_on_subinterval {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioc (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    ∃ c₁ c₂ δ : ℝ, cPlus < c₁ ∧ c₁ < c₂ ∧ c₂ < cMinus ∧ 0 < δ ∧
      ∀ ⦃v : ℝ⦄, v ∈ Icc v₀ (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) →
        ∀ ⦃κ : ℝ⦄, 0 < κ → ∀ ⦃s₀ c₀ : ℝ⦄, c₀ ∈ Ioo cPlus cMinus →
          (∀ c ∈ Icc c₁ c₂, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Icc (0 : ℝ) 1) →
          κ * δ ≤ orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₂ -
            orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c₁ := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; set vM := vMax f d₁ cPlus cMinus
  obtain ⟨hcPM, hd1, hcP_m, hcM_m, hvm_gt1, _⟩ := chord_saddle_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv₀_pos : 0 < v₀ := lt_trans (by positivity) (hvm_gt1.trans hv₀.1)
  obtain ⟨a₁, a₂, ha₁_gt, ha12, ha₂_lt, hgap⟩ :=
    (vMax_spec hf hd1 hcP_m hcM_m hcP_lt hcM_gt).2.2.2.2.2 v₀ hv₀
  set c₁ := (2 * a₁ + a₂) / 3 with hc₁_def; set c₂ := (a₁ + 2 * a₂) / 3 with hc₂_def
  have hc₁_gt : cPlus < c₁ := (by linarith); have hc12 : c₁ < c₂ := (by linarith)
  have hc₂_lt : c₂ < cMinus := (by linarith); have hlen : 0 < c₂ - c₁ := sub_pos.mpr hc12
  let σ₁ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ sSlope sys f a A cMinus cPlus 1 q.1 q.2
  obtain ⟨qmin, hq, hq_le⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMinOn
    (s := Icc v₀ vM ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc c₁ c₂)) (f := σ₁)
    ⟨(v₀, (0, c₁)), left_mem_Icc.mpr hv₀.2, left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr hc12.le⟩
    ((continuousOn_sSlope_one sys hf ha hA hcP0 hcPM hcM1).mono fun q hq ↦
      ⟨hv₀_pos.trans_le hq.1.1, hq.2.1, hc₁_gt.trans_le hq.2.2.1, hq.2.2.2.trans_lt hc₂_lt⟩)
  have hε₀ : 0 < σ₁ qmin := (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 zero_lt_one
    (hv₀_pos.trans_le hq.1.1) hq.2.1 ⟨hc₁_gt.trans_le hq.2.2.1, hq.2.2.2.trans_lt hc₂_lt⟩).mpr
    ((hgap qmin.2.2 ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩ qmin.2.1 hq.2.1).trans_le
      (mul_le_mul_of_nonneg_right hq.1.1 (by linarith [hq.2.1.1])))
  refine ⟨c₁, c₂, σ₁ qmin * (c₂ - c₁), hc₁_gt, hc12, hc₂_lt, mul_pos hε₀ hlen,
    fun v hv κ hκ s₀ c₀ hc₀ hs ↦ ?_⟩
  set S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
  have hder : ∀ x ∈ Icc c₁ c₂, HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S x, x)) x :=
    fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ
      (hv₀_pos.trans_le hv.1) s₀ hc₀ ⟨hc₁_gt.trans_le hx.1, hx.2.trans_lt hc₂_lt⟩ (hs x hx)
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope S
    (fun x ↦ sSlope sys f a A cMinus cPlus κ v (S x, x)) hc12
    (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ hder x (Ioo_subset_Icc_self hx)
  have hmin : σ₁ qmin ≤ σ₁ (v, (S ξ, ξ)) :=
    hq_le ⟨hv, hs ξ (Ioo_subset_Icc_self hξ), Ioo_subset_Icc_self hξ⟩
  have hle : κ * σ₁ qmin ≤ sSlope sys f a A cMinus cPlus κ v (S ξ, ξ) := by
    simpa only [sSlope_def, one_mul, σ₁] using mul_le_mul_of_nonneg_left hmin hκ.le
  rw [hsl, le_div_iff₀ hlen] at hle; linarith
public section

/-- For fixed `κ > 0` and `0 ≤ c⁺ < c_* < c⁻ ≤ 1`, at most one wave speed
`v ∈ [1 / (1 + d₁), min(vTan c⁺, vTan c⁻)]` admits a saddle-to-saddle connecting orbit. -/
theorem lemma4_unique_v_of_hasSaddleConnection {κ v₁ v₂ : ℝ} (hκ : 0 < κ)
    (hv₁ : v₁ ∈ Icc (1 / (1 + adsorptionChordSlope a cMinus cPlus))
      (min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
        (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)))
    (hv₂ : v₂ ∈ Icc (1 / (1 + adsorptionChordSlope a cMinus cPlus))
      (min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
        (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)))
    (hconn₁ : HasSaddleConnection sys hf ha hA cMinus cPlus κ v₁)
    (hconn₂ : HasSaddleConnection sys hf ha hA cMinus cPlus κ v₂) : v₁ = v₂ := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  suffices hno : ∀ {u₁ u₂ : ℝ}, u₁ ∈ Icc (1 / (1 + d₁)) (min (vTan f d₁ cPlus) (vTan f d₁ cMinus)) →
      u₂ ∈ Icc (1 / (1 + d₁)) (min (vTan f d₁ cPlus) (vTan f d₁ cMinus)) → u₁ < u₂ →
      HasSaddleConnection sys hf ha hA cMinus cPlus κ u₁ →
      HasSaddleConnection sys hf ha hA cMinus cPlus κ u₂ → False by
    rcases lt_trichotomy v₁ v₂ with h | rfl | h
    exacts [(hno hv₁ hv₂ h hconn₁ hconn₂).elim, rfl, (hno hv₂ hv₁ h hconn₂ hconn₁).elim]
  obtain ⟨hcPM, hd1, hcP_m, hcM_m, _, _⟩ := chord_saddle_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  intro u₁ u₂ hu₁ hu₂ hu12 hc₁ hc₂; have hu₁_pos : 0 < u₁ := lt_of_lt_of_le (by positivity) hu₁.1
  obtain ⟨s₀₁, c₀₁, h₁⟩ := hasSaddleConnection_iff.mp hc₁
  obtain ⟨s₀₂, c₀₂, h₂⟩ := hasSaddleConnection_iff.mp hc₂
  obtain ⟨hc₀₁, _, hIoo₁, hPlus₁, hMinus₁⟩ := isConnectingOrbit_iff.mp h₁
  obtain ⟨hc₀₂, _, hIoo₂, hPlus₂, hMinus₂⟩ := isConnectingOrbit_iff.mp h₂
  obtain ⟨cX, hcX, hSeq, hd_le⟩ := exists_crossing_nhdsGT_nhdsLT hcPM
    (fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hu₁_pos s₀₁ hc₀₁ hx
      (Ioo_subset_Icc_self (hIoo₁ x hx)))
    (fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ (hu₁_pos.trans hu12)
      s₀₂ hc₀₂ hx (Ioo_subset_Icc_self (hIoo₂ x hx))) hPlus₁ hPlus₂
    (strictMonoOn_sLower hf hd1 hcP_m ⟨hu₁_pos, hu₁.2.trans (min_le_left _ _)⟩
      ⟨hu₁_pos.trans hu12, hu₂.2.trans (min_le_left _ _)⟩ hu12) hMinus₁ hMinus₂
    (strictAntiOn_sUpper hf hd1 hcM_m ⟨hu₁.1, hu₁.2.trans (min_le_right _ _)⟩
      ⟨hu₂.1, hu₂.2.trans (min_le_right _ _)⟩ hu12)
  have hsl₁_pos := (prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hu₁.1 hu₁.2 h₁).2.1 cX hcX
  have hsl_lt := sSlope_strictMono_v sys hf ha hA hcP0 hcM1 hκ hu₁_pos hu12
    (mem_omega_iff (p := (orbitS sys hf ha hA cMinus cPlus κ u₁ s₀₁ c₀₁ cX, cX)).mpr
      ⟨hIoo₁ cX hcX, hcX⟩) hsl₁_pos
  rw [← hSeq] at hd_le; linarith

/-- For `v ∈ (vMin, vMax]`, there exist `[c₁, c₂] ⊂ (c⁺, c⁻)` and `κ_hi > 0` such that for every
`κ > κ_hi`, no trajectory can stay inside `(0, 1)` across `[c₁, c₂]`. -/
theorem exists_upper_barrier_kappa {v : ℝ}
    (hv : v ∈ Ioc (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    ∃ c₁ c₂ κ_hi : ℝ, cPlus < c₁ ∧ c₁ < c₂ ∧ c₂ < cMinus ∧ 0 < κ_hi ∧
      ∀ ⦃κ : ℝ⦄, κ_hi < κ → ∀ (s₀ : ℝ) ⦃c₀ : ℝ⦄, c₀ ∈ Ioo cPlus cMinus →
        ¬ (∀ c ∈ Icc c₁ c₂, orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ c ∈ Ioo (0 : ℝ) 1) := by
  obtain ⟨c₁, c₂, δ, hc₁_gt, hc12, hc₂_lt, hδ, hsub_ge⟩ :=
    exists_orbitS_sub_ge_on_subinterval sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv
  refine ⟨c₁, c₂, 1 / δ, hc₁_gt, hc12, hc₂_lt, by positivity, fun κ hκ_gt s₀ c₀ hc₀ hIoo ↦ ?_⟩
  have hge := hsub_ge ⟨le_rfl, hv.2⟩ (lt_trans (by positivity) hκ_gt) hc₀
    fun x hx ↦ Ioo_subset_Icc_self (hIoo x hx)
  linarith [(one_div_mul_cancel hδ.ne').symm.trans_lt (mul_lt_mul_of_pos_right hκ_gt hδ),
    (hIoo c₁ (left_mem_Icc.mpr hc12.le)).1, (hIoo c₂ (right_mem_Icc.mpr hc12.le)).2]

/-- Large-`κ` barrier separation for `v ∈ (vMin, vMax]`: there exist `c₁ ∈ (c⁺, c⁻)` and
`κ_hi > 0` such that for `κ > κ_hi`, any orbit `< 1` has `S_u(c₁) ≤ 0 < S_s(c₁)`. -/
theorem upper_barrier_separation {v : ℝ}
    (hv : v ∈ Ioc (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    ∃ c₁ ∈ Ioo cPlus cMinus, ∃ κ_hi > 0, ∀ ⦃κ : ℝ⦄, κ_hi < κ →
      ∀ ⦃s_u c_u s_s c_s : ℝ⦄, c_u ∈ Ioo cPlus cMinus →
        (∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v s_u c_u c < 1) →
        (∀ c ∈ Ioo cPlus cMinus, 0 < orbitS sys hf ha hA cMinus cPlus κ v s_s c_s c) →
        orbitS sys hf ha hA cMinus cPlus κ v s_u c_u c₁ ≤ 0 ∧
          0 < orbitS sys hf ha hA cMinus cPlus κ v s_s c_s c₁ ∧
          orbitS sys hf ha hA cMinus cPlus κ v s_u c_u c₁ <
            orbitS sys hf ha hA cMinus cPlus κ v s_s c_s c₁ := by
  obtain ⟨_, _, _, _, hvm_gt1, _⟩ := chord_saddle_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  obtain ⟨c₁, _, κ_hi, hc₁_gt, hc12, hc₂_lt, hκ_hi, hbar⟩ :=
    exists_upper_barrier_kappa sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv
  have hv_pos := lt_trans (by positivity) (hvm_gt1.trans hv.1)
  have hc₁_Ioo : c₁ ∈ Ioo cPlus cMinus := ⟨hc₁_gt, hc12.trans hc₂_lt⟩
  refine ⟨c₁, hc₁_Ioo, κ_hi, hκ_hi, fun κ hκ s_u c_u s_s c_s hc_u hSu hSs ↦ ?_⟩
  have hSu_le : orbitS sys hf ha hA cMinus cPlus κ v s_u c_u c₁ ≤ 0 := by
    by_contra hgt; push Not at hgt; refine hbar hκ s_u hc_u fun c hc ↦ ?_
    have hc_Ioo : c ∈ Ioo cPlus cMinus := ⟨hc₁_gt.trans_le hc.1, hc.2.trans_lt hc₂_lt⟩
    exact ⟨lt_of_not_ge fun hle ↦ hgt.not_ge
      (orbitS_nonpos_of_nonpos_left sys hf ha hA hcP0 hcM1 (hκ_hi.trans hκ) hv_pos hc_u hc_Ioo hle
        ⟨hc₁_gt, hc.1⟩), hSu c hc_Ioo⟩
  exact ⟨hSu_le, hSs c₁ hc₁_Ioo, hSu_le.trans_lt (hSs c₁ hc₁_Ioo)⟩

/-- Uniform linear upper bound `κ ≤ C * (sUpper c⁻ v - sLower c⁺ v)` along saddle connections on
`[v₀, vMax]` for any fixed `v₀ ∈ (vMin, vMax)`. -/
theorem exists_kappa_le_mul_gap_of_hasSaddleConnection {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    ∃ C > 0, ∀ ⦃v : ℝ⦄, v ∈ Icc v₀ (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) →
      ∀ ⦃κ : ℝ⦄, 0 < κ → HasSaddleConnection sys hf ha hA cMinus cPlus κ v →
        κ ≤ C * (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v -
          sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) := by
  obtain ⟨_, _, _, _, hvMin_gt1, hvMax_le⟩ := chord_saddle_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  obtain ⟨c₁, c₂, δ, hc₁_gt, hc12, hc₂_lt, hδ, hsub_ge⟩ :=
    exists_orbitS_sub_ge_on_subinterval sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      (Ioo_subset_Ioc_self hv₀)
  refine ⟨1 / δ, by positivity, fun v hv κ hκ hconn ↦ ?_⟩
  obtain ⟨s₀, c₀, hconn'⟩ := hasSaddleConnection_iff.mp hconn
  obtain ⟨hc₀, _, hIoo, _, _⟩ := isConnectingOrbit_iff.mp hconn'
  have hbounds := (prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ
    ((hvMin_gt1.trans hv₀.1).le.trans hv.1) (hv.2.trans hvMax_le) hconn').2.2.2
  have hge := hsub_ge hv hκ hc₀ fun x hx ↦
    Ioo_subset_Icc_self (hIoo x ⟨hc₁_gt.trans_le hx.1, hx.2.trans_lt hc₂_lt⟩)
  simpa only [one_div_mul_eq_div] using (le_div_iff₀ hδ).mpr (by
    linarith [(hbounds c₁ ⟨hc₁_gt, hc12.trans hc₂_lt⟩).1,
      (hbounds c₂ ⟨hc₁_gt.trans hc12, hc₂_lt⟩).2])

/-- Small-`κ` barrier separation for `v ∈ (vMin, vMax)`: there exists `κ_lo > 0` such that for
`κ ∈ (0, κ_lo)`, any trajectory from `sLower c⁺ v` at `c⁺⁺` stays strictly below any trajectory
to `sUpper c⁻ v` at `c⁻⁻` across `(c⁺, c⁻)`. -/
theorem lower_barrier_separation {v : ℝ}
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    ∃ κ_lo > 0, ∀ ⦃κ : ℝ⦄, κ ∈ Ioo 0 κ_lo →
      ∀ ⦃s_u c_u s_s c_s : ℝ⦄, c_u ∈ Ioo cPlus cMinus → c_s ∈ Ioo cPlus cMinus →
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s_u c_u) (𝓝[<] cMinus)
          (𝓝 (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v)) →
        Tendsto (orbitS sys hf ha hA cMinus cPlus κ v s_s c_s) (𝓝[>] cPlus)
          (𝓝 (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v)) →
        ∀ c ∈ Ioo cPlus cMinus, orbitS sys hf ha hA cMinus cPlus κ v s_s c_s c <
          orbitS sys hf ha hA cMinus cPlus κ v s_u c_u c := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  obtain ⟨hcPM, hd1, hcP, hcM, hvm_gt1, hvM_le⟩ := chord_saddle_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv_gt1 := hvm_gt1.trans hv.1; have hv0 : 0 < v := lt_trans (by positivity) hv_gt1
  have hv_ltP : v < vTan f d₁ cPlus := hv.2.trans_le (hvM_le.trans (min_le_left _ _))
  have hv_ltM : v < vTan f d₁ cMinus := hv.2.trans_le (hvM_le.trans (min_le_right _ _))
  set s₁P := sLower f d₁ cPlus v; set s₂P := sUpper f d₁ cPlus v
  set s₁M := sLower f d₁ cMinus v; set s₂M := sUpper f d₁ cMinus v
  have hLP := sLower_spec hf hd1 hcP hv0 hv_ltP.le
  have hUM := sUpper_spec hf hd1 hcM hv_gt1.le hv_ltM.le
  have hs12P : s₁P < s₂P := (hLP.2.2.2.2.1 hv_ltP).1.trans
    ((sUpper_spec hf hd1 hcP hv_gt1.le hv_ltP.le).2.2.2.2.2.1 hv_ltP).1
  have hs12M : s₁M < s₂M := ((sLower_spec hf hd1 hcM hv0 hv_ltM.le).2.2.2.2.1 hv_ltM).1.trans
    (hUM.2.2.2.2.2.1 hv_ltM).1
  have hsPM := (vMax_spec hf hd1 hcP hcM hcP_lt hcM_gt).2.2.2.1 v ⟨hv.1.le, hv.2⟩
  set s₁ := min ((s₁P + min s₂P s₂M) / 2) ((2 * s₁P + s₂M) / 3)
  set s₂ := max ((max s₁P s₁M + s₂M) / 2) ((s₁P + 2 * s₂M) / 3)
  have hs₁_gt : s₁P < s₁ := lt_min (by linarith [lt_min hs12P hsPM]) (by linarith)
  have hs₁_ltP : s₁ < s₂P :=
    (min_le_left _ _).trans_lt (by linarith [min_le_left s₂P s₂M, lt_min hs12P hsPM])
  have hs12 : s₁ < s₂ := (min_le_right _ _).trans_lt
    ((by linarith : (2 * s₁P + s₂M) / 3 < (s₁P + 2 * s₂M) / 3).trans_le (le_max_right _ _))
  have hs₂_gtM : s₁M < s₂ := (by linarith [le_max_right s₁P s₁M, max_lt hsPM hs12M] :
    s₁M < (max s₁P s₁M + s₂M) / 2).trans_le (le_max_left _ _)
  have hs₂_lt : s₂ < s₂M := max_lt (by linarith [max_lt hsPM hs12M]) (by linarith)
  have hs₁_pos := hLP.1.1.trans hs₁_gt; have hs₂_lt1 := hs₂_lt.trans (hUM.2.2.2.2.1 hv_gt1)
  obtain ⟨hm_pos, hl₂_P, hl₂_M, hl₂_cont, hl₂_der, hl₂_P_lim, hl₂_M_lim, _, _, hl₂_Ioo_s,
    hl₂_Icc_s⟩ := affineChord_props hcPM hs12
  set l₂ := affineChord cPlus cMinus s₁ s₂; set m := (s₂ - s₁) / (cMinus - cPlus)
  have hl₂_01 : ∀ x ∈ Ioo cPlus cMinus, l₂ x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨hs₁_pos.le.trans (hl₂_Ioo_s x hx).1.le, (hl₂_Ioo_s x hx).2.le.trans hs₂_lt1.le⟩
  let φ : ℝ → ℝ := fun c ↦ f (l₂ c, c) - v * (l₂ c + d₁); let E := Icc cPlus cMinus ∩ φ ⁻¹' Iic 0
  have hφ_cont : ContinuousOn φ (Icc cPlus cMinus) :=
    ((fractionalFlowAssumptions_iff.mp hf).1.continuousOn.comp
      (hl₂_cont.continuousOn.prodMk continuousOn_id) fun c hc ↦
        ⟨⟨hs₁_pos.le.trans (hl₂_Icc_s c hc).1, (hl₂_Icc_s c hc).2.trans hs₂_lt1.le⟩,
          hcP0.trans hc.1, hc.2.trans hcM1⟩).sub
      (continuousOn_const.mul (hl₂_cont.continuousOn.add continuousOn_const))
  have hφP : 0 < φ cPlus := by
    simpa only [φ, hl₂_P, sub_pos] using
      mul_add_lt_f_between hf hd1 hcP hv_gt1.le hv_ltP hs₁_gt hs₁_ltP
  have hφM : 0 < φ cMinus := by
    simpa only [φ, hl₂_M, sub_pos] using
      mul_add_lt_f_between hf hd1 hcM hv_gt1.le hv_ltM hs₂_gtM hs₂_lt
  have hE_sub : E ⊆ Ioo cPlus cMinus := fun c hc ↦
    ⟨lt_of_le_of_ne hc.1.1 fun h ↦ hφP.not_ge (h ▸ hc.2),
      lt_of_le_of_ne hc.1.2 fun h ↦ hφM.not_ge (h ▸ hc.2)⟩
  obtain ⟨M, _, hsl1_le⟩ :
      ∃ M ≥ 1, ∀ c ∈ Ioo cPlus cMinus, sSlope sys f a A cMinus cPlus 1 v (l₂ c, c) ≤ M := by
    have hneg : ∀ c ∈ Ioo cPlus cMinus, c ∉ E → sSlope sys f a A cMinus cPlus 1 v (l₂ c, c) < 0 :=
      fun c hc hnot ↦ (sSlope_neg_iff sys ha hA hcP0 hcPM hcM1 zero_lt_one hv0 (p := (l₂ c, c))
        (hl₂_01 c hc) hc).mpr (sub_pos.mp (not_le.mp fun hle ↦ hnot ⟨Ioo_subset_Icc_self hc, hle⟩))
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · exact ⟨1, le_rfl, fun c hc ↦ (hneg c hc (by simp [hE0])).le.trans zero_le_one⟩
    · obtain ⟨cmax, _, hcmax⟩ := (isCompact_Icc.of_isClosed_subset
          (hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
          inter_subset_left).exists_isMaxOn hEne
        ((continuousOn_sSlope_one sys hf ha hA hcP0 hcPM hcM1).comp
          (continuousOn_const.prodMk (hl₂_cont.continuousOn.prodMk continuousOn_id))
          fun c hc ↦ ⟨hv0, hl₂_01 c (hE_sub hc), hE_sub hc⟩)
      refine ⟨max 1 (sSlope sys f a A cMinus cPlus 1 v (l₂ cmax, cmax)), le_max_left _ _,
        fun c hc ↦ ?_⟩
      by_cases hcE : c ∈ E
      exacts [(hcmax hcE).trans (le_max_right _ _),
        ((hneg c hc hcE).le.trans zero_le_one).trans (le_max_left _ _)]
  let κ_lo := m / (M + 1); have hκ_lo_pos : 0 < κ_lo := div_pos hm_pos (by linarith)
  have hsl_lt_m : ∀ ⦃κ : ℝ⦄, κ ∈ Ioo 0 κ_lo → ∀ x ∈ Ioo cPlus cMinus,
      sSlope sys f a A cMinus cPlus κ v (l₂ x, x) < m := fun κ hκ x hx ↦ by
    set σ := sSlope sys f a A cMinus cPlus 1 v (l₂ x, x)
    rw [show sSlope sys f a A cMinus cPlus κ v (l₂ x, x) = κ * σ by simp [sSlope_def, σ]]
    rcases le_or_gt σ 0 with hσ | hσ
    · exact (mul_nonpos_of_nonneg_of_nonpos hκ.1.le hσ).trans_lt hm_pos
    · linarith [mul_lt_mul_of_pos_right hκ.2 hσ,
        mul_le_mul_of_nonneg_left (hsl1_le x hx) hκ_lo_pos.le, show κ_lo * M < m by
          dsimp only [κ_lo]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith]
  refine ⟨κ_lo, hκ_lo_pos, fun κ hκ s_u c_u s_s c_s hc_u hc_s hSu_lim hSs_lim c hc ↦ ?_⟩
  have hS_cont : ∀ {s₀ c₀ x₁ x₂ : ℝ}, c₀ ∈ Ioo cPlus cMinus → cPlus < x₁ → x₂ < cMinus →
      ContinuousOn (fun x ↦ orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ x - l₂ x) (Icc x₁ x₂) :=
    fun {s₀ _ x₁ x₂} hc₀ hx₁ hx₂ ↦ ((continuousOn_orbitS_c sys hf ha hA hcP0 hcM1 hκ.1 hv0 s₀
      hc₀).mono fun _ (hx : _ ∈ Icc x₁ x₂) ↦ ⟨hx₁.trans_le hx.1, hx.2.trans_lt hx₂⟩).sub
      hl₂_cont.continuousOn
  have hno_cross : ∀ {s₀ c₀ x₀ : ℝ}, c₀ ∈ Ioo cPlus cMinus → x₀ ∈ Ioo cPlus cMinus →
      orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ x₀ - l₂ x₀ = 0 →
      (∀ d, HasDerivAt (fun x ↦ orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀ x - l₂ x) d x₀ →
        0 ≤ d) → False := fun {s₀ c₀ x₀} hc₀ hx₀ heq hd ↦ by
    set S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀; have hSeq := sub_eq_zero.mp heq
    have hder : HasDerivAt S (sSlope sys f a A cMinus cPlus κ v (S x₀, x₀)) x₀ :=
      hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ.1 hv0 s₀ hc₀ hx₀
        (by change S x₀ ∈ Icc (0 : ℝ) 1; rw [hSeq]; exact hl₂_01 x₀ hx₀)
    have hge := hd _ (hder.sub (hl₂_der x₀)); rw [hSeq] at hge; linarith [hsl_lt_m hκ x₀ hx₀]
  have hl₂_lt_Su : l₂ c < orbitS sys hf ha hA cMinus cPlus κ v s_u c_u c := by
    by_contra hle; push Not at hle
    obtain ⟨b, hb_d, hb_m⟩ := (((hSu_lim.sub hl₂_M_lim).eventually
      (Ioi_mem_nhds (sub_pos.mpr hs₂_lt))).and (Ioo_mem_nhdsLT hc.2)).exists
    obtain ⟨x₀, hx₀, heq₀, hd₀⟩ := exists_last_zero_up hb_m.1 (hS_cont hc_u hc.1 hb_m.2)
      (by linarith) (by linarith [hb_d])
    exact hno_cross hc_u ⟨hc.1.trans_le hx₀.1, hx₀.2.trans hb_m.2⟩ heq₀ hd₀
  have hSs_lt_l₂ : orbitS sys hf ha hA cMinus cPlus κ v s_s c_s c < l₂ c := by
    by_contra hge; push Not at hge
    obtain ⟨a₀, ha₀_d, ha₀_m⟩ := (((hl₂_P_lim.sub hSs_lim).eventually
      (Ioi_mem_nhds (sub_pos.mpr hs₁_gt))).and (Ioo_mem_nhdsGT hc.1)).exists
    obtain ⟨x₀, hx₀, heq₀, hd₀⟩ := exists_first_zero_up ha₀_m.2 (hS_cont hc_s ha₀_m.1 hc.2)
      (by linarith [ha₀_d]) (by linarith)
    exact hno_cross hc_s ⟨ha₀_m.1.trans hx₀.1, hx₀.2.trans_lt hc.2⟩ heq₀ hd₀
  exact hSs_lt_l₂.trans hl₂_lt_Su

/-- When `sLower c⁺ vMax < sUpper c⁻ vMax`, there exists `κ_lo > 0` such that every saddle
connection at wave speed `v ∈ [(vMin + vMax) / 2, vMax)` satisfies `κ_lo ≤ κ`. -/
theorem exists_pos_kappa_le_of_hasSaddleConnection_typeII_IV
    (hgap : sLower f (adsorptionChordSlope a cMinus cPlus) cPlus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) <
      sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    ∃ κ_lo > 0, ∀ ⦃v : ℝ⦄, v ∈ Ico ((vMin f (adsorptionChordSlope a cMinus cPlus) +
        vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) / 2)
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) →
      ∀ ⦃κ : ℝ⦄, 0 < κ → HasSaddleConnection sys hf ha hA cMinus cPlus κ v → κ_lo ≤ κ := by
  set d₁ := adsorptionChordSlope a cMinus cPlus; set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus; set v_lo := (vm + vM) / 2 with hv_lo_def
  obtain ⟨hcPM, hd1, hcP, hcM, hvm_gt1, hvM_le⟩ := chord_saddle_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hvm_lt_vM : vm < vM := (vMax_spec hf hd1 hcP hcM hcP_lt hcM_gt).1
  have hvM_gt1 : 1 / (1 + d₁) < vM := hvm_gt1.trans hvm_lt_vM
  have hvM_pos := lt_trans (by positivity) hvM_gt1; have hv_lo_gt : vm < v_lo := by linarith
  have hv_lo_pos : 0 < v_lo := lt_trans (by positivity) (hvm_gt1.trans hv_lo_gt)
  have hvM_le_P := hvM_le.trans (min_le_left _ _); have hvM_le_M := hvM_le.trans (min_le_right _ _)
  set s_a := sLower f d₁ cPlus vM; set s_b := sUpper f d₁ cMinus vM
  have hL := sLower_spec hf hd1 hcP hvM_pos hvM_le_P
  have hU := sUpper_spec hf hd1 hcM hvM_gt1.le hvM_le_M
  have hsa : s_a ∈ Ioo (0 : ℝ) 1 := ⟨hL.1.1, hL.1.2.trans_lt (raySlope_unimodal hf hd1 hcP).1.2⟩
  have hsb : s_b ∈ Ioo (0 : ℝ) 1 :=
    ⟨(raySlope_unimodal hf hd1 hcM).1.1.trans_le hU.1.1, hU.2.2.2.2.1 hvM_gt1⟩
  have hpsP : vM - partialS f s_a cPlus ≤ 0 := by
    rcases eq_or_lt_of_le hvM_le_P with h | h
    · have hN := (raySlope_unimodal hf hd1 hcP).2.1
      rw [← hL.2.2.2.2.2 h, rayNumer_apply, hL.2.1] at hN; nlinarith [hsa.1]
    · linarith [(hL.2.2.2.2.1 h).2]
  have hpsM : 0 ≤ vM - partialS f s_b cMinus := by
    rcases eq_or_lt_of_le hvM_le_M with h | h
    · have hN := (raySlope_unimodal hf hd1 hcM).2.1
      rw [← hU.2.2.2.2.2.2 h, rayNumer_apply, hU.2.1] at hN; nlinarith [hsb.1]
    · linarith [(hU.2.2.2.2.2.1 h).2]
  obtain ⟨hμ_pos, _, _, _, hℓ_der, hℓP_lim, hℓM_lim, _, _, _, _⟩ := affineChord_props hcPM hgap
  obtain ⟨M_tot, hM_tot_pos, hsl1_ub⟩ := exists_affineChord_sSlope_upper sys hf ha hA hcP0 hcPM hcM1
    hv_lo_pos hvM_pos hsa hsb hgap hL.2.1 hU.2.1 hpsP hpsM
  set ℓ := affineChord cPlus cMinus s_a s_b; set μ := (s_b - s_a) / (cMinus - cPlus)
  refine ⟨μ / M_tot, div_pos hμ_pos hM_tot_pos, fun v hv κ hκ hconn ↦ ?_⟩
  have hv_ge1 := (hvm_gt1.trans hv_lo_gt).le.trans hv.1; have hv_pos := hv_lo_pos.trans_le hv.1
  obtain ⟨s₀, c₀, hconn'⟩ := hasSaddleConnection_iff.mp hconn
  obtain ⟨hc₀, _, hIoo, hPlus, hMinus⟩ := isConnectingOrbit_iff.mp hconn'
  obtain ⟨cX, hcX, hSeq, hd_le⟩ := exists_crossing_nhdsGT_nhdsLT hcPM
    (fun x hx ↦ hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ hv_pos s₀ hc₀ hx
      (Ioo_subset_Icc_self (hIoo x hx)))
    (fun x _ ↦ hℓ_der x) hPlus hℓP_lim
    (strictMonoOn_sLower hf hd1 hcP ⟨hv_pos, hv.2.le.trans hvM_le_P⟩ ⟨hvM_pos, hvM_le_P⟩ hv.2)
    hMinus hℓM_lim
    (strictAntiOn_sUpper hf hd1 hcM ⟨hv_ge1, hv.2.le.trans hvM_le_M⟩ ⟨hvM_gt1.le, hvM_le_M⟩ hv.2)
  rw [hSeq, show sSlope sys f a A cMinus cPlus κ v (ℓ cX, cX) =
    κ * sSlope sys f a A cMinus cPlus 1 v (ℓ cX, cX) by simp [sSlope_def]] at hd_le
  exact (div_le_iff₀ hM_tot_pos).mpr
    (hd_le.trans (mul_le_mul_of_nonneg_left (hsl1_ub hv cX hcX) hκ.le))

end
end Papers.arxiv_2111_15001
end
