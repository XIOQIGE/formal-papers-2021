module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ExtendedTwiceDiff
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.PartlySmooth
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Hypomonotonicity, Extended Twice Differentiability, and Second-Order Sum Rules

This module formalizes Lemma 2.1, Lemma 3.1, and
Theorem 3.1 of Chieu, Trang, and Tuan (arXiv:2109.03399):

- `Papers.arxiv_2109_03399.lemma_2_1_proxRegular_hypomonotone`: local hypomonotonicity of the
  limiting subdifferential for prox-regular, subdifferentially continuous functions (Lemma 2.1).
- `Papers.arxiv_2109_03399.lemma_3_1_extendedTwiceDiff`: limiting subdifferential singleton,
  first-order subdifferential expansion, strict differentiability, and quadratic expansion of an
  extended twice differentiable function (Lemma 3.1).
- `Papers.arxiv_2109_03399.isLocallyLowerSemicontinuousAt_add_of_isExtendedTwiceDiffAt`,
  `Papers.arxiv_2109_03399.innerLimitingSubdiff_add_eq_of_isExtendedTwiceDiffAt`,
  `Papers.arxiv_2109_03399.mem_innerLimitingSubdiff_add_iff_of_isExtendedTwiceDiffAt`,
  `Papers.arxiv_2109_03399.subderiv_add_of_isExtendedTwiceDiffAt`, and
  `Papers.arxiv_2109_03399.isSubdifferentiallyContinuousAtFor_add_of_isExtendedTwiceDiffAt`:
  first-order sum rules for an extended twice differentiable perturbation of a locally lower
  semicontinuous function.
- `Papers.arxiv_2109_03399.theorem_3_1_graphicalDeriv`,
  `Papers.arxiv_2109_03399.theorem_3_1_graphicalDeriv_of_lowerSemicontinuous`,
  `Papers.arxiv_2109_03399.theorem_3_1_graphicalDeriv_of_subdiffCont`,
  `Papers.arxiv_2109_03399.theorem_3_1_secondSubderiv`,
  `Papers.arxiv_2109_03399.theorem_3_1_parabolicSubderiv`, and
  `Papers.arxiv_2109_03399.theorem_3_1`: exact equality sum rules for the subgradient graphical
  derivative, second subderivative, and parabolic subderivative (Theorem 3.1).

All proofs use standard Lean axioms only.
-/

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

public section

namespace Papers.arxiv_2109_03399

/-! ### Private Helpers -/

section PrivateHelpers

private lemma ereal_neg_add_add_cancel {a : ℝ} (b : EReal) :
    -((a : EReal)) + ((a : EReal) + b) = b := by
  cases b with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

private lemma ereal_add_neg_coe_cancel (r : ℝ) (x : EReal) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  cases x with
  | bot => simp
  | top => simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

private noncomputable def ereal_orderIsoAddCoe (r : ℝ) : EReal ≃o EReal where
  toFun x := x + (r : EReal)
  invFun x := x + ((-r : ℝ) : EReal)
  left_inv x := ereal_add_neg_coe_cancel r x
  right_inv x := by simpa [neg_neg] using ereal_add_neg_coe_cancel (-r) x
  map_rel_iff' {x y} := ⟨fun h ↦ by
    change x + (r : EReal) ≤ y + (r : EReal) at h
    have h' := add_le_add_left h ((-r : ℝ) : EReal)
    rwa [ereal_add_neg_coe_cancel r, ereal_add_neg_coe_cancel r] at h',
    fun h ↦ add_le_add_left h (r : EReal)⟩

private lemma ereal_liminf_mono {α : Type*} {l : Filter α} {u v : α → EReal}
    (h : u ≤ᶠ[l] v) : Filter.liminf u l ≤ Filter.liminf v l := by
  rw [liminf_eq, liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (ha.and h).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_liminf_orderIso {α : Type*} {l : Filter α} (e : EReal ≃o EReal)
    (g : α → EReal) : Filter.liminf (fun x ↦ e (g x)) l = e (Filter.liminf g l) := by
  refine le_antisymm ?_ ?_
  · rw [liminf_eq, sSup_le_iff]
    intro c hc
    rw [← e.apply_symm_apply c]
    exact e.monotone (by
      rw [liminf_eq]
      exact le_sSup (hc.mono fun _ hx ↦ e.symm_apply_le.2 hx))
  · rw [← e.le_symm_apply, liminf_eq, sSup_le_iff]
    intro b hb
    rw [e.le_symm_apply, liminf_eq]
    exact le_sSup (hb.mono fun _ hx ↦ e.monotone hx)

private lemma ereal_liminf_add_const {α : Type*} {l : Filter α} (g : α → EReal) (r : ℝ) :
    Filter.liminf (fun x ↦ g x + (r : EReal)) l = Filter.liminf g l + (r : EReal) :=
  ereal_liminf_orderIso (ereal_orderIsoAddCoe r) g

private lemma ereal_liminf_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf u l + (c : EReal) ≤ Filter.liminf (fun x ↦ u x + (v x : EReal)) l := by
  have hε : ∀ ε > (0 : ℝ), Filter.liminf u l + ((c - ε : ℝ) : EReal) ≤
      Filter.liminf (fun x ↦ u x + (v x : EReal)) l := fun ε hε ↦ by
    rw [← ereal_liminf_add_const]
    refine ereal_liminf_mono ?_
    filter_upwards [hv.eventually (Ioi_mem_nhds (show c - ε < c by linarith))] with x hx
    exact add_le_add_right (EReal.coe_le_coe_iff.2 hx.le) (u x)
  cases hL : Filter.liminf u l with
  | bot => simp
  | top =>
    have h1 := hε 1 zero_lt_one
    rw [hL, EReal.top_add_coe] at h1
    simpa [EReal.top_add_coe] using h1
  | coe a =>
    rw [← EReal.coe_add]
    cases hR : Filter.liminf (fun x ↦ u x + (v x : EReal)) l with
    | bot =>
      have h1 := hε 1 zero_lt_one
      rw [hL, hR, ← EReal.coe_add] at h1
      exact False.elim ((EReal.bot_lt_coe _).not_ge h1)
    | top => exact le_top
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hεpos ↦ ?_
      have h1 := hε ε hεpos
      rw [hL, hR, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith

private lemma ereal_liminf_add_tendsto_coe {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf (fun x ↦ u x + (v x : EReal)) l = Filter.liminf u l + (c : EReal) := by
  refine le_antisymm ?_ (ereal_liminf_add_tendsto_coe_le hv)
  have hrev := ereal_liminf_add_tendsto_coe_le (u := fun x ↦ u x + (v x : EReal))
    (v := fun x ↦ -v x) (c := -c) hv.neg
  have hcancel : (fun x ↦ u x + (v x : EReal) + ((-v x : ℝ) : EReal)) = u := by
    ext x
    exact ereal_add_neg_coe_cancel (v x) (u x)
  rw [hcancel] at hrev
  have hadd := add_le_add_left hrev (c : EReal)
  have hc := ereal_add_neg_coe_cancel (-c) (Filter.liminf (fun x ↦ u x + (v x : EReal)) l)
  simp only [neg_neg] at hc
  rwa [hc] at hadd

private lemma ereal_pos_mul_add_coe {c : ℝ} (hc : 0 < c) (y : EReal) (r : ℝ) :
    (c : EReal) * (y + (r : EReal)) = (c : EReal) * y + ((c * r : ℝ) : EReal) := by
  have hc' : (0 : EReal) < (c : EReal) := EReal.coe_pos.2 hc
  cases y with
  | bot => simp [EReal.mul_bot_of_pos hc']
  | top => rw [EReal.top_add_coe, EReal.mul_top_of_pos hc', EReal.top_add_coe]
  | coe a =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring

private lemma ereal_coe_add_add_coe (a b₁ b₂ c : ℝ) (y : EReal) (h : a + c = b₁ + b₂) :
    (a : EReal) + y + (c : EReal) = (y + (b₁ : EReal)) + (b₂ : EReal) := by
  cases y with
  | bot => simp
  | top => simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    linarith

private lemma ereal_add_coe_ne_bot_iff {a : ℝ} {b : EReal} :
    (a : EReal) + b ≠ ⊥ ↔ b ≠ ⊥ := by
  cases b with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add]; simp

private lemma ereal_add_coe_ne_top_iff {a : ℝ} {b : EReal} :
    (a : EReal) + b ≠ ⊤ ↔ b ≠ ⊤ := by
  cases b with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add]; simp

private lemma ereal_toReal_add_of_finite {a b : EReal}
    (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤) (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    (a + b).toReal = a.toReal + b.toReal := by
  conv_lhs => rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_add]
  exact EReal.toReal_coe _

private lemma isLocallyLowerSemicontinuousAt_of_lowerSemicontinuousAt_closedBall
    {H : Type*} [NormedAddCommGroup H]
    {ψ : H → EReal} {xBar u : H} {r : ℝ}
    (hu_ball : u ∈ Metric.ball xBar r)
    (hψ_bot : ψ u ≠ ⊥) (hψ_top : ψ u ≠ ⊤)
    (hlsc : ∀ x ∈ Metric.closedBall xBar r, LowerSemicontinuousAt ψ x) :
    IsLocallyLowerSemicontinuousAt ψ u := by
  have hu_lt : ‖u - xBar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
  let ε : ℝ := (r - ‖u - xBar‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine isLocallyLowerSemicontinuousAt_iff.mpr ⟨hψ_bot, hψ_top, ε, hε, fun α _ ↦ ?_⟩
  refine isSeqClosed_iff_isClosed.1 fun vSeq v hv_mem hv_lim ↦ ?_
  have hv_norm : ‖v - u‖ ≤ ε :=
    isClosed_Iic.mem_of_tendsto (hv_lim.sub tendsto_const_nhds).norm
      (Eventually.of_forall fun k ↦ (hv_mem k).1)
  refine ⟨hv_norm, ?_⟩
  have hv_cb : v ∈ Metric.closedBall xBar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖v - xBar‖ = ‖(v - u) + (u - xBar)‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u - xBar‖ := norm_add_le _ _
      _ ≤ r := by dsimp [ε] at hv_norm; linarith
  by_contra hnot
  push Not at hnot
  have hev := hv_lim.eventually (hlsc v hv_cb (α : EReal) hnot)
  obtain ⟨k, hk⟩ := hev.exists
  exact hk.not_ge (hv_mem k).2

private lemma lowerSemicontinuousAt_add_of_continuousAt_coe
    {H : Type*} [NormedAddCommGroup H]
    {φ ψ : H → EReal} {x : H}
    (hφ_fin : ∀ᶠ y in 𝓝 x, φ y ≠ ⊥ ∧ φ y ≠ ⊤)
    (hφ_cont : ContinuousAt (fun y ↦ (φ y).toReal) x)
    (hψ_lsc : LowerSemicontinuousAt ψ x) :
    LowerSemicontinuousAt (fun y ↦ φ y + ψ y) x := by
  intro a ha
  dsimp only at ha
  have hx_fin := hφ_fin.self_of_nhds
  have hφx : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx_fin.2 hx_fin.1).symm
  cases hψx : ψ x with
  | bot =>
    rw [hφx, hψx] at ha
    simp at ha
  | top =>
    cases a with
    | bot =>
      have hψ0 : ∀ᶠ y in 𝓝 x, (0 : EReal) < ψ y :=
        hψ_lsc (0 : EReal) (show (0 : EReal) < ψ x by rw [hψx]; exact EReal.coe_lt_top 0)
      filter_upwards [hφ_fin, hψ0] with y hy_fin hy_psi
      change (⊥ : EReal) < φ y + ψ y
      rw [← EReal.coe_toReal hy_fin.2 hy_fin.1]
      exact (EReal.bot_lt_coe ((φ y).toReal + 0)).trans_le (by
        rw [EReal.coe_add]
        exact add_le_add_right hy_psi.le _)
    | top =>
      rw [hφx, hψx] at ha
      simp at ha
    | coe r =>
      let M : ℝ := r - (φ x).toReal + 2
      have hφ_ev : ∀ᶠ y in 𝓝 x, (φ x).toReal - 1 < (φ y).toReal :=
        hφ_cont.tendsto.eventually (Ioi_mem_nhds (by linarith))
      have hψ_ev : ∀ᶠ y in 𝓝 x, (M : EReal) < ψ y :=
        hψ_lsc (M : EReal) (show (M : EReal) < ψ x by rw [hψx]; exact EReal.coe_lt_top M)
      filter_upwards [hφ_fin, hφ_ev, hψ_ev] with y hy_fin hy_φ hy_ψ
      change (r : EReal) < φ y + ψ y
      rw [← EReal.coe_toReal hy_fin.2 hy_fin.1]
      have hlt : (r : EReal) < (((φ y).toReal + M : ℝ) : EReal) := by
        exact_mod_cast (by dsimp [M]; linarith : r < (φ y).toReal + M)
      rw [EReal.coe_add] at hlt
      exact hlt.trans_le (add_le_add_right hy_ψ.le _)
  | coe b =>
    rw [hφx, hψx, ← EReal.coe_add] at ha
    obtain ⟨r, har, hrb⟩ := EReal.exists_between_coe_real ha
    have hr_lt : r < (φ x).toReal + b := EReal.coe_lt_coe_iff.mp hrb
    let δ : ℝ := ((φ x).toReal + b - r) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hφ_ev : ∀ᶠ y in 𝓝 x, (φ x).toReal - δ < (φ y).toReal :=
      hφ_cont.tendsto.eventually (Ioi_mem_nhds (by linarith))
    have hψ_ev : ∀ᶠ y in 𝓝 x, ((b - δ : ℝ) : EReal) < ψ y :=
      hψ_lsc ((b - δ : ℝ) : EReal) (show ((b - δ : ℝ) : EReal) < ψ x by
        rw [hψx]
        exact EReal.coe_lt_coe_iff.2 (by linarith))
    filter_upwards [hφ_fin, hφ_ev, hψ_ev] with y hy_fin hy_φ hy_ψ
    change a < φ y + ψ y
    rw [← EReal.coe_toReal hy_fin.2 hy_fin.1]
    have hsum : (r : EReal) ≤ (((φ y).toReal + (b - δ) : ℝ) : EReal) := by
      exact_mod_cast (by dsimp [δ] at hy_φ ⊢; linarith : r ≤ (φ y).toReal + (b - δ))
    rw [EReal.coe_add] at hsum
    exact har.trans_le (hsum.trans (add_le_add_right hy_ψ.le _))

private lemma isLocallyLowerSemicontinuousAt_of_closed_sublevels
    {H : Type*} [NormedAddCommGroup H]
    {f : H → EReal} {xBar u : H} {ε : ℝ}
    (hε : 0 < ε) (hu_bot : f u ≠ ⊥) (hu_top : f u ≠ ⊤)
    (hclosed : ∀ β : ℝ, β ≤ (f xBar).toReal + ε →
      IsClosed {v : H | ‖v - xBar‖ ≤ ε ∧ f v ≤ (β : EReal)})
    (hu_dist : ‖u - xBar‖ ≤ ε / 2)
    (hu_val : (f u).toReal ≤ (f xBar).toReal + ε / 2) :
    IsLocallyLowerSemicontinuousAt f u := by
  rw [isLocallyLowerSemicontinuousAt_iff]
  refine ⟨hu_bot, hu_top, ε / 2, half_pos hε, fun β hβ ↦ ?_⟩
  have heq : {v : H | ‖v - u‖ ≤ ε / 2 ∧ f v ≤ (β : EReal)} =
      Metric.closedBall u (ε / 2) ∩ {v : H | ‖v - xBar‖ ≤ ε ∧ f v ≤ (β : EReal)} := by
    ext v
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hv, hfv⟩ ↦ ⟨hv, ?_, hfv⟩, fun ⟨hv, _, hfv⟩ ↦ ⟨hv, hfv⟩⟩
    calc ‖v - xBar‖ = ‖(v - u) + (u - xBar)‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u - xBar‖ := norm_add_le _ _
      _ ≤ ε := by linarith
  rw [heq]
  exact Metric.isClosed_closedBall.inter (hclosed β (by linarith))

private lemma graphicalDeriv_innerLimitingSubdiff_congr_nhds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₁ f₂ : H → EReal} {xBar vBar w : H}
    (h : f₁ =ᶠ[𝓝 xBar] f₂) :
    graphicalDeriv (innerLimitingSubdiff f₁) xBar vBar w =
      graphicalDeriv (innerLimitingSubdiff f₂) xBar vBar w := by
  rcases mem_nhds_iff.mp h with ⟨W, hW_sub, hW_open, hxW⟩
  have hsub_eq : ∀ x ∈ W, innerLimitingSubdiff f₁ x = innerLimitingSubdiff f₂ x := fun x hx ↦
    innerLimitingSubdiff_congr_nhds (Filter.mem_of_superset (hW_open.mem_nhds hx) hW_sub)
  ext z
  simp only [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos_eventually]
  refine exists₂_congr fun t p ↦ and_congr_right fun _ ↦ and_congr_right fun ht0 ↦
    and_congr_right fun hp ↦ ?_
  have hx_tend : Tendsto (fun k ↦ xBar + t k • (p k).1) atTop (𝓝 xBar) := by
    have h1 := ((continuous_fst.tendsto (w, z)).comp hp)
    simpa using (tendsto_const_nhds (x := xBar)).add (ht0.smul h1)
  have hxW_ev : ∀ᶠ k in atTop, xBar + t k • (p k).1 ∈ W :=
    hx_tend.eventually (hW_open.mem_nhds hxW)
  constructor
  · intro hev
    filter_upwards [hev, hxW_ev] with k hk hkx
    change vBar + t k • (p k).2 ∈ innerLimitingSubdiff f₁ (xBar + t k • (p k).1) at hk
    change vBar + t k • (p k).2 ∈ innerLimitingSubdiff f₂ (xBar + t k • (p k).1)
    rwa [← hsub_eq _ hkx]
  · intro hev
    filter_upwards [hev, hxW_ev] with k hk hkx
    change vBar + t k • (p k).2 ∈ innerLimitingSubdiff f₂ (xBar + t k • (p k).1) at hk
    change vBar + t k • (p k).2 ∈ innerLimitingSubdiff f₁ (xBar + t k • (p k).1)
    rwa [hsub_eq _ hkx]

private lemma tendsto_add_smul_nhdsGT_prod
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x w : H) :
    Tendsto (fun p : ℝ × H ↦ x + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 x) := by
  have hcont : Continuous (fun p : ℝ × H ↦ x + p.1 • p.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have htend₀ : Tendsto (fun p : ℝ × H ↦ x + p.1 • p.2) (𝓝 ((0 : ℝ), w)) (𝓝 x) := by
    simpa using hcont.tendsto ((0 : ℝ), w)
  exact htend₀.mono_left (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)

private lemma tendsto_parabolic_arg_nhdsGT_prod
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x w z : H) :
    Tendsto (fun p : ℝ × H ↦ x + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 x) := by
  have hcont : Continuous (fun p : ℝ × H ↦ x + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      ((continuous_const.mul (continuous_fst.pow 2)).smul continuous_snd)
  have htend₀ : Tendsto (fun p : ℝ × H ↦ x + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2)
      (𝓝 ((0 : ℝ), z)) (𝓝 x) := by
    simpa using hcont.tendsto ((0 : ℝ), z)
  exact htend₀.mono_left (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)

end PrivateHelpers

/-! ### Prox-Regular Hypomonotonicity and Extended Twice Differentiability Properties -/

section BasicLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `f : H → EReal` is prox-regular and subdifferentially continuous at `xBar` for `vBar`,
then its limiting subdifferential is locally hypomonotone near `(xBar, vBar)`. -/
theorem lemma_2_1_proxRegular_hypomonotone
    {f : H → EReal} {xBar vBar : H}
    (hprox : VariationalAnalysis.IsProxRegularAtFor f xBar vBar)
    (hcont : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor f xBar vBar) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ x₁ ∈ Metric.closedBall xBar ε, ∀ x₂ ∈ Metric.closedBall xBar ε,
        ∀ v₁ ∈ VariationalAnalysis.innerLimitingSubdiff f x₁ ∩ Metric.closedBall vBar ε,
        ∀ v₂ ∈ VariationalAnalysis.innerLimitingSubdiff f x₂ ∩ Metric.closedBall vBar ε,
          -(r * ‖x₂ - x₁‖ ^ 2) ≤ ⟪v₂ - v₁, x₂ - x₁⟫_ℝ :=
  VariationalAnalysis.hypomonotone_of_isProxRegularAtFor hprox hcont

/-- If `f : H → EReal` is extended twice differentiable at `xBar` with gradient `g` and extended
Hessian `A`, then its limiting subdifferential at `xBar` is `{g}`, its limiting subdifferential
is locally nonempty and admits the first-order expansion `g + A (x - xBar) + o(‖x - xBar‖)`,
its real part is strictly differentiable at `xBar`, and it admits a second-order quadratic
expansion at `xBar`. -/
theorem lemma_3_1_extendedTwiceDiff
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {f : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hf : VariationalAnalysis.IsExtendedTwiceDiffAt f xBar g A) :
    VariationalAnalysis.innerLimitingSubdiff f xBar = {g} ∧
    ((∃ U ∈ 𝓝 xBar, ∀ x ∈ U, (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 xBar,
        ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff f x,
          ‖v - (g + A (x - xBar))‖ ≤ ε * ‖x - xBar‖) ∧
    HasStrictFDerivAt (fun x ↦ (f x).toReal) (innerSL ℝ g) xBar ∧
    (fun x ↦ (f x).toReal - (f xBar).toReal - ⟪g, x - xBar⟫_ℝ -
      (1 / 2) * ⟪x - xBar, A (x - xBar)⟫_ℝ) =o[𝓝 xBar] (fun x ↦ ‖x - xBar‖ ^ 2) :=
  ⟨hf.innerLimitingSubdiff_eq_singleton, hf.innerLimitingSubdiff_expansion,
    hf.hasStrictFDerivAt, hf.isLittleO_quadraticExpansion⟩

end BasicLemmas

/-! ### First-Order Sum Rules under Extended Twice Differentiability -/

section FirstOrderSumRules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adding an extended twice differentiable function preserves local lower semicontinuity at
`xBar`. -/
theorem isLocallyLowerSemicontinuousAt_add_of_isExtendedTwiceDiffAt
    [CompleteSpace H] [MeasureSpace H]
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ xBar) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fun x ↦ φ x + ψ x) xBar := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, K, hU, _, _, hfin, hLip, _, _, _⟩
  rcases isLocallyLowerSemicontinuousAt_iff.mp hψ with ⟨hψ_bot, hψ_top, ε₀, hε₀, hcl_ψ⟩
  have hφ_bot : φ xBar ≠ ⊥ := hφ.ne_bot
  have hφ_top : φ xBar ≠ ⊤ := hφ.ne_top
  have hsum_bot : φ xBar + ψ xBar ≠ ⊥ := by
    rw [← EReal.coe_toReal hφ_top hφ_bot]
    exact ereal_add_coe_ne_bot_iff.mpr hψ_bot
  have hsum_top : φ xBar + ψ xBar ≠ ⊤ := by
    rw [← EReal.coe_toReal hφ_top hφ_bot]
    exact ereal_add_coe_ne_top_iff.mpr hψ_top
  have hφ_cont : ContinuousAt (fun x ↦ (φ x).toReal) xBar :=
    hLip.continuousOn.continuousAt hU
  have hφ_close : ∀ᶠ x in 𝓝 xBar, |(φ x).toReal - (φ xBar).toReal| < ε₀ / 4 := by
    have h1 := (Metric.tendsto_nhds.mp hφ_cont.tendsto) (ε₀ / 4) (by linarith)
    filter_upwards [h1] with x hx
    simpa [Real.dist_eq] using hx
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hφ_close) with ⟨r, hr, hr_sub⟩
  let ε : ℝ := min (r / 2) (ε₀ / 4)
  have hε : 0 < ε := lt_min (half_pos hr) (by linarith)
  have hε_le_r : ε ≤ r / 2 := min_le_left _ _
  have hε_le_ε₀ : ε ≤ ε₀ / 4 := min_le_right _ _
  have hcb_sub : Metric.closedBall xBar ε ⊆ U := fun x hx ↦
    (hr_sub (Metric.closedBall_subset_ball (by linarith) hx)).1
  have hcont_cb : ContinuousOn (fun x ↦ (φ x).toReal) (Metric.closedBall xBar ε) :=
    (hLip.mono hcb_sub).continuousOn
  refine isLocallyLowerSemicontinuousAt_iff.mpr ⟨hsum_bot, hsum_top, ε, hε, fun α hα ↦ ?_⟩
  rw [ereal_toReal_add_of_finite hφ_bot hφ_top hψ_bot hψ_top] at hα
  refine isSeqClosed_iff_isClosed.1 fun vSeq v hv_mem hv_lim ↦ ?_
  have hv_norm : ‖v - xBar‖ ≤ ε :=
    isClosed_Iic.mem_of_tendsto (hv_lim.sub tendsto_const_nhds).norm
      (Eventually.of_forall fun k ↦ (hv_mem k).1)
  have hv_cb : v ∈ Metric.closedBall xBar ε := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hv_norm
  have hv_fin := hfin v (hcb_sub hv_cb)
  have hv_close : |(φ v).toReal - (φ xBar).toReal| < ε₀ / 4 :=
    (hr_sub (Metric.closedBall_subset_ball (by linarith) hv_cb)).2
  have hφ_lim : Tendsto (fun k ↦ (φ (vSeq k)).toReal) atTop (𝓝 (φ v).toReal) := by
    have hwithin : Tendsto vSeq atTop (𝓝[Metric.closedBall xBar ε] v) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun k ↦ by
          simpa [Metric.mem_closedBall, dist_eq_norm] using (hv_mem k).1)
    exact (hcont_cb v hv_cb).tendsto.comp hwithin
  have hψ_le_all : ∀ η > (0 : ℝ), η < ε₀ / 2 →
      ψ v ≤ ((α - (φ v).toReal + η : ℝ) : EReal) := fun η hη hη_lt ↦ by
    let β : ℝ := α - (φ v).toReal + η
    have hβ_le : β ≤ (ψ xBar).toReal + ε₀ := by
      have h1 := (abs_le.mp hv_close.le).1
      dsimp [β]
      linarith
    have hev : ∀ᶠ k in atTop, vSeq k ∈ {u : H | ‖u - xBar‖ ≤ ε₀ ∧ ψ u ≤ (β : EReal)} := by
      filter_upwards [hφ_lim.eventually (Ioi_mem_nhds (show (φ v).toReal - η < (φ v).toReal by
        linarith))] with k hk
      have hk_cb : vSeq k ∈ Metric.closedBall xBar ε := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using (hv_mem k).1
      have hk_fin := hfin (vSeq k) (hcb_sub hk_cb)
      refine ⟨by linarith [(hv_mem k).1], ?_⟩
      have hle_k : ((φ (vSeq k)).toReal : EReal) + ψ (vSeq k) ≤ (α : EReal) := by
        rw [EReal.coe_toReal hk_fin.2 hk_fin.1]
        exact (hv_mem k).2
      have hsub_k := add_le_add_right hle_k ((-(φ (vSeq k)).toReal : ℝ) : EReal)
      have hcancel : ((-(φ (vSeq k)).toReal : ℝ) : EReal) +
          (((φ (vSeq k)).toReal : EReal) + ψ (vSeq k)) = ψ (vSeq k) := by
        simpa [EReal.coe_neg] using
          ereal_neg_add_add_cancel (a := (φ (vSeq k)).toReal) (ψ (vSeq k))
      rw [hcancel, ← EReal.coe_add] at hsub_k
      exact hsub_k.trans (EReal.coe_le_coe_iff.mpr (by dsimp [β]; linarith))
    exact ((hcl_ψ β hβ_le).mem_of_tendsto hv_lim hev).2
  refine ⟨hv_norm, ?_⟩
  rw [← EReal.coe_toReal hv_fin.2 hv_fin.1]
  cases hψv : ψ v with
  | bot => simp
  | top =>
    have h1 := hψ_le_all (ε₀ / 4) (by linarith) (by linarith)
    rw [hψv] at h1
    exact (EReal.coe_ne_top _ (top_le_iff.mp h1)).elim
  | coe b =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hb : b ≤ α - (φ v).toReal := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h1 := hψ_le_all (min δ (ε₀ / 4)) (lt_min hδ (by linarith))
        ((min_le_right _ _).trans_lt (by linarith))
      rw [hψv, EReal.coe_le_coe_iff] at h1
      linarith [min_le_left δ (ε₀ / 4)]
    linarith

/-- Exact subderivative sum rule when one summand is extended twice differentiable at `xBar`. -/
theorem subderiv_add_of_isExtendedTwiceDiffAt
    [CompleteSpace H] [MeasureSpace H]
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_bot : ψ xBar ≠ ⊥) (hψ_top : ψ xBar ≠ ⊤) (w : H) :
    VariationalAnalysis.subderiv (fun x ↦ φ x + ψ x) xBar w =
      (⟪g, w⟫_ℝ : EReal) + VariationalAnalysis.subderiv ψ xBar w := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, _, hgrad, _, _⟩
  have hcongr : (fun x ↦ φ x + ψ x) =ᶠ[𝓝 xBar] (fun x ↦ ψ x + ((φ x).toReal : EReal)) :=
    Filter.eventually_of_mem hU fun x hx ↦ by
      dsimp only
      rw [EReal.coe_toReal (hfin x hx).2 (hfin x hx).1, add_comm]
  rw [subderiv_congr_nhds hcongr w,
    subderiv_add_coe_of_hasFDerivAt hψ_bot hψ_top (hasGradientAt_iff_hasFDerivAt.mp hgrad) w,
    InnerProductSpace.toDual_apply_apply, add_comm]

/-- Forward limiting subdifferential sum inclusion for an extended twice differentiable
perturbation of a locally lower semicontinuous function. -/
private theorem innerLimitingSubdiff_add_subset_of_isExtendedTwiceDiffAt
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ xBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x) xBar ⊆
      (fun v ↦ g + v) '' VariationalAnalysis.innerLimitingSubdiff ψ xBar := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, _, _, _, _⟩
  have hcongr : (fun x ↦ φ x + ψ x) =ᶠ[𝓝 xBar] (fun x ↦ ψ x + ((φ x).toReal : EReal)) :=
    Filter.eventually_of_mem hU fun x hx ↦ by
      dsimp only
      rw [EReal.coe_toReal (hfin x hx).2 (hfin x hx).1, add_comm]
  have hφ_congr : (fun x ↦ ((φ x).toReal : EReal)) =ᶠ[𝓝 xBar] φ :=
    Filter.eventually_of_mem hU fun x hx ↦ EReal.coe_toReal (hfin x hx).2 (hfin x hx).1
  intro v hv
  rw [innerLimitingSubdiff_congr_nhds hcongr] at hv
  have hmem := innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    hψ hφ.isLocallyLipschitzAt hv
  rw [innerLimitingSubdiff_congr_nhds hφ_congr, hφ.innerLimitingSubdiff_eq_singleton] at hmem
  rcases Set.mem_add.mp hmem with ⟨u, hu, d, hd, rfl⟩
  rw [Set.mem_singleton_iff] at hd
  rw [hd]
  exact ⟨u, hu, add_comm g u⟩

/-- Exact limiting subdifferential sum rule when one summand is extended twice differentiable and
the other is locally lower semicontinuous at `xBar`. -/
theorem innerLimitingSubdiff_add_eq_of_isExtendedTwiceDiffAt
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ xBar) :
    VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x) xBar =
      (fun v ↦ g + v) '' VariationalAnalysis.innerLimitingSubdiff ψ xBar := by
  refine Subset.antisymm (innerLimitingSubdiff_add_subset_of_isExtendedTwiceDiffAt hφ hψ) ?_
  rintro _ ⟨u, hu, rfl⟩
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, _, _, _, _⟩
  have hcancel : ψ =ᶠ[𝓝 xBar] (fun x ↦ -φ x + (φ x + ψ x)) :=
    Filter.eventually_of_mem hU fun x hx ↦ by
      dsimp only
      have hcoe := (EReal.coe_toReal (hfin x hx).2 (hfin x hx).1).symm
      rw [hcoe, ereal_neg_add_add_cancel]
  rw [innerLimitingSubdiff_congr_nhds hcancel] at hu
  have hrev := innerLimitingSubdiff_add_subset_of_isExtendedTwiceDiffAt hφ.neg
    (isLocallyLowerSemicontinuousAt_add_of_isExtendedTwiceDiffAt hφ hψ) hu
  rcases hrev with ⟨v, hv, huv⟩
  dsimp only at huv ⊢
  have heq : g + u = v := by rw [← huv]; abel
  rwa [heq]

/-- Membership characterization of the limiting subdifferential of `φ + ψ` when `φ` is extended
twice differentiable and `ψ` is locally lower semicontinuous at `xBar`. -/
theorem mem_innerLimitingSubdiff_add_iff_of_isExtendedTwiceDiffAt
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ xBar) :
    vBar ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x) xBar ↔
      vBar - g ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar := by
  rw [innerLimitingSubdiff_add_eq_of_isExtendedTwiceDiffAt hφ hψ]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [add_sub_cancel_left] using hu
  · intro h
    exact ⟨vBar - g, h, add_sub_cancel g vBar⟩

/-- Adding an extended twice differentiable function preserves subdifferential continuity at
`xBar` when `ψ` is lower semicontinuous around `xBar`. -/
theorem isSubdifferentiallyContinuousAtFor_add_of_isExtendedTwiceDiffAt
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hψ_cont : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (vBar - g)) :
    VariationalAnalysis.IsSubdifferentiallyContinuousAtFor (fun x ↦ φ x + ψ x) xBar vBar := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, K, hU, _, _, hfin, hLip, _, _, _⟩
  rcases isSubdifferentiallyContinuousAtFor_iff.mp hψ_cont with ⟨hψ_bot, hψ_top, hψ_lim⟩
  have hφ_bot : φ xBar ≠ ⊥ := hφ.ne_bot
  have hφ_top : φ xBar ≠ ⊤ := hφ.ne_top
  have hsum_bot : φ xBar + ψ xBar ≠ ⊥ := by
    rw [← EReal.coe_toReal hφ_top hφ_bot]
    exact ereal_add_coe_ne_bot_iff.mpr hψ_bot
  have hsum_top : φ xBar + ψ xBar ≠ ⊤ := by
    rw [← EReal.coe_toReal hφ_top hφ_bot]
    exact ereal_add_coe_ne_top_iff.mpr hψ_top
  have hφ_cont : ContinuousAt (fun x ↦ (φ x).toReal) xBar :=
    hLip.continuousOn.continuousAt hU
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hψ_lsc) with ⟨r, hr, hr_sub⟩
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb_sub : Metric.closedBall xBar r' ⊆ U := fun x hx ↦
    (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr) hx)).1
  have hcb_lsc : ∀ x ∈ Metric.closedBall xBar r', LowerSemicontinuousAt ψ x := fun x hx ↦
    (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr) hx)).2
  refine isSubdifferentiallyContinuousAtFor_iff.mpr
    ⟨hsum_bot, hsum_top, fun xSeq vSeq hmem hx hv ↦ ?_⟩
  have hexp := hφ.innerLimitingSubdiff_expansion.2
  have hx_ball : ∀ᶠ k in atTop, xSeq k ∈ Metric.ball xBar r' :=
    hx.eventually (Metric.ball_mem_nhds xBar hr')
  have hdecomp : ∀ᶠ k in atTop, ∃ u ∈ innerLimitingSubdiff ψ (xSeq k),
      ∃ d ∈ innerLimitingSubdiff φ (xSeq k), vSeq k = u + d := by
    filter_upwards [hx_ball] with k hk
    have hk_fin := hfin (xSeq k) (hcb_sub (Metric.ball_subset_closedBall hk))
    have hsum_fin_bot := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hsum_fin_top := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hψk_bot : ψ (xSeq k) ≠ ⊥ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hsum_fin_bot
      exact ereal_add_coe_ne_bot_iff.mp hsum_fin_bot
    have hψk_top : ψ (xSeq k) ≠ ⊤ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hsum_fin_top
      exact ereal_add_coe_ne_top_iff.mp hsum_fin_top
    have hψk_lsc : IsLocallyLowerSemicontinuousAt ψ (xSeq k) :=
      isLocallyLowerSemicontinuousAt_of_lowerSemicontinuousAt_closedBall hk
        hψk_bot hψk_top hcb_lsc
    have hball_nhds : Metric.ball xBar r' ∈ 𝓝 (xSeq k) := Metric.isOpen_ball.mem_nhds hk
    have hφk_lip : IsLocallyLipschitzAt (fun z ↦ (φ z).toReal) (xSeq k) :=
      (isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
        ⟨Metric.ball xBar r', hball_nhds,
          hLip.mono (Metric.ball_subset_closedBall.trans hcb_sub)⟩).isLocallyLipschitzAt
    have hcongr : (fun z ↦ φ z + ψ z) =ᶠ[𝓝 (xSeq k)] (fun z ↦ ψ z + ((φ z).toReal : EReal)) :=
      Filter.eventually_of_mem hball_nhds fun z hz ↦ by
        dsimp only
        have hzf := hfin z (hcb_sub (Metric.ball_subset_closedBall hz))
        rw [EReal.coe_toReal hzf.2 hzf.1, add_comm]
    have hφ_congr : (fun z ↦ ((φ z).toReal : EReal)) =ᶠ[𝓝 (xSeq k)] φ :=
      Filter.eventually_of_mem hball_nhds fun z hz ↦ by
        have hzf := hfin z (hcb_sub (Metric.ball_subset_closedBall hz))
        exact EReal.coe_toReal hzf.2 hzf.1
    have hvk := hmem k
    rw [innerLimitingSubdiff_congr_nhds hcongr] at hvk
    have hsum_mem := innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
      hψk_lsc hφk_lip hvk
    rw [innerLimitingSubdiff_congr_nhds hφ_congr] at hsum_mem
    rcases Set.mem_add.mp hsum_mem with ⟨u, hu, d, hd, hEq⟩
    exact ⟨u, hu, d, hd, hEq.symm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdecomp
  choose uSeq huSeq dSeq hdSeq hvEq using fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hx_shift : Tendsto (fun n ↦ xSeq (n + N)) atTop (𝓝 xBar) :=
    hx.comp (tendsto_add_atTop_nat N)
  have hv_shift : Tendsto (fun n ↦ vSeq (n + N)) atTop (𝓝 vBar) :=
    hv.comp (tendsto_add_atTop_nat N)
  have hd_tend : Tendsto dSeq atTop (𝓝 g) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := hx_shift.eventually (hexp 1 zero_lt_one)
    have hnorm0 : Tendsto (fun n ↦ ‖xSeq (n + N) - xBar‖) atTop (𝓝 0) := by
      simpa using (hx_shift.sub (tendsto_const_nhds (x := xBar))).norm
    have h2 := hnorm0.eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / (‖A‖ + 2) by positivity))
    filter_upwards [h1, h2] with n hn1 hn2
    have hbound := hn1 (dSeq n) (hdSeq n)
    rw [dist_eq_norm]
    have htri : ‖dSeq n - g‖ ≤ ‖dSeq n - (g + A (xSeq (n + N) - xBar))‖ +
        ‖A (xSeq (n + N) - xBar)‖ := by
      rw [show dSeq n - g = (dSeq n - (g + A (xSeq (n + N) - xBar))) +
        A (xSeq (n + N) - xBar) by abel]
      exact norm_add_le _ _
    have hA : ‖A (xSeq (n + N) - xBar)‖ ≤ ‖A‖ * ‖xSeq (n + N) - xBar‖ := A.le_opNorm _
    have hnorm_lt : (‖A‖ + 2) * ‖xSeq (n + N) - xBar‖ < ε :=
      (lt_div_iff₀' (by positivity : 0 < ‖A‖ + 2)).mp (by simpa using hn2)
    have hnn : 0 ≤ ‖xSeq (n + N) - xBar‖ := norm_nonneg _
    nlinarith
  have hu_tend : Tendsto uSeq atTop (𝓝 (vBar - g)) := by
    have hsub : Tendsto (fun n ↦ vSeq (n + N) - dSeq n) atTop (𝓝 (vBar - g)) :=
      hv_shift.sub hd_tend
    exact hsub.congr fun n ↦ by rw [hvEq n, add_sub_cancel_right]
  have hψ_tend : Tendsto (fun n ↦ ψ (xSeq (n + N))) atTop (𝓝 (ψ xBar)) :=
    hψ_lim (fun n ↦ xSeq (n + N)) uSeq huSeq hx_shift hu_tend
  have hφ_tend_real : Tendsto (fun n ↦ (φ (xSeq (n + N))).toReal) atTop (𝓝 (φ xBar).toReal) :=
    hφ_cont.tendsto.comp hx_shift
  have hφ_tend : Tendsto (fun n ↦ φ (xSeq (n + N))) atTop (𝓝 (φ xBar)) := by
    have hcoe := (continuous_coe_real_ereal.tendsto _).comp hφ_tend_real
    rw [EReal.coe_toReal hφ_top hφ_bot] at hcoe
    refine hcoe.congr' ?_
    filter_upwards [hx_shift.eventually hU] with n hn
    exact EReal.coe_toReal (hfin _ hn).2 (hfin _ hn).1
  have hsum_shift : Tendsto (fun n ↦ φ (xSeq (n + N)) + ψ (xSeq (n + N))) atTop
      (𝓝 (φ xBar + ψ xBar)) := by
    have hcont_add : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (φ xBar, ψ xBar) :=
      EReal.continuousAt_add (Or.inl hφ_top) (Or.inl hφ_bot)
    exact hcont_add.tendsto.comp (hφ_tend.prodMk_nhds hψ_tend)
  exact (tendsto_add_atTop_iff_nat N).mp hsum_shift

end FirstOrderSumRules

/-! ### Second-Order Sum Rules (Graphical Derivative, Second Subderivative, Parabolic) -/

section SecondOrderSumRules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward inclusion for the graphical derivative sum rule whenever `ψ` is locally lower
semicontinuous along the approaching sequence. -/
private theorem graphicalDeriv_add_subset_of_eventually_lsc
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar w z : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    {t : ℕ → ℝ} {wSeq zSeq : ℕ → H}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hw : Tendsto wSeq atTop (𝓝 w)) (hz : Tendsto zSeq atTop (𝓝 z))
    (hmem : ∀ k, vBar + t k • zSeq k ∈
      VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x) (xBar + t k • wSeq k))
    (hlsc_ev : ∀ᶠ k in atTop,
      VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ (xBar + t k • wSeq k)) :
    z - A w ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (vBar - g) w := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, K, hU, _, _, hfin, hLip, _, _, _⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hrU⟩
  let xSeq : ℕ → H := fun k ↦ xBar + t k • wSeq k
  have hx_tend : Tendsto xSeq atTop (𝓝 xBar) := by
    simpa [xSeq] using (tendsto_const_nhds (x := xBar)).add (ht0.smul hw)
  have hdecomp : ∀ᶠ k in atTop, ∃ u ∈ innerLimitingSubdiff ψ (xSeq k),
      ∃ d ∈ innerLimitingSubdiff φ (xSeq k), vBar + t k • zSeq k = u + d := by
    filter_upwards [hx_tend.eventually (Metric.ball_mem_nhds xBar hr), hlsc_ev] with k hk hlsc_k
    have hball_nhds : Metric.ball xBar r ∈ 𝓝 (xSeq k) := Metric.isOpen_ball.mem_nhds hk
    have hφk_lip : IsLocallyLipschitzAt (fun y ↦ (φ y).toReal) (xSeq k) :=
      (isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
        ⟨Metric.ball xBar r, hball_nhds, hLip.mono hrU⟩).isLocallyLipschitzAt
    have hcongr : (fun y ↦ φ y + ψ y) =ᶠ[𝓝 (xSeq k)] (fun y ↦ ψ y + ((φ y).toReal : EReal)) :=
      Filter.eventually_of_mem hball_nhds fun y hy ↦ by
        dsimp only
        rw [EReal.coe_toReal (hfin y (hrU hy)).2 (hfin y (hrU hy)).1, add_comm]
    have hφ_congr : (fun y ↦ ((φ y).toReal : EReal)) =ᶠ[𝓝 (xSeq k)] φ :=
      Filter.eventually_of_mem hball_nhds fun y hy ↦
        EReal.coe_toReal (hfin y (hrU hy)).2 (hfin y (hrU hy)).1
    have hvk : vBar + t k • zSeq k ∈ innerLimitingSubdiff (fun y ↦ φ y + ψ y) (xSeq k) := hmem k
    rw [innerLimitingSubdiff_congr_nhds hcongr] at hvk
    have hsum_mem := innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
      hlsc_k hφk_lip hvk
    rw [innerLimitingSubdiff_congr_nhds hφ_congr] at hsum_mem
    rcases Set.mem_add.mp hsum_mem with ⟨u, hu, d, hd, hEq⟩
    exact ⟨u, hu, d, hd, hEq.symm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdecomp
  choose uSeq huSeq dSeq hdSeq hvEq using fun n ↦ hN (n + N) (Nat.le_add_left N n)
  let t' : ℕ → ℝ := fun n ↦ t (n + N)
  let w' : ℕ → H := fun n ↦ wSeq (n + N)
  let z' : ℕ → H := fun n ↦ zSeq (n + N)
  let eSeq : ℕ → H := fun n ↦ (t' n)⁻¹ • (dSeq n - (g + A (t' n • w' n)))
  let ySeq : ℕ → H := fun n ↦ z' n - A (w' n) - eSeq n
  have ht'_pos : ∀ n, 0 < t' n := fun n ↦ ht_pos (n + N)
  have ht'_tend : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
  have hw'_tend : Tendsto w' atTop (𝓝 w) := hw.comp (tendsto_add_atTop_nat N)
  have hz'_tend : Tendsto z' atTop (𝓝 z) := hz.comp (tendsto_add_atTop_nat N)
  have hx'_tend : Tendsto (fun n ↦ xSeq (n + N)) atTop (𝓝 xBar) :=
    hx_tend.comp (tendsto_add_atTop_nat N)
  have he_tend : Tendsto eSeq atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := ε / (‖w‖ + 2)
    have hη : 0 < η := div_pos hε (by positivity)
    have h1 := hx'_tend.eventually (hφ.innerLimitingSubdiff_expansion.2 η hη)
    have h2 := hw'_tend.norm.eventually (Iio_mem_nhds (show ‖w‖ < ‖w‖ + 1 by linarith))
    filter_upwards [h1, h2] with n hn1 hn2
    have hbound := hn1 (dSeq n) (hdSeq n)
    have hdiff : xSeq (n + N) - xBar = t' n • w' n := by
      simp [xSeq, t', w']
    rw [hdiff] at hbound
    have hinv_nn : 0 ≤ (t' n)⁻¹ := inv_nonneg.mpr (ht'_pos n).le
    rw [dist_zero_right, show ‖eSeq n‖ = (t' n)⁻¹ * ‖dSeq n - (g + A (t' n • w' n))‖ by
      dsimp [eSeq]
      rw [norm_smul, Real.norm_of_nonneg hinv_nn]]
    have hstep : (t' n)⁻¹ * ‖dSeq n - (g + A (t' n • w' n))‖ ≤ η * ‖w' n‖ := by
      calc (t' n)⁻¹ * ‖dSeq n - (g + A (t' n • w' n))‖
          ≤ (t' n)⁻¹ * (η * ‖t' n • w' n‖) := mul_le_mul_of_nonneg_left hbound hinv_nn
        _ = (t' n)⁻¹ * (η * (t' n * ‖w' n‖)) := by
            rw [norm_smul, Real.norm_of_nonneg (ht'_pos n).le]
        _ = η * ‖w' n‖ := by field_simp [(ht'_pos n).ne']
    have hlt : η * ‖w' n‖ < ε := by
      have hle : η * ‖w' n‖ ≤ η * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hn2.le hη.le
      have hmul : η * (‖w‖ + 2) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith
    exact hstep.trans_lt hlt
  have hy_tend : Tendsto ySeq atTop (𝓝 (z - A w)) := by
    have hAw : Tendsto (fun n ↦ A (w' n)) atTop (𝓝 (A w)) :=
      (A.continuous.tendsto w).comp hw'_tend
    simpa [ySeq] using (hz'_tend.sub hAw).sub he_tend
  rw [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos_eventually]
  refine ⟨t', fun n ↦ (w' n, ySeq n), ht'_pos, ht'_tend, hw'_tend.prodMk_nhds hy_tend,
    Eventually.of_forall fun n ↦ ?_⟩
  rw [Prod.smul_mk, Prod.mk_add_mk, SetValuedMap.mem_graph_iff]
  have hte : t' n • eSeq n = dSeq n - (g + A (t' n • w' n)) := by
    dsimp [eSeq]
    rw [smul_smul, mul_inv_cancel₀ (ht'_pos n).ne', one_smul]
  have hu_eq : vBar - g + t' n • ySeq n = uSeq n := by
    have hv_n : uSeq n = vBar + t' n • z' n - dSeq n := eq_sub_of_add_eq (hvEq n).symm
    rw [hv_n]
    dsimp [ySeq]
    rw [smul_sub, smul_sub, hte, ← map_smul]
    abel
  rw [hu_eq]
  exact huSeq n

/-- Forward inclusion for the graphical derivative sum rule under local lower semicontinuity
around `xBar`. -/
private theorem graphicalDeriv_add_subset
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar w : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x) :
    VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar vBar w ⊆
      (fun u ↦ A w + u) ''
        VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (vBar - g) w := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, _, _, _, _⟩
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hψ_lsc) with ⟨r, hr, hr_sub⟩
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb_sub : Metric.closedBall xBar r' ⊆ U := fun x hx ↦
    (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr) hx)).1
  have hcb_lsc : ∀ x ∈ Metric.closedBall xBar r', LowerSemicontinuousAt ψ x := fun x hx ↦
    (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr) hx)).2
  intro z hz
  rw [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos] at hz
  rcases hz with ⟨t, p, ht_pos, ht0, hp, hgraph⟩
  let wSeq : ℕ → H := fun k ↦ (p k).1
  let zSeq : ℕ → H := fun k ↦ (p k).2
  have hw : Tendsto wSeq atTop (𝓝 w) := (continuous_fst.tendsto (w, z)).comp hp
  have hz' : Tendsto zSeq atTop (𝓝 z) := (continuous_snd.tendsto (w, z)).comp hp
  have hmem : ∀ k, vBar + t k • zSeq k ∈
      innerLimitingSubdiff (fun x ↦ φ x + ψ x) (xBar + t k • wSeq k) := fun k ↦ by
    simpa [wSeq, zSeq, SetValuedMap.mem_graph_iff] using hgraph k
  have hx_tend : Tendsto (fun k ↦ xBar + t k • wSeq k) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht0.smul hw)
  have hlsc_ev : ∀ᶠ k in atTop, IsLocallyLowerSemicontinuousAt ψ (xBar + t k • wSeq k) := by
    filter_upwards [hx_tend.eventually (Metric.ball_mem_nhds xBar hr')] with k hk
    have hk_fin := hfin _ (hcb_sub (Metric.ball_subset_closedBall hk))
    have hsum_bot := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hsum_top := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hψk_bot : ψ (xBar + t k • wSeq k) ≠ ⊥ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hsum_bot
      exact ereal_add_coe_ne_bot_iff.mp hsum_bot
    have hψk_top : ψ (xBar + t k • wSeq k) ≠ ⊤ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hsum_top
      exact ereal_add_coe_ne_top_iff.mp hsum_top
    exact isLocallyLowerSemicontinuousAt_of_lowerSemicontinuousAt_closedBall hk
      hψk_bot hψk_top hcb_lsc
  have hres := graphicalDeriv_add_subset_of_eventually_lsc hφ ht_pos ht0 hw hz' hmem hlsc_ev
  exact ⟨z - A w, hres, add_sub_cancel (A w) z⟩

/-- Exact sum rule for the graphical derivative of the limiting subdifferential when `φ` is
extended twice differentiable at `xBar` and `ψ` is lower semicontinuous around `xBar`. -/
theorem theorem_3_1_graphicalDeriv
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x) (w : H) :
    VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar vBar w =
      (fun u ↦ A w + u) ''
        VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (vBar - g) w := by
  refine Subset.antisymm (graphicalDeriv_add_subset hφ hψ_lsc) ?_
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, K, hU, _, _, hfin, hLip, _, _, _⟩
  rcases mem_nhds_iff.mp (Filter.inter_mem hU hψ_lsc) with ⟨V, hV_sub, hV_open, hxV⟩
  have hsum_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt (fun y ↦ φ y + ψ y) x := by
    refine Filter.mem_of_superset (hV_open.mem_nhds hxV) fun x hx ↦ ?_
    have hV_nhds : V ∈ 𝓝 x := hV_open.mem_nhds hx
    exact lowerSemicontinuousAt_add_of_continuousAt_coe
      (Filter.mem_of_superset hV_nhds fun y hy ↦ hfin y (hV_sub hy).1)
      (hLip.continuousOn.continuousAt (Filter.mem_of_superset hV_nhds fun y hy ↦ (hV_sub hy).1))
      (hV_sub hx).2
  have hcancel : ψ =ᶠ[𝓝 xBar] (fun x ↦ -φ x + (φ x + ψ x)) :=
    Filter.eventually_of_mem hU fun x hx ↦ by
      dsimp only
      have hcoe := (EReal.coe_toReal (hfin x hx).2 (hfin x hx).1).symm
      rw [hcoe, ereal_neg_add_add_cancel]
  rintro _ ⟨u, hu, rfl⟩
  rw [graphicalDeriv_innerLimitingSubdiff_congr_nhds hcancel] at hu
  have hrev := graphicalDeriv_add_subset hφ.neg hsum_lsc hu
  rcases hrev with ⟨z, hz, huz⟩
  have hv_eq : vBar - g - -g = vBar := by abel
  rw [hv_eq] at hz
  dsimp only at huz ⊢
  rw [neg_apply] at huz
  have hz_eq : A w + u = z := by rw [← huz]; abel
  rwa [hz_eq]

/-- Exact graphical derivative sum rule when `ψ` is globally lower semicontinuous. -/
theorem theorem_3_1_graphicalDeriv_of_lowerSemicontinuous
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : LowerSemicontinuous ψ) (w : H) :
    VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar vBar w =
      (fun u ↦ A w + u) ''
        VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (vBar - g) w :=
  theorem_3_1_graphicalDeriv hφ (Eventually.of_forall fun x ↦ hψ_lsc x) w

/-- Forward inclusion for the graphical derivative sum rule under local lower semicontinuity at
`xBar` and subdifferential continuity of the sum at `(xBar, vBar)`. -/
private theorem graphicalDeriv_add_subset_of_subdiffCont
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar w : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ xBar)
    (hsum_cont : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor
      (fun x ↦ φ x + ψ x) xBar vBar) :
    VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar vBar w ⊆
      (fun u ↦ A w + u) ''
        VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (vBar - g) w := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, hLip, _, _, _⟩
  rcases isLocallyLowerSemicontinuousAt_iff.mp hψ_lsc with ⟨hψ_bot, hψ_top, ε, hε, hcl_ψ⟩
  rcases isSubdifferentiallyContinuousAtFor_iff.mp hsum_cont with ⟨_, _, hsum_lim⟩
  have hφ_cont : ContinuousAt (fun x ↦ (φ x).toReal) xBar := hLip.continuousOn.continuousAt hU
  intro z hz
  rw [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos] at hz
  rcases hz with ⟨t, p, ht_pos, ht0, hp, hgraph⟩
  let wSeq : ℕ → H := fun k ↦ (p k).1
  let zSeq : ℕ → H := fun k ↦ (p k).2
  have hw : Tendsto wSeq atTop (𝓝 w) := (continuous_fst.tendsto (w, z)).comp hp
  have hz' : Tendsto zSeq atTop (𝓝 z) := (continuous_snd.tendsto (w, z)).comp hp
  have hmem : ∀ k, vBar + t k • zSeq k ∈
      innerLimitingSubdiff (fun x ↦ φ x + ψ x) (xBar + t k • wSeq k) := fun k ↦ by
    simpa [wSeq, zSeq, SetValuedMap.mem_graph_iff] using hgraph k
  have hx_tend : Tendsto (fun k ↦ xBar + t k • wSeq k) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht0.smul hw)
  have hv_tend : Tendsto (fun k ↦ vBar + t k • zSeq k) atTop (𝓝 vBar) := by
    simpa using (tendsto_const_nhds (x := vBar)).add (ht0.smul hz')
  have hsum_tend := hsum_lim (fun k ↦ xBar + t k • wSeq k) (fun k ↦ vBar + t k • zSeq k)
    hmem hx_tend hv_tend
  have hsum_real : Tendsto (fun k ↦ (φ (xBar + t k • wSeq k) + ψ (xBar + t k • wSeq k)).toReal)
      atTop (𝓝 ((φ xBar).toReal + (ψ xBar).toReal)) := by
    let c : ℝ := (φ xBar).toReal + (ψ xBar).toReal
    have hsum_eq : φ xBar + ψ xBar = (c : EReal) := by
      dsimp [c]
      rw [EReal.coe_toReal hφ.ne_top hφ.ne_bot, EReal.coe_toReal hψ_top hψ_bot]
    rw [Metric.tendsto_nhds]
    intro η hη
    have hmem_nhds : Ioo ((c - η : ℝ) : EReal) ((c + η : ℝ) : EReal) ∈ 𝓝 (φ xBar + ψ xBar) := by
      rw [hsum_eq]
      exact Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
        (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [hsum_tend.eventually hmem_nhds] with k ⟨hlo, hhi⟩
    have hsb := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hst := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    rw [← EReal.coe_toReal hst hsb, EReal.coe_lt_coe_iff] at hlo hhi
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hφ_real : Tendsto (fun k ↦ (φ (xBar + t k • wSeq k)).toReal) atTop (𝓝 (φ xBar).toReal) :=
    hφ_cont.tendsto.comp hx_tend
  have hψ_real : Tendsto (fun k ↦ (ψ (xBar + t k • wSeq k)).toReal)
      atTop (𝓝 (ψ xBar).toReal) := by
    have hsub := hsum_real.sub hφ_real
    rw [add_sub_cancel_left] at hsub
    refine hsub.congr' ?_
    filter_upwards [hx_tend.eventually hU] with k hk
    have hk_fin := hfin _ hk
    have hsb := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hst := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hψb : ψ (xBar + t k • wSeq k) ≠ ⊥ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hsb
      exact ereal_add_coe_ne_bot_iff.mp hsb
    have hψt : ψ (xBar + t k • wSeq k) ≠ ⊤ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hst
      exact ereal_add_coe_ne_top_iff.mp hst
    rw [ereal_toReal_add_of_finite hk_fin.1 hk_fin.2 hψb hψt, add_sub_cancel_left]
  have hlsc_ev : ∀ᶠ k in atTop, IsLocallyLowerSemicontinuousAt ψ (xBar + t k • wSeq k) := by
    filter_upwards [hx_tend.eventually hU,
      hx_tend.eventually (Metric.closedBall_mem_nhds xBar (half_pos hε)),
      hψ_real.eventually (Iic_mem_nhds (show (ψ xBar).toReal < (ψ xBar).toReal + ε / 2 by
        linarith))] with k hkU hkB hkV
    have hk_fin := hfin _ hkU
    have hsb := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hst := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp (hmem k))
    have hψb : ψ (xBar + t k • wSeq k) ≠ ⊥ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hsb
      exact ereal_add_coe_ne_bot_iff.mp hsb
    have hψt : ψ (xBar + t k • wSeq k) ≠ ⊤ := by
      rw [← EReal.coe_toReal hk_fin.2 hk_fin.1] at hst
      exact ereal_add_coe_ne_top_iff.mp hst
    exact isLocallyLowerSemicontinuousAt_of_closed_sublevels hε hψb hψt hcl_ψ
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hkB) hkV
  have hres := graphicalDeriv_add_subset_of_eventually_lsc hφ ht_pos ht0 hw hz' hmem hlsc_ev
  exact ⟨z - A w, hres, add_sub_cancel (A w) z⟩

/-- Exact graphical derivative sum rule under local lower semicontinuity of `ψ` at `xBar` and
subdifferential continuity of `ψ` at `(xBar, vBar - g)` and of `φ + ψ` at `(xBar, vBar)`. -/
theorem theorem_3_1_graphicalDeriv_of_subdiffCont
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ xBar)
    (hψ_cont : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor ψ xBar (vBar - g))
    (hsum_cont : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor
      (fun x ↦ φ x + ψ x) xBar vBar) (w : H) :
    VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar vBar w =
      (fun u ↦ A w + u) ''
        VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (vBar - g) w := by
  refine Subset.antisymm
    (graphicalDeriv_add_subset_of_subdiffCont hφ hψ_lsc hsum_cont) ?_
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, _, _, _, _⟩
  have hcancel : ψ =ᶠ[𝓝 xBar] (fun x ↦ -φ x + (φ x + ψ x)) :=
    Filter.eventually_of_mem hU fun x hx ↦ by
      dsimp only
      have hcoe := (EReal.coe_toReal (hfin x hx).2 (hfin x hx).1).symm
      rw [hcoe, ereal_neg_add_add_cancel]
  have hcancel_cont : IsSubdifferentiallyContinuousAtFor
      (fun x ↦ -φ x + (φ x + ψ x)) xBar (vBar - g) := by
    rcases isSubdifferentiallyContinuousAtFor_iff.mp hψ_cont with ⟨hb, ht, hlim⟩
    rcases mem_nhds_iff.mp hcancel with ⟨W, hW_sub, hW_open, hxW⟩
    have hW_eq : ∀ x ∈ W, ψ x = -φ x + (φ x + ψ x) := fun x hx ↦ hW_sub hx
    refine isSubdifferentiallyContinuousAtFor_iff.mpr
      ⟨by rw [← hW_eq xBar hxW]; exact hb, by rw [← hW_eq xBar hxW]; exact ht,
        fun xSeq uSeq hmem hx hu ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (hW_open.mem_nhds hxW))
    have hmem' : ∀ n, uSeq (n + N) ∈ innerLimitingSubdiff ψ (xSeq (n + N)) := fun n ↦ by
      have hW_n : W ∈ 𝓝 (xSeq (n + N)) := hW_open.mem_nhds (hN (n + N) (Nat.le_add_left N n))
      rw [innerLimitingSubdiff_congr_nhds (Filter.eventually_of_mem hW_n hW_eq)]
      exact hmem (n + N)
    have hlim' := hlim (fun n ↦ xSeq (n + N)) (fun n ↦ uSeq (n + N)) hmem'
      (hx.comp (tendsto_add_atTop_nat N)) (hu.comp (tendsto_add_atTop_nat N))
    rw [hW_eq xBar hxW] at hlim'
    have hshift : Tendsto (fun n ↦ -φ (xSeq (n + N)) + (φ (xSeq (n + N)) + ψ (xSeq (n + N))))
        atTop (𝓝 (-φ xBar + (φ xBar + ψ xBar))) :=
      hlim'.congr fun n ↦ hW_eq _ (hN (n + N) (Nat.le_add_left N n))
    exact (tendsto_add_atTop_iff_nat N).mp hshift
  rintro _ ⟨u, hu, rfl⟩
  rw [graphicalDeriv_innerLimitingSubdiff_congr_nhds hcancel] at hu
  have hrev := graphicalDeriv_add_subset_of_subdiffCont hφ.neg
    (isLocallyLowerSemicontinuousAt_add_of_isExtendedTwiceDiffAt hφ hψ_lsc) hcancel_cont hu
  rcases hrev with ⟨z, hz, huz⟩
  have hv_eq : vBar - g - -g = vBar := by abel
  rw [hv_eq] at hz
  dsimp only at huz ⊢
  rw [neg_apply] at huz
  have hz_eq : A w + u = z := by rw [← huz]; abel
  rwa [hz_eq]

/-- Exact sum rule for the second subderivative when `φ` is extended twice differentiable at
`xBar` and `ψ` is finite at `xBar`. -/
theorem theorem_3_1_secondSubderiv
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_bot : ψ xBar ≠ ⊥) (hψ_top : ψ xBar ≠ ⊤) (w : H) :
    VariationalAnalysis.secondSubderiv (fun x ↦ φ x + ψ x) xBar vBar w =
      (⟪w, A w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (vBar - g) w := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, _, _, _, _⟩
  let F : Filter (ℝ × H) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w
  let q : ℝ × H → ℝ := fun p ↦
    (2 / p.1 ^ 2) * ((φ (xBar + p.1 • p.2)).toReal - (φ xBar).toReal - p.1 * ⟪g, p.2⟫_ℝ)
  have harg : Tendsto (fun p : ℝ × H ↦ xBar + p.1 • p.2) F (𝓝 xBar) :=
    tendsto_add_smul_nhdsGT_prod xBar w
  have hq_tend : Tendsto q F (𝓝 ⟪w, A w⟫_ℝ) := by
    have hquad_tend : Tendsto (fun p : ℝ × H ↦ ⟪p.2, A p.2⟫_ℝ) F (𝓝 ⟪w, A w⟫_ℝ) :=
      ((continuous_id.inner A.continuous).tendsto w).comp tendsto_snd
    have hrem_tend : Tendsto (fun p : ℝ × H ↦ q p - ⟪p.2, A p.2⟫_ℝ) F (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let η : ℝ := ε / (2 * (‖w‖ + 1) ^ 2 + 1)
      have hη : 0 < η := div_pos hε (by positivity)
      have hlo := (Asymptotics.isLittleO_iff.mp hφ.isLittleO_quadraticExpansion) hη
      have h1 := harg.eventually hlo
      have h2 : ∀ᶠ p : ℝ × H in F, 0 < p.1 :=
        Filter.eventually_of_mem
          (prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem)
          fun _ hp ↦ hp.1
      have h3 : ∀ᶠ p : ℝ × H in F, ‖p.2‖ < ‖w‖ + 1 :=
        tendsto_snd.norm.eventually (Iio_mem_nhds (show ‖w‖ < ‖w‖ + 1 by linarith))
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      simp only [add_sub_cancel_left, Real.norm_eq_abs, norm_pow, norm_smul,
        Real.norm_of_nonneg hp2.le, inner_smul_right, inner_smul_left, map_smul, conj_trivial,
        abs_of_nonneg (mul_nonneg hp2.le (norm_nonneg p.2))] at hp1
      have hdiff : q p - ⟪p.2, A p.2⟫_ℝ = (2 / p.1 ^ 2) *
          ((φ (xBar + p.1 • p.2)).toReal - (φ xBar).toReal - p.1 * ⟪g, p.2⟫_ℝ -
            (1 / 2) * (p.1 * (p.1 * ⟪p.2, A p.2⟫_ℝ))) := by
        dsimp [q]
        field_simp [hp2.ne']
      rw [dist_zero_right, Real.norm_eq_abs, hdiff, abs_mul,
        abs_of_pos (div_pos (by norm_num) (sq_pos_of_pos hp2))]
      have hstep : (2 / p.1 ^ 2) *
          |(φ (xBar + p.1 • p.2)).toReal - (φ xBar).toReal - p.1 * ⟪g, p.2⟫_ℝ -
            (1 / 2) * (p.1 * (p.1 * ⟪p.2, A p.2⟫_ℝ))| ≤ 2 * η * ‖p.2‖ ^ 2 := by
        calc _ ≤ (2 / p.1 ^ 2) * (η * (p.1 * ‖p.2‖) ^ 2) := by gcongr
          _ = 2 * η * ‖p.2‖ ^ 2 := by field_simp [hp2.ne']
      have hlt : 2 * η * ‖p.2‖ ^ 2 < ε := by
        have hsq : ‖p.2‖ ^ 2 ≤ (‖w‖ + 1) ^ 2 := by nlinarith [norm_nonneg p.2, hp3]
        have hmul : η * (2 * (‖w‖ + 1) ^ 2 + 1) = ε := div_mul_cancel₀ ε (by positivity)
        nlinarith
      exact hstep.trans_lt hlt
    simpa [sub_add_cancel] using hrem_tend.add hquad_tend
  have hfin_0 := hfin xBar (mem_of_mem_nhds hU)
  have hsum_bot : (fun x ↦ φ x + ψ x) xBar ≠ ⊥ := by
    dsimp only; rw [← EReal.coe_toReal hfin_0.2 hfin_0.1, ← EReal.coe_toReal hψ_top hψ_bot,
      ← EReal.coe_add]; exact EReal.coe_ne_bot _
  have hsum_top : (fun x ↦ φ x + ψ x) xBar ≠ ⊤ := by
    dsimp only; rw [← EReal.coe_toReal hfin_0.2 hfin_0.1, ← EReal.coe_toReal hψ_top hψ_bot,
      ← EReal.coe_add]; exact EReal.coe_ne_top _
  rw [secondSubderiv_eq_liminf_secondDiffQuotient (H := H) hsum_bot hsum_top,
    secondSubderiv_eq_liminf_secondDiffQuotient (H := H) hψ_bot hψ_top, add_comm]
  rw [← ereal_liminf_add_tendsto_coe hq_tend]
  refine Filter.liminf_congr ?_
  have h1 := harg.eventually hU
  have h2 : ∀ᶠ p : ℝ × H in F, 0 < p.1 :=
    Filter.eventually_of_mem
      (prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem)
      fun _ hp ↦ hp.1
  filter_upwards [h1, h2] with p hpU hp_pos
  have hfin_p := hfin _ hpU
  simp only [secondDiffQuotient_apply]
  rw [ereal_toReal_add_of_finite hφ.ne_bot hφ.ne_top hψ_bot hψ_top,
    ← EReal.coe_toReal hfin_p.2 hfin_p.1]
  have hinner : ⟪vBar, p.2⟫_ℝ = ⟪g, p.2⟫_ℝ + ⟪vBar - g, p.2⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hsplit := ereal_coe_add_add_coe (φ (xBar + p.1 • p.2)).toReal
    (-(ψ xBar).toReal - p.1 * ⟪vBar - g, p.2⟫_ℝ)
    ((φ (xBar + p.1 • p.2)).toReal - (φ xBar).toReal - p.1 * ⟪g, p.2⟫_ℝ)
    (-((φ xBar).toReal + (ψ xBar).toReal) - p.1 * ⟪vBar, p.2⟫_ℝ)
    (ψ (xBar + p.1 • p.2)) (by rw [hinner]; ring)
  rw [hsplit, ereal_pos_mul_add_coe (div_pos (by norm_num) (sq_pos_of_pos hp_pos))]

/-- Exact sum rule for the parabolic subderivative when `φ` is extended twice differentiable at
`xBar`, `ψ` is finite at `xBar`, and `subderiv ψ xBar w` is finite. -/
theorem theorem_3_1_parabolicSubderiv
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_bot : ψ xBar ≠ ⊥) (hψ_top : ψ xBar ≠ ⊤) {w : H}
    (hd_bot : VariationalAnalysis.subderiv ψ xBar w ≠ ⊥)
    (hd_top : VariationalAnalysis.subderiv ψ xBar w ≠ ⊤) (z : H) :
    VariationalAnalysis.parabolicSubderiv (fun x ↦ φ x + ψ x) xBar w z =
      ((⟪w, A w⟫_ℝ + ⟪g, z⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.parabolicSubderiv ψ xBar w z := by
  rcases isExtendedTwiceDiffAt_iff.mp hφ with ⟨U, _, _, hU, _, _, hfin, _, _, _, _⟩
  have hsub_toReal : (subderiv (fun x ↦ φ x + ψ x) xBar w).toReal =
      ⟪g, w⟫_ℝ + (subderiv ψ xBar w).toReal := by
    rw [subderiv_add_of_isExtendedTwiceDiffAt hφ hψ_bot hψ_top w,
      ereal_toReal_add_of_finite (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hd_bot hd_top,
      EReal.toReal_coe]
  let F : Filter (ℝ × H) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z
  let arg : ℝ × H → H := fun p ↦ xBar + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2
  let u : ℝ × H → H := fun p ↦ w + ((1 / 2) * p.1) • p.2
  let q : ℝ × H → ℝ := fun p ↦
    (2 / p.1 ^ 2) * ((φ (arg p)).toReal - (φ xBar).toReal - p.1 * ⟪g, w⟫_ℝ)
  have harg_tend : Tendsto arg F (𝓝 xBar) := tendsto_parabolic_arg_nhdsGT_prod xBar w z
  have hu_tend : Tendsto u F (𝓝 w) := by
    have hcont : Continuous u :=
      continuous_const.add ((continuous_const.mul continuous_fst).smul continuous_snd)
    have h0 : Tendsto u (𝓝 ((0 : ℝ), z)) (𝓝 w) := by simpa [u] using hcont.tendsto ((0 : ℝ), z)
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)
  have hq_tend : Tendsto q F (𝓝 (⟪w, A w⟫_ℝ + ⟪g, z⟫_ℝ)) := by
    have hmain_tend : Tendsto (fun p : ℝ × H ↦ ⟪u p, A (u p)⟫_ℝ + ⟪g, p.2⟫_ℝ) F
        (𝓝 (⟪w, A w⟫_ℝ + ⟪g, z⟫_ℝ)) :=
      (((continuous_id.inner A.continuous).tendsto w).comp hu_tend).add
        (((continuous_const.inner continuous_id).tendsto z).comp tendsto_snd)
    have hrem_tend : Tendsto (fun p : ℝ × H ↦ q p - (⟪u p, A (u p)⟫_ℝ + ⟪g, p.2⟫_ℝ)) F (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let η : ℝ := ε / (2 * (‖w‖ + 1) ^ 2 + 1)
      have hη : 0 < η := div_pos hε (by positivity)
      have hlo := (Asymptotics.isLittleO_iff.mp hφ.isLittleO_quadraticExpansion) hη
      have h1 := harg_tend.eventually hlo
      have h2 : ∀ᶠ p : ℝ × H in F, 0 < p.1 :=
        Filter.eventually_of_mem
          (prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem)
          fun _ hp ↦ hp.1
      have h3 : ∀ᶠ p : ℝ × H in F, ‖u p‖ < ‖w‖ + 1 :=
        hu_tend.norm.eventually (Iio_mem_nhds (show ‖w‖ < ‖w‖ + 1 by linarith))
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      have harg_sub : arg p - xBar = p.1 • u p := by
        dsimp [arg, u]
        rw [smul_add, smul_smul]
        have hsq : p.1 * ((1 / 2) * p.1) = (1 / 2) * p.1 ^ 2 := by ring
        rw [hsq]
        abel
      have hg_expand : ⟪g, p.1 • u p⟫_ℝ = p.1 * ⟪g, w⟫_ℝ + ((1 / 2) * p.1 ^ 2) * ⟪g, p.2⟫_ℝ := by
        dsimp [u]
        rw [smul_add, inner_add_right, inner_smul_right, smul_smul, inner_smul_right]
        ring
      have hA_expand : (1 / 2) * ⟪p.1 • u p, A (p.1 • u p)⟫_ℝ =
          (1 / 2) * p.1 ^ 2 * ⟪u p, A (u p)⟫_ℝ := by
        rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      simp only [harg_sub, hg_expand, hA_expand, Real.norm_eq_abs, norm_pow, norm_smul,
        Real.norm_of_nonneg hp2.le,
        abs_of_nonneg (mul_nonneg hp2.le (norm_nonneg (u p)))] at hp1
      have hdiff : q p - (⟪u p, A (u p)⟫_ℝ + ⟪g, p.2⟫_ℝ) = (2 / p.1 ^ 2) *
          ((φ (arg p)).toReal - (φ xBar).toReal -
            (p.1 * ⟪g, w⟫_ℝ + (1 / 2) * p.1 ^ 2 * ⟪g, p.2⟫_ℝ) -
            (1 / 2) * p.1 ^ 2 * ⟪u p, A (u p)⟫_ℝ) := by
        dsimp [q]
        field_simp [hp2.ne']
        ring
      rw [dist_zero_right, Real.norm_eq_abs, hdiff, abs_mul,
        abs_of_pos (div_pos (by norm_num) (sq_pos_of_pos hp2))]
      have hstep : (2 / p.1 ^ 2) *
          |(φ (arg p)).toReal - (φ xBar).toReal -
            (p.1 * ⟪g, w⟫_ℝ + (1 / 2) * p.1 ^ 2 * ⟪g, p.2⟫_ℝ) -
            (1 / 2) * p.1 ^ 2 * ⟪u p, A (u p)⟫_ℝ| ≤ 2 * η * ‖u p‖ ^ 2 := by
        calc _ ≤ (2 / p.1 ^ 2) * (η * (p.1 * ‖u p‖) ^ 2) := by gcongr
          _ = 2 * η * ‖u p‖ ^ 2 := by field_simp [hp2.ne']
      have hlt : 2 * η * ‖u p‖ ^ 2 < ε := by
        have hsq : ‖u p‖ ^ 2 ≤ (‖w‖ + 1) ^ 2 := by nlinarith [norm_nonneg (u p), hp3]
        have hmul : η * (2 * (‖w‖ + 1) ^ 2 + 1) = ε := div_mul_cancel₀ ε (by positivity)
        nlinarith
      exact hstep.trans_lt hlt
    simpa [sub_add_cancel] using hrem_tend.add hmain_tend
  rw [parabolicSubderiv_def, parabolicSubderiv_def, add_comm]
  rw [← ereal_liminf_add_tendsto_coe hq_tend]
  refine Filter.liminf_congr ?_
  have h1 := harg_tend.eventually hU
  have h2 : ∀ᶠ p : ℝ × H in F, 0 < p.1 :=
    Filter.eventually_of_mem
      (prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem)
      fun _ hp ↦ hp.1
  filter_upwards [h1, h2] with p hpU hp_pos
  have hfin_p := hfin _ hpU
  simp only [parabolicDiffQuotient_apply]
  rw [ereal_toReal_add_of_finite hφ.ne_bot hφ.ne_top hψ_bot hψ_top, hsub_toReal,
    ← EReal.coe_toReal hfin_p.2 hfin_p.1]
  have hsplit := ereal_coe_add_add_coe (φ (arg p)).toReal
    (-(ψ xBar).toReal - p.1 * (subderiv ψ xBar w).toReal)
    ((φ (arg p)).toReal - (φ xBar).toReal - p.1 * ⟪g, w⟫_ℝ)
    (-((φ xBar).toReal + (ψ xBar).toReal) - p.1 * (⟪g, w⟫_ℝ + (subderiv ψ xBar w).toReal))
    (ψ (arg p)) (by ring)
  rw [hsplit, ereal_pos_mul_add_coe (div_pos (by norm_num) (sq_pos_of_pos hp_pos))]

/-- Combined second-order sum rules for the subgradient graphical derivative, second
subderivative, and parabolic subderivative of `φ + ψ` when `φ` is extended twice differentiable
at `xBar`, `ψ` is lower semicontinuous around `xBar`, and
`vBar ∈ innerLimitingSubdiff (φ + ψ) xBar`. -/
theorem theorem_3_1
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H)]
    {φ ψ : H → EReal} {xBar g vBar : H} {A : H →L[ℝ] H}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar g A)
    (hψ_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x) xBar) :
    (∀ w : H,
      VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar vBar w =
        (fun u ↦ A w + u) ''
          VariationalAnalysis.graphicalDeriv
            (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (vBar - g) w) ∧
    (∀ w : H,
      VariationalAnalysis.secondSubderiv (fun x ↦ φ x + ψ x) xBar vBar w =
        (⟪w, A w⟫_ℝ : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (vBar - g) w) ∧
    (∀ w z : H,
      VariationalAnalysis.subderiv ψ xBar w ≠ ⊥ →
      VariationalAnalysis.subderiv ψ xBar w ≠ ⊤ →
      VariationalAnalysis.parabolicSubderiv (fun x ↦ φ x + ψ x) xBar w z =
        ((⟪w, A w⟫_ℝ + ⟪g, z⟫_ℝ : ℝ) : EReal) +
          VariationalAnalysis.parabolicSubderiv ψ xBar w z) := by
  have hsum_bot := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp hvBar)
  have hsum_top := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.mp hvBar)
  have hψ_bot : ψ xBar ≠ ⊥ := by
    rw [← EReal.coe_toReal hφ.ne_top hφ.ne_bot] at hsum_bot
    exact ereal_add_coe_ne_bot_iff.mp hsum_bot
  have hψ_top : ψ xBar ≠ ⊤ := by
    rw [← EReal.coe_toReal hφ.ne_top hφ.ne_bot] at hsum_top
    exact ereal_add_coe_ne_top_iff.mp hsum_top
  exact ⟨theorem_3_1_graphicalDeriv hφ hψ_lsc,
    theorem_3_1_secondSubderiv hφ hψ_bot hψ_top,
    fun w z hdb hdt ↦ theorem_3_1_parabolicSubderiv hφ hψ_bot hψ_top hdb hdt z⟩

end SecondOrderSumRules

end Papers.arxiv_2109_03399
