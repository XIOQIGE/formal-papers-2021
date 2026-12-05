module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Weak
public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2102_00857.PropertyK
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.NormedSpace.SeparableSmoothDual
import PaperLib.SetTheory.Descriptive.GalvinPrikry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2102_00857.BourgainPfitzner
import Papers.arxiv_2102_00857.JamesDistortion
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Quantitative Reflexivity `R(X)`, Examples, Rosenthal Dichotomy, and `R(X*) ≤ 8 K₂(X)`

Formalizes the quantitative reflexivity theory (`RQuant`) and `ℓ₁`-exclusion dual estimates of
Section 4 (`main.tex:432-562`) of Chen, Kania, and Ruan:
1. `Theorem 4.8` (`weakClusterNoncompactness_closedBall_le_RQuant`): `wck_X(B_X) ≤ R(X)`.
2. `Theorem 4.7` (`surjective_inclusionInDoubleDual_iff_RQuant_eq_zero`): `X` is reflexive iff
   `R(X) = 0`.
3. `Example 4.9`: `R(X) = 2` whenever `ℓ₁ ↪ X`, `R(ℓ₁) = R(C[0, 1]) = R(c) = 2`,
   and `1 ≤ R(c₀) ≤ 4 / 3`.
4. Rosenthal's `ℓ₁` dichotomy (`rosenthal_l1_dichotomy`), `Lemma 4.12`
   (`limsup_norm_le_two_mul_beta_of_not_embedsIso_l1`), and `Theorem 4.13`
   (`RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1`, `R(X*) ≤ 8 K₂(X)`).

## Source correspondence
- `main.tex:437-481` (Theorems 4.7 and 4.8):
  `surjective_inclusionInDoubleDual_iff_RQuant_eq_zero`,
  `weakClusterNoncompactness_closedBall_le_RQuant`.
- `main.tex:483-520` (Example 4.9):
  `RQuant_eq_two_of_embedsIso_l1`, `RQuant_lp_one`, `RQuant_continuousMap_unitInterval`,
  `RQuant_convergentSeq`, `one_le_RQuant_zeroAtInfty_and_le_four_thirds`.
- `main.tex:538-562` (Lemma 4.12 and Theorem 4.13): `rosenthal_l1_dichotomy`,
  `limsup_norm_le_two_mul_beta_of_not_embedsIso_l1`,
  `RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00857

open Bornology Filter Metric Set Topology
open scoped BigOperators ZeroAtInfty

section SharedHelpers

private lemma le_of_pos_lt_le {L M : ℝ} (hM : 0 ≤ M)
    (h : ∀ c : ℝ, 0 < c → c < L → c ≤ M) : L ≤ M := by
  rcases le_or_gt L 0 with hL0 | hL_pos
  · exact hL0.trans hM
  · by_contra hlt; push Not at hlt; linarith [h ((M + L) / 2) (by linarith) (by linarith)]

private lemma norm_half_sub_le_one {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖((2⁻¹ : ℝ) : 𝕜) • (u - v)‖ ≤ 1 := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have htri : ‖u - v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith); linarith

private lemma bddAbove_wck_closedBall (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    BddAbove { d : ℝ | ∃ u : ℕ → E, (∀ n, u n ∈ Metric.closedBall (0 : E) 1) ∧
      d = Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 u)
        (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 E)) } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Φ, hΦ⟩ :=
    NormedSpace.nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) Metric.isBounded_closedBall hu
  have hΦ_ball : Φ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) 1 := by
    rw [← NormedSpace.weakStarClosureBidual_closedBall_zero_one]
    exact NormedSpace.weakStarClusterPtsBidual_subset_weakStarClosureBidual hu hΦ
  exact (Metric.infSetDist_le_dist_of_mem (D := Set.range (NormedSpace.inclusionInDoubleDual 𝕜 E))
    hΦ ⟨0, map_zero _⟩).trans ((dist_zero_right Φ).trans_le
    ((mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 E))).mp hΦ_ball))

private lemma exists_dual_norm_le_one_near_bidual {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {Φ : StrongDual 𝕜 (StrongDual 𝕜 E)} {d : ℝ}
    {Ψ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))}
    (hΨ_ann : ∀ y ∈ LinearMap.range (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap, Ψ y = 0)
    (hΨ_norm : ‖Ψ‖ ≤ 1) (hΨ_Φ : Ψ Φ = (d : 𝕜)) (xs : Finset E) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ f : StrongDual 𝕜 E, ‖f‖ ≤ 1 ∧ ‖Φ f - (d : 𝕜)‖ < δ₁ ∧ ∀ y ∈ xs, ‖f y‖ < δ₂ := by
  let J := NormedSpace.inclusionInDoubleDual 𝕜 E
  let V : Set (WeakDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :=
    { Λ | ‖Λ Φ - (d : 𝕜)‖ < δ₁ } ∩ ⋂ y ∈ xs, { Λ | ‖Λ (J y)‖ < δ₂ }
  have hV_open : IsOpen V :=
    (isOpen_lt ((WeakDual.eval_continuous Φ).sub continuous_const).norm continuous_const).inter
      (isOpen_biInter_finset fun y _ ↦
        isOpen_lt (WeakDual.eval_continuous (J y)).norm continuous_const)
  have hΨV : StrongDual.toWeakDual Ψ ∈ V := by
    refine ⟨by simpa [StrongDual.toWeakDual_apply, hΨ_Φ] using hδ₁, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq, StrongDual.toWeakDual_apply]
    intro y _; rw [hΨ_ann (J y) ⟨y, rfl⟩, norm_zero]; exact hδ₂
  have hΨ_cl : StrongDual.toWeakDual Ψ ∈
      closure (NormedSpace.inclusionInDoubleDualWeak 𝕜 (StrongDual 𝕜 E) ''
        (toWeakSpace 𝕜 (StrongDual 𝕜 E) '' Metric.closedBall 0 1)) := by
    rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one]
    exact mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))).mpr hΨ_norm
  obtain ⟨_, ⟨hΛV, _, ⟨f, hf_ball, rfl⟩, rfl⟩⟩ := _root_.mem_closure_iff.mp hΨ_cl V hV_open hΨV
  refine ⟨f, mem_closedBall_zero_iff.mp hf_ball, ?_, fun y hy ↦ ?_⟩
  · simpa [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply] using hΛV.1
  · simpa [J, NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      NormedSpace.dual_def] using mem_iInter.mp (mem_iInter.mp hΛV.2 y) hy

private lemma exists_wstarNull_eval_bidual_near {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [TopologicalSpace.SeparableSpace Y]
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 Y)} {d ε : ℝ} (hε : 0 < ε)
    (hΦ_dist : Metric.infDist Φ (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 Y)) = d) :
    ∃ f : ℕ → StrongDual 𝕜 Y, (∀ m, ‖f m‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
      ∀ m, ‖Φ (f m) - (d : 𝕜)‖ < ε := by
  classical
  let J := NormedSpace.inclusionInDoubleDual 𝕜 Y
  obtain ⟨Ψ, hΨ_ann, hΨ_norm, hΨ_Φ⟩ :=
    Submodule.exists_dual_eq_infDist (LinearMap.range J.toLinearMap) Φ
  change Ψ Φ = (Metric.infDist Φ (Set.range J) : 𝕜) at hΨ_Φ
  rw [hΦ_dist] at hΨ_Φ
  let S : Set (WeakDual 𝕜 Y) :=
    { g | ‖WeakDual.toStrongDual g‖ ≤ 1 ∧ ‖Φ (WeakDual.toStrongDual g) - (d : 𝕜)‖ < ε }
  have h0_mem : (0 : WeakDual 𝕜 Y) ∈ closure S := by
    rw [_root_.mem_closure_iff]
    intro U hU h0U
    have hind : IsInducing (fun (g : WeakDual 𝕜 Y) (y : Y) ↦ g y) :=
      (WeakBilin.isEmbedding (B := topDualPairing 𝕜 Y)
        fun _ _ h ↦ DFunLike.ext _ _ (LinearMap.congr_fun h)).isInducing
    have hnhds : U ∈ 𝓝 (0 : WeakDual 𝕜 Y) := hU.mem_nhds h0U
    rw [hind.nhds_eq_comap, mem_comap] at hnhds
    obtain ⟨V₀, hV₀, hV₀_sub⟩ := hnhds
    change V₀ ∈ 𝓝 (fun _ : Y ↦ (0 : 𝕜)) at hV₀
    rw [nhds_pi, Filter.mem_pi'] at hV₀
    obtain ⟨F, t, ht_mem, ht_sub⟩ := hV₀
    choose r hr_pos hr_sub using fun y ↦ Metric.mem_nhds_iff.mp (ht_mem y)
    have hr : ∃ r₀ > 0, ∀ y ∈ F, Metric.ball (0 : 𝕜) r₀ ⊆ t y := by
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact ⟨1, zero_lt_one, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      · exact ⟨F.inf' hFne r, (Finset.lt_inf'_iff hFne).mpr fun y _ ↦ hr_pos y,
          fun y hy _ hz ↦ hr_sub y (Metric.ball_subset_ball (Finset.inf'_le r hy) hz)⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hr
    obtain ⟨f, hf_norm, hf_Φ, hf_F⟩ :=
      exists_dual_norm_le_one_near_bidual hΨ_ann hΨ_norm hΨ_Φ F hε hr₀_pos
    refine ⟨StrongDual.toWeakDual f, hV₀_sub (ht_sub fun y hy ↦ hr₀_sub y hy
      (by simpa [dist_zero_right, StrongDual.toWeakDual_apply] using hf_F y hy)),
      by simpa [S, StrongDual.toStrongDual_toWeakDual] using ⟨hf_norm, hf_Φ⟩⟩
  let K : Set (WeakDual 𝕜 Y) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  let z₀ : K := ⟨0, by simp [K]⟩
  have hz₀_cl : z₀ ∈ closure (((↑) : K → WeakDual 𝕜 Y) ⁻¹' S) := by
    rw [_root_.mem_closure_iff]
    intro W hW hz₀W; rw [isOpen_induced_iff] at hW; obtain ⟨U, hU, rfl⟩ := hW
    obtain ⟨g, hgU, hgS⟩ := _root_.mem_closure_iff.mp h0_mem U hU hz₀W
    exact ⟨⟨g, mem_closedBall_zero_iff.mpr hgS.1⟩, hgU, hgS⟩
  have : TopologicalSpace.MetrizableSpace K :=
    WeakDual.metrizable_of_isCompact 𝕜 Y K (WeakDual.isCompact_closedBall 0 1)
  obtain ⟨g, hgSK, htend_K⟩ := mem_closure_iff_seq_limit.mp hz₀_cl
  refine ⟨fun m ↦ WeakDual.toStrongDual (g m : WeakDual 𝕜 Y), fun m ↦ (hgSK m).1, ?_,
    fun m ↦ (hgSK m).2⟩
  rw [isWeakStarNull_def, isWeakStarTendsto_def]
  simpa only [Function.comp_def, WeakDual.toWeakDual_toStrongDual, z₀, map_zero] using
    (continuous_subtype_val.tendsto z₀).comp htend_K

end SharedHelpers

section ReflexivityTheorems

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma weakClusterNoncompactness_closedBall_le_RQuant_separable
    [TopologicalSpace.SeparableSpace X] :
    NormedSpace.weakClusterNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) ≤ RQuant 𝕜 X := by
  classical
  refine le_of_pos_lt_le RQuant_nonneg fun c hc_pos hc_lt ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [NormedSpace.weakClusterNoncompactness_def] at hc_lt
  obtain ⟨_, ⟨x, hx_ball, rfl⟩, hx_gt⟩ := (lt_csSup_iff (bddAbove_wck_closedBall 𝕜 X)
    ⟨_, fun _ ↦ 0, fun _ ↦ mem_closedBall_self zero_le_one, rfl⟩).mp hc_lt
  have hx_norm (n : ℕ) : ‖x n‖ ≤ 1 := mem_closedBall_zero_iff.mp (hx_ball n)
  obtain ⟨Φ, hΦ⟩ :=
    NormedSpace.nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) Metric.isBounded_closedBall hx_ball
  let d : ℝ := Metric.infDist Φ (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 X))
  have hd_pos : 0 < d := hc_pos.trans (hx_gt.trans_le (Metric.infSetDist_le_infDist_of_mem hΦ))
  obtain ⟨f₀, hf₀_norm, hf₀_w, hf₀_Φ⟩ :=
    exists_wstarNull_eval_bidual_near (𝕜 := 𝕜) hε (rfl : Metric.infDist Φ _ = d)
  have hval_ball (m : ℕ) : Φ (f₀ m) ∈ Metric.closedBall (0 : 𝕜) ‖Φ‖ :=
    mem_closedBall_zero_iff.mpr
      ((Φ.le_opNorm (f₀ m)).trans (mul_le_of_le_one_right (norm_nonneg Φ) (hf₀_norm m)))
  obtain ⟨a, _, φ₀, hφ₀_mono, ha_lim⟩ :=
    (isCompact_closedBall (0 : 𝕜) ‖Φ‖).isSeqCompact hval_ball
  let f : ℕ → StrongDual 𝕜 X := f₀ ∘ φ₀
  have hf_norm (m : ℕ) : ‖f m‖ ≤ 1 := hf₀_norm (φ₀ m)
  have hf_w : IsWeakStarNull 𝕜 f := hf₀_w.subseq (Subseq.of_strictMono f₀ hφ₀_mono)
  have hd_le_a : d ≤ ‖a‖ + ε := by
    have had_le : ‖a - (d : 𝕜)‖ ≤ ε := le_of_tendsto (ha_lim.sub_const (d : 𝕜)).norm
      (Eventually.of_forall fun m ↦ (hf₀_Φ (φ₀ m)).le)
    have htri : ‖(d : 𝕜)‖ ≤ ‖a - (d : 𝕜)‖ + ‖a‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le ((d : 𝕜) - a) a
    rw [RCLike.norm_ofReal, abs_of_pos hd_pos] at htri; linarith
  have hcluster (n N : ℕ) :
      ∃ k ≥ N, ∀ m ≤ n, ‖f m (x k) - Φ (f m)‖ < 1 / ((n : ℝ) + 1) := by
    let W : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) := ⋂ m ∈ Finset.range (n + 1),
      { Λ : WeakDual 𝕜 (StrongDual 𝕜 X) | ‖Λ (f m) - Φ (f m)‖ < 1 / ((n : ℝ) + 1) }
    have hW_open : IsOpen W := isOpen_biInter_finset fun m _ ↦
      isOpen_lt ((WeakDual.eval_continuous (f m)).sub continuous_const).norm continuous_const
    have hΦW : StrongDual.toWeakDual Φ ∈ W := by
      simp only [W, mem_iInter, mem_ofPred_eq, StrongDual.toWeakDual_apply, sub_self, norm_zero]
      intro _ _; positivity
    obtain ⟨k, hkN, hkW⟩ :=
      (Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hΦ W (hW_open.mem_nhds hΦW))) N
    exact ⟨k, hkN, fun m hm ↦ by
      simpa [StrongDual.toWeakDual_apply, NormedSpace.dual_def] using
        mem_iInter.mp (mem_iInter.mp hkW m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩
  choose next _ hnext_lt using hcluster
  let ψ : ℕ → ℕ := Nat.rec (next 0 0) (fun n pn ↦ next (n + 1) (pn + 1))
  let y : ℕ → X := x ∘ ψ
  have hy_norm (n : ℕ) : ‖y n‖ ≤ 1 := hx_norm (ψ n)
  have hy_lim (m : ℕ) : Tendsto (fun n ↦ f m (y n)) atTop (𝓝 (Φ (f m))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop m] with n hn
    rcases n with _ | k <;> exact (hnext_lt _ _ m hn).le
  have ha_le_R : ‖a‖ ≤ RQuant 𝕜 X := by
    refine le_RQuant_of_witness hy_norm fun z hyz ↦ ?_
    have hz_norm : ∀ n, ‖z n‖ ≤ 1 := fun n ↦ hyz.norm_le hy_norm n
    have hz_lim (m : ℕ) : Tendsto (fun n ↦ f m (z n)) atTop (𝓝 (Φ (f m))) := by
      rcases (convexBlockSubseq_iff 𝕜).mp hyz with ⟨k, w, _, hk_strict, hw0, hw1, hz⟩
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hy_lim m) (δ / 2) (half_pos hδ)
      refine ⟨M, fun n hn ↦ ?_⟩
      have hsum_w : ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) = 1 := by
        simpa [RCLike.ofReal_sum] using congrArg (fun r : ℝ ↦ (r : 𝕜)) (hw1 n)
      have hdiff : f m (z n) - Φ (f m) =
          ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • (f m (y i) - Φ (f m)) := by
        rw [hz n, map_sum]
        simp_rw [map_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul]
      rw [dist_eq_norm, hdiff]
      refine (norm_sum_le _ _).trans_lt ?_
      calc ∑ i ∈ Finset.Ico (k n) (k (n + 1)), ‖(w n i : 𝕜) • (f m (y i) - Φ (f m))‖
          ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * (δ / 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hw0 n i hi)]
            have hmy := hM i (hn.trans ((hk_strict.id_le n).trans (Finset.mem_Ico.mp hi).1))
            exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hmy.le) (hw0 n i hi)
        _ = δ / 2 := by rw [← Finset.sum_mul, hw1 n, one_mul]
        _ < δ := half_lt_self hδ
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_norm_sub_lt_of_ca_lt hz_norm (lt_add_of_pos_right (ca z) hδ)
    have hm_le (m : ℕ) : ‖Φ (f m)‖ ≤ ca z + δ + ‖f m (z N)‖ := by
      refine le_of_tendsto (hz_lim m).norm (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hfn : ‖f m‖ * ‖z n - z N‖ ≤ 1 * (ca z + δ) :=
        mul_le_mul (hf_norm m) (hN n N hn le_rfl).le (norm_nonneg _) zero_le_one
      calc ‖f m (z n)‖ = ‖f m (z n - z N) + f m (z N)‖ := by rw [map_sub, sub_add_cancel]
        _ ≤ ‖f m‖ * ‖z n - z N‖ + ‖f m (z N)‖ :=
          (norm_add_le _ _).trans (add_le_add ((f m).le_opNorm _) le_rfl)
        _ ≤ ca z + δ + ‖f m (z N)‖ := by linarith
    have hlim_rhs : Tendsto (fun m ↦ ca z + δ + ‖f m (z N)‖) atTop (𝓝 (ca z + δ)) := by
      simpa using tendsto_const_nhds.add ((isWeakStarNull_iff_forall_eval 𝕜).mp hf_w (z N)).norm
    exact le_of_tendsto_of_tendsto ha_lim.norm hlim_rhs (Eventually.of_forall hm_le)
  linarith [hx_gt.trans_le (Metric.infSetDist_le_infDist_of_mem hΦ)]

private lemma RQuant_submodule_le {Y : Submodule 𝕜 X} : RQuant 𝕜 Y ≤ RQuant 𝕜 X := by
  refine le_of_pos_lt_le RQuant_nonneg fun r _ hr_lt ↦ ?_
  obtain ⟨u, hu_norm, hu_cbs⟩ := exists_seq_of_lt_RQuant hr_lt
  let uX : ℕ → X := fun n ↦ (u n : X)
  refine le_RQuant_of_witness (fun n ↦ hu_norm n : ∀ n, ‖uX n‖ ≤ 1) fun zX hzX ↦ ?_
  rcases (convexBlockSubseq_iff 𝕜).mp hzX with ⟨k, w, hk0, hk_strict, hw0, hw1, hzX_eq⟩
  let zY : ℕ → Y := fun n ↦ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • u i
  have hzY_cbs : ConvexBlockSubseq 𝕜 u zY :=
    (convexBlockSubseq_iff 𝕜).mpr ⟨k, w, hk0, hk_strict, hw0, hw1, fun _ ↦ rfl⟩
  have hcoe_eq (n : ℕ) : (zY n : X) = zX n := by
    rw [hzX_eq n]; simp only [zY, Submodule.coe_sum, SetLike.val_smul]; rfl
  have hpt : (fun n : ℕ ↦ ⨆ p : { k // n ≤ k } × { l // n ≤ l }, ‖zY p.1.1 - zY p.2.1‖) =
      fun n : ℕ ↦ ⨆ p : { k // n ≤ k } × { l // n ≤ l }, ‖zX p.1.1 - zX p.2.1‖ := by
    ext n; refine congrArg sSup (congrArg Set.range (funext fun p ↦ ?_))
    change ‖(zY p.1.1 : X) - (zY p.2.1 : X)‖ = ‖zX p.1.1 - zX p.2.1‖
    rw [hcoe_eq, hcoe_eq]
  exact (hu_cbs zY hzY_cbs).le.trans_eq (by simp only [ca_def, hpt])

/-- For every Banach space `X` over `ℝ` or `ℂ`, `wck_X(B_X) ≤ R(X)`. -/
theorem weakClusterNoncompactness_closedBall_le_RQuant [CompleteSpace X] :
    NormedSpace.weakClusterNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) ≤ RQuant 𝕜 X := by
  refine le_of_pos_lt_le RQuant_nonneg fun c _ hc_lt ↦ ?_
  rw [NormedSpace.weakClusterNoncompactness_def] at hc_lt
  obtain ⟨_, ⟨x, hx_ball, rfl⟩, hx_gt⟩ := (lt_csSup_iff (bddAbove_wck_closedBall 𝕜 X)
    ⟨_, fun _ ↦ 0, fun _ ↦ mem_closedBall_self zero_le_one, rfl⟩).mp hc_lt
  let Y : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have : TopologicalSpace.SeparableSpace Y :=
    Submodule.separableSpace_topologicalClosure_span (Set.countable_range x)
  have : CompleteSpace Y := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let xY : ℕ → Y := fun n ↦
    ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  have hrange_eq : ((↑) : Y → X) '' Set.range xY = Set.range x := by
    ext v; simp only [mem_image, mem_range, exists_exists_eq_and, xY]
  have hR : ∀ v ∈ Set.range x, ‖v‖ ≤ 1 := fun _ ⟨n, hn⟩ ↦
    hn ▸ mem_closedBall_zero_iff.mp (hx_ball n)
  have hrange_bddY : Bornology.IsBounded (Set.range xY) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ hR (x n) (mem_range_self n)⟩
  have hwk_x_le : Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 x)
      (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 X)) ≤
      NormedSpace.weakClusterNoncompactness 𝕜 X (Set.range x) := by
    rw [NormedSpace.weakClusterNoncompactness_def]
    refine le_csSup ⟨1, ?_⟩ ⟨x, fun n ↦ mem_range_self n, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    have hbddX := Metric.isBounded_closedBall.subset (range_subset_iff.mpr hx_ball)
    obtain ⟨Φ, hΦ⟩ := NormedSpace.nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hbddX hu
    exact (Metric.infSetDist_le_dist_of_mem
      (D := Set.range (NormedSpace.inclusionInDoubleDual 𝕜 X)) hΦ ⟨0, map_zero _⟩).trans
      ((dist_zero_right Φ).trans_le (NormedSpace.norm_le_of_mem_weakStarClosureBidual hR
        (NormedSpace.weakStarClusterPtsBidual_subset_weakStarClosureBidual hu hΦ)))
  have hsub := NormedSpace.weakClusterNoncompactness_image_subtype_le (𝕜 := 𝕜) hrange_bddY
  rw [hrange_eq] at hsub
  have hc_lt_wckY :
      c < NormedSpace.weakClusterNoncompactness 𝕜 Y (Metric.closedBall (0 : Y) 1) :=
    hx_gt.trans_le (hwk_x_le.trans (hsub.trans (NormedSpace.weakClusterNoncompactness_mono
      (fun _ ⟨n, hn⟩ ↦ hn ▸ mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp (hx_ball n)))
      Metric.isBounded_closedBall)))
  exact hc_lt_wckY.le.trans
    (weakClusterNoncompactness_closedBall_le_RQuant_separable.trans RQuant_submodule_le)

/-- A Banach space `X` over `ℝ` or `ℂ` is reflexive if and only if `R(X) = 0`. -/
theorem surjective_inclusionInDoubleDual_iff_RQuant_eq_zero [CompleteSpace X] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ↔ RQuant 𝕜 X = 0 := by
  constructor
  · intro hX
    refine le_antisymm ?_ RQuant_nonneg
    refine RQuant_le_of_forall fun x hx ↦ ?_
    have hcpt : IsCompact (closure (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX Metric.isBounded_closedBall
    have h12 : IsCompact (closure (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1)) ↔
        ∀ x : ℕ → X, (∀ n, x n ∈ Metric.closedBall (0 : X) 1) →
          ∃ z : ℕ → X, ConvexBlockSubseq 𝕜 x z ∧ ∃ l : X, Tendsto z atTop (𝓝 l) :=
      (tfae_isCompact_closure_toWeakSpace_cbs (𝕜 := 𝕜) Metric.isBounded_closedBall).out 1 2
    obtain ⟨z, hxz, l, hz_lim⟩ := h12.mp hcpt x fun n ↦ mem_closedBall_zero_iff.mpr (hx n)
    exact ⟨z, hxz, le_of_eq ((ca_eq_zero_iff_cauchySeq ⟨1, fun n ↦ hxz.norm_le hx n⟩).mpr
      hz_lim.cauchySeq)⟩
  · intro hR
    by_contra hnot
    linarith [NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnot,
      weakClusterNoncompactness_closedBall_le_RQuant (𝕜 := 𝕜) (X := X)]

end ReflexivityTheorems

section Examples

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If `ℓ₁` embeds isomorphically into a normed space `X`, then `R(X) = 2`. -/
theorem RQuant_eq_two_of_embedsIso_l1
    (h : EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X) : RQuant 𝕜 X = 2 := by
  refine le_antisymm RQuant_le_two ?_
  suffices hε : ∀ ε : ℝ, 0 < ε → ε < 1 → 2 * (1 - ε) ≤ RQuant 𝕜 X by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h1 := hε (min (δ / 4) (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
    linarith [min_le_left (δ / 4) (1 / 2)]
  intro ε hε0 hε1
  obtain ⟨S, _, hc, hS⟩ := (embedsIso_iff_exists_clm_lower_bound (𝕜 := 𝕜)).mp h
  obtain ⟨x, hx_norm, hlb⟩ := james_l1_distortion_finset S hc hS hε0 hε1
  refine le_RQuant_of_witness hx_norm fun z hxz ↦ ?_
  rcases (convexBlockSubseq_iff 𝕜).mp hxz with ⟨k, w, _, hk_strict, hw0, hw1, hz⟩
  rw [ca_def]
  refine le_ciInf fun n ↦ ?_
  have hnorm_ge : 2 * (1 - ε) ≤ ‖z n - z (n + 1)‖ := by
    let s₁ := Finset.Ico (k n) (k (n + 1))
    let s₂ := Finset.Ico (k (n + 1)) (k (n + 2))
    let a : ℕ → 𝕜 := fun i ↦
      if i ∈ s₁ then (w n i : 𝕜) else if i ∈ s₂ then -((w (n + 1) i : 𝕜)) else 0
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
      (Finset.mem_Ico.mp h1).2.not_ge (Finset.mem_Ico.mp h2).1
    have hsub_u : s₁ ∪ s₂ ⊆ Finset.range (k (n + 2)) := Finset.union_subset
      (fun i hi ↦ Finset.mem_range.mpr
        ((Finset.mem_Ico.mp hi).2.trans (hk_strict (Nat.lt_succ_self (n + 1)))))
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    have hsum_vec : ∑ i ∈ Finset.range (k (n + 2)), a i • x i = z n - z (n + 1) := by
      have h1 : ∑ i ∈ s₁, a i • x i = z n := by
        rw [hz n]; exact Finset.sum_congr rfl fun i hi ↦ by dsimp only [a]; rw [ite_eq_left hi]
      have h2 : ∑ i ∈ s₂, a i • x i = -z (n + 1) := by
        rw [hz (n + 1), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [a]
          rw [ite_eq_right (Finset.disjoint_right.mp hdisj hi), ite_eq_left hi, neg_smul]
      rw [← Finset.sum_subset hsub_u fun i _ hi ↦ by
        rw [Finset.mem_union, not_or] at hi
        dsimp only [a]; rw [ite_eq_right hi.1, ite_eq_right hi.2, zero_smul],
        Finset.sum_union hdisj, h1, h2, sub_eq_add_neg]
    have hsum_norm : ∑ i ∈ Finset.range (k (n + 2)), ‖a i‖ = 2 := by
      have h1 : ∑ i ∈ s₁, ‖a i‖ = 1 := by
        rw [← hw1 n]; exact Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [a]; rw [ite_eq_left hi, RCLike.norm_ofReal, abs_of_nonneg (hw0 n i hi)]
      have h2 : ∑ i ∈ s₂, ‖a i‖ = 1 := by
        rw [← hw1 (n + 1)]; exact Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [a]
          rw [ite_eq_right (Finset.disjoint_right.mp hdisj hi), ite_eq_left hi, norm_neg,
            RCLike.norm_ofReal, abs_of_nonneg (hw0 (n + 1) i hi)]
      rw [← Finset.sum_subset hsub_u fun i _ hi ↦ by
        rw [Finset.mem_union, not_or] at hi
        dsimp only [a]; rw [ite_eq_right hi.1, ite_eq_right hi.2, norm_zero],
        Finset.sum_union hdisj, h1, h2]; norm_num
    have hlow := hlb (k (n + 2)) a
    rw [hsum_vec, hsum_norm] at hlow; linarith
  have hbdd : BddAbove (Set.range fun p : { k // n ≤ k } × { l // n ≤ l } ↦ ‖z p.1.1 - z p.2.1‖) :=
    ⟨2, fun _ ⟨p, hp⟩ ↦ hp ▸ (norm_sub_le _ _).trans
      (by linarith [hxz.norm_le hx_norm p.1.1, hxz.norm_le hx_norm p.2.1])⟩
  exact hnorm_ge.trans (le_ciSup hbdd (⟨n, le_rfl⟩, ⟨n + 1, Nat.le_succ n⟩))

/-- Quantitative reflexivity invariant of `ℓ₁`: `R(ℓ₁) = 2`. -/
theorem RQuant_lp_one : RQuant 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) = 2 :=
  RQuant_eq_two_of_embedsIso_l1 embedsIso_refl

private noncomputable def bumpSaw (t : ℝ) : ℝ :=
  max (-1 : ℝ) (min 1 (2 * Real.cos (2 * Real.pi * t)))

private lemma continuous_bumpSaw : Continuous bumpSaw :=
  continuous_const.max (continuous_const.min
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))

private lemma abs_bumpSaw_le_one (t : ℝ) : |bumpSaw t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma bumpSaw_nat_add (k : ℕ) (u : ℝ) : bumpSaw ((k : ℝ) + u) = bumpSaw u := by
  have hcos (m : ℕ) : Real.cos (2 * Real.pi * ((m : ℝ) + u)) = Real.cos (2 * Real.pi * u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show 2 * Real.pi * ((m : ℝ) + 1 + u) =
        2 * Real.pi * ((m : ℝ) + u) + 2 * Real.pi by ring, Real.cos_add_two_pi, ih]
  simp only [bumpSaw, hcos k]

private lemma bumpSaw_eq_one_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 6) :
    bumpSaw u = 1 := by
  have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * u) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  simp [bumpSaw, min_eq_left (by linarith : 1 ≤ 2 * Real.cos (2 * Real.pi * u))]

private lemma bumpSaw_eq_neg_one_of_mem_Icc {u : ℝ} (hu0 : 1 / 3 ≤ u) (hu1 : u ≤ 1 / 2) :
    bumpSaw u = -1 := by
  have hcos_eq : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hcos : Real.cos (2 * Real.pi * u) ≤ -(1 / 2) := by
    rw [← hcos_eq]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hmin : min (1 : ℝ) (2 * Real.cos (2 * Real.pi * u)) ≤ -1 :=
    (min_le_right _ _).trans (by linarith)
  simp [bumpSaw, max_eq_left hmin]

/-- Quantitative reflexivity invariant of `C[0, 1]`: `R(C[0, 1]) = 2`. -/
theorem RQuant_continuousMap_unitInterval : RQuant 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) = 2 := by
  let y : ℕ → C(Set.Icc (0 : ℝ) 1, 𝕜) := fun n ↦
    { toFun := fun t ↦ (bumpSaw (6 ^ n * t.1) : 𝕜)
      continuous_toFun := continuous_algebraMap ℝ 𝕜 |>.comp
        (continuous_bumpSaw.comp (continuous_const.mul continuous_subtype_val)) }
  have hy_norm (n : ℕ) : ‖y n‖ ≤ 1 :=
    (ContinuousMap.norm_le (y n) zero_le_one).mpr fun t ↦ by
      simpa [y, RCLike.norm_ofReal] using abs_bumpSaw_le_one (6 ^ n * t.1)
  have hlb : ∀ (N : ℕ) (r : ℕ → ℝ),
      1 * ∑ j ∈ Finset.range N, |r j| ≤ ‖∑ j ∈ Finset.range N, (r j : 𝕜) • y j‖ := by
    intro N r; rw [one_mul]
    let d : ℕ → ℕ := fun j ↦ if 0 ≤ r j then 0 else 2
    let a : ℕ → ℕ := Nat.rec 0 (fun j prev ↦ 6 * prev + d j)
    have ha_step (j : ℕ) : a (j + 1) = 6 * a j + d j := rfl
    have ha_upper (j : ℕ) : a j + 1 ≤ 6 ^ j := by
      induction j with
      | zero => simp [a]
      | succ j ih =>
        have hd : d j ≤ 2 := by dsimp [d]; split_ifs <;> norm_num
        rw [ha_step j, pow_succ']; omega
    have hnested (j m : ℕ) (hjm : j ≤ m) :
        (Nat.cast (a j) : ℝ) / (6 : ℝ) ^ j ≤ (Nat.cast (a m) : ℝ) / (6 : ℝ) ^ m ∧
          ((Nat.cast (a m) : ℝ) + 1) / (6 : ℝ) ^ m ≤
            ((Nat.cast (a j) : ℝ) + 1) / (6 : ℝ) ^ j := by
      induction m, hjm using Nat.le_induction with
      | base => exact ⟨le_rfl, le_rfl⟩
      | succ m hjm ih =>
        have hd2 : d m ≤ 2 := by dsimp [d]; split_ifs <;> norm_num
        refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
        · rw [ha_step m, pow_succ', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) ≤ (6 : ℝ) ^ m from by positivity,
            show (0 : ℝ) ≤ (d m : ℝ) from by positivity]
        · rw [ha_step m, pow_succ', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) ≤ (6 : ℝ) ^ m from by positivity,
            show (d m : ℝ) ≤ 2 from by exact_mod_cast hd2]
    let t₀ : ℝ := (Nat.cast (a N) : ℝ) / (6 : ℝ) ^ N
    let t : Set.Icc (0 : ℝ) 1 := ⟨t₀, div_nonneg (by positivity) (by positivity),
      (div_le_one (by positivity)).mpr
        (by exact_mod_cast (Nat.le_add_right (a N) 1).trans (ha_upper N))⟩
    have heval_j (j : ℕ) (hj : j < N) : (r j : 𝕜) * y j t = ((|r j| : ℝ) : 𝕜) := by
      have hnest := hnested (j + 1) N hj
      have ht_lo : (6 * (Nat.cast (a j) : ℝ) + d j) / ((6 : ℝ) ^ j * 6) ≤ t₀ := by
        simpa [ha_step j, pow_succ] using hnest.1
      have ht_hi : t₀ ≤ (6 * (Nat.cast (a j) : ℝ) + d j + 1) / ((6 : ℝ) ^ j * 6) := by
        simpa [ha_step j, pow_succ, add_assoc] using (div_le_div_of_nonneg_right
          (by linarith : (Nat.cast (a N) : ℝ) ≤ Nat.cast (a N) + 1) (by positivity)).trans hnest.2
      let u : ℝ := 6 ^ j * t₀ - Nat.cast (a j)
      have hu_lo : (d j : ℝ) / 6 ≤ u := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (6 : ℝ) ^ j * 6)).mp ht_lo
        dsimp [u]; linarith
      have hu_hi : u ≤ ((d j : ℝ) + 1) / 6 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (6 : ℝ) ^ j * 6)).mp ht_hi
        dsimp [u]; linarith
      change (r j : 𝕜) * (bumpSaw (6 ^ j * t₀) : 𝕜) = ((|r j| : ℝ) : 𝕜)
      rw [show bumpSaw (6 ^ j * t₀) = bumpSaw u by
        rw [show 6 ^ j * t₀ = Nat.cast (a j) + u by dsimp [u]; ring, bumpSaw_nat_add],
          ← RCLike.ofReal_mul]
      congr 1
      by_cases hr : 0 ≤ r j
      · have hd0 : d j = 0 := ite_eq_left hr
        rw [hd0] at hu_lo hu_hi; norm_num at hu_lo hu_hi
        rw [bumpSaw_eq_one_of_mem_Icc hu_lo hu_hi, mul_one, abs_of_nonneg hr]
      · have hd2 : d j = 2 := ite_eq_right hr
        rw [hd2] at hu_lo hu_hi; norm_num at hu_lo hu_hi
        rw [bumpSaw_eq_neg_one_of_mem_Icc hu_lo hu_hi, mul_neg_one, abs_of_neg (lt_of_not_ge hr)]
    have hsum_eval : (∑ j ∈ Finset.range N, (r j : 𝕜) • y j) t =
        ((∑ j ∈ Finset.range N, |r j| : ℝ) : 𝕜) := by
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      push_cast; exact Finset.sum_congr rfl fun j hj ↦ heval_j j (Finset.mem_range.mp hj)
    have hnorm := ContinuousMap.norm_coe_le_norm (∑ j ∈ Finset.range N, (r j : 𝕜) • y j) t
    rwa [hsum_eval, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      at hnorm
  obtain ⟨T, c, hc, hT⟩ :=
    exists_clm_lp_one_lower_bound_of_real_l1_lower_bound y hy_norm zero_lt_one hlb
  exact RQuant_eq_two_of_embedsIso_l1
    ((embedsIso_iff_exists_clm_lower_bound (𝕜 := 𝕜)).mpr ⟨T, c, hc, hT⟩)

/-- Quantitative reflexivity invariant of `c`: `R(c) = 2` for `SequenceSpace.ConvergentSeq 𝕜`. -/
theorem RQuant_convergentSeq : RQuant 𝕜 (SequenceSpace.ConvergentSeq 𝕜) = 2 := by
  refine le_antisymm RQuant_le_two ?_
  let x : ℕ → SequenceSpace.ConvergentSeq 𝕜 := fun n ↦
    (2 : 𝕜) • (∑ i ∈ Finset.range (n + 1), SequenceSpace.cSingle 𝕜 i 1) -
      SequenceSpace.cConstOne 𝕜
  have hx_apply (n i : ℕ) : (x n).1 i = if i ≤ n then (1 : 𝕜) else -1 := by
    simp only [x, Submodule.coe_sub, Submodule.coe_smul, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, SequenceSpace.cConstOne_apply, smul_eq_mul]
    have hsum_i : (∑ j ∈ Finset.range (n + 1), SequenceSpace.cSingle 𝕜 j (1 : 𝕜)).1 i =
        if i ≤ n then (1 : 𝕜) else 0 := by
      rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
      by_cases hi : i ≤ n
      · rw [ite_eq_left hi, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim]; simp
      · rw [ite_eq_right hi, Finset.sum_eq_zero]
        intro j hj; have := Finset.mem_range.mp hj; simp [show i ≠ j by omega]
    rw [hsum_i]; split_ifs <;> norm_num
  have hx_norm (n : ℕ) : ‖x n‖ ≤ 1 := by
    change ‖(x n).1‖ ≤ 1
    refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    rw [hx_apply n i]; split_ifs <;> simp
  refine le_RQuant_of_witness hx_norm fun z hxz ↦ ?_
  rcases (convexBlockSubseq_iff 𝕜).mp hxz with ⟨k, w, _, _, _, hw1, hz⟩
  rw [ca_def]
  refine le_ciInf fun n ↦ ?_
  let j : ℕ := k (n + 1)
  have hzn_j : (z n).1 j = -1 := by
    rw [hz n, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      change (w n i : 𝕜) * (x i).1 j = -(w n i : 𝕜)
      rw [hx_apply i j, ite_eq_right (not_le.mpr (Finset.mem_Ico.mp hi).2), mul_neg_one],
      Finset.sum_neg_distrib, ← RCLike.ofReal_sum, hw1 n, RCLike.ofReal_one]
  have hzsucc_j : (z (n + 1)).1 j = 1 := by
    rw [hz (n + 1), Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      change (w (n + 1) i : 𝕜) * (x i).1 j = (w (n + 1) i : 𝕜)
      rw [hx_apply i j, ite_eq_left (Finset.mem_Ico.mp hi).1, mul_one],
      ← RCLike.ofReal_sum, hw1 (n + 1), RCLike.ofReal_one]
  have hdist : (2 : ℝ) ≤ ‖z n - z (n + 1)‖ := by
    have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (z n - z (n + 1)).1 j
    have hdiff : (z n - z (n + 1)).1 j = (-2 : 𝕜) := by
      change (z n).1 j - (z (n + 1)).1 j = (-2 : 𝕜); rw [hzn_j, hzsucc_j]; ring
    rwa [hdiff, norm_neg, RCLike.norm_ofNat] at hpt
  have hbdd : BddAbove (Set.range fun p : { k // n ≤ k } × { l // n ≤ l } ↦ ‖z p.1.1 - z p.2.1‖) :=
    ⟨2, fun _ ⟨p, hp⟩ ↦ hp ▸ (norm_sub_le _ _).trans
      (by linarith [hxz.norm_le hx_norm p.1.1, hxz.norm_le hx_norm p.2.1])⟩
  exact hdist.trans (le_ciSup hbdd (⟨n, le_rfl⟩, ⟨n + 1, Nat.le_succ n⟩))

/-- Two-sided quantitative reflexivity bounds for `c₀`: `1 ≤ R(c₀) ≤ 4 / 3`. -/
theorem one_le_RQuant_zeroAtInfty_and_le_four_thirds :
    1 ≤ RQuant 𝕜 C₀(ℕ, 𝕜) ∧ RQuant 𝕜 C₀(ℕ, 𝕜) ≤ 4 / 3 := by
  classical
  constructor
  · have hnot : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 C₀(ℕ, 𝕜)) :=
      fun h ↦ not_hasPropertyK_zeroAtInfty (hasPropertyK_of_surjective_inclusionInDoubleDual h)
    exact (NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive
      hnot).symm.trans_le weakClusterNoncompactness_closedBall_le_RQuant
  · refine RQuant_le_of_forall fun x hx ↦ ?_
    obtain ⟨u, _, φ₀, hφ₀_mono, hu_lim⟩ :=
      (isCompact_univ_pi fun _ : ℕ ↦ isCompact_closedBall (0 : 𝕜) 1).isSeqCompact
        (fun n i _ ↦ mem_closedBall_zero_iff.mpr
          ((ZeroAtInftyContinuousMap.norm_coe_le_norm (x n) i).trans (hx n)))
    let x' : ℕ → C₀(ℕ, 𝕜) := x ∘ φ₀
    have hx'_lim (i : ℕ) : Tendsto (fun n ↦ x' n i) atTop (𝓝 (u i)) :=
      (tendsto_pi_nhds.mp hu_lim) i
    have htail_cut (f : C₀(ℕ, 𝕜)) (ε : ℝ) (hε : 0 < ε) (m₀ : ℕ) :
        ∃ K > m₀, ∀ i ≥ K, ‖f i‖ < ε := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        (by rw [← Nat.cofinite_eq_atTop]; exact f.tendsto_cofinite : Tendsto f atTop (𝓝 0)) ε hε
      exact ⟨max N (m₀ + 1), by omega, fun i hi ↦ by
        simpa [dist_zero_right] using hN i ((le_max_left N (m₀ + 1)).trans hi)⟩
    have hnext (r : ℕ) (p : ℕ × ℕ) :
        ∃ q : ℕ × ℕ, p.1 < q.1 ∧ p.2 < q.2 ∧
          (∀ i < p.2, ‖x' q.1 i - u i‖ < 2⁻¹ ^ (r + 2)) ∧
          (∀ i ≥ q.2, ‖x' q.1 i‖ < 2⁻¹ ^ (r + 2)) := by
      choose N_fn hN_fn using fun i ↦
        Metric.tendsto_atTop.mp (hx'_lim i) (2⁻¹ ^ (r + 2)) (by positivity)
      let m : ℕ := max (p.1 + 1) ((Finset.range p.2).sup N_fn)
      obtain ⟨K, hK_gt, hK_tail⟩ := htail_cut (x' m) (2⁻¹ ^ (r + 2)) (by positivity) p.2
      refine ⟨(m, K), Nat.lt_of_lt_of_le (Nat.lt_succ_self p.1) (le_max_left _ _), hK_gt, ?_,
        hK_tail⟩
      · intro i hi; simpa [dist_eq_norm] using
          hN_fn i m ((Finset.le_sup (Finset.mem_range.mpr hi)).trans (le_max_right _ _))
    let k0 := Classical.choose (htail_cut (x' 0) (2⁻¹ ^ 1) (by positivity) 0)
    let state : ℕ → ℕ × ℕ := Nat.rec (0, k0) fun r prev ↦ Classical.choose (hnext r prev)
    let ψ : ℕ → ℕ := fun r ↦ (state r).1
    let k : ℕ → ℕ := fun r ↦ (state r).2
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦
      (Classical.choose_spec (hnext r (state r))).1
    have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun r ↦
      (Classical.choose_spec (hnext r (state r))).2.1
    let x'' : ℕ → C₀(ℕ, 𝕜) := x' ∘ ψ
    have hx''_coord (r i : ℕ) : ‖x'' r i‖ ≤ 1 :=
      (ZeroAtInftyContinuousMap.norm_coe_le_norm (x'' r) i).trans (hx (φ₀ (ψ r)))
    have hx''_tail (r : ℕ) : ∀ i ≥ k r, ‖x'' r i‖ < 2⁻¹ ^ (r + 1) := by
      cases r with
      | zero => exact (Classical.choose_spec (htail_cut (x' 0) (2⁻¹ ^ 1) (by positivity) 0)).2
      | succ r => exact (Classical.choose_spec (hnext r (state r))).2.2.2
    have hx''_prefix (r : ℕ) : ∀ i < k r, ‖x'' (r + 1) i - u i‖ < 2⁻¹ ^ (r + 2) :=
      (Classical.choose_spec (hnext r (state r))).2.2.1
    let z : ℕ → C₀(ℕ, 𝕜) := fun n ↦
      ((2 / 3 : ℝ) : 𝕜) • x'' (2 * n) + ((1 / 3 : ℝ) : 𝕜) • x'' (2 * n + 1)
    have hx''z : ConvexBlockSubseq 𝕜 x'' z := by
      have hIco (n : ℕ) : Finset.Ico (2 * n) (2 * (n + 1)) = {2 * n, 2 * n + 1} := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      refine (convexBlockSubseq_iff 𝕜).mpr ⟨fun n ↦ 2 * n,
        fun n i ↦ if i = 2 * n then 2 / 3 else 1 / 3, rfl,
        fun a b (hab : a < b) ↦ show 2 * a < 2 * b by omega,
        fun _ _ _ ↦ by dsimp; split_ifs <;> norm_num, fun n ↦ ?_, fun n ↦ ?_⟩
      · dsimp only
        rw [hIco n, Finset.sum_pair (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; norm_num
      · dsimp only
        rw [hIco n, Finset.sum_pair (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    refine ⟨z, (Subseq.of_strictMono x (hφ₀_mono.comp hψ_strict)).convexBlockSubseq.trans hx''z,
      le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hpow_lim : Tendsto (fun N : ℕ ↦ 2 * ((2⁻¹ : ℝ) ^ (2 * N + 1))) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (hgeom.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega :
        StrictMono (fun N : ℕ ↦ 2 * N + 1)).tendsto_atTop).const_mul 2
    obtain ⟨N, hN_eps⟩ := Metric.tendsto_atTop.mp hpow_lim ε hε
    have hN_le : 2 * ((2⁻¹ : ℝ) ^ (2 * N + 1)) < ε := by
      simpa [dist_zero_right, abs_of_nonneg (by positivity : 0 ≤ 2 * (2⁻¹ : ℝ) ^ (2 * N + 1))]
        using hN_eps N le_rfl
    refine (ca_le_of_forall_ge (c := 4 / 3 + 2 * (2⁻¹ : ℝ) ^ (2 * N + 1))
      ⟨N, fun n m hn hm ↦ ?_⟩).trans (by linarith)
    have hpair {a b : ℕ} (ha : N ≤ a) (hab : a < b) :
        ‖z a - z b‖ ≤ 4 / 3 + 2 * (2⁻¹ : ℝ) ^ (2 * N + 1) := by
      refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun i ↦ ?_
      change ‖z a i - z b i‖ ≤ 4 / 3 + 2 * (2⁻¹ : ℝ) ^ (2 * N + 1)
      have hpow_nn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (2 * N + 1) := by positivity
      have hpow {r : ℕ} (hr : 2 * N + 1 ≤ r) : (2⁻¹ : ℝ) ^ r ≤ (2⁻¹ : ℝ) ^ (2 * N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      have hz_app (r j : ℕ) :
          z r j = ((2 / 3 : ℝ) : 𝕜) * x'' (2 * r) j + ((1 / 3 : ℝ) : 𝕜) * x'' (2 * r + 1) j := rfl
      have h23 (v : 𝕜) : ‖((2 / 3 : ℝ) : 𝕜) * v‖ = 2 / 3 * ‖v‖ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
      have h13 (v : 𝕜) : ‖((1 / 3 : ℝ) : 𝕜) * v‖ = 1 / 3 * ‖v‖ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
      by_cases hi1 : i < k (2 * a)
      · have hda := hx''_prefix (2 * a) i hi1
        have hdb := hx''_prefix (2 * b) i (hi1.trans (hk_strict (by omega)))
        have hdecomp : z a i - z b i =
            ((2 / 3 : ℝ) : 𝕜) * x'' (2 * a) i - ((2 / 3 : ℝ) : 𝕜) * x'' (2 * b) i +
              (((1 / 3 : ℝ) : 𝕜) * (x'' (2 * a + 1) i - u i) -
                ((1 / 3 : ℝ) : 𝕜) * (x'' (2 * b + 1) i - u i)) := by
          rw [hz_app a i, hz_app b i]; ring
        have hbd : ‖z a i - z b i‖ ≤ ‖((2 / 3 : ℝ) : 𝕜) * x'' (2 * a) i‖ +
            ‖((2 / 3 : ℝ) : 𝕜) * x'' (2 * b) i‖ +
            (‖((1 / 3 : ℝ) : 𝕜) * (x'' (2 * a + 1) i - u i)‖ +
              ‖((1 / 3 : ℝ) : 𝕜) * (x'' (2 * b + 1) i - u i)‖) := by
          rw [hdecomp]
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
        rw [h23, h23, h13, h13] at hbd
        linarith [hx''_coord (2 * a) i, hx''_coord (2 * b) i,
          hpow (by omega : 2 * N + 1 ≤ 2 * a + 2), hpow (by omega : 2 * N + 1 ≤ 2 * b + 2)]
      · have hta := hx''_tail (2 * a) i (not_lt.mp hi1)
        by_cases hi2 : i < k (2 * a + 1)
        · have hbd : ‖z a i - z b i‖ ≤ ‖((2 / 3 : ℝ) : 𝕜) * x'' (2 * a) i‖ +
              (‖((1 / 3 : ℝ) : 𝕜) * x'' (2 * a + 1) i‖ +
                (‖((2 / 3 : ℝ) : 𝕜) * x'' (2 * b) i‖ +
                  ‖((1 / 3 : ℝ) : 𝕜) * x'' (2 * b + 1) i‖)) := by
            rw [hz_app a i, hz_app b i, add_sub_assoc]; exact (norm_add_le _ _).trans
              (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
          rw [h23, h13, h23, h13] at hbd
          linarith [hx''_coord (2 * a + 1) i, hx''_coord (2 * b) i, hx''_coord (2 * b + 1) i,
            hpow (by omega : 2 * N + 1 ≤ 2 * a + 1)]
        · have hta1 := hx''_tail (2 * a + 1) i (not_lt.mp hi2)
          have hbd : ‖z a i - z b i‖ ≤
              (‖((2 / 3 : ℝ) : 𝕜) * x'' (2 * a) i‖ + ‖((1 / 3 : ℝ) : 𝕜) * x'' (2 * a + 1) i‖) +
                (‖((2 / 3 : ℝ) : 𝕜) * x'' (2 * b) i‖ +
                  ‖((1 / 3 : ℝ) : 𝕜) * x'' (2 * b + 1) i‖) := by
            rw [hz_app a i, hz_app b i]
            exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
          rw [h23, h13, h23, h13] at hbd
          linarith [hx''_coord (2 * b) i, hx''_coord (2 * b + 1) i,
            hpow (by omega : 2 * N + 1 ≤ 2 * a + 1), hpow (by omega : 2 * N + 1 ≤ 2 * a + 2)]
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · exact hpair hn hnm
    · simp only [sub_self, norm_zero]; positivity
    · rw [norm_sub_rev]; exact hpair hm hmn

end Examples

section RosenthalAndDualL1

private def rosenthalClosedSet (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : ℕ → X) (a b : ℝ) : Set Descriptive.InfSubNat :=
  { N : Descriptive.InfSubNat | ∃ f : StrongDual 𝕜 X, ‖f‖ ≤ 1 ∧ ∀ k : ℕ,
    RCLike.re (f (x (N.enum (2 * k)))) ≤ a ∧ b ≤ RCLike.re (f (x (N.enum (2 * k + 1)))) }

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isClosed_rosenthalClosedSet (x : ℕ → X) (a b : ℝ) :
    IsClosed (rosenthalClosedSet 𝕜 x a b) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro N hN
  let K : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  let pickF : Descriptive.InfSubNat → WeakDual 𝕜 X := fun M ↦
    if h : M ∈ rosenthalClosedSet 𝕜 x a b then StrongDual.toWeakDual (Classical.choose h) else 0
  let F₀ : Filter Descriptive.InfSubNat := 𝓝 N ⊓ 𝓟 (rosenthalClosedSet 𝕜 x a b)
  have hF₀ : F₀.NeBot := mem_closure_iff_clusterPt.mp hN
  have hmap_K : F₀.map pickF ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, mem_map]
    refine Filter.mem_inf_of_right fun M hM ↦ ?_
    simp only [pickF, K, mem_preimage, mem_closedBall_zero_iff]
    rw [dite_eq_left hM, StrongDual.toStrongDual_toWeakDual]
    exact (Classical.choose_spec hM).1
  obtain ⟨g, hgK, hg_cl⟩ := (WeakDual.isCompact_closedBall 0 1).exists_clusterPt hmap_K
  let f₀ : StrongDual 𝕜 X := WeakDual.toStrongDual g
  have hf₀_norm : ‖f₀‖ ≤ 1 := by simpa [K, f₀, mem_closedBall_zero_iff] using hgK
  have hstep (idx : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ (M : Descriptive.InfSubNat) (hMS : M ∈ rosenthalClosedSet 𝕜 x a b),
        M.enum idx = N.enum idx ∧
        |RCLike.re (Classical.choose hMS (x (N.enum idx))) - RCLike.re (f₀ (x (N.enum idx)))| <
          ε := by
    have hU_open : IsOpen { M : Descriptive.InfSubNat | M.enum idx = N.enum idx } :=
      (isOpen_discrete {N.enum idx}).preimage (Descriptive.InfSubNat.continuous_enum idx)
    let V : Set (WeakDual 𝕜 X) := { h | ‖h (x (N.enum idx)) - g (x (N.enum idx))‖ < ε }
    have hV_open : IsOpen V := isOpen_lt
      ((WeakDual.eval_continuous (x (N.enum idx))).sub continuous_const).norm continuous_const
    obtain ⟨h, hhV, M, ⟨hMU, hMS⟩, rfl⟩ := hg_cl.nonempty_of_mem (Filter.inter_mem
      (Filter.mem_inf_of_left (hV_open.mem_nhds (by simp [V, hε])))
      (Filter.mem_inf_of_right (Filter.image_mem_map (Filter.inter_mem
        (Filter.mem_inf_of_left (hU_open.mem_nhds rfl)) (Filter.mem_inf_of_right Subset.rfl)))))
    refine ⟨M, hMS, hMU, ?_⟩
    have hhV' : ‖pickF M (x (N.enum idx)) - g (x (N.enum idx))‖ < ε := hhV
    rw [show pickF M = StrongDual.toWeakDual (Classical.choose hMS) by
      dsimp [pickF]; rw [dite_eq_left hMS]] at hhV'
    rw [← map_sub]; exact (RCLike.abs_re_le_norm _).trans_lt
      (by simpa [StrongDual.toWeakDual_apply, f₀] using hhV')
  refine ⟨f₀, hf₀_norm, fun k ↦ ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_,
      le_of_forall_pos_le_add fun ε hε ↦ ?_⟩⟩
  · obtain ⟨M, hMS, hMeq, hdiff⟩ := hstep (2 * k) ε hε
    have hreM : RCLike.re (Classical.choose hMS (x (N.enum (2 * k)))) ≤ a := by
      simpa [hMeq] using ((Classical.choose_spec hMS).2 k).1
    linarith [(abs_sub_lt_iff.mp hdiff).2]
  · obtain ⟨M, hMS, hMeq, hdiff⟩ := hstep (2 * k + 1) ε hε
    have hreM : b ≤ RCLike.re (Classical.choose hMS (x (N.enum (2 * k + 1)))) := by
      simpa [hMeq] using ((Classical.choose_spec hMS).2 k).2
    linarith [(abs_sub_lt_iff.mp hdiff).1]

private lemma not_infSubCube_subset_rosenthalClosedSet [CompleteSpace X]
    (hno : ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X)
    {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1) {a b : ℝ} (hab : a < b)
    (Y : Descriptive.InfSubNat) :
    ¬ Descriptive.infSubCube Y ⊆ rosenthalClosedSet 𝕜 x a b := by
  classical
  intro hsub
  let y : ℕ → X := fun m ↦ x (Y.enum (2 * m + 1))
  let w : ℕ → X := fun j ↦ ((2⁻¹ : ℝ) : 𝕜) • (y (2 * j) - y (2 * j + 1))
  have hw_norm (j : ℕ) : ‖w j‖ ≤ 1 :=
    norm_half_sub_le_one (hx (Y.enum (2 * (2 * j) + 1))) (hx (Y.enum (2 * (2 * j + 1) + 1)))
  have hlb : ∀ (N : ℕ) (r : ℕ → ℝ),
      ((b - a) / 2) * ∑ j ∈ Finset.range N, |r j| ≤
        ‖∑ j ∈ Finset.range N, (r j : 𝕜) • w j‖ := by
    intro N r
    let wantParity : ℕ → ℕ := fun m ↦
      if m % 2 = 0 then (if 0 ≤ r (m / 2) then 0 else 1)
      else (if 0 ≤ r (m / 2) then 1 else 0)
    have hwp_bounds (m : ℕ) : wantParity m = 0 ∨ wantParity m = 1 := by
      dsimp [wantParity]; split_ifs <;> simp
    let idx : ℕ → ℕ := Nat.rec (wantParity 0) fun m prev ↦
      if wantParity (m + 1) = wantParity m then prev + 2 else prev + 1
    have hidx_mod (m : ℕ) : idx m % 2 = wantParity m := by
      induction m with
      | zero => rcases hwp_bounds 0 with h | h <;> simp [idx, h]
      | succ m ih =>
        change (if wantParity (m + 1) = wantParity m then idx m + 2 else idx m + 1) % 2 =
          wantParity (m + 1)
        rcases hwp_bounds m with hm | hm <;> rcases hwp_bounds (m + 1) with hm1 | hm1 <;>
          split_ifs <;> omega
    let S : Set ℕ := { s : ℕ | (s = 0 ∧ wantParity 0 = 1) ∨ (∃ m, s = 2 * m + 1) ∨
      (∃ m, s = 2 * m + 2 ∧ (m + 1 < 2 * N → wantParity (m + 1) = wantParity m)) }
    have hS_inf : S.Infinite := (Set.Ici_infinite (4 * N + 1)).mono fun s hs ↦ by
      change 4 * N + 1 ≤ s at hs
      rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · cases k with
        | zero => exact absurd hs (by omega)
        | succ m => exact Or.inr (Or.inr ⟨m, by ring, fun hlt ↦ absurd hlt (by omega)⟩)
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
    let Sinf : Descriptive.InfSubNat := ⟨S, hS_inf⟩
    have hcount (m : ℕ) (hm : m < 2 * N) : Nat.count (· ∈ Sinf) (2 * m + 1) = idx m := by
      induction m with
      | zero =>
        rw [Nat.mul_zero, zero_add, Nat.count_succ, Nat.count_zero, zero_add]
        have h0_iff : 0 ∈ Sinf ↔ wantParity 0 = 1 := by
          change 0 ∈ S ↔ wantParity 0 = 1
          simp only [S, mem_ofPred_eq, true_and, or_iff_left_iff_imp]
          rintro (⟨k, hk⟩ | ⟨k, hk, _⟩) <;> omega
        rcases hwp_bounds 0 with h0 | h0
        · rw [ite_eq_right (mt h0_iff.mp (by omega))]; exact h0.symm
        · rw [ite_eq_left (h0_iff.mpr h0)]; exact h0.symm
      | succ m ih =>
        have hodd : 2 * m + 1 ∈ Sinf := show 2 * m + 1 ∈ S from Or.inr (Or.inl ⟨m, rfl⟩)
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Nat.count_succ, Nat.count_succ,
          ih (by omega), ite_eq_left hodd]
        have heven_iff : 2 * m + 2 ∈ Sinf ↔ wantParity (m + 1) = wantParity m := by
          change 2 * m + 2 ∈ S ↔ wantParity (m + 1) = wantParity m
          simp only [S, mem_ofPred_eq]
          refine ⟨?_, fun hwp ↦ Or.inr (Or.inr ⟨m, rfl, fun _ ↦ hwp⟩)⟩
          rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨k, hk, hwp⟩) <;> try omega
          obtain rfl : k = m := by omega
          exact hwp hm
        change idx m + 1 + (if 2 * m + 2 ∈ Sinf then 1 else 0) =
          if wantParity (m + 1) = wantParity m then idx m + 2 else idx m + 1
        by_cases hwp : wantParity (m + 1) = wantParity m
        · rw [ite_eq_left (heven_iff.mpr hwp), ite_eq_left hwp]
        · rw [ite_eq_right (mt heven_iff.mp hwp), ite_eq_right hwp, add_zero]
    have hSinf_enum (m : ℕ) (hm : m < 2 * N) : Sinf.enum (idx m) = 2 * m + 1 := by
      have hodd : 2 * m + 1 ∈ Sinf := show 2 * m + 1 ∈ S from Or.inr (Or.inl ⟨m, rfl⟩)
      rw [Descriptive.InfSubNat.enum_def, ← hcount m hm]; exact Nat.nth_count hodd
    let M : Descriptive.InfSubNat := Descriptive.infSubCubeMap Y Sinf
    obtain ⟨f, hf_norm, hf_ab⟩ := hsub (Descriptive.infSubCubeMap_mem_infSubCube Y Sinf)
    have hy_le (m : ℕ) (hm : m < 2 * N) (hwp : wantParity m = 0) : RCLike.re (f (y m)) ≤ a := by
      have hid : idx m = 2 * (idx m / 2) := by have := (hidx_mod m).trans hwp; omega
      simpa [y, Descriptive.enum_infSubCubeMap, ← hid, hSinf_enum m hm] using (hf_ab (idx m / 2)).1
    have hy_ge (m : ℕ) (hm : m < 2 * N) (hwp : wantParity m = 1) : b ≤ RCLike.re (f (y m)) := by
      have hid : idx m = 2 * (idx m / 2) + 1 := by have := (hidx_mod m).trans hwp; omega
      simpa [y, Descriptive.enum_infSubCubeMap, ← hid, hSinf_enum m hm] using (hf_ab (idx m / 2)).2
    have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
        ((b - a) / 2) * |r j| ≤ -(r j * RCLike.re (f (w j))) := by
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hfw : RCLike.re (f (w j)) =
          (2⁻¹ : ℝ) * (RCLike.re (f (y (2 * j))) - RCLike.re (f (y (2 * j + 1)))) := by
        simp only [w, map_smul, map_sub, smul_eq_mul, RCLike.re_ofReal_mul]
      have hj2 : (2 * j + 1) / 2 = j := by omega
      by_cases hr : 0 ≤ r j
      · have h1 := hy_le (2 * j) (by omega) (by simp [wantParity, hr])
        have h2 := hy_ge (2 * j + 1) (by omega) (by simp [wantParity, hj2, hr])
        rw [abs_of_nonneg hr]; nlinarith
      · have h1 := hy_ge (2 * j) (by omega) (by simp [wantParity, hr])
        have h2 := hy_le (2 * j + 1) (by omega) (by simp [wantParity, hj2, hr])
        rw [abs_of_neg (lt_of_not_ge hr)]; nlinarith
    have hsum : ((b - a) / 2) * ∑ j ∈ Finset.range N, |r j| ≤
        -RCLike.re (f (∑ j ∈ Finset.range N, (r j : 𝕜) • w j)) := by
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum hterm).trans_eq ?_
      simp only [map_sum, map_smul, smul_eq_mul, RCLike.re_ofReal_mul, Finset.sum_neg_distrib]
    exact hsum.trans ((neg_le.mp (abs_le.mp (RCLike.abs_re_le_norm _)).1).trans
      ((f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf_norm)))
  obtain ⟨T, c, hc, hT⟩ := exists_clm_lp_one_lower_bound_of_real_l1_lower_bound w hw_norm
    (by linarith : 0 < (b - a) / 2) hlb
  exact hno ((embedsIso_iff_exists_clm_lower_bound (𝕜 := 𝕜)).mpr ⟨T, c, hc, hT⟩)

/-- **Rosenthal's `ℓ₁` dichotomy**: if a Banach space `X` over `ℝ` or `ℂ` contains no subspace
isomorphic to `ℓ₁`, then every bounded sequence in `X` admits a weakly Cauchy subsequence. -/
theorem rosenthal_l1_dichotomy [CompleteSpace X]
    (hno : ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X)
    (x : ℕ → X) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : StrongDual 𝕜 X, CauchySeq (fun n ↦ f (x (φ n))) := by
  classical
  have : Nonempty { p : ℚ × ℚ // p.1 < p.2 } := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat { p : ℚ × ℚ // p.1 < p.2 }
  have hGP (n : ℕ) (U : Descriptive.InfSubNat) :
      ∃ V : Descriptive.InfSubNat, (V : Set ℕ) ⊆ (U : Set ℕ) ∧
        (Descriptive.infSubCube V ⊆ rosenthalClosedSet 𝕜 x (q n).1.1 (q n).1.2 ∨
          Descriptive.infSubCube V ⊆ (rosenthalClosedSet 𝕜 x (q n).1.1 (q n).1.2)ᶜ) :=
    (isClosed_rosenthalClosedSet (𝕜 := 𝕜) x (q n).1.1
      (q n).1.2).measurableSet.exists_infSubCube_subset_or_subset_compl U
  let Y : ℕ → Descriptive.InfSubNat :=
    Nat.rec Descriptive.InfSubNat.univ fun n prev ↦ Classical.choose (hGP n prev)
  have hY_compl (n : ℕ) :
      Descriptive.infSubCube (Y (n + 1)) ⊆ (rosenthalClosedSet 𝕜 x (q n).1.1 (q n).1.2)ᶜ :=
    (Classical.choose_spec (hGP n (Y n))).2.resolve_left fun hbad ↦
      not_infSubCube_subset_rosenthalClosedSet hno hx (by exact_mod_cast (q n).2) _ hbad
  have hY_mono {m n : ℕ} (hmn : m ≤ n) : ∀ {s : ℕ}, s ∈ Y n → s ∈ Y m := by
    induction n, hmn using Nat.le_induction with
    | base => exact fun h ↦ h
    | succ k _ ih => exact fun h ↦ ih ((Classical.choose_spec (hGP k (Y k))).1 h)
  let φ : ℕ → ℕ := Nat.rec (Y 0).min fun n prev ↦ ((Y (n + 1)).dropUpTo prev).min
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (Descriptive.InfSubNat.mem_dropUpTo_iff.mp ((Y (n + 1)).dropUpTo (φ n)).min_mem).2
  have hφ_mem (n k : ℕ) (hnk : n ≤ k) : φ k ∈ Y n := by
    induction k, hnk using Nat.le_induction with
    | base =>
      cases n with
      | zero => exact (Y 0).min_mem
      | succ m =>
        exact (Descriptive.InfSubNat.mem_dropUpTo_iff.mp ((Y (m + 1)).dropUpTo (φ m)).min_mem).1
    | succ k _ _ =>
      exact hY_mono (m := n) (n := k + 1) (by omega)
        (Descriptive.InfSubNat.mem_dropUpTo_iff.mp ((Y (k + 1)).dropUpTo (φ k)).min_mem).1
  let Z : Descriptive.InfSubNat := Descriptive.InfSubNat.ofStrictMono φ hφ_strict
  have hre_cau (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) :
      CauchySeq (fun k ↦ RCLike.re (f (x (φ k)))) := by
    let u : ℕ → ℝ := fun k ↦ RCLike.re (f (x (φ k)))
    have hu_abs (k : ℕ) : |u k| ≤ 1 := (RCLike.abs_re_le_norm _).trans ((f.le_opNorm _).trans
      ((mul_le_mul hf (hx (φ k)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
    have hu_bdd_le : IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨1, eventually_atTop.mpr ⟨0, fun k _ ↦ (abs_le.mp (hu_abs k)).2⟩⟩
    have hu_bdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
      ⟨-1, eventually_atTop.mpr ⟨0, fun k _ ↦ (abs_le.mp (hu_abs k)).1⟩⟩
    by_contra hnot_cau
    have hlt : Filter.liminf u atTop < Filter.limsup u atTop := lt_of_le_of_ne
      (Filter.liminf_le_limsup hu_bdd_le hu_bdd_ge)
      fun heq ↦ hnot_cau (tendsto_of_liminf_eq_limsup heq rfl hu_bdd_le hu_bdd_ge).cauchySeq
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    obtain ⟨n, hn⟩ := hq_surj ⟨(a, b), Rat.cast_lt.mp hb1⟩
    have hpick_even (N : ℕ) : ∃ m ≥ N, u m < (a : ℝ) := (Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_liminf_lt hu_bdd_le.isCoboundedUnder_ge ha1)) N
    have hpick_odd (N : ℕ) : ∃ m ≥ N, (b : ℝ) < u m := (Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_lt_limsup hu_bdd_ge.isCoboundedUnder_le hb2)) N
    let m : ℕ → ℕ := Nat.rec (Classical.choose (hpick_even (n + 1))) fun k prev ↦
      if k % 2 = 0 then Classical.choose (hpick_odd (prev + 1))
      else Classical.choose (hpick_even (prev + 1))
    have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
      change m k < if k % 2 = 0 then Classical.choose (hpick_odd (m k + 1))
        else Classical.choose (hpick_even (m k + 1))
      split_ifs
      · exact (Classical.choose_spec (hpick_odd (m k + 1))).1
      · exact (Classical.choose_spec (hpick_even (m k + 1))).1
    have hm_ge (k : ℕ) : n + 1 ≤ m k :=
      ((Classical.choose_spec (hpick_even (n + 1))).1).trans (hm_strict.monotone (Nat.zero_le k))
    have hm_even (k : ℕ) : u (m (2 * k)) < (a : ℝ) := by
      cases k with
      | zero => exact (Classical.choose_spec (hpick_even (n + 1))).2
      | succ k =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
        change u (if (2 * k + 1) % 2 = 0 then _ else _) < (a : ℝ)
        rw [ite_eq_right (by omega)]
        exact (Classical.choose_spec (hpick_even (m (2 * k + 1) + 1))).2
    have hm_odd (k : ℕ) : (b : ℝ) < u (m (2 * k + 1)) := by
      change (b : ℝ) < u (if (2 * k) % 2 = 0 then _ else _)
      rw [ite_eq_left (by omega)]
      exact (Classical.choose_spec (hpick_odd (m (2 * k) + 1))).2
    let ψ : ℕ → ℕ := fun k ↦ m k - (n + 1)
    let Zshift := (Descriptive.shiftMap^[n + 1]) Z
    have hψ_strict : StrictMono ψ := fun {j k} hjk ↦ by
      dsimp [ψ]; have := hm_ge j; have := hm_strict hjk; omega
    let W := Descriptive.infSubCubeMap Zshift (Descriptive.InfSubNat.ofStrictMono ψ hψ_strict)
    have hZ_enum : Z.enum = φ := Descriptive.InfSubNat.enum_ofStrictMono φ hφ_strict
    have hZshift_mem : Zshift ∈ Descriptive.infSubCube (Y (n + 1)) := by
      rw [Descriptive.mem_infSubCube_iff]
      intro s hs; obtain ⟨i, hi⟩ := Zshift.mem_iff_exists_enum_eq.mp hs
      rw [← hi, Descriptive.enum_iterate_shiftMap, hZ_enum]
      exact hφ_mem (n + 1) (n + 1 + i) (Nat.le_add_right _ _)
    have hW_in_S : W ∈ rosenthalClosedSet 𝕜 x (q n).1.1 (q n).1.2 := by
      refine ⟨f, hf, fun k ↦ ?_⟩
      have hW_enum (idx : ℕ) : W.enum idx = φ (m idx) := by
        rw [Descriptive.enum_infSubCubeMap, Descriptive.InfSubNat.enum_ofStrictMono,
          Descriptive.enum_iterate_shiftMap, hZ_enum,
          show n + 1 + ψ idx = m idx by dsimp [ψ]; have := hm_ge idx; omega]
      rw [congrArg (fun p : { p : ℚ × ℚ // p.1 < p.2 } ↦ p.1) hn, hW_enum (2 * k),
        hW_enum (2 * k + 1)]
      exact ⟨(hm_even k).le, (hm_odd k).le⟩
    exact hY_compl n ((Descriptive.infSubCube_mono (Descriptive.mem_infSubCube_iff.mp hZshift_mem))
      (Descriptive.infSubCubeMap_mem_infSubCube Zshift _)) hW_in_S
  refine ⟨φ, hφ_strict, fun f ↦ ?_⟩
  have hre_all (g : StrongDual 𝕜 X) : CauchySeq (fun k ↦ RCLike.re (g (x (φ k)))) := by
    by_cases hg0 : g = 0
    · simp [hg0, cauchySeq_const]
    · have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      let g₀ : StrongDual 𝕜 X := ((‖g‖⁻¹ : ℝ) : 𝕜) • g
      have hg₀_norm : ‖g₀‖ ≤ 1 := by
        dsimp [g₀]; rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm_pos.ne']
      rw [show (fun k ↦ RCLike.re (g (x (φ k)))) = fun k ↦ ‖g‖ * RCLike.re (g₀ (x (φ k))) from
        funext fun k ↦ by
          simp only [g₀, smul_apply, smul_eq_mul, RCLike.re_ofReal_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]]
      exact (‖g‖ • ContinuousLinearMap.id ℝ ℝ).uniformContinuous.comp_cauchySeq
        (hre_cau g₀ hg₀_norm)
  have hcau_im : CauchySeq (fun k ↦ RCLike.im (f (x (φ k)))) := by
    rw [show (fun k ↦ RCLike.im (f (x (φ k)))) =
        fun k ↦ RCLike.re (((-RCLike.I : 𝕜) • f) (x (φ k))) from funext fun k ↦ by
      simp only [smul_apply, smul_eq_mul, neg_mul, map_neg, RCLike.I_mul_re, neg_neg]]
    exact hre_all ((-RCLike.I : 𝕜) • f)
  rw [show (fun k ↦ f (x (φ k))) =
      fun k ↦ (RCLike.re (f (x (φ k))) : 𝕜) + (RCLike.im (f (x (φ k))) : 𝕜) * RCLike.I from
    funext fun k ↦ (RCLike.re_add_im _).symm]
  exact ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).uniformContinuous.comp_cauchySeq (hre_all f)).add
    (((ContinuousLinearMap.mul 𝕜 𝕜).flip (RCLike.I : 𝕜)).uniformContinuous.comp_cauchySeq
      ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).uniformContinuous.comp_cauchySeq hcau_im))

/-- If a Banach space `X` over `ℝ` or `ℂ` contains no subspace isomorphic to `ℓ₁`, then
`limsup ‖f_n‖ ≤ 2 β((f_n))` for every weak* null `(f_n)` in `X*`. -/
theorem limsup_norm_le_two_mul_beta_of_not_embedsIso_l1 [CompleteSpace X]
    (hno : ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X)
    {f : ℕ → StrongDual 𝕜 X} (hfw : IsWeakStarNull 𝕜 f) :
    Filter.limsup (fun n ↦ ‖f n‖) atTop ≤ 2 * beta 𝕜 f := by
  classical
  refine le_of_pos_lt_le (mul_nonneg (by norm_num) (beta_nonneg f)) fun c hc_pos hc_lt ↦ ?_
  obtain ⟨M, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
  have hpick1 (N : ℕ) : ∃ n ≥ N, c < ‖f n‖ := (Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun _ ↦ norm_nonneg _)) hc_lt)) N
  let φ₁ : ℕ → ℕ := Nat.rec (Classical.choose (hpick1 0))
    fun _ prev ↦ Classical.choose (hpick1 (prev + 1))
  have hφ₁_strict : StrictMono φ₁ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hpick1 (φ₁ n + 1))).1
  have hφ₁_gt (n : ℕ) : c < ‖f (φ₁ n)‖ := by
    cases n with
    | zero => exact (Classical.choose_spec (hpick1 0)).2
    | succ m => exact (Classical.choose_spec (hpick1 (φ₁ m + 1))).2
  have hchoose_x (n : ℕ) : ∃ x : X, ‖x‖ ≤ 1 ∧ c < ‖f (φ₁ n) x‖ := by
    by_contra hno_x; push Not at hno_x
    have hle : ‖f (φ₁ n)‖ ≤ c := ContinuousLinearMap.opNorm_le_bound _ hc_pos.le fun v ↦ by
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : X := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
        have hfu := hno_x u (by
          dsimp [u]; rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
            inv_mul_cancel₀ hv_pos.ne'])
        rw [show ‖f (φ₁ n) u‖ = ‖v‖⁻¹ * ‖f (φ₁ n) v‖ by
          dsimp [u]; rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]]
          at hfu
        calc ‖f (φ₁ n) v‖ = ‖v‖ * (‖v‖⁻¹ * ‖f (φ₁ n) v‖) := by field_simp [hv_pos.ne']
          _ ≤ c * ‖v‖ := by rw [mul_comm c]; exact mul_le_mul_of_nonneg_left hfu hv_pos.le
    linarith [hφ₁_gt n]
  choose x₀ hx₀_norm hx₀_gt using hchoose_x
  obtain ⟨φ₂, hφ₂_strict, hcau⟩ := rosenthal_l1_dichotomy hno x₀ hx₀_norm
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_strict : StrictMono ψ := hφ₁_strict.comp hφ₂_strict
  let x : ℕ → X := x₀ ∘ φ₂
  suffices hε : ∀ ε : ℝ, 0 < ε → (c - ε) / 2 ≤ beta 𝕜 f by
    linarith [(le_of_forall_pos_le_add fun δ hδ ↦ by
      linarith [hε (2 * δ) (by positivity)] : c / 2 ≤ beta 𝕜 f)]
  intro ε hε
  have hpick_k (N m : ℕ) : ∃ k ≥ N, ‖f (ψ k) (x m)‖ < ε := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ((isWeakStarNull_iff_forall_eval 𝕜).mp
      (hfw.subseq (Subseq.of_strictMono f hψ_strict)) (x m)) ε hε
    exact ⟨max N K, le_max_left _ _,
      by simpa [dist_zero_right] using hK (max N K) (le_max_right _ _)⟩
  let k : ℕ → ℕ := Nat.rec (Classical.choose (hpick_k 0 0)) fun n prev ↦
    Classical.choose (hpick_k (max (2 * (n + 1)) (prev + 1)) (2 * (n + 1)))
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun n ↦
    (le_max_right _ _).trans ((Classical.choose_spec
      (hpick_k (max (2 * (n + 1)) (k n + 1)) (2 * (n + 1)))).1)
  have hk_ge (n : ℕ) : 2 * n ≤ k n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      exact (le_max_left _ _).trans
        (Classical.choose_spec (hpick_k (max (2 * (m + 1)) (k m + 1)) (2 * (m + 1)))).1
  have hk_eps (n : ℕ) : ‖f (ψ (k n)) (x (2 * n))‖ < ε := by
    cases n with
    | zero => exact (Classical.choose_spec (hpick_k 0 0)).2
    | succ m =>
      exact (Classical.choose_spec (hpick_k (max (2 * (m + 1)) (k m + 1)) (2 * (m + 1)))).2
  let y : ℕ → X := fun n ↦ ((2⁻¹ : ℝ) : 𝕜) • (x (k n) - x (2 * n))
  have hy_norm (n : ℕ) : ‖y n‖ ≤ 1 :=
    norm_half_sub_le_one (hx₀_norm (φ₂ (k n))) (hx₀_norm (φ₂ (2 * n)))
  have hy_weak : IsWeakNull 𝕜 y := by
    rw [isWeakNull_iff_forall_eval]; intro g; rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcau g) δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN (k n) ((by omega : N ≤ 2 * n).trans (hk_ge n)) (2 * n) (by omega)
    rw [dist_eq_norm] at hlt; change ‖g (x (k n)) - g (x (2 * n))‖ < δ at hlt
    rw [dist_zero_right]; dsimp [y]
    rw [map_smul, map_sub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]; linarith
  let z : ℕ → X := fun m ↦ if h : ∃ n, ψ (k n) = m then y (Classical.choose h) else 0
  have hz_norm (m : ℕ) : ‖z m‖ ≤ 1 := by dsimp [z]; split_ifs; exacts [hy_norm _, by simp]
  have hz_weak : IsWeakNull 𝕜 z := by
    rw [isWeakNull_iff_forall_eval]; intro g; rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((isWeakNull_iff_forall_eval 𝕜).mp hy_weak g) δ hδ
    refine ⟨ψ (k N) + 1, fun m hm ↦ ?_⟩
    rw [dist_zero_right]; dsimp [z]
    split_ifs with hex
    · have hn_eq : ψ (k (Classical.choose hex)) = m := Classical.choose_spec hex
      have hgt : (ψ ∘ k) N < (ψ ∘ k) (Classical.choose hex) := by dsimp; omega
      simpa [dist_zero_right] using hN _ ((hψ_strict.comp hk_strict).lt_iff_lt.mp hgt).le
    · simpa using hδ
  have hfz (n : ℕ) : (c - ε) / 2 ≤ ‖f (ψ (k n)) (z (ψ (k n)))‖ := by
    have hex : ∃ m, ψ (k m) = ψ (k n) := ⟨n, rfl⟩
    rw [show z (ψ (k n)) = y n by
      dsimp only [z]; rw [dite_eq_left hex,
        (hψ_strict.comp hk_strict).injective (Classical.choose_spec hex)]]
    dsimp [y]
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), map_sub]
    have htri : ‖f (ψ (k n)) (x (k n))‖ ≤
        ‖f (ψ (k n)) (x (k n)) - f (ψ (k n)) (x (2 * n))‖ + ‖f (ψ (k n)) (x (2 * n))‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (f (ψ (k n)) (x (k n)) - f (ψ (k n)) (x (2 * n))) (f (ψ (k n)) (x (2 * n)))
    have hgt : c < ‖f (ψ (k n)) (x (k n))‖ := hx₀_gt (φ₂ (k n))
    have hlt := lt_trans (hgt.trans_le htri) (add_lt_add_of_le_of_lt le_rfl (hk_eps n))
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hlt.le) (by positivity)
  have hfreq_z : ∃ᶠ m in atTop, (c - ε) / 2 ≤ ‖f m (z m)‖ :=
    Filter.frequently_atTop.mpr fun N ↦ ⟨ψ (k N), (hψ_strict.comp hk_strict).id_le N, hfz N⟩
  have hbdd_z : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ ‖f m (z m)‖) :=
    ⟨M, eventually_atTop.mpr ⟨0, fun m _ ↦ ((f m).le_opNorm (z m)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hz_norm m)).trans (hf_bd m))⟩⟩
  exact (Filter.le_limsup_of_frequently_le hfreq_z hbdd_z).trans
    (le_beta_of_witness hf_bd hz_norm hz_weak)

private lemma ca_le_two_mul_limsup_norm_of_bdd {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    ca f ≤ 2 * Filter.limsup (fun n ↦ ‖f n‖) atTop := by
  suffices h : ∀ c : ℝ, Filter.limsup (fun n ↦ ‖f n‖) atTop < c → ca f ≤ 2 * c by
    by_contra hlt; push Not at hlt
    have h1 := h ((ca f / 2 + Filter.limsup (fun n ↦ ‖f n‖) atTop) / 2) (by linarith); linarith
  intro c hc
  have hbdd_b : BddBelow { a : ℝ | ∀ᶠ n in atTop, ‖f n‖ ≤ a } :=
    ⟨0, fun a ha ↦ by obtain ⟨n, hn⟩ := ha.exists; exact (norm_nonneg _).trans hn⟩
  rw [Filter.limsup_eq] at hc
  obtain ⟨a, ha, hac⟩ := (csInf_lt_iff hbdd_b ⟨M, Eventually.of_forall hf⟩).mp hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  refine (ca_le_of_forall_ge ⟨N, fun k l hk hl ↦ (norm_sub_le _ _).trans
      ((add_le_add (hN k hk) (hN l hl)).trans_eq (two_mul a).symm)⟩).trans (by linarith)

/-- **Dual `ℓ₁`-exclusion inequality**: if a Banach space `X` over `ℝ` or `ℂ` contains no
subspace isomorphic to `ℓ₁`, then `R(X*) ≤ 8 K₂(X)`. -/
theorem RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1 [CompleteSpace X]
    (hno : ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X) :
    RQuant 𝕜 (StrongDual 𝕜 X) ≤ 8 * K2 𝕜 X := by
  refine le_of_pos_lt_le (mul_nonneg (by norm_num) K2_nonneg) fun c _ hc_lt ↦ ?_
  obtain ⟨f, hf_bd, hf_cbs⟩ := exists_seq_of_lt_RQuant hc_lt
  obtain ⟨h, hfh, f₀, hf₀⟩ := bourgain_pfitzner_weakStar_convexBlockCompact hno hf_bd
  have hh_bd (n : ℕ) : ‖h n‖ ≤ 1 := hfh.norm_le hf_bd n
  have hf₀_norm : ‖f₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound f₀ zero_le_one fun v ↦ by
    rw [one_mul]; exact le_of_tendsto ((isWeakStarTendsto_iff_forall_eval 𝕜).mp hf₀ v).norm
      (Eventually.of_forall fun n ↦ (h n).le_opNorm v |>.trans
        (mul_le_of_le_one_left (norm_nonneg v) (hh_bd n)))
  let h' : ℕ → StrongDual 𝕜 X := fun n ↦ ((2⁻¹ : ℝ) : 𝕜) • (h n - f₀)
  have hh'_bd (n : ℕ) : ‖h' n‖ ≤ 1 := norm_half_sub_le_one (hh_bd n) hf₀_norm
  have hh'_w : IsWeakStarNull 𝕜 h' := hf₀.sub_const.smul ((2⁻¹ : ℝ) : 𝕜)
  have hc8 : c / 8 ≤ K2 𝕜 X := by
    refine le_K2_of_witness hh'_bd hh'_w fun g' hg' ↦ ?_
    let g : ℕ → StrongDual 𝕜 X := fun n ↦ (2 : 𝕜) • g' n + f₀
    have hhg : ConvexBlockSubseq 𝕜 h g := by
      have hg0 := hg'.smul (2 : 𝕜)
      rw [show (fun n ↦ (2 : 𝕜) • h' n) = fun n ↦ h n - f₀ from funext fun n ↦ by
        ext v; simp only [h', smul_apply, smul_eq_mul, ← mul_assoc]
        rw [show (2 : 𝕜) * ((2⁻¹ : ℝ) : 𝕜) = 1 by
          rw [← RCLike.ofReal_ofNat, ← RCLike.ofReal_mul]; norm_num, one_mul]] at hg0
      have hg1 := hg0.sub_const (-f₀)
      rwa [show (fun n ↦ h n - f₀ - -f₀) = h by ext n v; simp,
        show (fun n ↦ (2 : 𝕜) • g' n - -f₀) = g by ext n v; simp [g]] at hg1
    have hca_lt : c < ca g := hf_cbs g (hfh.trans hhg)
    have hca_eq : ca g = 2 * ca g' := by rw [← ca_sub_const g f₀,
      show (fun n ↦ g n - f₀) = fun n ↦ (2 : 𝕜) • g' n by ext n v; simp [g], ca_smul]; norm_num
    linarith [ca_le_two_mul_limsup_norm_of_bdd (hg'.norm_le hh'_bd),
      limsup_norm_le_two_mul_beta_of_not_embedsIso_l1 hno (hh'_w.convexBlockSubseq hg')]
  linarith

end RosenthalAndDualL1

end Papers.arxiv_2102_00857
