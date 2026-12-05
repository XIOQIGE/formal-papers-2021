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
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2102_00857.InvariantAPIs

import PaperLib.Analysis.NormedSpace.SeparableSmoothDual
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Tail-Convex Weak Compactness and Angosto–Cascales Inequalities

Formalizes tail-convex characterizations of relative weak compactness (Ülger,
Diestel–Ruess–Schachermayer, convex block subsequences) and the Angosto–Cascales inequalities
`wck_X(A) ≤ wk_X(A) ≤ γ_X(A) ≤ 2 wck_X(A)`.

## Main declarations
* `tfae_isCompact_closure_toWeakSpace_drs` (Lemma 2.2),
  `tfae_isCompact_closure_toWeakSpace_cbs` (Lemma 4.1),
  `isCompact_closure_toWeakSpace_iff_ulger` (Lemma 2.1).
* `weakNoncompactness_le_gammaQuant`, `gammaQuant_le_two_mul_weakClusterNoncompactness`,
  `angosto_cascales_inequalities`.

## Source correspondence
- `main.tex:159-172` (Lemmas 2.1 and 2.2): `isCompact_closure_toWeakSpace_iff_ulger`,
  `tfae_isCompact_closure_toWeakSpace_drs`.
- `main.tex:186` (`[AC, Thm 2.3]`): Angosto–Cascales inequalities.
- `main.tex:350-357` (Lemma 4.1): `tfae_isCompact_closure_toWeakSpace_cbs`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section SharedHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma bddAbove_wck_set {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {S : Set E} (hS : Bornology.IsBounded S) :
    BddAbove { d : ℝ | ∃ u : ℕ → E, (∀ n, u n ∈ S) ∧
      d = Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 u)
        (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 E)) } := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
  refine ⟨max R 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Φ, hΦ⟩ := NormedSpace.nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hS hu
  have hΦS := NormedSpace.weakStarClusterPtsBidual_subset_weakStarClosureBidual hu hΦ
  have h0 : (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) ∈
      Set.range (NormedSpace.inclusionInDoubleDual 𝕜 E) := ⟨0, map_zero _⟩
  exact (Metric.infSetDist_le_dist_of_mem hΦ h0).trans ((dist_zero_right Φ).trans_le
    ((NormedSpace.norm_le_of_mem_weakStarClosureBidual hR hΦS).trans (le_max_left R 0)))

private lemma exists_dual_norm_le_one_eval_bidual {E : Type*} [NormedAddCommGroup E]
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
    intro y _
    rw [hΨ_ann (J y) ⟨y, rfl⟩, norm_zero]
    exact hδ₂
  have hΨ_cl : StrongDual.toWeakDual Ψ ∈
      closure (NormedSpace.inclusionInDoubleDualWeak 𝕜 (StrongDual 𝕜 E) ''
        (toWeakSpace 𝕜 (StrongDual 𝕜 E) '' Metric.closedBall 0 1)) := by
    rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one]
    exact mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))).mpr hΨ_norm
  obtain ⟨_, ⟨hΛV, _, ⟨f, hf_ball, rfl⟩, rfl⟩⟩ := _root_.mem_closure_iff.mp hΨ_cl V hV_open hΨV
  refine ⟨f, mem_closedBall_zero_iff.mp hf_ball, ?_, fun y hy ↦ ?_⟩
  · simpa [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply] using hΛV.1
  · have hΛy := mem_iInter.mp (mem_iInter.mp hΛV.2 y) hy
    simpa [J, NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      NormedSpace.dual_def] using hΛy

end SharedHelpers

section TailConvex

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Mazur's lemma (convex block form)**: every weakly convergent sequence in a real or complex
normed space admits a convex block subsequence converging in norm to the same limit. -/
theorem exists_convexBlockSubseq_tendsto_of_tendsto_weak
    {y : ℕ → X} {l : X}
    (hy : Tendsto (fun n ↦ toWeakSpace 𝕜 X (y n)) atTop (𝓝 (toWeakSpace 𝕜 X l))) :
    ∃ z : ℕ → X, ConvexBlockSubseq 𝕜 y z ∧ Tendsto z atTop (𝓝 l) := by
  classical
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let : IsScalarTower ℝ 𝕜 X := .of_algebraMap_smul fun _ _ ↦ rfl
  have hstep (n m : ℕ) : ∃ (M : ℕ) (w : ℕ → ℝ), (∀ i ≤ M, 0 ≤ w i) ∧
      (∑ i ∈ Finset.range (M + 1), w i) = 1 ∧
      ‖(∑ i ∈ Finset.range (M + 1), w i • y (m + i)) - l‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨s, w₀, hw0, hw1, hdist⟩ :=
      TauCeti.exists_sum_smul_mem_of_tendsto_weak hy m
        (Metric.ball_mem_nhds l (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    have hs_ne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hw1
      norm_num at hw1
    let M := s.max' hs_ne
    have hs_sub : s ⊆ Finset.range (M + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))
    let w : ℕ → ℝ := fun i ↦ if i ∈ s then w₀ i else 0
    refine ⟨M, w, fun i _ ↦ ?_, ?_, ?_⟩
    · dsimp [w]; split_ifs with hi <;> [exact hw0 i hi; exact le_rfl]
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs_sub, hw1]
    · have hsum_eq : ∑ i ∈ Finset.range (M + 1), w i • y (m + i) =
          ∑ i ∈ s, w₀ i • y (m + i) := by
        simp only [w, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs_sub]
      rwa [hsum_eq]
  choose M_fn w_fn hM_nonneg hM_sum hM_dist using hstep
  let k : ℕ → ℕ := Nat.rec 0 (fun n kn ↦ kn + M_fn n kn + 1)
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun n ↦ by
    change k n < k n + M_fn n (k n) + 1; omega
  let W : ℕ → ℕ → ℝ := fun n j ↦ w_fn n (k n) (j - k n)
  let z : ℕ → X := fun n ↦ ∑ j ∈ Finset.Ico (k n) (k (n + 1)), (W n j : 𝕜) • y j
  have hk_diff (n : ℕ) : k (n + 1) - k n = M_fn n (k n) + 1 := by
    change k n + M_fn n (k n) + 1 - k n = M_fn n (k n) + 1; omega
  have hz_eq (n : ℕ) : z n =
      ∑ i ∈ Finset.range (M_fn n (k n) + 1), w_fn n (k n) i • y (k n + i) := by
    dsimp [z]
    rw [Finset.sum_Ico_eq_sum_range, hk_diff n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [W, Nat.add_sub_cancel_left]
    rw [← RCLike.real_smul_eq_coe_smul]
  refine ⟨z, ?_, ?_⟩
  · rw [convexBlockSubseq_iff]
    refine ⟨k, W, rfl, hk_strict, fun n j hj ↦ ?_, fun n ↦ ?_, fun _ ↦ rfl⟩
    · refine hM_nonneg n (k n) (j - k n) ?_
      rw [Finset.mem_Ico] at hj
      have hk_succ : k (n + 1) = k n + M_fn n (k n) + 1 := rfl; omega
    · rw [Finset.sum_Ico_eq_sum_range, hk_diff n]
      simpa [W, Nat.add_sub_cancel_left] using hM_sum n (k n)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hz_eq n]
    exact (hM_dist n (k n)).le

private lemma convexBlockSubseq_mem_convexHull_tail
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] {x z : ℕ → X}
    (hxz : ConvexBlockSubseq 𝕜 x z) (n : ℕ) :
    z n ∈ convexHull ℝ (x '' Set.Ici n) := by
  rw [convexBlockSubseq_iff] at hxz
  rcases hxz with ⟨k, w, _, hk_strict, hw0, hw1, hz⟩
  rw [hz n]
  simp_rw [← RCLike.real_smul_eq_coe_smul]
  refine (convex_convexHull ℝ (x '' Set.Ici n)).sum_mem (hw0 n) (hw1 n) fun i hi ↦ ?_
  refine subset_convexHull ℝ _ ⟨i, ?_, rfl⟩
  exact (hk_strict.id_le n).trans (Finset.mem_Ico.mp hi).1

private lemma weakStar_zero_mem_closure_of_exists_dual_bidual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [TopologicalSpace.SeparableSpace Y]
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 Y)} {d : ℝ} (hd : 0 < d)
    (hΦ_dist : Metric.infDist Φ (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 Y)) = d) :
    ∃ f : ℕ → StrongDual 𝕜 Y, (∀ m, ‖f m‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
      ∀ m, ‖Φ (f m) - (d : 𝕜)‖ < d / 2 := by
  classical
  let J := NormedSpace.inclusionInDoubleDual 𝕜 Y
  obtain ⟨Ψ, hΨ_ann, hΨ_norm, hΨ_Φ⟩ :=
    Submodule.exists_dual_eq_infDist (LinearMap.range J.toLinearMap) Φ
  change Ψ Φ = (Metric.infDist Φ (Set.range J) : 𝕜) at hΨ_Φ
  rw [hΦ_dist] at hΨ_Φ
  let S : Set (WeakDual 𝕜 Y) :=
    { g | ‖WeakDual.toStrongDual g‖ ≤ 1 ∧ ‖Φ (WeakDual.toStrongDual g) - (d : 𝕜)‖ < d / 2 }
  have h0_mem : (0 : WeakDual 𝕜 Y) ∈ closure S := by
    rw [_root_.mem_closure_iff]
    intro U hU h0U
    have hnhds : U ∈ 𝓝 (0 : WeakDual 𝕜 Y) := hU.mem_nhds h0U
    have hind : IsInducing (fun (g : WeakDual 𝕜 Y) (y : Y) ↦ g y) :=
      (WeakBilin.isEmbedding (B := topDualPairing 𝕜 Y)
        fun _ _ h ↦ DFunLike.ext _ _ (LinearMap.congr_fun h)).isInducing
    rw [hind.nhds_eq_comap, mem_comap] at hnhds
    obtain ⟨V₀, hV₀, hV₀_sub⟩ := hnhds
    change V₀ ∈ 𝓝 (fun _ : Y ↦ (0 : 𝕜)) at hV₀
    rw [nhds_pi, Filter.mem_pi'] at hV₀
    obtain ⟨F, t, ht_mem, ht_sub⟩ := hV₀
    have hball (y : Y) := Metric.mem_nhds_iff.mp (ht_mem y)
    choose ε hε_pos hε_sub using hball
    have hε : ∃ ε₀ > 0, ∀ y ∈ F, Metric.ball (0 : 𝕜) ε₀ ⊆ t y := by
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact ⟨1, zero_lt_one, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      · exact ⟨F.inf' hFne ε, (Finset.lt_inf'_iff hFne).mpr fun y _ ↦ hε_pos y,
          fun y hy _ hz ↦ hε_sub y (Metric.ball_subset_ball (Finset.inf'_le ε hy) hz)⟩
    obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hε
    obtain ⟨f, hf_norm, hf_Φ, hf_F⟩ :=
      exists_dual_norm_le_one_eval_bidual hΨ_ann hΨ_norm hΨ_Φ F (half_pos hd) hε₀_pos
    refine ⟨StrongDual.toWeakDual f, hV₀_sub (ht_sub ?_), ?_⟩
    · intro y hy
      exact hε₀_sub y hy (by simpa [dist_zero_right] using hf_F y hy)
    · simpa [S, StrongDual.toStrongDual_toWeakDual] using ⟨hf_norm, hf_Φ⟩
  let K : Set (WeakDual 𝕜 Y) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  let z₀ : K := ⟨0, by simp [K]⟩
  let SK : Set K := ((↑) : K → WeakDual 𝕜 Y) ⁻¹' S
  have hz₀_cl : z₀ ∈ closure SK := by
    rw [_root_.mem_closure_iff]
    intro W hW hz₀W
    rw [isOpen_induced_iff] at hW
    obtain ⟨U, hU, rfl⟩ := hW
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

private lemma exists_seq_pos_infSetDist_of_pos_wck
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {S : Set E} (hSne : S.Nonempty) (hwck : 0 < NormedSpace.weakClusterNoncompactness 𝕜 E S) :
    ∃ u : ℕ → E, (∀ n, u n ∈ S) ∧
      0 < Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 u)
        (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 E)) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  by_contra hno
  push Not at hno
  rw [NormedSpace.weakClusterNoncompactness_def] at hwck
  have hle : sSup { d : ℝ | ∃ u : ℕ → E, (∀ n, u n ∈ S) ∧
      d = Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 u)
        (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 E)) } ≤ 0 :=
    csSup_le ⟨_, fun _ ↦ s₀, fun _ ↦ hs₀, rfl⟩ fun _ ⟨u, hu, hd⟩ ↦ hd ▸ hno u hu
  linarith

private lemma isCompact_closure_of_forall_tail_convexHull_weak
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] {A : Set X}
    (hA : Bornology.IsBounded A)
    (h3 : ∀ x : ℕ → X, (∀ n, x n ∈ A) → ∃ z : ℕ → X,
      (∀ n, z n ∈ convexHull ℝ (x '' Set.Ici n)) ∧
      ∃ l : X, Tendsto (fun n ↦ toWeakSpace 𝕜 X (z n)) atTop (𝓝 (toWeakSpace 𝕜 X l))) :
    IsCompact (closure (toWeakSpace 𝕜 X '' A)) := by
  classical
  let : NormedSpace ℝ X :=
    { norm_smul_le r x := le_of_eq (by rw [← algebraMap_smul 𝕜 r x, norm_smul, norm_algebraMap']) }
  by_contra hnot
  have hwk_ne : NormedSpace.weakClusterNoncompactness 𝕜 X A ≠ 0 :=
    mt (NormedSpace.weakClusterNoncompactness_eq_zero_iff (𝕜 := 𝕜) hA).mp hnot
  have hwk_pos : 0 < NormedSpace.weakClusterNoncompactness 𝕜 X A :=
    lt_of_le_of_ne NormedSpace.weakClusterNoncompactness_nonneg hwk_ne.symm
  have hAne : A.Nonempty := by
    by_contra hAe
    rw [Set.not_nonempty_iff_eq_empty.mp hAe,
      NormedSpace.weakClusterNoncompactness_empty] at hwk_pos
    exact lt_irrefl _ hwk_pos
  obtain ⟨x, hxA, hx_pos⟩ := exists_seq_pos_infSetDist_of_pos_wck hAne hwk_pos
  let Y : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have : TopologicalSpace.SeparableSpace Y :=
    Submodule.separableSpace_topologicalClosure_span (Set.countable_range x)
  let xY : ℕ → Y := fun n ↦
    ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  have hrange_eq : ((↑) : Y → X) '' Set.range xY = Set.range x := by
    ext v; simp only [mem_image, mem_range, exists_exists_eq_and, xY]
  have hrange_bddX : Bornology.IsBounded (Set.range x) := hA.subset (range_subset_iff.mpr hxA)
  have hrange_bddY : Bornology.IsBounded (Set.range xY) := by
    rw [isBounded_iff_forall_norm_le] at hrange_bddX ⊢
    obtain ⟨R, hR⟩ := hrange_bddX
    exact ⟨R, fun v ⟨n, hn⟩ ↦ hn ▸ hR (x n) (mem_range_self n)⟩
  have hwk_x_le : Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 x)
      (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 X)) ≤
      NormedSpace.weakClusterNoncompactness 𝕜 X (Set.range x) := by
    rw [NormedSpace.weakClusterNoncompactness_def]
    exact le_csSup (bddAbove_wck_set hrange_bddX) ⟨x, fun n ↦ mem_range_self n, rfl⟩
  have hwkY_pos : 0 < NormedSpace.weakClusterNoncompactness 𝕜 Y (Set.range xY) := by
    have hsub := NormedSpace.weakClusterNoncompactness_image_subtype_le (𝕜 := 𝕜) hrange_bddY
    rw [hrange_eq] at hsub
    exact hx_pos.trans_le (hwk_x_le.trans hsub)
  obtain ⟨u, hu_range, hu_pos⟩ :=
    exists_seq_pos_infSetDist_of_pos_wck (range_nonempty xY) hwkY_pos
  have huA (n : ℕ) : (u n : X) ∈ A := by
    obtain ⟨m, hm⟩ := hu_range n; exact hm ▸ hxA m
  obtain ⟨Φ, hΦ⟩ := NormedSpace.nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hrange_bddY hu_range
  let d : ℝ := Metric.infDist Φ (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 Y))
  have hd_pos : 0 < d := hu_pos.trans_le (Metric.infSetDist_le_infDist_of_mem hΦ)
  obtain ⟨f, _, hfw, hfΦ⟩ :=
    weakStar_zero_mem_closure_of_exists_dual_bidual (𝕜 := 𝕜) hd_pos rfl
  have hf_norm_lb (m : ℕ) : d / 2 < ‖Φ (f m)‖ := by
    have htri : d ≤ ‖Φ (f m) - (d : 𝕜)‖ + ‖Φ (f m)‖ := by
      have hd_eq : ‖(d : 𝕜)‖ = d := by rw [RCLike.norm_ofReal, abs_of_pos hd_pos]
      simpa only [sub_add_cancel, hd_eq, norm_sub_rev] using
        norm_add_le ((d : 𝕜) - Φ (f m)) (Φ (f m))
    linarith [hfΦ m]
  have hcluster (n N : ℕ) :
      ∃ k ≥ N, ∀ m ≤ n, ‖f m (u k) - Φ (f m)‖ < 1 / ((n : ℝ) + 1) := by
    let W : Set (WeakDual 𝕜 (StrongDual 𝕜 Y)) :=
      ⋂ m ∈ Finset.range (n + 1),
        { Λ : WeakDual 𝕜 (StrongDual 𝕜 Y) | ‖Λ (f m) - Φ (f m)‖ < 1 / ((n : ℝ) + 1) }
    have hW_open : IsOpen W := isOpen_biInter_finset fun m _ ↦
      isOpen_lt ((WeakDual.eval_continuous (f m)).sub continuous_const).norm continuous_const
    have hΦW : StrongDual.toWeakDual Φ ∈ W := by
      simp only [W, mem_iInter, mem_ofPred_eq, StrongDual.toWeakDual_apply, sub_self, norm_zero]
      intro _ _; positivity
    have hfreq := mapClusterPt_iff_frequently.mp hΦ W (hW_open.mem_nhds hΦW)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨k, hkN, hkW⟩ := hfreq N
    refine ⟨k, hkN, fun m hm ↦ ?_⟩
    have hmk := mem_iInter.mp (mem_iInter.mp hkW m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    simpa [StrongDual.toWeakDual_apply, NormedSpace.dual_def] using hmk
  choose next hnext_ge hnext_lt using hcluster
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun n pn ↦ next (n + 1) (pn + 1))
  have hφ_lt (n m : ℕ) (hmn : m ≤ n) :
      ‖f m (u (φ n)) - Φ (f m)‖ < 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => exact hnext_lt 0 0 m hmn
    | succ k => exact hnext_lt (k + 1) (φ k + 1) m hmn
  let y : ℕ → Y := u ∘ φ
  let yX : ℕ → X := fun n ↦ (y n : X)
  have hy_lim (m : ℕ) : Tendsto (fun n ↦ f m (y n)) atTop (𝓝 (Φ (f m))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (hφ_lt n m hn).le
  obtain ⟨zX, hzX_hull, lX, hzX_lim⟩ := h3 yX fun n ↦ huA (φ n)
  have hzX_mem (n : ℕ) : zX n ∈ Y := by
    refine convexHull_min ?_ (Y.restrictScalars ℝ).convex (hzX_hull n)
    rintro _ ⟨i, -, rfl⟩; exact (y i).2
  have hlX_mem : lX ∈ Y :=
    (Y.restrictScalars ℝ).convex.mem_of_tendsto_weak (Submodule.isClosed_topologicalClosure _)
      hzX_mem hzX_lim
  let zY : ℕ → Y := fun n ↦ ⟨zX n, hzX_mem n⟩
  let lY : Y := ⟨lX, hlX_mem⟩
  have hzY_hull (n : ℕ) : zY n ∈ convexHull ℝ (y '' Set.Ici n) := by
    have himg : (Y.subtype.restrictScalars ℝ) '' convexHull ℝ (y '' Set.Ici n) =
        convexHull ℝ (yX '' Set.Ici n) := by
      rw [LinearMap.image_convexHull, image_image]; rfl
    obtain ⟨w, hw, hweq⟩ := himg.symm ▸ hzX_hull n
    exact Subtype.coe_injective (show (w : X) = (zY n : X) from hweq) ▸ hw
  have heval_eq (m : ℕ) : f m lY = Φ (f m) := by
    obtain ⟨Fm, hFm_ext, _⟩ := exists_extension_norm_eq Y (f m)
    have hlim₁ : Tendsto (fun n ↦ f m (zY n)) atTop (𝓝 (f m lY)) := by
      have hFm_lim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hzX_lim) Fm
      have hfun : (fun n ↦ f m (zY n)) = fun n ↦ Fm (zX n) :=
        funext fun n ↦ (hFm_ext (zY n)).symm
      rw [hfun, ← hFm_ext lY]
      exact hFm_lim
    have hlim₂ : Tendsto (fun n ↦ f m (zY n)) atTop (𝓝 (Φ (f m))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hy_lim m) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      let B : Set Y := (f m).toLinearMap.restrictScalars ℝ ⁻¹' Metric.ball (Φ (f m)) ε
      have hB_conv : Convex ℝ B :=
        (convex_ball (Φ (f m)) ε).linear_preimage ((f m).toLinearMap.restrictScalars ℝ)
      have hsub : y '' Set.Ici n ⊆ B := fun _ ⟨i, hi, heq⟩ ↦ heq ▸ hN i (hn.trans hi)
      exact convexHull_min hsub hB_conv (hzY_hull n)
    exact tendsto_nhds_unique hlim₁ hlim₂
  have hzero : Tendsto (fun m ↦ f m lY) atTop (𝓝 0) :=
    (isWeakStarNull_iff_forall_eval 𝕜).mp hfw lY
  have hlt_ev : ∀ᶠ m in atTop, ‖f m lY‖ < d / 2 :=
    (Metric.tendsto_nhds.mp hzero (d / 2) (half_pos hd_pos)).mono fun m hm ↦ by
      simpa only [dist_zero_right] using hm
  obtain ⟨m, hm⟩ := hlt_ev.exists
  linarith [heval_eq m ▸ hf_norm_lb m]

/-- **Diestel–Ruess–Schachermayer characterization**: for a bounded subset `A` of a Banach space
`X`, relative weak compactness is equivalent to every sequence in `A` admitting a
norm-convergent (equivalently, weakly convergent) sequence of tail convex combinations. -/
theorem tfae_isCompact_closure_toWeakSpace_drs
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {A : Set X} (hA : Bornology.IsBounded A) :
    List.TFAE [
      IsCompact (closure (toWeakSpace 𝕜 X '' A)),
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → ∃ z : ℕ → X,
        (∀ n, z n ∈ convexHull ℝ (x '' Set.Ici n)) ∧ ∃ l : X, Tendsto z atTop (𝓝 l),
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → ∃ z : ℕ → X,
        (∀ n, z n ∈ convexHull ℝ (x '' Set.Ici n)) ∧
        ∃ l : X, Tendsto (fun n ↦ toWeakSpace 𝕜 X (z n)) atTop (𝓝 (toWeakSpace 𝕜 X l))
    ] := by
  tfae_have 1 → 2 := by
    intro hK x hx
    obtain ⟨l, φ, hφ, hlim⟩ := TauCeti.isCompact_closure_toWeakSpace_iff.mp hK x hx
    obtain ⟨z, hyz, hz_lim⟩ := exists_convexBlockSubseq_tendsto_of_tendsto_weak hlim
    have hxz : ConvexBlockSubseq 𝕜 x z := (Subseq.of_strictMono x hφ).convexBlockSubseq.trans hyz
    exact ⟨z, fun n ↦ convexBlockSubseq_mem_convexHull_tail hxz n, l, hz_lim⟩
  tfae_have 2 → 3 := by
    intro h2 x hx
    obtain ⟨z, hz_hull, l, hz_lim⟩ := h2 x hx
    exact ⟨z, hz_hull, l, (toWeakSpaceCLM 𝕜 X).continuous.tendsto l |>.comp hz_lim⟩
  tfae_have 3 → 1 := isCompact_closure_of_forall_tail_convexHull_weak hA
  tfae_finish

/-- **Convex-block-subsequence characterization of relative weak compactness**: for a bounded
subset `A` of a Banach space `X`, relative weak compactness is equivalent to every sequence in `A`
admitting a norm-convergent (equivalently, weakly convergent) convex block subsequence. -/
theorem tfae_isCompact_closure_toWeakSpace_cbs [CompleteSpace X]
    {A : Set X} (hA : Bornology.IsBounded A) :
    List.TFAE [
      IsCompact (closure (toWeakSpace 𝕜 X '' A)),
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → ∃ z : ℕ → X,
        ConvexBlockSubseq 𝕜 x z ∧ ∃ l : X, Tendsto z atTop (𝓝 l),
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → ∃ z : ℕ → X,
        ConvexBlockSubseq 𝕜 x z ∧
        ∃ l : X, Tendsto (fun n ↦ toWeakSpace 𝕜 X (z n)) atTop (𝓝 (toWeakSpace 𝕜 X l))
    ] := by
  tfae_have 1 → 2 := by
    intro hK x hx
    obtain ⟨l, φ, hφ, hlim⟩ := TauCeti.isCompact_closure_toWeakSpace_iff.mp hK x hx
    obtain ⟨z, hyz, hz_lim⟩ := exists_convexBlockSubseq_tendsto_of_tendsto_weak hlim
    exact ⟨z, (Subseq.of_strictMono x hφ).convexBlockSubseq.trans hyz, l, hz_lim⟩
  tfae_have 2 → 3 := by
    intro h2 x hx
    obtain ⟨z, hxz, l, hz_lim⟩ := h2 x hx
    exact ⟨z, hxz, l, (toWeakSpaceCLM 𝕜 X).continuous.tendsto l |>.comp hz_lim⟩
  tfae_have 3 → 1 := by
    intro h3
    let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
    let : IsScalarTower ℝ 𝕜 X := .of_algebraMap_smul fun _ _ ↦ rfl
    refine ((tfae_isCompact_closure_toWeakSpace_drs hA).out 3 1).mp fun x hx ↦ ?_
    obtain ⟨z, hxz, l, hz_lim⟩ := h3 x hx
    exact ⟨z, fun n ↦ convexBlockSubseq_mem_convexHull_tail hxz n, l, hz_lim⟩
  tfae_finish

/-- **Ülger's characterization of relative weak compactness**: a bounded subset `A` of a Banach
space `X` is relatively weakly compact if and only if every sequence in `A` admits a weakly
convergent sequence of tail convex combinations. -/
theorem isCompact_closure_toWeakSpace_iff_ulger
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {A : Set X} (hA : Bornology.IsBounded A) :
    IsCompact (closure (toWeakSpace 𝕜 X '' A)) ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ A) → ∃ z : ℕ → X,
        (∀ n, z n ∈ convexHull ℝ (x '' Set.Ici n)) ∧
        ∃ l : X, Tendsto (fun n ↦ toWeakSpace 𝕜 X (z n)) atTop (𝓝 (toWeakSpace 𝕜 X l)) :=
  (tfae_isCompact_closure_toWeakSpace_drs hA).out 1 3

end TailConvex

section AngostoCascales

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma bddAbove_gammaQuant_set {A : Set X} (hA : Bornology.IsBounded A) :
    BddAbove { r : ℝ | ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (a b : 𝕜),
      (∀ n, x n ∈ A) ∧ (∀ m, ‖f m‖ ≤ 1) ∧
      (∃ l : ℕ → 𝕜, (∀ n, Tendsto (fun m ↦ f m (x n)) atTop (𝓝 (l n))) ∧
        Tendsto l atTop (𝓝 a)) ∧
      (∃ k : ℕ → 𝕜, (∀ m, Tendsto (fun n ↦ f m (x n)) atTop (𝓝 (k m))) ∧
        Tendsto k atTop (𝓝 b)) ∧
      r = ‖a - b‖ } := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  let M := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨x, f, a, b, hxA, hf, ⟨l, hl1, hl2⟩, ⟨k, hk1, hk2⟩, rfl⟩
  have hle (n m : ℕ) : ‖f m (x n)‖ ≤ M :=
    ((f m).le_opNorm (x n)).trans
      ((mul_le_mul_of_nonneg_left ((hR (x n) (hxA n)).trans (le_max_left R 0))
        (norm_nonneg (f m))).trans (by simpa using mul_le_of_le_one_left hM (hf m)))
  have ha : ‖a‖ ≤ M := le_of_tendsto hl2.norm (Eventually.of_forall fun n ↦
    le_of_tendsto (hl1 n).norm (Eventually.of_forall fun m ↦ hle n m))
  have hb : ‖b‖ ≤ M := le_of_tendsto hk2.norm (Eventually.of_forall fun m ↦
    le_of_tendsto (hk1 m).norm (Eventually.of_forall fun n ↦ hle n m))
  exact (norm_sub_le a b).trans (by linarith)

private lemma infDist_le_gammaQuant_of_mem {A : Set X} (hA : Bornology.IsBounded A)
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)} (hΦ : Φ ∈ NormedSpace.weakStarClosureBidual 𝕜 A) :
    Metric.infDist Φ (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 X)) ≤ gammaQuant 𝕜 X A := by
  classical
  let J := NormedSpace.inclusionInDoubleDual 𝕜 X
  let d := Metric.infDist Φ (Set.range J)
  rcases (Metric.infDist_nonneg (x := Φ) (s := Set.range J)).eq_or_lt with hd0 | hd_pos
  · exact hd0.symm ▸ gammaQuant_nonneg
  obtain ⟨Ψ, hΨ_ann, hΨ_norm, hΨ_Φ⟩ :=
    Submodule.exists_dual_eq_infDist (LinearMap.range J.toLinearMap) Φ
  change Ψ Φ = (d : 𝕜) at hΨ_Φ
  have hAne : A.Nonempty := by
    by_contra hAe
    rw [Set.not_nonempty_iff_eq_empty.mp hAe, NormedSpace.weakStarClosureBidual_empty] at hΦ
    exact hΦ
  obtain ⟨x₀, hx₀⟩ := hAne
  have hchoose_f (n : ℕ) (xs : Finset X) : ∃ f : StrongDual 𝕜 X, ‖f‖ ≤ 1 ∧
      ‖Φ f - (d : 𝕜)‖ < 1 / ((n : ℝ) + 1) ∧ ∀ y ∈ xs, ‖f y‖ < 1 / ((n : ℝ) + 1) :=
    exists_dual_norm_le_one_eval_bidual hΨ_ann hΨ_norm hΨ_Φ xs (by positivity) (by positivity)
  choose f_step hf_step_norm hf_step_Φ hf_step_xs using hchoose_f
  have hchoose_x (n : ℕ) (fs : Finset (StrongDual 𝕜 X)) :
      ∃ x ∈ A, ∀ f ∈ fs, ‖f x - Φ f‖ < 1 / ((n : ℝ) + 1) := by
    let U : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
      ⋂ f ∈ fs, { Λ : WeakDual 𝕜 (StrongDual 𝕜 X) | ‖Λ f - Φ f‖ < 1 / ((n : ℝ) + 1) }
    have hU_open : IsOpen U := isOpen_biInter_finset fun f _ ↦
      isOpen_lt ((WeakDual.eval_continuous f).sub continuous_const).norm continuous_const
    have hΦU : StrongDual.toWeakDual Φ ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq, StrongDual.toWeakDual_apply, sub_self, norm_zero]
      intro _ _; positivity
    have hcl : StrongDual.toWeakDual Φ ∈
        closure ((fun x ↦ StrongDual.toWeakDual (J x)) '' A) := hΦ
    obtain ⟨_, ⟨hxU, ⟨x, hxA, rfl⟩⟩⟩ := _root_.mem_closure_iff.mp hcl U hU_open hΦU
    refine ⟨x, hxA, fun f hf ↦ ?_⟩
    have hfx := mem_iInter.mp (mem_iInter.mp hxU f) hf
    simpa [J, U, StrongDual.toWeakDual_apply, NormedSpace.dual_def] using hfx
  choose x_step hx_step_A hx_step_fs using hchoose_x
  let step (n : ℕ) (p : ℕ → X × StrongDual 𝕜 X) : ℕ → X × StrongDual 𝕜 X :=
    let xs : Finset X := Finset.image (fun i : Fin n ↦ (p i).1) Finset.univ
    let fs_prev : Finset (StrongDual 𝕜 X) :=
      Finset.image (fun i : Fin n ↦ (p i).2) Finset.univ
    let fn := f_step n xs
    let xn := x_step n (insert fn fs_prev)
    Function.update p n (xn, fn)
  let seq : ℕ → ℕ → X × StrongDual 𝕜 X := Nat.rec (fun _ ↦ (x₀, 0)) step
  have hseq_stable (k n : ℕ) (hkn : k + 1 ≤ n) : seq n k = seq (k + 1) k := by
    induction n, hkn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      change step m (seq m) k = seq (k + 1) k
      dsimp only [step]
      rw [Function.update_of_ne (by omega), ih]
  let x : ℕ → X := fun n ↦ (seq (n + 1) n).1
  let f : ℕ → StrongDual 𝕜 X := fun n ↦ (seq (n + 1) n).2
  have hx_eq (n : ℕ) : x n =
      x_step n (insert (f n) (Finset.image (fun i : Fin n ↦ (seq n i).2) Finset.univ)) := by
    dsimp [x, f, seq]; simp only [step, Function.update_self]
  have hf_eq (n : ℕ) : f n =
      f_step n (Finset.image (fun i : Fin n ↦ (seq n i).1) Finset.univ) := by
    dsimp [f, seq]; simp only [step, Function.update_self]
  have hxA (n : ℕ) : x n ∈ A := by rw [hx_eq n]; exact hx_step_A n _
  have hf_norm (m : ℕ) : ‖f m‖ ≤ 1 := by rw [hf_eq m]; exact hf_step_norm m _
  have hlim_col (n : ℕ) : Tendsto (fun m ↦ f m (x n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [sub_zero, hf_eq m]
    refine (hf_step_xs m _ (x n) (Finset.mem_image.mpr ⟨⟨n, hm⟩, Finset.mem_univ _, ?_⟩)).le
    exact congrArg Prod.fst (hseq_stable n m hm)
  have hlim_row (m : ℕ) : Tendsto (fun n ↦ f m (x n)) atTop (𝓝 (Φ (f m))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [hx_eq n]
    refine (hx_step_fs n _ (f m) ?_).le
    rcases hn.eq_or_lt with rfl | hmn
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨m, hmn⟩, Finset.mem_univ _, ?_⟩)
      exact congrArg Prod.snd (hseq_stable m n hmn)
  have hlim_b : Tendsto (fun m ↦ Φ (f m)) atTop (𝓝 (d : 𝕜)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hf_eq m]; exact (hf_step_Φ m _).le
  have hd_norm : ‖(0 : 𝕜) - (d : 𝕜)‖ = d := by
    rw [zero_sub, norm_neg, RCLike.norm_ofReal, abs_of_pos hd_pos]
  change d ≤ gammaQuant 𝕜 X A
  rw [← hd_norm, gammaQuant_def]
  exact le_csSup (bddAbove_gammaQuant_set hA)
    ⟨x, f, 0, (d : 𝕜), hxA, hf_norm, ⟨fun _ ↦ 0, hlim_col, tendsto_const_nhds⟩,
      ⟨fun m ↦ Φ (f m), hlim_row, hlim_b⟩, rfl⟩

/-- **Angosto–Cascales middle inequality**: for every bounded subset `A` of a real or complex
normed space `X`, `weakNoncompactness 𝕜 X A ≤ gammaQuant 𝕜 X A`. -/
theorem weakNoncompactness_le_gammaQuant {A : Set X} (hA : Bornology.IsBounded A) :
    NormedSpace.weakNoncompactness 𝕜 X A ≤ gammaQuant 𝕜 X A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [gammaQuant_nonneg]
  have hCne : (NormedSpace.weakStarClosureBidual 𝕜 A).Nonempty :=
    ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x₀,
      NormedSpace.subset_weakStarClosureBidual ⟨x₀, hx₀, rfl⟩⟩
  rw [NormedSpace.weakNoncompactness_def, Metric.directedHausdorffDist_def]
  refine csSup_le (hCne.image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact infDist_le_gammaQuant_of_mem hA hΦ

private lemma eval_eq_of_clusterPt_weakDual {f : ℕ → StrongDual 𝕜 X} {f₀ : StrongDual 𝕜 X}
    (hf₀ : MapClusterPt (StrongDual.toWeakDual f₀) atTop (fun m ↦ StrongDual.toWeakDual (f m)))
    {x : X} {z : 𝕜} (hlim : Tendsto (fun m ↦ f m x) atTop (𝓝 z)) : f₀ x = z :=
  eq_of_nhds_neBot (ClusterPt.mono (MapClusterPt.continuousAt_comp
    (f := fun g : WeakDual 𝕜 X ↦ g x) (WeakDual.eval_continuous x).continuousAt hf₀) hlim)

private lemma eval_eq_of_clusterPt_bidual {u : ℕ → X} {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΦ : Φ ∈ NormedSpace.weakStarClusterPtsBidual 𝕜 u) {f : StrongDual 𝕜 X} {z : 𝕜}
    (hlim : Tendsto (fun n ↦ f (u n)) atTop (𝓝 z)) : Φ f = z :=
  eq_of_nhds_neBot (ClusterPt.mono (MapClusterPt.continuousAt_comp
    (f := fun Λ : WeakDual 𝕜 (StrongDual 𝕜 X) ↦ Λ f)
    (WeakDual.eval_continuous f).continuousAt hΦ) hlim)

/-- **Angosto–Cascales upper inequality**: for every bounded subset `A` of a real or complex
normed space `X`, `gammaQuant 𝕜 X A ≤ 2 * weakClusterNoncompactness 𝕜 X A`. -/
theorem gammaQuant_le_two_mul_weakClusterNoncompactness {A : Set X}
    (hA : Bornology.IsBounded A) :
    gammaQuant 𝕜 X A ≤ 2 * NormedSpace.weakClusterNoncompactness 𝕜 X A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [NormedSpace.weakClusterNoncompactness_empty, mul_zero, gammaQuant_def]
    have h0 : ∀ x : ℕ → X, ¬ ∀ n, x n ∈ (∅ : Set X) := fun _ h ↦ h 0
    simp only [h0, false_and, exists_false, ofPred_false, Real.sSup_empty, le_rfl]
  rw [gammaQuant_def]
  refine csSup_le ⟨0, fun _ ↦ x₀, fun _ ↦ 0, 0, 0, fun _ ↦ hx₀, fun _ ↦ by simp,
    ⟨fun _ ↦ 0, fun _ ↦ by simp, tendsto_const_nhds⟩,
    ⟨fun _ ↦ 0, fun _ ↦ by simp, tendsto_const_nhds⟩, by simp⟩ ?_
  rintro _ ⟨x, f, a, b, hxA, hf, ⟨l, hl1, hl2⟩, ⟨k, hk1, hk2⟩, rfl⟩
  let K : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hmap : Tendsto (fun m ↦ StrongDual.toWeakDual (f m)) atTop (𝓟 K) :=
    tendsto_principal.mpr (Eventually.of_forall fun m ↦ by
      simpa [K, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff] using hf m)
  obtain ⟨φ, hφ_mem, hφ⟩ := (WeakDual.isCompact_closedBall 0 1).exists_mapClusterPt hmap
  let f₀ : StrongDual 𝕜 X := WeakDual.toStrongDual φ
  have hf₀_norm : ‖f₀‖ ≤ 1 := by simpa [K, f₀, mem_closedBall_zero_iff] using hφ_mem
  have hf₀_cl : MapClusterPt (StrongDual.toWeakDual f₀) atTop
      (fun m ↦ StrongDual.toWeakDual (f m)) := by
    simpa only [f₀, WeakDual.toWeakDual_toStrongDual] using hφ
  have hf₀_lim : Tendsto (fun n ↦ f₀ (x n)) atTop (𝓝 a) := by
    simpa only [fun n ↦ eval_eq_of_clusterPt_weakDual hf₀_cl (hl1 n)] using hl2
  let J := NormedSpace.inclusionInDoubleDual 𝕜 X
  have hcl_ne : (NormedSpace.weakStarClusterPtsBidual 𝕜 x).Nonempty :=
    NormedSpace.nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hA hxA
  have hΦ_bound : ∀ Φ ∈ NormedSpace.weakStarClusterPtsBidual 𝕜 x,
      ‖a - b‖ / 2 ≤ Metric.infDist Φ (Set.range J) := fun Φ hΦ ↦ by
    have hΦf₀ : Φ f₀ = a := eval_eq_of_clusterPt_bidual hΦ hf₀_lim
    have hΦfm (m : ℕ) : Φ (f m) = k m := eval_eq_of_clusterPt_bidual hΦ (hk1 m)
    have hpt (y : X) : ‖a - b‖ ≤ 2 * dist Φ (J y) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev : ∀ᶠ m in atTop, ‖k m - b‖ < ε / 2 :=
        (Metric.tendsto_nhds.mp hk2 (ε / 2) (half_pos hε)).mono fun m hm ↦ by
          simpa only [dist_eq_norm] using hm
      have hfreq : ∃ᶠ m in atTop, ‖f m y - f₀ y‖ < ε / 2 := by
        have hnb := (mapClusterPt_iff_frequently.mp (MapClusterPt.continuousAt_comp
          (f := fun g : WeakDual 𝕜 X ↦ g y) (WeakDual.eval_continuous y).continuousAt hf₀_cl))
          (Metric.ball (f₀ y) (ε / 2)) (Metric.ball_mem_nhds _ (half_pos hε))
        exact hnb.mono fun m hm ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hm
      obtain ⟨m, hm_k, hm_y⟩ := (hev.and_frequently hfreq).exists
      have hdecomp : a - b = (Φ - J y) (f₀ - f m) + (k m - b) - (f m y - f₀ y) := by
        rw [sub_apply, map_sub, map_sub, NormedSpace.dual_def, NormedSpace.dual_def, hΦf₀, hΦfm m]
        abel
      have hnorm_diff : ‖f₀ - f m‖ ≤ 2 :=
        (norm_sub_le f₀ (f m)).trans (by linarith [hf₀_norm, hf m])
      calc ‖a - b‖ = ‖(Φ - J y) (f₀ - f m) + (k m - b) - (f m y - f₀ y)‖ := by rw [hdecomp]
        _ ≤ ‖(Φ - J y) (f₀ - f m) + (k m - b)‖ + ‖f m y - f₀ y‖ := norm_sub_le _ _
        _ ≤ (‖(Φ - J y) (f₀ - f m)‖ + ‖k m - b‖) + ‖f m y - f₀ y‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖Φ - J y‖ * ‖f₀ - f m‖ + ε / 2 + ε / 2 := by
          gcongr; exact (Φ - J y).le_opNorm _
        _ ≤ ‖Φ - J y‖ * 2 + ε := by
          have := mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg (Φ - J y)); linarith
        _ = 2 * dist Φ (J y) + ε := by rw [dist_eq_norm, mul_comm]
    refine (Metric.le_infDist (range_nonempty J)).mpr ?_
    rintro _ ⟨y, rfl⟩; linarith [hpt y]
  have hinfSet : ‖a - b‖ / 2 ≤
      Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 x) (Set.range J) := by
    rw [Metric.infSetDist_def]
    exact le_csInf (hcl_ne.image _) fun _ ⟨Φ, hΦ, hEq⟩ ↦ hEq ▸ hΦ_bound Φ hΦ
  have hsup : Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual 𝕜 x) (Set.range J) ≤
      NormedSpace.weakClusterNoncompactness 𝕜 X A := by
    rw [NormedSpace.weakClusterNoncompactness_def]
    exact le_csSup (bddAbove_wck_set hA) ⟨x, hxA, rfl⟩
  linarith

/-- **Angosto–Cascales two-sided inequalities**: for every bounded subset `A` of a real or complex
normed space `X`, `wck_X(A) ≤ wk_X(A) ≤ γ_X(A) ≤ 2 wck_X(A)`. -/
theorem angosto_cascales_inequalities {A : Set X} (hA : Bornology.IsBounded A) :
    NormedSpace.weakClusterNoncompactness 𝕜 X A ≤ NormedSpace.weakNoncompactness 𝕜 X A ∧
      NormedSpace.weakNoncompactness 𝕜 X A ≤ gammaQuant 𝕜 X A ∧
      gammaQuant 𝕜 X A ≤ 2 * NormedSpace.weakClusterNoncompactness 𝕜 X A :=
  ⟨NormedSpace.weakClusterNoncompactness_le_weakNoncompactness hA,
    weakNoncompactness_le_gammaQuant hA,
    gammaQuant_le_two_mul_weakClusterNoncompactness hA⟩

end AngostoCascales

end Papers.arxiv_2102_00857
