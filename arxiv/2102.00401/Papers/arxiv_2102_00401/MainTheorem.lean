module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suhua Wang, Enhui Shi, Hui Xu, Zhiwen Xie,
   "Sensitive group actions on regular curves of almost $\leq n$ order", arXiv:2102.00401v1,
   https://arxiv.org/abs/2102.00401v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00401.Preliminaries
public import Papers.arxiv_2102_00401.RegularCurves
public import Papers.arxiv_2102_00401.SensitivityTransitivity

import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Existence of Semi Ping-Pong and Main Theorem on Regular Curves of Almost Order at Most n

This module formalizes Section 5 and Main Theorem 1.2 of Wang, Shi, Xu, and Xie
(`arXiv:2102.00401v1`):
1. **Existence of semi ping-pong (`exists_semiPingPong_of_isSensitive`, Section 5)**: If a group `G`
   acts continuously and sensitively on a regular curve `X` of almost order at most `n` for some
   positive integer `n`, then there exist a nonempty open set `D ⊆ X`, two disjoint nonempty open
   subsets `B₁, B₂ ⊆ D` separated by a positive metric distance, and elements `g₁, g₂ ∈ G` such
   that `(D, B₁, B₂, g₁, g₂)` is a semi ping-pong configuration.
2. **Main Theorem 1.2 (`mainTheorem`, `mainTheorem_fg`, `mainTheorem_hom`)**: Under the same
   hypotheses:
   - `G` contains a free noncommutative subsemigroup of rank `2` (an injective semigroup
     homomorphism `FreeSemigroup Bool →ₙ* G`);
   - the action has positive geometric entropy (both via a finitely generated subgroup and with
     respect to any symmetric generating set when `G` is finitely generated);
   - `G` is not nilpotent (`¬ Group.IsNilpotent G`).
3. **Intended-domain sanity check and non-vacuity (`unitInterval_isRegularCurveOfAlmostOrderLe`,
   `isSensitive_homeomorph_unitInterval`, `unitInterval_joint_hypotheses`,
   `not_isNilpotent_homeomorph_unitInterval`)**: `[0, 1]` is a compact connected metric regular
   curve of almost order at most `2`, its homeomorphism group `unitInterval ≃ₜ unitInterval` acts
   sensitively on `[0, 1]`, the pair satisfies the joint hypotheses of `mainTheorem`, and
   `unitInterval ≃ₜ unitInterval` is not nilpotent.

## Main declarations

- `Papers.«arxiv-2102.00401».exists_semiPingPong_of_isSensitive`.
- `Papers.«arxiv-2102.00401».mainTheorem`, `Papers.«arxiv-2102.00401».mainTheorem_fg`,
  `Papers.«arxiv-2102.00401».mainTheorem_hom`.
- `Papers.«arxiv-2102.00401».unitInterval_isRegularCurveOfAlmostOrderLe`,
  `Papers.«arxiv-2102.00401».isSensitive_homeomorph_unitInterval`,
  `Papers.«arxiv-2102.00401».unitInterval_joint_hypotheses`,
  `Papers.«arxiv-2102.00401».not_isNilpotent_homeomorph_unitInterval`.

## Source correspondence

- `sensitive-nilpotent-group.tex` (`arXiv:2102.00401v1`):
  - Section 5 (`L382-400`): `exists_semiPingPong_of_isSensitive`.
  - Section 1, Theorem 1.2 (`\label{Main Theorem}`, `L176-180`) and Section 5 proof (`L393-400`):
    `mainTheorem`, `mainTheorem_fg`, `mainTheorem_hom`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00401

open Filter Set Topology TopologicalSpace

section MainResults

/-- **Section 5 (Existence of semi ping-pong)**: Let `X` be a regular curve of almost order at
most `n`, and let `G` be a group acting continuously and sensitively on `X` (which forces `0 < n`).
Then there exist a nonempty open set `D ⊆ X`, disjoint nonempty open subsets `B₁, B₂ ⊆ D` at
positive distance `ε₀ > 0`, and elements `g₁, g₂ : G` forming a semi ping-pong configuration
`MulAction.IsSemiPingPong G D B₁ B₂ g₁ g₂`. -/
theorem exists_semiPingPong_of_isSensitive {G X : Type*} [Group G] [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {n : ℕ} (hreg : TopologicalSpace.IsRegularCurveOfAlmostOrderLe X n)
    (hsens : IsSensitive G X) :
    ∃ (D B₁ B₂ : Set X) (g₁ g₂ : G) (ε₀ : ℝ),
      IsOpen D ∧ D.Nonempty ∧ IsOpen B₁ ∧ B₁.Nonempty ∧ IsOpen B₂ ∧ B₂.Nonempty ∧
      0 < ε₀ ∧ (∀ u ∈ B₁, ∀ v ∈ B₂, ε₀ ≤ dist u v) ∧
      MulAction.IsSemiPingPong G D B₁ B₂ g₁ g₂ := by
  have _ : LocallyConnectedSpace X := hreg.isRegularCurve.locallyConnectedSpace
  have _ : Nonempty X := hsens.nontrivial.to_nonempty
  obtain ⟨c, hc, hsens_c⟩ := hsens
  obtain ⟨V, hV_open, hV_ne, hV_inv, htrans⟩ :=
    exists_invariant_isOpen_isTopologicallyTransitive hreg.isRegularCurve ⟨c, hc, hsens_c⟩
  obtain ⟨x₀, hx₀V, hx₀_dense⟩ :=
    htrans.exists_isTransitivePtOn hV_open hV_ne hV_inv
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / c)
  have h_almost_conn := (isRegularCurveOfAlmostOrderLe_iff_connected.mp hreg).2
  let r_seq : ℕ → ℝ := fun m ↦ 1 / ((M₀ + m + 1 : ℕ) : ℝ)
  have hr_pos : ∀ m : ℕ, 0 < r_seq m := fun m ↦ by dsimp only [r_seq]; positivity
  choose V_seq hV_seq_open hV_seq_ne hV_seq_conn hV_seq_sub hV_seq_card using fun m : ℕ ↦
    h_almost_conn (Metric.ball x₀ (r_seq m) ∩ V) (Metric.isOpen_ball.inter hV_open)
      ⟨x₀, Metric.mem_ball_self (hr_pos m), hx₀V⟩
  choose g_seq hg_seq_diam using fun m : ℕ ↦
    hsens_c (V_seq m) (hV_seq_open m) (hV_seq_ne m)
  let W_seq : ℕ → Set X := fun m ↦ (fun x ↦ g_seq m • x) '' V_seq m
  have hW_open : ∀ m : ℕ, IsOpen (W_seq m) := fun m ↦
    (Homeomorph.smul (g_seq m)).isOpenMap _ (hV_seq_open m)
  have hW_ne : ∀ m : ℕ, (W_seq m).Nonempty := fun m ↦ (hV_seq_ne m).image _
  have hW_conn : ∀ m : ℕ, IsConnected (W_seq m) := fun m ↦
    (hV_seq_conn m).image _ (continuous_const_smul (g_seq m)).continuousOn
  have hW_fr_eq : ∀ m : ℕ, frontier (W_seq m) = (fun x ↦ g_seq m • x) '' frontier (V_seq m) := by
    intro m
    exact ((Homeomorph.smul (g_seq m)).image_frontier (V_seq m)).symm
  have hW_fr_encard_le : ∀ m : ℕ, (frontier (W_seq m)).encard ≤ n := by
    intro m
    rw [hW_fr_eq m]
    change ((Homeomorph.smul (g_seq m)) '' frontier (V_seq m)).encard ≤ n
    rw [(Homeomorph.smul (g_seq m)).injective.encard_image]
    exact hV_seq_card m
  have hW_ne_univ : ∀ m : ℕ, W_seq m ≠ Set.univ := by
    intro m hW_univ
    have hV_univ : V_seq m = Set.univ := by
      ext x
      simp only [mem_univ, iff_true]
      have hx_img : g_seq m • x ∈ W_seq m := hW_univ ▸ mem_univ _
      rcases hx_img with ⟨y, hyV, hyx⟩
      have hxy : y = x := MulAction.injective (g_seq m) hyx
      exact hxy ▸ hyV
    have hball_univ : Metric.ball x₀ (r_seq m) = Set.univ :=
      eq_univ_of_univ_subset (hV_univ ▸ (hV_seq_sub m).trans Set.inter_subset_left)
    have hdiam_univ : Metric.diam (Set.univ : Set X) ≤ 2 * r_seq m := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a _ b _ ↦ ?_
      have ha := Metric.mem_ball.mp (hball_univ ▸ mem_univ a : a ∈ Metric.ball x₀ (r_seq m))
      have hb := Metric.mem_ball.mp (hball_univ ▸ mem_univ b : b ∈ Metric.ball x₀ (r_seq m))
      rw [dist_comm] at hb
      linarith [dist_triangle a x₀ b]
    have h2r_lt_c : 2 * r_seq m < c := by
      dsimp only [r_seq]
      have hpos : (0 : ℝ) < ((M₀ + m + 1 : ℕ) : ℝ) := by positivity
      rw [mul_one_div, div_lt_iff₀ hpos]
      have hM_le : (M₀ : ℝ) ≤ ((M₀ + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right M₀ (m + 1)
      have h2_lt : 2 < (M₀ : ℝ) * c := (div_lt_iff₀ hc).mp hM₀
      nlinarith
    linarith [IsSensitiveWith.lt_diam_univ (G := G) (c := c) ⟨hc, hsens_c⟩]
  have hW_fr_fin : ∀ m : ℕ, (frontier (W_seq m)).Finite := fun m ↦
    Set.finite_of_encard_le_coe (hW_fr_encard_le m)
  have hW_fr_ne : ∀ m : ℕ, (frontier (W_seq m)).Nonempty := by
    intro m
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hW_closed : IsClosed (W_seq m) := by
      refine closure_subset_iff_isClosed.mp fun z hz ↦ ?_
      by_contra hzW
      have hz_fr : z ∈ frontier (W_seq m) := by
        rw [(hW_open m).frontier_eq]; exact ⟨hz, hzW⟩
      rw [hemp] at hz_fr
      exact hz_fr
    exact hW_ne_univ m (IsClopen.eq_univ ⟨hW_closed, hW_open m⟩ (hW_ne m))
  have hW_ncard_pos : ∀ m : ℕ, 0 < (frontier (W_seq m)).ncard := fun m ↦
    (Set.ncard_pos (hW_fr_fin m)).mpr (hW_fr_ne m)
  have hW_ncard_le : ∀ m : ℕ, (frontier (W_seq m)).ncard ≤ n := by
    intro m
    apply ENat.natCast_le_natCast.mp
    rw [(hW_fr_fin m).cast_ncard_eq]
    exact hW_fr_encard_le m
  let idx_fn : ℕ → Fin n := fun m ↦
    ⟨(frontier (W_seq m)).ncard - 1, by
      have := hW_ncard_pos m
      have := hW_ncard_le m
      omega⟩
  obtain ⟨k₀, hinf_k₀⟩ := Finite.exists_infinite_fiber idx_fn
  let k : ℕ := k₀.1 + 1
  have hk_pos : 0 < k := Nat.succ_pos k₀.1
  let S_idx : Set ℕ := idx_fn ⁻¹' {k₀}
  have hS_idx_inf : S_idx.Infinite := Set.infinite_coe_iff.mp hinf_k₀
  let ψ : ℕ → ℕ := Nat.nth (· ∈ S_idx)
  have hψ_mono : StrictMono ψ := Nat.nth_strictMono hS_idx_inf
  have hψ_mem : ∀ j : ℕ, ψ j ∈ S_idx := fun j ↦ Nat.nth_mem_of_infinite hS_idx_inf j
  have hW_sub_card : ∀ j : ℕ, (frontier (W_seq (ψ j))).encard = k := by
    intro j
    have hnc : (frontier (W_seq (ψ j))).ncard = k := by
      have h1 : (frontier (W_seq (ψ j))).ncard - 1 = k₀.1 :=
        congrArg Fin.val (hψ_mem j)
      have hpos := hW_ncard_pos (ψ j)
      dsimp only [k]
      omega
    rw [← (hW_fr_fin (ψ j)).cast_ncard_eq, hnc]
  obtain ⟨D, hD_open, hD_ne, hD_inf⟩ :=
    exists_isOpen_frequently_subset_of_regularCurve
      (U := fun j ↦ W_seq (ψ j)) hreg.isRegularCurve
      (fun j ↦ hW_open (ψ j)) (fun j ↦ hW_conn (ψ j)) hk_pos hW_sub_card hc
      (fun j ↦ hg_seq_diam (ψ j))
  obtain ⟨j₀, hj₀_sub⟩ := hD_inf.nonempty
  have hD_ne_univ : D ≠ Set.univ := fun hD_univ ↦
    hW_ne_univ (ψ j₀) (eq_univ_of_univ_subset (hD_univ ▸ hj₀_sub))
  have hD_nontriv : D.Nontrivial := by
    by_contra hnot_nt
    rw [Set.not_nontrivial_iff] at hnot_nt
    obtain ⟨y₀, hy₀D⟩ := hD_ne
    have hD_eq : D = {y₀} :=
      Set.Subset.antisymm (fun z hzD ↦ hnot_nt hzD hy₀D) (Set.singleton_subset_iff.mpr hy₀D)
    have hsing_closed : IsClosed D := hD_eq ▸ isClosed_singleton
    exact hD_ne_univ (IsClopen.eq_univ ⟨hsing_closed, hD_open⟩ ⟨y₀, hy₀D⟩)
  obtain ⟨y₁, hy₁D, y₂, hy₂D, hy₁₂_ne⟩ := hD_nontriv
  let ε₀ : ℝ := dist y₁ y₂ / 3
  have hε₀_pos : 0 < ε₀ := div_pos (dist_pos.mpr hy₁₂_ne) (by norm_num)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hD_open y₁ hy₁D
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.isOpen_iff.mp hD_open y₂ hy₂D
  let r : ℝ := min (min r₁ r₂) ε₀
  have hr_pos' : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) hε₀_pos
  let B₁ : Set X := Metric.ball y₁ r
  let B₂ : Set X := Metric.ball y₂ r
  have hB₁_open : IsOpen B₁ := Metric.isOpen_ball
  have hB₂_open : IsOpen B₂ := Metric.isOpen_ball
  have hB₁_ne : B₁.Nonempty := ⟨y₁, Metric.mem_ball_self hr_pos'⟩
  have hB₂_ne : B₂.Nonempty := ⟨y₂, Metric.mem_ball_self hr_pos'⟩
  have hB₁_sub_D : B₁ ⊆ D :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr₁_ball
  have hB₂_sub_D : B₂ ⊆ D :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr₂_ball
  have hsep : ∀ u ∈ B₁, ∀ v ∈ B₂, ε₀ ≤ dist u v := by
    intro u hu v hv
    have hu' : dist y₁ u < r := by rw [dist_comm]; exact Metric.mem_ball.mp hu
    have hv' : dist v y₂ < r := Metric.mem_ball.mp hv
    have hr_le : r ≤ ε₀ := min_le_right _ _
    have htri : dist y₁ y₂ ≤ dist y₁ u + dist u v + dist v y₂ := by
      linarith [dist_triangle y₁ u v, dist_triangle y₁ v y₂]
    dsimp only [ε₀] at *
    linarith
  have hD_sub_V : D ⊆ V := by
    intro z hzD
    obtain ⟨w, hwV_seq, rfl⟩ := hj₀_sub hzD
    exact hV_inv (g_seq (ψ j₀)) ((hV_seq_sub (ψ j₀) hwV_seq).2)
  have hy₁V : y₁ ∈ V := hD_sub_V hy₁D
  have hy₂V : y₂ ∈ V := hD_sub_V hy₂D
  obtain ⟨_, hfy₁, f, rfl⟩ :=
    mem_closure_iff.mp (hx₀_dense hy₁V) B₁ hB₁_open (Metric.mem_ball_self hr_pos')
  obtain ⟨_, hhy₂, h, rfl⟩ :=
    mem_closure_iff.mp (hx₀_dense hy₂V) B₂ hB₂_open (Metric.mem_ball_self hr_pos')
  have hf_cont : ContinuousAt (fun x : X ↦ f • x) x₀ := (continuous_const_smul f).continuousAt
  have hh_cont : ContinuousAt (fun x : X ↦ h • x) x₀ := (continuous_const_smul h).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁_map⟩ := Metric.continuousAt_iff.mp hf_cont (r - dist (f • x₀) y₁)
    (sub_pos.mpr (Metric.mem_ball.mp hfy₁))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_map⟩ := Metric.continuousAt_iff.mp hh_cont (r - dist (h • x₀) y₂)
    (sub_pos.mpr (Metric.mem_ball.mp hhy₂))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N_δ, hN_δ⟩ := exists_nat_gt (1 / δ)
  obtain ⟨j, hj_sub, hj_not_le⟩ := (hD_inf.sdiff (Set.finite_le_nat N_δ)).nonempty
  have hj_gt : N_δ < j := Nat.lt_of_not_ge hj_not_le
  have hr_lt_δ : r_seq (ψ j) < δ := by
    dsimp only [r_seq]
    have hpos : (0 : ℝ) < ((M₀ + ψ j + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have hN_lt_j : (N_δ : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hj_gt
    have hj_le_ψ : (j : ℝ) ≤ ((M₀ + ψ j + 1 : ℕ) : ℝ) := by
      have h1 : j ≤ ψ j := hψ_mono.id_le j
      exact_mod_cast (h1.trans (Nat.le_add_left (ψ j) M₀ |>.trans (Nat.le_succ _)))
    have h1_lt : 1 < (N_δ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_δ
    nlinarith
  let g₁ : G := f * (g_seq (ψ j))⁻¹
  let g₂ : G := h * (g_seq (ψ j))⁻¹
  refine ⟨D, B₁, B₂, g₁, g₂, ε₀, hD_open, hD_ne, hB₁_open, hB₁_ne, hB₂_open, hB₂_ne,
    hε₀_pos, hsep, hD_ne, hB₁_sub_D, hB₂_sub_D,
    Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      have hsep_self := hsep u hu₁ u hu₂
      rw [dist_self] at hsep_self
      linarith,
    ?_, ?_⟩
  · rintro _ ⟨z, hzD, rfl⟩
    obtain ⟨w, hwV_seq, rfl⟩ := hj_sub hzD
    have hw_ball : w ∈ Metric.ball x₀ (r_seq (ψ j)) := (hV_seq_sub (ψ j) hwV_seq).1
    have hw_δ₁ : dist w x₀ < δ₁ :=
      (Metric.mem_ball.mp hw_ball).trans (hr_lt_δ.trans_le (min_le_left _ _))
    have hfw := hδ₁_map hw_δ₁
    have htri : dist (f • w) y₁ ≤ dist (f • w) (f • x₀) + dist (f • x₀) y₁ :=
      dist_triangle _ _ _
    have hg₁_eq : g₁ • (g_seq (ψ j) • w) = f • w := by
      dsimp only [g₁]
      rw [mul_smul, inv_smul_smul]
    change g₁ • (g_seq (ψ j) • w) ∈ B₁
    rw [hg₁_eq, Metric.mem_ball]
    linarith
  · rintro _ ⟨z, hzD, rfl⟩
    obtain ⟨w, hwV_seq, rfl⟩ := hj_sub hzD
    have hw_ball : w ∈ Metric.ball x₀ (r_seq (ψ j)) := (hV_seq_sub (ψ j) hwV_seq).1
    have hw_δ₂ : dist w x₀ < δ₂ :=
      (Metric.mem_ball.mp hw_ball).trans (hr_lt_δ.trans_le (min_le_right _ _))
    have hhw := hδ₂_map hw_δ₂
    have htri : dist (h • w) y₂ ≤ dist (h • w) (h • x₀) + dist (h • x₀) y₂ :=
      dist_triangle _ _ _
    have hg₂_eq : g₂ • (g_seq (ψ j) • w) = h • w := by
      dsimp only [g₂]
      rw [mul_smul, inv_smul_smul]
    change g₂ • (g_seq (ψ j) • w) ∈ B₂
    rw [hg₂_eq, Metric.mem_ball]
    linarith

/-- **Main Theorem (Theorem 1.2)**: Let `X` be a regular curve of almost `≤ n` order, and let `G`
be a group acting continuously and sensitively on `X`. Then:
1. `G` contains a free noncommutative subsemigroup of rank `2` (an injective semigroup
   homomorphism `FreeSemigroup Bool →ₙ* G`);
2. the action `(X, G)` has positive geometric entropy;
3. `G` cannot be nilpotent. -/
theorem mainTheorem {G X : Type*} [Group G] [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {n : ℕ} (hreg : TopologicalSpace.IsRegularCurveOfAlmostOrderLe X n)
    (hsens : IsSensitive G X) :
    (∃ g₁ g₂ : G, Function.Injective (FreeSemigroup.lift fun b : Bool ↦ cond b g₁ g₂)) ∧
      HasPositiveGeometricEntropy G X ∧
      ¬ Group.IsNilpotent G := by
  obtain ⟨D, B₁, B₂, g₁, g₂, ε₀, _, _, _, _, _, _, hε₀, hsep, hpp⟩ :=
    exists_semiPingPong_of_isSensitive hreg hsens
  exact ⟨⟨g₁, g₂, hpp.injective_freeSemigroupLift⟩,
    semiPingPong_geometricEntropy_pos hpp hε₀ hsep,
    hpp.not_isNilpotent⟩

/-- **Main Theorem (Theorem 1.2, finitely generated specialization)**: When `G` is finitely
generated with symmetric generating set `S` (`Subgroup.closure S = ⊤`), any sensitive continuous
action of `G` on a regular curve `X` of almost `≤ n` order has strictly positive geometric entropy
with respect to `S`, embeds `FreeSemigroup Bool`, and prevents `G` from being nilpotent. -/
theorem mainTheorem_fg {G X : Type*} [Group G] [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {n : ℕ} (hreg : TopologicalSpace.IsRegularCurveOfAlmostOrderLe X n)
    (hsens : IsSensitive G X)
    {S : Set G} (hS_gen : Subgroup.closure S = ⊤) :
    (∃ g₁ g₂ : G, Function.Injective (FreeSemigroup.lift fun b : Bool ↦ cond b g₁ g₂)) ∧
      0 < geometricEntropy G X S ∧
      ¬ Group.IsNilpotent G := by
  obtain ⟨D, B₁, B₂, g₁, g₂, ε₀, _, _, _, _, _, _, hε₀, hsep, hpp⟩ :=
    exists_semiPingPong_of_isSensitive hreg hsens
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have htop_gen : Subgroup.closure (e ⁻¹' S) = ⊤ := by
    have hmap : Subgroup.map e.toMonoidHom (Subgroup.closure (e ⁻¹' S)) = Subgroup.closure S := by
      rw [MonoidHom.map_closure]
      congr 1
      ext x
      simp [e]
    rw [hS_gen] at hmap
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Subgroup.map e.toMonoidHom (Subgroup.closure (e ⁻¹' S)) := hmap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx'
    have hyx' : y = ⟨x, hx⟩ := Subtype.ext (show (y : G) = x from hyx)
    exact hyx' ▸ hy
  have hent_top : 0 < geometricEntropy (⊤ : Subgroup G) X (e ⁻¹' S) :=
    semiPingPong_geometricEntropy_pos_subgroup hpp hε₀ hsep ⊤ trivial trivial htop_gen
  have hlen_eq : ∀ g : G, Group.wordLength (e ⁻¹' S) ⟨g, trivial⟩ = Group.wordLength S g := by
    intro g
    have h_img : (e : (⊤ : Subgroup G) → G) '' Group.symmUnit (e ⁻¹' S) = Group.symmUnit S := by
      ext x
      rw [Group.symmUnit_def, Group.symmUnit_def]
      simp [e, Set.mem_image]
    simp only [Group.wordLength_def, Monoid.setWordLength_def, Monoid.isWordOver_def]
    congr 1
    ext k
    simp only [mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hw_mem, hw_prod⟩, rfl⟩
      refine ⟨w.map Subtype.val, ⟨?_, ?_⟩, List.length_map _⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
        rw [← h_img]
        exact ⟨u, hw_mem u hu, rfl⟩
      · simpa using congrArg Subtype.val hw_prod
    · rintro ⟨w, ⟨hw_mem, hw_prod⟩, rfl⟩
      refine ⟨w.map (fun x ↦ (⟨x, trivial⟩ : (⊤ : Subgroup G))), ⟨?_, ?_⟩, List.length_map _⟩
      · intro u hu
        rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
        have haS := hw_mem a ha
        rw [← h_img] at haS
        rcases haS with ⟨v, hv, hva⟩
        have hva' : v = ⟨a, trivial⟩ := Subtype.ext (show (v : G) = a from hva)
        exact hva' ▸ hv
      · apply Subtype.ext
        induction w generalizing g with
        | nil =>
          simp only [List.prod_nil] at hw_prod
          subst hw_prod
          rfl
        | cons a t ih =>
          simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul] at hw_prod ⊢
          rw [ih (fun x hx ↦ hw_mem x (List.mem_cons_of_mem _ hx)) (g := t.prod) rfl]
          exact hw_prod
  have hsep_iff : ∀ (m : ℕ) (ε : ℝ) (F : Finset X),
      IsSeparatedSetAt (e ⁻¹' S) m ε F ↔ IsSeparatedSetAt S m ε F := by
    intro m ε F
    simp only [isSeparatedSetAt_iff]
    refine forall_congr' fun x ↦ forall_congr' fun _ ↦ forall_congr' fun y ↦
      forall_congr' fun _ ↦ forall_congr' fun _ ↦ and_congr_right' ?_
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨g, _⟩, hg_len, hg_dist⟩
      exact ⟨g, hlen_eq g ▸ hg_len, hg_dist⟩
    · rintro ⟨g, hg_len, hg_dist⟩
      exact ⟨⟨g, trivial⟩, (hlen_eq g).symm ▸ hg_len, hg_dist⟩
  have hent_eq : geometricEntropy (⊤ : Subgroup G) X (e ⁻¹' S) = geometricEntropy G X S := by
    simp only [geometricEntropy_def, geometricEntropyAt_def, maxSeparatedCard_def, hsep_iff]
  exact ⟨⟨g₁, g₂, hpp.injective_freeSemigroupLift⟩,
    hent_eq ▸ hent_top,
    hpp.not_isNilpotent⟩

/-- **Main Theorem (Theorem 1.2, homeomorphism-action formulation)**: Formulation for a group
homomorphism `φ : G →* (X ≃ₜ X)` as in Section 2.1 of `arXiv:2102.00401v1`. -/
theorem mainTheorem_hom {G X : Type*} [Group G] [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (φ : G →* (X ≃ₜ X))
    {n : ℕ} (hreg : TopologicalSpace.IsRegularCurveOfAlmostOrderLe X n)
    (hsens : @IsSensitive G X _ ⟨fun g x ↦ φ g x⟩) :
    (∃ g₁ g₂ : G, Function.Injective (FreeSemigroup.lift fun b : Bool ↦ cond b g₁ g₂)) ∧
      @HasPositiveGeometricEntropy G X _ _ ⟨fun g x ↦ φ g x⟩ ∧
      ¬ Group.IsNilpotent G := by
  let _ : MulAction G X :=
    { smul := fun g x ↦ φ g x
      one_smul := fun x ↦ by change (φ 1) x = x; simp
      mul_smul := fun g h x ↦ by change (φ (g * h)) x = (φ g) ((φ h) x); simp }
  have _ : ContinuousConstSMul G X := ⟨fun g ↦ (φ g).continuous⟩
  exact mainTheorem hreg hsens

/-- Sanity check on the intended domain: the closed unit interval `[0, 1]` is a compact connected
metric regular curve of almost order at most `2`. -/
theorem unitInterval_isRegularCurveOfAlmostOrderLe :
    TopologicalSpace.IsRegularCurveOfAlmostOrderLe unitInterval 2 :=
  TopologicalSpace.isRegularCurveOfOrderLe_unitInterval.isRegularCurveOfAlmostOrderLe

private noncomputable def twoPieceReal (p q t : ℝ) : ℝ :=
  if t ≤ p then (q / p) * t else q + ((1 - q) / (1 - p)) * (t - p)

private lemma twoPieceReal_of_le {p q t : ℝ} (ht : t ≤ p) :
    twoPieceReal p q t = (q / p) * t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma twoPieceReal_of_ge {p q t : ℝ} (hp0 : 0 < p) (ht : p ≤ t) :
    twoPieceReal p q t = q + ((1 - q) / (1 - p)) * (t - p) := by
  unfold twoPieceReal
  split_ifs with h
  · have htp : t = p := le_antisymm h ht
    subst htp
    rw [div_mul_cancel₀ q hp0.ne']
    ring
  · rfl

private lemma twoPieceReal_zero {p q : ℝ} (hp0 : 0 < p) :
    twoPieceReal p q 0 = 0 := by
  rw [twoPieceReal_of_le hp0.le, mul_zero]

private lemma twoPieceReal_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    twoPieceReal p q 1 = 1 := by
  rw [twoPieceReal_of_ge hp0 hp1.le, div_mul_cancel₀ _ (sub_ne_zero.mpr hp1.ne'), add_sub_cancel]

private lemma twoPieceReal_self {p q : ℝ} (hp0 : 0 < p) :
    twoPieceReal p q p = q := by
  rw [twoPieceReal_of_le le_rfl, div_mul_cancel₀ q hp0.ne']

private lemma twoPieceReal_mem_unitInterval {p q t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    twoPieceReal p q t ∈ unitInterval := by
  constructor
  · by_cases ht : t ≤ p
    · rw [twoPieceReal_of_le ht]
      positivity
    · push Not at ht
      rw [twoPieceReal_of_ge hp0 ht.le]
      have h1 : 0 < 1 - q := sub_pos.mpr hq1
      have h2 : 0 < 1 - p := sub_pos.mpr hp1
      have h3 : 0 ≤ t - p := sub_nonneg.mpr ht.le
      positivity
  · by_cases ht : t ≤ p
    · rw [twoPieceReal_of_le ht]
      have hle : (q / p) * t ≤ (q / p) * p :=
        mul_le_mul_of_nonneg_left ht (div_nonneg hq0.le hp0.le)
      rw [div_mul_cancel₀ q hp0.ne'] at hle
      exact hle.trans hq1.le
    · push Not at ht
      rw [twoPieceReal_of_ge hp0 ht.le]
      have h1 : 0 ≤ (1 - q) / (1 - p) :=
        div_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hp1.le)
      have h2 : t - p ≤ 1 - p := sub_le_sub_right ht1 p
      have hle : q + ((1 - q) / (1 - p)) * (t - p) ≤ q + ((1 - q) / (1 - p)) * (1 - p) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h2 h1) q
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hp1.ne'), add_sub_cancel] at hle
      exact hle

private lemma twoPieceReal_continuous {p q : ℝ} (hp0 : 0 < p) :
    Continuous (twoPieceReal p q) := by
  have h1 : ContinuousOn (twoPieceReal p q) (Set.Iic p) :=
    (continuous_const.mul continuous_id).continuousOn.congr fun _ ht ↦ twoPieceReal_of_le ht
  have h2 : ContinuousOn (twoPieceReal p q) (Set.Ici p) :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr
      fun _ ht ↦ twoPieceReal_of_ge hp0 ht
  rw [← continuousOn_univ, ← Set.Iic_union_Ici]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

private lemma twoPieceReal_left_inv {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    twoPieceReal q p (twoPieceReal p q t) = t := by
  by_cases ht : t ≤ p
  · rw [twoPieceReal_of_le ht]
    have hle : (q / p) * t ≤ q := by
      have h1 : (q / p) * t ≤ (q / p) * p :=
        mul_le_mul_of_nonneg_left ht (div_nonneg hq0.le hp0.le)
      rwa [div_mul_cancel₀ q hp0.ne'] at h1
    rw [twoPieceReal_of_le hle]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hq_ne : q ≠ 0 := hq0.ne'
    field_simp
  · push Not at ht
    rw [twoPieceReal_of_ge hp0 ht.le]
    have hge : q ≤ q + ((1 - q) / (1 - p)) * (t - p) := by
      have h1 : 0 < 1 - q := sub_pos.mpr hq1
      have h2 : 0 < 1 - p := sub_pos.mpr hp1
      have h3 : 0 < t - p := sub_pos.mpr ht
      have h4 : 0 ≤ ((1 - q) / (1 - p)) * (t - p) := by positivity
      linarith
    rw [twoPieceReal_of_ge hq0 hge]
    have hp1_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hq1_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp
    ring

private noncomputable def twoPieceFun (p q : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (t : unitInterval) : unitInterval :=
  ⟨twoPieceReal p q t, twoPieceReal_mem_unitInterval hp0 hp1 hq0 hq1 t.2.1 t.2.2⟩

private noncomputable def twoPieceHomeomorph (p q : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : unitInterval ≃ₜ unitInterval where
  toFun := twoPieceFun p q hp0 hp1 hq0 hq1
  invFun := twoPieceFun q p hq0 hq1 hp0 hp1
  left_inv t := Subtype.ext (twoPieceReal_left_inv hp0 hp1 hq0 hq1 t)
  right_inv t := Subtype.ext (twoPieceReal_left_inv hq0 hq1 hp0 hp1 t)
  continuous_toFun :=
    Continuous.subtype_mk ((twoPieceReal_continuous hp0).comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk ((twoPieceReal_continuous hq0).comp continuous_subtype_val) _

private lemma twoPieceHomeomorph_zero {p q : unitInterval}
    {hp0 : 0 < (p : ℝ)} {hp1 : (p : ℝ) < 1} {hq0 : 0 < (q : ℝ)} {hq1 : (q : ℝ) < 1} :
    twoPieceHomeomorph p q hp0 hp1 hq0 hq1 0 = 0 :=
  Subtype.ext (twoPieceReal_zero hp0)

private lemma twoPieceHomeomorph_one {p q : unitInterval}
    {hp0 : 0 < (p : ℝ)} {hp1 : (p : ℝ) < 1} {hq0 : 0 < (q : ℝ)} {hq1 : (q : ℝ) < 1} :
    twoPieceHomeomorph p q hp0 hp1 hq0 hq1 1 = 1 :=
  Subtype.ext (twoPieceReal_one hp0 hp1)

private lemma twoPieceHomeomorph_self {p q : unitInterval}
    {hp0 : 0 < (p : ℝ)} {hp1 : (p : ℝ) < 1} {hq0 : 0 < (q : ℝ)} {hq1 : (q : ℝ) < 1} :
    twoPieceHomeomorph p q hp0 hp1 hq0 hq1 p = q :=
  Subtype.ext (twoPieceReal_self hp0)

private lemma twoPieceHomeomorph_coe_of_le {p q t : unitInterval}
    {hp0 : 0 < (p : ℝ)} {hp1 : (p : ℝ) < 1} {hq0 : 0 < (q : ℝ)} {hq1 : (q : ℝ) < 1}
    (ht : (t : ℝ) ≤ p) :
    (twoPieceHomeomorph p q hp0 hp1 hq0 hq1 t : ℝ) = ((q : ℝ) / p) * t :=
  twoPieceReal_of_le ht

private lemma twoPieceHomeomorph_coe_of_ge {p q t : unitInterval}
    {hp0 : 0 < (p : ℝ)} {hp1 : (p : ℝ) < 1} {hq0 : 0 < (q : ℝ)} {hq1 : (q : ℝ) < 1}
    (ht : (p : ℝ) ≤ t) :
    (twoPieceHomeomorph p q hp0 hp1 hq0 hq1 t : ℝ) =
      (q : ℝ) + ((1 - (q : ℝ)) / (1 - (p : ℝ))) * ((t : ℝ) - p) :=
  twoPieceReal_of_ge hp0 ht

/-- The full homeomorphism group `unitInterval ≃ₜ unitInterval` acts sensitively on `[0, 1]`
(with sensitivity constant `c = 1 / 3`). -/
theorem isSensitive_homeomorph_unitInterval :
    IsSensitive (unitInterval ≃ₜ unitInterval) unitInterval := by
  refine ⟨1 / 3, by norm_num, fun U hU_open hU_ne ↦ ?_⟩
  have hU_nontriv : U.Nontrivial := by
    by_contra hnot
    rw [Set.not_nontrivial_iff] at hnot
    obtain ⟨x₀, hx₀U⟩ := hU_ne
    have hU_eq : U = {x₀} :=
      Set.Subset.antisymm (fun z hzU ↦ hnot hzU hx₀U) (Set.singleton_subset_iff.mpr hx₀U)
    have hU_univ : U = Set.univ :=
      IsClopen.eq_univ ⟨hU_eq ▸ isClosed_singleton, hU_open⟩ ⟨x₀, hx₀U⟩
    have h0_mem : (0 : unitInterval) ∈ ({x₀} : Set unitInterval) :=
      hU_eq ▸ hU_univ ▸ Set.mem_univ _
    have h1_mem : (1 : unitInterval) ∈ ({x₀} : Set unitInterval) :=
      hU_eq ▸ hU_univ ▸ Set.mem_univ _
    exact zero_ne_one
      ((Set.mem_singleton_iff.mp h0_mem).trans (Set.mem_singleton_iff.mp h1_mem).symm)
  obtain ⟨a, haU, b, hbU, hab⟩ : ∃ a ∈ U, ∃ b ∈ U, (a : ℝ) < (b : ℝ) := by
    obtain ⟨x, hxU, y, hyU, hxy⟩ := hU_nontriv
    have hxy_ne : (x : ℝ) ≠ (y : ℝ) := Subtype.coe_ne_coe.mpr hxy
    rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
    · exact ⟨x, hxU, y, hyU, hlt⟩
    · exact ⟨y, hyU, x, hxU, hgt⟩
  suffices hsep : ∃ g : unitInterval ≃ₜ unitInterval, 1 / 3 < dist (g a) (g b) by
    obtain ⟨g, hg⟩ := hsep
    refine ⟨g, hg.trans_le ?_⟩
    exact Metric.dist_le_diam_of_mem
      (isCompact_univ.isBounded.subset (Set.subset_univ _))
      ⟨a, haU, rfl⟩ ⟨b, hbU, rfl⟩
  simp_rw [Subtype.dist_eq, Real.dist_eq]
  rcases eq_or_lt_of_le a.2.1 with ha0 | ha0
  · rcases eq_or_lt_of_le b.2.2 with hb1 | hb1
    · refine ⟨Homeomorph.refl unitInterval, ?_⟩
      simp [← ha0, hb1]
      norm_num
    · have hb0 : 0 < (b : ℝ) := ha0 ▸ hab
      let q : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
      let g := twoPieceHomeomorph b q hb0 hb1 (by norm_num) (by norm_num)
      have ha_eq : a = 0 := Subtype.ext ha0.symm
      refine ⟨g, ?_⟩
      have hga : (g a : ℝ) = 0 := by rw [ha_eq, twoPieceHomeomorph_zero]; rfl
      have hgb : (g b : ℝ) = 4 / 5 := by rw [twoPieceHomeomorph_self]
      rw [hga, hgb]
      norm_num
  · rcases eq_or_lt_of_le b.2.2 with hb1 | hb1
    · have ha1 : (a : ℝ) < 1 := hb1 ▸ hab
      let q : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
      let g := twoPieceHomeomorph a q ha0 ha1 (by norm_num) (by norm_num)
      have hb_eq : b = 1 := Subtype.ext hb1
      refine ⟨g, ?_⟩
      have hga : (g a : ℝ) = 1 / 5 := by rw [twoPieceHomeomorph_self]
      have hgb : (g b : ℝ) = 1 := by rw [hb_eq, twoPieceHomeomorph_one]; rfl
      rw [hga, hgb]
      norm_num
    · have ha1 : (a : ℝ) < 1 := hab.trans hb1
      have hb0 : 0 < (b : ℝ) := ha0.trans hab
      let r : ℝ := (a : ℝ) / (b : ℝ)
      have hr0 : 0 < r := div_pos ha0 hb0
      have hr1 : r < 1 := (div_lt_one hb0).mpr hab
      let δ : ℝ := (1 - r) / 4
      let q₂ : unitInterval := ⟨1 - δ, by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
      let q₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
      have hq₂0 : 0 < (q₂ : ℝ) := by dsimp only [q₂, δ]; linarith
      have hq₂1 : (q₂ : ℝ) < 1 := by dsimp only [q₂, δ]; linarith
      let g₁ := twoPieceHomeomorph b q₂ hb0 hb1 hq₂0 hq₂1
      let a' : unitInterval := g₁ a
      have ha'_val : (a' : ℝ) = (1 - δ) * r := by
        dsimp only [a', g₁, r, q₂]
        rw [twoPieceHomeomorph_coe_of_le hab.le]
        ring
      have ha'0 : 0 < (a' : ℝ) := by rw [ha'_val]; positivity
      have ha'_lt_q₂ : (a' : ℝ) < (q₂ : ℝ) := by
        rw [ha'_val]
        dsimp only [q₂]
        nlinarith
      have ha'1 : (a' : ℝ) < 1 := ha'_lt_q₂.trans hq₂1
      let g₂ := twoPieceHomeomorph a' q₁ ha'0 ha'1 (by norm_num) (by norm_num)
      refine ⟨g₂ * g₁, ?_⟩
      have hga : ((g₂ * g₁) a : ℝ) = 1 / 4 := by
        change (g₂ a' : ℝ) = 1 / 4
        rw [twoPieceHomeomorph_self]
      have hgb : ((g₂ * g₁) b : ℝ) =
          1 / 4 + (3 / 4) * (((1 - δ) * (1 - r)) / (1 - (1 - δ) * r)) := by
        change (g₂ (g₁ b) : ℝ) = _
        have hg₁b : g₁ b = q₂ := twoPieceHomeomorph_self
        rw [hg₁b, twoPieceHomeomorph_coe_of_ge ha'_lt_q₂.le, ha'_val]
        dsimp only [q₁, q₂]
        ring
      have hden_pos : 0 < 1 - (1 - δ) * r := by nlinarith
      have hfrac_gt : 1 / 3 < (3 / 4) * (((1 - δ) * (1 - r)) / (1 - (1 - δ) * r)) := by
        rw [← mul_div_assoc, lt_div_iff₀ hden_pos]
        have h1 : 1 - (1 - δ) * r ≤ (5 / 4) * (1 - r) := by
          dsimp only [δ]
          nlinarith
        have h2 : (27 / 16) * (1 - r) < (9 / 4) * ((1 - δ) * (1 - r)) := by
          dsimp only [δ]
          nlinarith
        have h3 : (5 / 4) * (1 - r) < (27 / 16) * (1 - r) := by linarith
        calc
          (1 / 3) * (1 - (1 - δ) * r) ≤ (1 / 3) * ((5 / 4) * (1 - r)) := by linarith
          _ < (1 / 3) * ((27 / 16) * (1 - r)) := by linarith
          _ < (1 / 3) * ((9 / 4) * ((1 - δ) * (1 - r))) := by linarith
          _ = (3 / 4) * ((1 - δ) * (1 - r)) := by ring
      rw [hga, hgb, abs_of_neg (by linarith)]
      linarith

/-- Unconditional non-degenerate joint-hypothesis witness for `mainTheorem` and
`exists_semiPingPong_of_isSensitive`: `[0, 1]` is a compact connected metric regular curve of
almost order at most `2` on which `unitInterval ≃ₜ unitInterval` acts continuously and
sensitively. -/
theorem unitInterval_joint_hypotheses :
    TopologicalSpace.IsRegularCurveOfAlmostOrderLe unitInterval 2 ∧
      IsSensitive (unitInterval ≃ₜ unitInterval) unitInterval :=
  ⟨unitInterval_isRegularCurveOfAlmostOrderLe, isSensitive_homeomorph_unitInterval⟩

/-- Corollary of `mainTheorem`: the homeomorphism group `unitInterval ≃ₜ unitInterval` is not
nilpotent. -/
theorem not_isNilpotent_homeomorph_unitInterval :
    ¬ Group.IsNilpotent (unitInterval ≃ₜ unitInterval) :=
  (mainTheorem unitInterval_isRegularCurveOfAlmostOrderLe
    isSensitive_homeomorph_unitInterval).2.2

end MainResults

end Papers.arxiv_2102_00401
