module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Chiaradonna, Nicolas Lanchier,
   "Bidirectional bond percolation model for the spread of information in financial markets",
   arXiv:2109.04958 (v1), https://arxiv.org/abs/2109.04958. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04958.Model

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Infinite-Cluster Convergence, Diameter Bounds, Product Measurability, and Figure 1 Witness

Builds on `Papers.arxiv_2109_04958.Model` to establish:

1. **Monotone convergence to the infinite cluster size**:
   `infClusterSize_eq_iSup_truncClusterSize`, proving
   $\mathrm{card}(\mathscr{C}(x)) = \sup_{R \in \mathbb{N}} |\mathscr{C}_R(x)|$.
2. **Generation sizes from the highest wet vertex and diameter bound**:
   `highestWetGenFinset`, `highestWetGenSize`, `mem_highestWetGenFinset_iff`, and the
   deterministic diameter-to-generation inequality `two_mul_le_dist_imp_highestWetGenSize_pos`
   ($\mathrm{diam}(\mathscr{C}(x)) \ge 2n \implies X_n > 0$ for $n > |x|$).
3. **Product measurability on `BidirGWConfig`**:
   `measurable_highestWetDist`, `measurable_subtreeWetSize`, `measurable_subtreeDiffWetSize`,
   `measurable_truncClusterSize`, `measurable_infClusterSize`, `measurable_highestWetGenSize`,
   and `measurableSet_clusterDiamGe`.
4. **Figure 1 sanity check**:
   concrete configuration `fig1Config` and verification `fig1_partition_witness` matching Figure 1
   (`arXiv:2109.04958v1`, lines 194–202, 243–244).

## Main declarations

- `infClusterSize_eq_iSup_truncClusterSize`: monotone convergence of truncated cluster sizes.
- `highestWetGenFinset`, `highestWetGenSize`, `mem_highestWetGenFinset_iff`,
  `two_mul_le_dist_imp_highestWetGenSize_pos`: generation counts from the highest wet vertex and
  diameter bound.
- `measurable_highestWetDist`, `measurable_subtreeWetSize`, `measurable_subtreeDiffWetSize`,
  `measurable_truncClusterSize`, `measurable_infClusterSize`, `measurable_highestWetGenSize`,
  `measurableSet_clusterDiamGe`: measurability of all cluster and diameter observables.
- `fig1Offspring`, `fig1DownOpen`, `fig1UpOpen`, `fig1Config`, `fig1_partition_witness`: Figure 1
  partition witness.

## Source correspondence

- `percolation.tex` (`arXiv:2109.04958v1`):
  - Section 2 (line 131) & Section 5 (line 379): `infClusterSize_eq_iSup_truncClusterSize`.
  - Section 3 (`\label{fig:tree}`, lines 194–202, 243–244): `fig1_partition_witness`.
  - Section 6 (lines 420–471): `highestWetGenFinset`, `highestWetGenSize`,
    `two_mul_le_dist_imp_highestWetGenSize_pos`, `measurable_highestWetGenSize`,
    `measurableSet_clusterDiamGe`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04958

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Monotone convergence of truncated cluster sizes and generation counts -/

section ClusterConvergenceAndGenerations

private lemma encard_iUnion_finset_of_monotone {α : Type*} {S : ℕ → Finset α}
    (hmono : Monotone fun R ↦ (S R : Set α)) :
    (⋃ R : ℕ, (S R : Set α)).encard = ⨆ R : ℕ, ((S R).card : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun R ↦ ?_)
  · by_cases hfin : (⋃ R : ℕ, (S R : Set α)).Finite
    · obtain ⟨F, hF⟩ := hfin.exists_finset_coe
      have hex : ∀ x ∈ F, ∃ R : ℕ, x ∈ S R := by
        intro x hx
        have hxU : x ∈ ⋃ R : ℕ, (S R : Set α) := hF ▸ Finset.mem_coe.mpr hx
        simpa only [Set.mem_iUnion, Finset.mem_coe] using hxU
      choose f hf using hex
      let R₀ : ℕ := F.attach.sup fun x ↦ f x.1 x.2
      have hsub : (⋃ R : ℕ, (S R : Set α)) ⊆ (S R₀ : Set α) := by
        intro x hx
        rw [← hF, Finset.mem_coe] at hx
        exact hmono (Finset.le_sup (f := fun y : {a // a ∈ F} ↦ f y.1 y.2)
          (Finset.mem_attach F ⟨x, hx⟩)) (hf x hx)
      calc ((⋃ R : ℕ, (S R : Set α)).encard : ℝ≥0∞)
          ≤ ((S R₀ : Set α).encard : ℝ≥0∞) := ENat.toENNReal_le.mpr (Set.encard_le_encard hsub)
        _ = ((S R₀).card : ℝ≥0∞) := by rw [Set.encard_coe_eq_coe_finsetCard]; rfl
        _ ≤ ⨆ R : ℕ, ((S R).card : ℝ≥0∞) := le_iSup (fun R ↦ ((S R).card : ℝ≥0∞)) R₀
    · have hinf : (⋃ R : ℕ, (S R : Set α)).Infinite := hfin
      rw [hinf.encard_eq]
      refine (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
      obtain ⟨N, hN⟩ := exists_nat_ge r
      obtain ⟨T, hT_sub, hT_card⟩ := hinf.exists_subset_card_eq N
      have hex : ∀ x ∈ T, ∃ R : ℕ, x ∈ S R := by
        intro x hx
        have hxU : x ∈ ⋃ R : ℕ, (S R : Set α) := hT_sub hx
        simpa only [Set.mem_iUnion, Finset.mem_coe] using hxU
      choose f hf using hex
      let R₀ : ℕ := T.attach.sup fun x ↦ f x.1 x.2
      have hT_sub_R₀ : T ⊆ S R₀ := by
        intro x hx
        exact Finset.mem_coe.mp (hmono (Finset.le_sup (f := fun y : {a // a ∈ T} ↦ f y.1 y.2)
          (Finset.mem_attach T ⟨x, hx⟩)) (hf x hx))
      have hle_card : N ≤ (S R₀).card := hT_card ▸ Finset.card_le_card hT_sub_R₀
      calc (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (by exact_mod_cast hN)
        _ ≤ ((S R₀).card : ℝ≥0∞) := Nat.cast_le.mpr hle_card
        _ ≤ ⨆ R : ℕ, ((S R).card : ℝ≥0∞) := le_iSup (fun R ↦ ((S R).card : ℝ≥0∞)) R₀
  · calc ((S R).card : ℝ≥0∞)
        = ((S R : Set α).encard : ℝ≥0∞) := by rw [Set.encard_coe_eq_coe_finsetCard]; rfl
      _ ≤ ((⋃ R : ℕ, (S R : Set α)).encard : ℝ≥0∞) :=
        ENat.toENNReal_le.mpr (Set.encard_le_encard (Set.subset_iUnion (fun R ↦ (S R : Set α)) R))

/-- **Monotone convergence of truncated cluster sizes**: for any $x \in \mathcal{T}(c.1)$, the
extended cardinal size of the infinite wet cluster equals $\sup_{R \in \mathbb{N}}
|\mathcal{C}_R(x)|$. -/
theorem infClusterSize_eq_iSup_truncClusterSize {c : BidirGWConfig} {x : List ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) :
    infClusterSize c x = ⨆ R : ℕ, (truncClusterSize c R x : ℝ≥0∞) := by
  have hunion : wetCluster c x = ⋃ R : ℕ, (truncWetFinset c R x : Set (List ℕ)) := by
    ext y
    simp only [mem_wetCluster_iff, Set.mem_iUnion, Finset.mem_coe]
    rw [bidirReachable_iff_exists_truncBidirReachable]
    refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hyR⟩ ↦ ?_⟩
    · rcases Relation.ReflTransGen.cases_head (r := TruncBidirStep c R) hR with
        heq | ⟨_, hstep, _⟩
      · subst heq
        exact ⟨x.length, (mem_truncWetFinset_iff hx le_rfl).mpr Relation.ReflTransGen.refl⟩
      · exact ⟨R, (mem_truncWetFinset_iff hx hstep.1).mpr hR⟩
    · by_cases hxR : x.length ≤ R
      · exact ⟨R, (mem_truncWetFinset_iff hx hxR).mp hyR⟩
      · have hy_ball : y ∈ ulamHarrisBallFinset c.1 R := by
          classical exact (Finset.mem_filter.mp hyR).1
        have hy_reach : TruncBidirReachable c R x y := by
          classical exact (Finset.mem_filter.mp hyR).2
        rcases Relation.ReflTransGen.cases_head (r := TruncBidirStep c R) hy_reach with
          heq | ⟨_, hstep, _⟩
        · subst heq
          exact (hxR (mem_ulamHarrisBallFinset.mp hy_ball).1).elim
        · exact (hxR hstep.1).elim
  have hmono : Monotone (fun R : ℕ ↦ (truncWetFinset c R x : Set (List ℕ))) := by
    intro R₁ R₂ hR y hy
    simp only [Finset.mem_coe] at hy ⊢
    by_cases hxR₁ : x.length ≤ R₁
    · exact (mem_truncWetFinset_iff hx (hxR₁.trans hR)).mpr
        (truncBidirReachable_mono_radius hR ((mem_truncWetFinset_iff hx hxR₁).mp hy))
    · have hy_reach : TruncBidirReachable c R₁ x y := by
        classical exact (Finset.mem_filter.mp hy).2
      rcases Relation.ReflTransGen.cases_head (r := TruncBidirStep c R₁) hy_reach with
        heq | ⟨_, hstep, _⟩
      · subst heq
        have hy_ball : x ∈ ulamHarrisBallFinset c.1 R₁ := by
          classical exact (Finset.mem_filter.mp hy).1
        exact (hxR₁ (mem_ulamHarrisBallFinset.mp hy_ball).1).elim
      · exact (hxR₁ hstep.1).elim
  rw [infClusterSize_def, hunion, encard_iUnion_finset_of_monotone hmono]
  rfl

/-- Relative words $w$ of length $n$ whose concatenation $u_0 \mathbin{++} w$ with the highest wet
vertex $u_0 = x.\mathrm{take}(|x| - D)$ lies in the wet cluster $\mathcal{C}(x)$. -/
def highestWetGenFinset (c : BidirGWConfig) (x : List ℕ) (n : ℕ) : Finset (List ℕ) := by
  classical
  let u₀ := x.take (x.length - highestWetDist c x)
  exact if x ∈ ulamHarrisAliveSet c.1 then
    ((ulamHarrisGenFinset c.1 (u₀.length + n)).filter
      (fun y ↦ u₀ <+: y ∧ BidirReachable c x y)).image (fun y ↦ y.drop u₀.length)
  else ∅

/-- Generation size $X_n = \mathrm{card}(\mathcal{C}_n)$ of wet vertices at distance $n$ from the
highest wet vertex $u_0 = x.\mathrm{take}(|x| - D)$. -/
def highestWetGenSize (c : BidirGWConfig) (x : List ℕ) (n : ℕ) : ℕ :=
  (highestWetGenFinset c x n).card

/-- Definitional unfolding of `highestWetGenSize`. -/
theorem highestWetGenSize_def (c : BidirGWConfig) (x : List ℕ) (n : ℕ) :
    highestWetGenSize c x n = (highestWetGenFinset c x n).card := rfl

/-- Membership characterization for `highestWetGenFinset` when $x \in \mathcal{T}(c.1)$. -/
theorem mem_highestWetGenFinset_iff {c : BidirGWConfig} {x w : List ℕ} {n : ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) :
    w ∈ highestWetGenFinset c x n ↔
      w.length = n ∧ x.take (x.length - highestWetDist c x) ++ w ∈ wetCluster c x := by
  classical
  let u₀ := x.take (x.length - highestWetDist c x)
  have hunfold : highestWetGenFinset c x n =
      ((ulamHarrisGenFinset c.1 (u₀.length + n)).filter
        (fun y ↦ u₀ <+: y ∧ BidirReachable c x y)).image (fun y ↦ y.drop u₀.length) := by
    simp only [highestWetGenFinset, u₀]
    exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim
  rw [hunfold]
  simp only [Finset.mem_image, Finset.mem_filter, mem_ulamHarrisGenFinset, mem_wetCluster_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨⟨hy_len, _⟩, hy_pref, hy_reach⟩, hdrop⟩
    rcases hy_pref with ⟨t, rfl⟩
    simp only [List.length_append, List.drop_left] at hy_len hdrop
    subst hdrop
    exact ⟨by omega, hy_reach⟩
  · rintro ⟨hw_len, hw_reach⟩
    refine ⟨u₀ ++ w, ⟨⟨by simp [hw_len], ?_⟩, List.prefix_append u₀ w, hw_reach⟩, by simp⟩
    exact mem_wetCluster_subset_alive hx hw_reach

private def ulamHarrisRootWalk (u : List ℕ) : ulamHarrisGraph.Walk [] u :=
  List.reverseRecOn u SimpleGraph.Walk.nil fun v i ih ↦
    ih.append (SimpleGraph.Walk.cons (ulamHarrisGraph_adj_snoc v i) SimpleGraph.Walk.nil)

private lemma dist_aliveTreeGraph_eq_ulamHarrisGraph (ω : List ℕ → ℕ) {y z : List ℕ}
    (hy : y ∈ ulamHarrisAliveSet ω) (hz : z ∈ ulamHarrisAliveSet ω) :
    (aliveTreeGraph ω).dist ⟨y, hy⟩ ⟨z, hz⟩ = ulamHarrisGraph.dist y z := by
  let hom : aliveTreeGraph ω →g ulamHarrisGraph :=
    { toFun := Subtype.val, map_rel' := aliveTreeGraph_adj.mp }
  obtain ⟨p, hp⟩ := (connected_aliveTreeGraph ω ⟨y, hy⟩ ⟨z, hz⟩).exists_walk_length_eq_dist
  have hle₁ : ulamHarrisGraph.dist y z ≤ (aliveTreeGraph ω).dist ⟨y, hy⟩ ⟨z, hz⟩ := by
    rw [← hp, ← SimpleGraph.Walk.length_map hom]
    exact SimpleGraph.dist_le (p.map hom)
  obtain ⟨p₀⟩ := connected_aliveTreeGraph ω ⟨y, hy⟩ ⟨z, hz⟩
  have hq₀_path : (p₀.bypass.map hom).IsPath :=
    p₀.bypass_isPath.map Subtype.val_injective
  obtain ⟨q, hq⟩ :=
    ((ulamHarrisRootWalk y).reverse.append
      (ulamHarrisRootWalk z)).reachable.exists_walk_length_eq_dist
  have hpath_eq : p₀.bypass.map hom = q.bypass :=
    congrArg Subtype.val
      ((isAcyclic_ulamHarrisGraph.subsingleton_path y z).elim
        ⟨p₀.bypass.map hom, hq₀_path⟩ ⟨q.bypass, q.bypass_isPath⟩)
  have hle₂ : (aliveTreeGraph ω).dist ⟨y, hy⟩ ⟨z, hz⟩ ≤ ulamHarrisGraph.dist y z := by
    calc (aliveTreeGraph ω).dist ⟨y, hy⟩ ⟨z, hz⟩
        ≤ p₀.bypass.length := SimpleGraph.dist_le p₀.bypass
      _ = (p₀.bypass.map hom).length := (SimpleGraph.Walk.length_map hom _).symm
      _ = q.bypass.length := by rw [hpath_eq]
      _ ≤ q.length := q.length_bypass_le_length
      _ = ulamHarrisGraph.dist y z := hq
  exact le_antisymm hle₂ hle₁

private lemma dist_aliveTreeGraph_of_prefix {ω : List ℕ → ℕ} {u₀ y : List ℕ}
    (hu₀ : u₀ ∈ ulamHarrisAliveSet ω) (hy : y ∈ ulamHarrisAliveSet ω) (hpref : u₀ <+: y) :
    (aliveTreeGraph ω).dist ⟨u₀, hu₀⟩ ⟨y, hy⟩ = y.length - u₀.length := by
  rcases hpref with ⟨v, rfl⟩
  have hv : v ∈ ulamHarrisAliveSet (ulamHarrisShift u₀ ω) :=
    (mem_ulamHarrisAliveSet_append_iff.mp hy).2
  have hle₁ : (aliveTreeGraph ω).dist ⟨u₀, hu₀⟩ ⟨u₀ ++ v, hy⟩ ≤ v.length := by
    have hle := SimpleGraph.dist_le
      ((aliveRootWalk (ulamHarrisShift u₀ ω) ⟨v, hv⟩).map (subtreeAliveEmb hu₀).toHom)
    rw [SimpleGraph.Walk.length_map (subtreeAliveEmb hu₀).toHom, length_aliveRootWalk] at hle
    have h0 : subtreeAliveEmb hu₀ (aliveRoot (ulamHarrisShift u₀ ω)) = ⟨u₀, hu₀⟩ :=
      subtreeAliveEmb_root hu₀
    have h1 : subtreeAliveEmb hu₀ ⟨v, hv⟩ = ⟨u₀ ++ v, hy⟩ :=
      Subtype.ext (subtreeAliveEmb_apply_coe hu₀ ⟨v, hv⟩)
    simp only [SimpleGraph.Embedding.coe_toHom] at hle
    rwa [h0, h1] at hle
  have htri := (connected_aliveTreeGraph ω).dist_triangle (u := aliveRoot ω)
    (v := ⟨u₀, hu₀⟩) (w := ⟨u₀ ++ v, hy⟩)
  rw [dist_aliveRoot, dist_aliveRoot, List.length_append] at htri
  dsimp only at htri
  have hle₂ : v.length ≤ (aliveTreeGraph ω).dist ⟨u₀, hu₀⟩ ⟨u₀ ++ v, hy⟩ := by omega
  have heq : (aliveTreeGraph ω).dist ⟨u₀, hu₀⟩ ⟨u₀ ++ v, hy⟩ = v.length := le_antisymm hle₁ hle₂
  rw [heq, List.length_append, Nat.add_sub_cancel_left]

private lemma downwardOpenFrom_prefix_take {c : BidirGWConfig} {u w : List ℕ} (m : ℕ)
    (hd : DownwardOpenFrom c u w) : DownwardOpenFrom c u (w.take m) := by
  induction w generalizing u m with
  | nil => simp
  | cons i w' ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases hd with ⟨hi, hopen, hd'⟩
      exact ⟨hi, hopen, ih m hd'⟩

/-- **Diameter-to-generation positivity**: if $x \in \mathcal{T}(c.1)$, the wet cluster
$\mathcal{C}(x)$ has diameter at least $2n$, and $n > |x|$, then the $n$-th generation from the
highest wet vertex is nonempty (`0 < highestWetGenSize c x n`). -/
theorem two_mul_le_dist_imp_highestWetGenSize_pos {c : BidirGWConfig} {x : List ℕ} {n : ℕ}
    (hx : x ∈ ulamHarrisAliveSet c.1) (hdiam : clusterDiamGe c x (2 * n))
    (hn : x.length < n) : 0 < highestWetGenSize c x n := by
  rcases hdiam with ⟨y, hy_wet, z, hz_wet, hy, hz, hdist⟩
  let D := highestWetDist c x
  let u₀ := x.take (x.length - D)
  have hu₀_alive : u₀ ∈ ulamHarrisAliveSet c.1 :=
    mem_ulamHarrisAliveSet_of_prefix (List.take_prefix _ x) hx
  have hanc_step : ∀ {v : List ℕ}, v ∈ wetCluster c x →
      u₀ <+: v ∧ ∀ {m : ℕ}, x.length ≤ m → m ≤ v.length → v.take m ∈ wetCluster c x := by
    intro v hv
    rcases (bidirReachable_iff_ancestor_down hx).mp hv with ⟨k, hk, hup, w, rfl, hd⟩
    have hkD : k ≤ D := (upwardOpen_iff_le_highestWetDist hk).mp hup
    have htake_pref : u₀ <+: x.take (x.length - k) := by
      have hlen : x.length - D ≤ x.length - k := by omega
      have htake : (x.take (x.length - k)).take (x.length - D) = u₀ := by
        simp [u₀, List.take_take, Nat.min_eq_left hlen]
      rw [← htake]
      exact List.take_prefix _ _
    refine ⟨htake_pref.trans (List.prefix_append _ _), fun {m} hxm _ ↦ ?_⟩
    have hk_len : (x.take (x.length - k)).length ≤ m :=
      ((List.length_take_le _ _).trans (Nat.sub_le _ _)).trans hxm
    rw [List.take_append, List.take_of_length_le hk_len]
    refine (bidirReachable_iff_ancestor_down hx).mpr ⟨k, hk, hup,
      w.take (m - (x.take (x.length - k)).length), rfl, ?_⟩
    exact downwardOpenFrom_prefix_take _ hd
  rcases hanc_step hy_wet with ⟨hu₀y, hy_take⟩
  rcases hanc_step hz_wet with ⟨hu₀z, hz_take⟩
  have htri : (aliveTreeGraph c.1).dist ⟨y, hy⟩ ⟨z, hz⟩ ≤
      (y.length - u₀.length) + (z.length - u₀.length) := by
    calc (aliveTreeGraph c.1).dist ⟨y, hy⟩ ⟨z, hz⟩
        ≤ (aliveTreeGraph c.1).dist ⟨y, hy⟩ ⟨u₀, hu₀_alive⟩ +
            (aliveTreeGraph c.1).dist ⟨u₀, hu₀_alive⟩ ⟨z, hz⟩ :=
          (connected_aliveTreeGraph c.1).dist_triangle
      _ = (aliveTreeGraph c.1).dist ⟨u₀, hu₀_alive⟩ ⟨y, hy⟩ +
            (aliveTreeGraph c.1).dist ⟨u₀, hu₀_alive⟩ ⟨z, hz⟩ := by
          rw [SimpleGraph.dist_comm]
      _ = (y.length - u₀.length) + (z.length - u₀.length) := by
          rw [dist_aliveTreeGraph_of_prefix hu₀_alive hy hu₀y,
            dist_aliveTreeGraph_of_prefix hu₀_alive hz hu₀z]
  have hbranch : n ≤ y.length - u₀.length ∨ n ≤ z.length - u₀.length := by omega
  have extract_witness : ∀ {v : List ℕ}, u₀ <+: v → n ≤ v.length - u₀.length →
      (∀ {m : ℕ}, x.length ≤ m → m ≤ v.length → v.take m ∈ wetCluster c x) →
      0 < highestWetGenSize c x n := by
    intro v hu₀v hnv hv_take
    rcases hu₀v with ⟨t, rfl⟩
    simp only [List.length_append, Nat.add_sub_cancel_left] at hnv hv_take
    have hu₀_le : u₀.length ≤ x.length := (List.length_take_le _ _).trans (Nat.sub_le _ _)
    have hxm : x.length ≤ u₀.length + n := by omega
    have hw_mem : t.take n ∈ highestWetGenFinset c x n := by
      refine (mem_highestWetGenFinset_iff hx).mpr ⟨List.length_take_of_le hnv, ?_⟩
      have htake_eq : (u₀ ++ t).take (u₀.length + n) = u₀ ++ t.take n := by
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right u₀.length n),
          Nat.add_sub_cancel_left]
      rw [← htake_eq]
      exact hv_take hxm (Nat.add_le_add_left hnv u₀.length)
    exact Finset.card_pos.mpr ⟨_, hw_mem⟩
  rcases hbranch with hny | hnz
  · exact extract_witness hu₀y hny hy_take
  · exact extract_witness hu₀z hnz hz_take

end ClusterConvergenceAndGenerations

/-! ### 2. Product measurability of cluster and diameter observables -/

section Measurability

private lemma measurable_ulamHarrisAlive_apply (x : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω x) := by
  induction x using List.reverseRecOn with
  | nil => simp [measurable_const]
  | append_singleton u i ih =>
    simp_rw [ulamHarrisAlive_snoc]
    have hstep : Measurable (fun ω : List ℕ → ℕ ↦ decide (i < ω u)) :=
      (measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp (measurable_pi_apply u)
    exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp (ih.prodMk hstep)

private lemma measurable_downwardOpenFrom (u w : List ℕ) :
    MeasurableSet {c : BidirGWConfig | DownwardOpenFrom c u w} := by
  induction w generalizing u with
  | nil => simp
  | cons i w' ih =>
    simp only [downwardOpenFrom_cons, Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (ih (u ++ [i])))
    · exact measurableSet_lt measurable_const ((measurable_pi_apply u).comp measurable_fst)
    · exact (measurableSet_singleton true).preimage
        ((measurable_pi_apply (u ++ [i])).comp (measurable_fst.comp measurable_snd))

/-- Product measurability of `highestWetDist · x` on `BidirGWConfig`. -/
@[fun_prop]
theorem measurable_highestWetDist (x : List ℕ) :
    Measurable (fun c : BidirGWConfig ↦ highestWetDist c x) := by
  let proj : BidirGWConfig → (Fin x.length → Bool) :=
    fun c m ↦ c.2.2 (x.take (x.length - m.1))
  let eval : (Fin x.length → Bool) → ℕ := fun b ↦
    ((Finset.range (x.length + 1)).filter
      (fun k ↦ ∀ m : Fin x.length, m.1 < k → b m = true)).sup id
  have h_eq : (fun c : BidirGWConfig ↦ highestWetDist c x) = eval ∘ proj := by
    funext c
    simp only [Function.comp_apply, highestWetDist_def, eval, proj]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hk
    refine ⟨fun h m hm ↦ h m.1 hm, fun h m hm ↦ h ⟨m, by omega⟩ hm⟩
  rw [h_eq]
  refine (measurable_of_countable eval).comp (measurable_pi_iff.mpr fun m ↦ ?_)
  exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

private def subtreeWetStepKernel (m : ℕ) (u : List ℕ) (p : BidirGWConfig × ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range p.2,
    if p.1.2.1 (u ++ [i]) = true then subtreeWetSize p.1 m (u ++ [i]) else 0

/-- Product measurability of `subtreeWetSize · m u` on `BidirGWConfig`. -/
@[fun_prop]
theorem measurable_subtreeWetSize (m : ℕ) (u : List ℕ) :
    Measurable (fun c : BidirGWConfig ↦ subtreeWetSize c m u) := by
  induction m generalizing u with
  | zero =>
    simp only [subtreeWetSize_def, subtreeWetFinset_zero, Finset.card_singleton]
    exact measurable_const
  | succ m ih =>
    have hrec : (fun c : BidirGWConfig ↦ subtreeWetSize c (m + 1) u) =
        fun c ↦ subtreeWetStepKernel m u (c, c.1 u) := by
      funext c
      simp only [subtreeWetSize_def, subtreeWetFinset_succ, subtreeWetStepKernel]
      have hnotMem : ([] : List ℕ) ∉ (Finset.range (c.1 u)).biUnion fun i ↦
          if c.2.1 (u ++ [i]) = true then
            (subtreeWetFinset c m (u ++ [i])).image (fun w ↦ i :: w)
          else ∅ := by
        simp only [Finset.mem_biUnion, Finset.mem_range, not_exists, not_and]
        intro i _ hmem
        by_cases hopen : c.2.1 (u ++ [i]) = true <;> simp [hopen] at hmem
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_biUnion, add_comm]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · rw [Finset.card_image_of_injective _ List.cons_injective]
        · simp
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
        by_cases h1 : c.2.1 (u ++ [i]) = true <;> by_cases h2 : c.2.1 (u ++ [j]) = true
        · simp only [h1, h2, ↓reduceIte, Finset.mem_image] at hwi hwj
          rcases hwi with ⟨a, _, rfl⟩
          rcases hwj with ⟨b, _, heq⟩
          exact (List.cons.inj heq).1.symm
        · simp [h2] at hwj
        · simp [h1] at hwi
        · simp [h1] at hwi
    rw [hrec]
    have hkern : ∀ k : ℕ, Measurable (fun c : BidirGWConfig ↦ subtreeWetStepKernel m u (c, k)) :=
      fun k ↦ (Finset.measurable_sum (Finset.range k) fun i _ ↦
        Measurable.ite
          ((measurableSet_singleton true).preimage
            ((measurable_pi_apply (u ++ [i])).comp (measurable_fst.comp measurable_snd)))
          (ih (u ++ [i])) measurable_const).const_add 1
    exact (measurable_from_prod_countable_left hkern).comp
      (measurable_id.prodMk ((measurable_pi_apply u).comp measurable_fst))

private def subtreeDiffStepKernel (m : ℕ) (u : List ℕ) (avoidIdx : ℕ)
    (p : BidirGWConfig × ℕ) : ℕ :=
  1 + ∑ i ∈ (Finset.range p.2).erase avoidIdx,
    if p.1.2.1 (u ++ [i]) = true then subtreeWetSize p.1 (m - 1) (u ++ [i]) else 0

/-- Product measurability of `subtreeDiffWetSize · m u avoidIdx` on `BidirGWConfig`. -/
@[fun_prop]
theorem measurable_subtreeDiffWetSize (m : ℕ) (u : List ℕ) (avoidIdx : ℕ) :
    Measurable (fun c : BidirGWConfig ↦ subtreeDiffWetSize c m u avoidIdx) := by
  cases m with
  | zero =>
    simp only [subtreeDiffWetSize_zero]
    exact measurable_const
  | succ m =>
    have h_eq : (fun c : BidirGWConfig ↦ subtreeDiffWetSize c (m + 1) u avoidIdx) =
        fun c ↦ subtreeDiffStepKernel (m + 1) u avoidIdx (c, c.1 u) := by
      funext c
      simp only [subtreeDiffWetSize_succ, subtreeDiffStepKernel, Nat.add_sub_cancel]
    rw [h_eq]
    have hkern : ∀ k : ℕ,
        Measurable (fun c : BidirGWConfig ↦ subtreeDiffStepKernel (m + 1) u avoidIdx (c, k)) :=
      fun k ↦ (Finset.measurable_sum ((Finset.range k).erase avoidIdx) fun i _ ↦
        Measurable.ite
          ((measurableSet_singleton true).preimage
            ((measurable_pi_apply (u ++ [i])).comp (measurable_fst.comp measurable_snd)))
          (measurable_subtreeWetSize m (u ++ [i])) measurable_const).const_add 1
    exact (measurable_from_prod_countable_left hkern).comp
      (measurable_id.prodMk ((measurable_pi_apply u).comp measurable_fst))

private def truncClusterSumKernel (R : ℕ) (x : List ℕ) (p : BidirGWConfig × ℕ) : ℕ :=
  subtreeWetSize p.1 (R - x.length) x +
    ∑ i ∈ Finset.Icc 1 p.2,
      subtreeDiffWetSize p.1 (R - (x.length - i)) (x.take (x.length - i))
        (x.getD (x.length - i) 0)

/-- Product measurability of `truncClusterSize · R x` on `BidirGWConfig`. -/
@[fun_prop]
theorem measurable_truncClusterSize (R : ℕ) (x : List ℕ) :
    Measurable (fun c : BidirGWConfig ↦ truncClusterSize c R x) := by
  classical
  by_cases hxR : x.length ≤ R
  · have halive_meas : MeasurableSet {c : BidirGWConfig | x ∈ ulamHarrisAliveSet c.1} :=
      (measurableSet_singleton true).preimage
        ((measurable_ulamHarrisAlive_apply x).comp measurable_fst)
    have hkern : ∀ D : ℕ,
        Measurable (fun c : BidirGWConfig ↦ truncClusterSumKernel R x (c, D)) :=
      fun D ↦ (measurable_subtreeWetSize (R - x.length) x).add
        (Finset.measurable_sum (Finset.Icc 1 D) fun i _ ↦ measurable_subtreeDiffWetSize _ _ _)
    have hsum_meas : Measurable (fun c : BidirGWConfig ↦
        truncClusterSumKernel R x (c, highestWetDist c x)) :=
      (measurable_from_prod_countable_left hkern).comp
        (measurable_id.prodMk (measurable_highestWetDist x))
    have h_eq : (fun c : BidirGWConfig ↦ truncClusterSize c R x) =
        fun c ↦ if x ∈ ulamHarrisAliveSet c.1 then
          truncClusterSumKernel R x (c, highestWetDist c x)
        else 0 := by
      funext c
      split_ifs with hx
      · exact truncClusterSize_eq_sum hx hxR
      · simp only [truncClusterSize_def, Finset.card_eq_zero]
        ext y
        simp only [truncWetFinset_def, Finset.mem_filter, mem_ulamHarrisBallFinset,
          Finset.notMem_empty, iff_false, not_and]
        intro ⟨_, hy_alive⟩ hy_reach
        have hy_wet : y ∈ wetCluster c x :=
          Relation.ReflTransGen.mono
            (fun (_ _ : List ℕ) (hs : TruncBidirStep c R _ _) ↦ hs.2.2) _ _ hy_reach
        rw [wetCluster_eq_singleton_of_not_alive hx, Set.mem_singleton_iff] at hy_wet
        subst hy_wet
        exact hx hy_alive
    rw [h_eq]
    exact Measurable.ite halive_meas hsum_meas measurable_const
  · have h_eq : (fun c : BidirGWConfig ↦ truncClusterSize c R x) = fun _ ↦ 0 := by
      funext c
      simp only [truncClusterSize_def, Finset.card_eq_zero]
      ext y
      simp only [truncWetFinset_def, Finset.mem_filter, mem_ulamHarrisBallFinset,
        Finset.notMem_empty, iff_false, not_and]
      intro ⟨hyR, _⟩ hy_reach
      rcases Relation.ReflTransGen.cases_head hy_reach with rfl | ⟨_, hstep, _⟩
      · exact hxR hyR
      · exact hxR hstep.1
    rw [h_eq]
    exact measurable_const

/-- Product measurability of `infClusterSize · x` on `BidirGWConfig`. -/
@[fun_prop]
theorem measurable_infClusterSize (x : List ℕ) :
    Measurable (fun c : BidirGWConfig ↦ infClusterSize c x) := by
  classical
  have halive_meas : MeasurableSet {c : BidirGWConfig | x ∈ ulamHarrisAliveSet c.1} :=
    (measurableSet_singleton true).preimage
      ((measurable_ulamHarrisAlive_apply x).comp measurable_fst)
  have h_eq : (fun c : BidirGWConfig ↦ infClusterSize c x) =
      fun c ↦ if x ∈ ulamHarrisAliveSet c.1 then
        ⨆ R : ℕ, (truncClusterSize c R x : ℝ≥0∞)
      else 1 := by
    funext c
    split_ifs with hx
    · exact infClusterSize_eq_iSup_truncClusterSize hx
    · simp [infClusterSize_def, wetCluster_eq_singleton_of_not_alive hx]
  rw [h_eq]
  refine Measurable.ite halive_meas ?_ measurable_const
  exact Measurable.iSup fun R ↦
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_truncClusterSize R x)

private lemma measurableSet_bidirReachable (x y : List ℕ) :
    MeasurableSet {c : BidirGWConfig | BidirReachable c x y} := by
  have halive_meas : MeasurableSet {c : BidirGWConfig | x ∈ ulamHarrisAliveSet c.1} :=
    (measurableSet_singleton true).preimage
      ((measurable_ulamHarrisAlive_apply x).comp measurable_fst)
  have hbranch : MeasurableSet {c : BidirGWConfig |
      ∃ k ≤ x.length, UpwardOpen c x k ∧
        ∃ w, y = x.take (x.length - k) ++ w ∧ DownwardOpenFrom c (x.take (x.length - k)) w} := by
    have heq : {c : BidirGWConfig |
        ∃ k ≤ x.length, UpwardOpen c x k ∧
          ∃ w, y = x.take (x.length - k) ++ w ∧ DownwardOpenFrom c (x.take (x.length - k)) w} =
        ⋃ k ∈ Finset.range (x.length + 1),
          {c : BidirGWConfig | UpwardOpen c x k} ∩
          {c : BidirGWConfig | x.take (x.length - k) <+: y ∧
            DownwardOpenFrom c (x.take (x.length - k)) (y.drop (x.length - k))} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, hup, w, rfl, hd⟩
        have hlen : (x.take (x.length - k)).length = x.length - k :=
          List.length_take_of_le (by omega)
        refine ⟨k, Nat.lt_succ_of_le hk, hup, List.prefix_append _ _, ?_⟩
        simpa [hlen] using hd
      · rintro ⟨k, hk, hup, hpref, hd⟩
        rcases hpref with ⟨w, rfl⟩
        have hlen : (x.take (x.length - k)).length = x.length - k :=
          List.length_take_of_le (by omega)
        refine ⟨k, Nat.le_of_lt_succ hk, hup, w, rfl, ?_⟩
        simpa [hlen] using hd
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun k _ ↦ MeasurableSet.inter ?_ ?_
    · have hup_eq : {c : BidirGWConfig | UpwardOpen c x k} =
          ⋂ m ∈ Finset.range k, {c : BidirGWConfig | c.2.2 (x.take (x.length - m)) = true} := by
        ext c; simp [upwardOpen_iff]
      rw [hup_eq]
      exact Finset.measurableSet_biInter _ fun m _ ↦
        (measurableSet_singleton true).preimage
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
    · by_cases hpref : x.take (x.length - k) <+: y
      · simpa [hpref] using measurable_downwardOpenFrom (x.take (x.length - k))
          (y.drop (x.length - k))
      · simp [hpref]
  have hset_eq : {c : BidirGWConfig | BidirReachable c x y} =
      ({c : BidirGWConfig | x ∈ ulamHarrisAliveSet c.1} ∩
        {c : BidirGWConfig |
          ∃ k ≤ x.length, UpwardOpen c x k ∧
            ∃ w, y = x.take (x.length - k) ++ w ∧
              DownwardOpenFrom c (x.take (x.length - k)) w}) ∪
      ({c : BidirGWConfig | x ∈ ulamHarrisAliveSet c.1}ᶜ ∩ {c : BidirGWConfig | y = x}) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hx : x ∈ ulamHarrisAliveSet c.1
    · simp [hx, bidirReachable_iff_ancestor_down hx]
    · have hsing := wetCluster_eq_singleton_of_not_alive hx
      have hreach : BidirReachable c x y ↔ y = x := by
        rw [← mem_wetCluster_iff, hsing, Set.mem_singleton_iff]
      simp [hx, hreach]
  rw [hset_eq]
  exact (halive_meas.inter hbranch).union (halive_meas.compl.inter (MeasurableSet.const _))

private def genSumStepKernel (L : ℕ) (u : List ℕ) (f : BidirGWConfig → List ℕ → ℕ)
    (p : BidirGWConfig × ℕ) : ℕ :=
  ∑ i ∈ Finset.range p.2,
    ∑ w' ∈ ulamHarrisGenFinset (ulamHarrisShift (u ++ [i]) p.1.1) L, f p.1 ((u ++ [i]) ++ w')

private lemma measurable_sum_ulamHarrisGenFinset (L : ℕ) (u : List ℕ)
    (f : BidirGWConfig → List ℕ → ℕ) (hf : ∀ w, Measurable (fun c ↦ f c w)) :
    Measurable (fun c : BidirGWConfig ↦
      ∑ w ∈ ulamHarrisGenFinset (ulamHarrisShift u c.1) L, f c (u ++ w)) := by
  induction L generalizing u f with
  | zero =>
    simp only [ulamHarrisGenFinset_zero, Finset.sum_singleton, List.append_nil]
    exact hf u
  | succ L ih =>
    have hrec : (fun c : BidirGWConfig ↦
        ∑ w ∈ ulamHarrisGenFinset (ulamHarrisShift u c.1) (L + 1), f c (u ++ w)) =
        fun c ↦ genSumStepKernel L u f (c, c.1 u) := by
      funext c
      dsimp only [genSumStepKernel]
      rw [ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift, Finset.sum_biUnion]
      · simp only [ulamHarrisShift_apply, List.append_nil, ulamHarrisShift_append]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        simp [List.append_assoc]
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hwi hwj
        rcases hwi with ⟨w₁, _, rfl⟩
        rcases hwj with ⟨w₂, _, heq⟩
        exact (List.cons.inj heq).1.symm
    rw [hrec]
    have hkern : ∀ k : ℕ,
        Measurable (fun c : BidirGWConfig ↦ genSumStepKernel L u f (c, k)) :=
      fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦ ih (u ++ [i]) f hf
    exact (measurable_from_prod_countable_left hkern).comp
      (measurable_id.prodMk ((measurable_pi_apply u).comp measurable_fst))

private lemma measurable_sum_ulamHarrisBallFinset (R : ℕ)
    (f : BidirGWConfig → List ℕ → ℕ) (hf : ∀ w, Measurable (fun c ↦ f c w)) :
    Measurable (fun c : BidirGWConfig ↦ ∑ w ∈ ulamHarrisBallFinset c.1 R, f c w) := by
  have hrec : ∀ c : BidirGWConfig,
      ∑ w ∈ ulamHarrisBallFinset c.1 R, f c w =
        ∑ L ∈ Finset.range (R + 1),
          ∑ w ∈ ulamHarrisGenFinset (ulamHarrisShift [] c.1) L, f c ([] ++ w) := by
    intro c
    rw [ulamHarrisBallFinset_apply, Finset.sum_biUnion]
    · simp
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
      rw [mem_ulamHarrisGenFinset] at hwi hwj
      exact hwi.1.symm.trans hwj.1
  rw [funext hrec]
  exact Finset.measurable_sum (Finset.range (R + 1)) fun L _ ↦
    measurable_sum_ulamHarrisGenFinset L [] f hf

private def highestWetGenKernel (x : List ℕ) (n : ℕ) (p : BidirGWConfig × ℕ) : ℕ := by
  classical
  exact ∑ y ∈ ulamHarrisGenFinset (ulamHarrisShift [] p.1.1)
      ((x.take (x.length - p.2)).length + n),
    if x.take (x.length - p.2) <+: ([] ++ y) ∧ BidirReachable p.1 x ([] ++ y) then 1 else 0

/-- Product measurability of `highestWetGenSize · x n` on `BidirGWConfig`. -/
@[fun_prop]
theorem measurable_highestWetGenSize (x : List ℕ) (n : ℕ) :
    Measurable (fun c : BidirGWConfig ↦ highestWetGenSize c x n) := by
  classical
  have halive_meas : MeasurableSet {c : BidirGWConfig | x ∈ ulamHarrisAliveSet c.1} :=
    (measurableSet_singleton true).preimage
      ((measurable_ulamHarrisAlive_apply x).comp measurable_fst)
  have hkern : ∀ D : ℕ, Measurable (fun c : BidirGWConfig ↦ highestWetGenKernel x n (c, D)) := by
    intro D
    exact measurable_sum_ulamHarrisGenFinset ((x.take (x.length - D)).length + n) []
      (fun c y ↦ if x.take (x.length - D) <+: y ∧ BidirReachable c x y then 1 else 0) fun y ↦ by
        by_cases hpref : x.take (x.length - D) <+: y
        · simp only [hpref, true_and]
          exact Measurable.ite (measurableSet_bidirReachable x y) measurable_const measurable_const
        · simp [hpref]
  have h_eq : (fun c : BidirGWConfig ↦ highestWetGenSize c x n) =
      fun c ↦ if x ∈ ulamHarrisAliveSet c.1 then
        highestWetGenKernel x n (c, highestWetDist c x)
      else 0 := by
    funext c
    simp only [highestWetGenSize, highestWetGenFinset, highestWetGenKernel]
    split_ifs with hx
    · rw [Finset.card_image_of_injOn]
      · simp only [ulamHarrisShift_nil, List.nil_append, Finset.card_filter]
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy₁ hy₂
        rcases hy₁.2.1 with ⟨t₁, rfl⟩
        rcases hy₂.2.1 with ⟨t₂, rfl⟩
        simp only [List.drop_left] at heq
        rw [heq]
    · rfl
  rw [h_eq]
  refine Measurable.ite halive_meas ?_ measurable_const
  exact (measurable_from_prod_countable_left hkern).comp
    (measurable_id.prodMk (measurable_highestWetDist x))

/-- Product measurability of the diameter threshold event `{c | clusterDiamGe c x m}` on
`BidirGWConfig`. -/
theorem measurableSet_clusterDiamGe (x : List ℕ) (m : ℕ) :
    MeasurableSet {c : BidirGWConfig | clusterDiamGe c x m} := by
  classical
  let indPair : BidirGWConfig → List ℕ → List ℕ → ℕ := fun c y z ↦
    if BidirReachable c x y ∧ BidirReachable c x z ∧ m ≤ ulamHarrisGraph.dist y z then 1 else 0
  have hindPair_meas : ∀ y z : List ℕ, Measurable (fun c ↦ indPair c y z) := fun y z ↦ by
    dsimp only [indPair]
    by_cases hdist : m ≤ ulamHarrisGraph.dist y z
    · simp only [hdist, and_true]
      exact Measurable.ite ((measurableSet_bidirReachable x y).inter
        (measurableSet_bidirReachable x z)) measurable_const measurable_const
    · simp [hdist]
  have heq : {c : BidirGWConfig | clusterDiamGe c x m} =
      ⋃ R : ℕ, {c : BidirGWConfig |
        0 < ∑ y ∈ ulamHarrisBallFinset c.1 R, ∑ z ∈ ulamHarrisBallFinset c.1 R, indPair c y z} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, clusterDiamGe_iff, mem_wetCluster_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy_reach, z, hz_reach, hy_alive, hz_alive, hdist⟩
      rw [dist_aliveTreeGraph_eq_ulamHarrisGraph c.1 hy_alive hz_alive] at hdist
      let R := max y.length z.length
      have hy_ball : y ∈ ulamHarrisBallFinset c.1 R :=
        mem_ulamHarrisBallFinset.mpr ⟨le_max_left _ _, hy_alive⟩
      have hz_ball : z ∈ ulamHarrisBallFinset c.1 R :=
        mem_ulamHarrisBallFinset.mpr ⟨le_max_right _ _, hz_alive⟩
      refine ⟨R, Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨y, hy_ball, ?_⟩⟩
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨z, hz_ball, ?_⟩
      simp [indPair, hy_reach, hz_reach, hdist]
    · rintro ⟨R, hpos⟩
      obtain ⟨y, hy_ball, hpos_y⟩ :=
        (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hpos
      obtain ⟨z, hz_ball, hpos_z⟩ :=
        (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hpos_y
      dsimp only [indPair] at hpos_z
      split_ifs at hpos_z with hcond
      · rcases hcond with ⟨hy_reach, hz_reach, hdist⟩
        have hy_alive : y ∈ ulamHarrisAliveSet c.1 := (mem_ulamHarrisBallFinset.mp hy_ball).2
        have hz_alive : z ∈ ulamHarrisAliveSet c.1 := (mem_ulamHarrisBallFinset.mp hz_ball).2
        rw [← dist_aliveTreeGraph_eq_ulamHarrisGraph c.1 hy_alive hz_alive] at hdist
        exact ⟨y, hy_reach, z, hz_reach, hy_alive, hz_alive, hdist⟩
      · simp at hpos_z
  rw [heq]
  refine MeasurableSet.iUnion fun R ↦ ?_
  have hsum_meas : Measurable (fun c : BidirGWConfig ↦
      ∑ y ∈ ulamHarrisBallFinset c.1 R, ∑ z ∈ ulamHarrisBallFinset c.1 R, indPair c y z) :=
    measurable_sum_ulamHarrisBallFinset R _ fun y ↦
      measurable_sum_ulamHarrisBallFinset R _ fun z ↦ hindPair_meas y z
  exact measurableSet_lt measurable_const hsum_meas

end Measurability

/-! ### 3. Concrete Figure 1 disjoint subtree partition sanity check -/

section Fig1Benchmark

/-- Offspring counts of the concrete tree realization in Figure 1 of `arXiv:2109.04958v1`. -/
def fig1Offspring : List ℕ → ℕ
  | [] => 3
  | [2] => 2
  | [2, 0] => 2
  | [2, 0, 0] => 2
  | [2, 0, 1] => 2
  | [2, 1] => 2
  | [2, 1, 0] => 1
  | [2, 1, 1] => 3
  | _ => 0

/-- Downward open edge indicators of the concrete realization in Figure 1 of
`arXiv:2109.04958v1`. -/
def fig1DownOpen : List ℕ → Bool
  | [2, 1, 1, 0] => true
  | [2, 1, 1, 1] => true
  | [2, 1, 0] => true
  | [2, 0] => true
  | [2, 0, 1] => true
  | [2, 0, 1, 0] => true
  | [2, 0, 1, 1] => true
  | _ => false

/-- Upward open edge indicators of the concrete realization in Figure 1 of `arXiv:2109.04958v1`. -/
def fig1UpOpen : List ℕ → Bool
  | [2, 1, 1] => true
  | [2, 1] => true
  | _ => false

/-- Concrete bidirectional percolation configuration matching Figure 1 of `arXiv:2109.04958v1`. -/
def fig1Config : BidirGWConfig :=
  (fig1Offspring, fig1DownOpen, fig1UpOpen)

/-- **Figure 1 sanity check**: for the concrete realization with source $x_3 = [2, 1, 1]$ at
distance $r = 3$ from the root $x_0 = []$, radius $R = 4$, and highest wet distance $D = 2$
(stopping at $x_1 = [2]$), the disjoint subtree sizes are $S(x_3) = 3$,
$S(x_2 \setminus x_3) = 2$, $S(x_1 \setminus x_2) = 5$, and $0$ at the dry root $x_0$, summing to
a total wet cluster size $|\mathcal{C}_4(x_3)| = 10$. -/
theorem fig1_partition_witness :
    [2, 1, 1] ∈ ulamHarrisAliveSet fig1Config.1 ∧
      highestWetDist fig1Config [2, 1, 1] = 2 ∧
      subtreeWetSize fig1Config 1 [2, 1, 1] = 3 ∧
      subtreeDiffWetSize fig1Config 2 [2, 1] 1 = 2 ∧
      subtreeDiffWetSize fig1Config 3 [2] 1 = 5 ∧
      subtreeDiffWetSize fig1Config 4 [] 2 - 1 = 0 ∧
      truncClusterSize fig1Config 4 [2, 1, 1] = 10 := by
  have halive : [2, 1, 1] ∈ ulamHarrisAliveSet fig1Config.1 := by
    rw [mem_ulamHarrisAliveSet_iff]
    decide
  have hD : highestWetDist fig1Config [2, 1, 1] = 2 := by decide
  have hS3 : subtreeWetSize fig1Config 1 [2, 1, 1] = 3 := by decide
  have hS2 : subtreeDiffWetSize fig1Config 2 [2, 1] 1 = 2 := by decide
  have hS1 : subtreeDiffWetSize fig1Config 3 [2] 1 = 5 := by decide
  have hS0 : subtreeDiffWetSize fig1Config 4 [] 2 - 1 = 0 := by decide
  refine ⟨halive, hD, hS3, hS2, hS1, hS0, ?_⟩
  rw [truncClusterSize_eq_sum halive (by decide), hD]
  decide

end Fig1Benchmark

end Papers.arxiv_2109_04958
