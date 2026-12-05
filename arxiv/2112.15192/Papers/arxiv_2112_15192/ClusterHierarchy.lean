module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, Stephan Held, Keld Helsgaun,
   "Constrained Local Search for Last-Mile Routing", arXiv:2112.15192,
   https://arxiv.org/abs/2112.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15192.ZonePrecedence
public import Papers.arxiv_2112_15192.LocalSearchCore
import Mathlib.Data.List.Destutter

/-!
# Hierarchical Cluster Rules from Zone IDs and Best-of-Two Tour Selection

Formalizes Sections 4.6, 5, and 5.1 of William Cook, Stephan Held, and Keld Helsgaun,
*Constrained Local Search for Last-Mile Routing* (`arXiv:2112.15192`), in Lean with standard
axioms:

1. **Multi-level cluster hierarchy from structured Amazon zone IDs** (§4.6,
   ):
   - Four-component zone ID `AmazonZoneID` (`Γ`, `x`, `y`, `Δ`) with `ZoneSymbol` enumeration,
     `zoneClusterKey` projecting along any symbol subset `S : Finset ZoneSymbol`, and computable
     equality `decidableEqZoneClusterKey`.
   - Hierarchical chain `U ⊂ T ⊂ S` (`IsZoneHierarchyChain`) with `U.card = 1`, `T.card = 2`,
     `S.card = 3`, proving exact partition refinement: super-clusters (`S`) partition zones,
     super-super-clusters (`T`) partition super-clusters, and top-level clusters (`U`) partition
     super-super-clusters (`superCluster_refines_zone`, `superSuperCluster_refines_superCluster`,
     `topCluster_refines_superSuperCluster`), uniqueness on the omitted symbol
     (`eq_of_sameZoneCluster_and_omitted`), and multi-level crossing penalties
     (`multiLevelClusterPenalty`).
   - Lexicographic sorting of zones within super-clusters, exact characterization that internal
     sorted neighbor constraints force each contiguous super-cluster block to be sorted or
     reverse-sorted (`superCluster_neighbors_iff_eq_or_reverse`), single-symbol boundary matching
     across consecutive super-clusters proving at most two matching endpoint pairs exist
     (`length_boundaryNeighborPairs_le_two`) with disjunctive two-clause `clausePenalty`
     (`boundaryNeighborPenalty`), and full verification on benchmark route `amz0002`
     (`amz0002_hierarchy_verification`, `amz0002_superCluster_sorted_orders`).
2. **Super-cluster reference-route selection and Full vs. Alternate super-cluster constraints**
   (`jpt.tex` lines 737–757):
   - Reference-route overlap count `superClusterOverlapCount` and maximizer predicate
     `IsSelectedSuperClusterRefRoute` (`exists_isSelectedSuperClusterRefRoute`).
   - Parameterized entry-count extraction `isSuperClusterPairWithEntries`, the literal two-entry
     extraction rule `isSuperClusterExtractedPair` (`m = 2`, verified on `Q = [0, 1, 2, 0, 1]` in
     `isSuperClusterExtractedPair_twice_witness`), and the closed-tour boundary-arc bridge
     `clusterBoundaryArcCount_eq_two_mul_count` showing `clusterBoundaryArcCount = 2` corresponds
     to single-entry count `m = 1` (`clusterBoundaryArcCount_eq_two_iff`).
   - Full super-cluster path constraints (`SatisfiesFullSuperClusterConstraints`,
     `fullSuperClusterPenalty`) versus Alternate super-cluster precedence constraints
     (`SatisfiesAltSuperClusterConstraints`, `altSuperClusterPenalty`) on the same extracted pairs,
     implication `SatisfiesFullSuperClusterConstraints.satisfiesAltSuperClusterConstraints`,
     specialization to `fun v ↦ zoneClusterKey S (zoneOf v)`, and concrete separation on
     `AmazonZoneID` (`exists_alt_not_full_superCluster_tour`).
3. **Competition penalty weights and best-of-two selection** (§5, §5.1, ):
   - Two-level competition penalty weights (`contestLowPenalty = 1`, `contestHighPenalty = 1000`),
     `defaultMergeFactor = 1.01`, `selectBestOfTwo`, exact threshold characterizations, and
     worst-case `MergeFactor` ratio bound (`len_selectBestOfTwo_le_mul_min`).

## Main declarations

- `Papers.arxiv_2112_15192.ZoneSymbol`, `Papers.arxiv_2112_15192.AmazonZoneID`,
  `Papers.arxiv_2112_15192.zoneClusterKey`, `Papers.arxiv_2112_15192.IsZoneHierarchyChain`,
  `Papers.arxiv_2112_15192.eq_of_sameZoneCluster_and_omitted`,
  `Papers.arxiv_2112_15192.superCluster_refines_zone`,
  `Papers.arxiv_2112_15192.superSuperCluster_refines_superCluster`,
  `Papers.arxiv_2112_15192.topCluster_refines_superSuperCluster`,
  `Papers.arxiv_2112_15192.multiLevelClusterPenalty`
- `Papers.arxiv_2112_15192.superCluster_neighbors_iff_eq_or_reverse`,
  `Papers.arxiv_2112_15192.boundaryNeighborPairs`,
  `Papers.arxiv_2112_15192.length_boundaryNeighborPairs_le_two`,
  `Papers.arxiv_2112_15192.boundaryNeighborPenalty`,
  `Papers.arxiv_2112_15192.amz0002_hierarchy_verification`,
  `Papers.arxiv_2112_15192.amz0002_superCluster_sorted_orders`
- `Papers.arxiv_2112_15192.superClusterOverlapCount`,
  `Papers.arxiv_2112_15192.IsSelectedSuperClusterRefRoute`,
  `Papers.arxiv_2112_15192.isSuperClusterPairWithEntries`,
  `Papers.arxiv_2112_15192.isSuperClusterExtractedPair`,
  `Papers.arxiv_2112_15192.isSuperClusterExtractedPair_twice_witness`,
  `Papers.arxiv_2112_15192.clusterBoundaryArcCount`,
  `Papers.arxiv_2112_15192.clusterBoundaryArcCount_eq_two_mul_count`,
  `Papers.arxiv_2112_15192.clusterBoundaryArcCount_eq_two_iff`
- `Papers.arxiv_2112_15192.SatisfiesFullSuperClusterConstraints`,
  `Papers.arxiv_2112_15192.fullSuperClusterPenalty`,
  `Papers.arxiv_2112_15192.SatisfiesAltSuperClusterConstraints`,
  `Papers.arxiv_2112_15192.altSuperClusterPenalty`,
  `Papers.arxiv_2112_15192.SatisfiesAmazonFullSuperCluster`,
  `Papers.arxiv_2112_15192.SatisfiesAmazonAltSuperCluster`,
  `Papers.arxiv_2112_15192.exists_alt_not_full_superCluster_tour`
- `Papers.arxiv_2112_15192.contestLowPenalty`,
  `Papers.arxiv_2112_15192.contestHighPenalty`,
  `Papers.arxiv_2112_15192.defaultMergeFactor`,
  `Papers.arxiv_2112_15192.selectBestOfTwo`,
  `Papers.arxiv_2112_15192.len_selectBestOfTwo_le_mul_min`

## Source correspondence

- `jpt.tex`:
   (lines 627–772),  (line 792), and
   (lines 797–831).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_15192

open PaperLib

/-! ### §4.6 Hierarchical Cluster Rules from Amazon Zone IDs -/

section HierarchicalZoneIDs

/-- The four symbolic components `{Γ, x, y, Δ}` of an Amazon zone ID `Γ-x.yΔ`. -/
inductive ZoneSymbol
  | gamma
  | xCoord
  | yCoord
  | delta
  deriving DecidableEq, Repr

instance : Fintype ZoneSymbol where
  elems := {.gamma, .xCoord, .yCoord, .delta}
  complete := fun s ↦ by cases s <;> simp

@[simp, grind =]
theorem card_zoneSymbol : Fintype.card ZoneSymbol = 4 := rfl

/-- Structured Amazon zone identifier `Γ-x.yΔ`. -/
@[ext]
structure AmazonZoneID where
  /-- Major area letter `Γ`. -/
  gamma : String
  /-- Major grid coordinate `x`. -/
  xCoord : ℤ
  /-- Minor grid coordinate `y`. -/
  yCoord : ℤ
  /-- Sub-area letter `Δ`. -/
  delta : String
  deriving DecidableEq, Repr

/-- Lexicographic order on `AmazonZoneID` comparing `(gamma, xCoord, yCoord, delta)`. -/
instance : Ord AmazonZoneID where
  compare a b :=
    match compare a.gamma b.gamma with
    | .eq => match compare a.xCoord b.xCoord with
      | .eq => match compare a.yCoord b.yCoord with
        | .eq => compare a.delta b.delta
        | o => o
      | o => o
    | o => o

/-- Value of component symbol `s : ZoneSymbol` on `z : AmazonZoneID`, represented uniformly. -/
def zoneSymbolVal (z : AmazonZoneID) : ZoneSymbol → String ⊕ ℤ
  | .gamma => Sum.inl z.gamma
  | .xCoord => Sum.inr z.xCoord
  | .yCoord => Sum.inr z.yCoord
  | .delta => Sum.inl z.delta

/-- Cluster key induced by a subset `S : Finset ZoneSymbol` on `AmazonZoneID`: agrees on two
zone IDs iff all symbols `s ∈ S` agree. -/
def zoneClusterKey (S : Finset ZoneSymbol) (z : AmazonZoneID) :
    Subtype (fun s : ZoneSymbol ↦ s ∈ S) → String ⊕ ℤ :=
  fun s ↦ zoneSymbolVal z s.1

/-- Computable decidable equality on `S`-cluster keys iterating over all four `ZoneSymbol`
constructors. -/
instance decidableEqZoneClusterKey (S : Finset ZoneSymbol) :
    DecidableEq (Subtype (fun s : ZoneSymbol ↦ s ∈ S) → String ⊕ ℤ) := fun k₁ k₂ ↦
  decidable_of_iff
    (((if h : ZoneSymbol.gamma ∈ S then decide (k₁ ⟨.gamma, h⟩ = k₂ ⟨.gamma, h⟩) else true) &&
      (if h : ZoneSymbol.xCoord ∈ S then decide (k₁ ⟨.xCoord, h⟩ = k₂ ⟨.xCoord, h⟩) else true) &&
      (if h : ZoneSymbol.yCoord ∈ S then decide (k₁ ⟨.yCoord, h⟩ = k₂ ⟨.yCoord, h⟩) else true) &&
      (if h : ZoneSymbol.delta ∈ S then decide (k₁ ⟨.delta, h⟩ = k₂ ⟨.delta, h⟩) else true)) =
        true)
    (by
      simp only [Bool.and_eq_true]
      refine ⟨fun ⟨⟨⟨hg, hx⟩, hy⟩, hd⟩ ↦ funext fun ⟨s, hs⟩ ↦ ?_, fun hEq ↦ ?_⟩
      · cases s
        · exact of_decide_eq_true (by simpa [hs] using hg)
        · exact of_decide_eq_true (by simpa [hs] using hx)
        · exact of_decide_eq_true (by simpa [hs] using hy)
        · exact of_decide_eq_true (by simpa [hs] using hd)
      · subst hEq; simp)

/-- Explicit boolean equality check for `zoneClusterKey S` iterating over `ZoneSymbol` values. -/
def zoneClusterEq (S : Finset ZoneSymbol) (z₁ z₂ : AmazonZoneID) : Bool :=
  ([ZoneSymbol.gamma, .xCoord, .yCoord, .delta]).all fun s ↦
    if s ∈ S then decide (zoneSymbolVal z₁ s = zoneSymbolVal z₂ s) else true

theorem zoneClusterEq_eq_true_iff (S : Finset ZoneSymbol) (z₁ z₂ : AmazonZoneID) :
    zoneClusterEq S z₁ z₂ = true ↔
      ∀ s ∈ S, zoneSymbolVal z₁ s = zoneSymbolVal z₂ s := by
  simp only [zoneClusterEq, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have h' :
        (if s ∈ S then decide (zoneSymbolVal z₁ s = zoneSymbolVal z₂ s) else true) = true := by
      cases s <;> [exact h .gamma (Or.inl rfl); exact h .xCoord (Or.inr (Or.inl rfl));
        exact h .yCoord (Or.inr (Or.inr (Or.inl rfl)));
        exact h .delta (Or.inr (Or.inr (Or.inr rfl)))]
    simpa [hs] using h'
  · split_ifs with hsS
    · exact decide_eq_true (h s hsS)
    · rfl

theorem zoneClusterEq_iff_key_eq (S : Finset ZoneSymbol) (z₁ z₂ : AmazonZoneID) :
    zoneClusterEq S z₁ z₂ = true ↔ zoneClusterKey S z₁ = zoneClusterKey S z₂ := by
  rw [zoneClusterEq_eq_true_iff]
  refine ⟨fun h ↦ funext fun ⟨s, hs⟩ ↦ h s hs, fun h s hs ↦ ?_⟩
  exact congrFun h ⟨s, hs⟩

/-- Equivalence relation induced by matching on symbol subset `S : Finset ZoneSymbol`. -/
def SameZoneCluster (S : Finset ZoneSymbol) (z₁ z₂ : AmazonZoneID) : Prop :=
  ∀ s ∈ S, zoneSymbolVal z₁ s = zoneSymbolVal z₂ s

lemma sameZoneCluster_def (S : Finset ZoneSymbol) (z₁ z₂ : AmazonZoneID) :
    SameZoneCluster S z₁ z₂ = ∀ s ∈ S, zoneSymbolVal z₁ s = zoneSymbolVal z₂ s := rfl

instance decidableSameZoneCluster (S : Finset ZoneSymbol) :
    DecidableRel (SameZoneCluster S) := fun z₁ z₂ ↦
  decidable_of_iff (zoneClusterEq S z₁ z₂ = true) (zoneClusterEq_eq_true_iff S z₁ z₂)

/-- Monotonicity of partition refinement: if `A ⊆ B`, matching on `B` refines matching on `A`. -/
theorem sameZoneCluster_of_subset {A B : Finset ZoneSymbol} (hAB : A ⊆ B)
    {z₁ z₂ : AmazonZoneID} (h : SameZoneCluster B z₁ z₂) : SameZoneCluster A z₁ z₂ :=
  fun s hs ↦ h s (hAB hs)

/-- Hierarchical chain `U ⊂ T ⊂ S` of 1, 2, and 3 symbols from `{Γ, x, y, Δ}`. -/
structure IsZoneHierarchyChain (U T S : Finset ZoneSymbol) : Prop where
  /-- `U ⊂ T`. -/
  u_ssub_t : U ⊂ T
  /-- `T ⊂ S`. -/
  t_ssub_s : T ⊂ S
  /-- Top-level cluster uses 1 symbol (`|U| = 1`). -/
  card_u : U.card = 1
  /-- Super-super cluster uses 2 symbols (`|T| = 2`). -/
  card_t : T.card = 2
  /-- Super-cluster uses 3 symbols (`|S| = 3`). -/
  card_s : S.card = 3

/-- Every symbol subset `S` with `|S| = 3` omits a unique symbol `u ∈ {Γ, x, y, Δ} \ S`. -/
theorem existsUnique_omittedSymbol {S : Finset ZoneSymbol} (hS : S.card = 3) :
    ∃! u : ZoneSymbol, u ∉ S := by
  have hcomp : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, card_zoneSymbol, hS]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcomp
  refine ⟨u, ?_, fun v hv ↦ ?_⟩
  · have hmem : u ∈ Finset.univ \ S := hu ▸ Finset.mem_singleton_self u
    exact (Finset.mem_sdiff.mp hmem).2
  · have hmem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    rw [hu, Finset.mem_singleton] at hmem
    exact hmem

theorem mem_of_ne_omittedSymbol {S : Finset ZoneSymbol} (hS : S.card = 3)
    {u : ZoneSymbol} (hu : u ∉ S) {v : ZoneSymbol} (hvu : v ≠ u) : v ∈ S := by
  obtain ⟨w, _, huniq⟩ := existsUnique_omittedSymbol hS
  have hwu : u = w := huniq u hu
  by_contra hv
  exact hvu ((huniq v hv).trans hwu.symm)

/-- Two `AmazonZoneID`s in the same `S`-cluster that also agree on the omitted symbol `u`
(where every symbol `v ≠ u` belongs to `S`) are identical. -/
theorem eq_of_sameZoneCluster_and_omitted {S : Finset ZoneSymbol} {u : ZoneSymbol}
    (hS : ∀ v : ZoneSymbol, v ≠ u → v ∈ S) {z₁ z₂ : AmazonZoneID}
    (hSame : SameZoneCluster S z₁ z₂) (hu : zoneSymbolVal z₁ u = zoneSymbolVal z₂ u) :
    z₁ = z₂ := by
  have hall : ∀ v : ZoneSymbol, zoneSymbolVal z₁ v = zoneSymbolVal z₂ v := fun v ↦
    if hvu : v = u then hvu ▸ hu else hSame v (hS v hvu)
  apply AmazonZoneID.ext
  · exact Sum.inl.inj (hall .gamma)
  · exact Sum.inr.inj (hall .xCoord)
  · exact Sum.inr.inj (hall .yCoord)
  · exact Sum.inl.inj (hall .delta)

/-- Super-clusters (`S`) partition the zone IDs. -/
theorem superCluster_refines_zone {U T S : Finset ZoneSymbol} (_ : IsZoneHierarchyChain U T S)
    {z₁ z₂ : AmazonZoneID} (h : z₁ = z₂) : SameZoneCluster S z₁ z₂ := fun _ _ ↦ h ▸ rfl

/-- Super-super-clusters (`T`) partition the super-clusters (`S`). -/
theorem superSuperCluster_refines_superCluster {U T S : Finset ZoneSymbol}
    (h : IsZoneHierarchyChain U T S) {z₁ z₂ : AmazonZoneID} (hS : SameZoneCluster S z₁ z₂) :
    SameZoneCluster T z₁ z₂ :=
  sameZoneCluster_of_subset h.t_ssub_s.subset hS

/-- Top-level clusters (`U`) partition the super-super-clusters (`T`). -/
theorem topCluster_refines_superSuperCluster {U T S : Finset ZoneSymbol}
    (h : IsZoneHierarchyChain U T S) {z₁ z₂ : AmazonZoneID} (hT : SameZoneCluster T z₁ z₂) :
    SameZoneCluster U z₁ z₂ :=
  sameZoneCluster_of_subset h.u_ssub_t.subset hT

/-- Monotonicity of active cluster counts under hierarchy coarsening: if `A ⊆ B`, the coarser
cluster level `A` has no more active clusters along `T` than the finer level `B`. -/
theorem activeClusterCount_clusterKey_le_of_subset {N : Type*} (zoneOf : N → AmazonZoneID)
    {A B : Finset ZoneSymbol} (hAB : A ⊆ B) (T : List N) :
    activeClusterCount (fun v ↦ zoneClusterKey A (zoneOf v)) T ≤
      activeClusterCount (fun v ↦ zoneClusterKey B (zoneOf v)) T := by
  classical
  by_cases hT : T = []
  · simp [hT]
  · rw [activeClusterCount_of_ne_nil _ hT, activeClusterCount_of_ne_nil _ hT]
    refine Nat.add_le_add_right ?_ 1
    let proj : (Subtype (· ∈ B) → String ⊕ ℤ) → (Subtype (· ∈ A) → String ⊕ ℤ) :=
      fun f s ↦ f ⟨s.1, hAB s.2⟩
    have himg : (T.map (fun v ↦ zoneClusterKey A (zoneOf v))).toFinset =
        ((T.map (fun v ↦ zoneClusterKey B (zoneOf v))).toFinset).image proj := by
      ext k
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      refine ⟨fun ⟨v, hv, hkv⟩ ↦ ⟨zoneClusterKey B (zoneOf v), ⟨v, hv, rfl⟩, ?_⟩,
        fun ⟨k', ⟨v, hv, hkv⟩, hpk⟩ ↦ ⟨v, hv, ?_⟩⟩
      · ext s; exact hkv ▸ rfl
      · subst hpk; subst hkv; rfl
    rw [himg]
    exact Finset.card_image_le

/-- Multi-level crossing penalty combining zone, super-cluster, super-super-cluster, and top-level
clustering penalties with weights `(ρ_z, ρ_S, ρ_T, ρ_U)`. -/
noncomputable def multiLevelClusterPenalty {N : Type*} (ρ_z ρ_S ρ_T ρ_U : ℝ)
    (zoneOf : N → AmazonZoneID) (U T S : Finset ZoneSymbol) (tour : List N) : ℝ :=
  by
    classical
    exact clusterPenalty ρ_z zoneOf tour +
      clusterPenalty ρ_S (fun v ↦ zoneClusterKey S (zoneOf v)) tour +
      clusterPenalty ρ_T (fun v ↦ zoneClusterKey T (zoneOf v)) tour +
      clusterPenalty ρ_U (fun v ↦ zoneClusterKey U (zoneOf v)) tour

theorem multiLevelClusterPenalty_nonneg {N : Type*} {ρ_z ρ_S ρ_T ρ_U : ℝ}
    (hz : 0 ≤ ρ_z) (hS : 0 ≤ ρ_S) (hT : 0 ≤ ρ_T) (hU : 0 ≤ ρ_U)
    (zoneOf : N → AmazonZoneID) (U T S : Finset ZoneSymbol) (tour : List N) :
    0 ≤ multiLevelClusterPenalty ρ_z ρ_S ρ_T ρ_U zoneOf U T S tour := by
  classical
  dsimp only [multiLevelClusterPenalty]
  exact add_nonneg (add_nonneg (add_nonneg (clusterPenalty_nonneg hz zoneOf tour)
      (clusterPenalty_nonneg hS _ tour))
    (clusterPenalty_nonneg hT _ tour)) (clusterPenalty_nonneg hU _ tour)

/-- Exact zero characterization of `multiLevelClusterPenalty` when weights are positive: all four
cluster levels must be visited contiguously. -/
theorem multiLevelClusterPenalty_eq_zero_iff {N : Type*} {ρ_z ρ_S ρ_T ρ_U : ℝ}
    (hz : 0 < ρ_z) (hS : 0 < ρ_S) (hT : 0 < ρ_T) (hU : 0 < ρ_U)
    (zoneOf : N → AmazonZoneID) (U T S : Finset ZoneSymbol) (tour : List N) :
    multiLevelClusterPenalty ρ_z ρ_S ρ_T ρ_U zoneOf U T S tour = 0 ↔
      IsZoneClustered zoneOf tour ∧ IsZoneClustered (fun v ↦ zoneClusterKey S (zoneOf v)) tour ∧
      IsZoneClustered (fun v ↦ zoneClusterKey T (zoneOf v)) tour ∧
      IsZoneClustered (fun v ↦ zoneClusterKey U (zoneOf v)) tour := by
  classical
  have hc1 := clusterPenalty_nonneg hz.le zoneOf tour
  have hc2 := clusterPenalty_nonneg hS.le (fun v ↦ zoneClusterKey S (zoneOf v)) tour
  have hc3 := clusterPenalty_nonneg hT.le (fun v ↦ zoneClusterKey T (zoneOf v)) tour
  have hc4 := clusterPenalty_nonneg hU.le (fun v ↦ zoneClusterKey U (zoneOf v)) tour
  dsimp only [multiLevelClusterPenalty]
  refine ⟨fun hsum ↦ ⟨(clusterPenalty_eq_zero_iff hz zoneOf tour).mp (by linarith),
      (clusterPenalty_eq_zero_iff hS _ tour).mp (by linarith),
      (clusterPenalty_eq_zero_iff hT _ tour).mp (by linarith),
      (clusterPenalty_eq_zero_iff hU _ tour).mp (by linarith)⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  rw [(clusterPenalty_eq_zero_iff hz zoneOf tour).mpr h1,
    (clusterPenalty_eq_zero_iff hS _ tour).mpr h2,
    (clusterPenalty_eq_zero_iff hT _ tour).mpr h3,
    (clusterPenalty_eq_zero_iff hU _ tour).mpr h4]; ring

/-- Sorted / reverse-sorted super-cluster neighbor characterization: if `gs` is duplicate-free,
`T` is zone-clustered, and the zones of `gs` occupy a contiguous block `mid` in
`compressedZones zoneOf T` (`compressedZones zoneOf T = pre ++ mid ++ suf` with `mid.Perm gs`),
then consecutive neighbor constraints along `gs` hold iff `mid = gs` or `mid = gs.reverse`. -/
theorem superCluster_neighbors_iff_eq_or_reverse {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} {gs pre mid suf : List Z}
    (hC : IsZoneClustered zoneOf T) (hgs_nd : gs.Nodup)
    (hdecomp : compressedZones zoneOf T = pre ++ mid ++ suf) (hperm : mid.Perm gs) :
    (∀ (i : ℕ) (hi : i + 1 < gs.length),
      SatisfiesNeighborConstraint zoneOf T gs[i] gs[i + 1]) ↔
      (mid = gs ∨ mid = gs.reverse) := by
  have hvisit_mid : ∀ (k : ℕ) (hk : k < mid.length),
      zoneVisit zoneOf T mid[k] = pre.length + k + 1 := fun k hk ↦ by
    have hlt1 : pre.length + k < (pre ++ mid).length := by simp; omega
    have hlt2 : pre.length + k < (compressedZones zoneOf T).length := by rw [hdecomp]; simp; omega
    have hget : (compressedZones zoneOf T)[pre.length + k] = mid[k] := by
      simp only [hdecomp, List.getElem_append_left hlt1,
        List.getElem_append_right (Nat.le_add_right pre.length k), Nat.add_sub_cancel_left]
    rw [← hget, zoneVisit_getElem_of_isZoneClustered hC hlt2]
  have hlen : mid.length = gs.length := hperm.length_eq
  refine ⟨fun hN ↦ ?_, fun hor i hi ↦ ?_⟩
  · rcases lt_or_ge gs.length 2 with hlt2 | hge2
    · left; rcases gs with _ | ⟨g₀, _ | ⟨g₁, _⟩⟩
      · exact List.length_eq_zero_iff.mp hlen
      · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
        have hmem : c ∈ [g₀] := hperm.mem_iff.mp (by simp [hc])
        rw [hc, List.mem_singleton.mp hmem]
      · simp at hlt2
    · let p : ℕ → ℕ := fun i ↦ if hi : i < gs.length then mid.idxOf gs[i] else 0
      have hp_lt : ∀ i, i < gs.length → p i < mid.length := fun i hi ↦ by
        simp only [p, hi, ↓reduceDIte]
        exact List.idxOf_lt_length_of_mem (hperm.symm.subset (List.getElem_mem hi))
      have hp_get : ∀ i (hi : i < gs.length), mid[p i]'(hp_lt i hi) = gs[i] := fun i hi ↦ by
        simp only [p, hi, ↓reduceDIte, List.getElem_idxOf]
      have hp_inj : ∀ i < gs.length, ∀ j < gs.length, p i = p j → i = j := fun i hi j hj hpij ↦
        (List.Nodup.getElem_inj_iff hgs_nd).mp
          ((hp_get i hi).symm.trans ((getElem_congr_idx hpij).trans (hp_get j hj)))
      have hp_step : ∀ i, i + 1 < gs.length → p i + 1 = p (i + 1) ∨ p (i + 1) + 1 = p i := by
        intro i hi; have hNi := hN i hi
        rw [satisfiesNeighborConstraint_iff, ← hp_get i (by omega), ← hp_get (i + 1) hi,
          hvisit_mid (p i) (hp_lt i (by omega)), hvisit_mid (p (i + 1)) (hp_lt (i + 1) hi),
          abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hNi; omega
      rcases hp_step 0 (by omega) with h01 | h10
      · left
        have hfwd : ∀ i < gs.length, p i = p 0 + i := by
          intro i; induction i using Nat.strongRecOn with
          | ind i ih =>
            intro hi; rcases i with _ | _ | m <;> try omega
            have ih0 := ih m (by omega) (by omega); have ih1 := ih (m + 1) (by omega) (by omega)
            rcases hp_step (m + 1) hi with h1 | h2
            · change p (m + 1) + 1 = p (m + 2) at h1; change p (m + 2) = p 0 + (m + 2); omega
            · change p (m + 2) + 1 = p (m + 1) at h2
              have := hp_inj (m + 2) hi m (by omega) (by omega); omega
        have hlast := hfwd (gs.length - 1) (by omega)
        have hlt_last := hp_lt (gs.length - 1) (by omega)
        refine List.ext_getElem hlen fun i _ hi₂ ↦ ?_
        have hpi : p i = i := by have := hfwd i hi₂; omega
        simpa [hpi] using hp_get i hi₂
      · right
        have hbwd : ∀ i < gs.length, p i + i = p 0 := by
          intro i; induction i using Nat.strongRecOn with
          | ind i ih =>
            intro hi; rcases i with _ | _ | m <;> try omega
            have ih0 := ih m (by omega) (by omega); have ih1 := ih (m + 1) (by omega) (by omega)
            rcases hp_step (m + 1) hi with h1 | h2
            · change p (m + 1) + 1 = p (m + 2) at h1
              have := hp_inj (m + 2) hi m (by omega) (by omega); omega
            · change p (m + 2) + 1 = p (m + 1) at h2; change p (m + 2) + (m + 2) = p 0; omega
        have hlast := hbwd (gs.length - 1) (by omega); have hlt0 := hp_lt 0 (by omega)
        refine List.ext_getElem (by simp [hlen]) fun j _ hj₂ ↦ ?_
        have hj_gs : j < gs.length := by simpa using hj₂
        have hi : gs.length - 1 - j < gs.length := by omega
        have hp_rev : p (gs.length - 1 - j) = j := by have := hbwd (gs.length - 1 - j) hi; omega
        simp only [List.getElem_reverse]; simpa [hp_rev] using hp_get (gs.length - 1 - j) hi
  · rcases hor with rfl | hrev
    · rw [satisfiesNeighborConstraint_iff, hvisit_mid i (by omega), hvisit_mid (i + 1) hi,
        show ((pre.length + i + 1 : ℕ) : ℤ) - ((pre.length + (i + 1) + 1 : ℕ) : ℤ) = -1 by omega]
      norm_num
    · subst hrev
      have hv1 := hvisit_mid (gs.length - 1 - i) (by simp; omega)
      have hv2 := hvisit_mid (gs.length - 2 - i) (by simp; omega)
      have hg1 : (gs.reverse)[gs.length - 1 - i]'(by simp; omega) = gs[i] := by
        simp only [List.getElem_reverse]; exact getElem_congr_idx (by omega)
      have hg2 : (gs.reverse)[gs.length - 2 - i]'(by simp; omega) = gs[i + 1] := by
        simp only [List.getElem_reverse]; exact getElem_congr_idx (by omega)
      rw [hg1] at hv1; rw [hg2] at hv2; rw [satisfiesNeighborConstraint_iff, hv1, hv2,
        show ((pre.length + (gs.length - 1 - i) + 1 : ℕ) : ℤ) -
          ((pre.length + (gs.length - 2 - i) + 1 : ℕ) : ℤ) = 1 by omega]; norm_num

/-- Boundary matching pairs across consecutive super-clusters `(G_zones, H_zones)` (each nonempty,
sorted by zone ID): endpoint pairs `(g, h)` from `{first, last} × {first, last}` sharing the
omitted symbol `u : ZoneSymbol`. -/
def boundaryNeighborPairs (u : ZoneSymbol) (g_first g_last h_first h_last : AmazonZoneID) :
    List (AmazonZoneID × AmazonZoneID) :=
  ([(g_first, h_first), (g_first, h_last), (g_last, h_first), (g_last, h_last)].eraseDups).filter
    fun p ↦ decide (zoneSymbolVal p.1 u = zoneSymbolVal p.2 u)

private lemma nodup_eraseDups_loc {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  have haux : ∀ n (xs : List α), xs.length ≤ n → xs.eraseDups.Nodup := by
    intro n; induction n with
    | zero =>
      intro xs h0; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h0)]; simp
    | succ m ih =>
      intro xs hlen; cases xs with
      | nil => simp
      | cons a as =>
        have hflt := List.length_filter_le (fun b ↦ !b == a) as
        rw [List.eraseDups_cons, List.nodup_cons]
        exact ⟨by simp, ih _ (by simp at hlen; omega)⟩
  exact haux l.length l le_rfl

theorem nodup_boundaryNeighborPairs (u : ZoneSymbol)
    (g_first g_last h_first h_last : AmazonZoneID) :
    (boundaryNeighborPairs u g_first g_last h_first h_last).Nodup :=
  (nodup_eraseDups_loc _).filter _

@[simp, grind =]
theorem mem_boundaryNeighborPairs_iff {u : ZoneSymbol}
    {g_first g_last h_first h_last : AmazonZoneID} {p : AmazonZoneID × AmazonZoneID} :
    p ∈ boundaryNeighborPairs u g_first g_last h_first h_last ↔
      (p.1 = g_first ∨ p.1 = g_last) ∧ (p.2 = h_first ∨ p.2 = h_last) ∧
        zoneSymbolVal p.1 u = zoneSymbolVal p.2 u := by
  rcases p with ⟨g, h⟩
  simp only [boundaryNeighborPairs, List.mem_filter, List.mem_eraseDups, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, decide_eq_true_eq]; tauto

/-- Across two super-clusters `G` and `H` (each sharing all symbols in `S`, where every `v ≠ u`
belongs to `S`), matching on `u` defines a partial bijection between `{g_first, g_last}` and
`{h_first, h_last}`: both projections of `boundaryNeighborPairs` are duplicate-free, bounding the
number of matching boundary pairs by `min |{g_first, g_last}| |{h_first, h_last}|`. -/
theorem length_boundaryNeighborPairs_le_min_card {S : Finset ZoneSymbol} {u : ZoneSymbol}
    (hS : ∀ v : ZoneSymbol, v ≠ u → v ∈ S) {g_first g_last h_first h_last : AmazonZoneID}
    (hg : SameZoneCluster S g_first g_last) (hh : SameZoneCluster S h_first h_last) :
    (boundaryNeighborPairs u g_first g_last h_first h_last).length ≤
      min ({g_first, g_last} : Finset AmazonZoneID).card
        ({h_first, h_last} : Finset AmazonZoneID).card := by
  set pairs := boundaryNeighborPairs u g_first g_last h_first h_last
  have hnd := nodup_boundaryNeighborPairs u g_first g_last h_first h_last
  have hsame : ∀ {x y a b : AmazonZoneID}, SameZoneCluster S x y →
      (a = x ∨ a = y) → (b = x ∨ b = y) → SameZoneCluster S a b := by
    rintro x y _ _ hxy (rfl | rfl) (rfl | rfl)
    · exact fun _ _ ↦ rfl
    · exact hxy
    · exact fun s hs ↦ (hxy s hs).symm
    · exact fun _ _ ↦ rfl
  have hnd_fst : (pairs.map Prod.fst).Nodup := hnd.map_on fun p hp q hq hf ↦ by
    obtain ⟨_, hp2, hpu⟩ := mem_boundaryNeighborPairs_iff.mp hp
    obtain ⟨_, hq2, hqu⟩ := mem_boundaryNeighborPairs_iff.mp hq
    exact Prod.ext hf (eq_of_sameZoneCluster_and_omitted hS (hsame hh hp2 hq2)
      (hpu.symm.trans ((congrArg (fun z ↦ zoneSymbolVal z u) hf).trans hqu)))
  have hnd_snd : (pairs.map Prod.snd).Nodup := hnd.map_on fun p hp q hq hs ↦ by
    obtain ⟨hp1, _, hpu⟩ := mem_boundaryNeighborPairs_iff.mp hp
    obtain ⟨hq1, _, hqu⟩ := mem_boundaryNeighborPairs_iff.mp hq
    exact Prod.ext (eq_of_sameZoneCluster_and_omitted hS (hsame hg hp1 hq1)
      (hpu.trans ((congrArg (fun z ↦ zoneSymbolVal z u) hs).trans hqu.symm))) hs
  refine le_min ?_ ?_
  · rw [show pairs.length = (pairs.map Prod.fst).toFinset.card by
      rw [List.toFinset_card_of_nodup hnd_fst, List.length_map]]
    refine Finset.card_le_card fun z hz ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rcases (mem_boundaryNeighborPairs_iff.mp hp).1 with rfl | rfl <;> simp
  · rw [show pairs.length = (pairs.map Prod.snd).toFinset.card by
      rw [List.toFinset_card_of_nodup hnd_snd, List.length_map]]
    refine Finset.card_le_card fun z hz ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rcases (mem_boundaryNeighborPairs_iff.mp hp).2.1 with rfl | rfl <;> simp

/-- At most two boundary endpoint pairs match on the omitted symbol `u` across consecutive
super-clusters `(G, H)`, justifying the at-most-two-clause disjunctive penalty formulation. -/
theorem length_boundaryNeighborPairs_le_two {S : Finset ZoneSymbol} {u : ZoneSymbol}
    (hS : ∀ v : ZoneSymbol, v ≠ u → v ∈ S) {g_first g_last h_first h_last : AmazonZoneID}
    (hg : SameZoneCluster S g_first g_last) (hh : SameZoneCluster S h_first h_last) :
    (boundaryNeighborPairs u g_first g_last h_first h_last).length ≤ 2 :=
  (length_boundaryNeighborPairs_le_min_card hS hg hh).trans
    ((min_le_left _ _).trans ((Finset.card_insert_le _ _).trans (by simp)))

/-- Boundary neighbor penalty between consecutive super-clusters `(G, H)`:
`0` if no boundary match exists, single neighbor penalty if 1 pair matches, or disjunctive
two-clause `clausePenalty` (`min`) if 2 (or more) pairs match. -/
noncomputable def boundaryNeighborPenalty {N : Type*} (ρ : ℝ) (zoneOf : N → AmazonZoneID)
    (tour : List N) (pairs : List (AmazonZoneID × AmazonZoneID)) : ℝ :=
  match pairs with
  | [] => 0
  | p :: ps =>
      let fin : Finset (AmazonZoneID × AmazonZoneID) := (p :: ps).toFinset
      have hne : fin.Nonempty := ⟨p, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
      clausePenalty fin hne (fun q t ↦ zoneOrderPenalty ρ 1 [q] [] zoneOf t) tour

theorem boundaryNeighborPenalty_nonneg {N : Type*} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zoneOf : N → AmazonZoneID) (tour : List N) (pairs : List (AmazonZoneID × AmazonZoneID)) :
    0 ≤ boundaryNeighborPenalty ρ zoneOf tour pairs := by
  cases pairs with
  | nil => simp [boundaryNeighborPenalty]
  | cons p ps =>
    exact clausePenalty_nonneg _ fun q _ ↦ zoneOrderPenalty_nonneg hρ zero_le_one [q] [] zoneOf tour

/-- When `0 < ρ` and `pairs ≠ []`, `boundaryNeighborPenalty` vanishes iff at least one matching
endpoint pair `(g, h) ∈ pairs` satisfies `SatisfiesNeighborConstraint zoneOf tour g h`. -/
theorem boundaryNeighborPenalty_eq_zero_iff {N : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    (zoneOf : N → AmazonZoneID) (tour : List N) {p : AmazonZoneID × AmazonZoneID}
    {ps : List (AmazonZoneID × AmazonZoneID)} :
    boundaryNeighborPenalty ρ zoneOf tour (p :: ps) = 0 ↔
      ∃ q ∈ (p :: ps), SatisfiesNeighborConstraint zoneOf tour q.1 q.2 := by
  rw [boundaryNeighborPenalty]
  have hne : ((p :: ps).toFinset).Nonempty := ⟨p, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  change clausePenalty (p :: ps).toFinset hne
      (fun q t ↦ zoneOrderPenalty ρ 1 [q] [] zoneOf t) tour = 0 ↔ _
  rw [clausePenalty_eq_zero_iff hne
    (fun q _ ↦ zoneOrderPenalty_nonneg hρ.le zero_le_one [q] [] zoneOf tour)]
  simp only [List.mem_toFinset]
  refine ⟨fun ⟨q, hq, h0⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hN⟩ ↦ ⟨q, hq, ?_⟩⟩
  · exact ((zoneOrderPenalty_eq_zero_iff hρ one_pos [q] [] zoneOf tour).mp h0).1 q
      (List.mem_singleton_self q)
  · exact (zoneOrderPenalty_eq_zero_iff hρ one_pos [q] [] zoneOf tour).mpr
      ⟨by simpa using hN, by simp⟩

/-! ### Super-Cluster Reference Selection, Pair Extraction, and Full vs. Alternate Models -/

/-- Number of super-clusters shared between a candidate reference route `Q` and the target route's
super-cluster set `R_sc`. -/
def superClusterOverlapCount {N Z : Type*} [DecidableEq Z] (scOf : N → Z) (R_sc : Finset Z)
    (Q : List N) : ℕ :=
  ((Q.map scOf).toFinset ∩ R_sc).card

lemma superClusterOverlapCount_def {N Z : Type*} [DecidableEq Z] (scOf : N → Z) (R_sc : Finset Z)
    (Q : List N) :
    superClusterOverlapCount scOf R_sc Q = ((Q.map scOf).toFinset ∩ R_sc).card := rfl

@[simp, grind =]
theorem superClusterOverlapCount_nil {N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (R_sc : Finset Z) : superClusterOverlapCount scOf R_sc ([] : List N) = 0 := by
  simp [superClusterOverlapCount_def]

@[simp]
theorem superClusterOverlapCount_le_card {N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (R_sc : Finset Z) (Q : List N) :
    superClusterOverlapCount scOf R_sc Q ≤ R_sc.card :=
  Finset.card_le_card Finset.inter_subset_right

/-- Predicate specifying a super-cluster reference route `Q_id` selected from eligible same-depot
training routes (excluding `R_id` itself) maximizing `superClusterOverlapCount` with `R_sc`. -/
def IsSelectedSuperClusterRefRoute {RId N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (R_id : RId) (R_sc : Finset Z) (depotOf : RId → ℕ) (tourOf : RId → List N)
    (trainIds : Finset RId) (Q_id : RId) : Prop :=
  Q_id ∈ trainIds ∧ Q_id ≠ R_id ∧ depotOf Q_id = depotOf R_id ∧
    ∀ Q' ∈ trainIds, Q' ≠ R_id → depotOf Q' = depotOf R_id →
      superClusterOverlapCount scOf R_sc (tourOf Q') ≤
        superClusterOverlapCount scOf R_sc (tourOf Q_id)

lemma isSelectedSuperClusterRefRoute_def {RId N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (R_id : RId) (R_sc : Finset Z) (depotOf : RId → ℕ) (tourOf : RId → List N)
    (trainIds : Finset RId) (Q_id : RId) :
    IsSelectedSuperClusterRefRoute scOf R_id R_sc depotOf tourOf trainIds Q_id =
      (Q_id ∈ trainIds ∧ Q_id ≠ R_id ∧ depotOf Q_id = depotOf R_id ∧
        ∀ Q' ∈ trainIds, Q' ≠ R_id → depotOf Q' = depotOf R_id →
          superClusterOverlapCount scOf R_sc (tourOf Q') ≤
            superClusterOverlapCount scOf R_sc (tourOf Q_id)) := rfl

@[simp, grind =]
theorem isSelectedSuperClusterRefRoute_iff {RId N Z : Type*} [DecidableEq Z] {scOf : N → Z}
    {R_id : RId} {R_sc : Finset Z} {depotOf : RId → ℕ} {tourOf : RId → List N}
    {trainIds : Finset RId} {Q_id : RId} :
    IsSelectedSuperClusterRefRoute scOf R_id R_sc depotOf tourOf trainIds Q_id ↔
      Q_id ∈ trainIds ∧ Q_id ≠ R_id ∧ depotOf Q_id = depotOf R_id ∧
        ∀ Q' ∈ trainIds, Q' ≠ R_id → depotOf Q' = depotOf R_id →
          superClusterOverlapCount scOf R_sc (tourOf Q') ≤
            superClusterOverlapCount scOf R_sc (tourOf Q_id) := Iff.rfl

/-- Whenever at least one distinct same-depot training route exists in `trainIds`, a maximizing
reference route satisfying `IsSelectedSuperClusterRefRoute` exists. -/
theorem exists_isSelectedSuperClusterRefRoute {RId N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (R_id : RId) (R_sc : Finset Z) (depotOf : RId → ℕ) (tourOf : RId → List N)
    (trainIds : Finset RId)
    (helig : ∃ Q ∈ trainIds, Q ≠ R_id ∧ depotOf Q = depotOf R_id) :
    ∃ Q_id, IsSelectedSuperClusterRefRoute scOf R_id R_sc depotOf tourOf trainIds Q_id := by
  classical
  let elig := trainIds.filter fun Q ↦ Q ≠ R_id ∧ depotOf Q = depotOf R_id
  obtain ⟨Q₀, hQ₀, hne₀, hdep₀⟩ := helig
  have hne : elig.Nonempty := ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀, hne₀, hdep₀⟩⟩
  obtain ⟨Q_id, hmem, hmax⟩ :=
    Finset.exists_max_image elig (fun Q ↦ superClusterOverlapCount scOf R_sc (tourOf Q)) hne
  obtain ⟨htr, hne_id, hdep_id⟩ := Finset.mem_filter.mp hmem
  exact ⟨Q_id, htr, hne_id, hdep_id, fun Q' hQ' hne' hdep' ↦
    hmax Q' (Finset.mem_filter.mpr ⟨hQ', hne', hdep'⟩)⟩

/-- Parameterized super-cluster pair extraction rule with entry multiplicity `m`: `C` and `D`
appear in `R`, each is entered exactly `m` times in `Q` (counted in the compressed super-cluster
sequence `(Q.map scOf').destutter (· ≠ ·)`), and `(C, D)` appears consecutively in that sequence. -/
def isSuperClusterPairWithEntries {N N' Z : Type*} [DecidableEq Z] (m : ℕ) (scOf : N → Z)
    (scOf' : N' → Z) (R : List N) (Q : List N') (C D : Z) : Prop :=
  C ∈ R.map scOf ∧ D ∈ R.map scOf ∧
    ((Q.map scOf').destutter (· ≠ ·)).count C = m ∧
    ((Q.map scOf').destutter (· ≠ ·)).count D = m ∧
    ∃ (i : ℕ) (hi : i + 1 < ((Q.map scOf').destutter (· ≠ ·)).length),
      ((Q.map scOf').destutter (· ≠ ·))[i] = C ∧
      ((Q.map scOf').destutter (· ≠ ·))[i + 1] = D

lemma isSuperClusterPairWithEntries_def {N N' Z : Type*} [DecidableEq Z] (m : ℕ) (scOf : N → Z)
    (scOf' : N' → Z) (R : List N) (Q : List N') (C D : Z) :
    isSuperClusterPairWithEntries m scOf scOf' R Q C D =
      (C ∈ R.map scOf ∧ D ∈ R.map scOf ∧
        ((Q.map scOf').destutter (· ≠ ·)).count C = m ∧
        ((Q.map scOf').destutter (· ≠ ·)).count D = m ∧
        ∃ (i : ℕ) (hi : i + 1 < ((Q.map scOf').destutter (· ≠ ·)).length),
          ((Q.map scOf').destutter (· ≠ ·))[i] = C ∧
          ((Q.map scOf').destutter (· ≠ ·))[i + 1] = D) := rfl

instance decidableIsSuperClusterPairWithEntries {N N' Z : Type*} [DecidableEq Z] (m : ℕ)
    (scOf : N → Z) (scOf' : N' → Z) (R : List N) (Q : List N') (C D : Z) :
    Decidable (isSuperClusterPairWithEntries m scOf scOf' R Q C D) :=
  let cs := (Q.map scOf').destutter (· ≠ ·)
  decidable_of_iff
    (C ∈ R.map scOf ∧ D ∈ R.map scOf ∧ cs.count C = m ∧ cs.count D = m ∧
      (C, D) ∈ cs.zip cs.tail)
    (by
      simp only [isSuperClusterPairWithEntries, cs]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [List.mem_iff_getElem]
      refine ⟨fun ⟨i, hi, hget⟩ ↦ ?_, fun ⟨i, hi, h1, h2⟩ ↦ ?_⟩
      · simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
        refine ⟨i, by omega, ?_, ?_⟩ <;>
          [have := congrArg Prod.fst hget; have := congrArg Prod.snd hget] <;>
          simpa [List.getElem_zip, List.getElem_tail] using this
      · refine ⟨i, ?_, ?_⟩
        · simp only [List.length_zip, List.length_tail, lt_min_iff]; omega
        · simp [List.getElem_zip, List.getElem_tail, h1, h2])

/-- Every pair `(C, D)` satisfying `isSuperClusterPairWithEntries` appears in both `R` and `Q` and
consists of distinct super-clusters `C ≠ D`. -/
theorem isSuperClusterPairWithEntries.mem_and_ne {N N' Z : Type*} [DecidableEq Z] {m : ℕ}
    {scOf : N → Z} {scOf' : N' → Z} {R : List N} {Q : List N'} {C D : Z}
    (h : isSuperClusterPairWithEntries m scOf scOf' R Q C D) :
    C ∈ Q.map scOf' ∧ D ∈ Q.map scOf' ∧ C ≠ D := by
  rcases h with ⟨_, _, _, _, i, hi, hC, hD⟩
  have hmemC : C ∈ Q.map scOf' :=
    mem_compressedZones_iff.mp (hC ▸ List.getElem_mem (Nat.lt_of_succ_lt hi))
  have hmemD : D ∈ Q.map scOf' :=
    mem_compressedZones_iff.mp (hD ▸ List.getElem_mem hi)
  have hne : C ≠ D := by
    have hch := List.isChain_iff_getElem.mp (List.isChain_destutter _ _) i hi
    exact hC ▸ hD ▸ hch
  exact ⟨hmemC, hmemD, hne⟩

/-- Super-cluster pair extraction rule from the source text: `(C, D)` is extracted when `C` and
`D` appear in both `R` and `Q`, each of `C` and `D` is entered twice in `Q` (`m = 2` in
`isSuperClusterPairWithEntries`), and `C` immediately precedes `D` in `Q`. Note that `m = 2`
models the literal two-entry count stated in the source prose, whereas single-entry (`m = 1`)
corresponds to crossing the boundary of `C` and `D` along two closed-tour arcs
(`clusterBoundaryArcCount_eq_two_iff`). -/
def isSuperClusterExtractedPair {N N' Z : Type*} [DecidableEq Z] (scOf : N → Z) (scOf' : N' → Z)
    (R : List N) (Q : List N') (C D : Z) : Prop :=
  isSuperClusterPairWithEntries 2 scOf scOf' R Q C D

lemma isSuperClusterExtractedPair_def {N N' Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (scOf' : N' → Z) (R : List N) (Q : List N') (C D : Z) :
    isSuperClusterExtractedPair scOf scOf' R Q C D =
      isSuperClusterPairWithEntries 2 scOf scOf' R Q C D := rfl

instance decidableIsSuperClusterExtractedPair {N N' Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (scOf' : N' → Z) (R : List N) (Q : List N') (C D : Z) :
    Decidable (isSuperClusterExtractedPair scOf scOf' R Q C D) :=
  inferInstanceAs (Decidable (isSuperClusterPairWithEntries 2 scOf scOf' R Q C D))

/-- Concrete witness verifying that `isSuperClusterExtractedPair` holds on `Q = [0, 1, 2, 0, 1]`
and `R = [0, 1, 2]` for the consecutive two-entry super-cluster pair `(0, 1)`. -/
theorem isSuperClusterExtractedPair_twice_witness :
    isSuperClusterExtractedPair id id ([0, 1, 2] : List ℕ) ([0, 1, 2, 0, 1] : List ℕ) 0 1 := by
  decide

private lemma destutter_cons_same_ch {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (x :: x :: xs).destutter (· ≠ ·) = (x :: xs).destutter (· ≠ ·) := by
  simp [List.destutter_cons']

private lemma destutter_cons_ne_ch {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (xs : List α) : (x :: y :: xs).destutter (· ≠ ·) = x :: (y :: xs).destutter (· ≠ ·) := by
  simp [List.destutter_cons', hxy]

private lemma countChain_false_append_false_destutter_ch :
    ∀ l : List Bool,
      countChain (· != ·) (false :: l ++ [false]) = 2 * (l.destutter (· ≠ ·)).count true
  | [] => rfl
  | [b] => by cases b <;> rfl
  | false :: false :: rest => by
    rw [destutter_cons_same_ch]
    have ih := countChain_false_append_false_destutter_ch (false :: rest)
    change countChain (· != ·) (false :: false :: (false :: rest ++ [false])) = _
    rw [countChain_cons_cons]; simpa using ih
  | false :: true :: rest => by
    rw [destutter_cons_ne_ch (by decide)]
    have ih := countChain_false_append_false_destutter_ch (true :: rest)
    change countChain (· != ·) (false :: false :: (true :: rest ++ [false])) = _
    rw [countChain_cons_cons]; simpa using ih
  | true :: false :: rest => by
    rw [destutter_cons_ne_ch (by decide), List.count_cons_self]
    have ih := countChain_false_append_false_destutter_ch (false :: rest)
    have hstep : countChain (· != ·) (false :: true :: false :: rest ++ [false]) =
        2 + countChain (· != ·) (false :: false :: rest ++ [false]) := by
      change countChain (· != ·) (false :: true :: false :: (rest ++ [false])) =
        2 + countChain (· != ·) (false :: false :: (rest ++ [false]))
      rw [countChain_cons_cons, countChain_cons_cons, countChain_cons_cons]; simp; omega
    rw [hstep, ih]; omega
  | true :: true :: rest => by
    rw [destutter_cons_same_ch]
    have ih := countChain_false_append_false_destutter_ch (true :: rest)
    have hstep : countChain (· != ·) (false :: true :: true :: rest ++ [false]) =
        countChain (· != ·) (false :: true :: rest ++ [false]) := by
      change countChain (· != ·) (false :: true :: true :: (rest ++ [false])) =
        countChain (· != ·) (false :: true :: (rest ++ [false]))
      rw [countChain_cons_cons, countChain_cons_cons, countChain_cons_cons]; simp
    exact hstep.trans ih

private lemma destutter_map_beq_count_true_of_isChain_ne {Z : Type*} [DecidableEq Z] (C : Z) :
    ∀ {cs : List Z}, cs.IsChain (· ≠ ·) →
      ((cs.map (· == C)).destutter (· ≠ ·)).count true = cs.count C
  | [], _ => rfl
  | [x], _ => by
    by_cases hx : x = C
    · subst hx; simp
    · simp [hx]
  | x :: y :: ys, hch => by
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hch
    have ih := destutter_map_beq_count_true_of_isChain_ne C htail
    by_cases hx : x = C
    · subst hx
      have hy : (y == x) = false := beq_eq_false_iff_ne.mpr hxy.symm
      simp only [List.map_cons, beq_self_eq_true, hy]
      rw [destutter_cons_ne_ch (by decide), List.count_cons_self, List.count_cons_self]
      simp only [List.map_cons, hy] at ih
      omega
    · have hxb : (x == C) = false := beq_eq_false_iff_ne.mpr hx
      by_cases hy : y = C
      · subst hy
        simp only [List.map_cons, hxb, beq_self_eq_true]
        rw [destutter_cons_ne_ch (by decide), List.count_cons_of_ne (by decide),
          List.count_cons_of_ne hx]
        simpa [List.map_cons] using ih
      · have hyb : (y == C) = false := beq_eq_false_iff_ne.mpr hy
        simp only [List.map_cons, hxb, hyb]
        rw [destutter_cons_same_ch, List.count_cons_of_ne hx]
        simpa [List.map_cons, hyb] using ih

/-- Number of closed-tour arcs along `rootedTourArcs Q` entering or leaving cluster `C`. -/
def clusterBoundaryArcCount {N Z : Type*} [DecidableEq Z] (scOf : N → Z) (C : Z)
    (Q : List N) : ℕ :=
  (rootedTourArcs Q).countP
    (fun e ↦ (nodeZone scOf e.1 == some C) != (nodeZone scOf e.2 == some C))

lemma clusterBoundaryArcCount_def {N Z : Type*} [DecidableEq Z] (scOf : N → Z) (C : Z)
    (Q : List N) :
    clusterBoundaryArcCount scOf C Q =
      (rootedTourArcs Q).countP
        (fun e ↦ (nodeZone scOf e.1 == some C) != (nodeZone scOf e.2 == some C)) := rfl

@[simp, grind =]
theorem clusterBoundaryArcCount_nil {N Z : Type*} [DecidableEq Z] (scOf : N → Z) (C : Z) :
    clusterBoundaryArcCount scOf C ([] : List N) = 0 := by
  simp [clusterBoundaryArcCount_def]

/-- Closed-tour boundary-arc identity: every contiguous visit to cluster `C` along `Q` contributes
one entry arc and one exit arc, so `clusterBoundaryArcCount` equals twice the entry count
`((Q.map scOf).destutter (· ≠ ·)).count C`. -/
theorem clusterBoundaryArcCount_eq_two_mul_count {N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (C : Z) (Q : List N) :
    clusterBoundaryArcCount scOf C Q = 2 * ((Q.map scOf).destutter (· ≠ ·)).count C := by
  by_cases hQ : Q = []
  · subst hQ; simp
  · let pOz : Option Z → Bool := (· == some C)
    let pZ : Z → Bool := (· == C)
    rw [clusterBoundaryArcCount_def, rootedTourArcs_def]
    change ((Optimization.tourNodes Q).zip (Optimization.tourNodes Q).tail).countP
        (fun e ↦ pOz (nodeZone scOf e.1) != pOz (nodeZone scOf e.2)) = _
    rw [countChain_map_pair (nodeZone scOf) (fun x y ↦ pOz x != pOz y)]
    have hmap : (Optimization.tourNodes Q).map (nodeZone scOf) =
        none :: (Q.map scOf).map some ++ [none] := by
      simp [Optimization.tourNodes_def, nodeZone_def, List.map_map]
    rw [hmap, countChain_eq_destutter_ne _ (fun _ ↦ by simp),
      destutter_ne_none_cons_map_some_append_none (by simp [hQ]), ← compressedZones_def]
    have hbool :
        countChain (fun x y ↦ pOz x != pOz y)
            (none :: (compressedZones scOf Q).map some ++ [none]) =
          countChain (· != ·) (false :: (compressedZones scOf Q).map pZ ++ [false]) := by
      have hmap2 :
          (none :: (compressedZones scOf Q).map some ++ [none]).map pOz =
            false :: (compressedZones scOf Q).map pZ ++ [false] := by
        simp [pOz, pZ, List.map_map, Function.comp_def]
      rw [← hmap2]
      change List.countP (fun p ↦ pOz p.1 != pOz p.2)
          ((none :: (compressedZones scOf Q).map some ++ [none]).zip
            (none :: (compressedZones scOf Q).map some ++ [none]).tail) =
        countChain (· != ·) ((none :: (compressedZones scOf Q).map some ++ [none]).map pOz)
      exact countChain_map_pair pOz (· != ·) _
    rw [hbool, countChain_false_append_false_destutter_ch]
    have hcnt := destutter_map_beq_count_true_of_isChain_ne C (isChain_ne_compressedZones scOf Q)
    rw [compressedZones_def] at hcnt ⊢
    exact congrArg (2 * ·) hcnt

/-- Crossing the boundary of cluster `C` along two closed-tour arcs (`clusterBoundaryArcCount = 2`,
one entry and one exit) is equivalent to `C` being entered once (`m = 1`). -/
theorem clusterBoundaryArcCount_eq_two_iff {N Z : Type*} [DecidableEq Z] (scOf : N → Z) (C : Z)
    (Q : List N) :
    clusterBoundaryArcCount scOf C Q = 2 ↔ ((Q.map scOf).destutter (· ≠ ·)).count C = 1 := by
  rw [clusterBoundaryArcCount_eq_two_mul_count]; omega

/-- Candidate tour `tour` satisfies the Full model's super-cluster constraints when every extracted
super-cluster pair `(C, D) ∈ scPairs` satisfies the path constraint `SatisfiesPathConstraint`. -/
def SatisfiesFullSuperClusterConstraints {N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (tour : List N) (scPairs : List (Z × Z)) : Prop :=
  ∀ p ∈ scPairs, SatisfiesPathConstraint scOf tour p.1 p.2

lemma satisfiesFullSuperClusterConstraints_def {N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (tour : List N) (scPairs : List (Z × Z)) :
    SatisfiesFullSuperClusterConstraints scOf tour scPairs =
      ∀ p ∈ scPairs, SatisfiesPathConstraint scOf tour p.1 p.2 := rfl

@[simp, grind =]
theorem satisfiesFullSuperClusterConstraints_iff {N Z : Type*} [DecidableEq Z] {scOf : N → Z}
    {tour : List N} {scPairs : List (Z × Z)} :
    SatisfiesFullSuperClusterConstraints scOf tour scPairs ↔
      ∀ p ∈ scPairs, SatisfiesPathConstraint scOf tour p.1 p.2 := Iff.rfl

instance decidableSatisfiesFullSuperClusterConstraints {N Z : Type*} [DecidableEq Z]
    (scOf : N → Z) (tour : List N) (scPairs : List (Z × Z)) :
    Decidable (SatisfiesFullSuperClusterConstraints scOf tour scPairs) :=
  inferInstanceAs (Decidable (∀ p ∈ scPairs, SatisfiesPathConstraint scOf tour p.1 p.2))

/-- Penalty for violated Full super-cluster path constraints with weight `ρ`. -/
def fullSuperClusterPenalty {N Z : Type*} [DecidableEq Z] (ρ : ℝ) (scOf : N → Z) (tour : List N)
    (scPairs : List (Z × Z)) : ℝ :=
  zoneOrderPenalty 0 ρ [] scPairs scOf tour

lemma fullSuperClusterPenalty_def {N Z : Type*} [DecidableEq Z] (ρ : ℝ) (scOf : N → Z)
    (tour : List N) (scPairs : List (Z × Z)) :
    fullSuperClusterPenalty ρ scOf tour scPairs = zoneOrderPenalty 0 ρ [] scPairs scOf tour := rfl

theorem fullSuperClusterPenalty_nonneg {N Z : Type*} [DecidableEq Z] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (scOf : N → Z) (tour : List N) (scPairs : List (Z × Z)) :
    0 ≤ fullSuperClusterPenalty ρ scOf tour scPairs :=
  zoneOrderPenalty_nonneg le_rfl hρ [] scPairs scOf tour

theorem fullSuperClusterPenalty_eq_zero_iff {N Z : Type*} [DecidableEq Z] {ρ : ℝ} (hρ : 0 < ρ)
    (scOf : N → Z) (tour : List N) (scPairs : List (Z × Z)) :
    fullSuperClusterPenalty ρ scOf tour scPairs = 0 ↔
      SatisfiesFullSuperClusterConstraints scOf tour scPairs := by
  rw [fullSuperClusterPenalty_def, zoneOrderPenalty_def]
  simp [mul_eq_zero, hρ.ne', List.countP_eq_zero, SatisfiesFullSuperClusterConstraints]

/-- Candidate tour `tour` satisfies the Alternate model's super-cluster constraints when every
extracted super-cluster pair `(C, D) ∈ scPairs` satisfies the precedence constraint
`SatisfiesPrecedenceConstraint`. -/
def SatisfiesAltSuperClusterConstraints {N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (tour : List N) (scPairs : List (Z × Z)) : Prop :=
  ∀ p ∈ scPairs, SatisfiesPrecedenceConstraint scOf tour p.1 p.2

lemma satisfiesAltSuperClusterConstraints_def {N Z : Type*} [DecidableEq Z] (scOf : N → Z)
    (tour : List N) (scPairs : List (Z × Z)) :
    SatisfiesAltSuperClusterConstraints scOf tour scPairs =
      ∀ p ∈ scPairs, SatisfiesPrecedenceConstraint scOf tour p.1 p.2 := rfl

@[simp, grind =]
theorem satisfiesAltSuperClusterConstraints_iff {N Z : Type*} [DecidableEq Z] {scOf : N → Z}
    {tour : List N} {scPairs : List (Z × Z)} :
    SatisfiesAltSuperClusterConstraints scOf tour scPairs ↔
      ∀ p ∈ scPairs, SatisfiesPrecedenceConstraint scOf tour p.1 p.2 := Iff.rfl

instance decidableSatisfiesAltSuperClusterConstraints {N Z : Type*} [DecidableEq Z]
    (scOf : N → Z) (tour : List N) (scPairs : List (Z × Z)) :
    Decidable (SatisfiesAltSuperClusterConstraints scOf tour scPairs) :=
  inferInstanceAs (Decidable (∀ p ∈ scPairs, SatisfiesPrecedenceConstraint scOf tour p.1 p.2))

/-- Penalty for violated Alternate super-cluster precedence constraints with weight `ρ`. -/
def altSuperClusterPenalty {N Z : Type*} [DecidableEq Z] (ρ : ℝ) (scOf : N → Z) (tour : List N)
    (scPairs : List (Z × Z)) : ℝ :=
  zonePrecedencePenalty ρ scPairs scOf tour

lemma altSuperClusterPenalty_def {N Z : Type*} [DecidableEq Z] (ρ : ℝ) (scOf : N → Z)
    (tour : List N) (scPairs : List (Z × Z)) :
    altSuperClusterPenalty ρ scOf tour scPairs = zonePrecedencePenalty ρ scPairs scOf tour := rfl

theorem altSuperClusterPenalty_nonneg {N Z : Type*} [DecidableEq Z] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (scOf : N → Z) (tour : List N) (scPairs : List (Z × Z)) :
    0 ≤ altSuperClusterPenalty ρ scOf tour scPairs :=
  zonePrecedencePenalty_nonneg hρ scPairs scOf tour

theorem altSuperClusterPenalty_eq_zero_iff {N Z : Type*} [DecidableEq Z] {ρ : ℝ} (hρ : 0 < ρ)
    (scOf : N → Z) (tour : List N) (scPairs : List (Z × Z)) :
    altSuperClusterPenalty ρ scOf tour scPairs = 0 ↔
      SatisfiesAltSuperClusterConstraints scOf tour scPairs :=
  zonePrecedencePenalty_eq_zero_iff hρ scPairs scOf tour

/-- Every candidate tour satisfying the Full super-cluster path constraints satisfies the Alternate
super-cluster precedence constraints on the same extracted pairs. -/
theorem SatisfiesFullSuperClusterConstraints.satisfiesAltSuperClusterConstraints
    {N Z : Type*} [DecidableEq Z] {scOf : N → Z} {tour : List N} {scPairs : List (Z × Z)}
    (h : SatisfiesFullSuperClusterConstraints scOf tour scPairs) :
    SatisfiesAltSuperClusterConstraints scOf tour scPairs :=
  fun p hp ↦ (h p hp).satisfiesPrecedenceConstraint

/-- Specialization of `SatisfiesFullSuperClusterConstraints` to `AmazonZoneID` super-cluster keys
`fun v ↦ zoneClusterKey S (zoneOf v)`. -/
def SatisfiesAmazonFullSuperCluster {N : Type*} (S : Finset ZoneSymbol)
    (zoneOf : N → AmazonZoneID) (tour : List N)
    (scPairs : List ((Subtype (· ∈ S) → String ⊕ ℤ) × (Subtype (· ∈ S) → String ⊕ ℤ))) : Prop :=
  SatisfiesFullSuperClusterConstraints (fun v ↦ zoneClusterKey S (zoneOf v)) tour scPairs

/-- Specialization of `SatisfiesAltSuperClusterConstraints` to `AmazonZoneID` super-cluster keys
`fun v ↦ zoneClusterKey S (zoneOf v)`. -/
def SatisfiesAmazonAltSuperCluster {N : Type*} (S : Finset ZoneSymbol)
    (zoneOf : N → AmazonZoneID) (tour : List N)
    (scPairs : List ((Subtype (· ∈ S) → String ⊕ ℤ) × (Subtype (· ∈ S) → String ⊕ ℤ))) : Prop :=
  SatisfiesAltSuperClusterConstraints (fun v ↦ zoneClusterKey S (zoneOf v)) tour scPairs

theorem SatisfiesAmazonFullSuperCluster.satisfiesAmazonAltSuperCluster {N : Type*}
    {S : Finset ZoneSymbol} {zoneOf : N → AmazonZoneID} {tour : List N}
    {scPairs : List ((Subtype (· ∈ S) → String ⊕ ℤ) × (Subtype (· ∈ S) → String ⊕ ℤ))}
    (h : SatisfiesAmazonFullSuperCluster S zoneOf tour scPairs) :
    SatisfiesAmazonAltSuperCluster S zoneOf tour scPairs :=
  SatisfiesFullSuperClusterConstraints.satisfiesAltSuperClusterConstraints h

/-- Zone `A-2.2E` of benchmark route `amz0002`. -/
def amzA22E : AmazonZoneID := ⟨"A", 2, 2, "E"⟩
/-- Zone `A-2.1E` of benchmark route `amz0002`. -/
def amzA21E : AmazonZoneID := ⟨"A", 2, 1, "E"⟩
/-- Zone `A-2.1D` of benchmark route `amz0002`. -/
def amzA21D : AmazonZoneID := ⟨"A", 2, 1, "D"⟩
/-- Zone `A-2.2D` of benchmark route `amz0002`. -/
def amzA22D : AmazonZoneID := ⟨"A", 2, 2, "D"⟩
/-- Zone `A-2.3D` of benchmark route `amz0002`. -/
def amzA23D : AmazonZoneID := ⟨"A", 2, 3, "D"⟩
/-- Zone `A-2.3C` of benchmark route `amz0002`. -/
def amzA23C : AmazonZoneID := ⟨"A", 2, 3, "C"⟩
/-- Zone `A-2.2C` of benchmark route `amz0002`. -/
def amzA22C : AmazonZoneID := ⟨"A", 2, 2, "C"⟩
/-- Zone `A-2.1C` of benchmark route `amz0002`. -/
def amzA21C : AmazonZoneID := ⟨"A", 2, 1, "C"⟩
/-- Zone `A-2.1B` of benchmark route `amz0002`. -/
def amzA21B : AmazonZoneID := ⟨"A", 2, 1, "B"⟩
/-- Zone `A-2.2B` of benchmark route `amz0002`. -/
def amzA22B : AmazonZoneID := ⟨"A", 2, 2, "B"⟩

/-- Sequence of customer zone IDs visited along route `amz0002`. -/
def amz0002Tour : List AmazonZoneID :=
  [amzA22E, amzA21E, amzA21D, amzA22D, amzA23D, amzA23C, amzA22C, amzA21C, amzA21B, amzA22B]

theorem amz0002_hierarchy_verification :
    let U : Finset ZoneSymbol := {.gamma}
    let T : Finset ZoneSymbol := {.gamma, .xCoord}
    let S : Finset ZoneSymbol := {.gamma, .xCoord, .delta}
    IsZoneHierarchyChain U T S ∧ (∃! u : ZoneSymbol, u ∉ S ∧ u = .yCoord) ∧
    (SameZoneCluster S amzA22E amzA21E ∧ ¬ SameZoneCluster S amzA21E amzA21D) ∧
    (SameZoneCluster S amzA21D amzA22D ∧ SameZoneCluster S amzA22D amzA23D) ∧
    (SameZoneCluster S amzA23C amzA22C ∧ SameZoneCluster S amzA22C amzA21C) ∧
    (SameZoneCluster S amzA21B amzA22B) ∧
    (∀ z₁ ∈ amz0002Tour, ∀ z₂ ∈ amz0002Tour, SameZoneCluster T z₁ z₂) ∧
    boundaryNeighborPairs .yCoord amzA21E amzA22E amzA21D amzA23D = [(amzA21E, amzA21D)] ∧
    boundaryNeighborPairs .yCoord amzA21D amzA23D amzA21C amzA23C =
      [(amzA21D, amzA21C), (amzA23D, amzA23C)] ∧
    SatisfiesNeighborConstraint id amz0002Tour amzA21E amzA21D ∧
    SatisfiesNeighborConstraint id amz0002Tour amzA23D amzA23C ∧
    boundaryNeighborPenalty 1 id amz0002Tour
      (boundaryNeighborPairs .yCoord amzA21D amzA23D amzA21C amzA23C) = 0 ∧
    multiLevelClusterPenalty 1 1 1 1 id U T S amz0002Tour = 0 := by
  intro U T S
  have hchain : IsZoneHierarchyChain U T S :=
    ⟨Finset.ssubset_iff_subset_ne.mpr ⟨by decide, by decide⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  have homit : ∃! u : ZoneSymbol, u ∉ S ∧ u = .yCoord := ⟨.yCoord, ⟨by decide, rfl⟩, fun _ h ↦ h.2⟩
  have hallT : ∀ z₁ ∈ amz0002Tour, ∀ z₂ ∈ amz0002Tour, SameZoneCluster T z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ s hs
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [amz0002Tour, List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> rfl
  have hbn2 : boundaryNeighborPairs .yCoord amzA21D amzA23D amzA21C amzA23C =
      [(amzA21D, amzA21C), (amzA23D, amzA23C)] := by decide
  have hN2 : SatisfiesNeighborConstraint id amz0002Tour amzA23D amzA23C := by decide
  have hpen_bn : boundaryNeighborPenalty 1 id amz0002Tour
      (boundaryNeighborPairs .yCoord amzA21D amzA23D amzA21C amzA23C) = 0 := by
    rw [hbn2, boundaryNeighborPenalty_eq_zero_iff one_pos]; exact ⟨(amzA23D, amzA23C), by simp, hN2⟩
  have hdel_cont : IsZoneClustered AmazonZoneID.delta amz0002Tour :=
    (isZoneClustered_iff_nodup_compressedZones AmazonZoneID.delta amz0002Tour).mpr (by decide)
  have hml : multiLevelClusterPenalty 1 1 1 1 id U T S amz0002Tour = 0 := by
    rw [multiLevelClusterPenalty_eq_zero_iff one_pos one_pos one_pos one_pos]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i j k hi hj hk hij hjk heq
      rw [← zoneClusterEq_iff_key_eq, zoneClusterEq_eq_true_iff] at heq ⊢; intro s hs
      by_cases hsd : s = .delta
      · subst hsd
        have hdk : amz0002Tour[i].delta = amz0002Tour[k].delta := by
          simpa [zoneSymbolVal] using heq .delta hs
        simpa [zoneSymbolVal] using hdel_cont hi hj hk hij hjk hdk
      · exact hallT _ (List.getElem_mem hi) _ (List.getElem_mem hj) s (by
          simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
          rcases hs with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl;
            exact False.elim (hsd rfl)])
    · intro i j _ hi hj _ _ _ _
      rw [← zoneClusterEq_iff_key_eq, zoneClusterEq_eq_true_iff]
      exact hallT _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    · intro i j _ hi hj _ _ _ _
      rw [← zoneClusterEq_iff_key_eq, zoneClusterEq_eq_true_iff]
      exact fun s hs ↦ hallT _ (List.getElem_mem hi) _ (List.getElem_mem hj) s
        (hchain.u_ssub_t.subset hs)
  exact ⟨hchain, homit, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide, hallT, by decide, hbn2, by decide, hN2, hpen_bn, hml⟩

/-- Verification on benchmark route `amz0002` that super-clusters `D`
(`[amzA21D, amzA22D, amzA23D]`) and `B` (`[amzA21B, amzA22B]`) appear in strictly sorted `Ord`
order while super-clusters `E` (`[amzA22E, amzA21E]`) and `C` (`[amzA23C, amzA22C, amzA21C]`)
appear in reverse-sorted `Ord` order, with all internal sorted neighbor constraints satisfied
along `amz0002Tour`. -/
theorem amz0002_superCluster_sorted_orders :
    let scE_sorted : List AmazonZoneID := [amzA21E, amzA22E]
    let scD_sorted : List AmazonZoneID := [amzA21D, amzA22D, amzA23D]
    let scC_sorted : List AmazonZoneID := [amzA21C, amzA22C, amzA23C]
    let scB_sorted : List AmazonZoneID := [amzA21B, amzA22B]
    compressedZones id amz0002Tour =
      scE_sorted.reverse ++ scD_sorted ++ scC_sorted.reverse ++ scB_sorted ∧
    scE_sorted.Pairwise (fun a b ↦ compare a b = .lt) ∧
    scD_sorted.Pairwise (fun a b ↦ compare a b = .lt) ∧
    scC_sorted.Pairwise (fun a b ↦ compare a b = .lt) ∧
    scB_sorted.Pairwise (fun a b ↦ compare a b = .lt) ∧
    [amzA22E, amzA21E] = scE_sorted.reverse ∧ [amzA21D, amzA22D, amzA23D] = scD_sorted ∧
    [amzA23C, amzA22C, amzA21C] = scC_sorted.reverse ∧ [amzA21B, amzA22B] = scB_sorted ∧
    (∀ (i : ℕ) (hi : i + 1 < scE_sorted.length),
      SatisfiesNeighborConstraint id amz0002Tour scE_sorted[i] scE_sorted[i + 1]) ∧
    (∀ (i : ℕ) (hi : i + 1 < scD_sorted.length),
      SatisfiesNeighborConstraint id amz0002Tour scD_sorted[i] scD_sorted[i + 1]) ∧
    (∀ (i : ℕ) (hi : i + 1 < scC_sorted.length),
      SatisfiesNeighborConstraint id amz0002Tour scC_sorted[i] scC_sorted[i + 1]) ∧
    (∀ (i : ℕ) (hi : i + 1 < scB_sorted.length),
      SatisfiesNeighborConstraint id amz0002Tour scB_sorted[i] scB_sorted[i + 1]) := by
  intro scE_sorted scD_sorted scC_sorted scB_sorted
  have hC : IsZoneClustered id amz0002Tour := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · exact (superCluster_neighbors_iff_eq_or_reverse hC (by decide)
      (pre := []) (mid := scE_sorted.reverse)
      (suf := scD_sorted ++ scC_sorted.reverse ++ scB_sorted)
      (by decide) (List.reverse_perm _)).mpr (Or.inr rfl)
  · exact (superCluster_neighbors_iff_eq_or_reverse hC (by decide)
      (pre := scE_sorted.reverse) (mid := scD_sorted) (suf := scC_sorted.reverse ++ scB_sorted)
      (by decide) (.refl _)).mpr (Or.inl rfl)
  · exact (superCluster_neighbors_iff_eq_or_reverse hC (by decide)
      (pre := scE_sorted.reverse ++ scD_sorted) (mid := scC_sorted.reverse) (suf := scB_sorted)
      (by decide) (List.reverse_perm _)).mpr (Or.inr rfl)
  · exact (superCluster_neighbors_iff_eq_or_reverse hC (by decide)
      (pre := scE_sorted.reverse ++ scD_sorted ++ scC_sorted.reverse) (mid := scB_sorted)
      (suf := []) (by decide) (.refl _)).mpr (Or.inl rfl)

end HierarchicalZoneIDs

/-! ### §5 Competition Penalty Levels and §5.1 Best-of-Two Tour Selection -/

section BestOfTwo

/-- Low-tier competition violation weight (`1`), assigned to violated zone-precedence and
zone-neighbor constraints. -/
def contestLowPenalty : ℝ := 1

@[simp, grind =] theorem contestLowPenalty_eq : contestLowPenalty = 1 := rfl

/-- High-tier competition violation weight (`1000`), assigned to violated zone-path, super-cluster,
super-super-cluster, and top-level cluster constraints. -/
def contestHighPenalty : ℝ := 1000

@[simp, grind =] theorem contestHighPenalty_eq : contestHighPenalty = 1000 := rfl

theorem contestLowPenalty_lt_contestHighPenalty :
    0 < contestLowPenalty ∧ contestLowPenalty < contestHighPenalty := by
  norm_num [contestLowPenalty, contestHighPenalty]

/-- Concrete separation on `AmazonZoneID` (`S = {.gamma, .xCoord, .delta}`) between the Full and
Alternate super-cluster constraint models: for the two-entry reference route
`Q = [amzA21E, amzA21D, amzA21C, amzA21E, amzA21D]` and a target route / candidate tour
`tour = [amzA21E, amzA21C, amzA21D]` visiting an intermediate super-cluster `X` between `C` and
`D`, `isSuperClusterExtractedPair` extracts `(C, D)`, the Alternate model is feasible with penalty
`0`, and the Full model is violated with competition penalty `1000 > 0`. -/
theorem exists_alt_not_full_superCluster_tour :
    let S : Finset ZoneSymbol := {.gamma, .xCoord, .delta}
    let scOf : AmazonZoneID → (Subtype (· ∈ S) → String ⊕ ℤ) := fun v ↦ zoneClusterKey S (id v)
    let C := scOf amzA21E
    let D := scOf amzA21D
    let Q : List AmazonZoneID := [amzA21E, amzA21D, amzA21C, amzA21E, amzA21D]
    let tour : List AmazonZoneID := [amzA21E, amzA21C, amzA21D]
    isSuperClusterExtractedPair scOf scOf tour Q C D ∧
    SatisfiesAltSuperClusterConstraints scOf tour [(C, D)] ∧
    SatisfiesAmazonAltSuperCluster S id tour [(C, D)] ∧
    altSuperClusterPenalty contestHighPenalty scOf tour [(C, D)] = 0 ∧
    ¬ SatisfiesFullSuperClusterConstraints scOf tour [(C, D)] ∧
    ¬ SatisfiesAmazonFullSuperCluster S id tour [(C, D)] ∧
    fullSuperClusterPenalty contestHighPenalty scOf tour [(C, D)] = 1000 ∧
    0 < fullSuperClusterPenalty contestHighPenalty scOf tour [(C, D)] := by
  intro S scOf C D Q tour
  have hextr : isSuperClusterExtractedPair scOf scOf tour Q C D := by decide
  have halt : SatisfiesAltSuperClusterConstraints scOf tour [(C, D)] := by decide
  have hnfull : ¬ SatisfiesFullSuperClusterConstraints scOf tour [(C, D)] := by decide
  have halt_pen : altSuperClusterPenalty contestHighPenalty scOf tour [(C, D)] = 0 :=
    (altSuperClusterPenalty_eq_zero_iff (by norm_num [contestHighPenalty])
      scOf tour [(C, D)]).mpr halt
  have hfull_cnt :
      ([(C, D)].countP (fun p ↦ !decide (SatisfiesPathConstraint scOf tour p.1 p.2))) = 1 := by
    decide
  have hfull_pen : fullSuperClusterPenalty contestHighPenalty scOf tour [(C, D)] = 1000 := by
    rw [fullSuperClusterPenalty_def, zoneOrderPenalty_def, hfull_cnt]
    norm_num [contestHighPenalty]
  exact ⟨hextr, halt, halt, halt_pen, hnfull, hnfull, hfull_pen, by linarith⟩

/-- Default merge factor (`1.01`) balancing the Full and Alternate LKH-AMZ models. -/
def defaultMergeFactor : ℝ := 1.01

@[simp, grind =] theorem defaultMergeFactor_eq : defaultMergeFactor = 1.01 := rfl

/-- Best-of-two tour selector: selects the Full model tour `T_f` when
`len T_f ≤ mergeFactor * len T_a`, otherwise selects the Alternate model tour `T_a`. -/
noncomputable def selectBestOfTwo {X : Type*} (mergeFactor : ℝ) (len : X → ℝ) (T_f T_a : X) : X :=
  by classical exact if len T_f ≤ mergeFactor * len T_a then T_f else T_a

theorem selectBestOfTwo_def {X : Type*} (mergeFactor : ℝ) (len : X → ℝ) (T_f T_a : X) :
    selectBestOfTwo mergeFactor len T_f T_a =
      (by classical exact if len T_f ≤ mergeFactor * len T_a then T_f else T_a) := rfl

theorem selectBestOfTwo_eq_full_iff {X : Type*} (mergeFactor : ℝ) (len : X → ℝ)
    {T_f T_a : X} (hne : T_f ≠ T_a) :
    selectBestOfTwo mergeFactor len T_f T_a = T_f ↔ len T_f ≤ mergeFactor * len T_a := by
  classical rw [selectBestOfTwo_def]; split_ifs with h
  · simp [h]
  · exact ⟨fun heq ↦ (hne heq.symm).elim, fun hle ↦ (h hle).elim⟩

theorem selectBestOfTwo_eq_alt_iff {X : Type*} (mergeFactor : ℝ) (len : X → ℝ)
    {T_f T_a : X} (hne : T_f ≠ T_a) :
    selectBestOfTwo mergeFactor len T_f T_a = T_a ↔ mergeFactor * len T_a < len T_f := by
  classical rw [selectBestOfTwo_def]; split_ifs with h
  · exact ⟨fun heq ↦ (hne heq).elim, fun hlt ↦ (not_le_of_gt hlt h).elim⟩
  · exact ⟨fun _ ↦ lt_of_not_ge h, fun _ ↦ rfl⟩

/-- When the Alternate model is triggered (`mergeFactor * len T_a < len T_f`) with
`1 ≤ mergeFactor` and `0 ≤ len T_a`, the best-of-two selection strictly improves `len T_f`. -/
theorem len_selectBestOfTwo_lt_of_alt {X : Type*} {mergeFactor : ℝ} (hm : 1 ≤ mergeFactor)
    (len : X → ℝ) {T_f T_a : X} (ha_nn : 0 ≤ len T_a) (hlt : mergeFactor * len T_a < len T_f) :
    len (selectBestOfTwo mergeFactor len T_f T_a) < len T_f := by
  classical
  rw [selectBestOfTwo_def, ite_eq_right (not_le_of_gt hlt)]
  exact lt_of_le_of_lt (by nlinarith) hlt

/-- Worst-case travel-time ratio bound for best-of-two selection: for `1 ≤ mergeFactor` and
nonnegative tour travel times `0 ≤ len T_f`, `0 ≤ len T_a`, the selected tour has travel time at
most `mergeFactor * min (len T_f) (len T_a)`. -/
theorem len_selectBestOfTwo_le_mul_min {X : Type*} {mergeFactor : ℝ} (hm : 1 ≤ mergeFactor)
    (len : X → ℝ) {T_f T_a : X} (hf_nn : 0 ≤ len T_f) (ha_nn : 0 ≤ len T_a) :
    len (selectBestOfTwo mergeFactor len T_f T_a) ≤ mergeFactor * min (len T_f) (len T_a) := by
  classical
  rw [selectBestOfTwo_def]; split_ifs with h
  · rcases le_total (len T_f) (len T_a) with hfa | haf
    · rw [min_eq_left hfa]; nlinarith
    · rw [min_eq_right haf]; exact h
  · have hlt : mergeFactor * len T_a < len T_f := lt_of_not_ge h
    rw [min_eq_right (by nlinarith : len T_a ≤ len T_f)]; nlinarith

end BestOfTwo

end Papers.arxiv_2112_15192
