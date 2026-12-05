module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoverAlgebra
public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_2109_11786.WeightedBowenMetric

import Mathlib.Order.Filter.ENNReal

/-!
# Classical and Weighted Mean Topological Dimension

This module defines classical topological mean dimension and weighted topological mean dimension
for finite factor towers `(X i, T i)` (`i : Fin (m + 1)`):

1. **Classical topological mean dimension**: finite dynamical cover joins `dynCoverJoin`,
   subadditivity of reduced cover order `subadditive_coverMinOrder_dynCoverJoin` on normal spaces,
   Fekete convergence `tendsto_coverMinOrder_dynCoverJoin_div`, cover mean dimension
   `topCoverMeanDim`, and topological mean dimension `topMeanDim`.
2. **Weighted topological mean dimension**: weighted dynamical cover joins `weightedDynCover`, time
   monotonicity `weightedDynCover_mono_time`, weighted cover mean dimension `weightedCoverMeanDim`,
   and weighted mean dimension `weightedMeanDim`.

## Main declarations

- `Papers.arxiv_2109_11786.dynCoverJoin`,
  `Papers.arxiv_2109_11786.subadditive_coverMinOrder_dynCoverJoin`,
  `Papers.arxiv_2109_11786.tendsto_coverMinOrder_dynCoverJoin_div`,
  `Papers.arxiv_2109_11786.topCoverMeanDim`,
  `Papers.arxiv_2109_11786.topCoverMeanDim_eq_ofReal_lim`,
  `Papers.arxiv_2109_11786.topMeanDim`.
- `Papers.arxiv_2109_11786.weightedDynCover`,
  `Papers.arxiv_2109_11786.weightedDynCover_mono_time`,
  `Papers.arxiv_2109_11786.weightedCoverMeanDim`, `Papers.arxiv_2109_11786.weightedMeanDim`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 144–148 and
175–188):

- Definition `` (classical mean dimension): `Papers.arxiv_2109_11786.dynCoverJoin`,
  `Papers.arxiv_2109_11786.subadditive_coverMinOrder_dynCoverJoin`,
  `Papers.arxiv_2109_11786.tendsto_coverMinOrder_dynCoverJoin_div`,
  `Papers.arxiv_2109_11786.topCoverMeanDim`,
  `Papers.arxiv_2109_11786.topCoverMeanDim_eq_ofReal_lim`,
  `Papers.arxiv_2109_11786.topMeanDim`.
- Definition `` (weighted mean dimension):
  `Papers.arxiv_2109_11786.weightedDynCover`,
  `Papers.arxiv_2109_11786.weightedCoverMeanDim`,
  `Papers.arxiv_2109_11786.weightedMeanDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ExpGrowth ENNReal
open scoped Topology NNReal ENNReal

section ClassicalMeanDimension

variable {X : Type*}

/-- Finite dynamical cover join $\bigvee_{j=0}^{n-1} T^{-j} \alpha$ of a finite collection
`α` under `T : X → X`. -/
noncomputable def dynCoverJoin (T : X → X) (α : Finset (Set X)) (n : ℕ) : Finset (Set X) :=
  Topology.finsetCoverInterFin fun j : Fin n ↦ Topology.finsetCoverPreimage (T^[j.1]) α

/-- Definitional formula for `dynCoverJoin`. -/
theorem dynCoverJoin_def (T : X → X) (α : Finset (Set X)) (n : ℕ) :
    dynCoverJoin T α n =
      Topology.finsetCoverInterFin fun j : Fin n ↦
        Topology.finsetCoverPreimage (T^[j.1]) α := rfl

/-- Membership characterization for `dynCoverJoin`. -/
@[simp, grind =]
theorem mem_dynCoverJoin_iff {T : X → X} {α : Finset (Set X)} {n : ℕ} {W : Set X} :
    W ∈ dynCoverJoin T α n ↔
      ∃ f : Fin n → Set X, (∀ j : Fin n, f j ∈ α) ∧
        (⋂ j : Fin n, (T^[j.1]) ⁻¹' (f j)) = W := by
  classical
  rw [dynCoverJoin_def, Topology.mem_finsetCoverInterFin_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hpre : ∀ j : Fin n, ∃ U ∈ α, (T^[j.1]) ⁻¹' U = g j := fun j ↦
      Topology.mem_finsetCoverPreimage_iff.mp (hg j)
    choose f hf hfg using hpre
    exact ⟨f, hf, Set.iInter_congr hfg⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun j ↦ (T^[j.1]) ⁻¹' (f j),
      fun j ↦ Topology.mem_finsetCoverPreimage_iff.mpr ⟨f j, hf j, rfl⟩, rfl⟩

/-- For continuous `T`, members of `dynCoverJoin T α n` built from open sets are open. -/
theorem isOpen_mem_dynCoverJoin [TopologicalSpace X] {T : X → X} (hT : Continuous T)
    {α : Finset (Set X)} (hα : ∀ U ∈ α, IsOpen U) {n : ℕ} {W : Set X}
    (hW : W ∈ dynCoverJoin T α n) : IsOpen W := by
  rw [dynCoverJoin_def] at hW
  exact Topology.isOpen_mem_finsetCoverInterFin
    (fun j _ hU ↦ Topology.isOpen_mem_finsetCoverPreimage (hT.iterate j.1) hα hU) hW

/-- If `α` covers `X`, then `dynCoverJoin T α n` covers `X`. -/
theorem iUnion_dynCoverJoin_eq_univ (T : X → X) {α : Finset (Set X)}
    (hα : (⋃ U ∈ α, U) = Set.univ) (n : ℕ) :
    (⋃ W ∈ dynCoverJoin T α n, W) = Set.univ := by
  rw [dynCoverJoin_def]
  exact Topology.iUnion_finsetCoverInterFin_eq_univ
    fun _ ↦ Topology.iUnion_finsetCoverPreimage_eq_univ hα

/-- At time `0`, `dynCoverJoin T α 0` equals `{Set.univ}`. -/
@[simp, grind =]
theorem dynCoverJoin_zero (T : X → X) (α : Finset (Set X)) :
    dynCoverJoin T α 0 = {Set.univ} := by
  ext W
  rw [mem_dynCoverJoin_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, hW⟩ ↦ hW.symm.trans (Set.iInter_of_empty _),
    fun hW ↦ ⟨Fin.elim0, fun j ↦ j.elim0, (Set.iInter_of_empty _).trans hW.symm⟩⟩

/-- At time `1`, `dynCoverJoin T α 1` equals `α`. -/
@[simp, grind =]
theorem dynCoverJoin_one (T : X → X) (α : Finset (Set X)) :
    dynCoverJoin T α 1 = α := by
  ext W
  rw [mem_dynCoverJoin_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have heq : (⋂ j : Fin 1, (T^[j.1]) ⁻¹' f j) = f 0 := by
      ext x
      simp [Fin.forall_fin_one]
    rw [heq]
    exact hf 0
  · intro hW
    refine ⟨fun _ ↦ W, fun _ ↦ hW, ?_⟩
    ext x
    simp

/-- Splitting `dynCoverJoin T α (m + n)` into `m` and a `T^[m]`-pullback of `n`. -/
theorem dynCoverJoin_add (T : X → X) (α : Finset (Set X)) (m n : ℕ) :
    dynCoverJoin T α (m + n) =
      Topology.finsetCoverInter (dynCoverJoin T α m)
        (Topology.finsetCoverPreimage (T^[m]) (dynCoverJoin T α n)) := by
  ext W
  simp only [mem_dynCoverJoin_iff, Topology.mem_finsetCoverInter_iff,
    Topology.mem_finsetCoverPreimage_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⋂ i : Fin m, (T^[i.1]) ⁻¹' f (Fin.castAdd n i),
      ⟨fun i ↦ f (Fin.castAdd n i), fun i ↦ hf _, rfl⟩,
      (T^[m]) ⁻¹' ⋂ k : Fin n, (T^[k.1]) ⁻¹' f (Fin.natAdd m k),
      ⟨⋂ k : Fin n, (T^[k.1]) ⁻¹' f (Fin.natAdd m k),
        ⟨fun k ↦ f (Fin.natAdd m k), fun k ↦ hf _, rfl⟩, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Fin.forall_fin_add]
    refine and_congr Iff.rfl (forall_congr' fun k ↦ ?_)
    simp [Nat.add_comm m k.1, Function.iterate_add_apply]
  · rintro ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨_, ⟨g₂, hg₂, rfl⟩, rfl⟩, rfl⟩
    refine ⟨Fin.addCases g₁ g₂, fun j ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
      · simpa using hg₁ i
      · simpa using hg₂ k
    · ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Fin.forall_fin_add,
        Fin.addCases_left, Fin.addCases_right]
      refine and_congr Iff.rfl (forall_congr' fun k ↦ ?_)
      simp [Nat.add_comm m k.1, Function.iterate_add_apply]

/-- Subadditivity of `n ↦ coverMinOrder (dynCoverJoin T α n)` on normal spaces for continuous `T`
and finite open covers `α`. -/
theorem subadditive_coverMinOrder_dynCoverJoin [TopologicalSpace X] [NormalSpace X]
    {T : X → X} (hT : Continuous T) {α : Finset (Set X)}
    (hα_open : ∀ U ∈ α, IsOpen U) (hα_cov : (⋃ U ∈ α, U) = Set.univ) :
    Subadditive fun n ↦ (Topology.coverMinOrder (dynCoverJoin T α n) : ℝ) := by
  intro m n
  dsimp only
  rw [dynCoverJoin_add]
  have hm_o : ∀ U ∈ dynCoverJoin T α m, IsOpen U :=
    fun _ hU ↦ isOpen_mem_dynCoverJoin hT hα_open hU
  have hm_c : (⋃ U ∈ dynCoverJoin T α m, U) = Set.univ :=
    iUnion_dynCoverJoin_eq_univ T hα_cov m
  have hn_o : ∀ U ∈ dynCoverJoin T α n, IsOpen U :=
    fun _ hU ↦ isOpen_mem_dynCoverJoin hT hα_open hU
  have hn_c : (⋃ U ∈ dynCoverJoin T α n, U) = Set.univ :=
    iUnion_dynCoverJoin_eq_univ T hα_cov n
  have hpre_o : ∀ V ∈ Topology.finsetCoverPreimage (T^[m]) (dynCoverJoin T α n), IsOpen V :=
    fun _ hV ↦ Topology.isOpen_mem_finsetCoverPreimage (hT.iterate m) hn_o hV
  have hpre_c :
      (⋃ V ∈ Topology.finsetCoverPreimage (T^[m]) (dynCoverJoin T α n), V) = Set.univ :=
    Topology.iUnion_finsetCoverPreimage_eq_univ hn_c
  have h1 :
      Topology.coverMinOrder (Topology.finsetCoverInter (dynCoverJoin T α m)
        (Topology.finsetCoverPreimage (T^[m]) (dynCoverJoin T α n))) ≤
        Topology.coverMinOrder (dynCoverJoin T α m) +
          Topology.coverMinOrder (Topology.finsetCoverPreimage (T^[m]) (dynCoverJoin T α n)) :=
    Topology.coverMinOrder_finsetCoverInter_le hm_o hm_c hpre_o hpre_c
  have h2 :
      Topology.coverMinOrder (Topology.finsetCoverPreimage (T^[m]) (dynCoverJoin T α n)) ≤
        Topology.coverMinOrder (dynCoverJoin T α n) :=
    Topology.coverMinOrder_finsetCoverPreimage_le (hT.iterate m) hn_o hn_c
  exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)

/-- Fekete convergence of `n ↦ coverMinOrder (dynCoverJoin T α n) / n` on normal spaces. -/
theorem tendsto_coverMinOrder_dynCoverJoin_div [TopologicalSpace X] [NormalSpace X]
    {T : X → X} (hT : Continuous T) {α : Finset (Set X)}
    (hα_open : ∀ U ∈ α, IsOpen U) (hα_cov : (⋃ U ∈ α, U) = Set.univ) :
    Tendsto (fun n : ℕ ↦ (Topology.coverMinOrder (dynCoverJoin T α n) : ℝ) / n) atTop
      (𝓝 (subadditive_coverMinOrder_dynCoverJoin hT hα_open hα_cov).lim) := by
  refine (subadditive_coverMinOrder_dynCoverJoin hT hα_open hα_cov).tendsto_lim ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Classical cover mean dimension of a finite collection `α` under `T : X → X`. -/
noncomputable def topCoverMeanDim [TopologicalSpace X] (T : X → X)
    (α : Finset (Set X)) : ℝ≥0∞ :=
  Filter.limsup
    (fun n : ℕ ↦ ENNReal.ofReal ((Topology.coverMinOrder (dynCoverJoin T α n) : ℝ) / n))
    Filter.atTop

/-- Definitional formula for `topCoverMeanDim`. -/
theorem topCoverMeanDim_def [TopologicalSpace X] (T : X → X) (α : Finset (Set X)) :
    topCoverMeanDim T α =
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal ((Topology.coverMinOrder (dynCoverJoin T α n) : ℝ) / n))
        Filter.atTop := rfl

/-- On normal spaces, `topCoverMeanDim T α` equals `ENNReal.ofReal` of the Fekete limit
of `n ↦ coverMinOrder (dynCoverJoin T α n) / n`. -/
theorem topCoverMeanDim_eq_ofReal_lim [TopologicalSpace X] [NormalSpace X]
    {T : X → X} (hT : Continuous T) {α : Finset (Set X)}
    (hα_open : ∀ U ∈ α, IsOpen U) (hα_cov : (⋃ U ∈ α, U) = Set.univ) :
    topCoverMeanDim T α =
      ENNReal.ofReal (subadditive_coverMinOrder_dynCoverJoin hT hα_open hα_cov).lim := by
  rw [topCoverMeanDim_def]
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_coverMinOrder_dynCoverJoin_div hT hα_open hα_cov)).limsup_eq

/-- Classical topological mean dimension $\mathrm{mdim}(X, T)$ in `[0, ∞]`. -/
noncomputable def topMeanDim [TopologicalSpace X] (T : X → X) : ℝ≥0∞ :=
  ⨆ (α : Finset (Set X)) (_ : ∀ U ∈ α, IsOpen U) (_ : (⋃ U ∈ α, U) = Set.univ),
    topCoverMeanDim T α

/-- Definitional formula for `topMeanDim`. -/
theorem topMeanDim_def [TopologicalSpace X] (T : X → X) :
    topMeanDim T =
      ⨆ (α : Finset (Set X)) (_ : ∀ U ∈ α, IsOpen U) (_ : (⋃ U ∈ α, U) = Set.univ),
        topCoverMeanDim T α := rfl

end ClassicalMeanDimension

section WeightedMeanDimension

variable {m : ℕ} {X : Fin (m + 1) → Type*}

/-- Weighted dynamical cover join $\bigvee_{i=0}^{m} \bigvee_{j=0}^{h_i(n)-1}
T_0^{-j} \tau_i^{-1} \alpha_i$ at time `n` for tower weights `a`. -/
noncomputable def weightedDynCover (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (α : ∀ i : Fin (m + 1), Finset (Set (X i))) (n : ℕ) : Finset (Set (X 0)) :=
  Topology.finsetCoverInterFin fun i : Fin (m + 1) ↦
    dynCoverJoin (T 0) (Topology.finsetCoverPreimage (towerProj π i) (α i))
      (weightedHorizon a i n)

/-- Definitional formula for `weightedDynCover`. -/
theorem weightedDynCover_def (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (α : ∀ i : Fin (m + 1), Finset (Set (X i))) (n : ℕ) :
    weightedDynCover T π a α n =
      Topology.finsetCoverInterFin fun i : Fin (m + 1) ↦
        dynCoverJoin (T 0) (Topology.finsetCoverPreimage (towerProj π i) (α i))
          (weightedHorizon a i n) := rfl

/-- Membership characterization for `weightedDynCover`. -/
@[simp, grind =]
theorem mem_weightedDynCover_iff {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} {a : Fin (m + 1) → ℝ}
    {α : ∀ i : Fin (m + 1), Finset (Set (X i))} {n : ℕ} {W : Set (X 0)} :
    W ∈ weightedDynCover T π a α n ↔
      ∃ f : ∀ i : Fin (m + 1), Fin (weightedHorizon a i n) → Set (X i),
        (∀ i j, f i j ∈ α i) ∧
        (⋂ (i : Fin (m + 1)) (j : Fin (weightedHorizon a i n)),
          ((T 0)^[j.1]) ⁻¹' ((towerProj π i) ⁻¹' (f i j))) = W := by
  classical
  rw [weightedDynCover_def, Topology.mem_finsetCoverInterFin_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hlevel : ∀ i : Fin (m + 1), ∃ h : Fin (weightedHorizon a i n) → Set (X 0),
        (∀ j, h j ∈ Topology.finsetCoverPreimage (towerProj π i) (α i)) ∧
        (⋂ j : Fin (weightedHorizon a i n), ((T 0)^[j.1]) ⁻¹' (h j)) = g i := fun i ↦
      mem_dynCoverJoin_iff.mp (hg i)
    choose h hh hgi using hlevel
    have hpre : ∀ i : Fin (m + 1), ∀ j : Fin (weightedHorizon a i n),
        ∃ U ∈ α i, towerProj π i ⁻¹' U = h i j := fun i j ↦
      Topology.mem_finsetCoverPreimage_iff.mp (hh i j)
    choose f hf hfh using hpre
    refine ⟨f, hf, ?_⟩
    refine Set.iInter_congr fun i ↦ ?_
    calc (⋂ j : Fin (weightedHorizon a i n), ((T 0)^[j.1]) ⁻¹' (towerProj π i ⁻¹' f i j))
        = ⋂ j : Fin (weightedHorizon a i n), ((T 0)^[j.1]) ⁻¹' (h i j) := by
          refine Set.iInter_congr fun j ↦ ?_; rw [hfh i j]
      _ = g i := hgi i
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i ↦ ⋂ j : Fin (weightedHorizon a i n),
        ((T 0)^[j.1]) ⁻¹' (towerProj π i ⁻¹' f i j),
      fun i ↦ mem_dynCoverJoin_iff.mpr ⟨fun j ↦ towerProj π i ⁻¹' f i j,
        fun j ↦ Topology.mem_finsetCoverPreimage_iff.mpr ⟨f i j, hf i j, rfl⟩, rfl⟩, rfl⟩

/-- Members of `weightedDynCover` built from open covers under continuous `T 0` and
`π i` are open in `X 0`. -/
theorem isOpen_mem_weightedDynCover [∀ i, TopologicalSpace (X i)]
    {T : ∀ i : Fin (m + 1), X i → X i} (hT₀ : Continuous (T 0))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) {α : ∀ i : Fin (m + 1), Finset (Set (X i))}
    (hα : ∀ i, ∀ U ∈ α i, IsOpen U) {n : ℕ} {W : Set (X 0)}
    (hW : W ∈ weightedDynCover T π a α n) : IsOpen W := by
  rw [weightedDynCover_def] at hW
  refine Topology.isOpen_mem_finsetCoverInterFin (fun i _ hU ↦ ?_) hW
  refine isOpen_mem_dynCoverJoin hT₀ (fun _ hV ↦ ?_) hU
  exact Topology.isOpen_mem_finsetCoverPreimage (continuous_towerProj hπ i) (hα i) hV

/-- If each `α i` covers `X i`, then `weightedDynCover T π a α n` covers `X 0`. -/
theorem iUnion_weightedDynCover_eq_univ (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    {α : ∀ i : Fin (m + 1), Finset (Set (X i))}
    (hα : ∀ i, (⋃ U ∈ α i, U) = Set.univ) (n : ℕ) :
    (⋃ W ∈ weightedDynCover T π a α n, W) = Set.univ := by
  rw [weightedDynCover_def]
  exact Topology.iUnion_finsetCoverInterFin_eq_univ fun i ↦
    iUnion_dynCoverJoin_eq_univ (T 0) (Topology.iUnion_finsetCoverPreimage_eq_univ (hα i)) _

/-- Time refinement monotonicity: for `n₁ ≤ n₂`, every set in `weightedDynCover T π a α n₂` is
contained in some set of `weightedDynCover T π a α n₁`. -/
theorem weightedDynCover_mono_time (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (α : ∀ i : Fin (m + 1), Finset (Set (X i))) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    ∀ W ∈ weightedDynCover T π a α n₂, ∃ U ∈ weightedDynCover T π a α n₁, W ⊆ U := by
  intro W hW
  obtain ⟨f, hf, rfl⟩ := mem_weightedDynCover_iff.mp hW
  let f' : ∀ i : Fin (m + 1), Fin (weightedHorizon a i n₁) → Set (X i) := fun i j ↦
    f i (Fin.castLE (weightedHorizon_mono_time a i hn) j)
  refine ⟨⋂ (i : Fin (m + 1)) (j : Fin (weightedHorizon a i n₁)),
      ((T 0)^[j.1]) ⁻¹' (towerProj π i ⁻¹' f' i j),
    mem_weightedDynCover_iff.mpr ⟨f', fun i j ↦ hf i _, rfl⟩, fun x hx ↦ ?_⟩
  simp only [Set.mem_iInter, Set.mem_preimage] at hx ⊢
  intro i j
  exact hx i (Fin.castLE (weightedHorizon_mono_time a i hn) j)

/-- Weighted cover mean dimension of a tuple of finite collections `α` in `[0, ∞]`. -/
noncomputable def weightedCoverMeanDim [∀ i, TopologicalSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (α : ∀ i : Fin (m + 1), Finset (Set (X i))) : ℝ≥0∞ :=
  Filter.limsup
    (fun n : ℕ ↦
      ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α n) : ℝ) / n))
    Filter.atTop

/-- Definitional formula for `weightedCoverMeanDim`. -/
theorem weightedCoverMeanDim_def [∀ i, TopologicalSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (α : ∀ i : Fin (m + 1), Finset (Set (X i))) :
    weightedCoverMeanDim T π a α =
      Filter.limsup
        (fun n : ℕ ↦
          ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α n) : ℝ) / n))
        Filter.atTop := rfl

/-- Weighted topological mean dimension $\mathrm{mdim}^{\mathbf{a}}(X_1, T_1)$ in `[0, ∞]`. -/
noncomputable def weightedMeanDim [∀ i, TopologicalSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
  ⨆ (α : ∀ i, Finset (Set (X i))) (_ : ∀ i, ∀ U ∈ α i, IsOpen U)
    (_ : ∀ i, (⋃ U ∈ α i, U) = Set.univ), weightedCoverMeanDim T π a α

/-- Definitional formula for `weightedMeanDim`. -/
theorem weightedMeanDim_def [∀ i, TopologicalSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) :
    weightedMeanDim T π a =
      ⨆ (α : ∀ i, Finset (Set (X i))) (_ : ∀ i, ∀ U ∈ α i, IsOpen U)
        (_ : ∀ i, (⋃ U ∈ α i, U) = Set.univ), weightedCoverMeanDim T π a α := rfl

end WeightedMeanDimension

end Papers.arxiv_2109_11786
