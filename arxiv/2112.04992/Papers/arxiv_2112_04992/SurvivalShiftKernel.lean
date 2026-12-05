module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2112_04992.MarkedConfig
public import Papers.arxiv_2112_04992.PotentialCharacteristics

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Measurable Particle Indexing and Survival-Shift Markov Kernel

Formalization of the Borel measurability criterion on `MarkedConfig V σ`, Borel-measurable
particle enumeration in compact exhaustion shells, the survival-shift Markov kernel
$\delta_{\hat{\gamma}}^t$, and the Laplace-product evaluation identity
$\delta_{\hat{\gamma}}^t(F^\psi) = F^{\psi_t}(\hat{\gamma})$.

## Main declarations

- **Measurability criterion**: `Papers.arxiv_2112_04992.measurable_markedConfig_iff`.
- **Shell particle enumeration**: `Papers.arxiv_2112_04992.shellSet`,
  `Papers.arxiv_2112_04992.shellCard`, `Papers.arxiv_2112_04992.measurable_shellCard`,
  `Papers.arxiv_2112_04992.shellParticles`, `Papers.arxiv_2112_04992.shellCountLe`,
  `Papers.arxiv_2112_04992.measurable_shellCountLe`, `Papers.arxiv_2112_04992.kthParticle`,
  `Papers.arxiv_2112_04992.measurable_kthParticle`,
  `Papers.arxiv_2112_04992.sum_kthParticle_eq`, `Papers.arxiv_2112_04992.prod_kthParticle_eq`,
  `Papers.arxiv_2112_04992.kthParticle_isSome`.
- **Survival-shift kernel**: `Papers.arxiv_2112_04992.unitUniformMeasure`,
  `Papers.arxiv_2112_04992.survivalSampleMeasure`,
  `Papers.arxiv_2112_04992.survivalShiftSample`,
  `Papers.arxiv_2112_04992.markedSum_survivalShiftSample`,
  `Papers.arxiv_2112_04992.measurable_survivalShiftSample`,
  `Papers.arxiv_2112_04992.survivalShiftKernel`,
  `Papers.arxiv_2112_04992.survivalShiftKernel_zero`,
  `Papers.arxiv_2112_04992.integral_exp_neg_markedSum_survivalShiftKernel`,
  `Papers.arxiv_2112_04992.integral_exp_neg_markedSum_evolvedPotential_survivalShiftKernel`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 4.1 lines 1742–1815):
- `\label{Q7}`, `\label{Q8}`: `survivalShiftKernel`, `survivalShiftKernel_zero`,
  `integral_exp_neg_markedSum_survivalShiftKernel`,
  `integral_exp_neg_markedSum_evolvedPotential_survivalShiftKernel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

section MeasurabilityCriterion

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable {V : SpatialTestFamily X} {σ : AgeExponentSeq}

private def markedEvalMap (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    MarkedConfig V σ → (ℕ+ × ℕ+ × ℕ+ → ℝ) :=
  fun γ p ↦ markedSum γ (compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2)

private lemma continuous_markedEvalMap (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Continuous (markedEvalMap V σ) := by
  refine continuous_pi fun p ↦ continuous_markedSum_compactAge V σ ?_
    (V.hasCompactSupport_seq p.1) fun x hx _ ↦ by
      rw [compoundTestG_def,
        show V p.1 x = 0 from by_contra fun hne ↦ hx (subset_tsupport (V p.1) hne), zero_mul]
  simp_rw [compoundTestG_def]
  exact ((V.continuous_seq p.1).comp continuous_fst).mul
    ((isContAgeDiff_markTestW σ p.2.1 p.2.2).continuous.comp continuous_snd)

private lemma injective_markedEvalMap (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Injective (markedEvalMap V σ) := by
  intro γ₁ γ₂ h
  refine eq_of_dist_eq_zero ?_
  rw [markedConfig_dist_def, markedConfigDist_def]
  have hpart0 : ∀ p : ℕ+ × ℕ+ × ℕ+, markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ₁ γ₂ = 0 :=
    fun p ↦ by
      have hp : markedEvalMap V σ γ₁ p = markedEvalMap V σ γ₂ p := congrFun h p
      dsimp only [markedEvalMap] at hp
      rw [markedConfigDistPart_def, hp, sub_self, abs_zero]
  simp [hpart0]

/-- Criterion for Borel measurability into `MarkedConfig V σ`: a map is Borel measurable if and
only if its composition with every elementary test pairing `compoundTestG` is Borel measurable. -/
theorem measurable_markedConfig_iff {α : Type*} [MeasurableSpace α] {f : α → MarkedConfig V σ} :
    Measurable f ↔
      ∀ s k n : ℕ+, Measurable fun a ↦
        markedSum (f a) (compoundTestG V.toSpatialTestSeq σ s k n) := by
  have hemb : MeasurableEmbedding (markedEvalMap V σ) :=
    (continuous_markedEvalMap V σ).measurableEmbedding (injective_markedEvalMap V σ)
  constructor
  · intro hf s k n
    exact (measurable_pi_apply (s, k, n)).comp (hemb.measurable.comp hf)
  · intro h
    refine hemb.measurable_comp_iff.mp ?_
    exact measurable_pi_iff.mpr fun ⟨s, k, n⟩ ↦ h s k n

end MeasurabilityCriterion

/-- Canonical disjoint measurable shell `E n \ ⋃ k < n, E k` covering `X`. -/
def shellSet (X : Type*) [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    (n : ℕ) : Set X :=
  disjointed (CompactExhaustion.choice X) n

private noncomputable def particleRealEmb (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] : (X × ℝ≥0) → ℝ :=
  embeddingReal (X × ℝ≥0)

private lemma measurableEmbedding_particleRealEmb (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    MeasurableEmbedding (particleRealEmb X) :=
  measurableEmbedding_embeddingReal (X × ℝ≥0)

private noncomputable def particleRealInv (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (r : ℝ) : Option (X × ℝ≥0) := by
  classical
  exact if hr : r ∈ Set.range (particleRealEmb X) then
    some ((measurableEmbedding_particleRealEmb X).equivRange.symm ⟨r, hr⟩)
  else none

private lemma particleRealInv_apply_emb {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : X × ℝ≥0) :
    particleRealInv X (particleRealEmb X p) = some p := by
  classical
  simp only [particleRealInv, Set.mem_range_self p, ↓reduceDIte]
  congr 1
  exact (measurableEmbedding_particleRealEmb X).equivRange_symm_apply_mk p

section ShellEnumeration

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Definitional unfolding of `shellSet`. -/
theorem shellSet_def (n : ℕ) :
    shellSet X n = disjointed (CompactExhaustion.choice X) n := by rfl

omit [MeasurableSpace X] [BorelSpace X] in
/-- Every shell `shellSet X n` is contained in the `n`-th compact exhaustion set. -/
theorem shellSet_subset (n : ℕ) : shellSet X n ⊆ CompactExhaustion.choice X n :=
  disjointed_subset _ n

omit [MeasurableSpace X] [BorelSpace X] in
/-- Distinct shells are disjoint. -/
theorem disjoint_shellSet {m n : ℕ} (hmn : m ≠ n) : Disjoint (shellSet X m) (shellSet X n) :=
  disjoint_disjointed _ hmn

omit [MeasurableSpace X] [BorelSpace X] in
/-- The shells `shellSet X n` cover `X`. -/
theorem iUnion_shellSet : ⋃ n : ℕ, shellSet X n = Set.univ := by
  rw [← CompactExhaustion.iUnion_eq (CompactExhaustion.choice X)]
  exact iUnion_disjointed

omit [MeasurableSpace X] [BorelSpace X] in
/-- The union of the first `N + 1` shells equals `CompactExhaustion.choice X N`. -/
theorem biUnion_range_shellSet (N : ℕ) :
    (⋃ n ∈ Finset.range (N + 1), shellSet X n) = CompactExhaustion.choice X N := by
  have hmono : Monotone (CompactExhaustion.choice X) := fun _ _ h ↦
    (CompactExhaustion.choice X).subset h
  induction N with
  | zero =>
    simp [shellSet_def, disjointed_zero]
  | succ N ih =>
    have hsplit : (⋃ n ∈ Finset.range (N + 1 + 1), shellSet X n) =
        shellSet X (N + 1) ∪ ⋃ n ∈ Finset.range (N + 1), shellSet X n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
      refine ⟨fun ⟨n, hn, hx⟩ ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact Or.inr ⟨n, hlt, hx⟩
        · exact Or.inl hx
      · rintro (hx | ⟨n, hn, hx⟩)
        · exact ⟨N + 1, Nat.lt_succ_self _, hx⟩
        · exact ⟨n, Nat.lt_succ_of_lt hn, hx⟩
    rw [hsplit, ih, shellSet_def]
    exact hmono.disjointed_succ_sup N

/-- Every shell `shellSet X n` is Borel measurable. -/
theorem measurableSet_shellSet (n : ℕ) : MeasurableSet (shellSet X n) := by
  rw [shellSet_def]
  exact MeasurableSet.disjointed
    (fun k ↦ ((CompactExhaustion.choice X).isCompact k).isClosed.measurableSet) n

omit [MeasurableSpace X] [BorelSpace X] in
/-- Every point `x : X` belongs to a unique shell `shellSet X n`. -/
theorem exists_unique_shellSet (x : X) : ∃! n : ℕ, x ∈ shellSet X n := by
  have hx : x ∈ ⋃ n, shellSet X n := by rw [iUnion_shellSet]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  by_contra hne
  exact (disjoint_shellSet hne).notMem_of_mem_left hm hn

/-- Number of particles of `γ` (counted with age multiplicity) lying in `shellSet X n`. -/
def shellCard (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) : ℕ :=
  ∑ x ∈ (γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset,
    (shellSet X n).indicator (fun y ↦ (γ.marks y).ages.card) x

omit [MeasurableSpace X] [BorelSpace X] in
/-- Definitional unfolding of `shellCard`. -/
theorem shellCard_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) :
    shellCard V σ n γ =
      ∑ x ∈ (γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset,
        (shellSet X n).indicator (fun y ↦ (γ.marks y).ages.card) x := by rfl

private lemma measurable_nat_of_real {α : Type*} [MeasurableSpace α] {f : α → ℕ}
    (hf : Measurable fun a ↦ (f a : ℝ)) : Measurable f :=
  measurable_to_countable' fun k ↦ by
    have heq : f ⁻¹' {k} = (fun a ↦ (f a : ℝ)) ⁻¹' {(k : ℝ)} := by
      ext a; simp [Nat.cast_inj]
    rw [heq]
    exact hf (measurableSet_singleton (k : ℝ))

omit [MeasurableSpace X] [BorelSpace X] in
private lemma shellCard_cast_eq_markedSum (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) :
    (shellCard V σ n γ : ℝ) =
      markedSum γ (fun x _ ↦ (shellSet X n).indicator (fun _ ↦ (1 : ℝ)) x) := by
  classical
  let K := CompactExhaustion.choice X n
  have hK : IsCompact K := (CompactExhaustion.choice X).isCompact n
  rw [markedSum_eq_sum_of_support_subset_compact γ hK (fun x hx _ ↦
    Set.indicator_of_notMem (fun h ↦ hx (shellSet_subset n h)) _), shellCard_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxn : x ∈ shellSet X n
  · simp [hxn]
  · simp [hxn]

/-- Borel measurability of `shellCard V σ n`. -/
@[fun_prop] theorem measurable_shellCard (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (n : ℕ) : Measurable (shellCard V σ n) := by
  let K := CompactExhaustion.choice X n
  have hK : IsCompact K := (CompactExhaustion.choice X).isCompact n
  let g : X → ℝ≥0 → ℝ := fun x _ ↦ (shellSet X n).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_meas : Measurable (uncurry g) :=
    (measurable_const.indicator (measurableSet_shellSet n)).comp measurable_fst
  have hreal : Measurable fun γ : MarkedConfig V σ ↦ (shellCard V σ n γ : ℝ) := by
    simp_rw [shellCard_cast_eq_markedSum]
    exact measurable_markedSum V σ hg_meas hK fun x hx _ ↦
      Set.indicator_of_notMem (fun h ↦ hx (shellSet_subset n h)) _
  exact measurable_nat_of_real hreal

/-- Multiset of all particles `(x, α)` of `γ` lying in `shellSet X n`. -/
def shellParticles (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) : Multiset (X × ℝ≥0) := by
  classical
  exact ((γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset.val.filter
    (· ∈ shellSet X n)).bind fun x ↦ (γ.marks x).ages.map fun α ↦ (x, α)

private lemma multiset_map_filter_sum {ι M : Type*} [AddCommMonoid M] (s : Multiset ι)
    (P : ι → Prop) [DecidablePred P] (f : ι → M) :
    ((s.filter P).map f).sum = (s.map fun x ↦ if P x then f x else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => by_cases ha : P a <;> simp [ha, ih]

private lemma multiset_map_filter_prod {ι : Type*} (s : Multiset ι) (P : ι → Prop)
    [DecidablePred P] (f : ι → ℝ) :
    ((s.filter P).map f).prod = (s.map fun x ↦ if P x then f x else 1).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => by_cases ha : P a <;> simp [ha, ih]

omit [MeasurableSpace X] [BorelSpace X] in
@[simp] theorem card_shellParticles (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) : (shellParticles V σ n γ).card = shellCard V σ n γ := by
  classical
  rw [shellParticles, Multiset.card_bind, shellCard_def]
  simp only [Function.comp_def, Multiset.card_map]
  rw [multiset_map_filter_sum, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxn : x ∈ shellSet X n <;> simp [hxn]

omit [MeasurableSpace X] [BorelSpace X] in
theorem mem_shellParticles {V : SpatialTestFamily X} {σ : AgeExponentSeq} {n : ℕ}
    {γ : MarkedConfig V σ} {p : X × ℝ≥0} :
    p ∈ shellParticles V σ n γ ↔ p.1 ∈ shellSet X n ∧ p.2 ∈ (γ.marks p.1).ages := by
  classical
  rw [shellParticles, Multiset.mem_bind]
  constructor
  · rintro ⟨x, hx, hp⟩
    rw [Multiset.mem_filter, Finset.mem_val, Set.Finite.mem_toFinset] at hx
    rcases Multiset.mem_map.mp hp with ⟨α, hα, rfl⟩
    exact ⟨hx.2, hα⟩
  · rintro ⟨hx, hα⟩
    have hne : γ.marks p.1 ≠ ∅ := fun h0 ↦ by simp [h0] at hα
    refine ⟨p.1, ?_, Multiset.mem_map.mpr ⟨p.2, hα, rfl⟩⟩
    rw [Multiset.mem_filter, Finset.mem_val, Set.Finite.mem_toFinset]
    exact ⟨⟨shellSet_subset n hx, hne⟩, hx⟩

/-- Number of particles of `γ` in `shellSet X n` whose Borel real code is at most `r`. -/
def shellCountLe (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ) (r : ℝ)
    (γ : MarkedConfig V σ) : ℕ :=
  ((shellParticles V σ n γ).filter fun p ↦ particleRealEmb X p ≤ r).card

private lemma shellCountLe_cast_eq_markedSum (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (n : ℕ) (r : ℝ) (γ : MarkedConfig V σ) :
    (shellCountLe V σ n r γ : ℝ) =
      markedSum γ (fun x α ↦
        ({p : X × ℝ≥0 | p.1 ∈ shellSet X n ∧ particleRealEmb X p ≤ r}).indicator
          (fun _ ↦ (1 : ℝ)) (x, α)) := by
  classical
  let K := CompactExhaustion.choice X n
  have hK : IsCompact K := (CompactExhaustion.choice X).isCompact n
  rw [markedSum_eq_sum_of_support_subset_compact γ hK (fun x hx α ↦
    Set.indicator_of_notMem (by intro h; exact hx (shellSet_subset n h.1)) _)]
  rw [shellCountLe, shellParticles]
  have hcard : ∀ s : Multiset (X × ℝ≥0),
      ((s.filter fun p ↦ particleRealEmb X p ≤ r).card : ℝ) =
        (s.map fun p ↦ if particleRealEmb X p ≤ r then (1 : ℝ) else 0).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih => by_cases ha : particleRealEmb X a ≤ r <;> simp [ha, ih, add_comm]
  rw [hcard, Multiset.map_bind, Multiset.sum_bind, multiset_map_filter_sum,
    ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxn : x ∈ shellSet X n
  · simp only [hxn, ↓reduceIte, Multiset.map_map, Function.comp_def]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ ?_)
    by_cases hr : particleRealEmb X (x, α) ≤ r
    · simp [hr, hxn]
    · simp [hr]
  · simp only [hxn, ↓reduceIte]
    rw [Multiset.map_congr rfl (fun α _ ↦ Set.indicator_of_notMem (by intro h; exact hxn h.1) _)]
    simp

/-- Borel measurability of `shellCountLe V σ n r`. -/
@[fun_prop] theorem measurable_shellCountLe (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (n : ℕ) (r : ℝ) : Measurable (shellCountLe V σ n r) := by
  let K := CompactExhaustion.choice X n
  have hK : IsCompact K := (CompactExhaustion.choice X).isCompact n
  let S : Set (X × ℝ≥0) := {p : X × ℝ≥0 | p.1 ∈ shellSet X n ∧ particleRealEmb X p ≤ r}
  let g : X → ℝ≥0 → ℝ := fun x α ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, α)
  have hset : MeasurableSet S :=
    ((measurableSet_shellSet n).preimage measurable_fst).inter
      (measurableSet_le (measurableEmbedding_particleRealEmb X).measurable
        measurable_const)
  have hg_meas : Measurable (uncurry g) := by
    change Measurable fun p : X × ℝ≥0 ↦ S.indicator (fun _ ↦ (1 : ℝ)) p
    exact measurable_const.indicator hset
  have hreal : Measurable fun γ : MarkedConfig V σ ↦ (shellCountLe V σ n r γ : ℝ) := by
    simp_rw [shellCountLe_cast_eq_markedSum]
    exact measurable_markedSum V σ hg_meas hK fun x hx α ↦
      Set.indicator_of_notMem (by intro h; exact hx (shellSet_subset n h.1)) _
  exact measurable_nat_of_real hreal

private noncomputable def shellCodes (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) : Multiset ℝ :=
  (shellParticles V σ n γ).map (particleRealEmb X)

/-- Borel-measurable enumeration of the particles `(x, α)` of `γ` in `shellSet X n`. -/
def kthParticle (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n k : ℕ)
    (γ : MarkedConfig V σ) : Option (X × ℝ≥0) :=
  ((shellCodes V σ n γ).sort (· ≤ ·))[k]?.bind (particleRealInv X)

private lemma length_sort_shellCodes (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) :
    ((shellCodes V σ n γ).sort (· ≤ ·)).length = shellCard V σ n γ := by
  rw [Multiset.length_sort, shellCodes, Multiset.card_map, card_shellParticles]

/-- `kthParticle V σ n k γ` is `some _` if and only if `k < shellCard V σ n γ`. -/
theorem kthParticle_isSome (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n k : ℕ)
    (γ : MarkedConfig V σ) :
    (kthParticle V σ n k γ).isSome ↔ k < shellCard V σ n γ := by
  rw [kthParticle, ← length_sort_shellCodes V σ n γ]
  set l := (shellCodes V σ n γ).sort (· ≤ ·)
  by_cases hk : k < l.length
  · have hmem : l[k] ∈ shellCodes V σ n γ := by
      rw [← Multiset.mem_sort (· ≤ ·)]
      exact List.getElem_mem hk
    rcases Multiset.mem_map.mp hmem with ⟨p, _, hp⟩
    rw [List.getElem?_eq_getElem hk, Option.bind_some, ← hp, particleRealInv_apply_emb]
    simp [hk]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    simp [hk]

/-- `kthParticle V σ n k γ = none` if and only if `shellCard V σ n γ ≤ k`. -/
theorem kthParticle_eq_none_iff (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n k : ℕ)
    (γ : MarkedConfig V σ) :
    kthParticle V σ n k γ = none ↔ shellCard V σ n γ ≤ k := by
  rw [← Option.not_isSome_iff_eq_none, kthParticle_isSome, not_lt]

private lemma getElem?_le_iff_countP {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) (k : ℕ) (r : ℝ) :
    (∃ a, l[k]? = some a ∧ a ≤ r) ↔ k + 1 ≤ l.countP (fun x ↦ decide (x ≤ r)) := by
  constructor
  · rintro ⟨a, ha, har⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    have hsub : (l.take (k + 1)).countP (fun x ↦ decide (x ≤ r)) ≤
        l.countP (fun x ↦ decide (x ≤ r)) :=
      (List.take_sublist _ _).countP_le
    have htake : (l.take (k + 1)).countP (fun x ↦ decide (x ≤ r)) = k + 1 := by
      rw [List.countP_eq_length.mpr, List.length_take, Nat.min_eq_left hk]
      intro x hx
      rw [List.mem_take_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      simp only [decide_eq_true_eq]
      have hik : i ≤ k := Nat.lt_succ_iff.mp (lt_of_lt_of_le hi (Nat.min_le_left _ _))
      rcases eq_or_lt_of_le hik with rfl | hlt
      · exact har
      · exact ((List.pairwise_iff_getElem.mp hl) i k (lt_trans hlt hk) hk hlt).trans har
    exact htake ▸ hsub
  · intro hcnt
    have hk : k < l.length := by
      have := List.countP_le_length (p := fun x ↦ decide (x ≤ r)) (l := l)
      omega
    refine ⟨l[k], List.getElem?_eq_getElem hk, ?_⟩
    by_contra hlt
    have hrk : r < l[k] := lt_of_not_ge hlt
    have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    have hdrop : (l.drop k).countP (fun x ↦ decide (x ≤ r)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rw [List.mem_drop_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      simp only [decide_eq_true_eq, not_le]
      rcases eq_or_lt_of_le (Nat.le_add_right k j) with h_eq | h_lt
      · simpa [← h_eq] using hrk
      · exact lt_of_lt_of_le hrk
          ((List.pairwise_iff_getElem.mp hl) k (k + j) hk (by omega) h_lt)
    have htake : (l.take k).countP (fun x ↦ decide (x ≤ r)) ≤ k :=
      (List.countP_le_length).trans (List.length_take_le k l)
    rw [hsplit, List.countP_append, hdrop, add_zero] at hcnt
    omega

private lemma shellCountLe_eq_countP (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (r : ℝ) (γ : MarkedConfig V σ) :
    shellCountLe V σ n r γ =
      ((shellCodes V σ n γ).sort (· ≤ ·)).countP (fun x ↦ decide (x ≤ r)) := by
  rw [shellCountLe, shellCodes]
  set s := shellParticles V σ n γ
  have h1 : (s.filter fun p ↦ particleRealEmb X p ≤ r).card =
      ((s.map (particleRealEmb X)).filter fun x ↦ x ≤ r).card := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  have hcoe : (↑((s.map (particleRealEmb X)).sort (· ≤ ·)) : Multiset ℝ) =
      s.map (particleRealEmb X) := Multiset.sort_eq _ _
  rw [h1, ← hcoe, Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter]
  congr 1; ext x; simp

private noncomputable def kthCodeReal (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n k : ℕ)
    (γ : MarkedConfig V σ) : ℝ :=
  (((shellCodes V σ n γ).sort (· ≤ ·))[k]?).getD 0

private lemma measurable_kthCodeReal (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n k : ℕ) :
    Measurable (kthCodeReal V σ n k) := by
  refine measurable_of_Iic fun r ↦ ?_
  have hset_ge : ∀ γ : MarkedConfig V σ,
      kthCodeReal V σ n k γ ≤ r ↔
        k + 1 ≤ shellCountLe V σ n r γ ∨ (0 ≤ r ∧ shellCard V σ n γ ≤ k) := fun γ ↦ by
    set l := (shellCodes V σ n γ).sort (· ≤ ·)
    have hl : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hlen : l.length = shellCard V σ n γ := length_sort_shellCodes V σ n γ
    rw [shellCountLe_eq_countP, ← getElem?_le_iff_countP hl k r]
    by_cases hk : k < shellCard V σ n γ
    · have hk' : k < l.length := hlen ▸ hk
      have hget : ((shellCodes V σ n γ).sort (· ≤ ·))[k]? = some l[k] :=
        List.getElem?_eq_getElem hk'
      dsimp only [kthCodeReal]
      rw [hget, Option.getD_some]
      constructor
      · intro h; exact Or.inl ⟨l[k], rfl, h⟩
      · rintro (⟨a, ha, har⟩ | ⟨_, hle⟩)
        · exact Option.some.inj ha ▸ har
        · exact absurd hk (not_lt.mpr hle)
    · have hle : shellCard V σ n γ ≤ k := Nat.le_of_not_lt hk
      have hnone : ((shellCodes V σ n γ).sort (· ≤ ·))[k]? = none :=
        List.getElem?_eq_none (hlen ▸ hle)
      dsimp only [kthCodeReal]
      rw [hnone, Option.getD_none]
      constructor
      · intro h; exact Or.inr ⟨h, hle⟩
      · rintro (⟨a, ha, _⟩ | ⟨h, _⟩)
        · cases ha
        · exact h
  rw [show kthCodeReal V σ n k ⁻¹' Set.Iic r =
      {γ | k + 1 ≤ shellCountLe V σ n r γ} ∪
        {γ | 0 ≤ r ∧ shellCard V σ n γ ≤ k} from Set.ext hset_ge]
  refine (measurableSet_le measurable_const (measurable_shellCountLe V σ n r)).union ?_
  by_cases hr : 0 ≤ r
  · simpa [hr] using measurableSet_le (measurable_shellCard V σ n) measurable_const
  · simp [hr]

/-- Joint measurability of any measurable elimination of `kthParticle V σ n k`. -/
theorem measurable_kthParticle_elim_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {b₀ : α → β} (hb : Measurable b₀) {f : α → X × ℝ≥0 → β} (hf : Measurable (uncurry f))
    {g : α → MarkedConfig V σ} (hg : Measurable g) (n k : ℕ) :
    Measurable fun a ↦ (kthParticle V σ n k (g a)).elim (b₀ a) (f a) := by
  by_cases hX : Nonempty X
  · let s : Set ℝ := Set.range (particleRealEmb X)
    have hs : MeasurableSet s := (measurableEmbedding_particleRealEmb X).measurableSet_range
    have hne : s.Nonempty := ⟨particleRealEmb X (Classical.arbitrary X, 0), Set.mem_range_self _⟩
    obtain ⟨proj, hproj_meas, hproj_id⟩ := hs.exists_measurable_proj hne
    let e := (measurableEmbedding_particleRealEmb X).equivRange
    have hmeas_ite : Measurable fun a ↦
        if k < shellCard V σ n (g a) then
          f a (e.symm (proj (kthCodeReal V σ n k (g a))))
        else b₀ a :=
      Measurable.ite (measurableSet_lt measurable_const ((measurable_shellCard V σ n).comp hg))
        (hf.comp (measurable_id.prodMk
          (e.symm.measurable.comp (hproj_meas.comp ((measurable_kthCodeReal V σ n k).comp hg)))))
        hb
    have heq : (fun a ↦ (kthParticle V σ n k (g a)).elim (b₀ a) (f a)) =
        fun a ↦ if k < shellCard V σ n (g a) then
          f a (e.symm (proj (kthCodeReal V σ n k (g a))))
        else b₀ a := funext fun a ↦ by
      by_cases hk : k < shellCard V σ n (g a)
      · have hk' : k < ((shellCodes V σ n (g a)).sort (· ≤ ·)).length :=
          (length_sort_shellCodes V σ n (g a)).symm ▸ hk
        set l := (shellCodes V σ n (g a)).sort (· ≤ ·)
        have hmem : l[k] ∈ shellCodes V σ n (g a) := by
          rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem hk'
        rcases Multiset.mem_map.mp hmem with ⟨p, _, hp⟩
        have hcode : kthCodeReal V σ n k (g a) = l[k] := by
          dsimp only [kthCodeReal]
          rw [show (shellCodes V σ n (g a)).sort (· ≤ ·) = l from rfl,
            List.getElem?_eq_getElem hk', Option.getD_some]
        have hpart : kthParticle V σ n k (g a) = some p := by
          rw [kthParticle, List.getElem?_eq_getElem hk', Option.bind_some, ← hp,
            particleRealInv_apply_emb]
        have hproj :
            proj (kthCodeReal V σ n k (g a)) = ⟨particleRealEmb X p, Set.mem_range_self p⟩ := by
          rw [hcode, ← hp]
          exact hproj_id ⟨particleRealEmb X p, Set.mem_range_self p⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hpart, Option.elim_some, hproj]
        congr 1
        exact ((measurableEmbedding_particleRealEmb X).equivRange_symm_apply_mk p).symm
      · have hnone : kthParticle V σ n k (g a) = none :=
          (kthParticle_eq_none_iff V σ n k (g a)).mpr (Nat.le_of_not_lt hk)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), hnone, Option.elim_none]
    rwa [heq]
  · have h_empty : IsEmpty X := not_nonempty_iff.mp hX
    have hzero : ∀ γ : MarkedConfig V σ, shellCard V σ n γ = 0 := fun γ ↦ by
      rw [shellCard_def, Finset.sum_eq_zero]
      intro x; exact IsEmpty.elim h_empty x
    have heq : (fun a ↦ (kthParticle V σ n k (g a)).elim (b₀ a) (f a)) = b₀ := funext fun a ↦ by
      have hnone : kthParticle V σ n k (g a) = none :=
        (kthParticle_eq_none_iff V σ n k (g a)).mpr (by rw [hzero]; exact Nat.zero_le k)
      rw [hnone, Option.elim_none]
    rwa [heq]

/-- Borel measurability of any measurable elimination of `kthParticle V σ n k`. -/
theorem measurable_kthParticle_elim {β : Type*} [MeasurableSpace β] (b₀ : β)
    {f : X × ℝ≥0 → β} (hf : Measurable f) (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (n k : ℕ) :
    Measurable fun γ : MarkedConfig V σ ↦ (kthParticle V σ n k γ).elim b₀ f :=
  measurable_kthParticle_elim_prod (V := V) (σ := σ) measurable_const
    (show Measurable (uncurry fun (_ : MarkedConfig V σ) (p : X × ℝ≥0) ↦ f p) from
      hf.comp measurable_snd) measurable_id n k

/-- Borel measurability of `kthParticle V σ n k` viewed in `(X × ℝ≥0) ⊕ Unit`. -/
theorem measurable_kthParticle (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n k : ℕ) :
    Measurable fun γ : MarkedConfig V σ ↦ (kthParticle V σ n k γ).elim (Sum.inr ()) Sum.inl :=
  measurable_kthParticle_elim (Sum.inr ()) measurable_inl V σ n k

private lemma val_range_succ (n : ℕ) :
    (Finset.range (n + 1)).val = 0 ::ₘ ((Finset.range n).val.map Nat.succ) := by
  have himg : Finset.range (n + 1) = insert 0 ((Finset.range n).image Nat.succ) := by
    ext k; cases k <;> simp
  have hnot : (0 : ℕ) ∉ (Finset.range n).image Nat.succ := by simp
  rw [himg, Finset.insert_val_of_notMem hnot, Finset.image_val_of_injOn
    (fun _ _ _ _ h ↦ Nat.succ.inj h)]

private lemma filterMap_range_getElem?_bind {α : Type*} (l : List ℝ) (f : ℝ → Option α) :
    ((Finset.range l.length).val.filterMap fun k ↦ l[k]?.bind f) =
      (l : Multiset ℝ).filterMap f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, val_range_succ, Multiset.filterMap_cons, List.getElem?_cons_zero,
      Option.bind_some, Multiset.filterMap_map, Function.comp_def, List.getElem?_cons_succ, ih]
    rw [show (a :: t : Multiset ℝ) = a ::ₘ (t : Multiset ℝ) from rfl, Multiset.filterMap_cons]

private lemma filterMap_range_kthParticle (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) :
    (Finset.range (shellCard V σ n γ)).val.filterMap (kthParticle V σ n · γ) =
      shellParticles V σ n γ := by
  rw [← length_sort_shellCodes V σ n γ]
  simp only [kthParticle]
  rw [filterMap_range_getElem?_bind, Multiset.sort_eq, shellCodes, Multiset.filterMap_map]
  have hcomp : particleRealInv X ∘ particleRealEmb X = some := funext particleRealInv_apply_emb
  rw [hcomp, Multiset.filterMap_some]

private lemma multiset_filterMap_elim_sum {ι α : Type*} (s : Multiset ι) (f : ι → Option α)
    (h : α → ℝ) :
    ((s.filterMap f).map h).sum = (s.map fun i ↦ (f i).elim 0 h).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.filterMap_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, ih]
    cases f a <;> simp

private lemma multiset_filterMap_elim_prod {ι α : Type*} (s : Multiset ι) (f : ι → Option α)
    (h : α → ℝ) :
    ((s.filterMap f).map h).prod = (s.map fun i ↦ (f i).elim 1 h).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.filterMap_cons, Multiset.map_add, Multiset.prod_add, Multiset.map_cons,
      Multiset.prod_cons, ih]
    cases f a <;> simp

/-- Sum of `g` over the indexed particles `kthParticle V σ n k γ` in `shellSet X n`. -/
theorem sum_kthParticle_shellSet (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) (g : X → ℝ≥0 → ℝ) :
    ∑ k ∈ Finset.range (shellCard V σ n γ),
        (kthParticle V σ n k γ).elim 0 (fun p ↦ g p.1 p.2) =
      ∑ x ∈ (γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset,
        (shellSet X n).indicator (fun y ↦ ((γ.marks y).ages.map (g y)).sum) x := by
  classical
  rw [Finset.sum_eq_multiset_sum, ← multiset_filterMap_elim_sum, filterMap_range_kthParticle,
    shellParticles, Multiset.map_bind, Multiset.sum_bind, multiset_map_filter_sum,
    ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxn : x ∈ shellSet X n
  · simp [hxn, Multiset.map_map]
  · simp [hxn]

private lemma prod_kthParticle_shellSet (V : SpatialTestFamily X) (σ : AgeExponentSeq) (n : ℕ)
    (γ : MarkedConfig V σ) (h : X → ℝ≥0 → ℝ) :
    ∏ k ∈ Finset.range (shellCard V σ n γ),
        (kthParticle V σ n k γ).elim 1 (fun p ↦ h p.1 p.2) =
      ∏ x ∈ (γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset,
        by classical exact if x ∈ shellSet X n then ((γ.marks x).ages.map (h x)).prod else 1 := by
  classical
  rw [Finset.prod_eq_multiset_prod, ← multiset_filterMap_elim_prod, filterMap_range_kthParticle,
    shellParticles, Multiset.map_bind, Multiset.prod_bind, multiset_map_filter_prod,
    ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hxn : x ∈ shellSet X n
  · simp [hxn, Multiset.map_map]
  · simp [hxn]

/-- Particle sum decomposition into shell particle enumerations over `Finset.range (N + 1)`. -/
theorem sum_kthParticle_eq (V : SpatialTestFamily X) (σ : AgeExponentSeq) (γ : MarkedConfig V σ)
    {g : X → ℝ≥0 → ℝ} {K : Set X} {N : ℕ} (hKN : K ⊆ CompactExhaustion.choice X N)
    (hg : ∀ x ∉ K, ∀ α, g x α = 0) :
    markedSum γ g =
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (shellCard V σ n γ),
          (kthParticle V σ n k γ).elim 0 (fun p ↦ g p.1 p.2) := by
  classical
  let KN := CompactExhaustion.choice X N
  have hKN_cpt : IsCompact KN := (CompactExhaustion.choice X).isCompact N
  have hgKN : ∀ x ∉ KN, ∀ α, g x α = 0 := fun x hx α ↦ hg x (fun h ↦ hx (hKN h)) α
  rw [markedSum_eq_sum_of_support_subset_compact γ hKN_cpt hgKN]
  have hshell : ∀ n ∈ Finset.range (N + 1),
      ∑ k ∈ Finset.range (shellCard V σ n γ),
          (kthParticle V σ n k γ).elim 0 (fun p ↦ g p.1 p.2) =
        ∑ x ∈ (γ.locallyFinite hKN_cpt).toFinset,
          (shellSet X n).indicator (fun y ↦ ((γ.marks y).ages.map (g y)).sum) x := fun n hn ↦ by
    rw [sum_kthParticle_shellSet]
    have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub : (γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset ⊆
        (γ.locallyFinite hKN_cpt).toFinset := fun x hx ↦ by
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact ⟨(CompactExhaustion.choice X).subset hle hx.1, hx.2⟩
    refine Finset.sum_subset hsub fun x hxN hxn ↦ ?_
    rw [Set.Finite.mem_toFinset] at hxN
    refine Set.indicator_of_notMem (fun hmem ↦ hxn ?_) _
    rw [Set.Finite.mem_toFinset]
    exact ⟨shellSet_subset n hmem, hxN.2⟩
  rw [Finset.sum_congr rfl hshell, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Set.Finite.mem_toFinset] at hx
  have hx_mem : x ∈ ⋃ n ∈ Finset.range (N + 1), shellSet X n := by
    rw [biUnion_range_shellSet]; exact hx.1
  obtain ⟨n₀, hn₀, hxn₀⟩ := Set.mem_iUnion₂.mp hx_mem
  rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ Set.indicator_of_notMem
    (fun hm ↦ (disjoint_shellSet hne).notMem_of_mem_left hm hxn₀) _)
    (fun habs ↦ absurd hn₀ habs), Set.indicator_of_mem hxn₀]

/-- Particle product decomposition into shell particle enumerations over `Finset.range (N + 1)`. -/
theorem prod_kthParticle_eq (V : SpatialTestFamily X) (σ : AgeExponentSeq) (γ : MarkedConfig V σ)
    {h : X → ℝ≥0 → ℝ} {K : Set X} (hK : IsCompact K) {N : ℕ}
    (hKN : K ⊆ CompactExhaustion.choice X N) (hh : ∀ x ∉ K, ∀ α, h x α = 1) :
    ∏ x ∈ (γ.locallyFinite hK).toFinset, ((γ.marks x).ages.map (h x)).prod =
      ∏ n ∈ Finset.range (N + 1),
        ∏ k ∈ Finset.range (shellCard V σ n γ),
          (kthParticle V σ n k γ).elim 1 (fun p ↦ h p.1 p.2) := by
  classical
  let KN := CompactExhaustion.choice X N
  have hKN_cpt : IsCompact KN := (CompactExhaustion.choice X).isCompact N
  have hsub_K : (γ.locallyFinite hK).toFinset ⊆ (γ.locallyFinite hKN_cpt).toFinset := fun x hx ↦ by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨hKN hx.1, hx.2⟩
  have hprod_K :
      ∏ x ∈ (γ.locallyFinite hK).toFinset, ((γ.marks x).ages.map (h x)).prod =
        ∏ x ∈ (γ.locallyFinite hKN_cpt).toFinset, ((γ.marks x).ages.map (h x)).prod := by
    refine Finset.prod_subset hsub_K fun x hxKN hxK ↦ ?_
    rw [Set.Finite.mem_toFinset] at hxKN
    have hx_not : x ∉ K := fun hmem ↦ hxK ((Set.Finite.mem_toFinset _).mpr ⟨hmem, hxKN.2⟩)
    rw [Multiset.map_congr rfl (fun α _ ↦ hh x hx_not α)]
    simp
  have hshell : ∀ n ∈ Finset.range (N + 1),
      ∏ k ∈ Finset.range (shellCard V σ n γ),
          (kthParticle V σ n k γ).elim 1 (fun p ↦ h p.1 p.2) =
        ∏ x ∈ (γ.locallyFinite hKN_cpt).toFinset,
          if x ∈ shellSet X n then ((γ.marks x).ages.map (h x)).prod else 1 := fun n hn ↦ by
    rw [prod_kthParticle_shellSet]
    have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub : (γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset ⊆
        (γ.locallyFinite hKN_cpt).toFinset := fun x hx ↦ by
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact ⟨(CompactExhaustion.choice X).subset hle hx.1, hx.2⟩
    refine Finset.prod_subset hsub fun x hxN hxn ↦ ?_
    rw [Set.Finite.mem_toFinset] at hxN
    refine ite_eq_right_iff.mpr fun hmem ↦ absurd ?_ hxn
    rw [Set.Finite.mem_toFinset]
    exact ⟨shellSet_subset n hmem, hxN.2⟩
  rw [hprod_K, Finset.prod_congr rfl hshell, Finset.prod_comm]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [Set.Finite.mem_toFinset] at hx
  have hx_mem : x ∈ ⋃ n ∈ Finset.range (N + 1), shellSet X n := by
    rw [biUnion_range_shellSet]; exact hx.1
  obtain ⟨n₀, hn₀, hxn₀⟩ := Set.mem_iUnion₂.mp hx_mem
  rw [Finset.prod_eq_single n₀ (fun n _ hne ↦ ite_eq_right_iff.mpr fun hm ↦
    absurd hm ((disjoint_shellSet hne).notMem_of_mem_right hxn₀))
    (fun habs ↦ absurd hn₀ habs), ite_eq_left_iff.mpr (fun h ↦ absurd hxn₀ h)]

end ShellEnumeration

section SurvivalKernel

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Uniform probability measure on `[0, 1] ⊆ ℝ`. -/
def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitUniformMeasure`. -/
theorem unitUniformMeasure_def : unitUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- `unitUniformMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUnitUniformMeasure : IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    rw [unitUniformMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Real measure of `(-∞, q]` under `unitUniformMeasure` for `q ∈ [0, 1]`. -/
theorem unitUniformMeasure_real_Iic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    unitUniformMeasure.real (Set.Iic q) = q := by
  have hinter : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) q := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hxq, hx0, _⟩ ↦ ⟨hx0, hxq⟩, fun ⟨hx0, hxq⟩ ↦ ⟨hxq, hx0, hxq.trans hq1⟩⟩
  rw [unitUniformMeasure_def, Measure.real, Measure.restrict_apply measurableSet_Iic,
    hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hq0]

/-- Integral of a threshold indicator function under `unitUniformMeasure`. -/
theorem integral_ite_le_unitUniformMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : ℝ) :
    ∫ r : ℝ, (if r ≤ q then a else 1) ∂unitUniformMeasure = 1 + (a - 1) * q := by
  have hfun : (fun r : ℝ ↦ if r ≤ q then a else 1) =
      fun r : ℝ ↦ (Set.Iic q).indicator (fun _ ↦ a) r +
        (Set.Iic q)ᶜ.indicator (fun _ ↦ (1 : ℝ)) r := by
    ext r
    by_cases hr : r ≤ q
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h), Set.indicator_of_mem hr,
        Set.indicator_of_notMem (notMem_compl_iff.mpr hr), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), Set.indicator_of_notMem hr,
        Set.indicator_of_mem (Set.mem_compl hr), zero_add]
  have hi1 : Integrable ((Set.Iic q).indicator (fun _ ↦ a)) unitUniformMeasure :=
    (integrable_const a).indicator measurableSet_Iic
  have hi2 : Integrable ((Set.Iic q)ᶜ.indicator (fun _ ↦ (1 : ℝ))) unitUniformMeasure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic.compl
  rw [hfun, integral_add hi1 hi2, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Iic.compl, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, unitUniformMeasure_real_Iic hq0 hq1,
    measureReal_compl measurableSet_Iic, probReal_univ,
    unitUniformMeasure_real_Iic hq0 hq1]
  ring

/-- Infinite product probability measure of i.i.d. `unitUniformMeasure` variables on `ℕ × ℕ → ℝ`. -/
def survivalSampleMeasure : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ unitUniformMeasure)

/-- Definitional unfolding of `survivalSampleMeasure`. -/
theorem survivalSampleMeasure_def :
    survivalSampleMeasure = Measure.infinitePi (fun _ : ℕ × ℕ ↦ unitUniformMeasure) := by rfl

/-- `survivalSampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSurvivalSampleMeasure :
    IsProbabilityMeasure survivalSampleMeasure := by
  rw [survivalSampleMeasure_def]; infer_instance

omit [MeasurableSpace X] [BorelSpace X] in
private noncomputable def shellIdx (x : X) : ℕ :=
  (exists_unique_shellSet x).choose

omit [MeasurableSpace X] [BorelSpace X] in
private lemma mem_shellSet_shellIdx (x : X) : x ∈ shellSet X (shellIdx x) :=
  (exists_unique_shellSet x).choose_spec.1

omit [MeasurableSpace X] [BorelSpace X] in
private lemma eq_shellIdx_of_mem_shellSet {x : X} {n : ℕ} (hx : x ∈ shellSet X n) :
    n = shellIdx x :=
  (exists_unique_shellSet x).choose_spec.2 n hx

private lemma multiset_filterMap_eq_zero {α β : Type*} (s : Multiset α) (f : α → Option β) :
    s.filterMap f = 0 ↔ ∀ a ∈ s, f a = none := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.filterMap_cons]
    cases hfa : f a with
    | none => simp [ih, hfa]
    | some b => simp [hfa]

private lemma multiset_bind_eq_zero {α β : Type*} {s : Multiset α} {f : α → Multiset β} :
    s.bind f = 0 ↔ ∀ a ∈ s, f a = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

omit [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] in
private noncomputable def survFilter (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (x : X)
    (r : ℝ) (p : X × ℝ≥0) : Option ℝ≥0 := by
  classical
  exact if p.1 = x ∧ r ≤ survivalFactor m t p.1 p.2 then some (p.2 + t) else none

/-- Realization of the survival-shift random configuration $\hat{\gamma}_u^t$ on `ℕ × ℕ → ℝ`:
each particle `(x, α) = kthParticle V σ n k γ` survives with shifted age `α + t` if and only if
`u (n, k) ≤ survivalFactor m t x α`. -/
def survivalShiftSample (V : SpatialTestFamily X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (t : ℝ≥0) (γ : MarkedConfig V σ) (u : ℕ × ℕ → ℝ) : MarkedConfig V σ where
  marks x := by
    classical
    let n := shellIdx x
    exact ⟨(Finset.range (shellCard V σ n γ)).val.filterMap fun k ↦
      (kthParticle V σ n k γ).bind (survFilter m t x (u (n, k)))⟩
  locallyFinite K hK := by
    classical
    refine (γ.locallyFinite hK).subset fun x ⟨hxK, hne⟩ ↦ ⟨hxK, fun h0 ↦ hne ?_⟩
    refine MarkSpace.ext ?_
    dsimp only
    rw [MarkSpace.ages_empty, multiset_filterMap_eq_zero]
    intro k hk
    cases hkp : kthParticle V σ (shellIdx x) k γ with
    | none => rfl
    | some p =>
      rcases p with ⟨y, α⟩
      dsimp only [Option.bind_some, survFilter]
      refine ite_eq_right_iff.mpr fun ⟨hyx, _⟩ ↦ ?_
      have hmem : (y, α) ∈ shellParticles V σ (shellIdx x) γ := by
        rw [← filterMap_range_kthParticle V σ (shellIdx x) γ, Multiset.mem_filterMap]
        exact ⟨k, hk, hkp⟩
      have hages : α ∈ (γ.marks x).ages := hyx ▸ (mem_shellParticles.mp hmem).2
      rw [h0, MarkSpace.ages_empty] at hages
      exact absurd hages (Multiset.notMem_zero α)

private lemma ages_survivalShiftSample (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (γ : MarkedConfig V σ) (u : ℕ × ℕ → ℝ) (x : X) :
    ((survivalShiftSample V σ m t γ u).marks x).ages =
      (Finset.range (shellCard V σ (shellIdx x) γ)).val.filterMap fun k ↦
        (kthParticle V σ (shellIdx x) k γ).bind (survFilter m t x (u (shellIdx x, k))) := by
  rfl

/-- Exact formula for `markedSum (survivalShiftSample V σ m t γ u) g` when `g` vanishes outside
`CompactExhaustion.choice X N`. -/
theorem markedSum_survivalShiftSample (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (γ : MarkedConfig V σ) (u : ℕ × ℕ → ℝ)
    {g : X → ℝ≥0 → ℝ} {K : Set X} {N : ℕ} (hKN : K ⊆ CompactExhaustion.choice X N)
    (hg : ∀ x ∉ K, ∀ α, g x α = 0) :
    markedSum (survivalShiftSample V σ m t γ u) g =
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (shellCard V σ n γ),
          (kthParticle V σ n k γ).elim 0 fun p ↦
            if u (n, k) ≤ survivalFactor m t p.1 p.2 then g p.1 (p.2 + t) else 0 := by
  classical
  let KN := CompactExhaustion.choice X N
  have hKN_cpt : IsCompact KN := (CompactExhaustion.choice X).isCompact N
  have hgKN : ∀ x ∉ KN, ∀ α, g x α = 0 := fun x hx α ↦ hg x (fun h ↦ hx (hKN h)) α
  rw [markedSum_eq_sum_of_support_subset_compact _ hKN_cpt hgKN]
  have hsub : ((survivalShiftSample V σ m t γ u).locallyFinite hKN_cpt).toFinset ⊆
      (γ.locallyFinite hKN_cpt).toFinset := fun x hx ↦ by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    refine ⟨hx.1, fun h0 ↦ hx.2 (MarkSpace.ext ?_)⟩
    rw [MarkSpace.ages_empty, ages_survivalShiftSample, multiset_filterMap_eq_zero]
    intro k hk
    cases hkp : kthParticle V σ (shellIdx x) k γ with
    | none => rfl
    | some p =>
      rcases p with ⟨y, α⟩
      dsimp only [Option.bind_some, survFilter]
      refine ite_eq_right_iff.mpr fun ⟨hyx, _⟩ ↦ ?_
      have hmem : (y, α) ∈ shellParticles V σ (shellIdx x) γ := by
        rw [← filterMap_range_kthParticle V σ (shellIdx x) γ, Multiset.mem_filterMap]
        exact ⟨k, hk, hkp⟩
      have hages : α ∈ (γ.marks x).ages := hyx ▸ (mem_shellParticles.mp hmem).2
      rw [h0, MarkSpace.ages_empty] at hages
      exact absurd hages (Multiset.notMem_zero α)
  have hsum_sub :
      ∑ x ∈ ((survivalShiftSample V σ m t γ u).locallyFinite hKN_cpt).toFinset,
          (((survivalShiftSample V σ m t γ u).marks x).ages.map (g x)).sum =
        ∑ x ∈ (γ.locallyFinite hKN_cpt).toFinset,
          (((survivalShiftSample V σ m t γ u).marks x).ages.map (g x)).sum := by
    refine Finset.sum_subset hsub fun x hx hx_not ↦ ?_
    rw [Set.Finite.mem_toFinset] at hx
    have h0 : (survivalShiftSample V σ m t γ u).marks x = ∅ := by
      by_contra hne
      exact hx_not ((Set.Finite.mem_toFinset _).mpr ⟨hx.1, hne⟩)
    simp [h0]
  rw [hsum_sub]
  have hx_term : ∀ x ∈ (γ.locallyFinite hKN_cpt).toFinset,
      (((survivalShiftSample V σ m t γ u).marks x).ages.map (g x)).sum =
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (shellCard V σ n γ),
          (kthParticle V σ n k γ).elim 0 fun p ↦
            if p.1 = x ∧ u (n, k) ≤ survivalFactor m t p.1 p.2 then g x (p.2 + t) else 0 := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have hx_mem : x ∈ ⋃ n ∈ Finset.range (N + 1), shellSet X n := by
      rw [biUnion_range_shellSet]; exact hx.1
    obtain ⟨n₀, hn₀, hxn₀⟩ := Set.mem_iUnion₂.mp hx_mem
    have hn₀_eq : n₀ = shellIdx x := eq_shellIdx_of_mem_shellSet hxn₀
    rw [ages_survivalShiftSample, multiset_filterMap_elim_sum, ← Finset.sum_eq_multiset_sum]
    have hsingle : ∀ n ∈ Finset.range (N + 1), n ≠ shellIdx x →
        ∑ k ∈ Finset.range (shellCard V σ n γ),
          ((kthParticle V σ n k γ).elim 0 fun p ↦
            if p.1 = x ∧ u (n, k) ≤ survivalFactor m t p.1 p.2 then g x (p.2 + t) else 0) = 0 := by
      intro n _ hne
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      cases hkp : kthParticle V σ n k γ with
      | none => rfl
      | some p =>
        simp only [Option.elim_some]
        refine ite_eq_right_iff.mpr fun ⟨hpx, _⟩ ↦ absurd ?_ hne
        have hmem : p ∈ shellParticles V σ n γ := by
          rw [← filterMap_range_kthParticle V σ n γ, Multiset.mem_filterMap]
          exact ⟨k, hk, hkp⟩
        exact eq_shellIdx_of_mem_shellSet (hpx ▸ (mem_shellParticles.mp hmem).1)
    rw [Finset.sum_eq_single (shellIdx x) hsingle (fun habs ↦ absurd (hn₀_eq ▸ hn₀) habs)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases kthParticle V σ (shellIdx x) k γ with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_some, survFilter, Option.elim_some]
      by_cases hp : p.1 = x ∧ u (shellIdx x, k) ≤ survivalFactor m t p.1 p.2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Option.elim_some,
          ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), Option.elim_none,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
  rw [Finset.sum_congr rfl hx_term, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  cases hkp : kthParticle V σ n k γ with
  | none => simp
  | some p =>
    simp only [Option.elim_some]
    have hmem : p ∈ shellParticles V σ n γ := by
      rw [← filterMap_range_kthParticle V σ n γ, Multiset.mem_filterMap]
      exact ⟨k, hk, hkp⟩
    have hp1 : p.1 ∈ (γ.locallyFinite hKN_cpt).toFinset := by
      rw [Set.Finite.mem_toFinset]
      have hshell := mem_shellParticles.mp hmem
      have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact ⟨(CompactExhaustion.choice X).subset hle (shellSet_subset n hshell.1),
        fun h0 ↦ by simp [h0] at hshell⟩
    rw [Finset.sum_eq_single p.1 (fun x _ hxp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hxp.symm)
      (fun habs ↦ absurd hp1 habs)]
    by_cases hu : u (n, k) ≤ survivalFactor m t p.1 p.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hu⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hu),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]

/-- Joint Borel measurability of `survivalShiftSample V σ m` in `(t, γ, u)`. -/
theorem measurable_survivalShiftSample (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) :
    Measurable fun p : (ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ) ↦
      survivalShiftSample V σ m p.1.1 p.1.2 p.2 := by
  rw [measurable_markedConfig_iff]
  intro s k j
  obtain ⟨N, hKN⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact
    (V.hasCompactSupport_seq s)
  let g : X → ℝ≥0 → ℝ := compoundTestG V.toSpatialTestSeq σ s k j
  have hg_supp : ∀ x ∉ tsupport (V s), ∀ α, g x α = 0 := fun x hx α ↦ by
    dsimp only [g]
    rw [compoundTestG_def,
      show V s x = 0 from by_contra fun hne ↦ hx (subset_tsupport (V s) hne), zero_mul]
  have hsum_eq :
      (fun p : (ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ) ↦
          markedSum (survivalShiftSample V σ m p.1.1 p.1.2 p.2)
            (compoundTestG V.toSpatialTestSeq σ s k j)) =
        fun p ↦ ∑ n ∈ Finset.range (N + 1),
          ∑ i ∈ Finset.range (shellCard V σ n p.1.2),
            (kthParticle V σ n i p.1.2).elim 0 fun q ↦
              if p.2 (n, i) ≤ survivalFactor m p.1.1 q.1 q.2 then g q.1 (q.2 + p.1.1) else 0 :=
    funext fun p ↦ markedSum_survivalShiftSample V σ m p.1.1 p.1.2 p.2 hKN hg_supp
  rw [hsum_eq]
  refine Finset.measurable_sum (Finset.range (N + 1)) fun n _ ↦ ?_
  let term : ℕ → ((ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ)) → ℝ := fun i p ↦
    (kthParticle V σ n i p.1.2).elim 0 fun q ↦
      if p.2 (n, i) ≤ survivalFactor m p.1.1 q.1 q.2 then g q.1 (q.2 + p.1.1) else 0
  have hterm_meas : ∀ i : ℕ, Measurable (term i) := fun i ↦ by
    have hsurv : Measurable fun z : ((ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ)) × (X × ℝ≥0) ↦
        survivalFactor m z.1.1.1 z.2.1 z.2.2 := by
      have hM : Continuous fun q : X × ℝ≥0 ↦ cumHazard m q.1 q.2 := continuous_cumHazard hm
      have h1 : Measurable fun z : ((ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ)) × (X × ℝ≥0) ↦
          cumHazard m z.2.1 z.2.2 := hM.measurable.comp measurable_snd
      have h2 : Measurable fun z : ((ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ)) × (X × ℝ≥0) ↦
          cumHazard m z.2.1 (z.2.2 + z.1.1.1) :=
        hM.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).add (measurable_fst.comp (measurable_fst.comp
            measurable_fst))))
      have hsf : (fun z : ((ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ)) × (X × ℝ≥0) ↦
          survivalFactor m z.1.1.1 z.2.1 z.2.2) =
          fun z ↦ Real.exp (cumHazard m z.2.1 z.2.2 - cumHazard m z.2.1 (z.2.2 + z.1.1.1)) :=
        funext fun z ↦ survivalFactor_def m z.1.1.1 z.2.1 z.2.2
      rw [hsf]
      exact Real.continuous_exp.measurable.comp (h1.sub h2)
    have hpred : MeasurableSet
        {z : ((ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ)) × (X × ℝ≥0) |
          z.1.2 (n, i) ≤ survivalFactor m z.1.1.1 z.2.1 z.2.2} :=
      measurableSet_le
        ((measurable_pi_apply (n, i)).comp (measurable_snd.comp measurable_fst)) hsurv
    have hg_cont : Continuous fun p : X × ℝ≥0 ↦ g p.1 p.2 := by
      dsimp only [g]
      simp_rw [compoundTestG_def]
      exact ((V.continuous_seq s).comp continuous_fst).mul
        ((isContAgeDiff_markTestW σ k j).continuous.comp
          (continuous_ofNNReal_compactAge.comp continuous_snd))
    have hg_meas : Measurable fun z : ((ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ)) × (X × ℝ≥0) ↦
        g z.2.1 (z.2.2 + z.1.1.1) :=
      hg_cont.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).add (measurable_fst.comp (measurable_fst.comp
          measurable_fst))))
    exact measurable_kthParticle_elim_prod measurable_const
      (Measurable.ite hpred hg_meas measurable_const)
      (measurable_snd.comp measurable_fst) n i
  refine measurable_of_tendsto_metrizable
    (fun M ↦ Finset.measurable_sum (Finset.range M) fun i _ ↦ hterm_meas i)
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := shellCard V σ n p.1.2) fun M hM ↦ ?_
  refine (Finset.sum_subset (Finset.range_mono hM) fun i _ hi ↦ ?_).symm
  have hnone : kthParticle V σ n i p.1.2 = none :=
    (kthParticle_eq_none_iff V σ n i p.1.2).mpr (not_lt.mp (Finset.mem_range.not.mp hi))
  simp [term, hnone]

/-- Borel measurability of `u ↦ survivalShiftSample V σ m t γ u` for fixed `(t, γ)`. -/
theorem measurable_survivalShiftSample_apply (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0) (γ : MarkedConfig V σ) :
    Measurable (survivalShiftSample V σ m t γ) := by
  have hcomp :
      (fun u : ℕ × ℕ → ℝ ↦ survivalShiftSample V σ m t γ u) =
        (fun p : (ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ) ↦
          survivalShiftSample V σ m p.1.1 p.1.2 p.2) ∘
          fun u : ℕ × ℕ → ℝ ↦ ((t, γ), u) := rfl
  change Measurable fun u : ℕ × ℕ → ℝ ↦ survivalShiftSample V σ m t γ u
  rw [hcomp]
  exact (measurable_survivalShiftSample V σ hm).comp (measurable_const.prodMk measurable_id)

/-- Pushforward measure $\delta_{\hat{\gamma}}^t$ on `MarkedConfig V σ` realizing the
survival-shift coupling at time `t` from configuration `γ`. -/
def survivalShiftMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (t : ℝ≥0) (γ : MarkedConfig V σ) : Measure (MarkedConfig V σ) :=
  survivalSampleMeasure.map (survivalShiftSample V σ m t γ)

/-- Definitional unfolding of `survivalShiftMeasure`. -/
theorem survivalShiftMeasure_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (t : ℝ≥0) (γ : MarkedConfig V σ) :
    survivalShiftMeasure V σ m t γ =
      survivalSampleMeasure.map (survivalShiftSample V σ m t γ) := by rfl

/-- Survival-shift Markov kernel $\delta_{\hat{\gamma}}^t$ on `ℝ≥0 × MarkedConfig V σ`. -/
def survivalShiftKernel (V : SpatialTestFamily X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (hm : IsDepartureRate m) : Kernel (ℝ≥0 × MarkedConfig V σ) (MarkedConfig V σ) where
  toFun p := survivalSampleMeasure.map (survivalShiftSample V σ m p.1 p.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hsec : ∀ p : ℝ≥0 × MarkedConfig V σ,
        (survivalSampleMeasure.map (survivalShiftSample V σ m p.1 p.2)) s =
          ∫⁻ u, s.indicator (1 : MarkedConfig V σ → ℝ≥0∞)
            (survivalShiftSample V σ m p.1 p.2 u) ∂survivalSampleMeasure := fun p ↦ by
      have hmeas_u : Measurable (survivalShiftSample V σ m p.1 p.2) :=
        measurable_survivalShiftSample_apply V σ hm p.1 p.2
      rw [Measure.map_apply hmeas_u hs, ← lintegral_indicator_one (hmeas_u hs)]
      rfl
    have hint_meas : Measurable fun z : (ℝ≥0 × MarkedConfig V σ) × (ℕ × ℕ → ℝ) ↦
        s.indicator (1 : MarkedConfig V σ → ℝ≥0∞)
          (survivalShiftSample V σ m z.1.1 z.1.2 z.2) :=
      (measurable_one.indicator hs).comp (measurable_survivalShiftSample V σ hm)
    simpa only [hsec] using hint_meas.lintegral_prod_right'

/-- Application formula for `survivalShiftKernel`. -/
theorem survivalShiftKernel_apply (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (hm : IsDepartureRate m) (t : ℝ≥0) (γ : MarkedConfig V σ) :
    survivalShiftKernel V σ m hm (t, γ) =
      survivalSampleMeasure.map (survivalShiftSample V σ m t γ) := by rfl

/-- `survivalShiftKernel` equals `survivalShiftMeasure`. -/
theorem survivalShiftKernel_apply_eq_measure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (hm : IsDepartureRate m) (t : ℝ≥0) (γ : MarkedConfig V σ) :
    survivalShiftKernel V σ m hm (t, γ) = survivalShiftMeasure V σ m t γ := by rfl

/-- `survivalShiftKernel` is a Markov kernel. -/
instance instIsMarkovKernelSurvivalShiftKernel (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (hm : IsDepartureRate m) :
    IsMarkovKernel (survivalShiftKernel V σ m hm) where
  isProbabilityMeasure p := by
    rw [survivalShiftKernel_apply]
    infer_instance

private lemma survivalShiftSample_zero_of_mem_Icc (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (γ : MarkedConfig V σ) {u : ℕ × ℕ → ℝ}
    (hu : ∀ p : ℕ × ℕ, u p ∈ Set.Icc (0 : ℝ) 1) :
    survivalShiftSample V σ m 0 γ u = γ := by
  classical
  refine MarkedConfig.ext (funext fun x ↦ MarkSpace.ext ?_)
  rw [ages_survivalShiftSample]
  have hfilt :
      ((Finset.range (shellCard V σ (shellIdx x) γ)).val.filterMap fun k ↦
        (kthParticle V σ (shellIdx x) k γ).bind (survFilter m 0 x (u (shellIdx x, k)))) =
      (shellParticles V σ (shellIdx x) γ).filterMap fun p ↦
        if p.1 = x then some p.2 else none := by
    have hinner :
        (Finset.range (shellCard V σ (shellIdx x) γ)).val.filterMap (fun k ↦
          (kthParticle V σ (shellIdx x) k γ).bind (survFilter m 0 x (u (shellIdx x, k)))) =
        (Finset.range (shellCard V σ (shellIdx x) γ)).val.filterMap fun k ↦
          (kthParticle V σ (shellIdx x) k γ).bind fun p ↦
            if p.1 = x then some p.2 else none := by
      refine congrArg (fun f ↦ (Finset.range (shellCard V σ (shellIdx x) γ)).val.filterMap f)
        (funext fun k ↦ ?_)
      cases kthParticle V σ (shellIdx x) k γ with
      | none => rfl
      | some p =>
        have hle : u (shellIdx x, k) ≤ survivalFactor m 0 p.1 p.2 := by
          rw [survivalFactor_zero]; exact (hu (shellIdx x, k)).2
        dsimp only [Option.bind_some, survFilter]
        by_cases hpx : p.1 = x
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpx, hle⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hpx h), add_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hpx),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hpx)]
    rw [hinner, ← Multiset.filterMap_filterMap, filterMap_range_kthParticle]
  rw [hfilt, shellParticles, Multiset.filterMap_bind]
  let S := (γ.locallyFinite ((CompactExhaustion.choice X).isCompact (shellIdx x))).toFinset
  have hmap_x : ∀ y : X,
      ((γ.marks y).ages.map fun α ↦ (y, α)).filterMap (fun p ↦ if p.1 = x then some p.2 else none) =
        if y = x then (γ.marks x).ages else 0 := fun y ↦ by
    rw [Multiset.filterMap_map]
    by_cases hyx : y = x
    · subst hyx
      have hcomp : ((fun p : X × ℝ≥0 ↦ if p.1 = y then some p.2 else none) ∘ fun α ↦ (y, α)) =
          some := funext fun α ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hcomp, Multiset.filterMap_some, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hcomp' : ((fun p : X × ℝ≥0 ↦ if p.1 = x then some p.2 else none) ∘ fun α ↦ (y, α)) =
          fun _ ↦ none := funext fun α ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hyx
      rw [hcomp', (multiset_filterMap_eq_zero _ _).mpr (fun _ _ ↦ rfl),
        ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
  have hbind_eq :
      (S.val.filter (· ∈ shellSet X (shellIdx x))).bind (fun y ↦
        ((γ.marks y).ages.map fun α ↦ (y, α)).filterMap
          fun p ↦ if p.1 = x then some p.2 else none) =
      (S.val.filter (· ∈ shellSet X (shellIdx x))).bind
        fun y ↦ if y = x then (γ.marks x).ages else 0 := by
    congr 1; exact funext hmap_x
  rw [hbind_eq]
  by_cases h0 : γ.marks x = ∅
  · rw [h0, MarkSpace.ages_empty]
    exact multiset_bind_eq_zero.mpr fun y _ ↦ by split_ifs <;> rfl
  · have hxS : x ∈ S.val.filter (· ∈ shellSet X (shellIdx x)) := by
      rw [Multiset.mem_filter, Finset.mem_val, Set.Finite.mem_toFinset]
      exact ⟨⟨shellSet_subset _ (mem_shellSet_shellIdx x), h0⟩, mem_shellSet_shellIdx x⟩
    have hnd : (S.val.filter (· ∈ shellSet X (shellIdx x))).Nodup :=
      S.nodup.filter (· ∈ shellSet X (shellIdx x))
    obtain ⟨t, ht_not, ht_eq⟩ :
        ∃ t : Multiset X, x ∉ t ∧ S.val.filter (· ∈ shellSet X (shellIdx x)) = x ::ₘ t :=
      ⟨(S.val.filter (· ∈ shellSet X (shellIdx x))).erase x,
        Multiset.Nodup.notMem_erase hnd, (Multiset.cons_erase hxS).symm⟩
    have hrest : (t.bind fun y ↦ if y = x then (γ.marks x).ages else 0) = 0 :=
      multiset_bind_eq_zero.mpr fun y hy ↦
        ite_eq_right_iff.mpr fun hyx ↦ absurd (hyx ▸ hy) ht_not
    rw [ht_eq, Multiset.cons_bind, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hrest, add_zero]

/-- At `t = 0`, `survivalShiftKernel` reduces to the Dirac measure at `γ`. -/
theorem survivalShiftKernel_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (hm : IsDepartureRate m) (γ : MarkedConfig V σ) :
    survivalShiftKernel V σ m hm (0, γ) = Measure.dirac γ := by
  have hae : ∀ᵐ u ∂survivalSampleMeasure, survivalShiftSample V σ m 0 γ u = γ := by
    have hcoord : ∀ p : ℕ × ℕ, ∀ᵐ u ∂survivalSampleMeasure, u p ∈ Set.Icc (0 : ℝ) 1 := by
      intro p
      have hmap : survivalSampleMeasure.map (fun u : ℕ × ℕ → ℝ ↦ u p) = unitUniformMeasure :=
        Measure.infinitePi_map_eval _ p
      have hzero : survivalSampleMeasure {u | u p ∉ Set.Icc (0 : ℝ) 1} = 0 := by
        rw [show {u : ℕ × ℕ → ℝ | u p ∉ Set.Icc (0 : ℝ) 1} =
            (fun u : ℕ × ℕ → ℝ ↦ u p) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
          ← Measure.map_apply (measurable_pi_apply p) measurableSet_Icc.compl, hmap,
          unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc.compl,
          Set.compl_inter_self, measure_empty]
      exact ae_iff.mpr (by simpa using hzero)
    filter_upwards [ae_all_iff.mpr hcoord] with u hu
    exact survivalShiftSample_zero_of_mem_Icc V σ m γ hu
  rw [survivalShiftKernel_apply, Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- Laplace-product identity for `survivalShiftKernel`: integrating
$\exp(-\sum_{\hat{x}\in\hat{\gamma}'} g(\hat{x}))$ against $\delta_{\hat{\gamma}}^t$ yields the
independent particle survival product over $\hat{x} \in \hat{\gamma}$. -/
theorem integral_exp_neg_markedSum_survivalShiftKernel (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0)
    (γ : MarkedConfig V σ) {g : X → ℝ≥0 → ℝ} (hg_meas : Measurable (Function.uncurry g))
    {K : Set X} (hK : IsCompact K) (hg_supp : ∀ x ∉ K, ∀ α, g x α = 0) :
    ∫ γ', Real.exp (-markedSum γ' g) ∂(survivalShiftKernel V σ m hm (t, γ)) =
      ∏ x ∈ (γ.locallyFinite hK).toFinset,
        ((γ.marks x).ages.map fun α ↦
          1 + (Real.exp (-g x (α + t)) - 1) * survivalFactor m t x α).prod := by
  obtain ⟨N, hKN⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact hK
  have hsample_meas : Measurable (survivalShiftSample V σ m t γ) :=
    measurable_survivalShiftSample_apply V σ hm t γ
  have hfun_meas : StronglyMeasurable fun γ' : MarkedConfig V σ ↦ Real.exp (-markedSum γ' g) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_markedSum V σ hg_meas hK hg_supp).neg)).stronglyMeasurable
  rw [survivalShiftKernel_apply, integral_map_of_stronglyMeasurable hsample_meas hfun_meas]
  let M : ℕ := (Finset.range (N + 1)).sup fun n ↦ shellCard V σ n γ
  let I : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range M
  let φ : ℕ × ℕ → ℝ → ℝ := fun nk r ↦
    (kthParticle V σ nk.1 nk.2 γ).elim 1 fun p ↦
      if r ≤ survivalFactor m t p.1 p.2 then Real.exp (-g p.1 (p.2 + t)) else 1
  have hφ_none : ∀ n k, shellCard V σ n γ ≤ k → ∀ r, φ (n, k) r = 1 := fun n k hk r ↦ by
    have hnone : kthParticle V σ n k γ = none := (kthParticle_eq_none_iff V σ n k γ).mpr hk
    simp [φ, hnone]
  have hint_eq : ∀ u : ℕ × ℕ → ℝ,
      Real.exp (-markedSum (survivalShiftSample V σ m t γ u) g) =
        ∏ nk ∈ I, φ nk (u nk) := fun u ↦ by
    dsimp only [I]
    rw [markedSum_survivalShiftSample V σ m t γ u hKN hg_supp,
      ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_product]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have hsub_n : Finset.range (shellCard V σ n γ) ⊆ Finset.range M :=
      Finset.range_mono (Finset.le_sup (f := fun n ↦ shellCard V σ n γ) hn)
    rw [← Finset.prod_subset hsub_n fun k _ hk_not ↦
      hφ_none n k (not_lt.mp (Finset.mem_range.not.mp hk_not)) (u (n, k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases hkp : kthParticle V σ n k γ with
    | none => simp [φ, hkp]
    | some p => by_cases hu : u (n, k) ≤ survivalFactor m t p.1 p.2 <;> simp [φ, hkp, hu]
  simp_rw [hint_eq]
  have hφ_meas : ∀ nk : ℕ × ℕ, Measurable (φ nk) := fun nk ↦ by
    cases hkp : kthParticle V σ nk.1 nk.2 γ with
    | none => simp only [φ, hkp, Option.elim_none]; exact measurable_const
    | some p =>
      simp only [φ, hkp, Option.elim_some]
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const
  have hprod_meas : AEStronglyMeasurable (fun y : (∀ nk : I, ℝ) ↦ ∏ nk : I, φ nk.1 (y nk))
      (Measure.pi fun _ : I ↦ unitUniformMeasure) :=
    (Finset.measurable_prod Finset.univ fun nk _ ↦
      (hφ_meas nk.1).comp (measurable_pi_apply nk)).aestronglyMeasurable
  have hres := integral_restrict_infinitePi (μ := fun _ : ℕ × ℕ ↦ unitUniformMeasure) hprod_meas
  rw [show (fun u : ℕ × ℕ → ℝ ↦ ∏ nk ∈ I, φ nk (u nk)) =
      fun u ↦ (fun y : (∀ nk : I, ℝ) ↦ ∏ nk : I, φ nk.1 (y nk)) (I.restrict u) from
      funext fun u ↦ (Finset.prod_coe_sort I fun nk ↦ φ nk (u nk)).symm,
    survivalSampleMeasure_def, hres,
    integral_fintype_prod_eq_prod (fun (nk : I) r ↦ φ nk.1 r),
    Finset.prod_coe_sort I fun nk ↦ ∫ r : ℝ, φ nk r ∂unitUniformMeasure]
  dsimp only [I]
  rw [Finset.prod_product]
  have hprod_shell : ∀ n ∈ Finset.range (N + 1),
      ∏ k ∈ Finset.range M, ∫ r : ℝ, φ (n, k) r ∂unitUniformMeasure =
        ∏ k ∈ Finset.range (shellCard V σ n γ), ∫ r : ℝ, φ (n, k) r ∂unitUniformMeasure :=
    fun n hn ↦ (Finset.prod_subset
      (Finset.range_mono (Finset.le_sup (f := fun n ↦ shellCard V σ n γ) hn))
      fun k _ hk_not ↦ by
        have h1 : ∀ r, φ (n, k) r = 1 :=
          hφ_none n k (not_lt.mp (Finset.mem_range.not.mp hk_not))
        simp [h1]).symm
  rw [Finset.prod_congr rfl hprod_shell]
  have hinner : ∀ n k : ℕ,
      ∫ r : ℝ, φ (n, k) r ∂unitUniformMeasure =
        (kthParticle V σ n k γ).elim 1 fun p ↦
          1 + (Real.exp (-g p.1 (p.2 + t)) - 1) * survivalFactor m t p.1 p.2 := fun n k ↦ by
    cases hkp : kthParticle V σ n k γ with
    | none => simp [φ, hkp]
    | some p =>
      simpa [φ, hkp] using integral_ite_le_unitUniformMeasure
        (survivalFactor_pos m t p.1 p.2).le (survivalFactor_le_one hm t p.1 p.2)
        (Real.exp (-g p.1 (p.2 + t)))
  simp_rw [hinner]
  refine (prod_kthParticle_eq V σ γ
    (h := fun x α ↦ 1 + (Real.exp (-g x (α + t)) - 1) * survivalFactor m t x α)
    hK hKN fun x hx α ↦ ?_).symm
  rw [hg_supp x hx (α + t), neg_zero, Real.exp_zero, sub_self, zero_mul, add_zero]

private lemma multiset_map_exp_neg_prod {α : Type*} (s : Multiset α) (f : α → ℝ) :
    (s.map fun a ↦ Real.exp (-f a)).prod = Real.exp (-(s.map f).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, ← Real.exp_add]
    congr 1; ring

/-- Characteristic semiflow Laplace identity
$\int \exp(-\sum g_s)\, d\delta_{\hat{\gamma}}^t = \exp(-\sum g_{t+s}(\hat{\gamma}))$. -/
theorem integral_exp_neg_markedSum_evolvedPotential_survivalShiftKernel (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx)
    (t s : ℝ≥0) (γ : MarkedConfig V σ) :
    ∫ γ', Real.exp (-markedSum γ' (evolvedPotential V.toSpatialTestSeq σ m θ s))
        ∂(survivalShiftKernel V σ m hm (t, γ)) =
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (t + s))) := by
  obtain ⟨K, hK, hsuppθ⟩ := exists_isCompact_support_evolvedTheta V.toSpatialTestSeq σ m θ
  have hsupp : ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α,
      evolvedPotential V.toSpatialTestSeq σ m θ r x α = 0 := fun r x hx α ↦ by
    rw [evolvedPotential_def, hsuppθ x hx r α, add_zero, Real.log_one, neg_zero]
  have hmeas : Measurable (Function.uncurry (evolvedPotential V.toSpatialTestSeq σ m θ s)) := by
    have hcont_θ : Continuous fun p : X × ℝ≥0 ↦
        evolvedTheta V.toSpatialTestSeq σ m θ s p.1 p.2 :=
      (continuous_evolvedTheta V.toSpatialTestSeq σ hm θ).comp
        (continuous_const.prodMk continuous_id)
    have hcont : Continuous (Function.uncurry (evolvedPotential V.toSpatialTestSeq σ m θ s)) := by
      have hlog : Continuous fun p : X × ℝ≥0 ↦
          -Real.log (1 + evolvedTheta V.toSpatialTestSeq σ m θ s p.1 p.2) :=
        ((continuous_const.add hcont_θ).log fun p ↦
          (one_add_evolvedTheta_pos V.toSpatialTestSeq σ hm θ s p.1 p.2).ne').neg
      refine hlog.congr ?_
      intro p
      simp [Function.uncurry_def, evolvedPotential_def]
    exact hcont.measurable
  rw [integral_exp_neg_markedSum_survivalShiftKernel V σ hm t γ hmeas hK (hsupp s)]
  have hfactor : ∀ x (α : ℝ≥0),
      1 + (Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ s x (α + t)) - 1) *
          survivalFactor m t x α =
        Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (t + s) x α) := fun x α ↦ by
    rw [exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ s x (α + t), add_sub_cancel_left,
      evolvedTheta_flow V.toSpatialTestSeq σ m θ s t x α, add_comm s t,
      ← exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ (t + s) x α]
  simp_rw [hfactor, multiset_map_exp_neg_prod]
  rw [← Real.exp_sum, Finset.sum_neg_distrib,
    ← markedSum_eq_sum_of_support_subset_compact γ hK (hsupp (t + s))]

/-- Laplace evaluation at `s = 0`:
$\int \exp(-\sum g)\, d\delta_{\hat{\gamma}}^t = \exp(-\sum g_t(\hat{\gamma}))$. -/
theorem integral_exp_neg_markedSum_testPotentialG_survivalShiftKernel (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx)
    (t : ℝ≥0) (γ : MarkedConfig V σ) :
    ∫ γ', Real.exp (-markedSum γ' (testPotentialG V.toSpatialTestSeq σ θ))
        ∂(survivalShiftKernel V σ m hm (t, γ)) =
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) := by
  have hpot : testPotentialG V.toSpatialTestSeq σ θ =
      evolvedPotential V.toSpatialTestSeq σ m θ 0 :=
    funext fun x ↦ funext fun α ↦ (evolvedPotential_zero V.toSpatialTestSeq σ m θ x α).symm
  rw [hpot]
  simpa [add_zero] using
    integral_exp_neg_markedSum_evolvedPotential_survivalShiftKernel V σ hm θ t 0 γ

end SurvivalKernel

end

end Papers.arxiv_2112_04992
