module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Renegar, Song Zhou, "A Different
   Perspective On The Stochastic Convex Feasibility Problem", arXiv:2108.12029,
   https://arxiv.org/abs/2108.12029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENat
import TauCeti.Probability.ProductMeasure

/-!
# First Hitting Times, Compound Bernoulli Processes, and Adapted Stochastic Dominance

This module develops the discrete-time `ℕ∞`-valued first hitting time, the compound Bernoulli
counting process, and the adapted stochastic dominance and hitting-time concentration bounds used
in the analysis of stochastic Polyak feasibility methods (`arXiv:2108.12029`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2108_12029.firstHitENat`: the `ℕ∞`-valued first hitting time of a predicate
  sequence `Q : ℕ → α → Prop`, with measurability, tail-sum Lebesgue integral identity, almost-sure
  finiteness, and Bochner expectation bound.
* `Papers.arxiv_2108_12029.bernoulliBoolMeasure`,
  `Papers.arxiv_2108_12029.bernoulliSeqMeasure`, `Papers.arxiv_2108_12029.bernoulliCount`: the
  i.i.d. Bernoulli sequence law and cumulative success count, with recursive and closed-form
  distribution formulas, exact expected hitting-time sum, and geometric tail concentration.
* `Papers.arxiv_2108_12029.stochDom_adapted_counter`,
  `Papers.arxiv_2108_12029.hittingTime_bounds_of_adapted_counter`: stochastic dominance of an
  adapted monotone counter over the compound Bernoulli process and the resulting almost-sure
  finiteness, expectation, and geometric tail concentration bounds for first hitting times.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2108_12029

/-! ### Extended-Natural First Hitting Times -/

/-- The `ℕ∞`-valued first hitting time of a sequence of predicates `Q : ℕ → α → Prop`. -/
def firstHitENat {α : Type*} (Q : ℕ → α → Prop) (a : α) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' { k : ℕ | Q k a })

/-- Unfolding lemma for `firstHitENat`. -/
theorem firstHitENat_def {α : Type*} (Q : ℕ → α → Prop) (a : α) :
    firstHitENat Q a = sInf ((Nat.cast : ℕ → ℕ∞) '' { k : ℕ | Q k a }) :=
  rfl

/-- Upper bound on `firstHitENat Q a` whenever `Q k a` holds. -/
theorem firstHitENat_le_of_mem {α : Type*} (Q : ℕ → α → Prop) {a : α} {k : ℕ} (h : Q k a) :
    firstHitENat Q a ≤ (k : ℕ∞) :=
  sInf_le ⟨k, h, rfl⟩

/-- Strict lower bound characterization of `firstHitENat`: `(k : ℕ∞) < firstHitENat Q a` holds
if and only if `Q j a` fails for every `j ≤ k`. -/
@[simp, grind =]
theorem lt_firstHitENat_iff {α : Type*} (Q : ℕ → α → Prop) (a : α) (k : ℕ) :
    (k : ℕ∞) < firstHitENat Q a ↔ ∀ j ≤ k, ¬ Q j a := by
  constructor
  · intro hk j hj hQj
    have hle : firstHitENat Q a ≤ (j : ℕ∞) := sInf_le ⟨j, hQj, rfl⟩
    exact (hk.trans_le (hle.trans (Nat.cast_le.mpr hj))).false
  · intro hQ
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ firstHitENat Q a := by
      refine le_sInf ?_
      rintro _ ⟨j, hQj, rfl⟩
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hj => hQ j hj hQj))
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hle

/-- Exact finite-value characterization of `firstHitENat`: `firstHitENat Q a = k` holds if and
only if `Q k a` holds and `Q j a` fails for all `j < k`. -/
theorem firstHitENat_eq_coe_iff {α : Type*} (Q : ℕ → α → Prop) (a : α) (k : ℕ) :
    firstHitENat Q a = (k : ℕ∞) ↔ Q k a ∧ ∀ j < k, ¬ Q j a := by
  constructor
  · intro hk
    have hlt : ∀ j < k, ¬ Q j a := by
      intro j hj hQj
      have hle : firstHitENat Q a ≤ (j : ℕ∞) := sInf_le ⟨j, hQj, rfl⟩
      rw [hk] at hle
      exact (Nat.cast_lt.mpr hj).not_ge hle
    refine ⟨?_, hlt⟩
    by_contra hQk
    have hall : ∀ j ≤ k, ¬ Q j a := fun j hj =>
      (lt_or_eq_of_le hj).elim (hlt j) (fun h => h ▸ hQk)
    have hgt : (k : ℕ∞) < firstHitENat Q a := (lt_firstHitENat_iff Q a k).mpr hall
    rw [hk] at hgt
    exact lt_irrefl _ hgt
  · rintro ⟨hQk, hlt⟩
    refine le_antisymm (sInf_le ⟨k, hQk, rfl⟩) (le_sInf ?_)
    rintro _ ⟨j, hQj, rfl⟩
    exact Nat.cast_le.mpr (le_of_not_gt fun hj => hlt j hj hQj)

/-- Characterization of `firstHitENat Q a = ⊤` as never hitting `Q`. -/
theorem firstHitENat_eq_top_iff {α : Type*} (Q : ℕ → α → Prop) (a : α) :
    firstHitENat Q a = ⊤ ↔ ∀ k, ¬ Q k a := by
  constructor
  · intro htop k hQk
    have hle := firstHitENat_le_of_mem Q hQk
    rw [htop] at hle
    exact ENat.top_ne_natCast k (top_unique hle).symm
  · intro hno
    refine eq_top_iff.mpr (le_sInf ?_)
    rintro _ ⟨k, hQk, rfl⟩
    exact False.elim (hno k hQk)

/-- Characterization of `firstHitENat Q a ≠ ⊤` as eventual hitting of `Q`. -/
theorem firstHitENat_ne_top_iff {α : Type*} (Q : ℕ → α → Prop) (a : α) :
    firstHitENat Q a ≠ ⊤ ↔ ∃ k, Q k a := by
  rw [ne_eq, firstHitENat_eq_top_iff, not_forall]
  simp only [not_not]

/-- Minimality specification of `(firstHitENat Q a).toNat` when `firstHitENat Q a ≠ ⊤`. -/
theorem toNat_firstHitENat_spec {α : Type*} (Q : ℕ → α → Prop) {a : α}
    (ha : firstHitENat Q a ≠ ⊤) :
    Q (firstHitENat Q a).toNat a ∧ ∀ j < (firstHitENat Q a).toNat, ¬ Q j a := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ha
  rw [← hn, ENat.toNat_natCast]
  exact (firstHitENat_eq_coe_iff Q a n).mp hn.symm

/-- Measurability of `firstHitENat Q` when each level predicate `{ a | Q k a }` is measurable. -/
theorem measurable_firstHitENat {α : Type*} [MeasurableSpace α] {Q : ℕ → α → Prop}
    (hQ : ∀ k, MeasurableSet { a | Q k a }) : Measurable (firstHitENat Q) := by
  refine measurable_to_countable' fun y => ?_
  have hfin : ∀ k : ℕ, MeasurableSet (firstHitENat Q ⁻¹' {(k : ℕ∞)}) := by
    intro k
    have heq : firstHitENat Q ⁻¹' {(k : ℕ∞)} =
        { a | Q k a } ∩ ⋂ j ∈ Finset.range k, { a | ¬ Q j a } := by
      ext a
      simp [firstHitENat_eq_coe_iff, Finset.mem_range]
    rw [heq]
    exact (hQ k).inter (Finset.measurableSet_biInter _ fun j _ => (hQ j).compl)
  cases y with
  | top =>
    have htop : firstHitENat Q ⁻¹' {(⊤ : ℕ∞)} =
        (⋃ k : ℕ, firstHitENat Q ⁻¹' {(k : ℕ∞)})ᶜ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
      cases firstHitENat Q a with
      | top => simp
      | coe n => simp
    rw [htop]
    exact (MeasurableSet.iUnion hfin).compl
  | coe k => exact hfin k

/-- Equivalence between strict natural lower bound and successor weak lower bound in `ℕ∞`. -/
private theorem enat_natCast_lt_iff_succ_le (m : ℕ) (x : ℕ∞) :
    (m : ℕ∞) < x ↔ ((m + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => simp
  | coe a => exact Nat.cast_lt.trans (Nat.succ_le_iff.trans Nat.cast_le.symm)

/-- Pointwise layer-cake representation of an extended natural number as an infinite sum of
indicator functions in `ℝ≥0∞`. -/
private theorem enat_coe_eq_tsum_indicator (x : ℕ∞) :
    (x : ℝ≥0∞) = ∑' k : ℕ, if (k : ℕ∞) < x then (1 : ℝ≥0∞) else 0 := by
  cases x with
  | top =>
    simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm
  | coe n =>
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
      simp [Finset.mem_range.not.mp hk]]
    symm
    rw [Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)]
    simp

/-- Pointwise upper bound on any `ℝ≥0∞` value by its integer tail indicators. -/
private theorem ennreal_le_tsum_indicator (x : ℝ≥0∞) :
    x ≤ ∑' k : ℕ, if (k : ℝ≥0∞) < x then (1 : ℝ≥0∞) else 0 := by
  by_cases htop : x = ⊤
  · subst htop
    simp only [ENNReal.natCast_lt_top, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero) ▸ le_rfl
  · by_cases h0 : x = 0
    · simp [h0]
    · have hpos : 0 < x.toReal := ENNReal.toReal_pos h0 htop
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hpos).ne'
      have hceil : x.toReal ≤ (n : ℝ) + 1 := by
        have := Nat.le_ceil x.toReal
        rwa [hn, Nat.cast_succ] at this
      have hn_lt : (n : ℝ≥0∞) < x := by
        by_contra hle
        push Not at hle
        have h1 : x.toReal ≤ n := by
          rw [← ENNReal.toReal_natCast n]
          exact ENNReal.toReal_mono (ENNReal.natCast_ne_top n) hle
        have h2 : (n : ℝ) < x.toReal := by
          by_contra hle2
          push Not at hle2
          have := Nat.ceil_le.mpr hle2
          omega
        linarith
      have hle_succ : x ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast, Nat.cast_succ]
        exact ENNReal.ofReal_le_ofReal hceil
      refine hle_succ.trans ?_
      have hsum : ((n + 1 : ℕ) : ℝ≥0∞) =
          ∑ k ∈ Finset.range (n + 1), if (k : ℝ≥0∞) < x then (1 : ℝ≥0∞) else 0 := by
        symm
        rw [Finset.sum_congr rfl fun k hk => ite_eq_left (lt_of_le_of_lt
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hn_lt)]
        simp
      rw [hsum]
      exact sum_le_tsum (Finset.range (n + 1))

/-- Upper bound on the Lebesgue integral of `(firstHitENat Q · : ℝ≥0∞)` by the tail sum, without
requiring measurability of `Q`. -/
private theorem lintegral_firstHitENat_le_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Q : ℕ → α → Prop) :
    ∫⁻ a, (firstHitENat Q a : ℝ≥0∞) ∂μ ≤
      ∑' k : ℕ, μ { a | (k : ℕ∞) < firstHitENat Q a } := by
  rw [← iSup_lintegral_measurable_le_eq_lintegral]
  refine iSup₂_le fun g hg => iSup_le fun hle => ?_
  have hg_pt : ∀ a, g a ≤ ∑' k : ℕ, { a | (k : ℝ≥0∞) < g a }.indicator (fun _ => (1 : ℝ≥0∞)) a := by
    intro a
    refine (ennreal_le_tsum_indicator (g a)).trans_eq ?_
    exact tsum_congr fun k => by simp [Set.indicator]
  refine (lintegral_mono hg_pt).trans ?_
  have hmeas_lt : ∀ k : ℕ, MeasurableSet { a | (k : ℝ≥0∞) < g a } := fun k =>
    hg measurableSet_Ioi
  rw [lintegral_tsum fun k => (measurable_const.indicator (hmeas_lt k)).aemeasurable]
  refine tsum_le_tsum fun k => ?_
  rw [lintegral_indicator_const (hmeas_lt k), one_mul]
  refine measure_mono fun a ha => ?_
  have hlt : (k : ℝ≥0∞) < (firstHitENat Q a : ℝ≥0∞) := lt_of_lt_of_le ha (hle a)
  exact ENat.natCast_lt_toENNReal.mp hlt

/-- Tail-sum formula for the Lebesgue integral of `(firstHitENat Q · : ℝ≥0∞)`. -/
theorem lintegral_firstHitENat_eq_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {Q : ℕ → α → Prop} (hQ : ∀ k, MeasurableSet { a | Q k a }) :
    ∫⁻ a, (firstHitENat Q a : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ { a | (k : ℕ∞) < firstHitENat Q a } := by
  have hmeas : ∀ k : ℕ, MeasurableSet { a | (k : ℕ∞) < firstHitENat Q a } := fun k => by
    change MeasurableSet (firstHitENat Q ⁻¹' Set.Ioi (k : ℕ∞))
    exact (measurable_firstHitENat hQ) MeasurableSet.of_discrete
  have hpt : ∀ a, (firstHitENat Q a : ℝ≥0∞) =
      ∑' k : ℕ, { a | (k : ℕ∞) < firstHitENat Q a }.indicator (fun _ => (1 : ℝ≥0∞)) a := by
    intro a
    rw [enat_coe_eq_tsum_indicator]
    exact tsum_congr fun k => by simp [Set.indicator]
  simp_rw [hpt]
  rw [lintegral_tsum fun k => (measurable_const.indicator (hmeas k)).aemeasurable]
  exact tsum_congr fun k => by rw [lintegral_indicator_const (hmeas k), one_mul]

/-- Almost-sure finiteness of `firstHitENat Q` whenever the tail-measure series is finite. -/
theorem ae_ne_top_of_tsum_lt_top {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {Q : ℕ → α → Prop} (hsum : ∑' k : ℕ, μ { a | (k : ℕ∞) < firstHitENat Q a } < ⊤) :
    ∀ᵐ a ∂μ, firstHitENat Q a ≠ ⊤ := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hsub : { a | firstHitENat Q a = ⊤ } ⊆ ⋂ k : ℕ, { a | (k : ℕ∞) < firstHitENat Q a } := by
    intro a ha
    rw [Set.mem_iInter]
    intro k
    rw [Set.mem_ofPred_eq, ha]
    exact ENat.natCast_lt_top k
  have htend : Tendsto (fun k : ℕ => μ { a | (k : ℕ∞) < firstHitENat Q a }) atTop (nhds 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum.ne
  have hle : ∀ k : ℕ, μ { a | firstHitENat Q a = ⊤ } ≤ μ { a | (k : ℕ∞) < firstHitENat Q a } :=
    fun k => measure_mono (hsub.trans (Set.iInter_subset _ k))
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le

/-- Bochner expectation upper bound for `(firstHitENat Q ·).toNat` from a tail-sum bound. -/
theorem integral_toNat_firstHitENat_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {Q : ℕ → α → Prop} {E : ℝ} (hE : 0 ≤ E)
    (hsum : ∑' k : ℕ, μ { a | (k : ℕ∞) < firstHitENat Q a } ≤ ENNReal.ofReal E) :
    ∫ a, ((firstHitENat Q a).toNat : ℝ) ∂μ ≤ E := by
  by_cases hint : Integrable (fun a => ((firstHitENat Q a).toNat : ℝ)) μ
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => Nat.cast_nonneg _)
      hint.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hE ?_
    refine (lintegral_mono fun a => ?_).trans ((lintegral_firstHitENat_le_tsum μ Q).trans hsum)
    rw [ENNReal.ofReal_natCast]
    cases firstHitENat Q a with
    | top => simp
    | coe n => simp
  · rw [integral_undef hint]
    exact hE

/-! ### Coordinate Splitting for Infinite Product Measures -/

/-- Equivalence splitting off coordinate `k : ℕ` from the remaining coordinates. -/
private def splitCoordEquiv (k : ℕ) : Option { j : ℕ // j ≠ k } ≃ ℕ where
  toFun
    | none => k
    | some j => j.1
  invFun n := if h : n = k then none else some ⟨n, h⟩
  left_inv
    | none => dite_eq_left rfl
    | some j => dite_eq_right j.2
  right_inv n := by
    by_cases h : n = k
    · subst h; simp
    · simp [h]

/-- Projection separating coordinate `k` from all other coordinates of a sequence. -/
private def splitAt {W : ℕ → Type*} (k : ℕ) (ω : Π n, W n) :
    W k × (Π j : { j : ℕ // j ≠ k }, W j) :=
  (ω k, fun j => ω j.1)

/-- Reconstruction of a sequence from coordinate `k` and the remaining coordinates. -/
private def unsplitAt {W : ℕ → Type*} (k : ℕ)
    (p : W k × (Π j : { j : ℕ // j ≠ k }, W j)) (n : ℕ) : W n :=
  if h : n = k then h ▸ p.1 else p.2 ⟨n, h⟩

private theorem measurable_splitAt {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] (k : ℕ) :
    Measurable (splitAt (W := W) k) :=
  (measurable_pi_apply k).prodMk (Measurable.of_eval fun j => measurable_pi_apply j.1)

private theorem measurable_unsplitAt {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] (k : ℕ) :
    Measurable (unsplitAt (W := W) k) := by
  refine Measurable.of_eval fun n => ?_
  by_cases h : n = k
  · subst h
    simpa [unsplitAt] using measurable_fst
  · have hm : Measurable fun p : W k × (Π j : { j : ℕ // j ≠ k }, W j) => p.2 ⟨n, h⟩ :=
      (measurable_pi_apply (⟨n, h⟩ : { j : ℕ // j ≠ k })).comp measurable_snd
    simpa [unsplitAt, h] using hm

private theorem unsplitAt_splitAt {W : ℕ → Type*} (k : ℕ) (ω : Π n, W n) :
    unsplitAt k (splitAt k ω) = ω := by
  funext n
  by_cases h : n = k
  · subst h
    rw [unsplitAt, splitAt, dite_eq_left rfl]
  · simp [unsplitAt, splitAt, h]

private theorem unsplitAt_update {W : ℕ → Type*} (k : ℕ) (ω : Π n, W n) (w : W k) :
    unsplitAt k (w, fun j : { j : ℕ // j ≠ k } => ω j.1) = Function.update ω k w := by
  funext n
  by_cases h : n = k
  · subst h; simp [unsplitAt]
  · simp [unsplitAt, h]

private theorem map_splitAt_infinitePi {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    (ν : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (ν n)] (k : ℕ) :
    (Measure.infinitePi ν).map (splitAt k) =
      (ν k).prod (Measure.infinitePi fun j : { j : ℕ // j ≠ k } => ν j.1) := by
  let e := splitCoordEquiv k
  have he : Measure.infinitePi ν =
      (Measure.infinitePi fun o => ν (e o)).map (MeasurableEquiv.piCongrLeft W e) :=
    (Measure.infinitePi_map_piCongrLeft ν e).symm
  rw [he, Measure.map_map (measurable_splitAt k) (MeasurableEquiv.measurable _)]
  have hcomp : (splitAt k ∘ MeasurableEquiv.piCongrLeft W e) =
      fun x : Π o : Option { j : ℕ // j ≠ k }, W (e o) => (x none, fun j => x (some j)) := by
    funext x
    ext
    · exact MeasurableEquiv.piCongrLeft_apply_apply e x none
    · exact MeasurableEquiv.piCongrLeft_apply_apply e x (some _)
  rw [hcomp]
  exact TauCeti.MeasureTheory.Measure.infinitePi_map_none_some (fun o => ν (e o))

/-- Fubini disintegration of `Measure.infinitePi ν` along coordinate `k` in `ℝ≥0∞`. -/
private theorem infinitePi_apply_eq_lintegral_update {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] (ν : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (ν n)]
    (k : ℕ) {E : Set (Π n, W n)} (hE : MeasurableSet E) :
    (Measure.infinitePi ν) E =
      ∫⁻ ω, (ν k) { w | Function.update ω k w ∈ E } ∂(Measure.infinitePi ν) := by
  let S : Set (W k × (Π j : { j : ℕ // j ≠ k }, W j)) := unsplitAt k ⁻¹' E
  have hS : MeasurableSet S := hE.preimage (measurable_unsplitAt k)
  have hpre : E = splitAt k ⁻¹' S := by
    ext ω
    simp [S, unsplitAt_splitAt]
  nth_rw 1 [hpre]
  rw [← Measure.map_apply (measurable_splitAt k) hS, map_splitAt_infinitePi ν k,
    Measure.prod_apply_symm hS]
  have hsnd : (Measure.infinitePi fun j : { j : ℕ // j ≠ k } => ν j.1) =
      (Measure.infinitePi ν).map (Prod.snd ∘ splitAt k) := by
    rw [← Measure.map_map measurable_snd (measurable_splitAt k), map_splitAt_infinitePi ν k,
      Measure.map_snd_prod]
    simp
  rw [hsnd, lintegral_map (measurable_measure_prodMk_right hS)
    (measurable_snd.comp (measurable_splitAt k))]
  refine lintegral_congr fun ω => ?_
  have hset : (fun w => (w, (Prod.snd ∘ splitAt k) ω)) ⁻¹' S =
      { w | Function.update ω k w ∈ E } := by
    ext w
    simp only [Set.mem_preimage, Function.comp_apply, splitAt, S, unsplitAt_update]
    rfl
  rw [hset]

/-- Integrability of the single-coordinate conditional probability function on
`Measure.infinitePi ν`. -/
private theorem integrable_measureReal_update {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] (ν : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (ν n)]
    (k : ℕ) {E : Set (Π n, W n)} (hE : MeasurableSet E) :
    Integrable (fun ω => (ν k).real { w | Function.update ω k w ∈ E })
      (Measure.infinitePi ν) := by
  let S : Set (W k × (Π j : { j : ℕ // j ≠ k }, W j)) := unsplitAt k ⁻¹' E
  have hS : MeasurableSet S := hE.preimage (measurable_unsplitAt k)
  have hmeas_enn : Measurable (fun ω => (ν k) { w | Function.update ω k w ∈ E }) := by
    have heq : (fun ω => (ν k) { w | Function.update ω k w ∈ E }) =
        (fun y => (ν k) ((fun w => (w, y)) ⁻¹' S)) ∘ (Prod.snd ∘ splitAt k) := by
      funext ω
      have hset : { w | Function.update ω k w ∈ E } =
          (fun w => (w, (Prod.snd ∘ splitAt k) ω)) ⁻¹' S := by
        ext w
        simp only [Set.mem_preimage, Function.comp_apply, splitAt, S, unsplitAt_update]
        rfl
      rw [hset]
      rfl
    rw [heq]
    exact (measurable_measure_prodMk_right hS).comp
      (measurable_snd.comp (measurable_splitAt k))
  refine Integrable.of_bound hmeas_enn.ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- Fubini disintegration of `(Measure.infinitePi ν).real` along coordinate `k`. -/
private theorem infinitePi_real_apply_eq_integral_update {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] (ν : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (ν n)]
    (k : ℕ) {E : Set (Π n, W n)} (hE : MeasurableSet E) :
    (Measure.infinitePi ν).real E =
      ∫ ω, (ν k).real { w | Function.update ω k w ∈ E } ∂(Measure.infinitePi ν) := by
  have hint := integrable_measureReal_update ν k hE
  simp only [Measure.real]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hint.aestronglyMeasurable]
  rw [infinitePi_apply_eq_lintegral_update ν k hE]
  congr 1
  refine lintegral_congr fun ω => ?_
  exact (ENNReal.ofReal_toReal (measure_ne_top (ν k) _)).symm

/-! ### Compound Bernoulli Counting Process -/

/-- Single-trial Bernoulli measure on `Bool` with parameter `p`. -/
def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Unfolding lemma for `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (p : ℝ) :
    bernoulliBoolMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false :=
  rfl

@[simp, grind =]
theorem bernoulliBoolMeasure_singleton_true (p : ℝ) :
    bernoulliBoolMeasure p {true} = ENNReal.ofReal p := by
  simp [bernoulliBoolMeasure_def]

@[simp, grind =]
theorem bernoulliBoolMeasure_singleton_false (p : ℝ) :
    bernoulliBoolMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliBoolMeasure_def]

@[simp, grind =]
theorem bernoulliBoolMeasure_real_singleton_true {p : ℝ} (hp₀ : 0 ≤ p) :
    (bernoulliBoolMeasure p).real {true} = p := by
  simp [Measure.real, ENNReal.toReal_ofReal hp₀]

@[simp, grind =]
theorem bernoulliBoolMeasure_real_singleton_false {p : ℝ} (hp₁ : p ≤ 1) :
    (bernoulliBoolMeasure p).real {false} = 1 - p := by
  simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]

/-- `bernoulliBoolMeasure p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  constructor
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b
    cases b <;> simp
  rw [huniv, measure_union (by simp) (MeasurableSet.singleton false),
    bernoulliBoolMeasure_singleton_true, bernoulliBoolMeasure_singleton_false,
    ← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁)]
  simp

/-- Infinite-product Bernoulli measure on `ℕ → Bool` with parameter `p`. -/
def bernoulliSeqMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ => bernoulliBoolMeasure p)

/-- Unfolding lemma for `bernoulliSeqMeasure`. -/
theorem bernoulliSeqMeasure_def (p : ℝ) :
    bernoulliSeqMeasure p = Measure.infinitePi (fun _ => bernoulliBoolMeasure p) :=
  rfl

/-- `bernoulliSeqMeasure p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliSeqMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliSeqMeasure p) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hp₀ hp₁
  rw [bernoulliSeqMeasure_def]
  infer_instance

/-- Cumulative number of `true` entries in the first `k` coordinates of `b : ℕ → Bool`. -/
def bernoulliCount (k : ℕ) (b : ℕ → Bool) : ℕ :=
  (Finset.range k).sum (fun j => if b j then 1 else 0)

/-- Unfolding lemma for `bernoulliCount`. -/
theorem bernoulliCount_def (k : ℕ) (b : ℕ → Bool) :
    bernoulliCount k b = (Finset.range k).sum (fun j => if b j then 1 else 0) :=
  rfl

@[simp, grind =]
theorem bernoulliCount_zero (b : ℕ → Bool) : bernoulliCount 0 b = 0 := by
  simp [bernoulliCount_def]

@[simp, grind =]
theorem bernoulliCount_succ (k : ℕ) (b : ℕ → Bool) :
    bernoulliCount (k + 1) b = bernoulliCount k b + if b k then 1 else 0 := by
  rw [bernoulliCount_def, Finset.sum_range_succ]
  rfl

private theorem bernoulliCount_mono (b : ℕ → Bool) : Monotone (fun k => bernoulliCount k b) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [bernoulliCount_succ]
  exact Nat.le_add_right _ _

private theorem measurable_bernoulliCount (k : ℕ) : Measurable (bernoulliCount k) := by
  have hfun : bernoulliCount k = fun b : ℕ → Bool =>
      (Finset.range k).sum (fun j => if b j then 1 else 0) :=
    rfl
  rw [hfun]
  refine Finset.measurable_sum (Finset.range k) fun j _ => ?_
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

private theorem bernoulliCount_update_of_le {k j : ℕ} (hjk : j ≤ k) (b : ℕ → Bool) (w : Bool) :
    bernoulliCount j (Function.update b k w) = bernoulliCount j b := by
  simp only [bernoulliCount_def]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≠ k := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hjk)
  rw [Function.update_of_ne hik]

/-- One-step recursion at `0` for the cumulative distribution of `bernoulliCount`. -/
theorem prob_bernoulliCount_le_zero {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    (bernoulliSeqMeasure p).real { b | bernoulliCount (k + 1) b ≤ 0 } =
      (1 - p) * (bernoulliSeqMeasure p).real { b | bernoulliCount k b ≤ 0 } := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀ hp₁
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀ hp₁
  have hmeas_succ : MeasurableSet { b | bernoulliCount (k + 1) b ≤ 0 } :=
    (measurable_bernoulliCount (k + 1)) measurableSet_Iic
  have hmeas_k : MeasurableSet { b | bernoulliCount k b ≤ 0 } :=
    (measurable_bernoulliCount k) measurableSet_Iic
  rw [bernoulliSeqMeasure_def, infinitePi_real_apply_eq_integral_update _ k hmeas_succ]
  have hpt : ∀ b : ℕ → Bool,
      (bernoulliBoolMeasure p).real
        { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b ≤ 0 } } =
        { b | bernoulliCount k b ≤ 0 }.indicator (fun _ => 1 - p) b := by
    intro b
    have hset : { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b ≤ 0 } } =
        if bernoulliCount k b ≤ 0 then {false} else ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq]
      rw [bernoulliCount_succ, bernoulliCount_update_of_le le_rfl, Function.update_self]
      cases w <;> by_cases h : bernoulliCount k b ≤ 0 <;> simp [h]
    rw [hset]
    by_cases h : bernoulliCount k b ≤ 0
    · have hb : b ∈ { b | bernoulliCount k b ≤ 0 } := h
      rw [ite_eq_left h, Set.indicator_of_mem hb,
        bernoulliBoolMeasure_real_singleton_false hp₁]
    · have hb : b ∉ { b | bernoulliCount k b ≤ 0 } := h
      rw [ite_eq_right h, Set.indicator_of_notMem hb, measureReal_empty]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_indicator_const _ hmeas_k,
    smul_eq_mul, mul_comm]

/-- One-step recursion at `m ≥ 1` for the cumulative distribution of `bernoulliCount`. -/
theorem prob_bernoulliCount_le_succ {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (bernoulliSeqMeasure p).real { b | bernoulliCount (k + 1) b ≤ m } =
      p * (bernoulliSeqMeasure p).real { b | bernoulliCount k b ≤ m - 1 } +
        (1 - p) * (bernoulliSeqMeasure p).real { b | bernoulliCount k b ≤ m } := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀ hp₁
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀ hp₁
  have hmeas_succ : MeasurableSet { b | bernoulliCount (k + 1) b ≤ m } :=
    (measurable_bernoulliCount (k + 1)) measurableSet_Iic
  have hmeas_pred : MeasurableSet { b | bernoulliCount k b ≤ m - 1 } :=
    (measurable_bernoulliCount k) measurableSet_Iic
  have hmeas_k : MeasurableSet { b | bernoulliCount k b ≤ m } :=
    (measurable_bernoulliCount k) measurableSet_Iic
  rw [bernoulliSeqMeasure_def, infinitePi_real_apply_eq_integral_update _ k hmeas_succ]
  have hpt : ∀ b : ℕ → Bool,
      (bernoulliBoolMeasure p).real
        { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b ≤ m } } =
        { b | bernoulliCount k b ≤ m - 1 }.indicator (fun _ => p) b +
          { b | bernoulliCount k b ≤ m }.indicator (fun _ => 1 - p) b := by
    intro b
    have hmem : ∀ w : Bool,
        w ∈ { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b ≤ m } } ↔
          bernoulliCount k b + (if w then 1 else 0) ≤ m := by
      intro w
      simp only [Set.mem_ofPred_eq]
      rw [bernoulliCount_succ, bernoulliCount_update_of_le le_rfl, Function.update_self]
    by_cases h1 : bernoulliCount k b ≤ m - 1 <;> by_cases h2 : bernoulliCount k b ≤ m
    · have huniv :
          { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b ≤ m } } = Set.univ := by
        ext w
        rw [hmem]
        cases w
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Set.mem_univ, iff_true]
          exact h2
        · simp only [↓reduceIte, Set.mem_univ, iff_true]
          omega
      have hb1 : b ∈ { b | bernoulliCount k b ≤ m - 1 } := h1
      have hb2 : b ∈ { b | bernoulliCount k b ≤ m } := h2
      rw [huniv, probReal_univ, Set.indicator_of_mem hb1, Set.indicator_of_mem hb2]
      ring
    · omega
    · have hfalse :
          { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b ≤ m } } = {false} := by
        ext w
        rw [hmem]
        cases w
        · simp [h2]
        · simp only [↓reduceIte, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
          omega
      have hb1 : b ∉ { b | bernoulliCount k b ≤ m - 1 } := h1
      have hb2 : b ∈ { b | bernoulliCount k b ≤ m } := h2
      rw [hfalse, bernoulliBoolMeasure_real_singleton_false hp₁,
        Set.indicator_of_notMem hb1, Set.indicator_of_mem hb2, zero_add]
    · have hempty :
          { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b ≤ m } } = ∅ := by
        ext w
        rw [hmem]
        cases w
        · simp [h2]
        · simp only [↓reduceIte, Set.mem_empty_iff_false, iff_false]
          omega
      have hb1 : b ∉ { b | bernoulliCount k b ≤ m - 1 } := h1
      have hb2 : b ∉ { b | bernoulliCount k b ≤ m } := h2
      rw [hempty, measureReal_empty, Set.indicator_of_notMem hb1,
        Set.indicator_of_notMem hb2, add_zero]
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_add ((integrable_const p).indicator hmeas_pred)
      ((integrable_const (1 - p)).indicator hmeas_k),
    integral_indicator_const _ hmeas_pred, integral_indicator_const _ hmeas_k,
    smul_eq_mul, smul_eq_mul, mul_comm _ p, mul_comm _ (1 - p)]

/-- Exact binomial distribution of `bernoulliCount k` under `bernoulliSeqMeasure p`. -/
theorem prob_bernoulliCount_eq {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k j : ℕ) :
    (bernoulliSeqMeasure p).real { b | bernoulliCount k b = j } =
      (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀ hp₁
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀ hp₁
  induction k generalizing j with
  | zero =>
    cases j with
    | zero =>
      have huniv : { b | bernoulliCount 0 b = 0 } = Set.univ := by
        ext b; simp
      rw [huniv]
      simp
    | succ j =>
      have hempty : { b | bernoulliCount 0 b = j + 1 } = ∅ := by
        ext b; simp
      rw [hempty]
      simp
  | succ k ih =>
    cases j with
    | zero =>
      have hset : { b | bernoulliCount (k + 1) b = 0 } = { b | bernoulliCount (k + 1) b ≤ 0 } := by
        ext b; simp
      have hsetk : { b | bernoulliCount k b = 0 } = { b | bernoulliCount k b ≤ 0 } := by
        ext b; simp
      rw [hset, prob_bernoulliCount_le_zero hp₀ hp₁ k, ← hsetk, ih 0]
      simp [pow_succ']
    | succ j =>
      have hmeas_succ : MeasurableSet { b | bernoulliCount (k + 1) b = j + 1 } :=
        (measurable_bernoulliCount (k + 1)) (measurableSet_singleton _)
      have hmeas_j : MeasurableSet { b | bernoulliCount k b = j } :=
        (measurable_bernoulliCount k) (measurableSet_singleton _)
      have hmeas_j1 : MeasurableSet { b | bernoulliCount k b = j + 1 } :=
        (measurable_bernoulliCount k) (measurableSet_singleton _)
      rw [bernoulliSeqMeasure_def, infinitePi_real_apply_eq_integral_update _ k hmeas_succ]
      have hpt : ∀ b : ℕ → Bool,
          (bernoulliBoolMeasure p).real
            { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b = j + 1 } } =
            { b | bernoulliCount k b = j }.indicator (fun _ => p) b +
              { b | bernoulliCount k b = j + 1 }.indicator (fun _ => 1 - p) b := by
        intro b
        have hmem : ∀ w : Bool,
            w ∈ { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b = j + 1 } } ↔
              bernoulliCount k b + (if w then 1 else 0) = j + 1 := by
          intro w
          simp only [Set.mem_ofPred_eq]
          rw [bernoulliCount_succ, bernoulliCount_update_of_le le_rfl, Function.update_self]
        by_cases h1 : bernoulliCount k b = j <;> by_cases h2 : bernoulliCount k b = j + 1
        · omega
        · have htrue :
              { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b = j + 1 } } =
                {true} := by
            ext w
            rw [hmem]
            cases w
            · simp [h2]
            · simp [h1]
          have hb1 : b ∈ { b | bernoulliCount k b = j } := h1
          have hb2 : b ∉ { b | bernoulliCount k b = j + 1 } := h2
          rw [htrue, bernoulliBoolMeasure_real_singleton_true hp₀,
            Set.indicator_of_mem hb1, Set.indicator_of_notMem hb2, add_zero]
        · have hfalse :
              { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b = j + 1 } } =
                {false} := by
            ext w
            rw [hmem]
            cases w
            · simp [h2]
            · simp only [↓reduceIte, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
              omega
          have hb1 : b ∉ { b | bernoulliCount k b = j } := h1
          have hb2 : b ∈ { b | bernoulliCount k b = j + 1 } := h2
          rw [hfalse, bernoulliBoolMeasure_real_singleton_false hp₁,
            Set.indicator_of_notMem hb1, Set.indicator_of_mem hb2, zero_add]
        · have hempty :
              { w | Function.update b k w ∈ { b | bernoulliCount (k + 1) b = j + 1 } } = ∅ := by
            ext w
            rw [hmem]
            cases w
            · simp [h2]
            · simp only [↓reduceIte, Set.mem_empty_iff_false, iff_false]
              omega
          have hb1 : b ∉ { b | bernoulliCount k b = j } := h1
          have hb2 : b ∉ { b | bernoulliCount k b = j + 1 } := h2
          rw [hempty, measureReal_empty, Set.indicator_of_notMem hb1,
            Set.indicator_of_notMem hb2, add_zero]
      rw [integral_congr_ae (ae_of_all _ hpt),
        integral_add ((integrable_const p).indicator hmeas_j)
          ((integrable_const (1 - p)).indicator hmeas_j1),
        integral_indicator_const _ hmeas_j, integral_indicator_const _ hmeas_j1,
        smul_eq_mul, smul_eq_mul, mul_comm _ p, mul_comm _ (1 - p), ← bernoulliSeqMeasure_def,
        ih j, ih (j + 1)]
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · have h1 : Nat.choose k j = 0 := Nat.choose_eq_zero_of_lt hkj
        have h2 : Nat.choose k (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h3 : Nat.choose (k + 1) (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2, h3]
      · simp [pow_succ']
      · have hexp1 : k - j = (k - (j + 1)) + 1 := by omega
        have hexp2 : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
        rw [hexp1, hexp2, Nat.choose_succ_succ, Nat.cast_add]
        simp only [pow_succ']
        ring

/-- Vanishing of `bernoulliCount k = j` probabilities when `k < j`. -/
theorem prob_bernoulliCount_eq_zero_of_lt {p : ℝ} (k j : ℕ) (hkj : k < j) :
    (bernoulliSeqMeasure p).real { b | bernoulliCount k b = j } = 0 := by
  have hempty : { b | bernoulliCount k b = j } = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle : bernoulliCount k b ≤ k := by
      calc bernoulliCount k b = ∑ i ∈ Finset.range k, (if b i then 1 else 0) := rfl
        _ ≤ ∑ _i ∈ Finset.range k, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
        _ = k := by simp
    omega
  rw [hempty, measureReal_empty]

/-- Exact `ℝ≥0∞` series of tail measures
`(bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m }`. -/
private theorem tsum_measure_bernoulliCount_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (m : ℕ) :
    ∑' k : ℕ, (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m } =
      ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal p)⁻¹ := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀.le hp₁.le
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀.le hp₁.le
  set q : ℝ≥0∞ := ENNReal.ofReal p
  set q' : ℝ≥0∞ := ENNReal.ofReal (1 - p)
  have hq0 : q ≠ 0 := ENNReal.ofReal_pos.mpr hp₀ |>.ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq'top : q' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqq' : q + q' = 1 := by
    rw [← ENNReal.ofReal_add hp₀.le (sub_nonneg.mpr hp₁.le)]
    simp
  have hsub : 1 - q' = q := by
    rw [← hqq', ENNReal.add_sub_cancel_right hq'top]
  have hrec0 : ∀ k : ℕ, (bernoulliSeqMeasure p) { b | bernoulliCount (k + 1) b ≤ 0 } =
      q' * (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ 0 } := by
    intro k
    have h := prob_bernoulliCount_le_zero hp₀.le hp₁.le k
    have h' := congrArg ENNReal.ofReal h
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr hp₁.le)] at h'
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), q'] using h'
  have hrec_succ : ∀ (k n : ℕ),
      (bernoulliSeqMeasure p) { b | bernoulliCount (k + 1) b ≤ n + 1 } =
        q * (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ n } +
          q' * (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ n + 1 } := by
    intro k n
    have h := prob_bernoulliCount_le_succ hp₀.le hp₁.le k (m := n + 1) (Nat.le_add_left 1 n)
    simp only [Nat.add_sub_cancel] at h
    have h' := congrArg ENNReal.ofReal h
    rw [ENNReal.ofReal_add (mul_nonneg hp₀.le measureReal_nonneg)
        (mul_nonneg (sub_nonneg.mpr hp₁.le) measureReal_nonneg),
      ENNReal.ofReal_mul hp₀.le, ENNReal.ofReal_mul (sub_nonneg.mpr hp₁.le)] at h'
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), q, q'] using h'
  induction m with
  | zero =>
    have hpow : ∀ k : ℕ, (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ 0 } = q' ^ k := by
      intro k
      induction k with
      | zero =>
        have huniv : { b | bernoulliCount 0 b ≤ 0 } = Set.univ := by ext b; simp
        rw [huniv, measure_univ, pow_zero]
      | succ k ihk =>
        rw [hrec0 k, ihk, pow_succ']
    simp_rw [hpow, ENNReal.tsum_geometric, hsub]
    simp
  | succ m ihm =>
    let F : ℕ → ℝ≥0∞ := fun k => (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m + 1 }
    have hF0 : F 0 = 1 := by
      have huniv : { b | bernoulliCount 0 b ≤ m + 1 } = Set.univ := by ext b; simp
      dsimp [F]
      rw [huniv, measure_univ]
    have hbd : ∀ K : ℕ, ∑ k ∈ Finset.range K, F k ≤
        ((m + 2 : ℕ) : ℝ≥0∞) * q⁻¹ := by
      intro K
      cases K with
      | zero => simp
      | succ K =>
        let S : ℝ≥0∞ := ∑ k ∈ Finset.range (K + 1), F k
        have hS_ne_top : S ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun k _ => measure_ne_top _ _
        have hS_step : S ≤ ((m + 2 : ℕ) : ℝ≥0∞) + q' * S := by
          have hsum_m : ∑ k ∈ Finset.range K,
              (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m } ≤
              ((m + 1 : ℕ) : ℝ≥0∞) * q⁻¹ :=
            (sum_le_tsum (Finset.range K)).trans ihm.le
          have hsum_m1 : ∑ k ∈ Finset.range K, F k ≤ S :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ K))
          have hmul_le : q * ∑ k ∈ Finset.range K,
                (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m } +
              q' * ∑ k ∈ Finset.range K, F k ≤
              q * (((m + 1 : ℕ) : ℝ≥0∞) * q⁻¹) + q' * S :=
            add_le_add (mul_le_mul_of_nonneg_left hsum_m bot_le)
              (mul_le_mul_of_nonneg_left hsum_m1 bot_le)
          calc S = F 0 + ∑ k ∈ Finset.range K, F (k + 1) := by
                dsimp [S]
                rw [Finset.sum_range_succ', add_comm]
            _ = 1 + (q * ∑ k ∈ Finset.range K,
                  (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m } +
                q' * ∑ k ∈ Finset.range K, F k) := by
                rw [hF0]
                simp_rw [F, hrec_succ]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ 1 + (q * (((m + 1 : ℕ) : ℝ≥0∞) * q⁻¹) + q' * S) := add_le_add le_rfl hmul_le
            _ = 1 + ((m + 1 : ℕ) : ℝ≥0∞) * (q * q⁻¹) + q' * S := by ring
            _ = ((m + 2 : ℕ) : ℝ≥0∞) + q' * S := by
              rw [ENNReal.mul_inv_cancel hq0 hqtop, mul_one]
              congr 1
              norm_cast
              omega
        have hqS : q * S ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
          calc q * S
              = (q * S + q' * S) - q' * S :=
                (ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top hq'top hS_ne_top)).symm
            _ = S - q' * S := by rw [← add_mul, hqq', one_mul]
            _ ≤ (((m + 2 : ℕ) : ℝ≥0∞) + q' * S) - q' * S := tsub_le_tsub_right hS_step _
            _ = ((m + 2 : ℕ) : ℝ≥0∞) :=
                ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top hq'top hS_ne_top)
        calc S = (q * S) * q⁻¹ := by
              rw [mul_assoc, mul_comm S q⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
          _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * q⁻¹ := mul_le_mul_of_nonneg_right hqS bot_le
    have htsum_ne_top : ∑' k : ℕ, F k ≠ ⊤ := by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact ne_of_lt (lt_of_le_of_lt (iSup_le hbd)
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
          (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hq0))))
    have htsum_eq : ∑' k : ℕ, F k = ((m + 2 : ℕ) : ℝ≥0∞) + q' * ∑' k : ℕ, F k := by
      nth_rw 1 [tsum_eq_zero_add' CompleteLattice.summable]
      rw [hF0]
      simp_rw [F, hrec_succ]
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ihm]
      have hmul : q * (((m + 1 : ℕ) : ℝ≥0∞) * q⁻¹) = ((m + 1 : ℕ) : ℝ≥0∞) := by
        rw [mul_left_comm, ENNReal.mul_inv_cancel hq0 hqtop, mul_one]
      rw [hmul, ← add_assoc]
      congr 1
      norm_cast
      omega
    have hq_tsum : q * ∑' k : ℕ, F k = ((m + 2 : ℕ) : ℝ≥0∞) := by
      calc q * ∑' k : ℕ, F k
          = (q * ∑' k : ℕ, F k + q' * ∑' k : ℕ, F k) - q' * ∑' k : ℕ, F k :=
            (ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top hq'top htsum_ne_top)).symm
        _ = (∑' k : ℕ, F k) - q' * ∑' k : ℕ, F k := by
            rw [← add_mul, hqq', one_mul]
        _ = ((m + 2 : ℕ) : ℝ≥0∞) := by
            nth_rw 1 [htsum_eq]
            exact ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top hq'top htsum_ne_top)
    calc ∑' k : ℕ, F k
        = (q * ∑' k : ℕ, F k) * q⁻¹ := by
          rw [mul_assoc, mul_comm (∑' k : ℕ, F k) q⁻¹, ← mul_assoc,
            ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
      _ = ((m + 2 : ℕ) : ℝ≥0∞) * q⁻¹ := by rw [hq_tsum]

/-- Expected hitting-time tail sum for the compound Bernoulli counting process:
`∑' k : ℕ, (bernoulliSeqMeasure p).real { b | bernoulliCount k b < N } = N / p`. -/
theorem tsum_prob_bernoulliCount_lt {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (N : ℕ) :
    ∑' k : ℕ, (bernoulliSeqMeasure p).real { b | bernoulliCount k b < N } = (N : ℝ) / p := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀.le hp₁.le
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀.le hp₁.le
  cases N with
  | zero =>
    simp
  | succ m =>
    have hset : ∀ k : ℕ, { b | bernoulliCount k b < m + 1 } = { b | bernoulliCount k b ≤ m } :=
      fun k => by ext b; simp
    simp_rw [hset]
    have htsum := tsum_measure_bernoulliCount_le hp₀ hp₁ m
    have hfin : ∀ k : ℕ, (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m } ≠ ⊤ :=
      fun k => measure_ne_top _ _
    have htoReal : (∑' k : ℕ, (bernoulliSeqMeasure p) { b | bernoulliCount k b ≤ m }).toReal =
        ∑' k : ℕ, (bernoulliSeqMeasure p).real { b | bernoulliCount k b ≤ m } :=
      ENNReal.tsum_toReal_eq hfin
    rw [← htoReal, htsum, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hp₀.le, div_eq_mul_inv]

/-- Exact `ℝ≥0∞` series of strict tail measures
`(bernoulliSeqMeasure p) { b | bernoulliCount k b < N }`. -/
private theorem tsum_measure_bernoulliCount_lt {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (N : ℕ) :
    ∑' k : ℕ, (bernoulliSeqMeasure p) { b | bernoulliCount k b < N } =
      ENNReal.ofReal ((N : ℝ) / p) := by
  cases N with
  | zero =>
    simp
  | succ m =>
    have hset : ∀ k : ℕ, { b | bernoulliCount k b < m + 1 } = { b | bernoulliCount k b ≤ m } :=
      fun k => by ext b; simp
    simp_rw [hset, tsum_measure_bernoulliCount_le hp₀ hp₁ m]
    rw [ENNReal.ofReal_div_of_pos hp₀, ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- Geometric tail concentration for the compound Bernoulli counting process. -/
theorem prob_bernoulliCount_lt_concentration {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : (N : ℝ) / p ≤ E)
    {k : ℕ} (hk : 2 * E ≤ k) :
    (bernoulliSeqMeasure p).real { b | bernoulliCount (k - 1) b < N } ≤
      (1 / 2) * (1 / (1 + (1 / 2) * (p / (1 - p)))) ^ (k - Nat.ceil (2 * E)) := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀.le hp₁.le
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀.le hp₁.le
  let Q : ℕ → (ℕ → Bool) → Prop := fun n b => N ≤ bernoulliCount n b
  let T : (ℕ → Bool) → ℕ∞ := firstHitENat Q
  have hQ_meas : ∀ n : ℕ, MeasurableSet { b | Q n b } := fun n =>
    (measurable_bernoulliCount n) measurableSet_Ici
  have hset_ge : ∀ n : ℕ, { b | bernoulliCount (n - 1) b < N } = { b | (n : ℕ∞) ≤ T b } := by
    intro n
    cases n with
    | zero =>
      ext b
      simp only [Nat.zero_sub, bernoulliCount_zero, Set.mem_ofPred_eq, CharP.cast_eq_zero,
        zero_le, iff_true]
      omega
    | succ m =>
      ext b
      simp only [Nat.add_sub_cancel, Set.mem_ofPred_eq, T]
      rw [← enat_natCast_lt_iff_succ_le, lt_firstHitENat_iff]
      constructor
      · intro hm j hj
        exact not_le_of_gt (lt_of_le_of_lt (bernoulliCount_mono b hj) hm)
      · intro hall
        exact lt_of_not_ge (hall m le_rfl)
  have hlt_eq : ∀ n : ℕ, { b | (n : ℕ∞) < T b } = { b | bernoulliCount n b < N } := by
    intro n
    have h := hset_ge (n + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h]
    ext b
    simp only [Set.mem_ofPred_eq]
    exact enat_natCast_lt_iff_succ_le n (T b)
  have htsum_enn : ∑' n : ℕ, (bernoulliSeqMeasure p) { b | (n : ℕ∞) < T b } =
      ENNReal.ofReal ((N : ℝ) / p) := by
    simp_rw [hlt_eq]
    exact tsum_measure_bernoulliCount_lt hp₀ hp₁ N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE_gt : 1 < E := by
    have h1 : (1 : ℝ) < (N : ℝ) / p := by
      rw [one_lt_div hp₀]
      exact lt_of_lt_of_le hp₁ (Nat.one_le_cast.mpr hN)
    exact lt_of_lt_of_le h1 hE
  set k₀ : ℕ := Nat.ceil (2 * E)
  have hk₀_ge_ceil : 2 * E ≤ (k₀ : ℝ) := Nat.le_ceil (2 * E)
  have hk₀_gt2 : (2 : ℝ) < k₀ := lt_of_lt_of_le (by linarith) hk₀_ge_ceil
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk₀_gt2
    linarith
  have hN_lt_k₀ : N < k₀ := by
    rw [← @Nat.cast_lt ℝ]
    have h1 : (N : ℝ) < (N : ℝ) / p := by
      rw [lt_div_iff₀ hp₀]
      exact mul_lt_of_lt_one_right hN_pos hp₁
    linarith
  have hbase : (bernoulliSeqMeasure p).real { b | (k₀ : ℕ∞) ≤ T b } ≤ 1 / 2 := by
    have hmarkov : (k₀ : ℝ≥0∞) * (bernoulliSeqMeasure p) { b | (k₀ : ℕ∞) ≤ T b } ≤
        ∫⁻ b, (T b : ℝ≥0∞) ∂(bernoulliSeqMeasure p) := by
      have hmeas_k₀ : MeasurableSet { b | (k₀ : ℕ∞) ≤ T b } := by
        change MeasurableSet (firstHitENat Q ⁻¹' Set.Ici (k₀ : ℕ∞))
        exact (measurable_firstHitENat hQ_meas) MeasurableSet.of_discrete
      rw [← lintegral_indicator_const hmeas_k₀ (k₀ : ℝ≥0∞)]
      refine lintegral_mono fun b => ?_
      by_cases hb : (k₀ : ℕ∞) ≤ T b
      · have hb' : b ∈ { b | (k₀ : ℕ∞) ≤ T b } := hb
        rw [Set.indicator_of_mem hb']
        exact ENat.toENNReal_mono hb
      · have hb' : b ∉ { b | (k₀ : ℕ∞) ≤ T b } := hb
        rw [Set.indicator_of_notMem hb']
        exact bot_le
    have hlint_eq : ∫⁻ b, (T b : ℝ≥0∞) ∂(bernoulliSeqMeasure p) = ENNReal.ofReal ((N : ℝ) / p) := by
      rw [lintegral_firstHitENat_eq_tsum _ hQ_meas, htsum_enn]
    have hle_E : (k₀ : ℝ≥0∞) * (bernoulliSeqMeasure p) { b | (k₀ : ℕ∞) ≤ T b } ≤
        ENNReal.ofReal E :=
      hmarkov.trans (hlint_eq ▸ ENNReal.ofReal_le_ofReal hE)
    have hreal_le : (k₀ : ℝ) * (bernoulliSeqMeasure p).real { b | (k₀ : ℕ∞) ≤ T b } ≤ E := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_E
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at h1
      exact h1
    have hk₀_pos_real : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀_pos
    rw [← le_div_iff₀' hk₀_pos_real] at hreal_le
    have hdiv : E / (k₀ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk₀_pos_real (by norm_num)]
      linarith
    exact hreal_le.trans hdiv
  let q : ℕ → ℝ := fun n => (bernoulliSeqMeasure p).real { b | T b = (n : ℕ∞) }
  have hq_formula : ∀ n : ℕ, 1 ≤ n →
      q n = p * ((Nat.choose (n - 1) (N - 1) : ℝ) * p ^ (N - 1) *
        (1 - p) ^ ((n - 1) - (N - 1))) := by
    intro n hn
    have hmeas_eq : MeasurableSet { b | T b = (n : ℕ∞) } :=
      (measurable_firstHitENat hQ_meas) (measurableSet_singleton _)
    have hmeas_cnt : MeasurableSet { b | bernoulliCount (n - 1) b = N - 1 } :=
      (measurable_bernoulliCount (n - 1)) (measurableSet_singleton _)
    rw [← prob_bernoulliCount_eq hp₀.le hp₁.le (n - 1) (N - 1)]
    simp only [q]
    rw [bernoulliSeqMeasure_def, infinitePi_real_apply_eq_integral_update _ (n - 1) hmeas_eq]
    have hpt : ∀ b : ℕ → Bool,
        (bernoulliBoolMeasure p).real
          { w | Function.update b (n - 1) w ∈ { b | T b = (n : ℕ∞) } } =
          { b | bernoulliCount (n - 1) b = N - 1 }.indicator (fun _ => p) b := by
      intro b
      have hiff : ∀ w : Bool, T (Function.update b (n - 1) w) = (n : ℕ∞) ↔
          bernoulliCount (n - 1) b = N - 1 ∧ w = true := by
        intro w
        simp only [T, firstHitENat_eq_coe_iff, Q]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
        change (N ≤ bernoulliCount (m + 1) (Function.update b m w) ∧
            ∀ j < m + 1, ¬ N ≤ bernoulliCount j (Function.update b m w)) ↔
          bernoulliCount m b = N - 1 ∧ w = true
        rw [bernoulliCount_succ, bernoulliCount_update_of_le le_rfl, Function.update_self]
        have hlt_iff : (∀ j < m + 1, ¬ N ≤ bernoulliCount j (Function.update b m w)) ↔
            bernoulliCount m b < N := by
          constructor
          · intro hall
            have h1 := hall m (Nat.lt_succ_self m)
            rw [bernoulliCount_update_of_le le_rfl] at h1
            exact lt_of_not_ge h1
          · intro hlt j hj
            have hj_le : j ≤ m := Nat.le_of_lt_succ hj
            rw [bernoulliCount_update_of_le hj_le]
            exact not_le_of_gt (lt_of_le_of_lt (bernoulliCount_mono b hj_le) hlt)
        rw [hlt_iff]
        cases w
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, and_false, iff_false, not_and]
          exact fun h1 h2 => absurd (h1.trans_lt h2) (lt_irrefl _)
        · simp only [↓reduceIte, and_true]
          constructor <;> intro h <;> omega
      have hset : { w | Function.update b (n - 1) w ∈ { b | T b = (n : ℕ∞) } } =
          if bernoulliCount (n - 1) b = N - 1 then {true} else ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq]
        rw [hiff]
        split_ifs with h <;> simp [h]
      rw [hset]
      split_ifs with h
      · have hb : b ∈ { b | bernoulliCount (n - 1) b = N - 1 } := h
        rw [bernoulliBoolMeasure_real_singleton_true hp₀.le, Set.indicator_of_mem hb]
      · have hb : b ∉ { b | bernoulliCount (n - 1) b = N - 1 } := h
        rw [Set.indicator_of_notMem hb, measureReal_empty]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_indicator_const _ hmeas_cnt,
      smul_eq_mul, mul_comm]
  set r : ℝ := 1 / (1 + (1 / 2) * (p / (1 - p)))
  have hr_nonneg : 0 ≤ r := by positivity
  have hq_ratio : ∀ n : ℕ, k₀ ≤ n → q (n + 1) ≤ r * q n := by
    intro n hn
    have hn_ge1 : 1 ≤ n := le_trans hk₀_pos hn
    have hN_lt_n : N < n := lt_of_lt_of_le hN_lt_k₀ hn
    rw [hq_formula (n + 1) (Nat.le_add_left 1 n), hq_formula n hn_ge1]
    simp only [Nat.add_sub_cancel]
    have hexp : n - (N - 1) = ((n - 1) - (N - 1)) + 1 := by omega
    have hchoose : ((n - (N - 1) : ℕ) : ℝ) * (Nat.choose n (N - 1) : ℝ) =
        (n : ℝ) * (Nat.choose (n - 1) (N - 1) : ℝ) := by
      exact_mod_cast (by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_ge1)
        have h1 := Nat.choose_mul_succ_eq a (N - 1)
        change (a + 1 - (N - 1)) * (a + 1).choose (N - 1) =
          (a + 1) * (a + 1 - 1).choose (N - 1)
        have hsub1 : a + 1 - 1 = a := Nat.add_sub_cancel a 1
        rw [hsub1, mul_comm (a + 1 - (N - 1)) _, ← h1, mul_comm] :
        (n - (N - 1)) * Nat.choose n (N - 1) = n * Nat.choose (n - 1) (N - 1))
    have hsub_pos : (0 : ℝ) < (n - (N - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
    have hden_pos : 0 < 1 + (1 / 2) * (p / (1 - p)) := by positivity
    have hcommon_nonneg : 0 ≤ p * ((Nat.choose (n - 1) (N - 1) : ℝ) * p ^ (N - 1) *
        (1 - p) ^ ((n - 1) - (N - 1))) := by
      refine mul_nonneg hp₀.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀.le _))
        (pow_nonneg h1p_pos.le _))
    have hstep_eq : p * ((Nat.choose n (N - 1) : ℝ) * p ^ (N - 1) * (1 - p) ^ (n - (N - 1))) =
        ((n : ℝ) * (1 - p) / (n - (N - 1) : ℕ)) *
          (p * ((Nat.choose (n - 1) (N - 1) : ℝ) * p ^ (N - 1) *
            (1 - p) ^ ((n - 1) - (N - 1)))) := by
      have hpow : (1 - p) ^ (n - (N - 1)) = (1 - p) ^ ((n - 1) - (N - 1)) * (1 - p) := by
        rw [hexp, pow_succ]
      have hch_eq : (Nat.choose n (N - 1) : ℝ) =
          (n : ℝ) * (Nat.choose (n - 1) (N - 1) : ℝ) / (n - (N - 1) : ℕ) := by
        rw [eq_div_iff hsub_pos.ne', mul_comm]
        exact hchoose
      rw [hpow, hch_eq]
      ring
    rw [hstep_eq]
    refine mul_le_mul_of_nonneg_right ?_ hcommon_nonneg
    rw [div_le_div_iff₀ hsub_pos hden_pos, one_mul]
    have hnp : 2 * (N : ℝ) ≤ (n : ℝ) * p := by
      have h2E : 2 * E ≤ (n : ℝ) := hk₀_ge_ceil.trans (Nat.cast_le.mpr hn)
      have h2Np : 2 * (N : ℝ) ≤ 2 * E * p := by
        have := mul_le_mul_of_nonneg_right hE hp₀.le
        rw [div_mul_cancel₀ _ hp₀.ne'] at this
        linarith
      nlinarith
    have hsub_cast : ((n - (N - 1) : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) + 1 := by
      have h1 : N - 1 ≤ n := by omega
      have h2 : 1 ≤ N := hN
      rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
      ring
    have hprod_id : (n : ℝ) * (1 - p) * (1 + (1 / 2) * (p / (1 - p))) =
        (n : ℝ) - (1 / 2) * ((n : ℝ) * p) := by
      field_simp [h1p_pos.ne']
      ring
    rw [hsub_cast, hprod_id]
    linarith
  have htail_sum : ∀ m : ℕ, Summable (fun j : ℕ => q (m + j)) ∧
      (bernoulliSeqMeasure p).real { b | (m : ℕ∞) ≤ T b } = ∑' j : ℕ, q (m + j) := by
    intro m
    have hae_fin : (bernoulliSeqMeasure p) { b | T b = ⊤ } = 0 := by
      have htsum_lt : ∑' n : ℕ, (bernoulliSeqMeasure p) { b | (n : ℕ∞) < T b } < ⊤ := by
        rw [htsum_enn]
        exact ENNReal.ofReal_lt_top
      have hae := ae_ne_top_of_tsum_lt_top (bernoulliSeqMeasure p) htsum_lt
      rw [ae_iff] at hae
      simpa using hae
    have hpart : { b | (m : ℕ∞) ≤ T b } =
        { b | T b = ⊤ } ∪ ⋃ j : ℕ, { b | T b = ((m + j : ℕ) : ℕ∞) } := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
      cases hTb : T b with
      | top => simp
      | coe a =>
        simp only [Nat.cast_le, ENat.natCast_ne_top, Nat.cast_inj, false_or]
        exact ⟨fun hma => ⟨a - m, (Nat.add_sub_of_le hma).symm⟩,
          fun ⟨j, hj⟩ => hj ▸ Nat.le_add_right m j⟩
    have hmeas_top : MeasurableSet { b | T b = ⊤ } :=
      (measurable_firstHitENat hQ_meas) (measurableSet_singleton _)
    have hmeas_j : ∀ j : ℕ, MeasurableSet { b | T b = ((m + j : ℕ) : ℕ∞) } := fun j =>
      (measurable_firstHitENat hQ_meas) (measurableSet_singleton _)
    have hdisj_j :
        Pairwise (Function.onFun Disjoint fun j : ℕ => { b | T b = ((m + j : ℕ) : ℕ∞) }) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro b hi hj
      rw [Set.mem_ofPred_eq] at hi hj
      have hcast : ((m + i : ℕ) : ℕ∞) = ((m + j : ℕ) : ℕ∞) := hi.symm.trans hj
      exact hij (by exact_mod_cast Nat.add_left_cancel (Nat.cast_injective hcast))
    have hdisj_top : Disjoint { b | T b = ⊤ } (⋃ j : ℕ, { b | T b = ((m + j : ℕ) : ℕ∞) }) := by
      rw [Set.disjoint_left]
      intro b htop hj
      rw [Set.mem_ofPred_eq] at htop
      rw [Set.mem_iUnion] at hj
      rcases hj with ⟨j, hj⟩
      rw [Set.mem_ofPred_eq, htop] at hj
      exact ENat.top_ne_natCast _ hj
    have henn_eq : (bernoulliSeqMeasure p) { b | (m : ℕ∞) ≤ T b } =
        ∑' j : ℕ, (bernoulliSeqMeasure p) { b | T b = ((m + j : ℕ) : ℕ∞) } := by
      rw [hpart, measure_union hdisj_top (MeasurableSet.iUnion hmeas_j), hae_fin, zero_add,
        measure_iUnion hdisj_j hmeas_j]
    have hfin_j : ∀ j : ℕ, (bernoulliSeqMeasure p) { b | T b = ((m + j : ℕ) : ℕ∞) } ≠ ⊤ :=
      fun j => measure_ne_top _ _
    have hsumm_enn : Summable (fun j : ℕ =>
        ((bernoulliSeqMeasure p) { b | T b = ((m + j : ℕ) : ℕ∞) }).toReal) := by
      refine ENNReal.summable_toReal ?_
      rw [← henn_eq]
      exact measure_ne_top _ _
    refine ⟨hsumm_enn, ?_⟩
    simp only [Measure.real, q]
    rw [henn_eq, ENNReal.tsum_toReal_eq hfin_j]
  have hind : ∀ d : ℕ, (bernoulliSeqMeasure p).real { b | ((k₀ + d : ℕ) : ℕ∞) ≤ T b } ≤
      (1 / 2) * r ^ d := by
    intro d
    induction d with
    | zero =>
      simpa using hbase
    | succ d ihd =>
      obtain ⟨hsumm0, heq0⟩ := htail_sum (k₀ + d)
      obtain ⟨hsumm1, heq1⟩ := htail_sum (k₀ + d + 1)
      have hadd : k₀ + (d + 1) = k₀ + d + 1 := (add_assoc k₀ d 1).symm
      rw [hadd, heq1]
      have hterm : ∀ j : ℕ, q (k₀ + d + 1 + j) ≤ r * q (k₀ + d + j) := by
        intro j
        have h1 : k₀ + d + 1 + j = (k₀ + d + j) + 1 := by omega
        rw [h1]
        exact hq_ratio (k₀ + d + j) (by omega)
      calc ∑' j : ℕ, q (k₀ + d + 1 + j)
          ≤ ∑' j : ℕ, r * q (k₀ + d + j) :=
            Summable.tsum_le_tsum hterm hsumm1 (hsumm0.mul_left r)
        _ = r * ∑' j : ℕ, q (k₀ + d + j) := tsum_mul_left
        _ = r * (bernoulliSeqMeasure p).real { b | ((k₀ + d : ℕ) : ℕ∞) ≤ T b } := by rw [heq0]
        _ ≤ r * ((1 / 2) * r ^ d) := mul_le_mul_of_nonneg_left ihd hr_nonneg
        _ = (1 / 2) * r ^ (d + 1) := by rw [pow_succ']; ring
  have hk₀_le_k : k₀ ≤ k := Nat.ceil_le.mpr hk
  rw [hset_ge k]
  have hkd : k = k₀ + (k - k₀) := (Nat.add_sub_of_le hk₀_le_k).symm
  conv_lhs => rw [hkd]
  exact hind (k - k₀)

/-! ### General Stochastic Dominance and Hitting-Time Bounds -/

/-- General stochastic dominance theorem: an adapted nondecreasing counter `Z` with sub-threshold
stagnation probability at most `1 - p` dominates the compound Bernoulli process `bernoulliCount`. -/
theorem stochDom_adapted_counter {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    (ν : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Z : ℕ → (Π n, W n) → ℕ) (M_star : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_dep : ∀ k ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → Z k ω₁ = Z k ω₂)
    (hZ_mono : ∀ k ω, Z k ω ≤ Z (k + 1) ω)
    (hZ_prob : ∀ k ω, Z k ω < M_star →
      (ν k).real { w | Z (k + 1) (Function.update ω k w) = Z k ω } ≤ 1 - p) :
    ∀ k m, m < M_star →
      (Measure.infinitePi ν).real { ω | Z k ω ≤ m } ≤
        (bernoulliSeqMeasure p).real { b | bernoulliCount k b ≤ m } := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀ hp₁
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀ hp₁
  intro k
  induction k with
  | zero =>
    intro m _hm
    have huniv : { b | bernoulliCount 0 b ≤ m } = Set.univ := by ext b; simp
    rw [huniv, probReal_univ (μ := bernoulliSeqMeasure p)]
    exact measureReal_le_one
  | succ k ih =>
    intro m hm
    have hmeas_succ : MeasurableSet { ω | Z (k + 1) ω ≤ m } :=
      (hZ_meas (k + 1)) measurableSet_Iic
    have hmeas_k : MeasurableSet { ω | Z k ω ≤ m } :=
      (hZ_meas k) measurableSet_Iic
    rw [infinitePi_real_apply_eq_integral_update ν k hmeas_succ]
    have hdep_upd : ∀ ω (w : W k), Z k (Function.update ω k w) = Z k ω := by
      intro ω w
      refine hZ_dep k (Function.update ω k w) ω fun j hj => ?_
      exact Function.update_of_ne (Nat.ne_of_lt hj) w ω
    cases m with
    | zero =>
      have hpt : ∀ ω,
          (ν k).real { w | Z (k + 1) (Function.update ω k w) ≤ 0 } ≤
            { ω | Z k ω ≤ 0 }.indicator (fun _ => 1 - p) ω := by
        intro ω
        by_cases h0 : Z k ω ≤ 0
        · have hlt : Z k ω < M_star := h0.trans_lt hm
          have hsub : { w | Z (k + 1) (Function.update ω k w) ≤ 0 } ⊆
              { w | Z (k + 1) (Function.update ω k w) = Z k ω } := by
            intro w hw
            rw [Set.mem_ofPred_eq] at hw ⊢
            have hle : Z k ω ≤ Z (k + 1) (Function.update ω k w) :=
              (hdep_upd ω w) ▸ hZ_mono k (Function.update ω k w)
            omega
          have hmem : ω ∈ { ω | Z k ω ≤ 0 } := h0
          rw [Set.indicator_of_mem hmem]
          exact (measureReal_mono hsub).trans (hZ_prob k ω hlt)
        · have hempty : { w | Z (k + 1) (Function.update ω k w) ≤ 0 } = ∅ := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            have hle : Z k ω ≤ Z (k + 1) (Function.update ω k w) :=
              (hdep_upd ω w) ▸ hZ_mono k (Function.update ω k w)
            omega
          have hnmem : ω ∉ { ω | Z k ω ≤ 0 } := h0
          rw [hempty, measureReal_empty, Set.indicator_of_notMem hnmem]
      have hint_lhs := integrable_measureReal_update ν k hmeas_succ
      have hint_rhs : Integrable ({ ω | Z k ω ≤ 0 }.indicator (fun _ => 1 - p))
          (Measure.infinitePi ν) :=
        (integrable_const (1 - p)).indicator hmeas_k
      refine (integral_mono hint_lhs hint_rhs hpt).trans ?_
      rw [integral_indicator_const _ hmeas_k, smul_eq_mul, mul_comm,
        prob_bernoulliCount_le_zero hp₀ hp₁ k]
      exact mul_le_mul_of_nonneg_left (ih 0 hm) (sub_nonneg.mpr hp₁)
    | succ m =>
      have hmeas_pred : MeasurableSet { ω | Z k ω ≤ m } :=
        (hZ_meas k) measurableSet_Iic
      have hpt : ∀ ω,
          (ν k).real { w | Z (k + 1) (Function.update ω k w) ≤ m + 1 } ≤
            { ω | Z k ω ≤ m }.indicator (fun _ => p) ω +
              { ω | Z k ω ≤ m + 1 }.indicator (fun _ => 1 - p) ω := by
        intro ω
        by_cases h1 : Z k ω ≤ m
        · have h2 : Z k ω ≤ m + 1 := Nat.le_succ_of_le h1
          have hm1 : ω ∈ { ω | Z k ω ≤ m } := h1
          have hm2 : ω ∈ { ω | Z k ω ≤ m + 1 } := h2
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, add_sub_cancel]
          exact measureReal_le_one
        · by_cases h2 : Z k ω ≤ m + 1
          · have hlt : Z k ω < M_star := h2.trans_lt hm
            have hsub : { w | Z (k + 1) (Function.update ω k w) ≤ m + 1 } ⊆
                { w | Z (k + 1) (Function.update ω k w) = Z k ω } := by
              intro w hw
              rw [Set.mem_ofPred_eq] at hw ⊢
              have hle : Z k ω ≤ Z (k + 1) (Function.update ω k w) :=
                (hdep_upd ω w) ▸ hZ_mono k (Function.update ω k w)
              omega
            have hm1 : ω ∉ { ω | Z k ω ≤ m } := h1
            have hm2 : ω ∈ { ω | Z k ω ≤ m + 1 } := h2
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add]
            exact (measureReal_mono hsub).trans (hZ_prob k ω hlt)
          · have hempty : { w | Z (k + 1) (Function.update ω k w) ≤ m + 1 } = ∅ := by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              have hle : Z k ω ≤ Z (k + 1) (Function.update ω k w) :=
                (hdep_upd ω w) ▸ hZ_mono k (Function.update ω k w)
              omega
            have hm1 : ω ∉ { ω | Z k ω ≤ m } := h1
            have hm2 : ω ∉ { ω | Z k ω ≤ m + 1 } := h2
            rw [hempty, measureReal_empty, Set.indicator_of_notMem hm1,
              Set.indicator_of_notMem hm2, add_zero]
      have hint_lhs := integrable_measureReal_update ν k hmeas_succ
      have hint_rhs : Integrable
          (fun ω => { ω | Z k ω ≤ m }.indicator (fun _ => p) ω +
            { ω | Z k ω ≤ m + 1 }.indicator (fun _ => 1 - p) ω)
          (Measure.infinitePi ν) :=
        ((integrable_const p).indicator hmeas_pred).add
          ((integrable_const (1 - p)).indicator hmeas_k)
      refine (integral_mono hint_lhs hint_rhs hpt).trans ?_
      rw [integral_add ((integrable_const p).indicator hmeas_pred)
          ((integrable_const (1 - p)).indicator hmeas_k),
        integral_indicator_const _ hmeas_pred, integral_indicator_const _ hmeas_k,
        smul_eq_mul, smul_eq_mul, mul_comm _ p, mul_comm _ (1 - p),
        prob_bernoulliCount_le_succ hp₀ hp₁ k (Nat.le_add_left 1 m)]
      simp only [Nat.add_sub_cancel]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih m (Nat.lt_of_succ_lt hm)) hp₀)
        (mul_le_mul_of_nonneg_left (ih (m + 1) hm) (sub_nonneg.mpr hp₁))

/-- Almost-sure finiteness, expectation, and geometric tail concentration bounds for the first
hitting time `firstHitENat Q` dominated by an adapted monotone counter `Z`. -/
theorem hittingTime_bounds_of_adapted_counter {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    (ν : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Z : ℕ → (Π n, W n) → ℕ) (M_star : ℕ) (hM : 1 ≤ M_star)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {E : ℝ} (hE : (M_star : ℝ) / p ≤ E)
    (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_dep : ∀ k ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → Z k ω₁ = Z k ω₂)
    (hZ_mono : ∀ k ω, Z k ω ≤ Z (k + 1) ω)
    (hZ_prob : ∀ k ω, Z k ω < M_star →
      (ν k).real { w | Z (k + 1) (Function.update ω k w) = Z k ω } ≤ 1 - p)
    (Q : ℕ → (Π n, W n) → Prop)
    (hQ_meas : ∀ k, MeasurableSet { ω | Q k ω })
    (hQ_dom : ∀ k ω, (∀ j ≤ k, ¬ Q j ω) → Z k ω < M_star) :
    (∀ᵐ ω ∂(Measure.infinitePi ν), firstHitENat Q ω ≠ ⊤) ∧
    (∫⁻ ω, (firstHitENat Q ω : ℝ≥0∞) ∂(Measure.infinitePi ν) ≤ ENNReal.ofReal E) ∧
    (∫ ω, ((firstHitENat Q ω).toNat : ℝ) ∂(Measure.infinitePi ν) ≤ E) ∧
    (∀ k : ℕ, 2 * E ≤ k →
      (Measure.infinitePi ν).real { ω | firstHitENat Q ω = k } ≤
        (1 / 2) * (1 / (1 + (1 / 2) * (p / (1 - p)))) ^ (k - Nat.ceil (2 * E))) := by
  have hprob1 := isProbabilityMeasure_bernoulliBoolMeasure hp₀.le hp₁.le
  have hprob2 := isProbabilityMeasure_bernoulliSeqMeasure hp₀.le hp₁.le
  have hE_pos : 0 < E := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hM) hp₀) hE
  have hdom_all : ∀ k : ℕ,
      (Measure.infinitePi ν).real { ω | Z k ω ≤ M_star - 1 } ≤
        (bernoulliSeqMeasure p).real { b | bernoulliCount k b < M_star } := by
    intro k
    have hset : { b | bernoulliCount k b < M_star } = { b | bernoulliCount k b ≤ M_star - 1 } := by
      ext b
      simp only [Set.mem_ofPred_eq]
      omega
    rw [hset]
    exact stochDom_adapted_counter ν Z M_star hp₀.le hp₁.le hZ_meas hZ_dep hZ_mono hZ_prob
      k (M_star - 1) (Nat.sub_lt hM Nat.one_pos)
  have htail_le : ∑' k : ℕ, (Measure.infinitePi ν) { ω | (k : ℕ∞) < firstHitENat Q ω } ≤
      ENNReal.ofReal E := by
    have hle_k : ∀ k : ℕ, (Measure.infinitePi ν) { ω | (k : ℕ∞) < firstHitENat Q ω } ≤
        (bernoulliSeqMeasure p) { b | bernoulliCount k b < M_star } := by
      intro k
      have hsub : { ω | (k : ℕ∞) < firstHitENat Q ω } ⊆ { ω | Z k ω ≤ M_star - 1 } := by
        intro ω hω
        rw [Set.mem_ofPred_eq, lt_firstHitENat_iff] at hω
        rw [Set.mem_ofPred_eq]
        exact Nat.le_sub_one_of_lt (hQ_dom k ω hω)
      have hm1 : (Measure.infinitePi ν) { ω | (k : ℕ∞) < firstHitENat Q ω } ≤
          (Measure.infinitePi ν) { ω | Z k ω ≤ M_star - 1 } :=
        measure_mono hsub
      refine hm1.trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.infinitePi ν) _),
        ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliSeqMeasure p) _)]
      exact ENNReal.ofReal_le_ofReal (hdom_all k)
    refine (tsum_le_tsum hle_k).trans ?_
    rw [tsum_measure_bernoulliCount_lt hp₀ hp₁ M_star]
    exact ENNReal.ofReal_le_ofReal hE
  have htsum_lt_top :
      ∑' k : ℕ, (Measure.infinitePi ν) { ω | (k : ℕ∞) < firstHitENat Q ω } < ⊤ :=
    lt_of_le_of_lt htail_le ENNReal.ofReal_lt_top
  refine ⟨ae_ne_top_of_tsum_lt_top (Measure.infinitePi ν) htsum_lt_top, ?_,
    integral_toNat_firstHitENat_le (Measure.infinitePi ν) hE_pos.le htail_le, ?_⟩
  · rw [lintegral_firstHitENat_eq_tsum (Measure.infinitePi ν) hQ_meas]
    exact htail_le
  · intro k hk
    have hk_ge1 : 1 ≤ k := by
      have h1 : (1 : ℝ) < (M_star : ℝ) / p := by
        rw [one_lt_div hp₀]
        exact lt_of_lt_of_le hp₁ (Nat.one_le_cast.mpr hM)
      have hk_gt2 : (2 : ℝ) < k := by linarith
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.cast_zero] at hk_gt2
      linarith
    have hsub : { ω | firstHitENat Q ω = (k : ℕ∞) } ⊆ { ω | Z (k - 1) ω ≤ M_star - 1 } := by
      intro ω hω
      rw [Set.mem_ofPred_eq, firstHitENat_eq_coe_iff] at hω
      rw [Set.mem_ofPred_eq]
      refine Nat.le_sub_one_of_lt (hQ_dom (k - 1) ω fun j hj => ?_)
      exact hω.2 j (lt_of_le_of_lt hj (Nat.sub_lt hk_ge1 Nat.one_pos))
    calc (Measure.infinitePi ν).real { ω | firstHitENat Q ω = (k : ℕ∞) }
        ≤ (Measure.infinitePi ν).real { ω | Z (k - 1) ω ≤ M_star - 1 } :=
          measureReal_mono hsub
      _ ≤ (bernoulliSeqMeasure p).real { b | bernoulliCount (k - 1) b < M_star } :=
          hdom_all (k - 1)
      _ ≤ (1 / 2) * (1 / (1 + (1 / 2) * (p / (1 - p)))) ^ (k - Nat.ceil (2 * E)) :=
          prob_bernoulliCount_lt_concentration hp₀ hp₁ hM hE hk

end Papers.arxiv_2108_12029
