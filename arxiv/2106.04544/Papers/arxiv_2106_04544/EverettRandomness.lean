module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.EverettLimiting
public import Mathlib.Probability.ProductMeasure

/-!
# Everett's Randomness Theorem for Hyperfinite Spin Measurements

Formalizes Everett's randomness theorem for repeated hyperfinite spin measurements under
standard Lean axioms:

* `Papers.arxiv_2106_04544.spinRestrictionMap`: the restriction map from hyperfinite binary
  branches in `*(ℕ → Bool)` to standard infinite binary sequences `ℕ → Bool`, together with its
  Loeb measurability (`measurable_spinRestrictionMap`).
* `Papers.arxiv_2106_04544.spinBernoulliMeasure` and
  `Papers.arxiv_2106_04544.spinProductMeasure`: the Born Bernoulli probability measure on
  `Bool` and its infinite product measure on `ℕ → Bool`.
* `Papers.arxiv_2106_04544.map_spinRestrictionMap_everettSpinLoebMeasure`: the pushforward
  of the hyperfinite spin Loeb measure along the restriction map equals `spinProductMeasure`.
* `Papers.arxiv_2106_04544.everett_hyperfinite_spin_randomness_null`,
  `Papers.arxiv_2106_04544.noAtoms_spinProductMeasure`, and
  `Papers.arxiv_2106_04544.everett_hyperfinite_spin_randomness_countable`: preimages of
  product-null sets (and in particular countable sets of nonrandom sequences when `α ≠ 0` and
  `β ≠ 0`) have Loeb measure zero.
* `Papers.arxiv_2106_04544.everett_spin_randomness_witness`: unconditional non-degenerate
  instantiation on `ℕ` with `Ultrafilter.of atTop`, `K = id`, and `α = β = 1 / √2`.
-/

public section

namespace Papers.arxiv_2106_04544

open Filter MeasureTheory Topology
open scoped ENNReal

universe u

variable {I : Type u}

section EverettRandomness

/-! ### Restriction map from hyperfinite branches to standard binary sequences -/

/-- Restriction map sending a hyperfinite binary sequence in `*(ℕ → Bool)` to its standard
initial segment in `ℕ → Bool`, determined coordinatewise by the ultrafilter `U`. -/
noncomputable def spinRestrictionMap (U : Ultrafilter I) :
    Germ U.toFilter (ℕ → Bool) → (ℕ → Bool) :=
  fun x k ↦
    @decide
      (Germ.liftOn x (fun f ↦ ∀ᶠ i in U.toFilter, f i k = true) (by
        intro f g hfg
        exact propext
          ⟨fun hf ↦ (hf.and hfg).mono fun _ ⟨h1, h2⟩ ↦ by rw [← h2]; exact h1,
           fun hg ↦ (hg.and hfg).mono fun _ ⟨h1, h2⟩ ↦ by rw [h2]; exact h1⟩))
      (Classical.dec _)

/-- Coordinatewise characterization of `spinRestrictionMap` taking the value `true`. -/
theorem spinRestrictionMap_coe_eq_true_iff (U : Ultrafilter I) (f : I → ℕ → Bool) (k : ℕ) :
    spinRestrictionMap U (f : Germ U.toFilter (ℕ → Bool)) k = true ↔
      ∀ᶠ i in U.toFilter, f i k = true := by
  dsimp only [spinRestrictionMap]
  rw [@decide_eq_true_eq _ (Classical.dec _)]
  rfl

/-- Coordinatewise characterization of `spinRestrictionMap` taking the value `false`. -/
theorem spinRestrictionMap_coe_eq_false_iff (U : Ultrafilter I) (f : I → ℕ → Bool) (k : ℕ) :
    spinRestrictionMap U (f : Germ U.toFilter (ℕ → Bool)) k = false ↔
      ∀ᶠ i in U.toFilter, f i k = false := by
  rw [Bool.eq_false_iff, ne_eq, spinRestrictionMap_coe_eq_true_iff]
  constructor
  · intro hnot
    exact (U.frequently_iff_eventually.mp (Filter.not_eventually.mp hnot)).mono
      fun i hi ↦ Bool.eq_false_iff.mpr hi
  · intro hf ht
    obtain ⟨i, h1, h2⟩ := (ht.and hf).exists
    rw [h1] at h2
    exact Bool.noConfusion h2

/-- Coordinatewise characterization of `spinRestrictionMap` on any `b : Bool`. -/
@[simp]
theorem spinRestrictionMap_coe_eq_iff (U : Ultrafilter I) (f : I → ℕ → Bool) (k : ℕ) (b : Bool) :
    spinRestrictionMap U (f : Germ U.toFilter (ℕ → Bool)) k = b ↔
      ∀ᶠ i in U.toFilter, f i k = b := by
  cases b
  · exact spinRestrictionMap_coe_eq_false_iff U f k
  · exact spinRestrictionMap_coe_eq_true_iff U f k

private lemma spinRestrictionMap_preimage_eval (U : Ultrafilter I) (k : ℕ) (S : Set Bool) :
    (fun x ↦ spinRestrictionMap U x k) ⁻¹' S =
      Ultrafilter.InternalSet.toSet U
        ((fun _ : I ↦ {f : ℕ → Bool | f k ∈ S}) : U.InternalSet (ℕ → Bool)) := by
  ext x
  refine Germ.inductionOn x fun f ↦ ?_
  rw [Set.mem_preimage, Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe]
  set b := spinRestrictionMap U (f : Germ U.toFilter (ℕ → Bool)) k
  have hb : ∀ᶠ i in U.toFilter, f i k = b :=
    (spinRestrictionMap_coe_eq_iff U f k b).mp rfl
  constructor
  · intro hS
    exact hb.mono fun i hi ↦ by change f i k ∈ S; rw [hi]; exact hS
  · intro hmem
    obtain ⟨i, hi1, hi2⟩ := (hb.and hmem).exists
    rw [← hi1]
    exact hi2

private lemma spinRestrictionMap_preimage_pi (U : Ultrafilter I) (s : Finset ℕ)
    (t : ℕ → Set Bool) :
    spinRestrictionMap U ⁻¹' Set.pi (s : Set ℕ) t =
      Ultrafilter.InternalSet.toSet U
        ((fun _ : I ↦ Set.pi (s : Set ℕ) t) : U.InternalSet (ℕ → Bool)) := by
  ext x
  refine Germ.inductionOn x fun f ↦ ?_
  rw [Set.mem_preimage, Set.mem_pi, Ultrafilter.InternalSet.mem_toSet_iff,
    Ultrafilter.internalMem_coe]
  have hcoord : ∀ k : ℕ,
      spinRestrictionMap U (f : Germ U.toFilter (ℕ → Bool)) k ∈ t k ↔
        ∀ᶠ i in U.toFilter, f i k ∈ t k := by
    intro k
    have hmem := Set.ext_iff.mp (spinRestrictionMap_preimage_eval U k (t k))
      (f : Germ U.toFilter (ℕ → Bool))
    simpa [Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe] using hmem
  calc
    (∀ k ∈ (s : Set ℕ), spinRestrictionMap U (f : Germ U.toFilter (ℕ → Bool)) k ∈ t k)
      ↔ ∀ k ∈ s, ∀ᶠ i in U.toFilter, f i k ∈ t k := by
        simp only [Finset.mem_coe, hcoord]
    _ ↔ ∀ᶠ i in U.toFilter, ∀ k ∈ s, f i k ∈ t k :=
        (Filter.eventually_all_finset s).symm
    _ ↔ ∀ᶠ i in U.toFilter, f i ∈ Set.pi (s : Set ℕ) t := by
        simp only [Set.mem_pi, Finset.mem_coe]

/-- The restriction map `spinRestrictionMap U : *(ℕ → Bool) → (ℕ → Bool)` is measurable from
the Loeb σ-algebra to the product σ-algebra on `ℕ → Bool`. -/
theorem measurable_spinRestrictionMap (U : Ultrafilter I) :
    @Measurable (Germ U.toFilter (ℕ → Bool)) (ℕ → Bool)
      (loebMeasurableSpace U (ℕ → Bool)) MeasurableSpace.pi
      (spinRestrictionMap U) := by
  let : MeasurableSpace (Germ U.toFilter (ℕ → Bool)) := loebMeasurableSpace U (ℕ → Bool)
  rw [measurable_pi_iff]
  intro k S _
  rw [spinRestrictionMap_preimage_eval U k S]
  exact MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩

/-! ### Born Bernoulli measure and infinite product measure on `ℕ → Bool` -/

/-- Single-trial Born Bernoulli probability measure on `Bool` for the qubit state
`α |↑⟩ + β |↓⟩` with `‖α‖^2 + ‖β‖^2 = 1`. -/
@[expose] noncomputable def spinBernoulliMeasure {α β : ℂ} (_hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    Measure Bool :=
  ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac true +
    ENNReal.ofReal (‖β‖ ^ 2) • Measure.dirac false

theorem spinBernoulliMeasure_def {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    spinBernoulliMeasure hnorm =
      ENNReal.ofReal (‖α‖ ^ 2) • Measure.dirac true +
        ENNReal.ofReal (‖β‖ ^ 2) • Measure.dirac false :=
  rfl

@[simp]
theorem spinBernoulliMeasure_singleton_true {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    spinBernoulliMeasure hnorm {true} = ENNReal.ofReal (‖α‖ ^ 2) := by
  simp [spinBernoulliMeasure]

@[simp]
theorem spinBernoulliMeasure_singleton_false {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    spinBernoulliMeasure hnorm {false} = ENNReal.ofReal (‖β‖ ^ 2) := by
  simp [spinBernoulliMeasure]

private lemma spinBernoulliMeasure_apply_eq_ofReal_sum {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (S : Set Bool) :
    spinBernoulliMeasure hnorm S =
      ENNReal.ofReal (∑ b : Bool,
        by classical exact if b ∈ S then (if b then ‖α‖ ^ 2 else ‖β‖ ^ 2) else 0) := by
  classical
  rw [spinBernoulliMeasure, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete),
    Measure.dirac_apply' _ (MeasurableSet.of_discrete), Fintype.sum_bool]
  simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero, ite_true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
  all_goals simp

/-- `spinBernoulliMeasure hnorm` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_spinBernoulliMeasure {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    IsProbabilityMeasure (spinBernoulliMeasure hnorm) := by
  refine ⟨?_⟩
  rw [spinBernoulliMeasure_apply_eq_ofReal_sum hnorm Set.univ, Fintype.sum_bool]
  simp [hnorm]

/-- Infinite product Born measure on `ℕ → Bool` induced by `spinBernoulliMeasure hnorm`. -/
@[expose] noncomputable def spinProductMeasure {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    Measure (ℕ → Bool) :=
  have : IsProbabilityMeasure (spinBernoulliMeasure hnorm) :=
    isProbabilityMeasure_spinBernoulliMeasure hnorm
  Measure.infinitePi (fun _ : ℕ ↦ spinBernoulliMeasure hnorm)

theorem spinProductMeasure_def {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    let : IsProbabilityMeasure (spinBernoulliMeasure hnorm) :=
      isProbabilityMeasure_spinBernoulliMeasure hnorm
    spinProductMeasure hnorm = Measure.infinitePi (fun _ : ℕ ↦ spinBernoulliMeasure hnorm) :=
  rfl

/-- `spinProductMeasure hnorm` is a probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_spinProductMeasure {α β : ℂ}
    (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    IsProbabilityMeasure (spinProductMeasure hnorm) := by
  have : IsProbabilityMeasure (spinBernoulliMeasure hnorm) :=
    isProbabilityMeasure_spinBernoulliMeasure hnorm
  dsimp only [spinProductMeasure]
  infer_instance

/-! ### Pushforward of the hyperfinite Loeb measure equals the infinite product measure -/

private lemma padSpinBranch_injective (n : ℕ) :
    Function.Injective (padSpinBranch (n := n)) := by
  intro x y hxy
  ext j
  have h := congrFun hxy j.1
  rw [padSpinBranch_apply, padSpinBranch_apply] at h
  split_ifs at h with hlt
  · exact h
  · exact False.elim (hlt j.2)

private lemma spinStageWeight_sum_pi {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    {n : ℕ} {s : Finset ℕ} (hs : ∀ k ∈ s, k < n) (t : ℕ → Set Bool) :
    (by
      classical
      exact ∑ f ∈ (Finset.univ.image (padSpinBranch (n := n))).filter
          (· ∈ Set.pi (s : Set ℕ) t),
        spinBranchWeight α β (fun j : Fin n ↦ f j.1)) =
      ∏ k ∈ s, (by
        classical
        exact ∑ b : Bool, if b ∈ t k then (if b then ‖α‖ ^ 2 else ‖β‖ ^ 2) else 0) := by
  classical
  let w : Bool → ℝ := fun b ↦ if b then ‖α‖ ^ 2 else ‖β‖ ^ 2
  have hw_sum : ∑ b : Bool, w b = 1 := by simp [w, hnorm]
  let A : Fin n → Finset Bool := fun j ↦
    if j.1 ∈ s then Finset.univ.filter (· ∈ t j.1) else Finset.univ
  have hfilter_eq :
      (Finset.univ.image (padSpinBranch (n := n))).filter (· ∈ Set.pi (s : Set ℕ) t) =
        (Fintype.piFinset A).image (padSpinBranch (n := n)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, fun j ↦ ?_, rfl⟩
      dsimp only [A]
      split_ifs with hjs
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmem := hx j.1 (Finset.mem_coe.mpr hjs)
        rw [padSpinBranch_apply, dite_eq_left_of_eq_true (eq_true j.2)] at hmem
        exact hmem
      · exact Finset.mem_univ _
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, fun k hk ↦ ?_⟩
      have hk_lt : k < n := hs k (Finset.mem_coe.mp hk)
      have hmem := hx ⟨k, hk_lt⟩
      dsimp only [A] at hmem
      rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_coe.mp hk)))] at hmem
      rw [padSpinBranch_apply, dite_eq_left_of_eq_true (eq_true hk_lt)]
      exact (Finset.mem_filter.mp hmem).2
  rw [hfilter_eq, Finset.sum_image (fun x _ y _ h ↦ padSpinBranch_injective n h)]
  have hterm : ∀ x : Fin n → Bool,
      spinBranchWeight α β (fun j : Fin n ↦ padSpinBranch x j.1) = ∏ j : Fin n, w (x j) := by
    intro x
    have hrec : (fun j : Fin n ↦ padSpinBranch x j.1) = x := by
      ext j
      rw [padSpinBranch_apply, dite_eq_left_of_eq_true (eq_true j.2)]
    rw [hrec, spinBranchWeight_eq_prod]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum A (fun _ b ↦ w b)]
  have hprod_eq :
      (∏ j : Fin n, ∑ b ∈ A j, w b) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ∈ s), ∑ b ∈ A j, w b := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hnot : j.1 ∉ s := by
      intro hmem
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
    dsimp only [A]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
    exact hw_sum
  rw [hprod_eq]
  refine Finset.prod_bij (fun j _ ↦ j.1)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, hs k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
    (fun j hj ↦ ?_)
  have hjs : j.1 ∈ s := (Finset.mem_filter.mp hj).2
  dsimp only [A]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjs)), Finset.sum_filter]

/-- **Pushforward identification (`Everett's Randomness Theorem`)**: for an infinite hypernatural
`K ∈ *ℕ`, the pushforward of the hyperfinite spin Loeb measure along the restriction map
`spinRestrictionMap U` equals the infinite product Born measure `spinProductMeasure hnorm` on
`ℕ → Bool`. -/
theorem map_spinRestrictionMap_everettSpinLoebMeasure
    (U : Ultrafilter I) (hU : U.toFilter.IsCountablyIncomplete) {K : I →
      ℕ} (hK : Tendsto K U.toFilter atTop)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    @Measure.map (Germ U.toFilter (ℕ → Bool)) (ℕ → Bool)
      (loebMeasurableSpace U (ℕ → Bool)) MeasurableSpace.pi
      (spinRestrictionMap U) (everettSpinLoebMeasure U hU K hnorm) =
    spinProductMeasure hnorm := by
  classical
  have : IsProbabilityMeasure (spinBernoulliMeasure hnorm) :=
    isProbabilityMeasure_spinBernoulliMeasure hnorm
  rw [spinProductMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ spinBernoulliMeasure hnorm) (fun s t ht ↦ ?_)
  have hpi_meas : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k
  rw [@Measure.map_apply (Germ U.toFilter (ℕ → Bool)) (ℕ → Bool)
      (loebMeasurableSpace U (ℕ → Bool)) MeasurableSpace.pi
      (everettSpinLoebMeasure U hU K hnorm) (spinRestrictionMap U)
      (measurable_spinRestrictionMap U) (Set.pi (s : Set ℕ) t) hpi_meas]
  rw [spinRestrictionMap_preimage_pi U s t]
  let E : U.InternalSet (ℕ → Bool) :=
    ((fun _ : I ↦ Set.pi (s : Set ℕ) t) : U.InternalSet (ℕ → Bool))
  have happly := loebFintypeMeasure_internalSet U hU (spinBranchSupport K)
    (spinStageWeight K α β) (fun _ _ ↦ sq_nonneg _) (spinBranchSupport_sum K hnorm) E
  change loebFintypeMeasure U hU (spinBranchSupport K) (spinStageWeight K α β)
      (fun _ _ ↦ sq_nonneg _) (spinBranchSupport_sum K hnorm)
      (Ultrafilter.InternalSet.toSet U E) =
    ∏ k ∈ s, spinBernoulliMeasure hnorm (t k)
  rw [happly]
  let c : ℝ :=
    ∏ k ∈ s, ∑ b : Bool, if b ∈ t k then (if b then ‖α‖ ^ 2 else ‖β‖ ^ 2) else 0
  have hev_rep : ∀ᶠ i in U.toFilter, internalRep E i = Set.pi (s : Set ℕ) t :=
    Germ.coe_eq.mp (internalRep_coe E)
  have hev_K : ∀ᶠ i in U.toFilter, s.sup id + 1 ≤ K i :=
    tendsto_atTop.mp hK (s.sup id + 1)
  have hev_const : ∀ᶠ i in U.toFilter,
      (∑ f ∈ (spinBranchSupport K i).filter (· ∈ internalRep E i),
        spinStageWeight K α β i f) = c := by
    filter_upwards [hev_rep, hev_K] with i hrep hKi
    rw [hrep]
    have hs_lt : ∀ k ∈ s, k < K i := fun k hk ↦
      Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk) (Nat.lt_of_succ_le hKi)
    simpa [spinBranchSupport_def, spinStageWeight_def, c] using
      spinStageWeight_sum_pi hnorm hs_lt t
  have hlim : limUnder U.toFilter (fun i ↦
      ∑ f ∈ (spinBranchSupport K i).filter (· ∈ internalRep E i),
        spinStageWeight K α β i f) = c := by
    have htend : Tendsto (fun i ↦
        ∑ f ∈ (spinBranchSupport K i).filter (· ∈ internalRep E i),
          spinStageWeight K α β i f) U.toFilter (𝓝 c) :=
      tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨c, htend⟩) htend
  rw [hlim]
  dsimp only [c]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (spinBernoulliMeasure_apply_eq_ofReal_sum hnorm (t k)).symm
  · intro k _
    refine Finset.sum_nonneg fun b _ ↦ ?_
    split_ifs <;> positivity

/-! ### Everett's randomness theorem: null sets and countable sets -/

/-- **Everett's Randomness Theorem (null sets)**: for any `spinProductMeasure hnorm`-null set
`E ⊆ (ℕ → Bool)` (not even required to be measurable), its preimage under the restriction map
has hyperfinite spin Loeb measure `0`. -/
theorem everett_hyperfinite_spin_randomness_null
    (U : Ultrafilter I) (hU : U.toFilter.IsCountablyIncomplete) {K : I →
      ℕ} (hK : Tendsto K U.toFilter atTop)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    {E : Set (ℕ → Bool)} (hE : spinProductMeasure hnorm E = 0) :
    everettSpinLoebMeasure U hU K hnorm (spinRestrictionMap U ⁻¹' E) = 0 := by
  let : MeasurableSpace (Germ U.toFilter (ℕ → Bool)) := loebMeasurableSpace U (ℕ → Bool)
  obtain ⟨E', hsub, hE'_meas, hE'_zero⟩ := exists_measurable_superset_of_null hE
  refine measure_mono_null (Set.preimage_mono hsub) ?_
  have hmap := map_spinRestrictionMap_everettSpinLoebMeasure U hU hK hnorm
  have happly := @Measure.map_apply (Germ U.toFilter (ℕ → Bool)) (ℕ → Bool)
    (loebMeasurableSpace U (ℕ → Bool)) MeasurableSpace.pi
    (everettSpinLoebMeasure U hU K hnorm) (spinRestrictionMap U)
    (measurable_spinRestrictionMap U) E' hE'_meas
  rw [← happly, hmap, hE'_zero]

/-- When both spin amplitudes are nonzero (`α ≠ 0` and `β ≠ 0`), the infinite product Born
measure `spinProductMeasure hnorm` is atomless. -/
theorem noAtoms_spinProductMeasure {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    NullSingletonClass (spinProductMeasure hnorm) := by
  have : IsProbabilityMeasure (spinBernoulliMeasure hnorm) :=
    isProbabilityMeasure_spinBernoulliMeasure hnorm
  refine ⟨fun g ↦ ?_⟩
  set p : ℝ := max (‖α‖ ^ 2) (‖β‖ ^ 2)
  have hα_pos : 0 < ‖α‖ ^ 2 := by positivity
  have hβ_pos : 0 < ‖β‖ ^ 2 := by positivity
  have hp_lt_one : p < 1 := max_lt (by linarith) (by linarith)
  have hbound : ∀ N : ℕ, spinProductMeasure hnorm {g} ≤ (ENNReal.ofReal p) ^ N := by
    intro N
    have hsub : ({g} : Set (ℕ → Bool)) ⊆
        Set.pi ((Finset.range N : Finset ℕ) : Set ℕ) (fun k ↦ {g k}) := by
      intro x hx k _
      rw [Set.mem_singleton_iff.mp hx]
      exact Set.mem_singleton _
    calc
      spinProductMeasure hnorm {g}
        ≤ spinProductMeasure hnorm
            (Set.pi ((Finset.range N : Finset ℕ) : Set ℕ) (fun k ↦ {g k})) :=
          measure_mono hsub
      _ = ∏ k ∈ Finset.range N, spinBernoulliMeasure hnorm {g k} := by
          rw [spinProductMeasure_def]
          exact Measure.infinitePi_pi (fun _ : ℕ ↦ spinBernoulliMeasure hnorm)
            (fun k _ ↦ MeasurableSet.of_discrete)
      _ ≤ ∏ _k ∈ Finset.range N, ENNReal.ofReal p := by
          refine Finset.prod_le_prod fun k _ ↦ ?_
          cases hgk : g k
          · rw [spinBernoulliMeasure_singleton_false]
            exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
          · rw [spinBernoulliMeasure_singleton_true]
            exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = (ENNReal.ofReal p) ^ N := by
          rw [Finset.prod_const, Finset.card_range]
  have hlt1 : ENNReal.ofReal p < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hp_lt_one
  have htend : Tendsto (fun N : ℕ ↦ (ENNReal.ofReal p) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hbound))
    bot_le

/-- **Everett's Randomness Theorem (countable sets)**: when both spin amplitudes are nonzero,
the preimage of any countable set `E ⊆ (ℕ → Bool)` (such as the set of nonrandom sequences
under any countable randomness criterion) has hyperfinite spin Loeb measure `0`. -/
theorem everett_hyperfinite_spin_randomness_countable
    (U : Ultrafilter I) (hU : U.toFilter.IsCountablyIncomplete) {K : I →
      ℕ} (hK : Tendsto K U.toFilter atTop)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (hα : α ≠ 0) (hβ : β ≠ 0)
    {E : Set (ℕ → Bool)} (hE : E.Countable) :
    everettSpinLoebMeasure U hU K hnorm (spinRestrictionMap U ⁻¹' E) = 0 := by
  have : NullSingletonClass (spinProductMeasure hnorm) :=
    noAtoms_spinProductMeasure hnorm hα hβ
  exact everett_hyperfinite_spin_randomness_null U hU hK hnorm
    (hE.measure_zero (spinProductMeasure hnorm))

/-! ### Unconditional non-degenerate witness -/

private lemma countable_eventuallyConstant_bool :
    ({g : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, g n = g N} : Set (ℕ → Bool)).Countable := by
  have hsub : {g : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, g n = g N} ⊆
      ⋃ (N : ℕ), ⋃ (b : Bool), {g : ℕ → Bool | ∀ n ≥ N, g n = b} := by
    rintro g ⟨N, hN⟩
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨g N, hN⟩⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun N ↦ Set.countable_iUnion fun b ↦ ?_)
  have hinj : Function.Injective
      (fun g : {g : ℕ → Bool | ∀ n ≥ N, g n = b} ↦ (fun j : Fin N ↦ g.1 j.1)) := by
    intro g₁ g₂ h
    refine Subtype.ext (funext fun n ↦ ?_)
    by_cases hlt : n < N
    · exact congrFun h ⟨n, hlt⟩
    · rw [g₁.2 n (Nat.le_of_not_lt hlt), g₂.2 n (Nat.le_of_not_lt hlt)]
  exact Set.countable_coe_iff.mp hinj.countable

/-- Unconditional non-degenerate instantiation of Everett's randomness theorem with `I = ℕ`,
`U = Ultrafilter.of atTop`, `K = id`, and fair qubit amplitudes `α = β = 1 / √2`:
the hyperfinite spin Loeb measure has total mass `1`, pushes forward to the fair Bernoulli
infinite product measure on `ℕ → Bool`, and assigns measure `0` to the preimage of all
eventually constant sequences. -/
theorem everett_spin_randomness_witness :
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    let α : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    ∃ (hU : U.toFilter.IsCountablyIncomplete) (hnorm : ‖α‖ ^ 2 + ‖α‖ ^ 2 = 1),
      everettSpinLoebMeasure U hU id hnorm Set.univ = 1 ∧
      @Measure.map (Germ U.toFilter (ℕ → Bool)) (ℕ → Bool)
        (loebMeasurableSpace U (ℕ → Bool)) MeasurableSpace.pi
        (spinRestrictionMap U) (everettSpinLoebMeasure U hU id hnorm) =
        spinProductMeasure hnorm ∧
      spinBernoulliMeasure hnorm =
        ENNReal.ofReal (1 / 2) • Measure.dirac true +
          ENNReal.ofReal (1 / 2) • Measure.dirac false ∧
      everettSpinLoebMeasure U hU id hnorm
        (spinRestrictionMap U ⁻¹' {g : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, g n = g N}) = 0 := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let α : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hK : Tendsto (id : ℕ → ℕ) U.toFilter atTop := Ultrafilter.of_le atTop
  have hU : U.toFilter.IsCountablyIncomplete :=
    (isCountablyIncomplete_iff_exists_tendsto_atTop U).mpr ⟨id, hK⟩
  have hα_sq : ‖α‖ ^ 2 = 1 / 2 := by
    dsimp only [α]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  have hnorm : ‖α‖ ^ 2 + ‖α‖ ^ 2 = 1 := by linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    have : ‖α‖ ^ 2 = 0 := by simp [h0]
    linarith
  refine ⟨hU, hnorm, ?_, ?_, ?_, ?_⟩
  · have hmap := map_spinRestrictionMap_everettSpinLoebMeasure U hU hK hnorm
    have hprob := isProbabilityMeasure_spinProductMeasure hnorm
    have happly := @Measure.map_apply (Germ U.toFilter (ℕ → Bool)) (ℕ → Bool)
      (loebMeasurableSpace U (ℕ → Bool)) MeasurableSpace.pi
      (everettSpinLoebMeasure U hU id hnorm) (spinRestrictionMap U)
      (measurable_spinRestrictionMap U) Set.univ MeasurableSet.univ
    rw [Set.preimage_univ] at happly
    rw [← happly, hmap, hprob.measure_univ]
  · exact map_spinRestrictionMap_everettSpinLoebMeasure U hU hK hnorm
  · rw [spinBernoulliMeasure_def, hα_sq]
  · exact everett_hyperfinite_spin_randomness_countable U hU hK hnorm hα_ne hα_ne
      countable_eventuallyConstant_bool

end EverettRandomness

end Papers.arxiv_2106_04544

end
