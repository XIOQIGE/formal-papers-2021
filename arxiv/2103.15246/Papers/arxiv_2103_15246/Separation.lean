module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, David E. Narváez, Melissa
   Welsh, "On Arroyo-Figueroa's Proof that $\mathrm{P} \neq \mathrm{NP}$", arXiv:2103.15246
   (v1), https://arxiv.org/abs/2103.15246. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.OneWayFunctions.Basic
public import PaperLib.Computability.Complexity.OneWayFunctions.Selman
public import PaperLib.Computability.Complexity.MaxKCover.Basic
public import Papers.arxiv_2103_15246.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Counterexample to the Uniform-Preimage Criterion and Conclusions on $\mathrm{P} \neq \mathrm{NP}$

Formalizes Section 3.2 and Section 4 of Juvekar, Narváez, and Welsh, *On Arroyo-Figueroa's Proof
that $\mathrm{P} \neq \mathrm{NP}$* (`arXiv:2103.15246v1`). Specifically, we define the uniform
preimage probability `uniformPreimageProb` (bridged directly to Mathlib's canonical uniform measure
`MeasureTheory.Measure.uniformOfFinset`) and its asymptotic negligibility predicate
`HasNegligibleUniformPreimageProb`, prove a general counterexample criterion showing that every
injective function has negligible uniform preimage probability while every function admitting a
polynomial-time inverse fails average-case, worst-case, and length-aware worst-case one-wayness,
instantiate this on both the bitwise negation operator `bitwiseNot` and the infinite family
`flipAtLength`, and conclude that bounding uniform random preimage selection probability does not
establish one-way functions or $\mathrm{P} \neq \mathrm{NP}$ via Selman's equivalence.

## Main declarations

- **Uniform preimage probability**: `uniformPreimageProb`, `uniformPreimageProb_def`,
  `uniformPreimageProb_nonneg`, `uniformPreimageProb_le_one`,
  `uniformPreimageProb_eq_uniformOfFinset_toReal`, `HasNegligibleUniformPreimageProb`,
  `hasNegligibleUniformPreimageProb_def`, `hasNegligibleUniformPreimageProb_iff`,
  `inv_two_pow_lt_zpow_neg`.
- **General counterexample criterion**: `card_filter_eq_one_of_injective`,
  `uniformPreimageProb_of_injective`, `hasNegligibleUniformPreimageProb_of_injective`,
  `not_isAverageCaseOneWay_of_polyTime_inverse`, `not_isWorstCaseOneWay_of_polyTime_inverse`,
  `not_isLengthWorstCaseOneWay_of_polyTime_inverse`.
- **Bitwise negation counterexample**: `bitwiseNot`, `bitwiseNot_def`, `length_bitwiseNot`,
  `bitwiseNot_nil`, `bitwiseNot_cons`, `bitwiseNot_bitwiseNot`, `bitwiseNot_involutive`,
  `bitwiseNot_bijective`, `bitwiseNot_injective`, `computableInPolyTime_bitwiseNot`,
  `card_filter_bitwiseNot_eq_one`, `uniformPreimageProb_bitwiseNot`,
  `hasNegligibleUniformPreimageProb_bitwiseNot`, `isHonest_bitwiseNot`,
  `not_isAverageCaseOneWay_bitwiseNot`, `not_isWorstCaseOneWay_bitwiseNot`,
  `not_isLengthWorstCaseOneWay_bitwiseNot`.
- **Infinite counterexample family (`flipAtLength`)**: `flipAtLength`, `flipAtLength_def`,
  `flipAtLength_apply`, `length_flipAtLength`, `flipAtLength_flipAtLength`,
  `flipAtLength_involutive`, `flipAtLength_bijective`, `flipAtLength_injective`,
  `computableInPolyTime_flipAtLength`, `flipAtLength_injOn_ge_one`.
- **Refutation and complexity conclusions**:
  `exists_polyTime_negligibleUniformPreimage_not_oneWay`,
  `not_forall_oneWay_of_negligibleUniformPreimage`,
  `not_family_oneWay_of_negligibleUniformPreimage`,
  `exists_family_negligiblePreimage_and_all_not_oneWay`,
  `exists_infinite_family_negligiblePreimage_and_all_not_oneWay`,
  `af16_template_cannot_separate_oneWay_from_p_eq_np_converse`, `bitwiseNot_benchmark`.

## Source correspondence

- `main.tex` (`arXiv:2103.15246v1`):
  - Section 3.2 (``, lines 160--177): uniform random preimage model
    (`[AF16, Theorem 1]`; `uniformPreimageProb`, `uniformPreimageProb_eq_uniformOfFinset_toReal`,
    `HasNegligibleUniformPreimageProb`), general polynomial-time-invertible counterexample
    criterion (`hasNegligibleUniformPreimageProb_of_injective`,
    `not_isAverageCaseOneWay_of_polyTime_inverse`, `flipAtLength`,
    `exists_infinite_family_negligiblePreimage_and_all_not_oneWay`), bitwise negation
    counterexample (`bitwiseNot`, `hasNegligibleUniformPreimageProb_bitwiseNot`,
    `not_isAverageCaseOneWay_bitwiseNot`), and refutation of `[AF16, Corollary 3]`
    (`exists_polyTime_negligibleUniformPreimage_not_oneWay`,
    `not_forall_oneWay_of_negligibleUniformPreimage`,
    `not_family_oneWay_of_negligibleUniformPreimage`).
  - Section 4 (lines 179--182): family-level refutation and inability of the template to establish
    one-wayness or $\mathrm{P} \neq \mathrm{NP}$ via Selman's characterization
    (`exists_family_negligiblePreimage_and_all_not_oneWay`,
    `exists_infinite_family_negligiblePreimage_and_all_not_oneWay`,
    `af16_template_cannot_separate_oneWay_from_p_eq_np_converse`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15246

/-! ### Section 1: Uniform Preimage Probability and Negligibility -/

/-- Probability that a uniformly random `n`-bit string `a : Fin n → Bool` satisfies
`f (List.ofFn a) = y`. -/
noncomputable def uniformPreimageProb (f : List Bool → List Bool) (n : ℕ) (y : List Bool) : ℝ :=
  ((Finset.univ.filter fun a : Fin n → Bool ↦ f (List.ofFn a) = y).card : ℝ) / (2 : ℝ) ^ n

/-- Definitional unfolding of `uniformPreimageProb`. -/
lemma uniformPreimageProb_def (f : List Bool → List Bool) (n : ℕ) (y : List Bool) :
    uniformPreimageProb f n y =
      ((Finset.univ.filter fun a : Fin n → Bool ↦ f (List.ofFn a) = y).card : ℝ) /
        (2 : ℝ) ^ n := by rfl

/-- Nonnegativity of `uniformPreimageProb`. -/
theorem uniformPreimageProb_nonneg (f : List Bool → List Bool) (n : ℕ) (y : List Bool) :
    0 ≤ uniformPreimageProb f n y := by
  rw [uniformPreimageProb_def]
  positivity

/-- Upper bound `uniformPreimageProb f n y ≤ 1`. -/
theorem uniformPreimageProb_le_one (f : List Bool → List Bool) (n : ℕ) (y : List Bool) :
    uniformPreimageProb f n y ≤ 1 := by
  rw [uniformPreimageProb_def, div_le_one (by positivity)]
  have hcard :
      (Finset.univ.filter fun a : Fin n → Bool ↦ f (List.ofFn a) = y).card ≤ 2 ^ n :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  exact_mod_cast hcard

/-- `uniformPreimageProb f n y` equals the real-valued mass assigned to the preimage set
`{a : Fin n → Bool | f (List.ofFn a) = y}` by Mathlib's canonical uniform probability measure
`MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem uniformPreimageProb_eq_uniformOfFinset_toReal
    {n : ℕ} [MeasurableSpace (Fin n → Bool)] [MeasurableSingletonClass (Fin n → Bool)]
    (f : List Bool → List Bool) (y : List Bool) :
    uniformPreimageProb f n y =
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
        {a : Fin n → Bool | f (List.ofFn a) = y}).toReal := by
  rw [uniformPreimageProb_def, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  · congr 2
    ext a
    simp
  · simp

/-- Negligible uniform preimage probability: for every positive integer `c`, for all sufficiently
large input lengths `n` and every `x` of length `n`, picking an `n`-bit string uniformly at random
lands in the preimage of `f x` with probability strictly below `n ^ (-c)`. -/
def HasNegligibleUniformPreimageProb (f : List Bool → List Bool) : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ x : List Bool, x.length = n →
      uniformPreimageProb f n (f x) < (n : ℝ) ^ (-(c : ℤ))

/-- Definitional unfolding of `HasNegligibleUniformPreimageProb`. -/
lemma hasNegligibleUniformPreimageProb_def (f : List Bool → List Bool) :
    HasNegligibleUniformPreimageProb f =
      (∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧
        ∀ n : ℕ, N ≤ n → ∀ x : List Bool, x.length = n →
          uniformPreimageProb f n (f x) < (n : ℝ) ^ (-(c : ℤ))) := by rfl

/-- Equivalence characterization of `HasNegligibleUniformPreimageProb`. -/
@[simp, grind =]
lemma hasNegligibleUniformPreimageProb_iff {f : List Bool → List Bool} :
    HasNegligibleUniformPreimageProb f ↔
      ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧
        ∀ n : ℕ, N ≤ n → ∀ x : List Bool, x.length = n →
          uniformPreimageProb f n (f x) < (n : ℝ) ^ (-(c : ℤ)) := by rfl

/-- Asymptotic dominance of exponential decay over inverse polynomials: for every `c ≥ 1`,
`1 / 2 ^ n < n ^ (-c)` for all sufficiently large `n`. -/
theorem inv_two_pow_lt_zpow_neg (c : ℕ) (hc : 1 ≤ c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → (1 : ℝ) / (2 : ℝ) ^ n < (n : ℝ) ^ (-(c : ℤ)) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ c / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ c / (2 : ℝ) ^ n < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  refine ⟨max N₀ c, hc.trans (le_max_right N₀ c), fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ c).trans hn
  have hnpos : (0 : ℝ) < n := by
    have hn1 : 1 ≤ n := (hc.trans (le_max_right N₀ c)).trans hn
    exact_mod_cast hn1
  have hdiv : (n : ℝ) ^ c / (2 : ℝ) ^ n < 1 := hN₀ n hnN₀
  have hpow : (n : ℝ) ^ c < (2 : ℝ) ^ n := (div_lt_one (by positivity)).mp hdiv
  have hinv : (1 : ℝ) / (2 : ℝ) ^ n < (1 : ℝ) / (n : ℝ) ^ c :=
    one_div_lt_one_div_of_lt (by positivity) hpow
  simpa [zpow_neg, zpow_natCast, one_div] using hinv

/-! ### Section 2: General Counterexample Criterion and Bitwise Negation -/

/-- For any injective function `f` and `n`-bit string `x`, exactly one `n`-bit string maps to
`f x` under `f`. -/
theorem card_filter_eq_one_of_injective {f : List Bool → List Bool} (hf : Function.Injective f)
    (n : ℕ) {x : List Bool} (hx : x.length = n) :
    (Finset.univ.filter fun a : Fin n → Bool ↦ f (List.ofFn a) = f x).card = 1 := by
  let a₀ : Fin n → Bool := fun i ↦ x[i.1]'(hx ▸ i.2)
  have hfilter :
      (Finset.univ.filter fun a : Fin n → Bool ↦ f (List.ofFn a) = f x) = {a₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hof : List.ofFn a = x := hf h
      ext i
      have hget : (List.ofFn a)[i.1]'(by simp) = x[i.1]'(hx ▸ i.2) := by simp [hof]
      simpa [a₀] using hget
    · rintro rfl
      congr 1
      refine List.ext_getElem (by simp [hx]) fun i hi₁ hi₂ ↦ ?_
      simp [a₀]
  rw [hfilter, Finset.card_singleton]

/-- For any injective function `f` and `n`-bit string `x`, the uniform preimage probability of
`f x` at length `n` is `1 / 2 ^ n`. -/
theorem uniformPreimageProb_of_injective {f : List Bool → List Bool} (hf : Function.Injective f)
    {n : ℕ} {x : List Bool} (hx : x.length = n) :
    uniformPreimageProb f n (f x) = (1 : ℝ) / (2 : ℝ) ^ n := by
  rw [uniformPreimageProb_def, card_filter_eq_one_of_injective hf n hx]
  simp

/-- Every injective function on `List Bool` has negligible uniform preimage probability. -/
theorem hasNegligibleUniformPreimageProb_of_injective {f : List Bool → List Bool}
    (hf : Function.Injective f) :
    HasNegligibleUniformPreimageProb f := by
  rw [hasNegligibleUniformPreimageProb_iff]
  intro c hc
  rcases inv_two_pow_lt_zpow_neg c hc with ⟨N, hN1, hN⟩
  refine ⟨N, hN1, fun n hn x hx ↦ ?_⟩
  rw [uniformPreimageProb_of_injective hf hx]
  exact hN n hn

/-- Any function admitting a deterministic polynomial-time inverter `g` satisfying
`∀ x, f (g (f x)) = f x` is not an average-case one-way function. -/
theorem not_isAverageCaseOneWay_of_polyTime_inverse {f g : List Bool → List Bool}
    (hg : Computability.ComputableInPolyTime (id : List Bool → List Bool) id g)
    (hinv : ∀ x : List Bool, f (g (f x)) = f x) :
    ¬ Computability.IsAverageCaseOneWay f := by
  intro h
  have hfst₁ :
      Computability.ComputableInPolyTime
        (Computability.encodeProdList
          (Computability.encodeProdList (id : List Bool → List Bool) id) id)
        (Computability.encodeProdList (id : List Bool → List Bool) id)
        Prod.fst :=
    Computability.computableInPolyTime_fst
      (Computability.encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
  have hfst₂ :
      Computability.ComputableInPolyTime
        (Computability.encodeProdList (id : List Bool → List Bool) id)
        id Prod.fst :=
    Computability.computableInPolyTime_fst (id : List Bool → List Bool)
      (id : List Bool → List Bool)
  have hF :
      Computability.ComputableInPolyTime
        (Computability.encodeProdList
          (Computability.encodeProdList (id : List Bool → List Bool) id) id)
        id (g ∘ Prod.fst ∘ Prod.fst) :=
    ((hfst₁.comp hfst₂).comp hg).of_eq fun _ ↦ rfl
  rcases (PaperLib.Computability.isAverageCaseOneWay_iff.mp h).2 0
      (g ∘ Prod.fst ∘ Prod.fst) hF 1 le_rfl with ⟨N, hN1, hbound⟩
  have hlt := hbound N le_rfl
  have hone :
      Computability.avgInversionSuccessProb 0 (g ∘ Prod.fst ∘ Prod.fst) f N = 1 :=
    PaperLib.Computability.avgInversionSuccessProb_eq_one_of_forall fun x _ _ ↦ by
      simpa only [Function.comp_apply] using hinv x
  rw [hone] at hlt
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hle : (N : ℝ) ^ (-(1 : ℤ)) ≤ 1 := by
    rw [zpow_neg_one]
    exact inv_le_one_of_one_le₀ hNreal
  exact not_lt_of_ge hle hlt

/-- Any function admitting a deterministic polynomial-time inverter `g` satisfying
`∀ x, f (g (f x)) = f x` is not a worst-case one-way function. -/
theorem not_isWorstCaseOneWay_of_polyTime_inverse {f g : List Bool → List Bool}
    (hg : Computability.ComputableInPolyTime (id : List Bool → List Bool) id g)
    (hinv : ∀ x : List Bool, f (g (f x)) = f x) :
    ¬ Computability.IsWorstCaseOneWay f := by
  intro h
  rcases (PaperLib.Computability.isWorstCaseOneWay_iff.mp h).2.2 g hg with ⟨x, hx⟩
  exact hx (hinv x)

/-- Any function admitting a deterministic polynomial-time inverter `g` satisfying
`∀ x, f (g (f x)) = f x` is not a length-aware worst-case one-way function. -/
theorem not_isLengthWorstCaseOneWay_of_polyTime_inverse {f g : List Bool → List Bool}
    (hg : Computability.ComputableInPolyTime (id : List Bool → List Bool) id g)
    (hinv : ∀ x : List Bool, f (g (f x)) = f x) :
    ¬ Computability.IsLengthWorstCaseOneWay f := by
  intro h
  have hinvPT :
      Computability.ComputableInPolyTime
        (Computability.encodeProdList (id : List Bool → List Bool) id) id
        (g ∘ Prod.fst) :=
    (Computability.computableInPolyTime_fst (id : List Bool → List Bool)
      (id : List Bool → List Bool)).comp hg
  rcases (PaperLib.Computability.isLengthWorstCaseOneWay_iff.mp h).2 (g ∘ Prod.fst) hinvPT with
    ⟨x, hx⟩
  exact hx (hinv x)

/-- Bitwise negation operator on binary strings `List Bool`. -/
def bitwiseNot (x : List Bool) : List Bool := x.map Bool.not

/-- Definitional unfolding of `bitwiseNot`. -/
lemma bitwiseNot_def (x : List Bool) : bitwiseNot x = x.map Bool.not := by rfl

/-- `bitwiseNot` preserves string length. -/
@[simp, grind =]
lemma length_bitwiseNot (x : List Bool) : (bitwiseNot x).length = x.length := by
  simp [bitwiseNot_def]

/-- `bitwiseNot []` is `[]`. -/
@[simp, grind =]
lemma bitwiseNot_nil : bitwiseNot [] = [] := by rfl

/-- `bitwiseNot (b :: x)` negates the head bit and recurses on the tail. -/
@[simp, grind =]
lemma bitwiseNot_cons (b : Bool) (x : List Bool) :
    bitwiseNot (b :: x) = (!b) :: bitwiseNot x := by rfl

/-- `bitwiseNot` is self-inverse on every binary string. -/
@[simp, grind =]
lemma bitwiseNot_bitwiseNot (x : List Bool) : bitwiseNot (bitwiseNot x) = x := by
  simp [bitwiseNot_def, List.map_map, Function.comp_def]

/-- `bitwiseNot` is an involution. -/
theorem bitwiseNot_involutive : Function.Involutive bitwiseNot := bitwiseNot_bitwiseNot

/-- `bitwiseNot` is bijective on `List Bool`. -/
theorem bitwiseNot_bijective : Function.Bijective bitwiseNot := bitwiseNot_involutive.bijective

/-- `bitwiseNot` is injective on `List Bool`. -/
theorem bitwiseNot_injective : Function.Injective bitwiseNot := bitwiseNot_involutive.injective

/-- `bitwiseNot` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_bitwiseNot :
    Computability.ComputableInPolyTime (id : List Bool → List Bool) id bitwiseNot :=
  (Computability.computableInPolyTime_map Bool.not).of_eq fun _ ↦ rfl

/-- For any `n`-bit string `x`, exactly one `n`-bit string maps to `bitwiseNot x` under
`bitwiseNot`. -/
theorem card_filter_bitwiseNot_eq_one (n : ℕ) {x : List Bool} (hx : x.length = n) :
    (Finset.univ.filter fun a : Fin n → Bool ↦
      bitwiseNot (List.ofFn a) = bitwiseNot x).card = 1 :=
  card_filter_eq_one_of_injective bitwiseNot_injective n hx

/-- The uniform preimage probability of `bitwiseNot x` under `bitwiseNot` at length `n` is
`1 / 2 ^ n`. -/
theorem uniformPreimageProb_bitwiseNot {n : ℕ} {x : List Bool} (hx : x.length = n) :
    uniformPreimageProb bitwiseNot n (bitwiseNot x) = (1 : ℝ) / (2 : ℝ) ^ n :=
  uniformPreimageProb_of_injective bitwiseNot_injective hx

/-- `bitwiseNot` has negligible uniform preimage probability. -/
theorem hasNegligibleUniformPreimageProb_bitwiseNot :
    HasNegligibleUniformPreimageProb bitwiseNot :=
  hasNegligibleUniformPreimageProb_of_injective bitwiseNot_injective

/-- `bitwiseNot` is polynomially honest. -/
theorem isHonest_bitwiseNot : Computability.IsHonest bitwiseNot :=
  PaperLib.Computability.isHonest_iff.mpr ⟨Polynomial.X, fun x ↦ by simp⟩

/-- `bitwiseNot` is not an average-case one-way function, as the deterministic polynomial-time
inverter `bitwiseNot ∘ Prod.fst ∘ Prod.fst` succeeds with probability `1`. -/
theorem not_isAverageCaseOneWay_bitwiseNot :
    ¬ Computability.IsAverageCaseOneWay bitwiseNot :=
  not_isAverageCaseOneWay_of_polyTime_inverse computableInPolyTime_bitwiseNot
    fun x ↦ by simp

/-- `bitwiseNot` is not a worst-case one-way function. -/
theorem not_isWorstCaseOneWay_bitwiseNot :
    ¬ Computability.IsWorstCaseOneWay bitwiseNot :=
  not_isWorstCaseOneWay_of_polyTime_inverse computableInPolyTime_bitwiseNot
    fun x ↦ by simp

/-- `bitwiseNot` is not a length-aware worst-case one-way function. -/
theorem not_isLengthWorstCaseOneWay_bitwiseNot :
    ¬ Computability.IsLengthWorstCaseOneWay bitwiseNot :=
  not_isLengthWorstCaseOneWay_of_polyTime_inverse computableInPolyTime_bitwiseNot
    fun x ↦ by simp

/-! ### Section 3: Infinite Family of Polynomial-Time Involutions (`flipAtLength`) -/

/-- Length-selective bitwise negation: flips every bit of strings of length `k` and acts as the
identity on all other lengths. -/
def flipAtLength (k : ℕ) (x : List Bool) : List Bool :=
  if x.length = k then bitwiseNot x else x

/-- Definitional unfolding of `flipAtLength`. -/
lemma flipAtLength_def (k : ℕ) :
    flipAtLength k = fun x ↦ if x.length = k then bitwiseNot x else x := by rfl

/-- Pointwise evaluation of `flipAtLength`. -/
@[simp, grind =]
lemma flipAtLength_apply (k : ℕ) (x : List Bool) :
    flipAtLength k x = if x.length = k then bitwiseNot x else x := by rfl

/-- `flipAtLength k` preserves string length. -/
lemma length_flipAtLength (k : ℕ) (x : List Bool) :
    (flipAtLength k x).length = x.length := by
  rw [flipAtLength_apply]
  split_ifs <;> simp

/-- `flipAtLength k` is self-inverse on every binary string. -/
lemma flipAtLength_flipAtLength (k : ℕ) (x : List Bool) :
    flipAtLength k (flipAtLength k x) = x := by
  by_cases h : x.length = k <;> simp [flipAtLength_apply, h]

/-- `flipAtLength k` is an involution. -/
theorem flipAtLength_involutive (k : ℕ) : Function.Involutive (flipAtLength k) :=
  flipAtLength_flipAtLength k

/-- `flipAtLength k` is bijective on `List Bool`. -/
theorem flipAtLength_bijective (k : ℕ) : Function.Bijective (flipAtLength k) :=
  (flipAtLength_involutive k).bijective

/-- `flipAtLength k` is injective on `List Bool`. -/
theorem flipAtLength_injective (k : ℕ) : Function.Injective (flipAtLength k) :=
  (flipAtLength_involutive k).injective

/-- For every fixed `k : ℕ`, `flipAtLength k` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_flipAtLength (k : ℕ) :
    Computability.ComputableInPolyTime (id : List Bool → List Bool) id (flipAtLength k) := by
  have hlen :
      Computability.ComputableInPolyTime (id : List Bool → List Bool) Computability.unaryUnit
        (fun x : List Bool ↦ x.length) :=
    Computability.computableInPolyTime_length (id : List Bool → List Bool)
  have hconst :
      Computability.ComputableInPolyTime (id : List Bool → List Bool) Computability.unaryUnit
        (fun _ : List Bool ↦ k) :=
    Computability.computableInPolyTime_const (id : List Bool → List Bool)
      Computability.unaryUnit k
  have hcond :
      Computability.ComputableInPolyTime (id : List Bool → List Bool) Computability.encodeBool
        (fun x : List Bool ↦ decide (x.length = k)) :=
    ((hlen.prodMk hconst).comp Computability.computableInPolyTime_eq_unary).of_eq fun _ ↦ rfl
  refine (hcond.ite computableInPolyTime_bitwiseNot
    (Computability.computableInPolyTime_id (id : List Bool → List Bool))).of_eq fun x ↦ ?_
  simp [flipAtLength_apply]

/-- Distinct positive lengths `k₁, k₂ ≥ 1` determine distinct operators `flipAtLength k₁` and
`flipAtLength k₂`, witnessed by `List.replicate k₁ false`. -/
theorem flipAtLength_injOn_ge_one :
    Set.InjOn flipAtLength {k : ℕ | 1 ≤ k} := by
  intro k₁ hk₁ k₂ _ heq
  have hk1 : 1 ≤ k₁ := hk₁
  by_contra hne
  have hfun := congrFun heq (List.replicate k₁ false)
  have h1 : flipAtLength k₁ (List.replicate k₁ false) = List.replicate k₁ true := by
    simp [flipAtLength_apply, bitwiseNot_def]
  have h2 : flipAtLength k₂ (List.replicate k₁ false) = List.replicate k₁ false := by
    simp [flipAtLength_apply, hne]
  rw [h1, h2] at hfun
  have hhead : (List.replicate k₁ true)[0]'(by simp; omega) =
      (List.replicate k₁ false)[0]'(by simp; omega) := by
    simp [hfun]
  simp at hhead

/-! ### Section 4: Refutation of the Uniform-Preimage Criterion and Complexity Conclusions -/

/-- There exists a polynomial-time computable, length-preserving bijection on binary strings that
has negligible uniform preimage probability yet is not an average-case one-way function. -/
theorem exists_polyTime_negligibleUniformPreimage_not_oneWay :
    ∃ f : List Bool → List Bool,
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        Function.Bijective f ∧
        (∀ x, (f x).length = x.length) ∧
        HasNegligibleUniformPreimageProb f ∧
        ¬ Computability.IsAverageCaseOneWay f :=
  ⟨bitwiseNot, computableInPolyTime_bitwiseNot, bitwiseNot_bijective, length_bitwiseNot,
    hasNegligibleUniformPreimageProb_bitwiseNot, not_isAverageCaseOneWay_bitwiseNot⟩

/-- Polynomial-time computability together with negligible uniform preimage probability does not
imply average-case one-wayness. -/
theorem not_forall_oneWay_of_negligibleUniformPreimage :
    ¬ (∀ f : List Bool → List Bool,
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id f →
        HasNegligibleUniformPreimageProb f →
        Computability.IsAverageCaseOneWay f) := by
  intro h
  exact not_isAverageCaseOneWay_bitwiseNot
    (h bitwiseNot computableInPolyTime_bitwiseNot hasNegligibleUniformPreimageProb_bitwiseNot)

/-- A nonempty family of polynomial-time computable functions each having negligible uniform
preimage probability need not consist of average-case one-way functions. -/
theorem not_family_oneWay_of_negligibleUniformPreimage :
    ¬ (∀ T : Set (List Bool → List Bool),
      T.Nonempty →
        (∀ τ ∈ T, Computability.ComputableInPolyTime (id : List Bool → List Bool) id τ ∧
          HasNegligibleUniformPreimageProb τ) →
        ∀ τ ∈ T, Computability.IsAverageCaseOneWay τ) := by
  intro h
  exact not_isAverageCaseOneWay_bitwiseNot
    (h {bitwiseNot} ⟨bitwiseNot, Set.mem_singleton bitwiseNot⟩
      (fun τ hτ ↦ by
        rw [Set.mem_singleton_iff.mp hτ]
        exact ⟨computableInPolyTime_bitwiseNot, hasNegligibleUniformPreimageProb_bitwiseNot⟩)
      bitwiseNot (Set.mem_singleton bitwiseNot))

/-- There exists a nonempty family of polynomial-time computable, length-preserving functions each
satisfying negligible uniform preimage probability, none of which is average-case, worst-case, or
length-aware worst-case one-way. -/
theorem exists_family_negligiblePreimage_and_all_not_oneWay :
    ∃ T : Set (List Bool → List Bool),
      T.Nonempty ∧
        (∀ τ ∈ T, Computability.ComputableInPolyTime (id : List Bool → List Bool) id τ ∧
          (∀ x, (τ x).length = x.length) ∧
          HasNegligibleUniformPreimageProb τ) ∧
        (∀ τ ∈ T, ¬ Computability.IsAverageCaseOneWay τ ∧
          ¬ Computability.IsWorstCaseOneWay τ ∧
          ¬ Computability.IsLengthWorstCaseOneWay τ) := by
  refine ⟨{bitwiseNot}, ⟨bitwiseNot, Set.mem_singleton bitwiseNot⟩, ?_, ?_⟩
  · intro τ hτ
    rw [Set.mem_singleton_iff.mp hτ]
    exact ⟨computableInPolyTime_bitwiseNot, length_bitwiseNot,
      hasNegligibleUniformPreimageProb_bitwiseNot⟩
  · intro τ hτ
    rw [Set.mem_singleton_iff.mp hτ]
    exact ⟨not_isAverageCaseOneWay_bitwiseNot, not_isWorstCaseOneWay_bitwiseNot,
      not_isLengthWorstCaseOneWay_bitwiseNot⟩

/-- There exists an infinite family of polynomial-time computable, length-preserving bijections on
binary strings each satisfying negligible uniform preimage probability, none of which is
average-case, worst-case, or length-aware worst-case one-way. -/
theorem exists_infinite_family_negligiblePreimage_and_all_not_oneWay :
    ∃ T : Set (List Bool → List Bool),
      T.Infinite ∧
        (∀ τ ∈ T, Computability.ComputableInPolyTime (id : List Bool → List Bool) id τ ∧
          Function.Bijective τ ∧
          (∀ x, (τ x).length = x.length) ∧
          HasNegligibleUniformPreimageProb τ) ∧
        (∀ τ ∈ T, ¬ Computability.IsAverageCaseOneWay τ ∧
          ¬ Computability.IsWorstCaseOneWay τ ∧
          ¬ Computability.IsLengthWorstCaseOneWay τ) := by
  refine ⟨flipAtLength '' {k : ℕ | 1 ≤ k}, ?_, ?_, ?_⟩
  · exact (Set.Ici_infinite (1 : ℕ)).image flipAtLength_injOn_ge_one
  · rintro _ ⟨k, _, rfl⟩
    exact ⟨computableInPolyTime_flipAtLength k, flipAtLength_bijective k, length_flipAtLength k,
      hasNegligibleUniformPreimageProb_of_injective (flipAtLength_injective k)⟩
  · rintro _ ⟨k, _, rfl⟩
    exact ⟨not_isAverageCaseOneWay_of_polyTime_inverse (computableInPolyTime_flipAtLength k)
        (fun x ↦ by rw [flipAtLength_flipAtLength]),
      not_isWorstCaseOneWay_of_polyTime_inverse (computableInPolyTime_flipAtLength k)
        (fun x ↦ by rw [flipAtLength_flipAtLength]),
      not_isLengthWorstCaseOneWay_of_polyTime_inverse (computableInPolyTime_flipAtLength k)
        (fun x ↦ by rw [flipAtLength_flipAtLength])⟩

/-- While the existence of an average-case one-way function implies the existence of a worst-case
one-way function and hence $\mathrm{P} \neq \mathrm{NP}$, the uniform-preimage template
(`ComputableInPolyTime` together with `HasNegligibleUniformPreimageProb`) cannot establish
average-case one-wayness either for individual functions or for nonempty function families. -/
theorem af16_template_cannot_separate_oneWay_from_p_eq_np_converse :
    ((∃ f : List Bool → List Bool, Computability.IsAverageCaseOneWay f) →
      (∃ f : List Bool → List Bool, Computability.IsWorstCaseOneWay f) ∧
        ¬ Computability.PEqNP) ∧
      (¬ (∀ f : List Bool → List Bool,
        Computability.ComputableInPolyTime (id : List Bool → List Bool) id f →
          HasNegligibleUniformPreimageProb f →
          Computability.IsAverageCaseOneWay f)) ∧
      (∃ T : Set (List Bool → List Bool),
        T.Nonempty ∧
          (∀ τ ∈ T, Computability.ComputableInPolyTime (id : List Bool → List Bool) id τ ∧
            (∀ x, (τ x).length = x.length) ∧
            HasNegligibleUniformPreimageProb τ) ∧
          (∀ τ ∈ T, ¬ Computability.IsAverageCaseOneWay τ ∧
            ¬ Computability.IsWorstCaseOneWay τ ∧
            ¬ Computability.IsLengthWorstCaseOneWay τ)) := by
  refine ⟨fun hex ↦ ?_, not_forall_oneWay_of_negligibleUniformPreimage,
    exists_family_negligiblePreimage_and_all_not_oneWay⟩
  have hwc := PaperLib.Computability.IsAverageCaseOneWay.exists_worstCaseOneWay hex
  exact ⟨hwc, PaperLib.Computability.selman_exists_worstCaseOneWay_iff_not_pEqNP.mp hwc⟩

/-- Concrete benchmark evaluation of `bitwiseNot` and its uniform preimage probability on length-2
binary strings. -/
theorem bitwiseNot_benchmark :
    bitwiseNot [true, false] = [false, true] ∧
      uniformPreimageProb bitwiseNot 2 [false, true] = (1 : ℝ) / 4 := by
  refine ⟨rfl, ?_⟩
  have hx : ([true, false] : List Bool).length = 2 := rfl
  simpa [show bitwiseNot [true, false] = [false, true] from rfl] using
    (uniformPreimageProb_bitwiseNot hx).trans (by norm_num)

end Papers.arxiv_2103_15246
