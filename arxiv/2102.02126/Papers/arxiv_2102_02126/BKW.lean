module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Guo, Erik Mårtensson, Paul Stankovski
   Wagner, "On the Sample Complexity of solving LWE using BKW-Style Algorithms",
   arXiv:2102.02126, https://arxiv.org/abs/2102.02126. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02126.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BKW Reduction, LF1/LF2 Combinatorics, Sample Amplification & Hypothesis Sets (`arXiv:2102.02126`)

Formalizes Section 3 of Qian Guo, Erik Mårtensson, and Paul Stankovski Wagner,
*On the Sample Complexity of solving LWE using BKW-Style Algorithms* (`arXiv:2102.02126`).

## Main results

* `Papers.arxiv_2102_02126.isLWESample_sub` & `isLWESample_add`: BKW sample subtraction and
  addition preserve the LWE equation with combined noise `e₁ ± e₂` (Section 3.1).
* `Papers.arxiv_2102_02126.isLWESample_prefix_zero_reduces`: zeroing the first `r` coordinates
  reduces an `n`-dimensional LWE sample to an `(n - r)`-dimensional one.
* `Papers.arxiv_2102_02126.iteratedGaussianConv_eq`: `t` BKW reduction steps on independent
  Gaussian noise `𝓝(0, σ²)` yield variance `2^t σ²`.
* `Papers.arxiv_2102_02126.card_bkwNonzeroCategories`: for odd `q`, the nonzero sign-pair
  categories in `ZMod q^b \ {0}` have cardinality `(q^b - 1) / 2` (Section 3.1.1).
* `Papers.arxiv_2102_02126.lf1OutputCount_ge`: LF1 shrinks sample size by at most the number of
  categories `(q^b - 1) / 2`.
* `Papers.arxiv_2102_02126.lf2OutputCount_ge_sum`: for any partition of `m ≥ 3(q^b - 1)/2`
  samples across `(q^b - 1)/2` categories, forming all intra-category pairs yields at least `m`
  samples (Section 3.1.1).
* `Papers.arxiv_2102_02126.card_amplifiedTriples`, `isLWESample_triple`, &
  `gaussianReal_triple_conv`: triple sample amplification produces `4 * m.choose 3` valid LWE
  samples with Gaussian variance `3 σ²` (Section 3.1.2).
* `Papers.arxiv_2102_02126.lweDistinguish_iff`, `card_fullHypotheses`, &
  `card_prunedHypotheses`: reduced hypothesis testing equation (`eq:LWEDistinguish`) and exact
  cardinalities `q^k` and `(2d + 1)^k` of the full and pruned hypothesis spaces (Sections 3.2,
  4.1, and 4.3).
-/

public section

namespace Papers.arxiv_2102_02126

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-! ### Section 3.1: Plain BKW Reduction and Variance Growth -/

/-- Subtracting two LWE samples yields an LWE sample with subtracted error
(`arXiv:2102.02126`, Section 3.1). -/
theorem isLWESample_sub {n q : ℕ} {a₁ a₂ s : Fin n → ZMod q} {e₁ e₂ b₁ b₂ : ZMod q}
    (h₁ : IsLWESample a₁ s e₁ b₁) (h₂ : IsLWESample a₂ s e₂ b₂) :
    IsLWESample (a₁ - a₂) s (e₁ - e₂) (b₁ - b₂) := by
  rw [isLWESample_iff] at h₁ h₂ ⊢
  rw [h₁, h₂, sub_dotProduct]
  ring

/-- Adding two LWE samples yields an LWE sample with added error
(`arXiv:2102.02126`, Section 3.1). -/
theorem isLWESample_add {n q : ℕ} {a₁ a₂ s : Fin n → ZMod q} {e₁ e₂ b₁ b₂ : ZMod q}
    (h₁ : IsLWESample a₁ s e₁ b₁) (h₂ : IsLWESample a₂ s e₂ b₂) :
    IsLWESample (a₁ + a₂) s (e₁ + e₂) (b₁ + b₂) := by
  rw [isLWESample_iff] at h₁ h₂ ⊢
  rw [h₁, h₂, add_dotProduct]
  ring

/-- If two samples agree on the first `b` coordinates, their difference cancels those `b`
coordinates (`arXiv:2102.02126`, Section 3.1). -/
theorem bkw_sub_cancels_prefix {n b q : ℕ} (hbn : b ≤ n) {a₁ a₂ : Fin n → ZMod q}
    (hcat : ∀ i : Fin b, a₁ (Fin.castLE hbn i) = a₂ (Fin.castLE hbn i)) :
    ∀ i : Fin b, (a₁ - a₂) (Fin.castLE hbn i) = 0 := by
  intro i
  simp [hcat i]

/-- If two samples have opposite values on the first `b` coordinates, their sum cancels those `b`
coordinates (`arXiv:2102.02126`, Section 3.1). -/
theorem bkw_add_cancels_prefix {n b q : ℕ} (hbn : b ≤ n) {a₁ a₂ : Fin n → ZMod q}
    (hcat : ∀ i : Fin b, a₁ (Fin.castLE hbn i) = -a₂ (Fin.castLE hbn i)) :
    ∀ i : Fin b, (a₁ + a₂) (Fin.castLE hbn i) = 0 := by
  intro i
  simp [hcat i]

/-- If the first `r` coordinates of an `(r + k)`-dimensional LWE sample vanish, it reduces
directly to a `k`-dimensional LWE sample on the remaining `k` coordinates
(`arXiv:2102.02126`, Section 3.1–3.2). -/
theorem isLWESample_prefix_zero_reduces {r k q : ℕ} {a s : Fin (r + k) → ZMod q} {e b : ZMod q}
    (h : IsLWESample a s e b) (hzero : ∀ i : Fin r, a (Fin.castAdd k i) = 0) :
    IsLWESample (fun j : Fin k => a (Fin.natAdd r j))
      (fun j : Fin k => s (Fin.natAdd r j)) e b := by
  rw [isLWESample_iff] at h ⊢
  rw [h]
  congr 1
  simp only [dotProduct]
  rw [Fin.sum_univ_add]
  have hfst : ∑ i : Fin r, a (Fin.castAdd k i) * s (Fin.castAdd k i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hzero i, zero_mul]
  rw [hfst, zero_add]

/-- Iterated `t`-step convolution of a zero-mean Gaussian measure (doubling each step). -/
noncomputable def iteratedGaussianConv (v : ℝ≥0) : ℕ → Measure ℝ
  | 0 => gaussianReal 0 v
  | t + 1 => (iteratedGaussianConv v t) ∗ (iteratedGaussianConv v t)

/-- `t` plain BKW steps on independent `𝓝(0, v)` errors yield `𝓝(0, 2^t * v)`
(`arXiv:2102.02126`, Section 3.1, variance `2^t σ²`, standard deviation `2^{t/2} σ`). -/
theorem iteratedGaussianConv_eq (v : ℝ≥0) (t : ℕ) :
    iteratedGaussianConv v t = gaussianReal 0 ((2 ^ t : ℝ≥0) * v) := by
  induction t with
  | zero =>
    simp [iteratedGaussianConv]
  | succ t ih =>
    simp only [iteratedGaussianConv, ih, gaussianReal_conv_gaussianReal, add_zero]
    congr 1
    rw [pow_succ']
    ring

/-! ### Section 3.1.1: LF1 and LF2 Category Combinatorics -/

/-- The nonzero `b`-coordinate prefixes in `ZMod q^b \ {0}`. -/
def bkwNonzeroPrefixes (q b : ℕ) [NeZero q] : Finset (Fin b → ZMod q) :=
  Finset.univ.erase 0

/-- The unordered sign-equivalence category `{x, -x}` of a prefix `x ∈ ZMod q^b`. -/
def bkwCategory {q b : ℕ} (x : Fin b → ZMod q) : Finset (Fin b → ZMod q) :=
  {x, -x}

/-- The set of all nonzero BKW reduction categories `{x, -x}` for `x ∈ ZMod q^b \ {0}`
(`arXiv:2102.02126`, Section 3.1.1). -/
def bkwNonzeroCategories (q b : ℕ) [NeZero q] : Finset (Finset (Fin b → ZMod q)) :=
  (bkwNonzeroPrefixes q b).image bkwCategory

private theorem neg_ne_self_of_odd_of_ne_zero {q b : ℕ} (hq : Odd q)
    {x : Fin b → ZMod q} (hx : x ≠ 0) : -x ≠ x := by
  intro hneg
  apply hx
  funext i
  have hi : -x i = x i := congrFun hneg i
  have h2 : (2 : ZMod q) * x i = 0 := by
    calc
      (2 : ZMod q) * x i = x i + x i := two_mul (x i)
      _ = -x i + x i := by rw [hi]
      _ = 0 := neg_add_cancel (x i)
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  have hunit : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
  exact hunit.mul_right_eq_zero.mp h2

/-- Every nonzero BKW category has cardinality `2` when `q` is odd. -/
theorem card_bkwCategory_eq_two {q b : ℕ} (hq : Odd q)
    {x : Fin b → ZMod q} (hx : x ≠ 0) :
    (bkwCategory x).card = 2 := by
  unfold bkwCategory
  exact Finset.card_pair (neg_ne_self_of_odd_of_ne_zero hq hx).symm

/-- For odd `q`, `2` times the number of nonzero BKW categories equals `q^b - 1`
(`arXiv:2102.02126`, Section 3.1.1). -/
theorem two_mul_card_bkwNonzeroCategories {q b : ℕ} [NeZero q] (hq : Odd q) :
    2 * (bkwNonzeroCategories q b).card = q ^ b - 1 := by
  have hdisj : Set.PairwiseDisjoint (bkwNonzeroCategories q b : Set (Finset (Fin b → ZMod q)))
      id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    simp only [Finset.mem_coe, bkwNonzeroCategories, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨x₁, _, rfl⟩
    rcases hC₂ with ⟨x₂, _, rfl⟩
    intro y hy₁ hy₂
    simp only [id_eq, bkwCategory, Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
    apply hne
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with h | h
    · rw [h]
    · rw [h]
      ext z
      simp [bkwCategory, or_comm]
    · rw [← h]
      ext z
      simp [bkwCategory, or_comm]
    · rw [neg_inj.mp h]
  have hunion : (bkwNonzeroCategories q b).biUnion id = bkwNonzeroPrefixes q b := by
    ext y
    simp only [Finset.mem_biUnion, id_eq, bkwNonzeroCategories, Finset.mem_image,
      bkwNonzeroPrefixes, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      simp only [bkwCategory, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact neg_ne_zero.mpr hx
    · intro hy
      exact ⟨bkwCategory y, ⟨y, hy, rfl⟩, by simp [bkwCategory]⟩
  have hcard_biUnion : ((bkwNonzeroCategories q b).biUnion id).card =
      ∑ C ∈ bkwNonzeroCategories q b, C.card := Finset.card_biUnion hdisj
  have hsum : ∑ C ∈ bkwNonzeroCategories q b, C.card = 2 * (bkwNonzeroCategories q b).card := by
    have hconst : ∀ C ∈ bkwNonzeroCategories q b, C.card = 2 := by
      intro C hC
      simp only [bkwNonzeroCategories, Finset.mem_image, bkwNonzeroPrefixes, Finset.mem_erase,
        Finset.mem_univ, and_true] at hC
      rcases hC with ⟨x, hx, rfl⟩
      exact card_bkwCategory_eq_two hq hx
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpref : (bkwNonzeroPrefixes q b).card = q ^ b - 1 := by
    simp [bkwNonzeroPrefixes, Finset.card_erase_of_mem, ZMod.card]
  rw [← hsum, ← hcard_biUnion, hunion, hpref]

/-- Exact count of nonzero BKW categories for odd `q`: `(q^b - 1) / 2`
(`arXiv:2102.02126`, Section 3.1.1). -/
theorem card_bkwNonzeroCategories {q b : ℕ} [NeZero q] (hq : Odd q) :
    (bkwNonzeroCategories q b).card = (q ^ b - 1) / 2 := by
  have h := two_mul_card_bkwNonzeroCategories (q := q) (b := b) hq
  omega

/-- Number of samples produced by one LF1 reduction step given per-category counts `c`:
each category keeps one representative and outputs `c r - 1` combined samples
(`arXiv:2102.02126`, Section 3.1.1). -/
def lf1OutputCount {ι : Type*} [Fintype ι] (c : ι → ℕ) : ℕ :=
  ∑ r : ι, (c r - 1)

/-- LF1 reduces the total sample count by the exact number of populated categories
(`arXiv:2102.02126`, Section 3.1.1). -/
theorem lf1OutputCount_add_nonempty {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    lf1OutputCount c + (Finset.univ.filter fun r : ι => 0 < c r).card = ∑ r : ι, c r := by
  unfold lf1OutputCount
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : 0 < c r
  · simp [hr]
    omega
  · have hr0 : c r = 0 := Nat.eq_zero_of_not_pos hr
    simp [hr0]

/-- LF1 shrinks the total sample count by at most the number of categories `Fintype.card ι`. -/
theorem lf1OutputCount_ge {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    (∑ r : ι, c r) - Fintype.card ι ≤ lf1OutputCount c := by
  have h := lf1OutputCount_add_nonempty c
  have hle : (Finset.univ.filter fun r : ι => 0 < c r).card ≤ Fintype.card ι :=
    (Finset.card_filter_le _ _).trans (by simp)
  omega

/-- Number of samples produced by one full LF2 reduction step given per-category counts `c`:
all `c r.choose 2` unordered pairs within each category (`arXiv:2102.02126`, Section 3.1.1). -/
def lf2OutputCount {ι : Type*} [Fintype ι] (c : ι → ℕ) : ℕ :=
  ∑ r : ι, (c r).choose 2

/-- Cauchy–Schwarz lower bound on full LF2 pair generation:
`2 C · ∑ r, (c r).choose 2 + C · m ≥ m²`, where `C = Fintype.card ι` and `m = ∑ r, c r`. -/
theorem two_mul_card_mul_lf2OutputCount_add {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    (∑ r : ι, c r) ^ 2 ≤
      2 * Fintype.card ι * lf2OutputCount c + Fintype.card ι * ∑ r : ι, c r := by
  have hcs : (∑ r : ι, (c r : ℤ)) ^ 2 ≤
      (Fintype.card ι : ℤ) * ∑ r : ι, (c r : ℤ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun r => (c r : ℤ))
    simpa [Finset.card_univ] using h
  have hchoose : ∀ r : ι, 2 * ((c r).choose 2 : ℤ) + (c r : ℤ) = (c r : ℤ) ^ 2 := by
    intro r
    have hnat' : 2 * (c r).choose 2 + c r = c r * c r := by
      cases hr : c r with
      | zero => simp
      | succ k =>
        have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
          rw [Nat.choose_two_right]
          simpa using Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
        rw [hnat]
        ring
    have hz : ((2 * (c r).choose 2 + c r : ℕ) : ℤ) = ((c r * c r : ℕ) : ℤ) :=
      congrArg Nat.cast hnat'
    push_cast at hz
    linarith [sq (c r : ℤ)]
  have hsum_eq : ∑ r : ι, (c r : ℤ) ^ 2 =
      2 * (lf2OutputCount c : ℤ) + (∑ r : ι, c r : ℤ) := by
    unfold lf2OutputCount
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => (hchoose r).symm
  have hfinal : ((∑ r : ι, c r : ℕ) : ℤ) ^ 2 ≤
      ((2 * Fintype.card ι * lf2OutputCount c + Fintype.card ι * ∑ r : ι, c r : ℕ) : ℤ) := by
    push_cast
    nlinarith [hcs, hsum_eq]
  exact_mod_cast hfinal

/-- Deterministic LF2 constant-sample-size threshold (`arXiv:2102.02126`, Section 3.1.1):
if `m = ∑ r, c r ≥ 3 C` across `C = Fintype.card ι` categories, forming all intra-category pairs
produces at least `m` samples. -/
theorem lf2OutputCount_ge_sum {ι : Type*} [Fintype ι] (c : ι → ℕ)
    (hm : 3 * Fintype.card ι ≤ ∑ r : ι, c r) :
    ∑ r : ι, c r ≤ lf2OutputCount c := by
  by_cases hC : Fintype.card ι = 0
  · have hzero : ∑ r : ι, c r = 0 := by
      rw [Fintype.card_eq_zero_iff] at hC
      simp
    omega
  · have hCpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hC
    have hbound := two_mul_card_mul_lf2OutputCount_add c
    set m := ∑ r : ι, c r
    set C := Fintype.card ι
    have h1 : 2 * C * m + C * m ≤ m ^ 2 := by
      calc
        2 * C * m + C * m = (3 * C) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m hm
        _ = m ^ 2 := (sq m).symm
    have h2 : 2 * C * m ≤ 2 * C * lf2OutputCount c := by omega
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- Specialization of the LF2 threshold to the `(q^b - 1) / 2` nonzero BKW categories for odd `q`:
a sample size `m ≥ 3 * ((q^b - 1) / 2)` keeps the sample size non-decreasing under full LF2
(`arXiv:2102.02126`, Section 3.1.1). -/
theorem lf2OutputCount_bkwCategories_ge {q b : ℕ} [NeZero q] (hq : Odd q)
    (c : { C // C ∈ bkwNonzeroCategories q b } → ℕ)
    (hm : 3 * ((q ^ b - 1) / 2) ≤ ∑ r, c r) :
    ∑ r, c r ≤ lf2OutputCount c := by
  apply lf2OutputCount_ge_sum c
  simpa [Fintype.card_coe, card_bkwNonzeroCategories hq] using hm

/-! ### Section 3.1.2: Sample Amplification by Triples -/

/-- The index set of signed triple combinations from `m` initial samples: an unordered triple of
indices together with two relative signs `(s₂, s₃) ∈ Bool × Bool`, avoiding duplicate overall
negations (`arXiv:2102.02126`, Section 3.1.2). -/
def amplifiedTriples (m : ℕ) : Finset (Finset (Fin m) × Bool × Bool) :=
  ((Finset.univ : Finset (Fin m)).powersetCard 3) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))

/-- Triple sample amplification from `m` samples yields exactly `4 * m.choose 3` combined samples
(`arXiv:2102.02126`, Section 3.1.2). -/
theorem card_amplifiedTriples (m : ℕ) :
    (amplifiedTriples m).card = 4 * m.choose 3 := by
  unfold amplifiedTriples
  rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Finset.card_univ, Fintype.card_bool]
  ring

/-- Any signed triple combination of three LWE samples is a valid LWE sample with the
corresponding signed triple error (`arXiv:2102.02126`, Section 3.1.2). -/
theorem isLWESample_triple {n q : ℕ} {a₁ a₂ a₃ s : Fin n → ZMod q}
    {e₁ e₂ e₃ b₁ b₂ b₃ ε₁ ε₂ ε₃ : ZMod q}
    (h₁ : IsLWESample a₁ s e₁ b₁) (h₂ : IsLWESample a₂ s e₂ b₂) (h₃ : IsLWESample a₃ s e₃ b₃) :
    IsLWESample (ε₁ • a₁ + ε₂ • a₂ + ε₃ • a₃) s (ε₁ * e₁ + ε₂ * e₂ + ε₃ * e₃)
      (ε₁ * b₁ + ε₂ * b₂ + ε₃ * b₃) := by
  rw [isLWESample_iff] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

/-- Combining three independent `𝓝(0, v)` Gaussian errors increases the variance by a factor of `3`
(standard deviation factor `√3`) (`arXiv:2102.02126`, Section 3.1.2). -/
theorem gaussianReal_triple_conv (v : ℝ≥0) :
    (gaussianReal 0 v ∗ gaussianReal 0 v) ∗ gaussianReal 0 v = gaussianReal 0 (3 * v) := by
  rw [gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal, add_zero, add_zero]
  congr 1
  ring

/-! ### Sections 3.2, 4.1, and 4.3: Hypothesis Testing & Hypothesis Space Cardinalities -/

/-- Equivalence of the reduced LWE equation `eq:LWEDistinguish`
(`b = ∑ᵢ aᵢ sᵢ + e ↔ b - ∑ᵢ aᵢ sᵢ = e`, `arXiv:2102.02126`, Section 3.2). -/
theorem lweDistinguish_iff {k q : ℕ} (a s : Fin k → ZMod q) (e b : ZMod q) :
    b = (∑ i : Fin k, a i * s i) + e ↔ b - ∑ i : Fin k, a i * s i = e := by
  constructor <;> intro h
  · rw [h, add_sub_cancel_left]
  · rw [← h, add_sub_cancel]

/-- The full hypothesis space `ZMod q^k` has cardinality `q^k` (`arXiv:2102.02126`, Section 3.2). -/
theorem card_fullHypotheses (q k : ℕ) [NeZero q] :
    Fintype.card (Fin k → ZMod q) = q ^ k := by
  simp [ZMod.card]

/-- Single-coordinate pruned residues `{x ∈ ZMod q : |x.valMinAbs| ≤ d}` have cardinality
`2d + 1` whenever `2d + 1 ≤ q`. -/
theorem card_prunedCoord {q d : ℕ} [NeZero q] (hd : 2 * d + 1 ≤ q) :
    (Finset.univ.filter fun x : ZMod q => |x.valMinAbs| ≤ (d : ℤ)).card = 2 * d + 1 := by
  let S : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)
  have hS_card : S.card = 2 * d + 1 := by
    simp only [S, Int.card_Icc]
    omega
  have himg : S.image (Int.cast : ℤ → ZMod q) =
      Finset.univ.filter fun x : ZMod q => |x.valMinAbs| ≤ (d : ℤ) := by
    ext x
    simp only [Finset.mem_image, S, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hy_range : y * 2 ∈ Set.Ioc (-(q : ℤ)) (q : ℤ) := by
        constructor <;> omega
      have hval : ((y : ZMod q).valMinAbs) = y := (ZMod.valMinAbs_spec (y : ZMod q) y).mpr
        ⟨rfl, hy_range⟩
      rw [hval, abs_le]
      exact ⟨hy1, hy2⟩
    · intro hx
      refine ⟨x.valMinAbs, abs_le.mp hx, ZMod.coe_valMinAbs x⟩
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod q) (S : Set ℤ) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    simp only [Finset.mem_coe, S, Finset.mem_Icc] at hy₁ hy₂
    have h1 : ((y₁ : ZMod q).valMinAbs) = y₁ := (ZMod.valMinAbs_spec (y₁ : ZMod q) y₁).mpr
      ⟨rfl, ⟨by omega, by omega⟩⟩
    have h2 : ((y₂ : ZMod q).valMinAbs) = y₂ := (ZMod.valMinAbs_spec (y₂ : ZMod q) y₂).mpr
      ⟨rfl, ⟨by omega, by omega⟩⟩
    rw [← h1, ← h2, hEq]
  rw [← himg, Finset.card_image_of_injOn hinj, hS_card]

/-- The pruned hypothesis set `prunedHypotheses q k d` of vectors in `ZMod q^k` with each
centered coordinate of magnitude at most `d` has cardinality `(2d + 1)^k` whenever `2d + 1 ≤ q`
(`arXiv:2102.02126`, Sections 4.1 and 4.3, `eq:ExhaustiveLimited` & `eq:SamplesLimHypTheory`). -/
theorem card_prunedHypotheses {q k d : ℕ} [NeZero q] (hd : 2 * d + 1 ≤ q) :
    (prunedHypotheses q k d).card = (2 * d + 1) ^ k := by
  let coordSet : Finset (ZMod q) := Finset.univ.filter fun x : ZMod q => |x.valMinAbs| ≤ (d : ℤ)
  have hpi : prunedHypotheses q k d =
      Fintype.piFinset (fun _ : Fin k => coordSet) := by
    ext α
    simp [mem_prunedHypotheses, Fintype.mem_piFinset, coordSet]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_prunedCoord hd]

end Papers.arxiv_2102_02126
