module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Zjawin, Elie Wolfe, Robert W.
   Spekkens, "Restricted Hidden Cardinality Constraints in Causal Models", arXiv:2109.05656,
   https://arxiv.org/abs/2109.05656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Binary Spin Outcomes and Monomial Expectation Conversion Formula

This module formalizes the `{-1, 1}` binary spin carrier (`SpinVal`) and the conversion formula
expressing finite joint probability distributions on `{-1, 1}^n` in terms of their monomial
expectations from Section 5 of *Restricted Hidden Cardinality Constraints in Causal Models*
(`arXiv:2109.05656`, Beata Zjawin, Elie Wolfe, Robert W. Spekkens) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_05656.SpinVal`, `Papers.arxiv_2109_05656.posSpin`,
  `Papers.arxiv_2109_05656.negSpin`, `Papers.arxiv_2109_05656.valReal`,
  `Papers.arxiv_2109_05656.boolEquivSpinVal`, `Papers.arxiv_2109_05656.sum_spinVal`:
  genuine `{-1, 1}` binary outcome carrier and finite-sum utilities.
- `Papers.arxiv_2109_05656.spinMonomialExpec`,
  `Papers.arxiv_2109_05656.prob_eq_spinMonomialExpec_sum`,
  `Papers.arxiv_2109_05656.prob_eq_spinMonomialExpec_sum_powersetCard`,
  `Papers.arxiv_2109_05656.prob_eq_spinMonomialExpec_sum_orderEmb`:
  expectation conversion formulas for $n$ binary `{-1, 1}` variables.

## Source correspondence

- `example_long.tex`, Section 5:
  `SpinVal`, `spinMonomialExpec`, `prob_eq_spinMonomialExpec_sum_all`,
  `prob_eq_spinMonomialExpec_sum`, `prob_eq_spinMonomialExpec_sum_powersetCard`,
  `prob_eq_spinMonomialExpec_sum_orderEmb`, `prob_spinVal_eq_one_add_expec`,
  `sum_valReal_mul_eq_one_or_neg_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2109_05656

/-! ### 1. Genuine `{-1, 1}` Binary Outcome Carrier -/

section SpinCarrier

/-- Binary outcome taking values strictly in `{-1, 1} ⊂ ℤ`. -/
@[ext]
structure SpinVal : Type where
  /-- Integer representative in `{-1, 1}`. -/
  val : ℤ
  /-- Proof that `val` equals `-1` or `1`. -/
  eq_neg_one_or_one : val = -1 ∨ val = 1

/-- The positive binary outcome `+1`. -/
def posSpin : SpinVal := ⟨1, .inr rfl⟩

/-- The negative binary outcome `-1`. -/
def negSpin : SpinVal := ⟨-1, .inl rfl⟩

/-- Distinctness of `posSpin` and `negSpin`. -/
theorem posSpin_ne_negSpin : posSpin ≠ negSpin := by
  intro h
  have hv := congrArg SpinVal.val h
  simp [posSpin, negSpin] at hv

/-- Exhaustive binary case split on `SpinVal`. -/
lemma SpinVal.cases (s : SpinVal) : s = negSpin ∨ s = posSpin := by
  rcases s.eq_neg_one_or_one with h | h
  · exact .inl (SpinVal.ext h)
  · exact .inr (SpinVal.ext h)

/-- Canonical bijection between `Bool` and `SpinVal` sending `false` to `+1` and `true` to `-1`. -/
def boolEquivSpinVal : Bool ≃ SpinVal where
  toFun b := if b then negSpin else posSpin
  invFun s := decide (s.val = -1)
  left_inv b := by cases b <;> decide
  right_inv s := by
    rcases s.cases with rfl | rfl
    · simp [negSpin]
    · simp [posSpin]

/-- Forward application of `boolEquivSpinVal` at `false`. -/
@[simp, grind =]
lemma boolEquivSpinVal_false : boolEquivSpinVal false = posSpin := rfl

/-- Forward application of `boolEquivSpinVal` at `true`. -/
@[simp, grind =]
lemma boolEquivSpinVal_true : boolEquivSpinVal true = negSpin := rfl

/-- Inverse application of `boolEquivSpinVal` at `posSpin`. -/
@[simp, grind =]
lemma boolEquivSpinVal_symm_posSpin : boolEquivSpinVal.symm posSpin = false := rfl

/-- Inverse application of `boolEquivSpinVal` at `negSpin`. -/
@[simp, grind =]
lemma boolEquivSpinVal_symm_negSpin : boolEquivSpinVal.symm negSpin = true := rfl

/-- Decidable equality on `SpinVal`. -/
instance : DecidableEq SpinVal := fun a b ↦
  decidable_of_iff (a.val = b.val) ⟨fun h ↦ SpinVal.ext h, congrArg SpinVal.val⟩

/-- Finite type instance on `SpinVal`. -/
instance : Fintype SpinVal := Fintype.ofEquiv Bool boolEquivSpinVal

/-- Nonemptiness of `SpinVal`. -/
instance : Nonempty SpinVal := ⟨posSpin⟩

/-- `SpinVal` has cardinality `2`. -/
@[simp]
lemma card_spinVal : Fintype.card SpinVal = 2 := by
  rw [Fintype.card_congr boolEquivSpinVal.symm, Fintype.card_bool]

/-- Universal quantification over `SpinVal` reduces to `-1` and `+1`. -/
lemma forall_spinVal_iff {P : SpinVal → Prop} :
    (∀ s : SpinVal, P s) ↔ P negSpin ∧ P posSpin :=
  ⟨fun h ↦ ⟨h negSpin, h posSpin⟩, fun ⟨hn, hp⟩ s ↦ by
    rcases s.cases with rfl | rfl <;> assumption⟩

/-- Existential quantification over `SpinVal` reduces to `-1` or `+1`. -/
lemma exists_spinVal_iff {P : SpinVal → Prop} :
    (∃ s : SpinVal, P s) ↔ P negSpin ∨ P posSpin :=
  ⟨fun ⟨s, hs⟩ ↦ by rcases s.cases with rfl | rfl <;> [exact .inl hs; exact .inr hs],
    fun h ↦ h.elim (fun hn ↦ ⟨negSpin, hn⟩) (fun hp ↦ ⟨posSpin, hp⟩)⟩

/-- Summation over `SpinVal` expands as the sum at `-1` and `+1`. -/
lemma sum_spinVal {M : Type*} [AddCommMonoid M] (f : SpinVal → M) :
    (∑ s : SpinVal, f s) = f negSpin + f posSpin := by
  rw [← boolEquivSpinVal.sum_comp, Fintype.sum_bool, boolEquivSpinVal_true,
    boolEquivSpinVal_false]

/-- Product over `SpinVal` expands as the product at `-1` and `+1`. -/
lemma prod_spinVal {M : Type*} [CommMonoid M] (f : SpinVal → M) :
    (∏ s : SpinVal, f s) = f negSpin * f posSpin := by
  rw [← boolEquivSpinVal.prod_comp, Fintype.prod_bool, boolEquivSpinVal_true,
    boolEquivSpinVal_false]

/-- Real-valued embedding of `SpinVal` into `{-1, 1} ⊂ ℝ`. -/
def valReal (s : SpinVal) : ℝ := (s.val : ℝ)

/-- Definitional equality unfolding `valReal`. -/
lemma valReal_def (s : SpinVal) : valReal s = (s.val : ℝ) := rfl

/-- `valReal` maps `posSpin` to `1`. -/
@[simp, grind =]
lemma valReal_posSpin : valReal posSpin = 1 := by norm_num [valReal, posSpin]

/-- `valReal` maps `negSpin` to `-1`. -/
@[simp, grind =]
lemma valReal_negSpin : valReal negSpin = -1 := by norm_num [valReal, negSpin]

/-- Every real spin value equals `1` or `-1`. -/
lemma valReal_eq_one_or_neg_one (s : SpinVal) : valReal s = 1 ∨ valReal s = -1 := by
  rcases s.cases with rfl | rfl <;> simp

/-- Self-multiplication identity `valReal s * valReal s = 1`. -/
@[simp, grind =]
lemma valReal_mul_self (s : SpinVal) : valReal s * valReal s = 1 := by
  rcases s.cases with rfl | rfl <;> simp

/-- Unit-square identity `(valReal s)^2 = 1`. -/
@[simp, grind =]
lemma valReal_sq (s : SpinVal) : (valReal s) ^ 2 = 1 := by
  rcases s.cases with rfl | rfl <;> simp

/-- Unit absolute value `|valReal s| = 1`. -/
@[simp, grind =]
lemma abs_valReal (s : SpinVal) : |valReal s| = 1 := by
  rcases s.cases with rfl | rfl <;> simp

/-- The range of `valReal` is exactly `{-1, 1} ⊂ ℝ`. -/
lemma range_valReal : Set.range valReal = ({-1, 1} : Set ℝ) := by
  ext r
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, exists_spinVal_iff,
    valReal_negSpin, valReal_posSpin, eq_comm]

/-- Compatibility of `boolEquivSpinVal` with `CommunicationComplexity.boolSign`. -/
@[simp]
lemma valReal_boolEquivSpinVal (b : Bool) :
    valReal (boolEquivSpinVal b) = CommunicationComplexity.boolSign b := by
  cases b <;> simp

/-- Compatibility of `boolEquivSpinVal.symm` with `CommunicationComplexity.boolSign`. -/
@[simp]
lemma boolSign_boolEquivSpinVal_symm (s : SpinVal) :
    CommunicationComplexity.boolSign (boolEquivSpinVal.symm s) = valReal s := by
  simpa using (valReal_boolEquivSpinVal (boolEquivSpinVal.symm s)).symm

end SpinCarrier

/-! ### 2. Expectation Conversion Formula for `{-1, 1}` Variables -/

section ExpectationConversion

/-- Expectation value $\langle \prod_{i \in S} V_i \rangle_p$ of the spin monomial indexed by
$S \subseteq \{0, \dots, n - 1\}$ under $p : (\mathrm{Fin}\,n \to \mathrm{SpinVal}) \to \mathbb{R}$.
-/
def spinMonomialExpec {n : ℕ} (p : (Fin n → SpinVal) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ v : Fin n → SpinVal, p v * ∏ i ∈ S, valReal (v i)

/-- Definitional equality unfolding `spinMonomialExpec`. -/
lemma spinMonomialExpec_def {n : ℕ} (p : (Fin n → SpinVal) → ℝ) (S : Finset (Fin n)) :
    spinMonomialExpec p S = ∑ v : Fin n → SpinVal, p v * ∏ i ∈ S, valReal (v i) := rfl

/-- The empty-subset expectation $\langle 1 \rangle_p$ equals the total sum of `p`. -/
@[simp]
lemma spinMonomialExpec_empty {n : ℕ} (p : (Fin n → SpinVal) → ℝ) :
    spinMonomialExpec p ∅ = ∑ v : Fin n → SpinVal, p v := by
  simp [spinMonomialExpec_def]

/-- For a probability distribution `p`, the empty-subset expectation equals `1`. -/
lemma spinMonomialExpec_empty_of_isProbDist {n : ℕ} {p : (Fin n → SpinVal) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) : spinMonomialExpec p ∅ = 1 := by
  rw [spinMonomialExpec_empty, hp.sum_eq_one]

/-- Every monomial expectation of a probability distribution on `{-1, 1}^n` has absolute value
at most `1`. -/
lemma abs_spinMonomialExpec_le_one {n : ℕ} {p : (Fin n → SpinVal) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (S : Finset (Fin n)) :
    |spinMonomialExpec p S| ≤ 1 := by
  rw [spinMonomialExpec_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ v : Fin n → SpinVal, |p v * ∏ i ∈ S, valReal (v i)| = p v := fun v ↦ by
    rw [abs_mul, Finset.abs_prod]
    have hprod : (∏ i ∈ S, |valReal (v i)|) = 1 := by simp
    rw [hprod, mul_one, abs_of_nonneg (hp.nonneg v)]
  simp_rw [hterm]
  exact hp.sum_eq_one.le

/-- Full Walsh–Fourier expansion of any real function `p` on `Fin n → SpinVal` in terms of its
monomial expectations. -/
theorem prob_eq_spinMonomialExpec_sum_all {n : ℕ} (p : (Fin n → SpinVal) → ℝ)
    (v : Fin n → SpinVal) :
    p v = (1 / (2 : ℝ) ^ n) *
      ∑ S : Finset (Fin n), (∏ i ∈ S, valReal (v i)) * spinMonomialExpec p S := by
  let e : CommunicationComplexity.Hypercube n ≃ (Fin n → SpinVal) :=
    Equiv.piCongrRight fun _ ↦ boolEquivSpinVal
  have hinv := CommunicationComplexity.walsh_inversion (p ∘ e) (e.symm v)
  have hv : (p ∘ e) (e.symm v) = p v := congrArg p (e.apply_symm_apply v)
  rw [hv] at hinv
  refine hinv.trans ?_
  rw [one_div]
  exact congrArg (((2 : ℝ) ^ n)⁻¹ * ·) (Finset.sum_congr rfl fun S _ ↦ by
    have hchar : ∀ x : CommunicationComplexity.Hypercube n,
        CommunicationComplexity.walshChar S x = ∏ i ∈ S, valReal (e x i) := fun x ↦ by
      rw [CommunicationComplexity.walshChar_eq_prod_boolSign]
      exact Finset.prod_congr rfl fun i _ ↦ (valReal_boolEquivSpinVal (x i)).symm
    have hcoeff : CommunicationComplexity.walshCoeff (p ∘ e) S = spinMonomialExpec p S := by
      rw [CommunicationComplexity.walshCoeff_def, spinMonomialExpec_def]
      simp_rw [hchar]
      exact e.sum_comp fun w ↦ p w * ∏ i ∈ S, valReal (w i)
    have hcharv : CommunicationComplexity.walshChar S (e.symm v) = ∏ i ∈ S, valReal (v i) := by
      simpa [e.apply_symm_apply v] using hchar (e.symm v)
    rw [hcoeff, hcharv, mul_comm])

/-- Conversion formula expressing a probability distribution `p` on `{-1, 1}^n` in terms of
nonempty monomial expectations $\langle \prod_{i \in S} V_i \rangle_p$. -/
theorem prob_eq_spinMonomialExpec_sum {n : ℕ} {p : (Fin n → SpinVal) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (v : Fin n → SpinVal) :
    p v = (1 / (2 : ℝ) ^ n) * (1 +
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (∏ i ∈ S, valReal (v i)) * spinMonomialExpec p S) := by
  rw [prob_eq_spinMonomialExpec_sum_all p v, Finset.powerset_univ]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp [spinMonomialExpec_empty_of_isProbDist hp]

/-- Subset-cardinality graded conversion formula summing over $k \in \{1, \dots, n\}$ and
subsets of cardinality $k$. -/
theorem prob_eq_spinMonomialExpec_sum_powersetCard {n : ℕ} {p : (Fin n → SpinVal) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (v : Fin n → SpinVal) :
    p v = (1 / (2 : ℝ) ^ n) * (1 + ∑ k ∈ Finset.Icc 1 n,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ S, valReal (v i)) * spinMonomialExpec p S) := by
  rw [prob_eq_spinMonomialExpec_sum hp v]
  congr 2
  have hpart : (Finset.univ : Finset (Fin n)).powerset.erase ∅ =
      (Finset.Icc 1 n).biUnion (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext S
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hne, hsub⟩
      refine ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), ?_⟩,
        hsub, rfl⟩
      simpa using S.card_le_univ
    · rintro ⟨k, ⟨hk1, _⟩, hsub, hcard⟩
      refine ⟨?_, hsub⟩
      intro h0
      simp [h0] at hcard
      omega
  rw [hpart, Finset.sum_biUnion]
  intro k _ l _ hkl
  refine Finset.disjoint_left.mpr fun S hk hl ↦ hkl ?_
  rw [Finset.mem_powersetCard] at hk hl
  exact hk.2.symm.trans hl.2

private def orderEmbEquivPowersetCard (n k : ℕ) :
    (Fin k ↪o Fin n) ≃ {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k}
    where
  toFun f := ⟨Finset.univ.map f.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  invFun S := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  left_inv f := by
    have hcard : (Finset.univ.map f.toEmbedding).card = k := by simp
    exact (Finset.orderEmbOfFin_unique' hcard (f := f) fun j ↦ by simp).symm
  right_inv S := by
    ext x
    have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    have hrange := Finset.range_orderEmbOfFin S.1 hcard
    simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
    exact Set.ext_iff.mp hrange x

/-- Ordered-index conversion formula matching $\sum_{k=1}^n \sum_{i_1 < \dots < i_k}
v_{i_1} \cdots v_{i_k} \langle V_{i_1} \cdots V_{i_k} \rangle_p$. -/
theorem prob_eq_spinMonomialExpec_sum_orderEmb {n : ℕ} {p : (Fin n → SpinVal) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (v : Fin n → SpinVal) :
    p v = (1 / (2 : ℝ) ^ n) * (1 + ∑ k ∈ Finset.Icc 1 n, ∑ f : Fin k ↪o Fin n,
      (∏ j : Fin k, valReal (v (f j))) *
        spinMonomialExpec p (Finset.univ.map f.toEmbedding)) := by
  rw [prob_eq_spinMonomialExpec_sum_powersetCard hp v]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (Finset.univ : Finset (Fin n)).powersetCard k |>.sum_coe_sort
    (fun S ↦ (∏ i ∈ S, valReal (v i)) * spinMonomialExpec p S)]
  rw [← (orderEmbEquivPowersetCard n k).sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  dsimp only [orderEmbEquivPowersetCard, Equiv.coe_fn_mk]
  rw [Finset.prod_map]
  rfl

/-- Single-variable ($n = 1$) conversion formula: `p x = (1 / 2) * (1 + x * ⟨X⟩_p)`. -/
lemma prob_spinVal_eq_one_add_expec {p : SpinVal → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (x : SpinVal) :
    p x = (1 / 2 : ℝ) * (1 + valReal x * ∑ s : SpinVal, valReal s * p s) := by
  have hsum : p negSpin + p posSpin = 1 := by rw [← sum_spinVal, hp.sum_eq_one]
  rw [sum_spinVal]
  rcases x.cases with rfl | rfl <;> simp <;> linarith

/-- A binary distribution on `SpinVal` has expectation `+1` iff it is concentrated at `+1`, and
expectation `-1` iff it is concentrated at `-1`. -/
lemma sum_valReal_mul_eq_one_or_neg_one_iff {p : SpinVal → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ((∑ s : SpinVal, valReal s * p s = 1) ↔ (p posSpin = 1 ∧ p negSpin = 0)) ∧
      ((∑ s : SpinVal, valReal s * p s = -1) ↔ (p posSpin = 0 ∧ p negSpin = 1)) := by
  have hsum : p negSpin + p posSpin = 1 := by rw [← sum_spinVal, hp.sum_eq_one]
  rw [sum_spinVal]
  simp only [valReal_negSpin, valReal_posSpin]
  exact ⟨⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩,
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩⟩

end ExpectationConversion

end Papers.arxiv_2109_05656
