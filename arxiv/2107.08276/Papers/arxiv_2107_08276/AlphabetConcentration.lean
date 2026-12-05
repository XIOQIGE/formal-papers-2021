module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Eswarathasan, Xiaolong Han, "Fractal
   uncertainty principle for discrete Cantor sets with random alphabets", arXiv:2107.08276,
   https://arxiv.org/abs/2107.08276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08276.MetricConcentration
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Concentration of Measure in the Space of Alphabets

Formalization under standard Lean axioms of the concentration of measure framework for spaces of
fixed-size alphabets $\mathbb{A}(M, A)$ and partial permutations $\Pi(M, A)$:

1. **Alphabet metric and probability space**: `Papers.arxiv_2107_08276.Alphabet` equipped with
   the symmetric-difference metric `d(Ac₁, Ac₂) = #(Ac₁ ∆ Ac₂)`, cardinality `M.choose A`, and
   uniform counting probability and expectation (`alphabetProb`, `alphabetExpectation`,
   `alphabetRealExpectation`, `permProb`, `permExpectation`).
2. **Projection from partial permutations to alphabets**: `permToAlphabet`, its surjectivity,
   uniform fiber cardinality `A!`, and preservation of uniform expectation and probability.
3. **Concentration inequalities**: finite metric space concentration via metric space length
   (`concentration_finite_metric_space`, together with the trivial diameter bound
   `hasMetricLengthAtMost_diam`), concentration on partial permutations
   (`concentration_perm_space`), and concentration on alphabets (`concentration_alphabet_space`).
4. **Metric and Lipschitz comparison bounds**: the sharp factor-`2` bounds
   `dist_permToAlphabet_le_two_mul_dist` and `finLipschitzNorm_comp_permToAlphabet_le`, together
   with concrete separation witnesses showing that factor `1` fails on `Alphabet 3 2`.

## Main declarations

* `Papers.arxiv_2107_08276.Alphabet`, `Papers.arxiv_2107_08276.alphabet_def`,
  `Papers.arxiv_2107_08276.Alphabet.val`, `Papers.arxiv_2107_08276.Alphabet.val_def`,
  `Papers.arxiv_2107_08276.Alphabet.card_eq`, `Papers.arxiv_2107_08276.Alphabet.ext`,
  `Papers.arxiv_2107_08276.alphabetEquivPowersetCard`, `Papers.arxiv_2107_08276.card_alphabet`,
  `Papers.arxiv_2107_08276.dist_alphabet`,
  `Papers.arxiv_2107_08276.dist_alphabet_eq_sdiff_add_sdiff`,
  `Papers.arxiv_2107_08276.dist_alphabet_eq_two_mul_card_sdiff`
* `Papers.arxiv_2107_08276.alphabetProb`, `Papers.arxiv_2107_08276.alphabetProb_def`,
  `Papers.arxiv_2107_08276.alphabetProb_coe_finset`,
  `Papers.arxiv_2107_08276.alphabetProb_empty`, `Papers.arxiv_2107_08276.alphabetProb_univ`,
  `Papers.arxiv_2107_08276.alphabetProb_nonneg`,
  `Papers.arxiv_2107_08276.alphabetProb_le_one`, `Papers.arxiv_2107_08276.alphabetProb_compl`,
  `Papers.arxiv_2107_08276.alphabetProb_univ_diff`, `Papers.arxiv_2107_08276.alphabetProb_mono`,
  `Papers.arxiv_2107_08276.alphabetProb_union_le`,
  `Papers.arxiv_2107_08276.alphabetProb_biUnion_le`,
  `Papers.arxiv_2107_08276.alphabetProb_univ_diff_biInter_le`
* `Papers.arxiv_2107_08276.alphabetExpectation`,
  `Papers.arxiv_2107_08276.alphabetExpectation_def`,
  `Papers.arxiv_2107_08276.alphabetExpectation_const`,
  `Papers.arxiv_2107_08276.alphabetRealExpectation`,
  `Papers.arxiv_2107_08276.alphabetRealExpectation_def`,
  `Papers.arxiv_2107_08276.alphabetRealExpectation_const`,
  `Papers.arxiv_2107_08276.alphabetRealExpectation_mono`
* `Papers.arxiv_2107_08276.permProb`, `Papers.arxiv_2107_08276.permProb_def`,
  `Papers.arxiv_2107_08276.permProb_coe_finset`, `Papers.arxiv_2107_08276.permProb_nonneg`,
  `Papers.arxiv_2107_08276.permProb_le_one`, `Papers.arxiv_2107_08276.permExpectation`,
  `Papers.arxiv_2107_08276.permExpectation_def`
* `Papers.arxiv_2107_08276.permToAlphabet`, `Papers.arxiv_2107_08276.permToAlphabet_def`,
  `Papers.arxiv_2107_08276.permToAlphabet_val`,
  `Papers.arxiv_2107_08276.permToAlphabet_surjective`,
  `Papers.arxiv_2107_08276.card_fiber_permToAlphabet`,
  `Papers.arxiv_2107_08276.permExpectation_comp_permToAlphabet`,
  `Papers.arxiv_2107_08276.permProb_preimage_permToAlphabet`
* `Papers.arxiv_2107_08276.hasMetricLengthAtMost_diam`,
  `Papers.arxiv_2107_08276.concentration_finite_metric_space`,
  `Papers.arxiv_2107_08276.concentration_perm_space`,
  `Papers.arxiv_2107_08276.concentration_alphabet_space`
* `Papers.arxiv_2107_08276.dist_permToAlphabet_le_two_mul_dist`,
  `Papers.arxiv_2107_08276.finLipschitzNorm_comp_permToAlphabet_le`,
  `Papers.arxiv_2107_08276.exists_dist_perm_lt_dist_alphabet`,
  `Papers.arxiv_2107_08276.exists_finLipschitzNorm_comp_permToAlphabet_gt`

## Source correspondence

* `main.tex` (`arXiv:2107.08276`, Section 2):
  * `\label{eq:prob}`: `Papers.arxiv_2107_08276.alphabetProb`,
    `Papers.arxiv_2107_08276.card_alphabet`.
  * `\label{eq:dist}`: `Papers.arxiv_2107_08276.instMetricSpaceAlphabet`,
    `Papers.arxiv_2107_08276.dist_alphabet`,
    `Papers.arxiv_2107_08276.dist_alphabet_eq_sdiff_add_sdiff`.
  * `\label{sec:comM}`, `\label{defn:length}`: `HasMetricLengthAtMost`,
    `Papers.arxiv_2107_08276.hasMetricLengthAtMost_diam`.
  * `\label{thm:com}`: `Papers.arxiv_2107_08276.concentration_finite_metric_space`.
  * `\label{sec:comP}`, `\label{thm:comP}`: `Papers.arxiv_2107_08276.permProb`,
    `Papers.arxiv_2107_08276.permExpectation`,
    `Papers.arxiv_2107_08276.concentration_perm_space`.
  * `\label{sec:comA}`, `\label{thm:comA}`: `Papers.arxiv_2107_08276.permToAlphabet`,
    `Papers.arxiv_2107_08276.permToAlphabet_surjective`,
    `Papers.arxiv_2107_08276.card_fiber_permToAlphabet`,
    `Papers.arxiv_2107_08276.permExpectation_comp_permToAlphabet`,
    `Papers.arxiv_2107_08276.permProb_preimage_permToAlphabet`,
    `Papers.arxiv_2107_08276.concentration_alphabet_space`.

## Formalization notes

* **Section 2.3 metric and Lipschitz comparison discrepancy**: In the source proof of
  `\label{thm:comA}`, the intermediate inequality `d^p(π₁, π₂) ≥ d(P(π₁), P(π₂))` and the
  consequent Lipschitz bound `‖F ∘ P‖_Lip ≤ ‖F‖_Lip` omit a factor of `2` because replacing a
  single digit changes the symmetric difference by `2`. The sharp true bounds are
  `d(P(π₁), P(π₂)) ≤ 2 d^p(π₁, π₂)` (`dist_permToAlphabet_le_two_mul_dist`) and
  `‖F ∘ P‖_Lip ≤ 2 ‖F‖_Lip` (`finLipschitzNorm_comp_permToAlphabet_le`), while
  `exists_dist_perm_lt_dist_alphabet` and `exists_finLipschitzNorm_comp_permToAlphabet_gt`
  exhibit concrete counterexamples to the unscaled inequalities on `Alphabet 3 2`. The conclusion
  of `\label{thm:comA}` itself remains valid as stated and is proved here directly via complex
  swap-Lipschitz concentration on uniform fixed-size subsets
  (`powersetCard_complex_concentration`).
-/

@[expose] public section

namespace Papers.arxiv_2107_08276

open Finset

/-! ### 1. Space of Alphabets and Symmetric-Difference Metric -/

section AlphabetSpace

/-- An alphabet of cardinality `A` drawn from the base `{0, ..., M - 1}`. -/
def Alphabet (M A : ℕ) : Type :=
  {s : Finset (Fin M) // s.card = A}

/-- Definitional unfolding of `Papers.arxiv_2107_08276.Alphabet`. -/
theorem alphabet_def (M A : ℕ) : Alphabet M A = {s : Finset (Fin M) // s.card = A} := rfl

/-- The underlying finite set of digits of an `Alphabet M A`. -/
def Alphabet.val {M A : ℕ} (a : Alphabet M A) : Finset (Fin M) := a.1

/-- Definitional unfolding of `Papers.arxiv_2107_08276.Alphabet.val`. -/
theorem Alphabet.val_def {M A : ℕ} (a : Alphabet M A) : a.val = a.1 := rfl

/-- Every `a : Alphabet M A` has cardinality `A`. -/
@[simp, grind =]
theorem Alphabet.card_eq {M A : ℕ} (a : Alphabet M A) : a.val.card = A := a.2

/-- Extensionality for `Papers.arxiv_2107_08276.Alphabet`. -/
@[ext]
theorem Alphabet.ext {M A : ℕ} {a₁ a₂ : Alphabet M A} (h : a₁.val = a₂.val) : a₁ = a₂ :=
  Subtype.ext h

@[simp]
theorem Alphabet.mk_val_card_eq {M A : ℕ} (a : Alphabet M A) :
    (⟨a.val, a.card_eq⟩ : Alphabet M A) = a :=
  Alphabet.ext rfl

/-- Coercion of an `Alphabet M A` to its underlying finite set of digits. -/
instance instCoeOutAlphabet (M A : ℕ) : CoeOut (Alphabet M A) (Finset (Fin M)) where
  coe a := a.val

/-- Canonical equivalence between `Alphabet M A` and the `A`-element subsets of `Fin M`. -/
def alphabetEquivPowersetCard (M A : ℕ) :
    Alphabet M A ≃ (Finset.univ : Finset (Fin M)).powersetCard A where
  toFun a := ⟨a.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, a.card_eq⟩⟩
  invFun s := ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Papers.arxiv_2107_08276.alphabetEquivPowersetCard`. -/
theorem alphabetEquivPowersetCard_def (M A : ℕ) (a : Alphabet M A) :
    alphabetEquivPowersetCard M A a =
      ⟨a.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, a.card_eq⟩⟩ := rfl

@[simp, grind =]
theorem alphabetEquivPowersetCard_apply_val (M A : ℕ) (a : Alphabet M A) :
    (alphabetEquivPowersetCard M A a).1 = a.val := rfl

@[simp, grind =]
theorem alphabetEquivPowersetCard_symm_apply_val (M A : ℕ)
    (s : (Finset.univ : Finset (Fin M)).powersetCard A) :
    ((alphabetEquivPowersetCard M A).symm s).val = s.1 := rfl

/-- Decidable equality on `Alphabet M A` inherited from `Finset (Fin M)`. -/
instance instDecidableEqAlphabet (M A : ℕ) : DecidableEq (Alphabet M A) :=
  (alphabetEquivPowersetCard M A).decidableEq

/-- `Fintype` instance on `Alphabet M A` inherited from `Finset.powersetCard`. -/
instance instFintypeAlphabet (M A : ℕ) : Fintype (Alphabet M A) :=
  Fintype.ofEquiv _ (alphabetEquivPowersetCard M A).symm

/-- The number of alphabets of cardinality `A` in base `M` equals `M.choose A`. -/
theorem card_alphabet (M A : ℕ) : Fintype.card (Alphabet M A) = M.choose A := by
  rw [Fintype.card_congr (alphabetEquivPowersetCard M A), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `A ≤ M`, the space `Alphabet M A` is nonempty. -/
theorem Alphabet.nonempty_of_le {M A : ℕ} (hAM : A ≤ M) : Nonempty (Alphabet M A) :=
  Fintype.card_pos_iff.mp (by rw [card_alphabet]; exact Nat.choose_pos hAM)

/-- Symmetric-difference metric `d(a₁, a₂) = #(a₁ ∆ a₂)` on `Alphabet M A`. -/
instance instMetricSpaceAlphabet (M A : ℕ) : MetricSpace (Alphabet M A) where
  dist a₁ a₂ := ((symmDiff a₁.val a₂.val).card : ℝ)
  dist_self a := by simp
  dist_comm a₁ a₂ := by rw [symmDiff_comm]
  dist_triangle a₁ a₂ a₃ := by
    have hsub : symmDiff a₁.val a₃.val ⊆ symmDiff a₁.val a₂.val ∪ symmDiff a₂.val a₃.val := by
      intro x hx
      simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      tauto
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  eq_of_dist_eq_zero {a₁ a₂} h := by
    have h0 : (symmDiff a₁.val a₂.val).card = 0 := by exact_mod_cast h
    exact Alphabet.ext (symmDiff_eq_bot.mp (Finset.card_eq_zero.mp h0))

/-- Explicit symmetric-difference distance formula on `Alphabet M A`. -/
@[simp, grind =]
theorem dist_alphabet {M A : ℕ} (a₁ a₂ : Alphabet M A) :
    dist a₁ a₂ = ((symmDiff a₁.val a₂.val).card : ℝ) := rfl

/-- Expression of the symmetric-difference metric as `#(a₁ \ a₂) + #(a₂ \ a₁)`. -/
theorem dist_alphabet_eq_sdiff_add_sdiff {M A : ℕ} (a₁ a₂ : Alphabet M A) :
    dist a₁ a₂ = ((a₁.val \ a₂.val).card : ℝ) + ((a₂.val \ a₁.val).card : ℝ) := by
  rw [dist_alphabet, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    Nat.cast_add]

/-- Any two alphabets of the same cardinality satisfy `#(a₁ \ a₂) = #(a₂ \ a₁)`. -/
theorem card_sdiff_alphabet_comm {M A : ℕ} (a₁ a₂ : Alphabet M A) :
    (a₁.val \ a₂.val).card = (a₂.val \ a₁.val).card := by
  have h1 := Finset.card_sdiff_add_card_inter a₁.val a₂.val
  have h2 := Finset.card_sdiff_add_card_inter a₂.val a₁.val
  rw [a₁.card_eq] at h1
  rw [a₂.card_eq, Finset.inter_comm] at h2
  omega

/-- The symmetric-difference distance on `Alphabet M A` equals `2 * #(a₁ \ a₂)`. -/
theorem dist_alphabet_eq_two_mul_card_sdiff {M A : ℕ} (a₁ a₂ : Alphabet M A) :
    dist a₁ a₂ = 2 * ((a₁.val \ a₂.val).card : ℝ) := by
  rw [dist_alphabet_eq_sdiff_add_sdiff, ← card_sdiff_alphabet_comm a₁ a₂, two_mul]

end AlphabetSpace

/-! ### 2. Uniform Counting Probability and Expectation -/

section UniformMeasures

/-- Uniform counting probability measure on `Alphabet M A`. -/
noncomputable def alphabetProb {M A : ℕ} (Ω : Set (Alphabet M A)) : ℝ :=
  ((Set.ncard Ω : ℕ) : ℝ) / (Fintype.card (Alphabet M A) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2107_08276.alphabetProb`. -/
theorem alphabetProb_def {M A : ℕ} (Ω : Set (Alphabet M A)) :
    alphabetProb Ω = ((Set.ncard Ω : ℕ) : ℝ) / (Fintype.card (Alphabet M A) : ℝ) := rfl

/-- Evaluation of `Papers.arxiv_2107_08276.alphabetProb` on a `Finset` coerced to a `Set`. -/
@[simp, grind =]
theorem alphabetProb_coe_finset {M A : ℕ} (s : Finset (Alphabet M A)) :
    alphabetProb (s : Set (Alphabet M A)) =
      (s.card : ℝ) / (Fintype.card (Alphabet M A) : ℝ) := by
  rw [alphabetProb_def, Set.ncard_coe_finset]

/-- The uniform probability of the empty set of alphabets is `0`. -/
@[simp]
theorem alphabetProb_empty (M A : ℕ) : alphabetProb (∅ : Set (Alphabet M A)) = 0 := by
  simp [alphabetProb_def]

/-- For `A ≤ M`, the uniform probability of all of `Alphabet M A` is `1`. -/
theorem alphabetProb_univ {M A : ℕ} (hAM : A ≤ M) :
    alphabetProb (Set.univ : Set (Alphabet M A)) = 1 := by
  have hpos : (0 : ℝ) < (Fintype.card (Alphabet M A) : ℝ) := by
    rw [card_alphabet]; exact_mod_cast Nat.choose_pos hAM
  rw [alphabetProb_def, Set.ncard_univ, Nat.card_eq_fintype_card, div_self hpos.ne']

/-- Uniform alphabet probability is nonnegative. -/
theorem alphabetProb_nonneg {M A : ℕ} (Ω : Set (Alphabet M A)) : 0 ≤ alphabetProb Ω := by
  rw [alphabetProb_def]; positivity

/-- Uniform alphabet probability is at most `1`. -/
theorem alphabetProb_le_one {M A : ℕ} (Ω : Set (Alphabet M A)) : alphabetProb Ω ≤ 1 := by
  rw [alphabetProb_def]
  by_cases hcard : Fintype.card (Alphabet M A) = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card (Alphabet M A) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    refine (div_le_one hpos).mpr ?_
    have hle : Set.ncard Ω ≤ Fintype.card (Alphabet M A) := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ Ω) Set.finite_univ
    exact_mod_cast hle

/-- Complement rule for `Papers.arxiv_2107_08276.alphabetProb` when `A ≤ M`. -/
theorem alphabetProb_compl {M A : ℕ} (hAM : A ≤ M) (Ω : Set (Alphabet M A)) :
    alphabetProb Ωᶜ = 1 - alphabetProb Ω := by
  have hpos : (0 : ℝ) < (Fintype.card (Alphabet M A) : ℝ) := by
    rw [card_alphabet]; exact_mod_cast Nat.choose_pos hAM
  have hsum : Set.ncard Ω + Set.ncard Ωᶜ = Fintype.card (Alphabet M A) := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite Ω) (Set.toFinite Ωᶜ),
      Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hsumR : (Set.ncard Ω : ℝ) + (Set.ncard Ωᶜ : ℝ) = (Fintype.card (Alphabet M A) : ℝ) := by
    exact_mod_cast hsum
  rw [alphabetProb_def, alphabetProb_def]
  field_simp [hpos.ne']
  linarith

/-- Complement rule for `Set.univ \ Ω` under `alphabetProb` when `A ≤ M`. -/
theorem alphabetProb_univ_diff {M A : ℕ} (hAM : A ≤ M) (Ω : Set (Alphabet M A)) :
    alphabetProb (Set.univ \ Ω) = 1 - alphabetProb Ω := by
  rw [← Set.compl_eq_univ_sdiff]; exact alphabetProb_compl hAM Ω

/-- Monotonicity of `Papers.arxiv_2107_08276.alphabetProb`. -/
theorem alphabetProb_mono {M A : ℕ} {Ω₁ Ω₂ : Set (Alphabet M A)} (h : Ω₁ ⊆ Ω₂) :
    alphabetProb Ω₁ ≤ alphabetProb Ω₂ := by
  rw [alphabetProb_def, alphabetProb_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Set.ncard_le_ncard h (Set.toFinite Ω₂)) (Nat.cast_nonneg _)

/-- Subadditivity of `Papers.arxiv_2107_08276.alphabetProb` for binary unions. -/
theorem alphabetProb_union_le {M A : ℕ} (Ω₁ Ω₂ : Set (Alphabet M A)) :
    alphabetProb (Ω₁ ∪ Ω₂) ≤ alphabetProb Ω₁ + alphabetProb Ω₂ := by
  rw [alphabetProb_def, alphabetProb_def, alphabetProb_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le Ω₁ Ω₂

/-- Finite union bound for `Papers.arxiv_2107_08276.alphabetProb`. -/
theorem alphabetProb_biUnion_le {M A : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Set (Alphabet M A)) :
    alphabetProb (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, alphabetProb (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hunion]
    exact (alphabetProb_union_le _ _).trans (add_le_add_right ih _)

/-- Finite complement-of-intersection union bound for `Papers.arxiv_2107_08276.alphabetProb`. -/
theorem alphabetProb_univ_diff_biInter_le {M A : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Set (Alphabet M A)) :
    alphabetProb (Set.univ \ ⋂ i ∈ s, f i) ≤ ∑ i ∈ s, alphabetProb (Set.univ \ f i) := by
  have heq : (Set.univ \ ⋂ i ∈ s, f i) = ⋃ i ∈ s, (Set.univ \ f i) := by
    ext x; simp
  rw [heq]
  exact alphabetProb_biUnion_le s (fun i ↦ Set.univ \ f i)

/-- Complex-valued uniform expectation on `Alphabet M A`. -/
noncomputable def alphabetExpectation {M A : ℕ} (F : Alphabet M A → ℂ) : ℂ :=
  (∑ a : Alphabet M A, F a) / (Fintype.card (Alphabet M A) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2107_08276.alphabetExpectation`. -/
theorem alphabetExpectation_def {M A : ℕ} (F : Alphabet M A → ℂ) :
    alphabetExpectation F = (∑ a : Alphabet M A, F a) / (Fintype.card (Alphabet M A) : ℂ) := rfl

/-- Expectation of a constant complex function on `Alphabet M A` when `A ≤ M`. -/
theorem alphabetExpectation_const {M A : ℕ} (hAM : A ≤ M) (c : ℂ) :
    alphabetExpectation (fun _ : Alphabet M A ↦ c) = c := by
  have hne : (Fintype.card (Alphabet M A) : ℂ) ≠ 0 := by
    rw [card_alphabet]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hAM).ne'
  rw [alphabetExpectation_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ c hne]

/-- Real-valued uniform expectation on `Alphabet M A`. -/
noncomputable def alphabetRealExpectation {M A : ℕ} (F : Alphabet M A → ℝ) : ℝ :=
  (∑ a : Alphabet M A, F a) / (Fintype.card (Alphabet M A) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2107_08276.alphabetRealExpectation`. -/
theorem alphabetRealExpectation_def {M A : ℕ} (F : Alphabet M A → ℝ) :
    alphabetRealExpectation F =
      (∑ a : Alphabet M A, F a) / (Fintype.card (Alphabet M A) : ℝ) := rfl

/-- Expectation of a constant real function on `Alphabet M A` when `A ≤ M`. -/
theorem alphabetRealExpectation_const {M A : ℕ} (hAM : A ≤ M) (c : ℝ) :
    alphabetRealExpectation (fun _ : Alphabet M A ↦ c) = c := by
  have hne : (Fintype.card (Alphabet M A) : ℝ) ≠ 0 := by
    rw [card_alphabet]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hAM).ne'
  rw [alphabetRealExpectation_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ c hne]

/-- Monotonicity of `Papers.arxiv_2107_08276.alphabetRealExpectation`. -/
theorem alphabetRealExpectation_mono {M A : ℕ} {F G : Alphabet M A → ℝ} (h : ∀ a, F a ≤ G a) :
    alphabetRealExpectation F ≤ alphabetRealExpectation G := by
  rw [alphabetRealExpectation_def, alphabetRealExpectation_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ h a) (Nat.cast_nonneg _)

/-- Uniform counting probability measure on `HammingPartialPerm M A`. -/
noncomputable def permProb {M A : ℕ} (Ω : Set (HammingPartialPerm M A)) : ℝ :=
  ((Set.ncard Ω : ℕ) : ℝ) / (Fintype.card (HammingPartialPerm M A) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2107_08276.permProb`. -/
theorem permProb_def {M A : ℕ} (Ω : Set (HammingPartialPerm M A)) :
    permProb Ω =
      ((Set.ncard Ω : ℕ) : ℝ) / (Fintype.card (HammingPartialPerm M A) : ℝ) :=
  rfl

/-- Evaluation of `Papers.arxiv_2107_08276.permProb` on a `Finset` coerced to a `Set`. -/
@[simp, grind =]
theorem permProb_coe_finset {M A : ℕ} (s : Finset (HammingPartialPerm M A)) :
    permProb (s : Set (HammingPartialPerm M A)) =
      (s.card : ℝ) / (Fintype.card (HammingPartialPerm M A) : ℝ) := by
  rw [permProb_def, Set.ncard_coe_finset]

/-- Uniform partial-permutation probability is nonnegative. -/
theorem permProb_nonneg {M A : ℕ} (Ω : Set (HammingPartialPerm M A)) :
    0 ≤ permProb Ω := by
  rw [permProb_def]; positivity

/-- Uniform partial-permutation probability is at most `1`. -/
theorem permProb_le_one {M A : ℕ} (Ω : Set (HammingPartialPerm M A)) :
    permProb Ω ≤ 1 := by
  rw [permProb_def]
  by_cases hcard : Fintype.card (HammingPartialPerm M A) = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card (HammingPartialPerm M A) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    refine (div_le_one hpos).mpr ?_
    have hle : Set.ncard Ω ≤ Fintype.card (HammingPartialPerm M A) := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ Ω) Set.finite_univ
    exact_mod_cast hle

/-- Complex-valued uniform expectation on `HammingPartialPerm M A`. -/
noncomputable def permExpectation {M A : ℕ} (F : HammingPartialPerm M A → ℂ) :
    ℂ :=
  (∑ π : HammingPartialPerm M A, F π) /
    (Fintype.card (HammingPartialPerm M A) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2107_08276.permExpectation`. -/
theorem permExpectation_def {M A : ℕ} (F : HammingPartialPerm M A → ℂ) :
    permExpectation F =
      (∑ π : HammingPartialPerm M A, F π) /
        (Fintype.card (HammingPartialPerm M A) : ℂ) := rfl

end UniformMeasures

/-! ### 3. Projection from Partial Permutations to Alphabets -/

section Projection

/-- The forgetful projection `P : Π(M, A) → A(M, A)` sending a partial permutation `π` to its
image alphabet `Im(π)`. -/
def permToAlphabet {M A : ℕ} (π : HammingPartialPerm M A) : Alphabet M A :=
  ⟨Finset.univ.image π, by rw [Finset.card_image_of_injective _ π.injective, Finset.card_fin]⟩

/-- Definitional unfolding of `Papers.arxiv_2107_08276.permToAlphabet`. -/
theorem permToAlphabet_def {M A : ℕ} (π : HammingPartialPerm M A) :
    permToAlphabet π =
      ⟨Finset.univ.image π,
        by rw [Finset.card_image_of_injective _ π.injective, Finset.card_fin]⟩ :=
  rfl

/-- Underlying finite set of digits of `Papers.arxiv_2107_08276.permToAlphabet π`. -/
@[simp, grind =]
theorem permToAlphabet_val {M A : ℕ} (π : HammingPartialPerm M A) :
    (permToAlphabet π).val = Finset.univ.image π := rfl

/-- Membership characterization for `Papers.arxiv_2107_08276.permToAlphabet π`. -/
theorem mem_permToAlphabet_val_iff {M A : ℕ} (π : HammingPartialPerm M A)
    (x : Fin M) : x ∈ (permToAlphabet π).val ↔ ∃ j : Fin A, π j = x := by
  simp [permToAlphabet_val]

/-- The projection `Papers.arxiv_2107_08276.permToAlphabet` is surjective. -/
theorem permToAlphabet_surjective {M A : ℕ} : Function.Surjective (@permToAlphabet M A) := by
  intro a
  have hcard : Fintype.card a.val = A := by rw [Fintype.card_coe, a.card_eq]
  let e : Fin A ≃ a.val := (Fintype.equivFinOfCardEq hcard).symm
  let π : HammingPartialPerm M A :=
    ⟨⟨fun j ↦ (e j).1, fun j₁ j₂ h ↦ e.injective (Subtype.ext h)⟩⟩
  refine ⟨π, Alphabet.ext ?_⟩
  ext x
  simp only [mem_permToAlphabet_val_iff, π]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
  change (e (e.symm ⟨x, hx⟩)).1 = x
  simp

/-- Every alphabet `a : Alphabet M A` has exactly `A!` preimages under `permToAlphabet`. -/
theorem card_fiber_permToAlphabet {M A : ℕ} (a : Alphabet M A) :
    (Finset.univ.filter fun π : HammingPartialPerm M A ↦
      permToAlphabet π = a).card = A.factorial := by
  let fiberEquiv :
      {π : HammingPartialPerm M A // permToAlphabet π = a} ≃ (Fin A ≃ a.val) :=
    { toFun := fun ⟨π, hπ⟩ ↦
        have hmem : ∀ j : Fin A, π j ∈ a.val := fun j ↦ by
          rw [← hπ]; exact (mem_permToAlphabet_val_iff π (π j)).mpr ⟨j, rfl⟩
        have hinj : Function.Injective (fun j : Fin A ↦ (⟨π j, hmem j⟩ : a.val)) :=
          fun j₁ j₂ h ↦ π.injective (congrArg Subtype.val h)
        have hcard : Fintype.card (Fin A) = Fintype.card a.val := by
          rw [Fintype.card_fin, Fintype.card_coe, a.card_eq]
        Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)
      invFun := fun e ↦
        let π : HammingPartialPerm M A :=
          ⟨⟨fun j ↦ (e j).1, fun j₁ j₂ h ↦ e.injective (Subtype.ext h)⟩⟩
        ⟨π, Alphabet.ext <| by
          ext x
          simp only [mem_permToAlphabet_val_iff, π]
          refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
          change (e (e.symm ⟨x, hx⟩)).1 = x
          simp⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        apply Subtype.ext
        ext j
        rfl
      right_inv := fun e ↦ by
        ext j
        rfl }
  have hcardA : Fintype.card a.val = A := by rw [Fintype.card_coe, a.card_eq]
  have hperm : (Fin A ≃ a.val) ≃ Equiv.Perm (Fin A) :=
    Equiv.equivCongr (Equiv.refl (Fin A)) (Fintype.equivFinOfCardEq hcardA)
  calc (Finset.univ.filter fun π : HammingPartialPerm M A ↦
          permToAlphabet π = a).card
      = Fintype.card {π : HammingPartialPerm M A // permToAlphabet π = a} :=
        (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin A ≃ a.val) := Fintype.card_congr fiberEquiv
    _ = Fintype.card (Equiv.Perm (Fin A)) := Fintype.card_congr hperm
    _ = A.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Cardinality factorization `#Π(M, A) = A! * #A(M, A)`. -/
private lemma card_hammingPartialPerm_eq_factorial_mul_card_alphabet (M A : ℕ) :
    Fintype.card (HammingPartialPerm M A) =
      A.factorial * Fintype.card (Alphabet M A) := by
  rw [card_hammingPartialPerm, card_alphabet,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Pulling back a complex observable along `permToAlphabet` preserves uniform
expectation when `A ≤ M`. -/
theorem permExpectation_comp_permToAlphabet {M A : ℕ} (hAM : A ≤ M) (F : Alphabet M A → ℂ) :
    permExpectation (F ∘ permToAlphabet) = alphabetExpectation F := by
  have hsum :
      ∑ π : HammingPartialPerm M A, (F ∘ permToAlphabet) π =
        (A.factorial : ℂ) * ∑ a : Alphabet M A, F a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := permToAlphabet)
      (t := (Finset.univ : Finset (Alphabet M A))) (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst :
        ∑ π ∈ Finset.univ.filter (fun π : HammingPartialPerm M A ↦
          permToAlphabet π = a), (F ∘ permToAlphabet) π =
        ∑ _π ∈ Finset.univ.filter (fun π : HammingPartialPerm M A ↦
          permToAlphabet π = a), F a :=
      Finset.sum_congr rfl fun π hπ ↦ by simp [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, card_fiber_permToAlphabet a, nsmul_eq_mul]
  have hfac_ne : (A.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero A)
  have hcard_ne : (Fintype.card (Alphabet M A) : ℂ) ≠ 0 := by
    rw [card_alphabet]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hAM).ne'
  rw [permExpectation_def, alphabetExpectation_def, hsum,
    card_hammingPartialPerm_eq_factorial_mul_card_alphabet, Nat.cast_mul]
  field_simp [hfac_ne, hcard_ne]

/-- Pulling back an event along `permToAlphabet` preserves uniform probability when
`A ≤ M`. -/
theorem permProb_preimage_permToAlphabet {M A : ℕ} (hAM : A ≤ M) (Ω : Set (Alphabet M A)) :
    permProb (permToAlphabet ⁻¹' Ω) = alphabetProb Ω := by
  classical
  set S : Finset (Alphabet M A) := Finset.univ.filter (fun a ↦ a ∈ Ω)
  set P : Finset (HammingPartialPerm M A) :=
    Finset.univ.filter (fun π ↦ permToAlphabet π ∈ Ω)
  have hS : (S : Set (Alphabet M A)) = Ω := by ext a; simp [S]
  have hP : (P : Set (HammingPartialPerm M A)) = permToAlphabet ⁻¹' Ω := by
    ext π; simp [P]
  have hcardP : P.card = A.factorial * S.card := by
    have hpart : P = S.biUnion (fun a ↦
        Finset.univ.filter fun π : HammingPartialPerm M A ↦
          permToAlphabet π = a) := by
      ext π; simp [P, S]
    have hdisj : (S : Set (Alphabet M A)).PairwiseDisjoint (fun a ↦
        Finset.univ.filter fun π : HammingPartialPerm M A ↦
          permToAlphabet π = a) := fun a₁ _ a₂ _ hne ↦ by
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hpart, Finset.card_biUnion hdisj]
    simp_rw [card_fiber_permToAlphabet, Finset.sum_const, smul_eq_mul, mul_comm]
  have hfac_ne : (A.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero A)
  have hcard_ne : (Fintype.card (Alphabet M A) : ℝ) ≠ 0 := by
    rw [card_alphabet]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hAM).ne'
  rw [← hP, ← hS, permProb_coe_finset, alphabetProb_coe_finset, hcardP,
    card_hammingPartialPerm_eq_factorial_mul_card_alphabet, Nat.cast_mul, Nat.cast_mul]
  field_simp [hfac_ne, hcard_ne]

end Projection

/-! ### 4. Concentration of Measure Theorems -/

section ConcentrationTheorems

/-- Every nonempty finite metric space has metric space length at most its diameter. -/
theorem hasMetricLengthAtMost_diam (X : Type*) [Fintype X] [MetricSpace X] [Nonempty X] :
    HasMetricLengthAtMost X (Metric.diam (Set.univ : Set X)) :=
  HasMetricLengthAtMost.diam X

/-- **Concentration of measure in finite metric spaces**: if `(X, d)` is a finite metric space of
length at most `l`, then for every complex function `F : X → ℂ` and `t > 0`, the uniform
probability that `‖F x - E(F)‖ ≥ t` is at most
`2 * exp (-t ^ 2 / (4 * l ^ 2 * finLipschitzNorm F ^ 2))`. -/
theorem concentration_finite_metric_space {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) (F : X → ℂ) {t : ℝ} (ht : 0 < t) :
    ((Set.ncard {x : X |
        t ≤ ‖F x - (∑ y : X, F y) / (Fintype.card X : ℂ)‖} : ℕ) : ℝ) /
        (Fintype.card X : ℝ) ≤
      2 * Real.exp (-t ^ 2 / (4 * l ^ 2 * finLipschitzNorm F ^ 2)) :=
  finset_concentration_of_hasMetricLengthAtMost hl F ht

/-- **Concentration of measure in the space of partial permutations**: for `A ≤ M`,
`F : HammingPartialPerm M A → ℂ`, and `t > 0`, the uniform probability that
`‖F π - permExpectation F‖ ≥ t` is at most
`2 * exp (-t ^ 2 / (16 * A * finLipschitzNorm F ^ 2))`. -/
theorem concentration_perm_space {M A : ℕ} (hAM : A ≤ M)
    (F : HammingPartialPerm M A → ℂ) {t : ℝ} (ht : 0 < t) :
    permProb {π : HammingPartialPerm M A | t ≤ ‖F π - permExpectation F‖} ≤
      2 * Real.exp (-t ^ 2 / (16 * (A : ℝ) * finLipschitzNorm F ^ 2)) := by
  rw [permProb_def, permExpectation_def]
  exact hammingPartialPerm_concentration hAM F ht

/-- **Concentration of measure in the space of alphabets**: for `0 < A`, `A ≤ M`,
`F : Alphabet M A → ℂ`, and `t > 0`, the uniform probability that
`‖F a - alphabetExpectation F‖ ≥ t` is at most
`2 * exp (-t ^ 2 / (16 * A * finLipschitzNorm F ^ 2))`. -/
theorem concentration_alphabet_space {M A : ℕ} (hA : 0 < A) (hAM : A ≤ M)
    (F : Alphabet M A → ℂ) {t : ℝ} (ht : 0 < t) :
    alphabetProb {a : Alphabet M A | t ≤ ‖F a - alphabetExpectation F‖} ≤
      2 * Real.exp (-t ^ 2 / (16 * (A : ℝ) * finLipschitzNorm F ^ 2)) := by
  classical
  set L : ℝ := finLipschitzNorm F
  have hL_nonneg : 0 ≤ L := finLipschitzNorm_nonneg F
  let F' : Finset (Fin M) → ℂ := fun Q ↦ if hQ : Q.card = A then F ⟨Q, hQ⟩ else 0
  have hswap :
      IsComplexSwapLipschitz (Finset.univ : Finset (Fin M)) A (2 * L) F' := by
    rw [isComplexSwapLipschitz_iff]
    intro Q hQ u hu v hv
    have hQcard : Q.card = A := (Finset.mem_powersetCard.mp hQ).2
    have hvQ : v ∉ Q := (Finset.mem_sdiff.mp hv).2
    set Q' : Finset (Fin M) := insert v (Q.erase u)
    have hv_not : v ∉ Q.erase u := fun h ↦ hvQ (Finset.mem_of_mem_erase h)
    have hQ'card : Q'.card = A := by
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hu, hQcard]
      omega
    have hsymm : symmDiff Q' Q ⊆ ({u, v} : Finset (Fin M)) := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with ⟨hxQ', hxQ⟩ | ⟨hxQ, hxQ'⟩
      · rcases Finset.mem_insert.mp hxQ' with rfl | hx_er
        · exact Or.inr rfl
        · exact absurd (Finset.mem_of_mem_erase hx_er) hxQ
      · by_contra hne
        push Not at hne
        exact hxQ' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.1, hxQ⟩))
    let aQ' : Alphabet M A := ⟨Q', hQ'card⟩
    let aQ : Alphabet M A := ⟨Q, hQcard⟩
    have hdist : dist aQ' aQ ≤ 2 := by
      rw [dist_alphabet]
      exact_mod_cast (Finset.card_le_card hsymm).trans Finset.card_le_two
    have hlip := norm_sub_le_finLipschitzNorm_mul_dist F aQ' aQ
    simp only [F', hQ'card, hQcard, ↓reduceDIte]
    exact hlip.trans (by nlinarith)
  have hconc := powersetCard_complex_concentration
    (U := (Finset.univ : Finset (Fin M))) (q := A) (c := 2 * L) (F := F')
    hA (by simpa using hAM) (by positivity) hswap ht
  set Ω : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard A
  have hcard_eq : Ω.card = Fintype.card (Alphabet M A) := by
    rw [card_alphabet, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_eq : ∑ P ∈ Ω, F' P = ∑ a : Alphabet M A, F a := by
    rw [← Finset.sum_coe_sort Ω F']
    rw [← Equiv.sum_comp (alphabetEquivPowersetCard M A) (fun s : Ω ↦ F' s.1)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [F', a.card_eq]
  have hmean_eq : (∑ P ∈ Ω, F' P) / (Ω.card : ℂ) = alphabetExpectation F := by
    rw [hsum_eq, hcard_eq, alphabetExpectation_def]
  set S₁ : Finset (Alphabet M A) :=
    Finset.univ.filter (fun a : Alphabet M A ↦ t ≤ ‖F a - alphabetExpectation F‖)
  set S₂ : Finset (Finset (Fin M)) :=
    Ω.filter (fun Q ↦ t ≤ ‖F' Q - alphabetExpectation F‖)
  have hS₂_eq : S₂ = S₁.image Alphabet.val := by
    ext Q
    simp only [S₂, S₁, Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨hQc, hnorm⟩
      refine ⟨(⟨Q, hQc⟩ : Alphabet M A), ?_, rfl⟩
      simpa [F', hQc] using hnorm
    · rintro ⟨a, hnorm, rfl⟩
      exact ⟨a.card_eq, by simpa [F', a.card_eq] using hnorm⟩
  have hcardS : S₂.card = S₁.card := by
    rw [hS₂_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ Alphabet.ext h)]
  have hset₁ :
      {a : Alphabet M A | t ≤ ‖F a - alphabetExpectation F‖} = (S₁ : Set (Alphabet M A)) := by
    ext a; simp [S₁]
  have hset₂ :
      {Q ∈ (Ω : Set (Finset (Fin M))) | t ≤ ‖F' Q - (∑ P ∈ Ω, F' P) / (Ω.card : ℂ)‖} =
        (S₂ : Set (Finset (Fin M))) := by
    ext Q; simp [S₂, hmean_eq]
  rw [hset₁, alphabetProb_coe_finset, ← hcardS, ← hcard_eq]
  rw [show Ω = (Finset.univ : Finset (Fin M)).powersetCard A from rfl] at hset₂
  rw [hset₂, Set.ncard_coe_finset] at hconc
  exact hconc.trans_eq (by congr 2; ring)

end ConcentrationTheorems

/-! ### 5. Metric and Lipschitz Comparison Bounds and Counterexamples -/

section MetricComparisonErratum

/-- Sharp metric comparison under `permToAlphabet`: changing one entry of a partial
permutation changes the symmetric difference of image alphabets by at most `2`, so
`dist (permToAlphabet π₁) (permToAlphabet π₂) ≤ 2 * dist π₁ π₂`. -/
theorem dist_permToAlphabet_le_two_mul_dist {M A : ℕ}
    (π₁ π₂ : HammingPartialPerm M A) :
    dist (permToAlphabet π₁) (permToAlphabet π₂) ≤ 2 * dist π₁ π₂ := by
  rw [dist_alphabet_eq_two_mul_card_sdiff, dist_hammingPartialPerm]
  set D : Finset (Fin A) := Finset.univ.filter fun j : Fin A ↦ π₁ j ≠ π₂ j
  have hsub : (permToAlphabet π₁).val \ (permToAlphabet π₂).val ⊆ D.image π₁ := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx₁, hx₂⟩
    rcases (mem_permToAlphabet_val_iff π₁ x).mp hx₁ with ⟨j, rfl⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
    intro heq
    exact hx₂ ((mem_permToAlphabet_val_iff π₂ (π₁ j)).mpr ⟨j, heq.symm⟩)
  have hcard : ((permToAlphabet π₁).val \ (permToAlphabet π₂).val).card ≤ D.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcardR : (((permToAlphabet π₁).val \ (permToAlphabet π₂).val).card : ℝ) ≤ (D.card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Sharp Lipschitz comparison under `Papers.arxiv_2107_08276.permToAlphabet`:
`finLipschitzNorm (F ∘ permToAlphabet) ≤ 2 * finLipschitzNorm F`. -/
theorem finLipschitzNorm_comp_permToAlphabet_le {M A : ℕ} (F : Alphabet M A → ℂ) :
    finLipschitzNorm (F ∘ permToAlphabet) ≤
      2 * finLipschitzNorm F := by
  have hL : 0 ≤ finLipschitzNorm F := finLipschitzNorm_nonneg F
  refine (finLipschitzNorm_le_iff (by positivity)).mpr fun π₁ π₂ ↦ ?_
  calc ‖(F ∘ permToAlphabet) π₁ - (F ∘ permToAlphabet) π₂‖
      = ‖F (permToAlphabet π₁) - F (permToAlphabet π₂)‖ := rfl
    _ ≤ finLipschitzNorm F * dist (permToAlphabet π₁) (permToAlphabet π₂) :=
        norm_sub_le_finLipschitzNorm_mul_dist F _ _
    _ ≤ finLipschitzNorm F * (2 * dist π₁ π₂) :=
        mul_le_mul_of_nonneg_left (dist_permToAlphabet_le_two_mul_dist π₁ π₂) hL
    _ = 2 * finLipschitzNorm F * dist π₁ π₂ := by ring

/-- Concrete witness on `HammingPartialPerm 3 2` showing that `dist (permToAlphabet π₁)
(permToAlphabet π₂)` can strictly exceed `dist π₁ π₂` (with `π₁ = (0, 1)`, `π₂ = (0, 2)`,
giving `dist π₁ π₂ = 1 < 2 = dist {0, 1} {0, 2}`). -/
theorem exists_dist_perm_lt_dist_alphabet :
    ∃ π₁ π₂ : HammingPartialPerm 3 2,
      permToAlphabet π₁ ≠ permToAlphabet π₂ ∧
        dist π₁ π₂ < dist (permToAlphabet π₁) (permToAlphabet π₂) := by
  let π₁ : HammingPartialPerm 3 2 := ⟨Fin.castLEEmb (by decide : 2 ≤ 3)⟩
  let π₂ : HammingPartialPerm 3 2 :=
    ⟨(Fin.castLEEmb (by decide : 2 ≤ 3)).trans (Equiv.swap (1 : Fin 3) 2).toEmbedding⟩
  have himg₁ : (permToAlphabet π₁).val = ({0, 1} : Finset (Fin 3)) := by
    ext x; fin_cases x <;> decide
  have himg₂ : (permToAlphabet π₂).val = ({0, 2} : Finset (Fin 3)) := by
    ext x; fin_cases x <;> decide
  have hne : permToAlphabet π₁ ≠ permToAlphabet π₂ := by
    intro h
    have hval : ({0, 1} : Finset (Fin 3)) = {0, 2} := by
      rw [← himg₁, ← himg₂, h]
    exact absurd hval (by decide)
  have hdistP : dist π₁ π₂ = 1 := by
    rw [dist_hammingPartialPerm]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ π₁ j ≠ π₂ j) = {1} := by
      ext j; fin_cases j <;> decide
    rw [hfilt, Finset.card_singleton]
    norm_num
  have hdistA : dist (permToAlphabet π₁) (permToAlphabet π₂) = 2 := by
    rw [dist_alphabet, himg₁, himg₂]
    have hsd : (symmDiff ({0, 1} : Finset (Fin 3)) {0, 2}).card = 2 := by decide
    rw [hsd]
    norm_num
  exact ⟨π₁, π₂, hne, by linarith⟩

/-- Concrete witness on `Alphabet 3 2` showing that `finLipschitzNorm (F ∘ permToAlphabet)` can
strictly exceed `finLipschitzNorm F` (with the indicator of `{0, 1}`, giving
`finLipschitzNorm F ≤ 1 / 2 < 1 ≤ finLipschitzNorm (F ∘ permToAlphabet)`). -/
theorem exists_finLipschitzNorm_comp_permToAlphabet_gt :
    ∃ F : Alphabet 3 2 → ℂ,
      finLipschitzNorm F <
        finLipschitzNorm (F ∘ permToAlphabet) := by
  let F : Alphabet 3 2 → ℂ := fun a ↦ if a.val = ({0, 1} : Finset (Fin 3)) then (1 : ℂ) else 0
  refine ⟨F, ?_⟩
  have hF_le : finLipschitzNorm F ≤ 1 / 2 := by
    refine (finLipschitzNorm_le_iff (by norm_num)).mpr fun a₁ a₂ ↦ ?_
    by_cases heq : a₁ = a₂
    · subst heq; simp
    · have hne_val : a₁.val ≠ a₂.val := fun h ↦ heq (Alphabet.ext h)
      have hsdiff_pos : 1 ≤ (a₁.val \ a₂.val).card := by
        by_contra h0
        have hempty : a₁.val \ a₂.val = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsub : a₁.val ⊆ a₂.val := Finset.sdiff_eq_empty_iff_subset.mp hempty
        have hcard : a₂.val.card ≤ a₁.val.card := by rw [a₁.card_eq, a₂.card_eq]
        exact hne_val (Finset.eq_of_subset_of_card_le hsub hcard)
      have hdist_ge : (2 : ℝ) ≤ dist a₁ a₂ := by
        rw [dist_alphabet_eq_two_mul_card_sdiff]
        have hposR : (1 : ℝ) ≤ ((a₁.val \ a₂.val).card : ℝ) := by exact_mod_cast hsdiff_pos
        linarith
      have hnorm_le : ‖F a₁ - F a₂‖ ≤ 1 := by
        dsimp [F]
        split_ifs <;> norm_num
      linarith
  let π₁ : HammingPartialPerm 3 2 := ⟨Fin.castLEEmb (by decide : 2 ≤ 3)⟩
  let π₂ : HammingPartialPerm 3 2 :=
    ⟨(Fin.castLEEmb (by decide : 2 ≤ 3)).trans (Equiv.swap (1 : Fin 3) 2).toEmbedding⟩
  have himg₁ : (permToAlphabet π₁).val = ({0, 1} : Finset (Fin 3)) := by
    ext x; fin_cases x <;> decide
  have himg₂ : (permToAlphabet π₂).val = ({0, 2} : Finset (Fin 3)) := by
    ext x; fin_cases x <;> decide
  have hdistP : dist π₁ π₂ = 1 := by
    rw [dist_hammingPartialPerm]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ π₁ j ≠ π₂ j) = {1} := by
      ext j; fin_cases j <;> decide
    rw [hfilt, Finset.card_singleton]
    norm_num
  have hnorm1 : ‖(F ∘ permToAlphabet) π₁ - (F ∘ permToAlphabet) π₂‖ = 1 := by
    have hF1 : F (permToAlphabet π₁) = 1 := by
      change (if (permToAlphabet π₁).val = ({0, 1} : Finset (Fin 3)) then (1 : ℂ) else 0) = 1
      split_ifs
      rfl
    have hF2 : F (permToAlphabet π₂) = 0 := by
      change (if (permToAlphabet π₂).val = ({0, 1} : Finset (Fin 3)) then (1 : ℂ) else 0) = 0
      split_ifs with h
      · exact absurd (himg₂.symm.trans h) (by decide)
      · rfl
    change ‖F (permToAlphabet π₁) - F (permToAlphabet π₂)‖ = 1
    rw [hF1, hF2]
    simp
  have hlip := norm_sub_le_finLipschitzNorm_mul_dist (F ∘ permToAlphabet) π₁ π₂
  rw [hnorm1, hdistP, mul_one] at hlip
  linarith

end MetricComparisonErratum

end Papers.arxiv_2107_08276
