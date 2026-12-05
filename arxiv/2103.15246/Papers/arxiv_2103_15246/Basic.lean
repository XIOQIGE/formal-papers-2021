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

public import PaperLib.Combinatorics.SetFamily.UniversalHash.Basic
public import PaperLib.Computability.Complexity.MaxKCover.Basic
public import PaperLib.Computability.Complexity.OneWayFunctions.Basic
public import PaperLib.Computability.Complexity.OneWayFunctions.Selman

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Positivity

/-!
# Arroyo-Figueroa Critique: Definitions, Preliminaries, and Inconsistencies

Formalizes Sections 1, 2, and 3.1 of Juvekar, Narváez, and Welsh, *On Arroyo-Figueroa's Proof
that $\mathrm{P} \neq \mathrm{NP}$* (`arXiv:2103.15246v1`), under standard Lean axioms.

## Main declarations

- **Section 1 (One-way function definitions and Selman's implication)**:
  - Literal definition discrepancy predicates: `IsPointwiseOneWayLiteral`,
    `IsAvgOneWaySwappedLiteral`, `IsPointwiseSwappedOneWayLiteral` (with `_def`/`_iff` lemmas).
  - Explicit polynomial-time inverter `zeroStringInverter`
    (`computableInPolyTime_zeroStringInverter`) and unconditional refutations
    `not_isPointwiseOneWayLiteral`, `not_isAvgOneWaySwappedLiteral`, and
    `not_isPointwiseSwappedOneWayLiteral` holding for every `f : List Bool → List Bool`.
  - Faithful implication chain: `averageCaseOneWay_implies_worstCaseOneWay_and_not_pEqNP` and
    `worstCaseOneWay_iff_not_pEqNP`.
- **Section 2 (Universal hash families and uniform preimage identities)**:
  - `isUniversalHashFamily_boolFin_iff`, `boolVecEquivFin`, `f2LinearHashFamilyFin`,
    `f2LinearHashFamilyFin_def`, `mem_f2LinearHashFamilyFin`,
    `isUniversalHashFamily_f2LinearHashFamilyFin`, and `exists_universalHashFamily_fin_shrink`.
  - `af16_preimage_intersection_eq`, `af16_uniformProb_preimage_eq_iInter`,
    `af16_uniformProb_preimage_eq_card_div`, `af16_lemma6_preimage_prob_one_div_eight`, and
    `exists_hash_preimage_card_div_eight`.
- **Section 3.1 (Type and bucket-size inconsistencies in the construction of $T$)**:
  - `length_flatten_ofFn_blocks_eq_sq`, `output_length_eq_sq_iff`, `output_length_lt_sq`,
    `domain_card_lt_sq_codomain_card`, `isEmpty_equiv_boolVec_sq`, `uniform_target_prob_sq_lt`,
    `card_boolVec_three_ne_four`, and `card_log_buckets_lt_card_boolVec`.

## Source correspondence

- ``, ``: `IsPointwiseOneWayLiteral`,
  `IsAvgOneWaySwappedLiteral`, `IsPointwiseSwappedOneWayLiteral`, `zeroStringInverter`,
  `not_isPointwiseOneWayLiteral`, `not_isAvgOneWaySwappedLiteral`,
  `not_isPointwiseSwappedOneWayLiteral`, and `Computability.IsAverageCaseOneWay`.
- Footnote 1 and `[Sel92, Proposition 1]`:
  `averageCaseOneWay_implies_worstCaseOneWay_and_not_pEqNP`, `worstCaseOneWay_iff_not_pEqNP`.
- ``, ``: `isUniversalHashFamily_boolFin_iff`,
  `f2LinearHashFamilyFin`, `isUniversalHashFamily_f2LinearHashFamilyFin`,
  `exists_universalHashFamily_fin_shrink`.
- Section 2 items 1--6 (`[AF16, Lemma 10]`, `[AF16, Lemma 6]`): `af16_preimage_intersection_eq`,
  `af16_uniformProb_preimage_eq_iInter`, `af16_uniformProb_preimage_eq_card_div`,
  `af16_lemma6_preimage_prob_one_div_eight`, `exists_hash_preimage_card_div_eight`.
- ``: `length_flatten_ofFn_blocks_eq_sq`, `output_length_eq_sq_iff`,
  `output_length_lt_sq`, `domain_card_lt_sq_codomain_card`, `isEmpty_equiv_boolVec_sq`,
  `uniform_target_prob_sq_lt`, `card_boolVec_three_ne_four`, `card_log_buckets_lt_card_boolVec`.

## Formalization Notes

The literal prose of `` in Section 1 of `arXiv:2103.15246v1` quantifies
"for large enough inputs $x$ and all positive integers $c$" pointwise over individual inputs
$x \in \{0,1\}^*$ and writes the quantifier order with $N$ potentially independent of $c$
(ambiguously either input-wise or average-case). Every literal variant
(`IsPointwiseOneWayLiteral`, `IsAvgOneWaySwappedLiteral`, `IsPointwiseSwappedOneWayLiteral`) is
uninhabited: `zeroStringInverter` succeeds with probability `1` on `0^n`, refuting each variant
for every `f : List Bool → List Bool`. Using the standard cryptographic definition
`Computability.IsAverageCaseOneWay` (average-case over uniform length-`n` inputs, with `N`
depending on `c`), the Section 1 implication chain (`[Sel92, Proposition 1]` and Footnote 1) holds
faithfully.
-/

public section

namespace Papers.arxiv_2103_15246

namespace Computability
export _root_.Computability (
  ComputableInPolyTime
  encodeProdList
  unaryUnit
  encodeBool
  computableInPolyTime_fst
  computableInPolyTime_snd
  computableInPolyTime_length
  computableInPolyTime_const
  computableInPolyTime_list_replicate
  computableInPolyTime_map
  computableInPolyTime_eq_unary
  computableInPolyTime_id
)
export PaperLib.Computability (
  inversionSuccessProbOnInput
  avgInversionSuccessProb
  IsAverageCaseOneWay
  IsWorstCaseOneWay
  IsLengthWorstCaseOneWay
  IsHonest
)
export PaperLib.Computability.Complexity (
  PEqNP
)
end Computability

/-! ### Section 1: One-Way Function Definitions, Literal Refutations, and Selman's Theorem -/

section Intro

/-- Literal pointwise interpretation of the one-wayness definition: `f` is polynomial-time
computable and every probabilistic polynomial-time inverter `F` succeeds with probability strictly
less than `x.length ^ (-c)` on every sufficiently long individual input `x` (for each `c ≥ 1`). -/
@[expose] def IsPointwiseOneWayLiteral (f : List Bool → List Bool) : Prop :=
  Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
      Computability.ComputableInPolyTime
        (Computability.encodeProdList
          (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
      ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧ ∀ x : List Bool, N ≤ x.length →
        Computability.inversionSuccessProbOnInput r F f x < (x.length : ℝ) ^ (-(c : ℤ))

/-- Definitional unfolding of `IsPointwiseOneWayLiteral`. -/
lemma isPointwiseOneWayLiteral_def (f : List Bool → List Bool) :
    IsPointwiseOneWayLiteral f =
      (Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          Computability.ComputableInPolyTime
            (Computability.encodeProdList
              (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
          ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧ ∀ x : List Bool, N ≤ x.length →
            Computability.inversionSuccessProbOnInput r F f x < (x.length : ℝ) ^ (-(c : ℤ))) :=
  rfl

/-- Equivalence characterization of `IsPointwiseOneWayLiteral`. -/
@[simp, grind =]
lemma isPointwiseOneWayLiteral_iff {f : List Bool → List Bool} :
    IsPointwiseOneWayLiteral f ↔
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          Computability.ComputableInPolyTime
            (Computability.encodeProdList
              (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
          ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, 1 ≤ N ∧ ∀ x : List Bool, N ≤ x.length →
            Computability.inversionSuccessProbOnInput r F f x < (x.length : ℝ) ^ (-(c : ℤ)) :=
  Iff.rfl

/-- Average-case one-wayness variant with swapped quantifiers `∃ N, ∀ n ≥ N, ∀ c ≥ 1`: a single
length threshold `N` independent of the exponent `c`. -/
@[expose] def IsAvgOneWaySwappedLiteral (f : List Bool → List Bool) : Prop :=
  Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
      Computability.ComputableInPolyTime
        (Computability.encodeProdList
          (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ c : ℕ, 1 ≤ c →
        Computability.avgInversionSuccessProb r F f n < (n : ℝ) ^ (-(c : ℤ))

/-- Definitional unfolding of `IsAvgOneWaySwappedLiteral`. -/
lemma isAvgOneWaySwappedLiteral_def (f : List Bool → List Bool) :
    IsAvgOneWaySwappedLiteral f =
      (Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          Computability.ComputableInPolyTime
            (Computability.encodeProdList
              (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
          ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ c : ℕ, 1 ≤ c →
            Computability.avgInversionSuccessProb r F f n < (n : ℝ) ^ (-(c : ℤ))) :=
  rfl

/-- Equivalence characterization of `IsAvgOneWaySwappedLiteral`. -/
@[simp, grind =]
lemma isAvgOneWaySwappedLiteral_iff {f : List Bool → List Bool} :
    IsAvgOneWaySwappedLiteral f ↔
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          Computability.ComputableInPolyTime
            (Computability.encodeProdList
              (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
          ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ c : ℕ, 1 ≤ c →
            Computability.avgInversionSuccessProb r F f n < (n : ℝ) ^ (-(c : ℤ)) :=
  Iff.rfl

/-- Pointwise one-wayness variant with outer `∃ N, ∀ x, N ≤ x.length → ∀ c ≥ 1`. -/
@[expose] def IsPointwiseSwappedOneWayLiteral (f : List Bool → List Bool) : Prop :=
  Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
      Computability.ComputableInPolyTime
        (Computability.encodeProdList
          (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ x : List Bool, N ≤ x.length → ∀ c : ℕ, 1 ≤ c →
        Computability.inversionSuccessProbOnInput r F f x < (x.length : ℝ) ^ (-(c : ℤ))

/-- Definitional unfolding of `IsPointwiseSwappedOneWayLiteral`. -/
lemma isPointwiseSwappedOneWayLiteral_def (f : List Bool → List Bool) :
    IsPointwiseSwappedOneWayLiteral f =
      (Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          Computability.ComputableInPolyTime
            (Computability.encodeProdList
              (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
          ∃ N : ℕ, 1 ≤ N ∧ ∀ x : List Bool, N ≤ x.length → ∀ c : ℕ, 1 ≤ c →
            Computability.inversionSuccessProbOnInput r F f x < (x.length : ℝ) ^ (-(c : ℤ))) :=
  rfl

/-- Equivalence characterization of `IsPointwiseSwappedOneWayLiteral`. -/
@[simp, grind =]
lemma isPointwiseSwappedOneWayLiteral_iff {f : List Bool → List Bool} :
    IsPointwiseSwappedOneWayLiteral f ↔
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id f ∧
        ∀ (r : Polynomial ℕ) (F : (List Bool × List Bool) × List Bool → List Bool),
          Computability.ComputableInPolyTime
            (Computability.encodeProdList
              (Computability.encodeProdList (id : List Bool → List Bool) id) id) id F →
          ∃ N : ℕ, 1 ≤ N ∧ ∀ x : List Bool, N ≤ x.length → ∀ c : ℕ, 1 ≤ c →
            Computability.inversionSuccessProbOnInput r F f x < (x.length : ℝ) ^ (-(c : ℤ)) :=
  Iff.rfl

/-- Explicit deterministic inverter returning the all-`false` string `0^n` whose length matches the
second (unary-length) component of `p.1`. -/
@[expose] def zeroStringInverter (p : (List Bool × List Bool) × List Bool) : List Bool :=
  List.replicate p.1.2.length false

/-- Definitional unfolding of `zeroStringInverter`. -/
lemma zeroStringInverter_def (p : (List Bool × List Bool) × List Bool) :
    zeroStringInverter p = List.replicate p.1.2.length false :=
  rfl

/-- Evaluation formula for `zeroStringInverter`. -/
@[simp, grind =]
lemma zeroStringInverter_apply (p : (List Bool × List Bool) × List Bool) :
    zeroStringInverter p = List.replicate p.1.2.length false :=
  rfl

/-- `zeroStringInverter` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_zeroStringInverter :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList (id : List Bool → List Bool) id) id)
      id zeroStringInverter := by
  let idB := (id : List Bool → List Bool)
  let enc1 := Computability.encodeProdList idB idB
  let enc := Computability.encodeProdList enc1 idB
  have hlen : Computability.ComputableInPolyTime enc Computability.unaryUnit
      (fun p : (List Bool × List Bool) × List Bool ↦ p.1.2.length) :=
    (((Computability.computableInPolyTime_fst enc1 idB).comp
      (Computability.computableInPolyTime_snd idB idB)).comp
      (Computability.computableInPolyTime_length idB)).of_eq fun _ ↦ rfl
  have hfalse : Computability.ComputableInPolyTime enc Computability.encodeBool
      (fun _ : (List Bool × List Bool) × List Bool ↦ false) :=
    Computability.computableInPolyTime_const enc Computability.encodeBool false
  exact ((hlen.prodMk hfalse).comp Computability.computableInPolyTime_list_replicate).of_eq
    fun _ ↦ rfl

private lemma inversionSuccessProbOnInput_zeroStringInverter_replicate
    (f : List Bool → List Bool) (n : ℕ) :
    Computability.inversionSuccessProbOnInput 0 zeroStringInverter f
      (List.replicate n false) = 1 := by
  refine PaperLib.Computability.inversionSuccessProbOnInput_eq_one_of_forall fun _ ↦ ?_
  simp [zeroStringInverter_apply]

/-- No function `f : List Bool → List Bool` satisfies `IsPointwiseOneWayLiteral f`, because
`zeroStringInverter` inverts `f` with probability `1` on every all-`false` input `0^N`. -/
theorem not_isPointwiseOneWayLiteral (f : List Bool → List Bool) :
    ¬ IsPointwiseOneWayLiteral f := by
  intro hf
  rcases (isPointwiseOneWayLiteral_iff.mp hf).2 0 zeroStringInverter
      computableInPolyTime_zeroStringInverter 1 le_rfl with ⟨N, hN, hbound⟩
  have hlt := hbound (List.replicate N false) (by simp)
  rw [inversionSuccessProbOnInput_zeroStringInverter_replicate, List.length_replicate] at hlt
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : (N : ℝ) ^ (-(1 : ℤ)) ≤ 1 := by
    rw [zpow_neg_one]
    exact inv_le_one_of_one_le₀ hNreal
  exact not_lt_of_ge hle hlt

/-- No function `f : List Bool → List Bool` satisfies `IsAvgOneWaySwappedLiteral f`: for any fixed
`N`, taking `n = max N 2` and `c = n + 1` gives `2 ^ n < n ^ (n + 1)` while `zeroStringInverter`
achieves average success probability at least `2 ^ (-n)`. -/
theorem not_isAvgOneWaySwappedLiteral (f : List Bool → List Bool) :
    ¬ IsAvgOneWaySwappedLiteral f := by
  intro hf
  rcases (isAvgOneWaySwappedLiteral_iff.mp hf).2 0 zeroStringInverter
      computableInPolyTime_zeroStringInverter with ⟨N, _, hbound⟩
  let n : ℕ := max N 2
  have hnN : N ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_max_right _ _
  let x₀ : Fin n → Bool := fun _ ↦ false
  have hofFn : List.ofFn x₀ = List.replicate n false :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp [x₀]
  have hx₀ : Computability.inversionSuccessProbOnInput 0 zeroStringInverter f
      (List.ofFn x₀) = 1 := by
    rw [hofFn]
    exact inversionSuccessProbOnInput_zeroStringInverter_replicate f n
  have havg : (1 : ℝ) / (2 : ℝ) ^ n ≤
      Computability.avgInversionSuccessProb 0 zeroStringInverter f n :=
    PaperLib.Computability.inv_two_pow_le_avgInversionSuccessProb_of_prob_one hx₀
  have hlt := hbound n hnN (n + 1) (by omega)
  have hpow_le : 2 ^ n ≤ n ^ n := Nat.pow_le_pow_left hn2 n
  have hpow_lt : n ^ n < n ^ (n + 1) := by
    have hpos : 0 < n ^ n := pow_pos (by omega) n
    have hmul : n ^ n * 1 < n ^ n * n := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [mul_one] at hmul
    rw [pow_succ]
    exact hmul
  have hnat : 2 ^ n < n ^ (n + 1) := lt_of_le_of_lt hpow_le hpow_lt
  have hreal : (2 : ℝ) ^ n < (n : ℝ) ^ (n + 1) := by exact_mod_cast hnat
  have hinv_lt : (n : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (1 : ℝ) / (2 : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hreal
  exact not_lt_of_ge havg (lt_trans hlt hinv_lt)

/-- No function `f : List Bool → List Bool` satisfies `IsPointwiseSwappedOneWayLiteral f`, because
`zeroStringInverter` achieves success probability `1` on `0^N`. -/
theorem not_isPointwiseSwappedOneWayLiteral (f : List Bool → List Bool) :
    ¬ IsPointwiseSwappedOneWayLiteral f := by
  intro hf
  rcases (isPointwiseSwappedOneWayLiteral_iff.mp hf).2 0 zeroStringInverter
      computableInPolyTime_zeroStringInverter with ⟨N, hN, hbound⟩
  have hlt := hbound (List.replicate N false) (by simp) 1 le_rfl
  rw [inversionSuccessProbOnInput_zeroStringInverter_replicate, List.length_replicate] at hlt
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : (N : ℝ) ^ (-(1 : ℤ)) ≤ 1 := by
    rw [zpow_neg_one]
    exact inv_le_one_of_one_le₀ hNreal
  exact not_lt_of_ge hle hlt

/-- Existence of an average-case cryptographic one-way function implies the existence of a
worst-case (complexity-theoretic) one-way function and `¬ Computability.PEqNP`. -/
theorem averageCaseOneWay_implies_worstCaseOneWay_and_not_pEqNP :
    (∃ f : List Bool → List Bool, Computability.IsAverageCaseOneWay f) →
      (∃ f : List Bool → List Bool, Computability.IsWorstCaseOneWay f) ∧
        ¬ Computability.PEqNP := fun h ↦
  have hw := PaperLib.Computability.IsAverageCaseOneWay.exists_worstCaseOneWay h
  ⟨hw, let ⟨_, hf⟩ := hw; hf.not_pEqNP⟩

/-- Selman's characterization: worst-case one-way functions exist if and only if
`¬ Computability.PEqNP`. -/
theorem worstCaseOneWay_iff_not_pEqNP :
    (∃ f : List Bool → List Bool, Computability.IsWorstCaseOneWay f) ↔
      ¬ Computability.PEqNP :=
  PaperLib.Computability.selman_exists_worstCaseOneWay_iff_not_pEqNP

end Intro

/-! ### Section 2: Universal Hash Families and Uniform Preimage Identities -/

section Recap

open PaperLib

/-- Characterization of `HashFamily.IsUniversalHashFamily` on finite hash families mapping
`n`-bit Boolean strings `Fin n → Bool` into `Fin m`. -/
theorem isUniversalHashFamily_boolFin_iff {n m : ℕ}
    (H : Finset ((Fin n → Bool) → Fin m)) :
    HashFamily.IsUniversalHashFamily H ↔
      H.Nonempty ∧ 0 < m ∧
        ∀ x y : Fin n → Bool, x ≠ y →
          ((H.filter fun h ↦ h x = h y).card : ℝ) / H.card ≤ 1 / (m : ℝ) :=
  HashFamily.isUniversalHashFamily_fin_iff H

/-- Canonical equivalence between `Fin k → Bool` and `Fin (2 ^ k)`. -/
@[expose] noncomputable def boolVecEquivFin (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Fintype.equivFin (Fin k → Bool)).trans
    (finCongr (by simp : Fintype.card (Fin k → Bool) = 2 ^ k))

/-- Definitional unfolding of `boolVecEquivFin`. -/
lemma boolVecEquivFin_def (k : ℕ) :
    boolVecEquivFin k =
      (Fintype.equivFin (Fin k → Bool)).trans
        (finCongr (by simp : Fintype.card (Fin k → Bool) = 2 ^ k)) :=
  rfl

/-- Canonical `Fin (2 ^ k)`-valued realization of the binary Carter--Wegman linear hash family
`HashFamily.f2LinearHashFamily n k`, obtained by transporting the codomain `Fin k → Bool` along
`boolVecEquivFin k`. -/
@[expose] noncomputable def f2LinearHashFamilyFin (n k : ℕ) :
    Finset ((Fin n → Bool) → Fin (2 ^ k)) :=
  (HashFamily.f2LinearHashFamily n k).image fun h x ↦ boolVecEquivFin k (h x)

/-- Definitional unfolding of `f2LinearHashFamilyFin`. -/
lemma f2LinearHashFamilyFin_def (n k : ℕ) :
    f2LinearHashFamilyFin n k =
      (HashFamily.f2LinearHashFamily n k).image fun h x ↦ boolVecEquivFin k (h x) :=
  rfl

/-- Membership characterization of `f2LinearHashFamilyFin`. -/
@[simp, grind =]
lemma mem_f2LinearHashFamilyFin {n k : ℕ} {g : (Fin n → Bool) → Fin (2 ^ k)} :
    g ∈ f2LinearHashFamilyFin n k ↔
      ∃ h ∈ HashFamily.f2LinearHashFamily n k, (fun x ↦ boolVecEquivFin k (h x)) = g := by
  simp [f2LinearHashFamilyFin_def]

/-- `f2LinearHashFamilyFin n k` is a `2`-universal hash family. -/
theorem isUniversalHashFamily_f2LinearHashFamilyFin (n k : ℕ) :
    HashFamily.IsUniversalHashFamily (f2LinearHashFamilyFin n k) := by
  rw [f2LinearHashFamilyFin_def]
  exact (HashFamily.isUniversalHashFamily_image_equiv_iff
    (Equiv.refl (Fin n → Bool)) (boolVecEquivFin k)
    (HashFamily.f2LinearHashFamily n k)).mpr
    (HashFamily.isUniversalHashFamily_f2LinearHashFamily n k)

/-- `f2LinearHashFamilyFin n k` is nonempty. -/
theorem f2LinearHashFamilyFin_nonempty (n k : ℕ) :
    (f2LinearHashFamilyFin n k).Nonempty :=
  (isUniversalHashFamily_f2LinearHashFamilyFin n k).nonempty

/-- The `Fin (2 ^ k)`-valued linear hash family `f2LinearHashFamilyFin n k` has cardinality
`2 ^ (k * n)`. -/
theorem card_f2LinearHashFamilyFin (n k : ℕ) :
    (f2LinearHashFamilyFin n k).card = 2 ^ (k * n) := by
  have hφ : Function.Injective
      (fun (h : (Fin n → Bool) → (Fin k → Bool)) x ↦ boolVecEquivFin k (h x)) := by
    intro h₁ h₂ hEq
    funext x
    exact (boolVecEquivFin k).injective (congrFun hEq x)
  rw [f2LinearHashFamilyFin_def, Finset.card_image_of_injective _ hφ,
    HashFamily.card_f2LinearHashFamily]

/-- Whenever `k < n`, there exists a universal hash family compressing `n`-bit Boolean strings into
`Fin m` with strictly fewer buckets `m < 2 ^ n`. -/
theorem exists_universalHashFamily_fin_shrink {n k : ℕ} (hkn : k < n) :
    ∃ (m : ℕ) (H : Finset ((Fin n → Bool) → Fin m)),
      m < 2 ^ n ∧ HashFamily.IsUniversalHashFamily H :=
  ⟨2 ^ k, f2LinearHashFamilyFin n k, Nat.pow_lt_pow_right (by decide : 1 < 2) hkn,
    isUniversalHashFamily_f2LinearHashFamilyFin n k⟩

/-- Preimage of a target `y : Fin k → Bool` under `τ : (Fin n → Bool) → (Fin k → Bool)` equals
the coordinatewise intersection `⋂ i : Fin k, {a | τ a i = y i}`. -/
theorem af16_preimage_intersection_eq {n k : ℕ}
    (τ : (Fin n → Bool) → (Fin k → Bool)) (y : Fin k → Bool) :
    τ ⁻¹' {y} = ⋂ i : Fin k, {a : Fin n → Bool | τ a i = y i} :=
  HashFamily.preimage_pi_eq_iInter τ y

/-- Uniform measure and real counting-fraction equality between `τ ⁻¹' {y}` and the
coordinatewise intersection over `Fin n → Bool`. -/
theorem af16_uniformProb_preimage_eq_iInter {n k : ℕ} [MeasurableSpace (Fin n → Bool)]
    (τ : (Fin n → Bool) → (Fin k → Bool)) (y : Fin k → Bool) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)) (τ ⁻¹' {y}) =
        MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
          (⋂ i : Fin k, {a : Fin n → Bool | τ a i = y i}) ∧
      ((Finset.univ.filter fun a : Fin n → Bool ↦ τ a = y).card : ℝ) / (2 : ℝ) ^ n =
        ((Finset.univ.filter fun a : Fin n → Bool ↦ ∀ i : Fin k, τ a i = y i).card : ℝ) /
          (2 : ℝ) ^ n := by
  refine ⟨by rw [af16_preimage_intersection_eq], ?_⟩
  have hfilt : (Finset.univ.filter fun a : Fin n → Bool ↦ τ a = y) =
      (Finset.univ.filter fun a : Fin n → Bool ↦ ∀ i : Fin k, τ a i = y i) := by
    ext a
    simp [funext_iff]
  rw [hfilt]

/-- Uniform measure of `τ ⁻¹' {y}` and of the coordinatewise intersection
`⋂ i : Fin k, {a | τ a i = y i}` over `Fin n → Bool` both equal the counting ratio
`# {a | τ a = y} / 2 ^ n` in `ENNReal`. -/
theorem af16_uniformProb_preimage_eq_card_div {n k : ℕ}
    [MeasurableSpace (Fin n → Bool)] [MeasurableSingletonClass (Fin n → Bool)]
    (τ : (Fin n → Bool) → (Fin k → Bool)) (y : Fin k → Bool) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)) (τ ⁻¹' {y}) =
        ((Finset.univ.filter fun a : Fin n → Bool ↦ τ a = y).card : ENNReal) /
          (2 ^ n : ENNReal) ∧
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
          (⋂ i : Fin k, {a : Fin n → Bool | τ a i = y i}) =
        ((Finset.univ.filter fun a : Fin n → Bool ↦ τ a = y).card : ENNReal) /
          (2 ^ n : ENNReal) := by
  have h := (HashFamily.uniformOfFinset_preimage_pi_eq τ y).2
  have hcard : (Fintype.card (Fin n → Bool) : ENNReal) = (2 ^ n : ENNReal) := by
    simp
  rw [hcard] at h
  exact ⟨h, by rw [← af16_preimage_intersection_eq, h]⟩

/-- Uniform probability of selecting an element of a subset `S ⊆ Fin n → Bool` of cardinality
`2 ^ n / 8` (for `3 ≤ n`) is `1 / 8`. -/
theorem af16_lemma6_preimage_prob_one_div_eight {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (Fin n → Bool)) (hS : S.card = 2 ^ n / 8) :
    (S.card : ℝ) / (2 : ℝ) ^ n = 1 / 8 :=
  HashFamily.card_div_pow_two_eq_one_div_eight hn hS

/-- Non-vacuity witness for `af16_lemma6_preimage_prob_one_div_eight`: for every `n ≥ 3` and target
`y : Fin 3 → Bool`, the first-three-bits projection has fiber cardinality `2 ^ n / 8` and uniform
preimage probability `1 / 8`. -/
theorem exists_hash_preimage_card_div_eight {n : ℕ} (hn : 3 ≤ n) (y : Fin 3 → Bool) :
    ∃ h : (Fin n → Bool) → (Fin 3 → Bool),
      (Finset.univ.filter fun x : Fin n → Bool ↦ h x = y).card = 2 ^ n / 8 ∧
        ((Finset.univ.filter fun x : Fin n → Bool ↦ h x = y).card : ℝ) / (2 : ℝ) ^ n = 1 / 8 := by
  let h : (Fin n → Bool) → (Fin 3 → Bool) := fun x i ↦ x ⟨i.1, by omega⟩
  let embed : (Fin (n - 3) → Bool) → (Fin n → Bool) := fun z j ↦
    if hj : j.1 < 3 then y ⟨j.1, hj⟩ else z ⟨j.1 - 3, by omega⟩
  have hinj : Function.Injective embed := by
    intro z₁ z₂ hEq
    funext k
    have hk := congrFun hEq ⟨k.1 + 3, by omega⟩
    dsimp only [embed] at hk
    split_ifs at hk with hlt
    · omega
    · have hidx : (⟨k.1 + 3 - 3, by omega⟩ : Fin (n - 3)) = k := Fin.ext (Nat.add_sub_cancel _ 3)
      simpa [hidx] using hk
  have hfilt : (Finset.univ.filter fun x : Fin n → Bool ↦ h x = y) = Finset.univ.image embed := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨fun k ↦ x ⟨k.1 + 3, by omega⟩, ?_⟩
      funext j
      dsimp only [embed]
      split_ifs with hj
      · exact (congrFun hx ⟨j.1, hj⟩).symm
      · congr 1
        exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt hj))
    · rintro ⟨z, rfl⟩
      funext i
      simp [h, embed, i.2]
  have hpow : 2 ^ (n - 3) = 2 ^ n / 8 := by
    have hmul : 2 ^ n = 2 ^ (n - 3) * 8 := by
      have hsum : (n - 3) + 3 = n := by omega
      calc
        2 ^ n = 2 ^ ((n - 3) + 3) := by rw [hsum]
        _ = 2 ^ (n - 3) * 2 ^ 3 := pow_add 2 (n - 3) 3
        _ = 2 ^ (n - 3) * 8 := by norm_num
    rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < 8)]
  have hcard : (Finset.univ.filter fun x : Fin n → Bool ↦ h x = y).card = 2 ^ n / 8 := by
    rw [hfilt, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hpow]
  exact ⟨h, hcard, af16_lemma6_preimage_prob_one_div_eight hn _ hcard⟩

end Recap

/-! ### Section 3.1: Construction Inconsistencies (`n` vs `n^2` and Bucket Cardinalities) -/

section Inconsistencies

open PaperLib

/-- Concatenating `n` blocks of length `n` yields a bit-string of length `n ^ 2`. -/
theorem length_flatten_ofFn_blocks_eq_sq {n : ℕ}
    (blocks : Fin n → List Bool) (hblocks : ∀ i : Fin n, (blocks i).length = n) :
    (List.ofFn blocks).flatten.length = n ^ 2 := by
  rw [List.length_flatten, List.map_ofFn]
  have hfun : List.length ∘ blocks = fun _ : Fin n ↦ n := funext hblocks
  rw [hfun, List.ofFn_const, List.sum_replicate, smul_eq_mul, sq]

/-- Output bit-lengths `n` and `n ^ 2` coincide if and only if `n = 0` or `n = 1`. -/
theorem output_length_eq_sq_iff (n : ℕ) : n = n ^ 2 ↔ n = 0 ∨ n = 1 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · constructor
    · intro h
      change n + 2 = (n + 2) ^ 2 at h
      have hsq : (n + 2) ^ 2 = (n + 2) * (n + 2) := sq (n + 2)
      have hle : 2 * (n + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    · rintro (h | h) <;> omega

/-- For `2 ≤ n`, the quadratic output length `n ^ 2` strictly exceeds `n`. -/
theorem output_length_lt_sq {n : ℕ} (hn : 2 ≤ n) : n < n ^ 2 := by
  have hsq : n ^ 2 = n * n := sq n
  have hle : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

/-- For `2 ≤ n`, the cardinality of `{0, 1} ^ n` is strictly less than that of `{0, 1} ^ (n ^ 2)`.
-/
theorem domain_card_lt_sq_codomain_card {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Fin n → Bool) < Fintype.card (Fin (n ^ 2) → Bool) :=
  HashFamily.fintype_card_fin_bool_lt (output_length_lt_sq hn)

/-- For `2 ≤ n`, there is no bijection between `Fin n → Bool` and `Fin (n ^ 2) → Bool`. -/
theorem isEmpty_equiv_boolVec_sq {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty ((Fin n → Bool) ≃ (Fin (n ^ 2) → Bool)) :=
  ⟨fun e ↦ (domain_card_lt_sq_codomain_card hn).ne (Fintype.card_congr e)⟩

/-- For `2 ≤ n`, the uniform singleton probability `2 ^ (-(n ^ 2))` is strictly smaller than
`2 ^ (-n)`. -/
theorem uniform_target_prob_sq_lt {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (2 : ℝ) ^ (n ^ 2) < 1 / (2 : ℝ) ^ n := by
  have hlt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n ^ 2) :=
    pow_lt_pow_right₀ (by norm_num) (output_length_lt_sq hn)
  exact one_div_lt_one_div_of_lt (by positivity) hlt

/-- The bit-string codomain `Fin 3 → Bool` (`8` elements) is inequivalent in cardinality to the
four-bucket integer codomain `Fin 4` (`4` elements). -/
theorem card_boolVec_three_ne_four :
    Fintype.card (Fin 3 → Bool) ≠ Fintype.card (Fin 4) := by
  simp

private lemma add_one_lt_pow_two_of_two_le {k : ℕ} (hk : 2 ≤ k) : k + 1 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ, mul_two]
    omega

/-- For `4 ≤ n`, the bucket-index set `Fin (Nat.log 2 n + 1)` has strictly fewer elements than
the binary string space `Fin (Nat.log 2 n) → Bool`. -/
theorem card_log_buckets_lt_card_boolVec {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (Fin (Nat.log 2 n + 1)) < Fintype.card (Fin (Nat.log 2 n) → Bool) := by
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  have hlog : 2 ≤ Nat.log 2 n := by
    have h4 : Nat.log 2 4 ≤ Nat.log 2 n := Nat.log_mono_right hn
    have heq : Nat.log 2 4 = 2 := by decide
    omega
  exact add_one_lt_pow_two_of_two_le hlog

end Inconsistencies

end Papers.arxiv_2103_15246
