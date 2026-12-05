module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "New identities for the
   Shannon function and applications", arXiv:2102.12692 (v1), https://arxiv.org/abs/2102.12692.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12692.BlockParityIdentities

/-!
# Block-Size Three and General $n$-Block Parity Identities

Block-size 3 parity-agreement probabilities, conditional entropies $H(\mathbf{Z} \mid \mathbf{Y})$
and $H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z})$, the grouping-axiom branch reduction, the Second
New Identity (`\label{equation:3Hpq}`), the even/odd binomial error sums $u_n(p)$ and $v_n(p)$,
and the general $n$-block parity, grouped, and binary-entropy decomposition identities of the
Abstract and Section 4 in `BruenNewIdentities.tex` (`arXiv:2102.12692v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.12692».bsc3_parity_agreement_prob`,
  `Papers.«arxiv-2102.12692».bsc3_condEntropy_parity_given_output`,
  `Papers.«arxiv-2102.12692».block3_branch_entropy`,
  `Papers.«arxiv-2102.12692».bsc3_condEntropy_input_given_output_parity`,
  `Papers.«arxiv-2102.12692».second_new_identity_block3` (`\label{equation:3Hpq}`).
- `Papers.«arxiv-2102.12692».bscEvenErrorProb`, `Papers.«arxiv-2102.12692».bscOddErrorProb`,
  `Papers.«arxiv-2102.12692».bscEvenErrorProb_add_bscOddErrorProb`,
  `Papers.«arxiv-2102.12692».bscEvenErrorProb_eq`,
  `Papers.«arxiv-2102.12692».bscOddErrorProb_eq`,
  `Papers.«arxiv-2102.12692».bsc_general_block_parity_identity`.
- `Papers.«arxiv-2102.12692».vecEntropyBits_eq_sum_qaryEntropyBase`,
  `Papers.«arxiv-2102.12692».logb_two_nat_eq_sum_qaryEntropyBase`,
  `Papers.«arxiv-2102.12692».bsc_general_block_grouped_identity`,
  `Papers.«arxiv-2102.12692».bsc_general_block_binary_entropy_decomp`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`):
- Section 4, Blocks of Size Three & `\label{equation:3Hpq}` (lines 568–642):
  `bsc3_parity_agreement_prob`, `bsc3_condEntropy_parity_given_output`, `block3_branch_entropy`,
  `bsc3_condEntropy_input_given_output_parity`, `second_new_identity_block3`.
- Abstract (lines 55–61) & Section 4, General $n$-block parity, grouped, and binary-entropy
  identities (lines 653–662): `bscEvenErrorProb`, `bscOddErrorProb`,
  `bscEvenErrorProb_add_bscOddErrorProb`, `bscEvenErrorProb_eq`, `bscOddErrorProb_eq`,
  `bsc_general_block_parity_identity`, `vecEntropyBits_eq_sum_qaryEntropyBase`,
  `logb_two_nat_eq_sum_qaryEntropyBase`, `bsc_general_block_grouped_identity`,
  `bsc_general_block_binary_entropy_decomp`.

## Formalization notes

None in Section 4 (blocks of size 3 and general $n$-block parity identities).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

section PrivateHelpers

private lemma sum_hammingDiff_card_eq {n : ℕ} (y : Fin n → Bool) (g : ℕ → ℝ) :
    ∑ x : Fin n → Bool, g (hammingDiffSet x y).card =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x : Fin n → Bool ↦ (hammingDiffSet x y).card)
    (fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingDiff_card_le x y)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
      (hammingDiffSet x y).card = k), g (hammingDiffSet x y).card = g k := fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_hammingDiff_eq, nsmul_eq_mul]

private lemma boolVecParity_eq_not_iff_odd_hammingDiff {n : ℕ} (x y : Fin n → Bool) :
    boolVecParity x = !boolVecParity y ↔ Odd (hammingDiffSet x y).card := by
  rw [← boolVecParity_ne_iff_odd_hammingDiff]
  cases boolVecParity x <;> cases boolVecParity y <;> decide

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private lemma bsc_real_set {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Set ((Fin n → Bool) × (Fin n → Bool))) :
    (bscJointPMF n p hp0 hp1).toMeasure.real S =
      ∑ ω : (Fin n → Bool) × (Fin n → Bool), by classical exact
        if ω ∈ S then
          (1 / 2 : ℝ) ^ n * p ^ (n - (hammingDiffSet ω.1 ω.2).card) *
            (1 - p) ^ (hammingDiffSet ω.1 ω.2).card
        else 0 := by
  classical
  rw [bscJointPMF_eq_inhomogBscJointPMF, inhomogBsc_real_set]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ S
  · simp only [hω, ↓reduceIte]
    have hsing := bsc_real_singleton p hp0 hp1 ω.1 ω.2
    rw [bscJointPMF_eq_inhomogBscJointPMF, inhomogBsc_real_singleton] at hsing
    exact hsing
  · simp [hω]

private lemma bsc_real_parity_inter_snd_of_iff {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin n → Bool) (z : Bool) (P_par : ℕ → Prop) [DecidablePred P_par]
    (hpar : ∀ x : Fin n → Bool, boolVecParity x = z ↔ P_par (hammingDiffSet x y).card) :
    (bscJointPMF n p hp0 hp1).toMeasure.real
        ((fun ω : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y}) =
      (1 / 2 : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          if P_par k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0 := by
  have hev : ((fun ω : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
      Prod.snd ⁻¹' {y}) = {ω | boolVecParity ω.1 = z ∧ ω.2 = y} := by
    ext ω; simp
  rw [hev, bsc_real_set, Fintype.sum_prod_type]
  dsimp only
  trans ∑ x : Fin n → Bool,
      if P_par (hammingDiffSet x y).card then
        (1 / 2 : ℝ) ^ n * p ^ (n - (hammingDiffSet x y).card) *
          (1 - p) ^ (hammingDiffSet x y).card
      else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single y]
    · simp only [Set.mem_ofPred_eq, and_true, hpar x]
    · intro b _ hby
      simp only [Set.mem_ofPred_eq, hby, and_false, ↓reduceIte]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  · have hsum := sum_hammingDiff_card_eq y fun k ↦
      if P_par k then (1 / 2 : ℝ) ^ n * p ^ (n - k) * (1 - p) ^ k else 0
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : P_par k
    · simp only [hk, ↓reduceIte]; ring
    · simp [hk]

private lemma bsc_parity_agreement_prob_aux {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_par : ℕ → Prop) [DecidablePred P_par] (Q_eq : Bool → Bool → Prop)
    (hpar : ∀ x y : Fin n → Bool, Q_eq (boolVecParity x) (boolVecParity y) ↔
      P_par (hammingDiffSet x y).card) :
    (bscJointPMF n p hp0 hp1).toMeasure.real
        {ω | Q_eq (boolVecParity ω.1) (boolVecParity ω.2)} =
      ∑ k ∈ Finset.range (n + 1),
        if P_par k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0 := by
  rw [bsc_real_set, Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  trans ∑ y : Fin n → Bool,
      (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
        if P_par k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    trans ∑ x : Fin n → Bool,
        if P_par (hammingDiffSet x y).card then
          (1 / 2 : ℝ) ^ n * p ^ (n - (hammingDiffSet x y).card) *
            (1 - p) ^ (hammingDiffSet x y).card
        else 0
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Set.mem_ofPred_eq, hpar x y]
    · have hsum := sum_hammingDiff_card_eq y fun k ↦
        if P_par k then (1 / 2 : ℝ) ^ n * p ^ (n - k) * (1 - p) ^ k else 0
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : P_par k
      · simp only [hk, ↓reduceIte]; ring
      · simp [hk]
  · simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]

private lemma bsc_condEntropy_input_given_output_parity_aux (n : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let P := (bscJointPMF n p hp0 hp1).toMeasure
    let u := ∑ k ∈ Finset.range (n + 1),
      if Even k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0
    let v := ∑ k ∈ Finset.range (n + 1),
      if Odd k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0
    condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P =
      u * (∑ k ∈ Finset.range (n + 1), if Even k then
        (n.choose k : ℝ) *
          (-(p ^ (n - k) * (1 - p) ^ k / u) *
            Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / u)) else 0) +
      v * (∑ k ∈ Finset.range (n + 1), if Odd k then
        (n.choose k : ℝ) *
          (-(p ^ (n - k) * (1 - p) ^ k / v) *
            Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / v)) else 0) := by
  intro P u v
  let V : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × Bool :=
    fun ω ↦ (Prod.snd ω, boolVecParity ω.1)
  have h2n_ne : ((1 / 2 : ℝ) ^ n) ≠ 0 := by positivity
  have hV_prob : ∀ (y : Fin n → Bool) (z : Bool),
      P.real (V ⁻¹' {(y, z)}) =
        (1 / 2 : ℝ) ^ n * (if z = boolVecParity y then u else v) := fun y z ↦ by
    have hev : V ⁻¹' {(y, z)} =
        (fun ω : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y} := by
      ext ω; simp [V, Prod.ext_iff, and_comm]
    rw [hev]
    by_cases hz : z = boolVecParity y
    · subst hz
      simp only [↓reduceIte, u]
      exact bsc_real_parity_inter_snd_of_iff p hp0 hp1 y (boolVecParity y) Even
        fun x ↦ boolVecParity_eq_iff_even_hammingDiff x y
    · have hz_not : z = !boolVecParity y := bool_eq_not_of_ne hz
      subst hz_not
      have hne : (!boolVecParity y) ≠ boolVecParity y := Bool.not_ne_self _
      simp only [hne, ↓reduceIte, v]
      exact bsc_real_parity_inter_snd_of_iff p hp0 hp1 y (!boolVecParity y) Odd
        fun x ↦ boolVecParity_eq_not_iff_odd_hammingDiff x y
  have hbranch : ∀ (y : Fin n → Bool) (z : Bool) (c : ℝ)
      (P_par : ℕ → Prop) [DecidablePred P_par],
      P.real (V ⁻¹' {(y, z)}) = (1 / 2 : ℝ) ^ n * c →
      (∀ x : Fin n → Bool, boolVecParity x = z ↔ P_par (hammingDiffSet x y).card) →
      (if P.real (V ⁻¹' {(y, z)}) = 0 then 0 else P.real (V ⁻¹' {(y, z)}) *
        ∑ x : Fin n → Bool, -(P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
          P.real (V ⁻¹' {(y, z)})) *
          Real.logb 2 (P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
            P.real (V ⁻¹' {(y, z)}))) =
        (1 / 2 : ℝ) ^ n * (c * ∑ k ∈ Finset.range (n + 1),
          if P_par k then
            (n.choose k : ℝ) *
              (-(p ^ (n - k) * (1 - p) ^ k / c) *
                Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / c))
          else 0) := fun y z c P_par _ hv hpar_iff ↦ by
    rw [hv]
    by_cases hc : c = 0
    · simp [hc]
    · have hne : (1 / 2 : ℝ) ^ n * c ≠ 0 := mul_ne_zero h2n_ne hc
      simp only [hne, ↓reduceIte, mul_assoc]
      congr 2
      have hterm : ∀ x : Fin n → Bool,
          -(P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) / ((1 / 2 : ℝ) ^ n * c)) *
            Real.logb 2 (P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
              ((1 / 2 : ℝ) ^ n * c)) =
            (fun k ↦ if P_par k then
              -(p ^ (n - k) * (1 - p) ^ k / c) *
                Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / c)
            else 0) (hammingDiffSet x y).card := fun x ↦ by
        by_cases hPk : P_par (hammingDiffSet x y).card
        · simp only [hPk, ↓reduceIte]
          have hpar : boolVecParity x = z := (hpar_iff x).mpr hPk
          have hev : Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)} = ({(x, y)} : Set _) := by
            ext ⟨a, b⟩
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
              V]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1 ▸ hpar⟩⟩
          rw [hev, bsc_real_singleton, mul_assoc ((1 / 2 : ℝ) ^ n), mul_div_mul_left _ _ h2n_ne]
        · simp only [hPk, ↓reduceIte]
          have hpar : boolVecParity x ≠ z := fun h ↦ hPk ((hpar_iff x).mp h)
          have hev : Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)} = ∅ := by
            ext ⟨a, b⟩
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
              Set.mem_empty_iff_false, iff_false, not_and, V]
            intro hax _ hzb; exact hpar (hax ▸ hzb)
          rw [hev, measureReal_empty]
          simp
      trans ∑ x : Fin n → Bool,
          (fun k ↦ if P_par k then
            -(p ^ (n - k) * (1 - p) ^ k / c) *
              Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / c)
          else 0) (hammingDiffSet x y).card
      · exact Finset.sum_congr rfl fun x _ ↦ hterm x
      · have hsum := sum_hammingDiff_card_eq y fun k ↦
          if P_par k then -(p ^ (n - k) * (1 - p) ^ k / c) *
            Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / c) else 0
        rw [hsum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hPk : P_par k
        · simp only [hPk, ↓reduceIte]
        · simp [hPk]
  have hinner_V : ∀ y : Fin n → Bool,
      (∑ z : Bool,
        if P.real (V ⁻¹' {(y, z)}) = 0 then 0 else P.real (V ⁻¹' {(y, z)}) *
          ∑ x : Fin n → Bool, -(P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
            P.real (V ⁻¹' {(y, z)})) *
            Real.logb 2 (P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
              P.real (V ⁻¹' {(y, z)}))) =
        (1 / 2 : ℝ) ^ n *
          (u * (∑ k ∈ Finset.range (n + 1), if Even k then
            (n.choose k : ℝ) *
              (-(p ^ (n - k) * (1 - p) ^ k / u) *
                Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / u)) else 0) +
          v * (∑ k ∈ Finset.range (n + 1), if Odd k then
            (n.choose k : ℝ) *
              (-(p ^ (n - k) * (1 - p) ^ k / v) *
                Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / v)) else 0)) := fun y ↦ by
    have hb1 := hbranch y (boolVecParity y) u Even (by simp [hV_prob])
      fun x ↦ boolVecParity_eq_iff_even_hammingDiff x y
    have hb2 := hbranch y (!boolVecParity y) v Odd (by simp [hV_prob])
      fun x ↦ boolVecParity_eq_not_iff_odd_hammingDiff x y
    rw [Fintype.sum_bool]
    cases hpy : boolVecParity y
    · rw [hpy] at hb1
      rw [hpy, Bool.not_false] at hb2
      rw [hb1, hb2, ← mul_add, add_comm]
    · rw [hpy] at hb1
      rw [hpy, Bool.not_true] at hb2
      rw [hb1, hb2, ← mul_add]
  change condEntropyRVBits Prod.fst V P = _
  rw [condEntropyRVBits_eq_weighted_sum measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun y _ ↦ hinner_V y]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]

private lemma sum_range_four_even (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range 4, if Even k then f k else 0) = f 0 + f 2 := by
  simp [Finset.sum_range_succ, Nat.even_iff]

private lemma sum_range_four_odd (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range 4, if Odd k then f k else 0) = f 1 + f 3 := by
  simp [Finset.sum_range_succ, Nat.odd_iff]

private lemma vecEntropyBits_four_tail_eq (x₀ x₁ : ℝ) :
    -(x₀) * Real.logb 2 x₀ + 3 * (-(x₁) * Real.logb 2 x₁) =
      vecEntropyBits ![x₀, x₁, x₁, x₁] := by
  rw [vecEntropyBits_eq_sum_neg_mul_logb, Fin.sum_univ_four]
  have h0 : (![x₀, x₁, x₁, x₁] : Fin 4 → ℝ) 0 = x₀ := rfl
  have h1 : (![x₀, x₁, x₁, x₁] : Fin 4 → ℝ) 1 = x₁ := rfl
  have h2 : (![x₀, x₁, x₁, x₁] : Fin 4 → ℝ) 2 = x₁ := rfl
  have h3 : (![x₀, x₁, x₁, x₁] : Fin 4 → ℝ) 3 = x₁ := rfl
  rw [h0, h1, h2, h3]
  ring

end PrivateHelpers

section BlockSizeThree

/-- Block-size $3$ parity agreement and disagreement probabilities (`BruenNewIdentities.tex`
lines 594–608): for the third extension of a binary symmetric channel with success probability
$p \in [0, 1]$ and $q = 1 - p$, $\Pr(x_1 + x_2 + x_3 = y_1 + y_2 + y_3) = p^3 + 3pq^2$ and
$\Pr(x_1 + x_2 + x_3 \ne y_1 + y_2 + y_3) = q^3 + 3qp^2$. -/
theorem bsc3_parity_agreement_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let P := (bscJointPMF 3 p hp0 hp1).toMeasure
    P.real {ω | boolVecParity ω.1 = boolVecParity ω.2} = p ^ 3 + 3 * p * q ^ 2 ∧
    P.real {ω | boolVecParity ω.1 ≠ boolVecParity ω.2} = q ^ 3 + 3 * q * p ^ 2 := by
  intro q P
  constructor
  · have h := bsc_parity_agreement_prob_aux (n := 3) p hp0 hp1 Even (· = ·)
      boolVecParity_eq_iff_even_hammingDiff
    rw [h, sum_range_four_even]
    norm_num [q]
  · have h := bsc_parity_agreement_prob_aux (n := 3) p hp0 hp1 Odd (· ≠ ·)
      boolVecParity_ne_iff_odd_hammingDiff
    rw [h, sum_range_four_odd]
    norm_num [q]
    ring

/-- Block-size $3$ conditional parity entropy (`BruenNewIdentities.tex` lines 592–593):
$H(\mathbf{Z} \mid \mathbf{Y}) = H(p^3 + 3pq^2, q^3 + 3qp^2)$ for
$\mathbf{Z} = x_1 + x_2 + x_3$. -/
theorem bsc3_condEntropy_parity_given_output (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let P := (bscJointPMF 3 p hp0 hp1).toMeasure
    condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd P =
      Real.qaryEntropyBase 2 (p ^ 3 + 3 * p * q ^ 2) := by
  intro q P
  change condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd
      (inhomogBscJointPMF (fun _ : Fin 3 ↦ p) (fun _ ↦ ⟨hp0, hp1⟩)).toMeasure = _
  refine inhomogBsc_condEntropy_parity_given_output_eq (fun _ : Fin 3 ↦ p)
    (fun _ ↦ ⟨hp0, hp1⟩) (p ^ 3 + 3 * p * q ^ 2) fun y z ↦ ?_
  change (bscJointPMF 3 p hp0 hp1).toMeasure.real
      ((fun ω : (Fin 3 → Bool) × (Fin 3 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
        Prod.snd ⁻¹' {y}) = _
  by_cases hz : z = boolVecParity y
  · subst hz
    simp only [↓reduceIte]
    rw [bsc_real_parity_inter_snd_of_iff p hp0 hp1 y (boolVecParity y) Even
      fun x ↦ boolVecParity_eq_iff_even_hammingDiff x y, sum_range_four_even]
    norm_num [q]
  · have hz_not : z = !boolVecParity y := bool_eq_not_of_ne hz
    subst hz_not
    have hne : (!boolVecParity y) ≠ boolVecParity y := Bool.not_ne_self _
    simp only [hne, ↓reduceIte]
    rw [bsc_real_parity_inter_snd_of_iff p hp0 hp1 y (!boolVecParity y) Odd
      fun x ↦ boolVecParity_eq_not_iff_odd_hammingDiff x y, sum_range_four_odd]
    norm_num [q]
    ring

/-- Grouping axiom step ($m = 1$) in the block-size $3$ derivation (`BruenNewIdentities.tex`
lines 614–627):
$$(p^3 + 3pq^2) H\!\left(\frac{p^3}{p^3+3pq^2}, \frac{pq^2}{p^3+3pq^2},
\frac{pq^2}{p^3+3pq^2}, \frac{pq^2}{p^3+3pq^2}\right)
= (p^3 + 3pq^2) H\!\left(\frac{p^3}{p^3+3pq^2}, \frac{3pq^2}{p^3+3pq^2}\right)
+ 3pq^2 \log_2 3.$$ -/
theorem block3_branch_entropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    (p ^ 3 + 3 * p * q ^ 2) *
        vecEntropyBits ![p ^ 3 / (p ^ 3 + 3 * p * q ^ 2), p * q ^ 2 / (p ^ 3 + 3 * p * q ^ 2),
          p * q ^ 2 / (p ^ 3 + 3 * p * q ^ 2), p * q ^ 2 / (p ^ 3 + 3 * p * q ^ 2)] =
      (p ^ 3 + 3 * p * q ^ 2) * Real.qaryEntropyBase 2 (p ^ 3 / (p ^ 3 + 3 * p * q ^ 2)) +
        3 * p * q ^ 2 * Real.logb 2 3 := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · have hp1 : p = 1 := by linarith
    subst hp1
    simp [vecEntropyBits_def, Fin.sum_univ_four]
  · set S : ℝ := p ^ 3 + 3 * p * q ^ 2
    have hS_pos : 0 < S := by positivity
    let u : Fin 3 → ℝ := fun _ ↦ p * q ^ 2 / S
    have hu_nn : ∀ b : Fin 3, 0 ≤ u b := fun _ ↦ by positivity
    have hu_sum : ∑ b : Fin 3, u b = 3 * p * q ^ 2 / S := by
      simp only [u, Fin.sum_univ_three]
      ring
    have hu_sum_pos : 0 < ∑ b : Fin 3, u b := by rw [hu_sum]; positivity
    have hsum1 : p ^ 3 / S + ∑ b : Fin 3, u b = 1 := by
      rw [hu_sum]
      field_simp [hS_pos.ne']
      dsimp [S]
      ring
    have hgrp := vecEntropyBits_grouping_singleton_left (p ^ 3 / S) u (by positivity)
      hu_nn hu_sum_pos hsum1
    have hvec_eq : vecEntropyBits ![p ^ 3 / S, p * q ^ 2 / S, p * q ^ 2 / S, p * q ^ 2 / S] =
        vecEntropyBits (Sum.elim (fun _ : Unit ↦ p ^ 3 / S) u) := by
      rw [vecEntropyBits_def, vecEntropyBits_def, Fin.sum_univ_four, Fintype.sum_sum_type,
        Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three]
      simp [u]
      ring
    have htail_eq : vecEntropyBits (fun b : Fin 3 ↦ u b / ∑ y : Fin 3, u y) = Real.logb 2 3 := by
      have hcoord : ∀ b : Fin 3, u b / ∑ y : Fin 3, u y = 1 / 3 := fun b ↦ by
        rw [hu_sum]
        dsimp [u]
        field_simp [hS_pos.ne', hp_pos.ne', hq_pos.ne']
      simp_rw [hcoord]
      rw [vecEntropyBits_def, Fin.sum_univ_three]
      have h3 : Real.negMulLog (1 / 3 : ℝ) + Real.negMulLog (1 / 3 : ℝ) +
          Real.negMulLog (1 / 3 : ℝ) = Real.log 3 := by
        simp only [Real.negMulLog_def, one_div, Real.log_inv]
        ring
      rw [h3, Real.logb]
    rw [hvec_eq, hgrp, htail_eq, hu_sum, mul_add]
    congr 1
    field_simp [hS_pos.ne']

/-- Block-size $3$ conditional input entropy (`BruenNewIdentities.tex` lines 609–630):
$$H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) =
(p^3 + 3pq^2) H\!\left(\frac{p^3}{p^3+3pq^2}, \frac{3pq^2}{p^3+3pq^2}\right) +
(q^3 + 3qp^2) H\!\left(\frac{q^3}{q^3+3qp^2}, \frac{3qp^2}{q^3+3qp^2}\right) + 3pq \log_2 3.$$ -/
theorem bsc3_condEntropy_input_given_output_parity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let P := (bscJointPMF 3 p hp0 hp1).toMeasure
    condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P =
      (p ^ 3 + 3 * p * q ^ 2) * Real.qaryEntropyBase 2 (p ^ 3 / (p ^ 3 + 3 * p * q ^ 2)) +
        (q ^ 3 + 3 * q * p ^ 2) * Real.qaryEntropyBase 2 (q ^ 3 / (q ^ 3 + 3 * q * p ^ 2)) +
        3 * p * q * Real.logb 2 3 := by
  intro q P
  have haux := bsc_condEntropy_input_given_output_parity_aux 3 p hp0 hp1
  dsimp only at haux
  have hu : (∑ k ∈ Finset.range (3 + 1),
      if Even k then (Nat.choose 3 k : ℝ) * p ^ (3 - k) * (1 - p) ^ k else 0) =
      p ^ 3 + 3 * p * q ^ 2 := by
    rw [show 3 + 1 = 4 by rfl, sum_range_four_even]
    norm_num [q]
  have hv : (∑ k ∈ Finset.range (3 + 1),
      if Odd k then (Nat.choose 3 k : ℝ) * p ^ (3 - k) * (1 - p) ^ k else 0) =
      q ^ 3 + 3 * q * p ^ 2 := by
    rw [show 3 + 1 = 4 by rfl, sum_range_four_odd]
    norm_num [q]
    ring
  rw [hu, hv] at haux
  have heven_vec :
      (∑ k ∈ Finset.range (3 + 1), if Even k then
        (Nat.choose 3 k : ℝ) *
          (-(p ^ (3 - k) * (1 - p) ^ k / (p ^ 3 + 3 * p * q ^ 2)) *
            Real.logb 2 (p ^ (3 - k) * (1 - p) ^ k / (p ^ 3 + 3 * p * q ^ 2))) else 0) =
        vecEntropyBits ![p ^ 3 / (p ^ 3 + 3 * p * q ^ 2),
          p * q ^ 2 / (p ^ 3 + 3 * p * q ^ 2), p * q ^ 2 / (p ^ 3 + 3 * p * q ^ 2),
          p * q ^ 2 / (p ^ 3 + 3 * p * q ^ 2)] := by
    rw [show 3 + 1 = 4 by rfl, sum_range_four_even, ← vecEntropyBits_four_tail_eq]
    norm_num [q]
  have hodd_vec :
      (∑ k ∈ Finset.range (3 + 1), if Odd k then
        (Nat.choose 3 k : ℝ) *
          (-(p ^ (3 - k) * (1 - p) ^ k / (q ^ 3 + 3 * q * p ^ 2)) *
            Real.logb 2 (p ^ (3 - k) * (1 - p) ^ k / (q ^ 3 + 3 * q * p ^ 2))) else 0) =
        vecEntropyBits ![q ^ 3 / (q ^ 3 + 3 * q * p ^ 2),
          q * p ^ 2 / (q ^ 3 + 3 * q * p ^ 2), q * p ^ 2 / (q ^ 3 + 3 * q * p ^ 2),
          q * p ^ 2 / (q ^ 3 + 3 * q * p ^ 2)] := by
    rw [show 3 + 1 = 4 by rfl, sum_range_four_odd, ← vecEntropyBits_four_tail_eq]
    norm_num [q]
    ring_nf
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hpq : p + q = 1 := by simp [q]
  have hqp : q + p = 1 := by simp [q]
  rw [haux, heven_vec, hodd_vec, block3_branch_entropy hp0 hq0 hpq,
    block3_branch_entropy hq0 hp0 hqp]
  have hlog3 : 3 * p * q ^ 2 + 3 * q * p ^ 2 = 3 * p * q := by dsimp [q]; ring
  nlinarith [hlog3]

/-- Second New Identity for blocks of size $3$ (`\label{equation:3Hpq}`, `BruenNewIdentities.tex`
lines 634–642), for $p \in [0, 1]$ and $q = 1 - p$:
$$3 H(p, q) = H(p^3 + 3pq^2, q^3 + 3qp^2) +
(p^3 + 3pq^2) H\!\left(\frac{p^3}{p^3+3pq^2}, \frac{3pq^2}{p^3+3pq^2}\right) +
(q^3 + 3qp^2) H\!\left(\frac{q^3}{q^3+3qp^2}, \frac{3qp^2}{q^3+3qp^2}\right) + 3pq \log_2 3.$$ -/
theorem second_new_identity_block3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    3 * Real.qaryEntropyBase 2 p =
      Real.qaryEntropyBase 2 (p ^ 3 + 3 * p * q ^ 2) +
        (p ^ 3 + 3 * p * q ^ 2) *
          Real.qaryEntropyBase 2 (p ^ 3 / (p ^ 3 + 3 * p * q ^ 2)) +
        (q ^ 3 + 3 * q * p ^ 2) *
          Real.qaryEntropyBase 2 (q ^ 3 / (q ^ 3 + 3 * q * p ^ 2)) +
        3 * p * q * Real.logb 2 3 := by
  intro q
  have hdecomp := bsc_parity_entropy_decomp 3 p hp0 hp1
  have h1 := bsc3_condEntropy_input_given_output_parity p hp0 hp1
  have h2 := bsc3_condEntropy_parity_given_output p hp0 hp1
  dsimp only at hdecomp h1 h2
  push_cast at hdecomp
  linarith

end BlockSizeThree

section GeneralBlockIdentity

/-- Even-weight binomial probability $u_n(p) = \sum_{k \text{ even}} \binom{n}{k} p^{n-k}(1-p)^k$
for $n$ independent uses of a BSC (`BruenNewIdentities.tex` lines 656–659). -/
@[expose] def bscEvenErrorProb (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if Even k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0

/-- Definitional unfolding of `bscEvenErrorProb`. -/
lemma bscEvenErrorProb_def (n : ℕ) (p : ℝ) :
    bscEvenErrorProb n p =
      ∑ k ∈ Finset.range (n + 1),
        if Even k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0 := rfl

/-- Odd-weight binomial probability $v_n(p) = \sum_{k \text{ odd}} \binom{n}{k} p^{n-k}(1-p)^k$
for $n$ independent uses of a BSC (`BruenNewIdentities.tex` lines 656–659). -/
@[expose] def bscOddErrorProb (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if Odd k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0

/-- Definitional unfolding of `bscOddErrorProb`. -/
lemma bscOddErrorProb_def (n : ℕ) (p : ℝ) :
    bscOddErrorProb n p =
      ∑ k ∈ Finset.range (n + 1),
        if Odd k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0 := rfl

/-- The even-error and odd-error binomial sums partition $1$: $u_n(p) + v_n(p) = 1$. -/
theorem bscEvenErrorProb_add_bscOddErrorProb (n : ℕ) (p : ℝ) :
    bscEvenErrorProb n p + bscOddErrorProb n p = 1 := by
  rw [bscEvenErrorProb_def, bscOddErrorProb_def, ← Finset.sum_add_distrib]
  have hterm : ∀ k : ℕ,
      (if Even k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0) +
        (if Odd k then (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k else 0) =
        (1 - p) ^ k * p ^ (n - k) * (n.choose k : ℝ) := fun k ↦ by
    rcases Nat.even_or_odd k with he | ho
    · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
      simp only [he, hno, ↓reduceIte, add_zero]
      ring
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ho, ↓reduceIte, zero_add]
      ring
  simp_rw [hterm]
  rw [← add_pow, sub_add_cancel, one_pow]

/-- Closed form $u_n(p) = \frac{1 + (2p - 1)^n}{2}$ for the even-error binomial sum. -/
theorem bscEvenErrorProb_eq (n : ℕ) (p : ℝ) :
    bscEvenErrorProb n p = (1 + (2 * p - 1) ^ n) / 2 := by
  have h1 : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k) = 1 := by
    have hp := add_pow (1 - p) p n
    rw [sub_add_cancel, one_pow] at hp
    conv_rhs => rw [hp]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k) = (2 * p - 1) ^ n := by
    have hp := add_pow (-(1 - p)) p n
    rw [show -(1 - p) + p = 2 * p - 1 by ring] at hp
    conv_rhs => rw [hp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_pow (1 - p) k]
    ring
  have hsum : (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k +
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k)) / 2 =
      (1 + (2 * p - 1) ^ n) / 2 := by
    rw [Finset.sum_add_distrib, h1, h2]
  rw [← hsum, bscEvenErrorProb_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with he | ho
  · simp only [he, ↓reduceIte]
    rw [he.neg_one_pow]
    ring
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
    simp only [hne, ↓reduceIte]
    rw [ho.neg_one_pow]
    ring

/-- Closed form $v_n(p) = \frac{1 - (2p - 1)^n}{2}$ for the odd-error binomial sum. -/
theorem bscOddErrorProb_eq (n : ℕ) (p : ℝ) :
    bscOddErrorProb n p = (1 - (2 * p - 1) ^ n) / 2 := by
  linarith [bscEvenErrorProb_add_bscOddErrorProb n p, bscEvenErrorProb_eq n p]

/-- General $n$-block parity identity (`BruenNewIdentities.tex` lines 653–662): for $n$
independent uses of a binary symmetric channel with success probability $p \in [0, 1]$,
$n H(p, q) = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) + H(u_n(p), v_n(p))$, together with the
explicit binomial expansion of $H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z})$ in terms of
$p^{n-k}(1-p)^k$ over even and odd error weights $k$. -/
theorem bsc_general_block_parity_identity (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let P := (bscJointPMF n p hp0 hp1).toMeasure
    let u := bscEvenErrorProb n p
    let v := bscOddErrorProb n p
    (n : ℝ) * Real.qaryEntropyBase 2 p =
      condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P +
        Real.qaryEntropyBase 2 u ∧
    condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P =
      u * (∑ k ∈ Finset.range (n + 1), if Even k then
        (n.choose k : ℝ) *
          (-(p ^ (n - k) * (1 - p) ^ k / u) *
            Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / u)) else 0) +
      v * (∑ k ∈ Finset.range (n + 1), if Odd k then
        (n.choose k : ℝ) *
          (-(p ^ (n - k) * (1 - p) ^ k / v) *
            Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / v)) else 0) := by
  intro P u v
  have hZY : condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd P =
      Real.qaryEntropyBase 2 u := by
    change condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd
        (inhomogBscJointPMF (fun _ : Fin n ↦ p) (fun _ ↦ ⟨hp0, hp1⟩)).toMeasure = _
    refine inhomogBsc_condEntropy_parity_given_output_eq (fun _ : Fin n ↦ p)
      (fun _ ↦ ⟨hp0, hp1⟩) u fun y z ↦ ?_
    change (bscJointPMF n p hp0 hp1).toMeasure.real
        ((fun ω : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y}) = _
    by_cases hz : z = boolVecParity y
    · subst hz
      simp only [↓reduceIte, u, bscEvenErrorProb_def]
      exact bsc_real_parity_inter_snd_of_iff p hp0 hp1 y (boolVecParity y) Even
        fun x ↦ boolVecParity_eq_iff_even_hammingDiff x y
    · have hz_not : z = !boolVecParity y := bool_eq_not_of_ne hz
      subst hz_not
      have hne : (!boolVecParity y) ≠ boolVecParity y := Bool.not_ne_self _
      have hv_sub : 1 - u = v := by
        linarith [bscEvenErrorProb_add_bscOddErrorProb n p]
      simp only [hne, ↓reduceIte, hv_sub, v, bscOddErrorProb_def]
      exact bsc_real_parity_inter_snd_of_iff p hp0 hp1 y (!boolVecParity y) Odd
        fun x ↦ boolVecParity_eq_not_iff_odd_hammingDiff x y
  have hid1 : (n : ℝ) * Real.qaryEntropyBase 2 p =
      condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P +
        Real.qaryEntropyBase 2 u := by
    have hdecomp := bsc_parity_entropy_decomp n p hp0 hp1
    dsimp only at hdecomp
    linarith [hdecomp, hZY]
  have hid2 := bsc_condEntropy_input_given_output_parity_aux n p hp0 hp1
  dsimp only at hid2
  rw [← bscEvenErrorProb_def n p, ← bscOddErrorProb_def n p] at hid2
  exact ⟨hid1, hid2⟩

private lemma qaryEntropyBase_two_eq (x : ℝ) :
    Real.qaryEntropyBase 2 x = (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2 := by
  rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma qaryEntropyBase_two_zero : Real.qaryEntropyBase 2 0 = 0 := by
  simp

private lemma qaryEntropyBase_two_one : Real.qaryEntropyBase 2 1 = 0 := by
  simp

private lemma sum_fin_zero_ge {k : ℕ} (w : Fin (k + 2) → ℝ) :
    (∑ i : Fin (k + 2), if (0 : Fin (k + 1)).val ≤ i.val then w i else 0) = ∑ i, w i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma sum_fin_succ_ge {k : ℕ} (w : Fin (k + 2) → ℝ) (j' : Fin k) :
    (∑ i : Fin (k + 2), if j'.succ.val ≤ i.val then w i else 0) =
      ∑ i' : Fin (k + 1), if j'.val ≤ i'.val then Fin.tail w i' else 0 := by
  rw [Fin.sum_univ_succ]
  have h0 : ¬ (j'.succ.val ≤ (0 : Fin (k + 2)).val) := by simp
  simp only [h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp [Fin.tail]

private lemma sum_mul_vecEntropyBits_div_eq_sum_qaryEntropyBase (m : ℕ) (w : Fin m → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) :
    (∑ i, w i) * vecEntropyBits (fun i ↦ w i / ∑ k, w k) =
      ∑ j : Fin (m - 1),
        (∑ i : Fin m, if j.val ≤ i.val then w i else 0) *
          Real.qaryEntropyBase 2
            (w ⟨j.val, by omega⟩ / ∑ i : Fin m, if j.val ≤ i.val then w i else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set S : ℝ := ∑ i : Fin (m + 1), w i
    set T : ℝ := ∑ i : Fin m, Fin.tail w i
    have hS_eq : S = w 0 + T := Fin.sum_univ_succ w
    have hT_nn : ∀ i : Fin m, 0 ≤ Fin.tail w i := fun i ↦ hw_nn i.succ
    have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ hT_nn i
    have hS_nonneg : 0 ≤ S := by linarith [hw_nn 0]
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · have hw0 : ∀ i : Fin (m + 1), w i = 0 := fun i ↦
        le_antisymm ((Finset.single_le_sum (fun k _ ↦ hw_nn k) (Finset.mem_univ i)).trans
          hS0.symm.le) (hw_nn i)
      have hS_val : S = 0 := hS0.symm
      change S * vecEntropyBits (fun i : Fin (m + 1) ↦ w i / S) = _
      rw [hS_val, zero_mul]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hinner : (∑ i : Fin (m + 1), if j.val ≤ i.val then w i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hw0 i]
      rw [hinner, zero_mul]
    · rcases eq_or_lt_of_le (hw_nn 0) with hw0_zero | hw0_pos
      · have hST : S = T := by linarith
        have hLHS : S * vecEntropyBits (fun i : Fin (m + 1) ↦ w i / S) =
            T * vecEntropyBits (fun i : Fin m ↦ Fin.tail w i / T) := by
          rw [vecEntropyBits_def, vecEntropyBits_def, Fin.sum_univ_succ, ← hw0_zero, zero_div,
            Real.negMulLog_zero, zero_add, hST]
          rfl
        change S * vecEntropyBits (fun i : Fin (m + 1) ↦ w i / S) = _
        rw [hLHS, ih (Fin.tail w) hT_nn]
        cases m with
        | zero => simp
        | succ k =>
          have h0_sum : (∑ i : Fin (k + 2), if (0 : Fin (k + 1)).val ≤ i.val then w i else 0) =
              S := sum_fin_zero_ge w
          have h0_val : w ⟨(0 : Fin (k + 1)).val, by omega⟩ = 0 := hw0_zero.symm
          have hRHS :
              (∑ j : Fin (k + 1),
                (∑ i : Fin (k + 2), if j.val ≤ i.val then w i else 0) *
                  Real.qaryEntropyBase 2
                    (w ⟨j.val, by omega⟩ /
                      ∑ i : Fin (k + 2), if j.val ≤ i.val then w i else 0)) =
                ∑ j' : Fin k,
                  (∑ i' : Fin (k + 1), if j'.val ≤ i'.val then Fin.tail w i' else 0) *
                    Real.qaryEntropyBase 2
                      (Fin.tail w ⟨j'.val, by omega⟩ /
                        ∑ i' : Fin (k + 1),
                          if j'.val ≤ i'.val then Fin.tail w i' else 0) := by
            rw [Fin.sum_univ_succ, h0_sum, h0_val, zero_div, qaryEntropyBase_two_zero, mul_zero,
              zero_add]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [sum_fin_succ_ge w j']
            rfl
          exact hRHS.symm
      · rcases eq_or_lt_of_le hT_nonneg with hT0 | hT_pos
        · have htail0 : ∀ i : Fin m, Fin.tail w i = 0 := fun i ↦
            le_antisymm ((Finset.single_le_sum (fun k _ ↦ hT_nn k) (Finset.mem_univ i)).trans
              hT0.symm.le) (hT_nn i)
          have hSw0 : S = w 0 := by linarith
          have hLHS : S * vecEntropyBits (fun i : Fin (m + 1) ↦ w i / S) = 0 := by
            rw [vecEntropyBits_def, Fin.sum_univ_succ, hSw0, div_self hw0_pos.ne',
              Real.negMulLog_one, zero_add]
            have hsum0 : (∑ i : Fin m, Real.negMulLog (Fin.tail w i / w 0)) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simp [htail0 i]
            change w 0 * ((∑ i : Fin m, Real.negMulLog (Fin.tail w i / w 0)) / Real.log 2) = 0
            rw [hsum0, zero_div, mul_zero]
          change S * vecEntropyBits (fun i : Fin (m + 1) ↦ w i / S) = _
          rw [hLHS]
          cases m with
          | zero => simp
          | succ k =>
            refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
            suffices h : ∀ j : Fin (k + 1),
                (∑ i : Fin (k + 2), if j.val ≤ i.val then w i else 0) *
                  Real.qaryEntropyBase 2
                    (w ⟨j.val, by omega⟩ /
                      ∑ i : Fin (k + 2), if j.val ≤ i.val then w i else 0) = 0 from h j
            rw [Fin.forall_fin_succ]
            refine ⟨?_, fun j' ↦ ?_⟩
            · rw [sum_fin_zero_ge w]
              change S * Real.qaryEntropyBase 2 (w 0 / S) = 0
              rw [hSw0, div_self hw0_pos.ne', qaryEntropyBase_two_one, mul_zero]
            · rw [sum_fin_succ_ge w j']
              have hinner0 :
                  (∑ i' : Fin (k + 1), if j'.val ≤ i'.val then Fin.tail w i' else 0) = 0 :=
                Finset.sum_eq_zero fun i' _ ↦ by simp [htail0 i']
              rw [hinner0, zero_mul]
        · cases m with
          | zero => simp [T] at hT_pos
          | succ k =>
            let p : ℝ := w 0 / S
            let q : Fin (k + 1) → ℝ := fun i ↦ Fin.tail w i / S
            have hp : 0 < p := div_pos hw0_pos hS_pos
            have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (hT_nn i) hS_pos.le
            have hq_sum_eq : ∑ i, q i = T / S := by
              simp only [q, ← Finset.sum_div, T]
            have hq_sum : 0 < ∑ i, q i := by
              rw [hq_sum_eq]
              exact div_pos hT_pos hS_pos
            have hpq : p + ∑ i, q i = 1 := by
              rw [hq_sum_eq]
              dsimp [p]
              field_simp [hS_pos.ne']
              linarith
            have hgrp := vecEntropyBits_grouping_singleton_left p q hp hq_nn hq_sum hpq
            have hvec_eq : vecEntropyBits (fun i : Fin (k + 2) ↦ w i / S) =
                vecEntropyBits (Sum.elim (fun _ : Unit ↦ p) q) := by
              simp only [vecEntropyBits_def, Fin.sum_univ_succ, Fintype.sum_sum_type,
                Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, p, q]
              rfl
            have htail_div : (fun i : Fin (k + 1) ↦ q i / ∑ y, q y) =
                (fun i ↦ Fin.tail w i / T) := by
              funext i
              rw [hq_sum_eq]
              dsimp [q]
              field_simp [hS_pos.ne']
            have hLHS : S * vecEntropyBits (fun i : Fin (k + 2) ↦ w i / S) =
                S * Real.qaryEntropyBase 2 (w 0 / S) +
                  T * vecEntropyBits (fun i ↦ Fin.tail w i / T) := by
              rw [hvec_eq, hgrp, mul_add, htail_div, hq_sum_eq, ← mul_assoc,
                mul_div_cancel₀ _ hS_pos.ne']
            have h0_sum : (∑ i : Fin (k + 2), if (0 : Fin (k + 1)).val ≤ i.val then w i else 0) =
                S := sum_fin_zero_ge w
            have hRHS :
                (∑ j : Fin (k + 1),
                  (∑ i : Fin (k + 2), if j.val ≤ i.val then w i else 0) *
                    Real.qaryEntropyBase 2
                      (w ⟨j.val, by omega⟩ /
                        ∑ i : Fin (k + 2), if j.val ≤ i.val then w i else 0)) =
                  S * Real.qaryEntropyBase 2 (w 0 / S) +
                    ∑ j' : Fin k,
                      (∑ i' : Fin (k + 1), if j'.val ≤ i'.val then Fin.tail w i' else 0) *
                        Real.qaryEntropyBase 2
                          (Fin.tail w ⟨j'.val, by omega⟩ /
                            ∑ i' : Fin (k + 1),
                              if j'.val ≤ i'.val then Fin.tail w i' else 0) := by
              rw [Fin.sum_univ_succ, h0_sum]
              congr 1
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [sum_fin_succ_ge w j']
              rfl
            change S * vecEntropyBits (fun i : Fin (k + 2) ↦ w i / S) = _
            rw [hLHS, ih (Fin.tail w) hT_nn]
            exact hRHS.symm

/-- Sequential binary-entropy peeling of a finite probability vector `w : Fin m → ℝ` into
`m - 1` binary entropies weighted by the partial tail sums $\sum_{i \ge j} w_i$. -/
theorem vecEntropyBits_eq_sum_qaryEntropyBase (m : ℕ) (w : Fin m → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) :
    vecEntropyBits w =
      ∑ j : Fin (m - 1),
        (∑ i : Fin m, if j.val ≤ i.val then w i else 0) *
          Real.qaryEntropyBase 2
            (w ⟨j.val, by omega⟩ / ∑ i : Fin m, if j.val ≤ i.val then w i else 0) := by
  have h := sum_mul_vecEntropyBits_div_eq_sum_qaryEntropyBase m w hw_nn
  simpa [hw_sum] using h

/-- Telescoping expansion of $\log_2 m$ for any positive natural number $m \ge 1$ as a weighted
sum of binary entropies $H_2(1 / (j + 1))$. -/
theorem logb_two_nat_eq_sum_qaryEntropyBase {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 m =
      ∑ j ∈ Finset.Ico 1 m,
        ((j + 1 : ℕ) : ℝ) / (m : ℝ) * Real.qaryEntropyBase 2 (1 / ((j + 1 : ℕ) : ℝ)) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hterm : ∀ j : ℕ, 1 ≤ j →
      ((j + 1 : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / ((j + 1 : ℕ) : ℝ)) =
        ((j + 1 : ℕ) : ℝ) * Real.logb 2 ((j + 1 : ℕ) : ℝ) -
          (j : ℝ) * Real.logb 2 (j : ℝ) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hsub : (1 : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = (j : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hj1_pos.ne']
      ring
    rw [qaryEntropyBase_two_eq, hsub]
    simp only [Real.negMulLog_def]
    rw [one_div, Real.log_inv, Real.log_div hj_pos.ne' hj1_pos.ne', Real.logb, Real.logb]
    push_cast
    field_simp [hj1_pos.ne', hlog2]
    ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (∑ j ∈ Finset.Ico 1 m,
      ((j + 1 : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / ((j + 1 : ℕ) : ℝ))) =
      (m : ℝ) * Real.logb 2 (m : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_Ico.mp hj).1]
    have htel := Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) * Real.logb 2 (k : ℝ)) (m := 1) (n := m) hm
    simpa using htel
  calc
    Real.logb 2 m = ((m : ℝ) * Real.logb 2 (m : ℝ)) / (m : ℝ) := by
        rw [mul_div_cancel_left₀ _ hm_ne]
    _ = (∑ j ∈ Finset.Ico 1 m,
          ((j + 1 : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / ((j + 1 : ℕ) : ℝ))) / (m : ℝ) := by
        rw [hsum]
    _ = ∑ j ∈ Finset.Ico 1 m,
          ((j + 1 : ℕ) : ℝ) / (m : ℝ) * Real.qaryEntropyBase 2 (1 / ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

private lemma mul_choose_neg_div_logb_eq {m t c : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (htc : m * t ≤ c) :
    c * (m * (-(t / c) * Real.logb 2 (t / c))) =
      c * (-(m * t / c) * Real.logb 2 (m * t / c)) + m * t * Real.logb 2 m := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hc_pos : 0 < c := lt_of_lt_of_le (mul_pos hm ht_pos) htc
    have hmul_div : m * t / c = m * (t / c) := by ring
    rw [hmul_div, Real.logb_mul hm.ne' (div_pos ht_pos hc_pos).ne']
    field_simp [hc_pos.ne']
    ring

/-- General $n$-block grouped identity: for $n$ independent uses of a binary symmetric channel
with $p \in [0, 1]$ and $q = 1 - p$, $n H_2(p)$ decomposes into $H_2(u_n(p))$ plus the
$u_n(p)$- and $v_n(p)$-weighted entropies of the even- and odd-weight probability vectors
and the binomial multiplicity sum $\sum_{k=0}^n \binom{n}{k} p^{n-k} q^k \log_2 \binom{n}{k}$. -/
theorem bsc_general_block_grouped_identity (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let u := bscEvenErrorProb n p
    let v := bscOddErrorProb n p
    (n : ℝ) * Real.qaryEntropyBase 2 p =
      Real.qaryEntropyBase 2 u +
        u * vecEntropyBits (fun k : Fin (n + 1) ↦
          if Even k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / u else 0) +
        v * vecEntropyBits (fun k : Fin (n + 1) ↦
          if Odd k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / v else 0) +
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * p ^ (n - k) * q ^ k * Real.logb 2 (n.choose k : ℝ) := by
  intro q u v
  obtain ⟨hid1, hid2⟩ := bsc_general_block_parity_identity n p hp0 hp1
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have heven_vec :
      vecEntropyBits (fun k : Fin (n + 1) ↦
        if Even k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / u else 0) =
      ∑ k ∈ Finset.range (n + 1),
        if Even k then
          -((n.choose k : ℝ) * p ^ (n - k) * q ^ k / u) *
            Real.logb 2 ((n.choose k : ℝ) * p ^ (n - k) * q ^ k / u)
        else 0 := by
    rw [vecEntropyBits_eq_sum_neg_mul_logb, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      -(if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / u else 0) *
        Real.logb 2 (if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / u else 0))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Even k <;> simp [hk]
  have hodd_vec :
      vecEntropyBits (fun k : Fin (n + 1) ↦
        if Odd k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / v else 0) =
      ∑ k ∈ Finset.range (n + 1),
        if Odd k then
          -((n.choose k : ℝ) * p ^ (n - k) * q ^ k / v) *
            Real.logb 2 ((n.choose k : ℝ) * p ^ (n - k) * q ^ k / v)
        else 0 := by
    rw [vecEntropyBits_eq_sum_neg_mul_logb, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      -(if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / v else 0) *
        Real.logb 2 (if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / v else 0))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Odd k <;> simp [hk]
  have heven_sum :
      u * (∑ k ∈ Finset.range (n + 1), if Even k then
        (n.choose k : ℝ) *
          (-(p ^ (n - k) * (1 - p) ^ k / u) *
            Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / u)) else 0) =
      u * vecEntropyBits (fun k : Fin (n + 1) ↦
        if Even k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / u else 0) +
        ∑ k ∈ Finset.range (n + 1),
          if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k * Real.logb 2 (n.choose k : ℝ)
          else 0 := by
    rw [heven_vec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte]
      have hm_pos : (0 : ℝ) < (n.choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)))
      have ht_nn : 0 ≤ p ^ (n - k) * q ^ k := by positivity
      have hle : (n.choose k : ℝ) * (p ^ (n - k) * q ^ k) ≤ u := by
        have hu_eq : u = ∑ j ∈ Finset.range (n + 1),
            if Even j then (n.choose j : ℝ) * p ^ (n - j) * q ^ j else 0 := bscEvenErrorProb_def n p
        rw [hu_eq]
        have hterm_le := Finset.single_le_sum (f := fun j ↦
          if Even j then (n.choose j : ℝ) * p ^ (n - j) * q ^ j else 0)
          (fun j _ ↦ by
            by_cases hj : Even j
            · simp only [hj, ↓reduceIte]; positivity
            · simp only [hj, ↓reduceIte, le_refl]) hk_mem
        simpa [hk, mul_assoc] using hterm_le
      have hpt := mul_choose_neg_div_logb_eq hm_pos ht_nn hle
      simpa [q, mul_assoc] using hpt
    · simp [hk]
  have hodd_sum :
      v * (∑ k ∈ Finset.range (n + 1), if Odd k then
        (n.choose k : ℝ) *
          (-(p ^ (n - k) * (1 - p) ^ k / v) *
            Real.logb 2 (p ^ (n - k) * (1 - p) ^ k / v)) else 0) =
      v * vecEntropyBits (fun k : Fin (n + 1) ↦
        if Odd k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / v else 0) +
        ∑ k ∈ Finset.range (n + 1),
          if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k * Real.logb 2 (n.choose k : ℝ)
          else 0 := by
    rw [hodd_vec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    by_cases hk : Odd k
    · simp only [hk, ↓reduceIte]
      have hm_pos : (0 : ℝ) < (n.choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)))
      have ht_nn : 0 ≤ p ^ (n - k) * q ^ k := by positivity
      have hle : (n.choose k : ℝ) * (p ^ (n - k) * q ^ k) ≤ v := by
        have hv_eq : v = ∑ j ∈ Finset.range (n + 1),
            if Odd j then (n.choose j : ℝ) * p ^ (n - j) * q ^ j else 0 := bscOddErrorProb_def n p
        rw [hv_eq]
        have hterm_le := Finset.single_le_sum (f := fun j ↦
          if Odd j then (n.choose j : ℝ) * p ^ (n - j) * q ^ j else 0)
          (fun j _ ↦ by
            by_cases hj : Odd j
            · simp only [hj, ↓reduceIte]; positivity
            · simp only [hj, ↓reduceIte, le_refl]) hk_mem
        simpa [hk, mul_assoc] using hterm_le
      have hpt := mul_choose_neg_div_logb_eq hm_pos ht_nn hle
      simpa [q, mul_assoc] using hpt
    · simp [hk]
  have hlog_split :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * p ^ (n - k) * q ^ k * Real.logb 2 (n.choose k : ℝ)) =
      (∑ k ∈ Finset.range (n + 1),
        if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k * Real.logb 2 (n.choose k : ℝ)
        else 0) +
      (∑ k ∈ Finset.range (n + 1),
        if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k * Real.logb 2 (n.choose k : ℝ)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.even_or_odd k with he | ho
    · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
      simp [he, hno]
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
      simp [hne, ho]
  linarith

private lemma sum_range_even_eq (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), if Even k then f k else 0) =
      ∑ i : Fin (n / 2 + 1), f (2 * i.val) := by
  have hfin : ∀ {a b : ℕ} (h : a = b) (g : ℕ → ℝ),
      (∑ i : Fin a, g i.val) = ∑ i : Fin b, g i.val := by
    rintro a _ rfl g; rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      have hno : ¬ Even (m + m + 1) := by
        rw [Nat.not_even_iff_odd]
        exact ⟨m, by omega⟩
      simp only [hno, ↓reduceIte, add_zero]
      have hdim : (m + m) / 2 + 1 = (m + m + 1) / 2 + 1 := by omega
      exact hfin hdim (fun x ↦ f (2 * x))
    · subst hm
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp only [hev, ↓reduceIte]
      have hdim1 : (2 * m + 1 + 1) / 2 + 1 = (m + 1) + 1 := by omega
      have hdim2 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
      conv_rhs => rw [hfin hdim1 (fun x ↦ f (2 * x)), Fin.sum_univ_castSucc]
      rw [hfin hdim2 (fun x ↦ f (2 * x))]
      simp only [Fin.val_castSucc, Fin.val_last, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma sum_range_odd_eq (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), if Odd k then f k else 0) =
      ∑ i : Fin ((n + 1) / 2), f (2 * i.val + 1) := by
  have hfin : ∀ {a b : ℕ} (h : a = b) (g : ℕ → ℝ),
      (∑ i : Fin a, g i.val) = ∑ i : Fin b, g i.val := by
    rintro a _ rfl g; rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      have hod : Odd (m + m + 1) := ⟨m, by omega⟩
      simp only [hod, ↓reduceIte]
      have hdim1 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      have hdim2 : (m + m + 1) / 2 = m := by omega
      conv_rhs => rw [hfin hdim1 (fun x ↦ f (2 * x + 1)), Fin.sum_univ_castSucc]
      conv_lhs => rw [hfin hdim2 (fun x ↦ f (2 * x + 1))]
      simp only [Fin.val_castSucc, Fin.val_last, show m + m + 1 = 2 * m + 1 by omega]
    · subst hm
      have hno : ¬ Odd (2 * m + 1 + 1) := by
        rw [Nat.not_odd_iff_even]
        exact ⟨m + 1, by omega⟩
      simp only [hno, ↓reduceIte, add_zero]
      have hdim : (2 * m + 1 + 1) / 2 = (2 * m + 1 + 1 + 1) / 2 := by omega
      exact hfin hdim (fun x ↦ f (2 * x + 1))

/-- General $n$-block binary-entropy decomposition for any $n \ge 2$ and $p \in [0, 1]$ with
$q = 1 - p$: expresses $n H_2(p)$ explicitly as a nonnegative linear combination of binary
entropies $H_2(\cdot)$ obtained by peeling the even-weight and odd-weight vectors together with
the telescoping binary-entropy expansion of $\log_2 \binom{n}{k}$, and establishes that the sum
of the even-peel and odd-peel contraction weights is at most $n / 2$. -/
theorem bsc_general_block_binary_entropy_decomp (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let u := bscEvenErrorProb n p
    let evenWeight : Fin (n / 2) → ℝ := fun j ↦
      ∑ i : Fin (n / 2 + 1), if j.val ≤ i.val then
        (n.choose (2 * i.val) : ℝ) * p ^ (n - 2 * i.val) * q ^ (2 * i.val) else 0
    let oddWeight : Fin ((n + 1) / 2 - 1) → ℝ := fun j ↦
      ∑ i : Fin ((n + 1) / 2), if j.val ≤ i.val then
        (n.choose (2 * i.val + 1) : ℝ) * p ^ (n - (2 * i.val + 1)) * q ^ (2 * i.val + 1) else 0
    (n : ℝ) * Real.qaryEntropyBase 2 p =
      Real.qaryEntropyBase 2 u +
        (∑ j : Fin (n / 2), evenWeight j *
          Real.qaryEntropyBase 2
            ((n.choose (2 * j.val) : ℝ) * p ^ (n - 2 * j.val) * q ^ (2 * j.val) /
              evenWeight j)) +
        (∑ j : Fin ((n + 1) / 2 - 1), oddWeight j *
          Real.qaryEntropyBase 2
            ((n.choose (2 * j.val + 1) : ℝ) * p ^ (n - (2 * j.val + 1)) *
              q ^ (2 * j.val + 1) / oddWeight j)) +
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.Ico 1 (n.choose k),
            ((m + 1 : ℕ) : ℝ) * p ^ (n - k) * q ^ k *
              Real.qaryEntropyBase 2 (1 / ((m + 1 : ℕ) : ℝ)) ∧
    (∑ j : Fin (n / 2), evenWeight j) + (∑ j : Fin ((n + 1) / 2 - 1), oddWeight j) ≤
      (n : ℝ) / 2 := by
  intro q u evenWeight oddWeight
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  set v : ℝ := bscOddErrorProb n p
  let wEven : Fin (n / 2 + 1) → ℝ := fun i ↦
    (n.choose (2 * i.val) : ℝ) * p ^ (n - 2 * i.val) * q ^ (2 * i.val)
  let wOdd : Fin ((n + 1) / 2) → ℝ := fun i ↦
    (n.choose (2 * i.val + 1) : ℝ) * p ^ (n - (2 * i.val + 1)) * q ^ (2 * i.val + 1)
  have hwEven_nn : ∀ i, 0 ≤ wEven i := fun i ↦ by positivity
  have hwOdd_nn : ∀ i, 0 ≤ wOdd i := fun i ↦ by positivity
  have hwEven_sum : ∑ i, wEven i = u := by
    dsimp only [u]
    rw [bscEvenErrorProb_def]
    exact (sum_range_even_eq n fun k ↦ (n.choose k : ℝ) * p ^ (n - k) * q ^ k).symm
  have hwOdd_sum : ∑ i, wOdd i = v := by
    dsimp only [v]
    rw [bscOddErrorProb_def]
    exact (sum_range_odd_eq n fun k ↦ (n.choose k : ℝ) * p ^ (n - k) * q ^ k).symm
  have heven_peel :
      u * vecEntropyBits (fun k : Fin (n + 1) ↦
        if Even k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / u else 0) =
      ∑ j : Fin (n / 2), evenWeight j *
        Real.qaryEntropyBase 2
          ((n.choose (2 * j.val) : ℝ) * p ^ (n - 2 * j.val) * q ^ (2 * j.val) /
            evenWeight j) := by
    have hvec :
        vecEntropyBits (fun k : Fin (n + 1) ↦
          if Even k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / u else 0) =
        vecEntropyBits (fun i : Fin (n / 2 + 1) ↦ wEven i / u) := by
      rw [vecEntropyBits_eq_sum_neg_mul_logb, vecEntropyBits_eq_sum_neg_mul_logb,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          -(if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / u else 0) *
            Real.logb 2 (if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / u else 0))]
      have h1 : (∑ k ∈ Finset.range (n + 1),
          -(if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / u else 0) *
            Real.logb 2
              (if Even k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / u else 0)) =
          ∑ k ∈ Finset.range (n + 1),
            if Even k then
              -((n.choose k : ℝ) * p ^ (n - k) * q ^ k / u) *
                Real.logb 2 ((n.choose k : ℝ) * p ^ (n - k) * q ^ k / u)
            else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : Even k <;> simp [hk]
      rw [h1, sum_range_even_eq]
    rw [hvec, ← hwEven_sum]
    exact sum_mul_vecEntropyBits_div_eq_sum_qaryEntropyBase (n / 2 + 1) wEven hwEven_nn
  have hodd_peel :
      v * vecEntropyBits (fun k : Fin (n + 1) ↦
        if Odd k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / v else 0) =
      ∑ j : Fin ((n + 1) / 2 - 1), oddWeight j *
        Real.qaryEntropyBase 2
          ((n.choose (2 * j.val + 1) : ℝ) * p ^ (n - (2 * j.val + 1)) *
            q ^ (2 * j.val + 1) / oddWeight j) := by
    have hvec :
        vecEntropyBits (fun k : Fin (n + 1) ↦
          if Odd k.val then (n.choose k.val : ℝ) * p ^ (n - k.val) * q ^ k.val / v else 0) =
        vecEntropyBits (fun i : Fin ((n + 1) / 2) ↦ wOdd i / v) := by
      rw [vecEntropyBits_eq_sum_neg_mul_logb, vecEntropyBits_eq_sum_neg_mul_logb,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          -(if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / v else 0) *
            Real.logb 2 (if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / v else 0))]
      have h1 : (∑ k ∈ Finset.range (n + 1),
          -(if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / v else 0) *
            Real.logb 2
              (if Odd k then (n.choose k : ℝ) * p ^ (n - k) * q ^ k / v else 0)) =
          ∑ k ∈ Finset.range (n + 1),
            if Odd k then
              -((n.choose k : ℝ) * p ^ (n - k) * q ^ k / v) *
                Real.logb 2 ((n.choose k : ℝ) * p ^ (n - k) * q ^ k / v)
            else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : Odd k <;> simp [hk]
      rw [h1, sum_range_odd_eq]
    rw [hvec, ← hwOdd_sum]
    exact sum_mul_vecEntropyBits_div_eq_sum_qaryEntropyBase ((n + 1) / 2) wOdd hwOdd_nn
  have hlog_expand :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * p ^ (n - k) * q ^ k * Real.logb 2 (n.choose k : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.Ico 1 (n.choose k),
          ((m + 1 : ℕ) : ℝ) * p ^ (n - k) * q ^ k *
            Real.qaryEntropyBase 2 (1 / ((m + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hck_pos : 1 ≤ n.choose k := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hck_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [logb_two_nat_eq_sum_qaryEntropyBase hck_pos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hck_ne]
  refine ⟨?_, ?_⟩
  · have hgrp := bsc_general_block_grouped_identity n p hp0 hp1
    dsimp only at hgrp
    rw [hgrp, heven_peel, hodd_peel, hlog_expand]
  · have heven_le : ∀ j : Fin (n / 2), evenWeight j ≤ u := fun j ↦ by
      rw [← hwEven_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hwEven_nn i
    have hodd_le : ∀ j : Fin ((n + 1) / 2 - 1), oddWeight j ≤ v := fun j ↦ by
      rw [← hwOdd_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hwOdd_nn i
    have heven_sum_le : (∑ j : Fin (n / 2), evenWeight j) ≤ ((n / 2 : ℕ) : ℝ) * u := by
      calc
        (∑ j : Fin (n / 2), evenWeight j) ≤ ∑ _j : Fin (n / 2), u :=
          Finset.sum_le_sum fun j _ ↦ heven_le j
        _ = ((n / 2 : ℕ) : ℝ) * u := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hodd_sum_le :
        (∑ j : Fin ((n + 1) / 2 - 1), oddWeight j) ≤ (((n + 1) / 2 - 1 : ℕ) : ℝ) * v := by
      calc
        (∑ j : Fin ((n + 1) / 2 - 1), oddWeight j) ≤ ∑ _j : Fin ((n + 1) / 2 - 1), v :=
          Finset.sum_le_sum fun j _ ↦ hodd_le j
        _ = (((n + 1) / 2 - 1 : ℕ) : ℝ) * v := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hv_nn : 0 ≤ v := by
      rw [← hwOdd_sum]
      exact Finset.sum_nonneg fun i _ ↦ hwOdd_nn i
    have h1 : 1 ≤ (n + 1) / 2 :=
      Nat.div_pos (Nat.succ_le_succ (Nat.le_trans (by norm_num) hn)) (by norm_num)
    have hidx_le : ((n + 1) / 2 - 1 : ℕ) ≤ n / 2 := by omega
    have hodd_half : (((n + 1) / 2 - 1 : ℕ) : ℝ) * v ≤ ((n / 2 : ℕ) : ℝ) * v :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hidx_le) hv_nn
    have huv : u + v = 1 := bscEvenErrorProb_add_bscOddErrorProb n p
    have hmul_uv : ((n / 2 : ℕ) : ℝ) * u + ((n / 2 : ℕ) : ℝ) * v = ((n / 2 : ℕ) : ℝ) := by
      rw [← mul_add, huv, mul_one]
    have hhalf_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
      have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    linarith

end GeneralBlockIdentity

end Papers.arxiv_2102_12692

end
