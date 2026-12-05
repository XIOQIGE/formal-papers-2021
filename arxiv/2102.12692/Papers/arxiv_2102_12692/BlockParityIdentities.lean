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

public import Papers.arxiv_2102_12692.BinarySymmetricChannel

import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
import Mathlib.Data.Finset.Powerset
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Parity, Deterministic Conditioning, and Size-Two Block Identity

Modulo-2 parity of binary vectors, Lemma `\label{lemma:HZXY}` ($H(\mathbf{Z} \mid \mathbf{X},
\mathbf{Y}) = 0$), joint probability helpers for homogeneous and inhomogeneous product binary
symmetric channels, and the block-size 2 identity (`\label{equation:FirstNewIdentity}` and
capacity form `\label{equationFirstNewIdentitySize2Blks}`) of Section 4 in `BruenNewIdentities.tex`
(`arXiv:2102.12692v1`).

## Main declarations

- `Papers.«arxiv-2102.12692».boolVecParity`,
  `Papers.«arxiv-2102.12692».condEntropyRVBits_boolVecParity_eq_zero` (`\label{lemma:HZXY}`).
- `Papers.«arxiv-2102.12692».inhomogBsc_parity_addition_formula`,
  `Papers.«arxiv-2102.12692».bsc_parity_entropy_decomp`.
- `Papers.«arxiv-2102.12692».bsc2_parity_agreement_prob`,
  `Papers.«arxiv-2102.12692».bsc2_condEntropy_parity_given_output`,
  `Papers.«arxiv-2102.12692».bsc2_condEntropy_input_given_output_parity`.
- `Papers.«arxiv-2102.12692».first_new_identity`,
  `Papers.«arxiv-2102.12692».first_new_identity_real`,
  `Papers.«arxiv-2102.12692».first_new_identity_capacity`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`):
- Section 4, Lemma `\label{lemma:HZXY}` (lines 473–493, 571–576): `boolVecParity`,
  `condEntropyRVBits_boolVecParity_eq_zero`.
- Section 4, Blocks of Size Two & `\label{equation:FirstNewIdentity}` (lines 495–565):
  `bsc2_parity_agreement_prob`, `bsc2_condEntropy_parity_given_output`,
  `bsc2_condEntropy_input_given_output_parity`, `first_new_identity`, `first_new_identity_real`.
- Section 4, Capacity form `\label{equationFirstNewIdentitySize2Blks}` (lines 643–652):
  `first_new_identity_capacity`.
- Section 5, General $n$-variable parity identity (lines 707–710):
  `inhomogBsc_parity_addition_formula`.

## Formalization notes

None in Section 4 or the Section 5 addition-formula mechanism.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

private lemma log_two_pos_bp : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) = ∑ x₀ : Bool, ∑ x₁ : Bool, f ![x₀, x₁] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun q ↦ ![q.1, q.2], invFun := fun w ↦ (w 0, w 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl,
      right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

section BinaryParity

/-- Modulo-$2$ parity $\sum_{i=0}^{n-1} x_i \pmod 2$ of a binary vector `x : Fin n → Bool`,
returning `true` iff an odd number of coordinates equal `true`. -/
@[expose] def boolVecParity {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n ↦ x i = true).card % 2 = 1)

/-- Definitional unfolding of `boolVecParity`. -/
lemma boolVecParity_def {n : ℕ} (x : Fin n → Bool) :
    boolVecParity x =
      decide ((Finset.univ.filter fun i : Fin n ↦ x i = true).card % 2 = 1) := rfl

/-- Parity of the empty binary vector is `false`. -/
@[simp]
theorem boolVecParity_zero (x : Fin 0 → Bool) : boolVecParity x = false := by
  simp [boolVecParity_def]

/-- Parity of a length-$2$ binary vector is `x 0 != x 1`. -/
@[simp]
theorem boolVecParity_two (x : Fin 2 → Bool) : boolVecParity x = (x 0 != x 1) := by
  cases h0 : x 0 <;> cases h1 : x 1
  · have hf : (Finset.univ.filter fun i : Fin 2 ↦ x i = true) = ∅ := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 2 ↦ x i = true) = {1} := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 2 ↦ x i = true) = {0} := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 2 ↦ x i = true) = {0, 1} := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [boolVecParity_def, hf]

/-- Parity of a length-$3$ binary vector is `(x 0 != x 1) != x 2`. -/
@[simp]
theorem boolVecParity_three (x : Fin 3 → Bool) : boolVecParity x = ((x 0 != x 1) != x 2) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = ∅ := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {2} := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {1} := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {1, 2} := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {0} := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {0, 2} := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {0, 1} := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]
  · have hf : (Finset.univ.filter fun i : Fin 3 ↦ x i = true) = {0, 1, 2} := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [boolVecParity_def, hf]

private lemma boolVecParity_cons {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    boolVecParity (Fin.cons b y) = (b != boolVecParity y) := by
  let S := Finset.univ.filter fun j : Fin n ↦ y j = true
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  cases b
  · have hf : (Finset.univ.filter fun i : Fin (n + 1) ↦
        (Fin.cons false y : Fin (n + 1) → Bool) i = true) = S.map emb := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [S, emb]
    simp [boolVecParity_def, hf, S]
  · have h0 : (0 : Fin (n + 1)) ∉ S.map emb := by simp [emb]
    have hf : (Finset.univ.filter fun i : Fin (n + 1) ↦
        (Fin.cons true y : Fin (n + 1) → Bool) i = true) = insert 0 (S.map emb) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [S, emb]
    rw [boolVecParity_def, hf, Finset.card_insert_of_notMem h0, Finset.card_map, boolVecParity_def]
    change decide ((S.card + 1) % 2 = 1) = (true != decide (S.card % 2 = 1))
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;> simp [h, Nat.add_mod]

private lemma boolVecParity_xor {n : ℕ} (x y : Fin n → Bool) :
    boolVecParity (fun i ↦ x i != y i) = (boolVecParity x != boolVecParity y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    have hxy : (fun i : Fin (n + 1) ↦ x i != y i) =
        Fin.cons (x 0 != y 0) (fun j : Fin n ↦ Fin.tail x j != Fin.tail y j) := by
      funext i
      refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
    rw [hxy, boolVecParity_cons, ih]
    conv_rhs => rw [hx, hy]
    rw [boolVecParity_cons, boolVecParity_cons]
    cases x 0 <;> cases y 0 <;> cases boolVecParity (Fin.tail x) <;>
      cases boolVecParity (Fin.tail y) <;> rfl

/-- Set of coordinates where two binary vectors `x` and `y` differ. -/
@[expose] def hammingDiffSet {n : ℕ} (x y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ x i ≠ y i

/-- Definitional unfolding of `hammingDiffSet`. -/
lemma hammingDiffSet_def {n : ℕ} (x y : Fin n → Bool) :
    hammingDiffSet x y = Finset.univ.filter fun i : Fin n ↦ x i ≠ y i := rfl

/-- Two binary vectors have equal parity iff they differ at an even number of coordinates. -/
theorem boolVecParity_eq_iff_even_hammingDiff {n : ℕ} (x y : Fin n → Bool) :
    boolVecParity x = boolVecParity y ↔ Even (hammingDiffSet x y).card := by
  have hf : (Finset.univ.filter fun i : Fin n ↦ (x i != y i) = true) = hammingDiffSet x y := by
    ext i
    simp only [hammingDiffSet_def, Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne]
  have hxor := boolVecParity_xor x y
  rw [boolVecParity_def, hf] at hxor
  rw [Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one (hammingDiffSet x y).card with h | h
  · have hfalse : decide ((hammingDiffSet x y).card % 2 = 1) = false := by simp [h]
    rw [hfalse] at hxor
    have hiff : boolVecParity x = boolVecParity y := by
      cases hx : boolVecParity x <;> cases hy : boolVecParity y <;>
        simp [hx, hy] at hxor ⊢
    exact ⟨fun _ ↦ h, fun _ ↦ hiff⟩
  · have htrue : decide ((hammingDiffSet x y).card % 2 = 1) = true := by simp [h]
    rw [htrue] at hxor
    have hne : boolVecParity x ≠ boolVecParity y := by
      cases hx : boolVecParity x <;> cases hy : boolVecParity y <;>
        simp [hx, hy] at hxor ⊢
    exact ⟨fun eq ↦ False.elim (hne eq), fun h0 ↦ by omega⟩

/-- Two binary vectors have opposite parity iff they differ at an odd number of coordinates. -/
theorem boolVecParity_ne_iff_odd_hammingDiff {n : ℕ} (x y : Fin n → Bool) :
    boolVecParity x ≠ boolVecParity y ↔ Odd (hammingDiffSet x y).card := by
  rw [ne_eq, boolVecParity_eq_iff_even_hammingDiff, Nat.not_even_iff_odd]

private def hammingDiffEquiv {n : ℕ} (y : Fin n → Bool) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := hammingDiffSet x y
  invFun S i := if i ∈ S then !y i else y i
  left_inv x := by
    funext i
    simp only [hammingDiffSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hxi : x i <;> cases hyi : y i <;> simp
  right_inv S := by
    ext i
    simp only [hammingDiffSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S <;> cases hyi : y i <;> simp [hi]

/-- Number of binary vectors at Hamming distance `k` from `y : Fin n → Bool` is `n.choose k`. -/
theorem card_filter_hammingDiff_eq {n : ℕ} (y : Fin n → Bool) (k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool ↦
      (hammingDiffSet x y).card = k).card = n.choose k := by
  have heq : (Finset.univ.filter fun x : Fin n → Bool ↦ (hammingDiffSet x y).card = k) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).map
        (hammingDiffEquiv y).symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_powersetCard, Equiv.coe_toEmbedding]
    refine ⟨fun h ↦ ⟨hammingDiffEquiv y x, ⟨Finset.subset_univ _, h⟩,
      (hammingDiffEquiv y).symm_apply_apply x⟩, ?_⟩
    rintro ⟨S, ⟨_, hS⟩, rfl⟩
    change (hammingDiffEquiv y ((hammingDiffEquiv y).symm S)).card = k
    rwa [(hammingDiffEquiv y).apply_symm_apply]
  rw [heq, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Upper bound `(hammingDiffSet x y).card ≤ n`. -/
theorem hammingDiff_card_le {n : ℕ} (x y : Fin n → Bool) :
    (hammingDiffSet x y).card ≤ n := by
  calc (hammingDiffSet x y).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = n := Fintype.card_fin n

/-- Lemma `\label{lemma:HZXY}` (`BruenNewIdentities.tex` lines 478–493, 575–576): since the
parity $\mathbf{Z} = \sum_{i=0}^{n-1} X_i \pmod 2$ is a deterministic function of
$(\mathbf{X}, \mathbf{Y})$, $H(\mathbf{Z} \mid \mathbf{X}, \mathbf{Y}) = 0$. -/
theorem condEntropyRVBits_boolVecParity_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X Y : Ω → (Fin n → Bool)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyRVBits (fun ω ↦ boolVecParity (X ω)) (fun ω ↦ (X ω, Y ω)) P = 0 := by
  have heq : (fun ω ↦ boolVecParity (X ω)) =
      (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity p.1) ∘
        fun ω ↦ (X ω, Y ω) := rfl
  rw [heq]
  exact condEntropyRVBits_comp_self Measurable.of_discrete (hX.prodMk hY)

end BinaryParity

section JointMeasureHelpers

/-- Pointwise probability of `(x, y)` under `inhomogBscJointPMF p hp`. -/
lemma inhomogBsc_real_singleton {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x y : Fin n → Bool) :
    (inhomogBscJointPMF p hp).toMeasure.real {(x, y)} =
      (1 / 2 : ℝ) ^ n * ∏ i : Fin n, (if y i = x i then p i else 1 - p i) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    inhomogBscJointPMF_def, channelJointPMF_apply, ENNReal.toReal_mul,
    PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
    inhomogBscExtend_def, productChannel_apply, ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ toReal_bscChannel_apply (p i) (hp i).1 (hp i).2 (x i) (y i)

/-- Measure of any subset `S` under `(inhomogBscJointPMF p hp).toMeasure.real`. -/
lemma inhomogBsc_real_set {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (S : Set ((Fin n → Bool) × (Fin n → Bool))) :
    (inhomogBscJointPMF p hp).toMeasure.real S =
      ∑ ω : (Fin n → Bool) × (Fin n → Bool),
        by classical exact if ω ∈ S then
          (1 / 2 : ℝ) ^ n * ∏ i : Fin n, (if ω.2 i = ω.1 i then p i else 1 - p i)
        else 0 := by
  classical
  let J := inhomogBscJointPMF p hp
  have hS : S = ((Finset.univ.filter (· ∈ S) : Finset _) : Set _) := by ext ω; simp
  conv_lhs => rw [hS]
  rw [Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top J.toMeasure _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ S
  · simp only [hω, ↓reduceIte]
    exact inhomogBsc_real_singleton p hp ω.1 ω.2
  · simp [hω]

/-- Output marginal probability `P(Y = y) = (1 / 2) ^ n` under `inhomogBscJointPMF p hp`. -/
lemma inhomogBsc_real_snd_singleton {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (y : Fin n → Bool) :
    (inhomogBscJointPMF p hp).toMeasure.real (Prod.snd ⁻¹' {y}) = (1 / 2 : ℝ) ^ n := by
  let J := inhomogBscJointPMF p hp
  have hmap : J.toMeasure.snd = (J.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd J measurable_snd]
  have hout : J.map Prod.snd = PMF.uniformFintype (Fin n → Bool) := by
    dsimp [J]
    rw [inhomogBscJointPMF_def, map_snd_channelJointPMF]
    ext z
    rw [channelOutputPMF_apply_fintype, inhomogBscExtend_def]
    have hprod : ∀ x : Fin n → Bool,
        PMF.uniformFintype (Fin n → Bool) x * productChannel
          (fun i ↦ bscChannel (p i) (hp i).1 (hp i).2) x z =
        ∏ i : Fin n, PMF.uniformFintype Bool (x i) *
          bscChannel (p i) (hp i).1 (hp i).2 (x i) (z i) := fun x ↦ by
      simp only [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow,
        productChannel_apply, Finset.prod_mul_distrib]
    simp_rw [hprod, ← Fintype.prod_sum fun i b ↦ PMF.uniformFintype Bool b *
      bscChannel (p i) (hp i).1 (hp i).2 b (z i)]
    have hcol : ∀ i : Fin n,
        (∑ b : Bool, PMF.uniformFintype Bool b *
          bscChannel (p i) (hp i).1 (hp i).2 b (z i)) =
        PMF.uniformFintype Bool (z i) := fun i ↦ by
      apply (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.sum_ne_top.mpr fun b _ ↦ ENNReal.mul_ne_top
          ((PMF.uniformFintype Bool).apply_ne_top b)
          ((bscChannel (p i) (hp i).1 (hp i).2 b).apply_ne_top (z i)))
        ((PMF.uniformFintype Bool).apply_ne_top (z i))).mp
      rw [ENNReal.toReal_sum fun b _ ↦ ENNReal.mul_ne_top
        ((PMF.uniformFintype Bool).apply_ne_top b)
        ((bscChannel (p i) (hp i).1 (hp i).2 b).apply_ne_top (z i)), Fintype.sum_bool]
      simp only [ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, toReal_bscChannel_apply]
      cases z i <;> simp <;> ring
    simp_rw [hcol]
    simp only [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]
  rw [Measure.real, ← Measure.snd_apply (measurableSet_singleton y), hmap, hout,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.uniformFintype_apply,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]

/-- Pointwise probability of `(x, y)` under `bscJointPMF n p hp0 hp1` in terms of Hamming
distance `(hammingDiffSet x y).card`. -/
lemma bsc_real_singleton {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Bool) :
    (bscJointPMF n p hp0 hp1).toMeasure.real {(x, y)} =
      (1 / 2 : ℝ) ^ n * p ^ (n - (hammingDiffSet x y).card) *
        (1 - p) ^ (hammingDiffSet x y).card := by
  rw [bscJointPMF_eq_inhomogBscJointPMF, inhomogBsc_real_singleton, mul_assoc]
  congr 1
  let S := hammingDiffSet x y
  have hS : S ⊆ Finset.univ := Finset.subset_univ S
  rw [← Finset.prod_sdiff hS]
  have h1 : ∏ i ∈ Finset.univ \ S, (if y i = x i then p else 1 - p) =
      p ^ (n - S.card) := by
    have hcongr : ∀ i ∈ Finset.univ \ S, (if y i = x i then p else 1 - p) = p := fun i hi ↦ by
      have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hxy : x i = y i := by simpa [S, hammingDiffSet_def] using hnot
      simp [hxy]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_sdiff_of_subset hS, Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ i ∈ S, (if y i = x i then p else 1 - p) = (1 - p) ^ S.card := by
    have hcongr : ∀ i ∈ S, (if y i = x i then p else 1 - p) = 1 - p := fun i hi ↦ by
      have hxy : x i ≠ y i := (Finset.mem_filter.mp hi).2
      simp [Ne.symm hxy]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [h1, h2, mul_comm]

/-- General $n$-variable addition formula for the binary entropy function
(`BruenNewIdentities.tex` lines 707–710): for the product of $n$ inhomogeneous binary symmetric
channels with success probabilities $p_i \in [0, 1]$,
$$\sum_{i=0}^{n-1} h(p_i) = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) +
H(\mathbf{Z} \mid \mathbf{Y}),$$
where $\mathbf{Z} = \sum_{i=0}^{n-1} X_i \pmod 2$. -/
theorem inhomogBsc_parity_addition_formula {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    let P := (inhomogBscJointPMF p hp).toMeasure
    ∑ i : Fin n, Real.qaryEntropyBase 2 (p i) =
      condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P +
        condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd P := by
  intro P
  have hxy := (inhomogBsc_extension_entropies_and_capacity p hp).2.2.1
  have hz0 : condEntropyRVBits (fun ω ↦ boolVecParity ω.1)
      (fun ω ↦ (Prod.fst ω, Prod.snd ω)) P = 0 :=
    condEntropyRVBits_boolVecParity_eq_zero measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hZ : AEMeasurable (fun ω : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity ω.1) P :=
    Measurable.of_discrete.aemeasurable
  have hdecomp := condEntropyRVBits_eq_add_of_cond_eq_zero
    measurable_fst.aemeasurable measurable_snd.aemeasurable hZ hz0
  dsimp only [P] at hxy hdecomp
  linarith

/-- Homogeneous specialization of `inhomogBsc_parity_addition_formula` for `bscJointPMF n p`:
$n H(p, q) = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) + H(\mathbf{Z} \mid \mathbf{Y})$. -/
theorem bsc_parity_entropy_decomp (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let P := (bscJointPMF n p hp0 hp1).toMeasure
    (n : ℝ) * Real.qaryEntropyBase 2 p =
      condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P +
        condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd P := by
  have h := inhomogBsc_parity_addition_formula (fun _ : Fin n ↦ p) (fun _ ↦ ⟨hp0, hp1⟩)
  simpa [bscJointPMF_eq_inhomogBscJointPMF] using h

/-- Shared weighted-sum evaluation for $H(\mathbf{Z} \mid \mathbf{Y})$ whenever the parity
agreement probability given any output `y` equals `u`. -/
lemma inhomogBsc_condEntropy_parity_given_output_eq {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (u : ℝ)
    (hyz : ∀ (y : Fin n → Bool) (z : Bool),
      (inhomogBscJointPMF p hp).toMeasure.real
        ((fun ω : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y}) =
        (1 / 2 : ℝ) ^ n * (if z = boolVecParity y then u else 1 - u)) :
    condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd (inhomogBscJointPMF p hp).toMeasure =
      Real.qaryEntropyBase 2 u := by
  let P := (inhomogBscJointPMF p hp).toMeasure
  have hZ : AEMeasurable (fun ω : (Fin n → Bool) × (Fin n → Bool) ↦ boolVecParity ω.1) P :=
    Measurable.of_discrete.aemeasurable
  have h2n_ne : ((1 / 2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [condEntropyRVBits_eq_weighted_sum hZ measurable_snd.aemeasurable]
  have hterm : ∀ y : Fin n → Bool,
      (if P.real (Prod.snd ⁻¹' {y}) = 0 then 0 else P.real (Prod.snd ⁻¹' {y}) *
        ∑ z : Bool, -(P.real ((fun ω ↦ boolVecParity ω.1) ⁻¹' {z} ∩ Prod.snd ⁻¹' {y}) /
          P.real (Prod.snd ⁻¹' {y})) *
          Real.logb 2 (P.real ((fun ω ↦ boolVecParity ω.1) ⁻¹' {z} ∩ Prod.snd ⁻¹' {y}) /
            P.real (Prod.snd ⁻¹' {y}))) =
        (1 / 2 : ℝ) ^ n * Real.qaryEntropyBase 2 u := fun y ↦ by
    have hy : P.real (Prod.snd ⁻¹' {y}) = (1 / 2 : ℝ) ^ n :=
      inhomogBsc_real_snd_singleton p hp y
    simp only [hy, h2n_ne, ↓reduceIte]
    congr 1
    have hdiv : ∀ z : Bool,
        P.real ((fun ω ↦ boolVecParity ω.1) ⁻¹' {z} ∩ Prod.snd ⁻¹' {y}) / ((1 / 2 : ℝ) ^ n) =
          if z = boolVecParity y then u else 1 - u := fun z ↦ by
      rw [hyz y z, mul_div_cancel_left₀ _ h2n_ne]
    simp_rw [hdiv]
    rw [← vecEntropyBits_eq_sum_neg_mul_logb, vecEntropyBits_def, Fintype.sum_bool]
    cases boolVecParity y
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hvec : (Real.negMulLog (1 - u) + Real.negMulLog u) / Real.log 2 =
          vecEntropyBits ![1 - u, u] := by
        rw [vecEntropyBits_def, Fin.sum_univ_two]
        simp
      rw [hvec, vecEntropyBits_pair_of_add_eq_one (sub_add_cancel 1 u), qaryEntropyBase_two_one_sub]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hvec : (Real.negMulLog u + Real.negMulLog (1 - u)) / Real.log 2 =
          vecEntropyBits ![u, 1 - u] := by
        rw [vecEntropyBits_def, Fin.sum_univ_two]
        simp
      rw [hvec, vecEntropyBits_pair]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, one_div, inv_pow,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- Shared two-element-fiber conditional entropy helper on `Fin 2 → Bool`: evaluates
$H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z})$ for any pair of binary symmetric channels with
coordinate-0-match / coordinate-0-mismatch weights `(a, b)` on the parity-agreeing fiber and
`(c, d)` on the parity-disagreeing fiber. -/
lemma inhomogBsc2_condEntropy_input_given_output_parity_eq (p : Fin 2 → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (a b c d : ℝ)
    (hyz : ∀ (y : Fin 2 → Bool) (z : Bool),
      (inhomogBscJointPMF p hp).toMeasure.real
        ((fun ω : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y}) =
        if z = boolVecParity y then (a + b) / 4 else (c + d) / 4)
    (hx_agree : ∀ (y x : Fin 2 → Bool),
      boolVecParity x = boolVecParity y →
        (inhomogBscJointPMF p hp).toMeasure.real {(x, y)} =
          if x 0 = y 0 then a / 4 else b / 4)
    (hx_disagree : ∀ (y x : Fin 2 → Bool),
      boolVecParity x = !boolVecParity y →
        (inhomogBscJointPMF p hp).toMeasure.real {(x, y)} =
          if x 0 = y 0 then c / 4 else d / 4) :
    let P := (inhomogBscJointPMF p hp).toMeasure
    condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P =
      (a + b) * Real.qaryEntropyBase 2 (a / (a + b)) +
        (c + d) * Real.qaryEntropyBase 2 (c / (c + d)) := by
  intro P
  let V : (Fin 2 → Bool) × (Fin 2 → Bool) → (Fin 2 → Bool) × Bool :=
    fun ω ↦ (Prod.snd ω, boolVecParity ω.1)
  rw [condEntropyRVBits_eq_weighted_sum measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable]
  have hbranch : ∀ (z : Bool) (u v : ℝ) (y : Fin 2 → Bool),
      P.real (V ⁻¹' {(y, z)}) = (u + v) / 4 →
      (∀ x : Fin 2 → Bool, boolVecParity x = z → P.real {(x, y)} =
        if x 0 = y 0 then u / 4 else v / 4) →
      (if P.real (V ⁻¹' {(y, z)}) = 0 then 0 else P.real (V ⁻¹' {(y, z)}) *
        ∑ x : Fin 2 → Bool, -(P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
          P.real (V ⁻¹' {(y, z)})) *
          Real.logb 2 (P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
            P.real (V ⁻¹' {(y, z)}))) =
        ((u + v) / 4) * Real.qaryEntropyBase 2 (u / (u + v)) := fun z u v y hv hx ↦ by
    set S := u + v
    rw [hv]
    by_cases hS : S = 0
    · simp [hS]
    · have hv_ne : S / 4 ≠ 0 := div_ne_zero hS (by norm_num)
      simp only [hv_ne, ↓reduceIte]
      congr 1
      have h1m : 1 - u / S = v / S := by field_simp [hS]; dsimp [S]; ring
      rw [← vecEntropyBits_eq_sum_neg_mul_logb, vecEntropyBits_def, Real.qaryEntropyBase_def,
        Nat.cast_ofNat, Real.qaryEntropy_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        h1m]
      congr 1
      have hdiv : ∀ x : Fin 2 → Bool,
          P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) / (S / 4) =
            if boolVecParity x = z then (if x 0 = y 0 then u / S else v / S) else 0 := fun x ↦ by
        by_cases hpar : boolVecParity x = z
        · have hev : Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)} = ({(x, y)} : Set _) := by
            ext ⟨x', y'⟩
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
              V]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1 ▸ hpar⟩⟩
          rw [hev, hx x hpar]
          simp only [hpar, ↓reduceIte]
          by_cases h0 : x 0 = y 0
          · simp only [h0, ↓reduceIte]; field_simp [hS]
          · simp only [h0, ↓reduceIte]; field_simp [hS]
        · have hev : Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)} = ∅ := by
            ext ⟨x', y'⟩
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
              Set.mem_empty_iff_false, iff_false, not_and, V]
            intro hax _ hzb; exact hpar (hax ▸ hzb)
          rw [hev, measureReal_empty, zero_div]
          simp only [hpar, ↓reduceIte]
      simp_rw [hdiv, sum_fin_two_bool, Fintype.sum_bool]
      cases y 0 <;> cases z <;> simp [boolVecParity_two] <;> ring
  have hV_prob : ∀ y z, P.real (V ⁻¹' {(y, z)}) =
      if z = boolVecParity y then (a + b) / 4 else (c + d) / 4 := fun y z ↦ by
    have hev : V ⁻¹' {(y, z)} =
        (fun ω : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y} := by
      ext ω; simp [V, Prod.ext_iff, and_comm]
    rw [hev, hyz]
  rw [Fintype.sum_prod_type]
  have hsum_y : ∀ y : Fin 2 → Bool,
      (∑ z : Bool,
        if P.real (V ⁻¹' {(y, z)}) = 0 then 0 else P.real (V ⁻¹' {(y, z)}) *
          ∑ x : Fin 2 → Bool, -(P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
            P.real (V ⁻¹' {(y, z)})) *
            Real.logb 2 (P.real (Prod.fst ⁻¹' {x} ∩ V ⁻¹' {(y, z)}) /
              P.real (V ⁻¹' {(y, z)}))) =
        ((a + b) / 4) * Real.qaryEntropyBase 2 (a / (a + b)) +
          ((c + d) / 4) * Real.qaryEntropyBase 2 (c / (c + d)) := fun y ↦ by
    have hb1 := hbranch (boolVecParity y) a b y (by simp [hV_prob]) (hx_agree y)
    have hb2 := hbranch (!boolVecParity y) c d y (by simp [hV_prob]) (hx_disagree y)
    rw [Fintype.sum_bool]
    cases hpy : boolVecParity y
    · rw [hpy] at hb1 hb2
      simp only [Bool.not_false] at hb2
      linarith
    · rw [hpy] at hb1 hb2
      simp only [Bool.not_true] at hb2
      linarith
  rw [Finset.sum_congr rfl fun y _ ↦ hsum_y y]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num
  ring

end JointMeasureHelpers

section BlockSizeTwo

/-- Block-size $2$ parity agreement and disagreement probabilities (`BruenNewIdentities.tex`
lines 522–525): for the second extension of a binary symmetric channel with success probability
$p \in [0, 1]$ and $q = 1 - p$, $\Pr(x_1 + x_2 = y_1 + y_2) = p^2 + q^2$ and
$\Pr(x_1 + x_2 \ne y_1 + y_2) = 2pq$. -/
theorem bsc2_parity_agreement_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let P := (bscJointPMF 2 p hp0 hp1).toMeasure
    P.real {ω | boolVecParity ω.1 = boolVecParity ω.2} = p ^ 2 + q ^ 2 ∧
    P.real {ω | boolVecParity ω.1 ≠ boolVecParity ω.2} = 2 * p * q := by
  intro q P
  have hP : P = (inhomogBscJointPMF (fun _ : Fin 2 ↦ p) (fun _ ↦ ⟨hp0, hp1⟩)).toMeasure := rfl
  constructor
  · rw [hP, inhomogBsc_real_set, Fintype.sum_prod_type]
    simp_rw [sum_fin_two_bool, Fintype.sum_bool]
    simp only [Set.mem_ofPred_eq, boolVecParity_two, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, bne_self_eq_false, Bool.false_bne,
      Bool.true_bne, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    dsimp [q]; ring
  · rw [hP, inhomogBsc_real_set, Fintype.sum_prod_type]
    simp_rw [sum_fin_two_bool, Fintype.sum_bool]
    simp only [Set.mem_ofPred_eq, ne_eq, boolVecParity_two, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, bne_self_eq_false, Bool.false_bne,
      Bool.true_bne, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false,
      not_false_eq_true]
    dsimp [q]; ring

/-- Block-size $2$ conditional parity entropy (`BruenNewIdentities.tex` lines 513–530):
$H(\mathbf{Z} \mid \mathbf{Y}) = H(p^2 + q^2, 2pq)$ for $\mathbf{Z} = x_1 + x_2$ and
$\mathbf{Y} = (y_1, y_2)$. -/
theorem bsc2_condEntropy_parity_given_output (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let P := (bscJointPMF 2 p hp0 hp1).toMeasure
    condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd P =
      Real.qaryEntropyBase 2 (p ^ 2 + q ^ 2) := by
  intro q P
  change condEntropyRVBits (fun ω ↦ boolVecParity ω.1) Prod.snd
      (inhomogBscJointPMF (fun _ : Fin 2 ↦ p) (fun _ ↦ ⟨hp0, hp1⟩)).toMeasure = _
  refine inhomogBsc_condEntropy_parity_given_output_eq (fun _ : Fin 2 ↦ p)
    (fun _ ↦ ⟨hp0, hp1⟩) (p ^ 2 + q ^ 2) fun y z ↦ ?_
  have hev : ((fun ω : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
      Prod.snd ⁻¹' {y}) = {ω | boolVecParity ω.1 = z ∧ ω.2 = y} := by
    ext ω; simp
  obtain ⟨y0, y1, rfl⟩ : ∃ a b : Bool, y = ![a, b] := ⟨y 0, y 1, by ext i; fin_cases i <;> rfl⟩
  rw [hev, inhomogBsc_real_set, Fintype.sum_prod_type]
  simp_rw [sum_fin_two_bool, Fintype.sum_bool]
  simp only [Set.mem_ofPred_eq, boolVecParity_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  cases y0 <;> cases y1 <;> cases z <;> simp <;> dsimp [q] <;> ring

/-- Block-size $2$ conditional input entropy (`BruenNewIdentities.tex` lines 531–555):
$H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) =
(p^2 + q^2) H\bigl(\frac{p^2}{p^2+q^2}, \frac{q^2}{p^2+q^2}\bigr) + 2pq$. -/
theorem bsc2_condEntropy_input_given_output_parity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let P := (bscJointPMF 2 p hp0 hp1).toMeasure
    condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1)) P =
      (p ^ 2 + q ^ 2) * Real.qaryEntropyBase 2 (p ^ 2 / (p ^ 2 + q ^ 2)) + 2 * p * q := by
  intro q P
  have h := inhomogBsc2_condEntropy_input_given_output_parity_eq (fun _ : Fin 2 ↦ p)
    (fun _ ↦ ⟨hp0, hp1⟩) (p ^ 2) (q ^ 2) (p * q) (q * p)
    (fun y z ↦ by
      have hev : ((fun ω : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y}) = {ω | boolVecParity ω.1 = z ∧ ω.2 = y} := by ext ω; simp
      obtain ⟨y0, y1, rfl⟩ : ∃ a b : Bool, y = ![a, b] :=
        ⟨y 0, y 1, by ext i; fin_cases i <;> rfl⟩
      rw [hev, inhomogBsc_real_set, Fintype.sum_prod_type]
      simp_rw [sum_fin_two_bool, Fintype.sum_bool]
      simp only [Set.mem_ofPred_eq, boolVecParity_two, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      cases y0 <;> cases y1 <;> cases z <;> simp <;> dsimp [q] <;> ring)
    (fun y x hpar ↦ by
      obtain ⟨x0, x1, rfl⟩ : ∃ a b : Bool, x = ![a, b] :=
        ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
      obtain ⟨y0, y1, rfl⟩ : ∃ a b : Bool, y = ![a, b] :=
        ⟨y 0, y 1, by ext i; fin_cases i <;> rfl⟩
      rw [inhomogBsc_real_singleton, Fin.prod_univ_two]
      simp only [boolVecParity_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hpar ⊢
      cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;> simp_all [q] <;> ring)
    (fun y x hpar ↦ by
      obtain ⟨x0, x1, rfl⟩ : ∃ a b : Bool, x = ![a, b] :=
        ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
      obtain ⟨y0, y1, rfl⟩ : ∃ a b : Bool, y = ![a, b] :=
        ⟨y 0, y 1, by ext i; fin_cases i <;> rfl⟩
      rw [inhomogBsc_real_singleton, Fin.prod_univ_two]
      simp only [boolVecParity_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hpar ⊢
      cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;> simp_all [q] <;> ring)
  dsimp only at h
  change condEntropyRVBits Prod.fst (fun ω ↦ (Prod.snd ω, boolVecParity ω.1))
    (inhomogBscJointPMF (fun _ : Fin 2 ↦ p) (fun _ ↦ ⟨hp0, hp1⟩)).toMeasure = _
  rw [h]
  by_cases hpq0 : p * q = 0
  · have hqp0 : q * p = 0 := by linarith
    have h2pq0 : 2 * p * q = 0 := by linarith
    rw [hpq0, hqp0, h2pq0]
    simp
  · have hdiv : p * q / (p * q + q * p) = 1 / 2 := by
      rw [show p * q + q * p = 2 * (p * q) by ring]
      exact (div_eq_iff (mul_ne_zero two_ne_zero hpq0)).mpr (by ring)
    rw [hdiv, Real.qaryEntropyBase_two_half]
    ring

/-- First New Identity (`\label{equation:FirstNewIdentity}`, `BruenNewIdentities.tex`
lines 560–565), derived probabilistically from the second extension of a binary symmetric channel
with success probability $p \in [0, 1]$ and $q = 1 - p$:
$$2 H(p, q) = (p^2 + q^2) H\left(\frac{p^2}{p^2+q^2}, \frac{q^2}{p^2+q^2}\right) +
2pq + H(p^2 + q^2, 2pq).$$ -/
theorem first_new_identity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    2 * Real.qaryEntropyBase 2 p =
      (p ^ 2 + q ^ 2) * Real.qaryEntropyBase 2 (p ^ 2 / (p ^ 2 + q ^ 2)) +
        2 * p * q + Real.qaryEntropyBase 2 (p ^ 2 + q ^ 2) := by
  intro q
  have hdecomp := bsc_parity_entropy_decomp 2 p hp0 hp1
  have h1 := bsc2_condEntropy_input_given_output_parity p hp0 hp1
  have h2 := bsc2_condEntropy_parity_given_output p hp0 hp1
  dsimp only at hdecomp h1 h2
  push_cast at hdecomp
  linarith

private lemma negMulLog_div_of_ne_zero (a b : ℝ) (hb : b ≠ 0) :
    Real.negMulLog (a / b) = (Real.negMulLog a - (a / b) * Real.negMulLog b) / b := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [Real.negMulLog_def, Real.log_div ha hb]
    field_simp [hb]
    ring

/-- Algebraic form of the First New Identity (`\label{equation:FirstNewIdentity}`) valid for all
real numbers $p \in \mathbb{R}$ and $q = 1 - p$. -/
theorem first_new_identity_real (p : ℝ) :
    let q := 1 - p
    2 * Real.qaryEntropyBase 2 p =
      (p ^ 2 + q ^ 2) * Real.qaryEntropyBase 2 (p ^ 2 / (p ^ 2 + q ^ 2)) +
        2 * p * q + Real.qaryEntropyBase 2 (p ^ 2 + q ^ 2) := by
  intro q
  set S : ℝ := p ^ 2 + q ^ 2
  have hS_pos : 0 < S := by
    have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
    have hid : S = 2 * (p - 1 / 2) ^ 2 + 1 / 2 := by dsimp [S, q]; ring
    linarith
  have h1mS : 1 - S = 2 * p * q := by dsimp [S, q]; ring
  have h1m_rat : 1 - p ^ 2 / S = q ^ 2 / S := by
    field_simp [hS_pos.ne']
    dsimp [S]
    ring
  simp_rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [h1m_rat, h1mS, negMulLog_div_of_ne_zero (p ^ 2) S hS_pos.ne',
    negMulLog_div_of_ne_zero (q ^ 2) S hS_pos.ne']
  have hsq_p : Real.negMulLog (p ^ 2) = 2 * p * Real.negMulLog p := by
    rw [sq, Real.negMulLog_mul]; ring
  have hsq_q : Real.negMulLog (q ^ 2) = 2 * q * Real.negMulLog q := by
    rw [sq, Real.negMulLog_mul]; ring
  have hpq_term : Real.negMulLog (2 * p * q) =
      2 * (p * Real.negMulLog q + q * Real.negMulLog p) - 2 * p * q * Real.log 2 := by
    rw [Real.negMulLog_mul (2 * p) q, Real.negMulLog_mul 2 p]
    simp only [Real.negMulLog_def]
    ring
  have hrat_sum : S * ((Real.negMulLog (p ^ 2) - p ^ 2 / S * Real.negMulLog S) / S +
      (Real.negMulLog (q ^ 2) - q ^ 2 / S * Real.negMulLog S) / S) =
      Real.negMulLog (p ^ 2) + Real.negMulLog (q ^ 2) - Real.negMulLog S := by
    field_simp [hS_pos.ne']
    dsimp [S]
    ring
  conv_rhs => rw [← mul_div_assoc, hrat_sum, hsq_p, hsq_q, hpq_term]
  have hpq1 : p + q = 1 := by simp [q]
  have hmain : 2 * (Real.negMulLog p + Real.negMulLog q) =
      2 * (p + q) * Real.negMulLog p + 2 * (p + q) * Real.negMulLog q := by
    rw [hpq1]; ring
  field_simp [log_two_pos_bp.ne']
  linarith

/-- Capacity form of the First New Identity (`\label{equationFirstNewIdentitySize2Blks}`,
`BruenNewIdentities.tex` lines 647–652):
$$2\bigl(1 - H(p, q)\bigr) = \bigl[1 - H(p^2 + q^2, 2pq)\bigr] +
(p^2 + q^2)\left(1 - H\left(\frac{p^2}{p^2+q^2}, \frac{q^2}{p^2+q^2}\right)\right).$$ -/
theorem first_new_identity_capacity (p : ℝ) :
    let q := 1 - p
    2 * (1 - Real.qaryEntropyBase 2 p) =
      (1 - Real.qaryEntropyBase 2 (p ^ 2 + q ^ 2)) +
        (p ^ 2 + q ^ 2) * (1 - Real.qaryEntropyBase 2 (p ^ 2 / (p ^ 2 + q ^ 2))) := by
  intro q
  have hid := first_new_identity_real p
  dsimp only at hid
  have h1m : 1 - (p ^ 2 + q ^ 2) = 2 * p * q := by dsimp [q]; ring
  linarith

end BlockSizeTwo

end Papers.arxiv_2102_12692

end
