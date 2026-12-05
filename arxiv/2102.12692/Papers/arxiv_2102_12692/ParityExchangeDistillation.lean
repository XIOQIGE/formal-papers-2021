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
# Parity-Exchange Secret-Key Distillation and Information Wastage

Parity-exchange secret-key distillation over a binary symmetric channel:
- Block-size 2 parity-exchange distillation across `t` independent blocks of length 2, conditional
  agreement amplification, conditional independence and exact $\mathrm{Bernoulli}(p_1)$ product
  distribution of retained top bits given the parity-agreement set $S$, expected kept and
  discarded block counts, and the exact information wastage identity derived from
  `first_new_identity_real` (`BruenNewIdentities.tex`, `arXiv:2102.12692v1`, Section 6).
- General sub-block size $s \ge 2$ ($n = s m$) parity-exchange distillation, exact sub-block parity
  agreement probability, conditional top-bit agreement probability, and strict monotonicity
  $p < p_1 < 1$ for $1/2 < p < 1$ (`BruenNewIdentities.tex`, Section 6, lines 732–737).

## Main declarations

- `Papers.«arxiv-2102.12692».blockPair`,
  `Papers.«arxiv-2102.12692».blockParityAgree`.
- `Papers.«arxiv-2102.12692».bsc2t_blockPair_pi`,
  `Papers.«arxiv-2102.12692».bsc2t_blockParityAgree_prob`,
  `Papers.«arxiv-2102.12692».bsc2t_cond_topBitAgree_given_parityAgree`,
  `Papers.«arxiv-2102.12692».bsc2t_cond_keptBits_given_parityAgreeSet`,
  `Papers.«arxiv-2102.12692».bsc2t_expected_kept_and_discarded`,
  `Papers.«arxiv-2102.12692».parityDistill_prob_strictMono`.
- `Papers.«arxiv-2102.12692».subBlock`,
  `Papers.«arxiv-2102.12692».subBlock_def`,
  `Papers.«arxiv-2102.12692».subBlock_apply`,
  `Papers.«arxiv-2102.12692».bscBlock_parityAgree_prob`,
  `Papers.«arxiv-2102.12692».bscBlock_cond_topBitAgree_given_parityAgree`,
  `Papers.«arxiv-2102.12692».bscBlock_distill_prob_strictMono`.
- `Papers.«arxiv-2102.12692».parityExchangeWastage`,
  `Papers.«arxiv-2102.12692».parityExchange_wastage_identity`,
  `Papers.«arxiv-2102.12692».parityExchangeWastage_nonneg`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`, Section 6,
`\label{section:ShannonLimitAppnsCrypt}`):
- Lines 727–760: `blockPair`, `blockParityAgree`, `bsc2t_blockPair_pi`,
  `bsc2t_blockParityAgree_prob`, `bsc2t_cond_topBitAgree_given_parityAgree`,
  `bsc2t_cond_keptBits_given_parityAgreeSet`, `bsc2t_expected_kept_and_discarded`,
  `parityDistill_prob_strictMono`.
- Lines 732–737: `subBlock`, `subBlock_def`, `subBlock_apply`, `bscBlock_parityAgree_prob`,
  `bscBlock_cond_topBitAgree_given_parityAgree`, `bscBlock_distill_prob_strictMono`.
- Lines 799–822: `parityExchangeWastage`, `parityExchange_wastage_identity`,
  `parityExchangeWastage_nonneg`.

## Formalization notes

None in Section 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

private lemma log_two_pos_pe : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma log_two_ne_zero_pe : Real.log (2 : ℝ) ≠ 0 := log_two_pos_pe.ne'

private lemma sum_sq_one_sub_pos (p : ℝ) : 0 < p ^ 2 + (1 - p) ^ 2 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

section BlockTwoParityExchange

/-- The `j`-th contiguous block of size 2 extracted from a binary word of length `2 * t`. -/
@[expose] def blockPair {t : ℕ} (x : Fin (2 * t) → Bool) (j : Fin t) : Fin 2 → Bool :=
  ![x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩]

/-- Definitional unfolding of `blockPair`. -/
lemma blockPair_def {t : ℕ} (x : Fin (2 * t) → Bool) (j : Fin t) :
    blockPair x j = ![x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩] := rfl

/-- First coordinate of `blockPair x j`. -/
@[simp]
theorem blockPair_zero {t : ℕ} (x : Fin (2 * t) → Bool) (j : Fin t) :
    blockPair x j 0 = x ⟨2 * j.val, by omega⟩ := rfl

/-- Second coordinate of `blockPair x j`. -/
@[simp]
theorem blockPair_one {t : ℕ} (x : Fin (2 * t) → Bool) (j : Fin t) :
    blockPair x j 1 = x ⟨2 * j.val + 1, by omega⟩ := rfl

/-- Boolean indicator testing whether the `j`-th blocks of `x` and `y` have equal parity, i.e.,
`(x_{2j} == y_{2j}) == (x_{2j+1} == y_{2j+1})`. -/
@[expose] def blockParityAgree {t : ℕ} (x y : Fin (2 * t) → Bool) (j : Fin t) : Bool :=
  decide ((x ⟨2 * j.val, by omega⟩ == y ⟨2 * j.val, by omega⟩) ==
    (x ⟨2 * j.val + 1, by omega⟩ == y ⟨2 * j.val + 1, by omega⟩))

/-- Definitional unfolding of `blockParityAgree`. -/
lemma blockParityAgree_def {t : ℕ} (x y : Fin (2 * t) → Bool) (j : Fin t) :
    blockParityAgree x y j =
      decide ((x ⟨2 * j.val, by omega⟩ == y ⟨2 * j.val, by omega⟩) ==
        (x ⟨2 * j.val + 1, by omega⟩ == y ⟨2 * j.val + 1, by omega⟩)) := rfl

/-- Characterization of `blockParityAgree x y j = true`. -/
@[simp]
theorem blockParityAgree_eq_true_iff {t : ℕ} (x y : Fin (2 * t) → Bool) (j : Fin t) :
    blockParityAgree x y j = true ↔
      (x ⟨2 * j.val, by omega⟩ = y ⟨2 * j.val, by omega⟩ ↔
        x ⟨2 * j.val + 1, by omega⟩ = y ⟨2 * j.val + 1, by omega⟩) := by
  rw [blockParityAgree_def]
  cases x ⟨2 * j.val, by omega⟩ <;> cases y ⟨2 * j.val, by omega⟩ <;>
    cases x ⟨2 * j.val + 1, by omega⟩ <;> cases y ⟨2 * j.val + 1, by omega⟩ <;> decide

private def pairParityAgree (u v : Fin 2 → Bool) : Bool :=
  decide ((u 0 == v 0) == (u 1 == v 1))

private def blockIndexEquiv (t : ℕ) : Fin t × Fin 2 ≃ Fin (2 * t) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := by ext <;> simp only <;> omega
  right_inv i := by ext; simp only; omega

private def blockPairEquiv (t : ℕ) :
    ((Fin (2 * t) → Bool) × (Fin (2 * t) → Bool)) ≃
      (Fin t → (Fin 2 → Bool) × (Fin 2 → Bool)) where
  toFun ω j := (blockPair ω.1 j, blockPair ω.2 j)
  invFun z :=
    (fun i ↦ (z ((blockIndexEquiv t).symm i).1).1 ((blockIndexEquiv t).symm i).2,
     fun i ↦ (z ((blockIndexEquiv t).symm i).1).2 ((blockIndexEquiv t).symm i).2)
  left_inv ω := by
    have hcoord : ∀ (f : Fin (2 * t) → Bool) (i : Fin (2 * t)),
        blockPair f ((blockIndexEquiv t).symm i).1 ((blockIndexEquiv t).symm i).2 = f i :=
      fun f i ↦ by
        rcases Nat.mod_two_eq_zero_or_one i.val with h | h
        · rw [show ((blockIndexEquiv t).symm i).2 = 0 from Fin.ext h, blockPair_zero]
          exact congrArg f (Fin.ext (by dsimp [blockIndexEquiv]; omega))
        · rw [show ((blockIndexEquiv t).symm i).2 = 1 from Fin.ext h, blockPair_one]
          exact congrArg f (Fin.ext (by dsimp [blockIndexEquiv]; omega))
    ext i <;> exact hcoord _ i
  right_inv z := by
    have h0 : ∀ j : Fin t, (blockIndexEquiv t).symm ⟨2 * j.val, by omega⟩ = (j, 0) := fun j ↦
      Prod.ext (Fin.ext (by dsimp [blockIndexEquiv]; omega))
        (Fin.ext (by dsimp [blockIndexEquiv]; omega))
    have h1 : ∀ j : Fin t, (blockIndexEquiv t).symm ⟨2 * j.val + 1, by omega⟩ = (j, 1) :=
      fun j ↦ Prod.ext (Fin.ext (by dsimp [blockIndexEquiv]; omega))
        (Fin.ext (by dsimp [blockIndexEquiv]; omega))
    ext j b <;> dsimp only <;> rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
      first | rw [blockPair_zero, h0] | rw [blockPair_one, h1]

/-- Under `bscJointPMF (2 * t) p hp0 hp1`, the `t` pairs of size-2 blocks are mutually
independent and identically distributed according to `bscJointPMF 2 p hp0 hp1`. -/
theorem bsc2t_blockPair_pi (t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bscJointPMF (2 * t) p hp0 hp1).map
        (fun ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool) ↦
          fun j : Fin t ↦ (blockPair ω.1 j, blockPair ω.2 j)) =
      PMF.pi (fun _ : Fin t ↦ bscJointPMF 2 p hp0 hp1) := by
  change (bscJointPMF (2 * t) p hp0 hp1).map (blockPairEquiv t) = _
  ext z
  rw [PMF.map_apply, tsum_eq_single ((blockPairEquiv t).symm z)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    set ω := (blockPairEquiv t).symm z
    have hω : ∀ j : Fin t, blockPair ω.1 j = (z j).1 ∧ blockPair ω.2 j = (z j).2 := fun j ↦
      Prod.mk.inj (congrFun ((blockPairEquiv t).apply_symm_apply z) j)
    rw [bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply, PMF.pi_apply,
      PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      PMF.pi_apply]
    have hcard :
        ((2 ^ (2 * t) : ℕ) : ℝ≥0∞)⁻¹ = ∏ _ : Fin t, (((2 ^ 2 : ℕ) : ℝ≥0∞)⁻¹) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
        Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rw [hcard, ← (blockIndexEquiv t).prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_two, bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply,
      PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Fin.prod_univ_two, ← (hω j).1, ← (hω j).2]
    rfl
  · intro ω' hω'
    have hne : z ≠ blockPairEquiv t ω' := fun h ↦
      hω' ((blockPairEquiv t).symm_apply_eq.mpr h).symm
    simp [hne]

private lemma map_eval_pi_pe {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ j, PMF (α j))
    (i : ι) : (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  ext a
  rw [PMF.map_apply]
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.1) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : α i) (g : ∀ j : {j // j ≠ i}, α j.1),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.1 = g j := by simp [eqv, j.2]
    simpa [esub] using congrArg (p j.1) hj
  have hrow : ∀ b : α i,
      (∑' g : ∀ j : {j // j ≠ i}, α j.1,
        if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) =
        if a = b then p i b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp [hab]
  simp_rw [hrow]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

private lemma bsc2t_blockPair_marginal (t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin t) :
    (bscJointPMF (2 * t) p hp0 hp1).map
        (fun ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool) ↦
          (blockPair ω.1 j, blockPair ω.2 j)) =
      bscJointPMF 2 p hp0 hp1 := by
  have h1 := congrArg
    (fun q ↦ q.map (fun z : Fin t → (Fin 2 → Bool) × (Fin 2 → Bool) ↦ z j))
    (bsc2t_blockPair_pi t p hp0 hp1)
  rw [PMF.map_comp, map_eval_pi_pe] at h1
  exact h1

private lemma measureReal_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : PMF α) (S : Set α) [DecidablePred (· ∈ S)] :
    q.toMeasure.real S = ∑ a : α, if a ∈ S then (q a).toReal else 0 := by
  have hS : S = ((Finset.univ.filter (· ∈ S) : Finset α) : Set α) := by ext a; simp
  conv_lhs => rw [hS]
  rw [Measure.real, ← sum_measure_singleton, ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S <;>
    simp [ha, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

private lemma toReal_bscJointPMF_two_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u v : Fin 2 → Bool) :
    (bscJointPMF 2 p hp0 hp1 (u, v)).toReal =
      (1 / 4 : ℝ) * ((if v 0 = u 0 then p else 1 - p) * (if v 1 = u 1 then p else 1 - p)) := by
  rw [bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply, PMF.pi_apply,
    PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fin.prod_univ_two, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_bscChannel_apply,
    toReal_bscChannel_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num

private lemma sum_fin_two_bool_pe (f : (Fin 2 → Bool) → ℝ) :
    (∑ u : Fin 2 → Bool, f u) = ∑ u₀ : Bool, ∑ u₁ : Bool, f ![u₀, u₁] := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun q ↦ ![q.1, q.2]
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

/-- In a block of size 2 under `bscJointPMF (2 * t) p hp0 hp1`, the parities of the `j`-th
blocks agree with probability `p ^ 2 + (1 - p) ^ 2`. -/
theorem bsc2t_blockParityAgree_prob (t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin t) :
    let P := (bscJointPMF (2 * t) p hp0 hp1).toMeasure
    P.real {ω | blockParityAgree ω.1 ω.2 j = true} = p ^ 2 + (1 - p) ^ 2 := by
  classical
  intro P
  let π : ((Fin (2 * t) → Bool) × (Fin (2 * t) → Bool)) →
      ((Fin 2 → Bool) × (Fin 2 → Bool)) := fun ω ↦ (blockPair ω.1 j, blockPair ω.2 j)
  have hpre : {ω | blockParityAgree ω.1 ω.2 j = true} =
      π ⁻¹' {z | pairParityAgree z.1 z.2 = true} := rfl
  have hmap : P.map π = (bscJointPMF 2 p hp0 hp1).toMeasure := by
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, bsc2t_blockPair_marginal]
  rw [hpre, Measure.real, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    hmap, ← Measure.real, measureReal_pmf_eq_sum, Fintype.sum_prod_type]
  simp_rw [sum_fin_two_bool_pe, Fintype.sum_bool, toReal_bscJointPMF_two_apply]
  simp only [Set.mem_ofPred_eq, pairParityAgree, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  ring

/-- Conditional on `blockParityAgree ω.1 ω.2 j = true` (`p ^ 2 + (1 - p) ^ 2 > 0`), the retained
top bits `ω.1 ⟨2 * j, _⟩` and `ω.2 ⟨2 * j, _⟩` agree with probability
`p ^ 2 / (p ^ 2 + (1 - p) ^ 2)`. -/
theorem bsc2t_cond_topBitAgree_given_parityAgree (t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin t) :
    let P := (bscJointPMF (2 * t) p hp0 hp1).toMeasure
    P.real {ω | ω.1 ⟨2 * j.val, by omega⟩ = ω.2 ⟨2 * j.val, by omega⟩ ∧
        blockParityAgree ω.1 ω.2 j = true} /
      P.real {ω | blockParityAgree ω.1 ω.2 j = true} =
      p ^ 2 / (p ^ 2 + (1 - p) ^ 2) := by
  classical
  intro P
  let π : ((Fin (2 * t) → Bool) × (Fin (2 * t) → Bool)) →
      ((Fin 2 → Bool) × (Fin 2 → Bool)) := fun ω ↦ (blockPair ω.1 j, blockPair ω.2 j)
  have hpre : {ω | ω.1 ⟨2 * j.val, by omega⟩ = ω.2 ⟨2 * j.val, by omega⟩ ∧
        blockParityAgree ω.1 ω.2 j = true} =
      π ⁻¹' {z | z.1 0 = z.2 0 ∧ pairParityAgree z.1 z.2 = true} := rfl
  have hmap : P.map π = (bscJointPMF 2 p hp0 hp1).toMeasure := by
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, bsc2t_blockPair_marginal]
  have hnum : P.real {ω | ω.1 ⟨2 * j.val, by omega⟩ = ω.2 ⟨2 * j.val, by omega⟩ ∧
      blockParityAgree ω.1 ω.2 j = true} = p ^ 2 := by
    rw [hpre, Measure.real, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      hmap, ← Measure.real, measureReal_pmf_eq_sum, Fintype.sum_prod_type]
    simp_rw [sum_fin_two_bool_pe, Fintype.sum_bool, toReal_bscJointPMF_two_apply]
    simp only [Set.mem_ofPred_eq, pairParityAgree, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true,
      decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte]
    ring
  rw [hnum, bsc2t_blockParityAgree_prob]

/-- Expected number of kept parity-agreeing blocks `(t : ℝ) * (p ^ 2 + (1 - p) ^ 2)` and
expected number of discarded blocks `(t : ℝ) * (1 - (p ^ 2 + (1 - p) ^ 2))` out of `t` blocks
of size 2. -/
theorem bsc2t_expected_kept_and_discarded (t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool),
        (bscJointPMF (2 * t) p hp0 hp1 ω).toReal *
          ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = true).card : ℝ)) =
        (t : ℝ) * (p ^ 2 + (1 - p) ^ 2) ∧
      (∑ ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool),
        (bscJointPMF (2 * t) p hp0 hp1 ω).toReal *
          ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = false).card : ℝ)) =
        (t : ℝ) * (1 - (p ^ 2 + (1 - p) ^ 2)) := by
  classical
  have hkept : (∑ ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool),
      (bscJointPMF (2 * t) p hp0 hp1 ω).toReal *
        ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = true).card : ℝ)) =
      (t : ℝ) * (p ^ 2 + (1 - p) ^ 2) := by
    have hcard : ∀ ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool),
        ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = true).card : ℝ) =
          ∑ j : Fin t, if blockParityAgree ω.1 ω.2 j = true then (1 : ℝ) else 0 := fun ω ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin t,
        (∑ ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool),
          (bscJointPMF (2 * t) p hp0 hp1 ω).toReal *
            (if blockParityAgree ω.1 ω.2 j = true then (1 : ℝ) else 0)) =
          p ^ 2 + (1 - p) ^ 2 := fun j ↦ by
      have hprob := bsc2t_blockParityAgree_prob t p hp0 hp1 j
      dsimp only at hprob
      rw [← hprob, measureReal_pmf_eq_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> ring
    simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hkept, ?_⟩
  have hcomp : ∀ ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool),
      ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = false).card : ℝ) =
        (t : ℝ) -
          ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = true).card : ℝ) :=
    fun ω ↦ by
      have hsum :
          ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = true).card : ℝ) +
          ((Finset.univ.filter fun j : Fin t ↦ blockParityAgree ω.1 ω.2 j = false).card : ℝ) =
          (t : ℝ) := by
        rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
          ← Finset.sum_add_distrib]
        have h1 : ∀ j : Fin t,
            ((if blockParityAgree ω.1 ω.2 j = true then (1 : ℕ) else 0 : ℕ) : ℝ) +
              ((if blockParityAgree ω.1 ω.2 j = false then (1 : ℕ) else 0 : ℕ) : ℝ) = 1 :=
          fun j ↦ by cases blockParityAgree ω.1 ω.2 j <;> norm_num
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
  have htot : (∑ ω : (Fin (2 * t) → Bool) × (Fin (2 * t) → Bool),
      (bscJointPMF (2 * t) p hp0 hp1 ω).toReal) = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
      ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
  simp_rw [hcomp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htot, one_mul, hkept]
  ring

/-- For `1 / 2 < p < 1`, one step of block-size 2 parity distillation strictly increases the
bit-agreement probability toward `1`: `p < p ^ 2 / (p ^ 2 + (1 - p) ^ 2) < 1`. -/
theorem parityDistill_prob_strictMono {p : ℝ} (hp_half : 1 / 2 < p) (hp_one : p < 1) :
    p < p ^ 2 / (p ^ 2 + (1 - p) ^ 2) ∧ p ^ 2 / (p ^ 2 + (1 - p) ^ 2) < 1 := by
  have hden : 0 < p ^ 2 + (1 - p) ^ 2 := sum_sq_one_sub_pos p
  refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_one hden).mpr ?_⟩
  · nlinarith [sq_nonneg (p - 1 / 2), mul_pos (show 0 < 1 - p by linarith)
      (show 0 < 2 * p - 1 by linarith)]
  · nlinarith [sq_pos_of_pos (show 0 < 1 - p by linarith)]

private lemma measureReal_pmf_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ j, Finite (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    (q : ∀ j, PMF (α j)) (A : ∀ j, Set (α j)) :
    (PMF.pi q).toMeasure.real {z | ∀ j, z j ∈ A j} = ∏ j : ι, (q j).toMeasure.real (A j) := by
  classical
  have _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  rw [measureReal_pmf_eq_sum]
  simp_rw [measureReal_pmf_eq_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : ∀ j, z j ∈ A j
  · have hleft : (if z ∈ {z | ∀ j, z j ∈ A j} then ((PMF.pi q) z).toReal else 0) =
        ((PMF.pi q) z).toReal := ite_eq_left_iff.mpr fun h ↦ absurd hz h
    have hprod : ∀ j, (if z j ∈ A j then (q j (z j)).toReal else 0) = (q j (z j)).toReal :=
      fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hz j) h
    rw [hleft, PMF.pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ (hprod j).symm
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hz
    have hleft : (if z ∈ {z | ∀ j, z j ∈ A j} then ((PMF.pi q) z).toReal else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hz
    have hzero : (∏ j : ι, if z j ∈ A j then (q j (z j)).toReal else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀)
    rw [hleft, hzero]

private lemma bsc2_pair_events_real (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let Q := (bscJointPMF 2 p hp0 hp1).toMeasure
    Q.real {u | pairParityAgree u.1 u.2 = true} = p ^ 2 + (1 - p) ^ 2 ∧
      Q.real {u | pairParityAgree u.1 u.2 = false} = 2 * p * (1 - p) ∧
      Q.real {u | u.1 0 = u.2 0 ∧ pairParityAgree u.1 u.2 = true} = p ^ 2 ∧
      Q.real {u | u.1 0 ≠ u.2 0 ∧ pairParityAgree u.1 u.2 = true} = (1 - p) ^ 2 := by
  classical
  intro Q
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [measureReal_pmf_eq_sum, Fintype.sum_prod_type]
    simp_rw [sum_fin_two_bool_pe, Fintype.sum_bool, toReal_bscJointPMF_two_apply]
    simp only [Set.mem_ofPred_eq, pairParityAgree, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true,
      decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false,
      not_false_eq_true, and_self, and_false, and_true, ↓reduceIte]
    ring

/-- Given the subset `S : Finset (Fin t)` of size-2 blocks whose parities agree under public
discussion, the retained top-bit agreements across `j : S` are conditionally independent and
identically distributed as `Bernoulli(p₁)` with `p₁ = p ^ 2 / (p ^ 2 + (1 - p) ^ 2)`. -/
theorem bsc2t_cond_keptBits_given_parityAgreeSet (t : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S : Finset (Fin t)) (c : S → Bool) :
    let P := (bscJointPMF (2 * t) p hp0.le hp1.le).toMeasure
    let E_S : Set ((Fin (2 * t) → Bool) × (Fin (2 * t) → Bool)) :=
      {ω | ∀ j : Fin t, blockParityAgree ω.1 ω.2 j = true ↔ j ∈ S}
    let E_c : Set ((Fin (2 * t) → Bool) × (Fin (2 * t) → Bool)) :=
      {ω | ∀ j : S, decide (ω.1 ⟨2 * j.1.val, by omega⟩ = ω.2 ⟨2 * j.1.val, by omega⟩) = c j}
    let p₁ := p ^ 2 / (p ^ 2 + (1 - p) ^ 2)
    P.real E_S = (p ^ 2 + (1 - p) ^ 2) ^ S.card * (2 * p * (1 - p)) ^ (t - S.card) ∧
      0 < P.real E_S ∧
      P.real (E_c ∩ E_S) / P.real E_S = ∏ j : S, (if c j = true then p₁ else 1 - p₁) := by
  classical
  intro P E_S E_c p₁
  let π : ((Fin (2 * t) → Bool) × (Fin (2 * t) → Bool)) →
      (Fin t → (Fin 2 → Bool) × (Fin 2 → Bool)) := fun ω j ↦ (blockPair ω.1 j, blockPair ω.2 j)
  have hmap : P.map π = (PMF.pi (fun _ : Fin t ↦ bscJointPMF 2 p hp0.le hp1.le)).toMeasure := by
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, bsc2t_blockPair_pi]
  obtain ⟨h_agree, h_disagree, h_top_eq, h_top_ne⟩ := bsc2_pair_events_real p hp0.le hp1.le
  let A_S : Fin t → Set ((Fin 2 → Bool) × (Fin 2 → Bool)) := fun j ↦
    if j ∈ S then {u | pairParityAgree u.1 u.2 = true} else {u | pairParityAgree u.1 u.2 = false}
  have hES_pre : E_S = π ⁻¹' {z | ∀ j : Fin t, z j ∈ A_S j} := by
    ext ω
    simp only [E_S, Set.mem_ofPred_eq, Set.mem_preimage, A_S]
    refine forall_congr' fun j ↦ ?_
    change (pairParityAgree (blockPair ω.1 j) (blockPair ω.2 j) = true ↔ j ∈ S) ↔ _
    dsimp only [π]
    by_cases hj : j ∈ S <;>
      cases hpar : pairParityAgree (blockPair ω.1 j) (blockPair ω.2 j) <;> simp [hj, hpar]
  have hES_prod : P.real E_S =
      ∏ j : Fin t, (if j ∈ S then p ^ 2 + (1 - p) ^ 2 else 2 * p * (1 - p)) := by
    rw [hES_pre, Measure.real, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      hmap, ← Measure.real, measureReal_pmf_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp only [A_S, hj, ↓reduceIte]; exact h_agree
    · simp only [A_S, hj, ↓reduceIte]; exact h_disagree
  have hES_eq : P.real E_S =
      (p ^ 2 + (1 - p) ^ 2) ^ S.card * (2 * p * (1 - p)) ^ (t - S.card) := by
    rw [hES_prod, ← Finset.prod_sdiff (Finset.subset_univ S)]
    have h1 : (∏ j ∈ Finset.univ \ S, if j ∈ S then p ^ 2 + (1 - p) ^ 2 else 2 * p * (1 - p)) =
        (2 * p * (1 - p)) ^ (t - S.card) := by
      have hc : ∀ j ∈ Finset.univ \ S,
          (if j ∈ S then p ^ 2 + (1 - p) ^ 2 else 2 * p * (1 - p)) = 2 * p * (1 - p) :=
        fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hj).2
      rw [Finset.prod_congr rfl hc, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have h2 : (∏ j ∈ S, if j ∈ S then p ^ 2 + (1 - p) ^ 2 else 2 * p * (1 - p)) =
        (p ^ 2 + (1 - p) ^ 2) ^ S.card := by
      have hc : ∀ j ∈ S,
          (if j ∈ S then p ^ 2 + (1 - p) ^ 2 else 2 * p * (1 - p)) = p ^ 2 + (1 - p) ^ 2 :=
        fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    rw [h1, h2, mul_comm]
  have hS_pos : 0 < p ^ 2 + (1 - p) ^ 2 := sum_sq_one_sub_pos p
  have h2pq_pos : 0 < 2 * p * (1 - p) := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  have hES_pos : 0 < P.real E_S := by
    rw [hES_eq]
    positivity
  let A_cS : Fin t → Set ((Fin 2 → Bool) × (Fin 2 → Bool)) := fun j ↦
    if h : j ∈ S then
      {u | decide (u.1 0 = u.2 0) = c ⟨j, h⟩ ∧ pairParityAgree u.1 u.2 = true}
    else {u | pairParityAgree u.1 u.2 = false}
  have hEcS_pre : E_c ∩ E_S = π ⁻¹' {z | ∀ j : Fin t, z j ∈ A_cS j} := by
    ext ω
    simp only [Set.mem_inter_iff, E_c, E_S, Set.mem_ofPred_eq, Set.mem_preimage, A_cS]
    constructor
    · rintro ⟨hc, hS⟩ j
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceDIte, Set.mem_ofPred_eq]
        exact ⟨hc ⟨j, hj⟩, (hS j).mpr hj⟩
      · simp only [hj, ↓reduceDIte, Set.mem_ofPred_eq]
        cases hpar : pairParityAgree (blockPair ω.1 j) (blockPair ω.2 j)
        · rfl
        · exact False.elim (hj ((hS j).mp hpar))
    · intro hz
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hzj := hz j.1
        simp only [j.2, ↓reduceDIte, Set.mem_ofPred_eq] at hzj
        exact hzj.1
      · have hzj := hz j
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceDIte, Set.mem_ofPred_eq] at hzj
          exact ⟨fun _ ↦ hj, fun _ ↦ hzj.2⟩
        · simp only [hj, ↓reduceDIte, Set.mem_ofPred_eq] at hzj
          dsimp only [π] at hzj
          change pairParityAgree (blockPair ω.1 j) (blockPair ω.2 j) = true ↔ j ∈ S
          exact ⟨fun h ↦ by rw [h] at hzj; exact Bool.noConfusion hzj, fun h ↦ absurd h hj⟩
  have hEcS_prod : P.real (E_c ∩ E_S) =
      ∏ j : Fin t,
        if h : j ∈ S then (if c ⟨j, h⟩ =
          true then p ^ 2 else (1 - p) ^ 2) else 2 * p * (1 - p) := by
    rw [hEcS_pre, Measure.real,
      ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      hmap, ← Measure.real, measureReal_pmf_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp only [A_cS, hj, ↓reduceDIte]
      cases hc : c ⟨j, hj⟩
      · have hset : {u : (Fin 2 → Bool) × (Fin 2 → Bool) |
            decide (u.1 0 = u.2 0) = false ∧ pairParityAgree u.1 u.2 = true} =
            {u | u.1 0 ≠ u.2 0 ∧ pairParityAgree u.1 u.2 = true} := by
          ext u; simp
        rw [hset]; exact h_top_ne
      · have hset : {u : (Fin 2 → Bool) × (Fin 2 → Bool) |
            decide (u.1 0 = u.2 0) = true ∧ pairParityAgree u.1 u.2 = true} =
            {u | u.1 0 = u.2 0 ∧ pairParityAgree u.1 u.2 = true} := by
          ext u; simp
        rw [hset]; exact h_top_eq
    · simp only [A_cS, hj, ↓reduceDIte]; exact h_disagree
  refine ⟨hES_eq, hES_pos, ?_⟩
  rw [hEcS_prod, hES_prod, ← Finset.prod_div_distrib]
  have hterm : ∀ j : Fin t,
      (if h : j ∈ S then (if c ⟨j, h⟩ = true then p ^ 2 else (1 - p) ^ 2) else 2 * p * (1 - p)) /
        (if j ∈ S then p ^ 2 + (1 - p) ^ 2 else 2 * p * (1 - p)) =
      if h : j ∈ S then (if c ⟨j, h⟩ = true then p₁ else 1 - p₁) else 1 := fun j ↦ by
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      cases hc : c ⟨j, hj⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, p₁]
        field_simp [hS_pos.ne']
        ring
      · simp only [↓reduceIte, p₁]
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      exact div_self h2pq_pos.ne'
  simp_rw [hterm]
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hrest : (∏ j ∈ Finset.univ \ S,
      if h : j ∈ S then (if c ⟨j, h⟩ = true then p₁ else 1 - p₁) else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hj).2
  rw [hrest, one_mul, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hjS : j.1 ∈ S := j.2
  simp only [hjS, ↓reduceDIte]

end BlockTwoParityExchange

section GeneralBlockParityExchange

/-- The `j`-th contiguous sub-block of size `s` extracted from a binary word of length `s * m`. -/
@[expose] def subBlock {s m : ℕ} (x : Fin (s * m) → Bool) (j : Fin m) : Fin s → Bool :=
  fun r ↦ x ⟨s * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩

/-- Definitional unfolding of `subBlock`. -/
lemma subBlock_def {s m : ℕ} (x : Fin (s * m) → Bool) (j : Fin m) :
    subBlock x j = fun r ↦ x ⟨s * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩ := rfl

/-- Coordinate evaluation of `subBlock`. -/
@[simp]
theorem subBlock_apply {s m : ℕ} (x : Fin (s * m) → Bool) (j : Fin m) (r : Fin s) :
    subBlock x j r = x ⟨s * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩ := rfl

private def subBlockIndexEquiv (s m : ℕ) : Fin m × Fin s ≃ Fin (s * m) where
  toFun p := ⟨s * p.1.val + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun i :=
    (⟨i.val / s, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
     ⟨i.val % s, Nat.mod_lt i.val (by
       by_cases hs : s = 0
       · subst hs; exact Fin.elim0 (Fin.cast (Nat.zero_mul m) i)
       · exact Nat.pos_of_ne_zero hs)⟩)
  left_inv p := by
    have hs : 0 < s := Fin.pos p.2
    ext
    · dsimp only
      rw [Nat.mul_add_div hs, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    ext
    dsimp only
    exact Nat.div_add_mod i.val s

private def subBlockEquiv (s m : ℕ) :
    ((Fin (s * m) → Bool) × (Fin (s * m) → Bool)) ≃
      (Fin m → (Fin s → Bool) × (Fin s → Bool)) where
  toFun ω j := (subBlock ω.1 j, subBlock ω.2 j)
  invFun z :=
    (fun i ↦ (z ((subBlockIndexEquiv s m).symm i).1).1 ((subBlockIndexEquiv s m).symm i).2,
     fun i ↦ (z ((subBlockIndexEquiv s m).symm i).1).2 ((subBlockIndexEquiv s m).symm i).2)
  left_inv ω := by
    have hcoord : ∀ (f : Fin (s * m) → Bool) (i : Fin (s * m)),
        subBlock f ((subBlockIndexEquiv s m).symm i).1 ((subBlockIndexEquiv s m).symm i).2 =
          f i := fun f i ↦ by
      rw [subBlock_apply]
      congr 1
      exact (subBlockIndexEquiv s m).apply_symm_apply i
    ext i <;> exact hcoord _ i
  right_inv z := by
    ext j r <;> dsimp only <;> rw [subBlock_apply] <;>
      have hidx : (subBlockIndexEquiv s m).symm
          ⟨s * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩ = (j, r) :=
        (subBlockIndexEquiv s m).symm_apply_eq.mpr rfl
    · rw [hidx]
    · rw [hidx]

private lemma bsc_subBlock_pi (s m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bscJointPMF (s * m) p hp0 hp1).map
        (fun ω : (Fin (s * m) → Bool) × (Fin (s * m) → Bool) ↦
          fun j : Fin m ↦ (subBlock ω.1 j, subBlock ω.2 j)) =
      PMF.pi (fun _ : Fin m ↦ bscJointPMF s p hp0 hp1) := by
  change (bscJointPMF (s * m) p hp0 hp1).map (subBlockEquiv s m) = _
  ext z
  rw [PMF.map_apply, tsum_eq_single ((subBlockEquiv s m).symm z)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    set ω := (subBlockEquiv s m).symm z
    have hω : ∀ j : Fin m, subBlock ω.1 j = (z j).1 ∧ subBlock ω.2 j = (z j).2 := fun j ↦
      Prod.mk.inj (congrFun ((subBlockEquiv s m).apply_symm_apply z) j)
    rw [bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply, PMF.pi_apply,
      PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      PMF.pi_apply]
    have hcard :
        ((2 ^ (s * m) : ℕ) : ℝ≥0∞)⁻¹ = ∏ _ : Fin m, (((2 ^ s : ℕ) : ℝ≥0∞)⁻¹) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
        Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rw [hcard, ← (subBlockIndexEquiv s m).prod_comp, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply,
      PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ← (hω j).1, ← (hω j).2]
    rfl
  · intro ω' hω'
    have hne : z ≠ subBlockEquiv s m ω' := fun h ↦
      hω' ((subBlockEquiv s m).symm_apply_eq.mpr h).symm
    simp [hne]

private lemma bsc_subBlock_marginal (s m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin m) :
    (bscJointPMF (s * m) p hp0 hp1).map
        (fun ω : (Fin (s * m) → Bool) × (Fin (s * m) → Bool) ↦
          (subBlock ω.1 j, subBlock ω.2 j)) =
      bscJointPMF s p hp0 hp1 := by
  have h1 := congrArg
    (fun q ↦ q.map (fun z : Fin m → (Fin s → Bool) × (Fin s → Bool) ↦ z j))
    (bsc_subBlock_pi s m p hp0 hp1)
  rw [PMF.map_comp, map_eval_pi_pe] at h1
  exact h1

private lemma boolVecParity_cons_pe {k : ℕ} (b : Bool) (y : Fin k → Bool) :
    boolVecParity (Fin.cons b y) = (b != boolVecParity y) := by
  let S := Finset.univ.filter fun j : Fin k ↦ y j = true
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective k⟩
  cases b
  · have hf : (Finset.univ.filter fun i : Fin (k + 1) ↦
        (Fin.cons false y : Fin (k + 1) → Bool) i = true) = S.map emb := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [S, emb]
    simp [boolVecParity_def, hf, S]
  · have h0 : (0 : Fin (k + 1)) ∉ S.map emb := by simp [emb]
    have hf : (Finset.univ.filter fun i : Fin (k + 1) ↦
        (Fin.cons true y : Fin (k + 1) → Bool) i = true) = insert 0 (S.map emb) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [S, emb]
    rw [boolVecParity_def, hf, Finset.card_insert_of_notMem h0, Finset.card_map, boolVecParity_def]
    change decide ((S.card + 1) % 2 = 1) = (true != decide (S.card % 2 = 1))
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;> simp [h, Nat.add_mod]

private def headTailEquiv (k : ℕ) :
    ((Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) ≃
      (Bool × Bool) × ((Fin k → Bool) × (Fin k → Bool)) where
  toFun u := ((u.1 0, u.2 0), (Fin.tail u.1, Fin.tail u.2))
  invFun w := (Fin.cons w.1.1 w.2.1, Fin.cons w.1.2 w.2.2)
  left_inv u := Prod.ext (Fin.cons_self_tail u.1) (Fin.cons_self_tail u.2)
  right_inv _ := rfl

private lemma toReal_bscJointPMF_succ (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b₁ b₂ : Bool) (v : (Fin k → Bool) × (Fin k → Bool)) :
    (bscJointPMF (k + 1) p hp0 hp1 (Fin.cons b₁ v.1, Fin.cons b₂ v.2)).toReal =
      ((if b₂ = b₁ then p else 1 - p) / 2) * (bscJointPMF k p hp0 hp1 v).toReal := by
  rw [bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply, PMF.pi_apply,
    PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fin.prod_univ_succ, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_bscChannel_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
    mul_inv, ENNReal.toReal_prod, bscJointPMF_def, channelJointPMF_apply, dmcExtend_apply,
    PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.toReal_prod]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hprod :
      (∏ i : Fin k, (bscChannel p hp0 hp1 (v.1 i) (v.2 i)).toReal) =
        ∏ i : Fin k, (if v.2 i = v.1 i then p else 1 - p) :=
    Finset.prod_congr rfl fun i _ ↦ toReal_bscChannel_apply p hp0 hp1 (v.1 i) (v.2 i)
  rw [hprod]
  ring

private lemma bsc_succ_headTail_real (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (R : (Bool × Bool) → ((Fin k → Bool) × (Fin k → Bool)) → Prop) :
    (bscJointPMF (k + 1) p hp0 hp1).toMeasure.real
        {u | R (u.1 0, u.2 0) (Fin.tail u.1, Fin.tail u.2)} =
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        ((if b₂ = b₁ then p else 1 - p) / 2) *
          (bscJointPMF k p hp0 hp1).toMeasure.real {v | R (b₁, b₂) v} := by
  classical
  rw [measureReal_pmf_eq_sum, ← (headTailEquiv k).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [measureReal_pmf_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have heq : (headTailEquiv k).symm ((b₁, b₂), v) = (Fin.cons b₁ v.1, Fin.cons b₂ v.2) := rfl
  rw [heq]
  simp only [Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons]
  by_cases hR : R (b₁, b₂) v
  · simp only [hR, ↓reduceIte, toReal_bscJointPMF_succ]
  · simp [hR]

private lemma bsc_parityAgree_prob_fin (s : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bscJointPMF s p hp0 hp1).toMeasure.real {u | boolVecParity u.1 = boolVecParity u.2} =
      (1 + (2 * p - 1) ^ s) / 2 := by
  induction s with
  | zero =>
    rw [measureReal_pmf_eq_sum]
    have hset : ∀ u : (Fin 0 → Bool) × (Fin 0 → Bool),
        (if u ∈ {u | boolVecParity u.1 = boolVecParity u.2} then
          (bscJointPMF 0 p hp0 hp1 u).toReal else 0) = (bscJointPMF 0 p hp0 hp1 u).toReal :=
      fun u ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h
    simp_rw [hset]
    rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
      ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
    norm_num
  | succ k ih =>
    have hset : {u : (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) |
        boolVecParity u.1 = boolVecParity u.2} =
        {u | (u.1 0 != boolVecParity (Fin.tail u.1)) =
          (u.2 0 != boolVecParity (Fin.tail u.2))} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      conv_lhs => rw [← Fin.cons_self_tail u.1, ← Fin.cons_self_tail u.2,
        boolVecParity_cons_pe, boolVecParity_cons_pe]
    rw [hset, bsc_succ_headTail_real k p hp0 hp1
      (fun b v ↦ (b.1 != boolVecParity v.1) = (b.2 != boolVecParity v.2))]
    simp_rw [Fintype.sum_bool]
    have hdis : (bscJointPMF k p hp0 hp1).toMeasure.real
        {v | boolVecParity v.1 ≠ boolVecParity v.2} =
        1 - (bscJointPMF k p hp0 hp1).toMeasure.real
          {v | boolVecParity v.1 = boolVecParity v.2} := by
      classical
      rw [measureReal_pmf_eq_sum, measureReal_pmf_eq_sum]
      have htot : (∑ v : (Fin k → Bool) × (Fin k → Bool),
          (bscJointPMF k p hp0 hp1 v).toReal) = 1 := by
        rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
          ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
      have hsplit : (∑ v : (Fin k → Bool) × (Fin k → Bool),
          (if v ∈ {v | boolVecParity v.1 ≠ boolVecParity v.2} then
            (bscJointPMF k p hp0 hp1 v).toReal else 0)) +
          (∑ v : (Fin k → Bool) × (Fin k → Bool),
          (if v ∈ {v | boolVecParity v.1 = boolVecParity v.2} then
            (bscJointPMF k p hp0 hp1 v).toReal else 0)) = 1 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ v : (Fin k → Bool) × (Fin k → Bool),
            (if v ∈ {v | boolVecParity v.1 ≠ boolVecParity v.2} then
              (bscJointPMF k p hp0 hp1 v).toReal else 0) +
            (if v ∈ {v | boolVecParity v.1 = boolVecParity v.2} then
              (bscJointPMF k p hp0 hp1 v).toReal else 0) =
            (bscJointPMF k p hp0 hp1 v).toReal := fun v ↦ by
          by_cases hv : boolVecParity v.1 = boolVecParity v.2 <;> simp [hv]
        simp_rw [h1, htot]
      linarith
    have hff : {v : (Fin k → Bool) × (Fin k → Bool) |
        (false != boolVecParity v.1) = (false != boolVecParity v.2)} =
        {v | boolVecParity v.1 = boolVecParity v.2} := by ext v; simp
    have htt : {v : (Fin k → Bool) × (Fin k → Bool) |
        (true != boolVecParity v.1) = (true != boolVecParity v.2)} =
        {v | boolVecParity v.1 = boolVecParity v.2} := by ext v; simp
    have hft : {v : (Fin k → Bool) × (Fin k → Bool) |
        (false != boolVecParity v.1) = (true != boolVecParity v.2)} =
        {v | boolVecParity v.1 ≠ boolVecParity v.2} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      cases boolVecParity v.1 <;> cases boolVecParity v.2 <;> decide
    have htf : {v : (Fin k → Bool) × (Fin k → Bool) |
        (true != boolVecParity v.1) = (false != boolVecParity v.2)} =
        {v | boolVecParity v.1 ≠ boolVecParity v.2} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      cases boolVecParity v.1 <;> cases boolVecParity v.2 <;> decide
    rw [hff, htt, hft, htf, hdis, ih]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    rw [pow_succ]
    ring

private lemma bsc_topBitAgree_and_parityAgree_prob (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bscJointPMF (k + 1) p hp0 hp1).toMeasure.real
        {u | u.1 0 = u.2 0 ∧ boolVecParity u.1 = boolVecParity u.2} =
      p * ((1 + (2 * p - 1) ^ k) / 2) := by
  have hset : {u : (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) |
      u.1 0 = u.2 0 ∧ boolVecParity u.1 = boolVecParity u.2} =
      {u | u.1 0 = u.2 0 ∧
        (u.1 0 != boolVecParity (Fin.tail u.1)) = (u.2 0 != boolVecParity (Fin.tail u.2))} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    conv_lhs => rw [← Fin.cons_self_tail u.1, ← Fin.cons_self_tail u.2,
      boolVecParity_cons_pe, boolVecParity_cons_pe]
    simp only [Fin.cons_zero]
  rw [hset, bsc_succ_headTail_real k p hp0 hp1
    (fun b v ↦ b.1 = b.2 ∧ (b.1 != boolVecParity v.1) = (b.2 != boolVecParity v.2))]
  simp_rw [Fintype.sum_bool]
  have hff : {v : (Fin k → Bool) × (Fin k → Bool) |
      True ∧ (false != boolVecParity v.1) = (false != boolVecParity v.2)} =
      {v | boolVecParity v.1 = boolVecParity v.2} := by ext v; simp
  have htt : {v : (Fin k → Bool) × (Fin k → Bool) |
      True ∧ (true != boolVecParity v.1) = (true != boolVecParity v.2)} =
      {v | boolVecParity v.1 = boolVecParity v.2} := by ext v; simp
  have hft : {v : (Fin k → Bool) × (Fin k → Bool) |
      false = true ∧ (false != boolVecParity v.1) = (true != boolVecParity v.2)} = ∅ := by
    ext v; simp
  have htf : {v : (Fin k → Bool) × (Fin k → Bool) |
      true = false ∧ (true != boolVecParity v.1) = (false != boolVecParity v.2)} = ∅ := by
    ext v; simp
  rw [hff, htt, hft, htf]
  simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    measureReal_empty, mul_zero, add_zero, zero_add, bsc_parityAgree_prob_fin]
  ring

/-- In a sub-block of size `s` under `bscJointPMF (s * m) p hp0 hp1`, the parities of the `j`-th
sub-blocks agree with probability `(1 + (2 * p - 1) ^ s) / 2`. -/
theorem bscBlock_parityAgree_prob (s m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin m) :
    let P := (bscJointPMF (s * m) p hp0 hp1).toMeasure
    P.real {ω | boolVecParity (subBlock ω.1 j) = boolVecParity (subBlock ω.2 j)} =
      (1 + (2 * p - 1) ^ s) / 2 := by
  intro P
  let π : ((Fin (s * m) → Bool) × (Fin (s * m) → Bool)) →
      ((Fin s → Bool) × (Fin s → Bool)) := fun ω ↦ (subBlock ω.1 j, subBlock ω.2 j)
  have hpre : {ω | boolVecParity (subBlock ω.1 j) = boolVecParity (subBlock ω.2 j)} =
      π ⁻¹' {u | boolVecParity u.1 = boolVecParity u.2} := rfl
  have hmap : P.map π = (bscJointPMF s p hp0 hp1).toMeasure := by
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, bsc_subBlock_marginal]
  rw [hpre, Measure.real, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    hmap, ← Measure.real, bsc_parityAgree_prob_fin]

/-- For sub-blocks of size `s ≥ 1` (`n = s * m`), the sub-block parity agreement probability is
`(1 + (2 * p - 1) ^ s) / 2`, and conditional on sub-block parity agreement, the retained first
bits `ω.1 ⟨s * j, _⟩` and `ω.2 ⟨s * j, _⟩` agree with probability
`(p * ((1 + (2 * p - 1) ^ (s - 1)) / 2)) / ((1 + (2 * p - 1) ^ s) / 2)`. -/
theorem bscBlock_cond_topBitAgree_given_parityAgree (s m : ℕ) (hs : 1 ≤ s) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin m) :
    let P := (bscJointPMF (s * m) p hp0 hp1).toMeasure
    P.real {ω | boolVecParity (subBlock ω.1 j) = boolVecParity (subBlock ω.2 j)} =
        (1 + (2 * p - 1) ^ s) / 2 ∧
      P.real {ω | ω.1 ⟨s * j.val, by nlinarith [j.isLt, hs]⟩ =
            ω.2 ⟨s * j.val, by nlinarith [j.isLt, hs]⟩ ∧
          boolVecParity (subBlock ω.1 j) = boolVecParity (subBlock ω.2 j)} /
        P.real {ω | boolVecParity (subBlock ω.1 j) = boolVecParity (subBlock ω.2 j)} =
        (p * ((1 + (2 * p - 1) ^ (s - 1)) / 2)) / ((1 + (2 * p - 1) ^ s) / 2) := by
  intro P
  have hden := bscBlock_parityAgree_prob s m p hp0 hp1 j
  dsimp only at hden
  refine ⟨hden, ?_⟩
  rw [hden]
  congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simp only [Nat.succ_sub_one]
  let π : ((Fin ((k + 1) * m) → Bool) × (Fin ((k + 1) * m) → Bool)) →
      ((Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) := fun ω ↦ (subBlock ω.1 j, subBlock ω.2 j)
  have hpre : {ω | ω.1 ⟨(k + 1) * j.val, by nlinarith [j.isLt, hs]⟩ =
        ω.2 ⟨(k + 1) * j.val, by nlinarith [j.isLt, hs]⟩ ∧
      boolVecParity (subBlock ω.1 j) = boolVecParity (subBlock ω.2 j)} =
      π ⁻¹' {u | u.1 0 = u.2 0 ∧ boolVecParity u.1 = boolVecParity u.2} := rfl
  have hmap : P.map π = (bscJointPMF (k + 1) p hp0 hp1).toMeasure := by
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, bsc_subBlock_marginal]
  rw [hpre, Measure.real, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    hmap, ← Measure.real, bsc_topBitAgree_and_parityAgree_prob]

/-- For sub-block size `s ≥ 2` and `1 / 2 < p < 1`, one step of size-`s` parity-exchange
distillation strictly increases the bit-agreement probability toward `1`:
`p < (p * ((1 + (2 * p - 1) ^ (s - 1)) / 2)) / ((1 + (2 * p - 1) ^ s) / 2) < 1`. -/
theorem bscBlock_distill_prob_strictMono {s : ℕ} (hs : 2 ≤ s) {p : ℝ}
    (hp_half : 1 / 2 < p) (hp_one : p < 1) :
    p < (p * ((1 + (2 * p - 1) ^ (s - 1)) / 2)) / ((1 + (2 * p - 1) ^ s) / 2) ∧
      (p * ((1 + (2 * p - 1) ^ (s - 1)) / 2)) / ((1 + (2 * p - 1) ^ s) / 2) < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hs1 : 2 + k - 1 = k + 1 := by omega
  have hs2 : 2 + k = k + 2 := by omega
  rw [hs1, hs2]
  set r : ℝ := 2 * p - 1
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hp0 : 0 < p := by linarith
  have hrk_pos : 0 < r ^ (k + 1) := pow_pos hr0 (k + 1)
  have hrk_lt : r ^ (k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hden : 0 < (1 + r ^ (k + 2)) / 2 := by
    have : 0 < r ^ (k + 2) := pow_pos hr0 (k + 2)
    linarith
  refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_one hden).mpr ?_⟩
  · have hdiff :
        p * ((1 + r ^ (k + 1)) / 2) - p * ((1 + r ^ (k + 2)) / 2) =
          p * r ^ (k + 1) * (1 - r) / 2 := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      ring
    have hpos : 0 < p * r ^ (k + 1) * (1 - r) / 2 := by
      have : 0 < 1 - r := sub_pos.mpr hr1
      positivity
    linarith
  · have hp_eq : p = (1 + r) / 2 := by dsimp [r]; ring
    have hdiff :
        (1 + r ^ (k + 2)) / 2 - p * ((1 + r ^ (k + 1)) / 2) =
          (1 - r) * (1 - r ^ (k + 1)) / 4 := by
      rw [hp_eq, show k + 2 = (k + 1) + 1 by omega, pow_succ]
      ring
    have hpos : 0 < (1 - r) * (1 - r ^ (k + 1)) / 4 := by
      have h1 : 0 < 1 - r := sub_pos.mpr hr1
      have h2 : 0 < 1 - r ^ (k + 1) := sub_pos.mpr hrk_lt
      positivity
    linarith

end GeneralBlockParityExchange

section InformationWastage

/-- Information wastage $W = \frac{n}{2}\bigl(1 - H_2(p^2 + q^2)\bigr)$ after one block-size 2
parity-exchange distillation round on $n$ bits with agreement probability $p$ ($q = 1 - p$). -/
@[expose] def parityExchangeWastage (n : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) / 2) * (1 - Real.qaryEntropyBase 2 (p ^ 2 + (1 - p) ^ 2))

/-- Definitional unfolding of `parityExchangeWastage`. -/
lemma parityExchangeWastage_def (n : ℕ) (p : ℝ) :
    parityExchangeWastage n p =
      ((n : ℝ) / 2) * (1 - Real.qaryEntropyBase 2 (p ^ 2 + (1 - p) ^ 2)) := rfl

/-- Exact information wastage identity (Section 6, lines 802–814): the total initial secret-key
capacity $n(1 - H_2(p))$ decomposes into the remnant capacity after one block-size 2 parity
exchange plus `parityExchangeWastage n p`. -/
theorem parityExchange_wastage_identity (n : ℕ) (p : ℝ) :
    let q := 1 - p
    (n : ℝ) * (1 - Real.qaryEntropyBase 2 p) =
      ((n : ℝ) / 2) * (p ^ 2 + q ^ 2) *
          (1 - Real.qaryEntropyBase 2 (p ^ 2 / (p ^ 2 + q ^ 2))) +
        parityExchangeWastage n p := by
  intro q
  have hid := first_new_identity_real p
  dsimp only at hid
  have h1m : 1 - (p ^ 2 + q ^ 2) = 2 * p * q := by dsimp [q]; ring
  have h2 : 2 * (1 - Real.qaryEntropyBase 2 p) =
      (p ^ 2 + q ^ 2) * (1 - Real.qaryEntropyBase 2 (p ^ 2 / (p ^ 2 + q ^ 2))) +
        (1 - Real.qaryEntropyBase 2 (p ^ 2 + q ^ 2)) := by linarith
  rw [parityExchangeWastage_def]
  have hscaled := congrArg (fun x ↦ ((n : ℝ) / 2) * x) h2
  linarith

/-- For `0 ≤ p ≤ 1`, `parityExchangeWastage n p` is nonnegative and vanishes iff `n = 0` or
`p = 1 / 2`. -/
theorem parityExchangeWastage_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ parityExchangeWastage n p ∧ (parityExchangeWastage n p = 0 ↔ n = 0 ∨ p = 1 / 2) := by
  set s := p ^ 2 + (1 - p) ^ 2
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by nlinarith
  have hle : Real.qaryEntropyBase 2 s ≤ 1 := by
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
      div_le_one log_two_pos_pe]
    exact Real.binEntropy_le_log_two
  have heq_half : Real.qaryEntropyBase 2 s = 1 ↔ p = 1 / 2 := by
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
      div_eq_one_iff_eq log_two_ne_zero_pe, Real.binEntropy_eq_log_two]
    constructor
    · intro h
      have hs' : p ^ 2 + (1 - p) ^ 2 = 1 / 2 := by simpa [s] using h
      have hsq : (p - 1 / 2) ^ 2 = 0 := by
        linarith [show p ^ 2 + (1 - p) ^ 2 = 2 * (p - 1 / 2) ^ 2 + 1 / 2 by ring]
      linarith [sq_eq_zero_iff.mp hsq]
    · intro hp
      subst hp
      norm_num [s]
  rw [parityExchangeWastage_def]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hle), ?_⟩
  rw [mul_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    heq_half]
  norm_num

end InformationWastage

end Papers.arxiv_2102_12692

end
