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
# Two-Variable Addition Formula and Iterated Dyadic Series

Two-variable addition formula for the binary Shannon entropy function $h(p) = H(p, 1 - p)$,
derived from the general $n$-variable inhomogeneous product-channel addition formula
`inhomogBsc_parity_addition_formula` in `Papers/arxiv-2102.12692/BlockParityIdentities.lean`,
together with the iterated dyadic series expansion of $h(p)$ (`BruenNewIdentities.tex`,
`arXiv:2102.12692v1`). All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2102.12692».qaryEntropyBase_two_add_formula`.
- `Papers.«arxiv-2102.12692».dyadicStep`, `Papers.«arxiv-2102.12692».dyadicStep_def`,
  `Papers.«arxiv-2102.12692».dyadicIter`, `Papers.«arxiv-2102.12692».dyadicIter_zero`,
  `Papers.«arxiv-2102.12692».dyadicIter_succ`, `Papers.«arxiv-2102.12692».dyadicWeight`,
  `Papers.«arxiv-2102.12692».dyadicWeight_zero`, `Papers.«arxiv-2102.12692».dyadicWeight_succ`,
  `Papers.«arxiv-2102.12692».dyadicTerm`, `Papers.«arxiv-2102.12692».dyadicTerm_def`.
- `Papers.«arxiv-2102.12692».qaryEntropyBase_two_dyadic_partial_sum`.
- `Papers.«arxiv-2102.12692».hasSum_qaryEntropyBase_two_dyadic`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`):
- Abstract & Section 1 (lines 55–60, 115–123): `dyadicStep`, `dyadicIter`, `dyadicWeight`,
  `dyadicTerm`, `qaryEntropyBase_two_dyadic_partial_sum`, `hasSum_qaryEntropyBase_two_dyadic`.
- Section 5, Addition Formulas (lines 695–706): `qaryEntropyBase_two_add_formula` (specializing
  the general $n$-variable addition formula `inhomogBsc_parity_addition_formula` proved in
  `Papers/arxiv-2102.12692/BlockParityIdentities.lean` for lines 707–710).

## Formalization notes

None in Section 5 or the Abstract/Introduction series expansion.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory

private lemma sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) = ∑ x₀ : Bool, ∑ x₁ : Bool, f ![x₀, x₁] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun q ↦ ![q.1, q.2], invFun := fun w ↦ (w 0, w 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl,
      right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

section AdditionFormulas

/-- Two-variable addition formula for the binary entropy function $h(p) = H(p, 1 - p)$
(Section 5 of `BruenNewIdentities.tex`), derived from the product of two binary symmetric
channels with success probabilities $p_1, p_2 \in [0, 1]$ ($q_1 = 1 - p_1$, $q_2 = 1 - p_2$):
$$h(p_1) + h(p_2) = h(p_1 p_2 + q_1 q_2) +
(p_1 p_2 + q_1 q_2)\, h\!\left(\frac{p_1 p_2}{p_1 p_2 + q_1 q_2}\right) +
(p_1 q_2 + p_2 q_1)\, h\!\left(\frac{p_1 q_2}{p_1 q_2 + p_2 q_1}\right).$$ -/
theorem qaryEntropyBase_two_add_formula {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    let q₁ := 1 - p₁
    let q₂ := 1 - p₂
    Real.qaryEntropyBase 2 p₁ + Real.qaryEntropyBase 2 p₂ =
      Real.qaryEntropyBase 2 (p₁ * p₂ + q₁ * q₂) +
        (p₁ * p₂ + q₁ * q₂) * Real.qaryEntropyBase 2 ((p₁ * p₂) / (p₁ * p₂ + q₁ * q₂)) +
        (p₁ * q₂ + p₂ * q₁) * Real.qaryEntropyBase 2 ((p₁ * q₂) / (p₁ * q₂ + p₂ * q₁)) := by
  intro q₁ q₂
  let pVec : Fin 2 → ℝ := ![p₁, p₂]
  have hpVec : ∀ i : Fin 2, 0 ≤ pVec i ∧ pVec i ≤ 1 := fun i ↦ by
    fin_cases i <;> exact ⟨‹_›, ‹_›⟩
  have hadd := inhomogBsc_parity_addition_formula pVec hpVec
  dsimp only at hadd
  rw [Fin.sum_univ_two] at hadd
  have hp0 : pVec 0 = p₁ := rfl
  have hp1 : pVec 1 = p₂ := rfl
  rw [hp0, hp1] at hadd
  have hyz_prob : ∀ (y : Fin 2 → Bool) (z : Bool),
      (inhomogBscJointPMF pVec hpVec).toMeasure.real
        ((fun ω : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y}) =
        (1 / 2 : ℝ) ^ 2 *
          (if z = boolVecParity y then p₁ * p₂ + q₁ * q₂ else 1 - (p₁ * p₂ + q₁ * q₂)) := by
    intro y z
    have hev : ((fun ω : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
        Prod.snd ⁻¹' {y}) = {ω | boolVecParity ω.1 = z ∧ ω.2 = y} := by
      ext ω; simp
    obtain ⟨y0, y1, rfl⟩ : ∃ a b : Bool, y = ![a, b] :=
      ⟨y 0, y 1, by ext i; fin_cases i <;> rfl⟩
    rw [hev, inhomogBsc_real_set, Fintype.sum_prod_type]
    simp_rw [sum_fin_two_bool, Fintype.sum_bool]
    simp only [Set.mem_ofPred_eq, boolVecParity_two, Fin.prod_univ_two, pVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    cases y0 <;> cases y1 <;> cases z <;> simp <;> dsimp [q₁, q₂] <;> ring
  have hZY :=
    inhomogBsc_condEntropy_parity_given_output_eq pVec hpVec (p₁ * p₂ + q₁ * q₂) hyz_prob
  have hyz_prob' : ∀ (y : Fin 2 → Bool) (z : Bool),
      (inhomogBscJointPMF pVec hpVec).toMeasure.real
        ((fun ω : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ boolVecParity ω.1) ⁻¹' {z} ∩
          Prod.snd ⁻¹' {y}) =
        if z = boolVecParity y then (p₁ * p₂ + q₁ * q₂) / 4 else (p₁ * q₂ + p₂ * q₁) / 4 := by
    intro y z
    rw [hyz_prob y z]
    have hcomp : 1 - (p₁ * p₂ + q₁ * q₂) = p₁ * q₂ + p₂ * q₁ := by dsimp [q₁, q₂]; ring
    rw [hcomp]
    split_ifs <;> ring
  have hx_agree : ∀ (y x : Fin 2 → Bool),
      boolVecParity x = boolVecParity y →
        (inhomogBscJointPMF pVec hpVec).toMeasure.real {(x, y)} =
          if x 0 = y 0 then (p₁ * p₂) / 4 else (q₁ * q₂) / 4 := fun y x hpar ↦ by
    obtain ⟨x0, x1, rfl⟩ : ∃ a b : Bool, x = ![a, b] :=
      ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
    obtain ⟨y0, y1, rfl⟩ : ∃ a b : Bool, y = ![a, b] :=
      ⟨y 0, y 1, by ext i; fin_cases i <;> rfl⟩
    rw [inhomogBsc_real_singleton, Fin.prod_univ_two]
    simp only [boolVecParity_two, pVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hpar ⊢
    cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;>
      simp only [bne_self_eq_false, Bool.false_bne, Bool.true_bne, Bool.not_false,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hpar ⊢ <;>
      ring
  have hx_disagree : ∀ (y x : Fin 2 → Bool),
      boolVecParity x = !boolVecParity y →
        (inhomogBscJointPMF pVec hpVec).toMeasure.real {(x, y)} =
          if x 0 = y 0 then (p₁ * q₂) / 4 else (p₂ * q₁) / 4 := fun y x hpar ↦ by
    obtain ⟨x0, x1, rfl⟩ : ∃ a b : Bool, x = ![a, b] :=
      ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
    obtain ⟨y0, y1, rfl⟩ : ∃ a b : Bool, y = ![a, b] :=
      ⟨y 0, y 1, by ext i; fin_cases i <;> rfl⟩
    rw [inhomogBsc_real_singleton, Fin.prod_univ_two]
    simp only [boolVecParity_two, pVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hpar ⊢
    cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;>
      simp only [bne_self_eq_false, Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hpar ⊢ <;>
      ring
  have hXV := inhomogBsc2_condEntropy_input_given_output_parity_eq pVec hpVec
    (p₁ * p₂) (q₁ * q₂) (p₁ * q₂) (p₂ * q₁) hyz_prob' hx_agree hx_disagree
  dsimp only at hXV
  linarith

end AdditionFormulas

section DyadicSeriesExpansion

/-- Quadratic parity-agreement probability update $p \mapsto \frac{p^2}{p^2 + (1 - p)^2}$. -/
@[expose] def dyadicStep (p : ℝ) : ℝ :=
  p ^ 2 / (p ^ 2 + (1 - p) ^ 2)

/-- Definitional unfolding of `dyadicStep`. -/
lemma dyadicStep_def (p : ℝ) : dyadicStep p = p ^ 2 / (p ^ 2 + (1 - p) ^ 2) := rfl

/-- $k$-fold iteration of `dyadicStep` starting from `p`. -/
@[expose] def dyadicIter : ℕ → ℝ → ℝ
  | 0, p => p
  | k + 1, p => dyadicStep (dyadicIter k p)

/-- Zero-step evaluation of `dyadicIter`. -/
@[simp]
theorem dyadicIter_zero (p : ℝ) : dyadicIter 0 p = p := rfl

/-- Successor evaluation of `dyadicIter`. -/
@[simp]
theorem dyadicIter_succ (k : ℕ) (p : ℝ) :
    dyadicIter (k + 1) p = dyadicStep (dyadicIter k p) := rfl

/-- Cumulative geometric contraction weight
$W_k(p) = \prod_{j=0}^{k-1} \frac{p_j^2 + (1 - p_j)^2}{2}$ for the $k$-step dyadic expansion. -/
@[expose] def dyadicWeight (k : ℕ) (p : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, ((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2) / 2

/-- Zero-step evaluation of `dyadicWeight`. -/
@[simp]
theorem dyadicWeight_zero (p : ℝ) : dyadicWeight 0 p = 1 := by
  rw [dyadicWeight, Finset.range_zero, Finset.prod_empty]

/-- Successor evaluation of `dyadicWeight`. -/
@[simp]
theorem dyadicWeight_succ (k : ℕ) (p : ℝ) :
    dyadicWeight (k + 1) p =
      dyadicWeight k p * (((dyadicIter k p) ^ 2 + (1 - dyadicIter k p) ^ 2) / 2) := by
  rw [dyadicWeight, Finset.prod_range_succ]; rfl

/-- $k$-th summand in the iterated dyadic expansion of $h(p) = H(p, 1 - p)$. -/
@[expose] def dyadicTerm (k : ℕ) (p : ℝ) : ℝ :=
  dyadicWeight k p *
    (dyadicIter k p * (1 - dyadicIter k p) +
      Real.qaryEntropyBase 2 ((dyadicIter k p) ^ 2 + (1 - dyadicIter k p) ^ 2) / 2)

/-- Definitional unfolding of `dyadicTerm`. -/
lemma dyadicTerm_def (k : ℕ) (p : ℝ) :
    dyadicTerm k p =
      dyadicWeight k p *
        (dyadicIter k p * (1 - dyadicIter k p) +
          Real.qaryEntropyBase 2 ((dyadicIter k p) ^ 2 + (1 - dyadicIter k p) ^ 2) / 2) := rfl

private lemma dyadicStep_mem_Icc (x : ℝ) :
    0 ≤ dyadicStep x ∧ dyadicStep x ≤ 1 := by
  have hden : 0 < x ^ 2 + (1 - x) ^ 2 := by
    have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
    have hid : x ^ 2 + (1 - x) ^ 2 = 2 * (x - 1 / 2) ^ 2 + 1 / 2 := by ring
    linarith
  refine ⟨div_nonneg (sq_nonneg x) hden.le, ?_⟩
  rw [dyadicStep_def, div_le_one hden]
  linarith [sq_nonneg (1 - x)]

private lemma dyadicIter_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ dyadicIter k p ∧ dyadicIter k p ≤ 1 := by
  induction k with
  | zero => exact ⟨hp0, hp1⟩
  | succ k _ => exact dyadicStep_mem_Icc (dyadicIter k p)

private lemma dyadic_factor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (x ^ 2 + (1 - x) ^ 2) / 2 ∧ (x ^ 2 + (1 - x) ^ 2) / 2 ≤ 1 / 2 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hsum_le : x ^ 2 + (1 - x) ^ 2 ≤ 1 := by
    have hmul : 0 ≤ 2 * x * (1 - x) := by positivity
    linarith [show x ^ 2 + (1 - x) ^ 2 = 1 - 2 * x * (1 - x) by ring]
  exact ⟨by positivity, by linarith⟩

private lemma dyadicWeight_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ dyadicWeight k p ∧ dyadicWeight k p ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := dyadicIter_mem_Icc hp0 hp1 k
    have hf := dyadic_factor_bounds hk.1 hk.2
    rw [dyadicWeight_succ, pow_succ]
    exact ⟨mul_nonneg ih.1 hf.1, mul_le_mul ih.2 hf.2 hf.1 (pow_nonneg (by norm_num) k)⟩

/-- Finite $k$-step iterated dyadic expansion of $h(p) = H(p, 1 - p)$:
$$h(p) = \sum_{j=0}^{k-1} \mathrm{dyadicTerm}(j, p) + W_k(p)\, h(p_k).$$ -/
theorem qaryEntropyBase_two_dyadic_partial_sum (k : ℕ) (p : ℝ) :
    Real.qaryEntropyBase 2 p =
      (∑ j ∈ Finset.range k, dyadicTerm j p) +
        dyadicWeight k p * Real.qaryEntropyBase 2 (dyadicIter k p) := by
  have hstep : ∀ j : ℕ,
      dyadicWeight j p * Real.qaryEntropyBase 2 (dyadicIter j p) -
        dyadicWeight (j + 1) p * Real.qaryEntropyBase 2 (dyadicIter (j + 1) p) =
        dyadicTerm j p := fun j ↦ by
    have hid := first_new_identity_real (dyadicIter j p)
    dsimp only at hid
    rw [dyadicWeight_succ, dyadicTerm_def, dyadicIter_succ, dyadicStep_def]
    have h1 : Real.qaryEntropyBase 2 (dyadicIter j p) =
        (((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2) / 2) *
          Real.qaryEntropyBase 2
            ((dyadicIter j p) ^ 2 / ((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2)) +
          (dyadicIter j p * (1 - dyadicIter j p) +
            Real.qaryEntropyBase 2 ((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2) / 2) := by
      linarith
    calc dyadicWeight j p * Real.qaryEntropyBase 2 (dyadicIter j p) -
          dyadicWeight j p * (((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2) / 2) *
            Real.qaryEntropyBase 2
              ((dyadicIter j p) ^ 2 / ((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2))
        = dyadicWeight j p * (Real.qaryEntropyBase 2 (dyadicIter j p) -
            (((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2) / 2) *
              Real.qaryEntropyBase 2
                ((dyadicIter j p) ^ 2 / ((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2))) := by
          ring
      _ = dyadicWeight j p * (dyadicIter j p * (1 - dyadicIter j p) +
            Real.qaryEntropyBase 2 ((dyadicIter j p) ^ 2 + (1 - dyadicIter j p) ^ 2) / 2) := by
          rw [h1]; ring
  have htel := Finset.sum_range_sub'
    (fun j ↦ dyadicWeight j p * Real.qaryEntropyBase 2 (dyadicIter j p)) k
  simp_rw [hstep] at htel
  rw [dyadicWeight_zero, dyadicIter_zero, one_mul] at htel
  linarith

/-- Infinite series expansion of the binary Shannon entropy function $h(p) = H(p, 1 - p)$ for
$p \in [0, 1]$ (Abstract and Section 1 of `BruenNewIdentities.tex`):
$$h(p) = \sum_{k=0}^{\infty} \mathrm{dyadicTerm}(k, p).$$ -/
theorem hasSum_qaryEntropyBase_two_dyadic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasSum (fun k ↦ dyadicTerm k p) (Real.qaryEntropyBase 2 p) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ dyadicTerm k p := fun k ↦ by
    have hk := dyadicIter_mem_Icc hp0 hp1 k
    have hw := (dyadicWeight_bounds hp0 hp1 k).1
    have hf := dyadic_factor_bounds hk.1 hk.2
    have hsum_nn : 0 ≤ (dyadicIter k p) ^ 2 + (1 - dyadicIter k p) ^ 2 := by positivity
    have hsum_le : (dyadicIter k p) ^ 2 + (1 - dyadicIter k p) ^ 2 ≤ 1 := by linarith [hf.2]
    have hent := Real.qaryEntropyBase_nonneg 2 hsum_nn hsum_le
    have h1k : 0 ≤ 1 - dyadicIter k p := sub_nonneg.mpr hk.2
    rw [dyadicTerm_def]
    exact mul_nonneg hw (add_nonneg (mul_nonneg hk.1 h1k) (div_nonneg hent (by norm_num)))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hrem_tendsto :
      Tendsto (fun k ↦ dyadicWeight k p * Real.qaryEntropyBase 2 (dyadicIter k p))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    · have hk := dyadicIter_mem_Icc hp0 hp1 k
      exact mul_nonneg (dyadicWeight_bounds hp0 hp1 k).1
        (Real.qaryEntropyBase_nonneg 2 hk.1 hk.2)
    · have hk := dyadicIter_mem_Icc hp0 hp1 k
      have hw := dyadicWeight_bounds hp0 hp1 k
      have hent_le : Real.qaryEntropyBase 2 (dyadicIter k p) ≤ 1 :=
        Real.qaryEntropyBase_le_one (by norm_num) hk.1 hk.2
      calc dyadicWeight k p * Real.qaryEntropyBase 2 (dyadicIter k p)
          ≤ dyadicWeight k p * 1 := mul_le_mul_of_nonneg_left hent_le hw.1
        _ = dyadicWeight k p := mul_one _
        _ ≤ (1 / 2 : ℝ) ^ k := hw.2
  have hpart : (fun k ↦ ∑ j ∈ Finset.range k, dyadicTerm j p) =
      fun k ↦ Real.qaryEntropyBase 2 p -
        dyadicWeight k p * Real.qaryEntropyBase 2 (dyadicIter k p) := by
    funext k
    linarith [qaryEntropyBase_two_dyadic_partial_sum k p]
  rw [hpart]
  have ht := (tendsto_const_nhds (x := Real.qaryEntropyBase 2 p)).sub hrem_tendsto
  rwa [sub_zero] at ht

end DyadicSeriesExpansion

end Papers.arxiv_2102_12692

end
