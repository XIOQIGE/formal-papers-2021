module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.InteractionWeights

/-!
# Covariance Weight Contraction Bounds

Four-index interaction weight contraction inequalities used in the Appendix C.2
(`\label{apx:cache_adaptation2}`, `draft.tex:1185–1202`) pairwise covariance expansion of
Allmeier and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01594.ce_sum_interactionWeight_conv3_le`,
  `Papers.arxiv_2111_01594.ce_sum_tripleInteractionWeight_conv3_le`,
  `Papers.arxiv_2111_01594.ce_sum_quadInteractionWeight_le`: two- and three-object weight
  contraction bounds.
* `Papers.arxiv_2111_01594.ce_sum_quad_triple_conv_le`,
  `Papers.arxiv_2111_01594.ce_sum_quad_weight_ord3_le`,
  `Papers.arxiv_2111_01594.ce_sum_quad_weight_prod_le`: four-object weight contraction bounds
  gaining a factor `1 / n` relative to `interactionWeight k₁ k₂`.
* `Papers.arxiv_2111_01594.ce_sum_triple_ord2_ord1_le`,
  `Papers.arxiv_2111_01594.ce_sum_triple_ord2_ord1_mid_le`,
  `Papers.arxiv_2111_01594.ce_sum_triple_ord2_ord1_fst_le`: mixed second- and first-derivative
  weight contractions for the third-order Taylor remainder.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2111_01594

/-- Symmetry of `tripleInteractionWeight` in its last two arguments. -/
theorem ce_tripleInteractionWeight_swap23 {n : ℕ} (k₁ k₂ k₃ : Fin n) :
    tripleInteractionWeight k₁ k₂ k₃ = tripleInteractionWeight k₁ k₃ k₂ := by
  rw [tripleInteractionWeight_def, tripleInteractionWeight_def]
  have h1 : (k₁ = k₂ ∧ k₂ = k₃) ↔ (k₁ = k₃ ∧ k₃ = k₂) := by
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have h2 : (k₁ = k₂ ∨ k₂ = k₃ ∨ k₁ = k₃) ↔ (k₁ = k₃ ∨ k₃ = k₂ ∨ k₁ = k₂) := by
    simp only [eq_comm (a := k₃)]; tauto
  simp [h1, h2]

/-- Symmetry of `tripleInteractionWeight` in its first and third arguments. -/
theorem ce_tripleInteractionWeight_swap13 {n : ℕ} (k₁ k₂ k₃ : Fin n) :
    tripleInteractionWeight k₁ k₂ k₃ = tripleInteractionWeight k₃ k₂ k₁ := by
  rw [tripleInteractionWeight_swap12, ce_tripleInteractionWeight_swap23,
    tripleInteractionWeight_swap12]

/-- Product-to-sum comparison `c^{k₁}_w * c^{k₂}_w ≤ c^{k₁}_{k₂} * (c^{k₁}_w + c^{k₂}_w)`. -/
theorem ce_interactionWeight_mul_le {n : ℕ} (k₁ k₂ w : Fin n) :
    interactionWeight k₁ w * interactionWeight k₂ w ≤
      interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
  have hw1 := interactionWeight_nonneg k₁ w
  have hw2 := interactionWeight_nonneg k₂ w
  have hle1 := interactionWeight_le_one k₁ w
  have hle2 := interactionWeight_le_one k₂ w
  have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  by_cases h12 : k₁ = k₂
  · subst h12; rw [interactionWeight_self, one_mul]; nlinarith
  · rw [interactionWeight_of_ne h12]
    by_cases hw1_eq : w = k₁
    · subst hw1_eq
      rw [interactionWeight_self, one_mul, interactionWeight_of_ne (Ne.symm h12)]
      nlinarith
    · by_cases hw2_eq : w = k₂
      · subst hw2_eq
        rw [interactionWeight_self, mul_one, interactionWeight_of_ne h12]
        nlinarith
      · rw [interactionWeight_of_ne (Ne.symm hw1_eq), interactionWeight_of_ne (Ne.symm hw2_eq)]
        have hpos : 0 ≤ (1 / (n : ℝ)) ^ 2 := by positivity
        nlinarith

/-- Total sum bound `∑ k₁ k₂, c^{k₁}_{k₂} ≤ 2 * n`. -/
theorem ce_sum_interactionWeight_univ_le (n : ℕ) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ ≤ 2 * (n : ℝ) :=
  (Finset.sum_le_sum fun k₁ _ ↦ sum_interactionWeight_le_two k₁).trans_eq (by simp [mul_comm])

/-- Pairwise sum bound `∑ k₁ k₂, c^{k₁}_{k₂} * (c^k_{k₁} + c^k_{k₂}) ≤ 8`. -/
theorem ce_sum_interactionWeight_mul_pair_le {n : ℕ} (k : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * (interactionWeight k k₁ + interactionWeight k k₂) ≤ 8 := by
  have hleft : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight k k₁ ≤ 4 := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ * interactionWeight k k₁
        = ∑ k₁ : Fin n, (∑ k₂ : Fin n, interactionWeight k₁ k₂) * interactionWeight k k₁ :=
          Finset.sum_congr rfl fun k₁ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k₁ : Fin n, 2 * interactionWeight k k₁ := Finset.sum_le_sum fun k₁ _ ↦
          mul_le_mul_of_nonneg_right (sum_interactionWeight_le_two k₁)
            (interactionWeight_nonneg _ _)
      _ = 2 * ∑ k₁ : Fin n, interactionWeight k k₁ := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 := by linarith [sum_interactionWeight_le_two k]
  have hright : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight k k₂ ≤ 4 := by
    rw [Finset.sum_comm]; simpa [interactionWeight_comm] using hleft
  simp only [mul_add, Finset.sum_add_distrib]; linarith

/-- Three-step interaction convolution bound `∑ k₁ k₂, c^{k₁}_{k₂} c^a_{k₁} c^b_{k₂} ≤ 9 c^a_b`. -/
theorem ce_sum_interactionWeight_conv3_le {n : ℕ} (a b : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight a k₁ * interactionWeight b k₂ ≤
      9 * interactionWeight a b := by
  calc ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        interactionWeight k₁ k₂ * interactionWeight a k₁ * interactionWeight b k₂
      = ∑ k₁ : Fin n, interactionWeight a k₁ *
          ∑ k₂ : Fin n, interactionWeight k₁ k₂ * interactionWeight k₂ b :=
        Finset.sum_congr rfl fun k₁ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [interactionWeight_comm b k₂]; ring
    _ ≤ ∑ k₁ : Fin n, interactionWeight a k₁ * (3 * interactionWeight k₁ b) :=
        Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_left
          (sum_interactionWeight_mul_interactionWeight_le k₁ b) (interactionWeight_nonneg a k₁)
    _ = 3 * ∑ k₁ : Fin n, interactionWeight a k₁ * interactionWeight k₁ b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 9 * interactionWeight a b := by
        linarith [sum_interactionWeight_mul_interactionWeight_le a b]

/-- Diagonal-triple sum bound
`∑ b, c^{k₁}_b c^{k₂}_b c^b_w ≤ 3 c^{k₁}_{k₂} (c^{k₁}_w + c^{k₂}_w)`. -/
theorem ce_sum_interactionWeight_triple_diag_le {n : ℕ} (k₁ k₂ w : Fin n) :
    ∑ b : Fin n, interactionWeight k₁ b * interactionWeight k₂ b * interactionWeight b w ≤
      3 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
  have hw1 := interactionWeight_nonneg k₁ w
  have hw2 := interactionWeight_nonneg k₂ w
  by_cases h12 : k₁ = k₂
  · subst h12
    calc ∑ b : Fin n, interactionWeight k₁ b * interactionWeight k₁ b * interactionWeight b w
        ≤ ∑ b : Fin n, interactionWeight k₁ b * interactionWeight b w := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          have hb1 := interactionWeight_nonneg k₁ b
          have hble := interactionWeight_le_one k₁ b
          have hbw := interactionWeight_nonneg b w
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hble hb1).trans_eq (mul_one _)) hbw
      _ ≤ 3 * interactionWeight k₁ w := sum_interactionWeight_mul_interactionWeight_le k₁ w
      _ ≤ 3 * interactionWeight k₁ k₁ * (interactionWeight k₁ w + interactionWeight k₁ w) := by
          rw [interactionWeight_self]; nlinarith
  · rw [interactionWeight_of_ne h12]
    have hterm : ∀ b : Fin n,
        interactionWeight k₁ b * interactionWeight k₂ b * interactionWeight b w ≤
          (if b = k₁ then (1 / (n : ℝ)) * interactionWeight k₁ w else 0) +
          (if b = k₂ then (1 / (n : ℝ)) * interactionWeight k₂ w else 0) +
          (1 / (n : ℝ)) ^ 2 * interactionWeight b w := fun b ↦ by
      have hsq : 0 ≤ (1 / (n : ℝ)) ^ 2 * interactionWeight b w :=
        mul_nonneg (by positivity) (interactionWeight_nonneg b w)
      have h01 : 0 ≤ (1 / (n : ℝ)) * interactionWeight k₁ w := mul_nonneg (by positivity) hw1
      have h02 : 0 ≤ (1 / (n : ℝ)) * interactionWeight k₂ w := mul_nonneg (by positivity) hw2
      by_cases hb1 : b = k₁
      · subst hb1
        rw [interactionWeight_self, one_mul, interactionWeight_of_ne (Ne.symm h12)]
        simp only [↓reduceIte, h12]; linarith
      · by_cases hb2 : b = k₂
        · subst hb2
          rw [interactionWeight_of_ne (Ne.symm hb1), interactionWeight_self, mul_one]
          simp only [hb1, ↓reduceIte]; linarith
        · rw [interactionWeight_of_ne (Ne.symm hb1), interactionWeight_of_ne (Ne.symm hb2)]
          simp only [hb1, hb2, ↓reduceIte]; ring_nf; linarith
    calc ∑ b : Fin n, interactionWeight k₁ b * interactionWeight k₂ b * interactionWeight b w
        ≤ ∑ b : Fin n,
            ((if b = k₁ then (1 / (n : ℝ)) * interactionWeight k₁ w else 0) +
             (if b = k₂ then (1 / (n : ℝ)) * interactionWeight k₂ w else 0) +
             (1 / (n : ℝ)) ^ 2 * interactionWeight b w) :=
          Finset.sum_le_sum fun b _ ↦ hterm b
      _ = (1 / (n : ℝ)) * interactionWeight k₁ w + (1 / (n : ℝ)) * interactionWeight k₂ w +
          (1 / (n : ℝ)) ^ 2 * ∑ b : Fin n, interactionWeight b w := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
      _ ≤ (1 / (n : ℝ)) * interactionWeight k₁ w + (1 / (n : ℝ)) * interactionWeight k₂ w +
          (1 / (n : ℝ)) ^ 2 * 2 := by
          gcongr; exact sum_interactionWeight_left_le_two w
      _ ≤ 3 * (1 / (n : ℝ)) * (interactionWeight k₁ w + interactionWeight k₂ w) := by
          have h1n : 1 / (n : ℝ) ≤ interactionWeight k₁ w := one_div_le_interactionWeight k₁ w
          nlinarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

/-- Triple-weight double convolution bound
`∑ a b, c_{a, b, w} c^{k₁}_a c^{k₂}_b ≤ 27 c^{k₁}_{k₂} (c^{k₁}_w + c^{k₂}_w)`. -/
theorem ce_sum_tripleInteractionWeight_conv3_le {n : ℕ} (k₁ k₂ w : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n,
      tripleInteractionWeight a b w * interactionWeight k₁ a * interactionWeight k₂ b ≤
      27 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
  have hc1 : ∀ a b,
      tripleInteractionWeight a b w * interactionWeight k₁ a * interactionWeight k₂ b ≤
        (interactionWeight a b * interactionWeight b w * interactionWeight k₁ a *
            interactionWeight k₂ b) +
          (interactionWeight b w * interactionWeight w a * interactionWeight k₁ a *
            interactionWeight k₂ b) +
          (interactionWeight w a * interactionWeight a b * interactionWeight k₁ a *
            interactionWeight k₂ b) := fun a b ↦ by
    have htri := tripleInteractionWeight_le_sum_mul a b w
    have hnn := mul_nonneg (interactionWeight_nonneg k₁ a) (interactionWeight_nonneg k₂ b)
    nlinarith
  have hA : ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight a b * interactionWeight b w * interactionWeight k₁ a *
        interactionWeight k₂ b ≤
      9 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
    calc ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight a b * interactionWeight b w * interactionWeight k₁ a *
            interactionWeight k₂ b
        = ∑ b : Fin n, (∑ a : Fin n, interactionWeight k₁ a * interactionWeight a b) *
            interactionWeight k₂ b * interactionWeight b w := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ ≤ ∑ b : Fin n, (3 * interactionWeight k₁ b) *
            interactionWeight k₂ b * interactionWeight b w := by
          refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sum_interactionWeight_mul_interactionWeight_le k₁ b)
              (interactionWeight_nonneg k₂ b)) (interactionWeight_nonneg b w)
      _ = 3 * ∑ b : Fin n, interactionWeight k₁ b * interactionWeight k₂ b *
            interactionWeight b w := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ ≤ 3 * (3 * interactionWeight k₁ k₂ *
            (interactionWeight k₁ w + interactionWeight k₂ w)) :=
          mul_le_mul_of_nonneg_left (ce_sum_interactionWeight_triple_diag_le k₁ k₂ w) (by norm_num)
      _ = 9 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
          ring
  have hB : ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight b w * interactionWeight w a * interactionWeight k₁ a *
        interactionWeight k₂ b ≤
      9 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
    calc ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight b w * interactionWeight w a * interactionWeight k₁ a *
            interactionWeight k₂ b
        = (∑ a : Fin n, interactionWeight k₁ a * interactionWeight a w) *
            (∑ b : Fin n, interactionWeight k₂ b * interactionWeight b w) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by
            rw [interactionWeight_comm w a]; ring
      _ ≤ (3 * interactionWeight k₁ w) * (3 * interactionWeight k₂ w) :=
          mul_le_mul (sum_interactionWeight_mul_interactionWeight_le k₁ w)
            (sum_interactionWeight_mul_interactionWeight_le k₂ w)
            (Finset.sum_nonneg fun b _ ↦ mul_nonneg (interactionWeight_nonneg _ _)
              (interactionWeight_nonneg _ _))
            (mul_nonneg (by norm_num) (interactionWeight_nonneg _ _))
      _ = 9 * (interactionWeight k₁ w * interactionWeight k₂ w) := by ring
      _ ≤ 9 * (interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w)) :=
          mul_le_mul_of_nonneg_left (ce_interactionWeight_mul_le k₁ k₂ w) (by norm_num)
      _ = 9 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
          ring
  have hC : ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight w a * interactionWeight a b * interactionWeight k₁ a *
        interactionWeight k₂ b ≤
      9 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
    calc ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight w a * interactionWeight a b * interactionWeight k₁ a *
            interactionWeight k₂ b
        = ∑ a : Fin n, (∑ b : Fin n, interactionWeight k₂ b * interactionWeight b a) *
            interactionWeight k₁ a * interactionWeight a w := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by
            rw [interactionWeight_comm w a, interactionWeight_comm a b]; ring
      _ ≤ ∑ a : Fin n, (3 * interactionWeight k₂ a) *
            interactionWeight k₁ a * interactionWeight a w := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sum_interactionWeight_mul_interactionWeight_le k₂ a)
              (interactionWeight_nonneg k₁ a)) (interactionWeight_nonneg a w)
      _ = 3 * ∑ a : Fin n, interactionWeight k₂ a * interactionWeight k₁ a *
            interactionWeight a w := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ ≤ 3 * (3 * interactionWeight k₂ k₁ *
            (interactionWeight k₂ w + interactionWeight k₁ w)) :=
          mul_le_mul_of_nonneg_left (ce_sum_interactionWeight_triple_diag_le k₂ k₁ w) (by norm_num)
      _ = 9 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
          rw [interactionWeight_comm k₂ k₁]; ring
  calc ∑ a : Fin n, ∑ b : Fin n,
        tripleInteractionWeight a b w * interactionWeight k₁ a * interactionWeight k₂ b
      ≤ ∑ a : Fin n, ∑ b : Fin n,
          ((interactionWeight a b * interactionWeight b w * interactionWeight k₁ a *
              interactionWeight k₂ b) +
            (interactionWeight b w * interactionWeight w a * interactionWeight k₁ a *
              interactionWeight k₂ b) +
            (interactionWeight w a * interactionWeight a b * interactionWeight k₁ a *
              interactionWeight k₂ b)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hc1 a b
    _ = (∑ a, ∑ b, interactionWeight a b * interactionWeight b w * interactionWeight k₁ a *
            interactionWeight k₂ b) +
          (∑ a, ∑ b, interactionWeight b w * interactionWeight w a * interactionWeight k₁ a *
            interactionWeight k₂ b) +
          (∑ a, ∑ b, interactionWeight w a * interactionWeight a b * interactionWeight k₁ a *
            interactionWeight k₂ b) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 27 * interactionWeight k₁ k₂ * (interactionWeight k₁ w + interactionWeight k₂ w) := by
        linarith

/-- Sum bound over distinct pairs `u ≠ r` for `c^u_r * quadInteractionWeight a b u r`. -/
theorem ce_sum_quadInteractionWeight_le {n : ℕ} (a b : Fin n) :
    ∑ u : Fin n, ∑ r : Fin n,
      (if u = r then (0 : ℝ) else interactionWeight u r * quadInteractionWeight a b u r) ≤
      (15 / (n : ℝ)) * interactionWeight a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos a)
  have hterm : ∀ u r : Fin n,
      (if u = r then (0 : ℝ) else interactionWeight u r * quadInteractionWeight a b u r) ≤
        (1 / (n : ℝ)) *
          ((1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u +
              interactionWeight a u * interactionWeight b r +
              interactionWeight a r * interactionWeight b u +
              interactionWeight a r * interactionWeight b r) +
            (1 / (n : ℝ) ^ 2) * interactionWeight a b) := fun u r ↦ by
    have hrhs : 0 ≤ (1 / (n : ℝ)) *
        ((1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u +
            interactionWeight a u * interactionWeight b r +
            interactionWeight a r * interactionWeight b u +
            interactionWeight a r * interactionWeight b r) +
          (1 / (n : ℝ) ^ 2) * interactionWeight a b) := by
      have := interactionWeight_nonneg a u; have := interactionWeight_nonneg b u
      have := interactionWeight_nonneg a r; have := interactionWeight_nonneg b r
      have := interactionWeight_nonneg a b; positivity
    split_ifs with hur
    · exact hrhs
    · rw [interactionWeight_of_ne hur]
      exact mul_le_mul_of_nonneg_left (quadInteractionWeight_le_of_ne a b hur) (by positivity)
  have h1 : ∑ u : Fin n, ∑ r : Fin n,
      (1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u) ≤
      3 * interactionWeight a b := by
    calc ∑ u : Fin n, ∑ _r : Fin n,
          (1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u)
        = ∑ u : Fin n, (n : ℝ) * ((1 / (n : ℝ)) *
            (interactionWeight a u * interactionWeight b u)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ u : Fin n, interactionWeight a u * interactionWeight u b := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [interactionWeight_comm b u]; field_simp [hn_pos.ne']
      _ ≤ 3 * interactionWeight a b := sum_interactionWeight_mul_interactionWeight_le a b
  have h2 : ∑ u : Fin n, ∑ r : Fin n,
      (1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b r) ≤
      4 * interactionWeight a b := by
    have hprod : ∑ u : Fin n, ∑ r : Fin n,
        (1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b r) =
        (1 / (n : ℝ)) * ((∑ u : Fin n, interactionWeight a u) *
          (∑ r : Fin n, interactionWeight b r)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hprod]
    have hmul : (∑ u : Fin n, interactionWeight a u) * (∑ r : Fin n, interactionWeight b r) ≤ 4 :=
      (mul_le_mul (sum_interactionWeight_le_two a) (sum_interactionWeight_le_two b)
        (Finset.sum_nonneg fun _ _ ↦ interactionWeight_nonneg _ _) (by norm_num)).trans_eq
        (by norm_num)
    exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans
      (by linarith [one_div_le_interactionWeight a b])
  have h3 : ∑ u : Fin n, ∑ r : Fin n,
      (1 / (n : ℝ)) * (interactionWeight a r * interactionWeight b u) ≤
      4 * interactionWeight a b := by
    rw [Finset.sum_comm]; simpa [mul_comm] using h2
  have h4 : ∑ u : Fin n, ∑ r : Fin n,
      (1 / (n : ℝ)) * (interactionWeight a r * interactionWeight b r) ≤
      3 * interactionWeight a b := by
    rw [Finset.sum_comm]; exact h1
  have h5 : ∑ _u : Fin n, ∑ _r : Fin n, (1 / (n : ℝ) ^ 2) * interactionWeight a b =
      interactionWeight a b := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (n : ℝ) * ((n : ℝ) * (1 / (n : ℝ) ^ 2 * interactionWeight a b)) =
        ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) * interactionWeight a b by ring,
      div_self (pow_ne_zero 2 hn_pos.ne'), one_mul]
  have hexp : ∑ u : Fin n, ∑ r : Fin n, (1 / (n : ℝ)) *
      ((1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u +
          interactionWeight a u * interactionWeight b r +
          interactionWeight a r * interactionWeight b u +
          interactionWeight a r * interactionWeight b r) +
        (1 / (n : ℝ) ^ 2) * interactionWeight a b) =
      (1 / (n : ℝ)) *
        ((∑ u : Fin n, ∑ _r : Fin n,
            (1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u)) +
        (∑ u : Fin n, ∑ r : Fin n,
            (1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b r)) +
        (∑ u : Fin n, ∑ r : Fin n,
            (1 / (n : ℝ)) * (interactionWeight a r * interactionWeight b u)) +
        (∑ _u : Fin n, ∑ r : Fin n,
            (1 / (n : ℝ)) * (interactionWeight a r * interactionWeight b r)) +
        ∑ _u : Fin n, ∑ _r : Fin n, (1 / (n : ℝ) ^ 2) * interactionWeight a b) := by
    calc ∑ u : Fin n, ∑ r : Fin n, (1 / (n : ℝ)) *
          ((1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u +
              interactionWeight a u * interactionWeight b r +
              interactionWeight a r * interactionWeight b u +
              interactionWeight a r * interactionWeight b r) +
            (1 / (n : ℝ) ^ 2) * interactionWeight a b)
        = (1 / (n : ℝ)) * ∑ u : Fin n, ∑ r : Fin n,
            ((1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u) +
              (1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b r) +
              (1 / (n : ℝ)) * (interactionWeight a r * interactionWeight b u) +
              (1 / (n : ℝ)) * (interactionWeight a r * interactionWeight b r) +
              (1 / (n : ℝ) ^ 2) * interactionWeight a b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = _ := by
          congr 1
          simp only [Finset.sum_add_distrib]
  calc ∑ u : Fin n, ∑ r : Fin n,
        (if u = r then (0 : ℝ) else interactionWeight u r * quadInteractionWeight a b u r)
      ≤ ∑ u : Fin n, ∑ r : Fin n, (1 / (n : ℝ)) *
          ((1 / (n : ℝ)) * (interactionWeight a u * interactionWeight b u +
              interactionWeight a u * interactionWeight b r +
              interactionWeight a r * interactionWeight b u +
              interactionWeight a r * interactionWeight b r) +
            (1 / (n : ℝ) ^ 2) * interactionWeight a b) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun r _ ↦ hterm u r
    _ = _ := hexp
    _ ≤ (1 / (n : ℝ)) * (15 * interactionWeight a b) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [h1, h2, h3, h4, h5]
    _ = (15 / (n : ℝ)) * interactionWeight a b := by ring

/-- Triple-sum contraction
`∑ a b u, c_{a, b, u} (c^{k₁}_a + c^{k₁}_b) c^{k₂}_u ≤ 126 c^{k₁}_{k₂}`. -/
theorem ce_sum_triple_ord2_ord1_le {n : ℕ} (k₁ k₂ : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      tripleInteractionWeight a b u * (interactionWeight k₁ a + interactionWeight k₁ b) *
        interactionWeight k₂ u ≤
      126 * interactionWeight k₁ k₂ := by
  have hswap : (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      tripleInteractionWeight a b u * (interactionWeight k₁ a + interactionWeight k₁ b) *
        interactionWeight k₂ u) =
      ∑ u : Fin n, (∑ a : Fin n, ∑ b : Fin n,
        tripleInteractionWeight a b u * (interactionWeight k₁ a + interactionWeight k₁ b)) *
        interactionWeight k₂ u := by
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [Finset.sum_mul]
  calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
        tripleInteractionWeight a b u * (interactionWeight k₁ a + interactionWeight k₁ b) *
          interactionWeight k₂ u
      = ∑ u : Fin n, (∑ a : Fin n, ∑ b : Fin n,
          tripleInteractionWeight a b u * (interactionWeight k₁ a + interactionWeight k₁ b)) *
          interactionWeight u k₂ := by
        rw [hswap]; refine Finset.sum_congr rfl fun u _ ↦ by rw [interactionWeight_comm k₂ u]
    _ ≤ ∑ u : Fin n, (42 * interactionWeight k₁ u) * interactionWeight u k₂ :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
          (sum_tripleInteractionWeight_mul_le k₁ u) (interactionWeight_nonneg u k₂)
    _ = 42 * ∑ u : Fin n, interactionWeight k₁ u * interactionWeight u k₂ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ 42 * (3 * interactionWeight k₁ k₂) :=
        mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_interactionWeight_le k₁ k₂)
          (by norm_num)
    _ = 126 * interactionWeight k₁ k₂ := by ring

/-- Triple-sum contraction
`∑ a b u, c_{a, b, u} (c^{k₁}_a + c^{k₁}_u) c^{k₂}_b ≤ 126 c^{k₁}_{k₂}`. -/
theorem ce_sum_triple_ord2_ord1_mid_le {n : ℕ} (k₁ k₂ : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      tripleInteractionWeight a b u * (interactionWeight k₁ a + interactionWeight k₁ u) *
        interactionWeight k₂ b ≤
      126 * interactionWeight k₁ k₂ := by
  have heq : (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      tripleInteractionWeight a b u * (interactionWeight k₁ a + interactionWeight k₁ u) *
        interactionWeight k₂ b) =
      ∑ a : Fin n, ∑ u : Fin n, ∑ b : Fin n,
        tripleInteractionWeight a u b * (interactionWeight k₁ a + interactionWeight k₁ u) *
          interactionWeight k₂ b := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ce_tripleInteractionWeight_swap23 a b u]
  rw [heq]; exact ce_sum_triple_ord2_ord1_le k₁ k₂

/-- Triple-sum contraction
`∑ a b u, c_{a, b, u} (c^{k₁}_b + c^{k₁}_u) c^{k₂}_a ≤ 126 c^{k₁}_{k₂}`. -/
theorem ce_sum_triple_ord2_ord1_fst_le {n : ℕ} (k₁ k₂ : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      tripleInteractionWeight a b u * (interactionWeight k₁ b + interactionWeight k₁ u) *
        interactionWeight k₂ a ≤
      126 * interactionWeight k₁ k₂ := by
  have heq : (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      tripleInteractionWeight a b u * (interactionWeight k₁ b + interactionWeight k₁ u) *
        interactionWeight k₂ a) =
      ∑ b : Fin n, ∑ u : Fin n, ∑ a : Fin n,
        tripleInteractionWeight b u a * (interactionWeight k₁ b + interactionWeight k₁ u) *
          interactionWeight k₂ a := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
          tripleInteractionWeight a b u * (interactionWeight k₁ b + interactionWeight k₁ u) *
            interactionWeight k₂ a
        = ∑ b : Fin n, ∑ a : Fin n, ∑ u : Fin n,
            tripleInteractionWeight a b u * (interactionWeight k₁ b + interactionWeight k₁ u) *
              interactionWeight k₂ a := Finset.sum_comm
      _ = ∑ b : Fin n, ∑ u : Fin n, ∑ a : Fin n,
            tripleInteractionWeight b u a * (interactionWeight k₁ b + interactionWeight k₁ u) *
              interactionWeight k₂ a := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [ce_tripleInteractionWeight_swap13 a b u, tripleInteractionWeight_swap12 u b a]
  rw [heq]; exact ce_sum_triple_ord2_ord1_le k₁ k₂

/-- Factorization of a double sum over `Fin n × S` depending only on the object components. -/
theorem ce_sum_prod2_state_eq {n : ℕ} {S : Type*} [Fintype S]
    (g : Fin n → Fin n → ℝ) :
    (∑ i : Fin n × S, ∑ j : Fin n × S, g i.1 j.1) =
      (Fintype.card S : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n, g a b := by
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Factorization of a triple sum over `Fin n × S` depending only on the object components. -/
theorem ce_sum_prod3_state_eq {n : ℕ} {S : Type*} [Fintype S]
    (g : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S, g i.1 j.1 w.1) =
      (Fintype.card S : ℝ) ^ 3 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, g a b c := by
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Factorization of a four-fold sum over `Fin n × S` depending only on the object components. -/
theorem ce_sum_prod4_state_eq {n : ℕ} {S : Type*} [Fintype S]
    (g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S, ∑ v : Fin n × S,
      g i.1 j.1 u.1 v.1) =
      (Fintype.card S : ℝ) ^ 4 *
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, g a b c d := by
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Symmetry swap for the outer two variables of a four-fold `interactionWeight` sum. -/
theorem ce_sum4_swap12 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * f r₁ u₁ a b) =
    ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * f u₁ r₁ a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [interactionWeight_comm r₁ u₁]

/-- Left-weighted double sum bound `∑ a b, c^a_b c^k_a ≤ 4`. -/
theorem ce_sum_interactionWeight_mul_left_le {n : ℕ} (k : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k a ≤ 4 := by
  calc ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k a
      = ∑ a : Fin n, (∑ b : Fin n, interactionWeight a b) * interactionWeight k a :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ a : Fin n, 2 * interactionWeight k a := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (sum_interactionWeight_le_two a) (interactionWeight_nonneg _ _)
    _ = 2 * ∑ a : Fin n, interactionWeight k a := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 := by linarith [sum_interactionWeight_le_two k]

/-- Right-weighted double sum bound `∑ a b, c^a_b c^k_b ≤ 4`. -/
theorem ce_sum_interactionWeight_mul_right_le {n : ℕ} (k : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k b ≤ 4 := by
  rw [Finset.sum_comm]
  simpa [interactionWeight_comm] using ce_sum_interactionWeight_mul_left_le k

/-- Triple-convolution bound `∑ a b u, c_{a, b, u} c^{k₁}_u c^{k₂}_b ≤ 63 c^{k₁}_{k₂}`. -/
theorem ce_sum_triple_conv_left_le {n : ℕ} (k₁ k₂ : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      tripleInteractionWeight a b u * interactionWeight k₁ u * interactionWeight k₂ b ≤
      63 * interactionWeight k₁ k₂ := by
  have hle : ∀ a b u : Fin n,
      tripleInteractionWeight a b u * interactionWeight k₁ u * interactionWeight k₂ b ≤
        interactionWeight a b * interactionWeight b u *
            interactionWeight k₁ u * interactionWeight k₂ b +
          interactionWeight b u * interactionWeight u a *
            interactionWeight k₁ u * interactionWeight k₂ b +
          interactionWeight u a * interactionWeight a b *
            interactionWeight k₁ u * interactionWeight k₂ b := fun a b u ↦ by
    have ht := tripleInteractionWeight_le_sum_mul a b u
    have hnn := mul_nonneg (interactionWeight_nonneg k₁ u) (interactionWeight_nonneg k₂ b)
    nlinarith
  have h1 : ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      interactionWeight a b * interactionWeight b u *
        interactionWeight k₁ u * interactionWeight k₂ b ≤
      18 * interactionWeight k₁ k₂ := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
          interactionWeight a b * interactionWeight b u *
            interactionWeight k₁ u * interactionWeight k₂ b
        = ∑ b : Fin n, (∑ a : Fin n, interactionWeight a b) * interactionWeight k₂ b *
            (∑ u : Fin n, interactionWeight b u * interactionWeight u k₁) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          symm
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          rw [interactionWeight_comm k₁ u]; ring
      _ ≤ ∑ b : Fin n, 2 * interactionWeight k₂ b * (3 * interactionWeight b k₁) := by
          refine Finset.sum_le_sum fun b _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_right (sum_interactionWeight_left_le_two b)
              (interactionWeight_nonneg _ _))
            (sum_interactionWeight_mul_interactionWeight_le b k₁)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (interactionWeight_nonneg _ _)
              (interactionWeight_nonneg _ _))
            (mul_nonneg (by norm_num) (interactionWeight_nonneg _ _))
      _ = 6 * ∑ b : Fin n, interactionWeight k₂ b * interactionWeight b k₁ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 6 * (3 * interactionWeight k₂ k₁) :=
          mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_interactionWeight_le k₂ k₁)
            (by norm_num)
      _ = 18 * interactionWeight k₁ k₂ := by rw [interactionWeight_comm k₂ k₁]; ring
  have h2 : ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      interactionWeight b u * interactionWeight u a *
        interactionWeight k₁ u * interactionWeight k₂ b ≤
      18 * interactionWeight k₁ k₂ := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
          interactionWeight b u * interactionWeight u a *
            interactionWeight k₁ u * interactionWeight k₂ b
        = ∑ u : Fin n, (∑ a : Fin n, interactionWeight u a) * interactionWeight k₁ u *
            (∑ b : Fin n, interactionWeight k₂ b * interactionWeight b u) := by
          rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          symm
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ u : Fin n, 2 * interactionWeight k₁ u * (3 * interactionWeight k₂ u) := by
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul
            (mul_le_mul_of_nonneg_right (sum_interactionWeight_le_two u)
              (interactionWeight_nonneg _ _))
            (sum_interactionWeight_mul_interactionWeight_le k₂ u)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (interactionWeight_nonneg _ _)
              (interactionWeight_nonneg _ _))
            (mul_nonneg (by norm_num) (interactionWeight_nonneg _ _))
      _ = 6 * ∑ u : Fin n, interactionWeight k₁ u * interactionWeight u k₂ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [interactionWeight_comm k₂ u]; ring
      _ ≤ 6 * (3 * interactionWeight k₁ k₂) :=
          mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_interactionWeight_le k₁ k₂)
            (by norm_num)
      _ = 18 * interactionWeight k₁ k₂ := by ring
  have h3 : ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
      interactionWeight u a * interactionWeight a b *
        interactionWeight k₁ u * interactionWeight k₂ b ≤
      27 * interactionWeight k₁ k₂ := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
          interactionWeight u a * interactionWeight a b *
            interactionWeight k₁ u * interactionWeight k₂ b
        = ∑ a : Fin n, (∑ u : Fin n, interactionWeight k₁ u * interactionWeight u a) *
            (∑ b : Fin n, interactionWeight a b * interactionWeight b k₂) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [interactionWeight_comm k₂ b]; ring
      _ ≤ ∑ a : Fin n, (3 * interactionWeight k₁ a) * (3 * interactionWeight a k₂) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul
            (sum_interactionWeight_mul_interactionWeight_le k₁ a)
            (sum_interactionWeight_mul_interactionWeight_le a k₂)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (interactionWeight_nonneg _ _)
              (interactionWeight_nonneg _ _))
            (mul_nonneg (by norm_num) (interactionWeight_nonneg _ _))
      _ = 9 * ∑ a : Fin n, interactionWeight k₁ a * interactionWeight a k₂ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 9 * (3 * interactionWeight k₁ k₂) :=
          mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_interactionWeight_le k₁ k₂)
            (by norm_num)
      _ = 27 * interactionWeight k₁ k₂ := by ring
  calc ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
        tripleInteractionWeight a b u * interactionWeight k₁ u * interactionWeight k₂ b
      ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
          (interactionWeight a b * interactionWeight b u *
              interactionWeight k₁ u * interactionWeight k₂ b +
            interactionWeight b u * interactionWeight u a *
              interactionWeight k₁ u * interactionWeight k₂ b +
            interactionWeight u a * interactionWeight a b *
              interactionWeight k₁ u * interactionWeight k₂ b) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun u _ ↦ hle a b u
    _ = (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
            interactionWeight a b * interactionWeight b u *
              interactionWeight k₁ u * interactionWeight k₂ b) +
          (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
            interactionWeight b u * interactionWeight u a *
              interactionWeight k₁ u * interactionWeight k₂ b) +
          (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n,
            interactionWeight u a * interactionWeight a b *
              interactionWeight k₁ u * interactionWeight k₂ b) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 63 * interactionWeight k₁ k₂ := by linarith

/-- Four-sum contraction
`∑ u₁ r₁ a b, c^{u₁}_{r₁} c_{a, b, u₁} (c^{k₁}_{r₁} + c^{k₁}_a) c^{k₂}_b ≤ 315 c^{k₁}_{k₂}`. -/
theorem ce_sum_quad_triple_conv_le {n : ℕ} (k₁ k₂ : Fin n) :
    ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
        (interactionWeight k₁ r₁ + interactionWeight k₁ a) * interactionWeight k₂ b ≤
      315 * interactionWeight k₁ k₂ := by
  have hsplit : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
        (interactionWeight k₁ r₁ + interactionWeight k₁ a) * interactionWeight k₂ b) =
      (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
          interactionWeight k₁ r₁ * interactionWeight k₂ b) +
      (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
          interactionWeight k₁ a * interactionWeight k₂ b) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
        interactionWeight k₁ r₁ * interactionWeight k₂ b ≤
      189 * interactionWeight k₁ k₂ := by
    calc ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
            interactionWeight k₁ r₁ * interactionWeight k₂ b
        = ∑ u₁ : Fin n, (∑ r₁ : Fin n, interactionWeight u₁ r₁ * interactionWeight r₁ k₁) *
            ∑ a : Fin n, ∑ b : Fin n, tripleInteractionWeight a b u₁ * interactionWeight k₂ b := by
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [interactionWeight_comm k₁ r₁]; ring
      _ ≤ ∑ u₁ : Fin n, (3 * interactionWeight u₁ k₁) *
            ∑ a : Fin n, ∑ b : Fin n, tripleInteractionWeight a b u₁ * interactionWeight k₂ b := by
          refine Finset.sum_le_sum fun u₁ _ ↦ mul_le_mul_of_nonneg_right
            (sum_interactionWeight_mul_interactionWeight_le u₁ k₁)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (tripleInteractionWeight_nonneg _ _ _) (interactionWeight_nonneg _ _))
      _ = 3 * ∑ a : Fin n, ∑ b : Fin n, ∑ u₁ : Fin n,
            tripleInteractionWeight a b u₁ * interactionWeight k₁ u₁ * interactionWeight k₂ b := by
          have hswap : (∑ u₁ : Fin n, (3 * interactionWeight u₁ k₁) *
              ∑ a : Fin n, ∑ b : Fin n, tripleInteractionWeight a b u₁ * interactionWeight k₂ b) =
              3 * ∑ u₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                tripleInteractionWeight a b u₁ * interactionWeight k₁ u₁ *
                  interactionWeight k₂ b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [interactionWeight_comm u₁ k₁]; ring
          rw [hswap]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact Finset.sum_comm
      _ ≤ 3 * (63 * interactionWeight k₁ k₂) :=
          mul_le_mul_of_nonneg_left (ce_sum_triple_conv_left_le k₁ k₂) (by norm_num)
      _ = 189 * interactionWeight k₁ k₂ := by ring
  have h2 : ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
        interactionWeight k₁ a * interactionWeight k₂ b ≤
      126 * interactionWeight k₁ k₂ := by
    calc ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          interactionWeight u₁ r₁ * tripleInteractionWeight a b u₁ *
            interactionWeight k₁ a * interactionWeight k₂ b
        = ∑ u₁ : Fin n, (∑ r₁ : Fin n, interactionWeight u₁ r₁) *
            ∑ a : Fin n, ∑ b : Fin n,
              tripleInteractionWeight a b u₁ * interactionWeight k₁ a * interactionWeight k₂ b := by
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ u₁ : Fin n, 2 * ∑ a : Fin n, ∑ b : Fin n,
            tripleInteractionWeight a b u₁ * interactionWeight k₁ a * interactionWeight k₂ b := by
          refine Finset.sum_le_sum fun u₁ _ ↦ mul_le_mul_of_nonneg_right
            (sum_interactionWeight_le_two u₁)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (mul_nonneg (tripleInteractionWeight_nonneg _ _ _)
                (interactionWeight_nonneg _ _)) (interactionWeight_nonneg _ _))
      _ = 2 * ∑ u₁ : Fin n, ∑ b : Fin n, ∑ a : Fin n,
            tripleInteractionWeight u₁ b a * interactionWeight k₁ a * interactionWeight k₂ b := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [ce_tripleInteractionWeight_swap13 a b u₁]
      _ ≤ 2 * (63 * interactionWeight k₁ k₂) :=
          mul_le_mul_of_nonneg_left (ce_sum_triple_conv_left_le k₁ k₂) (by norm_num)
      _ = 126 * interactionWeight k₁ k₂ := by ring
  linarith

/-- Four-sum contraction
`∑ u₁ r₁ a b, c^{u₁}_{r₁} c^a_b (c^{k₁}_{r₁} + c^{k₁}_{u₁} + c^{k₁}_a) c^{k₂}_b
≤ 50 n c^{k₁}_{k₂}`. -/
theorem ce_sum_quad_weight_ord3_le {n : ℕ} (k₁ k₂ : Fin n) :
    ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * interactionWeight a b *
        (interactionWeight k₁ r₁ + interactionWeight k₁ u₁ + interactionWeight k₁ a) *
        interactionWeight k₂ b ≤
      50 * (n : ℝ) * interactionWeight k₁ k₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k₁)
  have h1n : 1 ≤ (n : ℝ) * interactionWeight k₁ k₂ := by
    have h := (div_le_iff₀ hn_pos).mp (one_div_le_interactionWeight k₁ k₂)
    linarith
  have hsplit : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * interactionWeight a b *
        (interactionWeight k₁ r₁ + interactionWeight k₁ u₁ + interactionWeight k₁ a) *
        interactionWeight k₂ b) =
      (∑ u₁ : Fin n, ∑ r₁ : Fin n,
          interactionWeight u₁ r₁ * (interactionWeight k₁ u₁ + interactionWeight k₁ r₁)) *
        (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₂ b) +
      (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁) *
        (∑ a : Fin n, ∑ b : Fin n,
          interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA : (∑ u₁ : Fin n, ∑ r₁ : Fin n,
        interactionWeight u₁ r₁ * (interactionWeight k₁ u₁ + interactionWeight k₁ r₁)) *
      (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₂ b) ≤
      32 * (n : ℝ) * interactionWeight k₁ k₂ := by
    have ha := ce_sum_interactionWeight_mul_pair_le k₁
    have hb := ce_sum_interactionWeight_mul_right_le k₂
    have hnn1 : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₂ b :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _)
    calc (∑ u₁ : Fin n, ∑ r₁ : Fin n,
            interactionWeight u₁ r₁ * (interactionWeight k₁ u₁ + interactionWeight k₁ r₁)) *
          (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₂ b)
        ≤ 8 * 4 := mul_le_mul ha hb hnn1 (by norm_num)
      _ = (32 : ℝ) * 1 := by norm_num
      _ ≤ (32 : ℝ) * ((n : ℝ) * interactionWeight k₁ k₂) :=
          mul_le_mul_of_nonneg_left h1n (by norm_num)
      _ = 32 * (n : ℝ) * interactionWeight k₁ k₂ := by ring
  have hB : (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁) *
      (∑ a : Fin n, ∑ b : Fin n,
        interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b) ≤
      18 * (n : ℝ) * interactionWeight k₁ k₂ := by
    have ha := ce_sum_interactionWeight_univ_le n
    have hb := ce_sum_interactionWeight_conv3_le k₁ k₂
    have hnn1 : 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
        interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _))
          (interactionWeight_nonneg _ _)
    exact (mul_le_mul ha hb hnn1 (by positivity)).trans_eq (by ring)
  rw [hsplit]; linarith

/-- Four-sum contraction
`∑ u₁ r₁ a b, c^{u₁}_{r₁} c^a_b (c^{k₁}_{u₁} + c^{k₁}_a) (c^{k₂}_{r₁} + c^{k₂}_b)
≤ 68 n c^{k₁}_{k₂}`. -/
theorem ce_sum_quad_weight_prod_le {n : ℕ} (k₁ k₂ : Fin n) :
    ∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * interactionWeight a b *
        (interactionWeight k₁ u₁ + interactionWeight k₁ a) *
        (interactionWeight k₂ r₁ + interactionWeight k₂ b) ≤
      68 * (n : ℝ) * interactionWeight k₁ k₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k₁)
  have h1n : 1 ≤ (n : ℝ) * interactionWeight k₁ k₂ := by
    have h := (div_le_iff₀ hn_pos).mp (one_div_le_interactionWeight k₁ k₂)
    linarith
  have hsplit : (∑ u₁ : Fin n, ∑ r₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight u₁ r₁ * interactionWeight a b *
        (interactionWeight k₁ u₁ + interactionWeight k₁ a) *
        (interactionWeight k₂ r₁ + interactionWeight k₂ b)) =
      (∑ u₁ : Fin n, ∑ r₁ : Fin n,
          interactionWeight u₁ r₁ * interactionWeight k₁ u₁ * interactionWeight k₂ r₁) *
        (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b) +
      (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁ * interactionWeight k₁ u₁) *
        (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₂ b) +
      (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁ * interactionWeight k₂ r₁) *
        (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₁ a) +
      (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁) *
        (∑ a : Fin n, ∑ b : Fin n,
          interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnn_u : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, interactionWeight a b :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ interactionWeight_nonneg _ _
  have hnn_r (k : Fin n) : 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight a b * interactionWeight k b :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _)
  have hnn_l (k : Fin n) : 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight a b * interactionWeight k a :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _)
  have hnn_c : 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _))
        (interactionWeight_nonneg _ _)
  have h1 : (∑ u₁ : Fin n, ∑ r₁ : Fin n,
        interactionWeight u₁ r₁ * interactionWeight k₁ u₁ * interactionWeight k₂ r₁) *
      (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b) ≤
      18 * (n : ℝ) * interactionWeight k₁ k₂ :=
    (mul_le_mul (ce_sum_interactionWeight_conv3_le k₁ k₂) (ce_sum_interactionWeight_univ_le n)
      hnn_u (mul_nonneg (by norm_num) (interactionWeight_nonneg _ _))).trans_eq (by ring)
  have h2 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁ * interactionWeight k₁ u₁) *
      (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₂ b) ≤
      16 * (n : ℝ) * interactionWeight k₁ k₂ := by
    calc (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁ * interactionWeight k₁ u₁) *
          (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₂ b)
        ≤ 4 * 4 := mul_le_mul (ce_sum_interactionWeight_mul_left_le k₁)
            (ce_sum_interactionWeight_mul_right_le k₂) (hnn_r k₂) (by norm_num)
      _ = (16 : ℝ) * 1 := by norm_num
      _ ≤ (16 : ℝ) * ((n : ℝ) * interactionWeight k₁ k₂) :=
          mul_le_mul_of_nonneg_left h1n (by norm_num)
      _ = 16 * (n : ℝ) * interactionWeight k₁ k₂ := by ring
  have h3 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁ * interactionWeight k₂ r₁) *
      (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₁ a) ≤
      16 * (n : ℝ) * interactionWeight k₁ k₂ := by
    calc (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁ * interactionWeight k₂ r₁) *
          (∑ a : Fin n, ∑ b : Fin n, interactionWeight a b * interactionWeight k₁ a)
        ≤ 4 * 4 := mul_le_mul (ce_sum_interactionWeight_mul_right_le k₂)
            (ce_sum_interactionWeight_mul_left_le k₁) (hnn_l k₁) (by norm_num)
      _ = (16 : ℝ) * 1 := by norm_num
      _ ≤ (16 : ℝ) * ((n : ℝ) * interactionWeight k₁ k₂) :=
          mul_le_mul_of_nonneg_left h1n (by norm_num)
      _ = 16 * (n : ℝ) * interactionWeight k₁ k₂ := by ring
  have h4 : (∑ u₁ : Fin n, ∑ r₁ : Fin n, interactionWeight u₁ r₁) *
      (∑ a : Fin n, ∑ b : Fin n,
        interactionWeight a b * interactionWeight k₁ a * interactionWeight k₂ b) ≤
      18 * (n : ℝ) * interactionWeight k₁ k₂ :=
    (mul_le_mul (ce_sum_interactionWeight_univ_le n) (ce_sum_interactionWeight_conv3_le k₁ k₂)
      hnn_c (by positivity)).trans_eq (by ring)
  rw [hsplit]; linarith

end Papers.arxiv_2111_01594
