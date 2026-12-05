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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Heterogeneous Interaction Weights and Tuple-Covering Scaling Bounds

Formalization of the heterogeneous coupling weights $c^k_{k_1}$, $c_{k_1, k_2, k_3}$, and
$1 / n^{|\{k_1, k_2, k_3, k_4\}| - 1}$, their row-sum and convolution inequalities, and the master
$d$-tuple covering bound from Appendix E of Allmeier and Gast
(`arXiv:2111.01594v1`).

## Main declarations

* `Papers.arxiv_2111_01594.interactionWeight`: pairwise weight $c^k_{k_1} = 1$ if $k = k_1$
  and $1 / n$ otherwise, with row-sum bound `sum_interactionWeight_le_two` and convolution bound
  `sum_interactionWeight_mul_interactionWeight_le`.
* `Papers.arxiv_2111_01594.tripleInteractionWeight`: three-object weight $c_{k_1, k_2, k_3}$
  with `sum_tripleInteractionWeight_middle_le`, `sum_tripleInteractionWeight_mul_le`, and
  `sum_tripleInteractionWeight_sum3_le`.
* `Papers.arxiv_2111_01594.quadInteractionWeight`: four-object weight governing second partial
  derivatives of $Q$ with `sum_quadInteractionWeight_mul_le`.
* `Papers.arxiv_2111_01594.card_filter_subset_range_le`,
  `Papers.arxiv_2111_01594.sum_inv_pow_filter_subset_range_le`: master $d$-tuple covering
  cardinality and $1 / n^{d - 1}$ scaling bounds.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_01594

open Set
open scoped BigOperators

variable {n : ℕ}

/-- Pairwise heterogeneous scaling weight $c^k_{k_1} = 1$ if $k = k_1$ and $1 / n$ otherwise
(Appendix E.1 and Appendix E.2). -/
def interactionWeight (k k₁ : Fin n) : ℝ :=
  if k = k₁ then 1 else 1 / (n : ℝ)

/-- Definitional expansion of `interactionWeight`. -/
theorem interactionWeight_def (k k₁ : Fin n) :
    interactionWeight k k₁ = if k = k₁ then 1 else 1 / (n : ℝ) := rfl

@[simp, grind =] theorem interactionWeight_self (k : Fin n) :
    interactionWeight k k = 1 := by simp [interactionWeight]

theorem interactionWeight_of_ne {k k₁ : Fin n} (h : k ≠ k₁) :
    interactionWeight k k₁ = 1 / (n : ℝ) := by
  simp [interactionWeight, h]

theorem interactionWeight_comm (k k₁ : Fin n) :
    interactionWeight k k₁ = interactionWeight k₁ k := by
  simp only [interactionWeight, eq_comm]

theorem interactionWeight_nonneg (k k₁ : Fin n) : 0 ≤ interactionWeight k k₁ := by
  rw [interactionWeight_def]; split_ifs <;> positivity

theorem one_div_le_interactionWeight (k k₁ : Fin n) :
    1 / (n : ℝ) ≤ interactionWeight k k₁ := by
  have hn : 0 < n := Fin.pos k
  rw [interactionWeight_def]
  split_ifs
  · exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (Nat.cast_nonneg n)
  · exact le_rfl

theorem interactionWeight_le_one (k k₁ : Fin n) : interactionWeight k k₁ ≤ 1 := by
  have hn : 0 < n := Fin.pos k
  rw [interactionWeight_def]
  split_ifs
  · exact le_rfl
  · exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (Nat.cast_nonneg n)

/-- Exact representation $c^k_{k_1} = 1 / n^{|\{k, k_1\}| - 1}$. -/
theorem interactionWeight_eq_inv_pow (k k₁ : Fin n) :
    interactionWeight k k₁ = 1 / (n : ℝ) ^ (({k, k₁} : Finset (Fin n)).card - 1) := by
  rw [interactionWeight_def]
  by_cases h : k = k₁
  · subst h; simp
  · simp [h]

/-- Row sum bound $\sum_{k_1 = 1}^n c^k_{k_1} \le 2$. -/
theorem sum_interactionWeight_le_two (k : Fin n) :
    ∑ k₁ : Fin n, interactionWeight k k₁ ≤ 2 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have hle : ∀ k₁ : Fin n, interactionWeight k k₁ ≤
      (if k = k₁ then (1 : ℝ) else 0) + 1 / (n : ℝ) := by
    intro k₁; rw [interactionWeight_def]
    split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  calc ∑ k₁ : Fin n, interactionWeight k k₁
      ≤ ∑ k₁ : Fin n, ((if k = k₁ then (1 : ℝ) else 0) + 1 / (n : ℝ)) :=
        Finset.sum_le_sum fun k₁ _ ↦ hle k₁
    _ = (∑ k₁ : Fin n, if k = k₁ then (1 : ℝ) else 0) + ∑ _k₁ : Fin n, (1 / (n : ℝ)) :=
        Finset.sum_add_distrib
    _ = 1 + (n : ℝ) * (1 / (n : ℝ)) := by simp
    _ = 2 := by rw [mul_one_div_cancel hn.ne']; norm_num

/-- Column sum bound $\sum_{k = 1}^n c^k_{k_1} \le 2$. -/
theorem sum_interactionWeight_left_le_two (k₁ : Fin n) :
    ∑ k : Fin n, interactionWeight k k₁ ≤ 2 := by
  simpa [interactionWeight_comm] using sum_interactionWeight_le_two k₁

/-- Convolution bound $\sum_{k_1 = 1}^n c^a_{k_1} c^{k_1}_b \le 3 c^a_b$ (Appendix E.2 & E.4). -/
theorem sum_interactionWeight_mul_interactionWeight_le (a b : Fin n) :
    ∑ k₁ : Fin n, interactionWeight a k₁ * interactionWeight k₁ b ≤
      3 * interactionWeight a b := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos a)
  by_cases hab : a = b
  · subst hab
    calc ∑ k₁ : Fin n, interactionWeight a k₁ * interactionWeight k₁ a
        ≤ ∑ k₁ : Fin n, interactionWeight a k₁ * 1 :=
          Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_left
            (interactionWeight_le_one k₁ a) (interactionWeight_nonneg a k₁)
      _ ≤ 2 := by simpa using sum_interactionWeight_le_two a
      _ ≤ 3 * interactionWeight a a := by rw [interactionWeight_self]; norm_num
  · have hterm : ∀ k₁ : Fin n, interactionWeight a k₁ * interactionWeight k₁ b ≤
        (if k₁ = a then 1 / (n : ℝ) else 0) + (if k₁ = b then 1 / (n : ℝ) else 0) +
          1 / (n : ℝ) ^ 2 := by
      intro k₁
      have hsq : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
      by_cases hka : k₁ = a
      · subst hka
        simp only [interactionWeight_self, interactionWeight_of_ne hab, one_mul, ↓reduceIte, hab]
        linarith
      · by_cases hkb : k₁ = b
        · subst hkb
          simp only [interactionWeight_of_ne (Ne.symm hka), interactionWeight_self, mul_one,
            hka, ↓reduceIte]
          linarith
        · simp only [interactionWeight_of_ne (Ne.symm hka), interactionWeight_of_ne hkb,
            hka, hkb, ↓reduceIte]
          ring_nf; exact le_rfl
    calc ∑ k₁ : Fin n, interactionWeight a k₁ * interactionWeight k₁ b
        ≤ ∑ k₁ : Fin n, ((if k₁ = a then 1 / (n : ℝ) else 0) +
            (if k₁ = b then 1 / (n : ℝ) else 0) + 1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k₁ _ ↦ hterm k₁
      _ = 1 / (n : ℝ) + 1 / (n : ℝ) + (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
          simp [Finset.sum_add_distrib]
      _ = 3 * (1 / (n : ℝ)) := by
          have : (n : ℝ) * (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) := by rw [sq]; field_simp [hn.ne']
          linarith
      _ = 3 * interactionWeight a b := by rw [interactionWeight_of_ne hab]

/-- Triple heterogeneous scaling weight $c_{k_1, k_2, k_3}$ equal to $1$ on $k_1 = k_2 = k_3$,
$1 / n$ when two indices coincide, and $1 / n^2$ when all three are distinct (Appendix E.2). -/
def tripleInteractionWeight (k₁ k₂ k₃ : Fin n) : ℝ :=
  if k₁ = k₂ ∧ k₂ = k₃ then 1
  else if k₁ = k₂ ∨ k₂ = k₃ ∨ k₁ = k₃ then 1 / (n : ℝ)
  else 1 / (n : ℝ) ^ 2

/-- Definitional expansion of `tripleInteractionWeight`. -/
theorem tripleInteractionWeight_def (k₁ k₂ k₃ : Fin n) :
    tripleInteractionWeight k₁ k₂ k₃ =
      if k₁ = k₂ ∧ k₂ = k₃ then 1
      else if k₁ = k₂ ∨ k₂ = k₃ ∨ k₁ = k₃ then 1 / (n : ℝ)
      else 1 / (n : ℝ) ^ 2 := rfl

theorem tripleInteractionWeight_nonneg (k₁ k₂ k₃ : Fin n) :
    0 ≤ tripleInteractionWeight k₁ k₂ k₃ := by
  rw [tripleInteractionWeight_def]; split_ifs <;> positivity

theorem tripleInteractionWeight_swap12 (k₁ k₂ k₃ : Fin n) :
    tripleInteractionWeight k₁ k₂ k₃ = tripleInteractionWeight k₂ k₁ k₃ := by
  rw [tripleInteractionWeight_def, tripleInteractionWeight_def]
  have h1 : (k₁ = k₂ ∧ k₂ = k₃) ↔ (k₂ = k₁ ∧ k₁ = k₃) := by
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have h2 : (k₁ = k₂ ∨ k₂ = k₃ ∨ k₁ = k₃) ↔ (k₂ = k₁ ∨ k₁ = k₃ ∨ k₂ = k₃) := by
    simp [eq_comm, or_comm]
  simp [h1, h2]

/-- Exact representation $c_{k_1, k_2, k_3} = 1 / n^{|\{k_1, k_2, k_3\}| - 1}$. -/
theorem tripleInteractionWeight_eq_inv_pow (k₁ k₂ k₃ : Fin n) :
    tripleInteractionWeight k₁ k₂ k₃ =
      1 / (n : ℝ) ^ (({k₁, k₂, k₃} : Finset (Fin n)).card - 1) := by
  rw [tripleInteractionWeight_def]
  by_cases h12 : k₁ = k₂ <;> by_cases h23 : k₂ = k₃
  · subst h12 h23; simp
  · subst h12; simp [h23]
  · subst h23; simp [h12]
  · by_cases h13 : k₁ = k₃
    · subst h13; simp [h12, h23]
    · have hc : ({k₁, k₂, k₃} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      simp [h12, h23, h13, hc]

/-- Pointwise dominance of $c_{k_1, k_2, k_3}$ by pairwise product weights. -/
theorem tripleInteractionWeight_le_sum_mul (k₁ k₂ k₃ : Fin n) :
    tripleInteractionWeight k₁ k₂ k₃ ≤
      interactionWeight k₁ k₂ * interactionWeight k₂ k₃ +
        interactionWeight k₂ k₃ * interactionWeight k₃ k₁ +
        interactionWeight k₃ k₁ * interactionWeight k₁ k₂ := by
  have hn1 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hn2 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
  rw [tripleInteractionWeight_def]
  by_cases h12 : k₁ = k₂ <;> by_cases h23 : k₂ = k₃
  · subst h12 h23; simp
  · subst h12
    have h31 : k₃ ≠ k₁ := Ne.symm h23
    simp only [h23, and_false, ↓reduceIte, true_or, interactionWeight_self,
      interactionWeight_of_ne h23, interactionWeight_of_ne h31]
    nlinarith
  · subst h23
    have h31 : k₂ ≠ k₁ := Ne.symm h12
    simp only [h12, false_and, ↓reduceIte, true_or, or_true, interactionWeight_self,
      interactionWeight_of_ne h12, interactionWeight_of_ne h31]
    nlinarith
  · by_cases h13 : k₁ = k₃
    · subst h13
      have h21 : k₂ ≠ k₁ := Ne.symm h12
      simp only [h12, false_and, ↓reduceIte, or_true, interactionWeight_self,
        interactionWeight_of_ne h12, interactionWeight_of_ne h21]
      nlinarith
    · have h31 : k₃ ≠ k₁ := Ne.symm h13
      simp only [h12, h23, h13, false_and, or_self, ↓reduceIte,
        interactionWeight_of_ne h12, interactionWeight_of_ne h23, interactionWeight_of_ne h31]
      ring_nf; nlinarith

/-- Single-index sum bound $\sum_{k_2 = 1}^n c_{k_1, k_2, k_3} \le 7 c^{k_1}_{k_3}$. -/
theorem sum_tripleInteractionWeight_middle_le (k₁ k₃ : Fin n) :
    ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ k₃ ≤ 7 * interactionWeight k₁ k₃ := by
  have hw := interactionWeight_nonneg k₃ k₁
  have h1 := sum_interactionWeight_mul_interactionWeight_le k₁ k₃
  have h2 := mul_le_mul_of_nonneg_right (sum_interactionWeight_left_le_two k₃) hw
  have h3 := mul_le_mul_of_nonneg_left (sum_interactionWeight_le_two k₁) hw
  calc ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ k₃
      ≤ ∑ k₂ : Fin n, (interactionWeight k₁ k₂ * interactionWeight k₂ k₃ +
          interactionWeight k₂ k₃ * interactionWeight k₃ k₁ +
          interactionWeight k₃ k₁ * interactionWeight k₁ k₂) :=
        Finset.sum_le_sum fun k₂ _ ↦ tripleInteractionWeight_le_sum_mul k₁ k₂ k₃
    _ = (∑ k₂ : Fin n, interactionWeight k₁ k₂ * interactionWeight k₂ k₃) +
        (∑ k₂ : Fin n, interactionWeight k₂ k₃) * interactionWeight k₃ k₁ +
        interactionWeight k₃ k₁ * ∑ k₂ : Fin n, interactionWeight k₁ k₂ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 3 * interactionWeight k₁ k₃ + 2 * interactionWeight k₃ k₁ +
        interactionWeight k₃ k₁ * 2 := by linarith
    _ = 7 * interactionWeight k₁ k₃ := by rw [interactionWeight_comm k₃ k₁]; ring

/-- Double-sum convolution bound
$\sum_{k_1, k_2} c_{k_1, k_2, k_3} (c^k_{k_1} + c^k_{k_2}) \le 42 c^k_{k_3}$ (Appendix E.4). -/
theorem sum_tripleInteractionWeight_mul_le (k k₃ : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      tripleInteractionWeight k₁ k₂ k₃ * (interactionWeight k k₁ + interactionWeight k k₂) ≤
        42 * interactionWeight k k₃ := by
  have hfirst : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₁ ≤ 21 * interactionWeight k k₃ := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₁
        = ∑ k₁ : Fin n, (∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ k₃) *
            interactionWeight k k₁ :=
          Finset.sum_congr rfl fun k₁ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k₁ : Fin n, (7 * interactionWeight k₁ k₃) * interactionWeight k k₁ :=
          Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_right
            (sum_tripleInteractionWeight_middle_le k₁ k₃) (interactionWeight_nonneg k k₁)
      _ = 7 * ∑ k₁ : Fin n, interactionWeight k k₁ * interactionWeight k₁ k₃ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ ↦ by ring
      _ ≤ 7 * (3 * interactionWeight k k₃) :=
          mul_le_mul_of_nonneg_left (sum_interactionWeight_mul_interactionWeight_le k k₃)
            (by norm_num)
      _ = 21 * interactionWeight k k₃ := by ring
  have hsecond : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₂ ≤ 21 * interactionWeight k k₃ := by
    rw [Finset.sum_comm]
    simpa [tripleInteractionWeight_swap12] using hfirst
  calc ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        tripleInteractionWeight k₁ k₂ k₃ * (interactionWeight k k₁ + interactionWeight k k₂)
      = (∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₁) +
          ∑ k₁ : Fin n, ∑ k₂ : Fin n,
            tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₂ := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ 21 * interactionWeight k k₃ + 21 * interactionWeight k k₃ := add_le_add hfirst hsecond
    _ = 42 * interactionWeight k k₃ := by ring

/-- Triple-sum bound $\sum_{k_1, k_2, k_3} c_{k_1, k_2, k_3} (c^k_{k_1} + c^k_{k_2} + c^k_{k_3})
\le 126$ (Appendix E.2). -/
theorem sum_tripleInteractionWeight_sum3_le (k : Fin n) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n,
      tripleInteractionWeight k₁ k₂ k₃ *
        (interactionWeight k k₁ + interactionWeight k k₂ + interactionWeight k k₃) ≤ 126 := by
  have h12 : ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n,
      tripleInteractionWeight k₁ k₂ k₃ *
        (interactionWeight k k₁ + interactionWeight k k₂) ≤ 84 := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n,
          tripleInteractionWeight k₁ k₂ k₃ * (interactionWeight k k₁ + interactionWeight k k₂)
        = ∑ k₃ : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n,
            tripleInteractionWeight k₁ k₂ k₃ *
              (interactionWeight k k₁ + interactionWeight k k₂) :=
          (Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ ≤ ∑ k₃ : Fin n, 42 * interactionWeight k k₃ :=
          Finset.sum_le_sum fun k₃ _ ↦ sum_tripleInteractionWeight_mul_le k k₃
      _ = 42 * ∑ k₃ : Fin n, interactionWeight k k₃ := (Finset.mul_sum _ _ _).symm
      _ ≤ 42 * 2 := mul_le_mul_of_nonneg_left (sum_interactionWeight_le_two k) (by norm_num)
      _ = 84 := by norm_num
  have h3 : ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n,
      tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₃ ≤ 42 := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n,
          tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₃
        = ∑ k₃ : Fin n, (∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ k₃) *
            interactionWeight k k₃ :=
          (Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_comm).trans
            (Finset.sum_comm.trans (Finset.sum_congr rfl fun k₃ _ ↦ by simp only [Finset.sum_mul]))
      _ ≤ ∑ k₃ : Fin n, 14 * interactionWeight k k₃ := by
          refine Finset.sum_le_sum fun k₃ _ ↦ mul_le_mul_of_nonneg_right ?_
            (interactionWeight_nonneg k k₃)
          calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, tripleInteractionWeight k₁ k₂ k₃
              ≤ ∑ k₁ : Fin n, 7 * interactionWeight k₁ k₃ :=
                Finset.sum_le_sum fun k₁ _ ↦ sum_tripleInteractionWeight_middle_le k₁ k₃
            _ = 7 * ∑ k₁ : Fin n, interactionWeight k₁ k₃ := (Finset.mul_sum _ _ _).symm
            _ ≤ 7 * 2 := mul_le_mul_of_nonneg_left (sum_interactionWeight_left_le_two k₃)
                (by norm_num)
            _ = 14 := by norm_num
      _ = 14 * ∑ k₃ : Fin n, interactionWeight k k₃ := (Finset.mul_sum _ _ _).symm
      _ ≤ 14 * 2 := mul_le_mul_of_nonneg_left (sum_interactionWeight_le_two k) (by norm_num)
      _ ≤ 42 := by norm_num
  calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n,
        tripleInteractionWeight k₁ k₂ k₃ *
          (interactionWeight k k₁ + interactionWeight k k₂ + interactionWeight k k₃)
      = (∑ k₁, ∑ k₂, ∑ k₃,
          tripleInteractionWeight k₁ k₂ k₃ * (interactionWeight k k₁ + interactionWeight k k₂)) +
        ∑ k₁, ∑ k₂, ∑ k₃, tripleInteractionWeight k₁ k₂ k₃ * interactionWeight k k₃ := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ 84 + 42 := add_le_add h12 h3
    _ = 126 := by norm_num

/-- Four-object scaling weight $1 / n^{|\{k_1, k_2, k_3, k_4\}| - 1}$ governing second partial
derivatives of $Q$ (Appendix E.4, proof of Lemma E.4). -/
def quadInteractionWeight (k₁ k₂ k₃ k₄ : Fin n) : ℝ :=
  1 / (n : ℝ) ^ (({k₁, k₂, k₃, k₄} : Finset (Fin n)).card - 1)

/-- Definitional expansion of `quadInteractionWeight`. -/
theorem quadInteractionWeight_def (k₁ k₂ k₃ k₄ : Fin n) :
    quadInteractionWeight k₁ k₂ k₃ k₄ =
      1 / (n : ℝ) ^ (({k₁, k₂, k₃, k₄} : Finset (Fin n)).card - 1) := rfl

theorem quadInteractionWeight_nonneg (k₁ k₂ k₃ k₄ : Fin n) :
    0 ≤ quadInteractionWeight k₁ k₂ k₃ k₄ := by
  rw [quadInteractionWeight_def]; positivity

theorem quadInteractionWeight_swap12 (k₁ k₂ k₃ k₄ : Fin n) :
    quadInteractionWeight k₁ k₂ k₃ k₄ = quadInteractionWeight k₂ k₁ k₃ k₄ := by
  rw [quadInteractionWeight_def, quadInteractionWeight_def]
  have hset : ({k₁, k₂, k₃, k₄} : Finset (Fin n)) = {k₂, k₁, k₃, k₄} := by
    ext x; simp [or_left_comm]
  rw [hset]

/-- Pointwise dominance of `quadInteractionWeight` when $k_3 \ne k_4$. -/
theorem quadInteractionWeight_le_of_ne (k₁ k₂ : Fin n) {k₃ k₄ : Fin n} (h34 : k₃ ≠ k₄) :
    quadInteractionWeight k₁ k₂ k₃ k₄ ≤
      (1 / (n : ℝ)) * (interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
        interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
        interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
        interactionWeight k₁ k₄ * interactionWeight k₂ k₄) +
      (1 / (n : ℝ) ^ 2) * interactionWeight k₁ k₂ := by
  have hn_pos : 0 < n := Fin.pos k₁
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hw13_nn := interactionWeight_nonneg k₁ k₃
  have hw23_nn := interactionWeight_nonneg k₂ k₃
  have hw14_nn := interactionWeight_nonneg k₁ k₄
  have hw24_nn := interactionWeight_nonneg k₂ k₄
  have hw12_nn := interactionWeight_nonneg k₁ k₂
  have hprod_nn : 0 ≤ interactionWeight k₁ k₃ * interactionWeight k₂ k₃ ∧
      0 ≤ interactionWeight k₁ k₃ * interactionWeight k₂ k₄ ∧
      0 ≤ interactionWeight k₁ k₄ * interactionWeight k₂ k₃ ∧
      0 ≤ interactionWeight k₁ k₄ * interactionWeight k₂ k₄ :=
    ⟨mul_nonneg hw13_nn hw23_nn, mul_nonneg hw13_nn hw24_nn,
     mul_nonneg hw14_nn hw23_nn, mul_nonneg hw14_nn hw24_nn⟩
  have hterm2_nn : 0 ≤ (1 / (n : ℝ) ^ 2) * interactionWeight k₁ k₂ :=
    mul_nonneg (by positivity) hw12_nn
  have hrhs_3 : (1 / (n : ℝ) ^ 3) ≤
      (1 / (n : ℝ)) * (interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
        interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
        interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
        interactionWeight k₁ k₄ * interactionWeight k₂ k₄) +
      (1 / (n : ℝ) ^ 2) * interactionWeight k₁ k₂ := by
    have h12 := one_div_le_interactionWeight k₁ k₂
    have h3 : (1 / (n : ℝ) ^ 3) ≤ (1 / (n : ℝ) ^ 2) * interactionWeight k₁ k₂ := by
      calc (1 / (n : ℝ) ^ 3) = (1 / (n : ℝ) ^ 2) * (1 / (n : ℝ)) := by ring
        _ ≤ (1 / (n : ℝ) ^ 2) * interactionWeight k₁ k₂ :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
    have hpos : (0 : ℝ) ≤ (1 / (n : ℝ)) * (interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
        interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
        interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
        interactionWeight k₁ k₄ * interactionWeight k₂ k₄) :=
      mul_nonneg hinv_nn (by linarith [hprod_nn.1, hprod_nn.2.1, hprod_nn.2.2.1, hprod_nn.2.2.2])
    linarith
  rw [quadInteractionWeight_def]
  by_cases h1 : k₁ = k₃ ∨ k₁ = k₄
  · by_cases h2 : k₂ = k₃ ∨ k₂ = k₄
    · have hcard : 2 ≤ ({k₁, k₂, k₃, k₄} : Finset (Fin n)).card := by
        have hsub : ({k₃, k₄} : Finset (Fin n)) ⊆ {k₁, k₂, k₃, k₄} := by intro x hx; simp_all
        have hc2 : ({k₃, k₄} : Finset (Fin n)).card = 2 := by simp [h34]
        linarith [Finset.card_le_card hsub]
      have hpow : 1 / (n : ℝ) ^ (({k₁, k₂, k₃, k₄} : Finset (Fin n)).card - 1) ≤ 1 / (n : ℝ) := by
        calc 1 / (n : ℝ) ^ (({k₁, k₂, k₃, k₄} : Finset (Fin n)).card - 1)
            ≤ 1 / (n : ℝ) ^ 1 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))
          _ = 1 / (n : ℝ) := by ring
      have hsum_one : 1 ≤ interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₄ := by
        rcases h1 with h13 | h14 <;> rcases h2 with h23 | h24
        · have : interactionWeight k₁ k₃ * interactionWeight k₂ k₃ = 1 := by simp [h13, h23]
          linarith [hprod_nn.2.1, hprod_nn.2.2.1, hprod_nn.2.2.2]
        · have : interactionWeight k₁ k₃ * interactionWeight k₂ k₄ = 1 := by simp [h13, h24]
          linarith [hprod_nn.1, hprod_nn.2.2.1, hprod_nn.2.2.2]
        · have : interactionWeight k₁ k₄ * interactionWeight k₂ k₃ = 1 := by simp [h14, h23]
          linarith [hprod_nn.1, hprod_nn.2.1, hprod_nn.2.2.2]
        · have : interactionWeight k₁ k₄ * interactionWeight k₂ k₄ = 1 := by simp [h14, h24]
          linarith [hprod_nn.1, hprod_nn.2.1, hprod_nn.2.2.1]
      have hmul := mul_le_mul_of_nonneg_left hsum_one hinv_nn
      linarith
    · push Not at h2
      have hcard : 3 ≤ ({k₁, k₂, k₃, k₄} : Finset (Fin n)).card := by
        have hsub : ({k₂, k₃, k₄} : Finset (Fin n)) ⊆ {k₁, k₂, k₃, k₄} := by intro x hx; simp_all
        have hc3 : ({k₂, k₃, k₄} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h2.1, h2.2]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
        linarith [Finset.card_le_card hsub]
      have hpow : 1 / (n : ℝ) ^ (({k₁, k₂, k₃, k₄} : Finset (Fin n)).card - 1) ≤
          1 / (n : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))
      have hsum_inv : 1 / (n : ℝ) ≤ interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₄ := by
        rcases h1 with h13 | h14
        · have : interactionWeight k₁ k₃ * interactionWeight k₂ k₃ = interactionWeight k₂ k₃ := by
            simp [h13]
          linarith [one_div_le_interactionWeight k₂ k₃,
            hprod_nn.2.1, hprod_nn.2.2.1, hprod_nn.2.2.2]
        · have : interactionWeight k₁ k₄ * interactionWeight k₂ k₄ = interactionWeight k₂ k₄ := by
            simp [h14]
          linarith [one_div_le_interactionWeight k₂ k₄,
            hprod_nn.1, hprod_nn.2.1, hprod_nn.2.2.1]
      have hmul : 1 / (n : ℝ) ^ 2 ≤ (1 / (n : ℝ)) *
          (interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
            interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
            interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
            interactionWeight k₁ k₄ * interactionWeight k₂ k₄) := by
        calc 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) * (1 / (n : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_inv hinv_nn
      linarith
  · push Not at h1
    by_cases h2 : k₂ = k₃ ∨ k₂ = k₄
    · have hcard : 3 ≤ ({k₁, k₂, k₃, k₄} : Finset (Fin n)).card := by
        have hsub : ({k₁, k₃, k₄} : Finset (Fin n)) ⊆ {k₁, k₂, k₃, k₄} := by intro x hx; simp_all
        have hc3 : ({k₁, k₃, k₄} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h1.1, h1.2]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
        linarith [Finset.card_le_card hsub]
      have hpow : 1 / (n : ℝ) ^ (({k₁, k₂, k₃, k₄} : Finset (Fin n)).card - 1) ≤
          1 / (n : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))
      have hsum_inv : 1 / (n : ℝ) ≤ interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₄ := by
        rcases h2 with h23 | h24
        · have : interactionWeight k₁ k₃ * interactionWeight k₂ k₃ = interactionWeight k₁ k₃ := by
            simp [h23]
          linarith [one_div_le_interactionWeight k₁ k₃,
            hprod_nn.2.1, hprod_nn.2.2.1, hprod_nn.2.2.2]
        · have : interactionWeight k₁ k₄ * interactionWeight k₂ k₄ = interactionWeight k₁ k₄ := by
            simp [h24]
          linarith [one_div_le_interactionWeight k₁ k₄,
            hprod_nn.1, hprod_nn.2.1, hprod_nn.2.2.1]
      have hmul : 1 / (n : ℝ) ^ 2 ≤ (1 / (n : ℝ)) *
          (interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
            interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
            interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
            interactionWeight k₁ k₄ * interactionWeight k₂ k₄) := by
        calc 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) * (1 / (n : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_inv hinv_nn
      linarith
    · push Not at h2
      by_cases h12 : k₁ = k₂
      · subst h12
        have hcard : 3 ≤ ({k₁, k₁, k₃, k₄} : Finset (Fin n)).card := by
          have hc3 : ({k₁, k₃, k₄} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h1.1, h1.2]),
              Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
          simpa using hc3.ge
        have hpow : 1 / (n : ℝ) ^ (({k₁, k₁, k₃, k₄} : Finset (Fin n)).card - 1) ≤
            1 / (n : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))
        have hpos : (0 : ℝ) ≤ (1 / (n : ℝ)) * (interactionWeight k₁ k₃ * interactionWeight k₁ k₃ +
            interactionWeight k₁ k₃ * interactionWeight k₁ k₄ +
            interactionWeight k₁ k₄ * interactionWeight k₁ k₃ +
            interactionWeight k₁ k₄ * interactionWeight k₁ k₄) :=
          mul_nonneg hinv_nn
            (by linarith [hprod_nn.1, hprod_nn.2.1, hprod_nn.2.2.1, hprod_nn.2.2.2])
        rw [interactionWeight_self, mul_one]
        linarith
      · have hc4 : ({k₁, k₂, k₃, k₄} : Finset (Fin n)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h1.1, h1.2]),
            Finset.card_insert_of_notMem (by simp [h2.1, h2.2]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
        rw [hc4]; exact hrhs_3

/-- Double-sum bound for `quadInteractionWeight` when $k_3 \ne k_4$ (Appendix E.4):
$\sum_{k_1, k_2} \mathrm{quadInteractionWeight}(k_1, k_2, k_3, k_4) \cdot
\frac{1}{n}(c^k_{k_1} + c^k_{k_2}) \le \frac{28}{n^2}(c^k_{k_3} + c^k_{k_4})$. -/
theorem sum_quadInteractionWeight_mul_le (k : Fin n) {k₃ k₄ : Fin n} (h34 : k₃ ≠ k₄) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      quadInteractionWeight k₁ k₂ k₃ k₄ *
        ((1 / (n : ℝ)) * (interactionWeight k k₁ + interactionWeight k k₂)) ≤
      (28 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) := by
  have hp : ∀ a b : Fin n,
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        interactionWeight k₁ a * interactionWeight k₂ b * interactionWeight k k₁ ≤
        6 * interactionWeight k a := fun a b ↦ by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          interactionWeight k₁ a * interactionWeight k₂ b * interactionWeight k k₁
        = (∑ k₁ : Fin n, interactionWeight k k₁ * interactionWeight k₁ a) *
            ∑ k₂ : Fin n, interactionWeight k₂ b := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
      _ ≤ (3 * interactionWeight k a) * 2 :=
          mul_le_mul (sum_interactionWeight_mul_interactionWeight_le k a)
            (sum_interactionWeight_left_le_two b)
            (Finset.sum_nonneg fun k₂ _ ↦ interactionWeight_nonneg k₂ b)
            (mul_nonneg (by norm_num) (interactionWeight_nonneg k a))
      _ = 6 * interactionWeight k a := by ring
  have h12sum : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k₁ k₂ * interactionWeight k k₁ ≤ 4 := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k₁ k₂ * interactionWeight k k₁
        = ∑ k₁ : Fin n, (∑ k₂ : Fin n, interactionWeight k₁ k₂) * interactionWeight k k₁ :=
          Finset.sum_congr rfl fun k₁ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k₁ : Fin n, 2 * interactionWeight k k₁ :=
          Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_right
            (sum_interactionWeight_le_two k₁) (interactionWeight_nonneg k k₁)
      _ = 2 * ∑ k₁ : Fin n, interactionWeight k k₁ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_interactionWeight_le_two k) (by norm_num)
      _ = 4 := by norm_num
  have hleft : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      quadInteractionWeight k₁ k₂ k₃ k₄ * ((1 / (n : ℝ)) * interactionWeight k k₁) ≤
      (14 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) := by
    have hexpand : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        ((1 / (n : ℝ)) * (interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
          interactionWeight k₁ k₄ * interactionWeight k₂ k₄) +
          (1 / (n : ℝ) ^ 2) * interactionWeight k₁ k₂) *
          ((1 / (n : ℝ)) * interactionWeight k k₁) =
        (1 / (n : ℝ) ^ 2) * (∑ k₁, ∑ k₂,
          interactionWeight k₁ k₃ * interactionWeight k₂ k₃ * interactionWeight k k₁) +
        (1 / (n : ℝ) ^ 2) * (∑ k₁, ∑ k₂,
          interactionWeight k₁ k₃ * interactionWeight k₂ k₄ * interactionWeight k k₁) +
        (1 / (n : ℝ) ^ 2) * (∑ k₁, ∑ k₂,
          interactionWeight k₁ k₄ * interactionWeight k₂ k₃ * interactionWeight k k₁) +
        (1 / (n : ℝ) ^ 2) * (∑ k₁, ∑ k₂,
          interactionWeight k₁ k₄ * interactionWeight k₂ k₄ * interactionWeight k k₁) +
        (1 / (n : ℝ) ^ 3) * ∑ k₁, ∑ k₂, interactionWeight k₁ k₂ * interactionWeight k k₁ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    have hnn2 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have hnn3 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3 := by positivity
    have hb1 := mul_le_mul_of_nonneg_left (hp k₃ k₃) hnn2
    have hb2 := mul_le_mul_of_nonneg_left (hp k₃ k₄) hnn2
    have hb3 := mul_le_mul_of_nonneg_left (hp k₄ k₃) hnn2
    have hb4 := mul_le_mul_of_nonneg_left (hp k₄ k₄) hnn2
    have hb5 := mul_le_mul_of_nonneg_left h12sum hnn3
    have h2inv : 2 * (1 / (n : ℝ)) ≤ interactionWeight k k₃ + interactionWeight k k₄ := by
      linarith [one_div_le_interactionWeight k k₃, one_div_le_interactionWeight k k₄]
    have hcube : (1 / (n : ℝ) ^ 3) * 4 ≤
        (2 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) := by
      calc (1 / (n : ℝ) ^ 3) * 4 = (2 / (n : ℝ) ^ 2) * (2 * (1 / (n : ℝ))) := by ring
        _ ≤ (2 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) :=
            mul_le_mul_of_nonneg_left h2inv (by positivity)
    have hid : (1 / (n : ℝ) ^ 2) * (6 * interactionWeight k k₃) +
        (1 / (n : ℝ) ^ 2) * (6 * interactionWeight k k₃) +
        (1 / (n : ℝ) ^ 2) * (6 * interactionWeight k k₄) +
        (1 / (n : ℝ) ^ 2) * (6 * interactionWeight k k₄) +
        (2 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) =
        (14 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) := by ring
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          quadInteractionWeight k₁ k₂ k₃ k₄ * ((1 / (n : ℝ)) * interactionWeight k k₁)
        ≤ ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          ((1 / (n : ℝ)) * (interactionWeight k₁ k₃ * interactionWeight k₂ k₃ +
            interactionWeight k₁ k₃ * interactionWeight k₂ k₄ +
            interactionWeight k₁ k₄ * interactionWeight k₂ k₃ +
            interactionWeight k₁ k₄ * interactionWeight k₂ k₄) +
            (1 / (n : ℝ) ^ 2) * interactionWeight k₁ k₂) *
            ((1 / (n : ℝ)) * interactionWeight k k₁) :=
          Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦
            mul_le_mul_of_nonneg_right (quadInteractionWeight_le_of_ne k₁ k₂ h34)
              (mul_nonneg (by positivity) (interactionWeight_nonneg k k₁))
      _ ≤ (14 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) := by
          rw [hexpand]; linarith
  have hright : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      quadInteractionWeight k₁ k₂ k₃ k₄ * ((1 / (n : ℝ)) * interactionWeight k k₂) ≤
      (14 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) := by
    rw [Finset.sum_comm]
    simpa [quadInteractionWeight_swap12] using hleft
  calc ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        quadInteractionWeight k₁ k₂ k₃ k₄ *
          ((1 / (n : ℝ)) * (interactionWeight k k₁ + interactionWeight k k₂))
      = (∑ k₁, ∑ k₂,
          quadInteractionWeight k₁ k₂ k₃ k₄ * ((1 / (n : ℝ)) * interactionWeight k k₁)) +
        ∑ k₁, ∑ k₂,
          quadInteractionWeight k₁ k₂ k₃ k₄ * ((1 / (n : ℝ)) * interactionWeight k k₂) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ (14 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) +
        (14 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) :=
        add_le_add hleft hright
    _ = (28 / (n : ℝ) ^ 2) * (interactionWeight k k₃ + interactionWeight k k₄) := by ring

/-- Cardinality bound on $d$-tuples $\kappa : \mathrm{Fin}\, d \to \mathrm{Fin}\, n$ whose range
covers a given finite subset $A \subseteq \mathrm{Fin}\, n$. -/
theorem card_filter_subset_range_le (d : ℕ) (A : Finset (Fin n)) :
    (Finset.univ.filter fun κ : Fin d → Fin n ↦ ∀ a ∈ A, a ∈ Set.range κ).card ≤
      d ^ A.card * n ^ (d - A.card) := by
  induction A using Finset.induction_on generalizing d with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    cases d with
    | zero =>
      have hemp : (Finset.univ.filter fun κ : Fin 0 → Fin n ↦
          ∀ x ∈ insert a A, x ∈ Set.range κ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro κ _ hcov
        rcases hcov a (Finset.mem_insert_self a A) with ⟨i, _⟩
        exact i.elim0
      rw [hemp]; simp
    | succ m =>
      let S_m := Finset.univ.filter fun κ' : Fin m → Fin n ↦ ∀ x ∈ A, x ∈ Set.range κ'
      have hsub : (Finset.univ.filter fun κ : Fin (m + 1) → Fin n ↦
            ∀ x ∈ insert a A, x ∈ Set.range κ) ⊆
          (Finset.univ ×ˢ S_m).image (fun p : Fin (m + 1) × (Fin m → Fin n) ↦
            p.1.insertNth a p.2) := by
        intro κ hκ
        rw [Finset.mem_filter] at hκ
        rcases hκ.2 a (Finset.mem_insert_self a A) with ⟨i, hi⟩
        rw [Finset.mem_image]
        refine ⟨(i, κ ∘ i.succAbove), Finset.mem_product.mpr ⟨Finset.mem_univ i, ?_⟩, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩
          have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
          rcases hκ.2 b (Finset.mem_insert_of_mem hb) with ⟨j, hj⟩
          have hji : j ≠ i := fun h ↦ hba (hj.symm.trans (h ▸ hi))
          rcases Fin.exists_succAbove_eq hji with ⟨j', rfl⟩
          exact ⟨j', hj⟩
        · ext j
          rcases eq_or_ne j i with rfl | hji
          · simp [hi]
          · rcases Fin.exists_succAbove_eq hji with ⟨j', rfl⟩
            simp
      calc (Finset.univ.filter fun κ : Fin (m + 1) → Fin n ↦
              ∀ x ∈ insert a A, x ∈ Set.range κ).card
          ≤ ((Finset.univ ×ˢ S_m).image
              (fun p : Fin (m + 1) × (Fin m → Fin n) ↦ p.1.insertNth a p.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ ×ˢ S_m).card := Finset.card_image_le
        _ = (m + 1) * S_m.card := by simp
        _ ≤ (m + 1) * (m ^ A.card * n ^ (m - A.card)) := Nat.mul_le_mul_left _ (ih m)
        _ ≤ (m + 1) * ((m + 1) ^ A.card * n ^ (m - A.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) _))
        _ = (m + 1) ^ (A.card + 1) * n ^ ((m + 1) - (A.card + 1)) := by
            rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

/-- Master $d$-tuple scaling bound: for any $d \ge 1$ and nonempty $A \subseteq \mathrm{Fin}\, n$,
summing $1 / n^{d - 1}$ over all $\kappa : \mathrm{Fin}\, d \to \mathrm{Fin}\, n$ whose range
covers $A$ is bounded by $d^{|A|} / n^{|A| - 1}$. -/
theorem sum_inv_pow_filter_subset_range_le {d : ℕ} (hd : 1 ≤ d) {A : Finset (Fin n)}
    (hA : A.Nonempty) :
    (∑ _κ ∈ Finset.univ.filter (fun κ : Fin d → Fin n ↦ ∀ a ∈ A, a ∈ Set.range κ),
      (1 / (n : ℝ) ^ (d - 1))) ≤
      (d : ℝ) ^ A.card / (n : ℝ) ^ (A.card - 1) := by
  rcases hA with ⟨a₀, ha₀⟩
  have hn_pos : 0 < n := Fin.pos a₀
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hA_pos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨a₀, ha₀⟩
  by_cases hAd : A.card ≤ d
  · have hcard := card_filter_subset_range_le d A
    have hcardR :
        ((Finset.univ.filter fun κ : Fin d → Fin n ↦ ∀ a ∈ A, a ∈ Set.range κ).card : ℝ) ≤
        (d : ℝ) ^ A.card * (n : ℝ) ^ (d - A.card) := by
      exact_mod_cast hcard
    calc (∑ _κ ∈ Finset.univ.filter (fun κ : Fin d → Fin n ↦ ∀ a ∈ A, a ∈ Set.range κ),
          (1 / (n : ℝ) ^ (d - 1)))
        = ((Finset.univ.filter fun κ : Fin d → Fin n ↦ ∀ a ∈ A, a ∈ Set.range κ).card : ℝ) *
            (1 / (n : ℝ) ^ (d - 1)) := by simp
      _ ≤ ((d : ℝ) ^ A.card * (n : ℝ) ^ (d - A.card)) * (1 / (n : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (d : ℝ) ^ A.card / (n : ℝ) ^ (A.card - 1) := by
          have hexp : d - 1 = (d - A.card) + (A.card - 1) := by omega
          rw [hexp, pow_add]
          field_simp [hn.ne']
  · have hemp : (Finset.univ.filter fun κ : Fin d → Fin n ↦ ∀ a ∈ A, a ∈ Set.range κ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro κ _ hcov
      have hsub : A ⊆ Finset.univ.image κ := fun a ha ↦ by
        rcases hcov a ha with ⟨i, rfl⟩
        exact Finset.mem_image_of_mem κ (Finset.mem_univ i)
      have hle : A.card ≤ d := (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
      omega
    rw [hemp, Finset.sum_empty]
    positivity

end Papers.arxiv_2111_01594
