module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "Dimension Free
   Generalization Bounds for Non Linear Metric Learning", arXiv:2102.03802 (v1),
   https://arxiv.org/abs/2102.03802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03802.DimensionReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Source Discrepancies and Sharp Counterexamples

Explicit counterexamples on genuine parameter families and bounded-norm sample pairs demonstrating
three quantitative constant omissions in `arXiv:2102.03802v1` (one in Section 3, Eq.
``, and two in the proof of Lemma `` in
Section 4.2), motivating the sharp factor-$4$ linear baseline in
`Papers/arxiv_2102_03802/DudleySparseBound.lean` and the constant-$4$ range and $2\sqrt{2}$
threshold repair in `Papers/arxiv_2102_03802/DimensionReduction.lean`.

## Source correspondence

- Section 3 (Eq. ``, lines 220--223):
  `counterexample_linear_bound_const_one`.
- Section 4.2 (``, proof of Lemma ``,
  line 386): `counterexample_lemma5_r_bound`.
- Section 4.2 (``, proof of Lemma ``,
  lines 389 and 394--400): `counterexample_lemma5_coordRestriction`.

## Formalization Notes

1. **Missing factor of $4$ in the Section 3 linear baseline** (`main.tex`, Section 3, Eq.
   ``, lines 220--223): under $\|x_i\|_2, \|x'_i\|_2 \le b$ and
   $\|A A^{\mathsf{T}}\|_F \le M$, the difference $\|x_i - x'_i\|_2^2$ can reach $4 b^2$, so the
   uncentered linear metric-learning Rademacher bound carries a factor of $4$; at $n = d = k = 2$,
   $b = 1$, $M = 1$, $X = I_2$, $X' = -I_2$, and $\mathcal{G} = \{0, E_{00}, E_{10}\}$, the
   Rademacher complexity equals $3/4 > 1 / (2\sqrt{2})$.
2. **Coordinatewise squared-difference bound** (`main.tex`, Section 4.2, proof of Lemma
   ``, line 386): the proof bounds
   $r_j = (\phi(\langle A_{\cdot j}, x_i\rangle) - \phi(\langle A_{\cdot j}, x'_i\rangle))^2$
   by $a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$ from $|\phi(\langle A_{\cdot j}, x_i\rangle)| \le
   a b \|\phi\|_{\mathrm{Lip}}$, omitting the factor of $2$ in the difference of two terms and
   yielding a sharp upper bound of $4 a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$ instead.
3. **Coordinate-restriction concentration and threshold** (`main.tex`, Section 4.2, proof of
   Lemma ``, lines 389 and 394--400): propagating the omitted
   factor of $4$ gives a Bernstein/Hoeffding range of $4 a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$ rather
   than $a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$. At $d = 1, k = 2, l = 1, n = 1, a = b = L = 1$ with
   $\phi = \mathrm{id}$, $A = (1, 0)$, $x_1 = 1$, and $x'_1 = -1$, every coordinate restriction
   `colRestriction A π` violates the claimed threshold $\sqrt{\log 4}$ and fails the stated
   concentration bound at $t = 3/2$.
-/

public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2102_03802

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a]

private lemma unit_sign_rows_norm_le_one :
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let X' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    ∀ i : Fin 1, ‖rowVec X i‖ ≤ 1 ∧ ‖rowVec X' i‖ ≤ 1 := by
  intro X X' i
  fin_cases i
  refine ⟨le_of_sq_le_sq_nonneg zero_le_one ?_, le_of_sq_le_sq_nonneg zero_le_one ?_⟩
  · rw [norm_rowVec_sq]
    simp [X]
  · rw [norm_rowVec_sq]
    simp [X']

/-! ### Counterexample to the Unscaled Constant in Section 3, Eq. `eq:linear_bound` -/

section Section3Errata

/-- Explicit non-degenerate witness at $n = d = k = 2$, $b = 1$, $M = 1$ with $X = I_2$,
$X' = -I_2$, and $\mathcal{G} = \{0, E_{00}, E_{10}\} \subseteq \mathbb{R}^{2 \times 2}$ satisfying
$\|x_i\|_2 \le 1$, $\|x'_i\|_2 \le 1$, and $\|A A^{\mathsf{T}}\|_F \le 1$ for all $A \in
\mathcal{G}$, for which $\mathfrak{R}(\mathcal{F}_{X, X', 2}(\mathcal{G})) = 3/4 >
\frac{b^2 \sup_{A \in \mathcal{G}} \|A A^{\mathsf{T}}\|_F}{k \sqrt{n}} = \frac{1}{2\sqrt{2}}$. -/
theorem counterexample_linear_bound_const_one :
    ∃ (X X' : Matrix (Fin 2) (Fin 2) ℝ) (𝒢 : Set (Matrix (Fin 2) (Fin 2) ℝ)),
      𝒢.Nonempty ∧
      (∀ i : Fin 2, ‖rowVec X i‖ ≤ 1 ∧ ‖rowVec X' i‖ ≤ 1) ∧
      (∀ A ∈ 𝒢, ‖A * Aᵀ‖ ≤ 1) ∧
      ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' id 𝒢) = 3 / 4 ∧
      (1 : ℝ) ^ 2 * 1 / (2 * Real.sqrt 2) <
        ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' id 𝒢) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X' : Matrix (Fin 2) (Fin 2) ℝ := -1
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1
  let 𝒢 : Set (Matrix (Fin 2) (Fin 2) ℝ) := {0, E₀, E₁}
  have h𝒢_ne : 𝒢.Nonempty := ⟨0, by simp [𝒢]⟩
  have hrows : ∀ i : Fin 2, ‖rowVec X i‖ ≤ 1 ∧ ‖rowVec X' i‖ ≤ 1 := fun i ↦ by
    refine ⟨le_of_sq_le_sq_nonneg zero_le_one ?_, le_of_sq_le_sq_nonneg zero_le_one ?_⟩
    · rw [norm_rowVec_sq, Fin.sum_univ_two]
      fin_cases i <;> norm_num [X, Matrix.one_apply]
    · rw [norm_rowVec_sq, Fin.sum_univ_two]
      fin_cases i <;> norm_num [X', Matrix.one_apply]
  have hfrob : ∀ A ∈ 𝒢, ‖A * Aᵀ‖ ≤ 1 := by
    rintro A (rfl | rfl | rfl)
    · simp
    · refine le_of_sq_le_sq_nonneg zero_le_one ?_
      rw [frobenius_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [E₀, Matrix.mul_apply, Fin.sum_univ_two]
    · refine le_of_sq_le_sq_nonneg zero_le_one ?_
      rw [frobenius_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [E₁, Matrix.mul_apply, Fin.sum_univ_two]
  let v₀ : Fin 2 → ℝ := 0
  let v₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let v₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let S : Finset (Fin 2 → ℝ) := {v₀, v₁, v₂}
  have hd0 : (fun i : Fin 2 ↦ inducedDistance id (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (rowVec X i) (rowVec X' i)) = v₀ := by
    ext i
    rw [inducedDistance_eq_sum, Fin.sum_univ_two]
    simp [PiLp.inner_apply, v₀]
  have hd1 : (fun i : Fin 2 ↦ inducedDistance id E₀ (rowVec X i) (rowVec X' i)) = v₁ := by
    ext i
    rw [inducedDistance_eq_sum, Fin.sum_univ_two]
    fin_cases i <;>
      norm_num [PiLp.inner_apply, Fin.sum_univ_two, E₀, X, X', v₁, Matrix.one_apply]
  have hd2 : (fun i : Fin 2 ↦ inducedDistance id E₁ (rowVec X i) (rowVec X' i)) = v₂ := by
    ext i
    rw [inducedDistance_eq_sum, Fin.sum_univ_two]
    fin_cases i <;>
      norm_num [PiLp.inner_apply, Fin.sum_univ_two, E₁, X, X', v₂, Matrix.one_apply]
  have hS_eq : sampleDistanceVectors X X' id 𝒢 = (S : Set (Fin 2 → ℝ)) := by
    ext v
    simp only [mem_sampleDistanceVectors_iff, 𝒢, S, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.coe_insert, Finset.coe_singleton]
    constructor
    · rintro ⟨A, rfl | rfl | rfl, rfl⟩
      · exact Or.inl hd0
      · exact Or.inr (Or.inl hd1)
      · exact Or.inr (Or.inr hd2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, hd0.symm⟩
      · exact ⟨E₀, Or.inr (Or.inl rfl), hd1.symm⟩
      · exact ⟨E₁, Or.inr (Or.inr rfl), hd2.symm⟩
  have hS_ne : S.Nonempty := by simp [S]
  have hrad : ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' id 𝒢) = 3 / 4 := by
    classical
    rw [hS_eq, ProbabilityTheory.rademacherComplexity_coe_finset S hS_ne]
    let e : ℤˣ × ℤˣ ≃ (Fin 2 → ℤˣ) := (finTwoArrowEquiv ℤˣ).symm
    let term : (Fin 2 → ℤˣ) → ℝ := fun ε ↦
      S.sup' hS_ne fun v ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * v i
    have hsup_val : ∀ a b : ℤˣ,
        term (e (a, b)) = max 0 (max ((a : ℤ) : ℝ) ((b : ℤ) : ℝ)) := fun a b ↦ by
      have hne_pair : ({v₁, v₂} : Finset (Fin 2 → ℝ)).Nonempty := by simp
      have hne_sing : ({v₂} : Finset (Fin 2 → ℝ)).Nonempty := by simp
      dsimp [term, S]
      rw [Finset.sup'_insert hne_pair, Finset.sup'_insert hne_sing, Finset.sup'_singleton]
      simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
        show e (a, b) 0 = a from rfl, show e (a, b) 1 = b from rfl]
      have h0 : (2 : ℝ)⁻¹ * (((a : ℤ) : ℝ) * v₀ 0 + ((b : ℤ) : ℝ) * v₀ 1) = 0 := by
        norm_num [v₀]
      have h1 : (2 : ℝ)⁻¹ * (((a : ℤ) : ℝ) * v₁ 0 + ((b : ℤ) : ℝ) * v₁ 1) = ((a : ℤ) : ℝ) := by
        norm_num [v₁]
        ring
      have h2 : (2 : ℝ)⁻¹ * (((a : ℤ) : ℝ) * v₂ 0 + ((b : ℤ) : ℝ) * v₂ 1) = ((b : ℤ) : ℝ) := by
        norm_num [v₂]
        ring
      rw [h0, h1, h2]
    have hexp_eq :
        (@Finset.univ (Fin 2 → ℤˣ)
          (@Pi.instFintype (Fin 2) (fun _ ↦ ℤˣ) (Classical.decEq (Fin 2)) _ _)).expect term =
        (@Finset.univ (Fin 2 → ℤˣ)
          (@Pi.instFintype (Fin 2) (fun _ ↦ ℤˣ) (inferInstance : DecidableEq (Fin 2)) _ _)).expect
          term := by congr!
    refine hexp_eq.trans ?_
    rw [← Fintype.expect_equiv e (fun p ↦ term (e p)) term (fun _ ↦ rfl),
      Finset.expect_eq_sum_div_card, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.card_product, show (Finset.univ : Finset ℤˣ).card = 2 by decide,
      show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [hsup_val, Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
    norm_num
  refine ⟨X, X', 𝒢, h𝒢_ne, hrows, hfrob, hrad, ?_⟩
  rw [hrad]
  have hlt_sq : ((1 : ℝ) ^ 2 * 1 / (2 * Real.sqrt 2)) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

end Section3Errata

/-! ### Counterexamples to Intermediate Estimates in Section 4.2 -/

section Section42Errata

/-- Explicit witness at $d = 1, k = 1, n = 1, a = b = L = 1$ with $\phi = \mathrm{id}$,
$A = (1) \in \mathcal{G}_1^1$, $x_0 = 1$, and $x'_0 = -1$ showing that the coordinatewise
squared difference $(\phi(\langle A_{\cdot 0}, x_0\rangle) -
\phi(\langle A_{\cdot 0}, x'_0\rangle))^2$ and the induced distance
$\rho_{1, f^*_A}(x_0, x'_0)$ both equal $4 > a^2 b^2 L^2 = 1$. -/
theorem counterexample_lemma5_r_bound :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (X X' : Matrix (Fin 1) (Fin 1) ℝ) (ϕ : ℝ → ℝ),
      A ∈ boundedAmplificationBall 1 1 1 ∧
      (∀ i : Fin 1, ‖rowVec X i‖ ≤ 1 ∧ ‖rowVec X' i‖ ≤ 1) ∧
      ϕ 0 = 0 ∧
      (∀ u v : ℝ, |ϕ u - ϕ v| ≤ 1 * |u - v|) ∧
      (ϕ ⟪colVec A 0, rowVec X 0⟫ - ϕ ⟪colVec A 0, rowVec X' 0⟫) ^ 2 = 4 ∧
      (1 : ℝ) ^ 2 * 1 ^ 2 * 1 ^ 2 <
        (ϕ ⟪colVec A 0, rowVec X 0⟫ - ϕ ⟪colVec A 0, rowVec X' 0⟫) ^ 2 ∧
      inducedDistance ϕ A (rowVec X 0) (rowVec X' 0) = 4 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let X' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let ϕ : ℝ → ℝ := id
  refine ⟨A, X, X', ϕ, ?_, unit_sign_rows_norm_le_one, rfl, fun u v ↦ by simp [ϕ], ?_⟩
  · rw [mem_boundedAmplificationBall_iff, A.maxColEuclideanNorm_le_iff_colL2Norm zero_le_one]
    intro j
    fin_cases j
    refine le_of_sq_le_sq_nonneg zero_le_one ?_
    rw [A.colL2Norm_sq]
    simp [A]
  · have hinner1 : ⟪colVec A 0, rowVec X 0⟫ = 1 := by simp [PiLp.inner_apply, A, X]
    have hinner2 : ⟪colVec A 0, rowVec X' 0⟫ = -1 := by simp [PiLp.inner_apply, A, X']
    have hr : (ϕ ⟪colVec A 0, rowVec X 0⟫ - ϕ ⟪colVec A 0, rowVec X' 0⟫) ^ 2 = 4 := by
      rw [hinner1, hinner2]
      norm_num [ϕ]
    refine ⟨hr, ?_, ?_⟩
    · rw [hr]
      norm_num
    · rw [inducedDistance_eq_sum]
      simp [hr]

/-- Explicit witness at $d = 1, k = 2, l = 1, n = 1, a = b = L = 1$ with $\phi = \mathrm{id}$,
$A = (1, 0) \in \mathcal{G}_1^2$, $x_0 = 1$, and $x'_0 = -1$ showing that every $1$-column
coordinate restriction `colRestriction A π` has $|\rho_{2, f^*_A}(x_0, x'_0) -
\rho_{1, f^*_{A \pi}}(x_0, x'_0)| = 2$, violating both the uniform deviation probability bound
at $t = 3/2$ and the approximation threshold $\sqrt{\log 4}$. -/
theorem counterexample_lemma5_coordRestriction :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (X X' : Matrix (Fin 1) (Fin 1) ℝ) (ϕ : ℝ → ℝ),
      0 < (1 : ℕ) ∧ 1 ≤ 2 ∧
      A ∈ boundedAmplificationBall 1 2 1 ∧
      (∀ i : Fin 1, ‖rowVec X i‖ ≤ 1 ∧ ‖rowVec X' i‖ ≤ 1) ∧
      ϕ 0 = 0 ∧
      (∀ u v : ℝ, |ϕ u - ϕ v| ≤ 1 * |u - v|) ∧
      inducedDistance ϕ A (rowVec X 0) (rowVec X' 0) = 2 ∧
      (∀ π : Fin 1 → Fin 2,
        |inducedDistance ϕ A (rowVec X 0) (rowVec X' 0) -
          inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0)| = 2) ∧
      (((Finset.univ.filter fun π : Fin 1 → Fin 2 ↦
            (3 / 2 : ℝ) < |inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0) -
              inducedDistance ϕ A (rowVec X 0) (rowVec X' 0)|).card : ℝ) /
          ((Finset.univ : Finset (Fin 1 → Fin 2)).card : ℝ) = 1 ∧
        2 * (1 : ℝ) * Real.exp (- 1 * (3 / 2 : ℝ) ^ 2 / (1 * 1 * 1) ^ 4) < 1) ∧
      (∀ π : Fin 1 → Fin 2,
        (1 : ℝ) ^ 2 * 1 ^ 2 * 1 ^ 2 * Real.sqrt (Real.log (4 * 1)) / Real.sqrt 1 <
          |inducedDistance ϕ A (rowVec X 0) (rowVec X' 0) -
            inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0)|) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let X' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let ϕ : ℝ → ℝ := id
  refine ⟨A, X, X', ϕ, by decide, by decide, ?_, unit_sign_rows_norm_le_one, rfl,
    fun u v ↦ by simp [ϕ], ?_⟩
  · rw [mem_boundedAmplificationBall_iff, A.maxColEuclideanNorm_le_iff_colL2Norm zero_le_one]
    intro j
    fin_cases j
    · refine le_of_sq_le_sq_nonneg zero_le_one ?_
      rw [A.colL2Norm_sq]
      simp [A]
    · refine le_of_sq_le_sq_nonneg zero_le_one ?_
      rw [A.colL2Norm_sq]
      simp [A]
  · have hA0_X : ⟪colVec A 0, rowVec X 0⟫ = 1 := by simp [PiLp.inner_apply, A, X]
    have hA0_X' : ⟪colVec A 0, rowVec X' 0⟫ = -1 := by simp [PiLp.inner_apply, A, X']
    have hA1_X : ⟪colVec A 1, rowVec X 0⟫ = 0 := by simp [PiLp.inner_apply, A, X]
    have hA1_X' : ⟪colVec A 1, rowVec X' 0⟫ = 0 := by simp [PiLp.inner_apply, A, X']
    have hdistA : inducedDistance ϕ A (rowVec X 0) (rowVec X' 0) = 2 := by
      rw [inducedDistance_eq_sum, Fin.sum_univ_two, hA0_X, hA0_X', hA1_X, hA1_X']
      norm_num [ϕ]
    have hdiff_rev : ∀ π : Fin 1 → Fin 2,
        |inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0) -
          inducedDistance ϕ A (rowVec X 0) (rowVec X' 0)| = 2 := by
      intro π
      generalize hj : π 0 = j
      fin_cases j
      · have hj0 : π 0 = 0 := hj
        have hdistC : inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0) = 4 := by
          rw [inducedDistance_eq_sum]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            colVec_colRestriction, hj0, id_eq, ϕ]
          rw [hA0_X, hA0_X']
          norm_num
        rw [hdistC, hdistA]
        norm_num
      · have hj1 : π 0 = 1 := hj
        have hdistC : inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0) = 0 := by
          rw [inducedDistance_eq_sum]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            colVec_colRestriction, hj1, id_eq, ϕ]
          rw [hA1_X, hA1_X']
          norm_num
        rw [hdistC, hdistA]
        norm_num
    have hdiff : ∀ π : Fin 1 → Fin 2,
        |inducedDistance ϕ A (rowVec X 0) (rowVec X' 0) -
          inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0)| = 2 := fun π ↦ by
      rw [abs_sub_comm]
      exact hdiff_rev π
    refine ⟨hdistA, hdiff, ⟨?_, ?_⟩, ?_⟩
    · have hfilt :
          (Finset.univ.filter fun π : Fin 1 → Fin 2 ↦
            (3 / 2 : ℝ) < |inducedDistance ϕ (colRestriction A π) (rowVec X 0) (rowVec X' 0) -
              inducedDistance ϕ A (rowVec X 0) (rowVec X' 0)|) = Finset.univ := by
        refine Finset.filter_true_of_mem fun π _ ↦ ?_
        rw [hdiff_rev π]
        norm_num
      rw [hfilt]
      simp
    · have hexp_le : Real.exp (- 1 * (3 / 2 : ℝ) ^ 2 / (1 * 1 * 1) ^ 4) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_neg_one_lt_half]
    · intro π
      rw [hdiff π]
      have hlog4 : Real.log 4 < 4 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]
        push_cast
        linarith [Real.log_two_lt_d9]
      have hsqrt_lt : Real.sqrt (Real.log 4) < 2 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
        linarith
      simpa using hsqrt_lt

end Section42Errata

end Papers.arxiv_2102_03802
