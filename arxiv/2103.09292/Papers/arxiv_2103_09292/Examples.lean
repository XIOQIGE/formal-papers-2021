module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Second Order Transfer
   Equations; and Generalizations to Arbitrary Orders", arXiv:2103.09292,
   https://arxiv.org/abs/2103.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2103_09292.TransferEquationCore

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Examples of Holomorphic Transfer Equations

This module formalizes the motivating Fibonacci / Binet example from Section 1 (``)
and the three $k$-th order transfer equation examples from the unnumbered `Some Examples` section
of James David Nixon's preprint *Second Order Transfer Equations; and Generalizations to Arbitrary
Orders* (`arXiv:2103.09292v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_09292.binet_transfer_solution` and
  `Papers.arxiv_2103_09292.binet_transfer_solution_branch`: entire Fibonacci Binet solutions to
  `y (s + 2) = y s + y (s + 1)`.
* `Papers.arxiv_2103_09292.example1F` and
  `Papers.arxiv_2103_09292.exists_example1_solution`: entire solution of the exponential-sum
  transfer equation `y (s + k) = ∑ i : Fin k, exp (s + y (s + i))`.
* `Papers.arxiv_2103_09292.example2F`,
  `Papers.arxiv_2103_09292.example2_nonvanish_of_im_ne_one`,
  `Papers.arxiv_2103_09292.exists_example2_strip_solutions`,
  `Papers.arxiv_2103_09292.example2_eq_zero_of_leftBounded`, and
  `Papers.arxiv_2103_09292.exists_example2_punctured_solution`: the rational transfer equation on
  the three horizontal strips avoiding `±i`, left-bounded uniqueness forcing vanishing on each
  strip, and holomorphic extension to `D₀ := {s : ℂ | ¬ ∃ m : ℕ, s = m + I ∨ s = m - I}`.
* `Papers.arxiv_2103_09292.example3F`,
  `Papers.arxiv_2103_09292.exists_example3_solution_leftBounded`,
  `Papers.arxiv_2103_09292.exists_example3_solution`, and
  `Papers.arxiv_2103_09292.example3_left_asymptotic`: entire left-bounded solution of the
  Gaussian-factor transfer equation `y (s + k) = exp ((∏ i : Fin k, y (s + i)) - s ^ 2)` together
  with its Gaussian decay and left asymptotic `y s / exp (-((s - k) ^ 2)) → 1` as `Re(s) → -∞` on
  horizontal strips.

## Source correspondence

* Section 1 (``), display `(60)–(68)`: `binet_transfer_solution_branch` and
  `binet_transfer_solution`.
* `Some Examples`, lines 369–377: `example1F`, `exists_example1_solution_leftBounded`, and
  `exists_example1_solution`.
* `Some Examples`, lines 381–389: `example2F`, `exists_example2_strip_solutions`,
  `example2_eq_zero_of_leftBounded`, and `exists_example2_punctured_solution`.
* `Some Examples`, lines 394–403: `example3F`, `exists_example3_solution_leftBounded`,
  `exists_example3_solution`, and `example3_left_asymptotic`.

## Formalization Notes

* In `Some Examples` (`arXiv:2103.09292v1`, line 385), the domain of the rational example is
  written $\mathbb{C} \setminus \{m \pm i : m \in \mathbb{N},\, m \ge 1\}$, omitting $m = 0$ where
  $1 + s^2 = 0$ at $s = \pm i$; here `D₀` excludes all $m \in \mathbb{N}$ (including $m = 0$).
* In `Some Examples` (`arXiv:2103.09292v1`, line 403), the asymptotic of the Gaussian-factor
  solution is printed as $e^{(s - k)^2}$ rather than $e^{-(s - k)^2}$.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2103_09292

/-! ### Private auxiliary bounds -/

private theorem compact_norm_bound {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ K, ‖s‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun s hs ↦ ?_⟩
  have hmem := hR hs
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left R 0)

/-! ### Section 1: Fibonacci / Binet Transfer Solution -/

/-- Branch-general complex Binet solution: for any choice of logarithms `lφ, lψ : ℂ` with
`Complex.exp lφ = φ` and `Complex.exp lψ = ψ`, `s ↦ (exp (lφ * s) - exp (lψ * s)) / (φ - ψ)` is
entire and satisfies `y (s + 2) = y s + y (s + 1)`. -/
theorem binet_transfer_solution_branch {lφ lψ : ℂ}
    (hlφ : Complex.exp lφ = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ))
    (hlψ : Complex.exp lψ = (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let ψ : ℝ := (1 - Real.sqrt 5) / 2
    let y : ℂ → ℂ := fun s ↦ (Complex.exp (lφ * s) - Complex.exp (lψ * s)) / ((φ : ℂ) - (ψ : ℂ))
    Differentiable ℂ y ∧ ∀ s : ℂ, y (s + 2) = y s + y (s + 1) := by
  dsimp only
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_sq_r : φ ^ 2 = φ + 1 := by
    dsimp [φ]
    ring_nf
    rw [h5]
    ring
  have hψ_sq_r : ψ ^ 2 = ψ + 1 := by
    dsimp [ψ]
    ring_nf
    rw [h5]
    ring
  have hφ_sq : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast hφ_sq_r
  have hψ_sq : (ψ : ℂ) ^ 2 = (ψ : ℂ) + 1 := by exact_mod_cast hψ_sq_r
  refine ⟨?_, fun s ↦ ?_⟩
  · refine (((((differentiable_const lφ).mul differentiable_id).cexp).sub
      (((differentiable_const lψ).mul differentiable_id).cexp)).div_const _)
  · have hstep : ∀ (l c : ℂ), Complex.exp l = c → c ^ 2 = c + 1 →
        Complex.exp (l * (s + 2)) = Complex.exp (l * s) + Complex.exp (l * (s + 1)) := by
      intro l c hl hcsq
      calc
        Complex.exp (l * (s + 2)) = Complex.exp (l * s + (l + l)) := by ring_nf
        _ = Complex.exp (l * s) * (Complex.exp l * Complex.exp l) := by
          rw [Complex.exp_add, Complex.exp_add]
        _ = Complex.exp (l * s) * (c ^ 2) := by rw [hl, sq]
        _ = Complex.exp (l * s) * (c + 1) := by rw [hcsq]
        _ = Complex.exp (l * s) + Complex.exp (l * s) * Complex.exp l := by rw [hl]; ring
        _ = Complex.exp (l * s) + Complex.exp (l * (s + 1)) := by
          rw [← Complex.exp_add]; ring_nf
    rw [hstep lφ (φ : ℂ) hlφ hφ_sq, hstep lψ (ψ : ℂ) hlψ hψ_sq]
    ring

/-- Principal-branch complex Binet solution to the Fibonacci second-order transfer equation
`y (s + 2) = y s + y (s + 1)`. -/
theorem binet_transfer_solution :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let ψ : ℝ := (1 - Real.sqrt 5) / 2
    let y : ℂ → ℂ := fun s ↦ ((φ : ℂ) ^ s - (ψ : ℂ) ^ s) / ((φ : ℂ) - (ψ : ℂ))
    Differentiable ℂ y ∧ ∀ s : ℂ, y (s + 2) = y s + y (s + 1) := by
  dsimp only
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hφ_ne : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [φ]; linarith)
  have hψ_ne : (ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [ψ]; linarith)
  obtain ⟨hdiff, hrec⟩ :=
    binet_transfer_solution_branch (Complex.exp_log hφ_ne) (Complex.exp_log hψ_ne)
  have hy_eq : (fun s : ℂ ↦ ((φ : ℂ) ^ s - (ψ : ℂ) ^ s) / ((φ : ℂ) - (ψ : ℂ))) =
      fun s : ℂ ↦ (Complex.exp (Complex.log (φ : ℂ) * s) -
        Complex.exp (Complex.log (ψ : ℂ) * s)) / ((φ : ℂ) - (ψ : ℂ)) := by
    ext s
    rw [Complex.cpow_def_of_ne_zero hφ_ne s, Complex.cpow_def_of_ne_zero hψ_ne s]
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [hy_eq]
    exact hdiff
  · rw [Complex.cpow_def_of_ne_zero hφ_ne (s + 2), Complex.cpow_def_of_ne_zero hψ_ne (s + 2),
      Complex.cpow_def_of_ne_zero hφ_ne s, Complex.cpow_def_of_ne_zero hψ_ne s,
      Complex.cpow_def_of_ne_zero hφ_ne (s + 1), Complex.cpow_def_of_ne_zero hψ_ne (s + 1)]
    exact hrec s

/-- On natural-number arguments `n : ℕ`, the Binet function starts at `y 0 = 0`, `y 1 = 1` and
satisfies the Fibonacci recursion `y (n + 2) = y n + y (n + 1)`. -/
theorem binet_transfer_solution_nat :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let ψ : ℝ := (1 - Real.sqrt 5) / 2
    let y : ℂ → ℂ := fun s ↦ ((φ : ℂ) ^ s - (ψ : ℂ) ^ s) / ((φ : ℂ) - (ψ : ℂ))
    y 0 = 0 ∧ y 1 = 1 ∧ ∀ n : ℕ, y ((n + 2 : ℕ) : ℂ) = y n + y ((n + 1 : ℕ) : ℂ) := by
  dsimp only
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hsqrt5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdiff_ne : (φ : ℂ) - (ψ : ℂ) ≠ 0 := by
    have hr : φ - ψ = Real.sqrt 5 := by dsimp [φ, ψ]; ring
    exact_mod_cast hr.trans_ne hsqrt5
  obtain ⟨_, hrec⟩ := binet_transfer_solution
  refine ⟨by simp, by rw [Complex.cpow_one, Complex.cpow_one, div_self hdiff_ne], fun n ↦ ?_⟩
  simpa [Nat.cast_add, add_assoc] using hrec (n : ℂ)

/-! ### Exponential-Sum Transfer Equation -/

/-- The exponential-sum transfer kernel `F (s, z) = ∑ i : Fin k, exp (s + z i)`. -/
noncomputable def example1F (k : ℕ) (s : ℂ) (z : Fin k → ℂ) : ℂ :=
  ∑ i : Fin k, Complex.exp (s + z i)

/-- Definitional equality for `example1F`. -/
theorem example1F_def (k : ℕ) :
    example1F k = fun s z ↦ ∑ i : Fin k, Complex.exp (s + z i) := by
  unfold example1F
  rfl

/-- Evaluation lemma for `example1F`. -/
@[simp, grind =]
theorem example1F_apply (k : ℕ) (s : ℂ) (z : Fin k → ℂ) :
    example1F k s z = ∑ i : Fin k, Complex.exp (s + z i) := by
  unfold example1F
  rfl

/-- Existence of an entire left-bounded holomorphic solution to the exponential-sum transfer
equation `y (s + k) = ∑ i : Fin k, exp (s + y (s + i))`. -/
theorem exists_example1_solution_leftBounded (k : ℕ) :
    ∃ y : ℂ → ℂ, Differentiable ℂ y ∧
      (∀ s : ℂ, y (s + k) = ∑ i : Fin k, Complex.exp (s + y (s + i))) ∧
      ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ →
        ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → ‖y s‖ ≤ δ := by
  have hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ example1F k p.1 p.2)
      (Set.univ ×ˢ Set.univ.pi fun _ ↦ Set.univ) := by
    have hd : Differentiable ℂ
        (fun p : ℂ × (Fin k → ℂ) ↦ ∑ i : Fin k, Complex.exp (p.1 + p.2 i)) := by
      refine Differentiable.fun_sum fun i _ ↦ ?_
      have h1 : Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ p.1) := differentiable_fst
      have h2 : Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ p.2 i) :=
        (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin k ↦ ℂ) i).comp
          (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := Fin k → ℂ))
      exact (h1.add h2).cexp
    simpa only [example1F_apply] using hd.differentiableOn
  have hF_sum : ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K → ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖example1F k (s - j) z - 0‖ ≤ c j := by
    intro K _ hK N _ hN
    obtain ⟨R_K, _, hRK⟩ := compact_norm_bound hK
    obtain ⟨R_N, _, hRN⟩ := compact_norm_bound hN
    let c : ℕ → ℝ := fun j ↦ (k : ℝ) * Real.exp (R_K + R_N) * (Real.exp (-1)) ^ j
    refine ⟨c, ?_, fun j _ s hs z hz ↦ ?_⟩
    · have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left _
    · rw [sub_zero, example1F_apply]
      calc
        ‖∑ i : Fin k, Complex.exp (s - j + z i)‖
          ≤ ∑ i : Fin k, ‖Complex.exp (s - j + z i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin k, Real.exp (R_K + R_N) * (Real.exp (-1)) ^ j := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Complex.norm_exp]
          have hs_re : s.re ≤ R_K :=
            (le_trans (le_abs_self _) (Complex.abs_re_le_norm s)).trans (hRK s hs)
          have hz_re : (z i).re ≤ R_N :=
            (le_trans (le_abs_self _) (Complex.abs_re_le_norm (z i))).trans (hRN (z i) (hz i))
          have hre : (s - (j : ℂ) + z i).re ≤ R_K + R_N + (j : ℕ) * (-1 : ℝ) := by
            simp only [add_re, sub_re, natCast_re]
            linarith
          calc
            Real.exp (s - (j : ℂ) + z i).re
              ≤ Real.exp (R_K + R_N + (j : ℕ) * (-1 : ℝ)) := Real.exp_le_exp.mpr hre
            _ = Real.exp (R_K + R_N) * (Real.exp (-1)) ^ j := by
              rw [Real.exp_add, Real.exp_nat_mul]
        _ = c j := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
          ring
  obtain ⟨y, hy_diff, _, hy_eq, δ, hδ, _, hy_bd⟩ :=
    exists_holomorphic_transfer_solution_leftBounded isHorizontalStrip_univ isOpen_univ
      (mem_univ 0) hF_diff (fun _ _ _ _ ↦ mem_univ _) hF_sum
  refine ⟨y, differentiableOn_univ.mp hy_diff, fun s ↦ ?_, δ, hδ, fun b₁ b₂ hb ↦ ?_⟩
  · simpa [example1F_apply] using hy_eq s (mem_univ s)
  · obtain ⟨J, hJ⟩ := hy_bd b₁ b₂ hb (subset_univ _)
    exact ⟨J, fun s hs₁ hs₂ hsre ↦ by simpa [mem_closedBall_zero_iff] using hJ s hs₁ hs₂ hsre⟩

/-- Existence of an entire holomorphic solution to the exponential-sum transfer equation
`y (s + k) = ∑ i : Fin k, exp (s + y (s + i))`. -/
theorem exists_example1_solution (k : ℕ) :
    ∃ y : ℂ → ℂ, Differentiable ℂ y ∧
      ∀ s : ℂ, y (s + k) = ∑ i : Fin k, Complex.exp (s + y (s + i)) := by
  obtain ⟨y, hy_diff, hy_eq, _⟩ := exists_example1_solution_leftBounded k
  exact ⟨y, hy_diff, hy_eq⟩

/-! ### Rational Transfer Equation with Poles at `±i` -/

/-- The rational transfer kernel `F (s, z) = (∑ i : Fin k, z i ^ (i + 1)) / (1 + s ^ 2)`. -/
noncomputable def example2F (k : ℕ) (s : ℂ) (z : Fin k → ℂ) : ℂ :=
  (∑ i : Fin k, z i ^ ((i : ℕ) + 1)) / (1 + s ^ 2)

/-- Definitional equality for `example2F`. -/
theorem example2F_def (k : ℕ) :
    example2F k = fun s z ↦ (∑ i : Fin k, z i ^ ((i : ℕ) + 1)) / (1 + s ^ 2) := by
  unfold example2F
  rfl

/-- Evaluation lemma for `example2F`. -/
@[simp, grind =]
theorem example2F_apply (k : ℕ) (s : ℂ) (z : Fin k → ℂ) :
    example2F k s z = (∑ i : Fin k, z i ^ ((i : ℕ) + 1)) / (1 + s ^ 2) := by
  unfold example2F
  rfl

/-- Exact zero locus of the denominator `1 + s ^ 2`: `1 + s ^ 2 = 0 ↔ s = I ∨ s = -I`. -/
theorem example2_sq_add_one_eq_zero_iff (s : ℂ) :
    1 + s ^ 2 = 0 ↔ s = Complex.I ∨ s = -Complex.I := by
  have hfac : 1 + s ^ 2 = (s - Complex.I) * (s + Complex.I) := by
    calc
      1 + s ^ 2 = s ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = (s - Complex.I) * (s + Complex.I) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Nonvanishing of `1 + s ^ 2` away from `Im(s) = ±1`. -/
theorem example2_nonvanish_of_im_ne_one {s : ℂ} (h1 : s.im ≠ 1) (hm1 : s.im ≠ -1) :
    1 + s ^ 2 ≠ 0 := by
  intro hzero
  rcases (example2_sq_add_one_eq_zero_iff s).mp hzero with rfl | rfl
  · exact h1 Complex.I_im
  · exact hm1 (by simp)

private theorem example2F_differentiableOn (k : ℕ) {S : Set ℂ}
    (hS_im : ∀ s ∈ S, s.im ≠ 1 ∧ s.im ≠ -1) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ example2F k p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ Set.univ) := by
  intro p hp
  have hnum :
      Differentiable ℂ (fun q : ℂ × (Fin k → ℂ) ↦ ∑ i : Fin k, q.2 i ^ ((i : ℕ) + 1)) := by
    refine Differentiable.fun_sum fun i _ ↦ ?_
    have hq : Differentiable ℂ (fun q : ℂ × (Fin k → ℂ) ↦ q.2 i) :=
      (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin k ↦ ℂ) i).comp
        (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := Fin k → ℂ))
    exact hq.pow _
  have hden : Differentiable ℂ (fun q : ℂ × (Fin k → ℂ) ↦ 1 + q.1 ^ 2) :=
    (differentiable_const 1).add ((differentiable_fst (𝕜 := ℂ)).pow 2)
  have hne : 1 + p.1 ^ 2 ≠ 0 :=
    example2_nonvanish_of_im_ne_one (hS_im p.1 hp.1).1 (hS_im p.1 hp.1).2
  have hmul : DifferentiableAt ℂ
      (fun q : ℂ × (Fin k → ℂ) ↦ (∑ i : Fin k, q.2 i ^ ((i : ℕ) + 1)) * (1 + q.1 ^ 2)⁻¹) p :=
    (hnum.differentiableAt (x := p)).mul ((hden.differentiableAt (x := p)).inv hne)
  simpa only [example2F_apply, div_eq_mul_inv] using hmul.differentiableWithinAt

private theorem example2F_summable (k : ℕ) {S : Set ℂ}
    (hS_im : ∀ s ∈ S, s.im ≠ 1 ∧ s.im ≠ -1) :
    ∀ K ⊆ S, IsCompact K → ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖example2F k (s - j) z - 0‖ ≤ c j := by
  intro K hKS hK N _ hN
  obtain ⟨R_K, _, hRK⟩ := compact_norm_bound hK
  obtain ⟨R_N, hRN_nn, hRN⟩ := compact_norm_bound hN
  let C_N : ℝ := ∑ i : Fin k, R_N ^ ((i : ℕ) + 1)
  have hCN_nn : 0 ≤ C_N := Finset.sum_nonneg fun i _ ↦ pow_nonneg hRN_nn _
  let J₀ : ℕ := max 4 (Nat.ceil (2 * R_K))
  let b : ℕ → ℝ := fun j ↦ C_N * sSup ((fun s : ℂ ↦ ‖1 + (s - (j : ℂ)) ^ 2‖⁻¹) '' K)
  let c : ℕ → ℝ := fun j ↦ if j < J₀ then b j else (8 * C_N) * (1 / (j : ℝ) ^ 2)
  refine ⟨c, ?_, fun j _ s hs z hz ↦ ?_⟩
  · rw [← summable_nat_add_iff J₀]
    have htail : (fun j : ℕ ↦ c (j + J₀)) =
        fun j : ℕ ↦ (8 * C_N) * (1 / ((j + J₀ : ℕ) : ℝ) ^ 2) := by
      ext j
      have hnot : ¬ j + J₀ < J₀ := by omega
      simp [c, hnot]
    rw [htail]
    have hp : Summable (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ) ^ (2 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ((summable_nat_add_iff J₀).mpr hp).mul_left (8 * C_N)
  · have hnum_bd : ‖∑ i : Fin k, z i ^ ((i : ℕ) + 1)‖ ≤ C_N := by
      calc
        ‖∑ i : Fin k, z i ^ ((i : ℕ) + 1)‖
          ≤ ∑ i : Fin k, ‖z i ^ ((i : ℕ) + 1)‖ := norm_sum_le _ _
        _ = ∑ i : Fin k, ‖z i‖ ^ ((i : ℕ) + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_pow _ _
        _ ≤ C_N := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hRN _ (hz i)) _
    rw [sub_zero, example2F_apply, norm_div]
    by_cases hj : j < J₀
    · simp only [c, hj, ↓reduceIte, b]
      rw [div_eq_mul_inv]
      have hcont : ContinuousOn (fun t : ℂ ↦ ‖1 + (t - (j : ℂ)) ^ 2‖⁻¹) K := by
        refine ((continuous_const.add
          ((continuous_id.sub continuous_const).pow 2)).norm).continuousOn.inv₀ fun t ht ↦ ?_
        apply norm_ne_zero_iff.mpr
        apply example2_nonvanish_of_im_ne_one
        · simpa using (hS_im t (hKS ht)).1
        · simpa using (hS_im t (hKS ht)).2
      have hsup_le : ‖1 + (s - (j : ℂ)) ^ 2‖⁻¹ ≤
          sSup ((fun t : ℂ ↦ ‖1 + (t - (j : ℂ)) ^ 2‖⁻¹) '' K) :=
        le_csSup (hK.image_of_continuousOn hcont).bddAbove ⟨s, hs, rfl⟩
      exact mul_le_mul hnum_bd hsup_le (inv_nonneg.mpr (norm_nonneg _)) hCN_nn
    · simp only [c, hj, ↓reduceIte]
      have hj_ge : J₀ ≤ j := Nat.le_of_not_lt hj
      have hj_ge4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_left 4 _).trans hj_ge
      have h2RK_le : 2 * R_K ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hj_ge)
      have hj_sub_RK : (j : ℝ) / 2 ≤ (j : ℝ) - R_K := by linarith
      have hj_norm_le : (j : ℝ) - R_K ≤ ‖s - (j : ℂ)‖ := by
        have htri : (j : ℝ) ≤ ‖s - (j : ℂ)‖ + ‖s‖ := by
          calc
            (j : ℝ) = ‖(j : ℂ)‖ := by simp
            _ = ‖((j : ℂ) - s) + s‖ := by ring_nf
            _ ≤ ‖(j : ℂ) - s‖ + ‖s‖ := norm_add_le _ _
            _ = ‖s - (j : ℂ)‖ + ‖s‖ := by rw [norm_sub_rev]
        linarith [hRK s hs]
      have hsq_ge : (j : ℝ) ^ 2 / 4 ≤ ‖(s - (j : ℂ)) ^ 2‖ := by
        have hhalf_nn : 0 ≤ (j : ℝ) / 2 := by positivity
        have hle : (j : ℝ) / 2 ≤ ‖s - (j : ℂ)‖ := hj_sub_RK.trans hj_norm_le
        calc
          (j : ℝ) ^ 2 / 4 = ((j : ℝ) / 2) ^ 2 := by ring
          _ ≤ ‖s - (j : ℂ)‖ ^ 2 := pow_le_pow_left₀ hhalf_nn hle 2
          _ = ‖(s - (j : ℂ)) ^ 2‖ := (norm_pow _ 2).symm
      have hden_ge : (j : ℝ) ^ 2 / 8 ≤ ‖1 + (s - (j : ℂ)) ^ 2‖ := by
        have htri : ‖(s - (j : ℂ)) ^ 2‖ - 1 ≤ ‖1 + (s - (j : ℂ)) ^ 2‖ := by
          have hadd : ‖(s - (j : ℂ)) ^ 2‖ ≤ ‖1 + (s - (j : ℂ)) ^ 2‖ + 1 := by
            calc
              ‖(s - (j : ℂ)) ^ 2‖ = ‖(1 + (s - (j : ℂ)) ^ 2) - 1‖ := by ring_nf
              _ ≤ ‖1 + (s - (j : ℂ)) ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = ‖1 + (s - (j : ℂ)) ^ 2‖ + 1 := by simp
          linarith
        have hj16 : (16 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        linarith
      have hj_pos : (0 : ℝ) < (j : ℝ) ^ 2 / 8 := by positivity
      calc
        ‖∑ i : Fin k, z i ^ ((i : ℕ) + 1)‖ / ‖1 + (s - (j : ℂ)) ^ 2‖
          ≤ C_N / ((j : ℝ) ^ 2 / 8) := div_le_div₀ hCN_nn hnum_bd hj_pos hden_ge
        _ = (8 * C_N) * (1 / (j : ℝ) ^ 2) := by ring

private theorem exists_example2_solution_on_strip (k : ℕ) {S : Set ℂ}
    (hS : IsHorizontalStrip S) (hS_im : ∀ s ∈ S, s.im ≠ 1 ∧ s.im ≠ -1) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y S ∧ MapsTo y S Set.univ ∧
      (∀ s ∈ S, y (s + k) = example2F k s (fun i ↦ y (s + i))) ∧
      ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ → {s : ℂ | b₁ ≤ s.im ∧ s.im ≤ b₂} ⊆ S →
        ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → ‖y s‖ ≤ δ := by
  obtain ⟨y, hy_diff, hy_maps, hy_eq, δ, hδ, _, hy_bd⟩ :=
    exists_holomorphic_transfer_solution_leftBounded hS isOpen_univ (mem_univ 0)
      (example2F_differentiableOn k hS_im) (fun _ _ _ _ ↦ mem_univ _)
      (example2F_summable k hS_im)
  refine ⟨y, hy_diff, hy_maps, hy_eq, δ, hδ, fun b₁ b₂ hb hsub ↦ ?_⟩
  obtain ⟨J, hJ⟩ := hy_bd b₁ b₂ hb hsub
  exact ⟨J, fun s hs₁ hs₂ hsre ↦ by simpa [mem_closedBall_zero_iff] using hJ s hs₁ hs₂ hsre⟩

/-- Existence of left-bounded holomorphic solutions for `example2F` on each of the three maximal
horizontal strips avoiding `Im(s) = ±1`: `{|Im(s)| < 1}`, `{1 < Im(s)}`, and `{Im(s) < -1}`. -/
theorem exists_example2_strip_solutions (k : ℕ) :
    let S₀ : Set ℂ := {s : ℂ | |s.im| < 1}
    let S_pos : Set ℂ := {s : ℂ | 1 < s.im}
    let S_neg : Set ℂ := {s : ℂ | s.im < -1}
    (∃ y : ℂ → ℂ, DifferentiableOn ℂ y S₀ ∧ MapsTo y S₀ Set.univ ∧
      (∀ s ∈ S₀, y (s + k) = example2F k s (fun i ↦ y (s + i))) ∧
      ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ → {s : ℂ | b₁ ≤ s.im ∧ s.im ≤ b₂} ⊆ S₀ →
        ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → ‖y s‖ ≤ δ) ∧
    (∃ y : ℂ → ℂ, DifferentiableOn ℂ y S_pos ∧ MapsTo y S_pos Set.univ ∧
      (∀ s ∈ S_pos, y (s + k) = example2F k s (fun i ↦ y (s + i))) ∧
      ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ → {s : ℂ | b₁ ≤ s.im ∧ s.im ≤ b₂} ⊆ S_pos →
        ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → ‖y s‖ ≤ δ) ∧
    (∃ y : ℂ → ℂ, DifferentiableOn ℂ y S_neg ∧ MapsTo y S_neg Set.univ ∧
      (∀ s ∈ S_neg, y (s + k) = example2F k s (fun i ↦ y (s + i))) ∧
      ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ → {s : ℂ | b₁ ≤ s.im ∧ s.im ≤ b₂} ⊆ S_neg →
        ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → ‖y s‖ ≤ δ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine exists_example2_solution_on_strip k (isHorizontalStrip_symm zero_lt_one) fun s hs ↦ ?_
    have habs : -1 < s.im ∧ s.im < 1 := abs_lt.mp hs
    exact ⟨habs.2.ne, habs.1.ne'⟩
  · have hS_pos : IsHorizontalStrip {s : ℂ | 1 < s.im} := by
      rw [isHorizontalStrip_iff]
      refine ⟨(1 : EReal), ⊤, EReal.coe_lt_top 1, ?_⟩
      ext s
      simp only [Set.mem_ofPred_eq, EReal.coe_lt_top, and_true]
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
    refine exists_example2_solution_on_strip k hS_pos fun s hs ↦ ?_
    have hs' : 1 < s.im := hs
    exact ⟨ne_of_gt hs', by linarith⟩
  · have hS_neg : IsHorizontalStrip {s : ℂ | s.im < -1} := by
      rw [isHorizontalStrip_iff]
      refine ⟨⊥, ((-1 : ℝ) : EReal), EReal.bot_lt_coe (-1), ?_⟩
      ext s
      simp only [Set.mem_ofPred_eq, EReal.bot_lt_coe, true_and]
      rw [EReal.coe_lt_coe_iff]
    refine exists_example2_solution_on_strip k hS_neg fun s hs ↦ ?_
    have hs' : s.im < -1 := hs
    exact ⟨by linarith, ne_of_lt hs'⟩

private theorem example2_eq_zero_of_leftBounded_on_strip {k : ℕ} {S : Set ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    (hS_im : ∀ s ∈ S, s.im ≠ 1 ∧ s.im ≠ -1) {y : ℂ → ℂ}
    (hy_eq : ∀ s ∈ S, y (s + k) = example2F k s (fun i ↦ y (s + i)))
    (hy_bd : ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ → {t : ℂ | b₁ ≤ t.im ∧ t.im ≤ b₂} ⊆ S →
      ∃ J : ℝ, ∀ t, b₁ < t.im → t.im < b₂ → t.re < -J → ‖y t‖ ≤ δ) :
    ∀ s ∈ S, y s = 0 := by
  obtain ⟨δ, hδ, hJ⟩ := hy_bd
  intro s hs
  have hs_lh : l < (s.im : EReal) ∧ (s.im : EReal) < h := by
    rw [hS, Set.mem_ofPred_eq] at hs
    exact hs
  obtain ⟨b₁, hlb₁, hb₁s⟩ := EReal.exists_between_coe_real hs_lh.1
  obtain ⟨b₂, hsb₂, hb₂h⟩ := EReal.exists_between_coe_real hs_lh.2
  have hb₁_lt : b₁ < s.im := EReal.coe_lt_coe_iff.mp hb₁s
  have hb₂_lt : s.im < b₂ := EReal.coe_lt_coe_iff.mp hsb₂
  have hb : b₁ < b₂ := hb₁_lt.trans hb₂_lt
  have hsub_closed : {t : ℂ | b₁ ≤ t.im ∧ t.im ≤ b₂} ⊆ S := by
    intro t ht
    rw [hS, Set.mem_ofPred_eq]
    exact ⟨hlb₁.trans_le (EReal.coe_le_coe_iff.mpr ht.1),
      (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hb₂h⟩
  have hsub_open : {t : ℂ | b₁ < t.im ∧ t.im < b₂} ⊆ S :=
    fun t ht ↦ hsub_closed ⟨ht.1.le, ht.2.le⟩
  obtain ⟨J, hJ_bd⟩ := hJ b₁ b₂ hb hsub_closed
  have hzero_eq : ∀ t, b₁ < t.im → t.im < b₂ →
      (0 : ℂ) = example2F k t (fun _ ↦ (0 : ℂ)) := by
    intro t _ _
    simp [example2F_apply]
  have heqOn := eqOn_transfer_substrip hS (example2F_differentiableOn k hS_im)
    (example2F_summable k hS_im) hδ (subset_univ _) hlb₁ hb₂h
    (fun t ht₁ ht₂ ↦ hy_eq t (hsub_open ⟨ht₁, ht₂⟩)) hzero_eq
    ⟨J, fun t ht₁ ht₂ htre ↦ by simpa [mem_closedBall_zero_iff] using hJ_bd t ht₁ ht₂ htre⟩
    ⟨0, fun t _ _ _ ↦ mem_closedBall_self hδ.le⟩
  exact heqOn ⟨hb₁_lt, hb₂_lt⟩

/-- **Uniqueness on horizontal strips avoiding `±i`:** any left-bounded solution for `example2F`
on `S₀`, `S_pos`, or `S_neg` vanishes identically on that strip. -/
theorem example2_eq_zero_of_leftBounded {k : ℕ} {S : Set ℂ}
    (hS : S = {s : ℂ | |s.im| < 1} ∨ S = {s : ℂ | 1 < s.im} ∨ S = {s : ℂ | s.im < -1})
    {y : ℂ → ℂ}
    (hy_eq : ∀ s ∈ S, y (s + k) = example2F k s (fun i ↦ y (s + i)))
    (hy_bd : ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ → {t : ℂ | b₁ ≤ t.im ∧ t.im ≤ b₂} ⊆ S →
      ∃ J : ℝ, ∀ t, b₁ < t.im → t.im < b₂ → t.re < -J → ‖y t‖ ≤ δ) :
    ∀ s ∈ S, y s = 0 := by
  rcases hS with rfl | rfl | rfl
  · refine example2_eq_zero_of_leftBounded_on_strip (l := ((-1 : ℝ) : EReal)) (h := (1 : EReal))
      ?_ (fun s hs ↦ ⟨(abs_lt.mp hs).2.ne, (abs_lt.mp hs).1.ne'⟩) hy_eq hy_bd
    ext s
    simp only [Set.mem_ofPred_eq, abs_lt]
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
  · refine example2_eq_zero_of_leftBounded_on_strip (l := (1 : EReal)) (h := ⊤)
      ?_ (fun s hs ↦ by have hs' : 1 < s.im := hs; exact ⟨ne_of_gt hs', by linarith⟩)
      hy_eq hy_bd
    ext s
    simp only [Set.mem_ofPred_eq, EReal.coe_lt_top, and_true]
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
  · refine example2_eq_zero_of_leftBounded_on_strip (l := ⊥) (h := ((-1 : ℝ) : EReal))
      ?_ (fun s hs ↦ by have hs' : s.im < -1 := hs; exact ⟨by linarith, ne_of_lt hs'⟩)
      hy_eq hy_bd
    ext s
    simp only [Set.mem_ofPred_eq, EReal.bot_lt_coe, true_and]
    rw [EReal.coe_lt_coe_iff]

/-- Uniform left-boundedness specialization of `example2_eq_zero_of_leftBounded`. -/
theorem example2_eq_zero_of_uniform_leftBounded {k : ℕ} {S : Set ℂ}
    (hS : S = {s : ℂ | |s.im| < 1} ∨ S = {s : ℂ | 1 < s.im} ∨ S = {s : ℂ | s.im < -1})
    {y : ℂ → ℂ}
    (hy_eq : ∀ s ∈ S, y (s + k) = example2F k s (fun i ↦ y (s + i)))
    (hy_bd : ∃ δ > 0, ∃ J : ℝ, ∀ t ∈ S, t.re < -J → ‖y t‖ ≤ δ) :
    ∀ s ∈ S, y s = 0 := by
  obtain ⟨δ, hδ, J, hJ⟩ := hy_bd
  exact example2_eq_zero_of_leftBounded hS hy_eq
    ⟨δ, hδ, fun b₁ b₂ _ hsub ↦ ⟨J, fun t ht₁ ht₂ htre ↦ hJ t (hsub ⟨ht₁.le, ht₂.le⟩) htre⟩⟩

/-- Glued left-bounded holomorphic solution for `example2F` on the punctured domain
`D₀ := {s : ℂ | ¬ ∃ m : ℕ, s = m + I ∨ s = m - I}`, constructed from the strip solutions of
`exists_example2_strip_solutions` and `example2_eq_zero_of_leftBounded`. -/
theorem exists_example2_punctured_solution (k : ℕ) :
    let D₀ : Set ℂ := {s : ℂ | ¬ ∃ m : ℕ, s = m + Complex.I ∨ s = m - Complex.I}
    ∃ y : ℂ → ℂ,
      DifferentiableOn ℂ y D₀ ∧
      MapsTo y D₀ Set.univ ∧
      (∀ s ∈ D₀, 1 + s ^ 2 ≠ 0) ∧
      (∀ s ∈ D₀, y (s + k) = example2F k s (fun i ↦ y (s + i))) ∧
      ∃ δ > 0, ∃ J : ℝ, ∀ s : ℂ, |s.im| < 1 → s.re < -J → ‖y s‖ ≤ δ := by
  classical
  dsimp only
  obtain ⟨⟨y₀, _, _, hy₀_eq, hy₀_bd⟩, ⟨y_pos, _, _, hy_pos_eq, hy_pos_bd⟩,
    ⟨y_neg, _, _, hy_neg_eq, hy_neg_bd⟩⟩ := exists_example2_strip_solutions k
  have hy₀_zero : ∀ s ∈ ({s : ℂ | |s.im| < 1} : Set ℂ), y₀ s = 0 :=
    example2_eq_zero_of_leftBounded (Or.inl rfl) hy₀_eq hy₀_bd
  have hy_pos_zero : ∀ s ∈ ({s : ℂ | 1 < s.im} : Set ℂ), y_pos s = 0 :=
    example2_eq_zero_of_leftBounded (Or.inr (Or.inl rfl)) hy_pos_eq hy_pos_bd
  have hy_neg_zero : ∀ s ∈ ({s : ℂ | s.im < -1} : Set ℂ), y_neg s = 0 :=
    example2_eq_zero_of_leftBounded (Or.inr (Or.inr rfl)) hy_neg_eq hy_neg_bd
  let y : ℂ → ℂ := fun s ↦
    if |s.im| < 1 then y₀ s else if 1 < s.im then y_pos s else if s.im < -1 then y_neg s else 0
  have hy_zero : ∀ s : ℂ, y s = 0 := by
    intro s
    dsimp [y]
    split_ifs with h0 h1 hm1
    · exact hy₀_zero s h0
    · exact hy_pos_zero s h1
    · exact hy_neg_zero s hm1
    · rfl
  have hy_eqFun : y = fun _ ↦ 0 := funext hy_zero
  have hden_ne : ∀ s ∈ ({s : ℂ | ¬ ∃ m : ℕ, s = m + Complex.I ∨ s = m - Complex.I} : Set ℂ),
      1 + s ^ 2 ≠ 0 := by
    intro s hs hzero
    rcases (example2_sq_add_one_eq_zero_iff s).mp hzero with rfl | rfl
    · exact hs ⟨0, Or.inl (by simp)⟩
    · exact hs ⟨0, Or.inr (by simp)⟩
  refine ⟨y, ?_, fun _ _ ↦ mem_univ _, hden_ne, fun s _ ↦ ?_, 1, zero_lt_one, 0, fun s _ _ ↦ ?_⟩
  · rw [hy_eqFun]
    exact differentiableOn_const 0
  · simp [hy_zero, example2F_apply]
  · simp [hy_zero]

/-! ### Gaussian-Factor Transfer Equation -/

/-- The Gaussian-factor transfer kernel `F (s, z) = exp ((∏ i : Fin k, z i) - s ^ 2)`. -/
noncomputable def example3F (k : ℕ) (s : ℂ) (z : Fin k → ℂ) : ℂ :=
  Complex.exp ((∏ i : Fin k, z i) - s ^ 2)

/-- Definitional equality for `example3F`. -/
theorem example3F_def (k : ℕ) :
    example3F k = fun s z ↦ Complex.exp ((∏ i : Fin k, z i) - s ^ 2) := by
  unfold example3F
  rfl

/-- Evaluation lemma for `example3F`. -/
@[simp, grind =]
theorem example3F_apply (k : ℕ) (s : ℂ) (z : Fin k → ℂ) :
    example3F k s z = Complex.exp ((∏ i : Fin k, z i) - s ^ 2) := by
  unfold example3F
  rfl

/-- Existence of an entire left-bounded holomorphic solution to the Gaussian-factor transfer
equation `y (s + k) = exp ((∏ i : Fin k, y (s + i)) - s ^ 2)`. -/
theorem exists_example3_solution_leftBounded (k : ℕ) :
    ∃ y : ℂ → ℂ, Differentiable ℂ y ∧
      (∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2)) ∧
      ∃ δ > 0, ∀ b₁ b₂ : ℝ, b₁ < b₂ →
        ∃ J : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J → ‖y s‖ ≤ δ := by
  have hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ example3F k p.1 p.2)
      (Set.univ ×ˢ Set.univ.pi fun _ ↦ Set.univ) := by
    have hd : Differentiable ℂ
        (fun p : ℂ × (Fin k → ℂ) ↦ Complex.exp ((∏ i : Fin k, p.2 i) - p.1 ^ 2)) := by
      have hprod : Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ ∏ i : Fin k, p.2 i) := by
        have hcoord : ∀ i : Fin k, Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ p.2 i) := fun i ↦
          (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin k ↦ ℂ) i).comp
            (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := Fin k → ℂ))
        have hfin : ∀ t : Finset (Fin k),
            Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ ∏ i ∈ t, p.2 i) := by
          intro t
          induction t using Finset.induction with
          | empty => simp [differentiable_const]
          | insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hcoord a).mul ih
        exact hfin Finset.univ
      have hsq : Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ p.1 ^ 2) :=
        (differentiable_fst (𝕜 := ℂ)).pow 2
      exact (hprod.sub hsq).cexp
    simpa only [example3F_apply] using hd.differentiableOn
  have hF_sum : ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K → ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖example3F k (s - j) z - 0‖ ≤ c j := by
    intro K _ hK N _ hN
    obtain ⟨R_K, _, hRK⟩ := compact_norm_bound hK
    obtain ⟨R_N, _, hRN⟩ := compact_norm_bound hN
    let J₀ : ℕ := max 4 (Nat.ceil (2 * R_K))
    let C : ℝ := Real.exp (R_N ^ k + R_K ^ 2)
    let c : ℕ → ℝ := fun j ↦ if j < J₀ then C else C * (Real.exp (-1)) ^ j
    refine ⟨c, ?_, fun j _ s hs z hz ↦ ?_⟩
    · rw [← summable_nat_add_iff J₀]
      have htail : (fun j : ℕ ↦ c (j + J₀)) =
          fun j : ℕ ↦ C * (Real.exp (-1)) ^ (j + J₀) := by
        ext j
        have hnot : ¬ j + J₀ < J₀ := by omega
        simp [c, hnot]
      rw [htail]
      have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hsum := (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left C
      exact (summable_nat_add_iff J₀).mpr hsum
    · rw [sub_zero, example3F_apply, Complex.norm_exp]
      have hprod_bd : (∏ i : Fin k, z i).re ≤ R_N ^ k := by
        calc
          (∏ i : Fin k, z i).re ≤ ‖∏ i : Fin k, z i‖ :=
            le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ = ∏ i : Fin k, ‖z i‖ := norm_prod _ _
          _ ≤ ∏ _i : Fin k, R_N := Finset.prod_le_prod₀
            (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hRN (z i) (hz i))
          _ = R_N ^ k := by simp
      have him_bd : s.im ^ 2 ≤ R_K ^ 2 := by
        have him_abs : |s.im| ≤ R_K := (Complex.abs_im_le_norm s).trans (hRK s hs)
        calc
          s.im ^ 2 = |s.im| ^ 2 := (sq_abs _).symm
          _ ≤ R_K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him_abs 2
      have hsq_re : ((s - (j : ℂ)) ^ 2).re = (s.re - j) ^ 2 - s.im ^ 2 := by
        simp [sq, sub_re, sub_im]
      have hre_le : ((∏ i : Fin k, z i) - (s - (j : ℂ)) ^ 2).re ≤
          R_N ^ k + R_K ^ 2 - (s.re - j) ^ 2 := by
        rw [sub_re, hsq_re]
        linarith
      by_cases hj : j < J₀
      · simp only [c, hj, ↓reduceIte, C]
        exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (s.re - j)])
      · simp only [c, hj, ↓reduceIte, C]
        have hj_ge : J₀ ≤ j := Nat.le_of_not_lt hj
        have hj_ge4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_left 4 _).trans hj_ge
        have h2RK_le : 2 * R_K ≤ (j : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hj_ge)
        have hsre_le : s.re ≤ R_K :=
          (le_trans (le_abs_self _) (Complex.abs_re_le_norm s)).trans (hRK s hs)
        have hhalf_le : (j : ℝ) / 2 ≤ (j : ℝ) - s.re := by linarith
        have hj_le_sq : (j : ℝ) ≤ (s.re - j) ^ 2 := by
          have h1 : (j : ℝ) ^ 2 / 4 ≤ (s.re - j) ^ 2 := by
            calc
              (j : ℝ) ^ 2 / 4 = ((j : ℝ) / 2) ^ 2 := by ring
              _ ≤ ((j : ℝ) - s.re) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf_le 2
              _ = (s.re - j) ^ 2 := by ring
          have h2 : (j : ℝ) ≤ (j : ℝ) ^ 2 / 4 := by nlinarith
          exact h2.trans h1
        calc
          Real.exp ((∏ i : Fin k, z i) - (s - (j : ℂ)) ^ 2).re
            ≤ Real.exp (R_N ^ k + R_K ^ 2 + (j : ℕ) * (-1 : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = C * (Real.exp (-1)) ^ j := by
            rw [Real.exp_add, Real.exp_nat_mul]
  obtain ⟨y, hy_diff, _, hy_eq, δ, hδ, _, hy_bd⟩ :=
    exists_holomorphic_transfer_solution_leftBounded isHorizontalStrip_univ isOpen_univ
      (mem_univ 0) hF_diff (fun _ _ _ _ ↦ mem_univ _) hF_sum
  refine ⟨y, differentiableOn_univ.mp hy_diff, fun s ↦ ?_, δ, hδ, fun b₁ b₂ hb ↦ ?_⟩
  · simpa [example3F_apply] using hy_eq s (mem_univ s)
  · obtain ⟨J, hJ⟩ := hy_bd b₁ b₂ hb (subset_univ _)
    exact ⟨J, fun s hs₁ hs₂ hsre ↦ by simpa [mem_closedBall_zero_iff] using hJ s hs₁ hs₂ hsre⟩

/-- Existence of an entire holomorphic solution to the Gaussian-factor transfer equation
`y (s + k) = exp ((∏ i : Fin k, y (s + i)) - s ^ 2)`. -/
theorem exists_example3_solution (k : ℕ) :
    ∃ y : ℂ → ℂ, Differentiable ℂ y ∧
      ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2) := by
  obtain ⟨y, hy_diff, hy_eq, _⟩ := exists_example3_solution_leftBounded k
  exact ⟨y, hy_diff, hy_eq⟩

/-- Left-strip Gaussian bound, vanishing as `Re(s) → -∞`, and left asymptotic
`y s / exp (-((s - k) ^ 2)) → 1` for any left-bounded solution of the Gaussian-factor transfer
equation when `1 ≤ k`. -/
theorem example3_left_asymptotic {k : ℕ} (hk : 1 ≤ k) {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {b₁ b₂ δ J : ℝ}
    (hy_bd : ∀ s : ℂ, b₁ < s.im → s.im < b₂ → s.re < -J → ‖y s‖ ≤ δ) :
    (∀ s : ℂ, y s = Complex.exp ((∏ i : Fin k, y (s - k + i)) - (s - k) ^ 2)) ∧
    (∀ s : ℂ, b₁ < s.im → s.im < b₂ → s.re < -J →
      ‖y s‖ ≤ Real.exp (δ ^ k) * Real.exp (max (|b₁|) (|b₂|) ^ 2 - (s.re - k) ^ 2)) ∧
    Tendsto y (comap Complex.re atBot ⊓ 𝓟 {s : ℂ | b₁ < s.im ∧ s.im < b₂}) (𝓝 0) ∧
    Tendsto (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2)))
      (comap Complex.re atBot ⊓ 𝓟 {s : ℂ | b₁ < s.im ∧ s.im < b₂}) (𝓝 1) := by
  have hy_back : ∀ s : ℂ, y s = Complex.exp ((∏ i : Fin k, y (s - k + i)) - (s - k) ^ 2) := by
    intro s
    simpa [sub_add_cancel] using hy_eq (s - (k : ℂ))
  have hgauss_bd : ∀ s : ℂ, b₁ < s.im → s.im < b₂ → s.re < -J →
      ‖y s‖ ≤ Real.exp (δ ^ k) * Real.exp (max (|b₁|) (|b₂|) ^ 2 - (s.re - k) ^ 2) := by
    intro s hs₁ hs₂ hsre
    have hshift : ∀ i : Fin k, ‖y (s - k + i)‖ ≤ δ := by
      intro i
      refine hy_bd (s - k + i) (by simpa using hs₁) (by simpa using hs₂) ?_
      simp only [add_re, sub_re, natCast_re]
      have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
      linarith
    have hprod_bd : (∏ i : Fin k, y (s - k + i)).re ≤ δ ^ k := by
      calc
        (∏ i : Fin k, y (s - k + i)).re ≤ ‖∏ i : Fin k, y (s - k + i)‖ :=
          le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        _ = ∏ i : Fin k, ‖y (s - k + i)‖ := norm_prod _ _
        _ ≤ ∏ _i : Fin k, δ := Finset.prod_le_prod₀
          (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hshift i)
        _ = δ ^ k := by simp
    have him_bd : s.im ^ 2 ≤ max (|b₁|) (|b₂|) ^ 2 := by
      have him_abs : |s.im| ≤ max (|b₁|) (|b₂|) := by
        rw [abs_le]
        have hb₁ : -max (|b₁|) (|b₂|) ≤ b₁ := by
          linarith [neg_abs_le b₁, le_max_left (|b₁|) (|b₂|)]
        have hb₂ : b₂ ≤ max (|b₁|) (|b₂|) := (le_abs_self b₂).trans (le_max_right _ _)
        exact ⟨hb₁.trans hs₁.le, hs₂.le.trans hb₂⟩
      calc
        s.im ^ 2 = |s.im| ^ 2 := (sq_abs _).symm
        _ ≤ max (|b₁|) (|b₂|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    have hsq_re : ((s - (k : ℂ)) ^ 2).re = (s.re - k) ^ 2 - s.im ^ 2 := by
      simp [sq, sub_re, sub_im]
    rw [hy_back s, Complex.norm_exp, sub_re, hsq_re, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let F : Filter ℂ := comap Complex.re atBot ⊓ 𝓟 {s : ℂ | b₁ < s.im ∧ s.im < b₂}
  have hy_tend_zero : Tendsto y F (𝓝 0) := by
    have hre_bot : Tendsto (fun s : ℂ ↦ s.re - (k : ℝ)) F atBot := by
      have hsub : (fun s : ℂ ↦ s.re - (k : ℝ)) = fun s : ℂ ↦ s.re + (-(k : ℝ)) := by
        ext s; ring
      rw [hsub]
      exact tendsto_atBot_add_const_right F (-(k : ℝ)) (tendsto_comap.mono_left inf_le_left)
    have hsq_top : Tendsto (fun s : ℂ ↦ (s.re - (k : ℝ)) ^ 2) F atTop := by
      have heq : (fun s : ℂ ↦ (s.re - (k : ℝ)) ^ 2) = fun s ↦ |s.re - (k : ℝ)| ^ 2 := by
        ext s
        rw [sq_abs]
      rw [heq]
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_abs_atBot_atTop.comp hre_bot)
    have hneg_bot :
        Tendsto (fun s : ℂ ↦ max (|b₁|) (|b₂|) ^ 2 - (s.re - (k : ℝ)) ^ 2) F atBot := by
      have heq : (fun s : ℂ ↦ max (|b₁|) (|b₂|) ^ 2 - (s.re - (k : ℝ)) ^ 2) =
          fun s : ℂ ↦ max (|b₁|) (|b₂|) ^ 2 + -(s.re - (k : ℝ)) ^ 2 := by
        ext s; ring
      rw [heq]
      exact tendsto_atBot_add_const_left F (max (|b₁|) (|b₂|) ^ 2)
        (tendsto_neg_atTop_atBot.comp hsq_top)
    have hrhs_tend : Tendsto
        (fun s : ℂ ↦ Real.exp (δ ^ k) * Real.exp (max (|b₁|) (|b₂|) ^ 2 - (s.re - k) ^ 2))
        F (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg_bot).const_mul (Real.exp (δ ^ k))
    have hnorm_ev : ∀ᶠ s in F,
        ‖y s‖ ≤ Real.exp (δ ^ k) * Real.exp (max (|b₁|) (|b₂|) ^ 2 - (s.re - k) ^ 2) := by
      have hre_ev : ∀ᶠ s in F, s.re < -J :=
        ((tendsto_comap.mono_left inf_le_left).eventually (eventually_lt_atBot (-J)))
      have him_ev : ∀ᶠ s in F, b₁ < s.im ∧ s.im < b₂ :=
        Filter.mem_inf_of_right (mem_principal_self _)
      filter_upwards [hre_ev, him_ev] with s hsre hsim
      exact hgauss_bd s hsim.1 hsim.2 hsre
    have hnorm_tend : Tendsto (fun s : ℂ ↦ ‖y s‖) F (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ev
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  refine ⟨hy_back, hgauss_bd, hy_tend_zero, ?_⟩
  have heq_ratio : (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2))) =
      fun s : ℂ ↦ Complex.exp (∏ i : Fin k, y (s - k + i)) := by
    ext s
    rw [hy_back s, sub_eq_add_neg, Complex.exp_add,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  rw [heq_ratio]
  have hshift_tend : ∀ i : Fin k, Tendsto (fun s : ℂ ↦ y (s - k + i)) F (𝓝 0) := by
    intro i
    refine hy_tend_zero.comp (tendsto_inf.mpr ⟨?_, ?_⟩)
    · rw [tendsto_comap_iff]
      have hshift_re : (Complex.re ∘ fun s : ℂ ↦ s - (k : ℂ) + (i : ℂ)) =
          fun s : ℂ ↦ s.re + ((i : ℝ) - (k : ℝ)) := by
        ext s
        simp only [Function.comp_apply, add_re, sub_re, natCast_re]
        ring
      rw [hshift_re]
      exact tendsto_atBot_add_const_right F ((i : ℝ) - (k : ℝ))
        (tendsto_comap.mono_left inf_le_left)
    · refine tendsto_principal.mpr ?_
      filter_upwards
        [Filter.mem_inf_of_right (mem_principal_self {s : ℂ | b₁ < s.im ∧ s.im < b₂})]
        with s hs
      simpa using hs
  have hprod_tend :
      Tendsto (fun s : ℂ ↦ ∏ i : Fin k, y (s - k + i)) F (𝓝 (∏ _i : Fin k, (0 : ℂ))) := by
    have hfin : ∀ t : Finset (Fin k),
        Tendsto (fun s : ℂ ↦ ∏ i ∈ t, y (s - k + i)) F (𝓝 (∏ _i ∈ t, (0 : ℂ))) := by
      intro t
      induction t using Finset.induction with
      | empty => simpa using tendsto_const_nhds
      | insert a s ha ih =>
        simpa [Finset.prod_insert ha] using (hshift_tend a).mul ih
    exact hfin Finset.univ
  have hprod_zero : (∏ _i : Fin k, (0 : ℂ)) = 0 := by
    simp [Finset.prod_const, zero_pow (by omega : k ≠ 0)]
  rw [hprod_zero] at hprod_tend
  have hexp_tend : Tendsto (fun s : ℂ ↦ Complex.exp (∏ i : Fin k, y (s - k + i))) F
      (𝓝 (Complex.exp 0)) :=
    (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp hprod_tend
  rw [Complex.exp_zero] at hexp_tend
  exact hexp_tend

end Papers.arxiv_2103_09292
