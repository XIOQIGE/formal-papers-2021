module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04100.ChebyshevRootBump
public import Papers.arxiv_2107_04100.Preliminaries

import PaperLib.Optimization.Qubo.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Min Knapsack Sum-of-Squares Rank Upper Bound via SQF Certification

Formalization of Section 4 ("SoS rank upper bound for the MK problem via SQF certification") and
`` of Adam Kurpisz, Aaron Potechin, and Elias Samuel Wirth, *SoS
certification for symmetric quadratic functions and its connection to constrained Boolean hypercube
optimization* (`arxiv-2107.04100`):

1. **Necessary symmetric multiplier inequality (`mk_exists_symmetric_multiplier`,
   `mk_necessary_values_of_symmetric_multiplier`)**: permutation symmetrization over `Equiv.Perm σ`
   shows that any degree-`d` Min Knapsack certificate for `hammingWeightPoly σ - 1` induces a
   univariate polynomial `sTilde : ℝ[X]` nonnegative on `{0, …, |σ|}` satisfying
   `sTilde(|x|) * (|x| - 1 / P) ≤ |x| - 1` for all `x ∈ {0, 1}^σ`, whence `P ≤ sTilde(0)`,
   `sTilde(1) = 0`, and `sTilde(k) ≤ (k - 1) / (k - 1 / P)` for `2 ≤ k ≤ |σ|`.
2. **Residual polynomial and Chebyshev parameter corollary (`mkResidualPoly`,
   `mk_residual_pos_of_sufficient_cond`, `mk_chebyshevBump_conditions`)**: sufficient piecewise
   bounds on `s₁` ensuring `mkResidualPoly P s₁ > 0` on `{0} ∪ (1, n]`, verified for
   `chebyshevBumpPoly α n d m` whenever `3 √n ≤ d`, `0 < α ≤ n / (2 d^2)`, `Even m`, and `m`
   exceeds the logarithmic growth threshold.
3. **Even-root and simple-root factorizations (`mk_even_roots_factorization`,
   `mk_residual_simple_root_factorization`)**: any univariate polynomial positive at `0` and on
   `(1, n]` (`2 ≤ n`) factors into paired roots `(X - a_i)(X - b_i)` in `(0, 1]` times a polynomial
   strictly positive on `[0, n]`; for `chebyshevBumpPoly`, `mkResidualPoly` has exact root set
   `{a, 1}` on `[0, n]` with a unique simple root `a ∈ (0, 1 / P)` for every `1 ≤ n`.
4. **Main Min Knapsack SoS rank upper bound (`mk_isConstrainedHypercubeSOS_of_conditions`,
   `mk_sosRank_le_explicit`, `mk_sosRank_le_bigO`)**: combines Markov–Lukács lifting with the
   `[0, 1]` closer-roots SQF certificate `isHypercubeIdealSOS_roots_in_zero_one` to prove
   `sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≤ C * √|σ| * log P` for all nonempty finite
   `σ` and `2 ≤ P`.
5. **Source erratum refutation and exact `Fin 2` rank (`erratum_mk_sosRank_not_omega`,
   `mk_sosRank_pos`, `mk_sosRank_fin_two_eq`)**: refutes the printed `Ω(√n log P)` direction in
   `` and proves exact rank `2` on `Fin 2` for `P = 2`.

## Main declarations

- **Symmetric multiplier reduction**: `Papers.arxiv_2107_04100.mk_exists_symmetric_multiplier`,
  `Papers.arxiv_2107_04100.mk_necessary_values_of_symmetric_multiplier`.
- **Residual polynomial & Chebyshev conditions**: `Papers.arxiv_2107_04100.mkResidualPoly`,
  `Papers.arxiv_2107_04100.mk_residual_pos_of_sufficient_cond`,
  `Papers.arxiv_2107_04100.mk_chebyshevBump_conditions`.
- **Root factorizations**: `Papers.arxiv_2107_04100.mk_even_roots_factorization`,
  `Papers.arxiv_2107_04100.mk_residual_simple_root_factorization`.
- **Min Knapsack SoS certificates & rank bounds**:
  `Papers.arxiv_2107_04100.mk_isConstrainedHypercubeSOS_of_conditions`,
  `Papers.arxiv_2107_04100.mkBumpDeg`, `Papers.arxiv_2107_04100.mkBumpHalfExp`,
  `Papers.arxiv_2107_04100.mk_sosRank_le_explicit`,
  `Papers.arxiv_2107_04100.mk_sosRank_le_bigO`.
- **Erratum witness & exact small-dimension bounds**:
  `Papers.arxiv_2107_04100.erratum_mk_sosRank_not_omega`,
  `Papers.arxiv_2107_04100.mk_sosRank_pos`,
  `Papers.arxiv_2107_04100.mk_sosRank_fin_two_eq`.

## Source correspondence

Corresponds to `arxiv.tex`:
- `` (lines 272–274, 715, 818): `mk_sosRank_le_bigO`,
  `mk_sosRank_le_explicit`, `erratum_mk_sosRank_not_omega`.
- Cook–Dash / Laurent `n = 2, P = 2` rank remark (line 269): `mk_sosRank_fin_two_eq`.
- ``, `\eqref{eq:necessaryMK}` (lines 719–730):
  `mk_exists_symmetric_multiplier`, `mk_necessary_values_of_symmetric_multiplier`.
- Sufficient conditions & `` (lines 731–741, 775–807):
  `mkResidualPoly`, `mk_residual_pos_of_sufficient_cond`, `mk_chebyshevBump_conditions`.
- Even-root factorization & Boolean hypercube SoS lifting (lines 808–818):
  `mk_even_roots_factorization`, `mk_residual_simple_root_factorization`,
  `mk_isConstrainedHypercubeSOS_of_conditions`.

## Formalization Notes

1. **Asymptotic direction typo `\Omega(\sqrt{n}\log(P))` for `O(\sqrt{n}\log(P))` in
   `` (`arxiv.tex`, line 273)**:
   - *Issue*: Line 271 states "In this paper, we prove an upper bound on the SoS rank for the MK
     problem", line 715 states "In this section, we prove an upper bound of `O(\sqrt{n}\log(P))` on
     the SoS rank for the MK problem", and line 818 concludes a certificate of degree
     `O(\sqrt{n}\log(P))`, whereas the theorem display on line 273 writes `\Omega(\sqrt{n}\log(P))`.
     Because `sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≤ |σ|` holds for every `P ≥ 2`, no
     lower bound of order `c √|σ| log P` can hold as `P → ∞` for any fixed dimension `|σ| ≥ 1`.
   - *Counterexample*: `Papers.arxiv_2107_04100.erratum_mk_sosRank_not_omega` refutes the
     existence of `c > 0`
     and `N : ℕ` for which `c * √|σ| * log P ≤ sosRank (mkConstraints σ P) (hammingWeightPoly σ)`
     holds for all `|σ| ≥ N` and `P ≥ 2`.
   - *Repair*: `Papers.arxiv_2107_04100.mk_sosRank_le_bigO` proves the intended upper bound
     `sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≤ C * √|σ| * log P`.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares Polynomial.Chebyshev PaperLib
open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### 1. Necessary Symmetric Multiplier Condition for Min Knapsack -/

section SymmetricMultiplier

/-- If `hammingWeightPoly σ - 1` admits a degree-`d` Min Knapsack sum-of-squares certificate in
`IsConstrainedHypercubeSOS (mkConstraints σ P) d`, then there exists a univariate polynomial
`sTilde : ℝ[X]` such that for every binary vector `x ∈ {0, 1}^σ`,
`0 ≤ sTilde.eval (∑ i, x i)` and
`sTilde.eval (∑ i, x i) * ((∑ i, x i) - 1 / P) ≤ (∑ i, x i) - 1`. -/
theorem mk_exists_symmetric_multiplier {σ : Type*} [Fintype σ] {P : ℝ} {d : ℕ}
    (hcert : IsConstrainedHypercubeSOS (mkConstraints σ P) d (hammingWeightPoly σ - 1)) :
    ∃ sTilde : ℝ[X], ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x →
      0 ≤ sTilde.eval (∑ i : σ, x i) ∧
        sTilde.eval (∑ i : σ, x i) * ((∑ i : σ, x i) - 1 / P) ≤ (∑ i : σ, x i) - 1 := by
  have hf_inv : ∀ π : Equiv.Perm σ,
      MvPolynomial.rename π (hammingWeightPoly σ - 1) = hammingWeightPoly σ - 1 := fun π ↦ by
    rw [map_sub, rename_hammingWeightPoly π, map_one]
  obtain ⟨s₀, s, r, hs₀, hs, -, -, hs_eq, -, -, heq⟩ :=
    hcert.symmetrize_of_perm_invariant (perm_invariant_mkConstraints σ P) hf_inv
  let s₁ : MvPolynomial σ ℝ := s (mkConstraintPoly σ P)
  have hs₁_sos : IsBoundedDegreeSOS d s₁ := hs _ (mem_mkConstraints_iff.mpr rfl)
  have hs₁_inv : ∀ π : Equiv.Perm σ, MvPolynomial.rename π s₁ = s₁ := fun π ↦ by
    dsimp [s₁]
    rw [← hs_eq π, rename_mkConstraintPoly]
  obtain ⟨sTilde, hsTilde⟩ := isHypercubeSymmetric_of_forall_rename_eq hs₁_inv
  refine ⟨sTilde, fun x hx ↦ ?_⟩
  have hval : eval x s₁ = sTilde.eval (∑ i : σ, x i) := hsTilde x hx
  have hs₁_nn : 0 ≤ sTilde.eval (∑ i : σ, x i) := hval ▸ hs₁_sos.eval_nonneg x
  have hideal : eval x (∑ i : σ, r i * (X i ^ 2 - X i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx.sq_eq i]
  have hev := congrArg (eval x) heq
  rw [mkConstraints_def, Finset.sum_singleton, map_sub, eval_hammingWeightPoly, map_one,
    map_add, map_add, map_mul, eval_mkConstraintPoly, hideal, add_zero] at hev
  change (∑ i : σ, x i) - 1 = eval x s₀ + eval x s₁ * ((∑ i : σ, x i) - 1 / P) at hev
  rw [hval] at hev
  exact ⟨hs₁_nn, by linarith [hs₀.eval_nonneg x]⟩

/-- Pointwise necessary conditions deduced from the symmetric multiplier inequality on `{0, 1}^σ`:
for `1 < P`, any `sTilde : ℝ[X]` satisfying `0 ≤ sTilde(|x|)` and
`sTilde(|x|) * (|x| - 1 / P) ≤ |x| - 1` on `{0, 1}^σ` satisfies `P ≤ sTilde(0)`, `sTilde(1) = 0`
(when `1 ≤ |σ|`), and `sTilde(k) ≤ (k - 1) / (k - 1 / P)` for every integer `2 ≤ k ≤ |σ|`. -/
theorem mk_necessary_values_of_symmetric_multiplier {σ : Type*} [Fintype σ] {P : ℝ} (hP : 1 < P)
    {sTilde : ℝ[X]}
    (hs : ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x →
      0 ≤ sTilde.eval (∑ i : σ, x i) ∧
        sTilde.eval (∑ i : σ, x i) * ((∑ i : σ, x i) - 1 / P) ≤ (∑ i : σ, x i) - 1) :
    P ≤ sTilde.eval 0 ∧
      (1 ≤ Fintype.card σ → sTilde.eval 1 = 0) ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ Fintype.card σ →
        sTilde.eval (k : ℝ) ≤ ((k : ℝ) - 1) / ((k : ℝ) - 1 / P) := by
  set n : ℕ := Fintype.card σ
  have hw_vec : ∀ k : ℕ, k ≤ n → ∃ x : σ → ℝ, UnitCommitment.IsBinaryVec x ∧
      ∑ i : σ, x i = (k : ℝ) := fun k hk ↦ by
    let x : σ → ℝ := fun i ↦ if (Fintype.equivFin σ i).1 < k then 1 else 0
    refine ⟨x, (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
        dsimp [x]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl], ?_⟩
    have heq : ∑ i : σ, x i = ∑ j : Fin n, if j.1 < k then (1 : ℝ) else 0 :=
      Equiv.sum_comp (Fintype.equivFin σ) fun j : Fin n ↦ if j.1 < k then (1 : ℝ) else 0
    rw [heq, Finset.sum_boole]
    have hflt : (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).card = k := by
      refine (Finset.card_bij (fun (j : Fin n) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans (Finset.card_range k)
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, hmk.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hflt]
  have hP_pos : 0 < P := zero_lt_one.trans hP
  have hdiv_lt : 1 / P < 1 := (div_lt_one hP_pos).mpr hP
  refine ⟨?_, fun h1 ↦ ?_, fun k hk2 hkn ↦ ?_⟩
  · obtain ⟨_, h0⟩ := hs 0 UnitCommitment.isBinaryVec_zero
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_sub] at h0
    have hmul := mul_le_mul_of_nonneg_right h0 hP_pos.le
    have hcancel : sTilde.eval 0 * -(1 / P) * P = -sTilde.eval 0 := by
      field_simp [hP_pos.ne']
    linarith
  · obtain ⟨x₁, hx₁_bin, hx₁_sum⟩ := hw_vec 1 h1
    obtain ⟨hnn, hle⟩ := hs x₁ hx₁_bin
    rw [hx₁_sum, Nat.cast_one] at hnn
    rw [hx₁_sum, Nat.cast_one, sub_self] at hle
    have hpos : 0 < 1 - 1 / P := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hpos) hnn
  · obtain ⟨xk, hxk_bin, hxk_sum⟩ := hw_vec k hkn
    obtain ⟨_, hle⟩ := hs xk hxk_bin
    rw [hxk_sum] at hle
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hden : 0 < (k : ℝ) - 1 / P := by linarith
    exact (le_div_iff₀ hden).mpr hle

end SymmetricMultiplier

/-! ### 2. Residual Polynomial and Chebyshev Parameter Conditions -/

section ResidualAndConditions

/-- The univariate Min Knapsack residual polynomial `(X - 1) - s₁ * (X - C (1 / P))`. -/
noncomputable def mkResidualPoly (P : ℝ) (s1 : ℝ[X]) : ℝ[X] :=
  (Polynomial.X - 1) - s1 * (Polynomial.X - Polynomial.C (1 / P))

lemma mkResidualPoly_def (P : ℝ) (s1 : ℝ[X]) :
    mkResidualPoly P s1 = (Polynomial.X - 1) - s1 * (Polynomial.X - Polynomial.C (1 / P)) :=
  rfl

@[simp, grind =]
lemma eval_mkResidualPoly (P : ℝ) (s1 : ℝ[X]) (x : ℝ) :
    (mkResidualPoly P s1).eval x = (x - 1) - s1.eval x * (x - 1 / P) := by
  simp [mkResidualPoly_def]

/-- Sufficient piecewise upper and lower bounds on `s1 : ℝ[X]` ensuring strict positivity of
`mkResidualPoly P s1` at `0` and across `(1, n]` for `1 < P`. -/
theorem mk_residual_pos_of_sufficient_cond {P : ℝ} (hP : 1 < P) {n : ℕ} {s1 : ℝ[X]}
    (hs0 : P < s1.eval 0)
    (hs12 : ∀ x ∈ Set.Icc (1 : ℝ) 2, s1.eval x ≤ (x - 1) / 2)
    (hs2n : ∀ x ∈ Set.Icc (2 : ℝ) n, s1.eval x ≤ 1 / 2) :
    0 < (mkResidualPoly P s1).eval 0 ∧
      ∀ x ∈ Set.Ioc (1 : ℝ) n, 0 < (mkResidualPoly P s1).eval x := by
  have hP_pos : 0 < P := zero_lt_one.trans hP
  have hinv_pos : 0 < 1 / P := div_pos zero_lt_one hP_pos
  have hinv_lt1 : 1 / P < 1 := (div_lt_one hP_pos).mpr hP
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [eval_mkResidualPoly]
    have hgt : 1 < s1.eval 0 * (1 / P) := by
      rw [mul_one_div]
      exact ( one_lt_div hP_pos ).mpr hs0
    linarith
  · rw [eval_mkResidualPoly]
    have hx_sub_pos : 0 < x - 1 / P := by linarith [hx.1]
    rcases le_or_gt x 2 with hx2 | hx2
    · have hs_le := hs12 x ⟨hx.1.le, hx2⟩
      have hmul_le : s1.eval x * (x - 1 / P) ≤ ((x - 1) / 2) * (x - 1 / P) :=
        mul_le_mul_of_nonneg_right hs_le hx_sub_pos.le
      have hx_lt : x - 1 / P < 2 := by linarith
      have hpos_half : 0 < (x - 1) / 2 := div_pos (sub_pos.mpr hx.1) two_pos
      have hstrict : ((x - 1) / 2) * (x - 1 / P) < x - 1 := by
        calc
          ((x - 1) / 2) * (x - 1 / P) < ((x - 1) / 2) * 2 :=
            mul_lt_mul_of_pos_left hx_lt hpos_half
          _ = x - 1 := div_mul_cancel₀ _ two_ne_zero
      linarith
    · have hs_le := hs2n x ⟨hx2.le, hx.2⟩
      have hmul_le : s1.eval x * (x - 1 / P) ≤ (1 / 2 : ℝ) * (x - 1 / P) :=
        mul_le_mul_of_nonneg_right hs_le hx_sub_pos.le
      linarith

/-- **Chebyshev Bump Conditions for Min Knapsack**: when `1 ≤ n`, `1 < P`, `3 * √n ≤ d`,
`0 < α ≤ n / (2 d^2)`, `Even m`, and
`(log P - log α) / (d * log(1 + √(2 * (1 - scaledSmallestRoot n d) / n)) - log 4) < m`,
the polynomial `s = chebyshevBumpPoly α n d m` satisfies:
1. `P < s.eval 0`,
2. `s.eval x ≤ (x - 1) / 2` for all `x ∈ [1, 2]`,
3. `s.eval x ≤ 1 / 2` for all `x ∈ [2, n]`,
and consequently `0 < (mkResidualPoly P s).eval x` for all `x ∈ {0} ∪ (1, n]`. -/
theorem mk_chebyshevBump_conditions {n d m : ℕ} (hn : 1 ≤ n) {P α : ℝ} (hP : 1 < P)
    (hd : 3 * Real.sqrt n ≤ (d : ℝ)) (hα_pos : 0 < α) (hα_le : α ≤ (n : ℝ) / (2 * (d : ℝ) ^ 2))
    (hme : Even m)
    (hm_gt : (Real.log P - Real.log α) /
        ((d : ℝ) * Real.log (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)) - Real.log 4) <
      (m : ℝ)) :
    P < (chebyshevBumpPoly α n d m).eval 0 ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 2, (chebyshevBumpPoly α n d m).eval x ≤ (x - 1) / 2) ∧
      (∀ x ∈ Set.Icc (2 : ℝ) n, (chebyshevBumpPoly α n d m).eval x ≤ 1 / 2) ∧
      (0 < (mkResidualPoly P (chebyshevBumpPoly α n d m)).eval 0 ∧
        ∀ x ∈ Set.Ioc (1 : ℝ) n, 0 < (mkResidualPoly P (chebyshevBumpPoly α n d m)).eval x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_ge1
  have hd_ge3 : (3 : ℝ) ≤ d := by linarith
  have hd1 : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast (by linarith : (0 : ℝ) < d)
    omega
  have hd_sq : 9 * (n : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hd 2
    rwa [mul_pow, Real.sq_sqrt hn_pos.le, show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
  have hα_half : α ≤ 1 / 2 := by
    refine hα_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  let B : ℝ := 1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have h8 : (8 : ℝ) ≤ B ^ d := eight_le_one_add_sqrt_pow_of_three_mul_sqrt_le hn hd
  have hlog8 : Real.log 8 ≤ (d : ℝ) * Real.log B := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by norm_num) h8
  have hlog8_sub : Real.log 8 - Real.log 4 = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hden_ge : Real.log 2 ≤ (d : ℝ) * Real.log B - Real.log 4 := by linarith
  have hden_pos : 0 < (d : ℝ) * Real.log B - Real.log 4 :=
    (Real.log_pos (by norm_num)).trans_le hden_ge
  have hnum_pos : 0 < Real.log P - Real.log α :=
    sub_pos.mpr (Real.log_lt_log hα_pos (by linarith))
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := (div_pos hnum_pos hden_pos).trans hm_gt
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm_pos_r
    omega
  have hP_lt_s0 : P < (chebyshevBumpPoly α n d m).eval 0 := by
    have hpi_lt : Real.pi / 2 * Real.sqrt n < (d : ℝ) := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    have hge := chebyshevBumpPoly_eval_zero_ge hα_pos.le hn hpi_lt hme
    have hmul_lt : Real.log P - Real.log α < (m : ℝ) * ((d : ℝ) * Real.log B - Real.log 4) :=
      (div_lt_iff₀ hden_pos).mp hm_gt
    have hbase_pos : 0 < (1 / 4 : ℝ) * B ^ d := by positivity
    have hlog_pow : Real.log (((1 / 4 : ℝ) * B ^ d) ^ m) =
        (m : ℝ) * ((d : ℝ) * Real.log B - Real.log 4) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hB_pos d).ne', Real.log_pow,
        show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
      ring
    have hlog_lt : Real.log P < Real.log (α * ((1 / 4 : ℝ) * B ^ d) ^ m) := by
      rw [Real.log_mul hα_pos.ne' (pow_pos hbase_pos m).ne', hlog_pow]
      linarith
    have hP_pos : 0 < P := zero_lt_one.trans hP
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log hP_pos, Real.exp_log (mul_pos hα_pos (pow_pos hbase_pos m))] at hexp
    exact hexp.trans_le hge
  have hs12 : ∀ x ∈ Set.Icc (1 : ℝ) 2, (chebyshevBumpPoly α n d m).eval x ≤ (x - 1) / 2 := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 1) := ⟨hx.1, by linarith [hx.2]⟩
    have hmin := (chebyshevBumpPoly_le_min_Icc_add_one hα_pos.le hn hd1 hm1 hx').trans
      (min_le_left _ _)
    have hcoef : α * (d : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ) ^ 2)).mp hα_le
      linarith
    exact hmin.trans ((mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hx.1)).trans_eq (by ring))
  have hs2n : ∀ x ∈ Set.Icc (2 : ℝ) n, (chebyshevBumpPoly α n d m).eval x ≤ 1 / 2 := by
    intro x hx
    have hx' : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ((chebyshevBumpPoly_le_min_Icc_add_one hα_pos.le hn hd1 hm1 hx').trans
      (min_le_right _ _)).trans hα_half
  exact ⟨hP_lt_s0, hs12, hs2n, mk_residual_pos_of_sufficient_cond hP hP_lt_s0 hs12 hs2n⟩

end ResidualAndConditions

/-! ### 3. Even-Root and Simple-Root Factorizations of the Residual Polynomial -/

section Factorizations

private lemma peel_roots_on_Icc (R : ℝ) :
    ∀ D : ℕ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ D →
      ∃ (m : ℕ) (r : Fin m → ℝ) (p : ℝ[X]),
        (∀ j : Fin m, r j ∈ Set.Icc (0 : ℝ) R) ∧
        q = p * ∏ j : Fin m, (Polynomial.X - Polynomial.C (r j)) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) R, p.eval x ≠ 0 := by
  intro D
  induction D with
  | zero =>
    intro q hq0 hdeg
    have hqC : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (hqC.trans (by rw [hc, map_zero]))
    refine ⟨0, Fin.elim0, q, fun j ↦ Fin.elim0 j, by simp, fun x _ ↦ ?_⟩
    rw [hqC, Polynomial.eval_C]
    exact hc0
  | succ D ih =>
    intro q hq0 hdeg
    by_cases hnoroot : ∀ x ∈ Set.Icc (0 : ℝ) R, q.eval x ≠ 0
    · exact ⟨0, Fin.elim0, q, fun j ↦ Fin.elim0 j, by simp, hnoroot⟩
    · push Not at hnoroot
      obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hnoroot
      obtain ⟨q₁, hq₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot r₀ from hr₀_eq)
      have hlin_ne : Polynomial.X - Polynomial.C r₀ ≠ 0 := Polynomial.X_sub_C_ne_zero r₀
      have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hq0 (hq₁_eq.trans (by rw [h0, mul_zero]))
      have hdeg₁ : q₁.natDegree ≤ D := by
        have hmul_deg : q.natDegree = 1 + q₁.natDegree := by
          rw [hq₁_eq, Polynomial.natDegree_mul hlin_ne hq₁_ne, Polynomial.natDegree_X_sub_C]
        omega
      obtain ⟨m, r, p, hr_mem, hq₁_fac, hp_nz⟩ := ih q₁ hq₁_ne hdeg₁
      refine ⟨m + 1, Fin.cons r₀ r, p, ?_, ?_, hp_nz⟩
      · intro j
        refine Fin.cases hr₀_mem (fun i ↦ hr_mem i) j
      · rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hq₁_eq, hq₁_fac]
        ring

/-- **Even-Roots Factorization**: if `2 ≤ n` and `s0 : ℝ[X]` satisfies `0 < s0.eval 0` and
`0 < s0.eval x` for all `x ∈ (1, n]`, then `s0` has an even number `2 * ℓ` of real roots (counted
with multiplicity) in `[0, n]`, all lying in `(0, 1]`, and factors as
`p * ∏ i : Fin ℓ, ((X - C (a i)) * (X - C (b i)))` where `p` is strictly positive on `[0, n]`. -/
theorem mk_even_roots_factorization {n : ℕ} (hn : 2 ≤ n) {s0 : ℝ[X]} (h0 : 0 < s0.eval 0)
    (h1n : ∀ x ∈ Set.Ioc (1 : ℝ) n, 0 < s0.eval x) :
    ∃ (ℓ : ℕ) (a b : Fin ℓ → ℝ) (p : ℝ[X]),
      (∀ i : Fin ℓ, a i ∈ Set.Ioc (0 : ℝ) 1 ∧ b i ∈ Set.Ioc (0 : ℝ) 1) ∧
      s0 = p * ∏ i : Fin ℓ, ((Polynomial.X - Polynomial.C (a i)) *
        (Polynomial.X - Polynomial.C (b i))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) n, 0 < p.eval x := by
  have hs0_ne : s0 ≠ 0 := fun h ↦ by simp [h] at h0
  obtain ⟨m, r, p, hr_mem, hs0_fac, hp_nz⟩ := peel_roots_on_Icc (n : ℝ) s0.natDegree s0 hs0_ne
    le_rfl
  have hr_Ioc : ∀ j : Fin m, r j ∈ Set.Ioc (0 : ℝ) 1 := fun j ↦ by
    have hroot : s0.eval (r j) = 0 := by
      rw [hs0_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    have hgt0 : 0 < r j := lt_of_le_of_ne (hr_mem j).1 fun heq ↦ by
      rw [← heq] at hroot; linarith
    have hle1 : r j ≤ 1 := by
      by_contra hgt1
      have hlt : 1 < r j := not_le.mp hgt1
      linarith [h1n (r j) ⟨hlt, (hr_mem j).2⟩]
    exact ⟨hgt0, hle1⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_eval_n : 0 < p.eval (n : ℝ) := by
    have hs0_n : 0 < s0.eval (n : ℝ) := h1n (n : ℝ) ⟨by linarith, le_rfl⟩
    rw [hs0_fac, Polynomial.eval_mul, Polynomial.eval_prod] at hs0_n
    have hprod_pos : 0 < ∏ j : Fin m, ((Polynomial.X - Polynomial.C (r j)).eval (n : ℝ)) :=
      Finset.prod_pos fun j _ ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        linarith [(hr_Ioc j).2]
    exact pos_of_mul_pos_left hs0_n hprod_pos.le
  have hp_pos : ∀ x ∈ Set.Icc (0 : ℝ) n, 0 < p.eval x := fun x hx ↦ by
    by_contra hnp
    have hle : p.eval x ≤ 0 := not_lt.mp hnp
    have hlt : p.eval x < 0 := lt_of_le_of_ne hle (hp_nz x hx)
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hx.2 p.continuous.continuousOn
      ⟨hlt.le, hp_eval_n.le⟩
    exact hp_nz z ⟨hx.1.trans hz_mem.1, hz_mem.2⟩ hz_eq
  have hme : Even m := by
    have hs0_zero := h0
    rw [hs0_fac, Polynomial.eval_mul, Polynomial.eval_prod] at hs0_zero
    have hprod_eq : (∏ j : Fin m, (Polynomial.X - Polynomial.C (r j)).eval 0) =
        (-1 : ℝ) ^ m * ∏ j : Fin m, r j := by
      have hneg : ∀ j : Fin m, (Polynomial.X - Polynomial.C (r j)).eval 0 = (-1 : ℝ) * r j :=
        fun j ↦ by simp
      simp_rw [hneg]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq] at hs0_zero
    have hr_prod_pos : 0 < ∏ j : Fin m, r j := Finset.prod_pos fun j _ ↦ (hr_Ioc j).1
    have hpow_pos : 0 < (-1 : ℝ) ^ m := by
      have h1 := pos_of_mul_pos_right hs0_zero (hp_pos 0 ⟨le_rfl, by linarith⟩).le
      exact pos_of_mul_pos_left h1 hr_prod_pos.le
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hpow_pos
    linarith
  obtain ⟨ℓ, hm_eq⟩ := hme
  let e : Fin (ℓ + ℓ) ≃ Fin m := finCongr hm_eq.symm
  let a : Fin ℓ → ℝ := fun i ↦ r (e (Fin.castAdd ℓ i))
  let b : Fin ℓ → ℝ := fun i ↦ r (e (Fin.natAdd ℓ i))
  refine ⟨ℓ, a, b, p, fun i ↦ ⟨hr_Ioc _, hr_Ioc _⟩, ?_, hp_pos⟩
  rw [hs0_fac]
  congr 1
  rw [← Equiv.prod_comp e (fun j ↦ Polynomial.X - Polynomial.C (r j)), Fin.prod_univ_add,
    ← Finset.prod_mul_distrib]

/-- **Simple-Root Factorization for `chebyshevBumpPoly`**: for `1 ≤ n`, `1 < P`, `0 < α`, `1 ≤ d`,
`2 ≤ m`, and `Even m`, if `P < (chebyshevBumpPoly α n d m).eval 0` and
`0 < (mkResidualPoly P (chebyshevBumpPoly α n d m)).eval x` for all `x ∈ (1, n]`, then
`s0 = mkResidualPoly P (chebyshevBumpPoly α n d m)` has a unique root `a ∈ (0, 1 / P)` alongside
`1` in `[0, n]`, and factors as `p * ((X - C a) * (X - 1))` with `p > 0` on `[0, n]`. -/
theorem mk_residual_simple_root_factorization {n d m : ℕ} (hn : 1 ≤ n) {P α : ℝ} (hP : 1 < P)
    (hα : 0 < α) (hd : 1 ≤ d) (hm : 2 ≤ m) (hme : Even m)
    (hs0_gt : P < (chebyshevBumpPoly α n d m).eval 0)
    (h1n : ∀ x ∈ Set.Ioc (1 : ℝ) n, 0 < (mkResidualPoly P (chebyshevBumpPoly α n d m)).eval x) :
    ∃ (a : ℝ) (p : ℝ[X]),
      a ∈ Set.Ioo (0 : ℝ) (1 / P) ∧
      {x ∈ Set.Icc (0 : ℝ) n | (mkResidualPoly P (chebyshevBumpPoly α n d m)).eval x = 0} =
        {a, 1} ∧
      mkResidualPoly P (chebyshevBumpPoly α n d m) =
        p * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - 1)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) n, 0 < p.eval x := by
  have hP_pos : 0 < P := zero_lt_one.trans hP
  have hinv_pos : 0 < 1 / P := div_pos zero_lt_one hP_pos
  have hinv_lt1 : 1 / P < 1 := (div_lt_one hP_pos).mpr hP
  let q : ℝ[X] := chebyshevBumpQuotient α n d m
  let L : ℝ[X] := Polynomial.X - Polynomial.C (1 / P)
  let Q : ℝ[X] := 1 - L * q
  let s0 : ℝ[X] := mkResidualPoly P (chebyshevBumpPoly α n d m)
  have hs0_Q : s0 = Q * (Polynomial.X - 1) := by
    dsimp [s0]
    rw [mkResidualPoly_def, chebyshevBumpPoly_eq_X_sub_one_mul_quotient α hn hd (by omega)]
    dsimp [Q, L, q]
    ring
  have hs0_eval_Q : ∀ x : ℝ, s0.eval x = Q.eval x * (x - 1) := fun x ↦ by
    rw [hs0_Q, Polynomial.eval_mul]
    exact congrArg (Q.eval x * ·) (by simp)
  have hQ_eval : ∀ x : ℝ, Q.eval x = 1 - (x - 1 / P) * q.eval x := fun x ↦ by simp [Q, L]
  have hs0_zero_pos : 0 < s0.eval 0 := by
    dsimp [s0]
    rw [eval_mkResidualPoly]
    have hgt : 1 < (chebyshevBumpPoly α n d m).eval 0 * (1 / P) := by
      rw [mul_one_div]
      exact (one_lt_div hP_pos).mpr hs0_gt
    linarith
  have hQ_zero_neg : Q.eval 0 < 0 := by
    have hev := hs0_zero_pos
    rw [hs0_eval_Q 0] at hev
    linarith
  have hQ_ge_one : ∀ x ∈ Set.Icc (1 / P) 1, 1 ≤ Q.eval x := fun x hx ↦ by
    rw [hQ_eval]
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
    · rw [show q.eval 1 = 0 from eval_one_chebyshevBumpQuotient α hn hd hm, mul_zero, sub_zero]
    · have hq_neg : q.eval x < 0 := eval_chebyshevBumpQuotient_neg hα hn hd hm hme hx_lt1
      have hlin_nn : 0 ≤ x - 1 / P := sub_nonneg.mpr hx.1
      nlinarith
  have hQ_deriv_pos : ∀ x ≤ 1 / P, 0 < Q.derivative.eval x := fun x hx ↦ by
    have hL_der : L.derivative = 1 := by
      dsimp [L]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    have hQd : Q.derivative.eval x = -q.eval x + (1 / P - x) * q.derivative.eval x := by
      dsimp [Q]
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
        Polynomial.derivative_mul, hL_der, one_mul]
      simp only [L, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hQd]
    have hx_lt1 : x < 1 := hx.trans_lt hinv_lt1
    have hq_neg : q.eval x < 0 := eval_chebyshevBumpQuotient_neg hα hn hd hm hme hx_lt1
    have hqd_pos : 0 < q.derivative.eval x :=
      derivative_eval_chebyshevBumpQuotient_pos hα hn hd hm hme hx_lt1
    have hsub_nn : 0 ≤ 1 / P - x := sub_nonneg.mpr hx
    nlinarith
  have hQ_mono : StrictMonoOn (fun x ↦ Q.eval x) (Set.Icc 0 (1 / P)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / P)) Q.continuous.continuousOn fun x hx ↦ ?_
    rw [(Q.hasDerivAt x).deriv]
    exact hQ_deriv_pos x (interior_subset hx).2
  have hQ_inv : 1 ≤ Q.eval (1 / P) := hQ_ge_one (1 / P) ⟨le_rfl, hinv_lt1.le⟩
  obtain ⟨a, ha_Icc, ha_root⟩ := intermediate_value_Icc hinv_pos.le Q.continuous.continuousOn
    ⟨hQ_zero_neg.le, by linarith⟩
  have ha_root' : Q.eval a = 0 := ha_root
  have ha_gt0 : 0 < a := lt_of_le_of_ne ha_Icc.1 fun heq ↦ by
    rw [← heq] at ha_root'; linarith
  have ha_lt_inv : a < 1 / P := lt_of_le_of_ne ha_Icc.2 fun heq ↦ by
    rw [heq] at ha_root'; linarith
  have hQ_root_iff : ∀ x ∈ Set.Icc (0 : ℝ) 1, Q.eval x = 0 ↔ x = a := fun x hx ↦ by
    refine ⟨fun hx0 ↦ ?_, fun hEq ↦ hEq ▸ ha_root'⟩
    rcases le_or_gt x (1 / P) with hle | hgt
    · exact hQ_mono.injOn ⟨hx.1, hle⟩ ha_Icc (hx0.trans ha_root'.symm)
    · linarith [hQ_ge_one x ⟨hgt.le, hx.2⟩]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hzero_set : {x ∈ Set.Icc (0 : ℝ) n | s0.eval x = 0} = {a, 1} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hx0⟩ ↦ ?_, ?_⟩
    · rcases le_or_gt x 1 with hx1 | hx1
      · rw [hs0_eval_Q x, mul_eq_zero, sub_eq_zero] at hx0
        exact hx0.imp_left (hQ_root_iff x ⟨hx.1, hx1⟩).mp
      · exfalso
        linarith [h1n x ⟨hx1, hx.2⟩]
    · rintro (rfl | rfl)
      · refine ⟨⟨ha_gt0.le, (ha_lt_inv.trans hinv_lt1).le.trans hn_ge1⟩, ?_⟩
        rw [hs0_eval_Q, ha_root', zero_mul]
      · refine ⟨⟨zero_le_one, hn_ge1⟩, ?_⟩
        rw [hs0_eval_Q, sub_self, mul_zero]
  obtain ⟨p, hp_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (show Q.IsRoot a from ha_root)
  have hQ_fac : Q = p * (Polynomial.X - Polynomial.C a) := by rw [hp_eq, mul_comm]
  have hs0_fac : s0 = p * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - 1)) := by
    rw [hs0_Q, hQ_fac, mul_assoc]
  refine ⟨a, p, ⟨ha_gt0, ha_lt_inv⟩, hzero_set, hs0_fac, fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases lt_trichotomy x a with hxa | rfl | hax
    · have hQ_neg : Q.eval x < 0 := by
        rw [← ha_root]
        exact hQ_mono ⟨hx.1, hxa.le.trans ha_Icc.2⟩ ha_Icc hxa
      rw [hQ_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hQ_neg
      exact pos_of_mul_neg_left hQ_neg (by linarith)
    · have hd_at_x : Q.derivative.eval x = p.eval x := by
        have hd_eq : Q.derivative = p.derivative * (Polynomial.X - Polynomial.C x) + p := by
          rw [hQ_fac, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
        rw [hd_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_add]
      rw [← hd_at_x]
      exact hQ_deriv_pos x ha_Icc.2
    · have hQ_pos : 0 < Q.eval x := by
        rcases le_or_gt x (1 / P) with hle | hgt
        · rw [← ha_root]
          exact hQ_mono ha_Icc ⟨hx.1, hle⟩ hax
        · linarith [hQ_ge_one x ⟨hgt.le, hx1⟩]
      rw [hQ_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hQ_pos
      exact pos_of_mul_pos_left hQ_pos (by linarith)
  · have hs0_pos : 0 < s0.eval x := h1n x ⟨hx1, hx.2⟩
    rw [hs0_fac, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hs0_pos
    have ha_lt1 : a < 1 := ha_lt_inv.trans hinv_lt1
    have hquad_pos : 0 < (x - a) * (x - 1) := mul_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_left hs0_pos hquad_pos.le

end Factorizations

/-! ### 4. Constrained Hypercube SoS Certificates and Main Min Knapsack Rank Bound -/

section MainMinKnapsackRank

private lemma isHypercubeIdealSOS_mul_fin_prod_quad {σ : Type*} [Fintype σ] :
    ∀ (m d₀ : ℕ) (f : MvPolynomial σ ℝ) (a b : Fin m → ℝ),
      IsHypercubeIdealSOS d₀ f →
      (∀ i : Fin m, a i ∈ Set.Icc (0 : ℝ) 1 ∧ b i ∈ Set.Icc (0 : ℝ) 1) →
      IsHypercubeIdealSOS (d₀ + 2 * m)
        (f * ∏ i : Fin m, Polynomial.aeval (hammingWeightPoly σ)
          ((Polynomial.X - Polynomial.C (a i)) * (Polynomial.X - Polynomial.C (b i))))
  | 0, d₀, f, _, _, hf, _ => by simpa using hf
  | m + 1, d₀, f, a, b, hf, hab => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    have hprev := isHypercubeIdealSOS_mul_fin_prod_quad m d₀ f
      (fun i ↦ a (Fin.castSucc i)) (fun i ↦ b (Fin.castSucc i)) hf
      (fun i ↦ hab (Fin.castSucc i))
    have hlast := isHypercubeIdealSOS_roots_in_zero_one (σ := σ) (hab (Fin.last m)).1
      (hab (Fin.last m)).2
    have hmul := hprev.mul hlast
    rwa [show d₀ + 2 * m + 1 + 1 = d₀ + 2 * (m + 1) by omega] at hmul

private lemma natDegree_fin_prod_quad {ℓ : ℕ} (a b : Fin ℓ → ℝ) :
    (∏ i : Fin ℓ, ((Polynomial.X - Polynomial.C (a i)) *
      (Polynomial.X - Polynomial.C (b i)))).natDegree = 2 * ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Fin.prod_univ_castSucc]
    have hprod_ne : (∏ i : Fin ℓ, ((Polynomial.X - Polynomial.C (a (Fin.castSucc i))) *
        (Polynomial.X - Polynomial.C (b (Fin.castSucc i))))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hlast_ne : (Polynomial.X - Polynomial.C (a (Fin.last ℓ))) *
        (Polynomial.X - Polynomial.C (b (Fin.last ℓ))) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hlast_deg : ((Polynomial.X - Polynomial.C (a (Fin.last ℓ))) *
        (Polynomial.X - Polynomial.C (b (Fin.last ℓ)))).natDegree = 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    rw [Polynomial.natDegree_mul hprod_ne hlast_ne, ih, hlast_deg]
    omega

/-- Any univariate sum-of-squares multiplier `s1 ∈ IsUniBoundedSOS k` satisfying the three
sufficient conditions on `{0} ∪ [1, |σ|]` (`2 ≤ |σ|`, `1 < P`) yields a constrained Boolean
hypercube sum-of-squares certificate in `IsConstrainedHypercubeSOS (mkConstraints σ P) (2 * k)`
for `hammingWeightPoly σ - 1`. -/
theorem mk_isConstrainedHypercubeSOS_of_conditions {σ : Type*} [Fintype σ]
    (hcard : 2 ≤ Fintype.card σ) {P : ℝ} (hP : 1 < P) {k : ℕ} {s1 : ℝ[X]}
    (hs1_sos : IsUniBoundedSOS k s1) (hs0 : P < s1.eval 0)
    (hs12 : ∀ x ∈ Set.Icc (1 : ℝ) 2, s1.eval x ≤ (x - 1) / 2)
    (hs2n : ∀ x ∈ Set.Icc (2 : ℝ) (Fintype.card σ), s1.eval x ≤ 1 / 2) :
    IsConstrainedHypercubeSOS (mkConstraints σ P) (2 * k) (hammingWeightPoly σ - 1) := by
  set n : ℕ := Fintype.card σ
  obtain ⟨hr0, hr1n⟩ := mk_residual_pos_of_sufficient_cond hP hs0 hs12 hs2n
  obtain ⟨ℓ, a, b, p, hab, hs0_fac, hp_pos⟩ := mk_even_roots_factorization hcard hr0 hr1n
  have hs0_deg : (mkResidualPoly P s1).natDegree ≤ 2 * k + 1 := by
    have hd1 : s1.natDegree ≤ 2 * k := hs1_sos.natDegree_le
    have hlin1 : (Polynomial.X - (1 : ℝ[X])).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hlin2 : (Polynomial.X - Polynomial.C (1 / P)).natDegree ≤ 1 := by simp
    rw [mkResidualPoly_def]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hp_ne : p ≠ 0 := fun h ↦ by
    have := hp_pos 0 ⟨le_rfl, Nat.cast_nonneg n⟩
    simp [h] at this
  have hprod_ne : (∏ i : Fin ℓ, ((Polynomial.X - Polynomial.C (a i)) *
      (Polynomial.X - Polynomial.C (b i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hdeg_sum : p.natDegree + 2 * ℓ ≤ 2 * k + 1 := by
    rw [hs0_fac, Polynomial.natDegree_mul hp_ne hprod_ne, natDegree_fin_prod_quad] at hs0_deg
    exact hs0_deg
  have hℓ_le : ℓ ≤ k := by omega
  have hp_deg : p.natDegree ≤ 2 * (k - ℓ) + 2 := by omega
  let w : MvPolynomial σ ℝ := hammingWeightPoly σ
  have hp_sos : IsHypercubeIdealSOS (k - ℓ) (Polynomial.aeval w p) :=
    isHypercubeIdealSOS_aeval_hammingWeight_of_eval_nonneg hp_deg fun x hx ↦ (hp_pos x hx).le
  have hab_Icc : ∀ i : Fin ℓ, a i ∈ Set.Icc (0 : ℝ) 1 ∧ b i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨⟨(hab i).1.1.le, (hab i).1.2⟩, ⟨(hab i).2.1.le, (hab i).2.2⟩⟩
  have hres_sos : IsHypercubeIdealSOS (2 * k) (Polynomial.aeval w (mkResidualPoly P s1)) := by
    have hmul := isHypercubeIdealSOS_mul_fin_prod_quad ℓ (k - ℓ) (Polynomial.aeval w p) a b hp_sos
      hab_Icc
    rw [← map_prod, ← map_mul, ← hs0_fac] at hmul
    exact hmul.mono (by omega)
  have hdecomp : w - 1 =
      Polynomial.aeval w (mkResidualPoly P s1) + mkConstraintPoly σ P * Polynomial.aeval w s1 := by
    have hlin :
        mkConstraintPoly σ P = Polynomial.aeval w (Polynomial.X - Polynomial.C (1 / P)) := by
      simp [w, mkConstraintPoly_def, algebraMap_eq]
    rw [hlin, mul_comm (Polynomial.aeval w _) _, ← map_mul, ← map_add, mkResidualPoly_def,
      sub_add_cancel, map_sub, Polynomial.aeval_X, map_one]
  have hs1_mv : IsBoundedDegreeSOS (2 * k) (Polynomial.aeval w s1) :=
    (aeval_hammingWeightPoly_isBoundedDegreeSOS hs1_sos).mono (by omega)
  have hcon_sos : IsConstrainedHypercubeSOS (mkConstraints σ P) (2 * k)
      (mkConstraintPoly σ P * Polynomial.aeval w s1) := by
    simpa only [Nat.zero_add] using
      (isConstrainedHypercubeSOS_of_mem 0 (mem_mkConstraints_iff.mpr rfl)).mul_isBoundedDegreeSOS
        hs1_mv
  rw [show hammingWeightPoly σ - 1 = w - 1 from rfl, hdecomp]
  exact (isConstrainedHypercubeSOS_of_isHypercubeIdealSOS (mkConstraints σ P) hres_sos).add hcon_sos

/-- Explicit Chebyshev degree `⌈3 √n⌉₊` used in the Min Knapsack certificate. -/
noncomputable def mkBumpDeg (n : ℕ) : ℕ :=
  Nat.ceil (3 * Real.sqrt n)

lemma mkBumpDeg_def (n : ℕ) : mkBumpDeg n = Nat.ceil (3 * Real.sqrt n) :=
  rfl

/-- Explicit half-exponent `⌈6 log P / log 2⌉₊ + 1` used in the Min Knapsack certificate. -/
noncomputable def mkBumpHalfExp (P : ℝ) : ℕ :=
  Nat.ceil (6 * Real.log P / Real.log 2) + 1

lemma mkBumpHalfExp_def (P : ℝ) :
    mkBumpHalfExp P = Nat.ceil (6 * Real.log P / Real.log 2) + 1 :=
  rfl

/-- **Explicit Min Knapsack Certificate and Rank Bound**: for every nonempty finite index type `σ`
and every `2 ≤ P`, `hammingWeightPoly σ - 1` belongs to
`IsConstrainedHypercubeSOS (mkConstraints σ P) (mkBumpDeg |σ| * mkBumpHalfExp P + 2)`, and hence
`sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≤ mkBumpDeg |σ| * mkBumpHalfExp P + 2`. -/
theorem mk_sosRank_le_explicit {σ : Type*} [Fintype σ] [Nonempty σ] {P : ℝ} (hP : 2 ≤ P) :
    IsConstrainedHypercubeSOS (mkConstraints σ P)
        (mkBumpDeg (Fintype.card σ) * mkBumpHalfExp P + 2) (hammingWeightPoly σ - 1) ∧
      sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≤
        mkBumpDeg (Fintype.card σ) * mkBumpHalfExp P + 2 := by
  set n : ℕ := Fintype.card σ
  have hn : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP1 : 1 < P := by linarith
  set d : ℕ := mkBumpDeg n
  set kExp : ℕ := mkBumpHalfExp P
  let m : ℕ := 2 * kExp
  have hd_ge : 3 * Real.sqrt n ≤ (d : ℝ) := Nat.le_ceil _
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hd_le_4 : (d : ℝ) ≤ 4 * Real.sqrt n := by
    have hlt : (d : ℝ) < 3 * Real.sqrt n + 1 :=
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * Real.sqrt n)
    linarith
  have hd1 : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast (by linarith : (0 : ℝ) < d)
    omega
  let α : ℝ := (n : ℝ) / (2 * (d : ℝ) ^ 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_ge : (1 / 32 : ℝ) ≤ α := by
    have hd_sq_le : (d : ℝ) ^ 2 ≤ 16 * (n : ℝ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_4 2
      rwa [mul_pow, Real.sq_sqrt hn_pos.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
    dsimp [α]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hme : Even m := even_two_mul kExp
  have hm2 : 2 ≤ m := by dsimp [m, kExp]; rw [mkBumpHalfExp_def]; omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogP_ge : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
  have hm_gt : (Real.log P - Real.log α) /
      ((d : ℝ) * Real.log (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)) - Real.log 4) <
        (m : ℝ) := by
    let B : ℝ := 1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)
    have h8 : (8 : ℝ) ≤ B ^ d := eight_le_one_add_sqrt_pow_of_three_mul_sqrt_le hn hd_ge
    have hlog8 : Real.log 8 ≤ (d : ℝ) * Real.log B := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by norm_num) h8
    have hlog8_sub : Real.log 8 - Real.log 4 = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hden_ge : Real.log 2 ≤ (d : ℝ) * Real.log B - Real.log 4 := by linarith
    have hden_pos : 0 < (d : ℝ) * Real.log B - Real.log 4 := hlog2_pos.trans_le hden_ge
    have hlogα_ge : -5 * Real.log 2 ≤ Real.log α := by
      have h32 : (1 / 32 : ℝ) = ((2 : ℝ) ^ (5 : ℕ))⁻¹ := by norm_num
      have hle := Real.log_le_log (by norm_num) hα_ge
      rw [h32, Real.log_inv, Real.log_pow] at hle
      push_cast at hle
      linarith
    have hnum_le : Real.log P - Real.log α ≤ 6 * Real.log P := by linarith
    have hnum_nn : 0 ≤ Real.log P - Real.log α := by
      have hα_le1 : α ≤ 1 := by
        have hd_sq_ge : 9 * (n : ℝ) ≤ (d : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hd_ge 2
          rwa [mul_pow, Real.sq_sqrt hn_pos.le, show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
        dsimp [α]
        exact (div_le_one (by positivity)).mpr (by linarith)
      have hlogα_np : Real.log α ≤ 0 := Real.log_nonpos hα_pos.le hα_le1
      linarith
    have hfrac_le : (Real.log P - Real.log α) / ((d : ℝ) * Real.log B - Real.log 4) ≤
        6 * Real.log P / Real.log 2 := by
      calc
        (Real.log P - Real.log α) / ((d : ℝ) * Real.log B - Real.log 4)
            ≤ (Real.log P - Real.log α) / Real.log 2 :=
              div_le_div_of_nonneg_left hnum_nn hlog2_pos hden_ge
        _ ≤ 6 * Real.log P / Real.log 2 := div_le_div_of_nonneg_right hnum_le hlog2_pos.le
    have hk_gt : 6 * Real.log P / Real.log 2 < (kExp : ℝ) := by
      dsimp [kExp]; rw [mkBumpHalfExp_def]
      push_cast
      linarith [Nat.le_ceil (6 * Real.log P / Real.log 2)]
    have hk_le_m : (kExp : ℝ) ≤ (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) kExp]
    exact (hfrac_le.trans_lt hk_gt).trans_le hk_le_m
  obtain ⟨hs0_gt, -, -, _, h1n⟩ :=
    mk_chebyshevBump_conditions hn hP1 hd_ge hα_pos le_rfl hme hm_gt
  obtain ⟨a, p, ha_Ioo, -, hs0_fac, hp_pos⟩ :=
    mk_residual_simple_root_factorization hn hP1 hα_pos hd1 hm2 hme hs0_gt h1n
  let s1 : ℝ[X] := chebyshevBumpPoly α n d m
  have hs1_sos : IsUniBoundedSOS (d * kExp) s1 := by
    have hdiv2 : m / 2 = kExp := by dsimp [m]; omega
    rw [← hdiv2]
    exact isUniBoundedSOS_chebyshevBumpPoly hα_pos.le n d hme
  have hs0_deg : (mkResidualPoly P s1).natDegree ≤ 2 * (d * kExp) + 1 := by
    have hd1_s1 : s1.natDegree ≤ 2 * (d * kExp) := hs1_sos.natDegree_le
    have hlin1 : (Polynomial.X - (1 : ℝ[X])).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hlin2 : (Polynomial.X - Polynomial.C (1 / P)).natDegree ≤ 1 := by simp
    rw [mkResidualPoly_def]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have := hp_pos 0 ⟨le_rfl, Nat.cast_nonneg n⟩
    simp [h0] at this
  have hquad_ne : (Polynomial.X - Polynomial.C a) * (Polynomial.X - (1 : ℝ[X])) ≠ 0 := by
    rw [← map_one Polynomial.C]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero 1)
  have hquad_deg :
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - (1 : ℝ[X]))).natDegree = 2 := by
    rw [← map_one Polynomial.C,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero 1),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hp_deg : p.natDegree ≤ 2 * (d * kExp) + 2 := by
    rw [hs0_fac, Polynomial.natDegree_mul hp_ne hquad_ne, hquad_deg] at hs0_deg
    omega
  let w : MvPolynomial σ ℝ := hammingWeightPoly σ
  have hp_sos : IsHypercubeIdealSOS (d * kExp) (Polynomial.aeval w p) :=
    isHypercubeIdealSOS_aeval_hammingWeight_of_eval_nonneg hp_deg fun x hx ↦ (hp_pos x hx).le
  have ha_lt1 : a < 1 := ha_Ioo.2.trans ((div_lt_one (by linarith)).mpr hP1)
  have hquad_sos : IsHypercubeIdealSOS 1
      (Polynomial.aeval w ((Polynomial.X - Polynomial.C a) * (Polynomial.X - 1))) := by
    simpa only [map_one] using
      isHypercubeIdealSOS_roots_in_zero_one (σ := σ) ⟨ha_Ioo.1.le, ha_lt1.le⟩ ⟨zero_le_one, le_rfl⟩
  have hres_sos : IsHypercubeIdealSOS (d * kExp + 2)
      (Polynomial.aeval w (mkResidualPoly P s1)) := by
    rw [hs0_fac, map_mul]
    exact hp_sos.mul hquad_sos
  have hdecomp : w - 1 =
      Polynomial.aeval w (mkResidualPoly P s1) + mkConstraintPoly σ P * Polynomial.aeval w s1 := by
    have hlin :
        mkConstraintPoly σ P = Polynomial.aeval w (Polynomial.X - Polynomial.C (1 / P)) := by
      simp [w, mkConstraintPoly_def, algebraMap_eq]
    rw [hlin, mul_comm (Polynomial.aeval w _) _, ← map_mul, ← map_add, mkResidualPoly_def,
      sub_add_cancel, map_sub, Polynomial.aeval_X, map_one]
  have hs1_mv : IsBoundedDegreeSOS (d * kExp + 2) (Polynomial.aeval w s1) :=
    (aeval_hammingWeightPoly_isBoundedDegreeSOS hs1_sos).mono (by omega)
  have hcon_sos : IsConstrainedHypercubeSOS (mkConstraints σ P) (d * kExp + 2)
      (mkConstraintPoly σ P * Polynomial.aeval w s1) := by
    simpa only [Nat.zero_add] using
      (isConstrainedHypercubeSOS_of_mem 0 (mem_mkConstraints_iff.mpr rfl)).mul_isBoundedDegreeSOS
        hs1_mv
  have hcert : IsConstrainedHypercubeSOS (mkConstraints σ P) (d * kExp + 2)
      (hammingWeightPoly σ - 1) := by
    rw [show hammingWeightPoly σ - 1 = w - 1 from rfl, hdecomp]
    exact (isConstrainedHypercubeSOS_of_isHypercubeIdealSOS (mkConstraints σ P) hres_sos).add
      hcon_sos
  exact ⟨hcert, sosRank_le_of_isExactSoS ((isExactSoS_mk_iff hP1 _).mpr hcert)⟩

/-- **Min Knapsack Sum-of-Squares Rank Upper Bound**: there exists a universal constant `C > 0` such
that for every nonempty finite index type `σ` and every `2 ≤ P`,
`sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≤ C * √|σ| * log P`. -/
theorem mk_sosRank_le_bigO :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ] [Nonempty σ] {P : ℝ}, 2 ≤ P →
      (sosRank (mkConstraints σ P) (hammingWeightPoly σ) : ℝ) ≤
        C * Real.sqrt (Fintype.card σ) * Real.log P := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 34 / Real.log 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun σ _ _ {P} hP ↦ ?_⟩
  set n : ℕ := Fintype.card σ
  have hn : 1 ≤ n := Fintype.card_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hlogP_ge : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
  have hd_le : (mkBumpDeg n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
    rw [mkBumpDeg_def]
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * Real.sqrt (n : ℝ))
    linarith
  have hk_le : (mkBumpHalfExp P : ℝ) ≤ (8 / Real.log 2) * Real.log P := by
    rw [mkBumpHalfExp_def]
    push_cast
    have hlt := Nat.ceil_lt_add_one (div_nonneg (by linarith) hlog2_pos.le :
      0 ≤ 6 * Real.log P / Real.log 2)
    have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log P := by
      calc
        (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (2 / Real.log 2) * Real.log P :=
          mul_le_mul_of_nonneg_left hlogP_ge (by positivity)
    have hsum : 6 * Real.log P / Real.log 2 + (2 / Real.log 2) * Real.log P =
        (8 / Real.log 2) * Real.log P := by ring
    linarith
  have hprod_le : (mkBumpDeg n : ℝ) * (mkBumpHalfExp P : ℝ) ≤
      (32 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log P := by
    have hmul := mul_le_mul hd_le hk_le (Nat.cast_nonneg _) (by positivity)
    calc
      (mkBumpDeg n : ℝ) * (mkBumpHalfExp P : ℝ)
          ≤ (4 * Real.sqrt (n : ℝ)) * ((8 / Real.log 2) * Real.log P) := hmul
      _ = (32 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log P := by ring
  have htwo_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log P := by
    have hprod_ge : Real.log 2 ≤ Real.sqrt (n : ℝ) * Real.log P := by nlinarith
    calc
      (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (2 / Real.log 2) * (Real.sqrt (n : ℝ) * Real.log P) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = (2 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log P := by ring
  have hrank_le : (sosRank (mkConstraints σ P) (hammingWeightPoly σ) : ℝ) ≤
      (mkBumpDeg n : ℝ) * (mkBumpHalfExp P : ℝ) + 2 := by
    exact_mod_cast (mk_sosRank_le_explicit (σ := σ) hP).2
  have hC_eq : C * Real.sqrt (n : ℝ) * Real.log P =
      (32 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log P +
        (2 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log P := by
    dsimp [C]; ring
  linarith

end MainMinKnapsackRank

/-! ### 5. Source Erratum Refutation and Exact Small-Dimension Bounds -/

section ErratumAndWitnesses

/-- **Counterexample to an `Ω(√n log P)` Lower Bound on Min Knapsack SoS Rank**: there do not exist
`c > 0` and `N : ℕ` such that `c * √|σ| * log P ≤ sosRank (mkConstraints σ P) (hammingWeightPoly σ)`
holds for all nonempty finite `σ` with `N ≤ |σ|` and all `2 ≤ P`, because `sosRank ≤ |σ|` is bounded
independently of `P` as `P → ∞`. -/
theorem erratum_mk_sosRank_not_omega.{u} :
    ¬ ∃ c > 0, ∃ N : ℕ, ∀ (σ : Type u) [Fintype σ] [Nonempty σ] {P : ℝ},
      N ≤ Fintype.card σ → 2 ≤ P →
        c * Real.sqrt (Fintype.card σ) * Real.log P ≤
          (sosRank (mkConstraints σ P) (hammingWeightPoly σ) : ℝ) := by
  rintro ⟨c, hc_pos, N, hbound⟩
  let m : ℕ := max 1 N
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N)
  let hne_fin : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let hne_ulift : Nonempty (ULift.{u} (Fin m)) := ⟨ULift.up hne_fin.some⟩
  have hm_ge_N : N ≤ Fintype.card (ULift.{u} (Fin m)) := by
    rw [Fintype.card_ulift, Fintype.card_fin]
    exact le_max_right 1 N
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hden_pos : 0 < c * Real.sqrt (m : ℝ) := mul_pos hc_pos (Real.sqrt_pos.mpr hm_pos_r)
  let P : ℝ := max 2 (Real.exp (((m : ℝ) + 1) / (c * Real.sqrt (m : ℝ))))
  have hP2 : 2 ≤ P := le_max_left _ _
  have hP1 : 1 < P := by linarith
  have hlogP : ((m : ℝ) + 1) / (c * Real.sqrt (m : ℝ)) ≤ Real.log P := by
    have hexp_le : Real.exp (((m : ℝ) + 1) / (c * Real.sqrt (m : ℝ))) ≤ P := le_max_right _ _
    have hle := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hle
  have hlow := @hbound (ULift.{u} (Fin m)) inferInstance hne_ulift P hm_ge_N hP2
  rw [Fintype.card_ulift, Fintype.card_fin] at hlow
  have hhigh : (sosRank (mkConstraints (ULift.{u} (Fin m)) P)
      (hammingWeightPoly (ULift.{u} (Fin m))) : ℝ) ≤ (m : ℝ) := by
    have hle_card := @sosRank_mk_le_card (ULift.{u} (Fin m)) inferInstance hne_ulift P hP1
    simpa [Fintype.card_ulift, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle_card
  have hprod_ge : (m : ℝ) + 1 ≤ c * Real.sqrt (m : ℝ) * Real.log P := by
    have hmul := mul_le_mul_of_nonneg_left hlogP hden_pos.le
    rwa [mul_div_cancel₀ _ hden_pos.ne'] at hmul
  linarith

/-- Over any nonempty finite index type `σ` with `1 < P`, the Min Knapsack SoS rank is at least `1`
(degree `0` cannot certify `hammingWeightPoly σ - 1`). -/
theorem mk_sosRank_pos {σ : Type*} [Fintype σ] [Nonempty σ] {P : ℝ} (hP : 1 < P) :
    1 ≤ sosRank (mkConstraints σ P) (hammingWeightPoly σ) := by
  classical
  have hex_card : ∃ d : ℕ, IsExactSoS (mkConstraints σ P) d (hammingWeightPoly σ) :=
    ⟨Fintype.card σ, isExactSoS_card_of_totalDegree_le_two
      (nonempty_hypercubeFeasibleSet_mkConstraints hP)
      (fun g hg ↦ by
        rw [mem_mkConstraints_iff.mp hg]
        exact (totalDegree_mkConstraintPoly_le σ P).trans (by omega))
      ((totalDegree_hammingWeightPoly_le σ).trans (by omega))⟩
  have hnot0 : ¬ IsExactSoS (mkConstraints σ P) 0 (hammingWeightPoly σ) := by
    rw [isExactSoS_mk_iff hP 0]
    intro hcert
    obtain ⟨s₀, s, r, hs₀, hs_deg, -, heq⟩ := isConstrainedHypercubeSOS_iff.mp hcert
    let s₁ : MvPolynomial σ ℝ := s (mkConstraintPoly σ P)
    have hs₁_deg0 : s₁.totalDegree ≤ 0 := by
      simpa using (hs_deg _ (mem_mkConstraints_iff.mpr rfl)).totalDegree_le
    have hs₁_C : s₁ = C (s₁.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero hs₁_deg0)
    have hideal : ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x →
        eval x (∑ i : σ, r i * (X i ^ 2 - X i)) = 0 := fun x hx ↦ by
      rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hx.sq_eq i]
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    let x₁ : σ → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hx₁_bin : UnitCommitment.IsBinaryVec x₁ :=
      (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
        dsimp [x₁]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hx₁_sum : ∑ i : σ, x₁ i = 1 := by simp [x₁]
    have hev0 := congrArg (eval (0 : σ → ℝ)) heq
    have hev1 := congrArg (eval x₁) heq
    rw [mkConstraints_def, Finset.sum_singleton, map_sub, eval_hammingWeightPoly, map_one,
      map_add, map_add, map_mul, eval_mkConstraintPoly, hideal _ UnitCommitment.isBinaryVec_zero,
      add_zero] at hev0
    rw [mkConstraints_def, Finset.sum_singleton, map_sub, eval_hammingWeightPoly, map_one,
      map_add, map_add, map_mul, eval_mkConstraintPoly, hideal _ hx₁_bin, add_zero, hx₁_sum]
      at hev1
    change (∑ i : σ, (0 : σ → ℝ) i) - 1 =
      eval 0 s₀ + eval 0 s₁ * ((∑ i : σ, (0 : σ → ℝ) i) - 1 / P) at hev0
    change (1 : ℝ) - 1 = eval x₁ s₀ + eval x₁ s₁ * (1 - 1 / P) at hev1
    rw [hs₁_C, eval_C] at hev0 hev1
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_sub, sub_self] at hev0 hev1
    have hP_pos : 0 < P := zero_lt_one.trans hP
    have hsub_pos : 0 < 1 - 1 / P := sub_pos.mpr ((div_lt_one hP_pos).mpr hP)
    have hc_le0 : s₁.coeff 0 ≤ 0 :=
      nonpos_of_mul_nonpos_left (by linarith [hs₀.eval_nonneg x₁]) hsub_pos
    have hc_pos : 0 < s₁.coeff 0 * (1 / P) := by linarith [hs₀.eval_nonneg (0 : σ → ℝ)]
    have hc_gt0 : 0 < s₁.coeff 0 := pos_of_mul_pos_left hc_pos (div_pos zero_lt_one hP_pos).le
    linarith
  have hne0 : sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≠ 0 := fun h0 ↦
    hnot0 (h0 ▸ isExactSoS_sosRank hex_card)
  omega

private lemma eval_corners_sum_of_totalDegree_le_one {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ 1) :
    eval ![(0 : ℝ), 0] p + eval ![(1 : ℝ), 1] p =
      eval ![(1 : ℝ), 0] p + eval ![(0 : ℝ), 1] p := by
  classical
  have hm_sum : ∀ m ∈ p.support,
      eval ![(0 : ℝ), 0] (monomial m (p.coeff m)) + eval ![(1 : ℝ), 1] (monomial m (p.coeff m)) =
        eval ![(1 : ℝ), 0] (monomial m (p.coeff m)) +
          eval ![(0 : ℝ), 1] (monomial m (p.coeff m)) := by
    intro m hm
    have hdeg : ∑ i : Fin 2, m i ≤ 1 := by
      have hle : (m.sum fun _ e ↦ e) ≤ p.totalDegree := le_totalDegree hm
      rw [Finsupp.sum_fintype m _ (fun _ ↦ rfl)] at hle
      exact hle.trans hp
    rw [Fin.sum_univ_two] at hdeg
    simp only [eval_monomial]
    simp_rw [Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases (by omega : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      · rw [h0, h1]; ring
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hm_sum

/-- **Cook–Dash–Laurent Exact `Fin 2` SoS Rank**: for `n = 2` and `P = 2`,
`sosRank (mkConstraints (Fin 2) 2) (hammingWeightPoly (Fin 2)) = 2`. -/
theorem mk_sosRank_fin_two_eq :
    sosRank (mkConstraints (Fin 2) 2) (hammingWeightPoly (Fin 2)) = 2 := by
  have hP : (1 : ℝ) < 2 := by norm_num
  have hle2 : sosRank (mkConstraints (Fin 2) 2) (hammingWeightPoly (Fin 2)) ≤ 2 := by
    simpa [Fintype.card_fin] using sosRank_mk_le_card (σ := Fin 2) hP
  have hex : ∃ d : ℕ, IsExactSoS (mkConstraints (Fin 2) 2) d (hammingWeightPoly (Fin 2)) :=
    ⟨2, isExactSoS_card_of_totalDegree_le_two
      (nonempty_hypercubeFeasibleSet_mkConstraints hP)
      (fun g hg ↦ by
        rw [mem_mkConstraints_iff.mp hg]
        exact (totalDegree_mkConstraintPoly_le (Fin 2) 2).trans (by omega))
      ((totalDegree_hammingWeightPoly_le (Fin 2)).trans (by omega))⟩
  have hnot1 : ¬ IsExactSoS (mkConstraints (Fin 2) 2) 1 (hammingWeightPoly (Fin 2)) := by
    rw [isExactSoS_mk_iff hP 1]
    intro hcert
    obtain ⟨s₀, s, r, hs₀, hs_deg, -, heq⟩ := isConstrainedHypercubeSOS_iff.mp hcert
    set s₁ : MvPolynomial (Fin 2) ℝ := s (mkConstraintPoly (Fin 2) 2)
    obtain ⟨k, f, hf_deg, hs₁_eq⟩ :=
      isBoundedDegreeSOS_iff.mp (hs_deg _ (mem_mkConstraints_iff.mpr rfl))
    change s₁ = ∑ j, f j ^ 2 at hs₁_eq
    have hideal : ∀ x : Fin 2 → ℝ, UnitCommitment.IsBinaryVec x →
        eval x (∑ i : Fin 2, r i * (X i ^ 2 - X i)) = 0 := fun x hx ↦ by
      rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hx.sq_eq i]
    let v00 : Fin 2 → ℝ := ![(0 : ℝ), 0]
    let v10 : Fin 2 → ℝ := ![(1 : ℝ), 0]
    let v01 : Fin 2 → ℝ := ![(0 : ℝ), 1]
    let v11 : Fin 2 → ℝ := ![(1 : ℝ), 1]
    have hb00 : UnitCommitment.IsBinaryVec v00 :=
      (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp [v00]
    have hb10 : UnitCommitment.IsBinaryVec v10 :=
      (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp [v10]
    have hb01 : UnitCommitment.IsBinaryVec v01 :=
      (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp [v01]
    have hb11 : UnitCommitment.IsBinaryVec v11 :=
      (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp [v11]
    have hev : ∀ x : Fin 2 → ℝ, UnitCommitment.IsBinaryVec x →
        (∑ i : Fin 2, x i) - 1 = eval x s₀ + eval x s₁ * ((∑ i : Fin 2, x i) - 1 / 2) := by
      intro x hx
      have h := congrArg (eval x) heq
      rw [mkConstraints_def, Finset.sum_singleton, map_sub, eval_hammingWeightPoly, map_one,
        map_add, map_add, map_mul, eval_mkConstraintPoly, hideal x hx, add_zero] at h
      exact h
    have hs₁_eval_nn : ∀ x : Fin 2 → ℝ, 0 ≤ eval x s₁ := fun x ↦ by
      rw [hs₁_eq, map_sum]
      exact Finset.sum_nonneg fun j _ ↦ by rw [map_pow]; exact sq_nonneg _
    have hs₁_10 : eval v10 s₁ = 0 := by
      have h := hev v10 hb10
      simp only [v10, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
        sub_self] at h
      linarith [hs₀.eval_nonneg v10, hs₁_eval_nn v10]
    have hs₁_01 : eval v01 s₁ = 0 := by
      have h := hev v01 hb01
      simp only [v01, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
        sub_self] at h
      linarith [hs₀.eval_nonneg v01, hs₁_eval_nn v01]
    have hf_10 : ∀ j : Fin k, eval v10 (f j) = 0 := fun j ↦ by
      rw [hs₁_eq, map_sum] at hs₁_10
      have hsq0 : eval v10 (f j ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by rw [map_pow]; exact sq_nonneg _).mp hs₁_10
          j (Finset.mem_univ j)
      rw [map_pow] at hsq0
      exact sq_eq_zero_iff.mp hsq0
    have hf_01 : ∀ j : Fin k, eval v01 (f j) = 0 := fun j ↦ by
      rw [hs₁_eq, map_sum] at hs₁_01
      have hsq0 : eval v01 (f j ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by rw [map_pow]; exact sq_nonneg _).mp hs₁_01
          j (Finset.mem_univ j)
      rw [map_pow] at hsq0
      exact sq_eq_zero_iff.mp hsq0
    have hs₁_eq_corners : eval v11 s₁ = eval v00 s₁ := by
      rw [hs₁_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum := eval_corners_sum_of_totalDegree_le_one (hf_deg j)
      change eval v00 (f j) + eval v11 (f j) = eval v10 (f j) + eval v01 (f j) at hsum
      rw [hf_10 j, hf_01 j, add_zero] at hsum
      rw [map_pow, map_pow, show eval v11 (f j) = -eval v00 (f j) by linarith]
      ring
    have h00 := hev v00 hb00
    have h11 := hev v11 hb11
    simp only [v00, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h00
    simp only [v11, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    have hge2 : 2 ≤ eval v00 s₁ := by linarith [hs₀.eval_nonneg v00]
    have hle_two_thirds : eval v11 s₁ ≤ 2 / 3 := by linarith [hs₀.eval_nonneg v11]
    linarith
  have hgt1 : 1 < sosRank (mkConstraints (Fin 2) 2) (hammingWeightPoly (Fin 2)) := by
    by_contra hle1
    have hle1' : sosRank (mkConstraints (Fin 2) 2) (hammingWeightPoly (Fin 2)) ≤ 1 :=
      not_lt.mp hle1
    exact hnot1 ((isExactSoS_sosRank hex).mono hle1')
  omega

end ErratumAndWitnesses

end Papers.arxiv_2107_04100
