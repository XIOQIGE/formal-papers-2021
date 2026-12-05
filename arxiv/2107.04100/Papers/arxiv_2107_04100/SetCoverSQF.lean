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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_04100.ChebyshevRootBump
public import Papers.arxiv_2107_04100.Preliminaries

import PaperLib.Optimization.Qubo.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Papers.arxiv_2107_04100.SQFCertificate

/-!
# Set Cover Sum-of-Squares Rank Upper Bound via SQF Certification

Formalization of Section 5 ("SoS rank upper bound for the SC problem via SQF certification") and
`` of Adam Kurpisz, Aaron Potechin, and Elias Samuel Wirth, *SoS
certification for symmetric quadratic functions and its connection to constrained Boolean hypercube
optimization* (`arxiv-2107.04100`):

1. **Necessary symmetric multiplier inequality (`sc_exists_symmetric_multiplier`,
   `sc_necessary_values_of_symmetric_multiplier`)**: via permutation symmetrization over
   `Equiv.Perm σ`, any Set Cover certificate `IsConstrainedHypercubeSOS (scConstraints σ) d` for
   `hammingWeightPoly σ - 2` (`|σ| ≥ 2`) induces a univariate polynomial `sTilde : ℝ[X]`
   nonnegative on `{0, …, |σ|}` satisfying
   `sTilde(|x|) * ((|σ| - 1) |x| - |σ|) ≤ |x| - 2` for all `x ∈ {0, 1}^σ`.
2. **Shifted Chebyshev smallest-root multiplier (`scSQFBumpDeg`, `scSQFBumpExp`, `scSQFBumpS`)**:
   with `d = ⌊3 √n⌋₊`, `α = 1 / (18 n)`, and `m = 2 ⌈log₂(√(18 n))⌉₊`, the shifted bump polynomial
   `scSQFBumpS n` is a univariate sum of squares of half-degree `O(√n log n)` satisfying
   `scSQFBumpS n ≥ 1` on `[0, 1]`, negative and strictly increasing quotient by `x - 2` on
   `[1, 2)`, slope bound `≤ (x - 2) / (2 n)` on `[2, 3]`, and tail bound `≤ 1 / (2 n)` on `[3, n]`.
3. **Residual polynomial, source-erratum counterexample, and repaired factorization
   (`scSQFResidualS0`, `erratum_sc_unrepaired_corollary_params`,
   `scSQFResidualS0_pos_and_factorization`)**: refutes the stale parameters `α = 1 / n`,
   `m = 2 ⌈log₂ n⌉` printed in the Section 5 corollary statement at `n = 4`, and proves for the
   Lemma's parameters (`α = 1 / (18 n)`, `m = 2 ⌈log₂(√(18 n))⌉`, `n ≥ 3`) that
   `scSQFResidualS0 n` is strictly positive on `[0, 1) ∪ (2, n]`, has exact zero set `{a, 2}` in
   `[1, 2]` with a unique `a ∈ [1, n / (n - 1)]`, and factors as `p * ((X - a) * (X - 2))` with
   `p > 0` on `[0, n]`.
4. **Main Set Cover sum-of-squares rank bound (`isHypercubeIdealSOS_scSQFResidualS0`,
   `isConstrainedHypercubeSOS_sc_of_card_ge_three`, `sc_sosRank_le_bigO`)**: combines Markov–Lukács
   lifting of `p` with the `k = 2` closer-roots SQF certificate to prove
   `sosRank (scConstraints σ) (hammingWeightPoly σ) ≤ C * √|σ| * log |σ|` for all `|σ| ≥ 2`.

## Main declarations

- **Symmetric multiplier reduction**: `Papers.arxiv_2107_04100.sc_exists_symmetric_multiplier`,
  `Papers.arxiv_2107_04100.sc_necessary_values_of_symmetric_multiplier`.
- **Candidate multiplier `scSQFBumpS`**: `Papers.arxiv_2107_04100.scSQFBumpDeg`,
  `Papers.arxiv_2107_04100.scSQFBumpExp`, `Papers.arxiv_2107_04100.scSQFBumpS`,
  `Papers.arxiv_2107_04100.isUniBoundedSOS_scSQFBumpS`,
  `Papers.arxiv_2107_04100.scSQFBumpS_halfDeg_le`,
  `Papers.arxiv_2107_04100.one_le_eval_scSQFBumpS`,
  `Papers.arxiv_2107_04100.one_lt_eval_scSQFBumpS`,
  `Papers.arxiv_2107_04100.scSQFBumpS_div_sub_two_neg_and_strictMonoOn`,
  `Papers.arxiv_2107_04100.eval_scSQFBumpS_le_on_Icc_two_three`,
  `Papers.arxiv_2107_04100.eval_scSQFBumpS_le_on_Icc_three_nat`,
  `Papers.arxiv_2107_04100.scSQFBumpS_properties`.
- **Residual polynomial, erratum witness, and factorization**:
  `Papers.arxiv_2107_04100.scSQFResidualS0`,
  `Papers.arxiv_2107_04100.erratum_sc_unrepaired_corollary_params`,
  `Papers.arxiv_2107_04100.scSQFResidualS0_pos_and_factorization`.
- **Set Cover SoS certificate and rank upper bound**:
  `Papers.arxiv_2107_04100.isHypercubeIdealSOS_scSQFResidualS0`,
  `Papers.arxiv_2107_04100.isConstrainedHypercubeSOS_sc_of_card_ge_three`,
  `Papers.arxiv_2107_04100.sc_sosRank_le_bigO`,
  `Papers.arxiv_2107_04100.exists_isConstrainedHypercubeSOS_sc_fin_four`,
  `Papers.arxiv_2107_04100.not_isConstrainedHypercubeSOS_sc_sub_three_fin_four`.

## Source correspondence

Corresponds to `arxiv.tex`:
- `` (lines 285–287, 974): `sc_sosRank_le_bigO`,
  `isConstrainedHypercubeSOS_sc_of_card_ge_three`.
- ``, `\eqref{ineq:SCCertificate}` (lines 904–918):
  `sc_exists_symmetric_multiplier`, `sc_necessary_values_of_symmetric_multiplier`.
- Candidate multiplier lemma in Section 5 (lines 926–947):
  `scSQFBumpDeg`, `scSQFBumpExp`, `scSQFBumpS`, `isUniBoundedSOS_scSQFBumpS`,
  `scSQFBumpS_properties`.
- Residual positivity & root-count corollary in Section 5 (lines 948–963):
  `scSQFResidualS0`, `erratum_sc_unrepaired_corollary_params`,
  `scSQFResidualS0_pos_and_factorization`.
- Residual SoS corollary in Section 5 (lines 964–973):
  `isHypercubeIdealSOS_scSQFResidualS0`.

## Formalization Notes

1. **Stale parameters `α = 1 / n`, `m = 2 ⌈log₂(n)⌉` in the Section 5 residual corollary statement
   (`arxiv.tex`, lines 948–950)**:
   - *Issue*: While the preceding Lemma (line 927) defines
     `\tilde{s}(x) = \tilde{s}_{\alpha,d,m}(x-1)` with `\alpha = 1 / (18 n)` and
     `m = 2 \lceil \log_2(\sqrt{18 n}) \rceil`, and the Corollary's own proof (lines 955–962)
     invokes the bounds `\tilde{s}(x) \le (x - 2) / (2 n)` on `[2, 3]` and
     `\tilde{s}(x) \le 1 / (2 n)` on `[3, n]` from that Lemma, the printed Corollary header on line
     949 accidentally states `\alpha = 1 / n` and `m = 2 \lceil \log_2(n) \rceil`. With
     `\alpha = 1 / n`, `\tilde{s}` reaches amplitude `1 / n` rather than `1 / (18 n)` on `(2, n]`,
     allowing `\tilde{s}_0(x) = x - 2 - \tilde{s}(x)((n - 1)x - n)` to become negative on `(2, n]`.
   - *Counterexample*: `Papers.arxiv_2107_04100.erratum_sc_unrepaired_corollary_params` proves
     that at `n = 4`
     (where `d = 3 \sqrt{4} = 6` and `m = 2 \lceil \log_2 4 \rceil = 4` are exact integers and
     `\alpha = 1 / 4`), at `x = 2 + 4 (\cos(\pi / 12) - \cos(\pi / 6)) \in (2, 4)` one has
     `sBad.eval x = 1 / 4` and `s0Bad.eval x = (x - 4) / 4 < 0`.
   - *Repair*: `Papers.arxiv_2107_04100.scSQFResidualS0_pos_and_factorization` uses `scSQFBumpS
     n` (with the
     Lemma's parameters `\alpha = 1 / (18 n)` and `m = 2 \lceil \log_2(\sqrt{18 n}) \rceil`) for
     `3 ≤ n` (at `n = 2`, Set Cover already has SoS rank `0` by `sosRank_scConstraints_fin_two`,
     whereas on `[0, 1)` the proof's lower bound `(n - 2)(1 - x) > 0` requires `n ≥ 3`).
2. **Minor typographical `3` in line 918 (`\tilde{s}(x) \le (x - 2) / (3(n - 1)x - n)`)**:
   Dividing `\eqref{ineq:SCCertificate}` by `(n - 1)x - n > 0` for `x \in \{3, \dots, n\}` gives the
   true necessary upper bound `(x - 2) / ((n - 1)x - n)`, formalized in
   `Papers.arxiv_2107_04100.sc_necessary_values_of_symmetric_multiplier`.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares Polynomial.Chebyshev PaperLib
open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### 1. Necessary Symmetric Multiplier Condition for Set Cover -/

section SymmetricMultiplier

private noncomputable def scNatLagrangeBasis (n k : ℕ) : ℝ[X] :=
  ∏ m ∈ (Finset.range (n + 1)).erase k,
    Polynomial.C (((k : ℝ) - (m : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (m : ℝ))

private lemma eval_scNatLagrangeBasis {n k j : ℕ} (hj : j ∈ Finset.range (n + 1)) :
    (scNatLagrangeBasis n k).eval (j : ℝ) = if j = k then 1 else 0 := by
  rw [scNatLagrangeBasis, Polynomial.eval_prod]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmk : (j : ℝ) - (m : ℝ) ≠ 0 := by
      have hne : m ≠ j := (Finset.mem_erase.mp hm).1
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm)
    simp [Polynomial.eval_mul, Polynomial.eval_sub, inv_mul_cancel₀ hmk]
  · simp only [hjk, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, hj⟩) (by simp)

private lemma eval_sum_scNatLagrangeBasis {n j : ℕ} (v : ℕ → ℝ)
    (hj : j ∈ Finset.range (n + 1)) :
    (∑ k ∈ Finset.range (n + 1), Polynomial.C (v k) * scNatLagrangeBasis n k).eval (j : ℝ) =
      v j := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (Polynomial.evalRingHom (j : ℝ)) (Polynomial.C (v k) * scNatLagrangeBasis n k)
        = ∑ k ∈ Finset.range (n + 1), if k = j then v j else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            eval_scNatLagrangeBasis hj]
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, Ne.symm hkj]
    _ = v j := by simp [hj]

/-- If `2 ≤ |σ|` and `hammingWeightPoly σ - 2` admits a degree-`d` Set Cover sum-of-squares
certificate in `IsConstrainedHypercubeSOS (scConstraints σ) d`, then there exists a univariate
polynomial `sTilde : ℝ[X]` such that for every binary vector `x ∈ {0, 1}^σ`,
`0 ≤ sTilde.eval (∑ i, x i)` and
`sTilde.eval (∑ i, x i) * (((|σ| - 1) * ∑ i, x i) - |σ|) ≤ (∑ i, x i) - 2`. -/
theorem sc_exists_symmetric_multiplier {σ : Type*} [Fintype σ] (hcard : 2 ≤ Fintype.card σ)
    {d : ℕ} (hcert : IsConstrainedHypercubeSOS (scConstraints σ) d (hammingWeightPoly σ - 2)) :
    ∃ sTilde : ℝ[X], ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x →
      0 ≤ sTilde.eval (∑ i : σ, x i) ∧
        sTilde.eval (∑ i : σ, x i) *
          (((Fintype.card σ : ℝ) - 1) * (∑ i : σ, x i) - Fintype.card σ) ≤
            (∑ i : σ, x i) - 2 := by
  set n : ℕ := Fintype.card σ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_inv : ∀ π : Equiv.Perm σ,
      MvPolynomial.rename π (hammingWeightPoly σ - 2) = hammingWeightPoly σ - 2 := fun π ↦ by
    rw [map_sub, rename_hammingWeightPoly π, map_ofNat]
  obtain ⟨s₀, s, r, hs₀, hs, -, -, hs_eq, -, -, heq⟩ :=
    hcert.symmetrize_of_perm_invariant (perm_invariant_scConstraints σ) hf_inv
  let P₁ : MvPolynomial σ ℝ := ∑ j : σ, X j * s (scConstraintPoly σ j)
  let P₀ : MvPolynomial σ ℝ := ∑ j : σ, (1 - X j) * s (scConstraintPoly σ j)
  have hP₁_inv : ∀ π : Equiv.Perm σ, MvPolynomial.rename π P₁ = P₁ := fun π ↦ by
    dsimp [P₁]; rw [map_sum]
    simp_rw [map_mul, rename_X, ← hs_eq π, rename_scConstraintPoly]
    exact Equiv.sum_comp π fun j : σ ↦ X j * s (scConstraintPoly σ j)
  have hP₀_inv : ∀ π : Equiv.Perm σ, MvPolynomial.rename π P₀ = P₀ := fun π ↦ by
    dsimp [P₀]; rw [map_sum]
    simp_rw [map_mul, map_sub, map_one, rename_X, ← hs_eq π, rename_scConstraintPoly]
    exact Equiv.sum_comp π fun j : σ ↦ (1 - X j) * s (scConstraintPoly σ j)
  obtain ⟨p₁, hp₁⟩ := isHypercubeSymmetric_of_forall_rename_eq hP₁_inv
  obtain ⟨p₀, hp₀⟩ := isHypercubeSymmetric_of_forall_rename_eq hP₀_inv
  let v : ℕ → ℝ := fun k ↦
    if k = 0 then p₀.eval 0 / (n : ℝ)
    else if k = 1 then p₁.eval 1
    else if k = 2 then 0
    else if k < n then min (p₁.eval (k : ℝ) / (k : ℝ)) (p₀.eval (k : ℝ) / ((n : ℝ) - (k : ℝ)))
    else p₁.eval (n : ℝ) / (n : ℝ)
  let sTilde : ℝ[X] :=
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (v k) * scNatLagrangeBasis n k
  refine ⟨sTilde, fun x hx ↦ ?_⟩
  classical
  let k : ℕ := (Finset.univ.filter (fun i : σ ↦ x i = 1)).card
  have hk_le : k ≤ n := (Finset.card_filter_le _ _).trans (by simp [n])
  have hsum_x : ∑ i : σ, x i = (k : ℝ) := by
    have hite : ∑ i : σ, x i = ∑ i : σ, if x i = 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1 <;> simp [*]
    rw [hite, Finset.sum_boole]
  have hs_nn : ∀ j : σ, 0 ≤ eval x (s (scConstraintPoly σ j)) := fun j ↦
    (hs _ (mem_scConstraints_iff.mpr ⟨j, rfl⟩)).eval_nonneg x
  have hp₁_nn : 0 ≤ p₁.eval (k : ℝ) := by
    rw [← hsum_x, ← hp₁ x hx]
    dsimp [P₁]; rw [map_sum]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [map_mul, eval_X]; exact mul_nonneg (hx.nonneg j) (hs_nn j)
  have hp₀_nn : 0 ≤ p₀.eval (k : ℝ) := by
    rw [← hsum_x, ← hp₀ x hx]
    dsimp [P₀]; rw [map_sum]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [map_mul, map_sub, map_one, eval_X]
      exact mul_nonneg (sub_nonneg.mpr (hx.le_one j)) (hs_nn j)
  have hsum_sc : eval x (∑ g ∈ scConstraints σ, s g * g) =
      ((k : ℝ) - 2) * p₁.eval (k : ℝ) + ((k : ℝ) - 1) * p₀.eval (k : ℝ) := by
    rw [← hsum_x, ← hp₁ x hx, ← hp₀ x hx, map_sum, sum_scConstraints]
    dsimp [P₁, P₀]
    rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, eval_scConstraintPoly, map_mul, eval_X, map_mul, map_sub, map_one, eval_X]
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx j with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  have hideal : eval x (∑ i : σ, r i * (X i ^ 2 - X i)) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hx.sq_eq i]
  have hmain_ineq :
      ((k : ℝ) - 2) * p₁.eval (k : ℝ) + ((k : ℝ) - 1) * p₀.eval (k : ℝ) ≤ (k : ℝ) - 2 := by
    have hev := congrArg (eval x) heq
    rw [map_sub, eval_hammingWeightPoly, map_ofNat, map_add, map_add, hsum_sc, hideal, add_zero,
      hsum_x] at hev
    linarith [hs₀.eval_nonneg x]
  have hsTilde_eq : sTilde.eval (∑ i : σ, x i) = v k := by
    rw [hsum_x]
    exact eval_sum_scNatLagrangeBasis v (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
  rw [hsTilde_eq, hsum_x]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ (3 ≤ k ∧ k < n) ∨ (3 ≤ k ∧ k = n)) with
      hk0 | hk1 | hk2 | ⟨hk3, hkn⟩ | ⟨hk3, hkn⟩
  · have hx0 : ∀ j : σ, x j = 0 := fun j ↦ by
      have hemp : Finset.univ.filter (fun i : σ ↦ x i = 1) = ∅ := Finset.card_eq_zero.mp hk0
      have hnot : j ∉ Finset.univ.filter (fun i : σ ↦ x i = 1) := by simp [hemp]
      exact ((UnitCommitment.isBinaryVec_iff x).mp hx j).resolve_right (by simpa using hnot)
    have hp₁_zero : p₁.eval 0 = 0 := by
      have h0 : ∑ i : σ, x i = 0 := by simp [hx0]
      have hP₁0 : eval x P₁ = 0 := by
        dsimp [P₁]; rw [map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hx0 j]
      have hev := hp₁ x hx
      rw [h0, hP₁0] at hev
      exact hev.symm
    rw [hk0] at hp₀_nn hmain_ineq ⊢
    simp only [v, ↓reduceIte, Nat.cast_zero] at hp₀_nn hmain_ineq ⊢
    refine ⟨div_nonneg hp₀_nn hn_pos.le, ?_⟩
    have hcancel : p₀.eval 0 / (n : ℝ) * (((n : ℝ) - 1) * 0 - (n : ℝ)) = -p₀.eval 0 := by
      field_simp [hn_pos.ne']; ring
    rw [hcancel]
    linarith
  · rw [hk1] at hp₁_nn hmain_ineq ⊢
    simp only [v, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one] at hp₁_nn hmain_ineq ⊢
    exact ⟨hp₁_nn, by linarith⟩
  · rw [hk2]
    simp only [v, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, Nat.cast_ofNat]
    exact ⟨le_rfl, by ring_nf; exact le_rfl⟩
  · have hk_ne0 : k ≠ 0 := by omega
    have hk_ne1 : k ≠ 1 := by omega
    have hk_ne2 : k ≠ 2 := by omega
    simp only [v, hk_ne0, hk_ne1, hk_ne2, hkn, ↓reduceIte]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hkn)
    have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    set mVal : ℝ := min (p₁.eval (k : ℝ) / (k : ℝ)) (p₀.eval (k : ℝ) / ((n : ℝ) - (k : ℝ)))
    refine ⟨le_min (div_nonneg hp₁_nn hk_pos.le) (div_nonneg hp₀_nn hnk_pos.le), ?_⟩
    have hsplit : ((n : ℝ) - 1) * (k : ℝ) - (n : ℝ) =
        (k : ℝ) * ((k : ℝ) - 2) + ((n : ℝ) - (k : ℝ)) * ((k : ℝ) - 1) := by ring
    have h1 : mVal * ((k : ℝ) * ((k : ℝ) - 2)) ≤ ((k : ℝ) - 2) * p₁.eval (k : ℝ) := by
      calc
        mVal * ((k : ℝ) * ((k : ℝ) - 2))
            ≤ (p₁.eval (k : ℝ) / (k : ℝ)) * ((k : ℝ) * ((k : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by nlinarith)
        _ = ((k : ℝ) - 2) * p₁.eval (k : ℝ) := by field_simp [hk_pos.ne']
    have h2 : mVal * (((n : ℝ) - (k : ℝ)) * ((k : ℝ) - 1)) ≤
        ((k : ℝ) - 1) * p₀.eval (k : ℝ) := by
      calc
        mVal * (((n : ℝ) - (k : ℝ)) * ((k : ℝ) - 1))
            ≤ (p₀.eval (k : ℝ) / ((n : ℝ) - (k : ℝ))) *
                (((n : ℝ) - (k : ℝ)) * ((k : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by nlinarith)
        _ = ((k : ℝ) - 1) * p₀.eval (k : ℝ) := by field_simp [hnk_pos.ne']
    rw [hsplit, mul_add]
    linarith
  · have hk_ne0 : n ≠ 0 := by omega
    have hk_ne1 : n ≠ 1 := by omega
    have hk_ne2 : n ≠ 2 := by omega
    have hk3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hkn ▸ hk3)
    rw [hkn] at hp₁_nn hp₀_nn hmain_ineq ⊢
    simp only [v, hk_ne0, hk_ne1, hk_ne2, lt_irrefl, ↓reduceIte] at hp₁_nn hp₀_nn hmain_ineq ⊢
    refine ⟨div_nonneg hp₁_nn hn_pos.le, ?_⟩
    have hcancel : p₁.eval (n : ℝ) / (n : ℝ) * (((n : ℝ) - 1) * (n : ℝ) - (n : ℝ)) =
        ((n : ℝ) - 2) * p₁.eval (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hcancel]
    have hextra : 0 ≤ ((n : ℝ) - 1) * p₀.eval (n : ℝ) := mul_nonneg (by linarith) hp₀_nn
    linarith

/-- Necessary point-value conditions on any univariate polynomial `sTilde : ℝ[X]` satisfying the
symmetric Set Cover multiplier inequality across `{0, 1}^σ` for `3 ≤ |σ|`:
`2 / |σ| ≤ sTilde(0)`, `1 ≤ sTilde(1)`, `sTilde(2) = 0`, and
`sTilde(k) ≤ (k - 2) / ((|σ| - 1) * k - |σ|)` for all integers `3 ≤ k ≤ |σ|`. -/
theorem sc_necessary_values_of_symmetric_multiplier {σ : Type*} [Fintype σ]
    (hcard : 3 ≤ Fintype.card σ) {sTilde : ℝ[X]}
    (hs : ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x →
      0 ≤ sTilde.eval (∑ i : σ, x i) ∧
        sTilde.eval (∑ i : σ, x i) *
          (((Fintype.card σ : ℝ) - 1) * (∑ i : σ, x i) - Fintype.card σ) ≤
            (∑ i : σ, x i) - 2) :
    2 / (Fintype.card σ : ℝ) ≤ sTilde.eval 0 ∧
      1 ≤ sTilde.eval 1 ∧
      sTilde.eval 2 = 0 ∧
      ∀ k : ℕ, 3 ≤ k → k ≤ Fintype.card σ →
        sTilde.eval (k : ℝ) ≤
          ((k : ℝ) - 2) / (((Fintype.card σ : ℝ) - 1) * (k : ℝ) - Fintype.card σ) := by
  set n : ℕ := Fintype.card σ
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hw_vec : ∀ k : ℕ, k ≤ n → ∃ x : σ → ℝ, UnitCommitment.IsBinaryVec x ∧
      ∑ i : σ, x i = (k : ℝ) := fun k hk ↦ by
    let x : σ → ℝ := fun i ↦ if (Fintype.equivFin σ i).1 < k then 1 else 0
    refine ⟨x, (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
        dsimp [x]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl], ?_⟩
    have heq : ∑ i : σ, x i =
        ∑ j : Fin n, if j.1 < k then (1 : ℝ) else 0 :=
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
  obtain ⟨x₀, hx₀_bin, hx₀_sum⟩ := hw_vec 0 (Nat.zero_le n)
  obtain ⟨x₁, hx₁_bin, hx₁_sum⟩ := hw_vec 1 (by omega)
  obtain ⟨x₂, hx₂_bin, hx₂_sum⟩ := hw_vec 2 (by omega)
  have h0 := (hs x₀ hx₀_bin).2; rw [hx₀_sum, Nat.cast_zero] at h0
  have h1 := (hs x₁ hx₁_bin).2; rw [hx₁_sum, Nat.cast_one] at h1
  have h2_nn := (hs x₂ hx₂_bin).1; rw [hx₂_sum, Nat.cast_ofNat] at h2_nn
  have h2_le := (hs x₂ hx₂_bin).2; rw [hx₂_sum, Nat.cast_ofNat] at h2_le
  refine ⟨?_, ?_, ?_, fun k hk3 hkn ↦ ?_⟩
  · rw [div_le_iff₀ hn_pos]; linarith
  · linarith
  · nlinarith
  · obtain ⟨xk, hxk_bin, hxk_sum⟩ := hw_vec k hkn
    have hk_le := (hs xk hxk_bin).2
    rw [hxk_sum] at hk_le
    have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hden_pos : 0 < ((n : ℝ) - 1) * (k : ℝ) - (n : ℝ) := by nlinarith
    exact (le_div_iff₀ hden_pos).mpr hk_le

end SymmetricMultiplier

/-! ### 2. Shifted Chebyshev Smallest-Root Multiplier `scSQFBumpS` -/

section CandidateMultiplier

/-- Chebyshev degree parameter `⌊3 * √n⌋₊` for the Set Cover univariate multiplier. -/
noncomputable def scSQFBumpDeg (n : ℕ) : ℕ :=
  Nat.floor (3 * Real.sqrt n)

lemma scSQFBumpDeg_def (n : ℕ) :
    scSQFBumpDeg n = Nat.floor (3 * Real.sqrt n) :=
  rfl

@[simp, grind =]
lemma scSQFBumpDeg_zero : scSQFBumpDeg 0 = 0 := by
  simp [scSQFBumpDeg_def]

/-- Even exponent parameter `2 * ⌈log₂(√(18 * n))⌉₊` for the Set Cover univariate multiplier. -/
noncomputable def scSQFBumpExp (n : ℕ) : ℕ :=
  2 * Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ))))

lemma scSQFBumpExp_def (n : ℕ) :
    scSQFBumpExp n = 2 * Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))) :=
  rfl

@[simp, grind =]
lemma scSQFBumpExp_zero : scSQFBumpExp 0 = 0 := by
  simp [scSQFBumpExp_def]

/-- Shifted Chebyshev smallest-root bump polynomial
`(chebyshevBumpPoly (1 / (18 * n)) n (scSQFBumpDeg n) (scSQFBumpExp n)).comp (X - 1)` for Set
Cover certification. -/
noncomputable def scSQFBumpS (n : ℕ) : ℝ[X] :=
  (chebyshevBumpPoly (1 / (18 * (n : ℝ))) n (scSQFBumpDeg n) (scSQFBumpExp n)).comp
    (Polynomial.X - 1)

lemma scSQFBumpS_def (n : ℕ) :
    scSQFBumpS n =
      (chebyshevBumpPoly (1 / (18 * (n : ℝ))) n (scSQFBumpDeg n) (scSQFBumpExp n)).comp
        (Polynomial.X - 1) :=
  rfl

@[simp, grind =]
lemma eval_scSQFBumpS (n : ℕ) (x : ℝ) :
    (scSQFBumpS n).eval x =
      (chebyshevBumpPoly (1 / (18 * (n : ℝ))) n (scSQFBumpDeg n) (scSQFBumpExp n)).eval
        (x - 1) := by
  rw [scSQFBumpS_def, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]

private lemma scSQFBump_params_valid {n : ℕ} (hn : 1 ≤ n) :
    0 < (1 / (18 * (n : ℝ))) ∧
      1 ≤ scSQFBumpDeg n ∧
      Real.pi / 2 * Real.sqrt n < (scSQFBumpDeg n : ℝ) ∧
      2 ≤ scSQFBumpExp n ∧
      Even (scSQFBumpExp n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hd_gt : 2 * Real.sqrt n < (scSQFBumpDeg n : ℝ) := by
    have hfl := Nat.lt_floor_add_one (3 * Real.sqrt n)
    rw [← scSQFBumpDeg_def] at hfl
    linarith
  have hd1 : 1 ≤ scSQFBumpDeg n := by
    have : (2 : ℝ) < scSQFBumpDeg n := by linarith
    have : 0 < scSQFBumpDeg n := by exact_mod_cast (by linarith : (0 : ℝ) < scSQFBumpDeg n)
    omega
  have hpi_lt : Real.pi / 2 * Real.sqrt n < (scSQFBumpDeg n : ℝ) := by
    nlinarith [Real.pi_lt_four]
  have hm_ge2 : 2 ≤ scSQFBumpExp n := by
    rw [scSQFBumpExp_def]
    have hrad : (2 : ℝ) < Real.sqrt (18 * (n : ℝ)) := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hlog_pos : 0 < Real.logb 2 (Real.sqrt (18 * (n : ℝ))) := by
      have : Real.logb 2 2 < Real.logb 2 (Real.sqrt (18 * (n : ℝ))) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) hrad
      rwa [Real.logb_self_eq_one (by norm_num)] at this |> fun h ↦ zero_lt_one.trans h
    have hceil_pos : 1 ≤ Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))) :=
      Nat.ceil_pos.mpr hlog_pos
    omega
  exact ⟨by positivity, hd1, hpi_lt, hm_ge2, by rw [scSQFBumpExp_def]; exact even_two_mul _⟩

/-- For every `n : ℕ`, `scSQFBumpS n` is a univariate sum of squares of half-degree at most
`scSQFBumpDeg n * ⌈log₂(√(18 * n))⌉₊`. -/
theorem isUniBoundedSOS_scSQFBumpS (n : ℕ) :
    IsUniBoundedSOS (scSQFBumpDeg n * Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))))
      (scSQFBumpS n) := by
  have hbase := isUniBoundedSOS_chebyshevBumpPoly
    (α := 1 / (18 * (n : ℝ))) (by positivity) n (scSQFBumpDeg n)
    (m := scSQFBumpExp n) (by rw [scSQFBumpExp_def]; exact even_two_mul _)
  have hdiv : scSQFBumpExp n / 2 = Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))) := by
    rw [scSQFBumpExp_def, Nat.mul_div_cancel_left _ two_pos]
  rw [hdiv] at hbase
  refine isUniBoundedSOS_iff_eval_nonneg.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [scSQFBumpS_def]
    have hlin : (Polynomial.X - (1 : ℝ[X])).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ hlin).trans (by simpa using hbase.natDegree_le))
  · rw [eval_scSQFBumpS]
    exact hbase.eval_nonneg (x - 1)

/-- For `2 ≤ n`, the sum-of-squares half-degree of `scSQFBumpS n` is at most
`(12 / log 2) * √n * log n`. -/
theorem scSQFBumpS_halfDeg_le {n : ℕ} (hn : 2 ≤ n) :
    ((scSQFBumpDeg n * Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))) : ℕ) : ℝ) ≤
      (12 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_le : (scSQFBumpDeg n : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by
    rw [scSQFBumpDeg_def]
    exact Nat.floor_le (by positivity)
  have hsqrt_le_pow : Real.sqrt (18 * (n : ℝ)) ≤ (n : ℝ) ^ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h25 : (18 : ℝ) ≤ (n : ℝ) ^ 5 :=
      (by norm_num : (18 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ (by norm_num) hn_ge2 5)
    calc
      18 * (n : ℝ) ≤ (n : ℝ) ^ 5 * (n : ℝ) := mul_le_mul_of_nonneg_right h25 hn_pos.le
      _ = ((n : ℝ) ^ 3) ^ 2 := by ring
  have hlogb_le : Real.logb 2 (Real.sqrt (18 * (n : ℝ))) ≤ 3 * Real.logb 2 (n : ℝ) := by
    calc
      Real.logb 2 (Real.sqrt (18 * (n : ℝ)))
          ≤ Real.logb 2 ((n : ℝ) ^ (3 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hsqrt_le_pow
      _ = 3 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; push_cast; rfl
  have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_ge2
  have hceil_le : (Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))) : ℝ) ≤
      (4 / Real.log 2) * Real.log (n : ℝ) := by
    have hrad_ge1 : (1 : ℝ) ≤ Real.sqrt (18 * (n : ℝ)) := by
      rw [Real.one_le_sqrt]; linarith
    have hnn : 0 ≤ Real.logb 2 (Real.sqrt (18 * (n : ℝ))) :=
      Real.logb_nonneg (by norm_num) hrad_ge1
    have hlt := Nat.ceil_lt_add_one hnn
    have h4 : (Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))) : ℝ) ≤
        4 * Real.logb 2 (n : ℝ) := by linarith
    have h4' : 4 * Real.logb 2 (n : ℝ) = (4 / Real.log 2) * Real.log (n : ℝ) := by
      rw [← Real.log_div_log]
      ring
    linarith
  push_cast
  calc
    (scSQFBumpDeg n : ℝ) * (Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ)))) : ℝ)
        ≤ (3 * Real.sqrt (n : ℝ)) * ((4 / Real.log 2) * Real.log (n : ℝ)) :=
          mul_le_mul hd_le hceil_le (Nat.cast_nonneg _) (by positivity)
    _ = (12 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring

private lemma one_le_eval_one_scSQFBumpS {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (scSQFBumpS n).eval 1 := by
  obtain ⟨hα, _, hpi_lt, _, hme⟩ := scSQFBump_params_valid hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [eval_scSQFBumpS, sub_self]
  have h0_ge := chebyshevBumpPoly_eval_zero_ge hα.le hn hpi_lt hme
  have h8 := eight_le_one_add_sqrt_pow_floor hn (scSQFBumpDeg_def n)
  set B : ℝ := (1 / 4 : ℝ) *
    (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n (scSQFBumpDeg n)) / n)) ^ scSQFBumpDeg n
  have h2_le_B : (2 : ℝ) ≤ B := by dsimp [B]; linarith
  have h2m_le : (2 : ℝ) ^ scSQFBumpExp n ≤ B ^ scSQFBumpExp n :=
    pow_le_pow_left₀ (by norm_num) h2_le_B _
  set L : ℕ := Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ))))
  have hsqrt_le : Real.sqrt (18 * (n : ℝ)) ≤ (2 : ℝ) ^ L := by
    have hlog := Nat.le_ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ))))
    have hrpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (Real.sqrt_pos.mpr (by positivity))).mp hlog
    rwa [Real.rpow_natCast] at hrpow
  have h18n_le : 18 * (n : ℝ) ≤ (2 : ℝ) ^ scSQFBumpExp n := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm L 2, ← scSQFBumpExp_def] at hsq
    exact hsq
  have h1_le : 1 ≤ 1 / (18 * (n : ℝ)) * (2 : ℝ) ^ scSQFBumpExp n := by
    calc
      (1 : ℝ) = 1 / (18 * (n : ℝ)) * (18 * (n : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ 1 / (18 * (n : ℝ)) * (2 : ℝ) ^ scSQFBumpExp n :=
          mul_le_mul_of_nonneg_left h18n_le hα.le
  exact h1_le.trans ((mul_le_mul_of_nonneg_left h2m_le hα.le).trans h0_ge)

/-- For `1 ≤ n` and `x ∈ [0, 1]`, `1 ≤ (scSQFBumpS n).eval x`. -/
theorem one_le_eval_scSQFBumpS {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (scSQFBumpS n).eval x := by
  obtain ⟨hα, hd1, _, hm2, hme⟩ := scSQFBump_params_valid hn
  have h1 := one_le_eval_one_scSQFBumpS hn
  rw [eval_scSQFBumpS] at h1 ⊢
  rw [sub_self] at h1
  have hanti := (strictAntiOn_eval_chebyshevBumpPoly hα hn hd1 hm2 hme).antitoneOn
  exact h1.trans (hanti (Set.mem_Iic.mpr (by linarith [hx.2]))
    (Set.mem_Iic.mpr zero_le_one) (by linarith [hx.2]))

/-- For `1 ≤ n` and `x < 1`, `1 < (scSQFBumpS n).eval x`. -/
theorem one_lt_eval_scSQFBumpS {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x < 1) :
    1 < (scSQFBumpS n).eval x := by
  obtain ⟨hα, hd1, _, hm2, hme⟩ := scSQFBump_params_valid hn
  have h1 := one_le_eval_one_scSQFBumpS hn
  rw [eval_scSQFBumpS] at h1 ⊢
  rw [sub_self] at h1
  exact h1.trans_lt (strictAntiOn_eval_chebyshevBumpPoly hα hn hd1 hm2 hme
    (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr zero_le_one) (by linarith))

/-- For `1 ≤ n`, `(scSQFBumpS n).eval x / (x - 2)` is strictly negative and strictly increasing on
`[1, 2)`. -/
theorem scSQFBumpS_div_sub_two_neg_and_strictMonoOn {n : ℕ} (hn : 1 ≤ n) :
    (∀ x ∈ Set.Ico (1 : ℝ) 2, (scSQFBumpS n).eval x / (x - 2) < 0) ∧
      StrictMonoOn (fun x ↦ (scSQFBumpS n).eval x / (x - 2)) (Set.Ico (1 : ℝ) 2) := by
  obtain ⟨hα, hd1, _, hm2, hme⟩ := scSQFBump_params_valid hn
  let α : ℝ := 1 / (18 * (n : ℝ))
  have hquot_eq : ∀ x : ℝ, x < 2 →
      (scSQFBumpS n).eval x / (x - 2) =
        (chebyshevBumpQuotient α n (scSQFBumpDeg n) (scSQFBumpExp n)).eval (x - 1) :=
    fun x hx ↦ by
      have hy : x - 1 ≠ 1 := by linarith
      rw [eval_scSQFBumpS, show x - 2 = (x - 1) - 1 by ring,
        ← eval_chebyshevBumpQuotient_eq_div α hn hd1 (by omega) hy]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [hquot_eq x hx.2]
    exact eval_chebyshevBumpQuotient_neg hα hn hd1 hm2 hme (by linarith [hx.2])
  · dsimp only
    rw [hquot_eq x hx.2, hquot_eq y hy.2]
    exact strictMonoOn_eval_chebyshevBumpQuotient hα hn hd1 hm2 hme
      (Set.mem_Iio.mpr (by linarith [hx.2])) (Set.mem_Iio.mpr (by linarith [hy.2]))
      (by linarith)

/-- For `2 ≤ n` and `x ∈ [2, 3]`, `(scSQFBumpS n).eval x ≤ (x - 2) / (2 * n)`. -/
theorem eval_scSQFBumpS_le_on_Icc_two_three {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (2 : ℝ) 3) :
    (scSQFBumpS n).eval x ≤ (x - 2) / (2 * (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hα, hd1, _, hm2, _⟩ := scSQFBump_params_valid hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [eval_scSQFBumpS]
  have hy : x - 1 ∈ Set.Icc (1 : ℝ) n := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmin := chebyshevBumpPoly_le_min (m := scSQFBumpExp n) hα.le hn1 hd1 (by omega) hy
  have hd_sq : (scSQFBumpDeg n : ℝ) ^ 2 ≤ 9 * (n : ℝ) := by
    rw [scSQFBumpDeg_def]
    have hfl : (Nat.floor (3 * Real.sqrt n) : ℝ) ≤ 3 * Real.sqrt n :=
      Nat.floor_le (by positivity)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
    rwa [mul_pow, Real.sq_sqrt hn_pos.le, show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
  have hslope_le : 1 / (18 * (n : ℝ)) * (scSQFBumpDeg n : ℝ) ^ 2 / (n : ℝ) * ((x - 1) - 1) ≤
      (x - 2) / (2 * (n : ℝ)) := by
    have hx2_nn : 0 ≤ x - 2 := by linarith [hx.1]
    have hcoeff : 1 / (18 * (n : ℝ)) * (scSQFBumpDeg n : ℝ) ^ 2 / (n : ℝ) ≤
        1 / (2 * (n : ℝ)) := by
      calc
        1 / (18 * (n : ℝ)) * (scSQFBumpDeg n : ℝ) ^ 2 / (n : ℝ)
            ≤ 1 / (18 * (n : ℝ)) * (9 * (n : ℝ)) / (n : ℝ) := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd_sq (by positivity)) hn_pos.le
        _ = 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
    calc
      1 / (18 * (n : ℝ)) * (scSQFBumpDeg n : ℝ) ^ 2 / (n : ℝ) * ((x - 1) - 1)
          = (1 / (18 * (n : ℝ)) * (scSQFBumpDeg n : ℝ) ^ 2 / (n : ℝ)) * (x - 2) := by ring
      _ ≤ (1 / (2 * (n : ℝ))) * (x - 2) := mul_le_mul_of_nonneg_right hcoeff hx2_nn
      _ = (x - 2) / (2 * (n : ℝ)) := by ring
  exact hmin.trans ((min_le_left _ _).trans hslope_le)

/-- For `1 ≤ n` and `x ∈ [3, n]`, `(scSQFBumpS n).eval x ≤ 1 / (2 * n)`. -/
theorem eval_scSQFBumpS_le_on_Icc_three_nat {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (3 : ℝ) n) :
    (scSQFBumpS n).eval x ≤ 1 / (2 * (n : ℝ)) := by
  obtain ⟨hα, hd1, _, hm2, _⟩ := scSQFBump_params_valid hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [eval_scSQFBumpS]
  have hy : x - 1 ∈ Set.Icc (1 : ℝ) n := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmin := chebyshevBumpPoly_le_min (m := scSQFBumpExp n) hα.le hn hd1 (by omega) hy
  have h18_le_2 : 1 / (18 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hmin.trans ((min_le_right _ _).trans h18_le_2)

/-- Combined four-part specification of `scSQFBumpS n` for `2 ≤ n`:
1. `1 ≤ (scSQFBumpS n).eval x` on `[0, 1]`,
2. `(scSQFBumpS n).eval x / (x - 2)` is strictly negative and strictly increasing on `[1, 2)`,
3. `(scSQFBumpS n).eval x ≤ (x - 2) / (2 * n)` on `[2, 3]`,
4. `(scSQFBumpS n).eval x ≤ 1 / (2 * n)` on `[3, n]`. -/
theorem scSQFBumpS_properties {n : ℕ} (hn : 2 ≤ n) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (scSQFBumpS n).eval x) ∧
      ((∀ x ∈ Set.Ico (1 : ℝ) 2, (scSQFBumpS n).eval x / (x - 2) < 0) ∧
        StrictMonoOn (fun x ↦ (scSQFBumpS n).eval x / (x - 2)) (Set.Ico (1 : ℝ) 2)) ∧
      (∀ x ∈ Set.Icc (2 : ℝ) 3, (scSQFBumpS n).eval x ≤ (x - 2) / (2 * (n : ℝ))) ∧
      (∀ x ∈ Set.Icc (3 : ℝ) n, (scSQFBumpS n).eval x ≤ 1 / (2 * (n : ℝ))) :=
  ⟨fun _ hx ↦ one_le_eval_scSQFBumpS (by omega) hx,
    scSQFBumpS_div_sub_two_neg_and_strictMonoOn (by omega),
    fun _ hx ↦ eval_scSQFBumpS_le_on_Icc_two_three hn hx,
    fun _ hx ↦ eval_scSQFBumpS_le_on_Icc_three_nat (by omega) hx⟩

end CandidateMultiplier

/-! ### 3. Residual Polynomial `scSQFResidualS0`, Source Erratum, and Repaired Factorization -/

section ResidualAndFactorization

/-- Univariate Set Cover residual polynomial
`(X - 2) - scSQFBumpS n * (((n - 1) * X) - n)`. -/
noncomputable def scSQFResidualS0 (n : ℕ) : ℝ[X] :=
  (Polynomial.X - 2) -
    scSQFBumpS n * (Polynomial.C ((n : ℝ) - 1) * Polynomial.X - Polynomial.C (n : ℝ))

lemma scSQFResidualS0_def (n : ℕ) :
    scSQFResidualS0 n =
      (Polynomial.X - 2) -
        scSQFBumpS n * (Polynomial.C ((n : ℝ) - 1) * Polynomial.X - Polynomial.C (n : ℝ)) :=
  rfl

@[simp, grind =]
lemma eval_scSQFResidualS0 (n : ℕ) (x : ℝ) :
    (scSQFResidualS0 n).eval x =
      (x - 2) - (scSQFBumpS n).eval x * (((n : ℝ) - 1) * x - (n : ℝ)) := by
  simp [scSQFResidualS0_def]

/-- **Counterexample for the unscaled `α = 1 / n`, `m = 2 * ⌈log₂ n⌉` bump parameters**:
at `n = 4` (where `⌊3 * √4⌋ = 6` and `2 * ⌈log₂ 4⌉ = 4` are exact integers and `α = 1 / 4`), the
resulting residual polynomial `s0Bad = (X - 2) - sBad * (3 * X - 4)` takes a strictly negative
value inside `(2, 4]`. -/
theorem erratum_sc_unrepaired_corollary_params :
    Nat.floor (3 * Real.sqrt (4 : ℝ)) = 6 ∧
      2 * Nat.ceil (Real.logb 2 (4 : ℝ)) = 4 ∧
      let sBad : ℝ[X] := (chebyshevBumpPoly (1 / 4) 4 6 4).comp (Polynomial.X - 1)
      let s0Bad : ℝ[X] := (Polynomial.X - 2) - sBad * (3 * Polynomial.X - 4)
      ∃ x ∈ Set.Ioc (2 : ℝ) 4, s0Bad.eval x < 0 := by
  have hd_eq : Nat.floor (3 * Real.sqrt (4 : ℝ)) = 6 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hm_eq : 2 * Nat.ceil (Real.logb 2 (4 : ℝ)) = 4 := by
    have hlog : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog]; norm_num
  refine ⟨hd_eq, hm_eq, ?_⟩
  dsimp only
  let sBad : ℝ[X] := (chebyshevBumpPoly (1 / 4) 4 6 4).comp (Polynomial.X - 1)
  let s0Bad : ℝ[X] := (Polynomial.X - 2) - sBad * (3 * Polynomial.X - 4)
  let x₀ : ℝ := 2 + 4 * (Real.cos (Real.pi / 12) - Real.cos (Real.pi / 6))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_lt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 12) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
  have hcos_gt_half : 1 / 2 < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hcos_le_one : Real.cos (Real.pi / 12) ≤ 1 := Real.cos_le_one _
  have hx₀_gt2 : 2 < x₀ := by dsimp [x₀]; linarith
  have hx₀_lt4 : x₀ < 4 := by dsimp [x₀]; linarith
  have hsBad_val : sBad.eval x₀ = 1 / 4 := by
    dsimp [sBad]
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      eval_chebyshevBumpPoly_eq_add_smallestRoot (1 / 4) (by decide : 1 ≤ 4) 6 4,
      chebyshevSmallestRoot_eq_neg_cos (by decide : 1 ≤ 6)]
    have harg : ((x₀ - 1) - 1) / (4 : ℝ) + -Real.cos (Real.pi / (2 * (6 : ℝ))) =
        Real.cos (5 * Real.pi / 6) := by
      have h12 : Real.pi / (2 * (6 : ℝ)) = Real.pi / 12 := by ring
      have hsub : Real.cos (5 * Real.pi / 6) = -Real.cos (Real.pi / 6) := by
        rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub]
      rw [h12, hsub]
      dsimp [x₀]; ring
    push_cast
    rw [harg, T_real_cos]
    push_cast
    have h6 : (6 : ℝ) * (5 * Real.pi / 6) = ((5 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h6, Real.cos_nat_mul_pi]
    norm_num
  refine ⟨x₀, ⟨hx₀_gt2, hx₀_lt4.le⟩, ?_⟩
  change ((Polynomial.X - 2) - sBad * (3 * Polynomial.X - 4)).eval x₀ < 0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    hsBad_val]
  linarith

private lemma scSQFResidualS0_pos_outside {n : ℕ} (hn : 3 ≤ n) :
    ∀ x ∈ Set.Ico (0 : ℝ) 1 ∪ Set.Ioc (2 : ℝ) n, 0 < (scSQFResidualS0 n).eval x := by
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rintro x (hxL | hxR)
  · rw [eval_scSQFResidualS0]
    have hs_ge : 1 ≤ (scSQFBumpS n).eval x :=
      one_le_eval_scSQFBumpS (by omega) ⟨hxL.1, hxL.2.le⟩
    have hlin_neg : ((n : ℝ) - 1) * x - (n : ℝ) < 0 := by nlinarith [hxL.2]
    have hmul_le : (scSQFBumpS n).eval x * (((n : ℝ) - 1) * x - (n : ℝ)) ≤
        1 * (((n : ℝ) - 1) * x - (n : ℝ)) :=
      mul_le_mul_of_nonpos_right hs_ge hlin_neg.le
    have hid : (x - 2) - 1 * (((n : ℝ) - 1) * x - (n : ℝ)) =
        ((n : ℝ) - 2) * (1 - x) := by ring
    have hpos : 0 < ((n : ℝ) - 2) * (1 - x) := mul_pos (by linarith) (by linarith [hxL.2])
    linarith
  · rw [eval_scSQFResidualS0]
    rcases le_or_gt x 3 with hx3 | hx3
    · have hs_le := eval_scSQFBumpS_le_on_Icc_two_three (n := n) (by omega) ⟨hxR.1.le, hx3⟩
      have hlin_pos : 0 < ((n : ℝ) - 1) * x - (n : ℝ) := by nlinarith [hxR.1]
      have hlin_lt : ((n : ℝ) - 1) * x - (n : ℝ) < 2 * (n : ℝ) := by nlinarith
      have hmul_le : (scSQFBumpS n).eval x * (((n : ℝ) - 1) * x - (n : ℝ)) ≤
          ((x - 2) / (2 * (n : ℝ))) * (((n : ℝ) - 1) * x - (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hs_le hlin_pos.le
      have hmul_lt : ((x - 2) / (2 * (n : ℝ))) * (((n : ℝ) - 1) * x - (n : ℝ)) < x - 2 := by
        have hpos_div : 0 < (x - 2) / (2 * (n : ℝ)) :=
          div_pos (sub_pos.mpr hxR.1) (by positivity)
        calc
          ((x - 2) / (2 * (n : ℝ))) * (((n : ℝ) - 1) * x - (n : ℝ))
              < ((x - 2) / (2 * (n : ℝ))) * (2 * (n : ℝ)) :=
                mul_lt_mul_of_pos_left hlin_lt hpos_div
          _ = x - 2 := div_mul_cancel₀ _ (by positivity)
      linarith
    · have hs_le := eval_scSQFBumpS_le_on_Icc_three_nat (by omega) ⟨hx3.le, hxR.2⟩
      have hlin_pos : 0 < ((n : ℝ) - 1) * x - (n : ℝ) := by nlinarith
      have hmul_le : (scSQFBumpS n).eval x * (((n : ℝ) - 1) * x - (n : ℝ)) ≤
          (1 / (2 * (n : ℝ))) * (((n : ℝ) - 1) * x - (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hs_le hlin_pos.le
      have hstrict : (1 / (2 * (n : ℝ))) * (((n : ℝ) - 1) * x - (n : ℝ)) < x - 2 := by
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith

private lemma scSQFResidualS0_quotient_exists {n : ℕ} (hn : 3 ≤ n) :
    ∃ Q : ℝ[X],
      scSQFResidualS0 n = Q * (Polynomial.X - 2) ∧
      Q.eval 1 ≤ 0 ∧
      (∀ x ∈ Set.Icc ((n : ℝ) / ((n : ℝ) - 1)) 2, 1 ≤ Q.eval x) ∧
      (∀ x ≤ (n : ℝ) / ((n : ℝ) - 1), 0 < Q.derivative.eval x) ∧
      StrictMonoOn (fun x ↦ Q.eval x) (Set.Icc 1 ((n : ℝ) / ((n : ℝ) - 1))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨hα, hd1, _, hm2, hme⟩ := scSQFBump_params_valid hn1
  let α : ℝ := 1 / (18 * (n : ℝ))
  let qBase : ℝ[X] := chebyshevBumpQuotient α n (scSQFBumpDeg n) (scSQFBumpExp n)
  let qShift : ℝ[X] := qBase.comp (Polynomial.X - 1)
  have hs_fac : scSQFBumpS n = (Polynomial.X - 2) * qShift := by
    rw [scSQFBumpS_def, chebyshevBumpPoly_eq_X_sub_one_mul_quotient α hn1 hd1 (by omega),
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  let Lpoly : ℝ[X] := Polynomial.C ((n : ℝ) - 1) * Polynomial.X - Polynomial.C (n : ℝ)
  let Q : ℝ[X] := 1 - Lpoly * qShift
  have hs0_Q : scSQFResidualS0 n = Q * (Polynomial.X - 2) := by
    rw [scSQFResidualS0_def, hs_fac]
    dsimp [Q, Lpoly]; ring
  let xMid : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hxMid_lt2 : xMid < 2 := by
    dsimp [xMid]; rw [div_lt_iff₀ hn1_pos]; linarith
  have hQ_eval : ∀ x : ℝ, Q.eval x = 1 - (((n : ℝ) - 1) * x - (n : ℝ)) * qBase.eval (x - 1) :=
    fun x ↦ by simp [Q, Lpoly, qShift]
  have hQ_one_le : Q.eval 1 ≤ 0 := by
    rw [hQ_eval 1, sub_self]
    have hq0 := eval_chebyshevBumpQuotient_eq_div α hn1 hd1 (by omega : 1 ≤ scSQFBumpExp n)
      (by norm_num : (0 : ℝ) ≠ 1)
    have hs1 := one_le_eval_one_scSQFBumpS hn1
    rw [eval_scSQFBumpS, sub_self] at hs1
    have hlin1 : ((n : ℝ) - 1) * 1 - (n : ℝ) = -1 := by ring
    change 1 - (((n : ℝ) - 1) * 1 - (n : ℝ)) *
      (chebyshevBumpQuotient α n (scSQFBumpDeg n) (scSQFBumpExp n)).eval 0 ≤ 0
    rw [hlin1, hq0]
    dsimp [α]
    norm_num at hs1 ⊢
    linarith
  have hQ_ge_one_right : ∀ x ∈ Set.Icc xMid 2, 1 ≤ Q.eval x := fun x hx ↦ by
    rw [hQ_eval]
    have hlin_nn : 0 ≤ ((n : ℝ) - 1) * x - (n : ℝ) := by
      have hx1 : (n : ℝ) / ((n : ℝ) - 1) ≤ x := hx.1
      have := (div_le_iff₀ hn1_pos).mp hx1
      linarith
    rcases eq_or_lt_of_le hx.2 with rfl | hlt2
    · have hq2 : qBase.eval (2 - 1) = 0 := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num]
        exact eval_one_chebyshevBumpQuotient α hn1 hd1 hm2
      rw [hq2, mul_zero, sub_zero]
    · have hq_neg : qBase.eval (x - 1) < 0 :=
        eval_chebyshevBumpQuotient_neg hα hn1 hd1 hm2 hme (by linarith)
      nlinarith
  have hQ_deriv_pos : ∀ x ≤ xMid, 0 < Q.derivative.eval x := fun x hx ↦ by
    have hL_der : Lpoly.derivative = Polynomial.C ((n : ℝ) - 1) := by
      dsimp [Lpoly]
      simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    have hqS_der : qShift.derivative = qBase.derivative.comp (Polynomial.X - 1) := by
      dsimp [qShift]
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_one, sub_zero, one_mul]
    have hQd_eq : Q.derivative.eval x =
        -((n : ℝ) - 1) * qBase.eval (x - 1) +
          ((n : ℝ) - ((n : ℝ) - 1) * x) * qBase.derivative.eval (x - 1) := by
      dsimp [Q]
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
        Polynomial.derivative_mul, hL_der, hqS_der]
      simp only [Lpoly, qShift, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_one]
      ring
    rw [hQd_eq]
    have hx_lt2 : x < 2 := hx.trans_lt hxMid_lt2
    have hq_neg : qBase.eval (x - 1) < 0 :=
      eval_chebyshevBumpQuotient_neg hα hn1 hd1 hm2 hme (by linarith)
    have hqd_pos : 0 < qBase.derivative.eval (x - 1) :=
      derivative_eval_chebyshevBumpQuotient_pos hα hn1 hd1 hm2 hme (by linarith)
    have hx' : x ≤ (n : ℝ) / ((n : ℝ) - 1) := hx
    have hlin_le : ((n : ℝ) - 1) * x ≤ (n : ℝ) := (le_div_iff₀' hn1_pos).mp hx'
    nlinarith
  have hQ_mono : StrictMonoOn (fun x ↦ Q.eval x) (Set.Icc 1 xMid) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 xMid) Q.continuous.continuousOn fun x hx ↦ ?_
    rw [(Q.hasDerivAt x).deriv]
    exact hQ_deriv_pos x (interior_subset hx).2
  exact ⟨Q, hs0_Q, hQ_one_le, hQ_ge_one_right, hQ_deriv_pos, hQ_mono⟩

/-- **Set Cover Residual Positivity, Exact Root Set, and Factorization**: for every `3 ≤ n`,
`scSQFResidualS0 n` is strictly positive on `[0, 1) ∪ (2, n]`, has exact zero set `{a, 2}` on
`[1, 2]` with a unique root `a ∈ [1, n / (n - 1)]` (`a < 2`), and factors as
`p * ((X - a) * (X - 2))` where `p : ℝ[X]` is strictly positive on `[0, n]`. -/
theorem scSQFResidualS0_pos_and_factorization {n : ℕ} (hn : 3 ≤ n) :
    (∀ x ∈ Set.Ico (0 : ℝ) 1 ∪ Set.Ioc (2 : ℝ) n, 0 < (scSQFResidualS0 n).eval x) ∧
      ∃ (a : ℝ) (p : ℝ[X]),
        a ∈ Set.Icc (1 : ℝ) ((n : ℝ) / ((n : ℝ) - 1)) ∧
        a < 2 ∧
        {x ∈ Set.Icc (1 : ℝ) 2 | (scSQFResidualS0 n).eval x = 0} = {a, 2} ∧
        (∀ b ∈ Set.Icc (1 : ℝ) ((n : ℝ) / ((n : ℝ) - 1)),
          (scSQFResidualS0 n).eval b = 0 → b = a) ∧
        scSQFResidualS0 n = p * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - 2)) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) n, 0 < p.eval x := by
  have hout := scSQFResidualS0_pos_outside hn
  refine ⟨hout, ?_⟩
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let xMid : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hxMid_gt1 : 1 < xMid := by dsimp [xMid]; rw [one_lt_div hn1_pos]; linarith
  have hxMid_lt2 : xMid < 2 := by dsimp [xMid]; rw [div_lt_iff₀ hn1_pos]; linarith
  obtain ⟨Q, hs0_Q, hQ_one_le, hQ_ge_one_right, hQ_deriv_pos, hQ_mono⟩ :=
    scSQFResidualS0_quotient_exists hn
  have hQ_xMid : 1 ≤ Q.eval xMid := hQ_ge_one_right xMid ⟨le_rfl, hxMid_lt2.le⟩
  obtain ⟨a, ha_Icc, ha_root⟩ := intermediate_value_Icc hxMid_gt1.le Q.continuous.continuousOn
    ⟨hQ_one_le, by linarith⟩
  have ha_lt_mid : a < xMid := lt_of_le_of_ne ha_Icc.2 fun hEq ↦ by linarith [hEq ▸ ha_root]
  have ha_lt2 : a < 2 := ha_lt_mid.trans hxMid_lt2
  have hQ_root_iff : ∀ x ∈ Set.Icc (1 : ℝ) 2, Q.eval x = 0 ↔ x = a := fun x hx ↦ by
    refine ⟨fun hx0 ↦ ?_, fun hEq ↦ hEq ▸ ha_root⟩
    rcases le_or_gt x xMid with hle | hgt
    · exact hQ_mono.injOn ⟨hx.1, hle⟩ ha_Icc (hx0.trans ha_root.symm)
    · linarith [hQ_ge_one_right x ⟨hgt.le, hx.2⟩]
  have hzero_set : {x ∈ Set.Icc (1 : ℝ) 2 | (scSQFResidualS0 n).eval x = 0} = {a, 2} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, hs0_Q,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
      mul_eq_zero, sub_eq_zero]
    refine ⟨fun ⟨hx, h0⟩ ↦ h0.imp_left (hQ_root_iff x hx).mp, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨⟨ha_Icc.1, ha_lt2.le⟩, Or.inl ha_root⟩
    · exact ⟨⟨by norm_num, le_rfl⟩, Or.inr rfl⟩
  have huniq_mid : ∀ b ∈ Set.Icc (1 : ℝ) xMid, (scSQFResidualS0 n).eval b = 0 → b = a :=
    fun b hb hb0 ↦ by
      have hb_Icc2 : b ∈ Set.Icc (1 : ℝ) 2 := ⟨hb.1, hb.2.trans hxMid_lt2.le⟩
      have hmem : b ∈ ({a, 2} : Set ℝ) := hzero_set ▸ ⟨hb_Icc2, hb0⟩
      rcases hmem with rfl | rfl
      · rfl
      · exfalso; linarith [hb.2]
  obtain ⟨p, hp_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (show Q.IsRoot a from ha_root)
  have hQ_fac : Q = p * (Polynomial.X - Polynomial.C a) := by rw [hp_eq, mul_comm]
  have hs0_fac : scSQFResidualS0 n =
      p * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - 2)) := by
    rw [hs0_Q, hQ_fac, mul_assoc]
  refine ⟨a, p, ha_Icc, ha_lt2, hzero_set, huniq_mid, hs0_fac, fun x hx ↦ ?_⟩
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hs0_pos := hout x (Or.inl ⟨hx.1, hx1⟩)
    rw [hs0_fac, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_ofNat] at hs0_pos
    have hquad_pos : 0 < (x - a) * (x - 2) :=
      mul_pos_of_neg_of_neg (by linarith [ha_Icc.1]) (by linarith)
    exact pos_of_mul_pos_left hs0_pos hquad_pos.le
  · rcases le_or_gt x 2 with hx2 | hx2
    · rcases lt_trichotomy x a with hxa | hxa_eq | hax
      · have hQ_neg : Q.eval x < 0 := by
          rw [← ha_root]
          exact hQ_mono ⟨hx1, hxa.le.trans ha_Icc.2⟩ ha_Icc hxa
        rw [hQ_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hQ_neg
        exact pos_of_mul_neg_left hQ_neg (by linarith)
      · subst hxa_eq
        have hd_at_x : Q.derivative.eval x = p.eval x := by
          have hd_eq : Q.derivative = p.derivative * (Polynomial.X - Polynomial.C x) + p := by
            rw [hQ_fac, Polynomial.derivative_mul, Polynomial.derivative_sub,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
          rw [hd_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_add]
        rw [← hd_at_x]
        exact hQ_deriv_pos x ha_Icc.2
      · have hQ_pos : 0 < Q.eval x := by
          rcases le_or_gt x xMid with hxm | hxm
          · rw [← ha_root]
            exact hQ_mono ha_Icc ⟨hx1, hxm⟩ hax
          · linarith [hQ_ge_one_right x ⟨hxm.le, hx2⟩]
        rw [hQ_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hQ_pos
        exact pos_of_mul_pos_left hQ_pos (by linarith)
    · have hs0_pos := hout x (Or.inr ⟨hx2, hx.2⟩)
      rw [hs0_fac, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_ofNat] at hs0_pos
      have hquad_pos : 0 < (x - a) * (x - 2) :=
        mul_pos (by linarith) (by linarith)
      exact pos_of_mul_pos_left hs0_pos hquad_pos.le

end ResidualAndFactorization

/-! ### 4. Residual Ideal Certificate and Main Set Cover SoS Rank Theorem -/

section MainSetCoverRank

private lemma natDegree_scSQFResidualS0_le (n : ℕ) :
    (scSQFResidualS0 n).natDegree ≤
      2 * (scSQFBumpDeg n * Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ))))) + 1 := by
  set k : ℕ := scSQFBumpDeg n * Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ))))
  have hs_deg : (scSQFBumpS n).natDegree ≤ 2 * k := (isUniBoundedSOS_scSQFBumpS n).natDegree_le
  have hlin1 : (Polynomial.X - (2 : ℝ[X])).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hlin2 : (Polynomial.C ((n : ℝ) - 1) * Polynomial.X - Polynomial.C (n : ℝ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  rw [scSQFResidualS0_def]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
  exact Polynomial.natDegree_mul_le.trans (by omega)

/-- **Residual Boolean Hypercube Ideal SoS Certificate**: there exists `C > 0` such that for every
finite index type `σ` with `3 ≤ |σ|`, `Polynomial.aeval (hammingWeightPoly σ) (scSQFResidualS0 |σ|)`
belongs to `IsHypercubeIdealSOS d` for some `d ≤ C * √|σ| * log |σ|`, with `d` also dominating the
sum-of-squares half-degree of `scSQFBumpS |σ|`. -/
theorem isHypercubeIdealSOS_scSQFResidualS0 :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ], 3 ≤ Fintype.card σ →
      ∃ d : ℕ,
        scSQFBumpDeg (Fintype.card σ) *
          Nat.ceil (Real.logb 2 (Real.sqrt (18 * (Fintype.card σ : ℝ)))) ≤ d ∧
        (d : ℝ) ≤ C * Real.sqrt (Fintype.card σ : ℝ) * Real.log (Fintype.card σ : ℝ) ∧
        IsHypercubeIdealSOS d
          (Polynomial.aeval (hammingWeightPoly σ) (scSQFResidualS0 (Fintype.card σ))) := by
  obtain ⟨C_sqf, hC_sqf_pos, hsqf⟩ := sqf_two_isHypercubeIdealSOS_bigO
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 13 / Real.log 2 + C_sqf
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun σ _ hn ↦ ?_⟩
  set n : ℕ := Fintype.card σ
  set kBump : ℕ := scSQFBumpDeg n * Nat.ceil (Real.logb 2 (Real.sqrt (18 * (n : ℝ))))
  obtain ⟨-, a, p, ha_Icc, ha_lt2, -, -, hs0_fac, hp_pos⟩ :=
    scSQFResidualS0_pos_and_factorization hn
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have := hp_pos 0 ⟨le_rfl, Nat.cast_nonneg n⟩
    simp [h0] at this
  have hquad_ne : (Polynomial.X - Polynomial.C a) * (Polynomial.X - (2 : ℝ[X])) ≠ 0 := by
    rw [← map_ofNat Polynomial.C 2]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero 2)
  have hquad_deg :
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - (2 : ℝ[X]))).natDegree = 2 := by
    rw [← map_ofNat Polynomial.C 2,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero 2),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hp_deg : p.natDegree ≤ 2 * kBump + 2 := by
    have hs0_deg := natDegree_scSQFResidualS0_le n
    rw [hs0_fac, Polynomial.natDegree_mul hp_ne hquad_ne, hquad_deg] at hs0_deg
    omega
  have hp_sos : IsHypercubeIdealSOS kBump (Polynomial.aeval (hammingWeightPoly σ) p) :=
    isHypercubeIdealSOS_aeval_hammingWeight_of_eval_nonneg hp_deg fun x hx ↦ (hp_pos x hx).le
  obtain ⟨dSqf, hdSqf_le, hdSqf_sos⟩ := hsqf σ (by omega)
  have hquad_sos : IsHypercubeIdealSOS dSqf
      (Polynomial.aeval (hammingWeightPoly σ)
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - 2))) := by
    simpa only [map_ofNat] using
      isHypercubeIdealSOS_roots_in_interval_of_sqfPoly
        (k := 2) (a := a) (b := 2) (by linarith [ha_Icc.1]) ha_lt2.le
        (by norm_num) (by norm_num) hdSqf_sos
  refine ⟨kBump + dSqf + 1, by omega, ?_, ?_⟩
  · have hk_le : (kBump : ℝ) ≤ (12 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      scSQFBumpS_halfDeg_le (n := n) (by omega)
    have hdSqf_le' : (dSqf : ℝ) ≤ C_sqf * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := hdSqf_le
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
    have hone_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have hprod : Real.log 2 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      calc
        (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (1 / Real.log 2) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (1 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
    have hC_expand : C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) =
        (12 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) +
          C_sqf * Real.sqrt (n : ℝ) * Real.log (n : ℝ) +
          (1 / Real.log 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      dsimp [C]; ring
    push_cast
    change (kBump : ℝ) + (dSqf : ℝ) + 1 ≤ C * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
    linarith
  · rw [hs0_fac, map_mul]
    exact hp_sos.mul hquad_sos

/-- Constrained Set Cover sum-of-squares certificate for `3 ≤ |σ|`: there exists `C > 0` such that
for every `3 ≤ |σ|`, `hammingWeightPoly σ - 2` belongs to
`IsConstrainedHypercubeSOS (scConstraints σ) d` for some `d ≤ C * √|σ| * log |σ|`. -/
theorem isConstrainedHypercubeSOS_sc_of_card_ge_three :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ], 3 ≤ Fintype.card σ →
      ∃ d : ℕ,
        (d : ℝ) ≤ C * Real.sqrt (Fintype.card σ : ℝ) * Real.log (Fintype.card σ : ℝ) ∧
        IsConstrainedHypercubeSOS (scConstraints σ) d (hammingWeightPoly σ - 2) := by
  obtain ⟨C_sc, hC_pos, hres⟩ := isHypercubeIdealSOS_scSQFResidualS0
  refine ⟨C_sc, hC_pos, fun σ _ hn ↦ ?_⟩
  set n : ℕ := Fintype.card σ
  obtain ⟨d, hk_le_d, hd_le, hres_sos⟩ := hres σ hn
  let w : MvPolynomial σ ℝ := hammingWeightPoly σ
  have hsum_g : ∑ g ∈ scConstraints σ, g =
      MvPolynomial.C ((n : ℝ) - 1) * w - MvPolynomial.C (n : ℝ) := by
    rw [sum_scConstraints]
    simp only [scConstraintPoly_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← hammingWeightPoly_def,
      ← map_natCast MvPolynomial.C (Fintype.card σ)]
    change MvPolynomial.C (n : ℝ) * w - w - MvPolynomial.C (n : ℝ) =
      MvPolynomial.C ((n : ℝ) - 1) * w - MvPolynomial.C (n : ℝ)
    rw [map_sub, map_one]; ring
  have hdecomp : w - 2 =
      Polynomial.aeval w (scSQFResidualS0 n) +
        ∑ g ∈ scConstraints σ, Polynomial.aeval w (scSQFBumpS n) * g := by
    rw [← Finset.mul_sum, hsum_g]
    have hlin : MvPolynomial.C ((n : ℝ) - 1) * w - MvPolynomial.C (n : ℝ) =
        Polynomial.aeval w
          (Polynomial.C ((n : ℝ) - 1) * Polynomial.X - Polynomial.C (n : ℝ)) := by
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
    rw [hlin, ← map_mul, ← map_add, scSQFResidualS0_def, sub_add_cancel, map_sub,
      Polynomial.aeval_X, map_ofNat]
  have hbump_sos : IsBoundedDegreeSOS d (Polynomial.aeval w (scSQFBumpS n)) :=
    (aeval_hammingWeightPoly_isBoundedDegreeSOS (isUniBoundedSOS_scSQFBumpS n)).mono hk_le_d
  have hsum_sos : IsConstrainedHypercubeSOS (scConstraints σ) d
      (∑ g ∈ scConstraints σ, Polynomial.aeval w (scSQFBumpS n) * g) := by
    refine IsConstrainedHypercubeSOS.sum fun g hg ↦ ?_
    rw [mul_comm]
    simpa only [Nat.zero_add] using
      (isConstrainedHypercubeSOS_of_mem 0 hg).mul_isBoundedDegreeSOS hbump_sos
  refine ⟨d, hd_le, ?_⟩
  rw [show hammingWeightPoly σ - 2 = w - 2 from rfl, hdecomp]
  exact (isConstrainedHypercubeSOS_of_isHypercubeIdealSOS (scConstraints σ) hres_sos).add hsum_sos

/-- **Set Cover Sum-of-Squares Rank Upper Bound**: there exists a universal constant `C > 0` such
that for every finite index type `σ` with `2 ≤ |σ|`,
`sosRank (scConstraints σ) (hammingWeightPoly σ) ≤ C * √|σ| * log |σ|`. -/
theorem sc_sosRank_le_bigO :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ], 2 ≤ Fintype.card σ →
      (sosRank (scConstraints σ) (Optimization.SumOfSquares.hammingWeightPoly σ) : ℝ) ≤
        C * Real.sqrt (Fintype.card σ) * Real.log (Fintype.card σ) := by
  obtain ⟨C₃, hC₃_pos, hcert₃⟩ := isConstrainedHypercubeSOS_sc_of_card_ge_three
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := max C₃ (2 / Real.log 2)
  have hC_pos : 0 < C := lt_max_of_lt_left hC₃_pos
  refine ⟨C, hC_pos, fun σ _ hcard ↦ ?_⟩
  rcases eq_or_lt_of_le hcard with hcard2 | hcard3
  · have hle_card : sosRank (scConstraints σ) (hammingWeightPoly σ) ≤ Fintype.card σ :=
      sosRank_sc_le_card hcard
    have hcard_eq : Fintype.card σ = 2 := hcard2.symm
    have hsqrt2_ge1 : 1 ≤ Real.sqrt (2 : ℝ) := by
      rw [Real.one_le_sqrt]; norm_num
    have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) := by
      have hprod : Real.log 2 ≤ Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) := by nlinarith
      calc
        (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (2 / Real.log 2) * (Real.sqrt (2 : ℝ) * Real.log (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (2 / Real.log 2) * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) := by ring
    calc
      (sosRank (scConstraints σ) (hammingWeightPoly σ) : ℝ)
          ≤ (Fintype.card σ : ℝ) := by exact_mod_cast hle_card
      _ = 2 := by rw [hcard_eq, Nat.cast_ofNat]
      _ ≤ (2 / Real.log 2) * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) := h2
      _ ≤ C * Real.sqrt (2 : ℝ) * Real.log (2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hlog2_pos.le
      _ = C * Real.sqrt (Fintype.card σ) * Real.log (Fintype.card σ) := by
          rw [hcard_eq, Nat.cast_ofNat]
  · obtain ⟨d, hd_le, hd_sos⟩ := hcert₃ σ hcard3
    have hex : IsExactSoS (scConstraints σ) d (hammingWeightPoly σ) :=
      (isExactSoS_sc_iff hcard d).mpr hd_sos
    have hn_ge2 : (2 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast hcard
    have hlog_nn : 0 ≤ Real.log (Fintype.card σ : ℝ) := Real.log_nonneg (by linarith)
    calc
      (sosRank (scConstraints σ) (hammingWeightPoly σ) : ℝ)
          ≤ (d : ℝ) := by exact_mod_cast sosRank_le_of_isExactSoS hex
      _ ≤ C₃ * Real.sqrt (Fintype.card σ : ℝ) * Real.log (Fintype.card σ : ℝ) := hd_le
      _ ≤ C * Real.sqrt (Fintype.card σ : ℝ) * Real.log (Fintype.card σ : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hlog_nn

end MainSetCoverRank

/-! ### 5. Concrete `Fin 4` Active & Sharpness Witnesses -/

section Witnesses

/-- Active `Fin 4` witness (`3 ≤ |Fin 4|`): `hammingWeightPoly (Fin 4) - 2` admits a Set Cover
constrained sum-of-squares certificate at some degree `d`. -/
theorem exists_isConstrainedHypercubeSOS_sc_fin_four :
    ∃ d : ℕ, IsConstrainedHypercubeSOS (scConstraints (Fin 4)) d
      (hammingWeightPoly (Fin 4) - 2) := by
  obtain ⟨_, -, hcert⟩ := isConstrainedHypercubeSOS_sc_of_card_ge_three
  obtain ⟨d, -, hd⟩ := hcert (Fin 4) (by decide)
  exact ⟨d, hd⟩

/-- Sharpness witness on `Fin 4`: `hammingWeightPoly (Fin 4) - 3` does not belong to
`IsConstrainedHypercubeSOS (scConstraints (Fin 4)) d` for any degree `d`, since `(1, 1, 0, 0)` is
a feasible Set Cover solution of Hamming weight `2`. -/
theorem not_isConstrainedHypercubeSOS_sc_sub_three_fin_four (d : ℕ) :
    ¬ IsConstrainedHypercubeSOS (scConstraints (Fin 4)) d (hammingWeightPoly (Fin 4) - 3) := by
  intro h
  let x : Fin 4 → ℝ := ![(1 : ℝ), 1, 0, 0]
  have hx_bin : UnitCommitment.IsBinaryVec x :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
      fin_cases i <;> simp [x]
  have hx_feas : ∀ g ∈ scConstraints (Fin 4), 0 ≤ eval x g := fun g hg ↦ by
    obtain ⟨j, rfl⟩ := mem_scConstraints_iff.mp hg
    rw [eval_scConstraintPoly]
    fin_cases j <;> simp [x, Fin.sum_univ_four]
  have hev := h.eval_nonneg hx_bin hx_feas
  simp only [x, map_sub, eval_hammingWeightPoly, Fin.sum_univ_four, map_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
  norm_num at hev

end Witnesses

end Papers.arxiv_2107_04100
