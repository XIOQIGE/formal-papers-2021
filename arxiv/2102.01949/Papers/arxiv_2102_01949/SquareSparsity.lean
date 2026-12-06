module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragos Ghioca, Alina Ostafe, Sina Saleh,
   and Igor E. Shparlinski, "On sparsity of representations of polynomials as linear
   combinations of exponential functions", arXiv:2102.01949v1, https://arxiv.org/abs/2102.01949
   (Journal of the London Mathematical Society, 2022, https://doi.org/10.1112/jlms.12554).
   Original paper copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2102_01949.PolyApprox
public import Papers.arxiv_2102_01949.SquareSieve

import PaperLib.NumberTheory.Sieve.BakerHarman
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Sparsity of Square Representations by Linear Combinations of Exponentials

This module completes the square-sparsity formalization of Ghioca, Ostafe, Saleh, and Shparlinski,
*On sparsity of representations of polynomials as linear combinations of exponential functions*
(`arXiv:2102.01949v1`), building on the box square-sieve estimates in `SquareSieve` and the
polynomial-exponential sparsity theorem in `PolyApprox`:

1. **Section 5.1 gap reduction and Theorem 1.2**: handles zero coefficients, negative
   integer exponents, coordinate sorting, and the Section 5.1 exponent-gap split to prove the
   general `Nat.HasShiftedPrimeLargeFactor α` bound and specialize it at $\alpha = 677 / 1000$
   via `Nat.bakerHarman_hasShiftedPrimeLargeFactor` to `card_square_intPolyExpEq_eventually_le`
   and `card_square_intPolyExpEq_pos_eventually_le`.
2. **Base-$g$ digital sparsity (Section 1.3, Corollary 1.3)**: proves that the number of
   integer squares with $g$-ary expansion of length $K$ (and of length $\le K$) having at most
   $m \ge 3$ nonzero digits is at most $K^{m - \gamma_m + o(1)}$.
3. **Section 1.3 lower bounds and sharpness**: proves the corrected lower bound
   $\Omega((\log N)^s)$ with coefficient sum $s^2$ whenever $s(s + 1)/2 \le m$, an explicit
   counterexample at $m = 3, g = 5$ refuting the literal $\sum c_i \le s(s + 1)/2$ inequality,
   and the $m = 2, g = 2$ tightness example $(3 \cdot 2^j)^2 = 2^{2j} + 2^{2j + 3}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_01949`:

- **Main square-sparsity theorem (Theorem 1.2)**:
  - `card_square_intPolyExpEq_eventually_le_of_hasShiftedPrimeLargeFactor`
  - `card_square_intPolyExpEq_eventually_le`, `card_square_intPolyExpEq_pos_eventually_le`
- **Base-$g$ digital sparsity (Corollary 1.3)**:
  - `sparseDigitSquareLEFinset`, `sparseDigitSquareLEFinset_def`,
    `mem_sparseDigitSquareLEFinset_iff`
  - `sparseDigitSquareFinset`, `sparseDigitSquareFinset_def`, `mem_sparseDigitSquareFinset_iff`
  - `card_sparseDigitSquareLEFinset_eventually_le`, `card_sparseDigitSquareFinset_eventually_le`
- **Lower bounds and sharpness (`Section 1.3`)**:
  - `exists_card_square_intPolyExpEq_ge_rpow`, `counterexample_lower_bound_coeff_sum_le`,
    `card_square_intPolyExpEq_m2_ge`

## Source correspondence

`main.tex` (`arXiv:2102.01949v1`):
- Theorem 1.2 (equation (1.4), Section 1.3 and Section 5.1):
  `card_square_intPolyExpEq_eventually_le_of_hasShiftedPrimeLargeFactor`,
  `card_square_intPolyExpEq_eventually_le`, `card_square_intPolyExpEq_pos_eventually_le`.
- Corollary 1.3 (Section 1.3, $g$-ary digits): `sparseDigitSquareLEFinset`,
  `sparseDigitSquareFinset`, `card_sparseDigitSquareLEFinset_eventually_le`,
  `card_sparseDigitSquareFinset_eventually_le`.
- Section 1.3 (lower-bound remark and counterexample):
  `exists_card_square_intPolyExpEq_ge_rpow`, `counterexample_lower_bound_coeff_sum_le`.
- Section 1.3 ($m = 2$ tightness example): `card_square_intPolyExpEq_m2_ge`.

## Formalization Notes

- In Section 1.3, expanding $(g^{h_1} + \cdots + g^{h_s})^2$ for distinct $h_1, \dots, h_s$ yields
  $s$ diagonal terms with coefficient $1$ and $s(s - 1) / 2$ cross terms with coefficient $2$, so
  the coefficient sum is $s + 2 \binom{s}{2} = s^2 > s(s + 1) / 2$ for $s \ge 2$ ($m \ge 3$),
  rather than the stated $c_1 + \cdots + c_t \le s(s + 1) / 2$. At $m = 3, g = 5$ ($s = 2$), no
  positive tuple $c_1, \dots, c_t > 0$ with $t \le 3$ and $\sum c_i \le 3$ yields
  $\Omega((\log N)^2)$ squares (proved in `counterexample_lower_bound_coeff_sum_le`). The
  corrected lower bound with $\sum c_i = s^2$ is proved in
  `exists_card_square_intPolyExpEq_ge_rpow`.
-/

public section

namespace Papers.arxiv_2102_01949

open Finset

/-! ### 1. Negative-Exponent, Zero-Coefficient, and Gap Reductions -/

section SquareSparsityMain

private lemma eventually_const_mul_log_rpow_le {e ε C : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (Real.log (N : ℝ)) ^ e ≤ (Real.log (N : ℝ)) ^ (e + ε) := by
  have hlog_atTop : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_atTop : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ ε)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp hlog_atTop
  filter_upwards [hlog_atTop.eventually_ge_atTop 1,
    hrpow_atTop.eventually_ge_atTop (max 0 C)] with N hlog1 hC
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hC_le : C ≤ (Real.log (N : ℝ)) ^ ε := (le_max_right 0 C).trans hC
  calc C * (Real.log (N : ℝ)) ^ e
    _ ≤ (Real.log (N : ℝ)) ^ ε * (Real.log (N : ℝ)) ^ e :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hlog_pos.le _)
    _ = (Real.log (N : ℝ)) ^ (e + ε) := by rw [← Real.rpow_add hlog_pos, add_comm]

private lemma eventually_const_mul_log_pow_le_log_rpow {m : ℕ} (hm : 1 ≤ m) {γ ε C : ℝ}
    (hγ : γ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (Real.log (N : ℝ)) ^ (m - 1) ≤ (Real.log (N : ℝ)) ^ ((m : ℝ) - γ + ε) := by
  have hδ : 0 < 1 - γ + ε := by linarith
  filter_upwards [eventually_const_mul_log_rpow_le (e := ((m - 1 : ℕ) : ℝ)) (C := C) hδ] with
    N hle
  have hexp : ((m - 1 : ℕ) : ℝ) + (1 - γ + ε) = (m : ℝ) - γ + ε := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rwa [← Real.rpow_natCast (Real.log (N : ℝ)) (m - 1), ← hexp]

private lemma natDegree_X_pow_two_sub_C (d : ℤ) :
    0 < (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℤ).natDegree := by
  rw [Polynomial.natDegree_X_pow_sub_C]; decide

private lemma card_square_intPolyExpEq_negExp_le {m : ℕ} (hm : 1 ≤ m) (c : Fin m → ℤ)
    {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ,
      (∀ n ∈ S, n ≤ N ∧ ∃ k : Fin m → ℤ,
        ((n : ℤ) ^ 2 : ℚ) = ∑ i : Fin m, (c i : ℚ) * (g : ℚ) ^ (k i) ∧
        ∃ i : Fin m, k i < 0) →
      (S.card : ℝ) ≤ C * (Real.log (N : ℝ)) ^ (m - 1) := by
  classical
  set M : ℤ := ∑ i : Fin m, |c i|
  set Subs : Finset (Finset (Fin m)) := Finset.univ.powerset.filter fun I ↦ I.card ≤ m - 1
  set Dset : Finset ℤ := Finset.Icc (-M) M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbound_pair : ∀ p : Finset (Fin m) × ℤ, ∃ Cp > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((intPolyExpEqFinset (Polynomial.X ^ 2 - Polynomial.C p.2)
          (c ∘ p.1.orderEmbOfFin rfl) g N).card : ℝ) ≤
        Cp * (Real.log (N : ℝ)) ^ p.1.card := fun p ↦
    card_intPolyExpEq_le (c ∘ p.1.orderEmbOfFin rfl) g (natDegree_X_pow_two_sub_C p.2)
  choose Cpair hCpair_pos hCpair using hbound_pair
  set Kscale : ℝ := 1 / (Real.log 2) ^ (m - 1)
  have hKscale_pos : 0 < Kscale := by positivity
  set Ctot : ℝ := (∑ p ∈ Subs ×ˢ Dset, Cpair p * Kscale) + 1
  have hCtot_pos : 0 < Ctot := by
    have hnn : 0 ≤ ∑ p ∈ Subs ×ˢ Dset, Cpair p * Kscale :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (hCpair_pos p).le hKscale_pos.le
    linarith
  refine ⟨Ctot, hCtot_pos, fun N hN S hS ↦ ?_⟩
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hcover : S ⊆ (Subs ×ˢ Dset).biUnion fun p ↦
      intPolyExpEqFinset (Polynomial.X ^ 2 - Polynomial.C p.2)
        (c ∘ p.1.orderEmbOfFin rfl) g N := by
    intro n hn
    rcases hS n hn with ⟨hnN, k, hk_eq, i₀, hi₀⟩
    set I : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 ≤ k i
    have hi₀_not : i₀ ∉ I := by simp [I, hi₀]
    have hI_lt : I.card < m := by
      have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
        fun heq ↦ hi₀_not (heq ▸ Finset.mem_univ i₀)⟩
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hsub
    have hI_mem : I ∈ Subs := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.subset_univ _), by omega⟩
    let S_I : ℤ := ∑ i ∈ I, c i * (g : ℤ) ^ (k i).toNat
    set d : ℤ := (n : ℤ) ^ 2 - S_I
    have hsplit : ∑ i : Fin m, (c i : ℚ) * (g : ℚ) ^ (k i) =
        (∑ i ∈ I, (c i : ℚ) * (g : ℚ) ^ (k i)) +
          (∑ i ∈ Finset.univ \ I, (c i : ℚ) * (g : ℚ) ^ (k i)) :=
      (Finset.sum_add_sum_compl I fun i ↦ (c i : ℚ) * (g : ℚ) ^ (k i)).symm
    have hSI_eq : (S_I : ℚ) = ∑ i ∈ I, (c i : ℚ) * (g : ℚ) ^ (k i) := by
      dsimp only [S_I]; push_cast
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hki : 0 ≤ k i := (Finset.mem_filter.mp hi).2
      rw [← zpow_natCast (g : ℚ) (k i).toNat, Int.toNat_of_nonneg hki]
    have hd_eq : (d : ℚ) = ∑ i ∈ Finset.univ \ I, (c i : ℚ) * (g : ℚ) ^ (k i) := by
      have hcast : (d : ℚ) = ((n : ℤ) ^ 2 : ℚ) - (S_I : ℚ) := by dsimp [d]; push_cast; rfl
      rw [hcast, hk_eq, hsplit, hSI_eq]; ring
    have hd_abs : |d| ≤ M := by
      have hq : |(d : ℚ)| ≤ (M : ℚ) := by
        calc |(d : ℚ)|
          _ = |∑ i ∈ Finset.univ \ I, (c i : ℚ) * (g : ℚ) ^ (k i)| := by rw [hd_eq]
          _ ≤ ∑ i ∈ Finset.univ \ I, |(c i : ℚ) * (g : ℚ) ^ (k i)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.univ \ I, |(c i : ℚ)| := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hki_neg : k i < 0 := by
                  have := (Finset.mem_sdiff.mp hi).2
                  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
                  exact this
                have hg_ge1 : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast (by omega : 1 ≤ g)
                have hpow_le1 : |(g : ℚ) ^ (k i)| ≤ 1 := by
                  rw [abs_of_nonneg (zpow_nonneg (by positivity) _)]
                  exact zpow_le_one_of_nonpos₀ hg_ge1 hki_neg.le
                rw [abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) hpow_le1
          _ ≤ ∑ i : Fin m, |(c i : ℚ)| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ abs_nonneg _
          _ = (M : ℚ) := by dsimp [M]; push_cast; rfl
      exact_mod_cast hq
    have hd_mem : d ∈ Dset := Finset.mem_Icc.mpr (abs_le.mp hd_abs)
    refine Finset.mem_biUnion.mpr ⟨(I, d), Finset.mem_product.mpr ⟨hI_mem, hd_mem⟩,
      (mem_intPolyExpEqFinset_iff _ _ _ _ _).mpr ⟨hnN, (hasIntPolyExpEq_iff ..).mpr ?_⟩⟩
    refine ⟨fun j ↦ k (I.orderEmbOfFin rfl j), ?_⟩
    have hpoly : (((Polynomial.X ^ 2 - Polynomial.C d).eval (n : ℤ) : ℤ) : ℚ) = (S_I : ℚ) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        d]
      push_cast; ring
    have hsum_emb : ∑ j : Fin I.card,
          ((c ∘ I.orderEmbOfFin rfl) j : ℚ) * (g : ℚ) ^ k (I.orderEmbOfFin rfl j) =
        ∑ i ∈ I, (c i : ℚ) * (g : ℚ) ^ (k i) := by
      have hsm := (Finset.sum_map (Finset.univ : Finset (Fin I.card))
        (I.orderEmbOfFin rfl).toEmbedding (fun i ↦ (c i : ℚ) * (g : ℚ) ^ (k i))).symm
      rw [Finset.map_orderEmbOfFin_univ] at hsm
      exact hsm
    rw [hpoly, hSI_eq, hsum_emb]
  have hterm : ∀ p ∈ Subs ×ˢ Dset,
      ((intPolyExpEqFinset (Polynomial.X ^ 2 - Polynomial.C p.2)
          (c ∘ p.1.orderEmbOfFin rfl) g N).card : ℝ) ≤
        Cpair p * Kscale * (Real.log (N : ℝ)) ^ (m - 1) := fun p hp ↦ by
    have hp_le : p.1.card ≤ m - 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hpow_le : (Real.log (N : ℝ)) ^ p.1.card ≤ Kscale * (Real.log (N : ℝ)) ^ (m - 1) := by
      have hdiv : (Real.log 2) ^ (m - 1) ≤ (Real.log (N : ℝ)) ^ (m - 1 - p.1.card) :=
        (pow_le_pow_of_le_one hlog2_pos.le hlog2_le1 (Nat.sub_le (m - 1) p.1.card)).trans
          (pow_le_pow_left₀ hlog2_pos.le hlogN_ge _)
      have hmul : (Real.log 2) ^ (m - 1) * (Real.log (N : ℝ)) ^ p.1.card ≤
          (Real.log (N : ℝ)) ^ (m - 1 - p.1.card) * (Real.log (N : ℝ)) ^ p.1.card :=
        mul_le_mul_of_nonneg_right hdiv (pow_nonneg hlogN_pos.le _)
      rw [← pow_add, Nat.sub_add_cancel hp_le] at hmul
      exact ((le_div_iff₀' (pow_pos hlog2_pos (m - 1))).mpr hmul).trans_eq (by dsimp [Kscale]; ring)
    calc ((intPolyExpEqFinset (Polynomial.X ^ 2 - Polynomial.C p.2)
            (c ∘ p.1.orderEmbOfFin rfl) g N).card : ℝ)
      _ ≤ Cpair p * (Real.log (N : ℝ)) ^ p.1.card := hCpair p N hN
      _ ≤ Cpair p * (Kscale * (Real.log (N : ℝ)) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hpow_le (hCpair_pos p).le
      _ = Cpair p * Kscale * (Real.log (N : ℝ)) ^ (m - 1) := by ring
  have hbi : (S.card : ℝ) ≤
      ∑ p ∈ Subs ×ˢ Dset, ((intPolyExpEqFinset (Polynomial.X ^ 2 - Polynomial.C p.2)
        (c ∘ p.1.orderEmbOfFin rfl) g N).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum : ∑ p ∈ Subs ×ˢ Dset, ((intPolyExpEqFinset (Polynomial.X ^ 2 - Polynomial.C p.2)
        (c ∘ p.1.orderEmbOfFin rfl) g N).card : ℝ) ≤
      (∑ p ∈ Subs ×ˢ Dset, Cpair p * Kscale) * (Real.log (N : ℝ)) ^ (m - 1) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
  have hCtot_ge : ∑ p ∈ Subs ×ˢ Dset, Cpair p * Kscale ≤ Ctot := by linarith
  have hpow_nn : 0 ≤ (Real.log (N : ℝ)) ^ (m - 1) := pow_nonneg hlogN_pos.le _
  exact (hbi.trans hsum).trans (mul_le_mul_of_nonneg_right hCtot_ge hpow_nn)

private lemma nat_sqrt_natAbs_of_sq_eq {n : ℕ} {z : ℤ} (hz : (n : ℤ) ^ 2 = z) :
    z.natAbs.sqrt = n := by
  have h1 : z.natAbs = n * n := by
    have h2 : (z.natAbs : ℤ) = ((n * n : ℕ) : ℤ) := by
      rw [← hz, sq, ← Nat.cast_mul, Int.natAbs_natCast]
    exact_mod_cast h2
  rw [h1, Nat.sqrt_eq]

private lemma card_square_intPolyExpEq_mono_eventually_le {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → ℤ) (hc : ∀ i, c i ≠ 0) {g : ℕ} (hg : 2 ≤ g) {α : ℝ}
    (hα0 : 2 / 3 ≤ α) (hα1 : α < 1) (hshift : Nat.HasShiftedPrimeLargeFactor α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, n ≤ N ∧ ∃ k : Fin m → ℕ, Monotone k ∧ (n : ℤ) ^ 2 = expForm c g k) →
      (S.card : ℝ) ≤ (Real.log (N : ℝ)) ^ ((m : ℝ) - gammaAlpha α m + ε) := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  have hm3 : 3 ≤ s' + 1 + 2 := by omega
  have hclast_pos : (0 : ℝ) < |(c (Fin.last (s' + 2)) : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (hc (Fin.last (s' + 2))))
  have hg_lt : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  obtain ⟨h₀, hh₀⟩ := pow_unbounded_of_one_lt
    (2 * (∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)|) / |(c (Fin.last (s' + 2)) : ℝ)|) hg_lt
  have hh₀_bd : ∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)| ≤
      (|(c (Fin.last (s' + 2)) : ℝ)| / 2) * (g : ℝ) ^ h₀ := by
    linarith [(div_lt_iff₀ hclast_pos).mp hh₀]
  let cMerge (r : ℕ) : Fin (s' + 2) → ℤ := fun i ↦
    if i = Fin.last (s' + 1) then
      c (Fin.last (s' + 1)).castSucc + c (Fin.last (s' + 2)) * (g : ℤ) ^ r
    else c i.castSucc
  have hsmall_bound : ∀ r : ℕ, ∃ Cr > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ((intPolyExpEqFinset (Polynomial.X ^ 2) (cMerge r) g N).card : ℝ) ≤
        Cr * (Real.log (N : ℝ)) ^ (s' + 2) := fun r ↦
    card_intPolyExpEq_le (cMerge r) g (by simp)
  choose Cr hCr_pos hCr using hsmall_bound
  set Csmall : ℝ := (∑ r ∈ Finset.range h₀, Cr r) + 1
  have hCsmall_pos : 0 < Csmall := by
    have hnn : 0 ≤ ∑ r ∈ Finset.range h₀, Cr r := Finset.sum_nonneg fun r _ ↦ (hCr_pos r).le
    linarith
  have hev_small := eventually_const_mul_log_pow_le_log_rpow (by omega : 1 ≤ s' + 1 + 2)
    (gammaAlpha_lt_one (by linarith) hα1 hm3) hε (C := 2 * Csmall)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_lt
  let K : ℕ → ℕ := fun N ↦ ⌊(3 / Real.log (g : ℝ)) * Real.log (N : ℝ)⌋₊
  have hK_atTop : Filter.Tendsto K Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    have ht1 : Filter.Tendsto (fun N : ℕ ↦ (3 / Real.log (g : ℝ)) * Real.log (N : ℝ))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (div_pos (by norm_num) hlogg_pos)
    obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp ht1 (M : ℝ)
    exact ⟨N₀, fun N hN ↦ Nat.le_floor (hN₀ N hN)⟩
  have hbox_ev := hK_atTop.eventually
    (card_squareExpBox_le_of_hasShiftedPrimeLargeFactor hm3 c hc hg hα0 hα1 hshift
      (half_pos hε))
  set e : ℝ := ((s' + 1 + 2 : ℕ) : ℝ) - gammaAlpha α (s' + 1 + 2)
  have he_pos : 0 < e := by
    have hlt := gammaAlpha_lt_one (by linarith) hα1 hm3
    have hm_R : (3 : ℝ) ≤ ((s' + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast hm3
    dsimp [e]; linarith
  have hev_large := eventually_const_mul_log_rpow_le (e := e + ε / 2) (half_pos hε)
    (C := 2 * (3 / Real.log (g : ℝ)) ^ (e + ε / 2))
  filter_upwards [Filter.eventually_ge_atTop 2, hev_small, hbox_ev, hev_large] with
    N hN2 hsmall_asympt hbox_N hlarge_asympt
  intro S hS
  let S_small : Finset ℕ := S.filter fun n ↦
    ∃ k : Fin (s' + 3) → ℕ, Monotone k ∧ (n : ℤ) ^ 2 = expForm c g k ∧
      k (Fin.last (s' + 2)) < k (Fin.last (s' + 1)).castSucc + h₀
  let S_large : Finset ℕ := S.filter fun n ↦
    ∃ k : Fin (s' + 3) → ℕ, Monotone k ∧ (n : ℤ) ^ 2 = expForm c g k ∧
      k (Fin.last (s' + 1)).castSucc + h₀ ≤ k (Fin.last (s' + 2))
  have hsplit_sub : S ⊆ S_small ∪ S_large := fun n hn ↦ by
    obtain ⟨_, k, hk_mono, hk_eq⟩ := hS n hn
    by_cases hgap : k (Fin.last (s' + 2)) < k (Fin.last (s' + 1)).castSucc + h₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, k, hk_mono, hk_eq, hgap⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hn, k, hk_mono, hk_eq, Nat.le_of_not_lt hgap⟩)
  have hsmall_sub : S_small ⊆ (Finset.range h₀).biUnion fun r ↦
      intPolyExpEqFinset (Polynomial.X ^ 2) (cMerge r) g N := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_S, k, hk_mono, hk_eq, hgap⟩
    have hnN : n ≤ N := (hS n hn_S).1
    have hle_last : k (Fin.last (s' + 1)).castSucc ≤ k (Fin.last (s' + 2)) :=
      hk_mono (Fin.le_last _)
    set r : ℕ := k (Fin.last (s' + 2)) - k (Fin.last (s' + 1)).castSucc
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega),
      (mem_intPolyExpEqFinset_iff _ _ _ _ _).mpr ⟨hnN, (hasIntPolyExpEq_iff ..).mpr ?_⟩⟩
    refine ⟨fun i ↦ (k i.castSucc : ℤ), ?_⟩
    have hsum_eq : ∑ i : Fin (s' + 2), cMerge r i * (g : ℤ) ^ (k i.castSucc) =
        expForm c g k := by
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [expForm_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hleft : ∑ i : Fin (s' + 1), cMerge r i.castSucc * (g : ℤ) ^ (k i.castSucc.castSucc) =
          ∑ i : Fin (s' + 1), c i.castSucc.castSucc * (g : ℤ) ^ (k i.castSucc.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [cMerge]; rw [ite_eq_right (Fin.castSucc_ne_last i)]
      rw [hleft]; dsimp only [cMerge]
      rw [ite_eq_left rfl, add_mul, mul_assoc, ← pow_add, add_comm r,
        Nat.add_sub_of_le hle_last]
      ring
    have hZ := congrArg (Int.cast (R := ℚ)) (hk_eq.trans hsum_eq.symm)
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    push_cast at hZ ⊢
    simpa only [zpow_natCast] using hZ
  have hsmall_card : (S_small.card : ℝ) ≤
      (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ ((s' + 1 + 2 : ℕ) - gammaAlpha α (s' + 1 + 2) + ε) := by
    have hbi : (S_small.card : ℝ) ≤ ∑ r ∈ Finset.range h₀,
        ((intPolyExpEqFinset (Polynomial.X ^ 2) (cMerge r) g N).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsmall_sub).trans Finset.card_biUnion_le
    have hsum : ∑ r ∈ Finset.range h₀,
          ((intPolyExpEqFinset (Polynomial.X ^ 2) (cMerge r) g N).card : ℝ) ≤
        (∑ r ∈ Finset.range h₀, Cr r) * (Real.log (N : ℝ)) ^ (s' + 2) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun r _ ↦ hCr r N hN2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      le_trans hlog2_pos.le (Real.log_le_log (by norm_num) (by exact_mod_cast hN2))
    have hC_ge : ∑ r ∈ Finset.range h₀, Cr r ≤ Csmall := by linarith
    have hC_le : (∑ r ∈ Finset.range h₀, Cr r) * (Real.log (N : ℝ)) ^ (s' + 2) ≤
        Csmall * (Real.log (N : ℝ)) ^ (s' + 2) :=
      mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hlogN_nn _)
    have hnorm : Csmall * (Real.log (N : ℝ)) ^ ((s' + 1 + 2) - 1) =
        Csmall * (Real.log (N : ℝ)) ^ (s' + 2) := rfl
    linarith [hsmall_asympt, hbi, hsum, hC_le, hnorm]
  have hlarge_sub : S_large ⊆
      (squareExpBox c g (K N)).image (fun k ↦ (expForm c g k).natAbs.sqrt) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_S, k, hk_mono, hk_eq, hgap⟩
    have hnN : n ≤ N := (hS n hn_S).1
    have htail : |(∑ i : Fin (s' + 2), (c i.castSucc : ℝ) * (g : ℝ) ^ (k i.castSucc))| ≤
        (|(c (Fin.last (s' + 2)) : ℝ)| / 2) * (g : ℝ) ^ (k (Fin.last (s' + 2))) := by
      have hmul_le : (∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)| * (g : ℝ) ^ (k i.castSucc)) *
            (g : ℝ) ^ h₀ ≤
          ((|(c (Fin.last (s' + 2)) : ℝ)| / 2) * (g : ℝ) ^ (k (Fin.last (s' + 2)))) *
            (g : ℝ) ^ h₀ := by
        calc (∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)| * (g : ℝ) ^ (k i.castSucc)) *
              (g : ℝ) ^ h₀
          _ = ∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)| * (g : ℝ) ^ (k i.castSucc + h₀) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
          _ ≤ ∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)| * (g : ℝ) ^ (k (Fin.last (s' + 2))) :=
                Finset.sum_le_sum fun i _ ↦ by
                  have hki := hk_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hg_lt.le (by omega)) (abs_nonneg _)
          _ = (∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)|) * (g : ℝ) ^ (k (Fin.last (s' + 2))) :=
                (Finset.sum_mul ..).symm
          _ ≤ ((|(c (Fin.last (s' + 2)) : ℝ)| / 2) * (g : ℝ) ^ h₀) *
                (g : ℝ) ^ (k (Fin.last (s' + 2))) := by gcongr
          _ = ((|(c (Fin.last (s' + 2)) : ℝ)| / 2) * (g : ℝ) ^ (k (Fin.last (s' + 2)))) *
                (g : ℝ) ^ h₀ := by ring
      have htail1 : |(∑ i : Fin (s' + 2), (c i.castSucc : ℝ) * (g : ℝ) ^ (k i.castSucc))| ≤
          ∑ i : Fin (s' + 2), |(c i.castSucc : ℝ)| * (g : ℝ) ^ (k i.castSucc) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (a := (g : ℝ) ^ (k i.castSucc)) (by positivity)]
      exact htail1.trans (le_of_mul_le_mul_right hmul_le (by positivity))
    have hdom : (|(c (Fin.last (s' + 2)) : ℝ)| / 2) * (g : ℝ) ^ (k (Fin.last (s' + 2))) ≤
        |((expForm c g k : ℤ) : ℝ)| := by
      have hexp : ((expForm c g k : ℤ) : ℝ) =
          (c (Fin.last (s' + 2)) : ℝ) * (g : ℝ) ^ (k (Fin.last (s' + 2))) +
            ∑ i : Fin (s' + 2), (c i.castSucc : ℝ) * (g : ℝ) ^ (k i.castSucc) := by
        rw [expForm_def]; push_cast; rw [Fin.sum_univ_castSucc, add_comm]
      have hrev := abs_sub_abs_le_abs_sub
        ((c (Fin.last (s' + 2)) : ℝ) * (g : ℝ) ^ (k (Fin.last (s' + 2))))
        (-(∑ i : Fin (s' + 2), (c i.castSucc : ℝ) * (g : ℝ) ^ (k i.castSucc)))
      rw [sub_neg_eq_add, abs_neg, ← hexp, abs_mul,
        abs_of_nonneg (a := (g : ℝ) ^ (k (Fin.last (s' + 2)))) (by positivity)] at hrev
      linarith
    have hc1 : (1 : ℝ) ≤ |(c (Fin.last (s' + 2)) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (hc (Fin.last (s' + 2)))
    have hpow_le : (g : ℝ) ^ (k (Fin.last (s' + 2))) ≤ 2 * (N : ℝ) ^ 2 := by
      have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      have hexp_eq : |((expForm c g k : ℤ) : ℝ)| = (n : ℝ) ^ 2 := by
        rw [← hk_eq, Int.cast_pow, Int.cast_natCast, abs_of_nonneg (sq_nonneg _)]
      have h1 : (1 / 2 : ℝ) * (g : ℝ) ^ (k (Fin.last (s' + 2))) ≤
          (|(c (Fin.last (s' + 2)) : ℝ)| / 2) * (g : ℝ) ^ (k (Fin.last (s' + 2))) := by gcongr
      have h2 : (1 / 2 : ℝ) * (g : ℝ) ^ (k (Fin.last (s' + 2))) ≤ (N : ℝ) ^ 2 :=
        h1.trans (hdom.trans (hexp_eq.le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_N 2)))
      linarith
    have hlog_le : (k (Fin.last (s' + 2)) : ℝ) ≤ (3 / Real.log (g : ℝ)) * Real.log (N : ℝ) := by
      have hlog2_N : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
      have hlog := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Nat.cast_ofNat] at hlog
      rw [show (3 / Real.log (g : ℝ)) * Real.log (N : ℝ) =
        (3 * Real.log (N : ℝ)) / Real.log (g : ℝ) by ring, le_div_iff₀ hlogg_pos]
      linarith [hlog, hlog2_N]
    have hklast_K : k (Fin.last (s' + 2)) ≤ K N := Nat.le_floor hlog_le
    refine Finset.mem_image.mpr ⟨k, (mem_squareExpBox_iff c g (K N) k).mpr
      ⟨fun i ↦ (hk_mono (Fin.le_last i)).trans hklast_K, n, hk_eq.symm⟩,
      nat_sqrt_natAbs_of_sq_eq hk_eq⟩
  have hlarge_card : (S_large.card : ℝ) ≤
      (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ ((s' + 1 + 2 : ℕ) - gammaAlpha α (s' + 1 + 2) + ε) := by
    have h1 : (S_large.card : ℝ) ≤ ((squareExpBox c g (K N)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hlarge_sub).trans Finset.card_image_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      le_trans hlog2_pos.le (Real.log_le_log (by norm_num) (by exact_mod_cast hN2))
    have hK_le : (K N : ℝ) ≤ (3 / Real.log (g : ℝ)) * Real.log (N : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) hlogN_nn)
    have hrpow_le : (K N : ℝ) ^ (e + ε / 2) ≤
        ((3 / Real.log (g : ℝ)) ^ (e + ε / 2)) * (Real.log (N : ℝ)) ^ (e + ε / 2) := by
      have h1' : (K N : ℝ) ^ (e + ε / 2) ≤
          ((3 / Real.log (g : ℝ)) * Real.log (N : ℝ)) ^ (e + ε / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hK_le (by linarith)
      exact h1'.trans_eq (Real.mul_rpow (by positivity) hlogN_nn)
    have hfin := h1.trans (hbox_N.trans hrpow_le)
    have hnorm : ((s' + 1 + 2 : ℕ) : ℝ) - gammaAlpha α (s' + 1 + 2) + ε = e + ε / 2 + ε / 2 := by
      dsimp [e]; ring
    rw [hnorm]
    linarith [hlarge_asympt]
  have hunion : (S.card : ℝ) ≤ (S_small.card : ℝ) + (S_large.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsplit_sub).trans (Finset.card_union_le _ _)
  linarith

/-- Box-independent square-sparsity theorem (Theorem 1.2) parameterized by any
shifted-prime large-factor exponent $\alpha \in [2 / 3, 1)$ satisfying
`Nat.HasShiftedPrimeLargeFactor α`: for any $m \ge 3$, any integer coefficients
$c : \mathrm{Fin}\, m \to \mathbb{Z}$, any integer base $g \ge 2$, and any $\varepsilon > 0$,
eventually as $N \to \infty$ the number of $n \le N$ with $(n^2 : \mathbb{Q}) =
\sum_{i=1}^m c_i g^{k_i}$ for some $k : \mathrm{Fin}\, m \to \mathbb{Z}$ is at most
$(\log N)^{m - \gamma_m(\alpha) + \varepsilon}$. -/
theorem card_square_intPolyExpEq_eventually_le_of_hasShiftedPrimeLargeFactor
    {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ) {g : ℕ} (hg : 2 ≤ g) {α : ℝ}
    (hα0 : 2 / 3 ≤ α) (hα1 : α < 1) (hshift : Nat.HasShiftedPrimeLargeFactor α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N).card : ℝ) ≤
        (Real.log (N : ℝ)) ^ ((m : ℝ) - gammaAlpha α m + ε) := by
  classical
  cases m with
  | zero => omega
  | succ m' =>
    have hm_ge : 3 ≤ m' + 1 := hm
    by_cases hzero : ∃ j : Fin (m' + 1), c j = 0
    · obtain ⟨j, hj⟩ := hzero
      obtain ⟨C, _, hC⟩ := card_intPolyExpEq_le (c ∘ j.succAbove) g
        (by simp : 0 < (Polynomial.X ^ 2 : Polynomial ℤ).natDegree)
      have hev := eventually_const_mul_log_pow_le_log_rpow (by omega : 1 ≤ m' + 1)
        (gammaAlpha_lt_one (by linarith) hα1 hm_ge) hε (C := C)
      filter_upwards [Filter.eventually_ge_atTop 2, hev] with N hN2 hC_asympt
      have hsub : intPolyExpEqFinset (Polynomial.X ^ 2) c g N ⊆
          intPolyExpEqFinset (Polynomial.X ^ 2) (c ∘ j.succAbove) g N := by
        intro n hn
        rcases (mem_intPolyExpEqFinset_iff _ _ _ _ _).mp hn with ⟨hnN, hk⟩
        obtain ⟨k, hkeq⟩ := (hasIntPolyExpEq_iff ..).mp hk
        refine (mem_intPolyExpEqFinset_iff _ _ _ _ _).mpr ⟨hnN, (hasIntPolyExpEq_iff ..).mpr ?_⟩
        rw [Fin.sum_univ_succAbove _ j, hj, Int.cast_zero, zero_mul, zero_add] at hkeq
        exact ⟨k ∘ j.succAbove, hkeq⟩
      have h1 : ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N).card : ℝ) ≤
          ((intPolyExpEqFinset (Polynomial.X ^ 2) (c ∘ j.succAbove) g N).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact h1.trans ((hC N hN2).trans hC_asympt)
    · push Not at hzero
      obtain ⟨Cneg, _, hCneg⟩ := card_square_intPolyExpEq_negExp_le (by omega : 1 ≤ m' + 1) c hg
      have hev_neg := eventually_const_mul_log_pow_le_log_rpow (by omega : 1 ≤ m' + 1)
        (gammaAlpha_lt_one (by linarith) hα1 hm_ge) hε (C := 2 * Cneg)
      have hperm : ∀ σ : Equiv.Perm (Fin (m' + 1)), ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ,
          (∀ n ∈ S, n ≤ N ∧ ∃ k : Fin (m' + 1) → ℕ,
            Monotone k ∧ (n : ℤ) ^ 2 = expForm (c ∘ σ) g k) →
          (S.card : ℝ) ≤
            (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2) :=
        fun σ ↦ card_square_intPolyExpEq_mono_eventually_le hm_ge (c ∘ σ) (fun i ↦ hzero (σ i))
          hg hα0 hα1 hshift (half_pos hε)
      have hev_perm := Filter.eventually_all.mpr hperm
      have hev_pos := eventually_const_mul_log_rpow_le
        (e := ((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2) (half_pos hε)
        (C := 2 * (Nat.factorial (m' + 1) : ℝ))
      filter_upwards [Filter.eventually_ge_atTop 2, hev_neg, hev_perm, hev_pos] with
        N hN2 hneg_asympt hperm_N hpos_asympt
      let S_neg : Finset ℕ := (Finset.range (N + 1)).filter fun n : ℕ ↦
        ∃ k : Fin (m' + 1) → ℤ, ((n : ℤ) ^ 2 : ℚ) =
            ∑ i : Fin (m' + 1), (c i : ℚ) * (g : ℚ) ^ (k i) ∧
          ∃ i : Fin (m' + 1), k i < 0
      let S_pos : Equiv.Perm (Fin (m' + 1)) → Finset ℕ := fun σ ↦
        (Finset.range (N + 1)).filter fun n : ℕ ↦
          ∃ k : Fin (m' + 1) → ℕ, Monotone k ∧ (n : ℤ) ^ 2 = expForm (c ∘ σ) g k
      have hcover : intPolyExpEqFinset (Polynomial.X ^ 2) c g N ⊆
          S_neg ∪ (Finset.univ : Finset (Equiv.Perm (Fin (m' + 1)))).biUnion S_pos := by
        intro n hn
        rcases (mem_intPolyExpEqFinset_iff _ _ _ _ _).mp hn with ⟨hnN, hk⟩
        obtain ⟨k, hk_eq⟩ := (hasIntPolyExpEq_iff ..).mp hk
        have hn_r : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hnN)
        have hpoly : (((Polynomial.X ^ 2).eval (n : ℤ) : ℤ) : ℚ) = ((n : ℤ) ^ 2 : ℚ) := by simp
        rw [hpoly] at hk_eq
        by_cases hneg : ∃ i : Fin (m' + 1), k i < 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn_r, k, hk_eq, hneg⟩)
        · push Not at hneg
          let knat : Fin (m' + 1) → ℕ := fun i ↦ (k i).toNat
          let σ := Tuple.sort knat
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hn_r, knat ∘ σ, Tuple.monotone_sort knat, ?_⟩⟩)
          have hcast : ((n : ℤ) ^ 2 : ℚ) = ((expForm (c ∘ σ) g (knat ∘ σ) : ℤ) : ℚ) := by
            have h1 : ∑ i : Fin (m' + 1), (c i : ℚ) * (g : ℚ) ^ (k i) =
                ∑ i : Fin (m' + 1), (c i : ℚ) * (g : ℚ) ^ (knat i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← zpow_natCast (g : ℚ) (knat i), Int.toNat_of_nonneg (hneg i)]
            rw [hk_eq, h1, expForm_def]
            push_cast
            exact (Equiv.sum_comp σ fun i ↦ (c i : ℚ) * (g : ℚ) ^ (knat i)).symm
          exact Int.cast_injective hcast
      have hSneg_le : (S_neg.card : ℝ) ≤ Cneg * (Real.log (N : ℝ)) ^ (m' + 1 - 1) :=
        hCneg N hN2 S_neg fun n hn ↦ by
          rcases Finset.mem_filter.mp hn with ⟨hn_r, hk⟩
          exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_r), hk⟩
      have hneg_card : (S_neg.card : ℝ) ≤
          (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε) :=
        by linarith [hSneg_le, hneg_asympt]
      have hpos_card :
          (((Finset.univ : Finset (Equiv.Perm (Fin (m' + 1)))).biUnion S_pos).card : ℝ) ≤
            (1 / 2 : ℝ) *
              (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε) := by
        have hbi :
            (((Finset.univ : Finset (Equiv.Perm (Fin (m' + 1)))).biUnion S_pos).card : ℝ) ≤
              ∑ σ : Equiv.Perm (Fin (m' + 1)), ((S_pos σ).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hSpos_le : ∀ σ : Equiv.Perm (Fin (m' + 1)), ((S_pos σ).card : ℝ) ≤
            (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2) := fun σ ↦
          hperm_N σ (S_pos σ) fun n hn ↦ by
            rcases Finset.mem_filter.mp hn with ⟨hn_r, hk⟩
            exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_r), hk⟩
        have hsum : ∑ σ : Equiv.Perm (Fin (m' + 1)), ((S_pos σ).card : ℝ) ≤
            (Nat.factorial (m' + 1) : ℝ) *
              (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2) := by
          calc ∑ σ : Equiv.Perm (Fin (m' + 1)), ((S_pos σ).card : ℝ)
            _ ≤ ∑ _σ : Equiv.Perm (Fin (m' + 1)),
                  (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2) :=
                  Finset.sum_le_sum fun σ _ ↦ hSpos_le σ
            _ = (Fintype.card (Equiv.Perm (Fin (m' + 1))) : ℝ) *
                  (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = (Nat.factorial (m' + 1) : ℝ) *
                  (Real.log (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2) := by
                  simp [Fintype.card_perm, Fintype.card_fin]
        have hnorm : ((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε =
            ((m' + 1 : ℕ) : ℝ) - gammaAlpha α (m' + 1) + ε / 2 + ε / 2 := by ring
        rw [hnorm]; linarith [hbi.trans hsum, hpos_asympt]
      have htot : ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N).card : ℝ) ≤
          (S_neg.card : ℝ) +
            (((Finset.univ : Finset (Equiv.Perm (Fin (m' + 1)))).biUnion S_pos).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      linarith

/-- Square-sparsity main theorem (Theorem 1.2, via
`Nat.bakerHarman_hasShiftedPrimeLargeFactor`): for every $m \ge 3$, integer coefficients
$c_1, \dots, c_m \in \mathbb{Z}$, integer base $g \ge 2$, and $\varepsilon > 0$, eventually as
$N \to \infty$ the number of non-negative integers $n \le N$ for which
$n^2 = \sum_{i=1}^m c_i g^{k_i}$ admits a solution $k_1, \dots, k_m \in \mathbb{Z}$ satisfies
$\#\{n \le N : \dots\} \le (\log N)^{m - \gamma_m + \varepsilon}$. -/
theorem card_square_intPolyExpEq_eventually_le {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ)
    {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N).card : ℝ) ≤
        (Real.log (N : ℝ)) ^ ((m : ℝ) - gammaExp m + ε) := by
  have hmain := card_square_intPolyExpEq_eventually_le_of_hasShiftedPrimeLargeFactor hm c hg
    (α := bakerHarmanAlpha) (by rw [bakerHarmanAlpha_def]; norm_num)
    (by rw [bakerHarmanAlpha_def]; norm_num)
    (by rw [bakerHarmanAlpha_def]; exact Nat.bakerHarman_hasShiftedPrimeLargeFactor_of_le le_rfl) hε
  simpa [gammaAlpha_bakerHarman] using hmain

/-- Positive-integer variant of Theorem 1.2, counting solutions $1 \le n \le N$. -/
theorem card_square_intPolyExpEq_pos_eventually_le {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ)
    {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N ∩ Finset.Icc 1 N).card : ℝ) ≤
        (Real.log (N : ℝ)) ^ ((m : ℝ) - gammaExp m + ε) := by
  filter_upwards [card_square_intPolyExpEq_eventually_le hm c hg hε] with N hN
  have hle : ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N ∩ Finset.Icc 1 N).card : ℝ) ≤
      ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  exact hle.trans hN

end SquareSparsityMain

/-! ### 2. Base-$g$ Digital Sparsity Corollary (Corollary 1.3) -/

section DigitalSparsity

/-- The finite set of integer squares $s < g^K$ (equivalently, when $g \ge 2$, of $g$-ary length
$\le K$) having at most $m$ nonzero digits in base $g$. -/
noncomputable def sparseDigitSquareLEFinset (m g K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (g ^ K)).filter fun s ↦
    (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).countP (· ≠ 0) ≤ m

/-- Definitional unfolding of `sparseDigitSquareLEFinset`. -/
theorem sparseDigitSquareLEFinset_def (m g K : ℕ) :
    sparseDigitSquareLEFinset m g K =
      (by classical exact (Finset.range (g ^ K)).filter fun s ↦
        (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).countP (· ≠ 0) ≤ m) := by rfl

/-- Membership characterization for `sparseDigitSquareLEFinset`. -/
@[grind =]
theorem mem_sparseDigitSquareLEFinset_iff (m g K s : ℕ) :
    s ∈ sparseDigitSquareLEFinset m g K ↔
      s < g ^ K ∧ (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).countP (· ≠ 0) ≤ m := by
  classical simp [sparseDigitSquareLEFinset_def]

/-- Base-$g$ digit-length membership characterization for `sparseDigitSquareLEFinset` when
$g \ge 2$. -/
theorem mem_sparseDigitSquareLEFinset_iff_digits_length {g : ℕ} (hg : 2 ≤ g) (m K s : ℕ) :
    s ∈ sparseDigitSquareLEFinset m g K ↔
      (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).length ≤ K ∧
        (Nat.digits g s).countP (· ≠ 0) ≤ m := by
  rw [mem_sparseDigitSquareLEFinset_iff, Nat.digits_length_le_iff (by omega : 1 < g)]
  tauto

/-- The finite set of integer squares $s$ with $g$-ary expansion of exact length $K$ and at most
$m$ nonzero digits in base $g$ (Corollary 1.3). -/
noncomputable def sparseDigitSquareFinset (m g K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (g ^ K)).filter fun s ↦
    (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).length = K ∧ (Nat.digits g s).countP (· ≠ 0) ≤ m

/-- Definitional unfolding of `sparseDigitSquareFinset`. -/
theorem sparseDigitSquareFinset_def (m g K : ℕ) :
    sparseDigitSquareFinset m g K =
      (by classical exact (Finset.range (g ^ K)).filter fun s ↦
        (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).length = K ∧
          (Nat.digits g s).countP (· ≠ 0) ≤ m) := by rfl

/-- Membership characterization for `sparseDigitSquareFinset`. -/
@[grind =]
theorem mem_sparseDigitSquareFinset_iff (m g K s : ℕ) :
    s ∈ sparseDigitSquareFinset m g K ↔
      s < g ^ K ∧ (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).length = K ∧
        (Nat.digits g s).countP (· ≠ 0) ≤ m := by
  classical simp [sparseDigitSquareFinset_def]

/-- Base-$g$ digit-length membership characterization for `sparseDigitSquareFinset` when
$g \ge 2$ (Corollary 1.3). -/
theorem mem_sparseDigitSquareFinset_iff_digits_length {g : ℕ} (hg : 2 ≤ g) (m K s : ℕ) :
    s ∈ sparseDigitSquareFinset m g K ↔
      (∃ n : ℕ, s = n ^ 2) ∧ (Nat.digits g s).length = K ∧
        (Nat.digits g s).countP (· ≠ 0) ≤ m := by
  rw [mem_sparseDigitSquareFinset_iff]
  constructor
  · rintro ⟨_, hsq, hlen, hcnt⟩; exact ⟨hsq, hlen, hcnt⟩
  · rintro ⟨hsq, hlen, hcnt⟩
    exact ⟨(Nat.digits_length_le_iff (by omega : 1 < g) s).mp hlen.le, hsq, hlen, hcnt⟩

private lemma ofDigits_eq_sum_fin (b : ℕ) :
    ∀ L : List ℕ, Nat.ofDigits b L = ∑ j : Fin L.length, L[j] * b ^ (j : ℕ)
  | [] => by simp
  | d :: tl => by
    rw [Nat.ofDigits_cons, ofDigits_eq_sum_fin b tl]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring

private lemma countP_eq_card_filter_fin (p : ℕ → Bool) :
    ∀ L : List ℕ,
      L.countP p =
        ((Finset.univ : Finset (Fin L.length)).filter fun j : Fin L.length ↦ p L[j]).card
  | [] => by simp
  | x :: xs => by
    rw [List.countP_cons, countP_eq_card_filter_fin p xs, Finset.card_filter, Finset.card_filter]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    cases hpx : p x <;> simp [hpx, Nat.add_comm]

/-- Digital sparsity corollary (`Section 1.3 cor`, $\le K$ digits): for any $m \ge 3$, $g \ge 2$,
and $\varepsilon > 0$, eventually as $K \to \infty$ the number of integer squares with at most $K$
base-$g$ digits and at most $m$ nonzero digits is at most $K^{m - \gamma_m + \varepsilon}$. -/
theorem card_sparseDigitSquareLEFinset_eventually_le {m : ℕ} (hm : 3 ≤ m)
    {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in Filter.atTop,
      ((sparseDigitSquareLEFinset m g K).card : ℝ) ≤ (K : ℝ) ^ ((m : ℝ) - gammaExp m + ε) := by
  classical
  have hg_pos : 0 < g := by omega
  have hev_c : ∀ c : Fin m → Fin g, ∀ᶠ N : ℕ in Filter.atTop,
      ((intPolyExpEqFinset (Polynomial.X ^ 2) (fun i ↦ ((c i : ℕ) : ℤ)) g N).card : ℝ) ≤
        (Real.log (N : ℝ)) ^ ((m : ℝ) - gammaExp m + ε / 2) := fun c ↦
    card_square_intPolyExpEq_eventually_le hm (fun i ↦ ((c i : ℕ) : ℤ)) hg (half_pos hε)
  have hev_all := Filter.eventually_all.mpr hev_c
  have hg_atTop : Filter.Tendsto (fun K : ℕ ↦ g ^ K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun K hK ↦
      Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by omega) hK).trans
        (Nat.pow_le_pow_left hg K))⟩
  have hev_gK : ∀ᶠ K : ℕ in Filter.atTop, ∀ c : Fin m → Fin g,
      ((intPolyExpEqFinset (Polynomial.X ^ 2) (fun i ↦ ((c i : ℕ) : ℤ)) g (g ^ K)).card : ℝ) ≤
        (Real.log ((g ^ K : ℕ) : ℝ)) ^ ((m : ℝ) - gammaExp m + ε / 2) :=
    hg_atTop.eventually hev_all
  set e : ℝ := (m : ℝ) - gammaExp m + ε / 2
  have hγ_lt : gammaExp m < 1 := by
    rw [← gammaAlpha_bakerHarman]
    exact gammaAlpha_lt_one (by rw [bakerHarmanAlpha_def]; norm_num)
      (by rw [bakerHarmanAlpha_def]; norm_num) hm
  have he_nn : 0 ≤ e := by
    have hm_R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [e]; linarith
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  set C₀ : ℝ := (g : ℝ) ^ m * (Real.log (g : ℝ)) ^ e
  have hrpow_atTop : Filter.Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, hev_gK, hrpow_atTop.eventually_ge_atTop C₀] with
    K hK1 hgK hC₀
  have hcover : sparseDigitSquareLEFinset m g K ⊆
      (Finset.univ : Finset (Fin m → Fin g)).biUnion fun c ↦
        (intPolyExpEqFinset (Polynomial.X ^ 2) (fun i ↦ ((c i : ℕ) : ℤ)) g (g ^ K)).image
          (· ^ 2) := by
    intro s hs
    rcases (mem_sparseDigitSquareLEFinset_iff m g K s).mp hs with ⟨hs_lt, ⟨n, rfl⟩, hcnt⟩
    set L : List ℕ := Nat.digits g (n ^ 2)
    set J : Finset (Fin L.length) :=
      (Finset.univ : Finset (Fin L.length)).filter fun j ↦ decide (L[j] ≠ 0)
    have hJ_card : J.card ≤ m := by
      rwa [← countP_eq_card_filter_fin (fun d ↦ decide (d ≠ 0)) L]
    set r : ℕ := J.card
    let emb := J.orderEmbOfFin rfl
    let c : Fin m → Fin g := fun i ↦
      if hi : (i : ℕ) < r then
        ⟨L[emb ⟨i, hi⟩], Nat.digits_lt_base (by omega : 1 < g) (List.getElem_mem _)⟩
      else ⟨0, hg_pos⟩
    let k : Fin m → ℤ := fun i ↦ if hi : (i : ℕ) < r then ((emb ⟨i, hi⟩ : Fin L.length) : ℤ) else 0
    have hn_le : n ≤ g ^ K := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans hs_lt.le
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨n, ?_, rfl⟩⟩
    refine (mem_intPolyExpEqFinset_iff _ _ _ _ _).mpr ⟨hn_le, (hasIntPolyExpEq_iff ..).mpr ⟨k, ?_⟩⟩
    have hsum_split : ∑ i : Fin m, (((c i : ℕ) : ℤ) : ℚ) * (g : ℚ) ^ (k i) =
        ∑ j : Fin r, (L[emb j] : ℚ) * (g : ℚ) ^ ((emb j : Fin L.length) : ℕ) := by
      have hfilt : ∑ i : Fin m, (((c i : ℕ) : ℤ) : ℚ) * (g : ℚ) ^ (k i) =
          ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m ↦ (i : ℕ) < r),
            (((c i : ℕ) : ℤ) : ℚ) * (g : ℚ) ^ (k i) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i : Fin m ↦ (i : ℕ) < r)]
        have hzero : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m ↦ ¬ (i : ℕ) < r),
            (((c i : ℕ) : ℤ) : ℚ) * (g : ℚ) ^ (k i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : ¬ (i : ℕ) < r := (Finset.mem_filter.mp hi).2
          dsimp only [c, k]; simp [hnot]
        rw [hzero, add_zero]
      rw [hfilt]
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Fin.ext (by exact congrArg (Fin.val (n := r)) heq))
        (fun j _ ↦ ⟨⟨j, Nat.lt_of_lt_of_le j.2 hJ_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩)
        fun i hi ↦ ?_
      have hi_lt : (i : ℕ) < r := (Finset.mem_filter.mp hi).2
      dsimp only [c, k]; rw [dite_eq_left hi_lt, dite_eq_left hi_lt, zpow_natCast]; rfl
    have hsum_J : ∑ j : Fin r, (L[emb j] : ℚ) * (g : ℚ) ^ ((emb j : Fin L.length) : ℕ) =
        ∑ j ∈ J, (L[j] : ℚ) * (g : ℚ) ^ (j : ℕ) := by
      have hsm := (Finset.sum_map (Finset.univ : Finset (Fin r)) emb.toEmbedding
        (fun j ↦ (L[j] : ℚ) * (g : ℚ) ^ (j : ℕ))).symm
      rw [Finset.map_orderEmbOfFin_univ] at hsm
      exact hsm
    have hsum_all : ∑ j ∈ J, (L[j] : ℚ) * (g : ℚ) ^ (j : ℕ) =
        ∑ j : Fin L.length, (L[j] : ℚ) * (g : ℚ) ^ (j : ℕ) := by
      refine Finset.sum_subset (Finset.subset_univ J)
        (f := fun j : Fin L.length ↦ (L[j] : ℚ) * (g : ℚ) ^ (j : ℕ)) fun j _ hj_not ↦ ?_
      have hj0 : L[j] = 0 := by
        by_contra hne
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hne⟩)
      simp [hj0]
    have hpoly : (((Polynomial.X ^ 2).eval (n : ℤ) : ℤ) : ℚ) = ((n ^ 2 : ℕ) : ℚ) := by simp
    have hdigits_Q : ((n ^ 2 : ℕ) : ℚ) = ∑ j : Fin L.length, (L[j] : ℚ) * (g : ℚ) ^ (j : ℕ) := by
      have hdigits_eq : n ^ 2 = ∑ j : Fin L.length, L[j] * g ^ (j : ℕ) :=
        (Nat.ofDigits_digits g (n ^ 2)).symm.trans (ofDigits_eq_sum_fin g L)
      exact_mod_cast hdigits_eq
    rw [hpoly, hsum_split, hsum_J, hsum_all, hdigits_Q]
  have hbi : ((sparseDigitSquareLEFinset m g K).card : ℝ) ≤
      ∑ c : Fin m → Fin g,
        ((intPolyExpEqFinset (Polynomial.X ^ 2) (fun i ↦ ((c i : ℕ) : ℤ)) g (g ^ K)).card :
          ℝ) := by
    have h1 : (sparseDigitSquareLEFinset m g K).card ≤
        ∑ c : Fin m → Fin g,
          ((intPolyExpEqFinset (Polynomial.X ^ 2) (fun i ↦ ((c i : ℕ) : ℤ)) g (g ^ K)).image
            (· ^ 2)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast h1.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  have hsum : ∑ c : Fin m → Fin g,
        ((intPolyExpEqFinset (Polynomial.X ^ 2) (fun i ↦ ((c i : ℕ) : ℤ)) g (g ^ K)).card : ℝ) ≤
      (g : ℝ) ^ m * (Real.log ((g ^ K : ℕ) : ℝ)) ^ e := by
    have h1 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hgK c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul] at h1
    exact_mod_cast h1
  have hlog_eq : Real.log ((g ^ K : ℕ) : ℝ) = (K : ℝ) * Real.log (g : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  calc ((sparseDigitSquareLEFinset m g K).card : ℝ)
    _ ≤ (g : ℝ) ^ m * ((K : ℝ) * Real.log (g : ℝ)) ^ e :=
          hbi.trans (hsum.trans_eq (by rw [hlog_eq]))
    _ = C₀ * (K : ℝ) ^ e := by
          rw [Real.mul_rpow hK_pos.le hlogg_pos.le]; dsimp [C₀]; ring
    _ ≤ (K : ℝ) ^ (ε / 2) * (K : ℝ) ^ e := by gcongr
    _ = (K : ℝ) ^ ((m : ℝ) - gammaExp m + ε) := by
          rw [← Real.rpow_add hK_pos]; congr 1; dsimp [e]; ring

/-- Digital sparsity corollary (`Section 1.3 cor`, exact length $K$): for any $m \ge 3$, $g \ge 2$,
and $\varepsilon > 0$, eventually as $K \to \infty$ the number of integer squares with $g$-ary
expansion of length $K$ and at most $m$ nonzero digits is at most
$K^{m - \gamma_m + \varepsilon}$. -/
theorem card_sparseDigitSquareFinset_eventually_le {m : ℕ} (hm : 3 ≤ m)
    {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in Filter.atTop,
      ((sparseDigitSquareFinset m g K).card : ℝ) ≤ (K : ℝ) ^ ((m : ℝ) - gammaExp m + ε) := by
  filter_upwards [card_sparseDigitSquareLEFinset_eventually_le hm hg hε] with K hK
  have hsub : sparseDigitSquareFinset m g K ⊆ sparseDigitSquareLEFinset m g K := fun s hs ↦ by
    rcases (mem_sparseDigitSquareFinset_iff m g K s).mp hs with ⟨hlt, hsq, _, hcnt⟩
    exact (mem_sparseDigitSquareLEFinset_iff m g K s).mpr ⟨hlt, hsq, hcnt⟩
  have hle : ((sparseDigitSquareFinset m g K).card : ℝ) ≤
      ((sparseDigitSquareLEFinset m g K).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact hle.trans hK

end DigitalSparsity

/-! ### 3. Lower Bounds, Coefficient-Sum Counterexample, and `m = 2` Tightness -/

section LowerBoundsAndSharpness

private lemma sum_pow_range_lt {g : ℕ} (hg : 2 ≤ g) :
    ∀ M : ℕ, ∑ a ∈ Finset.range M, g ^ a < g ^ M
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := sum_pow_range_lt hg M
    have hmul : 2 * g ^ M ≤ g * g ^ M := Nat.mul_le_mul_right _ hg
    omega

private lemma sum_pow_lt_of_mem_notMem {g M : ℕ} (hg : 2 ≤ g) {A₁ A₂ : Finset ℕ}
    (h1 : M ∈ A₁) (h2 : M ∉ A₂) (hagree : ∀ a : ℕ, M < a → (a ∈ A₁ ↔ a ∈ A₂)) :
    ∑ a ∈ A₂, g ^ a < ∑ a ∈ A₁, g ^ a := by
  have hhi : ∑ a ∈ A₁.filter (M < ·), g ^ a = ∑ a ∈ A₂.filter (M < ·), g ^ a := by
    congr 1; ext a; simp only [Finset.mem_filter]
    exact ⟨fun ⟨ha, hMa⟩ ↦ ⟨(hagree a hMa).mp ha, hMa⟩,
      fun ⟨ha, hMa⟩ ↦ ⟨(hagree a hMa).mpr ha, hMa⟩⟩
  have hsplit₁ := Finset.sum_filter_add_sum_filter_not A₁ (M < ·) (fun a ↦ g ^ a)
  have hsplit₂ := Finset.sum_filter_add_sum_filter_not A₂ (M < ·) (fun a ↦ g ^ a)
  have hlo₁ : g ^ M ≤ ∑ a ∈ A₁.filter (fun a ↦ ¬ M < a), g ^ a :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨h1, by omega⟩)
  have hlo₂ : ∑ a ∈ A₂.filter (fun a ↦ ¬ M < a), g ^ a < g ^ M := by
    have hsub : A₂.filter (fun a ↦ ¬ M < a) ⊆ Finset.range M := fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨ha₂, hle⟩
      exact Finset.mem_range.mpr (by have hne : a ≠ M := fun heq ↦ h2 (heq ▸ ha₂); omega)
    exact (Finset.sum_le_sum_of_subset hsub).trans_lt (sum_pow_range_lt hg M)
  omega

private lemma sum_pow_inj_finset {g : ℕ} (hg : 2 ≤ g) {A₁ A₂ : Finset ℕ}
    (heq : ∑ a ∈ A₁, g ^ a = ∑ a ∈ A₂, g ^ a) : A₁ = A₂ := by
  by_contra hne
  set D : Finset ℕ := (A₁ \ A₂) ∪ (A₂ \ A₁)
  have hD : D.Nonempty := by
    by_contra hD_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hD_empty
    exact hne (Finset.Subset.antisymm hD_empty.1 hD_empty.2)
  set M := D.max' hD
  have hM_mem : M ∈ D := Finset.max'_mem D hD
  have hagree : ∀ a : ℕ, M < a → (a ∈ A₁ ↔ a ∈ A₂) := fun a ha ↦ by
    have ha_not : a ∉ D := fun hmem ↦ by linarith [Finset.le_max' D a hmem]
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at ha_not
    exact ⟨ha_not.1, ha_not.2⟩
  rcases Finset.mem_union.mp hM_mem with h1 | h2
  · rcases Finset.mem_sdiff.mp h1 with ⟨hM1, hM2⟩
    have hlt := sum_pow_lt_of_mem_notMem hg hM1 hM2 hagree; omega
  · rcases Finset.mem_sdiff.mp h2 with ⟨hM2, hM1⟩
    have hlt := sum_pow_lt_of_mem_notMem hg hM2 hM1 fun a ha ↦ (hagree a ha).symm; omega

private lemma upperTri_card_and_sum (s : ℕ) :
    let P := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 ≤ p.2
    P.card = s * (s + 1) / 2 ∧ ∑ p ∈ P, (if p.1 = p.2 then (1 : ℤ) else 2) = (s : ℤ) ^ 2 := by
  dsimp only
  set P := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 ≤ p.2
  set D := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 = p.2
  set L := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 < p.2
  have hD : D.card = s := by
    have heq : D = (Finset.univ : Finset (Fin s)).image (fun i ↦ (i, i)) := by
      ext ⟨a, b⟩; simp [D, eq_comm]
    rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ,
      Fintype.card_fin]
  have hunion : P ∪ P.image Prod.swap = Finset.univ := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (le_total a b).imp id fun h ↦ ⟨b, a, h, rfl⟩⟩
  have hinter : P ∩ P.image Prod.swap = D := by
    ext ⟨a, b⟩
    simp only [P, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
    exact ⟨fun ⟨h1, x, y, h2, hxy⟩ ↦
      le_antisymm h1 ((Prod.mk.inj hxy).1 ▸ (Prod.mk.inj hxy).2 ▸ h2),
      fun heq ↦ ⟨heq.le, b, a, heq.symm.le, by cases heq; rfl⟩⟩
  have hcard := Finset.card_union_add_card_inter P (P.image Prod.swap)
  rw [hunion, hinter, Finset.card_image_of_injective P Prod.swap_injective, hD,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have hP2 : 2 * P.card = s * (s + 1) := by nlinarith
  have hP_card : P.card = s * (s + 1) / 2 := by rw [← hP2]; omega
  refine ⟨hP_card, ?_⟩
  have hP_split : P = D ∪ L := by
    ext p; simp only [P, D, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_iff_eq_or_lt
  have hP_disj : Disjoint D L := Finset.disjoint_filter.mpr fun p _ heq hlt ↦ absurd heq hlt.ne
  have hDL : D.card + L.card = P.card := by
    rw [← Finset.card_union_of_disjoint hP_disj, ← hP_split]
  have hsumD : ∑ p ∈ D, (if p.1 = p.2 then (1 : ℤ) else 2) = (D.card : ℤ) := by
    calc ∑ p ∈ D, (if p.1 = p.2 then (1 : ℤ) else 2)
      _ = ∑ _p ∈ D, (1 : ℤ) :=
            Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2
      _ = (D.card : ℤ) := by simp
  have hsumL : ∑ p ∈ L, (if p.1 = p.2 then (1 : ℤ) else 2) = 2 * (L.card : ℤ) := by
    calc ∑ p ∈ L, (if p.1 = p.2 then (1 : ℤ) else 2)
      _ = ∑ _p ∈ L, (2 : ℤ) :=
            Finset.sum_congr rfl fun p hp ↦ ite_eq_right (Finset.mem_filter.mp hp).2.ne
      _ = 2 * (L.card : ℤ) := by simp [mul_comm]
  rw [hP_split, Finset.sum_union hP_disj, hsumD, hsumL]
  have hs_le : s ≤ s * (s + 1) := Nat.le_mul_of_pos_right s (Nat.succ_pos s)
  have hnat : D.card + 2 * L.card = s ^ 2 := by
    calc D.card + 2 * L.card = 2 * P.card - s := by omega
      _ = s * (s + 1) - s := by rw [hP2]
      _ = s ^ 2 := by rw [Nat.mul_add, mul_one, Nat.add_sub_cancel, sq]
  exact_mod_cast hnat

private lemma sq_sum_eq_upperTri {s g : ℕ} (a : Fin s → ℕ) :
    ((∑ i : Fin s, (g : ℤ) ^ (a i)) ^ 2) =
      ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p ↦ p.1 ≤ p.2),
        (if p.1 = p.2 then (1 : ℤ) else 2) * (g : ℤ) ^ (a p.1 + a p.2) := by
  set D := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 = p.2
  set L := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 < p.2
  set R := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.2 < p.1
  set P := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 ≤ p.2
  have hP_split : P = D ∪ L := by
    ext p; simp only [P, D, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_iff_eq_or_lt
  have hP_disj : Disjoint D L := Finset.disjoint_filter.mpr fun p _ heq hlt ↦ absurd heq hlt.ne
  have hU_split : (Finset.univ : Finset (Fin s × Fin s)) = P ∪ R := by
    ext p; simp only [P, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ le_or_gt p.1 p.2, fun _ ↦ trivial⟩
  have hU_disj : Disjoint P R := Finset.disjoint_filter.mpr fun p _ hle hlt ↦ not_le.mpr hlt hle
  have hR_eq : R = L.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [R, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk]
    exact ⟨fun h ↦ ⟨b, a, h, rfl⟩,
      fun ⟨x, y, h, hxy⟩ ↦ (Prod.mk.inj hxy).2 ▸ (Prod.mk.inj hxy).1 ▸ h⟩
  have hsum_R : ∑ p ∈ R, (g : ℤ) ^ (a p.1 + a p.2) = ∑ p ∈ L, (g : ℤ) ^ (a p.1 + a p.2) := by
    rw [hR_eq, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [add_comm]
  have hsq_prod : (∑ i : Fin s, (g : ℤ) ^ (a i)) ^ 2 =
      ∑ p : Fin s × Fin s, (g : ℤ) ^ (a p.1 + a p.2) := by
    rw [sq, Finset.sum_mul_sum]
    calc ∑ i : Fin s, ∑ j : Fin s, (g : ℤ) ^ (a i) * (g : ℤ) ^ (a j)
      _ = ∑ i : Fin s, ∑ j : Fin s, (g : ℤ) ^ (a i + a j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]
      _ = ∑ p : Fin s × Fin s, (g : ℤ) ^ (a p.1 + a p.2) :=
            (Fintype.sum_prod_type' (fun i j ↦ (g : ℤ) ^ (a i + a j))).symm
  rw [hsq_prod, hU_split, Finset.sum_union hU_disj, hsum_R, hP_split, Finset.sum_union hP_disj,
    Finset.sum_union hP_disj]
  have hD_term : ∑ p ∈ D, (if p.1 = p.2 then (1 : ℤ) else 2) * (g : ℤ) ^ (a p.1 + a p.2) =
      ∑ p ∈ D, (g : ℤ) ^ (a p.1 + a p.2) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [ite_eq_left (Finset.mem_filter.mp hp).2, one_mul]
  have hL_term : ∑ p ∈ L, (if p.1 = p.2 then (1 : ℤ) else 2) * (g : ℤ) ^ (a p.1 + a p.2) =
      2 * ∑ p ∈ L, (g : ℤ) ^ (a p.1 + a p.2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [ite_eq_right (Finset.mem_filter.mp hp).2.ne]
  rw [hD_term, hL_term]; ring

/-- Corrected Section 1.3 lower bound: for any $m, s \in \mathbb{N}$ with $s(s + 1) / 2 \le m$ and
any base $g \ge 2$, there exist $t \le m$, positive integer coefficients $c_1, \dots, c_t > 0$
with $\sum_{i=1}^t c_i = s^2$, and a constant $C_0 > 0$ such that eventually as $N \to \infty$,
$C_0 (\log N)^s \le \#\{n \le N : n^2 = \sum_{i=1}^t c_i g^{k_i} \text{ for some }
k_1, \dots, k_t \in \mathbb{Z}\}$. (In particular, for $s \ge 2$ one has $\sum c_i = s^2 >
s(s + 1) / 2$, correcting the literal $\sum c_i \le s(s + 1) / 2$ bound stated in Section 1.3.) -/
theorem exists_card_square_intPolyExpEq_ge_rpow {m s g : ℕ} (hs : s * (s + 1) / 2 ≤ m)
    (hg : 2 ≤ g) :
    ∃ t ≤ m, ∃ c : Fin t → ℤ, (∀ i, 0 < c i) ∧ ∑ i : Fin t, c i = (s : ℤ) ^ 2 ∧
      ∃ C₀ > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
        C₀ * (Real.log (N : ℝ)) ^ s ≤
          ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N).card : ℝ) := by
  classical
  cases s with
  | zero =>
    refine ⟨0, Nat.zero_le m, Fin.elim0, fun i ↦ Fin.elim0 i, by simp, 1, one_pos, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hmem : 0 ∈ intPolyExpEqFinset (Polynomial.X ^ 2) Fin.elim0 g N :=
      (mem_intPolyExpEqFinset_iff _ _ _ _ _).mpr
        ⟨Nat.zero_le N, (hasIntPolyExpEq_iff ..).mpr ⟨Fin.elim0, by simp⟩⟩
    have hpos : (1 : ℝ) ≤ ((intPolyExpEqFinset (Polynomial.X ^ 2) Fin.elim0 g N).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, hmem⟩
    simpa using hpos
  | succ s₀ =>
    set s : ℕ := s₀ + 1
    have hs1 : 1 ≤ s := Nat.succ_pos s₀
    set P : Finset (Fin s × Fin s) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
    obtain ⟨hP_card, hP_sum⟩ := upperTri_card_and_sum s
    set t : ℕ := s * (s + 1) / 2
    let e : Fin t ≃ {x : Fin s × Fin s // x ∈ P} :=
      (Fin.castOrderIso hP_card).toEquiv.symm.trans (Finset.equivFin P).symm
    let c : Fin t → ℤ := fun j ↦ if (e j).1.1 = (e j).1.2 then 1 else 2
    have hc_pos : ∀ j, 0 < c j := fun j ↦ by dsimp [c]; split_ifs <;> omega
    have hc_sum : ∑ j : Fin t, c j = (s : ℤ) ^ 2 := by
      rw [← hP_sum, ← Finset.sum_coe_sort P, ← e.sum_comp]
    have hg_lt : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
    have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_lt
    let H : ℕ → ℕ := fun N ↦ ⌊Real.log ((N : ℝ) / (s : ℝ) ^ 2) / (2 * Real.log (g : ℝ))⌋₊
    set C₀ : ℝ := (1 / (4 * Real.log (g : ℝ))) ^ s / (Nat.factorial s : ℝ)
    refine ⟨t, hs, c, hc_pos, hc_sum, C₀, by positivity, ?_⟩
    set B_thresh : ℝ := 2 * (Real.log ((s : ℝ) ^ 2) + 2 * (s : ℝ) * (2 * Real.log (g : ℝ)))
    have hlog_atTop : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop (max 1 (s ^ 2)),
      hlog_atTop.eventually_ge_atTop (max 0 B_thresh)] with N hNs hlogB
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hNs
    have hs2_N : s ^ 2 ≤ N := le_trans (le_max_right _ _) hNs
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    have hs2_leR : (s : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hs2_N
    have hdiv_ge1 : 1 ≤ (N : ℝ) / (s : ℝ) ^ 2 := (one_le_div (sq_pos_of_pos hs_posR)).mpr hs2_leR
    have hH_ge : (1 / (4 * Real.log (g : ℝ))) * Real.log (N : ℝ) + (s : ℝ) - 1 ≤ (H N : ℝ) := by
      have hB : B_thresh ≤ Real.log (N : ℝ) := (le_max_right 0 B_thresh).trans hlogB
      dsimp only [B_thresh] at hB
      have hnn : 0 ≤ (s : ℝ) * (2 * Real.log (g : ℝ)) :=
        mul_nonneg hs_posR.le (mul_nonneg zero_le_two hlogg_pos.le)
      have hle_prod : (s : ℝ) * (2 * Real.log (g : ℝ)) ≤ 2 * (s : ℝ) * (2 * Real.log (g : ℝ)) := by
        nlinarith
      have hlog_diff : (1 / 2 : ℝ) * Real.log (N : ℝ) + (s : ℝ) * (2 * Real.log (g : ℝ)) ≤
          Real.log ((N : ℝ) / (s : ℝ) ^ 2) := by
        rw [Real.log_div hN_pos.ne' (sq_pos_of_pos hs_posR).ne']; linarith [hle_prod]
      have hdiv_ge : (1 / (4 * Real.log (g : ℝ))) * Real.log (N : ℝ) + (s : ℝ) ≤
          Real.log ((N : ℝ) / (s : ℝ) ^ 2) / (2 * Real.log (g : ℝ)) := by
        calc (1 / (4 * Real.log (g : ℝ))) * Real.log (N : ℝ) + (s : ℝ)
          _ = ((1 / 2 : ℝ) * Real.log (N : ℝ) + (s : ℝ) * (2 * Real.log (g : ℝ))) /
                (2 * Real.log (g : ℝ)) := by field_simp [hlogg_pos.ne']; ring
          _ ≤ Real.log ((N : ℝ) / (s : ℝ) ^ 2) / (2 * Real.log (g : ℝ)) :=
                div_le_div_of_nonneg_right hlog_diff (by positivity)
      linarith [Nat.sub_one_lt_floor (Real.log ((N : ℝ) / (s : ℝ) ^ 2) / (2 * Real.log (g : ℝ)))]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := (le_max_left 0 B_thresh).trans hlogB
    have hs_le_H1 : s ≤ H N + 1 := by
      have hpos0 : 0 ≤ (1 / (4 * Real.log (g : ℝ))) * Real.log (N : ℝ) := by positivity
      have h1 : (s : ℝ) ≤ (H N : ℝ) + 1 := by linarith
      exact_mod_cast h1
    have hchoose_ge : C₀ * (Real.log (N : ℝ)) ^ s ≤ (((H N + 1).choose s : ℕ) : ℝ) := by
      have hdesc : (H N + 1 - s) ^ s ≤ (H N + 1).descFactorial s := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (H N + 1 - s) ^ s = ∏ _i ∈ Finset.range s, (H N + 1 - s) := by simp
          _ ≤ ∏ i ∈ Finset.range s, (H N + 1 - i) :=
                Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega
      have hchoose_nat : (H N + 1 - s) ^ s ≤ Nat.factorial s * (H N + 1).choose s := by
        rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc; exact hdesc
      have hcast : ((H N + 1 : ℕ) : ℝ) - (s : ℝ) = ((H N + 1 - s : ℕ) : ℝ) := by
        rw [Nat.cast_sub hs_le_H1]
      have hbase : (1 / (4 * Real.log (g : ℝ))) * Real.log (N : ℝ) ≤ ((H N + 1 - s : ℕ) : ℝ) := by
        push_cast at hcast; linarith
      have hpow : ((1 / (4 * Real.log (g : ℝ))) * Real.log (N : ℝ)) ^ s ≤
          ((H N + 1 - s : ℕ) : ℝ) ^ s :=
        pow_le_pow_left₀ (by positivity) hbase s
      have hchoose_R : ((H N + 1 - s : ℕ) : ℝ) ^ s ≤
          (Nat.factorial s : ℝ) * (((H N + 1).choose s : ℕ) : ℝ) := by exact_mod_cast hchoose_nat
      rw [mul_pow] at hpow
      have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by positivity
      calc C₀ * (Real.log (N : ℝ)) ^ s
        _ = ((1 / (4 * Real.log (g : ℝ))) ^ s * (Real.log (N : ℝ)) ^ s) /
              (Nat.factorial s : ℝ) := by dsimp [C₀]; ring
        _ ≤ ((Nat.factorial s : ℝ) * (((H N + 1).choose s : ℕ) : ℝ)) / (Nat.factorial s : ℝ) :=
              div_le_div_of_nonneg_right (hpow.trans hchoose_R) hfact_pos.le
        _ = (((H N + 1).choose s : ℕ) : ℝ) := mul_div_cancel_left₀ _ hfact_pos.ne'
    let Psets := (Finset.range (H N + 1)).powersetCard s
    have hmaps : Set.MapsTo (fun A : Finset ℕ ↦ ∑ a ∈ A, g ^ a) (Psets : Set (Finset ℕ))
        ((intPolyExpEqFinset (Polynomial.X ^ 2) c g N : Finset ℕ) : Set ℕ) := by
      intro A hA
      rcases Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA) with ⟨hA_sub, hA_card⟩
      set n : ℕ := ∑ a ∈ A, g ^ a
      have hn_le_N : n ≤ N := by
        have hH_pow : (g : ℝ) ^ (H N) ≤ Real.sqrt (N : ℝ) / (s : ℝ) := by
          have hH_le : (H N : ℝ) ≤ Real.log ((N : ℝ) / (s : ℝ) ^ 2) / (2 * Real.log (g : ℝ)) :=
            Nat.floor_le (div_nonneg (Real.log_nonneg hdiv_ge1) (by positivity))
          calc (g : ℝ) ^ (H N)
            _ = Real.exp ((H N : ℝ) * Real.log (g : ℝ)) := by
                  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (g : ℝ)),
                    mul_comm]
            _ ≤ Real.exp ((Real.log ((N : ℝ) / (s : ℝ) ^ 2) / (2 * Real.log (g : ℝ))) *
                  Real.log (g : ℝ)) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hH_le hlogg_pos.le)
            _ = Real.exp ((1 / 2 : ℝ) * Real.log ((N : ℝ) / (s : ℝ) ^ 2)) := by
                  congr 1; field_simp [hlogg_pos.ne']
            _ = Real.sqrt ((N : ℝ) / (s : ℝ) ^ 2) := by
                  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
            _ = Real.sqrt (N : ℝ) / (s : ℝ) := by
                  rw [Real.sqrt_div hN_pos.le, Real.sqrt_sq hs_posR.le]
        have hn_R : (n : ℝ) ≤ (s : ℝ) * (g : ℝ) ^ (H N) := by
          dsimp [n]; push_cast
          calc ∑ a ∈ A, (g : ℝ) ^ a
            _ ≤ ∑ _a ∈ A, (g : ℝ) ^ (H N) := Finset.sum_le_sum fun a ha ↦
                  pow_le_pow_right₀ (by linarith)
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA_sub ha)))
            _ = (s : ℝ) * (g : ℝ) ^ (H N) := by rw [Finset.sum_const, hA_card, nsmul_eq_mul]
        have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          rw [Real.sqrt_le_left hN_pos.le]
          have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          nlinarith
        have hle_R : (n : ℝ) ≤ (N : ℝ) := calc
          (n : ℝ) ≤ (s : ℝ) * (Real.sqrt (N : ℝ) / (s : ℝ)) :=
                hn_R.trans (mul_le_mul_of_nonneg_left hH_pow hs_posR.le)
          _ = Real.sqrt (N : ℝ) := mul_div_cancel₀ _ hs_posR.ne'
          _ ≤ (N : ℝ) := hsqrt_le
        exact_mod_cast hle_R
      refine Finset.mem_coe.mpr ((mem_intPolyExpEqFinset_iff _ _ _ _ _).mpr ⟨hn_le_N,
        (hasIntPolyExpEq_iff ..).mpr ?_⟩)
      let emb := A.orderEmbOfFin hA_card
      refine ⟨fun j ↦ ((emb (e j).1.1 + emb (e j).1.2 : ℕ) : ℤ), ?_⟩
      have hn_eq : (n : ℤ) = ∑ i : Fin s, (g : ℤ) ^ (emb i) := by
        calc (n : ℤ) = ∑ a ∈ A, (g : ℤ) ^ a := by dsimp [n]; push_cast; rfl
          _ = ∑ a ∈ (Finset.univ : Finset (Fin s)).map emb.toEmbedding, (g : ℤ) ^ a := by
                rw [Finset.map_orderEmbOfFin_univ]
          _ = ∑ i : Fin s, (g : ℤ) ^ (emb i) := Finset.sum_map _ _ _
      have hsq : ((Polynomial.X ^ 2).eval (n : ℤ) : ℤ) =
          ∑ j : Fin t, c j * (g : ℤ) ^ (emb (e j).1.1 + emb (e j).1.2) := by
        simp only [Polynomial.eval_pow, Polynomial.eval_X]
        rw [hn_eq, sq_sum_eq_upperTri (fun i ↦ emb i), ← Finset.sum_coe_sort P, ← e.sum_comp]
      have hcast := congrArg (Int.cast (R := ℚ)) hsq
      push_cast at hcast
      refine hcast.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [zpow_natCast]
    have hcard_le : (H N + 1).choose s ≤ (intPolyExpEqFinset (Polynomial.X ^ 2) c g N).card := by
      have hch : Psets.card = (H N + 1).choose s := by simp [Psets]
      rw [← hch]
      exact Finset.card_le_card_of_injOn (fun A : Finset ℕ ↦ ∑ a ∈ A, g ^ a) hmaps
        (fun _ _ _ _ h ↦ sum_pow_inj_finset hg h)
    exact hchoose_ge.trans (by exact_mod_cast hcard_le)

private lemma pos_coeff_five_zpow_nonneg {t : ℕ} {c : Fin t → ℤ} (hc : ∀ i, 0 < c i)
    (hsum : ∑ i : Fin t, c i ≤ 3) {n : ℕ} {k : Fin t → ℤ}
    (hk : ((n : ℤ) ^ 2 : ℚ) = ∑ i : Fin t, (c i : ℚ) * (5 : ℚ) ^ (k i)) :
    ∀ i : Fin t, 0 ≤ k i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i₀, hi₀⟩ := hneg
  set mmin : ℤ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ k
  obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_inf' ⟨i₀, Finset.mem_univ i₀⟩ k
  have hm_lt : mmin < 0 := (Finset.inf'_le k (Finset.mem_univ i₀)).trans_lt hi₀
  set a : ℕ := (-mmin).toNat
  have ha_pos : 1 ≤ a := by omega
  have ha_eq : (a : ℤ) = -mmin := Int.toNat_of_nonneg (by omega)
  have hshift_nn : ∀ i : Fin t, 0 ≤ k i + (a : ℤ) := fun i ↦ by
    have := Finset.inf'_le k (Finset.mem_univ i); omega
  have hj0 : k j + (a : ℤ) = 0 := by omega
  have hmulQ : (((n : ℤ) ^ 2 * (5 : ℤ) ^ a : ℤ) : ℚ) =
      ((∑ i : Fin t, c i * (5 : ℤ) ^ (k i + (a : ℤ)).toNat : ℤ) : ℚ) := by
    have h1 := congrArg (· * (5 : ℚ) ^ (a : ℤ)) hk
    rw [Finset.sum_mul] at h1
    push_cast at h1 ⊢
    rw [← zpow_natCast (5 : ℚ) a, h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (5 : ℚ) ≠ 0), ← zpow_natCast (5 : ℚ),
      Int.toNat_of_nonneg (hshift_nn i)]
  have hmulZ : (n : ℤ) ^ 2 * (5 : ℤ) ^ a =
      ∑ i : Fin t, c i * (5 : ℤ) ^ (k i + (a : ℤ)).toNat := Int.cast_injective hmulQ
  set Z := Finset.univ.filter fun i : Fin t ↦ (k i + (a : ℤ)).toNat = 0
  have hdvd_lhs : (5 : ℤ) ∣ (n : ℤ) ^ 2 * (5 : ℤ) ^ a :=
    dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
  have hdvd_nz : (5 : ℤ) ∣ ∑ i ∈ Finset.univ \ Z, c i * (5 : ℤ) ^ (k i + (a : ℤ)).toNat := by
    refine Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right ?_ _
    have hne0 : (k i + (a : ℤ)).toNat ≠ 0 := by
      have := (Finset.mem_sdiff.mp hi).2; simpa [Z] using this
    exact dvd_pow_self 5 hne0
  have hsplit : ∑ i : Fin t, c i * (5 : ℤ) ^ (k i + (a : ℤ)).toNat =
      (∑ i ∈ Z, c i) + ∑ i ∈ Finset.univ \ Z, c i * (5 : ℤ) ^ (k i + (a : ℤ)).toNat := by
    rw [← Finset.sum_add_sum_compl Z (fun i ↦ c i * (5 : ℤ) ^ (k i + (a : ℤ)).toNat)]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, pow_zero, mul_one]
  have hdvd_Z : (5 : ℤ) ∣ ∑ i ∈ Z, c i := by
    have heqZ : ∑ i ∈ Z, c i =
        (n : ℤ) ^ 2 * (5 : ℤ) ^ a -
          ∑ i ∈ Finset.univ \ Z, c i * (5 : ℤ) ^ (k i + (a : ℤ)).toNat := by linarith
    rw [heqZ]; exact dvd_sub hdvd_lhs hdvd_nz
  have hj_Z : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hZ_lo : 1 ≤ ∑ i ∈ Z, c i :=
    le_trans (hc j) (Finset.single_le_sum (fun i _ ↦ (hc i).le) hj_Z)
  have hZ_hi : ∑ i ∈ Z, c i ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
      fun i _ _ ↦ (hc i).le).trans hsum
  obtain ⟨q, hq⟩ := hdvd_Z
  omega

/-- Counterexample refuting the literal Section 1.3 inequality $c_1 + \cdots + c_t \le s(s + 1)/2$
at $m = 3, g = 5$ (where the maximal $s$ with $s(s + 1) / 2 \le 3$ is $s = 2$): for every $t \le 3$,
every positive tuple $c : \mathrm{Fin}\, t \to \mathbb{Z}$ with $\sum_{i=1}^t c_i \le 3$, and every
$C_0 > 0$, the number of $n \le N$ satisfying $n^2 = \sum_{i=1}^t c_i 5^{k_i}$ is strictly less
than $C_0 (\log N)^2$ for all sufficiently large $N$. -/
theorem counterexample_lower_bound_coeff_sum_le :
    2 * (2 + 1) / 2 ≤ 3 ∧ 3 < (2 + 1) * (2 + 2) / 2 ∧
      ∀ {t : ℕ}, t ≤ 3 → ∀ c : Fin t → ℤ, (∀ i, 0 < c i) → (∑ i : Fin t, c i ≤ 3) →
        ∀ {C₀ : ℝ}, 0 < C₀ →
          ∀ᶠ N : ℕ in Filter.atTop,
            ((intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N).card : ℝ) <
              C₀ * (Real.log (N : ℝ)) ^ 2 := by
  refine ⟨by decide, by decide, fun {t} ht c hc_pos hc_sum {C₀} hC₀ ↦ ?_⟩
  by_cases hsum1 : ∑ i : Fin t, c i ≤ 1
  · have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlog_atTop : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 3,
      hlog_atTop.eventually_gt_atTop ((2 / Real.log 5 + 1) / C₀)] with N hN3 hlog_big
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      lt_of_lt_of_le (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN3 : (3 : ℝ) ≤ (N : ℝ)))
    have hcard_le : ((intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N).card : ℝ) ≤
        2 * Real.log (N : ℝ) / Real.log 5 + 1 := by
      cases t with
      | zero =>
        have h1 : (intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ ↦ ?_
          obtain ⟨_, hk₁⟩ := (hasIntPolyExpEq_iff ..).mp
            ((mem_intPolyExpEqFinset_iff _ _ _ _ _).mp hn₁).2
          obtain ⟨_, hk₂⟩ := (hasIntPolyExpEq_iff ..).mp
            ((mem_intPolyExpEqFinset_iff _ _ _ _ _).mp hn₂).2
          simp only [Polynomial.eval_pow, Polynomial.eval_X, Finset.univ_eq_empty,
            Finset.sum_empty] at hk₁ hk₂
          have h1Q : (n₁ : ℚ) ^ 2 = 0 := by simpa using hk₁
          have h2Q : (n₂ : ℚ) ^ 2 = 0 := by simpa using hk₂
          have hn₁0 : n₁ = 0 := by exact_mod_cast sq_eq_zero_iff.mp h1Q
          have hn₂0 : n₂ = 0 := by exact_mod_cast sq_eq_zero_iff.mp h2Q
          exact hn₁0.trans hn₂0.symm
        have h1R : ((intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N).card : ℝ) ≤ 1 := by
          exact_mod_cast h1
        have hnn : 0 ≤ 2 * Real.log (N : ℝ) / Real.log 5 := by positivity
        linarith
      | succ t₀ =>
        have ht0 : t₀ = 0 := by
          have : ((t₀ + 1 : ℕ) : ℤ) ≤ ∑ i : Fin (t₀ + 1), c i := by
            calc ((t₀ + 1 : ℕ) : ℤ) = ∑ _i : Fin (t₀ + 1), (1 : ℤ) := by simp
              _ ≤ ∑ i : Fin (t₀ + 1), c i := Finset.sum_le_sum fun i _ ↦ hc_pos i
          omega
        subst ht0
        have hc0 : c 0 = 1 := by
          have h1 := hc_pos 0
          rw [Fin.sum_univ_one] at hsum1; omega
        have hsq_eq : ∀ {m : ℕ} {k : Fin 1 → ℤ},
            (((Polynomial.X ^ 2 : Polynomial ℤ).eval (m : ℤ) : ℤ) : ℚ) =
              ∑ i : Fin 1, (c i : ℚ) * (5 : ℚ) ^ (k i) →
            m ^ 2 = 5 ^ (k 0).toNat := by
          intro m k hm_eq
          simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm_eq
          have hk0 : 0 ≤ k 0 := (pos_coeff_five_zpow_nonneg hc_pos hc_sum hm_eq) 0
          have hcast : ((m ^ 2 : ℕ) : ℚ) = ((5 ^ (k 0).toNat : ℕ) : ℚ) := by
            push_cast
            have hm_Q : (m : ℚ) ^ 2 = ∑ i : Fin 1, (c i : ℚ) * (5 : ℚ) ^ (k i) := by
              simpa using hm_eq
            rw [hm_Q, Fin.sum_univ_one, hc0, Int.cast_one, one_mul,
              ← zpow_natCast (5 : ℚ), Int.toNat_of_nonneg hk0]
          exact_mod_cast hcast
        let M := ⌊2 * Real.log (N : ℝ) / Real.log 5⌋₊
        have hmaps : Set.MapsTo (fun n : ℕ ↦ Nat.log 5 (n ^ 2))
            ((intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N : Finset ℕ) : Set ℕ)
            ((Finset.range (M + 1) : Finset ℕ) : Set ℕ) := by
          intro n hn
          rcases (mem_intPolyExpEqFinset_iff _ _ _ _ _).mp (Finset.mem_coe.mp hn) with ⟨hnN, hk⟩
          obtain ⟨k, hk_eq⟩ := (hasIntPolyExpEq_iff ..).mp hk
          have hpow_nat : n ^ 2 = 5 ^ (k 0).toNat := hsq_eq hk_eq
          have hlog_eq : Nat.log 5 (n ^ 2) = (k 0).toNat := by
            rw [hpow_nat, Nat.log_pow (by decide : 1 < 5)]
          have hpow_le : (5 : ℝ) ^ (k 0).toNat ≤ (N : ℝ) ^ 2 := by
            have : 5 ^ (k 0).toNat ≤ N ^ 2 := by rw [← hpow_nat]; exact Nat.pow_le_pow_left hnN 2
            exact_mod_cast this
          have hlog_le : ((k 0).toNat : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 5 := by
            have h1 := Real.log_le_log (by positivity) hpow_le
            rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h1
            exact (le_div_iff₀ hlog5_pos).mpr h1
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr
            (Nat.lt_succ_of_le (by dsimp only; rw [hlog_eq]; exact Nat.le_floor hlog_le)))
        have hinj : ((intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N : Finset ℕ) : Set ℕ).InjOn
            (fun n : ℕ ↦ Nat.log 5 (n ^ 2)) := by
          intro n₁ hn₁ n₂ hn₂ hlog_eq
          obtain ⟨_, hk₁⟩ := (hasIntPolyExpEq_iff ..).mp
            ((mem_intPolyExpEqFinset_iff _ _ _ _ _).mp (Finset.mem_coe.mp hn₁)).2
          obtain ⟨_, hk₂⟩ := (hasIntPolyExpEq_iff ..).mp
            ((mem_intPolyExpEqFinset_iff _ _ _ _ _).mp (Finset.mem_coe.mp hn₂)).2
          have hp₁ := hsq_eq hk₁
          have hp₂ := hsq_eq hk₂
          dsimp only at hlog_eq
          rw [hp₁, hp₂, Nat.log_pow (by decide : 1 < 5), Nat.log_pow (by decide : 1 < 5)] at hlog_eq
          exact Nat.pow_left_injective (by decide : 2 ≠ 0)
            (show n₁ ^ 2 = n₂ ^ 2 by rw [hp₁, hp₂, hlog_eq])
        have hcard_nat : (intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N).card ≤ M + 1 := by
          simpa using Finset.card_le_card_of_injOn _ hmaps hinj
        have hM_le : (M : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 5 := Nat.floor_le (by positivity)
        have hcardR : ((intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N).card : ℝ) ≤ (M : ℝ) + 1 := by
          exact_mod_cast hcard_nat
        linarith
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp3).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
    have hmul := (div_lt_iff₀ hC₀).mp hlog_big
    rw [mul_comm (Real.log (N : ℝ)) C₀] at hmul
    calc ((intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N).card : ℝ)
      _ ≤ 2 * Real.log (N : ℝ) / Real.log 5 + 1 := hcard_le
      _ ≤ (2 / Real.log 5 + 1) * Real.log (N : ℝ) := by
            rw [add_mul, one_mul, show 2 * Real.log (N : ℝ) / Real.log 5 =
              (2 / Real.log 5) * Real.log (N : ℝ) by ring]
            linarith
      _ < (C₀ * Real.log (N : ℝ)) * Real.log (N : ℝ) := mul_lt_mul_of_pos_right hmul hlogN_pos
      _ = C₀ * (Real.log (N : ℝ)) ^ 2 := by ring
  · have hsum_ge2 : 2 ≤ ∑ i : Fin t, c i := by omega
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hempty : intPolyExpEqFinset (Polynomial.X ^ 2) c 5 N = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      obtain ⟨k, hk⟩ := (hasIntPolyExpEq_iff ..).mp
        ((mem_intPolyExpEqFinset_iff _ _ _ _ _).mp hn).2
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at hk
      have hkn : ∀ i, 0 ≤ k i := pos_coeff_five_zpow_nonneg hc_pos hc_sum hk
      have hZ : (n : ℤ) ^ 2 = ∑ i : Fin t, c i * (5 : ℤ) ^ (k i).toNat := by
        have hcast : ((n : ℤ) ^ 2 : ℚ) =
            ((∑ i : Fin t, c i * (5 : ℤ) ^ (k i).toNat : ℤ) : ℚ) := by
          push_cast at hk ⊢
          rw [hk]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← zpow_natCast (5 : ℚ), Int.toNat_of_nonneg (hkn i)]
        exact Int.cast_injective hcast
      have hzmod : ((n : ℤ) : ZMod 4) ^ 2 = ((∑ i : Fin t, c i : ℤ) : ZMod 4) := by
        have h1 := congrArg (Int.cast (R := ZMod 4)) hZ
        simpa [show ((5 : ℤ) : ZMod 4) = 1 by decide,
          show (5 : ZMod 4) = 1 by decide] using h1
      have hsq4 : ∀ x : ZMod 4, x ^ 2 ≠ 2 ∧ x ^ 2 ≠ 3 := by decide
      rcases (by omega : ∑ i : Fin t, c i = 2 ∨ ∑ i : Fin t, c i = 3) with h2 | h3
      · rw [h2] at hzmod; exact (hsq4 _).1 (by simpa using hzmod)
      · rw [h3] at hzmod; exact (hsq4 _).2 (by simpa using hzmod)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      lt_of_lt_of_le (Real.log_pos one_lt_two)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN2 : (2 : ℝ) ≤ (N : ℝ)))
    positivity

/-- Tightness at $m = 2$ (`Section 1.3`): for $c = (1, 1)$ and base $g = 2$, the identities
$(3 \cdot 2^j)^2 = 2^{2j} + 2^{2j + 3}$ produce at least $(1 / (2 \log 2)) \log N$ positive
integer solutions $n \le N$ for all sufficiently large $N$. -/
theorem card_square_intPolyExpEq_m2_ge :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (2 * Real.log 2)) * Real.log (N : ℝ) ≤
        ((intPolyExpEqFinset (Polynomial.X ^ 2) (fun _ : Fin 2 ↦ (1 : ℤ)) 2 N ∩
          Finset.Icc 1 N).card : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let J : ℕ → ℕ := fun N ↦ ⌊Real.log ((N : ℝ) / 3) / Real.log 2⌋₊
  filter_upwards [Filter.eventually_ge_atTop 9] with N hN9
  have hN3 : 3 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdiv_ge1 : 1 ≤ (N : ℝ) / 3 := (one_le_div (by norm_num)).mpr (by exact_mod_cast hN3)
  have hmaps : Set.MapsTo (fun j : ℕ ↦ 3 * 2 ^ j) ((Finset.range (J N + 1) : Finset ℕ) : Set ℕ)
      (((intPolyExpEqFinset (Polynomial.X ^ 2) (fun _ : Fin 2 ↦ (1 : ℤ)) 2 N ∩
        Finset.Icc 1 N : Finset ℕ) : Set ℕ)) := by
    intro j hj
    have hj_le : j ≤ J N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    have hpow_le : (3 : ℝ) * (2 : ℝ) ^ j ≤ (N : ℝ) := by
      have hJ_le : (J N : ℝ) ≤ Real.log ((N : ℝ) / 3) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hdiv_ge1) hlog2_pos.le)
      have h2j : (2 : ℝ) ^ j ≤ (N : ℝ) / 3 := by
        calc (2 : ℝ) ^ j
          _ ≤ (2 : ℝ) ^ (J N) := pow_le_pow_right₀ (by norm_num) hj_le
          _ = Real.exp ((J N : ℝ) * Real.log 2) := by
                rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
          _ ≤ Real.exp ((Real.log ((N : ℝ) / 3) / Real.log 2) * Real.log 2) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ_le hlog2_pos.le)
          _ = (N : ℝ) / 3 := by rw [div_mul_cancel₀ _ hlog2_pos.ne', Real.exp_log (by positivity)]
      linarith
    have hn_le : 3 * 2 ^ j ≤ N := by exact_mod_cast hpow_le
    have hn_ge1 : 1 ≤ 3 * 2 ^ j := by have := Nat.one_le_two_pow (n := j); nlinarith
    refine Finset.mem_coe.mpr (Finset.mem_inter.mpr
      ⟨(mem_intPolyExpEqFinset_iff _ _ _ _ _).mpr ⟨hn_le, (hasIntPolyExpEq_iff ..).mpr ?_⟩,
        Finset.mem_Icc.mpr ⟨hn_ge1, hn_le⟩⟩)
    refine ⟨![(2 * j : ℤ), (2 * j + 3 : ℤ)], ?_⟩
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, one_mul]
    push_cast
    have hexp : (2 : ℚ) ^ (2 * (j : ℤ) + 3) = (2 : ℚ) ^ (2 * (j : ℤ)) * (2 : ℚ) ^ (3 : ℤ) :=
      zpow_add₀ (by norm_num) _ _
    have hpowj : ((2 : ℚ) ^ j) ^ 2 = (2 : ℚ) ^ (2 * (j : ℤ)) := by
      rw [← zpow_natCast (2 : ℚ) j, ← zpow_natCast ((2 : ℚ) ^ (j : ℤ)) 2, ← zpow_mul]
      congr 1; ring
    rw [hexp, ← hpowj]; norm_num; ring
  have hinj : Function.Injective (fun j : ℕ ↦ 3 * 2 ^ j) := fun j₁ j₂ h ↦
    Nat.pow_right_injective (by omega : 2 ≤ 2) (Nat.mul_left_cancel (by decide : 0 < 3) h)
  have hcard_ge : J N + 1 ≤
      (intPolyExpEqFinset (Polynomial.X ^ 2) (fun _ : Fin 2 ↦ (1 : ℤ)) 2 N ∩
        Finset.Icc 1 N).card := by
    have := Finset.card_le_card_of_injOn (fun j ↦ 3 * 2 ^ j) hmaps hinj.injOn
    simpa using this
  have hlt : Real.log ((N : ℝ) / 3) / Real.log 2 < (J N + 1 : ℝ) :=
    Nat.lt_floor_add_one (Real.log ((N : ℝ) / 3) / Real.log 2)
  have hhalf : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / 3) := by
    rw [Real.log_div hN_pos.ne' (by norm_num)]
    have h9 : Real.log 9 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN9)
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  calc (1 / (2 * Real.log 2)) * Real.log (N : ℝ)
    _ = ((1 / 2 : ℝ) * Real.log (N : ℝ)) / Real.log 2 := by ring
    _ ≤ Real.log ((N : ℝ) / 3) / Real.log 2 := div_le_div_of_nonneg_right hhalf hlog2_pos.le
    _ ≤ ((J N + 1 : ℕ) : ℝ) := by push_cast; exact hlt.le
    _ ≤ _ := by exact_mod_cast hcard_ge

end LowerBoundsAndSharpness

/-! ### 4. Intended-Domain Non-Vacuity Examples -/

section NonVacuity

example : HasIntPolyExpEq (Polynomial.X ^ 2) ![1, 2, 1] 2 3 := by
  refine (hasIntPolyExpEq_iff ..).mpr ⟨![0, 1, 2], ?_⟩
  norm_num [Fin.sum_univ_three]

example : 9 ∈ sparseDigitSquareFinset 3 2 4 := by
  rw [mem_sparseDigitSquareFinset_iff]
  refine ⟨by decide, ⟨3, rfl⟩, by decide, by decide⟩

example : ∀ᶠ N : ℕ in Filter.atTop,
    ((intPolyExpEqFinset (Polynomial.X ^ 2) ![1, 2, 1] 2 N).card : ℝ) ≤
      (Real.log (N : ℝ)) ^ ((3 : ℝ) - gammaExp 3 + 1 / 10) :=
  card_square_intPolyExpEq_eventually_le (by omega) ![1, 2, 1] (by omega) (by norm_num)

example : ∀ᶠ K : ℕ in Filter.atTop,
    ((sparseDigitSquareFinset 3 2 K).card : ℝ) ≤ (K : ℝ) ^ ((3 : ℝ) - gammaExp 3 + 1 / 10) :=
  card_sparseDigitSquareFinset_eventually_le (by omega) (by omega) (by norm_num)

end NonVacuity

end Papers.arxiv_2102_01949

end
