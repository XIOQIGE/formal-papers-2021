module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of Meromorphic
   functions concerning k-th derivatives and difference operators", arXiv:2107.12345,
   https://arxiv.org/abs/2107.12345. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12345.RationalTranscendental

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem

/-!
# Weighted Sharing and Higher-Derivative Counting Lemmas

Remaining counting-function inequalities from Section 2 of `arXiv:2107.12345v1`:

1. Finite-weight `(1, t)` sharing counting inequality (Lemma 2.2,
   `truncatedLogCounting_one_add_le_half_logCounting`).
2. Valiron–Yang polynomial characteristic identity $T(r, P(f)) = n T(r, f) + O(1)$
   (Lemma 2.4, `isBigO_characteristic_polynomial_comp_sub_one`,
   `isBigO_characteristic_polySum_sub`).
3. Lahiri–Dewan bound on zeros of $f^{(k)}$ that are not zeros of $f$ (Lemma 2.5,
   `derivZeroOffBaseCounting_le`).
4. Alzahary–Yi `(1, 1)` multiplicity-comparison inequality (Lemma 2.7,
   `two_mul_largerMultOneCounting_le_sub`).
5. Banerjee `(1, 1)` bound on $\overline{N}_{F > 2}(r, 1; G)$ (Lemma 2.8,
   `exceedMultOneCounting_two_le`).
6. Banerjee `(1, 0)` multiplicity-comparison inequality (Lemma 2.9,
   `largerMultOneCounting_add_two_mul_le_sub`).
7. Banerjee `(1, 0)` bounds on $\overline{N}_L(r, 1; F)$ and $\overline{N}_{F > 1}(r, 1; G)$ and
   their symmetric $G$-forms (Lemma 2.10, `largerMultOneCounting_le`,
   `exceedMultOneCounting_one_le`, `largerMultOneCounting_symm_le`,
   `exceedMultOneCounting_one_symm_le`).

## Main declarations

* `Papers.arxiv_2107_12345.truncatedLogCounting_one_add_le_half_logCounting`
* `Papers.arxiv_2107_12345.isBigO_characteristic_polySum_sub`
* `Papers.arxiv_2107_12345.derivZeroOffBaseCounting_le`
* `Papers.arxiv_2107_12345.two_mul_largerMultOneCounting_le_sub`
* `Papers.arxiv_2107_12345.exceedMultOneCounting_two_le`
* `Papers.arxiv_2107_12345.largerMultOneCounting_add_two_mul_le_sub`
* `Papers.arxiv_2107_12345.largerMultOneCounting_le`,
  `Papers.arxiv_2107_12345.exceedMultOneCounting_one_le`

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - Lemma 2.2 (`main.tex:200-202`): `truncatedLogCounting_one_add_le_half_logCounting`
  - Lemma 2.4 (`main.tex:206-208`): `isBigO_characteristic_polynomial_comp_sub_one`,
    `isBigO_characteristic_polySum_sub`
  - Lemma 2.5 (`main.tex:209`): `derivZeroOffBaseCounting_le`
  - Lemma 2.7 (`main.tex:212-215`): `two_mul_largerMultOneCounting_le_sub`
  - Lemma 2.8 (`main.tex:216-219`): `exceedMultOneCounting_two_le`
  - Lemma 2.9 (`main.tex:220-222`): `largerMultOneCounting_add_two_mul_le_sub`
  - Lemma 2.10 (`main.tex:223-226`): `largerMultOneCounting_le`,
    `exceedMultOneCounting_one_le`, `largerMultOneCounting_symm_le`,
    `exceedMultOneCounting_one_symm_le`
-/

public section

namespace Papers.arxiv_2107_12345

open Asymptotics Filter MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution
open scoped ENNReal

/-! ### Section 1: Finite-Weight `(1, t)` Sharing Counting Inequality (`\label{lem3.2}`) -/

private lemma both_eq_zero_or_both_pos_of_sharesIM {F G : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesIM a F G) (z : ℂ) :
    (valueMultiplicity F a z = 0 ∧ valueMultiplicity G a z = 0) ∨
      (0 < valueMultiplicity F a z ∧ 0 < valueMultiplicity G a z) := by
  have hiff := (sharesIM_iff.mp h).2.2 z
  by_cases hm₁ : valueMultiplicity F a z = 0
  · refine Or.inl ⟨hm₁, ?_⟩
    by_contra hne
    exact absurd (hiff.mpr (Nat.pos_of_ne_zero hne)) (by simp [hm₁])
  · have hp₁ : 0 < valueMultiplicity F a z := Nat.pos_of_ne_zero hm₁
    exact Or.inr ⟨hp₁, hiff.mp hp₁⟩

/-- **Finite-weight `(1, t)` sharing counting inequality (`\label{lem3.2}`, Banerjee 2010)**: if
`F` and `G` share `(1, t)` for a finite weight `t : ℕ`, then for all `1 ≤ r`,
$\overline{N}(r, 1; F) + \overline{N}(r, 1; G) - N_E^{1)}(r, 1; F) +
(t - \frac{1}{2}) \overline{N}_*(r, 1; F, G) \le \frac{1}{2} (N(r, 1; F) + N(r, 1; G))$. -/
theorem truncatedLogCounting_one_add_le_half_logCounting {F G : ℂ → ℂ} {t : ℕ}
    (hshare : SharesWithWeight 1 t F G) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting F 1 r + truncatedLogCounting G 1 r -
        commonSimpleOneCounting F G r + ((t : ℝ) - 1 / 2) * diffMultCounting 1 F G r ≤
      1 / 2 * (logCounting F 1 r + logCounting G 1 r) := by
  have hdiv :
      2 • (valueDivisor F 1).truncate₁ + 2 • (valueDivisor G 1).truncate₁ +
          (2 * t) • diffMultDivisor 1 F G ≤
        valueDivisor F 1 + valueDivisor G 1 +
          2 • commonSimpleOneDivisor F G + diffMultDivisor 1 F G := by
    intro z
    have hwt := (sharesWithWeight_iff.mp hshare).2.2 z
    change 2 * min (valueDivisor F 1 z) 1 + 2 * min (valueDivisor G 1 z) 1 +
        ((2 * t : ℕ) : ℤ) * diffMultDivisor 1 F G z ≤
      valueDivisor F 1 z + valueDivisor G 1 z +
        2 * commonSimpleOneDivisor F G z + diffMultDivisor 1 F G z
    rw [← natCast_valueMultiplicity F 1 z, ← natCast_valueMultiplicity G 1 z,
      diffMultDivisor_apply, commonSimpleOneDivisor_apply]
    rcases both_eq_zero_or_both_pos_of_sharesIM hshare.sharesIM z with ⟨h1, h2⟩ | ⟨hp₁, hp₂⟩
    · simp [h1, h2]
    · change weightedMultiplicity (t : WithTop ℕ) F 1 z =
        weightedMultiplicity (t : WithTop ℕ) G 1 z at hwt
      rw [weightedMultiplicity_coe_of_pos t hp₁, weightedMultiplicity_coe_of_pos t hp₂] at hwt
      change min (valueMultiplicity F 1 z) (t + 1) = min (valueMultiplicity G 1 z) (t + 1) at hwt
      push_cast
      split_ifs with hdiff h11 h11' <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simp only [map_add, map_nsmul, logCounting_valueDivisor, logCounting_truncate_valueDivisor,
    ← diffMultCounting_def, ← commonSimpleOneCounting_def] at hle
  dsimp only [Pi.add_apply, Pi.smul_apply] at hle
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hle
  linarith

/-! ### Section 2: Valiron–Yang Polynomial Characteristic Identity (`\label{lem3.4}`) -/

/-- **Polynomial characteristic identity (`\label{lem3.4}`, Yang 1972 / Valiron)**: for any
non-constant meromorphic `f` and nonzero polynomial `P : ℂ[X]`,
$T(r, P(f)) - \deg(P) T(r, f) = O(1)$. -/
theorem isBigO_characteristic_polynomial_comp_sub_one {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) {P : ℂ[X]} (hP : P ≠ 0) :
    (fun r ↦ characteristic (fun z ↦ P.eval (f z)) ⊤ r -
      (P.natDegree : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) :=
  ValueDistribution.isBigO_characteristic_polynomial_comp_sub hP hf.meromorphic

/-- Explicit coefficient-sum form of `\label{lem3.4}` for
$P(f) = a_0 + a_1 f + \dots + a_n f^n$ with $a_n \neq 0$. -/
theorem isBigO_characteristic_polySum_sub {n : ℕ} {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (a : Fin (n + 1) → ℂ)
    (han : a (Fin.last n) ≠ 0) :
    (fun r ↦ characteristic (fun z ↦ ∑ i : Fin (n + 1), a i * f z ^ (i : ℕ)) ⊤ r -
      (n : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
  let P : ℂ[X] := ∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
  have hdeg_le : P.natDegree ≤ n := by
    dsimp [P]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (a i) (i : ℕ)).trans (Fin.is_le i)
  have hcoeff_sum : ∀ s : Finset (Fin (n + 1)),
      (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).coeff n =
        ∑ i ∈ s, (Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).coeff n := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.coeff_add, ih]
  have hcoeff_n : P.coeff n = a (Fin.last n) := by
    dsimp [P]
    rw [hcoeff_sum Finset.univ]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro i _ hne
      have hin : (i : ℕ) ≠ n := fun h ↦ hne (Fin.ext h)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hin.symm]
    · intro hnot
      exact absurd (Finset.mem_univ (Fin.last n)) hnot
  have hP_ne : P ≠ 0 := fun h0 ↦ han (by simpa [h0] using hcoeff_n.symm)
  have hdeg : P.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (hcoeff_n ▸ han)
  have heval_sum : ∀ (w : ℂ) (s : Finset (Fin (n + 1))),
      (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).eval w =
        ∑ i ∈ s, a i * w ^ (i : ℕ) := fun w s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.eval_add, ih]
      simp
  have heval : (fun z ↦ ∑ i : Fin (n + 1), a i * f z ^ (i : ℕ)) = fun z ↦ P.eval (f z) := by
    ext z
    exact (heval_sum (f z) Finset.univ).symm
  rw [heval, ← hdeg]
  exact ValueDistribution.isBigO_characteristic_polynomial_comp_sub hP_ne hf.meromorphic

/-! ### Section 3: Zeros of $f^{(k)}$ off Zeros of $f$ (`\label{lem3.5}`) -/

private lemma meromorphicOrderAt_iteratedDeriv_ge_sub {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} {m : ℕ} (hord : ((m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z) (k : ℕ) :
    (((m : ℤ) - (k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hord
  | succ k ih =>
    rw [iteratedDeriv_succ]
    set g := iteratedDeriv k f
    have hg : Meromorphic g := meromorphic_iteratedDeriv hf k
    by_cases htop : meromorphicOrderAt g z = ⊤
    · have h0 : g =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp htop
      have hd0 : deriv g =ᶠ[𝓝[≠] z] 0 := by
        filter_upwards [h0.nhdsNE_deriv] with w hw
        simpa using hw
      rw [meromorphicOrderAt_eq_top_iff.mpr hd0]
      exact le_top
    · lift meromorphicOrderAt g z to ℤ using htop with d hd
      have hmk_le : (m : ℤ) - (k : ℤ) ≤ d := by exact_mod_cast ih
      by_cases hd0 : d = 0
      · have hnn : 0 ≤ meromorphicOrderAt g z := by rw [← hd, hd0]; exact le_rfl
        obtain ⟨G, hGa, hGeq⟩ := (hg z).meromorphicOrderAt_nonneg_iff.mp hnn
        have hd_nn : 0 ≤ meromorphicOrderAt (deriv g) z := by
          rw [meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
          exact hGa.deriv.meromorphicOrderAt_nonneg
        have hneg : (m : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ 0 := by push_cast; omega
        exact (by exact_mod_cast hneg : (((m : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ 0).trans
          hd_nn
      · have hord_d : meromorphicOrderAt (deriv g) z = ((d - 1 : ℤ) : WithTop ℤ) :=
          meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hd0) hd.symm
        rw [hord_d]
        have hle : (m : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ d - 1 := by push_cast; omega
        exact_mod_cast hle

private lemma meromorphicOrderAt_iteratedDeriv_eq_sub_of_neg {f : ℂ → ℂ} {z : ℂ} {d : ℤ}
    (hd : d < 0) (hord : meromorphicOrderAt f z = (d : ℤ)) (k : ℕ) :
    meromorphicOrderAt (iteratedDeriv k f) z = ((d - (k : ℤ) : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hord
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne : ((d - (k : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hstep := meromorphicOrderAt_deriv_eq_sub_one hne ih
    have heq : d - (k : ℤ) - 1 = d - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [heq] at hstep

/-- **Lahiri–Dewan bound on zeros of $f^{(k)}$ off zeros of $f$ (`\label{lem3.5}`, Lahiri–Dewan
2003)**: for any non-constant meromorphic function `f` and `k : ℕ`,
$N(r, 0; f^{(k)} \mid f \neq 0) \le k \overline{N}(r, \infty; f) + N(r, 0; f \mid < k) +
k \overline{N}(r, 0; f \mid \ge k) + S(r, f)$. -/
theorem derivZeroOffBaseCounting_le {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f) (k : ℕ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      derivZeroOffBaseCounting k f r ≤
        (k : ℝ) * truncatedLogCounting f ⊤ r + ltValueCounting f 0 k r +
          (k : ℝ) * reducedGeValueCounting f 0 k r + S r := by
  by_cases hfk0 : iteratedDeriv k f =ᶠ[codiscrete ℂ] 0
  · refine ⟨fun _ ↦ 0, IsSmallError.zero f, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hdiv_fk0 : valueDivisor (iteratedDeriv k f) 0 = 0 := by
      have h0c : iteratedDeriv k f =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) := hfk0
      rw [valueDivisor_congr h0c 0, valueDivisor_zero, divisor_const, posPart_zero]
    have hoff0 : derivZeroOffBaseCounting k f r = 0 := by
      rw [derivZeroOffBaseCounting_def]
      have h0 : derivZeroOffBaseDivisor k f = 0 := by
        ext z
        have hvm : valueMultiplicity (iteratedDeriv k f) 0 z = 0 := by
          rw [valueMultiplicity_def, hdiv_fk0]; rfl
        rw [derivZeroOffBaseDivisor_apply, hvm]
        simp
      rw [h0, map_zero]; rfl
    have h1 : 0 ≤ truncatedLogCounting f ⊤ r := by
      rw [← logCounting_truncate_valueDivisor]
      refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
      change 0 ≤ min (valueDivisor f ⊤ z) 1
      have hnn : 0 ≤ valueDivisor f ⊤ z := valueDivisor_nonneg f ⊤ z
      omega
    have h2 : 0 ≤ ltValueCounting f 0 k r := by
      rw [ltValueCounting_def, restrictedValueCounting_def]
      refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
      rw [restrictedValueDivisor_apply]; split_ifs <;> positivity
    have h3 : 0 ≤ reducedGeValueCounting f 0 k r := by
      rw [reducedGeValueCounting_def, reducedRestrictedValueCounting_def]
      refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
      rw [reducedRestrictedValueDivisor_apply]; split_ifs <;> positivity
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hoff0]
    nlinarith
  · set Q : ℂ → ℂ := fun z ↦ iteratedDeriv k f z / f z
    have hfk_m : Meromorphic (iteratedDeriv k f) := meromorphic_iteratedDeriv hf.meromorphic k
    have hQm : Meromorphic Q := hfk_m.fun_div hf.meromorphic
    have hfk_ntop : ∀ z, meromorphicOrderAt (iteratedDeriv k f) z ≠ ⊤ := fun z htop ↦
      hfk0 ((hfk_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
    have hQ_ord : ∀ z, divisor Q univ z =
        divisor (iteratedDeriv k f) univ z - divisor f univ z := fun z ↦ by
      have h1 := hf.meromorphicOrderAt_ne_top z
      have h2 := hfk_ntop z
      lift meromorphicOrderAt f z to ℤ using h1 with df hdf
      lift meromorphicOrderAt (iteratedDeriv k f) z to ℤ using h2 with dfk hdfk
      have hdiv_ord : meromorphicOrderAt Q z = ((dfk - df : ℤ) : WithTop ℤ) := by
        change meromorphicOrderAt (iteratedDeriv k f * f⁻¹) z = _
        rw [meromorphicOrderAt_mul (hfk_m z) (hf.meromorphic.inv z),
          meromorphicOrderAt_inv, ← hdfk, ← hdf]
        exact (WithTop.coe_add dfk (-df)).symm.trans (by rw [← sub_eq_add_neg])
      rw [divisor_apply hQm.meromorphicOn (mem_univ z), hdiv_ord,
        divisor_apply hfk_m.meromorphicOn (mem_univ z), ← hdfk,
        divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hdf]
      simp only [WithTop.untop₀_coe]
    have hzero_le : derivZeroOffBaseDivisor k f ≤ valueDivisor Q 0 := fun z ↦ by
      rw [derivZeroOffBaseDivisor_apply]
      split_ifs with hvm0
      · by_cases hfk_vm : valueMultiplicity (iteratedDeriv k f) 0 z = 0
        · rw [hfk_vm, Nat.cast_zero]; exact valueDivisor_nonneg Q 0 z
        · have hfk_pos : 0 < valueMultiplicity (iteratedDeriv k f) 0 z :=
            Nat.pos_of_ne_zero hfk_vm
          have hdiv_fk : divisor (iteratedDeriv k f) univ z =
              (valueMultiplicity (iteratedDeriv k f) 0 z : ℤ) := by
            have hc := natCast_valueMultiplicity (iteratedDeriv k f) 0 z
            rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
              posPart_def] at hc
            have hpos_int : (0 : ℤ) < (valueMultiplicity (iteratedDeriv k f) 0 z : ℤ) :=
              Nat.cast_pos.mpr hfk_pos
            omega
          have hdiv_f_nn : 0 ≤ divisor f univ z := by
            by_contra hneg
            push Not at hneg
            lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with df hdf
            rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hdf] at hneg
            simp only [WithTop.untop₀_coe] at hneg
            have hord_fk := meromorphicOrderAt_iteratedDeriv_eq_sub_of_neg hneg hdf.symm k
            rw [divisor_apply hfk_m.meromorphicOn (mem_univ z), hord_fk] at hdiv_fk
            simp only [WithTop.untop₀_coe] at hdiv_fk
            omega
          have hdiv_f0 : divisor f univ z = 0 := by
            have hc := natCast_valueMultiplicity f 0 z
            rw [hvm0, Nat.cast_zero, valueDivisor_zero,
              Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hc
            omega
          rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def]
          change (valueMultiplicity (iteratedDeriv k f) 0 z : ℤ) ≤ max (divisor Q univ z) 0
          rw [hQ_ord z, hdiv_fk, hdiv_f0, sub_zero, max_eq_left (Nat.cast_nonneg _)]
      · exact valueDivisor_nonneg Q 0 z
    have hpole_le : valueDivisor Q ⊤ ≤
        k • (valueDivisor f ⊤).truncate₁ + restrictedValueDivisor f 0 (· < k) +
          k • reducedRestrictedValueDivisor f 0 (· ≥ k) := fun z ↦ by
      change valueDivisor Q ⊤ z ≤
        (k : ℤ) * min (valueDivisor f ⊤ z) 1 + restrictedValueDivisor f 0 (· < k) z +
          (k : ℤ) * reducedRestrictedValueDivisor f 0 (· ≥ k) z
      have hr1_nn : 0 ≤ restrictedValueDivisor f 0 (· < k) z := by
        rw [restrictedValueDivisor_apply]; split_ifs <;> positivity
      have hr2_nn : 0 ≤ reducedRestrictedValueDivisor f 0 (· ≥ k) z := by
        rw [reducedRestrictedValueDivisor_apply]; split_ifs <;> positivity
      have htr_nn : 0 ≤ min (valueDivisor f ⊤ z) 1 := by
        have hvd_nn : 0 ≤ valueDivisor f ⊤ z := valueDivisor_nonneg f ⊤ z
        omega
      rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def, hQ_ord z]
      change max (-(divisor (iteratedDeriv k f) univ z - divisor f univ z)) 0 ≤ _
      set df := divisor f univ z
      set dfk := divisor (iteratedDeriv k f) univ z
      rcases lt_trichotomy df 0 with hneg | hzero | hpos
      · lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with m hm
        have hdf_eq : df = m := by
          dsimp [df]; rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hm]; simp
        have hm_neg : m < 0 := hdf_eq ▸ hneg
        have hord_fk := meromorphicOrderAt_iteratedDeriv_eq_sub_of_neg hm_neg hm.symm k
        have hdfk_eq : dfk = m - (k : ℤ) := by
          dsimp [dfk]
          rw [divisor_apply hfk_m.meromorphicOn (mem_univ z), hord_fk]
          simp only [WithTop.untop₀_coe]
        have hp_pos : 1 ≤ valueDivisor f ⊤ z := by
          rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def]
          change 1 ≤ max (-df) 0; omega
        have hmin1 : min (valueDivisor f ⊤ z) 1 = 1 := by omega
        rw [hdf_eq, hdfk_eq, hmin1]
        have hmax_eq : max (-(m - (k : ℤ) - m)) 0 = (k : ℤ) := by omega
        rw [hmax_eq]
        nlinarith
      · have hf_nn : 0 ≤ meromorphicOrderAt f z := by
          lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with m hm
          dsimp [df] at hzero
          rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hm] at hzero
          simp only [WithTop.untop₀_coe] at hzero
          subst hzero; exact le_rfl
        have hdfk_nn : 0 ≤ dfk := by
          have han_fk : ∀ j : ℕ, 0 ≤ meromorphicOrderAt (iteratedDeriv j f) z := fun j ↦ by
            induction j with
            | zero => simpa [iteratedDeriv_zero] using hf_nn
            | succ j ih =>
              rw [iteratedDeriv_succ]
              obtain ⟨G, hGa, hGeq⟩ :=
                (meromorphic_iteratedDeriv hf.meromorphic j z).meromorphicOrderAt_nonneg_iff.mp ih
              rw [meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
              exact hGa.deriv.meromorphicOrderAt_nonneg
          have hnn_k := han_fk k
          dsimp [dfk]
          rw [divisor_apply hfk_m.meromorphicOn (mem_univ z)]
          lift meromorphicOrderAt (iteratedDeriv k f) z to ℤ using hfk_ntop z with mk hmk
          have : 0 ≤ mk := by exact_mod_cast hnn_k
          simp only [WithTop.untop₀_coe]; omega
        rw [hzero]
        have hmax0 : max (-(dfk - 0)) 0 = 0 := by omega
        rw [hmax0]
        nlinarith
      · have hvm_eq : (valueMultiplicity f 0 z : ℤ) = df := by
          rw [natCast_valueMultiplicity, valueDivisor_zero,
            Function.locallyFinsuppWithin.posPart_apply, posPart_def]
          change max df 0 = df; omega
        have hvm_pos : 0 < valueMultiplicity f 0 z := by omega
        by_cases hlt : valueMultiplicity f 0 z < k
        · have hf_nn : 0 ≤ meromorphicOrderAt f z := by
            lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with m hm
            dsimp [df] at hpos
            rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hm] at hpos
            simp only [WithTop.untop₀_coe] at hpos
            exact_mod_cast hpos.le
          have hdfk_nn : 0 ≤ dfk := by
            have han_fk : ∀ j : ℕ, 0 ≤ meromorphicOrderAt (iteratedDeriv j f) z := fun j ↦ by
              induction j with
              | zero => simpa [iteratedDeriv_zero] using hf_nn
              | succ j ih =>
                rw [iteratedDeriv_succ]
                obtain ⟨G, hGa, hGeq⟩ :=
                  (meromorphic_iteratedDeriv hf.meromorphic j z).meromorphicOrderAt_nonneg_iff.mp
                    ih
                rw [meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
                exact hGa.deriv.meromorphicOrderAt_nonneg
            have hnn_k := han_fk k
            dsimp [dfk]
            rw [divisor_apply hfk_m.meromorphicOn (mem_univ z)]
            lift meromorphicOrderAt (iteratedDeriv k f) z to ℤ using hfk_ntop z with mk hmk
            have : 0 ≤ mk := by exact_mod_cast hnn_k
            simp only [WithTop.untop₀_coe]; omega
          have hrest : restrictedValueDivisor f 0 (· < k) z = df := by
            rw [restrictedValueDivisor_apply, ite_eq_left ⟨hvm_pos, hlt⟩, hvm_eq]
          rw [hrest]
          have hmax_le : max (-(dfk - df)) 0 ≤ df := by omega
          nlinarith
        · have hge : k ≤ valueMultiplicity f 0 z := by omega
          have hord_m : ((valueMultiplicity f 0 z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
            lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with m hm
            have hm_df : df = m := by
              dsimp [df]; rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), ← hm]; simp
            exact_mod_cast (hvm_eq.trans hm_df).le
          have hfk_ge := meromorphicOrderAt_iteratedDeriv_ge_sub hf.meromorphic hord_m k
          have hdfk_ge : df - (k : ℤ) ≤ dfk := by
            dsimp [dfk]
            rw [divisor_apply hfk_m.meromorphicOn (mem_univ z)]
            lift meromorphicOrderAt (iteratedDeriv k f) z to ℤ using hfk_ntop z with mk hmk
            have : (valueMultiplicity f 0 z : ℤ) - (k : ℤ) ≤ mk := by exact_mod_cast hfk_ge
            simp only [WithTop.untop₀_coe]; omega
          have hred : reducedRestrictedValueDivisor f 0 (· ≥ k) z = 1 := by
            rw [reducedRestrictedValueDivisor_apply, ite_eq_left ⟨hvm_pos, hge⟩]
          rw [hred]
          have hmax_le : max (-(dfk - df)) 0 ≤ (k : ℤ) := by omega
          nlinarith
    set C := max |Real.log ‖Q 0‖| |Real.log ‖meromorphicTrailingCoeffAt Q 0‖|
    refine ⟨fun r ↦ proximity Q ⊤ r + C,
      (hf.isSmallError_proximity_iteratedDeriv_div k).add (hf.isSmallError_const C), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hN0 := Function.locallyFinsuppWithin.logCounting_le hzero_le hr1
    have hNp := Function.locallyFinsuppWithin.logCounting_le hpole_le hr1
    rw [← derivZeroOffBaseCounting_def, logCounting_valueDivisor] at hN0
    simp only [map_add, map_nsmul, logCounting_valueDivisor, logCounting_truncate_valueDivisor,
      ← ltValueCounting_def, ← restrictedValueCounting_def, ← reducedGeValueCounting_def,
      ← reducedRestrictedValueCounting_def] at hNp
    dsimp only [Pi.add_apply, Pi.smul_apply] at hNp
    simp only [nsmul_eq_mul] at hNp
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hQm (R := r))).1
    have hN0_le_T : logCounting Q 0 r ≤ characteristic Q⁻¹ ⊤ r := by
      have hp : 0 ≤ proximity Q⁻¹ ⊤ r := proximity_nonneg r
      rw [← logCounting_inv]
      simp only [characteristic, Pi.add_apply]
      linarith
    have hTQ : characteristic Q ⊤ r = proximity Q ⊤ r + logCounting Q ⊤ r := rfl
    dsimp only [C]
    linarith

/-! ### Section 4: Multiplicity-Comparison Inequalities (`\label{lem3.7}`–`\label{lem3.10}`) -/

/-- **Alzahary–Yi `(1, 1)` multiplicity inequality (`\label{lem3.7}`, Alzahary–Yi 2004)**: if `F`
and `G` share `(1, 1)`, then for all `1 ≤ r`,
$2 \overline{N}_L(r, 1; F) + 2 \overline{N}_L(r, 1; G) + \overline{N}_E^{(2}(r, 1; F) -
\overline{N}_{F > 2}(r, 1; G) \le N(r, 1; G) - \overline{N}(r, 1; G)$. -/
theorem two_mul_largerMultOneCounting_le_sub {F G : ℂ → ℂ}
    (hshare : SharesWithWeight 1 1 F G) {r : ℝ} (hr : 1 ≤ r) :
    2 * largerMultOneCounting F G r + 2 * largerMultOneCounting G F r +
        commonMultGeTwoOneCounting F G r - exceedMultOneCounting 2 F G r ≤
      logCounting G 1 r - truncatedLogCounting G 1 r := by
  have hdiv :
      2 • largerMultOneDivisor F G + 2 • largerMultOneDivisor G F +
          commonMultGeTwoOneDivisor F G + (valueDivisor G 1).truncate₁ ≤
        valueDivisor G 1 + exceedMultOneDivisor 2 F G := by
    intro z
    have hwt := (sharesWithWeight_iff.mp hshare).2.2 z
    change 2 * largerMultOneDivisor F G z + 2 * largerMultOneDivisor G F z +
        commonMultGeTwoOneDivisor F G z + min (valueDivisor G 1 z) 1 ≤
      valueDivisor G 1 z + exceedMultOneDivisor 2 F G z
    rw [← natCast_valueMultiplicity G 1 z, largerMultOneDivisor_apply, largerMultOneDivisor_apply,
      commonMultGeTwoOneDivisor_apply, exceedMultOneDivisor_apply]
    rcases both_eq_zero_or_both_pos_of_sharesIM hshare.sharesIM z with ⟨h1, h2⟩ | ⟨hp₁, hp₂⟩
    · simp [h1, h2]
    · change weightedMultiplicity ((1 : ℕ) : WithTop ℕ) F 1 z =
        weightedMultiplicity ((1 : ℕ) : WithTop ℕ) G 1 z at hwt
      rw [weightedMultiplicity_coe_of_pos 1 hp₁, weightedMultiplicity_coe_of_pos 1 hp₂] at hwt
      change min (valueMultiplicity F 1 z) 2 = min (valueMultiplicity G 1 z) 2 at hwt
      split_ifs <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simp only [map_add, map_nsmul, logCounting_valueDivisor, logCounting_truncate_valueDivisor,
    ← largerMultOneCounting_def, ← commonMultGeTwoOneCounting_def,
    ← exceedMultOneCounting_def] at hle
  dsimp only [Pi.add_apply, Pi.smul_apply] at hle
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith

/-- Helper bound $N(r, 1; F) - \overline{N}(r, 1; F) \le \overline{N}(r, 0; F) +
\overline{N}(r, \infty; F) - N_0(r, 0; F') + S(r, F)$ from Nevanlinna's First and Second Main
Theorems. -/
private lemma logCounting_one_sub_truncated_le_extraDeriv {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) :
    ∃ S : ℝ → ℝ, IsSmallError F S ∧ ∀ᶠ r in atTop,
      logCounting F 1 r - truncatedLogCounting F 1 r ≤
        truncatedLogCounting F 0 r + truncatedLogCounting F ⊤ r -
          extraDerivZeroCounting F r + S r := by
  obtain ⟨R, hR, hsmt⟩ := hF.secondMainTheorem_zero_one_top_extraDeriv
  set C₁ := log⁺ ‖(1 : ℂ)‖ + Real.log 2
  set C₂ := max |Real.log ‖F 0 - 1‖| |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ F w - 1) 0‖|
  refine ⟨fun r ↦ R r + (C₁ + C₂), hR.add (hF.isSmallError_const (C₁ + C₂)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmt] with r _ hr_smt
  have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hF.meromorphic
    (a₀ := (1 : ℂ)) (r := r))).1
  have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le
    (hF.meromorphic.fun_sub (Meromorphic.const 1)) (R := r))).1
  have hN1_le : logCounting F 1 r ≤ characteristic (fun w ↦ F w - 1)⁻¹ ⊤ r := by
    have hp : 0 ≤ proximity (fun w ↦ F w - 1)⁻¹ ⊤ r := proximity_nonneg r
    have h1 : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
    have hfun : (F - fun _ ↦ (1 : ℂ))⁻¹ = (fun w ↦ F w - 1)⁻¹ := rfl
    rw [h1, logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv, hfun]
    simp only [characteristic, Pi.add_apply]
    linarith
  dsimp only [C₁, C₂]
  linarith

/-- **Banerjee `(1, 1)` bound on $\overline{N}_{F > 2}(r, 1; G)$ (`\label{lem3.8}`, Banerjee
2005)**: if `F` and `G` share `(1, 1)`, then
$\overline{N}_{F > 2}(r, 1; G) \le \frac{1}{2} (\overline{N}(r, 0; F) + \overline{N}(r, \infty; F)
- N_0(r, 0; F')) + S(r, F)$. -/
theorem exceedMultOneCounting_two_le {F G : ℂ → ℂ} (hshare : SharesWithWeight 1 1 F G) :
    ∃ S : ℝ → ℝ, IsSmallError F S ∧ ∀ᶠ r in atTop,
      exceedMultOneCounting 2 F G r ≤
        1 / 2 * (truncatedLogCounting F 0 r + truncatedLogCounting F ⊤ r -
          extraDerivZeroCounting F r) + S r := by
  obtain ⟨S, hS, hbd⟩ :=
    logCounting_one_sub_truncated_le_extraDeriv (sharesIM_iff.mp hshare.sharesIM).1
  refine ⟨fun r ↦ (1 / 2 : ℝ) * S r, hS.const_mul (1 / 2), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with r hr1 hr_bd
  have hdiv : 2 • exceedMultOneDivisor 2 F G + (valueDivisor F 1).truncate₁ ≤ valueDivisor F 1 := by
    intro z
    change 2 * exceedMultOneDivisor 2 F G z + min (valueDivisor F 1 z) 1 ≤ valueDivisor F 1 z
    rw [← natCast_valueMultiplicity F 1 z, exceedMultOneDivisor_apply]
    split_ifs <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  simp only [map_add, map_nsmul, logCounting_valueDivisor, logCounting_truncate_valueDivisor,
    ← exceedMultOneCounting_def] at hle
  dsimp only [Pi.add_apply, Pi.smul_apply] at hle
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith

/-- **Banerjee `(1, 0)` multiplicity inequality (`\label{lem3.9}`, Banerjee 2005)**: if `F` and `G`
share `(1, 0)`, then for all `1 ≤ r`,
$\overline{N}_L(r, 1; F) + 2 \overline{N}_L(r, 1; G) + \overline{N}_E^{(2}(r, 1; F) -
\overline{N}_{F > 1}(r, 1; G) - \overline{N}_{G > 1}(r, 1; F) \le N(r, 1; G) -
\overline{N}(r, 1; G)$. -/
theorem largerMultOneCounting_add_two_mul_le_sub {F G : ℂ → ℂ}
    (hshare : SharesWithWeight 1 0 F G) {r : ℝ} (hr : 1 ≤ r) :
    largerMultOneCounting F G r + 2 * largerMultOneCounting G F r +
        commonMultGeTwoOneCounting F G r - exceedMultOneCounting 1 F G r -
        exceedMultOneCounting 1 G F r ≤
      logCounting G 1 r - truncatedLogCounting G 1 r := by
  have hdiv :
      largerMultOneDivisor F G + 2 • largerMultOneDivisor G F +
          commonMultGeTwoOneDivisor F G + (valueDivisor G 1).truncate₁ ≤
        valueDivisor G 1 + exceedMultOneDivisor 1 F G + exceedMultOneDivisor 1 G F := by
    intro z
    change largerMultOneDivisor F G z + 2 * largerMultOneDivisor G F z +
        commonMultGeTwoOneDivisor F G z + min (valueDivisor G 1 z) 1 ≤
      valueDivisor G 1 z + exceedMultOneDivisor 1 F G z + exceedMultOneDivisor 1 G F z
    rw [← natCast_valueMultiplicity G 1 z, largerMultOneDivisor_apply, largerMultOneDivisor_apply,
      commonMultGeTwoOneDivisor_apply, exceedMultOneDivisor_apply, exceedMultOneDivisor_apply]
    rcases both_eq_zero_or_both_pos_of_sharesIM hshare.sharesIM z with ⟨h1, h2⟩ | ⟨hp₁, hp₂⟩
    · simp [h1, h2]
    · split_ifs <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simp only [map_add, map_nsmul, logCounting_valueDivisor, logCounting_truncate_valueDivisor,
    ← largerMultOneCounting_def, ← commonMultGeTwoOneCounting_def,
    ← exceedMultOneCounting_def] at hle
  dsimp only [Pi.add_apply, Pi.smul_apply] at hle
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith

/-- **Banerjee `(1, 0)` bound on $\overline{N}_{F > 1}(r, 1; G)$ (`\label{lem3.10}`, second
inequality, Banerjee 2005)**: if `F` and `G` share `(1, 0)`, then
$\overline{N}_{F > 1}(r, 1; G) \le \overline{N}(r, 0; F) + \overline{N}(r, \infty; F) -
N_0(r, 0; F') + S(r, F)$. -/
theorem exceedMultOneCounting_one_le {F G : ℂ → ℂ} (hshare : SharesWithWeight 1 0 F G) :
    ∃ S : ℝ → ℝ, IsSmallError F S ∧ ∀ᶠ r in atTop,
      exceedMultOneCounting 1 F G r ≤
        truncatedLogCounting F 0 r + truncatedLogCounting F ⊤ r -
          extraDerivZeroCounting F r + S r := by
  obtain ⟨S, hS, hbd⟩ :=
    logCounting_one_sub_truncated_le_extraDeriv (sharesIM_iff.mp hshare.sharesIM).1
  refine ⟨S, hS, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with r hr1 hr_bd
  have hdiv : exceedMultOneDivisor 1 F G + (valueDivisor F 1).truncate₁ ≤ valueDivisor F 1 := by
    intro z
    change exceedMultOneDivisor 1 F G z + min (valueDivisor F 1 z) 1 ≤ valueDivisor F 1 z
    rw [← natCast_valueMultiplicity F 1 z, exceedMultOneDivisor_apply]
    split_ifs <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  simp only [map_add, Pi.add_apply, logCounting_valueDivisor, logCounting_truncate_valueDivisor,
    ← exceedMultOneCounting_def] at hle
  linarith

/-- **Banerjee `(1, 0)` bound on $\overline{N}_L(r, 1; F)$ (`\label{lem3.10}`, first inequality,
Banerjee 2005)**: if `F` and `G` share `(1, 0)`, then
$\overline{N}_L(r, 1; F) \le \overline{N}(r, 0; F) + \overline{N}(r, \infty; F) + S(r, F)$. -/
theorem largerMultOneCounting_le {F G : ℂ → ℂ} (hshare : SharesWithWeight 1 0 F G) :
    ∃ S : ℝ → ℝ, IsSmallError F S ∧ ∀ᶠ r in atTop,
      largerMultOneCounting F G r ≤
        truncatedLogCounting F 0 r + truncatedLogCounting F ⊤ r + S r := by
  obtain ⟨S, hS, hbd⟩ :=
    logCounting_one_sub_truncated_le_extraDeriv (sharesIM_iff.mp hshare.sharesIM).1
  refine ⟨S, hS, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with r hr1 hr_bd
  have hdiv : largerMultOneDivisor F G + (valueDivisor F 1).truncate₁ ≤ valueDivisor F 1 := by
    intro z
    change largerMultOneDivisor F G z + min (valueDivisor F 1 z) 1 ≤ valueDivisor F 1 z
    rw [← natCast_valueMultiplicity F 1 z, largerMultOneDivisor_apply]
    split_ifs <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  simp only [map_add, Pi.add_apply, logCounting_valueDivisor, logCounting_truncate_valueDivisor,
    ← largerMultOneCounting_def] at hle
  have hex_nn : 0 ≤ extraDerivZeroCounting F r := by
    rw [extraDerivZeroCounting_def]
    refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
    rw [extraDerivZeroDivisor_apply]; split_ifs <;> positivity
  linarith

/-- Symmetric $G$-form of `\label{lem3.10}` for $\overline{N}_L(r, 1; G)$. -/
theorem largerMultOneCounting_symm_le {F G : ℂ → ℂ} (hshare : SharesWithWeight 1 0 F G) :
    ∃ S : ℝ → ℝ, IsSmallError G S ∧ ∀ᶠ r in atTop,
      largerMultOneCounting G F r ≤
        truncatedLogCounting G 0 r + truncatedLogCounting G ⊤ r + S r :=
  largerMultOneCounting_le hshare.symm

/-- Symmetric $G$-form of `\label{lem3.10}` for $\overline{N}_{G > 1}(r, 1; F)$. -/
theorem exceedMultOneCounting_one_symm_le {F G : ℂ → ℂ} (hshare : SharesWithWeight 1 0 F G) :
    ∃ S : ℝ → ℝ, IsSmallError G S ∧ ∀ᶠ r in atTop,
      exceedMultOneCounting 1 G F r ≤
        truncatedLogCounting G 0 r + truncatedLogCounting G ⊤ r -
          extraDerivZeroCounting G r + S r :=
  exceedMultOneCounting_one_le hshare.symm

end Papers.arxiv_2107_12345
