module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lam Mason, Asterios Skodras, "A General
   Formula for Asymptotes of Rational Polynomial Functions", arXiv:2104.06185 (v1),
   https://arxiv.org/abs/2104.06185. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06185.Defs

/-!
# Determinantal Recurrence and Degree-Cancellation Lemmas (Lemmas 2.1 and 2.2)

This module formalizes Section 3 (*"Proof of Lemmas"*, Subsections 3.1 and 3.2) and the two key
algebraic lemmas from Section 2 (Lemmas 2.1 and 2.2) of Lam Mason and Asterios Skodras,
*"A General Formula for Asymptotes of Rational Polynomial Functions"* (`arXiv:2104.06185v1`).

1. **Upper-Hessenberg column expansion and bottom-row cofactor expansion (Subsection 3.2,
   lines 349--507)**:
   * `det_asymptoteMatrix_succ` derives the recursive determinant expansion of
     `asymptoteMatrix a b n k (j + 1)` directly from `Matrix.det_hessenbergColMatrix_succ` in
     `PaperLib.LinearAlgebra.Determinant.UpperHessenberg`.
   * `det_bottomExpansionMatrix_one`, `det_bottomExpansionMatrix_succ`, and
     `det_asymptoteMatrix_iterated_bottom_expansion` formalize the step-by-step bottom-row
     expansion of the $(\alpha + 1) \times (\alpha + 1)$ determinant down to the $2 \times 2$ base
     minor $\begin{vmatrix} a_n & a_{n-j} \\ b_{n-k} & b_{n-k-j} \end{vmatrix}$.
   * `thetaPrime_zero` ($\theta_0' = a_n$, line 490) and `thetaPrime_one`
     ($\theta_1' = a_{n-1} b_{n-k} - a_n b_{n-k-1}$, line 204).
   * `lemma_2_2` (`thetaPrime` recurrence, lines 283--286 and 505--507) deduced from
     `det_asymptoteMatrix_iterated_bottom_expansion`: for every $j \in \mathbb{N}$,
     \[
       \theta_j' = a_{n-j} b_{n-k}^j - \sum_{\alpha=0}^{j-1} b_{n-k-(j-\alpha)}
         b_{n-k}^{j-1-\alpha} \theta_\alpha'.
     \]
2. **Coefficient cancellation and Lemma 2.1 (Subsection 3.1, lines 268--272 and 310--348)**:
   * `coeff_cancel_identity` (lines 328--348): for every $0 \le z \le \varphi - 1$,
     \[
       a_{n-z} b_{n-k}^\varphi = \sum_{\alpha=0}^z b_{n-k-(z-\alpha)} b_{n-k}^{\varphi-1-\alpha}
         \theta_\alpha'.
     \]
   * `lemma21Poly` and `lemma_2_1` (lines 268--272 and 310--348): in the polynomial difference
     \[
       \sum_{r=0}^n a_r b_{n-k}^\varphi x^r - \left(\sum_{i=0}^{n-k} b_i x^i\right)
         \left(\sum_{\alpha=0}^{\varphi-1} b_{n-k}^{\varphi-1-\alpha} \theta_\alpha'
           x^{k-\alpha}\right),
     \]
     every coefficient of $x^m$ with $m > n - \varphi$ vanishes, and the coefficient of
     $x^{n-\varphi}$ equals $\theta_\varphi'$ (`coeff_lemma21Poly_sub`, lines 274--290).
   * `lemma_2_1_at_k` (special case $\varphi = k$, where $x^{\varphi-\alpha} = x^{k-\alpha}$
     verbatim), `lemma_2_1_unshifted_counterexample` on `ℤ[X]`, and `not_lemma_2_1_unshifted` over
     `ℝ[X]` witnessing that when $\varphi < k$, the unshifted exponent $x^{\varphi-\alpha}$ printed
     on line 270 before clearing $x^{k-\varphi}$ leaves a nonzero $x^n$ term, whereas the exponent
     $x^{k-\alpha}$ used in the proof on lines 313 and 321 cancels all degrees $> n - \varphi$.

## Main declarations

* `Papers.arxiv_2104_06185.thetaPrime_zero`, `Papers.arxiv_2104_06185.thetaPrime_one`
* `Papers.arxiv_2104_06185.det_asymptoteMatrix_succ`
* `Papers.arxiv_2104_06185.det_bottomExpansionMatrix_one`
* `Papers.arxiv_2104_06185.det_bottomExpansionMatrix_succ`
* `Papers.arxiv_2104_06185.det_asymptoteMatrix_iterated_bottom_expansion`
* `Papers.arxiv_2104_06185.lemma_2_2`, `Papers.arxiv_2104_06185.lemma_2_2_of_le`
* `Papers.arxiv_2104_06185.coeff_cancel_identity`
* `Papers.arxiv_2104_06185.lemma21Poly`, `Papers.arxiv_2104_06185.lemma_2_1`
* `Papers.arxiv_2104_06185.coeff_lemma21Poly_sub`
* `Papers.arxiv_2104_06185.lemma_2_1_at_k`
* `Papers.arxiv_2104_06185.lemma21UnshiftedPoly`,
  `Papers.arxiv_2104_06185.lemma_2_1_unshifted_counterexample`,
  `Papers.arxiv_2104_06185.not_lemma_2_1_unshifted`,
  `Papers.arxiv_2104_06185.not_lemma_2_1_unshifted_ge_two`

## Source correspondence

* `main.tex`, Lemma 2.2 (lines 283--290) and Subsection 3.2
  (lines 349--507) -> `thetaPrime_zero`, `thetaPrime_one`, `det_asymptoteMatrix_succ`,
  `det_bottomExpansionMatrix_one`, `det_bottomExpansionMatrix_succ`,
  `det_asymptoteMatrix_iterated_bottom_expansion`, `lemma_2_2`, `lemma_2_2_of_le`
* `main.tex`, Lemma 2.1 (lines 268--280) and Subsection 3.1
  (lines 310--348) -> `coeff_cancel_identity`, `lemma21Poly`, `lemma_2_1`,
  `coeff_lemma21Poly_sub`, `lemma_2_1_at_k`

## Formalization Notes

In `main.tex`, line 270 (statement of Lemma 2.1, following Equation (22) on line 264), the second
factor is printed with $x^{\varphi-\alpha}$ instead of $x^{k-\alpha}$ (omitting the factor
$x^{k-\varphi}$ when putting Equation (21) over the common denominator
$x^{k-\varphi} b_{n-k}^\varphi \sum_{i=0}^{n-k} b_i x^i$), whereas the proof of Lemma 2.1 in
Subsection 3.1 (lines 313 and 321) writes and proves the identity with the shifted exponent
$x^{k-\alpha}$. Both the Subsection 3.1 identity (`lemma_2_1`), the $\varphi = k$ specialization
(`lemma_2_1_at_k`), and the counterexamples for $\varphi < k$ with unshifted $x^{\varphi-\alpha}$
(`lemma_2_1_unshifted_counterexample`, `not_lemma_2_1_unshifted`) are formalized below; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_06185

open Polynomial Matrix Finset

/-! ### 1. Base cases, upper-Hessenberg expansion, and Subsection 3.2 bottom-row expansion -/

section Lemma22

variable {R : Type*} [CommRing R]

/-- Base value $\theta_0' = a_n$ (`main.tex`, line 490). -/
@[simp, grind =]
theorem thetaPrime_zero (a b : R[X]) (n k : ℕ) :
    thetaPrime a b n k 0 = a.coeff n := by
  rw [thetaPrime_def, pow_zero, one_mul, Matrix.det_fin_one, asymptoteMatrix_apply]
  simp

/-- Base value $\theta_1' = a_{n-1} b_{n-k} - a_n b_{n-k-1}$ (`main.tex`, lines 201--209). -/
theorem thetaPrime_one (a b : R[X]) (n k : ℕ) :
    thetaPrime a b n k 1 =
      numCoeff a n 1 * b.coeff (n - k) - a.coeff n * denCoeff b n k 1 := by
  rw [thetaPrime_def, pow_one, Matrix.det_fin_two]
  simp only [asymptoteMatrix_apply, Fin.isValue, Fin.val_zero, ↓reduceIte, numCoeff_zero,
    Fin.val_one, one_ne_zero, Nat.reduceLeDiff, denCoeff_zero, Nat.reduceAdd, Nat.sub_self]
  ring

/-- For $1 \le n$ and $1 \le n - k$, $\theta_1' = a_{n-1} b_{n-k} - a_n b_{n-k-1}$. -/
theorem thetaPrime_one_of_le (a b : R[X]) {n k : ℕ} (hn : 1 ≤ n) (hnk : 1 ≤ n - k) :
    thetaPrime a b n k 1 =
      a.coeff (n - 1) * b.coeff (n - k) - a.coeff n * b.coeff (n - k - 1) := by
  rw [thetaPrime_one, numCoeff_of_le a hn, denCoeff_of_le b hnk]

/-- Upper-Hessenberg last-column determinant recurrence for `asymptoteMatrix`, derived via
`asymptoteMatrix_eq_hessenbergColMatrix` and `Matrix.det_hessenbergColMatrix_succ`. -/
theorem det_asymptoteMatrix_succ (a b : R[X]) (n k j : ℕ) :
    (asymptoteMatrix a b n k (j + 1)).det =
      (-b.coeff (n - k)) ^ (j + 1) * numCoeff a n (j + 1) +
        ∑ α ∈ Finset.range (j + 1),
          (-b.coeff (n - k)) ^ (j - α) * denCoeff b n k (j + 1 - α) *
            (asymptoteMatrix a b n k α).det := by
  rw [asymptoteMatrix_eq_hessenbergColMatrix, Matrix.det_hessenbergColMatrix_succ,
    Finset.sum_range_succ']
  simp only [Finset.prod_const, Nat.card_Ico, Nat.sub_zero, hessenbergUpperParam_zero,
    Matrix.det_hessenbergColMatrix_zero, mul_one, hessenbergUpperParam_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← asymptoteMatrix_eq_hessenbergColMatrix, Nat.add_sub_add_right]

/-! ### 2. Subsection 3.2 bottom-row cofactor expansion and Lemma 2.2 -/

/-- At $m = 1$, `bottomExpansionMatrix a b n k j 1` is the $2 \times 2$ base minor
$\begin{vmatrix} a_n & a_{n-j} \\ b_{n-k} & b_{n-k-j} \end{vmatrix}$ (`main.tex`, lines
479--485). -/
theorem det_bottomExpansionMatrix_one (a b : R[X]) (n k j : ℕ) :
    (bottomExpansionMatrix a b n k j 1).det =
      a.coeff n * denCoeff b n k j - numCoeff a n j * b.coeff (n - k) := by
  rw [Matrix.det_fin_two]
  simp only [bottomExpansionMatrix_apply, Fin.isValue, Fin.val_zero, Nat.lt_one_iff, ↓reduceIte,
    numCoeff_zero, Fin.val_one, lt_self_iff_false, one_ne_zero, Nat.le_add_left,
    Nat.add_sub_cancel, zero_add, le_refl, tsub_self, denCoeff_zero]

/-- **Subsection 3.2 single bottom-row cofactor expansion (`main.tex`, lines 373--475).**
For every $m \le j$, expanding `bottomExpansionMatrix a b n k j (m + 1)` along its bottom
row yields
\[
  \det(M_{j, m+1}) = -b_{n-k} \det(M_{j, m}) + b_{n-k-(j-m)} \det(M_m).
\] -/
theorem det_bottomExpansionMatrix_succ (a b : R[X]) (n k : ℕ) {j m : ℕ} (hmj : m ≤ j) :
    (bottomExpansionMatrix a b n k j (m + 1)).det =
      -b.coeff (n - k) * (bottomExpansionMatrix a b n k j m).det +
        denCoeff b n k (j - m) * (asymptoteMatrix a b n k m).det := by
  let cPrev : Fin (m + 2) := ⟨m, by omega⟩
  let cLast : Fin (m + 2) := Fin.last (m + 1)
  rw [Matrix.det_succ_row (bottomExpansionMatrix a b n k j (m + 1)) (Fin.last (m + 1))]
  have hzero : ∀ c : Fin (m + 2), c ≠ cPrev → c ≠ cLast →
      (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (c : ℕ)) *
        bottomExpansionMatrix a b n k j (m + 1) (Fin.last (m + 1)) c *
        ((bottomExpansionMatrix a b n k j (m + 1)).submatrix
          (Fin.last (m + 1)).succAbove c.succAbove).det = 0 := by
    intro c hc1 hc2
    have hlt : (c : ℕ) < m := by
      have h1 : (c : ℕ) ≠ m := fun h ↦ hc1 (Fin.ext h)
      have h2 : (c : ℕ) ≠ m + 1 := fun h ↦ hc2 (Fin.ext h)
      omega
    have hentry : bottomExpansionMatrix a b n k j (m + 1) (Fin.last (m + 1)) c = 0 := by
      rw [bottomExpansionMatrix_apply]
      have hlt' : (c : ℕ) < m + 1 := by omega
      have hnotle : ¬(m + 1 ≤ (c : ℕ) + 1) := by omega
      simp [Fin.val_last, hlt', hnotle]
    rw [hentry, mul_zero, zero_mul]
  have hne : cPrev ≠ cLast := by
    intro h
    have : (cPrev : ℕ) = (cLast : ℕ) := congrArg Fin.val h
    simp [cPrev, cLast] at this
  rw [Finset.sum_eq_add cPrev cLast hne
    (fun c _ hc ↦ hzero c hc.1 hc.2)
    (fun h ↦ absurd (Finset.mem_univ cPrev) h)
    (fun h ↦ absurd (Finset.mem_univ cLast) h)]
  have hsubPrev :
      (bottomExpansionMatrix a b n k j (m + 1)).submatrix
          (Fin.last (m + 1)).succAbove cPrev.succAbove =
        bottomExpansionMatrix a b n k j m := by
    ext r c
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, bottomExpansionMatrix_apply,
      Fin.val_castSucc]
    by_cases hcm : (c : ℕ) < m
    · have hsucc : (cPrev.succAbove c : ℕ) = (c : ℕ) := by
        have hlt : c.castSucc < cPrev := Fin.lt_def.mpr hcm
        simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have hcm1 : (c : ℕ) < m + 1 := by omega
      simp [hsucc, hcm, hcm1]
    · have hcm_eq : (c : ℕ) = m := by
        have := c.isLt
        omega
      have hsucc : (cPrev.succAbove c : ℕ) = m + 1 := by
        have hle : cPrev ≤ c.castSucc := Fin.le_def.mpr (by simp [cPrev, hcm_eq])
        simp [Fin.succAbove_of_le_castSucc _ _ hle, hcm_eq]
      simp [hsucc, hcm]
  have hsubLast :
      (bottomExpansionMatrix a b n k j (m + 1)).submatrix
          (Fin.last (m + 1)).succAbove cLast.succAbove =
        asymptoteMatrix a b n k m := by
    ext r c
    simp only [Matrix.submatrix_apply, cLast, Fin.succAbove_last, bottomExpansionMatrix_apply,
      asymptoteMatrix_apply, Fin.val_castSucc]
    have hcm1 : (c : ℕ) < m + 1 := c.isLt
    simp [hcm1]
  have hentryPrev :
      bottomExpansionMatrix a b n k j (m + 1) (Fin.last (m + 1)) cPrev = b.coeff (n - k) := by
    rw [bottomExpansionMatrix_apply]
    simp [cPrev, Fin.val_last]
  have hentryLast :
      bottomExpansionMatrix a b n k j (m + 1) (Fin.last (m + 1)) cLast =
        denCoeff b n k (j - m) := by
    rw [bottomExpansionMatrix_apply]
    simp [cLast, Fin.val_last, hmj]
  have hsignPrev : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (cPrev : ℕ)) = -1 := by
    have hodd : Odd ((Fin.last (m + 1) : ℕ) + (cPrev : ℕ)) := ⟨m, by simp [cPrev]; ring⟩
    exact hodd.neg_one_pow
  have hsignLast : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (cLast : ℕ)) = 1 := by
    have heven : Even ((Fin.last (m + 1) : ℕ) + (cLast : ℕ)) := ⟨m + 1, by simp [cLast]⟩
    exact heven.neg_one_pow
  rw [hsubPrev, hsubLast, hentryPrev, hentryLast, hsignPrev, hsignLast]
  ring

private theorem det_bottomExpansionMatrix_iterated_aux (a b : R[X]) (n k j : ℕ) :
    ∀ d : ℕ, d + 1 ≤ j →
      (bottomExpansionMatrix a b n k j (d + 1)).det =
        (-b.coeff (n - k)) ^ d * (bottomExpansionMatrix a b n k j 1).det +
          ∑ s ∈ Finset.range d,
            (-b.coeff (n - k)) ^ (d - 1 - s) * denCoeff b n k (j - (s + 1)) *
              (asymptoteMatrix a b n k (s + 1)).det
  | 0, _ => by simp
  | d + 1, hdj => by
    have hle : d + 1 ≤ j := by omega
    rw [det_bottomExpansionMatrix_succ a b n k hle,
      det_bottomExpansionMatrix_iterated_aux a b n k j d hle,
      Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [Nat.add_sub_cancel]
    have hpow :
        -b.coeff (n - k) * ((-b.coeff (n - k)) ^ d * (bottomExpansionMatrix a b n k j 1).det) =
          (-b.coeff (n - k)) ^ (d + 1) * (bottomExpansionMatrix a b n k j 1).det := by
      rw [pow_succ']; ring
    have hsum :
        (∑ s ∈ Finset.range d,
          -b.coeff (n - k) *
            ((-b.coeff (n - k)) ^ (d - 1 - s) * denCoeff b n k (j - (s + 1)) *
              (asymptoteMatrix a b n k (s + 1)).det)) =
          ∑ s ∈ Finset.range d,
            (-b.coeff (n - k)) ^ (d - s) * denCoeff b n k (j - (s + 1)) *
              (asymptoteMatrix a b n k (s + 1)).det := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsd : s < d := Finset.mem_range.mp hs
      have hexp : d - s = (d - 1 - s) + 1 := by omega
      rw [hexp, pow_succ']; ring
    have hlast : d - d = 0 := Nat.sub_self d
    rw [hpow, hsum, hlast, pow_zero, one_mul, add_assoc]

/-- **Subsection 3.2 iterated bottom-row expansion (`main.tex`, lines 476--489).**
For every $j \ge 1$, iterating the bottom-row expansion $j - 1$ times expresses
$\det(M_j) = \theta_j' / (-1)^j$ in terms of the $2 \times 2$ minor
$\det(M_{j, 1}) = a_n b_{n-k-j} - a_{n-j} b_{n-k}$ and the lower determinants
$\det(M_1), \dots, \det(M_{j-1})$. -/
theorem det_asymptoteMatrix_iterated_bottom_expansion (a b : R[X]) (n k : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    (asymptoteMatrix a b n k j).det =
      (-b.coeff (n - k)) ^ (j - 1) *
          (a.coeff n * denCoeff b n k j - numCoeff a n j * b.coeff (n - k)) +
        ∑ s ∈ Finset.range (j - 1),
          (-b.coeff (n - k)) ^ (j - 2 - s) * denCoeff b n k (j - (s + 1)) *
            (asymptoteMatrix a b n k (s + 1)).det := by
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hiter := det_bottomExpansionMatrix_iterated_aux a b n k j (j - 1) (by omega)
  rw [hj_eq, bottomExpansionMatrix_self, det_bottomExpansionMatrix_one] at hiter
  exact hiter

/-- **Lemma 2.2 (`main.tex`, lines 283--286 and 484--507).**
Over any commutative ring $R$, multiplying the iterated bottom-row expansion
(`det_asymptoteMatrix_iterated_bottom_expansion`) by $(-1)^j$ yields the signed-determinant
recurrence
\[
  \theta_j' = a_{n-j} b_{n-k}^j - \sum_{\alpha=0}^{j-1} b_{n-k-(j-\alpha)} b_{n-k}^{j-1-\alpha}
    \theta_\alpha'.
\] -/
theorem lemma_2_2 (a b : R[X]) (n k j : ℕ) :
    thetaPrime a b n k j =
      numCoeff a n j * b.coeff (n - k) ^ j -
        ∑ α ∈ Finset.range j,
          denCoeff b n k (j - α) * b.coeff (n - k) ^ (j - 1 - α) * thetaPrime a b n k α := by
  cases j with
  | zero => simp [thetaPrime_zero]
  | succ m =>
    rw [thetaPrime_def, det_asymptoteMatrix_iterated_bottom_expansion a b n k (Nat.succ_pos m),
      mul_add]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hhead :
        (-1 : R) ^ (m + 1) *
            ((-b.coeff (n - k)) ^ m *
              (a.coeff n * denCoeff b n k (m + 1) - numCoeff a n (m + 1) * b.coeff (n - k))) =
          numCoeff a n (m + 1) * b.coeff (n - k) ^ (m + 1) -
            denCoeff b n k (m + 1) * b.coeff (n - k) ^ m * thetaPrime a b n k 0 := by
      have hneg : (-b.coeff (n - k)) ^ m = (-1 : R) ^ m * b.coeff (n - k) ^ m := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hsign : (-1 : R) ^ (m + 1) * (-1 : R) ^ m = -1 := by
        have hodd : Odd ((m + 1) + m) := ⟨m, by ring⟩
        rw [← pow_add]
        exact hodd.neg_one_pow
      calc
        (-1 : R) ^ (m + 1) *
            ((-b.coeff (n - k)) ^ m *
              (a.coeff n * denCoeff b n k (m + 1) - numCoeff a n (m + 1) * b.coeff (n - k)))
            = ((-1 : R) ^ (m + 1) * (-1 : R) ^ m) * b.coeff (n - k) ^ m *
                (a.coeff n * denCoeff b n k (m + 1) -
                  numCoeff a n (m + 1) * b.coeff (n - k)) := by
              rw [hneg]; ring
        _ = -1 * b.coeff (n - k) ^ m *
              (a.coeff n * denCoeff b n k (m + 1) -
                numCoeff a n (m + 1) * b.coeff (n - k)) := by rw [hsign]
        _ = numCoeff a n (m + 1) * b.coeff (n - k) ^ (m + 1) -
              denCoeff b n k (m + 1) * b.coeff (n - k) ^ m * thetaPrime a b n k 0 := by
            rw [thetaPrime_zero, pow_succ]; ring
    have htail :
        (-1 : R) ^ (m + 1) *
            (∑ s ∈ Finset.range m,
              (-b.coeff (n - k)) ^ (m + 1 - 2 - s) * denCoeff b n k (m + 1 - (s + 1)) *
                (asymptoteMatrix a b n k (s + 1)).det) =
          -(∑ s ∈ Finset.range m,
            denCoeff b n k (m + 1 - (s + 1)) * b.coeff (n - k) ^ (m - (s + 1)) *
              thetaPrime a b n k (s + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s < m := Finset.mem_range.mp hs
      have hexp1 : m + 1 - 2 - s = m - (s + 1) := by omega
      rw [hexp1, thetaPrime_def]
      have hneg : (-b.coeff (n - k)) ^ (m - (s + 1)) =
          (-1 : R) ^ (m - (s + 1)) * b.coeff (n - k) ^ (m - (s + 1)) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hs2 : (-1 : R) ^ (s + 1) * (-1 : R) ^ (s + 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have hsign : (-1 : R) ^ (m + 1) * ((-1 : R) ^ (m - (s + 1)) * (-1 : R) ^ (s + 1)) = -1 := by
        have hsum_exp : (m + 1) + (m - (s + 1) + (s + 1)) = 2 * m + 1 := by omega
        have hodd : Odd (2 * m + 1) := ⟨m, by ring⟩
        rw [← pow_add, ← pow_add, hsum_exp]
        exact hodd.neg_one_pow
      calc
        (-1 : R) ^ (m + 1) *
            ((-b.coeff (n - k)) ^ (m - (s + 1)) * denCoeff b n k (m + 1 - (s + 1)) *
              (asymptoteMatrix a b n k (s + 1)).det)
            = (-1 : R) ^ (m + 1) * (-1 : R) ^ (m - (s + 1)) * 1 *
                (denCoeff b n k (m + 1 - (s + 1)) * b.coeff (n - k) ^ (m - (s + 1)) *
                  (asymptoteMatrix a b n k (s + 1)).det) := by
              rw [hneg]; ring
        _ = (-1 : R) ^ (m + 1) * (-1 : R) ^ (m - (s + 1)) *
              ((-1 : R) ^ (s + 1) * (-1 : R) ^ (s + 1)) *
              (denCoeff b n k (m + 1 - (s + 1)) * b.coeff (n - k) ^ (m - (s + 1)) *
                (asymptoteMatrix a b n k (s + 1)).det) := by rw [hs2]
        _ = ((-1 : R) ^ (m + 1) * ((-1 : R) ^ (m - (s + 1)) * (-1 : R) ^ (s + 1))) *
              (denCoeff b n k (m + 1 - (s + 1)) * b.coeff (n - k) ^ (m - (s + 1)) *
                ((-1 : R) ^ (s + 1) * (asymptoteMatrix a b n k (s + 1)).det)) := by ring
        _ = -1 *
              (denCoeff b n k (m + 1 - (s + 1)) * b.coeff (n - k) ^ (m - (s + 1)) *
                ((-1 : R) ^ (s + 1) * (asymptoteMatrix a b n k (s + 1)).det)) := by rw [hsign]
        _ = -(denCoeff b n k (m + 1 - (s + 1)) * b.coeff (n - k) ^ (m - (s + 1)) *
              ((-1 : R) ^ (s + 1) * (asymptoteMatrix a b n k (s + 1)).det)) := by ring
    rw [hhead, htail, Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    ring

/-- Specialization of `lemma_2_2` when $j \le n$, writing $a_{n-j}$ directly as
`a.coeff (n - j)`. -/
theorem lemma_2_2_of_le (a b : R[X]) {n k j : ℕ} (hj : j ≤ n) :
    thetaPrime a b n k j =
      a.coeff (n - j) * b.coeff (n - k) ^ j -
        ∑ α ∈ Finset.range j,
          denCoeff b n k (j - α) * b.coeff (n - k) ^ (j - 1 - α) * thetaPrime a b n k α := by
  rw [lemma_2_2, numCoeff_of_le a hj]

end Lemma22

/-! ### 3. Subsection 3.1 coefficient identity and Lemma 2.1 -/

section Lemma21

variable {R : Type*} [CommRing R]

/-- **Subsection 3.1 coefficient cancellation identity (`main.tex`, lines 328--348).**
For every $z < \varphi$, expanding $\theta_z'$ via Lemma 2.2 in the $\alpha = z$ term and
canceling the remaining sum yields
\[
  a_{n-z} b_{n-k}^\varphi = \sum_{\alpha=0}^z b_{n-k-(z-\alpha)} b_{n-k}^{\varphi-1-\alpha}
    \theta_\alpha'.
\] -/
theorem coeff_cancel_identity (a b : R[X]) (n k : ℕ) {φ z : ℕ} (hz : z < φ) :
    numCoeff a n z * b.coeff (n - k) ^ φ =
      ∑ α ∈ Finset.range (z + 1),
        denCoeff b n k (z - α) * b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α := by
  rw [Finset.sum_range_succ, Nat.sub_self, denCoeff_zero, lemma_2_2 a b n k z]
  have hlead :
      b.coeff (n - k) * b.coeff (n - k) ^ (φ - 1 - z) *
          (numCoeff a n z * b.coeff (n - k) ^ z) =
        numCoeff a n z * b.coeff (n - k) ^ φ := by
    have hexp : 1 + (φ - 1 - z) + z = φ := by omega
    calc
      b.coeff (n - k) * b.coeff (n - k) ^ (φ - 1 - z) *
          (numCoeff a n z * b.coeff (n - k) ^ z)
          = numCoeff a n z *
              (b.coeff (n - k) ^ 1 * b.coeff (n - k) ^ (φ - 1 - z) *
                b.coeff (n - k) ^ z) := by rw [pow_one]; ring
      _ = numCoeff a n z * b.coeff (n - k) ^ (1 + (φ - 1 - z) + z) := by
            rw [← pow_add, ← pow_add]
      _ = numCoeff a n z * b.coeff (n - k) ^ φ := by rw [hexp]
  have htail :
      b.coeff (n - k) * b.coeff (n - k) ^ (φ - 1 - z) *
          (∑ α ∈ Finset.range z,
            denCoeff b n k (z - α) * b.coeff (n - k) ^ (z - 1 - α) * thetaPrime a b n k α) =
        ∑ α ∈ Finset.range z,
          denCoeff b n k (z - α) * b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαz : α < z := Finset.mem_range.mp hα
    have hexp : 1 + (φ - 1 - z) + (z - 1 - α) = φ - 1 - α := by omega
    calc
      b.coeff (n - k) * b.coeff (n - k) ^ (φ - 1 - z) *
          (denCoeff b n k (z - α) * b.coeff (n - k) ^ (z - 1 - α) * thetaPrime a b n k α)
          = denCoeff b n k (z - α) *
              (b.coeff (n - k) ^ 1 * b.coeff (n - k) ^ (φ - 1 - z) *
                b.coeff (n - k) ^ (z - 1 - α)) * thetaPrime a b n k α := by
            rw [pow_one]; ring
      _ = denCoeff b n k (z - α) *
            b.coeff (n - k) ^ (1 + (φ - 1 - z) + (z - 1 - α)) * thetaPrime a b n k α := by
            rw [← pow_add, ← pow_add]
      _ = denCoeff b n k (z - α) * b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α := by
            rw [hexp]
  rw [mul_sub, hlead, htail, add_sub_cancel]

/-- The numerator difference polynomial from Lemma 2.1 and Subsection 3.1 (`main.tex`, lines 313
and 321):
\[
  P_\varphi(x) = \sum_{r=0}^n a_r b_{n-k}^\varphi x^r - \left(\sum_{i=0}^{n-k} b_i x^i\right)
    \left(\sum_{\alpha=0}^{\varphi-1} b_{n-k}^{\varphi-1-\alpha} \theta_\alpha'
      x^{k-\alpha}\right).
\] -/
noncomputable def lemma21Poly (a b : R[X]) (n k φ : ℕ) : R[X] :=
  Polynomial.C (b.coeff (n - k) ^ φ) * a -
    b * ∑ α ∈ Finset.range φ,
      Polynomial.monomial (k - α) (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α)

theorem lemma21Poly_def (a b : R[X]) (n k φ : ℕ) :
    lemma21Poly a b n k φ =
      Polynomial.C (b.coeff (n - k) ^ φ) * a -
        b * ∑ α ∈ Finset.range φ,
          Polynomial.monomial (k - α)
            (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α) := by rfl

private theorem coeff_mul_monomial_eq (b : R[X]) (d m : ℕ) (c : R) :
    (b * Polynomial.monomial d c).coeff m =
      if d ≤ m then b.coeff (m - d) * c else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow']
  split_ifs with h
  · rw [Polynomial.coeff_mul_C]
  · rfl

private theorem coeff_lemma21_product_sub (a b : R[X]) {n k φ z : ℕ}
    (hkn : k ≤ n) (hb : b.natDegree ≤ n - k) (hφ : φ ≤ k + 1) (hz : z ≤ n) :
    (b * ∑ α ∈ Finset.range φ,
        Polynomial.monomial (k - α)
          (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α)).coeff (n - z) =
      ∑ α ∈ Finset.range (min φ (z + 1)),
        denCoeff b n k (z - α) * b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α := by
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hsplit : min φ (z + 1) ≤ φ := Nat.min_le_left φ (z + 1)
  rw [← Finset.sum_range_add_sum_Ico _ hsplit]
  have htail :
      (∑ α ∈ Finset.Ico (min φ (z + 1)) φ,
        (b * Polynomial.monomial (k - α)
          (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α)).coeff (n - z)) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_mem := Finset.mem_Ico.mp hα
    have hmin_le : min φ (z + 1) ≤ α := hα_mem.1
    have hαφ : α < φ := hα_mem.2
    have hαz : z < α := by omega
    have hαk : α ≤ k := by omega
    rw [coeff_mul_monomial_eq]
    split_ifs with hle
    · have hgt : b.natDegree < n - z - (k - α) := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · rfl
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_lt : α < min φ (z + 1) := Finset.mem_range.mp hα
  have hαφ : α < φ := Nat.lt_of_lt_of_le hα_lt (Nat.min_le_left _ _)
  have hαz : α ≤ z := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hα_lt (Nat.min_le_right _ _))
  have hαk : α ≤ k := by omega
  rw [coeff_mul_monomial_eq]
  by_cases hznk : z - α ≤ n - k
  · have hle : k - α ≤ n - z := by omega
    have hsub : n - z - (k - α) = n - k - (z - α) := by omega
    simp only [hle, ↓reduceIte, hsub, denCoeff_of_le b hznk, mul_assoc]
  · have hgt : n - k < z - α := by omega
    have hnotle : ¬(k - α ≤ n - z) := by omega
    simp only [hnotle, ↓reduceIte, denCoeff_of_gt b hgt, zero_mul]

/-- **Lemma 2.1 (`main.tex`, lines 268--272 and 310--348).**
For polynomials $a, b \in R[X]$ with $k \le n$, $\deg a \le n$, and $\deg b \le n - k$, and for
$\varphi \le k + 1$, every term of `lemma21Poly a b n k φ` where the power $m$ of $x$ satisfies
$m > n - \varphi$ (written without $\mathbb{N}$-subtraction truncation as $n < m + \varphi$) has
coefficient zero. -/
theorem lemma_2_1 (a b : R[X]) {n k φ m : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hφ : φ ≤ k + 1) (hm : n < m + φ) :
    (lemma21Poly a b n k φ).coeff m = 0 := by
  rw [lemma21Poly_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  by_cases hmn : m ≤ n
  · obtain ⟨z, hz, rfl⟩ : ∃ z < φ, m = n - z := ⟨n - m, by omega, by omega⟩
    have hzn : z ≤ n := by omega
    rw [coeff_lemma21_product_sub a b hkn hb hφ hzn]
    have hmin : min φ (z + 1) = z + 1 := Nat.min_eq_right (by omega)
    rw [hmin, ← coeff_cancel_identity a b n k hz, numCoeff_of_le a hzn, mul_comm, sub_self]
  · have hgt_a : a.natDegree < m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_a, mul_zero]
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hprod_zero :
        (∑ α ∈ Finset.range φ,
          (b * Polynomial.monomial (k - α)
            (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α)).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hαφ : α < φ := Finset.mem_range.mp hα
      have hαk : α ≤ k := by omega
      rw [coeff_mul_monomial_eq]
      split_ifs with hle
      · have hgt_b : b.natDegree < m - (k - α) := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_b, zero_mul]
      · rfl
    rw [hprod_zero, sub_self]

/-- Corollary of `lemma_2_1` under the $\mathbb{N}$-subtraction condition $n - \varphi < m$. -/
theorem lemma_2_1_of_sub_lt (a b : R[X]) {n k φ m : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hφ : φ ≤ k + 1) (hm : n - φ < m) :
    (lemma21Poly a b n k φ).coeff m = 0 :=
  lemma_2_1 a b hkn ha hb hφ (by omega)

/-- **Leading surviving coefficient of `lemma21Poly` (`main.tex`, lines 274--290).**
For $\varphi \le k \le n$ and $\deg b \le n - k$, the coefficient of $x^{n-\varphi}$ in
`lemma21Poly a b n k φ` equals $\theta_\varphi'$. -/
theorem coeff_lemma21Poly_sub (a b : R[X]) {n k φ : ℕ}
    (hkn : k ≤ n) (hb : b.natDegree ≤ n - k) (hφ : φ ≤ k) :
    (lemma21Poly a b n k φ).coeff (n - φ) = thetaPrime a b n k φ := by
  have hφn : φ ≤ n := le_trans hφ hkn
  have hφ1 : φ ≤ k + 1 := by omega
  rw [lemma21Poly_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    coeff_lemma21_product_sub a b hkn hb hφ1 hφn]
  have hmin : min φ (φ + 1) = φ := Nat.min_eq_left (by omega)
  rw [hmin, mul_comm (b.coeff (n - k) ^ φ), ← lemma_2_2_of_le a b hφn]

/-- **Lemma 2.1 at $\varphi = k$ (`main.tex`, line 270).**
When $\varphi = k$, the exponent $x^{\varphi-\alpha}$ printed on line 270 coincides verbatim with
$x^{k-\alpha}$ on line 321, and all terms of degree $m > n - k$ vanish. -/
theorem lemma_2_1_at_k (a b : R[X]) {n k m : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k) (hm : n - k < m) :
    (Polynomial.C (b.coeff (n - k) ^ k) * a -
        b * ∑ α ∈ Finset.range k,
          Polynomial.monomial (k - α)
            (b.coeff (n - k) ^ (k - 1 - α) * thetaPrime a b n k α)).coeff m = 0 :=
  lemma_2_1_of_sub_lt a b hkn ha hb (Nat.le_succ k) hm

/-- The literal unshifted polynomial printed on line 270 of `main.tex` with exponent
$x^{\varphi-\alpha}$ instead of $x^{k-\alpha}$ (omitting the factor $x^{k-\varphi}$ when putting
Equation (21) over a common denominator). -/
noncomputable def lemma21UnshiftedPoly (a b : R[X]) (n k φ : ℕ) : R[X] :=
  Polynomial.C (b.coeff (n - k) ^ φ) * a -
    b * ∑ α ∈ Finset.range φ,
      Polynomial.monomial (φ - α) (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α)

theorem lemma21UnshiftedPoly_def (a b : R[X]) (n k φ : ℕ) :
    lemma21UnshiftedPoly a b n k φ =
      Polynomial.C (b.coeff (n - k) ^ φ) * a -
        b * ∑ α ∈ Finset.range φ,
          Polynomial.monomial (φ - α)
            (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α) := by rfl

/-- **Counterexample to the unshifted exponent $x^{\varphi-\alpha}$ on line 270 when
$\varphi < k$.**
On Example 1.1 (`main.tex`, line 31: $a(x) = 8x^3 + 7$, $b(x) = x - 4$, $n = 3$, $k = 2$) at
$\varphi = 1 < k$, all standing hypotheses hold ($a.\mathrm{natDegree} = 3 \le n$,
$b.\mathrm{natDegree} = 1 \le n - k$, $b_{n-k} = 1 \ne 0$, $1 \le \varphi \le k$), and the degree
$m = 3 > n - \varphi = 2$ coefficient of the shifted polynomial `lemma21Poly` is $0$, whereas the
degree-$3$ coefficient of the unshifted polynomial `lemma21UnshiftedPoly` is $8 \ne 0$. -/
theorem lemma_2_1_unshifted_counterexample :
    let a : ℤ[X] := Polynomial.monomial 3 8 + Polynomial.C 7
    let b : ℤ[X] := Polynomial.X - Polynomial.C 4
    (lemma21Poly a b 3 2 1).coeff 3 = 0 ∧
      (lemma21UnshiftedPoly a b 3 2 1).coeff 3 = 8 ∧
      (lemma21UnshiftedPoly a b 3 2 1).coeff 3 ≠ 0 := by
  have h1 :
      (lemma21Poly (Polynomial.monomial 3 (8 : ℤ) + Polynomial.C 7)
        (Polynomial.X - Polynomial.C 4) 3 2 1).coeff 3 = 0 := by
    simp [lemma21Poly_def, thetaPrime_zero, coeff_mul_monomial_eq, Polynomial.coeff_X]
  have h2 :
      (lemma21UnshiftedPoly (Polynomial.monomial 3 (8 : ℤ) + Polynomial.C 7)
        (Polynomial.X - Polynomial.C 4) 3 2 1).coeff 3 = 8 := by
    simp [lemma21UnshiftedPoly_def, thetaPrime_zero, coeff_mul_monomial_eq, Polynomial.coeff_X]
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  decide

/-- **Refutation of the literal unshifted-exponent display (`main.tex`, line 270) over
$\mathbb{R}[X]$ under all standing and local hypotheses.**
Even restricting to $0 < k < n$, $\deg a = n$, $\deg b = n - k$, $a_n \ne 0$, $b_{n-k} \ne 0$,
and $1 \le \varphi \le k$, the unshifted expression `lemma21UnshiftedPoly` fails to vanish at
degree $m > n - \varphi$, as witnessed on Example 1.1 ($a(x) = 8x^3 + 7$, $b(x) = x - 4$,
$n = 3$, $k = 2$, $\varphi = 1$, $m = 3$). -/
theorem not_lemma_2_1_unshifted :
    ¬ ∀ (a b : ℝ[X]) {n k φ m : ℕ},
      0 < k → k < n → a.natDegree = n → b.natDegree = n - k →
      a.coeff n ≠ 0 → b.coeff (n - k) ≠ 0 → 1 ≤ φ → φ ≤ k → n - φ < m →
      (lemma21UnshiftedPoly a b n k φ).coeff m = 0 := by
  intro h
  let a : ℝ[X] := Polynomial.monomial 3 8 + Polynomial.C 7
  let b : ℝ[X] := Polynomial.X - Polynomial.C 4
  have ha_deg : a.natDegree = 3 := by
    dsimp [a]
    compute_degree!
  have hb_deg : b.natDegree = 3 - 2 := by
    dsimp [b]
    compute_degree!
  have ha0 : a.coeff 3 ≠ 0 := by simp [a]
  have hb0 : b.coeff (3 - 2) ≠ 0 := by simp [b]
  have hzero :=
    h a b (n := 3) (k := 2) (φ := 1) (m := 3)
      (by decide) (by decide) ha_deg hb_deg ha0 hb0 le_rfl (by decide) (by decide)
  have hval : (lemma21UnshiftedPoly a b 3 2 1).coeff 3 = 8 := by
    simp [lemma21UnshiftedPoly_def, a, b, thetaPrime_zero, coeff_mul_monomial_eq,
      Polynomial.coeff_X]
  rw [hval] at hzero
  norm_num at hzero

/-- **Refutation of the literal unshifted-exponent display (`main.tex`, line 270) for
$\varphi \ge 2$.**
Matching the strict inductive-step range $2 \le \varphi \le k$ ($\varphi - 1 \in \mathbb{Z}^+$ on
line 211), the unshifted expression still fails to vanish at degree $m > n - \varphi$ whenever
$\varphi < k$, as witnessed by $a(x) = x^4 + 1$, $b(x) = x - 1$ ($n = 4$, $k = 3$, $\varphi = 2$,
$m = 4 > n - \varphi = 2$). -/
theorem not_lemma_2_1_unshifted_ge_two :
    ¬ ∀ (a b : ℝ[X]) {n k φ m : ℕ},
      0 < k → k < n → a.natDegree = n → b.natDegree = n - k →
      a.coeff n ≠ 0 → b.coeff (n - k) ≠ 0 → 2 ≤ φ → φ ≤ k → n - φ < m →
      (lemma21UnshiftedPoly a b n k φ).coeff m = 0 := by
  intro h
  let a : ℝ[X] := Polynomial.monomial 4 1 + Polynomial.C 1
  let b : ℝ[X] := Polynomial.X - Polynomial.C 1
  have ha_deg : a.natDegree = 4 := by
    dsimp [a]
    compute_degree!
  have hb_deg : b.natDegree = 4 - 3 := by
    dsimp [b]
    compute_degree!
  have ha0 : a.coeff 4 ≠ 0 := by simp [a, Polynomial.coeff_one]
  have hb0 : b.coeff (4 - 3) ≠ 0 := by simp [b, Polynomial.coeff_one, Polynomial.coeff_X]
  have hzero :=
    h a b (n := 4) (k := 3) (φ := 2) (m := 4)
      (by decide) (by decide) ha_deg hb_deg ha0 hb0 le_rfl (by decide) (by decide)
  have hprod :
      (b * ∑ α ∈ Finset.range 2,
        Polynomial.monomial (2 - α)
          (b.coeff (4 - 3) ^ (2 - 1 - α) * thetaPrime a b 4 3 α)).coeff 4 = 0 := by
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have hsum_deg :
        (∑ α ∈ Finset.range 2,
          Polynomial.monomial (2 - α)
            (b.coeff (4 - 3) ^ (2 - 1 - α) * thetaPrime a b 4 3 α)).natDegree ≤ 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
      exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
    omega
  have hval : (lemma21UnshiftedPoly a b 4 3 2).coeff 4 = 1 := by
    rw [lemma21UnshiftedPoly_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hprod, sub_zero]
    simp [a, b, Polynomial.coeff_one, Polynomial.coeff_X]
  rw [hval] at hzero
  norm_num at hzero

end Lemma21

end Papers.arxiv_2104_06185
