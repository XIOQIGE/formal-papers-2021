module

/- Source paper attribution (adapted work):
Dae San Kim, Hye Kyung Kim, Taekyun Kim, Hyunseok Lee, and Seongho Park,
"Multi-Lah numbers and multi-Stirling numbers of the first kind", arXiv:2106.10917 (2021-06-21),
https://arxiv.org/abs/2106.10917. Copyright (c) 2021 the authors.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.MultiStirling
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

import TauCeti.Analysis.Analytic.OfScalars

/-!
# Multiple Logarithm, Derivatives, and All-Ones Specialization

Develops $\mathrm{Li}_{k_1, \dots, k_r}(z)$ over $k \in \mathrm{List}\,\mathbb{Z}$ reusing
`MultiLogarithm.multiLogCoeff`, `PowerSeries.multiLog`, and `MultipleZeta.multiplePolylog`:
rational coefficient helpers, shifted series $X^{-|k|} \mathrm{Li}_k(X)$, formal Eqs. (11)–(13),
complex and real analytic realizations `multiLogC` and `multiLogR` on the unit disk/interval,
differential recurrences, the bridge to `MultipleZeta.multiplePolylog`, and the all-ones
specialization to $(-\log(1 - z))^r / r!$ and unsigned Stirling numbers (`main.tex`, §§1–2:
Eq. `(8)` → `multiLogC`/`multiLogR`/`hasSum_multiLogC`; Eq. `(11)` → `*_concat*`;
Eq. `(12)` → `*_concat_one*`; Eqs. `(13)–(15)` → `*_replicate_one*`,
`hasSum_stirlingFirst_mul_pow_div_factorial_*`).
-/

public section

namespace Papers.arxiv_2106_10917

open Finset PowerSeries PaperLib
open scoped NNReal ENNReal

/-! ### Helper lemmas on canonical `MultiLogarithm.multiLogCoeff` -/

/-- For any nonempty index list $k$, `MultiLogarithm.multiLogCoeff k 0` vanishes. -/
theorem multiLogCoeff_zero_of_ne_nil {k : List ℤ} (hk : k ≠ []) :
    MultiLogarithm.multiLogCoeff k 0 = 0 :=
  MultiLogarithm.multiLogCoeff_eq_zero_of_lt (List.length_pos_of_ne_nil hk)

/-- Every rational Taylor coefficient `MultiLogarithm.multiLogCoeff k n` is nonnegative. -/
theorem multiLogCoeff_nonneg (k : List ℤ) (n : ℕ) : 0 ≤ MultiLogarithm.multiLogCoeff k n := by
  by_cases hk : k = []
  · subst hk; rw [MultiLogarithm.multiLogCoeff_nil]; split_ifs <;> norm_num
  · rw [MultiLogarithm.multiLogCoeff_eq_sum_strictMono hk n]
    exact Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (zpow_nonneg (by positivity) _)

/-- Successor partial-sum formula for `MultiLogarithm.multiLogCoeff`. -/
theorem multiLogCoeff_concat_succ_eq_sum (k : List ℤ) (a : ℤ) (n : ℕ) :
    MultiLogarithm.multiLogCoeff (k ++ [a]) (n + 1) =
      ((n : ℚ) + 1) ^ (-a) * ∑ m ∈ Finset.range (n + 1), MultiLogarithm.multiLogCoeff k m := by
  rw [MultiLogarithm.multiLogCoeff_concat_succ, MultiLogarithm.sum_range_succ_multiLogCoeff,
    zpow_neg]

/-- Degree-rescaling identity $n \cdot \mathrm{multiLogCoeff}\,(k \mathbin{+\!+} [a])\,n =
\mathrm{multiLogCoeff}\,(k \mathbin{+\!+} [a - 1])\,n$. -/
theorem natCast_mul_multiLogCoeff_concat (k : List ℤ) (a : ℤ) (n : ℕ) :
    (n : ℚ) * MultiLogarithm.multiLogCoeff (k ++ [a]) n =
      MultiLogarithm.multiLogCoeff (k ++ [a - 1]) n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [multiLogCoeff_concat_succ_eq_sum, multiLogCoeff_concat_succ_eq_sum]
    have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, neg_sub, sub_eq_add_neg, add_comm 1 (-a), zpow_add₀ hpos, zpow_one]; ring

/-- All-ones Taylor coefficient evaluation
$\mathrm{multiLogCoeff}(\{1\}^r, n) = \genfrac{[}{]}{0pt}{}{n}{r} / n!$. -/
theorem multiLogCoeff_replicate_one (r n : ℕ) :
    MultiLogarithm.multiLogCoeff (List.replicate r 1) n =
      (Nat.stirlingFirst n r : ℚ) / (n.factorial : ℚ) := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← MultiLogarithm.multiStirlingFirst_replicate_one r n,
    MultiLogarithm.multiStirlingFirst_def, mul_div_cancel_left₀ _ hn]

/-- Concrete Taylor coefficient evaluation $\mathrm{multiLogCoeff}([1, 1], 2) = 1/2$. -/
theorem multiLogCoeff_two_ones : MultiLogarithm.multiLogCoeff [1, 1] 2 = 1 / 2 := by
  rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiLogCoeff_replicate_one]
  norm_num [Nat.stirlingFirst]

/-- Shifted-index absolute summability
$\sum_{n=0}^{\infty} |\mathrm{multiLogCoeff}\,k\,(n + d)|\, r^n$ for $0 < r < 1$. -/
theorem summable_abs_multiLogCoeff_add_mul_pow (k : List ℤ) (d : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(MultiLogarithm.multiLogCoeff k (n + d) : ℝ)| * r ^ n := by
  set C : ℕ := k.length + (k.map Int.natAbs).sum
  have hnorm_r : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0.le] using hr1
  have h0 : Summable fun n : ℕ ↦ ((n + (d + 1) : ℕ) : ℝ) ^ C * r ^ (n + (d + 1)) := by
    simpa [Function.comp_def, norm_mul, norm_pow, Real.norm_natCast,
      Real.norm_of_nonneg hr0.le] using
      (summable_norm_pow_mul_geometric_of_norm_lt_one C hnorm_r).comp_injective
        (add_left_injective (d + 1))
  have hbase : Summable fun n : ℕ ↦ ((n + (d + 1) : ℕ) : ℝ) ^ C * r ^ n :=
    (h0.mul_left (r ^ (d + 1))⁻¹).congr fun n ↦ by
      rw [pow_add r n (d + 1)]; field_simp [pow_ne_zero (d + 1) hr0.ne']
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hbase
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le n)
  simpa only [Rat.cast_abs, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
    Nat.cast_add, Nat.cast_one, add_assoc] using
    (Rat.cast_le (K := ℝ)).mpr (MultiLogarithm.abs_multiLogCoeff_le k (n + d))

/-- Absolute summability of $\sum_{n=0}^{\infty} \mathrm{multiLogCoeff}\,k\,n\,z^n$ on
$\lVert z \rVert < 1$. -/
theorem summable_norm_multiLogCoeff_mul_pow (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(MultiLogarithm.multiLogCoeff k n : ℂ) * z ^ n‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (Finset.mem_singleton.not.mp hn)]
  · exact (summable_abs_multiLogCoeff_add_mul_pow k 0 (norm_pos_iff.mpr hz0) hz).congr fun n ↦ by
      rw [add_zero, norm_mul, norm_pow, Complex.norm_ratCast]

/-! ### Shifted formal multiple logarithm series and formal Eqs. (11)–(13) -/

section FormalMultiLog

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The shifted formal power series $X^{-|k|} \mathrm{Li}_k(X) \in R\llbracket X \rrbracket$. -/
def multiLogDivXPow (k : List ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (MultiLogarithm.multiLogCoeff k (n + k.length))

variable {R}

/-- Definitional unfolding of `multiLogDivXPow`. -/
theorem multiLogDivXPow_def (k : List ℤ) :
    multiLogDivXPow R k = PowerSeries.mk fun n ↦
      algebraMap ℚ R (MultiLogarithm.multiLogCoeff k (n + k.length)) := by rfl

/-- Coefficient of $X^n$ in `multiLogDivXPow R k`. -/
@[simp, grind =]
theorem coeff_multiLogDivXPow (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (multiLogDivXPow R k) =
      algebraMap ℚ R (MultiLogarithm.multiLogCoeff k (n + k.length)) := by
  rw [multiLogDivXPow_def, PowerSeries.coeff_mk]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `multiLogDivXPow`. -/
@[simp]
theorem map_multiLogDivXPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : List ℤ) :
    PowerSeries.map f (multiLogDivXPow R k) = multiLogDivXPow S k := by
  ext n; simp [RingHom.map_rat_algebraMap]

/-- Empty-index identity `multiLogDivXPow R [] = 1`. -/
@[simp]
theorem multiLogDivXPow_nil : multiLogDivXPow R [] = 1 := by ext n; cases n <;> simp

/-- Constant coefficient of `multiLogDivXPow R k`. -/
@[simp]
theorem constantCoeff_multiLogDivXPow (k : List ℤ) :
    PowerSeries.constantCoeff (multiLogDivXPow R k) =
      algebraMap ℚ R (MultiLogarithm.multiLogCoeff k k.length) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_multiLogDivXPow, zero_add]

/-- Vanishing of coefficients below the depth $|k|$ in `PowerSeries.multiLog R k`. -/
theorem coeff_multiLog_of_lt {k : List ℤ} {n : ℕ} (hn : n < k.length) :
    PowerSeries.coeff n (PowerSeries.multiLog R k) = 0 := by
  rw [PowerSeries.coeff_multiLog, MultiLogarithm.multiLogCoeff_eq_zero_of_lt hn, map_zero]

/-- Factorization $\mathrm{Li}_k(X) = X^{|k|} \cdot \mathrm{multiLogDivXPow}\,R\,k$. -/
theorem multiLog_eq_X_pow_mul_divXPow (k : List ℤ) :
    PowerSeries.multiLog R k = (PowerSeries.X : R⟦X⟧) ^ k.length * multiLogDivXPow R k := by
  ext n; rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_multiLog, coeff_multiLogDivXPow, Nat.sub_add_cancel h]
  · exact coeff_multiLog_of_lt (lt_of_not_ge h)

/-- Formal Eq. (11):
$X\, \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_{k \mathbin{+\!+} [a]}(X) =
\mathrm{Li}_{k \mathbin{+\!+} [a - 1]}(X)$. -/
theorem X_mul_derivative_multiLog_concat_eq11 (k : List ℤ) (a : ℤ) :
    (PowerSeries.X : R⟦X⟧) * d⁄dX (PowerSeries.multiLog R (k ++ [a])) =
      PowerSeries.multiLog R (k ++ [a - 1]) :=
  PowerSeries.X_mul_derivative_multiLog_concat k a

/-- Formal Eq. (12):
$(1 - X)\, \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_{k \mathbin{+\!+} [1]}(X) = \mathrm{Li}_k(X)$.
-/
theorem one_sub_X_mul_derivative_multiLog_concat_one_eq12 (k : List ℤ) :
    (1 - (PowerSeries.X : R⟦X⟧)) * d⁄dX (PowerSeries.multiLog R (k ++ [1])) =
      PowerSeries.multiLog R k :=
  PowerSeries.one_sub_X_mul_derivative_multiLog_concat_one k

/-- Formal Eq. (13): $\mathrm{Li}_{\{1\}^r}(X) = \frac{1}{r!} (-\log(1 - X))^r$. -/
theorem multiLog_replicate_one_eq13 (r : ℕ) :
    PowerSeries.multiLog R (List.replicate r 1) =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) •
        (-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) ^ r :=
  PowerSeries.multiLog_replicate_one r

end FormalMultiLog

/-! ### Complex analytic multiple logarithm -/

/-- Complex multiple logarithm
$\mathrm{Li}_{k_1, \dots, k_r}(z) =
  \sum_{0 < m_1 < \cdots < m_r} \frac{z^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$,
with $\mathrm{Li}_{\varnothing}(z) = 1$. -/
noncomputable def multiLogC (k : List ℤ) (z : ℂ) : ℂ :=
  match k with
  | [] => 1
  | a :: rest => ∑' m : {m : Fin (a :: rest).length → ℕ // StrictMono m},
      z ^ (m.1 (Fin.last rest.length) + 1) *
        ∏ i : Fin (a :: rest).length, ((m.1 i + 1 : ℂ) ^ (-(a :: rest)[i]))

/-- Explicit series definition of `multiLogC`. -/
theorem multiLogC_def (k : List ℤ) (z : ℂ) :
    multiLogC k z = match k with
      | [] => 1
      | a :: rest => ∑' m : {m : Fin (a :: rest).length → ℕ // StrictMono m},
          z ^ (m.1 (Fin.last rest.length) + 1) *
            ∏ i : Fin (a :: rest).length, ((m.1 i + 1 : ℂ) ^ (-(a :: rest)[i])) := by rfl

/-- Empty-index evaluation $\mathrm{Li}_{\varnothing}(z) = 1$. -/
@[simp, grind =]
theorem multiLogC_nil (z : ℂ) : multiLogC [] z = 1 := by rfl

/-- Origin evaluation $\mathrm{Li}_{a, \mathrm{rest}}(0) = 0$. -/
@[simp, grind =]
theorem multiLogC_zero (a : ℤ) (rest : List ℤ) : multiLogC (a :: rest) 0 = 0 := by
  rw [multiLogC_def]; simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero]

private def strictMonoFinOneEquiv : {m : Fin 1 → ℕ // StrictMono m} ≃ ℕ :=
  ⟨fun m ↦ m.1 0,
   fun n ↦ ⟨fun _ ↦ n, fun i j hij ↦ absurd hij (by simp [Subsingleton.elim i j])⟩,
   fun m ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]), fun _ ↦ rfl⟩

/-- Depth-$1$ evaluation $\mathrm{Li}_a(z) = \sum_{n=0}^{\infty} \frac{z^{n+1}}{(n+1)^a}$. -/
@[simp, grind =]
theorem multiLogC_singleton (a : ℤ) (z : ℂ) :
    multiLogC [a] z = ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ a) := by
  rw [multiLogC_def, ← strictMonoFinOneEquiv.tsum_eq]
  exact tsum_congr fun n ↦ by simp [strictMonoFinOneEquiv, zpow_neg, div_eq_mul_inv]

/-- Schwarz reflection symmetry $\mathrm{Li}_k(\overline{z}) = \overline{\mathrm{Li}_k(z)}$. -/
@[simp]
theorem multiLogC_conj (k : List ℤ) (z : ℂ) :
    multiLogC k (starRingEnd ℂ z) = starRingEnd ℂ (multiLogC k z) := by
  cases k with
  | nil => simp
  | cons a rest =>
    rw [multiLogC_def, multiLogC_def, Complex.conj_tsum]
    exact tsum_congr fun m ↦ by
      simp only [map_mul, map_pow, map_prod, map_zpow₀, map_add, map_natCast, map_one]

private abbrev StrictMonoLastFin (m n : ℕ) :=
  {u : Fin m → Fin n // StrictMono u ∧ ∀ i : Fin m, (i : ℕ) + 1 = m → (u i : ℕ) + 1 = n}

private lemma sigma_fin_eq {r n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (u₁ : StrictMonoLastFin (r + 1) n₁) (u₂ : StrictMonoLastFin (r + 1) n₂)
    (hu : ∀ i, (u₁.1 i : ℕ) = (u₂.1 i : ℕ)) :
    (⟨n₁, u₁⟩ : Σ n : ℕ, StrictMonoLastFin (r + 1) n) = ⟨n₂, u₂⟩ := by
  subst hn; congr 1; exact Subtype.ext (funext fun i ↦ Fin.ext (hu i))

private def strictMonoNatLastEquiv (r : ℕ) :
    {m : Fin (r + 1) → ℕ // StrictMono m} ≃ Σ n : ℕ, StrictMonoLastFin (r + 1) n where
  toFun m := ⟨m.1 (Fin.last r) + 1,
    ⟨fun i ↦ ⟨m.1 i, Nat.lt_succ_of_le (m.2.monotone (Fin.le_last i))⟩,
     fun _ _ hij ↦ m.2 hij,
     fun i hi ↦ by have h : i = Fin.last r := Fin.ext (by simp; omega); subst h; rfl⟩⟩
  invFun p := ⟨fun i ↦ (p.2.1 i : ℕ), fun _ _ hij ↦ p.2.2.1 hij⟩
  left_inv _ := rfl
  right_inv p := sigma_fin_eq (p.2.2.2 (Fin.last r) (by simp)) _ p.2 fun _ ↦ rfl

private def fiberProdRat (k : List ℤ) {n : ℕ} (u : StrictMonoLastFin k.length n) : ℚ :=
  ∏ i : Fin k.length, (((u.1 i : ℕ) + 1 : ℚ) ^ k[i])⁻¹

private lemma fiberTerm_eq (a : ℤ) (rest : List ℤ) (z : ℂ) {n : ℕ}
    (u : StrictMonoLastFin (a :: rest).length n) :
    z ^ ((u.1 (Fin.last rest.length) : ℕ) + 1) *
        ∏ i : Fin (a :: rest).length, (((u.1 i : ℕ) : ℂ) + 1) ^ (-(a :: rest)[i]) =
      z ^ n * (((fiberProdRat (a :: rest) u : ℝ) : ℂ)) := by
  rw [u.2.2 (Fin.last rest.length) (by simp), fiberProdRat]; simp_rw [zpow_neg]; push_cast; rfl

private lemma sum_fiber_multiLogCTerm (a : ℤ) (rest : List ℤ) (z : ℂ) (n : ℕ) :
    (∑ u : StrictMonoLastFin (a :: rest).length n,
      z ^ ((u.1 (Fin.last rest.length) : ℕ) + 1) *
        ∏ i : Fin (a :: rest).length, (((u.1 i : ℕ) : ℂ) + 1) ^ (-(a :: rest)[i])) =
      (MultiLogarithm.multiLogCoeff (a :: rest) n : ℂ) * z ^ n := by
  simp_rw [fiberTerm_eq a rest z, ← Finset.mul_sum, mul_comm (z ^ n)]
  congr 1
  rw [MultiLogarithm.multiLogCoeff_eq_sum_strictMono (List.cons_ne_nil a rest) n, Rat.cast_sum]
  rfl

private lemma sum_fiber_norm_multiLogCTerm (a : ℤ) (rest : List ℤ) (z : ℂ) (n : ℕ) :
    (∑ u : StrictMonoLastFin (a :: rest).length n,
      ‖z ^ ((u.1 (Fin.last rest.length) : ℕ) + 1) *
        ∏ i : Fin (a :: rest).length, (((u.1 i : ℕ) : ℂ) + 1) ^ (-(a :: rest)[i])‖) =
      ‖(MultiLogarithm.multiLogCoeff (a :: rest) n : ℂ) * z ^ n‖ := by
  have hpos : ∀ u : StrictMonoLastFin (a :: rest).length n,
      (0 : ℝ) ≤ fiberProdRat (a :: rest) u := fun _ ↦
    Rat.cast_nonneg.mpr
      (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (zpow_nonneg (by positivity) _))
  simp_rw [fiberTerm_eq a rest z, norm_mul, norm_pow, Complex.norm_real,
    fun u ↦ Real.norm_of_nonneg (hpos u)]
  rw [← Finset.mul_sum, ← Rat.cast_sum,
    show ∑ u, fiberProdRat (a :: rest) u = MultiLogarithm.multiLogCoeff (a :: rest) n from
      (MultiLogarithm.multiLogCoeff_eq_sum_strictMono (List.cons_ne_nil a rest) n).symm,
    Complex.norm_ratCast,
    abs_of_nonneg (Rat.cast_nonneg.mpr (multiLogCoeff_nonneg (a :: rest) n)), mul_comm]

/-- Absolute summability of the defining series of `multiLogC` on $\lVert z \rVert < 1$. -/
theorem summable_norm_multiLogCTerm (a : ℤ) (rest : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : {m : Fin (a :: rest).length → ℕ // StrictMono m} ↦
      ‖z ^ (m.1 (Fin.last rest.length) + 1) *
          ∏ i : Fin (a :: rest).length, ((m.1 i + 1 : ℂ) ^ (-(a :: rest)[i]))‖ := by
  refine (strictMonoNatLastEquiv rest.length).symm.summable_iff.mp ?_
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, (summable_norm_multiLogCoeff_mul_pow (a :: rest) hz).congr
      fun n ↦ ?_⟩
  rw [tsum_fintype, ← sum_fiber_norm_multiLogCTerm a rest z n]; rfl

/-- Summability of the defining series of `multiLogC` on $\lVert z \rVert < 1$. -/
theorem summable_multiLogCTerm (a : ℤ) (rest : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : {m : Fin (a :: rest).length → ℕ // StrictMono m} ↦
      z ^ (m.1 (Fin.last rest.length) + 1) *
        ∏ i : Fin (a :: rest).length, ((m.1 i + 1 : ℂ) ^ (-(a :: rest)[i])) :=
  (summable_norm_multiLogCTerm a rest hz).of_norm

/-- Taylor series `HasSum` for `multiLogC` on $\lVert z \rVert < 1$:
$\sum_{n=0}^{\infty} \mathrm{multiLogCoeff}\,k\,n \cdot z^n = \mathrm{Li}_k(z)$. -/
theorem hasSum_multiLogC (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (MultiLogarithm.multiLogCoeff k n : ℂ) * z ^ n) (multiLogC k z) := by
  cases k with
  | nil =>
    rw [multiLogC_nil]
    exact (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ by
      rw [MultiLogarithm.multiLogCoeff_nil]; split_ifs with hn <;> simp [hn]
  | cons a rest =>
    let g : (Σ n : ℕ, StrictMonoLastFin (a :: rest).length n) → ℂ := fun p ↦
      z ^ ((p.2.1 (Fin.last rest.length) : ℕ) + 1) *
        ∏ i : Fin (a :: rest).length, (((p.2.1 i : ℕ) : ℂ) + 1) ^ (-(a :: rest)[i])
    have hgs : Summable g :=
      ((strictMonoNatLastEquiv rest.length).symm.summable_iff.mpr
        (summable_multiLogCTerm a rest hz)).congr fun _ ↦ rfl
    have hts : multiLogC (a :: rest) z = ∑' p, g p := by
      rw [multiLogC_def]; exact ((strictMonoNatLastEquiv rest.length).symm.tsum_eq _).symm
    rw [hts, hgs.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    dsimp only [g]; simp_rw [tsum_fintype, sum_fiber_multiLogCTerm a rest z]
    exact (summable_norm_multiLogCoeff_mul_pow (a :: rest) hz).of_norm.hasSum

private lemma mem_eball_zero_iff_norm_lt_one {E : Type*} [SeminormedAddCommGroup E] {x : E} :
    x ∈ Metric.eball (0 : E) 1 ↔ ‖x‖ < 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

private lemma norm_nnreal_coe_lt_one {r : ℝ≥0} (hr : (r : ℝ≥0∞) < 1) :
    ‖((r : ℝ) : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_of_nonneg r.2] using ENNReal.coe_lt_one_iff.mp hr

/-- Analytic power series expansion of `multiLogC k` on $B(0, 1) \subset \mathbb{C}$. -/
theorem hasFPowerSeriesOnBall_multiLogC (k : List ℤ) :
    HasFPowerSeriesOnBall (multiLogC k)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (MultiLogarithm.multiLogCoeff k n : ℂ))
      0 1 where
  r_le := ENNReal.le_of_forall_nnreal_lt fun _ hr ↦
    FormalMultilinearSeries.le_radius_of_summable_norm _
      ((summable_norm_multiLogCoeff_mul_pow k (norm_nnreal_coe_lt_one hr)).congr fun _ ↦ by simp)
  r_pos := zero_lt_one
  hasSum {z} hz := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hasSum_multiLogC k (mem_eball_zero_iff_norm_lt_one.mp hz)

/-- Bridge between `multiLogC` and `MultipleZeta.multiplePolylog`:
$\mathrm{Li}_{k}(z) = \mathrm{multiplePolylog}(k^{\mathrm{rev}}, z)$. -/
theorem multiLogC_map_natCast_eq_multiplePolylog (k : List ℕ) (z : ℂ) :
    multiLogC (k.map Int.ofNat) z = MultipleZeta.multiplePolylog k.reverse z := by
  cases k with
  | nil => simp
  | cons a rest =>
    obtain ⟨b, rest', hb⟩ :=
      List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a rest))
    have hlen1 : ((Int.ofNat a) :: rest.map Int.ofNat).length = (a :: rest).length := by simp
    have hlen2 : (b :: rest').length = (a :: rest).length := by rw [← hb, List.length_reverse]
    let e : {m : Fin ((Int.ofNat a) :: rest.map Int.ofNat).length → ℕ // StrictMono m} ≃
        {n : Fin (b :: rest').length → ℕ // StrictAnti n} :=
      ⟨fun m ↦ ⟨fun j ↦ m.1 ((j.cast hlen2).rev.cast hlen1.symm),
          fun _ _ hj ↦ m.2 (Fin.rev_lt_rev.mpr hj)⟩,
       fun n ↦ ⟨fun i ↦ n.1 ((i.cast hlen1).rev.cast hlen2.symm),
          fun _ _ hi ↦ n.2 (Fin.rev_lt_rev.mpr hi)⟩,
       fun m ↦ Subtype.ext (funext fun i ↦ congrArg m.1 (Fin.ext (by simp))),
       fun n ↦ Subtype.ext (funext fun j ↦ congrArg n.1 (Fin.ext (by simp)))⟩
    rw [List.map_cons, hb, multiLogC_def, MultipleZeta.multiplePolylog_cons]
    refine (e.symm.tsum_eq _).symm.trans (tsum_congr fun n ↦ ?_)
    dsimp only [Function.comp_def, e, Equiv.coe_fn_symm_mk]
    rw [show (((Fin.last (rest.map Int.ofNat).length).cast hlen1).rev.cast hlen2.symm) = 0 from
      Fin.ext (by simp)]
    congr 1
    refine Fintype.prod_equiv
      ((finCongr hlen1).trans ((Fin.revPerm).trans (finCongr hlen2.symm))) _ _ fun i ↦ ?_
    simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply]
    have hidx : (b :: rest')[((i.cast hlen1).rev.cast hlen2.symm).1]'(
          ((i.cast hlen1).rev.cast hlen2.symm).2) = (a :: rest)[i.1]'(hlen1 ▸ i.2) := by
      have hget := List.getElem_reverse (l := a :: rest) (i := ((i.cast hlen1).rev : ℕ)) (by simp)
      have hsub : (a :: rest).length - 1 - ((i.cast hlen1).rev : ℕ) = i.1 := by
        rw [Fin.val_rev, Fin.val_cast]; omega
      simp only [hb, hsub] at hget; exact hget
    have hget_map : ((Int.ofNat a) :: rest.map Int.ofNat)[i] =
        Int.ofNat ((a :: rest)[i.1]'(hlen1 ▸ i.2)) := by
      cases i using Fin.cases with | zero => rfl | succ j => simp
    rw [hget_map, Fin.getElem_fin, ← hidx]
    simp only [Int.ofNat_eq_natCast, zpow_neg, zpow_natCast, one_div]

private lemma summable_succ_mul_multiLogCoeff_mul_pow (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ((n : ℂ) + 1) * (MultiLogarithm.multiLogCoeff k (n + 1) : ℂ) * z ^ n := by
  set C : ℕ := k.length + (k.map Int.natAbs).sum
  by_cases hz0 : z = 0
  · subst hz0
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (Finset.mem_singleton.not.mp hn)]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h0 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (C + 1) * ‖z‖ ^ (n + 2) := by
      simpa [Function.comp_def, norm_mul, norm_pow, Real.norm_natCast] using
        (summable_norm_pow_mul_geometric_of_norm_lt_one (C + 1) hz).comp_injective
          (add_left_injective 2)
    refine Summable.of_norm_bounded (h0.mul_left (‖z‖ ^ 2)⁻¹) fun n ↦ ?_
    have hnn : (0 : ℝ) ≤ (MultiLogarithm.multiLogCoeff k (n + 1) : ℝ) :=
      Rat.cast_nonneg.mpr (multiLogCoeff_nonneg k (n + 1))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ratCast, abs_of_nonneg hnn,
      show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        simpa using (Complex.norm_natCast (n + 1) : ‖((n + 1 : ℕ) : ℂ)‖ = _)]
    have hle : (MultiLogarithm.multiLogCoeff k (n + 1) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ C := by
      have hq := (Rat.cast_le (K := ℝ)).mpr (MultiLogarithm.abs_multiLogCoeff_le k (n + 1))
      rw [Rat.cast_abs, abs_of_nonneg hnn] at hq; push_cast at hq ⊢; convert hq using 2; ring
    have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
    calc ((n : ℝ) + 1) * (MultiLogarithm.multiLogCoeff k (n + 1) : ℝ) * ‖z‖ ^ n
        ≤ ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ C * ‖z‖ ^ n := by gcongr; norm_num
      _ = (‖z‖ ^ 2)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ (C + 1) * ‖z‖ ^ (n + 2)) := by
          rw [← pow_succ', pow_add ‖z‖ n 2]; field_simp

private lemma hasDerivAt_multiLogC_eq_tsum (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (multiLogC k)
      (∑' n : ℕ, ((n : ℂ) + 1) * (MultiLogarithm.multiLogCoeff k (n + 1) : ℂ) * z ^ n) z := by
  refine ((hasFPowerSeriesOnBall_multiLogC k).analyticAt_of_mem
    (mem_eball_zero_iff_norm_lt_one.mpr hz)).differentiableAt.hasDerivAt.congr_deriv ?_
  have hiter := (hasFPowerSeriesOnBall_multiLogC k).iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (by simpa [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      using hz) 1
  rw [← iteratedDeriv_one, hiter]
  have hsum : Summable fun n : ℕ ↦
      (n.descFactorial 1 : ℂ) * (MultiLogarithm.multiLogCoeff k n : ℂ) * z ^ (n - 1) :=
    (summable_nat_add_iff 1).mp ((summable_succ_mul_multiLogCoeff_mul_pow k hz).congr
      fun n ↦ by simp)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.descFactorial_one,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

private lemma natCast_mul_multiLogCoeff_concat_C (k : List ℤ) (a : ℤ) (n : ℕ) :
    ((n : ℂ) + 1) * (MultiLogarithm.multiLogCoeff (k ++ [a]) (n + 1) : ℂ) =
      (MultiLogarithm.multiLogCoeff (k ++ [a - 1]) (n + 1) : ℂ) := by
  exact_mod_cast natCast_mul_multiLogCoeff_concat k a (n + 1)

/-- Complex differential recurrence (Eq. 11) on $0 < \lVert z \rVert < 1$:
$\frac{\mathrm{d}}{\mathrm{d}z}\mathrm{Li}_{k \mathbin{+\!+} [a]}(z) =
  \frac{\mathrm{Li}_{k \mathbin{+\!+} [a - 1]}(z)}{z}$. -/
theorem hasDerivAt_multiLogC_concat (k : List ℤ) (a : ℤ) {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (multiLogC (k ++ [a])) (multiLogC (k ++ [a - 1]) z / z) z := by
  refine (hasDerivAt_multiLogC_eq_tsum (k ++ [a]) hz).congr_deriv ((eq_div_iff hz0).mpr ?_)
  rw [mul_comm _ z, ← tsum_mul_left,
    show (∑' n : ℕ,
        z * (((n : ℂ) + 1) * (MultiLogarithm.multiLogCoeff (k ++ [a]) (n + 1) : ℂ) * z ^ n)) =
      ∑' n : ℕ, (MultiLogarithm.multiLogCoeff (k ++ [a - 1]) (n + 1) : ℂ) * z ^ (n + 1) from
    tsum_congr fun n ↦ by
      rw [← mul_assoc, mul_comm z _, mul_assoc, natCast_mul_multiLogCoeff_concat_C, ← pow_succ'],
    ← zero_add (∑' n : ℕ, _),
    ← (show (MultiLogarithm.multiLogCoeff (k ++ [a - 1]) 0 : ℂ) * z ^ 0 = 0 by
      simp [multiLogCoeff_zero_of_ne_nil]),
    ← (hasSum_multiLogC (k ++ [a - 1]) hz).summable.tsum_eq_zero_add]
  exact (hasSum_multiLogC (k ++ [a - 1]) hz).tsum_eq

/-- Complex differential recurrence (Eq. 12) on $\lVert z \rVert < 1$:
$\frac{\mathrm{d}}{\mathrm{d}z}\mathrm{Li}_{k \mathbin{+\!+} [1]}(z) =
  \frac{\mathrm{Li}_k(z)}{1 - z}$. -/
theorem hasDerivAt_multiLogC_concat_one (k : List ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (multiLogC (k ++ [1])) (multiLogC k z / (1 - z)) z := by
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; simp at hz
  refine (hasDerivAt_multiLogC_eq_tsum (k ++ [1]) hz).congr_deriv ((eq_div_iff h1z).mpr ?_)
  set s : ℕ → ℂ :=
    fun n ↦ ((n : ℂ) + 1) * (MultiLogarithm.multiLogCoeff (k ++ [1]) (n + 1) : ℂ) * z ^ n
  have hs_sum : Summable s := summable_succ_mul_multiLogCoeff_mul_pow (k ++ [1]) hz
  have hs_eq : ∀ n : ℕ, s n = (MultiLogarithm.multiLogCoeff (k ++ [0]) (n + 1) : ℂ) * z ^ n :=
    fun n ↦ by simp only [s, natCast_mul_multiLogCoeff_concat_C k 1 n, sub_self]
  rw [mul_sub, mul_one, ← tsum_mul_right, hs_sum.tsum_eq_zero_add, add_sub_assoc,
    ← ((summable_nat_add_iff 1).mpr hs_sum).tsum_sub (hs_sum.mul_right z),
    show s 0 = (MultiLogarithm.multiLogCoeff k 0 : ℂ) by
      rw [hs_eq, pow_zero, mul_one, multiLogCoeff_concat_succ_eq_sum]; simp]
  simp_rw [show ∀ n : ℕ, s (n + 1) - s n * z =
      (MultiLogarithm.multiLogCoeff k (n + 1) : ℂ) * z ^ (n + 1) from fun n ↦ by
    rw [show s (n + 1) - s n * z = ((MultiLogarithm.multiLogCoeff (k ++ [0]) (n + 2) : ℂ) -
        (MultiLogarithm.multiLogCoeff (k ++ [0]) (n + 1) : ℂ)) * z ^ (n + 1) by
      rw [hs_eq, hs_eq, pow_succ]; ring,
      ← Rat.cast_sub, multiLogCoeff_concat_succ_eq_sum, multiLogCoeff_concat_succ_eq_sum]
    simp [Finset.sum_range_succ]]
  rw [← (show (MultiLogarithm.multiLogCoeff k 0 : ℂ) * z ^ 0 =
      (MultiLogarithm.multiLogCoeff k 0 : ℂ) by simp),
    ← (hasSum_multiLogC k hz).summable.tsum_eq_zero_add]
  exact (hasSum_multiLogC k hz).tsum_eq

/-- All-ones logarithmic power identity (Eq. 13) on $\lVert z \rVert < 1$:
$\mathrm{Li}_{\{1\}^r}(z) = \frac{(-\log(1 - z))^r}{r!}$. -/
theorem multiLogC_replicate_one (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    multiLogC (List.replicate r 1) z = (-Complex.log (1 - z)) ^ r / (r.factorial : ℂ) := by
  rw [show List.replicate r (1 : ℤ) = (List.replicate r (1 : ℕ)).map Int.ofNat by simp,
    multiLogC_map_natCast_eq_multiplePolylog, List.reverse_replicate]
  exact MultipleZeta.multiplePolylog_replicate_one r hz

/-- Convergent complex unsigned Stirling series (Eq. 13) on $\lVert z \rVert < 1$:
$\sum_{n=0}^{\infty} \genfrac{[}{]}{0pt}{}{n}{r} \frac{z^n}{n!} = \mathrm{Li}_{\{1\}^r}(z)$. -/
theorem hasSum_stirlingFirst_mul_pow_div_factorial_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingFirst n r : ℂ) * z ^ n / (n.factorial : ℂ))
      (multiLogC (List.replicate r 1) z) :=
  (hasSum_multiLogC (List.replicate r 1) hz).congr_fun fun n ↦ by
    rw [multiLogCoeff_replicate_one]; push_cast; ring

/-! ### Real analytic multiple logarithm, derivatives, and all-ones specialization -/

/-- Real multiple logarithm
$\mathrm{Li}_{k_1, \dots, k_r}(t) =
  \sum_{0 < m_1 < \cdots < m_r} \frac{t^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$,
with $\mathrm{Li}_{\varnothing}(t) = 1$. -/
noncomputable def multiLogR (k : List ℤ) (t : ℝ) : ℝ :=
  match k with
  | [] => 1
  | a :: rest => ∑' m : {m : Fin (a :: rest).length → ℕ // StrictMono m},
      t ^ (m.1 (Fin.last rest.length) + 1) *
        ∏ i : Fin (a :: rest).length, ((m.1 i + 1 : ℝ) ^ (-(a :: rest)[i]))

/-- Explicit series definition of `multiLogR`. -/
theorem multiLogR_def (k : List ℤ) (t : ℝ) :
    multiLogR k t = match k with
      | [] => 1
      | a :: rest => ∑' m : {m : Fin (a :: rest).length → ℕ // StrictMono m},
          t ^ (m.1 (Fin.last rest.length) + 1) *
            ∏ i : Fin (a :: rest).length, ((m.1 i + 1 : ℝ) ^ (-(a :: rest)[i])) := by rfl

/-- Empty-index evaluation $\mathrm{Li}_{\varnothing}(t) = 1$. -/
@[simp, grind =]
theorem multiLogR_nil (t : ℝ) : multiLogR [] t = 1 := by rfl

/-- Origin evaluation $\mathrm{Li}_{a, \mathrm{rest}}(0) = 0$. -/
@[simp, grind =]
theorem multiLogR_zero (a : ℤ) (rest : List ℤ) : multiLogR (a :: rest) 0 = 0 := by
  rw [multiLogR_def]; simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero]

/-- Depth-$1$ evaluation $\mathrm{Li}_a(t) = \sum_{n=0}^{\infty} \frac{t^{n+1}}{(n+1)^a}$. -/
@[simp, grind =]
theorem multiLogR_singleton (a : ℤ) (t : ℝ) :
    multiLogR [a] t = ∑' n : ℕ, t ^ (n + 1) / ((n + 1 : ℝ) ^ a) := by
  rw [multiLogR_def, ← strictMonoFinOneEquiv.tsum_eq]
  exact tsum_congr fun n ↦ by simp [strictMonoFinOneEquiv, zpow_neg, div_eq_mul_inv]

/-- Embedding compatibility `(multiLogR k t : ℂ) = multiLogC k (t : ℂ)`. -/
theorem ofReal_multiLogR (k : List ℤ) (t : ℝ) :
    (multiLogR k t : ℂ) = multiLogC k (t : ℂ) := by
  cases k with
  | nil => simp
  | cons a rest =>
    rw [multiLogR_def, multiLogC_def, Complex.ofReal_tsum]
    exact tsum_congr fun m ↦ by push_cast; rfl

private lemma hasDerivAt_re_of_complex_div {f : ℂ → ℂ} {g : ℝ → ℝ} {k' : List ℤ} {d t : ℝ}
    (hf : HasDerivAt f (multiLogC k' (t : ℂ) / (d : ℂ)) (t : ℂ))
    (hg : ∀ x : ℝ, (g x : ℂ) = f (x : ℂ)) : HasDerivAt g (multiLogR k' t / d) t := by
  have hfun : (fun x : ℝ ↦ (f (x : ℂ)).re) = g :=
    funext fun x ↦ by rw [← hg x, Complex.ofReal_re]
  simpa [Function.comp_def, hfun, ← ofReal_multiLogR, ← Complex.ofReal_div] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf.comp_ofReal

/-- Real Taylor series `HasSum` for `multiLogR` on $|t| < 1$:
$\sum_{n=0}^{\infty} \mathrm{multiLogCoeff}\,k\,n \cdot t^n = \mathrm{Li}_k(t)$. -/
theorem hasSum_multiLogR (k : List ℤ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (MultiLogarithm.multiLogCoeff k n : ℝ) * t ^ n) (multiLogR k t) := by
  have hC := Complex.hasSum_re (hasSum_multiLogC k (by simpa using ht : ‖(t : ℂ)‖ < 1))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq (by rw [← ofReal_multiLogR, Complex.ofReal_re])
  exact_mod_cast (Complex.ofReal_re ((MultiLogarithm.multiLogCoeff k n : ℝ) * t ^ n))

/-- Real differential recurrence (Eq. 11) on $(-1, 1) \setminus \{0\}$:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Li}_{k \mathbin{+\!+} [a]}(t) =
  \frac{\mathrm{Li}_{k \mathbin{+\!+} [a - 1]}(t)}{t}$. -/
theorem hasDerivAt_multiLogR_concat (k : List ℤ) (a : ℤ) {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasDerivAt (multiLogR (k ++ [a])) (multiLogR (k ++ [a - 1]) t / t) t :=
  hasDerivAt_re_of_complex_div
    (hasDerivAt_multiLogC_concat k a (by simpa using ht) (Complex.ofReal_ne_zero.mpr ht0))
    (ofReal_multiLogR (k ++ [a]))

/-- Real differential recurrence (Eq. 12) on $(-1, 1)$:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Li}_{k \mathbin{+\!+} [1]}(t) =
  \frac{\mathrm{Li}_k(t)}{1 - t}$. -/
theorem hasDerivAt_multiLogR_concat_one (k : List ℤ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (multiLogR (k ++ [1])) (multiLogR k t / (1 - t)) t :=
  hasDerivAt_re_of_complex_div
    (by simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      hasDerivAt_multiLogC_concat_one k (by simpa using ht : ‖(t : ℂ)‖ < 1))
    (ofReal_multiLogR (k ++ [1]))

/-- Real all-ones logarithmic power identity (Eq. 13) on $(-1, 1)$:
$\mathrm{Li}_{\{1\}^r}(t) = \frac{(-\log(1 - t))^r}{r!}$. -/
theorem multiLogR_replicate_one (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    multiLogR (List.replicate r 1) t = (-Real.log (1 - t)) ^ r / (r.factorial : ℝ) := by
  apply Complex.ofReal_injective
  have hlog : Complex.log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_log (by linarith [(abs_lt.mp ht).2])]
  rw [ofReal_multiLogR, multiLogC_replicate_one r (by simpa using ht), hlog]; push_cast; rfl

/-- Convergent real unsigned Stirling series (Eq. 13) on $(-1, 1)$:
$\sum_{n=0}^{\infty} \genfrac{[}{]}{0pt}{}{n}{r} \frac{t^n}{n!} = \mathrm{Li}_{\{1\}^r}(t)$. -/
theorem hasSum_stirlingFirst_mul_pow_div_factorial_real (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingFirst n r : ℝ) * t ^ n / (n.factorial : ℝ))
      (multiLogR (List.replicate r 1) t) :=
  (hasSum_multiLogR (List.replicate r 1) ht).congr_fun fun n ↦ by
    rw [multiLogCoeff_replicate_one]; push_cast; ring

/-- Analytic power series expansion of `multiLogR k` on $(-1, 1) \subset \mathbb{R}$. -/
theorem hasFPowerSeriesOnBall_multiLogR (k : List ℤ) :
    HasFPowerSeriesOnBall (multiLogR k)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (MultiLogarithm.multiLogCoeff k n : ℝ))
      0 1 where
  r_le := ENNReal.le_of_forall_nnreal_lt fun _ hr ↦
    FormalMultilinearSeries.le_radius_of_summable_norm _
      ((summable_norm_multiLogCoeff_mul_pow k (norm_nnreal_coe_lt_one hr)).congr fun _ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_ratCast, FormalMultilinearSeries.ofScalars_norm,
          Real.norm_eq_abs]; congr 1; simp)
  r_pos := zero_lt_one
  hasSum {t} ht := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hasSum_multiLogR k (mem_eball_zero_iff_norm_lt_one.mp ht)

/-- Concrete evaluation $\mathrm{Li}_1(1/2) = \log 2$ for the real multiple logarithm. -/
theorem multiLogR_singleton_one_half : multiLogR [1] (1 / 2) = Real.log 2 := by
  rw [show ([1] : List ℤ) = List.replicate 1 1 from rfl, multiLogR_replicate_one 1 (by norm_num)]
  norm_num; rw [← Real.log_inv]; norm_num

end Papers.arxiv_2106_10917
