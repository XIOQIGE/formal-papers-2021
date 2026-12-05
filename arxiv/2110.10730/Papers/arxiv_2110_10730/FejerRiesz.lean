module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Kraus, Annika Moucha, and Oliver Roth,
   "A sharp Bernstein-type inequality and application to the Carleson embedding theorem with matrix
   weights", arXiv:2110.10730 (v1), https://arxiv.org/abs/2110.10730v1. Original paper copyright (c)
   2021 Daniela Kraus, Annika Moucha, and Oliver Roth, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
   or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Polynomial.BernsteinLax

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fejér–Riesz Factorization, Blaschke Root-Flip Reduction, and Polar-Derivative Disk Bounds

This module establishes the three complex-polynomial reduction and extremal tools invoked in the
proofs of the sharp positive-axis and general Bernstein-type origin bounds in `arXiv:2110.10730v1`:

1. **Blaschke root-flip disk-free reduction**
   (`Polynomial.exists_diskFree_preserve_circle_and_secondDeriv_one`): any complex polynomial $g$
   with coefficients vanishing above $N$ and $g(1) = g'(1) = 0$ can be replaced by a polynomial
   $q$ of degree at most $N$ with no zeros in $\{|w| < 1\}$ (when $g \ne 0$) while preserving
   $|g(z)|$ pointwise on $|z| = 1$, $\|g\|_{\mathbb{T}}$, the double zero at $1$, and $|g''(1)|$.
2. **Outer complex Fejér–Riesz factorization**
   (`Polynomial.exists_outer_fejerRiesz_conjReverse`): any complex polynomial $G$ with coefficients
   vanishing above $2n$ such that $z^{-n} G(z) \ge 0$ on $|z| = 1$ admits an outer polynomial $P$
   with coefficients vanishing above $n$, no zeros in $\{|w| < 1\}$ (when $G \ne 0$), and
   $G = P \cdot P^{*,n}$, so $z^{-n} G(z) = P(z)\,\overline{P(1/\overline{z})}$ on
   $\mathbb{C} \setminus \{0\}$ and $|P(z)|^2 = \mathrm{Re}(z^{-n} G(z))$ on $|z| = 1$.
3. **Closed-disk derivative and polar-derivative sum bound**
   (`Polynomial.norm_eval_derivative_add_polar_le_of_norm_le_one`): for any complex polynomial $h$
   with coefficients vanishing above $m$ and any $|z| \le 1$,
   $|h'(z)| + |m h(z) - z h'(z)| \le m \|h\|_{\mathbb{T}}$.

## Main declarations

- `Polynomial.exists_diskFree_preserve_circle_and_secondDeriv_one`: Blaschke root-flip reduction to
  a polynomial nonvanishing on `{w : ℂ | ‖w‖ < 1}` preserving unit-circle modulus and `‖g''(1)‖`.
- `Polynomial.exists_outer_fejerRiesz_conjReverse`: outer Fejér–Riesz factorization
  `G = P * P.conjReverse n` with `P` nonvanishing on `{w : ℂ | ‖w‖ < 1}`.
- `Polynomial.norm_eval_derivative_add_polar_le_of_norm_le_one`: closed-disk bound
  `‖h'(z)‖ + ‖m * h(z) - z * h'(z)‖ ≤ m * h.circleSupNorm` on `‖z‖ ≤ 1`.
- `Polynomial.two_mul_norm_eval_derivative_one_le_of_eval_one_eq_zero`: specialization at `z = 1`
  when `h.eval 1 = 0`, giving `2 * ‖h'(1)‖ ≤ m * h.circleSupNorm`.
- `Polynomial.fejerRiesz_extremal_X_pow_sub_one`,
  `Polynomial.diskFree_secondDeriv_one_cubic_witness`,
  `Polynomial.norm_eval_derivative_add_polar_X_pow`: sharpness and non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2110.10730v1`, Section 2):
  - Proof of Lemma 1.1 (`\label{lem:1}`, `\label{eq:1}`, lines 394–400): outer Fejér–Riesz
    factorization `Polynomial.exists_outer_fejerRiesz_conjReverse` and extremal polynomial
    $P_n(z) = (z^n - 1) / 2$ (`Polynomial.fejerRiesz_extremal_X_pow_sub_one`).
  - Proof of Remark 1 (`\label{eq:b1}`, lines 416–421): Blaschke zero-free open-disk reduction
    `Polynomial.exists_diskFree_preserve_circle_and_secondDeriv_one` (with concrete cubic witness
    `Polynomial.diskFree_secondDeriv_one_cubic_witness`), Rahman–Schmeisser Corollary 14.2.8 on
    $|z| \le 1$ (`Polynomial.norm_eval_derivative_add_polar_le_of_norm_le_one`), and its $z = 1$
    specialization (`Polynomial.two_mul_norm_eval_derivative_one_le_of_eval_one_eq_zero`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_10730

open Polynomial
open scoped Polynomial ComplexOrder

namespace Polynomial

/-! ### Auxiliary Lemmas on Linear Conjugate-Reciprocal Factors and Open-Disk Roots -/

private lemma mul_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma inv_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (starRingEnd ℂ z)⁻¹ = z :=
  inv_eq_of_mul_eq_one_right (by rw [mul_comm, mul_conj_of_norm_eq_one hz])

private lemma coeff_X_sub_C_eq_zero_of_gt_one (z₀ : ℂ) {j : ℕ} (hj : j > 1) :
    (X - C z₀ : ℂ[X]).coeff j = 0 := by
  simp [coeff_X, coeff_C, show 1 ≠ j by omega, show j ≠ 0 by omega]

private lemma conjReverse_one_X_sub_C (z₀ : ℂ) :
    (X - C z₀ : ℂ[X]).conjReverse 1 = 1 - C (starRingEnd ℂ z₀) * X := by
  have hX : (X : ℂ[X]).conjReverse 1 = 1 := by
    simpa using conjReverse_X_pow (n := 1) (k := 1) le_rfl
  rw [conjReverse_sub, hX, conjReverse_C, ← C_mul_X_pow_eq_monomial, pow_one]

private lemma eval_conjReverse_one_X_sub_C_ne_zero {z₀ w : ℂ} (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    ((X - C z₀ : ℂ[X]).conjReverse 1).eval w ≠ 0 := by
  rw [conjReverse_one_X_sub_C, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_ne_zero]
  intro heq
  have hnorm : ‖starRingEnd ℂ z₀ * w‖ = 1 := by rw [← heq, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  nlinarith [norm_nonneg z₀, norm_nonneg w]

private lemma coeff_mul_eq_zero_of_gt {m n : ℕ} {p q : ℂ[X]}
    (hp : ∀ j > m, p.coeff j = 0) (hq : ∀ j > n, q.coeff j = 0) {j : ℕ} (hj : j > m + n) :
    (p * q).coeff j = 0 := by
  by_contra hne
  have hle := (le_natDegree_of_mem_supp j (mem_support_iff.mpr hne)).trans
    (natDegree_mul_le.trans (add_le_add
      (natDegree_le_iff_coeff_eq_zero.mpr hp) (natDegree_le_iff_coeff_eq_zero.mpr hq)))
  omega

private def diskRootCount (p : ℂ[X]) : ℕ := by
  classical
  exact Multiset.card (p.roots.filter fun w ↦ ‖w‖ < 1)

private lemma diskRootCount_eq_zero_iff {p : ℂ[X]} (hp0 : p ≠ 0) :
    diskRootCount p = 0 ↔ ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0 := by
  classical
  simp only [diskRootCount, Multiset.card_eq_zero, Multiset.filter_eq_nil, mem_roots hp0,
    IsRoot.def]
  exact ⟨fun h w hw hw0 ↦ h w hw0 hw, fun h w hw0 hw ↦ h w hw hw0⟩

private lemma exists_blaschke_step_of_diskRootCount_eq_succ {p : ℂ[X]} {k : ℕ} (hp0 : p ≠ 0)
    (hc : diskRootCount p = k + 1) :
    ∃ z₀ : ℂ, ∃ h : ℂ[X],
      ‖z₀‖ < 1 ∧ h ≠ 0 ∧ p = (X - C z₀) * h ∧
      (X - C z₀).conjReverse 1 * h ≠ 0 ∧
      diskRootCount ((X - C z₀).conjReverse 1 * h) = k ∧
      (∀ M : ℕ, (∀ j > M, p.coeff j = 0) →
        1 ≤ M ∧ (∀ j > M - 1, h.coeff j = 0) ∧
          (∀ j > M, ((X - C z₀).conjReverse 1 * h).coeff j = 0)) := by
  classical
  have hpos : 0 < Multiset.card (p.roots.filter fun w ↦ ‖w‖ < 1) := by
    change 0 < diskRootCount p; omega
  obtain ⟨z₀, hz₀_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨hz₀_root, hz₀_lt⟩ := Multiset.mem_filter.mp hz₀_mem
  obtain ⟨h, hp_eq⟩ := dvd_iff_isRoot.mpr ((mem_roots hp0).mp hz₀_root)
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hp_eq ▸ hp0)
  let B : ℂ[X] := (X - C z₀).conjReverse 1
  have hB0 : B ≠ 0 := fun h0 ↦
    eval_conjReverse_one_X_sub_C_ne_zero hz₀_lt (w := 0) (by simp) (by simp [B, h0])
  have hBh0 : B * h ≠ 0 := mul_ne_zero hB0 hh0
  have hp_roots : p.roots = {z₀} + h.roots := by
    rw [hp_eq, roots_mul (hp_eq ▸ hp0), roots_X_sub_C]
  have hcard_p : diskRootCount p = 1 + diskRootCount h := by
    simp only [diskRootCount, hp_roots, Multiset.filter_add, Multiset.filter_singleton, hz₀_lt,
      ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
  have hB_filt : B.roots.filter (fun w ↦ ‖w‖ < 1) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro w hw hw_lt
    exact eval_conjReverse_one_X_sub_C_ne_zero hz₀_lt hw_lt ((mem_roots hB0).mp hw)
  have hcard_Bh : diskRootCount ((X - C z₀).conjReverse 1 * h) = diskRootCount h := by
    change diskRootCount (B * h) = diskRootCount h
    simp only [diskRootCount, roots_mul hBh0, Multiset.filter_add, hB_filt, zero_add]
  refine ⟨z₀, h, hz₀_lt, hh0, hp_eq, hBh0, by omega, fun M hM ↦ ?_⟩
  have hp_deg : p.natDegree ≤ M := natDegree_le_iff_coeff_eq_zero.mpr hM
  have hdeg_add : 1 + h.natDegree = p.natDegree := by
    rw [hp_eq, natDegree_mul (X_sub_C_ne_zero z₀) hh0, natDegree_X_sub_C]
  have hM1 : 1 ≤ M := by omega
  have hh_deg : ∀ j > M - 1, h.coeff j = 0 :=
    natDegree_le_iff_coeff_eq_zero.mp (by omega)
  have hB_deg : ∀ j > 1, B.coeff j = 0 := fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj
  refine ⟨hM1, hh_deg, fun j hj ↦ ?_⟩
  exact coeff_mul_eq_zero_of_gt hB_deg hh_deg (by omega)

/-! ### 1. Blaschke Root-Flip Disk-Free Reduction -/

private lemma circleSupNorm_eq_of_forall_norm_eval_eq {p q : ℂ[X]}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ = ‖q.eval z‖) :
    p.circleSupNorm = q.circleSupNorm :=
  le_antisymm
    (circleSupNorm_le_iff.mpr fun z hz ↦
      (h z hz).trans_le (norm_eval_le_circleSupNorm_of_norm_eq_one hz))
    (circleSupNorm_le_iff.mpr fun z hz ↦
      (h z hz).symm.trans_le (norm_eval_le_circleSupNorm_of_norm_eq_one hz))

private lemma secondDeriv_one_preserve_step {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {h : ℂ[X]}
    (hg1 : ((X - C z₀) * h).eval 1 = 0)
    (hg'1 : ((X - C z₀) * h).derivative.eval 1 = 0) :
    ((X - C z₀).conjReverse 1 * h).eval 1 = 0 ∧
      ((X - C z₀).conjReverse 1 * h).derivative.eval 1 = 0 ∧
      ‖((X - C z₀).conjReverse 1 * h).derivative.derivative.eval 1‖ =
        ‖((X - C z₀) * h).derivative.derivative.eval 1‖ := by
  have h1z₀ : 1 - z₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
    rw [← heq, norm_one] at hz₀; exact lt_irrefl 1 hz₀
  have hh1 : h.eval 1 = 0 := by
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hg1
    exact (mul_eq_zero.mp hg1).resolve_left h1z₀
  have hh'1 : h.derivative.eval 1 = 0 := by
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, hh1, zero_add] at hg'1
    exact (mul_eq_zero.mp hg'1).resolve_left h1z₀
  rw [conjReverse_one_X_sub_C]
  have hev1 : ((1 - C (starRingEnd ℂ z₀) * X) * h).eval 1 = 0 := by simp [hh1]
  have hdev1 : ((1 - C (starRingEnd ℂ z₀) * X) * h).derivative.eval 1 = 0 := by
    simp [derivative_mul, hh1, hh'1]
  have hd2_old : ((X - C z₀) * h).derivative.derivative.eval 1 =
      (1 - z₀) * h.derivative.derivative.eval 1 := by
    simp [derivative_mul, hh'1]
  have hd2_new : ((1 - C (starRingEnd ℂ z₀) * X) * h).derivative.derivative.eval 1 =
      (1 - starRingEnd ℂ z₀) * h.derivative.derivative.eval 1 := by
    simp [derivative_mul, hh'1]
  refine ⟨hev1, hdev1, ?_⟩
  rw [hd2_new, hd2_old, norm_mul, norm_mul,
    show 1 - starRingEnd ℂ z₀ = starRingEnd ℂ (1 - z₀) by simp, Complex.norm_conj]

private lemma exists_diskFree_aux :
    ∀ (m : ℕ) {N : ℕ} {g : ℂ[X]},
      g ≠ 0 → diskRootCount g = m →
      (∀ j > N, g.coeff j = 0) → g.eval 1 = 0 → g.derivative.eval 1 = 0 →
      ∃ q : ℂ[X],
        (∀ j > N, q.coeff j = 0) ∧
        (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = ‖g.eval z‖) ∧
        q.eval 1 = 0 ∧
        q.derivative.eval 1 = 0 ∧
        ‖q.derivative.derivative.eval 1‖ = ‖g.derivative.derivative.eval 1‖
  | 0, _, g, hg0, hc0, hg_deg, hg1, hg'1 =>
      ⟨g, hg_deg, (diskRootCount_eq_zero_iff hg0).mp hc0, fun _ _ ↦ rfl, hg1, hg'1, rfl⟩
  | k + 1, N, g, hg0, hck, hg_deg, hg1, hg'1 => by
      obtain ⟨z₀, h, hz₀_lt, _, hg_eq, hBh0, hBh_card, hdeg_step⟩ :=
        exists_blaschke_step_of_diskRootCount_eq_succ hg0 hck
      obtain ⟨_, _, hBh_deg⟩ := hdeg_step N hg_deg
      obtain ⟨hBh1, hBh'1, hBh''1⟩ :=
        secondDeriv_one_preserve_step hz₀_lt (hg_eq ▸ hg1) (hg_eq ▸ hg'1)
      obtain ⟨q, hq_deg, hq_free, hq_circ, hq1, hq'1, hq''1⟩ :=
        exists_diskFree_aux k hBh0 hBh_card hBh_deg hBh1 hBh'1
      refine ⟨q, hq_deg, hq_free, fun z hz ↦ ?_, hq1, hq'1, ?_⟩
      · rw [hq_circ z hz, hg_eq, eval_mul, eval_mul, norm_mul, norm_mul,
          norm_eval_conjReverse_of_norm_eq_one (fun _ hj ↦ coeff_X_sub_C_eq_zero_of_gt_one z₀ hj)
            hz]
      · rw [hq''1, hBh''1, ← hg_eq]

/-- **Blaschke root-flip disk-free reduction**: for any polynomial `g : ℂ[X]` with coefficients
vanishing above `N` and `g.eval 1 = g.derivative.eval 1 = 0`, there exists `q : ℂ[X]` with
coefficients vanishing above `N` that has no roots in `{w : ℂ | ‖w‖ < 1}` whenever `g ≠ 0`,
preserves `‖g.eval z‖` on `‖z‖ = 1` and `g.circleSupNorm`, satisfies
`q.eval 1 = q.derivative.eval 1 = 0`, and preserves `‖g.derivative.derivative.eval 1‖`. -/
theorem exists_diskFree_preserve_circle_and_secondDeriv_one {N : ℕ} {g : ℂ[X]}
    (hg_deg : ∀ j > N, g.coeff j = 0) (hg1 : g.eval 1 = 0) (hg'1 : g.derivative.eval 1 = 0) :
    ∃ q : ℂ[X],
      (∀ j > N, q.coeff j = 0) ∧
      (g ≠ 0 → ∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = ‖g.eval z‖) ∧
      q.circleSupNorm = g.circleSupNorm ∧
      q.eval 1 = 0 ∧
      q.derivative.eval 1 = 0 ∧
      ‖q.derivative.derivative.eval 1‖ = ‖g.derivative.derivative.eval 1‖ := by
  by_cases hg0 : g = 0
  · subst hg0; exact ⟨0, by simp, fun h ↦ absurd rfl h, by simp, rfl, by simp, by simp, rfl⟩
  · obtain ⟨q, hq_deg, hq_free, hq_circ, hq1, hq'1, hq''1⟩ :=
      exists_diskFree_aux (diskRootCount g) hg0 rfl hg_deg hg1 hg'1
    exact ⟨q, hq_deg, fun _ ↦ hq_free, hq_circ,
      circleSupNorm_eq_of_forall_norm_eval_eq hq_circ, hq1, hq'1, hq''1⟩

/-! ### 2. Outer Complex Fejér–Riesz Factorization -/

private lemma infinite_unit_circle : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let f : ℝ → ℂ := fun x ↦ (1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I)
  have hden : ∀ x : ℝ, 1 - (x : ℂ) * Complex.I ≠ 0 := fun x h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hnorm : ∀ x : ℝ, ‖f x‖ = 1 := fun x ↦ by
    dsimp only [f]
    have hconj : 1 - (x : ℂ) * Complex.I = starRingEnd ℂ (1 + (x : ℂ) * Complex.I) := by
      simp [sub_eq_add_neg]
    rw [norm_div, hconj, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.mpr fun h0 ↦ hden x (by rw [hconj, h0, map_zero]))
  have hinj : Function.Injective f := fun x y hxy ↦ by
    dsimp only [f] at hxy
    have hmul := (div_eq_div_iff (hden x) (hden y)).mp hxy
    have him := congrArg Complex.im hmul
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at him
    linarith
  refine (Set.infinite_range_of_injective hinj).mono fun z hz ↦ ?_
  obtain ⟨x, rfl⟩ := hz
  exact hnorm x

private lemma conjReverse_two_mul_eq_self_of_circle_nonneg {n : ℕ} {G : ℂ[X]}
    (hG_deg : ∀ j > 2 * n, G.coeff j = 0)
    (hG_nonneg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ n * G.eval z) :
    G.conjReverse (2 * n) = G := by
  refine eq_of_infinite_eval_eq _ _ (infinite_unit_circle.mono fun z hz ↦ ?_)
  rw [Set.mem_ofPred_eq] at hz ⊢
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hnonneg := Complex.nonneg_iff.mp (hG_nonneg z hz)
  have hw_conj : starRingEnd ℂ (z⁻¹ ^ n * G.eval z) = z⁻¹ ^ n * G.eval z :=
    Complex.conj_eq_iff_im.mpr hnonneg.2.symm
  have hG_eq : G.eval z = z ^ n * (z⁻¹ ^ n * G.eval z) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]
  have hzbar : starRingEnd ℂ z = z⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm, mul_conj_of_norm_eq_one hz])
  rw [eval_conjReverse_of_norm_eq_one hG_deg hz]
  conv_lhs => rw [hG_eq]
  rw [map_mul, map_pow, hzbar, hw_conj, two_mul, pow_add]
  calc
    (z ^ n * z ^ n) * (z⁻¹ ^ n * (z⁻¹ ^ n * G.eval z))
      = (z * z⁻¹) ^ n * (z ^ n * (z⁻¹ ^ n * G.eval z)) := by rw [mul_pow]; ring
    _ = G.eval z := by rw [mul_inv_cancel₀ hz0, one_pow, one_mul, ← hG_eq]

private lemma derivative_eval_eq_zero_of_circle_nonneg {n : ℕ} {G : ℂ[X]}
    (hG_nonneg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ n * G.eval z) {α : ℂ} (hα_norm : ‖α‖ = 1)
    (hα_root : G.eval α = 0) :
    G.derivative.eval α = 0 := by
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (hα_norm.symm ▸ one_ne_zero)
  let γ : ℝ → ℂ := fun t ↦ α * Complex.exp ((t : ℂ) * Complex.I)
  let f₁ : ℝ → ℂ := fun t ↦ (α⁻¹ * Complex.exp (-(t : ℂ) * Complex.I)) ^ n
  let φ : ℝ → ℂ := fun t ↦ f₁ t * G.eval (γ t)
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦ by simp [γ, hα_norm, Complex.norm_exp_ofReal_mul_I]
  have hφ_eq : ∀ t : ℝ, φ t = (γ t)⁻¹ ^ n * G.eval (γ t) := fun t ↦ by
    dsimp only [φ, f₁, γ]
    rw [mul_inv, ← Complex.exp_neg, neg_mul]
  have hφ_im : ∀ t : ℝ, (φ t).im = 0 := fun t ↦ by
    rw [hφ_eq t]; exact (Complex.nonneg_iff.mp (hG_nonneg (γ t) (hγ_norm t))).2.symm
  have hφ_re : ∀ t : ℝ, 0 ≤ (φ t).re := fun t ↦ by
    rw [hφ_eq t]; exact (Complex.nonneg_iff.mp (hG_nonneg (γ t) (hγ_norm t))).1
  have hγ0 : γ 0 = α := by simp [γ]
  have hγ_deriv : HasDerivAt γ (α * Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) 0 :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((0 : ℝ) * Complex.I) * ((1 : ℂ) * Complex.I)) 0 := h1.cexp
    simpa [γ] using h2.const_mul α
  have hf₂_deriv : HasDerivAt (fun t : ℝ ↦ G.eval (γ t))
      ((α * Complex.I) * G.derivative.eval α) 0 := by
    have h := HasDerivAt.scomp (0 : ℝ) (G.hasDerivAt (γ 0)) hγ_deriv
    rw [hγ0, smul_eq_mul] at h
    exact h
  have hf₁_diff : DifferentiableAt ℝ f₁ 0 := by
    dsimp only [f₁]
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ -(t : ℂ) * Complex.I) 0 :=
      Complex.ofRealCLM.differentiableAt.neg.mul_const Complex.I
    exact ((h1.cexp).const_mul α⁻¹).pow n
  have hφ_deriv : HasDerivAt φ (α⁻¹ ^ n * ((α * Complex.I) * G.derivative.eval α)) 0 := by
    have hprod := hf₁_diff.hasDerivAt.mul hf₂_deriv
    have hf₂0 : G.eval (γ 0) = 0 := by rw [hγ0, hα_root]
    have hf₁0 : f₁ 0 = α⁻¹ ^ n := by simp [f₁]
    rw [hf₂0, mul_zero, zero_add, hf₁0] at hprod
    exact hprod
  let w : ℂ := α⁻¹ ^ n * ((α * Complex.I) * G.derivative.eval α)
  have hre_deriv : HasDerivAt (fun t : ℝ ↦ (φ t).re) w.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφ_deriv
  have him_deriv : HasDerivAt (fun t : ℝ ↦ (φ t).im) w.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hφ_deriv
  have hmin : IsLocalMin (fun t : ℝ ↦ (φ t).re) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only
    have h0 : (φ 0).re = 0 := by simp [φ, hγ0, hα_root]
    rw [h0]; exact hφ_re t
  have hw_re : w.re = 0 := hmin.hasDerivAt_eq_zero hre_deriv
  have hw_im : w.im = 0 := by
    have hconst : HasDerivAt (fun t : ℝ ↦ (φ t).im) 0 0 := by
      rw [_root_.funext hφ_im]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact him_deriv.unique hconst
  have hw0 : w = 0 := Complex.ext hw_re hw_im
  dsimp only [w] at hw0
  rcases mul_eq_zero.mp hw0 with h1 | h2
  · exact absurd h1 (pow_ne_zero n (inv_ne_zero hα0))
  · rcases mul_eq_zero.mp h2 with h3 | h4
    · exact absurd h3 (mul_ne_zero hα0 Complex.I_ne_zero)
    · exact h4

private lemma le_zero_of_continuous_of_Ioo {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ≤ 0) : g 0 ≤ 0 := by
  suffices ∀ ε > (0 : ℝ), g 0 ≤ 0 + ε from le_of_forall_pos_le_add this
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp (hg.tendsto 0) ε hε
  let t₀ : ℝ := min (δ / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (by norm_num)
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht₀_pos, (min_le_right _ _).trans_lt (by norm_num)⟩
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hd := hclose ht₀_dist
  rw [Real.dist_eq] at hd
  linarith [h t₀ ht₀_mem, abs_lt.mp hd]

private lemma exists_quadratic_conj_factor {k : ℕ} {G : ℂ[X]}
    (hG_deg : ∀ j > 2 * (k + 1), G.coeff j = 0)
    (hG_nonneg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ (k + 1) * G.eval z)
    (hG_sym : G.conjReverse (2 * (k + 1)) = G)
    {α : ℂ} (hα0 : α ≠ 0) (hα_root : G.eval α = 0) :
    ∃ G₁ : ℂ[X],
      (∀ j > 2 * k, G₁.coeff j = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ k * G₁.eval z) ∧
      G = ((X - C α) * (X - C α).conjReverse 1) * G₁ := by
  let F : ℂ[X] := (X - C α) * (X - C α).conjReverse 1
  let β : ℂ := (starRingEnd ℂ α)⁻¹
  have hα_bar0 : starRingEnd ℂ α ≠ 0 :=
    fun h0 ↦ hα0 (by simpa using congrArg (starRingEnd ℂ) h0)
  have hF_fac : F = -C (starRingEnd ℂ α) * ((X - C α) * (X - C β)) := by
    dsimp only [F, β]
    rw [conjReverse_one_X_sub_C]
    have hid : (1 - C (starRingEnd ℂ α) * X : ℂ[X]) =
        -C (starRingEnd ℂ α) * (X - C (starRingEnd ℂ α)⁻¹) := by
      rw [neg_mul, mul_sub, ← C_mul, mul_inv_cancel₀ hα_bar0, C_1]; ring
    rw [hid]; ring
  have hdiv : (X - C α) * (X - C β) ∣ G := by
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hα_root
    by_cases hα1 : ‖α‖ = 1
    · have hβ_eq : β = α := inv_conj_of_norm_eq_one hα1
      rw [hβ_eq]
      have hG'_α : G.derivative.eval α = 0 :=
        derivative_eval_eq_zero_of_circle_nonneg hG_nonneg hα1 hα_root
      have hQ_α : Q.eval α = 0 := by
        rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hG'_α
        exact hG'_α
      obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hQ_α
      exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
    · have hβ_ne_α : β ≠ α := fun heq ↦ hα1 <| by
        have hnorm := congrArg norm heq
        dsimp only [β] at hnorm
        rw [norm_inv, Complex.norm_conj] at hnorm
        nlinarith [norm_nonneg α, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα0)]
      have hβ0 : β ≠ 0 := inv_ne_zero hα_bar0
      have hG_β : G.eval β = 0 := by
        have hev := congrArg (eval β) hG_sym.symm
        rw [eval_conjReverse_of_ne_zero hG_deg hβ0] at hev
        have hinv : (starRingEnd ℂ β)⁻¹ = α := by simp [β]
        rw [hinv, hα_root, map_zero, mul_zero] at hev
        exact hev
      have hQ_β : Q.eval β = 0 := by
        rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hG_β
        exact (mul_eq_zero.mp hG_β).resolve_left (sub_ne_zero.mpr hβ_ne_α)
      obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hQ_β
      exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  obtain ⟨R, hR⟩ := hdiv
  let G₁ : ℂ[X] := C (-(starRingEnd ℂ α)⁻¹) * R
  have hG_eq : G = F * G₁ := by
    dsimp only [G₁]
    have hc : -C (starRingEnd ℂ α) * C (-(starRingEnd ℂ α)⁻¹) = (1 : ℂ[X]) := by
      rw [neg_mul, ← C_mul, mul_neg, mul_inv_cancel₀ hα_bar0, C_neg, C_1, neg_neg]
    calc
      G = 1 * (((X - C α) * (X - C β)) * R) := by rw [one_mul, ← hR]
      _ = (-C (starRingEnd ℂ α) * C (-(starRingEnd ℂ α)⁻¹)) *
            (((X - C α) * (X - C β)) * R) := by rw [hc]
      _ = F * (C (-(starRingEnd ℂ α)⁻¹) * R) := by rw [hF_fac]; ring
  have hG₁_deg : ∀ j > 2 * k, G₁.coeff j = 0 := by
    by_cases hG₁0 : G₁ = 0
    · simp [hG₁0]
    · have hF_deg2 : F.natDegree = 2 := by
        rw [hF_fac, ← C_neg, natDegree_C_mul (neg_ne_zero.mpr hα_bar0),
          natDegree_mul (X_sub_C_ne_zero α) (X_sub_C_ne_zero β), natDegree_X_sub_C,
          natDegree_X_sub_C]
      have hF0 : F ≠ 0 := fun h0 ↦ by simp [h0] at hF_deg2
      have hG_nat : G.natDegree ≤ 2 * (k + 1) := natDegree_le_iff_coeff_eq_zero.mpr hG_deg
      rw [hG_eq, natDegree_mul hF0 hG₁0, hF_deg2] at hG_nat
      exact natDegree_le_iff_coeff_eq_zero.mp (by omega)
  have hF_circle : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ * F.eval z = ((‖z - α‖ ^ 2 : ℝ) : ℂ) := fun z hz ↦ by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
    dsimp only [F]
    rw [eval_mul, eval_conjReverse_of_norm_eq_one (fun _ hj ↦ coeff_X_sub_C_eq_zero_of_gt_one α hj)
      hz, pow_one, eval_sub, eval_X, eval_C]
    calc
      z⁻¹ * ((z - α) * (z * starRingEnd ℂ (z - α)))
        = (z⁻¹ * z) * ((z - α) * starRingEnd ℂ (z - α)) := by ring
      _ = ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
          rw [inv_mul_cancel₀ hz0, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hG₁_away : ∀ z : ℂ, ‖z‖ = 1 → z ≠ α → 0 ≤ z⁻¹ ^ k * G₁.eval z := fun z hz hzα ↦ by
    have hpos : 0 < ‖z - α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzα))
    have hmul_eq : z⁻¹ ^ (k + 1) * G.eval z =
        ((‖z - α‖ ^ 2 : ℝ) : ℂ) * (z⁻¹ ^ k * G₁.eval z) := by
      rw [hG_eq, eval_mul, pow_succ', ← hF_circle z hz]; ring
    have hnn := hG_nonneg z hz
    rw [hmul_eq, Complex.nonneg_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hnn
    rw [Complex.nonneg_iff]
    exact ⟨nonneg_of_mul_nonneg_right hnn.1 hpos,
      ((mul_eq_zero.mp hnn.2.symm).resolve_left hpos.ne').symm⟩
  refine ⟨G₁, hG₁_deg, fun z hz ↦ ?_, hG_eq⟩
  by_cases hzα : z = α
  · subst hzα
    let γ : ℝ → ℂ := fun t ↦ z * Complex.exp ((t : ℂ) * Complex.I)
    let η : ℝ → ℂ := fun t ↦ (z⁻¹ * Complex.exp (-(t : ℂ) * Complex.I)) ^ k * G₁.eval (γ t)
    have hη_eq : ∀ t : ℝ, η t = (γ t)⁻¹ ^ k * G₁.eval (γ t) := fun t ↦ by
      dsimp only [η, γ]; rw [mul_inv, ← Complex.exp_neg, neg_mul]
    have hη0 : η 0 = z⁻¹ ^ k * G₁.eval z := by simp [η, γ]
    have hcont : Continuous η := by fun_prop
    have hη_away : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ η t := fun t ht ↦ by
      rw [hη_eq t]
      refine hG₁_away (γ t) (by simp [γ, hz, Complex.norm_exp_ofReal_mul_I]) fun heq ↦ ?_
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
      have hexp1 : Complex.exp ((t : ℂ) * Complex.I) = 1 :=
        mul_left_cancel₀ hz0 (heq.trans (mul_one z).symm)
      have him := congrArg Complex.im hexp1
      rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
      exact (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.two_le_pi])).ne' him
    have hre0 : 0 ≤ (η 0).re := by
      have hneg := le_zero_of_continuous_of_Ioo (g := fun t ↦ -(η t).re) (by fun_prop)
        fun t ht ↦ neg_nonpos.mpr (Complex.nonneg_iff.mp (hη_away t ht)).1
      linarith
    have him_le : (η 0).im ≤ 0 :=
      le_zero_of_continuous_of_Ioo (g := fun t ↦ (η t).im) (by fun_prop)
        fun t ht ↦ (Complex.nonneg_iff.mp (hη_away t ht)).2.symm.le
    have him_ge : 0 ≤ (η 0).im := by
      have hneg := le_zero_of_continuous_of_Ioo (g := fun t ↦ -(η t).im) (by fun_prop)
        fun t ht ↦ neg_nonpos.mpr (Complex.nonneg_iff.mp (hη_away t ht)).2.le
      linarith
    rw [← hη0, Complex.nonneg_iff]
    exact ⟨hre0, le_antisymm him_ge him_le⟩
  · exact hG₁_away z hz hzα

private lemma exists_fejerRiesz_conjReverse_unconstrained :
    ∀ (n : ℕ) {G : ℂ[X]},
      (∀ j > 2 * n, G.coeff j = 0) →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ n * G.eval z) →
      ∃ P₀ : ℂ[X], (∀ j > n, P₀.coeff j = 0) ∧ G = P₀ * P₀.conjReverse n
  | 0, G, hG_deg, hG_nonneg => by
      have hG_eq : G = C (G.coeff 0) :=
        eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (natDegree_le_iff_coeff_eq_zero.mpr hG_deg))
      have h1 := hG_nonneg 1 norm_one
      rw [inv_one, one_pow, one_mul, hG_eq, eval_C] at h1
      have hc := Complex.nonneg_iff.mp h1
      let s : ℂ := ((Real.sqrt (G.coeff 0).re : ℝ) : ℂ)
      refine ⟨C s, fun j hj ↦ coeff_C_of_ne_zero (by omega), ?_⟩
      rw [conjReverse_C, monomial_zero_left, ← C_mul,
        show starRingEnd ℂ s = s by simp [s],
        show s * s = G.coeff 0 by
          dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.1]
          exact Complex.ext rfl hc.2,
        ← hG_eq]
  | k + 1, G, hG_deg, hG_nonneg => by
      by_cases hG0 : G = 0
      · subst hG0; exact ⟨0, by simp, by simp⟩
      have hG_sym := conjReverse_two_mul_eq_self_of_circle_nonneg hG_deg hG_nonneg
      by_cases h0 : G.eval 0 = 0
      · obtain ⟨G₁, hG_X⟩ := dvd_iff_isRoot.mpr h0
        rw [C_0, sub_zero] at hG_X
        have hc0 : G.coeff 0 = 0 := (coeff_zero_eq_eval_zero G).trans h0
        have hc_top : G.coeff (2 * (k + 1)) = 0 := by
          have h := congrArg (fun q : ℂ[X] ↦ q.coeff (2 * (k + 1))) hG_sym.symm
          rwa [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, hc0, map_zero] at h
        have hG₁_deg : ∀ j > 2 * k, G₁.coeff j = 0 := fun j hj ↦ by
          have hcoeff : G.coeff (j + 1) = G₁.coeff j := by
            rw [hG_X, mul_comm, coeff_mul_X]
          rw [← hcoeff]
          by_cases hjeq : j + 1 = 2 * (k + 1)
          · rw [hjeq]; exact hc_top
          · exact hG_deg (j + 1) (by omega)
        have hG₁_nn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ k * G₁.eval z := fun z hz ↦ by
          have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
          have heq : z⁻¹ ^ (k + 1) * G.eval z = z⁻¹ ^ k * G₁.eval z := by
            rw [hG_X, eval_mul, eval_X, pow_succ]
            calc
              z⁻¹ ^ k * z⁻¹ * (z * G₁.eval z)
                = z⁻¹ ^ k * (z⁻¹ * z) * G₁.eval z := by ring
              _ = z⁻¹ ^ k * G₁.eval z := by rw [inv_mul_cancel₀ hz0, mul_one]
          exact heq ▸ hG_nonneg z hz
        obtain ⟨P₁, hP₁_deg, hG₁_eq⟩ :=
          exists_fejerRiesz_conjReverse_unconstrained k hG₁_deg hG₁_nn
        have hP₁_cr : P₁.conjReverse (k + 1) = X * P₁.conjReverse k := by
          ext j
          rcases j with _ | j
          · simp [coeff_conjReverse, hP₁_deg (k + 1) (by omega)]
          · rw [mul_comm, coeff_mul_X, coeff_conjReverse, coeff_conjReverse]
            by_cases hj : j ≤ k
            · simp [hj, show j + 1 ≤ k + 1 by omega, show k + 1 - (j + 1) = k - j by omega]
            · simp [hj, show ¬ (j + 1 ≤ k + 1) by omega]
        refine ⟨P₁, fun j hj ↦ hP₁_deg j (by omega), ?_⟩
        rw [hP₁_cr, show P₁ * (X * P₁.conjReverse k) = X * (P₁ * P₁.conjReverse k) by ring,
          ← hG₁_eq, ← hG_X]
      · have hc0_ne : G.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
        have hc_top_ne : G.coeff (2 * (k + 1)) ≠ 0 := by
          have h := congrArg (fun q : ℂ[X] ↦ q.coeff (2 * (k + 1))) hG_sym.symm
          rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self] at h
          rw [h]; exact fun h0 ↦ hc0_ne (by simpa using congrArg (starRingEnd ℂ) h0)
        have hdeg_pos : 0 < G.degree := natDegree_pos_iff_degree_pos.mp
          ((by omega : 0 < 2 * (k + 1)).trans_le (le_natDegree_of_ne_zero hc_top_ne))
        obtain ⟨α, hα_root⟩ := Complex.exists_root hdeg_pos
        rw [IsRoot.def] at hα_root
        have hα0 : α ≠ 0 := fun hα_eq ↦ h0 (hα_eq ▸ hα_root)
        obtain ⟨G₁, hG₁_deg, hG₁_nn, hG_fac⟩ :=
          exists_quadratic_conj_factor hG_deg hG_nonneg hG_sym hα0 hα_root
        obtain ⟨P₁, hP₁_deg, hG₁_eq⟩ :=
          exists_fejerRiesz_conjReverse_unconstrained k hG₁_deg hG₁_nn
        let P₀ : ℂ[X] := (X - C α) * P₁
        have hXα_deg : ∀ j > 1, (X - C α).coeff j = 0 :=
          fun _ hj ↦ coeff_X_sub_C_eq_zero_of_gt_one α hj
        have hP₀_deg : ∀ j > k + 1, P₀.coeff j = 0 :=
          fun _ hj ↦ coeff_mul_eq_zero_of_gt hXα_deg hP₁_deg (by omega)
        have hP₀_cr : P₀.conjReverse (k + 1) =
            (X - C α).conjReverse 1 * P₁.conjReverse k := by
          simpa [Nat.add_comm 1 k] using conjReverse_mul hXα_deg hP₁_deg
        refine ⟨P₀, hP₀_deg, ?_⟩
        rw [hG_fac, hG₁_eq, hP₀_cr]
        dsimp only [P₀]; ring

private lemma exists_outer_from_conjReverse :
    ∀ (m : ℕ) {n : ℕ} {P₀ : ℂ[X]},
      P₀ ≠ 0 → diskRootCount P₀ = m → (∀ j > n, P₀.coeff j = 0) →
      ∃ P : ℂ[X],
        (∀ j > n, P.coeff j = 0) ∧
        (∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) ∧
        P * P.conjReverse n = P₀ * P₀.conjReverse n
  | 0, _, P₀, hP₀, hc0, hP₀_deg =>
      ⟨P₀, hP₀_deg, (diskRootCount_eq_zero_iff hP₀).mp hc0, rfl⟩
  | k + 1, n, P₀, hP₀, hck, hP₀_deg => by
      obtain ⟨z₀, H, _, _, hP₀_eq, hBH0, hBH_card, hdeg_step⟩ :=
        exists_blaschke_step_of_diskRootCount_eq_succ hP₀ hck
      obtain ⟨hn1, hH_deg, hBH_deg⟩ := hdeg_step n hP₀_deg
      let B : ℂ[X] := (X - C z₀).conjReverse 1
      have hXz₀_deg : ∀ j > 1, (X - C z₀).coeff j = 0 :=
        fun _ hj ↦ coeff_X_sub_C_eq_zero_of_gt_one z₀ hj
      have hB_deg : ∀ j > 1, B.coeff j = 0 := fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj
      have hn_eq : 1 + (n - 1) = n := by omega
      have hP₀_cr : P₀.conjReverse n = B * H.conjReverse (n - 1) := by
        have hcr := conjReverse_mul hXz₀_deg hH_deg
        rwa [hn_eq, ← hP₀_eq] at hcr
      have hBH_cr : (B * H).conjReverse n = (X - C z₀) * H.conjReverse (n - 1) := by
        have hcr := conjReverse_mul hB_deg hH_deg
        rwa [hn_eq, conjReverse_conjReverse hXz₀_deg] at hcr
      have hprod_eq : (B * H) * (B * H).conjReverse n = P₀ * P₀.conjReverse n := by
        rw [hBH_cr, hP₀_cr, hP₀_eq]; ring
      obtain ⟨P, hP_deg, hP_free, hP_prod⟩ :=
        exists_outer_from_conjReverse k hBH0 hBH_card hBH_deg
      exact ⟨P, hP_deg, hP_free, hP_prod.trans hprod_eq⟩

/-- **Outer complex Fejér–Riesz factorization**: if `G : ℂ[X]` has coefficients vanishing above
`2 * n` and satisfies `0 ≤ z⁻¹ ^ n * G.eval z` on `‖z‖ = 1`, then there exists an outer polynomial
`P : ℂ[X]` with coefficients vanishing above `n` and no roots in `{w : ℂ | ‖w‖ < 1}` (when `G ≠ 0`)
such that `G = P * P.conjReverse n`, hence
`z⁻¹ ^ n * G.eval z = P.eval z * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹)` for all `z ≠ 0` and
`‖P.eval z‖ ^ 2 = (z⁻¹ ^ n * G.eval z).re` on `‖z‖ = 1`. -/
theorem exists_outer_fejerRiesz_conjReverse {n : ℕ} {G : ℂ[X]}
    (hG_deg : ∀ j > 2 * n, G.coeff j = 0)
    (hG_nonneg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ n * G.eval z) :
    ∃ P : ℂ[X],
      (∀ j > n, P.coeff j = 0) ∧
      (G ≠ 0 → ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) ∧
      G = P * P.conjReverse n ∧
      (∀ z : ℂ, z ≠ 0 →
        z⁻¹ ^ n * G.eval z = P.eval z * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 = (z⁻¹ ^ n * G.eval z).re) := by
  have hmain : ∃ P : ℂ[X], (∀ j > n, P.coeff j = 0) ∧
      (G ≠ 0 → ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) ∧ G = P * P.conjReverse n := by
    by_cases hG0 : G = 0
    · subst hG0; exact ⟨0, by simp, fun h ↦ absurd rfl h, by simp⟩
    obtain ⟨P₀, hP₀_deg, hG_eq⟩ :=
      exists_fejerRiesz_conjReverse_unconstrained n hG_deg hG_nonneg
    have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hG0 (by simp [hG_eq, h0])
    obtain ⟨P, hP_deg, hP_free, hP_prod⟩ :=
      exists_outer_from_conjReverse (diskRootCount P₀) hP₀_ne rfl hP₀_deg
    exact ⟨P, hP_deg, fun _ ↦ hP_free, hG_eq.trans hP_prod.symm⟩
  obtain ⟨P, hP_deg, hP_free, hG_eq⟩ := hmain
  have hpunct : ∀ z : ℂ, z ≠ 0 →
      z⁻¹ ^ n * G.eval z = P.eval z * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹) := fun z hz ↦ by
    rw [hG_eq, eval_mul, eval_conjReverse_of_ne_zero hP_deg hz]
    calc
      z⁻¹ ^ n * (P.eval z * (z ^ n * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹)))
        = (z⁻¹ * z) ^ n * (P.eval z * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹)) := by
            rw [mul_pow]; ring
      _ = P.eval z * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹) := by
            rw [inv_mul_cancel₀ hz, one_pow, one_mul]
  refine ⟨P, hP_deg, hP_free, hG_eq, hpunct, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  rw [hpunct z hz0, inv_conj_of_norm_eq_one hz, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-! ### 3. Closed-Disk Derivative and Polar-Derivative Sum Bound -/

private lemma exists_norm_eq_one_mul_eq_norm (u : ℂ) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ α * u = (‖u‖ : ℂ) := by
  by_cases hu : u = 0
  · subst hu; exact ⟨1, norm_one, by simp⟩
  · refine ⟨(‖u‖ : ℂ) / u, ?_, div_mul_cancel₀ _ hu⟩
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg u), div_self (norm_ne_zero_iff.mpr hu)]

/-- **Closed-disk derivative and polar-derivative sum bound**: if all coefficients of `h : ℂ[X]`
above `m` vanish, then for every `z : ℂ` in the closed unit disk `‖z‖ ≤ 1`, the sum
`‖h.derivative.eval z‖ + ‖(m : ℂ) * h.eval z - z * h.derivative.eval z‖` is at most
`(m : ℝ) * h.circleSupNorm`. -/
theorem norm_eval_derivative_add_polar_le_of_norm_le_one {m : ℕ} {h : ℂ[X]}
    (hh_deg : ∀ k > m, h.coeff k = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖h.derivative.eval z‖ + ‖(m : ℂ) * h.eval z - z * h.derivative.eval z‖ ≤
      (m : ℝ) * h.circleSupNorm := by
  let Q : ℂ[X] := C (m : ℂ) * h - X * h.derivative
  obtain ⟨α, hα_norm, hα_eq⟩ := exists_norm_eq_one_mul_eq_norm (h.derivative.eval z)
  obtain ⟨β, hβ_norm, hβ_eq⟩ := exists_norm_eq_one_mul_eq_norm (Q.eval z)
  let R : ℂ[X] := C α * h.derivative + C β * Q
  have hQ_eval : ∀ w : ℂ, Q.eval w = (m : ℂ) * h.eval w - w * h.derivative.eval w := fun w ↦ by
    simp [Q]
  have hR_z : ‖R.eval z‖ =
      ‖h.derivative.eval z‖ + ‖(m : ℂ) * h.eval z - z * h.derivative.eval z‖ := by
    have hev : R.eval z =
        ((‖h.derivative.eval z‖ + ‖Q.eval z‖ : ℝ) : ℂ) := by
      simp [R, hα_eq, hβ_eq]
    rw [hev, Complex.norm_of_nonneg (by positivity), hQ_eval z]
  have hR_circle : R.circleSupNorm ≤ (m : ℝ) * h.circleSupNorm :=
    circleSupNorm_le_iff.mpr fun w hw ↦ by
      have htri : ‖R.eval w‖ ≤ ‖h.derivative.eval w‖ + ‖Q.eval w‖ := by
        calc
          ‖R.eval w‖ = ‖α * h.derivative.eval w + β * Q.eval w‖ := by simp [R]
          _ ≤ ‖α * h.derivative.eval w‖ + ‖β * Q.eval w‖ := norm_add_le _ _
          _ = ‖h.derivative.eval w‖ + ‖Q.eval w‖ := by
                rw [norm_mul, norm_mul, hα_norm, hβ_norm, one_mul, one_mul]
      have hQ_cr : ‖Q.eval w‖ = ‖(h.conjReverse m).derivative.eval w‖ := by
        rw [hQ_eval w, norm_eval_derivative_conjReverse_of_norm_eq_one hh_deg hw]
      exact htri.trans (hQ_cr ▸ norm_eval_derivative_add_conjReverse_le hh_deg hw)
  exact hR_z ▸ (norm_eval_le_circleSupNorm_of_norm_le_one hz).trans hR_circle

/-- Specialization of `Polynomial.norm_eval_derivative_add_polar_le_of_norm_le_one` at `z = 1` when
`h.eval 1 = 0`: `2 * ‖h.derivative.eval 1‖ ≤ (m : ℝ) * h.circleSupNorm`. -/
theorem two_mul_norm_eval_derivative_one_le_of_eval_one_eq_zero {m : ℕ} {h : ℂ[X]}
    (hh_deg : ∀ k > m, h.coeff k = 0) (hh1 : h.eval 1 = 0) :
    2 * ‖h.derivative.eval 1‖ ≤ (m : ℝ) * h.circleSupNorm := by
  have h := norm_eval_derivative_add_polar_le_of_norm_le_one hh_deg (z := 1) norm_one.le
  rw [hh1, mul_zero, zero_sub, one_mul, norm_neg, ← two_mul] at h
  exact h

/-! ### 4. Concrete Extremal and Non-Vacuity Witnesses -/

/-- **Extremal Fejér–Riesz witness $P_n(z) = (z^n - 1) / 2$**: for $n \ge 1$, the polynomial
$P_n = \frac{1}{2}(X^n - 1) \in \mathbb{C}[X]$ has coefficients vanishing above $n$, has no roots
in $\{|w| < 1\}$, satisfies $\|P_n\|_{\mathbb{T}} \le 1$ and $|P_n'(1)| = n / 2$, and its product
$G_n = P_n \cdot P_n^{*,n}$ is nonzero, has coefficients vanishing above $2n$, and satisfies
$0 \le z^{-n} G_n(z)$ on $|z| = 1$. -/
theorem fejerRiesz_extremal_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    let P : ℂ[X] := C (1 / 2 : ℂ) * (X ^ n - 1)
    let G : ℂ[X] := P * P.conjReverse n
    (∀ j > n, P.coeff j = 0) ∧
      (∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) ∧
      P.circleSupNorm ≤ 1 ∧
      ‖P.derivative.eval 1‖ = (n : ℝ) / 2 ∧
      G ≠ 0 ∧
      (∀ j > 2 * n, G.coeff j = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z⁻¹ ^ n * G.eval z) := by
  intro P G
  have hn0 : n ≠ 0 := by omega
  have hP_deg : ∀ j > n, P.coeff j = 0 := fun j hj ↦ by
    simp [P, coeff_X_pow, coeff_one, show j ≠ n by omega, show j ≠ 0 by omega]
  have hP_free : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0 := fun w hw h0 ↦ by
    have hsub : w ^ n - 1 = 0 := by
      simpa [P] using h0
    have hpow1 : ‖w ^ n‖ = 1 := by rw [sub_eq_zero.mp hsub, norm_one]
    have hlt : ‖w ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw hn0
    linarith
  have hP_sup : P.circleSupNorm ≤ 1 := circleSupNorm_le_iff.mpr fun z hz ↦ by
    have htri : ‖z ^ n - 1‖ ≤ 2 := by
      calc
        ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
    have hev : ‖P.eval z‖ = (1 / 2 : ℝ) * ‖z ^ n - 1‖ := by simp [P]
    linarith
  have hP_deriv : ‖P.derivative.eval 1‖ = (n : ℝ) / 2 := by
    simp [P, derivative_mul, derivative_sub, derivative_X_pow]
    ring
  have hP_ne0 : P ≠ 0 := fun h0 ↦ hP_free 0 (by simp) (by simp [h0])
  have hPcr_ne0 : P.conjReverse n ≠ 0 := fun h0 ↦ by
    have h := congrArg (conjReverse n) h0
    rw [conjReverse_conjReverse hP_deg, conjReverse_zero] at h
    exact hP_ne0 h
  have hG_ne0 : G ≠ 0 := mul_ne_zero hP_ne0 hPcr_ne0
  have hG_deg : ∀ j > 2 * n, G.coeff j = 0 := fun j hj ↦
    coeff_mul_eq_zero_of_gt hP_deg (fun _ hm ↦ coeff_conjReverse_eq_zero_of_gt hm)
      (by omega)
  refine ⟨hP_deg, hP_free, hP_sup, hP_deriv, hG_ne0, hG_deg, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hev : z⁻¹ ^ n * G.eval z = ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [G]
    rw [eval_mul, eval_conjReverse_of_norm_eq_one hP_deg hz]
    calc
      z⁻¹ ^ n * (P.eval z * (z ^ n * starRingEnd ℂ (P.eval z)))
        = (z⁻¹ * z) ^ n * (P.eval z * starRingEnd ℂ (P.eval z)) := by rw [mul_pow]; ring
      _ = ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) := by
            rw [inv_mul_cancel₀ hz0, one_pow, one_mul, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
  rw [hev, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

/-- **Non-vacuity witness for Blaschke root-flip reduction**: the cubic
`g = (2 * X - 1) * (X - 1) ^ 2` has an interior open-disk root at `w = 1 / 2` (`‖1 / 2‖ < 1`),
vanishes to order two at `1` with `‖g''(1)‖ = 2`, and
`Polynomial.exists_diskFree_preserve_circle_and_secondDeriv_one` produces a degree-`≤ 3` polynomial
`q` with no roots in `{w : ℂ | ‖w‖ < 1}` preserving unit-circle values and `‖q''(1)‖ = 2`. -/
theorem diskFree_secondDeriv_one_cubic_witness :
    let g : ℂ[X] := (2 * X - 1) * (X - 1) ^ 2
    g.eval (1 / 2 : ℂ) = 0 ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧
      ∃ q : ℂ[X],
        (∀ j > 3, q.coeff j = 0) ∧
        (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧
        q.circleSupNorm = g.circleSupNorm ∧
        q.eval 1 = 0 ∧
        q.derivative.eval 1 = 0 ∧
        ‖q.derivative.derivative.eval 1‖ = 2 := by
  intro g
  have hg_half : g.eval (1 / 2 : ℂ) = 0 := by simp [g]
  have hhalf_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hg_ne0 : g ≠ 0 := fun h0 ↦ by
    have hev : g.eval 2 = 0 := by simp [h0]
    simp only [g, eval_mul, eval_sub, eval_ofNat, eval_X, eval_one, eval_pow] at hev
    norm_num at hev
  have hg_deg : ∀ j > 3, g.coeff j = 0 := by
    have hexp : g = 2 * X ^ 3 - 5 * X ^ 2 + 4 * X - 1 := by dsimp only [g]; ring
    intro j hj
    rw [hexp]
    simp [coeff_X_pow, coeff_X, coeff_one, show j ≠ 3 by omega, show j ≠ 2 by omega,
      show 1 ≠ j by omega, show j ≠ 0 by omega]
  have hg1 : g.eval 1 = 0 := by simp [g]
  have hg'1 : g.derivative.eval 1 = 0 := by
    have hexp : g = 2 * X ^ 3 - 5 * X ^ 2 + 4 * X - 1 := by dsimp only [g]; ring
    rw [hexp]; simp [derivative_sub, derivative_add, derivative_mul]; ring
  have hg''1 : ‖g.derivative.derivative.eval 1‖ = 2 := by
    have hexp : g = 2 * X ^ 3 - 5 * X ^ 2 + 4 * X - 1 := by dsimp only [g]; ring
    have hd2 : g.derivative.derivative.eval 1 = 2 := by
      rw [hexp]; simp [derivative_sub, derivative_add, derivative_mul]; ring
    rw [hd2]; norm_num
  obtain ⟨q, hq_deg, hq_free, _, hq_sup, hq1, hq'1, hq''1⟩ :=
    exists_diskFree_preserve_circle_and_secondDeriv_one hg_deg hg1 hg'1
  exact ⟨hg_half, hhalf_lt, q, hq_deg, hq_free hg_ne0, hq_sup, hq1, hq'1, hq''1.trans hg''1⟩

/-- **Sharpness witness for the closed-disk derivative and polar-derivative sum bound**: for `m ≥ 1`
and every `z : ℂ` on `‖z‖ = 1`, `h = X ^ m` attains exact equality in
`Polynomial.norm_eval_derivative_add_polar_le_of_norm_le_one`. -/
theorem norm_eval_derivative_add_polar_X_pow {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(X ^ m : ℂ[X]).derivative.eval z‖ +
        ‖(m : ℂ) * (X ^ m : ℂ[X]).eval z - z * (X ^ m : ℂ[X]).derivative.eval z‖ =
      (m : ℝ) * (X ^ m : ℂ[X]).circleSupNorm := by
  have hpow : z * z ^ (m - 1) = z ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, circleSupNorm_X_pow, mul_one,
    norm_mul, Complex.norm_natCast, norm_pow, hz, one_pow]
  rw [show (m : ℂ) * z ^ m - z * ((m : ℂ) * z ^ (m - 1)) =
      (m : ℂ) * (z ^ m - z * z ^ (m - 1)) by ring,
    hpow, sub_self, mul_zero, norm_zero, add_zero]

end Polynomial

end Papers.arxiv_2110_10730

end
