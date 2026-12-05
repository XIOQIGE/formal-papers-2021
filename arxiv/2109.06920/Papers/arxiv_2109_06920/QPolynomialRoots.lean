module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2109_06920.PowerPolynomials

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Polynomial $Q^k(t)$, Cayley Root Characterization, and Real Simple Roots

Section 4 (`\label{secpower}`, Lemma `\label{lmm_Qroots}`, lines 762--784) of A. Altavilla
and S. Mongodi, *Slice regular functions as covering maps and global $\star$-roots*
(`arXiv:2109.06920`): univariate polynomials $P^k(t) = p_0^k(t, 1)$ and $Q^k(t) = p_1^{k-1}(t, 1)$,
complexified polynomial `QPolyC`, Cayley root criterion $((z - i)/(z + i))^k = 1$, explicit
cotangent roots $r_m = \cot((m + 1)\pi / k)$, reality of all roots, separability/simplicity of all
roots, and cardinality $\lfloor (k - 1) / 2 \rfloor$ of the positive root set $R_k$.

## Main declarations

* `Papers.arxiv_2109_06920.PPoly`, `Papers.arxiv_2109_06920.QPoly`,
  `Papers.arxiv_2109_06920.QPolyC`: univariate polynomials $P^k(t) = p_0^k(t, 1)$,
  $Q^k(t) = p_1^{k-1}(t, 1)$, and complexification $Q^k \in \mathbb{C}[X]$.
* `Papers.arxiv_2109_06920.eval_QPolyC_eq_zero_iff`, `Papers.arxiv_2109_06920.qRoot`,
  `Papers.arxiv_2109_06920.im_eq_zero_of_eval_QPolyC_eq_zero`,
  `Papers.arxiv_2109_06920.separable_QPoly`, `Papers.arxiv_2109_06920.separable_QPolyC`,
  `Papers.arxiv_2109_06920.card_roots_QPoly`, `Papers.arxiv_2109_06920.posRootsQ`,
  `Papers.arxiv_2109_06920.natCard_posRootsQ`: reality and simplicity of all roots of $Q^k$
  (`Lemma \ref{lmm_Qroots}`) and positive root set $R_k$.

## Source correspondence

`main_revised__2_.tex` (Section 4, `\label{lmm_Qroots}`).

## Formalization notes

In `main_revised__2_.tex`, $Q^k(t) = (t^2 + 1)^{k-1} U_{k-1}(t/(1+t^2))$ has an exponent and
argument typo for $(t^2 + 1)^{(k-1)/2} U_{k-1}(t / \sqrt{1 + t^2})$ (which already follows from
`p1Poly_eq_pow_mul_chebyshev_U` in `PowerPolynomials.lean`).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2109_06920

section QPolynomialAndRoots

mutual
/-- Real polynomial $P^k(t) = p_0^k(t, 1)$. -/
noncomputable def PPoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => Polynomial.X * PPoly k - QPoly k

/-- Real polynomial $Q^k(t) = p_1^{k-1}(t, 1)$ (with value `0` at `k = 0`). -/
noncomputable def QPoly : ℕ → ℝ[X]
  | 0 => 0
  | k + 1 => PPoly k + Polynomial.X * QPoly k
end

/-- Complexification $Q^k(z) \in \mathbb{C}[X]$ of `QPoly k`. -/
noncomputable def QPolyC (k : ℕ) : ℂ[X] :=
  (QPoly k).map (algebraMap ℝ ℂ)

/-- Definitional unfolding of `QPolyC`. -/
theorem QPolyC_def (k : ℕ) : QPolyC k = (QPoly k).map (algebraMap ℝ ℂ) :=
  rfl

@[simp, grind =]
theorem PPoly_zero : PPoly 0 = 1 :=
  rfl

@[simp, grind =]
theorem QPoly_zero : QPoly 0 = 0 :=
  rfl

@[simp, grind =]
theorem PPoly_succ (k : ℕ) : PPoly (k + 1) = Polynomial.X * PPoly k - QPoly k :=
  rfl

@[simp, grind =]
theorem QPoly_succ (k : ℕ) : QPoly (k + 1) = PPoly k + Polynomial.X * QPoly k :=
  rfl

private lemma eval_PQPoly (k : ℕ) (t : ℝ) :
    (PPoly k).eval t = p0Poly k t 1 ∧ (QPoly k).eval t = p1Poly k t 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih.1, ih.2]

@[simp, grind =]
theorem eval_PPoly (k : ℕ) (t : ℝ) : (PPoly k).eval t = p0Poly k t 1 :=
  (eval_PQPoly k t).1

@[simp, grind =]
theorem eval_QPoly (k : ℕ) (t : ℝ) : (QPoly k).eval t = p1Poly k t 1 :=
  (eval_PQPoly k t).2

private lemma eval_PQPolyC (k : ℕ) (z : ℂ) :
    ((PPoly k).map (algebraMap ℝ ℂ)).eval z = p0Poly k z 1 ∧ (QPolyC k).eval z = p1Poly k z 1 := by
  induction k with
  | zero => simp [QPolyC_def]
  | succ k ih =>
    rw [QPolyC_def] at ih ⊢
    constructor
    · rw [PPoly_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih.1, ih.2, p0Poly_succ]
      ring
    · rw [QPoly_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, ih.1, ih.2, p1Poly_succ]

@[simp, grind =]
theorem eval_QPolyC (k : ℕ) (z : ℂ) : (QPolyC k).eval z = p1Poly k z 1 :=
  (eval_PQPolyC k z).2

/-- Real and imaginary parts of $(t + i)^k$: $(t + i)^k = p_0^k(t, 1) + i \, Q^k(t)$. -/
theorem add_I_pow_eq (k : ℕ) (t : ℝ) :
    ((t : ℂ) + Complex.I) ^ k =
      ((p0Poly k t 1 : ℝ) : ℂ) + Complex.I * (((QPoly k).eval t : ℝ) : ℂ) := by
  have hv : Complex.I ^ 2 = -algebraMap ℝ ℂ (1 : ℝ) := by simp [Complex.I_sq]
  have h := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℝ) (A := ℂ) (x := t) hv k
  change (algebraMap ℝ ℂ t + Complex.I) ^ k =
    algebraMap ℝ ℂ (p0Poly k t 1) + Complex.I * algebraMap ℝ ℂ ((QPoly k).eval t)
  rw [h, eval_QPoly k t, mul_comm Complex.I]

/-- Imaginary part identity $Q^k(t) = \mathrm{Im}((t + i)^k)$ for real $t$. -/
theorem im_add_I_pow (k : ℕ) (t : ℝ) : (((t : ℂ) + Complex.I) ^ k).im = (QPoly k).eval t := by
  rw [add_I_pow_eq]
  simp

/-- Complex difference identity $2 i \, Q^k(z) = (z + i)^k - (z - i)^k$. -/
theorem two_mul_I_mul_eval_QPolyC (k : ℕ) (z : ℂ) :
    2 * Complex.I * (QPolyC k).eval z = (z + Complex.I) ^ k - (z - Complex.I) ^ k := by
  have hv1 : Complex.I ^ 2 = -algebraMap ℂ ℂ (1 : ℂ) := by simp [Complex.I_sq]
  have hv2 : (-Complex.I) ^ 2 = -algebraMap ℂ ℂ (1 : ℂ) := by simp [Complex.I_sq]
  have hpos := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℂ) (A := ℂ) (x := z) hv1 k
  have hneg := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℂ) (A := ℂ) (x := z) hv2 k
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← sub_eq_add_neg, mul_neg] at hpos hneg
  rw [eval_QPolyC, hpos, hneg]
  ring

private lemma pq_degree_leadingCoeff {k : ℕ} (hk : 1 ≤ k) :
    (PPoly k).degree = k ∧ (PPoly k).leadingCoeff = 1 ∧
      (QPoly k).degree = (k - 1 : ℕ) ∧ (QPoly k).leadingCoeff = (k : ℝ) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      obtain ⟨hPd, hPl, hQd, hQl⟩ := ih hn1
      have hXP_deg : (Polynomial.X * PPoly n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [mul_comm, Polynomial.degree_mul_X, hPd, Nat.cast_add, Nat.cast_one]
      have hXP_lc : (Polynomial.X * PPoly n).leadingCoeff = 1 := by
        rw [mul_comm, Polynomial.leadingCoeff_mul_X, hPl]
      have hXQ_deg : (Polynomial.X * QPoly n).degree = (n : WithBot ℕ) := by
        rw [mul_comm, Polynomial.degree_mul_X, hQd]
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
        exact_mod_cast hsub
      have hXQ_lc : (Polynomial.X * QPoly n).leadingCoeff = (n : ℝ) := by
        rw [mul_comm, Polynomial.leadingCoeff_mul_X, hQl]
      have hlt_P : (QPoly n).degree < (Polynomial.X * PPoly n).degree := by
        rw [hQd, hXP_deg]
        exact WithBot.coe_lt_coe.mpr
          (Nat.lt_trans (Nat.sub_lt hn1 zero_lt_one) (Nat.lt_succ_self n))
      have hP_succ_deg : (PPoly (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [PPoly_succ, Polynomial.degree_sub_eq_left_of_degree_lt hlt_P, hXP_deg]
      have hP_succ_lc : (PPoly (n + 1)).leadingCoeff = 1 := by
        rw [PPoly_succ, Polynomial.leadingCoeff_sub_of_degree_lt hlt_P, hXP_lc]
      have hsum_ne : (PPoly n).leadingCoeff + (Polynomial.X * QPoly n).leadingCoeff ≠ 0 := by
        rw [hPl, hXQ_lc]
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        linarith
      have heq_deg : (PPoly n).degree = (Polynomial.X * QPoly n).degree := by
        rw [hPd, hXQ_deg]
      have hQ_succ_deg : (QPoly (n + 1)).degree = (n : WithBot ℕ) := by
        rw [QPoly_succ, Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero hsum_ne,
          ← heq_deg, max_self, hPd]
      have hQ_succ_lc : (QPoly (n + 1)).leadingCoeff = ((n + 1 : ℕ) : ℝ) := by
        rw [QPoly_succ, Polynomial.leadingCoeff_add_of_degree_eq heq_deg hsum_ne,
          hPl, hXQ_lc, add_comm]
        push_cast
        rfl
      exact ⟨hP_succ_deg, hP_succ_lc, hQ_succ_deg, hQ_succ_lc⟩

/-- For `1 ≤ k`, the leading coefficient of `QPoly k` is `(k : ℝ)`. -/
theorem leadingCoeff_QPoly {k : ℕ} (hk : 1 ≤ k) : (QPoly k).leadingCoeff = (k : ℝ) :=
  (pq_degree_leadingCoeff hk).2.2.2

/-- For `1 ≤ k`, `QPoly k` is nonzero. -/
theorem QPoly_ne_zero {k : ℕ} (hk : 1 ≤ k) : QPoly k ≠ 0 := by
  intro h
  have hlc := leadingCoeff_QPoly hk
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith

/-- For `1 ≤ k`, `QPolyC k` is nonzero. -/
theorem QPolyC_ne_zero {k : ℕ} (hk : 1 ≤ k) : QPolyC k ≠ 0 :=
  Polynomial.map_ne_zero (QPoly_ne_zero hk)

/-- For `1 ≤ k`, `QPoly k` has degree `k - 1`. -/
theorem natDegree_QPoly {k : ℕ} (hk : 1 ≤ k) : (QPoly k).natDegree = k - 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (pq_degree_leadingCoeff hk).2.2.1

/-- For `1 ≤ k`, `QPolyC k` has degree `k - 1`. -/
theorem natDegree_QPolyC {k : ℕ} (hk : 1 ≤ k) : (QPolyC k).natDegree = k - 1 := by
  rw [QPolyC_def, Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
    natDegree_QPoly hk]

/-- Cayley root criterion for $Q^k$: for `1 ≤ k`, $Q^k(z) = 0$ if and only if $z + i \ne 0$
and $((z - i)/(z + i))^k = 1$. -/
theorem eval_QPolyC_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (QPolyC k).eval z = 0 ↔ z + Complex.I ≠ 0 ∧ ((z - Complex.I) / (z + Complex.I)) ^ k = 1 := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdiff : (QPolyC k).eval z = 0 ↔ (z + Complex.I) ^ k - (z - Complex.I) ^ k = 0 := by
    rw [← two_mul_I_mul_eval_QPolyC, mul_eq_zero]
    exact (or_iff_right h2I).symm
  rw [hdiff, sub_eq_zero]
  constructor
  · intro hpow
    have hne : z + Complex.I ≠ 0 := by
      intro hz
      have hzp : z = -Complex.I := eq_neg_of_add_eq_zero_left hz
      rw [hz, zero_pow (Nat.ne_of_gt hk)] at hpow
      have hsub : z - Complex.I = -2 * Complex.I := by rw [hzp]; ring
      rw [hsub, eq_comm, pow_eq_zero_iff (Nat.ne_of_gt hk)] at hpow
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero hpow
    refine ⟨hne, ?_⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k hne)]
    exact hpow.symm
  · rintro ⟨hne, hdiv⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k hne)] at hdiv
    exact hdiv.symm

/-- Explicit real roots of $Q^k$: for `m : Fin (k - 1)`,
$r_m = \cot\bigl(\frac{(m + 1)\pi}{k}\bigr)$. -/
noncomputable def qRoot (k : ℕ) (m : Fin (k - 1)) : ℝ :=
  Real.cos (((m.1 + 1 : ℝ) * Real.pi) / k) / Real.sin (((m.1 + 1 : ℝ) * Real.pi) / k)

/-- Definitional unfolding of `qRoot`. -/
theorem qRoot_def (k : ℕ) (m : Fin (k - 1)) :
    qRoot k m =
      Real.cos (((m.1 + 1 : ℝ) * Real.pi) / k) / Real.sin (((m.1 + 1 : ℝ) * Real.pi) / k) :=
  rfl

private lemma qRoot_angle_mem_Ioo (k : ℕ) (m : Fin (k - 1)) :
    ((m.1 + 1 : ℝ) * Real.pi) / k ∈ Set.Ioo 0 Real.pi := by
  have hmlt := m.isLt
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_lt : (m.1 + 1 : ℝ) < k := by
    have : m.1 + 1 < k := by omega
    exact_mod_cast this
  constructor
  · positivity
  · exact (div_lt_iff₀ hkpos).mpr (by nlinarith [Real.pi_pos])

private lemma sin_qRoot_angle_pos (k : ℕ) (m : Fin (k - 1)) :
    0 < Real.sin (((m.1 + 1 : ℝ) * Real.pi) / k) :=
  Real.sin_pos_of_pos_of_lt_pi (qRoot_angle_mem_Ioo k m).1 (qRoot_angle_mem_Ioo k m).2

/-- The explicit cotangent points `qRoot k m` are roots of `QPoly k`. -/
theorem eval_QPoly_qRoot (k : ℕ) (m : Fin (k - 1)) : (QPoly k).eval (qRoot k m) = 0 := by
  have hmlt := m.isLt
  set θ : ℝ := ((m.1 + 1 : ℝ) * Real.pi) / k
  have hsin : Real.sin θ ≠ 0 := (sin_qRoot_angle_pos k m).ne'
  have hz : (qRoot k m : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hk : 1 ≤ k := by omega
  rw [← Complex.ofReal_inj, Complex.ofReal_zero]
  change (algebraMap ℝ ℂ) ((QPoly k).eval (qRoot k m)) = 0
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← QPolyC_def,
    eval_QPolyC_eq_zero_iff hk]
  refine ⟨hz, ?_⟩
  have hsinC : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hnum : (qRoot k m : ℂ) - Complex.I =
      Complex.exp (-θ * Complex.I) / Complex.sin θ := by
    rw [qRoot_def, show ((m.1 + 1 : ℝ) * Real.pi) / k = θ from rfl,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin]
    field_simp
    ring
  have hden : (qRoot k m : ℂ) + Complex.I =
      Complex.exp (θ * Complex.I) / Complex.sin θ := by
    rw [qRoot_def, show ((m.1 + 1 : ℝ) * Real.pi) / k = θ from rfl, Complex.exp_mul_I]
    rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin]
    field_simp
  change (((qRoot k m : ℂ) - Complex.I) / ((qRoot k m : ℂ) + Complex.I)) ^ k = 1
  rw [hnum, hden, div_div_div_cancel_right₀ hsinC,
    ← Complex.exp_sub, ← Complex.exp_nat_mul]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (k : ℂ) * (-θ * Complex.I - θ * Complex.I) =
      -((m.1 + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [θ]
    push_cast
    field_simp
    ring
  rw [hexp, neg_mul, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

/-- The explicit root parametrization `qRoot k` is strictly decreasing. -/
theorem strictAnti_qRoot (k : ℕ) : StrictAnti (qRoot k) := by
  intro a b hab
  have halt := a.isLt
  set θa : ℝ := ((a.1 + 1 : ℝ) * Real.pi) / k
  set θb : ℝ := ((b.1 + 1 : ℝ) * Real.pi) / k
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hθ : θa < θb := by
    apply div_lt_div_of_pos_right _ hkpos
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hab) Real.pi_pos
  have ha := qRoot_angle_mem_Ioo k a
  have hb := qRoot_angle_mem_Ioo k b
  have hsin_a := sin_qRoot_angle_pos k a
  have hsin_b := sin_qRoot_angle_pos k b
  rw [qRoot_def, qRoot_def, lt_div_iff₀ hsin_a, div_mul_eq_mul_div, div_lt_iff₀ hsin_b,
    ← sub_pos, show Real.cos θa * Real.sin θb - Real.cos θb * Real.sin θa =
      Real.sin (θb - θa) by rw [Real.sin_sub]; ring]
  exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ) (by linarith [ha.1, hb.2])

/-- All complex roots of $Q^k$ are real (Lemma 4.2, part 1). -/
theorem im_eq_zero_of_eval_QPolyC_eq_zero {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : (QPolyC k).eval z = 0) : z.im = 0 := by
  obtain ⟨hne, hpow⟩ := (eval_QPolyC_eq_zero_iff hk z).mp hz
  have hnorm : ‖(z - Complex.I) / (z + Complex.I)‖ = 1 := by
    have hpow_norm := congrArg norm hpow
    rw [norm_pow, norm_one] at hpow_norm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hk)).mp hpow_norm
  have hsq : ‖z + Complex.I‖ ^ 2 = ‖z - Complex.I‖ ^ 2 := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)] at hnorm
    rw [hnorm]
  have him : ‖z + Complex.I‖ ^ 2 = ‖z - Complex.I‖ ^ 2 + 4 * z.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  linarith

private lemma rootSet_QPoly_eq_range_qRoot {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.image (qRoot k)) = (QPoly k).roots.toFinset := by
  have hsub : Finset.univ.image (qRoot k) ⊆ (QPoly k).roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (QPoly_ne_zero hk), Polynomial.IsRoot.def]
    exact eval_QPoly_qRoot k m
  have hcard : (Finset.univ.image (qRoot k)).card = k - 1 := by
    rw [Finset.card_image_of_injective _ (strictAnti_qRoot k).injective, Finset.card_fin]
  have hle : (QPoly k).roots.toFinset.card ≤ k - 1 := by
    calc
      (QPoly k).roots.toFinset.card ≤ (QPoly k).roots.card := Multiset.toFinset_card_le _
      _ ≤ (QPoly k).natDegree := Polynomial.card_roots' (QPoly k)
      _ = k - 1 := natDegree_QPoly hk
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Every `QPoly k` for `1 ≤ k` is separable (all roots are simple, Lemma 4.2, part 2). -/
theorem separable_QPoly {k : ℕ} (hk : 1 ≤ k) : (QPoly k).Separable := by
  have hcard_eq : (QPoly k).roots.card = (QPoly k).natDegree := by
    have h1 : (Finset.univ.image (qRoot k)).card ≤ (QPoly k).roots.toFinset.card := by
      rw [rootSet_QPoly_eq_range_qRoot hk]
    have h2 : (Finset.univ.image (qRoot k)).card = k - 1 := by
      rw [Finset.card_image_of_injective _ (strictAnti_qRoot k).injective, Finset.card_fin]
    have h3 : (QPoly k).roots.toFinset.card ≤ (QPoly k).roots.card := Multiset.toFinset_card_le _
    have h4 : (QPoly k).roots.card ≤ (QPoly k).natDegree := Polynomial.card_roots' (QPoly k)
    have h5 : (QPoly k).natDegree = k - 1 := natDegree_QPoly hk
    omega
  have hsplits : (QPoly k).Splits := Polynomial.splits_iff_card_roots.mpr hcard_eq
  have hnodup : (QPoly k).roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, ← rootSet_QPoly_eq_range_qRoot hk,
      Finset.card_image_of_injective _ (strictAnti_qRoot k).injective, Finset.card_fin,
      hcard_eq, natDegree_QPoly hk]
  exact (Polynomial.nodup_roots_iff_of_splits (QPoly_ne_zero hk) hsplits).mp hnodup

/-- Every complexified polynomial `QPolyC k` for `1 ≤ k` is separable. -/
theorem separable_QPolyC {k : ℕ} (hk : 1 ≤ k) : (QPolyC k).Separable :=
  (separable_QPoly hk).map

/-- Roots of `QPoly k` have no duplicates for `1 ≤ k`. -/
theorem nodup_roots_QPoly {k : ℕ} (hk : 1 ≤ k) : (QPoly k).roots.Nodup :=
  Polynomial.nodup_roots (separable_QPoly hk)

/-- `QPoly k` has exactly `k - 1` real roots for `1 ≤ k`. -/
theorem card_roots_QPoly {k : ℕ} (hk : 1 ≤ k) : (QPoly k).roots.card = k - 1 := by
  have hnodup : (QPoly k).roots.toFinset.card = (QPoly k).roots.card :=
    Multiset.toFinset_card_eq_card_iff_nodup.mpr (nodup_roots_QPoly hk)
  rw [← hnodup, ← rootSet_QPoly_eq_range_qRoot hk,
    Finset.card_image_of_injective _ (strictAnti_qRoot k).injective, Finset.card_fin]

/-- Exact characterization of real roots of `QPoly k` for `1 ≤ k`. -/
theorem eval_QPoly_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {r : ℝ} :
    (QPoly k).eval r = 0 ↔ ∃ m : Fin (k - 1), qRoot k m = r := by
  rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots (QPoly_ne_zero hk),
    ← Multiset.mem_toFinset, ← rootSet_QPoly_eq_range_qRoot hk, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

/-- The set $R_k$ of positive real roots of $Q^k$. -/
def posRootsQ (k : ℕ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ (QPoly k).eval r = 0}

/-- Definitional unfolding of `posRootsQ`. -/
theorem posRootsQ_def (k : ℕ) : posRootsQ k = {r : ℝ | 0 < r ∧ (QPoly k).eval r = 0} :=
  rfl

@[simp, grind =]
theorem mem_posRootsQ_iff {k : ℕ} {r : ℝ} : r ∈ posRootsQ k ↔ 0 < r ∧ (QPoly k).eval r = 0 :=
  Iff.rfl

private lemma qRoot_pos_iff (k : ℕ) (m : Fin (k - 1)) : 0 < qRoot k m ↔ 2 * (m.1 + 1) < k := by
  have hmlt := m.isLt
  set θ : ℝ := ((m.1 + 1 : ℝ) * Real.pi) / k
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsin := sin_qRoot_angle_pos k m
  have ha := qRoot_angle_mem_Ioo k m
  rw [qRoot_def, div_pos_iff_of_pos_right hsin]
  have hcos_iff : 0 < Real.cos θ ↔ θ < Real.pi / 2 := by
    constructor
    · intro hcos
      by_contra hge
      rw [not_lt] at hge
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ha.2.le hge
      rw [Real.cos_pi_div_two] at hle
      linarith
    · intro hlt
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1], hlt⟩
  rw [hcos_iff]
  change ((m.1 + 1 : ℝ) * Real.pi) / k < Real.pi / 2 ↔ 2 * (m.1 + 1) < k
  rw [div_lt_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · intro h
    have hR : 2 * (m.1 + 1 : ℝ) < k := by nlinarith [Real.pi_pos]
    exact_mod_cast hR
  · intro h
    have hR : 2 * (m.1 + 1 : ℝ) < k := by exact_mod_cast h
    nlinarith [Real.pi_pos]

/-- For `1 ≤ k`, the positive root set `posRootsQ k` is finite. -/
theorem finite_posRootsQ {k : ℕ} (hk : 1 ≤ k) : (posRootsQ k).Finite := by
  refine ((QPoly k).roots.toFinset.finite_toSet).subset ?_
  intro r hr
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (QPoly_ne_zero hk),
    Polynomial.IsRoot.def]
  exact hr.2

/-- Cardinality of the positive root set `posRootsQ k`: for `1 ≤ k`,
`Nat.card (posRootsQ k) = (k - 1) / 2` (Lemma 4.2, part 3). -/
theorem natCard_posRootsQ {k : ℕ} (hk : 1 ≤ k) : Nat.card (posRootsQ k) = (k - 1) / 2 := by
  have hlt : ∀ m : Fin ((k - 1) / 2), m.1 < k - 1 := fun m ↦ by omega
  let e : Fin ((k - 1) / 2) ≃ posRootsQ k :=
    { toFun := fun m ↦ ⟨qRoot k ⟨m.1, hlt m⟩, by
        rw [mem_posRootsQ_iff]
        have hm : m.1 < (k - 1) / 2 := m.isLt
        have hm2 : 2 * (m.1 + 1) < k := by omega
        refine ⟨(qRoot_pos_iff k ⟨m.1, hlt m⟩).mpr hm2, eval_QPoly_qRoot k ⟨m.1, hlt m⟩⟩⟩
      invFun := fun r ↦
        let m := Classical.choose ((eval_QPoly_eq_zero_iff hk).mp r.2.2)
        have hm : 2 * (m.1 + 1) < k := by
          rw [← qRoot_pos_iff k m, Classical.choose_spec ((eval_QPoly_eq_zero_iff hk).mp r.2.2)]
          exact r.2.1
        ⟨m.1, (Nat.lt_div_iff_mul_lt (by norm_num)).mpr (by omega)⟩
      left_inv := fun m ↦ by
        ext
        dsimp only
        have hm_eq := Classical.choose_spec
          ((eval_QPoly_eq_zero_iff hk).mp (eval_QPoly_qRoot k ⟨m.1, hlt m⟩))
        have hinj := (strictAnti_qRoot k).injective hm_eq
        exact congrArg Fin.val hinj
      right_inv := fun r ↦ by
        ext
        dsimp only
        exact Classical.choose_spec ((eval_QPoly_eq_zero_iff hk).mp r.2.2) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end QPolynomialAndRoots

end Papers.arxiv_2109_06920
