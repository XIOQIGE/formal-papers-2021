module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantConditionII

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lemma 4.5 Counterexamples and Sharp Repaired Condition `(iii)` Limits

Formalization of the counterexamples and sharp repaired statements for Lemma 4.5
(`\label{lemm:condition_iii}`, Section 4.1, lines 950–1052) of Bolten, Donatelli, Ferrari, and
Furci (`arXiv:2101.06434v2`), under standard Lean axioms. See `CirculantTGMLemmas.lean` for the
order-4 counterexample to literal Theorem 4.1 and for Remark 4.4.

## Main declarations

* `exists_counterexample_lemma_condition_iii_scale` (`d = 1`, $|\lambda| = 2 \ne 1$) and
  `exists_counterexample_lemma_condition_iii_nonnormal` (`d = 2`, $|\lambda| = 1$ non-normal
  upper-triangular symbol): compiling counterexamples to the literal limit formula `= c` in
  Lemma 4.5 (`\label{lemm:condition_iii}`, lines 950–1052).
* `tendsto_conditionIII_of_unitary_diagonal` and
  `satisfiesSymbolConditionIII_of_rayleigh_zero`: sharp repaired Lemma 4.5 proving the exact limit
  $c / |\mu_0|^2$ and faithful `SatisfiesSymbolConditionIII` under unitary diagonalizability (when
  `1` is a simple eigenvalue of $\mathbf{s}(\theta_0)$), and the general Rayleigh-squeeze criterion
  for $c = 0$ under continuity of `p` and simplicity of eigenvalue `1` of $\mathbf{s}(\theta_0)$.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Diagonal Extremal Eigenvalue Helpers -/

section DiagonalEigenvalues

private lemma diagonal_conjTranspose_eq {d : ℕ} (v : Fin d → ℂ) :
    (diagonal v)ᴴ = diagonal (star v) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · have hne : i ≠ j := h; simp [hne, hne.symm]

private lemma inv_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, w i ≠ 0) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ))⁻¹ = diagonal fun i ↦ (((w i)⁻¹ : ℝ) : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, one_apply_eq, ← Complex.ofReal_mul, mul_inv_cancel₀ (hw i),
      Complex.ofReal_one]
  · simp [h]

private lemma rclike_re_ofReal (r : ℝ) : RCLike.re (r : ℂ) = r := Complex.ofReal_re r

private lemma isHermitian_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ)).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma re_dotProduct_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℂ) :
    RCLike.re (star x ⬝ᵥ (diagonal (fun i ↦ ((w i : ℝ) : ℂ)) *ᵥ x)) =
      ∑ i : Fin d, w i * ‖x i‖ ^ 2 := by
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : star (x i) * (((w i : ℝ) : ℂ) * x i) = ((w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, mul_comm ((starRingEnd ℂ) (x i)), Complex.mul_conj',
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [heq, rclike_re_ofReal]

private lemma posSemidef_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagonal_ofReal w, fun x ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · rw [re_dotProduct_diagonal_ofReal]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  · exact (isHermitian_diagonal_ofReal w).im_star_dotProduct_mulVec_self x

private lemma posDef_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ)).PosDef := by
  refine (posSemidef_diagonal_ofReal fun i ↦ (hw i).le).posDef_iff_isUnit.mpr ?_
  rw [isUnit_iff_isUnit_det, det_diagonal, Finset.prod_congr rfl fun _ _ ↦ rfl]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Complex.ofReal_ne_zero.mpr (hw i).ne')

private lemma norm_toLp_pi_single {d : ℕ} (i : Fin d) :
    ‖WithLp.toLp 2 (Pi.single i (1 : ℂ) : Fin d → ℂ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma minHermitianEigenvalue_diagonal {d : ℕ} [NeZero d] (w : Fin d → ℝ) :
    minHermitianEigenvalue (diagonal fun i ↦ ((w i : ℝ) : ℂ)) =
      Finset.univ.inf' Finset.univ_nonempty w := by
  have hH := isHermitian_diagonal_ofReal w
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro i _
    have hle := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct hH (Pi.single i 1)
    rw [norm_toLp_pi_single, one_pow, mul_one, re_dotProduct_diagonal_ofReal,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hle
    simpa using hle
  · obtain ⟨v, hv1, -, hv_re⟩ := exists_unit_eigenvector_minHermitianEigenvalue hH
    rw [← hv_re, re_dotProduct_diagonal_ofReal]
    set m := Finset.univ.inf' Finset.univ_nonempty w
    have hv_sum : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv1, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    calc m = ∑ i : Fin d, m * ‖v i‖ ^ 2 := by rw [← Finset.mul_sum, hv_sum, mul_one]
      _ ≤ ∑ i : Fin d, w i * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

private lemma maxHermitianEigenvalue_diagonal {d : ℕ} [NeZero d] (w : Fin d → ℝ) :
    maxHermitianEigenvalue (diagonal fun i ↦ ((w i : ℝ) : ℂ)) =
      Finset.univ.sup' Finset.univ_nonempty w := by
  have hH := isHermitian_diagonal_ofReal w
  apply le_antisymm
  · obtain ⟨v, hv1, -, hv_re⟩ := exists_unit_eigenvector_maxHermitianEigenvalue hH
    rw [← hv_re, re_dotProduct_diagonal_ofReal]
    set M := Finset.univ.sup' Finset.univ_nonempty w
    have hv_sum : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv1, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    calc ∑ i : Fin d, w i * ‖v i‖ ^ 2
        ≤ ∑ i : Fin d, M * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)
      _ = M := by rw [← Finset.mul_sum, hv_sum, mul_one]
  · rw [Finset.sup'_le_iff]; intro i _
    have hle := re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq hH (Pi.single i 1)
    rw [norm_toLp_pi_single, one_pow, mul_one, re_dotProduct_diagonal_ofReal,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hle
    simpa using hle

private lemma inf_fin_two (a b : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty ![a, b] = min a b := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le ![a, b] (Finset.mem_univ (0 : Fin 2)))
      (Finset.inf'_le ![a, b] (Finset.mem_univ (1 : Fin 2)))
  · rw [Finset.le_inf'_iff]; intro i _; fin_cases i
    · exact min_le_left a b
    · exact min_le_right a b

private lemma inf_fin_one (a : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty ![a] = a := by
  refine le_antisymm (Finset.inf'_le ![a] (Finset.mem_univ (0 : Fin 1))) ?_
  rw [Finset.le_inf'_iff]; intro i _; fin_cases i; exact le_rfl

private lemma sup_fin_one (a : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty ![a] = a := by
  refine le_antisymm ?_ (Finset.le_sup' ![a] (Finset.mem_univ (0 : Fin 1)))
  rw [Finset.sup'_le_iff]; intro i _; fin_cases i; exact le_rfl

private lemma isTrigPolySymbol_exp_mode {d : ℕ} (k : ℤ) (M : Matrix (Fin d) (Fin d) ℂ) :
    IsTrigPolySymbol (fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • M) :=
  (isTrigPolySymbol_iff _).mpr ⟨{k}, fun _ ↦ M, fun θ ↦ by simp⟩

private lemma norm_sq_one_add_exp (φ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 2 + 2 * Real.cos φ := by
  rw [← Complex.normSq_eq_norm_sq, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
  linarith [Real.sin_sq_add_cos_sq φ]

private lemma one_add_exp_add_pi (φ : ℝ) :
    (1 : ℂ) + Complex.exp (Complex.I * ((φ + Real.pi : ℝ) : ℂ)) =
      (1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [show Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
      Complex.I * (φ : ℂ) + ↑Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma norm_sq_one_sub_exp (φ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 2 - 2 * Real.cos φ := by
  have h := norm_sq_one_add_exp (φ + Real.pi)
  rw [one_add_exp_add_pi, Real.cos_add_pi] at h
  linarith

end DiagonalEigenvalues

/-! ### 2. Lemma 4.5 (`\label{lemm:condition_iii}`) Counterexamples and Repaired Limits -/

section LemmaFourFive

/-- **Scalar (`d = 1`) scaling counterexample to Lemma 4.5 (`\label{lemm:condition_iii}`,
lines 950–961)**: for the 1D Laplacian symbol $f(\theta) = 2 - 2\cos\theta$ and linear
interpolation symbol $p(\theta) = 1 + e^{i\theta}$ at $\theta_0 = 0, q_0 = [1]$, all hypotheses of
Lemma 4.3 and Lemma 4.5 hold with $\lambda^{(1)} = \lambda^{(2)} = 2$ and hypothesis-2 limit
$c = 1$, yet $(1 - \lambda_1(\mathbf{s}(\theta))) / \lambda_1(\mathbf{f}(\theta)) \to 1 / 4 =
c / |\lambda|^2 \ne c$. -/
theorem exists_counterexample_lemma_condition_iii_scale :
    ∃ (f p : ℝ → Matrix (Fin 1) (Fin 1) ℂ) (q₀ : Fin 1 → ℂ) (μ : ℂ) (c : ℝ),
      IsTrigPolySymbol f ∧ IsTrigPolySymbol p ∧
      SatisfiesSingleZeroSymbol f 0 q₀ ∧ SatisfiesSymbolConditionI p ∧
      μ ≠ 0 ∧ p 0 *ᵥ q₀ = μ • q₀ ∧ (p 0)ᴴ *ᵥ q₀ = μ • q₀ ∧ p Real.pi *ᵥ q₀ = 0 ∧
      c = 1 ∧
      Tendsto (fun θ ↦ ‖p (θ + Real.pi) 0 0‖ ^ 2 / minHermitianEigenvalue (f θ))
        (𝓝[≠] 0) (𝓝 c) ∧
      Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
        minHermitianEigenvalue (f θ)) (𝓝[≠] 0) (𝓝 (c / ‖μ‖ ^ 2)) ∧
      ¬ Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
        minHermitianEigenvalue (f θ)) (𝓝[≠] 0) (𝓝 c) := by
  let q₀ : Fin 1 → ℂ := ![1]
  let f : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun θ ↦ diagonal fun i ↦ ((![2 - 2 * Real.cos θ] i : ℝ) : ℂ)
  let p : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun θ ↦
    diagonal ![1 + Complex.exp (Complex.I * (θ : ℂ))]
  have he1 : IsTrigPolySymbol (fun θ : ℝ ↦ diagonal ![Complex.exp (Complex.I * (θ : ℂ))]) := by
    convert isTrigPolySymbol_exp_mode 1 (diagonal ![(1 : ℂ)]) using 1
    ext θ i j; fin_cases i; fin_cases j; simp
  have he_neg1 : IsTrigPolySymbol (fun θ : ℝ ↦
      diagonal ![Complex.exp (-Complex.I * (θ : ℂ))]) := by
    convert isTrigPolySymbol_exp_mode (-1) (diagonal ![(1 : ℂ)]) using 1
    ext θ i j; fin_cases i; fin_cases j; simp
  have hf_trig : IsTrigPolySymbol f := by
    convert (IsTrigPolySymbol.const (diagonal ![(2 : ℂ)])).sub (he1.add he_neg1) using 1
    ext θ i j; fin_cases i; fin_cases j
    simp only [f, diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero, Matrix.sub_apply,
      Matrix.add_apply]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring, Complex.two_cos]
  have hp_trig : IsTrigPolySymbol p := by
    convert (IsTrigPolySymbol.const (diagonal ![(1 : ℂ)])).add he1 using 1
    ext θ i j; fin_cases i; fin_cases j; simp [p]
  have hq0_norm : ‖WithLp.toLp 2 q₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [q₀]
  have hf_single : SatisfiesSingleZeroSymbol f 0 q₀ := by
    rw [satisfiesSingleZeroSymbol_iff]
    refine ⟨hf_trig.periodic, hf_trig.continuous, ?_, hq0_norm, ?_, ?_, ?_⟩
    · intro θ
      exact posSemidef_diagonal_ofReal fun i ↦ by
        fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]
        linarith [Real.cos_le_one θ]
    · ext i; fin_cases i; simp [f, q₀]
    · intro v _; refine ⟨v 0, ?_⟩; ext i; fin_cases i; simp [q₀]
    · intro θ hne
      refine posDef_diagonal_ofReal fun i ↦ ?_
      fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have hcos_ne : Real.cos θ ≠ 1 := fun hc ↦ by
        obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc
        exact hne m (by linarith)
      linarith [lt_of_le_of_ne (Real.cos_le_one θ) hcos_ne]
  have hGram_eq : ∀ θ : ℝ, symbolGram p θ = diagonal (fun i ↦ ((![4] i : ℝ) : ℂ)) := fun θ ↦ by
    have hconj_mul : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    ext i j; fin_cases i; fin_cases j
    simp only [symbolGram_def, p, diagonal_conjTranspose_eq, diagonal_mul_diagonal,
      Matrix.add_apply, diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero, Pi.star_apply]
    rw [one_add_exp_add_pi, hconj_mul, hconj_mul, norm_sq_one_add_exp, norm_sq_one_sub_exp]
    push_cast; ring
  have hp_condI : SatisfiesSymbolConditionI p :=
    (satisfiesSymbolConditionI_iff p).mpr fun θ ↦ by
      rw [hGram_eq θ]; exact posDef_diagonal_ofReal fun i ↦ by fin_cases i; simp
  have hp_proj_eq : ∀ θ : ℝ, symbolProjector p θ =
      diagonal (fun i ↦ ((![(2 + 2 * Real.cos θ) / 4] i : ℝ) : ℂ)) := fun θ ↦ by
    have hmul_conj : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h4_ne : ∀ i : Fin 1, (![4] i : ℝ) ≠ 0 := fun i ↦ by fin_cases i; norm_num
    rw [symbolProjector_def, hGram_eq θ, inv_diagonal_ofReal h4_ne]
    ext i j; fin_cases i; fin_cases j
    simp only [p, diagonal_conjTranspose_eq, diagonal_mul_diagonal, diagonal_apply_eq, Fin.zero_eta,
      Matrix.cons_val_zero, Pi.star_apply]
    rw [show ∀ a b : ℂ, a * b * star a = (a * star a) * b by intros; ring,
      hmul_conj, norm_sq_one_add_exp]
    push_cast; ring
  have hf_min_eq : ∀ θ : ℝ, minHermitianEigenvalue (f θ) = 2 - 2 * Real.cos θ := fun θ ↦ by
    rw [minHermitianEigenvalue_diagonal, inf_fin_one]
  have hs_max_eq : ∀ θ : ℝ,
      maxHermitianEigenvalue (symbolProjector p θ) = (2 + 2 * Real.cos θ) / 4 := fun θ ↦ by
    rw [hp_proj_eq θ, maxHermitianEigenvalue_diagonal, sup_fin_one]
  have hΔ_pos_near : ∀ θ : ℝ, |θ| < Real.pi → θ ≠ 0 → 0 < 2 - 2 * Real.cos θ :=
    fun θ hlt hne ↦ by
      have hne1 : Real.cos θ ≠ 1 := fun hc ↦ by
        obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc
        have hm0 : m = 0 := by
          by_contra hm_ne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          have h2 : 2 * Real.pi ≤ |θ| := by
            rw [← hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        rw [hm0] at hm; push_cast at hm; apply hne; linarith
      linarith [lt_of_le_of_ne (Real.cos_le_one θ) hne1]
  have htend_hyp2 : Tendsto (fun θ ↦ ‖p (θ + Real.pi) 0 0‖ ^ 2 / minHermitianEigenvalue (f θ))
      (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨Real.pi, Real.pi_pos, fun θ hdist hne ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    have hpos := hΔ_pos_near θ hdist hne
    have hp00 : ‖p (θ + Real.pi) 0 0‖ ^ 2 = 2 - 2 * Real.cos θ := by
      simp only [p, diagonal_apply_eq, Matrix.cons_val_zero]
      rw [one_add_exp_add_pi, norm_sq_one_sub_exp]
    rw [hp00, hf_min_eq θ]
    exact (div_self hpos.ne').symm
  have htend_quarter : Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
      minHermitianEigenvalue (f θ)) (𝓝[≠] 0) (𝓝 ((1 : ℝ) / ‖(2 : ℂ)‖ ^ 2)) := by
    have hnorm2 : (1 : ℝ) / ‖(2 : ℂ)‖ ^ 2 = 1 / 4 := by
      rw [RCLike.norm_ofNat]; norm_num
    rw [hnorm2]
    refine tendsto_const_nhds.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨Real.pi, Real.pi_pos, fun θ hdist hne ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    have hpos := hΔ_pos_near θ hdist hne
    have h1_sub : 1 - (2 + 2 * Real.cos θ) / 4 = (2 - 2 * Real.cos θ) / 4 := by ring
    rw [hs_max_eq θ, hf_min_eq θ, h1_sub, div_right_comm, div_self hpos.ne']
  refine ⟨f, p, q₀, 2, 1, hf_trig, hp_trig, hf_single, hp_condI, two_ne_zero, ?_, ?_, ?_, rfl,
    htend_hyp2, htend_quarter, ?_⟩
  · ext i; fin_cases i; simp [p, q₀, mulVec_diagonal]; ring
  · ext i; fin_cases i; simp [p, q₀, mulVec_diagonal]; ring
  · ext i; fin_cases i
    simp only [p, q₀, mulVec_diagonal, Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply, mul_one]
    rw [show Complex.I * ↑Real.pi = ↑Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]; ring
  · intro htend_one
    have heq := tendsto_nhds_unique htend_quarter htend_one
    rw [RCLike.norm_ofNat] at heq; norm_num at heq

private lemma star_dotProduct_self_eq_one {d : ℕ} {x : Fin d → ℂ}
    (hx : ‖WithLp.toLp 2 x‖ = 1) : star x ⬝ᵥ x = 1 := by
  have hre : RCLike.re (star x ⬝ᵥ x) = 1 := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) x
    rw [hermitianNormSq_def, one_mulVec, hx, one_pow] at h1
    exact h1
  have him := (isHermitian_one (n := Fin d) (α := ℂ)).im_star_dotProduct_mulVec_self x
  rw [one_mulVec] at him
  exact Complex.ext hre (by simpa using him)

private lemma eq_maxHermitianEigenvalue_of_two_mul_gt_trace
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) {w : Fin 2 → ℂ} {μ : ℝ}
    (hw : ‖WithLp.toLp 2 w‖ = 1) (heig : A *ᵥ w = (μ : ℂ) • w)
    (htrace : RCLike.re A.trace < 2 * μ) :
    μ = maxHermitianEigenvalue A := by
  set lmax : ℝ := maxHermitianEigenvalue A
  have hle : μ ≤ lmax := eigenvalue_le_maxHermitianEigenvalue_of_mulVec hA hw heig
  by_contra hne
  have hlt : μ < lmax := lt_of_le_of_ne hle hne
  obtain ⟨v, hv1, hveig, -⟩ := exists_unit_eigenvector_maxHermitianEigenvalue hA
  have hw_self : star w ⬝ᵥ w = 1 := star_dotProduct_self_eq_one hw
  have hv_self : star v ⬝ᵥ v = 1 := star_dotProduct_self_eq_one hv1
  have horth : star w ⬝ᵥ v = 0 := by
    have h1 : star (A *ᵥ w) ⬝ᵥ v = star w ⬝ᵥ (A *ᵥ v) := by
      rw [star_mulVec, ← dotProduct_mulVec, hA.eq]
    rw [heig, hveig, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    simp only [Complex.star_def, Complex.conj_ofReal] at h1
    have hdiff : ((μ - lmax : ℝ) : ℂ) * (star w ⬝ᵥ v) = 0 := by
      push_cast; linear_combination h1
    exact (mul_eq_zero.mp hdiff).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt.ne))
  have horth' : star v ⬝ᵥ w = 0 := by
    have hcomm : star v ⬝ᵥ w = star (star w ⬝ᵥ v) := by simp [dotProduct, mul_comm]
    rw [hcomm, horth, star_zero]
  let U : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if j = 0 then w i else v i
  have hU_hmul : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [U, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using hw_self
    · simpa [U, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using horth
    · simpa [U, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using horth'
    · simpa [U, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] using hv_self
  have hU_mul : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_hmul
  have hAU0 : ∀ k : Fin 2, (A * U) k 0 = (μ : ℂ) * w k := fun k ↦ by
    have h := congrFun heig k
    simpa [U, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using h
  have hAU1 : ∀ k : Fin 2, (A * U) k 1 = (lmax : ℂ) * v k := fun k ↦ by
    have h := congrFun hveig k
    simpa [U, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using h
  have htr : A.trace = (μ : ℂ) + (lmax : ℂ) := by
    have hsim : A.trace = (Uᴴ * (A * U)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
    rw [hsim, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, hAU0, hAU1, U, of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    have h0 : star (w 0) * ((μ : ℂ) * w 0) + star (w 1) * ((μ : ℂ) * w 1) = (μ : ℂ) := by
      have hw' : star (w 0) * w 0 + star (w 1) * w 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hw_self
      linear_combination (μ : ℂ) * hw'
    have h1 : star (v 0) * ((lmax : ℂ) * v 0) + star (v 1) * ((lmax : ℂ) * v 1) =
        (lmax : ℂ) := by
      have hv' : star (v 0) * v 0 + star (v 1) * v 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hv_self
      linear_combination (lmax : ℂ) * hv'
    rw [h0, h1]
  have hre_tr : RCLike.re A.trace = μ + lmax := by
    rw [htr, map_add, rclike_re_ofReal, rclike_re_ofReal]
  linarith

/-- **Non-normal `d = 2` counterexample to Lemma 4.5 (`\label{lemm:condition_iii}`) even with unit
eigenvalue $|\lambda| = 1$**: for
$p(\theta) = \begin{bmatrix} (1 + e^{i\theta}) / 2 & 1 - e^{i\theta} \\ 0 & 1 \end{bmatrix}$ and
$f(\theta) = \mathrm{diag}(2 - 2\cos\theta, 1)$ at $\theta_0 = 0, q_0 = [1, 0]^T$, Lemma 4.3 holds
with $\lambda^{(1)} = \lambda^{(2)} = 1$ ($|\lambda| = 1$), `1` is a simple eigenvalue of
$\mathbf{s}(0) = \mathrm{diag}(1, 1 / 6)$ with eigenspace $\mathbb{C} q_0$, and $q_0$ is an exact
eigenvector of $p(\theta + \pi)$ with eigenvalue $(1 - e^{i\theta}) / 2$, so
$|\lambda_1(p(\theta + \pi))|^2 / \lambda_{\min}(f(\theta)) \to c = 1 / 4$, yet
$(1 - \lambda_{\max}(\mathbf{s}(\theta))) / \lambda_{\min}(f(\theta)) \le 1 / 12$ near $0$, so
neither the maximal eigenvalue branch nor any $q_0$-converging unit eigenbranch $(w, \mu)$ of
$\mathbf{s}(\theta)$ converges to $c = c / |\lambda|^2 = 1 / 4$. -/
theorem exists_counterexample_lemma_condition_iii_nonnormal :
    ∃ (f p : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (q₀ : Fin 2 → ℂ) (c : ℝ),
      IsTrigPolySymbol f ∧ IsTrigPolySymbol p ∧
      SatisfiesSingleZeroSymbol f 0 q₀ ∧ SatisfiesSymbolConditionI p ∧
      p 0 *ᵥ q₀ = (1 : ℂ) • q₀ ∧ (p 0)ᴴ *ᵥ q₀ = (1 : ℂ) • q₀ ∧ p Real.pi *ᵥ q₀ = 0 ∧
      (∀ θ : ℝ, p (θ + Real.pi) *ᵥ q₀ = (p (θ + Real.pi) 0 0) • q₀) ∧
      (∀ v : Fin 2 → ℂ, symbolProjector p 0 *ᵥ v = v → ∃ a : ℂ, v = a • q₀) ∧
      c = 1 / 4 ∧
      Tendsto (fun θ ↦ ‖p (θ + Real.pi) 0 0‖ ^ 2 / minHermitianEigenvalue (f θ))
        (𝓝[≠] 0) (𝓝 c) ∧
      ¬ Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
        minHermitianEigenvalue (f θ)) (𝓝[≠] 0) (𝓝 c) ∧
      (∀ (w : ℝ → Fin 2 → ℂ) (μ : ℝ → ℝ),
        (∀ᶠ θ in 𝓝 0,
          ‖WithLp.toLp 2 (w θ)‖ = 1 ∧ symbolProjector p θ *ᵥ w θ = (μ θ : ℂ) • w θ) →
        Tendsto w (𝓝 0) (𝓝 q₀) →
        ¬ Tendsto (fun θ ↦ (1 - μ θ) / minHermitianEigenvalue (f θ)) (𝓝[≠] 0) (𝓝 c)) := by
  let q₀ : Fin 2 → ℂ := ![1, 0]
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦
    diagonal fun i ↦ ((![2 - 2 * Real.cos θ, 1] i : ℝ) : ℂ)
  let p : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦
    of ![![(1 + Complex.exp (Complex.I * (θ : ℂ))) / 2,
        1 - Complex.exp (Complex.I * (θ : ℂ))],
      ![0, 1]]
  have hf_trig : IsTrigPolySymbol f := by
    have he1 : IsTrigPolySymbol (fun θ : ℝ ↦
        diagonal ![Complex.exp (Complex.I * (θ : ℂ)), 0]) := by
      convert isTrigPolySymbol_exp_mode 1 (diagonal ![(1 : ℂ), 0]) using 1
      ext θ i j; fin_cases i <;> fin_cases j <;> simp
    have he_neg1 : IsTrigPolySymbol (fun θ : ℝ ↦
        diagonal ![Complex.exp (-Complex.I * (θ : ℂ)), 0]) := by
      convert isTrigPolySymbol_exp_mode (-1) (diagonal ![(1 : ℂ), 0]) using 1
      ext θ i j; fin_cases i <;> fin_cases j <;> simp
    convert (IsTrigPolySymbol.const (diagonal ![(2 : ℂ), 1])).sub (he1.add he_neg1) using 1
    ext θ i j; fin_cases i <;> fin_cases j
    · simp only [f, diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero, Matrix.sub_apply,
        Matrix.add_apply]
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring, Complex.two_cos]
    · simp [f]
    · simp [f]
    · simp [f]
  have hp_trig : IsTrigPolySymbol p := by
    let C₀ : Matrix (Fin 2) (Fin 2) ℂ := of ![![1 / 2, 1], ![0, 1]]
    let C₁ : Matrix (Fin 2) (Fin 2) ℂ := of ![![1 / 2, -1], ![0, 0]]
    convert (IsTrigPolySymbol.const C₀).add (isTrigPolySymbol_exp_mode 1 C₁) using 1
    ext θ i j
    fin_cases i <;> fin_cases j <;>
      simp [p, C₀, C₁] <;> ring
  have hq0_norm : ‖WithLp.toLp 2 q₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [q₀]
  have hf_single : SatisfiesSingleZeroSymbol f 0 q₀ := by
    rw [satisfiesSingleZeroSymbol_iff]
    refine ⟨hf_trig.periodic, hf_trig.continuous, ?_, hq0_norm, ?_, ?_, ?_⟩
    · intro θ
      exact posSemidef_diagonal_ofReal fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [Real.cos_le_one θ]
        · simp
    · ext i; fin_cases i <;> simp [f, q₀, mulVec_diagonal]
    · intro v hv
      have hv1 : v 1 = 0 := by have h := congrFun hv 1; simpa [f, mulVec_diagonal] using h
      refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [q₀, hv1]
    · intro θ hne
      refine posDef_diagonal_ofReal fun i ↦ ?_
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        have hcos_ne : Real.cos θ ≠ 1 := fun hc ↦ by
          obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc
          exact hne m (by linarith)
        linarith [lt_of_le_of_ne (Real.cos_le_one θ) hcos_ne]
      · simp
  -- Exact constant Gram matrix `symbolGram p θ = diagonal ![1, 6]` for ALL `θ ∈ ℝ`!
  have hGram_eq : ∀ θ : ℝ,
      symbolGram p θ = diagonal (fun i ↦ ((![1, 6] i : ℝ) : ℂ)) := fun θ ↦ by
    set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_def : Complex.exp (Complex.I * (θ : ℂ)) = z := rfl
    have hz_pi : Complex.exp (Complex.I * ((θ : ℂ) + ↑Real.pi)) = -z := by
      dsimp only [z]
      rw [mul_add, Complex.exp_add,
        show Complex.I * ↑Real.pi = ↑Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
      ring
    have hz_unit : (starRingEnd ℂ) z * z = 1 := by
      rw [mul_comm, Complex.mul_conj']
      have hn : ‖z‖ = 1 := by
        dsimp only [z]
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I θ
      rw [hn]; norm_num
    rw [symbolGram_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p, hz_pi, hz_def, map_ofNat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 2 : ℂ) * hz_unit
    · linear_combination (-1 : ℂ) * hz_unit
    · linear_combination (-1 : ℂ) * hz_unit
    · linear_combination (2 : ℂ) * hz_unit
  have hp_condI : SatisfiesSymbolConditionI p :=
    (satisfiesSymbolConditionI_iff p).mpr fun θ ↦ by
      rw [hGram_eq θ]
      exact posDef_diagonal_ofReal fun i ↦ by fin_cases i <;> simp
  have hp0_eq_one : p 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p]
  have hs0 : symbolProjector p 0 = diagonal ![(1 : ℂ), (1 / 6 : ℂ)] := by
    have h16_ne : ∀ i : Fin 2, (![1, 6] i : ℝ) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
    rw [symbolProjector_def, hp0_eq_one, hGram_eq 0, inv_diagonal_ofReal h16_ne,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsimple : ∀ v : Fin 2 → ℂ, symbolProjector p 0 *ᵥ v = v → ∃ a : ℂ, v = a • q₀ := by
    intro v hv
    have hv1 : v 1 = 0 := by
      have h1 := congrFun hv 1
      rw [hs0, mulVec_diagonal] at h1
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hdiff : ((5 / 6 : ℂ)) * v 1 = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [q₀, hv1]
  have hf_min_near : ∀ θ : ℝ, |θ| < Real.pi / 3 → minHermitianEigenvalue (f θ) =
      2 - 2 * Real.cos θ := fun θ hlt ↦ by
    have hcos_gt : (1 / 2 : ℝ) < Real.cos θ := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
    rw [minHermitianEigenvalue_diagonal, inf_fin_two]
    exact min_eq_left (by linarith)
  have hΔ_pos_near : ∀ θ : ℝ, |θ| < Real.pi / 3 → θ ≠ 0 → 0 < 2 - 2 * Real.cos θ :=
    fun θ hlt hne ↦ by
      have hne1 : Real.cos θ ≠ 1 := fun hc ↦ by
        obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc
        have hm0 : m = 0 := by
          by_contra hm_ne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          have h2 : 2 * Real.pi ≤ |θ| := by
            rw [← hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        rw [hm0] at hm; simp only [Int.cast_zero, zero_mul] at hm; apply hne; linarith
      linarith [lt_of_le_of_ne (Real.cos_le_one θ) hne1]
  have htend_hyp2 : Tendsto (fun θ ↦ ‖p (θ + Real.pi) 0 0‖ ^ 2 / minHermitianEigenvalue (f θ))
      (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨Real.pi / 3, by positivity, fun θ hdist hne ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    have hpos := hΔ_pos_near θ hdist hne
    rw [hf_min_near θ hdist]
    have hp00 : ‖p (θ + Real.pi) 0 0‖ ^ 2 = (2 - 2 * Real.cos θ) / 4 := by
      simp only [p, of_apply, Fin.isValue, Matrix.cons_val_zero]
      rw [one_add_exp_add_pi, norm_div, RCLike.norm_ofNat, div_pow, norm_sq_one_sub_exp]
      ring
    rw [hp00, div_right_comm, div_self hpos.ne']
  -- Compute `(symbolProjector p θ) 0 0 = 1 - (2 - 2 * cos θ) / 12`!
  have hs00_re : ∀ θ : ℝ, RCLike.re (star q₀ ⬝ᵥ (symbolProjector p θ *ᵥ q₀)) =
      1 - (2 - 2 * Real.cos θ) / 12 := fun θ ↦ by
    have hmul_conj : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hq_entry : star q₀ ⬝ᵥ (symbolProjector p θ *ᵥ q₀) = symbolProjector p θ 0 0 := by
      simp [q₀, mulVec, dotProduct]
    have h16_ne : ∀ i : Fin 2, (![1, 6] i : ℝ) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
    rw [hq_entry, symbolProjector_def, hGram_eq θ, inv_diagonal_ofReal h16_ne]
    let u := (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))
    let v := (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))
    have hu_eq : (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)) = u := rfl
    have hv_eq : (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) = v := rfl
    have hu : u * star u = ((2 + 2 * Real.cos θ : ℝ) : ℂ) := by
      rw [hmul_conj, norm_sq_one_add_exp]
    have hv : v * star v = ((2 - 2 * Real.cos θ : ℝ) : ℂ) := by
      rw [hmul_conj, norm_sq_one_sub_exp]
    have h00 : (p θ * diagonal (fun i ↦ (((![1, 6] i)⁻¹ : ℝ) : ℂ)) * (p θ)ᴴ) 0 0 =
        (((1 - (2 - 2 * Real.cos θ) / 12) : ℝ) : ℂ) := by
      simp only [p, of_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, diagonal_apply_eq,
        diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        mul_zero, add_zero, zero_add, hu_eq, hv_eq]
      calc u / 2 * ((1⁻¹ : ℝ) : ℂ) * star (u / 2) + v * ((6⁻¹ : ℝ) : ℂ) * star v
          = (u * star u) / 4 + (v * star v) / 6 := by
              simp only [Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_ofNat, star_div₀,
                star_ofNat]
              ring
        _ = ((2 + 2 * Real.cos θ : ℝ) : ℂ) / 4 + ((2 - 2 * Real.cos θ : ℝ) : ℂ) / 6 := by
            rw [hu, hv]
        _ = (((1 - (2 - 2 * Real.cos θ) / 12) : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
              Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
            ring
    rw [h00, rclike_re_ofReal]
  have hnot_max : ¬ Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
      minHermitianEigenvalue (f θ)) (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) := by
    intro htend_quarter
    have hball := htend_quarter.eventually
      (Metric.ball_mem_nhds (1 / 4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 12))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    rcases hball with ⟨δ, hδ_pos, hδ⟩
    let θ₁ : ℝ := min (δ / 2) (Real.pi / 6)
    have hθ₁_pos : 0 < θ₁ := lt_min (by positivity) (by positivity)
    have hθ₁_lt_δ : dist θ₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ₁_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hθ₁_lt_pi3 : |θ₁| < Real.pi / 3 := by
      rw [abs_of_pos hθ₁_pos]
      exact (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hmem := hδ hθ₁_lt_δ hθ₁_pos.ne'
    rw [Real.dist_eq] at hmem
    have hgt : (1 / 6 : ℝ) < (1 - maxHermitianEigenvalue (symbolProjector p θ₁)) /
        minHermitianEigenvalue (f θ₁) := by
      have := (abs_lt.mp hmem).1; linarith
    have hray := re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq
      (isHermitian_symbolProjector p θ₁) q₀
    rw [hq0_norm, one_pow, mul_one, hs00_re θ₁] at hray
    have h1_le : 1 - maxHermitianEigenvalue (symbolProjector p θ₁) ≤
        (2 - 2 * Real.cos θ₁) / 12 := by linarith
    have hpos := hΔ_pos_near θ₁ hθ₁_lt_pi3 hθ₁_pos.ne'
    have hle_12 : (1 - maxHermitianEigenvalue (symbolProjector p θ₁)) /
        minHermitianEigenvalue (f θ₁) ≤ 1 / 12 := by
      rw [hf_min_near θ₁ hθ₁_lt_pi3, div_le_iff₀ hpos]
      linarith
    linarith
  have hnot_branch : ∀ (w : ℝ → Fin 2 → ℂ) (μ : ℝ → ℝ),
      (∀ᶠ θ in 𝓝 0,
        ‖WithLp.toLp 2 (w θ)‖ = 1 ∧ symbolProjector p θ *ᵥ w θ = (μ θ : ℂ) • w θ) →
      Tendsto w (𝓝 0) (𝓝 q₀) →
      ¬ Tendsto (fun θ ↦ (1 - μ θ) / minHermitianEigenvalue (f θ)) (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) := by
    intro w μ hw_ev hw_lim htend_μ
    have hs_cont : Continuous (symbolProjector p) :=
      continuous_symbolProjector hp_trig.continuous hp_condI
    have hray_tend : Tendsto (fun θ ↦ RCLike.re (star (w θ) ⬝ᵥ (symbolProjector p θ *ᵥ w θ)))
        (𝓝 0) (𝓝 1) := by
      have h0 : RCLike.re (star q₀ ⬝ᵥ (symbolProjector p 0 *ᵥ q₀)) = 1 := by
        rw [hs00_re 0, Real.cos_zero]; norm_num
      rw [← h0]
      have hcomp : Tendsto (fun θ ↦ star (w θ) ⬝ᵥ (symbolProjector p θ *ᵥ w θ))
          (𝓝 0) (𝓝 (star q₀ ⬝ᵥ (symbolProjector p 0 *ᵥ q₀))) := by
        have hw_c : ∀ i : Fin 2, Tendsto (fun θ ↦ w θ i) (𝓝 0) (𝓝 (q₀ i)) :=
          fun i ↦ (tendsto_pi_nhds.mp hw_lim) i
        have hs_c : ∀ i j : Fin 2,
            Tendsto (fun θ ↦ symbolProjector p θ i j) (𝓝 0) (𝓝 (symbolProjector p 0 i j)) :=
          fun i j ↦ ((continuous_apply j).comp ((continuous_apply i).comp hs_cont)).tendsto 0
        have hterm : ∀ i : Fin 2, Tendsto (fun θ ↦ star (w θ i) *
            (symbolProjector p θ i 0 * w θ 0 + symbolProjector p θ i 1 * w θ 1))
            (𝓝 0) (𝓝 (star (q₀ i) *
              (symbolProjector p 0 i 0 * q₀ 0 + symbolProjector p 0 i 1 * q₀ 1))) := fun i ↦
          ((continuous_star.tendsto (q₀ i)).comp (hw_c i)).mul
            (((hs_c i 0).mul (hw_c 0)).add ((hs_c i 1).mul (hw_c 1)))
        simpa only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_two] using
          (hterm 0).add (hterm 1)
      exact (Complex.continuous_re.tendsto _).comp hcomp
    have hμ_tend : Tendsto μ (𝓝 0) (𝓝 1) := by
      refine hray_tend.congr' ?_
      filter_upwards [hw_ev] with θ ⟨hw1, heig⟩
      rw [heig, dotProduct_smul, star_dotProduct_self_eq_one hw1, smul_eq_mul, mul_one,
        rclike_re_ofReal]
    have hμ_gt : ∀ᶠ θ in 𝓝 0, (3 / 4 : ℝ) < μ θ :=
      hμ_tend.eventually (lt_mem_nhds (by norm_num))
    have htr_cont : Continuous (fun θ ↦ RCLike.re (symbolProjector p θ).trace) := by
      have htr_eq : (fun θ ↦ (symbolProjector p θ).trace) =
          fun θ ↦ symbolProjector p θ 0 0 + symbolProjector p θ 1 1 :=
        funext fun θ ↦ by simp [Matrix.trace, Fin.sum_univ_two]
      refine Complex.continuous_re.comp ?_
      rw [htr_eq]
      exact ((continuous_apply 0).comp ((continuous_apply 0).comp hs_cont)).add
        ((continuous_apply 1).comp ((continuous_apply 1).comp hs_cont))
    have htr0 : RCLike.re (symbolProjector p 0).trace < 3 / 2 := by
      rw [hs0, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
      simp only [diagonal_apply_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add]
      change (1 : ℂ).re + (1 / 6 : ℂ).re < 3 / 2
      norm_num
    have htr_lt : ∀ᶠ θ in 𝓝 0, RCLike.re (symbolProjector p θ).trace < 3 / 2 :=
      htr_cont.continuousAt.eventually (gt_mem_nhds htr0)
    have hμ_eq_max : ∀ᶠ θ in 𝓝 0, μ θ = maxHermitianEigenvalue (symbolProjector p θ) := by
      filter_upwards [hw_ev, hμ_gt, htr_lt] with θ ⟨hw1, heig⟩ hgt hlt
      exact eq_maxHermitianEigenvalue_of_two_mul_gt_trace
        (isHermitian_symbolProjector p θ) hw1 heig (by linarith)
    exact hnot_max (htend_μ.congr' (by
      filter_upwards [hμ_eq_max.filter_mono nhdsWithin_le_nhds] with θ hθ
      rw [hθ]))
  refine ⟨f, p, q₀, 1 / 4, hf_trig, hp_trig, hf_single, hp_condI, ?_, ?_, ?_, ?_, hsimple, rfl,
    htend_hyp2, hnot_max, hnot_branch⟩
  · ext i; fin_cases i <;> simp [p, q₀, mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [p, q₀, mulVec, dotProduct]
  · ext i; fin_cases i
    · simp only [p, of_apply, q₀, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        add_zero, Pi.zero_apply]
      rw [show Complex.I * ↑Real.pi = ↑Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]; ring
    · simp [p, q₀, mulVec, dotProduct]
  · intro θ; ext i; fin_cases i <;> simp [p, q₀, mulVec, dotProduct]

private lemma maxHermitianEigenvalue_unitary_diagonal {d : ℕ} [NeZero d]
    {U : Matrix (Fin d) (Fin d) ℂ} (hU_mul : U * Uᴴ = 1) (hU_hmul : Uᴴ * U = 1) (w : Fin d → ℝ) :
    maxHermitianEigenvalue (U * diagonal (fun j ↦ ((w j : ℝ) : ℂ)) * Uᴴ) =
      Finset.univ.sup' Finset.univ_nonempty w := by
  set D := diagonal fun j ↦ ((w j : ℝ) : ℂ)
  have hDH : D.IsHermitian := isHermitian_diagonal_ofReal w
  have hAH : (U * D * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDH.eq,
      Matrix.mul_assoc]
  rw [← maxHermitianEigenvalue_diagonal w]
  apply le_antisymm
  · obtain ⟨v, hv1, -, hv_re⟩ := exists_unit_eigenvector_maxHermitianEigenvalue hAH
    have hnorm : ‖WithLp.toLp 2 (Uᴴ *ᵥ v)‖ ^ 2 = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (Uᴴ *ᵥ v)
      have h2 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) v
      rw [hermitianNormSq_def, one_mulVec, star_mulVec, conjTranspose_conjTranspose,
        ← dotProduct_mulVec, mulVec_mulVec, hU_mul, one_mulVec] at h1
      rw [hermitianNormSq_def, one_mulVec, hv1, one_pow] at h2
      rw [← h1, h2]
    have hle := re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq hDH (Uᴴ *ᵥ v)
    have hq : star (Uᴴ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) = star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v) := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec, Matrix.mul_assoc]
    rwa [hq, hv_re, hnorm, mul_one] at hle
  · obtain ⟨v, hv1, -, hv_re⟩ := exists_unit_eigenvector_maxHermitianEigenvalue hDH
    have hnorm : ‖WithLp.toLp 2 (U *ᵥ v)‖ ^ 2 = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (U *ᵥ v)
      have h2 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) v
      rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        hU_hmul, one_mulVec] at h1
      rw [hermitianNormSq_def, one_mulVec, hv1, one_pow] at h2
      rw [← h1, h2]
    have hle := re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq hAH (U *ᵥ v)
    have hq : star (U *ᵥ v) ⬝ᵥ ((U * D * Uᴴ) *ᵥ (U *ᵥ v)) = star v ⬝ᵥ (D *ᵥ v) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        show Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) by simp only [Matrix.mul_assoc],
        hU_hmul, Matrix.one_mul, Matrix.mul_one]
    rwa [hq, hv_re, hnorm, mul_one] at hle

/-- **Repaired Lemma 4.5A (`tendsto_conditionIII_of_unitary_diagonal`,
`\label{lemm:condition_iii}`)**:
for a unitarily diagonalizable symbol `p θ = U * diagonal (lam θ) * Uᴴ` (`U * Uᴴ = 1`, `Uᴴ * U = 1`,
`Continuous lam`) satisfying Condition `(i)`, where column `i₀` of `U` equals `q₀`,
`lam θ₀ i₀ = μ₀ ≠ 0`, `lam (θ₀ + π) i₀ = 0`, `lam (θ₀ + π) j ≠ 0` for all `j ≠ i₀` (so `1` is a
simple eigenvalue of `symbolProjector p θ₀`), and
`‖lam (θ + π) i₀‖ ^ 2 / minHermitianEigenvalue (f θ) → c` as `θ → θ₀` (`θ ≠ θ₀`), the exact limit
is `c / ‖μ₀‖ ^ 2` and faithful `SatisfiesSymbolConditionIII f p θ₀ (U *ᵥ Pi.single i₀ 1)` holds. -/
theorem tendsto_conditionIII_of_unitary_diagonal {d : ℕ} [NeZero d]
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {U : Matrix (Fin d) (Fin d) ℂ}
    {lam : ℝ → Fin d → ℂ} {θ₀ : ℝ} {i₀ : Fin d} {μ₀ : ℂ} {c : ℝ}
    (hU_mul : U * Uᴴ = 1) (hU_hmul : Uᴴ * U = 1)
    (hp_eq : ∀ θ : ℝ, p θ = U * diagonal (lam θ) * Uᴴ)
    (hlam_cont : Continuous lam)
    (hp_condI : SatisfiesSymbolConditionI p)
    (hμ₀ : μ₀ ≠ 0) (hlam0 : lam θ₀ i₀ = μ₀) (hlampi : lam (θ₀ + Real.pi) i₀ = 0)
    (hother : ∀ j : Fin d, j ≠ i₀ → lam (θ₀ + Real.pi) j ≠ 0)
    (hc_tend : Tendsto (fun θ ↦ ‖lam (θ + Real.pi) i₀‖ ^ 2 / minHermitianEigenvalue (f θ))
      (𝓝[≠] θ₀) (𝓝 c)) :
    Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
      minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 (c / ‖μ₀‖ ^ 2)) ∧
      SatisfiesSymbolConditionIII f p θ₀ (U *ᵥ Pi.single i₀ 1) := by
  let g_diag : ℝ → Fin d → ℝ := fun θ j ↦ ‖lam θ j‖ ^ 2 + ‖lam (θ + Real.pi) j‖ ^ 2
  let s_diag : ℝ → Fin d → ℝ := fun θ j ↦ ‖lam θ j‖ ^ 2 / g_diag θ j
  have hg_pos : ∀ θ : ℝ, ∀ j : Fin d, 0 < g_diag θ j := fun θ j ↦ by
    by_contra hle; push Not at hle
    have hl1 : lam θ j = 0 := norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖lam θ j‖, sq_nonneg ‖lam (θ + Real.pi) j‖])
    have hl2 : lam (θ + Real.pi) j = 0 := norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖lam θ j‖, sq_nonneg ‖lam (θ + Real.pi) j‖])
    let e_j : Fin d → ℂ := Pi.single j 1
    let u : Fin d → ℂ := U *ᵥ e_j
    have hU_ej : Uᴴ *ᵥ u = e_j := by dsimp only [u]; rw [mulVec_mulVec, hU_hmul, one_mulVec]
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have h10 := congrFun (by rw [← hU_ej, hu0, mulVec_zero] : e_j = 0) j; simp [e_j] at h10
    have hdiag0 : ∀ t : ℝ, lam t j = 0 → p t *ᵥ u = 0 := fun t ht ↦ by
      rw [hp_eq t, ← mulVec_mulVec, hU_ej, ← mulVec_mulVec,
        show diagonal (lam t) *ᵥ e_j = 0 by
          ext k; dsimp only [e_j]; rw [mulVec_diagonal]; by_cases hkj : k = j <;> simp [hkj, ht],
        mulVec_zero]
    have hpos := ((satisfiesSymbolConditionI_iff p).mp hp_condI θ).re_dotProduct_pos hu_ne
    rw [symbolGram_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hdiag0 θ hl1,
      hdiag0 (θ + Real.pi) hl2, mulVec_zero, mulVec_zero, add_zero, dotProduct_zero,
      map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hGram_unitary : ∀ θ : ℝ,
      symbolGram p θ = U * diagonal (fun j ↦ ((g_diag θ j : ℝ) : ℂ)) * Uᴴ := fun θ ↦ by
    have hterm : ∀ t : ℝ, (p t)ᴴ * p t =
        U * diagonal (fun j ↦ ((‖lam t j‖ ^ 2 : ℝ) : ℂ)) * Uᴴ := fun t ↦ by
      rw [hp_eq t, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        diagonal_conjTranspose_eq]
      calc U * (diagonal (star (lam t)) * Uᴴ) * (U * diagonal (lam t) * Uᴴ)
          = U * (diagonal (star (lam t)) * ((Uᴴ * U) * (diagonal (lam t) * Uᴴ))) := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal (star (lam t)) * diagonal (lam t)) * Uᴴ := by
              rw [hU_hmul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun j ↦ ((‖lam t j‖ ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              congr 2; rw [diagonal_mul_diagonal]; ext j k
              by_cases hjk : j = k
              · subst hjk; simp only [diagonal_apply_eq, Pi.star_apply]
                rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
              · simp [hjk]
    rw [symbolGram_def, hterm θ, hterm (θ + Real.pi), ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext j k; by_cases hjk : j = k <;> simp [hjk, g_diag]
  have hProj_unitary : ∀ θ : ℝ,
      symbolProjector p θ = U * diagonal (fun j ↦ ((s_diag θ j : ℝ) : ℂ)) * Uᴴ := fun θ ↦ by
    have hmul_conj : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hG_inv : (symbolGram p θ)⁻¹ =
        U * diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hGram_unitary θ]
      calc U * diagonal (fun j ↦ ((g_diag θ j : ℝ) : ℂ)) * Uᴴ *
            (U * diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ)) * Uᴴ)
          = U * (diagonal (fun j ↦ ((g_diag θ j : ℝ) : ℂ)) * ((Uᴴ * U) *
              (diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ)) * Uᴴ))) := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun j ↦ ((g_diag θ j : ℝ) : ℂ)) *
              diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
              rw [hU_hmul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            have hd : diagonal (fun j ↦ ((g_diag θ j : ℝ) : ℂ)) *
                diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ)) = 1 := by
              rw [diagonal_mul_diagonal]; ext j k
              by_cases hjk : j = k
              · subst hjk
                rw [diagonal_apply_eq, one_apply_eq, ← Complex.ofReal_mul,
                  mul_inv_cancel₀ (hg_pos θ j).ne', Complex.ofReal_one]
              · simp [hjk]
            rw [hd, Matrix.mul_one, hU_mul]
    rw [symbolProjector_def, hp_eq θ, hG_inv, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, diagonal_conjTranspose_eq]
    calc U * diagonal (lam θ) * Uᴴ * (U * diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
          (U * (diagonal (star (lam θ)) * Uᴴ))
        = U * (diagonal (lam θ) * ((Uᴴ * U) * (diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ)) *
            ((Uᴴ * U) * (diagonal (star (lam θ)) * Uᴴ))))) := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (lam θ) * diagonal (fun j ↦ (((g_diag θ j)⁻¹ : ℝ) : ℂ)) *
            diagonal (star (lam θ))) * Uᴴ := by
            rw [hU_hmul, Matrix.one_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j ↦ ((s_diag θ j : ℝ) : ℂ)) * Uᴴ := by
            congr 2; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; ext j k
            by_cases hjk : j = k
            · subst hjk; simp only [diagonal_apply_eq, Pi.star_apply, s_diag]
              rw [show ∀ a b : ℂ, a * b * star a = (a * star a) * b by intros; ring, hmul_conj,
                div_eq_mul_inv, Complex.ofReal_mul]
            · simp [hjk]
  have hs_cont : ∀ j : Fin d, Continuous (fun θ ↦ s_diag θ j) := fun j ↦ by
    have hj1 : Continuous fun θ ↦ ‖lam θ j‖ ^ 2 :=
      ((continuous_norm.comp ((continuous_apply j).comp hlam_cont)).pow 2)
    have hj2 : Continuous fun θ ↦ ‖lam (θ + Real.pi) j‖ ^ 2 :=
      ((continuous_norm.comp ((continuous_apply j).comp
        (hlam_cont.comp (continuous_id.add continuous_const)))).pow 2)
    exact hj1.div (hj1.add hj2) fun θ ↦ (hg_pos θ j).ne'
  have hs_max_near : ∀ᶠ θ in 𝓝 θ₀,
      maxHermitianEigenvalue (symbolProjector p θ) = s_diag θ i₀ := by
    have hi₀_eq1 : s_diag θ₀ i₀ = 1 := by
      dsimp only [s_diag, g_diag]
      rw [hlam0, hlampi, norm_zero, zero_pow two_ne_zero, add_zero,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hμ₀))]
    have hj_lt : ∀ j : Fin d, j ≠ i₀ → ∀ᶠ θ in 𝓝 θ₀, s_diag θ j < s_diag θ i₀ := fun j hj ↦ by
      have hj_lt1 : s_diag θ₀ j < 1 := by
        dsimp only [s_diag, g_diag]
        rw [div_lt_one (hg_pos θ₀ j)]
        linarith [sq_pos_of_pos (norm_pos_iff.mpr (hother j hj))]
      have hdiff_cont : ContinuousAt (fun θ ↦ s_diag θ i₀ - s_diag θ j) θ₀ :=
        (hs_cont i₀).continuousAt.sub (hs_cont j).continuousAt
      filter_upwards [hdiff_cont.eventually (lt_mem_nhds (by linarith : 0 < s_diag θ₀ i₀ -
        s_diag θ₀ j))] with θ hθ
      linarith
    have hall : ∀ᶠ θ in 𝓝 θ₀, ∀ j : Fin d, s_diag θ j ≤ s_diag θ i₀ := by
      rw [eventually_all]; intro j
      by_cases hji : j = i₀
      · subst hji; exact Eventually.of_forall fun _ ↦ le_rfl
      · filter_upwards [hj_lt j hji] with θ hθ using hθ.le
    filter_upwards [hall] with θ hθ
    rw [hProj_unitary θ, maxHermitianEigenvalue_unitary_diagonal hU_mul hU_hmul]
    exact le_antisymm ((Finset.sup'_le_iff _ _).mpr fun j _ ↦ hθ j)
      (Finset.le_sup' (s_diag θ) (Finset.mem_univ i₀))
  have hg_cont : Continuous (fun θ ↦ g_diag θ i₀) :=
    ((continuous_norm.comp ((continuous_apply i₀).comp hlam_cont)).pow 2).add
      ((continuous_norm.comp ((continuous_apply i₀).comp
        (hlam_cont.comp (continuous_id.add continuous_const)))).pow 2)
  have hg0 : g_diag θ₀ i₀ = ‖μ₀‖ ^ 2 := by
    dsimp only [g_diag]; rw [hlam0, hlampi, norm_zero, zero_pow two_ne_zero, add_zero]
  have hinv_tend : Tendsto (fun θ ↦ (g_diag θ i₀)⁻¹) (𝓝[≠] θ₀) (𝓝 ((‖μ₀‖ ^ 2)⁻¹)) := by
    rw [← hg0]
    exact (hg_cont.continuousAt.inv₀ (hg_pos θ₀ i₀).ne').tendsto.mono_left nhdsWithin_le_nhds
  have hs_i0_tend : Tendsto (fun θ ↦ (1 - s_diag θ i₀) / minHermitianEigenvalue (f θ))
      (𝓝[≠] θ₀) (𝓝 (c / ‖μ₀‖ ^ 2)) := by
    rw [show c / ‖μ₀‖ ^ 2 = c * (‖μ₀‖ ^ 2)⁻¹ from div_eq_mul_inv _ _]
    refine (hc_tend.mul hinv_tend).congr fun θ ↦ ?_
    have h1_sub : 1 - s_diag θ i₀ = ‖lam (θ + Real.pi) i₀‖ ^ 2 / g_diag θ i₀ := by
      dsimp only [s_diag]
      rw [sub_eq_iff_eq_add, ← add_div,
        show ‖lam (θ + Real.pi) i₀‖ ^ 2 + ‖lam θ i₀‖ ^ 2 = g_diag θ i₀ by dsimp only [g_diag]; ring,
        div_self (hg_pos θ i₀).ne']
    rw [h1_sub]; simp only [div_eq_mul_inv]; ring
  have hmax_tend : Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
      minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 (c / ‖μ₀‖ ^ 2)) :=
    hs_i0_tend.congr' (by
      filter_upwards [hs_max_near.filter_mono nhdsWithin_le_nhds] with θ hθ; rw [hθ])
  refine ⟨hmax_tend, (satisfiesSymbolConditionIII_iff _ _ _ _).mpr ?_⟩
  let u₀ : Fin d → ℂ := U *ᵥ Pi.single i₀ 1
  have hu₀_norm : ‖WithLp.toLp 2 u₀‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 u₀‖ ^ 2 = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) u₀
      rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec,
        show Uᴴ *ᵥ u₀ = Pi.single i₀ 1 by dsimp only [u₀]; rw [mulVec_mulVec, hU_hmul, one_mulVec]]
        at h1
      rw [← h1]
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    nlinarith [norm_nonneg (WithLp.toLp 2 u₀)]
  refine ⟨fun _ ↦ u₀, fun θ ↦ s_diag θ i₀, c / ‖μ₀‖ ^ 2, Eventually.of_forall fun θ ↦
    ⟨hu₀_norm, ?_⟩, tendsto_const_nhds, hs_i0_tend⟩
  have hU_u₀ : Uᴴ *ᵥ u₀ = Pi.single i₀ 1 := by
    dsimp only [u₀]; rw [mulVec_mulVec, hU_hmul, one_mulVec]
  rw [hProj_unitary θ, ← mulVec_mulVec, hU_u₀, ← mulVec_mulVec,
    show diagonal (fun j ↦ ((s_diag θ j : ℝ) : ℂ)) *ᵥ Pi.single i₀ 1 =
      ((s_diag θ i₀ : ℝ) : ℂ) • Pi.single i₀ 1 by
        ext k; rw [mulVec_diagonal]; by_cases hki : k = i₀ <;> simp [hki],
    mulVec_smul]

/-- **Repaired Lemma 4.5B (`satisfiesSymbolConditionIII_of_rayleigh_zero`)**: for any continuous
symbol `p` (normal or non-normal) satisfying Conditions `(i)` and `(ii)` at `θ₀, q₀` (`‖q₀‖₂ = 1`)
such that `1` is a simple eigenvalue of `symbolProjector p θ₀`, if `f` is pointwise PSD and
`Re (q₀ᴴ (I_d - s(θ)) q₀) / minHermitianEigenvalue (f θ) → 0` on `𝓝[≠] θ₀`, then
`(1 - maxHermitianEigenvalue (s θ)) / minHermitianEigenvalue (f θ) → 0` on `𝓝[≠] θ₀` and faithful
`SatisfiesSymbolConditionIII f p θ₀ q₀` holds (with phase-aligned maximal eigenvector branch
`w θ → q₀` and limit `c = 0`). -/
theorem satisfiesSymbolConditionIII_of_rayleigh_zero {d : ℕ} [NeZero d]
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hf_psd : ∀ θ, (f θ).PosSemidef) (hp : SatisfiesSymbolConditionI p)
    (hp_cont : Continuous p) (hii : SatisfiesSymbolConditionII p θ₀ q₀)
    (hsimple : ∀ v : Fin d → ℂ, symbolProjector p θ₀ *ᵥ v = v → ∃ c : ℂ, v = c • q₀)
    (hq₀ : ‖WithLp.toLp 2 q₀‖ = 1)
    (hray0 : Tendsto (fun θ ↦
      RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ q₀)) / minHermitianEigenvalue (f θ))
      (𝓝[≠] θ₀) (𝓝 0)) :
    Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
        minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 0) ∧
      SatisfiesSymbolConditionIII f p θ₀ q₀ := by
  have hq_re : RCLike.re (star q₀ ⬝ᵥ q₀) = 1 := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) q₀
    rw [hermitianNormSq_def, one_mulVec, hq₀, one_pow] at h1; exact h1
  have hq_self : star q₀ ⬝ᵥ q₀ = 1 := by
    have him := (isHermitian_one (n := Fin d) (α := ℂ)).im_star_dotProduct_mulVec_self q₀
    rw [one_mulVec] at him
    exact Complex.ext hq_re (by simpa using him)
  have htend : Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p θ)) /
      minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hray0
      (fun θ ↦ div_nonneg (sub_nonneg.mpr (maxHermitianEigenvalue_symbolProjector_le_one hp θ))
        (minHermitianEigenvalue_nonneg (hf_psd θ))) (fun θ ↦ ?_)
    refine div_le_div_of_nonneg_right ?_ (minHermitianEigenvalue_nonneg (hf_psd θ))
    have hray := re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq
      (isHermitian_symbolProjector p θ) q₀
    rw [hq₀, one_pow, mul_one] at hray
    rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hq_re]
    linarith
  -- Spectral gap `μ_s > 0` of `A = 1 - s(θ₀)` on `q₀⊥` via rank-one shift `A + q₀ q₀ᴴ > 0`.
  let A : Matrix (Fin d) (Fin d) ℂ := 1 - symbolProjector p θ₀
  have hA_psd : A.PosSemidef := posSemidef_one_sub_symbolProjector hp θ₀
  have hA_q₀ : A *ᵥ q₀ = 0 := by
    dsimp only [A]; rw [sub_mulVec, one_mulVec, (satisfiesSymbolConditionII_iff p θ₀ q₀).mp hii,
      sub_self]
  let Q : Matrix (Fin d) (Fin d) ℂ := of fun i j ↦ q₀ i * star (q₀ j)
  have hQ_mulVec : ∀ x : Fin d → ℂ, Q *ᵥ x = (star q₀ ⬝ᵥ x) • q₀ := fun x ↦ by
    ext i
    simp only [Q, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hQ_quad : ∀ x : Fin d → ℂ, star x ⬝ᵥ (Q *ᵥ x) = ((‖star q₀ ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) :=
    fun x ↦ by
      rw [hQ_mulVec, dotProduct_smul, smul_eq_mul]
      have hcomm : star x ⬝ᵥ q₀ = star (star q₀ ⬝ᵥ x) := by
        simp [dotProduct, mul_comm]
      rw [hcomm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hQ_psd : Q.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Q, mul_comm], fun x ↦ ?_⟩
    rw [hQ_quad x, RCLike.nonneg_iff]
    exact ⟨by rw [rclike_re_ofReal]; positivity, Complex.ofReal_im (‖star q₀ ⬝ᵥ x‖ ^ 2)⟩
  have hM_pd : (A + Q).PosDef := by
    refine (hA_psd.add hQ_psd).posDef_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_)
    set z := x - y
    have hz : (A + Q) *ᵥ z = 0 := by dsimp only [z]; rw [mulVec_sub, hxy, sub_self]
    have hsum0 : RCLike.re (star z ⬝ᵥ (A *ᵥ z)) + ‖star q₀ ⬝ᵥ z‖ ^ 2 = 0 := by
      have h0 := congrArg (fun u ↦ RCLike.re (star z ⬝ᵥ u)) hz
      rw [add_mulVec, dotProduct_add, map_add, hQ_quad z, rclike_re_ofReal, dotProduct_zero,
        map_zero] at h0
      exact h0
    have hqz : star q₀ ⬝ᵥ z = 0 := norm_eq_zero.mp (by
      nlinarith [hA_psd.re_dotProduct_nonneg z, sq_nonneg ‖star q₀ ⬝ᵥ z‖])
    have hAz : A *ᵥ z = 0 := by
      rw [add_mulVec, hQ_mulVec, hqz, zero_smul, add_zero] at hz; exact hz
    have hsz : symbolProjector p θ₀ *ᵥ z = z := by
      dsimp only [A] at hAz; rw [sub_mulVec, one_mulVec, sub_eq_zero] at hAz; exact hAz.symm
    obtain ⟨c, hc⟩ := hsimple z hsz
    have hc0 : c = 0 := by
      rw [hc, dotProduct_smul, hq_self, smul_eq_mul, mul_one] at hqz; exact hqz
    exact sub_eq_zero.mp (show x - y = 0 from by change z = 0; rw [hc, hc0, zero_smul])
  let μ_s : ℝ := minHermitianEigenvalue (A + Q)
  have hμ_s_pos : 0 < μ_s := minHermitianEigenvalue_pos hM_pd
  have hgap : ∀ u : Fin d → ℂ, star q₀ ⬝ᵥ u = 0 →
      μ_s * ‖WithLp.toLp 2 u‖ ^ 2 ≤ RCLike.re (star u ⬝ᵥ (A *ᵥ u)) := fun u hu ↦ by
    have hle := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct hM_pd.isHermitian u
    rwa [add_mulVec, hQ_mulVec, hu, zero_smul, add_zero] at hle
  -- Phase-aligned maximal unit-eigenvector branch `w θ` of `symbolProjector p θ`.
  let μ : ℝ → ℝ := fun θ ↦ maxHermitianEigenvalue (symbolProjector p θ)
  have hv_ex : ∀ θ : ℝ, ∃ v : Fin d → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      symbolProjector p θ *ᵥ v = (μ θ : ℂ) • v ∧
      RCLike.re (star v ⬝ᵥ (symbolProjector p θ *ᵥ v)) = μ θ :=
    fun θ ↦ exists_unit_eigenvector_maxHermitianEigenvalue (isHermitian_symbolProjector p θ)
  let v : ℝ → Fin d → ℂ := fun θ ↦ Classical.choose (hv_ex θ)
  let α₀ : ℝ → ℂ := fun θ ↦ star q₀ ⬝ᵥ v θ
  let w : ℝ → Fin d → ℂ := fun θ ↦
    if α₀ θ = 0 then v θ else (star (α₀ θ) / ((‖α₀ θ‖ : ℝ) : ℂ)) • v θ
  have hw_norm : ∀ θ : ℝ, ‖WithLp.toLp 2 (w θ)‖ = 1 := fun θ ↦ by
    have hv1 := (Classical.choose_spec (hv_ex θ)).1
    dsimp only [w]
    split_ifs with h0
    · exact hv1
    · rw [WithLp.toLp_smul, norm_smul, norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0), one_mul, hv1]
  have hw_eig : ∀ θ : ℝ, symbolProjector p θ *ᵥ w θ = (μ θ : ℂ) • w θ := fun θ ↦ by
    have hve := (Classical.choose_spec (hv_ex θ)).2.1
    dsimp only [w]
    split_ifs with h0
    · exact hve
    · rw [mulVec_smul, hve, smul_comm]
  have hw_inner : ∀ θ : ℝ, star q₀ ⬝ᵥ w θ = ((‖α₀ θ‖ : ℝ) : ℂ) := fun θ ↦ by
    dsimp only [w]
    split_ifs with h0
    · change α₀ θ = _; rw [h0, norm_zero, Complex.ofReal_zero]
    · rw [dotProduct_smul, smul_eq_mul]
      change (star (α₀ θ) / ((‖α₀ θ‖ : ℝ) : ℂ)) * α₀ θ = _
      have hmul : star (α₀ θ) * α₀ θ = ((‖α₀ θ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [div_mul_eq_mul_div, hmul, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
  let w_perp : ℝ → Fin d → ℂ := fun θ ↦ w θ - ((‖α₀ θ‖ : ℝ) : ℂ) • q₀
  have horth : ∀ θ : ℝ, star q₀ ⬝ᵥ w_perp θ = 0 := fun θ ↦ by
    dsimp only [w_perp]
    rw [dotProduct_sub, dotProduct_smul, hw_inner θ, hq_self, smul_eq_mul, mul_one, sub_self]
  have hpyth : ∀ θ : ℝ, ‖WithLp.toLp 2 (w_perp θ)‖ ^ 2 + ‖α₀ θ‖ ^ 2 = 1 := fun θ ↦ by
    have hw_re : RCLike.re (star (w θ) ⬝ᵥ w θ) = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (w θ)
      rw [hermitianNormSq_def, one_mulVec, hw_norm θ, one_pow] at h1; exact h1
    have hwp_re : ‖WithLp.toLp 2 (w_perp θ)‖ ^ 2 = RCLike.re (star (w_perp θ) ⬝ᵥ w_perp θ) := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (w_perp θ)
      rw [hermitianNormSq_def, one_mulVec] at h1; exact h1.symm
    have hcomm : star (w θ) ⬝ᵥ q₀ = ((‖α₀ θ‖ : ℝ) : ℂ) := by
      rw [show star (w θ) ⬝ᵥ q₀ = star (star q₀ ⬝ᵥ w θ) by simp [dotProduct, mul_comm],
        hw_inner θ, Complex.star_def, Complex.conj_ofReal]
    have hexp : star (w_perp θ) ⬝ᵥ w_perp θ =
        star (w θ) ⬝ᵥ w θ - ((‖α₀ θ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [w_perp]
      rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        hw_inner θ, hcomm, hq_self]
      simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    rw [hwp_re, hexp, map_sub, hw_re, rclike_re_ofReal]; ring
  have hquad_le : ∀ θ : ℝ,
      μ_s * ‖WithLp.toLp 2 (w_perp θ)‖ ^ 2 ≤
        (1 - μ θ) + ‖symbolProjector p θ - symbolProjector p θ₀‖ := fun θ ↦ by
    have hAw : RCLike.re (star (w_perp θ) ⬝ᵥ (A *ᵥ w_perp θ)) =
        RCLike.re (star (w θ) ⬝ᵥ (A *ᵥ w θ)) := by
      have hmul : A *ᵥ w_perp θ = A *ᵥ w θ := by
        dsimp only [w_perp]; rw [mulVec_sub, mulVec_smul, hA_q₀, smul_zero, sub_zero]
      have hqA : star q₀ ⬝ᵥ (A *ᵥ w θ) = 0 := by
        rw [dotProduct_mulVec, show star q₀ ᵥ* A = star (Aᴴ *ᵥ q₀) by
          rw [star_mulVec, conjTranspose_conjTranspose], hA_psd.isHermitian.eq, hA_q₀, star_zero,
          zero_dotProduct]
      rw [hmul]; dsimp only [w_perp]
      rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hqA, smul_zero, sub_zero]
    have hsplit : A = (1 - symbolProjector p θ) + (symbolProjector p θ - symbolProjector p θ₀) :=
      by dsimp only [A]; abel
    have h1 : RCLike.re (star (w θ) ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ w θ)) = 1 - μ θ := by
      have hw_re : RCLike.re (star (w θ) ⬝ᵥ w θ) = 1 := by
        have h := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (w θ)
        rw [hermitianNormSq_def, one_mulVec, hw_norm θ, one_pow] at h; exact h
      rw [sub_mulVec, one_mulVec, hw_eig θ, dotProduct_sub, dotProduct_smul, smul_eq_mul, map_sub,
        hw_re]
      have hre : RCLike.re ((μ θ : ℂ) * (star (w θ) ⬝ᵥ w θ)) = μ θ := by
        change (((μ θ : ℂ) * (star (w θ) ⬝ᵥ w θ)).re) = μ θ
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        change μ θ * RCLike.re (star (w θ) ⬝ᵥ w θ) = μ θ
        rw [hw_re, mul_one]
      rw [hre]
    have h2 : RCLike.re (star (w θ) ⬝ᵥ ((symbolProjector p θ - symbolProjector p θ₀) *ᵥ w θ)) ≤
        ‖symbolProjector p θ - symbolProjector p θ₀‖ := by
      set B := symbolProjector p θ - symbolProjector p θ₀
      let wE : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (w θ)
      have hinner : star (w θ) ⬝ᵥ (B *ᵥ w θ) = ⟪wE, WithLp.toLp 2 (B *ᵥ w θ)⟫_ℂ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, wE]; exact dotProduct_comm _ _
      calc RCLike.re (star (w θ) ⬝ᵥ (B *ᵥ w θ))
          ≤ ‖star (w θ) ⬝ᵥ (B *ᵥ w θ)‖ := RCLike.re_le_norm _
        _ ≤ ‖wE‖ * ‖WithLp.toLp 2 (B *ᵥ w θ)‖ := by rw [hinner]; exact norm_inner_le_norm _ _
        _ ≤ ‖wE‖ * (‖B‖ * ‖wE‖) := mul_le_mul_of_nonneg_left (B.l2_opNorm_mulVec wE)
            (norm_nonneg wE)
        _ = ‖B‖ := by dsimp only [wE]; rw [hw_norm θ, mul_one, one_mul]
    have hle := hgap (w_perp θ) (horth θ)
    rw [hAw, hsplit, add_mulVec, dotProduct_add, map_add, h1] at hle
    linarith
  have hs_cont : Continuous (symbolProjector p) := continuous_symbolProjector hp_cont hp
  have hμ_cont : Continuous μ :=
    continuous_maxHermitianEigenvalue hs_cont (isHermitian_symbolProjector p)
  have hμ_θ₀ : μ θ₀ = 1 := le_antisymm (maxHermitianEigenvalue_symbolProjector_le_one hp θ₀)
    (eigenvalue_le_maxHermitianEigenvalue_of_mulVec (isHermitian_symbolProjector p θ₀) hq₀
      (by simpa using (satisfiesSymbolConditionII_iff p θ₀ q₀).mp hii))
  have hrhs_tend : Tendsto (fun θ ↦ ((1 - μ θ) +
      ‖symbolProjector p θ - symbolProjector p θ₀‖) / μ_s) (𝓝 θ₀) (𝓝 0) := by
    have h1 : Tendsto (fun θ ↦ 1 - μ θ) (𝓝 θ₀) (𝓝 0) := by
      simpa [hμ_θ₀] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hμ_cont.tendsto θ₀)
    have h2 : Tendsto (fun θ ↦ ‖symbolProjector p θ - symbolProjector p θ₀‖) (𝓝 θ₀) (𝓝 0) := by
      simpa using ((hs_cont.tendsto θ₀).sub
        (tendsto_const_nhds (x := symbolProjector p θ₀))).norm
    simpa using (h1.add h2).div_const μ_s
  have hwp_sq_tend : Tendsto (fun θ ↦ ‖WithLp.toLp 2 (w_perp θ)‖ ^ 2) (𝓝 θ₀) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun θ ↦ sq_nonneg _) (fun θ ↦ (le_div_iff₀ hμ_s_pos).mpr (by linarith [hquad_le θ]))
  have hwp_norm_tend : Tendsto (fun θ ↦ ‖WithLp.toLp 2 (w_perp θ)‖) (𝓝 θ₀) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hwp_sq_tend
  have hα_tend : Tendsto (fun θ ↦ ‖α₀ θ‖) (𝓝 θ₀) (𝓝 1) := by
    have hsq : Tendsto (fun θ ↦ ‖α₀ θ‖ ^ 2) (𝓝 θ₀) (𝓝 1) := by
      have heq : (fun θ ↦ ‖α₀ θ‖ ^ 2) = fun θ ↦ 1 - ‖WithLp.toLp 2 (w_perp θ)‖ ^ 2 :=
        funext fun θ ↦ by linarith [hpyth θ]
      rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hwp_sq_tend
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hsq
  have hwp_tend : Tendsto w_perp (𝓝 θ₀) (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwp_norm_tend
      (fun _ ↦ norm_nonneg _) (fun θ ↦ PiLp.norm_apply_le (WithLp.toLp 2 (w_perp θ)) i)
  have hw_tend : Tendsto w (𝓝 θ₀) (𝓝 q₀) := by
    have heq : w = fun θ ↦ ((‖α₀ θ‖ : ℝ) : ℂ) • q₀ + w_perp θ :=
      funext fun θ ↦ by dsimp only [w_perp]; abel
    rw [heq]
    simpa only [Function.comp_def, Complex.ofReal_one, one_smul, add_zero] using
      (((Complex.continuous_ofReal.tendsto 1).comp hα_tend).smul_const q₀).add hwp_tend
  exact ⟨htend, (satisfiesSymbolConditionIII_iff f p θ₀ q₀).mpr
    ⟨w, μ, 0, Eventually.of_forall fun θ ↦ ⟨hw_norm θ, hw_eig θ⟩, hw_tend, htend⟩⟩

end LemmaFourFive

end Papers.arxiv_2101_06434
