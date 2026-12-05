module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pui Ho Lam, Hing Cheung So, Cheung Fat
   Chan, "Arbitrary order of convergence for Riesz fractional derivative via central difference
   method", arXiv:2108.03772v1, https://arxiv.org/abs/2108.03772. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteDifference.RieszDerivative
public import PaperLib.NumericalAnalysis.FiniteDifference.RieszKernel
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence Analysis, Spectral Rate, and Eigenvalue Bounds (`arXiv:2108.03772v1`)

Formalizes Section 2 (Eq. (46)) and Section 3 (Lemma 1, Theorem 1, spectral convergence rate,
Gershgorin filter positivity, and Toeplitz eigenvalue bounds) of Lam, So, and Chan
(`arXiv:2108.03772v1`):

1. **Filtered Riesz stencil, frequency response, and discrete operator (Eq. (46))**:
   `filteredRieszKernel`, `filterResponse`, `hasSum_filteredRieszKernel_fourier`,
   `rieszStiffnessToeplitz`, and `discreteRieszApprox`.
2. **Lemma 1 (`fourier_decay_of_piecewise_smooth`, Eq. (47))**:
   $O(|\omega|^{-(n+2)})$ Fourier decay for compactly supported $C^n$ functions with piecewise
   $C^2$ $n$-th derivative.
3. **Theorem 1 (`rieszApprox_freq_error_bound` and `rieszApprox_nodal_convergence`)**:
   frequency-domain error bound Eq. (54) and $O(h^N)$ interior nodal convergence Eq. (51).
4. **Spectral convergence rate, Gershgorin positivity, and Toeplitz eigenvalue bound**:
   `spectralConvergenceRate`, `tendsto_spectralConvergenceRate`,
   `gershgorin_filter_eigenvalue_pos`, `rieszSymbol_le_pi_mul_pow`, and
   `toeplitz_symbol_eigenvalue_bound`.
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform Matrix Topology

namespace Papers.arxiv_2108_03772

/-! ### 1. Filtered Riesz Stencil, Frequency Response, and Discrete Operator (Eq. (46)) -/

/-- Filtered Riesz central difference kernel $(g *_{\mathrm{mirrored}} K_h^{(\alpha)})(n)$ on
$\mathbb{Z}$ for symmetric filter coefficients $g_0, \dots, g_{N_h}$. -/
noncomputable def filteredRieszKernel (α h : ℝ) (N_h : ℕ) (g : Fin (N_h + 1) → ℝ)
    (n : ℤ) : ℝ :=
  g 0 * NumericalAnalysis.rieszCentralKernel α h n +
    ∑ m ∈ (Finset.Icc 1 N_h).attach,
      g ⟨m.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp m.2).2⟩ *
        (NumericalAnalysis.rieszCentralKernel α h (n - m.1) +
          NumericalAnalysis.rieszCentralKernel α h (n + m.1))

/-- Cosine frequency response $\tilde{G}_\alpha(x) = g_0 + 2\sum_{m=1}^{N_h} g_m \cos(mx)$
(Eq. (22) of `arXiv:2108.03772v1`). -/
noncomputable def filterResponse {N_h : ℕ} (g : Fin (N_h + 1) → ℝ) (x : ℝ) : ℝ :=
  g 0 + 2 * ∑ m ∈ (Finset.Icc 1 N_h).attach,
    g ⟨m.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp m.2).2⟩ * Real.cos ((m.1 : ℝ) * x)

/-- Even reflection symmetry of `filteredRieszKernel` on $\mathbb{Z}$. -/
@[simp]
theorem filteredRieszKernel_neg (α h : ℝ) (N_h : ℕ) (g : Fin (N_h + 1) → ℝ) (n : ℤ) :
    filteredRieszKernel α h N_h g (-n) = filteredRieszKernel α h N_h g n := by
  simp only [filteredRieszKernel, NumericalAnalysis.rieszCentralKernel_neg]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show -n - (m.1 : ℤ) = -(n + (m.1 : ℤ)) by ring,
    show -n + (m.1 : ℤ) = -(n - (m.1 : ℤ)) by ring,
    NumericalAnalysis.rieszCentralKernel_neg, NumericalAnalysis.rieszCentralKernel_neg]
  congr 1; exact add_comm _ _

/-- Absolute ($\ell^1(\mathbb{Z})$) summability of `filteredRieszKernel` for $\alpha > 0$. -/
theorem summable_norm_filteredRieszKernel {α : ℝ} (hα : 0 < α) (h : ℝ)
    (N_h : ℕ) (g : Fin (N_h + 1) → ℝ) :
    Summable (fun n : ℤ ↦ ‖filteredRieszKernel α h N_h g n‖) := by
  have hbase := (NumericalAnalysis.summable_rieszCentralKernel hα h).norm
  have hsum : Summable (fun n : ℤ ↦ ∑ m ∈ (Finset.Icc 1 N_h).attach,
      |g ⟨m.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp m.2).2⟩| *
        (‖NumericalAnalysis.rieszCentralKernel α h (n - m.1)‖ +
          ‖NumericalAnalysis.rieszCentralKernel α h (n + m.1)‖)) :=
    summable_sum fun m _ ↦ (((Equiv.subRight (m.1 : ℤ)).summable_iff.mpr hbase).add
      ((Equiv.addRight (m.1 : ℤ)).summable_iff.mpr hbase)).mul_left _
  refine ((hbase.mul_left |g 0|).add hsum).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  dsimp only [filteredRieszKernel]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, Real.norm_eq_abs])
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)))
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)

/-- Pointwise Fourier frequency response of the filtered Riesz stencil:
$$\sum_{n \in \mathbb{Z}} K_{\mathrm{filt}}(n) e^{-i \omega n h} =
  \bigl|\omega\,\mathrm{sinc}(\omega h / 2)\bigr|^\alpha \tilde{G}_\alpha(\omega h).$$ -/
theorem hasSum_filteredRieszKernel_fourier {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (N_h : ℕ) (g : Fin (N_h + 1) → ℝ) (ω : ℝ) :
    HasSum (fun n : ℤ ↦ (filteredRieszKernel α h N_h g n : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ)))
      (((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) : ℝ)) : ℂ) := by
  set S : ℂ := ((|ω * Real.sinc (ω * h / 2)| ^ α : ℝ) : ℂ)
  have hS := NumericalAnalysis.hasSum_rieszCentralKernel_fourier hα hh ω
  have hterm : ∀ m ∈ (Finset.Icc 1 N_h).attach,
      HasSum (fun n : ℤ ↦ (g ⟨m.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp m.2).2⟩ : ℂ) *
        (((NumericalAnalysis.rieszCentralKernel α h (n - m.1) : ℂ) +
          (NumericalAnalysis.rieszCentralKernel α h (n + m.1) : ℂ)) *
          Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ))))
        ((g ⟨m.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp m.2).2⟩ : ℂ) *
          (((2 * Real.cos ((m.1 : ℝ) * (ω * h)) : ℝ) : ℂ) * S)) := fun m _ ↦ by
    have hsub : HasSum (fun n : ℤ ↦ (NumericalAnalysis.rieszCentralKernel α h (n - m.1) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ)))
        (Complex.exp (-Complex.I * (ω : ℂ) * (m.1 : ℂ) * (h : ℂ)) * S) := by
      refine ((Equiv.subRight (m.1 : ℤ)).hasSum_iff.mpr (hS.mul_left _)).congr_fun fun n ↦ ?_
      simp only [Function.comp_def, Equiv.subRight_apply]
      conv_rhs => rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hadd : HasSum (fun n : ℤ ↦ (NumericalAnalysis.rieszCentralKernel α h (n + m.1) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ)))
        (Complex.exp (Complex.I * (ω : ℂ) * (m.1 : ℂ) * (h : ℂ)) * S) := by
      refine ((Equiv.addRight (m.1 : ℤ)).hasSum_iff.mpr (hS.mul_left _)).congr_fun fun n ↦ ?_
      simp only [Function.comp_def, Equiv.coe_addRight]
      conv_rhs => rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hcos : Complex.exp (-Complex.I * (ω : ℂ) * (m.1 : ℂ) * (h : ℂ)) +
        Complex.exp (Complex.I * (ω : ℂ) * (m.1 : ℂ) * (h : ℂ)) =
        ((2 * Real.cos ((m.1 : ℝ) * (ω * h)) : ℝ) : ℂ) := by
      rw [add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
        mul_div_cancel₀ _ (two_ne_zero' ℂ)]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hsum_m : HasSum (fun n : ℤ ↦ ((NumericalAnalysis.rieszCentralKernel α h (n - m.1) : ℂ) +
        (NumericalAnalysis.rieszCentralKernel α h (n + m.1) : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ)))
        (((2 * Real.cos ((m.1 : ℝ) * (ω * h)) : ℝ) : ℂ) * S) := by
      convert (hsub.add hadd).congr_fun fun n ↦ ?_ using 1
      · rw [← add_mul, hcos]
      · ring
    exact hsum_m.mul_left _
  convert ((hS.mul_left (g 0 : ℂ)).add (hasSum_sum hterm)).congr_fun fun n ↦ ?_ using 1
  · simp only [filterResponse, S, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_sum, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun x _ ↦ by ring)
  · simp only [filteredRieszKernel, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [add_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (mul_assoc _ _ _) (Finset.sum_congr rfl fun x _ ↦ by ring)

/-- The $(N_x - 2) \times (N_x - 2)$ symmetric Toeplitz stiffness matrix $\mathbf{D}$ with
entries $\{\mathbf{D}\}_{i, j} = k_{|i - j|}$ (Section 2, preceding Eq. (46) of
`arXiv:2108.03772v1`). -/
def rieszStiffnessToeplitz (N_x : ℕ) (k : ℤ → ℝ) :
    Matrix (Fin (N_x - 2)) (Fin (N_x - 2)) ℝ :=
  Matrix.toeplitz (N_x - 2) (fun d ↦ k |d|)

/-- Discrete Riesz derivative approximation at interior nodes $x_n = n / (N_x - 1)$
($n = 1, \dots, N_x - 2$, Eq. (46) of `arXiv:2108.03772v1`). -/
noncomputable def discreteRieszApprox (N_x : ℕ) (k : ℤ → ℝ) (f : ℝ → ℝ)
    (i : Fin (N_x - 2)) : ℝ :=
  let h : ℝ := ((N_x - 1 : ℕ) : ℝ)⁻¹
  (∑ j : Fin (N_x - 2), rieszStiffnessToeplitz N_x k i j * f (((j.val + 1 : ℕ) : ℝ) * h)) +
    k ((i.val + 1 : ℕ) : ℤ) * f 0 + k ((N_x - 2 - i.val : ℕ) : ℤ) * f 1

/-! ### 2. Lemma 1: Fourier Decay of Piecewise-Smooth Functions -/

private lemma intervalIntegral_cexp_mul_deriv_Icc {a b ω : ℝ} (hab : a ≤ b) (hω : ω ≠ 0)
    {u u' : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Set.Icc a b)) :
    ∫ x in a..b, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (u x : ℂ) =
      (Complex.I * (ω : ℂ))⁻¹ *
        ((∫ x in a..b, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (u' x : ℂ)) -
          (Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * (u b : ℂ) -
            Complex.exp (-Complex.I * (ω : ℂ) * (a : ℂ)) * (u a : ℂ))) := by
  have hc := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have huIcc : uIcc a b = Set.Icc a b := uIcc_of_le hab
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))
  let φ' : ℝ → ℂ := fun x ↦ -(Complex.I * (ω : ℂ)) * φ x
  have hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -Complex.I * (ω : ℂ) * (t : ℂ))
        (-Complex.I * (ω : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (ω : ℂ))
    convert hd.cexp using 1; dsimp only [φ', φ]; ring
  have hφ_cont : Continuous φ :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x _ ↦ (hφ x).continuousAt.continuousWithinAt)
    (fun x hx ↦ huIcc ▸ (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hu x (huIcc ▸ hx)).continuousAt.continuousWithinAt))
    (fun x _ ↦ hφ x)
    (fun x hx ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (hu x (Set.Ioo_subset_Icc_self (by simpa [min_eq_left hab, max_eq_right hab] using hx))))
    ((continuous_const.mul hφ_cont).intervalIntegrable a b)
    ((Complex.continuous_ofReal.comp_continuousOn hu').intervalIntegrable_of_Icc hab)
  dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hibp
  rw [show ∫ x in a..b, φ' x * (u x : ℂ) =
      -(Complex.I * (ω : ℂ)) * ∫ x in a..b, φ x * (u x : ℂ) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [φ']; ring] at hibp
  have hmul : (Complex.I * (ω : ℂ)) * ∫ x in a..b, φ x * (u x : ℂ) =
      (∫ x in a..b, φ x * (u' x : ℂ)) - (φ b * (u b : ℂ) - φ a * (u a : ℂ)) := by
    linear_combination -hibp
  dsimp only [φ] at hmul; rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private lemma intervalIntegral_cexp_mul_iteratedDeriv {a b ω : ℝ} (hab : a ≤ b) (hω : ω ≠ 0)
    (n : ℕ) {f : ℝ → ℝ} (hf_cd : ContDiff ℝ n f)
    (hfa : ∀ k ≤ n, iteratedDeriv k f a = 0) (hfb : ∀ k ≤ n, iteratedDeriv k f b = 0) :
    ∫ x in a..b, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ) =
      ((Complex.I * (ω : ℂ)) ^ n)⁻¹ *
        ∫ x in a..b, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
          ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ k + 1 := Nat.le_succ k
    rw [ih (hf_cd.of_le (by exact_mod_cast hk))
      (fun j hj ↦ hfa j (hj.trans hk)) (fun j hj ↦ hfb j (hj.trans hk)),
      intervalIntegral_cexp_mul_deriv_Icc hab hω
        (fun x _ ↦ by
          have hd := ((hf_cd.differentiable_iteratedDeriv k
            (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt (x := x)).hasDerivAt
          rwa [← iteratedDeriv_succ] at hd)
        (hf_cd.continuous_iteratedDeriv (k + 1) le_rfl).continuousOn,
      hfa k hk, hfb k hk]
    simp only [Complex.ofReal_zero, mul_zero, sub_self, sub_zero]
    rw [pow_succ, mul_inv_rev]; ring

private lemma intervalIntegral_sum_partition {φ : ℝ → ℂ} (hφ : Continuous φ)
    (M : ℕ) (t : Fin (M + 1) → ℝ) :
    ∫ x in (t 0)..(t (Fin.last M)), φ x =
      ∑ j : Fin M, ∫ x in (t j.castSucc)..(t j.succ), φ x := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (M + 1) ↦ ∫ x in (t j.castSucc)..(t j.succ), φ x)]
    simp_rw [← Fin.castSucc_succ]
    rw [← ih (fun i ↦ t i.castSucc)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)).symm

private lemma fin_sum_sub_succ {α : Type*} [AddCommGroup α] :
    ∀ (M : ℕ) (F : Fin (M + 1) → α),
      ∑ j : Fin M, (F j.succ - F j.castSucc) = F (Fin.last M) - F 0
  | 0, F => by simp
  | M + 1, F => by
      rw [Fin.sum_univ_castSucc (f := fun j : Fin (M + 1) ↦ F j.succ - F j.castSucc)]
      simp_rw [← Fin.castSucc_succ]
      rw [fin_sum_sub_succ M (fun i ↦ F i.castSucc), Fin.succ_last, Fin.castSucc_zero]
      abel

/-- **Lemma 1 (Section 3, Eq. (47) of `arXiv:2108.03772v1`)**: if
$f : \mathbb{R} \to \mathbb{R}$ is supported on $[a, b]$ ($a < b$), is $C^n(\mathbb{R})$ with
$f^{(k)}(a) = f^{(k)}(b) = 0$ for all $k \le n$, and $f^{(n)}$ is piecewise $C^2$ across a
partition $a = t_0 < t_1 < \dots < t_M = b$, then there exists $C_0 > 0$ such that
$\|\mathcal{F}\{f\}(\omega)\| \le C_0 |\omega|^{-(n + 2)}$ for all $\omega \ne 0$. -/
theorem fourier_decay_of_piecewise_smooth {a b : ℝ} (hab : a < b) (n : ℕ) {f : ℝ → ℝ}
    (hf_supp : Function.support f ⊆ Set.Icc a b) (hf_cd : ContDiff ℝ n f)
    (hfa : ∀ k ≤ n, iteratedDeriv k f a = 0) (hfb : ∀ k ≤ n, iteratedDeriv k f b = 0)
    (M : ℕ) (t : Fin (M + 1) → ℝ) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (htM : t (Fin.last M) = b)
    (hpiece : ∀ j : Fin M, ∃ (g g' g'' : ℝ → ℝ),
      Set.EqOn (iteratedDeriv n f) g (Set.Ioo (t j.castSucc) (t j.succ)) ∧
      (∀ x ∈ Set.Icc (t j.castSucc) (t j.succ), HasDerivAt g (g' x) x) ∧
      (∀ x ∈ Set.Icc (t j.castSucc) (t j.succ), HasDerivAt g' (g'' x) x) ∧
      ContinuousOn g'' (Set.Icc (t j.castSucc) (t j.succ))) :
    ∃ C_0 > 0, ∀ ω : ℝ, ω ≠ 0 →
      ‖∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ)‖ ≤
        C_0 * |ω| ^ (-(n + 2 : ℝ)) := by
  choose g g' g'' h_eq h_dg h_dg' h_cont using hpiece
  have hpiece_eq : ∀ (j : Fin M) (x : ℝ), x ∈ Set.Icc (t j.castSucc) (t j.succ) →
      iteratedDeriv n f x = g j x := fun j x hx ↦
    Set.EqOn.of_subset_closure (h_eq j) (hf_cd.continuous_iteratedDeriv n le_rfl).continuousOn
      (fun y hy ↦ (h_dg j y hy).continuousAt.continuousWithinAt) Set.Ioo_subset_Icc_self
      ((closure_Ioo (ht_mono (Fin.castSucc_lt_succ (i := j))).ne) ▸ subset_rfl) hx
  have hnonneg : ∀ j : Fin M, 0 ≤ ∫ x in (t j.castSucc)..(t j.succ), |g'' j x| := fun j ↦
    intervalIntegral.integral_nonneg (ht_mono (Fin.castSucc_lt_succ (i := j))).le fun _ _ ↦
      abs_nonneg _
  let C_0 : ℝ := 1 + ∑ j : Fin M,
    (|g' j (t j.succ)| + |g' j (t j.castSucc)| + ∫ x in (t j.castSucc)..(t j.succ), |g'' j x|)
  have hC0_pos : 0 < C_0 := by
    have hnn : 0 ≤ ∑ j : Fin M, (|g' j (t j.succ)| + |g' j (t j.castSucc)| +
        ∫ x in (t j.castSucc)..(t j.succ), |g'' j x|) :=
      Finset.sum_nonneg fun j _ ↦ by have := hnonneg j; positivity
    linarith
  refine ⟨C_0, hC0_pos, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))‖ = 1 := fun x ↦ by
    have hre : (-Complex.I * (ω : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint_ab : ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ) =
      ∫ x in a..b, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc a b
    · simp [indicator_of_mem hx]
    · have hfx : f x = 0 := by
        by_contra hne; exact hx (hf_supp (Function.mem_support.mpr hne))
      simp [indicator_of_notMem hx, hfx]
  rw [hint_ab, intervalIntegral_cexp_mul_iteratedDeriv hab.le hω n hf_cd hfa hfb, ← ht0, ← htM]
  have hcont_φ : Continuous (fun x : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * ((iteratedDeriv n f x : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (hf_cd.continuous_iteratedDeriv n le_rfl))
  have hpart := intervalIntegral_sum_partition hcont_φ M t
  have hibp_piece : ∀ j : Fin M,
      ∫ x in (t j.castSucc)..(t j.succ),
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * ((iteratedDeriv n f x : ℝ) : ℂ) =
      (Complex.I * (ω : ℂ))⁻¹ * ((Complex.I * (ω : ℂ))⁻¹ *
        ((∫ x in (t j.castSucc)..(t j.succ),
            Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (g'' j x : ℂ)) -
          (Complex.exp (-Complex.I * (ω : ℂ) * (t j.succ : ℂ)) * (g' j (t j.succ) : ℂ) -
            Complex.exp (-Complex.I * (ω : ℂ) * (t j.castSucc : ℂ)) *
              (g' j (t j.castSucc) : ℂ))) -
        (Complex.exp (-Complex.I * (ω : ℂ) * (t j.succ : ℂ)) *
            ((iteratedDeriv n f (t j.succ) : ℝ) : ℂ) -
          Complex.exp (-Complex.I * (ω : ℂ) * (t j.castSucc : ℂ)) *
            ((iteratedDeriv n f (t j.castSucc) : ℝ) : ℂ))) := fun j ↦ by
    have hle := (ht_mono (Fin.castSucc_lt_succ (i := j))).le
    rw [intervalIntegral.integral_congr (fun x hx ↦ by rw [hpiece_eq j x ((uIcc_of_le hle) ▸ hx)]),
      intervalIntegral_cexp_mul_deriv_Icc hle hω (h_dg j)
        (fun x hx ↦ (h_dg' j x hx).continuousAt.continuousWithinAt),
      intervalIntegral_cexp_mul_deriv_Icc hle hω (h_dg' j) (h_cont j),
      hpiece_eq j (t j.succ) (right_mem_Icc.mpr hle),
      hpiece_eq j (t j.castSucc) (left_mem_Icc.mpr hle)]
  have htele : ∑ j : Fin M,
      (Complex.exp (-Complex.I * (ω : ℂ) * (t j.succ : ℂ)) *
          ((iteratedDeriv n f (t j.succ) : ℝ) : ℂ) -
        Complex.exp (-Complex.I * (ω : ℂ) * (t j.castSucc : ℂ)) *
          ((iteratedDeriv n f (t j.castSucc) : ℝ) : ℂ)) = 0 := by
    rw [fin_sum_sub_succ M (fun k : Fin (M + 1) ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (t k : ℂ)) * ((iteratedDeriv n f (t k) : ℝ) : ℂ)),
      htM, ht0, hfb n le_rfl, hfa n le_rfl]; simp
  have hsum_rew : ∫ x in (t 0)..(t (Fin.last M)),
      Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * ((iteratedDeriv n f x : ℝ) : ℂ) =
      (Complex.I * (ω : ℂ))⁻¹ * ((Complex.I * (ω : ℂ))⁻¹ * ∑ j : Fin M,
        ((∫ x in (t j.castSucc)..(t j.succ),
            Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (g'' j x : ℂ)) -
          (Complex.exp (-Complex.I * (ω : ℂ) * (t j.succ : ℂ)) * (g' j (t j.succ) : ℂ) -
            Complex.exp (-Complex.I * (ω : ℂ) * (t j.castSucc : ℂ)) *
              (g' j (t j.castSucc) : ℂ)))) := by
    convert hpart using 1
    simp_rw [hibp_piece]
    symm
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, htele, sub_zero,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hsum_rew]
  have hnorm_c : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, hnorm_c]
  have hrpow : (|ω| ^ n)⁻¹ * (|ω|⁻¹ * |ω|⁻¹) = |ω| ^ (-(n + 2 : ℝ)) := by
    rw [show -(n + 2 : ℝ) = -((n + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hω_pos.le, Real.rpow_natCast, pow_add, pow_two]; ring
  rw [← mul_assoc (|ω|⁻¹), ← mul_assoc ((|ω| ^ n)⁻¹), hrpow, mul_comm (|ω| ^ (-(n + 2 : ℝ)))]
  gcongr
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ ?_).trans (by dsimp only [C_0]; linarith))
  have hle := (ht_mono (Fin.castSucc_lt_succ (i := j))).le
  have hint_eq : ∫ x in (t j.castSucc)..(t j.succ),
      ‖Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (g'' j x : ℂ)‖ =
      ∫ x in (t j.castSucc)..(t j.succ), |g'' j x| :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real, Real.norm_eq_abs]
  conv_lhs => rw [intervalIntegral.integral_of_le hle]
  have htri : ‖(∫ x in Set.Ioc (t j.castSucc) (t j.succ),
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (g'' j x : ℂ)) -
      (Complex.exp (-Complex.I * (ω : ℂ) * (t j.succ : ℂ)) * (g' j (t j.succ) : ℂ) -
        Complex.exp (-Complex.I * (ω : ℂ) * (t j.castSucc : ℂ)) *
          (g' j (t j.castSucc) : ℂ))‖ ≤
      ‖∫ x in Set.Ioc (t j.castSucc) (t j.succ),
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (g'' j x : ℂ)‖ +
      (‖Complex.exp (-Complex.I * (ω : ℂ) * (t j.succ : ℂ)) * (g' j (t j.succ) : ℂ)‖ +
        ‖Complex.exp (-Complex.I * (ω : ℂ) * (t j.castSucc : ℂ)) *
          (g' j (t j.castSucc) : ℂ)‖) :=
    (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
  refine htri.trans ?_
  rw [norm_mul, norm_mul, hnorm_exp, hnorm_exp, one_mul, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hni := (norm_integral_le_integral_norm _).trans_eq
    ((intervalIntegral.integral_of_le hle).symm.trans hint_eq)
  calc ‖∫ x in Set.Ioc (t j.castSucc) (t j.succ),
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (g'' j x : ℂ)‖ +
      (|g' j (t j.succ)| + |g' j (t j.castSucc)|)
      ≤ (∫ x in (t j.castSucc)..(t j.succ), |g'' j x|) +
        (|g' j (t j.succ)| + |g' j (t j.castSucc)|) := add_le_add_left hni _
    _ = |g' j (t j.succ)| + |g' j (t j.castSucc)| +
        ∫ x in (t j.castSucc)..(t j.succ), |g'' j x| := by ring

/-! ### 3. Theorem 1: Frequency-Domain and Nodal $O(h^N)$ Convergence -/

/-- **Theorem 1a (Frequency-domain error bound, Eq. (54) of `arXiv:2108.03772v1`)**: if
$|\mathrm{sinc}(x / 2)^\alpha \tilde{G}(x) - 1| \le C_{\mathrm{flat}} |x|^N$ on $[-\pi, \pi]$ and
$|\tilde{G}(x)| \le M_G$ on $\mathbb{R}$, then there exists $C_1 > 0$ such that for all $h > 0$,
$\omega \in \mathbb{R}$, and $\tilde{f}(\omega) \in \mathbb{C}$,
$$\left\|\bigl(|\omega\,\mathrm{sinc}(\omega h / 2)|^\alpha \tilde{G}(\omega h) -
  |\omega|^\alpha\bigr)\,\tilde{f}(\omega)\right\| \le
  C_1 |\omega|^{\alpha + N} h^N \|\tilde{f}(\omega)\|.$$ -/
theorem rieszApprox_freq_error_bound {α : ℝ} (hα0 : 0 < α)
    {N : ℕ} {C_flat M_G : ℝ} (hC_flat : 0 ≤ C_flat) (hM_G : 0 ≤ M_G)
    {tildeG : ℝ → ℝ}
    (hflat : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.sinc (x / 2) ^ α * tildeG x - 1| ≤ C_flat * |x| ^ N)
    (hbdd : ∀ x : ℝ, |tildeG x| ≤ M_G) :
    ∃ C_1 > 0, ∀ {h : ℝ}, 0 < h → ∀ (ω : ℝ) (tildeF : ℂ),
      ‖((|ω * Real.sinc (ω * h / 2)| ^ α * tildeG (ω * h) - |ω| ^ α : ℝ) : ℂ) * tildeF‖ ≤
        C_1 * |ω| ^ (α + (N : ℝ)) * h ^ N * ‖tildeF‖ := by
  let C_1 : ℝ := max C_flat ((M_G + 1) / Real.pi ^ N) + 1
  have hC1_pos : 0 < C_1 := add_pos_of_nonneg_of_pos (le_max_of_le_left hC_flat) zero_lt_one
  refine ⟨C_1, hC1_pos, fun {h} hh ω tildeF ↦ ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp [Real.zero_rpow hα0.ne', Real.zero_rpow (by positivity : α + (N : ℝ) ≠ 0)]
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  set x : ℝ := ω * h
  have habs_split : |ω * Real.sinc (x / 2)| ^ α = |ω| ^ α * |Real.sinc (x / 2)| ^ α := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hpow_split : |ω| ^ (α + (N : ℝ)) * h ^ N = |ω| ^ α * |x| ^ N := by
    rw [Real.rpow_add hω_pos, Real.rpow_natCast]; dsimp only [x]
    rw [abs_mul, abs_of_pos hh, mul_pow]; ring
  have hcore : |(|ω * Real.sinc (x / 2)| ^ α * tildeG x - |ω| ^ α)| ≤
      C_1 * (|ω| ^ α * |x| ^ N) := by
    rw [habs_split, show |ω| ^ α * |Real.sinc (x / 2)| ^ α * tildeG x - |ω| ^ α =
        |ω| ^ α * (|Real.sinc (x / 2)| ^ α * tildeG x - 1) by ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hω_pos α),
      show C_1 * (|ω| ^ α * |x| ^ N) = |ω| ^ α * (C_1 * |x| ^ N) by ring]
    gcongr
    by_cases hx : x ∈ Set.Icc (-Real.pi) Real.pi
    · have hsinc_nn : 0 ≤ Real.sinc (x / 2) := (Real.sinc_pos (by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [abs_le.mpr hx, Real.pi_pos])).le
      rw [abs_of_nonneg hsinc_nn]
      exact (hflat x hx).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (by linarith)) (pow_nonneg (abs_nonneg x) N))
    · have hpi_lt : Real.pi < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1 | h2
        · rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
        · rw [abs_of_pos (Real.pi_pos.trans h2)]; exact h2
      have hsinc_pow := Real.rpow_le_one (abs_nonneg (Real.sinc (x / 2)))
        (Real.abs_sinc_le_one _) hα0.le
      have htri : |(|Real.sinc (x / 2)| ^ α * tildeG x - 1)| ≤ M_G + 1 := by
        calc |(|Real.sinc (x / 2)| ^ α * tildeG x - 1)|
            ≤ |(|Real.sinc (x / 2)| ^ α * tildeG x)| + 1 := by
                simpa using norm_sub_le (|Real.sinc (x / 2)| ^ α * tildeG x) 1
          _ = |Real.sinc (x / 2)| ^ α * |tildeG x| + 1 := by
                rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          _ ≤ 1 * M_G + 1 := by gcongr; exact hbdd x
          _ = M_G + 1 := by ring
      calc |(|Real.sinc (x / 2)| ^ α * tildeG x - 1)| ≤ M_G + 1 := htri
        _ ≤ (M_G + 1) * (|x| / Real.pi) ^ N := by
            simpa using mul_le_mul_of_nonneg_left
              (one_le_pow₀ ((one_le_div Real.pi_pos).mpr hpi_lt.le)) (by linarith)
        _ = ((M_G + 1) / Real.pi ^ N) * |x| ^ N := by rw [div_pow]; ring
        _ ≤ C_1 * |x| ^ N := by gcongr; exact (le_max_right _ _).trans (by linarith)
  calc |(|ω * Real.sinc (x / 2)| ^ α * tildeG x - |ω| ^ α)| * ‖tildeF‖
      ≤ (C_1 * (|ω| ^ α * |x| ^ N)) * ‖tildeF‖ := by gcongr
    _ = C_1 * |ω| ^ (α + (N : ℝ)) * h ^ N * ‖tildeF‖ := by rw [← hpow_split]; ring

private lemma integrable_rpow_neg_abs {γ : ℝ} (hγ : 1 < γ) :
    Integrable (fun ω : ℝ ↦ (1 + |ω|) ^ (-γ)) := by
  have hpos : IntegrableOn (fun ω : ℝ ↦ (1 + ω) ^ (-γ)) (Set.Ioi 0) := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (a := -γ) (c := 0) (m := 1)
      (by linarith) (by norm_num)
  rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (hpos.congr_fun (fun ω hω ↦ by simp [abs_of_pos (mem_Ioi.mp hω)]) measurableSet_Ioi)⟩
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have hneg := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0) |>.mpr hpos
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
  rw [hpre] at hneg
  exact hneg.congr_fun (fun ω hω ↦ by simp [abs_of_neg (mem_Iio.mp hω)]) measurableSet_Iio

private lemma integrable_rpow_mul_decay {p C_f β : ℝ} (hp : 0 ≤ p) (_hCf : 0 ≤ C_f)
    (hβ : p + 1 < β) {F : ℝ → ℂ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_dec : ∀ ω : ℝ, ‖F ω‖ ≤ C_f * (1 + |ω|) ^ (-β)) :
    Integrable (fun ω : ℝ ↦ ((|ω| ^ p : ℝ) : ℂ) * F ω) := by
  refine (((integrable_rpow_neg_abs (by linarith : 1 < β - p)).const_mul C_f).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hF_meas)
    (Eventually.of_forall fun ω ↦ ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h1 := Real.rpow_le_rpow (abs_nonneg ω) (by linarith : |ω| ≤ 1 + |ω|) hp
  calc |ω| ^ p * ‖F ω‖ ≤ (1 + |ω|) ^ p * (C_f * (1 + |ω|) ^ (-β)) :=
        mul_le_mul h1 (hF_dec ω) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
    _ = C_f * (1 + |ω|) ^ (-(β - p)) := by
        rw [show (1 + |ω|) ^ p * (C_f * (1 + |ω|) ^ (-β)) =
            C_f * ((1 + |ω|) ^ p * (1 + |ω|) ^ (-β)) by ring,
          ← Real.rpow_add (by positivity : 0 < 1 + |ω|)]; congr 2; ring

private lemma fourierInv_two_pi {G H : ℝ → ℂ} (hG_cont : Continuous G) (hG_int : Integrable G)
    (hFG_int : Integrable (𝓕 G)) (hFH : ∀ ξ : ℝ, 𝓕 G ξ = H (2 * Real.pi * ξ)) (y : ℝ) :
    G y = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) * H ω := by
  have hy := congr_fun (hG_cont.fourierInv_fourier_eq hG_int hFG_int) y
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hy
  have hscale := Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) * H ω) (2 * Real.pi)
  rw [Complex.real_smul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hscale
  rw [← hy, ← hscale]; congr 1
  ext ξ; rw [hFH ξ, smul_eq_mul]; congr 2; push_cast; ring

private lemma iteratedDeriv_ofReal_eq (g : ℝ → ℝ) :
    ∀ (m : ℕ), ContDiff ℝ m g → ∀ y : ℝ,
      iteratedDeriv m (fun z : ℝ ↦ (g z : ℂ)) y = ((iteratedDeriv m g y : ℝ) : ℂ)
  | 0, _, y => by simp
  | k + 1, hg, y => by
      have hk : k ≤ k + 1 := Nat.le_succ k
      have hd : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g y) y := by
        have h := ((hg.differentiable_iteratedDeriv k
          (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt (x := y)).hasDerivAt
        rwa [← iteratedDeriv_succ] at h
      rw [iteratedDeriv_succ,
        funext (iteratedDeriv_ofReal_eq g k (hg.of_le (by exact_mod_cast hk)))]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd).deriv

private lemma iteratedDeriv_vanish_nonpos {F : ℝ → ℂ} (hF : ∀ y ≤ (0 : ℝ), F y = 0) :
    ∀ k : ℕ, ∀ y ≤ (0 : ℝ), iteratedDeriv k F y = 0
  | 0, y, hy => by simpa using hF y hy
  | k + 1, y, hy => by
      rw [iteratedDeriv_succ]
      have ih := iteratedDeriv_vanish_nonpos hF k
      rcases lt_or_eq_of_le hy with hlt | rfl
      · have hev : iteratedDeriv k F =ᶠ[𝓝 y] 0 := by
          filter_upwards [Iio_mem_nhds hlt] with u hu using ih u (mem_Iio.mp hu).le
        rw [hev.deriv_eq]; simp
      · by_cases hd : DifferentiableAt ℝ (iteratedDeriv k F) 0
        · have h1 : HasDerivWithinAt (iteratedDeriv k F)
              (deriv (iteratedDeriv k F) 0) (Set.Iio 0) 0 := hd.hasDerivAt.hasDerivWithinAt
          have h2 : HasDerivWithinAt (iteratedDeriv k F) 0 (Set.Iio 0) 0 :=
            (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℂ)).congr
              (fun u hu ↦ ih u (mem_Iio.mp hu).le) (ih 0 le_rfl)
          have hlin := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq h1 h2
          simpa using congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hlin
        · exact deriv_zero_of_not_differentiableAt hd

private lemma continuous_and_integrable_rlDeriv_of_Ioo {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) {g0 : ℝ → ℂ}
    (hg_cd : ContDiff ℝ 2 g0) (hg_supp : Function.support g0 ⊆ Set.Ioo 0 1) :
    Continuous (riemannLiouvilleDerivOrder (Nat.ceil α) α 0 g0) ∧
      Integrable (riemannLiouvilleDerivOrder (Nat.ceil α) α 0 g0) := by
  set m : ℕ := Nat.ceil α
  obtain ⟨hm1, hm2, hα_lo, hα_hi⟩ : 1 ≤ m ∧ m ≤ 2 ∧ (m : ℝ) - 1 < α ∧ α < (m : ℝ) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · rw [show m = 1 from (Nat.ceil_eq_iff (by norm_num)).mpr
        ⟨by simpa using hα0, by simpa using hlt.le⟩]; norm_num; exact ⟨hα0, hlt⟩
    · rw [show m = 2 from (Nat.ceil_eq_iff (by norm_num)).mpr
        ⟨by simpa using hgt, by simpa using hα2.le⟩]; norm_num; exact ⟨hgt, hα2⟩
  set γ : ℝ := (m : ℝ) - α
  have hγ : 0 < γ := sub_pos.mpr hα_hi
  have hvan : ∀ k ≤ 2, ∀ x ∉ Set.Ioo (0 : ℝ) 1, iteratedDeriv k g0 x = 0 := by
    intro k hk x hx
    have hcont := hg_cd.continuous_iteratedDeriv k (by exact_mod_cast hk)
    have hlt : ∀ t < (0 : ℝ), iteratedDeriv k g0 t = 0 := fun t ht ↦ by
      have hev : g0 =ᶠ[𝓝 t] 0 := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        by_contra hne; exact (hg_supp (Function.mem_support.mpr hne)).1.not_gt hu
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
    have hgt : ∀ t > (1 : ℝ), iteratedDeriv k g0 t = 0 := fun t ht ↦ by
      have hev : g0 =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        by_contra hne; exact (hg_supp (Function.mem_support.mpr hne)).2.not_gt hu
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
    have hx' : x ≤ 0 ∨ 1 ≤ x := by
      by_contra h; push Not at h; exact hx ⟨h.1, h.2⟩
    rcases hx' with hle | hge
    · rcases lt_or_eq_of_le hle with hlt0 | rfl
      · exact hlt x hlt0
      · exact tendsto_nhds_unique hcont.continuousWithinAt (tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with t ht using (hlt t (mem_Iio.mp ht)).symm))
    · rcases lt_or_eq_of_le hge with hgt1 | rfl
      · exact hgt x hgt1
      · exact tendsto_nhds_unique hcont.continuousWithinAt (tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with t ht using (hgt t (mem_Ioi.mp ht)).symm))
  have hL_eq : riemannLiouvilleDerivOrder m α 0 g0 =
      riemannLiouvilleIntegral γ 0 (iteratedDeriv m g0) := by
    ext x; rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [riemannLiouvilleIntegral_of_le hlt.le, riemannLiouvilleDerivOrder_def]
      exact iteratedDeriv_vanish_nonpos (fun y hy ↦ riemannLiouvilleIntegral_of_le hy g0) m x hlt.le
    · rw [riemannLiouvilleIntegral_of_le le_rfl, riemannLiouvilleDerivOrder_def]
      exact iteratedDeriv_vanish_nonpos (fun y hy ↦ riemannLiouvilleIntegral_of_le hy g0) m 0 le_rfl
    · rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero hm1 hα_lo hα_hi
        hgt (hg_cd.of_le (by exact_mod_cast hm2)) fun k hk ↦
          hvan k (le_of_lt (hk.trans_le hm2)) 0 (by simp), caputoDerivOrder_def]
  rw [hL_eq]
  have hgm_cont := hg_cd.continuous_iteratedDeriv m (by exact_mod_cast hm2)
  have hcont : Continuous (riemannLiouvilleIntegral γ 0 (iteratedDeriv m g0)) := by
    rw [continuous_iff_continuousAt]; intro x
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hlt] with y hy using
        (riemannLiouvilleIntegral_of_le (mem_Iio.mp hy).le _).symm
    · have hleft : ContinuousWithinAt
          (riemannLiouvilleIntegral γ 0 (iteratedDeriv m g0)) (Set.Iic 0) 0 :=
        continuousWithinAt_const.congr
          (fun y hy ↦ riemannLiouvilleIntegral_of_le hy _) (riemannLiouvilleIntegral_of_le le_rfl _)
      have hright : ContinuousWithinAt
          (riemannLiouvilleIntegral γ 0 (iteratedDeriv m g0)) (Set.Ici 0) 0 :=
        ((continuousOn_riemannLiouvilleIntegral hγ zero_le_one hgm_cont.continuousOn) 0
          (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
      rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      exact hleft.union hright
    · exact ((continuousOn_riemannLiouvilleIntegral hγ (by linarith : (0 : ℝ) ≤ x + 1)
        hgm_cont.continuousOn).continuousAt (Icc_mem_nhds hgt (by linarith)))
  refine ⟨hcont, ?_⟩
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨integrableOn_zero.congr_fun (fun x hx ↦ (riemannLiouvilleIntegral_of_le hx _).symm)
    measurableSet_Iic, ?_⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2), integrableOn_union]
  refine ⟨(hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self, ?_⟩
  have hG := Real.Gamma_pos_of_pos hγ
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cd.continuous.continuousOn (s := Set.Icc 0 1))
  have hM0_nn : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 (left_mem_Icc.mpr zero_le_one))
  have hibp : ∀ (y : ℝ) (_ : 2 < y) (p : ℝ) (h h' : ℝ → ℂ),
      (∀ t : ℝ, HasDerivAt h (h' t) t) → Continuous h' → h 0 = 0 → h 1 = 0 →
      ∫ t in (0 : ℝ)..1, (((y - t) ^ p : ℝ) : ℂ) * h' t =
        (p : ℂ) * ∫ t in (0 : ℝ)..1, (((y - t) ^ (p - 1) : ℝ) : ℂ) * h t := by
    intro y hy p h h' hh_d hh'_c h0 h1
    let ψ : ℝ → ℂ := fun t ↦ (((y - t) ^ p : ℝ) : ℂ)
    let ψ' : ℝ → ℂ := fun t ↦ ((-p * (y - t) ^ (p - 1) : ℝ) : ℂ)
    have hψ_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hbase : HasDerivAt (fun s : ℝ ↦ y - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub y
      have hrpow := hbase.rpow_const (p := p) (Or.inl (by linarith [ht.2] : y - t ≠ 0))
      have hcomp : HasDerivAt ψ (ψ' t) t := by
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hrpow
        exact hc.congr_deriv (by dsimp only [ψ', Complex.ofRealCLM_apply]; congr 1; ring)
      exact hcomp
    have hcp' : ContinuousOn ψ' (Set.Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun t ht ↦ Or.inl (by dsimp; rw [Set.mem_Icc] at ht; linarith [ht.2])))
    have hres := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
      (fun t ht ↦ hψ_d t
        (by rw [Set.uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self (by simpa using ht)))
      (fun t _ ↦ hh_d t)
      (hcp'.intervalIntegrable_of_Icc zero_le_one)
      (hh'_c.intervalIntegrable 0 1)
    rw [h0, h1, mul_zero, mul_zero, sub_self, zero_sub] at hres
    rw [show ∫ t in (0 : ℝ)..1, ψ' t * h t =
        -(p : ℂ) * ∫ t in (0 : ℝ)..1, (((y - t) ^ (p - 1) : ℝ) : ℂ) * h t by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [ψ']; push_cast; ring] at hres
    rw [neg_mul, neg_neg] at hres; exact hres
  refine ((integrableOn_add_rpow_Ioi_of_lt (a := -1 - α) (c := 2) (m := -1)
    (by linarith) (by norm_num)).const_mul
    ((Real.Gamma γ)⁻¹ * (|γ - 1| + 1) * (|γ - 2| + 1) * M0)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 2 < y)
  have hq_bound : ∀ q : ℝ, q = -1 - α →
      ‖∫ t in (0 : ℝ)..1, (((y - t) ^ q : ℝ) : ℂ) * g0 t‖ ≤ M0 * (y - 1) ^ (-1 - α) := by
    intro q hq; rw [intervalIntegral.integral_of_le zero_le_one]
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (f := fun t : ℝ ↦ ‖(((y - t) ^ q : ℝ) : ℂ) * g0 t‖)
        (g := fun _ : ℝ ↦ M0 * (y - 1) ^ (-1 - α)) ?_
        (integrableOn_const (hs := by simp)) measurableSet_Ioc fun t ht ↦ ?_).trans_eq (by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_smul]))
    · exact (((Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun s hs ↦ Or.inl (by dsimp; rw [Set.mem_Icc] at hs; linarith [hs.2]))).mul
        hg_cd.continuous.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
    · have ht1 : t ≤ 1 := (Set.mem_Ioc.mp ht).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), hq]
      have hpow := Real.rpow_le_rpow_of_nonpos
        (by linarith : 0 < y - 1) (by linarith : y - 1 ≤ y - t) (by linarith : -1 - α ≤ 0)
      calc (y - t) ^ (-1 - α) * ‖g0 t‖ ≤ (y - 1) ^ (-1 - α) * M0 :=
            mul_le_mul hpow (hM0 t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
              (Real.rpow_nonneg (by linarith) _)
        _ = M0 * (y - 1) ^ (-1 - α) := by ring
  have hrew01 : riemannLiouvilleIntegral γ 0 (iteratedDeriv m g0) y =
      ((Real.Gamma γ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..1, (((y - t) ^ (γ - 1) : ℝ) : ℂ) * iteratedDeriv m g0 t := by
    have hint01 : IntervalIntegrable
        (fun t : ℝ ↦ ((y - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m g0 t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact (((continuousOn_const.sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (by dsimp; rw [Set.mem_Icc] at ht; linarith [ht.2])).div_const
          (Real.Gamma γ)).smul hgm_cont.continuousOn |>.integrableOn_Icc
    have hint1y : IntervalIntegrable
        (fun t : ℝ ↦ ((y - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m g0 t) volume 1 y := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      rw [hvan m hm2 t (fun h ↦ ht.1.not_gt h.2), smul_zero]
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ y),
      ← intervalIntegral.integral_add_adjacent_intervals hint01 hint1y,
      show ∫ t in (1 : ℝ)..y, ((y - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m g0 t = 0 by
        rw [intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ y)]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          rw [hvan m hm2 t (fun h ↦ ht.1.not_gt h.2), smul_zero],
      add_zero, show (fun t : ℝ ↦ ((y - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m g0 t) =
        fun t : ℝ ↦ ((Real.Gamma γ)⁻¹ : ℂ) *
          ((((y - t) ^ (γ - 1) : ℝ) : ℂ) * iteratedDeriv m g0 t) from
        funext fun t ↦ by rw [Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv]; ring,
      intervalIntegral.integral_const_mul]
  rw [hrew01, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hG.le,
    show y + -1 = y - 1 by ring]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hm_eq : m = 1 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hα0, by simpa using hlt.le⟩
    have hm_c : m = 1 := hm_eq
    rw [hm_c]; simp_rw [iteratedDeriv_one]
    rw [hibp y hy (γ - 1) g0 (deriv g0)
      (fun t ↦ (hg_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (by simpa [iteratedDeriv_one] using hg_cd.continuous_iteratedDeriv 1 (by norm_num))
      (hvan 0 (by omega) 0 (by simp)) (hvan 0 (by omega) 1 (by simp)),
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := hq_bound (γ - 1 - 1) (by dsimp [γ]; rw [hm_eq]; push_cast; ring)
    have hb2 : ‖∫ t in (0 : ℝ)..1, (((y - t) ^ (γ - 1 - 1) : ℝ) : ℂ) * g0 t‖ ≤
        (|γ - 2| + 1) * (M0 * (y - 1) ^ (-1 - α)) :=
      hb.trans (le_mul_of_one_le_left
        (mul_nonneg hM0_nn (Real.rpow_nonneg (by linarith) _))
        (by linarith [abs_nonneg (γ - 2)]))
    calc (Real.Gamma γ)⁻¹ * (|γ - 1| * _)
        ≤ (Real.Gamma γ)⁻¹ * ((|γ - 1| + 1) * ((|γ - 2| + 1) * (M0 * (y - 1) ^ (-1 - α)))) := by
            gcongr; linarith
      _ = ((Real.Gamma γ)⁻¹ * (|γ - 1| + 1) * (|γ - 2| + 1) * M0) * (y - 1) ^ (-1 - α) := by ring
  · have hm_eq : m = 2 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hgt, by simpa using hα2.le⟩
    have hm_c : m = 2 := hm_eq
    rw [hm_c, hibp y hy (γ - 1) (deriv g0) (iteratedDeriv 2 g0)
      (fun t ↦ by
        rw [← iteratedDeriv_one]; simpa [iteratedDeriv_succ] using
          ((hg_cd.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt).hasDerivAt)
      (hg_cd.continuous_iteratedDeriv 2 le_rfl)
      (by simpa [iteratedDeriv_one] using hvan 1 (by omega) 0 (by simp))
      (by simpa [iteratedDeriv_one] using hvan 1 (by omega) 1 (by simp)),
      hibp y hy (γ - 1 - 1) g0 (deriv g0)
      (fun t ↦ (hg_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (by simpa [iteratedDeriv_one] using hg_cd.continuous_iteratedDeriv 1 (by norm_num))
      (hvan 0 (by omega) 0 (by simp)) (hvan 0 (by omega) 1 (by simp)),
      show γ - 1 - 1 = γ - 2 by ring]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := hq_bound (γ - 2 - 1) (by dsimp [γ]; rw [hm_eq]; push_cast; ring)
    calc (Real.Gamma γ)⁻¹ * (|γ - 1| * (|γ - 2| * _))
        ≤ (Real.Gamma γ)⁻¹ * ((|γ - 1| + 1) * ((|γ - 2| + 1) * (M0 * (y - 1) ^ (-1 - α)))) := by
            gcongr <;> linarith
      _ = ((Real.Gamma γ)⁻¹ * (|γ - 1| + 1) * (|γ - 2| + 1) * M0) * (y - 1) ^ (-1 - α) := by ring

/-- **Theorem 1b ($O(h^N)$ interior nodal convergence, Eq. (51) of `arXiv:2108.03772v1`)**: for
$0 < \alpha < 2$ ($\alpha \ne 1$), $N \ge 2$, a filter $g$ flat to order $N$, and $f \in
C^2(\mathbb{R})$ supported in $(0, 1)$ with Fourier decay $|\tilde{f}(\omega)| \le C_f (1 +
|\omega|)^{-\beta}$ for some $\beta > \alpha + N + 1$, there exists $C_0 > 0$ such that for all
$0 < h \le 1$ and every interior grid point $x_n = n h \in (0, 1)$,
$$\left|-\sum_{m \in \mathbb{Z}} K_{\mathrm{filt}}(n - m) f(m h) -
  (\mathcal{R}_{0, 1}^\alpha f)(n h)\right| \le C_0 h^N.$$ -/
theorem rieszApprox_nodal_convergence {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    {N : ℕ} (N_h : ℕ) (g : Fin (N_h + 1) → ℝ)
    {C_flat M_G : ℝ} (hC_flat : 0 ≤ C_flat) (hM_G : 0 ≤ M_G)
    (hflat : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.sinc (x / 2) ^ α * filterResponse g x - 1| ≤ C_flat * |x| ^ N)
    (hbdd : ∀ x : ℝ, |filterResponse g x| ≤ M_G)
    {f : ℝ → ℝ} (hf_supp : Function.support f ⊆ Set.Ioo 0 1) (hf_cd : ContDiff ℝ 2 f)
    {C_f β : ℝ} (hCf : 0 ≤ C_f) (hβ : α + (N : ℝ) + 1 < β)
    (hf_decay : ∀ ω : ℝ,
      ‖∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (f x : ℂ)‖ ≤
        C_f * (1 + |ω|) ^ (-β)) :
    ∃ C_0 > 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ n : ℤ, (n : ℝ) * h ∈ Set.Ioo 0 1 →
      |-∑' m : ℤ, filteredRieszKernel α h N_h g (n - m) * f ((m : ℝ) * h) -
        MeasureTheory.rieszDeriv 0 1 α f ((n : ℝ) * h)| ≤ C_0 * h ^ N := by
  obtain ⟨C_1, hC1_pos, hfreq⟩ := rieszApprox_freq_error_bound hα0 hC_flat hM_G hflat hbdd
  let fc : ℝ → ℂ := fun x ↦ (f x : ℂ)
  let tildeF : ℝ → ℂ := fun ω ↦ ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * fc x
  have hfc_cd : ContDiff ℝ 2 fc := Complex.ofRealCLM.contDiff.comp hf_cd
  have hfc_supp : Function.support fc ⊆ Set.Ioo 0 1 := fun x hx ↦
    hf_supp (Function.mem_support.mpr fun h0 ↦ hx (by simp [fc, h0]))
  have hfc_int : Integrable fc := hfc_cd.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (hfc_supp.trans Set.Ioo_subset_Icc_self))
  have htildeF_cont : Continuous tildeF := by
    refine continuous_of_dominated (fun ω ↦ (by fun_prop))
      (fun ω ↦ Eventually.of_forall fun x ↦ ?_) hfc_int.norm
      (Eventually.of_forall fun x ↦ by fun_prop)
    have hre : (-Complex.I * (ω : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
  have htildeF_int : Integrable tildeF :=
    ((integrable_rpow_neg_abs (by linarith)).const_mul C_f).mono'
      htildeF_cont.aestronglyMeasurable (Eventually.of_forall fun ω ↦ hf_decay ω)
  have hFourier_fc : ∀ ξ : ℝ, 𝓕 fc ξ = tildeF (2 * Real.pi * ξ) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring)
  have hfc_inv := fourierInv_two_pi (H := tildeF) hfc_cd.continuous hfc_int
    ((show 𝓕 fc = fun ξ ↦ tildeF (2 * Real.pi * ξ) from funext hFourier_fc) ▸
      htildeF_int.comp_mul_left' (by positivity)) hFourier_fc
  set m : ℕ := Nat.ceil α
  let R_op : ℝ → ℂ := fun y ↦ ((MeasureTheory.rieszConstant α : ℝ) : ℂ) *
    (riemannLiouvilleDerivOrder m α 0 fc y + riemannLiouvilleDerivRightOrder m α 1 fc y)
  have hfc_ref_supp :
      Function.support (fun s : ℝ ↦ fc (0 + 1 - s)) ⊆ Set.Ioo 0 1 := fun s hs ↦ by
    have hm := hfc_supp (Function.mem_support.mpr hs)
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  obtain ⟨hL_cont, hL_int⟩ := continuous_and_integrable_rlDeriv_of_Ioo hα0 hα2 hα1 hfc_cd hfc_supp
  obtain ⟨hR_cont0, hR_int0⟩ := continuous_and_integrable_rlDeriv_of_Ioo hα0 hα2 hα1
    (hfc_cd.comp (contDiff_const.sub contDiff_id)) hfc_ref_supp
  have hR_eq_ref : riemannLiouvilleDerivRightOrder m α 1 fc =
      fun y ↦ riemannLiouvilleDerivOrder m α 0 (fun s : ℝ ↦ fc (0 + 1 - s)) (0 + 1 - y) :=
    funext (riemannLiouvilleDerivRightOrder_eq_left_comp_sub m α 0 1 fc)
  have hR_op_cont : Continuous R_op := by
    dsimp only [R_op]; rw [hR_eq_ref]
    exact continuous_const.mul (hL_cont.add (hR_cont0.comp (continuous_const.sub continuous_id)))
  have hR_op_int : Integrable R_op := by
    dsimp only [R_op]; rw [hR_eq_ref]
    exact (hL_int.add (hR_int0.comp_sub_left (0 + 1))).const_mul _
  have hFourier_R : ∀ ξ : ℝ, 𝓕 R_op ξ =
      -((|2 * Real.pi * ξ| ^ α : ℝ) : ℂ) * tildeF (2 * Real.pi * ξ) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    convert MeasureTheory.fourierIntegral_riesz_twoSided
      (α := α) (a := 0) (b := 1) (ξ := 2 * Real.pi * ξ) hα0 hα2 hα1 zero_lt_one hfc_cd hfc_supp
      using 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [R_op]; rw [smul_eq_mul, Complex.real_smul]; congr 2; push_cast; ring)
  have hint_ω := integrable_rpow_mul_decay hα0.le hCf (by linarith)
    htildeF_cont.aestronglyMeasurable hf_decay
  have hFourier_R_int : Integrable (𝓕 R_op) := by
    rw [show 𝓕 R_op = fun ξ ↦ -((|2 * Real.pi * ξ| ^ α : ℝ) : ℂ) * tildeF (2 * Real.pi * ξ) from
      funext hFourier_R]
    simpa [neg_mul] using (hint_ω.neg).comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
  have hR_op_inv := fourierInv_two_pi (H := fun ω ↦ -((|ω| ^ α : ℝ) : ℂ) * tildeF ω)
    hR_op_cont hR_op_int hFourier_R_int hFourier_R
  have hR_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ((MeasureTheory.rieszDeriv 0 1 α f y : ℝ) : ℂ) = R_op y := fun y hy ↦ by
    obtain ⟨hm1, hm2, hα_lo, hα_hi⟩ : 1 ≤ m ∧ m ≤ 2 ∧ (m : ℝ) - 1 < α ∧ α < (m : ℝ) := by
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · rw [show m = 1 from (Nat.ceil_eq_iff (by norm_num)).mpr
          ⟨by simpa using hα0, by simpa using hlt.le⟩]; norm_num; exact ⟨hα0, hlt⟩
      · rw [show m = 2 from (Nat.ceil_eq_iff (by norm_num)).mpr
          ⟨by simpa using hgt, by simpa using hα2.le⟩]; norm_num; exact ⟨hgt, hα2⟩
    have hvan_zero : ∀ (g0 : ℝ → ℝ), ContDiff ℝ 2 g0 →
        Function.support g0 ⊆ Set.Ioo 0 1 → ∀ k < m, iteratedDeriv k g0 0 = 0 := by
      intro g0 hg0_cd hg0_supp k hk
      have hcont := hg0_cd.continuous_iteratedDeriv k (by exact_mod_cast (hk.trans_le hm2).le)
      have hlt0 : ∀ t < (0 : ℝ), iteratedDeriv k g0 t = 0 := fun t ht ↦ by
        have hev : g0 =ᶠ[𝓝 t] 0 := by
          filter_upwards [Iio_mem_nhds ht] with u hu
          by_contra hne; exact (hg0_supp (Function.mem_support.mpr hne)).1.not_gt hu
        rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
      exact tendsto_nhds_unique hcont.continuousWithinAt (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht using (hlt0 t (mem_Iio.mp ht)).symm))
    have hrl_ofReal : ∀ (g0 : ℝ → ℝ), ContDiff ℝ 2 g0 →
        Function.support g0 ⊆ Set.Ioo 0 1 → ∀ x > (0 : ℝ),
        ((riemannLiouvilleDerivOrder m α 0 g0 x : ℝ) : ℂ) =
          riemannLiouvilleDerivOrder m α 0 (fun z ↦ (g0 z : ℂ)) x := by
      intro g0 hg0_cd hg0_supp x hx
      have hgc_cd : ContDiff ℝ 2 (fun z : ℝ ↦ (g0 z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hg0_cd
      rw [riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero hm1 hα_lo hα_hi
          hx (hg0_cd.of_le (by exact_mod_cast hm2)) (hvan_zero g0 hg0_cd hg0_supp),
        riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero hm1 hα_lo hα_hi
          hx (hgc_cd.of_le (by exact_mod_cast hm2)) (fun k hk ↦ by
            simp_rw [iteratedDeriv_ofReal_eq g0 k
              (hg0_cd.of_le (by exact_mod_cast (le_of_lt (hk.trans_le hm2)))),
              hvan_zero g0 hg0_cd hg0_supp k hk]
            exact Complex.ofReal_zero),
        caputoDerivOrder_def, caputoDerivOrder_def,
        riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal (𝕜 := ℂ)]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [RCLike.ofReal_eq_complex_ofReal, smul_eq_mul, Complex.ofReal_mul,
        iteratedDeriv_ofReal_eq g0 m (hg0_cd.of_le (by exact_mod_cast hm2)) t,
        Complex.real_smul]
    rw [MeasureTheory.rieszDeriv_apply_of_mem_Ioo hy, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_add]
    have hL_real := hrl_ofReal f hf_cd hf_supp y hy.1
    have hR_real : ((riemannLiouvilleDerivRightOrder m α 1 f y : ℝ) : ℂ) =
        riemannLiouvilleDerivRightOrder m α 1 fc y := by
      rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub m α 0 1 f y,
        riemannLiouvilleDerivRightOrder_eq_left_comp_sub m α 0 1 fc y]
      exact hrl_ofReal (fun s ↦ f (0 + 1 - s))
        (hf_cd.comp (contDiff_const.sub contDiff_id))
        (fun s hs ↦ by
          have hm := hf_supp (Function.mem_support.mpr hs)
          exact ⟨by linarith [hm.2], by linarith [hm.1]⟩)
        (0 + 1 - y) (by linarith [hy.2])
    rw [hL_real, hR_real]
  have hint_maj : Integrable (fun ω : ℝ ↦ C_1 * |ω| ^ (α + (N : ℝ)) * ‖tildeF ω‖) := by
    have h1 := integrable_rpow_mul_decay (by positivity : 0 ≤ α + (N : ℝ)) hCf hβ
      htildeF_cont.aestronglyMeasurable
      (fun ω ↦ by dsimp only [tildeF, fc]; exact hf_decay ω)
    refine (h1.norm.const_mul C_1).mono'
      ((Continuous.mul (by fun_prop) htildeF_cont.norm).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
  let C_0 : ℝ := (2 * Real.pi)⁻¹ * (∫ ω : ℝ, C_1 * |ω| ^ (α + (N : ℝ)) * ‖tildeF ω‖) + 1
  have hC0_pos : 0 < C_0 := by
    have : 0 ≤ ∫ ω : ℝ, C_1 * |ω| ^ (α + (N : ℝ)) * ‖tildeF ω‖ :=
      integral_nonneg fun _ ↦ by positivity
    positivity
  refine ⟨C_0, hC0_pos, ?_⟩
  intro h hh _ n hnh
  have hsum_k := (Equiv.subLeft n).summable_iff.mpr (summable_norm_filteredRieszKernel hα0 h N_h g)
  have hsum_real :
      Summable (fun m : ℤ ↦ filteredRieszKernel α h N_h g (n - m) * f ((m : ℝ) * h)) := by
    obtain ⟨M_f, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_cd.continuous.continuousOn (s := Set.Icc 0 1))
    refine Summable.of_norm_bounded (hsum_k.mul_right (max M_f 0)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hf_le : |f ((m : ℝ) * h)| ≤ max M_f 0 := by
      by_cases hm : (m : ℝ) * h ∈ Set.Ioo 0 1
      · exact (hMf _ (Set.Ioo_subset_Icc_self hm)).trans (le_max_left _ _)
      · have h0 : f ((m : ℝ) * h) = 0 := by
          by_contra hne; exact hm (hf_supp (Function.mem_support.mpr hne))
        simp [h0]
    exact mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)
  have hdisc_fourier :
      ((∑' m : ℤ, filteredRieszKernel α h N_h g (n - m) * f ((m : ℝ) * h) : ℝ) : ℂ) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
          ((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) : ℝ) : ℂ) * tildeF ω := by
    rw [Complex.ofReal_tsum (f := fun m : ℤ ↦
      filteredRieszKernel α h N_h g (n - m) * f ((m : ℝ) * h))]
    let F_m : ℤ → ℝ → ℂ := fun m ω ↦
      (filteredRieszKernel α h N_h g (n - m) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * ((m : ℝ) * h : ℂ)) * tildeF ω
    have hF_lintegral : (∑' m : ℤ, ∫⁻ ω : ℝ, ‖F_m m ω‖ₑ) ≠ ⊤ := by
      have hterm_eq : ∀ m : ℤ, ∫⁻ ω : ℝ, ‖F_m m ω‖ₑ =
          ENNReal.ofReal ‖filteredRieszKernel α h N_h g (n - m)‖ *
            ∫⁻ ω : ℝ, ‖tildeF ω‖ₑ := fun m ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_; dsimp only [F_m]
        have hre : (Complex.I * (ω : ℂ) * ((m : ℝ) * h : ℂ)).re = 0 := by simp
        rw [ofReal_norm, eNorm_mul, eNorm_mul, ← ofReal_norm (Complex.exp _),
          Complex.norm_exp, hre, Real.exp_zero, ENNReal.ofReal_one, mul_one,
          ← ofReal_norm, Complex.norm_real, ofReal_norm]
      simp_rw [hterm_eq, ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top
        ((ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_k) ▸ ENNReal.ofReal_ne_top)
        htildeF_int.2.ne
    have hswap := MeasureTheory.integral_tsum
      (f := F_m)
      (fun m ↦ ((Continuous.mul (by fun_prop) (by fun_prop)).mul htildeF_cont).aestronglyMeasurable)
      hF_lintegral
    have hlhs_m : ∀ m : ℤ, ∫ ω : ℝ, F_m m ω =
        ((2 * Real.pi : ℝ) : ℂ) *
          ((filteredRieszKernel α h N_h g (n - m) : ℂ) * fc ((m : ℝ) * h)) := fun m ↦ by
      dsimp only [F_m]
      simp_rw [mul_assoc ((filteredRieszKernel α h N_h g (n - m) : ℂ))]
      rw [integral_const_mul, hfc_inv ((m : ℝ) * h)]
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
      simp only [Complex.ofReal_inv, Complex.ofReal_mul]; field_simp [hpi]
      congr 2; ext ω; congr 2; ring
    have hrhs_ω : ∀ ω : ℝ, (∑' m : ℤ, F_m m ω) =
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
          ((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) : ℝ) : ℂ) *
            tildeF ω := fun ω ↦ by
      dsimp only [F_m]; rw [tsum_mul_right]; congr 1
      have hcongr : ∀ m : ℤ,
          (filteredRieszKernel α h N_h g (n - m) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * ((m : ℝ) * h : ℂ)) =
          Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
            ((filteredRieszKernel α h N_h g (n - m) : ℂ) *
              Complex.exp (-Complex.I * (ω : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ))) := fun m ↦ by
        rw [mul_left_comm (Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)))
          ((filteredRieszKernel α h N_h g (n - m) : ℂ)), ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hcongr, tsum_mul_left]
      have hreindex : (∑' m : ℤ, (filteredRieszKernel α h N_h g (n - m) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ))) =
          ∑' k : ℤ, (filteredRieszKernel α h N_h g k : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ) * (h : ℂ)) :=
        (Equiv.subLeft n).tsum_eq fun k : ℤ ↦ (filteredRieszKernel α h N_h g k : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ) * (h : ℂ))
      rw [hreindex, (hasSum_filteredRieszKernel_fourier hα0 hh N_h g ω).tsum_eq]
    simp_rw [hlhs_m, hrhs_ω] at hswap
    rw [tsum_mul_left] at hswap
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
    have htsum_eq :
        (∑' a : ℤ, ((filteredRieszKernel α h N_h g (n - a) * f ((a : ℝ) * h) : ℝ) : ℂ)) =
        ∑' x : ℤ, (filteredRieszKernel α h N_h g (n - x) : ℂ) * fc ((x : ℝ) * h) :=
      tsum_congr fun a ↦ by dsimp only [fc]; rw [Complex.ofReal_mul]
    rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hpi, htsum_eq, ← hswap]
  have hfilt_cont : Continuous (filterResponse g) := by unfold filterResponse; fun_prop
  have hint1 : Integrable (fun ω : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
        ((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) : ℝ) : ℂ) * tildeF ω) := by
    have hcont1 : Continuous (fun ω : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
          ((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp
          (((continuous_abs.comp (by fun_prop)).rpow_const fun _ ↦ Or.inr hα0.le).mul
            (hfilt_cont.comp (by fun_prop))))
    refine ((hint_ω.norm.const_mul M_G).mono'
      ((hcont1.mul htildeF_cont).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_))
    have hre : (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
    have h1 := Real.rpow_le_one (abs_nonneg _) (Real.abs_sinc_le_one (ω * h / 2)) hα0.le
    calc |ω| ^ α * |Real.sinc (ω * h / 2)| ^ α * |filterResponse g (ω * h)| * ‖tildeF ω‖
        ≤ |ω| ^ α * 1 * M_G * ‖tildeF ω‖ := by gcongr; exact hbdd _
      _ = M_G * (|ω| ^ α * ‖tildeF ω‖) := by ring
  have hint2 : Integrable (fun ω : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
        (-((|ω| ^ α : ℝ) : ℂ) * tildeF ω)) := by
    have hcont2 : Continuous (fun ω : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
          (-((|ω| ^ α : ℝ) : ℂ))) :=
      (Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp
          (continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le)).neg
    refine (hint_ω.norm.mono'
      ((Continuous.congr (hcont2.mul htildeF_cont) fun ω ↦ mul_assoc _ _ _).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_))
    have hre : (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, hre, Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hdiff_c :
      ((-∑' m : ℤ, filteredRieszKernel α h N_h g (n - m) * f ((m : ℝ) * h) -
        MeasureTheory.rieszDeriv 0 1 α f ((n : ℝ) * h) : ℝ) : ℂ) =
      -((2 * Real.pi)⁻¹ : ℂ) * ∫ ω : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
          (((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) - |ω| ^ α : ℝ) : ℂ) *
            tildeF ω) := by
    rw [Complex.ofReal_sub, Complex.ofReal_neg, hdisc_fourier, hR_eq _ hnh, hR_op_inv]
    push_cast
    have hint1' : Integrable (fun ω : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℂ) * (h : ℂ))) *
          (((|ω * Real.sinc (ω * h / 2)| ^ α : ℝ) : ℂ) * (filterResponse g (ω * h) : ℂ)) *
          tildeF ω) volume := by
      refine hint1.congr (Eventually.of_forall fun ω ↦ ?_); push_cast; ring
    have hint2' : Integrable (fun ω : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℂ) * (h : ℂ))) *
          (-((|ω| ^ α : ℝ) : ℂ) * tildeF ω)) volume := by
      refine hint2.congr (Eventually.of_forall fun ω ↦ ?_); push_cast; ring
    have hneg_add :
        -((2 * (Real.pi : ℂ))⁻¹ * ∫ ω : ℝ,
            Complex.exp (Complex.I * (ω : ℂ) * ((n : ℂ) * (h : ℂ))) *
              (((|ω * Real.sinc (ω * h / 2)| ^ α : ℝ) : ℂ) * (filterResponse g (ω * h) : ℂ)) *
              tildeF ω) -
          (2 * (Real.pi : ℂ))⁻¹ * ∫ ω : ℝ,
            Complex.exp (Complex.I * (ω : ℂ) * ((n : ℂ) * (h : ℂ))) *
              (-((|ω| ^ α : ℝ) : ℂ) * tildeF ω) =
        -((2 * (Real.pi : ℂ))⁻¹) *
          ((∫ ω : ℝ,
              Complex.exp (Complex.I * (ω : ℂ) * ((n : ℂ) * (h : ℂ))) *
                (((|ω * Real.sinc (ω * h / 2)| ^ α : ℝ) : ℂ) * (filterResponse g (ω * h) : ℂ)) *
                tildeF ω) +
            (∫ ω : ℝ,
              Complex.exp (Complex.I * (ω : ℂ) * ((n : ℂ) * (h : ℂ))) *
                (-((|ω| ^ α : ℝ) : ℂ) * tildeF ω))) := by ring
    rw [hneg_add, ← integral_add hint1' hint2']
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c, norm_mul, norm_neg, norm_inv,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ ω : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
          (((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) - |ω| ^ α : ℝ) : ℂ) *
            tildeF ω)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ ω : ℝ,
          ‖Complex.exp (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)) *
            (((|ω * Real.sinc (ω * h / 2)| ^ α * filterResponse g (ω * h) - |ω| ^ α : ℝ) : ℂ) *
              tildeF ω)‖ := by gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (C_1 * |ω| ^ (α + (N : ℝ)) * ‖tildeF ω‖) * h ^ N := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hint_maj.mul_const (h ^ N)) (Eventually.of_forall fun ω ↦ ?_))
            (by positivity)
          dsimp only
          have hre : (Complex.I * (ω : ℂ) * ((n : ℝ) * h : ℂ)).re = 0 := by simp
          rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
          exact (hfreq hh ω (tildeF ω)).trans_eq (by ring)
    _ = ((2 * Real.pi)⁻¹ * ∫ ω : ℝ, C_1 * |ω| ^ (α + (N : ℝ)) * ‖tildeF ω‖) * h ^ N := by
          rw [integral_mul_const]; ring
    _ ≤ C_0 * h ^ N := by dsimp only [C_0]; gcongr; linarith

/-! ### 4. Spectral Convergence Rate, Gershgorin Positivity, and Toeplitz Bound -/

/-- Spectral convergence rate $r(x) = \log_2 \frac{1 - \mathrm{sinc}(x/2)^\alpha \tilde{G}(x)}
{1 - \mathrm{sinc}(x/4)^\alpha \tilde{G}(x/2)}$ (Eq. (55) of `arXiv:2108.03772v1`). -/
noncomputable def spectralConvergenceRate (α : ℝ) {N_h : ℕ} (g : Fin (N_h + 1) → ℝ)
    (x : ℝ) : ℝ :=
  Real.logb 2
    ((1 - Real.sinc (x / 2) ^ α * filterResponse g x) /
      (1 - Real.sinc (x / 4) ^ α * filterResponse g (x / 2)))

/-- When $1 - \mathrm{sinc}(x/2)^\alpha \tilde{G}(x) \sim c_N x^N$ ($c_N \ne 0$) as $x \to 0$,
the spectral convergence rate `spectralConvergenceRate α g x` converges to $N$. -/
theorem tendsto_spectralConvergenceRate (α : ℝ) {N_h : ℕ} (g : Fin (N_h + 1) → ℝ)
    (N : ℕ) {c_N : ℝ} (hcN : c_N ≠ 0)
    (hasymp : Tendsto (fun x : ℝ ↦ (1 - Real.sinc (x / 2) ^ α * filterResponse g x) / x ^ N)
      (𝓝[≠] 0) (𝓝 c_N)) :
    Tendsto (spectralConvergenceRate α g) (𝓝[≠] 0) (𝓝 (N : ℝ)) := by
  let q : ℝ → ℝ := fun x ↦ 1 - Real.sinc (x / 2) ^ α * filterResponse g x
  have hhalf_tendsto : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_id.div_const 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ div_ne_zero hx two_ne_zero)⟩
  have hq_half : Tendsto (fun x : ℝ ↦ q (x / 2) / (x / 2) ^ N) (𝓝[≠] 0) (𝓝 c_N) :=
    hasymp.comp hhalf_tendsto
  have hratio : Tendsto (fun x : ℝ ↦ q x / q (x / 2)) (𝓝[≠] 0) (𝓝 ((2 : ℝ) ^ N)) := by
    have hmul := hasymp.div (hq_half.mul_const ((1 / 2 : ℝ) ^ N))
      (mul_ne_zero hcN (pow_ne_zero N (by norm_num)))
    have hlim : c_N / (c_N * (1 / 2 : ℝ) ^ N) = (2 : ℝ) ^ N := by
      field_simp [hcN]; rw [← mul_pow]; norm_num
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hq_half.eventually_ne hcN] with x (hx : x ≠ 0) hq2_ne
    have hq2_raw : q (x / 2) ≠ 0 := fun h0 ↦ hq2_ne (by simp [h0])
    have hx_pow : x ^ N ≠ 0 := pow_ne_zero N hx
    have hx2_pow : (x / 2) ^ N ≠ 0 := pow_ne_zero N (div_ne_zero hx two_ne_zero)
    simp only [Pi.div_apply]
    dsimp only [q] at hq2_raw ⊢
    rw [show x / 2 / 2 = x / 4 by ring]
    field_simp [hx_pow, hx2_pow, hq2_raw]
    ring
  have hlog : ContinuousAt (Real.logb 2) ((2 : ℝ) ^ N) :=
    (Real.continuousAt_log (pow_ne_zero N two_ne_zero)).div_const (Real.log 2)
  have hcomp := hlog.tendsto.comp hratio
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hcomp
  refine hcomp.congr fun x ↦ ?_
  dsimp only [Function.comp_def, spectralConvergenceRate, q]
  rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num]

/-- **Gershgorin filter eigenvalue positivity (Section 3 of `arXiv:2108.03772v1`)**: if
$A \in \mathbb{C}^{\iota \times \iota}$ has constant positive diagonal $A_{i, i} = g_0 > 0$ and
strictly dominant off-diagonal row sums $\sum_{j \ne i} \|A_{i, j}\| < g_0$, then every
eigenvalue $\mu$ of $A$ satisfies $\mathrm{Re}(\mu) > 0$. -/
theorem gershgorin_filter_eigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {g0 : ℝ}
    (hdiag : ∀ i : ι, A i i = (g0 : ℂ)) (hdom : ∀ i : ι, A.offDiagRowSum i < g0)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : 0 < μ.re := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ
  rw [Matrix.mem_gershgorinRowDisk_iff, hdiag i] at hi
  have hre : g0 - μ.re ≤ ‖μ - (g0 : ℂ)‖ := by
    calc g0 - μ.re ≤ |g0 - μ.re| := le_abs_self _
      _ = |((μ - (g0 : ℂ)).re)| := by simp [abs_sub_comm]
      _ ≤ ‖μ - (g0 : ℂ)‖ := Complex.abs_re_le_norm _
  linarith [hdom i]

/-- **Stiffness symbol bound (Section 3 of `arXiv:2108.03772v1`)**: if
$0 \le |\mathrm{sinc}(x / 2)|^\alpha \tilde{G}(x) \le 1$ on $[-\pi, \pi]$, $0 < \alpha$,
$N_x \ge 2$, and $h = (N_x - 1)^{-1}$, then for all $\omega$ with $\omega h \in [-\pi, \pi]$,
$$0 \le \bigl|\omega\,\mathrm{sinc}(\omega h / 2)\bigr|^\alpha \tilde{G}(\omega h) \le
  (\pi N_x)^\alpha.$$ -/
theorem rieszSymbol_le_pi_mul_pow {α : ℝ} (hα : 0 < α) {N_x : ℕ} (hNx : 2 ≤ N_x)
    {tildeG : ℝ → ℝ}
    (hsym_nn : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ |Real.sinc (x / 2)| ^ α * tildeG x)
    (hsym_le : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |Real.sinc (x / 2)| ^ α * tildeG x ≤ 1)
    {ω : ℝ} (hωh : ω * ((N_x - 1 : ℕ) : ℝ)⁻¹ ∈ Set.Icc (-Real.pi) Real.pi) :
    0 ≤ |ω * Real.sinc (ω * ((N_x - 1 : ℕ) : ℝ)⁻¹ / 2)| ^ α *
          tildeG (ω * ((N_x - 1 : ℕ) : ℝ)⁻¹) ∧
      |ω * Real.sinc (ω * ((N_x - 1 : ℕ) : ℝ)⁻¹ / 2)| ^ α *
          tildeG (ω * ((N_x - 1 : ℕ) : ℝ)⁻¹) ≤ (Real.pi * (N_x : ℝ)) ^ α := by
  set h : ℝ := ((N_x - 1 : ℕ) : ℝ)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  set x : ℝ := ω * h
  have habs_split : |ω * Real.sinc (x / 2)| ^ α = |ω| ^ α * |Real.sinc (x / 2)| ^ α := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [habs_split, mul_assoc]
  refine ⟨mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hsym_nn x hωh), ?_⟩
  have hω_le : |ω| ≤ Real.pi * (N_x : ℝ) := by
    have hx_le : |x| ≤ Real.pi := abs_le.mpr hωh
    have hNx_le : ((N_x - 1 : ℕ) : ℝ) ≤ (N_x : ℝ) := Nat.cast_le.mpr (Nat.sub_le N_x 1)
    have hω_eq : |ω| = |x| * ((N_x - 1 : ℕ) : ℝ) := by
      dsimp only [x, h]
      rw [abs_mul, abs_of_pos hh_pos, mul_assoc, inv_mul_cancel₀
        (Nat.cast_ne_zero.mpr (by omega)), mul_one]
    rw [hω_eq]; exact mul_le_mul hx_le hNx_le (Nat.cast_nonneg _) Real.pi_pos.le
  calc |ω| ^ α * (|Real.sinc (x / 2)| ^ α * tildeG x) ≤ |ω| ^ α * 1 := by
        gcongr; exact hsym_le x hωh
    _ = |ω| ^ α := mul_one _
    _ ≤ (Real.pi * (N_x : ℝ)) ^ α := Real.rpow_le_rpow (abs_nonneg _) hω_le hα.le

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (f := f x) (g := fun y ↦ ∑ i ∈ s, f i y)
      (hf x (Finset.mem_insert_self x s))
      ((IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).congr
        fun _ _ ↦ Finset.sum_apply _ _ _),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Toeplitz stiffness eigenvalue bound (Section 3 of `arXiv:2108.03772v1`)**: when
$0 \le |\mathrm{sinc}(x / 2)|^\alpha \tilde{G}(x) \le 1$ on $[-\pi, \pi]$, every eigenvalue $\mu$
of the $(N_x - 2) \times (N_x - 2)$ Toeplitz stiffness matrix $\mathbf{D}$ with mesh
$h = (N_x - 1)^{-1}$ satisfies $\|\mu\| \le (\pi N_x)^\alpha$. -/
theorem toeplitz_symbol_eigenvalue_bound {α : ℝ} (hα : 0 < α) {N_x : ℕ} (hNx : 2 ≤ N_x)
    (N_h : ℕ) (g : Fin (N_h + 1) → ℝ)
    (hsym_nn : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ |Real.sinc (x / 2)| ^ α * filterResponse g x)
    (hsym_le : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |Real.sinc (x / 2)| ^ α * filterResponse g x ≤ 1)
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((rieszStiffnessToeplitz N_x
        (filteredRieszKernel α ((N_x - 1 : ℕ) : ℝ)⁻¹ N_h g)).map Complex.ofReal)) μ) :
    ‖μ‖ ≤ (Real.pi * (N_x : ℝ)) ^ α := by
  set h : ℝ := ((N_x - 1 : ℕ) : ℝ)⁻¹
  have hh : 0 < h := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  let Φ : ℝ → ℝ := fun θ ↦ |(θ / h) * Real.sinc (θ / 2)| ^ α * filterResponse g θ
  have hΦ_bounds : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ Φ θ ∧ Φ θ ≤ (Real.pi * (N_x : ℝ)) ^ α := fun θ hθ ↦ by
    have hθh : (θ / h) * h = θ := div_mul_cancel₀ θ hh.ne'
    have h1 := rieszSymbol_le_pi_mul_pow hα hNx hsym_nn hsym_le (ω := θ / h) (hθh.symm ▸ hθ)
    dsimp only [Φ]; rwa [hθh] at h1
  have horth : ∀ m : ℤ,
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := fun m ↦ by
    split_ifs with hm
    · subst hm; simp [two_mul]
    · let c : ℂ := Complex.I * (m : ℂ)
      have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
      have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
            (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
        convert (hd.cexp).div_const c using 1; dsimp only [c]; rw [mul_div_cancel_right₀ _ hc]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _), div_sub_div_same]
      have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, by dsimp only [c]; push_cast; ring⟩
      rw [hper, sub_self, zero_div]
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hk_coeff : ∀ d : ℤ,
      (filteredRieszKernel α h N_h g d : ℂ) =
        (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) := fun d ↦ by
    have hseries : ∀ θ : ℝ,
        (∑' k : ℤ, (filteredRieszKernel α h N_h g k : ℂ) *
          Complex.exp (Complex.I * ((d - k : ℤ) : ℂ) * (θ : ℂ))) =
        ((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) := fun θ ↦ by
      have h1 := (hasSum_filteredRieszKernel_fourier hα hh N_h g (θ / h)).tsum_eq
      rw [div_mul_cancel₀ θ hh.ne'] at h1
      have h2 := congrArg (· * Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ))) h1
      rw [← tsum_mul_right] at h2
      refine (tsum_congr fun k ↦ ?_).trans h2
      rw [mul_assoc ((filteredRieszKernel α h N_h g k : ℝ) : ℂ), ← Complex.exp_add]
      congr 2
      have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      have hdiv1 : ((θ / h : ℝ) : ℂ) * (h : ℂ) = (θ : ℂ) := by
        rw [Complex.ofReal_div, div_mul_cancel₀ _ hh_c]
      rw [Int.cast_sub]
      calc Complex.I * ((d : ℂ) - (k : ℂ)) * (θ : ℂ)
          = -Complex.I * (k : ℂ) * (θ : ℂ) + Complex.I * (d : ℂ) * (θ : ℂ) := by ring
        _ = -Complex.I * (k : ℂ) * (((θ / h : ℝ) : ℂ) * (h : ℂ)) +
              Complex.I * (d : ℂ) * (θ : ℂ) := by rw [hdiv1]
        _ = -Complex.I * ((θ / h : ℝ) : ℂ) * (k : ℂ) * (h : ℂ) +
              Complex.I * (d : ℂ) * (θ : ℂ) := by ring
    let fn : ℤ → ℝ → ℂ := fun k θ ↦
      (filteredRieszKernel α h N_h g k : ℂ) *
        Complex.exp (Complex.I * ((d - k : ℤ) : ℂ) * (θ : ℂ))
    have hseries' : ∀ θ : ℝ, ∑' k : ℤ, fn k θ =
        ((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) := hseries
    simp_rw [← hseries']
    rw [intervalIntegral.integral_of_le hle_pi]
    have hswap := MeasureTheory.integral_tsum
      (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (f := fn)
      (fun k : ℤ ↦ ((continuous_const.mul (Complex.continuous_exp.comp
        (by fun_prop : Continuous fun θ : ℝ ↦
          Complex.I * ((d - k : ℤ) : ℂ) * (θ : ℂ)))).aestronglyMeasurable))
      (by
        have hvol : volume (Set.Ioc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
          rw [Real.volume_Ioc, sub_neg_eq_add, two_mul]
        have hterm : ∀ k : ℤ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ‖fn k θ‖ₑ =
            ENNReal.ofReal ‖filteredRieszKernel α h N_h g k‖ * ENNReal.ofReal (2 * Real.pi) :=
          fun k ↦ by
            have hconst : ∀ θ : ℝ, ‖fn k θ‖ₑ =
                ENNReal.ofReal ‖filteredRieszKernel α h N_h g k‖ := fun θ ↦ by
              dsimp only [fn]
              have hre : (Complex.I * ((d - k : ℤ) : ℂ) * (θ : ℂ)).re = 0 := by simp
              rw [eNorm_mul, ← ofReal_norm (Complex.exp _), Complex.norm_exp, hre,
                Real.exp_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm, Complex.norm_real]
            rw [lintegral_congr hconst, MeasureTheory.lintegral_const,
              Measure.restrict_apply_univ, hvol]
        rw [tsum_congr hterm, ENNReal.tsum_mul_right]
        exact ENNReal.mul_ne_top
          ((ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
            (summable_norm_filteredRieszKernel hα h N_h g)) ▸ ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
    rw [hswap]
    have hint_k : ∀ k : ℤ,
        ∫ θ in Set.Ioc (-Real.pi) Real.pi, fn k θ =
          ∫ θ in (-Real.pi)..Real.pi,
            (filteredRieszKernel α h N_h g k : ℂ) *
              Complex.exp (Complex.I * ((d - k : ℤ) : ℂ) * (θ : ℂ)) := fun k ↦
      (intervalIntegral.integral_of_le hle_pi).symm
    have horth_dk : ∀ k : ℤ,
        (filteredRieszKernel α h N_h g k : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((d - k : ℤ) : ℂ) * (θ : ℂ)) =
        if k = d then (filteredRieszKernel α h N_h g d : ℂ) * ((2 * Real.pi : ℝ) : ℂ) else 0 :=
      fun k ↦ by
        rw [horth]; split_ifs with h1 h2 h2
        · subst h2; rfl
        · exact absurd (sub_eq_zero.mp h1).symm h2
        · exact absurd (sub_eq_zero.mpr h2.symm) h1
        · simp
    simp only [hint_k, intervalIntegral.integral_const_mul, horth_dk]
    rw [tsum_ite_eq]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
    rw [Complex.ofReal_inv]; field_simp [hpi]
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  have hDv : ((rieszStiffnessToeplitz N_x
      (filteredRieszKernel α h N_h g)).map Complex.ofReal) *ᵥ v = μ • v :=
    Module.End.mem_eigenspace_iff.mp hv_eig
  let P : ℝ → ℂ := fun θ ↦
    ∑ j : Fin (N_x - 2), v j * Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))
  have hP_normSq : ∀ θ : ℝ, ((Complex.normSq (P θ) : ℝ) : ℂ) =
      ∑ i : Fin (N_x - 2), ∑ j : Fin (N_x - 2),
        starRingEnd ℂ (v i) * v j *
          Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
    dsimp only [P]
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
      map_natCast (starRingEnd ℂ), Complex.conj_ofReal, ← mul_assoc,
      mul_right_comm ((starRingEnd ℂ) (v i)) (Complex.exp _) (v j),
      mul_assoc ((starRingEnd ℂ) (v i) * v j), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hΦ_cont : Continuous Φ := by unfold Φ filterResponse; fun_prop
  have hray : star v ⬝ᵥ (((rieszStiffnessToeplitz N_x
      (filteredRieszKernel α h N_h g)).map Complex.ofReal) *ᵥ v) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        ((Φ θ : ℝ) : ℂ) * ((Complex.normSq (P θ) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, rieszStiffnessToeplitz,
      Matrix.toeplitz_apply, Pi.star_apply, RCLike.star_def]
    have hdiag_sym : ∀ i j : Fin (N_x - 2),
        filteredRieszKernel α h N_h g |(j : ℤ) - (i : ℤ)| =
          filteredRieszKernel α h N_h g ((i : ℤ) - (j : ℤ)) := fun i j ↦ by
      rcases le_total 0 ((j : ℤ) - (i : ℤ)) with h0 | h0
      · rw [abs_of_nonneg h0,
          show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, filteredRieszKernel_neg]
      · rw [abs_of_nonpos h0, show -((j : ℤ) - (i : ℤ)) = (i : ℤ) - (j : ℤ) by ring]
    simp_rw [hdiag_sym, hk_coeff]
    have hint_term : ∀ (i j : Fin (N_x - 2)), IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ (v i) *
          (((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            v j)) volume (-Real.pi) Real.pi := fun i j ↦
      ((Complex.continuous_ofReal.comp hΦ_cont).mul (by fun_prop) |>.mul continuous_const
        |>.const_mul _).intervalIntegrable _ _
    have hmul_v : ∀ (i j : Fin (N_x - 2)),
        (∫ θ in (-Real.pi)..Real.pi,
          ((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
          v j =
        ∫ θ in (-Real.pi)..Real.pi,
          ((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            v j := fun i j ↦
      (intervalIntegral.integral_mul_const _ _).symm
    have hmul_star : ∀ (i j : Fin (N_x - 2)),
        starRingEnd ℂ (v i) * ∫ θ in (-Real.pi)..Real.pi,
          ((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            v j =
        ∫ θ in (-Real.pi)..Real.pi, starRingEnd ℂ (v i) *
          (((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            v j) := fun i j ↦
      (intervalIntegral.integral_const_mul _ _).symm
    have hterm_eq : ∀ (i j : Fin (N_x - 2)),
        starRingEnd ℂ (v i) *
          (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
            ((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
            v j) =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
          starRingEnd ℂ (v i) *
            (((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
              v j) := fun i j ↦ by
      rw [← mul_assoc, mul_left_comm (starRingEnd ℂ (v i)), mul_assoc (↑(2 * Real.pi)⁻¹ : ℂ),
        mul_assoc (starRingEnd ℂ (v i)), hmul_v, hmul_star]
      push_cast; rfl
    simp_rw [Finset.mul_sum, hterm_eq, ← Finset.mul_sum]
    have hsum_int :
        ∑ i : Fin (N_x - 2), ∑ j : Fin (N_x - 2),
          ∫ θ in (-Real.pi)..Real.pi,
            starRingEnd ℂ (v i) *
              (((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
                v j) =
        ∫ θ in (-Real.pi)..Real.pi,
          ∑ i : Fin (N_x - 2), ∑ j : Fin (N_x - 2),
            starRingEnd ℂ (v i) *
              (((Φ θ : ℝ) : ℂ) * Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
                v j) := by
      simp_rw [← intervalIntegral_finset_sum_complex Finset.univ _ (-Real.pi) Real.pi
        fun j _ ↦ hint_term _ j]
      rw [← intervalIntegral_finset_sum_complex Finset.univ _ (-Real.pi) Real.pi
        fun i _ ↦ (IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_term i j).congr
          fun _ _ ↦ Finset.sum_apply _ _ _]
    rw [hsum_int]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hP_normSq θ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm_sum : ((2 * Real.pi)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
      ((Complex.normSq (P θ) : ℝ) : ℂ) =
      ((∑ i : Fin (N_x - 2), Complex.normSq (v i) : ℝ) : ℂ) := by
    have hint_ij : ∀ (i j : Fin (N_x - 2)), IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ (v i) * v j *
          Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
        volume (-Real.pi) Real.pi := fun i j ↦
      (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi)
    simp_rw [hP_normSq]
    rw [intervalIntegral_finset_sum_complex Finset.univ
      (fun i θ ↦ ∑ j : Fin (N_x - 2), starRingEnd ℂ (v i) * v j *
        Complex.exp (Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
      (-Real.pi) Real.pi
      fun i _ ↦ (IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j).congr
        fun _ _ ↦ Finset.sum_apply _ _ _]
    simp only [intervalIntegral_finset_sum_complex Finset.univ _ (-Real.pi) Real.pi
      fun j _ ↦ hint_ij _ j, intervalIntegral.integral_const_mul, horth]
    have hdiag : ∀ i : Fin (N_x - 2),
        (∑ j : Fin (N_x - 2), starRingEnd ℂ (v i) * v j *
          if (i : ℤ) - (j : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) =
        ((2 * Real.pi : ℝ) : ℂ) * ((Complex.normSq (v i) : ℝ) : ℂ) := fun i ↦ by
      rw [Finset.sum_eq_single i (fun j _ hij ↦ by
        have hne : (i : ℤ) - (j : ℤ) ≠ 0 := fun h0 ↦ hij (Fin.ext (by omega))
        simp [hne]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [sub_self, ↓reduceIte, Complex.normSq_eq_conj_mul_self]; ring
    simp_rw [hdiag, ← Finset.mul_sum]; simp only [Complex.ofReal_sum]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
    field_simp [hpi]; push_cast; ring
  have hdot_eig : star v ⬝ᵥ (((rieszStiffnessToeplitz N_x
      (filteredRieszKernel α h N_h g)).map Complex.ofReal) *ᵥ v) =
      μ * ((∑ i : Fin (N_x - 2), Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [hDv, dotProduct_smul, smul_eq_mul]; congr 1
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.normSq_eq_conj_mul_self]
  have hv_sq_pos : 0 < ∑ i : Fin (N_x - 2), Complex.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  have hint_real_le :
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Φ θ * Complex.normSq (P θ) ≤
      (Real.pi * (N_x : ℝ)) ^ α * ∑ i : Fin (N_x - 2), Complex.normSq (v i) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hle_pi
      ((hΦ_cont.mul (Complex.continuous_normSq.comp hP_cont)).intervalIntegrable
        (-Real.pi) Real.pi)
      (((continuous_const (y := (Real.pi * (N_x : ℝ)) ^ α)).mul
        (Complex.continuous_normSq.comp hP_cont)).intervalIntegrable (-Real.pi) Real.pi)
      fun θ hθ ↦ mul_le_mul_of_nonneg_right (hΦ_bounds θ hθ).2 (Complex.normSq_nonneg _)
    simp only [Pi.mul_apply, Function.comp_apply, intervalIntegral.integral_const_mul] at h1
    have hnorm_real : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Complex.normSq (P θ) =
        ∑ i : Fin (N_x - 2), Complex.normSq (v i) := by
      rw [intervalIntegral.integral_ofReal] at hnorm_sum
      have hc := congrArg Complex.re hnorm_sum
      simpa using hc
    calc (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Φ θ * Complex.normSq (P θ)
        ≤ (2 * Real.pi)⁻¹ * ((Real.pi * (N_x : ℝ)) ^ α *
            ∫ θ in (-Real.pi)..Real.pi, Complex.normSq (P θ)) := by gcongr
      _ = (Real.pi * (N_x : ℝ)) ^ α *
            ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Complex.normSq (P θ)) := by ring
      _ = (Real.pi * (N_x : ℝ)) ^ α * ∑ i : Fin (N_x - 2), Complex.normSq (v i) := by
            rw [hnorm_real]
  have hint_real_nn :
      0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Φ θ * Complex.normSq (P θ) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hle_pi fun θ hθ ↦
      mul_nonneg (hΦ_bounds θ hθ).1 (Complex.normSq_nonneg _))
  have hμ_eq : μ = (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Φ θ * Complex.normSq (P θ)) /
      (∑ i : Fin (N_x - 2), Complex.normSq (v i)) : ℝ) := by
    have heq := hdot_eig.symm.trans hray
    simp_rw [← Complex.ofReal_mul] at heq
    have hre_int : ((∫ θ in (-Real.pi)..Real.pi, Φ θ * Complex.normSq (P θ) : ℝ) : ℂ) =
        ∫ θ in (-Real.pi)..Real.pi, ((Φ θ * Complex.normSq (P θ) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal.symm
    have hpi_c : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [← hre_int, hpi_c, ← Complex.ofReal_mul] at heq
    have hden : ((∑ i : Fin (N_x - 2), Complex.normSq (v i) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hv_sq_pos.ne'
    have hnum_cast : ((((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Φ θ * Complex.normSq (P θ)) /
        (∑ i : Fin (N_x - 2), Complex.normSq (v i)) : ℝ) : ℂ) *
        ((∑ i : Fin (N_x - 2), Complex.normSq (v i) : ℝ) : ℂ) =
        (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Φ θ * Complex.normSq (P θ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (div_mul_cancel₀ _ hv_sq_pos.ne')
    exact mul_right_cancel₀ hden (heq.trans hnum_cast.symm)
  rw [hμ_eq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hint_real_nn hv_sq_pos.le)]
  exact (div_le_iff₀ hv_sq_pos).mpr hint_real_le

end Papers.arxiv_2108_03772
