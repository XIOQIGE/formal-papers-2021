module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Rescaled Eigenvalues, Projection Weights, and Reduced Hamiltonian

This module formalizes under standard Lean axioms the rescaled adjacency eigenvalues
$r_\ell(\epsilon)$, principal holomorphic square root `holoSqrt`, eigenspace projection weights
$p_\ell(\epsilon)$, and reduced $(k + 1) \times (k + 1)$ matrix representation $-\eta H$ on
$\mathcal{H}_{\mathrm{inv}}$ from Section 2.2 of Hajime Tanaka, Mohamed Sabri, and Renato Portugal,
*Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk* (`arXiv:2108.01992v1`).

Under the rescaling $\epsilon = 1 / \sqrt{n}$ and $\eta = \epsilon^2 / \gamma$, the restriction of
$-\eta H$ to $\mathcal{H}_{\mathrm{inv}}$ in the projected eigenbasis
$\{|\lambda_\ell\rangle\}_{0 \le \ell \le k}$ is `negEtaRedHamiltonian`, with diagonal part
`rescaledEig` ($r_\ell(\epsilon)$) and rank-one perturbation weights `projWeight`
($p_\ell(\epsilon)$). For $1 \le k$, $p_\ell$ is complex analytic on the open disk
$|\epsilon|^2 < (2k - 1)^{-1}$, satisfies $p_\ell(1 / \sqrt{n})^2 = \frac{k!(n - k)!(n - 2\ell +
1)}{\ell!(n - \ell + 1)!}$, and at $(\epsilon, \eta) = (0, k)$ yields
$-\eta H = \mathrm{diag}(k, k - 1, \dots, 1, k)$ with double eigenvalue $k$ at indices $0$ and $k$.

## Main declarations

* `Papers.arxiv_2108_01992.rescaledEig`, `Papers.arxiv_2108_01992.rescaledEigReal`: rescaled
  eigenvalues $r_\ell(\epsilon)$ over $\mathbb{C}$ and $\mathbb{R}$.
* `Papers.arxiv_2108_01992.holoSqrt`: principal holomorphic square root $\exp((\log z) / 2)$ on
  the slit plane.
* `Papers.arxiv_2108_01992.projWeight`, `Papers.arxiv_2108_01992.projWeightReal`: holomorphic
  and real eigenspace projection weights $p_\ell(\epsilon)$, analyticity on $|\epsilon|^2 <
  (2k - 1)^{-1}$, and Taylor asymptotic $p_\ell(\epsilon) = \sqrt{k! / \ell!}\,\epsilon^{k-\ell} +
  O(\epsilon^{k-\ell+1})$.
* `Papers.arxiv_2108_01992.negEtaRedHamiltonian`,
  `Papers.arxiv_2108_01992.negEtaRedHamiltonianReal`: reduced matrix representation of
  $-\eta H$ and its $(\epsilon, \eta) = (0, k)$ specialization.

## Source correspondence

* Section 2.2 ($r_\ell$, $p_\ell$, $-\eta H$): `Papers.arxiv_2108_01992.rescaledEig`,
  `Papers.arxiv_2108_01992.projWeight`, `Papers.arxiv_2108_01992.negEtaRedHamiltonian`,
  `Papers.arxiv_2108_01992.projWeightReal_sq_one_div_sqrt`,
  `Papers.arxiv_2108_01992.negEtaRedHamiltonian_zero`.
* ``: `Papers.arxiv_2108_01992.rescaledEig_zero_sub`,
  `Papers.arxiv_2108_01992.isBigO_rescaledEig_zero_sub`.
* ``: `Papers.arxiv_2108_01992.isBigO_projWeight`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix Asymptotics Topology

namespace Papers.arxiv_2108_01992

/-! ### Rescaled eigenvalues $r_\ell(\epsilon)$ -/

/-- Rescaled Johnson graph adjacency eigenvalue
$r_\ell(\epsilon) = (k - \ell)(1 - (k + \ell)\epsilon^2) - \ell\epsilon^2$ over $\mathbb{C}$. -/
def rescaledEig (k ℓ : ℕ) (ε : ℂ) : ℂ :=
  ((k - ℓ : ℕ) : ℂ) * (1 - ((k + ℓ : ℕ) : ℂ) * ε ^ 2) - (ℓ : ℂ) * ε ^ 2

theorem rescaledEig_def (k ℓ : ℕ) (ε : ℂ) :
    rescaledEig k ℓ ε =
      ((k - ℓ : ℕ) : ℂ) * (1 - ((k + ℓ : ℕ) : ℂ) * ε ^ 2) - (ℓ : ℂ) * ε ^ 2 := rfl

/-- Real-valued rescaled Johnson graph adjacency eigenvalue over $\mathbb{R}$. -/
def rescaledEigReal (k ℓ : ℕ) (ε : ℝ) : ℝ :=
  ((k - ℓ : ℕ) : ℝ) * (1 - ((k + ℓ : ℕ) : ℝ) * ε ^ 2) - (ℓ : ℝ) * ε ^ 2

theorem rescaledEigReal_def (k ℓ : ℕ) (ε : ℝ) :
    rescaledEigReal k ℓ ε =
      ((k - ℓ : ℕ) : ℝ) * (1 - ((k + ℓ : ℕ) : ℝ) * ε ^ 2) - (ℓ : ℝ) * ε ^ 2 := rfl

@[simp, norm_cast]
theorem ofReal_rescaledEigReal (k ℓ : ℕ) (ε : ℝ) :
    ((rescaledEigReal k ℓ ε : ℝ) : ℂ) = rescaledEig k ℓ ε := by
  simp [rescaledEigReal, rescaledEig]

/-- For every $k, \ell \in \mathbb{N}$, $r_\ell$ is complex analytic everywhere. -/
@[fun_prop]
theorem analyticAt_rescaledEig (k ℓ : ℕ) (ε : ℂ) : AnalyticAt ℂ (rescaledEig k ℓ) ε := by
  unfold rescaledEig; fun_prop

/-- For every $k, \ell \in \mathbb{N}$, $r_\ell$ is real analytic everywhere. -/
@[fun_prop]
theorem analyticAt_rescaledEigReal (k ℓ : ℕ) (ε : ℝ) : AnalyticAt ℝ (rescaledEigReal k ℓ) ε := by
  unfold rescaledEigReal; fun_prop

/-- Complex conjugation commutes with $r_\ell(\epsilon)$. -/
theorem rescaledEig_conj (k ℓ : ℕ) (ε : ℂ) :
    starRingEnd ℂ (rescaledEig k ℓ ε) = rescaledEig k ℓ (starRingEnd ℂ ε) := by
  simp [rescaledEig]

@[simp]
theorem rescaledEig_zero (k ℓ : ℕ) : rescaledEig k ℓ 0 = ((k - ℓ : ℕ) : ℂ) := by
  simp [rescaledEig]

@[simp]
theorem rescaledEigReal_zero (k ℓ : ℕ) : rescaledEigReal k ℓ 0 = ((k - ℓ : ℕ) : ℝ) := by
  simp [rescaledEigReal]

/-- Exact polynomial factorization $r_0(\epsilon) - r_\ell(\epsilon) =
\ell(1 - (\ell - 1)\epsilon^2)$ for $\ell \le k$. -/
theorem rescaledEig_zero_sub {k ℓ : ℕ} (hℓ : ℓ ≤ k) (ε : ℂ) :
    rescaledEig k 0 ε - rescaledEig k ℓ ε =
      (ℓ : ℂ) * (1 - (((ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2) := by
  simp only [rescaledEig, Nat.sub_zero, Nat.add_zero, Nat.cast_sub hℓ, Nat.cast_add,
    Int.cast_sub, Int.cast_natCast, Int.cast_one]
  ring

/-- Real counterpart of $r_0(\epsilon) - r_\ell(\epsilon) = \ell(1 - (\ell - 1)\epsilon^2)$. -/
theorem rescaledEigReal_zero_sub {k ℓ : ℕ} (hℓ : ℓ ≤ k) (ε : ℝ) :
    rescaledEigReal k 0 ε - rescaledEigReal k ℓ ε =
      (ℓ : ℝ) * (1 - (((ℓ : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2) :=
  Complex.ofReal_inj.mp (by simpa using rescaledEig_zero_sub hℓ (ε : ℂ))

/-- Asymptotic difference $r_0(\epsilon) - r_\ell(\epsilon) = \ell + O(\epsilon^2)$ as
$\epsilon \to 0$ for $\ell \le k$. -/
theorem isBigO_rescaledEig_zero_sub {k ℓ : ℕ} (hℓ : ℓ ≤ k) :
    (fun ε : ℂ ↦ (rescaledEig k 0 ε - rescaledEig k ℓ ε) - (ℓ : ℂ)) =O[𝓝 0]
      (fun ε ↦ ε ^ 2) := by
  have hcongr : (fun ε : ℂ ↦ (rescaledEig k 0 ε - rescaledEig k ℓ ε) - (ℓ : ℂ)) =
      fun ε : ℂ ↦ (-((ℓ : ℂ) * (((ℓ : ℤ) - 1 : ℤ) : ℂ))) * ε ^ 2 := by
    ext ε; rw [rescaledEig_zero_sub hℓ]; ring
  rw [hcongr]
  exact (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ 2) (𝓝 0)).const_mul_left _

/-- At $\epsilon = 1 / \sqrt{n}$, $r_\ell(1 / \sqrt{n}) = \frac{1}{n}((k - \ell)(n - k - \ell)
- \ell)$ whenever $0 < n$ and $k + \ell \le n$. -/
theorem rescaledEigReal_one_div_sqrt {n k ℓ : ℕ} (hn : 0 < n) (hk : k + ℓ ≤ n) :
    rescaledEigReal k ℓ (1 / Real.sqrt n) =
      ((((k - ℓ) * (n - k - ℓ) : ℕ) : ℝ) - (ℓ : ℝ)) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : (1 / Real.sqrt n) ^ 2 = (n : ℝ)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hn'.le, one_div]
  have hsub : n - k - ℓ = n - (k + ℓ) := Nat.sub_sub n k ℓ
  rw [rescaledEigReal, hsq, hsub, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add]
  field_simp [hn'.ne']

/-! ### Principal holomorphic square root and projection weights $p_\ell(\epsilon)$ -/

/-- Principal holomorphic branch $\exp((\log z) / 2)$ of the complex square root. -/
noncomputable def holoSqrt (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z / 2)

theorem holoSqrt_def (z : ℂ) : holoSqrt z = Complex.exp (Complex.log z / 2) := rfl

private lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (.inl hz)

/-- `holoSqrt` is complex analytic on the slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem analyticAt_holoSqrt_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ holoSqrt z :=
  ((analyticAt_id.clog hz).div_const).cexp

/-- On the open right half-plane $\mathrm{Re}(z) > 0$, `holoSqrt` is complex analytic. -/
theorem analyticAt_holoSqrt {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ holoSqrt z :=
  analyticAt_holoSqrt_of_mem_slitPlane (mem_slitPlane_of_re_pos hz)

/-- For every $z \ne 0$, $(\mathrm{holoSqrt}(z))^2 = z$. -/
theorem holoSqrt_sq_of_ne_zero {z : ℂ} (hz : z ≠ 0) : holoSqrt z ^ 2 = z := by
  rw [holoSqrt, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log hz]

/-- On $\mathrm{Re}(z) > 0$, $(\mathrm{holoSqrt}(z))^2 = z$. -/
theorem holoSqrt_sq {z : ℂ} (hz : 0 < z.re) : holoSqrt z ^ 2 = z :=
  holoSqrt_sq_of_ne_zero (Complex.slitPlane_ne_zero (mem_slitPlane_of_re_pos hz))

/-- Values of `holoSqrt` are everywhere nonzero. -/
theorem holoSqrt_ne_zero (z : ℂ) : holoSqrt z ≠ 0 := Complex.exp_ne_zero _

@[simp]
theorem holoSqrt_one : holoSqrt 1 = 1 := by simp [holoSqrt]

/-- Complex conjugation commutes with `holoSqrt` on the slit plane. -/
theorem holoSqrt_conj_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    starRingEnd ℂ (holoSqrt z) = holoSqrt (starRingEnd ℂ z) := by
  rw [holoSqrt, holoSqrt, ← Complex.exp_conj, map_div₀, map_ofNat,
    Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz)]

/-- Complex conjugation commutes with `holoSqrt` when $\mathrm{Re}(z) > 0$. -/
theorem holoSqrt_conj {z : ℂ} (hz : 0 < z.re) :
    starRingEnd ℂ (holoSqrt z) = holoSqrt (starRingEnd ℂ z) :=
  holoSqrt_conj_of_mem_slitPlane (mem_slitPlane_of_re_pos hz)

/-- On the positive real axis $x > 0$, `holoSqrt` agrees with `Real.sqrt`. -/
theorem holoSqrt_ofReal {x : ℝ} (hx : 0 < x) : holoSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [holoSqrt, ← Complex.ofReal_log hx.le]
  have hdiv : ((Real.log x : ℂ) / 2) = ((Real.log x / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv, ← Complex.ofReal_exp]
  congr 1; symm
  rw [Real.sqrt_eq_iff_eq_sq hx.le (Real.exp_nonneg _), ← Real.exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, Real.exp_log hx]

/-- Holomorphic eigenspace projection weight
$p_\ell(\epsilon) = \epsilon^{k-\ell} \frac{\sqrt{k!}\,\mathrm{holoSqrt}(1 - (2\ell -
1)\epsilon^2)}{\sqrt{\ell!}\prod_{j=\ell}^k \mathrm{holoSqrt}(1 - (j - 1)\epsilon^2)}$. -/
noncomputable def projWeight (k ℓ : ℕ) (ε : ℂ) : ℂ :=
  ε ^ (k - ℓ) * (((Real.sqrt k.factorial : ℝ) : ℂ) *
    holoSqrt (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) /
    (((Real.sqrt ℓ.factorial : ℝ) : ℂ) *
      ∏ j ∈ Finset.Icc ℓ k, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2))

theorem projWeight_def (k ℓ : ℕ) (ε : ℂ) :
    projWeight k ℓ ε =
      ε ^ (k - ℓ) * (((Real.sqrt k.factorial : ℝ) : ℂ) *
        holoSqrt (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) /
        (((Real.sqrt ℓ.factorial : ℝ) : ℂ) *
          ∏ j ∈ Finset.Icc ℓ k, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) := rfl

/-- Real eigenspace projection weight $p_\ell(\epsilon)$ over $\mathbb{R}$. -/
noncomputable def projWeightReal (k ℓ : ℕ) (ε : ℝ) : ℝ :=
  ε ^ (k - ℓ) * (Real.sqrt k.factorial *
    Real.sqrt (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2)) /
    (Real.sqrt ℓ.factorial *
      ∏ j ∈ Finset.Icc ℓ k, Real.sqrt (1 - (((j : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2))

theorem projWeightReal_def (k ℓ : ℕ) (ε : ℝ) :
    projWeightReal k ℓ ε =
      ε ^ (k - ℓ) * (Real.sqrt k.factorial *
        Real.sqrt (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2)) /
        (Real.sqrt ℓ.factorial *
          ∏ j ∈ Finset.Icc ℓ k, Real.sqrt (1 - (((j : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2)) := rfl

private lemma one_sub_int_mul_sq_re_pos {k : ℕ} (hk : 1 ≤ k) {c : ℤ}
    (hc : |(c : ℝ)| ≤ ((2 * k - 1 : ℕ) : ℝ)) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    0 < (1 - (c : ℂ) * ε ^ 2).re := by
  have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * k - 1 by omega)
  have hnorm : ‖(c : ℂ) * ε ^ 2‖ < 1 := by
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    calc |(c : ℝ)| * ‖ε‖ ^ 2
        ≤ ((2 * k - 1 : ℕ) : ℝ) * ‖ε‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ < ((2 * k - 1 : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ)⁻¹ := mul_lt_mul_of_pos_left hε hk'
      _ = 1 := mul_inv_cancel₀ hk'.ne'
  have hre : ((c : ℂ) * ε ^ 2).re ≤ ‖(c : ℂ) * ε ^ 2‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]; linarith

/-- On $\|\epsilon\|^2 < (2k - 1)^{-1}$, $1 - (2\ell - 1)\epsilon^2$ has positive real part. -/
theorem projWeight_num_re_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    0 < (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2).re := by
  refine one_sub_int_mul_sq_re_pos hk ?_ hε
  have h1 : (-((2 * k - 1 : ℕ) : ℤ)) ≤ 2 * (ℓ : ℤ) - 1 := by omega
  have h2 : 2 * (ℓ : ℤ) - 1 ≤ ((2 * k - 1 : ℕ) : ℤ) := by omega
  exact abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- On $\|\epsilon\|^2 < (2k - 1)^{-1}$, every denominator radicand $1 - (j - 1)\epsilon^2$
($j \in [\ell, k]$) has positive real part. -/
theorem projWeight_den_re_pos {k ℓ j : ℕ} (hk : 1 ≤ k) (hj : j ∈ Finset.Icc ℓ k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    0 < (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2).re := by
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  refine one_sub_int_mul_sq_re_pos hk ?_ hε
  have h1 : (-((2 * k - 1 : ℕ) : ℤ)) ≤ (j : ℤ) - 1 := by omega
  have h2 : (j : ℤ) - 1 ≤ ((2 * k - 1 : ℕ) : ℤ) := by omega
  exact abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private noncomputable def projWeightFactor (k ℓ : ℕ) (ε : ℂ) : ℂ :=
  (((Real.sqrt k.factorial : ℝ) : ℂ) *
    holoSqrt (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) /
    (((Real.sqrt ℓ.factorial : ℝ) : ℂ) *
      ∏ j ∈ Finset.Icc ℓ k, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2))

private lemma projWeight_eq_pow_mul_factor (k ℓ : ℕ) (ε : ℂ) :
    projWeight k ℓ ε = ε ^ (k - ℓ) * projWeightFactor k ℓ ε := by
  rw [projWeight, projWeightFactor, mul_div_assoc]

private lemma analyticAt_holoSqrt_one_sub {c : ℤ} {ε : ℂ}
    (hre : 0 < (1 - (c : ℂ) * ε ^ 2).re) :
    AnalyticAt ℂ (fun z : ℂ ↦ holoSqrt (1 - (c : ℂ) * z ^ 2)) ε :=
  (analyticAt_holoSqrt hre).comp_of_eq
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))) rfl

private lemma analyticAt_projWeightFactor {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    AnalyticAt ℂ (projWeightFactor k ℓ) ε := by
  have hnum : AnalyticAt ℂ
      (fun z : ℂ ↦ ((Real.sqrt k.factorial : ℝ) : ℂ) *
        holoSqrt (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * z ^ 2)) ε :=
    analyticAt_const.mul (analyticAt_holoSqrt_one_sub (projWeight_num_re_pos hk hℓ hε))
  have hprod : ∀ j ∈ Finset.Icc ℓ k,
      AnalyticAt ℂ (fun z : ℂ ↦ holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * z ^ 2)) ε :=
    fun j hj ↦ analyticAt_holoSqrt_one_sub (projWeight_den_re_pos hk hj hε)
  have hfinset : ∀ s : Finset ℕ,
      (∀ j ∈ s, AnalyticAt ℂ (fun z : ℂ ↦ holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * z ^ 2)) ε) →
      AnalyticAt ℂ (fun z : ℂ ↦ ∏ j ∈ s, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * z ^ 2)) ε := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simpa using analyticAt_const
    | cons a t ha ih =>
      intro hs
      have hstep : (fun z : ℂ ↦ ∏ j ∈ Finset.cons a t ha,
          holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * z ^ 2)) =
          fun z : ℂ ↦ holoSqrt (1 - (((a : ℤ) - 1 : ℤ) : ℂ) * z ^ 2) *
            ∏ j ∈ t, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * z ^ 2) := by
        ext z; exact Finset.prod_cons ha
      rw [hstep]
      exact (hs a (Finset.mem_cons_self a t)).mul
        (ih fun j hj ↦ hs j (Finset.mem_cons.mpr (.inr hj)))
  have hden : AnalyticAt ℂ
      (fun z : ℂ ↦ ((Real.sqrt ℓ.factorial : ℝ) : ℂ) *
        ∏ j ∈ Finset.Icc ℓ k, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * z ^ 2)) ε :=
    analyticAt_const.mul (hfinset (Finset.Icc ℓ k) hprod)
  have hden_ne : (((Real.sqrt ℓ.factorial : ℝ) : ℂ) *
      ∏ j ∈ Finset.Icc ℓ k, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ holoSqrt_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr ℓ.factorial_pos))
  exact hnum.div hden hden_ne

/-- For $1 \le k$ and $\ell \le k$, $p_\ell(\epsilon)$ is complex analytic on the open disk
$\|\epsilon\|^2 < (2k - 1)^{-1}$. -/
theorem analyticAt_projWeight {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    AnalyticAt ℂ (projWeight k ℓ) ε := by
  have hfn : projWeight k ℓ = fun z ↦ z ^ (k - ℓ) * projWeightFactor k ℓ z :=
    funext (projWeight_eq_pow_mul_factor k ℓ)
  rw [hfn]
  exact (analyticAt_id.pow (k - ℓ)).mul (analyticAt_projWeightFactor hk hℓ hε)

/-- For $1 \le k$ and $\ell \le k$, $p_\ell$ is analytic on a neighborhood of the entire disk
$\{\epsilon \in \mathbb{C} \mid \|\epsilon\|^2 < (2k - 1)^{-1}\}$. -/
theorem analyticOnNhd_projWeight {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    AnalyticOnNhd ℂ (projWeight k ℓ) {ε : ℂ | ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹} :=
  fun _ hε ↦ analyticAt_projWeight hk hℓ hε

/-- For $1 \le k$ and $\ell \le k$, $p_\ell$ is complex analytic at $0$. -/
theorem analyticAt_projWeight_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    AnalyticAt ℂ (projWeight k ℓ) 0 := by
  refine analyticAt_projWeight hk hℓ ?_
  have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * k - 1 by omega)
  simpa using inv_pos.mpr hk'

/-- Rational identity for $p_\ell(\epsilon)^2$ on $\|\epsilon\|^2 < (2k - 1)^{-1}$. -/
theorem projWeight_sq {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    projWeight k ℓ ε ^ 2 =
      ε ^ (2 * (k - ℓ)) *
        ((k.factorial : ℂ) * (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) /
        ((ℓ.factorial : ℂ) *
          ∏ j ∈ Finset.Icc ℓ k, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) := by
  have hprod : (∏ j ∈ Finset.Icc ℓ k,
      holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2) ^ 2) =
      ∏ j ∈ Finset.Icc ℓ k, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2) :=
    Finset.prod_congr rfl fun j hj ↦ holoSqrt_sq (projWeight_den_re_pos hk hj hε)
  rw [projWeight, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul',
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
    holoSqrt_sq (projWeight_num_re_pos hk hℓ hε), ← Finset.prod_pow, hprod]

/-- Conjugation symmetry $\overline{p_\ell(\epsilon)} = p_\ell(\bar\epsilon)$ on
$\|\epsilon\|^2 < (2k - 1)^{-1}$. -/
theorem projWeight_conj {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    starRingEnd ℂ (projWeight k ℓ ε) = projWeight k ℓ (starRingEnd ℂ ε) := by
  have hc1 : starRingEnd ℂ (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2) =
      1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * (starRingEnd ℂ ε) ^ 2 := by
    rw [map_sub, map_one, map_mul, map_intCast, map_pow]
  have hprod : (∏ j ∈ Finset.Icc ℓ k,
      starRingEnd ℂ (holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2))) =
      ∏ j ∈ Finset.Icc ℓ k,
        holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * (starRingEnd ℂ ε) ^ 2) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [holoSqrt_conj (projWeight_den_re_pos hk hj hε), map_sub, map_one, map_mul,
      map_intCast, map_pow]
  rw [projWeight, projWeight, map_div₀, map_mul, map_mul, map_mul, map_pow, map_prod,
    Complex.conj_ofReal, Complex.conj_ofReal, holoSqrt_conj (projWeight_num_re_pos hk hℓ hε),
    hc1, hprod]

/-- On $\epsilon^2 < (2k - 1)^{-1}$, `projWeightReal` embeds to `projWeight`. -/
theorem ofReal_projWeightReal {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) {ε : ℝ}
    (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    ((projWeightReal k ℓ ε : ℝ) : ℂ) = projWeight k ℓ ε := by
  have hεc : ‖(ε : ℂ)‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    simpa [Complex.norm_real, sq_abs] using hε
  have hcast (c : ℤ) : (((1 - (c : ℝ) * ε ^ 2 : ℝ)) : ℂ) = 1 - (c : ℂ) * (ε : ℂ) ^ 2 := by
    push_cast; rfl
  have hnum_pos : 0 < 1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2 := by
    have hre := projWeight_num_re_pos hk hℓ hεc
    rwa [← hcast, Complex.ofReal_re] at hre
  have hprod : (((∏ j ∈ Finset.Icc ℓ k,
      Real.sqrt (1 - (((j : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2) : ℝ)) : ℂ) =
      ∏ j ∈ Finset.Icc ℓ k, holoSqrt (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * (ε : ℂ) ^ 2) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hden_pos : 0 < 1 - (((j : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2 := by
      have hre := projWeight_den_re_pos hk hj hεc
      rwa [← hcast, Complex.ofReal_re] at hre
    rw [← holoSqrt_ofReal hden_pos, hcast]
  rw [projWeightReal, projWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, ← holoSqrt_ofReal hnum_pos, hcast, hprod]

/-- For $\epsilon \ge 0$, `projWeightReal` is nonnegative. -/
theorem projWeightReal_nonneg (k ℓ : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ projWeightReal k ℓ ε := by
  rw [projWeightReal]
  exact div_nonneg
    (mul_nonneg (pow_nonneg hε _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _))

/-- Rational identity for `projWeightReal` squared when $\epsilon^2 < (2k - 1)^{-1}$. -/
theorem projWeightReal_sq {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) {ε : ℝ}
    (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    projWeightReal k ℓ ε ^ 2 =
      ε ^ (2 * (k - ℓ)) *
        ((k.factorial : ℝ) * (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2)) /
        ((ℓ.factorial : ℝ) *
          ∏ j ∈ Finset.Icc ℓ k, (1 - (((j : ℤ) - 1 : ℤ) : ℝ) * ε ^ 2)) := by
  have hεc : ‖(ε : ℂ)‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    simpa [Complex.norm_real, sq_abs] using hε
  refine Complex.ofReal_inj.mp ?_
  have hlhs : (((projWeightReal k ℓ ε ^ 2 : ℝ)) : ℂ) = projWeight k ℓ (ε : ℂ) ^ 2 := by
    rw [Complex.ofReal_pow, ofReal_projWeightReal hk hℓ hε]
  rw [hlhs, projWeight_sq hk hℓ hεc]
  push_cast; rfl

private lemma factorial_mul_prod_Icc_sub {n ℓ k : ℕ} (hℓ : ℓ ≤ k) (hk : k ≤ n) :
    ((n - k).factorial : ℝ) * (∏ j ∈ Finset.Icc ℓ k, ((n + 1 - j : ℕ) : ℝ)) =
      ((n - ℓ + 1).factorial : ℝ) := by
  induction k, hℓ using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton]
    have h1 : n + 1 - ℓ = n - ℓ + 1 := by omega
    rw [h1, ← Nat.cast_mul, mul_comm, ← Nat.factorial_succ]
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc]
    have hstep : ((n - (m + 1)).factorial : ℝ) * ((n + 1 - (m + 1) : ℕ) : ℝ) =
        ((n - m).factorial : ℝ) := by
      have hsub : n + 1 - (m + 1) = n - (m + 1) + 1 := by omega
      have hsub2 : n - (m + 1) + 1 = n - m := by omega
      rw [hsub, ← Nat.cast_mul, mul_comm, ← Nat.factorial_succ, hsub2]
    have hcomm : ((n - (m + 1)).factorial : ℝ) *
        (∏ j ∈ Finset.Icc ℓ m, ((n + 1 - j : ℕ) : ℝ)) * ((n + 1 - (m + 1) : ℕ) : ℝ) =
        (((n - (m + 1)).factorial : ℝ) * ((n + 1 - (m + 1) : ℕ) : ℝ)) *
          (∏ j ∈ Finset.Icc ℓ m, ((n + 1 - j : ℕ) : ℝ)) := by ring
    rw [hcomm, hstep, ih (by omega)]

/-- At $\epsilon = 1 / \sqrt{n}$ ($1 \le k$, $2k \le n$, $\ell \le k$),
$p_\ell(1 / \sqrt{n})^2 = \frac{k!(n - k)!(n - 2\ell + 1)}{\ell!(n - \ell + 1)!}$. -/
theorem projWeightReal_sq_one_div_sqrt {n k ℓ : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hℓ : ℓ ≤ k) :
    projWeightReal k ℓ (1 / Real.sqrt n) ^ 2 =
      ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((n - 2 * ℓ + 1 : ℕ) : ℝ)) /
        ((ℓ.factorial : ℝ) * ((n - ℓ + 1).factorial : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : (1 / Real.sqrt n) ^ 2 = (n : ℝ)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, one_div]
  have hdisk : (1 / Real.sqrt n) ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    rw [hsq]
    have hk_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * k - 1 by omega)
    exact inv_strictAnti₀ hk_pos (by exact_mod_cast (show 2 * k - 1 < n by omega))
  rw [projWeightReal_sq hk hℓ hdisk]
  have hpow : (1 / Real.sqrt n) ^ (2 * (k - ℓ)) = ((n : ℝ) ^ (k - ℓ))⁻¹ := by
    rw [pow_mul, hsq, inv_pow]
  have hnum_cast : (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℝ) * (n : ℝ)⁻¹) =
      ((n - 2 * ℓ + 1 : ℕ) : ℝ) / (n : ℝ) := by
    have h2l : 2 * ℓ ≤ n := by omega
    rw [Nat.cast_add, Nat.cast_sub h2l, Nat.cast_mul]; push_cast
    field_simp [hn_pos.ne']; ring
  have hprod_eq : (∏ j ∈ Finset.Icc ℓ k, (1 - (((j : ℤ) - 1 : ℤ) : ℝ) * (n : ℝ)⁻¹)) =
      (∏ j ∈ Finset.Icc ℓ k, ((n + 1 - j : ℕ) : ℝ)) / ((n : ℝ) ^ (k - ℓ + 1)) := by
    have hcard : (Finset.Icc ℓ k).card = k - ℓ + 1 := by rw [Nat.card_Icc]; omega
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    rw [Nat.cast_sub hjn, Nat.cast_add, Nat.cast_one]; push_cast
    field_simp [hn_pos.ne']; ring
  rw [hpow, hsq, hnum_cast, hprod_eq]
  have hfac := factorial_mul_prod_Icc_sub hℓ (show k ≤ n by omega)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_ne : (∏ j ∈ Finset.Icc ℓ k, ((n + 1 - j : ℕ) : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ Nat.cast_ne_zero.mpr ?_
    have := (Finset.mem_Icc.mp hj).2; omega
  have hl_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfac, pow_succ]
  field_simp [hn_pos.ne', hnk_ne, hprod_ne, hl_ne]

/-- For $\ell < k$, the projection weight vanishes at $\epsilon = 0$: $p_\ell(0) = 0$. -/
theorem projWeight_zero_of_lt {k ℓ : ℕ} (hℓ : ℓ < k) : projWeight k ℓ 0 = 0 := by
  rw [projWeight, zero_pow (by omega), zero_mul, zero_div]

/-- Real counterpart: $p_\ell(0) = 0$ for $\ell < k$. -/
theorem projWeightReal_zero_of_lt {k ℓ : ℕ} (hℓ : ℓ < k) : projWeightReal k ℓ 0 = 0 := by
  rw [projWeightReal, zero_pow (by omega), zero_mul, zero_div]

@[simp]
theorem projWeight_self_zero (k : ℕ) : projWeight k k 0 = 1 := by
  have hk_ne : ((Real.sqrt k.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr k.factorial_pos))
  simp [projWeight, hk_ne]

@[simp]
theorem projWeightReal_self_zero (k : ℕ) : projWeightReal k k 0 = 1 := by
  have hk_ne : Real.sqrt k.factorial ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr k.factorial_pos)
  simp [projWeightReal, hk_ne]

private lemma projWeightFactor_zero (k ℓ : ℕ) :
    projWeightFactor k ℓ 0 = ((Real.sqrt ((k.factorial : ℝ) / (ℓ.factorial : ℝ)) : ℝ) : ℂ) := by
  rw [projWeightFactor]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    holoSqrt_one, mul_one, Finset.prod_const_one, Real.sqrt_div (Nat.cast_nonneg _),
    Complex.ofReal_div]

/-- Leading-order Taylor asymptotic
$p_\ell(\epsilon) = \sqrt{k! / \ell!}\,\epsilon^{k-\ell} + O(\epsilon^{k-\ell+1})$ as
$\epsilon \to 0$ for $1 \le k$ and $\ell \le k$. -/
theorem isBigO_projWeight {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    (fun ε : ℂ ↦ projWeight k ℓ ε -
      ((Real.sqrt ((k.factorial : ℝ) / (ℓ.factorial : ℝ)) : ℝ) : ℂ) * ε ^ (k - ℓ)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k - ℓ + 1)) := by
  have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * k - 1 by omega)
  have hQ : AnalyticAt ℂ (projWeightFactor k ℓ) 0 :=
    analyticAt_projWeightFactor hk hℓ (by simpa using inv_pos.mpr hk')
  have hsub : (fun ε : ℂ ↦ projWeightFactor k ℓ ε - projWeightFactor k ℓ 0) =O[𝓝 0]
      (fun ε ↦ ε) := by
    simpa using hQ.differentiableAt.isBigO_sub
  have hmul := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ (k - ℓ)) (𝓝 0)).mul hsub
  refine hmul.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ?_)
  · dsimp only; rw [projWeight_eq_pow_mul_factor, projWeightFactor_zero]; ring
  · dsimp only; rw [pow_succ]

/-! ### Reduced $-\eta H$ matrix on $\mathcal{H}_{\mathrm{inv}}$ -/

/-- Matrix representation of $-\eta H = \mathrm{diag}(r_0(\epsilon), \dots, r_k(\epsilon)) +
\eta (p_\ell(\epsilon) p_{\ell'}(\epsilon))_{\ell,\ell'=0}^k$ over $\mathbb{C}$. -/
noncomputable def negEtaRedHamiltonian (k : ℕ) (ε η : ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ rescaledEig k ℓ.1 ε) +
    η • Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦ projWeight k ℓ.1 ε * projWeight k ℓ'.1 ε)

theorem negEtaRedHamiltonian_def (k : ℕ) (ε η : ℂ) :
    negEtaRedHamiltonian k ε η =
      Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ rescaledEig k ℓ.1 ε) +
        η • Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦ projWeight k ℓ.1 ε * projWeight k ℓ'.1 ε) := rfl

@[simp, grind =]
theorem negEtaRedHamiltonian_apply (k : ℕ) (ε η : ℂ) (ℓ ℓ' : Fin (k + 1)) :
    negEtaRedHamiltonian k ε η ℓ ℓ' =
      (if ℓ = ℓ' then rescaledEig k ℓ.1 ε else 0) +
        η * (projWeight k ℓ.1 ε * projWeight k ℓ'.1 ε) := by
  simp [negEtaRedHamiltonian, Matrix.diagonal]

/-- Real matrix representation of $-\eta H$ on the $(k + 1)$-dimensional invariant subspace. -/
noncomputable def negEtaRedHamiltonianReal (k : ℕ) (ε η : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ rescaledEigReal k ℓ.1 ε) +
    η • Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦ projWeightReal k ℓ.1 ε * projWeightReal k ℓ'.1 ε)

theorem negEtaRedHamiltonianReal_def (k : ℕ) (ε η : ℝ) :
    negEtaRedHamiltonianReal k ε η =
      Matrix.diagonal (fun ℓ : Fin (k + 1) ↦ rescaledEigReal k ℓ.1 ε) +
        η • Matrix.of (fun ℓ ℓ' : Fin (k + 1) ↦
          projWeightReal k ℓ.1 ε * projWeightReal k ℓ'.1 ε) := rfl

@[simp, grind =]
theorem negEtaRedHamiltonianReal_apply (k : ℕ) (ε η : ℝ) (ℓ ℓ' : Fin (k + 1)) :
    negEtaRedHamiltonianReal k ε η ℓ ℓ' =
      (if ℓ = ℓ' then rescaledEigReal k ℓ.1 ε else 0) +
        η * (projWeightReal k ℓ.1 ε * projWeightReal k ℓ'.1 ε) := by
  simp [negEtaRedHamiltonianReal, Matrix.diagonal]

/-- On $\epsilon^2 < (2k - 1)^{-1}$, `negEtaRedHamiltonianReal` maps entrywise to
`negEtaRedHamiltonian`. -/
theorem map_ofReal_negEtaRedHamiltonianReal {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) (η : ℝ) :
    (negEtaRedHamiltonianReal k ε η).map Complex.ofReal = negEtaRedHamiltonian k ε η := by
  ext ℓ ℓ'
  simp only [Matrix.map_apply, negEtaRedHamiltonianReal_apply, negEtaRedHamiltonian_apply,
    Complex.ofReal_add, Complex.ofReal_mul]
  rw [ofReal_projWeightReal hk (Nat.le_of_lt_succ ℓ.2) hε,
    ofReal_projWeightReal hk (Nat.le_of_lt_succ ℓ'.2) hε]
  split_ifs <;> simp

/-- The real reduced $-\eta H$ matrix equals its transpose for all $(k, \epsilon, \eta)$. -/
@[simp]
theorem transpose_negEtaRedHamiltonianReal (k : ℕ) (ε η : ℝ) :
    (negEtaRedHamiltonianReal k ε η)ᵀ = negEtaRedHamiltonianReal k ε η := by
  ext ℓ ℓ'
  simp only [Matrix.transpose_apply, negEtaRedHamiltonianReal_apply]
  by_cases h : ℓ' = ℓ
  · subst h; ring
  · have h' : ℓ ≠ ℓ' := Ne.symm h
    simp only [h, h', ↓reduceIte, zero_add]; ring

/-- At $(\epsilon, \eta) = (0, k)$, $-\eta H = \mathrm{diag}(k, k - 1, \dots, 1, k)$. -/
theorem negEtaRedHamiltonian_zero (k : ℕ) :
    negEtaRedHamiltonian k 0 k =
      Matrix.diagonal (fun ℓ : Fin (k + 1) ↦
        if (ℓ : ℕ) = k then (k : ℂ) else ((k - ℓ.1 : ℕ) : ℂ)) := by
  ext ℓ ℓ'
  rw [negEtaRedHamiltonian_apply, rescaledEig_zero]
  by_cases hdiag : ℓ = ℓ'
  · subst hdiag
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    by_cases hlast : (ℓ : ℕ) = k
    · simp [hlast]
    · have hlt : ℓ.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.2) hlast
      simp [hlast, projWeight_zero_of_lt hlt]
  · simp only [hdiag, ↓reduceIte, Matrix.diagonal_apply_ne _ hdiag, zero_add]
    by_cases hℓ : ℓ.1 < k
    · simp [projWeight_zero_of_lt hℓ]
    · have hℓ_eq : ℓ.1 = k := Nat.eq_of_le_of_lt_succ (not_lt.mp hℓ) ℓ.2
      have hℓ'_lt : ℓ'.1 < k :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ'.2) fun h' ↦ hdiag (Fin.ext (hℓ_eq.trans h'.symm))
      simp [projWeight_zero_of_lt hℓ'_lt]

/-- Real counterpart of $-\eta H = \mathrm{diag}(k, k - 1, \dots, 1, k)$ at $(0, k)$. -/
theorem negEtaRedHamiltonianReal_zero (k : ℕ) :
    negEtaRedHamiltonianReal k 0 k =
      Matrix.diagonal (fun ℓ : Fin (k + 1) ↦
        if (ℓ : ℕ) = k then (k : ℝ) else ((k - ℓ.1 : ℕ) : ℝ)) := by
  ext ℓ ℓ'
  rw [negEtaRedHamiltonianReal_apply, rescaledEigReal_zero]
  by_cases hdiag : ℓ = ℓ'
  · subst hdiag
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    by_cases hlast : (ℓ : ℕ) = k
    · simp [hlast]
    · have hlt : ℓ.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.2) hlast
      simp [hlast, projWeightReal_zero_of_lt hlt]
  · simp only [hdiag, ↓reduceIte, Matrix.diagonal_apply_ne _ hdiag, zero_add]
    by_cases hℓ : ℓ.1 < k
    · simp [projWeightReal_zero_of_lt hℓ]
    · have hℓ_eq : ℓ.1 = k := Nat.eq_of_le_of_lt_succ (not_lt.mp hℓ) ℓ.2
      have hℓ'_lt : ℓ'.1 < k :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ'.2) fun h' ↦ hdiag (Fin.ext (hℓ_eq.trans h'.symm))
      simp [projWeightReal_zero_of_lt hℓ'_lt]

end Papers.arxiv_2108_01992
