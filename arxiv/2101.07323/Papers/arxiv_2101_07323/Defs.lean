module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Analysis.IntegralEquation.VolterraDeconv
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

/-!
# Foundational Definitions for Non-Local Telegraph Equations and Subdiffusion

Core mathematical definitions and canonical carrier bridges for `arXiv:2101.07323v1`, proved under
standard Lean axioms:

- Condition $(\mathcal{PC})$ on Sonine Volterra kernel pairs (`IsPCKernelPair`, `IsPCKernel`) and
  the Riemann–Liouville fractional power kernel $g_\beta(t) = t^{\beta - 1} / \Gamma(\beta)$
  (`rlKernel`).
- Completely monotone functions (`TauCeti.IsCompletelyMonotoneOnIoi`) and open-half-line Bernstein
  functions (`IsBernsteinOnIoi`) with derivative and `TauCeti.IsBernsteinFunction` bridges.
- Complex and real integral scalar Volterra resolvents (`complexHalfLineConv`,
  `IsComplexScalarResolvent`, `complexScalarResolvent`, `scalarResolvent`, `IsScalarResolvent`).
- Iterated distributed-order kernels $\Theta_n(t, x)$ and $\theta_n(t)$ (`iterDistKernel`,
  `thetaKernel`) and iterated logarithms $\log^{[n]}(t)$ (`iterLog`).
- Goldstein–Kac classical telegraph law (`kacTelegraphLaw`), $(\mathcal{PC})$ inverse-subordinator
  law (`pcSubordinatorLaw`), subordinated non-local telegraph fundamental solution law
  (`telegraphFundamentalLaw`), non-local telegraph Fourier-mode PDE predicate
  (`IsTelegraphFundamentalCharFun`), and genuine spatial probability variance
  (`telegraphVariance`).
- Subordinated $d$-dimensional subdiffusion fundamental solution law (`subdiffusionFundamentalLaw`)
  and genuine spatial mean square displacement (`subdiffusionMSD`).

## Main declarations

- `Papers.arxiv_2101_07323.IsPCKernelPair`, `Papers.arxiv_2101_07323.IsPCKernel`
- `Papers.arxiv_2101_07323.rlKernel`
- `Papers.arxiv_2101_07323.IsBernsteinOnIoi`
- `Papers.arxiv_2101_07323.complexHalfLineConv`,
  `Papers.arxiv_2101_07323.complexScalarResolvent`,
  `Papers.arxiv_2101_07323.IsComplexScalarResolvent`,
  `Papers.arxiv_2101_07323.scalarResolvent`,
  `Papers.arxiv_2101_07323.IsScalarResolvent`
- `Papers.arxiv_2101_07323.iterDistKernel`, `Papers.arxiv_2101_07323.thetaKernel`,
  `Papers.arxiv_2101_07323.iterLog`
- `Papers.arxiv_2101_07323.kacUnitKernel`, `Papers.arxiv_2101_07323.kacTelegraphLaw`,
  `Papers.arxiv_2101_07323.pcSubordinatorLaplace`,
  `Papers.arxiv_2101_07323.pcSubordinatorLaw`,
  `Papers.arxiv_2101_07323.telegraphFundamentalLaw`,
  `Papers.arxiv_2101_07323.IsTelegraphFundamentalCharFun`,
  `Papers.arxiv_2101_07323.telegraphVariance`
- `Papers.arxiv_2101_07323.heatFundamentalLaw`,
  `Papers.arxiv_2101_07323.subdiffusionFundamentalLaw`,
  `Papers.arxiv_2101_07323.subdiffusionMSD`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (``, ``, condition $(\mathcal{PC})$,
  ``): `IsPCKernelPair`, `IsPCKernel`, `rlKernel`, `telegraphFundamentalLaw`,
  `IsTelegraphFundamentalCharFun`, `telegraphVariance`.
- Section 2 (``, ``, ``,
  ``, ``):
  `isCompletelyMonotoneOnIoi_iff_iteratedDeriv`, `IsBernsteinOnIoi`, `complexScalarResolvent`,
  `IsComplexScalarResolvent`, `scalarResolvent`, `IsScalarResolvent`,
  `exists_slowlyVarying_mul_rpow_of_isRegularlyVarying`.
- Section 3 (``, ``, iterated logarithm $\log^{[n]}$):
  `iterDistKernel`, `thetaKernel`, `iterLog`.
- Section 4 (``, ``): `subdiffusionFundamentalLaw`,
  `subdiffusionMSD`.

## Formalization Notes

None in this module; see `Papers/arxiv_2101_07323/README.md` (`## Formalization Notes`) for
compiled-source discrepancies analyzed in downstream modules.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff

/-! ### 1. Condition $(\mathcal{PC})$ and Fractional Power Kernels -/

/-- A pair $(k, \ell)$ of kernels on $\mathbb{R}_+$ satisfies condition $(\mathcal{PC})$ if
$k \in L^1_{\mathrm{loc}}([0, \infty))$ is nonnegative and nonincreasing on $(0, \infty)$,
$\ell \in L^1_{\mathrm{loc}}([0, \infty))$, and $(k * \ell)(t) = 1$ for every $t > 0$. -/
def IsPCKernelPair (k ℓ : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn k (Ici 0) volume ∧
    (∀ t > 0, 0 ≤ k t) ∧
    AntitoneOn k (Ioi 0) ∧
    LocallyIntegrableOn ℓ (Ici 0) volume ∧
    ∀ t > 0, halfLineConv k ℓ t = 1

theorem isPCKernelPair_def (k ℓ : ℝ → ℝ) :
    IsPCKernelPair k ℓ =
      (LocallyIntegrableOn k (Ici 0) volume ∧
        (∀ t > 0, 0 ≤ k t) ∧
        AntitoneOn k (Ioi 0) ∧
        LocallyIntegrableOn ℓ (Ici 0) volume ∧
        ∀ t > 0, halfLineConv k ℓ t = 1) := by rfl

@[simp, grind =]
theorem isPCKernelPair_iff {k ℓ : ℝ → ℝ} :
    IsPCKernelPair k ℓ ↔
      LocallyIntegrableOn k (Ici 0) volume ∧
        (∀ t > 0, 0 ≤ k t) ∧
        AntitoneOn k (Ioi 0) ∧
        LocallyIntegrableOn ℓ (Ici 0) volume ∧
        ∀ t > 0, halfLineConv k ℓ t = 1 := by rfl

theorem IsPCKernelPair.locIntegrable_left {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    LocallyIntegrableOn k (Ici 0) volume := h.1

theorem IsPCKernelPair.nonneg_left {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) {t : ℝ} (ht : 0 < t) :
    0 ≤ k t := h.2.1 t ht

theorem IsPCKernelPair.antitoneOn_left {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    AntitoneOn k (Ioi 0) := h.2.2.1

theorem IsPCKernelPair.locIntegrable_right {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    LocallyIntegrableOn ℓ (Ici 0) volume := h.2.2.2.1

theorem IsPCKernelPair.conv_eq_one {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) {t : ℝ} (ht : 0 < t) :
    halfLineConv k ℓ t = 1 := h.2.2.2.2 t ht

/-- A kernel $k \colon \mathbb{R} \to \mathbb{R}$ is of type $(\mathcal{PC})$ if there exists a
conjugate kernel $\ell$ such that $(k, \ell) \in (\mathcal{PC})$. -/
def IsPCKernel (k : ℝ → ℝ) : Prop :=
  ∃ ℓ : ℝ → ℝ, IsPCKernelPair k ℓ

theorem isPCKernel_def (k : ℝ → ℝ) :
    IsPCKernel k = ∃ ℓ : ℝ → ℝ, IsPCKernelPair k ℓ := by rfl

@[simp, grind =]
theorem isPCKernel_iff {k : ℝ → ℝ} :
    IsPCKernel k ↔ ∃ ℓ : ℝ → ℝ, IsPCKernelPair k ℓ := by rfl

/-- Standard Riemann–Liouville fractional power kernel $g_\beta(t) = t^{\beta - 1} / \Gamma(\beta)$
for $\beta > 0$ and $t > 0$. -/
def rlKernel (β t : ℝ) : ℝ :=
  t ^ (β - 1) / Real.Gamma β

theorem rlKernel_def (β : ℝ) :
    rlKernel β = fun t ↦ t ^ (β - 1) / Real.Gamma β := by rfl

@[simp, grind =]
theorem rlKernel_apply (β t : ℝ) :
    rlKernel β t = t ^ (β - 1) / Real.Gamma β := by rfl

/-- At $\beta = 1$, the Riemann–Liouville kernel $g_1$ is identically $1$. -/
theorem rlKernel_one (t : ℝ) :
    rlKernel 1 t = 1 := by
  simp [rlKernel_apply, sub_self, Real.rpow_zero, Real.Gamma_one]

/-! ### 2. Completely Monotone, Bernstein, and Regularly Varying Function Bridges -/

/-- Exact open-half-line derivative characterization of completely monotone functions
$(\mathcal{CM})$: $f$ is smooth on $(0, \infty)$ and $(-1)^n f^{(n)}(\lambda) \ge 0$ for all
$n \in \mathbb{N}$ and $\lambda > 0$. -/
theorem isCompletelyMonotoneOnIoi_iff_iteratedDeriv {f : ℝ → ℝ} :
    TauCeti.IsCompletelyMonotoneOnIoi f ↔
      ContDiffOn ℝ ∞ f (Ioi 0) ∧
        ∀ (n : ℕ) (t : ℝ), 0 < t → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f t := by
  rw [TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn,
    TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
      isOpen_Ioi.uniqueDiffOn]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hmem : t ∈ Ioi (0 : ℝ) := ht
    simpa [iteratedDerivWithin_of_isOpen isOpen_Ioi hmem] using h t hmem
  · simpa [iteratedDerivWithin_of_isOpen isOpen_Ioi ht] using h t ht

/-- An infinitely differentiable function $f \colon (0, \infty) \to \mathbb{R}$ belongs to the
open-half-line Bernstein class $(\mathcal{BF})$ if $f(\lambda) \ge 0$ for all $\lambda > 0$ and
its derivative $f'$ is completely monotone on $(0, \infty)$. -/
def IsBernsteinOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧
    (∀ t > 0, 0 ≤ f t) ∧
    TauCeti.IsCompletelyMonotoneOnIoi (deriv f)

theorem isBernsteinOnIoi_def (f : ℝ → ℝ) :
    IsBernsteinOnIoi f =
      (ContDiffOn ℝ ∞ f (Ioi 0) ∧
        (∀ t > 0, 0 ≤ f t) ∧
        TauCeti.IsCompletelyMonotoneOnIoi (deriv f)) := by rfl

@[simp, grind =]
theorem isBernsteinOnIoi_iff {f : ℝ → ℝ} :
    IsBernsteinOnIoi f ↔
      ContDiffOn ℝ ∞ f (Ioi 0) ∧
        (∀ t > 0, 0 ≤ f t) ∧
        TauCeti.IsCompletelyMonotoneOnIoi (deriv f) := by rfl

/-- Every `TauCeti.IsBernsteinFunction` on $[0, \infty)$ restricts to an open-half-line Bernstein
function in $(\mathcal{BF})$. -/
theorem isBernsteinOnIoi_of_isBernsteinFunction {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) :
    IsBernsteinOnIoi f :=
  ⟨hf.contDiffOn, fun _ ht ↦ hf.nonneg ht.le, hf.deriv_isCompletelyMonotoneOnIoi⟩

/-- Factoring a regularly varying function $F \colon (0, \infty) \to (0, \infty)$ of index
$\varrho$ as $F(x) = x^\varrho L(x)$ on $(0, \infty)$ with $L$ slowly varying and positive on
$(0, \infty)$. -/
theorem exists_slowlyVarying_mul_rpow_of_isRegularlyVarying {F : ℝ → ℝ} {ϱ : ℝ}
    (hF_pos : ∀ x > 0, 0 < F x) (hF : IsRegularlyVarying F ϱ) :
    ∃ L : ℝ → ℝ, (∀ x > 0, 0 < L x) ∧ IsSlowlyVarying L ∧ ∀ x > 0, F x = x ^ ϱ * L x := by
  refine ⟨fun x ↦ x ^ (-ϱ) * F x, fun x hx ↦ mul_pos (Real.rpow_pos_of_pos hx _) (hF_pos x hx),
    isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hF, fun x hx ↦ ?_⟩
  rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]

/-! ### 3. Integral Scalar Volterra Resolvents -/

/-- Causal half-line convolution $(f * g)(t) = \int_0^t f(s) g(t - s)\,\mathrm{d}s$ for
complex-valued kernels. -/
def complexHalfLineConv (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Icc 0 t, f s * g (t - s)

theorem complexHalfLineConv_def (f g : ℝ → ℂ) :
    complexHalfLineConv f g = fun t ↦ ∫ s in Icc 0 t, f s * g (t - s) := by rfl

@[simp, grind =]
theorem complexHalfLineConv_apply (f g : ℝ → ℂ) (t : ℝ) :
    complexHalfLineConv f g t = ∫ s in Icc 0 t, f s * g (t - s) := by rfl

/-- Iterated complex half-line convolution powers $\ell^{*(n+1)}$ on $[0, \infty)$. -/
def complexHalfLineConvIter (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => (Ici (0 : ℝ)).indicator f
  | n + 1 => complexHalfLineConv (complexHalfLineConvIter f n) f

@[simp]
theorem complexHalfLineConvIter_zero (f : ℝ → ℂ) (t : ℝ) :
    complexHalfLineConvIter f 0 t = (Ici (0 : ℝ)).indicator f t := by rfl

@[simp]
theorem complexHalfLineConvIter_succ (f : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    complexHalfLineConvIter f (n + 1) t =
      complexHalfLineConv (complexHalfLineConvIter f n) f t := by rfl

/-- Canonical complex integral scalar resolvent $r_\eta(t) = \sum_{n=0}^\infty (-\eta)^n
\ell^{*(n+1)}(t)$ associated to $\eta \in \mathbb{C}$ and $\ell \colon \mathbb{R} \to \mathbb{C}$.
-/
def complexScalarResolvent (η : ℂ) (ℓ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, (-η) ^ n * complexHalfLineConvIter ℓ n t

theorem complexScalarResolvent_def (η : ℂ) (ℓ : ℝ → ℂ) :
    complexScalarResolvent η ℓ =
      fun t ↦ ∑' n : ℕ, (-η) ^ n * complexHalfLineConvIter ℓ n t := by rfl

@[simp, grind =]
theorem complexScalarResolvent_apply (η : ℂ) (ℓ : ℝ → ℂ) (t : ℝ) :
    complexScalarResolvent η ℓ t = ∑' n : ℕ, (-η) ^ n * complexHalfLineConvIter ℓ n t := by rfl

/-- Predicate stating that $r \colon \mathbb{R} \to \mathbb{C}$ is a locally integrable solution of
the complex scalar Volterra equation $r(t) + \eta (r * \ell)(t) = \ell(t)$ almost everywhere on
$(0, \infty)$. -/
def IsComplexScalarResolvent (η : ℂ) (ℓ r : ℝ → ℂ) : Prop :=
  LocallyIntegrableOn r (Ici 0) volume ∧
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), r t + η * complexHalfLineConv r ℓ t = ℓ t

theorem isComplexScalarResolvent_def (η : ℂ) (ℓ r : ℝ → ℂ) :
    IsComplexScalarResolvent η ℓ r =
      (LocallyIntegrableOn r (Ici 0) volume ∧
        ∀ᵐ t ∂(volume.restrict (Ioi 0)), r t + η * complexHalfLineConv r ℓ t = ℓ t) := by rfl

@[simp, grind =]
theorem isComplexScalarResolvent_iff {η : ℂ} {ℓ r : ℝ → ℂ} :
    IsComplexScalarResolvent η ℓ r ↔
      LocallyIntegrableOn r (Ici 0) volume ∧
        ∀ᵐ t ∂(volume.restrict (Ioi 0)), r t + η * complexHalfLineConv r ℓ t = ℓ t := by rfl

/-- Canonical real integral scalar resolvent $r_\eta(t) = \sum_{n=0}^\infty (-\eta)^n
\ell^{*(n+1)}(t)$ associated to $\eta \in \mathbb{R}$ and
$\ell \in L^1_{\mathrm{loc}}([0, \infty))$. -/
def scalarResolvent (η : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (-η) ^ n * halfLineConvIter ℓ n t

theorem scalarResolvent_def (η : ℝ) (ℓ : ℝ → ℝ) :
    scalarResolvent η ℓ = fun t ↦ ∑' n : ℕ, (-η) ^ n * halfLineConvIter ℓ n t := by rfl

@[simp, grind =]
theorem scalarResolvent_apply (η : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    scalarResolvent η ℓ t = ∑' n : ℕ, (-η) ^ n * halfLineConvIter ℓ n t := by rfl

/-- At $\eta = 0$, the scalar resolvent $r_0$ coincides with $\ell$ on $[0, \infty)$. -/
theorem scalarResolvent_zero_eta (ℓ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    scalarResolvent 0 ℓ t = ℓ t := by
  have hmem : t ∈ Ici (0 : ℝ) := ht
  rw [scalarResolvent_apply, tsum_eq_single 0]
  · simp [halfLineConvIter_zero, indicator_of_mem hmem]
  · intro n hn
    simp [zero_pow hn]

/-- Predicate stating that $r \colon \mathbb{R} \to \mathbb{R}$ is a locally integrable solution of
the real scalar Volterra equation $r(t) + \eta (r * \ell)(t) = \ell(t)$ almost everywhere on
$(0, \infty)$. -/
def IsScalarResolvent (η : ℝ) (ℓ r : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn r (Ici 0) volume ∧
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), r t + η * halfLineConv r ℓ t = ℓ t

theorem isScalarResolvent_def (η : ℝ) (ℓ r : ℝ → ℝ) :
    IsScalarResolvent η ℓ r =
      (LocallyIntegrableOn r (Ici 0) volume ∧
        ∀ᵐ t ∂(volume.restrict (Ioi 0)), r t + η * halfLineConv r ℓ t = ℓ t) := by rfl

@[simp, grind =]
theorem isScalarResolvent_iff {η : ℝ} {ℓ r : ℝ → ℝ} :
    IsScalarResolvent η ℓ r ↔
      LocallyIntegrableOn r (Ici 0) volume ∧
        ∀ᵐ t ∂(volume.restrict (Ioi 0)), r t + η * halfLineConv r ℓ t = ℓ t := by rfl

/-! ### 4. Iterated Distributed-Order Kernels and Iterated Logarithms -/

/-- Recursive distributed-order family $\Theta_n(t, x)$ ($1$-indexed so `iterDistKernel 1` is
$\Theta_1(t, x) = \int_0^x g_\alpha(t)\,\mathrm{d}\alpha$ and
`iterDistKernel (n + 1) t x` is $\int_0^x \Theta_n(t, y)\,\mathrm{d}y$ for $n \ge 1$). -/
def iterDistKernel : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, t, x => ∫ α in (0 : ℝ)..x, rlKernel α t
  | n + 2, t, x => ∫ y in (0 : ℝ)..x, iterDistKernel (n + 1) t y

@[simp]
theorem iterDistKernel_zero (t x : ℝ) :
    iterDistKernel 0 t x = 0 := by rfl

@[simp]
theorem iterDistKernel_one (t x : ℝ) :
    iterDistKernel 1 t x = ∫ α in (0 : ℝ)..x, rlKernel α t := by rfl

@[simp]
theorem iterDistKernel_succ_succ (n : ℕ) (t x : ℝ) :
    iterDistKernel (n + 2) t x = ∫ y in (0 : ℝ)..x, iterDistKernel (n + 1) t y := by rfl

/-- Iterated distributed-order kernel $\theta_n(t) = \Theta_n(t, 1)$ for $n \ge 1$. -/
def thetaKernel (n : ℕ) (t : ℝ) : ℝ :=
  iterDistKernel n t 1

theorem thetaKernel_def (n : ℕ) :
    thetaKernel n = fun t ↦ iterDistKernel n t 1 := by rfl

@[simp, grind =]
theorem thetaKernel_apply (n : ℕ) (t : ℝ) :
    thetaKernel n t = iterDistKernel n t 1 := by rfl

/-- $n$-fold iterated natural logarithm $\log^{[n]}(t) = (\log \circ \cdots \circ \log)(t)$. -/
def iterLog (n : ℕ) (t : ℝ) : ℝ :=
  Real.log^[n] t

theorem iterLog_def (n : ℕ) :
    iterLog n = Real.log^[n] := by rfl

theorem iterLog_apply (n : ℕ) (t : ℝ) :
    iterLog n t = Real.log^[n] t := by rfl

@[simp, grind =]
theorem iterLog_zero (t : ℝ) :
    iterLog 0 t = t := by rfl

/-- Single-fold iterated logarithm $\log^{[1]}(t) = \log t$. -/
theorem iterLog_one (t : ℝ) :
    iterLog 1 t = Real.log t := by rfl

@[simp, grind =]
theorem iterLog_succ_apply (n : ℕ) (t : ℝ) :
    iterLog (n + 1) t = Real.log (iterLog n t) := by
  exact Function.iterate_succ_apply' Real.log n t

/-! ### 5. Subordinated Telegraph and Subdiffusion Fundamental Laws and Moments -/

/-- Rescaled interior Bessel-series density on $(-1, 1)$ of the classical $1$-dimensional
Goldstein–Kac telegraph process at dimensionless parameter $a = \eta \tau / 2$. -/
def kacUnitKernel (a x : ℝ) : ℝ :=
  (a * Real.exp (-a) / 2) *
    ∑' m : ℕ, (a ^ 2 / 4) ^ m *
      (1 / ((m.factorial : ℝ) ^ 2) +
        a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
      (1 - x ^ 2) ^ m

theorem kacUnitKernel_def (a : ℝ) :
    kacUnitKernel a = fun x ↦
      (a * Real.exp (-a) / 2) *
        ∑' m : ℕ, (a ^ 2 / 4) ^ m *
          (1 / ((m.factorial : ℝ) ^ 2) +
            a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          (1 - x ^ 2) ^ m := by rfl

@[simp, grind =]
theorem kacUnitKernel_apply (a x : ℝ) :
    kacUnitKernel a x =
      (a * Real.exp (-a) / 2) *
        ∑' m : ℕ, (a ^ 2 / 4) ^ m *
          (1 / ((m.factorial : ℝ) ^ 2) +
            a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          (1 - x ^ 2) ^ m := by rfl

/-- Dimensionless Goldstein–Kac probability law on $[-1, 1]$ combining the wavefront Dirac atoms
$\frac{1}{2}\mathrm{e}^{-a}(\delta_{-1} + \delta_1)$ with the absolutely continuous interior
density `kacUnitKernel a`. -/
def kacUnitLaw (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (Real.exp (-a) / 2)) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) +
    (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (kacUnitKernel a x))

theorem kacUnitLaw_def (a : ℝ) :
    kacUnitLaw a =
      (ENNReal.ofReal (Real.exp (-a) / 2)) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) +
        (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
          (fun x ↦ ENNReal.ofReal (kacUnitKernel a x)) := by rfl

/-- Classical $1$-dimensional Goldstein–Kac telegraph law on $\mathbb{R}$ at operational time
$\tau \ge 0$ with damping $\eta > 0$ and squared speed $\nu > 0$. -/
def kacTelegraphLaw (η ν : ℝ) (τ : ℝ≥0) : Measure ℝ :=
  (kacUnitLaw (η * (τ : ℝ) / 2)).map (fun x : ℝ ↦ Real.sqrt ν * (τ : ℝ) * x)

theorem kacTelegraphLaw_def (η ν : ℝ) (τ : ℝ≥0) :
    kacTelegraphLaw η ν τ =
      (kacUnitLaw (η * (τ : ℝ) / 2)).map (fun x : ℝ ↦ Real.sqrt ν * (τ : ℝ) * x) := by rfl

/-- Laplace exponent profile $s \mapsto 1 - s (1 * r_s)(t)$ of the $(\mathcal{PC})$ inverse
subordinator at physical time $t$. -/
def pcSubordinatorLaplace (ℓ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  1 - s * halfLineConv 1 (scalarResolvent s ℓ) t

theorem pcSubordinatorLaplace_def (ℓ : ℝ → ℝ) (t : ℝ) :
    pcSubordinatorLaplace ℓ t = fun s ↦ 1 - s * halfLineConv 1 (scalarResolvent s ℓ) t := by rfl

@[simp, grind =]
theorem pcSubordinatorLaplace_apply (ℓ : ℝ → ℝ) (t s : ℝ) :
    pcSubordinatorLaplace ℓ t s = 1 - s * halfLineConv 1 (scalarResolvent s ℓ) t := by rfl

/-- Operational-time probability law $\nu_t$ on $\mathbb{R}_{\ge 0}$ associated to a
$(\mathcal{PC})$ kernel pair via the Hausdorff–Bernstein–Widder measure of
$s \mapsto 1 - s (1 * r_s)(t)$. -/
def pcSubordinatorLaw (ℓ : ℝ → ℝ) (t : ℝ) : Measure ℝ≥0 :=
  if t ≤ 0 then Measure.dirac 0 else TauCeti.bernsteinMeasure (pcSubordinatorLaplace ℓ t)

theorem pcSubordinatorLaw_def (ℓ : ℝ → ℝ) (t : ℝ) :
    pcSubordinatorLaw ℓ t =
      if t ≤ 0 then Measure.dirac 0 else TauCeti.bernsteinMeasure (pcSubordinatorLaplace ℓ t) := by
  rfl

@[simp]
theorem pcSubordinatorLaw_of_nonpos (ℓ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    pcSubordinatorLaw ℓ t = Measure.dirac 0 := by
  simp [pcSubordinatorLaw_def, ht]

theorem pcSubordinatorLaw_of_pos (ℓ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    pcSubordinatorLaw ℓ t = TauCeti.bernsteinMeasure (pcSubordinatorLaplace ℓ t) := by
  simp [pcSubordinatorLaw_def, not_le.mpr ht]

/-- Subordinated fundamental solution probability law $P_t$ on $\mathbb{R}$ of the non-local in
time telegraph equation $\partial_t^2 (k * k * u) + \eta \partial_t (k * u) - \nu \partial_z^2 u
= 0$ with Dirac initial position $u(0, \cdot) = \delta_0$ and zero initial velocity. -/
def telegraphFundamentalLaw (η ν : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  (pcSubordinatorLaw ℓ t).bind (kacTelegraphLaw η ν)

theorem telegraphFundamentalLaw_def (η ν : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    telegraphFundamentalLaw η ν ℓ t = (pcSubordinatorLaw ℓ t).bind (kacTelegraphLaw η ν) := by rfl

/-- Spatial Fourier-mode formulation of the non-local in time telegraph fundamental-solution
problem: for every spatial frequency $\xi \in \mathbb{R}$, $t \mapsto \varphi(t, \xi)$ is
continuous on $[0, \infty)$ with $\varphi(0, \xi) = 1$, the convolution integrands for
$G_c := k * (\varphi(\cdot, \xi) - 1)$ and $F_c := k * G_c$ are integrable on $[0, t]$ for every
$t > 0$, both $G_c$ and $F_c$ are continuous on $[0, \infty)$ with right limit $0$ at $0^+$,
$F_c$ is genuinely differentiable at $0$ with `HasDerivAt F_c 0 0`, and for every $t > 0$ the
functions $G_c$, $F_c$, and `deriv F_c` are differentiable at $t$ and satisfy the second-order
Caputo–Volterra telegraph equation
$\partial_t^2 (k * k * (\varphi(\cdot, \xi) - 1))(t) +
\eta \partial_t (k * (\varphi(\cdot, \xi) - 1))(t) + \nu \xi^2 \varphi(t, \xi) = 0$. -/
def IsTelegraphFundamentalCharFun (η ν : ℝ) (k : ℝ → ℝ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ ξ : ℝ,
    ContinuousOn (fun t ↦ φ t ξ) (Ici 0) ∧
      φ 0 ξ = 1 ∧
      (∀ t > 0, IntegrableOn (fun s ↦ (k s : ℂ) * (φ (t - s) ξ - 1)) (Icc 0 t) volume) ∧
      ContinuousOn (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) (Ici 0) ∧
      Tendsto (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ t > 0, IntegrableOn (fun s ↦ (k s : ℂ) *
        complexHalfLineConv (fun u ↦ (k u : ℂ)) (fun u ↦ φ u ξ - 1) (t - s))
        (Icc 0 t) volume) ∧
      ContinuousOn (complexHalfLineConv (fun s ↦ (k s : ℂ))
        (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) (Ici 0) ∧
      Tendsto (complexHalfLineConv (fun s ↦ (k s : ℂ))
        (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)))
        (𝓝[>] 0) (𝓝 0) ∧
      HasDerivAt (complexHalfLineConv (fun s ↦ (k s : ℂ))
        (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) 0 0 ∧
      ∀ t > 0,
        DifferentiableAt ℝ
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t ∧
          DifferentiableAt ℝ (complexHalfLineConv (fun s ↦ (k s : ℂ))
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) t ∧
          DifferentiableAt ℝ (deriv (complexHalfLineConv (fun s ↦ (k s : ℂ))
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)))) t ∧
          iteratedDeriv 2 (complexHalfLineConv (fun s ↦ (k s : ℂ))
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) t +
            (η : ℂ) * deriv (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t +
            (ν * ξ ^ 2 : ℂ) * φ t ξ = 0

theorem isTelegraphFundamentalCharFun_def (η ν : ℝ) (k : ℝ → ℝ) (φ : ℝ → ℝ → ℂ) :
    IsTelegraphFundamentalCharFun η ν k φ =
      ∀ ξ : ℝ,
        ContinuousOn (fun t ↦ φ t ξ) (Ici 0) ∧
          φ 0 ξ = 1 ∧
          (∀ t > 0, IntegrableOn (fun s ↦ (k s : ℂ) * (φ (t - s) ξ - 1)) (Icc 0 t) volume) ∧
          ContinuousOn (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) (Ici 0) ∧
          Tendsto (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))
            (𝓝[>] 0) (𝓝 0) ∧
          (∀ t > 0, IntegrableOn (fun s ↦ (k s : ℂ) *
            complexHalfLineConv (fun u ↦ (k u : ℂ)) (fun u ↦ φ u ξ - 1) (t - s))
            (Icc 0 t) volume) ∧
          ContinuousOn (complexHalfLineConv (fun s ↦ (k s : ℂ))
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) (Ici 0) ∧
          Tendsto (complexHalfLineConv (fun s ↦ (k s : ℂ))
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)))
            (𝓝[>] 0) (𝓝 0) ∧
          HasDerivAt (complexHalfLineConv (fun s ↦ (k s : ℂ))
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) 0 0 ∧
          ∀ t > 0,
            DifferentiableAt ℝ
                (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t ∧
              DifferentiableAt ℝ (complexHalfLineConv (fun s ↦ (k s : ℂ))
                (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) t ∧
              DifferentiableAt ℝ (deriv (complexHalfLineConv (fun s ↦ (k s : ℂ))
                (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)))) t ∧
              iteratedDeriv 2 (complexHalfLineConv (fun s ↦ (k s : ℂ))
                (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))) t +
                (η : ℂ) *
                  deriv (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t +
                (ν * ξ ^ 2 : ℂ) * φ t ξ = 0 := by rfl

/-- Variance $\mathrm{Var}[X(t)]$ of the stochastic process $X(t)$ whose distribution at time $t$
is the non-local telegraph fundamental solution law `telegraphFundamentalLaw η ν ℓ t`, defined via
Mathlib's canonical `ProbabilityTheory.variance`. -/
def telegraphVariance (η ν : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) : ℝ :=
  variance id (telegraphFundamentalLaw η ν ℓ t)

theorem telegraphVariance_def (η ν : ℝ) (ℓ : ℝ → ℝ) :
    telegraphVariance η ν ℓ = fun t ↦ variance id (telegraphFundamentalLaw η ν ℓ t) := by rfl

@[simp, grind =]
theorem telegraphVariance_apply (η ν : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    telegraphVariance η ν ℓ t = variance id (telegraphFundamentalLaw η ν ℓ t) := by rfl

/-- Isotropic $d$-dimensional heat kernel law $\mathcal{N}(0, 2\tau I_d)$ on
`EuclideanSpace ℝ (Fin d)` at operational time $\tau \ge 0$. -/
def heatFundamentalLaw (d : ℕ) (τ : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ)).map (EuclideanSpace.equiv (Fin d) ℝ).symm

theorem heatFundamentalLaw_def (d : ℕ) (τ : ℝ≥0) :
    heatFundamentalLaw d τ =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ)).map
        (EuclideanSpace.equiv (Fin d) ℝ).symm := by rfl

/-- Subordinated fundamental solution probability law on `EuclideanSpace ℝ (Fin d)` of the
non-local subdiffusion equation $\partial_t (k * (u - u_0)) - \Delta u = 0$ starting from
$u_0 = \delta_0$. -/
def subdiffusionFundamentalLaw (d : ℕ) (ℓ : ℝ → ℝ) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (pcSubordinatorLaw ℓ t).bind (heatFundamentalLaw d)

theorem subdiffusionFundamentalLaw_def (d : ℕ) (ℓ : ℝ → ℝ) (t : ℝ) :
    subdiffusionFundamentalLaw d ℓ t = (pcSubordinatorLaw ℓ t).bind (heatFundamentalLaw d) := by rfl

/-- Mean square displacement $M(t) = \int_{\mathbb{R}^d} \lVert x \rVert^2\,\mathrm{d}P_t(x)$ of
the $d$-dimensional subdiffusion process associated to $(k, \ell) \in (\mathcal{PC})$. -/
def subdiffusionMSD (d : ℕ) (ℓ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(subdiffusionFundamentalLaw d ℓ t)

theorem subdiffusionMSD_def (d : ℕ) (ℓ : ℝ → ℝ) :
    subdiffusionMSD d ℓ =
      fun t ↦ ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(subdiffusionFundamentalLaw d ℓ t) := by rfl

@[simp, grind =]
theorem subdiffusionMSD_apply (d : ℕ) (ℓ : ℝ → ℝ) (t : ℝ) :
    subdiffusionMSD d ℓ t =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(subdiffusionFundamentalLaw d ℓ t) := by rfl

end Papers.arxiv_2101_07323
