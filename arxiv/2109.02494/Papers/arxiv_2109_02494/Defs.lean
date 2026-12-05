module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Core Definitions for Gabor Phase Retrieval in Gaussian Shift-Invariant Spaces

Foundational definitions for Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111,
`arXiv:2109.02494v4`):

- Centered Gaussian windows `gaussianPhi σ` ($\varphi^\sigma(t) = e^{-t^2/(2\sigma^2)}$) and the
  Gabor transform `gaborTransform σ` via `Gabor.stftFun` / `Gabor.stft`.
- Shift-invariant spaces $V_\beta^p(\phi)$ (`shiftInvariantSubspaceLp`, `HasShiftExpansion`,
  `InShiftSpace`), periodizations $\Phi_\beta, \Psi_\beta$, and dual generators (`eq:Lambda`,
  Eq. (22)).
- Jacobi theta function $\vartheta_3(z, c)$, reciprocal theta coefficients `thetaReciprocalXi`
  and `thetaReciprocalCoeff`, and spectral symbols `dualLambda`, `tensorDualLambda`.
- Tensor products `tensorProd` ($f_\omega = (T_\omega f)\overline{f}$), unimodular global phase
  equivalence `SameUpToPhase`, mixed norm `mixedNorm`, Condition **(P)** `SatisfiesCondP`,
  interval supremum norm `linfNormOn`, stability constant `stabilityConst`, and the numerical
  approximation routine $\mathcal{R}$ (`numericalApproxRoutine`, `approxErrorTerm`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Real

namespace Papers.arxiv_2109_02494

/-! ### 1. Gaussian Windows, Time-Frequency Shifts, and Gabor Transform -/

/-- Centered Gaussian window $\varphi^\sigma(t) = \exp(-t^2 / (2\sigma^2))$ viewed in `ℂ`. -/
def gaussianPhi (σ t : ℝ) : ℂ :=
  ((Real.exp (-t ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)

theorem gaussianPhi_def (σ t : ℝ) :
    gaussianPhi σ t = ((Real.exp (-t ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem gaussianPhi_apply (σ t : ℝ) :
    gaussianPhi σ t = ((Real.exp (-t ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := rfl

theorem star_gaussianPhi (σ t : ℝ) : star (gaussianPhi σ t) = gaussianPhi σ t := by
  rw [gaussianPhi, Complex.star_def, Complex.conj_ofReal]

theorem gaussianPhi_neg (σ t : ℝ) : gaussianPhi σ (-t) = gaussianPhi σ t := by
  simp [gaussianPhi]

theorem norm_gaussianPhi (σ t : ℝ) :
    ‖gaussianPhi σ t‖ = Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPhi_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem gaussianPhi_re (σ t : ℝ) :
    (gaussianPhi σ t).re = Real.exp (-t ^ 2 / (2 * σ ^ 2)) := rfl

theorem gaussianPhi_re_pos (σ t : ℝ) : 0 < (gaussianPhi σ t).re := Real.exp_pos _

theorem gaussianPhi_ne_zero (σ t : ℝ) : gaussianPhi σ t ≠ 0 := by
  rw [gaussianPhi_apply, Complex.ofReal_ne_zero]
  exact (Real.exp_pos _).ne'

/-- Gabor transform $\mathcal{G}_\sigma f(x, \omega) = \mathcal{V}_{\varphi^\sigma} f(x, \omega)$
defined via `Gabor.stftFun`. -/
def gaborTransform (σ : ℝ) (f : ℝ → ℂ) (x ω : ℝ) : ℂ :=
  Gabor.stftFun (gaussianPhi σ) f x ω

theorem gaborTransform_def (σ : ℝ) (f : ℝ → ℂ) (x ω : ℝ) :
    gaborTransform σ f x ω = Gabor.stftFun (gaussianPhi σ) f x ω := rfl

@[simp, grind =]
theorem gaborTransform_apply (σ : ℝ) (f : ℝ → ℂ) (x ω : ℝ) :
    gaborTransform σ f x ω =
      ∫ t : ℝ, f t * star (gaussianPhi σ (t - x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by
  rw [gaborTransform_def, Gabor.stftFun_apply]

/-- Tensor product $f_\omega = (T_\omega f)\overline{f}$ of $f : \mathbb{R} \to \mathbb{C}$. -/
def tensorProd (f : ℝ → ℂ) (ω t : ℝ) : ℂ :=
  Gabor.translateFun ω f t * star (f t)

theorem tensorProd_def (f : ℝ → ℂ) (ω t : ℝ) :
    tensorProd f ω t = Gabor.translateFun ω f t * star (f t) := rfl

@[simp, grind =]
theorem tensorProd_apply (f : ℝ → ℂ) (ω t : ℝ) :
    tensorProd f ω t = f (t - ω) * star (f t) := by
  rw [tensorProd_def, Gabor.translateFun_apply]

theorem tensorProd_zero (f : ℝ → ℂ) (t : ℝ) :
    tensorProd f 0 t = ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
  rw [tensorProd_apply, sub_zero, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Two functions $f, g : \mathbb{R} \to \mathbb{C}$ agree up to a unimodular constant. -/
def SameUpToPhase (f g : ℝ → ℂ) : Prop :=
  ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ t : ℝ, f t = τ * g t

theorem sameUpToPhase_def (f g : ℝ → ℂ) :
    SameUpToPhase f g = (∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ t : ℝ, f t = τ * g t) := rfl

@[simp, grind =]
theorem sameUpToPhase_iff {f g : ℝ → ℂ} :
    SameUpToPhase f g ↔ ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ t : ℝ, f t = τ * g t := Iff.rfl

/-- Agreement up to a unimodular constant on a subset $S \subseteq \mathbb{R}$. -/
def SameUpToPhaseOn (S : Set ℝ) (f g : ℝ → ℂ) : Prop :=
  ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ t ∈ S, f t = τ * g t

theorem sameUpToPhaseOn_def (S : Set ℝ) (f g : ℝ → ℂ) :
    SameUpToPhaseOn S f g = (∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ t ∈ S, f t = τ * g t) := rfl

@[simp, grind =]
theorem sameUpToPhaseOn_iff {S : Set ℝ} {f g : ℝ → ℂ} :
    SameUpToPhaseOn S f g ↔ ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ t ∈ S, f t = τ * g t := Iff.rfl

/-! ### 2. Shift-Invariant Spaces and Fourier Periodizations -/

/-- Closed shift-invariant subspace $V_\beta^2(\phi) \subseteq L^2(\mathbb{R}, \mathbb{C})$
generated by $\{T_{\beta n} \phi : n \in \mathbb{Z}\}$. -/
def shiftInvariantSubspaceLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ
    (Set.range fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ))).topologicalClosure

theorem shiftInvariantSubspaceLp_def (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) :
    shiftInvariantSubspaceLp β hφ =
      (Submodule.span ℂ
        (Set.range fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ))).topologicalClosure := rfl

instance instCompleteSpaceShiftInvariantSubspaceLp (β : ℝ) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) : CompleteSpace (shiftInvariantSubspaceLp β hφ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Pointwise shift-invariant expansion $f(t) = \sum_{n \in \mathbb{Z}} c_n \phi(t - \beta n)$
with $(c_n)_n \in \ell^p(\mathbb{Z})$. -/
def HasShiftExpansion (p : ℝ≥0∞) (β : ℝ) (φ : ℝ → ℂ) (c : ℤ → ℂ) (f : ℝ → ℂ) : Prop :=
  Memℓp c p ∧ ∀ t : ℝ, HasSum (fun n : ℤ ↦ c n * φ (t - β * n)) (f t)

theorem hasShiftExpansion_def (p : ℝ≥0∞) (β : ℝ) (φ : ℝ → ℂ) (c : ℤ → ℂ) (f : ℝ → ℂ) :
    HasShiftExpansion p β φ c f =
      (Memℓp c p ∧ ∀ t : ℝ, HasSum (fun n : ℤ ↦ c n * φ (t - β * n)) (f t)) := rfl

@[simp, grind =]
theorem hasShiftExpansion_iff {p : ℝ≥0∞} {β : ℝ} {φ : ℝ → ℂ} {c : ℤ → ℂ} {f : ℝ → ℂ} :
    HasShiftExpansion p β φ c f ↔
      Memℓp c p ∧ ∀ t : ℝ, HasSum (fun n : ℤ ↦ c n * φ (t - β * n)) (f t) := Iff.rfl

/-- Membership in $V_\beta^p(\phi)$ via an unconditional pointwise shift expansion with
$(c_n)_n \in \ell^p(\mathbb{Z})$. -/
def InShiftSpace (p : ℝ≥0∞) (β : ℝ) (φ f : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, HasShiftExpansion p β φ c f

theorem inShiftSpace_def (p : ℝ≥0∞) (β : ℝ) (φ f : ℝ → ℂ) :
    InShiftSpace p β φ f = (∃ c : ℤ → ℂ, HasShiftExpansion p β φ c f) := rfl

@[simp, grind =]
theorem inShiftSpace_iff {p : ℝ≥0∞} {β : ℝ} {φ f : ℝ → ℂ} :
    InShiftSpace p β φ f ↔ ∃ c : ℤ → ℂ, HasShiftExpansion p β φ c f := Iff.rfl

/-- $1$-periodic spectral sum $\Phi_\beta(t) = \sum_{n \in \mathbb{Z}} |\hat{\phi}((t+n)/\beta)|^2$
defined for an $L^2$ Fourier transform $\hat{\phi}$. -/
def phiPeriodizationLp (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) : ℝ :=
  ∑' n : ℤ, ‖φhat ((t + (n : ℝ)) / β)‖ ^ 2

theorem phiPeriodizationLp_def (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) :
    phiPeriodizationLp β φhat t = ∑' n : ℤ, ‖φhat ((t + (n : ℝ)) / β)‖ ^ 2 := rfl

/-- The pointwise $1$-periodic spectral sum $\Phi_\beta(t) = \sum_{n \in \mathbb{Z}}
|\mathcal{F}\phi((t+n)/\beta)|^2$ for $\phi \in L^1 \cap L^2$. -/
def phiPeriodization (β : ℝ) (φ : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∑' n : ℤ, ‖𝓕 φ ((t + (n : ℝ)) / β)‖ ^ 2

theorem phiPeriodization_def (β : ℝ) (φ : ℝ → ℂ) (t : ℝ) :
    phiPeriodization β φ t = ∑' n : ℤ, ‖𝓕 φ ((t + (n : ℝ)) / β)‖ ^ 2 := rfl

/-- The $1/\beta$-periodic spectral sum $\Psi_\beta(t) = \sum_{n \in \mathbb{Z}}
|\hat{\phi}(t + n/\beta)|^2$ for an $L^2$ Fourier transform $\hat{\phi}$. -/
def psiPeriodizationLp (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) : ℝ :=
  ∑' n : ℤ, ‖φhat (t + (n : ℝ) / β)‖ ^ 2

theorem psiPeriodizationLp_def (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) :
    psiPeriodizationLp β φhat t = ∑' n : ℤ, ‖φhat (t + (n : ℝ) / β)‖ ^ 2 := rfl

/-- The pointwise $1/\beta$-periodic spectral sum $\Psi_\beta(t) = \sum_{n \in \mathbb{Z}}
|\mathcal{F}\phi(t + n/\beta)|^2$. -/
def psiPeriodization (β : ℝ) (φ : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∑' n : ℤ, ‖𝓕 φ (t + (n : ℝ) / β)‖ ^ 2

theorem psiPeriodization_def (β : ℝ) (φ : ℝ → ℂ) (t : ℝ) :
    psiPeriodization β φ t = ∑' n : ℤ, ‖𝓕 φ (t + (n : ℝ) / β)‖ ^ 2 := rfl

/-! ### 3. Jacobi Theta, Reciprocal Fourier Coefficients, and Dual Symbols -/

/-- Jacobi theta function of the third kind: $\vartheta_3(z, c) = \sum_{n \in \mathbb{Z}}
c^{n^2} e^{2 n i z}$. -/
def jacobiTheta3 (z : ℂ) (c : ℝ) : ℂ :=
  ∑' n : ℤ, ((c ^ (n.natAbs ^ 2) : ℝ) : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * z)

theorem jacobiTheta3_def (z : ℂ) (c : ℝ) :
    jacobiTheta3 z c =
      ∑' n : ℤ, ((c ^ (n.natAbs ^ 2) : ℝ) : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * z) := rfl

/-- Normalization constant $\xi(c) = \sum_{n \in \mathbb{Z}} (-1)^n (2n+1) c^{(n + 1/2)^2}$
appearing in the Whittaker–Watson reciprocal theta expansion. -/
def thetaReciprocalXi (c : ℝ) : ℝ :=
  ∑' n : ℤ, (n.negOnePow : ℝ) * (2 * (n : ℝ) + 1) * c ^ (((n : ℝ) + 1 / 2) ^ 2)

theorem thetaReciprocalXi_def (c : ℝ) :
    thetaReciprocalXi c =
      ∑' n : ℤ, (n.negOnePow : ℝ) * (2 * (n : ℝ) + 1) * c ^ (((n : ℝ) + 1 / 2) ^ 2) := rfl

/-- Explicit Fourier coefficients $a_n(c)$ of $1/\vartheta_3(\cdot, c)$ for $c \in (0, 1)$. -/
def thetaReciprocalCoeff (c : ℝ) (n : ℤ) : ℝ :=
  (n.negOnePow : ℝ) * (2 / thetaReciprocalXi c) *
    ∑' m : ℕ, (-1 : ℝ) ^ m * c ^ (((m : ℝ) + 1 / 2) * (2 * (n.natAbs : ℝ) + (m : ℝ) + 1 / 2))

theorem thetaReciprocalCoeff_def (c : ℝ) (n : ℤ) :
    thetaReciprocalCoeff c n = (n.negOnePow : ℝ) * (2 / thetaReciprocalXi c) *
      ∑' m : ℕ, (-1 : ℝ) ^ m *
        c ^ (((m : ℝ) + 1 / 2) * (2 * (n.natAbs : ℝ) + (m : ℝ) + 1 / 2)) := rfl

/-- Spectral symbol $\Lambda_1(t) = e^{-2\pi^2\sigma^2 t^2} / \vartheta_3(\pi\beta t,
\varphi^\sigma(\beta/\sqrt{2}))$ for the dual generator $\widetilde{\varphi^\sigma} = \sqrt{2}
\mathcal{F}^{-1}\Lambda_1$. -/
def dualLambda (σ β t : ℝ) : ℂ :=
  (Complex.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ))) /
    jacobiTheta3 ((Real.pi * β * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2)))

theorem dualLambda_def (σ β t : ℝ) :
    dualLambda σ β t = (Complex.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ))) /
      jacobiTheta3 ((Real.pi * β * t : ℝ) : ℂ) (Real.exp (-β ^ 2 / (4 * σ ^ 2))) := rfl

/-- Tensor spectral symbol $\Lambda(t) = e^{-\pi^2\sigma^2 t^2} /
\vartheta_3(\frac{\beta}{2}\pi t, \varphi^\sigma(\beta/2))$. -/
def tensorDualLambda (σ β t : ℝ) : ℂ :=
  (Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ))) /
    jacobiTheta3 (((β / 2 * Real.pi * t : ℝ) : ℂ)) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))

theorem tensorDualLambda_def (σ β t : ℝ) :
    tensorDualLambda σ β t = (Complex.exp (-(Real.pi ^ 2 * σ ^ 2 * t ^ 2 : ℝ))) /
      jacobiTheta3 (((β / 2 * Real.pi * t : ℝ) : ℂ)) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) := rfl

/-- Explicit Gaussian dual generator $\widetilde{\varphi^\sigma}(t) = \sqrt{2} (\mathcal{F}^{-1}
\mathrm{dualLambda}_{\sigma,\beta})(t)$. -/
def dualGaussianPhi (σ β t : ℝ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ) * 𝓕⁻ (dualLambda σ β) t

theorem dualGaussianPhi_def (σ β t : ℝ) :
    dualGaussianPhi σ β t = ((Real.sqrt 2 : ℝ) : ℂ) * 𝓕⁻ (dualLambda σ β) t := rfl

/-- Explicit tensor-product dual generator $\widetilde{\varphi_\omega}(t) =
\sqrt{2} e^{+\omega^2/(4\sigma^2)} (T_{\omega/2} \mathcal{F}^{-1}\mathrm{tensorDualLambda})(t)$. -/
def dualTensorGaussian (σ β ω t : ℝ) : ℂ :=
  ((Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
    Gabor.translateFun (ω / 2) (𝓕⁻ (tensorDualLambda σ β)) t

theorem dualTensorGaussian_def (σ β ω t : ℝ) :
    dualTensorGaussian σ β ω t =
      ((Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        Gabor.translateFun (ω / 2) (𝓕⁻ (tensorDualLambda σ β)) t := rfl

/-! ### 4. Norms, Condition (P), Stability Constant, and Approximation Routine -/

/-- Interval $L^\infty$ norm `‖f‖_{L^\infty(I)} = ⨆ t : I, ‖f t‖`. -/
def linfNormOn (I : Set ℝ) (f : ℝ → ℂ) : ℝ :=
  ⨆ t : I, ‖f t.1‖

theorem linfNormOn_def (I : Set ℝ) (f : ℝ → ℂ) :
    linfNormOn I f = ⨆ t : I, ‖f t.1‖ := rfl

theorem linfNormOn_nonneg (I : Set ℝ) (f : ℝ → ℂ) : 0 ≤ linfNormOn I f :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem norm_le_linfNormOn {I : Set ℝ} {f : ℝ → ℂ}
    (hb : BddAbove (Set.range fun t : I ↦ ‖f t.1‖)) {t : ℝ} (ht : t ∈ I) :
    ‖f t‖ ≤ linfNormOn I f :=
  le_ciSup hb ⟨t, ht⟩

theorem linfNormOn_le {I : Set ℝ} (hI : I.Nonempty) {f : ℝ → ℂ} {C : ℝ}
    (hC : ∀ t ∈ I, ‖f t‖ ≤ C) : linfNormOn I f ≤ C :=
  have : Nonempty I := hI.to_subtype
  ciSup_le fun ⟨t, ht⟩ ↦ hC t ht

/-- Mixed norm $\| F \|_{\alpha, p}$ on $\alpha\mathbb{Z} \times \mathbb{R}$, equal to
$(\sum_{n \in \mathbb{Z}} \|F(\alpha n, \cdot)\|_{L^1}^p)^{1/p}$ for $1 \le p < \infty$ and
$\sup_{n \in \mathbb{Z}} \|F(\alpha n, \cdot)\|_{L^1}$ for $p = \infty$. -/
def mixedNorm (α : ℝ) (p : ℝ≥0∞) (F : ℝ → ℝ → ℂ) : ℝ :=
  if p = ⊤ then ⨆ n : ℤ, ∫ t : ℝ, ‖F (α * n) t‖
  else if p = 0 then 0
  else (∑' n : ℤ, (∫ t : ℝ, ‖F (α * n) t‖) ^ p.toReal) ^ (1 / p.toReal)

theorem mixedNorm_top (α : ℝ) (F : ℝ → ℝ → ℂ) :
    mixedNorm α ⊤ F = ⨆ n : ℤ, ∫ t : ℝ, ‖F (α * n) t‖ := by
  simp [mixedNorm]

theorem mixedNorm_two (α : ℝ) (F : ℝ → ℝ → ℂ) :
    mixedNorm α 2 F = (∑' n : ℤ, (∫ t : ℝ, ‖F (α * n) t‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  simp [mixedNorm]

theorem mixedNorm_nonneg (α : ℝ) (p : ℝ≥0∞) (F : ℝ → ℝ → ℂ) : 0 ≤ mixedNorm α p F := by
  unfold mixedNorm
  split_ifs
  · exact Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  · exact le_rfl
  · positivity

/-- Condition **(P)**: $J \ge 2$, $p_1 < p_2 < \dots < p_J$, and $|f(p_j)| \ge \gamma > 0$
for all $j$. -/
def SatisfiesCondP {J : ℕ} (f : ℝ → ℂ) (p : Fin J → ℝ) (γ : ℝ) : Prop :=
  2 ≤ J ∧ StrictMono p ∧ 0 < γ ∧ ∀ j : Fin J, γ ≤ ‖f (p j)‖

theorem satisfiesCondP_def {J : ℕ} (f : ℝ → ℂ) (p : Fin J → ℝ) (γ : ℝ) :
    SatisfiesCondP f p γ = (2 ≤ J ∧ StrictMono p ∧ 0 < γ ∧ ∀ j : Fin J, γ ≤ ‖f (p j)‖) := rfl

@[simp, grind =]
theorem satisfiesCondP_iff {J : ℕ} {f : ℝ → ℂ} {p : Fin J → ℝ} {γ : ℝ} :
    SatisfiesCondP f p γ ↔ 2 ≤ J ∧ StrictMono p ∧ 0 < γ ∧ ∀ j : Fin J, γ ≤ ‖f (p j)‖ := Iff.rfl

/-- Stability constant $C(\sigma, \beta) = \sup_{p \in \mathbb{R}} \sum_{n \in \mathbb{Z}}
|T_{(\beta/2)n} \mathcal{F}^{-1} \Lambda(p)|$. -/
def stabilityConst (σ β : ℝ) : ℝ :=
  ⨆ p : ℝ, ∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) p‖

theorem stabilityConst_def (σ β : ℝ) :
    stabilityConst σ β =
      ⨆ p : ℝ, ∑' n : ℤ, ‖Gabor.translateFun (β / 2 * n) (𝓕⁻ (tensorDualLambda σ β)) p‖ := rfl

/-- Finite trapezoidal quadrature $I_h^H(W) = h \sum_{k=-H}^H W(hk)$. -/
def trapezoidalRule (W : ℝ → ℂ) (h : ℝ) (H : ℕ) : ℂ :=
  (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), W (h * k)

theorem trapezoidalRule_def (W : ℝ → ℂ) (h : ℝ) (H : ℕ) :
    trapezoidalRule W h H = (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), W (h * k) := rfl

/-- Infinite trapezoidal quadrature $I_h^\infty(W) = h \sum_{k \in \mathbb{Z}} W(hk)$. -/
def trapezoidalRuleInf (W : ℝ → ℂ) (h : ℝ) : ℂ :=
  (h : ℂ) * ∑' k : ℤ, W (h * k)

theorem trapezoidalRuleInf_def (W : ℝ → ℂ) (h : ℝ) :
    trapezoidalRuleInf W h = (h : ℂ) * ∑' k : ℤ, W (h * k) := rfl

/-- $\ell^\infty$-operator norm (maximum absolute row sum) of a finite noise matrix
$\eta$ indexed on $\{-N, \dots, N\} \times \{-H, \dots, H\}$. -/
def noiseOpNorm (N H : ℕ) (η : ℤ → ℤ → ℝ) : ℝ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).sup' ⟨0, Finset.mem_Icc.mpr ⟨by simp, by simp⟩⟩
    (fun n ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |η n k|)

theorem noiseOpNorm_def (N H : ℕ) (η : ℤ → ℤ → ℝ) :
    noiseOpNorm N H η =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).sup' ⟨0, Finset.mem_Icc.mpr ⟨by simp, by simp⟩⟩
        (fun n ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |η n k|) := rfl

theorem noiseOpNorm_nonneg (N H : ℕ) (η : ℤ → ℤ → ℝ) : 0 ≤ noiseOpNorm N H η :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun n ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |η n k|)
      (show (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) from Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

theorem row_abs_sum_le_noiseOpNorm (N H : ℕ) (η : ℤ → ℤ → ℝ) {n : ℤ}
    (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |η n k|) ≤ noiseOpNorm N H η :=
  Finset.le_sup' (fun n ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |η n k|) hn

/-- Measured noisy spectrogram grid values $\mathfrak{S}(n, k) =
|\mathcal{G}_\sigma f(\frac{\beta}{2}n, hk)|^2 + \eta_{n,k}$. -/
def noisySpectrogram (σ β h : ℝ) (f : ℝ → ℂ) (η : ℤ → ℤ → ℝ) (n k : ℤ) : ℝ :=
  ‖gaborTransform σ f (β / 2 * n) (h * k)‖ ^ 2 + η n k

theorem noisySpectrogram_def (σ β h : ℝ) (f : ℝ → ℂ) (η : ℤ → ℤ → ℝ) (n k : ℤ) :
    noisySpectrogram σ β h f η n k =
      ‖gaborTransform σ f (β / 2 * n) (h * k)‖ ^ 2 + η n k := rfl

/-- Weighted dual-generator sum $S_{N,H,h}(p, \omega) = h \sum_{n=-N}^N \sum_{k=-H}^H
\mathfrak{S}(n,k) e^{-2\pi i \omega hk} T_{(\beta/2)n}\widetilde{\varphi_\omega}(p+\omega)$. -/
def dualApproxSum (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (p ω : ℝ) : ℂ :=
  (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      ((samples n k : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ω * h * k)) *
      Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)

theorem dualApproxSum_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (p ω : ℝ) :
    dualApproxSum σ β h N H samples p ω =
      (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((samples n k : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ω * h * k)) *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω) := rfl

/-- Normalization constants $c_j = h \sum_{n=-N}^N \sum_{k=-H}^H \mathfrak{S}(n,k)
T_{(\beta/2)n}\widetilde{\varphi_0}(p_j)$. -/
def approxConstant (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (pj : ℝ) : ℝ :=
  (dualApproxSum σ β h N H samples pj 0).re

theorem approxConstant_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (pj : ℝ) :
    approxConstant σ β h N H samples pj = (dualApproxSum σ β h N H samples pj 0).re := rfl

/-- Local reconstructive function $L_j(\omega) = c_j^{-1/2} h \sum_n \sum_k \mathfrak{S}(n,k)
e^{2\pi i \omega h k} T_{(\beta/2)n}\widetilde{\varphi_\omega}(p_j+\omega)$. -/
def localReconstructive (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (pj ω : ℝ) : ℂ :=
  ((Real.sqrt (approxConstant σ β h N H samples pj))⁻¹ : ℂ) *
    (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ((samples n k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * h * k)) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (pj + ω)

theorem localReconstructive_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (pj ω : ℝ) :
    localReconstructive σ β h N H samples pj ω =
      ((Real.sqrt (approxConstant σ β h N H samples pj))⁻¹ : ℂ) *
        (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((samples n k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * h * k)) *
            Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (pj + ω) := rfl

/-- Synchronization phase $\nu_j = L_j(p_{j+1} - p_j) / |L_j(p_{j+1} - p_j)|$ for $j < J-1$. -/
def approxPhase (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : ℕ) : ℂ :=
  if hj : j + 1 < J then
    let v := localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
      (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)
    v / (‖v‖ : ℂ)
  else 1

theorem approxPhase_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : ℕ) :
    approxPhase σ β h N H samples p j =
      if hj : j + 1 < J then
        let v := localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
          (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)
        v / (‖v‖ : ℂ)
      else 1 := rfl

/-- Synchronized prefix phase product $\prod_{i=0}^{j-1} \nu_i$
(`approxPhasePrefix p j = ∏ i < j, ν_i`). -/
def approxPhasePrefix (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : ℕ) : ℂ :=
  ∏ i ∈ Finset.range j, approxPhase σ β h N H samples p i

theorem approxPhasePrefix_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : ℕ) :
    approxPhasePrefix σ β h N H samples p j =
      ∏ i ∈ Finset.range j, approxPhase σ β h N H samples p i := rfl

/-- Numerical approximation routine $\mathcal{R}(t)$ on $[p_0, p_{J-1}]$ (with $0$-based
partition points $p_0 < p_1 < \dots < p_{J-1}$). -/
def numericalApproxRoutine (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (t : ℝ) : ℂ :=
  if hJ : J = 0 then 0
  else if t = p ⟨0, Nat.pos_of_ne_zero hJ⟩ then
    localReconstructive σ β h N H samples (p ⟨0, Nat.pos_of_ne_zero hJ⟩) 0
  else
    let js := (Finset.univ : Finset (Fin J)).filter fun j ↦
      j.1 + 1 < J ∧ ∃ hj : j.1 + 1 < J, p j < t ∧ t ≤ p ⟨j.1 + 1, hj⟩
    if hne : js.Nonempty then
      let j := js.min' hne
      approxPhasePrefix σ β h N H samples p j.1 *
        localReconstructive σ β h N H samples (p j) (t - p j)
    else 0

theorem numericalApproxRoutine_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (t : ℝ) :
    numericalApproxRoutine σ β h N H samples p t =
      if hJ : J = 0 then 0
      else if t = p ⟨0, Nat.pos_of_ne_zero hJ⟩ then
        localReconstructive σ β h N H samples (p ⟨0, Nat.pos_of_ne_zero hJ⟩) 0
      else
        let js := (Finset.univ : Finset (Fin J)).filter fun j ↦
          j.1 + 1 < J ∧ ∃ hj : j.1 + 1 < J, p j < t ∧ t ≤ p ⟨j.1 + 1, hj⟩
        if hne : js.Nonempty then
          let j := js.min' hne
          approxPhasePrefix σ β h N H samples p j.1 *
            localReconstructive σ β h N H samples (p j) (t - p j)
        else 0 := rfl

/-- Error term $E_j(\omega) = |f_\omega(p_j + \omega) - \sqrt{c_j}\overline{L_j(\omega)}|$. -/
def approxErrorTerm (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    (f : ℝ → ℂ) (pj ω : ℝ) : ℝ :=
  ‖tensorProd f ω (pj + ω) -
    ((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) *
      star (localReconstructive σ β h N H samples pj ω)‖

theorem approxErrorTerm_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    (f : ℝ → ℂ) (pj ω : ℝ) :
    approxErrorTerm σ β h N H samples f pj ω =
      ‖tensorProd f ω (pj + ω) -
        ((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) *
          star (localReconstructive σ β h N H samples pj ω)‖ := rfl

end Papers.arxiv_2109_02494
