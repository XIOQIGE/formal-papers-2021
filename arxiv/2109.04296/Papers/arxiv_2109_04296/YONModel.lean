module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Sara Lombardo, Matteo Sommacal, "A new integrable model of long wave-short wave interaction
   and linear stability spectra", arXiv:2109.04296 (v1), https://arxiv.org/abs/2109.04296, DOI:
   https://doi.org/10.1098/rspa.2021.0408. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2109_04296.LaxLinearization

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Unified YON Model, Reductions, Gauge Equivalence, Conservation Laws, and Lax Pair

Formalization of Sections 1, 3.1, and 4 (`\label{YO}`, and conservation laws `\rho_1, g_1,
\rho_2, g_2`) of Caso-Huerta,
Degasperis, Lombardo, and Sommacal (`arXiv:2109.04296v1`, CC BY 4.0) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_04296

open scoped Matrix Topology

/-! ### Calculus Helpers -/

private lemma hasDerivAt_re_of {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_im_of {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s).im) f'.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (Complex.normSq (f s) : ℂ)) (star (f x) * f' + f x * star f') x := by
  rw [show (fun s ↦ (Complex.normSq (f s) : ℂ)) = fun s ↦ f s * star (f s) from
    funext fun s ↦ by simp [Complex.mul_conj]]
  exact (hf.mul hf.star).congr_deriv (by ring)

/-- Derivative of `s ↦ 2 * Complex.normSq (f s)` as a real-valued function. -/
theorem hasDerivAt_two_normSq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ 2 * Complex.normSq (f s))
      (2 * (star (f x) * f' + f x * star f').re) x := by
  rw [show (fun s ↦ 2 * Complex.normSq (f s)) = fun s ↦ 2 * (Complex.normSq (f s) : ℂ).re from
    funext fun s ↦ by simp]
  exact (hasDerivAt_re_of (hasDerivAt_normSq_complex hf)).const_mul 2

/-! ### The Unified YON System `(5)` and Reductions `(2)`, `(3)` -/

/-- Pointwise solution predicate for the unified YON system `\label{YON}`. -/
structure IsYONSolutionAt (α β : ℝ) (S Sx Sxx St : ℝ → ℝ → ℂ)
    (L Lx Lt : ℝ → ℝ → ℝ) (x t : ℝ) : Prop where
  hasDerivAt_S_x : HasDerivAt (fun s ↦ S s t) (Sx x t) x
  hasDerivAt_Sx_x : HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x
  hasDerivAt_S_t : HasDerivAt (fun s ↦ S x s) (St x t) t
  hasDerivAt_L_x : HasDerivAt (fun s ↦ L s t) (Lx x t) x
  hasDerivAt_L_t : HasDerivAt (fun s ↦ L x s) (Lt x t) t
  short_eq : Complex.I * St x t + Sxx x t +
    (Complex.I * (α : ℂ) * (Lx x t : ℂ) + ((α : ℂ) * (L x t : ℂ)) ^ 2 -
      (β : ℂ) * (L x t : ℂ) - 2 * (α : ℂ) * (Complex.normSq (S x t) : ℂ)) * S x t = 0
  long_eq : (Lt x t : ℂ) = 2 * (star (S x t) * Sx x t + S x t * star (Sx x t))
@[simp] theorem isYONSolutionAt_iff {α β : ℝ} {S Sx Sxx St : ℝ → ℝ → ℂ}
    {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYONSolutionAt α β S Sx Sxx St L Lx Lt x t ↔
      HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x ∧
      HasDerivAt (fun s ↦ S x s) (St x t) t ∧ HasDerivAt (fun s ↦ L s t) (Lx x t) x ∧
      HasDerivAt (fun s ↦ L x s) (Lt x t) t ∧ Complex.I * St x t + Sxx x t +
        (Complex.I * (α : ℂ) * (Lx x t : ℂ) + ((α : ℂ) * (L x t : ℂ)) ^ 2 -
          (β : ℂ) * (L x t : ℂ) - 2 * (α : ℂ) * (Complex.normSq (S x t) : ℂ)) * S x t = 0 ∧
      (Lt x t : ℂ) = 2 * (star (S x t) * Sx x t + S x t * star (Sx x t)) :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩,
    fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩⟩

theorem IsYONSolutionAt.hasDerivAt_two_normSq {α β : ℝ} {S Sx Sxx St : ℝ → ℝ → ℂ}
    {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ} (h : IsYONSolutionAt α β S Sx Sxx St L Lx Lt x t) :
    HasDerivAt (fun s ↦ 2 * Complex.normSq (S s t)) (Lt x t) x :=
  (Papers.arxiv_2109_04296.hasDerivAt_two_normSq h.hasDerivAt_S_x).congr_deriv
    (by simpa using (congrArg Complex.re h.long_eq).symm)

/-- Pointwise solution predicate for the Yajima--Oikawa system `\label{YO}`. -/
def IsYOSolutionAt (S Sx Sxx St : ℝ → ℝ → ℂ) (L Lt : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x ∧
  HasDerivAt (fun s ↦ S x s) (St x t) t ∧ HasDerivAt (fun s ↦ L x s) (Lt x t) t ∧
  Complex.I * St x t + Sxx x t - (L x t : ℂ) * S x t = 0 ∧
  (Lt x t : ℂ) = 2 * (star (S x t) * Sx x t + S x t * star (Sx x t))
@[simp] theorem isYOSolutionAt_iff {S Sx Sxx St : ℝ → ℝ → ℂ} {L Lt : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYOSolutionAt S Sx Sxx St L Lt x t ↔
      HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x ∧
      HasDerivAt (fun s ↦ S x s) (St x t) t ∧ HasDerivAt (fun s ↦ L x s) (Lt x t) t ∧
      Complex.I * St x t + Sxx x t - (L x t : ℂ) * S x t = 0 ∧
      (Lt x t : ℂ) = 2 * (star (S x t) * Sx x t + S x t * star (Sx x t)) := by rfl

/-- Reduction of the YON system to the Yajima--Oikawa system at `α = 0, β = 1`. -/
theorem isYOSolutionAt_iff_yon {S Sx Sxx St : ℝ → ℝ → ℂ} {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ}
    (hLx : HasDerivAt (fun s ↦ L s t) (Lx x t) x) :
    IsYOSolutionAt S Sx Sxx St L Lt x t ↔ IsYONSolutionAt 0 1 S Sx Sxx St L Lx Lt x t := by
  simp only [isYOSolutionAt_iff, isYONSolutionAt_iff, Complex.ofReal_zero, Complex.ofReal_one,
    mul_zero, zero_mul, zero_add, zero_pow two_ne_zero, one_mul, sub_zero]
  exact ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, hLx, d, by simpa [sub_eq_add_neg, neg_mul] using e,
    f⟩, fun ⟨a, b, c, _, d, e, f⟩ ↦ ⟨a, b, c, d, by simpa [sub_eq_add_neg, neg_mul] using e, f⟩⟩

/-- Pointwise solution predicate for the Newell system `\label{N}` with sign parameter `σ`. -/
def IsNewellSolutionAt (σ : ℝ) (S Sx Sxx St : ℝ → ℝ → ℂ)
    (L Lx Lt : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  σ ^ 2 = 1 ∧ HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧
  HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x ∧ HasDerivAt (fun s ↦ S x s) (St x t) t ∧
  HasDerivAt (fun s ↦ L s t) (Lx x t) x ∧ HasDerivAt (fun s ↦ L x s) (Lt x t) t ∧
  Complex.I * St x t + Sxx x t + (Complex.I * (Lx x t : ℂ) + (L x t : ℂ) ^ 2 -
    2 * (σ : ℂ) * (Complex.normSq (S x t) : ℂ)) * S x t = 0 ∧
  (Lt x t : ℂ) = 2 * (σ : ℂ) * (star (S x t) * Sx x t + S x t * star (Sx x t))
@[simp] theorem isNewellSolutionAt_iff {σ : ℝ} {S Sx Sxx St : ℝ → ℝ → ℂ}
    {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsNewellSolutionAt σ S Sx Sxx St L Lx Lt x t ↔ σ ^ 2 = 1 ∧
      HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x ∧
      HasDerivAt (fun s ↦ S x s) (St x t) t ∧ HasDerivAt (fun s ↦ L s t) (Lx x t) x ∧
      HasDerivAt (fun s ↦ L x s) (Lt x t) t ∧ Complex.I * St x t + Sxx x t +
        (Complex.I * (Lx x t : ℂ) + (L x t : ℂ) ^ 2 -
          2 * (σ : ℂ) * (Complex.normSq (S x t) : ℂ)) * S x t = 0 ∧
      (Lt x t : ℂ) = 2 * (σ : ℂ) * (star (S x t) * Sx x t + S x t * star (Sx x t)) := by rfl

/-- Reduction of the YON system to the Newell system (`α = σ`, `β = 0`, `L ↦ σ L`, `σ² = 1`). -/
theorem isNewellSolutionAt_iff_yon {σ : ℝ} (hσ : σ ^ 2 = 1) {S Sx Sxx St : ℝ → ℝ → ℂ}
    {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsNewellSolutionAt σ S Sx Sxx St L Lx Lt x t ↔ IsYONSolutionAt σ 0 S Sx Sxx St
        (fun u v ↦ σ * L u v) (fun u v ↦ σ * Lx u v) (fun u v ↦ σ * Lt u v) x t := by
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hLscale {f : ℝ → ℝ} {f' y : ℝ} :
      HasDerivAt (fun s ↦ σ * f s) (σ * f') y ↔ HasDerivAt f f' y :=
    ⟨fun h ↦ by
      have hf : (fun s ↦ σ * (σ * f s)) = f := funext fun s ↦ by linear_combination f s * hσ
      simpa [hf, show σ * (σ * f') = f' by linear_combination f' * hσ] using h.const_mul σ,
     fun h ↦ h.const_mul σ⟩
  have hshort : Complex.I * St x t + Sxx x t + (Complex.I * (σ : ℂ) * ((σ : ℂ) * (Lx x t : ℂ)) +
      ((σ : ℂ) * ((σ : ℂ) * (L x t : ℂ))) ^ 2 - 2 * (σ : ℂ) * (Complex.normSq (S x t) : ℂ)) *
      S x t = Complex.I * St x t + Sxx x t + (Complex.I * (Lx x t : ℂ) + (L x t : ℂ) ^ 2 -
        2 * (σ : ℂ) * (Complex.normSq (S x t) : ℂ)) * S x t := by
    linear_combination (Complex.I * (Lx x t : ℂ) + ((σ : ℂ) ^ 2 + 1) * (L x t : ℂ) ^ 2) *
      S x t * hσC
  simp only [isNewellSolutionAt_iff, isYONSolutionAt_iff, hσ, true_and, hLscale,
    Complex.ofReal_mul, Complex.ofReal_zero, zero_mul, sub_zero, hshort]
  let w : ℂ := star (S x t) * Sx x t + S x t * star (Sx x t)
  have hlong : (Lt x t : ℂ) = 2 * (σ : ℂ) * w ↔ (σ : ℂ) * (Lt x t : ℂ) = 2 * w :=
    ⟨fun h ↦ by rw [h]; linear_combination 2 * w * hσC,
     fun h ↦ by linear_combination -(Lt x t : ℂ) * hσC + (σ : ℂ) * h⟩
  simp only [w] at hlong; simp only [hlong]

/-! ### Gauge Transformations `(4)`, `(6)`, `(7)`, `(8)` -/

/-- Gauge-transformed YON system `\label{YONgauge}` with parameter `μ`. -/
def IsYONGaugeSolutionAt (α β μ : ℝ) (Sh Shx Shxx Sht : ℝ → ℝ → ℂ)
    (Lh Lhx Lht : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ Sh s t) (Shx x t) x ∧ HasDerivAt (fun s ↦ Shx s t) (Shxx x t) x ∧
  HasDerivAt (fun s ↦ Sh x s) (Sht x t) t ∧ HasDerivAt (fun s ↦ Lh s t) (Lhx x t) x ∧
  HasDerivAt (fun s ↦ Lh x s) (Lht x t) t ∧ Complex.I * Sht x t + Shxx x t + 2 * Complex.I *
    (μ : ℂ) * (Lh x t : ℂ) * Shx x t + (((α : ℂ) + (μ : ℂ)) * (Complex.I * (Lhx x t : ℂ) +
      ((α : ℂ) - (μ : ℂ)) * (Lh x t : ℂ) ^ 2 - 2 * (Complex.normSq (Sh x t) : ℂ)) -
      (β : ℂ) * (Lh x t : ℂ)) * Sh x t = 0 ∧
  (Lht x t : ℂ) = 2 * (star (Sh x t) * Shx x t + Sh x t * star (Shx x t))
@[simp] theorem isYONGaugeSolutionAt_iff {α β μ : ℝ} {Sh Shx Shxx Sht : ℝ → ℝ → ℂ}
    {Lh Lhx Lht : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYONGaugeSolutionAt α β μ Sh Shx Shxx Sht Lh Lhx Lht x t ↔
      HasDerivAt (fun s ↦ Sh s t) (Shx x t) x ∧ HasDerivAt (fun s ↦ Shx s t) (Shxx x t) x ∧
      HasDerivAt (fun s ↦ Sh x s) (Sht x t) t ∧ HasDerivAt (fun s ↦ Lh s t) (Lhx x t) x ∧
      HasDerivAt (fun s ↦ Lh x s) (Lht x t) t ∧ Complex.I * Sht x t + Shxx x t + 2 * Complex.I *
        (μ : ℂ) * (Lh x t : ℂ) * Shx x t + (((α : ℂ) + (μ : ℂ)) * (Complex.I * (Lhx x t : ℂ) +
          ((α : ℂ) - (μ : ℂ)) * (Lh x t : ℂ) ^ 2 - 2 * (Complex.normSq (Sh x t) : ℂ)) -
          (β : ℂ) * (Lh x t : ℂ)) * Sh x t = 0 ∧
      (Lht x t : ℂ) = 2 * (star (Sh x t) * Shx x t + Sh x t * star (Shx x t)) := by rfl

/-- Pointwise solution predicate for the third integrable LS system `\label{LS2}`. -/
def IsLS2SolutionAt (S Sx Sxx St : ℝ → ℝ → ℂ) (L Lx Lt : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x ∧
  HasDerivAt (fun s ↦ S x s) (St x t) t ∧ HasDerivAt (fun s ↦ L s t) (Lx x t) x ∧
  HasDerivAt (fun s ↦ L x s) (Lt x t) t ∧ Complex.I * St x t + Sxx x t + Complex.I *
    ((Lx x t : ℂ) * S x t + (L x t : ℂ) * Sx x t) - 2 * (Complex.normSq (S x t) : ℂ) * S x t = 0 ∧
  (Lt x t : ℂ) = 2 * (star (S x t) * Sx x t + S x t * star (Sx x t))
@[simp] theorem isLS2SolutionAt_iff {S Sx Sxx St : ℝ → ℝ → ℂ} {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsLS2SolutionAt S Sx Sxx St L Lx Lt x t ↔
      HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x ∧
      HasDerivAt (fun s ↦ S x s) (St x t) t ∧ HasDerivAt (fun s ↦ L s t) (Lx x t) x ∧
      HasDerivAt (fun s ↦ L x s) (Lt x t) t ∧ Complex.I * St x t + Sxx x t + Complex.I *
        ((Lx x t : ℂ) * S x t + (L x t : ℂ) * Sx x t) -
        2 * (Complex.normSq (S x t) : ℂ) * S x t = 0 ∧
      (Lt x t : ℂ) = 2 * (star (S x t) * Sx x t + S x t * star (Sx x t)) := by rfl

/-- Gauge-transformed LS system `\label{LS2gauge}` with parameter `μ`. -/
def IsLS2GaugeSolutionAt (μ : ℝ) (Sh Shx Shxx Sht : ℝ → ℝ → ℂ)
    (Lh Lhx Lht : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ Sh s t) (Shx x t) x ∧ HasDerivAt (fun s ↦ Shx s t) (Shxx x t) x ∧
  HasDerivAt (fun s ↦ Sh x s) (Sht x t) t ∧ HasDerivAt (fun s ↦ Lh s t) (Lhx x t) x ∧
  HasDerivAt (fun s ↦ Lh x s) (Lht x t) t ∧ Complex.I * Sht x t + Shxx x t + Complex.I *
    (μ : ℂ) * (Lh x t : ℂ) * Shx x t + ((μ : ℂ) + 1) * (Complex.I * ((Lhx x t : ℂ) * Sh x t +
      (Lh x t : ℂ) * Shx x t) - ((μ : ℂ) * (Lh x t : ℂ) ^ 2 +
        2 * (Complex.normSq (Sh x t) : ℂ)) * Sh x t) = 0 ∧
  (Lht x t : ℂ) = 2 * (star (Sh x t) * Shx x t + Sh x t * star (Shx x t))
@[simp] theorem isLS2GaugeSolutionAt_iff {μ : ℝ} {Sh Shx Shxx Sht : ℝ → ℝ → ℂ}
    {Lh Lhx Lht : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsLS2GaugeSolutionAt μ Sh Shx Shxx Sht Lh Lhx Lht x t ↔
      HasDerivAt (fun s ↦ Sh s t) (Shx x t) x ∧ HasDerivAt (fun s ↦ Shx s t) (Shxx x t) x ∧
      HasDerivAt (fun s ↦ Sh x s) (Sht x t) t ∧ HasDerivAt (fun s ↦ Lh s t) (Lhx x t) x ∧
      HasDerivAt (fun s ↦ Lh x s) (Lht x t) t ∧ Complex.I * Sht x t + Shxx x t + Complex.I *
        (μ : ℂ) * (Lh x t : ℂ) * Shx x t + ((μ : ℂ) + 1) * (Complex.I * ((Lhx x t : ℂ) * Sh x t +
          (Lh x t : ℂ) * Shx x t) - ((μ : ℂ) * (Lh x t : ℂ) ^ 2 +
            2 * (Complex.normSq (Sh x t) : ℂ)) * Sh x t) = 0 ∧
      (Lht x t : ℂ) = 2 * (star (Sh x t) * Shx x t + Sh x t * star (Shx x t)) := by rfl

/-- Gauge-transformed short-wave field `S = e^{i φ} \hat{S}`. -/
noncomputable def gaugeS (φ : ℝ → ℝ → ℝ) (Sh : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ x t : ℂ)) * Sh x t
theorem gaugeS_def (φ : ℝ → ℝ → ℝ) (Sh : ℝ → ℝ → ℂ) :
    gaugeS φ Sh = fun x t ↦ Complex.exp (Complex.I * (φ x t : ℂ)) * Sh x t := by rfl
@[simp] theorem gaugeS_apply (φ : ℝ → ℝ → ℝ) (Sh : ℝ → ℝ → ℂ) (x t : ℝ) :
    gaugeS φ Sh x t = Complex.exp (Complex.I * (φ x t : ℂ)) * Sh x t := by rfl

/-- Gauge-transformed `x`-derivative `S_x = e^{i φ} (\hat{S}_x + i μ \hat{L} \hat{S})`. -/
noncomputable def gaugeSx (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Shx : ℝ → ℝ → ℂ) (Lh : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ x t : ℂ)) * (Shx x t + Complex.I * (μ : ℂ) * (Lh x t : ℂ) * Sh x t)
theorem gaugeSx_def (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Shx : ℝ → ℝ → ℂ) (Lh : ℝ → ℝ → ℝ) :
    gaugeSx μ φ Sh Shx Lh = fun x t ↦ Complex.exp (Complex.I * (φ x t : ℂ)) *
      (Shx x t + Complex.I * (μ : ℂ) * (Lh x t : ℂ) * Sh x t) := by rfl
@[simp] theorem gaugeSx_apply (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Shx : ℝ → ℝ → ℂ) (Lh : ℝ → ℝ → ℝ)
    (x t : ℝ) : gaugeSx μ φ Sh Shx Lh x t = Complex.exp (Complex.I * (φ x t : ℂ)) *
      (Shx x t + Complex.I * (μ : ℂ) * (Lh x t : ℂ) * Sh x t) := by rfl

/-- Gauge-transformed second `x`-derivative `S_{xx}` under `φ_x = μ \hat{L}`. -/
noncomputable def gaugeSxx (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Shx Shxx : ℝ → ℝ → ℂ)
    (Lh Lhx : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ := Complex.exp (Complex.I * (φ x t : ℂ)) * (Shxx x t +
  2 * Complex.I * (μ : ℂ) * (Lh x t : ℂ) * Shx x t + (Complex.I * (μ : ℂ) * (Lhx x t : ℂ) -
    ((μ : ℂ) * (Lh x t : ℂ)) ^ 2) * Sh x t)
theorem gaugeSxx_def (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Shx Shxx : ℝ → ℝ → ℂ) (Lh Lhx : ℝ → ℝ → ℝ) :
    gaugeSxx μ φ Sh Shx Shxx Lh Lhx = fun x t ↦ Complex.exp (Complex.I * (φ x t : ℂ)) *
      (Shxx x t + 2 * Complex.I * (μ : ℂ) * (Lh x t : ℂ) * Shx x t + (Complex.I * (μ : ℂ) *
        (Lhx x t : ℂ) - ((μ : ℂ) * (Lh x t : ℂ)) ^ 2) * Sh x t) := by rfl
@[simp] theorem gaugeSxx_apply (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Shx Shxx : ℝ → ℝ → ℂ)
    (Lh Lhx : ℝ → ℝ → ℝ) (x t : ℝ) : gaugeSxx μ φ Sh Shx Shxx Lh Lhx x t =
      Complex.exp (Complex.I * (φ x t : ℂ)) * (Shxx x t + 2 * Complex.I * (μ : ℂ) *
        (Lh x t : ℂ) * Shx x t + (Complex.I * (μ : ℂ) * (Lhx x t : ℂ) -
          ((μ : ℂ) * (Lh x t : ℂ)) ^ 2) * Sh x t) := by rfl

/-- Gauge-transformed `t`-derivative `S_t = e^{i φ} (\hat{S}_t + 2 i μ |\hat{S}|^2 \hat{S})`. -/
noncomputable def gaugeSt (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Sht : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ x t : ℂ)) *
    (Sht x t + 2 * Complex.I * (μ : ℂ) * (Complex.normSq (Sh x t) : ℂ) * Sh x t)
theorem gaugeSt_def (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Sht : ℝ → ℝ → ℂ) :
    gaugeSt μ φ Sh Sht = fun x t ↦ Complex.exp (Complex.I * (φ x t : ℂ)) *
      (Sht x t + 2 * Complex.I * (μ : ℂ) * (Complex.normSq (Sh x t) : ℂ) * Sh x t) := by rfl
@[simp] theorem gaugeSt_apply (μ : ℝ) (φ : ℝ → ℝ → ℝ) (Sh Sht : ℝ → ℝ → ℂ) (x t : ℝ) :
    gaugeSt μ φ Sh Sht x t = Complex.exp (Complex.I * (φ x t : ℂ)) *
      (Sht x t + 2 * Complex.I * (μ : ℂ) * (Complex.normSq (Sh x t) : ℂ) * Sh x t) := by rfl

private lemma normSq_gaugeS (φ : ℝ → ℝ → ℝ) (Sh : ℝ → ℝ → ℂ) (x t : ℝ) :
    Complex.normSq (gaugeS φ Sh x t) = Complex.normSq (Sh x t) := by
  rw [gaugeS_apply, Complex.normSq_mul, Complex.normSq_eq_norm_sq, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I]; norm_num

private lemma hasDerivAt_cexp_gauge_iff {f : ℝ → ℝ} {f' : ℝ} {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ Complex.exp (Complex.I * (f s : ℂ)) * g s)
      (Complex.exp (Complex.I * (f x : ℂ)) * (g' + Complex.I * (f' : ℂ) * g x)) x ↔
    HasDerivAt g g' x := by
  refine ⟨fun h ↦ ?_, fun hg ↦
    ((hf.ofReal_comp.const_mul Complex.I).cexp.fun_mul hg).congr_deriv (by ring)⟩
  have hexp (y : ℝ) :
      Complex.exp (-Complex.I * (f y : ℂ)) * Complex.exp (Complex.I * (f y : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  exact (((hf.ofReal_comp.const_mul (-Complex.I)).cexp.fun_mul h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [← mul_assoc, hexp s, one_mul])).congr_deriv
      (by linear_combination g' * hexp x)

private lemma gauge_eq_equiv {μ : ℝ} {φ : ℝ → ℝ → ℝ} {Sh Shx Shxx Sht : ℝ → ℝ → ℂ}
    {Lh Lhx Lht : ℝ → ℝ → ℝ} {x t : ℝ} {P Q : ℂ}
    (hφx : HasDerivAt (fun s ↦ φ s t) (μ * Lh x t) x)
    (hφt : HasDerivAt (fun s ↦ φ x s) (2 * μ * Complex.normSq (Sh x t)) t)
    (hP : P = Complex.exp (Complex.I * (φ x t : ℂ)) * Q) :
    (HasDerivAt (fun s ↦ gaugeS φ Sh s t) (gaugeSx μ φ Sh Shx Lh x t) x ∧
      HasDerivAt (fun s ↦ gaugeSx μ φ Sh Shx Lh s t) (gaugeSxx μ φ Sh Shx Shxx Lh Lhx x t) x ∧
      HasDerivAt (fun s ↦ gaugeS φ Sh x s) (gaugeSt μ φ Sh Sht x t) t ∧
      HasDerivAt (fun s ↦ Lh s t) (Lhx x t) x ∧ HasDerivAt (fun s ↦ Lh x s) (Lht x t) t ∧
      P = 0 ∧ (Lht x t : ℂ) = 2 * (star (gaugeS φ Sh x t) * gaugeSx μ φ Sh Shx Lh x t +
        gaugeS φ Sh x t * star (gaugeSx μ φ Sh Shx Lh x t))) ↔
    (HasDerivAt (fun s ↦ Sh s t) (Shx x t) x ∧ HasDerivAt (fun s ↦ Shx s t) (Shxx x t) x ∧
      HasDerivAt (fun s ↦ Sh x s) (Sht x t) t ∧ HasDerivAt (fun s ↦ Lh s t) (Lhx x t) x ∧
      HasDerivAt (fun s ↦ Lh x s) (Lht x t) t ∧ Q = 0 ∧
      (Lht x t : ℂ) = 2 * (star (Sh x t) * Shx x t + Sh x t * star (Shx x t))) := by
  have hx1 : HasDerivAt (fun s ↦ gaugeS φ Sh s t) (gaugeSx μ φ Sh Shx Lh x t) x ↔
      HasDerivAt (fun s ↦ Sh s t) (Shx x t) x := by
    convert hasDerivAt_cexp_gauge_iff (g := fun s ↦ Sh s t) (g' := Shx x t) hφx using 2 <;>
      [rfl; (rw [gaugeSx_apply]; push_cast; ring)]
  have ht1 : HasDerivAt (fun s ↦ gaugeS φ Sh x s) (gaugeSt μ φ Sh Sht x t) t ↔
      HasDerivAt (fun s ↦ Sh x s) (Sht x t) t := by
    convert hasDerivAt_cexp_gauge_iff (g := fun s ↦ Sh x s) (g' := Sht x t) hφt using 2 <;>
      [rfl; (rw [gaugeSt_apply]; push_cast; ring)]
  have hx2 (h1 : HasDerivAt (fun s ↦ Sh s t) (Shx x t) x)
      (h4 : HasDerivAt (fun s ↦ Lh s t) (Lhx x t) x) : HasDerivAt (fun s ↦
      gaugeSx μ φ Sh Shx Lh s t) (gaugeSxx μ φ Sh Shx Shxx Lh Lhx x t) x ↔
      HasDerivAt (fun s ↦ Shx s t) (Shxx x t) x := by
    have hm := (h4.ofReal_comp.const_mul (Complex.I * (μ : ℂ))).fun_mul h1
    have hw := (hasDerivAt_cexp_gauge_iff (g := fun s ↦ Shx s t + Complex.I * (μ : ℂ) *
      (Lh s t : ℂ) * Sh s t) (g' := Shxx x t + Complex.I * (μ : ℂ) * (Lhx x t : ℂ) * Sh x t +
      Complex.I * (μ : ℂ) * (Lh x t : ℂ) * Shx x t) hφx).trans ⟨fun h ↦ ((h.fun_sub
        hm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv
        (by ring), fun h ↦ (h.fun_add hm).congr_deriv (by ring)⟩
    convert hw using 2
    · ext s; simp [gaugeSx_apply, mul_assoc]
    · rw [gaugeSxx_apply]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hlong : star (gaugeS φ Sh x t) * gaugeSx μ φ Sh Shx Lh x t + gaugeS φ Sh x t *
      star (gaugeSx μ φ Sh Shx Lh x t) = star (Sh x t) * Shx x t + Sh x t * star (Shx x t) := by
    rw [gaugeS_apply, gaugeSx_apply]; simp only [star_add, star_mul, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp_rw [← Complex.star_def]; linear_combination (star (Sh x t) * Shx x t + Sh x t *
      star (Shx x t)) * (by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] :
        Complex.exp (-(Complex.I * (φ x t : ℂ))) * Complex.exp (Complex.I * (φ x t : ℂ)) = 1)
  refine ⟨fun ⟨h1, h2, h3, h4, h5, hs, hl⟩ ↦ ?_, fun ⟨h1, h2, h3, h4, h5, hs, hl⟩ ↦ ?_⟩
  · rw [hP, mul_eq_zero] at hs; exact ⟨hx1.mp h1, (hx2 (hx1.mp h1) h4).mp h2, ht1.mp h3, h4, h5,
      hs.resolve_left (Complex.exp_ne_zero _), by rw [← hlong, hl]⟩
  · exact ⟨hx1.mpr h1, (hx2 h1 h4).mpr h2, ht1.mpr h3, h4, h5, by rw [hP, hs, mul_zero],
      by rw [hlong, hl]⟩

/-- Equivalence between `\label{YON}` and `\label{YONgauge}` under `\label{gauge}`. -/
theorem isYONSolutionAt_gauge_iff {α β μ : ℝ} {φ : ℝ → ℝ → ℝ}
    {Sh Shx Shxx Sht : ℝ → ℝ → ℂ} {Lh Lhx Lht : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφx : HasDerivAt (fun s ↦ φ s t) (μ * Lh x t) x)
    (hφt : HasDerivAt (fun s ↦ φ x s) (2 * μ * Complex.normSq (Sh x t)) t) :
    IsYONSolutionAt α β (gaugeS φ Sh) (gaugeSx μ φ Sh Shx Lh)
      (gaugeSxx μ φ Sh Shx Shxx Lh Lhx) (gaugeSt μ φ Sh Sht) Lh Lhx Lht x t ↔
      IsYONGaugeSolutionAt α β μ Sh Shx Shxx Sht Lh Lhx Lht x t := by
  simp only [isYONSolutionAt_iff, isYONGaugeSolutionAt_iff]; refine gauge_eq_equiv hφx hφt ?_
  rw [normSq_gaugeS, gaugeSt_apply, gaugeSxx_apply, gaugeS_apply]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Equivalence between `\label{LS2}` and `\label{LS2gauge}` under `\label{gauge}`. -/
theorem isLS2SolutionAt_gauge_iff {μ : ℝ} {φ : ℝ → ℝ → ℝ}
    {Sh Shx Shxx Sht : ℝ → ℝ → ℂ} {Lh Lhx Lht : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφx : HasDerivAt (fun s ↦ φ s t) (μ * Lh x t) x)
    (hφt : HasDerivAt (fun s ↦ φ x s) (2 * μ * Complex.normSq (Sh x t)) t) :
    IsLS2SolutionAt (gaugeS φ Sh) (gaugeSx μ φ Sh Shx Lh)
      (gaugeSxx μ φ Sh Shx Shxx Lh Lhx) (gaugeSt μ φ Sh Sht) Lh Lhx Lht x t ↔
      IsLS2GaugeSolutionAt μ Sh Shx Shxx Sht Lh Lhx Lht x t := by
  simp only [isLS2SolutionAt_iff, isLS2GaugeSolutionAt_iff]; refine gauge_eq_equiv hφx hφt ?_
  rw [normSq_gaugeS, gaugeSt_apply, gaugeSxx_apply, gaugeSx_apply, gaugeS_apply]
  ring_nf; simp only [Complex.I_sq]; ring

/-! ### Conservation Laws (Section 4) -/

/-- First conserved density `ρ₁ = L`. -/
def yonDensity1 (L : ℝ) : ℝ := L
theorem yonDensity1_def : yonDensity1 = fun L : ℝ ↦ L := by rfl
@[simp] theorem yonDensity1_apply (L : ℝ) : yonDensity1 L = L := by rfl
/-- First conserved current `g₁ = 2 |S|²`. -/
def yonFlux1 (S : ℂ) : ℝ := 2 * Complex.normSq S
theorem yonFlux1_def : yonFlux1 = fun S : ℂ ↦ 2 * Complex.normSq S := by rfl
@[simp] theorem yonFlux1_apply (S : ℂ) : yonFlux1 S = 2 * Complex.normSq S := by rfl
/-- Second conserved density `ρ₂ = |S|² - (α / 2) L²`. -/
noncomputable def yonDensity2 (α : ℝ) (S : ℂ) (L : ℝ) : ℝ := Complex.normSq S - (α / 2) * L ^ 2
theorem yonDensity2_def (α : ℝ) :
    yonDensity2 α = fun (S : ℂ) (L : ℝ) ↦ Complex.normSq S - (α / 2) * L ^ 2 := by rfl
@[simp] theorem yonDensity2_apply (α : ℝ) (S : ℂ) (L : ℝ) :
    yonDensity2 α S L = Complex.normSq S - (α / 2) * L ^ 2 := by rfl
/-- Second conserved current `g₂ = 2 Im(S S*_x) - 2 α L |S|²`. -/
def yonFlux2 (α : ℝ) (S Sx : ℂ) (L : ℝ) : ℝ :=
  2 * (S * star Sx).im - 2 * α * L * Complex.normSq S
theorem yonFlux2_def (α : ℝ) : yonFlux2 α = fun (S Sx : ℂ) (L : ℝ) ↦
    2 * (S * star Sx).im - 2 * α * L * Complex.normSq S := by rfl
@[simp] theorem yonFlux2_apply (α : ℝ) (S Sx : ℂ) (L : ℝ) :
    yonFlux2 α S Sx L = 2 * (S * star Sx).im - 2 * α * L * Complex.normSq S := by rfl

/-- First conservation law `(ρ₁)_t = (g₁)_x` for any YON solution. -/
theorem IsYONSolutionAt.conservation_law_one {α β : ℝ} {S Sx Sxx St : ℝ → ℝ → ℂ}
    {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ} (h : IsYONSolutionAt α β S Sx Sxx St L Lx Lt x t) :
    ∃ d1t g1x : ℝ, HasDerivAt (fun s ↦ yonDensity1 (L x s)) d1t t ∧
      HasDerivAt (fun s ↦ yonFlux1 (S s t)) g1x x ∧ d1t = g1x :=
  ⟨Lt x t, Lt x t, h.hasDerivAt_L_t, h.hasDerivAt_two_normSq, rfl⟩

/-- Second conservation law `(ρ₂)_t = (g₂)_x` for any YON solution. -/
theorem IsYONSolutionAt.conservation_law_two {α β : ℝ} {S Sx Sxx St : ℝ → ℝ → ℂ}
    {L Lx Lt : ℝ → ℝ → ℝ} {x t : ℝ} (h : IsYONSolutionAt α β S Sx Sxx St L Lx Lt x t) :
    ∃ d2t g2x : ℝ, HasDerivAt (fun s ↦ yonDensity2 α (S x s) (L x s)) d2t t ∧
      HasDerivAt (fun s ↦ yonFlux2 α (S s t) (Sx s t) (L s t)) g2x x ∧ d2t = g2x := by
  let c : ℂ := star (S x t) * St x t + S x t * star (St x t)
  have hSnorm_x : HasDerivAt (fun s ↦ Complex.normSq (S s t)) (Lt x t / 2) x :=
    ((h.hasDerivAt_two_normSq.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
  refine ⟨c.re - α * L x t * Lt x t, 2 * (Sx x t * star (Sx x t) + S x t * star (Sxx x t)).im -
      (2 * α * Lx x t * Complex.normSq (S x t) + 2 * α * L x t * (Lt x t / 2)),
    (hasDerivAt_re_of (hasDerivAt_normSq_complex h.hasDerivAt_S_t)).sub
      (((h.hasDerivAt_L_t.pow 2).const_mul (α / 2)).congr_deriv (by ring)),
    ((hasDerivAt_im_of (h.hasDerivAt_S_x.mul h.hasDerivAt_Sx_x.star)).const_mul 2).sub
      ((h.hasDerivAt_L_x.const_mul (2 * α)).mul hSnorm_x), ?_⟩
  have hS_t_eq : St x t = Complex.I * Sxx x t - (α : ℂ) * (Lx x t : ℂ) * S x t +
      Complex.I * (((α : ℂ) * (L x t : ℂ)) ^ 2 - (β : ℂ) * (L x t : ℂ) -
        2 * (α : ℂ) * (Complex.normSq (S x t) : ℂ)) * S x t := by
    have hI := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using h.short_eq)
    rw [← one_mul (St x t), ← neg_neg (1 : ℂ), ← Complex.I_mul_I, neg_mul, mul_assoc, hI]
    ring_nf; simp only [Complex.I_sq]; ring
  simp only [c, hS_t_eq, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; norm_num; ring

/-! ### YON Lax Pair `(22)`--`(24)` and Compatibility Equivalence -/

/-- YON potential matrix `Q`. -/
def yonQ (α β : ℝ) (S : ℂ) (L : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, S, Complex.I * (L : ℂ)], ![(α : ℂ) * star S, 0, star S],
    ![Complex.I * ((α : ℂ) ^ 2 * (L : ℂ) - (β : ℂ)), (α : ℂ) * S, 0]]
theorem yonQ_def (α β : ℝ) (S : ℂ) (L : ℝ) : yonQ α β S L =
    Matrix.of ![![0, S, Complex.I * (L : ℂ)], ![(α : ℂ) * star S, 0, star S],
      ![Complex.I * ((α : ℂ) ^ 2 * (L : ℂ) - (β : ℂ)), (α : ℂ) * S, 0]] := by rfl
@[simp] theorem yonQ_apply (α β : ℝ) (S : ℂ) (L : ℝ) (i j : Fin 3) : yonQ α β S L i j =
    ![![0, S, Complex.I * (L : ℂ)], ![(α : ℂ) * star S, 0, star S],
      ![Complex.I * ((α : ℂ) ^ 2 * (L : ℂ) - (β : ℂ)), (α : ℂ) * S, 0]] i j := by rfl
theorem isOffDiag_yonQ (α β : ℝ) (S : ℂ) (L : ℝ) : IsOffDiag (yonQ α β S L) := by
  rw [isOffDiag_iff]; intro i; fin_cases i <;> simp

/-- Linearized variation matrix `δQ` / `Q_x` / `Q_t` matching `yonQ α 0 dS dL`. -/
def yonQVar (α : ℝ) (dS : ℂ) (dL : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := yonQ α 0 dS dL
theorem yonQVar_def (α : ℝ) (dS : ℂ) (dL : ℝ) : yonQVar α dS dL = yonQ α 0 dS dL := by rfl
@[simp] theorem yonQVar_apply (α : ℝ) (dS : ℂ) (dL : ℝ) (i j : Fin 3) :
    yonQVar α dS dL i j = yonQ α 0 dS dL i j := by rfl
theorem isOffDiag_yonQVar (α : ℝ) (dS : ℂ) (dL : ℝ) : IsOffDiag (yonQVar α dS dL) :=
  isOffDiag_yonQ α 0 dS dL

/-- Constant diagonal matrix `A = (i/3) diag(1, -2, 1)`. -/
noncomputable def yonA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.I / 3, -2 * Complex.I / 3, Complex.I / 3]
theorem yonA_def :
    yonA = Matrix.diagonal ![Complex.I / 3, -2 * Complex.I / 3, Complex.I / 3] := by rfl
@[simp] theorem yonA_apply (i j : Fin 3) :
    yonA i j = if i = j then ![Complex.I / 3, -2 * Complex.I / 3, Complex.I / 3] i else 0 := by
  rw [yonA_def, Matrix.diagonal_apply]
theorem isDiagMatrix_yonA : IsDiagMatrix yonA := by rw [yonA_def]; exact isDiagMatrix_diagonal _

/-- Lax matrix `B` for the YON system. -/
def yonB (α : ℝ) (S : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, Complex.I * S, 0], ![Complex.I * (α : ℂ) * star S, 0, -Complex.I * star S],
    ![0, -Complex.I * (α : ℂ) * S, 0]]
theorem yonB_def (α : ℝ) (S : ℂ) : yonB α S =
    Matrix.of ![![0, Complex.I * S, 0], ![Complex.I * (α : ℂ) * star S, 0, -Complex.I * star S],
      ![0, -Complex.I * (α : ℂ) * S, 0]] := by rfl
@[simp] theorem yonB_apply (α : ℝ) (S : ℂ) (i j : Fin 3) : yonB α S i j =
    ![![0, Complex.I * S, 0], ![Complex.I * (α : ℂ) * star S, 0, -Complex.I * star S],
      ![0, -Complex.I * (α : ℂ) * S, 0]] i j := by rfl

private def yonCMat (α β : ℝ) (v ls lss dS dSx : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![
  ![-Complex.I * (α : ℂ) * v, -(α : ℂ) * ls + Complex.I * dSx, Complex.I * v],
  ![-(α : ℂ) ^ 2 * lss + (β : ℂ) * star dS - Complex.I * (α : ℂ) * star dSx,
    2 * Complex.I * (α : ℂ) * v, -(α : ℂ) * lss - Complex.I * star dSx],
  ![Complex.I * (α : ℂ) ^ 2 * v, -(α : ℂ) ^ 2 * ls + (β : ℂ) * dS + Complex.I * (α : ℂ) * dSx,
    -Complex.I * (α : ℂ) * v]]

/-- Lax matrix `C` for the YON system. -/
def yonC (α β : ℝ) (S Sx : ℂ) (L : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  yonCMat α β (Complex.normSq S : ℂ) ((L : ℂ) * S) ((L : ℂ) * star S) S Sx
theorem yonC_def (α β : ℝ) (S Sx : ℂ) (L : ℝ) : yonC α β S Sx L = Matrix.of ![
  ![-Complex.I * (α : ℂ) * (Complex.normSq S : ℂ), -(α : ℂ) * (L : ℂ) * S + Complex.I * Sx,
    Complex.I * (Complex.normSq S : ℂ)],
  ![-(α : ℂ) ^ 2 * (L : ℂ) * star S + (β : ℂ) * star S - Complex.I * (α : ℂ) * star Sx,
    2 * Complex.I * (α : ℂ) * (Complex.normSq S : ℂ), -(α : ℂ) * (L : ℂ) * star S -
    Complex.I * star Sx],
  ![Complex.I * (α : ℂ) ^ 2 * (Complex.normSq S : ℂ), -(α : ℂ) ^ 2 * (L : ℂ) * S + (β : ℂ) * S +
    Complex.I * (α : ℂ) * Sx, -Complex.I * (α : ℂ) * (Complex.normSq S : ℂ)]] := by
  dsimp [yonC, yonCMat]; ring_nf
@[simp] theorem yonC_apply (α β : ℝ) (S Sx : ℂ) (L : ℝ) (i j : Fin 3) : yonC α β S Sx L i j =
  ![![-Complex.I * (α : ℂ) * (Complex.normSq S : ℂ), -(α : ℂ) * (L : ℂ) * S + Complex.I * Sx,
      Complex.I * (Complex.normSq S : ℂ)],
    ![-(α : ℂ) ^ 2 * (L : ℂ) * star S + (β : ℂ) * star S - Complex.I * (α : ℂ) * star Sx,
      2 * Complex.I * (α : ℂ) * (Complex.normSq S : ℂ), -(α : ℂ) * (L : ℂ) * star S -
      Complex.I * star Sx],
    ![Complex.I * (α : ℂ) ^ 2 * (Complex.normSq S : ℂ), -(α : ℂ) ^ 2 * (L : ℂ) * S +
      (β : ℂ) * S + Complex.I * (α : ℂ) * Sx, -Complex.I * (α : ℂ) * (Complex.normSq S : ℂ)]]
    i j := by rw [yonC_def, Matrix.of_apply]

/-- Explicit `x`-derivative `C_x` of `yonC α β S Sx L`. -/
def yonCx (α β : ℝ) (S Sx Sxx : ℂ) (L Lx : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  yonCMat α β (star S * Sx + S * star Sx) ((Lx : ℂ) * S + (L : ℂ) * Sx)
    ((Lx : ℂ) * star S + (L : ℂ) * star Sx) Sx Sxx
theorem yonCx_def (α β : ℝ) (S Sx Sxx : ℂ) (L Lx : ℝ) : yonCx α β S Sx Sxx L Lx =
  let nsx := star S * Sx + S * star Sx; let lsx := (Lx : ℂ) * S + (L : ℂ) * Sx
  let lssx := (Lx : ℂ) * star S + (L : ℂ) * star Sx; Matrix.of ![
  ![-Complex.I * (α : ℂ) * nsx, -(α : ℂ) * lsx + Complex.I * Sxx, Complex.I * nsx],
  ![-(α : ℂ) ^ 2 * lssx + (β : ℂ) * star Sx - Complex.I * (α : ℂ) * star Sxx,
    2 * Complex.I * (α : ℂ) * nsx, -(α : ℂ) * lssx - Complex.I * star Sxx],
  ![Complex.I * (α : ℂ) ^ 2 * nsx, -(α : ℂ) ^ 2 * lsx + (β : ℂ) * Sx +
    Complex.I * (α : ℂ) * Sxx, -Complex.I * (α : ℂ) * nsx]] := by rfl

private lemma laxB_yonA_eq (Q : Matrix (Fin 3) (Fin 3) ℂ) : laxB yonA Q = Matrix.of ![
    ![0, Complex.I * Q 0 1, 0], ![Complex.I * Q 1 0, 0, -Complex.I * Q 1 2],
    ![0, -Complex.I * Q 2 1, 0]] := by
  ext i j; simp_rw [laxB_apply, yonA_apply, sigmaDiag_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [-mul_eq_mul_right_iff] <;> ring

private lemma laxC_yonA_eq {Q : Matrix (Fin 3) (Fin 3) ℂ} (hQ : IsOffDiag Q)
    (Qx : Matrix (Fin 3) (Fin 3) ℂ) : laxC yonA Q Qx = Matrix.of ![
    ![-Complex.I * Q 0 1 * Q 1 0, Complex.I * Qx 0 1 + Complex.I * (Q 0 2 * Q 2 1),
      Complex.I * Q 0 1 * Q 1 2], ![-Complex.I * Qx 1 0 + Complex.I * (Q 1 2 * Q 2 0),
      Complex.I * (Q 0 1 * Q 1 0 + Q 1 2 * Q 2 1), -Complex.I * Qx 1 2 + Complex.I * (Q 1 0 *
      Q 0 2)], ![Complex.I * Q 2 1 * Q 1 0, Complex.I * Qx 2 1 + Complex.I * (Q 2 0 * Q 0 1),
      -Complex.I * Q 1 2 * Q 2 1]] := by
  rw [isOffDiag_iff] at hQ; ext i j; fin_cases i <;> fin_cases j <;> (
    simp only [laxC_apply, laxB_apply, Matrix.adCommutator_apply, Matrix.sub_apply, Fin.isValue,
      Matrix.mul_apply, Fin.sum_univ_three, yonA_apply, sigmaDiag_def, Matrix.of_apply]
    simp [-mul_eq_mul_right_iff, hQ]; field_simp; ring)

/-- `yonB α S` equals `laxB yonA (yonQ α β S L)`. -/
theorem yonB_eq_laxB (α β : ℝ) (S : ℂ) (L : ℝ) : yonB α S = laxB yonA (yonQ α β S L) := by
  rw [laxB_yonA_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem yonB_eq_laxB_yonQVar (α : ℝ) (dS : ℂ) (dL : ℝ) :
    yonB α dS = laxB yonA (yonQVar α dS dL) := yonB_eq_laxB α 0 dS dL

/-- `yonC α β S Sx L` equals `laxC yonA (yonQ α β S L) (yonQVar α Sx Lx)`. -/
theorem yonC_eq_laxC (α β : ℝ) (S Sx : ℂ) (L Lx : ℝ) :
    yonC α β S Sx L = laxC yonA (yonQ α β S L) (yonQVar α Sx Lx) := by
  rw [laxC_yonA_eq (isOffDiag_yonQ α β S L)]; ext i j; fin_cases i <;> fin_cases j <;>
    (simp [← Complex.mul_conj]; ring_nf; repeat rw [Complex.I_sq]; ring)

/-- Entrywise `x`-derivative of `s ↦ yonC α β (S s t) (Sx s t) (L s t)`. -/
theorem hasEntryDerivAt_yonC {α β : ℝ} {S Sx : ℝ → ℝ → ℂ} {Sxx : ℂ} {L : ℝ → ℝ → ℝ}
    {Lx x t : ℝ} (hS : HasDerivAt (fun s ↦ S s t) (Sx x t) x)
    (hSx : HasDerivAt (fun s ↦ Sx s t) Sxx x) (hL : HasDerivAt (fun s ↦ L s t) Lx x) :
    Matrix.HasEntryDerivAt (fun s ↦ yonC α β (S s t) (Sx s t) (L s t))
      (yonCx α β (S x t) (Sx x t) Sxx (L x t) Lx) x := by
  have hns := hasDerivAt_normSq_complex hS; have hL' := hL.ofReal_comp
  rw [Matrix.hasEntryDerivAt_iff]; intro i j; simp only [yonC_apply, yonCx_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> (first
    | refine (hns.const_mul (-Complex.I * (α : ℂ))).congr_deriv ?_
    | refine (((hL'.const_mul (-(α : ℂ))).mul hS).add (hSx.const_mul Complex.I)).congr_deriv ?_
    | refine (hns.const_mul Complex.I).congr_deriv ?_
    | refine ((((hL'.const_mul (-(α : ℂ) ^ 2)).mul hS.star).add (hS.star.const_mul (β : ℂ))).sub
        (hSx.star.const_mul (Complex.I * (α : ℂ)))).congr_deriv ?_
    | refine (hns.const_mul (2 * Complex.I * (α : ℂ))).congr_deriv ?_
    | refine (((hL'.const_mul (-(α : ℂ))).mul hS.star).sub
        (hSx.star.const_mul Complex.I)).congr_deriv ?_
    | refine (hns.const_mul (Complex.I * (α : ℂ) ^ 2)).congr_deriv ?_
    | refine ((((hL'.const_mul (-(α : ℂ) ^ 2)).mul hS).add (hS.const_mul (β : ℂ))).add
        (hSx.const_mul (Complex.I * (α : ℂ)))).congr_deriv ?_)
  all_goals simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  all_goals ring

private lemma yonCx_diag_eq_laxCDiagDeriv (α β : ℝ) (S Sx Sxx : ℂ) (L Lx : ℝ) (j : Fin 3) :
    yonCx α β S Sx Sxx L Lx j j = laxCDiagDeriv yonA (yonQ α β S L) (yonQVar α Sx Lx) j := by
  fin_cases j <;> (simp [yonCx_def, laxCDiagDeriv_def, Fin.sum_univ_three]; ring)

private lemma offDiag_mat_eq_zero_iff {α : ℝ} {D : Matrix (Fin 3) (Fin 3) ℂ} {p q : ℂ}
    (hD : D = Matrix.of ![![0, -Complex.I * p, Complex.I * q],
      ![Complex.I * (α : ℂ) * star p, 0, Complex.I * star p],
      ![Complex.I * (α : ℂ) ^ 2 * q, -Complex.I * (α : ℂ) * p, 0]]) :
    (p = 0 ∧ q = 0) ↔ ∀ i j : Fin 3, D i j = 0 := by
  subst hD; exact ⟨fun ⟨hp, hq⟩ i j ↦ by rw [hp, hq]; fin_cases i <;> fin_cases j <;> simp,
    fun h ↦ ⟨by simpa [Complex.I_ne_zero] using h 0 1, by simpa [Complex.I_ne_zero] using h 0 2⟩⟩

/-- Equivalence between `IsYONSolutionAt` and Lax compatibility `\label{compat}`. -/
theorem isYONSolutionAt_iff_laxCompatible {α β : ℝ} {S Sx Sxx St : ℝ → ℝ → ℂ}
    {L Lx Lt : ℝ → ℝ → ℝ} {Cx : Matrix (Fin 3) (Fin 3) ℂ} {x t : ℝ}
    (hSx : HasDerivAt (fun s ↦ S s t) (Sx x t) x) (hSxx : HasDerivAt (fun s ↦ Sx s t) (Sxx x t) x)
    (hSt : HasDerivAt (fun s ↦ S x s) (St x t) t) (hLx : HasDerivAt (fun s ↦ L s t) (Lx x t) x)
    (hLt : HasDerivAt (fun s ↦ L x s) (Lt x t) t)
    (hCx : Matrix.HasEntryDerivAt (fun s ↦ yonC α β (S s t) (Sx s t) (L s t)) Cx x) :
    IsYONSolutionAt α β S Sx Sxx St L Lx Lt x t ↔
      ∀ lam : ℂ, IsLaxCompatibleAt (yonQ α β (S x t) (L x t))
        (yonQVar α (St x t) (Lt x t)) yonA (yonB α (S x t)) (yonB α (Sx x t))
        (yonC α β (S x t) (Sx x t) (L x t)) Cx lam := by
  have hCx_eq : Cx = yonCx α β (S x t) (Sx x t) (Sxx x t) (L x t) (Lx x t) :=
    Matrix.ext fun i j ↦ (hCx.apply i j).unique ((hasEntryDerivAt_yonC hSx hSxx hLx).apply i j)
  rw [yonB_eq_laxB α β (S x t) (L x t), yonB_eq_laxB_yonQVar α (Sx x t) (Lx x t),
    yonC_eq_laxC α β (S x t) (Sx x t) (L x t) (Lx x t), isLaxCompatibleAt_iff_offDiag_evolution
      isDiagMatrix_yonA (isOffDiag_yonQ _ _ _ _) (isOffDiag_yonQVar _ _ _)
      (fun j ↦ by rw [hCx_eq, yonCx_diag_eq_laxCDiagDeriv]),
    hCx_eq, ← yonC_eq_laxC, isYONSolutionAt_iff]
  simp only [hSx, hSxx, hSt, hLx, hLt, true_and]
  let p : ℂ := Complex.I * St x t + Sxx x t + (Complex.I * (α : ℂ) * (Lx x t : ℂ) +
    ((α : ℂ) * (L x t : ℂ)) ^ 2 - (β : ℂ) * (L x t : ℂ) -
    2 * (α : ℂ) * (Complex.normSq (S x t) : ℂ)) * S x t
  let q : ℂ := (Lt x t : ℂ) - 2 * (star (S x t) * Sx x t + S x t * star (Sx x t))
  have hD : yonQVar α (St x t) (Lt x t) - (yonCx α β (S x t) (Sx x t) (Sxx x t) (L x t) (Lx x t) -
      Matrix.adCommutator (yonQ α β (S x t) (L x t)) (yonC α β (S x t) (Sx x t) (L x t))) =
      Matrix.of ![![0, -Complex.I * p, Complex.I * q], ![Complex.I * (α : ℂ) * star p, 0,
        Complex.I * star p], ![Complex.I * (α : ℂ) ^ 2 * q, -Complex.I * (α : ℂ) * p, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> (
      dsimp [p, q]
      simp [Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_three, yonCx_def,
        ← Complex.mul_conj, map_add, map_sub, map_mul, map_pow, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      ring_nf; repeat rw [Complex.I_sq]; ring)
  have hiff := offDiag_mat_eq_zero_iff (α := α) hD
  refine ⟨fun ⟨hp, hq⟩ i j _ ↦ sub_eq_zero.mp (hiff.mp ⟨hp, sub_eq_zero.mpr hq⟩ i j), fun h ↦ ?_⟩
  have ⟨hp, hq⟩ := hiff.mpr fun i j ↦ if hij : i = j then by subst hij; rw [hD]; fin_cases i <;>
    simp else sub_eq_zero.mpr (h i j hij)
  exact ⟨hp, sub_eq_zero.mp hq⟩

/-! ### Linearized YON System `(25)` and Equivalence with `linearizedOp` -/

/-- Pointwise solution predicate for the linearized YON system `\label{linearYON}`, with `Sx`
giving the `x`-derivative of `S` needed for `(S δS^* + S^* δS)_x`. -/
def IsLinearizedYONAt (α β : ℝ) (S Sx : ℝ → ℝ → ℂ) (L Lx : ℝ → ℝ → ℝ)
    (δS δSx δSxx δSt : ℝ → ℝ → ℂ) (δL δLx δLt : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ L s t) (Lx x t) x ∧
  HasDerivAt (fun s ↦ δS s t) (δSx x t) x ∧ HasDerivAt (fun s ↦ δSx s t) (δSxx x t) x ∧
  HasDerivAt (fun s ↦ δS x s) (δSt x t) t ∧ HasDerivAt (fun s ↦ δL s t) (δLx x t) x ∧
  HasDerivAt (fun s ↦ δL x s) (δLt x t) t ∧ Complex.I * δSt x t + δSxx x t + (Complex.I *
    (α : ℂ) * (Lx x t : ℂ) + ((α : ℂ) * (L x t : ℂ)) ^ 2 - (β : ℂ) * (L x t : ℂ) - 4 * (α : ℂ) *
      (Complex.normSq (S x t) : ℂ)) * δS x t + Complex.I * (α : ℂ) * S x t * (δLx x t : ℂ) +
    (2 * (α : ℂ) ^ 2 * (L x t : ℂ) - (β : ℂ)) * S x t * (δL x t : ℂ) -
    2 * (α : ℂ) * S x t ^ 2 * star (δS x t) = 0 ∧
  (δLt x t : ℂ) = 2 * (Sx x t * star (δS x t) + S x t * star (δSx x t) +
    star (Sx x t) * δS x t + star (S x t) * δSx x t)
@[simp] theorem isLinearizedYONAt_iff {α β : ℝ} {S Sx : ℝ → ℝ → ℂ} {L Lx : ℝ → ℝ → ℝ}
    {δS δSx δSxx δSt : ℝ → ℝ → ℂ} {δL δLx δLt : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsLinearizedYONAt α β S Sx L Lx δS δSx δSxx δSt δL δLx δLt x t ↔
      HasDerivAt (fun s ↦ S s t) (Sx x t) x ∧ HasDerivAt (fun s ↦ L s t) (Lx x t) x ∧
      HasDerivAt (fun s ↦ δS s t) (δSx x t) x ∧ HasDerivAt (fun s ↦ δSx s t) (δSxx x t) x ∧
      HasDerivAt (fun s ↦ δS x s) (δSt x t) t ∧ HasDerivAt (fun s ↦ δL s t) (δLx x t) x ∧
      HasDerivAt (fun s ↦ δL x s) (δLt x t) t ∧ Complex.I * δSt x t + δSxx x t + (Complex.I *
        (α : ℂ) * (Lx x t : ℂ) + ((α : ℂ) * (L x t : ℂ)) ^ 2 - (β : ℂ) * (L x t : ℂ) -
          4 * (α : ℂ) * (Complex.normSq (S x t) : ℂ)) * δS x t + Complex.I * (α : ℂ) * S x t *
        (δLx x t : ℂ) + (2 * (α : ℂ) ^ 2 * (L x t : ℂ) - (β : ℂ)) * S x t * (δL x t : ℂ) -
        2 * (α : ℂ) * S x t ^ 2 * star (δS x t) = 0 ∧
      (δLt x t : ℂ) = 2 * (Sx x t * star (δS x t) + S x t * star (δSx x t) +
        star (Sx x t) * δS x t + star (S x t) * δSx x t) := by rfl

/-- Explicit linearization `δC` of `yonC` around `(S, L)` in direction `(δS, δSx, δL)`. -/
def yonLinearizedC (α β : ℝ) (S : ℂ) (L : ℝ) (δS δSx : ℂ) (δL : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  yonCMat α β (δS * star S + S * star δS) ((δL : ℂ) * S + (L : ℂ) * δS)
    ((δL : ℂ) * star S + (L : ℂ) * star δS) δS δSx
theorem yonLinearizedC_def (α β : ℝ) (S : ℂ) (L : ℝ) (δS δSx : ℂ) (δL : ℝ) :
    yonLinearizedC α β S L δS δSx δL = let v := δS * star S + S * star δS
      let ls := (δL : ℂ) * S + (L : ℂ) * δS; let lss := (δL : ℂ) * star S + (L : ℂ) * star δS
      Matrix.of ![![-Complex.I * (α : ℂ) * v, -(α : ℂ) * ls + Complex.I * δSx, Complex.I * v],
        ![-(α : ℂ) ^ 2 * lss + (β : ℂ) * star δS - Complex.I * (α : ℂ) * star δSx,
          2 * Complex.I * (α : ℂ) * v, -(α : ℂ) * lss - Complex.I * star δSx],
        ![Complex.I * (α : ℂ) ^ 2 * v, -(α : ℂ) ^ 2 * ls + (β : ℂ) * δS +
          Complex.I * (α : ℂ) * δSx, -Complex.I * (α : ℂ) * v]] := by rfl

/-- Explicit `x`-derivative `δC_x` of `yonLinearizedC`. -/
def yonLinearizedCDeriv (α β : ℝ) (S Sx : ℂ) (L Lx : ℝ) (δS δSx δSxx : ℂ) (δL δLx : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  yonCMat α β (δSx * star S + δS * star Sx + Sx * star δS + S * star δSx)
    ((δLx : ℂ) * S + (δL : ℂ) * Sx + (Lx : ℂ) * δS + (L : ℂ) * δSx)
    ((δLx : ℂ) * star S + (δL : ℂ) * star Sx + (Lx : ℂ) * star δS + (L : ℂ) * star δSx) δSx δSxx
theorem yonLinearizedCDeriv_def (α β : ℝ) (S Sx : ℂ) (L Lx : ℝ) (δS δSx δSxx : ℂ)
    (δL δLx : ℝ) : yonLinearizedCDeriv α β S Sx L Lx δS δSx δSxx δL δLx =
      let vx := δSx * star S + δS * star Sx + Sx * star δS + S * star δSx
      let lsx := (δLx : ℂ) * S + (δL : ℂ) * Sx + (Lx : ℂ) * δS + (L : ℂ) * δSx
      let lssx := (δLx : ℂ) * star S + (δL : ℂ) * star Sx + (Lx : ℂ) * star δS +
        (L : ℂ) * star δSx; Matrix.of ![
        ![-Complex.I * (α : ℂ) * vx, -(α : ℂ) * lsx + Complex.I * δSxx, Complex.I * vx],
        ![-(α : ℂ) ^ 2 * lssx + (β : ℂ) * star δSx - Complex.I * (α : ℂ) * star δSxx,
          2 * Complex.I * (α : ℂ) * vx, -(α : ℂ) * lssx - Complex.I * star δSxx],
        ![Complex.I * (α : ℂ) ^ 2 * vx, -(α : ℂ) ^ 2 * lsx + (β : ℂ) * δSx +
          Complex.I * (α : ℂ) * δSxx, -Complex.I * (α : ℂ) * vx]] := by rfl

private lemma linearizedC_yonA_eq {Q V : Matrix (Fin 3) (Fin 3) ℂ} (hQ : IsOffDiag Q)
    (hV : IsOffDiag V) (Vx : Matrix (Fin 3) (Fin 3) ℂ) : linearizedC yonA Q V Vx = Matrix.of ![
    ![-Complex.I * (V 0 1 * Q 1 0 + Q 0 1 * V 1 0), Complex.I * Vx 0 1 + Complex.I * (V 0 2 *
      Q 2 1 + Q 0 2 * V 2 1), Complex.I * (V 0 1 * Q 1 2 + Q 0 1 * V 1 2)],
    ![-Complex.I * Vx 1 0 + Complex.I * (V 1 2 * Q 2 0 + Q 1 2 * V 2 0), Complex.I * (V 0 1 *
      Q 1 0 + Q 0 1 * V 1 0 + V 1 2 * Q 2 1 + Q 1 2 * V 2 1), -Complex.I * Vx 1 2 + Complex.I *
      (V 1 0 * Q 0 2 + Q 1 0 * V 0 2)],
    ![Complex.I * (V 2 1 * Q 1 0 + Q 2 1 * V 1 0), Complex.I * Vx 2 1 + Complex.I * (V 2 0 *
      Q 0 1 + Q 2 0 * V 0 1), -Complex.I * (V 1 2 * Q 2 1 + Q 1 2 * V 2 1)]] := by
  rw [isOffDiag_iff] at hQ hV; ext i j; fin_cases i <;> fin_cases j <;> (
    simp only [linearizedC_apply, laxB_apply, Matrix.adCommutator_apply, Matrix.sub_apply,
      Fin.isValue, Matrix.mul_apply, Fin.sum_univ_three, yonA_apply, sigmaDiag_def,
      Matrix.of_apply]
    simp [-mul_eq_mul_right_iff, hQ, hV]; field_simp; ring)

/-- `yonLinearizedC` equals `linearizedC yonA (yonQ ...) (yonQVar ...) (yonQVar ...)`. -/
theorem yonLinearizedC_eq_linearizedC (α β : ℝ) (S : ℂ) (L : ℝ) (δS δSx : ℂ) (δL δLx : ℝ) :
    yonLinearizedC α β S L δS δSx δL =
      linearizedC yonA (yonQ α β S L) (yonQVar α δS δL) (yonQVar α δSx δLx) := by
  rw [linearizedC_yonA_eq (isOffDiag_yonQ α β S L) (isOffDiag_yonQVar α δS δL)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [yonLinearizedC_def]
  all_goals ring_nf
  all_goals repeat rw [Complex.I_sq]
  all_goals ring

/-- Entrywise `x`-derivative of `yonLinearizedC`. -/
theorem hasEntryDerivAt_yonLinearizedC {α β : ℝ} {S Sx : ℝ → ℝ → ℂ} {L Lx : ℝ → ℝ → ℝ}
    {δS δSx δSxx : ℝ → ℝ → ℂ} {δL δLx : ℝ → ℝ → ℝ} {x t : ℝ}
    (hSx : HasDerivAt (fun s ↦ S s t) (Sx x t) x) (hLx : HasDerivAt (fun s ↦ L s t) (Lx x t) x)
    (hδSx : HasDerivAt (fun s ↦ δS s t) (δSx x t) x)
    (hδSxx : HasDerivAt (fun s ↦ δSx s t) (δSxx x t) x)
    (hδLx : HasDerivAt (fun s ↦ δL s t) (δLx x t) x) :
    Matrix.HasEntryDerivAt (fun s ↦ yonLinearizedC α β (S s t) (L s t) (δS s t) (δSx s t)
      (δL s t)) (yonLinearizedCDeriv α β (S x t) (Sx x t) (L x t) (Lx x t) (δS x t) (δSx x t)
      (δSxx x t) (δL x t) (δLx x t)) x := by
  have hv := (hδSx.mul hSx.star).add (hSx.mul hδSx.star)
  have hls := (hδLx.ofReal_comp.mul hSx).add (hLx.ofReal_comp.mul hδSx)
  have hlss := (hδLx.ofReal_comp.mul hSx.star).add (hLx.ofReal_comp.mul hδSx.star)
  rw [Matrix.hasEntryDerivAt_iff]; intro i j
  simp only [yonLinearizedC_def, yonLinearizedCDeriv_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> (first
    | refine (hv.const_mul (-Complex.I * (α : ℂ))).congr_deriv ?_
    | refine ((hls.const_mul (-(α : ℂ))).add (hδSxx.const_mul Complex.I)).congr_deriv ?_
    | refine (hv.const_mul Complex.I).congr_deriv ?_
    | refine (((hlss.const_mul (-(α : ℂ) ^ 2)).add (hδSx.star.const_mul (β : ℂ))).sub
        (hδSxx.star.const_mul (Complex.I * (α : ℂ)))).congr_deriv ?_
    | refine (hv.const_mul (2 * Complex.I * (α : ℂ))).congr_deriv ?_
    | refine ((hlss.const_mul (-(α : ℂ))).sub (hδSxx.star.const_mul Complex.I)).congr_deriv ?_
    | refine (hv.const_mul (Complex.I * (α : ℂ) ^ 2)).congr_deriv ?_
    | refine (((hls.const_mul (-(α : ℂ) ^ 2)).add (hδSx.const_mul (β : ℂ))).add
        (hδSxx.const_mul (Complex.I * (α : ℂ)))).congr_deriv ?_)
  all_goals simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  all_goals ring

/-- Equivalence between `IsLinearizedYONAt` and `linearizedOp`. -/
theorem isLinearizedYONAt_iff_linearizedOp {α β : ℝ} {S Sx : ℝ → ℝ → ℂ} {L Lx : ℝ → ℝ → ℝ}
    {δS δSx δSxx δSt : ℝ → ℝ → ℂ} {δL δLx δLt : ℝ → ℝ → ℝ}
    {dCx : Matrix (Fin 3) (Fin 3) ℂ} {x t : ℝ}
    (hSx : HasDerivAt (fun s ↦ S s t) (Sx x t) x) (hLx : HasDerivAt (fun s ↦ L s t) (Lx x t) x)
    (hδSx : HasDerivAt (fun s ↦ δS s t) (δSx x t) x)
    (hδSxx : HasDerivAt (fun s ↦ δSx s t) (δSxx x t) x)
    (hδSt : HasDerivAt (fun s ↦ δS x s) (δSt x t) t)
    (hδLx : HasDerivAt (fun s ↦ δL s t) (δLx x t) x)
    (hδLt : HasDerivAt (fun s ↦ δL x s) (δLt x t) t)
    (hdCx : Matrix.HasEntryDerivAt (fun s ↦ linearizedC yonA (yonQ α β (S s t) (L s t))
      (yonQVar α (δS s t) (δL s t)) (yonQVar α (δSx s t) (δLx s t))) dCx x) :
    IsLinearizedYONAt α β S Sx L Lx δS δSx δSxx δSt δL δLx δLt x t ↔
      yonQVar α (δSt x t) (δLt x t) = linearizedOp (yonQ α β (S x t) (L x t))
        (yonC α β (S x t) (Sx x t) (L x t)) (yonQVar α (δS x t) (δL x t))
        (linearizedC yonA (yonQ α β (S x t) (L x t)) (yonQVar α (δS x t) (δL x t))
          (yonQVar α (δSx x t) (δLx x t))) dCx := by
  have hdCx_eq : dCx = yonLinearizedCDeriv α β (S x t) (Sx x t) (L x t) (Lx x t)
      (δS x t) (δSx x t) (δSxx x t) (δL x t) (δLx x t) := Matrix.ext fun i j ↦
    ((hdCx.apply i j).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [← yonLinearizedC_eq_linearizedC])).unique
      ((hasEntryDerivAt_yonLinearizedC hSx hLx hδSx hδSxx hδLx).apply i j)
  rw [hdCx_eq, ← yonLinearizedC_eq_linearizedC, isLinearizedYONAt_iff]
  simp only [hSx, hLx, hδSx, hδSxx, hδSt, hδLx, hδLt, true_and]
  let p : ℂ := Complex.I * δSt x t + δSxx x t + (Complex.I * (α : ℂ) * (Lx x t : ℂ) +
    ((α : ℂ) * (L x t : ℂ)) ^ 2 - (β : ℂ) * (L x t : ℂ) -
    4 * (α : ℂ) * (Complex.normSq (S x t) : ℂ)) * δS x t + Complex.I * (α : ℂ) * S x t *
    (δLx x t : ℂ) + (2 * (α : ℂ) ^ 2 * (L x t : ℂ) - (β : ℂ)) * S x t * (δL x t : ℂ) -
    2 * (α : ℂ) * S x t ^ 2 * star (δS x t)
  let q : ℂ := (δLt x t : ℂ) - 2 * (Sx x t * star (δS x t) + S x t * star (δSx x t) +
    star (Sx x t) * δS x t + star (S x t) * δSx x t)
  have hD : yonQVar α (δSt x t) (δLt x t) - linearizedOp (yonQ α β (S x t) (L x t))
      (yonC α β (S x t) (Sx x t) (L x t)) (yonQVar α (δS x t) (δL x t))
      (yonLinearizedC α β (S x t) (L x t) (δS x t) (δSx x t) (δL x t))
      (yonLinearizedCDeriv α β (S x t) (Sx x t) (L x t) (Lx x t)
        (δS x t) (δSx x t) (δSxx x t) (δL x t) (δLx x t)) =
      Matrix.of ![![0, -Complex.I * p, Complex.I * q], ![Complex.I * (α : ℂ) * star p, 0,
        Complex.I * star p], ![Complex.I * (α : ℂ) ^ 2 * q, -Complex.I * (α : ℂ) * p, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> (
      dsimp [p, q]
      simp [linearizedOp_apply, Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_three,
        yonLinearizedC_def, yonLinearizedCDeriv_def, Matrix.vecMul, dotProduct,
        ← Complex.mul_conj, map_add, map_sub, map_mul, map_pow, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      ring_nf; repeat rw [Complex.I_sq]; ring)
  have hiff := offDiag_mat_eq_zero_iff (α := α) hD
  refine ⟨fun ⟨hp, hq⟩ ↦ sub_eq_zero.mp (Matrix.ext fun i j ↦ hiff.mp ⟨hp, sub_eq_zero.mpr hq⟩
    i j), fun h ↦ ?_⟩
  have ⟨hp, hq⟩ := hiff.mpr fun i j ↦ sub_eq_zero.mpr (congrFun (congrFun h i) j)
  exact ⟨hp, sub_eq_zero.mp hq⟩

end Papers.arxiv_2109_04296
