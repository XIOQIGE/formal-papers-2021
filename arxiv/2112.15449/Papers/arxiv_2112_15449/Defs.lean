module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Certain
   properties of the class of univalent functions with real coefficients", arXiv:2112.15449,
   https://arxiv.org/abs/2112.15449. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Definitions, Function Classes, and Equivalence Criteria for $\mathcal{U}^+(\lambda)$

This module defines the normalized analytic function classes $\mathcal{U}(\lambda)$,
$\mathcal{S}^+$, and $\mathcal{U}^+(\lambda)$ from Section 1 of Obradović–Tuneski
(`arXiv:2112.15449`), reusing `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`,
`Complex.IsAksentievClassU`, and `Complex.taylorCoeffZero` from `PaperLib`. It establishes the
coefficient characterization of $\mathcal{U}^+(\lambda)$ (Lemma 1) and the equivalence
$\mathcal{S}^+ = \mathcal{U}^+$ (`main.tex:197`), together with the extremal family
`extremalFun` (`\eqref{e5}`) and the open coefficient conjecture (`main.tex:410–414`).

## Main declarations

- `Papers.arxiv_2112_15449.invQuotFun`, `invQuotCoeff`, `HasNonnegInvQuotCoeffs`:
  the holomorphic quotient $z/f(z) = (\mathrm{dslope}\;f\;0\;z)^{-1}$ and nonnegativity of its
  Taylor coefficients $b_n \ge 0$ (`\eqref{e3}`).
- `Papers.arxiv_2112_15449.IsSchlichtPlus`, `IsClassULambda`, `IsClassUPlus`:
  the classes $\mathcal{S}^+$, $\mathcal{U}(\lambda)$, and $\mathcal{U}^+(\lambda)$.
- `Papers.arxiv_2112_15449.lemma_one_iff`,
  `Papers.arxiv_2112_15449.isSchlichtPlus_iff_isClassUPlus_one`:
  the characterization $f \in \mathcal{U}^+(\lambda) \iff \sum_{n=2}^\infty (n-1)b_n \le
  \lambda$ and the identity $\mathcal{S}^+ = \mathcal{U}^+$.
- `Papers.arxiv_2112_15449.extremalFun`,
  `Papers.arxiv_2112_15449.UPlusCoeffConjecture`:
  the extremal function (`\eqref{e5}`) and the coefficient conjecture (`main.tex:410–414`).

## Source correspondence

In `main.tex` (`arXiv:2112.15449`):
- Section 1 (`\eqref{e1}`–`\eqref{e3}`): `invQuotFun`, `invQuotCoeff`, `HasNonnegInvQuotCoeffs`,
  `IsSchlichtPlus`, `IsClassULambda`, `IsClassUPlus`, `isSchlichtPlus_iff_isClassUPlus_one`.
- `\label{lem-1}` (`main.tex:205–207`): `lemma_one_iff`.
- `\eqref{e5}` (`main.tex:259`): `extremalFun`.
- Conjecture (`main.tex:410–414`): `UPlusCoeffConjecture`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

open Filter Metric Set Topology Complex PaperLib.Complex
open scoped BigOperators

namespace Papers.arxiv_2112_15449

/-! ### Inverse quotient $z/f(z)$ and nonnegative coefficient classes -/

section CoreDefs

/-- The holomorphic inverse difference-quotient map $z \mapsto (\mathrm{dslope}\; f\; 0\; z)^{-1}$,
which agrees with $z / f(z)$ on punctured `Metric.ball (0 : ℂ) 1` and equals `1` at `0` whenever
`Complex.IsNormalizedAnalytic f`. -/
noncomputable def invQuotFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (dslope f 0 z)⁻¹

/-- Definitional formula for `invQuotFun`. -/
theorem invQuotFun_def (f : ℂ → ℂ) :
    invQuotFun f = fun z : ℂ ↦ (dslope f 0 z)⁻¹ := by
  ext z; rw [invQuotFun]

/-- Pointwise evaluation formula for `invQuotFun`. -/
@[simp, grind =]
theorem invQuotFun_apply (f : ℂ → ℂ) (z : ℂ) :
    invQuotFun f z = (dslope f 0 z)⁻¹ := by
  rw [invQuotFun]

/-- At `0`, `invQuotFun f 0 = 1` for every `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem invQuotFun_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invQuotFun f 0 = 1 := by
  rw [invQuotFun_apply, hf.dslope_zero, inv_one]

/-- On the punctured unit disc `z ≠ 0`, `invQuotFun f z = z / f z` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem invQuotFun_eq_div {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ≠ 0) :
    invQuotFun f z = z / f z := by
  rw [invQuotFun_apply, hf.dslope_eq_div hz, inv_div]

/-- The `n`-th real Taylor coefficient `b_n` of `z / f(z) = 1 + b₁ z + b₂ z² + ⋯`. -/
noncomputable def invQuotCoeff (f : ℂ → ℂ) (n : ℕ) : ℝ :=
  (taylorCoeffZero (invQuotFun f) n).re

/-- Definitional formula for `invQuotCoeff`. -/
theorem invQuotCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    invQuotCoeff f n = (taylorCoeffZero (invQuotFun f) n).re := by
  rw [invQuotCoeff]

/-- For `f ∈ Complex.IsNormalizedAnalytic`, `invQuotFun f` is differentiable on `Metric.ball 0 1`
whenever `dslope f 0` is nonvanishing there. -/
theorem differentiableOn_invQuotFun {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    DifferentiableOn ℂ (invQuotFun f) (Metric.ball 0 1) := by
  rw [invQuotFun_def]
  exact hf.differentiableOn_dslope.inv hne

/-- The zeroth inverse-quotient coefficient satisfies `invQuotCoeff f 0 = 1` for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem invQuotCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invQuotCoeff f 0 = 1 := by
  rw [invQuotCoeff_def, taylorCoeffZero_zero, invQuotFun_zero hf, one_re]

/-- Condition `\eqref{e3}`: `f ∈ Complex.IsNormalizedAnalytic`, `z / f(z)` is holomorphic on the
unit disc (`dslope f 0 z ≠ 0`), and all Taylor coefficients `b_n` (`n ≥ 1`) of `invQuotFun f` are
real and nonnegative. -/
def HasNonnegInvQuotCoeffs (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ n : ℕ, 1 ≤ n →
      (taylorCoeffZero (invQuotFun f) n).im = 0 ∧
        0 ≤ (taylorCoeffZero (invQuotFun f) n).re

/-- Definitional formula for `HasNonnegInvQuotCoeffs`. -/
theorem hasNonnegInvQuotCoeffs_def {f : ℂ → ℂ} :
    HasNonnegInvQuotCoeffs f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          (taylorCoeffZero (invQuotFun f) n).im = 0 ∧
            0 ≤ (taylorCoeffZero (invQuotFun f) n).re := by
  rw [HasNonnegInvQuotCoeffs]

/-- Definitional characterization of `HasNonnegInvQuotCoeffs`. -/
@[simp, grind =]
theorem hasNonnegInvQuotCoeffs_iff {f : ℂ → ℂ} :
    HasNonnegInvQuotCoeffs f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          (taylorCoeffZero (invQuotFun f) n).im = 0 ∧
            0 ≤ (taylorCoeffZero (invQuotFun f) n).re := by
  rw [HasNonnegInvQuotCoeffs]

/-- `HasNonnegInvQuotCoeffs` implies `IsNormalizedAnalytic`. -/
theorem HasNonnegInvQuotCoeffs.isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) : IsNormalizedAnalytic f :=
  (hasNonnegInvQuotCoeffs_iff.mp hf).1

/-- `HasNonnegInvQuotCoeffs` implies `dslope f 0 z ≠ 0` on `Metric.ball 0 1`. -/
theorem HasNonnegInvQuotCoeffs.dslope_ne_zero {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 :=
  (hasNonnegInvQuotCoeffs_iff.mp hf).2.1 z hz

/-- `HasNonnegInvQuotCoeffs` implies `invQuotFun f` is differentiable on `Metric.ball 0 1`. -/
theorem HasNonnegInvQuotCoeffs.differentiableOn_invQuotFun {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    DifferentiableOn ℂ (invQuotFun f) (Metric.ball 0 1) :=
  Papers.arxiv_2112_15449.differentiableOn_invQuotFun hf.isNormalizedAnalytic
    fun _ hz ↦ hf.dslope_ne_zero hz

/-- For `HasNonnegInvQuotCoeffs f`, every Taylor coefficient of `invQuotFun f` has imaginary part
zero. -/
theorem HasNonnegInvQuotCoeffs.taylorCoeffZero_invQuotFun_im {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) (n : ℕ) :
    (taylorCoeffZero (invQuotFun f) n).im = 0 := by
  rcases n with _ | n
  · rw [taylorCoeffZero_zero, invQuotFun_zero hf.isNormalizedAnalytic, one_im]
  · exact ((hasNonnegInvQuotCoeffs_iff.mp hf).2.2 (n + 1) (Nat.succ_pos n)).1

/-- For `HasNonnegInvQuotCoeffs f`, `0 ≤ invQuotCoeff f n` for every `n : ℕ`. -/
theorem HasNonnegInvQuotCoeffs.invQuotCoeff_nonneg {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) (n : ℕ) :
    0 ≤ invQuotCoeff f n := by
  rw [invQuotCoeff_def]
  rcases n with _ | n
  · rw [taylorCoeffZero_zero, invQuotFun_zero hf.isNormalizedAnalytic, one_re]; exact zero_le_one
  · exact ((hasNonnegInvQuotCoeffs_iff.mp hf).2.2 (n + 1) (Nat.succ_pos n)).2

/-- For `HasNonnegInvQuotCoeffs f`, `taylorCoeffZero (invQuotFun f) n = (invQuotCoeff f n : ℂ)`. -/
theorem HasNonnegInvQuotCoeffs.taylorCoeffZero_invQuotFun_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) (n : ℕ) :
    taylorCoeffZero (invQuotFun f) n = (invQuotCoeff f n : ℂ) := by
  apply Complex.ext
  · rw [invQuotCoeff_def, ofReal_re]
  · rw [hf.taylorCoeffZero_invQuotFun_im n, ofReal_im]

/-- Convergent power series expansion of `invQuotFun f` on `Metric.ball 0 1`. -/
theorem HasNonnegInvQuotCoeffs.hasSum_invQuotFun {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (invQuotCoeff f n : ℂ) * z ^ n) (invQuotFun f z) := by
  refine (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn_invQuotFun hz).congr_fun ?_
  intro n
  rw [hf.taylorCoeffZero_invQuotFun_eq n]

/-- For real `r ∈ (-1, 1)`, `invQuotFun f r` is real. -/
theorem HasNonnegInvQuotCoeffs.invQuotFun_im_eq_zero_of_real {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) {r : ℝ} (hr : |r| < 1) :
    (invQuotFun f (r : ℂ)).im = 0 := by
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact hr
  have hsum := Complex.imCLM.hasSum (hf.hasSum_invQuotFun hz)
  have h0 :
      (fun n : ℕ ↦ Complex.imCLM ((invQuotCoeff f n : ℂ) * (r : ℂ) ^ n)) = fun _ ↦ 0 := by
    ext n; simp [← ofReal_pow, ← ofReal_mul]
  rw [h0] at hsum
  have huniq := (hasSum_zero.unique hsum).symm
  rwa [Complex.imCLM_apply] at huniq

/-- Congruence of `HasNonnegInvQuotCoeffs` on `Metric.ball 0 1`. -/
theorem HasNonnegInvQuotCoeffs.congr {f₁ f₂ : ℂ → ℂ} (hf : HasNonnegInvQuotCoeffs f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : HasNonnegInvQuotCoeffs f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdslope : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]
  have hq : invQuotFun f₁ =ᶠ[𝓝 (0 : ℂ)] invQuotFun f₂ :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦ by
      simp [invQuotFun_apply, hdslope hz]
  refine hasNonnegInvQuotCoeffs_iff.mpr
    ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ hdslope hz ▸ hf.dslope_ne_zero hz, fun n hn ↦ ?_⟩
  have hc : taylorCoeffZero (invQuotFun f₁) n = taylorCoeffZero (invQuotFun f₂) n := by
    simp only [taylorCoeffZero_def, hq.iteratedDeriv_eq n]
  rw [← hc]
  exact (hasNonnegInvQuotCoeffs_iff.mp hf).2.2 n hn

/-- Equivalence between `HasNonnegInvQuotCoeffs f` and admitting a convergent power series
`z / f z = 1 + ∑ b_n z^n` with `b_n ≥ 0` on `Metric.ball 0 1`. -/
theorem hasNonnegInvQuotCoeffs_iff_exists_hasSum {f : ℂ → ℂ} :
    HasNonnegInvQuotCoeffs f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∃ b : ℕ → ℝ, b 0 = 1 ∧ (∀ n, 0 ≤ b n) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            HasSum (fun n : ℕ ↦ (b n : ℂ) * z ^ n) (invQuotFun f z) := by
  constructor
  · intro hf
    exact ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.dslope_ne_zero hz, invQuotCoeff f,
      invQuotCoeff_zero hf.isNormalizedAnalytic, hf.invQuotCoeff_nonneg,
      fun _ hz ↦ hf.hasSum_invQuotFun hz⟩
  · rintro ⟨hfA, hne, b, -, hb_nonneg, hsum⟩
    refine hasNonnegInvQuotCoeffs_iff.mpr ⟨hfA, hne, fun n _ ↦ ?_⟩
    have hc : taylorCoeffZero (invQuotFun f) n = (b n : ℂ) :=
      taylorCoeffZero_eq_of_hasSum_on_ball hsum n
    rw [hc]
    exact ⟨ofReal_im _, by simpa using hb_nonneg n⟩

/-- The subclass $\mathcal{S}^+$ of univalent functions `Complex.IsSchlicht f` satisfying
`\eqref{e3}` (`HasNonnegInvQuotCoeffs f`). -/
def IsSchlichtPlus (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧ HasNonnegInvQuotCoeffs f

/-- Definitional formula for `IsSchlichtPlus`. -/
theorem isSchlichtPlus_def {f : ℂ → ℂ} :
    IsSchlichtPlus f ↔ IsSchlicht f ∧ HasNonnegInvQuotCoeffs f := by
  rw [IsSchlichtPlus]

/-- Definitional characterization of `IsSchlichtPlus`. -/
@[simp, grind =]
theorem isSchlichtPlus_iff {f : ℂ → ℂ} :
    IsSchlichtPlus f ↔ IsSchlicht f ∧ HasNonnegInvQuotCoeffs f := by
  rw [IsSchlichtPlus]

/-- `IsSchlichtPlus` implies `Complex.IsSchlicht`. -/
theorem IsSchlichtPlus.isSchlicht {f : ℂ → ℂ} (hf : IsSchlichtPlus f) : IsSchlicht f :=
  (isSchlichtPlus_iff.mp hf).1

/-- `IsSchlichtPlus` implies `HasNonnegInvQuotCoeffs`. -/
theorem IsSchlichtPlus.hasNonnegInvQuotCoeffs {f : ℂ → ℂ} (hf : IsSchlichtPlus f) :
    HasNonnegInvQuotCoeffs f :=
  (isSchlichtPlus_iff.mp hf).2

/-- The class $\mathcal{U}(\lambda)$ (`\eqref{e2}`): normalized analytic functions with nonvanishing
`dslope f 0` satisfying `‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam` on `Metric.ball 0 1`. -/
def IsClassULambda (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam

/-- Definitional formula for `IsClassULambda`. -/
theorem isClassULambda_def {lam : ℝ} {f : ℂ → ℂ} :
    IsClassULambda lam f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam := by
  rw [IsClassULambda]

/-- Definitional characterization of `IsClassULambda`. -/
@[simp, grind =]
theorem isClassULambda_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsClassULambda lam f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam := by
  rw [IsClassULambda]

/-- At `λ = 1`, `IsClassULambda 1 f` coincides with `Complex.IsAksentievClassU f`. -/
theorem isClassULambda_one_iff {f : ℂ → ℂ} :
    IsClassULambda 1 f ↔ IsAksentievClassU f := by
  rw [isClassULambda_iff, isAksentievClassU_iff]

/-- Monotonicity of `IsClassULambda` in `lam`. -/
theorem IsClassULambda.mono {lam₁ lam₂ : ℝ} {f : ℂ → ℂ} (hf : IsClassULambda lam₁ f)
    (hlam : lam₁ ≤ lam₂) : IsClassULambda lam₂ f := by
  rw [isClassULambda_iff] at hf ⊢
  exact ⟨hf.1, hf.2.1, fun z hz ↦ (hf.2.2 z hz).trans_le hlam⟩

/-- Every `f ∈ IsClassULambda lam` with `lam ≤ 1` belongs to `Complex.IsAksentievClassU`. -/
theorem IsClassULambda.isAksentievClassU {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassULambda lam f)
    (hlam : lam ≤ 1) : IsAksentievClassU f :=
  isClassULambda_one_iff.mp (hf.mono hlam)

/-- Every `f ∈ IsClassULambda lam` with `lam ≤ 1` is univalent (`Complex.IsSchlicht`). -/
theorem IsClassULambda.isSchlicht {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassULambda lam f)
    (hlam : lam ≤ 1) : IsSchlicht f :=
  (hf.isAksentievClassU hlam).isSchlicht

/-- Punctured-disc characterization of `IsClassULambda lam` (`\eqref{e2}`). -/
theorem isClassULambda_iff_punctured {lam : ℝ} {f : ℂ → ℂ} (hlam : 0 < lam) :
    IsClassULambda lam f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          f z ≠ 0 ∧ ‖(z / f z) ^ 2 * deriv f z - 1‖ < lam := by
  rw [isClassULambda_iff]
  refine ⟨fun hf ↦ ⟨hf.1, fun z hz hz0 ↦ ?_⟩, fun ⟨hfA, hpunc⟩ ↦ ⟨hfA, ?_, ?_⟩⟩
  · have hd := hf.2.1 z hz
    rw [hf.1.dslope_eq_div hz0, div_eq_mul_inv] at hd
    have hfz : f z ≠ 0 := left_ne_zero_of_mul hd
    refine ⟨hfz, ?_⟩
    have hbound := hf.2.2 z hz
    rw [hf.1.dslope_eq_div hz0] at hbound
    convert hbound using 2
    field_simp [hz0, hfz]
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
    · rw [hfA.dslope_eq_div hz0]; exact div_ne_zero (hpunc z hz hz0).1 hz0
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.deriv_zero, hfA.dslope_zero]; simpa using hlam
    · obtain ⟨hfz, hlt⟩ := hpunc z hz hz0
      rw [hfA.dslope_eq_div hz0]
      convert hlt using 2
      field_simp [hz0, hfz]

/-- The class $\mathcal{U}^+(\lambda)$ of functions satisfying both `\eqref{e2}` and
`\eqref{e3}`. -/
def IsClassUPlus (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsClassULambda lam f ∧ HasNonnegInvQuotCoeffs f

/-- Definitional formula for `IsClassUPlus`. -/
theorem isClassUPlus_def {lam : ℝ} {f : ℂ → ℂ} :
    IsClassUPlus lam f ↔ IsClassULambda lam f ∧ HasNonnegInvQuotCoeffs f := by
  rw [IsClassUPlus]

/-- Definitional characterization of `IsClassUPlus`. -/
@[simp, grind =]
theorem isClassUPlus_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsClassUPlus lam f ↔ IsClassULambda lam f ∧ HasNonnegInvQuotCoeffs f := by
  rw [IsClassUPlus]

/-- `IsClassUPlus` implies `IsClassULambda`. -/
theorem IsClassUPlus.isClassULambda {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    IsClassULambda lam f :=
  (isClassUPlus_iff.mp hf).1

/-- `IsClassUPlus` implies `HasNonnegInvQuotCoeffs`. -/
theorem IsClassUPlus.hasNonnegInvQuotCoeffs {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    HasNonnegInvQuotCoeffs f :=
  (isClassUPlus_iff.mp hf).2

/-- Monotonicity of `IsClassUPlus` in `lam`. -/
theorem IsClassUPlus.mono {lam₁ lam₂ : ℝ} {f : ℂ → ℂ} (hf : IsClassUPlus lam₁ f)
    (hlam : lam₁ ≤ lam₂) : IsClassUPlus lam₂ f :=
  isClassUPlus_iff.mpr ⟨hf.isClassULambda.mono hlam, hf.hasNonnegInvQuotCoeffs⟩

/-- Every `f ∈ IsClassUPlus lam` with `lam ≤ 1` belongs to `IsSchlichtPlus`. -/
theorem IsClassUPlus.isSchlichtPlus {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassUPlus lam f)
    (hlam : lam ≤ 1) : IsSchlichtPlus f :=
  isSchlichtPlus_iff.mpr ⟨hf.isClassULambda.isSchlicht hlam, hf.hasNonnegInvQuotCoeffs⟩

/-- Every `f ∈ IsClassUPlus lam` with `lam ≤ 1` is schlicht (`Complex.IsSchlicht`). -/
theorem IsClassUPlus.isSchlicht {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassUPlus lam f)
    (hlam : lam ≤ 1) : IsSchlicht f :=
  hf.isClassULambda.isSchlicht hlam

/-- Congruence of `IsClassUPlus` on `Metric.ball 0 1`. -/
theorem IsClassUPlus.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsClassUPlus lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsClassUPlus lam f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdslope : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]
  have hf1 := isClassULambda_iff.mp hf.isClassULambda
  refine isClassUPlus_iff.mpr ⟨isClassULambda_iff.mpr
    ⟨hf1.1.congr heq, fun z hz ↦ hdslope hz ▸ hf1.2.1 z hz, fun z hz ↦ ?_⟩,
    hf.hasNonnegInvQuotCoeffs.congr heq⟩
  rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, ← hdslope hz]
  exact hf1.2.2 z hz

/-- Extremal family $f_\lambda(z) = \frac{z}{1 + (1+\lambda)z + \lambda z^2}$ (`\eqref{e5}`). -/
noncomputable def extremalFun (lam : ℝ) (z : ℂ) : ℂ :=
  z / (1 + (1 + (lam : ℂ)) * z + (lam : ℂ) * z ^ 2)

/-- Definitional formula for `extremalFun`. -/
theorem extremalFun_def (lam : ℝ) :
    extremalFun lam = fun z : ℂ ↦ z / (1 + (1 + (lam : ℂ)) * z + (lam : ℂ) * z ^ 2) := by
  ext z; rw [extremalFun]

/-- Pointwise evaluation formula for `extremalFun`. -/
@[simp, grind =]
theorem extremalFun_apply (lam : ℝ) (z : ℂ) :
    extremalFun lam z = z / (1 + (1 + (lam : ℂ)) * z + (lam : ℂ) * z ^ 2) := by
  rw [extremalFun]

/-- Coefficient conjecture (`main.tex:410–414`, with the corrected geometric sum
$\sum_{k=0}^{n-1} \lambda^k = (1-\lambda^n)/(1-\lambda)$): for every $0 < \lambda \le 1$,
$f \in \mathcal{U}^+(\lambda)$, and $n \ge 2$, $|a_n| \le \sum_{k=0}^{n-1} \lambda^k$. -/
def UPlusCoeffConjecture : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ f : ℂ → ℂ, IsClassUPlus lam f →
    ∀ n : ℕ, 2 ≤ n → ‖taylorCoeffZero f n‖ ≤ ∑ k ∈ Finset.range n, lam ^ k

/-- Definitional characterization of `UPlusCoeffConjecture`. -/
@[simp, grind =]
theorem uPlusCoeffConjecture_iff :
    UPlusCoeffConjecture ↔
      ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ f : ℂ → ℂ, IsClassUPlus lam f →
        ∀ n : ℕ, 2 ≤ n → ‖taylorCoeffZero f n‖ ≤ ∑ k ∈ Finset.range n, lam ^ k := by
  rw [UPlusCoeffConjecture]

end CoreDefs

/-! ### Derivative identity, Lemma 1, and $\mathcal{S}^+ = \mathcal{U}^+$ -/

section LemmaOneAndEquivalence

/-- Differential identity on `Metric.ball 0 1`:
`deriv f z / (dslope f 0 z) ^ 2 = invQuotFun f z - z * deriv (invQuotFun f) z`. -/
theorem invQuot_deriv_identity {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z / (dslope f 0 z) ^ 2 = invQuotFun f z - z * deriv (invQuotFun f) z := by
  have hp_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hp_d := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hpz : dslope f 0 z ≠ 0 := hne z hz
  have hf_d : HasDerivAt f (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
    ((hasDerivAt_id' z).fun_mul hp_d).congr_of_eventuallyEq (Eventually.of_forall hf.eq_mul_dslope)
  have hq_d : HasDerivAt (invQuotFun f) (-deriv (dslope f 0) z / dslope f 0 z ^ 2) z := by
    simpa only [invQuotFun_def] using (hp_d.fun_inv hpz).congr_deriv (by ring)
  rw [hf_d.deriv, hq_d.deriv, invQuotFun_apply, one_mul]
  field_simp [hpz]
  ring

private lemma hasSum_invQuot_deriv_identity {f : ℂ → ℂ} (hf : HasNonnegInvQuotCoeffs f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ -(((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 2) : ℂ)) * z ^ (n + 2))
      (deriv f z / (dslope f 0 z) ^ 2 - 1) := by
  let q := invQuotFun f
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hf.differentiableOn_invQuotFun
  have hsum_q : HasSum (fun n : ℕ ↦ (invQuotCoeff f n : ℂ) * z ^ n) (q z) :=
    hf.hasSum_invQuotFun hz
  have hsum_q' :
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 1) : ℂ) * z ^ n)
        (deriv q z) :=
    (hasSum_taylorCoeffZero_mul_pow (hq_diff.deriv isOpen_ball) hz).congr_fun fun n ↦ by
      rw [← hf.taylorCoeffZero_invQuotFun_eq (n + 1), taylorCoeffZero_def, taylorCoeffZero_def,
        ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
      field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      dsimp only [q]; ring
  have hsum_zq' :
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 1) : ℂ) * z ^ (n + 1))
        (z * deriv q z) :=
    (hsum_q'.mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
  have hsum_q1 :
      HasSum (fun n : ℕ ↦ (invQuotCoeff f (n + 1) : ℂ) * z ^ (n + 1)) (q z - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum_q
    simpa [invQuotCoeff_zero hf.isNormalizedAnalytic, add_comm] using h
  have hsum_sub1 :
      HasSum (fun n : ℕ ↦
          (invQuotCoeff f (n + 1) : ℂ) * z ^ (n + 1) -
            ((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 1) : ℂ) * z ^ (n + 1))
        ((q z - 1) - z * deriv q z) := hsum_q1.sub hsum_zq'
  have hsum_shift := (hasSum_nat_add_iff' 1).mpr hsum_sub1
  simp only [Nat.cast_one, one_mul, sub_self, Finset.sum_range_one, zero_add, sub_zero]
    at hsum_shift
  have heq_id : q z - 1 - z * deriv q z = deriv f z / (dslope f 0 z) ^ 2 - 1 := by
    rw [invQuot_deriv_identity hf.isNormalizedAnalytic (fun _ hw ↦ hf.dslope_ne_zero hw) hz]
    ring
  rw [heq_id] at hsum_shift
  refine hsum_shift.congr_fun fun n ↦ ?_
  push_cast
  ring

/-- **Lemma 1:** For `0 < lam` and `f` satisfying `\eqref{e3}`
(`HasNonnegInvQuotCoeffs f`), `f ∈ \mathcal{U}^+(\lambda)` if and only if
$\sum_{n=2}^\infty (n - 1) b_n \le \lambda$ (including summability). -/
theorem lemma_one_iff {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ} (hf : HasNonnegInvQuotCoeffs f) :
    IsClassUPlus lam f ↔
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) ∧
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) ≤ lam := by
  constructor
  · intro hfU
    have hfin : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) ≤ lam := by
      intro N
      have hr_bound : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2) ≤ lam := by
        intro r hr
        have hrz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
        have hsum_c := hasSum_invQuot_deriv_identity hf hrz
        have hsum_neg := hsum_c.neg
        have hsum_re : HasSum
            (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2))
            (-(deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2 - 1)).re := by
          have hs := Complex.reCLM.hasSum hsum_neg
          refine hs.congr_fun fun n ↦ ?_
          have heq : -(-(((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 2) : ℂ)) *
              (r : ℂ) ^ (n + 2)) =
              (((((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2) : ℝ) : ℂ)) := by
            push_cast; ring
          rw [Complex.reCLM_apply, heq, Complex.ofReal_re]
        have hre_le :
            (-(deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2 - 1)).re ≤ lam := by
          have hnorm := (isClassULambda_iff.mp hfU.isClassULambda).2.2 (r : ℂ) hrz
          have h1 : (-(deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2 - 1)).re ≤
              ‖-(deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2 - 1)‖ := Complex.re_le_norm _
          rw [norm_neg] at h1
          exact h1.trans hnorm.le
        have hpart : ∑ n ∈ Finset.range N,
              ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2) ≤
            (-(deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2 - 1)).re :=
          (hsum_re.summable.sum_le_tsum (Finset.range N) (fun n _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.invQuotCoeff_nonneg _))
              (pow_nonneg hr.1.le _))).trans_eq hsum_re.tsum_eq
        exact hpart.trans hre_le
      have htend : Tendsto
          (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
            ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2))
          (𝓝[<] (1 : ℝ))
          (𝓝 (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2))) := by
        have hc : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
            ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2)) := by
          fun_prop
        simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hr_bound r hr
    have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) :=
      summable_of_sum_range_le
        (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hf.invQuotCoeff_nonneg _)) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hfin⟩
  · rintro ⟨hs, htsum⟩
    refine isClassUPlus_iff.mpr
      ⟨isClassULambda_iff.mpr ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.dslope_ne_zero hz,
        fun z hz ↦ ?_⟩, hf⟩
    have hsum_c := hasSum_invQuot_deriv_identity hf hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hs_z : Summable
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * ‖z‖ ^ (n + 2)) :=
      hs.of_nonneg_of_le
        (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.invQuotCoeff_nonneg _))
          (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right
          (mul_nonneg (Nat.cast_nonneg _) (hf.invQuotCoeff_nonneg _))
          (pow_le_one₀ (norm_nonneg z) hz_lt.le))
    have hnorm_le : ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ ≤
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * ‖z‖ ^ (n + 2) := by
      have h1 : ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ ≤
          ∑' n : ℕ, ‖-(((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 2) : ℂ)) * z ^ (n + 2)‖ := by
        rw [← hsum_c.tsum_eq]
        exact norm_tsum_le_tsum_norm hsum_c.summable.norm
      refine h1.trans_eq ?_
      congr 1 with n
      rw [norm_mul, norm_neg, norm_mul, _root_.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (hf.invQuotCoeff_nonneg _), norm_pow]
    by_cases hall : ∀ n : ℕ, invQuotCoeff f (n + 2) = 0
    · have hzero :
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * ‖z‖ ^ (n + 2)) = 0 := by
        simp [hall]
      exact (hnorm_le.trans_eq hzero).trans_lt hlam
    · push Not at hall
      obtain ⟨n₀, hn₀⟩ := hall
      have hb_pos : 0 < invQuotCoeff f (n₀ + 2) :=
        lt_of_le_of_ne (hf.invQuotCoeff_nonneg _) (Ne.symm hn₀)
      have hstrict : ((n₀ + 1 : ℕ) : ℝ) * invQuotCoeff f (n₀ + 2) * ‖z‖ ^ (n₀ + 2) <
          ((n₀ + 1 : ℕ) : ℝ) * invQuotCoeff f (n₀ + 2) := by
        have hpow_lt : ‖z‖ ^ (n₀ + 2) < 1 :=
          pow_lt_one₀ (norm_nonneg z) hz_lt (Nat.succ_ne_zero _)
        exact mul_lt_of_lt_one_right (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hb_pos) hpow_lt
      have htsum_lt : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * ‖z‖ ^ (n + 2)) <
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) :=
        hs_z.tsum_lt_tsum (fun n ↦ mul_le_of_le_one_right
          (mul_nonneg (Nat.cast_nonneg _) (hf.invQuotCoeff_nonneg _))
          (pow_le_one₀ (norm_nonneg z) hz_lt.le)) hstrict hs
      exact hnorm_le.trans_lt (htsum_lt.trans_le htsum)

/-- Equivalence `main.tex:197`:
$f \in \mathcal{S}^+ \iff f \in \mathcal{U}^+ = \mathcal{U}^+(1)$. -/
theorem isSchlichtPlus_iff_isClassUPlus_one {f : ℂ → ℂ} :
    IsSchlichtPlus f ↔ IsClassUPlus 1 f := by
  constructor
  · intro hf
    have hfS := hf.isSchlicht
    have hfP := hf.hasNonnegInvQuotCoeffs
    have hne_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦
      TauCeti.deriv_ne_zero_of_injOn hfS.differentiableOn isOpen_ball hfS.injOn hz
    have hre_pos : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 →
        0 < (deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2).re := by
      intro r hr
      let g : ℝ → ℝ := fun t ↦ (deriv f (t : ℂ) / (dslope f 0 (t : ℂ)) ^ 2).re
      have hg_cont : ContinuousOn g (Set.Icc 0 r) := by
        have hc : ContinuousOn (fun z : ℂ ↦ deriv f z / (dslope f 0 z) ^ 2) (Metric.ball 0 1) := by
          refine ((hfS.differentiableOn.deriv isOpen_ball).continuousOn).div ?_ fun z hz ↦
            pow_ne_zero 2 (hfP.dslope_ne_zero hz)
          exact (hfS.isNormalizedAnalytic.differentiableOn_dslope.continuousOn).pow 2
        have hsub : MapsTo (fun t : ℝ ↦ (t : ℂ)) (Set.Icc 0 r) (Metric.ball 0 1) := fun t ht ↦ by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1]
          exact ht.2.trans_lt hr.2
        exact continuous_re.continuousOn.comp (hc.comp continuous_ofReal.continuousOn hsub)
          (mapsTo_univ _ _)
      have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) r, g t ≠ 0 := fun t ht hgt ↦ by
        have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1]
          exact ht.2.trans_lt hr.2
        have him0 : (deriv f (t : ℂ) / (dslope f 0 (t : ℂ)) ^ 2).im = 0 := by
          have hsum := Complex.imCLM.hasSum (hasSum_invQuot_deriv_identity hfP ht_ball)
          have h0 : (fun n : ℕ ↦ Complex.imCLM
              (-(((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 2) : ℂ)) * (t : ℂ) ^ (n + 2))) =
              fun _ ↦ 0 := by
            ext n; simp [← ofReal_pow]
          rw [h0] at hsum
          have hdiff0 : (deriv f (t : ℂ) / (dslope f 0 (t : ℂ)) ^ 2 - 1).im = 0 := by
            have huniq := (hasSum_zero.unique hsum).symm
            rwa [Complex.imCLM_apply] at huniq
          simpa using hdiff0
        have hval0 : deriv f (t : ℂ) / (dslope f 0 (t : ℂ)) ^ 2 = 0 :=
          Complex.ext hgt him0
        exact div_ne_zero (hne_deriv _ ht_ball) (pow_ne_zero 2 (hfP.dslope_ne_zero ht_ball)) hval0
      have hg0 : g 0 = 1 := by
        simp [g, hfS.deriv_zero]
      by_contra hle
      push Not at hle
      have hlt0 : g r < 0 := lt_of_le_of_ne hle (hg_ne r (right_mem_Icc.mpr hr.1))
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g r) (g 0) := ⟨hlt0.le, hg0 ▸ zero_le_one⟩
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hr.1 hg_cont h0_mem
      exact hg_ne t ht hgt
    have hfin : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) ≤ 1 := by
      intro N
      have hr_bound : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2) ≤ 1 := by
        intro r hr
        have hrz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
        have hsum_re : HasSum
            (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2))
            (1 - (deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2).re) := by
          have hs := Complex.reCLM.hasSum (hasSum_invQuot_deriv_identity hfP hrz).neg
          have hs' : HasSum
              (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2))
              (Complex.reCLM (-(deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2 - 1))) := by
            refine hs.congr_fun fun n ↦ ?_
            have heq : -(-(((n + 1 : ℕ) : ℂ) * (invQuotCoeff f (n + 2) : ℂ)) *
                (r : ℂ) ^ (n + 2)) =
                (((((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2) : ℝ) : ℂ)) := by
              push_cast; ring
            rw [Complex.reCLM_apply, heq, Complex.ofReal_re]
          refine hs'.trans_eq ?_
          simp only [Complex.reCLM_apply, neg_sub, sub_re, one_re]
        have hpart : ∑ n ∈ Finset.range N,
              ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2) ≤
            1 - (deriv f (r : ℂ) / (dslope f 0 (r : ℂ)) ^ 2).re :=
          (hsum_re.summable.sum_le_tsum (Finset.range N) (fun n _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hfP.invQuotCoeff_nonneg _))
              (pow_nonneg hr.1.le _))).trans_eq hsum_re.tsum_eq
        linarith [hre_pos r ⟨hr.1.le, hr.2⟩]
      have htend : Tendsto
          (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
            ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2))
          (𝓝[<] (1 : ℝ))
          (𝓝 (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2))) := by
        have hc : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
            ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) * r ^ (n + 2)) := by fun_prop
        simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hr_bound r hr
    have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) :=
      summable_of_sum_range_le
        (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hfP.invQuotCoeff_nonneg _)) hfin
    exact (lemma_one_iff zero_lt_one hfP).mpr ⟨hsum, hsum.tsum_le_of_sum_range_le hfin⟩
  · intro hf
    exact hf.isSchlichtPlus le_rfl

end LemmaOneAndEquivalence

end Papers.arxiv_2112_15449
