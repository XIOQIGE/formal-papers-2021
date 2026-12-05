module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Cen, Francisco Correa, Andreas Fring, and Takanobu Taira, "Stability in integrable nonlocal
nonlinear equations", arXiv:2112.12206 (v1), https://arxiv.org/abs/2112.12206 (DOI:
10.1016/j.physleta.2022.128060). Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Alice and Bob Korteweg–de Vries System: Stability and Critical Transition

Formalization of Section 3 (including Sections 3.1, 3.1.1, and 3.1.2) of
`NonlocalStability.tex` (`arXiv:2112.12206v1`), covering the
standard KdV equation and one-soliton perturbation, the Alice–Bob $\mathcal{PT}$-symmetric
decomposition and Hamiltonian structure, travelling-wave reductions and Sturm–Liouville
perturbation theory, universal instability of Type I AB-KdV, and orbital stability, critical
transition, and kink-soliton solutions of Type II AB-KdV.

## Main declarations

* **Standard KdV & one-soliton**: `dxR`, `dtR`, `dx3R`, `kdvResidual`, `IsKdVSol`, `waveCoord`,
  `kdvWaveResidual`, `kdvResidual_comp_waveCoord`, `kdvLinWaveResidual`,
  `kdvWaveResidual_add_smul`, `kdvOneSoliton`, `kdvOneSolitonPert`, `isKdVSol_kdvOneSoliton`,
  `kdvOneSolitonPert_sturmLiouville`, `kdvOneSolitonPert_linWave`.
* **Alice–Bob splitting & Hamiltonian**: `ptReflect`, `IsPTInvariant`, `abKdvRawHalf`,
  `abKdvRawSum`, `kdvResidual_midpoint`, `abKdvRawHalf_antiPT`, `abKdvGenResidualA`,
  `abKdvGenResidualB`, `abKdvGenResidualA_add_abKdvGenResidualB`,
  `isKdVSol_midpoint_of_abKdvGen`, `abKdvGenResidualB_antiPT`, `typeIAmbiguity`,
  `typeIIAmbiguity`, `isPTInvariant_typeIAmbiguity`, `isPTInvariant_typeIIAmbiguity`,
  `typeIKdvResidualA`, `typeIKdvResidualB`, `typeIIKdvResidualA`, `typeIIKdvResidualB`,
  `abKdvHamDensity`, `isPTInvariant_abKdvHamDensity`, `abKdvHamLag`, `varDerivA`, `varDerivB`,
  `dxR_varDerivB_abKdvHamLag`, `dxR_varDerivA_abKdvHamLag`.
* **Travelling-wave AB-KdV & Sturm–Liouville**: `abKdvWaveResidualA`, `abKdvWaveResidualB`,
  `abKdvLinWaveResidual`, `abKdvWaveResidualA_add_smul`, `abKdvSturmLiouville`,
  `abKdvLinWaveResidual_antiPT`, `abKdvWaveResidualA_add_smul_antiPT`,
  `abKdvWaveResidualB_add_smul_antiPT`.
* **Type I instability**: `typeIPertWave`, `abKdvSturmLiouville_typeIPertWave`,
  `typeIKdv_add_typeIPertWave`, `tendsto_abs_typeIPertWave`, `abKdvLinWaveResidual_ptSymm_const`,
  `typeIPTSymmPertWave`, `abKdvLinWaveResidual_typeIPTSymmPertWave`,
  `tendsto_abs_typeIPTSymmPertWave`.
* **Type II stability, critical transition & kinks**: `typeIIConstOscWave`, `typeIIConstHypWave`,
  `typeIIConstWaveC`, `typeIIConstWaveC_im_eq_zero`, `typeIIConstWaveC_eq_osc`,
  `typeIIConstWaveC_eq_hyp`, `typeIIConstOscA`, `typeIIConstOscB`, `typeIIConstHypA`,
  `typeIIConstHypB`, `typeIIKdvResidualA_typeIIConstOsc`, `typeIIKdvResidualB_typeIIConstOsc`,
  `typeIIKdvResidualA_typeIIConstHyp`, `typeIIKdvResidualB_typeIIConstHyp`,
  `abs_typeIIConstOscA_sub_le`, `typeIIConstOscA_periodic_x`, `typeIIConstOscA_periodic_t`,
  `tendsto_abs_typeIIConstHypA`, `abKdvSturmLiouville_typeIIConstCrit`,
  `abKdvSturmLiouville_tanh`, `typeIIKinkA`, `typeIIKinkB`, `typeIIKdvResidualA_typeIIKink`,
  `typeIIKdvResidualB_typeIIKink`, `typeIIKinkB_eq_ptReflect`, `tendsto_typeIIKinkA_atTop_x`,
  `tendsto_typeIIKinkA_atBot_x`, `tendsto_typeIIKinkB_atTop_x`, `tendsto_typeIIKinkB_atBot_x`.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, lines 253–375):
  `\label{KdV}`, eq. (269), eq. (277),
  `\label{AB1}`–`\label{AB2}`, `\label{AB12}`–`\label{AB22}`, eq. (341), line 343, and line 374.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Real Topology

namespace Papers.arxiv_2112_12206

/-! ### Private calculus and asymptotic helpers -/

private lemma diff0_of_contDiff3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) : Differentiable ℝ f :=
  hf.differentiable (by decide)

private lemma diff1_of_contDiff3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) : Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2.differentiable (by decide)

private lemma diff2_of_contDiff3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ (deriv (deriv f)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp
    ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2).2.2.differentiable (by decide)

private lemma deriv_comp_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c d x : ℝ) :
    deriv (fun y ↦ f (c * y + d)) x = c * deriv f (c * x + d) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c * y + d) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).add_const d
  have hd := ((hf (c * x + d)).hasDerivAt.comp x h1).deriv
  rw [mul_comm] at hd; exact hd

private lemma deriv2_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c d x : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ f (c * z + d)) y) x = c ^ 2 * deriv (deriv f) (c * x + d) := by
  simp_rw [deriv_comp_affine (diff0_of_contDiff3 hf) c d]
  have h1 : HasDerivAt (fun y : ℝ ↦ c * y + d) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).add_const d
  have hd := (((diff1_of_contDiff3 hf (c * x + d)).hasDerivAt.comp x h1).const_mul c).deriv
  refine hd.trans ?_; ring

private lemma deriv3_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c d x : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ f (c * w + d)) z) y) x =
      c ^ 3 * deriv (deriv (deriv f)) (c * x + d) := by
  simp_rw [deriv2_comp_affine hf c d]
  have h1 : HasDerivAt (fun y : ℝ ↦ c * y + d) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).add_const d
  have hd := (((diff2_of_contDiff3 hf (c * x + d)).hasDerivAt.comp x h1).const_mul (c ^ 2)).deriv
  refine hd.trans ?_; ring

private lemma deriv_add_smul {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (ε z : ℝ) :
    deriv (fun y ↦ f y + ε * g y) z = deriv f z + ε * deriv g z :=
  ((hf z).hasDerivAt.fun_add ((hg z).hasDerivAt.const_mul ε)).deriv

private lemma deriv3_add_smul {f g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (ε z : ℝ) :
    deriv (deriv (deriv (fun y ↦ f y + ε * g y))) z =
      deriv (deriv (deriv f)) z + ε * deriv (deriv (deriv g)) z := by
  have h1 : deriv (fun y ↦ f y + ε * g y) = fun y ↦ deriv f y + ε * deriv g y :=
    funext (deriv_add_smul (diff0_of_contDiff3 hf) (diff0_of_contDiff3 hg) ε)
  have h2 : deriv (deriv (fun y ↦ f y + ε * g y)) =
      fun y ↦ deriv (deriv f) y + ε * deriv (deriv g) y := by
    rw [h1]; exact funext (deriv_add_smul (diff1_of_contDiff3 hf) (diff1_of_contDiff3 hg) ε)
  rw [h2]; exact deriv_add_smul (diff2_of_contDiff3 hf) (diff2_of_contDiff3 hg) ε z

private lemma deriv_exp_comb (c₃ a₁ a₂ r z : ℝ) :
    deriv (fun y ↦ c₃ + a₁ * Real.exp (r * y) + a₂ * Real.exp (-r * y)) z =
      a₁ * r * Real.exp (r * z) - a₂ * r * Real.exp (-r * z) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ r * y) r z := by simpa using (hasDerivAt_id z).const_mul r
  have h2 : HasDerivAt (fun y : ℝ ↦ -r * y) (-r) z := by
    simpa using (hasDerivAt_id z).const_mul (-r)
  exact (((hasDerivAt_const z c₃).add (h1.exp.const_mul a₁)).add
    (h2.exp.const_mul a₂)).deriv.trans (by ring)

private lemma deriv3_exp_comb (c₃ a₁ a₂ r z : ℝ) :
    deriv (deriv (deriv (fun y ↦ c₃ + a₁ * Real.exp (r * y) + a₂ * Real.exp (-r * y)))) z =
      r ^ 2 * (a₁ * r * Real.exp (r * z) - a₂ * r * Real.exp (-r * z)) := by
  have h1 : deriv (fun y ↦ c₃ + a₁ * Real.exp (r * y) + a₂ * Real.exp (-r * y)) =
      fun y ↦ 0 + (a₁ * r) * Real.exp (r * y) + (-a₂ * r) * Real.exp (-r * y) := by
    ext y; rw [deriv_exp_comb]; ring
  have h2 : deriv (deriv (fun y ↦ c₃ + a₁ * Real.exp (r * y) + a₂ * Real.exp (-r * y))) =
      fun y ↦ 0 + (a₁ * r ^ 2) * Real.exp (r * y) + (a₂ * r ^ 2) * Real.exp (-r * y) := by
    rw [h1]; ext y; rw [deriv_exp_comb]; ring
  rw [h2, deriv_exp_comb]; ring

private lemma tendsto_abs_exp_combo_atTop_of_pos {r a₁ a₂ c₃ : ℝ} (hr : 0 < r) (ha₁ : a₁ ≠ 0) :
    Tendsto (fun z : ℝ ↦ |c₃ + a₁ * Real.exp (r * z) + a₂ * Real.exp (-r * z)|)
      atTop atTop := by
  have hexp_top : Tendsto (fun z : ℝ ↦ |a₁| * Real.exp (r * z)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id)).const_mul_atTop (abs_pos.mpr ha₁)
  have hexp_bot : Tendsto (fun z : ℝ ↦ |c₃| + |a₂| * Real.exp (-r * z))
      atTop (𝓝 (|c₃| + |a₂| * 0)) :=
    tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hr)).mpr tendsto_id)).const_mul |a₂|)
  have hdiff : Tendsto
      (fun z : ℝ ↦ |a₁| * Real.exp (r * z) - (|c₃| + |a₂| * Real.exp (-r * z))) atTop atTop := by
    simpa [sub_eq_add_neg] using hexp_top.atTop_add hexp_bot.neg
  refine tendsto_atTop_mono (fun z ↦ ?_) hdiff
  have htri : |a₁ * Real.exp (r * z)| ≤
      |c₃ + a₁ * Real.exp (r * z) + a₂ * Real.exp (-r * z)| + |c₃ + a₂ * Real.exp (-r * z)| := by
    calc |a₁ * Real.exp (r * z)|
        = |(c₃ + a₁ * Real.exp (r * z) + a₂ * Real.exp (-r * z)) -
            (c₃ + a₂ * Real.exp (-r * z))| := by ring_nf
      _ ≤ |c₃ + a₁ * Real.exp (r * z) + a₂ * Real.exp (-r * z)| +
            |c₃ + a₂ * Real.exp (-r * z)| := abs_sub _ _
  have htri2 : |c₃ + a₂ * Real.exp (-r * z)| ≤ |c₃| + |a₂| * Real.exp (-r * z) := by
    calc |c₃ + a₂ * Real.exp (-r * z)|
        ≤ |c₃| + |a₂ * Real.exp (-r * z)| := abs_add_le _ _
      _ = |c₃| + |a₂| * Real.exp (-r * z) := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri; linarith

private lemma tendsto_abs_exp_combo_or {r a₁ a₂ c₃ : ℝ} (hr : r ≠ 0) (ha : (a₁, a₂) ≠ (0, 0)) :
    Tendsto (fun z : ℝ ↦ |c₃ + a₁ * Real.exp (r * z) + a₂ * Real.exp (-r * z)|) atTop atTop ∨
    Tendsto (fun z : ℝ ↦ |c₃ + a₁ * Real.exp (r * z) + a₂ * Real.exp (-r * z)|) atBot atTop := by
  rcases lt_or_gt_of_ne hr with hrn | hrp
  · by_cases ha₁ : a₁ = 0
    · left
      refine (tendsto_abs_exp_combo_atTop_of_pos (neg_pos.mpr hrn)
        (fun h ↦ ha (Prod.ext ha₁ h)) (a₂ := a₁) (c₃ := c₃)).congr fun z ↦ ?_
      ring_nf
    · right
      refine ((tendsto_abs_exp_combo_atTop_of_pos (neg_pos.mpr hrn) ha₁ (a₂ := a₂)
        (c₃ := c₃)).comp tendsto_neg_atBot_atTop).congr fun z ↦ ?_
      simp only [Function.comp_apply]; ring_nf
  · by_cases ha₁ : a₁ = 0
    · right
      refine ((tendsto_abs_exp_combo_atTop_of_pos hrp (fun h ↦ ha (Prod.ext ha₁ h))
        (a₂ := a₁) (c₃ := c₃)).comp tendsto_neg_atBot_atTop).congr fun z ↦ ?_
      simp only [Function.comp_apply]; ring_nf
    · left; exact tendsto_abs_exp_combo_atTop_of_pos hrp ha₁

private lemma tendsto_affine_both {p q : ℝ} (hp : p ≠ 0) :
    (Tendsto (fun y : ℝ ↦ p * y + q) atTop atTop ∧
      Tendsto (fun y : ℝ ↦ p * y + q) atBot atBot) ∨
    (Tendsto (fun y : ℝ ↦ p * y + q) atTop atBot ∧
      Tendsto (fun y : ℝ ↦ p * y + q) atBot atTop) := by
  rcases lt_or_gt_of_ne hp with hpn | hpp
  · exact Or.inr
      ⟨((tendsto_const_mul_atBot_of_neg hpn).mpr tendsto_id).atBot_add tendsto_const_nhds,
       ((tendsto_const_mul_atTop_of_neg hpn).mpr tendsto_id).atTop_add tendsto_const_nhds⟩
  · exact Or.inl
      ⟨((tendsto_const_mul_atTop_of_pos hpp).mpr tendsto_id).atTop_add tendsto_const_nhds,
       ((tendsto_const_mul_atBot_of_pos hpp).mpr tendsto_id).atBot_add tendsto_const_nhds⟩

/-! ### Standard KdV equation, travelling-wave reduction, one-soliton, and perturbation -/

/-- Spatial partial derivative $\partial_x f(x, t)$. -/
def dxR (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ f y t) x

/-- Definitional unfolding of `dxR`. -/
theorem dxR_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : dxR f x t = deriv (fun y ↦ f y t) x := rfl

/-- Temporal partial derivative $\partial_t f(x, t)$. -/
def dtR (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ f x s) t

/-- Definitional unfolding of `dtR`. -/
theorem dtR_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : dtR f x t = deriv (fun s ↦ f x s) t := rfl

/-- Third-order spatial partial derivative $\partial_x^3 f(x, t)$. -/
def dx3R (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := dxR (dxR (dxR f)) x t

/-- Definitional unfolding of `dx3R`. -/
theorem dx3R_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : dx3R f x t = dxR (dxR (dxR f)) x t := rfl

/-- Residual $u_t + 6 u u_x + u_{xxx}$ of the standard Korteweg–de Vries equation. -/
def kdvResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR u x t + 6 * u x t * dxR u x t + dxR (dxR (dxR u)) x t

/-- Definitional unfolding of `kdvResidual`. -/
theorem kdvResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvResidual u x t = dtR u x t + 6 * u x t * dxR u x t + dxR (dxR (dxR u)) x t := rfl

/-- Predicate stating that $u : \mathbb{R}^2 \to \mathbb{R}$ solves the KdV equation. -/
def IsKdVSol (u : ℝ → ℝ → ℝ) : Prop := ∀ x t, kdvResidual u x t = 0

/-- Travelling-wave coordinate $\zeta(x, t) = (\alpha x - \alpha^3 t) / 2$. -/
def waveCoord (α x t : ℝ) : ℝ := (α * x - α ^ 3 * t) / 2

/-- Definitional unfolding of `waveCoord`. -/
theorem waveCoord_def (α x t : ℝ) : waveCoord α x t = (α * x - α ^ 3 * t) / 2 := rfl

/-- Space-time reflection negates the travelling-wave coordinate. -/
@[simp]
theorem waveCoord_neg (α x t : ℝ) : waveCoord α (-x) (-t) = -waveCoord α x t := by
  rw [waveCoord_def, waveCoord_def]; ring

/-- At $\alpha = 0$, the travelling-wave coordinate vanishes identically. -/
@[simp]
theorem waveCoord_zero_left (x t : ℝ) : waveCoord 0 x t = 0 := by simp [waveCoord_def]

private lemma dxR_comp_waveCoord {F : ℝ → ℝ} (hF : Differentiable ℝ F) (α x t : ℝ) :
    dxR (fun y s ↦ F (waveCoord α y s)) x t = (α / 2) * deriv F (waveCoord α x t) := by
  rw [dxR_def]
  have h : (fun y ↦ F (waveCoord α y t)) = fun y ↦ F ((α / 2) * y + -(α ^ 3 * t) / 2) := by
    ext y; rw [waveCoord_def]; ring_nf
  rw [h, deriv_comp_affine hF (α / 2) (-(α ^ 3 * t) / 2) x, waveCoord_def]; ring_nf

private lemma dtR_comp_waveCoord {F : ℝ → ℝ} (hF : Differentiable ℝ F) (α x t : ℝ) :
    dtR (fun y s ↦ F (waveCoord α y s)) x t = (-(α ^ 3 / 2)) * deriv F (waveCoord α x t) := by
  rw [dtR_def]
  have h : (fun s ↦ F (waveCoord α x s)) = fun s ↦ F ((-(α ^ 3 / 2)) * s + α * x / 2) := by
    ext s; rw [waveCoord_def]; ring_nf
  rw [h, deriv_comp_affine hF (-(α ^ 3 / 2)) (α * x / 2) t, waveCoord_def]; ring_nf

private lemma dx3R_comp_waveCoord {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) (α x t : ℝ) :
    dx3R (fun y s ↦ F (waveCoord α y s)) x t =
      (α ^ 3 / 8) * deriv (deriv (deriv F)) (waveCoord α x t) := by
  rw [dx3R_def]; simp_rw [dxR_def]
  have h : (fun y ↦ F (waveCoord α y t)) = fun y ↦ F ((α / 2) * y + -(α ^ 3 * t) / 2) := by
    ext y; rw [waveCoord_def]; ring_nf
  simp_rw [h]; rw [deriv3_comp_affine hF (α / 2) (-(α ^ 3 * t) / 2) x, waveCoord_def]; ring_nf

private lemma tendsto_waveCoord_or {g : ℝ → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hg : Tendsto g atTop atTop ∨ Tendsto g atBot atTop) :
    (∀ t, Tendsto (fun x ↦ g (waveCoord α x t)) atTop atTop ∨
          Tendsto (fun x ↦ g (waveCoord α x t)) atBot atTop) ∧
    (∀ x, Tendsto (fun t ↦ g (waveCoord α x t)) atTop atTop ∨
          Tendsto (fun t ↦ g (waveCoord α x t)) atBot atTop) := by
  refine ⟨fun t ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ∀ x, waveCoord α x t = (α / 2) * x + -(α ^ 3 * t) / 2 := fun x ↦ by
      rw [waveCoord_def]; ring
    simp_rw [h1]
    rcases tendsto_affine_both (p := α / 2) (q := -(α ^ 3 * t) / 2)
      (div_ne_zero hα two_ne_zero) with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · exact hg.elim (fun h ↦ Or.inl (h.comp ht)) (fun h ↦ Or.inr (h.comp hb))
    · exact hg.elim (fun h ↦ Or.inr (h.comp hb)) (fun h ↦ Or.inl (h.comp ht))
  · have h1 : ∀ t, waveCoord α x t = (-(α ^ 3 / 2)) * t + α * x / 2 := fun t ↦ by
      rw [waveCoord_def]; ring
    simp_rw [h1]
    rcases tendsto_affine_both (p := -(α ^ 3 / 2)) (q := α * x / 2)
      (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 hα) two_ne_zero)) with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · exact hg.elim (fun h ↦ Or.inl (h.comp ht)) (fun h ↦ Or.inr (h.comp hb))
    · exact hg.elim (fun h ↦ Or.inr (h.comp hb)) (fun h ↦ Or.inl (h.comp ht))

/-- Travelling-wave KdV ODE residual
$U_{\zeta\zeta\zeta} + (24 / \alpha^2) U U_\zeta - 4 U_\zeta$. -/
def kdvWaveResidual (α : ℝ) (U : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv (deriv (deriv U)) ζ + (24 / α ^ 2) * U ζ * deriv U ζ - 4 * deriv U ζ

/-- Definitional unfolding of `kdvWaveResidual`. -/
theorem kdvWaveResidual_def (α : ℝ) (U : ℝ → ℝ) (ζ : ℝ) :
    kdvWaveResidual α U ζ =
      deriv (deriv (deriv U)) ζ + (24 / α ^ 2) * U ζ * deriv U ζ - 4 * deriv U ζ := rfl

/-- Travelling-wave chain rule relating the KdV PDE residual to `kdvWaveResidual`. -/
theorem kdvResidual_comp_waveCoord {α : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U) (x t : ℝ) :
    kdvResidual (fun y s ↦ U (waveCoord α y s)) x t =
      (α ^ 3 / 8) * kdvWaveResidual α U (waveCoord α x t) := by
  rw [kdvResidual_def, ← dx3R_def, dtR_comp_waveCoord (diff0_of_contDiff3 hU),
    dxR_comp_waveCoord (diff0_of_contDiff3 hU), dx3R_comp_waveCoord hU, kdvWaveResidual_def]
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · field_simp [hα]; ring

/-- Linearized KdV travelling-wave perturbation operator
$\partial_\zeta [ \sigma_{\zeta\zeta} + (24 U / \alpha^2) \sigma - 4 \sigma ]$. -/
def kdvLinWaveResidual (α : ℝ) (U σ : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv (fun z ↦ deriv (deriv σ) z + (24 * U z / α ^ 2) * σ z - 4 * σ z) ζ

/-- Definitional unfolding of `kdvLinWaveResidual`. -/
theorem kdvLinWaveResidual_def (α : ℝ) (U σ : ℝ → ℝ) (ζ : ℝ) :
    kdvLinWaveResidual α U σ ζ =
      deriv (fun z ↦ deriv (deriv σ) z + (24 * U z / α ^ 2) * σ z - 4 * σ z) ζ := rfl

/-- Exact quadratic expansion of `kdvWaveResidual` under $U \mapsto U + \varepsilon \sigma$. -/
theorem kdvWaveResidual_add_smul {α : ℝ} {U σ : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hσ : ContDiff ℝ 3 σ) (ε ζ : ℝ) :
    kdvWaveResidual α (fun z ↦ U z + ε * σ z) ζ =
      kdvWaveResidual α U ζ + ε * kdvLinWaveResidual α U σ ζ +
        ε ^ 2 * ((24 / α ^ 2) * σ ζ * deriv σ ζ) := by
  rw [kdvWaveResidual_def, kdvWaveResidual_def, kdvLinWaveResidual_def,
    deriv_add_smul (diff0_of_contDiff3 hU) (diff0_of_contDiff3 hσ), deriv3_add_smul hU hσ]
  have hU' := (diff0_of_contDiff3 hU ζ).hasDerivAt
  have hσ' := (diff0_of_contDiff3 hσ ζ).hasDerivAt
  have hσ'' := (diff2_of_contDiff3 hσ ζ).hasDerivAt
  rw [((hσ''.fun_add (((hU'.const_mul 24).div_const (α ^ 2)).fun_mul hσ')).fun_sub
    (hσ'.const_mul 4)).deriv]
  ring

/-- KdV one-soliton solution
$u_0(x, t) = (\alpha^2 / 2) \mathrm{sech}^2((\alpha x - \alpha^3 t) / 2)$. -/
def kdvOneSoliton (α x t : ℝ) : ℝ := (α ^ 2 / 2) * Real.sech (waveCoord α x t) ^ 2

/-- Definitional unfolding of `kdvOneSoliton`. -/
theorem kdvOneSoliton_def (α x t : ℝ) :
    kdvOneSoliton α x t = (α ^ 2 / 2) * Real.sech (waveCoord α x t) ^ 2 := rfl

/-- Space-time reflection invariance of `kdvOneSoliton`. -/
@[simp]
theorem kdvOneSoliton_neg (α x t : ℝ) : kdvOneSoliton α (-x) (-t) = kdvOneSoliton α x t := by
  simp [kdvOneSoliton_def]

/-- Odd Sturm–Liouville eigenfunction $\sigma_u(\zeta) = \mathrm{sech}^2\zeta \tanh\zeta$. -/
def kdvOneSolitonPert (ζ : ℝ) : ℝ := Real.sech ζ ^ 2 * Real.tanh ζ

/-- Definitional unfolding of `kdvOneSolitonPert`. -/
theorem kdvOneSolitonPert_def (ζ : ℝ) :
    kdvOneSolitonPert ζ = Real.sech ζ ^ 2 * Real.tanh ζ := rfl

private lemma contDiff_sech_sq {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : ℝ ↦ Real.sech z ^ 2) :=
  Real.contDiff_sech.pow 2

private lemma kdvWaveResidual_sech_sq {α : ℝ} (hα : α ≠ 0) (ζ : ℝ) :
    kdvWaveResidual α (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2) ζ = 0 := by
  rw [kdvWaveResidual_def]
  have h0 : Differentiable ℝ (fun w : ℝ ↦ Real.sech w ^ 2) :=
    (contDiff_sech_sq (n := 3)).differentiable (by decide)
  have h1 : deriv (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2) =
      fun z ↦ (α ^ 2 / 2) * deriv (fun w : ℝ ↦ Real.sech w ^ 2) z :=
    funext fun z ↦ ((h0 z).hasDerivAt.const_mul (α ^ 2 / 2)).deriv
  have h2 : deriv (deriv (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2)) =
      fun z ↦ (α ^ 2 / 2) * deriv (deriv (fun w : ℝ ↦ Real.sech w ^ 2)) z := by
    rw [h1]; exact funext fun z ↦
      ((diff1_of_contDiff3 contDiff_sech_sq z).hasDerivAt.const_mul (α ^ 2 / 2)).deriv
  have h3 : deriv (deriv (deriv (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2))) ζ =
      (α ^ 2 / 2) * deriv (deriv (deriv (fun w : ℝ ↦ Real.sech w ^ 2))) ζ := by
    rw [h2]
    exact ((diff2_of_contDiff3 contDiff_sech_sq ζ).hasDerivAt.const_mul (α ^ 2 / 2)).deriv
  rw [h3, h1]
  have hode := Real.deriv_three_sech_sq ζ
  have hmul : (α ^ 2 / 2) * deriv (deriv (deriv (fun w ↦ Real.sech w ^ 2))) ζ +
      24 / α ^ 2 * ((α ^ 2 / 2) * Real.sech ζ ^ 2) *
        ((α ^ 2 / 2) * deriv (fun w ↦ Real.sech w ^ 2) ζ) -
      4 * ((α ^ 2 / 2) * deriv (fun w ↦ Real.sech w ^ 2) ζ) =
      (α ^ 2 / 2) * (deriv (deriv (deriv (fun w ↦ Real.sech w ^ 2))) ζ +
        12 * Real.sech ζ ^ 2 * deriv (fun w ↦ Real.sech w ^ 2) ζ -
        4 * deriv (fun w ↦ Real.sech w ^ 2) ζ) := by
    field_simp [hα]; ring
  rw [hmul, hode, sub_self, mul_zero]

/-- The KdV one-soliton `kdvOneSoliton α` solves the KdV equation for all $\alpha \in \mathbb{R}$.
-/
theorem isKdVSol_kdvOneSoliton (α : ℝ) : IsKdVSol (kdvOneSoliton α) := by
  intro x t
  rcases eq_or_ne α 0 with rfl | hα
  · simp [kdvResidual_def, kdvOneSoliton_def, dxR_def, dtR_def]
  · have hU : ContDiff ℝ 3 (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2) :=
      contDiff_const.mul contDiff_sech_sq
    change kdvResidual (fun y s ↦ (α ^ 2 / 2) * Real.sech (waveCoord α y s) ^ 2) x t = 0
    rw [kdvResidual_comp_waveCoord hU x t, kdvWaveResidual_sech_sq hα, mul_zero]

private lemma deriv_kdvOneSolitonPert (z : ℝ) :
    deriv kdvOneSolitonPert z = 3 * Real.sech z ^ 4 - 2 * Real.sech z ^ 2 := by
  have hd : HasDerivAt kdvOneSolitonPert
      ((2 * Real.sech z ^ 1 * (-Real.sech z * Real.tanh z)) * Real.tanh z +
        Real.sech z ^ 2 * (1 / Real.cosh z ^ 2)) z :=
    ((Real.hasDerivAt_sech z).fun_pow 2).fun_mul (Real.hasDerivAt_tanh z)
  rw [hd.deriv]
  have hsq : Real.tanh z ^ 2 = 1 - Real.sech z ^ 2 := by
    linarith [Real.one_sub_tanh_sq_eq_sech_sq z]
  have hc : 1 / Real.cosh z ^ 2 = Real.sech z ^ 2 := by rw [Real.sech_def, one_div, inv_pow]
  rw [hc]
  calc (2 * Real.sech z ^ 1 * (-Real.sech z * Real.tanh z)) * Real.tanh z +
        Real.sech z ^ 2 * Real.sech z ^ 2
      = -2 * Real.sech z ^ 2 * Real.tanh z ^ 2 + Real.sech z ^ 4 := by ring
    _ = -2 * Real.sech z ^ 2 * (1 - Real.sech z ^ 2) + Real.sech z ^ 4 := by rw [hsq]
    _ = 3 * Real.sech z ^ 4 - 2 * Real.sech z ^ 2 := by ring

/-- `kdvOneSolitonPert` solves $\sigma'' + (24 U / \alpha^2) \sigma - 4 \sigma = 0$ for
$U(\zeta) = (\alpha^2 / 2) \mathrm{sech}^2 \zeta$ ($\alpha \neq 0$). -/
theorem kdvOneSolitonPert_sturmLiouville {α : ℝ} (hα : α ≠ 0) (ζ : ℝ) :
    deriv (deriv kdvOneSolitonPert) ζ +
      (24 * ((α ^ 2 / 2) * Real.sech ζ ^ 2) / α ^ 2) * kdvOneSolitonPert ζ -
      4 * kdvOneSolitonPert ζ = 0 := by
  have h1 : deriv kdvOneSolitonPert = fun z ↦ 3 * Real.sech z ^ 4 - 2 * Real.sech z ^ 2 :=
    funext deriv_kdvOneSolitonPert
  have hd2 : HasDerivAt (fun z ↦ 3 * Real.sech z ^ 4 - 2 * Real.sech z ^ 2)
      (3 * (4 * Real.sech ζ ^ 3 * (-Real.sech ζ * Real.tanh ζ)) -
        2 * (2 * Real.sech ζ ^ 1 * (-Real.sech ζ * Real.tanh ζ))) ζ :=
    (((Real.hasDerivAt_sech ζ).fun_pow 4).const_mul 3).fun_sub
      (((Real.hasDerivAt_sech ζ).fun_pow 2).const_mul 2)
  rw [h1, hd2.deriv, kdvOneSolitonPert_def]
  field_simp [hα]; ring

/-- `kdvOneSolitonPert` solves `kdvLinWaveResidual` around the one-soliton ($\alpha \neq 0$). -/
theorem kdvOneSolitonPert_linWave {α : ℝ} (hα : α ≠ 0) (ζ : ℝ) :
    kdvLinWaveResidual α (fun z ↦ (α ^ 2 / 2) * Real.sech z ^ 2) kdvOneSolitonPert ζ = 0 := by
  rw [kdvLinWaveResidual_def]
  have hzero : (fun z ↦ deriv (deriv kdvOneSolitonPert) z +
      (24 * ((α ^ 2 / 2) * Real.sech z ^ 2) / α ^ 2) * kdvOneSolitonPert z -
      4 * kdvOneSolitonPert z) = fun _ ↦ (0 : ℝ) :=
    funext (kdvOneSolitonPert_sturmLiouville hα)
  rw [hzero, deriv_const]

/-! ### Alice–Bob PT-decomposition, general splitting, Type I/II systems, and Hamiltonian -/

/-- Space-time parity-time reflection $(\mathcal{PT} f)(x, t) = f(-x, -t)$. -/
def ptReflect (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := f (-x) (-t)

/-- Definitional unfolding of `ptReflect`. -/
theorem ptReflect_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : ptReflect f x t = f (-x) (-t) := rfl

/-- Space-time reflection `ptReflect` is involutive. -/
@[simp]
theorem ptReflect_ptReflect (f : ℝ → ℝ → ℝ) : ptReflect (ptReflect f) = f := by
  ext x t; simp [ptReflect_def]

/-- Predicate stating that $f(-x, -t) = f(x, t)$ everywhere. -/
def IsPTInvariant (f : ℝ → ℝ → ℝ) : Prop := ∀ x t, ptReflect f x t = f x t

private lemma dxR_ptReflect (a : ℝ → ℝ → ℝ) (x t : ℝ) :
    dxR (ptReflect a) x t = -dxR a (-x) (-t) :=
  deriv_comp_neg (fun y ↦ a y (-t)) x

private lemma dtR_ptReflect (a : ℝ → ℝ → ℝ) (x t : ℝ) :
    dtR (ptReflect a) x t = -dtR a (-x) (-t) :=
  deriv_comp_neg (fun s ↦ a (-x) s) t

private lemma dx3R_ptReflect (a : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx3R (ptReflect a) x t = -dx3R a (-x) (-t) := by
  rw [dx3R_def, dx3R_def]
  have h1 : dxR (ptReflect a) = fun y s ↦ -dxR a (-y) (-s) :=
    funext fun y ↦ funext fun s ↦ dxR_ptReflect a y s
  have h2 : dxR (dxR (ptReflect a)) = fun y s ↦ dxR (dxR a) (-y) (-s) := by
    rw [h1]; ext y s
    rw [dxR_def, dxR_def, deriv.fun_neg, deriv_comp_neg (fun z ↦ dxR a z (-s)) y, neg_neg]
  rw [h2, dxR_def, dxR_def]
  exact deriv_comp_neg (fun y ↦ dxR (dxR a) y (-t)) x

/-- One-component Alice–Bob KdV expression $a_t + 3(a + b)a_x + a_{xxx}$. -/
def abKdvRawHalf (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR a x t + 3 * (a x t + b x t) * dxR a x t + dx3R a x t

/-- Definitional unfolding of `abKdvRawHalf`. -/
theorem abKdvRawHalf_def (a b : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvRawHalf a b x t = dtR a x t + 3 * (a x t + b x t) * dxR a x t + dx3R a x t := rfl

/-- Symmetric two-component Alice–Bob KdV sum. -/
def abKdvRawSum (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  abKdvRawHalf a b x t + abKdvRawHalf b a x t

/-- Definitional unfolding of `abKdvRawSum`. -/
theorem abKdvRawSum_def (a b : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvRawSum a b x t = abKdvRawHalf a b x t + abKdvRawHalf b a x t := rfl

/-- Under $u = (a + b) / 2$, twice the KdV residual equals `abKdvRawSum`. -/
theorem kdvResidual_midpoint {a b : ℝ → ℝ → ℝ} {x t : ℝ}
    (ha_x : ContDiff ℝ 3 (fun y ↦ a y t)) (hb_x : ContDiff ℝ 3 (fun y ↦ b y t))
    (ha_t : DifferentiableAt ℝ (a x) t) (hb_t : DifferentiableAt ℝ (b x) t) :
    2 * kdvResidual (fun y s ↦ (a y s + b y s) / 2) x t = abKdvRawSum a b x t := by
  have hdt : dtR (fun y s ↦ (a y s + b y s) / 2) x t = (dtR a x t + dtR b x t) / 2 :=
    ((ha_t.hasDerivAt.fun_add hb_t.hasDerivAt).div_const 2).deriv
  have hdx1 : ∀ y, dxR (fun z s ↦ (a z s + b z s) / 2) y t = (dxR a y t + dxR b y t) / 2 :=
    fun y ↦ (((diff0_of_contDiff3 ha_x y).hasDerivAt.fun_add
      (diff0_of_contDiff3 hb_x y).hasDerivAt).div_const 2).deriv
  have hdx2 : ∀ y, dxR (dxR (fun z s ↦ (a z s + b z s) / 2)) y t =
      (dxR (dxR a) y t + dxR (dxR b) y t) / 2 := fun y ↦ by
    rw [dxR_def]; simp_rw [hdx1]
    exact (((diff1_of_contDiff3 ha_x y).hasDerivAt.fun_add
      (diff1_of_contDiff3 hb_x y).hasDerivAt).div_const 2).deriv
  have hdx3 : dxR (dxR (dxR (fun z s ↦ (a z s + b z s) / 2))) x t =
      (dx3R a x t + dx3R b x t) / 2 := by
    rw [dxR_def]; simp_rw [hdx2]; rw [dx3R_def, dx3R_def, dxR_def, dxR_def]
    exact (((diff2_of_contDiff3 ha_x x).hasDerivAt.fun_add
      (diff2_of_contDiff3 hb_x x).hasDerivAt).div_const 2).deriv
  rw [kdvResidual_def, hdt, hdx1 x, hdx3, abKdvRawSum_def, abKdvRawHalf_def, abKdvRawHalf_def]
  ring

/-- When $b = \mathcal{PT} a$, `abKdvRawHalf (ptReflect a) a` is anti-$\mathcal{PT}$-related to
`abKdvRawHalf a (ptReflect a)`. -/
theorem abKdvRawHalf_antiPT (a : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvRawHalf (ptReflect a) a x t = -abKdvRawHalf a (ptReflect a) (-x) (-t) := by
  rw [abKdvRawHalf_def, abKdvRawHalf_def, dtR_ptReflect, dxR_ptReflect, dx3R_ptReflect]
  simp only [ptReflect_def, neg_neg]; ring

/-- General Alice–Bob KdV residual for component $a$ with ambiguity $f(a, b)$. -/
def abKdvGenResidualA (f : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR a x t + 3 * (a x t + b x t) * dxR a x t + dx3R a x t + f a b x t

/-- General Alice–Bob KdV residual for component $b$ with ambiguity $f(a, b)$. -/
def abKdvGenResidualB (f : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR b x t + 3 * (a x t + b x t) * dxR b x t + dx3R b x t - f a b x t

/-- Adding `abKdvGenResidualA` and `abKdvGenResidualB` recovers `abKdvRawSum`. -/
theorem abKdvGenResidualA_add_abKdvGenResidualB
    (f : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvGenResidualA f a b x t + abKdvGenResidualB f a b x t = abKdvRawSum a b x t := by
  rw [abKdvGenResidualA, abKdvGenResidualB, abKdvRawSum_def, abKdvRawHalf_def, abKdvRawHalf_def]
  ring

/-- Any $C^3$ solution pair $(a, b)$ of the general Alice–Bob KdV system yields a KdV solution
$u = (a + b) / 2$. -/
theorem isKdVSol_midpoint_of_abKdvGen
    {f : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
    (ha_x : ∀ t, ContDiff ℝ 3 (fun y ↦ a y t)) (hb_x : ∀ t, ContDiff ℝ 3 (fun y ↦ b y t))
    (ha_t : ∀ x, Differentiable ℝ (a x)) (hb_t : ∀ x, Differentiable ℝ (b x))
    (hA : ∀ x t, abKdvGenResidualA f a b x t = 0)
    (hB : ∀ x t, abKdvGenResidualB f a b x t = 0) :
    IsKdVSol (fun x t ↦ (a x t + b x t) / 2) := by
  intro x t
  have hmid := kdvResidual_midpoint (ha_x t) (hb_x t) (ha_t x t) (hb_t x t)
  have hsum := abKdvGenResidualA_add_abKdvGenResidualB f a b x t
  rw [hA x t, hB x t, add_zero] at hsum
  linarith

/-- When $b = \mathcal{PT} a$ and $f(a, b)$ is $\mathcal{PT}$-invariant, `abKdvGenResidualB`
is anti-$\mathcal{PT}$-related to `abKdvGenResidualA`. -/
theorem abKdvGenResidualB_antiPT
    {f : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    (hf : IsPTInvariant (f a (ptReflect a))) (x t : ℝ) :
    abKdvGenResidualB f a (ptReflect a) x t =
      -abKdvGenResidualA f a (ptReflect a) (-x) (-t) := by
  have hanti := abKdvRawHalf_antiPT a x t
  rw [abKdvRawHalf_def, abKdvRawHalf_def, add_comm (ptReflect a x t) (a x t)] at hanti
  have hf_eq : f a (ptReflect a) x t = f a (ptReflect a) (-x) (-t) := (hf x t).symm
  rw [abKdvGenResidualB, abKdvGenResidualA, hanti, hf_eq]
  ring

/-- Type I ambiguity function $f_1(a, b) = \frac{3}{2} (a + b)(b_x - a_x)$. -/
def typeIAmbiguity (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (a x t + b x t) * (dxR b x t - dxR a x t)

/-- Type II ambiguity function $f_2(a, b) = \frac{3}{4} (a + b)(b_x - a_x)$. -/
def typeIIAmbiguity (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (a x t + b x t) * (dxR b x t - dxR a x t)

/-- When $b = \mathcal{PT} a$, `typeIAmbiguity` is $\mathcal{PT}$-invariant. -/
theorem isPTInvariant_typeIAmbiguity (a : ℝ → ℝ → ℝ) :
    IsPTInvariant (typeIAmbiguity a (ptReflect a)) := by
  intro x t
  rw [ptReflect_def, typeIAmbiguity, typeIAmbiguity, dxR_ptReflect, dxR_ptReflect]
  simp only [ptReflect_def, neg_neg]; ring

/-- When $b = \mathcal{PT} a$, `typeIIAmbiguity` is $\mathcal{PT}$-invariant. -/
theorem isPTInvariant_typeIIAmbiguity (a : ℝ → ℝ → ℝ) :
    IsPTInvariant (typeIIAmbiguity a (ptReflect a)) := by
  intro x t
  have h1 := isPTInvariant_typeIAmbiguity a x t
  rw [ptReflect_def, typeIAmbiguity, typeIAmbiguity] at h1
  rw [ptReflect_def, typeIIAmbiguity, typeIIAmbiguity]
  linarith

/-- Explicit Type I AB-KdV residual for component $a$. -/
def typeIKdvResidualA (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR a x t + (3 / 2 : ℝ) * (a x t + b x t) * (dxR a x t + dxR b x t) + dx3R a x t

/-- Explicit Type I AB-KdV residual for component $b$. -/
def typeIKdvResidualB (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR b x t + (3 / 2 : ℝ) * (a x t + b x t) * (dxR a x t + dxR b x t) + dx3R b x t

/-- Equivalence of `abKdvGenResidualA typeIAmbiguity` with `typeIKdvResidualA`. -/
theorem abKdvGenResidualA_typeIAmbiguity (a b : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvGenResidualA typeIAmbiguity a b x t = typeIKdvResidualA a b x t := by
  rw [abKdvGenResidualA, typeIAmbiguity, typeIKdvResidualA]; ring

/-- Equivalence of `abKdvGenResidualB typeIAmbiguity` with `typeIKdvResidualB`. -/
theorem abKdvGenResidualB_typeIAmbiguity (a b : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvGenResidualB typeIAmbiguity a b x t = typeIKdvResidualB a b x t := by
  rw [abKdvGenResidualB, typeIAmbiguity, typeIKdvResidualB]; ring

/-- Explicit Type II AB-KdV residual for component $a$. -/
def typeIIKdvResidualA (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR a x t + (3 / 4 : ℝ) * (a x t + b x t) * (3 * dxR a x t + dxR b x t) + dx3R a x t

/-- Explicit Type II AB-KdV residual for component $b$. -/
def typeIIKdvResidualB (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dtR b x t + (3 / 4 : ℝ) * (a x t + b x t) * (dxR a x t + 3 * dxR b x t) + dx3R b x t

/-- Equivalence of `abKdvGenResidualA typeIIAmbiguity` with `typeIIKdvResidualA`. -/
theorem abKdvGenResidualA_typeIIAmbiguity (a b : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvGenResidualA typeIIAmbiguity a b x t = typeIIKdvResidualA a b x t := by
  rw [abKdvGenResidualA, typeIIAmbiguity, typeIIKdvResidualA]; ring

/-- Equivalence of `abKdvGenResidualB typeIIAmbiguity` with `typeIIKdvResidualB`. -/
theorem abKdvGenResidualB_typeIIAmbiguity (a b : ℝ → ℝ → ℝ) (x t : ℝ) :
    abKdvGenResidualB typeIIAmbiguity a b x t = typeIIKdvResidualB a b x t := by
  rw [abKdvGenResidualB, typeIIAmbiguity, typeIIKdvResidualB]; ring

/-- Hamiltonian density $\mathcal{H} = a_x b_x - \frac{1}{4} (a + b)^3$ for Type I AB-KdV. -/
def abKdvHamDensity (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dxR a x t * dxR b x t - (a x t + b x t) ^ 3 / 4

/-- When $b = \mathcal{PT} a$, `abKdvHamDensity` is $\mathcal{PT}$-invariant. -/
theorem isPTInvariant_abKdvHamDensity (a : ℝ → ℝ → ℝ) :
    IsPTInvariant (abKdvHamDensity a (ptReflect a)) := by
  intro x t
  rw [ptReflect_def, abKdvHamDensity, abKdvHamDensity, dxR_ptReflect, dxR_ptReflect]
  simp only [ptReflect_def, neg_neg]; ring

/-- First-order Lagrangian density $L(u, v, u_x, v_x) = u_x v_x - \frac{1}{4}(u + v)^3$. -/
def abKdvHamLag (u v ux vx : ℝ) : ℝ := ux * vx - (u + v) ^ 3 / 4

/-- Euler–Lagrange variational derivative $\delta H / \delta b$ of a first-order density $L$. -/
def varDerivB (L : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun v ↦ L (a x t) v (dxR a x t) (dxR b x t)) (b x t) -
    dxR (fun y s ↦ deriv (fun vy ↦ L (a y s) (b y s) (dxR a y s) vy) (dxR b y s)) x t

/-- Euler–Lagrange variational derivative $\delta H / \delta a$ of a first-order density $L$. -/
def varDerivA (L : ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun u ↦ L u (b x t) (dxR a x t) (dxR b x t)) (a x t) -
    dxR (fun y s ↦ deriv (fun ux ↦ L (a y s) (b y s) ux (dxR b y s)) (dxR a y s)) x t

private lemma varDerivB_abKdvHamLag_eq (a b : ℝ → ℝ → ℝ) (y s : ℝ) :
    varDerivB abKdvHamLag a b y s = -(3 / 4 : ℝ) * (a y s + b y s) ^ 2 - dxR (dxR a) y s := by
  rw [varDerivB]
  have hd1 : HasDerivAt (fun v ↦ abKdvHamLag (a y s) v (dxR a y s) (dxR b y s))
      (-(3 / 4 : ℝ) * (a y s + b y s) ^ 2) (b y s) := by
    have hpow := (((hasDerivAt_id' (b y s)).const_add (a y s)).fun_pow 3).div_const 4
    exact ((hasDerivAt_const (b y s) (dxR a y s * dxR b y s)).fun_sub hpow).congr_deriv (by ring)
  have hd2 : ∀ z, deriv (fun vy ↦ abKdvHamLag (a z s) (b z s) (dxR a z s) vy) (dxR b z s) =
      dxR a z s := fun z ↦ by
    simp [abKdvHamLag]
  rw [hd1.deriv, dxR_def]; simp_rw [hd2]; rfl

private lemma varDerivA_abKdvHamLag_eq (a b : ℝ → ℝ → ℝ) (y s : ℝ) :
    varDerivA abKdvHamLag a b y s = -(3 / 4 : ℝ) * (a y s + b y s) ^ 2 - dxR (dxR b) y s := by
  rw [varDerivA]
  have hd1 : HasDerivAt (fun u ↦ abKdvHamLag u (b y s) (dxR a y s) (dxR b y s))
      (-(3 / 4 : ℝ) * (a y s + b y s) ^ 2) (a y s) := by
    have hpow := (((hasDerivAt_id' (a y s)).add_const (b y s)).fun_pow 3).div_const 4
    exact ((hasDerivAt_const (a y s) (dxR a y s * dxR b y s)).fun_sub hpow).congr_deriv (by ring)
  have hd2 : ∀ z, deriv (fun ux ↦ abKdvHamLag (a z s) (b z s) ux (dxR b z s)) (dxR a z s) =
      dxR b z s := fun z ↦ by
    simp [abKdvHamLag]
  rw [hd1.deriv, dxR_def]; simp_rw [hd2]; rfl

/-- Spatial derivative $\partial_x (\delta H / \delta b)$ reproduces the spatial and nonlinear
terms of the first Type I AB-KdV equation. -/
theorem dxR_varDerivB_abKdvHamLag {a b : ℝ → ℝ → ℝ} {t : ℝ}
    (ha : ContDiff ℝ 3 (fun y ↦ a y t)) (hb : ContDiff ℝ 3 (fun y ↦ b y t)) (x : ℝ) :
    dxR (varDerivB abKdvHamLag a b) x t =
      -(3 / 2 : ℝ) * (a x t + b x t) * (dxR a x t + dxR b x t) - dx3R a x t := by
  rw [dxR_def]; simp_rw [varDerivB_abKdvHamLag_eq]
  have hsq := (((diff0_of_contDiff3 ha x).hasDerivAt.fun_add
    (diff0_of_contDiff3 hb x).hasDerivAt).fun_pow 2).const_mul (-(3 / 4 : ℝ))
  have ha2 : HasDerivAt (fun y ↦ dxR (dxR a) y t) (dx3R a x t) x :=
    (diff2_of_contDiff3 ha x).hasDerivAt
  rw [(hsq.fun_sub ha2).deriv, dxR_def, dxR_def]; ring

/-- Spatial derivative $\partial_x (\delta H / \delta a)$ reproduces the spatial and nonlinear
terms of the second Type I AB-KdV equation. -/
theorem dxR_varDerivA_abKdvHamLag {a b : ℝ → ℝ → ℝ} {t : ℝ}
    (ha : ContDiff ℝ 3 (fun y ↦ a y t)) (hb : ContDiff ℝ 3 (fun y ↦ b y t)) (x : ℝ) :
    dxR (varDerivA abKdvHamLag a b) x t =
      -(3 / 2 : ℝ) * (a x t + b x t) * (dxR a x t + dxR b x t) - dx3R b x t := by
  rw [dxR_def]; simp_rw [varDerivA_abKdvHamLag_eq]
  have hsq := (((diff0_of_contDiff3 ha x).hasDerivAt.fun_add
    (diff0_of_contDiff3 hb x).hasDerivAt).fun_pow 2).const_mul (-(3 / 4 : ℝ))
  have hb2 : HasDerivAt (fun y ↦ dxR (dxR b) y t) (dx3R b x t) x :=
    (diff2_of_contDiff3 hb x).hasDerivAt
  rw [(hsq.fun_sub hb2).deriv, dxR_def, dxR_def]; ring

/-- Hamilton's equation $a_t = \partial_x (\delta H / \delta b)$ is equivalent to the first Type I
AB-KdV equation. -/
theorem hamilton_eqA_iff_typeIKdv {a b : ℝ → ℝ → ℝ} {t : ℝ}
    (ha : ContDiff ℝ 3 (fun y ↦ a y t)) (hb : ContDiff ℝ 3 (fun y ↦ b y t)) (x : ℝ) :
    dtR a x t = dxR (varDerivB abKdvHamLag a b) x t ↔ typeIKdvResidualA a b x t = 0 := by
  rw [dxR_varDerivB_abKdvHamLag ha hb x, typeIKdvResidualA]
  constructor <;> intro h <;> linarith

/-- Hamilton's equation $b_t = \partial_x (\delta H / \delta a)$ is equivalent to the second Type I
AB-KdV equation. -/
theorem hamilton_eqB_iff_typeIKdv {a b : ℝ → ℝ → ℝ} {t : ℝ}
    (ha : ContDiff ℝ 3 (fun y ↦ a y t)) (hb : ContDiff ℝ 3 (fun y ↦ b y t)) (x : ℝ) :
    dtR b x t = dxR (varDerivA abKdvHamLag a b) x t ↔ typeIKdvResidualB a b x t = 0 := by
  rw [dxR_varDerivA_abKdvHamLag ha hb x, typeIKdvResidualB]
  constructor <;> intro h <;> linarith

/-! ### Travelling-wave AB-KdV equations and Sturm–Liouville reduction -/

/-- Travelling-wave AB-KdV ODE residual for component $A$. -/
def abKdvWaveResidualA (τ₁ τ₂ α : ℝ) (A B : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv (deriv (deriv A)) ζ +
    (4 * τ₁ / α ^ 2) * (A ζ + B ζ) * (τ₂ * deriv A ζ + deriv B ζ) - 4 * deriv A ζ

/-- Partner travelling-wave AB-KdV ODE residual for component $B$. -/
def abKdvWaveResidualB (τ₁ τ₂ α : ℝ) (A B : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv (deriv (deriv B)) ζ +
    (4 * τ₁ / α ^ 2) * (A ζ + B ζ) * (deriv A ζ + τ₂ * deriv B ζ) - 4 * deriv B ζ

/-- Swapping $A$ and $B$ exchanges `abKdvWaveResidualB` and `abKdvWaveResidualA`. -/
theorem abKdvWaveResidualB_eq_swap (τ₁ τ₂ α : ℝ) (A B : ℝ → ℝ) (ζ : ℝ) :
    abKdvWaveResidualB τ₁ τ₂ α A B ζ = abKdvWaveResidualA τ₁ τ₂ α B A ζ := by
  rw [abKdvWaveResidualB, abKdvWaveResidualA]; ring

private lemma abKdvGen_comp_waveCoord (τ₁ τ₂ α : ℝ) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (x t : ℝ) :
    dtR (fun y s ↦ A (waveCoord α y s)) x t +
      τ₁ * (A (waveCoord α x t) + B (waveCoord α x t)) *
        (τ₂ * dxR (fun y s ↦ A (waveCoord α y s)) x t +
          dxR (fun y s ↦ B (waveCoord α y s)) x t) +
      dx3R (fun y s ↦ A (waveCoord α y s)) x t =
      (α ^ 3 / 8) * abKdvWaveResidualA τ₁ τ₂ α A B (waveCoord α x t) := by
  rw [dtR_comp_waveCoord (diff0_of_contDiff3 hA), dxR_comp_waveCoord (diff0_of_contDiff3 hA),
    dxR_comp_waveCoord (diff0_of_contDiff3 hB), dx3R_comp_waveCoord hA, abKdvWaveResidualA]
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · field_simp [hα]; ring

/-- Travelling-wave reduction of the first Type I AB-KdV PDE ($\tau_1 = 3/2, \tau_2 = 1$). -/
theorem typeIKdvResidualA_comp_waveCoord (α : ℝ) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (x t : ℝ) :
    typeIKdvResidualA (fun y s ↦ A (waveCoord α y s)) (fun y s ↦ B (waveCoord α y s)) x t =
      (α ^ 3 / 8) * abKdvWaveResidualA (3 / 2) 1 α A B (waveCoord α x t) := by
  have h := abKdvGen_comp_waveCoord (3 / 2) 1 α hA hB x t; rw [typeIKdvResidualA]; linarith

/-- Travelling-wave reduction of the second Type I AB-KdV PDE ($\tau_1 = 3/2, \tau_2 = 1$). -/
theorem typeIKdvResidualB_comp_waveCoord (α : ℝ) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (x t : ℝ) :
    typeIKdvResidualB (fun y s ↦ A (waveCoord α y s)) (fun y s ↦ B (waveCoord α y s)) x t =
      (α ^ 3 / 8) * abKdvWaveResidualB (3 / 2) 1 α A B (waveCoord α x t) := by
  have h := abKdvGen_comp_waveCoord (3 / 2) 1 α hB hA x t
  rw [abKdvWaveResidualB_eq_swap, typeIKdvResidualB]; linarith

/-- Travelling-wave reduction of the first Type II AB-KdV PDE ($\tau_1 = 3/4, \tau_2 = 3$). -/
theorem typeIIKdvResidualA_comp_waveCoord (α : ℝ) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (x t : ℝ) :
    typeIIKdvResidualA (fun y s ↦ A (waveCoord α y s)) (fun y s ↦ B (waveCoord α y s)) x t =
      (α ^ 3 / 8) * abKdvWaveResidualA (3 / 4) 3 α A B (waveCoord α x t) := by
  have h := abKdvGen_comp_waveCoord (3 / 4) 3 α hA hB x t; rw [typeIIKdvResidualA]; linarith

/-- Travelling-wave reduction of the second Type II AB-KdV PDE ($\tau_1 = 3/4, \tau_2 = 3$). -/
theorem typeIIKdvResidualB_comp_waveCoord (α : ℝ) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (x t : ℝ) :
    typeIIKdvResidualB (fun y s ↦ A (waveCoord α y s)) (fun y s ↦ B (waveCoord α y s)) x t =
      (α ^ 3 / 8) * abKdvWaveResidualB (3 / 4) 3 α A B (waveCoord α x t) := by
  have h := abKdvGen_comp_waveCoord (3 / 4) 3 α hB hA x t
  rw [abKdvWaveResidualB_eq_swap, typeIIKdvResidualB]; linarith

/-- First-order linearized travelling-wave AB-KdV perturbation operator. -/
def abKdvLinWaveResidual (τ₁ τ₂ α : ℝ) (A B σ_A σ_B : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  (4 * τ₁ * (σ_A ζ + σ_B ζ) * (τ₂ * deriv A ζ + deriv B ζ)) / α ^ 2 +
    ((4 * τ₁ * τ₂ * (A ζ + B ζ)) / α ^ 2 - 4) * deriv σ_A ζ +
    (4 * τ₁ * (A ζ + B ζ) / α ^ 2) * deriv σ_B ζ +
    deriv (deriv (deriv σ_A)) ζ

/-- Exact quadratic expansion of `abKdvWaveResidualA` under $A \mapsto A + \varepsilon \sigma_A$,
$B \mapsto B + \varepsilon \sigma_B$. -/
theorem abKdvWaveResidualA_add_smul {τ₁ τ₂ α : ℝ} {A B σ_A σ_B : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B)
    (hσA : ContDiff ℝ 3 σ_A) (hσB : ContDiff ℝ 3 σ_B) (ε ζ : ℝ) :
    abKdvWaveResidualA τ₁ τ₂ α (fun z ↦ A z + ε * σ_A z) (fun z ↦ B z + ε * σ_B z) ζ =
      abKdvWaveResidualA τ₁ τ₂ α A B ζ +
        ε * abKdvLinWaveResidual τ₁ τ₂ α A B σ_A σ_B ζ +
        ε ^ 2 * ((4 * τ₁ / α ^ 2) * (σ_A ζ + σ_B ζ) * (τ₂ * deriv σ_A ζ + deriv σ_B ζ)) := by
  rw [abKdvWaveResidualA, abKdvWaveResidualA, abKdvLinWaveResidual,
    deriv_add_smul (diff0_of_contDiff3 hA) (diff0_of_contDiff3 hσA),
    deriv_add_smul (diff0_of_contDiff3 hB) (diff0_of_contDiff3 hσB),
    deriv3_add_smul hA hσA]
  ring

/-- Auxiliary Sturm–Liouville operator
$(\sigma_\zeta)_{\zeta\zeta} + \frac{8 \tau_1 (\tau_2 - 1)}{\alpha^2} U \sigma_\zeta -
4 \sigma_\zeta$. -/
def abKdvSturmLiouville (τ₁ τ₂ α : ℝ) (U σ : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv (deriv (deriv σ)) ζ + (8 * τ₁ * (τ₂ - 1) / α ^ 2) * U ζ * deriv σ ζ - 4 * deriv σ ζ

/-- Negating $\sigma$ negates `abKdvSturmLiouville`. -/
theorem abKdvSturmLiouville_neg (τ₁ τ₂ α : ℝ) (U σ : ℝ → ℝ) (ζ : ℝ) :
    abKdvSturmLiouville τ₁ τ₂ α U (fun z ↦ -σ z) ζ = -abKdvSturmLiouville τ₁ τ₂ α U σ ζ := by
  have h1 : deriv (fun z ↦ -σ z) = fun z ↦ -deriv σ z := funext fun _ ↦ deriv.fun_neg
  have h2 : deriv (deriv (fun z ↦ -σ z)) = fun z ↦ -deriv (deriv σ) z := by
    rw [h1]; exact funext fun _ ↦ deriv.fun_neg
  have h3 : deriv (deriv (deriv (fun z ↦ -σ z))) ζ = -deriv (deriv (deriv σ)) ζ := by
    rw [h2]; exact deriv.fun_neg
  rw [abKdvSturmLiouville, abKdvSturmLiouville, h3, h1]; ring

/-- For anti-$\mathcal{PT}$ perturbations $\sigma_B = -\sigma_A$ with $A + B = 2 U$,
`abKdvLinWaveResidual` reduces to `abKdvSturmLiouville`. -/
theorem abKdvLinWaveResidual_antiPT {τ₁ τ₂ α : ℝ} {A B U σ : ℝ → ℝ}
    (hAB : ∀ z, A z + B z = 2 * U z) (ζ : ℝ) :
    abKdvLinWaveResidual τ₁ τ₂ α A B σ (fun z ↦ -σ z) ζ =
      abKdvSturmLiouville τ₁ τ₂ α U σ ζ := by
  rw [abKdvLinWaveResidual, abKdvSturmLiouville, deriv.fun_neg, hAB ζ]; ring

/-- For anti-$\mathcal{PT}$ perturbations $\sigma_B = -\sigma$ with $A + B = 2 U$, the quadratic
term in $\nu$ vanishes identically in `abKdvWaveResidualA`. -/
theorem abKdvWaveResidualA_add_smul_antiPT {τ₁ τ₂ α : ℝ} {A B U σ : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (hσ : ContDiff ℝ 3 σ)
    (hAB : ∀ z, A z + B z = 2 * U z) (ν ζ : ℝ) :
    abKdvWaveResidualA τ₁ τ₂ α (fun z ↦ A z + ν * σ z) (fun z ↦ B z - ν * σ z) ζ =
      abKdvWaveResidualA τ₁ τ₂ α A B ζ + ν * abKdvSturmLiouville τ₁ τ₂ α U σ ζ := by
  have hsub : (fun z ↦ B z - ν * σ z) = fun z ↦ B z + ν * (-σ z) := by ext z; ring
  rw [hsub, abKdvWaveResidualA_add_smul hA hB hσ hσ.neg ν ζ, abKdvLinWaveResidual_antiPT hAB ζ]
  ring

/-- For anti-$\mathcal{PT}$ perturbations $\sigma_B = -\sigma$ with $A + B = 2 U$, the quadratic
term in $\nu$ vanishes identically in `abKdvWaveResidualB`. -/
theorem abKdvWaveResidualB_add_smul_antiPT {τ₁ τ₂ α : ℝ} {A B U σ : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (hσ : ContDiff ℝ 3 σ)
    (hAB : ∀ z, A z + B z = 2 * U z) (ν ζ : ℝ) :
    abKdvWaveResidualB τ₁ τ₂ α (fun z ↦ A z + ν * σ z) (fun z ↦ B z - ν * σ z) ζ =
      abKdvWaveResidualB τ₁ τ₂ α A B ζ - ν * abKdvSturmLiouville τ₁ τ₂ α U σ ζ := by
  rw [abKdvWaveResidualB_eq_swap, abKdvWaveResidualB_eq_swap]
  have h1 : (fun z ↦ B z - ν * σ z) = fun z ↦ B z + ν * (-σ z) := by ext z; ring
  have h2 : (fun z ↦ A z + ν * σ z) = fun z ↦ A z - ν * (-σ z) := by ext z; ring
  have hBA : ∀ z, B z + A z = 2 * U z := fun z ↦ by rw [add_comm, hAB z]
  rw [h1, h2, abKdvWaveResidualA_add_smul_antiPT hB hA hσ.neg hBA ν ζ, abKdvSturmLiouville_neg]
  ring

/-- On the diagonal $A = B = U$ with $\tau_1 (\tau_2 + 1) = 3$, `abKdvWaveResidualA` reduces to
`kdvWaveResidual`. -/
theorem abKdvWaveResidualA_diag_of_kdv {τ₁ τ₂ : ℝ} (hτ : τ₁ * (τ₂ + 1) = 3)
    (α : ℝ) (U : ℝ → ℝ) (ζ : ℝ) :
    abKdvWaveResidualA τ₁ τ₂ α U U ζ = kdvWaveResidual α U ζ := by
  rw [abKdvWaveResidualA, kdvWaveResidual_def]
  have hcoeff : (4 * τ₁ / α ^ 2) * (U ζ + U ζ) * (τ₂ * deriv U ζ + deriv U ζ) =
      (24 / α ^ 2) * U ζ * deriv U ζ := by
    calc (4 * τ₁ / α ^ 2) * (U ζ + U ζ) * (τ₂ * deriv U ζ + deriv U ζ)
        = (8 * (τ₁ * (τ₂ + 1)) / α ^ 2) * U ζ * deriv U ζ := by ring
      _ = (24 / α ^ 2) * U ζ * deriv U ζ := by rw [hτ]; ring
  rw [hcoeff]

/-! ### Section 3.1.1: Universal instability of the Type I AB-KdV system -/

/-- General Sturm–Liouville perturbation mode
$\sigma_a(\zeta) = c_3 + \frac{1}{2} (c_1 e^{2\zeta} - c_2 e^{-2\zeta})$ for Type I AB-KdV. -/
def typeIPertWave (c₁ c₂ c₃ ζ : ℝ) : ℝ :=
  c₃ + (c₁ * Real.exp (2 * ζ) - c₂ * Real.exp (-2 * ζ)) / 2

private lemma contDiff_typeIPertWave (c₁ c₂ c₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (typeIPertWave c₁ c₂ c₃) := by
  unfold typeIPertWave; fun_prop

/-- For Type I ($\tau_1 = 3/2, \tau_2 = 1$), `typeIPertWave c₁ c₂ c₃` solves `abKdvSturmLiouville`
for every potential $U$ and $\alpha \in \mathbb{R}$. -/
theorem abKdvSturmLiouville_typeIPertWave (α : ℝ) (U : ℝ → ℝ) (c₁ c₂ c₃ ζ : ℝ) :
    abKdvSturmLiouville (3 / 2) 1 α U (typeIPertWave c₁ c₂ c₃) ζ = 0 := by
  have heq : typeIPertWave c₁ c₂ c₃ =
      fun y ↦ c₃ + (c₁ / 2) * Real.exp (2 * y) + (-(c₂ / 2)) * Real.exp (-2 * y) := by
    ext y; rw [typeIPertWave]; ring
  rw [abKdvSturmLiouville, heq, deriv3_exp_comb, deriv_exp_comb]; ring

/-- Adding $\pm \nu \cdot \mathrm{typeIPertWave}$ to any $C^3$ travelling-wave Type I AB-KdV
solution yields a 3-parameter family of nonlinear Type I AB-KdV PDE solutions. -/
theorem typeIKdv_add_typeIPertWave {α : ℝ} {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B)
    (hsolA : ∀ ζ, abKdvWaveResidualA (3 / 2) 1 α A B ζ = 0)
    (hsolB : ∀ ζ, abKdvWaveResidualB (3 / 2) 1 α A B ζ = 0)
    (c₁ c₂ c₃ ν x t : ℝ) :
    typeIKdvResidualA
      (fun y s ↦ A (waveCoord α y s) + ν * typeIPertWave c₁ c₂ c₃ (waveCoord α y s))
      (fun y s ↦ B (waveCoord α y s) - ν * typeIPertWave c₁ c₂ c₃ (waveCoord α y s)) x t = 0 ∧
    typeIKdvResidualB
      (fun y s ↦ A (waveCoord α y s) + ν * typeIPertWave c₁ c₂ c₃ (waveCoord α y s))
      (fun y s ↦ B (waveCoord α y s) - ν * typeIPertWave c₁ c₂ c₃ (waveCoord α y s)) x t = 0 := by
  set σ := typeIPertWave c₁ c₂ c₃
  have hσ : ContDiff ℝ 3 σ := contDiff_typeIPertWave c₁ c₂ c₃
  have hAB : ∀ z, A z + B z = 2 * ((A z + B z) / 2) := fun z ↦ by ring
  have hA' : ContDiff ℝ 3 (fun z ↦ A z + ν * σ z) := hA.add (contDiff_const.mul hσ)
  have hB' : ContDiff ℝ 3 (fun z ↦ B z - ν * σ z) := hB.sub (contDiff_const.mul hσ)
  refine ⟨?_, ?_⟩
  · rw [typeIKdvResidualA_comp_waveCoord α hA' hB' x t,
      abKdvWaveResidualA_add_smul_antiPT hA hB hσ hAB ν (waveCoord α x t),
      hsolA _, abKdvSturmLiouville_typeIPertWave, mul_zero, add_zero, mul_zero]
  · rw [typeIKdvResidualB_comp_waveCoord α hA' hB' x t,
      abKdvWaveResidualB_add_smul_antiPT hA hB hσ hAB ν (waveCoord α x t),
      hsolB _, abKdvSturmLiouville_typeIPertWave, mul_zero, sub_zero, mul_zero]

/-- Whenever $(c_1, c_2) \neq (0, 0)$ and $\alpha \neq 0$, `|typeIPertWave c₁ c₂ c₃|` diverges
to $+\infty$ as $x \to \pm\infty$ and as $t \to \pm\infty$. -/
theorem tendsto_abs_typeIPertWave {c₁ c₂ c₃ α : ℝ} (hc : (c₁, c₂) ≠ (0, 0)) (hα : α ≠ 0) :
    (∀ t, Tendsto (fun x ↦ |typeIPertWave c₁ c₂ c₃ (waveCoord α x t)|) atTop atTop ∨
          Tendsto (fun x ↦ |typeIPertWave c₁ c₂ c₃ (waveCoord α x t)|) atBot atTop) ∧
    (∀ x, Tendsto (fun t ↦ |typeIPertWave c₁ c₂ c₃ (waveCoord α x t)|) atTop atTop ∨
          Tendsto (fun t ↦ |typeIPertWave c₁ c₂ c₃ (waveCoord α x t)|) atBot atTop) := by
  have ha : (c₁ / 2, -(c₂ / 2)) ≠ (0, 0) := by
    intro h; apply hc; ext <;> simp only [Prod.mk.injEq] at h ⊢ <;> linarith
  have hcomb := tendsto_abs_exp_combo_or (r := 2) (a₁ := c₁ / 2) (a₂ := -(c₂ / 2)) (c₃ := c₃)
    two_ne_zero ha
  have heq : (fun ζ ↦ |c₃ + (c₁ / 2) * Real.exp (2 * ζ) + -(c₂ / 2) * Real.exp (-2 * ζ)|) =
      fun ζ ↦ |typeIPertWave c₁ c₂ c₃ ζ| := by
    ext ζ; rw [typeIPertWave]; ring_nf
  rw [heq] at hcomb
  exact tendsto_waveCoord_or hα hcomb

/-- For $\mathcal{PT}$-symmetric perturbations $\sigma_B = \sigma_A$ around constant $A = B = c$
in Type I AB-KdV ($\alpha \neq 0$), `abKdvLinWaveResidual` reduces to
$\sigma''' - \frac{4(\alpha^2 - 6 c)}{\alpha^2} \sigma'$. -/
theorem abKdvLinWaveResidual_ptSymm_const {α : ℝ} (hα : α ≠ 0) (c : ℝ) (σ : ℝ → ℝ) (ζ : ℝ) :
    abKdvLinWaveResidual (3 / 2) 1 α (fun _ ↦ c) (fun _ ↦ c) σ σ ζ =
      deriv (deriv (deriv σ)) ζ - (4 * (α ^ 2 - 6 * c) / α ^ 2) * deriv σ ζ := by
  rw [abKdvLinWaveResidual, deriv_const ζ c]
  field_simp [hα]; ring

/-- Exponential $\mathcal{PT}$-symmetric perturbation mode around constant background $c$ for
Type I AB-KdV when $\alpha^2 > 6 c$. -/
def typeIPTSymmPertWave (α c c₁ c₂ c₃ ζ : ℝ) : ℝ :=
  c₃ + c₁ * Real.exp ((2 * Real.sqrt (α ^ 2 - 6 * c) / α) * ζ) +
    c₂ * Real.exp (-(2 * Real.sqrt (α ^ 2 - 6 * c) / α) * ζ)

/-- When $\alpha^2 > 6 c$ and $\alpha \neq 0$, `typeIPTSymmPertWave` solves the linearized
$\mathcal{PT}$-symmetric Type I AB-KdV equation around $A = B = c$. -/
theorem abKdvLinWaveResidual_typeIPTSymmPertWave {α c : ℝ} (hc : 6 * c < α ^ 2) (hα : α ≠ 0)
    (c₁ c₂ c₃ ζ : ℝ) :
    abKdvLinWaveResidual (3 / 2) 1 α (fun _ ↦ c) (fun _ ↦ c)
      (typeIPTSymmPertWave α c c₁ c₂ c₃) (typeIPTSymmPertWave α c c₁ c₂ c₃) ζ = 0 := by
  set κ := 2 * Real.sqrt (α ^ 2 - 6 * c) / α
  have heq : typeIPTSymmPertWave α c c₁ c₂ c₃ =
      fun y ↦ c₃ + c₁ * Real.exp (κ * y) + c₂ * Real.exp (-κ * y) := rfl
  have hκsq : κ ^ 2 = 4 * (α ^ 2 - 6 * c) / α ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [abKdvLinWaveResidual_ptSymm_const hα, heq, deriv3_exp_comb, deriv_exp_comb, hκsq, sub_self]

/-- When $\alpha^2 > 6 c$, $\alpha \neq 0$, and $(c_1, c_2) \neq (0, 0)$,
`|typeIPTSymmPertWave|` diverges exponentially to $+\infty$ as $x \to \pm\infty$ and
$t \to \pm\infty$. -/
theorem tendsto_abs_typeIPTSymmPertWave {α c c₁ c₂ c₃ : ℝ}
    (hcrit : 6 * c < α ^ 2) (hα : α ≠ 0) (hc : (c₁, c₂) ≠ (0, 0)) :
    (∀ t, Tendsto (fun x ↦ |typeIPTSymmPertWave α c c₁ c₂ c₃ (waveCoord α x t)|) atTop atTop ∨
          Tendsto (fun x ↦ |typeIPTSymmPertWave α c c₁ c₂ c₃ (waveCoord α x t)|) atBot atTop) ∧
    (∀ x, Tendsto (fun t ↦ |typeIPTSymmPertWave α c c₁ c₂ c₃ (waveCoord α x t)|) atTop atTop ∨
          Tendsto (fun t ↦ |typeIPTSymmPertWave α c c₁ c₂ c₃ (waveCoord α x t)|) atBot atTop) := by
  set κ := 2 * Real.sqrt (α ^ 2 - 6 * c) / α
  have hκ : κ ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne') hα
  exact tendsto_waveCoord_or hα (tendsto_abs_exp_combo_or (r := κ) hκ hc)

/-! ### Section 3.1.2: Type II orbital stability, critical transition, and kink solitons -/

/-- Subcritical oscillatory travelling-wave profile ($\alpha^2 < 3 c$) for Type II AB-KdV. -/
def typeIIConstOscWave (α c ν ζ : ℝ) : ℝ :=
  c + ν * (α / Real.sqrt (3 * c - α ^ 2)) * Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * ζ)

/-- Supercritical hyperbolic travelling-wave profile ($\alpha^2 > 3 c$) for Type II AB-KdV. -/
def typeIIConstHypWave (α c ν ζ : ℝ) : ℝ :=
  c + ν * (α / Real.sqrt (α ^ 2 - 3 * c)) * Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * ζ)

/-- Unified complex analytic travelling-wave formula for Type II AB-KdV around constant $c$. -/
def typeIIConstWaveC (α c ν ζ : ℝ) : ℂ :=
  (c : ℂ) + (ν : ℂ) * ((α : ℂ) / ((α ^ 2 - 3 * c : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) *
    Complex.sinh ((2 * ((α ^ 2 - 3 * c : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) / (α : ℂ)) * (ζ : ℂ))

/-- In the subcritical regime $\alpha^2 < 3 c$, `typeIIConstWaveC` equals `typeIIConstOscWave`. -/
theorem typeIIConstWaveC_eq_osc {α c : ℝ} (h : α ^ 2 < 3 * c) (ν ζ : ℝ) :
    typeIIConstWaveC α c ν ζ = (typeIIConstOscWave α c ν ζ : ℂ) := by
  have hcpow : ((α ^ 2 - 3 * c : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
      (Real.sqrt (3 * c - α ^ 2) : ℂ) * Complex.I := by
    rw [Complex.ofReal_cpow_of_nonpos (by linarith)]
    have hneg : -((α ^ 2 - 3 * c : ℝ) : ℂ) = ((3 * c - α ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hneg, ← Complex.ofReal_cpow (by linarith), ← Real.sqrt_eq_rpow]
    have hexp : Complex.exp (↑Real.pi * Complex.I * ↑(1 / 2 : ℝ)) = Complex.I := by
      convert Complex.exp_pi_div_two_mul_I using 2; push_cast; ring
    rw [hexp]
  set r := Real.sqrt (3 * c - α ^ 2)
  have harg : (2 * ((r : ℂ) * Complex.I) / (α : ℂ)) * (ζ : ℂ) =
      ((2 * r / α * ζ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hsin : Complex.sin ((2 * r / α * ζ : ℝ) : ℂ) =
      ((Real.sin (2 * r / α * ζ) : ℝ) : ℂ) := by rw [Complex.ofReal_sin]
  have hprod : ((α : ℂ) / ((r : ℂ) * Complex.I)) * (((Real.sin (2 * r / α * ζ) : ℝ) : ℂ) *
      Complex.I) = ((α / r * Real.sin (2 * r / α * ζ) : ℝ) : ℂ) := by
    calc ((α : ℂ) / ((r : ℂ) * Complex.I)) *
          (((Real.sin (2 * r / α * ζ) : ℝ) : ℂ) * Complex.I)
        = ((α : ℂ) / (r : ℂ)) * ((Real.sin (2 * r / α * ζ) : ℝ) : ℂ) *
            (Complex.I / Complex.I) := by ring
      _ = ((α : ℂ) / (r : ℂ)) * ((Real.sin (2 * r / α * ζ) : ℝ) : ℂ) * 1 := by
          rw [div_self Complex.I_ne_zero]
      _ = ((α / r * Real.sin (2 * r / α * ζ) : ℝ) : ℂ) := by push_cast; ring
  rw [typeIIConstWaveC, hcpow, harg, Complex.sinh_mul_I, hsin, mul_assoc (ν : ℂ), hprod,
    typeIIConstOscWave]
  push_cast; ring

/-- In the supercritical regime $3 c < \alpha^2$, `typeIIConstWaveC` equals `typeIIConstHypWave`.
-/
theorem typeIIConstWaveC_eq_hyp {α c : ℝ} (h : 3 * c < α ^ 2) (ν ζ : ℝ) :
    typeIIConstWaveC α c ν ζ = (typeIIConstHypWave α c ν ζ : ℂ) := by
  have hcpow : ((α ^ 2 - 3 * c : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
      (Real.sqrt (α ^ 2 - 3 * c) : ℂ) := by
    rw [← Complex.ofReal_cpow (by linarith), ← Real.sqrt_eq_rpow]
  rw [typeIIConstWaveC, typeIIConstHypWave, hcpow]
  set s := Real.sqrt (α ^ 2 - 3 * c)
  have harg : (2 * (s : ℂ) / (α : ℂ)) * (ζ : ℂ) = ((2 * s / α * ζ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, ← Complex.ofReal_sinh]
  push_cast; rfl

/-- `typeIIConstWaveC` is real-valued for all $\alpha, c, \nu, \zeta \in \mathbb{R}$. -/
theorem typeIIConstWaveC_im_eq_zero (α c ν ζ : ℝ) : (typeIIConstWaveC α c ν ζ).im = 0 := by
  rcases lt_trichotomy (α ^ 2) (3 * c) with hlt | heq | hgt
  · rw [typeIIConstWaveC_eq_osc hlt, Complex.ofReal_im]
  · simp [typeIIConstWaveC, sub_eq_zero.mpr heq]
  · rw [typeIIConstWaveC_eq_hyp hgt, Complex.ofReal_im]

private lemma abKdvSturmLiouville_osc_mode {α c : ℝ}
    (h : α ^ 2 < 3 * c) (hα : α ≠ 0) (ζ : ℝ) :
    abKdvSturmLiouville (3 / 4) 3 α (fun _ ↦ c)
      (fun z ↦ (α / Real.sqrt (3 * c - α ^ 2)) *
        Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * z)) ζ = 0 := by
  set r := Real.sqrt (3 * c - α ^ 2)
  set ω := 2 * r / α
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hd1 : deriv (fun y ↦ (α / r) * Real.sin (ω * y)) =
      fun z ↦ 2 * Real.cos (ω * z) := funext fun z ↦ by
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y)) (Real.cos (ω * z) * ω) z := by
      simpa using ((hasDerivAt_id z).const_mul ω).sin
    refine (hsin.const_mul (α / r)).deriv.trans ?_
    dsimp only [ω]; field_simp [hα, hr]
  have hd2 : deriv (deriv (fun y ↦ (α / r) * Real.sin (ω * y))) =
      fun z ↦ -(2 * ω) * Real.sin (ω * z) := by
    rw [hd1]; exact funext fun z ↦ by
      have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (ω * y)) (-Real.sin (ω * z) * ω) z := by
        simpa using ((hasDerivAt_id z).const_mul ω).cos
      exact (hcos.const_mul 2).deriv.trans (by ring)
  have hd3 : deriv (deriv (deriv (fun y ↦ (α / r) * Real.sin (ω * y)))) ζ =
      -(ω ^ 2) * (2 * Real.cos (ω * ζ)) := by
    rw [hd2]
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y)) (Real.cos (ω * ζ) * ω) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul ω).sin
    exact (hsin.const_mul (-(2 * ω))).deriv.trans (by ring)
  have hωsq : ω ^ 2 = 4 * (3 * c - α ^ 2) / α ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [abKdvSturmLiouville, hd3, hd1, hωsq]; field_simp [hα]; ring

private lemma abKdvSturmLiouville_hyp_mode {α c : ℝ}
    (h : 3 * c < α ^ 2) (hα : α ≠ 0) (ζ : ℝ) :
    abKdvSturmLiouville (3 / 4) 3 α (fun _ ↦ c)
      (fun z ↦ (α / Real.sqrt (α ^ 2 - 3 * c)) *
        Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * z)) ζ = 0 := by
  set s := Real.sqrt (α ^ 2 - 3 * c)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  set κ := 2 * s / α
  have heq : (fun z ↦ (α / s) * Real.sinh (κ * z)) =
      fun z ↦ 0 + (α / (2 * s)) * Real.exp (κ * z) + (-(α / (2 * s))) * Real.exp (-κ * z) := by
    ext z; rw [Real.sinh_eq]; dsimp only [κ]; field_simp; ring
  have hκsq : κ ^ 2 = 4 * (α ^ 2 - 3 * c) / α ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [abKdvSturmLiouville, heq, deriv3_exp_comb, deriv_exp_comb, hκsq]; field_simp [hα]; ring

private lemma typeIIKdv_constWave_sol {α c : ℝ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 3 σ) (hSL : ∀ ζ, abKdvSturmLiouville (3 / 4) 3 α (fun _ ↦ c) σ ζ = 0)
    (ν x t : ℝ) :
    typeIIKdvResidualA (fun y s ↦ c + ν * σ (waveCoord α y s))
      (fun y s ↦ c - ν * σ (waveCoord α y s)) x t = 0 ∧
    typeIIKdvResidualB (fun y s ↦ c + ν * σ (waveCoord α y s))
      (fun y s ↦ c - ν * σ (waveCoord α y s)) x t = 0 := by
  have hA : ContDiff ℝ 3 (fun z ↦ c + ν * σ z) := contDiff_const.add (contDiff_const.mul hσ)
  have hB : ContDiff ℝ 3 (fun z ↦ c - ν * σ z) := contDiff_const.sub (contDiff_const.mul hσ)
  have hAB : ∀ z : ℝ, (c : ℝ) + c = 2 * c := fun _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [typeIIKdvResidualA_comp_waveCoord α hA hB x t,
      abKdvWaveResidualA_add_smul_antiPT contDiff_const contDiff_const hσ hAB ν (waveCoord α x t),
      hSL _, mul_zero, add_zero]
    simp [abKdvWaveResidualA]
  · rw [typeIIKdvResidualB_comp_waveCoord α hA hB x t,
      abKdvWaveResidualB_add_smul_antiPT contDiff_const contDiff_const hσ hAB ν (waveCoord α x t),
      hSL _, mul_zero, sub_zero]
    simp [abKdvWaveResidualB]

/-- Subcritical oscillatory Type II AB-KdV field $a(x, t)$ ($\alpha^2 < 3 c$). -/
def typeIIConstOscA (α c ν x t : ℝ) : ℝ :=
  typeIIConstOscWave α c ν (waveCoord α x t)

/-- Subcritical oscillatory Type II AB-KdV partner field $b(x, t)$ ($\alpha^2 < 3 c$). -/
def typeIIConstOscB (α c ν x t : ℝ) : ℝ :=
  typeIIConstOscWave α c (-ν) (waveCoord α x t)

/-- Supercritical hyperbolic Type II AB-KdV field $a(x, t)$ ($\alpha^2 > 3 c$). -/
def typeIIConstHypA (α c ν x t : ℝ) : ℝ :=
  typeIIConstHypWave α c ν (waveCoord α x t)

/-- Supercritical hyperbolic Type II AB-KdV partner field $b(x, t)$ ($\alpha^2 > 3 c$). -/
def typeIIConstHypB (α c ν x t : ℝ) : ℝ :=
  typeIIConstHypWave α c (-ν) (waveCoord α x t)

/-- $\mathcal{PT}$-symmetry $b(x, t) = a(-x, -t)$ for `typeIIConstOscA` and `typeIIConstOscB`. -/
theorem typeIIConstOscB_eq_ptReflect (α c ν x t : ℝ) :
    typeIIConstOscB α c ν x t = typeIIConstOscA α c ν (-x) (-t) := by
  simp only [typeIIConstOscB, typeIIConstOscA, typeIIConstOscWave, waveCoord_neg, mul_neg,
    Real.sin_neg]; ring

/-- $\mathcal{PT}$-symmetry $b(x, t) = a(-x, -t)$ for `typeIIConstHypA` and `typeIIConstHypB`. -/
theorem typeIIConstHypB_eq_ptReflect (α c ν x t : ℝ) :
    typeIIConstHypB α c ν x t = typeIIConstHypA α c ν (-x) (-t) := by
  simp only [typeIIConstHypB, typeIIConstHypA, typeIIConstHypWave, waveCoord_neg, mul_neg,
    Real.sinh_neg]; ring

private lemma typeIIConstOsc_pair_eq (α c ν : ℝ) :
    typeIIConstOscA α c ν = (fun y s ↦ c + ν * ((α / Real.sqrt (3 * c - α ^ 2)) *
      Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * waveCoord α y s))) ∧
    typeIIConstOscB α c ν = (fun y s ↦ c - ν * ((α / Real.sqrt (3 * c - α ^ 2)) *
      Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * waveCoord α y s))) := by
  refine ⟨funext fun y ↦ funext fun s ↦ ?_, funext fun y ↦ funext fun s ↦ ?_⟩ <;>
    · simp only [typeIIConstOscA, typeIIConstOscB, typeIIConstOscWave]; ring

private lemma typeIIConstHyp_pair_eq (α c ν : ℝ) :
    typeIIConstHypA α c ν = (fun y s ↦ c + ν * ((α / Real.sqrt (α ^ 2 - 3 * c)) *
      Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * waveCoord α y s))) ∧
    typeIIConstHypB α c ν = (fun y s ↦ c - ν * ((α / Real.sqrt (α ^ 2 - 3 * c)) *
      Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * waveCoord α y s))) := by
  refine ⟨funext fun y ↦ funext fun s ↦ ?_, funext fun y ↦ funext fun s ↦ ?_⟩ <;>
    · simp only [typeIIConstHypA, typeIIConstHypB, typeIIConstHypWave]; ring

/-- In the subcritical regime $\alpha^2 < 3 c$ ($\alpha \neq 0$),
`(typeIIConstOscA, typeIIConstOscB)` solves the first Type II AB-KdV PDE. -/
theorem typeIIKdvResidualA_typeIIConstOsc {α c : ℝ} (h : α ^ 2 < 3 * c) (hα : α ≠ 0)
    (ν x t : ℝ) :
    typeIIKdvResidualA (typeIIConstOscA α c ν) (typeIIConstOscB α c ν) x t = 0 := by
  have hσ : ContDiff ℝ 3 (fun z : ℝ ↦ (α / Real.sqrt (3 * c - α ^ 2)) *
      Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * z)) := by fun_prop
  rw [(typeIIConstOsc_pair_eq α c ν).1, (typeIIConstOsc_pair_eq α c ν).2]
  exact (typeIIKdv_constWave_sol hσ (abKdvSturmLiouville_osc_mode h hα) ν x t).1

/-- In the subcritical regime $\alpha^2 < 3 c$ ($\alpha \neq 0$),
`(typeIIConstOscA, typeIIConstOscB)` solves the second Type II AB-KdV PDE. -/
theorem typeIIKdvResidualB_typeIIConstOsc {α c : ℝ} (h : α ^ 2 < 3 * c) (hα : α ≠ 0)
    (ν x t : ℝ) :
    typeIIKdvResidualB (typeIIConstOscA α c ν) (typeIIConstOscB α c ν) x t = 0 := by
  have hσ : ContDiff ℝ 3 (fun z : ℝ ↦ (α / Real.sqrt (3 * c - α ^ 2)) *
      Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * z)) := by fun_prop
  rw [(typeIIConstOsc_pair_eq α c ν).1, (typeIIConstOsc_pair_eq α c ν).2]
  exact (typeIIKdv_constWave_sol hσ (abKdvSturmLiouville_osc_mode h hα) ν x t).2

/-- In the supercritical regime $3 c < \alpha^2$ ($\alpha \neq 0$),
`(typeIIConstHypA, typeIIConstHypB)` solves the first Type II AB-KdV PDE. -/
theorem typeIIKdvResidualA_typeIIConstHyp {α c : ℝ} (h : 3 * c < α ^ 2) (hα : α ≠ 0)
    (ν x t : ℝ) :
    typeIIKdvResidualA (typeIIConstHypA α c ν) (typeIIConstHypB α c ν) x t = 0 := by
  have hσ : ContDiff ℝ 3 (fun z : ℝ ↦ (α / Real.sqrt (α ^ 2 - 3 * c)) *
      Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * z)) := by fun_prop
  rw [(typeIIConstHyp_pair_eq α c ν).1, (typeIIConstHyp_pair_eq α c ν).2]
  exact (typeIIKdv_constWave_sol hσ (abKdvSturmLiouville_hyp_mode h hα) ν x t).1

/-- In the supercritical regime $3 c < \alpha^2$ ($\alpha \neq 0$),
`(typeIIConstHypA, typeIIConstHypB)` solves the second Type II AB-KdV PDE. -/
theorem typeIIKdvResidualB_typeIIConstHyp {α c : ℝ} (h : 3 * c < α ^ 2) (hα : α ≠ 0)
    (ν x t : ℝ) :
    typeIIKdvResidualB (typeIIConstHypA α c ν) (typeIIConstHypB α c ν) x t = 0 := by
  have hσ : ContDiff ℝ 3 (fun z : ℝ ↦ (α / Real.sqrt (α ^ 2 - 3 * c)) *
      Real.sinh (2 * Real.sqrt (α ^ 2 - 3 * c) / α * z)) := by fun_prop
  rw [(typeIIConstHyp_pair_eq α c ν).1, (typeIIConstHyp_pair_eq α c ν).2]
  exact (typeIIKdv_constWave_sol hσ (abKdvSturmLiouville_hyp_mode h hα) ν x t).2

/-- Subcritical orbital stability bound $|a(x, t) - c| \le |\nu| |\alpha| / \sqrt{3 c - \alpha^2}$
for `typeIIConstOscA`. -/
theorem abs_typeIIConstOscA_sub_le {α c : ℝ} (h : α ^ 2 < 3 * c) (ν x t : ℝ) :
    |typeIIConstOscA α c ν x t - c| ≤ |ν| * |α| / Real.sqrt (3 * c - α ^ 2) := by
  have hr : 0 < Real.sqrt (3 * c - α ^ 2) := Real.sqrt_pos.mpr (by linarith)
  rw [typeIIConstOscA, typeIIConstOscWave, add_sub_cancel_left, abs_mul, abs_mul, abs_div,
    abs_of_pos hr]
  calc |ν| * (|α| / Real.sqrt (3 * c - α ^ 2)) *
        |Real.sin (2 * Real.sqrt (3 * c - α ^ 2) / α * waveCoord α x t)|
      ≤ |ν| * (|α| / Real.sqrt (3 * c - α ^ 2)) * 1 := by
        gcongr; exact Real.abs_sin_le_one _
    _ = |ν| * |α| / Real.sqrt (3 * c - α ^ 2) := by ring

/-- Subcritical orbital stability bound $|b(x, t) - c| \le |\nu| |\alpha| / \sqrt{3 c - \alpha^2}$
for `typeIIConstOscB`. -/
theorem abs_typeIIConstOscB_sub_le {α c : ℝ} (h : α ^ 2 < 3 * c) (ν x t : ℝ) :
    |typeIIConstOscB α c ν x t - c| ≤ |ν| * |α| / Real.sqrt (3 * c - α ^ 2) := by
  simpa [typeIIConstOscB, typeIIConstOscA, abs_neg] using abs_typeIIConstOscA_sub_le h (-ν) x t

/-- Spatial periodicity of `typeIIConstOscA` with period $2\pi / \sqrt{3 c - \alpha^2}$. -/
theorem typeIIConstOscA_periodic_x {α c : ℝ} (h : α ^ 2 < 3 * c) (hα : α ≠ 0) (ν x t : ℝ) :
    typeIIConstOscA α c ν (x + 2 * Real.pi / Real.sqrt (3 * c - α ^ 2)) t =
      typeIIConstOscA α c ν x t := by
  have hr : Real.sqrt (3 * c - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [typeIIConstOscA, typeIIConstOscA, typeIIConstOscWave, typeIIConstOscWave]
  have harg : 2 * Real.sqrt (3 * c - α ^ 2) / α *
      waveCoord α (x + 2 * Real.pi / Real.sqrt (3 * c - α ^ 2)) t =
      2 * Real.sqrt (3 * c - α ^ 2) / α * waveCoord α x t + 2 * Real.pi := by
    rw [waveCoord_def, waveCoord_def]; field_simp [hα, hr]; ring
  rw [harg, Real.sin_add_two_pi]

/-- Temporal periodicity of `typeIIConstOscA` with period
$2\pi / (\sqrt{3 c - \alpha^2} \alpha^2)$. -/
theorem typeIIConstOscA_periodic_t {α c : ℝ} (h : α ^ 2 < 3 * c) (hα : α ≠ 0) (ν x t : ℝ) :
    typeIIConstOscA α c ν x (t + 2 * Real.pi / (Real.sqrt (3 * c - α ^ 2) * α ^ 2)) =
      typeIIConstOscA α c ν x t := by
  have hr : Real.sqrt (3 * c - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [typeIIConstOscA, typeIIConstOscA, typeIIConstOscWave, typeIIConstOscWave]
  have harg : 2 * Real.sqrt (3 * c - α ^ 2) / α *
      waveCoord α x (t + 2 * Real.pi / (Real.sqrt (3 * c - α ^ 2) * α ^ 2)) =
      2 * Real.sqrt (3 * c - α ^ 2) / α * waveCoord α x t - 2 * Real.pi := by
    rw [waveCoord_def, waveCoord_def]; field_simp [hα, hr]; ring
  rw [harg, Real.sin_sub_two_pi]

/-- In the supercritical regime $3 c < \alpha^2$ ($\alpha \neq 0$, $\nu \neq 0$),
`|typeIIConstHypA|` diverges to $+\infty$ as $x \to \pm\infty$ and as $t \to \pm\infty$. -/
theorem tendsto_abs_typeIIConstHypA {α c ν : ℝ}
    (h : 3 * c < α ^ 2) (hα : α ≠ 0) (hν : ν ≠ 0) :
    (∀ t, Tendsto (fun x ↦ |typeIIConstHypA α c ν x t|) atTop atTop ∧
          Tendsto (fun x ↦ |typeIIConstHypA α c ν x t|) atBot atTop) ∧
    (∀ x, Tendsto (fun t ↦ |typeIIConstHypA α c ν x t|) atTop atTop ∧
          Tendsto (fun t ↦ |typeIIConstHypA α c ν x t|) atBot atTop) := by
  set s := Real.sqrt (α ^ 2 - 3 * c)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  set κ := 2 * s / α
  have hκ : κ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hs) hα
  set amp := ν * (α / s) / 2
  have hamp : amp ≠ 0 := div_ne_zero (mul_ne_zero hν (div_ne_zero hα hs)) two_ne_zero
  have heq : (fun ζ ↦ |c + amp * Real.exp (κ * ζ) + (-amp) * Real.exp (-κ * ζ)|) =
      fun ζ ↦ |typeIIConstHypWave α c ν ζ| := by
    ext ζ; rw [typeIIConstHypWave, Real.sinh_eq]; congr 1
    dsimp only [amp, κ, s]; field_simp; ring
  have h1d : Tendsto (fun ζ ↦ |typeIIConstHypWave α c ν ζ|) atTop atTop ∧
      Tendsto (fun ζ ↦ |typeIIConstHypWave α c ν ζ|) atBot atTop := by
    rw [← heq]
    rcases lt_or_gt_of_ne hκ with hκn | hκp
    · refine ⟨(tendsto_abs_exp_combo_atTop_of_pos (neg_pos.mpr hκn) (neg_ne_zero.mpr hamp)
        (a₂ := amp) (c₃ := c)).congr fun z ↦ by ring_nf,
        ((tendsto_abs_exp_combo_atTop_of_pos (neg_pos.mpr hκn) hamp (a₂ := -amp)
        (c₃ := c)).comp tendsto_neg_atBot_atTop).congr fun z ↦ by
          simp only [Function.comp_apply]; ring_nf⟩
    · refine ⟨tendsto_abs_exp_combo_atTop_of_pos hκp hamp,
        ((tendsto_abs_exp_combo_atTop_of_pos hκp (neg_ne_zero.mpr hamp) (a₂ := amp)
        (c₃ := c)).comp tendsto_neg_atBot_atTop).congr fun z ↦ by
          simp only [Function.comp_apply]; ring_nf⟩
  refine ⟨fun t ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ∀ x, waveCoord α x t = (α / 2) * x + -(α ^ 3 * t) / 2 := fun x ↦ by
      rw [waveCoord_def]; ring
    simp_rw [typeIIConstHypA, h1]
    rcases tendsto_affine_both (p := α / 2) (q := -(α ^ 3 * t) / 2)
      (div_ne_zero hα two_ne_zero) with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · exact ⟨h1d.1.comp ht, h1d.2.comp hb⟩
    · exact ⟨h1d.2.comp ht, h1d.1.comp hb⟩
  · have h1 : ∀ t, waveCoord α x t = (-(α ^ 3 / 2)) * t + α * x / 2 := fun t ↦ by
      rw [waveCoord_def]; ring
    simp_rw [typeIIConstHypA, h1]
    rcases tendsto_affine_both (p := -(α ^ 3 / 2)) (q := α * x / 2)
      (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 hα) two_ne_zero)) with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · exact ⟨h1d.1.comp ht, h1d.2.comp hb⟩
    · exact ⟨h1d.2.comp ht, h1d.1.comp hb⟩

/-- At the critical parameter threshold $\alpha^2 = 3 c$ ($\alpha \neq 0$), the linear mode
$\sigma(\zeta) = 2 \zeta$ solves `abKdvSturmLiouville (3 / 4) 3 α (fun _ ↦ c)`. -/
theorem abKdvSturmLiouville_typeIIConstCrit {α c : ℝ} (h : α ^ 2 = 3 * c) (hα : α ≠ 0)
    (ζ : ℝ) :
    abKdvSturmLiouville (3 / 4) 3 α (fun _ ↦ c) (fun z ↦ 2 * z) ζ = 0 := by
  have hd1 : deriv (fun z : ℝ ↦ 2 * z) = fun _ ↦ 2 := by ext z; simp
  have hd2 : deriv (deriv (fun z : ℝ ↦ 2 * z)) = fun _ ↦ 0 := by
    rw [hd1]; exact funext fun z ↦ deriv_const z 2
  have hd3 : deriv (deriv (deriv (fun z : ℝ ↦ 2 * z))) ζ = 0 := by
    rw [hd2]; exact deriv_const ζ 0
  rw [abKdvSturmLiouville, hd3, hd1]
  have hc : c = α ^ 2 / 3 := by linarith
  rw [hc]; field_simp [hα]; ring

/-- The kink profile $\sigma_a(\zeta) = \tanh \zeta$ solves `abKdvSturmLiouville (3 / 4) 3 α` for
$U(\zeta) = (\alpha^2 / 2) \mathrm{sech}^2 \zeta$ whenever $\alpha \neq 0$. -/
theorem abKdvSturmLiouville_tanh {α : ℝ} (hα : α ≠ 0) (ζ : ℝ) :
    abKdvSturmLiouville (3 / 4) 3 α (fun z ↦ (α ^ 2 / 2) * Real.sech z ^ 2) Real.tanh ζ = 0 := by
  have hd1 : deriv Real.tanh = fun z ↦ Real.sech z ^ 2 := funext fun z ↦ by
    rw [Real.deriv_tanh, Real.sech_def, one_div, inv_pow]
  have hd2 : deriv (deriv Real.tanh) = fun z ↦ -2 * Real.sech z ^ 2 * Real.tanh z := by
    rw [hd1]; exact funext fun z ↦ by rw [((Real.hasDerivAt_sech z).fun_pow 2).deriv]; ring
  have hd3 : deriv (deriv (deriv Real.tanh)) ζ = 4 * Real.sech ζ ^ 2 - 6 * Real.sech ζ ^ 4 := by
    rw [hd2]
    have hd := (((Real.hasDerivAt_sech ζ).fun_pow 2).const_mul (-2)).fun_mul
      (Real.hasDerivAt_tanh ζ)
    rw [hd.deriv]
    have hsq : Real.tanh ζ ^ 2 = 1 - Real.sech ζ ^ 2 := by
      linarith [Real.one_sub_tanh_sq_eq_sech_sq ζ]
    have hc : 1 / Real.cosh ζ ^ 2 = Real.sech ζ ^ 2 := by rw [Real.sech_def, one_div, inv_pow]
    rw [hc]
    calc (-2 * (2 * Real.sech ζ ^ 1 * (-Real.sech ζ * Real.tanh ζ))) * Real.tanh ζ +
          (-2 * Real.sech ζ ^ 2) * Real.sech ζ ^ 2
        = 4 * Real.sech ζ ^ 2 * Real.tanh ζ ^ 2 - 2 * Real.sech ζ ^ 4 := by ring
      _ = 4 * Real.sech ζ ^ 2 * (1 - Real.sech ζ ^ 2) - 2 * Real.sech ζ ^ 4 := by rw [hsq]
      _ = 4 * Real.sech ζ ^ 2 - 6 * Real.sech ζ ^ 4 := by ring
  rw [abKdvSturmLiouville, hd3, hd1]; field_simp [hα]; ring

/-- Kink-soliton component $a(x, t) = u_0(x, t) + \nu \tanh((\alpha x - \alpha^3 t) / 2)$
for Type II AB-KdV. -/
def typeIIKinkA (α ν x t : ℝ) : ℝ :=
  kdvOneSoliton α x t + ν * Real.tanh (waveCoord α x t)

/-- Kink-soliton component $b(x, t) = u_0(x, t) - \nu \tanh((\alpha x - \alpha^3 t) / 2)$
for Type II AB-KdV. -/
def typeIIKinkB (α ν x t : ℝ) : ℝ :=
  kdvOneSoliton α x t - ν * Real.tanh (waveCoord α x t)

/-- $\mathcal{PT}$-symmetry $b(x, t) = a(-x, -t)$ for the kink-soliton Type II AB-KdV solution. -/
theorem typeIIKinkB_eq_ptReflect (α ν x t : ℝ) :
    typeIIKinkB α ν x t = typeIIKinkA α ν (-x) (-t) := by
  simp only [typeIIKinkB, typeIIKinkA, kdvOneSoliton_neg, waveCoord_neg, Real.tanh_neg]; ring

private lemma typeIIKink_wave_sol {α : ℝ} (hα : α ≠ 0) (ν ζ : ℝ) :
    abKdvWaveResidualA (3 / 4) 3 α
      (fun z ↦ (α ^ 2 / 2) * Real.sech z ^ 2 + ν * Real.tanh z)
      (fun z ↦ (α ^ 2 / 2) * Real.sech z ^ 2 - ν * Real.tanh z) ζ = 0 ∧
    abKdvWaveResidualB (3 / 4) 3 α
      (fun z ↦ (α ^ 2 / 2) * Real.sech z ^ 2 + ν * Real.tanh z)
      (fun z ↦ (α ^ 2 / 2) * Real.sech z ^ 2 - ν * Real.tanh z) ζ = 0 := by
  set U : ℝ → ℝ := fun z ↦ (α ^ 2 / 2) * Real.sech z ^ 2
  have hU : ContDiff ℝ 3 U := contDiff_const.mul contDiff_sech_sq
  have hAB : ∀ z, U z + U z = 2 * U z := fun z ↦ by ring
  have hdiagA : abKdvWaveResidualA (3 / 4) 3 α U U ζ = 0 := by
    rw [abKdvWaveResidualA_diag_of_kdv (by norm_num) α U ζ, kdvWaveResidual_sech_sq hα ζ]
  have hdiagB : abKdvWaveResidualB (3 / 4) 3 α U U ζ = 0 := by
    rw [abKdvWaveResidualB_eq_swap]; exact hdiagA
  refine ⟨?_, ?_⟩
  · rw [abKdvWaveResidualA_add_smul_antiPT hU hU Real.contDiff_tanh hAB ν ζ, hdiagA,
      abKdvSturmLiouville_tanh hα ζ, mul_zero, add_zero]
  · rw [abKdvWaveResidualB_add_smul_antiPT hU hU Real.contDiff_tanh hAB ν ζ, hdiagB,
      abKdvSturmLiouville_tanh hα ζ, mul_zero, sub_zero]

/-- `(typeIIKinkA α ν, typeIIKinkB α ν)` solves the first full nonlinear Type II AB-KdV PDE
for all $\alpha, \nu \in \mathbb{R}$. -/
theorem typeIIKdvResidualA_typeIIKink (α ν x t : ℝ) :
    typeIIKdvResidualA (typeIIKinkA α ν) (typeIIKinkB α ν) x t = 0 := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [typeIIKdvResidualA, typeIIKinkA, typeIIKinkB, kdvOneSoliton_def, dxR_def, dtR_def,
      dx3R_def]
  · have hA : ContDiff ℝ 3 (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2 + ν * Real.tanh z) :=
      (contDiff_const.mul contDiff_sech_sq).add (contDiff_const.mul Real.contDiff_tanh)
    have hB : ContDiff ℝ 3 (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2 - ν * Real.tanh z) :=
      (contDiff_const.mul contDiff_sech_sq).sub (contDiff_const.mul Real.contDiff_tanh)
    change typeIIKdvResidualA
      (fun y s ↦ (α ^ 2 / 2) * Real.sech (waveCoord α y s) ^ 2 + ν * Real.tanh (waveCoord α y s))
      (fun y s ↦ (α ^ 2 / 2) * Real.sech (waveCoord α y s) ^ 2 - ν * Real.tanh (waveCoord α y s))
      x t = 0
    rw [typeIIKdvResidualA_comp_waveCoord α hA hB x t,
      (typeIIKink_wave_sol hα ν (waveCoord α x t)).1, mul_zero]

/-- `(typeIIKinkA α ν, typeIIKinkB α ν)` solves the second full nonlinear Type II AB-KdV PDE
for all $\alpha, \nu \in \mathbb{R}$. -/
theorem typeIIKdvResidualB_typeIIKink (α ν x t : ℝ) :
    typeIIKdvResidualB (typeIIKinkA α ν) (typeIIKinkB α ν) x t = 0 := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [typeIIKdvResidualB, typeIIKinkA, typeIIKinkB, kdvOneSoliton_def, dxR_def, dtR_def,
      dx3R_def]
  · have hA : ContDiff ℝ 3 (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2 + ν * Real.tanh z) :=
      (contDiff_const.mul contDiff_sech_sq).add (contDiff_const.mul Real.contDiff_tanh)
    have hB : ContDiff ℝ 3 (fun z : ℝ ↦ (α ^ 2 / 2) * Real.sech z ^ 2 - ν * Real.tanh z) :=
      (contDiff_const.mul contDiff_sech_sq).sub (contDiff_const.mul Real.contDiff_tanh)
    change typeIIKdvResidualB
      (fun y s ↦ (α ^ 2 / 2) * Real.sech (waveCoord α y s) ^ 2 + ν * Real.tanh (waveCoord α y s))
      (fun y s ↦ (α ^ 2 / 2) * Real.sech (waveCoord α y s) ^ 2 - ν * Real.tanh (waveCoord α y s))
      x t = 0
    rw [typeIIKdvResidualB_comp_waveCoord α hA hB x t,
      (typeIIKink_wave_sol hα ν (waveCoord α x t)).2, mul_zero]

private lemma tendsto_waveCoord_atTop_x {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Tendsto (fun x ↦ waveCoord α x t) atTop atTop := by
  have h : (fun x ↦ waveCoord α x t) = fun x ↦ (α / 2) * x + -(α ^ 3 * t) / 2 := by
    ext x; rw [waveCoord_def]; ring
  rw [h]
  exact ((tendsto_const_mul_atTop_of_pos (div_pos hα two_pos)).mpr tendsto_id).atTop_add
    tendsto_const_nhds

private lemma tendsto_waveCoord_atBot_x {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Tendsto (fun x ↦ waveCoord α x t) atBot atBot := by
  have h : (fun x ↦ waveCoord α x t) = fun x ↦ (α / 2) * x + -(α ^ 3 * t) / 2 := by
    ext x; rw [waveCoord_def]; ring
  rw [h]
  exact ((tendsto_const_mul_atBot_of_pos (div_pos hα two_pos)).mpr tendsto_id).atBot_add
    tendsto_const_nhds

/-- Asymptotic kink limit $\lim_{x \to +\infty} a(x, t) = \nu$ for `typeIIKinkA` ($\alpha > 0$). -/
theorem tendsto_typeIIKinkA_atTop_x {α : ℝ} (hα : 0 < α) (ν t : ℝ) :
    Tendsto (fun x ↦ typeIIKinkA α ν x t) atTop (𝓝 ν) := by
  have hz := tendsto_waveCoord_atTop_x hα t
  have hsol : Tendsto (fun x ↦ kdvOneSoliton α x t) atTop (𝓝 0) := by
    simpa [kdvOneSoliton_def] using
      (((Real.tendsto_sech_atTop.comp hz).pow 2).const_mul (α ^ 2 / 2))
  simpa [typeIIKinkA] using hsol.add (by simpa using (Real.tendsto_tanh_atTop.comp hz).const_mul ν)

/-- Asymptotic kink limit $\lim_{x \to -\infty} a(x, t) = -\nu$ for `typeIIKinkA` ($\alpha > 0$).
-/
theorem tendsto_typeIIKinkA_atBot_x {α : ℝ} (hα : 0 < α) (ν t : ℝ) :
    Tendsto (fun x ↦ typeIIKinkA α ν x t) atBot (𝓝 (-ν)) := by
  have hz := tendsto_waveCoord_atBot_x hα t
  have hsol : Tendsto (fun x ↦ kdvOneSoliton α x t) atBot (𝓝 0) := by
    simpa [kdvOneSoliton_def] using
      (((Real.tendsto_sech_atBot.comp hz).pow 2).const_mul (α ^ 2 / 2))
  simpa [typeIIKinkA] using hsol.add (by simpa using (Real.tendsto_tanh_atBot.comp hz).const_mul ν)

/-- Asymptotic anti-kink limit $\lim_{x \to +\infty} b(x, t) = -\nu$ for `typeIIKinkB`
($\alpha > 0$). -/
theorem tendsto_typeIIKinkB_atTop_x {α : ℝ} (hα : 0 < α) (ν t : ℝ) :
    Tendsto (fun x ↦ typeIIKinkB α ν x t) atTop (𝓝 (-ν)) := by
  have hz := tendsto_waveCoord_atTop_x hα t
  have hsol : Tendsto (fun x ↦ kdvOneSoliton α x t) atTop (𝓝 0) := by
    simpa [kdvOneSoliton_def] using
      (((Real.tendsto_sech_atTop.comp hz).pow 2).const_mul (α ^ 2 / 2))
  have htanh : Tendsto (fun x ↦ ν * Real.tanh (waveCoord α x t)) atTop (𝓝 ν) := by
    simpa using (Real.tendsto_tanh_atTop.comp hz).const_mul ν
  simpa [typeIIKinkB] using hsol.sub htanh

/-- Asymptotic anti-kink limit $\lim_{x \to -\infty} b(x, t) = \nu$ for `typeIIKinkB`
($\alpha > 0$). -/
theorem tendsto_typeIIKinkB_atBot_x {α : ℝ} (hα : 0 < α) (ν t : ℝ) :
    Tendsto (fun x ↦ typeIIKinkB α ν x t) atBot (𝓝 ν) := by
  have hz := tendsto_waveCoord_atBot_x hα t
  have hsol : Tendsto (fun x ↦ kdvOneSoliton α x t) atBot (𝓝 0) := by
    simpa [kdvOneSoliton_def] using
      (((Real.tendsto_sech_atBot.comp hz).pow 2).const_mul (α ^ 2 / 2))
  have htanh : Tendsto (fun x ↦ ν * Real.tanh (waveCoord α x t)) atBot (𝓝 (-ν)) := by
    simpa using (Real.tendsto_tanh_atBot.comp hz).const_mul ν
  have hres := hsol.sub htanh
  rw [sub_neg_eq_add, zero_add] at hres
  exact hres

end Papers.arxiv_2112_12206

end
