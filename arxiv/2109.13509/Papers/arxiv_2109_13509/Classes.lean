module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Ahuja, Asena Çetinkaya, Naveen Kumar
   Jain, "Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevič functions",
   arXiv:2109.13509 (v1), https://arxiv.org/abs/2109.13509. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExt
public import PaperLib.Analysis.UnivalentFunctions.PinchukPadmanabhan
public import Papers.arxiv_2109_13509.Operators

import PaperLib.Analysis.UnivalentFunctions.PrincipalPower
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Generalized Mittag-Leffler Bazilevič Function Class and Preliminary Lemmas

Formalizes Definition 1.2 ($\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$),
Examples 1.4 and 1.6 (Noor and Chen subclasses), Lemma 1.1 (Padmanabhan–Parvatham representation
with corrected $(2\pi)^{-1}$ prefactor and universal $1/2$-prefactor disproof), Lemma 1.7 (Miller
differential inequality), Lemma 1.8 (Ponnusamy differential subordination), a $k = 4$ zero-crossing
counterexample for Example 1.4, and joint non-vacuity on `Metric.ball (0 : ℂ) 1`, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_13509.mittagLefflerBazilevicExpr`,
  `Papers.arxiv_2109_13509.InMittagLefflerBazilevic`: generalized Mittag-Leffler Bazilevič
  differential expression and function class $\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,
  \vartheta,\rho)$.
- `Papers.arxiv_2109_13509.noorClass`, `Papers.arxiv_2109_13509.example_1_4`,
  `Papers.arxiv_2109_13509.example_1_4_two`,
  `Papers.arxiv_2109_13509.errata_4_example_1_4_counterexample`: Noor's class
  $\mathcal{M}^\gamma(k,\vartheta,\rho)$, equivalence at $m = 0$, $\lambda = 1$, $\alpha = 0$,
  $\beta = 1$, and $k = 4$ zero-crossing counterexample.
- `Papers.arxiv_2109_13509.chenClass`, `Papers.arxiv_2109_13509.example_1_6`: Chen's class
  $\mathcal{M}(\rho)$ and equivalence at $m = 0$, $\lambda = 1$, $\alpha = 0$, $\beta = 1$,
  $\gamma = 0$, $\vartheta = 1$, $k = 2$.
- `Papers.arxiv_2109_13509.padmanabhan_parvatham_lemma_1_1`,
  `Papers.arxiv_2109_13509.errata_2_padmanabhan_prefactor_counterexample`,
  `Papers.arxiv_2109_13509.errata_2_padmanabhan_prefactor_witness`: Padmanabhan–Parvatham
  Stieltjes representation and $1/2$-prefactor counterexample and witness.
- `Papers.arxiv_2109_13509.miller_lemma_1_7`, `Papers.arxiv_2109_13509.ponnusamy_lemma_1_8`:
  Miller and Ponnusamy differential subordination lemmas.
- `Papers.arxiv_2109_13509.nonvacuity_witness_def_1_2`: joint non-vacuity witness.

## Source correspondence

In `main.tex` (`arXiv:2109.13509v1`, Section 1, lines 131–194):
- Lemma 1.1 (lines 131–139): `padmanabhan_parvatham_lemma_1_1`.
- Definition 1.2 (Eq. (1.9), lines 152–157):
  `mittagLefflerBazilevicExpr`, `InMittagLefflerBazilevic`.
- Example 1.4 (lines 160–164): `noorClass`, `example_1_4`, `example_1_4_two`.
- Example 1.6 (lines 169–172): `chenClass`, `example_1_6`.
- Lemma 1.7 (lines 180–188): `miller_lemma_1_7`.
- Lemma 1.8 (lines 189–194): `ponnusamy_lemma_1_8`.

## Formalization notes

- In Lemma 1.1 (lines 131–138 of `main.tex`), the Padmanabhan–
  Parvatham representation writes $\frac{1}{2}$ instead of $\frac{1}{2\pi}$ before the Stieltjes
  integral, yielding $\pi \neq 1 = p(0)$ at $z = 0$ for every pair $(\mu_1, \mu_2)$ of net mass
  $2\pi$ (`errata_2_padmanabhan_prefactor_counterexample`, witnessed at $k = 2$, $\rho = 0$ by
  `errata_2_padmanabhan_prefactor_witness`).
- In Example 1.4 (lines 160–164), for $k > 2$ (e.g., $k = 4$, $\gamma = 1$, $\vartheta = 1$,
  $\rho = 0$), a function $f \in \mathcal{M}^{0,1}_{1,0,1}(4,1,0)$ can vanish at a nonzero point
  in $\mathbb{D}$ while $f'(z_0) \neq 0$, giving a pole in $z f'(z) / f(z)$
  (`errata_4_example_1_4_counterexample`).
-/

public section

namespace Papers.arxiv_2109_13509

open Complex Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### Generalized Mittag-Leffler Bazilevič Expression and Class (Definition 1.2) -/

/-- Differential combination defining the class
$\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def mittagLefflerBazilevicExpr (m : ℕ) (lam : ℝ) (α β γ : ℂ) (ϑ : ℝ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - γ) * dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ) +
    γ * dslope (mittagLefflerOp (m + 1) lam α β f) 0 z *
      dslope (mittagLefflerOp m lam α β f) 0 z ^ ((ϑ - 1 : ℝ) : ℂ)

/-- Unapplied definitional equation for `mittagLefflerBazilevicExpr`. -/
theorem mittagLefflerBazilevicExpr_def (m : ℕ) (lam : ℝ) (α β γ : ℂ) (ϑ : ℝ) (f : ℂ → ℂ) :
    mittagLefflerBazilevicExpr m lam α β γ ϑ f = fun z ↦
      (1 - γ) * dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ) +
        γ * dslope (mittagLefflerOp (m + 1) lam α β f) 0 z *
          dslope (mittagLefflerOp m lam α β f) 0 z ^ ((ϑ - 1 : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation formula for `mittagLefflerBazilevicExpr`. -/
@[simp, grind =]
theorem mittagLefflerBazilevicExpr_apply (m : ℕ) (lam : ℝ) (α β γ : ℂ) (ϑ : ℝ) (f : ℂ → ℂ)
    (z : ℂ) :
    mittagLefflerBazilevicExpr m lam α β γ ϑ f z =
      (1 - γ) * dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ) +
        γ * dslope (mittagLefflerOp (m + 1) lam α β f) 0 z *
          dslope (mittagLefflerOp m lam α β f) 0 z ^ ((ϑ - 1 : ℝ) : ℂ) := by rfl

/-- Away from `0`, `mittagLefflerBazilevicExpr` equals the raw quotient form of Eq. (1.9)
whenever `0 < α.re ∨ α = 0` and `f` is holomorphic on `Metric.ball 0 1`. -/
theorem mittagLefflerBazilevicExpr_of_ne_zero (m : ℕ) (lam : ℝ) (α β γ : ℂ) (ϑ : ℝ)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    mittagLefflerBazilevicExpr m lam α β γ ϑ f z =
      (1 - γ) * (mittagLefflerOp m lam α β f z / z) ^ (ϑ : ℂ) +
        γ * (mittagLefflerOp (m + 1) lam α β f z / z) *
          (mittagLefflerOp m lam α β f z / z) ^ ((ϑ - 1 : ℝ) : ℂ) := by
  simp only [mittagLefflerBazilevicExpr_apply, dslope_of_ne _ hz, slope_def_field,
    mittagLefflerOp_zero_arg, sub_zero]

/-- At the origin, `mittagLefflerBazilevicExpr` evaluates to `1` for $f \in \mathcal{A}$ when
`0 < α.re ∨ α = 0` and `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`. -/
theorem mittagLefflerBazilevicExpr_zero (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (γ : ℂ) (ϑ : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    mittagLefflerBazilevicExpr m lam α β γ ϑ f 0 = 1 := by
  have hm := isNormalizedAnalytic_mittagLefflerOp m lam hα hβ hf
  have hm1 := isNormalizedAnalytic_mittagLefflerOp (m + 1) lam hα hβ hf
  rw [mittagLefflerBazilevicExpr_apply, hm.dslope_zero, hm1.dslope_zero, Complex.one_cpow,
    Complex.one_cpow]
  ring

/-- Congruence of `mittagLefflerBazilevicExpr` for functions agreeing on `Metric.ball 0 1`. -/
theorem mittagLefflerBazilevicExpr_eqOn (m : ℕ) (lam : ℝ) (α β γ : ℂ) (ϑ : ℝ)
    {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (mittagLefflerBazilevicExpr m lam α β γ ϑ f₁)
      (mittagLefflerBazilevicExpr m lam α β γ ϑ f₂) (Metric.ball 0 1) := fun z _ ↦ by
  have h0 := mittagLefflerOp_congr m lam α β heq
  have h1 := mittagLefflerOp_congr (m + 1) lam α β heq
  simp only [mittagLefflerBazilevicExpr_apply, h0, h1]

/-- Recurrence expansion of `mittagLefflerBazilevicExpr` in terms of `g = dslope (E^m f) 0` and
`z * deriv g z`. -/
theorem mittagLefflerBazilevicExpr_eq_dslope_recurrence (m : ℕ) (lam : ℝ) {α β : ℂ}
    (hα : 0 < α.re ∨ α = 0) (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (γ : ℂ) (ϑ : ℝ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mittagLefflerBazilevicExpr m lam α β γ ϑ f z =
      let g := dslope (mittagLefflerOp m lam α β f) 0
      (1 - γ) * g z ^ (ϑ : ℂ) + γ * (g z + (lam : ℂ) * z * deriv g z) *
        g z ^ ((ϑ - 1 : ℝ) : ℂ) := by
  dsimp only
  rw [mittagLefflerBazilevicExpr_apply, dslope_mittagLefflerOp_succ m lam hα hβ hf hz]
  ring_nf

/-- Generalized Mittag-Leffler Bazilevič class
$\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$ (Definition 1.2). -/
def InMittagLefflerBazilevic (m : ℕ) (lam : ℝ) (α β γ : ℂ) (k ϑ ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    Complex.IsPinchukPadmanabhan k ρ (mittagLefflerBazilevicExpr m lam α β γ ϑ f)

/-- Unapplied definitional unfolding of `InMittagLefflerBazilevic`. -/
theorem inMittagLefflerBazilevic_def (m : ℕ) (lam : ℝ) (α β γ : ℂ) (k ϑ ρ : ℝ) (f : ℂ → ℂ) :
    InMittagLefflerBazilevic m lam α β γ k ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        Complex.IsPinchukPadmanabhan k ρ (mittagLefflerBazilevicExpr m lam α β γ ϑ f) := by
  rw [InMittagLefflerBazilevic]

/-- Characterization of `InMittagLefflerBazilevic`. -/
@[simp, grind =]
theorem inMittagLefflerBazilevic_iff (m : ℕ) (lam : ℝ) (α β γ : ℂ) (k ϑ ρ : ℝ) (f : ℂ → ℂ) :
    InMittagLefflerBazilevic m lam α β γ k ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        Complex.IsPinchukPadmanabhan k ρ (mittagLefflerBazilevicExpr m lam α β γ ϑ f) :=
  inMittagLefflerBazilevic_def m lam α β γ k ϑ ρ f

/-- Normalization projection `IsNormalizedAnalytic f` from `InMittagLefflerBazilevic`. -/
theorem InMittagLefflerBazilevic.isNormalizedAnalytic {m : ℕ} {lam : ℝ} {α β γ : ℂ}
    {k ϑ ρ : ℝ} {f : ℂ → ℂ} (hf : InMittagLefflerBazilevic m lam α β γ k ϑ ρ f) :
    IsNormalizedAnalytic f := hf.1

/-- Pinchuk–Padmanabhan projection from `InMittagLefflerBazilevic`. -/
theorem InMittagLefflerBazilevic.isPinchukPadmanabhan {m : ℕ} {lam : ℝ} {α β γ : ℂ}
    {k ϑ ρ : ℝ} {f : ℂ → ℂ} (hf : InMittagLefflerBazilevic m lam α β γ k ϑ ρ f) :
    Complex.IsPinchukPadmanabhan k ρ (mittagLefflerBazilevicExpr m lam α β γ ϑ f) := hf.2

/-- Congruence of `InMittagLefflerBazilevic` under agreement on `Metric.ball 0 1`. -/
theorem InMittagLefflerBazilevic.congr {m : ℕ} {lam : ℝ} {α β γ : ℂ} {k ϑ ρ : ℝ}
    {f₁ f₂ : ℂ → ℂ} (hf : InMittagLefflerBazilevic m lam α β γ k ϑ ρ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    InMittagLefflerBazilevic m lam α β γ k ϑ ρ f₂ :=
  ⟨hf.1.congr heq, hf.2.congr (mittagLefflerBazilevicExpr_eqOn m lam α β γ ϑ heq)⟩

/-- The identity function belongs to `InMittagLefflerBazilevic` whenever `2 ≤ k` and `ρ < 1`. -/
theorem inMittagLefflerBazilevic_id (m : ℕ) (lam : ℝ) (α β γ : ℂ) {k : ℝ} (hk : 2 ≤ k)
    (ϑ : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    InMittagLefflerBazilevic m lam α β γ k ϑ ρ id := by
  refine ⟨isNormalizedAnalytic_id, ?_⟩
  have h1 : Complex.IsPinchukPadmanabhan k ρ (fun _ ↦ (1 : ℂ)) := by
    refine (Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ).mpr
      ⟨fun _ ↦ 1, fun _ ↦ 1,
        Complex.isCaratheodoryOfOrder_iff.mpr ⟨differentiableOn_const 1, rfl, fun _ _ ↦ hρ⟩,
        Complex.isCaratheodoryOfOrder_iff.mpr ⟨differentiableOn_const 1, rfl, fun _ _ ↦ hρ⟩,
        fun _ _ ↦ by norm_num⟩
  refine h1.congr fun z hz ↦ ?_
  rw [mittagLefflerBazilevicExpr_apply]
  have hd : ∀ n : ℕ, dslope (mittagLefflerOp n lam α β id) 0 z = 1 := fun n ↦ by
    have heq : (mittagLefflerOp n lam α β id : ℂ → ℂ) = id := funext (mittagLefflerOp_id n lam α β)
    rw [heq]
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same]
    · rw [dslope_of_ne _ hz0, slope_def_field]; simp [div_self hz0]
  rw [hd m, hd (m + 1), Complex.one_cpow, Complex.one_cpow]
  ring

/-! ### Examples 1.4 and 1.6 (Noor and Chen Subclasses) -/

/-- Noor's generalized Bazilevič class $\mathcal{M}^\gamma(k,\vartheta,\rho)$ (Example 1.4). -/
def noorClass (γ : ℂ) (k ϑ ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    Complex.IsPinchukPadmanabhan k ρ (fun z ↦
      (1 - γ) * dslope f 0 z ^ (ϑ : ℂ) +
        γ * logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ))

/-- Unapplied definitional unfolding of `noorClass`. -/
theorem noorClass_def (γ : ℂ) (k ϑ ρ : ℝ) (f : ℂ → ℂ) :
    noorClass γ k ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        Complex.IsPinchukPadmanabhan k ρ (fun z ↦
          (1 - γ) * dslope f 0 z ^ (ϑ : ℂ) +
            γ * logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ)) := by
  rw [noorClass]

/-- Characterization of `noorClass`. -/
@[simp, grind =]
theorem noorClass_iff (γ : ℂ) (k ϑ ρ : ℝ) (f : ℂ → ℂ) :
    noorClass γ k ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        Complex.IsPinchukPadmanabhan k ρ (fun z ↦
          (1 - γ) * dslope f 0 z ^ (ϑ : ℂ) +
            γ * logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ)) :=
  noorClass_def γ k ϑ ρ f

private lemma cpow_sub_one_eq_cpow_mul_inv {w : ℂ} (hw : w ≠ 0) (ϑ : ℝ) :
    w ^ ((ϑ - 1 : ℝ) : ℂ) = w ^ (ϑ : ℂ) * w⁻¹ := by
  have h1 : w⁻¹ = w ^ (-1 : ℂ) := (Complex.cpow_neg_one w).symm
  rw [h1, ← Complex.cpow_add _ _ hw]
  congr 1; push_cast; ring

private lemma dslope_mittagLefflerOp_zero_one_zero_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 f) 0) (dslope f 0) (Metric.ball 0 1) :=
  fun w hw ↦ by
    have heq := mittagLefflerOp_zero_zero_one_eqOn 1 hf
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq]
    · rw [dslope_of_ne _ hw0, dslope_of_ne _ hw0, slope_def_field, slope_def_field,
        heq hw, heq (mem_ball_self one_pos)]

private lemma dslope_mittagLefflerOp_one_one_zero_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    dslope (mittagLefflerOp 1 1 0 1 f) 0 w = deriv f w := by
  have hE0 := dslope_mittagLefflerOp_zero_one_zero_one hf
  have hrec := dslope_mittagLefflerOp_succ 0 1 (Or.inr rfl)
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
    hf.differentiableOn hw
  rw [hE0 hw, (hE0.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq] at hrec
  have hs := (hasDerivAt_id' w).fun_mul
    ((hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
  have hfeq : (fun u ↦ u * dslope f 0 u) = f := funext fun u ↦ (hf.eq_mul_dslope u).symm
  rw [hfeq, one_mul] at hs
  rw [hrec, hs.deriv]; simp

private lemma mittagLefflerBazilevicExpr_zero_one_zero_one_eqOn (γ : ℂ) (ϑ : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    Set.EqOn (mittagLefflerBazilevicExpr 0 1 0 1 γ ϑ f)
      (fun z ↦ (1 - γ) * dslope f 0 z ^ (ϑ : ℂ) +
        γ * logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ))
      (Metric.ball 0 1) := fun z hz ↦ by
  dsimp only
  rw [mittagLefflerBazilevicExpr_apply, dslope_mittagLefflerOp_zero_one_zero_one hf hz,
    dslope_mittagLefflerOp_one_one_zero_one hf hz, cpow_sub_one_eq_cpow_mul_inv (hne z hz),
    hf.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz)]
  ring

/-- **Example 1.4**: for $f \in \mathcal{A}$ with $f(z)/z \ne 0$ on $\mathbb{D}$,
$\mathcal{M}^{0,\gamma}_{1,0,1}(k,\vartheta,\rho)$ coincides with Noor's class
$\mathcal{M}^\gamma(k,\vartheta,\rho)$. -/
theorem example_1_4 (γ : ℂ) (k ϑ ρ : ℝ) {f : ℂ → ℂ}
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    InMittagLefflerBazilevic 0 1 0 1 γ k ϑ ρ f ↔ noorClass γ k ϑ ρ f := by
  constructor
  · intro ⟨hf, hp⟩
    exact ⟨hf, hne, hp.congr (mittagLefflerBazilevicExpr_zero_one_zero_one_eqOn γ ϑ hf hne)⟩
  · intro ⟨hf, _, hp⟩
    exact ⟨hf, hp.congr (mittagLefflerBazilevicExpr_zero_one_zero_one_eqOn γ ϑ hf hne).symm⟩

/-- For $k = 2$, $0 \le \rho < 1$, $\vartheta > 0$, and $\mathrm{Re}(\gamma) \ge 0$, the
nonvanishing condition $f(z)/z \ne 0$ holds automatically, so
`InMittagLefflerBazilevic 0 1 0 1 γ 2 ϑ ρ f ↔ noorClass γ 2 ϑ ρ f` unconditionally. -/
theorem example_1_4_two {γ : ℂ} (hγ : 0 ≤ γ.re) {ϑ ρ : ℝ} (hϑ : 0 < ϑ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : ℂ → ℂ} :
    InMittagLefflerBazilevic 0 1 0 1 γ 2 ϑ ρ f ↔ noorClass γ 2 ϑ ρ f := by
  refine ⟨fun hf_in ↦ ?_, fun ⟨hf, hne, hp⟩ ↦ (example_1_4 γ 2 ϑ ρ hne).mpr ⟨hf, hne, hp⟩⟩
  have hf := hf_in.1
  have hcara := (Complex.isPinchukPadmanabhan_two_iff hρ1).mp hf_in.2
  have hE0 := dslope_mittagLefflerOp_zero_one_zero_one hf
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    by_cases hϑ1 : ϑ = 1
    · subst hϑ1
      have hexpr : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          mittagLefflerBazilevicExpr 0 1 0 1 γ 1 f z =
            dslope f 0 z + γ * (z * deriv (dslope f 0) z) := fun z hz ↦ by
        rw [mittagLefflerBazilevicExpr_apply, hE0 hz, dslope_mittagLefflerOp_one_one_zero_one hf hz]
        have hs := (hasDerivAt_id' z).fun_mul
          ((hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
        have hfeq : (fun u ↦ u * dslope f 0 u) = f := funext fun u ↦ (hf.eq_mul_dslope u).symm
        rw [hfeq, one_mul] at hs
        rw [hs.deriv, show ((1 : ℝ) - 1 : ℝ) = 0 by norm_num, Complex.ofReal_one,
          Complex.ofReal_zero, Complex.cpow_one, Complex.cpow_zero]
        ring
      have hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (dslope f 0 z).re := fun z hz ↦ by
        have hsub := Complex.ponnusamy_differential_subordination (ζ := γ) hρ1
          hγ hf.differentiableOn_dslope hf.dslope_zero
          (fun w hw ↦ by rw [← hexpr w hw]; exact hcara.re_gt hw) hz
        have hiota : 0 ≤ (1 - ρ) * (2 * Complex.ponnusamyIota γ.re - 1) :=
          mul_nonneg (sub_pos.mpr hρ1).le (by linarith [Complex.one_half_le_ponnusamyIota hγ])
        linarith
      intro z hz h0
      have hgt := hp_re z hz
      rw [h0, Complex.zero_re] at hgt
      linarith
    · intro z hz h0
      have hre := hcara.re_gt hz
      have hsub_ne : ((ϑ - 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hϑ1)
      have hval : mittagLefflerBazilevicExpr 0 1 0 1 γ ϑ f z = 0 := by
        rw [mittagLefflerBazilevicExpr_apply, hE0 hz, h0, Complex.zero_cpow
          (Complex.ofReal_ne_zero.mpr hϑ.ne'), Complex.zero_cpow hsub_ne]
        ring
      rw [hval, Complex.zero_re] at hre
      linarith
  exact (example_1_4 γ 2 ϑ ρ hne).mp hf_in

/-- **Errata #4 counterexample (Example 1.4, `k = 4`)**:
`f(z) = -z - 3 log(1 - z) - log(1 + z)` lies in $\mathcal{A}$ with
$f'(z) = \mathrm{pinchukExtremalFour}(z) \in \mathcal{P}_4(0)$ on $\mathbb{D}$, so
$f \in \mathcal{M}^{0,1}_{1,0,1}(4, 1, 0)$, yet $f$ has a simple zero
$x_0 \in (-3/4, -1/2) \subset \mathbb{D} \setminus \{0\}$ with $f'(x_0) \neq 0$, refuting
`noorClass 1 4 1 0 f` and making the raw logarithmic-derivative formula
$z f'(z) / f(z) \cdot (f(z) / z)$ discontinuous at $x_0$. -/
theorem errata_4_example_1_4_counterexample :
    let f : ℂ → ℂ := fun z ↦ -z - 3 * Complex.log (1 - z) - Complex.log (1 + z)
    IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = Complex.pinchukExtremalFour z) ∧
      InMittagLefflerBazilevic 0 1 0 1 1 4 1 0 f ∧
      (∃ x₀ : ℝ, x₀ ∈ Set.Icc (-3 / 4 : ℝ) (-1 / 2) ∧ (x₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
        (x₀ : ℂ) ≠ 0 ∧ f (x₀ : ℂ) = 0 ∧ deriv f (x₀ : ℂ) ≠ 0 ∧
        dslope f 0 (x₀ : ℂ) = 0) ∧
      ¬ noorClass 1 4 1 0 f ∧
      ¬ DifferentiableOn ℂ (fun z ↦ (1 - (1 : ℂ)) * (f z / z) ^ (1 : ℂ) +
          (1 : ℂ) * (z * deriv f z / f z) * (f z / z) ^ (1 : ℂ)) (Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ -z - 3 * Complex.log (1 - z) - Complex.log (1 + z)
  have h1_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := fun z hz ↦ by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : z.re < 1 := (le_abs_self z.re).trans_lt ((Complex.abs_re_le_norm z).trans_lt hz_lt)
    simp [sub_pos.mpr hre]
  have h2_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ∈ Complex.slitPlane := fun z hz ↦ by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : -1 < z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
    simp; linarith
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (Complex.pinchukExtremalFour z) z := fun z hz ↦ by
    have h1 := ((hasDerivAt_id' z).const_sub (1 : ℂ)).clog (h1_slit z hz)
    have h2 := ((hasDerivAt_id' z).const_add (1 : ℂ)).clog (h2_slit z hz)
    have hd := ((hasDerivAt_id' z).neg.sub (h1.const_mul (3 : ℂ))).sub h2
    refine hd.congr_deriv ?_
    have h1ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (h1_slit z hz)
    have h2ne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (h2_slit z hz)
    rw [Complex.pinchukExtremalFour_apply]
    field_simp [h1ne, h2ne]
    ring
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = Complex.pinchukExtremalFour z :=
    fun z hz ↦ (hderiv z hz).deriv
  have hf_norm : IsNormalizedAnalytic f := by
    refine Complex.isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], ?_⟩
    rw [hf_deriv 0 (mem_ball_self one_pos), Complex.pinchukExtremalFour_zero]
  have hf_in : InMittagLefflerBazilevic 0 1 0 1 1 4 1 0 f := by
    refine (inMittagLefflerBazilevic_iff 0 1 0 1 1 4 1 0 f).mpr ⟨hf_norm, ?_⟩
    refine Complex.isPinchukPadmanabhan_four_zero_pinchukExtremalFour.congr fun z hz ↦ ?_
    rw [mittagLefflerBazilevicExpr_apply, dslope_mittagLefflerOp_one_one_zero_one hf_norm hz,
      hf_deriv z hz]
    simp only [sub_self, Complex.ofReal_one, Complex.ofReal_zero, Complex.cpow_zero,
      zero_mul, zero_add, one_mul, mul_one]
  let g : ℝ → ℝ := fun x ↦ -x - 3 * Real.log (1 - x) - Real.log (1 + x)
  have hf_real : ∀ x : ℝ, x ∈ Set.Icc (-3 / 4 : ℝ) (-1 / 2) → f (x : ℂ) = (g x : ℂ) := by
    intro x hx
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have h2x : 0 ≤ 1 + x := by linarith [hx.1]
    simp only [f, g]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log h1x,
      ← Complex.ofReal_add, ← Complex.ofReal_log h2x]
    push_cast; ring
  have hg_cont : ContinuousOn g (Set.Icc (-3 / 4 : ℝ) (-1 / 2)) := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Icc (-3 / 4 : ℝ) (-1 / 2)) :=
      Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
        ne_of_gt (by linarith [hx.2])
    have hc2 : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Icc (-3 / 4 : ℝ) (-1 / 2)) :=
      Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun x hx ↦
        ne_of_gt (by linarith [hx.1])
    exact (continuousOn_id.neg.sub (hc1.const_mul 3)).sub hc2
  have hg_neg_half : g (-1 / 2) < 0 := by
    have hlog : 3 * Real.log (1 - (-1 / 2 : ℝ)) + Real.log (1 + (-1 / 2 : ℝ)) =
        Real.log (27 / 16 : ℝ) := by
      rw [show (1 - (-1 / 2 : ℝ)) = 3 / 2 by norm_num,
        show (1 + (-1 / 2 : ℝ)) = 1 / 2 by norm_num,
        show (27 / 16 : ℝ) = (3 / 2 : ℝ) ^ 3 * (1 / 2) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hexp : Real.exp (1 / 2 : ℝ) < 27 / 16 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (27 / 16 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact (sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mp hsq
    have hlt := (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < 27 / 16)).mpr hexp
    dsimp only [g]; linarith
  have hg_neg_three_fourth : 0 < g (-3 / 4) := by
    have hlog : 3 * Real.log (1 - (-3 / 4 : ℝ)) + Real.log (1 + (-3 / 4 : ℝ)) =
        Real.log (343 / 256 : ℝ) := by
      rw [show (1 - (-3 / 4 : ℝ)) = 7 / 4 by norm_num,
        show (1 + (-3 / 4 : ℝ)) = 1 / 4 by norm_num,
        show (343 / 256 : ℝ) = (7 / 4 : ℝ) ^ 3 * (1 / 4) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hexp : (343 / 256 : ℝ) < Real.exp (3 / 4 : ℝ) := by
      have h1 := Real.add_one_le_exp (3 / 4 : ℝ); linarith
    have hlt := (Real.log_lt_iff_lt_exp (by positivity : (0 : ℝ) < 343 / 256)).mpr hexp
    dsimp only [g]; linarith
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 / 4 : ℝ) ≤ -1 / 2) hg_cont
      ⟨hg_neg_half.le, hg_neg_three_fourth.le⟩
  have hx₀_ball : (x₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx₀_mem.1, hx₀_mem.2]
  have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx₀_mem.2])
  have hfx₀ : f (x₀ : ℂ) = 0 := by rw [hf_real x₀ hx₀_mem, hx₀_eq, Complex.ofReal_zero]
  have hd_pinch : ∀ x ∈ Set.Icc (-3 / 4 : ℝ) (-1 / 2),
      (Complex.pinchukExtremalFour (x : ℂ)).re ≤ -1 := fun x hx ↦ by
    have h1x : (1 : ℂ) - (x : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (by linarith [hx.2] : 0 < 1 - x))
    have h2x : (1 : ℂ) + (x : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (by linarith [hx.1] : 0 < 1 + x))
    have hsqx : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by
      rw [show (1 : ℂ) - (x : ℂ) ^ 2 = (1 - (x : ℂ)) * (1 + (x : ℂ)) by ring]
      exact mul_ne_zero h1x h2x
    have heq : (Complex.pinchukExtremalFour (x : ℂ)).re =
        -1 + 3 / (1 - x) - 1 / (1 + x) := by
      rw [Complex.pinchukExtremalFour_apply,
        show (3 / 2 : ℂ) * ((1 + (x : ℂ)) / (1 - (x : ℂ))) -
          (1 / 2 : ℂ) * ((1 - (x : ℂ)) / (1 + (x : ℂ))) =
          ((-1 + 3 / (1 - x) - 1 / (1 + x) : ℝ) : ℂ) by
            push_cast; field_simp [h1x, h2x, hsqx]; ring,
        Complex.ofReal_re]
    have hup : 3 / (1 - x) ≤ 2 := (div_le_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.2])
    have hlo : 2 ≤ 1 / (1 + x) := (le_div_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.2])
    linarith
  have hderiv_x₀_ne : deriv f (x₀ : ℂ) ≠ 0 := fun h0 ↦ by
    have hle := hd_pinch x₀ hx₀_mem
    rw [← hf_deriv (x₀ : ℂ) hx₀_ball, h0, Complex.zero_re] at hle
    linarith
  have hdslope_x₀ : dslope f 0 (x₀ : ℂ) = 0 := by
    rw [hf_norm.dslope_eq_div hx₀_ne, hfx₀, zero_div]
  have hnot_noor : ¬ noorClass 1 4 1 0 f := fun hnoor ↦
    ((noorClass_iff 1 4 1 0 f).mp hnoor).2.1 (x₀ : ℂ) hx₀_ball hdslope_x₀
  have hg_anti : StrictAntiOn g (Set.Icc (-3 / 4 : ℝ) (-1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hg_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have h1x : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2])
    have h2x : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hc := ((hasDerivAt_id' x).const_sub (1 : ℝ)).log h1x
      simpa [div_eq_mul_inv] using hc
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      have hc := ((hasDerivAt_id' x).const_add (1 : ℝ)).log h2x
      simpa [div_eq_mul_inv] using hc
    have hdg : HasDerivAt g (-1 + 3 / (1 - x) - 1 / (1 + x)) x :=
      (((hasDerivAt_id' x).neg.sub (hd1.const_mul 3)).sub hd2).congr_deriv (by ring)
    rw [hdg.deriv]
    have hup : 3 / (1 - x) ≤ 2 := (div_le_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.2])
    have hlo : 2 ≤ 1 / (1 + x) := (le_div_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.2])
    linarith
  have hnot_raw : ¬ DifferentiableOn ℂ (fun z ↦ (1 - (1 : ℂ)) * (f z / z) ^ (1 : ℂ) +
      (1 : ℂ) * (z * deriv f z / f z) * (f z / z) ^ (1 : ℂ)) (Metric.ball 0 1) := by
    intro hdiff_raw
    let R : ℂ → ℂ := fun z ↦ (1 - (1 : ℂ)) * (f z / z) ^ (1 : ℂ) +
      (1 : ℂ) * (z * deriv f z / f z) * (f z / z) ^ (1 : ℂ)
    have hR_cont : ContinuousAt R (x₀ : ℂ) :=
      (hdiff_raw.continuousOn.continuousWithinAt hx₀_ball).continuousAt
        (isOpen_ball.mem_nhds hx₀_ball)
    have hx₀_lt : x₀ < -1 / 2 := by
      rcases hx₀_mem.2.eq_or_lt with rfl | hlt
      · linarith
      · exact hlt
    have htend₁ : Tendsto (fun y : ℝ ↦ R (y : ℂ)) (𝓝[>] x₀) (𝓝 0) := by
      have hRx₀ : R (x₀ : ℂ) = 0 := by simp [R, hfx₀]
      rw [← hRx₀]
      exact (hR_cont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have htend₂ : Tendsto (fun y : ℝ ↦ R (y : ℂ)) (𝓝[>] x₀)
        (𝓝 (Complex.pinchukExtremalFour (x₀ : ℂ))) := by
      have hP_cont : ContinuousAt Complex.pinchukExtremalFour (x₀ : ℂ) := by
        have hP_diff : DifferentiableOn ℂ Complex.pinchukExtremalFour (Metric.ball 0 1) :=
          Complex.isPinchukPadmanabhan_four_zero_pinchukExtremalFour.differentiableOn
        exact (hP_diff.continuousOn.continuousWithinAt hx₀_ball).continuousAt
          (isOpen_ball.mem_nhds hx₀_ball)
      have hlim : Tendsto (fun y : ℝ ↦ Complex.pinchukExtremalFour (y : ℂ))
          (𝓝[>] x₀) (𝓝 (Complex.pinchukExtremalFour (x₀ : ℂ))) :=
        (hP_cont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx₀_lt] with y hy
      have hy_mem : y ∈ Set.Icc (-3 / 4 : ℝ) (-1 / 2) := ⟨hx₀_mem.1.trans hy.1.le, hy.2.le⟩
      have hy_ball : (y : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hy_mem.1, hy_mem.2]
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy_mem.2])
      have hgy_ne : g y ≠ 0 :=
        ne_of_lt (by rw [← hx₀_eq]; exact hg_anti hx₀_mem hy_mem hy.1)
      have hfy_ne : f (y : ℂ) ≠ 0 := by
        rw [hf_real y hy_mem]; exact Complex.ofReal_ne_zero.mpr hgy_ne
      dsimp only [R]
      rw [sub_self, zero_mul, zero_add, one_mul, Complex.cpow_one, hf_deriv (y : ℂ) hy_ball]
      field_simp [hy_ne, hfy_ne]
    exact hderiv_x₀_ne ((hf_deriv (x₀ : ℂ) hx₀_ball).trans (tendsto_nhds_unique htend₁ htend₂).symm)
  exact ⟨hf_norm, hf_deriv, hf_in,
    ⟨x₀, hx₀_mem, hx₀_ball, hx₀_ne, hfx₀, hderiv_x₀_ne, hdslope_x₀⟩, hnot_noor, hnot_raw⟩

/-- Chen's class $\mathcal{M}(\rho) = \{f \in \mathcal{A} : f(z)/z \in \mathcal{P}(\rho)\}$
(Example 1.6). -/
def chenClass (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ Complex.IsCaratheodoryOfOrder ρ (dslope f 0)

/-- Unapplied definitional equation for `chenClass`. -/
theorem chenClass_def (ρ : ℝ) (f : ℂ → ℂ) :
    chenClass ρ f ↔ IsNormalizedAnalytic f ∧ Complex.IsCaratheodoryOfOrder ρ (dslope f 0) := by
  rw [chenClass]

/-- Characterization of `chenClass`. -/
@[simp, grind =]
theorem chenClass_iff (ρ : ℝ) (f : ℂ → ℂ) :
    chenClass ρ f ↔ IsNormalizedAnalytic f ∧ Complex.IsCaratheodoryOfOrder ρ (dslope f 0) :=
  chenClass_def ρ f

/-- **Example 1.6**: for $\rho < 1$, $\mathcal{M}^{0,0}_{1,0,1}(2,1,\rho)$ coincides with
Chen's class $\mathcal{M}(\rho)$. -/
theorem example_1_6 {ρ : ℝ} (hρ : ρ < 1) (f : ℂ → ℂ) :
    InMittagLefflerBazilevic 0 1 0 1 0 2 1 ρ f ↔ chenClass ρ f := by
  constructor
  · rintro ⟨hf, hp⟩
    refine ⟨hf, (Complex.isPinchukPadmanabhan_two_iff hρ).mp (hp.congr fun z hz ↦ ?_)⟩
    have heq := mittagLefflerOp_zero_zero_one_eqOn 1 hf
    have hE0 : dslope (mittagLefflerOp 0 1 0 1 f) 0 z = dslope f 0 z := by
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, dslope_same,
          (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
          heq hz, heq (mem_ball_self one_pos)]
    simp [mittagLefflerBazilevicExpr_apply, hE0]
  · rintro ⟨hf, hp⟩
    refine ⟨hf, ((Complex.isPinchukPadmanabhan_two_iff hρ).mpr hp).congr fun z hz ↦ ?_⟩
    have heq := mittagLefflerOp_zero_zero_one_eqOn 1 hf
    have hE0 : dslope (mittagLefflerOp 0 1 0 1 f) 0 z = dslope f 0 z := by
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, dslope_same,
          (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
          heq hz, heq (mem_ball_self one_pos)]
    simp [mittagLefflerBazilevicExpr_apply, hE0]

/-! ### Lemma 1.1 (Padmanabhan–Parvatham) and Errata #2 Counterexample -/

/-- **Lemma 1.1** (Padmanabhan–Parvatham, with corrected $(2\pi)^{-1}$ prefactor): every
`p ∈ IsPinchukPadmanabhan k ρ` admits a Stieltjes integral representation on `Metric.ball 0 1`
with total variation at most `k * π` and net increment `2 * π`. -/
theorem padmanabhan_parvatham_lemma_1_1 {k ρ : ℝ} (hk : 2 ≤ k) (hρ : ρ < 1) {p : ℂ → ℂ}
    (hp : Complex.IsPinchukPadmanabhan k ρ p) :
    ∃ μ₁ μ₂ : StieltjesFunction ℝ,
      BoundedVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ∧
      (μ₁ (2 * Real.pi) - μ₁ 0) - (μ₂ (2 * Real.pi) - μ₂ 0) = 2 * Real.pi ∧
      (μ₁ (2 * Real.pi) - μ₁ 0) + (μ₂ (2 * Real.pi) - μ₂ 0) ≤ k * Real.pi ∧
      eVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ≤
        ENNReal.ofReal (k * Real.pi) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ((∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
              (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₁.measure) -
          (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
              (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₂.measure)) :=
  Complex.exists_stieltjes_rep_of_isPinchukPadmanabhan hk hρ hp

/-- **Errata #2 counterexample**: no pair of Stieltjes functions `(μ₁, μ₂)` of net mass `2 * π`
can satisfy the `1 / 2`-prefactor integral representation claimed in Lemma 1.1 for any
`p ∈ IsPinchukPadmanabhan k ρ`, because evaluating at `z = 0` gives `(1 / 2) * (2π) = π ≠ 1 =
p 0`. -/
theorem errata_2_padmanabhan_prefactor_counterexample {k ρ : ℝ} {p : ℂ → ℂ}
    (hp : Complex.IsPinchukPadmanabhan k ρ p) :
    ¬ ∃ μ₁ μ₂ : StieltjesFunction ℝ,
      BoundedVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ∧
      (μ₁ (2 * Real.pi) - μ₁ 0) - (μ₂ (2 * Real.pi) - μ₂ 0) = 2 * Real.pi ∧
      (μ₁ (2 * Real.pi) - μ₁ 0) + (μ₂ (2 * Real.pi) - μ₂ 0) ≤ k * Real.pi ∧
      eVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ≤
        ENNReal.ofReal (k * Real.pi) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 / 2 : ℂ) *
        ((∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
              (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₁.measure) -
          (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
              (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₂.measure)) := by
  rintro ⟨μ₁, μ₂, _, hinc, _, _, hrep⟩
  have h0 := hrep 0 (Metric.mem_ball_self one_pos)
  have hint : ∀ μ : StieltjesFunction ℝ,
      (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (1 + ((1 - 2 * ρ : ℝ) : ℂ) * (0 : ℂ) * Complex.exp (-((θ : ℂ) * I))) /
          (1 - (0 : ℂ) * Complex.exp (-((θ : ℂ) * I))) ∂μ.measure) =
        ((μ (2 * Real.pi) - μ 0 : ℝ) : ℂ) := fun μ ↦ by
    simp only [mul_zero, zero_mul, add_zero, sub_zero, div_one, setIntegral_const]
    have hnn : 0 ≤ μ (2 * Real.pi) - μ 0 := sub_nonneg.mpr (μ.mono Real.two_pi_pos.le)
    rw [Measure.real_def, StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal hnn,
      Complex.real_smul, mul_one]
  rw [hint μ₁, hint μ₂, hp.map_zero, ← Complex.ofReal_sub, hinc] at h0
  have hre := congrArg Complex.re h0
  simp only [one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.one_re] at hre
  linarith [Real.pi_gt_three]

/-- **Errata #2 witness**: at `k = 2`, `ρ = 0`, and `p = Complex.cayleyCaratheodoryKernel`,
`IsPinchukPadmanabhan 2 0 p` holds and admits the repaired `(2 * π)⁻¹` Stieltjes representation,
while the stated `1 / 2` prefactor admits no pair `(μ₁, μ₂)`. -/
theorem errata_2_padmanabhan_prefactor_witness :
    let p : ℂ → ℂ := Complex.cayleyCaratheodoryKernel
    (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ Complex.IsPinchukPadmanabhan 2 0 p ∧
      (∃ μ₁ μ₂ : StieltjesFunction ℝ,
        BoundedVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ∧
        (μ₁ (2 * Real.pi) - μ₁ 0) - (μ₂ (2 * Real.pi) - μ₂ 0) = 2 * Real.pi ∧
        (μ₁ (2 * Real.pi) - μ₁ 0) + (μ₂ (2 * Real.pi) - μ₂ 0) ≤ 2 * Real.pi ∧
        eVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ≤
          ENNReal.ofReal (2 * Real.pi) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ((∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              (1 + ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
                (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₁.measure) -
            (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              (1 + ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
                (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₂.measure))) ∧
      ¬ ∃ μ₁ μ₂ : StieltjesFunction ℝ,
        BoundedVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ∧
        (μ₁ (2 * Real.pi) - μ₁ 0) - (μ₂ (2 * Real.pi) - μ₂ 0) = 2 * Real.pi ∧
        (μ₁ (2 * Real.pi) - μ₁ 0) + (μ₂ (2 * Real.pi) - μ₂ 0) ≤ 2 * Real.pi ∧
        eVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ≤
          ENNReal.ofReal (2 * Real.pi) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 / 2 : ℂ) *
          ((∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              (1 + ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
                (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₁.measure) -
            (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              (1 + ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
                (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₂.measure)) := by
  have hp : Complex.IsPinchukPadmanabhan 2 0 Complex.cayleyCaratheodoryKernel :=
    Complex.isPinchukPadmanabhan_two_zero_iff.mpr
      Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel
  exact ⟨le_rfl, one_pos, hp, padmanabhan_parvatham_lemma_1_1 le_rfl one_pos hp,
    errata_2_padmanabhan_prefactor_counterexample hp⟩

/-! ### Lemmas 1.7 and 1.8 (Miller and Ponnusamy) -/

/-- **Lemma 1.7** (Miller 1975): first-order differential inequality on `Metric.ball (0 : ℂ) 1`
producing `Complex.IsNormalizedCaratheodory p`. -/
theorem miller_lemma_1_7 {D : Set (ℂ × ℂ)} {Ψ : ℂ × ℂ → ℂ}
    (hΨ_im : ∀ u₂ v₁ : ℝ, ((u₂ : ℂ) * I, (v₁ : ℂ)) ∈ D → v₁ ≤ -(1 + u₂ ^ 2) / 2 →
      (Ψ ((u₂ : ℂ) * I, (v₁ : ℂ))).re ≤ 0)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, (p z, z * deriv p z) ∈ D)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Ψ (p z, z * deriv p z)).re) :
    Complex.IsNormalizedCaratheodory p :=
  Complex.IsNormalizedCaratheodory.of_miller_differential_inequality hΨ_im hp hp0 hmem hpos

/-- **Lemma 1.8** (Ponnusamy 1995): sharp real-part improvement for first-order Briot–Bouquet
subordination, together with monotonicity and `[1 / 2, 1)` bounds on `ponnusamyIota`. -/
theorem ponnusamy_lemma_1_8 {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) {ρ : ℝ} (hρ : ρ < 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (p z + ζ * (z * deriv p z)).re) :
    (1 / 2 ≤ Complex.ponnusamyIota ζ.re ∧ Complex.ponnusamyIota ζ.re < 1) ∧
      StrictMonoOn Complex.ponnusamyIota (Set.Ici 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ρ + (1 - ρ) * (2 * Complex.ponnusamyIota ζ.re - 1) < (p z).re :=
  ⟨⟨Complex.one_half_le_ponnusamyIota hζ, Complex.ponnusamyIota_lt_one hζ⟩,
    Complex.strictMonoOn_ponnusamyIota,
    fun _ hz ↦ hp.re_gt_ponnusamy hζ hρ hre hz⟩

/-! ### Joint Non-Vacuity Witness for Definition 1.2 -/

/-- Joint non-vacuity witness for Definition 1.2 (`InMittagLefflerBazilevic`): the non-identity
polynomial `f(z) = z + (1 / 16) * z^2` satisfies `2 ≤ 4`, `0 ≤ 0 < 1`, `0 < 1`, `0 ≤ 1`,
`0 < (1 + I).re`, `0 < (1 : ℂ).re`, and `InMittagLefflerBazilevic 1 1 1 1 (1 + I) 4 1 0 f`. -/
theorem nonvacuity_witness_def_1_2 :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 16 : ℂ) * z ^ 2
    f ≠ id ∧ (2 : ℝ) ≤ 4 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      0 ≤ (1 : ℝ) ∧ 0 < ((1 : ℂ) + I).re ∧ 0 < (1 : ℂ).re ∧
      InMittagLefflerBazilevic 1 1 1 1 (1 + I) 4 1 0 f := by
  intro f
  have hne : f ≠ id := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [f] at h1
  have hdiff : Differentiable ℂ f :=
    differentiable_id.add ((differentiable_id.pow 2).const_mul (1 / 16 : ℂ))
  have hf_deriv0 : deriv f 0 = 1 := by
    have hd : HasDerivAt f (1 + (1 / 16 : ℂ) * (2 * 0)) 0 :=
      (hasDerivAt_id' 0).add (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 16 : ℂ)).congr_deriv
        (by ring))
    simpa using hd.deriv
  have hf_norm : IsNormalizedAnalytic f :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff.differentiableOn, by simp [f], hf_deriv0⟩
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | 2 => 1 / 16 | _ + 3 => 0
  have ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) :=
    fun z _ ↦ by
      have hfin : HasSum (fun n : ℕ ↦ a n * z ^ n) (∑ n ∈ Finset.range 3, a n * z ^ n) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
          simp [a]
      simpa [a, Finset.sum_range_succ, f] using hfin
  have hcoeff : ∀ n : ℕ, taylorCoeffZero f n = a n :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball ha_sum
  have hE_eq : ∀ (m : ℕ) (z : ℂ),
      mittagLefflerOp m 1 1 1 f z = z + (2 ^ m / 16 : ℂ) * z ^ 2 := fun m z ↦ by
    rw [mittagLefflerOp_apply]
    have hsum :
        HasSum (fun n : ℕ ↦ mittagLefflerMultiplier m 1 1 1 n * taylorCoeffZero f n * z ^ n)
          (∑ n ∈ Finset.range 3,
            mittagLefflerMultiplier m 1 1 1 n * taylorCoeffZero f n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [hcoeff (k + 3), a]
    rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hcoeff 0, hcoeff 1, hcoeff 2, mittagLefflerMultiplier_zero, mittagLefflerMultiplier_one,
      mittagLefflerMultiplier_add_two,
      show (1 : ℂ) * ((0 + 1 : ℕ) : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_one]
    rw [show (1 : ℂ) + ((0 + 1 : ℕ) : ℂ) * ((1 : ℝ) : ℂ) = 2 by norm_num]
    simp only [a, Nat.factorial_one, Nat.cast_one, mul_one, mul_zero, zero_mul, pow_one,
      zero_add, div_one, one_mul]
    ring
  have hdE_eq : ∀ (m : ℕ) (z : ℂ),
      dslope (mittagLefflerOp m 1 1 1 f) 0 z = 1 + (2 ^ m / 16 : ℂ) * z := fun m z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, show deriv (mittagLefflerOp m 1 1 1 f) 0 =
        deriv (fun w : ℂ ↦ w + (2 ^ m / 16 : ℂ) * w ^ 2) 0 from
          congrArg (fun g ↦ deriv g 0) (funext (hE_eq m))]
      have hd : HasDerivAt (fun w : ℂ ↦ w + (2 ^ m / 16 : ℂ) * w ^ 2)
          (1 + (2 ^ m / 16 : ℂ) * (2 * 0)) 0 :=
        (hasDerivAt_id' 0).add (((hasDerivAt_pow 2 (0 : ℂ)).const_mul _).congr_deriv (by ring))
      simpa using hd.deriv
    · rw [dslope_of_ne _ hz0, slope_def_field, mittagLefflerOp_zero_arg, sub_zero, sub_zero,
        hE_eq m z]
      field_simp [hz0]
  let c : ℂ := ((2 : ℂ) + I) / 8
  have hc_norm : ‖c‖ < 1 / 2 := by
    have hsq : ‖(2 : ℂ) + I‖ ^ 2 = 5 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have h5 : ‖(2 : ℂ) + I‖ < 4 :=
      (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hsq]; norm_num)
    rw [show c = ((2 : ℂ) + I) / ((8 : ℝ) : ℂ) from by push_cast; rfl, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hexpr : ∀ z : ℂ,
      mittagLefflerBazilevicExpr 1 1 1 1 (1 + I) 1 f z = 1 + c * z := fun z ↦ by
    rw [mittagLefflerBazilevicExpr_apply, hdE_eq 1 z, hdE_eq 2 z]
    simp only [Complex.ofReal_one, sub_self, Complex.ofReal_zero, Complex.cpow_one,
      Complex.cpow_zero, mul_one]
    dsimp only [c]; ring
  have hcara : Complex.IsCaratheodoryOfOrder 0 (fun z : ℂ ↦ 1 + c * z) := by
    refine Complex.isCaratheodoryOfOrder_iff.mpr
      ⟨(differentiableOn_const _).add (differentiableOn_id.const_mul _), by simp,
      fun z hz ↦ ?_⟩
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : ‖c * z‖ < 1 / 2 := by
      rw [norm_mul]
      calc ‖c‖ * ‖z‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hz_lt.le (norm_nonneg _)
        _ = ‖c‖ := mul_one _
        _ < 1 / 2 := hc_norm
    have hre : -(1 / 2 : ℝ) < (c * z).re := by
      linarith [neg_abs_le (c * z).re, (Complex.abs_re_le_norm (c * z)).trans_lt hnorm]
    rw [Complex.add_re, Complex.one_re]
    linarith
  have h2 : Complex.IsPinchukPadmanabhan 2 0 (mittagLefflerBazilevicExpr 1 1 1 1 (1 + I) 1 f) :=
    ((Complex.isPinchukPadmanabhan_two_iff zero_lt_one).mpr hcara).congr fun z _ ↦ (hexpr z).symm
  refine ⟨hne, by norm_num, le_rfl, zero_lt_one, zero_lt_one, zero_le_one, by simp, by simp,
    hf_norm, h2.mono (le_refl 2) (by norm_num) le_rfl zero_lt_one⟩

end Papers.arxiv_2109_13509
