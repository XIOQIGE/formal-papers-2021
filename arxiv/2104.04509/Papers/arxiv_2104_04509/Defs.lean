module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   "Bohr-Rogosinski and improved Bohr type inequalities for certain fully starlike harmonic
   mappings", arXiv:2104.04509, https://arxiv.org/abs/2104.04509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Harmonic Mapping Class $\mathcal{P}_{\mathcal{H}}^0(M)$, Extremal Map, and Series Identities

Core definitions, canonical decompositions, Maclaurin coefficients, extremal/non-holomorphic
witnesses, and exact power-series evaluations for Ahamed–Allu (`arXiv:2104.04509`).

## Main declarations

* `Papers.arxiv_2104_04509.IsClassH`, `Papers.arxiv_2104_04509.IsClassH0`,
  `Papers.arxiv_2104_04509.IsClassPH0`: the normalized planar harmonic classes $\mathcal{H}$,
  $\mathcal{H}_0$, and $\mathcal{P}_{\mathcal{H}}^0(M)$ on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2104_04509.holPart`, `Papers.arxiv_2104_04509.antiHolPart`,
  `Papers.arxiv_2104_04509.holCoeff`, `Papers.arxiv_2104_04509.antiHolCoeff`:
  canonical holomorphic/antiholomorphic parts $h, g$ ($g(0) = 0$) and their Maclaurin coefficients
  $a_n, b_n$.
* `Papers.arxiv_2104_04509.extremalHarmonic`,
  `Papers.arxiv_2104_04509.isClassPH0_extremalHarmonic`,
  `Papers.arxiv_2104_04509.polyWitness`, `Papers.arxiv_2104_04509.isClassPH0_polyWitness`:
  the extremal analytic mapping $f_M(z) = z + 2M(z + (1-z)\log(1-z))$ and a non-holomorphic
  polynomial witness in $\mathcal{P}_{\mathcal{H}}^0(M)$.
* Real series closed forms for $\sum_{n=2}^\infty \frac{r^n}{n(n-1)}$,
  $\sum_{n=2}^\infty \frac{(-1)^{n-1} r^n}{n(n-1)}$, $\sum_{n=2}^\infty \frac{r^{2n}}{n(n-1)^2}$,
  and $\sum_{n=2}^\infty \frac{r^{2n}}{n^2(n-1)^2}$, together with their boundary sums at $r = 1$.

## Source correspondence

* `Ahamed-Allu-P3-06-04-2021.tex`: definitions of $\mathcal{H}$, $\mathcal{H}_0$,
  $\mathcal{P}_{\mathcal{H}}^0(M)$, representation `\eqref{e-1.2}`, extremal map $f_M$ in
  `\eqref{e-3.7}`, and series identities `\eqref{e-3.5}`, `\eqref{e-3.11}`, and
  `\eqref{e-33.22}`.

## Formalization Notes

None in the definitions or series identities of this module.
-/

@[expose] public section

namespace Papers.arxiv_2104_04509

open Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Normalized Harmonic Mapping Classes and Canonical Decomposition -/

section ClassesAndDecomposition

/-- A function `f : ℂ → ℂ` belongs to the class $\mathcal{H}$ on `Metric.ball (0 : ℂ) 1` if it
admits a decomposition `f z = h z + starRingEnd ℂ (g z)` on `Metric.ball 0 1` with `h, g`
complex-analytic on `Metric.ball 0 1` normalized by `h 0 = 0`, `deriv h 0 = 1`, and `g 0 = 0`. -/
def IsClassH (f : ℂ → ℂ) : Prop :=
  ∃ h g : ℂ → ℂ,
    AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)

/-- A function `f : ℂ → ℂ` belongs to the class $\mathcal{H}_0$ on `Metric.ball (0 : ℂ) 1` if it
belongs to $\mathcal{H}$ and its antiholomorphic part satisfies `deriv g 0 = 0`. -/
def IsClassH0 (f : ℂ → ℂ) : Prop :=
  ∃ h g : ℂ → ℂ,
    AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)

/-- A function `f : ℂ → ℂ` belongs to $\mathcal{P}_{\mathcal{H}}^0(M)$ (`M > 0`) if `f ∈ ℋ₀`
and its canonical decomposition `f = h + \bar g` satisfies
$\mathrm{Re}(z h''(z)) > -M + |z g''(z)|$ for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsClassPH0 (M : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < M ∧
    ∃ h g : ℂ → ℂ,
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖z * deriv (deriv g) z‖ - M < (z * deriv (deriv h) z).re)

/-- Definitional unfolding of `IsClassH`. -/
@[grind =]
lemma isClassH_iff {f : ℂ → ℂ} :
    IsClassH f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
          AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
          h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := Iff.rfl

/-- Definitional unfolding of `IsClassH0`. -/
@[grind =]
lemma isClassH0_iff {f : ℂ → ℂ} :
    IsClassH0 f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
          AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
          h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := Iff.rfl

/-- Definitional unfolding of `IsClassPH0`. -/
lemma isClassPH0_def (M : ℝ) (f : ℂ → ℂ) :
    IsClassPH0 M f ↔
      0 < M ∧
        ∃ h g : ℂ → ℂ,
          AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
            AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
            h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
            (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
            (∀ z ∈ ball (0 : ℂ) 1, ‖z * deriv (deriv g) z‖ - M < (z * deriv (deriv h) z).re) :=
  Iff.rfl

/-- Every `f ∈ IsClassPH0 M` belongs to `IsClassH0`. -/
lemma IsClassPH0.isClassH0 {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) : IsClassH0 f := by
  obtain ⟨_, h, g, hh, hg, h0, h1, g0, g1, hfg, _⟩ := hf
  exact ⟨h, g, hh, hg, h0, h1, g0, g1, hfg⟩

/-- Every `f ∈ IsClassPH0 M` satisfies `0 < M`. -/
lemma IsClassPH0.pos {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) : 0 < M := hf.1

/-- Every `f ∈ IsClassH0` belongs to `IsClassH`. -/
lemma IsClassH0.isClassH {f : ℂ → ℂ} (hf : IsClassH0 f) : IsClassH f := by
  obtain ⟨h, g, hh, hg, h0, h1, g0, _, hfg⟩ := hf
  exact ⟨h, g, hh, hg, h0, h1, g0, hfg⟩

/-- Every `f ∈ IsClassH` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassH.harmonicOnNhd {f : ℂ → ℂ} (hf : IsClassH f) :
    InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, _, _, _, hfg⟩ := hf
  have hharm := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  intro z hz
  have heq : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hfg w hw
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mpr (hharm z hz)

/-- Every `f ∈ IsClassH` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassH.continuousOn {f : ℂ → ℂ} (hf : IsClassH f) :
    ContinuousOn f (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, _, _, _, hfg⟩ := hf
  exact (hh.continuousOn.add (Complex.continuous_conj.continuousOn.comp hg.continuousOn
    (mapsTo_univ _ _))).congr hfg

/-- Canonical holomorphic part $h$ in the decomposition `f = h + \bar g` (`g 0 = 0`) on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def holPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose
  else 0

/-- Canonical antiholomorphic part $g$ in the decomposition `f = h + \bar g` (`g 0 = 0`) on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def antiHolPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose
  else 0

private lemma dite_prop_pos {p : Prop} {α : Type*} {d : Decidable p}
    (hp : p) (t : p → α) (e : ¬p → α) :
    @dite α p d t e = t hp := by
  cases d with
  | isTrue h => rfl
  | isFalse h => exact absurd hp h

/-- Analyticity of `holPart f` on `Metric.ball (0 : ℂ) 1` when `f ∈ IsClassH`. -/
theorem IsClassH.analyticOnNhd_holPart {f : ℂ → ℂ} (hf : IsClassH f) :
    AnalyticOnNhd ℂ (holPart f) (ball (0 : ℂ) 1) := by
  have hh := hf.harmonicOnNhd
  unfold holPart
  rw [dite_prop_pos hh]
  exact (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hh).choose_spec.choose_spec.1

/-- Analyticity of `antiHolPart f` on `Metric.ball (0 : ℂ) 1` when `f ∈ IsClassH`. -/
theorem IsClassH.analyticOnNhd_antiHolPart {f : ℂ → ℂ} (hf : IsClassH f) :
    AnalyticOnNhd ℂ (antiHolPart f) (ball (0 : ℂ) 1) := by
  have hh := hf.harmonicOnNhd
  unfold antiHolPart
  rw [dite_prop_pos hh]
  exact
    (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hh).choose_spec.choose_spec.2.1

/-- Differentiability of `holPart f` on `Metric.ball (0 : ℂ) 1` when `f ∈ IsClassH`. -/
theorem IsClassH.differentiableOn_holPart {f : ℂ → ℂ} (hf : IsClassH f) :
    DifferentiableOn ℂ (holPart f) (ball (0 : ℂ) 1) :=
  hf.analyticOnNhd_holPart.differentiableOn

/-- Differentiability of `antiHolPart f` on `Metric.ball (0 : ℂ) 1` when `f ∈ IsClassH`. -/
theorem IsClassH.differentiableOn_antiHolPart {f : ℂ → ℂ} (hf : IsClassH f) :
    DifferentiableOn ℂ (antiHolPart f) (ball (0 : ℂ) 1) :=
  hf.analyticOnNhd_antiHolPart.differentiableOn

/-- Vanishing of `antiHolPart f 0` when `f ∈ IsClassH`. -/
@[simp]
theorem IsClassH.antiHolPart_zero {f : ℂ → ℂ} (hf : IsClassH f) : antiHolPart f 0 = 0 := by
  have hh := hf.harmonicOnNhd
  unfold antiHolPart
  rw [dite_prop_pos hh]
  exact
    (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hh).choose_spec.choose_spec.2.2.1

/-- Canonical decomposition identity `f z = holPart f z + conj (antiHolPart f z)` on
`Metric.ball (0 : ℂ) 1` when `f ∈ IsClassH`. -/
theorem IsClassH.eq_holPart_add_conj_antiHolPart {f : ℂ → ℂ} (hf : IsClassH f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    f z = holPart f z + conj (antiHolPart f z) := by
  have hh := hf.harmonicOnNhd
  unfold holPart antiHolPart
  rw [dite_prop_pos hh, dite_prop_pos hh]
  exact
    (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hh).choose_spec.choose_spec.2.2.2
      z hz

/-- Uniqueness on `Metric.ball (0 : ℂ) 1`: any decomposition `f = h + \bar g` with `g 0 = 0`
agrees with `(holPart f, antiHolPart f)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassH.eqOn_holPart_and_antiHolPart {f h g : ℂ → ℂ} (hf : IsClassH f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    EqOn (holPart f) h (ball (0 : ℂ) 1) ∧ EqOn (antiHolPart f) g (ball (0 : ℂ) 1) := by
  refine Complex.eqOn_of_add_conj_eqOn_ball zero_lt_one
    hf.analyticOnNhd_holPart hf.analyticOnNhd_antiHolPart hh hg
    (by rw [hf.antiHolPart_zero, hg0]) fun z hz ↦ ?_
  rw [← hf.eq_holPart_add_conj_antiHolPart hz, hfg z hz]

/-- Normalization `holPart f 0 = 0` for `f ∈ IsClassH`. -/
@[simp]
theorem IsClassH.holPart_zero {f : ℂ → ℂ} (hf : IsClassH f) : holPart f 0 = 0 := by
  have hf' := hf
  obtain ⟨h, g, hh, hg, h0, _, g0, hfg⟩ := hf
  have heq := (hf'.eqOn_holPart_and_antiHolPart hh hg g0 hfg).1 (mem_ball_self zero_lt_one)
  rw [heq, h0]

/-- Normalization `f 0 = 0` for `f ∈ IsClassH`. -/
theorem IsClassH.apply_zero {f : ℂ → ℂ} (hf : IsClassH f) : f 0 = 0 := by
  rw [hf.eq_holPart_add_conj_antiHolPart (mem_ball_self zero_lt_one),
    hf.holPart_zero, hf.antiHolPart_zero, map_zero, add_zero]

/-- Normalization `deriv (holPart f) 0 = 1` for `f ∈ IsClassH`. -/
@[simp]
theorem IsClassH.deriv_holPart_zero {f : ℂ → ℂ} (hf : IsClassH f) : deriv (holPart f) 0 = 1 := by
  have hf' := hf
  obtain ⟨h, g, hh, hg, _, h1, g0, hfg⟩ := hf
  have heq := (hf'.eqOn_holPart_and_antiHolPart hh hg g0 hfg).1
  have hev : holPart f =ᶠ[𝓝 0] h := eventually_of_mem (ball_mem_nhds 0 zero_lt_one) heq
  rw [hev.deriv_eq, h1]

/-- Normalization `deriv (antiHolPart f) 0 = 0` for `f ∈ IsClassH0`. -/
@[simp]
theorem IsClassH0.deriv_antiHolPart_zero {f : ℂ → ℂ} (hf : IsClassH0 f) :
    deriv (antiHolPart f) 0 = 0 := by
  have hf' := hf.isClassH
  obtain ⟨h, g, hh, hg, _, _, g0, g1, hfg⟩ := hf
  have heq := (hf'.eqOn_holPart_and_antiHolPart hh hg g0 hfg).2
  have hev : antiHolPart f =ᶠ[𝓝 0] g := eventually_of_mem (ball_mem_nhds 0 zero_lt_one) heq
  rw [hev.deriv_eq, g1]

/-- Differential inequality of $\mathcal{P}_{\mathcal{H}}^0(M)$ in terms of `holPart f` and
`antiHolPart f`. -/
theorem IsClassPH0.re_mul_deriv_deriv_holPart {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z * deriv (deriv (antiHolPart f)) z‖ - M < (z * deriv (deriv (holPart f)) z).re := by
  have hf' := hf.isClassH0.isClassH
  obtain ⟨_, h, g, hh, hg, _, _, g0, _, hfg, hineq⟩ := hf
  have heq := hf'.eqOn_holPart_and_antiHolPart hh hg g0 hfg
  have h1 : holPart f =ᶠ[𝓝 z] h := eventually_of_mem (isOpen_ball.mem_nhds hz) heq.1
  have h2 : antiHolPart f =ᶠ[𝓝 z] g := eventually_of_mem (isOpen_ball.mem_nhds hz) heq.2
  rw [h1.deriv.deriv_eq, h2.deriv.deriv_eq]
  exact hineq z hz

/-- Constructing `IsClassPH0 M f` from `IsClassH0 f` and the differential inequality on
`holPart f` and `antiHolPart f`. -/
theorem isClassPH0_of_holPart {M : ℝ} {f : ℂ → ℂ} (hM : 0 < M) (hf0 : IsClassH0 f)
    (hineq : ∀ z ∈ ball (0 : ℂ) 1,
      ‖z * deriv (deriv (antiHolPart f)) z‖ - M < (z * deriv (deriv (holPart f)) z).re) :
    IsClassPH0 M f := by
  have hf := hf0.isClassH
  refine ⟨hM, holPart f, antiHolPart f, hf.analyticOnNhd_holPart, hf.analyticOnNhd_antiHolPart,
    hf.holPart_zero, hf.deriv_holPart_zero, hf.antiHolPart_zero, hf0.deriv_antiHolPart_zero,
    fun z hz ↦ hf.eq_holPart_add_conj_antiHolPart hz, hineq⟩

/-- The $n$-th holomorphic Maclaurin coefficient $a_n$ of `f`. -/
noncomputable def holCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Complex.taylorCoeffAtZero (holPart f) n

/-- The $n$-th antiholomorphic Maclaurin coefficient $b_n$ of `f`. -/
noncomputable def antiHolCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Complex.taylorCoeffAtZero (antiHolPart f) n

/-- Explicit formula for `holCoeff`. -/
lemma holCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    holCoeff f n = Complex.taylorCoeffAtZero (holPart f) n := rfl

/-- Explicit formula for `antiHolCoeff`. -/
lemma antiHolCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    antiHolCoeff f n = Complex.taylorCoeffAtZero (antiHolPart f) n := rfl

/-- `holCoeff f 0 = 0` for `f ∈ IsClassH`. -/
@[simp]
theorem IsClassH.holCoeff_zero {f : ℂ → ℂ} (hf : IsClassH f) : holCoeff f 0 = 0 := by
  rw [holCoeff_def, Complex.taylorCoeffAtZero_zero, hf.holPart_zero]

/-- `holCoeff f 1 = 1` for `f ∈ IsClassH`. -/
@[simp]
theorem IsClassH.holCoeff_one {f : ℂ → ℂ} (hf : IsClassH f) : holCoeff f 1 = 1 := by
  rw [holCoeff_def, Complex.taylorCoeffAtZero_one, hf.deriv_holPart_zero]

/-- `antiHolCoeff f 0 = 0` for `f ∈ IsClassH`. -/
@[simp]
theorem IsClassH.antiHolCoeff_zero {f : ℂ → ℂ} (hf : IsClassH f) : antiHolCoeff f 0 = 0 := by
  rw [antiHolCoeff_def, Complex.taylorCoeffAtZero_zero, hf.antiHolPart_zero]

/-- `antiHolCoeff f 1 = 0` for `f ∈ IsClassH0`. -/
@[simp]
theorem IsClassH0.antiHolCoeff_one {f : ℂ → ℂ} (hf : IsClassH0 f) : antiHolCoeff f 1 = 0 := by
  rw [antiHolCoeff_def, Complex.taylorCoeffAtZero_one, hf.deriv_antiHolPart_zero]

/-- Power-series identity for `holCoeff f n` against any decomposition `f = h + \bar g` (`g 0 = 0`).
-/
theorem IsClassH.holCoeff_eq {f h g : ℂ → ℂ} (hf : IsClassH f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) (n : ℕ) :
    holCoeff f n = Complex.taylorCoeffAtZero h n :=
  Complex.taylorCoeffAtZero_congr (hf.eqOn_holPart_and_antiHolPart hh hg hg0 hfg).1 n

/-- Power-series identity for `antiHolCoeff f n` against any decomposition `f = h + \bar g`
(`g 0 = 0`). -/
theorem IsClassH.antiHolCoeff_eq {f h g : ℂ → ℂ} (hf : IsClassH f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) (n : ℕ) :
    antiHolCoeff f n = Complex.taylorCoeffAtZero g n :=
  Complex.taylorCoeffAtZero_congr (hf.eqOn_holPart_and_antiHolPart hh hg hg0 hfg).2 n

/-- Series expansion `f z = z + ∑' n, a_{n+2} z^{n+2} + conj (∑' n, b_{n+2} z^{n+2})` on
`Metric.ball (0 : ℂ) 1` for `f ∈ IsClassH0`. -/
theorem IsClassH0.hasSum_holPart {f : ℂ → ℂ} (hf : IsClassH0 f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ holCoeff f (n + 2) * z ^ (n + 2)) (holPart f z - z) := by
  have hsum := Complex.hasSum_taylorCoeffAtZero_mul_pow hf.isClassH.differentiableOn_holPart hz
  have h2 := (hasSum_nat_add_iff' 2).mpr hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← holCoeff_def,
    hf.isClassH.holCoeff_zero, hf.isClassH.holCoeff_one, zero_mul, one_mul, zero_add,
    pow_one] at h2
  exact h2

/-- Series expansion `∑' n, b_{n+2} z^{n+2} = antiHolPart f z` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsClassH0`. -/
theorem IsClassH0.hasSum_antiHolPart {f : ℂ → ℂ} (hf : IsClassH0 f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ antiHolCoeff f (n + 2) * z ^ (n + 2)) (antiHolPart f z) := by
  have hsum :=
    Complex.hasSum_taylorCoeffAtZero_mul_pow hf.isClassH.differentiableOn_antiHolPart hz
  have h2 := (hasSum_nat_add_iff' 2).mpr hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← antiHolCoeff_def,
    hf.isClassH.antiHolCoeff_zero, hf.antiHolCoeff_one, zero_mul, add_zero, sub_zero] at h2
  exact h2

/-- Complex Jacobian identity `complexJacobian f z = ‖deriv (holPart f) z‖ ^ 2 -
‖deriv (antiHolPart f) z‖ ^ 2` for `f ∈ IsClassH` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsClassH.complexJacobian_eq {f : ℂ → ℂ} (hf : IsClassH f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexJacobian f z =
      ‖deriv (holPart f) z‖ ^ 2 - ‖deriv (antiHolPart f) z‖ ^ 2 := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ holPart f w + conj (antiHolPart f w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      hf.eq_holPart_add_conj_antiHolPart hw
  have hJ : Complex.complexJacobian f z =
      Complex.complexJacobian (fun w ↦ holPart f w + conj (antiHolPart f w)) z := by
    rw [Complex.complexJacobian_apply, Complex.complexJacobian_apply,
      hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar]
  rw [hJ, Complex.complexJacobian_add_conj
    (hf.differentiableOn_holPart.differentiableAt (isOpen_ball.mem_nhds hz))
    (hf.differentiableOn_antiHolPart.differentiableAt (isOpen_ball.mem_nhds hz))]

end ClassesAndDecomposition

/-! ### Real Series Closed Forms and Boundary Evaluations -/

section SeriesIdentities

/-- Partial-fraction identity `(1 : ℝ) / ((n + 2) * (n + 1)) = 1 / (n + 1) - 1 / (n + 2)`. -/
private lemma inv_mul_succ_eq_sub (n : ℕ) :
    (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2]
  ring

/-- `HasSum (fun n : ℕ ↦ r ^ (n + 2) / ((n + 2) * (n + 1))) (r + (1 - r) * Real.log (1 - r))`
for `|r| < 1`. -/
theorem hasSum_pow_div_mul_pred {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (r + (1 - r) * Real.log (1 - r)) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_natCast hr)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.cast_zero, div_zero,
    zero_add, sub_zero] at h1
  have h2 := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_natCast hr)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.cast_zero, div_zero,
    pow_one, Nat.cast_one, div_one, zero_add] at h2
  have hmul : HasSum (fun n : ℕ ↦ r * (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      (r * (-Real.log (1 - r))) := h1.mul_left r
  have hsub := hmul.sub h2
  rw [show r + (1 - r) * Real.log (1 - r) = r * -Real.log (1 - r) - (-Real.log (1 - r) - r) by
    ring]
  refine hsub.congr_fun fun n ↦ ?_
  have h1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show r ^ (n + 2) = r * r ^ (n + 1) by ring]
  push_cast
  field_simp [h1ne, h2ne]
  ring

/-- `HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * r ^ (n + 2) / ((n + 2) * (n + 1)))
(r - (1 + r) * Real.log (1 + r))` for `|r| < 1`. -/
theorem hasSum_alternating_pow_div_mul_pred {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (r - (1 + r) * Real.log (1 + r)) := by
  have h := (hasSum_pow_div_mul_pred (r := -r) (by rwa [abs_neg])).neg
  rw [show r - (1 + r) * Real.log (1 + r) = -(-r + (1 - -r) * Real.log (1 - -r)) by
    rw [sub_neg_eq_add]; ring]
  refine h.congr_fun fun n ↦ ?_
  have hneg : (-r) ^ (n + 2) = (-1 : ℝ) ^ (n + 2) * r ^ (n + 2) := by
    rw [← mul_pow, neg_one_mul]
  rw [hneg, show (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) by ring]
  ring

/-- Summability of `∑' n, 1 / ((n + 2) * (n + 1))` and its sum `1`. -/
theorem hasSum_one_div_mul_pred :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr ?_
  have hsum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, inv_mul_succ_eq_sub]
      push_cast; ring
  simp_rw [hsum]
  have hz : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa using tendsto_const_nhds.sub hz

/-- Closed form of the boundary alternating series `\sum_{n=2}^\infty \frac{(-1)^{n-1}}{n(n-1)}
= 1 - 2 \log 2`. -/
theorem hasSum_alternating_one_div_mul_pred :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (1 - 2 * Real.log 2) := by
  let f : ℕ → ℝ → ℝ := fun n r ↦
    (-1 : ℝ) ^ (n + 1) * r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))
  let F : ℝ → ℝ := fun r ↦ ∑' n : ℕ, f n r
  let G : ℝ → ℝ := fun r ↦ r - (1 + r) * Real.log (1 + r)
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow (n + 2)) |>.div_const _
      ).continuousOn) hasSum_one_div_mul_pred.summable fun n r hr ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_nonneg hr.1, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hr.1 hr.2) (by positivity)
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (continuousOn_id.sub ((continuousOn_const.add continuousOn_id).mul
      (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx ↦ by
        dsimp; linarith [hx.1]))).mono Subset.rfl
  have heq_Ico : Set.EqOn F G (Ico (0 : ℝ) 1) := fun r hr ↦
    (hasSum_alternating_pow_div_mul_pred (by rw [abs_of_nonneg hr.1]; exact hr.2)).tsum_eq
  have hlimF : Tendsto F (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (F 1)) :=
    (hF_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  have hlimG : Tendsto G (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (G 1)) :=
    (hG_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  have hF1 : F 1 = G 1 := by
    have hnb : NeBot (𝓝[Ico (0 : ℝ) 1] (1 : ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico zero_lt_one.ne]; simp)
    exact tendsto_nhds_unique (hlimF.congr' (eventually_mem_nhdsWithin.mono fun _ hx ↦ heq_Ico hx))
      hlimG
  have hs1 : Summable (fun n : ℕ ↦ f n 1) :=
    hasSum_one_div_mul_pred.summable.of_norm_bounded fun n ↦ by
      simp only [f, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))]
      exact le_rfl
  have hG1 : G 1 = 1 - 2 * Real.log 2 := by
    dsimp only [G]; ring_nf
  rw [← hG1, ← hF1]
  exact hs1.hasSum.congr_fun fun n ↦ by dsimp only [f]; ring

/-- Real dilogarithm series identity for `|x| ≤ 1`:
`\sum_{n=0}^\infty x^{n+1}/(n+1)^2 = (TauCeti.Polylog.polylog 2 (x : ℂ)).re`. -/
theorem hasSum_real_dilog {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2)
      (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by
  have hcx : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have h := Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hcx)
  refine h.congr_fun fun n ↦ ?_
  have hcast : ((x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) =
      ((x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]

/-- Area series identity: for `r ∈ [0, 1)`,
`\sum_{n=2}^\infty r^{2n} / (n (n - 1)^2) = r^2 * Re(Li₂(r^2)) - r^2 - (1 - r^2) * log(1 - r^2)`.
-/
theorem hasSum_area_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
      (r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re - r ^ 2 -
        (1 - r ^ 2) * Real.log (1 - r ^ 2)) := by
  have hr2_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    nlinarith
  have h_log1 : HasSum (fun n : ℕ ↦ (r ^ 2) ^ (n + 2) / ((n + 2 : ℕ) : ℝ))
      (-Real.log (1 - r ^ 2) - r ^ 2) := by
    have h := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_natCast hr2_abs)
    simpa [Finset.sum_range_succ, Finset.sum_range_zero] using h
  have h_log2 : HasSum (fun n : ℕ ↦ (r ^ 2) * ((r ^ 2) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      (r ^ 2 * (-Real.log (1 - r ^ 2))) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_natCast hr2_abs)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.cast_zero, div_zero,
      zero_add, sub_zero] at h
    exact h.mul_left (r ^ 2)
  have h_dilog : HasSum (fun n : ℕ ↦ (r ^ 2) * ((r ^ 2) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2))
      (r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re) :=
    (hasSum_real_dilog hr2_abs.le).mul_left (r ^ 2)
  have hcomb := (h_log1.sub h_log2).add h_dilog
  rw [show r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re - r ^ 2 -
      (1 - r ^ 2) * Real.log (1 - r ^ 2) =
      (-Real.log (1 - r ^ 2) - r ^ 2) - r ^ 2 * -Real.log (1 - r ^ 2) +
        r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re by ring]
  refine hcomb.congr_fun fun n ↦ ?_
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show r ^ (2 * (n + 2)) = (r ^ 2) ^ (n + 2) by rw [← pow_mul]]
  rw [show (r ^ 2) ^ (n + 2) = (r ^ 2) * (r ^ 2) ^ (n + 1) by ring]
  push_cast
  field_simp [h1, h2]
  ring

/-- Refined Bohr series identity: for `r ∈ [0, 1)`,
`\sum_{n=2}^\infty r^{2n} / (n^2 (n - 1)^2) = -3r^2 - 2(1 - r^2)log(1 - r^2) + (1 + r^2) Li₂(r^2)`.
-/
theorem hasSum_refined_bohr_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))
      (-3 * r ^ 2 - 2 * (1 - r ^ 2) * Real.log (1 - r ^ 2) +
        (1 + r ^ 2) * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re) := by
  have hr2_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    nlinarith
  have h_li_n2 : HasSum (fun n : ℕ ↦ (r ^ 2) ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ 2)
      ((TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re - r ^ 2) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_real_dilog hr2_abs.le)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.cast_one,
      one_pow, div_one] at h
    exact h.congr_fun fun n ↦ by
      rw [show n + 1 + 1 = n + 2 by ring]
  have h_li_n1 : HasSum (fun n : ℕ ↦ (r ^ 2) * ((r ^ 2) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2))
      (r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re) :=
    (hasSum_real_dilog hr2_abs.le).mul_left (r ^ 2)
  have h_log_n1 : HasSum (fun n : ℕ ↦ 2 * (r ^ 2) * ((r ^ 2) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      (2 * r ^ 2 * (-Real.log (1 - r ^ 2))) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_natCast hr2_abs)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.cast_zero, div_zero,
      zero_add, sub_zero] at h
    exact h.mul_left (2 * r ^ 2)
  have h_log_n2 : HasSum (fun n : ℕ ↦ 2 * ((r ^ 2) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)))
      (2 * (-Real.log (1 - r ^ 2) - r ^ 2)) := by
    have h := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_natCast hr2_abs)
    simpa [Finset.sum_range_succ, Finset.sum_range_zero] using h.mul_left 2
  have hcomb := ((h_li_n2.add h_li_n1).sub h_log_n1).add h_log_n2
  rw [show -3 * r ^ 2 - 2 * (1 - r ^ 2) * Real.log (1 - r ^ 2) +
      (1 + r ^ 2) * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re =
      ((TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re - r ^ 2 +
        r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re) -
        2 * r ^ 2 * -Real.log (1 - r ^ 2) + 2 * (-Real.log (1 - r ^ 2) - r ^ 2) by ring]
  refine hcomb.congr_fun fun n ↦ ?_
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show r ^ (2 * (n + 2)) = (r ^ 2) ^ (n + 2) by rw [← pow_mul]]
  rw [show (r ^ 2) ^ (n + 2) = (r ^ 2) * (r ^ 2) ^ (n + 1) by ring]
  push_cast
  field_simp [h1, h2]
  ring

end SeriesIdentities

/-! ### Extremal Mapping $f_M$ and Non-Holomorphic Polynomial Witness -/

section ExtremalAndWitness

/-- The extremal analytic function $f_M(z) = z + 2M(z + (1 - z)\log(1 - z)) =
z + 2M \sum_{n=2}^\infty \frac{z^n}{n(n-1)}$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def extremalHarmonic (M : ℝ) (z : ℂ) : ℂ :=
  z + (2 * M : ℂ) * (z + (1 - z) * Complex.log (1 - z))

/-- Definitional formula for `extremalHarmonic`. -/
lemma extremalHarmonic_def (M : ℝ) (z : ℂ) :
    extremalHarmonic M z = z + (2 * M : ℂ) * (z + (1 - z) * Complex.log (1 - z)) := rfl

/-- `extremalHarmonic M 0 = 0`. -/
@[simp]
lemma extremalHarmonic_zero (M : ℝ) : extremalHarmonic M 0 = 0 := by
  simp [extremalHarmonic]

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [mem_ball_zero_iff] at hz
  refine Or.inl ?_
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- First derivative of `extremalHarmonic M` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_extremalHarmonic (M : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (extremalHarmonic M) (1 - (2 * M : ℂ) * Complex.log (1 - z)) z := by
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_ball hz
  have h1sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id z).neg.const_add (1 : ℂ))
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hslit).comp z h1sub
  have hmul : HasDerivAt (fun w : ℂ ↦ (1 - w) * Complex.log (1 - w))
      ((-1) * Complex.log (1 - z) + (1 - z) * ((1 - z)⁻¹ * (-1))) z :=
    h1sub.mul hlog
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hmul' : HasDerivAt (fun w : ℂ ↦ (1 - w) * Complex.log (1 - w))
      (-Complex.log (1 - z) - 1) z := by
    convert hmul using 1
    field_simp [hne]
    ring
  have htot := (hasDerivAt_id z).add (((hasDerivAt_id z).add hmul').const_mul (2 * M : ℂ))
  refine htot.congr_deriv ?_
  ring

/-- Second derivative of `extremalHarmonic M` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_deriv_extremalHarmonic (M : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (deriv (extremalHarmonic M)) ((2 * M : ℂ) / (1 - z)) z := by
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_ball hz
  have h1sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id z).neg.const_add (1 : ℂ))
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hslit).comp z h1sub
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - (2 * M : ℂ) * Complex.log (1 - w))
      (-((2 * M : ℂ) * ((1 - z)⁻¹ * (-1)))) z :=
    ((hlog.const_mul (2 * M : ℂ)).const_sub 1).congr_deriv (by ring)
  have hev : deriv (extremalHarmonic M) =ᶠ[𝓝 z]
      fun w ↦ 1 - (2 * M : ℂ) * Complex.log (1 - w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      (hasDerivAt_extremalHarmonic M hw).deriv
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

/-- Analyticity of `extremalHarmonic M` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_extremalHarmonic (M : ℝ) :
    AnalyticOnNhd ℂ (extremalHarmonic M) (ball (0 : ℂ) 1) :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_extremalHarmonic M hz).differentiableAt.differentiableWithinAt)
    isOpen_ball)

/-- Membership `extremalHarmonic M ∈ IsClassPH0 M` for every `0 < M`. -/
theorem isClassPH0_extremalHarmonic {M : ℝ} (hM : 0 < M) :
    IsClassPH0 M (extremalHarmonic M) := by
  refine ⟨hM, extremalHarmonic M, 0, analyticOnNhd_extremalHarmonic M, analyticOnNhd_const,
    extremalHarmonic_zero M, ?_, rfl, ?_, fun z _ ↦ by simp, fun z hz ↦ ?_⟩
  · simpa using (hasDerivAt_extremalHarmonic M (mem_ball_self zero_lt_one)).deriv
  · simp
  · have hzero : (z * deriv (deriv (0 : ℂ → ℂ)) z) = 0 := by simp
    rw [hzero, norm_zero, zero_sub,
      (hasDerivAt_deriv_extremalHarmonic M hz).deriv]
    have hre : -(1 / 2 : ℝ) < (z / (1 - z)).re := by
      have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
      have hnorm : ‖z‖ ^ 2 < 1 := by
        have := mem_ball_zero_iff.mp hz
        nlinarith [norm_nonneg z]
      have hpos : 0 < ((1 + z) / (1 - z)).re := by
        have hconj_ne : conj (1 - z) ≠ 0 := fun hc ↦
          hne (by simpa using congrArg conj hc)
        have hid : ((1 + z) / (1 - z)) =
            ((1 + z) * conj (1 - z)) / (Complex.normSq (1 - z) : ℂ) := by
          rw [← mul_div_mul_right (1 + z) (1 - z) hconj_ne, Complex.mul_conj]
        rw [hid, Complex.div_ofReal_re, Complex.mul_re]
        have hns : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
        refine div_pos ?_ hns
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
          Complex.conj_re, Complex.sub_re, Complex.conj_im, Complex.sub_im, zero_sub]
        have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
        nlinarith
      have heq : (1 + z) / (1 - z) = 1 + 2 * (z / (1 - z)) := by
        field_simp [hne]; ring
      rw [heq, Complex.add_re, Complex.one_re, Complex.mul_re] at hpos
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hpos
      linarith
    have heq2 : (z * ((2 * M : ℂ) / (1 - z))).re = 2 * M * (z / (1 - z)).re := by
      rw [show z * ((2 * M : ℂ) / (1 - z)) = ((2 * M : ℝ) : ℂ) * (z / (1 - z)) by
        push_cast; ring]
      simp [Complex.mul_re]
    rw [heq2]
    nlinarith

/-- Maclaurin expansion of `extremalHarmonic M`: for `z ∈ Metric.ball (0 : ℂ) 1`,
`HasSum (fun n : ℕ ↦ (2 * M : ℂ) * z ^ (n + 2) / ((n + 2) * (n + 1))) (extremalHarmonic M z - z)`.
-/
theorem hasSum_extremalHarmonic {M : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((2 * M : ℂ) / (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ))) * z ^ (n + 2))
      (extremalHarmonic M z - z) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog1 : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hz'
  have hlog2 := (hasSum_nat_add_iff' 1).mpr hlog1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_one, Nat.cast_one, div_one] at hlog2
  have hlog_mul : HasSum (fun n : ℕ ↦ z * (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)))
      (z * (-Complex.log (1 - z))) := hlog1.mul_left z
  have hdiff := hlog_mul.sub hlog2
  have hmul : HasSum (fun n : ℕ ↦
      (2 * M : ℂ) * (z * (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) -
        z ^ (n + 1 + 1) / ((n + 1 + 1 : ℕ) : ℂ)))
      ((2 * M : ℂ) * (z * (-Complex.log (1 - z)) - (-Complex.log (1 - z) - z))) :=
    hdiff.mul_left (2 * M : ℂ)
  rw [show extremalHarmonic M z - z =
      (2 * M : ℂ) * (z * (-Complex.log (1 - z)) - (-Complex.log (1 - z) - z)) by
    rw [extremalHarmonic_def]; ring]
  refine hmul.congr_fun fun n ↦ ?_
  have h1ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2ne : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [show n + 1 + 1 = n + 2 by ring, show z ^ (n + 2) = z * z ^ (n + 1) by ring]
  push_cast
  field_simp [h1ne, h2ne]
  ring

/-- Explicit holomorphic and antiholomorphic coefficients of `extremalHarmonic M`. -/
theorem holCoeff_extremalHarmonic {M : ℝ} (hM : 0 < M) (n : ℕ) :
    holCoeff (extremalHarmonic M) (n + 2) =
      (2 * M : ℂ) / (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
  have hf := (isClassPH0_extremalHarmonic hM).isClassH0.isClassH
  rw [hf.holCoeff_eq (analyticOnNhd_extremalHarmonic M) analyticOnNhd_const rfl
    (fun _ _ ↦ by simp)]
  let c : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else if k = 1 then 1
    else (2 * M : ℂ) / ((k : ℂ) * ((k - 1 : ℕ) : ℂ))
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ c k * z ^ k) (extremalHarmonic M z) := by
    intro z hz
    have h0 : HasSum (fun k : ℕ ↦ c k * z ^ k) (extremalHarmonic M z) := by
      rw [← hasSum_nat_add_iff' 2]
      simpa [Finset.sum_range_succ, Finset.sum_range_zero, c] using
        hasSum_extremalHarmonic (M := M) hz
    exact h0
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt (extremalHarmonic M) p 0 :=
    hasFPowerSeriesAt_iff.mpr <|
      (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hsum).mono fun z hz ↦ by
        rw [zero_add]
        exact hz.congr_fun fun k ↦ by simp [p, mul_comm]
  have heq : Complex.taylorCoeffAtZero (extremalHarmonic M) (n + 2) = c (n + 2) := by
    simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
      (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff (n + 2))
      (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)
  simpa [c] using heq

/-- The antiholomorphic coefficients of `extremalHarmonic M` all vanish. -/
@[simp]
theorem antiHolCoeff_extremalHarmonic {M : ℝ} (hM : 0 < M) (n : ℕ) :
    antiHolCoeff (extremalHarmonic M) n = 0 := by
  have hf := (isClassPH0_extremalHarmonic hM).isClassH0.isClassH
  rw [hf.antiHolCoeff_eq (analyticOnNhd_extremalHarmonic M) analyticOnNhd_const rfl
    (fun _ _ ↦ by simp)]
  simp

/-- Real-axis value of `extremalHarmonic M` at `(r : ℂ)` (`|r| < 1`):
`extremalHarmonic M (r : ℂ) = ((r + 2 * M * (r + (1 - r) * Real.log (1 - r)) : ℝ) : ℂ)`. -/
theorem extremalHarmonic_ofReal {M r : ℝ} (hr : |r| < 1) :
    extremalHarmonic M (r : ℂ) =
      ((r + 2 * M * (r + (1 - r) * Real.log (1 - r)) : ℝ) : ℂ) := by
  have h1r : 0 < 1 - r := by linarith [abs_lt.mp hr]
  rw [extremalHarmonic_def, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log h1r.le]
  push_cast
  ring

/-- A genuine non-holomorphic polynomial witness in $\mathcal{P}_{\mathcal{H}}^0(M)$:
$f(z) = z + \frac{M}{4} z^2 + \frac{M}{4} \bar{z}^2$ for any $M > 0$. -/
noncomputable def polyWitness (M : ℝ) (z : ℂ) : ℂ :=
  z + (M / 4 : ℂ) * z ^ 2 + (M / 4 : ℂ) * (conj z) ^ 2

/-- Definitional formula for `polyWitness`. -/
lemma polyWitness_def (M : ℝ) (z : ℂ) :
    polyWitness M z = z + (M / 4 : ℂ) * z ^ 2 + (M / 4 : ℂ) * (conj z) ^ 2 := rfl

/-- `polyWitness M ∈ IsClassPH0 M` for every `0 < M`. -/
theorem isClassPH0_polyWitness {M : ℝ} (hM : 0 < M) : IsClassPH0 M (polyWitness M) := by
  let h : ℂ → ℂ := fun z ↦ z + (M / 4 : ℂ) * z ^ 2
  let g : ℂ → ℂ := fun z ↦ (M / 4 : ℂ) * z ^ 2
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    ((differentiable_id (𝕜 := ℂ)).add
      ((differentiable_const (M / 4 : ℂ)).mul (differentiable_pow 2))
    ).differentiableOn.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    ((differentiable_const (M / 4 : ℂ)).mul (differentiable_pow 2)
    ).differentiableOn.analyticOnNhd isOpen_ball
  have hh_d : ∀ z : ℂ, deriv h z = 1 + (M / 2 : ℂ) * z := fun z ↦ by
    have hd : HasDerivAt h (1 + (M / 4 : ℂ) * (2 * z ^ 1)) z :=
      (hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul (M / 4 : ℂ))
    rw [hd.deriv]; ring
  have hg_d : ∀ z : ℂ, deriv g z = (M / 2 : ℂ) * z := fun z ↦ by
    have hd : HasDerivAt g ((M / 4 : ℂ) * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul (M / 4 : ℂ)
    rw [hd.deriv]; ring
  have hh_dd : ∀ z : ℂ, deriv (deriv h) z = (M / 2 : ℂ) := fun z ↦ by
    rw [show deriv h = fun w ↦ 1 + (M / 2 : ℂ) * w from funext hh_d]
    have hd : HasDerivAt (fun w ↦ 1 + (M / 2 : ℂ) * w) (0 + (M / 2 : ℂ) * 1) z :=
      (hasDerivAt_const z 1).add ((hasDerivAt_id z).const_mul (M / 2 : ℂ))
    simp [hd.deriv]
  have hg_dd : ∀ z : ℂ, deriv (deriv g) z = (M / 2 : ℂ) := fun z ↦ by
    rw [show deriv g = fun w ↦ (M / 2 : ℂ) * w from funext hg_d]
    have hd : HasDerivAt (fun w ↦ (M / 2 : ℂ) * w) ((M / 2 : ℂ) * 1) z :=
      (hasDerivAt_id z).const_mul (M / 2 : ℂ)
    simp [hd.deriv]
  refine ⟨hM, h, g, hh_an, hg_an, by simp [h], by simp [hh_d], by simp [g], by simp [hg_d],
    fun z _ ↦ ?_, fun z hz ↦ ?_⟩
  · simp [polyWitness, h, g, map_mul, map_pow, map_div₀, map_ofNat]
  · rw [hh_dd, hg_dd, norm_mul]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : ‖(M / 2 : ℂ)‖ = M / 2 := by
      rw [show (M / 2 : ℂ) = ((M / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by linarith)]
    have hre1 : -(M / 2) ≤ (z * (M / 2 : ℂ)).re := by
      have hle : |(z * (M / 2 : ℂ)).re| ≤ ‖z * (M / 2 : ℂ)‖ := Complex.abs_re_le_norm _
      rw [norm_mul, hnorm] at hle
      have : ‖z‖ * (M / 2) ≤ M / 2 := by nlinarith
      linarith [abs_le.mp (hle.trans this)]
    rw [hnorm]
    nlinarith

end ExtremalAndWitness

end Papers.arxiv_2104_04509
