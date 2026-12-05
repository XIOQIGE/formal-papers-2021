module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation

/-!
# Open Michaelis--Menten Reaction Mechanism: Carriers, Mass-Action Network, and Nullclines

Core definitions and Section 2 derivations for the deterministic mass-action ODE model of
the open Michaelis--Menten reaction mechanism (`arXiv:2101.05532` v1, `openMM1.tex`, §2, §3.1,
§4.2–4.3):
$$
  \dot{s} = k_0 - k_1 (e_T - c) s + k_{-1} c, \qquad
  \dot{c} = k_1 (e_T - c) s - (k_{-1} + k_2) c,
$$
and its four-species canonical `ODE.MassActionNetwork` realization on species $(E, S, C, P)$.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates`: rate constants $(k_0, e_T, k_1, k_2, k_{-1})$ with
  positivity/nonnegativity predicates `IsNonneg`, `IsPos`, and genericity predicate `IsGeneric`.
* `Papers.arxiv_2101_05532.ReactionRates.openMMNetwork`: realization of \eqref{mm1} as a
  canonical `ODE.MassActionNetwork (Fin 4) (Fin 5) (Fin 4) ℝ`, matching `fullField`, preserving
  nonnegativity, coinciding with `ODE.michaelisMentenNetwork` when $k_0 = 0$, and carrying exact
  stoichiometric conservation laws (`enzyme_conservation`, `closed_substrate_conservation`).
* `Papers.arxiv_2101_05532.ReactionRates.sDot`, `cDot`, `field`, `fullField`,
  `closed_dimensionless_reduction`: reduced planar flow, closed limit ($k_0 = 0$), and
  Heineken--Tsuchiya--Aris dimensionless form.
* `Papers.arxiv_2101_05532.ReactionRates.stationaryPt`, `jacobianAt`, `cNullcline`, `sNullcline`,
  `firstQuadrant`, `invariantStrip`, `wedge`, `exSubcritical`, `exSupercritical`: equilibrium,
  linearization, nullclines, invariant domains, and benchmark rate instances from Figure 1.

## Source correspondence

* `openMM1.tex` §2, ``–`` (lines 181–245): `ReactionRates`,
  `openMMNetwork`, `fullField`, `field`, `enzyme_conservation`, `closed_substrate_conservation`,
  `closed_dimensionless_reduction`, `sQSSARhs`, `km`, `exSubcritical`, `exSupercritical`.
* `openMM1.tex` §3.1, ``, `` (lines 268–274): `IsGeneric`,
  `stationaryPt`, `jacobianAt`.
* `openMM1.tex` §4.2–§4.3, ``, ``, ``,
  `` (lines 386, 448–459): `cNullcline`, `sNullcline`, `firstQuadrant`,
  `invariantStrip`, `wedge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Matrix Set

/-- Rate constants and total enzyme concentration $(k_0, e_T, k_1, k_2, k_{-1}) \in \mathbb{R}^5$
for the open Michaelis--Menten reaction mechanism. -/
@[ext]
structure ReactionRates where
  /-- Constant substrate influx rate $k_0$. -/
  k0 : ℝ
  /-- Total enzyme concentration $e_T$. -/
  eT : ℝ
  /-- Enzyme--substrate association rate constant $k_1$. -/
  k1 : ℝ
  /-- Catalytic turnover rate constant $k_2$. -/
  k2 : ℝ
  /-- Enzyme--substrate dissociation rate constant $k_{-1}$. -/
  km1 : ℝ

namespace ReactionRates

/-- Nonnegativity of all parameters $k_0, e_T, k_1, k_2, k_{-1} \ge 0$. -/
def IsNonneg (r : ReactionRates) : Prop :=
  0 ≤ r.k0 ∧ 0 ≤ r.eT ∧ 0 ≤ r.k1 ∧ 0 ≤ r.k2 ∧ 0 ≤ r.km1

theorem isNonneg_def (r : ReactionRates) :
    r.IsNonneg = (0 ≤ r.k0 ∧ 0 ≤ r.eT ∧ 0 ≤ r.k1 ∧ 0 ≤ r.k2 ∧ 0 ≤ r.km1) := by rfl

@[simp, grind =]
theorem isNonneg_iff {r : ReactionRates} :
    r.IsNonneg ↔ 0 ≤ r.k0 ∧ 0 ≤ r.eT ∧ 0 ≤ r.k1 ∧ 0 ≤ r.k2 ∧ 0 ≤ r.km1 := by rfl

/-- Strict positivity of all five parameters $k_0, e_T, k_1, k_2, k_{-1} > 0$. -/
def IsPos (r : ReactionRates) : Prop :=
  0 < r.k0 ∧ 0 < r.eT ∧ 0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.km1

theorem isPos_def (r : ReactionRates) :
    r.IsPos = (0 < r.k0 ∧ 0 < r.eT ∧ 0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.km1) := by rfl

@[simp, grind =]
theorem isPos_iff {r : ReactionRates} :
    r.IsPos ↔ 0 < r.k0 ∧ 0 < r.eT ∧ 0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.km1 := by rfl

theorem IsPos.isNonneg {r : ReactionRates} (hr : r.IsPos) : r.IsNonneg := by
  rw [isNonneg_iff]; rw [isPos_iff] at hr
  exact ⟨hr.1.le, hr.2.1.le, hr.2.2.1.le, hr.2.2.2.1.le, hr.2.2.2.2.le⟩

/-- Genericity conditions $k_1 \neq 0$, $k_2 \neq 0$, and $k_2 e_T - k_0 \neq 0$. -/
def IsGeneric (r : ReactionRates) : Prop :=
  r.k1 ≠ 0 ∧ r.k2 ≠ 0 ∧ r.k2 * r.eT - r.k0 ≠ 0

theorem isGeneric_def (r : ReactionRates) :
    r.IsGeneric = (r.k1 ≠ 0 ∧ r.k2 ≠ 0 ∧ r.k2 * r.eT - r.k0 ≠ 0) := by rfl

@[simp, grind =]
theorem isGeneric_iff {r : ReactionRates} :
    r.IsGeneric ↔ r.k1 ≠ 0 ∧ r.k2 ≠ 0 ∧ r.k2 * r.eT - r.k0 ≠ 0 := by rfl

/-- Michaelis constant $K_M = (k_{-1} + k_2) / k_1$. -/
noncomputable def km (r : ReactionRates) : ℝ := (r.km1 + r.k2) / r.k1

theorem km_def (r : ReactionRates) : r.km = (r.km1 + r.k2) / r.k1 := by rfl

/-- Dissociation (quasi-equilibrium) constant $K_S = K_E = k_{-1} / k_1$. -/
noncomputable def ks (r : ReactionRates) : ℝ := r.km1 / r.k1

theorem ks_def (r : ReactionRates) : r.ks = r.km1 / r.k1 := by rfl

/-- Substrate rate $\dot{s}(s, c) = k_0 - k_1 (e_T - c) s + k_{-1} c$. -/
def sDot (r : ReactionRates) (s c : ℝ) : ℝ :=
  r.k0 - r.k1 * (r.eT - c) * s + r.km1 * c

theorem sDot_def (r : ReactionRates) :
    r.sDot = fun s c ↦ r.k0 - r.k1 * (r.eT - c) * s + r.km1 * c := by rfl

@[simp, grind =]
theorem sDot_apply (r : ReactionRates) (s c : ℝ) :
    r.sDot s c = r.k0 - r.k1 * (r.eT - c) * s + r.km1 * c := by rfl

/-- Complex rate $\dot{c}(s, c) = k_1 (e_T - c) s - (k_{-1} + k_2) c$. -/
def cDot (r : ReactionRates) (s c : ℝ) : ℝ :=
  r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c

theorem cDot_def (r : ReactionRates) :
    r.cDot = fun s c ↦ r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c := by rfl

@[simp, grind =]
theorem cDot_apply (r : ReactionRates) (s c : ℝ) :
    r.cDot s c = r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c := by rfl

/-- Reduced two-dimensional open Michaelis--Menten vector field on
$\mathbb{R} \times \mathbb{R}$. -/
def field (r : ReactionRates) (x : ℝ × ℝ) : ℝ × ℝ :=
  (r.sDot x.1 x.2, r.cDot x.1 x.2)

theorem field_def (r : ReactionRates) :
    r.field = fun x ↦ (r.sDot x.1 x.2, r.cDot x.1 x.2) := by rfl

@[simp, grind =]
theorem field_apply (r : ReactionRates) (x : ℝ × ℝ) :
    r.field x = (r.sDot x.1 x.2, r.cDot x.1 x.2) := by rfl

/-- Sum of substrate and complex rates: $\dot{s} + \dot{c} = k_0 - k_2 c$. -/
theorem sDot_add_cDot (r : ReactionRates) (s c : ℝ) :
    r.sDot s c + r.cDot s c = r.k0 - r.k2 * c := by
  simp only [sDot_apply, cDot_apply]; ring

/-- Four-species mass-action vector field on $(s, c, e, p)$. -/
def fullField (r : ReactionRates) (y : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let s := y.1
  let c := y.2.1
  let e := y.2.2.1
  (r.k0 - r.k1 * e * s + r.km1 * c,
   r.k1 * e * s - (r.km1 + r.k2) * c,
   -r.k1 * e * s + (r.km1 + r.k2) * c,
   r.k2 * c)

theorem fullField_def (r : ReactionRates) :
    r.fullField = fun y ↦
      (r.k0 - r.k1 * y.2.2.1 * y.1 + r.km1 * y.2.1,
       r.k1 * y.2.2.1 * y.1 - (r.km1 + r.k2) * y.2.1,
       -r.k1 * y.2.2.1 * y.1 + (r.km1 + r.k2) * y.2.1,
       r.k2 * y.2.1) := by rfl

@[simp, grind =]
theorem fullField_apply (r : ReactionRates) (s c e pr : ℝ) :
    r.fullField (s, c, e, pr) =
      (r.k0 - r.k1 * e * s + r.km1 * c,
       r.k1 * e * s - (r.km1 + r.k2) * c,
       -r.k1 * e * s + (r.km1 + r.k2) * c,
       r.k2 * c) := by rfl

/-- Canonical `ODE.MassActionNetwork` realization of the open Michaelis--Menten reaction
$\emptyset \xrightarrow{k_0} S$, $E + S \xrightleftharpoons[k_{-1}]{k_1} C \xrightarrow{k_2} E + P$,
with species `(0: E, 1: S, 2: C, 3: P)`, complexes `(0: ∅, 1: S, 2: E+S, 3: C, 4: E+P)`, and
reactions `(0: ∅→S, 1: E+S→C, 2: C→E+S, 3: C→E+P)`. -/
def openMMNetwork (r : ReactionRates) : ODE.MassActionNetwork (Fin 4) (Fin 5) (Fin 4) ℝ where
  complexMatrix := Matrix.of fun i u ↦
    match i, u with
    | 1, 1 => 1 | 0, 2 => 1 | 1, 2 => 1 | 2, 3 => 1 | 0, 4 => 1 | 3, 4 => 1 | _, _ => 0
  sourceComplex := ![0, 2, 3, 3]
  targetComplex := ![1, 3, 2, 4]
  rate := ![r.k0, r.k1, r.km1, r.k2]

theorem openMMNetwork_def (r : ReactionRates) :
    r.openMMNetwork =
      { complexMatrix := Matrix.of fun i u ↦
          match i, u with
          | 1, 1 => 1 | 0, 2 => 1 | 1, 2 => 1 | 2, 3 => 1 | 0, 4 => 1 | 3, 4 => 1 | _, _ => 0
        sourceComplex := ![0, 2, 3, 3]
        targetComplex := ![1, 3, 2, 4]
        rate := ![r.k0, r.k1, r.km1, r.k2] } := by rfl

@[simp, grind =]
theorem openMMNetwork_complexMatrix (r : ReactionRates) :
    r.openMMNetwork.complexMatrix = Matrix.of fun i u ↦
      match i, u with
      | 1, 1 => 1 | 0, 2 => 1 | 1, 2 => 1 | 2, 3 => 1 | 0, 4 => 1 | 3, 4 => 1 | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem openMMNetwork_sourceComplex (r : ReactionRates) :
    r.openMMNetwork.sourceComplex = ![0, 2, 3, 3] := by rfl

@[simp, grind =]
theorem openMMNetwork_targetComplex (r : ReactionRates) :
    r.openMMNetwork.targetComplex = ![1, 3, 2, 4] := by rfl

@[simp, grind =]
theorem openMMNetwork_rate (r : ReactionRates) :
    r.openMMNetwork.rate = ![r.k0, r.k1, r.km1, r.k2] := by rfl

/-- Distinct complexes in `openMMNetwork`. -/
theorem hasDistinctComplexes_openMMNetwork (r : ReactionRates) :
    r.openMMNetwork.HasDistinctComplexes := by
  rw [ODE.MassActionNetwork.hasDistinctComplexes_iff_forall]
  intro u v huv
  fin_cases u <;> fin_cases v <;> try rfl
  all_goals exact False.elim (by
    have h0 := huv 0; have h1 := huv 1; have h2 := huv 2; simp_all)

/-- Looplessness of `openMMNetwork`. -/
theorem isLoopless_openMMNetwork (r : ReactionRates) : r.openMMNetwork.IsLoopless := by
  rw [ODE.MassActionNetwork.isLoopless_def]
  intro j; fin_cases j <;> simp

/-- Rate nonnegativity on `openMMNetwork` matches nonnegativity of the reaction rates
`(k0, k1, k2, km1)`. -/
theorem hasNonnegRates_openMMNetwork_iff (r : ReactionRates) :
    r.openMMNetwork.HasNonnegRates ↔ 0 ≤ r.k0 ∧ 0 ≤ r.k1 ∧ 0 ≤ r.k2 ∧ 0 ≤ r.km1 := by
  rw [ODE.MassActionNetwork.hasNonnegRates_def]
  constructor
  · intro h; exact ⟨h 0, h 1, h 3, h 2⟩
  · rintro ⟨hk0, hk1, hk2, hkm1⟩ j
    fin_cases j <;> simp [hk0, hk1, hk2, hkm1]

/-- Strict rate positivity on `openMMNetwork` matches strict positivity of `(k0, k1, k2, km1)`. -/
theorem hasPosRates_openMMNetwork_iff (r : ReactionRates) :
    r.openMMNetwork.HasPosRates ↔ 0 < r.k0 ∧ 0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.km1 := by
  rw [ODE.MassActionNetwork.hasPosRates_def]
  constructor
  · intro h; exact ⟨h 0, h 1, h 3, h 2⟩
  · rintro ⟨hk0, hk1, hk2, hkm1⟩ j
    fin_cases j <;> simp [hk0, hk1, hk2, hkm1]

/-- Explicit mass-action drift of `r.openMMNetwork` matching `fullField` (with species indexed
`(0: E, 1: S, 2: C, 3: P)`). -/
@[simp, grind =]
theorem massActionDrift_openMMNetwork (r : ReactionRates) (x : Fin 4 → ℝ) :
    r.openMMNetwork.massActionDrift x =
      ![-r.k1 * x 0 * x 1 + (r.km1 + r.k2) * x 2,
        r.k0 - r.k1 * x 0 * x 1 + r.km1 * x 2,
        r.k1 * x 0 * x 1 - (r.km1 + r.k2) * x 2,
        r.k2 * x 2] := by
  ext i
  fin_cases i <;>
    simp [ODE.MassActionNetwork.massActionDrift_apply, ODE.MassActionNetwork.massActionFlux_def,
      ODE.MassActionNetwork.complexMonomial_def,
      ODE.MassActionNetwork.stoichiometricMatrixRing_apply, Fin.sum_univ_four,
      Fin.prod_univ_four] <;>
    ring

/-- When $k_0 = 0$, the mass-action drift of `r.openMMNetwork` agrees identically with the
irreversible-product `ODE.michaelisMentenNetwork r.k1 r.km1 r.k2 0` from `PaperLib`. -/
theorem massActionDrift_openMMNetwork_closed (r : ReactionRates) (hk0 : r.k0 = 0)
    (x : Fin 4 → ℝ) :
    r.openMMNetwork.massActionDrift x =
      (ODE.michaelisMentenNetwork r.k1 r.km1 r.k2 0).massActionDrift x := by
  rw [massActionDrift_openMMNetwork, ODE.massActionDrift_michaelisMentenNetwork, hk0]
  ext i
  fin_cases i <;> simp; ring

/-- Total enzyme `e + c` is a stoichiometric first integral of `openMMNetwork` for all rates. -/
theorem isStoichiometricFirstIntegral_enzyme_openMMNetwork (r : ReactionRates) :
    r.openMMNetwork.IsStoichiometricFirstIntegral (![1, 0, 1, 0] : Fin 4 → ℝ) := by
  intro j; fin_cases j <;> simp [Fin.sum_univ_four]

/-- Total substrate `s + c + p` changes at exact constant rate `k_0` under `openMMNetwork`:
`(![0, 1, 1, 1]) ⬝ᵥ r.openMMNetwork.massActionDrift x = r.k0` (conserved iff `r.k0 = 0`). -/
theorem substrate_dotProduct_openMMNetwork (r : ReactionRates) (x : Fin 4 → ℝ) :
    (![0, 1, 1, 1] : Fin 4 → ℝ) ⬝ᵥ r.openMMNetwork.massActionDrift x = r.k0 := by
  rw [massActionDrift_openMMNetwork]
  simp [dotProduct, Fin.sum_univ_four]
  ring

private theorem const_of_hasDerivWithinAt_zero_convex {I : Set ℝ} (hI : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {f : ℝ → ℝ} (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) :
    ∀ t ∈ I, f t = f t₀ := by
  intro t ht
  rcases eq_or_ne t t₀ with rfl | hne
  · rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc t t₀ ⊆ I := hI.ordConnected.out ht ht₀
      have hdiff : ∀ u ∈ Icc t t₀, HasDerivWithinAt f 0 (Icc t t₀) u :=
        fun u hu ↦ (hf u (hsub hu)).mono hsub
      exact (convex_Icc t t₀).is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hdiff u hu).differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hdiff u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt u hu)]; simp)
        (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
    · have hsub : Icc t₀ t ⊆ I := hI.ordConnected.out ht₀ ht
      have hdiff : ∀ u ∈ Icc t₀ t, HasDerivWithinAt f 0 (Icc t₀ t) u :=
        fun u hu ↦ (hf u (hsub hu)).mono hsub
      exact (convex_Icc t₀ t).is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hdiff u hu).differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hdiff u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hgt u hu)]; simp)
        (right_mem_Icc.mpr hgt.le) (left_mem_Icc.mpr hgt.le)

/-- Conservation of total enzyme concentration $c(t) + e(t) = c(0) + e(0)$ along every solution
of the four-species mass-action ODE on a convex interval `I` (eq. \eqref{econ}). -/
theorem enzyme_conservation (r : ReactionRates) {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {s c e : ℝ → ℝ}
    (hc : ∀ t ∈ I, HasDerivWithinAt c (r.k1 * e t * s t - (r.km1 + r.k2) * c t) I t)
    (he : ∀ t ∈ I, HasDerivWithinAt e (-r.k1 * e t * s t + (r.km1 + r.k2) * c t) I t) :
    ∀ t ∈ I, c t + e t = c t₀ + e t₀ :=
  const_of_hasDerivWithinAt_zero_convex hI ht₀ fun u hu ↦ by
    convert (hc u hu).add (he u hu) using 1; ring

/-- When $k_0 = 0$ (closed Michaelis--Menten mechanism), total substrate $s(t) + c(t) + p(t)$ is
conserved along every solution of the four-species mass-action ODE on a convex interval `I`. -/
theorem closed_substrate_conservation (r : ReactionRates) (hk0 : r.k0 = 0) {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {s c e pr : ℝ → ℝ}
    (hs : ∀ t ∈ I, HasDerivWithinAt s (r.k0 - r.k1 * e t * s t + r.km1 * c t) I t)
    (hc : ∀ t ∈ I, HasDerivWithinAt c (r.k1 * e t * s t - (r.km1 + r.k2) * c t) I t)
    (hpr : ∀ t ∈ I, HasDerivWithinAt pr (r.k2 * c t) I t) :
    ∀ t ∈ I, s t + c t + pr t = s t₀ + c t₀ + pr t₀ :=
  const_of_hasDerivWithinAt_zero_convex hI ht₀ fun u hu ↦ by
    convert ((hs u hu).add (hc u hu)).add (hpr u hu) using 1; rw [hk0]; ring

/-- Eliminating $e = e_T - c$ reduces the $(s, c)$ equations of the four-species mass-action
system to the planar open Michaelis--Menten system `field`. -/
theorem fullField_reduces_to_field (r : ReactionRates) {s c e pr : ℝ} (he : c + e = r.eT) :
    ((r.fullField (s, c, e, pr)).1, (r.fullField (s, c, e, pr)).2.1) = r.field (s, c) := by
  have he' : e = r.eT - c := by linarith
  subst he'
  ext <;> simp [fullField_apply, field_apply, sDot_apply, cDot_apply]

/-- Forward invariance of nonnegativity `(e, s, c, p) ≥ 0` for the four-species mass-action
system `r.openMMNetwork` on `[a, ∞)`. -/
theorem nonneg_openMMNetwork_on_Ici (r : ReactionRates)
    (hr : 0 ≤ r.k0 ∧ 0 ≤ r.k1 ∧ 0 ≤ r.k2 ∧ 0 ≤ r.km1) {a : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (r.openMMNetwork.massActionDrift (x t)) t)
    (hxa : ∀ i, 0 ≤ x a i) : ∀ t ≥ a, ∀ i, 0 ≤ x t i :=
  r.openMMNetwork.nonneg_along_trajectory_on_Ici ((r.hasNonnegRates_openMMNetwork_iff).mpr hr)
    hx_cont hx_deriv hxa

/-- **Section 2 (closed dimensionless reduction, lines 221–227)**:
In the closed system ($k_0 = 0$), setting $\bar{s}(T) = s(t)/s_0$, $\bar{c}(T) = c(t)/e_T$, and
$T = k_1 e_T t$ transforms \eqref{mmc} into
$\bar{s}' = -\bar{s} + \bar{c}(\bar{s} + \kappa - \lambda)$ and
$\mu \bar{c}' = \bar{s} - \bar{c}(\bar{s} + \kappa)$,
where $\lambda = k_2/(k_1 s_0)$, $\kappa = K_M/s_0$, and $\mu = e_T/s_0$. -/
theorem closed_dimensionless_reduction (r : ReactionRates) (hk0 : r.k0 = 0)
    {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (heT : r.eT ≠ 0) (hk1 : r.k1 ≠ 0)
    {s c : ℝ → ℝ} {T : ℝ}
    (hs : HasDerivAt s (r.sDot (s (T / (r.k1 * r.eT))) (c (T / (r.k1 * r.eT))))
      (T / (r.k1 * r.eT)))
    (hc : HasDerivAt c (r.cDot (s (T / (r.k1 * r.eT))) (c (T / (r.k1 * r.eT))))
      (T / (r.k1 * r.eT))) :
    let sBar : ℝ → ℝ := fun τ ↦ s (τ / (r.k1 * r.eT)) / s₀
    let cBar : ℝ → ℝ := fun τ ↦ c (τ / (r.k1 * r.eT)) / r.eT
    let lam : ℝ := r.k2 / (r.k1 * s₀)
    let kappa : ℝ := r.km / s₀
    let mu : ℝ := r.eT / s₀
    HasDerivAt sBar (-sBar T + cBar T * (sBar T + kappa - lam)) T ∧
    HasDerivAt (fun τ ↦ mu * cBar τ) (sBar T - cBar T * (sBar T + kappa)) T := by
  intro sBar cBar lam kappa mu
  have hke : r.k1 * r.eT ≠ 0 := mul_ne_zero hk1 heT
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ / (r.k1 * r.eT)) (r.k1 * r.eT)⁻¹ T := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' T).div_const (r.k1 * r.eT)
  have hsComp : HasDerivAt (fun τ ↦ s (τ / (r.k1 * r.eT)))
      (r.sDot (s (T / (r.k1 * r.eT))) (c (T / (r.k1 * r.eT))) * (r.k1 * r.eT)⁻¹) T :=
    hs.comp T hlin
  have hcComp : HasDerivAt (fun τ ↦ c (τ / (r.k1 * r.eT)))
      (r.cDot (s (T / (r.k1 * r.eT))) (c (T / (r.k1 * r.eT))) * (r.k1 * r.eT)⁻¹) T :=
    hc.comp T hlin
  constructor
  · refine (hsComp.div_const s₀).congr_deriv ?_
    simp only [sBar, cBar, lam, kappa, km_def, sDot_apply, hk0]
    field_simp [hs₀, heT, hk1]
    ring
  · refine ((hcComp.div_const r.eT).const_mul mu).congr_deriv ?_
    simp only [sBar, cBar, kappa, mu, km_def, cDot_apply]
    field_simp [hs₀, heT, hk1]
    ring

/-- Right-hand side of the open standard quasi-steady-state approximation (sQSSA):
$\dot{s} = k_0 - k_2 e_T s / (K_M + s)$. -/
noncomputable def sQSSARhs (r : ReactionRates) (s : ℝ) : ℝ :=
  r.k0 - r.k2 * r.eT * s / (r.km + s)

theorem sQSSARhs_def (r : ReactionRates) :
    r.sQSSARhs = fun s ↦ r.k0 - r.k2 * r.eT * s / (r.km + s) := by rfl

@[simp, grind =]
theorem sQSSARhs_apply (r : ReactionRates) (s : ℝ) :
    r.sQSSARhs s = r.k0 - r.k2 * r.eT * s / (r.km + s) := by rfl

/-- Unique stationary point $P_0 = (\widehat{s}, \widehat{c})$ under the genericity conditions
$k_1 \neq 0$, $k_2 \neq 0$, $k_2 e_T - k_0 \neq 0$. -/
noncomputable def stationaryPt (r : ReactionRates) : ℝ × ℝ :=
  ((r.km1 + r.k2) * r.k0 / (r.k1 * (r.k2 * r.eT - r.k0)), r.k0 / r.k2)

theorem stationaryPt_def (r : ReactionRates) :
    r.stationaryPt = ((r.km1 + r.k2) * r.k0 / (r.k1 * (r.k2 * r.eT - r.k0)), r.k0 / r.k2) := by
  rfl

@[simp, grind =]
theorem stationaryPt_fst (r : ReactionRates) :
    r.stationaryPt.1 = (r.km1 + r.k2) * r.k0 / (r.k1 * (r.k2 * r.eT - r.k0)) := by rfl

@[simp, grind =]
theorem stationaryPt_snd (r : ReactionRates) :
    r.stationaryPt.2 = r.k0 / r.k2 := by rfl

/-- The $2 \times 2$ Jacobian matrix of `field` at `(s, c)`. -/
def jacobianAt (r : ReactionRates) (s c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -r.k1 * (r.eT - c) else r.k1 * s + r.km1
    else
      if j = 0 then r.k1 * (r.eT - c) else -(r.k1 * s + r.km1 + r.k2)

theorem jacobianAt_def (r : ReactionRates) (s c : ℝ) :
    r.jacobianAt s c = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -r.k1 * (r.eT - c) else r.k1 * s + r.km1
      else
        if j = 0 then r.k1 * (r.eT - c) else -(r.k1 * s + r.km1 + r.k2) := by rfl

@[simp, grind =]
theorem jacobianAt_00 (r : ReactionRates) (s c : ℝ) :
    r.jacobianAt s c 0 0 = -r.k1 * (r.eT - c) := by rfl

@[simp, grind =]
theorem jacobianAt_01 (r : ReactionRates) (s c : ℝ) :
    r.jacobianAt s c 0 1 = r.k1 * s + r.km1 := by rfl

@[simp, grind =]
theorem jacobianAt_10 (r : ReactionRates) (s c : ℝ) :
    r.jacobianAt s c 1 0 = r.k1 * (r.eT - c) := by rfl

@[simp, grind =]
theorem jacobianAt_11 (r : ReactionRates) (s c : ℝ) :
    r.jacobianAt s c 1 1 = -(r.k1 * s + r.km1 + r.k2) := by rfl

/-- Trace of the Jacobian (divergence of the vector field) at `(s, c)`. -/
theorem trace_jacobianAt (r : ReactionRates) (s c : ℝ) :
    (r.jacobianAt s c).trace = -(r.k1 * (r.eT - c) + r.k1 * s + r.km1 + r.k2) := by
  rw [Matrix.trace_fin_two]; simp; ring

/-- Determinant of the Jacobian at `(s, c)`. -/
theorem det_jacobianAt (r : ReactionRates) (s c : ℝ) :
    (r.jacobianAt s c).det = r.k1 * r.k2 * (r.eT - c) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- The $c$-nullcline (QSS variety)
$w(s) = \mathcal{N}_c(s) = k_1 e_T s / (k_1 s + k_{-1} + k_2)$. -/
noncomputable def cNullcline (r : ReactionRates) (s : ℝ) : ℝ :=
  r.k1 * r.eT * s / (r.k1 * s + r.km1 + r.k2)

theorem cNullcline_def (r : ReactionRates) :
    r.cNullcline = fun s ↦ r.k1 * r.eT * s / (r.k1 * s + r.km1 + r.k2) := by rfl

@[simp, grind =]
theorem cNullcline_apply (r : ReactionRates) (s : ℝ) :
    r.cNullcline s = r.k1 * r.eT * s / (r.k1 * s + r.km1 + r.k2) := by rfl

/-- Equivalent Michaelis-constant form $w(s) = e_T s / (K_M + s)$ when $k_1 \neq 0$. -/
theorem cNullcline_eq_km (r : ReactionRates) (hk1 : r.k1 ≠ 0) (s : ℝ) :
    r.cNullcline s = r.eT * s / (r.km + s) := by
  rw [cNullcline_apply, km_def]
  have h1 : r.k1 * ((r.km1 + r.k2) / r.k1 + s) = r.k1 * s + r.km1 + r.k2 := by
    field_simp [hk1]; ring
  rw [← h1]
  by_cases hden : (r.km1 + r.k2) / r.k1 + s = 0
  · simp [hden]
  · field_simp [hk1, hden]

/-- The $s$-nullcline $\mathcal{N}_s(s) = (k_1 e_T s - k_0) / (k_1 s + k_{-1})$. -/
noncomputable def sNullcline (r : ReactionRates) (s : ℝ) : ℝ :=
  (r.k1 * r.eT * s - r.k0) / (r.k1 * s + r.km1)

theorem sNullcline_def (r : ReactionRates) :
    r.sNullcline = fun s ↦ (r.k1 * r.eT * s - r.k0) / (r.k1 * s + r.km1) := by rfl

@[simp, grind =]
theorem sNullcline_apply (r : ReactionRates) (s : ℝ) :
    r.sNullcline s = (r.k1 * r.eT * s - r.k0) / (r.k1 * s + r.km1) := by rfl

/-- Closed first quadrant $\{(s, c) \in \mathbb{R}^2 \mid s \ge 0,\; c \ge 0\}$. -/
def firstQuadrant : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2}

theorem firstQuadrant_def : firstQuadrant = {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} := by rfl

@[simp, grind =]
theorem mem_firstQuadrant_iff {x : ℝ × ℝ} : x ∈ firstQuadrant ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := by rfl

/-- Positively invariant strip $W = \{(s, c) \in \mathbb{R}^2 \mid s \ge 0,\; 0 \le c \le e_T\}$. -/
def invariantStrip (r : ReactionRates) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ r.eT}

theorem invariantStrip_def (r : ReactionRates) :
    r.invariantStrip = {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ r.eT} := by rfl

@[simp, grind =]
theorem mem_invariantStrip_iff {r : ReactionRates} {x : ℝ × ℝ} :
    x ∈ r.invariantStrip ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ r.eT := by rfl

/-- The positively invariant wedge
$W_1 = \{(s, c) \mid s \ge 0,\; \max(0, \mathcal{N}_s(s)) \le c \le \mathcal{N}_c(s)\}$. -/
def wedge (r : ReactionRates) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ max 0 (r.sNullcline x.1) ≤ x.2 ∧ x.2 ≤ r.cNullcline x.1}

theorem wedge_def (r : ReactionRates) :
    r.wedge = {x : ℝ × ℝ | 0 ≤ x.1 ∧ max 0 (r.sNullcline x.1) ≤ x.2 ∧ x.2 ≤ r.cNullcline x.1} := by
  rfl

@[simp, grind =]
theorem mem_wedge_iff {r : ReactionRates} {x : ℝ × ℝ} :
    x ∈ r.wedge ↔ 0 ≤ x.1 ∧ max 0 (r.sNullcline x.1) ≤ x.2 ∧ x.2 ≤ r.cNullcline x.1 := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of the open Michaelis--Menten vector field `field`. -/
theorem contDiff_field (r : ReactionRates) : ContDiff ℝ ⊤ r.field := by
  have hs : ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ r.sDot x.1 x.2) := by
    simp only [sDot_apply]
    exact ((contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub contDiff_snd)).mul
      contDiff_fst)).add (contDiff_const.mul contDiff_snd))
  have hc : ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ r.cDot x.1 x.2) := by
    simp only [cDot_apply]
    exact ((contDiff_const.mul (contDiff_const.sub contDiff_snd)).mul contDiff_fst).sub
      (contDiff_const.mul contDiff_snd)
  exact hs.prodMk hc

/-- Explicit Fréchet derivative of `field` at `(s, c)` matching `jacobianAt`. -/
theorem hasFDerivAt_field (r : ReactionRates) (x : ℝ × ℝ) :
    HasFDerivAt r.field
      (((-r.k1 * (r.eT - x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (r.k1 * x.1 + r.km1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((r.k1 * (r.eT - x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(r.k1 * x.1 + r.km1 + r.k2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have hf1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hf2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hprod : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 * y.2)
      (x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    refine (hf1.fun_mul hf2).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  have hs : HasFDerivAt (fun y : ℝ × ℝ ↦ r.sDot y.1 y.2)
      ((-r.k1 * (r.eT - x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (r.k1 * x.1 + r.km1) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have heq : (fun y : ℝ × ℝ ↦ r.sDot y.1 y.2) =
        fun y ↦ r.k0 - r.k1 * r.eT * y.1 + r.k1 * (y.1 * y.2) + r.km1 * y.2 := by
      funext y; simp [sDot_apply]; ring
    rw [heq]
    refine ((((hasFDerivAt_const r.k0 x).fun_sub (hf1.const_mul (r.k1 * r.eT))).fun_add
      (hprod.const_mul r.k1)).fun_add (hf2.const_mul r.km1)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  have hc : HasFDerivAt (fun y : ℝ × ℝ ↦ r.cDot y.1 y.2)
      ((r.k1 * (r.eT - x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(r.k1 * x.1 + r.km1 + r.k2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have heq : (fun y : ℝ × ℝ ↦ r.cDot y.1 y.2) =
        fun y ↦ r.k1 * r.eT * y.1 - r.k1 * (y.1 * y.2) - (r.km1 + r.k2) * y.2 := by
      funext y; simp [cDot_apply]; ring
    rw [heq]
    refine (((hf1.const_mul (r.k1 * r.eT)).fun_sub (hprod.const_mul r.k1)).fun_sub
      (hf2.const_mul (r.km1 + r.k2))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  exact hs.prodMk hc

/-- **Figure 1(a) subcritical benchmark rates** (`openMM1.tex`, lines 236–237):
$(k_0, e_T, k_1, k_2, k_{-1}) = (2.5, 1, 1, 3, 1)$, where $k_2 e_T - k_0 = 0.5 > 0$. -/
noncomputable def exSubcritical : ReactionRates := ⟨5 / 2, 1, 1, 3, 1⟩

theorem exSubcritical_def : exSubcritical = ⟨5 / 2, 1, 1, 3, 1⟩ := by rfl

@[simp, grind =] theorem exSubcritical_k0 : exSubcritical.k0 = 5 / 2 := by rfl
@[simp, grind =] theorem exSubcritical_eT : exSubcritical.eT = 1 := by rfl
@[simp, grind =] theorem exSubcritical_k1 : exSubcritical.k1 = 1 := by rfl
@[simp, grind =] theorem exSubcritical_k2 : exSubcritical.k2 = 3 := by rfl
@[simp, grind =] theorem exSubcritical_km1 : exSubcritical.km1 = 1 := by rfl

theorem exSubcritical_isPos : exSubcritical.IsPos := by
  rw [isPos_iff]; norm_num

theorem exSubcritical_subcritical : 0 < exSubcritical.k2 * exSubcritical.eT - exSubcritical.k0 := by
  norm_num

/-- **Figure 1(b) supercritical benchmark rates** (`openMM1.tex`, lines 236–238):
$(k_0, e_T, k_1, k_2, k_{-1}) = (3.5, 1, 1, 3, 1)$, where $k_2 e_T - k_0 = -0.5 < 0$. -/
noncomputable def exSupercritical : ReactionRates := ⟨7 / 2, 1, 1, 3, 1⟩

theorem exSupercritical_def : exSupercritical = ⟨7 / 2, 1, 1, 3, 1⟩ := by rfl

@[simp, grind =] theorem exSupercritical_k0 : exSupercritical.k0 = 7 / 2 := by rfl
@[simp, grind =] theorem exSupercritical_eT : exSupercritical.eT = 1 := by rfl
@[simp, grind =] theorem exSupercritical_k1 : exSupercritical.k1 = 1 := by rfl
@[simp, grind =] theorem exSupercritical_k2 : exSupercritical.k2 = 3 := by rfl
@[simp, grind =] theorem exSupercritical_km1 : exSupercritical.km1 = 1 := by rfl

theorem exSupercritical_isPos : exSupercritical.IsPos := by
  rw [isPos_iff]; norm_num

theorem exSupercritical_supercritical :
    exSupercritical.k2 * exSupercritical.eT - exSupercritical.k0 < 0 := by
  norm_num

end ReactionRates

end Papers.arxiv_2101_05532

