module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastranj, "Lie symmetries of a third
   order PDE system", arXiv:2104.11989, https://arxiv.org/abs/2104.11989. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry
public import Mathlib.Algebra.Module.Submodule.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third-Order CR-Type PDE Systems, Prolongations, and Infinitesimal Symmetries

Foundational definitions and differential-consequence identities for Section 1 and the first part
of Section 2 of Reza Dastranj, *"Lie symmetries of a third order PDE system"*, `arXiv:2104.11989`
(2021), built on the canonical scalar PDE vector field and 3-jet carriers of
`PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry`.

## Main declarations

- `BasePt`, `basePt`, `partialX`, `partialY`, `partialU`, `partialU1`: coordinate partial
  derivative operators on `(x, y, u) ∈ (Fin 2 → ℝ) × ℝ` and jet coordinate `u₁ ∈ ℝ`, together
  with linearity, product, Clairaut commutativity, and open-set `ContDiffOn` lemmas.
- `ThirdOrderCRSystem`: third-order PDE system `(S)` given by
  `u₂ = F₁(x,y,u) u₁ + F₂(x,y,u) u₁² + F₃(x,y,u,u₁) u₁³` and `u₁₁₁ = G(x,y,u,u₁)` with
  `F₂(x,y,u) ≠ 0` on an open set `Ω ⊆ BasePt`.
- `ThirdOrderCRSystem.rhsU12`, `ThirdOrderCRSystem.rhsU112`, `ThirdOrderCRSystem.prolongedJet`:
  differential consequences `u₁₂` and `u₁₁₂` along `(S)` and embedding into `Manifold.ScalarJet3 2`.
- `xiOf`, `tauOf`, `phiOf`, `prolongPhiX`, `prolongPhiY`, `prolongPhiXX`, `prolongPhiXY`,
  `prolongPhiXXX`, `prolong1_zero_eq`, `prolong1_one_eq`, `prolong2_zero_zero_eq`,
  `prolong2_zero_one_eq`, `prolong3_zero_zero_zero_eq`: coordinate prolongation formulas matching
  `Manifold.ScalarPdeVectorField.prolong1`–`prolong3`.
- `IsInfinitesimalSymmetryOn`, `symmetrySubmodule`, `initialTaylorCoeffs`,
  `initialTaylorCoeffsLinear`: infinitesimal Lie symmetry predicate, symmetry `ℝ`-submodule,
  and the linear 10-jet initial Taylor coefficient map `C(x, y, u)`.

## Source correspondence

- `LieSymm.tex`:
  - System `(S)` (``, L165–189): `ThirdOrderCRSystem`, `ThirdOrderCRSystem.evalF`,
    `ThirdOrderCRSystem.firstEqJet`, `ThirdOrderCRSystem.secondEqJet`.
  - Differential consequences (``, ``, L210–221): `ThirdOrderCRSystem.rhsU12`,
    `ThirdOrderCRSystem.rhsU112`.
  - Third prolongation `Pr^{(3)} V` (``, L222–238): `prolongPhiX`, `prolongPhiY`,
    `prolongPhiXX`, `prolongPhiXY`, `prolongPhiXXX`.
  - Infinitesimal invariance criteria (``, ``, L239–256):
    `IsInfinitesimalSymmetryOn`, `symmetrySubmodule`.
  - Initial Taylor coefficients `C(x,y,u)` (``, L197–202): `initialTaylorCoeffs`,
    `initialTaylorCoeffsLinear`.

## Formalization Notes

- In `LieSymm.tex` eq. (25) (L219), the coefficient of `F₁_{xu} u₁²` in `u₁₁₂` is printed as `1`
  (`F1_{xu} u_1^2`) rather than `2` (`2 F1_{xu} u_1^2`), whereas `D_x(F_{1x} u₁ + F_{1u} u₁²)`
  produces two identical `F₁_{xu} u₁²` contributions. `ThirdOrderCRSystem.rhsU112` uses the exact
  total derivative coefficient `2`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2104_11989

/-! ### 1. Base coordinates `(x, y, u)` and coordinate partial derivatives -/

/-- Three-dimensional base space `(x, y, u)` represented as `(Fin 2 → ℝ) × ℝ` with `z 0 = x`,
`z 1 = y`, and second projection `u`. -/
abbrev BasePt := (Fin 2 → ℝ) × ℝ

/-- Construct a point `(x, y, u) : BasePt`. -/
@[expose] def basePt (x y u : ℝ) : BasePt := (fun i : Fin 2 ↦ if i = 0 then x else y, u)

lemma basePt_def (x y u : ℝ) :
    basePt x y u = (fun i : Fin 2 ↦ if i = 0 then x else y, u) := rfl

@[simp] lemma basePt_fst_zero (x y u : ℝ) : (basePt x y u).1 0 = x := rfl
@[simp] lemma basePt_fst_one (x y u : ℝ) : (basePt x y u).1 1 = y := rfl
@[simp] lemma basePt_snd (x y u : ℝ) : (basePt x y u).2 = u := rfl

section BasePartials

/-- Partial derivative `∂_x f(x, y, u)` along the first independent coordinate. -/
@[expose] noncomputable def partialX (f : BasePt → ℝ) (p : BasePt) : ℝ :=
  Manifold.indepPartial 0 f p.1 p.2

/-- Partial derivative `∂_y f(x, y, u)` along the second independent coordinate. -/
@[expose] noncomputable def partialY (f : BasePt → ℝ) (p : BasePt) : ℝ :=
  Manifold.indepPartial 1 f p.1 p.2

/-- Partial derivative `∂_u f(x, y, u)` along the dependent variable `u`. -/
@[expose] noncomputable def partialU (f : BasePt → ℝ) (p : BasePt) : ℝ :=
  Manifold.depPartial f p.1 p.2

/-- Partial derivative `∂_{u₁} g((x, y, u), u₁)` with respect to the first-order jet coordinate
`u₁`. -/
@[expose] noncomputable def partialU1 (g : BasePt × ℝ → ℝ) (p : BasePt) (u₁ : ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ g (p, t)) u₁

lemma partialX_def (f : BasePt → ℝ) (p : BasePt) :
    partialX f p = Manifold.indepPartial 0 f p.1 p.2 := rfl
lemma partialY_def (f : BasePt → ℝ) (p : BasePt) :
    partialY f p = Manifold.indepPartial 1 f p.1 p.2 := rfl
lemma partialU_def (f : BasePt → ℝ) (p : BasePt) :
    partialU f p = Manifold.depPartial f p.1 p.2 := rfl
lemma partialU1_def (g : BasePt × ℝ → ℝ) (p : BasePt) (u₁ : ℝ) :
    partialU1 g p u₁ = deriv (fun t : ℝ ↦ g (p, t)) u₁ := rfl

@[simp] lemma partialX_zero (p : BasePt) : partialX 0 p = 0 :=
  Manifold.indepPartial_zero 0 p.1 p.2
@[simp] lemma partialY_zero (p : BasePt) : partialY 0 p = 0 :=
  Manifold.indepPartial_zero 1 p.1 p.2
@[simp] lemma partialU_zero (p : BasePt) : partialU 0 p = 0 :=
  Manifold.depPartial_zero p.1 p.2
@[simp] lemma partialU1_zero (p : BasePt) (u₁ : ℝ) : partialU1 0 p u₁ = 0 := by
  simp [partialU1_def]

@[simp] lemma partialX_const (c : ℝ) (p : BasePt) : partialX (fun _ ↦ c) p = 0 :=
  Manifold.indepPartial_const 0 c p.1 p.2
@[simp] lemma partialY_const (c : ℝ) (p : BasePt) : partialY (fun _ ↦ c) p = 0 :=
  Manifold.indepPartial_const 1 c p.1 p.2
@[simp] lemma partialU_const (c : ℝ) (p : BasePt) : partialU (fun _ ↦ c) p = 0 :=
  Manifold.depPartial_const c p.1 p.2
@[simp] lemma partialU1_const (c : ℝ) (p : BasePt) (u₁ : ℝ) :
    partialU1 (fun _ ↦ c) p u₁ = 0 := by
  simp [partialU1_def]

@[simp] lemma partialX_neg (f : BasePt → ℝ) (p : BasePt) :
    partialX (fun q ↦ -f q) p = -partialX f p :=
  Manifold.indepPartial_neg 0 f p.1 p.2
@[simp] lemma partialY_neg (f : BasePt → ℝ) (p : BasePt) :
    partialY (fun q ↦ -f q) p = -partialY f p :=
  Manifold.indepPartial_neg 1 f p.1 p.2
@[simp] lemma partialU_neg (f : BasePt → ℝ) (p : BasePt) :
    partialU (fun q ↦ -f q) p = -partialU f p :=
  Manifold.depPartial_neg f p.1 p.2
@[simp] lemma partialU1_neg (g : BasePt × ℝ → ℝ) (p : BasePt) (u₁ : ℝ) :
    partialU1 (fun q ↦ -g q) p u₁ = -partialU1 g p u₁ := deriv.neg

@[simp] lemma partialX_smul (c : ℝ) (f : BasePt → ℝ) (p : BasePt) :
    partialX (fun q ↦ c * f q) p = c * partialX f p :=
  Manifold.indepPartial_smul 0 c f p.1 p.2
@[simp] lemma partialY_smul (c : ℝ) (f : BasePt → ℝ) (p : BasePt) :
    partialY (fun q ↦ c * f q) p = c * partialY f p :=
  Manifold.indepPartial_smul 1 c f p.1 p.2
@[simp] lemma partialU_smul (c : ℝ) (f : BasePt → ℝ) (p : BasePt) :
    partialU (fun q ↦ c * f q) p = c * partialU f p :=
  Manifold.depPartial_smul c f p.1 p.2
@[simp] lemma partialU1_smul (c : ℝ) (g : BasePt × ℝ → ℝ) (p : BasePt) (u₁ : ℝ) :
    partialU1 (fun q ↦ c * g q) p u₁ = c * partialU1 g p u₁ := deriv_const_mul_field c

lemma partialX_add {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun q ↦ f q + g q) p = partialX f p + partialX g p :=
  Manifold.indepPartial_add 0 hf hg

lemma partialY_add {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun q ↦ f q + g q) p = partialY f p + partialY g p :=
  Manifold.indepPartial_add 1 hf hg

lemma partialU_add {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q + g q) p = partialU f p + partialU g p :=
  Manifold.depPartial_add hf hg

lemma partialX_sub {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun q ↦ f q - g q) p = partialX f p - partialX g p :=
  Manifold.indepPartial_sub 0 hf hg

lemma partialY_sub {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun q ↦ f q - g q) p = partialY f p - partialY g p :=
  Manifold.indepPartial_sub 1 hf hg

lemma partialU_sub {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q - g q) p = partialU f p - partialU g p :=
  Manifold.depPartial_sub hf hg

lemma partialX_mul {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p :=
  Manifold.indepPartial_mul 0 hf hg

lemma partialY_mul {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun q ↦ f q * g q) p = partialY f p * g p + f p * partialY g p :=
  Manifold.indepPartial_mul 1 hf hg

lemma partialU_mul {f g : BasePt → ℝ} {p : BasePt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q * g q) p = partialU f p * g p + f p * partialU g p :=
  Manifold.depPartial_mul hf hg

lemma partialU1_add {g₁ g₂ : BasePt × ℝ → ℝ} {p : BasePt} {u₁ : ℝ}
    (h₁ : DifferentiableAt ℝ (fun t ↦ g₁ (p, t)) u₁)
    (h₂ : DifferentiableAt ℝ (fun t ↦ g₂ (p, t)) u₁) :
    partialU1 (fun q ↦ g₁ q + g₂ q) p u₁ = partialU1 g₁ p u₁ + partialU1 g₂ p u₁ :=
  deriv_add h₁ h₂

lemma partialU1_sub {g₁ g₂ : BasePt × ℝ → ℝ} {p : BasePt} {u₁ : ℝ}
    (h₁ : DifferentiableAt ℝ (fun t ↦ g₁ (p, t)) u₁)
    (h₂ : DifferentiableAt ℝ (fun t ↦ g₂ (p, t)) u₁) :
    partialU1 (fun q ↦ g₁ q - g₂ q) p u₁ = partialU1 g₁ p u₁ - partialU1 g₂ p u₁ :=
  deriv_sub h₁ h₂

lemma partialU1_mul {g₁ g₂ : BasePt × ℝ → ℝ} {p : BasePt} {u₁ : ℝ}
    (h₁ : DifferentiableAt ℝ (fun t ↦ g₁ (p, t)) u₁)
    (h₂ : DifferentiableAt ℝ (fun t ↦ g₂ (p, t)) u₁) :
    partialU1 (fun q ↦ g₁ q * g₂ q) p u₁ =
      partialU1 g₁ p u₁ * g₂ (p, u₁) + g₁ (p, u₁) * partialU1 g₂ p u₁ :=
  deriv_mul h₁ h₂

@[simp] lemma partialU1_baseOnly (f : BasePt → ℝ) (p : BasePt) (u₁ : ℝ) :
    partialU1 (fun q : BasePt × ℝ ↦ f q.1) p u₁ = 0 := by
  simp [partialU1_def]

@[simp] lemma partialU1_id (p : BasePt) (u₁ : ℝ) :
    partialU1 (fun q : BasePt × ℝ ↦ q.2) p u₁ = 1 := by
  simp [partialU1_def]

lemma partialU1_pow (n : ℕ) (p : BasePt) (u₁ : ℝ) :
    partialU1 (fun q : BasePt × ℝ ↦ q.2 ^ n) p u₁ = (n : ℝ) * u₁ ^ (n - 1) := by
  simp [partialU1_def]

/-- Clairaut symmetry `∂_x ∂_y f = ∂_y ∂_x f` at a `C²` point. -/
theorem partialX_partialY_comm {f : BasePt → ℝ} {p : BasePt} (hf : ContDiffAt ℝ 2 f p) :
    partialX (partialY f) p = partialY (partialX f) p :=
  Manifold.indepPartial_comm 0 1 hf

/-- Clairaut symmetry `∂_x ∂_u f = ∂_u ∂_x f` at a `C²` point. -/
theorem partialX_partialU_comm {f : BasePt → ℝ} {p : BasePt} (hf : ContDiffAt ℝ 2 f p) :
    partialX (partialU f) p = partialU (partialX f) p :=
  Manifold.indepPartial_depPartial_comm 0 hf

/-- Clairaut symmetry `∂_y ∂_u f = ∂_u ∂_y f` at a `C²` point. -/
theorem partialY_partialU_comm {f : BasePt → ℝ} {p : BasePt} (hf : ContDiffAt ℝ 2 f p) :
    partialY (partialU f) p = partialU (partialY f) p :=
  Manifold.indepPartial_depPartial_comm 1 hf

/-- Smoothness (`C^∞`) of `partialX f` on an open set `Ω` when `f` is `C^∞` on `Ω`. -/
theorem contDiffOn_partialX {Ω : Set BasePt} (hΩ : IsOpen Ω) {f : BasePt → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (partialX f) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fun q : BasePt ↦ fderiv ℝ f q (Pi.single 0 1, 0)) Ω :=
    (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  refine h1.congr fun q hq ↦ ?_
  exact Manifold.indepPartial_eq_fderiv 0
    ((hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))

/-- Smoothness (`C^∞`) of `partialY f` on an open set `Ω` when `f` is `C^∞` on `Ω`. -/
theorem contDiffOn_partialY {Ω : Set BasePt} (hΩ : IsOpen Ω) {f : BasePt → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (partialY f) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fun q : BasePt ↦ fderiv ℝ f q (Pi.single 1 1, 0)) Ω :=
    (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  refine h1.congr fun q hq ↦ ?_
  exact Manifold.indepPartial_eq_fderiv 1
    ((hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))

/-- Smoothness (`C^∞`) of `partialU f` on an open set `Ω` when `f` is `C^∞` on `Ω`. -/
theorem contDiffOn_partialU {Ω : Set BasePt} (hΩ : IsOpen Ω) {f : BasePt → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (partialU f) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fun q : BasePt ↦ fderiv ℝ f q (0, 1)) Ω :=
    (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  refine h1.congr fun q hq ↦ ?_
  exact Manifold.depPartial_eq_fderiv ((hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))

/-- Smoothness (`C^∞`) of `partialU1 g` on `Ω ×ˢ Set.univ` when `Ω` is open and `g` is `C^∞`. -/
theorem contDiffOn_partialU1 {Ω : Set BasePt} (hΩ : IsOpen Ω) {g : BasePt × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun q : BasePt × ℝ ↦ partialU1 g q.1 q.2) (Ω ×ˢ Set.univ) := by
  have hopen : IsOpen (Ω ×ˢ (Set.univ : Set ℝ)) := hΩ.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fun q : BasePt × ℝ ↦ fderiv ℝ g q (0, 1)) (Ω ×ˢ Set.univ) :=
    (hg.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  refine h1.congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ g q :=
    (hg.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ ↦ (q.1, t)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq q.2 hl rfl).deriv

end BasePartials

/-! ### 2. Third-order CR-type PDE system `(S)` and its differential consequences -/

/-- A third-order PDE system `(S)` of CR-geometry type on an open domain `Ω ⊆ BasePt`:
`u₂ = F₁(x,y,u) u₁ + F₂(x,y,u) u₁² + F₃(x,y,u,u₁) u₁³` and `u₁₁₁ = G(x,y,u,u₁)`,
with smooth coefficients and nonvanishing `F₂(x,y,u) ≠ 0` throughout `Ω`. -/
@[ext] structure ThirdOrderCRSystem (Ω : Set BasePt) where
  /-- Coefficient `F₁(x, y, u)` of `u₁`. -/
  F1 : BasePt → ℝ
  /-- Coefficient `F₂(x, y, u)` of `u₁²`. -/
  F2 : BasePt → ℝ
  /-- Remainder coefficient `F₃(x, y, u, u₁)` of `u₁³`. -/
  F3 : BasePt × ℝ → ℝ
  /-- Right-hand side `G(x, y, u, u₁)` of `u₁₁₁ = G(x, y, u, u₁)`. -/
  G : BasePt × ℝ → ℝ
  /-- Smoothness of `F₁` on `Ω`. -/
  contDiffOn_F1 : ContDiffOn ℝ ∞ F1 Ω
  /-- Smoothness of `F₂` on `Ω`. -/
  contDiffOn_F2 : ContDiffOn ℝ ∞ F2 Ω
  /-- Smoothness of `F₃` on `Ω ×ˢ Set.univ`. -/
  contDiffOn_F3 : ContDiffOn ℝ ∞ F3 (Ω ×ˢ Set.univ)
  /-- Smoothness of `G` on `Ω ×ˢ Set.univ`. -/
  contDiffOn_G : ContDiffOn ℝ ∞ G (Ω ×ˢ Set.univ)
  /-- Nondegeneracy condition `F₂(x, y, u) ≠ 0` throughout `Ω`. -/
  F2_ne_zero : ∀ p ∈ Ω, F2 p ≠ 0

namespace ThirdOrderCRSystem

variable {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)

/-- Right-hand side `F(x, y, u, u₁) = F₁ u₁ + F₂ u₁² + F₃ u₁³` of the first PDE `u₂ = F`. -/
@[expose] def evalF (p : BasePt) (u₁ : ℝ) : ℝ :=
  S.F1 p * u₁ + S.F2 p * u₁ ^ 2 + S.F3 (p, u₁) * u₁ ^ 3

lemma evalF_def (p : BasePt) (u₁ : ℝ) :
    S.evalF p u₁ = S.F1 p * u₁ + S.F2 p * u₁ ^ 2 + S.F3 (p, u₁) * u₁ ^ 3 := rfl

/-- First PDE residual `H₁(j³u) = u₂ - F(x, y, u, u₁)` on `Manifold.ScalarJet3 2`. -/
@[expose] def firstEqJet (q : Manifold.ScalarJet3 2) : ℝ :=
  q.2.2.1 1 - S.evalF (q.1, q.2.1) (q.2.2.1 0)

lemma firstEqJet_def (q : Manifold.ScalarJet3 2) :
    S.firstEqJet q = q.2.2.1 1 - S.evalF (q.1, q.2.1) (q.2.2.1 0) := rfl

/-- Second PDE residual `H₂(j³u) = u₁₁₁ - G(x, y, u, u₁)` on `Manifold.ScalarJet3 2`. -/
@[expose] def secondEqJet (q : Manifold.ScalarJet3 2) : ℝ :=
  q.2.2.2.2 0 0 0 - S.G ((q.1, q.2.1), q.2.2.1 0)

lemma secondEqJet_def (q : Manifold.ScalarJet3 2) :
    S.secondEqJet q = q.2.2.2.2 0 0 0 - S.G ((q.1, q.2.1), q.2.2.1 0) := rfl

/-- Differential consequence `u₁₂ = D_x(F)` (eq. (24) of `arXiv:2104.11989`). -/
@[expose] noncomputable def rhsU12 (p : BasePt) (u₁ u₁₁ : ℝ) : ℝ :=
  let F3_x := partialX (fun q ↦ S.F3 (q, u₁)) p;
  let F3_u := partialU (fun q ↦ S.F3 (q, u₁)) p;
  let F3_u1 := partialU1 S.F3 p u₁;
  F3_u * u₁ ^ 4 + F3_u1 * u₁ ^ 3 * u₁₁ + partialU S.F2 p * u₁ ^ 3 + F3_x * u₁ ^ 3 +
    3 * S.F3 (p, u₁) * u₁ ^ 2 * u₁₁ + partialU S.F1 p * u₁ ^ 2 + partialX S.F2 p * u₁ ^ 2 +
    2 * S.F2 p * u₁ * u₁₁ + partialX S.F1 p * u₁ + S.F1 p * u₁₁

lemma rhsU12_def (p : BasePt) (u₁ u₁₁ : ℝ) :
    S.rhsU12 p u₁ u₁₁ =
      partialU (fun q ↦ S.F3 (q, u₁)) p * u₁ ^ 4 +
        partialU1 S.F3 p u₁ * u₁ ^ 3 * u₁₁ + partialU S.F2 p * u₁ ^ 3 +
        partialX (fun q ↦ S.F3 (q, u₁)) p * u₁ ^ 3 +
        3 * S.F3 (p, u₁) * u₁ ^ 2 * u₁₁ + partialU S.F1 p * u₁ ^ 2 +
        partialX S.F2 p * u₁ ^ 2 + 2 * S.F2 p * u₁ * u₁₁ +
        partialX S.F1 p * u₁ + S.F1 p * u₁₁ := rfl

/-- Differential consequence `u₁₁₂ = D_x²(F)|_{u₁₁₁ = G}` (eq. (25) of `arXiv:2104.11989`,
with the corrected coefficient `2` on `F₁_{xu} u₁²`). -/
@[expose] noncomputable def rhsU112 (p : BasePt) (u₁ u₁₁ : ℝ) : ℝ :=
  let G0 := S.G (p, u₁);
  let F3_0 := S.F3 (p, u₁);
  let F3_x := partialX (fun q ↦ S.F3 (q, u₁)) p;
  let F3_u := partialU (fun q ↦ S.F3 (q, u₁)) p;
  let F3_u1 := partialU1 S.F3 p u₁;
  let F3_xx := partialX (partialX (fun q ↦ S.F3 (q, u₁))) p;
  let F3_xu := partialX (partialU (fun q ↦ S.F3 (q, u₁))) p;
  let F3_uu := partialU (partialU (fun q ↦ S.F3 (q, u₁))) p;
  let F3_xu1 := partialX (fun q ↦ partialU1 S.F3 q u₁) p;
  let F3_uu1 := partialU (fun q ↦ partialU1 S.F3 q u₁) p;
  let F3_u1u1 := partialU1 (fun q ↦ partialU1 S.F3 q.1 q.2) p u₁;
  2 * partialX S.F1 p * u₁₁ + 2 * S.F2 p * u₁₁ ^ 2 + S.F1 p * G0 +
    6 * F3_x * u₁ ^ 2 * u₁₁ + 4 * partialX S.F2 p * u₁ * u₁₁ +
    7 * F3_u * u₁ ^ 3 * u₁₁ + 5 * partialU S.F2 p * u₁ ^ 2 * u₁₁ +
    3 * partialU S.F1 p * u₁ * u₁₁ + 6 * F3_u1 * u₁ ^ 2 * u₁₁ ^ 2 +
    6 * F3_0 * u₁ * u₁₁ ^ 2 + F3_u1 * u₁ ^ 3 * G0 + 3 * F3_0 * u₁ ^ 2 * G0 +
    2 * S.F2 p * u₁ * G0 + F3_u1u1 * u₁ ^ 3 * u₁₁ ^ 2 +
    2 * F3_xu1 * u₁ ^ 3 * u₁₁ + 2 * F3_uu1 * u₁ ^ 4 * u₁₁ +
    F3_xx * u₁ ^ 3 + 2 * partialX (partialU S.F1) p * u₁ ^ 2 +
    F3_uu * u₁ ^ 5 + partialU (partialU S.F2) p * u₁ ^ 4 +
    partialU (partialU S.F1) p * u₁ ^ 3 + partialX (partialX S.F1) p * u₁ +
    partialX (partialX S.F2) p * u₁ ^ 2 + 2 * F3_xu * u₁ ^ 4 +
    2 * partialX (partialU S.F2) p * u₁ ^ 3

lemma rhsU112_def (p : BasePt) (u₁ u₁₁ : ℝ) :
    S.rhsU112 p u₁ u₁₁ =
      2 * partialX S.F1 p * u₁₁ + 2 * S.F2 p * u₁₁ ^ 2 + S.F1 p * S.G (p, u₁) +
        6 * partialX (fun q ↦ S.F3 (q, u₁)) p * u₁ ^ 2 * u₁₁ +
        4 * partialX S.F2 p * u₁ * u₁₁ +
        7 * partialU (fun q ↦ S.F3 (q, u₁)) p * u₁ ^ 3 * u₁₁ +
        5 * partialU S.F2 p * u₁ ^ 2 * u₁₁ +
        3 * partialU S.F1 p * u₁ * u₁₁ + 6 * partialU1 S.F3 p u₁ * u₁ ^ 2 * u₁₁ ^ 2 +
        6 * S.F3 (p, u₁) * u₁ * u₁₁ ^ 2 + partialU1 S.F3 p u₁ * u₁ ^ 3 * S.G (p, u₁) +
        3 * S.F3 (p, u₁) * u₁ ^ 2 * S.G (p, u₁) + 2 * S.F2 p * u₁ * S.G (p, u₁) +
        partialU1 (fun q ↦ partialU1 S.F3 q.1 q.2) p u₁ * u₁ ^ 3 * u₁₁ ^ 2 +
        2 * partialX (fun q ↦ partialU1 S.F3 q u₁) p * u₁ ^ 3 * u₁₁ +
        2 * partialU (fun q ↦ partialU1 S.F3 q u₁) p * u₁ ^ 4 * u₁₁ +
        partialX (partialX (fun q ↦ S.F3 (q, u₁))) p * u₁ ^ 3 +
        2 * partialX (partialU S.F1) p * u₁ ^ 2 +
        partialU (partialU (fun q ↦ S.F3 (q, u₁))) p * u₁ ^ 5 +
        partialU (partialU S.F2) p * u₁ ^ 4 +
        partialU (partialU S.F1) p * u₁ ^ 3 + partialX (partialX S.F1) p * u₁ +
        partialX (partialX S.F2) p * u₁ ^ 2 +
        2 * partialX (partialU (fun q ↦ S.F3 (q, u₁))) p * u₁ ^ 4 +
        2 * partialX (partialU S.F2) p * u₁ ^ 3 := rfl

/-- Symmetric 3-jet point determined by `(p, u₁, u₁₁)` and free transverse derivatives
`(u₂₂, u₁₂₂, u₂₂₂)` along the prolonged system `(S)`. -/
@[expose] noncomputable def prolongedJet (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    Manifold.ScalarJet3 2 :=
  let u₂ := S.evalF p u₁;
  let u₁₂ := S.rhsU12 p u₁ u₁₁;
  let u₁₁₁ := S.G (p, u₁);
  let u₁₁₂ := S.rhsU112 p u₁ u₁₁;
  let j1 : Fin 2 → ℝ := fun i ↦ if i = 0 then u₁ else u₂;
  let j2 : Fin 2 → Fin 2 → ℝ := fun i j ↦
    if i = 0 then (if j = 0 then u₁₁ else u₁₂)
    else (if j = 0 then u₁₂ else u₂₂);
  let j3 : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k ↦
    if i = 0 then
      (if j = 0 then (if k = 0 then u₁₁₁ else u₁₁₂)
       else (if k = 0 then u₁₁₂ else u₁₂₂))
    else
      (if j = 0 then (if k = 0 then u₁₁₂ else u₁₂₂)
       else (if k = 0 then u₁₂₂ else u₂₂₂));
  (p.1, p.2, j1, j2, j3)

@[simp] lemma prolongedJet_fst (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).1 = p.1 := rfl
@[simp] lemma prolongedJet_u (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.1 = p.2 := rfl
@[simp] lemma prolongedJet_u1_zero (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.1 0 = u₁ := rfl
@[simp] lemma prolongedJet_u1_one (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.1 1 = S.evalF p u₁ := rfl
@[simp] lemma prolongedJet_u2_zero_zero (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.2.1 0 0 = u₁₁ := rfl
@[simp] lemma prolongedJet_u2_zero_one (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.2.1 0 1 = S.rhsU12 p u₁ u₁₁ := rfl
@[simp] lemma prolongedJet_u2_one_zero (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.2.1 1 0 = S.rhsU12 p u₁ u₁₁ := rfl
@[simp] lemma prolongedJet_u3_zero_zero_zero (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.2.2 0 0 0 = S.G (p, u₁) := rfl
@[simp] lemma prolongedJet_u3_zero_zero_one (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.2.2 0 0 1 = S.rhsU112 p u₁ u₁₁ := rfl

lemma prolongedJet_isSymm (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    Manifold.IsSymmJet3 (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.2.1
      (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂).2.2.2.2 := by
  rw [Manifold.isSymmJet3_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ <;> simp [prolongedJet]
  · rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ ⟨_ | _ | _, hk⟩ <;>
      refine ⟨?_, ?_⟩ <;> simp [prolongedJet]

@[simp] lemma firstEqJet_prolongedJet (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    S.firstEqJet (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂) = 0 := by
  simp [firstEqJet, prolongedJet]

@[simp] lemma secondEqJet_prolongedJet (p : BasePt) (u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ) :
    S.secondEqJet (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂) = 0 := by
  simp [secondEqJet, prolongedJet]

end ThirdOrderCRSystem

/-! ### 3. Coordinate components and third prolongation of a point vector field -/

section ProlongationCoords

/-- First independent component `ξ(x, y, u)` of `V : Manifold.ScalarPdeVectorField 2`. -/
@[expose] def xiOf (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) : ℝ := V.xi p.1 p.2 0

/-- Second independent component `τ(x, y, u)` of `V : Manifold.ScalarPdeVectorField 2`. -/
@[expose] def tauOf (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) : ℝ := V.xi p.1 p.2 1

/-- Dependent component `φ(x, y, u)` of `V : Manifold.ScalarPdeVectorField 2`. -/
@[expose] def phiOf (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) : ℝ := V.eta p.1 p.2

lemma xiOf_def (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    xiOf V p = V.xi p.1 p.2 0 := rfl
lemma tauOf_def (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    tauOf V p = V.xi p.1 p.2 1 := rfl
lemma phiOf_def (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    phiOf V p = V.eta p.1 p.2 := rfl

@[simp] lemma xiOf_zero (p : BasePt) : xiOf 0 p = 0 := rfl
@[simp] lemma tauOf_zero (p : BasePt) : tauOf 0 p = 0 := rfl
@[simp] lemma phiOf_zero (p : BasePt) : phiOf 0 p = 0 := rfl
@[simp] lemma xiOf_add (V W : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    xiOf (V + W) p = xiOf V p + xiOf W p := rfl
@[simp] lemma tauOf_add (V W : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    tauOf (V + W) p = tauOf V p + tauOf W p := rfl
@[simp] lemma phiOf_add (V W : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    phiOf (V + W) p = phiOf V p + phiOf W p := rfl
@[simp] lemma xiOf_smul (c : ℝ) (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    xiOf (c • V) p = c * xiOf V p := rfl
@[simp] lemma tauOf_smul (c : ℝ) (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    tauOf (c • V) p = c * tauOf V p := rfl
@[simp] lemma phiOf_smul (c : ℝ) (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    phiOf (c • V) p = c * phiOf V p := rfl

lemma isSmooth_contDiff_xiOf {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth) :
    ContDiff ℝ ∞ (xiOf V) :=
  hV.contDiff_xi_coord 0

lemma isSmooth_contDiff_tauOf {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth) :
    ContDiff ℝ ∞ (tauOf V) :=
  hV.contDiff_xi_coord 1

lemma isSmooth_contDiff_phiOf {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth) :
    ContDiff ℝ ∞ (phiOf V) :=
  hV.contDiff_eta

/-- Explicit coordinate formula for `φ^x = prolong1 ... 0` (eq. (26) of `arXiv:2104.11989`). -/
@[expose] noncomputable def prolongPhiX (V : Manifold.ScalarPdeVectorField 2) (p : BasePt)
    (u₁ u₂ : ℝ) : ℝ :=
  let ξ := xiOf V;
  let τ := tauOf V;
  let φ := phiOf V;
  partialX φ p + partialU φ p * u₁ - (partialX ξ p + partialU ξ p * u₁) * u₁ -
    (partialX τ p + partialU τ p * u₁) * u₂

lemma prolongPhiX_def (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) (u₁ u₂ : ℝ) :
    prolongPhiX V p u₁ u₂ =
      partialX (phiOf V) p + partialU (phiOf V) p * u₁ -
        (partialX (xiOf V) p + partialU (xiOf V) p * u₁) * u₁ -
        (partialX (tauOf V) p + partialU (tauOf V) p * u₁) * u₂ := rfl

/-- Explicit coordinate formula for `φ^y = prolong1 ... 1` (eq. (26) of `arXiv:2104.11989`). -/
@[expose] noncomputable def prolongPhiY (V : Manifold.ScalarPdeVectorField 2) (p : BasePt)
    (u₁ u₂ : ℝ) : ℝ :=
  let ξ := xiOf V;
  let τ := tauOf V;
  let φ := phiOf V;
  partialY φ p + partialU φ p * u₂ - (partialY ξ p + partialU ξ p * u₂) * u₁ -
    (partialY τ p + partialU τ p * u₂) * u₂

lemma prolongPhiY_def (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) (u₁ u₂ : ℝ) :
    prolongPhiY V p u₁ u₂ =
      partialY (phiOf V) p + partialU (phiOf V) p * u₂ -
        (partialY (xiOf V) p + partialU (xiOf V) p * u₂) * u₁ -
        (partialY (tauOf V) p + partialU (tauOf V) p * u₂) * u₂ := rfl

/-- Explicit coordinate formula for `φ^{xx} = prolong2 ... 0 0` (eq. (26) of `arXiv:2104.11989`). -/
@[expose] noncomputable def prolongPhiXX (V : Manifold.ScalarPdeVectorField 2) (p : BasePt)
    (u₁ u₂ u₁₁ u₁₂ : ℝ) : ℝ :=
  let ξ := xiOf V;
  let τ := tauOf V;
  let φ := phiOf V;
  -(partialU (partialU ξ) p * u₁ ^ 3 + partialU (partialU τ) p * u₁ ^ 2 * u₂ +
    3 * partialU ξ p * u₁ * u₁₁ + 2 * partialU τ p * u₁ * u₁₂ + partialU τ p * u₂ * u₁₁ +
    2 * partialX (partialU ξ) p * u₁ ^ 2 + 2 * partialX (partialU τ) p * u₁ * u₂ -
    partialU (partialU φ) p * u₁ ^ 2 - partialU φ p * u₁₁ +
    2 * partialX ξ p * u₁₁ + 2 * partialX τ p * u₁₂ - 2 * partialX (partialU φ) p * u₁ +
    partialX (partialX ξ) p * u₁ + partialX (partialX τ) p * u₂ - partialX (partialX φ) p)

lemma prolongPhiXX_def (V : Manifold.ScalarPdeVectorField 2) (p : BasePt)
    (u₁ u₂ u₁₁ u₁₂ : ℝ) :
    prolongPhiXX V p u₁ u₂ u₁₁ u₁₂ =
      -(partialU (partialU (xiOf V)) p * u₁ ^ 3 +
        partialU (partialU (tauOf V)) p * u₁ ^ 2 * u₂ +
        3 * partialU (xiOf V) p * u₁ * u₁₁ + 2 * partialU (tauOf V) p * u₁ * u₁₂ +
        partialU (tauOf V) p * u₂ * u₁₁ +
        2 * partialX (partialU (xiOf V)) p * u₁ ^ 2 +
        2 * partialX (partialU (tauOf V)) p * u₁ * u₂ -
        partialU (partialU (phiOf V)) p * u₁ ^ 2 - partialU (phiOf V) p * u₁₁ +
        2 * partialX (xiOf V) p * u₁₁ + 2 * partialX (tauOf V) p * u₁₂ -
        2 * partialX (partialU (phiOf V)) p * u₁ +
        partialX (partialX (xiOf V)) p * u₁ + partialX (partialX (tauOf V)) p * u₂ -
        partialX (partialX (phiOf V)) p) := rfl

/-- Explicit coordinate formula for `φ^{xxx} = prolong3 ... 0 0 0` (eq. (26) of
`arXiv:2104.11989`). -/
@[expose] noncomputable def prolongPhiXXX (V : Manifold.ScalarPdeVectorField 2) (p : BasePt)
    (u₁ u₂ u₁₁ u₁₂ u₁₁₁ u₁₁₂ : ℝ) : ℝ :=
  let ξ := xiOf V;
  let τ := tauOf V;
  let φ := phiOf V;
  -(3 * partialU τ p * u₁₁ * u₁₂ + 4 * partialU ξ p * u₁ * u₁₁₁ +
    partialU τ p * u₂ * u₁₁₁ + 3 * partialU τ p * u₁ * u₁₁₂ +
    6 * partialU (partialU ξ) p * u₁ ^ 2 * u₁₁ + 3 * partialU (partialU τ) p * u₁ ^ 2 * u₁₂ -
    3 * partialU (partialU φ) p * u₁ * u₁₁ + 3 * partialX (partialX (partialU τ)) p * u₁ * u₂ +
    3 * partialX (partialU (partialU τ)) p * u₁ ^ 2 * u₂ + 9 * partialX (partialU ξ) p * u₁ * u₁₁ +
    3 * partialX (partialU τ) p * u₂ * u₁₁ + 6 * partialX (partialU τ) p * u₁ * u₁₂ +
    partialU (partialU (partialU τ)) p * u₁ ^ 3 * u₂ + 3 * partialU (partialU τ) p * u₁ * u₂ * u₁₁ -
    3 * partialX (partialX (partialU φ)) p * u₁ + 3 * partialX (partialX (partialU ξ)) p * u₁ ^ 2 +
    partialX (partialX (partialX ξ)) p * u₁ + partialX (partialX (partialX τ)) p * u₂ +
    3 * partialX (partialU (partialU ξ)) p * u₁ ^ 3 -
    3 * partialX (partialU (partialU φ)) p * u₁ ^ 2 -
    3 * partialX (partialU φ) p * u₁₁ + 3 * partialX (partialX ξ) p * u₁₁ +
    3 * partialX (partialX τ) p * u₁₂ + partialU (partialU (partialU ξ)) p * u₁ ^ 4 -
    partialU (partialU (partialU φ)) p * u₁ ^ 3 - partialX (partialX (partialX φ)) p +
    3 * partialU ξ p * u₁₁ ^ 2 - partialU φ p * u₁₁₁ + 3 * partialX ξ p * u₁₁₁ +
    3 * partialX τ p * u₁₁₂)

lemma prolongPhiXXX_def (V : Manifold.ScalarPdeVectorField 2) (p : BasePt)
    (u₁ u₂ u₁₁ u₁₂ u₁₁₁ u₁₁₂ : ℝ) :
    prolongPhiXXX V p u₁ u₂ u₁₁ u₁₂ u₁₁₁ u₁₁₂ =
      -(3 * partialU (tauOf V) p * u₁₁ * u₁₂ + 4 * partialU (xiOf V) p * u₁ * u₁₁₁ +
        partialU (tauOf V) p * u₂ * u₁₁₁ + 3 * partialU (tauOf V) p * u₁ * u₁₁₂ +
        6 * partialU (partialU (xiOf V)) p * u₁ ^ 2 * u₁₁ +
        3 * partialU (partialU (tauOf V)) p * u₁ ^ 2 * u₁₂ -
        3 * partialU (partialU (phiOf V)) p * u₁ * u₁₁ +
        3 * partialX (partialX (partialU (tauOf V))) p * u₁ * u₂ +
        3 * partialX (partialU (partialU (tauOf V))) p * u₁ ^ 2 * u₂ +
        9 * partialX (partialU (xiOf V)) p * u₁ * u₁₁ +
        3 * partialX (partialU (tauOf V)) p * u₂ * u₁₁ +
        6 * partialX (partialU (tauOf V)) p * u₁ * u₁₂ +
        partialU (partialU (partialU (tauOf V))) p * u₁ ^ 3 * u₂ +
        3 * partialU (partialU (tauOf V)) p * u₁ * u₂ * u₁₁ -
        3 * partialX (partialX (partialU (phiOf V))) p * u₁ +
        3 * partialX (partialX (partialU (xiOf V))) p * u₁ ^ 2 +
        partialX (partialX (partialX (xiOf V))) p * u₁ +
        partialX (partialX (partialX (tauOf V))) p * u₂ +
        3 * partialX (partialU (partialU (xiOf V))) p * u₁ ^ 3 -
        3 * partialX (partialU (partialU (phiOf V))) p * u₁ ^ 2 -
        3 * partialX (partialU (phiOf V)) p * u₁₁ +
        3 * partialX (partialX (xiOf V)) p * u₁₁ +
        3 * partialX (partialX (tauOf V)) p * u₁₂ +
        partialU (partialU (partialU (xiOf V))) p * u₁ ^ 4 -
        partialU (partialU (partialU (phiOf V))) p * u₁ ^ 3 -
        partialX (partialX (partialX (phiOf V))) p +
        3 * partialU (xiOf V) p * u₁₁ ^ 2 - partialU (phiOf V) p * u₁₁₁ +
        3 * partialX (xiOf V) p * u₁₁₁ + 3 * partialX (tauOf V) p * u₁₁₂) := rfl

private lemma totalDeriv1_zero_coord {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : BasePt) (u₁ : Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv1 0 f p.1 p.2 u₁ = partialX f p + u₁ 0 * partialU f p := by
  rw [Manifold.pdeTotalDeriv1_eq_coord 0 (hf.differentiable (by simp) p)]
  rfl

private lemma totalDeriv1_one_coord {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : BasePt) (u₁ : Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv1 1 f p.1 p.2 u₁ = partialY f p + u₁ 1 * partialU f p := by
  rw [Manifold.pdeTotalDeriv1_eq_coord 1 (hf.differentiable (by simp) p)]
  rfl

/-- Agreement of `V.prolong1 ... 0` with the coordinate formula `prolongPhiX` (eq. (26)). -/
theorem prolong1_zero_eq {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    (p : BasePt) (u₁ : Fin 2 → ℝ) :
    V.prolong1 p.1 p.2 u₁ 0 = prolongPhiX V p (u₁ 0) (u₁ 1) := by
  rw [Manifold.ScalarPdeVectorField.prolong1_def, Fin.sum_univ_two]
  rw [totalDeriv1_zero_coord hV.contDiff_eta p u₁,
    totalDeriv1_zero_coord (hV.contDiff_xi_coord 0) p u₁,
    totalDeriv1_zero_coord (hV.contDiff_xi_coord 1) p u₁]
  change partialX (phiOf V) p + u₁ 0 * partialU (phiOf V) p -
      (u₁ 0 * (partialX (xiOf V) p + u₁ 0 * partialU (xiOf V) p) +
        u₁ 1 * (partialX (tauOf V) p + u₁ 0 * partialU (tauOf V) p)) =
    prolongPhiX V p (u₁ 0) (u₁ 1)
  simp only [prolongPhiX]
  ring

/-- Agreement of `V.prolong1 ... 1` with the coordinate formula `prolongPhiY` (eq. (26)). -/
theorem prolong1_one_eq {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    (p : BasePt) (u₁ : Fin 2 → ℝ) :
    V.prolong1 p.1 p.2 u₁ 1 = prolongPhiY V p (u₁ 0) (u₁ 1) := by
  rw [Manifold.ScalarPdeVectorField.prolong1_def, Fin.sum_univ_two]
  rw [totalDeriv1_one_coord hV.contDiff_eta p u₁,
    totalDeriv1_one_coord (hV.contDiff_xi_coord 0) p u₁,
    totalDeriv1_one_coord (hV.contDiff_xi_coord 1) p u₁]
  change partialY (phiOf V) p + u₁ 1 * partialU (phiOf V) p -
      (u₁ 0 * (partialY (xiOf V) p + u₁ 1 * partialU (xiOf V) p) +
        u₁ 1 * (partialY (tauOf V) p + u₁ 1 * partialU (tauOf V) p)) =
    prolongPhiY V p (u₁ 0) (u₁ 1)
  simp only [prolongPhiY]
  ring

private lemma totalDeriv2_zero_base {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : BasePt) (u₁ : Fin 2 → ℝ) (u₂ : Fin 2 → Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv2 0
      (fun q : Manifold.ScalarJet1 2 ↦ f (q.1, q.2.1)) p.1 p.2 u₁ u₂ =
      partialX f p + u₁ 0 * partialU f p := by
  have hd : DifferentiableAt ℝ f p := hf.differentiable (by simp) p
  let L : Manifold.ScalarJet1 2 →L[ℝ] BasePt :=
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).prod
      ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  have hc : HasFDerivAt (fun q : Manifold.ScalarJet1 2 ↦ f (q.1, q.2.1))
      ((fderiv ℝ f p).comp L) (p.1, p.2, u₁) :=
    hd.hasFDerivAt.comp (p.1, p.2, u₁) L.hasFDerivAt
  rw [Manifold.pdeTotalDeriv2_def, hc.fderiv]
  change fderiv ℝ f p (Pi.single 0 1, u₁ 0) = _
  rw [Manifold.fderiv_eq_indep_dep_sum hd]
  simp [Fin.sum_univ_two, partialX_def, partialU_def, mul_comm]

private lemma totalDeriv2_zero_u1_zero (p : BasePt) (u₁ : Fin 2 → ℝ) (u₂ : Fin 2 → Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv2 0
      (fun q : Manifold.ScalarJet1 2 ↦ q.2.2 0) p.1 p.2 u₁ u₂ = u₂ 0 0 := by
  let L : Manifold.ScalarJet1 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  have hf : HasFDerivAt (fun q : Manifold.ScalarJet1 2 ↦ q.2.2 0) L (p.1, p.2, u₁) :=
    L.hasFDerivAt
  rw [Manifold.pdeTotalDeriv2_def, hf.fderiv]
  simp [L]

private lemma totalDeriv2_zero_u1_one (p : BasePt) (u₁ : Fin 2 → ℝ) (u₂ : Fin 2 → Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv2 0
      (fun q : Manifold.ScalarJet1 2 ↦ q.2.2 1) p.1 p.2 u₁ u₂ = u₂ 0 1 := by
  let L : Manifold.ScalarJet1 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  have hf : HasFDerivAt (fun q : Manifold.ScalarJet1 2 ↦ q.2.2 1) L (p.1, p.2, u₁) :=
    L.hasFDerivAt
  rw [Manifold.pdeTotalDeriv2_def, hf.fderiv]
  simp [L]

/-- Agreement of `V.prolong2 ... 0 0` with the coordinate formula `prolongPhiXX` (eq. (26)),
up to the mixed-partial discrepancy `u₂ 1 0 - u₂ 0 1`. -/
theorem prolong2_zero_zero_eq {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    (p : BasePt) (u₁ : Fin 2 → ℝ) (u₂ : Fin 2 → Fin 2 → ℝ) :
    V.prolong2 p.1 p.2 u₁ u₂ 0 0 =
      prolongPhiXX V p (u₁ 0) (u₁ 1) (u₂ 0 0) (u₂ 0 1) -
        (partialX (tauOf V) p + partialU (tauOf V) p * u₁ 0) * (u₂ 1 0 - u₂ 0 1) := by
  have hξ := isSmooth_contDiff_xiOf hV
  have hτ := isSmooth_contDiff_tauOf hV
  have hφ := isSmooth_contDiff_phiOf hV
  have hφ_x := contDiffOn_univ.mp (contDiffOn_partialX isOpen_univ (contDiffOn_univ.mpr hφ))
  have hφ_u := contDiffOn_univ.mp (contDiffOn_partialU isOpen_univ (contDiffOn_univ.mpr hφ))
  have hξ_x := contDiffOn_univ.mp (contDiffOn_partialX isOpen_univ (contDiffOn_univ.mpr hξ))
  have hξ_u := contDiffOn_univ.mp (contDiffOn_partialU isOpen_univ (contDiffOn_univ.mpr hξ))
  have hτ_x := contDiffOn_univ.mp (contDiffOn_partialX isOpen_univ (contDiffOn_univ.mpr hτ))
  have hτ_u := contDiffOn_univ.mp (contDiffOn_partialU isOpen_univ (contDiffOn_univ.mpr hτ))
  have hp1_fn : (fun q : Manifold.ScalarJet1 2 ↦ V.prolong1 q.1 q.2.1 q.2.2 0) =
      fun q : Manifold.ScalarJet1 2 ↦
        partialX (phiOf V) (q.1, q.2.1) + partialU (phiOf V) (q.1, q.2.1) * q.2.2 0 -
          (partialX (xiOf V) (q.1, q.2.1) + partialU (xiOf V) (q.1, q.2.1) * q.2.2 0) * q.2.2 0 -
          (partialX (tauOf V) (q.1, q.2.1) + partialU (tauOf V) (q.1, q.2.1) * q.2.2 0) *
            q.2.2 1 := by
    funext q; exact prolong1_zero_eq hV (q.1, q.2.1) q.2.2
  rw [Manifold.ScalarPdeVectorField.prolong2_def, hp1_fn, Fin.sum_univ_two,
    totalDeriv1_zero_coord (hV.contDiff_xi_coord 0) p u₁,
    totalDeriv1_zero_coord (hV.contDiff_xi_coord 1) p u₁]
  have d_base : ∀ {f : BasePt → ℝ}, ContDiff ℝ ∞ f →
      DifferentiableAt ℝ (fun q : Manifold.ScalarJet1 2 ↦ f (q.1, q.2.1)) (p.1, p.2, u₁) :=
    fun hf ↦ (hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).differentiable
      (by simp) _
  have d_u1_0 : DifferentiableAt ℝ (fun q : Manifold.ScalarJet1 2 ↦ q.2.2 0) (p.1, p.2, u₁) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))).differentiableAt
  have d_u1_1 : DifferentiableAt ℝ (fun q : Manifold.ScalarJet1 2 ↦ q.2.2 1) (p.1, p.2, u₁) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))).differentiableAt
  have h_add : ∀ (A B : Manifold.ScalarJet1 2 → ℝ),
      DifferentiableAt ℝ A (p.1, p.2, u₁) → DifferentiableAt ℝ B (p.1, p.2, u₁) →
      Manifold.pdeTotalDeriv2 0 (fun q ↦ A q + B q) p.1 p.2 u₁ u₂ =
        Manifold.pdeTotalDeriv2 0 A p.1 p.2 u₁ u₂ + Manifold.pdeTotalDeriv2 0 B p.1 p.2 u₁ u₂ :=
    fun _ _ hA hB ↦ Manifold.pdeTotalDeriv2_add 0 hA hB
  have h_sub : ∀ (A B : Manifold.ScalarJet1 2 → ℝ),
      DifferentiableAt ℝ A (p.1, p.2, u₁) → DifferentiableAt ℝ B (p.1, p.2, u₁) →
      Manifold.pdeTotalDeriv2 0 (fun q ↦ A q - B q) p.1 p.2 u₁ u₂ =
        Manifold.pdeTotalDeriv2 0 A p.1 p.2 u₁ u₂ - Manifold.pdeTotalDeriv2 0 B p.1 p.2 u₁ u₂ :=
    fun _ _ hA hB ↦ Manifold.pdeTotalDeriv2_sub 0 hA hB
  have h_mul : ∀ (A B : Manifold.ScalarJet1 2 → ℝ),
      DifferentiableAt ℝ A (p.1, p.2, u₁) → DifferentiableAt ℝ B (p.1, p.2, u₁) →
      Manifold.pdeTotalDeriv2 0 (fun q ↦ A q * B q) p.1 p.2 u₁ u₂ =
        Manifold.pdeTotalDeriv2 0 A p.1 p.2 u₁ u₂ * B (p.1, p.2, u₁) +
          A (p.1, p.2, u₁) * Manifold.pdeTotalDeriv2 0 B p.1 p.2 u₁ u₂ := by
    intro A B hA hB
    rw [Manifold.pdeTotalDeriv2_def, (hA.hasFDerivAt.fun_mul hB.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Manifold.pdeTotalDeriv2_def]
    ring
  have d_add : ∀ {A B : Manifold.ScalarJet1 2 → ℝ},
      DifferentiableAt ℝ A (p.1, p.2, u₁) → DifferentiableAt ℝ B (p.1, p.2, u₁) →
      DifferentiableAt ℝ (fun q ↦ A q + B q) (p.1, p.2, u₁) := fun hA hB ↦ hA.add hB
  have d_sub : ∀ {A B : Manifold.ScalarJet1 2 → ℝ},
      DifferentiableAt ℝ A (p.1, p.2, u₁) → DifferentiableAt ℝ B (p.1, p.2, u₁) →
      DifferentiableAt ℝ (fun q ↦ A q - B q) (p.1, p.2, u₁) := fun hA hB ↦ hA.sub hB
  have d_mul : ∀ {A B : Manifold.ScalarJet1 2 → ℝ},
      DifferentiableAt ℝ A (p.1, p.2, u₁) → DifferentiableAt ℝ B (p.1, p.2, u₁) →
      DifferentiableAt ℝ (fun q ↦ A q * B q) (p.1, p.2, u₁) := fun hA hB ↦ hA.mul hB
  rw [h_sub _ _
      (d_sub (d_add (d_base hφ_x) (d_mul (d_base hφ_u) d_u1_0))
        (d_mul (d_add (d_base hξ_x) (d_mul (d_base hξ_u) d_u1_0)) d_u1_0))
      (d_mul (d_add (d_base hτ_x) (d_mul (d_base hτ_u) d_u1_0)) d_u1_1),
    h_sub _ _
      (d_add (d_base hφ_x) (d_mul (d_base hφ_u) d_u1_0))
      (d_mul (d_add (d_base hξ_x) (d_mul (d_base hξ_u) d_u1_0)) d_u1_0),
    h_add _ _ (d_base hφ_x) (d_mul (d_base hφ_u) d_u1_0),
    h_mul _ _ (d_base hφ_u) d_u1_0,
    h_mul _ _ (d_add (d_base hξ_x) (d_mul (d_base hξ_u) d_u1_0)) d_u1_0,
    h_add _ _ (d_base hξ_x) (d_mul (d_base hξ_u) d_u1_0),
    h_mul _ _ (d_base hξ_u) d_u1_0,
    h_mul _ _ (d_add (d_base hτ_x) (d_mul (d_base hτ_u) d_u1_0)) d_u1_1,
    h_add _ _ (d_base hτ_x) (d_mul (d_base hτ_u) d_u1_0),
    h_mul _ _ (d_base hτ_u) d_u1_0,
    totalDeriv2_zero_base hφ_x, totalDeriv2_zero_base hφ_u,
    totalDeriv2_zero_base hξ_x, totalDeriv2_zero_base hξ_u,
    totalDeriv2_zero_base hτ_x, totalDeriv2_zero_base hτ_u,
    totalDeriv2_zero_u1_zero, totalDeriv2_zero_u1_one]
  have hc_xu : partialU (partialX (xiOf V)) p = partialX (partialU (xiOf V)) p :=
    (partialX_partialU_comm ((hξ.of_le (by simp)).contDiffAt (x := p))).symm
  have hc_tu : partialU (partialX (tauOf V)) p = partialX (partialU (tauOf V)) p :=
    (partialX_partialU_comm ((hτ.of_le (by simp)).contDiffAt (x := p))).symm
  have hc_pu : partialU (partialX (phiOf V)) p = partialX (partialU (phiOf V)) p :=
    (partialX_partialU_comm ((hφ.of_le (by simp)).contDiffAt (x := p))).symm
  simp only [prolongPhiXX]
  rw [hc_xu, hc_tu, hc_pu]
  change _ - (u₂ 0 0 * (partialX (xiOf V) p + u₁ 0 * partialU (xiOf V) p) +
      u₂ 1 0 * (partialX (tauOf V) p + u₁ 0 * partialU (tauOf V) p)) = _
  ring

/-- Agreement of `V.prolong2 ... 0 0` with `prolongPhiXX` (eq. (26)) on symmetric 2-jets. -/
theorem prolong2_zero_zero_eq_of_symm {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    (p : BasePt) (u₁ : Fin 2 → ℝ) (u₂ : Fin 2 → Fin 2 → ℝ) (hu2 : u₂ 1 0 = u₂ 0 1) :
    V.prolong2 p.1 p.2 u₁ u₂ 0 0 = prolongPhiXX V p (u₁ 0) (u₁ 1) (u₂ 0 0) (u₂ 0 1) := by
  rw [prolong2_zero_zero_eq hV, hu2]; ring

private lemma totalDeriv3_zero_base {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : BasePt) (u₁ : Fin 2 → ℝ) (u₂ : Fin 2 → Fin 2 → ℝ) (u₃ : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv3 0
      (fun q : Manifold.ScalarJet2 2 ↦ f (q.1, q.2.1)) p.1 p.2 u₁ u₂ u₃ =
      partialX f p + u₁ 0 * partialU f p := by
  have hd : DifferentiableAt ℝ f p := hf.differentiable (by simp) p
  let L : Manifold.ScalarJet2 2 →L[ℝ] BasePt :=
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).prod
      ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  have hc : HasFDerivAt (fun q : Manifold.ScalarJet2 2 ↦ f (q.1, q.2.1))
      ((fderiv ℝ f p).comp L) (p.1, p.2, u₁, u₂) :=
    hd.hasFDerivAt.comp (p.1, p.2, u₁, u₂) L.hasFDerivAt
  rw [Manifold.pdeTotalDeriv3_def, hc.fderiv]
  change fderiv ℝ f p (Pi.single 0 1, u₁ 0) = _
  rw [Manifold.fderiv_eq_indep_dep_sum hd]
  simp [Fin.sum_univ_two, partialX_def, partialU_def, mul_comm]

private lemma totalDeriv3_zero_u1 (k : Fin 2) (p : BasePt) (u₁ : Fin 2 → ℝ)
    (u₂ : Fin 2 → Fin 2 → ℝ) (u₃ : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv3 0
      (fun q : Manifold.ScalarJet2 2 ↦ q.2.2.1 k) p.1 p.2 u₁ u₂ u₃ = u₂ 0 k := by
  let L : Manifold.ScalarJet2 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → Fin 2 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
  have hf : HasFDerivAt (fun q : Manifold.ScalarJet2 2 ↦ q.2.2.1 k) L (p.1, p.2, u₁, u₂) :=
    L.hasFDerivAt
  rw [Manifold.pdeTotalDeriv3_def, hf.fderiv]
  simp [L]

private lemma totalDeriv3_zero_u2 (j k : Fin 2) (p : BasePt) (u₁ : Fin 2 → ℝ)
    (u₂ : Fin 2 → Fin 2 → ℝ) (u₃ : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    Manifold.pdeTotalDeriv3 0
      (fun q : Manifold.ScalarJet2 2 ↦ q.2.2.2 j k) p.1 p.2 u₁ u₂ u₃ = u₃ 0 j k := by
  let L : Manifold.ScalarJet2 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) j).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))))
  have hf : HasFDerivAt (fun q : Manifold.ScalarJet2 2 ↦ q.2.2.2 j k) L (p.1, p.2, u₁, u₂) :=
    L.hasFDerivAt
  rw [Manifold.pdeTotalDeriv3_def, hf.fderiv]
  simp [L]

/-- Agreement of `V.prolong3 ... 0 0 0` with the coordinate formula `prolongPhiXXX` (eq. (26))
on symmetric third jets `Manifold.IsSymmJet3 u₂ u₃`. -/
theorem prolong3_zero_zero_zero_eq {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    (p : BasePt) (u₁ : Fin 2 → ℝ) (u₂ : Fin 2 → Fin 2 → ℝ) (u₃ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hsymm : Manifold.IsSymmJet3 u₂ u₃) :
    V.prolong3 p.1 p.2 u₁ u₂ u₃ 0 0 0 =
      prolongPhiXXX V p (u₁ 0) (u₁ 1) (u₂ 0 0) (u₂ 0 1) (u₃ 0 0 0) (u₃ 0 0 1) := by
  obtain ⟨hs2, hs3⟩ := Manifold.isSymmJet3_iff.mp hsymm
  have hu2 : u₂ 0 1 = u₂ 1 0 := hs2 0 1
  have hu3_010 : u₃ 0 0 1 = u₃ 0 1 0 := (hs3 0 0 1).2
  have hu3_100 : u₃ 0 0 1 = u₃ 1 0 0 := (hs3 0 0 1).2.trans (hs3 1 0 0).1.symm
  have hξ := isSmooth_contDiff_xiOf hV
  have hτ := isSmooth_contDiff_tauOf hV
  have hφ := isSmooth_contDiff_phiOf hV
  have h1x := fun {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) ↦
    contDiffOn_univ.mp (contDiffOn_partialX isOpen_univ (contDiffOn_univ.mpr hf))
  have h1u := fun {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) ↦
    contDiffOn_univ.mp (contDiffOn_partialU isOpen_univ (contDiffOn_univ.mpr hf))
  have d_base : ∀ {f : BasePt → ℝ}, ContDiff ℝ ∞ f →
      DifferentiableAt ℝ (fun q : Manifold.ScalarJet2 2 ↦ f (q.1, q.2.1)) (p.1, p.2, u₁, u₂) :=
    fun hf ↦ (hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).differentiable
      (by simp) _
  have d_u1 : ∀ k : Fin 2,
      DifferentiableAt ℝ (fun q : Manifold.ScalarJet2 2 ↦ q.2.2.1 k) (p.1, p.2, u₁, u₂) :=
    fun k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → Fin 2 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))).differentiableAt
  have d_u2 : ∀ j k : Fin 2,
      DifferentiableAt ℝ (fun q : Manifold.ScalarJet2 2 ↦ q.2.2.2 j k) (p.1, p.2, u₁, u₂) :=
    fun j k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) j).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp
            (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))))).differentiableAt
  have h_add : ∀ (A B : Manifold.ScalarJet2 2 → ℝ),
      DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) → DifferentiableAt ℝ B (p.1, p.2, u₁, u₂) →
      Manifold.pdeTotalDeriv3 0 (fun q ↦ A q + B q) p.1 p.2 u₁ u₂ u₃ =
        Manifold.pdeTotalDeriv3 0 A p.1 p.2 u₁ u₂ u₃ +
          Manifold.pdeTotalDeriv3 0 B p.1 p.2 u₁ u₂ u₃ :=
    fun _ _ hA hB ↦ Manifold.pdeTotalDeriv3_add 0 hA hB
  have h_sub : ∀ (A B : Manifold.ScalarJet2 2 → ℝ),
      DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) → DifferentiableAt ℝ B (p.1, p.2, u₁, u₂) →
      Manifold.pdeTotalDeriv3 0 (fun q ↦ A q - B q) p.1 p.2 u₁ u₂ u₃ =
        Manifold.pdeTotalDeriv3 0 A p.1 p.2 u₁ u₂ u₃ -
          Manifold.pdeTotalDeriv3 0 B p.1 p.2 u₁ u₂ u₃ :=
    fun _ _ hA hB ↦ Manifold.pdeTotalDeriv3_sub 0 hA hB
  have h_mul : ∀ {A B : Manifold.ScalarJet2 2 → ℝ},
      DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) → DifferentiableAt ℝ B (p.1, p.2, u₁, u₂) →
      Manifold.pdeTotalDeriv3 0 (fun q ↦ A q * B q) p.1 p.2 u₁ u₂ u₃ =
        Manifold.pdeTotalDeriv3 0 A p.1 p.2 u₁ u₂ u₃ * B (p.1, p.2, u₁, u₂) +
          A (p.1, p.2, u₁, u₂) * Manifold.pdeTotalDeriv3 0 B p.1 p.2 u₁ u₂ u₃ := by
    intro A B hA hB
    rw [Manifold.pdeTotalDeriv3_def, (hA.hasFDerivAt.fun_mul hB.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Manifold.pdeTotalDeriv3_def]
    ring
  have h_smul3 : ∀ {c : ℝ} {A : Manifold.ScalarJet2 2 → ℝ},
      DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
      Manifold.pdeTotalDeriv3 0 (fun q ↦ c * A q) p.1 p.2 u₁ u₂ u₃ =
        c * Manifold.pdeTotalDeriv3 0 A p.1 p.2 u₁ u₂ u₃ := by
    intro c A hA
    have : (fun q ↦ c * A q) = fun q ↦ (fun _ ↦ c) q * A q := rfl
    rw [this, h_mul (differentiableAt_const c) hA]
    have hc0 :
        Manifold.pdeTotalDeriv3 0 (fun _ : Manifold.ScalarJet2 2 ↦ c) p.1 p.2 u₁ u₂ u₃ = 0 := by
      have : (fun _ : Manifold.ScalarJet2 2 ↦ c) =
          fun q ↦ (fun _ : BasePt ↦ c) (q.1, q.2.1) := rfl
      rw [this, totalDeriv3_zero_base contDiff_const, partialX_const, partialU_const]; ring
    rw [hc0]; ring
  have d_add : ∀ {A B : Manifold.ScalarJet2 2 → ℝ},
      DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
      DifferentiableAt ℝ B (p.1, p.2, u₁, u₂) →
      DifferentiableAt ℝ (fun q ↦ A q + B q) (p.1, p.2, u₁, u₂) :=
    fun hA hB ↦ hA.add hB
  have d_sub : ∀ {A B : Manifold.ScalarJet2 2 → ℝ},
      DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
      DifferentiableAt ℝ B (p.1, p.2, u₁, u₂) →
      DifferentiableAt ℝ (fun q ↦ A q - B q) (p.1, p.2, u₁, u₂) :=
    fun hA hB ↦ hA.sub hB
  have d_prod : ∀ (A B : Manifold.ScalarJet2 2 → ℝ),
      DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
      DifferentiableAt ℝ B (p.1, p.2, u₁, u₂) →
      DifferentiableAt ℝ (fun q ↦ A q * B q) (p.1, p.2, u₁, u₂) :=
    fun _ _ hA hB ↦ hA.mul hB
  have h_disc :
      Manifold.pdeTotalDeriv3 0
        (fun q : Manifold.ScalarJet2 2 ↦
          (partialX (tauOf V) (q.1, q.2.1) + partialU (tauOf V) (q.1, q.2.1) * q.2.2.1 0) *
            (q.2.2.2 1 0 - q.2.2.2 0 1)) p.1 p.2 u₁ u₂ u₃ = 0 := by
    rw [h_mul (d_add (d_base (h1x hτ)) (d_prod _ _ (d_base (h1u hτ)) (d_u1 0)))
        (d_sub (d_u2 1 0) (d_u2 0 1)),
      h_sub _ _ (d_u2 1 0) (d_u2 0 1), totalDeriv3_zero_u2, totalDeriv3_zero_u2]
    change _ * (u₂ 1 0 - u₂ 0 1) + _ * (u₃ 0 1 0 - u₃ 0 0 1) = 0
    rw [← hu2, ← hu3_010]; ring
  have hp2_fn : (fun q : Manifold.ScalarJet2 2 ↦ V.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 0 0) =
      fun q : Manifold.ScalarJet2 2 ↦
        prolongPhiXX V (q.1, q.2.1) (q.2.2.1 0) (q.2.2.1 1) (q.2.2.2 0 0) (q.2.2.2 0 1) -
          (partialX (tauOf V) (q.1, q.2.1) + partialU (tauOf V) (q.1, q.2.1) * q.2.2.1 0) *
            (q.2.2.2 1 0 - q.2.2.2 0 1) := by
    funext q; exact prolong2_zero_zero_eq hV (q.1, q.2.1) q.2.2.1 q.2.2.2
  rw [Manifold.ScalarPdeVectorField.prolong3_def, hp2_fn, Fin.sum_univ_two,
    totalDeriv1_zero_coord (hV.contDiff_xi_coord 0) p u₁,
    totalDeriv1_zero_coord (hV.contDiff_xi_coord 1) p u₁]
  simp only [prolongPhiXX]
  have d_main : DifferentiableAt ℝ
      (fun q : Manifold.ScalarJet2 2 ↦
        -(partialU (partialU (xiOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 3 +
          partialU (partialU (tauOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 2 * q.2.2.1 1 +
          3 * partialU (xiOf V) (q.1, q.2.1) * q.2.2.1 0 * q.2.2.2 0 0 +
          2 * partialU (tauOf V) (q.1, q.2.1) * q.2.2.1 0 * q.2.2.2 0 1 +
          partialU (tauOf V) (q.1, q.2.1) * q.2.2.1 1 * q.2.2.2 0 0 +
          2 * partialX (partialU (xiOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 2 +
          2 * partialX (partialU (tauOf V)) (q.1, q.2.1) * q.2.2.1 0 * q.2.2.1 1 -
          partialU (partialU (phiOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 2 -
          partialU (phiOf V) (q.1, q.2.1) * q.2.2.2 0 0 +
          2 * partialX (xiOf V) (q.1, q.2.1) * q.2.2.2 0 0 +
          2 * partialX (tauOf V) (q.1, q.2.1) * q.2.2.2 0 1 -
          2 * partialX (partialU (phiOf V)) (q.1, q.2.1) * q.2.2.1 0 +
          partialX (partialX (xiOf V)) (q.1, q.2.1) * q.2.2.1 0 +
          partialX (partialX (tauOf V)) (q.1, q.2.1) * q.2.2.1 1 -
          partialX (partialX (phiOf V)) (q.1, q.2.1))) (p.1, p.2, u₁, u₂) := by
    have d_c : ∀ (c : ℝ) (A : Manifold.ScalarJet2 2 → ℝ),
        DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
        DifferentiableAt ℝ (fun q ↦ c * A q) (p.1, p.2, u₁, u₂) := fun c _ hA ↦ hA.const_mul c
    have d_p : ∀ (n : ℕ) (A : Manifold.ScalarJet2 2 → ℝ),
        DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
        DifferentiableAt ℝ (fun q ↦ A q ^ n) (p.1, p.2, u₁, u₂) := fun n _ hA ↦ hA.pow n
    refine ((((((((((((((((d_prod _ _ (d_base (h1u (h1u hξ))) (d_p 3 _ (d_u1 0))).add
      ((d_prod _ _ (d_base (h1u (h1u hτ))) (d_p 2 _ (d_u1 0))).mul (d_u1 1))).add
      (((d_c 3 _ (d_base (h1u hξ))).mul (d_u1 0)).mul (d_u2 0 0))).add
      (((d_c 2 _ (d_base (h1u hτ))).mul (d_u1 0)).mul (d_u2 0 1))).add
      (((d_base (h1u hτ)).mul (d_u1 1)).mul (d_u2 0 0))).add
      ((d_c 2 _ (d_base (h1x (h1u hξ)))).mul (d_p 2 _ (d_u1 0)))).add
      (((d_c 2 _ (d_base (h1x (h1u hτ)))).mul (d_u1 0)).mul (d_u1 1))).sub
      ((d_base (h1u (h1u hφ))).mul (d_p 2 _ (d_u1 0)))).sub
      ((d_base (h1u hφ)).mul (d_u2 0 0))).add
      ((d_c 2 _ (d_base (h1x hξ))).mul (d_u2 0 0))).add
      ((d_c 2 _ (d_base (h1x hτ))).mul (d_u2 0 1))).sub
      ((d_c 2 _ (d_base (h1x (h1u hφ)))).mul (d_u1 0))).add
      ((d_base (h1x (h1x hξ))).mul (d_u1 0))).add
      ((d_base (h1x (h1x hτ))).mul (d_u1 1))).sub
      (d_base (h1x (h1x hφ))))).neg
  rw [h_sub _ _ d_main
      (d_prod _ _ (d_add (d_base (h1x hτ)) (d_prod _ _ (d_base (h1u hτ)) (d_u1 0)))
        (d_sub (d_u2 1 0) (d_u2 0 1))),
    h_disc, sub_zero, Manifold.pdeTotalDeriv3_neg]
  have hd_terms :
      Manifold.pdeTotalDeriv3 0
        (fun q : Manifold.ScalarJet2 2 ↦
          partialU (partialU (xiOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 3 +
            partialU (partialU (tauOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 2 * q.2.2.1 1 +
            3 * partialU (xiOf V) (q.1, q.2.1) * q.2.2.1 0 * q.2.2.2 0 0 +
            2 * partialU (tauOf V) (q.1, q.2.1) * q.2.2.1 0 * q.2.2.2 0 1 +
            partialU (tauOf V) (q.1, q.2.1) * q.2.2.1 1 * q.2.2.2 0 0 +
            2 * partialX (partialU (xiOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 2 +
            2 * partialX (partialU (tauOf V)) (q.1, q.2.1) * q.2.2.1 0 * q.2.2.1 1 -
            partialU (partialU (phiOf V)) (q.1, q.2.1) * q.2.2.1 0 ^ 2 -
            partialU (phiOf V) (q.1, q.2.1) * q.2.2.2 0 0 +
            2 * partialX (xiOf V) (q.1, q.2.1) * q.2.2.2 0 0 +
            2 * partialX (tauOf V) (q.1, q.2.1) * q.2.2.2 0 1 -
            2 * partialX (partialU (phiOf V)) (q.1, q.2.1) * q.2.2.1 0 +
            partialX (partialX (xiOf V)) (q.1, q.2.1) * q.2.2.1 0 +
            partialX (partialX (tauOf V)) (q.1, q.2.1) * q.2.2.1 1 -
            partialX (partialX (phiOf V)) (q.1, q.2.1)) p.1 p.2 u₁ u₂ u₃ =
      partialU (partialU (partialU (xiOf V))) p * u₁ 0 ^ 4 +
        3 * partialU (partialU (xiOf V)) p * u₁ 0 ^ 2 * u₂ 0 0 +
        partialU (partialU (partialU (tauOf V))) p * u₁ 0 ^ 3 * u₁ 1 +
        2 * partialU (partialU (tauOf V)) p * u₁ 0 * u₂ 0 0 * u₁ 1 +
        partialU (partialU (tauOf V)) p * u₁ 0 ^ 2 * u₂ 0 1 +
        3 * partialU (partialU (xiOf V)) p * u₁ 0 ^ 2 * u₂ 0 0 +
        3 * partialU (xiOf V) p * u₂ 0 0 ^ 2 +
        3 * partialU (xiOf V) p * u₁ 0 * u₃ 0 0 0 +
        2 * partialU (partialU (tauOf V)) p * u₁ 0 ^ 2 * u₂ 0 1 +
        2 * partialU (tauOf V) p * u₂ 0 0 * u₂ 0 1 +
        2 * partialU (tauOf V) p * u₁ 0 * u₃ 0 0 1 +
        partialU (partialU (tauOf V)) p * u₁ 0 * u₁ 1 * u₂ 0 0 +
        partialU (tauOf V) p * u₂ 0 1 * u₂ 0 0 +
        partialU (tauOf V) p * u₁ 1 * u₃ 0 0 0 +
        2 * partialU (partialX (partialU (xiOf V))) p * u₁ 0 ^ 3 +
        4 * partialX (partialU (xiOf V)) p * u₁ 0 * u₂ 0 0 +
        2 * partialU (partialX (partialU (tauOf V))) p * u₁ 0 ^ 2 * u₁ 1 +
        2 * partialX (partialU (tauOf V)) p * u₂ 0 0 * u₁ 1 +
        2 * partialX (partialU (tauOf V)) p * u₁ 0 * u₂ 0 1 -
        partialU (partialU (partialU (phiOf V))) p * u₁ 0 ^ 3 -
        2 * partialU (partialU (phiOf V)) p * u₁ 0 * u₂ 0 0 -
        partialU (partialU (phiOf V)) p * u₁ 0 * u₂ 0 0 -
        partialU (phiOf V) p * u₃ 0 0 0 +
        2 * partialU (partialX (xiOf V)) p * u₁ 0 * u₂ 0 0 +
        2 * partialX (xiOf V) p * u₃ 0 0 0 +
        2 * partialU (partialX (tauOf V)) p * u₁ 0 * u₂ 0 1 +
        2 * partialX (tauOf V) p * u₃ 0 0 1 -
        2 * partialU (partialX (partialU (phiOf V))) p * u₁ 0 ^ 2 -
        2 * partialX (partialU (phiOf V)) p * u₂ 0 0 +
        partialU (partialX (partialX (xiOf V))) p * u₁ 0 ^ 2 +
        partialX (partialX (xiOf V)) p * u₂ 0 0 +
        partialU (partialX (partialX (tauOf V))) p * u₁ 0 * u₁ 1 +
        partialX (partialX (tauOf V)) p * u₂ 0 1 -
        partialU (partialX (partialX (phiOf V))) p * u₁ 0 +
        (partialX (partialU (partialU (xiOf V))) p * u₁ 0 ^ 3 +
         partialX (partialU (partialU (tauOf V))) p * u₁ 0 ^ 2 * u₁ 1 +
         3 * partialX (partialU (xiOf V)) p * u₁ 0 * u₂ 0 0 +
         2 * partialX (partialU (tauOf V)) p * u₁ 0 * u₂ 0 1 +
         partialX (partialU (tauOf V)) p * u₁ 1 * u₂ 0 0 +
         2 * partialX (partialX (partialU (xiOf V))) p * u₁ 0 ^ 2 +
         2 * partialX (partialX (partialU (tauOf V))) p * u₁ 0 * u₁ 1 -
         partialX (partialU (partialU (phiOf V))) p * u₁ 0 ^ 2 -
         partialX (partialU (phiOf V)) p * u₂ 0 0 +
         2 * partialX (partialX (xiOf V)) p * u₂ 0 0 +
         2 * partialX (partialX (tauOf V)) p * u₂ 0 1 -
         2 * partialX (partialX (partialU (phiOf V))) p * u₁ 0 +
         partialX (partialX (partialX (xiOf V))) p * u₁ 0 +
         partialX (partialX (partialX (tauOf V))) p * u₁ 1 -
         partialX (partialX (partialX (phiOf V))) p) := by
    have h_pow2 : ∀ {A : Manifold.ScalarJet2 2 → ℝ},
        DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
        Manifold.pdeTotalDeriv3 0 (fun q ↦ A q ^ 2) p.1 p.2 u₁ u₂ u₃ =
          2 * A (p.1, p.2, u₁, u₂) * Manifold.pdeTotalDeriv3 0 A p.1 p.2 u₁ u₂ u₃ := by
      intro A hA
      have : (fun q ↦ A q ^ 2) = fun q ↦ A q * A q := funext fun q ↦ sq (A q)
      rw [this, h_mul hA hA]; ring
    have d_pow : ∀ (n : ℕ) (A : Manifold.ScalarJet2 2 → ℝ),
        DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
        DifferentiableAt ℝ (fun q ↦ A q ^ n) (p.1, p.2, u₁, u₂) :=
      fun n _ hA ↦ hA.pow n
    have h_pow3 : ∀ {A : Manifold.ScalarJet2 2 → ℝ},
        DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
        Manifold.pdeTotalDeriv3 0 (fun q ↦ A q ^ 3) p.1 p.2 u₁ u₂ u₃ =
          3 * A (p.1, p.2, u₁, u₂) ^ 2 * Manifold.pdeTotalDeriv3 0 A p.1 p.2 u₁ u₂ u₃ := by
      intro A hA
      have : (fun q ↦ A q ^ 3) = fun q ↦ A q * (A q ^ 2) := funext fun q ↦ by ring
      rw [this, h_mul hA (d_pow 2 _ hA), h_pow2 hA]; ring
    have d_const : ∀ (c : ℝ) (A : Manifold.ScalarJet2 2 → ℝ),
        DifferentiableAt ℝ A (p.1, p.2, u₁, u₂) →
        DifferentiableAt ℝ (fun q ↦ c * A q) (p.1, p.2, u₁, u₂) :=
      fun c _ hA ↦ hA.const_mul c
    have t1 := d_prod _ _ (d_base (h1u (h1u hξ))) (d_pow 3 _ (d_u1 0))
    have t2 := d_prod _ _ (d_prod _ _ (d_base (h1u (h1u hτ))) (d_pow 2 _ (d_u1 0))) (d_u1 1)
    have t3 := d_prod _ _ (d_prod _ _ (d_const 3 _ (d_base (h1u hξ))) (d_u1 0)) (d_u2 0 0)
    have t4 := d_prod _ _ (d_prod _ _ (d_const 2 _ (d_base (h1u hτ))) (d_u1 0)) (d_u2 0 1)
    have t5 := d_prod _ _ (d_prod _ _ (d_base (h1u hτ)) (d_u1 1)) (d_u2 0 0)
    have t6 := d_prod _ _ (d_const 2 _ (d_base (h1x (h1u hξ)))) (d_pow 2 _ (d_u1 0))
    have t7 := d_prod _ _ (d_prod _ _ (d_const 2 _ (d_base (h1x (h1u hτ)))) (d_u1 0)) (d_u1 1)
    have t8 := d_prod _ _ (d_base (h1u (h1u hφ))) (d_pow 2 _ (d_u1 0))
    have t9 := d_prod _ _ (d_base (h1u hφ)) (d_u2 0 0)
    have t10 := d_prod _ _ (d_const 2 _ (d_base (h1x hξ))) (d_u2 0 0)
    have t11 := d_prod _ _ (d_const 2 _ (d_base (h1x hτ))) (d_u2 0 1)
    have t12 := d_prod _ _ (d_const 2 _ (d_base (h1x (h1u hφ)))) (d_u1 0)
    have t13 := d_prod _ _ (d_base (h1x (h1x hξ))) (d_u1 0)
    have t14 := d_prod _ _ (d_base (h1x (h1x hτ))) (d_u1 1)
    have t15 := d_base (h1x (h1x hφ))
    have s2 := d_add t1 t2
    have s3 := d_add s2 t3
    have s4 := d_add s3 t4
    have s5 := d_add s4 t5
    have s6 := d_add s5 t6
    have s7 := d_add s6 t7
    have s8 := d_sub s7 t8
    have s9 := d_sub s8 t9
    have s10 := d_add s9 t10
    have s11 := d_add s10 t11
    have s12 := d_sub s11 t12
    have s13 := d_add s12 t13
    have s14 := d_add s13 t14
    rw [h_sub _ _ s14 t15, h_add _ _ s13 t14, h_add _ _ s12 t13, h_sub _ _ s11 t12,
      h_add _ _ s10 t11, h_add _ _ s9 t10, h_sub _ _ s8 t9, h_sub _ _ s7 t8,
      h_add _ _ s6 t7, h_add _ _ s5 t6, h_add _ _ s4 t5, h_add _ _ s3 t4,
      h_add _ _ s2 t3, h_add _ _ t1 t2]
    rw [h_mul (d_base (h1u (h1u hξ))) (d_pow 3 _ (d_u1 0)), h_pow3 (d_u1 0),
      h_mul (d_prod _ _ (d_base (h1u (h1u hτ))) (d_pow 2 _ (d_u1 0))) (d_u1 1),
      h_mul (d_base (h1u (h1u hτ))) (d_pow 2 _ (d_u1 0)), h_pow2 (d_u1 0),
      h_mul (d_prod _ _ (d_const 3 _ (d_base (h1u hξ))) (d_u1 0)) (d_u2 0 0),
      h_mul (d_const 3 _ (d_base (h1u hξ))) (d_u1 0),
      h_mul (d_prod _ _ (d_const 2 _ (d_base (h1u hτ))) (d_u1 0)) (d_u2 0 1),
      h_mul (d_const 2 _ (d_base (h1u hτ))) (d_u1 0),
      h_mul (d_prod _ _ (d_base (h1u hτ)) (d_u1 1)) (d_u2 0 0),
      h_mul (d_base (h1u hτ)) (d_u1 1),
      h_mul (d_const 2 _ (d_base (h1x (h1u hξ)))) (d_pow 2 _ (d_u1 0)),
      h_mul (d_prod _ _ (d_const 2 _ (d_base (h1x (h1u hτ)))) (d_u1 0)) (d_u1 1),
      h_mul (d_const 2 _ (d_base (h1x (h1u hτ)))) (d_u1 0),
      h_mul (d_base (h1u (h1u hφ))) (d_pow 2 _ (d_u1 0)),
      h_mul (d_base (h1u hφ)) (d_u2 0 0),
      h_mul (d_const 2 _ (d_base (h1x hξ))) (d_u2 0 0),
      h_mul (d_const 2 _ (d_base (h1x hτ))) (d_u2 0 1),
      h_mul (d_const 2 _ (d_base (h1x (h1u hφ)))) (d_u1 0),
      h_mul (d_base (h1x (h1x hξ))) (d_u1 0),
      h_mul (d_base (h1x (h1x hτ))) (d_u1 1)]
    rw [h_smul3 (d_base (h1u hξ)), h_smul3 (d_base (h1u hτ)),
      h_smul3 (d_base (h1x (h1u hξ))), h_smul3 (d_base (h1x (h1u hτ))),
      h_smul3 (d_base (h1x hξ)), h_smul3 (d_base (h1x hτ)),
      h_smul3 (d_base (h1x (h1u hφ))),
      totalDeriv3_zero_base (h1u (h1u hξ)), totalDeriv3_zero_base (h1x (h1u hτ)),
      totalDeriv3_zero_base (h1x (h1u hφ)), totalDeriv3_zero_base (h1x (h1x hξ)),
      totalDeriv3_zero_base (h1u (h1u hτ)), totalDeriv3_zero_base (h1x (h1u hξ)),
      totalDeriv3_zero_base (h1u (h1u hφ)), totalDeriv3_zero_base (h1x (h1x hτ)),
      totalDeriv3_zero_base (h1x (h1x hφ)),
      totalDeriv3_zero_base (h1u hξ), totalDeriv3_zero_base (h1u hτ),
      totalDeriv3_zero_base (h1u hφ), totalDeriv3_zero_base (h1x hξ),
      totalDeriv3_zero_base (h1x hτ),
      h_pow2 (d_u1 0), totalDeriv3_zero_u1 0, totalDeriv3_zero_u1 1,
      totalDeriv3_zero_u2 0 0, totalDeriv3_zero_u2 0 1]
    ring
  rw [hd_terms]
  have hfn_comm : ∀ {f : BasePt → ℝ}, ContDiff ℝ ∞ f →
      partialU (partialX f) = partialX (partialU f) := fun hf ↦
    funext fun q ↦ (partialX_partialU_comm ((hf.of_le (by simp)).contDiffAt (x := q))).symm
  have c_xu : partialU (partialX (xiOf V)) p = partialX (partialU (xiOf V)) p :=
    congrFun (hfn_comm hξ) p
  have c_tu : partialU (partialX (tauOf V)) p = partialX (partialU (tauOf V)) p :=
    congrFun (hfn_comm hτ) p
  have c_xxu : partialU (partialX (partialX (xiOf V))) p =
      partialX (partialX (partialU (xiOf V))) p := by
    rw [congrFun (hfn_comm (h1x hξ)) p, hfn_comm hξ]
  have c_txxu : partialU (partialX (partialX (tauOf V))) p =
      partialX (partialX (partialU (tauOf V))) p := by
    rw [congrFun (hfn_comm (h1x hτ)) p, hfn_comm hτ]
  have c_pxxu : partialU (partialX (partialX (phiOf V))) p =
      partialX (partialX (partialU (phiOf V))) p := by
    rw [congrFun (hfn_comm (h1x hφ)) p, hfn_comm hφ]
  have c_xuu : partialU (partialX (partialU (xiOf V))) p =
      partialX (partialU (partialU (xiOf V))) p :=
    congrFun (hfn_comm (h1u hξ)) p
  have c_txuu : partialU (partialX (partialU (tauOf V))) p =
      partialX (partialU (partialU (tauOf V))) p :=
    congrFun (hfn_comm (h1u hτ)) p
  have c_pxuu : partialU (partialX (partialU (phiOf V))) p =
      partialX (partialU (partialU (phiOf V))) p :=
    congrFun (hfn_comm (h1u hφ)) p
  simp only [prolongPhiXXX]
  rw [c_xu, c_tu, c_xxu, c_txxu, c_pxxu, c_xuu, c_txuu, c_pxuu]
  change _ - (u₃ 0 0 0 * (partialX (xiOf V) p + u₁ 0 * partialU (xiOf V) p) +
      u₃ 1 0 0 * (partialX (tauOf V) p + u₁ 0 * partialU (tauOf V) p)) = _
  rw [← hu3_100]
  ring

end ProlongationCoords

/-! ### 4. Infinitesimal Lie symmetry predicate, submodule, and 10-jet initial data -/

/-- Infinitesimal Lie symmetry predicate for a point vector field
`V : Manifold.ScalarPdeVectorField 2` on an open set `Ω ⊆ BasePt` for the third-order system `(S)`
(`LieSymm.tex` lines 191–195, 239–256): `V` is smooth (`C^∞`) and its third prolongation
`Pr^{(3)} V` annihilates both defining equations `H₁ = u₂ - F` and `H₂ = u₁₁₁ - G` along the
prolonged system locus `(S)^{(2)}` over `Ω`. -/
@[expose] def IsInfinitesimalSymmetryOn {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)
    (V : Manifold.ScalarPdeVectorField 2) : Prop :=
  V.IsSmooth ∧
    ∀ p ∈ Ω, ∀ u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ,
      V.prolong3Action S.firstEqJet (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂) = 0 ∧
      V.prolong3Action S.secondEqJet (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂) = 0

lemma isInfinitesimalSymmetryOn_iff {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)
    (V : Manifold.ScalarPdeVectorField 2) :
    IsInfinitesimalSymmetryOn S V ↔
      V.IsSmooth ∧
        ∀ p ∈ Ω, ∀ u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ : ℝ,
          V.prolong3Action S.firstEqJet (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂) = 0 ∧
          V.prolong3Action S.secondEqJet (S.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂) = 0 :=
  Iff.rfl

lemma isInfinitesimalSymmetryOn_zero {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω) :
    IsInfinitesimalSymmetryOn S 0 :=
  ⟨Manifold.ScalarPdeVectorField.isSmooth_zero, fun _ _ _ _ _ _ _ ↦ ⟨by simp, by simp⟩⟩

lemma IsInfinitesimalSymmetryOn.add {Ω : Set BasePt} {S : ThirdOrderCRSystem Ω}
    {V W : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) (hW : IsInfinitesimalSymmetryOn S W) :
    IsInfinitesimalSymmetryOn S (V + W) := by
  refine ⟨hV.1.add hW.1, fun p hp u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ ↦ ?_⟩
  obtain ⟨hV1, hV2⟩ := hV.2 p hp u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂
  obtain ⟨hW1, hW2⟩ := hW.2 p hp u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂
  rw [hV.1.prolong3Action_add_left hW.1, hV.1.prolong3Action_add_left hW.1, hV1, hW1, hV2, hW2]
  exact ⟨add_zero 0, add_zero 0⟩

lemma IsInfinitesimalSymmetryOn.smul {Ω : Set BasePt} {S : ThirdOrderCRSystem Ω}
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V) (c : ℝ) :
    IsInfinitesimalSymmetryOn S (c • V) := by
  refine ⟨hV.1.smul c, fun p hp u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ ↦ ?_⟩
  obtain ⟨hV1, hV2⟩ := hV.2 p hp u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂
  simp [hV1, hV2]

/-- The `ℝ`-vector subspace of infinitesimal Lie symmetries of `(S)` on `Ω`. -/
@[expose] def symmetrySubmodule {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω) :
    Submodule ℝ (Manifold.ScalarPdeVectorField 2) where
  carrier := {V | IsInfinitesimalSymmetryOn S V}
  zero_mem' := isInfinitesimalSymmetryOn_zero S
  add_mem' hV hW := hV.add hW
  smul_mem' c _ hV := hV.smul c

@[simp] lemma mem_symmetrySubmodule_iff {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)
    (V : Manifold.ScalarPdeVectorField 2) :
    V ∈ symmetrySubmodule S ↔ IsInfinitesimalSymmetryOn S V := Iff.rfl

/-- The ten initial Taylor coefficients
`C(x,y,u) = (ξ, τ, φ, ξ_x, τ_x, φ_x, φ_u, ξ_{xx}, τ_{xx}, φ_{xx}) ∈ ℝ¹⁰`
of a point vector field `V` at `p = (x, y, u)` (``, `LieSymm.tex` lines 197–202). -/
@[expose] noncomputable def initialTaylorCoeffs (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    Fin 10 → ℝ
  | ⟨0, _⟩ => xiOf V p
  | ⟨1, _⟩ => tauOf V p
  | ⟨2, _⟩ => phiOf V p
  | ⟨3, _⟩ => partialX (xiOf V) p
  | ⟨4, _⟩ => partialX (tauOf V) p
  | ⟨5, _⟩ => partialX (phiOf V) p
  | ⟨6, _⟩ => partialU (phiOf V) p
  | ⟨7, _⟩ => partialX (partialX (xiOf V)) p
  | ⟨8, _⟩ => partialX (partialX (tauOf V)) p
  | ⟨9, _⟩ => partialX (partialX (phiOf V)) p

@[simp] lemma initialTaylorCoeffs_0 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 0 = xiOf V p := rfl
@[simp] lemma initialTaylorCoeffs_1 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 1 = tauOf V p := rfl
@[simp] lemma initialTaylorCoeffs_2 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 2 = phiOf V p := rfl
@[simp] lemma initialTaylorCoeffs_3 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 3 = partialX (xiOf V) p := rfl
@[simp] lemma initialTaylorCoeffs_4 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 4 = partialX (tauOf V) p := rfl
@[simp] lemma initialTaylorCoeffs_5 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 5 = partialX (phiOf V) p := rfl
@[simp] lemma initialTaylorCoeffs_6 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 6 = partialU (phiOf V) p := rfl
@[simp] lemma initialTaylorCoeffs_7 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 7 = partialX (partialX (xiOf V)) p := rfl
@[simp] lemma initialTaylorCoeffs_8 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 8 = partialX (partialX (tauOf V)) p := rfl
@[simp] lemma initialTaylorCoeffs_9 (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    initialTaylorCoeffs V p 9 = partialX (partialX (phiOf V)) p := rfl

/-- `ℝ`-linear evaluation map `V ↦ C(x, y, u) ∈ ℝ¹⁰` on the symmetry subspace `symmetrySubmodule S`.
-/
@[expose] noncomputable def initialTaylorCoeffsLinear {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)
    (p : BasePt) : symmetrySubmodule S →ₗ[ℝ] (Fin 10 → ℝ) where
  toFun V := initialTaylorCoeffs V.1 p
  map_add' V W := by
    have hV := V.2.1
    have hW := W.2.1
    have hx_add : ∀ {f g : BasePt → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        partialX (fun q ↦ f q + g q) = fun q ↦ partialX f q + partialX g q := fun hf hg ↦
      funext fun q ↦ partialX_add (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)
    have hu_add : ∀ {f g : BasePt → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        partialU (fun q ↦ f q + g q) = fun q ↦ partialU f q + partialU g q := fun hf hg ↦
      funext fun q ↦ partialU_add (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)
    have h1x : ∀ {f : BasePt → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (partialX f) := fun hf ↦
      contDiffOn_univ.mp (contDiffOn_partialX isOpen_univ (contDiffOn_univ.mpr hf))
    have hxi_sum : xiOf (V.1 + W.1) = fun q ↦ xiOf V.1 q + xiOf W.1 q :=
      funext fun q ↦ xiOf_add V.1 W.1 q
    have htau_sum : tauOf (V.1 + W.1) = fun q ↦ tauOf V.1 q + tauOf W.1 q :=
      funext fun q ↦ tauOf_add V.1 W.1 q
    have hphi_sum : phiOf (V.1 + W.1) = fun q ↦ phiOf V.1 q + phiOf W.1 q :=
      funext fun q ↦ phiOf_add V.1 W.1 q
    ext i
    fin_cases i
    · simp [initialTaylorCoeffs]
    · simp [initialTaylorCoeffs]
    · simp [initialTaylorCoeffs]
    · simp only [initialTaylorCoeffs, Submodule.coe_add, hxi_sum, Pi.add_apply]
      exact congrFun (hx_add (isSmooth_contDiff_xiOf hV) (isSmooth_contDiff_xiOf hW)) p
    · simp only [initialTaylorCoeffs, Submodule.coe_add, htau_sum, Pi.add_apply]
      exact congrFun (hx_add (isSmooth_contDiff_tauOf hV) (isSmooth_contDiff_tauOf hW)) p
    · simp only [initialTaylorCoeffs, Submodule.coe_add, hphi_sum, Pi.add_apply]
      exact congrFun (hx_add (isSmooth_contDiff_phiOf hV) (isSmooth_contDiff_phiOf hW)) p
    · simp only [initialTaylorCoeffs, Submodule.coe_add, hphi_sum, Pi.add_apply]
      exact congrFun (hu_add (isSmooth_contDiff_phiOf hV) (isSmooth_contDiff_phiOf hW)) p
    · simp only [initialTaylorCoeffs, Submodule.coe_add, hxi_sum, Pi.add_apply]
      rw [hx_add (isSmooth_contDiff_xiOf hV) (isSmooth_contDiff_xiOf hW)]
      exact congrFun
        (hx_add (h1x (isSmooth_contDiff_xiOf hV)) (h1x (isSmooth_contDiff_xiOf hW))) p
    · simp only [initialTaylorCoeffs, Submodule.coe_add, htau_sum, Pi.add_apply]
      rw [hx_add (isSmooth_contDiff_tauOf hV) (isSmooth_contDiff_tauOf hW)]
      exact congrFun
        (hx_add (h1x (isSmooth_contDiff_tauOf hV)) (h1x (isSmooth_contDiff_tauOf hW))) p
    · simp only [initialTaylorCoeffs, Submodule.coe_add, hphi_sum, Pi.add_apply]
      rw [hx_add (isSmooth_contDiff_phiOf hV) (isSmooth_contDiff_phiOf hW)]
      exact congrFun
        (hx_add (h1x (isSmooth_contDiff_phiOf hV)) (h1x (isSmooth_contDiff_phiOf hW))) p
  map_smul' c V := by
    have hx_smul : ∀ (f : BasePt → ℝ), partialX (fun q ↦ c * f q) = fun q ↦ c * partialX f q :=
      fun f ↦ funext fun q ↦ partialX_smul c f q
    have hxi_sc : xiOf (c • V.1) = fun q ↦ c * xiOf V.1 q :=
      funext fun q ↦ xiOf_smul c V.1 q
    have htau_sc : tauOf (c • V.1) = fun q ↦ c * tauOf V.1 q :=
      funext fun q ↦ tauOf_smul c V.1 q
    have hphi_sc : phiOf (c • V.1) = fun q ↦ c * phiOf V.1 q :=
      funext fun q ↦ phiOf_smul c V.1 q
    ext i
    fin_cases i <;>
      simp [initialTaylorCoeffs, hxi_sc, htau_sc, hphi_sc, hx_smul]

lemma initialTaylorCoeffsLinear_apply {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)
    (p : BasePt) (V : symmetrySubmodule S) :
    initialTaylorCoeffsLinear S p V = initialTaylorCoeffs V.1 p := rfl

end Papers.arxiv_2104_11989
