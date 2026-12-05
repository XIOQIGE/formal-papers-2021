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

public import Papers.arxiv_2104_11989.ThirdOrderXPartials

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Remaining Third-Order Partial Derivatives and Closed 10-Component Pfaffian System

Formalizes equations `(237)`–`(239)`, `(244)`–`(252)`, and `(257)`–`(270)` of Reza Dastranj,
*"Lie symmetries of a third order PDE system"*, `arXiv:2104.11989` (2021), completing the 10×10
`C^∞(Ω)` transition matrices `derivU` and `derivY` and packaging the closed 10-component
Pfaffian PDE system on open `Ω`:
`fderiv ℝ (initialTaylorCoeffs V) p = pfaffianFDeriv p (initialTaylorCoeffs V p)`.

## Main declarations

- `ThirdOrderCRSystem.wTauXXU`, `wXiXXU`, `derivU`, `partialU_initialTaylorCoeffs_eq`,
  `partialU_evalCoeff_stepWeight`: `u`-transition matrix `∂_u C`.
- `ThirdOrderCRSystem.wPhiXXY`, `wTauXXY`, `wXiXXY`, `derivY`, `partialY_initialTaylorCoeffs_eq`,
  `partialY_evalCoeff_stepWeight`: `y`-transition matrix `∂_y C`.
- `ThirdOrderCRSystem.wPhiXYY`–`wXiYUU`: `C^∞(Ω)` linear weights and evaluation theorems for
  all remaining third-order partial derivatives `(238)`–`(239)`, `(245)`–`(246)`,
  `(248)`–`(252)`, `(258)`, `(260)`–`(270)` (noting duplicate `` at L456 corresponds
  to `wXiUUU` / `partialUUU_xi_eq_evalCoeff`).
- `ThirdOrderCRSystem.pfaffianX`, `pfaffianY`, `pfaffianU`, `pfaffianFDeriv`,
  `contDiffOn_pfaffianFDeriv`, `fderiv_initialTaylorCoeffs_eq_pfaffian`: closed Fréchet
  Pfaffian PDE system on open `Ω`.

## Source correspondence

- `LieSymm.tex`:
  - Remaining 3rd-order partial derivatives (``–``,
    ``–``, ``–``, L399–549): `wTauXXU`–`wXiYUU` and
    corresponding `partial*_eq_evalCoeff` theorems.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2104_11989

namespace ThirdOrderCRSystem

variable {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)

/-! ### 1. Transition matrices `derivU` and `derivY` and mixed third-order partials -/

/-- Smooth linear weight for `τ_xxu` (`eq244`). -/
noncomputable def wTauXXU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wTauXU

lemma contDiffOn_wTauXXU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXXU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wTauXU hΩ)

theorem partialXXU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialU (tauOf V))) p = evalCoeff S.wTauXXU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauXU hΩ)
    (fun _ hq ↦ S.partialXU_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_xxu` (`eq247`). -/
noncomputable def wXiXXU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wXiXU

lemma contDiffOn_wXiXXU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXXU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wXiXU hΩ)

theorem partialXXU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialU (xiOf V))) p = evalCoeff S.wXiXXU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiXU hΩ)
    (fun _ hq ↦ S.partialXU_xi_eq_evalCoeff hΩ hV hq) hp

/-- Complete 10×10 `C^∞(Ω)` Pfaffian transition rows `∂_u C(p) = S.derivU · p ⬝ C(p)`. -/
noncomputable def derivU : Fin 10 → BasePt → Fin 10 → ℝ
  | ⟨7, _⟩ => S.wXiXXU
  | ⟨8, _⟩ => S.wTauXXU
  | ⟨9, _⟩ => S.wPhiXXU
  | i => S.first7DerivU i

lemma contDiffOn_derivU (hΩ : IsOpen Ω) (i : Fin 10) : ContDiffOn ℝ ∞ (S.derivU i) Ω := by
  fin_cases i
  · exact S.contDiffOn_first7DerivU hΩ 0
  · exact S.contDiffOn_first7DerivU hΩ 1
  · exact S.contDiffOn_first7DerivU hΩ 2
  · exact S.contDiffOn_first7DerivU hΩ 3
  · exact S.contDiffOn_first7DerivU hΩ 4
  · exact S.contDiffOn_first7DerivU hΩ 5
  · exact S.contDiffOn_first7DerivU hΩ 6
  · exact S.contDiffOn_wXiXXU hΩ
  · exact S.contDiffOn_wTauXXU hΩ
  · exact S.contDiffOn_wPhiXXU hΩ

theorem partialU_initialTaylorCoeffs_eq (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (i : Fin 10) :
    partialU (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (S.derivU i) V p := by
  fin_cases i
  · exact S.partialU_first7_eq_evalCoeff hΩ hV hp 0 (by decide)
  · exact S.partialU_first7_eq_evalCoeff hΩ hV hp 1 (by decide)
  · exact S.partialU_first7_eq_evalCoeff hΩ hV hp 2 (by decide)
  · exact S.partialU_first7_eq_evalCoeff hΩ hV hp 3 (by decide)
  · exact S.partialU_first7_eq_evalCoeff hΩ hV hp 4 (by decide)
  · exact S.partialU_first7_eq_evalCoeff hΩ hV hp 5 (by decide)
  · exact S.partialU_first7_eq_evalCoeff hΩ hV hp 6 (by decide)
  · change partialU (partialX (partialX (xiOf V))) p = evalCoeff S.wXiXXU V p
    rw [partialU_partialXX_eq (isSmooth_contDiff_xiOf hV.1) p]
    exact S.partialXXU_xi_eq_evalCoeff hΩ hV hp
  · change partialU (partialX (partialX (tauOf V))) p = evalCoeff S.wTauXXU V p
    rw [partialU_partialXX_eq (isSmooth_contDiff_tauOf hV.1) p]
    exact S.partialXXU_tau_eq_evalCoeff hΩ hV hp
  · change partialU (partialX (partialX (phiOf V))) p = evalCoeff S.wPhiXXU V p
    rw [partialU_partialXX_eq (isSmooth_contDiff_phiOf hV.1) p]
    exact S.partialXXU_phi_eq_evalCoeff hΩ hV hp

lemma partialU_evalCoeff_stepWeight (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ}
    (hw : ContDiffOn ℝ ∞ w Ω) (hf : ∀ q ∈ Ω, f q = evalCoeff w V q)
    {p : BasePt} (hp : p ∈ Ω) :
    partialU f p = evalCoeff (stepWeight partialU S.derivU w) V p :=
  evalCoeff_stepWeight_all (partialU_evalCoeff_of_eqOn hΩ hV.1 hw hf hp)
    (S.partialU_initialTaylorCoeffs_eq hΩ hV hp)

/-- Smooth linear weight for `φ_xxy` (`eq237`). -/
noncomputable def wPhiXXY : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wPhiXY

lemma contDiffOn_wPhiXXY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXXY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wPhiXY hΩ)

theorem partialXXY_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialY (phiOf V))) p = evalCoeff S.wPhiXXY V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiXY hΩ)
    (fun _ hq ↦ S.partialXY_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_xxy` (`eq257`). -/
noncomputable def wTauXXY : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wTauXY

lemma contDiffOn_wTauXXY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXXY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wTauXY hΩ)

theorem partialXXY_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialY (tauOf V))) p = evalCoeff S.wTauXXY V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauXY hΩ)
    (fun _ hq ↦ S.partialXY_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_xxy` (`eq259`). -/
noncomputable def wXiXXY : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wXiXY

lemma contDiffOn_wXiXXY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXXY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wXiXY hΩ)

theorem partialXXY_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialX (partialY (xiOf V))) p = evalCoeff S.wXiXXY V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiXY hΩ)
    (fun _ hq ↦ S.partialXY_xi_eq_evalCoeff hΩ hV hq) hp

/-- Complete 10×10 `C^∞(Ω)` Pfaffian transition rows `∂_y C(p) = S.derivY · p ⬝ C(p)`. -/
noncomputable def derivY : Fin 10 → BasePt → Fin 10 → ℝ
  | ⟨7, _⟩ => S.wXiXXY
  | ⟨8, _⟩ => S.wTauXXY
  | ⟨9, _⟩ => S.wPhiXXY
  | i => S.first7DerivY i

lemma contDiffOn_derivY (hΩ : IsOpen Ω) (i : Fin 10) : ContDiffOn ℝ ∞ (S.derivY i) Ω := by
  fin_cases i
  · exact S.contDiffOn_first7DerivY hΩ 0
  · exact S.contDiffOn_first7DerivY hΩ 1
  · exact S.contDiffOn_first7DerivY hΩ 2
  · exact S.contDiffOn_first7DerivY hΩ 3
  · exact S.contDiffOn_first7DerivY hΩ 4
  · exact S.contDiffOn_first7DerivY hΩ 5
  · exact S.contDiffOn_first7DerivY hΩ 6
  · exact S.contDiffOn_wXiXXY hΩ
  · exact S.contDiffOn_wTauXXY hΩ
  · exact S.contDiffOn_wPhiXXY hΩ

theorem partialY_initialTaylorCoeffs_eq (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) (i : Fin 10) :
    partialY (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (S.derivY i) V p := by
  fin_cases i
  · exact S.partialY_first7_eq_evalCoeff hΩ hV hp 0 (by decide)
  · exact S.partialY_first7_eq_evalCoeff hΩ hV hp 1 (by decide)
  · exact S.partialY_first7_eq_evalCoeff hΩ hV hp 2 (by decide)
  · exact S.partialY_first7_eq_evalCoeff hΩ hV hp 3 (by decide)
  · exact S.partialY_first7_eq_evalCoeff hΩ hV hp 4 (by decide)
  · exact S.partialY_first7_eq_evalCoeff hΩ hV hp 5 (by decide)
  · exact S.partialY_first7_eq_evalCoeff hΩ hV hp 6 (by decide)
  · change partialY (partialX (partialX (xiOf V))) p = evalCoeff S.wXiXXY V p
    rw [partialY_partialXX_eq (isSmooth_contDiff_xiOf hV.1) p]
    exact S.partialXXY_xi_eq_evalCoeff hΩ hV hp
  · change partialY (partialX (partialX (tauOf V))) p = evalCoeff S.wTauXXY V p
    rw [partialY_partialXX_eq (isSmooth_contDiff_tauOf hV.1) p]
    exact S.partialXXY_tau_eq_evalCoeff hΩ hV hp
  · change partialY (partialX (partialX (phiOf V))) p = evalCoeff S.wPhiXXY V p
    rw [partialY_partialXX_eq (isSmooth_contDiff_phiOf hV.1) p]
    exact S.partialXXY_phi_eq_evalCoeff hΩ hV hp

lemma partialY_evalCoeff_stepWeight (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ}
    (hw : ContDiffOn ℝ ∞ w Ω) (hf : ∀ q ∈ Ω, f q = evalCoeff w V q)
    {p : BasePt} (hp : p ∈ Ω) :
    partialY f p = evalCoeff (stepWeight partialY S.derivY w) V p :=
  evalCoeff_stepWeight_all (partialY_evalCoeff_of_eqOn hΩ hV.1 hw hf hp)
    (S.partialY_initialTaylorCoeffs_eq hΩ hV hp)

/-! ### 2. Remaining 21 third-order partials `(238)`–`(270)` -/

/-- Smooth linear weight for `φ_xyy` (`eq238`). -/
noncomputable def wPhiXYY : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wPhiYY

lemma contDiffOn_wPhiXYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wPhiYY hΩ)

theorem partialXYY_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (partialY (phiOf V))) p = evalCoeff S.wPhiXYY V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiYY hΩ)
    (fun _ hq ↦ S.partialYY_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_yyy` (`eq239`). -/
noncomputable def wPhiYYY : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wPhiYY

lemma contDiffOn_wPhiYYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiYYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wPhiYY hΩ)

theorem partialYYY_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (partialY (phiOf V))) p = evalCoeff S.wPhiYYY V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiYY hΩ)
    (fun _ hq ↦ S.partialYY_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_xuu` (`eq245`). -/
noncomputable def wTauXUU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wTauUU

lemma contDiffOn_wTauXUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wTauUU hΩ)

theorem partialXUU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (partialU (tauOf V))) p = evalCoeff S.wTauXUU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauUU hΩ)
    (fun _ hq ↦ S.partialUU_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_uuu` (`eq246`). -/
noncomputable def wTauUUU : BasePt → Fin 10 → ℝ := stepWeight partialU S.derivU S.wTauUU

lemma contDiffOn_wTauUUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauUUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_derivU hΩ)
    (S.contDiffOn_wTauUU hΩ)

theorem partialUUU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (partialU (tauOf V))) p = evalCoeff S.wTauUUU V p :=
  S.partialU_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauUU hΩ)
    (fun _ hq ↦ S.partialUU_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_xuu` (`eq248`). -/
noncomputable def wPhiXUU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wPhiUU

lemma contDiffOn_wPhiXUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wPhiUU hΩ)

theorem partialXUU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (partialU (phiOf V))) p = evalCoeff S.wPhiXUU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiUU hΩ)
    (fun _ hq ↦ S.partialUU_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_yuu` (`eq249`). -/
noncomputable def wPhiYUU : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wPhiUU

lemma contDiffOn_wPhiYUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiYUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wPhiUU hΩ)

theorem partialYUU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (partialU (phiOf V))) p = evalCoeff S.wPhiYUU V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiUU hΩ)
    (fun _ hq ↦ S.partialUU_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_xuu` (`eq250`). -/
noncomputable def wXiXUU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wXiUU

lemma contDiffOn_wXiXUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wXiUU hΩ)

theorem partialXUU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (partialU (xiOf V))) p = evalCoeff S.wXiXUU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiUU hΩ)
    (fun _ hq ↦ S.partialUU_xi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_uuu` (`eq251`, second `` in `LieSymm.tex` L456). -/
noncomputable def wXiUUU : BasePt → Fin 10 → ℝ := stepWeight partialU S.derivU S.wXiUU

lemma contDiffOn_wXiUUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiUUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_derivU hΩ)
    (S.contDiffOn_wXiUU hΩ)

theorem partialUUU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (partialU (xiOf V))) p = evalCoeff S.wXiUUU V p :=
  S.partialU_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiUU hΩ)
    (fun _ hq ↦ S.partialUU_xi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_uuu` (`eq252`). -/
noncomputable def wPhiUUU : BasePt → Fin 10 → ℝ := stepWeight partialU S.derivU S.wPhiUU

lemma contDiffOn_wPhiUUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiUUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_derivU hΩ)
    (S.contDiffOn_wPhiUU hΩ)

theorem partialUUU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (partialU (phiOf V))) p = evalCoeff S.wPhiUUU V p :=
  S.partialU_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiUU hΩ)
    (fun _ hq ↦ S.partialUU_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_xyu` (`eq258`). -/
noncomputable def wPhiXYU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wPhiYU

lemma contDiffOn_wPhiXYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wPhiYU hΩ)

theorem partialXYU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (partialU (phiOf V))) p = evalCoeff S.wPhiXYU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiYU hΩ)
    (fun _ hq ↦ S.partialYU_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_xyy` (`eq260`). -/
noncomputable def wTauXYY : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wTauYY

lemma contDiffOn_wTauXYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wTauYY hΩ)

theorem partialXYY_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (partialY (tauOf V))) p = evalCoeff S.wTauXYY V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauYY hΩ)
    (fun _ hq ↦ S.partialYY_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_xyu` (`eq261`). -/
noncomputable def wTauXYU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wTauYU

lemma contDiffOn_wTauXYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wTauYU hΩ)

theorem partialXYU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (partialU (tauOf V))) p = evalCoeff S.wTauXYU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauYU hΩ)
    (fun _ hq ↦ S.partialYU_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_yyu` (`eq262`). -/
noncomputable def wPhiYYU : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wPhiYU

lemma contDiffOn_wPhiYYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiYYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wPhiYU hΩ)

theorem partialYYU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (partialU (phiOf V))) p = evalCoeff S.wPhiYYU V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wPhiYU hΩ)
    (fun _ hq ↦ S.partialYU_phi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_xyy` (`eq263`). -/
noncomputable def wXiXYY : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wXiYY

lemma contDiffOn_wXiXYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wXiYY hΩ)

theorem partialXYY_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (partialY (xiOf V))) p = evalCoeff S.wXiXYY V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiYY hΩ)
    (fun _ hq ↦ S.partialYY_xi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_yyy` (`eq264`). -/
noncomputable def wTauYYY : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wTauYY

lemma contDiffOn_wTauYYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauYYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wTauYY hΩ)

theorem partialYYY_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (partialY (tauOf V))) p = evalCoeff S.wTauYYY V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauYY hΩ)
    (fun _ hq ↦ S.partialYY_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_xyu` (`eq265`). -/
noncomputable def wXiXYU : BasePt → Fin 10 → ℝ := stepWeight partialX S.derivX S.wXiYU

lemma contDiffOn_wXiXYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_derivX hΩ)
    (S.contDiffOn_wXiYU hΩ)

theorem partialXYU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (partialU (xiOf V))) p = evalCoeff S.wXiXYU V p :=
  S.partialX_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiYU hΩ)
    (fun _ hq ↦ S.partialYU_xi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_yyu` (`eq266`). -/
noncomputable def wTauYYU : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wTauYU

lemma contDiffOn_wTauYYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauYYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wTauYU hΩ)

theorem partialYYU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (partialU (tauOf V))) p = evalCoeff S.wTauYYU V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauYU hΩ)
    (fun _ hq ↦ S.partialYU_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_yuu` (`eq267`). -/
noncomputable def wTauYUU : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wTauUU

lemma contDiffOn_wTauYUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauYUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wTauUU hΩ)

theorem partialYUU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (partialU (tauOf V))) p = evalCoeff S.wTauYUU V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wTauUU hΩ)
    (fun _ hq ↦ S.partialUU_tau_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_yyy` (`eq268`). -/
noncomputable def wXiYYY : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wXiYY

lemma contDiffOn_wXiYYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiYYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wXiYY hΩ)

theorem partialYYY_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (partialY (xiOf V))) p = evalCoeff S.wXiYYY V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiYY hΩ)
    (fun _ hq ↦ S.partialYY_xi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_yyu` (`eq269`). -/
noncomputable def wXiYYU : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wXiYU

lemma contDiffOn_wXiYYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiYYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wXiYU hΩ)

theorem partialYYU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (partialU (xiOf V))) p = evalCoeff S.wXiYYU V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiYU hΩ)
    (fun _ hq ↦ S.partialYU_xi_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_yuu` (`eq270`). -/
noncomputable def wXiYUU : BasePt → Fin 10 → ℝ := stepWeight partialY S.derivY S.wXiUU

lemma contDiffOn_wXiYUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiYUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_derivY hΩ)
    (S.contDiffOn_wXiUU hΩ)

theorem partialYUU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (partialU (xiOf V))) p = evalCoeff S.wXiYUU V p :=
  S.partialY_evalCoeff_stepWeight hΩ hV (S.contDiffOn_wXiUU hΩ)
    (fun _ hq ↦ S.partialUU_xi_eq_evalCoeff hΩ hV hq) hp

/-! ### 3. Closed 10-component Pfaffian PDE system for `initialTaylorCoeffs V` -/

private noncomputable def dxProjCLM : BasePt →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)

private noncomputable def dyProjCLM : BasePt →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)

private noncomputable def duProjCLM : BasePt →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ

private lemma dxProjCLM_apply (δ : BasePt) : dxProjCLM δ = δ.1 0 := rfl
private lemma dyProjCLM_apply (δ : BasePt) : dyProjCLM δ = δ.1 1 := rfl
private lemma duProjCLM_apply (δ : BasePt) : duProjCLM δ = δ.2 := rfl

private noncomputable def pfaffianElemOp (i j : Fin 10) (α : BasePt →L[ℝ] ℝ) :
    (Fin 10 → ℝ) →L[ℝ] (BasePt →L[ℝ] (Fin 10 → ℝ)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) j).smulRight
    (α.smulRight (Pi.single i (1 : ℝ)))

private lemma pfaffianElemOp_apply (i j : Fin 10) (α : BasePt →L[ℝ] ℝ) (c : Fin 10 → ℝ)
    (δ : BasePt) (k : Fin 10) :
    pfaffianElemOp i j α c δ k = if k = i then c j * α δ else 0 := by
  simp only [pfaffianElemOp, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  split_ifs with h <;> simp [h]

/-- Pfaffian `x`-derivative operator `c ↦ (S.derivX · p ⬝ c)` on `ℝ¹⁰`. -/
noncomputable def pfaffianX (p : BasePt) : (Fin 10 → ℝ) →L[ℝ] (Fin 10 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 10, S.derivX i p j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) j

/-- Pfaffian `y`-derivative operator `c ↦ (S.derivY · p ⬝ c)` on `ℝ¹⁰`. -/
noncomputable def pfaffianY (p : BasePt) : (Fin 10 → ℝ) →L[ℝ] (Fin 10 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 10, S.derivY i p j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) j

/-- Pfaffian `u`-derivative operator `c ↦ (S.derivU · p ⬝ c)` on `ℝ¹⁰`. -/
noncomputable def pfaffianU (p : BasePt) : (Fin 10 → ℝ) →L[ℝ] (Fin 10 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 10, S.derivU i p j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) j

/-- Closed 10-component Pfaffian Fréchet differential operator
`p ↦ c ↦ δ ↦ δ_x pfaffianX p c + δ_y pfaffianY p c + δ_u pfaffianU p c`. -/
noncomputable def pfaffianFDeriv (p : BasePt) :
    (Fin 10 → ℝ) →L[ℝ] (BasePt →L[ℝ] (Fin 10 → ℝ)) :=
  ∑ i : Fin 10, ∑ j : Fin 10,
    (S.derivX i p j • pfaffianElemOp i j dxProjCLM +
      S.derivY i p j • pfaffianElemOp i j dyProjCLM +
      S.derivU i p j • pfaffianElemOp i j duProjCLM)

lemma pfaffianFDeriv_apply (p : BasePt) (c : Fin 10 → ℝ) (δ : BasePt) (k : Fin 10) :
    S.pfaffianFDeriv p c δ k =
      δ.1 0 * (∑ j : Fin 10, S.derivX k p j * c j) +
      δ.1 1 * (∑ j : Fin 10, S.derivY k p j * c j) +
      δ.2 * (∑ j : Fin 10, S.derivU k p j * c j) := by
  simp only [pfaffianFDeriv, FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pfaffianElemOp_apply,
    dxProjCLM_apply, dyProjCLM_apply, duProjCLM_apply]
  have h1 : (∑ i : Fin 10, ∑ j : Fin 10,
      (S.derivX i p j * (if k = i then c j * δ.1 0 else 0) +
        S.derivY i p j * (if k = i then c j * δ.1 1 else 0) +
        S.derivU i p j * (if k = i then c j * δ.2 else 0))) =
      ∑ j : Fin 10, (S.derivX k p j * (c j * δ.1 0) + S.derivY k p j * (c j * δ.1 1) +
        S.derivU k p j * (c j * δ.2)) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    · refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma pfaffianFDeriv_coord_eq (p : BasePt) (c : Fin 10 → ℝ) (δ : BasePt) :
    S.pfaffianFDeriv p c δ =
      δ.1 0 • S.pfaffianX p c + δ.1 1 • S.pfaffianY p c + δ.2 • S.pfaffianU p c := by
  ext k
  rw [S.pfaffianFDeriv_apply]
  simp only [pfaffianX, pfaffianY, pfaffianU, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.pi_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, ContinuousLinearMap.proj_apply]

theorem contDiffOn_pfaffianFDeriv (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ S.pfaffianFDeriv Ω := by
  unfold pfaffianFDeriv
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  have hx : ContDiffOn ℝ ∞ (fun p ↦ S.derivX i p j) Ω :=
    contDiffOn_pi.mp (S.contDiffOn_derivX hΩ i) j
  have hy : ContDiffOn ℝ ∞ (fun p ↦ S.derivY i p j) Ω :=
    contDiffOn_pi.mp (S.contDiffOn_derivY hΩ i) j
  have hu : ContDiffOn ℝ ∞ (fun p ↦ S.derivU i p j) Ω :=
    contDiffOn_pi.mp (S.contDiffOn_derivU hΩ i) j
  exact ((hx.smul contDiffOn_const).add (hy.smul contDiffOn_const)).add
    (hu.smul contDiffOn_const)

/-- Closed 10-component Pfaffian PDE system on open `Ω`: for any infinitesimal symmetry `V`
of `(S)`, `fderiv ℝ (initialTaylorCoeffs V) p = S.pfaffianFDeriv p (initialTaylorCoeffs V p)`
at every point `p ∈ Ω`. -/
theorem fderiv_initialTaylorCoeffs_eq_pfaffian (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    {p : BasePt} (hp : p ∈ Ω) :
    fderiv ℝ (initialTaylorCoeffs V) p = S.pfaffianFDeriv p (initialTaylorCoeffs V p) := by
  refine ContinuousLinearMap.ext fun δ ↦ funext fun k ↦ ?_
  have hd_all : DifferentiableAt ℝ (initialTaylorCoeffs V) p :=
    (contDiff_pi.mpr fun i ↦ contDiff_initialTaylorCoeffs hV.1 i).differentiable (by simp) p
  have hd_k : DifferentiableAt ℝ (fun q ↦ initialTaylorCoeffs V q k) p :=
    (contDiff_initialTaylorCoeffs hV.1 k).differentiable (by simp) p
  have hproj : HasFDerivAt (fun q ↦ initialTaylorCoeffs V q k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) k).comp
        (fderiv ℝ (initialTaylorCoeffs V) p)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) k).hasFDerivAt.comp p
      hd_all.hasFDerivAt
  have hcomp : fderiv ℝ (initialTaylorCoeffs V) p δ k =
      fderiv ℝ (fun q ↦ initialTaylorCoeffs V q k) p δ := by
    rw [hproj.fderiv]; rfl
  rw [hcomp, S.pfaffianFDeriv_apply,
    Manifold.fderiv_eq_indep_dep_sum hd_k δ.1 δ.2, Fin.sum_univ_two]
  have hx := S.partialX_initialTaylorCoeffs_eq hΩ hV hp k
  have hy := S.partialY_initialTaylorCoeffs_eq hΩ hV hp k
  have hu := S.partialU_initialTaylorCoeffs_eq hΩ hV hp k
  simp only [partialX_def, partialY_def, partialU_def] at hx hy hu
  rw [hx, hy, hu, evalCoeff_def, evalCoeff_def, evalCoeff_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

end ThirdOrderCRSystem

end Papers.arxiv_2104_11989
