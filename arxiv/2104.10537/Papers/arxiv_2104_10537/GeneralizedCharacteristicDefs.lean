module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.ForwardCharacteristics
public import Papers.arxiv_2104_10537.MomentumMeasure

import Mathlib.Topology.Order.LeftRight

/-!
# Generalized Characteristic Curves: Definitions and Countability of Exceptional Set

This module defines the extended lower and upper characteristic bracket sets `initLowerSet`,
`initUpperSet`, `bdryLowerSet`, `bdryUpperSet`, their endpoints `initCharLeft`/`initCharRight` and
`bdryCharLeft`/`bdryCharRight`, the Filippov generalized characteristic curves `initCharCurve`
($X(\eta, t)$) and `bdryCharCurve` ($Y(\xi, t)$), and the exceptional set `exceptionalSet` ($S$)
from Lemma `` (`arXiv:2104.10537v1`, Section 3, lines 780--857).

It proves interval bounds, parameter monotonicity (`initCharCurve` in `η`, `bdryCharCurve` in `ξ`),
and unconditional `Countable` of `exceptionalSet` (resolving the missing boundary-regime extension
in `B⁻` and non-antitonicity of `S_b(t)` via rational approximation). Lipschitz regularity, joint
Borel measurability, and the a.e. characteristic ODEs live in downstream modules.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Extended Characteristic Sets, Generalized Curves, and Exceptional Set -/

/-- Extended lower set `A⁻_ext(η, t) = {x > 0 | G(x, t) < F(x, t) ∨ y_*(x, t) < η}`. -/
def initLowerSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) : Set ℝ :=
  {x ∈ Set.Ioi 0 |
    bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∨ yMin ρ₀ u₀ x t < η}

/-- Upper set `A⁺(η, t) = {x > 0 | F(x, t) ≤ G(x, t) ∧ η < y_*(x, t)}`. -/
def initUpperSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) : Set ℝ :=
  {x ∈ Set.Ioi 0 |
    initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t ∧ η < yMin ρ₀ u₀ x t}

/-- Left endpoint `a⁻(η, t) = sup A⁻_ext(η, t)`. -/
noncomputable def initCharLeft (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) : ℝ :=
  sSup (initLowerSet ρ₀ u₀ ρ_b u_b η t)

/-- Right endpoint `a⁺(η, t) = inf A⁺(η, t)`. -/
noncomputable def initCharRight (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) : ℝ :=
  sInf (initUpperSet ρ₀ u₀ ρ_b u_b η t)

/-- Initial generalized characteristic curve `X(η, t)` (`X(η, t) = max 0 η` for `t ≤ 0`). -/
noncomputable def initCharCurve (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) : ℝ :=
  if t ≤ 0 then max 0 η else initCharRight ρ₀ u₀ ρ_b u_b η t

/-- Lower set `B⁺(ξ, t) = {x ≥ 0 | G(x, t) ≤ F(x, t) ∧ ξ < τ_*(x, t)}`. -/
def bdryLowerSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : Set ℝ :=
  {x ∈ Set.Ici 0 |
    bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ ξ < tauMin ρ_b u_b x t}

/-- Extended upper set `B⁻_ext(ξ, t) = {x ≥ 0 | F(x, t) < G(x, t) ∨ τ_*(x, t) < ξ}`. -/
def bdryUpperSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : Set ℝ :=
  {x ∈ Set.Ici 0 |
    initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t ∨ tauMin ρ_b u_b x t < ξ}

/-- Left endpoint `b⁻(ξ, t) = sup B⁺(ξ, t)`. -/
noncomputable def bdryCharLeft (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  sSup (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t)

/-- Right endpoint `b⁺(ξ, t) = inf B⁻_ext(ξ, t)`. -/
noncomputable def bdryCharRight (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  sInf (bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t)

/-- Boundary generalized characteristic curve `Y(ξ, t)` (`0` for `t ≤ ξ`, `b⁻(ξ, t)` for
`t > ξ`). -/
noncomputable def bdryCharCurve (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  if t ≤ ξ then 0 else bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t

/-- Initial exceptional set `S_a(t) ⊆ ℝ × {0}` at time `t > 0`. -/
def initExceptionalSetAt (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = 0 ∧ 0 < p.1 ∧
    initCharLeft ρ₀ u₀ ρ_b u_b p.1 t ≠ initCharRight ρ₀ u₀ ρ_b u_b p.1 t}

/-- Boundary exceptional set `S_b(t) ⊆ {0} × ℝ` at time `t > 0`. -/
def bdryExceptionalSetAt (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∧ 0 < p.2 ∧
    bdryCharLeft ρ₀ u₀ ρ_b u_b p.2 t ≠ bdryCharRight ρ₀ u₀ ρ_b u_b p.2 t}

/-- Total exceptional set `S = ⋃ t > 0, (S_a(t) ∪ S_b(t))`. -/
def exceptionalSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) : Set (ℝ × ℝ) :=
  ⋃ t ∈ Set.Ioi (0 : ℝ),
    initExceptionalSetAt ρ₀ u₀ ρ_b u_b t ∪ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t

theorem initLowerSet_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) :
    initLowerSet ρ₀ u₀ ρ_b u_b η t =
      {x ∈ Set.Ioi 0 |
        bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∨ yMin ρ₀ u₀ x t < η} := by rfl

theorem initUpperSet_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) :
    initUpperSet ρ₀ u₀ ρ_b u_b η t =
      {x ∈ Set.Ioi 0 |
        initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t ∧ η < yMin ρ₀ u₀ x t} := by rfl

theorem initCharLeft_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) :
    initCharLeft ρ₀ u₀ ρ_b u_b η t = sSup (initLowerSet ρ₀ u₀ ρ_b u_b η t) := by rfl

theorem initCharRight_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) :
    initCharRight ρ₀ u₀ ρ_b u_b η t = sInf (initUpperSet ρ₀ u₀ ρ_b u_b η t) := by rfl

theorem initCharCurve_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (η t : ℝ) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t =
      if t ≤ 0 then max 0 η else initCharRight ρ₀ u₀ ρ_b u_b η t := by rfl

theorem bdryLowerSet_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t =
      {x ∈ Set.Ici 0 |
        bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ ξ < tauMin ρ_b u_b x t} := by rfl

theorem bdryUpperSet_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t =
      {x ∈ Set.Ici 0 |
        initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t ∨ tauMin ρ_b u_b x t < ξ} := by rfl

theorem bdryCharLeft_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t = sSup (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t) := by rfl

theorem bdryCharRight_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    bdryCharRight ρ₀ u₀ ρ_b u_b ξ t = sInf (bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t) := by rfl

theorem bdryCharCurve_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t =
      if t ≤ ξ then 0 else bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t := by rfl

@[simp, grind =]
theorem initCharCurve_of_nonpos {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} (η : ℝ) {t : ℝ} (ht : t ≤ 0) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t = max 0 η := by rw [initCharCurve_def, ite_eq_left ht]

theorem initCharCurve_zero {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} (η : ℝ) :
    initCharCurve ρ₀ u₀ ρ_b u_b η 0 = max 0 η :=
  initCharCurve_of_nonpos η le_rfl

theorem initCharCurve_of_pos {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} (η : ℝ) {t : ℝ} (ht : 0 < t) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t = initCharRight ρ₀ u₀ ρ_b u_b η t := by
  rw [initCharCurve_def, ite_eq_right (not_le_of_gt ht)]

@[simp, grind =]
theorem bdryCharCurve_of_le {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} (ξ : ℝ) {t : ℝ} (ht : t ≤ ξ) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t = 0 := by rw [bdryCharCurve_def, ite_eq_left ht]

theorem bdryCharCurve_self (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ : ℝ) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ ξ = 0 :=
  bdryCharCurve_of_le ξ le_rfl

theorem bdryCharCurve_of_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {ξ t : ℝ} (hξt : ξ < t) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t = bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t := by
  rw [bdryCharCurve_def, ite_eq_right (not_le_of_gt hξt)]

@[simp, grind =]
theorem mem_initLowerSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {η t x : ℝ} :
    x ∈ initLowerSet ρ₀ u₀ ρ_b u_b η t ↔ 0 < x ∧
      (bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∨ yMin ρ₀ u₀ x t < η) := Iff.rfl

@[simp, grind =]
theorem mem_initUpperSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {η t x : ℝ} :
    x ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t ↔ 0 < x ∧
      (initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t ∧ η < yMin ρ₀ u₀ x t) := Iff.rfl

@[simp, grind =]
theorem mem_bdryLowerSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {ξ t x : ℝ} :
    x ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t ↔ 0 ≤ x ∧
      (bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ ξ < tauMin ρ_b u_b x t) := Iff.rfl

@[simp, grind =]
theorem mem_bdryUpperSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {ξ t x : ℝ} :
    x ∈ bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t ↔ 0 ≤ x ∧
      (initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t ∨ tauMin ρ_b u_b x t < ξ) := Iff.rfl

@[simp, grind =]
theorem mem_initExceptionalSetAt_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t : ℝ} {p : ℝ × ℝ} :
    p ∈ initExceptionalSetAt ρ₀ u₀ ρ_b u_b t ↔ p.2 = 0 ∧ 0 < p.1 ∧
      initCharLeft ρ₀ u₀ ρ_b u_b p.1 t ≠ initCharRight ρ₀ u₀ ρ_b u_b p.1 t := Iff.rfl

@[simp, grind =]
theorem mem_bdryExceptionalSetAt_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t : ℝ} {p : ℝ × ℝ} :
    p ∈ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t ↔ p.1 = 0 ∧ 0 < p.2 ∧
      bdryCharLeft ρ₀ u₀ ρ_b u_b p.2 t ≠ bdryCharRight ρ₀ u₀ ρ_b u_b p.2 t := Iff.rfl

@[simp, grind =]
theorem mem_exceptionalSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ exceptionalSet ρ₀ u₀ ρ_b u_b ↔ ∃ t > 0,
      p ∈ initExceptionalSetAt ρ₀ u₀ ρ_b u_b t ∨
        p ∈ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t := by
  simp [exceptionalSet]

/-! ### 2. Interval Bounds, Parameter Monotonicity, and Countability -/

section CoreProperties

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

theorem initLowerSet_downward {η t x x' : ℝ} (hx' : 0 < x') (hxx' : x' ≤ x)
    (hx : x ∈ initLowerSet ρ₀ u₀ ρ_b u_b η t) :
    x' ∈ initLowerSet ρ₀ u₀ ρ_b u_b η t := by
  refine ⟨hx', ?_⟩
  rcases hx.2 with hGF | hy
  · left
    exact ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
      hx'.le hx.1.le hxx').trans_lt hGF).trans_le
      (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hxx')
  · right
    exact (monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hxx').trans_lt hy

theorem initUpperSet_upward {η t x x' : ℝ} (hxx' : x ≤ x')
    (hx : x ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t) :
    x' ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t := by
  refine ⟨hx.1.trans_le hxx', ?_, ?_⟩
  · exact ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hxx').trans
      hx.2.1).trans
      (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
        hx.1.le (hx.1.le.trans hxx') hxx')
  · exact hx.2.2.trans_le
      (monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hxx')

theorem bdryLowerSet_downward {ξ t x x' : ℝ} (hx' : 0 ≤ x') (hxx' : x' ≤ x)
    (hx : x ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t) :
    x' ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t := by
  refine ⟨hx', ?_, ?_⟩
  · exact ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
      hx' hx.1 hxx').trans hx.2.1).trans
      (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hxx')
  · exact hx.2.2.trans_le
      (antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hx' hx.1 hxx')

theorem bdryUpperSet_upward {ξ t x x' : ℝ} (hxx' : x ≤ x')
    (hx : x ∈ bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t) :
    x' ∈ bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t := by
  refine ⟨hx.1.trans hxx', ?_⟩
  rcases hx.2 with hFG | hτ
  · left
    exact ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hxx').trans_lt
      hFG).trans_le
      (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
        hx.1 (hx.1.trans hxx') hxx')
  · right
    exact (antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
      hx.1 (hx.1.trans hxx') hxx').trans_lt hτ

theorem initLowerSet_lt_initUpperSet {η t a b : ℝ}
    (ha : a ∈ initLowerSet ρ₀ u₀ ρ_b u_b η t) (hb : b ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t) :
    a < b := by
  by_contra! hba
  rcases ha.2 with hGF | hy
  · have hle := ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
      hba).trans hb.2.1).trans
      (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
        hb.1.le ha.1.le hba)
    linarith
  · have := (monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hba).trans_lt hy
    linarith [hb.2.2]

theorem bdryLowerSet_lt_bdryUpperSet {ξ t a b : ℝ}
    (ha : a ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t) (hb : b ∈ bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t) :
    a < b := by
  by_contra! hba
  rcases hb.2 with hFG | hτ
  · have hle := ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
      hb.1 ha.1 hba).trans ha.2.1).trans
      (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hba)
    linarith
  · have := (antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      t hb.1 ha.1 hba).trans_lt hτ
    linarith [ha.2.2]

theorem initUpperSet_nonempty (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (initUpperSet ρ₀ u₀ ρ_b u_b η t).Nonempty := by
  obtain ⟨M_b, hM_b, hub_le⟩ := exists_pos_ub_le hub_bdd
  have h1 := ((tendsto_yMin_atTop hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t).eventually
    (Filter.eventually_gt_atTop η)).and
    ((Filter.eventually_gt_atTop 0).and (Filter.eventually_ge_atTop (t * M_b)))
  obtain ⟨x, hy, hx0, hxMb⟩ := h1.exists
  have hG0 := (bdryPotential_eq_zero_of_large_x hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hM_b hub_le ht hxMb).1
  have hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t :=
    hG0 ▸ initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  exact ⟨x, hx0, hle, hy⟩

theorem bdryUpperSet_nonempty (ξ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t).Nonempty := by
  obtain ⟨x, hx0, hlt⟩ := exists_initPotential_lt_bdryPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  exact ⟨x, hx0, Or.inl (hlt x le_rfl)⟩

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem initCharLeft_nonneg (η t : ℝ) : 0 ≤ initCharLeft ρ₀ u₀ ρ_b u_b η t := by
  rw [initCharLeft_def]
  exact Real.sSup_nonneg fun _ hx ↦ hx.1.le

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem bdryCharLeft_nonneg (ξ t : ℝ) : 0 ≤ bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t := by
  rw [bdryCharLeft_def]
  exact Real.sSup_nonneg fun _ hx ↦ hx.1

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem initCharRight_nonneg (η t : ℝ) : 0 ≤ initCharRight ρ₀ u₀ ρ_b u_b η t := by
  rw [initCharRight_def]
  exact Real.sInf_nonneg fun _ hx ↦ hx.1.le

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem initCharCurve_nonneg (η t : ℝ) : 0 ≤ initCharCurve ρ₀ u₀ ρ_b u_b η t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [initCharCurve_of_nonpos η ht]; exact le_max_left 0 η
  · rw [initCharCurve_of_pos η ht]
    exact initCharRight_nonneg η t

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem bdryCharCurve_nonneg (ξ t : ℝ) : 0 ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := by
  rcases le_or_gt t ξ with ht | ht
  · rw [bdryCharCurve_of_le ξ ht]
  · rw [bdryCharCurve_of_lt ht]
    exact bdryCharLeft_nonneg ξ t

theorem initCharLeft_le_initCharRight (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    initCharLeft ρ₀ u₀ ρ_b u_b η t ≤ initCharRight ρ₀ u₀ ρ_b u_b η t := by
  rcases (initLowerSet ρ₀ u₀ ρ_b u_b η t).eq_empty_or_nonempty with hemp | hne
  · rw [initCharLeft_def, hemp, Real.sSup_empty]
    exact initCharRight_nonneg η t
  · exact csSup_le hne fun _ ha ↦
      le_csInf (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd η ht) fun _ hb ↦
        (initLowerSet_lt_initUpperSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha hb).le

theorem bdryCharLeft_le_bdryCharRight (ξ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t ≤ bdryCharRight ρ₀ u₀ ρ_b u_b ξ t := by
  have hneU := bdryUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd ξ ht
  rcases (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t).eq_empty_or_nonempty with hemp | hneL
  · rw [bdryCharLeft_def, hemp, Real.sSup_empty, bdryCharRight_def]
    exact le_csInf hneU fun _ hb ↦ hb.1
  · exact csSup_le hneL fun _ ha ↦ le_csInf hneU fun _ hb ↦
      (bdryLowerSet_lt_bdryUpperSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha hb).le

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem bddBelow_initUpperSet (η t : ℝ) : BddBelow (initUpperSet ρ₀ u₀ ρ_b u_b η t) :=
  ⟨0, fun _ hx ↦ hx.1.le⟩

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem bddBelow_bdryUpperSet (ξ t : ℝ) : BddBelow (bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t) :=
  ⟨0, fun _ hx ↦ hx.1⟩

theorem bddAbove_initLowerSet (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (initLowerSet ρ₀ u₀ ρ_b u_b η t) := by
  obtain ⟨b, hb⟩ := initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht
  exact ⟨b, fun _ ha ↦ (initLowerSet_lt_initUpperSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha hb).le⟩

theorem bddAbove_bdryLowerSet (ξ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t) := by
  obtain ⟨b, hb⟩ := bdryUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ ht
  exact ⟨b, fun _ ha ↦ (bdryLowerSet_lt_bdryUpperSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha hb).le⟩

theorem mem_initUpperSet_of_initCharRight_lt {η t x : ℝ} (ht : 0 ≤ t)
    (hx : initCharRight ρ₀ u₀ ρ_b u_b η t < x) :
    x ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t := by
  obtain ⟨z, hz, hzx⟩ :=
    (csInf_lt_iff (bddBelow_initUpperSet η t)
      (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd η ht)).mp hx
  exact initUpperSet_upward hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hzx.le hz

theorem mem_initLowerSet_of_lt_initCharLeft {η t x : ℝ} (ht : 0 ≤ t) (hx0 : 0 < x)
    (hx : x < initCharLeft ρ₀ u₀ ρ_b u_b η t) :
    x ∈ initLowerSet ρ₀ u₀ ρ_b u_b η t := by
  have hne : (initLowerSet ρ₀ u₀ ρ_b u_b η t).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := hx0.trans hx
    rw [initCharLeft_def, hemp, Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  obtain ⟨z, hz, hxz⟩ := (lt_csSup_iff (bddAbove_initLowerSet hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht) hne).mp hx
  exact initLowerSet_downward hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx0 hxz.le hz

theorem mem_bdryLowerSet_of_lt_bdryCharLeft {ξ t x : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x)
    (hx : x < bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t) :
    x ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t := by
  have hne : (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := hx0.trans_lt hx
    rw [bdryCharLeft_def, hemp, Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  obtain ⟨z, hz, hxz⟩ := (lt_csSup_iff (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ ht) hne).mp hx
  exact bdryLowerSet_downward hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx0 hxz.le hz

theorem mem_bdryUpperSet_of_bdryCharRight_lt {ξ t x : ℝ} (ht : 0 ≤ t)
    (hx : bdryCharRight ρ₀ u₀ ρ_b u_b ξ t < x) :
    x ∈ bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t := by
  obtain ⟨z, hz, hzx⟩ :=
    (csInf_lt_iff (bddBelow_bdryUpperSet ξ t)
      (bdryUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd ξ ht)).mp hx
  exact bdryUpperSet_upward hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hzx.le hz

theorem initPotential_le_bdryPotential_at_initCharRight (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    initPotential ρ₀ u₀ (initCharRight ρ₀ u₀ ρ_b u_b η t) t ≤
      bdryPotential ρ_b u_b (initCharRight ρ₀ u₀ ρ_b u_b η t) t := by
  let x := initCharRight ρ₀ u₀ ρ_b u_b η t
  have hx0 : 0 ≤ x := initCharRight_nonneg η t
  have hcont : ContinuousWithinAt
      (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) (Set.Ici 0) x :=
    ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht⟩) x hx0).sub
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
        (continuous_id.prodMk continuous_const)).continuousWithinAt
  have hle_lim : 0 ≤ bdryPotential ρ_b u_b x t - initPotential ρ₀ u₀ x t := by
    refine ge_of_tendsto (hcont.mono_left (nhdsWithin_mono x fun _ hz ↦
      hx0.trans (Set.mem_Ioi.mp hz).le)) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_mem := mem_initUpperSet_of_initCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hz
    exact sub_nonneg.mpr hz_mem.2.1
  exact sub_nonneg.mp hle_lim

theorem bdryPotential_le_initPotential_of_pos_bdryCharLeft {ξ t : ℝ} (ht : 0 ≤ t)
    (hx_pos : 0 < bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t) :
    bdryPotential ρ_b u_b (bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t) t ≤
      initPotential ρ₀ u₀ (bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t) t := by
  let x := bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t
  have hcont : ContinuousWithinAt
      (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) (Set.Ici 0) x :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht⟩) x
        hx_pos.le)
  have hle_lim : 0 ≤ initPotential ρ₀ u₀ x t - bdryPotential ρ_b u_b x t := by
    have hIci_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hx_pos⟩
    refine ge_of_tendsto ((hcont.continuousAt hIci_nhds).continuousWithinAt (s := Set.Iio x)) ?_
    filter_upwards [Ioo_mem_nhdsLT hx_pos] with z hz
    have hz_mem := mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hz.1.le hz.2
    exact sub_nonneg.mpr hz_mem.2.1
  exact sub_nonneg.mp hle_lim

theorem bdryPotential_le_initPotential_at_bdryCharCurve {ξ t : ℝ} (hξt : ξ < t) (hξ : 0 ≤ ξ) :
    bdryPotential ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t ≤
      initPotential ρ₀ u₀ (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t ∨
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t = 0 := by
  rw [bdryCharCurve_of_lt hξt]
  rcases (bdryCharLeft_nonneg ξ t).eq_or_lt with h0 | hpos
  · exact Or.inr h0.symm
  · exact Or.inl (bdryPotential_le_initPotential_of_pos_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hξ.trans hξt.le) hpos)

theorem bdryCharLeft_pos_of_bdry_lt_zero {ξ t : ℝ} (hξt : ξ < t) (hξ : 0 ≤ ξ)
    (hG : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    0 < bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t := by
  have ht : 0 ≤ t := hξ.trans hξt.le
  have hcont_FG : ContinuousWithinAt
      (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) (Set.Ici 0) 0 :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht⟩) 0 le_rfl)
  have hτ0 : Tendsto (fun z ↦ tauMin ρ_b u_b z t) (𝓝[>] 0) (𝓝 t) := by
    simpa [tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht] using
      tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht
  have hev0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hev1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t :=
    ((hcont_FG.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).eventually
      (lt_mem_nhds (sub_pos.mpr hG))).mono fun _ hz ↦ sub_pos.mp hz
  have hev2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ξ < tauMin ρ_b u_b z t := hτ0.eventually (lt_mem_nhds hξt)
  obtain ⟨z, hz0, hzG, hzτ⟩ := (hev0.and (hev1.and hev2)).exists
  have hz_mem : z ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t := ⟨(Set.mem_Ioi.mp hz0).le, hzG.le, hzτ⟩
  exact (Set.mem_Ioi.mp hz0).trans_le (le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ ht) hz_mem)

theorem yMax_ge_at_initCharRight (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    η ≤ yMax ρ₀ u₀ (initCharRight ρ₀ u₀ ρ_b u_b η t) t := by
  let x := initCharRight ρ₀ u₀ ρ_b u_b η t
  refine ge_of_tendsto (tendsto_yMin_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (mem_initUpperSet_of_initCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hz).2.2.le

theorem tauMax_ge_of_pos_bdryCharLeft {ξ t : ℝ} (ht : 0 ≤ t)
    (hx_pos : 0 < bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t) :
    ξ ≤ tauMax ρ_b u_b (bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t) t := by
  let x := bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t
  refine ge_of_tendsto
    (tendsto_tauMin_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos ht) ?_
  filter_upwards [Ioo_mem_nhdsLT hx_pos] with z hz
  exact (mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hz.1.le hz.2).2.2.le

theorem monotone_initCharCurve_space {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun η ↦ initCharCurve ρ₀ u₀ ρ_b u_b η t) := by
  intro η₁ η₂ hη
  dsimp only
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [initCharCurve_zero] using max_le_max_left 0 hη
  · rw [initCharCurve_of_pos η₁ ht_pos, initCharCurve_of_pos η₂ ht_pos]
    exact csInf_le_csInf (bddBelow_initUpperSet η₁ t)
      (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd η₂ ht)
      fun _ hx ↦ ⟨hx.1, hx.2.1, hη.trans_lt hx.2.2⟩

theorem antitone_bdryCharCurve_param {t : ℝ} (ht : 0 ≤ t) :
    Antitone (fun ξ ↦ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) := by
  intro ξ₁ ξ₂ hξ
  dsimp only
  rcases le_or_gt t ξ₂ with ht₂ | ht₂
  · rw [bdryCharCurve_of_le ξ₂ ht₂]
    exact bdryCharCurve_nonneg ξ₁ t
  · have ht₁ : ξ₁ < t := hξ.trans_lt ht₂
    rw [bdryCharCurve_of_lt ht₁, bdryCharCurve_of_lt ht₂]
    rcases (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ₂ t).eq_empty_or_nonempty with hemp | hne
    · rw [bdryCharLeft_def, hemp, Real.sSup_empty]
      exact bdryCharLeft_nonneg ξ₁ t
    · exact csSup_le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ₁ ht) hne
        fun _ hx ↦ ⟨hx.1, hx.2.1, hξ.trans_lt hx.2.2⟩

theorem countable_initExceptionalSetAt {t : ℝ} (ht : 0 ≤ t) :
    (initExceptionalSetAt ρ₀ u₀ ρ_b u_b t).Countable := by
  let S := initExceptionalSetAt ρ₀ u₀ ρ_b u_b t
  let J : ℝ × ℝ → Set ℝ := fun p ↦ Set.Ioo (initCharLeft ρ₀ u₀ ρ_b u_b p.1 t)
    (initCharRight ρ₀ u₀ ρ_b u_b p.1 t)
  have hdisj : S.PairwiseDisjoint J := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hη_ne : p₁.1 ≠ p₂.1 := fun h ↦ hne (Prod.ext h (hp₁.1.trans hp₂.1.symm))
    have hsep : ∀ {a b : ℝ}, a < b →
        initCharRight ρ₀ u₀ ρ_b u_b a t ≤ initCharLeft ρ₀ u₀ ρ_b u_b b t := fun {a b} hab ↦ by
      by_contra! hlt
      let x := (initCharLeft ρ₀ u₀ ρ_b u_b b t + initCharRight ρ₀ u₀ ρ_b u_b a t) / 2
      have hx1 : initCharLeft ρ₀ u₀ ρ_b u_b b t < x := by dsimp only [x]; linarith
      have hx2 : x < initCharRight ρ₀ u₀ ρ_b u_b a t := by dsimp only [x]; linarith
      have hx0 : 0 < x := (initCharLeft_nonneg b t).trans_lt hx1
      have hnotL : x ∉ initLowerSet ρ₀ u₀ ρ_b u_b b t := fun hmem ↦ hx1.not_ge
        (le_csSup (bddAbove_initLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd b ht) hmem)
      simp only [mem_initLowerSet_iff, not_and_or, not_or, not_lt] at hnotL
      rcases hnotL with h0 | ⟨hFG, hy⟩
      · exact h0.not_gt hx0
      · have hmemU : x ∈ initUpperSet ρ₀ u₀ ρ_b u_b a t := ⟨hx0, hFG, hab.trans_le hy⟩
        exact hx2.not_ge (csInf_le (bddBelow_initUpperSet a t) hmemU)
    dsimp only [Function.onFun, J]; rw [Set.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hη_ne with hlt | hgt
    · linarith [h1.2, h2.1, hsep hlt]
    · linarith [h1.1, h2.2, hsep hgt]
  refine hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_Ioo) fun p hp ↦ ?_
  have hlt := (initCharLeft_le_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd p.1 ht).lt_of_ne hp.2.2
  refine ⟨(initCharLeft ρ₀ u₀ ρ_b u_b p.1 t + initCharRight ρ₀ u₀ ρ_b u_b p.1 t) / 2, ?_⟩
  simp only [J, Set.mem_Ioo]; constructor <;> linarith

theorem countable_bdryExceptionalSetAt {t : ℝ} (ht : 0 ≤ t) :
    (bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t).Countable := by
  let S := bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t
  let J : ℝ × ℝ → Set ℝ := fun p ↦ Set.Ioo (bdryCharLeft ρ₀ u₀ ρ_b u_b p.2 t)
    (bdryCharRight ρ₀ u₀ ρ_b u_b p.2 t)
  have hdisj : S.PairwiseDisjoint J := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hξ_ne : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext (hp₁.1.trans hp₂.1.symm) h)
    have hsep : ∀ {a b : ℝ}, a < b →
        bdryCharRight ρ₀ u₀ ρ_b u_b b t ≤ bdryCharLeft ρ₀ u₀ ρ_b u_b a t := fun {a b} hab ↦ by
      by_contra! hlt
      let x := (bdryCharLeft ρ₀ u₀ ρ_b u_b a t + bdryCharRight ρ₀ u₀ ρ_b u_b b t) / 2
      have hx1 : bdryCharLeft ρ₀ u₀ ρ_b u_b a t < x := by dsimp only [x]; linarith
      have hx2 : x < bdryCharRight ρ₀ u₀ ρ_b u_b b t := by dsimp only [x]; linarith
      have hx0 : 0 ≤ x := (bdryCharLeft_nonneg a t).trans hx1.le
      have hnotU : x ∉ bdryUpperSet ρ₀ u₀ ρ_b u_b b t := fun hmem ↦ hx2.not_ge
        (csInf_le (bddBelow_bdryUpperSet b t) hmem)
      simp only [mem_bdryUpperSet_iff, not_and_or, not_or, not_lt] at hnotU
      rcases hnotU with h0 | ⟨hGF, hτ⟩
      · exact h0 hx0
      · have hmemL : x ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b a t := ⟨hx0, hGF, hab.trans_le hτ⟩
        exact hx1.not_ge (le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd a ht) hmemL)
    dsimp only [Function.onFun, J]; rw [Set.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hξ_ne with hlt | hgt
    · linarith [h1.1, h2.2, hsep hlt]
    · linarith [h1.2, h2.1, hsep hgt]
  refine hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_Ioo) fun p hp ↦ ?_
  have hlt := (bdryCharLeft_le_bdryCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd p.2 ht).lt_of_ne hp.2.2
  refine ⟨(bdryCharLeft ρ₀ u₀ ρ_b u_b p.2 t + bdryCharRight ρ₀ u₀ ρ_b u_b p.2 t) / 2, ?_⟩
  simp only [J, Set.mem_Ioo]; constructor <;> linarith

theorem initExceptionalSetAt_subset_of_le {t' t : ℝ} (ht' : 0 < t') (htt : t' ≤ t) :
    initExceptionalSetAt ρ₀ u₀ ρ_b u_b t ⊆ initExceptionalSetAt ρ₀ u₀ ρ_b u_b t' := by
  intro ⟨η, _⟩ ⟨hz0, hη0, hne⟩
  dsimp only at hz0 hη0 hne
  rcases htt.eq_or_lt with rfl | hlt; · exact ⟨hz0, hη0, hne⟩
  refine ⟨hz0, hη0, ?_⟩
  have hlt_a : initCharLeft ρ₀ u₀ ρ_b u_b η t < initCharRight ρ₀ u₀ ρ_b u_b η t :=
    (initCharLeft_le_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd η (ht'.le.trans hlt.le)).lt_of_ne hne
  let aL := initCharLeft ρ₀ u₀ ρ_b u_b η t
  let aR := initCharRight ρ₀ u₀ ρ_b u_b η t
  have haL0 : 0 ≤ aL := initCharLeft_nonneg η t
  have hlt_a' : aL < aR := hlt_a
  let x₁ := (2 * aL + aR) / 3
  let x₂ := (aL + 2 * aR) / 3
  have hx1_aL : aL < x₁ := by dsimp only [x₁]; linarith [hlt_a']
  have hx12_lt : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith [hlt_a']
  have hx2_aR : x₂ < aR := by dsimp only [x₂]; linarith [hlt_a']
  have hprop (x : ℝ) (hxL : aL < x) (hxR : x < aR) :
      initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t ∧ yMin ρ₀ u₀ x t = η := by
    have hx0 : 0 < x := haL0.trans_lt hxL
    have hnL : x ∉ initLowerSet ρ₀ u₀ ρ_b u_b η t := fun hm ↦ hxL.not_ge
      (le_csSup (bddAbove_initLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η (ht'.le.trans hlt.le)) hm)
    have hnU : x ∉ initUpperSet ρ₀ u₀ ρ_b u_b η t := fun hm ↦ hxR.not_ge
      (csInf_le (bddBelow_initUpperSet η t) hm)
    simp only [mem_initLowerSet_iff, not_and_or, not_or, not_lt] at hnL
    simp only [mem_initUpperSet_iff, not_and_or, not_lt, not_le] at hnU
    have hFG := (hnL.resolve_left (not_le_of_gt hx0)).1
    have hy1 := (hnL.resolve_left (not_le_of_gt hx0)).2
    have hy2 := ((hnU.resolve_left (not_le_of_gt hx0)).resolve_left (not_lt_of_ge hFG))
    exact ⟨hFG, le_antisymm hy2 hy1⟩
  have hp1 := hprop x₁ hx1_aL (hx12_lt.trans hx2_aR)
  have hp2 := hprop x₂ (hx1_aL.trans hx12_lt) hx2_aR
  let c := t' / t
  have hc_pos : 0 < c := div_pos ht' (ht'.trans hlt)
  have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one (ht'.trans hlt)).mpr hlt)
  have hct : c * t = t' := by dsimp only [c]; exact div_mul_cancel₀ t' (ht'.trans hlt).ne'
  let x'₁ := (1 - c) * η + c * x₁
  let x'₂ := (1 - c) * η + c * x₂
  have hx'1_pos : 0 < x'₁ := by dsimp only [x'₁]; nlinarith [haL0, hx1_aL]
  have hx'12 : x'₁ < x'₂ := by dsimp only [x'₁, x'₂]; nlinarith [hx12_lt]
  have hray (x : ℝ) (hx : aL < x ∧ x < aR)
      (hxp : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) (hy : yMin ρ₀ u₀ x t = η) :
      yMin ρ₀ u₀ ((1 - c) * η + c * x) t' = η ∧
        initPotential ρ₀ u₀ ((1 - c) * η + c * x) t' <
          bdryPotential ρ_b u_b ((1 - c) * η + c * x) t' := by
    let z := (1 - c) * η + c * x
    have hx0 : 0 ≤ x := (haL0.trans_lt hx.1).le
    have hseg : (z, t') ∈ segment ℝ (η, (0 : ℝ)) (x, t) :=
      ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, by
        ext <;> simp [Prod.smul_mk, smul_eq_mul, z, hct]⟩
    have hη_mem : η ∈ initArgmin ρ₀ u₀ x t := by
      rw [← hy]; exact yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hym := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hη_mem hseg
      fun h ↦ hlt.ne (Prod.ext_iff.mp h).2
    refine ⟨hym, ?_⟩
    have hz0 : 0 ≤ z := by positivity
    obtain ⟨τ', hτ'_def⟩ : ∃ τ', tauMin ρ_b u_b z t' = τ' := ⟨_, rfl⟩
    have hτ'_mem : τ' ∈ bdryArgmin ρ_b u_b z t' :=
      hτ'_def ▸ tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz0 t'
    have hF_le : initPotential ρ₀ u₀ z t' ≤
        (1 - c) * initPotentialFun ρ₀ u₀ η η 0 + c * initPotential ρ₀ u₀ x t := by
      have h1 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hη0.le z t'
      have haff : initPotentialFun ρ₀ u₀ η z t' =
          (1 - c) * initPotentialFun ρ₀ u₀ η η 0 + c * initPotential ρ₀ u₀ x t := by
        rw [← hη_mem.2, initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hη0.le z t',
          initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hη0.le η 0,
          initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hη0.le x t]
        dsimp only [z]; rw [← hct]; ring
      exact h1.trans_eq haff
    have hF_η : initPotentialFun ρ₀ u₀ η η 0 < 0 := by
      rw [initPotentialFun_apply, intervalIntegral.integral_of_le hη0.le]
      have hint_pos : 0 < ∫ w in Set.Ioc (0 : ℝ) η, (η - w) * ρ₀ w := by
        rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
        · have hs : Set.Ioo (0 : ℝ) η ⊆ Function.support (fun w ↦ (η - w) * ρ₀ w) ∩ Set.Ioc 0 η :=
            fun w hw ↦ ⟨(mul_pos (sub_pos.mpr hw.2) (hρ₀_pos w hw.1.le)).ne', hw.1, hw.2.le⟩
          exact lt_of_lt_of_le (by simp [Real.volume_Ioo, hη0]) (measure_mono hs)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          exact mul_nonneg (sub_nonneg.mpr hw.2) (hρ₀_pos w hw.1.le).le
        · exact ((intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hη0.le).continuousOn_mul
            ((by fun_prop : Continuous fun w : ℝ ↦ η - w).continuousOn)).1
      have hneg_eq : (∫ w in Set.Ioc (0 : ℝ) η, (0 * u₀ w + w - η) * ρ₀ w) =
          -∫ w in Set.Ioc (0 : ℝ) η, (η - w) * ρ₀ w := by
        rw [← MeasureTheory.integral_neg]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ ↦ by ring
      rw [hneg_eq]; linarith
    have hG_aff : bdryPotential ρ_b u_b z t' =
        (1 - c) * bdryPotentialFun ρ_b u_b τ' η 0 + c * bdryPotentialFun ρ_b u_b τ' x t := by
      rw [← hτ'_mem.2, bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 z t',
        bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 η 0,
        bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 x t]
      dsimp only [z]; rw [← hct]; ring
    have hG0 : 0 ≤ bdryPotentialFun ρ_b u_b τ' η 0 := by
      have := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη0.le hτ'_mem.1 0
      rwa [bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη0.le] at this
    have hGx := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0 hτ'_mem.1 t
    nlinarith [mul_neg_of_pos_of_neg hc1 hF_η, mul_nonneg hc1.le hG0,
      mul_le_mul_of_nonneg_left hxp hc_pos.le, mul_le_mul_of_nonneg_left hGx hc_pos.le]
  obtain ⟨hy'1, hF'1⟩ := hray x₁ ⟨hx1_aL, hx12_lt.trans hx2_aR⟩ hp1.1 hp1.2
  obtain ⟨hy'2, _⟩ := hray x₂ ⟨hx1_aL.trans hx12_lt, hx2_aR⟩ hp2.1 hp2.2
  have haL_le : initCharLeft ρ₀ u₀ ρ_b u_b η t' ≤ x'₁ := by
    rcases (initLowerSet ρ₀ u₀ ρ_b u_b η t').eq_empty_or_nonempty with hemp | hne
    · rw [initCharLeft_def, hemp, Real.sSup_empty]; exact hx'1_pos.le
    · refine csSup_le hne fun w hw ↦ ?_
      by_contra! hwgt
      have hx'1_mem := initLowerSet_downward hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'1_pos hwgt.le hw
      rcases hx'1_mem.2 with hGF | hyl
      · exact hF'1.not_ge hGF.le
      · exact hyl.ne hy'1
  have haR_ge : x'₂ ≤ initCharRight ρ₀ u₀ ρ_b u_b η t' := by
    refine le_csInf (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht'.le) fun w hw ↦ ?_
    by_contra! hwlt
    have hx'2_mem := initUpperSet_upward hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hwlt.le hw
    exact (hy'2 ▸ hx'2_mem.2.2).false
  exact ne_of_lt (haL_le.trans_lt (hx'12.trans_le haR_ge))

theorem iUnion_bdryExceptionalSetAt_eq_iUnion_rat :
    (⋃ t ∈ Set.Ioi (0 : ℝ), bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t) =
      ⋃ q : {q : ℚ // 0 < q}, bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b (q.1 : ℝ) := by
  refine Subset.antisymm ?_ (Set.iUnion_subset fun q ↦
    Set.subset_biUnion_of_mem (u := bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b)
      (Set.mem_Ioi.mpr (Rat.cast_pos.mpr q.2)))
  intro ⟨z, ξ⟩ hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨t, ht, hz0, hξ0, hne⟩
  dsimp only at hz0 hξ0 hne
  have hlt_b : bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t < bdryCharRight ρ₀ u₀ ρ_b u_b ξ t :=
    (bdryCharLeft_le_bdryCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd ξ (Set.mem_Ioi.mp ht).le).lt_of_ne hne
  let bL := bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t
  let bR := bdryCharRight ρ₀ u₀ ρ_b u_b ξ t
  have hbL0 : 0 ≤ bL := bdryCharLeft_nonneg ξ t
  have hlt_b' : bL < bR := hlt_b
  let x₁ := (2 * bL + bR) / 3
  let x₂ := (bL + 2 * bR) / 3
  have hx1_bL : bL < x₁ := by dsimp only [x₁]; linarith [hlt_b']
  have hx12 : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith [hlt_b']
  have hx2_bR : x₂ < bR := by dsimp only [x₂]; linarith [hlt_b']
  have hx1_pos : 0 < x₁ := hbL0.trans_lt hx1_bL
  have hprop {x : ℝ} (hxL : bL < x) (hxR : x < bR) :
      bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ tauMin ρ_b u_b x t = ξ := by
    have hx0 : 0 ≤ x := hbL0.trans hxL.le
    have hnL : x ∉ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t := fun hm ↦ hxL.not_ge
      (le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ (Set.mem_Ioi.mp ht).le) hm)
    have hnU : x ∉ bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t := fun hm ↦ hxR.not_ge
      (csInf_le (bddBelow_bdryUpperSet ξ t) hm)
    simp only [mem_bdryLowerSet_iff, not_and_or, not_lt, not_le] at hnL
    simp only [mem_bdryUpperSet_iff, not_and_or, not_or, not_lt, not_le] at hnU
    have hGF := (hnU.resolve_left (not_lt_of_ge hx0)).1
    have hτ1 := (hnU.resolve_left (not_lt_of_ge hx0)).2
    have hτ2 := (hnL.resolve_left (not_lt_of_ge hx0)).resolve_left (not_lt_of_ge hGF)
    exact ⟨hGF, le_antisymm hτ2 hτ1⟩
  have hstrict : ∀ x ∈ Set.Icc x₁ x₂, bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t := by
    intro x hx
    have hp := hprop (hx1_bL.trans_le hx.1) (hx.2.trans_lt hx2_bR)
    refine hp.1.lt_of_ne fun heq ↦ ?_
    let x₃ := (x₂ + bR) / 2
    have hxx3 : x < x₃ := by dsimp only [x₃]; linarith [hx.2, hx2_bR]
    have hx3_bR : x₃ < bR := by dsimp only [x₃]; linarith [hx2_bR]
    have hx3_gt : x₂ < x₃ := by dsimp only [x₃]; linarith [hx2_bR]
    have hp₃ := hprop (hx1_bL.trans (hx12.trans hx3_gt)) hx3_bR
    have hmem₁ : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
      mem_equalPotentialSet_iff.mpr ⟨(hx1_pos.trans_le hx.1).le, heq.symm⟩
    have hmem₃ : x₃ ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t := by
      refine mem_equalPotentialSet_iff.mpr ⟨(hx1_pos.trans_le (hx.1.trans hxx3.le)).le, ?_⟩
      have h1 := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hxx3.le
      have h2 := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        t (hx1_pos.trans_le hx.1).le (hx1_pos.trans_le (hx.1.trans hxx3.le)).le hxx3.le
      linarith [hp₃.1]
    have hK := isCompact_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (Set.mem_Ioi.mp ht).le
    have hinter : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty := by
      rw [interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (Set.mem_Ioi.mp ht).le,
        equalLeft_def, equalRight_def]
      refine ⟨⟨x, hmem₁⟩,
        (csInf_le hK.bddBelow hmem₁).trans_lt (hxx3.trans_le (le_csSup hK.bddAbove hmem₃))⟩
    have hx₃_mem : x₃ ∈ Set.Ioc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) := by
      rw [Set.mem_Ioc, equalLeft_def, equalRight_def]
      exact ⟨(csInf_le hK.bddBelow hmem₁).trans_lt hxx3, le_csSup hK.bddAbove hmem₃⟩
    have hτ0 := (tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (Set.mem_Ioi.mp ht) hinter x₃ hx₃_mem).1
    exact hξ0.ne' (hp₃.2 ▸ hτ0)
  have hp1 := hprop hx1_bL (hx12.trans hx2_bR)
  have hp2 := hprop (hx1_bL.trans hx12) hx2_bR
  have hξt : ξ < t := by
    have hle := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx1_pos.le t
    have hlt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx1_pos
      (Set.mem_Ioi.mp ht)
    exact hp1.2 ▸ hle.trans_lt hlt
  have hopen : ∀ x ∈ Set.Icc x₁ x₂, ∃ δ > 0, ∀ p : ℝ × ℝ, dist p (x, t) < δ →
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ bdryPotential ρ_b u_b p.1 p.2 < initPotential ρ₀ u₀ p.1 p.2 := by
    intro x hx
    have hx_pos : 0 < x := hx1_pos.trans_le hx.1
    have hprod_mem : Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∈ 𝓝 (x, t) :=
      mem_nhds_prod_iff.mpr ⟨Set.Ici 0,
        mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hx_pos⟩,
        Set.Ici 0,
        mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, Set.mem_Ioi.mp ht⟩,
        Subset.rfl⟩
    have hcont_at : ContinuousAt
        (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2 - bdryPotential ρ_b u_b p.1 p.2) (x, t) :=
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).continuousAt).sub
        ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).continuousAt
          hprod_mem)
    have hlt_x := hstrict x hx
    obtain ⟨δ₀, hδ₀, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_at.eventually (lt_mem_nhds (sub_pos.mpr hlt_x)))
    refine ⟨min δ₀ (min x t), lt_min hδ₀ (lt_min hx_pos (Set.mem_Ioi.mp ht)), fun p hp ↦ ?_⟩
    have hdist_x : dist p.1 x < x := by
      have h1 : dist p.1 x ≤ dist p (x, t) := le_max_left _ _
      exact h1.trans_lt (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hdist_t : dist p.2 t < t := by
      have h2 : dist p.2 t ≤ dist p (x, t) := le_max_right _ _
      exact h2.trans_lt (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at hdist_x hdist_t
    exact ⟨by linarith [(abs_lt.mp hdist_x).1], by linarith [(abs_lt.mp hdist_t).1],
      sub_pos.mp (hδ_ball (hp.trans_le (min_le_left _ _)))⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hopen x₁ ⟨le_rfl, hx12.le⟩
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hopen x₂ ⟨hx12.le, le_rfl⟩
  have hden_pos : 0 < t - ξ := sub_pos.mpr hξt
  have hev_s : ∀ᶠ s in 𝓝[<] t, ξ < s ∧
      dist (((s - ξ) / (t - ξ)) * x₁, s) (x₁, t) < δ₁ ∧
      dist (((s - ξ) / (t - ξ)) * x₂, s) (x₂, t) < δ₂ := by
    have hcont₁ : ContinuousAt (fun s : ℝ ↦ (((s - ξ) / (t - ξ)) * x₁, s)) t := by fun_prop
    have hcont₂ : ContinuousAt (fun s : ℝ ↦ (((s - ξ) / (t - ξ)) * x₂, s)) t := by fun_prop
    have heq₁ : (((t - ξ) / (t - ξ)) * x₁, t) = (x₁, t) := by
      rw [div_self hden_pos.ne', one_mul]
    have heq₂ : (((t - ξ) / (t - ξ)) * x₂, t) = (x₂, t) := by
      rw [div_self hden_pos.ne', one_mul]
    have hle : 𝓝[<] t ≤ 𝓝 t := nhdsWithin_le_nhds
    exact Filter.Eventually.and
      (hle (continuousAt_id.eventually (lt_mem_nhds hξt)))
      (Filter.Eventually.and
        (hle ((heq₁ ▸ hcont₁.tendsto).eventually (Metric.ball_mem_nhds _ hδ₁)))
        (hle ((heq₂ ▸ hcont₂.tendsto).eventually (Metric.ball_mem_nhds _ hδ₂))))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_s)
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self t hδ)
  have hq_dist : dist (q : ℝ) t < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq_hi)]; linarith
  obtain ⟨hξq, hq_ball₁, hq_ball₂⟩ := hδ_prop hq_dist hq_hi
  have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp (hξ0.trans hξq)
  let c : ℝ := ((q : ℝ) - ξ) / (t - ξ)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hξq) hden_pos
  have hc_lt : c < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hct : (1 - c) * ξ + c * t = (q : ℝ) := by dsimp only [c]; field_simp [hden_pos.ne']; ring
  let z₁ := c * x₁
  let z₂ := c * x₂
  have hz1_pos : 0 < z₁ := mul_pos hc_pos hx1_pos
  have hz12 : z₁ < z₂ := mul_lt_mul_of_pos_left hx12 hc_pos
  have hp1_lt : bdryPotential ρ_b u_b z₁ (q : ℝ) < initPotential ρ₀ u₀ z₁ (q : ℝ) :=
    (hball₁ _ hq_ball₁).2.2
  have hp2_lt : bdryPotential ρ_b u_b z₂ (q : ℝ) < initPotential ρ₀ u₀ z₂ (q : ℝ) :=
    (hball₂ _ hq_ball₂).2.2
  have hτ_seg {x : ℝ} (hx0 : 0 < x) (hτx : tauMin ρ_b u_b x t = ξ) :
      tauMin ρ_b u_b (c * x) (q : ℝ) = ξ := by
    have hseg : (c * x, (q : ℝ)) ∈ segment ℝ (x, t) ((0 : ℝ), ξ) := by
      refine ⟨c, 1 - c, hc_pos.le, sub_nonneg.mpr hc_lt.le, add_sub_cancel c 1, ?_⟩
      ext
      · simp [Prod.smul_mk, smul_eq_mul]
      · simp [Prod.smul_mk, smul_eq_mul]; linarith [hct]
    have hmem_arg : ξ ∈ bdryArgmin ρ_b u_b x t :=
      hτx ▸ tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0.le t
    exact tauMin_eq_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0.le
      hmem_arg hseg fun h ↦ hq_hi.ne (Prod.ext_iff.mp h).2
  have hτz1 : tauMin ρ_b u_b z₁ (q : ℝ) = ξ := hτ_seg hx1_pos hp1.2
  have hτz2 : tauMin ρ_b u_b z₂ (q : ℝ) = ξ := hτ_seg (hx1_pos.trans hx12) hp2.2
  have hbL_le : bdryCharLeft ρ₀ u₀ ρ_b u_b ξ (q : ℝ) ≤ z₁ := by
    by_contra! hgt
    have hz1_mem := mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hξ0.trans hξq).le hz1_pos.le hgt
    exact absurd (hτz1 ▸ hz1_mem.2.2) (lt_irrefl ξ)
  have hbR_ge : z₂ ≤ bdryCharRight ρ₀ u₀ ρ_b u_b ξ (q : ℝ) := by
    by_contra! hlt
    have hz2_mem := mem_bdryUpperSet_of_bdryCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hξ0.trans hξq).le hlt
    rcases hz2_mem.2 with hFG | hτ
    · exact hp2_lt.not_gt hFG
    · exact absurd (hτz2 ▸ hτ) (lt_irrefl ξ)
  exact Set.mem_iUnion.mpr
    ⟨⟨q, hq_pos⟩, hz0, hξ0, ne_of_lt (hbL_le.trans_lt (hz12.trans_le hbR_ge))⟩

/-- Countability of the total exceptional set `S = exceptionalSet ρ₀ u₀ ρ_b u_b` (`lem:contcurves`).
-/
theorem countable_exceptionalSet : (exceptionalSet ρ₀ u₀ ρ_b u_b).Countable := by
  have hinit_sub : (⋃ t ∈ Set.Ioi (0 : ℝ), initExceptionalSetAt ρ₀ u₀ ρ_b u_b t) ⊆
      ⋃ n : ℕ, initExceptionalSetAt ρ₀ u₀ ρ_b u_b (1 / (n + 1 : ℝ)) := by
    intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, hpt⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Set.mem_Ioi.mp ht)
    exact Set.mem_iUnion.mpr ⟨n, initExceptionalSetAt_subset_of_le hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (by positivity) hn.le hpt⟩
  have hcnt_init : (⋃ t ∈ Set.Ioi (0 : ℝ), initExceptionalSetAt ρ₀ u₀ ρ_b u_b t).Countable :=
    (Set.countable_iUnion fun n : ℕ ↦ countable_initExceptionalSetAt hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (by positivity)).mono
        hinit_sub
  have hcnt_bdry : (⋃ t ∈ Set.Ioi (0 : ℝ), bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t).Countable := by
    rw [iUnion_bdryExceptionalSetAt_eq_iUnion_rat hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd]
    exact Set.countable_iUnion fun q : {q : ℚ // 0 < q} ↦ countable_bdryExceptionalSetAt
      hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (Rat.cast_pos.mpr q.2).le
  have heq : exceptionalSet ρ₀ u₀ ρ_b u_b =
      (⋃ t ∈ Set.Ioi (0 : ℝ), initExceptionalSetAt ρ₀ u₀ ρ_b u_b t) ∪
        (⋃ t ∈ Set.Ioi (0 : ℝ), bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t) := by
    ext p
    simp only [mem_exceptionalSet_iff, Set.mem_union, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨t, ht, h1⟩) (fun h2 ↦ Or.inr ⟨t, ht, h2⟩),
      fun h ↦ h.elim (fun ⟨t, ht, h1⟩ ↦ ⟨t, ht, Or.inl h1⟩)
        (fun ⟨t, ht, h2⟩ ↦ ⟨t, ht, Or.inr h2⟩)⟩
  rw [heq]
  exact hcnt_init.union hcnt_bdry

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem initCharLeft_eq_initCharRight_of_notMem {η t : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) :
    initCharLeft ρ₀ u₀ ρ_b u_b η t = initCharRight ρ₀ u₀ ρ_b u_b η t := by
  by_contra hne
  exact hnot (mem_exceptionalSet_iff.mpr ⟨t, ht, Or.inl ⟨rfl, hη, hne⟩⟩)

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
theorem bdryCharLeft_eq_bdryCharRight_of_notMem {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) :
    bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t = bdryCharRight ρ₀ u₀ ρ_b u_b ξ t := by
  by_contra hne
  exact hnot (mem_exceptionalSet_iff.mpr ⟨t, ht, Or.inr ⟨rfl, hξ, hne⟩⟩)

end CoreProperties

end Papers.arxiv_2104_10537

