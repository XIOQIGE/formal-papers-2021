module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

/-!
# Three-Phase Infeasibility Analysis (TPIA): Core Network and Least-Squares Definitions

Core definitions for Three-Phase Infeasibility Analysis (TPIA) on unbalanced three-phase AC
distribution networks:

1. **Three phases**: `ThreePhase`, `instInhabitedThreePhase`, `instFintypeThreePhase`,
   `ThreePhase.univ_eq`, `card_threePhase`, `ThreePhase.forall_iff`, `ThreePhase.exists_iff`,
   `ThreePhase.sum_eq`.
2. **Three-phase AC networks & ECF power flow**: `ACNetwork`, `voltageMagSq`,
   `IsNonvanishingVoltage`, `nonlinearCurrentReal`, `nonlinearCurrentImag`, `kclResidualReal`,
   `kclResidualImag`, `IsTPFSolution`, `IsPQTPFSolution`, and the non-vacuity witness
   `exists_nondegenerate_isPQTPFSolution_threePhase`.
3. **General TPIA formulation**: `IsGeneralTPIAFeasible`, `generalTPIAFeasibleSet`,
   `isGeneralTPIAFeasible_self`, `isMinOn_generalTPIAFeasibleSet_zero_iff`.
4. **Least-squares TPIA & Lagrangian**: `TPIAPrimal`, `TPIAPQPrimal`, `leastSquaresObj`,
   `leastSquaresObj_nonneg`, `leastSquaresObj_eq_zero_iff`, `leastSquaresObj_eq_piLp_norm_sq`,
   `IsL2TPIAFeasible`, `IsL2PQTPIAFeasible`, `leastSquaresNLP`, `leastSquaresPQNLP`,
   `leastSquaresLagrangian`, `leastSquaresNLP_lagrangian_eq`, `leastSquaresPQNLP_lagrangian_eq`.

## Main declarations

- `Papers.arxiv_2110_11244.ThreePhase`, `Papers.arxiv_2110_11244.ACNetwork`
- `Papers.arxiv_2110_11244.voltageMagSq`, `Papers.arxiv_2110_11244.IsNonvanishingVoltage`
- `Papers.arxiv_2110_11244.nonlinearCurrentReal`, `Papers.arxiv_2110_11244.nonlinearCurrentImag`
- `Papers.arxiv_2110_11244.kclResidualReal`, `Papers.arxiv_2110_11244.kclResidualImag`
- `Papers.arxiv_2110_11244.IsTPFSolution`, `Papers.arxiv_2110_11244.IsPQTPFSolution`
- `Papers.arxiv_2110_11244.IsGeneralTPIAFeasible`,
  `Papers.arxiv_2110_11244.generalTPIAFeasibleSet`
- `Papers.arxiv_2110_11244.TPIAPrimal`, `Papers.arxiv_2110_11244.TPIAPQPrimal`
- `Papers.arxiv_2110_11244.leastSquaresObj`, `Papers.arxiv_2110_11244.IsL2TPIAFeasible`
- `Papers.arxiv_2110_11244.IsL2PQTPIAFeasible`, `Papers.arxiv_2110_11244.leastSquaresNLP`
- `Papers.arxiv_2110_11244.leastSquaresPQNLP`, `Papers.arxiv_2110_11244.leastSquaresLagrangian`
- `Papers.arxiv_2110_11244.exists_nondegenerate_isPQTPFSolution_threePhase`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Background.tex` (line 19, ``–``):
  `ThreePhase`, `ACNetwork`, `voltageMagSq`, `IsNonvanishingVoltage`, `nonlinearCurrentReal`,
  `nonlinearCurrentImag`, `kclResidualReal`, `kclResidualImag`, `IsTPFSolution`, `IsPQTPFSolution`.
- `Methodology.tex` (``, lines 4–15):
  `IsGeneralTPIAFeasible`, `generalTPIAFeasibleSet`, `isGeneralTPIAFeasible_self`,
  `isMinOn_generalTPIAFeasibleSet_zero_iff`.
- `Methodology.tex` (``–``, ``):
  `TPIAPrimal`, `TPIAPQPrimal`, `leastSquaresObj`, `IsL2TPIAFeasible`, `IsL2PQTPIAFeasible`,
  `leastSquaresNLP`, `leastSquaresPQNLP`, `leastSquaresLagrangian`,
  `leastSquaresNLP_lagrangian_eq`, `leastSquaresPQNLP_lagrangian_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_11244

open Optimization
open scoped BigOperators Matrix

/-! ### 1. Three Electrical Phases -/

/-- The three electrical phases `A`, `B`, and `C` of a three-phase distribution network. -/
inductive ThreePhase : Type
  | A
  | B
  | C
  deriving DecidableEq, Repr

instance instInhabitedThreePhase : Inhabited ThreePhase := ⟨.A⟩

instance instFintypeThreePhase : Fintype ThreePhase where
  elems := {.A, .B, .C}
  complete x := by cases x <;> simp

/-- Explicit enumeration of `Finset.univ` on `ThreePhase`. -/
theorem ThreePhase.univ_eq : (Finset.univ : Finset ThreePhase) = {.A, .B, .C} := rfl

/-- `ThreePhase` has cardinality `3`. -/
theorem card_threePhase : Fintype.card ThreePhase = 3 := rfl

/-- Universal quantification over `ThreePhase` decomposed by phase. -/
@[simp] theorem ThreePhase.forall_iff (P : ThreePhase → Prop) :
    (∀ φ, P φ) ↔ P .A ∧ P .B ∧ P .C :=
  ⟨fun h ↦ ⟨h .A, h .B, h .C⟩, fun h φ ↦ by cases φ <;> simp [h]⟩

/-- Existential quantification over `ThreePhase` decomposed by phase. -/
@[simp] theorem ThreePhase.exists_iff (P : ThreePhase → Prop) :
    (∃ φ, P φ) ↔ P .A ∨ P .B ∨ P .C :=
  ⟨fun ⟨φ, hφ⟩ ↦ by cases φ <;> simp [hφ],
   fun h ↦ by rcases h with h | h | h <;> exact ⟨_, h⟩⟩

/-- Sum over `ThreePhase` expanded into phases `A`, `B`, and `C`. -/
theorem ThreePhase.sum_eq {M : Type*} [AddCommMonoid M] (f : ThreePhase → M) :
    (∑ φ, f φ) = f .A + f .B + f .C := by
  rw [← Finset.sum_coe_sort Finset.univ]
  change (∑ φ : ThreePhase, f φ) = _
  simp [ThreePhase.univ_eq, add_assoc]

/-! ### 2. Three-Phase AC Network and ECF Power-Flow Equations -/

/-- A three-phase AC distribution network indexed by `ι` (nodes and phases), carrying nodal
conductance `G`, susceptance `B`, active power `P`, and baseline PQ-bus reactive power `Q`. -/
@[ext]
structure ACNetwork (ι : Type*) where
  /-- Conductance matrix `G` (real part of the nodal admittance matrix `Y = G + j B`). -/
  conductance : Matrix ι ι ℝ
  /-- Susceptance matrix `B` (imaginary part of the nodal admittance matrix `Y = G + j B`). -/
  susceptance : Matrix ι ι ℝ
  /-- Active (real) power specification `P^Ω`. -/
  activePower : ι → ℝ
  /-- Baseline reactive power specification `Q^Ω` for PQ buses. -/
  reactivePower : ι → ℝ

/-- Componentwise squared voltage magnitude `(vR i)^2 + (vI i)^2`. -/
def voltageMagSq {ι : Type*} (vR vI : ι → ℝ) : ι → ℝ := fun i ↦ (vR i) ^ 2 + (vI i) ^ 2

/-- Definitional unfolding of `voltageMagSq`. -/
theorem voltageMagSq_def {ι : Type*} (vR vI : ι → ℝ) :
    voltageMagSq vR vI = fun i ↦ (vR i) ^ 2 + (vI i) ^ 2 := rfl

@[simp, grind =] theorem voltageMagSq_apply {ι : Type*} (vR vI : ι → ℝ) (i : ι) :
    voltageMagSq vR vI i = (vR i) ^ 2 + (vI i) ^ 2 := rfl

/-- Squared voltage magnitude is everywhere nonnegative. -/
theorem voltageMagSq_nonneg {ι : Type*} (vR vI : ι → ℝ) (i : ι) :
    0 ≤ voltageMagSq vR vI i :=
  add_nonneg (sq_nonneg (vR i)) (sq_nonneg (vI i))

/-- Regularity predicate asserting strictly positive squared voltage magnitude at every
bus/phase index so ECF nonlinear current division is well-defined. -/
def IsNonvanishingVoltage {ι : Type*} (vR vI : ι → ℝ) : Prop :=
  ∀ i, 0 < voltageMagSq vR vI i

/-- Definitional unfolding of `IsNonvanishingVoltage`. -/
theorem isNonvanishingVoltage_def {ι : Type*} (vR vI : ι → ℝ) :
    IsNonvanishingVoltage vR vI = ∀ i, 0 < voltageMagSq vR vI i := rfl

@[simp, grind =] theorem isNonvanishingVoltage_iff {ι : Type*} (vR vI : ι → ℝ) :
    IsNonvanishingVoltage vR vI ↔ ∀ i, 0 < voltageMagSq vR vI i := Iff.rfl

/-- Under `IsNonvanishingVoltage`, `voltageMagSq` never vanishes. -/
theorem IsNonvanishingVoltage.voltageMagSq_ne_zero {ι : Type*} {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) : voltageMagSq vR vI i ≠ 0 :=
  (hV i).ne'

/-- Equivalence between positive squared voltage magnitude and nonvanishing rectangular voltage
components at every index. -/
theorem isNonvanishingVoltage_iff_ne_zero {ι : Type*} (vR vI : ι → ℝ) :
    IsNonvanishingVoltage vR vI ↔ ∀ i, vR i ≠ 0 ∨ vI i ≠ 0 := by
  refine forall_congr' fun i ↦ ?_
  rw [voltageMagSq_apply]
  constructor
  · intro h
    by_contra h0
    push Not at h0
    simp [h0.1, h0.2] at h
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

/-- Real nonlinear load/generator current injection `(p * vR + q * vI) / (vR^2 + vI^2)`. -/
noncomputable def nonlinearCurrentReal {ι : Type*} (p vR vI q : ι → ℝ) : ι → ℝ :=
  fun i ↦ (p i * vR i + q i * vI i) / voltageMagSq vR vI i

/-- Definitional unfolding of `nonlinearCurrentReal`. -/
theorem nonlinearCurrentReal_def {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentReal p vR vI q =
      fun i ↦ (p i * vR i + q i * vI i) / voltageMagSq vR vI i := rfl

@[simp, grind =] theorem nonlinearCurrentReal_apply {ι : Type*} (p vR vI q : ι → ℝ) (i : ι) :
    nonlinearCurrentReal p vR vI q i = (p i * vR i + q i * vI i) / voltageMagSq vR vI i := rfl

/-- Vector Hadamard-division identity for `nonlinearCurrentReal`. -/
theorem nonlinearCurrentReal_eq_div {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentReal p vR vI q = (p * vR + q * vI) / voltageMagSq vR vI := rfl

/-- Imaginary nonlinear load/generator current injection `(p * vI - q * vR) / (vR^2 + vI^2)`. -/
noncomputable def nonlinearCurrentImag {ι : Type*} (p vR vI q : ι → ℝ) : ι → ℝ :=
  fun i ↦ (p i * vI i - q i * vR i) / voltageMagSq vR vI i

/-- Definitional unfolding of `nonlinearCurrentImag`. -/
theorem nonlinearCurrentImag_def {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentImag p vR vI q =
      fun i ↦ (p i * vI i - q i * vR i) / voltageMagSq vR vI i := rfl

@[simp, grind =] theorem nonlinearCurrentImag_apply {ι : Type*} (p vR vI q : ι → ℝ) (i : ι) :
    nonlinearCurrentImag p vR vI q i = (p i * vI i - q i * vR i) / voltageMagSq vR vI i := rfl

/-- Vector Hadamard-division identity for `nonlinearCurrentImag`. -/
theorem nonlinearCurrentImag_eq_div {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentImag p vR vI q = (p * vI - q * vR) / voltageMagSq vR vI := rfl

/-- Real KCL residual vector `G *ᵥ vR - B *ᵥ vI + I_R^NL(vR, vI, q)`. -/
noncomputable def kclResidualReal {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (vR vI q : ι → ℝ) : ι → ℝ :=
  net.conductance *ᵥ vR - net.susceptance *ᵥ vI + nonlinearCurrentReal net.activePower vR vI q

/-- Definitional unfolding of `kclResidualReal`. -/
theorem kclResidualReal_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    kclResidualReal net vR vI q =
      net.conductance *ᵥ vR - net.susceptance *ᵥ vI +
        nonlinearCurrentReal net.activePower vR vI q := rfl

@[simp, grind =] theorem kclResidualReal_apply {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (vR vI q : ι → ℝ) (i : ι) :
    kclResidualReal net vR vI q i =
      (net.conductance *ᵥ vR) i - (net.susceptance *ᵥ vI) i +
        nonlinearCurrentReal net.activePower vR vI q i := rfl

/-- Imaginary KCL residual vector `B *ᵥ vR + G *ᵥ vI + I_I^NL(vR, vI, q)`. -/
noncomputable def kclResidualImag {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (vR vI q : ι → ℝ) : ι → ℝ :=
  net.susceptance *ᵥ vR + net.conductance *ᵥ vI + nonlinearCurrentImag net.activePower vR vI q

/-- Definitional unfolding of `kclResidualImag`. -/
theorem kclResidualImag_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    kclResidualImag net vR vI q =
      net.susceptance *ᵥ vR + net.conductance *ᵥ vI +
        nonlinearCurrentImag net.activePower vR vI q := rfl

@[simp, grind =] theorem kclResidualImag_apply {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (vR vI q : ι → ℝ) (i : ι) :
    kclResidualImag net vR vI q i =
      (net.susceptance *ᵥ vR) i + (net.conductance *ᵥ vI) i +
        nonlinearCurrentImag net.activePower vR vI q i := rfl

/-- Three-phase power flow (TPF) solution predicate for `(vR, vI, q)`: nonvanishing voltage
magnitudes and zero real and imaginary KCL residuals. -/
def IsTPFSolution {ι : Type*} [Fintype ι] (net : ACNetwork ι) (vR vI q : ι → ℝ) : Prop :=
  IsNonvanishingVoltage vR vI ∧ kclResidualReal net vR vI q = 0 ∧ kclResidualImag net vR vI q = 0

/-- Definitional unfolding of `IsTPFSolution`. -/
theorem isTPFSolution_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    IsTPFSolution net vR vI q =
      (IsNonvanishingVoltage vR vI ∧
        kclResidualReal net vR vI q = 0 ∧ kclResidualImag net vR vI q = 0) := rfl

@[simp, grind =] theorem isTPFSolution_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (vR vI q : ι → ℝ) :
    IsTPFSolution net vR vI q ↔
      IsNonvanishingVoltage vR vI ∧
        kclResidualReal net vR vI q = 0 ∧ kclResidualImag net vR vI q = 0 := Iff.rfl

/-- PQ-bus three-phase power flow solution predicate, fixing `q = net.reactivePower`. -/
def IsPQTPFSolution {ι : Type*} [Fintype ι] (net : ACNetwork ι) (vR vI : ι → ℝ) : Prop :=
  IsTPFSolution net vR vI net.reactivePower

/-- Definitional unfolding of `IsPQTPFSolution`. -/
theorem isPQTPFSolution_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI = IsTPFSolution net vR vI net.reactivePower := rfl

@[simp, grind =] theorem isPQTPFSolution_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI ↔ IsTPFSolution net vR vI net.reactivePower := Iff.rfl

/-! ### 3. General TPIA Formulation -/

/-- Feasibility predicate `H x - iF = 0` for the abstract TPIA constraint with slack currents
`iF`. -/
def IsGeneralTPIAFeasible {X ι : Type*} (H : X → ι → ℝ) (x : X) (iF : ι → ℝ) : Prop :=
  H x - iF = 0

/-- Definitional unfolding of `IsGeneralTPIAFeasible`. -/
theorem isGeneralTPIAFeasible_def {X ι : Type*} (H : X → ι → ℝ) (x : X) (iF : ι → ℝ) :
    IsGeneralTPIAFeasible H x iF = (H x - iF = 0) := rfl

@[simp, grind =] theorem isGeneralTPIAFeasible_iff {X ι : Type*} (H : X → ι → ℝ) (x : X)
    (iF : ι → ℝ) : IsGeneralTPIAFeasible H x iF ↔ H x - iF = 0 := Iff.rfl

/-- Feasible set `{ (x, iF) | H x - iF = 0 }` for the general TPIA formulation. -/
def generalTPIAFeasibleSet {X ι : Type*} (H : X → ι → ℝ) : Set (X × (ι → ℝ)) :=
  {p | IsGeneralTPIAFeasible H p.1 p.2}

/-- Definitional unfolding of `generalTPIAFeasibleSet`. -/
theorem generalTPIAFeasibleSet_def {X ι : Type*} (H : X → ι → ℝ) :
    generalTPIAFeasibleSet H = {p | IsGeneralTPIAFeasible H p.1 p.2} := rfl

@[simp, grind =] theorem mem_generalTPIAFeasibleSet_iff {X ι : Type*} (H : X → ι → ℝ)
    (p : X × (ι → ℝ)) : p ∈ generalTPIAFeasibleSet H ↔ IsGeneralTPIAFeasible H p.1 p.2 :=
  Iff.rfl

/-- Every state `x` becomes TPIA-feasible upon choosing slack current `iF = H x`. -/
theorem isGeneralTPIAFeasible_self {X ι : Type*} (H : X → ι → ℝ) (x : X) :
    IsGeneralTPIAFeasible H x (H x) :=
  sub_self (H x)

/-- Exact zero-slack characterization: for any nonnegative objective `G` vanishing at `0`, `(x, 0)`
is feasible and globally minimizes `G` on `generalTPIAFeasibleSet H` iff `H x = 0`. -/
theorem isMinOn_generalTPIAFeasibleSet_zero_iff {X ι : Type*} (H : X → ι → ℝ)
    (G : (ι → ℝ) → ℝ) (hG0 : G 0 = 0) (hGnonneg : ∀ iF, 0 ≤ G iF) (x : X) :
    ((x, 0) ∈ generalTPIAFeasibleSet H ∧
      IsMinOn (fun p ↦ G p.2) (generalTPIAFeasibleSet H) (x, 0)) ↔ H x = 0 := by
  constructor
  · rintro ⟨hmem, _⟩
    simpa [mem_generalTPIAFeasibleSet_iff, isGeneralTPIAFeasible_iff] using hmem
  · intro hx
    refine ⟨by simp [hx], fun p _ ↦ ?_⟩
    change G 0 ≤ G p.2
    rw [hG0]
    exact hGnonneg p.2

/-! ### 4. Least-Squares TPIA Formulation and Lagrangian -/

/-- Primal variable space `(ifR, ifI, vR, vI, q)` for general TPIA formulations. -/
abbrev TPIAPrimal (ι : Type*) :=
  (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

/-- Primal variable space `(ifR, ifI, vR, vI)` for PQ-bus TPIA formulations. -/
abbrev TPIAPQPrimal (ι : Type*) :=
  (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

/-- Least-squares objective `(1 / 2) * ∑ i, (ifR i)^2 + (1 / 2) * ∑ i, (ifI i)^2`. -/
noncomputable def leastSquaresObj {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (ifR i) ^ 2) + (1 / 2 : ℝ) * (∑ i, (ifI i) ^ 2)

/-- Definitional unfolding of `leastSquaresObj`. -/
theorem leastSquaresObj_def {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    leastSquaresObj ifR ifI =
      (1 / 2 : ℝ) * (∑ i, (ifR i) ^ 2) + (1 / 2 : ℝ) * (∑ i, (ifI i) ^ 2) := rfl

/-- The least-squares objective is everywhere nonnegative. -/
theorem leastSquaresObj_nonneg {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    0 ≤ leastSquaresObj ifR ifI := by
  rw [leastSquaresObj_def]
  positivity

/-- The least-squares objective vanishes iff both slack current vectors vanish. -/
theorem leastSquaresObj_eq_zero_iff {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    leastSquaresObj ifR ifI = 0 ↔ ifR = 0 ∧ ifI = 0 := by
  rw [leastSquaresObj_def]
  have hR : 0 ≤ (1 / 2 : ℝ) * ∑ i, (ifR i) ^ 2 := by positivity
  have hI : 0 ≤ (1 / 2 : ℝ) * ∑ i, (ifI i) ^ 2 := by positivity
  constructor
  · intro h
    have hR0 : (1 / 2 : ℝ) * ∑ i, (ifR i) ^ 2 = 0 := by linarith
    have hI0 : (1 / 2 : ℝ) * ∑ i, (ifI i) ^ 2 = 0 := by linarith
    have hsumR : ∑ i, (ifR i) ^ 2 = 0 := by linarith
    have hsumI : ∑ i, (ifI i) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (ifR i))] at hsumR
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (ifI i))] at hsumI
    exact ⟨funext fun i ↦ sq_eq_zero_iff.1 (hsumR i (Finset.mem_univ i)),
      funext fun i ↦ sq_eq_zero_iff.1 (hsumI i (Finset.mem_univ i))⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Bridge expressing `leastSquaresObj` via squared Euclidean `PiLp 2` (`EuclideanSpace`) norms. -/
theorem leastSquaresObj_eq_piLp_norm_sq {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    leastSquaresObj ifR ifI =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 ifR‖ ^ 2 + (1 / 2 : ℝ) * ‖WithLp.toLp 2 ifI‖ ^ 2 := by
  rw [leastSquaresObj_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Primal feasibility predicate for the variable-`Q` TPIA KCL constraints with nonvanishing
voltage magnitudes. -/
def IsL2TPIAFeasible {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q : ι → ℝ) : Prop :=
  IsNonvanishingVoltage vR vI ∧
    kclResidualReal net vR vI q - ifR = 0 ∧
    kclResidualImag net vR vI q - ifI = 0

/-- Definitional unfolding of `IsL2TPIAFeasible`. -/
theorem isL2TPIAFeasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q : ι → ℝ) :
    IsL2TPIAFeasible net ifR ifI vR vI q =
      (IsNonvanishingVoltage vR vI ∧
        kclResidualReal net vR vI q - ifR = 0 ∧
        kclResidualImag net vR vI q - ifI = 0) := rfl

@[simp, grind =] theorem isL2TPIAFeasible_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q : ι → ℝ) :
    IsL2TPIAFeasible net ifR ifI vR vI q ↔
      IsNonvanishingVoltage vR vI ∧
        kclResidualReal net vR vI q - ifR = 0 ∧
        kclResidualImag net vR vI q - ifI = 0 := Iff.rfl

/-- PQ-bus primal feasibility predicate for TPIA with `q = net.reactivePower`. -/
def IsL2PQTPIAFeasible {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI : ι → ℝ) : Prop :=
  IsL2TPIAFeasible net ifR ifI vR vI net.reactivePower

/-- Definitional unfolding of `IsL2PQTPIAFeasible`. -/
theorem isL2PQTPIAFeasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI : ι → ℝ) :
    IsL2PQTPIAFeasible net ifR ifI vR vI =
      IsL2TPIAFeasible net ifR ifI vR vI net.reactivePower := rfl

@[simp, grind =] theorem isL2PQTPIAFeasible_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI : ι → ℝ) :
    IsL2PQTPIAFeasible net ifR ifI vR vI ↔
      IsL2TPIAFeasible net ifR ifI vR vI net.reactivePower := Iff.rfl

/-- Smooth `NonlinearProgram` encoding the least-squares TPIA problem. -/
noncomputable def leastSquaresNLP {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    NonlinearProgram (TPIAPrimal ι) (ι ⊕ ι) Empty where
  obj x := leastSquaresObj x.1 x.2.1
  eqCon c x := match c with
    | .inl i => kclResidualReal net x.2.2.1 x.2.2.2.1 x.2.2.2.2 i - x.1 i
    | .inr i => kclResidualImag net x.2.2.1 x.2.2.2.1 x.2.2.2.2 i - x.2.1 i
  ineqCon j _ := Empty.elim j

/-- Definitional unfolding of `leastSquaresNLP`. -/
theorem leastSquaresNLP_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    leastSquaresNLP net =
      { obj := fun x ↦ leastSquaresObj x.1 x.2.1
        eqCon := fun c x ↦ match c with
          | .inl i => kclResidualReal net x.2.2.1 x.2.2.2.1 x.2.2.2.2 i - x.1 i
          | .inr i => kclResidualImag net x.2.2.1 x.2.2.2.1 x.2.2.2.2 i - x.2.1 i
        ineqCon := fun j _ ↦ Empty.elim j } := rfl

@[simp, grind =] theorem leastSquaresNLP_obj {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPrimal ι) :
    (leastSquaresNLP net).obj x = leastSquaresObj x.1 x.2.1 := rfl

@[simp, grind =] theorem leastSquaresNLP_eqCon_inl {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPrimal ι) (i : ι) :
    (leastSquaresNLP net).eqCon (.inl i) x =
      kclResidualReal net x.2.2.1 x.2.2.2.1 x.2.2.2.2 i - x.1 i := rfl

@[simp, grind =] theorem leastSquaresNLP_eqCon_inr {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPrimal ι) (i : ι) :
    (leastSquaresNLP net).eqCon (.inr i) x =
      kclResidualImag net x.2.2.1 x.2.2.2.1 x.2.2.2.2 i - x.2.1 i := rfl

@[simp, grind =] theorem leastSquaresNLP_ineqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (j : Empty) (x : TPIAPrimal ι) :
    (leastSquaresNLP net).ineqCon j x = Empty.elim j := rfl

/-- Under `IsNonvanishingVoltage`, `IsL2TPIAFeasible` coincides with feasibility of
`leastSquaresNLP`. -/
theorem isL2TPIAFeasible_iff_leastSquaresNLP_isFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2TPIAFeasible net ifR ifI vR vI q ↔
      (leastSquaresNLP net).IsFeasible (ifR, ifI, vR, vI, q) := by
  simp only [isL2TPIAFeasible_iff, NonlinearProgram.isFeasible_iff, Sum.forall,
    leastSquaresNLP_eqCon_inl, leastSquaresNLP_eqCon_inr, IsEmpty.forall_iff, and_true,
    hV, true_and]
  constructor
  · rintro ⟨hR, hI⟩
    exact ⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i⟩
  · rintro ⟨hR, hI⟩
    exact ⟨funext hR, funext hI⟩

/-- Smooth `NonlinearProgram` encoding the PQ-bus least-squares TPIA problem. -/
noncomputable def leastSquaresPQNLP {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    NonlinearProgram (TPIAPQPrimal ι) (ι ⊕ ι) Empty where
  obj x := leastSquaresObj x.1 x.2.1
  eqCon c x := match c with
    | .inl i => kclResidualReal net x.2.2.1 x.2.2.2 net.reactivePower i - x.1 i
    | .inr i => kclResidualImag net x.2.2.1 x.2.2.2 net.reactivePower i - x.2.1 i
  ineqCon j _ := Empty.elim j

/-- Definitional unfolding of `leastSquaresPQNLP`. -/
theorem leastSquaresPQNLP_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    leastSquaresPQNLP net =
      { obj := fun x ↦ leastSquaresObj x.1 x.2.1
        eqCon := fun c x ↦ match c with
          | .inl i => kclResidualReal net x.2.2.1 x.2.2.2 net.reactivePower i - x.1 i
          | .inr i => kclResidualImag net x.2.2.1 x.2.2.2 net.reactivePower i - x.2.1 i
        ineqCon := fun j _ ↦ Empty.elim j } := rfl

@[simp, grind =] theorem leastSquaresPQNLP_obj {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPQPrimal ι) :
    (leastSquaresPQNLP net).obj x = leastSquaresObj x.1 x.2.1 := rfl

@[simp, grind =] theorem leastSquaresPQNLP_eqCon_inl {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPQPrimal ι) (i : ι) :
    (leastSquaresPQNLP net).eqCon (.inl i) x =
      kclResidualReal net x.2.2.1 x.2.2.2 net.reactivePower i - x.1 i := rfl

@[simp, grind =] theorem leastSquaresPQNLP_eqCon_inr {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPQPrimal ι) (i : ι) :
    (leastSquaresPQNLP net).eqCon (.inr i) x =
      kclResidualImag net x.2.2.1 x.2.2.2 net.reactivePower i - x.2.1 i := rfl

@[simp, grind =] theorem leastSquaresPQNLP_ineqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (j : Empty) (x : TPIAPQPrimal ι) :
    (leastSquaresPQNLP net).ineqCon j x = Empty.elim j := rfl

/-- Under `IsNonvanishingVoltage`, `IsL2PQTPIAFeasible` coincides with feasibility of
`leastSquaresPQNLP`. -/
theorem isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2PQTPIAFeasible net ifR ifI vR vI ↔
      (leastSquaresPQNLP net).IsFeasible (ifR, ifI, vR, vI) := by
  simp only [isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff, NonlinearProgram.isFeasible_iff,
    Sum.forall, leastSquaresPQNLP_eqCon_inl, leastSquaresPQNLP_eqCon_inr, IsEmpty.forall_iff,
    and_true, hV, true_and]
  constructor
  · rintro ⟨hR, hI⟩
    exact ⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i⟩
  · rintro ⟨hR, hI⟩
    exact ⟨funext hR, funext hI⟩

/-- Least-squares TPIA Lagrangian with equality multipliers `(lamR, lamI)`. -/
noncomputable def leastSquaresLagrangian {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI : ι → ℝ) : ℝ :=
  leastSquaresObj ifR ifI +
    lamR ⬝ᵥ (kclResidualReal net vR vI q - ifR) +
    lamI ⬝ᵥ (kclResidualImag net vR vI q - ifI)

/-- Definitional unfolding of `leastSquaresLagrangian`. -/
theorem leastSquaresLagrangian_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI : ι → ℝ) :
    leastSquaresLagrangian net ifR ifI vR vI q lamR lamI =
      leastSquaresObj ifR ifI +
        lamR ⬝ᵥ (kclResidualReal net vR vI q - ifR) +
        lamI ⬝ᵥ (kclResidualImag net vR vI q - ifI) := rfl

@[simp, grind =] theorem leastSquaresLagrangian_apply {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI : ι → ℝ) :
    leastSquaresLagrangian net ifR ifI vR vI q lamR lamI =
      leastSquaresObj ifR ifI +
        lamR ⬝ᵥ (kclResidualReal net vR vI q - ifR) +
        lamI ⬝ᵥ (kclResidualImag net vR vI q - ifI) := rfl

/-- Exact sign bridge between `(leastSquaresNLP net).lagrangian` and `leastSquaresLagrangian`. -/
theorem leastSquaresNLP_lagrangian_eq {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI : ι → ℝ) :
    (leastSquaresNLP net).lagrangian (ifR, ifI, vR, vI, q)
        (Sum.elim (-lamR) (-lamI)) Empty.elim =
      leastSquaresLagrangian net ifR ifI vR vI q lamR lamI := by
  simp only [NonlinearProgram.lagrangian_apply, leastSquaresNLP_obj, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, leastSquaresNLP_eqCon_inl, leastSquaresNLP_eqCon_inr,
    Fintype.sum_empty, sub_zero, leastSquaresLagrangian_apply, dotProduct, Pi.neg_apply,
    Pi.sub_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Exact sign bridge between `(leastSquaresPQNLP net).lagrangian` and
`leastSquaresLagrangian`. -/
theorem leastSquaresPQNLP_lagrangian_eq {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI lamR lamI : ι → ℝ) :
    (leastSquaresPQNLP net).lagrangian (ifR, ifI, vR, vI)
        (Sum.elim (-lamR) (-lamI)) Empty.elim =
      leastSquaresLagrangian net ifR ifI vR vI net.reactivePower lamR lamI := by
  simp only [NonlinearProgram.lagrangian_apply, leastSquaresPQNLP_obj, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, leastSquaresPQNLP_eqCon_inl, leastSquaresPQNLP_eqCon_inr,
    Fintype.sum_empty, sub_zero, leastSquaresLagrangian_apply, dotProduct, Pi.neg_apply,
    Pi.sub_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Non-vacuity witness on `ThreePhase`: a coupled, unbalanced three-phase `ACNetwork` with
nonzero conductance, susceptance, active power, and reactive power admitting an exact PQ-bus TPF
solution. -/
theorem exists_nondegenerate_isPQTPFSolution_threePhase :
    ∃ (net : ACNetwork ThreePhase) (vR vI : ThreePhase → ℝ),
      net.conductance ≠ 0 ∧ net.susceptance ≠ 0 ∧
      net.activePower ≠ 0 ∧ net.reactivePower ≠ 0 ∧
      IsPQTPFSolution net vR vI := by
  let net : ACNetwork ThreePhase :=
    { conductance := Matrix.diagonal fun φ ↦ match φ with | .A => 2 | .B => 3 | .C => 4
      susceptance := Matrix.diagonal fun φ ↦ match φ with | .A => -1 | .B => -2 | .C => -3
      activePower := fun φ ↦ match φ with | .A => -2 | .B => -3 | .C => -4
      reactivePower := fun φ ↦ match φ with | .A => -1 | .B => -2 | .C => -3 }
  refine ⟨net, fun _ ↦ 1, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hA := congr_fun (congr_fun h .A) .A
    norm_num [net] at hA
  · intro h
    have hA := congr_fun (congr_fun h .A) .A
    norm_num [net] at hA
  · intro h
    have hA := congr_fun h .A
    norm_num [net] at hA
  · intro h
    have hA := congr_fun h .A
    norm_num [net] at hA
  · refine ⟨fun _ ↦ by norm_num, ?_, ?_⟩
    · ext φ
      cases φ <;> simp [net, Matrix.mulVec_diagonal]
    · ext φ
      cases φ <;> simp [net, Matrix.mulVec_diagonal]

end Papers.arxiv_2110_11244
