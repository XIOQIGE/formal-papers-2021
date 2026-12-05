module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Chen, Jean-Bernard Lasserre, Victor
   Magron, and Edouard Pauwels, "Semialgebraic Representation of Monotone Deep Equilibrium Models
   and Applications to Certification", arXiv:2106.01453 (v1), https://arxiv.org/abs/2106.01453.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial Optimization Problems, Putinar's Certificate, and Shor's Relaxation

This module formalizes Section 2 (`POP and Putinar's positivity certificate`) and the
Shor-relaxation matrix dimension formula from Table 1 of Tong Chen, Jean-Bernard Lasserre, Victor
Magron, and Edouard Pauwels, *Semialgebraic Representation of Monotone Deep Equilibrium Models and
Applications to Certification* (`arXiv:2106.01453v1`):

1. **Polynomial Optimization Problems (`\eqref{pcop}`, `\eqref{pop}`)**:
   `MonDEQ.PolynomialOpt`, basic closed feasible locus `feasibleSet`, optimal value `optVal`, and
   the epigraph equivalence `optVal_eq_sInf_upperBounds` / `optVal_eq_sInf_sub_nonneg`.
2. **Order-$d$ Putinar Certificate (`\eqref{putinar}`) and Lasserre Relaxation (`\eqref{pop-d}`)**:
   constraint half-degree ceiling `ceilHalfDeg`, `IsPutinarCert`, relaxation value `lasserreVal`,
   weak duality (`optVal_le_of_isPutinarCert`, `optVal_le_lasserreVal`), and monotonicity
   (`lasserreVal_antitone`).
3. **Asymptotic Putinar–Lasserre Convergence**:
   under `[Finite σ] [Fintype ι]`, feasibility, and Archimedeanness of the constraint quadratic
   module, `P.feasibleSet` is compact (`isCompact_feasibleSet_of_isArchimedean`) and
   `P.lasserreVal` converges to `P.optVal` (`tendsto_lasserreVal_of_isArchimedean`).
4. **Shor Relaxation (`d = 1`), Gram Matrices, and Degree-1 Uniqueness**:
   `isBoundedDegreeSOS_zero_iff`, Gram-matrix SDP reformulations (`isPutinarCert_one_iff_gram` and
   `isPutinarCert_one_iff_gram_of_ceilHalfDeg_eq_one`), exact coefficient and uniqueness formulas
   for symmetric degree-1 Gram matrices (`gramPoly_one_coeff_eq`,
   `gramPoly_one_injective_of_isSymm`), the Shor PSD matrix dimension `1 + n`
   (`card_boundedDegreeIndex_one`), and a 2D unit-disk maximizing witness (`unitDiskLinearPOP`).

## Main declarations

- `MonDEQ.PolynomialOpt`, `MonDEQ.PolynomialOpt.feasibleSet`, `MonDEQ.PolynomialOpt.optVal`,
  `MonDEQ.PolynomialOpt.eval_le_optVal`, `MonDEQ.PolynomialOpt.optVal_eq_sInf_upperBounds`,
  `MonDEQ.PolynomialOpt.optVal_eq_sInf_sub_nonneg`.
- `MonDEQ.ceilHalfDeg`, `MonDEQ.totalDegree_le_two_mul_ceilHalfDeg`, `MonDEQ.ceilHalfDeg_le_iff`,
  `MonDEQ.PolynomialOpt.IsPutinarCert`, `MonDEQ.PolynomialOpt.IsPutinarCert.mono`,
  `MonDEQ.PolynomialOpt.IsPutinarCert.mono_lam`, `MonDEQ.PolynomialOpt.lasserreVal`,
  `MonDEQ.PolynomialOpt.optVal_le_of_isPutinarCert`,
  `MonDEQ.PolynomialOpt.optVal_le_lasserreVal`, `MonDEQ.PolynomialOpt.lasserreVal_antitone`.
- `MonDEQ.mem_quadraticModuleClosure_range_iff`,
  `MonDEQ.PolynomialOpt.isCompact_feasibleSet_of_isArchimedean`,
  `MonDEQ.PolynomialOpt.tendsto_lasserreVal_of_isArchimedean`.
- `MonDEQ.isBoundedDegreeSOS_zero_iff`,
  `MonDEQ.PolynomialOpt.isPutinarCert_one_iff_gram`,
  `MonDEQ.PolynomialOpt.isPutinarCert_one_iff_gram_of_ceilHalfDeg_eq_one`,
  `MonDEQ.gramPoly_one_coeff_eq`, `MonDEQ.gramPoly_one_injective_of_isSymm`,
  `MonDEQ.card_boundedDegreeIndex_one_eq`, `MonDEQ.card_boundedDegreeIndex_one`.
- `MonDEQ.unitDiskLinearPOP`, `MonDEQ.optVal_unitDiskLinearPOP`,
  `MonDEQ.isPutinarCert_unitDiskLinearPOP`, `MonDEQ.lasserreVal_unitDiskLinearPOP`,
  `MonDEQ.isArchimedeanQuadraticModule_unitDiskLinearPOP`,
  `MonDEQ.not_isPutinarCert_unitDiskLinearPOP_order_zero`,
  `MonDEQ.not_isPutinarCert_unitDiskLinearPOP_zero_lam`,
  `MonDEQ.constNegOne_putinarCert_not_gram`.

## Source correspondence

Corresponds to `monDEQ.tex` (`arXiv:2106.01453v1`):
- Section 2, `\eqref{pcop}` and `\eqref{pop}` (lines 118–127):
  `MonDEQ.PolynomialOpt`, `MonDEQ.PolynomialOpt.feasibleSet`, `MonDEQ.PolynomialOpt.optVal`,
  `MonDEQ.PolynomialOpt.optVal_eq_sInf_upperBounds`,
  `MonDEQ.PolynomialOpt.optVal_eq_sInf_sub_nonneg`.
- Section 2, `\eqref{putinar}` and `\eqref{pop-d}` (lines 128–137):
  `MonDEQ.ceilHalfDeg`, `MonDEQ.PolynomialOpt.IsPutinarCert`, `MonDEQ.PolynomialOpt.lasserreVal`,
  `MonDEQ.PolynomialOpt.optVal_le_of_isPutinarCert`,
  `MonDEQ.PolynomialOpt.optVal_le_lasserreVal`, `MonDEQ.PolynomialOpt.lasserreVal_antitone`.
- Section 2, asymptotic convergence and Gram-matrix SDP equivalence (lines 138–141):
  `MonDEQ.PolynomialOpt.tendsto_lasserreVal_of_isArchimedean`,
  `MonDEQ.PolynomialOpt.isPutinarCert_one_iff_gram`,
  `MonDEQ.PolynomialOpt.isPutinarCert_one_iff_gram_of_ceilHalfDeg_eq_one`,
  `MonDEQ.gramPoly_one_coeff_eq`, `MonDEQ.gramPoly_one_injective_of_isSymm`.
- Section 3.4, Table 1 (lines 225–237), Shor PSD matrix dimension `1 + n`:
  `MonDEQ.card_boundedDegreeIndex_one_eq`, `MonDEQ.card_boundedDegreeIndex_one`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Papers.arxiv_2106_01453.MonDEQ

/-! ### Polynomial optimization problems (`\eqref{pcop}` and `\eqref{pop}`) -/

/-- A polynomial optimization problem (POP) maximizing `obj : MvPolynomial σ ℝ` over the basic
closed semialgebraic locus where `0 ≤ eval x (constraints i)` for every `i : ι`. -/
@[ext] structure PolynomialOpt (σ : Type*) (ι : Type*) where
  /-- Objective polynomial `f` to maximize. -/
  obj : MvPolynomial σ ℝ
  /-- Indexed family of inequality constraint polynomials `g_i ≥ 0`. -/
  constraints : ι → MvPolynomial σ ℝ

namespace PolynomialOpt

section Basic

variable {σ ι : Type*}

/-- The basic closed semialgebraic feasible locus `{x : σ → ℝ | ∀ i, 0 ≤ eval x (P.constraints i)}`
of a polynomial optimization problem `P`. -/
def feasibleSet (P : PolynomialOpt σ ι) : Set (σ → ℝ) :=
  MvPolynomial.basicClosedSet (Set.range P.constraints)

/-- Definitional formula for `MonDEQ.PolynomialOpt.feasibleSet`. -/
theorem feasibleSet_def (P : PolynomialOpt σ ι) :
    P.feasibleSet = MvPolynomial.basicClosedSet (Set.range P.constraints) := rfl

/-- Pointwise membership characterization of `MonDEQ.PolynomialOpt.feasibleSet`. -/
@[simp, grind =] theorem mem_feasibleSet_iff {P : PolynomialOpt σ ι} {x : σ → ℝ} :
    x ∈ P.feasibleSet ↔ ∀ i : ι, 0 ≤ MvPolynomial.eval x (P.constraints i) := by
  rw [feasibleSet_def, MvPolynomial.mem_basicClosedSet_iff]
  exact ⟨fun h i ↦ h _ (Set.mem_range_self i), fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- The feasible set `P.feasibleSet` of any polynomial optimization problem is closed in `σ → ℝ`.
-/
theorem isClosed_feasibleSet (P : PolynomialOpt σ ι) : IsClosed P.feasibleSet :=
  MvPolynomial.isClosed_basicClosedSet (Set.range P.constraints)

/-- The optimal value `ρ = sSup {eval x P.obj | x ∈ P.feasibleSet}` of `P` in `\eqref{pcop}`. -/
noncomputable def optVal (P : PolynomialOpt σ ι) : ℝ :=
  sSup ((fun x ↦ MvPolynomial.eval x P.obj) '' P.feasibleSet)

/-- Definitional formula for `MonDEQ.PolynomialOpt.optVal`. -/
theorem optVal_def (P : PolynomialOpt σ ι) :
    P.optVal = sSup ((fun x ↦ MvPolynomial.eval x P.obj) '' P.feasibleSet) := rfl

/-- When the objective is bounded above on `P.feasibleSet`, every feasible evaluation is bounded
above by `P.optVal`. -/
theorem eval_le_optVal {P : PolynomialOpt σ ι}
    (hbdd : BddAbove ((fun x ↦ MvPolynomial.eval x P.obj) '' P.feasibleSet))
    {x : σ → ℝ} (hx : x ∈ P.feasibleSet) :
    MvPolynomial.eval x P.obj ≤ P.optVal := by
  rw [optVal_def]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Epigraph reformulation `\eqref{pop}`: when `P.feasibleSet` is nonempty and the objective is
bounded above on `P.feasibleSet`, `P.optVal` equals the infimum of all global upper bounds
`lam : ℝ` satisfying `eval x P.obj ≤ lam` on `P.feasibleSet`. -/
theorem optVal_eq_sInf_upperBounds (P : PolynomialOpt σ ι)
    (hfeas : P.feasibleSet.Nonempty)
    (hbdd : BddAbove ((fun x ↦ MvPolynomial.eval x P.obj) '' P.feasibleSet)) :
    P.optVal = sInf {lam : ℝ | ∀ x ∈ P.feasibleSet, MvPolynomial.eval x P.obj ≤ lam} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := hbdd
    have hne : {lam : ℝ | ∀ x ∈ P.feasibleSet, MvPolynomial.eval x P.obj ≤ lam}.Nonempty :=
      ⟨u, fun x hx ↦ hu ⟨x, hx, rfl⟩⟩
    refine le_csInf hne fun lam hlam ↦ ?_
    rw [optVal_def]
    refine csSup_le (hfeas.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hlam x hx
  · obtain ⟨x₀, hx₀⟩ := hfeas
    have hbb : BddBelow {lam : ℝ | ∀ x ∈ P.feasibleSet, MvPolynomial.eval x P.obj ≤ lam} :=
      ⟨MvPolynomial.eval x₀ P.obj, fun _ hlam ↦ hlam x₀ hx₀⟩
    exact csInf_le hbb fun _ hx ↦ eval_le_optVal hbdd hx

/-- Equivalent `0 ≤ lam - eval x P.obj` form of the `\eqref{pop}` epigraph reformulation. -/
theorem optVal_eq_sInf_sub_nonneg (P : PolynomialOpt σ ι)
    (hfeas : P.feasibleSet.Nonempty)
    (hbdd : BddAbove ((fun x ↦ MvPolynomial.eval x P.obj) '' P.feasibleSet)) :
    P.optVal = sInf {lam : ℝ | ∀ x ∈ P.feasibleSet, 0 ≤ lam - MvPolynomial.eval x P.obj} := by
  simpa only [sub_nonneg] using optVal_eq_sInf_upperBounds P hfeas hbdd

end Basic

end PolynomialOpt

/-! ### Order-$d$ Putinar certificate (`\eqref{putinar}`) and Lasserre relaxation (`\eqref{pop-d}`)
-/

section CeilHalfDeg

variable {σ : Type*}

/-- The half-degree ceiling `ω(g) = ⌈deg g / 2⌉ = (g.totalDegree + 1) / 2` of a multivariate
polynomial `g : MvPolynomial σ ℝ`. -/
def ceilHalfDeg (g : MvPolynomial σ ℝ) : ℕ :=
  (g.totalDegree + 1) / 2

/-- Definitional formula for `MonDEQ.ceilHalfDeg`. -/
theorem ceilHalfDeg_def (g : MvPolynomial σ ℝ) :
    ceilHalfDeg g = (g.totalDegree + 1) / 2 := rfl

/-- Total degree is always bounded above by twice the half-degree ceiling. -/
theorem totalDegree_le_two_mul_ceilHalfDeg (g : MvPolynomial σ ℝ) :
    g.totalDegree ≤ 2 * ceilHalfDeg g := by
  rw [ceilHalfDeg_def]
  omega

/-- Characterization of `ceilHalfDeg g ≤ d` in terms of `g.totalDegree ≤ 2 * d`. -/
theorem ceilHalfDeg_le_iff {g : MvPolynomial σ ℝ} {d : ℕ} :
    ceilHalfDeg g ≤ d ↔ g.totalDegree ≤ 2 * d := by
  rw [ceilHalfDeg_def]
  omega

end CeilHalfDeg

namespace PolynomialOpt

section PutinarAndLasserre

variable {σ ι : Type*} [Fintype ι]

/-- Order-`d` Putinar positivity certificate (`\eqref{putinar}`) witnessing `eval x P.obj ≤ lam` on
`P.feasibleSet`: requires `ceilHalfDeg (P.constraints i) ≤ d` for every `i` and a bounded-degree
SOS representation `C lam - P.obj = σ₀ + ∑ i, σ_c i * P.constraints i` with
`IsBoundedDegreeSOS d σ₀` and `IsBoundedDegreeSOS (d - ceilHalfDeg (P.constraints i)) (σ_c i)`. -/
def IsPutinarCert (P : PolynomialOpt σ ι) (d : ℕ) (lam : ℝ) : Prop :=
  (∀ i, ceilHalfDeg (P.constraints i) ≤ d) ∧
    ∃ (σ₀ : MvPolynomial σ ℝ) (σ_c : ι → MvPolynomial σ ℝ),
      Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₀ ∧
        (∀ i, Optimization.SumOfSquares.IsBoundedDegreeSOS
          (d - ceilHalfDeg (P.constraints i)) (σ_c i)) ∧
        MvPolynomial.C lam - P.obj = σ₀ + ∑ i, σ_c i * P.constraints i

/-- Definitional formula for `MonDEQ.PolynomialOpt.IsPutinarCert`. -/
theorem isPutinarCert_def (P : PolynomialOpt σ ι) (d : ℕ) (lam : ℝ) :
    P.IsPutinarCert d lam =
      ((∀ i, ceilHalfDeg (P.constraints i) ≤ d) ∧
        ∃ (σ₀ : MvPolynomial σ ℝ) (σ_c : ι → MvPolynomial σ ℝ),
          Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₀ ∧
            (∀ i, Optimization.SumOfSquares.IsBoundedDegreeSOS
              (d - ceilHalfDeg (P.constraints i)) (σ_c i)) ∧
            MvPolynomial.C lam - P.obj = σ₀ + ∑ i, σ_c i * P.constraints i) := rfl

/-- Characterization of `MonDEQ.PolynomialOpt.IsPutinarCert`. -/
@[simp, grind =] theorem isPutinarCert_iff {P : PolynomialOpt σ ι} {d : ℕ} {lam : ℝ} :
    P.IsPutinarCert d lam ↔
      (∀ i, ceilHalfDeg (P.constraints i) ≤ d) ∧
        ∃ (σ₀ : MvPolynomial σ ℝ) (σ_c : ι → MvPolynomial σ ℝ),
          Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₀ ∧
            (∀ i, Optimization.SumOfSquares.IsBoundedDegreeSOS
              (d - ceilHalfDeg (P.constraints i)) (σ_c i)) ∧
            MvPolynomial.C lam - P.obj = σ₀ + ∑ i, σ_c i * P.constraints i := Iff.rfl

/-- Soundness of an order-`d` Putinar certificate: if `P.IsPutinarCert d lam`, then every feasible
point satisfies `eval x P.obj ≤ lam`. -/
theorem eval_le_of_isPutinarCert {P : PolynomialOpt σ ι} {d : ℕ} {lam : ℝ}
    (hcert : P.IsPutinarCert d lam) {x : σ → ℝ} (hx : x ∈ P.feasibleSet) :
    MvPolynomial.eval x P.obj ≤ lam := by
  obtain ⟨_, σ₀, σ_c, hσ₀, hσc, heq⟩ := isPutinarCert_iff.mp hcert
  have hev := congrArg (MvPolynomial.eval x) heq
  simp only [map_sub, eval_C, map_add, map_sum, map_mul] at hev
  have hsum : 0 ≤ ∑ i : ι, MvPolynomial.eval x (σ_c i) *
      MvPolynomial.eval x (P.constraints i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((hσc i).eval_nonneg x) (mem_feasibleSet_iff.mp hx i)
  have hσ₀_nonneg : 0 ≤ MvPolynomial.eval x σ₀ := hσ₀.eval_nonneg x
  linarith

/-- Monotonicity of order-`d` Putinar certificates in the relaxation order `d`. -/
theorem IsPutinarCert.mono {P : PolynomialOpt σ ι} {d₁ d₂ : ℕ} {lam : ℝ}
    (hd : d₁ ≤ d₂) (hcert : P.IsPutinarCert d₁ lam) : P.IsPutinarCert d₂ lam := by
  obtain ⟨hdeg, σ₀, σ_c, hσ₀, hσc, heq⟩ := isPutinarCert_iff.mp hcert
  refine isPutinarCert_iff.mpr ⟨fun i ↦ (hdeg i).trans hd, σ₀, σ_c, hσ₀.mono hd, ?_, heq⟩
  exact fun i ↦ (hσc i).mono (Nat.sub_le_sub_right hd _)

/-- Monotonicity of order-`d` Putinar certificates in the upper bound `lam`. -/
theorem IsPutinarCert.mono_lam {P : PolynomialOpt σ ι} {d : ℕ} {lam lam' : ℝ}
    (hlam : lam ≤ lam') (hcert : P.IsPutinarCert d lam) : P.IsPutinarCert d lam' := by
  obtain ⟨hdeg, σ₀, σ_c, hσ₀, hσc, heq⟩ := isPutinarCert_iff.mp hcert
  refine isPutinarCert_iff.mpr ⟨hdeg, σ₀ + MvPolynomial.C (lam' - lam), σ_c,
    hσ₀.add (Optimization.SumOfSquares.isBoundedDegreeSOS_C d (sub_nonneg.mpr hlam)), hσc, ?_⟩
  have heq' : MvPolynomial.C lam' - P.obj =
      (MvPolynomial.C lam - P.obj) + MvPolynomial.C (lam' - lam) := by
    rw [map_sub]
    ring
  rw [heq', heq]
  ring

/-- The order-`d` Lasserre relaxation optimal value `\rho_d` from `\eqref{pop-d}`, defined as the
infimum of all `lam : ℝ` admitting an order-`d` Putinar certificate for `P`. -/
noncomputable def lasserreVal (P : PolynomialOpt σ ι) (d : ℕ) : ℝ :=
  sInf {lam : ℝ | P.IsPutinarCert d lam}

/-- Definitional formula for `MonDEQ.PolynomialOpt.lasserreVal`. -/
theorem lasserreVal_def (P : PolynomialOpt σ ι) (d : ℕ) :
    P.lasserreVal d = sInf {lam : ℝ | P.IsPutinarCert d lam} := rfl

/-- When `P.feasibleSet` is nonempty, the set of valid order-`d` Putinar certificate bounds is
bounded below by any feasible objective evaluation. -/
theorem bddBelow_setOf_isPutinarCert (P : PolynomialOpt σ ι) (hfeas : P.feasibleSet.Nonempty)
    (d : ℕ) : BddBelow {lam : ℝ | P.IsPutinarCert d lam} := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  exact ⟨MvPolynomial.eval x₀ P.obj, fun _ hlam ↦ eval_le_of_isPutinarCert hlam hx₀⟩

/-- Weak duality for a single Putinar certificate: if `P.feasibleSet` is nonempty and
`P.IsPutinarCert d lam`, then `P.optVal ≤ lam`. -/
theorem optVal_le_of_isPutinarCert {P : PolynomialOpt σ ι} (hfeas : P.feasibleSet.Nonempty)
    {d : ℕ} {lam : ℝ} (hcert : P.IsPutinarCert d lam) : P.optVal ≤ lam := by
  rw [optVal_def]
  refine csSup_le (hfeas.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact eval_le_of_isPutinarCert hcert hx

/-- Weak duality (`\rho \le \rho_d`) for the order-`d` Lasserre relaxation when `P.feasibleSet` is
nonempty and the order-`d` relaxation is feasible. -/
theorem optVal_le_lasserreVal {P : PolynomialOpt σ ι} (hfeas : P.feasibleSet.Nonempty) {d : ℕ}
    (hne : {lam : ℝ | P.IsPutinarCert d lam}.Nonempty) : P.optVal ≤ P.lasserreVal d := by
  rw [lasserreVal_def]
  exact le_csInf hne fun _ hlam ↦ optVal_le_of_isPutinarCert hfeas hlam

/-- Monotonicity of Lasserre relaxation bounds (`\rho_{d₂} \le \rho_{d₁}` for `d₁ ≤ d₂`) whenever
`P.feasibleSet` and the order-`d₁` certificate set are nonempty. -/
theorem lasserreVal_antitone (P : PolynomialOpt σ ι) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hne : {lam : ℝ | P.IsPutinarCert d₁ lam}.Nonempty) (hfeas : P.feasibleSet.Nonempty) :
    P.lasserreVal d₂ ≤ P.lasserreVal d₁ := by
  rw [lasserreVal_def, lasserreVal_def]
  exact csInf_le_csInf (bddBelow_setOf_isPutinarCert P hfeas d₂) hne fun _ hlam ↦ hlam.mono hd

end PutinarAndLasserre

end PolynomialOpt

/-! ### Asymptotic Putinar–Lasserre convergence -/

section Convergence

/-- Explicit finite-sum characterization of membership in the quadratic module generated by an
indexed family `Set.range g` over `[Fintype ι]`. -/
theorem mem_quadraticModuleClosure_range_iff {σ ι : Type*} [Fintype ι]
    (g : ι → MvPolynomial σ ℝ) {p : MvPolynomial σ ℝ} :
    p ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (σ_c : ι → MvPolynomial σ ℝ),
        IsSumSq σ₀ ∧ (∀ i, IsSumSq (σ_c i)) ∧ p = σ₀ + ∑ i, σ_c i * g i := by
  classical
  refine ⟨fun hp ↦ ?_, fun ⟨σ₀, σ_c, hσ₀, hσc, hp⟩ ↦ ?_⟩
  · let S : AddSubmonoid (MvPolynomial σ ℝ) :=
      { carrier := {q | ∃ (σ₀ : MvPolynomial σ ℝ) (σ_c : ι → MvPolynomial σ ℝ),
          IsSumSq σ₀ ∧ (∀ i, IsSumSq (σ_c i)) ∧ q = σ₀ + ∑ i, σ_c i * g i}
        zero_mem' := ⟨0, 0, .zero, fun _ ↦ .zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨σ₀, σ_c, hσ₀, hσc, rfl⟩ ⟨τ₀, τ_c, hτ₀, hτc, rfl⟩
          refine ⟨σ₀ + τ₀, fun i ↦ σ_c i + τ_c i, hσ₀.add hτ₀,
            fun i ↦ (hσc i).add (hτc i), ?_⟩
          simp only [add_mul, Finset.sum_add_distrib]
          ring }
    have hS : S.IsQuadraticModule :=
      AddSubmonoid.isQuadraticModule_iff.mpr ⟨⟨1, 0, .one, fun _ ↦ .zero, by simp⟩, by
        rintro a _ ⟨σ₀, σ_c, hσ₀, hσc, rfl⟩
        refine ⟨a ^ 2 * σ₀, fun i ↦ a ^ 2 * σ_c i,
          (IsSquare.sq a).isSumSq.mul hσ₀, fun i ↦ (IsSquare.sq a).isSumSq.mul (hσc i), ?_⟩
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring⟩
    have hrange : Set.range g ⊆ (S : Set (MvPolynomial σ ℝ)) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨0, fun j ↦ if j = i then 1 else 0, .zero, fun j ↦ ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp [IsSumSq.one]
        · simp [hj, IsSumSq.zero]
      · simp
    exact (AddSubmonoid.quadraticModuleClosure_le_iff hS).mpr hrange hp
  · have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range g)
    rw [hp]
    refine AddSubmonoid.add_mem _ (hqm.mem_of_isSumSq hσ₀) (sum_mem fun i _ ↦ ?_)
    exact hqm.isSumSq_mul_mem (hσc i)
      (AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_range_self i))

namespace PolynomialOpt

/-- Under Archimedeanness of the constraint quadratic module, `P.feasibleSet` is compact. -/
theorem isCompact_feasibleSet_of_isArchimedean {σ ι : Type*} (P : PolynomialOpt σ ι)
    (harch : (AddSubmonoid.quadraticModuleClosure
      (Set.range P.constraints)).IsArchimedeanQuadraticModule) :
    IsCompact P.feasibleSet := by
  have hk := harch.isCompact_basicClosedSet
  rwa [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hk

/-- **Asymptotic Putinar–Lasserre Convergence** (Section 2, line 138): when `[Finite σ]`,
`[Fintype ι]`, `P.feasibleSet` is nonempty, and the constraint quadratic module is Archimedean,
`P.lasserreVal d` converges to `P.optVal` as `d → ∞`. -/
theorem tendsto_lasserreVal_of_isArchimedean {σ ι : Type*} [Finite σ] [Fintype ι]
    (P : PolynomialOpt σ ι) (hfeas : P.feasibleSet.Nonempty)
    (harch : (AddSubmonoid.quadraticModuleClosure
      (Set.range P.constraints)).IsArchimedeanQuadraticModule) :
    Filter.Tendsto P.lasserreVal Filter.atTop (nhds P.optVal) := by
  have hcompact : IsCompact P.feasibleSet := P.isCompact_feasibleSet_of_isArchimedean harch
  have hbdd : BddAbove ((fun x ↦ MvPolynomial.eval x P.obj) '' P.feasibleSet) :=
    (hcompact.image (MvPolynomial.continuous_eval P.obj)).bddAbove
  have hexists_cert : ∀ {ε : ℝ}, 0 < ε →
      ∃ D : ℕ, ∀ d ≥ D, P.IsPutinarCert d (P.optVal + ε) := by
    intro ε hε
    have hpos : ∀ x ∈ MvPolynomial.basicClosedSet
        (AddSubmonoid.quadraticModuleClosure (Set.range P.constraints) : Set (MvPolynomial σ ℝ)),
        0 < MvPolynomial.eval x (MvPolynomial.C (P.optVal + ε) - P.obj) := by
      intro x hx
      rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
      change x ∈ P.feasibleSet at hx
      have hle := eval_le_optVal hbdd hx
      rw [map_sub, eval_C]
      linarith
    have hmem := MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch hpos
    obtain ⟨σ₀, σ_c, hσ₀, hσc, heq⟩ :=
      (mem_quadraticModuleClosure_range_iff P.constraints).mp hmem
    have hσ₀_sos : Optimization.SumOfSquares.IsBoundedDegreeSOS (ceilHalfDeg σ₀) σ₀ :=
      Optimization.SumOfSquares.isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hσ₀
        (totalDegree_le_two_mul_ceilHalfDeg σ₀)
    have hσc_sos : ∀ i : ι,
        Optimization.SumOfSquares.IsBoundedDegreeSOS (ceilHalfDeg (σ_c i)) (σ_c i) := fun i ↦
      Optimization.SumOfSquares.isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (hσc i)
        (totalDegree_le_two_mul_ceilHalfDeg (σ_c i))
    refine ⟨max (ceilHalfDeg σ₀)
      (Finset.univ.sup fun i : ι ↦ ceilHalfDeg (σ_c i) + ceilHalfDeg (P.constraints i)),
      fun d hd ↦ ?_⟩
    have hd₀ : ceilHalfDeg σ₀ ≤ d := (le_max_left _ _).trans hd
    have hdi : ∀ i : ι, ceilHalfDeg (σ_c i) + ceilHalfDeg (P.constraints i) ≤ d := fun i ↦
      (Finset.le_sup (f := fun j ↦ ceilHalfDeg (σ_c j) + ceilHalfDeg (P.constraints j))
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans hd)
    refine isPutinarCert_iff.mpr ⟨fun i ↦ by have := hdi i; omega, σ₀, σ_c, hσ₀_sos.mono hd₀,
      fun i ↦ (hσc_sos i).mono (by have := hdi i; omega), heq⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := hexists_cert (half_pos hε)
  refine ⟨D, fun d hd ↦ ?_⟩
  have hcert := hD d hd
  have hle : P.optVal ≤ P.lasserreVal d := optVal_le_lasserreVal hfeas ⟨P.optVal + ε / 2, hcert⟩
  have hge : P.lasserreVal d ≤ P.optVal + ε / 2 := by
    rw [lasserreVal_def]
    exact csInf_le (bddBelow_setOf_isPutinarCert P hfeas d) hcert
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

end PolynomialOpt

end Convergence

/-! ### Shor relaxation (`d = 1`), Gram matrices, and degree-1 uniqueness -/

section ShorAndGram

/-- Half-degree-0 sums of squares are precisely nonnegative real constants. -/
theorem isBoundedDegreeSOS_zero_iff {σ : Type*} {p : MvPolynomial σ ℝ} :
    Optimization.SumOfSquares.IsBoundedDegreeSOS 0 p ↔ ∃ r : ℝ, 0 ≤ r ∧ p = MvPolynomial.C r := by
  refine ⟨fun hp ↦ ?_, fun ⟨r, hr, hp⟩ ↦ hp ▸ Optimization.SumOfSquares.isBoundedDegreeSOS_C 0 hr⟩
  have hdeg0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero (by simpa using hp.totalDegree_le)
  have hpC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hev : 0 ≤ MvPolynomial.eval 0 p := hp.eval_nonneg 0
  rw [hpC, eval_C] at hev
  exact ⟨p.coeff 0, hev, hpC⟩

namespace PolynomialOpt

/-- **Shor Relaxation Gram-Matrix Characterization** (when every constraint satisfies
`ceilHalfDeg (P.constraints i) = 1`, i.e., `1 ≤ totalDegree ≤ 2`): an order-1 Putinar
certificate `P.IsPutinarCert 1 lam` is equivalent to a Gram-matrix PSD condition on `σ₀` together
with nonnegative scalar multipliers `s : ι → ℝ` on the constraints. -/
theorem isPutinarCert_one_iff_gram_of_ceilHalfDeg_eq_one {σ ι : Type*} [Fintype σ] [Fintype ι]
    (P : PolynomialOpt σ ι) (hω : ∀ i, ceilHalfDeg (P.constraints i) = 1) (lam : ℝ) :
    P.IsPutinarCert 1 lam ↔
      ∃ (M : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ 1)
          (Optimization.SumOfSquares.BoundedDegreeIndex σ 1) ℝ) (s : ι → ℝ),
        M.PosSemidef ∧ (∀ i, 0 ≤ s i) ∧
          MvPolynomial.C lam - P.obj =
            Optimization.SumOfSquares.gramPoly M + ∑ i, MvPolynomial.C (s i) * P.constraints i := by
  refine ⟨fun hcert ↦ ?_, fun ⟨M, s, hM, hs, heq⟩ ↦ ?_⟩
  · obtain ⟨_, σ₀, σ_c, hσ₀, hσc, heq⟩ := isPutinarCert_iff.mp hcert
    obtain ⟨M, hM, rfl⟩ := Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp hσ₀
    have hs_ex : ∀ i : ι, ∃ r : ℝ, 0 ≤ r ∧ σ_c i = MvPolynomial.C r := fun i ↦ by
      have hi := hσc i
      rw [hω i, Nat.sub_self] at hi
      exact isBoundedDegreeSOS_zero_iff.mp hi
    refine ⟨M, fun i ↦ (hs_ex i).choose, hM, fun i ↦ (hs_ex i).choose_spec.1, ?_⟩
    rw [heq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hs_ex i).choose_spec.2]
  · refine isPutinarCert_iff.mpr ⟨fun i ↦ (hω i).le,
      Optimization.SumOfSquares.gramPoly M, fun i ↦ MvPolynomial.C (s i),
      Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hM, fun i ↦ ?_, heq⟩
    rw [hω i, Nat.sub_self]
    exact Optimization.SumOfSquares.isBoundedDegreeSOS_C 0 (hs i)

/-- **Shor Relaxation Gram-Matrix Characterization** on feasible quadratic POPs: when
`P.feasibleSet` is nonempty and every constraint has `totalDegree ≤ 2`, `P.IsPutinarCert 1 lam`
holds if and only if `C lam - P.obj = gramPoly M + ∑ i, C (s i) * P.constraints i` for some PSD
degree-1 Gram matrix `M` and nonnegative scalar multipliers `s : ι → ℝ`. -/
theorem isPutinarCert_one_iff_gram {σ ι : Type*} [Fintype σ] [Fintype ι]
    (P : PolynomialOpt σ ι) (hfeas : P.feasibleSet.Nonempty)
    (hdeg : ∀ i, (P.constraints i).totalDegree ≤ 2) (lam : ℝ) :
    P.IsPutinarCert 1 lam ↔
      ∃ (M : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ 1)
          (Optimization.SumOfSquares.BoundedDegreeIndex σ 1) ℝ) (s : ι → ℝ),
        M.PosSemidef ∧ (∀ i, 0 ≤ s i) ∧
          MvPolynomial.C lam - P.obj =
            Optimization.SumOfSquares.gramPoly M + ∑ i, MvPolynomial.C (s i) * P.constraints i := by
  classical
  have hωle : ∀ i, ceilHalfDeg (P.constraints i) ≤ 1 := fun i ↦ ceilHalfDeg_le_iff.mpr (hdeg i)
  refine ⟨fun hcert ↦ ?_, fun ⟨M, s, hM, hs, heq⟩ ↦ ?_⟩
  · obtain ⟨_, σ₀, σ_c, hσ₀, hσc, heq⟩ := isPutinarCert_iff.mp hcert
    obtain ⟨x₀, hx₀⟩ := hfeas
    let I₀ : Finset ι := Finset.univ.filter fun i ↦ ceilHalfDeg (P.constraints i) = 0
    have hI₀_sos : ∀ i ∈ I₀,
        Optimization.SumOfSquares.IsBoundedDegreeSOS 1 (σ_c i * P.constraints i) := by
      intro i hi
      have hω0 : ceilHalfDeg (P.constraints i) = 0 := (Finset.mem_filter.mp hi).2
      have hdeg0 : (P.constraints i).totalDegree = 0 := by
        have h2 := totalDegree_le_two_mul_ceilHalfDeg (P.constraints i)
        rw [hω0, mul_zero] at h2
        exact Nat.eq_zero_of_le_zero h2
      have hgC : P.constraints i = MvPolynomial.C ((P.constraints i).coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hr : 0 ≤ (P.constraints i).coeff 0 := by
        have hx₀i := mem_feasibleSet_iff.mp hx₀ i
        rwa [hgC, eval_C] at hx₀i
      have hσi : Optimization.SumOfSquares.IsBoundedDegreeSOS 1 (σ_c i) := by
        simpa only [hω0, Nat.sub_zero] using hσc i
      rw [hgC, mul_comm, ← smul_eq_C_mul]
      exact hσi.smul hr
    have hσ₀'_sos : Optimization.SumOfSquares.IsBoundedDegreeSOS 1
        (σ₀ + ∑ i ∈ I₀, σ_c i * P.constraints i) :=
      hσ₀.add (Optimization.SumOfSquares.IsBoundedDegreeSOS.sum hI₀_sos)
    obtain ⟨M, hM, hM_eq⟩ :=
      Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp hσ₀'_sos
    have hnotI₀ : ∀ i ∉ I₀, ceilHalfDeg (P.constraints i) = 1 := fun i hi ↦ by
      have hne : ceilHalfDeg (P.constraints i) ≠ 0 := by
        simpa [I₀] using hi
      have hle := hωle i
      omega
    have hs_ex : ∀ i : ι, ∃ r : ℝ, 0 ≤ r ∧
        (if i ∈ I₀ then 0 else σ_c i * P.constraints i) = MvPolynomial.C r * P.constraints i := by
      intro i
      by_cases hi : i ∈ I₀
      · exact ⟨0, le_rfl, by simp [hi]⟩
      · have hω1 := hnotI₀ i hi
        have hσi0 : Optimization.SumOfSquares.IsBoundedDegreeSOS 0 (σ_c i) := by
          simpa only [hω1, Nat.sub_self] using hσc i
        obtain ⟨r, hr, hr_eq⟩ := isBoundedDegreeSOS_zero_iff.mp hσi0
        exact ⟨r, hr, by simp [hi, hr_eq]⟩
    refine ⟨M, fun i ↦ (hs_ex i).choose, hM, fun i ↦ (hs_ex i).choose_spec.1, ?_⟩
    have hsplit : ∑ i : ι, σ_c i * P.constraints i =
        ∑ i ∈ I₀, σ_c i * P.constraints i +
          ∑ i : ι, (if i ∈ I₀ then 0 else σ_c i * P.constraints i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I₀)
        (fun i ↦ σ_c i * P.constraints i)]
      congr 1
      · refine Finset.sum_congr (by ext i; simp [I₀]) fun _ _ ↦ rfl
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ I₀ <;> simp [hi]
    calc MvPolynomial.C lam - P.obj
        = σ₀ + ∑ i, σ_c i * P.constraints i := heq
      _ = (σ₀ + ∑ i ∈ I₀, σ_c i * P.constraints i) +
            ∑ i, (if i ∈ I₀ then 0 else σ_c i * P.constraints i) := by
          rw [hsplit, add_assoc]
      _ = Optimization.SumOfSquares.gramPoly M +
            ∑ i, MvPolynomial.C ((hs_ex i).choose) * P.constraints i := by
          rw [hM_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ (hs_ex i).choose_spec.2
  · refine isPutinarCert_iff.mpr ⟨hωle,
      Optimization.SumOfSquares.gramPoly M, fun i ↦ MvPolynomial.C (s i),
      Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hM, fun i ↦ ?_, heq⟩
    exact (Optimization.SumOfSquares.isBoundedDegreeSOS_C 0 (hs i)).mono (Nat.zero_le _)

end PolynomialOpt

private lemma finsupp_degree_eq_zero_iff {σ : Type*} {α : σ →₀ ℕ} :
    α.degree = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have hle : α i ≤ α.degree :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  omega

private lemma degree_le_one_eq_single_of_apply_ne_zero {σ : Type*}
    {α : σ →₀ ℕ} (hdeg : α.degree ≤ 1) {i : σ} (hi : α i ≠ 0) :
    α = Finsupp.single i 1 := by
  classical
  have hi1 : α i = 1 := by
    have hle : α i ≤ α.degree :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
    omega
  ext j
  by_cases hj : j = i
  · subst hj; simp [hi1]
  · by_cases hj0 : α j = 0
    · simp [hj, hj0]
    · have hsub : ({i, j} : Finset σ) ⊆ α.support := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finsupp.mem_support_iff.mpr hi
        · exact Finsupp.mem_support_iff.mpr hj0
      have h1 : α i + α j = ∑ k ∈ ({i, j} : Finset σ), α k := by
        rw [Finset.sum_pair (Ne.symm hj)]
      have h2 : ∑ k ∈ ({i, j} : Finset σ), α k ≤ α.degree :=
        Finset.sum_le_sum_of_subset hsub
      omega

private lemma boundedDegreeIndex_one_add_eq_iff {σ : Type*}
    (α β α' β' : Optimization.SumOfSquares.BoundedDegreeIndex σ 1) :
    α'.1 + β'.1 = α.1 + β.1 ↔ (α' = α ∧ β' = β) ∨ (α' = β ∧ β' = α) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hdeg_sum : α'.1.degree + β'.1.degree = α.1.degree + β.1.degree := by
      have := congrArg Finsupp.degree h
      simpa only [map_add] using this
    by_cases hα'0 : α'.1 = 0
    · have hβ' : β'.1 = α.1 + β.1 := by simpa [hα'0] using h
      have hdeg_le : α.1.degree + β.1.degree ≤ 1 := by
        rw [← hdeg_sum, hα'0, map_zero, zero_add]
        exact β'.2
      by_cases hα0 : α.1 = 0
      · have hβ : β'.1 = β.1 := by simpa [hα0] using hβ'
        exact Or.inl ⟨Subtype.ext (hα'0.trans hα0.symm), Subtype.ext hβ⟩
      · have hα_deg : α.1.degree = 1 := by
          have hpos : 0 < α.1.degree := by
            by_contra h0
            have h0' : α.1.degree = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
            exact hα0 (finsupp_degree_eq_zero_iff.mp h0')
          have := α.2
          omega
        have hβ_deg : β.1.degree = 0 := by omega
        have hβ0 : β.1 = 0 := finsupp_degree_eq_zero_iff.mp hβ_deg
        have hα : β'.1 = α.1 := by simpa [hβ0] using hβ'
        exact Or.inr ⟨Subtype.ext (hα'0.trans hβ0.symm), Subtype.ext hα⟩
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα'0
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hα'_single : α'.1 = Finsupp.single i 1 :=
        degree_le_one_eq_single_of_apply_ne_zero α'.2 hi
      have hsum_pos : 0 < α.1 i + β.1 i := by
        have h_eq := congrFun (congrArg DFunLike.coe h) i
        simp only [Finsupp.coe_add, Pi.add_apply] at h_eq
        omega
      by_cases hαi : α.1 i ≠ 0
      · have hα_single : α.1 = Finsupp.single i 1 :=
          degree_le_one_eq_single_of_apply_ne_zero α.2 hαi
        have hα_eq : α' = α := Subtype.ext (hα'_single.trans hα_single.symm)
        have hβ_eq : β' = β := Subtype.ext (by
          have h1 : α'.1 + β'.1 = α'.1 + β.1 := by
            calc α'.1 + β'.1 = α.1 + β.1 := h
              _ = α'.1 + β.1 := by rw [hα_eq]
          exact add_left_cancel h1)
        exact Or.inl ⟨hα_eq, hβ_eq⟩
      · have hβi : β.1 i ≠ 0 := by omega
        have hβ_single : β.1 = Finsupp.single i 1 :=
          degree_le_one_eq_single_of_apply_ne_zero β.2 hβi
        have hα_eq : α' = β := Subtype.ext (hα'_single.trans hβ_single.symm)
        have hβ_eq : β' = α := Subtype.ext (by
          have h1 : α'.1 + β'.1 = α'.1 + α.1 := by
            calc α'.1 + β'.1 = α.1 + β.1 := h
              _ = β.1 + α.1 := add_comm _ _
              _ = α'.1 + α.1 := by rw [hα_eq]
          exact add_left_cancel h1)
        exact Or.inr ⟨hα_eq, hβ_eq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- **Degree-1 Symmetric Gram Matrix Coefficient Formula**: for a symmetric matrix
`Q : Matrix (BoundedDegreeIndex σ 1) (BoundedDegreeIndex σ 1) ℝ`, the coefficient of `X^(α + β)`
in `gramPoly Q` is `Q α α` on the diagonal `α = β` and `2 * Q α β` off the diagonal `α ≠ β`. -/
theorem gramPoly_one_coeff_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Q : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ 1)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ 1) ℝ}
    (hQ : Q.IsSymm) (α β : Optimization.SumOfSquares.BoundedDegreeIndex σ 1) :
    (Optimization.SumOfSquares.gramPoly Q).coeff (α.1 + β.1) =
      if α = β then Q α α else 2 * Q α β := by
  rw [Optimization.SumOfSquares.gramPoly_def]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    mul_ite, mul_one, mul_zero]
  have hQsym : Q β α = Q α β := by
    have := congrFun (congrFun hQ α) β
    simpa only [Matrix.transpose_apply] using this
  have hrew : (∑ α' : Optimization.SumOfSquares.BoundedDegreeIndex σ 1,
      ∑ β' : Optimization.SumOfSquares.BoundedDegreeIndex σ 1,
        if α'.1 + β'.1 = α.1 + β.1 then Q α' β' else 0) =
      ∑ α' : Optimization.SumOfSquares.BoundedDegreeIndex σ 1,
        ∑ β' : Optimization.SumOfSquares.BoundedDegreeIndex σ 1,
          if (α' = α ∧ β' = β) ∨ (α' = β ∧ β' = α) then Q α' β' else 0 := by
    refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
    simp only [boundedDegreeIndex_one_add_eq_iff]
  rw [hrew]
  by_cases hab : α = β
  · subst hab
    simp only [or_self, ↓reduceIte]
    rw [Finset.sum_eq_single α]
    · simp
    · intro α' _ hα'
      refine Finset.sum_eq_zero fun β' _ ↦ ?_
      simp [hα']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
  · simp only [hab, ↓reduceIte]
    have hsplit : ∀ α' β' : Optimization.SumOfSquares.BoundedDegreeIndex σ 1,
        (if (α' = α ∧ β' = β) ∨ (α' = β ∧ β' = α) then Q α' β' else 0) =
          (if α' = α ∧ β' = β then Q α' β' else 0) +
            (if α' = β ∧ β' = α then Q α' β' else 0) := by
      intro α' β'
      by_cases h1 : α' = α ∧ β' = β
      · simp [h1, hab]
      · simp [h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsum1 : (∑ α', ∑ β', if α' = α ∧ β' = β then Q α' β' else (0 : ℝ)) = Q α β := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro α' _ hα'
        refine Finset.sum_eq_zero fun β' _ ↦ ?_
        simp [hα']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
    have hsum2 : (∑ α', ∑ β', if α' = β ∧ β' = α then Q α' β' else (0 : ℝ)) = Q β α := by
      rw [Finset.sum_eq_single β]
      · simp
      · intro α' _ hα'
        refine Finset.sum_eq_zero fun β' _ ↦ ?_
        simp [hα']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ β))
    rw [hsum1, hsum2, hQsym, two_mul]

/-- **Degree-1 Symmetric Gram Matrix Uniqueness**: `Optimization.SumOfSquares.gramPoly` is
injective on symmetric matrices of half-degree `1`. -/
theorem gramPoly_one_injective_of_isSymm {σ : Type*} [Fintype σ]
    {Q Q' : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ 1)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ 1) ℝ}
    (hQ : Q.IsSymm) (hQ' : Q'.IsSymm)
    (heq : Optimization.SumOfSquares.gramPoly Q = Optimization.SumOfSquares.gramPoly Q') :
    Q = Q' := by
  classical
  ext α β
  have hc := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff (α.1 + β.1)) heq
  rw [gramPoly_one_coeff_eq hQ α β, gramPoly_one_coeff_eq hQ' α β] at hc
  by_cases hab : α = β
  · subst hab
    simpa only [↓reduceIte] using hc
  · simp only [hab, ↓reduceIte] at hc
    linarith

/-- **Shor Relaxation Dimension** (general finite variable set): the dimension of the degree-`≤ 1`
monomial vector (hence the order-1 Gram matrix size) over `[Fintype σ]` equals
`1 + Fintype.card σ`. -/
theorem card_boundedDegreeIndex_one_eq (σ : Type*) [Fintype σ] :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex σ 1) = 1 + Fintype.card σ := by
  rw [Optimization.SumOfSquares.card_boundedDegreeIndex, add_comm 1 (Fintype.card σ),
    Nat.choose_succ_self_right, add_comm]

/-- **Shor Relaxation Dimension** (Table 1, lines 225–237): in `n` real variables (`Fin n`), the
maximum PSD matrix size for order-1 Lasserre (Shor) relaxation is `1 + n`. -/
theorem card_boundedDegreeIndex_one (n : ℕ) :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin n) 1) = 1 + n := by
  simpa only [Fintype.card_fin] using card_boundedDegreeIndex_one_eq (Fin n)

end ShorAndGram

/-! ### Concrete 2D unit-disk witness and sharpness checks -/

section Witnesses

/-- Concrete 2D polynomial optimization problem maximizing `X 0` over the unit disk
`1 - X 0 ^ 2 - X 1 ^ 2 ≥ 0`. -/
noncomputable def unitDiskLinearPOP : PolynomialOpt (Fin 2) (Fin 1) where
  obj := MvPolynomial.X 0
  constraints := fun _ ↦ 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2

private lemma unitDiskLinearPOP_feasible : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈
    unitDiskLinearPOP.feasibleSet := by
  rw [PolynomialOpt.mem_feasibleSet_iff]
  intro i
  fin_cases i
  simp [unitDiskLinearPOP]

private lemma unitDiskLinearPOP_eval_le_one {x : Fin 2 → ℝ}
    (hx : x ∈ unitDiskLinearPOP.feasibleSet) :
    MvPolynomial.eval x unitDiskLinearPOP.obj ≤ 1 := by
  have hcon := PolynomialOpt.mem_feasibleSet_iff.mp hx 0
  simp only [unitDiskLinearPOP, map_sub, map_one, map_pow, eval_X] at hcon ⊢
  nlinarith

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have hq : -q = MvPolynomial.C (-1) * q := by simp
    rw [hq]
    calc (MvPolynomial.C (-1) * q).totalDegree
        ≤ (MvPolynomial.C (-1) : MvPolynomial σ ℝ).totalDegree + q.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = q.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ hneg)

/-- The optimal value of `unitDiskLinearPOP` equals `1`. -/
theorem optVal_unitDiskLinearPOP : unitDiskLinearPOP.optVal = 1 := by
  refine le_antisymm ?_ ?_
  · rw [PolynomialOpt.optVal_def]
    refine csSup_le (Set.Nonempty.image (fun x ↦ MvPolynomial.eval x unitDiskLinearPOP.obj)
      ⟨![(1 : ℝ), 0], unitDiskLinearPOP_feasible⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact unitDiskLinearPOP_eval_le_one hx
  · have hbdd : BddAbove ((fun x ↦ MvPolynomial.eval x unitDiskLinearPOP.obj) ''
        unitDiskLinearPOP.feasibleSet) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact unitDiskLinearPOP_eval_le_one hx
    have hle := PolynomialOpt.eval_le_optVal hbdd unitDiskLinearPOP_feasible
    simpa [unitDiskLinearPOP] using hle

private lemma ceilHalfDeg_unitDiskLinearPOP :
    ∀ i : Fin 1, ceilHalfDeg (unitDiskLinearPOP.constraints i) = 1 := by
  intro i
  fin_cases i
  have hdeg_le : (unitDiskLinearPOP.constraints 0).totalDegree ≤ 2 := by
    have h1 : ((1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.X 0 ^ 2).totalDegree ≤ 2 := by
      refine totalDegree_sub_le.trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
    refine totalDegree_sub_le.trans (max_le h1 ?_)
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  have hge1 : 1 ≤ ceilHalfDeg (unitDiskLinearPOP.constraints 0) := by
    by_contra h0
    have hω0 : ceilHalfDeg (unitDiskLinearPOP.constraints 0) = 0 := by omega
    have hdeg0 : (unitDiskLinearPOP.constraints 0).totalDegree = 0 := by
      have h2 := totalDegree_le_two_mul_ceilHalfDeg (unitDiskLinearPOP.constraints 0)
      rw [hω0, mul_zero] at h2
      exact Nat.eq_zero_of_le_zero h2
    have hev0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℝ))
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0)
    have hev1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℝ))
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0)
    simp [unitDiskLinearPOP] at hev0 hev1
    linarith
  have hle1 : ceilHalfDeg (unitDiskLinearPOP.constraints 0) ≤ 1 :=
    ceilHalfDeg_le_iff.mpr hdeg_le
  exact le_antisymm hle1 hge1

/-- Exact order-1 Putinar certificate witnessing `unitDiskLinearPOP.IsPutinarCert 1 1` via
`1 - X 0 = (1/2) (1 - X 0)^2 + (1/2) X 1^2 + (1/2) (1 - X 0^2 - X 1^2)`. -/
theorem isPutinarCert_unitDiskLinearPOP : unitDiskLinearPOP.IsPutinarCert 1 1 := by
  refine PolynomialOpt.isPutinarCert_iff.mpr
    ⟨fun i ↦ (ceilHalfDeg_unitDiskLinearPOP i).le,
      (1 / 2 : ℝ) • ((1 - MvPolynomial.X 0) ^ 2) + (1 / 2 : ℝ) • (MvPolynomial.X 1 ^ 2),
      fun _ ↦ MvPolynomial.C (1 / 2 : ℝ), ?_, fun i ↦ ?_, ?_⟩
  · have hdeg0 : ((1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.X 0).totalDegree ≤ 1 :=
      totalDegree_sub_le.trans (max_le (by simp) (MvPolynomial.totalDegree_X (0 : Fin 2)).le)
    have hdeg1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X (1 : Fin 2)).le
    exact ((Optimization.SumOfSquares.isBoundedDegreeSOS_sq hdeg0).smul (by norm_num)).add
      ((Optimization.SumOfSquares.isBoundedDegreeSOS_sq hdeg1).smul (by norm_num))
  · rw [ceilHalfDeg_unitDiskLinearPOP i, Nat.sub_self]
    exact Optimization.SumOfSquares.isBoundedDegreeSOS_C 0 (by norm_num)
  · simp only [unitDiskLinearPOP, map_one, Fin.sum_univ_one, smul_eq_C_mul]
    have hhalf : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) +
        MvPolynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_add]; norm_num
    calc (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.X 0
        = (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ)) *
            (1 - MvPolynomial.X 0) := by rw [hhalf, one_mul]
      _ = MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 0) ^ 2 +
            MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1 ^ 2 +
            MvPolynomial.C (1 / 2 : ℝ) *
              (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) := by ring

/-- Exactness of Shor's relaxation on `unitDiskLinearPOP`: `unitDiskLinearPOP.lasserreVal 1 = 1`. -/
theorem lasserreVal_unitDiskLinearPOP : unitDiskLinearPOP.lasserreVal 1 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [PolynomialOpt.lasserreVal_def]
    exact csInf_le (PolynomialOpt.bddBelow_setOf_isPutinarCert unitDiskLinearPOP
      ⟨![1, 0], unitDiskLinearPOP_feasible⟩ 1) isPutinarCert_unitDiskLinearPOP
  · have hle := PolynomialOpt.optVal_le_lasserreVal
      (P := unitDiskLinearPOP) ⟨![1, 0], unitDiskLinearPOP_feasible⟩
      ⟨1, isPutinarCert_unitDiskLinearPOP⟩
    rwa [optVal_unitDiskLinearPOP] at hle

/-- The constraint quadratic module of `unitDiskLinearPOP` is Archimedean, witnessing
non-vacuity of `tendsto_lasserreVal_of_isArchimedean`. -/
theorem isArchimedeanQuadraticModule_unitDiskLinearPOP :
    (AddSubmonoid.quadraticModuleClosure
      (Set.range unitDiskLinearPOP.constraints)).IsArchimedeanQuadraticModule := by
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
    ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, 1, ?_⟩
  have heq : ((1 : ℕ) : MvPolynomial (Fin 2) ℝ) - ∑ i : Fin 2, MvPolynomial.X i ^ 2 =
      unitDiskLinearPOP.constraints 0 := by
    simp only [Nat.cast_one, Fin.sum_univ_two, unitDiskLinearPOP]
    ring
  rw [heq]
  exact AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_range_self 0)

/-- Negative sharpness witness: `unitDiskLinearPOP` admits no order-0 Putinar certificate because
its quadratic constraint has half-degree ceiling `1`. -/
theorem not_isPutinarCert_unitDiskLinearPOP_order_zero (lam : ℝ) :
    ¬ unitDiskLinearPOP.IsPutinarCert 0 lam := by
  intro hcert
  have h0 := (PolynomialOpt.isPutinarCert_iff.mp hcert).1 0
  rw [ceilHalfDeg_unitDiskLinearPOP 0] at h0
  omega

/-- Negative sharpness witness: `unitDiskLinearPOP.IsPutinarCert 1 0` fails by weak duality since
`unitDiskLinearPOP.optVal = 1`. -/
theorem not_isPutinarCert_unitDiskLinearPOP_zero_lam :
    ¬ unitDiskLinearPOP.IsPutinarCert 1 0 := by
  intro hcert
  have hle := PolynomialOpt.optVal_le_of_isPutinarCert
    ⟨![1, 0], unitDiskLinearPOP_feasible⟩ hcert
  rw [optVal_unitDiskLinearPOP] at hle
  linarith

/-- Infeasible degree-0-constrained POP witness showing that the feasibility (or
`ceilHalfDeg = 1`) hypothesis in `isPutinarCert_one_iff_gram` is sharp: `P.IsPutinarCert 1 (-1)`
holds via `C (-1) - X 0 ^ 2 = 0 + (1 + X 0 ^ 2) * C (-1)`, whereas no PSD degree-1 Gram matrix
`M` and scalar `s ≥ 0` satisfy `C (-1) - X 0 ^ 2 = gramPoly M + C s * C (-1)`. -/
theorem constNegOne_putinarCert_not_gram :
    let P : PolynomialOpt (Fin 1) (Fin 1) :=
      { obj := MvPolynomial.X 0 ^ 2, constraints := fun _ ↦ MvPolynomial.C (-1) }
    P.IsPutinarCert 1 (-1) ∧
      ¬ ∃ (M : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1) 1)
          (Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1) 1) ℝ) (s : Fin 1 → ℝ),
        M.PosSemidef ∧ (∀ i, 0 ≤ s i) ∧
          MvPolynomial.C (-1) - P.obj =
            Optimization.SumOfSquares.gramPoly M +
              ∑ i, MvPolynomial.C (s i) * P.constraints i := by
  intro P
  refine ⟨?_, ?_⟩
  · refine PolynomialOpt.isPutinarCert_iff.mpr
      ⟨fun _ ↦ by dsimp [P]; rw [ceilHalfDeg_def, MvPolynomial.totalDegree_C]; norm_num,
        0, fun _ ↦ 1 + MvPolynomial.X 0 ^ 2,
        Optimization.SumOfSquares.isBoundedDegreeSOS_zero 1, fun _ ↦ ?_, ?_⟩
    · simp only [ceilHalfDeg_def, P, MvPolynomial.totalDegree_C, zero_add, Nat.reduceDiv,
        Nat.sub_zero]
      exact (Optimization.SumOfSquares.isBoundedDegreeSOS_one 1).add
        (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (by simp))
    · simp [P]; ring
  · rintro ⟨M, s, hM, _, heq⟩
    have hnonneg :=
      (Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hM).eval_nonneg
        (fun _ ↦ |s 0| + 2)
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ |s 0| + 2)) heq
    simp only [P, Fin.sum_univ_one, map_sub, map_neg, map_one, map_pow, eval_X, map_add,
      map_mul, eval_C] at hev
    nlinarith [abs_nonneg (s 0), le_abs_self (s 0)]

end Witnesses

end Papers.arxiv_2106_01453.MonDEQ
