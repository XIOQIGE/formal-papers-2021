module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Pham, Christopher Hoyle,
   "Reliability-based topology optimization under random-field material model",
   arXiv:2112.14802, https://arxiv.org/abs/2112.14802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14802.TopologyOpt
public import Papers.arxiv_2112_14802.KarhunenLoeve
public import Papers.arxiv_2112_14802.HermiteSRS

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MBB and L-Shaped Beam Benchmarks

Formalization of Section 4 benchmark specifications (Pham and Hoyle, `arXiv:2112.14802`),
covering common physical/SIMP/KL/SRS parameters, exact midpoint and monotonicity properties of
the target reliability levels and uniform Young's modulus bounds, the `120 × 20` and `60 × 20`
MBB symmetry reduction, the `60 × 60` L-shaped mesh with passive `30 × 30` void-quadrant pinning,
and joint intended-domain non-vacuity and Section 5 monotonicity instantiations on concrete
multi-DOF 2D `Q_1` bilinear finite-element meshes under standard Lean axioms.

## Main declarations

- Section 4 parameters and analytical properties: `benchPoissonsRatio`, `benchSimpPenalty`,
  `benchFilterRadius`, `benchCorrLength`, `benchMinDensity`, `benchKlOrder`, `benchSrsOrder`,
  `benchSrsCollocationCount`, `benchReliabilityTargets`, `benchUniformBounds`,
  `benchDtoMeanModuli`, `benchUniformBounds_midpoint`, `strictAnti_targetFailureProb_bench`,
  `posSemidef_expCov2D_benchCorrLength`, `benchSrsCollocationPts`,
  `existsUnique_leastSquares_minimizer_benchSrs`.
- MBB beam symmetry reduction: `MbbFullElem`, `MbbHalfElem`, `mbbHalfCenter`, `mbbAllowableDisp`,
  `card_mbbFullElem`, `card_mbbHalfElem`, `mirrorMbbDensity`, `sum_mirrorMbbDensity`,
  `mbbFull_volumeFraction_mirrorMbbDensity`.
- L-shaped beam void-quadrant pinning: `LShapeGridElem`, `lShapeAllowableDisp`, `lShapeCenter`,
  `IsLShapeVoidElem`, `card_lShapeVoidElems`, `card_lShapeActiveElems`, `pinLShapeVoid`,
  `lShape_volumeFraction_pinLShapeVoid_max`, `lShape_volumeFraction_pinLShapeVoid_mem_Icc`.
- Concrete `Q_1` meshes and joint non-vacuity: `benchSmallQ1Mesh`, `lShapeFullQ1Mesh`,
  `benchSquareQ1Mesh`, `benchSmallUnitQ1Mesh`, `lShapeUnitQ1Mesh`, `benchSmallFilteredDensity`,
  `benchmark_joint_nonvacuity`, `benchmark_unitQ1_numeric_nonvacuity`.

## Source correspondence

- `rbto.tex`, Section 4 (`\label{results}`, lines 224–397):
  - Common implementation settings (lines 75, 228–230, 246, 272): benchmark constants,
    constitutive plane-stress positive definiteness and isotropy, midpoint identity (line 324),
    target failure probabilities, exponential covariance PSD, and 17-point SRS regression.
  - Section 4.1 (`\label{mbb}`, lines 231–239): `120 × 20` full MBB mesh, `60 × 20` symmetry
    half-mesh, element centers, `u^0 = 170`, and exact reflection volume/volume-fraction scaling.
  - Section 4.2 (`\label{L-shaped}`, lines 326–397): `60 × 60` L-shaped mesh (`3600` elements),
    `u^0 = 100`, passive `30 × 30` void quadrant (`900` elements) pinned to `0.001`, active
    region (`2700` elements), and achievable volume-fraction range `[1 / 1000, 3001 / 4000]`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_14802

open Matrix MeasureTheory PaperLib ProbabilityTheory Set
open scoped BigOperators MatrixOrder

private def splitFinEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) where
  toFun := Sum.elim (Fin.castAdd n) (Fin.natAdd m)
  invFun i := if h : (i : ℕ) < m then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i - m, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [i.isLt]
    · simp only [Sum.elim_inr, Fin.val_natAdd]
      have hnot : ¬ m + (i : ℕ) < m := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; ext; simp
  right_inv i := by
    by_cases h : (i : ℕ) < m
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; simp; omega

/-! ### Section 4 Common Physical, SIMP, KL, and Reliability Parameters -/

section BenchmarkParameters

/-- Isotropic Poisson's ratio `ν = 0.3` used in both numerical benchmarks. -/
def benchPoissonsRatio : ℝ := 3 / 10

/-- Definitional expansion of `benchPoissonsRatio`. -/
theorem benchPoissonsRatio_def : benchPoissonsRatio = 3 / 10 := rfl

/-- SIMP penalization factor `p = 3` used in both numerical benchmarks. -/
def benchSimpPenalty : ℝ := 3

/-- Definitional expansion of `benchSimpPenalty`. -/
theorem benchSimpPenalty_def : benchSimpPenalty = 3 := rfl

/-- Density-filter minimum length scale `r_min = 1.5` used in both numerical benchmarks. -/
def benchFilterRadius : ℝ := 3 / 2

/-- Definitional expansion of `benchFilterRadius`. -/
theorem benchFilterRadius_def : benchFilterRadius = 3 / 2 := rfl

/-- Exponential covariance correlation lengths `l_1 = l_2 = 0.6`. -/
def benchCorrLength : ℝ := 3 / 5

/-- Definitional expansion of `benchCorrLength`. -/
theorem benchCorrLength_def : benchCorrLength = 3 / 5 := rfl

/-- Lower density bound `ρ_min = 0.001` used in SIMP and void-region pinning. -/
def benchMinDensity : ℝ := 1 / 1000

/-- Definitional expansion of `benchMinDensity`. -/
theorem benchMinDensity_def : benchMinDensity = 1 / 1000 := rfl

/-- Truncated Karhunen–Loève expansion order `M = 2`. -/
def benchKlOrder : ℕ := 2

/-- Definitional expansion of `benchKlOrder`. -/
theorem benchKlOrder_def : benchKlOrder = 2 := rfl

/-- Total-degree order `p_SRS = 3` of the Hermite stochastic response surface. -/
def benchSrsOrder : ℕ := 3

/-- Definitional expansion of `benchSrsOrder`. -/
theorem benchSrsOrder_def : benchSrsOrder = 3 := rfl

/-- Number of stochastic response surface collocation points (`17`). -/
def benchSrsCollocationCount : ℕ := 17

/-- Definitional expansion of `benchSrsCollocationCount`. -/
theorem benchSrsCollocationCount_def : benchSrsCollocationCount = 17 := rfl

/-- The three target reliability indices `{2.0, 2.5, 3.0}`. -/
def benchReliabilityTargets : Fin 3 → ℝ := ![2, 5 / 2, 3]

/-- Definitional expansion of `benchReliabilityTargets`. -/
theorem benchReliabilityTargets_def : benchReliabilityTargets = ![2, 5 / 2, 3] := rfl

@[simp, grind =] theorem benchReliabilityTargets_0 : benchReliabilityTargets 0 = 2 := rfl
@[simp, grind =] theorem benchReliabilityTargets_1 : benchReliabilityTargets 1 = 5 / 2 := rfl
@[simp, grind =] theorem benchReliabilityTargets_2 : benchReliabilityTargets 2 = 3 := rfl

/-- The four uniform Young's modulus parameter pairs `(a, b)` in Section 4. -/
def benchUniformBounds : Fin 4 → ℝ × ℝ :=
  ![(1, 11 / 10), (1, 13 / 10), (1, 15 / 10), (1, 17 / 10)]

/-- Definitional expansion of `benchUniformBounds`. -/
theorem benchUniformBounds_def :
    benchUniformBounds = ![(1, 11 / 10), (1, 13 / 10), (1, 15 / 10), (1, 17 / 10)] := rfl

@[simp, grind =] theorem benchUniformBounds_0 : benchUniformBounds 0 = (1, 11 / 10) := rfl
@[simp, grind =] theorem benchUniformBounds_1 : benchUniformBounds 1 = (1, 13 / 10) := rfl
@[simp, grind =] theorem benchUniformBounds_2 : benchUniformBounds 2 = (1, 15 / 10) := rfl
@[simp, grind =] theorem benchUniformBounds_3 : benchUniformBounds 3 = (1, 17 / 10) := rfl

/-- The four deterministic Young's moduli `{1.05, 1.15, 1.25, 1.35}` used in DTO comparisons. -/
def benchDtoMeanModuli : Fin 4 → ℝ := ![21 / 20, 23 / 20, 25 / 20, 27 / 20]

/-- Definitional expansion of `benchDtoMeanModuli`. -/
theorem benchDtoMeanModuli_def :
    benchDtoMeanModuli = ![21 / 20, 23 / 20, 25 / 20, 27 / 20] := rfl

@[simp, grind =] theorem benchDtoMeanModuli_0 : benchDtoMeanModuli 0 = 21 / 20 := rfl
@[simp, grind =] theorem benchDtoMeanModuli_1 : benchDtoMeanModuli 1 = 23 / 20 := rfl
@[simp, grind =] theorem benchDtoMeanModuli_2 : benchDtoMeanModuli 2 = 25 / 20 := rfl
@[simp, grind =] theorem benchDtoMeanModuli_3 : benchDtoMeanModuli 3 = 27 / 20 := rfl

/-- Plane-stress constitutive positive definiteness at `ν = benchPoissonsRatio` reduces to `0 < E`.
-/
theorem posDef_planeStressStiffness2D_benchPoissonsRatio_iff (E : ℝ) :
    (Elasticity.planeStressStiffness2D E benchPoissonsRatio).PosDef ↔ 0 < E := by
  rw [Elasticity.posDef_planeStressStiffness2D_iff, benchPoissonsRatio_def]
  exact ⟨fun h ↦ h.1, fun hE ↦ ⟨hE, by norm_num, by norm_num⟩⟩

/-- Plane-stress frame-rotation isotropy holds at `ν = benchPoissonsRatio` for all `E` and `θ`. -/
theorem rotateStiffness2D_planeStressStiffness2D_benchPoissonsRatio (E θ : ℝ) :
    Elasticity.rotateStiffness2D (Elasticity.planeStressStiffness2D E benchPoissonsRatio) θ =
      Elasticity.planeStressStiffness2D E benchPoissonsRatio := by
  refine Elasticity.rotateStiffness2D_planeStressStiffness2D ?_ ?_ θ <;>
    (rw [benchPoissonsRatio_def]; norm_num)

/-- SIMP-modulated plane-stress stiffness at `ν = benchPoissonsRatio` is PD whenever `0 < ρ` and
`0 < E₀`. -/
theorem posDef_planeStressStiffness2D_simp_bench {ρ E₀ : ℝ} (hρ : 0 < ρ) (hE : 0 < E₀) :
    (Elasticity.planeStressStiffness2D (simpModulus ρ E₀ benchSimpPenalty)
      benchPoissonsRatio).PosDef := by
  rw [posDef_planeStressStiffness2D_simpModulus_iff hρ hE, benchPoissonsRatio_def]; norm_num

/-- Exact midpoint relation between the uniform Young's modulus bounds and DTO mean moduli. -/
theorem benchUniformBounds_midpoint (k : Fin 4) :
    ((benchUniformBounds k).1 + (benchUniformBounds k).2) / 2 = benchDtoMeanModuli k := by
  fin_cases k <;> simp <;> norm_num

/-- Strict positivity and strict ordering `0 < a < b` for every benchmark uniform pair `(a, b)`.
-/
theorem benchUniformBounds_pos_lt (k : Fin 4) :
    0 < (benchUniformBounds k).1 ∧ (benchUniformBounds k).1 < (benchUniformBounds k).2 := by
  fin_cases k <;> simp <;> norm_num

/-- Lower endpoint of every benchmark uniform modulus pair equals `1`. -/
theorem benchUniformBounds_fst_eq_one (k : Fin 4) : (benchUniformBounds k).1 = 1 := by
  fin_cases k <;> simp

/-- Every benchmark uniform upper bound is at most `17 / 10`. -/
theorem benchUniformBounds_snd_le (k : Fin 4) : (benchUniformBounds k).2 ≤ 17 / 10 := by
  fin_cases k <;> simp <;> norm_num

/-- Every benchmark DTO mean modulus lies in `[1, 17 / 10]`. -/
theorem benchDtoMeanModuli_mem_Icc (k : Fin 4) :
    benchDtoMeanModuli k ∈ Set.Icc (1 : ℝ) (17 / 10) := by
  fin_cases k <;> simp <;> constructor <;> norm_num

/-- Strict monotonicity of the benchmark uniform upper bounds `b`. -/
theorem strictMono_benchUniformBounds_upper :
    StrictMono (fun k : Fin 4 ↦ (benchUniformBounds k).2) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Strict monotonicity of the benchmark DTO mean moduli. -/
theorem strictMono_benchDtoMeanModuli : StrictMono benchDtoMeanModuli := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Strict monotonicity of the three benchmark target reliability indices `{2.0, 2.5, 3.0}`. -/
theorem strictMono_benchReliabilityTargets : StrictMono benchReliabilityTargets := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Strict positivity of every benchmark target reliability index. -/
theorem benchReliabilityTargets_pos (k : Fin 3) : 0 < benchReliabilityTargets k := by
  fin_cases k <;> simp

/-- Strict antitonicity of the induced benchmark target failure probabilities `Φ(-β)`. -/
theorem strictAnti_targetFailureProb_bench :
    StrictAnti (fun k : Fin 3 ↦ targetFailureProb (benchReliabilityTargets k)) :=
  targetFailureProb_strictAnti.comp_strictMono strictMono_benchReliabilityTargets

/-- Strict positivity of every benchmark target failure probability. -/
theorem targetFailureProb_bench_pos (k : Fin 3) :
    0 < targetFailureProb (benchReliabilityTargets k) :=
  targetFailureProb_pos (benchReliabilityTargets k)

/-- Every benchmark target failure probability is strictly less than `1 / 2` because `β > 0`. -/
theorem targetFailureProb_bench_lt_half (k : Fin 3) :
    targetFailureProb (benchReliabilityTargets k) < 1 / 2 := by
  simpa only [targetFailureProb_zero] using
    targetFailureProb_strictAnti (benchReliabilityTargets_pos k)

/-- Positive semidefiniteness of `expCov2D` at correlation lengths `benchCorrLength` on any
finite set of 2D points. -/
theorem posSemidef_expCov2D_benchCorrLength {ι : Type*} [Finite ι]
    (pts : ι → EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of fun i j : ι ↦
      expCov2D benchCorrLength benchCorrLength (pts i) (pts j)).PosSemidef := by
  have hl : 0 < benchCorrLength := by rw [benchCorrLength_def]; norm_num
  exact posSemidef_expCov2D hl hl pts

/-- Exact binomial dimension `(benchKlOrder + benchSrsOrder).choose benchSrsOrder = 10`. -/
theorem choose_benchKlOrder_add_benchSrsOrder :
    (benchKlOrder + benchSrsOrder).choose benchSrsOrder = 10 := by
  rw [benchKlOrder_def, benchSrsOrder_def]; decide

/-- Exact cardinality `10` of the `n = 2, p = 3` Hermite SRS multi-index basis. -/
theorem card_totalDegFinset_bench :
    (Finsupp.totalDegFinset (Fin benchKlOrder) benchSrsOrder).card = 10 := by
  rw [benchKlOrder_def, benchSrsOrder_def]; exact card_totalDegFinset_two_three

/-- Concrete 17-point collocation sample in `ℝ²` extending the 10-point unisolvent lattice
`unisolventPtsN2P3` by 7 distinct points along `α₁ = 4`. -/
def benchSrsCollocationPts : Fin 17 → Fin 2 → ℝ :=
  fun q ↦ if h : (q : ℕ) < 10 then unisolventPtsN2P3 ⟨q.1, h⟩ else ![((q : ℕ) : ℝ), 4]

/-- Definitional expansion of `benchSrsCollocationPts`. -/
theorem benchSrsCollocationPts_def (q : Fin 17) :
    benchSrsCollocationPts q =
      if h : (q : ℕ) < 10 then unisolventPtsN2P3 ⟨q.1, h⟩ else ![((q : ℕ) : ℝ), 4] := rfl

private lemma unisolventPtsN2P3_second_le_three (r : Fin 10) : unisolventPtsN2P3 r 1 ≤ 3 := by
  fin_cases r <;> simp [unisolventPtsN2P3_def] <;> norm_num

/-- All 17 points of `benchSrsCollocationPts` are pairwise distinct. -/
theorem benchSrsCollocationPts_injective : Function.Injective benchSrsCollocationPts := by
  intro q₁ q₂ hq
  rw [benchSrsCollocationPts_def, benchSrsCollocationPts_def] at hq
  by_cases h1 : (q₁ : ℕ) < 10 <;> by_cases h2 : (q₂ : ℕ) < 10 <;>
    simp only [h1, h2, ↓reduceDIte] at hq
  · exact Fin.ext (by simpa using congrArg Fin.val (unisolventPtsN2P3_injective hq))
  · have h2le := unisolventPtsN2P3_second_le_three ⟨q₁.1, h1⟩
    have h4 : unisolventPtsN2P3 ⟨q₁.1, h1⟩ 1 = 4 := by simpa using congrFun hq 1
    linarith
  · have h2le := unisolventPtsN2P3_second_le_three ⟨q₂.1, h2⟩
    have h4 : (4 : ℝ) = unisolventPtsN2P3 ⟨q₂.1, h2⟩ 1 := by simpa using congrFun hq 1
    linarith
  · have h0 : ((q₁ : ℕ) : ℝ) = ((q₂ : ℕ) : ℝ) := by simpa using congrFun hq 0
    exact Fin.ext (Nat.cast_injective h0)

/-- The `17 × 10` SRS collocation design matrix at `benchSrsCollocationPts` has trivial kernel.
-/
theorem srsDesignMatrixN2P3_benchSrsCollocationPts_mulVec_injective :
    Function.Injective (srsDesignMatrixN2P3 benchSrsCollocationPts).mulVec := by
  have hker : ∀ a : Fin 10 → ℝ,
      srsDesignMatrixN2P3 benchSrsCollocationPts *ᵥ a = 0 → a = 0 := by
    intro a ha
    have h10 : srsDesignMatrixN2P3 unisolventPtsN2P3 *ᵥ a = 0 := by
      ext r
      have hq := congrFun ha ⟨r.1, by omega⟩
      rw [srsDesignMatrixN2P3_mulVec_apply, Pi.zero_apply] at hq ⊢
      have hpt : benchSrsCollocationPts ⟨r.1, by omega⟩ = unisolventPtsN2P3 r := by
        rw [benchSrsCollocationPts_def]; simp [r.isLt]
      simpa only [hpt] using hq
    exact srsDesignMatrixN2P3_unisolvent_mulVec_injective
      (h10.trans (Matrix.mulVec_zero _).symm)
  intro a b hab
  exact sub_eq_zero.mp (hker (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self]))

/-- Every response vector on the 17 benchmark collocation points has a unique least-squares
10-term Hermite SRS coefficient vector. -/
theorem existsUnique_leastSquares_minimizer_benchSrs (z : Fin 17 → ℝ) :
    ∃! a : Fin 10 → ℝ,
      ∀ b : Fin 10 → ℝ,
        (∑ q : Fin 17,
            (srsDesignMatrixN2P3 benchSrsCollocationPts *ᵥ a - z) q ^ 2) ≤
          ∑ q : Fin 17,
            (srsDesignMatrixN2P3 benchSrsCollocationPts *ᵥ b - z) q ^ 2 :=
  existsUnique_leastSquares_minimizer_seventeen
    srsDesignMatrixN2P3_benchSrsCollocationPts_mulVec_injective z

end BenchmarkParameters

/-! ### Section 4.1: MBB Beam Full (`120 × 20`) and Symmetry Half (`60 × 20`) Domains -/

section MbbBeam

/-- Finite-element index type `Fin 120 × Fin 20` of the full MBB beam mesh (`2400` elements). -/
abbrev MbbFullElem : Type := Fin 120 × Fin 20

/-- Finite-element index type `Fin 60 × Fin 20` of the MBB half-domain mesh (`1200` elements).
-/
abbrev MbbHalfElem : Type := Fin 60 × Fin 20

/-- Exact element count `2400` of the full `120 × 20` MBB beam mesh. -/
theorem card_mbbFullElem : Fintype.card MbbFullElem = 2400 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Exact element count `1200` of the `60 × 20` MBB symmetry half-mesh. -/
theorem card_mbbHalfElem : Fintype.card MbbHalfElem = 1200 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Element centroid coordinates `(i + 1/2, j + 1/2)` in `[0, 60] × [0, 20]` for the unit-square
`60 × 20` MBB half-domain. -/
def mbbHalfCenter (e : MbbHalfElem) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2]

/-- Definitional expansion of `mbbHalfCenter`. -/
theorem mbbHalfCenter_def (e : MbbHalfElem) :
    mbbHalfCenter e = WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2] := rfl

/-- Element centroid coordinates `(i + 1/2, j + 1/2)` in `[0, 120] × [0, 20]` for the full MBB
domain. -/
def mbbFullCenter (e : MbbFullElem) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2]

/-- Definitional expansion of `mbbFullCenter`. -/
theorem mbbFullCenter_def (e : MbbFullElem) :
    mbbFullCenter e = WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2] := rfl

/-- Maximum allowable midpoint vertical displacement `u^0 = 170` for the MBB beam benchmark. -/
def mbbAllowableDisp : ℝ := 170

/-- Definitional expansion of `mbbAllowableDisp`. -/
theorem mbbAllowableDisp_def : mbbAllowableDisp = 170 := rfl

/-- Horizontal reflection map lifting a `60 × 20` half-domain density `ρ_half` to a symmetric
`120 × 20` full-domain density, matching `ρ_half (i, j)` for `i < 60` and `ρ_half (119 - i, j)`
for `60 ≤ i < 120`. -/
def mirrorMbbDensity (ρ_half : MbbHalfElem → ℝ) (e : MbbFullElem) : ℝ :=
  if h : (e.1 : ℕ) < 60 then ρ_half (⟨e.1, h⟩, e.2)
  else ρ_half (⟨119 - (e.1 : ℕ), by omega⟩, e.2)

/-- Definitional expansion of `mirrorMbbDensity`. -/
theorem mirrorMbbDensity_def (ρ_half : MbbHalfElem → ℝ) (e : MbbFullElem) :
    mirrorMbbDensity ρ_half e =
      if h : (e.1 : ℕ) < 60 then ρ_half (⟨e.1, h⟩, e.2)
      else ρ_half (⟨119 - (e.1 : ℕ), by omega⟩, e.2) := rfl

/-- Evaluation of `mirrorMbbDensity` on the left half `i < 60`. -/
@[simp, grind =]
theorem mirrorMbbDensity_apply_left (ρ_half : MbbHalfElem → ℝ) {i : Fin 120} (hi : (i : ℕ) < 60)
    (j : Fin 20) :
    mirrorMbbDensity ρ_half (i, j) = ρ_half (⟨i, hi⟩, j) := by
  rw [mirrorMbbDensity_def]; simp only [hi, ↓reduceDIte]

/-- Evaluation of `mirrorMbbDensity` on the mirrored right half `60 ≤ i`. -/
@[simp, grind =]
theorem mirrorMbbDensity_apply_right (ρ_half : MbbHalfElem → ℝ) {i : Fin 120} (hi : 60 ≤ (i : ℕ))
    (j : Fin 20) :
    mirrorMbbDensity ρ_half (i, j) = ρ_half (⟨119 - (i : ℕ), by omega⟩, j) := by
  rw [mirrorMbbDensity_def]; simp only [Nat.not_lt.mpr hi, ↓reduceDIte]

/-- Exact horizontal reflection symmetry of `mirrorMbbDensity`: swapping `i` and `119 - i`
leaves the full-domain density unchanged. -/
theorem mirrorMbbDensity_reflect (ρ_half : MbbHalfElem → ℝ) (i : Fin 120) (j : Fin 20) :
    mirrorMbbDensity ρ_half (⟨119 - (i : ℕ), by omega⟩, j) = mirrorMbbDensity ρ_half (i, j) := by
  by_cases hi : (i : ℕ) < 60
  · rw [mirrorMbbDensity_apply_left ρ_half hi j,
      mirrorMbbDensity_apply_right ρ_half (by dsimp only; omega) j]
    congr 1; ext <;> simp; omega
  · have hge : 60 ≤ (i : ℕ) := Nat.le_of_not_lt hi
    rw [mirrorMbbDensity_apply_right ρ_half hge j,
      mirrorMbbDensity_apply_left ρ_half (by dsimp only; omega) j]

/-- `mirrorMbbDensity` preserves box admissibility `IsAdmissibleDensity ρmin` if and only if
`ρ_half` is admissible. -/
theorem isAdmissibleDensity_mirrorMbbDensity_iff (ρmin : ℝ) (ρ_half : MbbHalfElem → ℝ) :
    IsAdmissibleDensity ρmin (mirrorMbbDensity ρ_half) ↔ IsAdmissibleDensity ρmin ρ_half := by
  simp only [isAdmissibleDensity_iff]
  constructor
  · intro h e
    have hlt : (e.1 : ℕ) < 120 := by omega
    have hL := mirrorMbbDensity_apply_left ρ_half (i := (⟨e.1, hlt⟩ : Fin 120)) e.1.isLt e.2
    simpa [hL] using h (⟨e.1, hlt⟩, e.2)
  · intro h e
    by_cases hi : (e.1 : ℕ) < 60
    · rw [mirrorMbbDensity_apply_left ρ_half hi e.2]; exact h _
    · rw [mirrorMbbDensity_apply_right ρ_half (Nat.le_of_not_lt hi) e.2]; exact h _

/-- Preservation of `IsAdmissibleDensity benchMinDensity` by `mirrorMbbDensity`. -/
theorem isAdmissibleDensity_mirrorMbbDensity_bench {ρ_half : MbbHalfElem → ℝ}
    (hρ : IsAdmissibleDensity benchMinDensity ρ_half) :
    IsAdmissibleDensity benchMinDensity (mirrorMbbDensity ρ_half) :=
  (isAdmissibleDensity_mirrorMbbDensity_iff benchMinDensity ρ_half).mpr hρ

/-- Exact volume doubling under horizontal MBB reflection symmetry for unit-volume elements:
`∑ e : MbbFullElem, mirrorMbbDensity ρ_half e = 2 * ∑ e : MbbHalfElem, ρ_half e`. -/
theorem sum_mirrorMbbDensity (ρ_half : MbbHalfElem → ℝ) :
    (∑ e : MbbFullElem, mirrorMbbDensity ρ_half e) = 2 * ∑ e : MbbHalfElem, ρ_half e := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsplit : (∑ i : Fin 120, ∑ j : Fin 20, mirrorMbbDensity ρ_half (i, j)) =
      ∑ s : Fin 60 ⊕ Fin 60,
        ∑ j : Fin 20, mirrorMbbDensity ρ_half (splitFinEquiv 60 60 s, j) :=
    (Fintype.sum_equiv (splitFinEquiv 60 60)
      (fun s ↦ ∑ j : Fin 20, mirrorMbbDensity ρ_half (splitFinEquiv 60 60 s, j))
      (fun i ↦ ∑ j : Fin 20, mirrorMbbDensity ρ_half (i, j)) fun _ ↦ rfl).symm
  rw [hsplit, Fintype.sum_sum_type]
  have hL : (∑ i : Fin 60, ∑ j : Fin 20,
      mirrorMbbDensity ρ_half (splitFinEquiv 60 60 (Sum.inl i), j)) =
      ∑ i : Fin 60, ∑ j : Fin 20, ρ_half (i, j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : ((splitFinEquiv 60 60 (Sum.inl i) : Fin 120) : ℕ) < 60 := by
      simp [splitFinEquiv, i.isLt]
    rw [mirrorMbbDensity_apply_left ρ_half hi j]; rfl
  have hR : (∑ i : Fin 60, ∑ j : Fin 20,
      mirrorMbbDensity ρ_half (splitFinEquiv 60 60 (Sum.inr i), j)) =
      ∑ i : Fin 60, ∑ j : Fin 20, ρ_half (i, j) := by
    have hrew : (∑ i : Fin 60, ∑ j : Fin 20,
          mirrorMbbDensity ρ_half (splitFinEquiv 60 60 (Sum.inr i), j)) =
        ∑ i : Fin 60, ∑ j : Fin 20, ρ_half (i.rev, j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hi : 60 ≤ ((splitFinEquiv 60 60 (Sum.inr i) : Fin 120) : ℕ) := by simp [splitFinEquiv]
      rw [mirrorMbbDensity_apply_right ρ_half hi j]
      congr 2; ext; simp only [splitFinEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_natAdd,
        Fin.val_rev]; omega
    rw [hrew]
    exact Fintype.sum_equiv Fin.revPerm (fun i ↦ ∑ j : Fin 20, ρ_half (i.rev, j))
      (fun i ↦ ∑ j : Fin 20, ρ_half (i, j)) fun _ ↦ rfl
  rw [hL, hR]; ring

/-- Exact volume-fraction invariance between the full `120 × 20` MBB beam and the `60 × 20`
symmetry half-domain. -/
theorem mbbFull_volumeFraction_mirrorMbbDensity (ρ_half : MbbHalfElem → ℝ) :
    (∑ e : MbbFullElem, mirrorMbbDensity ρ_half e) / 2400 =
      (∑ e : MbbHalfElem, ρ_half e) / 1200 := by
  rw [sum_mirrorMbbDensity]; ring

/-- Mesh-volume doubling for any unit-volume MBB full and half `ElasticMesh` realizations. -/
theorem meshVolume_mirrorMbbDensity_of_unitVol {Dof₁ Dof₂ : Type*} [Fintype Dof₁] [DecidableEq Dof₁]
    [Fintype Dof₂] [DecidableEq Dof₂]
    (M_full : ElasticMesh MbbFullElem Dof₁) (M_half : ElasticMesh MbbHalfElem Dof₂)
    (hvol₁ : ∀ e, M_full.elemVol e = 1) (hvol₂ : ∀ e, M_half.elemVol e = 1)
    (ρ_half : MbbHalfElem → ℝ) :
    meshVolume M_full (mirrorMbbDensity ρ_half) = 2 * meshVolume M_half ρ_half := by
  simp only [meshVolume_def, hvol₁, hvol₂, one_mul, sum_mirrorMbbDensity]

/-- Exact `volumeFraction` equality for any unit-volume MBB full and half `ElasticMesh`
realizations. -/
theorem volumeFraction_mirrorMbbDensity_of_unitVol {Dof₁ Dof₂ : Type*} [Fintype Dof₁]
    [DecidableEq Dof₁] [Fintype Dof₂] [DecidableEq Dof₂]
    (M_full : ElasticMesh MbbFullElem Dof₁) (M_half : ElasticMesh MbbHalfElem Dof₂)
    (hvol₁ : ∀ e, M_full.elemVol e = 1) (hvol₂ : ∀ e, M_half.elemVol e = 1)
    (ρ_half : MbbHalfElem → ℝ) :
    volumeFraction M_full (mirrorMbbDensity ρ_half) = volumeFraction M_half ρ_half := by
  rw [volumeFraction_def, volumeFraction_def,
    meshVolume_mirrorMbbDensity_of_unitVol M_full M_half hvol₁ hvol₂ ρ_half]
  rw [show (∑ e : MbbFullElem, M_full.elemVol e) = 2400 by simp [hvol₁],
    show (∑ e : MbbHalfElem, M_half.elemVol e) = 1200 by simp [hvol₂]]; ring

end MbbBeam

/-! ### Section 4.2: L-Shaped Beam Mesh (`60 × 60`) with Passive `30 × 30` Void Quadrant -/

section LShapedBeam

/-- Finite-element index type `Fin 60 × Fin 60` of the L-shaped benchmark background grid (`3600`
elements). -/
abbrev LShapeGridElem : Type := Fin 60 × Fin 60

/-- Exact element count `3600` of the `60 × 60` L-shaped benchmark mesh. -/
theorem card_lShapeGridElem : Fintype.card LShapeGridElem = 3600 := by
  rw [Fintype.card_prod, Fintype.card_fin]

/-- Maximum allowable vertical displacement `u^0 = 100` at the loaded tip for the L-shaped
beam. -/
def lShapeAllowableDisp : ℝ := 100

/-- Definitional expansion of `lShapeAllowableDisp`. -/
theorem lShapeAllowableDisp_def : lShapeAllowableDisp = 100 := rfl

/-- Element centroid coordinates `(i + 1/2, j + 1/2)` in `[0, 60]²` for the L-shaped mesh. -/
def lShapeCenter (e : LShapeGridElem) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2]

/-- Definitional expansion of `lShapeCenter`. -/
theorem lShapeCenter_def (e : LShapeGridElem) :
    lShapeCenter e = WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2] := rfl

/-- Passive void-quadrant predicate identifying the removed upper-right `30 × 30` quadrant
`30 ≤ e.1 ∧ 30 ≤ e.2` of the `60 × 60` L-shaped mesh. -/
def IsLShapeVoidElem (e : LShapeGridElem) : Prop := 30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ)

/-- Decidability of `IsLShapeVoidElem`. -/
instance : DecidablePred IsLShapeVoidElem := fun e ↦
  inferInstanceAs (Decidable (30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ)))

/-- Definitional expansion of `IsLShapeVoidElem`. -/
theorem isLShapeVoidElem_def (e : LShapeGridElem) :
    IsLShapeVoidElem e = (30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ)) := rfl

/-- Simp characterization of `IsLShapeVoidElem`. -/
@[simp, grind =]
theorem isLShapeVoidElem_iff (e : LShapeGridElem) :
    IsLShapeVoidElem e ↔ 30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ) := Iff.rfl

private def lShapeUpperFinset : Finset (Fin 60) :=
  Finset.univ.filter fun i : Fin 60 ↦ 30 ≤ (i : ℕ)

private lemma card_lShapeUpperFinset : lShapeUpperFinset.card = 30 := by
  let f : Fin 30 ↪ Fin 60 := ⟨fun i ↦ splitFinEquiv 30 30 (Sum.inr i),
    fun _ _ h ↦ Sum.inr.inj ((splitFinEquiv 30 30).injective h)⟩
  have hmap : lShapeUpperFinset = Finset.univ.map f := by
    ext x; simp only [lShapeUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, f]
    refine ⟨fun hx ↦ ?_, by rintro ⟨k, rfl⟩; simp [splitFinEquiv]⟩
    rcases (splitFinEquiv 30 30).surjective x with ⟨k | k, hk⟩
    · have : (x : ℕ) < 30 := by rw [← hk]; simp [splitFinEquiv, k.isLt]
      omega
    · exact ⟨k, hk⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

private lemma filter_isLShapeVoidElem_eq_prod :
    Finset.univ.filter IsLShapeVoidElem = lShapeUpperFinset ×ˢ lShapeUpperFinset := by
  ext ⟨i, j⟩; simp [lShapeUpperFinset, isLShapeVoidElem_iff]

/-- Exact cardinality `900` (`1 / 4` of `3600`) of the passive upper-right void quadrant. -/
theorem card_lShapeVoidElems :
    (Finset.univ.filter fun e : LShapeGridElem ↦ 30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ)).card =
      900 := by
  rw [show (Finset.univ.filter fun e : LShapeGridElem ↦ 30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ)) =
      lShapeUpperFinset ×ˢ lShapeUpperFinset by ext ⟨i, j⟩; simp [lShapeUpperFinset],
    Finset.card_product, card_lShapeUpperFinset]

/-- Exact cardinality `2700` (`3 / 4` of `3600`) of the active L-shaped design region. -/
theorem card_lShapeActiveElems :
    (Finset.univ.filter fun e : LShapeGridElem ↦ ¬ IsLShapeVoidElem e).card = 2700 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset LShapeGridElem))
    (p := IsLShapeVoidElem)
  have hvoid : (Finset.univ.filter IsLShapeVoidElem).card = 900 := by
    rw [filter_isLShapeVoidElem_eq_prod, Finset.card_product, card_lShapeUpperFinset]
  have huniv : (Finset.univ : Finset LShapeGridElem).card = 3600 := card_lShapeGridElem
  omega

/-- Passive void-quadrant pinning projection setting element densities in the removed `30 × 30`
upper-right quadrant to `benchMinDensity = 0.001` while preserving active-region densities. -/
def pinLShapeVoid (ρ : LShapeGridElem → ℝ) (e : LShapeGridElem) : ℝ :=
  if 30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ) then benchMinDensity else ρ e

/-- Definitional expansion of `pinLShapeVoid`. -/
theorem pinLShapeVoid_def (ρ : LShapeGridElem → ℝ) (e : LShapeGridElem) :
    pinLShapeVoid ρ e =
      if 30 ≤ (e.1 : ℕ) ∧ 30 ≤ (e.2 : ℕ) then benchMinDensity else ρ e := rfl

/-- On passive void-quadrant elements, `pinLShapeVoid` evaluates to `benchMinDensity`. -/
theorem pinLShapeVoid_of_void (ρ : LShapeGridElem → ℝ) {e : LShapeGridElem}
    (he : IsLShapeVoidElem e) : pinLShapeVoid ρ e = benchMinDensity := by
  rw [pinLShapeVoid_def]; split_ifs with h
  · rfl
  · exact absurd ((isLShapeVoidElem_iff e).mp he) h

/-- On active L-shaped elements, `pinLShapeVoid` leaves `ρ e` unchanged. -/
theorem pinLShapeVoid_of_active (ρ : LShapeGridElem → ℝ) {e : LShapeGridElem}
    (he : ¬ IsLShapeVoidElem e) : pinLShapeVoid ρ e = ρ e := by
  rw [pinLShapeVoid_def]; split_ifs with h
  · exact absurd ((isLShapeVoidElem_iff e).mpr h) he
  · rfl

/-- Idempotence of the passive void-quadrant pinning projection. -/
theorem pinLShapeVoid_idem (ρ : LShapeGridElem → ℝ) :
    pinLShapeVoid (pinLShapeVoid ρ) = pinLShapeVoid ρ := by
  ext e; by_cases he : IsLShapeVoidElem e
  · rw [pinLShapeVoid_of_void _ he, pinLShapeVoid_of_void _ he]
  · rw [pinLShapeVoid_of_active _ he, pinLShapeVoid_of_active _ he]

/-- `pinLShapeVoid` preserves box admissibility `IsAdmissibleDensity benchMinDensity`. -/
theorem isAdmissibleDensity_pinLShapeVoid {ρ : LShapeGridElem → ℝ}
    (hρ : IsAdmissibleDensity benchMinDensity ρ) :
    IsAdmissibleDensity benchMinDensity (pinLShapeVoid ρ) := by
  rw [isAdmissibleDensity_iff] at hρ ⊢
  intro e; by_cases he : IsLShapeVoidElem e
  · rw [pinLShapeVoid_of_void ρ he, benchMinDensity_def]; exact ⟨le_rfl, by norm_num⟩
  · rw [pinLShapeVoid_of_active ρ he]; exact hρ e

/-- For any admissible density `ρ`, void pinning satisfies `pinLShapeVoid ρ e ≤ ρ e` pointwise.
-/
theorem pinLShapeVoid_le_of_admissible {ρ : LShapeGridElem → ℝ}
    (hρ : IsAdmissibleDensity benchMinDensity ρ) (e : LShapeGridElem) :
    pinLShapeVoid ρ e ≤ ρ e := by
  rw [isAdmissibleDensity_iff] at hρ
  by_cases he : IsLShapeVoidElem e
  · rw [pinLShapeVoid_of_void ρ he]; exact (hρ e).1
  · rw [pinLShapeVoid_of_active ρ he]

/-- Exact sum of pinned densities for the solid active L-shaped design (`ρ ≡ 1` on the active
region, `benchMinDensity` on the void quadrant). -/
theorem sum_pinLShapeVoid_one :
    (∑ e : LShapeGridElem, pinLShapeVoid (fun _ ↦ 1) e) = 2700 + 900 * benchMinDensity := by
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ f : Fin 60 → ℝ, (∑ i : Fin 60, f i) =
      (∑ i : Fin 30, f (splitFinEquiv 30 30 (Sum.inl i))) +
        ∑ i : Fin 30, f (splitFinEquiv 30 30 (Sum.inr i)) := fun f ↦ by
    rw [← (Fintype.sum_equiv (splitFinEquiv 30 30) _ f fun _ ↦ rfl), Fintype.sum_sum_type]
  have hact_l : ∀ (i : Fin 30) (j : Fin 60),
      pinLShapeVoid (fun _ ↦ 1) (splitFinEquiv 30 30 (Sum.inl i), j) = 1 := fun i j ↦ by
    refine pinLShapeVoid_of_active _ fun h ↦ ?_
    have hlt : ((splitFinEquiv 30 30 (Sum.inl i) : Fin 60) : ℕ) < 30 := by
      simp [splitFinEquiv, i.isLt]
    have hge := ((isLShapeVoidElem_iff _).mp h).1; dsimp only at hge; omega
  have hact_r : ∀ i j : Fin 30, pinLShapeVoid (fun _ ↦ 1)
      (splitFinEquiv 30 30 (Sum.inr i), splitFinEquiv 30 30 (Sum.inl j)) = 1 := fun i j ↦ by
    refine pinLShapeVoid_of_active _ fun h ↦ ?_
    have hlt : ((splitFinEquiv 30 30 (Sum.inl j) : Fin 60) : ℕ) < 30 := by
      simp [splitFinEquiv, j.isLt]
    have hge := ((isLShapeVoidElem_iff _).mp h).2; dsimp only at hge; omega
  have hvoid : ∀ i j : Fin 30, pinLShapeVoid (fun _ ↦ 1)
      (splitFinEquiv 30 30 (Sum.inr i), splitFinEquiv 30 30 (Sum.inr j)) =
      benchMinDensity := fun i j ↦ by
    refine pinLShapeVoid_of_void _ ?_; rw [isLShapeVoidElem_iff]; simp [splitFinEquiv]
  rw [hsplit]
  simp_rw [hact_l, hsplit (fun j ↦ pinLShapeVoid (fun _ ↦ 1) (splitFinEquiv 30 30 (Sum.inr _), j)),
    hact_r, hvoid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Maximum achievable volume fraction `(2700 + 900 * 0.001) / 3600 = 3001 / 4000` of a
void-pinned L-shaped design. -/
theorem lShape_volumeFraction_pinLShapeVoid_max :
    (∑ e : LShapeGridElem, pinLShapeVoid (fun _ ↦ 1) e) / 3600 = 3001 / 4000 := by
  rw [sum_pinLShapeVoid_one, benchMinDensity_def]; norm_num

/-- Minimum achievable volume fraction `1 / 1000` of a void-pinned L-shaped design. -/
theorem lShape_volumeFraction_pinLShapeVoid_min :
    (∑ e : LShapeGridElem, pinLShapeVoid (fun _ ↦ benchMinDensity) e) / 3600 = 1 / 1000 := by
  have hconst : (∑ e : LShapeGridElem, pinLShapeVoid (fun _ ↦ benchMinDensity) e) =
      ∑ _e : LShapeGridElem, benchMinDensity := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : IsLShapeVoidElem e
    · exact pinLShapeVoid_of_void _ he
    · exact pinLShapeVoid_of_active _ he
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_lShapeGridElem,
    benchMinDensity_def]; norm_num

/-- Every admissible void-pinned L-shaped density has volume fraction inside
`[1 / 1000, 3001 / 4000]`. -/
theorem lShape_volumeFraction_pinLShapeVoid_mem_Icc {ρ : LShapeGridElem → ℝ}
    (hρ : IsAdmissibleDensity benchMinDensity ρ) :
    (∑ e : LShapeGridElem, pinLShapeVoid ρ e) / 3600 ∈ Set.Icc (1 / 1000) (3001 / 4000) := by
  rw [isAdmissibleDensity_iff] at hρ
  refine ⟨?_, ?_⟩
  · rw [← lShape_volumeFraction_pinLShapeVoid_min]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ ↦ ?_) (by norm_num)
    by_cases he : IsLShapeVoidElem e
    · rw [pinLShapeVoid_of_void _ he, pinLShapeVoid_of_void _ he]
    · rw [pinLShapeVoid_of_active _ he, pinLShapeVoid_of_active _ he]; exact (hρ e).1
  · rw [← lShape_volumeFraction_pinLShapeVoid_max]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ ↦ ?_) (by norm_num)
    by_cases he : IsLShapeVoidElem e
    · rw [pinLShapeVoid_of_void _ he, pinLShapeVoid_of_void _ he]
    · rw [pinLShapeVoid_of_active _ he, pinLShapeVoid_of_active _ he]; exact (hρ e).2

/-- Achievable `volumeFraction` interval `[1 / 1000, 3001 / 4000]` for any unit-volume
L-shaped `ElasticMesh`. -/
theorem volumeFraction_pinLShapeVoid_mem_Icc_of_unitVol {Dof : Type*} [Fintype Dof]
    [DecidableEq Dof] (M : ElasticMesh LShapeGridElem Dof) (hvol : ∀ e, M.elemVol e = 1)
    {ρ : LShapeGridElem → ℝ} (hρ : IsAdmissibleDensity benchMinDensity ρ) :
    volumeFraction M (pinLShapeVoid ρ) ∈ Set.Icc (1 / 1000) (3001 / 4000) := by
  have htot : (∑ e : LShapeGridElem, M.elemVol e) = 3600 := by simp [hvol]
  rw [volumeFraction_def, meshVolume_def, htot]
  simpa only [hvol, one_mul] using lShape_volumeFraction_pinLShapeVoid_mem_Icc hρ

end LShapedBeam

/-! ### Concrete `Q_1` Meshes, KL Modes, and Joint Intended-Domain Non-Vacuity -/

section ConcreteQ1AndNonVacuity

/-- Concrete non-degenerate `3 × 3` bilinear `Q_1` finite-element mesh (`9` elements, `4`
interior DOFs) constructed via `q1GridElasticMesh`. -/
def benchSmallQ1Mesh : ElasticMesh (Fin 3 × Fin 3) (Fin 2 × Fin 2) :=
  q1GridElasticMesh 2 0 one_pos

/-- Definitional expansion of `benchSmallQ1Mesh`. -/
theorem benchSmallQ1Mesh_def : benchSmallQ1Mesh = q1GridElasticMesh 2 0 one_pos := rfl

/-- Exact `60 × 60` bilinear `Q_1` finite-element mesh (`3600` elements, `3481` interior DOFs)
constructed via `q1GridElasticMesh`. -/
def lShapeFullQ1Mesh : ElasticMesh LShapeGridElem (Fin 59 × Fin 59) :=
  q1GridElasticMesh 59 0 one_pos

/-- Definitional expansion of `lShapeFullQ1Mesh`. -/
theorem lShapeFullQ1Mesh_def : lShapeFullQ1Mesh = q1GridElasticMesh 59 0 one_pos := rfl

/-- General `(m + 2) × (m + 2)` multi-DOF square bilinear `Q_1` finite-element mesh constructed
via `q1GridElasticMesh`. -/
def benchSquareQ1Mesh (m : ℕ) :
    ElasticMesh (Fin (m + 2) × Fin (m + 2)) (Fin (m + 1) × Fin (m + 1)) :=
  q1GridElasticMesh (m + 1) 0 one_pos

/-- Definitional expansion of `benchSquareQ1Mesh`. -/
theorem benchSquareQ1Mesh_def (m : ℕ) :
    benchSquareQ1Mesh m = q1GridElasticMesh (m + 1) 0 one_pos := rfl

/-- Transparent unit-volume `3 × 3` `Q_1` bilinear mesh built directly from `q1CellUnitStiffness`
and `Matrix.q1Stiffness2D`. -/
def benchSmallUnitQ1Mesh : ElasticMesh (Fin 3 × Fin 3) (Fin 2 × Fin 2) where
  elemVol := fun _ ↦ 1
  unitStiffness := fun e ↦ q1CellUnitStiffness 2 0 1 e.1 e.2
  unitStiffness_posSemidef := fun e ↦ posSemidef_q1CellUnitStiffness 2 0 zero_le_one e.1 e.2
  elemVol_pos := fun _ ↦ one_pos
  sum_unitStiffness_posDef := by
    rw [sum_q1CellUnitStiffness_eq_q1Stiffness2D]; exact Matrix.posDef_q1Stiffness2D 2 one_pos

/-- Transparent unit-volume `60 × 60` `Q_1` bilinear mesh on `LShapeGridElem` built directly
from `q1CellUnitStiffness`. -/
def lShapeUnitQ1Mesh : ElasticMesh LShapeGridElem (Fin 59 × Fin 59) where
  elemVol := fun _ ↦ 1
  unitStiffness := fun e ↦ q1CellUnitStiffness 59 0 1 e.1 e.2
  unitStiffness_posSemidef := fun e ↦ posSemidef_q1CellUnitStiffness 59 0 zero_le_one e.1 e.2
  elemVol_pos := fun _ ↦ one_pos
  sum_unitStiffness_posDef := by
    rw [sum_q1CellUnitStiffness_eq_q1Stiffness2D]; exact Matrix.posDef_q1Stiffness2D 59 one_pos

/-- Maximum achievable `volumeFraction` on `lShapeUnitQ1Mesh` under void pinning is
`3001 / 4000`. -/
theorem lShapeUnitQ1Mesh_volumeFraction_max :
    volumeFraction lShapeUnitQ1Mesh (pinLShapeVoid (fun _ ↦ 1)) = 3001 / 4000 := by
  have hvol : ∀ e : LShapeGridElem, lShapeUnitQ1Mesh.elemVol e = 1 := fun _ ↦ rfl
  have htot : (∑ e : LShapeGridElem, lShapeUnitQ1Mesh.elemVol e) = 3600 := by simp [hvol]
  rw [volumeFraction_def, meshVolume_def, htot]
  simpa only [hvol, one_mul] using lShape_volumeFraction_pinLShapeVoid_max

/-- Element centroids `(i + 1/2, j + 1/2)` in `[0, 3]²` for the `3 × 3` `Q_1` grid. -/
def benchSmallCenter (e : Fin 3 × Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2]

/-- Definitional expansion of `benchSmallCenter`. -/
theorem benchSmallCenter_def (e : Fin 3 × Fin 3) :
    benchSmallCenter e = WithLp.toLp 2 ![((e.1 : ℕ) : ℝ) + 1 / 2, ((e.2 : ℕ) : ℝ) + 1 / 2] := rfl

/-- Raw non-constant admissible density field on the `3 × 3` grid (`1 / 2` at `(0, 0)`, `1`
elsewhere). -/
def benchSmallRawDensity (e : Fin 3 × Fin 3) : ℝ := if e = (0, 0) then 1 / 2 else 1

/-- Definitional expansion of `benchSmallRawDensity`. -/
theorem benchSmallRawDensity_def (e : Fin 3 × Fin 3) :
    benchSmallRawDensity e = if e = (0, 0) then 1 / 2 else 1 := rfl

/-- Filtered density field on any `3 × 3` `ElasticMesh` produced by applying the cone density
filter (`r_min = 1.5`) to `benchSmallRawDensity`. -/
def benchSmallFilteredDensity (elemVol : Fin 3 × Fin 3 → ℝ) (e : Fin 3 × Fin 3) : ℝ :=
  filteredDensity benchSmallCenter elemVol benchFilterRadius benchSmallRawDensity e

/-- Definitional expansion of `benchSmallFilteredDensity`. -/
theorem benchSmallFilteredDensity_def (elemVol : Fin 3 × Fin 3 → ℝ) (e : Fin 3 × Fin 3) :
    benchSmallFilteredDensity elemVol e =
      filteredDensity benchSmallCenter elemVol benchFilterRadius benchSmallRawDensity e := rfl

private lemma benchSmallRawDensity_admissible :
    IsAdmissibleDensity benchMinDensity benchSmallRawDensity := by
  rw [isAdmissibleDensity_iff]; intro e; rw [benchSmallRawDensity_def, benchMinDensity_def]
  split_ifs <;> constructor <;> norm_num

/-- `benchSmallFilteredDensity` satisfies `IsAdmissibleDensity benchMinDensity` whenever element
volumes are positive. -/
theorem benchSmallFilteredDensity_admissible {elemVol : Fin 3 × Fin 3 → ℝ}
    (hvol : ∀ e, 0 < elemVol e) :
    IsAdmissibleDensity benchMinDensity (benchSmallFilteredDensity elemVol) := by
  rw [show benchSmallFilteredDensity elemVol =
      filteredDensity benchSmallCenter elemVol benchFilterRadius benchSmallRawDensity from
    funext (benchSmallFilteredDensity_def elemVol)]
  exact isAdmissibleDensity_filteredDensity benchSmallCenter
    (by rw [benchFilterRadius_def]; norm_num) hvol benchSmallRawDensity_admissible

/-- Pointwise lower bound `1 / 2 ≤ benchSmallFilteredDensity elemVol e`. -/
theorem benchSmallFilteredDensity_ge_half {elemVol : Fin 3 × Fin 3 → ℝ}
    (hvol : ∀ e, 0 < elemVol e) (e : Fin 3 × Fin 3) :
    1 / 2 ≤ benchSmallFilteredDensity elemVol e := by
  have hr : 0 < benchFilterRadius := by rw [benchFilterRadius_def]; norm_num
  have hraw : ∀ j : Fin 3 × Fin 3, 1 / 2 ≤ benchSmallRawDensity j := fun j ↦ by
    rw [benchSmallRawDensity_def]; split_ifs <;> norm_num
  rw [benchSmallFilteredDensity_def, ← filteredDensity_const benchSmallCenter hr hvol (1 / 2) e]
  exact filteredDensity_mono benchSmallCenter (fun j ↦ (hvol j).le) benchFilterRadius hraw e

/-- Outside the filter cone of `(0, 0)`, `benchSmallFilteredDensity` at `(2, 2)` equals `1`. -/
theorem benchSmallFilteredDensity_two_two {elemVol : Fin 3 × Fin 3 → ℝ}
    (hvol : ∀ e, 0 < elemVol e) :
    benchSmallFilteredDensity elemVol (2, 2) = 1 := by
  have hr : 0 < benchFilterRadius := by rw [benchFilterRadius_def]; norm_num
  have hdist : benchFilterRadius ≤ dist (benchSmallCenter (2, 2)) (benchSmallCenter (0, 0)) := by
    have hcomp := PiLp.norm_apply_le (benchSmallCenter (2, 2) - benchSmallCenter (0, 0)) 0
    have hcoord : ‖(benchSmallCenter (2, 2) - benchSmallCenter (0, 0)) 0‖ = 2 := by
      rw [PiLp.sub_apply, benchSmallCenter_def, benchSmallCenter_def]
      simp only [Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
        Nat.cast_ofNat, Nat.zero_mod, Nat.cast_zero, zero_add]; norm_num
    rw [dist_eq_norm]; linarith [show benchFilterRadius ≤ 2 by rw [benchFilterRadius_def]; norm_num]
  have hw0 := coneFilterWeight_eq_zero_of_le_dist benchSmallCenter hdist
  have hden := sum_coneFilterWeight_mul_pos benchSmallCenter hr hvol (2, 2)
  rw [benchSmallFilteredDensity_def, filteredDensity_def, show (∑ j : Fin 3 × Fin 3,
      coneFilterWeight benchSmallCenter benchFilterRadius (2, 2) j * elemVol j *
        benchSmallRawDensity j) =
      ∑ j : Fin 3 × Fin 3, coneFilterWeight benchSmallCenter benchFilterRadius (2, 2) j *
        elemVol j from Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : j = (0, 0)
    · subst hj; rw [hw0]; simp
    · rw [benchSmallRawDensity_def]; simp only [hj, ↓reduceIte, mul_one], div_self hden.ne']

/-- At the perturbed element `(0, 0)`, `benchSmallFilteredDensity` is strictly less than `1`,
proving the filtered design is genuinely non-constant. -/
theorem benchSmallFilteredDensity_zero_zero_lt_one {elemVol : Fin 3 × Fin 3 → ℝ}
    (hvol : ∀ e, 0 < elemVol e) :
    benchSmallFilteredDensity elemVol (0, 0) < 1 := by
  have hr : 0 < benchFilterRadius := by rw [benchFilterRadius_def]; norm_num
  have hden : 0 < ∑ j : Fin 3 × Fin 3,
      coneFilterWeight benchSmallCenter benchFilterRadius (0, 0) j * elemVol j :=
    sum_coneFilterWeight_mul_pos benchSmallCenter hr hvol (0, 0)
  rw [benchSmallFilteredDensity_def, filteredDensity_def, div_lt_one hden]
  refine Finset.sum_lt_sum ?_ ⟨(0, 0), Finset.mem_univ _, ?_⟩
  · intro j _
    have hraw : benchSmallRawDensity j ≤ 1 := by
      rw [benchSmallRawDensity_def]; split_ifs <;> norm_num
    nlinarith [mul_nonneg (coneFilterWeight_nonneg benchSmallCenter benchFilterRadius (0, 0) j)
      (hvol j).le]
  · rw [coneFilterWeight_self_of_nonneg benchSmallCenter hr.le (0, 0), benchSmallRawDensity_def]
    simp only [↓reduceIte]; nlinarith [hvol (0, 0), hr]

/-- Non-constancy of `benchSmallFilteredDensity` on any `3 × 3` mesh with positive volumes. -/
theorem benchSmallFilteredDensity_nonconst {elemVol : Fin 3 × Fin 3 → ℝ}
    (hvol : ∀ e, 0 < elemVol e) :
    benchSmallFilteredDensity elemVol (0, 0) ≠ benchSmallFilteredDensity elemVol (2, 2) := by
  rw [benchSmallFilteredDensity_two_two hvol]
  exact (benchSmallFilteredDensity_zero_zero_lt_one hvol).ne

/-- Existence of the first two cosine eigenfrequencies and strictly positive tensor-product
Fredholm eigenvalues for `expCov2D benchCorrLength benchCorrLength` on `[0, 3]²`. -/
theorem exists_benchExpCov2D_eigenmodes :
    ∃ (lam : Fin 2 → ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ i, 0 < lam i) ∧
      (∀ (i : Fin 2) (s : EuclideanSpace ℝ (Fin 2)),
        s 0 ∈ Set.Icc (0 : ℝ) 3 → s 1 ∈ Set.Icc (0 : ℝ) 3 →
        ∫ x₁ in (0 : ℝ)..3, ∫ x₂ in (0 : ℝ)..3,
          expCov2D benchCorrLength benchCorrLength s (WithLp.toLp 2 ![x₁, x₂]) *
            φ i (WithLp.toLp 2 ![x₁, x₂]) = lam i * φ i s) := by
  have ha : (0 : ℝ) < 3 / 2 := by norm_num
  have hl : 0 < benchCorrLength := by rw [benchCorrLength_def]; norm_num
  obtain ⟨ω₁, _, hω₁_eq, _⟩ := exists_expCov1D_cos_eigenfreq ha hl
  let g : ℝ → ℝ := fun ω ↦ benchCorrLength * ω * Real.sin (ω * (3 / 2)) - Real.cos (ω * (3 / 2))
  have hg_lo : 0 < g (Real.pi / (3 / 2)) := by
    simp [g, show Real.pi / (3 / 2) * (3 / 2) = Real.pi by ring]
  have hg_hi : g (3 * Real.pi / (2 * (3 / 2))) < 0 := by
    have harg : 3 * Real.pi / (2 * (3 / 2)) * (3 / 2) = 3 * Real.pi / 2 := by ring
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [g, harg, hsin, hcos, mul_neg_one, sub_zero, neg_lt_zero]
    have hpi : 0 < Real.pi := Real.pi_pos; positivity
  obtain ⟨ω₂, _, hω₂_sub⟩ := intermediate_value_Ioo' (by nlinarith [Real.pi_pos])
    (by fun_prop : Continuous g).continuousOn ⟨hg_hi, hg_lo⟩
  have hω₂_eq := sub_eq_zero.mp hω₂_sub
  let lam₁ := 2 * benchCorrLength / (1 + benchCorrLength ^ 2 * ω₁ ^ 2)
  let lam₂ := 2 * benchCorrLength / (1 + benchCorrLength ^ 2 * ω₂ ^ 2)
  have hlam₁_pos : 0 < lam₁ := by dsimp [lam₁]; positivity
  have hlam₂_pos : 0 < lam₂ := by dsimp [lam₂]; positivity
  let ψ : Fin 2 → ℝ → ℝ :=
    ![fun x ↦ Real.cos (ω₁ * (x - 3 / 2)), fun x ↦ Real.cos (ω₂ * (x - 3 / 2))]
  let lam : Fin 2 → ℝ := ![lam₁ * lam₁, lam₂ * lam₁]
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun s ↦ ψ 0 (s 0) * ψ 0 (s 1), fun s ↦ ψ 1 (s 0) * ψ 0 (s 1)]
  have h1d : ∀ (k : Fin 2) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 3 →
      ∫ t in (0 : ℝ)..3, expCov1D benchCorrLength s t * ψ k t =
        (if k = 0 then lam₁ else lam₂) * ψ k s := by
    intro k s hs
    have hs' : s - 3 / 2 ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hshift : (∫ t in (0 : ℝ)..3, expCov1D benchCorrLength s t * ψ k t) =
        ∫ u in (-(3 / 2 : ℝ))..(3 / 2), expCov1D benchCorrLength (s - 3 / 2) u *
            Real.cos ((if k = 0 then ω₁ else ω₂) * u) := by
      have hsub := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := (3 : ℝ))
        (fun u ↦ expCov1D benchCorrLength (s - 3 / 2) u *
          Real.cos ((if k = 0 then ω₁ else ω₂) * u)) (3 / 2)
      rw [show (0 : ℝ) - 3 / 2 = -(3 / 2) by norm_num,
        show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcov : expCov1D benchCorrLength (s - 3 / 2) (t - 3 / 2) =
          expCov1D benchCorrLength s t := by simp only [expCov1D_apply]; congr 2; ring_nf
      rw [hcov]; fin_cases k <;> simp [ψ]
    rw [hshift]; fin_cases k
    · simpa [ψ] using intervalIntegral_expCov1D_mul_cos hl.ne' hω₁_eq hs'
    · simpa [ψ] using intervalIntegral_expCov1D_mul_cos hl.ne' hω₂_eq hs'
  refine ⟨lam, φ, fun i ↦ by
    fin_cases i
    · exact mul_pos hlam₁_pos hlam₁_pos
    · exact mul_pos hlam₂_pos hlam₁_pos, ?_⟩
  intro i s hs0 hs1
  have hinner : ∀ x₁ : ℝ, (∫ x₂ in (0 : ℝ)..3,
        expCov2D benchCorrLength benchCorrLength s (WithLp.toLp 2 ![x₁, x₂]) *
          φ i (WithLp.toLp 2 ![x₁, x₂])) =
      (expCov1D benchCorrLength (s 0) x₁ * ψ (if i = 0 then 0 else 1) x₁) *
        (lam₁ * ψ 0 (s 1)) := by
    intro x₁
    have hrew : (fun x₂ ↦ expCov2D benchCorrLength benchCorrLength s (WithLp.toLp 2 ![x₁, x₂]) *
          φ i (WithLp.toLp 2 ![x₁, x₂])) =
        fun x₂ ↦ (expCov1D benchCorrLength (s 0) x₁ * ψ (if i = 0 then 0 else 1) x₁) *
          (expCov1D benchCorrLength (s 1) x₂ * ψ 0 x₂) := by
      ext x₂; rw [expCov2D_eq_mul_expCov1D]; fin_cases i <;> simp [φ, ψ] <;> ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have h1 := h1d 0 (s 1) hs1; simp only [↓reduceIte] at h1; rw [h1]
  simp_rw [hinner]; rw [intervalIntegral.integral_mul_const]
  fin_cases i
  · change (∫ x in (0 : ℝ)..3, expCov1D benchCorrLength (s 0) x * ψ 0 x) *
      (lam₁ * ψ 0 (s 1)) = lam 0 * φ 0 s
    have h0 := h1d 0 (s 0) hs0; simp only [↓reduceIte] at h0; rw [h0]; simp [lam, φ, ψ]; ring
  · change (∫ x in (0 : ℝ)..3, expCov1D benchCorrLength (s 0) x * ψ 1 x) *
      (lam₁ * ψ 0 (s 1)) = lam 1 * φ 1 s
    have h1 := h1d 1 (s 0) hs0; simp only [Fin.reduceEq, ↓reduceIte] at h1
    rw [h1]; simp [lam, φ, ψ]; ring

/-- Truncated 2-mode Karhunen–Loève random field on `EuclideanSpace ℝ (Fin 2)`. -/
def benchKlRandomField {Ω : Type*} (Ξ : Ω → EuclideanSpace ℝ (Fin 2))
    (lam : Fin 2 → ℝ) (e : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  klTruncatedField (fun _ ↦ 0) lam (fun i ω ↦ Ξ ω i) e ω x

/-- Definitional expansion of `benchKlRandomField`. -/
theorem benchKlRandomField_def {Ω : Type*} (Ξ : Ω → EuclideanSpace ℝ (Fin 2))
    (lam : Fin 2 → ℝ) (e : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin 2)) :
    benchKlRandomField Ξ lam e ω x =
      klTruncatedField (fun _ ↦ 0) lam (fun i ω ↦ Ξ ω i) e ω x := rfl

/-- Uniform-CDF random Young's modulus field `E(ω, el) = a + (b - a) * Φ(y(ω, center el))`. -/
def benchUniformModulusField {Ω Elem : Type*} (Ξ : Ω → EuclideanSpace ℝ (Fin 2))
    (lam : Fin 2 → ℝ) (e : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (center : Elem → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (ω : Ω) (el : Elem) : ℝ :=
  a + (b - a) * cdf (gaussianReal 0 1) (benchKlRandomField Ξ lam e ω (center el))

/-- Definitional expansion of `benchUniformModulusField`. -/
theorem benchUniformModulusField_def {Ω Elem : Type*} (Ξ : Ω → EuclideanSpace ℝ (Fin 2))
    (lam : Fin 2 → ℝ) (e : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (center : Elem → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (ω : Ω) (el : Elem) :
    benchUniformModulusField Ξ lam e center a b ω el =
      a + (b - a) * cdf (gaussianReal 0 1) (benchKlRandomField Ξ lam e ω (center el)) := rfl

/-- Pointwise bounds `a ≤ E(ω, el) ≤ b` for `benchUniformModulusField` whenever `a ≤ b`. -/
theorem benchUniformModulusField_mem_Icc {Ω Elem : Type*} (Ξ : Ω → EuclideanSpace ℝ (Fin 2))
    (lam : Fin 2 → ℝ) (e : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a ≤ b) (ω : Ω) (el : Elem) :
    benchUniformModulusField Ξ lam e center a b ω el ∈ Set.Icc a b := by
  rw [benchUniformModulusField_def]
  have hΦ_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
    (benchKlRandomField Ξ lam e ω (center el))
  have hΦ_lt := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero
    (benchKlRandomField Ξ lam e ω (center el))
  exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hab) hΦ_pos.le],
    by nlinarith [sub_nonneg.mpr hab]⟩

private lemma poissonTridiagEigenvalue_two_val (k : Fin 2) :
    poissonTridiagEigenvalue 2 k = if k = 0 then 1 else 3 := by
  rw [poissonTridiagEigenvalue_apply]; fin_cases k
  · rw [show Real.pi * ((0 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]; norm_num
  · rw [show Real.pi * ((1 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

private lemma massTridiagEigenvalue_two_val (k : Fin 2) :
    massTridiagEigenvalue 2 k = if k = 0 then 5 else 3 := by
  rw [massTridiagEigenvalue_apply]; fin_cases k
  · rw [show Real.pi * ((0 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]; norm_num
  · rw [show Real.pi * ((1 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

/-- Exact spectrum of `q1Stiffness2D 2 1`: `5 / 3` at mode `(0, 0)` and `3` at the other three
modes. -/
theorem q1Stiffness2DEigenvalue_two_one (k : Fin 2 × Fin 2) :
    q1Stiffness2DEigenvalue 2 1 k = if k = (0, 0) then 5 / 3 else 3 := by
  rw [q1Stiffness2DEigenvalue_eq_of_ne_zero 2 one_ne_zero k,
    poissonTridiagEigenvalue_two_val, poissonTridiagEigenvalue_two_val,
    massTridiagEigenvalue_two_val, massTridiagEigenvalue_two_val]
  rcases k with ⟨k₁, k₂⟩; fin_cases k₁ <;> fin_cases k₂ <;> norm_num

private lemma inv_q1Stiffness2D_two_one_eq :
    (Matrix.q1Stiffness2D 2 1)⁻¹ =
      Matrix.dstMatrix2D 2 *
        Matrix.diagonal (fun k ↦ (Matrix.q1Stiffness2DEigenvalue 2 1 k)⁻¹) *
        Matrix.dstMatrix2D 2 := by
  let S := Matrix.dstMatrix2D 2; let K := Matrix.q1Stiffness2D 2 1
  let d := Matrix.q1Stiffness2DEigenvalue 2 1
  have hK : K = S * Matrix.diagonal d * S := by
    calc K = (S * S) * K * (S * S) := by rw [Matrix.dstMatrix2D_mul_self]; simp
      _ = S * ((S * K * S) * S) := by
          rw [Matrix.mul_assoc S S K, Matrix.mul_assoc S (S * K) (S * S),
            ← Matrix.mul_assoc (S * K) S S]
      _ = S * Matrix.diagonal d * S := by
          rw [Matrix.dstMatrix2D_mul_q1Stiffness2D_mul_dstMatrix2D 2 1, ← Matrix.mul_assoc]
  refine Matrix.inv_eq_right_inv ?_
  have hd : Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (Matrix.q1Stiffness2DEigenvalue_pos 2 one_ne_zero i).ne'
    · simp [hij]
  calc K * (S * Matrix.diagonal (fun k ↦ (d k)⁻¹) * S)
      = S * (Matrix.diagonal d * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * S)) := by
          rw [hK]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S S, Matrix.dstMatrix2D_mul_self, Matrix.one_mul]
    _ = 1 := by
          rw [← Matrix.mul_assoc (Matrix.diagonal d), hd, Matrix.one_mul,
            Matrix.dstMatrix2D_mul_self]

private lemma dotProduct_inv_q1Stiffness2D_two_one_spectral (f : Fin 2 × Fin 2 → ℝ) :
    f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) =
        ∑ k, (Matrix.q1Stiffness2DEigenvalue 2 1 k)⁻¹ * (Matrix.dstMatrix2D 2 *ᵥ f) k ^ 2 ∧
      f ⬝ᵥ f = ∑ k, (Matrix.dstMatrix2D 2 *ᵥ f) k ^ 2 := by
  let S := Matrix.dstMatrix2D 2
  let Dinv := Matrix.diagonal (fun k ↦ (Matrix.q1Stiffness2DEigenvalue 2 1 k)⁻¹)
  have hS_symm : Sᵀ = S := Matrix.transpose_dstMatrix2D 2
  refine ⟨?_, ?_⟩
  · have hmul : (S * Dinv * S) *ᵥ f = S *ᵥ (Dinv *ᵥ (S *ᵥ f)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [inv_q1Stiffness2D_two_one_eq, show S * Dinv * S = Matrix.dstMatrix2D 2 * Dinv * S from rfl,
      hmul, dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
    simp only [Dinv, dotProduct, mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have hdot : (S *ᵥ f) ⬝ᵥ (S *ᵥ f) = f ⬝ᵥ f := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm, Matrix.mulVec_mulVec,
        Matrix.dstMatrix2D_mul_self, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot.symm

/-- Spectral upper bound `f ⬝ᵥ ((q1Stiffness2D 2 1)⁻¹ *ᵥ f) ≤ (3 / 5) * (f ⬝ᵥ f)` on `Fin 2 ×
Fin 2`. -/
theorem dotProduct_inv_q1Stiffness2D_two_one_le (f : Fin 2 × Fin 2 → ℝ) :
    f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) ≤ (3 / 5) * (f ⬝ᵥ f) := by
  obtain ⟨hq, hn⟩ := dotProduct_inv_q1Stiffness2D_two_one_spectral f
  rw [hq, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [q1Stiffness2DEigenvalue_two_one]; split_ifs <;> norm_num

/-- Spectral lower bound `(1 / 3) * (f ⬝ᵥ f) ≤ f ⬝ᵥ ((q1Stiffness2D 2 1)⁻¹ *ᵥ f)` on `Fin 2 ×
Fin 2`. -/
theorem le_dotProduct_inv_q1Stiffness2D_two_one (f : Fin 2 × Fin 2 → ℝ) :
    (1 / 3) * (f ⬝ᵥ f) ≤ f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) := by
  obtain ⟨hq, hn⟩ := dotProduct_inv_q1Stiffness2D_two_one_spectral f
  rw [hq, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [q1Stiffness2DEigenvalue_two_one]; split_ifs <;> norm_num

private lemma inv_smul_posDef {I : Type*} [Fintype I] [DecidableEq I] {c : ℝ} (hc : 0 < c)
    {A : Matrix I I ℝ} (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)]

private lemma equilibriumDisp_const_scale {Elem Dof : Type*} [Fintype Elem] [Fintype Dof]
    [DecidableEq Dof] (M : ElasticMesh Elem Dof) {p ρc Ec : ℝ}
    (hρ : 0 < ρc) (hE : 0 < Ec) (f : Dof → ℝ) :
    equilibriumDisp M p (fun _ ↦ ρc) (fun _ ↦ Ec) f =
      (simpModulus ρc Ec p)⁻¹ • ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) := by
  have hK : assembledStiffness M p (fun _ ↦ ρc) (fun _ ↦ Ec) =
      simpModulus ρc Ec p • ∑ e, M.unitStiffness e := by
    rw [assembledStiffness_def, ← Finset.smul_sum]
  rw [equilibriumDisp_def, hK,
    inv_smul_posDef (simpModulus_pos (p := p) hρ hE) M.sum_unitStiffness_posDef, Matrix.smul_mulVec]

private lemma not_posSemidef_expCov2DLiteralLine1_benchSmall :
    ¬ (Matrix.of fun i j : Fin 3 × Fin 3 ↦
        expCov2DLiteralLine1 benchCorrLength benchCorrLength
          (benchSmallCenter i) (benchSmallCenter j)).PosSemidef := by
  let K := Matrix.of fun i j : Fin 3 × Fin 3 ↦
    expCov2DLiteralLine1 benchCorrLength benchCorrLength (benchSmallCenter i) (benchSmallCenter j)
  let v : Fin 3 × Fin 3 → ℝ := fun e ↦ if e = (0, 0) then 1 else if e = (1, 1) then -1 else 0
  intro hpsd
  have hge : 0 ≤ v ⬝ᵥ (K *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  have h01 : (0, 0) ≠ ((1, 1) : Fin 3 × Fin 3) := by decide
  have hmul : ∀ i, (K *ᵥ v) i = K i (0, 0) - K i (1, 1) := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0, 0)),
      Finset.sum_eq_single (1, 1) (fun j hj hne ↦ by simp [v, (Finset.mem_erase.mp hj).1, hne])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩) h)]
    simp only [v, ↓reduceIte, h01.symm]; ring
  have hquad : v ⬝ᵥ (K *ᵥ v) = K (0, 0) (0, 0) + K (1, 1) (1, 1) -
      K (0, 0) (1, 1) - K (1, 1) (0, 0) := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0, 0)),
      Finset.sum_eq_single (1, 1) (fun i hi hne ↦ by simp [v, (Finset.mem_erase.mp hi).1, hne])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩) h),
      hmul (0, 0), hmul (1, 1)]
    simp only [v, ↓reduceIte, h01.symm]; ring
  have hk01 : K (0, 0) (1, 1) = Real.exp (25 / 9) := by
    simp only [K, Matrix.of_apply, expCov2DLiteralLine1_apply, benchSmallCenter_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, benchCorrLength_def]; norm_num
  have hk10 : K (1, 1) (0, 0) = Real.exp (25 / 9) := by
    simp only [K, Matrix.of_apply, expCov2DLiteralLine1_apply, benchSmallCenter_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, benchCorrLength_def]; norm_num
  rw [hquad, show K (0, 0) (0, 0) = 1 by simp [K, expCov2DLiteralLine1_apply],
    show K (1, 1) (1, 1) = 1 by simp [K, expCov2DLiteralLine1_apply], hk01, hk10] at hge
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 25 / 9)]

private lemma benchmark_dto_rbto_package
    (M : ElasticMesh (Fin 3 × Fin 3) (Fin 2 × Fin 2))
    (lam : Fin 2 → ℝ) (modes : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u0_val : ℝ)
    (hdisp_le : ∀ {E₀ : Fin 3 × Fin 3 → ℝ}, (∀ e, 1 ≤ E₀ e) →
      equilibriumDisp M benchSimpPenalty (benchSmallFilteredDensity M.elemVol) E₀
        (Pi.single (0, 0) 1) (0, 0) ≤ u0_val)
    (hdisp_void_gt : ∀ {E₀ : Fin 3 × Fin 3 → ℝ}, (∀ e, 1 ≤ E₀ e) → (∀ e, E₀ e ≤ 17 / 10) →
      u0_val < equilibriumDisp M benchSimpPenalty (fun _ ↦ benchMinDensity) E₀
        (Pi.single (0, 0) 1) (0, 0)) :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → Fin 3 × Fin 3 → ℝ :=
      fun k ω e ↦ benchUniformModulusField id lam modes benchSmallCenter
        (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
    (∀ k : Fin 4,
      IsDtoFeasible M benchSimpPenalty benchMinDensity
        (fun _ ↦ benchDtoMeanModuli k) (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0))
        (fun _ : Fin 1 ↦ u0_val) (benchSmallFilteredDensity M.elemVol) ∧
      ¬ IsDtoFeasible M benchSimpPenalty benchMinDensity
        (fun _ ↦ benchDtoMeanModuli k) (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0))
        (fun _ : Fin 1 ↦ u0_val) (fun _ ↦ benchMinDensity)) ∧
    (∀ (i : Fin 3) (k : Fin 4),
      IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
        (E k) (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ u0_val)
        (fun _ ↦ targetFailureProb (benchReliabilityTargets i))
        (benchSmallFilteredDensity M.elemVol) ∧
      ¬ IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
        (E k) (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ u0_val)
        (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) (fun _ ↦ benchMinDensity)) ∧
    (∀ (k : Fin 4) {i₁ i₂ : Fin 3}, i₁ ≤ i₂ →
      optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k)
        (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ u0_val)
        (fun _ ↦ targetFailureProb (benchReliabilityTargets i₁)) ≤
      optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k)
        (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ u0_val)
        (fun _ ↦ targetFailureProb (benchReliabilityTargets i₂))) ∧
    (∀ (i : Fin 3) {k₁ k₂ : Fin 4}, k₁ ≤ k₂ →
      optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₂)
        (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ u0_val)
        (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ≤
      optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₁)
        (Pi.single (0, 0) 1) (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ u0_val)
        (fun _ ↦ targetFailureProb (benchReliabilityTargets i))) := by
  intro P E
  let f : Fin 2 × Fin 2 → ℝ := Pi.single (0, 0) 1
  let dofIdx : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 0)
  let ρ : Fin 3 × Fin 3 → ℝ := benchSmallFilteredDensity M.elemVol
  let ρ_void : Fin 3 × Fin 3 → ℝ := fun _ ↦ benchMinDensity
  let u0 : Fin 1 → ℝ := fun _ ↦ u0_val
  have hΞ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → _) (multivariateGaussian 0 1) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hP : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  have hp_nonneg : (0 : ℝ) ≤ benchSimpPenalty := by rw [benchSimpPenalty_def]; norm_num
  have hρmin_pos : (0 : ℝ) < benchMinDensity := by rw [benchMinDensity_def]; norm_num
  have hρ_adm : IsAdmissibleDensity benchMinDensity ρ :=
    benchSmallFilteredDensity_admissible M.elemVol_pos
  have hE_ge_one : ∀ k ω e, 1 ≤ E k ω e := fun k ω e ↦ by
    dsimp only [E]
    have hmem := benchUniformModulusField_mem_Icc id lam modes benchSmallCenter
      (benchUniformBounds_pos_lt k).2.le ω e
    simpa only [benchUniformBounds_fst_eq_one k] using hmem.1
  have hE_le : ∀ k ω e, E k ω e ≤ 17 / 10 := fun k ω e ↦ by
    dsimp only [E]
    exact (benchUniformModulusField_mem_Icc id lam modes benchSmallCenter
      (benchUniformBounds_pos_lt k).2.le ω e).2.trans (benchUniformBounds_snd_le k)
  have hdto : ∀ k : Fin 4,
      IsDtoFeasible M benchSimpPenalty benchMinDensity (fun _ ↦ benchDtoMeanModuli k) f dofIdx
          u0 ρ ∧
        ¬ IsDtoFeasible M benchSimpPenalty benchMinDensity (fun _ ↦ benchDtoMeanModuli k) f dofIdx
          u0 ρ_void := fun k ↦ by
    have hmem := benchDtoMeanModuli_mem_Icc k
    simp only [isDtoFeasible_iff_of_modulus_lower M hp_nonneg hρmin_pos one_pos fun _ ↦ hmem.1]
    refine ⟨⟨hρ_adm, fun _ ↦ hdisp_le (fun _ ↦ hmem.1)⟩, fun hfeas ↦ ?_⟩
    have hle := hfeas.2 0
    have hgt := hdisp_void_gt (E₀ := fun _ ↦ benchDtoMeanModuli k)
      (fun _ ↦ hmem.1) (fun _ ↦ hmem.2)
    linarith
  have hrbto : ∀ (i : Fin 3) (k : Fin 4),
      IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ ∧
        ¬ IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ_void := by
    intro i k
    simp only [isRbtoRiaFeasible_iff_of_modulus_lower M P hp_nonneg hρmin_pos one_pos
      (hE_ge_one k)]; constructor
    · refine ⟨hρ_adm, fun _ ↦ ?_⟩
      have hempty : {ω | dispLimitState M benchSimpPenalty (u0 0) (dofIdx 0) f ρ (E k ω) < 0} =
          ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          dispLimitState_lt_zero_iff, not_lt]; exact hdisp_le (hE_ge_one k ω)
      rw [hempty, measureReal_empty]; exact (targetFailureProb_bench_pos i).le
    · intro hfeas
      have huniv : {ω | dispLimitState M benchSimpPenalty (u0 0) (dofIdx 0) f ρ_void (E k ω) < 0} =
          Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, dispLimitState_lt_zero_iff]
        exact hdisp_void_gt (hE_ge_one k ω) (hE_le k ω)
      have hprob := hfeas.2 0; rw [huniv, probReal_univ] at hprob
      linarith [targetFailureProb_bench_lt_half i]
  refine ⟨hdto, hrbto, fun k i₁ i₂ hi ↦
      optimalRbtoVolume_mono_reliability_const (strictMono_benchReliabilityTargets.monotone hi)
        ⟨ρ, (hrbto i₂ k).1⟩, ?_⟩
  intro i k₁ k₂ hk
  have ha : (0 : ℝ) < (benchUniformBounds k₁).1 := (benchUniformBounds_pos_lt k₁).1
  have h1 : (benchUniformBounds k₂).1 = (benchUniformBounds k₁).1 := by
    rw [benchUniformBounds_fst_eq_one k₂, benchUniformBounds_fst_eq_one k₁]
  have hE_eq : E k₂ = fun ω e ↦ (benchUniformBounds k₁).1 +
      ((benchUniformBounds k₂).2 - (benchUniformBounds k₁).1) *
        cdf (gaussianReal 0 1) (benchKlRandomField id lam modes ω (benchSmallCenter e)) := by
    ext ω e; simp only [E, benchUniformModulusField_def, h1]
  have hmem_k1 : ρ ∈ {ρ | IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
      (fun ω e ↦ (benchUniformBounds k₁).1 +
        ((benchUniformBounds k₁).2 - (benchUniformBounds k₁).1) *
          cdf (gaussianReal 0 1) (benchKlRandomField id lam modes ω (benchSmallCenter e)))
      (Pi.single (0, 0) 1) dofIdx u0
      (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ} := by
    simpa only [Set.mem_ofPred_eq, E, benchUniformModulusField_def, f] using (hrbto i k₁).1
  dsimp only [E] at hE_eq ⊢; rw [hE_eq]
  exact optimalRbtoVolume_single_antitone_uniform_upper (M := M) (P := P) (dof₀ := (0, 0))
    (c := 1) (dofIdx := dofIdx) (u0 := u0)
    (P0 := fun _ ↦ targetFailureProb (benchReliabilityTargets i)) hp_nonneg hρmin_pos ha
    (benchUniformBounds_pos_lt k₁).2.le (strictMono_benchUniformBounds_upper.monotone hk)
    (fun ω e ↦ benchKlRandomField id lam modes ω (benchSmallCenter e)) rfl zero_le_one ⟨ρ, hmem_k1⟩

/-- **Headline joint intended-domain non-vacuity and Section 5 monotonicity theorem** on the
concrete multi-DOF 2D `Q_1` bilinear mesh `benchSmallQ1Mesh = q1GridElasticMesh 2 0 one_pos` (`9`
elements, `4` interior DOFs) using the exact Section 4 parameters (`ν = 3/10`, `p = 3`,
`r_min = 3/2`, `l_1 = l_2 = 3/5`, `ρ_min = 1/1000`, `M = 2` KL modes, `Ξ ~ N(0, I_2)`),
uniform bounds `(1, 1.1)`–`(1, 1.7)`, DTO mean moduli `1.05`–`1.35`, and target reliability indices
`β ∈ {2, 2.5, 3}`:
1. Element SIMP isotropic plane-stress stiffness matrices are PD and frame-rotation invariant;
2. The 9-center `expCov2D` covariance matrix is PSD whereas `expCov2DLiteralLine1` fails PSD;
3. Global stiffness is PD for all `ω`, yielding unique structural equilibrium;
4. All 4 DTO and 12 RBTO RIA feasible sets are nonempty (witnessed by the non-constant filtered
   density `benchSmallFilteredDensity`) while the all-void density `ρ ≡ ρ_min` is infeasible, and
   both Section 5 monotonicity trends (`optimalRbtoVolume` nondecreasing in `β` and nonincreasing
   in `b`) hold non-vacuously. -/
theorem benchmark_joint_nonvacuity :
    let M := benchSmallQ1Mesh
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let Ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let f : Fin 2 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let dofIdx : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 0)
    let ρ : Fin 3 × Fin 3 → ℝ := benchSmallFilteredDensity M.elemVol
    let ρ_void : Fin 3 × Fin 3 → ℝ := fun _ ↦ benchMinDensity
    let u0 : Fin 1 → ℝ :=
      fun _ ↦ equilibriumDisp M benchSimpPenalty (fun _ ↦ 1 / 2) (fun _ ↦ 1) f (0, 0)
    ∃ (lam : Fin 2 → ℝ) (modes : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → Fin 3 × Fin 3 → ℝ :=
        fun k ω e ↦ benchUniformModulusField Ξ lam modes benchSmallCenter
          (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
      IsProbabilityMeasure P ∧ iIndepFun (fun i ω ↦ Ξ ω i) P ∧ (∀ i, 0 < lam i) ∧
      (0 < u0 0) ∧ (IsAdmissibleDensity benchMinDensity ρ ∧ ρ (0, 0) ≠ ρ (2, 2)) ∧
      (∀ k ω e,
        (Elasticity.planeStressStiffness2D
          (simpModulus (ρ e) (E k ω e) benchSimpPenalty) benchPoissonsRatio).PosDef ∧
        (∀ θ : ℝ,
          Elasticity.rotateStiffness2D
            (Elasticity.planeStressStiffness2D
              (simpModulus (ρ e) (E k ω e) benchSimpPenalty) benchPoissonsRatio) θ =
            Elasticity.planeStressStiffness2D
              (simpModulus (ρ e) (E k ω e) benchSimpPenalty) benchPoissonsRatio)) ∧
      (Matrix.of fun i j : Fin 3 × Fin 3 ↦
        expCov2D benchCorrLength benchCorrLength
          (benchSmallCenter i) (benchSmallCenter j)).PosSemidef ∧
      ¬ (Matrix.of fun i j : Fin 3 × Fin 3 ↦
        expCov2DLiteralLine1 benchCorrLength benchCorrLength
          (benchSmallCenter i) (benchSmallCenter j)).PosSemidef ∧
      (∀ k ω, (assembledStiffness M benchSimpPenalty ρ (E k ω)).PosDef ∧
        ∃! u, assembledStiffness M benchSimpPenalty ρ (E k ω) *ᵥ u = f) ∧
      (∀ k : Fin 4,
        IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f dofIdx u0 ρ ∧
        ¬ IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f dofIdx u0 ρ_void) ∧
      (∀ (i : Fin 3) (k : Fin 4),
        IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ ∧
        ¬ IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ_void) ∧
      (∀ (k : Fin 4) {i₁ i₂ : Fin 3}, i₁ ≤ i₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i₁)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i₂))) ∧
      (∀ (i : Fin 3) {k₁ k₂ : Fin 4}, k₁ ≤ k₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₂) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₁) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i))) := by
  obtain ⟨lam, modes, hlam_pos, _⟩ := exists_benchExpCov2D_eigenmodes; refine ⟨lam, modes, ?_⟩
  let M := benchSmallQ1Mesh; let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  let Ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let f : Fin 2 × Fin 2 → ℝ := Pi.single (0, 0) 1
  let ρ : Fin 3 × Fin 3 → ℝ := benchSmallFilteredDensity M.elemVol
  let ρ_void : Fin 3 × Fin 3 → ℝ := fun _ ↦ benchMinDensity
  let u0_val : ℝ := equilibriumDisp M benchSimpPenalty (fun _ ↦ 1 / 2) (fun _ ↦ 1) f (0, 0)
  let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → Fin 3 × Fin 3 → ℝ :=
    fun k ω e ↦ benchUniformModulusField Ξ lam modes benchSmallCenter
      (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
  have hΞ : HasLaw Ξ (multivariateGaussian 0 1) P := ⟨aemeasurable_id, Measure.map_id⟩
  have hP : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  have hp_nonneg : (0 : ℝ) ≤ benchSimpPenalty := by rw [benchSimpPenalty_def]; norm_num
  have hρmin_pos : (0 : ℝ) < benchMinDensity := by rw [benchMinDensity_def]; norm_num
  have hρ_adm : IsAdmissibleDensity benchMinDensity ρ :=
    benchSmallFilteredDensity_admissible M.elemVol_pos
  have hρ_half : ∀ e, 1 / 2 ≤ ρ e := benchSmallFilteredDensity_ge_half M.elemVol_pos
  have hρ_pos : ∀ e, 0 < ρ e := fun e ↦ lt_of_lt_of_le (by norm_num) (hρ_half e)
  have hE_ge_one : ∀ k ω e, 1 ≤ E k ω e := fun k ω e ↦ by
    dsimp only [E]; simpa only [benchUniformBounds_fst_eq_one k] using
      (benchUniformModulusField_mem_Icc Ξ lam modes benchSmallCenter
        (benchUniformBounds_pos_lt k).2.le ω e).1
  have hK_half : (assembledStiffness M benchSimpPenalty (fun _ ↦ 1 / 2) (fun _ ↦ 1)).PosDef :=
    assembledStiffness_posDef M hp_nonneg (by norm_num) one_pos (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hu0_pos : 0 < u0_val := by
    have hne : f ≠ 0 := fun h0 ↦ by simpa [f] using congrFun h0 (0, 0)
    simpa [u0_val, f, equilibriumDisp_single_eq_inv_mul_compliance] using
      structuralCompliance_pos M hK_half hne
  have hdisp_le : ∀ {E₀ : Fin 3 × Fin 3 → ℝ}, (∀ e, 1 ≤ E₀ e) →
      equilibriumDisp M benchSimpPenalty ρ E₀ f (0, 0) ≤ u0_val := fun hE₀ ↦
    equilibriumDisp_single_antitone M hp_nonneg hK_half (fun _ ↦ by norm_num) hρ_half
      (fun _ ↦ zero_le_one) hE₀ (0, 0) zero_le_one
  have hdisp_void_gt : ∀ {E₀ : Fin 3 × Fin 3 → ℝ},
      (∀ e, 1 ≤ E₀ e) → (∀ e, E₀ e ≤ 17 / 10) →
      u0_val < equilibriumDisp M benchSimpPenalty ρ_void E₀ f (0, 0) := by
    intro E₀ hE₀_ge hE₀_le
    have hK_void := assembledStiffness_posDef M hp_nonneg hρmin_pos one_pos (fun _ ↦ le_rfl) hE₀_ge
    have hle_void := equilibriumDisp_single_antitone M hp_nonneg hK_void (fun _ ↦ hρmin_pos.le)
      (fun _ ↦ le_rfl) (fun e ↦ zero_le_one.trans (hE₀_ge e)) hE₀_le (0, 0) zero_le_one
    have hscale_half : u0_val = (simpModulus (1 / 2) 1 benchSimpPenalty)⁻¹ *
        ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) (0, 0) := by
      simp only [u0_val]; rw [equilibriumDisp_const_scale M (by norm_num) one_pos f]; rfl
    have hscale_void : equilibriumDisp M benchSimpPenalty ρ_void (fun _ ↦ 17 / 10) f (0, 0) =
        (simpModulus benchMinDensity (17 / 10) benchSimpPenalty)⁻¹ *
          ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) (0, 0) := by
      rw [equilibriumDisp_const_scale M hρmin_pos (by norm_num) f]; rfl
    have hsimp_lt : simpModulus benchMinDensity (17 / 10) benchSimpPenalty <
        simpModulus (1 / 2) 1 benchSimpPenalty := by
      rw [simpModulus_def, simpModulus_def, benchMinDensity_def, benchSimpPenalty_def]; norm_num
    have hinv_lt : (simpModulus (1 / 2) 1 benchSimpPenalty)⁻¹ <
        (simpModulus benchMinDensity (17 / 10) benchSimpPenalty)⁻¹ :=
      (inv_lt_inv₀ (simpModulus_pos (by norm_num) one_pos)
        (simpModulus_pos hρmin_pos (by norm_num))).mpr hsimp_lt
    have href_pos : 0 < ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) (0, 0) := pos_of_mul_pos_right
      (hscale_half ▸ hu0_pos) (inv_nonneg.mpr (simpModulus_pos (by norm_num) one_pos).le)
    have hlt_void :
        u0_val < equilibriumDisp M benchSimpPenalty ρ_void (fun _ ↦ 17 / 10) f (0, 0) := by
      rw [hscale_half, hscale_void]; exact mul_lt_mul_of_pos_right hinv_lt href_pos
    exact lt_of_lt_of_le hlt_void hle_void
  obtain ⟨hdto, hrbto, hmono_b, hanti_m⟩ :=
    benchmark_dto_rbto_package M lam modes u0_val hdisp_le hdisp_void_gt
  refine ⟨hP, iIndepFun_klGaussianCoords hΞ, hlam_pos, hu0_pos,
    ⟨hρ_adm, benchSmallFilteredDensity_nonconst M.elemVol_pos⟩, ?_, ?_, ?_, ?_,
    hdto, hrbto, hmono_b, hanti_m⟩
  · intro k ω e
    exact ⟨posDef_planeStressStiffness2D_simp_bench (hρ_pos e)
        (lt_of_lt_of_le zero_lt_one (hE_ge_one k ω e)),
      fun θ ↦ rotateStiffness2D_planeStressStiffness2D_simpModulus
        (by rw [benchPoissonsRatio_def]; norm_num) (by rw [benchPoissonsRatio_def]; norm_num) θ⟩
  · exact posSemidef_expCov2D_benchCorrLength benchSmallCenter
  · exact not_posSemidef_expCov2DLiteralLine1_benchSmall
  · intro k ω; rw [isAdmissibleDensity_iff] at hρ_adm
    have hK := assembledStiffness_posDef M hp_nonneg hρmin_pos one_pos
      (fun e ↦ (hρ_adm e).1) (hE_ge_one k ω)
    exact ⟨hK, existsUnique_equilibrium_eq M hK f⟩

/-- Companion numerical non-vacuity and Section 5 monotonicity instantiation on
`benchSmallUnitQ1Mesh` (`3 × 3` unit-square `Q_1` elements, `4` interior DOFs) with explicit
numerical displacement bound `u0 = 5`, verifying `disp(ρ) ≤ 24 / 5 < 5 < 10^10 / 51 ≤ disp(ρ_min)`
via the exact DST-I spectrum of `Matrix.q1Stiffness2D 2 1`. -/
theorem benchmark_unitQ1_numeric_nonvacuity :
    let M := benchSmallUnitQ1Mesh
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let f : Fin 2 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let ρ : Fin 3 × Fin 3 → ℝ := benchSmallFilteredDensity M.elemVol
    ∃ (lam : Fin 2 → ℝ) (modes : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → Fin 3 × Fin 3 → ℝ :=
        fun k ω e ↦ benchUniformModulusField id lam modes benchSmallCenter
          (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
      (∀ k : Fin 4,
        IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ 5) ρ ∧
        ¬ IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f (fun _ : Fin 1 ↦ (0, 0)) (fun _ : Fin 1 ↦ 5)
          (fun _ ↦ benchMinDensity)) ∧
      (∀ (i : Fin 3) (k : Fin 4),
        IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity (E k) f (fun _ : Fin 1 ↦ (0, 0))
          (fun _ : Fin 1 ↦ 5) (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ ∧
        ¬ IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity (E k) f (fun _ : Fin 1 ↦ (0, 0))
          (fun _ : Fin 1 ↦ 5) (fun _ ↦ targetFailureProb (benchReliabilityTargets i))
          (fun _ ↦ benchMinDensity)) ∧
      (∀ (k : Fin 4) {i₁ i₂ : Fin 3}, i₁ ≤ i₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f (fun _ : Fin 1 ↦ (0, 0))
          (fun _ : Fin 1 ↦ 5) (fun _ ↦ targetFailureProb (benchReliabilityTargets i₁)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f (fun _ : Fin 1 ↦ (0, 0))
          (fun _ : Fin 1 ↦ 5) (fun _ ↦ targetFailureProb (benchReliabilityTargets i₂))) ∧
      (∀ (i : Fin 3) {k₁ k₂ : Fin 4}, k₁ ≤ k₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₂) f (fun _ : Fin 1 ↦ (0, 0))
          (fun _ : Fin 1 ↦ 5) (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₁) f (fun _ : Fin 1 ↦ (0, 0))
          (fun _ : Fin 1 ↦ 5) (fun _ ↦ targetFailureProb (benchReliabilityTargets i))) := by
  obtain ⟨lam, modes, _, _⟩ := exists_benchExpCov2D_eigenmodes; refine ⟨lam, modes, ?_⟩
  let M := benchSmallUnitQ1Mesh; let f : Fin 2 × Fin 2 → ℝ := Pi.single (0, 0) 1
  let ρ : Fin 3 × Fin 3 → ℝ := benchSmallFilteredDensity M.elemVol
  let ρ_void : Fin 3 × Fin 3 → ℝ := fun _ ↦ benchMinDensity
  have hp_nonneg : (0 : ℝ) ≤ benchSimpPenalty := by rw [benchSimpPenalty_def]; norm_num
  have hρmin_pos : (0 : ℝ) < benchMinDensity := by rw [benchMinDensity_def]; norm_num
  have hρ_half : ∀ e, 1 / 2 ≤ ρ e := benchSmallFilteredDensity_ge_half M.elemVol_pos
  have hsum_unit : (∑ e : Fin 3 × Fin 3, M.unitStiffness e) = Matrix.q1Stiffness2D 2 1 :=
    sum_q1CellUnitStiffness_eq_q1Stiffness2D 2 0 1
  have hf_dot : f ⬝ᵥ f = 1 := by simp [f]
  have hK_half : (assembledStiffness M benchSimpPenalty (fun _ ↦ 1 / 2) (fun _ ↦ 1)).PosDef :=
    assembledStiffness_posDef M hp_nonneg (by norm_num) one_pos (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hdisp_le_five : ∀ {E₀ : Fin 3 × Fin 3 → ℝ}, (∀ e, 1 ≤ E₀ e) →
      equilibriumDisp M benchSimpPenalty ρ E₀ f (0, 0) ≤ 5 := by
    intro E₀ hE₀
    have h1 := equilibriumDisp_single_antitone M hp_nonneg hK_half (fun _ ↦ by norm_num) hρ_half
      (fun _ ↦ zero_le_one) hE₀ (0, 0) zero_le_one
    have h2 : equilibriumDisp M benchSimpPenalty (fun _ ↦ 1 / 2) (fun _ ↦ 1) f (0, 0) =
        8 * (f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f)) := by
      rw [equilibriumDisp_const_scale M (by norm_num) one_pos f, hsum_unit,
        show (simpModulus (1 / 2) 1 benchSimpPenalty)⁻¹ = 8 by
          rw [simpModulus_def, benchSimpPenalty_def]; norm_num]
      change 8 * ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) (0, 0) = _; congr 1; simp [f]
    linarith [h1, h2, show f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) ≤ 3 / 5 by
      simpa [hf_dot] using dotProduct_inv_q1Stiffness2D_two_one_le f]
  have hdisp_void_gt_five : ∀ {E₀ : Fin 3 × Fin 3 → ℝ},
      (∀ e, 1 ≤ E₀ e) → (∀ e, E₀ e ≤ 17 / 10) →
      5 < equilibriumDisp M benchSimpPenalty ρ_void E₀ f (0, 0) := by
    intro E₀ hE₀_ge hE₀_le
    have hK_void := assembledStiffness_posDef M hp_nonneg hρmin_pos one_pos (fun _ ↦ le_rfl) hE₀_ge
    have h1 := equilibriumDisp_single_antitone M hp_nonneg hK_void (fun _ ↦ hρmin_pos.le)
      (fun _ ↦ le_rfl) (fun e ↦ zero_le_one.trans (hE₀_ge e)) hE₀_le (0, 0) zero_le_one
    have h2 : equilibriumDisp M benchSimpPenalty ρ_void (fun _ ↦ 17 / 10) f (0, 0) =
        (10 ^ 10 / 17 : ℝ) * (f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f)) := by
      rw [equilibriumDisp_const_scale M hρmin_pos (by norm_num) f, hsum_unit,
        show (simpModulus benchMinDensity (17 / 10) benchSimpPenalty)⁻¹ = 10 ^ 10 / 17 by
          rw [simpModulus_def, benchMinDensity_def, benchSimpPenalty_def]; norm_num]
      change (10 ^ 10 / 17 : ℝ) * ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) (0, 0) = _; congr 1; simp [f]
    linarith [h1, h2, show (1 / 3 : ℝ) ≤ f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) by
      simpa [hf_dot] using le_dotProduct_inv_q1Stiffness2D_two_one f]
  exact benchmark_dto_rbto_package M lam modes 5 hdisp_le_five hdisp_void_gt_five

end ConcreteQ1AndNonVacuity

end Papers.arxiv_2112_14802
end
