module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, P. G. L. Leach,
   "Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation",
   arXiv:2107.01647 (v1), https://arxiv.org/abs/2107.01647, DOI:
   https://doi.org/10.1088/1402-4896/ac0dff. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2107_01647.DeterminingSystem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Varying `(2+1)` qZK Symmetries, Determining Classification, and Commutators

Complete formalization of Section 5 (`\label{sec5}`) of Paliathanasis and Leach,
*"Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation"*
(`arXiv:2107.01647v1`), for the time-varying equation
`u_t + δ(t) u u_z + λ(t) u_{zzz} + ε(t) u_{xxz} = 0` (`\label{kz.04}`).

## Main declarations

- `timeChangeCoord`, `timeVarQzkPde_timeChange`, `isClassicalTimeVarQzkSolOn_timeChange_iff`:
  time-reparametrization equivalence reducing `δ(t)` to `δ ≡ 1` on classical `C³` solutions.
- `isScalarPde3SymmetryOn_symX2_timeVar`, `isScalarPde3SymmetryOn_symX3_timeVar`,
  `isScalarPde3SymmetryOn_symX4_timeVar`, `isScalarPde3SymmetryOn_symXT1`,
  `isScalarPde3SymmetryOn_symXT2`: universal 3D symmetry algebra `{X₂, X₃, X₄}` for arbitrary
  `(λ, ε)`, together with the power-law (`B(t) = t^p`, `C(t) = t^q` in Proposition 2's notation
  for `λ, ε`) and exponential (`e^{pt}`, `e^{qt}`) extensions.
- `symXTProj`, `sXTProj`, `isScalarPde3SymmetryOn_symXTProj`: additional fifth conformal time
  symmetry `t² ∂_t + t z ∂_z + (z - t u) ∂_u` occurring uniquely at `(p, q) = (1, -1)`.
- `timeVarQzk_symmetries_general`, `isScalarPde3SymmetryOn_timeVar_pow_iff`,
  `isScalarPde3SymmetryOn_timeVar_pow_1_neg1_iff`, `isScalarPde3SymmetryOn_timeVar_exp_iff`,
  `isScalarPde3SymmetryOn_timeVar_generic_iff`: complete determining-equation classification.
- `timeVar_gen_brackets`, `timeVar_pow_brackets`, `timeVar_exp_brackets`,
  `timeVar_pow_1_neg1_proj_brackets`, `timeVar_pow_printed_bracket_refutation`,
  `timeVar_exp_printed_bracket_refutation`, `timeVar_exp_printed_literal_bracket_refutation`:
  commutator relations, Errata #7 refutations, and `LieSubalgebra ℝ SmoothPdeVec3` packages
  `timeVarGenLieAlg`, `timeVarPowLieAlg`, and `timeVarExpLieAlg` of dimensions `3, 4, 4`.

## Source correspondence

- `main.tex`, Section 5 (`\label{sec5}`, lines 708–751),
  Proposition 2 (lines 722–735), and displayed commutator relations (lines 737–750).

## Formalization Notes

Provides both the repaired commutators `[X₄, X_T¹] = ((p - 2) / 3) X₄` and
`[X₄, X_T²] = -X₃ + (p / 3) X₄` and refutations of the source-printed identities `[X₄, X_T¹] = X₄`
(for `p ≠ 5`) and `[X₄, X_T¹] = -X₂ + (p / 3) X₄`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01647

open Filter Manifold Module Topology
open scoped ContDiff

/-! ### 1. Time-reparametrization `δ(t) → 1` on classical `C³` solutions -/

/-- Spacetime coordinate map `(t, x, z) ↦ (T(t), x, z)` induced by a time change `T : ℝ → ℝ`. -/
def timeChangeCoord (T : ℝ → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ := mkCoord (T (w 0)) (w 1) (w 2)

theorem timeChangeCoord_def (T : ℝ → ℝ) (w : Fin 3 → ℝ) :
    timeChangeCoord T w = mkCoord (T (w 0)) (w 1) (w 2) := by rfl

@[simp] theorem timeChangeCoord_zero (T : ℝ → ℝ) (w : Fin 3 → ℝ) :
    timeChangeCoord T w 0 = T (w 0) := by rw [timeChangeCoord_def, mkCoord_zero]

@[simp] theorem timeChangeCoord_one (T : ℝ → ℝ) (w : Fin 3 → ℝ) :
    timeChangeCoord T w 1 = w 1 := by rw [timeChangeCoord_def, mkCoord_one]

@[simp] theorem timeChangeCoord_two (T : ℝ → ℝ) (w : Fin 3 → ℝ) :
    timeChangeCoord T w 2 = w 2 := by rw [timeChangeCoord_def, mkCoord_two]

private lemma timeChangeCoord_add_single_one (T : ℝ → ℝ) (w : Fin 3 → ℝ) (τ : ℝ) :
    timeChangeCoord T (w + τ • Pi.single 1 (1 : ℝ)) =
      timeChangeCoord T w + τ • Pi.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma timeChangeCoord_add_single_two (T : ℝ → ℝ) (w : Fin 3 → ℝ) (τ : ℝ) :
    timeChangeCoord T (w + τ • Pi.single 2 (1 : ℝ)) =
      timeChangeCoord T w + τ • Pi.single 2 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma spatialPartial_comp_timeChangeCoord_one (T : ℝ → ℝ) (v : (Fin 3 → ℝ) → ℝ) :
    spatialPartial 1 (fun y ↦ v (timeChangeCoord T y)) =
      fun y ↦ spatialPartial 1 v (timeChangeCoord T y) := by
  funext y; rw [spatialPartial_def, spatialPartial_def]; simp only [timeChangeCoord_add_single_one]

private lemma spatialPartial_comp_timeChangeCoord_two (T : ℝ → ℝ) (v : (Fin 3 → ℝ) → ℝ) :
    spatialPartial 2 (fun y ↦ v (timeChangeCoord T y)) =
      fun y ↦ spatialPartial 2 v (timeChangeCoord T y) := by
  funext y; rw [spatialPartial_def, spatialPartial_def]; simp only [timeChangeCoord_add_single_two]

private lemma spatialPartial_comp_timeChangeCoord_zero {T : ℝ → ℝ} {v : (Fin 3 → ℝ) → ℝ}
    {w : Fin 3 → ℝ} (hT : DifferentiableAt ℝ T (w 0))
    (hv : DifferentiableAt ℝ v (timeChangeCoord T w)) :
    spatialPartial 0 (fun y ↦ v (timeChangeCoord T y)) w =
      deriv T (w 0) * spatialPartial 0 v (timeChangeCoord T w) := by
  have hline : HasDerivAt (fun τ : ℝ ↦ T (w 0 + τ)) (deriv T (w 0)) 0 := by
    have hadd : HasDerivAt (fun τ : ℝ ↦ w 0 + τ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (w 0)
    simpa [Function.comp_def, mul_one] using hT.hasDerivAt.comp_of_eq (0 : ℝ) hadd (by simp)
  have hcoord : HasDerivAt (fun τ : ℝ ↦ timeChangeCoord T (w + τ • Pi.single 0 (1 : ℝ)))
      (deriv T (w 0) • Pi.single 0 (1 : ℝ)) 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [timeChangeCoord_zero, Pi.single_apply] using hline
    · simpa [timeChangeCoord_one, Pi.single_apply] using hasDerivAt_const (0 : ℝ) (w 1)
    · simpa [timeChangeCoord_two, Pi.single_apply] using hasDerivAt_const (0 : ℝ) (w 2)
  have hcomp : HasDerivAt (fun τ : ℝ ↦ v (timeChangeCoord T (w + τ • Pi.single 0 (1 : ℝ))))
      (fderiv ℝ v (timeChangeCoord T w) (deriv T (w 0) • Pi.single 0 (1 : ℝ))) 0 := by
    simpa [Function.comp_def] using hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcoord (by simp)
  rw [spatialPartial_def, hcomp.deriv, map_smul, smul_eq_mul, spatialPartial_eq_fderiv 0 hv]

private lemma contDiffOn_timeChangeCoord {n : ℕ∞ω} {T : ℝ → ℝ} {I : Set ℝ}
    {S : Set (Fin 3 → ℝ)} (hT : ContDiffOn ℝ n T I) (hSI : ∀ w ∈ S, w 0 ∈ I) :
    ContDiffOn ℝ n (timeChangeCoord T) S := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  simp only [timeChangeCoord_def, mkCoord_def]
  let p (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  fin_cases i
  · exact hT.comp (p 0).contDiff.contDiffOn fun w hw ↦ hSI w hw
  · exact (p 1).contDiff.contDiffOn
  · exact (p 2).contDiff.contDiffOn

private lemma jet3Ext_congr_open {S : Set (Fin 3 → ℝ)} (hSo : IsOpen S)
    {u₁ u₂ : (Fin 3 → ℝ) → ℝ} (hu : ∀ w ∈ S, u₁ w = u₂ w) {w : Fin 3 → ℝ} (hw : w ∈ S) :
    jet3Ext u₁ w = jet3Ext u₂ w := by
  have h1 : ∀ i, ∀ y ∈ S, spatialPartial i u₁ y = spatialPartial i u₂ y := fun i y hy ↦
    spatialPartial_congr_nhds i (Filter.eventuallyEq_of_mem (hSo.mem_nhds hy) hu)
  have h2 : ∀ i j, ∀ y ∈ S,
      spatialPartial i (spatialPartial j u₁) y = spatialPartial i (spatialPartial j u₂) y :=
    fun i j y hy ↦ spatialPartial_congr_nhds i (Filter.eventuallyEq_of_mem (hSo.mem_nhds hy) (h1 j))
  have h3 : ∀ i j k, ∀ y ∈ S,
      spatialPartial i (spatialPartial j (spatialPartial k u₁)) y =
        spatialPartial i (spatialPartial j (spatialPartial k u₂)) y := fun i j k y hy ↦
    spatialPartial_congr_nhds i (Filter.eventuallyEq_of_mem (hSo.mem_nhds hy) (h2 j k))
  simp only [jet3Ext_def]
  refine Prod.ext rfl (Prod.ext (hu w hw) (Prod.ext (funext fun i ↦ h1 i w hw)
    (Prod.ext (funext fun i ↦ funext fun j ↦ h2 i j w hw)
      (funext fun i ↦ funext fun j ↦ funext fun k ↦ h3 i j k w hw))))

/-- Pointwise PDE residual scaling under the time-reparametrization `u(t, x, z) = v(T(t), x, z)`
with `T'(t) = δ(t) ≠ 0`, `lam'(T(t)) = lam(t) / δ(t)`, and `eps'(T(t)) = eps(t) / δ(t)`. -/
theorem timeVarQzkPde_timeChange {T δ lam eps lam' eps' : ℝ → ℝ} {v : (Fin 3 → ℝ) → ℝ}
    {w : Fin 3 → ℝ} (hT : DifferentiableAt ℝ T (w 0))
    (hv : ContDiffAt ℝ 3 v (timeChangeCoord T w)) (hderiv : deriv T (w 0) = δ (w 0))
    (hδ : δ (w 0) ≠ 0) (hlam : lam' (T (w 0)) = lam (w 0) / δ (w 0))
    (heps : eps' (T (w 0)) = eps (w 0) / δ (w 0)) :
    timeVarQzkPde δ lam eps (jet3Ext (fun y ↦ v (timeChangeCoord T y)) w) =
      δ (w 0) * timeVarQzkPde (fun _ ↦ 1) lam' eps' (jet3Ext v (timeChangeCoord T w)) := by
  have hv1 : DifferentiableAt ℝ v (timeChangeCoord T w) := hv.differentiableAt (by norm_num)
  simp only [timeVarQzkPde_def, jet3Ext_def, timeChangeCoord_zero]
  rw [spatialPartial_comp_timeChangeCoord_zero hT hv1, hderiv,
    spatialPartial_comp_timeChangeCoord_two T v,
    spatialPartial_comp_timeChangeCoord_two T (spatialPartial 2 v),
    spatialPartial_comp_timeChangeCoord_two T (spatialPartial 2 (spatialPartial 2 v)),
    spatialPartial_comp_timeChangeCoord_one T (spatialPartial 2 v),
    spatialPartial_comp_timeChangeCoord_one T (spatialPartial 1 (spatialPartial 2 v)),
    hlam, heps]
  field_simp [hδ]

/-- Equivalence of classical `C³` solutions under a `C³` time-reparametrization `T : I ↔ J`
reducing `δ(t)` to `1` (`\label{sec5}`, lines 713–717). -/
theorem isClassicalTimeVarQzkSolOn_timeChange_iff {I J : Set ℝ} (hIo : IsOpen I) (hJo : IsOpen J)
    {S : Set (Fin 3 → ℝ)} (hSo : IsOpen S) (hSI : ∀ w ∈ S, w 0 ∈ I)
    {T Tinv δ lam eps lam' eps' : ℝ → ℝ} (hTc : ContDiffOn ℝ 3 T I)
    (hTinvc : ContDiffOn ℝ 3 Tinv J) (hTJ : ∀ t ∈ I, T t ∈ J ∧ Tinv (T t) = t)
    (hTinvI : ∀ τ ∈ J, Tinv τ ∈ I ∧ T (Tinv τ) = τ)
    (hderiv : ∀ t ∈ I, deriv T t = δ t ∧ δ t ≠ 0)
    (hlam : ∀ t ∈ I, lam' (T t) = lam t / δ t) (heps : ∀ t ∈ I, eps' (T t) = eps t / δ t)
    {u v : (Fin 3 → ℝ) → ℝ} (huv : ∀ w ∈ S, u w = v (timeChangeCoord T w)) :
    IsClassicalTimeVarQzkSolOn δ lam eps S u ↔
      IsClassicalTimeVarQzkSolOn (fun _ ↦ 1) lam' eps' (timeChangeCoord T '' S) v := by
  let S' : Set (Fin 3 → ℝ) := timeChangeCoord T '' S
  have hinv_l : ∀ w ∈ S, timeChangeCoord Tinv (timeChangeCoord T w) = w := fun w hw ↦ by
    ext i; fin_cases i <;> simp [(hTJ (w 0) (hSI w hw)).2]
  have hS'eq : S' = {y : Fin 3 → ℝ | y 0 ∈ J} ∩ timeChangeCoord Tinv ⁻¹' S := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by simpa using (hTJ (w 0) (hSI w hw)).1, by simpa [hinv_l w hw] using hw⟩
    · rintro ⟨hyJ, hyS⟩
      refine ⟨timeChangeCoord Tinv y, hyS, ?_⟩
      ext i; fin_cases i <;> simp [(hTinvI (y 0) hyJ).2]
  have hS'o : IsOpen S' := by
    rw [hS'eq]
    have hcont : ContinuousOn (timeChangeCoord Tinv) {y : Fin 3 → ℝ | y 0 ∈ J} :=
      (contDiffOn_timeChangeCoord hTinvc fun _ hy ↦ hy).continuousOn
    exact hcont.isOpen_inter_preimage (hJo.preimage (continuous_apply 0)) hSo
  have hS'J : ∀ y ∈ S', y 0 ∈ J := by
    rintro _ ⟨w, hw, rfl⟩; simpa using (hTJ (w 0) (hSI w hw)).1
  have hvu : ∀ y ∈ S', v y = u (timeChangeCoord Tinv y) := by
    rintro y ⟨w, hw, rfl⟩; rw [hinv_l w hw, huv w hw]
  have hmap1 : Set.MapsTo (timeChangeCoord T) S S' := fun w hw ↦ ⟨w, hw, rfl⟩
  have hmap2 : Set.MapsTo (timeChangeCoord Tinv) S' S := by
    rintro _ ⟨w, hw, rfl⟩; simpa [hinv_l w hw] using hw
  rw [isClassicalTimeVarQzkSolOn_def, isClassicalTimeVarQzkSolOn_def]
  constructor
  · rintro ⟨huCD, huPde⟩
    have hvCD : ContDiffOn ℝ 3 v S' :=
      (huCD.comp (contDiffOn_timeChangeCoord hTinvc hS'J) hmap2).congr fun y hy ↦ hvu y hy
    refine ⟨hvCD, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwI := hSI w hw
    have heq := timeVarQzkPde_timeChange
      ((hTc.contDiffAt (hIo.mem_nhds hwI)).differentiableAt (by norm_num))
      (hvCD.contDiffAt (hS'o.mem_nhds ⟨w, hw, rfl⟩)) (hderiv (w 0) hwI).1
      (hderiv (w 0) hwI).2 (hlam (w 0) hwI) (heps (w 0) hwI)
    rw [← jet3Ext_congr_open hSo huv hw, huPde w hw] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (hderiv (w 0) hwI).2
  · rintro ⟨hvCD, hvPde⟩
    refine ⟨(hvCD.comp (contDiffOn_timeChangeCoord hTc hSI) hmap1).congr fun w hw ↦ huv w hw,
      fun w hw ↦ ?_⟩
    have hwI := hSI w hw
    rw [jet3Ext_congr_open hSo huv hw,
      timeVarQzkPde_timeChange
        ((hTc.contDiffAt (hIo.mem_nhds hwI)).differentiableAt (by norm_num))
        (hvCD.contDiffAt (hS'o.mem_nhds ⟨w, hw, rfl⟩)) (hderiv (w 0) hwI).1
        (hderiv (w 0) hwI).2 (hlam (w 0) hwI) (heps (w 0) hwI),
      hvPde _ ⟨w, hw, rfl⟩, mul_zero]

/-! ### 2. Proposition 2: Universal 3D symmetries and forward power/exponential/conformal cases -/

private lemma prolong3Action_timeVarQzkPde_of_xi0_zero {δ lam eps : ℝ → ℝ}
    {X : ScalarPdeVectorField 3} {w : Fin 3 → ℝ} {u : ℝ} {u₁ : Fin 3 → ℝ}
    {u₂ : Fin 3 → Fin 3 → ℝ} {u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ} (hxi0 : X.xi w u 0 = 0) :
    X.prolong3Action (timeVarQzkPde δ lam eps) (w, u, u₁, u₂, u₃) = 0 ∨
      X.prolong3Action (timeVarQzkPde δ lam eps) (w, u, u₁, u₂, u₃) =
        X.prolong1 w u u₁ 0 +
          δ (w 0) * (X.eta w u * u₁ 2 + u * X.prolong1 w u u₁ 2) +
          lam (w 0) * X.prolong3 w u u₁ u₂ u₃ 2 2 2 +
          eps (w 0) * X.prolong3 w u u₁ u₂ u₃ 1 1 2 := by
  let q : ScalarJet3 3 := (w, u, u₁, u₂, u₃)
  let v : ScalarJet3 3 := (X.xi w u, X.eta w u, X.prolong1 w u u₁,
    X.prolong2 w u u₁ u₂, X.prolong3 w u u₁ u₂ u₃)
  by_cases hdiff : DifferentiableAt ℝ (timeVarQzkPde δ lam eps) q
  · right
    have hline : HasDerivAt (fun τ : ℝ ↦ q + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hcomp : HasDerivAt (fun τ : ℝ ↦ timeVarQzkPde δ lam eps (q + τ • v))
        (fderiv ℝ (timeVarQzkPde δ lam eps) q v) 0 := by
      simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hpoly : (fun τ : ℝ ↦ timeVarQzkPde δ lam eps (q + τ • v)) = fun τ : ℝ ↦
        (u₁ 0 + τ * v.2.2.1 0) +
          δ (w 0) * (u + τ * v.2.1) * (u₁ 2 + τ * v.2.2.1 2) +
          lam (w 0) * (u₃ 2 2 2 + τ * v.2.2.2.2 2 2 2) +
          eps (w 0) * (u₃ 1 1 2 + τ * v.2.2.2.2 1 1 2) := by
      funext τ
      have hw0 : (q.1 + τ • v.1) 0 = w 0 := by simp [q, v, hxi0]
      change timeVarQzkPde δ lam eps (q.1 + τ • v.1, q.2.1 + τ * v.2.1,
        q.2.2.1 + τ • v.2.2.1, q.2.2.2.1 + τ • v.2.2.2.1, q.2.2.2.2 + τ • v.2.2.2.2) = _
      rw [timeVarQzkPde_apply]; simp [q, v, hw0]
    have ht0 : HasDerivAt (fun τ : ℝ ↦ u₁ 0 + τ * v.2.2.1 0) (v.2.2.1 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.1 0)).const_add (u₁ 0)
    have ht1a : HasDerivAt (fun τ : ℝ ↦ u + τ * v.2.1) v.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add u
    have ht1b : HasDerivAt (fun τ : ℝ ↦ u₁ 2 + τ * v.2.2.1 2) (v.2.2.1 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.1 2)).const_add (u₁ 2)
    have ht1 : HasDerivAt (fun τ : ℝ ↦ δ (w 0) * (u + τ * v.2.1) * (u₁ 2 + τ * v.2.2.1 2))
        (δ (w 0) * (v.2.1 * u₁ 2 + u * v.2.2.1 2)) 0 :=
      ((ht1a.const_mul (δ (w 0))).fun_mul ht1b).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun τ : ℝ ↦ lam (w 0) * (u₃ 2 2 2 + τ * v.2.2.2.2 2 2 2))
        (lam (w 0) * v.2.2.2.2 2 2 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
        (v.2.2.2.2 2 2 2)).const_add (u₃ 2 2 2)).const_mul (lam (w 0))
    have ht3 : HasDerivAt (fun τ : ℝ ↦ eps (w 0) * (u₃ 1 1 2 + τ * v.2.2.2.2 1 1 2))
        (eps (w 0) * v.2.2.2.2 1 1 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
        (v.2.2.2.2 1 1 2)).const_add (u₃ 1 1 2)).const_mul (eps (w 0))
    have hsum : HasDerivAt (fun τ : ℝ ↦ timeVarQzkPde δ lam eps (q + τ • v))
        (v.2.2.1 0 + δ (w 0) * (v.2.1 * u₁ 2 + u * v.2.2.1 2) +
          lam (w 0) * v.2.2.2.2 2 2 2 + eps (w 0) * v.2.2.2.2 1 1 2) 0 := by
      rw [hpoly]; exact ((ht0.fun_add ht1).fun_add ht2).fun_add ht3
    rw [ScalarPdeVectorField.prolong3Action_def]
    exact hcomp.unique hsum
  · left
    rw [ScalarPdeVectorField.prolong3Action_def, fderiv_zero_of_not_differentiableAt hdiff]; rfl

private lemma symm_affine_xi0_zero {δ lam eps : ℝ → ℝ} (a₁ b₁ a₂ c₂ b₂ β : ℝ)
    (hres : ∀ w : Fin 3 → ℝ, ∀ u : ℝ, ∀ u₁ : Fin 3 → ℝ, ∀ u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ,
      -c₂ * u₁ 2 + δ (w 0) * (β * u₁ 2 + u * (-a₂ * u₁ 2)) +
        lam (w 0) * (-3 * a₂ * u₃ 2 2 2) +
        eps (w 0) * ((-2 * a₁ - a₂) * u₃ 1 1 2) = 0) :
    IsScalarPde3SymmetryOn Set.univ (affineGen 0 0 a₁ b₁ a₂ c₂ b₂ 0 β)
      (timeVarQzkPde δ lam eps) := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ w _ _
  rcases prolong3Action_timeVarQzkPde_of_xi0_zero (δ := δ) (lam := lam) (eps := eps)
      (X := affineGen 0 0 a₁ b₁ a₂ c₂ b₂ 0 β) (w := w) (u := u w)
      (u₁ := fun i ↦ spatialPartial i u w)
      (u₂ := fun i j ↦ spatialPartial i (spatialPartial j u) w)
      (u₃ := fun i j k ↦ spatialPartial i (spatialPartial j (spatialPartial k u)) w)
      (by simp) with h0 | hval
  · rw [jet3Ext_def]; exact h0
  · rw [jet3Ext_def, hval, prolong1_affineGen_zero, prolong1_affineGen_two, prolong3_affineGen_222,
      prolong3_affineGen_112, affineGen_eta]
    simpa [sub_eq_add_neg, mul_add] using hres w (u w) (fun i ↦ spatialPartial i u w)
      (fun i j k ↦ spatialPartial i (spatialPartial j (spatialPartial k u)) w)

/-- `X₂ = ∂_x` is a Lie point symmetry of `timeVarQzkPde δ lam eps` for arbitrary `δ, lam, eps`. -/
theorem isScalarPde3SymmetryOn_symX2_timeVar (δ lam eps : ℝ → ℝ) :
    IsScalarPde3SymmetryOn Set.univ symX2 (timeVarQzkPde δ lam eps) := by
  rw [symX2_def]; exact symm_affine_xi0_zero 0 1 0 0 0 0 fun _ _ _ _ ↦ by ring

/-- `X₃ = ∂_z` is a Lie point symmetry of `timeVarQzkPde δ lam eps` for arbitrary `δ, lam, eps`. -/
theorem isScalarPde3SymmetryOn_symX3_timeVar (δ lam eps : ℝ → ℝ) :
    IsScalarPde3SymmetryOn Set.univ symX3 (timeVarQzkPde δ lam eps) := by
  rw [symX3_def]; exact symm_affine_xi0_zero 0 0 0 0 1 0 fun _ _ _ _ ↦ by ring

/-- `X₄ = t ∂_z + ∂_u` is a Lie point symmetry of `timeVarQzkPde (fun _ ↦ 1) lam eps` for
arbitrary `lam, eps : ℝ → ℝ`. -/
theorem isScalarPde3SymmetryOn_symX4_timeVar (lam eps : ℝ → ℝ) :
    IsScalarPde3SymmetryOn Set.univ symX4 (timeVarQzkPde (fun _ ↦ 1) lam eps) := by
  rw [symX4_def]; exact symm_affine_xi0_zero 0 0 0 1 0 1 fun _ _ _ _ ↦ by ring

private lemma hasDerivAt_rpow_of_pos {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := by
  simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')

private lemma rpow_sub_one_mul_self {p t : ℝ} (ht : 0 < t) : t ^ (p - 1) * t = t ^ p := by
  calc t ^ (p - 1) * t = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = t ^ ((p - 1) + 1) := (Real.rpow_add ht (p - 1) 1).symm
    _ = t ^ p := by ring_nf

/-- Power-law symmetry (`Proposition 2`, lines 728–731): when `λ(t) = t^p` and `ε(t) = t^q`
(denoted `B(t), C(t)` in the paper's Proposition 2), `symXT1 p q` is a Lie point symmetry on
`timeDom (Set.Ioi 0)`. -/
theorem isScalarPde3SymmetryOn_symXT1 (p q : ℝ) :
    IsScalarPde3SymmetryOn (timeDom (Set.Ioi 0)) (symXT1 p q)
      (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ t ^ p) (fun t ↦ t ^ q)) := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ w hw hH
  have ht : 0 < w 0 := mem_timeDom_iff.mp hw
  have hlamD := hasDerivAt_rpow_of_pos (p := p) ht
  have hepsD := hasDerivAt_rpow_of_pos (p := q) ht
  rw [jet3Ext_def] at hH ⊢
  rw [symXT1_def, prolong3Action_affineGen_timeVarQzkPde _ _ _ _ _ _ _ _ _
      w (u w) _ _ _ (differentiableAt_const 1) hlamD.differentiableAt hepsD.differentiableAt,
    deriv_const', hlamD.deriv, hepsD.deriv]
  have hp : w 0 ^ (p - 1) * w 0 = w 0 ^ p := rpow_sub_one_mul_self ht
  have hq : w 0 ^ (q - 1) * w 0 = w 0 ^ q := rpow_sub_one_mul_self ht
  simp only [timeVarQzkPde_apply] at hH
  linear_combination ((p - 5) / 3) * hH +
    p * spatialPartial 2 (spatialPartial 2 (spatialPartial 2 u)) w * hp +
    q * spatialPartial 1 (spatialPartial 1 (spatialPartial 2 u)) w * hq

/-- Exponential symmetry (`Proposition 2`, lines 731–734): when `λ(t) = exp (p * t)` and
`ε(t) = exp (q * t)` (denoted `B(t), C(t)` in Proposition 2), `symXT2 p q` is a Lie point symmetry
on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_symXT2 (p q : ℝ) :
    IsScalarPde3SymmetryOn Set.univ (symXT2 p q)
      (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ Real.exp (p * t)) (fun t ↦ Real.exp (q * t))) := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ w _ hH
  have hlamD : HasDerivAt (fun t : ℝ ↦ Real.exp (p * t)) (p * Real.exp (p * w 0)) (w 0) := by
    simpa [mul_comm] using (((hasDerivAt_id (w 0)).const_mul p).exp)
  have hepsD : HasDerivAt (fun t : ℝ ↦ Real.exp (q * t)) (q * Real.exp (q * w 0)) (w 0) := by
    simpa [mul_comm] using (((hasDerivAt_id (w 0)).const_mul q).exp)
  rw [jet3Ext_def] at hH ⊢
  rw [symXT2_def, prolong3Action_affineGen_timeVarQzkPde _ _ _ _ _ _ _ _ _
      w (u w) _ _ _ (differentiableAt_const 1) hlamD.differentiableAt hepsD.differentiableAt,
    deriv_const', hlamD.deriv, hepsD.deriv]
  simp only [timeVarQzkPde_apply] at hH
  linear_combination (p / 3) * hH

/-- Projective/conformal time symmetry `X_T^proj = t² ∂_t + t z ∂_z + (z - t u) ∂_u` occurring
uniquely in the power-law time-varying qZK equation at `(p, q) = (1, -1)`. -/
def symXTProj : ScalarPdeVectorField 3 where
  xi w _ := ![w 0 ^ 2, 0, w 0 * w 2]
  eta w u := w 2 - w 0 * u

theorem symXTProj_def :
    symXTProj = ⟨fun w _ ↦ ![w 0 ^ 2, 0, w 0 * w 2], fun w u ↦ w 2 - w 0 * u⟩ := by rfl

@[simp] theorem symXTProj_xi_zero (w : Fin 3 → ℝ) (u : ℝ) : symXTProj.xi w u 0 = w 0 ^ 2 := by rfl
@[simp] theorem symXTProj_xi_one (w : Fin 3 → ℝ) (u : ℝ) : symXTProj.xi w u 1 = 0 := by rfl
@[simp] theorem symXTProj_xi_two (w : Fin 3 → ℝ) (u : ℝ) : symXTProj.xi w u 2 = w 0 * w 2 := by
  rfl
@[simp] theorem symXTProj_eta (w : Fin 3 → ℝ) (u : ℝ) : symXTProj.eta w u = w 2 - w 0 * u := by rfl

private lemma contDiff_wCoord (i : Fin 3) : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_fst

/-- Smoothness of `symXTProj` on `ℝ³ × ℝ`. -/
theorem isSmooth_symXTProj : symXTProj.IsSmooth := by
  refine ScalarPdeVectorField.isSmooth_iff.mpr ⟨contDiff_pi.mpr fun i ↦ ?_,
    (contDiff_wCoord 2).sub ((contDiff_wCoord 0).mul contDiff_snd)⟩
  fin_cases i
  · exact (contDiff_wCoord 0).pow 2
  · exact contDiff_const
  · exact (contDiff_wCoord 0).mul (contDiff_wCoord 2)

/-- Smooth Lie-algebra element `sXTProj = t² ∂_t + t z ∂_z + (z - t u) ∂_u`. -/
def sXTProj : SmoothPdeVec3 := ⟨symXTProj, isSmooth_symXTProj⟩

@[simp] theorem sXTProj_val : sXTProj.val = symXTProj := by rfl

private lemma hd_proj_eta_t (w : Fin 3 → ℝ) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ w 2 - (w 0 + τ) * u) (-u) 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) (w 2)).fun_sub
    (((hasDerivAt_id (0 : ℝ)).const_add (w 0)).mul_const u)

private lemma hd_proj_eta_z (w : Fin 3 → ℝ) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (w 2 + τ) - w 0 * u) 1 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add (w 2)).fun_sub (hasDerivAt_const (0 : ℝ) (w 0 * u))

private lemma hd_proj_eta_u (w : Fin 3 → ℝ) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ w 2 - w 0 * (u + τ)) (-w 0) 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) (w 2)).fun_sub
    (((hasDerivAt_id (0 : ℝ)).const_add u).const_mul (w 0))

private lemma hd_proj_xi0_t (w : Fin 3 → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (w 0 + τ) ^ 2) (2 * w 0) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add (w 0)).fun_pow 2

private lemma hd_proj_xi2_t (w : Fin 3 → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (w 0 + τ) * w 2) (w 2) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add (w 0)).mul_const (w 2)

private lemma hd_proj_xi2_z (w : Fin 3 → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ w 0 * (w 2 + τ)) (w 0) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_add (w 2)).const_mul (w 0)

private lemma symXTProj_prolong1_fn (k : Fin 3) (hk : k = 0 ∨ k = 2) :
    (fun q : ScalarJet1 3 ↦ symXTProj.prolong1 q.1 q.2.1 q.2.2 k) =
      fun q ↦ if k = 0 then -q.2.1 - 3 * q.1 0 * q.2.2 0 - q.1 2 * q.2.2 2
        else 1 - 2 * q.1 0 * q.2.2 2 := by
  funext ⟨w, u, u₁⟩
  rw [ScalarPdeVectorField.prolong1_eq_coord _ _ _
    (isSmooth_symXTProj.contDiff_eta.differentiable (by simp) _)
    (fun m ↦ (isSmooth_symXTProj.contDiff_xi_coord m).differentiable (by simp) _)]
  have heu : depPartial (fun s ↦ symXTProj.eta s.1 s.2) w u = -w 0 := by
    rw [depPartial_def, show (fun τ : ℝ ↦ symXTProj.eta w (u + τ)) =
      fun τ ↦ w 2 - w 0 * (u + τ) from funext fun τ ↦ by simp]
    exact (hd_proj_eta_u w u).deriv
  have hxu : ∀ m : Fin 3, depPartial (fun s ↦ symXTProj.xi s.1 s.2 m) w u = 0 := fun m ↦ by
    rw [depPartial_def]; simp [symXTProj]
  rw [Fin.sum_univ_three, heu]
  simp only [hxu, mul_zero, add_zero]
  rcases hk with rfl | rfl
  · have he0 : indepPartial 0 (fun s ↦ symXTProj.eta s.1 s.2) w u = -u := by
      rw [indepPartial_def, show (fun τ : ℝ ↦ symXTProj.eta (w + τ • Pi.single 0 1, u).1
          (w + τ • Pi.single 0 1, u).2) = fun τ ↦ w 2 - (w 0 + τ) * u from
        funext fun τ ↦ by simp]
      exact (hd_proj_eta_t w u).deriv
    have hx0 : indepPartial 0 (fun s ↦ symXTProj.xi s.1 s.2 0) w u = 2 * w 0 := by
      rw [indepPartial_def, show (fun τ : ℝ ↦ symXTProj.xi (w + τ • Pi.single 0 1, u).1
          (w + τ • Pi.single 0 1, u).2 0) = fun τ ↦ (w 0 + τ) ^ 2 from
        funext fun τ ↦ by simp]
      exact (hd_proj_xi0_t w).deriv
    have hx1 : indepPartial 0 (fun s ↦ symXTProj.xi s.1 s.2 1) w u = 0 := by
      rw [indepPartial_def]; simp
    have hx2 : indepPartial 0 (fun s ↦ symXTProj.xi s.1 s.2 2) w u = w 2 := by
      rw [indepPartial_def, show (fun τ : ℝ ↦ symXTProj.xi (w + τ • Pi.single 0 1, u).1
          (w + τ • Pi.single 0 1, u).2 2) = fun τ ↦ (w 0 + τ) * w 2 from
        funext fun τ ↦ by simp]
      exact (hd_proj_xi2_t w).deriv
    rw [he0, hx0, hx1, hx2]; simp; ring
  · have he2 : indepPartial 2 (fun s ↦ symXTProj.eta s.1 s.2) w u = 1 := by
      rw [indepPartial_def, show (fun τ : ℝ ↦ symXTProj.eta (w + τ • Pi.single 2 1, u).1
          (w + τ • Pi.single 2 1, u).2) = fun τ ↦ (w 2 + τ) - w 0 * u from
        funext fun τ ↦ by simp]
      exact (hd_proj_eta_z w u).deriv
    have hx0 : indepPartial 2 (fun s ↦ symXTProj.xi s.1 s.2 0) w u = 0 := by
      rw [indepPartial_def]; simp
    have hx1 : indepPartial 2 (fun s ↦ symXTProj.xi s.1 s.2 1) w u = 0 := by
      rw [indepPartial_def]; simp
    have hx2 : indepPartial 2 (fun s ↦ symXTProj.xi s.1 s.2 2) w u = w 0 := by
      rw [indepPartial_def, show (fun τ : ℝ ↦ symXTProj.xi (w + τ • Pi.single 2 1, u).1
          (w + τ • Pi.single 2 1, u).2 2) = fun τ ↦ w 0 * (w 2 + τ) from
        funext fun τ ↦ by simp]
      exact (hd_proj_xi2_z w).deriv
    rw [he2, hx0, hx1, hx2]; simp; ring

private lemma symXTProj_xi_deriv_xz (a : Fin 3) (ha : a = 1 ∨ a = 2) (w : Fin 3 → ℝ) (u : ℝ)
    (u₁ : Fin 3 → ℝ) (m : Fin 3) :
    pdeTotalDeriv1 a (fun q ↦ symXTProj.xi q.1 q.2 m) w u u₁ =
      if a = 2 ∧ m = 2 then w 0 else 0 := by
  rw [pdeTotalDeriv1_eq_coord a ((isSmooth_symXTProj.contDiff_xi_coord m).differentiable
    (by simp) _)]
  have hdu : depPartial (fun s ↦ symXTProj.xi s.1 s.2 m) w u = 0 := by
    rw [depPartial_def]; simp [symXTProj]
  rw [hdu, mul_zero, add_zero, indepPartial_def]
  rcases ha with rfl | rfl <;> fin_cases m <;> simp [symXTProj]

private lemma symXTProj_prolong3_a2 (a : Fin 3) (ha : a = 1 ∨ a = 2) (w : Fin 3 → ℝ) (u : ℝ)
    (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    symXTProj.prolong3 w u u₁ u₂ u₃ a a 2 =
      (if a = 2 then -4 else -2) * w 0 * u₃ a a 2 := by
  let L0₁ : ScalarJet1 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)
  let Lu₁ : ScalarJet1 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _))
  let L0₂ : ScalarJet2 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)
  let Lu₂ : ScalarJet2 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) a).comp
        (((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)))
  have hp1 := symXTProj_prolong1_fn 2 (Or.inr rfl)
  simp only [Fin.reduceEq, ↓reduceIte] at hp1
  have hp2 : (fun q : ScalarJet2 3 ↦ symXTProj.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 a 2) =
      fun q ↦ (if a = 2 then -3 else -2) * L0₂ q * Lu₂ q := by
    funext ⟨w', u', u₁', u₂'⟩
    have hf1 := (hasFDerivAt_const (1 : ℝ) (w', u', u₁')).fun_sub
      (((L0₁.hasFDerivAt (x := (w', u', u₁'))).const_mul 2).fun_mul
        (Lu₁.hasFDerivAt (x := (w', u', u₁'))))
    have heq1 : (fun q : ScalarJet1 3 ↦ 1 - 2 * q.1 0 * q.2.2 2) =
        fun q ↦ 1 - 2 * L0₁ q * Lu₁ q := funext fun q ↦ by simp [L0₁, Lu₁]
    rw [ScalarPdeVectorField.prolong2_def, hp1, pdeTotalDeriv2_def, heq1, hf1.fderiv,
      Fin.sum_univ_three]
    simp only [symXTProj_xi_deriv_xz a ha, L0₁, Lu₁, L0₂, Lu₂]
    rcases ha with rfl | rfl <;> simp; ring
  have hf2 := ((L0₂.hasFDerivAt (x := (w, u, u₁, u₂))).const_mul
    (if a = 2 then -3 else -2)).fun_mul (Lu₂.hasFDerivAt (x := (w, u, u₁, u₂)))
  rw [ScalarPdeVectorField.prolong3_def, hp2, pdeTotalDeriv3_def, hf2.fderiv, Fin.sum_univ_three]
  simp only [symXTProj_xi_deriv_xz a ha, L0₂, Lu₂]
  rcases ha with rfl | rfl <;> simp; ring

/-- Exceptional fifth symmetry at `(p, q) = (1, -1)`: `symXTProj` is a Lie point symmetry of
`timeVarQzkPde (fun _ ↦ 1) (fun t ↦ t ^ (1 : ℝ)) (fun t ↦ t ^ (-1 : ℝ))` on `timeDom (Set.Ioi 0)`.
-/
theorem isScalarPde3SymmetryOn_symXTProj :
    IsScalarPde3SymmetryOn (timeDom (Set.Ioi 0)) symXTProj
      (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ t ^ (1 : ℝ)) (fun t ↦ t ^ (-1 : ℝ))) := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ w hw hH
  have ht : 0 < w 0 := mem_timeDom_iff.mp hw
  have hlamD := hasDerivAt_rpow_of_pos (p := (1 : ℝ)) ht
  have hepsD := hasDerivAt_rpow_of_pos (p := (-1 : ℝ)) ht
  rw [jet3Ext_def] at hH ⊢
  rw [prolong3Action_timeVarQzkPde _ w (u w) _ _ _ (differentiableAt_const 1)
      hlamD.differentiableAt hepsD.differentiableAt,
    deriv_const', hlamD.deriv, hepsD.deriv]
  have hp10 := congrFun (symXTProj_prolong1_fn 0 (Or.inl rfl))
    (w, u w, fun i ↦ spatialPartial i u w)
  have hp12 := congrFun (symXTProj_prolong1_fn 2 (Or.inr rfl))
    (w, u w, fun i ↦ spatialPartial i u w)
  simp only [↓reduceIte, Fin.reduceEq] at hp10 hp12
  rw [hp10, hp12, symXTProj_prolong3_a2 2 (Or.inr rfl), symXTProj_prolong3_a2 1 (Or.inl rfl),
    symXTProj_xi_zero, symXTProj_eta]
  simp only [↓reduceIte, Fin.reduceEq]
  have hpow1 : w 0 ^ ((1 : ℝ) - 1) * w 0 ^ 2 = w 0 * w 0 ^ (1 : ℝ) := by
    rw [Real.rpow_one, sub_self, Real.rpow_zero]; ring
  have hpow2 : w 0 ^ ((-1 : ℝ) - 1) * w 0 ^ 2 = w 0 * w 0 ^ (-1 : ℝ) := by
    have hr := Real.rpow_add ht ((-1 : ℝ) - 1) 2
    rw [show ((-1 : ℝ) - 1) + 2 = 0 by norm_num, Real.rpow_zero,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hr
    have hr2 := Real.rpow_add ht 1 (-1 : ℝ)
    rw [add_neg_cancel, Real.rpow_zero, Real.rpow_one] at hr2
    linarith
  simp only [timeVarQzkPde_apply] at hH
  linear_combination (-3 * w 0) * hH +
    spatialPartial 2 (spatialPartial 2 (spatialPartial 2 u)) w * hpow1 -
    spatialPartial 1 (spatialPartial 1 (spatialPartial 2 u)) w * hpow2

/-! ### 3. Complete determining-equation classification for Section 5 -/

private lemma is_const_on_open_of_deriv_eq_zero {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hd : ∀ t ∈ I, deriv g t = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : g t₁ = g t₂ :=
  hIo.is_const_of_deriv_eq_zero hIc hg.differentiableOn (fun t ht ↦ hd t ht) ht₁ ht₂

private lemma eq_affine_on_of_deriv_deriv_eq_zero {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hdd : ∀ t ∈ I, deriv (deriv g) t = 0) :
    ∃ a b : ℝ, ∀ t ∈ I, g t = a * t + b ∧ deriv g t = a := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdg : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp)
  let a : ℝ := deriv g t₀
  have hda : ∀ t ∈ I, deriv g t = a := fun t ht ↦
    is_const_on_open_of_deriv_eq_zero hIo hIc hdg hdd ht ht₀
  have hc : ∀ t ∈ I, g t - a * t = g t₀ - a * t₀ := fun t ht ↦
    is_const_on_open_of_deriv_eq_zero hIo hIc (hgd.fun_sub (differentiable_id.const_mul a))
      (fun s hs ↦ by
        have h := ((hgd s).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul a)).deriv
        rw [h, hda s hs]; ring) ht ht₀
  refine ⟨a, g t₀ - a * t₀, fun t ht ↦ ⟨by linarith [hc t ht], hda t ht⟩⟩

/-- Complete determining-equation reduction for `timeVarQzkPde (fun _ ↦ 1) lam eps` on an open
nonempty connected interval `I ⊆ ℝ`: every smooth Lie point symmetry restricts on `timeDom I` to
an explicit 8-parameter quadratic-time family whose `(s₁, a₁, a₀, b_x, s₀)` parameters satisfy the
two coupled dispersion ODEs for `(λ, ε)`. -/
theorem timeVarQzk_symmetries_general {I : Set ℝ} (hIo : IsOpen I) (hIne : I.Nonempty)
    (hIc : IsPreconnected I) {lam eps : ℝ → ℝ} (hlam : ∀ t ∈ I, DifferentiableAt ℝ lam t)
    (heps : ∀ t ∈ I, DifferentiableAt ℝ eps t) (hlam_ne : ∀ t ∈ I, lam t ≠ 0)
    (heps_ne : ∀ t ∈ I, eps t ≠ 0) {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (timeDom I) X (timeVarQzkPde (fun _ ↦ 1) lam eps)) :
    ∃ s₁ a₁ a₀ b_x b₁ s₀ c₄ c₃ : ℝ,
      (∀ w u, w 0 ∈ I →
        X.xi w u = ![s₁ * w 0 ^ 2 + a₁ * w 0 + a₀, b_x * w 1 + b₁,
          (s₁ * w 0 + s₀) * w 2 + c₄ * w 0 + c₃] ∧
        X.eta w u = (-s₁ * w 0 + (s₀ - a₁)) * u + (s₁ * w 2 + c₄)) ∧
      (∀ t ∈ I, deriv lam t * (s₁ * t ^ 2 + a₁ * t + a₀) + lam t * (-s₁ * t + a₁ - 3 * s₀) = 0) ∧
      (∀ t ∈ I,
        deriv eps t * (s₁ * t ^ 2 + a₁ * t + a₀) + eps t * (s₁ * t + a₁ - 2 * b_x - s₀) = 0) := by
  obtain ⟨τ, σ, ζ₀, α, b_x, b₁, β, hτ, hσ, hζ₀, hα, _, hxi0, hxi1, hxi2, heta, hdl, hde,
    hαrel, hβrel, hpde⟩ := timeVarQzk_det_form hIo hIne hIc hlam heps hlam_ne heps_ne hX hsym
  obtain ⟨t₀, ht₀⟩ := hIne
  have hddζ₀ : ∀ t ∈ I, deriv (deriv ζ₀) t = 0 := fun t ht ↦ by simpa using hpde t ht 0 0
  have hddσ : ∀ t ∈ I, deriv (deriv σ) t = 0 := fun t ht ↦ by
    have h1 := hpde t ht 1 0; have h0 := hddζ₀ t ht; linarith
  have hdασ : ∀ t ∈ I, deriv α t + deriv σ t = 0 := fun t ht ↦ by
    have h1 := hpde t ht 0 1; have h0 := hddζ₀ t ht; linarith
  obtain ⟨s₁, s₀, hσeq⟩ := eq_affine_on_of_deriv_deriv_eq_zero hIo hIc ht₀ hσ hddσ
  obtain ⟨c₄, c₃, hζ₀eq⟩ := eq_affine_on_of_deriv_deriv_eq_zero hIo hIc ht₀ hζ₀ hddζ₀
  have hddτ : ∀ t ∈ I, deriv (deriv τ) t = 2 * s₁ := fun t ht ↦ by
    have hev : α =ᶠ[𝓝 t] fun s ↦ σ s - deriv τ s :=
      Filter.eventuallyEq_of_mem (hIo.mem_nhds ht) hαrel
    have hdα : deriv α t = deriv σ t - deriv (deriv τ) t := by
      rw [hev.deriv_eq]
      exact ((hσ.differentiable (by simp) t).hasDerivAt.fun_sub
        ((contDiff_infty_iff_deriv.mp hτ).2.differentiable (by simp) t).hasDerivAt).deriv
    have h1 := hdασ t ht; have h2 := (hσeq t ht).2; linarith
  have hdτd : Differentiable ℝ (deriv τ) :=
    (contDiff_infty_iff_deriv.mp hτ).2.differentiable (by simp)
  have hτd : Differentiable ℝ τ := hτ.differentiable (by simp)
  let a₁ : ℝ := deriv τ t₀ - 2 * s₁ * t₀
  have hdτ_lin : ∀ t ∈ I, deriv τ t = 2 * s₁ * t + a₁ := fun t ht ↦ by
    have hc := is_const_on_open_of_deriv_eq_zero hIo hIc
      (hdτd.fun_sub (differentiable_id.const_mul (2 * s₁)))
      (fun s hs ↦ by
        have h := ((hdτd s).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul (2 * s₁))).deriv
        rw [h, hddτ s hs]; ring) ht ht₀
    dsimp only [id_eq] at hc; linarith
  let a₀ : ℝ := τ t₀ - (s₁ * t₀ ^ 2 + a₁ * t₀)
  have hτeq : ∀ t ∈ I, τ t = s₁ * t ^ 2 + a₁ * t + a₀ := fun t ht ↦ by
    have hc := is_const_on_open_of_deriv_eq_zero hIo hIc
      (hτd.fun_sub (((differentiable_id.fun_pow 2).const_mul s₁).fun_add
        (differentiable_id.const_mul a₁)))
      (fun s hs ↦ by
        have hq : HasDerivAt (fun y : ℝ ↦ s₁ * y ^ 2 + a₁ * y) (2 * s₁ * s + a₁) s :=
          ((((hasDerivAt_id s).fun_pow 2).const_mul s₁).fun_add
            ((hasDerivAt_id s).const_mul a₁)).congr_deriv (by simp; ring)
        have h := ((hτd s).hasDerivAt.fun_sub hq).deriv
        dsimp only [id_eq]; rw [h, hdτ_lin s hs]; ring) ht ht₀
    dsimp only [id_eq] at hc; linarith
  refine ⟨s₁, a₁, a₀, b_x, b₁, s₀, c₄, c₃, fun w u hw ↦ ⟨?_, ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · ext i; fin_cases i
    · dsimp; simpa [hτeq (w 0) hw] using hxi0 w u hw
    · dsimp; simpa using hxi1 w u hw
    · dsimp; rw [hxi2 w u hw, (hσeq (w 0) hw).1, (hζ₀eq (w 0) hw).1]; ring
  · rw [heta w u hw, hαrel (w 0) hw, (hσeq (w 0) hw).1, hdτ_lin (w 0) hw,
      hβrel w hw, (hσeq (w 0) hw).2, (hζ₀eq (w 0) hw).2]; ring
  · have h := hdl t ht; rw [hτeq t ht, hdτ_lin t ht, (hσeq t ht).1] at h; linear_combination h
  · have h := hde t ht; rw [hτeq t ht, hdτ_lin t ht, (hσeq t ht).1] at h; linear_combination h

private lemma quad_eq_zero_of_Ioi {A B C : ℝ} (h : ∀ t : ℝ, 0 < t → A * t ^ 2 + B * t + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 := h 1 zero_lt_one; have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma isScalarPde3SymmetryOn_congr_open {Ω : Set ((Fin 3 → ℝ) × ℝ)} (hΩ : IsOpen Ω)
    {X Y : ScalarPdeVectorField 3}
    (hXY : ∀ w u, (w, u) ∈ Ω → X.xi w u = Y.xi w u ∧ X.eta w u = Y.eta w u)
    (H : ScalarJet3 3 → ℝ) :
    IsScalarPde3SymmetryOn Ω X H ↔ IsScalarPde3SymmetryOn Ω Y H := by
  have hp1_nhds : ∀ (j : Fin 3) (w' : Fin 3 → ℝ) (u' : ℝ) (u₁' : Fin 3 → ℝ),
      (w', u') ∈ Ω → X.prolong1 w' u' u₁' j = Y.prolong1 w' u' u₁' j := fun j w' u' u₁' hq ↦ by
    have hnh := hΩ.mem_nhds hq
    have he' : (fun q : (Fin 3 → ℝ) × ℝ ↦ X.eta q.1 q.2) =ᶠ[𝓝 (w', u')] fun q ↦ Y.eta q.1 q.2 :=
      Filter.eventuallyEq_of_mem hnh fun r hr ↦ (hXY r.1 r.2 hr).2
    have hx' : ∀ m : Fin 3, (fun q : (Fin 3 → ℝ) × ℝ ↦ X.xi q.1 q.2 m) =ᶠ[𝓝 (w', u')]
        fun q ↦ Y.xi q.1 q.2 m := fun m ↦
      Filter.eventuallyEq_of_mem hnh fun r hr ↦ congrFun (hXY r.1 r.2 hr).1 m
    simp only [ScalarPdeVectorField.prolong1_def, pdeTotalDeriv1_def, he'.fderiv_eq]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [(hx' m).fderiv_eq]
  have hcont1 : Continuous (fun q : ScalarJet1 3 ↦ (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hcont2 : Continuous (fun q : ScalarJet2 3 ↦ (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hp2_nhds : ∀ (i j : Fin 3) (w' : Fin 3 → ℝ) (u' : ℝ) (u₁' : Fin 3 → ℝ)
      (u₂' : Fin 3 → Fin 3 → ℝ), (w', u') ∈ Ω →
      X.prolong2 w' u' u₁' u₂' i j = Y.prolong2 w' u' u₁' u₂' i j := fun i j w' u' u₁' u₂' hq ↦ by
    have hnh := hΩ.mem_nhds hq
    have hp1ev : (fun q : ScalarJet1 3 ↦ X.prolong1 q.1 q.2.1 q.2.2 j) =ᶠ[𝓝 (w', u', u₁')]
        fun q ↦ Y.prolong1 q.1 q.2.1 q.2.2 j :=
      ((hcont1.continuousAt (x := (w', u', u₁'))).tendsto.eventually hnh).mono fun q hq' ↦
        hp1_nhds j q.1 q.2.1 q.2.2 hq'
    have hx' : ∀ m : Fin 3, (fun q : (Fin 3 → ℝ) × ℝ ↦ X.xi q.1 q.2 m) =ᶠ[𝓝 (w', u')]
        fun q ↦ Y.xi q.1 q.2 m := fun m ↦
      Filter.eventuallyEq_of_mem hnh fun r hr ↦ congrFun (hXY r.1 r.2 hr).1 m
    simp only [ScalarPdeVectorField.prolong2_def, pdeTotalDeriv2_def, pdeTotalDeriv1_def,
      hp1ev.fderiv_eq]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [(hx' m).fderiv_eq]
  have hact : ∀ w u u₁ u₂ u₃, (w, u) ∈ Ω →
      X.prolong3Action H (w, u, u₁, u₂, u₃) = Y.prolong3Action H (w, u, u₁, u₂, u₃) := by
    intro w u u₁ u₂ u₃ hwu
    have hnh := hΩ.mem_nhds hwu
    have hp3_eq : ∀ i j k : Fin 3, X.prolong3 w u u₁ u₂ u₃ i j k = Y.prolong3 w u u₁ u₂ u₃ i j k :=
      fun i j k ↦ by
      have hp2ev : (fun q : ScalarJet2 3 ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k) =ᶠ[
          𝓝 (w, u, u₁, u₂)] fun q ↦ Y.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k :=
        ((hcont2.continuousAt (x := (w, u, u₁, u₂))).tendsto.eventually hnh).mono fun q hq' ↦
          hp2_nhds j k q.1 q.2.1 q.2.2.1 q.2.2.2 hq'
      have hx' : ∀ m : Fin 3, (fun q : (Fin 3 → ℝ) × ℝ ↦ X.xi q.1 q.2 m) =ᶠ[𝓝 (w, u)]
          fun q ↦ Y.xi q.1 q.2 m := fun m ↦
        Filter.eventuallyEq_of_mem hnh fun r hr ↦ congrFun (hXY r.1 r.2 hr).1 m
      simp only [ScalarPdeVectorField.prolong3_def, pdeTotalDeriv3_def, pdeTotalDeriv1_def,
        hp2ev.fderiv_eq]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [(hx' m).fderiv_eq]
    rw [ScalarPdeVectorField.prolong3Action_def, ScalarPdeVectorField.prolong3Action_def,
      (hXY w u hwu).1, (hXY w u hwu).2,
      show X.prolong1 w u u₁ = Y.prolong1 w u u₁ from funext fun j ↦ hp1_nhds j w u u₁ hwu,
      show X.prolong2 w u u₁ u₂ = Y.prolong2 w u u₁ u₂ from
        funext fun i ↦ funext fun j ↦ hp2_nhds i j w u u₁ u₂ hwu,
      show X.prolong3 w u u₁ u₂ u₃ = Y.prolong3 w u u₁ u₂ u₃ from
        funext fun i ↦ funext fun j ↦ funext fun k ↦ hp3_eq i j k]
  have hact' : ∀ u z, (z, u z) ∈ Ω →
      X.prolong3Action H (jet3Ext u z) = Y.prolong3Action H (jet3Ext u z) := fun u z hz ↦ by
    rw [jet3Ext_def]; exact hact z (u z) _ _ _ hz
  rw [isScalarPde3SymmetryOn_def, isScalarPde3SymmetryOn_def]
  constructor
  · intro h u hu z hz hH; rw [← hact' u z hz]; exact h u hu z hz hH
  · intro h u hu z hz hH; rw [hact' u z hz]; exact h u hu z hz hH

private lemma timeDom_Ioi_isOpen : IsOpen (timeDom (Set.Ioi (0 : ℝ))) := by
  rw [timeDom_def]
  exact isOpen_Ioi.preimage ((continuous_apply (0 : Fin 3)).comp continuous_fst)

private lemma isScalarPde3SymmetryOn_timeVar_span3 (lam eps : ℝ → ℝ) (c₂ c₃ c₄ : ℝ)
    (Ω : Set ((Fin 3 → ℝ) × ℝ)) :
    IsScalarPde3SymmetryOn Ω (c₂ • symX2 + c₃ • symX3 + c₄ • symX4)
      (timeVarQzkPde (fun _ ↦ 1) lam eps) := by
  have h2 : IsScalarPde3SymmetryOn Ω symX2 (timeVarQzkPde (fun _ ↦ 1) lam eps) := by
    rw [isScalarPde3SymmetryOn_def]; intro u hu w _ hH
    exact (isScalarPde3SymmetryOn_def _ _ _).mp
      (isScalarPde3SymmetryOn_symX2_timeVar _ lam eps) u hu w trivial hH
  have h3 : IsScalarPde3SymmetryOn Ω symX3 (timeVarQzkPde (fun _ ↦ 1) lam eps) := by
    rw [isScalarPde3SymmetryOn_def]; intro u hu w _ hH
    exact (isScalarPde3SymmetryOn_def _ _ _).mp
      (isScalarPde3SymmetryOn_symX3_timeVar _ lam eps) u hu w trivial hH
  have h4 : IsScalarPde3SymmetryOn Ω symX4 (timeVarQzkPde (fun _ ↦ 1) lam eps) := by
    rw [isScalarPde3SymmetryOn_def]; intro u hu w _ hH
    exact (isScalarPde3SymmetryOn_def _ _ _).mp
      (isScalarPde3SymmetryOn_symX4_timeVar lam eps) u hu w trivial hH
  exact ((h2.smul c₂).add (h3.smul c₃) (isSmooth_symX2.smul c₂) (isSmooth_symX3.smul c₃)).add
    (h4.smul c₄) ((isSmooth_symX2.smul c₂).add (isSmooth_symX3.smul c₃)) (isSmooth_symX4.smul c₄)

/-- Universal 3-dimensional symmetry span: for arbitrary `lam, eps : ℝ → ℝ`, every linear
combination of `{symX2, symX3, symX4}` is a Lie point symmetry of
`timeVarQzkPde (fun _ ↦ 1) lam eps` on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_timeVar_generic_span (lam eps : ℝ → ℝ) (c₂ c₃ c₄ : ℝ) :
    IsScalarPde3SymmetryOn Set.univ (c₂ • symX2 + c₃ • symX3 + c₄ • symX4)
      (timeVarQzkPde (fun _ ↦ 1) lam eps) :=
  isScalarPde3SymmetryOn_timeVar_span3 lam eps c₂ c₃ c₄ Set.univ

private lemma timeVar_pow_det_coeffs {p q : ℝ} {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (timeDom (Set.Ioi 0)) X
      (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ t ^ p) (fun t ↦ t ^ q))) :
    ∃ s₁ a₁ a₀ b₁ c₄ c₃ : ℝ,
      (p - 1) * s₁ = 0 ∧ (q + 1) * s₁ = 0 ∧ p * a₀ = 0 ∧ q * a₀ = 0 ∧
      ∀ w u, 0 < w 0 →
        X.xi w u = (b₁ • symX2 + c₃ • symX3 + c₄ • symX4 + a₁ • symXT1 p q +
          s₁ • symXTProj + a₀ • symX1).xi w u ∧
        X.eta w u = (b₁ • symX2 + c₃ • symX3 + c₄ • symX4 + a₁ • symXT1 p q +
          s₁ • symXTProj + a₀ • symX1).eta w u := by
  obtain ⟨s₁, a₁, a₀, b_x, b₁, s₀, c₄, c₃, hXY, hdl, hde⟩ :=
    timeVarQzk_symmetries_general isOpen_Ioi ⟨1, zero_lt_one⟩ isPreconnected_Ioi
      (fun t ht ↦ (hasDerivAt_rpow_of_pos (p := p) ht).differentiableAt)
      (fun t ht ↦ (hasDerivAt_rpow_of_pos (p := q) ht).differentiableAt)
      (fun t ht ↦ (Real.rpow_pos_of_pos ht p).ne')
      (fun t ht ↦ (Real.rpow_pos_of_pos ht q).ne') hX hsym
  have hquad_lam : ∀ t : ℝ, 0 < t →
      ((p - 1) * s₁) * t ^ 2 + ((p + 1) * a₁ - 3 * s₀) * t + (p * a₀) = 0 := fun t ht ↦ by
    have h := hdl t ht
    have hp : t ^ p = t ^ (p - 1) * t := (rpow_sub_one_mul_self ht).symm
    rw [(hasDerivAt_rpow_of_pos (p := p) ht).deriv, hp] at h
    have hmul : t ^ (p - 1) *
        (((p - 1) * s₁) * t ^ 2 + ((p + 1) * a₁ - 3 * s₀) * t + (p * a₀)) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (Real.rpow_pos_of_pos ht (p - 1)).ne'
  have hquad_eps : ∀ t : ℝ, 0 < t →
      ((q + 1) * s₁) * t ^ 2 + ((q + 1) * a₁ - 2 * b_x - s₀) * t + (q * a₀) = 0 := fun t ht ↦ by
    have h := hde t ht
    have hq : t ^ q = t ^ (q - 1) * t := (rpow_sub_one_mul_self ht).symm
    rw [(hasDerivAt_rpow_of_pos (p := q) ht).deriv, hq] at h
    have hmul : t ^ (q - 1) *
        (((q + 1) * s₁) * t ^ 2 + ((q + 1) * a₁ - 2 * b_x - s₀) * t + (q * a₀)) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (Real.rpow_pos_of_pos ht (q - 1)).ne'
  obtain ⟨hs1_p, hs0_eq, ha0_p⟩ := quad_eq_zero_of_Ioi hquad_lam
  obtain ⟨hs1_q, hbx_eq, ha0_q⟩ := quad_eq_zero_of_Ioi hquad_eps
  have hs0 : s₀ = ((p + 1) / 3) * a₁ := by linarith
  have hbx : b_x = -((p - 3 * q - 2) / 6) * a₁ := by linarith
  refine ⟨s₁, a₁, a₀, b₁, c₄, c₃, hs1_p, hs1_q, ha0_p, ha0_q, fun w u hw ↦ ?_⟩
  obtain ⟨hx, he⟩ := hXY w u hw
  rw [hx, he, hs0, hbx]
  refine ⟨?_, ?_⟩
  · ext i
    simp only [ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, symX1_def, symX2_def, symX3_def, symX4_def, symXT1_def,
      symXTProj_def]
    fin_cases i <;> simp <;> ring
  · simp [symX1_def, symX2_def, symX3_def, symX4_def, symXT1_def, symXTProj_def,
      ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta]; ring

/-- Complete Lie point symmetry classification for the power-law time-varying qZK equation
`λ(t) = t^p, ε(t) = t^q` on `t > 0` whenever `(p, q) ≠ (0, 0)` and `(p, q) ≠ (1, -1)`: the
symmetry algebra is four-dimensional and spanned by `{X₂, X₃, X₄, X_T¹}`. -/
theorem isScalarPde3SymmetryOn_timeVar_pow_iff {p q : ℝ}
    (hpq0 : (p, q) ≠ (0, 0)) (hpq1 : (p, q) ≠ (1, -1))
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn (timeDom (Set.Ioi 0)) X
        (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ t ^ p) (fun t ↦ t ^ q)) ↔
      ∃ c₂ c₃ c₄ c₅ : ℝ, ∀ w u, 0 < w 0 →
        X.xi w u = (c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symXT1 p q).xi w u ∧
        X.eta w u = (c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symXT1 p q).eta w u := by
  constructor
  · intro hsym
    obtain ⟨s₁, a₁, a₀, b₁, c₄, c₃, hs1_p, hs1_q, ha0_p, ha0_q, hXY⟩ :=
      timeVar_pow_det_coeffs hX hsym
    have hs1 : s₁ = 0 := by
      by_contra hs
      exact hpq1 (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hs1_p).resolve_right hs))
        (by linarith [(mul_eq_zero.mp hs1_q).resolve_right hs]))
    have ha0 : a₀ = 0 := by
      by_contra ha
      exact hpq0 (Prod.ext ((mul_eq_zero.mp ha0_p).resolve_right ha)
        ((mul_eq_zero.mp ha0_q).resolve_right ha))
    refine ⟨b₁, c₃, c₄, a₁, fun w u hw ↦ ?_⟩
    simpa [hs1, ha0] using hXY w u hw
  · rintro ⟨c₂, c₃, c₄, c₅, hXY⟩
    rw [isScalarPde3SymmetryOn_congr_open timeDom_Ioi_isOpen
      (fun w u hw ↦ hXY w u (mem_timeDom_iff.mp hw))]
    exact (isScalarPde3SymmetryOn_timeVar_span3 _ _ c₂ c₃ c₄ _).add
      ((isScalarPde3SymmetryOn_symXT1 p q).smul c₅)
      (((isSmooth_symX2.smul c₂).add (isSmooth_symX3.smul c₃)).add (isSmooth_symX4.smul c₄))
      ((isSmooth_symXT1 p q).smul c₅)

/-- Complete five-dimensional Lie point symmetry classification for the exceptional power-law
time-varying qZK equation `λ(t) = t`, `ε(t) = t⁻¹` (`(p, q) = (1, -1)`) on `t > 0`, admitting the
additional conformal time symmetry `symXTProj = t² ∂_t + t z ∂_z + (z - t u) ∂_u`. -/
theorem isScalarPde3SymmetryOn_timeVar_pow_1_neg1_iff
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn (timeDom (Set.Ioi 0)) X
        (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ t ^ (1 : ℝ)) (fun t ↦ t ^ (-1 : ℝ))) ↔
      ∃ c₂ c₃ c₄ c₅ c₆ : ℝ, ∀ w u, 0 < w 0 →
        X.xi w u = (c₂ • symX2 + c₃ • symX3 + c₄ • symX4 +
          c₅ • symXT1 1 (-1) + c₆ • symXTProj).xi w u ∧
        X.eta w u = (c₂ • symX2 + c₃ • symX3 + c₄ • symX4 +
          c₅ • symXT1 1 (-1) + c₆ • symXTProj).eta w u := by
  constructor
  · intro hsym
    obtain ⟨s₁, a₁, a₀, b₁, c₄, c₃, _, _, ha0_p, _, hXY⟩ := timeVar_pow_det_coeffs hX hsym
    have ha0 : a₀ = 0 := by simpa using ha0_p
    refine ⟨b₁, c₃, c₄, a₁, s₁, fun w u hw ↦ ?_⟩
    simpa [ha0] using hXY w u hw
  · rintro ⟨c₂, c₃, c₄, c₅, c₆, hXY⟩
    rw [isScalarPde3SymmetryOn_congr_open timeDom_Ioi_isOpen
      (fun w u hw ↦ hXY w u (mem_timeDom_iff.mp hw))]
    have hs123 := ((isSmooth_symX2.smul c₂).add (isSmooth_symX3.smul c₃)).add
      (isSmooth_symX4.smul c₄)
    exact ((isScalarPde3SymmetryOn_timeVar_span3 _ _ c₂ c₃ c₄ _).add
      ((isScalarPde3SymmetryOn_symXT1 1 (-1)).smul c₅) hs123
      ((isSmooth_symXT1 1 (-1)).smul c₅)).add
      (isScalarPde3SymmetryOn_symXTProj.smul c₆)
      (hs123.add ((isSmooth_symXT1 1 (-1)).smul c₅)) (isSmooth_symXTProj.smul c₆)

/-- Complete Lie point symmetry classification for the exponential time-varying qZK equation
`λ(t) = exp (p * t), ε(t) = exp (q * t)` on `ℝ³` whenever `(p, q) ≠ (0, 0)`: the symmetry
algebra is four-dimensional and spanned by `{X₂, X₃, X₄, X_T²}`. -/
theorem isScalarPde3SymmetryOn_timeVar_exp_iff {p q : ℝ} (hpq : (p, q) ≠ (0, 0))
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X
        (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ Real.exp (p * t)) (fun t ↦ Real.exp (q * t))) ↔
      ∃ c₂ c₃ c₄ c₅ : ℝ, X = c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symXT2 p q := by
  constructor
  · intro hsym
    have hsym' : IsScalarPde3SymmetryOn (timeDom Set.univ) X
        (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ Real.exp (p * t)) (fun t ↦ Real.exp (q * t))) := by
      simpa [timeDom_univ] using hsym
    have hexp_d : ∀ r t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t :=
      fun r t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    obtain ⟨s₁, a₁, a₀, b_x, b₁, s₀, c₄, c₃, hXY, hdl, hde⟩ :=
      timeVarQzk_symmetries_general isOpen_univ ⟨0, trivial⟩ isPreconnected_univ
        (fun t _ ↦ (hexp_d p t).differentiableAt) (fun t _ ↦ (hexp_d q t).differentiableAt)
        (fun t _ ↦ Real.exp_ne_zero _) (fun t _ ↦ Real.exp_ne_zero _) hX hsym'
    have hql : ∀ t : ℝ, 0 < t →
        (p * s₁) * t ^ 2 + (p * a₁ - s₁) * t + (p * a₀ + a₁ - 3 * s₀) = 0 := fun t _ ↦ by
      have h := hdl t trivial; rw [(hexp_d p t).deriv] at h
      have hm : Real.exp (p * t) *
          ((p * s₁) * t ^ 2 + (p * a₁ - s₁) * t + (p * a₀ + a₁ - 3 * s₀)) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hm).resolve_left (Real.exp_ne_zero _)
    have hqe : ∀ t : ℝ, 0 < t →
        (q * s₁) * t ^ 2 + (q * a₁ + s₁) * t + (q * a₀ + a₁ - 2 * b_x - s₀) = 0 := fun t _ ↦ by
      have h := hde t trivial; rw [(hexp_d q t).deriv] at h
      have hm : Real.exp (q * t) *
          ((q * s₁) * t ^ 2 + (q * a₁ + s₁) * t + (q * a₀ + a₁ - 2 * b_x - s₀)) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hm).resolve_left (Real.exp_ne_zero _)
    obtain ⟨hps1, hpa1, hpa0⟩ := quad_eq_zero_of_Ioi hql
    obtain ⟨hqs1, hqa1, hqa0⟩ := quad_eq_zero_of_Ioi hqe
    have hs1 : s₁ = 0 := by
      by_contra hs
      exact hpq (Prod.ext ((mul_eq_zero.mp hps1).resolve_right hs)
        ((mul_eq_zero.mp hqs1).resolve_right hs))
    have ha1 : a₁ = 0 := by
      rw [hs1, sub_zero] at hpa1; rw [hs1, add_zero] at hqa1
      by_contra ha
      exact hpq (Prod.ext ((mul_eq_zero.mp hpa1).resolve_right ha)
        ((mul_eq_zero.mp hqa1).resolve_right ha))
    have hs0 : s₀ = (p / 3) * a₀ := by linarith
    have hbx : b_x = -((p - 3 * q) / 6) * a₀ := by linarith
    refine ⟨b₁, c₃, c₄, a₀, ?_⟩
    ext w u i
    · rw [(hXY w u trivial).1, hs1, ha1, hs0, hbx]
      fin_cases i <;> simp [symX2_def, symX3_def, symX4_def, symXT2_def] <;> ring
    · rw [(hXY w u trivial).2, hs1, ha1, hs0]
      simp [symX2_def, symX3_def, symX4_def, symXT2_def]; ring
  · rintro ⟨c₂, c₃, c₄, c₅, rfl⟩
    exact (isScalarPde3SymmetryOn_timeVar_generic_span _ _ c₂ c₃ c₄).add
      ((isScalarPde3SymmetryOn_symXT2 p q).smul c₅)
      (((isSmooth_symX2.smul c₂).add (isSmooth_symX3.smul c₃)).add (isSmooth_symX4.smul c₄))
      ((isSmooth_symXT2 p q).smul c₅)

/-- Generic non-enlargement witness: for `λ(t) = 1 + t²` and `ε(t) = 1`, the smooth Lie point
symmetry algebra of `timeVarQzkPde (fun _ ↦ 1) lam eps` is strictly the 3D span
`{symX2, symX3, symX4}`. -/
theorem isScalarPde3SymmetryOn_timeVar_generic_iff
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X
        (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ 1 + t ^ 2) (fun _ ↦ 1)) ↔
      ∃ c₂ c₃ c₄ : ℝ, X = c₂ • symX2 + c₃ • symX3 + c₄ • symX4 := by
  constructor
  · intro hsym
    have hsym' : IsScalarPde3SymmetryOn (timeDom Set.univ) X
        (timeVarQzkPde (fun _ ↦ 1) (fun t ↦ 1 + t ^ 2) (fun _ ↦ 1)) := by
      simpa [timeDom_univ] using hsym
    have hlamD : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).pow 2).const_add 1
    obtain ⟨s₁, a₁, a₀, b_x, b₁, s₀, c₄, c₃, hXY, hdl, hde⟩ :=
      timeVarQzk_symmetries_general isOpen_univ ⟨0, trivial⟩ isPreconnected_univ
        (fun t _ ↦ (hlamD t).differentiableAt) (fun _ _ ↦ differentiableAt_const 1)
        (fun t _ ↦ by positivity) (fun _ _ ↦ one_ne_zero) hX hsym'
    have he0 := hde 0 trivial; have he1 := hde 1 trivial
    simp only [deriv_const', zero_mul, zero_add, one_mul] at he0 he1
    have hs1 : s₁ = 0 := by linarith
    have hql : ∀ t : ℝ, 0 < t →
        (3 * a₁ - 3 * s₀) * t ^ 2 + (2 * a₀) * t + (a₁ - 3 * s₀) = 0 := fun t _ ↦ by
      have h := hdl t trivial; rw [(hlamD t).deriv, hs1] at h; linear_combination h
    obtain ⟨hq2, hq1, hq0⟩ := quad_eq_zero_of_Ioi hql
    have ha0 : a₀ = 0 := by linarith
    have ha1 : a₁ = 0 := by linarith
    have hs0 : s₀ = 0 := by linarith
    have hbx0 : b_x = 0 := by linarith
    refine ⟨b₁, c₃, c₄, ?_⟩
    ext w u i
    · rw [(hXY w u trivial).1, hs1, ha1, ha0, hbx0, hs0]
      fin_cases i
      · simp [symX2_def, symX3_def, symX4_def]
      · simp [symX2_def, symX3_def, symX4_def]
      · simp [symX2_def, symX3_def, symX4_def]; ring
    · rw [(hXY w u trivial).2, hs1, ha1, hs0]; simp [symX2_def, symX3_def, symX4_def]
  · rintro ⟨c₂, c₃, c₄, rfl⟩
    exact isScalarPde3SymmetryOn_timeVar_generic_span _ _ c₂ c₃ c₄

/-! ### 4. Commutator tables, Errata #7 refutations, and Lie subalgebras -/

/-- Commutator relations of the universal 3-dimensional abelian subalgebra `{sX2, sX3, sX4}`. -/
theorem timeVar_gen_brackets :
    ⁅sX2, sX3⁆ = 0 ∧ ⁅sX2, sX4⁆ = 0 ∧ ⁅sX3, sX4⁆ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sX2_eq, sX3_eq, sX4_eq, lie_mkAffineSmooth, SmoothPdeVec3.ext_iff]

/-- Complete commutator relations for the power-law time-varying symmetry algebra
`{sX2, sX3, sX4, sXT1 p q}` (`Section 5`, lines 741–743, repairing `[X₄, X_T¹]`). -/
theorem timeVar_pow_brackets (p q : ℝ) :
    ⁅sX2, sX3⁆ = 0 ∧ ⁅sX2, sX4⁆ = 0 ∧ ⁅sX3, sX4⁆ = 0 ∧
    ⁅sX2, sXT1 p q⁆ = (-(p - 3 * q - 2) / 6) • sX2 ∧
    ⁅sX3, sXT1 p q⁆ = ((p + 1) / 3) • sX3 ∧
    ⁅sX4, sXT1 p q⁆ = ((p - 2) / 3) • sX4 := by
  refine ⟨timeVar_gen_brackets.1, timeVar_gen_brackets.2.1, timeVar_gen_brackets.2.2,
    ?_, ?_, ?_⟩
  · simp [sX2_eq, sXT1_eq, lie_mkAffineSmooth, mkAffineSmooth_smul]
  · simp [sX3_eq, sXT1_eq, lie_mkAffineSmooth, mkAffineSmooth_smul]
  · simp [sX4_eq, sXT1_eq, lie_mkAffineSmooth, mkAffineSmooth_smul, mkAffineSmooth_eq_iff]; ring

/-- Complete commutator relations for the exponential time-varying symmetry algebra
`{sX2, sX3, sX4, sXT2 p q}` (`Section 5`, lines 747–749, repairing `[X₄, X_T²]`). -/
theorem timeVar_exp_brackets (p q : ℝ) :
    ⁅sX2, sX3⁆ = 0 ∧ ⁅sX2, sX4⁆ = 0 ∧ ⁅sX3, sX4⁆ = 0 ∧
    ⁅sX2, sXT2 p q⁆ = (-(p - 3 * q) / 6) • sX2 ∧
    ⁅sX3, sXT2 p q⁆ = (p / 3) • sX3 ∧
    ⁅sX4, sXT2 p q⁆ = -sX3 + (p / 3) • sX4 := by
  refine ⟨timeVar_gen_brackets.1, timeVar_gen_brackets.2.1, timeVar_gen_brackets.2.2,
    ?_, ?_, ?_⟩
  · simp [sX2_eq, sXT2_eq, lie_mkAffineSmooth, mkAffineSmooth_smul]
  · simp [sX3_eq, sXT2_eq, lie_mkAffineSmooth, mkAffineSmooth_smul]
  · rw [SmoothPdeVec3.ext_iff]
    simp only [sX4_eq, sXT2_eq, lie_mkAffineSmooth, SmoothPdeVec3.add_val,
      SmoothPdeVec3.neg_val, SmoothPdeVec3.smul_val, mkAffineSmooth_val, sX3_val, symX3_def]
    ext w u i
    · fin_cases i <;> simp; ring
    · simp

private lemma lieBracket_affineGen_symXTProj (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) (w : Fin 3 → ℝ)
    (u : ℝ) :
    ((affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).lieBracket symXTProj).xi w u =
      ![2 * w 0 * (a₀ * w 0 + b₀) - a₀ * w 0 ^ 2, 0,
        (a₀ * w 0 + b₀) * w 2 + w 0 * (a₂ * w 2 + c₂ * w 0 + b₂) -
          (c₂ * w 0 ^ 2 + a₂ * (w 0 * w 2))] ∧
    ((affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).lieBracket symXTProj).eta w u =
      (a₂ * w 2 + c₂ * w 0 + b₂) - (a₀ * w 0 + b₀) * u - w 0 * (α * u + β) -
        α * (w 2 - w 0 * u) := by
  have hsmA := isSmooth_affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β
  have hsmP := isSmooth_symXTProj
  have hdA_xi : ∀ m, Differentiable ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
      (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).xi q.1 q.2 m) := fun m q ↦
    (hsmA.contDiff_xi_coord m).differentiable (by simp) q
  have hdP_xi : ∀ m, Differentiable ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ symXTProj.xi q.1 q.2 m) :=
    fun m q ↦ (hsmP.contDiff_xi_coord m).differentiable (by simp) q
  have hdA_eta : Differentiable ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
      (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).eta q.1 q.2) := fun q ↦
    hsmA.contDiff_eta.differentiable (by simp) q
  have hdP_eta : Differentiable ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ symXTProj.eta q.1 q.2) := fun q ↦
    hsmP.contDiff_eta.differentiable (by simp) q
  have hp0 : ∀ j : Fin 3,
      indepPartial j (fun q ↦ symXTProj.xi q.1 q.2 0) w u = ![2 * w 0, 0, 0] j := fun j ↦ by
    rw [indepPartial_def]; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, symXTProj_xi_zero, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.cons_val_zero]
      exact (hd_proj_xi0_t w).deriv
    · simp [symXTProj_xi_zero]
    · simp [symXTProj_xi_zero]
  have hp1 : ∀ j : Fin 3, indepPartial j (fun q ↦ symXTProj.xi q.1 q.2 1) w u = 0 := fun j ↦ by
    rw [indepPartial_def]; simp
  have hp2 : ∀ j : Fin 3,
      indepPartial j (fun q ↦ symXTProj.xi q.1 q.2 2) w u = ![w 2, 0, w 0] j := fun j ↦ by
    rw [indepPartial_def]; fin_cases j
    · dsimp
      rw [show (fun τ : ℝ ↦ symXTProj.xi (w + τ • Pi.single 0 1, u).1
          (w + τ • Pi.single 0 1, u).2 2) = fun τ ↦ (w 0 + τ) * w 2 from
        funext fun τ ↦ by simp]
      exact (hd_proj_xi2_t w).deriv
    · simp [symXTProj_xi_two]
    · dsimp
      rw [show (fun τ : ℝ ↦ symXTProj.xi (w + τ • Pi.single 2 1, u).1
          (w + τ • Pi.single 2 1, u).2 2) = fun τ ↦ w 0 * (w 2 + τ) from
        funext fun τ ↦ by simp]
      exact (hd_proj_xi2_z w).deriv
  have hpu : ∀ m : Fin 3, depPartial (fun q ↦ symXTProj.xi q.1 q.2 m) w u = 0 := fun m ↦ by
    rw [depPartial_def]; simp [symXTProj]
  have hpe : ∀ j : Fin 3,
      indepPartial j (fun q ↦ symXTProj.eta q.1 q.2) w u = ![-u, 0, 1] j := fun j ↦ by
    rw [indepPartial_def]; fin_cases j
    · dsimp
      rw [show (fun τ : ℝ ↦ symXTProj.eta (w + τ • Pi.single 0 1, u).1
          (w + τ • Pi.single 0 1, u).2) = fun τ ↦ w 2 - (w 0 + τ) * u from
        funext fun τ ↦ by simp]
      exact (hd_proj_eta_t w u).deriv
    · simp [symXTProj_eta]
    · dsimp
      rw [show (fun τ : ℝ ↦ symXTProj.eta (w + τ • Pi.single 2 1, u).1
          (w + τ • Pi.single 2 1, u).2) = fun τ ↦ (w 2 + τ) - w 0 * u from
        funext fun τ ↦ by simp]
      exact (hd_proj_eta_z w u).deriv
  have hpeu : depPartial (fun q ↦ symXTProj.eta q.1 q.2) w u = -w 0 := by
    rw [depPartial_def]
    rw [show (fun τ : ℝ ↦ symXTProj.eta w (u + τ)) = fun τ ↦ w 2 - w 0 * (u + τ) from
      funext fun τ ↦ by simp]
    exact (hd_proj_eta_u w u).deriv
  have ha_xi : ∀ i j : Fin 3,
      indepPartial j (fun q ↦ (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).xi q.1 q.2 i) w u =
        if i = 0 then ![a₀, 0, 0] j else if i = 1 then ![0, a₁, 0] j else ![c₂, 0, a₂] j :=
    fun i j ↦ by
      rw [indepPartial_def]
      fin_cases i <;> fin_cases j <;>
        simp [affineGen_xi_zero, affineGen_xi_one, affineGen_xi_two]
  have ha_xiu : ∀ i : Fin 3,
      depPartial (fun q ↦ (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).xi q.1 q.2 i) w u = 0 :=
    fun i ↦ by
      rw [depPartial_def]
      fin_cases i <;> simp [affineGen_xi_zero, affineGen_xi_one, affineGen_xi_two]
  have ha_eta : ∀ j : Fin 3,
      indepPartial j (fun q ↦ (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).eta q.1 q.2) w u = 0 :=
    fun j ↦ by rw [indepPartial_def]; simp [affineGen_eta]
  have ha_etau :
      depPartial (fun q ↦ (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).eta q.1 q.2) w u = α := by
    rw [depPartial_def]; simp [affineGen_eta]
  constructor
  · ext i
    rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (hdA_xi i (w, u)) (hdP_xi i (w, u)),
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp_rw [hpu, ha_xiu, ha_xi]
    fin_cases i
    · dsimp; rw [hp0 0, hp0 1, hp0 2]
      simp [affineGen_xi_zero, symXTProj_xi_zero]; ring
    · dsimp; rw [hp1 0, hp1 1, hp1 2]
      simp [affineGen_xi_one, symXTProj_xi_one]
    · dsimp; rw [hp2 0, hp2 1, hp2 2]
      simp [affineGen_xi_zero, affineGen_xi_two, symXTProj_xi_zero, symXTProj_xi_two]; ring
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (hdA_eta (w, u)) (hdP_eta (w, u)),
      Fin.sum_univ_three, Fin.sum_univ_three, hpeu, ha_etau, hpe 0, hpe 1, hpe 2,
      ha_eta 0, ha_eta 1, ha_eta 2]
    simp only [affineGen_xi_zero, affineGen_xi_two, affineGen_eta, symXTProj_eta]
    simp; ring

/-- Commutator relations of the fifth projective time symmetry `sXTProj` with `{sX2, sX3, sX4,
sXT1 1 (-1)}` at `(p, q) = (1, -1)`. -/
theorem timeVar_pow_1_neg1_proj_brackets :
    ⁅sX2, sXTProj⁆ = 0 ∧ ⁅sX3, sXTProj⁆ = sX4 ∧ ⁅sX4, sXTProj⁆ = 0 ∧
      ⁅sXT1 1 (-1), sXTProj⁆ = sXTProj := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w u i <;> simp only [SmoothPdeVec3.lie_val, sX2_val, sXTProj_val, symX2_def,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).1,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).2,
      SmoothPdeVec3.zero_val, ScalarPdeVectorField.zero_xi, ScalarPdeVectorField.zero_eta,
      Pi.zero_apply]
    · fin_cases i <;> simp
    · ring
  · ext w u i <;> simp only [SmoothPdeVec3.lie_val, sX3_val, sXTProj_val, symX3_def,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).1,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).2,
      sX4_val, symX4_def, affineGen_eta]
    · fin_cases i <;> simp
    · ring
  · ext w u i <;> simp only [SmoothPdeVec3.lie_val, sX4_val, sXTProj_val, symX4_def,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).1,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).2,
      SmoothPdeVec3.zero_val, ScalarPdeVectorField.zero_xi, ScalarPdeVectorField.zero_eta,
      Pi.zero_apply]
    · fin_cases i <;> simp; ring
    · ring
  · ext w u i <;> simp only [SmoothPdeVec3.lie_val, sXT1_val, sXTProj_val, symXT1_def,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).1,
      (lieBracket_affineGen_symXTProj _ _ _ _ _ _ _ _ _ w u).2]
    · fin_cases i <;> simp <;> ring
    · simp; ring

/-- Source-printed bracket `[X₄, X_T¹] = X₄` holds if and only if `p = 5` (`Errata #7`). -/
theorem timeVar_pow_printed_bracket_iff (p q : ℝ) :
    ⁅sX4, sXT1 p q⁆ = sX4 ↔ p = 5 := by
  rw [(timeVar_pow_brackets p q).2.2.2.2.2]
  simp only [sX4_eq, mkAffineSmooth_smul, mkAffineSmooth_eq_iff]
  constructor
  · rintro ⟨-, -, -, -, -, hc, -, -, -⟩; linarith
  · rintro rfl; norm_num

/-- Errata #7 refutation (power-law case): for all `p ≠ 5` and all `q : ℝ`, the source-printed
identity `[X₄, X_T¹] = X₄` fails. -/
theorem timeVar_pow_printed_bracket_refutation {p : ℝ} (hp : p ≠ 5) (q : ℝ) :
    ⁅sX4, sXT1 p q⁆ ≠ sX4 :=
  fun h ↦ hp ((timeVar_pow_printed_bracket_iff p q).mp h)

/-- Errata #7 refutation (exponential case): for all `p, q : ℝ`, the source-printed identity
`[X₄, X_T¹] = -X₂ + (p / 3) X₄` fails with `X_T²` (as well as with `X_T¹`) because its `∂_z`
coefficient is `-1` rather than `-∂_x`. -/
theorem timeVar_exp_printed_bracket_refutation (p q : ℝ) :
    ⁅sX4, sXT2 p q⁆ ≠ -sX2 + (p / 3) • sX4 := by
  rw [(timeVar_exp_brackets p q).2.2.2.2.2]
  intro h
  have hc := congrArg (fun X : SmoothPdeVec3 ↦ X.val.xi 0 0 1) h
  simp [sX2_val, sX3_val, sX4_val, symX2_def, symX3_def, symX4_def] at hc

/-- Errata #7 literal-typo refutation (exponential case): for all `p, q : ℝ`, the verbatim
source-printed formula `[X₄, X_T¹] = -X₂ + (p / 3) X₄` also fails with `sXT1 p q`. -/
theorem timeVar_exp_printed_literal_bracket_refutation (p q : ℝ) :
    ⁅sX4, sXT1 p q⁆ ≠ -sX2 + (p / 3) • sX4 := by
  rw [(timeVar_pow_brackets p q).2.2.2.2.2]
  intro h
  have hc := congrArg (fun X : SmoothPdeVec3 ↦ X.val.xi 0 0 1) h
  simp [sX2_val, sX4_val, symX2_def, symX4_def] at hc

/-- Universal 3-dimensional abelian Lie symmetry subalgebra `span {sX2, sX3, sX4}` (`3A₁`) of the
time-varying `(2+1)` qZK equation. -/
noncomputable def timeVarGenLieAlg : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX2, sX3, sX4}

private noncomputable def timeVarGenSubalg : LieSubalgebra ℝ SmoothPdeVec3 :=
  { toSubmodule := Submodule.span ℝ {sX2, sX3, sX4}
    lie_mem' := by
      have ⟨h23, h24, h34⟩ := timeVar_gen_brackets
      have h32 : ⁅sX3, sX2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
      have h42 : ⁅sX4, sX2⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
      have h43 : ⁅sX4, sX3⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
      intro Y Z hY hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · intro X hX
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
        · intro W hW
          rcases hX with rfl | rfl | rfl <;> rcases hW with rfl | rfl | rfl <;>
            simp [h23, h24, h34, h32, h42, h43]
        · simp
        · intro _ _ _ _ ha hb; rw [lie_add]; exact Submodule.add_mem _ ha hb
        · intro r _ _ ha; rw [lie_smul]; exact Submodule.smul_mem _ r ha
      · simp
      · intro _ _ _ _ ha hb; rw [add_lie]; exact Submodule.add_mem _ ha hb
      · intro r _ _ ha; rw [smul_lie]; exact Submodule.smul_mem _ r ha }

private lemma timeVarGenLieAlg_eq_subalg : timeVarGenLieAlg = timeVarGenSubalg := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) ?_
  · intro x hx; exact Submodule.subset_span hx
  · intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy; exact LieSubalgebra.subset_lieSpan hy
    · exact zero_mem _
    · intro _ _ _ _ ha hb; exact add_mem ha hb
    · intro r _ _ ha; exact Submodule.smul_mem _ r ha

/-- Membership characterization for `timeVarGenLieAlg`. -/
theorem mem_timeVarGenLieAlg_iff (X : SmoothPdeVec3) :
    X ∈ timeVarGenLieAlg ↔ ∃ c₂ c₃ c₄ : ℝ, X = c₂ • sX2 + c₃ • sX3 + c₄ • sX4 := by
  rw [timeVarGenLieAlg_eq_subalg]
  change X ∈ Submodule.span ℝ {sX2, sX3, sX4} ↔ _
  constructor
  · intro hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨a₂, a₃, a₄, rfl⟩ ⟨b₂, b₃, b₄, rfl⟩
      exact ⟨a₂ + b₂, a₃ + b₃, a₄ + b₄, by simp [add_smul]; module⟩
    · rintro r _ _ ⟨a₂, a₃, a₄, rfl⟩
      exact ⟨r * a₂, r * a₃, r * a₄, by simp [smul_add, mul_smul]⟩
  · rintro ⟨c₂, c₃, c₄, rfl⟩
    have h2 : sX2 ∈ Submodule.span ℝ {sX2, sX3, sX4} := Submodule.subset_span (by simp)
    have h3 : sX3 ∈ Submodule.span ℝ {sX2, sX3, sX4} := Submodule.subset_span (by simp)
    have h4 : sX4 ∈ Submodule.span ℝ {sX2, sX3, sX4} := Submodule.subset_span (by simp)
    exact add_mem (add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h3))
      (Submodule.smul_mem _ _ h4)

/-- Basis `(sX2, sX3, sX4)` of `timeVarGenLieAlg`. -/
noncomputable def timeVarGenBasis : Basis (Fin 3) ℝ timeVarGenLieAlg := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] SmoothPdeVec3 :=
    { toFun := fun c ↦ c 0 • sX2 + c 1 • sX3 + c 2 • sX4
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_smul' := fun r x ↦ by simp [smul_add, mul_smul] }
  have hinj : Function.Injective f := by
    intro x y h
    have hc : mkAffineSmooth 0 0 0 (x 0) 0 (x 2) (x 1) 0 (x 2) =
        mkAffineSmooth 0 0 0 (y 0) 0 (y 2) (y 1) 0 (y 2) := by
      simpa [f, sX2_eq, sX3_eq, sX4_eq, mkAffineSmooth_smul, mkAffineSmooth_add] using h
    obtain ⟨-, -, -, h0, -, h2, h1, -, -⟩ := mkAffineSmooth_eq_iff.mp hc
    ext i; fin_cases i <;> assumption
  have hrange : timeVarGenLieAlg.toSubmodule = LinearMap.range f := by
    ext Y
    change Y ∈ timeVarGenLieAlg ↔ _
    rw [mem_timeVarGenLieAlg_iff]
    constructor
    · rintro ⟨c₂, c₃, c₄, rfl⟩; exact ⟨![c₂, c₃, c₄], rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c 0, c 1, c 2, rfl⟩
  exact Basis.ofEquivFun <|
    (LinearEquiv.ofEq timeVarGenLieAlg.toSubmodule (LinearMap.range f) hrange).trans
      (LinearEquiv.ofInjective f hinj).symm

/-- `timeVarGenLieAlg` is abelian (`3A₁`). -/
theorem isLieAbelian_timeVarGenLieAlg : IsLieAbelian timeVarGenLieAlg := by
  constructor
  rintro ⟨X, hX⟩ ⟨Y, hY⟩
  rw [← Subtype.coe_inj, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
  obtain ⟨a₂, a₃, a₄, rfl⟩ := (mem_timeVarGenLieAlg_iff X).mp hX
  obtain ⟨b₂, b₃, b₄, rfl⟩ := (mem_timeVarGenLieAlg_iff Y).mp hY
  have ⟨h23, h24, h34⟩ := timeVar_gen_brackets
  have h32 : ⁅sX3, sX2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
  have h42 : ⁅sX4, sX2⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
  have h43 : ⁅sX4, sX3⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
  simp [add_lie, lie_add, smul_lie, lie_smul, h23, h24, h34, h32, h42, h43]

/-- Dimension of `timeVarGenLieAlg` is `3`. -/
theorem finrank_timeVarGenLieAlg : Module.finrank ℝ timeVarGenLieAlg = 3 := by
  rw [Module.finrank_eq_card_basis timeVarGenBasis, Fintype.card_fin]

private noncomputable def mkSubalgOfSpan4 (X4 : SmoothPdeVec3)
    (h24 : ∃ a₂ a₃ a₄ : ℝ, ⁅sX2, X4⁆ = a₂ • sX2 + a₃ • sX3 + a₄ • sX4)
    (h34 : ∃ b₂ b₃ b₄ : ℝ, ⁅sX3, X4⁆ = b₂ • sX2 + b₃ • sX3 + b₄ • sX4)
    (h44 : ∃ c₂ c₃ c₄ : ℝ, ⁅sX4, X4⁆ = c₂ • sX2 + c₃ • sX3 + c₄ • sX4) :
    LieSubalgebra ℝ SmoothPdeVec3 :=
  { toSubmodule := Submodule.span ℝ {sX2, sX3, sX4, X4}
    lie_mem' := by
      have ⟨h23, h24g, h34g⟩ := timeVar_gen_brackets
      have h32 : ⁅sX3, sX2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
      have h42 : ⁅sX4, sX2⁆ = 0 := by rw [← lie_skew, h24g, neg_zero]
      have h43 : ⁅sX4, sX3⁆ = 0 := by rw [← lie_skew, h34g, neg_zero]
      have hcom : ∀ a b c : ℝ,
          a • sX2 + b • sX3 + c • sX4 ∈ Submodule.span ℝ {sX2, sX3, sX4, X4} := fun a b c ↦
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ b (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
      obtain ⟨a₂, a₃, a₄, ha⟩ := h24
      obtain ⟨b₂, b₃, b₄, hb⟩ := h34
      obtain ⟨c₂, c₃, c₄, hc⟩ := h44
      have hx2 : ⁅X4, sX2⁆ = -(a₂ • sX2 + a₃ • sX3 + a₄ • sX4) := by rw [← lie_skew, ha]
      have hx3 : ⁅X4, sX3⁆ = -(b₂ • sX2 + b₃ • sX3 + b₄ • sX4) := by rw [← lie_skew, hb]
      have hx4 : ⁅X4, sX4⁆ = -(c₂ • sX2 + c₃ • sX3 + c₄ • sX4) := by rw [← lie_skew, hc]
      intro Y Z hY hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · intro U hU
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
        · intro V hV
          rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl
          · simp
          · simp [h23]
          · simp [h24g]
          · rw [ha]; exact hcom _ _ _
          · simp [h32]
          · simp
          · simp [h34g]
          · rw [hb]; exact hcom _ _ _
          · simp [h42]
          · simp [h43]
          · simp
          · rw [hc]; exact hcom _ _ _
          · rw [hx2]; exact Submodule.neg_mem _ (hcom _ _ _)
          · rw [hx3]; exact Submodule.neg_mem _ (hcom _ _ _)
          · rw [hx4]; exact Submodule.neg_mem _ (hcom _ _ _)
          · simp
        · simp
        · intro _ _ _ _ h1 h2; rw [lie_add]; exact Submodule.add_mem _ h1 h2
        · intro r _ _ h1; rw [lie_smul]; exact Submodule.smul_mem _ r h1
      · simp
      · intro _ _ _ _ h1 h2; rw [add_lie]; exact Submodule.add_mem _ h1 h2
      · intro r _ _ h1; rw [smul_lie]; exact Submodule.smul_mem _ r h1 }

private lemma lieSpan4_eq_mkSubalg (X4 : SmoothPdeVec3)
    (h24 : ∃ a₂ a₃ a₄ : ℝ, ⁅sX2, X4⁆ = a₂ • sX2 + a₃ • sX3 + a₄ • sX4)
    (h34 : ∃ b₂ b₃ b₄ : ℝ, ⁅sX3, X4⁆ = b₂ • sX2 + b₃ • sX3 + b₄ • sX4)
    (h44 : ∃ c₂ c₃ c₄ : ℝ, ⁅sX4, X4⁆ = c₂ • sX2 + c₃ • sX3 + c₄ • sX4) :
    LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX2, sX3, sX4, X4} =
      mkSubalgOfSpan4 X4 h24 h34 h44 := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) ?_
  · intro x hx; exact Submodule.subset_span hx
  · intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy; exact LieSubalgebra.subset_lieSpan hy
    · exact zero_mem _
    · intro _ _ _ _ ha hb; exact add_mem ha hb
    · intro r _ _ ha; exact Submodule.smul_mem _ r ha

private lemma mem_mkSubalgOfSpan4_iff (X4 : SmoothPdeVec3)
    (h24 : ∃ a₂ a₃ a₄ : ℝ, ⁅sX2, X4⁆ = a₂ • sX2 + a₃ • sX3 + a₄ • sX4)
    (h34 : ∃ b₂ b₃ b₄ : ℝ, ⁅sX3, X4⁆ = b₂ • sX2 + b₃ • sX3 + b₄ • sX4)
    (h44 : ∃ c₂ c₃ c₄ : ℝ, ⁅sX4, X4⁆ = c₂ • sX2 + c₃ • sX3 + c₄ • sX4)
    (X : SmoothPdeVec3) :
    X ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX2, sX3, sX4, X4} ↔
      ∃ c₂ c₃ c₄ c₅ : ℝ, X = c₂ • sX2 + c₃ • sX3 + c₄ • sX4 + c₅ • X4 := by
  rw [lieSpan4_eq_mkSubalg X4 h24 h34 h44]
  change X ∈ Submodule.span ℝ {sX2, sX3, sX4, X4} ↔ _
  constructor
  · intro hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨a₂, a₃, a₄, a₅, rfl⟩ ⟨b₂, b₃, b₄, b₅, rfl⟩
      exact ⟨a₂ + b₂, a₃ + b₃, a₄ + b₄, a₅ + b₅, by simp [add_smul]; module⟩
    · rintro r _ _ ⟨a₂, a₃, a₄, a₅, rfl⟩
      exact ⟨r * a₂, r * a₃, r * a₄, r * a₅, by simp [smul_add, mul_smul]⟩
  · rintro ⟨c₂, c₃, c₄, c₅, rfl⟩
    have h2 : sX2 ∈ Submodule.span ℝ {sX2, sX3, sX4, X4} := Submodule.subset_span (by simp)
    have h3 : sX3 ∈ Submodule.span ℝ {sX2, sX3, sX4, X4} := Submodule.subset_span (by simp)
    have h4 : sX4 ∈ Submodule.span ℝ {sX2, sX3, sX4, X4} := Submodule.subset_span (by simp)
    have h5 : X4 ∈ Submodule.span ℝ {sX2, sX3, sX4, X4} := Submodule.subset_span (by simp)
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h3))
      (Submodule.smul_mem _ _ h4)) (Submodule.smul_mem _ _ h5)

private noncomputable def span4Basis (L : LieSubalgebra ℝ SmoothPdeVec3)
    (X4 : SmoothPdeVec3) (a₀ b₀ a₁ a₂ α : ℝ) (ha0b0 : a₀ ≠ 0 ∨ b₀ ≠ 0)
    (hX4 : X4 = mkAffineSmooth a₀ b₀ a₁ 0 a₂ 0 0 α 0)
    (hL : ∀ Y, Y ∈ L ↔ ∃ c₂ c₃ c₄ c₅ : ℝ, Y = c₂ • sX2 + c₃ • sX3 + c₄ • sX4 + c₅ • X4) :
    Basis (Fin 4) ℝ L := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] SmoothPdeVec3 :=
    { toFun := fun c ↦ c 0 • sX2 + c 1 • sX3 + c 2 • sX4 + c 3 • X4
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_smul' := fun r x ↦ by simp [smul_add, mul_smul] }
  have hinj : Function.Injective f := by
    intro x y h
    have hc : mkAffineSmooth (x 3 * a₀) (x 3 * b₀) (x 3 * a₁) (x 0) (x 3 * a₂) (x 2) (x 1)
          (x 3 * α) (x 2) =
        mkAffineSmooth (y 3 * a₀) (y 3 * b₀) (y 3 * a₁) (y 0) (y 3 * a₂) (y 2) (y 1)
          (y 3 * α) (y 2) := by
      simpa [f, hX4, sX2_eq, sX3_eq, sX4_eq, mkAffineSmooth_smul, mkAffineSmooth_add] using h
    obtain ⟨ha, hb, -, h0, -, h2, h1, -, -⟩ := mkAffineSmooth_eq_iff.mp hc
    have h3 : x 3 = y 3 := by
      rcases ha0b0 with ha0 | hb0
      · exact mul_right_cancel₀ ha0 ha
      · exact mul_right_cancel₀ hb0 hb
    ext i; fin_cases i <;> assumption
  have hrange : L.toSubmodule = LinearMap.range f := by
    ext Y
    change Y ∈ L ↔ _
    rw [hL]
    constructor
    · rintro ⟨c₂, c₃, c₄, c₅, rfl⟩; exact ⟨![c₂, c₃, c₄, c₅], rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c 0, c 1, c 2, c 3, rfl⟩
  exact Basis.ofEquivFun <|
    (LinearEquiv.ofEq L.toSubmodule (LinearMap.range f) hrange).trans
      (LinearEquiv.ofInjective f hinj).symm

/-- 4-dimensional power-law symmetry Lie subalgebra `span {sX2, sX3, sX4, sXT1 p q}`. -/
noncomputable def timeVarPowLieAlg (p q : ℝ) : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX2, sX3, sX4, sXT1 p q}

/-- Membership characterization for `timeVarPowLieAlg p q`. -/
theorem mem_timeVarPowLieAlg_iff (p q : ℝ) (X : SmoothPdeVec3) :
    X ∈ timeVarPowLieAlg p q ↔
      ∃ c₂ c₃ c₄ c₅ : ℝ, X = c₂ • sX2 + c₃ • sX3 + c₄ • sX4 + c₅ • sXT1 p q :=
  have hb := timeVar_pow_brackets p q
  mem_mkSubalgOfSpan4_iff (sXT1 p q)
    ⟨-(p - 3 * q - 2) / 6, 0, 0, by simp [hb.2.2.2.1]⟩
    ⟨0, (p + 1) / 3, 0, by simp [hb.2.2.2.2.1]⟩
    ⟨0, 0, (p - 2) / 3, by simp [hb.2.2.2.2.2]⟩ X

/-- Basis `(sX2, sX3, sX4, sXT1 p q)` of `timeVarPowLieAlg p q`. -/
noncomputable def timeVarPowBasis (p q : ℝ) : Basis (Fin 4) ℝ (timeVarPowLieAlg p q) :=
  span4Basis (timeVarPowLieAlg p q) (sXT1 p q) 1 0
    (-(p - 3 * q - 2) / 6) ((p + 1) / 3) ((p - 2) / 3) (Or.inl one_ne_zero) (sXT1_eq p q)
    (mem_timeVarPowLieAlg_iff p q)

/-- Dimension of `timeVarPowLieAlg p q` is `4`. -/
theorem finrank_timeVarPowLieAlg (p q : ℝ) :
    Module.finrank ℝ (timeVarPowLieAlg p q) = 4 := by
  rw [Module.finrank_eq_card_basis (timeVarPowBasis p q), Fintype.card_fin]

/-- 4-dimensional exponential symmetry Lie subalgebra `span {sX2, sX3, sX4, sXT2 p q}`. -/
noncomputable def timeVarExpLieAlg (p q : ℝ) : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX2, sX3, sX4, sXT2 p q}

/-- Membership characterization for `timeVarExpLieAlg p q`. -/
theorem mem_timeVarExpLieAlg_iff (p q : ℝ) (X : SmoothPdeVec3) :
    X ∈ timeVarExpLieAlg p q ↔
      ∃ c₂ c₃ c₄ c₅ : ℝ, X = c₂ • sX2 + c₃ • sX3 + c₄ • sX4 + c₅ • sXT2 p q :=
  have hb := timeVar_exp_brackets p q
  mem_mkSubalgOfSpan4_iff (sXT2 p q)
    ⟨-(p - 3 * q) / 6, 0, 0, by simp [hb.2.2.2.1]⟩
    ⟨0, p / 3, 0, by simp [hb.2.2.2.2.1]⟩
    ⟨0, -1, p / 3, by simp [hb.2.2.2.2.2]⟩ X

/-- Basis `(sX2, sX3, sX4, sXT2 p q)` of `timeVarExpLieAlg p q`. -/
noncomputable def timeVarExpBasis (p q : ℝ) : Basis (Fin 4) ℝ (timeVarExpLieAlg p q) :=
  span4Basis (timeVarExpLieAlg p q) (sXT2 p q) 0 1
    (-(p - 3 * q) / 6) (p / 3) (p / 3) (Or.inr one_ne_zero) (sXT2_eq p q)
    (mem_timeVarExpLieAlg_iff p q)

/-- Dimension of `timeVarExpLieAlg p q` is `4`. -/
theorem finrank_timeVarExpLieAlg (p q : ℝ) :
    Module.finrank ℝ (timeVarExpLieAlg p q) = 4 := by
  rw [Module.finrank_eq_card_basis (timeVarExpBasis p q), Fintype.card_fin]

end Papers.arxiv_2107_01647
