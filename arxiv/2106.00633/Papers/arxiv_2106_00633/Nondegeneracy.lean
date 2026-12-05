module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_00633.SublinearConvergence

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Nondegenerate Source Conditions and Uniqueness of Minimizers

Formalizes the structural assumptions and uniqueness result in the first half of Section 5.2
(`\label{subsec:improved}`) of Trautmann–Walter:

- First nondegeneracy assumption `\label{ass:nondegeneratesource1}` in
  `Papers.«arxiv-2106.00633».NondegenerateSourceAssump1` together with the finite-dimensional
  observation operator `Papers.«arxiv-2106.00633».khatOp` ($\widehat{\mathbf{K}}$), its
  injectivity `khatOp_injective`, and coercivity `exists_cK_le_norm_khatOp`.
- Uniqueness and piecewise-constant Dirac representation of `\bar{u}` (`\label{coroll:uniqueness}`)
  in `coroll_uniqueness_decomp` and `exists_unique_minimizer_of_nondegenerateSource1`.
- Isolation of global dual maximizers `\eqref{eq:isolofvals}` in
  `Papers.«arxiv-2106.00633».IsIsolatedMaximizers` and `exists_isIsolatedMaximizers`.
- Second nondegeneracy assumption (`\label{ass:nondegeneratesource2}`) and the $C^2$ Hessian
  criterion (`\label{rem:quadgrowth}`) in `Papers.«arxiv-2106.00633».HasAdjointLInfty`,
  `Papers.«arxiv-2106.00633».NondegenerateSourceAssump2`, `exists_quadGrowth_of_contDiff_two`, and
  `nondegenerateSourceAssump2_of_contDiff_two`.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.2, lines 871–932):

- `\label{ass:nondegeneratesource1}` — `NondegenerateSourceAssump1`, `khatOp`.
- `\label{coroll:uniqueness}` — `coroll_uniqueness_decomp`,
  `exists_unique_minimizer_of_nondegenerateSource1`.
- `\label{eq:isolofvals}` — `IsIsolatedMaximizers`, `exists_isIsolatedMaximizers`.
- `\label{ass:nondegeneratesource2}` — `HasAdjointLInfty`, `NondegenerateSourceAssump2`.
- `\label{rem:quadgrowth}` — `exists_quadGrowth_of_contDiff_two`,
  `nondegenerateSourceAssump2_of_contDiff_two`.

Notation note: line 879 prints `{e_i}^N_{i=1}` in place of `{e_i}^d_{i=1}` (while
`\eqref{eq:linindass}` on line 881 uses `{Ke_i\chi_I}^d_{i=1}`), line 895 omits `\mu_i` inside the
sum defining `\widehat{\mathbf{K}}(\mu, C)`, and line 927 prints `= \leq` and omits the
subscript `i` on `\bar{t}` in `\label{rem:quadgrowth}`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Step-indicator scaling, `khatOp`, and first nondegeneracy assumption -/

section NondegenerateSource1

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Scaling of `VectorIntervalBV.jumpIndicator` in the jump vector. -/
theorem jumpIndicator_smul (hT : 0 < T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    VectorIntervalBV.jumpIndicator hT ht₀ (r • v) =
      r • VectorIntervalBV.jumpIndicator hT ht₀ v := by
  apply (VectorIntervalBV.bvEquivMeasureProd hT).injective
  refine Prod.ext ?_ ?_
  · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
      VectorIntervalBV.derivMeasure_jumpIndicator, VectorIntervalBV.derivMeasure_smul,
      VectorIntervalBV.derivMeasure_jumpIndicator, VectorMeasure.bvDirac_smul]
  · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
      VectorIntervalBV.meanValue_jumpIndicator, VectorIntervalBV.meanValue_smul,
      VectorIntervalBV.meanValue_jumpIndicator, smul_comm]

/-- Canonical optimal jump weight `‖uBar'{tBar i}‖`. -/
def optJumpWeight (uBar : BVSpace T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (i : Fin N) : ℝ :=
  ‖(uBar.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))) {tBar i}‖

theorem optJumpWeight_def (uBar : BVSpace T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (i : Fin N) :
    optJumpWeight uBar tBar i =
      ‖(uBar.derivMeasure :
        VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))) {tBar i}‖ := by
  rfl

theorem optJumpWeight_nonneg (uBar : BVSpace T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (i : Fin N) :
    0 ≤ optJumpWeight uBar tBar i :=
  norm_nonneg _

/-- Canonical optimal jump direction `β⁻¹ • dualCurve hT K F uBar (tBar i : ℝ)`. -/
def optJumpDir (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  β⁻¹ • dualCurve hT K F uBar (tBar i : ℝ)

theorem optJumpDir_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (i : Fin N) :
    optJumpDir hT K F β uBar tBar i = β⁻¹ • dualCurve hT K F uBar (tBar i : ℝ) := by rfl

/-- Canonical constant offset `C` in the piecewise-constant decomposition of `u : BVSpace T d`
with Dirac support contained in `range tBar`. -/
def optConstOffset (T : ℝ) (u : BVSpace T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) :
    EuclideanSpace ℝ (Fin d) :=
  u.meanValue - ∑ i : Fin N, ((T - (tBar i : ℝ)) / T) •
    ((u.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))) {tBar i})

theorem optConstOffset_def (T : ℝ) (u : BVSpace T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) :
    optConstOffset T u tBar = u.meanValue - ∑ i : Fin N, ((T - (tBar i : ℝ)) / T) •
      ((u.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)))
        {tBar i}) := by
  rfl

/-- Finite-dimensional observation operator
$\widehat{\mathbf{K}}(\mu, C) = K(C \chi_I) + \sum_{i=1}^N \mu_i K(\bar{\mathbf{v}}_i
\chi_{\bar{t}_i})$. -/
def khatOp (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (β : ℝ) (uBar : BVSpace T d) (F : Y → ℝ) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) :
    (Fin N → ℝ) × EuclideanSpace ℝ (Fin d) →L[ℝ] Y :=
  let lin : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d) →ₗ[ℝ] BVSpace T d :=
    { toFun := fun p ↦ VectorIntervalBV.constBV 0 T p.2 +
        ∑ i : Fin N, p.1 i • VectorIntervalBV.jumpIndicator hT (tBar i).2
          (optJumpDir hT K F β uBar tBar i)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, VectorIntervalBV.constBV_add,
          add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          VectorIntervalBV.constBV_smul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul] }
  ((obsOp hT K).toLinearMap.comp lin).toContinuousLinearMap

theorem khatOp_apply (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (β : ℝ) (uBar : BVSpace T d) (F : Y → ℝ) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (μ : Fin N → ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    khatOp hT K β uBar F tBar (μ, C) =
      obsOp hT K (VectorIntervalBV.constBV 0 T C +
        ∑ i : Fin N, μ i • VectorIntervalBV.jumpIndicator hT (tBar i).2
          (optJumpDir hT K F β uBar tBar i)) := by rfl

/-- First nondegeneracy source condition: the optimal dual curve `\bar{p}` attains norm `β` at
finitely many interior points `{tBar_i}_{i : Fin N}`, and
`{K pBar(tBar_i) χ_{tBar_i}} ∪ {K e_j χ_I}` is linearly independent in `Y`. -/
def NondegenerateSourceAssump1 (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) : Prop :=
  ∃ (hT0 : dualCurve hT K F uBar T = 0),
    ‖dualCurveC0 hT K F uBar hT0‖ = β ∧
    Set.range tBar = {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uBar (t : ℝ)‖ = β} ∧
    LinearIndependent ℝ (Sum.elim
      (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
        (dualCurve hT K F uBar (tBar i : ℝ))))
      (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
        (EuclideanSpace.single j (1 : ℝ)))))

theorem nondegenerateSourceAssump1_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) :
    NondegenerateSourceAssump1 hT K F β uBar tBar =
      ∃ (hT0 : dualCurve hT K F uBar T = 0),
        ‖dualCurveC0 hT K F uBar hT0‖ = β ∧
        Set.range tBar = {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uBar (t : ℝ)‖ = β} ∧
        LinearIndependent ℝ (Sum.elim
          (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
            (dualCurve hT K F uBar (tBar i : ℝ))))
          (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
            (EuclideanSpace.single j (1 : ℝ))))) := by rfl

@[simp, grind =]
theorem nondegenerateSourceAssump1_iff (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) :
    NondegenerateSourceAssump1 hT K F β uBar tBar ↔
      ∃ (hT0 : dualCurve hT K F uBar T = 0),
        ‖dualCurveC0 hT K F uBar hT0‖ = β ∧
        Set.range tBar = {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uBar (t : ℝ)‖ = β} ∧
        LinearIndependent ℝ (Sum.elim
          (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
            (dualCurve hT K F uBar (tBar i : ℝ))))
          (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
            (EuclideanSpace.single j (1 : ℝ))))) := by rfl

theorem NondegenerateSourceAssump1.tBar_injective {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {β : ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) :
    Function.Injective tBar := by
  obtain ⟨_, _, _, hli⟩ := h1
  intro i j hij
  have heq : (Sum.elim
      (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
        (dualCurve hT K F uBar (tBar i : ℝ))))
      (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
        (EuclideanSpace.single j (1 : ℝ))))) (Sum.inl i) =
      (Sum.elim
        (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
          (dualCurve hT K F uBar (tBar i : ℝ))))
        (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
          (EuclideanSpace.single j (1 : ℝ))))) (Sum.inl j) := by
    simp only [Sum.elim_inl, hij]
  exact Sum.inl.inj (hli.injective heq)

theorem NondegenerateSourceAssump1.pos_N {hT : 0 < T} {β : ℝ}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) :
    0 < N := by
  obtain ⟨hT0, hnorm, hrange, _⟩ := h1
  obtain ⟨tStar, htStar⟩ := exists_isMaxOn_norm_C0 hT (dualCurveC0 hT K F uBar hT0)
  have ht_mem : tStar ∈ {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uBar (t : ℝ)‖ = β} := by
    change ‖dualCurve hT K F uBar (tStar : ℝ)‖ = β
    rw [← dualCurveC0_apply hT K F uBar hT0 tStar, htStar.1, hnorm]
  rw [← hrange] at ht_mem
  obtain ⟨i, _⟩ := ht_mem
  exact i.pos

theorem NondegenerateSourceAssump1.norm_optJumpDir {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) (i : Fin N) :
    ‖optJumpDir hT K F β uBar tBar i‖ = 1 := by
  obtain ⟨_, _, hrange, _⟩ := h1
  have hmem : tBar i ∈ {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uBar (t : ℝ)‖ = β} := by
    rw [← hrange]; exact Set.mem_range_self i
  rw [optJumpDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), hmem,
    inv_mul_cancel₀ hβ.ne']

theorem NondegenerateSourceAssump1.khatOp_injective {hT : 0 < T} {β : ℝ} (hβ : β ≠ 0)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) :
    Function.Injective (khatOp hT K β uBar F tBar) := by
  obtain ⟨_, _, _, hli⟩ := h1
  rw [injective_iff_map_eq_zero]
  intro ⟨μ, C⟩ hker
  change khatOp hT K β uBar F tBar (μ, C) = 0 at hker
  have hC_sum : VectorIntervalBV.constBV 0 T C =
      ∑ j : Fin d, (C j) • VectorIntervalBV.constBV 0 T (EuclideanSpace.single j (1 : ℝ)) := by
    have hvec : C = ∑ j : Fin d, (C j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      have h_sum : (∑ j : Fin d, (C j • EuclideanSpace.single j (1 : ℝ))).ofLp i =
          ∑ j : Fin d, C.ofLp j * Pi.single (M := fun _ ↦ ℝ) j 1 i := by
        simp
      rw [h_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    conv_lhs => rw [hvec]
    clear hker
    have haux : ∀ s : Finset (Fin d),
        VectorIntervalBV.constBV 0 T (∑ j ∈ s, C j • EuclideanSpace.single j (1 : ℝ)) =
          ∑ j ∈ s, C j • VectorIntervalBV.constBV 0 T (EuclideanSpace.single j (1 : ℝ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, VectorIntervalBV.constBV_add,
          VectorIntervalBV.constBV_smul, ih]
    exact haux Finset.univ
  have hj_sum : ∀ i : Fin N,
      μ i • VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) =
        (μ i * β⁻¹) • VectorIntervalBV.jumpIndicator hT (tBar i).2
          (dualCurve hT K F uBar (tBar i : ℝ)) := fun i ↦ by
    rw [optJumpDir_def, jumpIndicator_smul hT (tBar i).2, smul_smul]
  let g : Fin N ⊕ Fin d → Y := Sum.elim
    (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
      (dualCurve hT K F uBar (tBar i : ℝ))))
    (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
      (EuclideanSpace.single j (1 : ℝ))))
  let w : Fin N ⊕ Fin d → ℝ := Sum.elim (fun i ↦ μ i * β⁻¹) C
  have hsum_zero : ∑ x : Fin N ⊕ Fin d, w x • g x = 0 := by
    rw [Fintype.sum_sum_type]
    have h1_eq : ∑ i : Fin N, w (Sum.inl i) • g (Sum.inl i) =
        obsOp hT K (∑ i : Fin N, μ i • VectorIntervalBV.jumpIndicator hT (tBar i).2
          (optJumpDir hT K F β uBar tBar i)) := by
      simp only [w, g, Sum.elim_inl, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_smul, ← hj_sum i, map_smul]
    have h2_eq : ∑ j : Fin d, w (Sum.inr j) • g (Sum.inr j) =
        obsOp hT K (VectorIntervalBV.constBV 0 T C) := by
      rw [hC_sum, map_sum]
      simp only [w, g, Sum.elim_inr, map_smul]
    rw [h1_eq, h2_eq, add_comm, ← map_add, ← khatOp_apply]
    exact hker
  have hw0 := (Fintype.linearIndependent_iff.mp hli) w hsum_zero
  ext i
  · exact mul_eq_zero.mp (hw0 (Sum.inl i)) |>.resolve_right (inv_ne_zero hβ)
  · exact hw0 (Sum.inr i)

/-- Bounded-inverse coercivity estimate for `khatOp` when `NondegenerateSourceAssump1` holds. -/
theorem NondegenerateSourceAssump1.exists_cK_le_norm_khatOp {hT : 0 < T} {β : ℝ} (hβ : β ≠ 0)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) :
    ∃ cK > 0, ∀ (μ : Fin N → ℝ) (C : EuclideanSpace ℝ (Fin d)),
      ‖C‖ + ∑ i : Fin N, |μ i| ≤ cK * ‖khatOp hT K β uBar F tBar (μ, C)‖ := by
  have hinj : LinearMap.ker (khatOp hT K β uBar F tBar).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (h1.khatOp_injective hβ)
  obtain ⟨c, hc_pos, hc_anti⟩ :=
    (khatOp hT K β uBar F tBar).toLinearMap.exists_antilipschitzWith hinj
  let cK : ℝ := (N + 1 : ℝ) * (c : ℝ)
  refine ⟨cK, mul_pos (by positivity) hc_pos, fun μ C ↦ ?_⟩
  have hbound : ‖((μ, C) : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d))‖ ≤
      (c : ℝ) * ‖khatOp hT K β uBar F tBar (μ, C)‖ :=
    ZeroHomClass.bound_of_antilipschitz (khatOp hT K β uBar F tBar).toLinearMap hc_anti (μ, C)
  have hC_le : ‖C‖ ≤ ‖((μ, C) : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d))‖ := le_max_right _ _
  have hμ_le : ∀ i : Fin N, |μ i| ≤ ‖((μ, C) : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d))‖ :=
    fun i ↦ (norm_le_pi_norm μ i).trans (le_max_left _ _)
  have hsum_le : ∑ i : Fin N, |μ i| ≤
      (N : ℝ) * ‖((μ, C) : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d))‖ := by
    calc ∑ i : Fin N, |μ i|
        ≤ ∑ _i : Fin N, ‖((μ, C) : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d))‖ :=
          Finset.sum_le_sum fun i _ ↦ hμ_le i
      _ = (N : ℝ) * ‖((μ, C) : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d))‖ := by simp
  calc ‖C‖ + ∑ i : Fin N, |μ i|
      ≤ (N + 1 : ℝ) * ‖((μ, C) : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d))‖ := by linarith
    _ ≤ (N + 1 : ℝ) * ((c : ℝ) * ‖khatOp hT K β uBar F tBar (μ, C)‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = cK * ‖khatOp hT K β uBar F tBar (μ, C)‖ := by dsimp only [cK]; ring

end NondegenerateSource1

/-! ### 2. Uniqueness and piecewise-constant Dirac representation (`coroll:uniqueness`) -/

section Uniqueness

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Reconstruct any `u : BVSpace T d` whose distributional derivative is a finite Dirac sum over
`tIdx : Fin m → Ioo 0 T` as `constBV 0 T C + ∑ i, jumpIndicator hT (tIdx i).2 (w i)`. -/
theorem eq_constBV_add_sum_jumpIndicator_of_diracSum (hT : 0 < T) (u : BVSpace T d) {m : ℕ}
    (tIdx : Fin m → Ioo (0 : ℝ) T) (w : Fin m → EuclideanSpace ℝ (Fin d))
    (hderiv : u.derivMeasure = ∑ i : Fin m, VectorMeasure.bvDirac (tIdx i) (w i)) :
    let C := u.meanValue - ∑ i : Fin m, ((T - (tIdx i : ℝ)) / T) • w i
    u = VectorIntervalBV.constBV 0 T C +
      ∑ i : Fin m, VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i) := by
  intro C
  have h_sum_deriv :
      (∑ i : Fin m, VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).derivMeasure =
        ∑ i : Fin m, (VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).derivMeasure := by
    have haux : ∀ s : Finset (Fin m),
        (∑ i ∈ s, VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).derivMeasure =
          ∑ i ∈ s, (VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).derivMeasure := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, VectorIntervalBV.derivMeasure_add, ih]
    exact haux Finset.univ
  have h_sum_mean : (∑ i : Fin m, VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).meanValue =
      ∑ i : Fin m, (VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).meanValue := by
    have haux : ∀ s : Finset (Fin m),
        (∑ i ∈ s, VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).meanValue =
          ∑ i ∈ s, (VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).meanValue := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, VectorIntervalBV.meanValue_add, ih]
    exact haux Finset.univ
  apply (VectorIntervalBV.bvEquivMeasureProd hT).injective
  refine Prod.ext ?_ ?_
  · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
      VectorIntervalBV.derivMeasure_add, VectorIntervalBV.derivMeasure_constBV, zero_add,
      h_sum_deriv, hderiv]
    simp_rw [VectorIntervalBV.derivMeasure_jumpIndicator]
  · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
      VectorIntervalBV.meanValue_add, VectorIntervalBV.meanValue_constBV hT, h_sum_mean]
    have h_mv : (∑ i : Fin m, (VectorIntervalBV.jumpIndicator hT (tIdx i).2 (w i)).meanValue) =
        ∑ i : Fin m, ((T - (tIdx i : ℝ)) / T) • w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [VectorIntervalBV.meanValue_jumpIndicator, sub_zero]
    rw [h_mv]
    dsimp only [C]
    abel

/-- Canonical Dirac and piecewise-constant decomposition of a minimizer `uBar` when
`NondegenerateSourceAssump1` holds. -/
theorem coroll_uniqueness_decomp {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) :
    uBar.derivMeasure =
      ∑ i : Fin N, optJumpWeight uBar tBar i •
        VectorMeasure.bvDirac (tBar i) (optJumpDir hT K F β uBar tBar i) ∧
      (∀ i : Fin N, 0 ≤ optJumpWeight uBar tBar i ∧
        ‖optJumpDir hT K F β uBar tBar i‖ = 1) ∧
      ‖uBar.derivMeasure‖ = ∑ i : Fin N, optJumpWeight uBar tBar i ∧
      uBar = VectorIntervalBV.constBV 0 T (optConstOffset T uBar tBar) +
        ∑ i : Fin N, optJumpWeight uBar tBar i •
          VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) := by
  classical
  have hrange := (nondegenerateSourceAssump1_iff hT K F β uBar tBar).mp h1 |>.choose_spec.2.1
  let S : Finset (Ioo (0 : ℝ) T) := Finset.univ.image tBar
  have hS : {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uBar (t : ℝ)‖ = β} =
      (S : Set (Ioo (0 : ℝ) T)) := by
    rw [← hrange]; simp [S]
  obtain ⟨h_deriv, _, h_norm⟩ :=
    derivMeasure_eq_sum_bvDirac_of_finite_maximizers hT hβ K hF_conv hF_diff huBar hS
  have hinj := h1.tBar_injective
  have h_sum_deriv : uBar.derivMeasure =
      ∑ i : Fin N, optJumpWeight uBar tBar i •
        VectorMeasure.bvDirac (tBar i) (optJumpDir hT K F β uBar tBar i) := by
    rw [h_deriv, Finset.sum_image (f := fun t ↦
      ‖(uBar.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))) {t}‖ •
        VectorMeasure.bvDirac t (β⁻¹ • dualCurve hT K F uBar (t : ℝ)))
      (by intro a _ b _ hab; exact hinj hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [optJumpWeight_def, optJumpDir_def]
  have h_sum_norm : ‖uBar.derivMeasure‖ = ∑ i : Fin N, optJumpWeight uBar tBar i := by
    rw [h_norm, Finset.sum_image (f := fun t ↦
      ‖(uBar.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))) {t}‖)
      (by intro a _ b _ hab; exact hinj hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [optJumpWeight_def]
  have h_each_dir : ∀ i : Fin N,
      (uBar.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))) {tBar i} =
        optJumpWeight uBar tBar i • optJumpDir hT K F β uBar tBar i := by
    intro i
    have h_eq : uBar.derivMeasure = ∑ j : Fin N, VectorMeasure.bvDirac (tBar j)
        (optJumpWeight uBar tBar j • optJumpDir hT K F β uBar tBar j) := by
      rw [h_sum_deriv]
      exact Finset.sum_congr rfl fun j _ ↦ (VectorMeasure.bvDirac_smul _ _ _).symm
    rw [h_eq]
    simp only [Submodule.coe_sum, VectorMeasure.coe_bvDirac, FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · exact VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (mem_singleton _)
    · intro j _ hji
      exact VectorMeasure.dirac_apply_of_notMem fun hmem ↦
        hji (hinj (mem_singleton_iff.mp hmem))
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have h_decomp_u := eq_constBV_add_sum_jumpIndicator_of_diracSum hT uBar tBar
    (fun i ↦ optJumpWeight uBar tBar i • optJumpDir hT K F β uBar tBar i) (by
      rw [h_sum_deriv]
      exact Finset.sum_congr rfl fun j _ ↦ (VectorMeasure.bvDirac_smul _ _ _).symm)
  have hC_eq : uBar.meanValue - ∑ i : Fin N, ((T - (tBar i : ℝ)) / T) •
      (optJumpWeight uBar tBar i • optJumpDir hT K F β uBar tBar i) =
      optConstOffset T uBar tBar := by
    rw [optConstOffset_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_each_dir i]
  have hu_eq : uBar = VectorIntervalBV.constBV 0 T (optConstOffset T uBar tBar) +
      ∑ i : Fin N, optJumpWeight uBar tBar i •
        VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) := by
    conv_lhs => rw [h_decomp_u]
    rw [hC_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact jumpIndicator_smul hT (tBar i).2 _ _
  refine ⟨h_sum_deriv, fun i ↦ ⟨optJumpWeight_nonneg _ _ _, h1.norm_optJumpDir hβ i⟩,
    h_sum_norm, hu_eq⟩

/-- Uniqueness of the global minimizer of `bvObjective hT K F β` under strict convexity of `F` and
`NondegenerateSourceAssump1`. -/
theorem exists_unique_minimizer_of_nondegenerateSource1 {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) :
    ∀ v : BVSpace T d, IsBVMinimizer hT K F β v → v = uBar := by
  intro v hv
  obtain ⟨h_obs_eq, h_p_eq⟩ :=
    obsOp_eq_and_dualCurve_eq_of_isBVMinimizer hT hβ.le K hF_strict hv huBar
  obtain ⟨hT0, hnorm, hrange, hli⟩ := h1
  have hv_hT0 : dualCurve hT K F v T = 0 := (h_p_eq T).trans hT0
  have hv_assump1 : NondegenerateSourceAssump1 hT K F β v tBar := by
    refine ⟨hv_hT0, ?_, ?_, ?_⟩
    · have hc0 : dualCurveC0 hT K F v hv_hT0 = dualCurveC0 hT K F uBar hT0 :=
        DFunLike.ext _ _ fun t ↦ by rw [dualCurveC0_apply, dualCurveC0_apply, h_p_eq (t : ℝ)]
      rw [hc0, hnorm]
    · ext t; simpa only [Set.mem_ofPred_eq, h_p_eq (t : ℝ)] using Set.ext_iff.mp hrange t
    · have h_eq_elim : Sum.elim
          (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
            (dualCurve hT K F v (tBar i : ℝ))))
          (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
            (EuclideanSpace.single j (1 : ℝ)))) =
          Sum.elim
            (fun i : Fin N ↦ obsOp hT K (VectorIntervalBV.jumpIndicator hT (tBar i).2
              (dualCurve hT K F uBar (tBar i : ℝ))))
            (fun j : Fin d ↦ obsOp hT K (VectorIntervalBV.constBV 0 T
              (EuclideanSpace.single j (1 : ℝ)))) := by
        ext (i | j) <;> simp [h_p_eq]
      rw [h_eq_elim]
      exact hli
  have hu_assump1 : NondegenerateSourceAssump1 hT K F β uBar tBar := ⟨hT0, hnorm, hrange, hli⟩
  obtain ⟨_, _, _, hu_eq⟩ :=
    coroll_uniqueness_decomp hβ hF_strict.convexOn hF_diff huBar hu_assump1
  obtain ⟨_, _, _, hv_eq⟩ :=
    coroll_uniqueness_decomp hβ hF_strict.convexOn hF_diff hv hv_assump1
  have h_dir_eq : ∀ i : Fin N, optJumpDir hT K F β v tBar i = optJumpDir hT K F β uBar tBar i :=
    fun i ↦ by rw [optJumpDir_def, optJumpDir_def, h_p_eq (tBar i : ℝ)]
  have hv_eq' : v = VectorIntervalBV.constBV 0 T (optConstOffset T v tBar) +
      ∑ i : Fin N, optJumpWeight v tBar i •
        VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) := by
    conv_lhs => rw [hv_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_dir_eq i]
  have h_diff_u : VectorIntervalBV.constBV 0 T
        (optConstOffset T v tBar - optConstOffset T uBar tBar) +
      ∑ i : Fin N, (optJumpWeight v tBar i - optJumpWeight uBar tBar i) •
        VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) =
      v - uBar := by
    rw [VectorIntervalBV.constBV_sub]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [congrArg₂ (· - ·) hv_eq' hu_eq]
    abel
  have hkhat_eq : khatOp hT K β uBar F tBar
      (optJumpWeight v tBar - optJumpWeight uBar tBar,
        optConstOffset T v tBar - optConstOffset T uBar tBar) = 0 := by
    rw [khatOp_apply]
    change obsOp hT K (VectorIntervalBV.constBV 0 T
          (optConstOffset T v tBar - optConstOffset T uBar tBar) +
        ∑ i : Fin N, (optJumpWeight v tBar i - optJumpWeight uBar tBar i) •
          VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i)) = 0
    rw [h_diff_u, map_sub, h_obs_eq, sub_self]
  have hkhat_0 : khatOp hT K β uBar F tBar (0, 0) = 0 := map_zero _
  have hpair := hu_assump1.khatOp_injective hβ.ne' (hkhat_eq.trans hkhat_0.symm)
  have hμ : optJumpWeight v tBar = optJumpWeight uBar tBar :=
    sub_eq_zero.mp (Prod.ext_iff.mp hpair).1
  have hC : optConstOffset T v tBar = optConstOffset T uBar tBar :=
    sub_eq_zero.mp (Prod.ext_iff.mp hpair).2
  calc v = VectorIntervalBV.constBV 0 T (optConstOffset T v tBar) +
        ∑ i : Fin N, optJumpWeight v tBar i •
          VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) := hv_eq'
    _ = VectorIntervalBV.constBV 0 T (optConstOffset T uBar tBar) +
        ∑ i : Fin N, optJumpWeight uBar tBar i •
          VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i) := by
        rw [hμ, hC]
    _ = uBar := hu_eq.symm

end Uniqueness

/-! ### 3. Isolation of maximizers (`eq:isolofvals`) and second nondegeneracy assumption -/

section IsolationAndAssump2

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Isolation predicate: open balls `(tBar i - R, tBar i + R)` lie inside `(0, T)`, are pairwise
disjoint, and `‖pBar t‖ ≤ β - σ` holds outside their union on `[0, T]`. -/
def IsIsolatedMaximizers (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (σ R : ℝ) : Prop :=
  0 < σ ∧ 0 < R ∧
    (∀ i : Fin N, Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) ⊆ Ioo 0 T) ∧
    Pairwise (fun i j : Fin N ↦
      Disjoint (Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R))
        (Ioo ((tBar j : ℝ) - R) ((tBar j : ℝ) + R))) ∧
    ∀ t ∈ Icc 0 T, (∀ i : Fin N, t ∉ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)) →
      ‖dualCurve hT K F uBar t‖ ≤ β - σ

theorem isIsolatedMaximizers_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (σ R : ℝ) :
    IsIsolatedMaximizers hT K F β uBar tBar σ R =
      (0 < σ ∧ 0 < R ∧
        (∀ i : Fin N, Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) ⊆ Ioo 0 T) ∧
        Pairwise (fun i j : Fin N ↦
          Disjoint (Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R))
            (Ioo ((tBar j : ℝ) - R) ((tBar j : ℝ) + R))) ∧
        ∀ t ∈ Icc 0 T, (∀ i : Fin N, t ∉ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)) →
          ‖dualCurve hT K F uBar t‖ ≤ β - σ) := by rfl

@[simp, grind =]
theorem isIsolatedMaximizers_iff (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (σ R : ℝ) :
    IsIsolatedMaximizers hT K F β uBar tBar σ R ↔
      0 < σ ∧ 0 < R ∧
        (∀ i : Fin N, Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) ⊆ Ioo 0 T) ∧
        Pairwise (fun i j : Fin N ↦
          Disjoint (Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R))
            (Ioo ((tBar j : ℝ) - R) ((tBar j : ℝ) + R))) ∧
        ∀ t ∈ Icc 0 T, (∀ i : Fin N, t ∉ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)) →
          ‖dualCurve hT K F uBar t‖ ≤ β - σ := by rfl

private lemma exists_sigma_isIsolatedMaximizers {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) {R : ℝ} (hR_pos : 0 < R)
    (hR_sub : ∀ i : Fin N, Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) ⊆ Ioo 0 T)
    (hR_disj : Pairwise fun i j : Fin N ↦
      Disjoint (Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R))
        (Ioo ((tBar j : ℝ) - R) ((tBar j : ℝ) + R))) :
    ∃ σ : ℝ, IsIsolatedMaximizers hT K F β uBar tBar σ R := by
  obtain ⟨hT0, hnorm, hrange, _⟩ := h1
  let K_out : Set ℝ := Icc 0 T \ ⋃ i : Fin N, Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)
  have hK_closed : IsClosed K_out :=
    isClosed_Icc.sdiff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  have hK_comp : IsCompact K_out := isCompact_Icc.of_isClosed_subset hK_closed Set.sdiff_subset
  have hK_ne : K_out.Nonempty := by
    refine ⟨0, ⟨left_mem_Icc.mpr hT.le, ?_⟩⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i h0
    exact (hR_sub i h0).1.false
  have hcont : ContinuousOn (fun t ↦ ‖dualCurve hT K F uBar t‖) K_out :=
    ((continuousOn_dualCurve hT K F uBar).mono Set.sdiff_subset).norm
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  have ht₀_lt : ‖dualCurve hT K F uBar t₀‖ < β := by
    rcases eq_or_lt_of_le ht₀_mem.1.1 with rfl | ht0_pos
    · rw [dualCurve_zero, norm_zero]; exact hβ
    rcases eq_or_lt_of_le ht₀_mem.1.2 with rfl | ht0_ltT
    · rw [hT0, norm_zero]; exact hβ
    have ht₀_Ioo : t₀ ∈ Ioo 0 T := ⟨ht0_pos, ht0_ltT⟩
    have hnot_eq : ‖dualCurve hT K F uBar t₀‖ ≠ β := by
      intro heq
      have hmem : (⟨t₀, ht₀_Ioo⟩ : Ioo (0 : ℝ) T) ∈ Set.range tBar := by
        rw [hrange]; exact heq
      obtain ⟨i, hi⟩ := hmem
      have hi_in : t₀ ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) := by
        have hcoe : (tBar i : ℝ) = t₀ := congrArg Subtype.val hi
        rw [hcoe]
        exact ⟨by linarith, by linarith⟩
      exact ht₀_mem.2 (Set.mem_iUnion.mpr ⟨i, hi_in⟩)
    have h_le_beta : ‖dualCurve hT K F uBar t₀‖ ≤ β := by
      have h1' := (dualCurveC0 hT K F uBar hT0).norm_coe_le_norm ⟨t₀, ht₀_Ioo⟩
      rw [dualCurveC0_apply, hnorm] at h1'
      exact h1'
    exact lt_of_le_of_ne h_le_beta hnot_eq
  refine ⟨β - ‖dualCurve hT K F uBar t₀‖, sub_pos.mpr ht₀_lt, hR_pos, hR_sub, hR_disj,
    fun t ht hnot ↦ ?_⟩
  have ht_K : t ∈ K_out := ⟨ht, by simpa [Set.mem_iUnion] using hnot⟩
  have hle : ‖dualCurve hT K F uBar t‖ ≤ ‖dualCurve hT K F uBar t₀‖ := ht₀_max ht_K
  linarith

/-- Existence of isolation parameters `σ > 0` and `R > 0` under `NondegenerateSourceAssump1`. -/
theorem exists_isIsolatedMaximizers {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar) :
    ∃ σ R : ℝ, IsIsolatedMaximizers hT K F β uBar tBar σ R := by
  classical
  have hN_pos := h1.pos_N
  have hinj := h1.tBar_injective
  let edgeGap : Fin N → ℝ := fun i ↦ min (tBar i : ℝ) (T - (tBar i : ℝ))
  have h_edge_pos : ∀ i : Fin N, 0 < edgeGap i := fun i ↦
    lt_min (tBar i).2.1 (sub_pos.mpr (tBar i).2.2)
  let R_edge : ℝ := Finset.inf' Finset.univ ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ edgeGap
  have hR_edge_pos : 0 < R_edge := (Finset.lt_inf'_iff _).mpr fun i _ ↦ h_edge_pos i
  let offPairs := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)
  let R_pair : ℝ := if h : offPairs.Nonempty then
    (offPairs.inf' h fun p ↦ |(tBar p.1 : ℝ) - (tBar p.2 : ℝ)|) / 2 else R_edge
  have hR_pair_pos : 0 < R_pair := by
    by_cases hne : offPairs.Nonempty
    · simp only [R_pair, hne, ↓reduceDIte]
      refine half_pos ((Finset.lt_inf'_iff _).mpr fun p hp ↦ ?_)
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact abs_pos.mpr (sub_ne_zero.mpr (fun h_eq ↦ hp_ne (hinj (Subtype.ext h_eq))))
    · simp only [R_pair, hne, ↓reduceDIte]; exact hR_edge_pos
  let R : ℝ := min (R_edge / 2) (R_pair / 2)
  have hR_pos : 0 < R := lt_min (half_pos hR_edge_pos) (half_pos hR_pair_pos)
  have hR_sub : ∀ i : Fin N, Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) ⊆ Ioo 0 T := fun i t ht ↦ by
    have hle : R ≤ edgeGap i / 2 := (min_le_left _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) zero_le_two)
    have h1' : R ≤ (tBar i : ℝ) / 2 := hle.trans (div_le_div_of_nonneg_right (min_le_left _ _)
      zero_le_two)
    have h2' : R ≤ (T - (tBar i : ℝ)) / 2 := hle.trans (div_le_div_of_nonneg_right
      (min_le_right _ _) zero_le_two)
    exact ⟨by linarith [ht.1, (tBar i).2.1], by linarith [ht.2, (tBar i).2.2]⟩
  have hR_disj : Pairwise fun i j : Fin N ↦
      Disjoint (Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R))
        (Ioo ((tBar j : ℝ) - R) ((tBar j : ℝ) + R)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    have hij_mem : (i, j) ∈ offPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hne : offPairs.Nonempty := ⟨(i, j), hij_mem⟩
    have h_inf := Finset.inf'_le (fun p : Fin N × Fin N ↦ |(tBar p.1 : ℝ) - (tBar p.2 : ℝ)|)
      hij_mem
    have h_rp : R_pair ≤ |(tBar i : ℝ) - (tBar j : ℝ)| / 2 := by
      simp only [R_pair, hne, ↓reduceDIte]
      exact div_le_div_of_nonneg_right h_inf zero_le_two
    have h2R : 2 * R ≤ |(tBar i : ℝ) - (tBar j : ℝ)| := by
      have : R ≤ R_pair / 2 := min_le_right _ _
      linarith
    have h_dist : |(tBar i : ℝ) - (tBar j : ℝ)| < 2 * R := by
      have h1_abs : |t - (tBar i : ℝ)| < R := abs_lt.mpr ⟨by linarith [hti.1], by linarith [hti.2]⟩
      have h2_abs : |t - (tBar j : ℝ)| < R := abs_lt.mpr ⟨by linarith [htj.1], by linarith [htj.2]⟩
      calc |(tBar i : ℝ) - (tBar j : ℝ)|
          = |((tBar i : ℝ) - t) + (t - (tBar j : ℝ))| := by ring_nf
        _ ≤ |(tBar i : ℝ) - t| + |t - (tBar j : ℝ)| := abs_add_le _ _
        _ = |t - (tBar i : ℝ)| + |t - (tBar j : ℝ)| := by rw [abs_sub_comm]
        _ < R + R := add_lt_add h1_abs h2_abs
        _ = 2 * R := by ring
    linarith
  obtain ⟨σ, hσ⟩ := exists_sigma_isIsolatedMaximizers hβ h1 hR_pos hR_sub hR_disj
  exact ⟨σ, R, hσ⟩

/-- Predicate stating that `K_adj_inf : Y →L[ℝ] L^∞((0, T); ℝ^d)` realizes the Hilbert-space
adjoint `K.adjoint` almost everywhere on `(0, T)`. -/
def HasAdjointLInfty (T : ℝ)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (K_adj_inf : Y →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))) : Prop :=
  ∀ y : Y,
    (K_adj_inf y : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo 0 T)]
      (K.adjoint y : ℝ → EuclideanSpace ℝ (Fin d))

theorem hasAdjointLInfty_def (T : ℝ)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))) :
    HasAdjointLInfty T K K_adj_inf =
      ∀ y : Y,
        (K_adj_inf y : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo 0 T)]
          (K.adjoint y : ℝ → EuclideanSpace ℝ (Fin d)) := by rfl

@[simp, grind =]
theorem hasAdjointLInfty_iff (T : ℝ)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))) :
    HasAdjointLInfty T K K_adj_inf ↔
      ∀ y : Y,
        (K_adj_inf y : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo 0 T)]
          (K.adjoint y : ℝ → EuclideanSpace ℝ (Fin d)) := by rfl

/-- Second nondegeneracy source condition: strict complementarity `0 < optJumpWeight uBar tBar i`,
local quadratic growth of `β - ‖pBar t‖` on each `(tBar i - R, tBar i + R)`, and
`K^* ∈ L(Y; L^∞((0, T); ℝ^d))`. -/
def NondegenerateSourceAssump2 (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R θ₀ : ℝ)
    (K_adj_inf : Y →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))) : Prop :=
  0 < θ₀ ∧
    (∀ i : Fin N, 0 < optJumpWeight uBar tBar i) ∧
    (∀ i : Fin N, ∀ t ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R),
      θ₀ * |t - (tBar i : ℝ)| ^ 2 ≤ β - ‖dualCurve hT K F uBar t‖) ∧
    HasAdjointLInfty T K K_adj_inf

theorem nondegenerateSourceAssump2_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R θ₀ : ℝ)
    (K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))) :
    NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf =
      (0 < θ₀ ∧
        (∀ i : Fin N, 0 < optJumpWeight uBar tBar i) ∧
        (∀ i : Fin N, ∀ t ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R),
          θ₀ * |t - (tBar i : ℝ)| ^ 2 ≤ β - ‖dualCurve hT K F uBar t‖) ∧
        HasAdjointLInfty T K K_adj_inf) := by rfl

@[simp, grind =]
theorem nondegenerateSourceAssump2_iff (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uBar : BVSpace T d)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R θ₀ : ℝ)
    (K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))) :
    NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf ↔
      0 < θ₀ ∧
        (∀ i : Fin N, 0 < optJumpWeight uBar tBar i) ∧
        (∀ i : Fin N, ∀ t ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R),
          θ₀ * |t - (tBar i : ℝ)| ^ 2 ≤ β - ‖dualCurve hT K F uBar t‖) ∧
        HasAdjointLInfty T K K_adj_inf := by rfl

private lemma local_quadGrowth_at_atom {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (hp_c2 : ContDiffOn ℝ 2 (dualCurve hT K F uBar) (Ioo 0 T))
    (hP_le : ∀ t ∈ Ioo 0 T, ‖dualCurve hT K F uBar t‖ ≤ β)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hR₀_sub : ∀ i : Fin N, Ioo ((tBar i : ℝ) - R₀) ((tBar i : ℝ) + R₀) ⊆ Ioo 0 T)
    (i : Fin N) (hP_eq : ‖dualCurve hT K F uBar (tBar i : ℝ)‖ = β)
    (h_sec : deriv (deriv (fun t ↦ ‖dualCurve hT K F uBar t‖)) (tBar i : ℝ) ≠ 0) :
    ∃ r_i > 0, r_i ≤ R₀ ∧
      deriv (deriv (fun t ↦ ‖dualCurve hT K F uBar t‖)) (tBar i : ℝ) < 0 ∧
      ∀ t ∈ Ioo ((tBar i : ℝ) - r_i) ((tBar i : ℝ) + r_i),
        (|deriv (deriv (fun t ↦ ‖dualCurve hT K F uBar t‖)) (tBar i : ℝ)| / 4) *
          |t - (tBar i : ℝ)| ^ 2 ≤ β - ‖dualCurve hT K F uBar t‖ := by
  let PBar : ℝ → ℝ := fun t ↦ ‖dualCurve hT K F uBar t‖
  have hPBar_eq : PBar (tBar i : ℝ) = β := hP_eq
  have hp_contAt : ContinuousAt (dualCurve hT K F uBar) (tBar i : ℝ) :=
    ((continuousOn_dualCurve hT K F uBar).mono Ioo_subset_Icc_self).continuousAt
      (isOpen_Ioo.mem_nhds (tBar i).2)
  have h_nz_nhds : ∀ᶠ t in 𝓝 (tBar i : ℝ), dualCurve hT K F uBar t ≠ 0 := by
    have h_pos_nhds : ∀ᶠ t in 𝓝 (tBar i : ℝ), 0 < PBar t :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) (tBar i : ℝ)).eventually_lt
        hp_contAt.norm (by change (0 : ℝ) < PBar (tBar i : ℝ); rw [hPBar_eq]; exact hβ)
    exact h_pos_nhds.mono fun t ht ↦ norm_ne_zero_iff.mp ht.ne'
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.eventually_nhds_iff.mp h_nz_nhds
  let ρ : ℝ := min R₀ (ρ₁ / 2)
  have hρ_pos : 0 < ρ := lt_min hR₀_pos (half_pos hρ₁_pos)
  let a : ℝ := (tBar i : ℝ) - ρ / 2
  let b : ℝ := (tBar i : ℝ) + ρ / 2
  have ha_le : a ≤ (tBar i : ℝ) := by dsimp [a]; linarith
  have hb_ge : (tBar i : ℝ) ≤ b := by dsimp [b]; linarith
  have hIcc_sub : Icc a b ⊆ Ioo ((tBar i : ℝ) - R₀) ((tBar i : ℝ) + R₀) := fun z hz ↦ by
    have hle : ρ / 2 ≤ R₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    exact ⟨by dsimp [a] at hz; linarith [hz.1], by dsimp [b] at hz; linarith [hz.2]⟩
  have hP_c2 : ∀ z ∈ Icc a b, ContDiffAt ℝ 2 PBar z := fun z hz ↦ by
    have hz_Ioo : z ∈ Ioo 0 T := hR₀_sub i (hIcc_sub hz)
    have hz_dist : dist z (tBar i : ℝ) < ρ₁ := by
      rw [Real.dist_eq, abs_lt]
      have hle : ρ / 2 ≤ ρ₁ / 4 := by
        have : ρ ≤ ρ₁ / 2 := min_le_right _ _
        linarith
      dsimp [a, b] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (hp_c2.contDiffAt (isOpen_Ioo.mem_nhds hz_Ioo)).norm ℝ (hρ₁ hz_dist)
  have h_lmax : IsLocalMax PBar (tBar i : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (tBar i).2] with t ht
    exact (hP_le t ht).trans_eq hPBar_eq.symm
  have hd1 : deriv PBar (tBar i : ℝ) = 0 := IsLocalMax.deriv_eq_zero h_lmax
  have hε_pos : 0 < |deriv (deriv PBar) (tBar i : ℝ)| / 4 := by
    have := abs_pos.mpr h_sec; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le hP_c2 hε_pos
  let r_i : ℝ := min (ρ / 2) δ
  have hr_pos : 0 < r_i := lt_min (half_pos hρ_pos) hδ_pos
  have hr_le_R₀ : r_i ≤ R₀ := by
    have h1' : r_i ≤ ρ / 2 := min_le_left _ _
    have h2' : ρ / 2 ≤ R₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith
  have h_taylor_bd : ∀ t ∈ Ioo ((tBar i : ℝ) - r_i) ((tBar i : ℝ) + r_i),
      |PBar t - (β + (1 / 2) * deriv (deriv PBar) (tBar i : ℝ) * (t - (tBar i : ℝ)) ^ 2)| ≤
        (|deriv (deriv PBar) (tBar i : ℝ)| / 4) * (t - (tBar i : ℝ)) ^ 2 := by
    intro t ht
    have h_lt_r : |t - (tBar i : ℝ)| < r_i := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h_t_mem : t ∈ Icc a b := by
      have h_abs : |t - (tBar i : ℝ)| ≤ ρ / 2 := h_lt_r.le.trans (min_le_left _ _)
      exact ⟨by dsimp only [a]; linarith [(abs_le.mp h_abs).1],
        by dsimp only [b]; linarith [(abs_le.mp h_abs).2]⟩
    have h_bound := hδ (tBar i : ℝ) ⟨ha_le, hb_ge⟩ t h_t_mem
      (h_lt_r.trans_le (min_le_right _ _))
    rw [TauCeti.taylorWithinEval_univ_two, hPBar_eq, hd1, zero_mul, add_zero] at h_bound
    exact h_bound
  have h_neg : deriv (deriv PBar) (tBar i : ℝ) < 0 := by
    by_contra h_ge
    push Not at h_ge
    have h_gt : 0 < deriv (deriv PBar) (tBar i : ℝ) := lt_of_le_of_ne h_ge (Ne.symm h_sec)
    let t₀ : ℝ := (tBar i : ℝ) + r_i / 2
    have ht₀_mem : t₀ ∈ Ioo ((tBar i : ℝ) - r_i) ((tBar i : ℝ) + r_i) :=
      ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have ht₀_Ioo : t₀ ∈ Ioo 0 T := hR₀_sub i ⟨by linarith [ht₀_mem.1], by linarith [ht₀_mem.2]⟩
    have h_bd := h_taylor_bd t₀ ht₀_mem
    rw [abs_of_pos h_gt] at h_bd
    have h_sq_pos : 0 < (t₀ - (tBar i : ℝ)) ^ 2 := by dsimp [t₀]; ring_nf; positivity
    have h_gt_beta : β < PBar t₀ := by nlinarith [(abs_le.mp h_bd).1, mul_pos h_gt h_sq_pos]
    linarith [hP_le t₀ ht₀_Ioo]
  refine ⟨r_i, hr_pos, hr_le_R₀, h_neg, fun t ht ↦ ?_⟩
  have h_bd := h_taylor_bd t ht
  have h_upp := (abs_le.mp h_bd).2
  rw [abs_of_neg h_neg] at h_upp ⊢
  rw [sq_abs]
  linarith

/-- Sufficient second-order smoothness criterion for local quadratic growth of the dual norm:
if `\bar{p}` is `C^2` on `(0, T)` and `\bar{P}(t) = \lVert \bar{p}(t) \rVert` satisfies
`\bar{P}''(\bar{t}_i) ≠ 0` for all `i : Fin N`, then after possibly shrinking `R > 0`,
`\bar{P}''(\bar{t}_i) < 0` and
`\bigl(|\bar{P}''(\bar{t}_i)| / 4\bigr) |t - \bar{t}_i|^2 ≤ \beta - \lVert \bar{p}(t) \rVert`
on each `(\bar{t}_i - R, \bar{t}_i + R)`. -/
theorem exists_quadGrowth_of_contDiff_two {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hp_c2 : ContDiffOn ℝ 2 (dualCurve hT K F uBar) (Ioo 0 T))
    (h_sec : ∀ i : Fin N,
      deriv (deriv (fun t ↦ ‖dualCurve hT K F uBar t‖)) (tBar i : ℝ) ≠ 0) :
    ∃ σ R θ₀ : ℝ, IsIsolatedMaximizers hT K F β uBar tBar σ R ∧
      0 < θ₀ ∧
      (∀ i : Fin N, deriv (deriv (fun t ↦ ‖dualCurve hT K F uBar t‖)) (tBar i : ℝ) < 0) ∧
      ∀ i : Fin N, ∀ t ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R),
        (|deriv (deriv (fun t ↦ ‖dualCurve hT K F uBar t‖)) (tBar i : ℝ)| / 4) *
            |t - (tBar i : ℝ)| ^ 2 ≤ β - ‖dualCurve hT K F uBar t‖ ∧
          θ₀ * |t - (tBar i : ℝ)| ^ 2 ≤ β - ‖dualCurve hT K F uBar t‖ := by
  classical
  let PBar : ℝ → ℝ := fun t ↦ ‖dualCurve hT K F uBar t‖
  have hN_pos : 0 < N := h1.pos_N
  obtain ⟨hT0, hnorm, hrange, _⟩ := (nondegenerateSourceAssump1_iff hT K F β uBar tBar).mp h1
  obtain ⟨σ₀, R₀, hIsol₀⟩ := exists_isIsolatedMaximizers hβ h1
  obtain ⟨_, hR₀_pos, hR₀_sub, hR₀_disj, _⟩ :=
    (isIsolatedMaximizers_iff hT K F β uBar tBar σ₀ R₀).mp hIsol₀
  have hP_le : ∀ t ∈ Ioo 0 T, PBar t ≤ β := fun t ht ↦ by
    have hbd := (dualCurveC0 hT K F uBar hT0).norm_coe_le_norm ⟨t, ht⟩
    rw [dualCurveC0_apply, hnorm] at hbd
    exact hbd
  have hP_eq : ∀ i : Fin N, PBar (tBar i : ℝ) = β := fun i ↦ by
    have hmem : tBar i ∈ {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uBar (t : ℝ)‖ = β} := by
      rw [← hrange]; exact Set.mem_range_self i
    exact hmem
  have h_local : ∀ i : Fin N, ∃ r_i > 0, r_i ≤ R₀ ∧
      deriv (deriv PBar) (tBar i : ℝ) < 0 ∧
      ∀ t ∈ Ioo ((tBar i : ℝ) - r_i) ((tBar i : ℝ) + r_i),
        (|deriv (deriv PBar) (tBar i : ℝ)| / 4) * |t - (tBar i : ℝ)| ^ 2 ≤ β - PBar t :=
    fun i ↦ local_quadGrowth_at_atom hβ hp_c2 hP_le hR₀_pos hR₀_sub i (hP_eq i) (h_sec i)
  choose r hr_pos hr_le h_sec_neg hr_quad using h_local
  let R : ℝ := Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ r
  have hR_pos : 0 < R := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_pos i
  have hR_le : ∀ i : Fin N, R ≤ r i := fun i ↦ Finset.inf'_le r (Finset.mem_univ i)
  have hR_le_R₀ : ∀ i : Fin N, R ≤ R₀ := fun i ↦ (hR_le i).trans (hr_le i)
  have hR_sub : ∀ i : Fin N, Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) ⊆ Ioo 0 T := fun i t ht ↦
    hR₀_sub i ⟨by linarith [ht.1, hR_le_R₀ i], by linarith [ht.2, hR_le_R₀ i]⟩
  have hR_disj : Pairwise fun i j : Fin N ↦
      Disjoint (Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R))
        (Ioo ((tBar j : ℝ) - R) ((tBar j : ℝ) + R)) := fun i j hij ↦ by
    refine (hR₀_disj hij).mono (Ioo_subset_Ioo ?_ ?_) (Ioo_subset_Ioo ?_ ?_) <;>
      linarith [hR_le_R₀ i, hR_le_R₀ j]
  obtain ⟨σ, hσ⟩ := exists_sigma_isIsolatedMaximizers hβ h1 hR_pos hR_sub hR_disj
  let θ₀ : ℝ := (Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    fun i ↦ |deriv (deriv PBar) (tBar i : ℝ)|) / 4
  have hθ₀_pos : 0 < θ₀ := by
    refine div_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (h_sec i)) (by norm_num)
  refine ⟨σ, R, θ₀, hσ, hθ₀_pos, h_sec_neg, fun i t ht ↦ ?_⟩
  have ht_r : t ∈ Ioo ((tBar i : ℝ) - r i) ((tBar i : ℝ) + r i) :=
    ⟨by linarith [ht.1, hR_le i], by linarith [ht.2, hR_le i]⟩
  have h_quad_i := hr_quad i t ht_r
  have h_inf : θ₀ ≤ |deriv (deriv PBar) (tBar i : ℝ)| / 4 := by
    dsimp only [θ₀]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (by norm_num)
  refine ⟨h_quad_i, ?_⟩
  exact (mul_le_mul_of_nonneg_right h_inf (sq_nonneg _)).trans h_quad_i

/-- Verification of `NondegenerateSourceAssump2` under second-order smoothness:
when `\bar{p} \in C^2((0, T); \mathbb{R}^d)` with `\bar{P}''(\bar{t}_i) ≠ 0`, strict
complementarity and `K^* \in \mathcal{L}(Y; L^\infty)` yield both `IsIsolatedMaximizers` and
`NondegenerateSourceAssump2`. -/
theorem nondegenerateSourceAssump2_of_contDiff_two {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hμ : ∀ i : Fin N, 0 < optJumpWeight uBar tBar i)
    (hK_inf : HasAdjointLInfty T K K_adj_inf)
    (hp_c2 : ContDiffOn ℝ 2 (dualCurve hT K F uBar) (Ioo 0 T))
    (h_sec : ∀ i : Fin N,
      deriv (deriv (fun t ↦ ‖dualCurve hT K F uBar t‖)) (tBar i : ℝ) ≠ 0) :
    ∃ σ R θ₀ : ℝ, IsIsolatedMaximizers hT K F β uBar tBar σ R ∧
      NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf := by
  obtain ⟨σ, R, θ₀, hIsol, hθ₀, _, hquad⟩ := exists_quadGrowth_of_contDiff_two hβ h1 hp_c2 h_sec
  exact ⟨σ, R, θ₀, hIsol,
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mpr
      ⟨hθ₀, hμ, fun i t ht ↦ (hquad i t ht).2, hK_inf⟩⟩

end IsolationAndAssump2

end Papers.arxiv_2106_00633

end
