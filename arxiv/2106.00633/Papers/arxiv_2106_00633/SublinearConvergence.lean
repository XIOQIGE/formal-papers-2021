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

public import PaperLib.Optimization.FirstOrder.DescentRecurrence
public import Papers.arxiv_2106_00633.Algorithm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Sublinear Convergence and State/Dual Stability of PDAJ

Formalizes Section 5.1 of Trautmann–Walter:

- Assumptions **A1** (Lipschitz continuous gradient $\nabla F$) and **A2** (local strong convexity
  around the optimal observation $\bar{y}$) in `Papers.arxiv_2106_00633.HasLipschitzGrad` and
  `Papers.arxiv_2106_00633.IsLocallyStronglyConvexAt`.
- Primal and auxiliary optimality residuals `Papers.arxiv_2106_00633.primalResidual` and
  `Papers.arxiv_2106_00633.auxResidual`, together with nonnegativity and ordering
  `primalResidual_le_auxResidual`.
- Sublevel-set bound `sublevelNormBound`, descent lemma `auxResidual_sub_le_min`
  (Lemma 8), step-$k$ primal-dual gap bounds `auxResidual_le_mul_sub_of_sublevel`,
  `auxResidual_le_sublevelNormBound_mul_sub`, and `auxResidual_le_mul_norm_dualCurve_sub`
  (eq. (5.3)), global $O(1/k)$ convergence `auxResidual_le_sublinear`,
  strict subsequential convergence and universal cluster-point optimality
  `exists_strict_cluster_of_isPDAJSequence`, `isBVMinimizer_and_strict_of_weakStar_subseq`, and
  `isBVMinimizer_of_strict_subseq`, whole-sequence observation and dual convergence
  `tendsto_obsOp_and_dualCurveC0`, and whole-sequence strict convergence when the minimizer is
  unique `tendstoStrictBV_of_unique` (Theorem 9).
- $O(r_j(u_k)^{1/2})$ convergence rate for observations and dual curves under **A1–A2** in
  `Papers.arxiv_2106_00633.obsOp_and_dualCurveC0_le_sqrt_primalResidual`
  (Proposition 10).

## Main declarations

- `Papers.arxiv_2106_00633.HasLipschitzGrad`,
  `Papers.arxiv_2106_00633.IsLocallyStronglyConvexAt`.
- `Papers.arxiv_2106_00633.primalResidual`, `Papers.arxiv_2106_00633.auxResidual`,
  `Papers.arxiv_2106_00633.primalResidual_nonneg`,
  `Papers.arxiv_2106_00633.auxResidual_nonneg`,
  `Papers.arxiv_2106_00633.primalResidual_le_auxResidual`,
  `Papers.arxiv_2106_00633.auxResidual_antitone`.
- `Papers.arxiv_2106_00633.sublevelNormBound`,
  `Papers.arxiv_2106_00633.auxResidual_sub_le_min`,
  `Papers.arxiv_2106_00633.auxResidual_le_mul_sub_of_sublevel`,
  `Papers.arxiv_2106_00633.auxResidual_le_sublevelNormBound_mul_sub`,
  `Papers.arxiv_2106_00633.auxResidual_le_mul_norm_dualCurve_sub`,
  `Papers.arxiv_2106_00633.auxResidual_le_sublinear`,
  `Papers.arxiv_2106_00633.exists_strict_cluster_of_isPDAJSequence`,
  `Papers.arxiv_2106_00633.isBVMinimizer_and_strict_of_weakStar_subseq`,
  `Papers.arxiv_2106_00633.isBVMinimizer_of_strict_subseq`,
  `Papers.arxiv_2106_00633.tendsto_obsOp_and_dualCurveC0`,
  `Papers.arxiv_2106_00633.tendstoStrictBV_of_unique`.
- `Papers.arxiv_2106_00633.obsOp_and_dualCurveC0_le_sqrt_primalResidual`.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.1):

- Assumption 2 — `HasLipschitzGrad`, `IsLocallyStronglyConvexAt`.
- Lemma 8 — `auxResidual_sub_le_min`.
- Eq. (5.3), eq. (5.4), Theorem 9 —
  `auxResidual_le_mul_sub_of_sublevel`, `auxResidual_le_sublevelNormBound_mul_sub`,
  `auxResidual_le_mul_norm_dualCurve_sub`, `auxResidual_le_sublinear`,
  `exists_strict_cluster_of_isPDAJSequence`, `isBVMinimizer_and_strict_of_weakStar_subseq`,
  `isBVMinimizer_of_strict_subseq`, `tendsto_obsOp_and_dualCurveC0`, `tendstoStrictBV_of_unique`.
- Proposition 10 — `obsOp_and_dualCurveC0_le_sqrt_primalResidual`.

Notation note: lines 648 and 660 of `SuperfastBV.tex` print `M_0` for `M_k` and omit `M_k`
in the proof of Lemma 8, and line 858 skips the zero mean-value pairing term when
rewriting `(\nabla F(K\bar{u}), y_k - \bar{y})_Y`; the formalized proofs handle both cleanly.
See `Papers/arxiv_2106_00633/README.md` (Formalization Notes #1–#2) for the adjustments to
eq. (5.3) and eq. (5.4) in Theorem 9 and the counterexamples in `ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Regularity assumptions on `F` and residual functionals -/

section AssumptionsAndResiduals

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Primal objective residual $r_j(u) = j(u) - \min_v j(v)$. -/
def primalResidual (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (u : BVSpace T d) : ℝ :=
  bvObjective hT K F β u - bvMinVal hT K F β

theorem primalResidual_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (u : BVSpace T d) :
    primalResidual hT K F β u = bvObjective hT K F β u - bvMinVal hT K F β := by rfl

/-- Auxiliary active-set residual $\widehat{r}_j(u) = F(Ku) + \beta \sum \mu_i - \min_v j(v)$. -/
def auxResidual (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F (obsOp hT K (A.iterate hT c)) + β * A.totalWeight - bvMinVal hT K F β

theorem auxResidual_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) :
    auxResidual hT K F β A c =
      F (obsOp hT K (A.iterate hT c)) + β * A.totalWeight - bvMinVal hT K F β := by rfl

/-- Nonnegativity of `primalResidual` whenever `bvObjective` is bounded below. -/
theorem primalResidual_nonneg (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} {β : ℝ} (hbdd : BddBelow (Set.range (bvObjective hT K F β)))
    (u : BVSpace T d) :
    0 ≤ primalResidual hT K F β u := by
  rw [primalResidual_def, sub_nonneg]
  exact bvMinVal_le hT K hbdd u

/-- Ordering `primalResidual ≤ auxResidual` when `0 ≤ β`. -/
theorem primalResidual_le_auxResidual (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) {β : ℝ} (hβ : 0 ≤ β) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) :
    primalResidual hT K F β (A.iterate hT c) ≤ auxResidual hT K F β A c := by
  rw [primalResidual_def, auxResidual_def, bvObjective_def, ActiveSet.derivMeasure_iterate]
  linarith [mul_le_mul_of_nonneg_left A.norm_measure_le hβ]

/-- Nonnegativity of `auxResidual`. -/
theorem auxResidual_nonneg (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hbdd : BddBelow (Set.range (bvObjective hT K F β)))
    (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) :
    0 ≤ auxResidual hT K F β A c :=
  (primalResidual_nonneg hT K hbdd _).trans (primalResidual_le_auxResidual hT K F hβ A c)

end AssumptionsAndResiduals

section AssumptionsInner

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Monotone decrease of `auxResidual` along any PDAJ trajectory for `k ≥ 1`. -/
theorem auxResidual_antitone {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    auxResidual hT K F β (A (k + 1)) (c (k + 1)) ≤
      auxResidual hT K F β (A k) (c k) := by
  rw [auxResidual_def, auxResidual_def]
  linarith [auxObjective_antitone hseq hk]

/-- Antitonicity across arbitrary indices `1 ≤ m ≤ n`. -/
theorem auxResidual_antitone_le {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    auxResidual hT K F β (A n) (c n) ≤ auxResidual hT K F β (A m) (c m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction r with
  | zero => simp
  | succ r ih =>
    have hmr : m ≤ m + r := Nat.le_add_right m r
    exact (auxResidual_antitone hseq (hm.trans hmr)).trans (ih hmr)

end AssumptionsInner

section SmoothnessAssumptions

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Lipschitz continuity of the Riesz gradient $\nabla F : Y \to Y$ with constant `L > 0`. -/
def HasLipschitzGrad (F : Y → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ y₁ y₂ : Y, ‖gradF F y₁ - gradF F y₂‖ ≤ L * ‖y₁ - y₂‖

theorem hasLipschitzGrad_def (F : Y → ℝ) (L : ℝ) :
    HasLipschitzGrad F L =
      (0 < L ∧ ∀ y₁ y₂ : Y, ‖gradF F y₁ - gradF F y₂‖ ≤ L * ‖y₁ - y₂‖) := by rfl

@[simp, grind =]
theorem hasLipschitzGrad_iff (F : Y → ℝ) (L : ℝ) :
    HasLipschitzGrad F L ↔
      0 < L ∧ ∀ y₁ y₂ : Y, ‖gradF F y₁ - gradF F y₂‖ ≤ L * ‖y₁ - y₂‖ := by rfl

/-- Local strong convexity of `F` with modulus `γ₀ > 0` on a neighborhood `N ∈ 𝓝 yBar` around
`yBar`. -/
def IsLocallyStronglyConvexAt (F : Y → ℝ) (yBar : Y) (N : Set Y) (γ₀ : ℝ) : Prop :=
  N ∈ 𝓝 yBar ∧ 0 < γ₀ ∧
    ∀ y ∈ N, F yBar + ⟪gradF F yBar, y - yBar⟫_ℝ + γ₀ * ‖y - yBar‖ ^ 2 ≤ F y

theorem isLocallyStronglyConvexAt_def (F : Y → ℝ) (yBar : Y) (N : Set Y) (γ₀ : ℝ) :
    IsLocallyStronglyConvexAt F yBar N γ₀ =
      (N ∈ 𝓝 yBar ∧ 0 < γ₀ ∧
        ∀ y ∈ N, F yBar + ⟪gradF F yBar, y - yBar⟫_ℝ + γ₀ * ‖y - yBar‖ ^ 2 ≤ F y) := by rfl

@[simp, grind =]
theorem isLocallyStronglyConvexAt_iff (F : Y → ℝ) (yBar : Y) (N : Set Y) (γ₀ : ℝ) :
    IsLocallyStronglyConvexAt F yBar N γ₀ ↔
      N ∈ 𝓝 yBar ∧ 0 < γ₀ ∧
        ∀ y ∈ N, F yBar + ⟪gradF F yBar, y - yBar⟫_ℝ + γ₀ * ‖y - yBar‖ ^ 2 ≤ F y := by rfl

end SmoothnessAssumptions

section PrivateHelpers

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y]

private lemma integrableOn_lp2_Ioo
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (φ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioo 0 T) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (Lp.memLp φ).integrable one_le_two

private lemma integrableOn_lp2_Ioc
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ≤ T) :
    IntegrableOn (φ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioc 0 t) volume :=
  ((integrableOn_lp2_Ioo φ).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht)

private lemma auxObjective_antitone_le [InnerProductSpace ℝ Y] [CompleteSpace Y] {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    F (obsOp hT K ((A k).iterate hT (c k))) + β * (A k).totalWeight ≤
      F (obsOp hT K ((A 1).iterate hT (c 1))) + β * (A 1).totalWeight := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  subst hr
  induction r with
  | zero => simp
  | succ r ih =>
    have h1r : 1 ≤ 1 + r := by omega
    exact (auxObjective_antitone hseq h1r).trans (ih h1r)

private lemma bvObjective_iterate_le_aux [NormedSpace ℝ Y] (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) {β : ℝ} (hβ : 0 ≤ β) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) :
    bvObjective hT K F β (A.iterate hT c) ≤
      F (obsOp hT K (A.iterate hT c)) + β * A.totalWeight := by
  rw [bvObjective_def, ActiveSet.derivMeasure_iterate]
  linarith [mul_le_mul_of_nonneg_left A.norm_measure_le hβ]

private lemma norm_dualCurveC0_le_of_isBVMinimizer [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {u : BVSpace T d} (hu : IsBVMinimizer hT K F β u)
    {hT0' : dualCurve hT K F u T = 0} :
    ‖dualCurveC0 hT K F u hT0'‖ ≤ β := by
  obtain ⟨hT0, hp_mem, _⟩ := (isBVMinimizer_iff_firstOrder hT hβ K hF_conv hF_diff u).mp hu
  have h_ext : dualCurveC0 hT K F u hT0 = dualCurveC0 hT K F u hT0' := by ext t; rfl
  rw [← h_ext]
  by_cases hq0 : u.derivMeasure = 0
  · simp only [hq0, ne_eq, not_true_eq_false, ↓reduceIte, mem_Icc] at hp_mem
    exact hp_mem.2
  · simp only [ne_eq, hq0, not_false_eq_true, ↓reduceIte, mem_singleton_iff] at hp_mem
    exact hp_mem.le

private lemma dualCurve_sub_norm_le [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hT : 0 < T) (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) {L : ℝ} (hL : HasLipschitzGrad F L)
    {u₁ u₂ : BVSpace T d} (hT0₁ : dualCurve hT K F u₁ T = 0)
    (hT0₂ : dualCurve hT K F u₂ T = 0) :
    ‖dualCurveC0 hT K F u₁ hT0₁ - dualCurveC0 hT K F u₂ hT0₂‖ ≤
      Real.sqrt T * ‖K.adjoint‖ * L * ‖obsOp hT K u₁ - obsOp hT K u₂‖ := by
  have hC_nn : 0 ≤ Real.sqrt T * ‖K.adjoint‖ * L * ‖obsOp hT K u₁ - obsOp hT K u₂‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hL.1.le)
      (norm_nonneg _)
  refine (ZeroAtInftyContinuousMap.norm_le hC_nn).mpr fun t ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, dualCurveC0_apply, dualCurveC0_apply]
  let φ₁ := K.adjoint (gradF F (obsOp hT K u₁))
  let φ₂ := K.adjoint (gradF F (obsOp hT K u₂))
  let ψ := φ₁ - φ₂
  have h_diff_int : dualCurve hT K F u₁ (t : ℝ) - dualCurve hT K F u₂ (t : ℝ) =
      ∫ s in Ioc 0 (t : ℝ), (ψ : ℝ → EuclideanSpace ℝ (Fin d)) s := by
    rw [dualCurve_def, dualCurve_def]
    have hint1 : IntegrableOn (φ₁ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioc 0 (t : ℝ)) volume :=
      integrableOn_lp2_Ioc φ₁ t.2.2.le
    have hint2 : IntegrableOn (φ₂ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioc 0 (t : ℝ)) volume :=
      integrableOn_lp2_Ioc φ₂ t.2.2.le
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae ?_
    have hsub_set : Ioc 0 (t : ℝ) ⊆ Ioo 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt t.2.2⟩
    have hsub : volume.restrict (Ioc 0 (t : ℝ)) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono hsub_set le_rfl
    exact ((Lp.coeFn_sub φ₁ φ₂).filter_mono (ae_mono hsub)).mono fun s hs ↦ hs.symm
  rw [h_diff_int]
  have h_norm_int : ‖∫ s in Ioc 0 (t : ℝ), (ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ ≤
      Real.sqrt T * ‖ψ‖ := by
    have h1 : ‖∫ s in Ioc 0 (t : ℝ), (ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ ≤
        ∫ s in Ioo 0 T, ‖(ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ := by
      calc ‖∫ s in Ioc 0 (t : ℝ), (ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖
          ≤ ∫ s in Ioc 0 (t : ℝ), ‖(ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc 0 T, ‖(ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
            setIntegral_mono_set (integrableOn_lp2_Ioc ψ le_rfl).norm
              (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right t.2.2.le hx)
        _ = ∫ s in Ioo 0 T, ‖(ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
            setIntegral_congr_set Ioo_ae_eq_Ioc.symm
    have h_lp : ∫ s in Ioo 0 T, ‖(ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ ≤
        Real.sqrt T * ‖ψ‖ := by
      let μ : Measure ℝ := volume.restrict (Ioo 0 T)
      have h_eLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (f := (ψ : ℝ → EuclideanSpace ℝ (Fin d))) (μ := μ) one_le_two (Lp.aestronglyMeasurable ψ)
      have ha : eLpNorm (ψ : ℝ → EuclideanSpace ℝ (Fin d)) 1 μ =
          ENNReal.ofReal (∫ s in Ioo 0 T, ‖(ψ : ℝ → EuclideanSpace ℝ (Fin d)) s‖) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable ψ),
          ← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_lp2_Ioo ψ)]
      have hb : eLpNorm (ψ : ℝ → EuclideanSpace ℝ (Fin d)) 2 μ = ENNReal.ofReal ‖ψ‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ψ)]
      have hμ : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
          ENNReal.ofReal (Real.sqrt T) := by
        simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one]
        rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity)]
      rw [ha, hb, hμ, ← ENNReal.ofReal_mul (norm_nonneg ψ),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg ψ) (Real.sqrt_nonneg T))] at h_eLp
      simpa only [mul_comm] using h_eLp
    exact h1.trans h_lp
  have h_op : ‖ψ‖ ≤ ‖K.adjoint‖ * (L * ‖obsOp hT K u₁ - obsOp hT K u₂‖) := by
    have heq : ψ = K.adjoint (gradF F (obsOp hT K u₁) - gradF F (obsOp hT K u₂)) :=
      (map_sub K.adjoint _ _).symm
    rw [heq]
    exact (K.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hL.2 _ _) (norm_nonneg _))
  exact h_norm_int.trans ((mul_le_mul_of_nonneg_left h_op (Real.sqrt_nonneg T)).trans_eq (by ring))

private lemma isBVMinimizer_of_weakStar_subseq [NormedSpace ℝ Y]
    {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hbdd : BddBelow (Set.range (bvObjective hT K F β)))
    {w : ℕ → BVSpace T d} {uLim : BVSpace T d} {M : ℝ}
    (hw_bdd : ∀ k, ‖w k‖ ≤ M)
    (h_ws : VectorIntervalBV.TendstoWeakStarBV w uLim)
    (hF_lim : Tendsto (fun k ↦ F (obsOp hT K (w k))) atTop (𝓝 (F (obsOp hT K uLim))))
    (hj_sub : Tendsto (fun k ↦ bvObjective hT K F β (w k)) atTop (𝓝 (bvMinVal hT K F β))) :
    IsBVMinimizer hT K F β uLim := by
  have h_deriv_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖(w k).derivMeasure‖) :=
    isBoundedUnder_of ⟨M, fun k ↦ (VectorIntervalBV.norm_derivMeasure_le _).trans (hw_bdd _)⟩
  have h_lsc := VectorIntervalBV.norm_derivMeasure_le_liminf_of_tendstoWeakStarBV h_ws h_deriv_bdd
  rw [isBVMinimizer_iff]
  intro v
  have huLim_le : bvObjective hT K F β uLim ≤ bvMinVal hT K F β := by
    refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
    have h1 : ∀ᶠ k in atTop, F (obsOp hT K uLim) - ε₁ / 3 < F (obsOp hT K (w k)) := by
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hF_lim (ε₁ / 3) (by positivity)
      exact eventually_atTop.mpr ⟨M₁, fun k hk ↦ by
        have hk1 := hM₁ k hk; rw [Real.dist_eq, abs_lt] at hk1; linarith⟩
    have h2 : ∀ᶠ k in atTop, bvObjective hT K F β (w k) < bvMinVal hT K F β + ε₁ / 3 := by
      obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hj_sub (ε₁ / 3) (by positivity)
      exact eventually_atTop.mpr ⟨M₂, fun k hk ↦ by
        have hk2 := hM₂ k hk; rw [Real.dist_eq, abs_lt] at hk2; linarith⟩
    have h3 : ∀ᶠ k in atTop, ‖uLim.derivMeasure‖ - ε₁ / (3 * β) < ‖(w k).derivMeasure‖ := by
      exact eventually_lt_of_lt_liminf (by linarith [div_pos hε₁ (by positivity : 0 < 3 * β)])
        (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
    obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
    have hk3' : β * ‖uLim.derivMeasure‖ - ε₁ / 3 < β * ‖(w k).derivMeasure‖ := by
      have hmul := mul_lt_mul_of_pos_left hk3 hβ
      have heq : β * (‖uLim.derivMeasure‖ - ε₁ / (3 * β)) = β * ‖uLim.derivMeasure‖ - ε₁ / 3 := by
        field_simp [hβ.ne']
      linarith
    rw [bvObjective_def] at hk2 ⊢; linarith
  exact huLim_le.trans (bvMinVal_le hT K hbdd v)

private lemma tendsto_bvObjective_norm_derivMeasure [InnerProductSpace ℝ Y]
    {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {w : ℕ → BVSpace T d} {uBar : BVSpace T d}
    (huBar : IsBVMinimizer hT K F β uBar)
    (hF_lim : Tendsto (fun k ↦ F (obsOp hT K (w k))) atTop (𝓝 (F (obsOp hT K uBar))))
    (hj_sub : Tendsto (fun k ↦ bvObjective hT K F β (w k)) atTop (𝓝 (bvMinVal hT K F β))) :
    Tendsto (fun k ↦ ‖(w k).derivMeasure‖) atTop (𝓝 ‖uBar.derivMeasure‖) := by
  have h_eq_tv : (fun k ↦ ‖(w k).derivMeasure‖) =
      fun k ↦ (bvObjective hT K F β (w k) - F (obsOp hT K (w k))) / β := by
    ext k; rw [bvObjective_def]; field_simp [hβ.ne']; ring
  rw [h_eq_tv]
  have hj_eq : bvMinVal hT K F β = bvObjective hT K F β uBar :=
    (bvObjective_eq_bvMinVal_of_isBVMinimizer hT K huBar).symm
  have h_div := (hj_sub.sub hF_lim).div_const β
  have h_lim_eq : (bvMinVal hT K F β - F (obsOp hT K uBar)) / β = ‖uBar.derivMeasure‖ := by
    rw [hj_eq, bvObjective_def]; field_simp [hβ.ne']; ring
  rwa [h_lim_eq] at h_div

private lemma tendsto_const_of_finite_term [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {hT : 0 < T} {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {β : ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {m : ℕ} (hm : 1 ≤ m)
    (hle : ‖dualCurveC0 hT K F ((A m).iterate hT (c m))
      (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hm)‖ ≤ β) :
    ∀ k : ℕ, A (m + k) = A m ∧ c (m + k) = c m := fun k ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : 1 ≤ m + k := by omega
    have hu_eq : (A (m + k)).iterate hT (c (m + k)) = (A m).iterate hT (c m) := by
      simp [ih.1, ih.2]
    have hT0_eq := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hmk
    have hle' : ‖dualCurveC0 hT K F ((A (m + k)).iterate hT (c (m + k))) hT0_eq‖ ≤ β := by
      have h_ext : dualCurveC0 hT K F ((A (m + k)).iterate hT (c (m + k))) hT0_eq =
          dualCurveC0 hT K F ((A m).iterate hT (c m))
            (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hm) := by
        ext t; simp [dualCurveC0_apply, hu_eq]
      rwa [h_ext]
    obtain ⟨hA_step, hc_step⟩ := step_eq_of_norm_le hF_conv hF_diff hseq hmk hle'
    exact ⟨hA_step.trans ih.1, hc_step.trans ih.2⟩

end PrivateHelpers

/-! ### 2. Descent lemma (`lem:descent`) and Taylor upper bound -/

section DescentLemma

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private lemma taylor_upper_bound_of_lipschitzGrad {F : Y → ℝ} {L : ℝ}
    (hF_diff : ContDiff ℝ 1 F) (hL : HasLipschitzGrad F L) (y w : Y) :
    F (y + w) - F y ≤ ⟪gradF F y, w⟫_ℝ + (L / 2) * ‖w‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ F (y + t • w)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradF F (y + t • w), w⟫_ℝ
  have hF1 : Differentiable ℝ F := (contDiff_one_iff_fderiv.mp hF_diff).1
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ y + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y
    dsimp only [g, g']
    rw [inner_gradF_eq_fderiv]
    exact (hF1 (y + t • w)).hasFDerivAt.comp_hasDerivAt t hγ
  have hg'_cont : Continuous g' :=
    ((continuous_gradF hF_diff).comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have h_ftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable 0 1)
  let b : ℝ → ℝ := fun t ↦ ⟪gradF F y, w⟫_ℝ + L * ‖w‖ ^ 2 * t
  have hb_cont : Continuous b := by fun_prop
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ b t := fun t ht ↦ by
    have h_diff : g' t - ⟪gradF F y, w⟫_ℝ = ⟪gradF F (y + t • w) - gradF F y, w⟫_ℝ :=
      (inner_sub_left _ _ _).symm
    have h_cs : ⟪gradF F (y + t • w) - gradF F y, w⟫_ℝ ≤
        ‖gradF F (y + t • w) - gradF F y‖ * ‖w‖ := real_inner_le_norm _ _
    have h_lip : ‖gradF F (y + t • w) - gradF F y‖ ≤ L * (t * ‖w‖) := by
      refine (hL.2 (y + t • w) y).trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have h_mul : ‖gradF F (y + t • w) - gradF F y‖ * ‖w‖ ≤ L * ‖w‖ ^ 2 * t := by
      calc ‖gradF F (y + t • w) - gradF F y‖ * ‖w‖
          ≤ (L * (t * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right h_lip (norm_nonneg w)
        _ = L * ‖w‖ ^ 2 * t := by ring
    dsimp only [b]; linarith
  have h_int_le : (∫ t in (0 : ℝ)..1, g' t) ≤ ∫ t in (0 : ℝ)..1, b t :=
    intervalIntegral.integral_mono_on zero_le_one (hg'_cont.intervalIntegrable 0 1)
      (hb_cont.intervalIntegrable 0 1) hbound
  have hb_int : ∫ t in (0 : ℝ)..1, b t = ⟪gradF F y, w⟫_ℝ + (L / 2) * ‖w‖ ^ 2 := by
    let Fb : ℝ → ℝ := fun t ↦ ⟪gradF F y, w⟫_ℝ * t + (L / 2) * ‖w‖ ^ 2 * t ^ 2
    have hFb : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Fb (b t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ⟪gradF F y, w⟫_ℝ * s) ⟪gradF F y, w⟫_ℝ t := by
        simpa using (hasDerivAt_id t).const_mul ⟪gradF F y, w⟫_ℝ
      have h2 : HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖w‖ ^ 2 * s ^ 2) (L * ‖w‖ ^ 2 * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa [sq, two_mul] using (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
        convert hsq.const_mul ((L / 2) * ‖w‖ ^ 2) using 1
        ring
      exact h1.add h2
    have h_ftc_b := intervalIntegral.integral_eq_sub_of_hasDerivAt hFb
      (hb_cont.intervalIntegrable 0 1)
    have hFb0 : Fb 0 = 0 := by simp [Fb]
    have hFb1 : Fb 1 = ⟪gradF F y, w⟫_ℝ + (L / 2) * ‖w‖ ^ 2 := by simp [Fb]
    linarith
  have hg0 : g 0 = F y := by simp [g]
  have hg1 : g 1 = F (y + w) := by simp [g]
  linarith

/-- One-step descent inequality for the auxiliary residual: for any PDAJ step `k ≥ 1`, any bound
`M ≥ 0`, and any `s ∈ Icc 0 1`,
$$\widehat{r}_j(u_{k+1}) - \widehat{r}_j(u_k) \le -s M (\lVert p_k \rVert_{C_0} - \beta)
+ \frac{L s^2}{2} \lVert \mathcal{K}(u'_k - M \widehat{v}^k, 0) \rVert_Y^2.$$ -/
theorem auxResidual_sub_le_of_unit (hT : 0 < T) {β : ℝ}
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖)
    {M : ℝ} (hM : 0 ≤ M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let u_k := (A k).iterate hT (c k)
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F u_k hT0
    let vHat : ActiveJump T d :=
      ⟨tHat k, ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat k : ℝ), by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
    auxResidual hT K F β (A (k + 1)) (c (k + 1)) - auxResidual hT K F β (A k) (c k) ≤
      -s * M * (‖p_k‖ - β) +
        (L * s ^ 2 / 2) * ‖calK hT K (u_k.derivMeasure - M • vHat.toMeasure, 0)‖ ^ 2 := by
  intro u_k hT0 p_k vHat
  have hp_norm_eq : ‖p_k‖ = ‖dualCurve hT K F u_k (tHat k : ℝ)‖ :=
    norm_dualCurveC0_eq_tHat hF_conv hF_diff hseq hk
  by_cases hle : ‖p_k‖ ≤ β
  · obtain ⟨hA_eq, hc_eq⟩ := step_eq_of_norm_le hF_conv hF_diff hseq hk hle
    have h_lhs : auxResidual hT K F β (A (k + 1)) (c (k + 1)) - auxResidual hT K F β (A k) (c k) =
        0 := by
      rw [hA_eq, hc_eq, sub_self]
    have h1 : 0 ≤ -s * M * (‖p_k‖ - β) := by
      have : ‖p_k‖ - β ≤ 0 := sub_nonpos.mpr hle
      nlinarith [mul_nonneg hs.1 hM]
    have h2 : 0 ≤ (L * s ^ 2 / 2) * ‖calK hT K (u_k.derivMeasure - M • vHat.toMeasure, 0)‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hL.1.le (sq_nonneg s)) zero_le_two) (sq_nonneg _)
    linarith
  · have hgt : β < ‖p_k‖ := lt_of_not_ge hle
    obtain ⟨hpos', μ_next, hmin, hA_eq⟩ :=
      step_subproblemMin_of_beta_lt hF_conv hF_diff hseq hk hgt
    let vHat' : ActiveJump T d :=
      ⟨tHat k, ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat k : ℝ), by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos'.le), inv_mul_cancel₀ hpos'.ne']⟩
    have hvHat_eq : vHat' = vHat := by rfl
    let μ_s : Fin ((A k).size + 1) → ℝ := Fin.snoc (fun i ↦ (1 - s) * (A k).weight i) (s * M)
    have hμ_s : ∀ i, 0 ≤ μ_s i := fun i ↦ by
      refine Fin.lastCases (by simp [μ_s, mul_nonneg hs.1 hM]) (fun j ↦ ?_) i
      simp [μ_s, mul_nonneg (sub_nonneg.mpr hs.2) ((A k).weight_pos j).le]
    have hmin_le :
        subproblemObj hT K F β (Fin.snoc (A k).jump vHat') μ_next (c (k + 1)) ≤
          subproblemObj hT K F β (Fin.snoc (A k).jump vHat') μ_s (c k) :=
      ((isSubproblemMin_iff hT K F β _ _ _).mp hmin).2 μ_s (c k) hμ_s
    have hμ_nn : ∀ i, 0 ≤ μ_next i := ((isSubproblemMin_iff hT K F β _ _ _).mp hmin).1
    have h_lhs_sub : subproblemObj hT K F β (Fin.snoc (A k).jump vHat') μ_next (c (k + 1)) =
        F (obsOp hT K ((A (k + 1)).iterate hT (c (k + 1)))) + β * (A (k + 1)).totalWeight := by
      rw [subproblemObj_def, hA_eq, totalWeight_pruneActiveSet _ hμ_nn, ActiveSet.iterate_def,
        measure_pruneActiveSet _ hμ_nn, calK_apply]
    have h_combo : activeCombo (Fin.snoc (A k).jump vHat') μ_s =
        u_k.derivMeasure - s • (u_k.derivMeasure - M • vHat.toMeasure) := by
      rw [activeCombo_def, Fin.sum_univ_castSucc]
      simp only [μ_s, Fin.snoc_castSucc, Fin.snoc_last, hvHat_eq]
      have h_sum_left :
          (∑ j : Fin (A k).size, ((1 - s) * (A k).weight j) • ((A k).jump j).toMeasure) =
            (1 - s) • u_k.derivMeasure := by
        rw [ActiveSet.derivMeasure_iterate, ActiveSet.measure_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_assoc, smul_eq_mul]
      rw [h_sum_left, mul_smul, sub_smul, one_smul, smul_sub]
      abel
    have h_sum_weights : ∑ i, μ_s i = (A k).totalWeight + s * (M - (A k).totalWeight) := by
      rw [Fin.sum_univ_castSucc]
      simp only [μ_s, Fin.snoc_castSucc, Fin.snoc_last, ActiveSet.totalWeight_def,
        ← Finset.mul_sum]
      ring
    let w_meas : BVMeas T d := u_k.derivMeasure - M • vHat.toMeasure
    let w_obs : Y := calK hT K (-s • w_meas, 0)
    have h_obs_s : calK hT K (activeCombo (Fin.snoc (A k).jump vHat') μ_s, c k) =
        obsOp hT K u_k + w_obs := by
      have h_pair : (activeCombo (Fin.snoc (A k).jump vHat') μ_s, c k) =
          (u_k.derivMeasure, (u_k).meanValue) + (-s • w_meas, 0) := by
        ext1
        · dsimp only [w_meas]
          rw [Prod.fst_add, h_combo, neg_smul, smul_sub]
          change u_k.derivMeasure - (s • u_k.derivMeasure - s • M • vHat.toMeasure) =
            u_k.derivMeasure + -(s • u_k.derivMeasure - s • M • vHat.toMeasure)
          rw [sub_eq_add_neg]
        · simp [u_k]
      rw [h_pair, map_add, calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue,
        ← show calK hT K (-s • w_meas, 0) = w_obs from rfl]
    have h_taylor := taylor_upper_bound_of_lipschitzGrad hF_diff hL (obsOp hT K u_k) w_obs
    have h_inner_w : ⟪gradF F (obsOp hT K u_k), w_obs⟫_ℝ =
        s * (β * (A k).totalWeight - M * ‖p_k‖) := by
      have h_eq : w_obs = (-s) • calK hT K (w_meas, 0) := by
        dsimp only [w_obs]
        rw [← map_smul]
        exact congrArg (calK hT K) (Prod.ext rfl (smul_zero (-s)).symm)
      rw [h_eq, inner_smul_right, inner_gradF_calK_zero_eq_neg_toC0Dual hT K F u_k hT0]
      simp only [w_meas, VectorMeasure.toC0Dual_sub, VectorMeasure.toC0Dual_smul, sub_apply,
        smul_apply, smul_eq_mul, ActiveJump.toC0Dual_toMeasure]
      have hp1 := toC0Dual_derivMeasure_eq hF_conv hF_diff hseq hk
      dsimp only at hp1
      have hp2 : ⟪p_k vHat.pos, vHat.dir⟫_ℝ = ‖p_k‖ := by
        change ⟪p_k (tHat k), ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ •
          dualCurve hT K F u_k (tHat k : ℝ)⟫_ℝ = ‖p_k‖
        rw [dualCurveC0_apply, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul, hp_norm_eq]
      rw [hp1, hp2]
      ring
    have h_norm_w : ‖w_obs‖ ^ 2 = s ^ 2 * ‖calK hT K (w_meas, 0)‖ ^ 2 := by
      have h_eq : w_obs = (-s) • calK hT K (w_meas, 0) := by
        dsimp only [w_obs]
        rw [← map_smul]
        exact congrArg (calK hT K) (Prod.ext rfl (smul_zero (-s)).symm)
      rw [h_eq, norm_smul, norm_neg, Real.norm_of_nonneg hs.1, mul_pow]
    rw [h_lhs_sub, subproblemObj_def, h_obs_s, h_sum_weights] at hmin_le
    rw [auxResidual_def, auxResidual_def]
    have h_alg : (L / 2) * ‖w_obs‖ ^ 2 = (L * s ^ 2 / 2) * ‖calK hT K (w_meas, 0)‖ ^ 2 := by
      rw [h_norm_w]; ring
    linarith

/-- Step-minimized descent inequality for the auxiliary residual: for any `M ≥ 0` and step `k ≥ 1`
with `0 < ‖p_k (tHat k)‖`,
$$\widehat{r}_j(u_{k+1}) - \widehat{r}_j(u_k) \le \inf_{s \in [0, 1]}
\Bigl[-s M (\lVert p_k \rVert - \beta)
+ \frac{L s^2}{2} \lVert \mathcal{K}(u'_k - M \widehat{v}^k, 0) \rVert^2\Bigr].$$ -/
theorem auxResidual_sub_le_min (hT : 0 < T) {β : ℝ}
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖)
    {M : ℝ} (hM : 0 ≤ M) :
    let u_k := (A k).iterate hT (c k)
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F u_k hT0
    let vHat : ActiveJump T d :=
      ⟨tHat k, ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat k : ℝ), by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
    auxResidual hT K F β (A (k + 1)) (c (k + 1)) - auxResidual hT K F β (A k) (c k) ≤
      sInf ((fun s : ℝ ↦ -s * M * (‖p_k‖ - β) +
        (L * s ^ 2 / 2) *
          ‖calK hT K (u_k.derivMeasure - M • vHat.toMeasure, 0)‖ ^ 2) '' Icc (0 : ℝ) 1) := by
  intro u_k hT0 p_k vHat
  refine le_csInf ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact auxResidual_sub_le_of_unit hT K hF_conv hF_diff hL hseq hk hpos hM hs

end DescentLemma

/-! ### 3. Global $O(1/k)$ convergence and strict subsequential convergence (`thm:slowconvalg`) -/

section SublevelNormBound

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A sublevel-set bound `R` on `‖u‖` in `BVSpace T d` yields a uniform bound on
`‖u.derivMeasure‖` for any `u` with `bvObjective hT K F β u ≤ bvObjective hT K F β uOpt` or
`bvObjective ≤ auxObj`. -/
def sublevelNormBound (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    (A₁ : ActiveSet T d) (c₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (exists_norm_le_of_le_of_isRadiallyUnbounded h_unbdd
    (F (obsOp hT K (A₁.iterate hT c₁)) + β * A₁.totalWeight)).choose 1

theorem sublevelNormBound_pos (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    (A₁ : ActiveSet T d) (c₁ : EuclideanSpace ℝ (Fin d)) :
    0 < sublevelNormBound hT K F β h_unbdd A₁ c₁ :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

theorem norm_le_sublevelNormBound (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    (A₁ : ActiveSet T d) (c₁ : EuclideanSpace ℝ (Fin d)) {u : BVSpace T d}
    (hu : bvObjective hT K F β u ≤ F (obsOp hT K (A₁.iterate hT c₁)) + β * A₁.totalWeight) :
    ‖u‖ ≤ sublevelNormBound hT K F β h_unbdd A₁ c₁ :=
  ((exists_norm_le_of_le_of_isRadiallyUnbounded h_unbdd _).choose_spec u hu).trans
    (le_max_left _ _)

end SublevelNormBound

section SublinearConvergence

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Exact primal-dual residual upper bound against any global minimizer `uOpt`:
`auxResidual hT K F β (A k) (c k) ≤ ‖uOpt.derivMeasure‖ * (‖p_k‖ - β)`. -/
theorem auxResidual_le_mul_norm_derivMeasure_sub (hT : 0 < T) {β : ℝ}
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    {uOpt : BVSpace T d} (huOpt : IsBVMinimizer hT K F β uOpt) :
    let u_k := (A k).iterate hT (c k)
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F u_k hT0
    auxResidual hT K F β (A k) (c k) ≤ ‖uOpt.derivMeasure‖ * (‖p_k‖ - β) := by
  intro u_k hT0 p_k
  have hF1 : Differentiable ℝ F := (contDiff_one_iff_fderiv.mp hF_diff).1
  have hmin_eq : bvMinVal hT K F β = bvObjective hT K F β uOpt :=
    (bvObjective_eq_bvMinVal_of_isBVMinimizer hT K huOpt).symm
  rw [auxResidual_def, hmin_eq, bvObjective_def]
  have hconv := gradF_sub_le hF_conv hF1 (obsOp hT K u_k) (obsOp hT K uOpt)
  have h_diff_calK : obsOp hT K uOpt - obsOp hT K u_k =
      calK hT K (uOpt.derivMeasure - u_k.derivMeasure, uOpt.meanValue - u_k.meanValue) := by
    have hrecOpt : obsOp hT K uOpt = calK hT K (uOpt.derivMeasure, uOpt.meanValue) := by
      rw [calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue]
    have hreck : obsOp hT K u_k = calK hT K (u_k.derivMeasure, u_k.meanValue) := by
      rw [calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue]
    rw [hrecOpt, hreck, ← map_sub]
    rfl
  have hsplit : calK hT K (uOpt.derivMeasure - u_k.derivMeasure, uOpt.meanValue - u_k.meanValue) =
      calK hT K (uOpt.derivMeasure - u_k.derivMeasure, 0) +
        calK hT K (0, uOpt.meanValue - u_k.meanValue) := by
    have hp : (uOpt.derivMeasure - u_k.derivMeasure, uOpt.meanValue - u_k.meanValue) =
        (uOpt.derivMeasure - u_k.derivMeasure, (0 : EuclideanSpace ℝ (Fin d))) +
          (0, uOpt.meanValue - u_k.meanValue) := by ext <;> simp
    rw [hp, map_add]
  rw [h_diff_calK, hsplit, inner_add_right, inner_gradF_calK_zero_left, hT0, inner_zero_right,
    add_zero, inner_gradF_calK_zero_eq_neg_toC0Dual hT K F u_k hT0, VectorMeasure.toC0Dual_sub,
    sub_apply] at hconv
  have hp_pair := toC0Dual_derivMeasure_eq hF_conv hF_diff hseq hk
  dsimp only at hp_pair
  have hdual_opt : VectorMeasure.toC0Dual uOpt.derivMeasure p_k ≤ ‖uOpt.derivMeasure‖ * ‖p_k‖ :=
    (le_abs_self _).trans ((VectorMeasure.toC0Dual uOpt.derivMeasure).le_opNorm p_k |>.trans_eq
      (by rw [VectorMeasure.norm_toC0Dual]))
  linarith

/-- Step-`k` sublevel-set primal-dual gap bound: for any `M_k` bounding `‖u‖` on the step-`k`
auxiliary sublevel set `{u | j(u) ≤ F(K u_k) + β * (A k).totalWeight}`, we have
`primalResidual ≤ auxResidual ≤ M_k * max (‖p_k‖ - β) 0`, and `auxResidual ≤ M_k * (‖p_k‖ - β)`
whenever `β ≤ ‖p_k‖`. -/
theorem auxResidual_le_mul_sub_of_sublevel (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    {M_k : ℝ} (hM_k : ∀ u : BVSpace T d,
      bvObjective hT K F β u ≤
        F (obsOp hT K ((A k).iterate hT (c k))) + β * (A k).totalWeight → ‖u‖ ≤ M_k) :
    let u_k := (A k).iterate hT (c k)
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F u_k hT0
    primalResidual hT K F β u_k ≤ auxResidual hT K F β (A k) (c k) ∧
      auxResidual hT K F β (A k) (c k) ≤ M_k * max (‖p_k‖ - β) 0 ∧
      (β ≤ ‖p_k‖ → auxResidual hT K F β (A k) (c k) ≤ M_k * (‖p_k‖ - β)) := by
  intro u_k hT0 p_k
  obtain ⟨uOpt, huOpt⟩ := exists_bvMinimizer hT hβ K hF_conv hF_diff h_unbdd
  have huOpt_le : bvObjective hT K F β uOpt ≤
      F (obsOp hT K u_k) + β * (A k).totalWeight :=
    ((isBVMinimizer_iff hT K F β uOpt).mp huOpt u_k).trans
      (bvObjective_iterate_le_aux hT K F hβ.le (A k) (c k))
  have huOpt_norm : ‖uOpt.derivMeasure‖ ≤ M_k :=
    (VectorIntervalBV.norm_derivMeasure_le uOpt).trans (hM_k uOpt huOpt_le)
  have h1 := auxResidual_le_mul_norm_derivMeasure_sub hT K hF_conv hF_diff hseq hk huOpt
  dsimp only at h1
  have h_max : auxResidual hT K F β (A k) (c k) ≤ M_k * max (‖p_k‖ - β) 0 :=
    h1.trans <| (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right huOpt_norm (le_max_right _ _))
  refine ⟨primalResidual_le_auxResidual hT K F hβ.le (A k) (c k), h_max, fun hge ↦ ?_⟩
  rwa [max_eq_left (sub_nonneg.mpr hge)] at h_max

/-- Step-`k` sublevel-set primal-dual gap bound instantiated at
`M_k = sublevelNormBound hT K F β h_unbdd (A k) (c k)`. -/
theorem auxResidual_le_sublevelNormBound_mul_sub (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    let u_k := (A k).iterate hT (c k)
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F u_k hT0
    let M_k := sublevelNormBound hT K F β h_unbdd (A k) (c k)
    primalResidual hT K F β u_k ≤ auxResidual hT K F β (A k) (c k) ∧
      auxResidual hT K F β (A k) (c k) ≤ M_k * max (‖p_k‖ - β) 0 ∧
      (β ≤ ‖p_k‖ → auxResidual hT K F β (A k) (c k) ≤ M_k * (‖p_k‖ - β)) :=
  auxResidual_le_mul_sub_of_sublevel hT hβ K hF_conv hF_diff h_unbdd hseq hk fun _ ↦
    norm_le_sublevelNormBound hT K F β h_unbdd (A k) (c k)

/-- Uniform initial-sublevel specialization of the primal-dual gap bound at
`M₀ = sublevelNormBound hT K F β h_unbdd (A 1) (c 1)`. -/
theorem auxResidual_le_mul_norm_dualCurve_sub (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    let u_k := (A k).iterate hT (c k)
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F u_k hT0
    let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
    primalResidual hT K F β u_k ≤ auxResidual hT K F β (A k) (c k) ∧
      auxResidual hT K F β (A k) (c k) ≤ M₀ * max (‖p_k‖ - β) 0 := by
  have hsub := auxResidual_le_mul_sub_of_sublevel hT hβ K hF_conv hF_diff h_unbdd hseq hk
    (M_k := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)) fun u hu ↦
      norm_le_sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
        (hu.trans (auxObjective_antitone_le hseq hk))
  exact ⟨hsub.1, hsub.2.1⟩

/-- Elementary quadratic-minimization inequality for the Frank–Wolfe / Dunn recurrence:
if `r₁ ≥ 0`, `r₀ ≥ 0`, `A > 0`, and `r₁ - r₀ ≤ -s * r₀ + (A / 2) * s ^ 2` for all `s ∈ [0, 1]`,
then `r₁ ≤ r₀ - (1 / 2) * min 1 (r₀ / A) * r₀`. -/
private lemma quad_step_min_le {r₀ r₁ A : ℝ} (hr₀ : 0 ≤ r₀) (hA : 0 < A)
    (hstep : ∀ s ∈ Icc (0 : ℝ) 1, r₁ - r₀ ≤ -s * r₀ + (A / 2) * s ^ 2) :
    r₁ ≤ r₀ - (1 / 2) * min 1 (r₀ / A) * r₀ := by
  by_cases hle : r₀ ≤ A
  · have hs : r₀ / A ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr₀ hA.le, (div_le_one hA).mpr hle⟩
    have h1 := hstep (r₀ / A) hs
    rw [min_eq_right ((div_le_one hA).mpr hle)]
    have halg : -(r₀ / A) * r₀ + (A / 2) * (r₀ / A) ^ 2 = -(1 / 2) * (r₀ / A) * r₀ := by
      field_simp [hA.ne']; ring
    linarith
  · have hlt : A < r₀ := lt_of_not_ge hle
    have hs : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h1 := hstep 1 hs
    rw [min_eq_left ((one_le_div hA).mpr hlt.le)]
    nlinarith

private lemma normalized_quad_step_of_gt_beta (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    (hr₁_pos : 0 < auxResidual hT K F β (A 1) (c 1))
    {j : ℕ} (hj : 1 ≤ j)
    (hp_gt : β < ‖dualCurveC0 hT K F ((A j).iterate hT (c j))
      (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hj)‖) :
    let r₁ := auxResidual hT K F β (A 1) (c 1)
    let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
    let C_calK := ‖calKMeas hT K‖ + 1
    let q := (1 / 2 : ℝ) * min 1 (r₁ / (L * (4 * C_calK * M₀) ^ 2))
    q * (auxResidual hT K F β (A j) (c j) / r₁) ^ 2 ≤
      auxResidual hT K F β (A j) (c j) / r₁ -
        auxResidual hT K F β (A (j + 1)) (c (j + 1)) / r₁ := by
  intro r₁ M₀ C_calK q
  have hbdd := bddBelow_range_bvObjective hT hβ.le K hF_conv hF_diff h_unbdd
  have hM₀_pos : 0 < M₀ := sublevelNormBound_pos hT K F β h_unbdd (A 1) (c 1)
  have hC_pos : 0 < C_calK := by positivity
  let Aconst : ℝ := L * (4 * C_calK * M₀) ^ 2
  have hA_pos : 0 < Aconst := mul_pos hL.1 (sq_pos_of_pos (by positivity))
  let u_j := (A j).iterate hT (c j)
  let hT0_j := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hj
  let p_j := dualCurveC0 hT K F u_j hT0_j
  have hpos_j : 0 < ‖dualCurve hT K F u_j (tHat j : ℝ)‖ := by
    rw [← norm_dualCurveC0_eq_tHat hF_conv hF_diff hseq hj]; exact hβ.trans hp_gt
  let vHat_j : ActiveJump T d :=
    ⟨tHat j, ‖dualCurve hT K F u_j (tHat j : ℝ)‖⁻¹ • dualCurve hT K F u_j (tHat j : ℝ),
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_j.le),
        inv_mul_cancel₀ hpos_j.ne']⟩
  have hw_norm : ‖u_j.derivMeasure‖ ≤ M₀ := by
    have huj_le : bvObjective hT K F β u_j ≤
        F (obsOp hT K ((A 1).iterate hT (c 1))) + β * (A 1).totalWeight :=
      (bvObjective_iterate_le_aux hT K F hβ.le (A j) (c j)).trans (auxObjective_antitone_le hseq hj)
    exact (VectorIntervalBV.norm_derivMeasure_le u_j).trans
      (norm_le_sublevelNormBound hT K F β h_unbdd (A 1) (c 1) huj_le)
  have h_meas_bd : ‖u_j.derivMeasure - M₀ • vHat_j.toMeasure‖ ≤ 2 * M₀ := by
    calc ‖u_j.derivMeasure - M₀ • vHat_j.toMeasure‖
        ≤ ‖u_j.derivMeasure‖ + ‖M₀ • vHat_j.toMeasure‖ := norm_sub_le _ _
      _ = ‖u_j.derivMeasure‖ + M₀ := by
          rw [norm_smul, Real.norm_of_nonneg hM₀_pos.le, ActiveJump.norm_toMeasure, mul_one]
      _ ≤ M₀ + M₀ := add_le_add hw_norm le_rfl
      _ = 2 * M₀ := by ring
  have h_calK_bd : ‖calK hT K (u_j.derivMeasure - M₀ • vHat_j.toMeasure, 0)‖ ≤ 4 * C_calK * M₀ := by
    rw [← calKMeas_apply]
    calc ‖calKMeas hT K (u_j.derivMeasure - M₀ • vHat_j.toMeasure)‖
        ≤ ‖calKMeas hT K‖ * ‖u_j.derivMeasure - M₀ • vHat_j.toMeasure‖ :=
          (calKMeas hT K).le_opNorm _
      _ ≤ C_calK * (2 * M₀) := mul_le_mul (le_add_of_nonneg_right zero_le_one)
            h_meas_bd (norm_nonneg _) hC_pos.le
      _ ≤ 4 * C_calK * M₀ := by nlinarith [hC_pos, hM₀_pos]
  have h_gap := auxResidual_le_mul_norm_dualCurve_sub hT hβ K hF_conv hF_diff h_unbdd hseq hj
  dsimp only at h_gap
  have h_gap' : auxResidual hT K F β (A j) (c j) ≤ M₀ * (‖p_j‖ - β) :=
    h_gap.2.trans_eq (by rw [max_eq_left (sub_nonneg.mpr hp_gt.le)])
  have h_quad : ∀ s ∈ Icc (0 : ℝ) 1,
      auxResidual hT K F β (A (j + 1)) (c (j + 1)) - auxResidual hT K F β (A j) (c j) ≤
        -s * auxResidual hT K F β (A j) (c j) + (Aconst / 2) * s ^ 2 := fun s hs ↦ by
    have hd := auxResidual_sub_le_of_unit hT K hF_conv hF_diff hL hseq hj hpos_j hM₀_pos.le hs
    dsimp only at hd
    have hterm1 : -s * M₀ * (‖p_j‖ - β) ≤ -s * auxResidual hT K F β (A j) (c j) := by
      have := mul_le_mul_of_nonneg_left h_gap' hs.1; linarith
    have hterm2 : (L * s ^ 2 / 2) *
          ‖calK hT K (u_j.derivMeasure - M₀ • vHat_j.toMeasure, 0)‖ ^ 2 ≤
        (Aconst / 2) * s ^ 2 := by
      have hsq : ‖calK hT K (u_j.derivMeasure - M₀ • vHat_j.toMeasure, 0)‖ ^ 2 ≤
          (4 * C_calK * M₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_calK_bd 2
      refine (mul_le_mul_of_nonneg_left hsq
        (div_nonneg (mul_nonneg hL.1.le (sq_nonneg s)) zero_le_two)).trans_eq ?_
      dsimp only [Aconst]; ring
    linarith
  let rj := auxResidual hT K F β (A j) (c j)
  have hrj_nn : 0 ≤ rj := auxResidual_nonneg hT K hβ.le hbdd (A j) (c j)
  have h_min := quad_step_min_le hrj_nn hA_pos h_quad
  have hrj_le : rj ≤ r₁ := auxResidual_antitone_le hseq le_rfl hj
  have h_q_le : q * (rj / r₁) ^ 2 ≤ (1 / 2) * min 1 (rj / Aconst) * (rj / r₁) := by
    rcases le_or_gt r₁ Aconst with hr1A | hAr1
    · have hq_eq : q = (1 / 2) * (r₁ / Aconst) := by
        dsimp only [q]; rw [min_eq_right ((div_le_one hA_pos).mpr hr1A)]
      rw [hq_eq, min_eq_right ((div_le_one hA_pos).mpr (hrj_le.trans hr1A))]
      exact (show (1 / 2) * (r₁ / Aconst) * (rj / r₁) ^ 2 =
        (1 / 2) * (rj / Aconst) * (rj / r₁) by field_simp [hA_pos.ne', hr₁_pos.ne']).le
    · have hq_eq : q = 1 / 2 := by
        dsimp only [q]; rw [min_eq_left ((one_le_div hA_pos).mpr hAr1.le), mul_one]
      rw [hq_eq]
      rcases le_or_gt rj Aconst with hrjA | hArj
      · rw [min_eq_right ((div_le_one hA_pos).mpr hrjA)]
        have h1 : rj / r₁ ≤ rj / Aconst := by
          rcases eq_or_lt_of_le hrj_nn with h0 | hpos
          · rw [show rj = 0 from h0.symm, zero_div, zero_div]
          · exact div_le_div_of_nonneg_left hpos.le hA_pos hAr1.le
        nlinarith [div_nonneg hrj_nn hr₁_pos.le]
      · rw [min_eq_left ((one_le_div hA_pos).mpr hArj.le), mul_one]
        nlinarith [(div_le_one hr₁_pos).mpr hrj_le, div_nonneg hrj_nn hr₁_pos.le]
  have h_min' : (1 / 2) * min 1 (rj / Aconst) * rj ≤
      rj - auxResidual hT K F β (A (j + 1)) (c (j + 1)) := by linarith
  have h_div := div_le_div_of_nonneg_right h_min' hr₁_pos.le
  have halg1 : ((1 / 2) * min 1 (rj / Aconst) * rj) / r₁ =
      (1 / 2) * min 1 (rj / Aconst) * (rj / r₁) := by ring
  have halg2 : (rj - auxResidual hT K F β (A (j + 1)) (c (j + 1))) / r₁ =
      rj / r₁ - auxResidual hT K F β (A (j + 1)) (c (j + 1)) / r₁ := by ring
  linarith

/-- Global $O(1/k)$ sublinear convergence of `auxResidual` and `primalResidual`: along any PDAJ
trajectory, either some iterate `u_m` (`m ≥ 1`) is already a global minimizer, or for all `k ≥ 1`,
$$\widehat{r}_j(u_k) \le \frac{\widehat{r}_j(u_1)}{1 + q (k - 1)}, \qquad
q = \frac{1}{2} \min\!\Bigl\{1,\,
  \frac{\widehat{r}_j(u_1)}{L (4 C_{\mathcal{K}} M_0)^2}\Bigr\},$$
where `M₀ = sublevelNormBound hT K F β h_unbdd (A 1) (c 1)` and
`C_calK = ‖calKMeas hT K‖ + 1`. -/
theorem auxResidual_le_sublinear (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    (∃ m ≥ 1, IsBVMinimizer hT K F β ((A m).iterate hT (c m))) ∨
      let r₁ := auxResidual hT K F β (A 1) (c 1)
      let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
      let C_calK := ‖calKMeas hT K‖ + 1
      let q := (1 / 2 : ℝ) * min 1 (r₁ / (L * (4 * C_calK * M₀) ^ 2))
      ∀ k ≥ 1,
        primalResidual hT K F β ((A k).iterate hT (c k)) ≤ auxResidual hT K F β (A k) (c k) ∧
        auxResidual hT K F β (A k) (c k) ≤ r₁ / (1 + q * (k - 1 : ℕ)) := by
  by_cases hterm : ∃ (m : ℕ) (hm : 1 ≤ m),
      ‖dualCurveC0 hT K F ((A m).iterate hT (c m))
        (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hm)‖ ≤ β
  · exact Or.inl <|
      let ⟨m, hm, hle⟩ := hterm
      ⟨m, hm, isBVMinimizer_of_norm_dualCurve_le hβ hF_conv hF_diff hseq hm hle⟩
  · right
    intro r₁ M₀ C_calK q
    have hbdd : BddBelow (Set.range (bvObjective hT K F β)) :=
      bddBelow_range_bvObjective hT hβ.le K hF_conv hF_diff h_unbdd
    have hM₀_pos : 0 < M₀ := sublevelNormBound_pos hT K F β h_unbdd (A 1) (c 1)
    have hC_pos : 0 < C_calK := by positivity
    have hr_nn : ∀ j ≥ 1, 0 ≤ auxResidual hT K F β (A j) (c j) := fun j _ ↦
      auxResidual_nonneg hT K hβ.le hbdd (A j) (c j)
    rcases eq_or_lt_of_le (hr_nn 1 le_rfl) with hr₁_0 | hr₁_pos
    · intro k hk
      refine ⟨primalResidual_le_auxResidual hT K F hβ.le (A k) (c k), ?_⟩
      have hk_le : auxResidual hT K F β (A k) (c k) ≤ r₁ := auxResidual_antitone_le hseq le_rfl hk
      rw [show r₁ = 0 from hr₁_0.symm] at hk_le ⊢
      rwa [zero_div]
    · push Not at hterm
      have hA_pos : 0 < L * (4 * C_calK * M₀) ^ 2 := mul_pos hL.1 (sq_pos_of_pos (by positivity))
      intro k hk
      refine ⟨primalResidual_le_auxResidual hT K F hβ.le (A k) (c k), ?_⟩
      let Δ : ℕ → ℝ := fun j ↦ auxResidual hT K F β (A (j + 1)) (c (j + 1)) / r₁
      have hΔ_nn : ∀ j ≥ 0, 0 ≤ Δ j := fun j _ ↦ div_nonneg (hr_nn (j + 1) (by omega)) hr₁_pos.le
      have hΔ_step : ∀ j ≥ 0, q * (Δ j) ^ 2 ≤ Δ j - Δ (j + 1) := fun j _ ↦
        normalized_quad_step_of_gt_beta hT hβ K hF_conv hF_diff h_unbdd hL hseq hr₁_pos
          (by omega) (hterm (j + 1) (by omega))
      have hq_nn : 0 ≤ q := mul_nonneg (by positivity)
        (le_min zero_le_one (div_nonneg hr₁_pos.le hA_pos.le))
      have hdesc := Optimization.quad_descent_le_anchored hq_nn hΔ_nn hΔ_step (Nat.zero_le (k - 1))
      have hΔ0 : Δ 0 = 1 := by simp [Δ, r₁, div_self hr₁_pos.ne']
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hΔk : Δ (k - 1) = auxResidual hT K F β (A k) (c k) / r₁ := by simp [Δ, hk1]
      rw [hΔ0, hΔk, Nat.sub_zero, mul_one] at hdesc
      have hden_pos : 0 < 1 + q * (k - 1 : ℕ) := by
        linarith [mul_nonneg hq_nn (Nat.cast_nonneg (k - 1))]
      rw [div_le_div_iff₀ hr₁_pos hden_pos, one_mul] at hdesc
      exact (le_div_iff₀ hden_pos).mpr hdesc

private lemma tendsto_auxResidual_of_sublinear_rate
    {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {L : ℝ} (hL : HasLipschitzGrad F L)
    (hbdd : BddBelow (Set.range (bvObjective hT K F β)))
    {h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β)}
    {A : ℕ → ActiveSet T d} {c : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrate :
      let r₁ := auxResidual hT K F β (A 1) (c 1)
      let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
      let C_calK := ‖calKMeas hT K‖ + 1
      let q := (1 / 2 : ℝ) * min 1 (r₁ / (L * (4 * C_calK * M₀) ^ 2))
      ∀ k ≥ 1,
        primalResidual hT K F β ((A k).iterate hT (c k)) ≤ auxResidual hT K F β (A k) (c k) ∧
        auxResidual hT K F β (A k) (c k) ≤ r₁ / (1 + q * (k - 1 : ℕ))) :
    Tendsto (fun k ↦ auxResidual hT K F β (A k) (c k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ primalResidual hT K F β ((A k).iterate hT (c k))) atTop (𝓝 0) := by
  dsimp only at hrate
  let r₁ := auxResidual hT K F β (A 1) (c 1)
  let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
  let C_calK := ‖calKMeas hT K‖ + 1
  let q := (1 / 2 : ℝ) * min 1 (r₁ / (L * (4 * C_calK * M₀) ^ 2))
  have hM₀_pos : 0 < M₀ := sublevelNormBound_pos hT K F β h_unbdd (A 1) (c 1)
  have hC_pos : 0 < C_calK := by positivity
  have hr₁_nn : 0 ≤ r₁ := auxResidual_nonneg hT K hβ.le hbdd (A 1) (c 1)
  have haux_lim : Tendsto (fun k ↦ auxResidual hT K F β (A k) (c k)) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hr₁_nn with hr₁_0 | hr₁_pos
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
        (eventually_atTop.mpr ⟨1, fun k _ ↦ auxResidual_nonneg hT K hβ.le hbdd (A k) (c k)⟩)
        (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      have h_le := (hrate k hk).2
      rw [show auxResidual hT K F β (A 1) (c 1) = 0 from hr₁_0.symm, zero_div] at h_le
      exact h_le
    · have hq_pos : 0 < q := by
        refine mul_pos (by norm_num) (lt_min one_pos ?_)
        exact div_pos hr₁_pos (mul_pos hL.1 (sq_pos_of_pos (by positivity)))
      have h_den : Tendsto (fun k : ℕ ↦ 1 + q * (k - 1 : ℕ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨N, hN⟩ := exists_nat_gt (max (B / q) 0 + 1)
        refine ⟨N + 1, fun k hk ↦ ?_⟩
        have hk_sub : (N : ℝ) ≤ (k - 1 : ℕ) := by
          have : N ≤ k - 1 := by omega
          exact_mod_cast this
        have : B / q < (k - 1 : ℕ) := lt_of_le_of_lt ((le_max_left _ _).trans (by linarith))
          (hN.trans_le hk_sub)
        have hmul : B < q * (k - 1 : ℕ) := (div_lt_iff₀' hq_pos).mp this
        linarith
      have h_rhs : Tendsto (fun k : ℕ ↦ r₁ / (1 + q * (k - 1 : ℕ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h_den
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
        (eventually_atTop.mpr ⟨1, fun k _ ↦ auxResidual_nonneg hT K hβ.le hbdd (A k) (c k)⟩)
        (eventually_atTop.mpr ⟨1, fun k hk ↦ (hrate k hk).2⟩)
  have hpr_lim : Tendsto (fun k ↦ primalResidual hT K F β ((A k).iterate hT (c k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds haux_lim
      (eventually_atTop.mpr ⟨1, fun k _ ↦ primalResidual_nonneg hT K hbdd _⟩)
      (eventually_atTop.mpr ⟨1, fun k _ ↦ primalResidual_le_auxResidual hT K F hβ.le _ _⟩)
  exact ⟨haux_lim, hpr_lim⟩

private lemma tendsto_primalResidual_subseq_zero
    {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) :
    Tendsto (fun k ↦ primalResidual hT K F β ((A (φ k)).iterate hT (c (φ k)))) atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range (bvObjective hT K F β)) :=
    bddBelow_range_bvObjective hT hβ.le K hF_conv hF_diff h_unbdd
  by_cases hterm : ∃ (m : ℕ) (hm : 1 ≤ m),
      ‖dualCurveC0 hT K F ((A m).iterate hT (c m))
        (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hm)‖ ≤ β
  · obtain ⟨m, hm, hle⟩ := hterm
    have hconst := tendsto_const_of_finite_term hF_conv hF_diff hseq hm hle
    have hum : IsBVMinimizer hT K F β ((A m).iterate hT (c m)) :=
      isBVMinimizer_of_norm_dualCurve_le hβ hF_conv hF_diff hseq hm hle
    have h_ev0 : ∀ᶠ k in atTop,
        primalResidual hT K F β ((A (φ k)).iterate hT (c (φ k))) = 0 := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually_ge_atTop m)
      rw [eventually_atTop]
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hN k hk)
      have hu_eq : (A (φ k)).iterate hT (c (φ k)) = (A m).iterate hT (c m) := by
        rw [hr, (hconst r).1, (hconst r).2]
      rw [hu_eq, primalResidual_def, bvObjective_eq_bvMinVal_of_isBVMinimizer hT K hum, sub_self]
    exact tendsto_const_nhds.congr' (h_ev0.mono fun _ hk ↦ hk.symm)
  · push Not at hterm
    rcases auxResidual_le_sublinear hT hβ K hF_conv hF_diff h_unbdd hL hseq with
      ⟨m, hm, hmin⟩ | hrate
    · exfalso
      exact (hterm m hm).not_ge (norm_dualCurveC0_le_of_isBVMinimizer hβ hF_conv hF_diff hmin)
    · exact (tendsto_auxResidual_of_sublinear_rate hβ hL hbdd hrate).2.comp hφ_mono.tendsto_atTop

/-- Along any non-terminating PDAJ sequence under Lipschitz gradient `∇F`,
`auxResidual` and `primalResidual` converge to `0`. -/
theorem tendsto_auxResidual_of_nonterminating (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    (h_nonterm : ∀ m ≥ 1, ¬ IsBVMinimizer hT K F β ((A m).iterate hT (c m))) :
    Tendsto (fun k ↦ auxResidual hT K F β (A k) (c k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ primalResidual hT K F β ((A k).iterate hT (c k))) atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range (bvObjective hT K F β)) :=
    bddBelow_range_bvObjective hT hβ.le K hF_conv hF_diff h_unbdd
  rcases auxResidual_le_sublinear hT hβ K hF_conv hF_diff h_unbdd hL hseq with
    ⟨m, hm, hmin⟩ | hrate
  · exfalso; exact h_nonterm m hm hmin
  · exact tendsto_auxResidual_of_sublinear_rate hβ hL hbdd hrate

/-- Every weak\* convergent subsequence of a PDAJ trajectory converges strictly in
`BVSpace T d` and its limit is a global minimizer of `bvObjective`. -/
theorem isBVMinimizer_and_strict_of_weakStar_subseq (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    {uBar : BVSpace T d} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (h_ws : VectorIntervalBV.TendstoWeakStarBV (fun k ↦ (A (φ k)).iterate hT (c (φ k))) uBar) :
    IsBVMinimizer hT K F β uBar ∧
      VectorIntervalBV.TendstoStrictBV (fun k ↦ (A (φ k)).iterate hT (c (φ k))) uBar := by
  let u : ℕ → BVSpace T d := fun k ↦ (A k).iterate hT (c k)
  have hbdd : BddBelow (Set.range (bvObjective hT K F β)) :=
    bddBelow_range_bvObjective hT hβ.le K hF_conv hF_diff h_unbdd
  let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
  let M : ℝ := max M₀ ‖u 0‖
  have hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ M := fun k ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · exact le_max_right _ _
    · have huk_le : bvObjective hT K F β (u k) ≤
          F (obsOp hT K ((A 1).iterate hT (c 1))) + β * (A 1).totalWeight :=
        (bvObjective_iterate_le_aux hT K F hβ.le (A k) (c k)).trans
          (auxObjective_antitone_le hseq hk0)
      exact (norm_le_sublevelNormBound hT K F β h_unbdd (A 1) (c 1) huk_le).trans
        (le_max_left _ _)
  have h_l2 := VectorIntervalBV.tendsto_toLp2_of_tendstoWeakStarBV_of_bounded hT h_ws
    (fun k ↦ hu_bdd (φ k))
  have h_obs_lim : Tendsto (fun k ↦ obsOp hT K (u (φ k))) atTop (𝓝 (obsOp hT K uBar)) := by
    simp_rw [obsOp_apply]; exact (K.continuous.tendsto _).comp h_l2
  have hF_lim : Tendsto (fun k ↦ F (obsOp hT K (u (φ k)))) atTop (𝓝 (F (obsOp hT K uBar))) :=
    (hF_diff.continuous.tendsto _).comp h_obs_lim
  have h_res_lim : Tendsto (fun k ↦ primalResidual hT K F β (u (φ k))) atTop (𝓝 0) :=
    tendsto_primalResidual_subseq_zero hβ hF_conv hF_diff h_unbdd hL hseq hφ_mono
  have hj_sub : Tendsto (fun k ↦ bvObjective hT K F β (u (φ k))) atTop
      (𝓝 (bvMinVal hT K F β)) := by
    have h_eq : (fun k ↦ bvObjective hT K F β (u (φ k))) =
        fun k ↦ primalResidual hT K F β (u (φ k)) + bvMinVal hT K F β := by
      ext k; rw [primalResidual_def]; ring
    rw [h_eq]
    simpa only [zero_add] using h_res_lim.add (tendsto_const_nhds (x := bvMinVal hT K F β))
  have huBar_min : IsBVMinimizer hT K F β uBar :=
    isBVMinimizer_of_weakStar_subseq hβ hbdd (fun k ↦ hu_bdd (φ k)) h_ws hF_lim hj_sub
  have h_tv_lim : Tendsto (fun k ↦ ‖(u (φ k)).derivMeasure‖) atTop (𝓝 ‖uBar.derivMeasure‖) :=
    tendsto_bvObjective_norm_derivMeasure hβ huBar_min hF_lim hj_sub
  exact ⟨huBar_min, VectorIntervalBV.tendstoStrictBV_iff.mpr ⟨h_ws.tendsto_toL1_norm, h_tv_lim⟩⟩

/-- Every strict accumulation point of a PDAJ trajectory is a global minimizer of
`bvObjective`. -/
theorem isBVMinimizer_of_strict_subseq (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    {uBar : BVSpace T d} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (h_strict : VectorIntervalBV.TendstoStrictBV (fun k ↦ (A (φ k)).iterate hT (c (φ k))) uBar) :
    IsBVMinimizer hT K F β uBar :=
  (isBVMinimizer_and_strict_of_weakStar_subseq hT hβ K hF_conv hF_diff h_unbdd hL hseq hφ_mono
    h_strict.tendstoWeakStarBV).1

/-- Every PDAJ trajectory admits a strict accumulation point in `BVSpace T d` which is a global
minimizer of `bvObjective` (including the finite-termination case, where the eventually constant
subsequence converges strictly). -/
theorem exists_strict_cluster_of_isPDAJSequence (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ (uBar : BVSpace T d) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsBVMinimizer hT K F β uBar ∧
        VectorIntervalBV.TendstoStrictBV (fun k ↦ (A (φ k)).iterate hT (c (φ k))) uBar := by
  let u : ℕ → BVSpace T d := fun k ↦ (A k).iterate hT (c k)
  let M : ℝ := max (sublevelNormBound hT K F β h_unbdd (A 1) (c 1)) ‖u 0‖
  have hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ M := fun k ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · exact le_max_right _ _
    · exact (norm_le_sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
        ((bvObjective_iterate_le_aux hT K F hβ.le (A k) (c k)).trans
          (auxObjective_antitone_le hseq hk0))).trans (le_max_left _ _)
  obtain ⟨uBar, φ, hφ_mono, _, h_ws, _⟩ :=
    VectorIntervalBV.exists_subseq_tendstoWeakStarBV_of_bounded hT u hu_bdd
  have hmin := isBVMinimizer_and_strict_of_weakStar_subseq hT hβ K hF_conv hF_diff h_unbdd hL hseq
    hφ_mono h_ws
  exact ⟨uBar, φ, hφ_mono, hmin.1, hmin.2⟩

/-- Under strict convexity of `F`, the whole sequence of observations `obsOp hT K u_k` and dual
curves `p_k` along any PDAJ trajectory converge in `Y` and `C₀((0, T); ℝ^d)` to `obsOp hT K uBar`
and `pBar`. -/
theorem tendsto_obsOp_and_dualCurveC0 (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar) :
    Tendsto (fun k ↦ obsOp hT K ((A k).iterate hT (c k))) atTop (𝓝 (obsOp hT K uBar)) ∧
      Tendsto (fun (k : {k : ℕ // 1 ≤ k}) ↦
        dualCurveC0 hT K F ((A k.1).iterate hT (c k.1))
          (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq k.2))
        atTop
        (𝓝 (dualCurveC0 hT K F uBar
          ((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp
            huBar).1)) := by
  classical
  let u : ℕ → BVSpace T d := fun k ↦ (A k).iterate hT (c k)
  let hT0_bar :=
    ((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar).1
  have hobs_lim : Tendsto (fun k ↦ obsOp hT K (u k)) atTop (𝓝 (obsOp hT K uBar)) := by
    by_contra hnot
    obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ k in atTop, ε ≤ ‖obsOp hT K (u k) - obsOp hT K uBar‖ := by
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hN⟩ := hnot
      refine ⟨ε, hε, frequently_atTop.mpr fun N ↦ ?_⟩
      obtain ⟨k, hk, hge⟩ := hN N
      exact ⟨k, hk, by simpa only [dist_eq_norm] using hge⟩
    obtain ⟨ψ, hψ_mono, hψ_bd⟩ := extraction_of_frequently_atTop
      (hfreq.and_eventually (eventually_ge_atTop 1))
    let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
    let u' : ℕ → BVSpace T d := fun k ↦ u (ψ k)
    have hu'_bdd : ∀ k : ℕ, ‖u' k‖ ≤ M₀ := fun k ↦
      norm_le_sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
        ((bvObjective_iterate_le_aux hT K F hβ.le (A (ψ k)) (c (ψ k))).trans
          (auxObjective_antitone_le hseq (hψ_bd k).2))
    obtain ⟨uLim, χ, hχ_mono, _, h_ws, h_l2⟩ :=
      VectorIntervalBV.exists_subseq_tendstoWeakStarBV_of_bounded hT u' hu'_bdd
    have h_l2_lim : Tendsto (fun k ↦ obsOp hT K (u' (χ k))) atTop (𝓝 (obsOp hT K uLim)) := by
      simp_rw [obsOp_apply]; exact (K.continuous.tendsto _).comp h_l2
    have huLim_min : IsBVMinimizer hT K F β uLim :=
      (isBVMinimizer_and_strict_of_weakStar_subseq hT hβ K hF_strict.convexOn hF_diff h_unbdd hL
        hseq (hψ_mono.comp hχ_mono) h_ws).1
    rw [obsOp_eq_of_isBVMinimizer hT hβ.le K hF_strict huLim_min huBar] at h_l2_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_l2_lim ε hε
    have hlt := hN N le_rfl
    rw [dist_eq_norm] at hlt
    exact (not_le.mpr hlt) (hψ_bd (χ N)).1
  refine ⟨hobs_lim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_dual : ℝ := Real.sqrt T * ‖K.adjoint‖ * L
  have hC_dual : 0 ≤ C_dual := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hL.1.le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hobs_lim (ε / (C_dual + 1)) (by positivity)
  refine ⟨⟨N + 1, by omega⟩, fun ⟨k, hk⟩ hNk ↦ ?_⟩
  have hNk_nat : N + 1 ≤ k := hNk
  have h_dist_lt : ‖obsOp hT K (u k) - obsOp hT K uBar‖ < ε / (C_dual + 1) := by
    simpa only [dist_eq_norm] using hN k (by omega)
  have h_dual := dualCurve_sub_norm_le hT K F hL
    (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk) hT0_bar
  rw [dist_eq_norm]
  calc ‖dualCurveC0 hT K F ((A k).iterate hT (c k))
          (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk) -
        dualCurveC0 hT K F uBar hT0_bar‖
      ≤ C_dual * ‖obsOp hT K (u k) - obsOp hT K uBar‖ := h_dual
    _ ≤ C_dual * (ε / (C_dual + 1)) := mul_le_mul_of_nonneg_left h_dist_lt.le hC_dual
    _ < (C_dual + 1) * (ε / (C_dual + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one C_dual) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Whole-sequence strict convergence in `BVSpace T d` when `uBar` is the unique global
minimizer. -/
theorem tendstoStrictBV_of_unique (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat)
    {uBar : BVSpace T d}
    (h_unique : ∀ v : BVSpace T d, IsBVMinimizer hT K F β v → v = uBar) :
    VectorIntervalBV.TendstoStrictBV (fun k ↦ (A k).iterate hT (c k)) uBar := by
  classical
  let u : ℕ → BVSpace T d := fun k ↦ (A k).iterate hT (c k)
  rw [VectorIntervalBV.tendstoStrictBV_iff_tendsto_strictDist, Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  obtain ⟨ψ, hψ_mono, hψ_bd⟩ := extraction_of_frequently_atTop
    (frequently_atTop.mpr hnot |>.and_eventually (eventually_ge_atTop 1))
  let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
  let u' : ℕ → BVSpace T d := fun k ↦ u (ψ k)
  have hu'_bdd : ∀ k : ℕ, ‖u' k‖ ≤ M₀ := fun k ↦
    norm_le_sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
      ((bvObjective_iterate_le_aux hT K F hβ.le (A (ψ k)) (c (ψ k))).trans
        (auxObjective_antitone_le hseq (hψ_bd k).2))
  obtain ⟨uLim, χ, hχ_mono, _, h_ws, _⟩ :=
    VectorIntervalBV.exists_subseq_tendstoWeakStarBV_of_bounded hT u' hu'_bdd
  obtain ⟨huLim_min, h_strict_sub⟩ :=
    isBVMinimizer_and_strict_of_weakStar_subseq hT hβ K hF_conv hF_diff h_unbdd hL
      hseq (hψ_mono.comp hχ_mono) h_ws
  rw [h_unique uLim huLim_min] at h_strict_sub
  rw [VectorIntervalBV.tendstoStrictBV_iff_tendsto_strictDist, Metric.tendsto_atTop] at h_strict_sub
  obtain ⟨N, hN⟩ := h_strict_sub ε hε
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (VectorIntervalBV.strictDist_nonneg _ _)] at hlt
  have hge : ε ≤ VectorIntervalBV.strictDist (u' (χ N)) uBar := by
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (VectorIntervalBV.strictDist_nonneg _ _)] using (hψ_bd (χ N)).1
  exact (not_le.mpr hlt) hge

/-! ### 4. Stability of observations and dual variables (`prop:estforstates`) -/

/-- Under local strong convexity of `F` around `yBar = obsOp hT K uBar` and Lipschitz continuity
of `∇F`, for every `k ≥ 1` sufficiently large (once `obsOp hT K u_k ∈ N`),
$$\lVert y_k - \bar{y} \rVert_Y + \lVert p_k - \bar{p} \rVert_{C_0} +
\bigl| \lVert p_k \rVert_{C_0} - \lVert \bar{p} \rVert_{C_0} \bigr|
\le \frac{1 + 2 L \sqrt{T} \lVert K^* \rVert}{\sqrt{\gamma_0}}\, r_j(u_k)^{1/2}.$$ -/
theorem obsOp_and_dualCurveC0_le_sqrt_primalResidual (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : Set Y} {γ₀ : ℝ} (hA2 : IsLocallyStronglyConvexAt F (obsOp hT K uBar) N γ₀)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    let yBar := obsOp hT K uBar
    let hT0_bar :=
      ((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar).1
    let pBar := dualCurveC0 hT K F uBar hT0_bar
    let c₀ := (1 + 2 * Real.sqrt T * ‖K.adjoint‖ * L) / Real.sqrt γ₀
    ∃ K₀ ≥ 1, ∀ (k : ℕ) (hk : 1 ≤ k), K₀ ≤ k →
      let u_k := (A k).iterate hT (c k)
      let y_k := obsOp hT K u_k
      let hT0_k := dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk
      let p_k := dualCurveC0 hT K F u_k hT0_k
      ‖y_k - yBar‖ + ‖p_k - pBar‖ + |‖p_k‖ - ‖pBar‖| ≤
        c₀ * Real.sqrt (primalResidual hT K F β u_k) := by
  intro yBar hT0_bar pBar c₀
  have hobs_lim := (tendsto_obsOp_and_dualCurveC0 hT hβ K hF_strict hF_diff h_unbdd hL hseq
    huBar).1
  have hev : ∀ᶠ k in atTop, obsOp hT K ((A k).iterate hT (c k)) ∈ N :=
    hobs_lim.eventually hA2.1
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev
  refine ⟨max K₁ 1, le_max_right _ _, fun k hk hk_ge ↦ ?_⟩
  intro u_k y_k hT0_k p_k
  have hyk_mem : y_k ∈ N := hK₁ k ((le_max_left K₁ 1).trans hk_ge)
  have h_sc := hA2.2.2 y_k hyk_mem
  have h_min_eq : bvMinVal hT K F β = bvObjective hT K F β uBar :=
    (bvObjective_eq_bvMinVal_of_isBVMinimizer hT K huBar).symm
  have h_res_ge : γ₀ * ‖y_k - yBar‖ ^ 2 ≤ primalResidual hT K F β u_k := by
    rw [primalResidual_def, h_min_eq, bvObjective_def, bvObjective_def]
    have h_fo :=
      (isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar
    obtain ⟨_, _, h_pair⟩ := h_fo
    have hp_le : ‖pBar‖ ≤ β :=
      norm_dualCurveC0_le_of_isBVMinimizer hβ hF_strict.convexOn hF_diff huBar
    have h_inn_nonneg :
        0 ≤ ⟪gradF F yBar, y_k - yBar⟫_ℝ + β * (‖u_k.derivMeasure‖ - ‖uBar.derivMeasure‖) := by
      have h_diff_calK : y_k - yBar =
          calK hT K (u_k.derivMeasure - uBar.derivMeasure, u_k.meanValue - uBar.meanValue) := by
        have hk_rec : y_k = calK hT K (u_k.derivMeasure, u_k.meanValue) := by
          rw [calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue]
        have hbar_rec : yBar = calK hT K (uBar.derivMeasure, uBar.meanValue) := by
          rw [calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue]
        rw [hk_rec, hbar_rec, ← map_sub]
        rfl
      have hsplit :
          calK hT K (u_k.derivMeasure - uBar.derivMeasure, u_k.meanValue - uBar.meanValue) =
          calK hT K (u_k.derivMeasure - uBar.derivMeasure, 0) +
            calK hT K (0, u_k.meanValue - uBar.meanValue) := by
        have hp : (u_k.derivMeasure - uBar.derivMeasure, u_k.meanValue - uBar.meanValue) =
            (u_k.derivMeasure - uBar.derivMeasure, (0 : EuclideanSpace ℝ (Fin d))) +
              (0, u_k.meanValue - uBar.meanValue) := by ext <;> simp
        rw [hp, map_add]
      rw [h_diff_calK, hsplit, inner_add_right, inner_gradF_calK_zero_left, hT0_bar,
        inner_zero_right, add_zero, inner_gradF_calK_zero_eq_neg_toC0Dual hT K F uBar hT0_bar,
        VectorMeasure.toC0Dual_sub, sub_apply]
      have hdual_uk : VectorMeasure.toC0Dual u_k.derivMeasure pBar ≤ β * ‖u_k.derivMeasure‖ :=
        calc VectorMeasure.toC0Dual u_k.derivMeasure pBar
            ≤ ‖VectorMeasure.toC0Dual u_k.derivMeasure‖ * ‖pBar‖ :=
              (le_abs_self _).trans ((VectorMeasure.toC0Dual u_k.derivMeasure).le_opNorm pBar)
          _ = ‖u_k.derivMeasure‖ * ‖pBar‖ := by rw [VectorMeasure.norm_toC0Dual]
          _ ≤ ‖u_k.derivMeasure‖ * β := mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
          _ = β * ‖u_k.derivMeasure‖ := mul_comm _ _
      linarith
    linarith
  have hy_bound : ‖y_k - yBar‖ ≤ Real.sqrt (primalResidual hT K F β u_k) / Real.sqrt γ₀ := by
    have h1 : ‖y_k - yBar‖ ^ 2 ≤ primalResidual hT K F β u_k / γ₀ :=
      (le_div_iff₀' hA2.2.1).mpr h_res_ge
    calc ‖y_k - yBar‖ = Real.sqrt (‖y_k - yBar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (primalResidual hT K F β u_k / γ₀) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (primalResidual hT K F β u_k) / Real.sqrt γ₀ := Real.sqrt_div' _ hA2.2.1.le
  have hp_bound : ‖p_k - pBar‖ ≤ Real.sqrt T * ‖K.adjoint‖ * L * ‖y_k - yBar‖ :=
    dualCurve_sub_norm_le hT K F hL hT0_k hT0_bar
  have h_abs : |‖p_k‖ - ‖pBar‖| ≤ ‖p_k - pBar‖ := abs_norm_sub_norm_le p_k pBar
  calc ‖y_k - yBar‖ + ‖p_k - pBar‖ + |‖p_k‖ - ‖pBar‖|
      ≤ ‖y_k - yBar‖ + 2 * ‖p_k - pBar‖ := by linarith
    _ ≤ (1 + 2 * Real.sqrt T * ‖K.adjoint‖ * L) * ‖y_k - yBar‖ := by linarith
    _ ≤ (1 + 2 * Real.sqrt T * ‖K.adjoint‖ * L) *
          (Real.sqrt (primalResidual hT K F β u_k) / Real.sqrt γ₀) :=
        mul_le_mul_of_nonneg_left hy_bound (by
          have : 0 ≤ Real.sqrt T * ‖K.adjoint‖ * L :=
            mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hL.1.le
          linarith)
    _ = c₀ * Real.sqrt (primalResidual hT K F β u_k) := by dsimp only [c₀]; ring

end SublinearConvergence

end Papers.arxiv_2106_00633

end
