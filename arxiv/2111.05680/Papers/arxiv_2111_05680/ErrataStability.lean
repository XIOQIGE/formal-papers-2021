module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Papers.arxiv_2111_05680.ErrataLower
public import Papers.arxiv_2111_05680.KojimaDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes Counterexamples: Regularity in `th:sR` and Base Term in `LGeKKT`

Formalizes concrete Euclidean counterexamples (with positive dimensions `(2, 2, 1, 1, 1, 1)`
satisfying all standing assumptions of Dai and Zhang, 2021, `arXiv:2111.05680v1`) for:

1. `\label{th:sR}` (L1289): `erratum_thsR_twice_diff_only` — mere twice differentiability of
   `f, h, g` (without `$C^2$`) invalidates `(a) \implies (b)` and `(d) \implies (c)`.
2. `\label{LGeKKT}` (L979): `erratum_LGeKKT_omits_base_H` — omitting `H(z^*)` from the linearized
   generalized equation causes failure whenever inactive inequality multipliers vanish (`G_i < 0`).
-/

public section

open Filter Set Matrix
open scoped BigOperators Topology NNReal Pointwise

namespace Papers.arxiv_2111_05680

/-! ### 1. Shared Oscillatory Problem Engine -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev PD := PrimalDual E2 E2 (Fin 1) (Fin 1) (Fin 1) (Fin 1)

private noncomputable abbrev proj {k : ℕ} (i : Fin k) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma toDual_symm_coord {k : ℕ} (L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)))
    (j : Fin k) : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm L j =
      L (EuclideanSpace.single j 1) := by
  have h := InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single j (1 : ℝ)) (y := L)
  rw [real_inner_comm] at h; simpa [EuclideanSpace.inner_single_left] using h

private lemma contDiff_top_diff2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : E) :
    DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ (fderiv ℝ f) p :=
  ⟨(hf.differentiable (by simp)).differentiableAt,
    (((hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt.fderiv_right
      (by norm_num)).differentiableAt one_ne_zero)⟩

private lemma pd_ext {a b : PD} (hx : ∀ i, a.1.1 i = b.1.1 i) (hu : ∀ i, a.1.2.1 i = b.1.2.1 i)
    (hw : ∀ i, a.1.2.2 i = b.1.2.2 i) (hy : ∀ i, a.2.1 i = b.2.1 i)
    (hμ : ∀ i, a.2.2.1 i = b.2.2.1 i) (hξ : ∀ i, a.2.2.2 i = b.2.2.2 i) : a = b :=
  Prod.ext (Prod.ext (by ext i; exact hx i) (Prod.ext (funext hu) (funext hw)))
    (Prod.ext (by ext i; exact hy i) (Prod.ext (funext hμ) (funext hξ)))

private noncomputable def mkPDLin (f : PD → PD)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hsmul : ∀ (c : ℝ) (a : PD), f (c • a) = c • f a) :
    PD →L[ℝ] PD :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := hadd, map_smul' := hsmul }

private lemma pd_abs_w (z : PD) : |z.1.2.2 0| ≤ ‖z‖ :=
  ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm z.1.2.2 0)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))

private lemma pd_abs_ξ (z : PD) : |z.2.2.2 0| ≤ ‖z‖ :=
  ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm z.2.2.2 0)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private lemma pd_dist_le {a b : PD} {r : ℝ} (hr : 0 ≤ r)
    (hx : dist a.1.1 b.1.1 ≤ r) (hu : |a.1.2.1 0 - b.1.2.1 0| ≤ r)
    (hw : |a.1.2.2 0 - b.1.2.2 0| ≤ r) (hy : dist a.2.1 b.2.1 ≤ r)
    (hμ : |a.2.2.1 0 - b.2.2.1 0| ≤ r) (hξ : |a.2.2.2 0 - b.2.2.2 0| ≤ r) : dist a b ≤ r := by
  have hpi : ∀ {f g : Fin 1 → ℝ}, |f 0 - g 0| ≤ r → dist f g ≤ r := fun h ↦
    (dist_pi_le_iff hr).2 fun i ↦ by rw [Fin.eq_zero i, Real.dist_eq]; exact h
  simp only [Prod.dist_eq]
  exact max_le (max_le hx (max_le (hpi hu) (hpi hw))) (max_le hy (max_le (hpi hμ) (hpi hξ)))

private noncomputable def osc (t : ℝ) : ℝ := if t = 0 then 0 else t ^ 4 * Real.sin t⁻¹

private noncomputable def osc' (t : ℝ) : ℝ :=
  if t = 0 then 0 else 4 * t ^ 3 * Real.sin t⁻¹ - t ^ 2 * Real.cos t⁻¹

private noncomputable def osc'' (t : ℝ) : ℝ :=
  if t = 0 then 0 else 12 * t ^ 2 * Real.sin t⁻¹ - 6 * t * Real.cos t⁻¹ - Real.sin t⁻¹

private lemma hasDerivAt_osc (t : ℝ) : HasDerivAt osc (osc' t) t := by
  by_cases ht : t = 0
  · subst ht
    have hbd : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖slope osc 0 s‖ ≤ |s| ^ 3 := by
      filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0)
      rw [slope, vsub_eq_sub, smul_eq_mul, show osc 0 = 0 by simp [osc], sub_zero,
        show s⁻¹ * (osc s - 0) = s ^ 3 * Real.sin s⁻¹ by simp [osc, hs0]; field_simp,
        Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      convert ((by fun_prop : Continuous (fun s : ℝ ↦ |s| ^ 3)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      norm_num
    simpa [osc'] using hasDerivAt_iff_tendsto_slope.2 (squeeze_zero_norm' hbd hlim)
  · have hev : osc =ᶠ[𝓝 t] fun s ↦ s ^ 4 * Real.sin s⁻¹ :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun s hs ↦ by
        simp [osc, show s ≠ 0 from hs]
    exact (((hasDerivAt_pow 4 t).mul (hasDerivAt_inv ht).sin).congr_of_eventuallyEq
      hev).congr_deriv (by simp [osc', ht]; field_simp; ring)

private lemma hasDerivAt_osc' (t : ℝ) : HasDerivAt osc' (osc'' t) t := by
  by_cases ht : t = 0
  · subst ht
    have hbd : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖slope osc' 0 s‖ ≤ 4 * |s| ^ 2 + |s| := by
      filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ≠ 0)
      rw [slope, vsub_eq_sub, smul_eq_mul, show osc' 0 = 0 by simp [osc'], sub_zero,
        show s⁻¹ * (osc' s - 0) = 4 * s ^ 2 * Real.sin s⁻¹ - s * Real.cos s⁻¹ by
          simp [osc', hs0]; field_simp, Real.norm_eq_abs]
      calc |4 * s ^ 2 * Real.sin s⁻¹ - s * Real.cos s⁻¹|
          ≤ |4 * s ^ 2 * Real.sin s⁻¹| + |s * Real.cos s⁻¹| := abs_sub _ _
        _ ≤ 4 * |s| ^ 2 + |s| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
            exact add_le_add (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
              (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have hlim : Tendsto (fun s : ℝ ↦ 4 * |s| ^ 2 + |s|) (𝓝[≠] 0) (𝓝 0) := by
      convert ((by fun_prop : Continuous (fun s : ℝ ↦ 4 * |s| ^ 2 + |s|)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      norm_num
    simpa [osc''] using hasDerivAt_iff_tendsto_slope.2 (squeeze_zero_norm' hbd hlim)
  · have hev : osc' =ᶠ[𝓝 t] fun s ↦ 4 * s ^ 3 * Real.sin s⁻¹ - s ^ 2 * Real.cos s⁻¹ :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun s hs ↦ by
        simp [osc', show s ≠ 0 from hs]
    exact ((((hasDerivAt_pow 3 t).const_mul 4).mul (hasDerivAt_inv ht).sin).sub
      ((hasDerivAt_pow 2 t).mul (hasDerivAt_inv ht).cos)).congr_of_eventuallyEq
        hev |>.congr_deriv (by simp [osc'', ht]; field_simp; ring)

private noncomputable def oscProblem (ψ : ℝ → ℝ) :
    ConstrainedMinimax E2 E2 (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  ⟨fun x y ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) -
      (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) + 2 * ψ (y 0),
    fun _ x ↦ x 0, fun _ _ ↦ -1, fun _ _ y ↦ y 1, fun _ _ _ ↦ -1⟩

private noncomputable def c_koj : PD := ((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ 1))

private noncomputable def mkOscL (c : ℝ) : PD →L[ℝ] PD :=
  mkPDLin (fun z ↦
    ((WithLp.toLp 2 ![z.1.1 0 + z.1.2.1 0, z.1.1 1], fun _ ↦ z.1.1 0, fun _ ↦ -(c * z.1.2.2 0)),
     (WithLp.toLp 2 ![-(z.2.1 0), -(z.2.1 1) + z.2.2.1 0], fun _ ↦ z.2.1 1, fun _ ↦ c * z.2.2.2 0)))
    (fun _ _ ↦ pd_ext (fun i ↦ by fin_cases i; { simp; ring }; { simp }) (fun _ ↦ rfl)
      (fun _ ↦ by simp; ring) (fun i ↦ by fin_cases i; { simp; ring }; { simp; ring })
      (fun _ ↦ rfl) (fun _ ↦ by simp; ring))
    (fun _ _ ↦ pd_ext (fun i ↦ by fin_cases i; { simp; ring }; { simp }) (fun _ ↦ rfl)
      (fun _ ↦ by simp; ring) (fun i ↦ by fin_cases i; { simp }; { simp; ring }) (fun _ ↦ rfl)
      (fun _ ↦ by simp; ring))

private noncomputable def mkOscZ (c : ℝ) : PD →L[ℝ] PD :=
  mkPDLin (fun η ↦
    ((WithLp.toLp 2 ![η.1.2.1 0, η.1.1 1], fun _ ↦ η.1.1 0 - η.1.2.1 0, fun _ ↦ -(c * η.1.2.2 0)),
     (WithLp.toLp 2 ![-(η.2.1 0), η.2.2.1 0], fun _ ↦ η.2.1 1 + η.2.2.1 0, fun _ ↦ c * η.2.2.2 0)))
    (fun _ _ ↦ pd_ext (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ by simp; ring)
      (fun _ ↦ by simp; ring) (fun i ↦ by fin_cases i; { simp; ring }; { simp })
      (fun _ ↦ by simp; ring) (fun _ ↦ by simp; ring))
    (fun _ _ ↦ pd_ext (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ by simp; ring)
      (fun _ ↦ by simp; ring) (fun i ↦ by fin_cases i <;> simp)
      (fun _ ↦ by simp; ring) (fun _ ↦ by simp; ring))

private lemma mkOscL_mkOscZ (c : ℝ) (η : PD) :
    mkOscL c (mkOscZ c η) = ((η.1.1, η.1.2.1, fun _ ↦ c ^ 2 * η.1.2.2 0),
      (η.2.1, η.2.2.1, fun _ ↦ c ^ 2 * η.2.2.2 0)) := by
  dsimp only [mkOscL, mkOscZ, mkPDLin]
  exact pd_ext (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by rw [Fin.eq_zero i]; simp)
    (fun _ ↦ by simp; ring) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by rw [Fin.eq_zero i]; simp) (fun _ ↦ by simp; ring)

private lemma mkOscZ_mkOscL (c : ℝ) (z : PD) :
    mkOscZ c (mkOscL c z) = ((z.1.1, z.1.2.1, fun _ ↦ c ^ 2 * z.1.2.2 0),
      (z.2.1, z.2.2.1, fun _ ↦ c ^ 2 * z.2.2.2 0)) := by
  dsimp only [mkOscL, mkOscZ, mkPDLin]
  exact pd_ext (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by rw [Fin.eq_zero i]; simp)
    (fun _ ↦ by simp; ring) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by rw [Fin.eq_zero i]; simp) (fun _ ↦ by simp; ring)

private noncomputable def injY0 : ℝ →L[ℝ] PD :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((0, 0, 0), (EuclideanSpace.single 0 (1 : ℝ), 0, 0))

private noncomputable def projY0 : PD →L[ℝ] ℝ :=
  (proj (k := 2) 0).comp ((ContinuousLinearMap.fst ℝ E2 ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
    (ContinuousLinearMap.snd ℝ (E2 × (Fin 1 → ℝ) × (Fin 1 → ℝ)) _))

private lemma oscProblem_Lx {ψ : ℝ → ℝ} (x y : E2) (μ lam : Fin 1 → ℝ) :
    fderiv ℝ (fun x' ↦ (oscProblem ψ).lagrangian x' y μ lam) x =
      x 0 • proj 0 + x 1 • proj 1 := by
  rw [show (fun x' ↦ (oscProblem ψ).lagrangian x' y μ lam) = fun x' ↦
      (1 / 2 : ℝ) * (x' 0) ^ 2 + (1 / 2 : ℝ) * (x' 1) ^ 2 + 0 * x' 0 + 0 * x' 1 +
        (-(1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) + 2 * ψ (y 0) + μ 0 * y 1 + lam 0) from
    funext fun x' ↦ by rw [ConstrainedMinimax.lagrangian_apply]; simp [oscProblem]; ring,
    fderiv_quad2_euclid]; ext v; simp

private lemma oscProblem_Ly {ψ ψ' : ℝ → ℝ} (hd1 : ∀ t, HasDerivAt ψ (ψ' t) t)
    (x y : E2) (μ lam : Fin 1 → ℝ) :
    fderiv ℝ (fun y' ↦ (oscProblem ψ).lagrangian x y' μ lam) y =
      (-(y 0) + 2 * ψ' (y 0)) • proj 0 + (-(y 1) + μ 0) • proj 1 := by
  have ha := (((hasFDerivAt_coord_sq_euclid (k := 2) 0 y).fun_add
    (hasFDerivAt_coord_sq_euclid (k := 2) 1 y)).const_mul (-(1 / 2 : ℝ))).fun_add
    (((hd1 (y 0)).const_mul 2).comp_hasFDerivAt y (hasFDerivAt_coord_euclid (k := 2) 0 y))
  have hb := ((hasFDerivAt_coord_euclid (k := 2) 1 y).const_mul (μ 0)).fun_add
    (hasFDerivAt_const ((1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) + lam 0) y)
  have hd : HasFDerivAt (fun y' ↦ (oscProblem ψ).lagrangian x y' μ lam)
      ((-(y 0) + 2 * ψ' (y 0)) • proj 0 + (-(y 1) + μ 0) • proj 1) y := by
    convert ha.fun_add hb using 1
    · ext y'; rw [ConstrainedMinimax.lagrangian_apply]; simp [oscProblem]; ring
    · ext v; simp; ring
  exact hd.fderiv

private lemma oscProblem_kojima_eq {ψ ψ' : ℝ → ℝ} (hd1 : ∀ t, HasDerivAt ψ (ψ' t) t)
    {z : PD} (hz : z ∈ Metric.ball (((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1)) : PD) (1 / 2)) :
    (oscProblem ψ).kojimaMap z = c_koj + mkOscL 1 z + injY0 (2 * ψ' (projY0 z)) := by
  let zStar : PD := ((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1))
  have hnorm : ‖z - zStar‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
  have hbw := (abs_lt.1 ((pd_abs_w (z - zStar)).trans_lt hnorm)).2
  have hbξ := (abs_lt.1 ((pd_abs_ξ (z - zStar)).trans_lt hnorm)).2
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, zStar] at hbw hbξ
  have hw : z.1.2.2 0 < 0 := by linarith
  have hξ : z.2.2.2 0 < 0 := by linarith
  have hpw : posPart z.1.2.2 = 0 := funext fun i ↦ by rw [Fin.eq_zero i]; simp [hw.le]
  have hnw : negPart z.1.2.2 = z.1.2.2 := funext fun i ↦ by rw [Fin.eq_zero i]; simp [hw.le]
  have hpξ : posPart z.2.2.2 = 0 := funext fun i ↦ by rw [Fin.eq_zero i]; simp [hξ.le]
  have hnξ : negPart z.2.2.2 = z.2.2.2 := funext fun i ↦ by rw [Fin.eq_zero i]; simp [hξ.le]
  rw [ConstrainedMinimax.kojimaMap_def, hpξ, hnξ, hpw, hnw, oscProblem_Lx, oscProblem_Ly hd1]
  simp_rw [show ∀ j : Fin 1, fderiv ℝ ((oscProblem ψ).upperEq j) z.1.1 = proj 0 from
    fun _ ↦ fderiv_coord_euclid 0 z.1.1]
  refine pd_ext (fun i ↦ by rw [toDual_symm_coord]; fin_cases i <;>
      simp [c_koj, mkOscL, mkPDLin, injY0, EuclideanSpace.single])
    (fun _ ↦ by simp [oscProblem, c_koj, mkOscL, mkPDLin, injY0])
    (fun i ↦ by rw [Fin.eq_zero i]; simp [oscProblem, c_koj, mkOscL, mkPDLin, injY0]; ring)
    (fun i ↦ by rw [toDual_symm_coord]; fin_cases i <;>
      simp [c_koj, mkOscL, mkPDLin, injY0, projY0, EuclideanSpace.single])
    (fun _ ↦ by simp [oscProblem, c_koj, mkOscL, mkPDLin, injY0])
    (fun j ↦ by rw [Fin.eq_zero j]; simp [oscProblem, c_koj, mkOscL, mkPDLin, injY0])

private lemma oscProblem_isStronglyRegular {ψ : ℝ → ℝ}
    (hgen0 : (oscProblem ψ).genEqMap ((0, 0, 0), (0, 0, 0)) =
      ((0, 0, fun _ ↦ 1), (0, 0, fun _ ↦ 1)))
    (hfd : fderiv ℝ (oscProblem ψ).genEqMap ((0, 0, 0), (0, 0, 0)) = mkOscL 0) :
    (oscProblem ψ).IsStronglyRegular ((0, 0, 0), (0, 0, 0)) := by
  let z'_Star : PD := ((0, 0, 0), (0, 0, 0))
  let c0 : PD := ((0, 0, fun _ ↦ 1), (0, 0, fun _ ↦ 1))
  rw [ConstrainedMinimax.isStronglyRegular_def]
  refine ⟨⟨-c0, ?_, by rw [hgen0]; simp [c0]⟩, 1 / 2, by norm_num,
    (‖mkOscZ 0‖ + 1) * (1 / 2), by positivity, ‖mkOscZ 0‖₊, mkOscZ 0, fun η hη ↦ ?_,
    (mkOscZ 0).lipschitzWith.lipschitzOnWith⟩
  · rw [mem_kktNormalCone_iff]
    exact ⟨⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, by ext _; simp [c0], by ext _; simp [c0],
      fun _ ↦ ⟨by simp [c0], by simp⟩, by ext _; simp [c0], by ext _; simp [c0],
      fun _ ↦ ⟨by simp [c0], by simp⟩⟩
  · have hη_b : ‖η‖ ≤ 1 / 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.1 hη
    have hz_b : mkOscZ 0 η ∈ Metric.closedBall z'_Star ((‖mkOscZ 0‖ + 1) * (1 / 2)) := by
      rw [Metric.mem_closedBall, show z'_Star = (0 : PD) from rfl, dist_zero_right]
      exact ((mkOscZ 0).le_opNorm η).trans
        (mul_le_mul (by linarith) hη_b (norm_nonneg η) (by positivity))
    have hL_Z : mkOscL 0 (mkOscZ 0 η) = ((η.1.1, η.1.2.1, 0), (η.2.1, η.2.2.1, 0)) := by
      rw [mkOscL_mkOscZ]; exact pd_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)
    have hsol : η ∈ ((oscProblem ψ).genEqMap z'_Star +
        fderiv ℝ (oscProblem ψ).genEqMap z'_Star (mkOscZ 0 η - z'_Star)) +ᵥ
        kktNormalCone (mkOscZ 0 η) := by
      refine ⟨η - (c0 + mkOscL 0 (mkOscZ 0 η)), ?_, ?_⟩
      · rw [mem_kktNormalCone_iff]
        refine ⟨⟨fun _ ↦ by simp [mkOscZ, mkPDLin], fun _ ↦ by simp [mkOscZ, mkPDLin]⟩,
          by ext i; simp [hL_Z, c0], by ext i; simp [hL_Z, c0],
          fun i ↦ ⟨by rw [Fin.eq_zero i]; simp [hL_Z, c0]
                      linarith [(abs_le.1 ((pd_abs_w η).trans hη_b)).2], by
            simp [mkOscZ, mkPDLin]⟩,
          by ext i; simp [hL_Z, c0], by ext i; simp [hL_Z, c0],
          fun j ↦ ⟨by rw [Fin.eq_zero j]; simp [hL_Z, c0]
                      linarith [(abs_le.1 ((pd_abs_ξ η).trans hη_b)).2], by
            simp [mkOscZ, mkPDLin]⟩⟩
      · rw [hgen0, hfd, show z'_Star = (0 : PD) from rfl, sub_zero]
        change c0 + (mkOscL 0) ((mkOscZ 0) η) + (η - (c0 + (mkOscL 0) ((mkOscZ 0) η))) = η
        abel
    refine ⟨hz_b, hsol, fun z _ hz_sol ↦ ?_⟩
    obtain ⟨ξ, hξ_kkt, hξ_eq⟩ := hz_sol
    have hξ_def : ξ = η - (c0 + mkOscL 0 z) := by
      rw [hgen0, hfd] at hξ_eq
      change (c0 + mkOscL 0 (z - 0)) +ᵥ ξ = η at hξ_eq
      rw [sub_zero, vadd_eq_add] at hξ_eq; exact eq_sub_of_add_eq' hξ_eq
    rw [mem_kktNormalCone_iff] at hξ_kkt
    have hzw : z.1.2.2 0 = 0 := (mul_eq_zero.1 (hξ_kkt.2.2.2.1 0).2).resolve_left (by
      rw [hξ_def]; simp [c0, mkOscL, mkPDLin]; linarith [(abs_le.1 ((pd_abs_w η).trans hη_b)).2])
    have hzξ : z.2.2.2 0 = 0 := (mul_eq_zero.1 (hξ_kkt.2.2.2.2.2.2 0).2).resolve_left (by
      rw [hξ_def]; simp [c0, mkOscL, mkPDLin]; linarith [(abs_le.1 ((pd_abs_ξ η).trans hη_b)).2])
    have hLz : mkOscL 0 z = ((η.1.1, η.1.2.1, 0), (η.2.1, η.2.2.1, 0)) := pd_ext
      (fun i ↦ (sub_eq_zero.1 (by
        simpa [hξ_def, c0] using congr_arg (fun v : E2 ↦ v i) hξ_kkt.2.1)).symm)
      (fun i ↦ (sub_eq_zero.1 (by simpa [hξ_def, c0] using congr_fun hξ_kkt.2.2.1 i)).symm)
      (fun _ ↦ by simp [mkOscL, mkPDLin])
      (fun i ↦ (sub_eq_zero.1 (by
        simpa [hξ_def, c0] using congr_arg (fun v : E2 ↦ v i) hξ_kkt.2.2.2.2.1)).symm)
      (fun i ↦ (sub_eq_zero.1 (by
        simpa [hξ_def, c0] using congr_fun hξ_kkt.2.2.2.2.2.1 i)).symm)
      (fun _ ↦ by simp [mkOscL, mkPDLin])
    have hZ_eq := congr_arg (mkOscZ 0) hLz; rw [mkOscZ_mkOscL] at hZ_eq
    exact pd_ext
      (fun i ↦ by simpa [mkOscZ, mkPDLin] using congr_arg (fun w : PD ↦ w.1.1 i) hZ_eq)
      (fun i ↦ by simpa [mkOscZ, mkPDLin] using congr_arg (fun w : PD ↦ w.1.2.1 i) hZ_eq)
      (fun i ↦ by rw [Fin.eq_zero i, hzw]; simp [mkOscZ, mkPDLin])
      (fun i ↦ by simpa [mkOscZ, mkPDLin] using congr_arg (fun w : PD ↦ w.2.1 i) hZ_eq)
      (fun i ↦ by simpa [mkOscZ, mkPDLin] using congr_arg (fun w : PD ↦ w.2.2.1 i) hZ_eq)
      (fun i ↦ by rw [Fin.eq_zero i, hzξ]; simp [mkOscZ, mkPDLin])

private lemma oscProblem_regularity {ψ ψ' ψ'' : ℝ → ℝ}
    (h0 : ψ 0 = 0) (h0' : ψ' 0 = 0) (h0'' : ψ'' 0 = 0)
    (hd1 : ∀ t, HasDerivAt ψ (ψ' t) t) (hd2 : ∀ t, HasDerivAt ψ' (ψ'' t) t)
    (hbd : ∀ t, |t| ≤ 1 / 4 → |2 * ψ t| ≤ (1 / 8 : ℝ) * t ^ 2) :
    let P := oscProblem ψ; let z'_Star : PD := ((0, 0, 0), (0, 0, 0))
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (P.upperEq j)) ∧
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.upperIneq i)) ∧
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : E2 × E2 ↦ P.lowerEq i p.1 p.2)) ∧
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun p : E2 × E2 ↦ P.lowerIneq j p.1 p.2)) ∧
    (∀ p : E2 × E2, DifferentiableAt ℝ (fun q : E2 × E2 ↦ P.obj q.1 q.2) p ∧
      DifferentiableAt ℝ (fderiv ℝ (fun q : E2 × E2 ↦ P.obj q.1 q.2)) p) ∧
    P.IsLocalMinimax 0 0 ∧ P.HasFullKKT 0 0 0 0 0 0 ∧ P.HasLowerJUC 0 0 0 0 ∧
    P.HasUpperJUC 0 0 0 0 0 0 ∧ P.HasPropertyA 0 0 0 0 0 0 ∧
    P.IsStronglyRegular z'_Star ∧ fderiv ℝ P.genEqMap z'_Star = mkOscL 0 := by
  let P := oscProblem ψ; let z'_Star : PD := ((0, 0, 0), (0, 0, 0))
  let p1 (i : Fin 2) : StrongDual ℝ (E2 × E2) := (proj i).comp (ContinuousLinearMap.fst ℝ E2 E2)
  let p2 (i : Fin 2) : StrongDual ℝ (E2 × E2) := (proj i).comp (ContinuousLinearMap.snd ℝ E2 E2)
  have hobj_hd : ∀ p : E2 × E2, HasFDerivAt (fun q : E2 × E2 ↦ P.obj q.1 q.2)
      (p.1 0 • p1 0 + p.1 1 • p1 1 + (-p.2 0 + 2 * ψ' (p.2 0)) • p2 0 + (-p.2 1) • p2 1) p :=
    fun p ↦ by
      have ha := (((hasFDerivAt_coord_sq_euclid (k := 2) 0 p.1).fun_add
        (hasFDerivAt_coord_sq_euclid (k := 2) 1 p.1)).const_mul (1 / 2 : ℝ)).comp p
        (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt
      have hb := (((hasFDerivAt_coord_sq_euclid (k := 2) 0 p.2).fun_add
        (hasFDerivAt_coord_sq_euclid (k := 2) 1 p.2)).const_mul (-(1 / 2 : ℝ))).comp p
        (ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt
      convert (ha.fun_add hb).fun_add
        (((hd1 (p.2 0)).const_mul 2).comp_hasFDerivAt p (p2 0).hasFDerivAt) using 1
      · ext q; simp [P, oscProblem, p2]; ring
      · ext v <;> simp [p1, p2] <;> ring
  have hobj_d2 : ∀ p : E2 × E2, DifferentiableAt ℝ (fun q : E2 × E2 ↦ P.obj q.1 q.2) p ∧
      DifferentiableAt ℝ (fderiv ℝ (fun q : E2 × E2 ↦ P.obj q.1 q.2)) p := fun p ↦ by
    refine ⟨(hobj_hd p).differentiableAt, ?_⟩
    rw [show (fderiv ℝ fun q : E2 × E2 ↦ P.obj q.1 q.2) = fun q ↦
        q.1 0 • p1 0 + q.1 1 • p1 1 + (-q.2 0 + 2 * ψ' (q.2 0)) • p2 0 + (-q.2 1) • p2 1 from
      funext fun q ↦ (hobj_hd q).fderiv]
    exact ((((p1 0).hasFDerivAt.smul_const (p1 0)).add
      ((p1 1).hasFDerivAt.smul_const (p1 1))).add
      ((((p2 0).hasFDerivAt.neg).add (((hd2 (p.2 0)).const_mul 2).comp_hasFDerivAt p
        (p2 0).hasFDerivAt)).smul_const (p2 0))).add
      ((p2 1).hasFDerivAt.neg.smul_const (p2 1)) |>.differentiableAt
  have hminimax : P.IsLocalMinimax (0 : E2) (0 : E2) := by
    rw [P.isLocalMinimax_iff]
    refine ⟨⟨fun _ ↦ rfl, fun _ ↦ by simp [P, oscProblem]⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ by simp [P, oscProblem]⟩,
      1 / 4, by norm_num, fun _ ↦ 0, fun _ _ ↦ le_rfl, tendsto_const_nhds, ?_,
      fun _ _ x _ ↦ ⟨0, ⟨⟨fun _ ↦ rfl, fun _ ↦ by simp [P, oscProblem]⟩,
        Metric.mem_closedBall_self le_rfl⟩, by
          simp only [P, oscProblem, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero, h0, mul_zero, sub_zero]
          positivity⟩⟩
    intro δ hδ y ⟨hyS, hyb⟩
    have hy1 : y 1 = 0 := (P.mem_lowerSet_iff.1 hyS).1 0
    have hy0b : |y 0| ≤ 1 / 4 := (abs_coord_le_norm_euclid y 0).trans
      ((by simpa using hyb : ‖y‖ ≤ δ).trans hδ.2)
    have hψbd := (abs_le.1 (hbd (y 0) hy0b)).2
    simp only [P, oscProblem, PiLp.zero_apply, hy1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, h0, mul_zero, sub_zero]
    nlinarith [sq_nonneg (y 0)]
  have hLy_fd2_0 : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian 0 z 0 0) y') 0 =
      ((-1 : ℝ) • proj 0).smulRight (proj 0) + ((-1 : ℝ) • proj 1).smulRight (proj 1) := by
    have h_eq : (fun y' : E2 ↦ fderiv ℝ (fun z ↦ P.lagrangian 0 z 0 0) y') =
        fun y' ↦ ((fun t ↦ -t + 2 * ψ' t) ∘ fun y : E2 ↦ y.ofLp 0) y' • proj 0 +
          (-fun y : E2 ↦ y.ofLp 1) y' • proj 1 :=
      funext fun y' ↦ by rw [oscProblem_Ly hd1]; simp
    have hd0 : HasDerivAt (fun t ↦ -t + 2 * ψ' t) (-1) 0 := by
      simpa [h0''] using (hasDerivAt_id (0 : ℝ)).neg.fun_add ((hd2 0).const_mul 2)
    have h0' := (hd0.comp_hasFDerivAt (0 : E2) (hasFDerivAt_coord_euclid (k := 2) 0 0)).smul_const
      (proj (k := 2) 0)
    have h1' := ((hasFDerivAt_coord_euclid (k := 2) 1 (0 : E2)).neg).smul_const (proj (k := 2) 1)
    rw [h_eq, (h0'.fun_add h1').fderiv]; ext u v; simp [proj]
  have hlow_kkt : P.HasLowerKKT 0 0 0 0 :=
    ⟨⟨fun _ ↦ rfl, fun _ ↦ by simp [P, oscProblem]⟩, fun _ ↦ le_rfl, fun _ ↦ by simp,
      by rw [oscProblem_Ly hd1]; simp [h0']⟩
  have hlow_juc : P.HasLowerJUC 0 0 0 0 := by
    refine ⟨hlow_kkt, ?_, by rw [P.hasLowerStrictCompl_iff]; intro _; simp [P, oscProblem], ?_⟩
    · rw [P.hasLowerLICQ_iff, show (fun i : Fin 1 ↦ fderiv ℝ (P.lowerEq i 0) 0) =
          fun _ ↦ proj 1 from funext fun _ ↦ fderiv_coord_euclid 1 0]
      exact linIndep_fin1_empty (proj_euclid_ne_zero 1) (by ext i; simp [P, oscProblem]) _
    · rw [P.hasLowerSSOSC_iff]; intro d hd hne; rw [P.mem_lowerCriticalCone_iff] at hd
      have hd1 : d 1 = 0 := by simpa [P, oscProblem, fderiv_coord_euclid] using hd.1 0
      have hd0 : d 0 ≠ 0 := fun h ↦ hne (by ext i; fin_cases i <;> [exact h; exact hd1])
      rw [hLy_fd2_0]; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        smul_eq_mul, PiLp.proj_apply]; nlinarith [sq_pos_of_ne_zero hd0]
  have hup_kkt : P.HasUpperKKT 0 0 0 0 0 0 :=
    ⟨⟨fun _ ↦ rfl, fun _ ↦ by simp [P, oscProblem]⟩, fun _ ↦ le_rfl, fun _ ↦ by simp,
      by rw [oscProblem_Lx]; simp⟩
  have hup_licq : P.HasUpperLICQ 0 := by
    rw [P.hasUpperLICQ_iff, show (fun j : Fin 1 ↦ fderiv ℝ (P.upperEq j) 0) = fun _ ↦ proj 0 from
      funext fun _ ↦ fderiv_coord_euclid 0 0]
    exact linIndep_fin1_empty (proj_euclid_ne_zero 0) (by ext i; simp [P, oscProblem]) _
  have hcross0 : P.crossBlock (P.lowerActiveFinset 0 0) 0 0 0 0 = 0 := by
    rw [P.crossBlock_def]; ext a b; rcases a with i | (i | j)
    · rw [Matrix.fromRows_apply_inl, Matrix.transpose_apply, P.crossHessian_apply,
        show (fun x' : E2 ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' 0 0) 0
          (EuclideanSpace.single i (1 : ℝ))) = fun _ ↦ (-0 + 2 * ψ' 0) *
            (EuclideanSpace.single i (1 : ℝ)) 0 + 0 * (EuclideanSpace.single i (1 : ℝ)) 1 from
          funext fun x' ↦ by dsimp only [P]; rw [oscProblem_Ly hd1]; simp]
      simp
    · simp [ConstrainedMinimax.jacobianMatrix_apply, P, oscProblem]
    · exact absurd (by simpa [P, oscProblem] using j.2) (by norm_num : ¬ (-1 : ℝ) = 0)
  have hschur : P.schurReducedHessian (P.lowerActiveFinset 0 0) 0 0 0 0 0 0 =
      Matrix.of ![![1, 0], ![0, 1]] := by
    rw [P.schurReducedHessian_def, hcross0]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.zero_apply, zero_smul, add_zero]
    exact hessianMatrix_linear2_euclid _ 1 1 0 0 (fun x' ↦ by rw [oscProblem_Lx]; simp) 0
  have hpos_schur : ∀ d : E2, d ≠ 0 →
      0 < d.ofLp ⬝ᵥ (P.schurReducedHessian (P.lowerActiveFinset 0 0) 0 0 0 0 0 0 *ᵥ d.ofLp) :=
    fun d hd ↦ by rw [hschur]; exact pos_diag2_euclid one_pos one_pos hd
  let c0 : PD := ((0, 0, fun _ ↦ 1), (0, 0, fun _ ↦ 1))
  have hgen_eq : ∀ z : PD, P.genEqMap z = c0 + mkOscL 0 z + injY0 (2 * ψ' (projY0 z)) :=
    fun z ↦ by
      rw [P.genEqMap_def, oscProblem_Lx, oscProblem_Ly hd1]
      simp_rw [show ∀ j : Fin 1, fderiv ℝ (P.upperEq j) z.1.1 = proj 0 from
          fun _ ↦ fderiv_coord_euclid 0 z.1.1,
        show ∀ i : Fin 1, fderiv ℝ (P.upperIneq i) z.1.1 = 0 from
          fun _ ↦ (hasFDerivAt_const (-1 : ℝ) z.1.1).fderiv]
      refine pd_ext (fun i ↦ by
          rw [toDual_symm_coord]
          fin_cases i <;> simp [c0, mkOscL, mkPDLin, injY0, EuclideanSpace.single])
        (fun _ ↦ by simp [P, oscProblem, c0, mkOscL, mkPDLin, injY0])
        (fun _ ↦ by simp [P, oscProblem, c0, mkOscL, mkPDLin, injY0])
        (fun i ↦ by
          rw [toDual_symm_coord]
          fin_cases i <;> simp [c0, mkOscL, mkPDLin, injY0, projY0, EuclideanSpace.single])
        (fun _ ↦ by simp [P, oscProblem, c0, mkOscL, mkPDLin, injY0])
        (fun _ ↦ by simp [P, oscProblem, c0, mkOscL, mkPDLin, injY0])
  have hgen0 : P.genEqMap z'_Star = c0 := by
    simp [hgen_eq, show z'_Star = (0 : PD) from rfl, h0']
  have hgen_fderiv : fderiv ℝ P.genEqMap z'_Star = mkOscL 0 := by
    rw [funext hgen_eq]
    have hproj0 : projY0 z'_Star = 0 := by simp [z'_Star, projY0]
    have hdψ : HasDerivAt (fun t ↦ 2 * ψ' t) (2 * ψ'' 0) (projY0 z'_Star) := by
      rw [hproj0]; simpa using (hd2 0).const_mul 2
    have hdψ_f : HasFDerivAt (fun z : PD ↦ 2 * ψ' (projY0 z)) (0 : PD →L[ℝ] ℝ) z'_Star :=
      (hdψ.comp_hasFDerivAt z'_Star projY0.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [h0''])
    have hdR : HasFDerivAt (fun z : PD ↦ injY0 (2 * ψ' (projY0 z))) (0 : PD →L[ℝ] PD) z'_Star :=
      (injY0.hasFDerivAt.comp z'_Star hdψ_f).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hd_all : HasFDerivAt (fun x ↦ c0 + (mkOscL 0) x + injY0 (2 * ψ' (projY0 x)))
        (mkOscL 0) z'_Star :=
      (((hasFDerivAt_const c0 z'_Star).add (mkOscL 0).hasFDerivAt).add hdR).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    exact hd_all.fderiv
  exact ⟨fun _ ↦ (proj 0).contDiff, fun _ ↦ contDiff_const, fun _ ↦ contDiff_proj_snd_euclid 1,
    fun _ ↦ contDiff_const, hobj_d2, hminimax, ⟨hup_kkt, hlow_kkt⟩, hlow_juc,
    ⟨hup_kkt, hup_licq, by rw [P.hasUpperStrictCompl_iff]; intro i hi; simp [P, oscProblem] at hi,
      hlow_juc, fun d _ hd ↦ hpos_schur d hd⟩,
    ⟨hup_kkt, hup_licq, hlow_juc, fun d _ hd ↦ hpos_schur d hd⟩,
    oscProblem_isStronglyRegular hgen0 hgen_fderiv, hgen_fderiv⟩

/-! ### 2. Erratum 4: Mere Twice Differentiability in `\label{th:sR}` (L1289) -/

private noncomputable def oscA (k : ℕ) : ℝ :=
  (3 * Real.pi / 2 + ((k + 2 : ℕ) : ℝ) * (2 * Real.pi))⁻¹

private noncomputable def oscB (k : ℕ) : ℝ :=
  (Real.pi / 2 + ((k + 2 : ℕ) : ℝ) * (2 * Real.pi))⁻¹

private noncomputable def oscZ (t : ℝ) : PD :=
  ((0, 0, fun _ ↦ -1), (WithLp.toLp 2 ![t, 0], 0, fun _ ↦ -1))

private lemma oscA_pos (k : ℕ) : 0 < oscA k := inv_pos.2 (by positivity)

private lemma oscAB_lt (k : ℕ) : oscA k < oscB k :=
  inv_strictAnti₀ (by positivity) (by linarith [Real.pi_pos])

private lemma oscB_lt12 (k : ℕ) : oscB k < 1 / 12 := by
  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  dsimp [oscB]; rw [show (1 / 12 : ℝ) = (12 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ (by norm_num) (by nlinarith [Real.pi_gt_three])

private lemma oscB_lim : Tendsto oscB atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).atTop_mul_const
      (by positivity)))

private lemma oscZ_dist {t : ℝ} (ht : 0 ≤ t) :
    dist (oscZ t) (((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1)) : PD) ≤ t :=
  pd_dist_le ht (by simp [oscZ, ht]) (by simp [oscZ, ht]) (by simp [oscZ, ht])
    (by rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [oscZ, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg ht])
    (by simp [oscZ, ht]) (by simp [oscZ, ht])

private lemma osc_sin_a (k : ℕ) : Real.sin (oscA k)⁻¹ = -1 := by
  dsimp [oscA]; rw [inv_inv, Real.sin_add_nat_mul_two_pi,
    show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi]

private lemma osc_cos_a (k : ℕ) : Real.cos (oscA k)⁻¹ = 0 := by
  dsimp [oscA]; rw [inv_inv, Real.cos_add_nat_mul_two_pi,
    show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
    Real.sin_pi, neg_zero]

private lemma osc_sin_b (k : ℕ) : Real.sin (oscB k)⁻¹ = 1 := by
  dsimp [oscB]; rw [inv_inv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

private lemma osc_cos_b (k : ℕ) : Real.cos (oscB k)⁻¹ = 0 := by
  dsimp [oscB]; rw [inv_inv, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]

private lemma osc_phi''_a (k : ℕ) : 0 < -1 + 2 * osc'' (oscA k) := by
  have halt := (oscAB_lt k).trans (oscB_lt12 k)
  rw [show osc'' (oscA k) = 1 - 12 * (oscA k) ^ 2 by
    simp [osc'', (oscA_pos k).ne', osc_sin_a k, osc_cos_a k]; ring]
  nlinarith [(oscA_pos k).le, halt]

private lemma osc_phi''_b (k : ℕ) : -1 + 2 * osc'' (oscB k) < 0 := by
  have hblt := oscB_lt12 k
  rw [show osc'' (oscB k) = 12 * (oscB k) ^ 2 - 1 by
    simp [osc'', ((oscA_pos k).trans (oscAB_lt k)).ne', osc_sin_b k, osc_cos_b k]]
  nlinarith [((oscA_pos k).trans (oscAB_lt k)).le, hblt]

private lemma oscProblem_kojima_not_max :
    ¬ VariationalAnalysis.HasMaximalRankClarkeJacobian (oscProblem osc).kojimaMap
      (((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1)) : PD) := by
  let zStar : PD := ((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1))
  change ¬ VariationalAnalysis.HasMaximalRankClarkeJacobian (oscProblem osc).kojimaMap zStar
  have hex_c : ∀ k, ∃ c ∈ Icc (oscA k) (oscB k), -1 + 2 * osc'' c = 0 := fun k ↦ by
    have hcont : ContinuousOn (fun t ↦ -1 + 2 * osc'' t) (Icc (oscA k) (oscB k)) := by
      have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc (oscA k) (oscB k)) :=
        continuousOn_inv₀.mono fun t ht ↦ ((oscA_pos k).trans_le ht.1).ne'
      refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.congr
        (f := fun t : ℝ ↦ 12 * t ^ 2 * Real.sin t⁻¹ - 6 * t * Real.cos t⁻¹ - Real.sin t⁻¹)
        ((((continuousOn_const.mul (continuousOn_pow 2)).mul
          (Real.continuous_sin.comp_continuousOn hinv)).sub ((continuousOn_const.mul
            continuousOn_id).mul (Real.continuous_cos.comp_continuousOn hinv))).sub
          (Real.continuous_sin.comp_continuousOn hinv)) fun t ht ↦ ?_))
      simp [osc'', ((oscA_pos k).trans_le ht.1).ne']
    exact intermediate_value_Icc' (oscAB_lt k).le hcont
      ⟨(osc_phi''_b k).le, (osc_phi''_a k).le⟩
  choose c hc_icc hc_eq using hex_c
  let M0 : PD →L[ℝ] PD := mkOscL 1 + injY0.comp projY0
  have hzk_ball : ∀ k, oscZ (c k) ∈ Metric.ball zStar (1 / 2) := fun k ↦ Metric.mem_ball.2
    ((oscZ_dist ((oscA_pos k).trans_le (hc_icc k).1).le).trans_lt
      ((hc_icc k).2.trans_lt ((oscB_lt12 k).trans (by norm_num))))
  have hzk_lim : Tendsto (fun k ↦ oscZ (c k)) atTop (𝓝 zStar) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ oscZ_dist ((oscA_pos k).trans_le (hc_icc k).1).le) (squeeze_zero
        (fun k ↦ ((oscA_pos k).trans_le (hc_icc k).1).le) (fun k ↦ (hc_icc k).2) oscB_lim))
  have hzk_fd : ∀ k, HasFDerivAt (oscProblem osc).kojimaMap M0 (oscZ (c k)) := fun k ↦ by
    have hc2 : 2 * osc'' (c k) = 1 := by linarith [hc_eq k]
    have hproj : projY0 (oscZ (c k)) = c k := by simp [projY0, oscZ]
    have h2 : HasDerivAt (fun t ↦ 2 * osc' t) 1 (projY0 (oscZ (c k))) := by
      rw [hproj]; simpa [hc2] using (hasDerivAt_osc' (c k)).const_mul 2
    have h2f : HasFDerivAt (fun w : PD ↦ 2 * osc' (projY0 w)) projY0 (oscZ (c k)) :=
      (h2.comp_hasFDerivAt (oscZ (c k)) projY0.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hdR : HasFDerivAt (fun w : PD ↦ injY0 (2 * osc' (projY0 w))) (injY0.comp projY0)
        (oscZ (c k)) :=
      injY0.hasFDerivAt.comp (oscZ (c k)) h2f
    exact (((hasFDerivAt_const c_koj (oscZ (c k))).add (mkOscL 1).hasFDerivAt).add
      hdR).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (hzk_ball k)) fun _ hw ↦ oscProblem_kojima_eq
          hasDerivAt_osc hw) |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [M0])
  have hM0_cj := VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _
    ⟨fun k ↦ oscZ (c k), hzk_lim, fun k ↦ (hzk_fd k).differentiableAt,
      tendsto_const_nhds.congr fun k ↦ (hzk_fd k).fderiv.symm⟩
  intro hmax; let v0 : PD := ((0, 0, 0), (EuclideanSpace.single 0 (1 : ℝ), 0, 0))
  have hv0_ker : M0 v0 = 0 := by
    dsimp only [M0, mkOscL, mkPDLin, injY0, projY0, v0]
    exact pd_ext (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun i ↦ by fin_cases i <;> simp [EuclideanSpace.single])
      (fun _ ↦ by simp [EuclideanSpace.single]) (fun _ ↦ by simp)
  have hv0_eq : v0 = 0 := (hmax M0 hM0_cj).1 (hv0_ker.trans (map_zero M0).symm)
  have : (1 : ℝ) = 0 := by
    simpa [v0, EuclideanSpace.single] using congr_arg (fun w : PD ↦ w.2.1 0) hv0_eq
  norm_num at this

private lemma oscProblem_kojima_not_homeo :
    ¬ IsLocalLipschitzHomeoAt (oscProblem osc).kojimaMap
      (((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1)) : PD) := by
  let zStar : PD := ((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1))
  change ¬ IsLocalLipschitzHomeoAt (oscProblem osc).kojimaMap zStar
  rintro ⟨r, hr, _, _, _, _, _, _, hinj, _⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (oscB_lim.eventually (Iio_mem_nhds
    (lt_min hr (by norm_num : (0 : ℝ) < 1 / 12))))
  let φ₁ : ℝ → ℝ := fun t ↦ -t + 2 * osc' t
  have hφ_ab : φ₁ (oscB k) < φ₁ (oscA k) := by
    have ha0 := (oscA_pos k).ne'; have hb0 := ((oscA_pos k).trans (oscAB_lt k)).ne'
    have hφa : φ₁ (oscA k) = -(oscA k) - 8 * (oscA k) ^ 3 := by
      simp [φ₁, osc', ha0, osc_sin_a k, osc_cos_a k]; ring
    have hφb : φ₁ (oscB k) = -(oscB k) + 8 * (oscB k) ^ 3 := by
      simp [φ₁, osc', hb0, osc_sin_b k, osc_cos_b k]; ring
    have hba_eq : oscB k - oscA k = Real.pi * oscA k * oscB k := by
      have h1 : (oscA k)⁻¹ - (oscB k)⁻¹ = Real.pi := by
        dsimp [oscA, oscB]; rw [inv_inv, inv_inv]; ring
      have h2 : oscB k - oscA k = ((oscA k)⁻¹ - (oscB k)⁻¹) * oscA k * oscB k := by field_simp
      rw [h2, h1]
    have h2a_gt_b : oscB k < 2 * oscA k := (inv_lt_inv₀
        (mul_pos two_pos (oscA_pos k)) ((oscA_pos k).trans (oscAB_lt k))).1 (by
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hC : 4 * Real.pi ≤ ((k + 2 : ℕ) : ℝ) * (2 * Real.pi) := by
        calc 4 * Real.pi = 2 * (2 * Real.pi) := by ring
          _ ≤ ((k + 2 : ℕ) : ℝ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hk2 (by positivity)
      rw [mul_inv]; dsimp [oscA, oscB]; rw [inv_inv, inv_inv]; linarith [Real.pi_pos, hC])
    have hpos_b : 0 < oscB k := (oscA_pos k).trans (oscAB_lt k)
    have hgap : (3 / 2 : ℝ) * (oscB k) ^ 2 < oscB k - oscA k := by
      rw [hba_eq]
      have h1 : Real.pi * (oscB k / 2 * oscB k) < Real.pi * (oscA k * oscB k) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith) hpos_b) Real.pi_pos
      have h2 : (3 / 2 : ℝ) * (oscB k) ^ 2 < Real.pi * (oscB k / 2 * oscB k) := by
        calc (3 / 2 : ℝ) * (oscB k) ^ 2 < (Real.pi / 2) * (oscB k) ^ 2 :=
              mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three]) (sq_pos_of_pos hpos_b)
          _ = Real.pi * (oscB k / 2 * oscB k) := by ring
      exact h2.trans (h1.trans_eq (by ring))
    have h1 : (oscA k) ^ 3 < (oscB k) ^ 3 :=
      pow_lt_pow_left₀ (oscAB_lt k) (oscA_pos k).le (by norm_num)
    have hb_lt12' : oscB k < 1 / 12 := (hk k le_rfl).trans_le (min_le_right _ _)
    have hsum3 : 8 * (oscB k) ^ 3 + 8 * (oscA k) ^ 3 < (3 / 2 : ℝ) * (oscB k) ^ 2 :=
      calc 8 * (oscB k) ^ 3 + 8 * (oscA k) ^ 3
          < 16 * (oscB k) ^ 3 := by linarith
        _ = 16 * oscB k * (oscB k) ^ 2 := by ring
        _ < 16 * (1 / 12) * (oscB k) ^ 2 :=
            mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hpos_b)
        _ ≤ (3 / 2 : ℝ) * (oscB k) ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith [hφa, hφb, hgap, hsum3]
  have hslope_pos : ∃ t₂ ∈ Ioo (oscA k) (oscB k), φ₁ (oscA k) < φ₁ t₂ := by
    have hsl := (hasDerivAt_iff_tendsto_slope.1 ((hasDerivAt_id (oscA k)).neg.fun_add
      ((hasDerivAt_osc' (oscA k)).const_mul 2))).mono_left
      (nhdsWithin_mono (oscA k) (s := Set.Ioi (oscA k)) fun _ h ↦ ne_of_gt h)
    have hgt : ∀ᶠ t in 𝓝[Set.Ioi (oscA k)] (oscA k), oscA k < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t in 𝓝[Set.Ioi (oscA k)] (oscA k), t < oscB k :=
      nhdsWithin_le_nhds (Iio_mem_nhds (oscAB_lt k))
    obtain ⟨t₂, ⟨ht₂_gt, ht₂_lt⟩, hsl_pos⟩ :=
      ((hgt.and hlt).and (hsl.eventually (Ioi_mem_nhds (osc_phi''_a k)))).exists
    have hmul := mul_pos (sub_pos.2 ht₂_gt) hsl_pos
    rw [slope, vsub_eq_sub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (sub_pos.2 ht₂_gt).ne',
      one_mul, sub_pos] at hmul
    exact ⟨t₂, ⟨ht₂_gt, ht₂_lt⟩, hmul⟩
  obtain ⟨t₂, ⟨ht₂_gt, ht₂_lt⟩, hφ_t₂⟩ := hslope_pos
  have hφ_cont : Continuous φ₁ := continuous_neg.add (continuous_const.mul
    (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_osc' t).continuousAt))
  obtain ⟨s, ⟨hs_ge, hs_le⟩, hs_eq⟩ := intermediate_value_Icc' ht₂_lt.le hφ_cont.continuousOn
    ⟨hφ_ab.le, hφ_t₂.le⟩
  have hmem : ∀ {t : ℝ}, 0 < t → t ≤ oscB k →
      oscZ t ∈ Metric.ball zStar r ∩ Metric.ball zStar (1 / 2) := fun {t} ht0 htb ↦
    ⟨Metric.mem_ball.2 ((oscZ_dist ht0.le).trans_lt
        ((htb.trans_lt (hk k le_rfl)).trans_le (min_le_left _ _))),
      Metric.mem_ball.2 ((oscZ_dist ht0.le).trans_lt
        (((htb.trans_lt (hk k le_rfl)).trans_le (min_le_right _ _)).trans (by norm_num)))⟩
  have hz₁ := hmem (oscA_pos k) (oscAB_lt k).le
  have hz₂ := hmem ((oscA_pos k).trans (ht₂_gt.trans_le hs_ge)) hs_le
  have hL_pt : ∀ t, mkOscL 1 (oscZ t) =
      ((0, 0, fun _ ↦ 1), (WithLp.toLp 2 ![-t, 0], 0, fun _ ↦ -1)) := fun t ↦ by
    dsimp only [mkOscL, mkPDLin, oscZ]
    exact pd_ext (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ rfl) (fun _ ↦ by simp)
      (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ rfl) (fun _ ↦ by simp)
  have hkoj_pt : ∀ t, c_koj + mkOscL 1 (oscZ t) + injY0 (2 * osc' (projY0 (oscZ t))) =
      ((0, 0, fun _ ↦ 0), (WithLp.toLp 2 ![φ₁ t, 0], 0, fun _ ↦ 0)) := fun t ↦ by
    rw [hL_pt]
    exact pd_ext (fun i ↦ by fin_cases i <;> simp [c_koj, injY0])
      (fun _ ↦ by simp [c_koj, injY0]) (fun _ ↦ by simp [c_koj, injY0])
      (fun i ↦ by fin_cases i <;> simp [c_koj, injY0, projY0, oscZ, φ₁,
        EuclideanSpace.single]) (fun _ ↦ by simp [c_koj, injY0]) (fun _ ↦ by simp [c_koj, injY0])
  have hkoj_eq' : (oscProblem osc).kojimaMap (oscZ (oscA k)) =
      (oscProblem osc).kojimaMap (oscZ s) := by
    rw [oscProblem_kojima_eq hasDerivAt_osc hz₁.2, oscProblem_kojima_eq hasDerivAt_osc hz₂.2,
      hkoj_pt, hkoj_pt, hs_eq]
  have h0 := congr_arg (fun w : PD ↦ w.2.1 0) (hinj hz₁.1 hz₂.1 hkoj_eq')
  have h0' : oscA k = s := by simpa [oscZ] using h0
  exact (ht₂_gt.trans_le hs_ge).ne h0'

/-- Counterexample to `\label{th:sR}` (L1289) under mere twice differentiability of `f, h, g`
(instead of `C^2` regularity): on a `(2, 2, 1, 1, 1, 1)` minimax problem with `C^∞` `H, G` and
everywhere twice differentiable `f, h, g`, Property A (`(a)`), strong regularity (`(d)`), and
local Lipschitz continuity of the Kojima map `F` hold at `z*`, yet BOTH `(b)` (maximal-rank
Clarke generalized Jacobian) AND `(c)` (local bi-Lipschitz homeomorphism) fail. -/
theorem erratum_thsR_twice_diff_only :
    ∃ (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (uStar vStar : Fin 1 → ℝ)
      (yStar : EuclideanSpace ℝ (Fin 2)) (μStar lamStar : Fin 1 → ℝ),
      (∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ (fun q ↦ P.obj q.1 q.2) p ∧
        DifferentiableAt ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ P.obj q.1 q.2)) p) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (P.upperEq j)) ∧ (∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.upperIneq i)) ∧
      (∀ i p, DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ P.lowerEq i q.1 q.2) p ∧ DifferentiableAt ℝ
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          P.lowerEq i q.1 q.2)) p) ∧
      (∀ j p, DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ P.lowerIneq j q.1 q.2) p ∧ DifferentiableAt ℝ
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          P.lowerIneq j q.1 q.2)) p) ∧
      P.IsLocalMinimax xStar yStar ∧ P.HasFullKKT xStar uStar vStar yStar μStar lamStar ∧
      P.HasLowerJUC xStar yStar μStar lamStar ∧
      P.HasUpperJUC xStar uStar vStar yStar μStar lamStar ∧
      P.HasPropertyA xStar uStar vStar yStar μStar lamStar ∧
      let z'_Star : PrimalDual (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (Fin 1) (Fin 1) (Fin 1) (Fin 1) := ((xStar, uStar, vStar), (yStar, μStar, lamStar))
      let zStar : PrimalDual (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
        ((xStar, uStar, fun i ↦ vStar i + P.upperIneq i xStar),
         (yStar, μStar, fun j ↦ lamStar j + P.lowerIneq j xStar yStar))
      P.IsStronglyRegular z'_Star ∧ VariationalAnalysis.LocallyLipschitzAt P.kojimaMap zStar ∧
      ¬ VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap zStar ∧
      ¬ IsLocalLipschitzHomeoAt P.kojimaMap zStar := by
  let P := oscProblem osc; let xStar : E2 := 0; let yStar : E2 := 0
  let uStar : Fin 1 → ℝ := 0; let vStar : Fin 1 → ℝ := 0
  let μStar : Fin 1 → ℝ := 0; let lamStar : Fin 1 → ℝ := 0
  let zStar : PD := ((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1))
  have hosc_bd : ∀ t : ℝ, |t| ≤ 1 / 4 → |2 * osc t| ≤ (1 / 8 : ℝ) * t ^ 2 := fun t ht ↦ by
    by_cases h0 : t = 0
    · simp [osc, h0]
    · rw [show osc t = t ^ 4 * Real.sin t⁻¹ by simp [osc, h0],
        show |2 * (t ^ 4 * Real.sin t⁻¹)| = 2 * t ^ 2 * t ^ 2 * |Real.sin t⁻¹| by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow,
            show |t| ^ 4 = (t ^ 2) ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]]
          ring]
      have htsq : t ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs t, abs_nonneg t]
      calc 2 * t ^ 2 * t ^ 2 * |Real.sin t⁻¹| ≤ 2 * (1 / 16) * t ^ 2 * 1 := by
            gcongr; exact Real.abs_sin_le_one _
        _ = (1 / 8 : ℝ) * t ^ 2 := by ring
  obtain ⟨hH_cd, hG_cd, hh_cd, hg_cd, hobj_d2, hminimax, hkkt, hlow_juc, hup_juc, hpropA,
    hsreg, _⟩ := oscProblem_regularity (by simp [osc]) (by simp [osc']) (by simp [osc''])
      hasDerivAt_osc hasDerivAt_osc' hosc_bd
  have hosc''_bd : ∀ t : ℝ, |t| ≤ 1 → |osc'' t| ≤ 19 := fun t ht ↦ by
    by_cases h0 : t = 0
    · simp [osc'', h0]
    · simp only [osc'', h0, ↓reduceIte]
      have h1 : |12 * t ^ 2 * Real.sin t⁻¹| ≤ 12 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
        nlinarith [Real.abs_sin_le_one t⁻¹, abs_nonneg t]
      have h2 : |6 * t * Real.cos t⁻¹| ≤ 6 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        nlinarith [Real.abs_cos_le_one t⁻¹, abs_nonneg t]
      linarith [abs_sub (12 * t ^ 2 * Real.sin t⁻¹ - 6 * t * Real.cos t⁻¹) (Real.sin t⁻¹),
        abs_sub (12 * t ^ 2 * Real.sin t⁻¹) (6 * t * Real.cos t⁻¹), Real.abs_sin_le_one t⁻¹]
  have hkoj_lip : VariationalAnalysis.LocallyLipschitzAt P.kojimaMap zStar := by
    have hosc'_lip : LipschitzOnWith 19 osc' (Metric.ball (0 : ℝ) 1) :=
      (convex_ball (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ (hasDerivAt_osc' t).differentiableAt) fun t ht ↦ by
          rw [(hasDerivAt_osc' t).deriv]
          have hlt1 : |t| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 ht).le
          exact NNReal.coe_le_coe.1 (by simpa [coe_nnNorm, Real.norm_eq_abs] using hosc''_bd t hlt1)
    have haff : VariationalAnalysis.LocallyLipschitzAt (fun w : PD ↦ c_koj + mkOscL 1 w) zStar :=
      ((hasStrictFDerivAt_const c_koj zStar).add (mkOscL 1).hasStrictFDerivAt).locallyLipschitzAt
    have hosc_loc := (hosc'_lip.locallyLipschitzAt (x := projY0 zStar) (by
      rw [show projY0 zStar = 0 by simp [zStar, projY0]]
      exact Metric.ball_mem_nhds (0 : ℝ) one_pos)).smul 2
    exact (haff.add ((injY0.lipschitzWith.locallyLipschitzAt _).comp (hosc_loc.comp
      (projY0.lipschitzWith.locallyLipschitzAt zStar)))).congr (Filter.eventually_of_mem
        (Metric.ball_mem_nhds zStar (by norm_num)) fun w hw ↦
          (oscProblem_kojima_eq hasDerivAt_osc hw).symm)
  have hzStar_eq : zStar = ((xStar, uStar, fun i ↦ vStar i + P.upperIneq i xStar),
      (yStar, μStar, fun j ↦ lamStar j + P.lowerIneq j xStar yStar)) :=
    pd_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp [P, oscProblem, zStar, vStar])
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp [P, oscProblem, zStar, lamStar])
  exact ⟨P, xStar, uStar, vStar, yStar, μStar, lamStar, hobj_d2, hH_cd, hG_cd,
    fun i ↦ contDiff_top_diff2 (hh_cd i), fun j ↦ contDiff_top_diff2 (hg_cd j), hminimax, hkkt,
    hlow_juc, hup_juc, hpropA, hsreg, hzStar_eq ▸ hkoj_lip,
    hzStar_eq ▸ oscProblem_kojima_not_max, hzStar_eq ▸ oscProblem_kojima_not_homeo⟩

/-! ### 3. Erratum 5: Omission of Base Term `H(z*)` in `\label{LGeKKT}` (L979) -/

/-- Counterexample to `\label{LGeKKT}` (L979): on a `C^∞` constrained minimax problem with
positive dimensions `(2, 2, 1, 1, 1, 1)` satisfying `IsLocalMinimax`, `HasFullKKT`,
`HasLowerJUC`, `HasUpperJUC`, `HasPropertyA`, `IsStronglyRegular` (with base term `H(z*)`),
and `IsLocalLipschitzHomeoAt`, for every `δ > 0` there is a perturbation `η ∈ closedBall 0 δ`
for which the literal inclusion `\label{LGeKKT}` without `H(z*)` has NO solution `z`. -/
theorem erratum_LGeKKT_omits_base_H :
    ∃ (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (uStar vStar : Fin 1 → ℝ)
      (yStar : EuclideanSpace ℝ (Fin 2)) (μStar lamStar : Fin 1 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ P.obj p.1 p.2) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (P.upperEq j)) ∧ (∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.upperIneq i)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ P.lowerEq i p.1 p.2)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ P.lowerIneq j p.1 p.2)) ∧
      P.IsLocalMinimax xStar yStar ∧ P.HasFullKKT xStar uStar vStar yStar μStar lamStar ∧
      P.HasLowerJUC xStar yStar μStar lamStar ∧
      P.HasUpperJUC xStar uStar vStar yStar μStar lamStar ∧
      P.HasPropertyA xStar uStar vStar yStar μStar lamStar ∧
      let z'_Star : PrimalDual (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (Fin 1) (Fin 1) (Fin 1) (Fin 1) := ((xStar, uStar, vStar), (yStar, μStar, lamStar))
      let zStar : PrimalDual (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
        ((xStar, uStar, fun i ↦ vStar i + P.upperIneq i xStar),
         (yStar, μStar, fun j ↦ lamStar j + P.lowerIneq j xStar yStar))
      P.IsStronglyRegular z'_Star ∧ IsLocalLipschitzHomeoAt P.kojimaMap zStar ∧
      ∀ δ > (0 : ℝ), ∃ η ∈ Metric.closedBall (0 : PrimalDual (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1) (Fin 1) (Fin 1)) δ,
        ∀ z, η ∉ (fderiv ℝ P.genEqMap z'_Star (z - z'_Star)) +ᵥ kktNormalCone z := by
  let P := oscProblem (fun _ ↦ 0); let xStar : E2 := 0; let yStar : E2 := 0
  let uStar : Fin 1 → ℝ := 0; let vStar : Fin 1 → ℝ := 0
  let μStar : Fin 1 → ℝ := 0; let lamStar : Fin 1 → ℝ := 0
  let z'_Star : PD := ((xStar, uStar, vStar), (yStar, μStar, lamStar))
  let zStar : PD := ((0, 0, fun _ ↦ -1), (0, 0, fun _ ↦ -1))
  have hobj_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : E2 × E2 ↦ P.obj p.1 p.2) :=
    ((contDiff_const.mul (((contDiff_proj_fst_euclid 0).pow 2).add ((contDiff_proj_fst_euclid
      1).pow 2))).sub (contDiff_const.mul (((contDiff_proj_snd_euclid 0).pow 2).add
      ((contDiff_proj_snd_euclid 1).pow 2)))).add contDiff_const
  obtain ⟨hH_cd, hG_cd, hh_cd, hg_cd, _, hminimax, hkkt, hlow_juc, hup_juc, hpropA,
    hsreg, hfd_gen⟩ := oscProblem_regularity rfl rfl rfl (fun t ↦ hasDerivAt_const t (0 : ℝ))
      (fun t ↦ hasDerivAt_const t (0 : ℝ))
      (fun t _ ↦ show |(2 : ℝ) * 0| ≤ (1 / 8 : ℝ) * t ^ 2 by rw [mul_zero, abs_zero]; positivity)
  have hkoj_ball : ∀ z ∈ Metric.ball zStar (1 / 2), P.kojimaMap z = c_koj + mkOscL 1 z :=
    fun z hz ↦ by simpa [injY0] using oscProblem_kojima_eq (fun t ↦ hasDerivAt_const t (0 : ℝ)) hz
  let H_aff : PD → PD := fun η ↦ zStar + mkOscZ 1 η
  let r' : ℝ := 1 / (2 * (‖mkOscZ 1‖ + 1))
  have hr' : 0 < r' := by positivity
  have hH_mem : ∀ η ∈ Metric.ball (0 : PD) r', H_aff η ∈ Metric.ball zStar (1 / 2) := fun η hη ↦ by
    have hηn : ‖η‖ < r' := by simpa [dist_zero_right] using Metric.mem_ball.1 hη
    rw [Metric.mem_ball, dist_eq_norm, show H_aff η - zStar = mkOscZ 1 η by simp [H_aff]]
    calc ‖mkOscZ 1 η‖ ≤ ‖mkOscZ 1‖ * ‖η‖ := (mkOscZ 1).le_opNorm η
      _ < (‖mkOscZ 1‖ + 1) * r' := mul_lt_mul' (by linarith) hηn (norm_nonneg η) (by positivity)
      _ = 1 / 2 := by dsimp [r']; field_simp
  have hH_right : ∀ η ∈ Metric.ball (0 : PD) r', P.kojimaMap (H_aff η) = η := fun η hη ↦ by
    rw [hkoj_ball _ (hH_mem η hη)]; simp only [H_aff, map_add]; rw [mkOscL_mkOscZ]
    dsimp only [c_koj, mkOscL, zStar, mkPDLin]
    exact pd_ext (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ by simp)
      (fun i ↦ by rw [Fin.eq_zero i]; simp) (fun i ↦ by fin_cases i <;> simp)
      (fun _ ↦ by simp) (fun i ↦ by rw [Fin.eq_zero i]; simp)
  have hH_left : ∀ z ∈ Metric.ball zStar (1 / 2), H_aff (P.kojimaMap z) = z := fun z hz ↦ by
    rw [hkoj_ball z hz]; simp only [H_aff, map_add]; rw [mkOscZ_mkOscL]
    dsimp only [c_koj, mkOscZ, zStar, mkPDLin]
    exact pd_ext (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ by simp)
      (fun i ↦ by rw [Fin.eq_zero i]; simp) (fun i ↦ by fin_cases i <;> simp)
      (fun _ ↦ by simp) (fun i ↦ by rw [Fin.eq_zero i]; simp)
  have hkoj0 : P.kojimaMap zStar = 0 := by
    simpa [H_aff] using hH_right 0 (Metric.mem_ball_self hr')
  have hhomeo : IsLocalLipschitzHomeoAt P.kojimaMap zStar := by
    rw [isLocalLipschitzHomeoAt_def, hkoj0]
    refine ⟨1 / 2, by norm_num, r', hr', H_aff, ‖mkOscL 1‖₊, ‖mkOscZ 1‖₊,
      fun η hη ↦ ⟨H_aff η, hH_mem η hη, hH_right η hη⟩,
      fun z₁ hz₁ z₂ hz₂ hfeq ↦ by rw [← hH_left z₁ hz₁, ← hH_left z₂ hz₂, hfeq],
      lipschitzOnWith_iff_dist_le_mul.2 (fun z₁ hz₁ z₂ hz₂ ↦ by
        rw [hkoj_ball z₁ hz₁, hkoj_ball z₂ hz₂, dist_add_left]
        exact (mkOscL 1).lipschitzWith.dist_le_mul _ _),
      fun η hη ↦ ⟨hH_mem η hη, hH_right η hη⟩, fun z hz _ ↦ hH_left z hz,
      lipschitzOnWith_iff_dist_le_mul.2 (fun η₁ _ η₂ _ ↦ by
        rw [show H_aff η₁ = zStar + mkOscZ 1 η₁ from rfl,
          show H_aff η₂ = zStar + mkOscZ 1 η₂ from rfl, dist_add_left]
        exact (mkOscZ 1).lipschitzWith.dist_le_mul η₁ η₂)⟩
  have hzStar_eq : zStar = ((xStar, uStar, fun i ↦ vStar i + P.upperIneq i xStar),
      (yStar, μStar, fun j ↦ lamStar j + P.lowerIneq j xStar yStar)) :=
    pd_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp [P, oscProblem, zStar, vStar])
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp [P, oscProblem, zStar, lamStar])
  refine ⟨P, xStar, uStar, vStar, yStar, μStar, lamStar, hobj_cd, hH_cd, hG_cd, hh_cd, hg_cd,
    hminimax, hkkt, hlow_juc, hup_juc, hpropA, hsreg, hzStar_eq ▸ hhomeo, fun δ hδ ↦ ?_⟩
  let η : PD := ((0, 0, fun _ ↦ δ / 2), (0, 0, 0))
  refine ⟨η, Metric.mem_closedBall.2 ?_, fun z ⟨ξ, hξ_kkt, hξ_eq⟩ ↦ ?_⟩
  · have hh := half_pos hδ
    have hη_le : dist η 0 ≤ δ / 2 := pd_dist_le (a := η) (b := 0) hh.le
      (by simp [η, hh.le]) (by simp [η, hh.le]) (by simp [η, abs_of_pos hh])
      (by simp [η, hh.le]) (by simp [η, hh.le]) (by simp [η, hh.le])
    simpa [dist_zero_right] using hη_le.trans (by linarith)
  · rw [hfd_gen] at hξ_eq
    have hξ0 : ξ.1.2.2 0 = δ / 2 := by
      simpa [vadd_eq_add, z'_Star, mkOscL, mkPDLin, η] using
        congr_arg (fun w : PD ↦ w.1.2.2 0) hξ_eq
    linarith [((mem_kktNormalCone_iff.1 hξ_kkt).2.2.2.1 0).1]

end Papers.arxiv_2111_05680
