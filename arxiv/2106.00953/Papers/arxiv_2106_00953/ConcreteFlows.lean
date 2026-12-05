module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Section 5 Concrete Chaotic Flows for `arxiv-2106.00953`

Formalization of the concrete intended-domain chaotic velocity fields from Section 5 of Zhongjian
Wang, Jack Xin, and Zhiwen Zhang (2021), *"Convergence analysis of a Lagrangian numerical scheme in
computing effective diffusivity of 3D time-dependent flows"* (`arXiv:2106.00953v1`), rescaled
spatially to unit period $1$ on `SpaceTimeTorus`:

1. **2D exponential chaotic flow `(802)`**: `expChaoticFlow2D`, pointwise formulas
   `expChaoticFlow2D_val_zero` and `expChaoticFlow2D_val_one`, and non-triviality witness
   `expChaoticFlow2D_val_zero_at_zero`.
2. **3D time-dependent Kolmogorov flow `(846)`**: `tdKolmogorovFlow3D ε`, pointwise evaluation
   `tdKolmogorovFlow3D_val_apply`, time-independent specialization `tdKolmogorovFlow3D_zero`, and
   non-triviality witness `tdKolmogorovFlow3D_val_zero_witness`.
3. **3D time-dependent ABC flow `(917)`**: `tdABCFlow3D A B C ε`, pointwise evaluation
   `tdABCFlow3D_val_apply`, steady ABC specialization `tdABCFlow3D_zero`, and non-triviality
   witness `tdABCFlow3D_val_unit_witness`.

## Main declarations

* `Papers.«arxiv-2106.00953».expChaoticFlow2D`,
  `Papers.«arxiv-2106.00953».expChaoticFlow2D_val_zero`,
  `Papers.«arxiv-2106.00953».expChaoticFlow2D_val_one`,
  `Papers.«arxiv-2106.00953».expChaoticFlow2D_val_zero_at_zero`
* `Papers.«arxiv-2106.00953».tdKolmogorovFlow3D`,
  `Papers.«arxiv-2106.00953».tdKolmogorovFlow3D_val_apply`,
  `Papers.«arxiv-2106.00953».tdKolmogorovFlow3D_zero`,
  `Papers.«arxiv-2106.00953».tdKolmogorovFlow3D_val_zero_witness`
* `Papers.«arxiv-2106.00953».tdABCFlow3D`, `Papers.«arxiv-2106.00953».tdABCFlow3D_val_apply`,
  `Papers.«arxiv-2106.00953».tdABCFlow3D_zero`,
  `Papers.«arxiv-2106.00953».tdABCFlow3D_val_unit_witness`

## Source correspondence & errata

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 5.1 Eqns. `(802)` (`eqn:TwoD-TDFlow`) and `(846)` (`TD-Kflow-Eq`), and Section 5.2 Eqn.
  `(917)` (`TD-ABCflow-Eq`).
* Errata: None. (Section 5 flows `(802)`, `(846)`, and `(917)` are spatially rescaled from period
  $\pi$ or $2\pi$ to unit period $1$ on `SpaceTimeTorus` to match the Section 2 normalization.)
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Periodic Coordinate-Wave Helpers -/

section ConcreteFlows

private def liftUnitPeriodic2 (F : ℝ → ℝ → ℝ)
    (ht : ∀ u t, F (t + 1) u = F t u) (hu : ∀ t u, F t (u + 1) = F t u)
    (p : UnitAddCircle × UnitAddCircle) : ℝ :=
  Function.Periodic.lift (f := fun t ↦ Function.Periodic.lift (hu t) p.2)
    (fun t ↦ by obtain ⟨u, hu'⟩ := QuotientAddGroup.mk_surjective p.2; rw [← hu']; exact ht u t) p.1

private theorem liftUnitPeriodic2_coe (F : ℝ → ℝ → ℝ)
    (ht : ∀ u t, F (t + 1) u = F t u) (hu : ∀ t u, F t (u + 1) = F t u) (t u : ℝ) :
    liftUnitPeriodic2 F ht hu ((t : UnitAddCircle), (u : UnitAddCircle)) = F t u := by rfl

private lemma periodic_two_pi_nat_mul {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (k : ℕ) (x : ℝ) : g (x + (k : ℝ) * (2 * Real.pi)) = g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have h : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h, ih, hg x]

private def coordWave {d : ℕ} (g : ℝ → ℝ) (hg : Function.Periodic g (2 * Real.pi))
    (k : ℕ) (b ε : ℝ) (j : Fin d) (p : SpaceTimeTorus d) : ℝ :=
  liftUnitPeriodic2 (fun t u ↦ g (2 * Real.pi * k * u + b + ε * Real.sin (2 * Real.pi * t)))
    (fun u t ↦ by
      have ht : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
      rw [ht, Real.sin_add_two_pi])
    (fun t u ↦ by
      have hu : 2 * Real.pi * k * (u + 1) + b + ε * Real.sin (2 * Real.pi * t) =
          (2 * Real.pi * k * u + b + ε * Real.sin (2 * Real.pi * t)) +
            (k : ℝ) * (2 * Real.pi) := by ring
      rw [hu, periodic_two_pi_nat_mul hg k])
    (p.1, p.2 j)

private lemma coordWave_coe {d : ℕ} (g : ℝ → ℝ) (hg : Function.Periodic g (2 * Real.pi))
    (k : ℕ) (b ε : ℝ) (j : Fin d) (t : ℝ) (y : Fin d → ℝ) :
    coordWave g hg k b ε j (spaceTimeLift t y) =
      g (2 * Real.pi * k * y j + b + ε * Real.sin (2 * Real.pi * t)) := by
  rw [spaceTimeLift_apply]; exact liftUnitPeriodic2_coe _ _ _ t (y j)

private lemma contDiff_coordWave {d : ℕ} {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (hgc : ContDiff ℝ ∞ g) (k : ℕ) (b ε : ℝ) (j : Fin d) :
    IsSmoothSpaceTime d (coordWave g hg k b ε j) := by
  rw [isSmoothSpaceTime_iff]
  simp_rw [coordWave_coe]
  exact hgc.comp (((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp
    contDiff_snd)).add contDiff_const).add (contDiff_const.mul (contDiff_const.mul
      contDiff_fst).sin))

private lemma continuous_coordWave {d : ℕ} {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (hgc : Continuous g) (k : ℕ) (b ε t : ℝ) (j : Fin d) :
    Continuous fun x : UnitAddTorus (Fin d) ↦
      coordWave g hg k b ε j ((t : UnitAddCircle), x) := by
  have hquot : Topology.IsQuotientMap
      (fun x : Fin d → ℝ ↦ (fun m ↦ (x m : UnitAddCircle) : UnitAddTorus (Fin d))) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap
  rw [hquot.continuous_iff]
  have hfn : (fun x : Fin d → ℝ ↦
        coordWave g hg k b ε j ((t : UnitAddCircle), fun m ↦ (x m : UnitAddCircle))) =
      fun x ↦ g (2 * Real.pi * k * x j + b + ε * Real.sin (2 * Real.pi * t)) := by
    ext x; exact liftUnitPeriodic2_coe _ _ _ t (x j)
  change Continuous fun x : Fin d → ℝ ↦
    coordWave g hg k b ε j ((t : UnitAddCircle), fun m ↦ (x m : UnitAddCircle))
  rw [hfn]; exact hgc.comp (by fun_prop)

private lemma integral_coordWave_eq_zero {d : ℕ} {g G : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) (hgc : Continuous g)
    (hG : Function.Periodic G (2 * Real.pi)) (hderiv : ∀ θ : ℝ, HasDerivAt G (g θ) θ)
    {k : ℕ} (hk : k ≠ 0) (b ε t : ℝ) (j : Fin d) :
    ∫ x : UnitAddTorus (Fin d), coordWave g hg k b ε j ((t : UnitAddCircle), x) = 0 := by
  let a : ℝ := 2 * Real.pi * k
  let c : ℝ := b + ε * Real.sin (2 * Real.pi * t)
  have ha_ne : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr hk)
  have hg1 : Function.Periodic (fun u : ℝ ↦ g (a * u + c)) 1 := fun u ↦ by
    have h : a * (u + 1) + c = (a * u + c) + (k : ℝ) * (2 * Real.pi) := by simp only [a]; ring
    dsimp only; rw [h, periodic_two_pi_nat_mul hg k]
  have hG1 : Function.Periodic (fun u : ℝ ↦ (1 / a) * G (a * u + c)) 1 := fun u ↦ by
    have h : a * (u + 1) + c = (a * u + c) + (k : ℝ) * (2 * Real.pi) := by simp only [a]; ring
    dsimp only; rw [h, periodic_two_pi_nat_mul hG k]
  have hg1_cont : Continuous hg1.lift :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr (by
      simpa only [Function.comp_def, Function.Periodic.lift_coe] using
        (hgc.comp (by fun_prop) : Continuous fun u : ℝ ↦ g (a * u + c)))
  have heq : (fun x : UnitAddTorus (Fin d) ↦
      coordWave g hg k b ε j ((t : UnitAddCircle), x)) = fun x ↦ hg1.lift (x j) := by
    ext x; obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x j)
    unfold coordWave; dsimp only
    rw [← hu, liftUnitPeriodic2_coe, Function.Periodic.lift_coe]; simp [a, c, add_assoc]
  have hmap : Measure.map (Function.eval j) (volume : Measure (UnitAddTorus (Fin d))) = volume :=
    (measurePreserving_eval (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) j).map_eq
  have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 / a) * G (a * s + c)) (g (a * u + c)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a * s + c) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).add_const c
    refine (((hderiv (a * u + c)).comp u hlin).const_mul (1 / a)).congr_deriv ?_
    field_simp [ha_ne]
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ g (a * u + c)) volume 0 1 :=
    (hgc.comp (by fun_prop)).intervalIntegrable 0 1
  rw [heq]
  calc ∫ x : UnitAddTorus (Fin d), hg1.lift (x j)
      = ∫ z : UnitAddCircle, hg1.lift z := by
        rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable hg1_cont.aestronglyMeasurable]
    _ = ∫ u in (0 : ℝ)..1, g (a * u + c) := by
        rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]; rfl
    _ = (1 / a) * G (a * 1 + c) - (1 / a) * G (a * 0 + c) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u
    _ = 0 := by simpa using sub_eq_zero.mpr (hG1 0)

private lemma periodic_sin_2pi : Function.Periodic Real.sin (2 * Real.pi) := Real.sin_add_two_pi
private lemma periodic_cos_2pi : Function.Periodic Real.cos (2 * Real.pi) := Real.cos_add_two_pi

private lemma periodic_neg_cos_2pi :
    Function.Periodic (fun θ ↦ -Real.cos θ) (2 * Real.pi) := fun θ ↦ by
  dsimp only; rw [Real.cos_add_two_pi]

private lemma hasDerivAt_neg_cos (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin θ) θ :=
  ((Real.hasDerivAt_cos θ).neg).congr_deriv (neg_neg _)

private lemma periodic_expSinCos :
    Function.Periodic (fun θ ↦ Real.sin θ * Real.exp (Real.cos θ)) (2 * Real.pi) := fun θ ↦ by
  dsimp only; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma periodic_expCosSin :
    Function.Periodic (fun θ ↦ Real.cos θ * Real.exp (Real.sin θ)) (2 * Real.pi) := fun θ ↦ by
  dsimp only; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### 2. Section 5.1: 2D Exponential Flow `(802)` and 3D Kolmogorov Flow `(846)` -/

/-- **2D exponential chaotic flow `(802)`** rescaled from $[0, \pi]^2$ onto `SpaceTimeTorus 2`. -/
def expChaoticFlow2D : VelocityField 2 where
  val
    | 0 => coordWave (fun θ ↦ Real.sin θ * Real.exp (Real.cos θ)) periodic_expSinCos 2 1 1 1
    | 1 => coordWave (fun θ ↦ Real.cos θ * Real.exp (Real.sin θ)) periodic_expCosSin 1 0 1 0
  smooth i := by
    fin_cases i
    · exact contDiff_coordWave periodic_expSinCos
        (Real.contDiff_sin.mul Real.contDiff_cos.exp) 2 1 1 1
    · exact contDiff_coordWave periodic_expCosSin
        (Real.contDiff_cos.mul Real.contDiff_sin.exp) 1 0 1 0
  indepCoord i τ x y hxy := by
    fin_cases i
    · simp [coordWave, hxy 1 (by decide)]
    · simp [coordWave, hxy 0 (by decide)]
  meanZero i := by
    rw [isMeanZeroSpace_iff]; intro τ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
    fin_cases i
    · exact integral_coordWave_eq_zero (G := fun θ ↦ -Real.exp (Real.cos θ)) periodic_expSinCos
        (by fun_prop) (fun θ ↦ by dsimp only; rw [Real.cos_add_two_pi])
        (fun θ ↦ ((Real.hasDerivAt_cos θ).exp.neg).congr_deriv (by ring)) (by decide) 1 1 t 1
    · exact integral_coordWave_eq_zero (G := fun θ ↦ Real.exp (Real.sin θ)) periodic_expCosSin
        (by fun_prop) (fun θ ↦ by dsimp only; rw [Real.sin_add_two_pi])
        (fun θ ↦ ((Real.hasDerivAt_sin θ).exp).congr_deriv (by ring)) (by decide) 0 1 t 0

/-- Pointwise formula for component `0` of `expChaoticFlow2D` matching `(802)`. -/
theorem expChaoticFlow2D_val_zero (t : ℝ) (y : Fin 2 → ℝ) :
    expChaoticFlow2D.val 0 (spaceTimeLift t y) =
      Real.sin (4 * Real.pi * y 1 + 1 + Real.sin (2 * Real.pi * t)) *
        Real.exp (Real.cos (4 * Real.pi * y 1 + 1 + Real.sin (2 * Real.pi * t))) := by
  change coordWave _ periodic_expSinCos 2 1 1 1 (spaceTimeLift t y) = _
  rw [coordWave_coe]; congr 2 <;> push_cast <;> ring

/-- Pointwise formula for component `1` of `expChaoticFlow2D` matching `(802)`. -/
theorem expChaoticFlow2D_val_one (t : ℝ) (y : Fin 2 → ℝ) :
    expChaoticFlow2D.val 1 (spaceTimeLift t y) =
      Real.cos (2 * Real.pi * y 0 + Real.sin (2 * Real.pi * t)) *
        Real.exp (Real.sin (2 * Real.pi * y 0 + Real.sin (2 * Real.pi * t))) := by
  change coordWave _ periodic_expCosSin 1 0 1 0 (spaceTimeLift t y) = _
  rw [coordWave_coe]; congr 2 <;> push_cast <;> ring

/-- Non-triviality witness for `expChaoticFlow2D`. -/
theorem expChaoticFlow2D_val_zero_at_zero :
    expChaoticFlow2D.val 0 (0, 0) = Real.sin 1 * Real.exp (Real.cos 1) ∧
      expChaoticFlow2D.val 0 (0, 0) ≠ 0 ∧ expChaoticFlow2D.val 1 (0, 0) = 1 := by
  have hst : ((0 : UnitAddCircle), (0 : UnitAddTorus (Fin 2))) = spaceTimeLift 0 0 := by
    rw [spaceTimeLift_apply]; rfl
  rw [hst, expChaoticFlow2D_val_zero, expChaoticFlow2D_val_one]
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_le_one zero_lt_one le_rfl
  refine ⟨by simp, by simpa using (by positivity : Real.sin 1 * Real.exp (Real.cos 1) ≠ 0),
    by simp⟩

/-- **3D time-dependent Kolmogorov flow `(846)`** rescaled by $2\pi$ in space onto
`SpaceTimeTorus 3`. -/
def tdKolmogorovFlow3D (ε : ℝ) : VelocityField 3 where
  val i := coordWave Real.sin periodic_sin_2pi 1 0 ε (i - 1)
  smooth i := contDiff_coordWave periodic_sin_2pi Real.contDiff_sin 1 0 ε (i - 1)
  indepCoord i τ x y hxy := by
    have hne : i - 1 ≠ i := by fin_cases i <;> decide
    simp [coordWave, hxy (i - 1) hne]
  meanZero i := by
    rw [isMeanZeroSpace_iff]; intro τ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
    exact integral_coordWave_eq_zero periodic_sin_2pi Real.continuous_sin
      periodic_neg_cos_2pi hasDerivAt_neg_cos (by decide) 0 ε t (i - 1)

/-- Pointwise evaluation of `tdKolmogorovFlow3D` matching `(846)`. -/
theorem tdKolmogorovFlow3D_val_apply (ε : ℝ) (i : Fin 3) (t : ℝ) (y : Fin 3 → ℝ) :
    (tdKolmogorovFlow3D ε).val i (spaceTimeLift t y) =
      Real.sin (2 * Real.pi * y (i - 1) + ε * Real.sin (2 * Real.pi * t)) := by
  change coordWave Real.sin periodic_sin_2pi 1 0 ε (i - 1) (spaceTimeLift t y) = _
  rw [coordWave_coe]; congr 1; push_cast; ring

/-- At `ε = 0`, `tdKolmogorovFlow3D 0` recovers the classical steady 3D Kolmogorov flow. -/
theorem tdKolmogorovFlow3D_zero (i : Fin 3) (t : ℝ) (y : Fin 3 → ℝ) :
    (tdKolmogorovFlow3D 0).val i (spaceTimeLift t y) = Real.sin (2 * Real.pi * y (i - 1)) := by
  rw [tdKolmogorovFlow3D_val_apply]; simp

/-- Non-triviality witness for `tdKolmogorovFlow3D`. -/
theorem tdKolmogorovFlow3D_val_zero_witness (ε : ℝ) :
    (tdKolmogorovFlow3D ε).val 0 (0, ![0, 0, ((1 / 4 : ℝ) : UnitAddCircle)]) = 1 ∧
      (tdKolmogorovFlow3D ε).val 0 (0, ![0, 0, ((1 / 4 : ℝ) : UnitAddCircle)]) ≠ 0 := by
  have hst : ((0 : UnitAddCircle),
      (![0, 0, ((1 / 4 : ℝ) : UnitAddCircle)] : UnitAddTorus (Fin 3))) =
      spaceTimeLift 0 ![0, 0, (1 / 4 : ℝ)] := by
    rw [spaceTimeLift_apply]; refine Prod.ext rfl ?_; ext j; fin_cases j <;> simp
  rw [hst, tdKolmogorovFlow3D_val_apply]
  have hidx : ((0 : Fin 3) - 1) = 2 := by decide
  have harg : 2 * Real.pi * (![0, 0, (1 / 4 : ℝ)] ((0 : Fin 3) - 1)) +
      ε * Real.sin (2 * Real.pi * 0) = Real.pi / 2 := by
    rw [hidx]; simp; ring
  rw [harg, Real.sin_pi_div_two]
  exact ⟨rfl, one_ne_zero⟩

/-! ### 3. Section 5.2: 3D Time-Dependent ABC Flow `(917)` -/

/-- **3D time-dependent ABC flow `(917)`** rescaled by $2\pi$ in space onto `SpaceTimeTorus 3`. -/
def tdABCFlow3D (A B C ε : ℝ) : VelocityField 3 where
  val i p :=
    ![A, B, C] i * coordWave Real.sin periodic_sin_2pi 1 0 ε (i - 1) p +
      ![A, B, C] (i - 1) * coordWave Real.cos periodic_cos_2pi 1 0 ε (i + 1) p
  smooth i := by
    rw [isSmoothSpaceTime_iff]
    have hs1 := isSmoothSpaceTime_iff.mp
      (contDiff_coordWave periodic_sin_2pi Real.contDiff_sin 1 0 ε (i - 1))
    have hs2 := isSmoothSpaceTime_iff.mp
      (contDiff_coordWave periodic_cos_2pi Real.contDiff_cos 1 0 ε (i + 1))
    exact (contDiff_const.mul hs1).add (contDiff_const.mul hs2)
  indepCoord i τ x y hxy := by
    have hne1 : i - 1 ≠ i := by fin_cases i <;> decide
    have hne2 : i + 1 ≠ i := by fin_cases i <;> decide
    simp [coordWave, hxy (i - 1) hne1, hxy (i + 1) hne2]
  meanZero i := by
    rw [isMeanZeroSpace_iff]; intro τ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
    have hint1 : Integrable (fun x : UnitAddTorus (Fin 3) ↦ ![A, B, C] i *
        coordWave Real.sin periodic_sin_2pi 1 0 ε (i - 1) ((t : UnitAddCircle), x)) volume :=
      (continuous_const.mul (continuous_coordWave periodic_sin_2pi Real.continuous_sin
        1 0 ε t (i - 1))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin 3) ↦ ![A, B, C] (i - 1) *
        coordWave Real.cos periodic_cos_2pi 1 0 ε (i + 1) ((t : UnitAddCircle), x)) volume :=
      (continuous_const.mul (continuous_coordWave periodic_cos_2pi Real.continuous_cos
        1 0 ε t (i + 1))).integrable_of_hasCompactSupport (.of_compactSpace _)
    change ∫ x : UnitAddTorus (Fin 3),
        (![A, B, C] i * coordWave Real.sin periodic_sin_2pi 1 0 ε (i - 1) ((t : UnitAddCircle), x) +
          ![A, B, C] (i - 1) *
            coordWave Real.cos periodic_cos_2pi 1 0 ε (i + 1) ((t : UnitAddCircle), x)) = 0
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_coordWave_eq_zero periodic_sin_2pi Real.continuous_sin
        periodic_neg_cos_2pi hasDerivAt_neg_cos (by decide) 0 ε t (i - 1),
      integral_coordWave_eq_zero periodic_cos_2pi Real.continuous_cos
        periodic_sin_2pi Real.hasDerivAt_sin (by decide) 0 ε t (i + 1),
      mul_zero, mul_zero, add_zero]

/-- Pointwise evaluation of `tdABCFlow3D` matching `(917)`. -/
theorem tdABCFlow3D_val_apply (A B C ε : ℝ) (i : Fin 3) (t : ℝ) (y : Fin 3 → ℝ) :
    (tdABCFlow3D A B C ε).val i (spaceTimeLift t y) =
      (![A, B, C] i) * Real.sin (2 * Real.pi * y (i - 1) + ε * Real.sin (2 * Real.pi * t)) +
      (![A, B, C] (i - 1)) * Real.cos (2 * Real.pi * y (i + 1) +
        ε * Real.sin (2 * Real.pi * t)) := by
  change (![A, B, C] i) * coordWave Real.sin periodic_sin_2pi 1 0 ε (i - 1) (spaceTimeLift t y) +
    (![A, B, C] (i - 1)) * coordWave Real.cos periodic_cos_2pi 1 0 ε (i + 1) (spaceTimeLift t y) = _
  rw [coordWave_coe, coordWave_coe]; congr 2 <;> (congr 1; push_cast; ring)

/-- At `ε = 0`, `tdABCFlow3D A B C 0` recovers the classical steady 3D ABC flow. -/
theorem tdABCFlow3D_zero (A B C : ℝ) (i : Fin 3) (t : ℝ) (y : Fin 3 → ℝ) :
    (tdABCFlow3D A B C 0).val i (spaceTimeLift t y) =
      (![A, B, C] i) * Real.sin (2 * Real.pi * y (i - 1)) +
      (![A, B, C] (i - 1)) * Real.cos (2 * Real.pi * y (i + 1)) := by
  rw [tdABCFlow3D_val_apply]; simp

/-- Non-triviality witness for `tdABCFlow3D` when $A = B = C = 1$. -/
theorem tdABCFlow3D_val_unit_witness (ε : ℝ) (i : Fin 3) :
    (tdABCFlow3D 1 1 1 ε).val i (0, 0) = 1 ∧ (tdABCFlow3D 1 1 1 ε).val i (0, 0) ≠ 0 := by
  have hst : ((0 : UnitAddCircle), (0 : UnitAddTorus (Fin 3))) = spaceTimeLift 0 0 := by
    rw [spaceTimeLift_apply]; rfl
  rw [hst, tdABCFlow3D_val_apply]
  have hc1 : (![(1 : ℝ), 1, 1] i) = 1 := by fin_cases i <;> rfl
  have hc2 : (![(1 : ℝ), 1, 1] (i - 1)) = 1 := by fin_cases i <;> rfl
  simp [hc1, hc2]

end ConcreteFlows

end Papers.arxiv_2106_00953
