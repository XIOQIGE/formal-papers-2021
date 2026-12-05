module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2104_03999.CircleMeasureMaps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Circle.Metric

/-!
# Chordal Uniform Metric $\rho$ on $\mathbb{S}^1$ and Bi-Lipschitz Equivalence (`arXiv:2104.03999`)

Equivalence between the minimal normalized arc-length distance `dist` on `UnitAddCircle` and the
complex chordal distance on `Circle` ($\mathbb{S}^1 = \{z \in \mathbb{C} : |z| = 1\}$) via
`AddCircle.homeomorphCircle`, together with the induced uniform metric $\rho$ on `C(Circle, Circle)`
(Lemma 9) and transfer of Lebesgue measure preservation, genericity, and all four
shadowing properties, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03999.unitCircleHomeo`,
  `Papers.arxiv_2104_03999.circleVolume`: canonical homeomorphism `UnitAddCircle ≃ₜ Circle`
  and pushed-forward normalized Lebesgue measure $\tilde\lambda$ on `Circle`.
- `Papers.arxiv_2104_03999.dist_toCircle_eq_two_mul_sin_dist`,
  `Papers.arxiv_2104_03999.four_mul_dist_le_dist_toCircle`,
  `Papers.arxiv_2104_03999.dist_toCircle_le_two_pi_mul_dist`: exact chordal formula
  $|e^{2\pi i x} - e^{2\pi i y}| = 2 \sin(\pi \, d(x, y))$ and sharp bi-Lipschitz bounds
  $4 \, d(x, y) \le |e^{2\pi i x} - e^{2\pi i y}| \le 2\pi \, d(x, y)$.
- `Papers.arxiv_2104_03999.circleConj`,
  `Papers.arxiv_2104_03999.circleConjHomeo`,
  `Papers.arxiv_2104_03999.chordalUniformDist`: conjugation homeomorphism
  `CircleMap ≃ₜ C(Circle, Circle)` and uniform chordal distance $\rho$.
- `Papers.arxiv_2104_03999.isClosed_circleEuclideanLMP`,
  `Papers.arxiv_2104_03999.completeSpace_circleEuclideanLMP`:
  Lemma 9 in $(C_{\tilde\lambda}(\mathbb{S}^1), \rho)$.
- `Papers.arxiv_2104_03999.hasSLimitShadowing_circleConj_iff`,
  `Papers.arxiv_2104_03999.isGeneric_comp_homeomorph`: shadowing and genericity transfer under
  `circleConjHomeo`.

## Source correspondence

- `main.tex`:
  - Section 2 (Lemma 9, L198, L250–255).
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped Topology

section ChordalPointwise

/-- Canonical homeomorphism between `UnitAddCircle` (`ℝ / ℤ`) and `Circle`
(`{z ∈ ℂ : |z| = 1}`), given by `x ↦ exp (2 * π * i * x)`. -/
noncomputable def unitCircleHomeo : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

lemma unitCircleHomeo_apply (z : UnitAddCircle) : unitCircleHomeo z = AddCircle.toCircle z := by
  dsimp only [unitCircleHomeo]
  exact AddCircle.homeomorphCircle_apply one_ne_zero z

/-- Normalized Lebesgue probability measure $\tilde\lambda$ on `Circle`, pushed forward from
`volume : Measure UnitAddCircle` along `unitCircleHomeo`. -/
noncomputable def circleVolume : Measure Circle :=
  Measure.map unitCircleHomeo volume

lemma circleVolume_def :
    circleVolume = Measure.map unitCircleHomeo volume := by
  rfl

theorem measurePreserving_unitCircleHomeo :
    MeasurePreserving unitCircleHomeo volume circleVolume := by
  refine ⟨unitCircleHomeo.continuous.measurable, ?_⟩
  rw [circleVolume_def]

theorem measurePreserving_unitCircleHomeo_symm :
    MeasurePreserving unitCircleHomeo.symm circleVolume volume := by
  refine ⟨unitCircleHomeo.symm.continuous.measurable, ?_⟩
  rw [circleVolume_def, Measure.map_map unitCircleHomeo.symm.continuous.measurable
    unitCircleHomeo.continuous.measurable]
  simp

/-- Exact chordal formula in terms of real representatives:
`|exp (2πix) - exp (2πiy)| = 2 |sin (π(x - y))|`. -/
theorem dist_toCircle_eq_two_mul_abs_sin (x y : ℝ) :
    dist (AddCircle.toCircle (x : UnitAddCircle)) (AddCircle.toCircle (y : UnitAddCircle)) =
      2 * |Real.sin (Real.pi * (x - y))| := by
  rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_one,
    TauCeti.dist_circleExp_eq_two_mul_abs_sin]
  ring_nf

/-- Exact chordal formula in terms of minimal normalized arc-length distance on `UnitAddCircle`:
`|exp (2πiz) - exp (2πiw)| = 2 sin (π * dist z w)`. -/
theorem dist_toCircle_eq_two_mul_sin_dist (z w : UnitAddCircle) :
    dist (AddCircle.toCircle z) (AddCircle.toCircle w) = 2 * Real.sin (Real.pi * dist z w) := by
  induction w using QuotientAddGroup.induction_on with | H y =>
  let x : ℝ := circleNearestLift y z
  have hx_coe : (x : UnitAddCircle) = z := coe_circleNearestLift y z
  have hdist_eq : dist z (y : UnitAddCircle) = |x - y| := by
    rw [← dist_circleNearestLift_self y z, Real.dist_eq]
  have hle_half : |x - y| ≤ 1 / 2 := abs_circleNearestLift_sub_le_half y z
  have hsin_abs : |Real.sin (Real.pi * (x - y))| = Real.sin (Real.pi * |x - y|) := by
    rcases le_or_gt 0 (x - y) with hnn | hneg
    · rw [abs_of_nonneg hnn]
      have h0 : 0 ≤ Real.pi * (x - y) := mul_nonneg Real.pi_pos.le hnn
      have hpi : Real.pi * (x - y) ≤ Real.pi := by
        nlinarith [Real.pi_pos, abs_of_nonneg hnn]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)
    · rw [abs_of_neg hneg, show Real.pi * (x - y) = -(Real.pi * -(x - y)) by ring,
        Real.sin_neg, abs_neg]
      have h0 : 0 ≤ Real.pi * -(x - y) := mul_nonneg Real.pi_pos.le (by linarith)
      have hpi : Real.pi * -(x - y) ≤ Real.pi := by
        nlinarith [Real.pi_pos, abs_of_neg hneg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)
  rw [hdist_eq, ← hx_coe, dist_toCircle_eq_two_mul_abs_sin x y, hsin_abs]

/-- Sharp bi-Lipschitz lower bound:
`4 * dist z w ≤ dist (AddCircle.toCircle z) (AddCircle.toCircle w)`. -/
theorem four_mul_dist_le_dist_toCircle (z w : UnitAddCircle) :
    4 * dist z w ≤ dist (AddCircle.toCircle z) (AddCircle.toCircle w) := by
  rw [dist_toCircle_eq_two_mul_sin_dist]
  have h0 : 0 ≤ Real.pi * dist z w := mul_nonneg Real.pi_pos.le dist_nonneg
  have hhalf : Real.pi * dist z w ≤ Real.pi / 2 := by
    have hle := dist_le_half_unitAddCircle z w
    nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin h0 hhalf
  have h2d : 2 * dist z w ≤ Real.sin (Real.pi * dist z w) := by
    have hpi : (2 / Real.pi) * (Real.pi * dist z w) = 2 * dist z w := by
      field_simp [Real.pi_pos.ne']
    linarith
  linarith

/-- Sharp bi-Lipschitz upper bound:
`dist (AddCircle.toCircle z) (AddCircle.toCircle w) ≤ 2π * dist z w`. -/
theorem dist_toCircle_le_two_pi_mul_dist (z w : UnitAddCircle) :
    dist (AddCircle.toCircle z) (AddCircle.toCircle w) ≤ (2 * Real.pi) * dist z w := by
  rw [dist_toCircle_eq_two_mul_sin_dist]
  have h0 : 0 ≤ Real.pi * dist z w := mul_nonneg Real.pi_pos.le dist_nonneg
  have hsin := Real.sin_le h0
  linarith

end ChordalPointwise

section UniformMetricAndTransfer

/-- Conjugation sending a continuous map on `UnitAddCircle` to the corresponding continuous map
on `Circle` (`{z ∈ ℂ : |z| = 1}`). -/
noncomputable def circleConj (f : CircleMap) : C(Circle, Circle) :=
  ((⟨unitCircleHomeo, unitCircleHomeo.continuous⟩ : C(UnitAddCircle, Circle)).comp f).comp
    ⟨unitCircleHomeo.symm, unitCircleHomeo.symm.continuous⟩

@[simp]
lemma circleConj_apply (f : CircleMap) (z : UnitAddCircle) :
    circleConj f (unitCircleHomeo z) = unitCircleHomeo (f z) := by
  dsimp only [circleConj, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [unitCircleHomeo.symm_apply_apply]

lemma circleConj_apply' (f : CircleMap) (w : Circle) :
    circleConj f w = unitCircleHomeo (f (unitCircleHomeo.symm w)) := by
  rfl

/-- Inverse conjugation from `C(Circle, Circle)` to `CircleMap`. -/
noncomputable def circleUnconj (F : C(Circle, Circle)) : CircleMap :=
  ((⟨unitCircleHomeo.symm, unitCircleHomeo.symm.continuous⟩ :
      C(Circle, UnitAddCircle)).comp F).comp
    ⟨unitCircleHomeo, unitCircleHomeo.continuous⟩

@[simp]
lemma circleUnconj_apply (F : C(Circle, Circle)) (z : UnitAddCircle) :
    circleUnconj F z = unitCircleHomeo.symm (F (unitCircleHomeo z)) := by
  rfl

theorem circleUnconj_circleConj (f : CircleMap) : circleUnconj (circleConj f) = f := by
  ext z
  simp

theorem circleConj_circleUnconj (F : C(Circle, Circle)) : circleConj (circleUnconj F) = F := by
  ext w
  simp [circleConj_apply']

/-- Uniform bi-Lipschitz lower bound: `4 * dist f g ≤ dist (circleConj f) (circleConj g)`. -/
theorem four_mul_dist_le_dist_circleConj (f g : CircleMap) :
    4 * dist f g ≤ dist (circleConj f) (circleConj g) := by
  have hle : dist f g ≤ (1 / 4 : ℝ) * dist (circleConj f) (circleConj g) := by
    rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro z
    have h1 := four_mul_dist_le_dist_toCircle (f z) (g z)
    have h2 : dist (circleConj f (unitCircleHomeo z)) (circleConj g (unitCircleHomeo z)) ≤
        dist (circleConj f) (circleConj g) :=
      ContinuousMap.dist_apply_le_dist (unitCircleHomeo z)
    rw [circleConj_apply, circleConj_apply, unitCircleHomeo_apply, unitCircleHomeo_apply] at h2
    linarith
  linarith

/-- Uniform bi-Lipschitz upper bound: `dist (circleConj f) (circleConj g) ≤ 2π * dist f g`. -/
theorem dist_circleConj_le_two_pi_mul_dist (f g : CircleMap) :
    dist (circleConj f) (circleConj g) ≤ (2 * Real.pi) * dist f g := by
  rw [ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)]
  intro w
  let z := unitCircleHomeo.symm w
  have hw : unitCircleHomeo z = w := unitCircleHomeo.apply_symm_apply w
  rw [← hw, circleConj_apply, circleConj_apply, unitCircleHomeo_apply, unitCircleHomeo_apply]
  have h1 := dist_toCircle_le_two_pi_mul_dist (f z) (g z)
  have h2 : dist (f z) (g z) ≤ dist f g := ContinuousMap.dist_apply_le_dist z
  nlinarith [Real.pi_pos]

/-- Conjugation homeomorphism `CircleMap ≃ₜ C(Circle, Circle)` identifying the uniform
arc-length topology and the uniform chordal topology. -/
noncomputable def circleConjHomeo : CircleMap ≃ₜ C(Circle, Circle) where
  toFun := circleConj
  invFun := circleUnconj
  left_inv := circleUnconj_circleConj
  right_inv := circleConj_circleUnconj
  continuous_toFun := Metric.continuous_iff.mpr fun f ε hε ↦
    ⟨ε / (2 * Real.pi), div_pos hε (by positivity), fun g hg ↦ by
      have h := dist_circleConj_le_two_pi_mul_dist g f
      have hmul : (2 * Real.pi) * dist g f < (2 * Real.pi) * (ε / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_left hg (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      exact h.trans_lt hmul⟩
  continuous_invFun := Metric.continuous_iff.mpr fun F ε hε ↦
    ⟨4 * ε, by linarith, fun G hG ↦ by
      have h := four_mul_dist_le_dist_circleConj (circleUnconj G) (circleUnconj F)
      rw [circleConj_circleUnconj, circleConj_circleUnconj] at h
      linarith⟩

@[simp]
lemma circleConjHomeo_apply (f : CircleMap) : circleConjHomeo f = circleConj f := by
  rfl

@[simp]
lemma circleConjHomeo_symm_apply (F : C(Circle, Circle)) :
    circleConjHomeo.symm F = circleUnconj F := by
  rfl

/-- Uniform chordal metric $\rho(f, g) = \sup_{x \in \mathbb{S}^1} |\phi(f(x)) - \phi(g(x))|$
on `CircleMap`. -/
noncomputable def chordalUniformDist (f g : CircleMap) : ℝ :=
  dist (circleConj f) (circleConj g)

lemma chordalUniformDist_def (f g : CircleMap) :
    chordalUniformDist f g = dist (circleConj f) (circleConj g) := by
  rfl

theorem chordalUniformDist_eq_iSup (f g : CircleMap) :
    chordalUniformDist f g =
      ⨆ z : UnitAddCircle, dist (AddCircle.toCircle (f z)) (AddCircle.toCircle (g z)) := by
  rw [chordalUniformDist_def, ContinuousMap.dist_eq_iSup]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun w ↦ ?_
    have hmem : dist (circleConj f w) (circleConj g w) =
        dist (AddCircle.toCircle (f (unitCircleHomeo.symm w)))
          (AddCircle.toCircle (g (unitCircleHomeo.symm w))) := by
      simp [circleConj_apply', unitCircleHomeo_apply]
    rw [hmem]
    have hbdd : BddAbove (Set.range fun z : UnitAddCircle ↦
        dist (AddCircle.toCircle (f z)) (AddCircle.toCircle (g z))) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image
        ((AddCircle.continuous_toCircle.comp f.continuous).dist
          (AddCircle.continuous_toCircle.comp g.continuous))).bddAbove
    exact le_ciSup hbdd (unitCircleHomeo.symm w)
  · refine ciSup_le fun z ↦ ?_
    have hmem : dist (AddCircle.toCircle (f z)) (AddCircle.toCircle (g z)) =
        dist (circleConj f (unitCircleHomeo z)) (circleConj g (unitCircleHomeo z)) := by
      rw [circleConj_apply, circleConj_apply, unitCircleHomeo_apply, unitCircleHomeo_apply]
    rw [hmem]
    have hbdd : BddAbove (Set.range fun w : Circle ↦ dist (circleConj f w) (circleConj g w)) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image
        ((circleConj f).continuous.dist (circleConj g).continuous)).bddAbove
    exact le_ciSup hbdd (unitCircleHomeo z)

/-- Lebesgue measure preservation transfers across `circleConj`. -/
theorem measurePreserving_circleConj_iff (f : CircleMap) :
    MeasurePreserving (circleConj f) circleVolume circleVolume ↔
      MeasurePreserving f volume volume := by
  constructor
  · intro hF
    have hcomp := (measurePreserving_unitCircleHomeo_symm.comp hF).comp
      measurePreserving_unitCircleHomeo
    simpa only [Function.comp_def, circleConj_apply, unitCircleHomeo.symm_apply_apply] using hcomp
  · intro hf
    have hcomp := (measurePreserving_unitCircleHomeo.comp hf).comp
      measurePreserving_unitCircleHomeo_symm
    have hfn : (fun x ↦ unitCircleHomeo (f (unitCircleHomeo.symm x))) =
        (circleConj f : Circle → Circle) := funext fun x ↦ (circleConj_apply' f x).symm
    simpa only [Function.comp_def, hfn] using hcomp

/-- **Lemma 9 (in Euclidean chordal metric $\rho$)**: the space of continuous
$\tilde\lambda$-measure-preserving self-maps of `Circle` is closed in `C(Circle, Circle)`. -/
theorem isClosed_circleEuclideanLMP :
    IsClosed {F : C(Circle, Circle) | MeasurePreserving F circleVolume circleVolume} := by
  have heq : {F : C(Circle, Circle) | MeasurePreserving F circleVolume circleVolume} =
      circleConjHomeo.symm ⁻¹' {f : CircleMap | MeasurePreserving f volume volume} := by
    ext F
    simp only [mem_ofPred_eq, mem_preimage]
    have h : F = circleConj (circleUnconj F) := (circleConj_circleUnconj F).symm
    conv_lhs => rw [h]
    exact measurePreserving_circleConj_iff (circleUnconj F)
  rw [heq]
  exact isClosed_circleLMP.preimage circleConjHomeo.symm.continuous

/-- `C(Circle, Circle)` is a complete metric space under the uniform chordal metric $\rho$. -/
theorem completeSpace_circleEuclideanMap : CompleteSpace C(Circle, Circle) := by
  have hcomplete : IsComplete (univ : Set Circle) := isCompact_univ.isComplete
  have _ : CompleteSpace Circle := completeSpace_iff_isComplete_univ.mpr hcomplete
  exact (ContinuousMap.isometryEquivBoundedOfCompact Circle Circle).completeSpace

/-- **Lemma 9 (completeness in $\rho$)**: the space of continuous
$\tilde\lambda$-measure-preserving self-maps of `Circle` is a complete metric space under $\rho$. -/
theorem completeSpace_circleEuclideanLMP :
    CompleteSpace {F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume} := by
  have _ : CompleteSpace C(Circle, Circle) := completeSpace_circleEuclideanMap
  exact completeSpace_coe_iff_isComplete.mpr isClosed_circleEuclideanLMP.isComplete

private theorem isAsymptoticPseudoOrbit_circleConj_iff (f : CircleMap) (x : ℕ → UnitAddCircle) :
    IsAsymptoticPseudoOrbit (circleConj f) (unitCircleHomeo ∘ x) ↔
      IsAsymptoticPseudoOrbit f x := by
  rw [isAsymptoticPseudoOrbit_iff, isAsymptoticPseudoOrbit_iff,
    Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (4 * ε) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbd := hN n hn
    simp only [Function.comp_apply, circleConj_apply, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg] at hbd ⊢
    have hbl := four_mul_dist_le_dist_toCircle (f (x n)) (x (n + 1))
    rw [← unitCircleHomeo_apply, ← unitCircleHomeo_apply] at hbl
    linarith
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / (2 * Real.pi)) (div_pos hε (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbd := hN n hn
    simp only [Function.comp_apply, circleConj_apply, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg] at hbd ⊢
    have hbu := dist_toCircle_le_two_pi_mul_dist (f (x n)) (x (n + 1))
    rw [← unitCircleHomeo_apply, ← unitCircleHomeo_apply] at hbu
    have hmul : (2 * Real.pi) * dist (f (x n)) (x (n + 1)) <
        (2 * Real.pi) * (ε / (2 * Real.pi)) := mul_lt_mul_of_pos_left hbd (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    exact hbu.trans_lt hmul

private lemma circleConj_iterate_apply (f : CircleMap) (n : ℕ) (z : UnitAddCircle) :
    (circleConj f)^[n] (unitCircleHomeo z) = unitCircleHomeo (f^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, circleConj_apply]

private lemma four_mul_dist_iterate_le_circleConj (f : CircleMap) (n : ℕ) (q : Circle)
    (z : UnitAddCircle) :
    4 * dist (f^[n] (unitCircleHomeo.symm q)) z ≤
      dist ((circleConj f)^[n] q) (unitCircleHomeo z) := by
  have hbl := four_mul_dist_le_dist_toCircle (f^[n] (unitCircleHomeo.symm q)) z
  rwa [← unitCircleHomeo_apply, ← unitCircleHomeo_apply, ← circleConj_iterate_apply,
    unitCircleHomeo.apply_symm_apply] at hbl

private lemma dist_circleConj_iterate_le (f : CircleMap) (n : ℕ) (p : UnitAddCircle) (w : Circle) :
    dist ((circleConj f)^[n] (unitCircleHomeo p)) w ≤
      (2 * Real.pi) * dist (f^[n] p) (unitCircleHomeo.symm w) := by
  have hbu := dist_toCircle_le_two_pi_mul_dist (f^[n] p) (unitCircleHomeo.symm w)
  rwa [← unitCircleHomeo_apply, ← unitCircleHomeo_apply, ← circleConj_iterate_apply,
    unitCircleHomeo.apply_symm_apply] at hbu

private lemma isPseudoOrbit_circleConj_of_isPseudoOrbit (f : CircleMap) {δ' : ℝ}
    (x : ℕ → UnitAddCircle) (hx : IsPseudoOrbit f (δ' / (2 * Real.pi)) x) :
    IsPseudoOrbit (circleConj f) δ' (unitCircleHomeo ∘ x) := fun n ↦ by
  simp only [Function.comp_apply, circleConj_apply]
  have hbu := dist_toCircle_le_two_pi_mul_dist (f (x n)) (x (n + 1))
  rw [← unitCircleHomeo_apply, ← unitCircleHomeo_apply] at hbu
  have hmul : (2 * Real.pi) * dist (f (x n)) (x (n + 1)) <
      (2 * Real.pi) * (δ' / (2 * Real.pi)) := mul_lt_mul_of_pos_left (hx n) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  exact hbu.trans_lt hmul

private lemma isPseudoOrbit_unconj_of_isPseudoOrbit (f : CircleMap) {δ' : ℝ} (y : ℕ → Circle)
    (hy : IsPseudoOrbit (circleConj f) (4 * δ') y) :
    IsPseudoOrbit f δ' (unitCircleHomeo.symm ∘ y) := fun n ↦ by
  dsimp only [Function.comp_apply]
  have hbl := four_mul_dist_le_dist_toCircle (f (unitCircleHomeo.symm (y n)))
    (unitCircleHomeo.symm (y (n + 1)))
  rw [← unitCircleHomeo_apply, ← unitCircleHomeo_apply, ← circleConj_apply',
    unitCircleHomeo.apply_symm_apply] at hbl
  have hyn := hy n
  linarith

private lemma shadows_of_circleConj_shadows (f : CircleMap) {ε : ℝ} {x : ℕ → UnitAddCircle}
    {q : Circle} (hq : Shadows (circleConj f) (4 * ε) (unitCircleHomeo ∘ x) q) :
    Shadows f ε x (unitCircleHomeo.symm q) := fun n ↦ by
  have hbl := four_mul_dist_iterate_le_circleConj f n q (x n)
  have hqn := hq n
  simp only [Function.comp_apply] at hqn
  linarith

private lemma shadows_circleConj_of_shadows (f : CircleMap) {ε : ℝ} {y : ℕ → Circle}
    {p : UnitAddCircle} (hp : Shadows f (ε / (2 * Real.pi)) (unitCircleHomeo.symm ∘ y) p) :
    Shadows (circleConj f) ε y (unitCircleHomeo p) := fun n ↦ by
  have hbu := dist_circleConj_iterate_le f n p (y n)
  have hpn := hp n
  simp only [Function.comp_apply] at hpn
  have hmul : (2 * Real.pi) * dist (f^[n] p) (unitCircleHomeo.symm (y n)) <
      (2 * Real.pi) * (ε / (2 * Real.pi)) := mul_lt_mul_of_pos_left hpn (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  exact hbu.trans_lt hmul

private lemma tendsto_of_circleConj_tendsto (f : CircleMap) {x : ℕ → UnitAddCircle} {q : Circle}
    (hq : Tendsto (fun n : ℕ ↦ dist ((circleConj f)^[n] q) ((unitCircleHomeo ∘ x) n))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ dist (f^[n] (unitCircleHomeo.symm q)) (x n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hq ⊢
  intro γ hγ
  obtain ⟨N, hN⟩ := hq (4 * γ) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbd := hN n hn
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hbd ⊢
  linarith [four_mul_dist_iterate_le_circleConj f n q (x n)]

private lemma tendsto_circleConj_of_tendsto (f : CircleMap) {y : ℕ → Circle} {p : UnitAddCircle}
    (hp : Tendsto (fun n : ℕ ↦ dist (f^[n] p) ((unitCircleHomeo.symm ∘ y) n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ dist ((circleConj f)^[n] (unitCircleHomeo p)) (y n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hp ⊢
  intro γ hγ
  obtain ⟨N, hN⟩ := hp (γ / (2 * Real.pi)) (div_pos hγ (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbd := hN n hn
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hbd ⊢
  have hmul : (2 * Real.pi) * dist (f^[n] p) (unitCircleHomeo.symm (y n)) <
      (2 * Real.pi) * (γ / (2 * Real.pi)) := mul_lt_mul_of_pos_left hbd (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  exact (dist_circleConj_iterate_le f n p (y n)).trans_lt hmul

/-- S-limit shadowing transfers across `circleConj`. -/
theorem hasSLimitShadowing_circleConj_iff (f : CircleMap) :
    HasSLimitShadowing (circleConj f : Circle → Circle) ↔
      HasSLimitShadowing (f : UnitAddCircle → UnitAddCircle) := by
  rw [hasSLimitShadowing_iff, hasSLimitShadowing_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ', hδ', hsh, hlim⟩ := h (4 * ε) (by linarith)
    refine ⟨δ' / (2 * Real.pi), div_pos hδ' (by positivity), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hsh (unitCircleHomeo ∘ x)
        (isPseudoOrbit_circleConj_of_isPseudoOrbit f x hx)
      exact ⟨unitCircleHomeo.symm q, shadows_of_circleConj_shadows f hq⟩
    · obtain ⟨hx_po, hx_as⟩ := isAsymptoticDeltaPseudoOrbit_iff.mp hx
      have hy_as : IsAsymptoticDeltaPseudoOrbit (circleConj f) δ' (unitCircleHomeo ∘ x) :=
        isAsymptoticDeltaPseudoOrbit_iff.mpr
          ⟨isPseudoOrbit_circleConj_of_isPseudoOrbit f x hx_po,
           (isAsymptoticPseudoOrbit_circleConj_iff f x).mpr hx_as⟩
      obtain ⟨q, hq_sh, hq_lim⟩ := hlim (unitCircleHomeo ∘ x) hy_as
      exact ⟨unitCircleHomeo.symm q, shadows_of_circleConj_shadows f hq_sh,
        tendsto_of_circleConj_tendsto f hq_lim⟩
  · intro h ε hε
    obtain ⟨δ', hδ', hsh, hlim⟩ := h (ε / (2 * Real.pi)) (div_pos hε (by positivity))
    refine ⟨4 * δ', by linarith, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨p, hp⟩ := hsh (unitCircleHomeo.symm ∘ y)
        (isPseudoOrbit_unconj_of_isPseudoOrbit f y hy)
      exact ⟨unitCircleHomeo p, shadows_circleConj_of_shadows f hp⟩
    · obtain ⟨hy_po, hy_as⟩ := isAsymptoticDeltaPseudoOrbit_iff.mp hy
      have hy_eq : unitCircleHomeo ∘ (unitCircleHomeo.symm ∘ y) = y := funext fun n ↦
        unitCircleHomeo.apply_symm_apply (y n)
      have hx_as : IsAsymptoticDeltaPseudoOrbit f δ' (unitCircleHomeo.symm ∘ y) :=
        isAsymptoticDeltaPseudoOrbit_iff.mpr
          ⟨isPseudoOrbit_unconj_of_isPseudoOrbit f y hy_po,
           (isAsymptoticPseudoOrbit_circleConj_iff f (unitCircleHomeo.symm ∘ y)).mp
             (hy_eq.symm ▸ hy_as)⟩
      obtain ⟨p, hp_sh, hp_lim⟩ := hlim (unitCircleHomeo.symm ∘ y) hx_as
      exact ⟨unitCircleHomeo p, shadows_circleConj_of_shadows f hp_sh,
        tendsto_circleConj_of_tendsto f hp_lim⟩

/-- Periodic shadowing transfers across `circleConj`. -/
theorem hasPeriodicShadowing_circleConj_iff (f : CircleMap) :
    HasPeriodicShadowing (circleConj f : Circle → Circle) ↔
      HasPeriodicShadowing (f : UnitAddCircle → UnitAddCircle) := by
  rw [hasPeriodicShadowing_iff, hasPeriodicShadowing_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ', hδ', hsh⟩ := h (4 * ε) (by linarith)
    refine ⟨δ' / (2 * Real.pi), div_pos hδ' (by positivity), fun N x hx ↦ ?_⟩
    obtain ⟨hx_po, hxN, hx_per⟩ := isPeriodicPseudoOrbit_iff.mp hx
    have hy_po : IsPeriodicPseudoOrbit (circleConj f) δ' N (unitCircleHomeo ∘ x) :=
      isPeriodicPseudoOrbit_iff.mpr ⟨isPseudoOrbit_circleConj_of_isPseudoOrbit f x hx_po,
        hxN, fun k ↦ by simp only [Function.comp_apply]; rw [hx_per k]⟩
    obtain ⟨q, ⟨k, hk, hper⟩, hq⟩ := hsh N (unitCircleHomeo ∘ x) hy_po
    refine ⟨unitCircleHomeo.symm q, ⟨k, hk, ?_⟩, shadows_of_circleConj_shadows f hq⟩
    dsimp only [Function.IsPeriodicPt, Function.IsFixedPt] at hper ⊢
    apply unitCircleHomeo.injective
    rw [← circleConj_iterate_apply, unitCircleHomeo.apply_symm_apply, hper]
  · intro h ε hε
    obtain ⟨δ', hδ', hsh⟩ := h (ε / (2 * Real.pi)) (div_pos hε (by positivity))
    refine ⟨4 * δ', by linarith, fun N y hy ↦ ?_⟩
    obtain ⟨hy_po, hyN, hy_per⟩ := isPeriodicPseudoOrbit_iff.mp hy
    have hx_po : IsPeriodicPseudoOrbit f δ' N (unitCircleHomeo.symm ∘ y) :=
      isPeriodicPseudoOrbit_iff.mpr ⟨isPseudoOrbit_unconj_of_isPseudoOrbit f y hy_po,
        hyN, fun k ↦ by simp only [Function.comp_apply]; rw [hy_per k]⟩
    obtain ⟨p, ⟨k, hk, hper⟩, hp⟩ := hsh N (unitCircleHomeo.symm ∘ y) hx_po
    refine ⟨unitCircleHomeo p, ⟨k, hk, ?_⟩, shadows_circleConj_of_shadows f hp⟩
    dsimp only [Function.IsPeriodicPt, Function.IsFixedPt] at hper ⊢
    rw [circleConj_iterate_apply, hper]

/-- Limit shadowing transfers across `circleConj`. -/
theorem hasLimitShadowing_circleConj_iff (f : CircleMap) :
    HasLimitShadowing (circleConj f : Circle → Circle) ↔
      HasLimitShadowing (f : UnitAddCircle → UnitAddCircle) := by
  rw [hasLimitShadowing_iff, hasLimitShadowing_iff]
  constructor
  · intro h x hx
    obtain ⟨q, hq_lim⟩ := h (unitCircleHomeo ∘ x)
      ((isAsymptoticPseudoOrbit_circleConj_iff f x).mpr hx)
    exact ⟨unitCircleHomeo.symm q, tendsto_of_circleConj_tendsto f hq_lim⟩
  · intro h y hy
    have hy_eq : unitCircleHomeo ∘ (unitCircleHomeo.symm ∘ y) = y := funext fun n ↦
      unitCircleHomeo.apply_symm_apply (y n)
    obtain ⟨p, hp_lim⟩ := h (unitCircleHomeo.symm ∘ y)
      ((isAsymptoticPseudoOrbit_circleConj_iff f (unitCircleHomeo.symm ∘ y)).mp
        (hy_eq.symm ▸ hy))
    exact ⟨unitCircleHomeo p, tendsto_circleConj_of_tendsto f hp_lim⟩

/-- Classical shadowing transfers across `circleConj`. -/
theorem hasShadowingProperty_circleConj_iff (f : CircleMap) :
    HasShadowingProperty (circleConj f : Circle → Circle) ↔
      HasShadowingProperty (f : UnitAddCircle → UnitAddCircle) := by
  rw [hasShadowingProperty_iff, hasShadowingProperty_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ', hδ', hsh⟩ := h (4 * ε) (by linarith)
    refine ⟨δ' / (2 * Real.pi), div_pos hδ' (by positivity), fun x hx ↦ ?_⟩
    obtain ⟨q, hq⟩ := hsh (unitCircleHomeo ∘ x)
      (isPseudoOrbit_circleConj_of_isPseudoOrbit f x hx)
    exact ⟨unitCircleHomeo.symm q, shadows_of_circleConj_shadows f hq⟩
  · intro h ε hε
    obtain ⟨δ', hδ', hsh⟩ := h (ε / (2 * Real.pi)) (div_pos hε (by positivity))
    refine ⟨4 * δ', by linarith, fun y hy ↦ ?_⟩
    obtain ⟨p, hp⟩ := hsh (unitCircleHomeo.symm ∘ y)
      (isPseudoOrbit_unconj_of_isPseudoOrbit f y hy)
    exact ⟨unitCircleHomeo p, shadows_circleConj_of_shadows f hp⟩

/-- Genericity (`IsGeneric`) is invariant under homeomorphisms `φ : X ≃ₜ Y`. -/
theorem isGeneric_comp_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (P : Y → Prop) : IsGeneric (fun x ↦ P (φ x)) ↔ IsGeneric P := by
  rw [isGeneric_iff, isGeneric_iff]
  constructor
  · rintro ⟨S, hG, hD, hPS⟩
    refine ⟨φ '' S, ?_, φ.isDenseEmbedding.dense_image.mpr hD, ?_⟩
    · rw [show (φ '' S : Set Y) = φ.symm ⁻¹' S from φ.image_eq_preimage_symm S]
      exact hG.preimage φ.symm.continuous
    · rintro _ ⟨x, hx, rfl⟩
      exact hPS x hx
  · rintro ⟨T, hG, hD, hPT⟩
    refine ⟨φ ⁻¹' T, hG.preimage φ.continuous, ?_, fun x hx ↦ hPT (φ x) hx⟩
    have heq : φ ⁻¹' T = φ.symm '' T := by
      ext x
      exact ⟨fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩,
        fun ⟨y, hy, h⟩ ↦ by rw [mem_preimage, ← h, φ.apply_symm_apply]; exact hy⟩
    rw [heq]
    exact φ.symm.isDenseEmbedding.dense_image.mpr hD

end UniformMetricAndTransfer

end Papers.arxiv_2104_03999
