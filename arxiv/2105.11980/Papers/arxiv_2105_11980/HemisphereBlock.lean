module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "The Spherical
   Kapitza-Whitney Pendulum", arXiv:2105.11980, https://arxiv.org/abs/2105.11980, DOI:
   https://doi.org/10.1134/s1560354722010075. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.IsolatingBlock

/-!
# Upper-Hemisphere Isolating Block and Damped Pendulum Homotopy Target

Compact upper-hemisphere phase block, exit slice, outward push map, unforced damped spherical
pendulum reference field, and boundary-derivative strict isolating-block criterion on
`EuclideanSpace ℝ (Fin 4)` (`q 0 = θ`, `q 1 = φ`, `q 2 = p_θ`, `q 3 = p_φ`).

## Main declarations

- `Papers.arxiv_2105_11980.openHemisphereBlock`, `closedHemisphereBlock`,
  `hemisphereExitSet`, `hemisphereCenter`, `hemispherePush`: block geometry, exit slice, vertical
  equilibrium `(0, π / 2, 0, 0)`, and outward push (`closure_openHemisphereBlock_eq`,
  `mem_frontier_openHemisphereBlock_iff`, `hemispherePush_notMem_closure`).
- `Papers.arxiv_2105_11980.hasDerivAt_cos_mul_sin_of_kinematic`,
  `hasDerivAt_deriv_cos_mul_sin_of_kinematic`, `hasDerivAt_momentumQuad`: chain-rule identities.
- `Papers.arxiv_2105_11980.unforcedPendulumField`, `unforcedPendulumLinearEquiv`,
  `eq_hemisphereCenter_of_unforcedPendulumField_eq_zero`,
  `eq_hemisphereCenter_of_periodic_unforcedPendulumField`, `hasFDerivAt_unforcedPendulumField`.
- `Papers.arxiv_2105_11980.isParamStrictIsolatingBlock_openHemisphereBlock`,
  `exists_periodicSol_in_openHemisphereBlock`.

## Source correspondence

- Paper: Ivan Polekhin, *The Spherical Kapitza-Whitney Pendulum*, `arXiv:2105.11980`:
  - Section 3 (`\eqref{eq9}`, proof of Theorem 1): `openHemisphereBlock`,
    `closedHemisphereBlock`, `hemisphereExitSet`, `hemisphereCenter`, `hemispherePush`,
    `isParamStrictIsolatingBlock_openHemisphereBlock`, `exists_periodicSol_in_openHemisphereBlock`.
  - Section 5 (Lemmas 1–2 identities): `hasDerivAt_cos_mul_sin_of_kinematic`,
    `hasDerivAt_deriv_cos_mul_sin_of_kinematic`, `hasDerivAt_momentumQuad`.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2105_11980

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### 1. Upper-Hemisphere Phase Block, Exit Set, and Outward Push Map -/

section BlockGeometry

/-- Open upper-hemisphere phase block where `θ ∈ (-π / 2, π / 2)`, `φ ∈ (0, π)`,
`cos θ sin φ > δ`, and `(1 / 2) * (p_θ ^ 2 + p_φ ^ 2 / cos^2 θ) < c ^ 2`. -/
def openHemisphereBlock (c δ : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {q | q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ q 1 ∈ Ioo 0 Real.pi ∧
    δ < Real.cos (q 0) * Real.sin (q 1) ∧
    (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) < c ^ 2}

/-- Definitional equality for `openHemisphereBlock`. -/
theorem openHemisphereBlock_def (c δ : ℝ) : openHemisphereBlock c δ =
    {q | q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ q 1 ∈ Ioo 0 Real.pi ∧
      δ < Real.cos (q 0) * Real.sin (q 1) ∧
      (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) < c ^ 2} := by rfl

@[simp, grind =] theorem mem_openHemisphereBlock_iff {c δ : ℝ} {q : EuclideanSpace ℝ (Fin 4)} :
    q ∈ openHemisphereBlock c δ ↔ q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      q 1 ∈ Ioo 0 Real.pi ∧ δ < Real.cos (q 0) * Real.sin (q 1) ∧
      (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) < c ^ 2 := by rfl

/-- Closed upper-hemisphere phase block `M_{c, δ}` on `[-π / 2, π / 2] × [0, π]` defined by
`cos θ sin φ ≥ δ` and `(1 / 2) * (p_θ ^ 2 + p_φ ^ 2 / cos^2 θ) ≤ c ^ 2`. -/
def closedHemisphereBlock (c δ : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {q | q 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧ q 1 ∈ Icc 0 Real.pi ∧
    δ ≤ Real.cos (q 0) * Real.sin (q 1) ∧
    (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) ≤ c ^ 2}

/-- Definitional equality for `closedHemisphereBlock`. -/
theorem closedHemisphereBlock_def (c δ : ℝ) : closedHemisphereBlock c δ =
    {q | q 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧ q 1 ∈ Icc 0 Real.pi ∧
      δ ≤ Real.cos (q 0) * Real.sin (q 1) ∧
      (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) ≤ c ^ 2} := by rfl

@[simp, grind =] theorem mem_closedHemisphereBlock_iff {c δ : ℝ} {q : EuclideanSpace ℝ (Fin 4)} :
    q ∈ closedHemisphereBlock c δ ↔ q 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      q 1 ∈ Icc 0 Real.pi ∧ δ ≤ Real.cos (q 0) * Real.sin (q 1) ∧
      (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) ≤ c ^ 2 := by rfl

/-- Egress boundary slice `M^-_{c, δ}` of `closedHemisphereBlock c δ` where `cos θ sin φ = δ` and
`-p_θ sin θ sin φ + (p_φ / cos θ) cos φ ≤ 0`. -/
def hemisphereExitSet (c δ : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {q ∈ closedHemisphereBlock c δ | Real.cos (q 0) * Real.sin (q 1) = δ ∧
    -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) ≤ 0}

/-- Definitional equality for `hemisphereExitSet`. -/
theorem hemisphereExitSet_def (c δ : ℝ) : hemisphereExitSet c δ =
    {q ∈ closedHemisphereBlock c δ | Real.cos (q 0) * Real.sin (q 1) = δ ∧
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) +
        (q 3 / Real.cos (q 0)) * Real.cos (q 1) ≤ 0} := by rfl

@[simp, grind =] theorem mem_hemisphereExitSet_iff {c δ : ℝ} {q : EuclideanSpace ℝ (Fin 4)} :
    q ∈ hemisphereExitSet c δ ↔ q ∈ closedHemisphereBlock c δ ∧
      Real.cos (q 0) * Real.sin (q 1) = δ ∧
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) +
        (q 3 / Real.cos (q 0)) * Real.cos (q 1) ≤ 0 := by rfl

/-- Vertical upward equilibrium `(0, π / 2, 0, 0)` at the center of the upper-hemisphere block. -/
noncomputable def hemisphereCenter : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, Real.pi / 2, 0, 0]

/-- Definitional equality for `hemisphereCenter`. -/
theorem hemisphereCenter_def : hemisphereCenter = WithLp.toLp 2 ![0, Real.pi / 2, 0, 0] := by rfl

@[simp, grind =] theorem hemisphereCenter_zero : hemisphereCenter 0 = 0 := by rfl
@[simp, grind =] theorem hemisphereCenter_one : hemisphereCenter 1 = Real.pi / 2 := by rfl
@[simp, grind =] theorem hemisphereCenter_two : hemisphereCenter 2 = 0 := by rfl
@[simp, grind =] theorem hemisphereCenter_three : hemisphereCenter 3 = 0 := by rfl

/-- Outward radial push map `q ↦ hemisphereCenter + (1 + r) • (q - hemisphereCenter)`. -/
noncomputable def hemispherePush (r : ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) := hemisphereCenter + (1 + r) • (q - hemisphereCenter)

/-- Definitional equality for `hemispherePush`. -/
theorem hemispherePush_def (r : ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    hemispherePush r q = hemisphereCenter + (1 + r) • (q - hemisphereCenter) := by rfl

private noncomputable def rodVel (q : E4) : ℝ :=
  -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1)

private noncomputable def momentumQuad (q : E4) : ℝ :=
  (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2)

private lemma continuous_coord (i : Fin 4) : Continuous (fun q : E4 ↦ q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma continuousOn_momentumQuad {S : Set E4} (hS : ∀ q ∈ S, Real.cos (q 0) ≠ 0) :
    ContinuousOn momentumQuad S :=
  continuousOn_const.mul (((continuous_coord 2).pow 2).continuousOn.add
    (((continuous_coord 3).pow 2).continuousOn.div
      ((Real.continuous_cos.comp (continuous_coord 0)).pow 2).continuousOn
      fun q hq ↦ pow_ne_zero 2 (hS q hq)))

private lemma continuousOn_rodVel {S : Set E4} (hS : ∀ q ∈ S, Real.cos (q 0) ≠ 0) :
    ContinuousOn rodVel S :=
  ((((continuous_coord 2).neg.mul (Real.continuous_sin.comp (continuous_coord 0))).mul
    (Real.continuous_sin.comp (continuous_coord 1))).continuousOn).add
    (((continuous_coord 3).continuousOn.div
      (Real.continuous_cos.comp (continuous_coord 0)).continuousOn hS).mul
      (Real.continuous_cos.comp (continuous_coord 1)).continuousOn)

/-- Inclusion `openHemisphereBlock c δ ⊆ closedHemisphereBlock c δ`. -/
theorem openHemisphereBlock_subset_closedHemisphereBlock (c δ : ℝ) :
    openHemisphereBlock c δ ⊆ closedHemisphereBlock c δ := fun _ hq ↦
  ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2.1, hq.2.2.1.le, hq.2.2.2.le⟩

/-- Openness of `openHemisphereBlock c δ` in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOpen_openHemisphereBlock (c δ : ℝ) : IsOpen (openHemisphereBlock c δ) := by
  let U₀ : Set E4 := {q | q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} ∩
    {q | q 1 ∈ Ioo 0 Real.pi} ∩ {q | δ < Real.cos (q 0) * Real.sin (q 1)}
  have hU₀ : IsOpen U₀ := (((isOpen_Ioo.preimage (continuous_coord 0)).inter
    (isOpen_Ioo.preimage (continuous_coord 1))).inter (isOpen_lt continuous_const
      ((Real.continuous_cos.comp (continuous_coord 0)).mul
        (Real.continuous_sin.comp (continuous_coord 1)))))
  have heq : openHemisphereBlock c δ = U₀ ∩ momentumQuad ⁻¹' Iio (c ^ 2) := by
    ext q; simp [openHemisphereBlock_def, U₀, momentumQuad, and_assoc]
  rw [heq]
  exact (continuousOn_momentumQuad (S := U₀) fun _ hq ↦ (Real.cos_pos_of_mem_Ioo hq.1.1).ne')
    |>.isOpen_inter_preimage hU₀ isOpen_Iio

/-- Every point of `closedHemisphereBlock c δ` (`0 < δ`) satisfies `δ ≤ cos (q 0)`,
`δ ≤ sin (q 1)`, `q 0 ∈ (-π / 2, π / 2)`, and `q 1 ∈ (0, π)`. -/
theorem cos_ge_of_mem_closedHemisphereBlock {c δ : ℝ} (hδ : 0 < δ)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ closedHemisphereBlock c δ) :
    δ ≤ Real.cos (q 0) ∧ δ ≤ Real.sin (q 1) ∧
      q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ q 1 ∈ Ioo 0 Real.pi := by
  have hcos_ge := hq.2.2.1.trans (mul_le_of_le_one_right
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hq.1.1], hq.1.2⟩) (Real.sin_le_one (q 1)))
  have hsin_ge := hq.2.2.1.trans
    (mul_le_of_le_one_left (Real.sin_nonneg_of_mem_Icc hq.2.1) (Real.cos_le_one (q 0)))
  have hcos_pos := hδ.trans_le hcos_ge; have hsin_pos := hδ.trans_le hsin_ge
  refine ⟨hcos_ge, hsin_ge, ⟨lt_of_le_of_ne hq.1.1 fun h ↦ ?_, lt_of_le_of_ne hq.1.2 fun h ↦ ?_⟩,
    ⟨lt_of_le_of_ne hq.2.1.1 fun h ↦ ?_, lt_of_le_of_ne hq.2.1.2 fun h ↦ ?_⟩⟩
  · rw [← h, Real.cos_neg, Real.cos_pi_div_two] at hcos_pos; exact lt_irrefl 0 hcos_pos
  · rw [h, Real.cos_pi_div_two] at hcos_pos; exact lt_irrefl 0 hcos_pos
  · rw [← h, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos
  · rw [h, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos

private lemma norm_sq_le_of_bounds {c : ℝ} {q : E4}
    (hq0 : q 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hq1 : q 1 ∈ Icc 0 Real.pi)
    (hcos_pos : 0 < Real.cos (q 0)) (hmom : momentumQuad q ≤ c ^ 2) :
    ‖q‖ ≤ Real.sqrt ((Real.pi / 2) ^ 2 + Real.pi ^ 2 + 2 * c ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h0 : |q 0| ≤ Real.pi / 2 := abs_le.mpr hq0
  have h1 : |q 1| ≤ Real.pi := abs_le.mpr ⟨by linarith [hq1.1, Real.pi_pos], hq1.2⟩
  have hcos_sq_le : Real.cos (q 0) ^ 2 ≤ 1 := by
    nlinarith [Real.abs_cos_le_one (q 0), sq_abs (Real.cos (q 0)), abs_nonneg (Real.cos (q 0))]
  have hq3_le := (le_div_iff₀ (sq_pos_of_pos hcos_pos)).mpr
    (mul_le_of_le_one_right (sq_nonneg (q 3)) hcos_sq_le)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have h0_sq : q 0 ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    nlinarith [sq_abs (q 0), abs_nonneg (q 0), Real.pi_pos]
  have h1_sq : q 1 ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [sq_abs (q 1), abs_nonneg (q 1), Real.pi_pos]
  dsimp [momentumQuad] at hmom; linarith

/-- Boundedness of `openHemisphereBlock c δ`. -/
theorem isBounded_openHemisphereBlock (c δ : ℝ) : Bornology.IsBounded (openHemisphereBlock c δ) :=
  (Metric.isBounded_closedBall : Bornology.IsBounded
      (Metric.closedBall (0 : E4) (Real.sqrt ((Real.pi / 2) ^ 2 + Real.pi ^ 2 + 2 * c ^ 2))))
    |>.subset fun _ hq ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_sq_le_of_bounds
        (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2.1) (Real.cos_pos_of_mem_Ioo hq.1)
        hq.2.2.2.le

/-- Boundedness of `closedHemisphereBlock c δ` for `0 < δ`. -/
theorem isBounded_closedHemisphereBlock (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Bornology.IsBounded (closedHemisphereBlock c δ) :=
  (Metric.isBounded_closedBall : Bornology.IsBounded
      (Metric.closedBall (0 : E4) (Real.sqrt ((Real.pi / 2) ^ 2 + Real.pi ^ 2 + 2 * c ^ 2))))
    |>.subset fun _ hq ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_sq_le_of_bounds hq.1 hq.2.1
        (hδ.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ hq).1) hq.2.2.2

/-- Closedness of `closedHemisphereBlock c δ` for `0 < δ`. -/
theorem isClosed_closedHemisphereBlock (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsClosed (closedHemisphereBlock c δ) := by
  let S₀ : Set E4 := {q | q 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)} ∩
    {q | q 1 ∈ Icc 0 Real.pi} ∩ {q | δ ≤ Real.cos (q 0) * Real.sin (q 1)}
  have hS₀ : IsClosed S₀ := (((isClosed_Icc.preimage (continuous_coord 0)).inter
    (isClosed_Icc.preimage (continuous_coord 1))).inter (isClosed_le continuous_const
      ((Real.continuous_cos.comp (continuous_coord 0)).mul
        (Real.continuous_sin.comp (continuous_coord 1)))))
  have heq : closedHemisphereBlock c δ = S₀ ∩ momentumQuad ⁻¹' Iic (c ^ 2) := by
    ext q; simp [closedHemisphereBlock_def, S₀, momentumQuad, and_assoc]
  rw [heq]
  refine (continuousOn_momentumQuad (S := S₀) fun q hq ↦ ?_).preimage_isClosed_of_isClosed
    hS₀ isClosed_Iic
  have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hq.1.1.1], hq.1.1.2⟩
  exact (hδ.trans_le (hq.2.trans (mul_le_of_le_one_right hnn (Real.sin_le_one (q 1))))).ne'

/-- Compactness of `closedHemisphereBlock c δ` for `0 < δ`. -/
theorem isCompact_closedHemisphereBlock (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (closedHemisphereBlock c δ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_closedHemisphereBlock c hδ)
    (isBounded_closedHemisphereBlock c hδ)

/-- `hemisphereCenter` belongs to `openHemisphereBlock c δ` when `0 < c` and `δ < 1`. -/
theorem hemisphereCenter_mem_openHemisphereBlock {c δ : ℝ} (hc : 0 < c) (hδ1 : δ < 1) :
    hemisphereCenter ∈ openHemisphereBlock c δ := by
  rw [mem_openHemisphereBlock_iff]
  simp only [hemisphereCenter_zero, hemisphereCenter_one, hemisphereCenter_two,
    hemisphereCenter_three, Real.cos_zero, Real.sin_pi_div_two, mul_one]
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hδ1, by simp [sq_pos_of_pos hc]⟩

private lemma cos_mul_ge_and_gt {x c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hx : |x| < Real.pi / 2) :
    Real.cos x ≤ Real.cos (c * x) ∧ (x ≠ 0 → Real.cos x < Real.cos (c * x)) := by
  have hcx_le : c * |x| ≤ |x| := mul_le_of_le_one_left (abs_nonneg x) hc1.le
  have hx_mem : |x| ∈ Icc 0 Real.pi := ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩
  have hcx_mem : c * |x| ∈ Icc 0 Real.pi := ⟨by positivity, hcx_le.trans hx_mem.2⟩
  rw [← Real.cos_abs x, ← Real.cos_abs (c * x), abs_mul, abs_of_pos hc0]
  exact ⟨Real.strictAntiOn_cos.antitoneOn hcx_mem hx_mem hcx_le, fun hx0 ↦
    Real.strictAntiOn_cos hcx_mem hx_mem (mul_lt_of_lt_one_left (abs_pos.mpr hx0) hc1)⟩

private lemma mem_openHemisphereBlock_convexCombo {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {q : E4} (hq : q ∈ closedHemisphereBlock c δ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 - s) • q + s • hemisphereCenter ∈ openHemisphereBlock c δ := by
  have hbd := cos_ge_of_mem_closedHemisphereBlock hδ0 hq
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2; have h1s_lt : 1 - s < 1 := by linarith [hs.1]
  set z := (1 - s) • q + s • hemisphereCenter
  have hz0 : z 0 = (1 - s) * q 0 := by simp [z]
  have hz1 : z 1 = (1 - s) * (q 1 - Real.pi / 2) + Real.pi / 2 := by
    change (1 - s) * q 1 + s * (Real.pi / 2) = _; ring
  have hz0_mem : z 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [hz0]; constructor <;> nlinarith [hbd.2.2.1.1, hbd.2.2.1.2, Real.pi_pos]
  have hz1_mem : z 1 ∈ Ioo 0 Real.pi := by
    have hlin : z 1 = (1 - s) * q 1 + s * (Real.pi / 2) := by simp [z]
    rw [hlin]; constructor <;> nlinarith [hbd.2.2.2.1, hbd.2.2.2.2, hs.1, hs.2, Real.pi_pos]
  obtain ⟨hcos_le, hcos_gt⟩ := cos_mul_ge_and_gt h1s_pos h1s_lt (abs_lt.mpr hbd.2.2.1)
  rw [← hz0] at hcos_le hcos_gt
  let u : ℝ := q 1 - Real.pi / 2
  obtain ⟨hsin_le, hsin_gt⟩ := cos_mul_ge_and_gt (x := u) h1s_pos h1s_lt
    (abs_lt.mpr ⟨by dsimp [u]; linarith [hbd.2.2.2.1], by dsimp [u]; linarith [hbd.2.2.2.2]⟩)
  have hsin_q : Real.cos u = Real.sin (q 1) := by
    rw [← Real.sin_add_pi_div_two]; congr 1; dsimp [u]; ring
  have hsin_z : Real.cos ((1 - s) * u) = Real.sin (z 1) := by rw [hz1, Real.sin_add_pi_div_two]
  rw [hsin_q, hsin_z] at hsin_le hsin_gt
  have hrod_lt : δ < Real.cos (z 0) * Real.sin (z 1) := by
    by_cases hq0_ne : q 0 = 0
    · by_cases hq1_ne : q 1 = Real.pi / 2
      · rw [hz0, hq0_ne, mul_zero, Real.cos_zero, hz1, hq1_ne, sub_self, mul_zero, zero_add,
          Real.sin_pi_div_two, mul_one]; exact hδ1
      · exact hq.2.2.1.trans_lt (mul_lt_mul' hcos_le (hsin_gt (sub_ne_zero.mpr hq1_ne))
          (hδ0.le.trans hbd.2.1) ((hδ0.trans_le hbd.1).trans_le hcos_le))
    · exact hq.2.2.1.trans_lt (mul_lt_mul (hcos_gt hq0_ne) hsin_le
        (hδ0.trans_le hbd.2.1) ((hδ0.le.trans hbd.1).trans (hcos_gt hq0_ne).le))
  have hmom_lt : (1 / 2 : ℝ) * (z 2 ^ 2 + z 3 ^ 2 / Real.cos (z 0) ^ 2) < c ^ 2 := by
    have hcos_q_pos := hδ0.trans_le hbd.1
    have hdiv_le : q 3 ^ 2 / Real.cos (z 0) ^ 2 ≤ q 3 ^ 2 / Real.cos (q 0) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hcos_q_pos)
        (pow_le_pow_left₀ hcos_q_pos.le hcos_le 2)
    have heq : (1 / 2 : ℝ) * (z 2 ^ 2 + z 3 ^ 2 / Real.cos (z 0) ^ 2) =
        (1 - s) ^ 2 * ((1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (z 0) ^ 2)) := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hemisphereCenter_two,
        hemisphereCenter_three, mul_zero, add_zero]; ring
    have hstep : (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (z 0) ^ 2) ≤
        (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) := by gcongr
    rw [heq]
    refine (mul_le_mul_of_nonneg_left (hstep.trans hq.2.2.2) (sq_nonneg (1 - s))).trans_lt ?_
    simpa using mul_lt_mul_of_pos_right (by nlinarith : (1 - s) ^ 2 < 1) (sq_pos_of_pos hc)
  exact ⟨hz0_mem, hz1_mem, hrod_lt, hmom_lt⟩

/-- For `0 < c` and `0 < δ < 1`, `closure (openHemisphereBlock c δ) = closedHemisphereBlock c δ`. -/
theorem closure_openHemisphereBlock_eq {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    closure (openHemisphereBlock c δ) = closedHemisphereBlock c δ := by
  refine Subset.antisymm (closure_minimal (openHemisphereBlock_subset_closedHemisphereBlock c δ)
    (isClosed_closedHemisphereBlock c hδ0)) fun q hq ↦ ?_
  let γ : ℝ → E4 := fun s ↦ (1 - s) • q + s • hemisphereCenter
  have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hsub : Ioo (0 : ℝ) 1 ⊆ γ ⁻¹' closure (openHemisphereBlock c δ) := fun s hs ↦
    subset_closure (mem_openHemisphereBlock_convexCombo hc hδ0 hδ1 hq hs)
  have h0 : (0 : ℝ) ∈ γ ⁻¹' closure (openHemisphereBlock c δ) := closure_minimal hsub
    (isClosed_closure.preimage hγ_cont)
    (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
  simpa [γ] using h0

/-- For `0 < c` and `0 < δ < 1`, `frontier (openHemisphereBlock c δ)` equals
`closedHemisphereBlock c δ \ openHemisphereBlock c δ`. -/
theorem frontier_openHemisphereBlock_eq {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    frontier (openHemisphereBlock c δ) =
      closedHemisphereBlock c δ \ openHemisphereBlock c δ := by
  rw [frontier, closure_openHemisphereBlock_eq hc hδ0 hδ1,
    (isOpen_openHemisphereBlock c δ).interior_eq]

/-- Characterization of `frontier (openHemisphereBlock c δ)` (`0 < c`, `0 < δ < 1`). -/
theorem mem_frontier_openHemisphereBlock_iff {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {q : EuclideanSpace ℝ (Fin 4)} :
    q ∈ frontier (openHemisphereBlock c δ) ↔ q ∈ closedHemisphereBlock c δ ∧
      (Real.cos (q 0) * Real.sin (q 1) = δ ∨
        (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) = c ^ 2) := by
  rw [frontier_openHemisphereBlock_eq hc hδ0 hδ1, Set.mem_sdiff]
  refine and_congr_right fun hq ↦ ?_
  have hbd := cos_ge_of_mem_closedHemisphereBlock hδ0 hq
  rw [mem_openHemisphereBlock_iff]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hne; push Not at hne
    exact hnot ⟨hbd.2.2.1, hbd.2.2.2, lt_of_le_of_ne hq.2.2.1 hne.1.symm,
      lt_of_le_of_ne hq.2.2.2 hne.2⟩
  · rintro (hrod | hmom) hopen <;> [linarith [hopen.2.2.1]; linarith [hopen.2.2.2]]

/-- Closedness of `hemisphereExitSet c δ` for `0 < δ`. -/
theorem isClosed_hemisphereExitSet (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsClosed (hemisphereExitSet c δ) := by
  let S₁ : Set E4 := closedHemisphereBlock c δ ∩ {q | Real.cos (q 0) * Real.sin (q 1) = δ}
  have hS₁ : IsClosed S₁ := (isClosed_closedHemisphereBlock c hδ).inter
    (isClosed_eq ((Real.continuous_cos.comp (continuous_coord 0)).mul
      (Real.continuous_sin.comp (continuous_coord 1))) continuous_const)
  have heq : hemisphereExitSet c δ = S₁ ∩ rodVel ⁻¹' Iic 0 := by
    ext q; simp [hemisphereExitSet_def, S₁, rodVel, and_assoc]
  rw [heq]
  exact (continuousOn_rodVel (S := S₁) fun q hq ↦
    (hδ.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ hq.1).1).ne')
    |>.preimage_isClosed_of_isClosed hS₁ isClosed_Iic

/-- Inclusion `hemisphereExitSet c δ ⊆ frontier (openHemisphereBlock c δ)`. -/
theorem hemisphereExitSet_subset_frontier {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    hemisphereExitSet c δ ⊆ frontier (openHemisphereBlock c δ) := fun _ hq ↦
  (mem_frontier_openHemisphereBlock_iff hc hδ0 hδ1).mpr ⟨hq.1, Or.inl hq.2.1⟩

/-- Joint continuity of `Function.uncurry hemispherePush`. -/
theorem continuous_uncurry_hemispherePush : Continuous (uncurry hemispherePush) :=
  continuous_const.add ((continuous_const.add continuous_fst).smul
    (continuous_snd.sub continuous_const))

/-- At `r = 0`, `hemispherePush 0` equals the identity map `id`. -/
@[simp, grind =] theorem hemispherePush_zero : hemispherePush 0 = id := by
  ext q i; simp [hemispherePush_def]

/-- For `r > 0` and `y ∈ hemisphereExitSet c δ` (`0 < c`, `0 < δ < 1`), `hemispherePush r y`
lies strictly outside `closure (openHemisphereBlock c δ)`. -/
theorem hemispherePush_notMem_closure {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ hemisphereExitSet c δ) :
    hemispherePush r y ∉ closure (openHemisphereBlock c δ) := by
  rw [closure_openHemisphereBlock_eq hc hδ0 hδ1]; intro hz
  have h1r : 0 < 1 + r := by linarith
  let s := r / (1 + r)
  have hmem := mem_openHemisphereBlock_convexCombo hc hδ0 hδ1 hz
    ⟨div_pos hr h1r, (div_lt_one h1r).mpr (by linarith)⟩
  have hcomb : (1 - s) • hemispherePush r y + s • hemisphereCenter = y := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hemispherePush_def,
      PiLp.sub_apply]; dsimp [s]; field_simp [h1r.ne']; ring
  rw [hcomb] at hmem; linarith [hmem.2.2.1, hy.2.1]

end BlockGeometry

/-! ### 2. Chain-Rule Identities for Rod Height and Momentum Energy -/

section ChainRuleIdentities

private lemma hasDerivAt_coord4 {γ : ℝ → E4} {γ' : E4} {t : ℝ} (hγ : HasDerivAt γ γ' t)
    (i : Fin 4) : HasDerivAt (fun r ↦ γ r i) (γ' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

/-- First time derivative of `cos (γ r 0) * sin (γ r 1)` along a curve `γ` satisfying
`v 0 = γ t 2`, `v 1 = γ t 3 / cos (γ t 0) ^ 2`, and `cos (γ t 0) ≠ 0`. -/
theorem hasDerivAt_cos_mul_sin_of_kinematic {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (hγ : HasDerivAt γ v t) (hcos : Real.cos (γ t 0) ≠ 0)
    (hv0 : v 0 = γ t 2) (hv1 : v 1 = γ t 3 / Real.cos (γ t 0) ^ 2) :
    HasDerivAt (fun r ↦ Real.cos (γ r 0) * Real.sin (γ r 1))
      (-(γ t 2) * Real.sin (γ t 0) * Real.sin (γ t 1) +
        (γ t 3 / Real.cos (γ t 0)) * Real.cos (γ t 1)) t := by
  refine ((hasDerivAt_coord4 hγ 0).cos.mul (hasDerivAt_coord4 hγ 1).sin).congr_deriv ?_
  rw [hv0, hv1]; field_simp [hcos]

private lemma hasDerivAt_rodVel {γ : ℝ → E4} {v : E4} {t : ℝ} (hγ : HasDerivAt γ v t)
    (hcos : Real.cos (γ t 0) ≠ 0) (hv0 : v 0 = γ t 2) (hv1 : v 1 = γ t 3 / Real.cos (γ t 0) ^ 2) :
    HasDerivAt (fun r ↦ rodVel (γ r)) (-(v 2) * Real.sin (γ t 0) * Real.sin (γ t 1) +
      (v 3 / Real.cos (γ t 0)) * Real.cos (γ t 1) -
      γ t 2 ^ 2 * Real.cos (γ t 0) * Real.sin (γ t 1) -
      γ t 3 ^ 2 * Real.sin (γ t 1) / Real.cos (γ t 0) ^ 3) t := by
  have h0 := hasDerivAt_coord4 hγ 0; have h1 := hasDerivAt_coord4 hγ 1
  have h2 := hasDerivAt_coord4 hγ 2; have h3 := hasDerivAt_coord4 hγ 3
  refine (((h2.neg.mul h0.sin).mul h1.sin).add ((h3.div h0.cos hcos).mul h1.cos)).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply]; rw [hv0, hv1]; field_simp [hcos]; ring

/-- Second time derivative of `cos (γ r 0) * sin (γ r 1)` at `t` when `γ` satisfies `(γ' r) 0 =
γ r 2` and `(γ' r) 1 = γ r 3 / cos (γ r 0) ^ 2` eventually near `t` and `cos (γ t 0) ≠ 0`. -/
theorem hasDerivAt_deriv_cos_mul_sin_of_kinematic {γ G : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : ∀ᶠ r in 𝓝 t, HasDerivAt γ (G r) r ∧ G r 0 = γ r 2 ∧
      G r 1 = γ r 3 / Real.cos (γ r 0) ^ 2) (hcos : Real.cos (γ t 0) ≠ 0) :
    HasDerivAt (deriv (fun r ↦ Real.cos (γ r 0) * Real.sin (γ r 1)))
      (-(G t 2) * Real.sin (γ t 0) * Real.sin (γ t 1) +
        (G t 3 / Real.cos (γ t 0)) * Real.cos (γ t 1) -
        γ t 2 ^ 2 * Real.cos (γ t 0) * Real.sin (γ t 1) -
        γ t 3 ^ 2 * Real.sin (γ t 1) / Real.cos (γ t 0) ^ 3) t := by
  obtain ⟨hγ_t, hG0_t, hG1_t⟩ := hγ.self_of_nhds
  have hcos_ev : ∀ᶠ r in 𝓝 t, Real.cos (γ r 0) ≠ 0 :=
    (Real.continuous_cos.continuousAt.comp
      (hasDerivAt_coord4 hγ_t 0).continuousAt).eventually_ne hcos
  have hderiv_ev : deriv (fun r ↦ Real.cos (γ r 0) * Real.sin (γ r 1)) =ᶠ[𝓝 t]
      fun r ↦ rodVel (γ r) := by
    filter_upwards [hγ, hcos_ev] with r ⟨hγ_r, h0_r, h1_r⟩ hcos_r
    exact (hasDerivAt_cos_mul_sin_of_kinematic hγ_r hcos_r h0_r h1_r).deriv
  exact (hasDerivAt_rodVel hγ_t hcos hG0_t hG1_t).congr_of_eventuallyEq hderiv_ev

/-- First time derivative of `(1 / 2) * (γ r 2 ^ 2 + γ r 3 ^ 2 / cos (γ r 0) ^ 2)` along a
differentiable curve `γ` with `cos (γ t 0) ≠ 0`. -/
theorem hasDerivAt_momentumQuad {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (hγ : HasDerivAt γ v t) (hcos : Real.cos (γ t 0) ≠ 0) :
    HasDerivAt (fun r ↦ (1 / 2 : ℝ) * (γ r 2 ^ 2 + γ r 3 ^ 2 / Real.cos (γ r 0) ^ 2))
      (γ t 2 * v 2 + γ t 3 * v 3 / Real.cos (γ t 0) ^ 2 +
        γ t 3 ^ 2 * Real.sin (γ t 0) * v 0 / Real.cos (γ t 0) ^ 3) t := by
  have h0 := hasDerivAt_coord4 hγ 0; have h2 := hasDerivAt_coord4 hγ 2
  have hquot := (hasDerivAt_coord4 hγ 3).div h0.cos hcos
  have heq_fn : (fun r ↦ (1 / 2 : ℝ) * (γ r 2 ^ 2 + γ r 3 ^ 2 / Real.cos (γ r 0) ^ 2)) =
      fun r ↦ (1 / 2 : ℝ) * (γ r 2 * γ r 2 +
        (γ r 3 / Real.cos (γ r 0)) * (γ r 3 / Real.cos (γ r 0))) := by ext r; ring
  rw [heq_fn]
  refine (((h2.mul h2).add (hquot.mul hquot)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.div_apply]; field_simp [hcos]; ring

end ChainRuleIdentities

/-! ### 3. Unforced Damped Spherical Pendulum Reference Field -/

section UnforcedPendulum

private lemma continuous_toLp4 {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ f₃ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun x ↦ (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x] : E4)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i; exacts [h₀, h₁, h₂, h₃])

/-- Autonomous vector field of the unforced viscously damped inverted spherical pendulum
(`P_x = 0`, `P_z = 0`, `h' = 0`) in coordinates `(θ, φ, p_θ, p_φ)`. -/
noncomputable def unforcedPendulumField (μ : ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![q 2, q 3 / Real.cos (q 0) ^ 2,
    -(q 3 ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 - μ * q 2 + Real.sin (q 0) * Real.sin (q 1),
    -Real.cos (q 0) * Real.cos (q 1) - μ * q 3]

/-- Definitional equality for `unforcedPendulumField`. -/
theorem unforcedPendulumField_def (μ : ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    unforcedPendulumField μ q = WithLp.toLp 2 ![q 2, q 3 / Real.cos (q 0) ^ 2,
      -(q 3 ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 - μ * q 2 + Real.sin (q 0) * Real.sin (q 1),
      -Real.cos (q 0) * Real.cos (q 1) - μ * q 3] := by rfl

@[simp, grind =] theorem unforcedPendulumField_zero_apply (μ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : unforcedPendulumField μ q 0 = q 2 := by rfl
@[simp, grind =] theorem unforcedPendulumField_one_apply (μ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    unforcedPendulumField μ q 1 = q 3 / Real.cos (q 0) ^ 2 := by rfl
@[simp, grind =] theorem unforcedPendulumField_two_apply (μ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    unforcedPendulumField μ q 2 = -(q 3 ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 - μ * q 2 +
      Real.sin (q 0) * Real.sin (q 1) := by rfl
@[simp, grind =] theorem unforcedPendulumField_three_apply (μ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    unforcedPendulumField μ q 3 = -Real.cos (q 0) * Real.cos (q 1) - μ * q 3 := by rfl

/-- `hemisphereCenter = (0, π / 2, 0, 0)` is an equilibrium of `unforcedPendulumField μ`. -/
@[simp, grind =] theorem unforcedPendulumField_hemisphereCenter (μ : ℝ) :
    unforcedPendulumField μ hemisphereCenter = 0 := by ext i; fin_cases i <;> simp

/-- Smoothness (`ContDiffOn`) of `unforcedPendulumField μ` on `{q | cos (q 0) ≠ 0}`. -/
theorem contDiffOn_unforcedPendulumField (μ : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (unforcedPendulumField μ)
      {q : EuclideanSpace ℝ (Fin 4) | Real.cos (q 0) ≠ 0} := by
  let S : Set E4 := {q | Real.cos (q 0) ≠ 0}
  have hc (i : Fin 4) : ContDiffOn ℝ n (fun q : E4 ↦ q i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact hc 2
      · exact (hc 3).div ((hc 0).cos.pow 2) fun _ hq ↦ pow_ne_zero 2 hq
      · exact (((((hc 3).pow 2).neg.mul (hc 0).sin).div ((hc 0).cos.pow 3)
          fun _ hq ↦ pow_ne_zero 3 hq).sub (contDiffOn_const.mul (hc 2))).add
          ((hc 0).sin.mul (hc 1).sin)
      · exact ((hc 0).cos.neg.mul (hc 1).cos).sub (contDiffOn_const.mul (hc 3)))

/-- On `closedHemisphereBlock c δ` (`0 < δ`), `hemisphereCenter` is the unique zero of
`unforcedPendulumField μ`. -/
theorem eq_hemisphereCenter_of_unforcedPendulumField_eq_zero {c δ μ : ℝ} (hδ : 0 < δ)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ closedHemisphereBlock c δ)
    (h0 : unforcedPendulumField μ q = 0) : q = hemisphereCenter := by
  have hcos_pos := hδ.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ hq).1
  have hq2 : q 2 = 0 := by simpa using congrArg (fun v : E4 ↦ v 0) h0
  have hq3_div : q 3 / Real.cos (q 0) ^ 2 = 0 := by simpa using congrArg (fun v : E4 ↦ v 1) h0
  have hq3 : q 3 = 0 := (div_eq_zero_iff.mp hq3_div).resolve_right (pow_ne_zero 2 hcos_pos.ne')
  have heq3 : -Real.cos (q 0) * Real.cos (q 1) - μ * q 3 = 0 := by
    simpa using congrArg (fun v : E4 ↦ v 3) h0
  rw [hq3, mul_zero, sub_zero, neg_mul, neg_eq_zero] at heq3
  have hq1 : q 1 = Real.pi / 2 := Real.strictAntiOn_cos.injOn hq.2.1
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (((mul_eq_zero.mp heq3).resolve_left hcos_pos.ne').trans Real.cos_pi_div_two.symm)
  have heq2 : -(q 3 ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 - μ * q 2 +
      Real.sin (q 0) * Real.sin (q 1) = 0 := by simpa using congrArg (fun v : E4 ↦ v 2) h0
  rw [hq2, hq3, hq1, Real.sin_pi_div_two] at heq2
  have hq0 : q 0 = 0 := Real.strictMonoOn_sin.injOn hq.1
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ((by simpa using heq2 : Real.sin (q 0) = 0).trans Real.sin_zero.symm)
  ext i; fin_cases i <;> simp [hq0, hq1, hq2, hq3]

private noncomputable def pendulumMechEnergy (q : E4) : ℝ :=
  momentumQuad q + Real.cos (q 0) * Real.sin (q 1)

/-- **Energy dissipation and absence of non-constant periodic orbits**: for `0 < δ`, `0 < μ`, and
`0 < s`, any globally Lipschitz field `F₁` agreeing with `unforcedPendulumField μ` on
`closedHemisphereBlock c δ` has no periodic trajectory on `[0, s]` inside
`closedHemisphereBlock c δ` other than `hemisphereCenter`. -/
theorem eq_hemisphereCenter_of_periodic_unforcedPendulumField {c δ μ L s : ℝ}
    {F₁ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hδ : 0 < δ) (hμ : 0 < μ) (hs : 0 < s) (hF₁_cont : Continuous (uncurry F₁))
    (hF₁_lip : ∀ t x y, ‖F₁ t x - F₁ t y‖ ≤ L * ‖x - y‖)
    (hF₁_eq : ∀ t, ∀ y ∈ closedHemisphereBlock c δ, F₁ t y = unforcedPendulumField μ y)
    {q : EuclideanSpace ℝ (Fin 4)}
    (hstay : ∀ u ∈ Icc 0 s, ODE.nonautFlowGlobal F₁ 0 q u ∈ closedHemisphereBlock c δ)
    (hper : ODE.nonautFlowGlobal F₁ 0 q s = q) : q = hemisphereCenter := by
  let γ := ODE.nonautFlowGlobal F₁ 0 q
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (F₁ t (γ t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF₁_cont hF₁_lip 0 q
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ_d r).continuousAt
  let g : ℝ → ℝ := fun r ↦ pendulumMechEnergy (γ r)
  let g' : ℝ → ℝ := fun r ↦ -μ * (γ r 2 ^ 2 + γ r 3 ^ 2 / Real.cos (γ r 0) ^ 2)
  have hg_d : ∀ u ∈ Icc 0 s, HasDerivAt g (g' u) u := fun u hu ↦ by
    have hcos_pos : 0 < Real.cos (γ u 0) :=
      hδ.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ (hstay u hu)).1
    have hd := (hasDerivAt_momentumQuad (hγ_d u) hcos_pos.ne').add
      ((hasDerivAt_coord4 (hγ_d u) 0).cos.mul (hasDerivAt_coord4 (hγ_d u) 1).sin)
    rw [hF₁_eq u (γ u) (hstay u hu)] at hd
    refine hd.congr_deriv ?_
    simp only [g', unforcedPendulumField_zero_apply, unforcedPendulumField_one_apply,
      unforcedPendulumField_two_apply, unforcedPendulumField_three_apply]
    field_simp [hcos_pos.ne']; ring
  have hg_anti : AntitoneOn g (Icc 0 s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc 0 s)
      (fun u hu ↦ (hg_d u hu).continuousAt.continuousWithinAt) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu; exact (hg_d u (Ioo_subset_Icc_self hu)).hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hnn : 0 ≤ γ u 2 ^ 2 + γ u 3 ^ 2 / Real.cos (γ u 0) ^ 2 := by positivity
      dsimp [g']; nlinarith
  have hg_end : g s = g 0 := by simp [g, γ, hper]
  have hg_const : ∀ u ∈ Icc 0 s, g u = g 0 := fun u hu ↦
    le_antisymm (hg_anti (left_mem_Icc.mpr hs.le) hu hu.1)
      (hg_end ▸ hg_anti hu (right_mem_Icc.mpr hs.le) hu.2)
  have hmom_zero : ∀ u ∈ Ioo 0 s, γ u 2 = 0 ∧ γ u 3 = 0 := fun u hu ↦ by
    have hconst_nhds : g =ᶠ[𝓝 u] fun _ ↦ g 0 := by
      filter_upwards [Icc_mem_nhds hu.1 hu.2] with r hr using hg_const r hr
    have hzero : g' u = 0 := (hg_d u (Ioo_subset_Icc_self hu)).unique
      ((hasDerivAt_const u (g 0)).congr_of_eventuallyEq hconst_nhds)
    dsimp [g'] at hzero
    have hsum_zero := (mul_eq_zero.mp hzero).resolve_left (by linarith)
    have hcos_pos :=
      hδ.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ (hstay u (Ioo_subset_Icc_self hu))).1
    have hdiv_nn : 0 ≤ γ u 3 ^ 2 / Real.cos (γ u 0) ^ 2 := by positivity
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (γ u 2)]),
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by nlinarith)).resolve_right
        (pow_ne_zero 2 hcos_pos.ne'))⟩
  have hfield_zero : ∀ u ∈ Ioo 0 s, F₁ u (γ u) = 0 := fun u hu ↦ by
    have h23 := hmom_zero u hu
    have hc_ev (i : Fin 4) (hi : ∀ r ∈ Ioo 0 s, γ r i = 0) : F₁ u (γ u) i = 0 :=
      (hasDerivAt_coord4 (hγ_d u) i).unique ((hasDerivAt_const u 0).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr using hi r hr))
    have heq_f := hF₁_eq u (γ u) (hstay u (Ioo_subset_Icc_self hu))
    ext i; fin_cases i
    · simp [heq_f, h23.1]
    · simp [heq_f, h23.2]
    · exact hc_ev 2 fun r hr ↦ (hmom_zero r hr).1
    · exact hc_ev 3 fun r hr ↦ (hmom_zero r hr).2
  have hγ_const : ∀ i : Fin 4, γ 0 i = γ (s / 2) i := fun i ↦ by
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun r ↦ γ r i) (fun r ↦ F₁ r (γ r) i)
      (half_pos hs) (continuous_coord i |>.comp hγ_cont |>.continuousOn)
      fun u _ ↦ hasDerivAt_coord4 (hγ_d u) i
    have h0 : F₁ ξ (γ ξ) i = 0 := by
      simp [hfield_zero ξ ⟨hξ.1, hξ.2.trans (half_lt_self hs)⟩]
    rw [h0, eq_comm, div_eq_zero_iff] at hsl
    linarith [hsl.resolve_right (by linarith : s / 2 - 0 ≠ 0)]
  have hs2_oo : s / 2 ∈ Ioo 0 s := ⟨half_pos hs, half_lt_self hs⟩
  have hmid_eq := eq_hemisphereCenter_of_unforcedPendulumField_eq_zero hδ
    (hstay (s / 2) (Ioo_subset_Icc_self hs2_oo))
    ((hF₁_eq (s / 2) (γ (s / 2)) (hstay (s / 2) (Ioo_subset_Icc_self hs2_oo))).symm.trans
      (hfield_zero (s / 2) hs2_oo))
  exact (by ext i; simpa [γ] using hγ_const i : q = γ (s / 2)).trans hmid_eq

/-- Invertible Jacobian `Df(hemisphereCenter)` of `unforcedPendulumField μ` at
`(0, π / 2, 0, 0)`. -/
noncomputable def unforcedPendulumLinearEquiv (μ : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 ![v 2, v 3, v 0 - μ * v 2, v 1 - μ * v 3]
  invFun w := WithLp.toLp 2 ![w 2 + μ * w 0, w 3 + μ * w 1, w 0, w 1]
  map_add' a b := by
    ext i; fin_cases i <;>
      simp [PiLp.add_apply, Fin.isValue] <;> ring
  map_smul' c a := by
    ext i; fin_cases i <;>
      simp [PiLp.smul_apply, smul_eq_mul, Fin.isValue] <;> ring
  left_inv v := by
    ext i; fin_cases i <;> [(change v 0 - μ * v 2 + μ * v 2 = v 0; ring);
      (change v 1 - μ * v 3 + μ * v 3 = v 1; ring); rfl; rfl]
  right_inv w := by
    ext i; fin_cases i <;> [rfl; rfl; (change w 2 + μ * w 0 - μ * w 0 = w 2; ring);
      (change w 3 + μ * w 1 - μ * w 1 = w 3; ring)]
  continuous_toFun := continuous_toLp4 (continuous_coord 2) (continuous_coord 3)
    ((continuous_coord 0).sub (continuous_const.mul (continuous_coord 2)))
    ((continuous_coord 1).sub (continuous_const.mul (continuous_coord 3)))
  continuous_invFun := continuous_toLp4
    ((continuous_coord 2).add (continuous_const.mul (continuous_coord 0)))
    ((continuous_coord 3).add (continuous_const.mul (continuous_coord 1)))
    (continuous_coord 0) (continuous_coord 1)

@[simp, grind =] theorem unforcedPendulumLinearEquiv_zero_apply (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) : unforcedPendulumLinearEquiv μ v 0 = v 2 := by rfl
@[simp, grind =] theorem unforcedPendulumLinearEquiv_one_apply (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) : unforcedPendulumLinearEquiv μ v 1 = v 3 := by rfl
@[simp, grind =] theorem unforcedPendulumLinearEquiv_two_apply (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) : unforcedPendulumLinearEquiv μ v 2 = v 0 - μ * v 2 := by rfl
@[simp, grind =] theorem unforcedPendulumLinearEquiv_three_apply (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) : unforcedPendulumLinearEquiv μ v 3 = v 1 - μ * v 3 := by rfl

/-- Fréchet derivative of `unforcedPendulumField μ` at `hemisphereCenter = (0, π / 2, 0, 0)`. -/
theorem hasFDerivAt_unforcedPendulumField (μ : ℝ) :
    HasFDerivAt (unforcedPendulumField μ)
      (unforcedPendulumLinearEquiv μ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      hemisphereCenter := by
  let x₀ := hemisphereCenter
  let p : Fin 4 → E4 →L[ℝ] ℝ := fun i ↦ (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toContinuousLinearMap
  have hp (i : Fin 4) : HasFDerivAt (fun q : E4 ↦ q i) (p i) x₀ := (p i).hasFDerivAt
  have hcos0 := (hp 0).cos; have hsin0 := (hp 0).sin
  have hcos1 := (hp 1).cos; have hsin1 := (hp 1).sin
  have hden2 := hcos0.mul hcos0
  have hinv2 := (hasDerivAt_inv
    (by simp [x₀] : Real.cos (x₀ 0) * Real.cos (x₀ 0) ≠ 0)).comp_hasFDerivAt x₀ hden2
  have hd1 : HasFDerivAt (fun q : E4 ↦ q 3 / Real.cos (q 0) ^ 2) (p 3) x₀ :=
    (((hp 3).mul hinv2).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp [div_eq_mul_inv, sq])).congr_fderiv (by ext v; simp [x₀, p])
  have hinv3 := (hasDerivAt_inv
    (by simp [x₀] : (Real.cos (x₀ 0) * Real.cos (x₀ 0)) * Real.cos (x₀ 0) ≠ 0)).comp_hasFDerivAt
      x₀ (hden2.mul hcos0)
  have hd2 : HasFDerivAt (fun q : E4 ↦ -(q 3 ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 -
      μ * q 2 + Real.sin (q 0) * Real.sin (q 1)) (p 0 - μ • p 2) x₀ :=
    (((((((hp 3).mul (hp 3)).neg.mul hsin0).mul hinv3).sub ((hp 2).const_mul μ)).add
      (hsin0.mul hsin1)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
        ring)).congr_fderiv (by ext v; simp [x₀, p]; ring)
  have hd3 : HasFDerivAt (fun q : E4 ↦ -Real.cos (q 0) * Real.cos (q 1) - μ * q 3)
      (p 1 - μ • p 3) x₀ :=
    (((hcos0.neg.mul hcos1).sub ((hp 3).const_mul μ)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]))
      |>.congr_fderiv (by ext v; simp [x₀, p])
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm
  have hpi : HasFDerivAt (fun q : E4 ↦ ![q 2, q 3 / Real.cos (q 0) ^ 2,
      -(q 3 ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 - μ * q 2 + Real.sin (q 0) * Real.sin (q 1),
      -Real.cos (q 0) * Real.cos (q 1) - μ * q 3])
      (ContinuousLinearMap.pi ![p 2, p 3, p 0 - μ • p 2, p 1 - μ • p 3]) x₀ :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [hp 2, hd1, hd2, hd3]
  exact (e.hasFDerivAt.comp x₀ hpi).congr_fderiv (by ext v i; fin_cases i <;> simp [e, p])

end UnforcedPendulum

/-! ### 4. Strict Isolating Block Criterion and Periodic-Orbit Homotopy -/

section IsolatingBlockCriterion

private lemma exists_Ioo_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hf : HasDerivAt f f' t₀) (hf' : f' < 0) : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, f (t₀ + s) < f t₀ := by
  have hmem := hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hf')
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
  obtain ⟨ε, hε, hlt⟩ := hmem; refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hsl : s⁻¹ * (f (t₀ + s) - f t₀) < 0 :=
    hlt (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
  have hmul := mul_lt_mul_of_pos_left hsl hs.1
  rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul] at hmul; linarith

private lemma exists_Ioo_lt_left_of_hasDerivAt_pos {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hf : HasDerivAt f f' t₀) (hf' : 0 < f') : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, f (t₀ - s) < f t₀ := by
  have hcomp : HasDerivAt (fun s ↦ f (t₀ - s)) (f' * (-1)) 0 :=
    (by simpa only [sub_zero] using hf : HasDerivAt f f' (t₀ - 0)).comp 0
      ((hasDerivAt_id 0).const_sub t₀)
  simpa using exists_Ioo_lt_of_hasDerivAt_neg hcomp (by linarith)

private lemma exists_Ioc_le_of_le_and_deriv_neg {f : ℝ → ℝ} {t₁ C : ℝ}
    (hcont : ContinuousAt f t₁) (hle : f t₁ ≤ C)
    (hd : f t₁ = C → ∃ f' < 0, HasDerivAt f f' t₁) :
    ∃ η > 0, ∀ r ∈ Ioc t₁ (t₁ + η), f r ≤ C := by
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (gt_mem_nhds hlt))
    refine ⟨η / 2, half_pos hη, fun r hr ↦ (hball (Metric.mem_ball.mpr ?_)).le⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith only [hr.2, hη]
  · obtain ⟨f', hf'_neg, hf_d⟩ := hd heq
    obtain ⟨η, hη, hlt_d⟩ := exists_Ioo_lt_of_hasDerivAt_neg hf_d hf'_neg
    refine ⟨η / 2, half_pos hη, fun r hr ↦ ?_⟩
    have hstep := hlt_d (r - t₁) ⟨sub_pos.mpr hr.1, by linarith only [hr.2, hη]⟩
    rw [show t₁ + (r - t₁) = r by ring, heq] at hstep; exact hstep.le

private lemma strict_egress_openHemisphereBlock {G : ℝ → E4 → E4} {U : Set E4}
    {c δ L t₀ : ℝ} {x : E4} (hδ0 : 0 < δ) (hG_cont : Continuous (uncurry G))
    (hG_lip : ∀ t x y, ‖G t x - G t y‖ ≤ L * ‖x - y‖) (hU_open : IsOpen U)
    (hU_sub : {q ∈ closedHemisphereBlock c δ | Real.cos (q 0) * Real.sin (q 1) = δ} ⊆ U)
    (hG_kin : ∀ t : ℝ, ∀ q ∈ U, G t q 0 = q 2 ∧ G t q 1 = q 3 / Real.cos (q 0) ^ 2)
    (hrod_dd : rodVel x = 0 → -(G t₀ x 2) * Real.sin (x 0) * Real.sin (x 1) +
      (G t₀ x 3 / Real.cos (x 0)) * Real.cos (x 1) - x 2 ^ 2 * Real.cos (x 0) * Real.sin (x 1) -
      x 3 ^ 2 * Real.sin (x 1) / Real.cos (x 0) ^ 3 < 0) (hx : x ∈ hemisphereExitSet c δ) :
    ∃ ε > 0, ∀ s ∈ Ioo 0 ε, ODE.nonautFlowGlobal G t₀ x (t₀ + s) ∉ closedHemisphereBlock c δ := by
  let γ := ODE.nonautFlowGlobal G t₀ x
  have hγ_d := ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip t₀ x
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ_d r).continuousAt
  have hx_bd := cos_ge_of_mem_closedHemisphereBlock hδ0 hx.1
  have hx_cos := hδ0.trans_le hx_bd.1; have hx_U : x ∈ U := hU_sub ⟨hx.1, hx.2.1⟩
  let V := U ∩ {q : E4 | q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  have hV_open : IsOpen V := hU_open.inter (isOpen_Ioo.preimage (continuous_coord 0))
  have ht₀_pre : t₀ ∈ γ ⁻¹' V := by
    change γ t₀ ∈ V; simpa [γ, V] using ⟨hx_U, hx_bd.2.2.1⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp ((hV_open.preimage hγ_cont).mem_nhds ht₀_pre)
  have hg_d : ∀ r ∈ Ioo (t₀ - η) (t₀ + η),
      HasDerivAt (fun u ↦ Real.cos (γ u 0) * Real.sin (γ u 1)) (rodVel (γ r)) r := fun r hr ↦ by
    have hr_V : γ r ∈ V := hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    obtain ⟨hk0, hk1⟩ := hG_kin r (γ r) hr_V.1
    exact hasDerivAt_cos_mul_sin_of_kinematic (hγ_d r) (Real.cos_pos_of_mem_Ioo hr_V.2).ne' hk0 hk1
  have hvel_le : rodVel x ≤ 0 := hx.2.2
  rcases hvel_le.lt_or_eq with hvel_neg | hvel_zero
  · obtain ⟨ε, hε, hlt⟩ := exists_Ioo_lt_of_hasDerivAt_neg
      (by simpa [γ] using hg_d t₀ ⟨by linarith, by linarith⟩) hvel_neg
    refine ⟨ε, hε, fun s hs hcl ↦ ?_⟩
    have hinit : Real.cos (γ t₀ 0) * Real.sin (γ t₀ 1) = δ := by simpa [γ] using hx.2.1
    linarith [hlt s hs, hcl.2.2.1, hinit]
  · obtain ⟨hk0_x, hk1_x⟩ := hG_kin t₀ x hx_U
    have hdd0 : HasDerivAt (fun u ↦ rodVel (γ u)) (-(G t₀ x 2) * Real.sin (x 0) * Real.sin (x 1) +
        (G t₀ x 3 / Real.cos (x 0)) * Real.cos (x 1) - x 2 ^ 2 * Real.cos (x 0) * Real.sin (x 1) -
        x 3 ^ 2 * Real.sin (x 1) / Real.cos (x 0) ^ 3) t₀ := by
      simpa [γ] using hasDerivAt_rodVel (hγ_d t₀)
        (by simpa [γ] using hx_cos.ne') (by simpa [γ] using hk0_x) (by simpa [γ] using hk1_x)
    obtain ⟨ε₁, hε₁, hvel_lt⟩ := exists_Ioo_lt_of_hasDerivAt_neg hdd0 (hrod_dd hvel_zero)
    refine ⟨min η ε₁, lt_min hη hε₁, fun s hs hcl ↦ ?_⟩
    have hs_η := hs.2.trans_le (min_le_left _ _); have hs_ε₁ := hs.2.trans_le (min_le_right _ _)
    have ht_lt : t₀ < t₀ + s := by linarith [hs.1]
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope
      (fun u ↦ Real.cos (γ u 0) * Real.sin (γ u 1)) (fun u ↦ rodVel (γ u)) ht_lt
      (fun u hu ↦ (hg_d u ⟨by linarith [hu.1, hη], by linarith [hu.2, hs_η]⟩).continuousAt
        |>.continuousWithinAt)
      (fun u hu ↦ hg_d u ⟨by linarith [hu.1, hη], by linarith [hu.2, hs_η]⟩)
    have hξ_vel : rodVel (γ ξ) < 0 := by
      have hstep := hvel_lt (ξ - t₀) ⟨by linarith [hξ.1], by linarith [hξ.2, hs_ε₁]⟩
      have hinit_v : rodVel (γ t₀) = 0 := by simpa [γ] using hvel_zero
      rw [show t₀ + (ξ - t₀) = ξ by ring, hinit_v] at hstep; exact hstep
    have hinit_g : Real.cos (γ t₀ 0) * Real.sin (γ t₀ 1) = δ := by simpa [γ] using hx.2.1
    rw [hinit_g, add_sub_cancel_left, eq_div_iff hs.1.ne'] at hsl
    linarith [mul_neg_of_neg_of_pos hξ_vel hs.1, hcl.2.2.1]

private lemma stay_in_closedHemisphereBlock_of_tube {G : ℝ → E4 → E4} {U W₀ W₁ : Set E4}
    {c δ L s : ℝ} {x₀ y : E4} (hδ0 : 0 < δ) (hs_pos : 0 < s) (hG_cont : Continuous (uncurry G))
    (hG_lip : ∀ t x y, ‖G t x - G t y‖ ≤ L * ‖x - y‖)
    (hG_kin : ∀ t : ℝ, ∀ q ∈ U, G t q 0 = q 2 ∧ G t q 1 = q 3 / Real.cos (q 0) ^ 2)
    (hmom_d : ∀ t : ℝ, ∀ q ∈ closedHemisphereBlock c δ, momentumQuad q = c ^ 2 →
      q 2 * G t q 2 + q 3 * G t q 3 / Real.cos (q 0) ^ 2 +
        q 3 ^ 2 * Real.sin (q 0) * G t q 0 / Real.cos (q 0) ^ 3 < 0)
    (hW₀_def : W₀ = {q | q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ q 1 ∈ Ioo 0 Real.pi})
    (hW₁_def : W₁ = if Real.cos (x₀ 0) * Real.sin (x₀ 1) = δ then
        U ∩ (W₀ ∩ rodVel ⁻¹' Ioi 0) else {q | δ < Real.cos (q 0) * Real.sin (q 1)})
    (hy : y ∈ closedHemisphereBlock c δ)
    (hγ_Vt : ∀ r ∈ Icc 0 s, ODE.nonautFlowGlobal G 0 y r ∈ W₀ ∩ W₁) :
    ODE.nonautFlowGlobal G 0 y s ∈ closedHemisphereBlock c δ := by
  let γ := ODE.nonautFlowGlobal G 0 y
  have hγ_d := ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip 0 y
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ_d r).continuousAt
  let A : Set ℝ := {r ∈ Icc 0 s | ∀ u ∈ Icc 0 r, γ u ∈ closedHemisphereBlock c δ}
  have h0_A : (0 : ℝ) ∈ A := ⟨left_mem_Icc.mpr hs_pos.le, fun u hu ↦ by
    rw [le_antisymm hu.2 hu.1]; simpa [γ] using hy⟩
  have hbdd_A : BddAbove A := ⟨s, fun _ hr ↦ hr.1.2⟩
  set t₁ := sSup A
  have ht₁_ge := le_csSup hbdd_A h0_A; have ht₁_le := csSup_le ⟨0, h0_A⟩ fun _ hr ↦ hr.1.2
  have ht₁_stay : ∀ u ∈ Icc 0 t₁, γ u ∈ closedHemisphereBlock c δ := fun u hu ↦ by
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · rcases ht₁_ge.eq_or_lt with h0_eq | ht₁_pos
      · rw [show t₁ = 0 from h0_eq.symm]; simpa [γ] using hy
      · have hsub_ico : Ico 0 t₁ ⊆ γ ⁻¹' closedHemisphereBlock c δ := fun r hr ↦ by
          obtain ⟨w, hwA, hrw⟩ := (lt_csSup_iff hbdd_A ⟨0, h0_A⟩).mp hr.2
          exact hwA.2 r ⟨hr.1, hrw.le⟩
        exact closure_minimal hsub_ico ((isClosed_closedHemisphereBlock c hδ0).preimage hγ_cont)
          (by rw [closure_Ico ht₁_pos.ne]; exact right_mem_Icc.mpr ht₁_pos.le)
    · obtain ⟨w, hwA, huw⟩ := (lt_csSup_iff hbdd_A ⟨0, h0_A⟩).mp hu_lt
      exact hwA.2 u ⟨hu.1, huw.le⟩
  by_contra hnot_s
  have ht₁_lt_s : t₁ < s := lt_of_le_of_ne ht₁_le fun heq ↦
    hnot_s (ht₁_stay s ⟨hs_pos.le, heq.symm.le⟩)
  have hγ_t₁_cl := ht₁_stay t₁ ⟨ht₁_ge, le_rfl⟩
  have hcos_t₁ := hδ0.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ0 hγ_t₁_cl).1
  obtain ⟨η_K, hη_K, hK_loc⟩ := exists_Ioc_le_of_le_and_deriv_neg
    (hasDerivAt_momentumQuad (hγ_d t₁) hcos_t₁.ne').continuousAt hγ_t₁_cl.2.2.2
    fun hK_eq ↦ ⟨_, hmom_d t₁ (γ t₁) hγ_t₁_cl hK_eq, hasDerivAt_momentumQuad (hγ_d t₁) hcos_t₁.ne'⟩
  have hex_g : ∃ η_g > 0, ∀ r ∈ Ioc t₁ (t₁ + η_g), r ≤ s →
      δ ≤ Real.cos (γ r 0) * Real.sin (γ r 1) := by
    by_cases hrod_x₀ : Real.cos (x₀ 0) * Real.sin (x₀ 1) = δ
    · have hg_cont : Continuous (fun r ↦ -(Real.cos (γ r 0) * Real.sin (γ r 1))) :=
        ((Real.continuous_cos.comp (continuous_coord 0 |>.comp hγ_cont)).mul
          (Real.continuous_sin.comp (continuous_coord 1 |>.comp hγ_cont))).neg
      obtain ⟨η_g, hη_g, hle_neg⟩ := exists_Ioc_le_of_le_and_deriv_neg hg_cont.continuousAt
        (neg_le_neg hγ_t₁_cl.2.2.1) fun _ ↦ by
          have ht₁_W₁ := (hγ_Vt t₁ ⟨ht₁_ge, ht₁_lt_s.le⟩).2
          rw [hW₁_def] at ht₁_W₁; simp only [hrod_x₀, ↓reduceIte] at ht₁_W₁
          obtain ⟨hk0, hk1⟩ := hG_kin t₁ (γ t₁) ht₁_W₁.1
          exact ⟨-(rodVel (γ t₁)), neg_lt_zero.mpr ht₁_W₁.2.2,
            (hasDerivAt_cos_mul_sin_of_kinematic (hγ_d t₁) hcos_t₁.ne' hk0 hk1).neg⟩
      exact ⟨η_g, hη_g, fun r hr _ ↦ neg_le_neg_iff.mp (hle_neg r hr)⟩
    · refine ⟨1, zero_lt_one, fun r hr hrs ↦ ?_⟩
      have hr_W₁ := (hγ_Vt r ⟨ht₁_ge.trans hr.1.le, hrs⟩).2
      rw [hW₁_def] at hr_W₁; simp only [hrod_x₀, ↓reduceIte] at hr_W₁; exact hr_W₁.le
  obtain ⟨η_g, hη_g, hg_loc⟩ := hex_g
  let t₂ := min s (t₁ + min η_K η_g)
  have ht₁_lt_t₂ : t₁ < t₂ := lt_min ht₁_lt_s (lt_add_of_pos_right t₁ (lt_min hη_K hη_g))
  have ht₂_A : t₂ ∈ A := by
    refine ⟨⟨ht₁_ge.trans ht₁_lt_t₂.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
    by_cases hut₁ : u ≤ t₁
    · exact ht₁_stay u ⟨hu.1, hut₁⟩
    · have hu_gt : t₁ < u := not_le.mp hut₁; have hu_s : u ≤ s := hu.2.trans (min_le_left _ _)
      have hu_t₂ : u ≤ t₁ + min η_K η_g := hu.2.trans (min_le_right _ _)
      have hu_W₀ := (hγ_Vt u ⟨hu.1, hu_s⟩).1; rw [hW₀_def] at hu_W₀
      exact ⟨Ioo_subset_Icc_self hu_W₀.1, Ioo_subset_Icc_self hu_W₀.2,
        hg_loc u ⟨hu_gt, by linarith only [hu_t₂, min_le_right η_K η_g]⟩ hu_s,
        hK_loc u ⟨hu_gt, by linarith only [hu_t₂, min_le_left η_K η_g]⟩⟩
  exact ht₁_lt_t₂.not_ge (le_csSup hbdd_A ht₂_A)

private lemma min_half_mem_Ioo_Icc {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    min (ε / 2) (t / 2) ∈ Ioo 0 ε ∧ t - min (ε / 2) (t / 2) ∈ Icc 0 t :=
  ⟨⟨lt_min (half_pos hε) (half_pos ht), (min_le_left _ _).trans_lt (half_lt_self hε)⟩,
    ⟨by linarith [min_le_right (ε / 2) (t / 2)], by linarith [lt_min (half_pos hε) (half_pos ht)]⟩⟩

/-- **Strict isolating-block criterion on `openHemisphereBlock c δ`**: if a parametric globally
Lipschitz vector field `F` satisfies `θ' = p_θ`, `φ' = p_φ / cos^2 θ` on an open neighborhood `U`
of `{q ∈ closedHemisphereBlock c δ | cos θ sin φ = δ}`, has strictly negative second derivative of
`cos θ sin φ` at grazing boundary points, and has strictly negative momentum-energy derivative on
`(1 / 2) * (p_θ ^ 2 + p_φ ^ 2 / cos^2 θ) = c ^ 2`, then
`(openHemisphereBlock c δ, hemisphereExitSet c δ)` is a strict isolating block for `F`. -/
theorem isParamStrictIsolatingBlock_openHemisphereBlock {P : Type*} [TopologicalSpace P]
    {F : P → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {S : Set P} {U : Set (EuclideanSpace ℝ (Fin 4))} {c δ L : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hF_cont : ContinuousOn
      (fun q : P × ℝ × EuclideanSpace ℝ (Fin 4) ↦ F q.1 q.2.1 q.2.2) (S ×ˢ univ ×ˢ univ))
    (hF_lip : ∀ p ∈ S, ∀ t x y, ‖F p t x - F p t y‖ ≤ L * ‖x - y‖) (hU_open : IsOpen U)
    (hU_sub : {q ∈ closedHemisphereBlock c δ | Real.cos (q 0) * Real.sin (q 1) = δ} ⊆ U)
    (hF_kin : ∀ p ∈ S, ∀ t : ℝ, ∀ q ∈ U, F p t q 0 = q 2 ∧ F p t q 1 = q 3 / Real.cos (q 0) ^ 2)
    (hrod_dd : ∀ p ∈ S, ∀ t : ℝ, ∀ q ∈ closedHemisphereBlock c δ,
      Real.cos (q 0) * Real.sin (q 1) = δ →
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
      -(F p t q 2) * Real.sin (q 0) * Real.sin (q 1) +
        (F p t q 3 / Real.cos (q 0)) * Real.cos (q 1) -
        q 2 ^ 2 * Real.cos (q 0) * Real.sin (q 1) -
        q 3 ^ 2 * Real.sin (q 1) / Real.cos (q 0) ^ 3 < 0)
    (hmom_d : ∀ p ∈ S, ∀ t : ℝ, ∀ q ∈ closedHemisphereBlock c δ,
      (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) = c ^ 2 →
      q 2 * F p t q 2 + q 3 * F p t q 3 / Real.cos (q 0) ^ 2 +
        q 3 ^ 2 * Real.sin (q 0) * F p t q 0 / Real.cos (q 0) ^ 3 < 0) :
    ODE.IsParamStrictIsolatingBlock F S (openHemisphereBlock c δ) (hemisphereExitSet c δ) := by
  have hFp_cont : ∀ {p : P}, p ∈ S → Continuous (uncurry (F p)) := fun hp ↦
    hF_cont.comp_continuous (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      fun _ ↦ ⟨hp, mem_univ _, mem_univ _⟩
  have hcl_eq := closure_openHemisphereBlock_eq hc hδ0 hδ1
  rw [ODE.isParamStrictIsolatingBlock_iff]
  refine ⟨⟨isOpen_openHemisphereBlock c δ, isBounded_openHemisphereBlock c δ,
    isClosed_hemisphereExitSet c hδ0, hemisphereExitSet_subset_frontier hc hδ0 hδ1⟩,
    fun p hp x hx t₀ ↦ ?_, fun p hp x hx t ht hstay hmem ↦ ?_, fun p₀ hp₀ x₀ hx₀ ↦ ?_⟩
  · rw [hcl_eq]
    exact strict_egress_openHemisphereBlock hδ0 (hFp_cont hp) (hF_lip p hp) hU_open hU_sub
      (hF_kin p hp) (fun h0 ↦ hrod_dd p hp t₀ x hx.1 hx.2.1 h0) hx
  · rw [hcl_eq] at hx hstay; let γ := ODE.nonautFlowGlobal (F p) 0 x
    have hγ_d := ODE.hasDerivAt_nonautFlowGlobal (hFp_cont hp) (hF_lip p hp) 0 x
    obtain ⟨hfr, hnot_exit⟩ := hmem
    rw [mem_frontier_openHemisphereBlock_iff hc hδ0 hδ1] at hfr
    have hcos_t := hδ0.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ0 hfr.1).1
    rcases hfr.2 with hrod_eq | hmom_eq
    · have hvel_pos : 0 < rodVel (γ t) := by
        by_contra hle; exact hnot_exit ⟨hfr.1, hrod_eq, not_lt.mp hle⟩
      obtain ⟨hk0, hk1⟩ := hF_kin p hp t (γ t) (hU_sub ⟨hfr.1, hrod_eq⟩)
      obtain ⟨ε, hε, hlt⟩ := exists_Ioo_lt_left_of_hasDerivAt_pos
        (hasDerivAt_cos_mul_sin_of_kinematic (hγ_d t) hcos_t.ne' hk0 hk1) hvel_pos
      obtain ⟨hs, hts⟩ := min_half_mem_Ioo_Icc hε ht
      linarith [hlt _ hs, hrod_eq, (hstay _ hts).2.2.1]
    · obtain ⟨ε, hε, hlt⟩ := exists_Ioo_lt_left_of_hasDerivAt_pos
        (hasDerivAt_momentumQuad (hγ_d t) hcos_t.ne').neg
        (neg_pos.mpr (hmom_d p hp t (γ t) hfr.1 hmom_eq))
      obtain ⟨hs, hts⟩ := min_half_mem_Ioo_Icc hε ht
      linarith [neg_lt_neg_iff.mp (hlt _ hs), hmom_eq, (hstay _ hts).2.2.2]
  · rw [hcl_eq] at hx₀ ⊢
    have hx₀_bd := cos_ge_of_mem_closedHemisphereBlock hδ0 hx₀.1
    let W₀ : Set E4 := {q | q 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ q 1 ∈ Ioo 0 Real.pi}
    have hW₀_open : IsOpen W₀ :=
      (isOpen_Ioo.preimage (continuous_coord 0)).inter (isOpen_Ioo.preimage (continuous_coord 1))
    let W₁ : Set E4 := if Real.cos (x₀ 0) * Real.sin (x₀ 1) = δ then
        U ∩ (W₀ ∩ rodVel ⁻¹' Ioi 0) else {q | δ < Real.cos (q 0) * Real.sin (q 1)}
    have hW₁_open : IsOpen W₁ := by
      dsimp only [W₁]; split_ifs
      · exact hU_open.inter ((continuousOn_rodVel (S := W₀) fun _ hq ↦
          (Real.cos_pos_of_mem_Ioo hq.1).ne').isOpen_inter_preimage hW₀_open isOpen_Ioi)
      · exact isOpen_lt continuous_const ((Real.continuous_cos.comp (continuous_coord 0)).mul
          (Real.continuous_sin.comp (continuous_coord 1)))
    have hx₀_W₁ : x₀ ∈ W₁ := by
      dsimp only [W₁]; split_ifs with hrod0
      · have hvel_pos : 0 < rodVel x₀ := by
          by_contra hle; exact hx₀.2 ⟨hx₀.1, hrod0, not_lt.mp hle⟩
        exact ⟨hU_sub ⟨hx₀.1, hrod0⟩, ⟨hx₀_bd.2.2.1, hx₀_bd.2.2.2⟩, hvel_pos⟩
      · exact lt_of_le_of_ne hx₀.1.2.2.1 (Ne.symm hrod0)
    have hnhds : (fun q : P × ℝ × E4 × ℝ ↦
        ODE.nonautFlowGlobal (F q.1) q.2.1 q.2.2.1 q.2.2.2) ⁻¹' (W₀ ∩ W₁) ∈
        𝓝[S ×ˢ univ ×ˢ univ ×ˢ univ] (p₀, 0, x₀, 0) :=
      (ODE.continuousOn_param_nonautFlowGlobal hF_cont hF_lip (p₀, 0, x₀, 0)
        ⟨hp₀, mem_univ _, mem_univ _, mem_univ _⟩).preimage_mem_nhdsWithin
          ((hW₀_open.inter hW₁_open).mem_nhds (by simpa using
            (⟨⟨hx₀_bd.2.2.1, hx₀_bd.2.2.2⟩, hx₀_W₁⟩ : x₀ ∈ W₀ ∩ W₁)))
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq, nhdsWithin_prod_eq] at hnhds
    simp only [nhdsWithin_univ] at hnhds
    rcases Filter.mem_prod_iff.mp hnhds with ⟨U_p0, hU_p0, W_rest, hW_rest, hsub_all⟩
    rcases Filter.mem_prod_iff.mp hW_rest with ⟨U_t0, hU_t0, W_rest2, hW_rest2, hsub_r1⟩
    rcases Filter.mem_prod_iff.mp hW_rest2 with ⟨B_x, hB_x, B_s, hB_s, hsub_r2⟩
    obtain ⟨δ₀, hδ₀, hball_x⟩ := Metric.mem_nhds_iff.mp hB_x
    obtain ⟨η₀, hη₀, hball_s⟩ := Metric.mem_nhds_iff.mp hB_s
    refine ⟨S ∩ U_p0, Filter.inter_mem self_mem_nhdsWithin hU_p0, δ₀, hδ₀, η₀ / 2, half_pos hη₀,
      fun p ⟨hpS, hpU⟩ y hy hy_dist s hs ↦ ?_⟩
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simpa using hy
    · exact stay_in_closedHemisphereBlock_of_tube hδ0 hs_pos (hFp_cont hpS) (hF_lip p hpS)
        (hF_kin p hpS) (hmom_d p hpS) rfl rfl hy fun r hr ↦ by
          have hr_ball : r ∈ B_s := hball_s (Metric.mem_ball.mpr (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
            exact (hr.2.trans hs.2).trans_lt (half_lt_self hη₀)))
          exact hsub_all (mk_mem_prod hpU (hsub_r1 (mk_mem_prod (mem_of_mem_nhds hU_t0)
            (hsub_r2 (mk_mem_prod (hball_x (Metric.mem_ball.mpr hy_dist)) hr_ball)))))

/-- **Periodic-orbit existence in `openHemisphereBlock c δ`** via Brouwer-degree homotopy from a
`T`-periodic field `F 0` to an autonomous field `v₁` agreeing with `unforcedPendulumField μ`
(`μ > 0`) on an open neighborhood `V` of `closedHemisphereBlock c δ`. -/
theorem exists_periodicSol_in_openHemisphereBlock {T L c δ μ : ℝ}
    {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {v₁ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {U V : Set (EuclideanSpace ℝ (Fin 4))}
    (hT : 0 < T) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ : 0 < μ)
    (hF_cont : ContinuousOn
      (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 4) ↦ F q.1 q.2.1 q.2.2) (Icc 0 1 ×ˢ univ ×ˢ univ))
    (hF_lip : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t x y, ‖F p t x - F p t y‖ ≤ L * ‖x - y‖)
    (hF0_per : ∀ t x, F 0 (t + T) x = F 0 t x) (hF1_aut : ∀ t x, F 1 t x = v₁ x)
    (hV_open : IsOpen V) (hV_sub : closedHemisphereBlock c δ ⊆ V)
    (hv₁_eq : ∀ q ∈ V, v₁ q = unforcedPendulumField μ q) (hU_open : IsOpen U)
    (hU_sub : {q ∈ closedHemisphereBlock c δ | Real.cos (q 0) * Real.sin (q 1) = δ} ⊆ U)
    (hF_kin : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ q ∈ U,
      F p t q 0 = q 2 ∧ F p t q 1 = q 3 / Real.cos (q 0) ^ 2)
    (hrod_dd : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ q ∈ closedHemisphereBlock c δ,
      Real.cos (q 0) * Real.sin (q 1) = δ →
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
      -(F p t q 2) * Real.sin (q 0) * Real.sin (q 1) +
        (F p t q 3 / Real.cos (q 0)) * Real.cos (q 1) -
        q 2 ^ 2 * Real.cos (q 0) * Real.sin (q 1) -
        q 3 ^ 2 * Real.sin (q 1) / Real.cos (q 0) ^ 3 < 0)
    (hmom_d : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ q ∈ closedHemisphereBlock c δ,
      (1 / 2 : ℝ) * (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) = c ^ 2 →
      q 2 * F p t q 2 + q 3 * F p t q 3 / Real.cos (q 0) ^ 2 +
        q 3 ^ 2 * Real.sin (q 0) * F p t q 0 / Real.cos (q 0) ^ 3 < 0) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      ODE.IsNonautPeriodicODESol T (F 0) x ∧ ∀ t : ℝ, x t ∈ openHemisphereBlock c δ := by
  have hcl_eq := closure_openHemisphereBlock_eq hc hδ0 hδ1
  have hblock := isParamStrictIsolatingBlock_openHemisphereBlock hc hδ0 hδ1 hF_cont hF_lip
    hU_open hU_sub hF_kin hrod_dd hmom_d
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hF1_cont : Continuous (uncurry (F 1)) :=
    hF_cont.comp_continuous (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      fun _ ↦ ⟨h1_mem, mem_univ _, mem_univ _⟩
  have hcenter_open := hemisphereCenter_mem_openHemisphereBlock hc hδ1
  have hcenter_V := hV_sub (openHemisphereBlock_subset_closedHemisphereBlock c δ hcenter_open)
  have hv₁_ev : v₁ =ᶠ[𝓝 hemisphereCenter] unforcedPendulumField μ := by
    filter_upwards [hV_open.mem_nhds hcenter_V] with q hq using hv₁_eq q hq
  exact ODE.exists_periodicSol_in_open_of_isolatingBlock_homotopy hT hF_cont hF_lip hF0_per hF1_aut
    hblock continuous_uncurry_hemispherePush hemispherePush_zero
    (fun _ hr _ hy ↦ hemispherePush_notMem_closure hc hδ0 hδ1 hr hy) hcenter_open
    (fun s hs x _ hstay hper ↦ by
      rw [hcl_eq] at hstay
      exact eq_hemisphereCenter_of_periodic_unforcedPendulumField hδ0 hμ hs.1 hF1_cont
        (hF_lip 1 h1_mem) (fun t y hy ↦ (hF1_aut t y).trans (hv₁_eq y (hV_sub hy))) hstay hper)
    ((hv₁_eq hemisphereCenter hcenter_V).trans (unforcedPendulumField_hemisphereCenter μ))
    (fun x hx h0 ↦ by
      rw [hcl_eq] at hx
      exact eq_hemisphereCenter_of_unforcedPendulumField_eq_zero hδ0 hx
        ((hv₁_eq x (hV_sub hx)).symm.trans h0))
    ((hasFDerivAt_unforcedPendulumField μ).congr_of_eventuallyEq hv₁_ev)

end IsolatingBlockCriterion

end Papers.arxiv_2105_11980
