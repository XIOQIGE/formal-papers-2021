module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Energy

import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous Interval Cauchy–Schwarz and Riemannian Length–Energy Comparison

Formalizes Riemannian curve length, energy, Cauchy–Schwarz inequality, constant-speed equality
characterization, and length–energy minimization in Section 4 (`elsarticle-template.tex:429-447`)
of Alexandre L. M. Levada's *Geodesic curves in Gaussian random field manifolds*
(`arXiv:2111.03905v1`), under standard Lean axioms:

1. **Continuous interval Cauchy–Schwarz (`IntervalCauchySchwarz`)**:
   - `intervalIntegral_sub_avg_sq_eq`, `intervalIntegral_sq_le`,
     `intervalIntegral_sq_eq_iff_eq_avg`, `intervalIntegral_sq_eq_iff_const`.
2. **Riemannian length vs. energy (`RiemannianLengthEnergy`)**:
   - `riemannian_pathELength_toReal_eq_integral_speed`,
     `riemannian_energy_eq_integral_sq_speed`, `riemannian_pathELength_sq_le_two_mul_energy`,
     `riemannian_pathELength_sq_eq_iff_const_speed`,
     `riemannian_pathELength_sq_eq_iff_speed_eq_avg`,
     `riemannian_const_speed_eq_pathELength_div`, `riemannian_unit_speed_length_energy`,
     `riemannian_const_speed_length_energy`, `exists_const_speed_reparametrization_Icc`,
     `riemannian_const_speed_energy_le_of_pathELength_le`, and
     `riemannian_energy_min_implies_const_speed`.

## Main declarations

- `Papers.arxiv_2111_03905.intervalIntegral_sub_avg_sq_eq`, `intervalIntegral_sq_le`,
  `intervalIntegral_sq_eq_iff_const`: continuous interval Cauchy–Schwarz inequality.
- `Papers.arxiv_2111_03905.riemannian_pathELength_sq_le_two_mul_energy`,
  `riemannian_pathELength_sq_eq_iff_const_speed`, `riemannian_const_speed_length_energy`,
  `exists_const_speed_reparametrization_Icc`, `riemannian_energy_min_implies_const_speed`:
  Riemannian length–energy inequality, constant-speed equality, and unit-speed reparametrization.

## Source correspondence

- Section 4 (`elsarticle-template.tex:429-447`).

## Formalization Notes

- `elsarticle-template.tex:436` writes `E(γ) = (1 / 2) ∫_a^b √(g(γ'(t), γ'(t))) dt` instead of
  the squared-speed integral `(1 / 2) ∫_a^b g(γ'(t), γ'(t)) dt` (`TauCeti.Manifold.energy`).
- `elsarticle-template.tex:442` omits the square on `L(γ)`;
  `riemannian_pathELength_sq_le_two_mul_energy` proves `L(γ) ^ 2 ≤ 2 * (b - a) * E(γ)`.
- `elsarticle-template.tex:443` conflates constant speed with unit speed; equality in
  `L(γ) ^ 2 ≤ 2 * (b - a) * E(γ)` characterizes constant speed `c = L(γ) / (b - a)`.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2111_03905

/-! ### 1. Continuous interval Cauchy–Schwarz and exact equality characterization -/

section IntervalCauchySchwarz

private lemma eq_zero_of_continuousOn_nonneg_of_intervalIntegral_eq_zero
    {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) (hint : ∫ t in a..b, f t = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] f := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦ hf_nn t (Set.Ioc_subset_Icc_self ht)
  have hae_zero : f =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hae_nn hfi).mp hint
  have hIoo : Set.EqOn f 0 (Set.Ioo a b) :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae_zero) isOpen_Ioo
      (hf.mono Set.Ioo_subset_Icc_self) continuousOn_const
  exact fun t ht ↦ hIoo.of_subset_closure hf continuousOn_const Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne]) ht

/-- Exact variance identity on `[a, b]` (`a < b`) for a continuous function `v`: letting
`L := ∫ t in a..b, v t`, `∫ t in a..b, (v t - L / (b - a)) ^ 2` equals
`(∫ t in a..b, v t ^ 2) - L ^ 2 / (b - a)`. -/
theorem intervalIntegral_sub_avg_sq_eq {a b : ℝ} {v : ℝ → ℝ} (hab : a < b)
    (hv : ContinuousOn v (Set.Icc a b)) :
    ∫ t in a..b, (v t - (∫ s in a..b, v s) / (b - a)) ^ 2 =
      (∫ t in a..b, v t ^ 2) - (∫ s in a..b, v s) ^ 2 / (b - a) := by
  set L := ∫ s in a..b, v s
  set c := L / (b - a)
  have hv_int : IntervalIntegrable v volume a b := hv.intervalIntegrable_of_Icc hab.le
  have hv2_int : IntervalIntegrable (fun t ↦ v t ^ 2) volume a b :=
    (hv.pow 2).intervalIntegrable_of_Icc hab.le
  have h2cv_int : IntervalIntegrable (fun t ↦ (2 * c) * v t) volume a b :=
    hv_int.const_mul (2 * c)
  have hpt : (fun t ↦ (v t - c) ^ 2) = fun t ↦ v t ^ 2 - (2 * c) * v t + c ^ 2 := by
    ext t; ring
  rw [hpt, intervalIntegral.integral_add (hv2_int.sub h2cv_int) intervalIntegrable_const,
    intervalIntegral.integral_sub hv2_int h2cv_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  dsimp only [c, L]
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- **Continuous interval Cauchy–Schwarz inequality**: for `a ≤ b` and `v` continuous on
`[a, b]`, `(∫ t in a..b, v t) ^ 2 ≤ (b - a) * ∫ t in a..b, v t ^ 2`. -/
theorem intervalIntegral_sq_le {a b : ℝ} {v : ℝ → ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Set.Icc a b)) :
    (∫ t in a..b, v t) ^ 2 ≤ (b - a) * ∫ t in a..b, v t ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  · have hnn : 0 ≤ ∫ t in a..b, (v t - (∫ s in a..b, v s) / (b - a)) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [intervalIntegral_sub_avg_sq_eq hab' hv] at hnn
    simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hab')).mp (sub_nonneg.mp hnn)

/-- Exact average characterization of equality in the continuous interval Cauchy–Schwarz
inequality for `a < b`: equality holds if and only if `v` equals `(∫ s in a..b, v s) / (b - a)`
throughout `[a, b]`. -/
theorem intervalIntegral_sq_eq_iff_eq_avg {a b : ℝ} {v : ℝ → ℝ} (hab : a < b)
    (hv : ContinuousOn v (Set.Icc a b)) :
    (∫ t in a..b, v t) ^ 2 = (b - a) * ∫ t in a..b, v t ^ 2 ↔
      ∀ t ∈ Set.Icc a b, v t = (∫ s in a..b, v s) / (b - a) := by
  set L := ∫ t in a..b, v t
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hsub_eq := intervalIntegral_sub_avg_sq_eq hab hv
  constructor
  · intro heq
    have hint0 : ∫ t in a..b, (v t - L / (b - a)) ^ 2 = 0 := by
      rw [hsub_eq, sub_eq_zero, eq_comm, div_eq_iff hne, mul_comm]; exact heq
    have hpt0 := eq_zero_of_continuousOn_nonneg_of_intervalIntegral_eq_zero hab
      ((hv.sub continuousOn_const).pow 2) (fun _ _ ↦ sq_nonneg _) hint0
    exact fun t ht ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hpt0 t ht))
  · intro havg
    have hint0 : ∫ t in a..b, (v t - L / (b - a)) ^ 2 = 0 := by
      have hcongr : ∀ t ∈ Set.uIcc a b, (v t - L / (b - a)) ^ 2 = 0 := fun t ht ↦ by
        rw [Set.uIcc_of_le hab.le] at ht; rw [havg t ht, sub_self, sq, mul_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hsub_eq, sub_eq_zero] at hint0
    rw [hint0]; dsimp only [L]; field_simp [hne]

/-- **Continuous interval Cauchy–Schwarz equality characterization**: for `a < b` and `v`
continuous on `[a, b]`, `(∫ t in a..b, v t) ^ 2 = (b - a) * ∫ t in a..b, v t ^ 2` if and only
if `v` is constant on `[a, b]`. -/
theorem intervalIntegral_sq_eq_iff_const {a b : ℝ} {v : ℝ → ℝ} (hab : a < b)
    (hv : ContinuousOn v (Set.Icc a b)) :
    (∫ t in a..b, v t) ^ 2 = (b - a) * ∫ t in a..b, v t ^ 2 ↔
      ∃ c : ℝ, ∀ t ∈ Set.Icc a b, v t = c := by
  constructor
  · exact fun heq ↦
      ⟨(∫ s in a..b, v s) / (b - a), (intervalIntegral_sq_eq_iff_eq_avg hab hv).mp heq⟩
  · rintro ⟨c, hc⟩
    have hL : ∫ t in a..b, v t = (b - a) * c := by
      rw [intervalIntegral.integral_congr fun t ht ↦ hc t (by rwa [Set.uIcc_of_le hab.le] at ht),
        intervalIntegral.integral_const, smul_eq_mul]
    have hL2 : ∫ t in a..b, v t ^ 2 = (b - a) * c ^ 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ c ^ 2) fun t ht ↦
          congrArg (· ^ 2) (hc t (by rwa [Set.uIcc_of_le hab.le] at ht)),
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hL, hL2]; ring

end IntervalCauchySchwarz

/-! ### 2. Riemannian length, energy, and constant-speed characterization -/

section RiemannianLengthEnergy

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- At every parameter `t`, the squared Riemannian norm of the curve velocity equals the metric
inner product `inner ℝ (γ'(t)) (γ'(t))`. -/
theorem norm_curveVelocityWithin_sq_eq_inner (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocityWithin I γ s t‖ ^ 2 =
      inner ℝ (TauCeti.Manifold.curveVelocityWithin I γ s t)
        (TauCeti.Manifold.curveVelocityWithin I γ s t) :=
  (real_inner_self_eq_norm_sq _).symm

/-- For `a ≤ b`, the Riemannian energy of any curve `γ` on `[a, b]` equals half the integral of
its squared within-interval speed `‖curveVelocityWithin I γ (Set.Icc a b) t‖ ^ 2`. -/
theorem riemannian_energy_eq_integral_sq_speed (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b) :
    TauCeti.Manifold.energy I γ a b =
      (∫ t in a..b, ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ ^ 2) / 2 :=
  TauCeti.Manifold.energy_eq_integral_curveVelocityWithin γ (by rw [Set.uIcc_of_le hab])

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For a `C¹` curve `γ` on `[a, b]` (`a ≤ b`), `(Manifold.pathELength I γ a b).toReal` equals
the interval integral `∫ t in a..b, ‖curveVelocityWithin I γ (Set.Icc a b) t‖`. -/
theorem riemannian_pathELength_toReal_eq_integral_speed {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b)) :
    (Manifold.pathELength I γ a b).toReal =
      ∫ t in a..b, ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ := by
  rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl]
  exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)

/-- **Riemannian length–energy Cauchy–Schwarz inequality**: for `a ≤ b` and any `C¹` curve
`γ` on `[a, b]`, `(Manifold.pathELength I γ a b).toReal ^ 2 ≤ 2 * (b - a) * energy I γ a b`. -/
theorem riemannian_pathELength_sq_le_two_mul_energy {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b)) :
    (Manifold.pathELength I γ a b).toReal ^ 2 ≤
      2 * (b - a) * TauCeti.Manifold.energy I γ a b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  · have hv := hγ.continuousOn_norm_curveVelocityWithin
      (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc hab'))
    rw [riemannian_pathELength_toReal_eq_integral_speed hab hγ,
      riemannian_energy_eq_integral_sq_speed γ hab]
    linarith [intervalIntegral_sq_le hab hv]

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma riemannian_speed_integral_eq (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b) :
    2 * (b - a) * TauCeti.Manifold.energy I γ a b =
      (b - a) * ∫ t in a..b, ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ ^ 2 := by
  rw [riemannian_energy_eq_integral_sq_speed γ hab]; ring

/-- Exact speed-equals-average characterization of equality in the Riemannian length–energy
inequality for a `C¹` curve `γ` on `[a, b]` (`a < b`). -/
theorem riemannian_pathELength_sq_eq_iff_speed_eq_avg {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b)) :
    (Manifold.pathELength I γ a b).toReal ^ 2 =
      2 * (b - a) * TauCeti.Manifold.energy I γ a b ↔
      ∀ t ∈ Set.Icc a b,
        ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ =
          (Manifold.pathELength I γ a b).toReal / (b - a) := by
  have hv := hγ.continuousOn_norm_curveVelocityWithin
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc hab))
  rw [riemannian_pathELength_toReal_eq_integral_speed hab.le hγ,
    riemannian_speed_integral_eq γ hab.le]
  exact intervalIntegral_sq_eq_iff_eq_avg hab hv

/-- **Equality characterization in the Riemannian length–energy inequality**: for `a < b` and a
`C¹` curve `γ` on `[a, b]`, `(Manifold.pathELength I γ a b).toReal ^ 2 = 2 * (b - a) * E(γ)` if
and only if `γ` has constant Riemannian speed on `[a, b]`. -/
theorem riemannian_pathELength_sq_eq_iff_const_speed {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b)) :
    (Manifold.pathELength I γ a b).toReal ^ 2 =
      2 * (b - a) * TauCeti.Manifold.energy I γ a b ↔
      ∃ c : ℝ, ∀ t ∈ Set.Icc a b,
        ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ = c := by
  have hv := hγ.continuousOn_norm_curveVelocityWithin
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc hab))
  rw [riemannian_pathELength_toReal_eq_integral_speed hab.le hγ,
    riemannian_speed_integral_eq γ hab.le]
  exact intervalIntegral_sq_eq_iff_const hab hv

/-- For a constant-speed `C¹` curve `γ` on `[a, b]` (`a < b`), the constant speed equals the
average speed `(Manifold.pathELength I γ a b).toReal / (b - a)`. -/
theorem riemannian_const_speed_eq_pathELength_div {γ : ℝ → M} {a b c : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hspeed : ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ = c) :
    c = (Manifold.pathELength I γ a b).toReal / (b - a) := by
  have heq := (riemannian_pathELength_sq_eq_iff_const_speed hab hγ).mpr ⟨c, hspeed⟩
  exact (hspeed a (Set.left_mem_Icc.mpr hab.le)).symm.trans
    ((riemannian_pathELength_sq_eq_iff_speed_eq_avg hab hγ).mp heq a
      (Set.left_mem_Icc.mpr hab.le))

/-- **Constant-speed length and energy evaluation**: for any `a ≤ b`, `c ≥ 0`, and `C¹` curve
`γ` on `[a, b]` with constant speed `c` on `[a, b]`, `L(γ) = c * (b - a)`,
`E(γ) = (b - a) * c ^ 2 / 2`, and `L(γ) ^ 2 = 2 * (b - a) * E(γ)`. -/
theorem riemannian_const_speed_length_energy {γ : ℝ → M} {a b c : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b)) (hc : 0 ≤ c)
    (hspeed : ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ = c) :
    (Manifold.pathELength I γ a b).toReal = c * (b - a) ∧
      TauCeti.Manifold.energy I γ a b = (b - a) * c ^ 2 / 2 ∧
      (Manifold.pathELength I γ a b).toReal ^ 2 =
        2 * (b - a) * TauCeti.Manifold.energy I γ a b := by
  have hL_ofReal : Manifold.pathELength I γ a b = ENNReal.ofReal (c * (b - a)) := by
    rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl]
    congr 1
    rw [intervalIntegral.integral_congr fun t ht ↦ hspeed t (by rwa [Set.uIcc_of_le hab] at ht),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hL : (Manifold.pathELength I γ a b).toReal = c * (b - a) := by
    rw [hL_ofReal, ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr hab))]
  have hE : TauCeti.Manifold.energy I γ a b = (b - a) * c ^ 2 / 2 := by
    rw [riemannian_energy_eq_integral_sq_speed γ hab,
      intervalIntegral.integral_congr (g := fun _ ↦ c ^ 2) fun t ht ↦
        congrArg (· ^ 2) (hspeed t (by rwa [Set.uIcc_of_le hab] at ht)),
      intervalIntegral.integral_const, smul_eq_mul]
  exact ⟨hL, hE, by rw [hL, hE]; ring⟩

/-- **Unit-speed (arc-length parametrized) length and energy evaluation**: for any `a ≤ b` and
`C¹` curve `γ` on `[a, b]` with unit speed throughout `[a, b]`, `L(γ) = b - a`,
`E(γ) = (b - a) / 2`, and `L(γ) ^ 2 = 2 * (b - a) * E(γ)`. -/
theorem riemannian_unit_speed_length_energy {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hunit : ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ = 1) :
    (Manifold.pathELength I γ a b).toReal = b - a ∧
      TauCeti.Manifold.energy I γ a b = (b - a) / 2 ∧
      (Manifold.pathELength I γ a b).toReal ^ 2 =
        2 * (b - a) * TauCeti.Manifold.energy I γ a b := by
  simpa only [one_mul, one_pow, mul_one] using
    riemannian_const_speed_length_energy hab hγ zero_le_one hunit

/-! ### 3. Constant-speed reparametrization and length–energy minimization -/

/-- If a constant-speed `C¹` curve `γ` on `[a, b]` (`a < b`) has length at most that of another
`C¹` curve `η` on `[a, b]`, then `γ` also has energy at most that of `η`. -/
theorem riemannian_const_speed_energy_le_of_pathELength_le {γ η : ℝ → M} {a b c : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Set.Icc a b))
    (hspeed : ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ = c)
    (hle : Manifold.pathELength I γ a b ≤ Manifold.pathELength I η a b) :
    TauCeti.Manifold.energy I γ a b ≤ TauCeti.Manifold.energy I η a b := by
  have h2pos : 0 < 2 * (b - a) := by linarith
  have hfin : Manifold.pathELength I η a b ≠ ⊤ := by
    rw [hη.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl]
    exact ENNReal.ofReal_ne_top
  have hLle := ENNReal.toReal_mono hfin hle
  have hLsq : (Manifold.pathELength I γ a b).toReal ^ 2 ≤
      (Manifold.pathELength I η a b).toReal ^ 2 := by
    nlinarith [ENNReal.toReal_nonneg (a := Manifold.pathELength I γ a b)]
  have heq := (riemannian_pathELength_sq_eq_iff_const_speed hab hγ).mpr ⟨c, hspeed⟩
  have hcs := riemannian_pathELength_sq_le_two_mul_energy hab.le hη
  nlinarith

/-- Every regular `C¹` curve `γ` on `[a, b]` (`a < b`) admits a `C¹` reparametrization `γc` on
`[a, b]` with the same endpoints, the same Riemannian path length, and constant speed
`L(γ) / (b - a)` throughout `[a, b]`. -/
theorem exists_const_speed_reparametrization_Icc {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b,
      TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t ≠ 0) :
    ∃ γc : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 γc (Set.Icc a b) ∧ γc a = γ a ∧ γc b = γ b ∧
      Manifold.pathELength I γc a b = Manifold.pathELength I γ a b ∧
      ∀ t ∈ Set.Icc a b,
        ‖TauCeti.Manifold.curveVelocityWithin I γc (Set.Icc a b) t‖ =
          (Manifold.pathELength I γ a b).toReal / (b - a) := by
  obtain ⟨ψ, hleft, -, -, hmono, -, hcomp, h0, hL_end, hunit, hlen, hreal⟩ :=
    TauCeti.Manifold.exists_unit_speed_reparametrization_Icc hab hγ hreg
  set L := ∫ r in a..b, ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) r‖
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hL_nn : 0 ≤ L := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _
  have hψa : ψ 0 = a := by simpa using hleft a (Set.left_mem_Icc.mpr hab.le)
  have hψb : ψ L = b := hleft b (Set.right_mem_Icc.mpr hab.le)
  have hL_pos : 0 < L :=
    (hmono.lt_iff_lt (Set.left_mem_Icc.mpr hL_nn) (Set.right_mem_Icc.mpr hL_nn)).1
      (by rw [hψa, hψb]; exact hab)
  let φ : ℝ → ℝ := fun t ↦ (t - a) * (L / (b - a))
  let γc : ℝ → M := (γ ∘ ψ) ∘ φ
  have hφ_a : φ a = 0 := by simp [φ]
  have hφ_b : φ b = L := by dsimp only [φ]; rw [mul_div_cancel₀ _ hba_pos.ne']
  have hφ_maps : Set.MapsTo φ (Set.Icc a b) (Set.Icc 0 L) := fun t ht ↦
    ⟨mul_nonneg (sub_nonneg.mpr ht.1) (div_nonneg hL_pos.le hba_pos.le),
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a)
        (div_nonneg hL_pos.le hba_pos.le)).trans_eq (mul_div_cancel₀ L hba_pos.ne')⟩
  have hφ_C1 : ContDiff ℝ 1 φ := (contDiff_id.sub contDiff_const).mul contDiff_const
  have hφ_deriv : ∀ t, HasDerivAt φ (L / (b - a)) t := fun t ↦ by
    simpa only [one_mul] using ((hasDerivAt_id' t).sub_const a).mul_const (L / (b - a))
  have hγc_len : Manifold.pathELength I γc a b = Manifold.pathELength I γ a b := by
    have hmono_φ : MonotoneOn φ (Set.Icc a b) := fun _ _ _ _ hxy ↦
      mul_le_mul_of_nonneg_right (sub_le_sub_right hxy a) (div_nonneg hL_pos.le hba_pos.le)
    have hm := Manifold.pathELength_comp_of_monotoneOn (I := I) hab.le hmono_φ
      (hφ_C1.differentiable one_ne_zero).differentiableOn
      (by rw [hφ_a, hφ_b]; exact hcomp.mdifferentiableOn one_ne_zero)
    rw [hφ_a, hφ_b, hlen] at hm
    exact hm
  refine ⟨γc, hcomp.comp (contMDiffOn_iff_contDiffOn.2 hφ_C1.contDiffOn) hφ_maps,
    by change (γ ∘ ψ) (φ a) = γ a; rw [hφ_a, h0],
    by change (γ ∘ ψ) (φ b) = γ b; rw [hφ_b, hL_end], hγc_len, fun t ht ↦ ?_⟩
  have hcomp_vel := TauCeti.Manifold.curveVelocityWithin_comp (I := I)
    (hφ_deriv t).hasDerivWithinAt hφ_maps
    ((hcomp.mdifferentiableOn one_ne_zero) (φ t) (hφ_maps ht)) (uniqueDiffOn_Icc hab t ht)
  change ‖TauCeti.Manifold.curveVelocityWithin I ((γ ∘ ψ) ∘ φ) (Set.Icc a b) t‖ = _
  rw [hcomp_vel, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hL_pos hba_pos),
    hunit (φ t) (hφ_maps ht), mul_one, hreal]

/-- If a regular `C¹` curve `γ` on `[a, b]` (`a < b`) minimizes Riemannian energy among all
`C¹` curves on `[a, b]` sharing its endpoints `γ a` and `γ b`, then `γ` must have constant speed
`(Manifold.pathELength I γ a b).toReal / (b - a)` throughout `[a, b]`. -/
theorem riemannian_energy_min_implies_const_speed {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b,
      TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t ≠ 0)
    (hmin : ∀ η : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Set.Icc a b) → η a = γ a → η b = γ b →
        TauCeti.Manifold.energy I γ a b ≤ TauCeti.Manifold.energy I η a b) :
    ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ =
        (Manifold.pathELength I γ a b).toReal / (b - a) := by
  obtain ⟨γc, hγc, hγca, hγcb, hγclen, hγcspeed⟩ :=
    exists_const_speed_reparametrization_Icc hab hγ hreg
  have hE_le := hmin γc hγc hγca hγcb
  have hγc_eq := (riemannian_pathELength_sq_eq_iff_const_speed hab hγc).mpr ⟨_, hγcspeed⟩
  have hE_ge : 2 * (b - a) * TauCeti.Manifold.energy I γc a b ≤
      2 * (b - a) * TauCeti.Manifold.energy I γ a b := by
    rw [← hγc_eq, hγclen]
    exact riemannian_pathELength_sq_le_two_mul_energy hab.le hγ
  have hE_eq := le_antisymm hE_le (le_of_mul_le_mul_left hE_ge (by linarith))
  have hL_eq : (Manifold.pathELength I γ a b).toReal ^ 2 =
      2 * (b - a) * TauCeti.Manifold.energy I γ a b := by
    rw [hE_eq, ← hγc_eq, hγclen]
  exact (riemannian_pathELength_sq_eq_iff_speed_eq_avg hab hγ).mp hL_eq

end RiemannianLengthEnergy

end Papers.arxiv_2111_03905
