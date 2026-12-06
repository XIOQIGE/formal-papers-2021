module

public import Papers.arxiv_2112_12806.PathSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Restriction, Extension, and 1-Wasserstein Space on Represented Paths

Time-restriction and continuous-velocity extension operators on `RepPathSpace`,
together with the 1-Wasserstein space `WT` of finite-first-moment Borel
probability laws and the closed initial-datum fiber `ICFiber`.

## Main declarations

* `RepPathSpace.restr`, `RepPathSpace.initRestr`:
  1-Lipschitz time-restriction operators on represented paths.
* `RepPathSpace.extendFromZero`, `RepPathSpace.extendConstVel`:
  extension of an initial history on `(-∞, 0]` to `(-∞, T]` with prescribed continuous bounded
  `2s`-Lipschitz velocity (or constant initial velocity).
* `WT`: 1-Wasserstein space `P₁(RepPathSpace s T d)` with `MetricSpace`,
  `CompleteSpace`, `SeparableSpace`, `BorelSpace`, and `PolishSpace` instances, optimal coupling
  representation, pushforward API including `WT.mapMeas`, `WT.hasFiniteMoment_map_of_dist_le`,
  `WT.wassersteinDist_map_le_sup`, `WT.wassersteinDist_map_le_iSup`, `WT.dist_map_le_sup`,
  `WT.dist_map_le_iSup`, `WT.dist_map_le_sup_of_lipschitz`, `WT.restrPush`,
  `WT.restrPush_map_eq`, `WT.dirac`, and `WT.empirical`.
* `ICFiber`: closed, nonempty, complete fiber of laws in `WT s T d` restricting to
  a given initial law `ρ₀ : WT s 0 d`.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2: `\label{def:I}` (`RepPathSpace.initRestr`).
* Section 5: `\label{def:MKR}` (`WT`), `\label{lem:Wdist}`
  (`WT.wassersteinDist_map_le_sup`, `WT.dist_map_le_sup`, `WT.dist_map_le_iSup`),
  `\label{def:POsTI}` (`ICFiber`).

## Implementation notes

See `Papers/arxiv_2112_12806/PathSpaceErrata.lean` for the literal path-space norm statement
discrepancies; the Lipschitz pushforward and general Borel-measurable pushforward APIs are
connected via `WT.mapMeas`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_12806

section RestrictionAndExtension

namespace RepPathSpace

/-- Continuous compactified-time restriction map `[0, 1] → [0, 1]` corresponding to
`(-∞, T₁] ⊆ (-∞, T₂]`. -/
noncomputable def restrTimeMap {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun u ↦ ⟨(u : ℝ) / (1 + (T₂ - T₁) * (u : ℝ)), by
    have hden : 0 < 1 + (T₂ - T₁) * (u : ℝ) := by
      linarith [mul_nonneg (sub_nonneg.mpr hT) u.2.1]
    refine ⟨div_nonneg u.2.1 hden.le, div_le_one_of_le₀ ?_ hden.le⟩
    linarith [u.2.2, mul_nonneg (sub_nonneg.mpr hT) u.2.1]⟩, by
    refine Continuous.subtype_mk (Continuous.div continuous_subtype_val ?_ fun u ↦ ?_) _
    · exact continuous_const.add (continuous_const.mul continuous_subtype_val)
    · linarith [mul_nonneg (sub_nonneg.mpr hT) u.2.1]⟩

lemma restrTimeMap_pos {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u : Set.Icc (0 : ℝ) 1}
    (hu : 0 < (u : ℝ)) : 0 < (restrTimeMap hT u : ℝ) :=
  div_pos hu (by linarith [mul_nonneg (sub_nonneg.mpr hT) u.2.1])

lemma unitToTime_restrTimeMap {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u : Set.Icc (0 : ℝ) 1}
    (hu : 0 < (u : ℝ)) :
    unitToTime T₂ (restrTimeMap hT u : ℝ) = unitToTime T₁ u := by
  have hden : 0 < 1 + (T₂ - T₁) * (u : ℝ) := by linarith [mul_nonneg (sub_nonneg.mpr hT) u.2.1]
  simp only [restrTimeMap, ContinuousMap.coe_mk, unitToTime_def, inv_div]
  field_simp [hu.ne', hden.ne']
  ring

lemma restrTimeMap_timeToUnit {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {t : ℝ} (ht : t ≤ T₁) :
    restrTimeMap hT (timeToUnit T₁ t) = timeToUnit T₂ t := by
  ext
  simp only [restrTimeMap, ContinuousMap.coe_mk, timeToUnit_coe, timeToUnitVal_of_le ht,
    timeToUnitVal_of_le (ht.trans hT)]
  have h1 : 0 < 1 + (T₁ - t) := by linarith
  have h2 : 0 < 1 + (T₂ - t) := by linarith
  field_simp [h1.ne', h2.ne']
  ring

lemma restrTimeMap_comp {T₁ T₂ T₃ : ℝ} (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃) :
    (restrTimeMap h₂₃).comp (restrTimeMap h₁₂) = restrTimeMap (h₁₂.trans h₂₃) := by
  ext u
  simp only [ContinuousMap.comp_apply, restrTimeMap, ContinuousMap.coe_mk]
  have hd₁ : 0 < 1 + (T₂ - T₁) * (u : ℝ) := by linarith [mul_nonneg (sub_nonneg.mpr h₁₂) u.2.1]
  have hsum : 1 + (T₃ - T₂) * ((u : ℝ) / (1 + (T₂ - T₁) * (u : ℝ))) =
      (1 + (T₃ - T₁) * (u : ℝ)) / (1 + (T₂ - T₁) * (u : ℝ)) := by
    rw [eq_div_iff hd₁.ne', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd₁.ne']
    ring
  rw [hsum, div_div_div_cancel_right₀ hd₁.ne']

/-- Time restriction operator `RepPathSpace s T₂ d → RepPathSpace s T₁ d` for `T₁ ≤ T₂`. -/
noncomputable def restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) :
    RepPathSpace s T₁ d :=
  mk (γ.posMap.comp (restrTimeMap hT)) (γ.velMap.comp (restrTimeMap hT)) <| by
    refine ⟨?_, fun u ↦ γ.isRepPath.2.1 _, fun u₁ hu₁ u₂ hu₂ ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · have h0 : restrTimeMap hT ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
          ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        ext; simp [restrTimeMap]
      change γ.velMap (restrTimeMap hT ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0
      rw [h0, γ.isRepPath.1]
    · have h := γ.isRepPath.2.2.1 (restrTimeMap hT u₁) (restrTimeMap_pos hT hu₁)
        (restrTimeMap hT u₂) (restrTimeMap_pos hT hu₂)
      rwa [unitToTime_restrTimeMap hT hu₁, unitToTime_restrTimeMap hT hu₂] at h
    · have h := γ.isRepPath.2.2.2 (restrTimeMap hT u₁) (restrTimeMap_pos hT hu₁)
        (restrTimeMap hT u₂) (restrTimeMap_pos hT hu₂)
      rw [unitToTime_restrTimeMap hT hu₁, unitToTime_restrTimeMap hT hu₂] at h
      refine h.trans (intervalIntegral.integral_congr fun t ht ↦ ?_)
      have ht₁ : t ≤ T₁ := by
        rcases mem_uIcc.mp ht with ⟨_, hle⟩ | ⟨_, hle⟩
        · exact hle.trans (unitToTime_le hu₂ u₂.2.2)
        · exact hle.trans (unitToTime_le hu₁ u₁.2.2)
      simp only [ContinuousMap.comp_apply, restrTimeMap_timeToUnit hT ht₁]

private lemma restr_posMap {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂)
    (γ : RepPathSpace s T₂ d) :
    (γ.restr hT).posMap = γ.posMap.comp (restrTimeMap hT) := by
  rfl

private lemma restr_velMap {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂)
    (γ : RepPathSpace s T₂ d) :
    (γ.restr hT).velMap = γ.velMap.comp (restrTimeMap hT) := by
  rfl

@[simp]
lemma restr_pos {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) {t : ℝ}
    (ht : t ≤ T₁) : (γ.restr hT).pos t = γ.pos t := by
  rw [pos_def, restr_posMap, ContinuousMap.comp_apply, restrTimeMap_timeToUnit hT ht, pos_def]

@[simp]
lemma restr_vel {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) {t : ℝ}
    (ht : t ≤ T₁) : (γ.restr hT).vel t = γ.vel t := by
  rw [vel_def, restr_velMap, ContinuousMap.comp_apply, restrTimeMap_timeToUnit hT ht, vel_def]

lemma lipschitzWith_restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    LipschitzWith 1 (restr (s := s) (d := d) hT) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]
    have hpos : dist (γ.restr hT).posMap (ξ.restr hT).posMap ≤ dist γ.posMap ξ.posMap :=
      (ContinuousMap.dist_le dist_nonneg).mpr fun u ↦
        ContinuousMap.dist_apply_le_dist (f := γ.posMap) (g := ξ.posMap) (restrTimeMap hT u)
    have hvel : dist (γ.restr hT).velMap (ξ.restr hT).velMap ≤ dist γ.velMap ξ.velMap :=
      (ContinuousMap.dist_le dist_nonneg).mpr fun u ↦
        ContinuousMap.dist_apply_le_dist (f := γ.velMap) (g := ξ.velMap) (restrTimeMap hT u)
    exact add_le_add hpos hvel

lemma continuous_restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    Continuous (restr (s := s) (d := d) hT) :=
  (lipschitzWith_restr hT).continuous

lemma measurable_restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    Measurable (restr (s := s) (d := d) hT) :=
  (continuous_restr hT).measurable

@[simp]
lemma restr_refl {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : γ.restr le_rfl = γ := by
  ext u <;> simp [restr, restrTimeMap]

@[simp]
lemma restr_comp {s T₁ T₂ T₃ : ℝ} {d : ℕ} (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃)
    (γ : RepPathSpace s T₃ d) :
    (γ.restr h₂₃).restr h₁₂ = γ.restr (h₁₂.trans h₂₃) := by
  ext u
  · simp only [restr_posMap, ContinuousMap.comp_assoc, restrTimeMap_comp]
  · simp only [restr_velMap, ContinuousMap.comp_assoc, restrTimeMap_comp]

/-- Restriction of a path on `(-∞, T]` (`T ≥ 0`) to its initial history on `(-∞, 0]`. -/
@[expose] noncomputable def initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    RepPathSpace s T d → RepPathSpace s 0 d :=
  restr hT

lemma lipschitzWith_initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    LipschitzWith 1 (initRestr (s := s) (d := d) hT) :=
  lipschitzWith_restr hT

lemma continuous_initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Continuous (initRestr (s := s) (d := d) hT) :=
  continuous_restr hT

lemma measurable_initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Measurable (initRestr (s := s) (d := d) hT) :=
  measurable_restr hT

@[simp]
lemma initRestr_pos {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ : RepPathSpace s T d) {t : ℝ}
    (ht : t ≤ 0) : (γ.initRestr hT).pos t = γ.pos t :=
  restr_pos hT γ ht

@[simp]
lemma initRestr_vel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ : RepPathSpace s T d) {t : ℝ}
    (ht : t ≤ 0) : (γ.initRestr hT).vel t = γ.vel t :=
  restr_vel hT γ ht

lemma extTheta1_den_bound {T : ℝ} (hT : 0 ≤ T) (u : Set.Icc (0 : ℝ) 1) :
    (1 + T)⁻¹ ≤ 1 - T * min (u : ℝ) (1 + T)⁻¹ := by
  have h1T : 0 < 1 + T := by linarith
  have hm : T * min (u : ℝ) (1 + T)⁻¹ ≤ T * (1 + T)⁻¹ :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hT
  have hsum : T * (1 + T)⁻¹ + (1 + T)⁻¹ = 1 := by field_simp [h1T.ne']; ring
  linarith

/-- Continuous map `[0, 1] → [0, 1]` pulling back `(-∞, 0]` inside `(-∞, T]`. -/
noncomputable def extTheta1 {T : ℝ} (hT : 0 ≤ T) :
    C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun u ↦ ⟨min (u : ℝ) (1 + T)⁻¹ / (1 - T * min (u : ℝ) (1 + T)⁻¹), by
    have h1T : 0 < 1 + T := by linarith
    have hw0 : 0 ≤ min (u : ℝ) (1 + T)⁻¹ := le_min u.2.1 (inv_nonneg.mpr h1T.le)
    have hden_pos : 0 < 1 - T * min (u : ℝ) (1 + T)⁻¹ :=
      (inv_pos.mpr h1T).trans_le (extTheta1_den_bound hT u)
    refine ⟨div_nonneg hw0 hden_pos.le, div_le_one_of_le₀ ?_ hden_pos.le⟩
    have hmul : (1 + T) * min (u : ℝ) (1 + T)⁻¹ ≤ 1 := by
      simpa only [mul_inv_cancel₀ h1T.ne'] using
        mul_le_mul_of_nonneg_left (min_le_right (u : ℝ) (1 + T)⁻¹) h1T.le
    linarith⟩, by
    have h1T : 0 < 1 + T := by linarith
    refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun u ↦ ?_) _
    · exact continuous_subtype_val.min continuous_const
    · exact continuous_const.sub
        (continuous_const.mul (continuous_subtype_val.min continuous_const))
    · exact ((inv_pos.mpr h1T).trans_le (extTheta1_den_bound hT u)).ne'⟩

/-- Continuous map `[0, 1] → [0, T]` extracting the positive-time extension coordinate. -/
noncomputable def extTheta2 {T : ℝ} (hT : 0 ≤ T) :
    C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) T) :=
  ⟨fun u ↦ ⟨max 0 (unitToTime T (max (1 + T)⁻¹ (u : ℝ))), by
    have h1T : 0 < 1 + T := by linarith
    have hm0 : 0 < max (1 + T)⁻¹ (u : ℝ) := (inv_pos.mpr h1T).trans_le (le_max_left _ _)
    have hm1 : max (1 + T)⁻¹ (u : ℝ) ≤ 1 := max_le (inv_le_one_of_one_le₀ (by linarith)) u.2.2
    exact ⟨le_max_left _ _, max_le hT (unitToTime_le hm0 hm1)⟩⟩, by
    have h1T : 0 < 1 + T := by linarith
    refine Continuous.subtype_mk (continuous_const.max ?_) _
    refine continuous_const.sub (Continuous.inv₀ (continuous_const.max continuous_subtype_val) ?_)
    exact fun u ↦ ((inv_pos.mpr h1T).trans_le (le_max_left _ _)).ne'⟩

lemma extTheta1_zero {T : ℝ} (hT : 0 ≤ T) :
    extTheta1 hT ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  have h1T : (0 : ℝ) < 1 + T := by linarith
  ext
  simp [extTheta1, min_eq_left (inv_nonneg.mpr h1T.le)]

lemma extTheta2_zero {T : ℝ} (hT : 0 ≤ T) :
    extTheta2 hT ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, le_rfl, hT⟩ := by
  have h1T : (0 : ℝ) < 1 + T := by linarith
  ext
  simp [extTheta2, unitToTime_def, max_eq_left (inv_nonneg.mpr h1T.le),
    show T + 1 - (1 + T) = 0 by ring]

lemma extTheta1_of_ge {T : ℝ} (hT : 0 ≤ T) {u : Set.Icc (0 : ℝ) 1}
    (hu : (1 + T)⁻¹ ≤ (u : ℝ)) : extTheta1 hT u = ⟨1, zero_le_one, le_rfl⟩ := by
  ext
  have h1T : (0 : ℝ) < 1 + T := by linarith
  simp only [extTheta1, ContinuousMap.coe_mk, min_eq_right hu]
  field_simp [h1T.ne']
  ring

lemma extTheta2_of_le {T : ℝ} (hT : 0 ≤ T) {u : Set.Icc (0 : ℝ) 1}
    (hu : (u : ℝ) ≤ (1 + T)⁻¹) : (extTheta2 hT u : ℝ) = 0 := by
  simp only [extTheta2, ContinuousMap.coe_mk, max_eq_left hu, unitToTime_def, inv_inv]
  rw [show T + 1 - (1 + T) = 0 by ring, max_self]

lemma extTheta2_of_ge {T : ℝ} (hT : 0 ≤ T) {u : Set.Icc (0 : ℝ) 1}
    (hu : (1 + T)⁻¹ ≤ (u : ℝ)) : (extTheta2 hT u : ℝ) = unitToTime T u := by
  have h1T : (0 : ℝ) < 1 + T := by linarith
  have h0 : 0 ≤ unitToTime T u := by
    rw [unitToTime_def]
    have hinv : (u : ℝ)⁻¹ ≤ 1 + T :=
      (inv_le_comm₀ ((inv_pos.mpr h1T).trans_le hu) h1T).mpr hu
    linarith
  simp [extTheta2, max_eq_right hu, max_eq_right h0]

lemma extTheta1_pos {T : ℝ} (hT : 0 ≤ T) {u : Set.Icc (0 : ℝ) 1} (hu : 0 < (u : ℝ)) :
    0 < (extTheta1 hT u : ℝ) := by
  have h1T : 0 < 1 + T := by linarith
  exact div_pos (lt_min hu (inv_pos.mpr h1T))
    ((inv_pos.mpr h1T).trans_le (extTheta1_den_bound hT u))

lemma unitToTime_extTheta1_of_le {T : ℝ} (hT : 0 ≤ T) {u : Set.Icc (0 : ℝ) 1}
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) ≤ (1 + T)⁻¹) :
    unitToTime 0 (extTheta1 hT u : ℝ) = unitToTime T u := by
  have hden_pos : 0 < 1 - T * (u : ℝ) := by
    have h := extTheta1_den_bound hT u
    rw [min_eq_left hu1] at h
    exact (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + T)).trans_le h
  simp only [extTheta1, ContinuousMap.coe_mk, min_eq_left hu1, unitToTime_def, zero_add, inv_div]
  field_simp [hu0.ne', hden_pos.ne']
  ring

lemma extTheta1_timeToUnit_of_le {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ≤ 0) :
    extTheta1 hT (timeToUnit T t) = timeToUnit 0 t := by
  ext
  have htT : t ≤ T := ht.trans hT
  have hu : (timeToUnit T t : ℝ) ≤ (1 + T)⁻¹ := by
    rw [timeToUnit_coe, timeToUnitVal_of_le htT]
    exact inv_anti₀ (by linarith) (by linarith)
  rw [extTheta1, ContinuousMap.coe_mk]
  dsimp only
  rw [min_eq_left hu, timeToUnit_coe, timeToUnitVal_of_le htT, timeToUnit_coe,
    timeToUnitVal_of_le ht]
  have h1 : 0 < 1 + (T - t) := by linarith
  have hd_eq : 1 - T * (1 + (T - t))⁻¹ = (1 + (0 - t)) * (1 + (T - t))⁻¹ := by
    calc
      1 - T * (1 + (T - t))⁻¹ = (1 + (T - t)) * (1 + (T - t))⁻¹ - T * (1 + (T - t))⁻¹ := by
          rw [mul_inv_cancel₀ h1.ne']
      _ = (1 + (0 - t)) * (1 + (T - t))⁻¹ := by rw [← sub_mul]; ring
  rw [hd_eq, mul_comm (1 + (0 - t)), ← div_div, div_self (inv_ne_zero h1.ne'), one_div]

lemma extTheta2_timeToUnit_of_le {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ≤ 0) :
    (extTheta2 hT (timeToUnit T t) : ℝ) = 0 := by
  refine extTheta2_of_le hT ?_
  rw [timeToUnit_coe, timeToUnitVal_of_le (ht.trans hT)]
  exact inv_anti₀ (by linarith) (by linarith)

lemma extTheta2_timeToUnit_of_mem {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (extTheta2 hT (timeToUnit T t) : ℝ) = t := by
  have hu : (1 + T)⁻¹ ≤ (timeToUnit T t : ℝ) := by
    rw [timeToUnit_coe, timeToUnitVal_of_le ht.2]
    exact inv_anti₀ (by linarith [ht.1, ht.2]) (by linarith [ht.1])
  rw [extTheta2_of_ge hT hu, unitToTime_timeToUnit ht.2]

lemma restrTimeMap_zero_le {T : ℝ} (hT : 0 ≤ T) (u : Set.Icc (0 : ℝ) 1) :
    (restrTimeMap hT u : ℝ) ≤ (1 + T)⁻¹ := by
  simp only [restrTimeMap, ContinuousMap.coe_mk]
  have hden : 0 < 1 + (T - 0) * (u : ℝ) := by linarith [mul_nonneg hT u.2.1]
  rw [div_le_iff₀ hden, sub_zero]
  have h1T : 0 < 1 + T := by linarith
  calc
    (u : ℝ) = ((u : ℝ) * (1 + T)) * (1 + T)⁻¹ := by field_simp [h1T.ne']
    _ = (1 + T * (u : ℝ)) * (1 + T)⁻¹ + ((u : ℝ) - 1) * (1 + T)⁻¹ := by ring
    _ ≤ (1 + T * (u : ℝ)) * (1 + T)⁻¹ := by
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u.2.2) (inv_nonneg.mpr h1T.le)]
    _ = (1 + T)⁻¹ * (1 + T * (u : ℝ)) := by ring

lemma extTheta1_restrTimeMap {T : ℝ} (hT : 0 ≤ T) (u : Set.Icc (0 : ℝ) 1) :
    extTheta1 hT (restrTimeMap hT u) = u := by
  ext
  have hle := restrTimeMap_zero_le hT u
  rw [extTheta1, ContinuousMap.coe_mk]
  dsimp only
  rw [min_eq_left hle, restrTimeMap, ContinuousMap.coe_mk]
  dsimp only
  have hden : 0 < 1 + (T - 0) * (u : ℝ) := by linarith [mul_nonneg hT u.2.1]
  have hd_eq : 1 - T * ((u : ℝ) / (1 + (T - 0) * (u : ℝ))) = (1 + (T - 0) * (u : ℝ))⁻¹ := by
    apply mul_right_cancel₀ hden.ne'
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden.ne', inv_mul_cancel₀ hden.ne']
    ring
  rw [hd_eq, div_inv_eq_mul, div_mul_cancel₀ _ hden.ne']

lemma extTheta2_restrTimeMap {T : ℝ} (hT : 0 ≤ T) (u : Set.Icc (0 : ℝ) 1) :
    (extTheta2 hT (restrTimeMap hT u) : ℝ) = 0 :=
  extTheta2_of_le hT (restrTimeMap_zero_le hT u)

lemma le_inv_add_iff_unitToTime_nonpos {T u : ℝ} (hT : 0 ≤ T) (hu : 0 < u) :
    u ≤ (1 + T)⁻¹ ↔ unitToTime T u ≤ 0 := by
  have h1T : 0 < 1 + T := by linarith
  rw [unitToTime_def]
  constructor <;> intro h
  · linarith [(le_inv_comm₀ hu h1T).mp h]
  · exact (le_inv_comm₀ hu h1T).mpr (by linarith)

/-- Extend an initial history `γ₀ : RepPathSpace s 0 d` onto `[0, T]` using a continuous bounded
`2s`-Lipschitz velocity `v : ℝ → ℝ^d` with `v 0 = γ₀.vel 0`. -/
noncomputable def extendFromZero {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|) :
    RepPathSpace s T d :=
  let θ₁ := extTheta1 hT
  let θ₂ := extTheta2 hT
  let extPos : UnitPath d :=
    ⟨fun u ↦ γ₀.posMap (θ₁ u) + ∫ t in (0 : ℝ)..(θ₂ u : ℝ), v t, by
      have hint_v : IntervalIntegrable v volume 0 T :=
        (hv_cont.mono (by rw [uIcc_of_le hT])).intervalIntegrable
      have hprim : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, v t) (Icc 0 T) := by
        have h := intervalIntegral.continuousOn_primitive_interval' hint_v left_mem_uIcc
        rwa [uIcc_of_le hT] at h
      exact (γ₀.posMap.continuous.comp θ₁.continuous).add
        (hprim.comp_continuous (continuous_subtype_val.comp θ₂.continuous) fun u ↦ (θ₂ u).2)⟩
  let extVel : UnitPath d :=
    ⟨fun u ↦ γ₀.velMap (θ₁ u) + (v (θ₂ u) - v 0),
      (γ₀.velMap.continuous.comp θ₁.continuous).add
        ((hv_cont.comp_continuous (continuous_subtype_val.comp θ₂.continuous)
          fun u ↦ (θ₂ u).2).sub continuous_const)⟩
  mk extPos extVel <| by
    have hvel_val : ∀ u : Set.Icc (0 : ℝ) 1,
        extVel u = if (u : ℝ) ≤ (1 + T)⁻¹ then γ₀.velMap (θ₁ u) else v (θ₂ u) := fun u ↦ by
      change γ₀.velMap (θ₁ u) + (v (θ₂ u) - v 0) = _
      split_ifs with hu
      · rw [extTheta2_of_le hT hu, sub_self, add_zero]
      · rw [extTheta1_of_ge hT (le_of_not_ge hu),
          show γ₀.velMap ⟨1, zero_le_one, le_rfl⟩ = v 0 by rw [hv0, vel_def, timeToUnit_self]]
        abel
    refine ⟨?_, fun u ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · change γ₀.velMap (θ₁ ⟨0, left_mem_Icc.mpr zero_le_one⟩) +
          (v (θ₂ ⟨0, left_mem_Icc.mpr zero_le_one⟩) - v 0) = 0
      rw [extTheta1_zero, extTheta2_zero, γ₀.isRepPath.1, sub_self, add_zero]
    · rw [hvel_val u]
      split_ifs
      · exact γ₀.isRepPath.2.1 _
      · exact hv_bd _ (θ₂ u).2
    · have hv_t : ∀ u : Set.Icc (0 : ℝ) 1, 0 < (u : ℝ) → extVel u =
          if unitToTime T u ≤ 0 then γ₀.vel (unitToTime T u) else v (unitToTime T u) := by
        intro u hu
        rw [hvel_val u]
        have hu_iff := le_inv_add_iff_unitToTime_nonpos hT hu
        split_ifs with h1 h2 h2
        · rw [vel_def, ← unitToTime_extTheta1_of_le hT hu h1,
            timeToUnit_unitToTime (extTheta1_pos hT hu) (θ₁ u).2.2]
        · exact absurd (hu_iff.mp h1) h2
        · exact absurd (hu_iff.mpr h2) h1
        · rw [extTheta2_of_ge hT (le_of_not_ge h1)]
      rw [hv_t u₁ hu₁, hv_t u₂ hu₂]
      set t₁ := unitToTime T u₁
      set t₂ := unitToTime T u₂
      have ht₁ : t₁ ≤ T := unitToTime_le hu₁ u₁.2.2
      have ht₂ : t₂ ≤ T := unitToTime_le hu₂ u₂.2.2
      split_ifs with h₁ h₂ h₂
      · exact γ₀.norm_vel_sub_le h₁ h₂
      · have h0 : (0 : ℝ) ≤ t₂ := le_of_not_ge h₂
        calc
          ‖γ₀.vel t₁ - v t₂‖ ≤ ‖γ₀.vel t₁ - γ₀.vel 0‖ + ‖v 0 - v t₂‖ := by
              rw [← hv0]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * s * |t₁ - 0| + 2 * s * |0 - t₂| :=
              add_le_add (γ₀.norm_vel_sub_le h₁ le_rfl) (hv_lip 0 ⟨le_rfl, hT⟩ t₂ ⟨h0, ht₂⟩)
          _ = 2 * s * |t₁ - t₂| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonpos h₁, abs_of_nonneg h0,
                abs_of_nonpos (sub_nonpos.mpr (h₁.trans h0))]
              ring
      · have h0 : (0 : ℝ) ≤ t₁ := le_of_not_ge h₁
        calc
          ‖v t₁ - γ₀.vel t₂‖ ≤ ‖v t₁ - v 0‖ + ‖γ₀.vel 0 - γ₀.vel t₂‖ := by
              rw [hv0]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * s * |t₁ - 0| + 2 * s * |0 - t₂| :=
              add_le_add (hv_lip t₁ ⟨h0, ht₁⟩ 0 ⟨le_rfl, hT⟩) (γ₀.norm_vel_sub_le le_rfl h₂)
          _ = 2 * s * |t₁ - t₂| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg h0, abs_of_nonpos h₂,
                abs_of_nonneg (sub_nonneg.mpr (h₂.trans h0))]
              ring
      · exact hv_lip t₁ ⟨le_of_not_ge h₁, ht₁⟩ t₂ ⟨le_of_not_ge h₂, ht₂⟩
    · have hvel_time : ∀ t ≤ T,
          extVel (timeToUnit T t) = if t ≤ 0 then γ₀.vel t else v t := fun t ht ↦ by
        rw [hvel_val (timeToUnit T t)]
        have hiff : (timeToUnit T t : ℝ) ≤ (1 + T)⁻¹ ↔ t ≤ 0 := by
          rw [timeToUnit_coe, timeToUnitVal_of_le ht]
          have h1T : (0 : ℝ) < 1 + T := by linarith
          have h1Tt : (0 : ℝ) < 1 + (T - t) := by linarith
          constructor <;> intro h
          · linarith [(inv_le_inv₀ h1Tt h1T).mp h]
          · exact inv_anti₀ h1T (by linarith)
        split_ifs with h1 h2 h2
        · rw [vel_def, extTheta1_timeToUnit_of_le hT h2]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rw [extTheta2_timeToUnit_of_mem hT ⟨le_of_not_ge h2, ht⟩]
      have hfrom0 : ∀ u : Set.Icc (0 : ℝ) 1, 0 < (u : ℝ) →
          extPos u - γ₀.pos 0 = ∫ t in (0 : ℝ)..unitToTime T u, extVel (timeToUnit T t) := by
        intro u hu
        change (γ₀.posMap (θ₁ u) + ∫ t in (0 : ℝ)..(θ₂ u : ℝ), v t) - γ₀.pos 0 = _
        by_cases hule : (u : ℝ) ≤ (1 + T)⁻¹
        · rw [extTheta2_of_le hT hule, intervalIntegral.integral_same, add_zero]
          have htu : unitToTime T u ≤ 0 := (le_inv_add_iff_unitToTime_nonpos hT hu).mp hule
          have hpos_eq : γ₀.posMap (θ₁ u) = γ₀.pos (unitToTime T u) := by
            rw [pos_def, ← unitToTime_extTheta1_of_le hT hu hule,
              timeToUnit_unitToTime (extTheta1_pos hT hu) (θ₁ u).2.2]
          rw [hpos_eq, γ₀.pos_sub_eq_integral le_rfl htu]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have ht0 : t ≤ 0 := by
            rcases mem_uIcc.mp ht with ⟨_, h⟩ | ⟨_, h⟩
            · exact h.trans htu
            · exact h
          rw [hvel_time t (ht0.trans hT)]
          split_ifs
          rfl
        · have huge : (1 + T)⁻¹ ≤ (u : ℝ) := le_of_not_ge hule
          rw [extTheta1_of_ge hT huge, extTheta2_of_ge hT huge,
            show γ₀.posMap ⟨1, zero_le_one, le_rfl⟩ = γ₀.pos 0 by rw [pos_def, timeToUnit_self],
            add_sub_cancel_left]
          have htu : 0 ≤ unitToTime T u := by
            have h1T : 0 < 1 + T := by linarith
            rw [unitToTime_def]
            linarith [(inv_le_comm₀ ((inv_pos.mpr h1T).trans_le huge) h1T).mpr huge]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have ht_mem : t ∈ Icc 0 (unitToTime T u) := by rwa [uIcc_of_le htu] at ht
          have htT : t ≤ T := ht_mem.2.trans (unitToTime_le hu u.2.2)
          by_cases ht0 : t = 0
          · subst ht0; simp [hvel_time 0 hT, hv0]
          · rw [hvel_time t htT]
            split_ifs with hle
            · exact absurd hle (not_le_of_gt (lt_of_le_of_ne ht_mem.1 (Ne.symm ht0)))
            · rfl
      have hint_ext : ∀ u : Set.Icc (0 : ℝ) 1,
          IntervalIntegrable (fun t ↦ extVel (timeToUnit T t)) volume 0 (unitToTime T u) :=
        fun u ↦ (extVel.continuous.comp (continuous_timeToUnit T)).intervalIntegrable _ _
      rw [show extPos u₂ - extPos u₁ = (extPos u₂ - γ₀.pos 0) - (extPos u₁ - γ₀.pos 0) by abel,
        hfrom0 u₂ hu₂, hfrom0 u₁ hu₁]
      exact intervalIntegral.integral_interval_sub_left (hint_ext u₂) (hint_ext u₁)

private lemma extendFromZero_posMap_apply {s T : ℝ} {d : ℕ} (hT : 0 ≤ T)
    (γ₀ : RepPathSpace s 0 d) (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    (u : Set.Icc (0 : ℝ) 1) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).posMap u =
      γ₀.posMap (extTheta1 hT u) + ∫ r in (0 : ℝ)..(extTheta2 hT u : ℝ), v r := by
  rfl

private lemma extendFromZero_velMap_apply {s T : ℝ} {d : ℕ} (hT : 0 ≤ T)
    (γ₀ : RepPathSpace s 0 d) (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    (u : Set.Icc (0 : ℝ) 1) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).velMap u =
      γ₀.velMap (extTheta1 hT u) + (v (extTheta2 hT u) - v 0) := by
  rfl

@[simp]
lemma extendFromZero_pos_le {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ≤ 0) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).pos t = γ₀.pos t := by
  rw [pos_def, extendFromZero_posMap_apply, extTheta1_timeToUnit_of_le hT ht,
    extTheta2_timeToUnit_of_le hT ht, intervalIntegral.integral_same, add_zero, pos_def]

@[simp]
lemma extendFromZero_pos_mem {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).pos t =
      γ₀.pos 0 + ∫ u in (0 : ℝ)..t, v u := by
  have hu : (1 + T)⁻¹ ≤ (timeToUnit T t : ℝ) := by
    rw [timeToUnit_coe, timeToUnitVal_of_le ht.2]
    exact inv_anti₀ (by linarith [ht.1, ht.2]) (by linarith [ht.1])
  rw [pos_def, extendFromZero_posMap_apply, extTheta1_of_ge hT hu,
    extTheta2_timeToUnit_of_mem hT ht, ← timeToUnit_self 0, pos_def]

@[simp]
lemma extendFromZero_vel_le {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ≤ 0) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).vel t = γ₀.vel t := by
  rw [vel_def, extendFromZero_velMap_apply, extTheta1_timeToUnit_of_le hT ht,
    extTheta2_timeToUnit_of_le hT ht, sub_self, add_zero, vel_def]

@[simp]
lemma extendFromZero_vel_mem {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).vel t = v t := by
  have hu : (1 + T)⁻¹ ≤ (timeToUnit T t : ℝ) := by
    rw [timeToUnit_coe, timeToUnitVal_of_le ht.2]
    exact inv_anti₀ (by linarith [ht.1, ht.2]) (by linarith [ht.1])
  rw [vel_def, extendFromZero_velMap_apply, extTheta1_of_ge hT hu,
    extTheta2_timeToUnit_of_mem hT ht]
  have h0 : γ₀.velMap ⟨1, zero_le_one, le_rfl⟩ = v 0 := by rw [hv0, vel_def, timeToUnit_self]
  rw [h0]
  abel

@[simp]
lemma restr_extendFromZero {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).initRestr hT = γ₀ := by
  ext u
  · change ((extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).posMap (restrTimeMap hT u)).ofLp _ =
      (γ₀.posMap u).ofLp _
    rw [extendFromZero_posMap_apply, extTheta1_restrTimeMap, extTheta2_restrTimeMap,
      intervalIntegral.integral_same, add_zero]
  · change ((extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).velMap (restrTimeMap hT u)).ofLp _ =
      (γ₀.velMap u).ofLp _
    rw [extendFromZero_velMap_apply, extTheta1_restrTimeMap, extTheta2_restrTimeMap, sub_self,
      add_zero]

lemma dist_extendFromZero_le {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ ξ₀ : RepPathSpace s 0 d)
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv₁0 : v₁ 0 = γ₀.vel 0) (hv₁c : ContinuousOn v₁ (Icc 0 T))
    (hv₁b : ∀ t ∈ Icc 0 T, ‖v₁ t‖ ≤ s)
    (hv₁l : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v₁ t₁ - v₁ t₂‖ ≤ 2 * s * |t₁ - t₂|)
    (hv₂0 : v₂ 0 = ξ₀.vel 0) (hv₂c : ContinuousOn v₂ (Icc 0 T))
    (hv₂b : ∀ t ∈ Icc 0 T, ‖v₂ t‖ ≤ s)
    (hv₂l : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v₂ t₁ - v₂ t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ t ∈ Icc 0 T, ‖v₁ t - v₂ t‖ ≤ M) :
    dist (extendFromZero hT γ₀ v₁ hv₁0 hv₁c hv₁b hv₁l)
        (extendFromZero hT ξ₀ v₂ hv₂0 hv₂c hv₂b hv₂l) ≤
      dist γ₀ ξ₀ + (1 + T) * M := by
  refine (dist_le_add_of_bounds (add_nonneg dist_nonneg (mul_nonneg hT hM))
    (add_nonneg dist_nonneg hM) (M₁ := dist γ₀.posMap ξ₀.posMap + T * M)
    (M₂ := dist γ₀.velMap ξ₀.velMap + M) ?_ ?_).trans_eq (by rw [dist_eq]; ring)
  · intro t ht
    rcases le_or_gt t 0 with ht0 | hgt
    · rw [extendFromZero_pos_le hT γ₀ _ _ _ _ _ ht0, extendFromZero_pos_le hT ξ₀ _ _ _ _ _ ht0]
      exact (norm_pos_sub_le_dist γ₀ ξ₀ t).trans (le_add_of_nonneg_right (mul_nonneg hT hM))
    · have ht_mem : t ∈ Icc 0 T := ⟨hgt.le, ht⟩
      rw [extendFromZero_pos_mem hT γ₀ _ _ _ _ _ ht_mem,
        extendFromZero_pos_mem hT ξ₀ _ _ _ _ _ ht_mem]
      have h1 : IntervalIntegrable v₁ volume 0 t :=
        (hv₁c.mono (by rw [uIcc_of_le hgt.le]; exact Icc_subset_Icc_right ht)).intervalIntegrable
      have h2 : IntervalIntegrable v₂ volume 0 t :=
        (hv₂c.mono (by rw [uIcc_of_le hgt.le]; exact Icc_subset_Icc_right ht)).intervalIntegrable
      have hdiff : γ₀.pos 0 + (∫ u in (0 : ℝ)..t, v₁ u) - (ξ₀.pos 0 + ∫ u in (0 : ℝ)..t, v₂ u) =
          (γ₀.pos 0 - ξ₀.pos 0) + ∫ u in (0 : ℝ)..t, (v₁ u - v₂ u) := by
        rw [intervalIntegral.integral_sub h1 h2]; abel
      rw [hdiff]
      refine (norm_add_le _ _).trans (add_le_add (norm_pos_sub_le_dist γ₀ ξ₀ 0) ?_)
      have hint : ‖∫ u in (0 : ℝ)..t, (v₁ u - v₂ u)‖ ≤ M * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦
          hbd u (Icc_subset_Icc_right ht (Ioc_subset_Icc_self (by rwa [uIoc_of_le hgt.le] at hu)))
      rw [sub_zero, abs_of_nonneg hgt.le] at hint
      exact hint.trans ((mul_le_mul_of_nonneg_left ht hM).trans_eq (mul_comm M T))
  · intro t ht
    rcases le_or_gt t 0 with ht0 | hgt
    · rw [extendFromZero_vel_le hT γ₀ _ _ _ _ _ ht0, extendFromZero_vel_le hT ξ₀ _ _ _ _ _ ht0]
      exact (norm_vel_sub_le_dist γ₀ ξ₀ t).trans (le_add_of_nonneg_right hM)
    · rw [extendFromZero_vel_mem hT γ₀ _ _ _ _ _ ⟨hgt.le, ht⟩,
        extendFromZero_vel_mem hT ξ₀ _ _ _ _ _ ⟨hgt.le, ht⟩]
      exact (hbd t ⟨hgt.le, ht⟩).trans (le_add_of_nonneg_left dist_nonneg)

lemma const_vel_lip {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v₀ - v₀‖ ≤ 2 * s * |t₁ - t₂| := fun _ _ _ _ ↦ by
  rw [sub_self, norm_zero]
  exact mul_nonneg (mul_nonneg zero_le_two hs) (abs_nonneg _)

/-- Canonical extension of `γ₀ : RepPathSpace s 0 d` onto `[0, T]` with constant velocity
`γ₀.vel 0` on `[0, T]`. -/
noncomputable def extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d) :
    RepPathSpace s T d :=
  extendFromZero hT γ₀ (fun _ ↦ γ₀.vel 0) rfl continuousOn_const
    (fun _ _ ↦ γ₀.norm_vel_le 0) (const_vel_lip γ₀.nonneg_speed (γ₀.vel 0))

@[simp]
lemma initRestr_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d) :
    (extendConstVel hT γ₀).initRestr hT = γ₀ :=
  restr_extendFromZero hT γ₀ _ _ _ _ _

lemma lipschitzWith_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    LipschitzWith (1 + T).toNNReal (extendConstVel (s := s) (d := d) hT) :=
  LipschitzWith.of_dist_le_mul fun γ₀ ξ₀ ↦ by
    rw [Real.coe_toNNReal _ (by linarith)]
    refine (dist_le_add_of_bounds (add_nonneg dist_nonneg (mul_nonneg hT dist_nonneg))
      dist_nonneg (M₁ := dist γ₀.posMap ξ₀.posMap + T * dist γ₀.velMap ξ₀.velMap)
      (M₂ := dist γ₀.velMap ξ₀.velMap) ?_ ?_).trans ?_
    · intro t ht
      rcases le_or_gt t 0 with ht0 | hgt
      · simp only [extendConstVel, extendFromZero_pos_le hT _ _ _ _ _ _ ht0]
        exact (norm_pos_sub_le_dist γ₀ ξ₀ t).trans
          (le_add_of_nonneg_right (mul_nonneg hT dist_nonneg))
      · simp only [extendConstVel, extendFromZero_pos_mem hT _ _ _ _ _ _ ⟨hgt.le, ht⟩,
          intervalIntegral.integral_const, sub_zero]
        rw [show γ₀.pos 0 + t • γ₀.vel 0 - (ξ₀.pos 0 + t • ξ₀.vel 0) =
            (γ₀.pos 0 - ξ₀.pos 0) + t • (γ₀.vel 0 - ξ₀.vel 0) by rw [smul_sub]; abel]
        refine (norm_add_le _ _).trans (add_le_add (norm_pos_sub_le_dist γ₀ ξ₀ 0) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgt.le]
        exact (mul_le_mul_of_nonneg_left (norm_vel_sub_le_dist γ₀ ξ₀ 0) hgt.le).trans
          (mul_le_mul_of_nonneg_right ht dist_nonneg)
    · intro t ht
      rcases le_or_gt t 0 with ht0 | hgt
      · simp only [extendConstVel, extendFromZero_vel_le hT _ _ _ _ _ _ ht0]
        exact norm_vel_sub_le_dist γ₀ ξ₀ t
      · simp only [extendConstVel, extendFromZero_vel_mem hT _ _ _ _ _ _ ⟨hgt.le, ht⟩]
        exact norm_vel_sub_le_dist γ₀ ξ₀ 0
    · rw [dist_eq]
      nlinarith [dist_nonneg (x := γ₀.posMap) (y := ξ₀.posMap),
        dist_nonneg (x := γ₀.velMap) (y := ξ₀.velMap)]

lemma continuous_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Continuous (extendConstVel (s := s) (d := d) hT) :=
  (lipschitzWith_extendConstVel hT).continuous

lemma measurable_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Measurable (extendConstVel (s := s) (d := d) hT) :=
  (continuous_extendConstVel hT).measurable

end RepPathSpace

end RestrictionAndExtension

section Wasserstein

/-- 1-Wasserstein space `P₁(RepPathSpace s T d)` of Borel probability measures with finite
first moment on `RepPathSpace s T d`. -/
def WT (s T : ℝ) (d : ℕ) : Type :=
  TauCeti.WassersteinSpace 1 (RepPathSpace s T d)

namespace WT

/-- Giry measurable space structure on `WT s T d`. -/
noncomputable instance instMeasurableSpace (s T : ℝ) (d : ℕ) :
    MeasurableSpace (WT s T d) :=
  inferInstanceAs (MeasurableSpace (TauCeti.WassersteinSpace 1 (RepPathSpace s T d)))

/-- 1-Wasserstein metric space structure on `WT s T d`. -/
noncomputable instance instMetricSpace (s T : ℝ) (d : ℕ) : MetricSpace (WT s T d) :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  inferInstanceAs (MetricSpace (TauCeti.WassersteinSpace 1 (RepPathSpace s T d)))

/-- `WT s T d` is complete under the 1-Wasserstein metric. -/
instance instCompleteSpace (s T : ℝ) (d : ℕ) : CompleteSpace (WT s T d) :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  inferInstanceAs (CompleteSpace (TauCeti.WassersteinSpace 1 (RepPathSpace s T d)))

/-- `WT s T d` is separable under the 1-Wasserstein metric. -/
instance instSeparableSpace (s T : ℝ) (d : ℕ) : TopologicalSpace.SeparableSpace (WT s T d) :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  inferInstanceAs
    (TopologicalSpace.SeparableSpace (TauCeti.WassersteinSpace 1 (RepPathSpace s T d)))

/-- The Giry σ-algebra on `WT s T d` coincides with the Borel σ-algebra of its 1-Wasserstein
metric. -/
instance instBorelSpace (s T : ℝ) (d : ℕ) : BorelSpace (WT s T d) :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  inferInstanceAs (BorelSpace (TauCeti.WassersteinSpace 1 (RepPathSpace s T d)))

/-- `WT s T d` is a Polish topological space. -/
instance instPolishSpace (s T : ℝ) (d : ℕ) : PolishSpace (WT s T d) :=
  inferInstance

/-- Construct an element of `WT s T d` from a probability measure with finite first moment. -/
noncomputable def mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d))) : WT s T d :=
  TauCeti.WassersteinSpace.mk μ hμ

/-- Underlying bundled probability measure of an element of `WT s T d`. -/
@[coe]
noncomputable def toProbabilityMeasure {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    ProbabilityMeasure (RepPathSpace s T d) :=
  TauCeti.WassersteinSpace.toProbabilityMeasure ρ

noncomputable instance (s T : ℝ) (d : ℕ) :
    CoeOut (WT s T d) (ProbabilityMeasure (RepPathSpace s T d)) :=
  ⟨toProbabilityMeasure⟩

/-- Underlying raw measure of an element of `WT s T d`. -/
@[expose] noncomputable def toMeasure {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    Measure (RepPathSpace s T d) :=
  ((ρ : ProbabilityMeasure (RepPathSpace s T d)) : Measure (RepPathSpace s T d))

instance instIsProbabilityMeasureToMeasure {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    IsProbabilityMeasure ρ.toMeasure :=
  (ρ : ProbabilityMeasure (RepPathSpace s T d)).2

/-- Two 1-Wasserstein laws are equal when their underlying probability measures coincide. -/
@[ext]
lemma ext {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    (h : (ρ : ProbabilityMeasure (RepPathSpace s T d)) =
      (ν : ProbabilityMeasure (RepPathSpace s T d))) : ρ = ν :=
  TauCeti.WassersteinSpace.ext h

@[simp]
lemma coe_mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d))) :
    (mk μ hμ : ProbabilityMeasure (RepPathSpace s T d)) = μ :=
  TauCeti.WassersteinSpace.coe_mk μ hμ

@[simp]
lemma toMeasure_mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d))) :
    (mk μ hμ).toMeasure = (μ : Measure (RepPathSpace s T d)) := by
  rw [toMeasure, coe_mk]

lemma hasFiniteMoment {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    TauCeti.HasFiniteMoment 1 ρ.toMeasure :=
  TauCeti.WassersteinSpace.hasFiniteMoment ρ

@[simp]
lemma edist_def {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    edist ρ ν = TauCeti.wassersteinEDist 1 ρ.toMeasure ν.toMeasure :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  TauCeti.WassersteinSpace.edist_def ρ ν

@[simp]
lemma dist_def {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    dist ρ ν = (TauCeti.wassersteinEDist 1 ρ.toMeasure ν.toMeasure).toReal :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  TauCeti.WassersteinSpace.dist_def ρ ν

lemma edist_lt_top {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) : edist ρ ν < ⊤ :=
  (edist_ne_top ρ ν).lt_top

lemma edist_eq_transportCost {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    edist ρ ν = TauCeti.transportCost
      (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ edist z.1 z.2)
      ρ.toMeasure ν.toMeasure := by
  rw [edist_def]
  exact TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist ρ.toMeasure ν.toMeasure

lemma exists_isOptimalCoupling {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    ∃ π : Measure (RepPathSpace s T d × RepPathSpace s T d),
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π ρ.toMeasure ν.toMeasure :=
  TauCeti.exists_isOptimalCoupling_edist ρ.toMeasure ν.toMeasure

private lemma integrable_dist_of_isCoupling {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    {π : Measure (RepPathSpace s T d × RepPathSpace s T d)}
    (hπ : TauCeti.IsCoupling π ρ.toMeasure ν.toMeasure) :
    Integrable (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ dist z.1 z.2) π := by
  obtain ⟨γ₀⟩ : Nonempty (RepPathSpace s T d) := Measure.nonempty_of_neZero ρ.toMeasure
  have hi1 : Integrable (fun γ : RepPathSpace s T d ↦ dist γ γ₀) ρ.toMeasure :=
    ρ.hasFiniteMoment.integrable_of_lipschitzWith
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        exact abs_dist_sub_le a b γ₀)
  have hi2 : Integrable (fun γ : RepPathSpace s T d ↦ dist γ₀ γ) ν.toMeasure :=
    ν.hasFiniteMoment.integrable_of_lipschitzWith
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm γ₀ a, dist_comm γ₀ b]
        exact abs_dist_sub_le a b γ₀)
  refine ((hπ.integrable_comp_fst hi1).add (hπ.integrable_comp_snd hi2)).mono'
    continuous_dist.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_triangle z.1 γ₀ z.2

lemma dist_eq_integral_optimal {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    {π : Measure (RepPathSpace s T d × RepPathSpace s T d)}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π ρ.toMeasure ν.toMeasure) :
    dist ρ ν = ∫ z, dist z.1 z.2 ∂π := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint := integrable_dist_of_isCoupling hπ.toIsCoupling
  have hof : ∫⁻ z, edist z.1 z.2 ∂π = ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ dist_nonneg)]
    exact lintegral_congr fun z ↦ edist_dist z.1 z.2
  have heq : ENNReal.ofReal (dist ρ ν) = ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [← edist_dist, edist_eq_transportCost, ← hπ.lintegral_eq, hof]
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (integral_nonneg fun _ ↦ dist_nonneg)).mp heq

lemma dist_le_integral {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    {π : Measure (RepPathSpace s T d × RepPathSpace s T d)}
    (hπ : TauCeti.IsCoupling π ρ.toMeasure ν.toMeasure) :
    dist ρ ν ≤ ∫ z, dist z.1 z.2 ∂π := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint := integrable_dist_of_isCoupling hπ
  have hof : ∫⁻ z, edist z.1 z.2 ∂π = ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ dist_nonneg)]
    exact lintegral_congr fun z ↦ edist_dist z.1 z.2
  have hle : ENNReal.ofReal (dist ρ ν) ≤ ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [← edist_dist, edist_eq_transportCost, ← hof]
    exact TauCeti.transportCost_le_lintegral hπ _
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ dist_nonneg)).mp hle

/-- Pushforward of a Wasserstein probability law along a measurable Lipschitz map between
represented path spaces. -/
noncomputable def map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) : WT s₂ T₂ d₂ :=
  TauCeti.WassersteinSpace.map f (fun _ ↦ measurable_edist_right) hf hLip ρ

@[simp]
lemma coe_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) :
    (map f hf hLip ρ : ProbabilityMeasure (RepPathSpace s₂ T₂ d₂)) =
      (ρ : ProbabilityMeasure (RepPathSpace s₁ T₁ d₁)).map f :=
  TauCeti.WassersteinSpace.coe_map f (fun _ ↦ measurable_edist_right) hf hLip ρ

@[simp]
lemma toMeasure_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) :
    (map f hf hLip ρ).toMeasure = ρ.toMeasure.map f := by
  rw [toMeasure, coe_map, ProbabilityMeasure.toMeasure_map]; rfl

lemma lipschitzWith_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) :
    LipschitzWith K (map f hf hLip) :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  TauCeti.WassersteinSpace.lipschitzWith_map hf hLip

lemma edist_map_le {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ ν : WT s₁ T₁ d₁) :
    edist (map f hf hLip ρ) (map f hf hLip ν) ≤ K * edist ρ ν :=
  (lipschitzWith_map f hf hLip).edist_le_mul ρ ν

lemma dist_map_le {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ ν : WT s₁ T₁ d₁) :
    dist (map f hf hLip ρ) (map f hf hLip ν) ≤ K * dist ρ ν :=
  (lipschitzWith_map f hf hLip).dist_le_mul ρ ν

/-- Pushforward of a Wasserstein probability law along a Borel-measurable map whose pushforward
has finite first moment. -/
noncomputable def mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : WT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f)) : WT s₂ T₂ d₂ :=
  mk ⟨ρ.toMeasure.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
    hfin

@[simp]
lemma coe_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : WT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f)) :
    (mapMeas f hf ρ hfin : ProbabilityMeasure (RepPathSpace s₂ T₂ d₂)) =
      (ρ : ProbabilityMeasure (RepPathSpace s₁ T₁ d₁)).map f :=
  coe_mk _ _

@[simp]
lemma toMeasure_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : WT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f)) :
    (mapMeas f hf ρ hfin).toMeasure = ρ.toMeasure.map f := by
  rw [toMeasure, coe_mapMeas, ProbabilityMeasure.toMeasure_map]; rfl

lemma map_eq_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) :
    map f hf hLip ρ =
      mapMeas f hf ρ (ρ.hasFiniteMoment.map (fun _ ↦ measurable_edist_right) hf hLip) := by
  refine ext ?_
  rw [coe_map, coe_mapMeas]

/-- Unconditional extended 1-Wasserstein displacement bound for Borel-measurable maps
(`lem:Wdist` in `main.tex`), requiring neither Lipschitz continuity nor finite first moments
for the pushforward measures. -/
theorem wassersteinEDist_map_le_ofReal_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂) ≤
      ENNReal.ofReal M := by
  calc
    TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)
        ≤ eLpNorm (fun z ↦ edist (f₁ z.1) (f₂ z.2)) 1 ρ₀.toMeasure.diagonalCoupling :=
          TauCeti.wassersteinEDist_map_le_eLpNorm (Measure.isCoupling_diagonalCoupling _)
            hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable
    _ = eLpNorm (fun γ ↦ edist (f₁ γ) (f₂ γ)) 1 ρ₀.toMeasure :=
          (eLpNorm_comp_measurePreserving
            ((continuous_edist.measurable.comp (hf₁.prodMap hf₂)).aestronglyMeasurable)
            (Measure.measurePreserving_diagonal ρ₀.toMeasure)).symm
    _ ≤ eLpNorm (fun _ : RepPathSpace s₀ T₀ d₀ ↦ ENNReal.ofReal M) 1 ρ₀.toMeasure := by
          refine eLpNorm_mono_eNorm
            ((continuous_edist.measurable.comp (hf₁.prodMk hf₂)).aestronglyMeasurable)
            fun γ ↦ ?_
          simp only [eNorm_eq_self, edist_dist]
          exact ENNReal.ofReal_le_ofReal (hbound γ)
    _ = ENNReal.ofReal M := by
          rw [eLpNorm_const (ENNReal.ofReal M) one_ne_zero (IsProbabilityMeasure.ne_zero _),
            measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]

/-- Unconditional 1-Wasserstein displacement bound for Borel-measurable maps
(`lem:Wdist` in `main.tex`). -/
theorem wassersteinDist_map_le_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    (TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)).toReal ≤ M := by
  obtain ⟨γ₀⟩ : Nonempty (RepPathSpace s₀ T₀ d₀) := Measure.nonempty_of_neZero ρ₀.toMeasure
  have hM : 0 ≤ M := dist_nonneg.trans (hbound γ₀)
  exact ENNReal.toReal_le_of_le_ofReal hM (wassersteinEDist_map_le_ofReal_sup hf₁ hf₂ ρ₀ hbound)

/-- Supremum-form unconditional 1-Wasserstein displacement bound for Borel-measurable maps
(`lem:Wdist` in `main.tex`). -/
theorem wassersteinDist_map_le_iSup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hbdd : BddAbove (Set.range fun γ : RepPathSpace s₀ T₀ d₀ ↦ dist (f₁ γ) (f₂ γ))) :
    (TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)).toReal ≤
      ⨆ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) :=
  wassersteinDist_map_le_sup hf₁ hf₂ ρ₀ fun γ ↦ le_ciSup hbdd γ

/-- Finite first moment transfers across uniformly bounded perturbations of Borel-measurable
maps. -/
lemma hasFiniteMoment_map_of_dist_le {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁)) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂) := by
  have : IsProbabilityMeasure (ρ₀.toMeasure.map f₁) :=
    (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ρ₀.toMeasure.map f₂) :=
    (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).mpr inferInstance
  refine (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hfin₁).mpr ?_
  exact ((wassersteinEDist_map_le_ofReal_sup hf₁ hf₂ ρ₀ hbound).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- Pointwise displacement bound for 1-Wasserstein pushforwards along Borel-measurable maps
(`lem:Wdist` in `main.tex`): `W₁(f₁# ρ₀, f₂# ρ₀) ≤ M` whenever `dist (f₁ γ) (f₂ γ) ≤ M` for
all `γ`. -/
theorem dist_map_le_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁))
    (hfin₂ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂)) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    dist (mapMeas f₁ hf₁ ρ₀ hfin₁) (mapMeas f₂ hf₂ ρ₀ hfin₂) ≤ M := by
  rw [dist_def, toMeasure_mapMeas, toMeasure_mapMeas]
  exact wassersteinDist_map_le_sup hf₁ hf₂ ρ₀ hbound

/-- Supremum-form 1-Wasserstein displacement bound for Borel-measurable maps
(`lem:Wdist` in `main.tex`) on `WT`. -/
theorem dist_map_le_iSup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁))
    (hfin₂ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂))
    (hbdd : BddAbove (Set.range fun γ : RepPathSpace s₀ T₀ d₀ ↦ dist (f₁ γ) (f₂ γ))) :
    dist (mapMeas f₁ hf₁ ρ₀ hfin₁) (mapMeas f₂ hf₂ ρ₀ hfin₂) ≤
      ⨆ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) :=
  dist_map_le_sup hf₁ hf₂ ρ₀ hfin₁ hfin₂ fun γ ↦ le_ciSup hbdd γ

/-- Specialization of `WT.dist_map_le_sup` to Lipschitz maps via `WT.map`. -/
theorem dist_map_le_sup_of_lipschitz {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ} {K₁ K₂ : ℝ≥0}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hLip₁ : LipschitzWith K₁ f₁)
    (hf₂ : Measurable f₂) (hLip₂ : LipschitzWith K₂ f₂)
    (ρ₀ : WT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    dist (map f₁ hf₁ hLip₁ ρ₀) (map f₂ hf₂ hLip₂ ρ₀) ≤ M := by
  rw [map_eq_mapMeas, map_eq_mapMeas]
  exact dist_map_le_sup hf₁ hf₂ ρ₀ _ _ hbound

/-- Time-restriction pushforward `WT s T₂ d → WT s T₁ d` for `T₁ ≤ T₂`. -/
@[expose] noncomputable def restrPush {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (ρ : WT s T₂ d) :
    WT s T₁ d :=
  map (RepPathSpace.restr hT) (RepPathSpace.measurable_restr hT)
    (RepPathSpace.lipschitzWith_restr hT) ρ

lemma lipschitzWith_restrPush {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    LipschitzWith 1 (restrPush (s := s) (d := d) hT) :=
  lipschitzWith_map _ _ _

lemma dist_restrPush_le {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (ρ ν : WT s T₂ d) :
    dist (restrPush hT ρ) (restrPush hT ν) ≤ dist ρ ν := by
  simpa [restrPush] using dist_map_le (RepPathSpace.restr hT)
    (RepPathSpace.measurable_restr hT) (RepPathSpace.lipschitzWith_restr hT) ρ ν

@[simp]
lemma restrPush_refl {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    restrPush (s := s) (d := d) le_rfl ρ = ρ := by
  refine ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (restrPush (s := s) (d := d) le_rfl ρ).toMeasure = ρ.toMeasure
  rw [restrPush, toMeasure_map,
    show RepPathSpace.restr (s := s) (d := d) le_rfl = id from funext RepPathSpace.restr_refl,
    Measure.map_id]

@[simp]
lemma restrPush_comp {s T₁ T₂ T₃ : ℝ} {d : ℕ} (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃)
    (ρ : WT s T₃ d) :
    restrPush h₁₂ (restrPush h₂₃ ρ) = restrPush (h₁₂.trans h₂₃) ρ := by
  refine ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (restrPush h₁₂ (restrPush h₂₃ ρ)).toMeasure = (restrPush (h₁₂.trans h₂₃) ρ).toMeasure
  rw [restrPush, restrPush, restrPush, toMeasure_map, toMeasure_map, toMeasure_map,
    Measure.map_map (RepPathSpace.measurable_restr h₁₂) (RepPathSpace.measurable_restr h₂₃),
    show RepPathSpace.restr h₁₂ ∘ RepPathSpace.restr h₂₃ =
      RepPathSpace.restr (h₁₂.trans h₂₃) from funext (RepPathSpace.restr_comp h₁₂ h₂₃)]

/-- If an extension operator `f : RepPathSpace s 0 d → RepPathSpace s T d` preserves initial
histories, pushing forward along `f` produces a law restricting back to `ρ₀`. -/
lemma restrPush_map_eq {s T : ℝ} {d : ℕ} {K : ℝ≥0} (hT : 0 ≤ T)
    {f : RepPathSpace s 0 d → RepPathSpace s T d}
    (hf : Measurable f) (hLip : LipschitzWith K f)
    (hinit : ∀ γ₀ : RepPathSpace s 0 d, (f γ₀).initRestr hT = γ₀) (ρ₀ : WT s 0 d) :
    restrPush hT (map f hf hLip ρ₀) = ρ₀ := by
  refine ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (restrPush hT (map f hf hLip ρ₀)).toMeasure = ρ₀.toMeasure
  rw [restrPush, toMeasure_map, toMeasure_map,
    Measure.map_map (RepPathSpace.measurable_restr hT) hf]
  have hid : RepPathSpace.restr hT ∘ f = id := funext hinit
  rw [hid, Measure.map_id]

/-- Dirac measure at a represented path `γ`, viewed in `WT s T d`. -/
noncomputable def dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : WT s T d :=
  mk (diracProba γ) (TauCeti.hasFiniteMoment_dirac 1 γ)

@[simp]
lemma toProbabilityMeasure_dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    (dirac γ : ProbabilityMeasure (RepPathSpace s T d)) = diracProba γ :=
  coe_mk _ _

@[simp]
lemma toMeasure_dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    (dirac γ).toMeasure = Measure.dirac γ :=
  toMeasure_mk _ _

lemma dist_dirac_dirac {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) :
    dist (dirac γ) (dirac ξ) = dist γ ξ := by
  rw [dist_def, toMeasure_dirac, toMeasure_dirac,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero γ ξ, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- Empirical measure `(1 / N) ∑ i, δ_{γ i}` of `N > 0` paths in `WT s T d`. -/
noncomputable def empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) : WT s T d :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  mk (TauCeti.Probability.empiricalMeasureOfFintype γ) <| by
    obtain ⟨S, hS⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype γ
    exact TauCeti.hasFiniteMoment_of_ae_mem_finset (γ ⟨0, hN⟩) hS

@[simp]
lemma toMeasure_empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) :
    (empirical hN γ).toMeasure = ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (γ i)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [empirical, toMeasure_mk, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin]

/-- `WT s T d` is nonempty whenever the speed bound `s ≥ 0`. -/
lemma nonempty_of_nonneg {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) : Nonempty (WT s T d) :=
  ⟨dirac (RepPathSpace.const hs 0)⟩

end WT

/-- Initial-datum fiber `\mathcal{P}_I(\Omega_s^T)` (`def:POsTI` in `main.tex`): probability
laws on `RepPathSpace s T d` whose time restriction to `(-∞, 0]` equals `ρ₀`. -/
@[expose] def ICFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) : Set (WT s T d) :=
  { ρ | WT.restrPush hT ρ = ρ₀ }

lemma icFiber_def {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    ICFiber hT ρ₀ = { ρ | WT.restrPush hT ρ = ρ₀ } := by
  rfl

@[simp, grind =]
lemma mem_icFiber_iff {s T : ℝ} {d : ℕ} {hT : 0 ≤ T} {ρ₀ : WT s 0 d} {ρ : WT s T d} :
    ρ ∈ ICFiber hT ρ₀ ↔ WT.restrPush hT ρ = ρ₀ :=
  Iff.rfl

/-- The initial-datum fiber `ICFiber hT ρ₀` is a closed subset of `WT s T d`. -/
lemma isClosed_icFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    IsClosed (ICFiber hT ρ₀) :=
  isClosed_singleton.preimage (WT.lipschitzWith_restrPush hT).continuous

/-- The initial-datum fiber `ICFiber hT ρ₀` is nonempty via constant-velocity extension. -/
lemma nonempty_icFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    (ICFiber hT ρ₀).Nonempty :=
  ⟨WT.map (RepPathSpace.extendConstVel hT) (RepPathSpace.measurable_extendConstVel hT)
    (RepPathSpace.lipschitzWith_extendConstVel hT) ρ₀,
    WT.restrPush_map_eq hT (RepPathSpace.measurable_extendConstVel hT)
      (RepPathSpace.lipschitzWith_extendConstVel hT) (RepPathSpace.initRestr_extendConstVel hT) ρ₀⟩

/-- `ICFiber hT ρ₀` is a complete metric space as a closed subset of `WT s T d`. -/
instance completeSpace_icFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    CompleteSpace (ICFiber hT ρ₀) :=
  (isClosed_icFiber hT ρ₀).completeSpace_coe

end Wasserstein

end Papers.arxiv_2112_12806
