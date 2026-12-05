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

public import Papers.arxiv_2104_03999.ChordalMetric
public import Papers.arxiv_2104_03999.DenseC0LMP
public import Papers.arxiv_2104_03999.SpecialPerturbations

import PaperLib.Topology.PL.Interval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Genericity of S-Limit Shadowing in $C_{\tilde\lambda}(\mathbb{S}^1)$ and $C(\mathbb{S}^1)$
(`arXiv:2104.03999`)

Main genericity theorems (Theorems 1 and 3 and Corollaries 2 and 4) on both the arc-length model
`UnitAddCircle` and the complex unit circle `Circle` under the chordal uniform metric $\rho$,
together with the open Question A for `IntervalLMP`, proved under standard Lean axioms:

- Circle rotations, Lebesgue measure preservation, and non-isolation in `CircleMap` and `CircleLMP`.
- **Theorem 1 & Corollary 2**: s-limit, limit, periodic, and classical
  shadowing are generic in `CircleLMP` and in
  `{F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume}`.
- Piecewise affine $\mathbb{Q}_\pi$-lift approximation (`exists_isNicePALift_dist_lt`) in
  `CircleMap`.
- **Theorem 3 & Corollary 4**: s-limit, limit, periodic, and classical shadowing are generic in
  `CircleMap` and in `C(Circle, Circle)`.
- **Question A**: open genericity question for s-limit shadowing in `IntervalLMP`.

## Source correspondence

- `main.tex`:
  - Introduction (Theorem 1, Corollary 2, Theorem 3, Corollary 4).
  - Section 3.4.
  - Section 4 (Question A).
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped unitInterval Topology

section RotationsAndNonIsolation

/-- Rigid circle rotation $z \mapsto z + \alpha$ on `UnitAddCircle` as a `CircleMap`. -/
noncomputable def circleRotationMap (α : ℝ) : CircleMap :=
  ⟨fun z : UnitAddCircle ↦ (α : UnitAddCircle) + z, by fun_prop⟩

lemma circleRotationMap_apply (α : ℝ) (z : UnitAddCircle) :
    circleRotationMap α z = (α : UnitAddCircle) + z := by
  rfl

/-- `circleRotationMap α` agrees pointwise with `Dynamics.circleRotation α`. -/
theorem coe_circleRotationMap_eq (α : ℝ) :
    (circleRotationMap α : UnitAddCircle → UnitAddCircle) = circleRotation α := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotationMap_apply, circleRotation_coe]
  exact (AddCircle.coe_add _ α x).symm

/-- Every rigid circle rotation preserves normalized Haar/Lebesgue measure on `UnitAddCircle`. -/
theorem measurePreserving_circleRotationMap (α : ℝ) :
    MeasurePreserving (circleRotationMap α) volume volume := by
  have h : (circleRotationMap α : UnitAddCircle → UnitAddCircle) =
      fun x ↦ (α : UnitAddCircle) + x := by
    funext z; exact circleRotationMap_apply α z
  rw [h]
  exact MeasureTheory.measurePreserving_add_left
    (volume : Measure UnitAddCircle) (α : UnitAddCircle)

private lemma circleRotationMap_comp_ne {f : CircleMap} {α : ℝ} (h0 : 0 < α)
    (hle : α ≤ 1 / 2) : (circleRotationMap α).comp f ≠ f := by
  intro heq
  have h0_eq : ((circleRotationMap α).comp f) 0 = f 0 := congrArg (fun g : CircleMap ↦ g 0) heq
  rw [ContinuousMap.comp_apply, circleRotationMap_apply] at h0_eq
  have hdist : dist ((α : UnitAddCircle) + f 0) (f 0) = α := by
    rw [dist_eq_norm, add_sub_cancel_right]
    have hd : dist (α : UnitAddCircle) ((0 : ℝ) : UnitAddCircle) = dist α 0 :=
      UnitAddCircle.dist_coe_eq_dist_of_le_half (by simpa [Real.dist_eq, abs_of_pos h0] using hle)
    simpa [dist_eq_norm, Real.dist_eq, abs_of_pos h0] using hd
  rw [h0_eq, dist_self] at hdist
  linarith

private lemma dist_circleRotationMap_comp_le (f : CircleMap) {α : ℝ} (h0 : 0 ≤ α) :
    dist ((circleRotationMap α).comp f) f ≤ α := by
  rw [ContinuousMap.dist_le h0]
  intro z
  rw [ContinuousMap.comp_apply, circleRotationMap_apply, dist_eq_norm, add_sub_cancel_right]
  have h := UnitAddCircle.norm_coe_le_abs_add_int α 0
  simpa [abs_of_nonneg h0] using h

/-- `CircleMap` has no isolated points. -/
theorem no_isolated_circleMap (f : CircleMap) {r : ℝ} (hr : 0 < r) :
    ∃ f' : CircleMap, f' ≠ f ∧ dist f' f < r := by
  let α : ℝ := min (1 / 4) (r / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (half_pos hr)
  refine ⟨(circleRotationMap α).comp f,
    circleRotationMap_comp_ne hα0 ((min_le_left _ _).trans (by norm_num)),
    (dist_circleRotationMap_comp_le f hα0.le).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr))⟩

/-- `CircleLMP` has no isolated points. -/
theorem no_isolated_circleLMP (f : CircleLMP) {r : ℝ} (hr : 0 < r) :
    ∃ f' : CircleLMP, f' ≠ f ∧ dist f' f < r := by
  let α : ℝ := min (1 / 4) (r / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (half_pos hr)
  let f' : CircleLMP :=
    ⟨(circleRotationMap α).comp f.1, (measurePreserving_circleRotationMap α).comp f.2⟩
  refine ⟨f', fun h ↦ circleRotationMap_comp_ne hα0 ((min_le_left _ _).trans (by norm_num))
      (congrArg Subtype.val h),
    (dist_circleRotationMap_comp_le f.1 hα0.le).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr))⟩

end RotationsAndNonIsolation

section MainTheoremCircleLMP

private lemma denseRange_sub_of_dense {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : Dense C) {u : ℕ → C} (hu : DenseRange u) :
    DenseRange (fun m : ℕ ↦ (u m).1) :=
  hC.denseRange_val.comp hu continuous_subtype_val

/-- **Theorem 1 & Corollary 2 (simultaneous dense $G_\delta$ witness on
`CircleLMP`)**: there is a dense $G_\delta$ set in `CircleLMP` on which s-limit, periodic,
limit, and classical shadowing all hold simultaneously. -/
theorem exists_dense_gdelta_shadowing_circleLMP :
    ∃ A : Set CircleLMP, IsGδ A ∧ Dense A ∧
      ∀ τ ∈ A,
        HasSLimitShadowing (τ.1 : UnitAddCircle → UnitAddCircle) ∧
        HasPeriodicShadowing (τ.1 : UnitAddCircle → UnitAddCircle) ∧
        HasLimitShadowing (τ.1 : UnitAddCircle → UnitAddCircle) ∧
        HasShadowingProperty (τ.1 : UnitAddCircle → UnitAddCircle) := by
  let C₀ : Set CircleLMP := {g : CircleLMP | InC0LMP g.1}
  have _ : SecondCountableTopology CircleLMP := secondCountableTopology_circleLMP
  have _ : Nonempty CircleLMP := nonempty_circleLMP
  have _ : Nonempty C₀ := dense_inC0LMP.nonempty.to_subtype
  obtain ⟨seq₀, hseq₀⟩ := TopologicalSpace.exists_dense_seq C₀
  let g : ℕ → {f : CircleMap | MeasurePreserving f volume volume} :=
    fun m ↦ ⟨(seq₀ m).1.1, (seq₀ m).1.2⟩
  have hg_dense : DenseRange g := denseRange_sub_of_dense dense_inC0LMP hseq₀
  refine isGeneric_sLimitShadowing_on_closed isClosed_circleLMP hg_dense no_isolated_circleLMP
    MarkedPartitionInQPi fun m ρ hρ P_opt hP_opt ↦ ?_
  obtain ⟨G, hG_lam0, hG_lift⟩ := inC0LMP_iff.mp (seq₀ m).2
  obtain ⟨F, hF0, rfl⟩ := inTildeFLambda0_iff.mp hG_lam0
  obtain ⟨θ, _, Q, η, δ, hmp_imp, hdist, hcond, hQ_qPi, href, _⟩ :=
    exists_specialPerturbation_of_isNicePALift hG_lift hF0.isNicePALift_hCompLift
      (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity) hρ P_opt hP_opt
  exact ⟨θ, Q, η, δ, hmp_imp (seq₀ m).1.2, hdist, hcond, hQ_qPi, href⟩

/-- **Theorem 1**: s-limit shadowing is generic in `CircleLMP`. -/
theorem isGeneric_sLimitShadowing_circleLMP :
    IsGeneric (fun f : CircleLMP ↦ HasSLimitShadowing (f.1 : UnitAddCircle → UnitAddCircle)) := by
  obtain ⟨A, hG, hD, hA⟩ := exists_dense_gdelta_shadowing_circleLMP
  exact isGeneric_iff.mpr ⟨A, hG, hD, fun τ hτ ↦ (hA τ hτ).1⟩

/-- **Corollary 2 (limit shadowing)**: limit shadowing is generic in `CircleLMP`. -/
theorem isGeneric_limitShadowing_circleLMP :
    IsGeneric (fun f : CircleLMP ↦ HasLimitShadowing (f.1 : UnitAddCircle → UnitAddCircle)) :=
  isGeneric_sLimitShadowing_circleLMP.mono fun _ h ↦ hasLimitShadowing_of_hasSLimitShadowing h

/-- **Corollary 2 (periodic shadowing)**: periodic shadowing is generic in `CircleLMP`. -/
theorem isGeneric_periodicShadowing_circleLMP :
    IsGeneric (fun f : CircleLMP ↦ HasPeriodicShadowing (f.1 : UnitAddCircle → UnitAddCircle)) := by
  obtain ⟨A, hG, hD, hA⟩ := exists_dense_gdelta_shadowing_circleLMP
  exact isGeneric_iff.mpr ⟨A, hG, hD, fun τ hτ ↦ (hA τ hτ).2.1⟩

/-- **Corollary 2 (classical shadowing)**: classical shadowing is generic in `CircleLMP`. -/
theorem isGeneric_shadowing_circleLMP :
    IsGeneric (fun f : CircleLMP ↦ HasShadowingProperty (f.1 : UnitAddCircle → UnitAddCircle)) :=
  isGeneric_sLimitShadowing_circleLMP.mono fun _ h ↦ hasShadowingProperty_of_hasSLimitShadowing h

/-- Conjugation homeomorphism between `CircleLMP` and the chordal space
`{F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume}`. -/
noncomputable def circleLMPConjHomeo :
    CircleLMP ≃ₜ {F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume} where
  toFun f := ⟨circleConj f.1, (measurePreserving_circleConj_iff f.1).mpr f.2⟩
  invFun F := ⟨circleUnconj F.1, (measurePreserving_circleConj_iff (circleUnconj F.1)).mp
    (by simpa only [circleConj_circleUnconj] using F.2)⟩
  left_inv f := Subtype.ext (circleUnconj_circleConj f.1)
  right_inv F := Subtype.ext (circleConj_circleUnconj F.1)
  continuous_toFun := by
    have heq : (fun f : CircleLMP ↦ circleConj f.1) = (fun f : CircleLMP ↦ circleConjHomeo f.1) :=
      funext fun f ↦ (circleConjHomeo_apply f.1).symm
    exact Continuous.subtype_mk (heq ▸ (circleConjHomeo.continuous.comp continuous_subtype_val)) _
  continuous_invFun := by
    have heq : (fun F : {F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume} ↦
        circleUnconj F.1) = (fun F ↦ circleConjHomeo.symm F.1) :=
      funext fun F ↦ (circleConjHomeo_symm_apply F.1).symm
    exact Continuous.subtype_mk
      (heq ▸ (circleConjHomeo.symm.continuous.comp continuous_subtype_val)) _

@[simp]
lemma circleLMPConjHomeo_apply (f : CircleLMP) :
    (circleLMPConjHomeo f).1 = circleConj f.1 := by
  rfl

/-- **Theorem 1 (chordal metric $\rho$)**: s-limit shadowing is generic in
`{F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume}`. -/
theorem isGeneric_sLimitShadowing_circleEuclideanLMP :
    IsGeneric (fun F : {F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume} ↦
      HasSLimitShadowing (F.1 : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleLMPConjHomeo]
  simpa only [circleLMPConjHomeo_apply, hasSLimitShadowing_circleConj_iff] using
    isGeneric_sLimitShadowing_circleLMP

/-- **Corollary 2 (chordal metric $\rho$)**: limit shadowing is generic in
`{F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume}`. -/
theorem isGeneric_limitShadowing_circleEuclideanLMP :
    IsGeneric (fun F : {F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume} ↦
      HasLimitShadowing (F.1 : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleLMPConjHomeo]
  simpa only [circleLMPConjHomeo_apply, hasLimitShadowing_circleConj_iff] using
    isGeneric_limitShadowing_circleLMP

/-- **Corollary 2 (chordal metric $\rho$)**: periodic shadowing is generic in
`{F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume}`. -/
theorem isGeneric_periodicShadowing_circleEuclideanLMP :
    IsGeneric (fun F : {F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume} ↦
      HasPeriodicShadowing (F.1 : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleLMPConjHomeo]
  simpa only [circleLMPConjHomeo_apply, hasPeriodicShadowing_circleConj_iff] using
    isGeneric_periodicShadowing_circleLMP

/-- **Corollary 2 (chordal metric $\rho$)**: classical shadowing is generic in
`{F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume}`. -/
theorem isGeneric_shadowing_circleEuclideanLMP :
    IsGeneric (fun F : {F : C(Circle, Circle) // MeasurePreserving F circleVolume circleVolume} ↦
      HasShadowingProperty (F.1 : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleLMPConjHomeo]
  simpa only [circleLMPConjHomeo_apply, hasShadowingProperty_circleConj_iff] using
    isGeneric_shadowing_circleLMP

end MainTheoremCircleLMP

section Theorem2ContinuousCircleMaps

private noncomputable def ratApproxStep (y η : ℝ) (hη : 0 < η) (bad : Finset ℚ) : ℚ :=
  Classical.choose (exists_rat_mem_Ioo_avoiding (a := y - η) (b := y + η) (by linarith) bad)

private lemma ratApproxStep_spec (y η : ℝ) (hη : 0 < η) (bad : Finset ℚ) :
    ((ratApproxStep y η hη bad : ℝ) ∈ Set.Ioo (y - η) (y + η)) ∧
      ratApproxStep y η hη bad ∉ bad :=
  Classical.choose_spec (exists_rat_mem_Ioo_avoiding (a := y - η) (b := y + η) (by linarith) bad)

private noncomputable def ratApproxTail (q0 : ℚ) (y : ℕ → ℝ) (η : ℝ) (hη : 0 < η) (d : ℤ) :
    ℕ → ℚ
  | 0 => q0
  | k + 1 => ratApproxStep (y (k + 1)) η hη {ratApproxTail q0 y η hη d k, q0 + (d : ℚ)}

private noncomputable def ratApproxAvoidSeq (y : ℕ → ℝ) (η : ℝ) (hη : 0 < η) (d : ℤ) : ℕ → ℚ :=
  ratApproxTail (ratApproxStep (y 0) η hη ∅) y η hη d

private lemma ratApproxAvoidSeq_zero (y : ℕ → ℝ) (η : ℝ) (hη : 0 < η) (d : ℤ) :
    ratApproxAvoidSeq y η hη d 0 = ratApproxStep (y 0) η hη ∅ := rfl

private lemma ratApproxAvoidSeq_succ (y : ℕ → ℝ) (η : ℝ) (hη : 0 < η) (d : ℤ) (k : ℕ) :
    ratApproxAvoidSeq y η hη d (k + 1) = ratApproxStep (y (k + 1)) η hη
      {ratApproxAvoidSeq y η hη d k, ratApproxAvoidSeq y η hη d 0 + (d : ℚ)} := rfl

private lemma ratApproxAvoidSeq_spec (y : ℕ → ℝ) (η : ℝ) (hη : 0 < η) (d : ℤ) :
    (∀ k : ℕ, ((ratApproxAvoidSeq y η hη d k : ℝ) ∈ Set.Ioo (y k - η) (y k + η))) ∧
    (∀ k : ℕ, ratApproxAvoidSeq y η hη d (k + 1) ≠ ratApproxAvoidSeq y η hη d k) ∧
    (∀ k : ℕ, ratApproxAvoidSeq y η hη d (k + 1) ≠
      ratApproxAvoidSeq y η hη d 0 + (d : ℚ)) := by
  have hmem : ∀ k : ℕ,
      (ratApproxAvoidSeq y η hη d k : ℝ) ∈ Set.Ioo (y k - η) (y k + η) := fun k ↦ by
    cases k with
    | zero => rw [ratApproxAvoidSeq_zero]; exact (ratApproxStep_spec (y 0) η hη ∅).1
    | succ k => rw [ratApproxAvoidSeq_succ]; exact (ratApproxStep_spec (y (k + 1)) η hη _).1
  have hne : ∀ k : ℕ,
      ratApproxAvoidSeq y η hη d (k + 1) ≠ ratApproxAvoidSeq y η hη d k ∧
      ratApproxAvoidSeq y η hη d (k + 1) ≠ ratApproxAvoidSeq y η hη d 0 + (d : ℚ) := fun k ↦ by
    have h := (ratApproxStep_spec (y (k + 1)) η hη
      {ratApproxAvoidSeq y η hη d k, ratApproxAvoidSeq y η hη d 0 + (d : ℚ)}).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simpa only [← ratApproxAvoidSeq_succ] using h
  exact ⟨hmem, fun k ↦ (hne k).1, fun k ↦ (hne k).2⟩

private lemma strictIntervalSubdivision_extend {N : ℕ} {p : Fin (2 * N + 2) → ℝ}
    (hp : StrictMono p) (hp0 : 0 < p 0) (hp1 : p (Fin.last (2 * N + 1)) < 1) :
    let s : Fin (2 * N + 4) → ℝ := fun j ↦
      if j.val = 0 then 0 else if _ : j.val = 2 * N + 3 then 1
      else p ⟨j.val - 1, by have := j.isLt; omega⟩
    Order.IsStrictIntervalSubdivision s 0 1 := by
  intro s
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨fun j k hjk ↦ ?_, by simp [s], by simp [s]⟩
  have hlt : j.val < k.val := Fin.lt_def.mp hjk
  dsimp only [s]
  by_cases hj0 : j.val = 0 <;> by_cases hkL : k.val = 2 * N + 3
  · simp [hj0, hkL]
  · have hk0 : k.val ≠ 0 := by omega
    simp only [hj0, ↓reduceIte, hk0, hkL]
    exact hp0.trans_le (hp.monotone (Fin.zero_le _))
  · have hjL : j.val ≠ 2 * N + 3 := by omega
    simp only [hj0, ↓reduceIte, hjL, hkL]
    exact (hp.monotone (Fin.le_last _)).trans_lt hp1
  · have hk0 : k.val ≠ 0 := by omega
    have hjL : j.val ≠ 2 * N + 3 := by omega
    simp only [hj0, ↓reduceIte, hjL, hk0, hkL]
    exact hp (Fin.lt_def.mpr (by dsimp only; omega))

/-- Every continuous circle map `f : CircleMap` can be arbitrarily closely uniformly approximated
by a circle map `g` admitting a piecewise affine lift `G` satisfying `IsNicePALift G`. -/
theorem exists_isNicePALift_dist_lt (f : CircleMap) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (g : CircleMap) (G : ℝ → ℝ),
      IsCircleMapLift G g ∧ IsNicePALift G ∧ dist g f < ρ := by
  let Fhat : ℝ → ℝ := circleMapLift f
  have hFhat : IsCircleMapLift Fhat f := isCircleMapLift_circleMapLift f.continuous
  let d : ℤ := circleLiftDegree Fhat
  have hFhat_deg : ∀ x : ℝ, Fhat (x + 1) = Fhat x + d := hFhat.map_add_one_eq_add_degree
  let η : ℝ := ρ / 16
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hFhat.continuous_lift.continuousOn) η hη
  obtain ⟨N, p, hN_pos, hp_mono, hp_qPi, hp0_pos, hplast_lt, hp0_lt, hplast_gap, hp_step⟩ :=
    exists_qPiSet_grid δ hδ_pos
  let s : Fin (2 * N + 4) → ℝ := fun j ↦
    if j.val = 0 then 0 else if _ : j.val = 2 * N + 3 then 1
    else p ⟨j.val - 1, by have := j.isLt; omega⟩
  have hs_sub := strictIntervalSubdivision_extend hp_mono hp0_pos hplast_lt
  have hs_mono : StrictMono s := hs_sub.strictMono
  have hs_zero : s 0 = 0 := hs_sub.isIntervalSubdivision.apply_zero
  have hs_last : s (Fin.last (2 * N + 3)) = 1 := hs_sub.isIntervalSubdivision.apply_last
  have hs_int : ∀ (i : Fin (2 * N + 2)) (hi : i.val + 1 < 2 * N + 4),
      s ⟨i.val + 1, hi⟩ = p i := fun i hi ↦ by
    have hi0 : ¬ (i.val + 1 = 0) := by omega
    have hiL : ¬ (i.val + 1 = 2 * N + 3) := by have := i.isLt; omega
    dsimp only [s]
    simp only [hi0, ↓reduceIte, hiL, ↓reduceDIte]
    exact congrArg p (Fin.ext (by simp))
  have hs_step_lt : ∀ k : Fin (2 * N + 3), s k.succ - s k.castSucc < δ / 2 := fun k ↦ by
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · rw [(Fin.ext hk0 : k.castSucc = 0), hs_zero,
        (Fin.ext (by simp [hk0]) : k.succ = ⟨(0 : Fin (2 * N + 2)).val + 1, by omega⟩),
        hs_int 0 (by omega)]
      linarith
    · by_cases hkL : k.val = 2 * N + 2
      · have hcs : k.castSucc = ⟨(Fin.last (2 * N + 1)).val + 1, by omega⟩ :=
          Fin.ext (by simp [hkL])
        have hsc : k.succ = Fin.last (2 * N + 3) := Fin.ext (by simp [hkL])
        rw [hsc, hs_last, hcs, hs_int (Fin.last _) (by omega)]
        exact hplast_gap
      · have hcs : k.castSucc = ⟨(⟨k.val - 1, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hsc : k.succ = ⟨(⟨k.val, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
          Fin.ext rfl
        rw [hsc, hcs, hs_int ⟨k.val, by omega⟩ (by omega), hs_int ⟨k.val - 1, by omega⟩ (by omega)]
        have h1 : (⟨k.val, by omega⟩ : Fin (2 * N + 2)) =
            (⟨k.val - 1, by omega⟩ : Fin (2 * N + 1)).succ := Fin.ext (by simp; omega)
        have h2 : (⟨k.val - 1, by omega⟩ : Fin (2 * N + 2)) =
            (⟨k.val - 1, by omega⟩ : Fin (2 * N + 1)).castSucc := Fin.ext rfl
        rw [h1, h2]
        exact hp_step ⟨k.val - 1, by omega⟩
  let y : ℕ → ℝ := fun k ↦ if hk : k < 2 * N + 2 then Fhat (p ⟨k, hk⟩) else 0
  let vq_nat := ratApproxAvoidSeq y η hη d
  have hvq_spec := ratApproxAvoidSeq_spec y η hη d
  let vq : Fin (2 * N + 2) → ℚ := fun i ↦ vq_nat i.val
  have hvq_close : ∀ i : Fin (2 * N + 2), |(vq i : ℝ) - Fhat (p i)| < η := fun i ↦ by
    have h := hvq_spec.1 i.val
    dsimp only [y] at h
    split_ifs at h with hi
    · exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact absurd i.isLt hi
  have hvq_adj : ∀ i : Fin (2 * N + 1), vq i.castSucc ≠ vq i.succ := fun i ↦
    (hvq_spec.2.1 i.val).symm
  have hvq_end : vq 0 + (d : ℚ) ≠ vq (Fin.last (2 * N + 1)) := by
    have he := hvq_spec.2.2 (2 * N)
    exact (show vq (Fin.last (2 * N + 1)) = vq_nat (2 * N + 1) by rfl) ▸ he.symm
  obtain ⟨r₁, hr₁⟩ := mem_qPiSet_iff.mp (hp_qPi 0)
  obtain ⟨rM, hrM⟩ := mem_qPiSet_iff.mp (hp_qPi (Fin.last (2 * N + 1)))
  let denom_q : ℚ := 1 + r₁ - rM
  have hdenom_eq : (denom_q : ℝ) = p 0 + (1 - p (Fin.last (2 * N + 1))) := by
    dsimp only [denom_q]; push_cast; rw [hr₁, hrM]; ring
  have hdenom_pos : 0 < (denom_q : ℝ) := by rw [hdenom_eq]; linarith
  have hdenom_q_ne : denom_q ≠ 0 := fun h ↦ hdenom_pos.ne' (by exact_mod_cast h)
  let mB_q : ℚ := (vq 0 + (d : ℚ) - vq (Fin.last (2 * N + 1))) / denom_q
  have hmB_q_ne : mB_q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hvq_end) hdenom_q_ne
  let mB : ℝ := (mB_q : ℝ)
  have hmB_ne : mB ≠ 0 := by dsimp only [mB]; exact Rat.cast_ne_zero.mpr hmB_q_ne
  have hmB_mul : mB * (p 0 + (1 - p (Fin.last (2 * N + 1)))) =
      (vq 0 : ℝ) + (d : ℝ) - (vq (Fin.last (2 * N + 1)) : ℝ) := by
    rw [← hdenom_eq]
    dsimp only [mB, mB_q]
    push_cast
    rw [div_mul_cancel₀ _ hdenom_pos.ne']
  let v₀ : ℝ := (vq 0 : ℝ) - mB * p 0
  let v : Fin (2 * N + 4) → ℝ := fun j ↦
    if j.val = 0 then v₀ else if _ : j.val = 2 * N + 3 then v₀ + (d : ℝ)
    else (vq ⟨j.val - 1, by have := j.isLt; omega⟩ : ℝ)
  have hv0 : v 0 = v₀ := by simp [v]
  have hv_last : v (Fin.last (2 * N + 3)) = v₀ + (d : ℝ) := by simp [v]
  have hv_int : ∀ (i : Fin (2 * N + 2)) (hi : i.val + 1 < 2 * N + 4),
      v ⟨i.val + 1, hi⟩ = (vq i : ℝ) := fun i hi ↦ by
    have hi0 : ¬ (i.val + 1 = 0) := by omega
    have hiL : ¬ (i.val + 1 = 2 * N + 3) := by have := i.isLt; omega
    dsimp only [v]
    simp only [hi0, ↓reduceIte, hiL, ↓reduceDIte]
    exact congrArg (fun k : Fin (2 * N + 2) ↦ (vq k : ℝ)) (Fin.ext (by simp))
  let g₀ : ℝ → ℝ := TauCeti.polygonalInterp s v
  have hg₀_cont : Continuous g₀ := TauCeti.continuous_polygonalInterp hs_mono v
  have hg₀_zero : g₀ 0 = v₀ := by
    rw [← hs_zero]; exact (TauCeti.polygonalInterp_node hs_mono v 0).trans hv0
  have hg₀_one : g₀ 1 = v₀ + (d : ℝ) := by
    rw [← hs_last]; exact (TauCeti.polygonalInterp_node hs_mono v (Fin.last _)).trans hv_last
  have hg₀_deg : g₀ 1 = g₀ 0 + (d : ℝ) := by rw [hg₀_zero, hg₀_one]
  let G : ℝ → ℝ := periodicLiftExt g₀ d
  have hG_cont : Continuous G := continuous_periodicLiftExt hg₀_cont.continuousOn hg₀_deg
  have hG_deg : ∀ x : ℝ, G (x + 1) = G x + d := periodicLiftExt_add_one g₀ d
  let g : CircleMap := liftToCircleMap G hG_cont hG_deg
  have hG_lift : IsCircleMapLift G g :=
    (funext (liftToCircleMap_apply G hG_cont hG_deg)).symm ▸
      isCircleMapLift_liftToCircle hG_cont hG_deg
  let m : Fin (2 * N + 3) → ℝ := fun k ↦ (v k.succ - v k.castSucc) / (s k.succ - s k.castSucc)
  have hm0 : m 0 = mB := by
    have hs1 : s (0 : Fin (2 * N + 3)).succ = p 0 := hs_int 0 (by omega)
    have hs0 : s (0 : Fin (2 * N + 3)).castSucc = 0 := hs_zero
    have hv1 : v (0 : Fin (2 * N + 3)).succ = (vq 0 : ℝ) := hv_int 0 (by omega)
    have hv0' : v (0 : Fin (2 * N + 3)).castSucc = v₀ := hv0
    dsimp only [m]
    rw [hs1, hs0, hv1, hv0']
    dsimp only [v₀]
    rw [sub_zero, sub_sub_cancel, mul_div_cancel_right₀ _ hp0_pos.ne']
  have hmL : m ⟨2 * N + 2, by omega⟩ = mB := by
    let kL : Fin (2 * N + 3) := ⟨2 * N + 2, by omega⟩
    have hcs : kL.castSucc = ⟨(Fin.last (2 * N + 1)).val + 1, by omega⟩ := Fin.ext rfl
    have hsc : kL.succ = Fin.last (2 * N + 3) := Fin.ext rfl
    have hsL1 : s kL.succ = 1 := hsc ▸ hs_last
    have hsL0 : s kL.castSucc = p (Fin.last (2 * N + 1)) := hcs ▸ hs_int (Fin.last _) (by omega)
    have hvL1 : v kL.succ = v₀ + (d : ℝ) := hsc ▸ hv_last
    have hvL0 : v kL.castSucc = (vq (Fin.last (2 * N + 1)) : ℝ) :=
      hcs ▸ hv_int (Fin.last _) (by omega)
    dsimp only [m]
    rw [hsL1, hsL0, hvL1, hvL0]
    have hnum : v₀ + (d : ℝ) - (vq (Fin.last (2 * N + 1)) : ℝ) =
        mB * (1 - p (Fin.last (2 * N + 1))) := by
      dsimp only [v₀]
      linarith [hmB_mul]
    rw [hnum, mul_div_cancel_right₀ _ (sub_pos.mpr hplast_lt).ne']
  have hm_ne : ∀ k : Fin (2 * N + 3), m k ≠ 0 := fun k ↦ by
    by_cases hk0 : k.val = 0
    · rw [(Fin.ext hk0 : k = 0), hm0]; exact hmB_ne
    · by_cases hkL : k.val = 2 * N + 2
      · rw [(Fin.ext hkL : k = ⟨2 * N + 2, by omega⟩), hmL]; exact hmB_ne
      · have hk := k.isLt
        have hcs : k.castSucc = ⟨(⟨k.val - 1, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hsc : k.succ = ⟨(⟨k.val, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
          Fin.ext rfl
        have hv1 : v k.succ = (vq ⟨k.val, by omega⟩ : ℝ) :=
          hsc ▸ hv_int ⟨k.val, by omega⟩ (by omega)
        have hv0' : v k.castSucc = (vq ⟨k.val - 1, by omega⟩ : ℝ) :=
          hcs ▸ hv_int ⟨k.val - 1, by omega⟩ (by omega)
        have hne_q : vq ⟨k.val - 1, by omega⟩ ≠ vq ⟨k.val, by omega⟩ := by
          have ha := hvq_adj ⟨k.val - 1, by omega⟩
          rwa [show (⟨k.val - 1, by omega⟩ : Fin (2 * N + 1)).castSucc = ⟨k.val - 1, by omega⟩ from
              Fin.ext rfl,
            show (⟨k.val - 1, by omega⟩ : Fin (2 * N + 1)).succ = ⟨k.val, by omega⟩ from
              Fin.ext (by simp; omega)] at ha
        have hne_r : (vq ⟨k.val, by omega⟩ : ℝ) - (vq ⟨k.val - 1, by omega⟩ : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hne_q.symm)
        dsimp only [m]
        rw [hv1, hv0']
        exact div_ne_zero hne_r (sub_pos.mpr (hs_mono k.castSucc_lt_succ)).ne'
  have hg₀_aff : ∀ k : Fin (2 * N + 3), ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
      g₀ x = g₀ (s k.castSucc) + m k * (x - s k.castSucc) := fun k x hx ↦ by
    dsimp only [g₀]
    rw [TauCeti.polygonalInterp_node hs_mono v k.castSucc,
      TauCeti.polygonalInterp_eq_secantAffineMap hs_mono v k hx,
      TauCeti.secantAffineMap_apply, smul_eq_mul]
    dsimp only [m]
    ring
  have hG_pa : IsPiecewiseAffineLift G :=
    isPiecewiseAffineLift_periodicLiftExt hs_sub hm_ne hg₀_cont.continuousOn hg₀_deg hg₀_aff
  have hG_diff_01 : DifferentiableAt ℝ G 0 ∧ DifferentiableAt ℝ G 1 := by
    have hL : ∀ t ∈ Set.Icc 0 (p 0), g₀ t = g₀ 0 + mB * t := fun t ht ↦ by
      have ht' : t ∈ Set.Icc (s (0 : Fin (2 * N + 3)).castSucc) (s (0 : Fin (2 * N + 3)).succ) :=
        ⟨hs_zero.symm ▸ ht.1, (hs_int 0 (by omega)).symm ▸ ht.2⟩
      have ha := hg₀_aff 0 t ht'
      rwa [show (0 : Fin (2 * N + 3)).castSucc = 0 from rfl, hs_zero, sub_zero, hm0] at ha
    have hR : ∀ t ∈ Set.Icc (p (Fin.last (2 * N + 1))) 1, g₀ t = g₀ 1 + mB * (t - 1) :=
        fun t ht ↦ by
      let kL : Fin (2 * N + 3) := ⟨2 * N + 2, by omega⟩
      have hcs : kL.castSucc = ⟨(Fin.last (2 * N + 1)).val + 1, by omega⟩ := Fin.ext rfl
      have hsc : kL.succ = Fin.last (2 * N + 3) := Fin.ext rfl
      have hsL0 : s kL.castSucc = p (Fin.last (2 * N + 1)) :=
        hcs ▸ hs_int (Fin.last _) (by omega)
      have hsL1 : s kL.succ = 1 := hsc ▸ hs_last
      have ht' : t ∈ Set.Icc (s kL.castSucc) (s kL.succ) := ⟨hsL0.symm ▸ ht.1, hsL1.symm ▸ ht.2⟩
      have ha := hg₀_aff kL t ht'
      have h1 := hg₀_aff kL 1 ⟨hsL0.symm ▸ hplast_lt.le, hsL1.symm ▸ le_rfl⟩
      rw [hmL] at ha h1
      linarith
    have hd01 := differentiableAt_periodicLiftExt_zero_one hp0_pos
      ((hp_mono.monotone (Fin.le_last _)).trans_lt hplast_lt)
      (hp0_pos.trans_le (hp_mono.monotone (Fin.zero_le _))) hplast_lt hg₀_deg hL hR
    exact ⟨hd01.1.1, hd01.2.1⟩
  have hG_nondiff : nonDiffSet G ⊆ qPiSet := fun x hxnd ↦ by
    have hxnd' : ¬ DifferentiableAt ℝ G (Int.fract x) := by
      intro hd
      apply (mem_nonDiffSet_iff.mp hxnd)
      have hshift : G = (fun t : ℝ ↦ t + (⌊x⌋ : ℝ) * (d : ℝ)) ∘
          (fun t : ℝ ↦ G (t - (⌊x⌋ : ℝ))) := funext fun t ↦ by
        have h := periodicLiftExt_add_int g₀ d (t - (⌊x⌋ : ℝ)) ⌊x⌋
        rwa [sub_add_cancel] at h
      rw [hshift]
      have hd' : DifferentiableAt ℝ G (x - (⌊x⌋ : ℝ)) := by
        simpa only [Int.fract] using hd
      exact (differentiableAt_id.add_const _).comp x
        (hd'.comp x (differentiableAt_id.sub_const _) :
          DifferentiableAt ℝ (G ∘ fun t : ℝ ↦ t - (⌊x⌋ : ℝ)) x)
    have hx_mem : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    obtain ⟨k, hk_mem, -⟩ := hs_sub.isIntervalSubdivision.existsUnique_mem_Ico hx_mem
    by_cases hxeq : Int.fract x = s k.castSucc
    · by_cases hk0 : k.val = 0
      · exfalso
        have h0 : Int.fract x = 0 := hxeq.trans ((congrArg s (Fin.ext hk0)).trans hs_zero)
        exact hxnd' (h0 ▸ hG_diff_01.1)
      · have hk := k.isLt
        have hcs : k.castSucc = ⟨(⟨k.val - 1, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hpi : Int.fract x = p ⟨k.val - 1, by omega⟩ :=
          hxeq.trans (hcs ▸ hs_int ⟨k.val - 1, by omega⟩ (by omega))
        have hfr_qPi : Int.fract x ∈ qPiSet := hpi ▸ hp_qPi ⟨k.val - 1, by omega⟩
        rw [← Int.fract_add_floor x]
        exact add_rat_mem_qPiSet hfr_qPi (⌊x⌋ : ℚ)
    · exfalso
      have hx_Ioo : Int.fract x ∈ Set.Ioo (s k.castSucc) (s k.succ) :=
        ⟨lt_of_le_of_ne hk_mem.1 (Ne.symm hxeq), hk_mem.2⟩
      have haff_Ioo : ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
          G t = G (s k.castSucc) + m k * (t - s k.castSucc) := fun t ht ↦ by
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hs_sub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans ht.1.le,
           ht.2.le.trans (hs_sub.isIntervalSubdivision.mem_Icc k.succ).2⟩
        have hs01 := hs_sub.isIntervalSubdivision.mem_Icc k.castSucc
        dsimp only [G]
        rw [periodicLiftExt_eq_of_mem_Icc hg₀_deg ht01,
          periodicLiftExt_eq_of_mem_Icc hg₀_deg hs01]
        exact hg₀_aff k t (Ioo_subset_Icc_self ht)
      exact hxnd' (differentiableAt_and_deriv_of_affine_Ioo hx_Ioo haff_Ioo).1
  have hG_rat : ∀ x ∈ qPiSet, ∃ q : ℚ, G x = (q : ℝ) := fun x hx ↦ by
    let x' : ℝ := Int.fract x
    have hx'_qPi : x' ∈ qPiSet := by
      have hx'eq : x' = x - ((⌊x⌋ : ℚ) : ℝ) := by dsimp only [x']; rw [Int.fract]; push_cast; rfl
      rw [hx'eq]
      exact sub_rat_mem_qPiSet hx (⌊x⌋ : ℚ)
    have hx'_mem : x' ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    obtain ⟨k, hk_mem, -⟩ := hs_sub.isIntervalSubdivision.existsUnique_mem_Ico hx'_mem
    have hg₀_x' : ∃ q₀ : ℚ, g₀ x' = (q₀ : ℝ) := by
      have ha := hg₀_aff k x' (Ico_subset_Icc_self hk_mem)
      dsimp only [g₀] at ha ⊢
      rw [TauCeti.polygonalInterp_node hs_mono v k.castSucc] at ha
      by_cases hk0 : k.val = 0
      · have hk_eq : k = 0 := Fin.ext hk0
        have hk_cs : k.castSucc = 0 := Fin.ext hk0
        rw [hk_cs, hs_zero, sub_zero, hv0] at ha
        rw [hk_eq, hm0] at ha
        obtain ⟨qx, hqx⟩ := sub_mem_rat_of_mem_qPiSet hx'_qPi (hp_qPi 0)
        refine ⟨vq 0 + mB_q * qx, ?_⟩
        push_cast
        have hlin : (vq 0 : ℝ) + mB * (x' - p 0) = v₀ + mB * x' := by dsimp only [v₀]; ring
        rw [ha, ← hlin, hqx]
      · by_cases hkL : k.val = 2 * N + 2
        · have hk_eq : k = ⟨2 * N + 2, by omega⟩ := Fin.ext hkL
          have hcs : k.castSucc = ⟨(Fin.last (2 * N + 1)).val + 1, by omega⟩ :=
            Fin.ext (by simp [hkL])
          rw [hcs, hs_int (Fin.last _) (by omega), hv_int (Fin.last _) (by omega), hk_eq, hmL]
            at ha
          obtain ⟨qx, hqx⟩ := sub_mem_rat_of_mem_qPiSet hx'_qPi (hp_qPi (Fin.last (2 * N + 1)))
          refine ⟨vq (Fin.last (2 * N + 1)) + mB_q * qx, ?_⟩
          push_cast
          rw [ha, hqx]
        · have hk := k.isLt
          have hcs : k.castSucc = ⟨(⟨k.val - 1, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hsc : k.succ = ⟨(⟨k.val, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
            Fin.ext rfl
          let iL : Fin (2 * N + 2) := ⟨k.val - 1, by omega⟩
          let iR : Fin (2 * N + 2) := ⟨k.val, by omega⟩
          have hsL : s k.castSucc = p iL := hcs ▸ hs_int iL (by omega)
          have hsR : s k.succ = p iR := hsc ▸ hs_int iR (by omega)
          have hvL : v k.castSucc = (vq iL : ℝ) := hcs ▸ hv_int iL (by omega)
          have hvR : v k.succ = (vq iR : ℝ) := hsc ▸ hv_int iR (by omega)
          obtain ⟨qnum, hqnum⟩ := sub_mem_rat_of_mem_qPiSet hx'_qPi (hp_qPi iL)
          obtain ⟨qden, hqden⟩ := sub_mem_rat_of_mem_qPiSet (hp_qPi iR) (hp_qPi iL)
          refine ⟨vq iL + ((vq iR - vq iL) / qden) * qnum, ?_⟩
          push_cast
          dsimp only [m] at ha
          rw [hsL, hsR, hvL, hvR] at ha
          rw [ha, hqnum, hqden]
    obtain ⟨q₀, hq₀⟩ := hg₀_x'
    refine ⟨q₀ + (⌊x⌋ : ℚ) * (d : ℚ), ?_⟩
    push_cast
    dsimp only [G]
    rw [periodicLiftExt_def]
    change g₀ x' + (⌊x⌋ : ℝ) * (d : ℝ) = (q₀ : ℝ) + ((⌊x⌋ : ℤ) : ℝ) * (d : ℝ)
    rw [hq₀]
  have hv_close : ∀ j : Fin (2 * N + 4), |v j - Fhat (s j)| < 6 * η := fun j ↦ by
    have hF1 : Fhat 1 = Fhat 0 + d := by simpa using hFhat_deg 0
    have hF_p0 : |Fhat (p 0) - Fhat 0| < η := by
      have hd := hδ_uc (p 0) ⟨hp0_pos.le, ((hp_mono.monotone (Fin.zero_le _)).trans
        hplast_lt.le)⟩ 0 ⟨le_rfl, zero_le_one⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hp0_pos]; linarith)
      rwa [Real.dist_eq] at hd
    have hF_pM : |Fhat 1 - Fhat (p (Fin.last (2 * N + 1)))| < η := by
      have hd := hδ_uc 1 ⟨zero_le_one, le_rfl⟩ (p (Fin.last (2 * N + 1)))
        ⟨(hp0_pos.trans_le (hp_mono.monotone (Fin.zero_le _))).le, hplast_lt.le⟩ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hplast_lt)]; linarith)
      rwa [Real.dist_eq] at hd
    have h_end_diff : |(vq 0 : ℝ) + (d : ℝ) - (vq (Fin.last (2 * N + 1)) : ℝ)| < 4 * η := by
      have h1 := hvq_close 0
      have h2 := hvq_close (Fin.last (2 * N + 1))
      have heq : (vq 0 : ℝ) + (d : ℝ) - (vq (Fin.last (2 * N + 1)) : ℝ) =
          ((vq 0 : ℝ) - Fhat (p 0)) + (Fhat (p 0) - Fhat 0) +
          (Fhat 1 - Fhat (p (Fin.last (2 * N + 1)))) +
          (Fhat (p (Fin.last (2 * N + 1))) - (vq (Fin.last (2 * N + 1)) : ℝ)) := by linarith
      rw [heq]
      have htri1 := abs_add_le (((vq 0 : ℝ) - Fhat (p 0)) + (Fhat (p 0) - Fhat 0) +
        (Fhat 1 - Fhat (p (Fin.last (2 * N + 1)))))
        (Fhat (p (Fin.last (2 * N + 1))) - (vq (Fin.last (2 * N + 1)) : ℝ))
      have htri2 := abs_add_le (((vq 0 : ℝ) - Fhat (p 0)) + (Fhat (p 0) - Fhat 0))
        (Fhat 1 - Fhat (p (Fin.last (2 * N + 1))))
      have htri3 := abs_add_le ((vq 0 : ℝ) - Fhat (p 0)) (Fhat (p 0) - Fhat 0)
      rw [abs_sub_comm (Fhat (p (Fin.last (2 * N + 1)))) _] at htri1
      linarith
    have hsum_pos : 0 < p 0 + (1 - p (Fin.last (2 * N + 1))) := by linarith
    have hmB_abs : |mB| * (p 0 + (1 - p (Fin.last (2 * N + 1)))) < 4 * η := by
      have hprod : |mB * (p 0 + (1 - p (Fin.last (2 * N + 1))))| =
          |mB| * (p 0 + (1 - p (Fin.last (2 * N + 1)))) := by
        rw [abs_mul, abs_of_pos hsum_pos]
      rw [← hprod, hmB_mul]
      exact h_end_diff
    by_cases hj0 : j.val = 0
    · rw [(Fin.ext hj0 : j = 0), hv0, hs_zero]
      have hlt1 : |v₀ - (vq 0 : ℝ)| < 4 * η := by
        rw [show v₀ - (vq 0 : ℝ) = -(mB * p 0) by dsimp only [v₀]; ring, abs_neg, abs_mul,
          abs_of_pos hp0_pos]
        nlinarith [abs_nonneg mB, show 0 < 1 - p (Fin.last (2 * N + 1)) by linarith]
      have h1 := hvq_close 0
      linarith [abs_sub_le v₀ (vq 0 : ℝ) (Fhat (p 0)), abs_sub_le v₀ (Fhat (p 0)) (Fhat 0)]
    · by_cases hjL : j.val = 2 * N + 3
      · rw [(Fin.ext hjL : j = Fin.last (2 * N + 3)), hv_last, hs_last]
        have hdiff_eq : v₀ + (d : ℝ) - (vq (Fin.last (2 * N + 1)) : ℝ) =
            mB * (1 - p (Fin.last (2 * N + 1))) := by dsimp only [v₀]; linarith [hmB_mul]
        have hlt1 : |v₀ + (d : ℝ) - (vq (Fin.last (2 * N + 1)) : ℝ)| < 4 * η := by
          rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hplast_lt)]
          nlinarith [abs_nonneg mB, hp0_pos]
        have h2 := hvq_close (Fin.last (2 * N + 1))
        rw [abs_sub_comm (Fhat 1) (Fhat (p (Fin.last (2 * N + 1))))] at hF_pM
        linarith [abs_sub_le (v₀ + (d : ℝ)) (vq (Fin.last (2 * N + 1)) : ℝ)
            (Fhat (p (Fin.last (2 * N + 1)))),
          abs_sub_le (v₀ + (d : ℝ)) (Fhat (p (Fin.last (2 * N + 1)))) (Fhat 1)]
      · have hj := j.isLt
        have hj_eq : j = ⟨(⟨j.val - 1, by omega⟩ : Fin (2 * N + 2)).val + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hj_eq, hv_int ⟨j.val - 1, by omega⟩ (by omega),
          hs_int ⟨j.val - 1, by omega⟩ (by omega)]
        exact (hvq_close ⟨j.val - 1, by omega⟩).trans (by linarith)
  have hG_close_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, |G x - Fhat x| < ρ / 2 := fun x hx ↦ by
    obtain ⟨k, hk_mem, -⟩ := hs_sub.isIntervalSubdivision.existsUnique_mem_Ico hx
    have hx_Icc := Ico_subset_Icc_self hk_mem
    have hk_pos : 0 < s k.succ - s k.castSucc := sub_pos.mpr (hs_mono k.castSucc_lt_succ)
    have hstep := hs_step_lt k
    have hx_l : dist (s k.castSucc) x < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk_mem.1)]
      linarith [hk_mem.2]
    have hx_r : dist (s k.succ) x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk_mem.2)]
      linarith [hk_mem.1]
    have hF_l : |Fhat (s k.castSucc) - Fhat x| < η := by
      simpa only [Real.dist_eq] using hδ_uc (s k.castSucc)
        (hs_sub.isIntervalSubdivision.mem_Icc k.castSucc) x (Ico_subset_Icc_self hx) hx_l
    have hF_r : |Fhat (s k.succ) - Fhat x| < η := by
      simpa only [Real.dist_eq] using hδ_uc (s k.succ)
        (hs_sub.isIntervalSubdivision.mem_Icc k.succ) x (Ico_subset_Icc_self hx) hx_r
    have hv_l : |v k.castSucc - Fhat x| < 7 * η := by
      linarith [abs_sub_le (v k.castSucc) (Fhat (s k.castSucc)) (Fhat x), hv_close k.castSucc]
    have hv_r : |v k.succ - Fhat x| < 7 * η := by
      linarith [abs_sub_le (v k.succ) (Fhat (s k.succ)) (Fhat x), hv_close k.succ]
    let t : ℝ := (x - s k.castSucc) / (s k.succ - s k.castSucc)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk_mem.1) hk_pos.le
    have ht1 : t ≤ 1 := (div_le_one hk_pos).mpr (by linarith [hk_mem.2])
    have hGx : G x - Fhat x = (1 - t) * (v k.castSucc - Fhat x) + t * (v k.succ - Fhat x) := by
      have ha := hg₀_aff k x hx_Icc
      dsimp only [G, g₀] at ha ⊢
      rw [TauCeti.polygonalInterp_node hs_mono v k.castSucc] at ha
      rw [periodicLiftExt_eq_of_mem_Ico _ d hx, ha]
      dsimp only [m, t]
      have hne := hk_pos.ne'
      field_simp
      ring
    have habs_le : |G x - Fhat x| ≤
        (1 - t) * |v k.castSucc - Fhat x| + t * |v k.succ - Fhat x| := by
      rw [hGx]
      calc |(1 - t) * (v k.castSucc - Fhat x) + t * (v k.succ - Fhat x)|
          ≤ |(1 - t) * (v k.castSucc - Fhat x)| + |t * (v k.succ - Fhat x)| := abs_add_le _ _
        _ = (1 - t) * |v k.castSucc - Fhat x| + t * |v k.succ - Fhat x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    have hlin : (1 - t) * |v k.castSucc - Fhat x| + t * |v k.succ - Fhat x| < 7 * η := by
      have h1 : (1 - t) * |v k.castSucc - Fhat x| ≤ (1 - t) * (7 * η) :=
        mul_le_mul_of_nonneg_left hv_l.le (sub_nonneg.mpr ht1)
      rcases eq_or_lt_of_le ht0 with ht0_eq | ht0_pos
      · rw [← ht0_eq, sub_zero, one_mul, zero_mul, add_zero]; exact hv_l
      · have h2' : t * |v k.succ - Fhat x| < t * (7 * η) := mul_lt_mul_of_pos_left hv_r ht0_pos
        linarith
    have h7η : 7 * η < ρ / 2 := by dsimp only [η]; linarith
    exact (habs_le.trans_lt hlin).trans h7η
  have hdist_lt : dist g f < ρ := by
    have hle : dist g f ≤ ρ / 2 := by
      rw [ContinuousMap.dist_le (by positivity)]
      intro z
      let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
      have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := by
        simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z).2
      have hx_coe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
      rw [← hx_coe, ← hG_lift.semiconj x, ← hFhat.semiconj x]
      exact (UnitAddCircle.dist_coe_le_abs_add_int_sub (G x) (Fhat x) 0).trans
        (by simpa only [Int.cast_zero, add_zero] using (hG_close_Ico x hx_mem).le)
    linarith
  exact ⟨g, G, hG_lift, isNicePALift_iff.mpr ⟨hG_pa, hG_nondiff, hG_rat⟩, hdist_lt⟩

/-- **Theorem 3 (`CircleMap`) & Corollary 4**: simultaneous dense $G_\delta$ witness on
`CircleMap` for s-limit, periodic, limit, and classical shadowing. -/
theorem exists_dense_gdelta_shadowing_circleMap :
    ∃ A : Set CircleMap, IsGδ A ∧ Dense A ∧
      ∀ τ ∈ A,
        HasSLimitShadowing (τ : UnitAddCircle → UnitAddCircle) ∧
        HasPeriodicShadowing (τ : UnitAddCircle → UnitAddCircle) ∧
        HasLimitShadowing (τ : UnitAddCircle → UnitAddCircle) ∧
        HasShadowingProperty (τ : UnitAddCircle → UnitAddCircle) := by
  let Nice : Set CircleMap := {g : CircleMap | ∃ G : ℝ → ℝ, IsCircleMapLift G g ∧ IsNicePALift G}
  have hNice_dense : Dense Nice := Metric.dense_iff.mpr fun f r hr ↦
    let ⟨g, G, hg_lift, hg_nice, hg_dist⟩ := exists_isNicePALift_dist_lt f hr
    ⟨g, hg_dist, G, hg_lift, hg_nice⟩
  have _ : SecondCountableTopology CircleMap := secondCountableTopology_circleMap
  have _ : Nonempty CircleMap := nonempty_circleMap
  have _ : Nonempty Nice := hNice_dense.nonempty.to_subtype
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq Nice
  let g : ℕ → (Set.univ : Set CircleMap) := fun m ↦ ⟨(seq m).1, Set.mem_univ _⟩
  have hg_dense : DenseRange g := by
    rw [Metric.denseRange_iff]
    intro f r hr
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (denseRange_sub_of_dense hNice_dense hseq) f.1 r hr
    exact ⟨m, hm⟩
  have hno_iso_univ : ∀ (f : (Set.univ : Set CircleMap)) (r : ℝ), 0 < r →
      ∃ f' : (Set.univ : Set CircleMap), f' ≠ f ∧ dist f' f < r := fun f r hr ↦
    let ⟨f', hf'_ne, hf'_dist⟩ := no_isolated_circleMap f.1 hr
    ⟨⟨f', Set.mem_univ _⟩, fun h ↦ hf'_ne (congrArg Subtype.val h), hf'_dist⟩
  obtain ⟨A, hG, hD, hA⟩ := isGeneric_sLimitShadowing_on_closed isClosed_univ hg_dense hno_iso_univ
      MarkedPartitionInQPi fun m ρ hρ P_opt hP_opt ↦ by
    obtain ⟨G, hG_lift, hG_nice⟩ := (seq m).2
    obtain ⟨θ, _, Q, η, δ, _, hdist, hcond, hQ_qPi, href, _⟩ :=
      exists_specialPerturbation_of_isNicePALift hG_lift hG_nice
        (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity) hρ P_opt hP_opt
    exact ⟨θ, Q, η, δ, Set.mem_univ _, hdist, hcond, hQ_qPi, href⟩
  let φ := Homeomorph.Set.univ CircleMap
  refine ⟨φ '' A, ?_, φ.isDenseEmbedding.dense_image.mpr hD, ?_⟩
  · rw [φ.image_eq_preimage_symm A]
    exact hG.preimage φ.symm.continuous
  · rintro _ ⟨τ, hτ, rfl⟩
    exact hA τ hτ

/-- **Theorem 3 (`CircleMap`)**: s-limit shadowing is generic in `CircleMap`. -/
theorem isGeneric_sLimitShadowing_circleMap :
    IsGeneric (fun f : CircleMap ↦ HasSLimitShadowing (f : UnitAddCircle → UnitAddCircle)) := by
  obtain ⟨A, hG, hD, hA⟩ := exists_dense_gdelta_shadowing_circleMap
  exact isGeneric_iff.mpr ⟨A, hG, hD, fun τ hτ ↦ (hA τ hτ).1⟩

/-- **Corollary 4 (`CircleMap`, limit shadowing)**: limit shadowing is generic in `CircleMap`. -/
theorem isGeneric_limitShadowing_circleMap :
    IsGeneric (fun f : CircleMap ↦ HasLimitShadowing (f : UnitAddCircle → UnitAddCircle)) :=
  isGeneric_sLimitShadowing_circleMap.mono fun _ h ↦ hasLimitShadowing_of_hasSLimitShadowing h

/-- Periodic shadowing is generic in `CircleMap`. -/
theorem isGeneric_periodicShadowing_circleMap :
    IsGeneric (fun f : CircleMap ↦ HasPeriodicShadowing (f : UnitAddCircle → UnitAddCircle)) := by
  obtain ⟨A, hG, hD, hA⟩ := exists_dense_gdelta_shadowing_circleMap
  exact isGeneric_iff.mpr ⟨A, hG, hD, fun τ hτ ↦ (hA τ hτ).2.1⟩

/-- Classical shadowing is generic in `CircleMap`. -/
theorem isGeneric_shadowing_circleMap :
    IsGeneric (fun f : CircleMap ↦ HasShadowingProperty (f : UnitAddCircle → UnitAddCircle)) :=
  isGeneric_sLimitShadowing_circleMap.mono fun _ h ↦ hasShadowingProperty_of_hasSLimitShadowing h

/-- **Theorem 3 (`C(Circle, Circle)`, chordal metric $\rho$)**: s-limit shadowing is generic in
`C(Circle, Circle)`. -/
theorem isGeneric_sLimitShadowing_circleEuclideanMap :
    IsGeneric (fun F : C(Circle, Circle) ↦ HasSLimitShadowing (F : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleConjHomeo]
  simpa only [circleConjHomeo_apply, hasSLimitShadowing_circleConj_iff] using
    isGeneric_sLimitShadowing_circleMap

/-- **Corollary 4 (`C(Circle, Circle)`, chordal metric $\rho$)**: limit shadowing is generic in
`C(Circle, Circle)`. -/
theorem isGeneric_limitShadowing_circleEuclideanMap :
    IsGeneric (fun F : C(Circle, Circle) ↦ HasLimitShadowing (F : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleConjHomeo]
  simpa only [circleConjHomeo_apply, hasLimitShadowing_circleConj_iff] using
    isGeneric_limitShadowing_circleMap

/-- Periodic shadowing is generic in `C(Circle, Circle)` under $\rho$. -/
theorem isGeneric_periodicShadowing_circleEuclideanMap :
    IsGeneric (fun F : C(Circle, Circle) ↦ HasPeriodicShadowing (F : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleConjHomeo]
  simpa only [circleConjHomeo_apply, hasPeriodicShadowing_circleConj_iff] using
    isGeneric_periodicShadowing_circleMap

/-- Classical shadowing is generic in `C(Circle, Circle)` under $\rho$. -/
theorem isGeneric_shadowing_circleEuclideanMap :
    IsGeneric (fun F : C(Circle, Circle) ↦ HasShadowingProperty (F : Circle → Circle)) := by
  rw [← isGeneric_comp_homeomorph circleConjHomeo]
  simpa only [circleConjHomeo_apply, hasShadowingProperty_circleConj_iff] using
    isGeneric_shadowing_circleMap

end Theorem2ContinuousCircleMaps

section IntervalQuestion

/-- **Question A**: whether s-limit shadowing is generic in the space
`IntervalLMP` ($C_\lambda(I)$) of continuous Lebesgue measure-preserving interval maps. -/
def IntervalLMPGenericSLimitQuestion : Prop :=
  IsGeneric (fun f : IntervalLMP ↦ HasSLimitShadowing (f.1 : I → I))

/-- Characterization of `IntervalLMPGenericSLimitQuestion`. -/
@[simp, grind =]
lemma intervalLMPGenericSLimitQuestion_iff :
    IntervalLMPGenericSLimitQuestion ↔
      IsGeneric (fun f : IntervalLMP ↦ HasSLimitShadowing (f.1 : I → I)) :=
  Iff.rfl

/-- Definitional equality for `IntervalLMPGenericSLimitQuestion`. -/
lemma intervalLMPGenericSLimitQuestion_def :
    IntervalLMPGenericSLimitQuestion =
      IsGeneric (fun f : IntervalLMP ↦ HasSLimitShadowing (f.1 : I → I)) := by
  rfl

end IntervalQuestion

end Papers.arxiv_2104_03999
