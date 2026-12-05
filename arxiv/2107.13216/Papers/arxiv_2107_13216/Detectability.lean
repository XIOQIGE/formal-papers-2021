module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Sadat Mousavi, Somayeh Bahrami,
   Anastasios Kouvelas, "Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in
   Presence of Disturbances and Uncertainties", arXiv:2107.13216v1,
   https://arxiv.org/abs/2107.13216. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13216.Stabilizability

/-!
# Detectability Analysis of Mixed Traffic Systems

This module formalizes Section III-B (Detectability Analysis) of the source paper, proving that a
mixed traffic platoon on either a ring-road or an open-road is detectable whenever the CAV's own
state `(s̄₁, v̄₁)` is observed (`C_cav = [e₁ e₂]ᵀ`, or any output matrix `C` including the CAV):

1. **Zero-mode observability (`Property 4`)**:
   - The zero eigenvalue `λ = 0` is observable for both ring-road and open-road topologies when
     only the CAV's states are measured (`property4_zero_observable_cav`,
     `property4_zero_observable`).
2. **Detectability (`Theorem 2`)**:
   - No nonzero right eigenvector `ρ` of `A` with `0 ≤ Re(λ)` (including `λ = 0` and all
     `Re(λ) > 0`) lies in `ker C_cav` (`theorem2_detectable_cav`, `theorem2_detectable`).
   - On an open-road, `(A, C_cav)` is also continuously detectable in the strong Hurwitz sense
     (`Matrix.IsContinuousDetectable`, `theorem2_openRoad_continuousDetectable`).

## Source correspondence

- `\label{p3}` (Section III-B, Property 4): `property4_zero_observable_cav`,
  `property4_zero_observable`.
- Section III-B, Theorem 2 (`IEEE_ITS.tex:553`): `theorem2_detectable_cav`,
  `theorem2_detectable`, `theorem2_openRoad_continuousDetectable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix

private lemma sum_prod_fin_two_local {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n × Fin 2 → R) :
    (∑ ia : Fin n × Fin 2, f ia) = ∑ i : Fin n, (f (i, 0) + f (i, 1)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two _

/-- Core closed-right-half-plane right-eigenvector vanishing lemma: if `0 ≤ lam.re`,
`((stateMatrix topo p).map ofReal) *ᵥ ρ = lam • ρ`, and `ρ (0, a) = 0` for `a : Fin 2`, then
`ρ = 0`. -/
private lemma eq_zero_of_rightEig_closedRHP_of_cav_zero {n : ℕ} [NeZero n]
    (topo : RoadTopology) (p : MixedTrafficParams n) {lam : ℂ} (hre : 0 ≤ lam.re)
    (ρ : Fin n × Fin 2 → ℂ)
    (hA : ((stateMatrix topo p).map (algebraMap ℝ ℂ)) *ᵥ ρ = lam • ρ)
    (hcav : ∀ a : Fin 2, ρ (0, a) = 0) :
    ρ = 0 := by
  have hvk : ∀ k : ℕ, ∀ hk : k < n, ∀ a : Fin 2, ρ (⟨k, hk⟩, a) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk a
      exact hcav a
    | succ k ih =>
      intro hk a
      let ik : Fin n := ⟨k + 1, hk⟩
      have hik_pos : 0 < ik.val := by simp [ik]
      have hik_ne0 : ik ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [ik] at this
      let ρk : Fin 2 → ℂ := fun b ↦ ρ (ik, b)
      have hstep : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (hdvDiagBlock (p.beta1 ik) (p.beta2 ik)).map (algebraMap ℝ ℂ)) *ᵥ ρk = 0 := by
        ext b
        have hb := congrFun hA (ik, b)
        rw [stateMatrix_map_mulVec_pos (algebraMap ℝ ℂ) topo p ρ hik_pos b] at hb
        have hprev : (fun c ↦ ρ (⟨ik.val - 1, by omega⟩, c)) = 0 := by
          ext c
          have heq : (⟨ik.val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by simp [ik])
          rw [heq]
          exact ih (by omega) c
        rw [hprev, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at hb
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ρk]
        simp only [Pi.smul_apply, smul_eq_mul] at hb
        linear_combination -hb
      have hUnit := hdvDiagBlock_sub_isUnit (p.beta1_pos ik (Fin.val_ne_of_ne hik_ne0))
        (p.beta2_pos ik (Fin.val_ne_of_ne hik_ne0)) hre
      have hρk0 : ρk = 0 := Matrix.eq_zero_of_mulVec_eq_zero
        ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero hstep
      exact congrFun hρk0 a
  ext ⟨i, a⟩
  exact hvk i.val i.isLt a

/-- **Property 4 (`\label{p3}`)**: For both ring-road and open-road mixed traffic systems, the zero
eigenvalue `λ = 0` is observable even when only the single CAV's own states `(s̄₁, v̄₁)` are
measured (`cavObsMatrix n = [e₁ e₂]ᵀ`). -/
theorem property4_zero_observable_cav {n : ℕ} [NeZero n] (topo : RoadTopology)
    (p : MixedTrafficParams n) :
    IsObservableEigenvalue (stateMatrix topo p) (cavObsMatrix n) 0 := by
  intro ρ hne hA hC
  have hcav : ∀ a : Fin 2, ρ (0, a) = 0 := by
    intro a
    have ha := congrFun hC (0, a)
    rw [cavObsMatrix_def, obsMatrix_map_mulVec] at ha
    exact ha
  exact hne (eq_zero_of_rightEig_closedRHP_of_cav_zero topo p le_rfl ρ hA hcav)

/-- **Property 4 (`\label{p3}`, general CAV-including output)**: For any measurement schedule
`measured : Fin m → Fin n` that includes the CAV (`∃ k₀, measured k₀ = 0`), the zero eigenvalue
`λ = 0` is observable for `(stateMatrix topo p, obsMatrix measured)`. -/
theorem property4_zero_observable {n m : ℕ} [NeZero n] (topo : RoadTopology)
    (p : MixedTrafficParams n) {measured : Fin m → Fin n}
    (hcav_meas : ∃ k₀ : Fin m, measured k₀ = 0) :
    IsObservableEigenvalue (stateMatrix topo p) (obsMatrix measured) 0 := by
  intro ρ hne hA hC
  obtain ⟨k₀, hk₀⟩ := hcav_meas
  have hcav : ∀ a : Fin 2, ρ (0, a) = 0 := by
    intro a
    have ha := congrFun hC (k₀, a)
    rw [obsMatrix_map_mulVec, hk₀] at ha
    exact ha
  exact hne (eq_zero_of_rightEig_closedRHP_of_cav_zero topo p le_rfl ρ hA hcav)

/-- **Theorem 2 (`IEEE_ITS.tex:553`, CAV-only detectability)**:
For both ring-road and open-road mixed traffic systems, `(stateMatrix topo p, cavObsMatrix n)` is
detectable: every complex mode `λ` with `0 ≤ Re(λ)` satisfies `IsObservableEigenvalue`. -/
theorem theorem2_detectable_cav {n : ℕ} [NeZero n] (topo : RoadTopology)
    (p : MixedTrafficParams n) {lam : ℂ} (hre : 0 ≤ lam.re) :
    IsObservableEigenvalue (stateMatrix topo p) (cavObsMatrix n) lam := by
  intro ρ hne hA hC
  have hcav : ∀ a : Fin 2, ρ (0, a) = 0 := by
    intro a
    have ha := congrFun hC (0, a)
    rw [cavObsMatrix_def, obsMatrix_map_mulVec] at ha
    exact ha
  exact hne (eq_zero_of_rightEig_closedRHP_of_cav_zero topo p hre ρ hA hcav)

/-- **Theorem 2 (`IEEE_ITS.tex:553`, general CAV-including detectability)**:
For both ring-road and open-road mixed traffic systems and any output matrix `obsMatrix measured`
measuring the CAV (`∃ k₀, measured k₀ = 0`), every complex mode `λ` with `0 ≤ Re(λ)` satisfies
`IsObservableEigenvalue`. -/
theorem theorem2_detectable {n m : ℕ} [NeZero n] (topo : RoadTopology)
    (p : MixedTrafficParams n) {measured : Fin m → Fin n}
    (hcav_meas : ∃ k₀ : Fin m, measured k₀ = 0) {lam : ℂ} (hre : 0 ≤ lam.re) :
    IsObservableEigenvalue (stateMatrix topo p) (obsMatrix measured) lam := by
  intro ρ hne hA hC
  obtain ⟨k₀, hk₀⟩ := hcav_meas
  have hcav : ∀ a : Fin 2, ρ (0, a) = 0 := by
    intro a
    have ha := congrFun hC (k₀, a)
    rw [obsMatrix_map_mulVec, hk₀] at ha
    exact ha
  exact hne (eq_zero_of_rightEig_closedRHP_of_cav_zero topo p hre ρ hA hcav)

/-- Explicit observer gain `L` for an open-road mixed-traffic system observing only the CAV:
injects `-I₂` into the CAV's `2 × 2` diagonal block. -/
def openRoadObserverGain (n : ℕ) [NeZero n] : Matrix (Fin n × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun ia kb ↦ if ia.1 = 0 ∧ ia.2 = kb.2 then -1 else 0

/-- **Theorem 2 (`IEEE_ITS.tex:553`, strong Hurwitz detectability on an open-road)**:
For an open-road mixed-traffic system (`n ≥ 1`), `(stateMatrix .openRoad p, cavObsMatrix n)` is
continuously detectable (`Matrix.IsContinuousDetectable`), explicitly witnessed by
`openRoadObserverGain n`. -/
theorem theorem2_openRoad_continuousDetectable {n : ℕ} [NeZero n]
    (p : MixedTrafficParams n) :
    Matrix.IsContinuousDetectable (stateMatrix .openRoad p) (cavObsMatrix n) := by
  refine ⟨openRoadObserverGain n, ?_⟩
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro lam v hv hAv
  by_contra hre
  push Not at hre
  let Aobs := stateMatrix .openRoad p + openRoadObserverGain n * cavObsMatrix n
  have hLC_cav : (openRoadObserverGain n * cavObsMatrix n) (0, 0) (0, 0) = -1 ∧
      (openRoadObserverGain n * cavObsMatrix n) (0, 0) (0, 1) = 0 ∧
      (openRoadObserverGain n * cavObsMatrix n) (0, 1) (0, 0) = 0 ∧
      (openRoadObserverGain n * cavObsMatrix n) (0, 1) (0, 1) = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, openRoadObserverGain, Fintype.sum_prod_type]
  have hLC_other : ∀ i j : Fin n, ∀ a b : Fin 2, (i ≠ 0 ∨ j ≠ 0) →
      (openRoadObserverGain n * cavObsMatrix n) (i, a) (j, b) = 0 := by
    intro i j a b hij
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rcases hij with hi | hj
    · simp [openRoadObserverGain, hi]
    · simp [openRoadObserverGain, hj]
  have hv0 : ∀ a : Fin 2, v (0, a) = 0 := by
    have h0 := congrFun hAv (0, 0)
    have h1 := congrFun hAv (0, 1)
    have hrow0 : ((Aobs.map (algebraMap ℝ ℂ)) *ᵥ v) (0, 0) = -v (0, 0) - v (0, 1) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Aobs,
        Matrix.add_apply]
      rw [sum_prod_fin_two_local]
      have hterm (j : Fin n) :
          ((stateMatrix .openRoad p (0, 0) (j, 0) +
            (openRoadObserverGain n * cavObsMatrix n) (0, 0) (j, 0) : ℝ) : ℂ) * v (j, 0) +
          ((stateMatrix .openRoad p (0, 0) (j, 1) +
            (openRoadObserverGain n * cavObsMatrix n) (0, 0) (j, 1) : ℝ) : ℂ) * v (j, 1) =
          if j = 0 then -v (0, 0) - v (0, 1) else 0 := by
        by_cases hj : j = 0
        · subst hj
          simp [hLC_cav.1, hLC_cav.2.1]
          ring
        · have hjval : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [hjval, hLC_other 0 j 0 0 (Or.inr hj),
            hLC_other 0 j 0 1 (Or.inr hj), hj]
      have hsum : (∑ x : Fin n,
          (((stateMatrix .openRoad p (0, 0) (x, 0) +
              (openRoadObserverGain n * cavObsMatrix n) (0, 0) (x, 0) : ℝ) : ℂ) * v (x, 0) +
           ((stateMatrix .openRoad p (0, 0) (x, 1) +
              (openRoadObserverGain n * cavObsMatrix n) (0, 0) (x, 1) : ℝ) : ℂ) * v (x, 1))) =
          ∑ x : Fin n, if x = 0 then -v (0, 0) - v (0, 1) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      simpa using hsum
    have hrow1 : ((Aobs.map (algebraMap ℝ ℂ)) *ᵥ v) (0, 1) = -v (0, 1) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Aobs,
        Matrix.add_apply]
      rw [sum_prod_fin_two_local]
      have hterm (j : Fin n) :
          ((stateMatrix .openRoad p (0, 1) (j, 0) +
            (openRoadObserverGain n * cavObsMatrix n) (0, 1) (j, 0) : ℝ) : ℂ) * v (j, 0) +
          ((stateMatrix .openRoad p (0, 1) (j, 1) +
            (openRoadObserverGain n * cavObsMatrix n) (0, 1) (j, 1) : ℝ) : ℂ) * v (j, 1) =
          if j = 0 then -v (0, 1) else 0 := by
        by_cases hj : j = 0
        · subst hj
          simp [hLC_cav.2.2.1, hLC_cav.2.2.2]
        · have hjval : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [hjval, hLC_other 0 j 1 0 (Or.inr hj),
            hLC_other 0 j 1 1 (Or.inr hj), hj]
      have hsum : (∑ x : Fin n,
          (((stateMatrix .openRoad p (0, 1) (x, 0) +
              (openRoadObserverGain n * cavObsMatrix n) (0, 1) (x, 0) : ℝ) : ℂ) * v (x, 0) +
           ((stateMatrix .openRoad p (0, 1) (x, 1) +
              (openRoadObserverGain n * cavObsMatrix n) (0, 1) (x, 1) : ℝ) : ℂ) * v (x, 1))) =
          ∑ x : Fin n, if x = 0 then -v (0, 1) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      simpa using hsum
    rw [hrow1, Pi.smul_apply, smul_eq_mul] at h1
    have hlam1 : lam + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith
    have hv01 : v (0, 1) = 0 := by
      have hfac : (lam + 1) * v (0, 1) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp hfac).resolve_left hlam1
    rw [hrow0, hv01, sub_zero, Pi.smul_apply, smul_eq_mul] at h0
    have hv00 : v (0, 0) = 0 := by
      have hfac : (lam + 1) * v (0, 0) = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp hfac).resolve_left hlam1
    intro a; fin_cases a <;> assumption
  have hvk : ∀ k : ℕ, ∀ hk : k < n, ∀ a : Fin 2, v (⟨k, hk⟩, a) = 0 := by
    intro k
    induction k with
    | zero => intro hk a; exact hv0 a
    | succ k ih =>
      intro hk a
      let ik : Fin n := ⟨k + 1, hk⟩
      have hik_pos : 0 < ik.val := by simp [ik]
      have hik_ne0 : ik ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [ik] at this
      let vk : Fin 2 → ℂ := fun b ↦ v (ik, b)
      have hstep : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (hdvDiagBlock (p.beta1 ik) (p.beta2 ik)).map (algebraMap ℝ ℂ)) *ᵥ vk = 0 := by
        ext b
        have hb := congrFun hAv (ik, b)
        have hrow : ((Aobs.map (algebraMap ℝ ℂ)) *ᵥ v) (ik, b) =
            (((stateMatrix .openRoad p).map (algebraMap ℝ ℂ)) *ᵥ v) (ik, b) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Aobs,
            Matrix.add_apply]
          refine Finset.sum_congr rfl fun ⟨j, c⟩ _ ↦ ?_
          rw [hLC_other ik j b c (Or.inl hik_ne0), add_zero]
        rw [hrow, stateMatrix_map_mulVec_pos (algebraMap ℝ ℂ) .openRoad p v hik_pos b] at hb
        have hprev : (fun c ↦ v (⟨ik.val - 1, by omega⟩, c)) = 0 := by
          ext c
          have heq : (⟨ik.val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by simp [ik])
          rw [heq]
          exact ih (by omega) c
        rw [hprev, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at hb
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vk]
        simp only [Pi.smul_apply, smul_eq_mul] at hb
        linear_combination -hb
      have hUnit := hdvDiagBlock_sub_isUnit (p.beta1_pos ik (Fin.val_ne_of_ne hik_ne0))
        (p.beta2_pos ik (Fin.val_ne_of_ne hik_ne0)) hre
      have hvk0 : vk = 0 := Matrix.eq_zero_of_mulVec_eq_zero
        ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero hstep
      exact congrFun hvk0 a
  apply hv
  ext ⟨i, a⟩
  exact hvk i.val i.isLt a

end Papers.arxiv_2107_13216
