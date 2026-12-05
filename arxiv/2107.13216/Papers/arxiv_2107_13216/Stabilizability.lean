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

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Papers.arxiv_2107_13216.TrafficModel

import PaperLib.Optimization.FeedbackLinearization.Brunovsky

/-!
# Stabilizability Analysis of Mixed Traffic Systems

This module formalizes Section III-A (Stabilizability Analysis) of the source paper for mixed
traffic platoons on both single-lane ring-roads and open-roads:

1. **Zero-mode left nullspace (`Property 2` and `Property 3`)**:
   - On a ring-road (`n ≥ 2`), `(A, B)` admits a unique one-dimensional uncontrollable left
     eigenspace at `λ = 0`, spanned by `ringRoadUnctrlVec n = [1, 0, 1, 0, ..., 1, 0]ᵀ`
     (`property2_ringRoad_uncontrollable_zero_subspace`).
   - On an open-road (`n ≥ 2`), `λ = 0` is controllable (`property3_openRoad_zero_controllable`).
2. **Nonsingularity of HDV diagonal blocks (`Lemma 1`)**:
   - For every `λ : ℂ` with `0 ≤ λ.re` (hence in particular `0 < λ.re`) and any HDV parameters
     `β₁, β₂ > 0`, `λ • 1 - A_{i2}` has nonzero determinant `λ^2 + β₂ λ + β₁ ≠ 0` and is
     invertible (`hdvDiagBlock_sub_isUnit`, `lemma1_hdvDiagBlock_nonsingular`).
3. **Stabilizability (`Theorem 1` and `Remark 1`)**:
   - Neither ring-road nor open-road state matrices have any complex eigenvalue `λ` with
     `0 ≤ λ.re` and `λ ≠ 0` (`no_eigenvalue_closedRHP_ne_zero`).
   - Consequently, on an open-road `(A, B)` is continuously stabilizable in the strong Hurwitz
     sense (`Matrix.IsContinuousStabilizable`, `theorem1_openRoad_continuousStabilizable`),
     whereas on a ring-road every eigenvalue with `0 < λ.re` (and `0 ≤ λ.re`, `λ ≠ 0`) is
     controllable (`theorem1_ringRoad_openRHP_controllable`), while the uncontrollable mode at
     `λ = 0` prevents Hurwitz feedback (`ringRoad_not_continuousStabilizable`).
   - `remark1_wang_condition_unnecessary` exhibits a concrete mixed-traffic system violating
     Wang et al.'s algebraic constraint `β_{k1}^2 - β_{i2} β_{k1} β_{k3} + β_{i1} β_{k3}^2 ≠ 0`
     that remains stabilizable.

## Source correspondence

- `\label{pp}` (Section III-A, Property 2): `ringRoadUnctrlVec`,
  `property2_ringRoad_uncontrollable_zero_subspace`.
- `\label{ppadd}` (Section III-A, Property 3): `property3_openRoad_zero_controllable`.
- `\label{lem1}` (Section III-A, Lemma 1): `hdvDiagBlock_sub_isUnit`,
  `lemma1_hdvDiagBlock_nonsingular`.
- `\label{T}` (Section III-A, Theorem 1): `no_eigenvalue_closedRHP_ne_zero`,
  `theorem1_openRoad_continuousStabilizable`, `theorem1_ringRoad_openRHP_controllable`.
- Section III-A, Remark 1: `remark1_wang_condition_unnecessary`.

## Formalization Notes

- On a ring-road, `λ = 0` (`Re(0) = 0`) has a 1-dimensional uncontrollable left eigenspace
  (`Property 2`), so no state feedback `K` makes `A + B * K` Hurwitz stable
  (`ringRoad_not_continuousStabilizable`), even though all modes with `Re(λ) > 0` (and
  `Re(λ) ≥ 0, λ ≠ 0`) are controllable.
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix

/-! ### 1. Zero-Eigenvalue Left Eigenspace (`Property 2` and `Property 3`) -/

/-- The canonical left nullvector `ρ = [1, 0, 1, 0, ..., 1, 0]ᵀ` of `(stateMatrix .ringRoad p,
inputMatrix .ringRoad n)` corresponding to total ring-road spacing conservation `∑ s̄_i = 0`. -/
def ringRoadUnctrlVec (n : ℕ) : Fin n × Fin 2 → ℝ :=
  fun ia ↦ if ia.2 = 0 then 1 else 0

@[simp] lemma ringRoadUnctrlVec_apply (n : ℕ) (i : Fin n) (a : Fin 2) :
    ringRoadUnctrlVec n (i, a) = if a = 0 then 1 else 0 := rfl

lemma ringRoadUnctrlVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : ringRoadUnctrlVec n ≠ 0 := by
  intro h0
  have h := congrFun h0 (⟨0, hn⟩, 0)
  simp at h

private lemma transpose_cavDiagBlock_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R)
    (v : Fin 2 → R) :
    (cavDiagBlockᵀ.map f) *ᵥ v = ![0, -v 0] := by
  ext b
  fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma transpose_cavWrapBlock_ringRoad_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R)
    (v : Fin 2 → R) :
    ((cavWrapBlock .ringRoad)ᵀ.map f) *ᵥ v = ![0, v 0] := by
  ext b
  fin_cases b <;> simp [Matrix.mulVec, dotProduct]

private lemma transpose_hdvSubBlock_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R) (b3 : ℝ)
    (v : Fin 2 → R) :
    ((hdvSubBlock b3)ᵀ.map f) *ᵥ v = ![0, v 0 + f b3 * v 1] := by
  ext b
  fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma transpose_hdvDiagBlock_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R) (b1 b2 : ℝ)
    (v : Fin 2 → R) :
    ((hdvDiagBlock b1 b2)ᵀ.map f) *ᵥ v =
      ![f b1 * v 1, -v 0 - f b2 * v 1] := by
  ext b
  fin_cases b
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma leftNull_structure {R : Type*} [Field R] [Algebra ℝ R] {n : ℕ}
    (hn : 2 ≤ n) (topo : RoadTopology) (p : MixedTrafficParams n) (ρ : Fin n × Fin 2 → R)
    (hA : ((stateMatrix topo p)ᵀ.map (algebraMap ℝ R)) *ᵥ ρ = 0) :
    (∀ i : Fin n, 0 < i.val → ρ (i, 1) = 0) ∧
      (∀ i : Fin n, ρ (i, 0) = ρ (⟨0, by omega⟩, 0)) ∧
      (topo = .openRoad → ρ (⟨0, by omega⟩, 0) = 0) := by
  have hcol_mid : ∀ (j : Fin n), 0 < j.val → ∀ hjn : j.val + 1 < n,
      ρ (j, 1) = 0 ∧ ρ (j, 0) = ρ (⟨j.val + 1, hjn⟩, 0) +
        (algebraMap ℝ R (p.beta3 ⟨j.val + 1, hjn⟩)) * ρ (⟨j.val + 1, hjn⟩, 1) := by
    intro j hj0 hjn
    have hb0 := congrFun hA (j, 0)
    have hb1 := congrFun hA (j, 1)
    rw [transpose_stateMatrix_map_mulVec_mid (algebraMap ℝ R) topo p ρ hj0 hjn 0,
      transpose_hdvDiagBlock_mulVec, transpose_hdvSubBlock_mulVec] at hb0
    rw [transpose_stateMatrix_map_mulVec_mid (algebraMap ℝ R) topo p ρ hj0 hjn 1,
      transpose_hdvDiagBlock_mulVec, transpose_hdvSubBlock_mulVec] at hb1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hb0 hb1
    have hb1_pos : (algebraMap ℝ R (p.beta1 j)) ≠ 0 := by
      simpa using ((algebraMap ℝ R).injective.ne (p.beta1_pos j (by omega)).ne')
    have hρ1 : ρ (j, 1) = 0 := (mul_eq_zero.mp hb0).resolve_left hb1_pos
    refine ⟨hρ1, ?_⟩
    rw [hρ1, mul_zero, sub_zero] at hb1
    linear_combination -hb1
  let hlast_idx : Fin n := ⟨n - 1, by omega⟩
  have hlast_pos : 0 < hlast_idx.val := by dsimp [hlast_idx]; omega
  have hlast0 := congrFun hA (hlast_idx, 0)
  have hlast1 := congrFun hA (hlast_idx, 1)
  rw [transpose_stateMatrix_map_mulVec_last hn (algebraMap ℝ R) topo p ρ 0,
    transpose_hdvDiagBlock_mulVec] at hlast0
  rw [transpose_stateMatrix_map_mulVec_last hn (algebraMap ℝ R) topo p ρ 1,
    transpose_hdvDiagBlock_mulVec] at hlast1
  have hlast_snd : ρ (hlast_idx, 1) = 0 := by
    have hwrap0 : (((cavWrapBlock topo)ᵀ.map (algebraMap ℝ R)) *ᵥ
        (fun a ↦ ρ (⟨0, by omega⟩, a))) 0 = 0 := by
      cases topo <;> simp [Matrix.mulVec, dotProduct]
    rw [hwrap0, zero_add] at hlast0
    simp only [Pi.zero_apply, Matrix.cons_val_zero] at hlast0
    have hb1_pos : (algebraMap ℝ R (p.beta1 hlast_idx)) ≠ 0 := by
      simpa using ((algebraMap ℝ R).injective.ne (p.beta1_pos hlast_idx (by omega)).ne')
    exact (mul_eq_zero.mp hlast0).resolve_left hb1_pos
  have hsec1 : ∀ i : Fin n, 0 < i.val → ρ (i, 1) = 0 := by
    intro i hi
    by_cases hin : i.val + 1 < n
    · exact (hcol_mid i hi hin).1
    · have heq : i = hlast_idx := Fin.ext (by dsimp [hlast_idx]; omega)
      exact heq ▸ hlast_snd
  have hcol0 := congrFun hA (⟨0, by omega⟩, 1)
  rw [transpose_stateMatrix_map_mulVec_zero hn (algebraMap ℝ R) topo p ρ 1,
    transpose_cavDiagBlock_mulVec, transpose_hdvSubBlock_mulVec] at hcol0
  simp only [Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hcol0
  have h01 : ρ (⟨0, by omega⟩, 0) = ρ (⟨1, by omega⟩, 0) := by
    have h11 : ρ (⟨1, by omega⟩, 1) = 0 := hsec1 ⟨1, by omega⟩ (by simp)
    rw [h11, mul_zero, add_zero] at hcol0
    linear_combination -hcol0
  have hchain : ∀ k : ℕ, ∀ hk : k < n, ρ (⟨k, hk⟩, 0) = ρ (⟨0, by omega⟩, 0) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      cases k with
      | zero => exact h01.symm
      | succ k' =>
        have hk1 : k' + 1 < n := by omega
        have hmid := (hcol_mid ⟨k' + 1, hk1⟩ (by simp) hk).2
        have hnext1 : ρ (⟨k' + 2, hk⟩, 1) = 0 := hsec1 ⟨k' + 2, hk⟩ (by simp)
        rw [hnext1, mul_zero, add_zero] at hmid
        rw [← hmid, ih hk1]
  refine ⟨hsec1, fun i ↦ hchain i.val i.isLt, fun hopen ↦ ?_⟩
  subst hopen
  have hwrap1 : (((cavWrapBlock .openRoad)ᵀ.map (algebraMap ℝ R)) *ᵥ
      (fun a ↦ ρ (⟨0, by omega⟩, a))) 1 = 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [hwrap1, zero_add] at hlast1
  simp only [Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hlast1
  have hlast_snd' : ρ (⟨n - 1, by omega⟩, 1) = 0 := hlast_snd
  rw [hlast_snd', mul_zero, sub_zero] at hlast1
  have hlast_eq0 : ρ (hlast_idx, 0) = 0 := by linear_combination -hlast1
  rw [hchain (n - 1) (by omega)] at hlast_eq0
  exact hlast_eq0

/-- **Property 2 (`\label{pp}`)**: For a ring-road mixed traffic system with `n ≥ 2` vehicles,
the pair `(A, B)` has a one-dimensional uncontrollable left eigenspace at `λ = 0`, spanned by
`ringRoadUnctrlVec n = [1, 0, 1, 0, ..., 1, 0]ᵀ`. -/
theorem property2_ringRoad_uncontrollable_zero_subspace {n : ℕ} (hn : 2 ≤ n)
    (p : MixedTrafficParams n) :
    (∀ ρ : Fin n × Fin 2 → ℝ,
      ((stateMatrix .ringRoad p)ᵀ *ᵥ ρ = 0 ∧ (inputMatrix .ringRoad n)ᵀ *ᵥ ρ = 0) ↔
        ∃ α : ℝ, ρ = α • ringRoadUnctrlVec n) ∧
      ¬ IsControllableEigenvalue (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) 0 := by
  have hnull : (stateMatrix .ringRoad p)ᵀ *ᵥ ringRoadUnctrlVec n = 0 ∧
      (inputMatrix .ringRoad n)ᵀ *ᵥ ringRoadUnctrlVec n = 0 := by
    constructor
    · ext ⟨j, b⟩
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj]
        rw [show ((stateMatrix .ringRoad p)ᵀ *ᵥ ringRoadUnctrlVec n) (⟨0, by omega⟩, b) =
            (((stateMatrix .ringRoad p)ᵀ.map (RingHom.id ℝ)) *ᵥ ringRoadUnctrlVec n)
              (⟨0, by omega⟩, b) by simp]
        rw [transpose_stateMatrix_map_mulVec_zero hn (RingHom.id ℝ) .ringRoad p _ b,
          transpose_cavDiagBlock_mulVec, transpose_hdvSubBlock_mulVec]
        fin_cases b <;> simp
      · by_cases hjn : j.val + 1 < n
        · rw [show ((stateMatrix .ringRoad p)ᵀ *ᵥ ringRoadUnctrlVec n) (j, b) =
              (((stateMatrix .ringRoad p)ᵀ.map (RingHom.id ℝ)) *ᵥ ringRoadUnctrlVec n) (j, b)
              by simp]
          rw [transpose_stateMatrix_map_mulVec_mid (RingHom.id ℝ) .ringRoad p _ (by omega) hjn b,
            transpose_hdvDiagBlock_mulVec, transpose_hdvSubBlock_mulVec]
          fin_cases b <;> simp
        · have hj : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj]
          rw [show ((stateMatrix .ringRoad p)ᵀ *ᵥ ringRoadUnctrlVec n) (⟨n - 1, by omega⟩, b) =
              (((stateMatrix .ringRoad p)ᵀ.map (RingHom.id ℝ)) *ᵥ ringRoadUnctrlVec n)
                (⟨n - 1, by omega⟩, b) by simp]
          rw [transpose_stateMatrix_map_mulVec_last hn (RingHom.id ℝ) .ringRoad p _ b,
            transpose_cavWrapBlock_ringRoad_mulVec, transpose_hdvDiagBlock_mulVec]
          fin_cases b <;> simp
    · ext c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      have hterm (i : Fin n) : (∑ a : Fin 2,
          (if i.val = 0 then cavInputBlock .ringRoad a c else 0) *
            ringRoadUnctrlVec n (i, a)) = 0 := by
        by_cases hi : i.val = 0
        · rw [Fin.sum_univ_two]
          simp [hi]
        · simp [hi]
      simp only [inputMatrix_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp
  refine ⟨fun ρ ↦ ⟨fun ⟨hA, hB⟩ ↦ ?_, ?_⟩, fun hctrl ↦ ?_⟩
  · have hA' : ((stateMatrix .ringRoad p)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ
        (fun ia ↦ (ρ ia : ℂ)) = 0 := by
      ext ia
      have h0 := congrFun hA ia
      have hmap : (((stateMatrix .ringRoad p)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ
          fun ia ↦ (ρ ia : ℂ)) ia =
          algebraMap ℝ ℂ (((stateMatrix .ringRoad p)ᵀ *ᵥ ρ) ia) := by
        simp [Matrix.mulVec, dotProduct]
      rw [hmap, h0]
      simp
    obtain ⟨hsec1, hfirst, _⟩ := leftNull_structure hn .ringRoad p (algebraMap ℝ ℂ ∘ ρ) hA'
    have hsec1_r : ∀ i : Fin n, 0 < i.val → ρ (i, 1) = 0 := fun i hi ↦
      (algebraMap ℝ ℂ).injective (by simpa using hsec1 i hi)
    have hfirst_r : ∀ i : Fin n, ρ (i, 0) = ρ (⟨0, by omega⟩, 0) := fun i ↦
      (algebraMap ℝ ℂ).injective (by simpa using hfirst i)
    have h01 : ρ (⟨0, by omega⟩, 1) = 0 := by
      let c0 : Fin (ctrlInputDim .ringRoad) := ⟨0, by simp⟩
      have hb := congrFun hB c0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hb
      rw [Fintype.sum_prod_type] at hb
      have hterm (i : Fin n) : (∑ a : Fin 2,
          inputMatrix .ringRoad n (i, a) c0 * ρ (i, a)) =
          if i.val = 0 then ρ (i, 1) else 0 := by
        by_cases hi : i.val = 0
        · rw [Fin.sum_univ_two]
          simp [hi]
        · simp [hi]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i] at hb
      have hsum : (∑ i : Fin n, if i.val = 0 then ρ (i, 1) else 0) = ρ (⟨0, by omega⟩, 1) :=
        Finset.sum_eq_single ⟨0, by omega⟩
          (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      rwa [hsum] at hb
    refine ⟨ρ (⟨0, by omega⟩, 0), funext fun ⟨i, a⟩ ↦ ?_⟩
    fin_cases a
    · simp [hfirst_r i]
    · by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        simp [h01]
      · have hzero := hsec1_r i (by omega)
        simp [hzero]
  · rintro ⟨α, rfl⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hnull.1, hnull.2, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩
  · let ρℂ : Fin n × Fin 2 → ℂ := fun ia ↦ algebraMap ℝ ℂ (ringRoadUnctrlVec n ia)
    have hn1 : 1 ≤ n := by omega
    have hne : ρℂ ≠ 0 := fun h ↦ ringRoadUnctrlVec_ne_zero hn1
      (funext fun ia ↦ (algebraMap ℝ ℂ).injective (by simpa [ρℂ] using congrFun h ia))
    have hAℂ : ((stateMatrix .ringRoad p)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρℂ = (0 : ℂ) • ρℂ := by
      ext ia
      have h0 := congrFun hnull.1 ia
      have hmap : (((stateMatrix .ringRoad p)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρℂ) ia =
          algebraMap ℝ ℂ (((stateMatrix .ringRoad p)ᵀ *ᵥ ringRoadUnctrlVec n) ia) := by
        simp [ρℂ, Matrix.mulVec, dotProduct]
      rw [hmap, h0]
      simp
    have hBℂ : ((inputMatrix .ringRoad n)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρℂ = 0 := by
      ext c
      have h0 := congrFun hnull.2 c
      have hmap : (((inputMatrix .ringRoad n)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρℂ) c =
          algebraMap ℝ ℂ (((inputMatrix .ringRoad n)ᵀ *ᵥ ringRoadUnctrlVec n) c) := by
        simp only [ρℂ, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
          map_sum, map_mul]
      rw [hmap, h0]
      simp
    exact hctrl ρℂ hne hAℂ hBℂ

/-- **Property 3 (`\label{ppadd}`)**: For an open-road mixed traffic system with `n ≥ 2` vehicles,
the zero eigenvalue `λ = 0` is controllable for `(A, B)`. -/
theorem property3_openRoad_zero_controllable {n : ℕ} (hn : 2 ≤ n) (p : MixedTrafficParams n) :
    IsControllableEigenvalue (stateMatrix .openRoad p) (inputMatrix .openRoad n) 0 := by
  intro ρ hne hA hB
  rw [zero_smul] at hA
  obtain ⟨hsec1, hfirst, hopen⟩ := leftNull_structure hn .openRoad p ρ hA
  have h00 : ρ (⟨0, by omega⟩, 0) = 0 := hopen rfl
  have h01 : ρ (⟨0, by omega⟩, 1) = 0 := by
    let c1 : Fin (ctrlInputDim .openRoad) := ⟨1, by simp⟩
    have hc1 : c1.val = 1 := rfl
    have hb := congrFun hB c1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Matrix.transpose_apply, Pi.zero_apply] at hb
    rw [Fintype.sum_prod_type] at hb
    have hterm (i : Fin n) : (∑ a : Fin 2,
        ((inputMatrix .openRoad n (i, a) c1) : ℂ) * ρ (i, a)) =
        if i.val = 0 then ρ (i, 1) else 0 := by
      by_cases hi : i.val = 0
      · rw [Fin.sum_univ_two]
        simp only [inputMatrix_apply, hi, ↓reduceIte, cavInputBlock_openRoad_apply, hc1]
        simp
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i] at hb
    have hsum : (∑ i : Fin n, if i.val = 0 then ρ (i, 1) else 0) = ρ (⟨0, by omega⟩, 1) :=
      Finset.sum_eq_single ⟨0, by omega⟩
        (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rwa [hsum] at hb
  apply hne
  ext ⟨i, a⟩
  fin_cases a
  · simp [hfirst i, h00]
  · by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]
      exact h01
    · exact hsec1 i (by omega)

/-! ### 2. Nonsingularity of HDV Diagonal Blocks (`Lemma 1`) -/

/-- For `β₁, β₂ > 0` and any `λ : ℂ` in the closed right half-plane `0 ≤ λ.re`, the quadratic
characteristic factor `λ^2 + β₂ λ + β₁` is nonzero, so `λ • 1 - A_{i2}` is invertible. -/
theorem hdvDiagBlock_sub_isUnit {b1 b2 : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2)
    {lam : ℂ} (hre : 0 ≤ lam.re) :
    IsUnit (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (hdvDiagBlock b1 b2).map (algebraMap ℝ ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (hdvDiagBlock b1 b2).map (algebraMap ℝ ℂ)).det =
      lam ^ 2 + (b2 : ℂ) * lam + (b1 : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Complex.coe_algebraMap, hdvDiagBlock_apply]
    norm_num
    ring
  rw [hdet]
  intro h0
  have him := congrArg Complex.im h0
  have hre_eq := congrArg Complex.re h0
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have him_zero : lam.im = 0 := by
    have hfac : (2 * lam.re + b2) * lam.im = 0 := by linarith
    have hpos : 0 < 2 * lam.re + b2 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hpos.ne'
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, Complex.zero_re, him_zero, mul_zero] at hre_eq
  nlinarith

/-- **Lemma 1 (`\label{lem1}`)**: Let `λ ∈ ℂ` with `Re(λ) > 0` and let `A_{i2}` be the `2 × 2`
diagonal block of HDV `i ≥ 2`. Then `λ I - A_{i2}` is nonsingular (`IsUnit`). -/
theorem lemma1_hdvDiagBlock_nonsingular {n : ℕ} (p : MixedTrafficParams n)
    {i : Fin n} (hi : i.val ≠ 0) {lam : ℂ} (hre : 0 < lam.re) :
    IsUnit (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (hdvDiagBlock (p.beta1 i) (p.beta2 i)).map (algebraMap ℝ ℂ)) :=
  hdvDiagBlock_sub_isUnit (p.beta1_pos i hi) (p.beta2_pos i hi) hre.le

/-! ### 3. Stabilizability Analysis (`Theorem 1` and `Remark 1`) -/

private lemma cavDiagBlock_sub_isUnit {lam : ℂ} (hlam : lam ≠ 0) :
    IsUnit (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - cavDiagBlock.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    Complex.coe_algebraMap, cavDiagBlock_apply]
  norm_num
  exact hlam

private lemma inv_cavDiagBlock_sub {lam : ℂ} (hlam : lam ≠ 0) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - cavDiagBlock.map (algebraMap ℝ ℂ))⁻¹ =
      Matrix.of fun a b : Fin 2 ↦
        if a = 0 then (if b = 0 then lam⁻¹ else -(lam ^ 2)⁻¹)
        else (if b = 0 then 0 else lam⁻¹) := by
  let M := lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - cavDiagBlock.map (algebraMap ℝ ℂ)
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b : Fin 2 ↦
    if a = 0 then (if b = 0 then lam⁻¹ else -(lam ^ 2)⁻¹)
    else (if b = 0 then 0 else lam⁻¹)
  have hMN : M * N = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    ring
  exact Matrix.inv_eq_right_inv hMN

private lemma ring_action_closedRHP_ne_zero {n : ℕ} (hn : 2 ≤ n) (topo : RoadTopology)
    (p : MixedTrafficParams n) {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0)
    (ρ : Fin n × Fin 2 → ℂ)
    (hA : ((stateMatrix topo p)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ = lam • ρ) :
    ρ = 0 := by
  have : NeZero n := ⟨by omega⟩
  let L0 : Matrix (Fin 2) (Fin 2) ℂ :=
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - cavDiagBlock.map (algebraMap ℝ ℂ))⁻¹
  let L : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    if i = 0 then L0
    else (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (hdvDiagBlock (p.beta1 i) (p.beta2 i)).map (algebraMap ℝ ℂ))⁻¹
  let A1 : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    if i = 0 then (cavWrapBlock topo).map (algebraMap ℝ ℂ)
    else (hdvSubBlock (p.beta3 i)).map (algebraMap ℝ ℂ)
  let ρv : Fin n → Fin 2 → ℂ := fun i a ↦ ρ (i, a)
  have hUnitL (j : Fin n) : IsUnit (L j) := by
    by_cases hj0 : j = 0
    · simp only [L, hj0, ↓reduceIte, L0, Matrix.isUnit_nonsing_inv_iff]
      exact cavDiagBlock_sub_isUnit hlam
    · have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp only [L, hj0, ↓reduceIte, Matrix.isUnit_nonsing_inv_iff]
      exact hdvDiagBlock_sub_isUnit (p.beta1_pos j hjv) (p.beta2_pos j hjv) hre
  have hinv_eq (j : Fin n) : (L j)⁻¹ = (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (if j.val = 0 then cavDiagBlock else hdvDiagBlock (p.beta1 j) (p.beta2 j)).map
        (algebraMap ℝ ℂ)) := by
    by_cases hj0 : j = 0
    · simp only [L, L0, hj0, ↓reduceIte]
      exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (cavDiagBlock_sub_isUnit hlam))
    · have hjv : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp only [L, hj0, hjv, ↓reduceIte]
      exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (hdvDiagBlock_sub_isUnit (p.beta1_pos j hjv) (p.beta2_pos j hjv) hre))
  have hrec : ∀ j : Fin n, ∀ hjn : j.val + 1 < n,
      ρv j = ((A1 ⟨j.val + 1, hjn⟩ * L j)ᵀ) *ᵥ ρv ⟨j.val + 1, hjn⟩ := by
    intro j hjn
    have hstep : (L j)ᵀ *ᵥ (((A1 ⟨j.val + 1, hjn⟩)ᵀ) *ᵥ ρv ⟨j.val + 1, hjn⟩) =
        (L j)ᵀ *ᵥ (((L j)⁻¹)ᵀ *ᵥ ρv j) := by
      congr 1
      rw [hinv_eq j]
      ext b
      have hb := congrFun hA (j, b)
      simp only [Pi.smul_apply, smul_eq_mul] at hb
      have hj1_ne0 : (⟨j.val + 1, hjn⟩ : Fin n) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      have hA1 : A1 ⟨j.val + 1, hjn⟩ =
          (hdvSubBlock (p.beta3 ⟨j.val + 1, hjn⟩)).map (algebraMap ℝ ℂ) := by
        simp [A1, hj1_ne0]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hb' := hb
        rw [hj] at hb'
        rw [transpose_stateMatrix_map_mulVec_zero hn (algebraMap ℝ ℂ) topo p ρ b] at hb'
        have h1eq : (⟨1, by omega⟩ : Fin n) = ⟨j.val + 1, hjn⟩ := Fin.ext (by simp [hj0])
        have hlhs : ((A1 ⟨j.val + 1, hjn⟩)ᵀ *ᵥ ρv ⟨j.val + 1, hjn⟩) b =
            (((hdvSubBlock (p.beta3 ⟨1, by omega⟩))ᵀ.map (algebraMap ℝ ℂ)) *ᵥ
              fun a ↦ ρ (⟨1, by omega⟩, a)) b := by
          rw [hA1, ← h1eq, Matrix.transpose_map]
        have hrhs : ((lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (if j.val = 0 then cavDiagBlock
              else hdvDiagBlock (p.beta1 j) (p.beta2 j)).map (algebraMap ℝ ℂ))ᵀ *ᵥ ρv j) b =
            lam * ρ (⟨0, by omega⟩, b) -
              ((cavDiagBlockᵀ.map (algebraMap ℝ ℂ)) *ᵥ fun a ↦ ρ (⟨0, by omega⟩, a)) b := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, transpose_sub,
            transpose_smul, transpose_one, Matrix.transpose_map, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, ρv]
          have hjval : ∀ a : Fin 2, ρ (j, a) = ρ (⟨0, by omega⟩, a) := fun a ↦
            congrArg (fun x ↦ ρ (x, a)) hj
          simp only [hjval]
        rw [hlhs, hrhs]
        linear_combination hb'
      · rw [transpose_stateMatrix_map_mulVec_mid (algebraMap ℝ ℂ) topo p ρ (by omega) hjn b] at hb
        simp only [hj0, ↓reduceIte, hA1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          transpose_sub, transpose_smul, transpose_one, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, ρv]
        simp only [Matrix.transpose_map] at hb ⊢
        linear_combination hb
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      at hstep
    have hLmul' : (L j)⁻¹ * L j = 1 :=
      Matrix.nonsing_inv_mul (L j) ((Matrix.isUnit_iff_isUnit_det (L j)).mp (hUnitL j))
    rw [hLmul', Matrix.transpose_one, Matrix.one_mulVec] at hstep
    exact hstep.symm
  let hlast_idx : Fin n := ⟨n - 1, by omega⟩
  have hlast_ne0 : hlast_idx ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [hlast_idx] at this; omega
  have hrec_last : ρv hlast_idx = ((A1 0 * L hlast_idx)ᵀ) *ᵥ ρv 0 := by
    have hstep : (L hlast_idx)ᵀ *ᵥ (((A1 0)ᵀ) *ᵥ ρv 0) =
        (L hlast_idx)ᵀ *ᵥ (((L hlast_idx)⁻¹)ᵀ *ᵥ ρv hlast_idx) := by
      congr 1
      rw [hinv_eq hlast_idx]
      have hlast_val : hlast_idx.val ≠ 0 := Fin.val_ne_of_ne hlast_ne0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast_val)]
      ext b
      have hb := congrFun hA (hlast_idx, b)
      simp only [Pi.smul_apply, smul_eq_mul] at hb
      have hb' := hb
      change (((stateMatrix topo p)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ) (⟨n - 1, by omega⟩, b) =
        lam * ρ (hlast_idx, b) at hb'
      rw [transpose_stateMatrix_map_mulVec_last hn (algebraMap ℝ ℂ) topo p ρ b] at hb'
      have h0eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      simp only [h0eq, A1, ↓reduceIte, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        transpose_sub, transpose_smul, transpose_one, Matrix.transpose_map, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, ρv, hlast_idx] at hb' ⊢
      linear_combination hb'
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      at hstep
    have hLmul' : (L hlast_idx)⁻¹ * L hlast_idx = 1 :=
      Matrix.nonsing_inv_mul (L hlast_idx)
        ((Matrix.isUnit_iff_isUnit_det (L hlast_idx)).mp (hUnitL hlast_idx))
    rw [hLmul', Matrix.transpose_one, Matrix.one_mulVec] at hstep
    exact hstep.symm
  have hcol0_down : ∀ d : ℕ, ∀ hd : d + 1 < n,
      ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
        M 1 0 = 0 ∧ M 1 1 = 0 ∧ ρv ⟨n - 1 - d, by omega⟩ = (Mᵀ) *ᵥ ρv 0 := by
    intro d
    induction d with
    | zero =>
      intro hd
      refine ⟨A1 0 * L hlast_idx, ?_, ?_, ?_⟩
      · have hA10 : A1 0 = (cavWrapBlock topo).map (algebraMap ℝ ℂ) := by simp [A1]
        rw [hA10]
        cases topo <;> simp [Matrix.mul_apply]
      · have hA10 : A1 0 = (cavWrapBlock topo).map (algebraMap ℝ ℂ) := by simp [A1]
        rw [hA10]
        cases topo <;> simp [Matrix.mul_apply]
      · exact hrec_last
    | succ d ih =>
      intro hd
      obtain ⟨Mnext, hM10, hM11, hρnext⟩ := ih (by omega)
      let k : ℕ := n - 1 - (d + 1)
      have hk : k < n := by dsimp [k]; omega
      have hkn : k + 1 < n := by dsimp [k]; omega
      let stepMat := A1 ⟨k + 1, hkn⟩ * L ⟨k, hk⟩
      have hrow1 : (Mnext * stepMat) 1 0 = 0 ∧ (Mnext * stepMat) 1 1 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hM10, hM11]
      refine ⟨Mnext * stepMat, hrow1.1, hrow1.2, ?_⟩
      have hsucc : (⟨k + 1, hkn⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hkval : (⟨k, hk⟩ : Fin n).val = k := rfl
      have hk_lt : (⟨k, hk⟩ : Fin n).val + 1 < n := by rw [hkval]; exact hkn
      have hidx : (⟨k + 1, hkn⟩ : Fin n) = ⟨(⟨k, hk⟩ : Fin n).val + 1, hk_lt⟩ := rfl
      have hrec' := hrec ⟨k, hk⟩ hk_lt
      rw [← hidx, hsucc, hρnext] at hrec'
      rw [← hsucc, show A1 ⟨k + 1, hkn⟩ * L ⟨k, hk⟩ = stepMat from rfl] at hrec'
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul] at hrec'
      exact hrec'
  have hcol0 : ∀ k : ℕ, ∀ hk : k < n, 0 < k →
      ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
        M 1 0 = 0 ∧ M 1 1 = 0 ∧ ρv ⟨k, hk⟩ = (Mᵀ) *ᵥ ρv 0 := by
    intro k hk hk0
    have hd_lt : (n - 1 - k) + 1 < n := by omega
    obtain ⟨M, h10, h11, hρ⟩ := hcol0_down (n - 1 - k) hd_lt
    have heq_val : n - 1 - (n - 1 - k) = k := by omega
    have heq : (⟨n - 1 - (n - 1 - k), by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext heq_val
    exact ⟨M, h10, h11, heq ▸ hρ⟩
  obtain ⟨M1, hM10, hM11, hρ1⟩ := hcol0 1 (by omega) (by omega)
  have h0val : (0 : Fin n).val = 0 := Fin.val_zero n
  have h1_lt : (0 : Fin n).val + 1 < n := by rw [h0val]; omega
  have h1eq : (⟨1, by omega⟩ : Fin n) = ⟨(0 : Fin n).val + 1, h1_lt⟩ :=
    Fin.ext (by simp)
  have hρ0_eq : ρv 0 = ((M1 * (A1 ⟨1, by omega⟩ * L0))ᵀ) *ᵥ ρv 0 := by
    have hL0 : L 0 = L0 := by simp [L]
    have h0 := hrec 0 h1_lt
    rw [hL0, ← h1eq, hρ1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul] at h0
    exact h0
  have hA1_1 : A1 ⟨1, by omega⟩ = (hdvSubBlock (p.beta3 ⟨1, by omega⟩)).map (algebraMap ℝ ℂ) := by
    have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp [A1, h1_ne]
  have hAL00 : (A1 ⟨1, by omega⟩ * L0) 0 0 = 0 := by
    rw [hA1_1]
    dsimp only [L0]
    rw [inv_cavDiagBlock_sub hlam]
    simp [Matrix.mul_apply]
  have hAL10 : (A1 ⟨1, by omega⟩ * L0) 1 0 = 0 := by
    rw [hA1_1]
    dsimp only [L0]
    rw [inv_cavDiagBlock_sub hlam]
    simp [Matrix.mul_apply]
  have hprod_00 : (M1 * (A1 ⟨1, by omega⟩ * L0)) 0 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hAL00, hAL10, mul_zero, mul_zero, add_zero]
  have hprod_10 : (M1 * (A1 ⟨1, by omega⟩ * L0)) 1 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM10, hM11, zero_mul, zero_mul, add_zero]
  have hprod_11 : (M1 * (A1 ⟨1, by omega⟩ * L0)) 1 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM10, hM11, zero_mul, zero_mul, add_zero]
  have hρ0_0 : ρv 0 0 = 0 := by
    have h := congrFun hρ0_eq 0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] at h
    rw [hprod_00, hprod_10, zero_mul, zero_mul, add_zero] at h
    exact h
  have hρ0_1 : ρv 0 1 = 0 := by
    have h := congrFun hρ0_eq 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] at h
    rw [hρ0_0, hprod_11, mul_zero, zero_mul, add_zero] at h
    exact h
  have hρ0_zero : ρv 0 = 0 := by ext a; fin_cases a <;> assumption
  ext ⟨i, a⟩
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    rw [this]
    exact congrFun hρ0_zero a
  · obtain ⟨Mi, _, _, hρi⟩ := hcol0 i.val i.isLt (by omega)
    have hi' : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
    rw [hi'] at hρi
    rw [show ρ (i, a) = ρv i a from rfl, hρi, hρ0_zero, Matrix.mulVec_zero, Pi.zero_apply]
    rfl

/-- **Spectral exclusion on the closed right half-plane minus `{0}` (`Theorem 1`)**:
For both ring-road and open-road topologies with `n ≥ 2` vehicles, the state matrix `A` has no
complex eigenvalue `λ` with `0 ≤ λ.re` and `λ ≠ 0`. -/
theorem no_eigenvalue_closedRHP_ne_zero {n : ℕ} (hn : 2 ≤ n) (topo : RoadTopology)
    (p : MixedTrafficParams n) {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) :
    IsControllableEigenvalue (stateMatrix topo p) (inputMatrix topo n) lam :=
  fun ρ hne hA _ ↦ hne (ring_action_closedRHP_ne_zero hn topo p hre hlam ρ hA)

/-- **Theorem 1 (`\label{T}`, ring-road PBH controllability)**: On a ring-road (`n ≥ 2`), every
eigenvalue `λ` in the open right half-plane `0 < λ.re` (and more generally every `λ ≠ 0` with
`0 ≤ λ.re`) is controllable. -/
theorem theorem1_ringRoad_openRHP_controllable {n : ℕ} (hn : 2 ≤ n) (p : MixedTrafficParams n)
    {lam : ℂ} (hre : 0 < lam.re) :
    IsControllableEigenvalue (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) lam :=
  no_eigenvalue_closedRHP_ne_zero hn .ringRoad p hre.le (fun h ↦ by simp [h] at hre)

/-- **Theorem 1 (`\label{T}`, open-road PBH controllability)**: On an open-road (`n ≥ 2`), every
mode `λ` in the closed right half-plane `0 ≤ λ.re` (including `λ = 0`) is controllable. -/
theorem theorem1_openRoad_closedRHP_controllable {n : ℕ} (hn : 2 ≤ n) (p : MixedTrafficParams n)
    {lam : ℂ} (hre : 0 ≤ lam.re) :
    IsControllableEigenvalue (stateMatrix .openRoad p) (inputMatrix .openRoad n) lam := by
  by_cases hlam : lam = 0
  · subst hlam
    exact property3_openRoad_zero_controllable hn p
  · exact no_eigenvalue_closedRHP_ne_zero hn .openRoad p hre hlam

/-- Explicit stabilizing state-feedback gain `K` for an open-road mixed-traffic system:
`u₁ = -s̄₁`, `u₂ = -v̄₁` on the CAV, leaving all HDVs uncontrolled. -/
def openRoadFeedbackGain (n : ℕ) : Matrix (Fin (ctrlInputDim .openRoad)) (Fin n × Fin 2) ℝ :=
  Matrix.of fun c jb ↦ if jb.1.val = 0 ∧ c.val = jb.2.val then -1 else 0

/-- **Theorem 1 (`\label{T}`, strong Hurwitz stabilizability on an open-road)**:
For an open-road mixed-traffic system with `n ≥ 2` vehicles, `(stateMatrix .openRoad p,
inputMatrix .openRoad n)` is continuously stabilizable (`Matrix.IsContinuousStabilizable`),
explicitly witnessed by `openRoadFeedbackGain n`. -/
theorem theorem1_openRoad_continuousStabilizable {n : ℕ} (hn : 2 ≤ n) (p : MixedTrafficParams n) :
    Matrix.IsContinuousStabilizable (stateMatrix .openRoad p) (inputMatrix .openRoad n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨openRoadFeedbackGain n, ?_⟩
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro lam v hv hAv
  by_contra hre
  push Not at hre
  let Acl := stateMatrix .openRoad p + inputMatrix .openRoad n * openRoadFeedbackGain n
  have hBK_entry (i j : Fin n) (a b : Fin 2) :
      (inputMatrix .openRoad n * openRoadFeedbackGain n) (i, a) (j, b) =
        if i.val = 0 ∧ j.val = 0 ∧ a = b then -1 else 0 := by
    rw [Matrix.mul_apply]
    change (∑ x : Fin 2, inputMatrix .openRoad n (i, a) x *
      openRoadFeedbackGain n x (j, b)) = _
    rw [Fin.sum_univ_two]
    have hK (x : Fin 2) : openRoadFeedbackGain n x (j, b) =
        if j.val = 0 ∧ x.val = b.val then -1 else 0 := rfl
    have hB (x : Fin 2) : inputMatrix .openRoad n (i, a) x =
        if i.val = 0 ∧ a.val = x.val then 1 else 0 := by
      change (if i.val = 0 then (if a.val = x.val then (1 : ℝ) else 0) else 0) = _
      by_cases hi : i.val = 0 <;> simp [hi]
    rw [hB 0, hB 1, hK 0, hK 1]
    fin_cases a <;> fin_cases b <;> by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
      simp [hi, hj]
  have hv0 : ∀ a : Fin 2, v (0, a) = 0 := by
    have h0 := congrFun hAv (0, 0)
    have h1 := congrFun hAv (0, 1)
    have hrow (a : Fin 2) : ((Acl.map (algebraMap ℝ ℂ)) *ᵥ v) (0, a) =
        if a = 0 then -v (0, 0) - v (0, 1) else -v (0, 1) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Acl,
        Matrix.add_apply, Fintype.sum_prod_type]
      have hterm (j : Fin n) :
          (∑ b : Fin 2, ((stateMatrix .openRoad p (0, a) (j, b) +
            (inputMatrix .openRoad n * openRoadFeedbackGain n) (0, a) (j, b) : ℝ) : ℂ) *
              v (j, b)) =
          if j = 0 then (if a = 0 then -v (0, 0) - v (0, 1) else -v (0, 1)) else 0 := by
        by_cases hj : j = 0
        · subst hj
          rw [Fin.sum_univ_two, hBK_entry, hBK_entry]
          fin_cases a
          · simp; ring
          · simp
        · have hjv : j.val ≠ 0 := Fin.val_ne_of_ne hj
          rw [Fin.sum_univ_two, hBK_entry, hBK_entry]
          fin_cases a <;> simp [hj, hjv]
      have hsum : (∑ j : Fin n, ∑ b : Fin 2,
            ((stateMatrix .openRoad p (0, a) (j, b) +
              (inputMatrix .openRoad n * openRoadFeedbackGain n) (0, a) (j, b) : ℝ) : ℂ) *
              v (j, b)) =
          ∑ j : Fin n, if j = 0 then (if a = 0 then -v (0, 0) - v (0, 1) else -v (0, 1)) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      simpa using hsum
    have hlam1 : lam + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hv01 : v (0, 1) = 0 := by
      have hrow1 := hrow 1
      simp only [Fin.reduceEq, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hrow1 h1
      rw [hrow1] at h1
      exact (mul_eq_zero.mp (by linear_combination -h1 : (lam + 1) * v (0, 1) = 0)).resolve_left
        hlam1
    have hv00 : v (0, 0) = 0 := by
      have hrow0 := hrow 0
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul] at hrow0 h0
      rw [hrow0, hv01, sub_zero] at h0
      exact (mul_eq_zero.mp (by linear_combination -h0 : (lam + 1) * v (0, 0) = 0)).resolve_left
        hlam1
    intro a; fin_cases a <;> assumption
  have hvk : ∀ k : ℕ, ∀ hk : k < n, ∀ a : Fin 2, v (⟨k, hk⟩, a) = 0 := by
    intro k
    induction k with
    | zero => intro hk a; exact hv0 a
    | succ k ih =>
      intro hk a
      let ik : Fin n := ⟨k + 1, hk⟩
      have hik_pos : 0 < ik.val := by simp [ik]
      let vk : Fin 2 → ℂ := fun b ↦ v (ik, b)
      have hstep : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (hdvDiagBlock (p.beta1 ik) (p.beta2 ik)).map (algebraMap ℝ ℂ)) *ᵥ vk = 0 := by
        ext b
        have hb := congrFun hAv (ik, b)
        have hrow : ((Acl.map (algebraMap ℝ ℂ)) *ᵥ v) (ik, b) =
            (((stateMatrix .openRoad p).map (algebraMap ℝ ℂ)) *ᵥ v) (ik, b) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Acl,
            Matrix.add_apply]
          refine Finset.sum_congr rfl fun ⟨j, c⟩ _ ↦ ?_
          rw [hBK_entry]
          simp [ik]
        rw [hrow, stateMatrix_map_mulVec_pos (algebraMap ℝ ℂ) .openRoad p v hik_pos b] at hb
        have hprev : (fun c ↦ v (⟨ik.val - 1, by omega⟩, c)) = 0 := by
          ext c
          have heq : (⟨ik.val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by simp [ik])
          rw [heq]; exact ih (by omega) c
        rw [hprev, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at hb
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vk]
        simp only [Pi.smul_apply, smul_eq_mul] at hb
        linear_combination -hb
      have hUnit := hdvDiagBlock_sub_isUnit (p.beta1_pos ik (by simp [ik]))
        (p.beta2_pos ik (by simp [ik])) hre
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp
        hUnit).ne_zero hstep) a
  exact hv (funext fun ⟨i, a⟩ ↦ hvk i.val i.isLt a)

/-- On a ring-road (`n ≥ 2`), the uncontrollable zero mode prevents any state-feedback matrix `K`
from making `A + B * K` Hurwitz stable. -/
theorem ringRoad_not_continuousStabilizable {n : ℕ} (hn : 2 ≤ n) (p : MixedTrafficParams n) :
    ¬ Matrix.IsContinuousStabilizable (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) := by
  rintro ⟨K, hK⟩
  have hKt := hK.transpose
  let ρℂ : Fin n × Fin 2 → ℂ := fun ia ↦ algebraMap ℝ ℂ (ringRoadUnctrlVec n ia)
  have hn1 : 1 ≤ n := by omega
  have hne : ρℂ ≠ 0 := fun h ↦ ringRoadUnctrlVec_ne_zero hn1
    (funext fun ia ↦ (algebraMap ℝ ℂ).injective (by simpa [ρℂ] using congrFun h ia))
  have hnull := (property2_ringRoad_uncontrollable_zero_subspace hn p).1 (ringRoadUnctrlVec n) |>.2
    ⟨1, by rw [one_smul]⟩
  have heig : (((stateMatrix .ringRoad p + inputMatrix .ringRoad n * K)ᵀ).map
      (algebraMap ℝ ℂ)) *ᵥ ρℂ = (0 : ℂ) • ρℂ := by
    rw [transpose_add, transpose_mul]
    ext ia
    have hA0 := congrFun hnull.1 ia
    have hB0 : (Kᵀ *ᵥ ((inputMatrix .ringRoad n)ᵀ *ᵥ ringRoadUnctrlVec n)) ia = 0 := by
      rw [hnull.2, Matrix.mulVec_zero, Pi.zero_apply]
    have hreal : ((stateMatrix .ringRoad p)ᵀ *ᵥ ringRoadUnctrlVec n +
        (Kᵀ * (inputMatrix .ringRoad n)ᵀ) *ᵥ ringRoadUnctrlVec n) ia = 0 := by
      rw [Pi.add_apply, ← Matrix.mulVec_mulVec, hA0, hB0]
      simp
    have hmap : (((((stateMatrix .ringRoad p)ᵀ + Kᵀ * (inputMatrix .ringRoad n)ᵀ).map
        (algebraMap ℝ ℂ)) *ᵥ ρℂ) ia) =
        (algebraMap ℝ ℂ) (((stateMatrix .ringRoad p)ᵀ *ᵥ ringRoadUnctrlVec n +
          (Kᵀ * (inputMatrix .ringRoad n)ᵀ) *ᵥ ringRoadUnctrlVec n) ia) := by
      simp only [ρℂ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Pi.add_apply,
        map_sum, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    simpa [zero_smul] using hmap.trans (by rw [hreal, map_zero])
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hKt 0 ρℂ hne heig
  simp at hre

/-- **Remark 1 (Unnecessity of Wang et al.'s algebraic condition)**:
Even when `β_{k1}^2 - β_{i2} β_{k1} β_{k3} + β_{i1} β_{k3}^2 = 0` (which holds identically for
`unitMixedTrafficParams n`, where `1^2 - 2·1·1 + 1·1^2 = 0`), both the open-road and ring-road
stabilizability conclusions of Theorem 1 hold. -/
theorem remark1_wang_condition_unnecessary :
    let p := unitMixedTrafficParams 2
    (p.beta1 1 ^ 2 - p.beta2 1 * p.beta1 1 * p.beta3 1 + p.beta1 1 * p.beta3 1 ^ 2 = 0) ∧
      Matrix.IsContinuousStabilizable (stateMatrix .openRoad p) (inputMatrix .openRoad 2) ∧
      (∀ lam : ℂ, 0 < lam.re →
        IsControllableEigenvalue (stateMatrix .ringRoad p) (inputMatrix .ringRoad 2) lam) := by
  intro p
  refine ⟨?_, theorem1_openRoad_continuousStabilizable (by omega) p,
    fun lam hre ↦ theorem1_ringRoad_openRHP_controllable (by omega) p hre⟩
  simp [p]
  norm_num

end Papers.arxiv_2107_13216
