module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Antoniadis, Ruben Hoeksma, Sándor
   Kisfaludi-Bak, Kevin Schewior, "Online Search for a Hyperplane in High-Dimensional Euclidean
   Space", arXiv:2109.04340, https://arxiv.org/abs/2109.04340. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2109_04340.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Auxiliary Visibility Lemma (Section 2, Lemma 3)

This module formalizes Section 2 (`lem:aux`) of Antoniadis, Hoeksma, Kisfaludi-Bak, and Schewior,
*"Online Search for a Hyperplane in High-Dimensional Euclidean Space"* (`arXiv:2109.04340`).

## Main results

- `Papers.arxiv_2109_04340.lem_aux_mp`: unconditionally for any `V ⊆ ℝ^d`,
  `S^{d-1} ⊆ convexHull ℝ V` implies `InspectsSphere V`.
- `Papers.arxiv_2109_04340.lem_aux_mpr_closure`: unconditionally for any `V ⊆ ℝ^d`,
  `InspectsSphere V` implies `S^{d-1} ⊆ closure (convexHull ℝ V)`.
- `Papers.arxiv_2109_04340.lem_aux`: sharp equivalence (Lemma 3, `lem:aux`) whenever
  `convexHull ℝ V` is closed: `S^{d-1} ⊆ convexHull ℝ V ↔ InspectsSphere V`.
- `Papers.arxiv_2109_04340.lem_aux_of_isCompact`, `lem_aux_of_finite`: corollaries for compact
  and finite point sets (such as vertices of a simplex or cross-polytope).
- `Papers.arxiv_2109_04340.lem_aux_counterexample`: for every `d ≥ 2`, an explicit bounded set
  `V ⊆ ℝ^d` that inspects `S^{d-1}` while `S^{d-1} ⊈ convexHull ℝ V`, showing the closedness
  hypothesis in the converse direction is necessary.
-/

public section

namespace Papers.arxiv_2109_04340

open Set
open scoped RealInnerProductSpace

/-- Unconditional forward direction of Lemma 3 (`lem:aux`): if `S^{d-1} ⊆ convexHull ℝ V`,
then `V` sees every point on `S^{d-1}`. -/
theorem lem_aux_mp {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ convexHull ℝ V) :
    InspectsSphere V := by
  rw [inspectsSphere_iff]
  intro p hp
  rw [setSees_iff_exists_one_le_inner hp]
  by_contra hnone
  push Not at hnone
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ⟪x, p⟫ < 1} := by
    intro x hx y hy a b ha hb hab
    rw [mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    · have h1 : a * ⟪x, p⟫ < a * 1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * ⟪y, p⟫ ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have hsub : convexHull ℝ V ⊆ {x : EuclideanSpace ℝ (Fin d) | ⟪x, p⟫ < 1} :=
    convexHull_min (fun v hv ↦ hnone v hv) hconv
  have hp_lt : ⟪p, p⟫ < 1 := hsub (h hp)
  have hnorm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  rw [real_inner_self_eq_norm_sq, hnorm, one_pow] at hp_lt
  exact lt_irrefl 1 hp_lt

/-- Unconditional closure converse of Lemma 3 (`lem:aux`): if `V` sees every point on `S^{d-1}`,
then `S^{d-1} ⊆ closure (convexHull ℝ V)`. -/
theorem lem_aux_mpr_closure {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (h : InspectsSphere V) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ closure (convexHull ℝ V) := by
  intro pStar hpStar
  by_contra hnotmem
  have hconv : Convex ℝ (closure (convexHull ℝ V)) := (convex_convexHull ℝ V).closure
  obtain ⟨f, u, hlt_u, hu_lt⟩ :=
    geometric_hahn_banach_closed_point hconv isClosed_closure hnotmem
  let w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hf_eq : ∀ x : EuclideanSpace ℝ (Fin d), f x = ⟪w, x⟫ := fun x ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := f) (x := x)).symm
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨v, hv, -⟩ := setSees_iff.mp (h.setSees hpStar)
    have hv_cl : v ∈ closure (convexHull ℝ V) := subset_closure (subset_convexHull ℝ V hv)
    have h1 : f v < u := hlt_u v hv_cl
    rw [hf_eq v, hw0, inner_zero_left] at h1
    rw [hf_eq pStar, hw0, inner_zero_left] at hu_lt
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let n : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have hn_sph : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [hn_norm]
  obtain ⟨v, hv, hsee⟩ := setSees_iff.mp (h.setSees hn_sph)
  rw [pointSees_iff_one_le_inner hn_sph] at hsee
  have hv_cl : v ∈ closure (convexHull ℝ V) := subset_closure (subset_convexHull ℝ V hv)
  have hfv : f v < u := hlt_u v hv_cl
  have hwv : ‖w‖ ≤ f v := by
    rw [hf_eq v]
    have hmul : ‖w‖ * 1 ≤ ‖w‖ * ⟪v, n⟫ := mul_le_mul_of_nonneg_left hsee hw_pos.le
    rw [mul_one, real_inner_comm n v, inner_smul_left, RCLike.conj_to_real] at hmul
    have hcancel : ‖w‖ * (‖w‖⁻¹ * ⟪w, v⟫) = ⟪w, v⟫ := by
      rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
    linarith
  have hfpStar : f pStar ≤ ‖w‖ := by
    rw [hf_eq pStar]
    have hpStar_norm : ‖pStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hpStar
    calc
      ⟪w, pStar⟫ ≤ |⟪w, pStar⟫| := le_abs_self _
      _ ≤ ‖w‖ * ‖pStar‖ := abs_real_inner_le_norm w pStar
      _ = ‖w‖ := by rw [hpStar_norm, mul_one]
  linarith

/-- Lemma 3 (`lem:aux`) of `arXiv:2109.04340` (with the sharp closedness hypothesis on
`convexHull ℝ V`): when `P = convexHull ℝ V` is closed, `S^{d-1} ⊆ P` if and only if `V` sees
every point on `S^{d-1}`. -/
theorem lem_aux {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed (convexHull ℝ V)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ convexHull ℝ V ↔ InspectsSphere V :=
  ⟨lem_aux_mp, fun h ↦ hclosed.closure_eq ▸ lem_aux_mpr_closure h⟩

/-- Lemma 3 (`lem:aux`) for compact point sets `V ⊆ ℝ^d` (using Carathéodory's theorem
`IsCompact.convexHull`). -/
theorem lem_aux_of_isCompact {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsCompact V) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ convexHull ℝ V ↔ InspectsSphere V :=
  lem_aux (hV.convexHull (𝕜 := ℝ)).isClosed

/-- Lemma 3 (`lem:aux`) for finite point sets `V ⊆ ℝ^d` (e.g., polytope vertex sets). -/
theorem lem_aux_of_finite {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))} (hV : V.Finite) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ convexHull ℝ V ↔ InspectsSphere V :=
  lem_aux (hV.isCompact_convexHull (𝕜 := ℝ)).isClosed

/-- Sharpness counterexample to the unclosed converse of Lemma 3 (`lem:aux`): for every `d ≥ 2`,
there exists a bounded set `V ⊆ ℝ^d` that inspects `S^{d-1}` while `S^{d-1} ⊈ convexHull ℝ V`. -/
theorem lem_aux_counterexample {d : ℕ} (hd : 2 ≤ d) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded V ∧ InspectsSphere V ∧
      ¬ (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ convexHull ℝ V) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i1 1
  let V : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 \ {e0}) ∪ {e0 + e1}
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he0_sph : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [he0_norm]
  refine ⟨V, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2)).subset ?_
    rintro x (⟨hx_sph, -⟩ | rfl)
    · rw [Metric.mem_sphere, dist_zero_right] at hx_sph
      rw [Metric.mem_closedBall, dist_zero_right, hx_sph]
      norm_num
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖e0 + e1‖ ≤ ‖e0‖ + ‖e1‖ := norm_add_le e0 e1
        _ = 2 := by rw [he0_norm, he1_norm]; norm_num
  · rw [inspectsSphere_iff]
    intro p hp
    by_cases hpe : p = e0
    · subst hpe
      rw [setSees_iff]
      refine ⟨e0 + e1, Or.inr rfl, ?_⟩
      rw [pointSees_iff_one_le_inner he0_sph, inner_add_left, real_inner_self_eq_norm_sq,
        he0_norm, one_pow]
      have horth : ⟪e1, e0⟫ = 0 := by
        simp [e0, e1, EuclideanSpace.inner_single_left, hi01]
      linarith
    · exact setSees_iff.mpr ⟨p, Or.inl ⟨hp, hpe⟩, pointSees_self hp⟩
  · intro hsub
    let S : Set (EuclideanSpace ℝ (Fin d)) := {x | x i0 < 1 ∨ x = e0 + e1}
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      rw [mem_ofPred_eq] at hx hy ⊢
      have hcoord : ∀ z : EuclideanSpace ℝ (Fin d), z = e0 + e1 → z i0 = 1 := by
        rintro _ rfl
        simp [e0, e1, hi01.symm]
      rcases hx with hx_lt | rfl <;> rcases hy with hy_lt | rfl
      · left
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hy_lt
        · have h1 : a * x i0 < a * 1 := mul_lt_mul_of_pos_left hx_lt ha_pos
          have h2 : b * y i0 ≤ b * 1 := mul_le_mul_of_nonneg_left hy_lt.le hb
          linarith
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · right
          have hb1 : b = 1 := by linarith
          simp [hb1]
        · left
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoord _ rfl]
          have h1 : a * x i0 < a * 1 := mul_lt_mul_of_pos_left hx_lt ha_pos
          linarith
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · right
          have ha1 : a = 1 := by linarith
          simp [ha1]
        · left
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoord _ rfl]
          have h2 : b * y i0 < b * 1 := mul_lt_mul_of_pos_left hy_lt hb_pos
          linarith
      · right
        rw [← add_smul, hab, one_smul]
    have hVS : V ⊆ S := by
      rintro x (⟨hx_sph, hx_ne⟩ | rfl)
      · left
        rw [Metric.mem_sphere, dist_zero_right] at hx_sph
        have hsq : ∑ i : Fin d, (x i) ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq x
          rw [hx_sph, one_pow] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have hxi0_sq : (x i0) ^ 2 ≤ 1 := by
          calc
            (x i0) ^ 2 ≤ ∑ i : Fin d, (x i) ^ 2 :=
              Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i0)
            _ = 1 := hsq
        have hxi0_le : x i0 ≤ 1 := by nlinarith
        rcases lt_or_eq_of_le hxi0_le with hlt | heq
        · exact hlt
        · exfalso
          apply hx_ne
          have hrest : ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 = 0 := by
            have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ (x i) ^ 2)
              (Finset.mem_univ i0)
            rw [heq, one_pow] at hsplit
            linarith
          ext i
          by_cases hi : i = i0
          · subst hi
            simp [heq, e0]
          · have hmem : i ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
            have hsq0 : (x i) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp hrest i hmem
            have hxi0 : x i = 0 := sq_eq_zero_iff.mp hsq0
            simp [hxi0, e0, hi]
      · right; rfl
    have he0_mem : e0 ∈ S := convexHull_min hVS hS_conv (hsub he0_sph)
    rw [mem_ofPred_eq] at he0_mem
    rcases he0_mem with hlt | heq
    · simp [e0] at hlt
    · have h1 := congrFun (congrArg WithLp.ofLp heq) i1
      simp [e0, e1, hi01.symm] at h1

end Papers.arxiv_2109_04340

end
