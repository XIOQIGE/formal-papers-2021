module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Van Vu, Minh Hoang Trinh,
   "Decentralized sliding-mode control laws for the bearing-based formation tracking problem",
   arXiv:2110.05153 (v1), https://arxiv.org/abs/2110.05153. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05153.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Five-Agent Planar Simulation Formation (`arXiv:2110.05153v1`, Section 4)

Formalizes the five-agent planar formation (`d = 2`, `l = 2` leaders, `f = 3` followers) from
Section 4 (`Fig/network.png` and Eq. (24)) as a joint non-vacuity witness for the graph
connectivity, bearing Laplacian positive definiteness, standing assumptions (Assumptions 1–2),
and controller gain conditions (`k₂ > δ₂ + k₁ δ₁` and `k₅ > δ₂ + k₄ δ₁`).

Note on `Fig/network.png` and Eq. (24): the six sensing edges `(3, 1)`, `(3, 2)`, `(4, 2)` and
`{3, 4}`, `{4, 5}`, `{3, 5}` yield `L_{ff} > 0` and `ℬ_{ff} > 0`, but leave a relative horizontal
translation of `{2, 3, 4, 5}` against leader `1` unconstrained unless either the seventh
leader-leader bearing constraint `g_{12}^* = [0, 1]ᵀ` (shown as the dotted leader-leader edge in
`Fig/network.png`) or an additional follower-leader edge such as `(4, 1)` is included. Both the
exact counterexample on the six-edge graph and the sharp repairs are proved below.
-/

@[expose] public section

open Filter Matrix Topology

namespace Papers.arxiv_2110_05153

private theorem fin2Rec {α : Fin 2 → Prop} (h0 : α 0) (h1 : α 1) : ∀ a : Fin 2, α a := by
  intro a; fin_cases a <;> first | exact h0 | exact h1

private theorem fin3Rec {α : Fin 3 → Prop} (h0 : α 0) (h1 : α 1) (h2 : α 2) :
    ∀ i : Fin 3, α i := by
  intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2

/-! ### 1. Five-Agent Interaction Digraph and Laplacian (`Fig/network.png`) -/

section SimNetwork

/-- Directed sensing/communication adjacency for the five-agent network in Section 4
(`Fig/network.png`): leaders `0, 1 : Fin 2` (agents `1, 2`) have no outgoing edges; followers
`0, 1, 2 : Fin 3` (agents `3, 4, 5`) communicate bidirectionally along `{0, 1}`, `{1, 2}`,
`{0, 2}` and sense leaders along `(0, 0)`, `(0, 1)`, `(1, 1)`. -/
def simAdj : (Fin 2 ⊕ Fin 3) → (Fin 2 ⊕ Fin 3) → Prop
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inr 0, Sum.inl 0 => True
  | Sum.inr 0, Sum.inl 1 => True
  | Sum.inr 1, Sum.inl 1 => True
  | _, _ => False

instance instDecidableRelSimAdj : DecidableRel simAdj := fun u v ↦ by
  rcases u with _ | i <;> rcases v with k | j
  · exact isFalse (by simp [simAdj])
  · exact isFalse (by simp [simAdj])
  · match i, k with
    | 0, 0 => exact isTrue trivial
    | 0, 1 => exact isTrue trivial
    | 1, 0 => exact isFalse (by simp [simAdj])
    | 1, 1 => exact isTrue trivial
    | 2, 0 => exact isFalse (by simp [simAdj])
    | 2, 1 => exact isFalse (by simp [simAdj])
  · simp only [simAdj]; infer_instance

/-- Five-agent leader-follower interaction graph from Section 4 (`Fig/network.png`). -/
def simGraph : LeaderFollowerGraph 2 3 where
  adj := simAdj
  loopless := by
    intro u
    cases u <;> simp [simAdj]
  leader_no_out := by
    intro i j
    cases j <;> simp [simAdj]
  follower_symm := by
    intro i j
    simp [simAdj, ne_comm]

/-- Every follower in `simGraph` has a directed sensing path to at least one leader. -/
theorem simGraph_everyFollowerReachesLeader : simGraph.EveryFollowerReachesLeader := by
  intro i
  refine fin3Rec (α := fun i ↦ ∃ k : Fin 2,
    Relation.ReflTransGen simGraph.adj (Sum.inr i) (Sum.inl k)) ?_ ?_ ?_ i
  · exact ⟨0, Relation.ReflTransGen.single trivial⟩
  · exact ⟨1, Relation.ReflTransGen.single trivial⟩
  · exact ⟨0, Relation.ReflTransGen.head (by decide : simGraph.adj (Sum.inr 2) (Sum.inr 0))
      (Relation.ReflTransGen.single trivial)⟩

/-- The follower-follower Laplacian block `L_{ff} ∈ ℝ^{3 × 3}` of `simGraph` is symmetric and
positive definite. -/
theorem simGraph_followerLaplacian_posDef : simGraph.followerLaplacian.PosDef :=
  simGraph.followerLaplacian_posDef simGraph_everyFollowerReachesLeader

end SimNetwork

/-! ### 2. Desired Bearings, Leader Kinematics, and Desired Realization (Eq. 24) -/

section SimTrajectory

/-- Desired bearing vectors `g_{ij}^*` from Eq. (24) in Section 4:
`g_{31}^* = g_{42}^* = [1, 0]ᵀ`, `g_{32}^* = g_{54}^* = (1/√2)[1, 1]ᵀ`,
`g_{34}^* = [0, 1]ᵀ`, `g_{35}^* = (1/√2)[-1, 1]ᵀ`, and `g_{ij}^* = -g_{ji}^*` on reverse edges. -/
noncomputable def simDesiredBearing :
    (Fin 2 ⊕ Fin 3) → (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ
  | Sum.inr 0, Sum.inl 0 => ![1, 0]
  | Sum.inr 1, Sum.inl 1 => ![1, 0]
  | Sum.inr 0, Sum.inl 1 => (Real.sqrt 2)⁻¹ • ![1, 1]
  | Sum.inr 2, Sum.inr 1 => (Real.sqrt 2)⁻¹ • ![1, 1]
  | Sum.inr 1, Sum.inr 2 => -((Real.sqrt 2)⁻¹ • ![1, 1])
  | Sum.inr 0, Sum.inr 1 => ![0, 1]
  | Sum.inr 1, Sum.inr 0 => -![0, 1]
  | Sum.inr 0, Sum.inr 2 => (Real.sqrt 2)⁻¹ • ![-1, 1]
  | Sum.inr 2, Sum.inr 0 => -((Real.sqrt 2)⁻¹ • ![-1, 1])
  | _, _ => 0

/-- Common leader velocity `v_c(t) = [1, sin t]ᵀ` in Eq. (24). -/
noncomputable def simLeaderVel (t : ℝ) : Fin 2 → ℝ :=
  ![1, Real.sin t]

/-- Common leader acceleration `v̇_c(t) = [0, cos t]ᵀ` in Section 4. -/
noncomputable def simLeaderAccel (t : ℝ) : Fin 2 → ℝ :=
  ![0, Real.cos t]

/-- Initial desired positions `p_1^*(0) = [0, 0]ᵀ`, `p_2^*(0) = [0, 2]ᵀ`,
`p_3^*(0) = [-2, 0]ᵀ`, `p_4^*(0) = [-2, 2]ᵀ`, `p_5^*(0) = [-3, 1]ᵀ` realizing Eq. (24). -/
def simInitialPos : (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ
  | Sum.inl 0 => ![0, 0]
  | Sum.inl 1 => ![0, 2]
  | Sum.inr 0 => ![-2, 0]
  | Sum.inr 1 => ![-2, 2]
  | Sum.inr 2 => ![-3, 1]

/-- Moving desired realization `p_i^*(t) = p_i^*(0) + [t, 1 - cos t]ᵀ` tracking `v_c`. -/
noncomputable def simDesiredPos (t : ℝ) (i : Fin 2 ⊕ Fin 3) : Fin 2 → ℝ :=
  simInitialPos i + ![t, 1 - Real.cos t]

private theorem euclidNorm_fin2 (v : Fin 2 → ℝ) :
    euclidNorm v = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  simp [euclidNorm_def, vecDot_def, Fin.sum_univ_two, sq]

theorem simDesiredPos_sub (t : ℝ) (i j : Fin 2 ⊕ Fin 3) :
    simDesiredPos t j - simDesiredPos t i = simInitialPos j - simInitialPos i := by
  ext a
  simp only [simDesiredPos, Pi.sub_apply, Pi.add_apply]
  ring

theorem simDesiredPos_leaders_distinct (t : ℝ) (k₁ k₂ : Fin 2) (hne : k₁ ≠ k₂) :
    simDesiredPos t (Sum.inl k₁) ≠ simDesiredPos t (Sum.inl k₂) := by
  intro h
  have h1 := congrFun h 1
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all [simDesiredPos, simInitialPos]

theorem simDesiredPos_hasDerivAt (t : ℝ) (i : Fin 2 ⊕ Fin 3) :
    HasDerivAt (fun s ↦ simDesiredPos s i) (simLeaderVel t) t := by
  rw [hasDerivAt_pi]
  intro a
  refine fin2Rec (α := fun a ↦ HasDerivAt (fun s ↦ simDesiredPos s i a) (simLeaderVel t a) t)
    ?_ ?_ a
  · have h : (fun s ↦ simDesiredPos s i 0) = fun s ↦ simInitialPos i 0 + s := by
      ext s; simp [simDesiredPos]
    rw [h]
    simpa [simLeaderVel] using (hasDerivAt_id t).const_add (simInitialPos i 0)
  · have h : (fun s ↦ simDesiredPos s i 1) = fun s ↦ simInitialPos i 1 + (1 - Real.cos s) := by
      ext s; simp [simDesiredPos]
    rw [h]
    have hcos : HasDerivAt (fun s ↦ 1 - Real.cos s) (Real.sin t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1
      ring
    simpa [simLeaderVel] using hcos.const_add (simInitialPos i 1)

private theorem simInitialPos_realizes_bearings (i j : Fin 2 ⊕ Fin 3) (hadj : simGraph.adj i j) :
    simInitialPos i ≠ simInitialPos j ∧
      simDesiredBearing i j = bearingVec (simInitialPos i) (simInitialPos j) := by
  have hnorm2_0 : euclidNorm (![2, 0] : Fin 2 → ℝ) = 2 := by
    rw [euclidNorm_fin2]; simp
  have hnorm0_2 : euclidNorm (![0, 2] : Fin 2 → ℝ) = 2 := by
    rw [euclidNorm_fin2]; simp
  have hnorm2_2 : euclidNorm (![2, 2] : Fin 2 → ℝ) = 2 * Real.sqrt 2 := by
    rw [euclidNorm_fin2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h8 : (2 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hnorm_m1_1 : euclidNorm (![-1, 1] : Fin 2 → ℝ) = Real.sqrt 2 := by
    rw [euclidNorm_fin2]; simp; norm_num
  have hnorm_1_1 : euclidNorm (![1, 1] : Fin 2 → ℝ) = Real.sqrt 2 := by
    rw [euclidNorm_fin2]; simp; norm_num
  have h31 : simInitialPos (Sum.inr 0) ≠ simInitialPos (Sum.inl 0) ∧
      simDesiredBearing (Sum.inr 0) (Sum.inl 0) =
        bearingVec (simInitialPos (Sum.inr 0)) (simInitialPos (Sum.inl 0)) := by
    refine ⟨by intro h; have := congrFun h 0; simp [simInitialPos] at this, ?_⟩
    have hdiff : simInitialPos (Sum.inl 0) - simInitialPos (Sum.inr 0) = ![2, 0] := by
      ext a; fin_cases a <;> simp [simInitialPos]
    rw [bearingVec_def, hdiff, hnorm2_0]
    ext a; fin_cases a <;> simp [simDesiredBearing]
  have h32 : simInitialPos (Sum.inr 0) ≠ simInitialPos (Sum.inl 1) ∧
      simDesiredBearing (Sum.inr 0) (Sum.inl 1) =
        bearingVec (simInitialPos (Sum.inr 0)) (simInitialPos (Sum.inl 1)) := by
    refine ⟨by intro h; have := congrFun h 0; simp [simInitialPos] at this, ?_⟩
    have hdiff : simInitialPos (Sum.inl 1) - simInitialPos (Sum.inr 0) = ![2, 2] := by
      ext a; fin_cases a <;> simp [simInitialPos]
    rw [bearingVec_def, hdiff, hnorm2_2]
    ext a; fin_cases a <;> simp [simDesiredBearing]
  have h42 : simInitialPos (Sum.inr 1) ≠ simInitialPos (Sum.inl 1) ∧
      simDesiredBearing (Sum.inr 1) (Sum.inl 1) =
        bearingVec (simInitialPos (Sum.inr 1)) (simInitialPos (Sum.inl 1)) := by
    refine ⟨by intro h; have := congrFun h 0; simp [simInitialPos] at this, ?_⟩
    have hdiff : simInitialPos (Sum.inl 1) - simInitialPos (Sum.inr 1) = ![2, 0] := by
      ext a; fin_cases a <;> simp [simInitialPos]
    rw [bearingVec_def, hdiff, hnorm2_0]
    ext a; fin_cases a <;> simp [simDesiredBearing]
  have hb01 : simDesiredBearing (Sum.inr 0) (Sum.inr 1) =
      bearingVec (simInitialPos (Sum.inr 0)) (simInitialPos (Sum.inr 1)) := by
    have hdiff : simInitialPos (Sum.inr 1) - simInitialPos (Sum.inr 0) = ![0, 2] := by
      ext a; fin_cases a <;> simp [simInitialPos]
    rw [bearingVec_def, hdiff, hnorm0_2]
    ext a; fin_cases a <;> simp [simDesiredBearing]
  have hb02 : simDesiredBearing (Sum.inr 0) (Sum.inr 2) =
      bearingVec (simInitialPos (Sum.inr 0)) (simInitialPos (Sum.inr 2)) := by
    have hdiff : simInitialPos (Sum.inr 2) - simInitialPos (Sum.inr 0) = ![-1, 1] := by
      ext a; fin_cases a
      · simp [simInitialPos]; norm_num
      · simp [simInitialPos]
    rw [bearingVec_def, hdiff, hnorm_m1_1]
    ext a; fin_cases a <;> simp [simDesiredBearing]
  have hb21 : simDesiredBearing (Sum.inr 2) (Sum.inr 1) =
      bearingVec (simInitialPos (Sum.inr 2)) (simInitialPos (Sum.inr 1)) := by
    have hdiff : simInitialPos (Sum.inr 1) - simInitialPos (Sum.inr 2) = ![1, 1] := by
      ext a; fin_cases a
      · simp [simInitialPos]; norm_num
      · simp [simInitialPos]; norm_num
    rw [bearingVec_def, hdiff, hnorm_1_1]
    ext a; fin_cases a <;> simp [simDesiredBearing]
  rcases i with i | i <;> rcases j with j | j
  · exact absurd hadj (simGraph.leader_no_out i (Sum.inl j))
  · exact absurd hadj (simGraph.leader_no_out i (Sum.inr j))
  · let P : Fin 3 → Fin 2 → Prop := fun i j ↦
      simGraph.adj (Sum.inr i) (Sum.inl j) →
      simInitialPos (Sum.inr i) ≠ simInitialPos (Sum.inl j) ∧
      simDesiredBearing (Sum.inr i) (Sum.inl j) =
        bearingVec (simInitialPos (Sum.inr i)) (simInitialPos (Sum.inl j))
    exact fin3Rec (α := fun i ↦ ∀ j, P i j)
      (fin2Rec (α := P 0) (fun _ ↦ h31) (fun _ ↦ h32))
      (fin2Rec (α := P 1) (fun h ↦ by simp [simGraph, simAdj] at h) (fun _ ↦ h42))
      (fin2Rec (α := P 2) (fun h ↦ by simp [simGraph, simAdj] at h)
        (fun h ↦ by simp [simGraph, simAdj] at h)) i j hadj
  · let Q : Fin 3 → Fin 3 → Prop := fun i j ↦
      simGraph.adj (Sum.inr i) (Sum.inr j) →
      simInitialPos (Sum.inr i) ≠ simInitialPos (Sum.inr j) ∧
      simDesiredBearing (Sum.inr i) (Sum.inr j) =
        bearingVec (simInitialPos (Sum.inr i)) (simInitialPos (Sum.inr j))
    exact fin3Rec (α := fun i ↦ ∀ j, Q i j)
      (fin3Rec (α := Q 0)
        (fun h ↦ by simp [simGraph, simAdj] at h)
        (fun _ ↦ ⟨by intro h; have := congrFun h 1; simp [simInitialPos] at this, hb01⟩)
        (fun _ ↦ ⟨by intro h; have := congrFun h 0; simp [simInitialPos] at this, hb02⟩))
      (fin3Rec (α := Q 1)
        (fun _ ↦ ⟨by intro h; have := congrFun h 1; simp [simInitialPos] at this, by
          rw [bearingVec_swap, ← hb01]; ext a; fin_cases a <;> simp [simDesiredBearing]⟩)
        (fun h ↦ by simp [simGraph, simAdj] at h)
        (fun _ ↦ ⟨by intro h; have := congrFun h 0; simp [simInitialPos] at this, by
          rw [bearingVec_swap, ← hb21]; ext a; fin_cases a <;> simp [simDesiredBearing]⟩))
      (fin3Rec (α := Q 2)
        (fun _ ↦ ⟨by intro h; have := congrFun h 0; simp [simInitialPos] at this, by
          rw [bearingVec_swap, ← hb02]; ext a; fin_cases a <;> simp [simDesiredBearing]⟩)
        (fun _ ↦ ⟨by intro h; have := congrFun h 0; simp [simInitialPos] at this, hb21⟩)
        (fun h ↦ by simp [simGraph, simAdj] at h)) i j hadj

/-- The moving desired realization `simDesiredPos` attains all desired bearings in Eq. (24) at
every time `t : ℝ`. -/
theorem simDesiredPos_realizes_bearings (t : ℝ) (i j : Fin 2 ⊕ Fin 3) (hadj : simGraph.adj i j) :
    simDesiredPos t i ≠ simDesiredPos t j ∧
      simDesiredBearing i j = bearingVec (simDesiredPos t i) (simDesiredPos t j) := by
  obtain ⟨hne, hb⟩ := simInitialPos_realizes_bearings i j hadj
  refine ⟨fun h ↦ hne ?_, ?_⟩
  · have hsub := simDesiredPos_sub t i j
    rw [h, sub_self] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  · rw [hb, bearingVec_def, bearingVec_def, simDesiredPos_sub]

end SimTrajectory

/-! ### 3. Bearing Rigidity Analysis, Counterexample, and Sharp Repairs -/

section SimRigidity

private theorem proj_10_eq_zero {v : Fin 2 → ℝ} (h : bearingProj ![1, 0] *ᵥ v = 0) :
    v 1 = 0 := by
  have h1 := congrFun h 1
  rw [bearingProj_mulVec_apply] at h1
  simpa [vecDot_def, Fin.sum_univ_two] using h1

private theorem proj_01_eq_zero {v : Fin 2 → ℝ} (h : bearingProj ![0, 1] *ᵥ v = 0) :
    v 0 = 0 := by
  have h0 := congrFun h 0
  rw [bearingProj_mulVec_apply] at h0
  simpa [vecDot_def, Fin.sum_univ_two] using h0

private theorem proj_diag_eq_zero (s : ℝ) {v : Fin 2 → ℝ}
    (h : bearingProj ((Real.sqrt 2)⁻¹ • ![1, s]) *ᵥ v = 0) :
    v 0 = s * v 1 := by
  have h0 := congrFun h 0
  rw [bearingProj_mulVec_apply] at h0
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, vecDot_def,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv_rev (Real.sqrt 2) (Real.sqrt 2), Real.mul_self_sqrt (by norm_num), one_div]
  have hlin : ((Real.sqrt 2)⁻¹ * 1 * v 0 + (Real.sqrt 2)⁻¹ * s * v 1) *
      ((Real.sqrt 2)⁻¹ * 1) = (1 / 2) * (v 0 + s * v 1) := by
    calc ((Real.sqrt 2)⁻¹ * 1 * v 0 + (Real.sqrt 2)⁻¹ * s * v 1) * ((Real.sqrt 2)⁻¹ * 1)
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (v 0 + s * v 1) := by ring
      _ = (1 / 2) * (v 0 + s * v 1) := by rw [hsq]
  linarith

private theorem proj_11_eq_zero {v : Fin 2 → ℝ}
    (h : bearingProj ((Real.sqrt 2)⁻¹ • ![1, 1]) *ᵥ v = 0) :
    v 0 = v 1 := by
  simpa using proj_diag_eq_zero 1 h

private theorem proj_1m1_eq_zero {v : Fin 2 → ℝ}
    (h : bearingProj ((Real.sqrt 2)⁻¹ • ![1, -1]) *ᵥ v = 0) :
    v 0 = -v 1 := by
  simpa using proj_diag_eq_zero (-1) h

private theorem proj_m11_eq_zero {v : Fin 2 → ℝ}
    (h : bearingProj ((Real.sqrt 2)⁻¹ • ![-1, 1]) *ᵥ v = 0) :
    v 0 = -v 1 := by
  have hneg : ((Real.sqrt 2)⁻¹ • ![-1, 1] : Fin 2 → ℝ) = -((Real.sqrt 2)⁻¹ • ![1, -1]) := by
    ext a; fin_cases a <;> simp
  rw [hneg, bearingProj_neg] at h
  exact proj_1m1_eq_zero h

private theorem simGraph_motion_equations (t : ℝ) {δp : (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ}
    (hm : IsInfinitesimalBearingMotion simGraph (simDesiredPos t) δp) :
    (δp (Sum.inr 0) 1 - δp (Sum.inl 0) 1 = 0) ∧
      (δp (Sum.inr 0) 0 - δp (Sum.inr 1) 0 = 0) ∧
      (δp (Sum.inr 1) 1 - δp (Sum.inl 1) 1 = 0) ∧
      (δp (Sum.inr 0) 0 - δp (Sum.inl 1) 0 = δp (Sum.inr 0) 1 - δp (Sum.inl 1) 1) ∧
      (δp (Sum.inr 0) 0 - δp (Sum.inr 2) 0 = -(δp (Sum.inr 0) 1 - δp (Sum.inr 2) 1)) ∧
      (δp (Sum.inr 2) 0 - δp (Sum.inr 1) 0 = δp (Sum.inr 2) 1 - δp (Sum.inr 1) 1) := by
  have e31 := hm (Sum.inr 0) (Sum.inl 0) trivial
  rw [← (simDesiredPos_realizes_bearings t (Sum.inr 0) (Sum.inl 0) trivial).2] at e31
  have e34 := hm (Sum.inr 0) (Sum.inr 1) (by decide)
  rw [← (simDesiredPos_realizes_bearings t (Sum.inr 0) (Sum.inr 1) (by decide)).2] at e34
  have e42 := hm (Sum.inr 1) (Sum.inl 1) trivial
  rw [← (simDesiredPos_realizes_bearings t (Sum.inr 1) (Sum.inl 1) trivial).2] at e42
  have e32 := hm (Sum.inr 0) (Sum.inl 1) trivial
  rw [← (simDesiredPos_realizes_bearings t (Sum.inr 0) (Sum.inl 1) trivial).2] at e32
  have e35 := hm (Sum.inr 0) (Sum.inr 2) (by decide)
  rw [← (simDesiredPos_realizes_bearings t (Sum.inr 0) (Sum.inr 2) (by decide)).2] at e35
  have e54 := hm (Sum.inr 2) (Sum.inr 1) (by decide)
  rw [← (simDesiredPos_realizes_bearings t (Sum.inr 2) (Sum.inr 1) (by decide)).2] at e54
  exact ⟨proj_10_eq_zero e31, proj_01_eq_zero e34, proj_10_eq_zero e42,
    proj_11_eq_zero e32, proj_m11_eq_zero e35, proj_11_eq_zero e54⟩

private theorem simGraph_rigid_of_leader_x_eq (t : ℝ) {δp : (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ}
    (hm : IsInfinitesimalBearingMotion simGraph (simDesiredPos t) δp)
    (hx12 : δp (Sum.inl 0) 0 - δp (Sum.inl 1) 0 = 0) :
    ∃ (c : ℝ) (t_vec : Fin 2 → ℝ), ∀ i, δp i = c • simDesiredPos t i + t_vec := by
  obtain ⟨h31, h34, h42, h32, h35, h54⟩ := simGraph_motion_equations t hm
  let c : ℝ := (δp (Sum.inl 1) 1 - δp (Sum.inl 0) 1) / 2
  let t_vec : Fin 2 → ℝ := δp (Sum.inl 0) - c • simDesiredPos t (Sum.inl 0)
  refine ⟨c, t_vec, fun i ↦ ?_⟩
  ext a
  let P : (Fin 2 ⊕ Fin 3) → Fin 2 → Prop := fun u b ↦ δp u b = (c • simDesiredPos t u + t_vec) b
  let P0l : Fin 2 → Prop := fun u ↦ P (Sum.inl u) 0
  let P0r : Fin 3 → Prop := fun u ↦ P (Sum.inr u) 0
  let P1l : Fin 2 → Prop := fun u ↦ P (Sum.inl u) 1
  let P1r : Fin 3 → Prop := fun u ↦ P (Sum.inr u) 1
  refine fin2Rec (α := fun b ↦ ∀ u, P u b) ?_ ?_ a i
  · intro u
    rcases u with u | u
    · refine fin2Rec (α := P0l) ?_ ?_ u <;>
        (dsimp only [P0l, P, c, t_vec]; simp only [simDesiredPos, simInitialPos, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero]; linarith)
    · refine fin3Rec (α := P0r) ?_ ?_ ?_ u <;>
        (dsimp only [P0r, P, c, t_vec]; simp only [simDesiredPos, simInitialPos, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero]; linarith)
  · intro u
    rcases u with u | u
    · refine fin2Rec (α := P1l) ?_ ?_ u <;>
        (dsimp only [P1l, P, c, t_vec]; simp only [simDesiredPos, simInitialPos, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; linarith)
    · refine fin3Rec (α := P1r) ?_ ?_ ?_ u <;>
        (dsimp only [P1r, P, c, t_vec]; simp only [simDesiredPos, simInitialPos, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; linarith)

/-- Non-trivial infinitesimal bearing motion of `(simGraph, simDesiredPos t)`: agents `{2, 3, 4, 5}`
translate together by `[1, 0]ᵀ` while leader `1` remains fixed at `[0, 0]ᵀ`. -/
def simCounterexampleMotion : (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ
  | Sum.inl 0 => ![0, 0]
  | Sum.inl 1 => ![1, 0]
  | Sum.inr _ => ![1, 0]

/-- Counterexample showing that the six sensing edges of `simGraph` in Eq. (24) alone do not
render `(simGraph, simDesiredPos t)` infinitesimally bearing rigid without the seventh
leader-leader bearing constraint `{1, 2}` drawn in `Fig/network.png`. -/
theorem simDesiredFormation_not_isInfinitesimallyBearingRigid (t : ℝ) :
    ¬ IsInfinitesimallyBearingRigid simGraph (simDesiredPos t) := by
  intro hrigid
  have hmotion :
      IsInfinitesimalBearingMotion simGraph (simDesiredPos t) simCounterexampleMotion := by
    intro u v hadj
    rw [← (simDesiredPos_realizes_bearings t u v hadj).2]
    rcases u with u | u <;> rcases v with v | v
    · exact absurd hadj (simGraph.leader_no_out u (Sum.inl v))
    · exact absurd hadj (simGraph.leader_no_out u (Sum.inr v))
    · have h31 : bearingProj (simDesiredBearing (Sum.inr 0) (Sum.inl 0)) *ᵥ
          (simCounterexampleMotion (Sum.inr 0) - simCounterexampleMotion (Sum.inl 0)) = 0 := by
        have hdiff : simCounterexampleMotion (Sum.inr 0) - simCounterexampleMotion (Sum.inl 0) =
            ![1, 0] := by
          ext a; fin_cases a <;> simp [simCounterexampleMotion]
        rw [hdiff, simDesiredBearing, bearingProj_mulVec_apply]
        ext a; fin_cases a <;> simp [vecDot_def, Fin.sum_univ_two]
      have h32 : bearingProj (simDesiredBearing (Sum.inr 0) (Sum.inl 1)) *ᵥ
          (simCounterexampleMotion (Sum.inr 0) - simCounterexampleMotion (Sum.inl 1)) = 0 := by
        have hdiff : simCounterexampleMotion (Sum.inr 0) - simCounterexampleMotion (Sum.inl 1) =
            0 := by
          ext a; fin_cases a <;> simp [simCounterexampleMotion]
        rw [hdiff, Matrix.mulVec_zero]
      have h42 : bearingProj (simDesiredBearing (Sum.inr 1) (Sum.inl 1)) *ᵥ
          (simCounterexampleMotion (Sum.inr 1) - simCounterexampleMotion (Sum.inl 1)) = 0 := by
        have hdiff : simCounterexampleMotion (Sum.inr 1) - simCounterexampleMotion (Sum.inl 1) =
            0 := by
          ext a; fin_cases a <;> simp [simCounterexampleMotion]
        rw [hdiff, Matrix.mulVec_zero]
      let Q : Fin 3 → Fin 2 → Prop := fun u v ↦
        simGraph.adj (Sum.inr u) (Sum.inl v) →
        bearingProj (simDesiredBearing (Sum.inr u) (Sum.inl v)) *ᵥ
          (simCounterexampleMotion (Sum.inr u) - simCounterexampleMotion (Sum.inl v)) = 0
      exact fin3Rec (α := fun u ↦ ∀ v, Q u v)
        (fin2Rec (α := Q 0) (fun _ ↦ h31) (fun _ ↦ h32))
        (fin2Rec (α := Q 1) (fun h ↦ by simp [simGraph, simAdj] at h) (fun _ ↦ h42))
        (fin2Rec (α := Q 2) (fun h ↦ by simp [simGraph, simAdj] at h)
          (fun h ↦ by simp [simGraph, simAdj] at h)) u v hadj
    · have hdiff : simCounterexampleMotion (Sum.inr u) - simCounterexampleMotion (Sum.inr v) =
          0 := by
        ext a; fin_cases a <;> simp [simCounterexampleMotion]
      rw [hdiff, Matrix.mulVec_zero]
  obtain ⟨c, t_vec, hct⟩ := hrigid simCounterexampleMotion hmotion
  have h0 := congrFun (hct (Sum.inl 0)) 0
  have h1 := congrFun (hct (Sum.inl 1)) 0
  simp [simCounterexampleMotion, simDesiredPos, simInitialPos] at h0 h1
  linarith

/-- Sharp repair (i): when an infinitesimal bearing motion of `(simGraph, simDesiredPos t)` also
preserves the leader-leader bearing `g_{12}^* = [0, 1]ᵀ` (the dotted edge in `Fig/network.png`),
it is necessarily a trivial scaling-plus-translation `δp_i = c • p_i^*(t) + t_vec` with
`c = (δp_2 1 - δp_1 1) / 2` and `t_vec = δp_1 - c • p_1^*(t)`. -/
theorem simDesiredFormation_rigid_with_leader_bearing (t : ℝ)
    (δp : (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ)
    (hm : IsInfinitesimalBearingMotion simGraph (simDesiredPos t) δp)
    (hlead : bearingProj (bearingVec (simDesiredPos t (Sum.inl 0))
        (simDesiredPos t (Sum.inl 1))) *ᵥ (δp (Sum.inl 0) - δp (Sum.inl 1)) = 0) :
    ∃ (c : ℝ) (t_vec : Fin 2 → ℝ), ∀ i, δp i = c • simDesiredPos t i + t_vec := by
  have hb12 : bearingVec (simDesiredPos t (Sum.inl 0)) (simDesiredPos t (Sum.inl 1)) = ![0, 1] := by
    rw [bearingVec_def, simDesiredPos_sub]
    have hdiff : simInitialPos (Sum.inl 1) - simInitialPos (Sum.inl 0) = ![0, 2] := by
      ext a; fin_cases a <;> simp [simInitialPos]
    have hnorm : euclidNorm (![0, 2] : Fin 2 → ℝ) = 2 := by
      rw [euclidNorm_fin2]; simp
    rw [hdiff, hnorm]
    ext a; fin_cases a <;> simp
  rw [hb12] at hlead
  exact simGraph_rigid_of_leader_x_eq t hm (proj_01_eq_zero hlead)

/-- The follower-follower bearing Laplacian block `ℬ_{ff} ∈ ℝ^{6 × 6}` for the exact Section 4
graph `simGraph` and Eq. (24) bearings `simDesiredBearing` is symmetric and positive definite. -/
theorem sim_followerBearingLaplacian_posDef :
    (followerBearingLaplacian simGraph simDesiredBearing).PosDef := by
  have hunit : ∀ i j, simGraph.adj i j → euclidNorm (simDesiredBearing i j) = 1 := fun i j hadj ↦ by
    obtain ⟨hne, hb⟩ := simDesiredPos_realizes_bearings 0 i j hadj
    rw [hb]
    exact euclidNorm_bearingVec hne
  have hanti : ∀ i j : Fin 3, simGraph.adj (Sum.inr i) (Sum.inr j) →
      simDesiredBearing (Sum.inr j) (Sum.inr i) = -simDesiredBearing (Sum.inr i) (Sum.inr j) := by
    intro i j hadj
    have hadj' := (simGraph.follower_symm i j).mp hadj
    rw [(simDesiredPos_realizes_bearings 0 _ _ hadj).2,
      (simDesiredPos_realizes_bearings 0 _ _ hadj').2, bearingVec_swap]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (followerBearingLaplacian_isSymm simGraph simDesiredBearing hanti) fun x hx ↦ ?_
  have hquad := dotProduct_followerBearingLaplacian_mulVec simGraph simDesiredBearing hunit hanti x
  have hs1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      (if simGraph.adj (Sum.inr i) (Sum.inr j) then
        euclidNorm (bearingProj (simDesiredBearing (Sum.inr i) (Sum.inr j)) *ᵥ
          (fun a ↦ x (i, a) - x (j, a))) ^ 2
      else 0) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs <;> positivity
  have hs2 : 0 ≤ ∑ i : Fin 3, ∑ k : Fin 2,
      (if simGraph.adj (Sum.inr i) (Sum.inl k) then
        euclidNorm (bearingProj (simDesiredBearing (Sum.inr i) (Sum.inl k)) *ᵥ
          (fun a ↦ x (i, a))) ^ 2
      else 0) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs <;> positivity
  rw [star_trivial]
  refine lt_of_le_of_ne (by linarith) fun heq ↦ hx ?_
  have h1z : ∑ i : Fin 3, ∑ j : Fin 3,
      (if simGraph.adj (Sum.inr i) (Sum.inr j) then
        euclidNorm (bearingProj (simDesiredBearing (Sum.inr i) (Sum.inr j)) *ᵥ
          (fun a ↦ x (i, a) - x (j, a))) ^ 2
      else 0) = 0 := by linarith
  have h2z : ∑ i : Fin 3, ∑ k : Fin 2,
      (if simGraph.adj (Sum.inr i) (Sum.inl k) then
        euclidNorm (bearingProj (simDesiredBearing (Sum.inr i) (Sum.inl k)) *ᵥ
          (fun a ↦ x (i, a))) ^ 2
      else 0) = 0 := by linarith
  let δp : (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ := fun u a ↦
    match u with
    | Sum.inl _ => 0
    | Sum.inr i => x (i, a)
  have hmotion : IsInfinitesimalBearingMotion simGraph (simDesiredPos 0) δp := by
    intro u v hadj
    rw [← (simDesiredPos_realizes_bearings 0 u v hadj).2]
    cases u with
    | inl k => exact absurd hadj (simGraph.leader_no_out k v)
    | inr i =>
      cases v with
      | inl k =>
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp h2z i (Finset.mem_univ i)
        have hk := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          split_ifs <;> positivity).mp hi k (Finset.mem_univ k)
        rw [ite_eq_left hadj] at hk
        have hzero := euclidNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hk)
        have hsub : δp (Sum.inr i) - δp (Sum.inl k) = fun a ↦ x (i, a) := by
          ext a; simp [δp]
        rw [hsub, hzero]
      | inr j =>
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp h1z i (Finset.mem_univ i)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          split_ifs <;> positivity).mp hi j (Finset.mem_univ j)
        rw [ite_eq_left hadj] at hj
        have hzero := euclidNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hj)
        have hsub : δp (Sum.inr i) - δp (Sum.inr j) = fun a ↦ x (i, a) - x (j, a) := by
          ext a; simp [δp]
        rw [hsub, hzero]
  have hlead0 : bearingProj (bearingVec (simDesiredPos 0 (Sum.inl 0))
      (simDesiredPos 0 (Sum.inl 1))) *ᵥ (δp (Sum.inl 0) - δp (Sum.inl 1)) = 0 := by
    have hsub : δp (Sum.inl 0) - δp (Sum.inl 1) = 0 := by ext a; simp [δp]
    rw [hsub, Matrix.mulVec_zero]
  obtain ⟨c, t_vec, hct⟩ := simDesiredFormation_rigid_with_leader_bearing 0 δp hmotion hlead0
  have h0 := hct (Sum.inl 0)
  have h1 := hct (Sum.inl 1)
  simp only [δp] at h0 h1
  have hc : c = 0 := by
    have hy0 := congrFun h0 1
    have hy1 := congrFun h1 1
    simp [simDesiredPos, simInitialPos] at hy0 hy1
    linarith
  have ht : t_vec = 0 := by
    rw [hc, zero_smul, zero_add] at h0
    exact h0.symm
  ext ⟨i, a⟩
  have hi := congrFun (hct (Sum.inr i)) a
  simpa [δp, hc, ht] using hi

/-- Sharp repair (ii): adding the single follower-leader sensing edge `(4, 1)` (`(.inr 1, .inl 0)`)
to `simGraph` yields a `LeaderFollowerGraph 2 3` that is unconditionally infinitesimally bearing
rigid without any leader-leader edge. -/
def simRepairedAdj : (Fin 2 ⊕ Fin 3) → (Fin 2 ⊕ Fin 3) → Prop
  | Sum.inr 1, Sum.inl 0 => True
  | u, v => simAdj u v

instance instDecidableRelSimRepairedAdj : DecidableRel simRepairedAdj := fun u v ↦ by
  rcases u with _ | i <;> rcases v with k | j
  · exact isFalse (by simp [simRepairedAdj, simAdj])
  · exact isFalse (by simp [simRepairedAdj, simAdj])
  · match i, k with
    | 0, 0 => exact isTrue trivial
    | 0, 1 => exact isTrue trivial
    | 1, 0 => exact isTrue trivial
    | 1, 1 => exact isTrue trivial
    | 2, 0 => exact isFalse (by simp [simRepairedAdj, simAdj])
    | 2, 1 => exact isFalse (by simp [simRepairedAdj, simAdj])
  · simp only [simRepairedAdj, simAdj]; infer_instance

/-- Repaired five-agent `LeaderFollowerGraph 2 3` with sensing edge `(4, 1)`. -/
def simRepairedGraph : LeaderFollowerGraph 2 3 where
  adj := simRepairedAdj
  loopless := by
    intro u
    cases u <;> simp [simRepairedAdj, simAdj]
  leader_no_out := by
    intro i j
    cases j <;> simp [simRepairedAdj, simAdj]
  follower_symm := by
    intro i j
    simp [simRepairedAdj, simAdj, ne_comm]

/-- Desired bearings on `simRepairedGraph`, extending `simDesiredBearing` with
`g_{41}^* = (1/√2)[1, -1]ᵀ`. -/
noncomputable def simRepairedDesiredBearing :
    (Fin 2 ⊕ Fin 3) → (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ
  | Sum.inr 1, Sum.inl 0 => (Real.sqrt 2)⁻¹ • ![1, -1]
  | u, v => simDesiredBearing u v

theorem simRepairedPos_realizes_bearings (t : ℝ) (i j : Fin 2 ⊕ Fin 3)
    (hadj : simRepairedGraph.adj i j) :
    simDesiredPos t i ≠ simDesiredPos t j ∧
      simRepairedDesiredBearing i j = bearingVec (simDesiredPos t i) (simDesiredPos t j) := by
  rcases i with i | i <;> rcases j with j | j
  · exact absurd hadj (simRepairedGraph.leader_no_out i (Sum.inl j))
  · exact absurd hadj (simRepairedGraph.leader_no_out i (Sum.inr j))
  · have h41 : simDesiredPos t (Sum.inr 1) ≠ simDesiredPos t (Sum.inl 0) ∧
        simRepairedDesiredBearing (Sum.inr 1) (Sum.inl 0) =
          bearingVec (simDesiredPos t (Sum.inr 1)) (simDesiredPos t (Sum.inl 0)) := by
      refine ⟨?_, ?_⟩
      · intro h
        have h0 := congrFun (simDesiredPos_sub t (Sum.inr 1) (Sum.inl 0)) 0
        rw [h, sub_self] at h0
        simp [simInitialPos] at h0
      · rw [bearingVec_def, simDesiredPos_sub]
        have hdiff : simInitialPos (Sum.inl 0) - simInitialPos (Sum.inr 1) = ![2, -2] := by
          ext a; fin_cases a <;> simp [simInitialPos]
        have hnorm : euclidNorm (![2, -2] : Fin 2 → ℝ) = 2 * Real.sqrt 2 := by
          rw [euclidNorm_fin2]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, even_two, Even.neg_pow]
          have h8 : (2 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * 2 := by norm_num
          rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [hdiff, hnorm]
        ext a; fin_cases a <;> simp [simRepairedDesiredBearing]
    let P : Fin 3 → Fin 2 → Prop := fun i j ↦
      simRepairedGraph.adj (Sum.inr i) (Sum.inl j) →
      simDesiredPos t (Sum.inr i) ≠ simDesiredPos t (Sum.inl j) ∧
      simRepairedDesiredBearing (Sum.inr i) (Sum.inl j) =
        bearingVec (simDesiredPos t (Sum.inr i)) (simDesiredPos t (Sum.inl j))
    exact fin3Rec (α := fun i ↦ ∀ j, P i j)
      (fin2Rec (α := P 0)
        (fun _ ↦ simDesiredPos_realizes_bearings t (Sum.inr 0) (Sum.inl 0) trivial)
        (fun _ ↦ simDesiredPos_realizes_bearings t (Sum.inr 0) (Sum.inl 1) trivial))
      (fin2Rec (α := P 1)
        (fun _ ↦ h41)
        (fun _ ↦ simDesiredPos_realizes_bearings t (Sum.inr 1) (Sum.inl 1) trivial))
      (fin2Rec (α := P 2)
        (fun h ↦ by simp [simRepairedGraph, simRepairedAdj, simAdj] at h)
        (fun h ↦ by simp [simRepairedGraph, simRepairedAdj, simAdj] at h)) i j hadj
  · simp only [simRepairedGraph, simRepairedAdj, simRepairedDesiredBearing] at hadj ⊢
    exact simDesiredPos_realizes_bearings t (Sum.inr i) (Sum.inr j) hadj

/-- `(simRepairedGraph, simDesiredPos t)` is infinitesimally bearing rigid at every time `t`. -/
theorem simRepairedFormation_isInfinitesimallyBearingRigid (t : ℝ) :
    IsInfinitesimallyBearingRigid simRepairedGraph (simDesiredPos t) := by
  intro δp hm
  have hm0 : IsInfinitesimalBearingMotion simGraph (simDesiredPos t) δp := fun u v hadj ↦ by
    have hadj' : simRepairedGraph.adj u v := by
      rcases u with u | u <;> rcases v with v | v
      · exact absurd hadj (simGraph.leader_no_out u (Sum.inl v))
      · exact absurd hadj (simGraph.leader_no_out u (Sum.inr v))
      · let P : Fin 3 → Fin 2 → Prop := fun u v ↦
          simGraph.adj (Sum.inr u) (Sum.inl v) → simRepairedGraph.adj (Sum.inr u) (Sum.inl v)
        exact fin3Rec (α := fun u ↦ ∀ v, P u v)
          (fin2Rec (α := P 0) (fun _ ↦ trivial) (fun _ ↦ trivial))
          (fin2Rec (α := P 1) (fun h ↦ by simp [simGraph, simAdj] at h) (fun _ ↦ trivial))
          (fin2Rec (α := P 2) (fun h ↦ by simp [simGraph, simAdj] at h)
            (fun h ↦ by simp [simGraph, simAdj] at h)) u v hadj
      · simp only [simRepairedGraph, simRepairedAdj, simGraph, simAdj] at hadj ⊢
        exact hadj
    exact hm u v hadj'
  obtain ⟨h31, h34, h42, h32, _, _⟩ := simGraph_motion_equations t hm0
  have e41 := hm (Sum.inr 1) (Sum.inl 0) trivial
  rw [← (simRepairedPos_realizes_bearings t (Sum.inr 1) (Sum.inl 0) trivial).2] at e41
  have h41 := proj_1m1_eq_zero e41
  simp only [Pi.sub_apply] at h41
  have hx12 : δp (Sum.inl 0) 0 - δp (Sum.inl 1) 0 = 0 := by linarith
  exact simGraph_rigid_of_leader_x_eq t hm0 hx12

/-- Standing Assumption 1 holds on `(simRepairedGraph, simRepairedDesiredBearing, simDesiredPos)`
whenever the leaders follow `simDesiredPos`. -/
theorem simRepaired_assumption1 {p : ℝ → (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ}
    (hp : ∀ (t : ℝ) (k : Fin 2), p t (Sum.inl k) = simDesiredPos t (Sum.inl k)) :
    Assumption1 simRepairedGraph simRepairedDesiredBearing simDesiredPos p simLeaderVel where
  dim_ge_two := le_rfl
  leaders_ge_two := le_rfl
  matches_leaders := fun t k ↦ (hp t k).symm
  leaders_distinct := simDesiredPos_leaders_distinct
  hasDeriv_pStar := simDesiredPos_hasDerivAt
  realizes_bearings := simRepairedPos_realizes_bearings
  infinitesimally_bearing_rigid := simRepairedFormation_isInfinitesimallyBearingRigid

end SimRigidity

/-! ### 4. Standing Assumption 2 and Gain Validity (`sim1_gains_valid`, `sim2_gains_valid`) -/

section SimAssumptionsAndGains

/-- Standing Assumption 2 holds for the Section 4 leader trajectory with velocity bound
`δ₁ = √2` and acceleration bound `δ₂ = 1`. -/
theorem sim_assumption2 {p : ℝ → (Fin 2 ⊕ Fin 3) → Fin 2 → ℝ}
    (hp : ∀ (t : ℝ) (k : Fin 2), p t (Sum.inl k) = simDesiredPos t (Sum.inl k)) :
    Assumption2 p simLeaderVel simLeaderAccel (Real.sqrt 2) 1 where
  δ₁_pos := Real.sqrt_pos.mpr (by norm_num)
  δ₂_pos := zero_lt_one
  leader_motion := fun t k ↦ by
    have hfun : (fun s ↦ p s (Sum.inl k)) = fun s ↦ simDesiredPos s (Sum.inl k) :=
      funext fun s ↦ hp s k
    rw [hfun]
    exact simDesiredPos_hasDerivAt t (Sum.inl k)
  hasDeriv_vc := fun t ↦ by
    rw [hasDerivAt_pi]
    intro a
    fin_cases a
    · simpa [simLeaderVel, simLeaderAccel] using hasDerivAt_const t (1 : ℝ)
    · simpa [simLeaderVel, simLeaderAccel] using Real.hasDerivAt_sin t
  continuous_dvc := by
    rw [continuous_pi_iff]
    intro a
    fin_cases a
    · simpa [simLeaderAccel] using continuous_const
    · simpa [simLeaderAccel] using Real.continuous_cos
  vc_bound := fun t _ ↦ by
    rw [euclidNorm_fin2]
    have hle : simLeaderVel t 0 ^ 2 + simLeaderVel t 1 ^ 2 ≤ 2 := by
      simp only [simLeaderVel, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_pow]
      linarith [Real.sin_sq_le_one t]
    exact Real.sqrt_le_sqrt hle
  dvc_bound := fun t _ ↦ by
    rw [euclidNorm_fin2]
    have h0 : simLeaderAccel t 0 ^ 2 + simLeaderAccel t 1 ^ 2 = Real.cos t ^ 2 := by
      simp [simLeaderAccel]
    rw [h0, Real.sqrt_sq_eq_abs]
    exact Real.abs_cos_le_one t

/-- Simulation 1 control gains `k₁ = 1 / 2`, `k₂ = 2` satisfy `δ₂ + k₁ * δ₁ < k₂` for
`δ₁ = √2` and `δ₂ = 1`. -/
theorem sim1_gains_valid : (1 : ℝ) + (1 / 2) * Real.sqrt 2 < 2 := by
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Simulation 2 control gains `k₄ = 1 / 2`, `k₅ = 2` satisfy `δ₂ + k₄ * δ₁ < k₅` for
`δ₁ = √2` and `δ₂ = 1`. -/
theorem sim2_gains_valid : (1 : ℝ) + (1 / 2) * Real.sqrt 2 < 2 :=
  sim1_gains_valid

end SimAssumptionsAndGains

end Papers.arxiv_2110_05153
