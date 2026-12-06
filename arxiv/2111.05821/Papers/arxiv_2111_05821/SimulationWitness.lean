module

public import Papers.arxiv_2111_05821.CollectiveDynamics
public import Papers.arxiv_2111_05821.FormationGeometry
public import Papers.arxiv_2111_05821.KalmanEstimation
public import Papers.arxiv_2111_05821.WaypointPlanning
public import Papers.arxiv_2111_05821.WaypointSafety

import Papers.arxiv_2111_05821.QuadcopterDynamics

/-!
# Eight-Quadcopter Simulation Instantiation and End-to-End Coordination Witness

Formal instantiation of the 8-quadcopter continuum deformation coordination and cooperative
localization configuration from Section 6 (`Simulation`) of Hamid Emadi, Harshvardhan Uppaluru,
Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum Deformation Coordination of
a Multi-Quadcopter System Using Cooperative Localization* (`arXiv:2111.05821v1`, 2021-11-10):

1. **Eight-quadcopter formation (`m = 5`, `N = 8`)**: 3 leaders (`Sum.inl 0..2`) and 5 followers
   (`Sum.inr 0..4`, representing agents `4..8`) with affinely independent planar reference
   configuration `simLeaders`, interior follower positions `simFollowers` with strictly positive
   barycentric weights `simW₀`, and uniform pairwise reference separation `≥ 1`.
2. **Cooperative localization network (`simDigraph`, `simNbr`)**: leader self-loops and exact
   in-degree `3` for every follower, with follower `0` (agent `4`) measuring relative states
   with respect to agents `1, 5, 7` (`Sum.inl 0, Sum.inr 1, Sum.inr 3`), satisfying
   `IsCooperativeLocalizationGraph`, `IsFollowerInNeighborMap`, and `IsLeaderReachableByNbr`.
3. **Collective dynamics, observability, and Kalman filtering**: gains `K = (10, 35, 50, 35)`
   yielding Hurwitz stability of `collectiveSysA` (state dimension `96 = 12 * 8`, input dimension
   `36`, measurement dimension `216 = 36 * (8 - 2)`), full observability rank `96` for both
   `(A_SYS, C_SYS)` and `(discreteSysF 0.01 ..., C_SYS)` at sampling period `Δt = 0.01`, and a
   well-posed `[Nontrivial]` Gaussian Kalman filter realization with `Q = R = 0.01 • 1`
   (noise standard deviation `0.1`), zero-mean errors/innovations, and `PosDef` covariances.
4. **Safety conditions, waypoint translation, and formal bisection**: hover-margin rotor speed
   safety (`0 < ω_r ≤ 750`) and invertible 3-axis decoupling for `standardQuadcopter` (Table 1),
   teamwide containment of all 8 quadcopters (`simDesiredPos` and `clampedQuinticDesiredPos`) in
   the convex corridor `simCorridorSet` avoiding `simObstacleBox` (including tracking-radius
   margin `> simDeltaPos = 0.5` for actual closed-loop trajectories), coupled closed-loop
   Carathéodory tracking and collision avoidance above `T₀ > 0`, and
   `Optimization.bisectionIter` convergence on `IsFormalTimeSafe`.

## Main declarations

- `Papers.arxiv_2111_05821.simLeaders`, `Papers.arxiv_2111_05821.simFollowers`,
  `Papers.arxiv_2111_05821.simRefPlanar`,
  `Papers.arxiv_2111_05821.det_barycentricRefMatrix_simLeaders`,
  `Papers.arxiv_2111_05821.affineIndependent_simLeaders`, `Papers.arxiv_2111_05821.simW₀`,
  `Papers.arxiv_2111_05821.barycentricWeights_simFollowers_pos`
- `Papers.arxiv_2111_05821.simNbr`, `Papers.arxiv_2111_05821.simDigraph`,
  `Papers.arxiv_2111_05821.isCooperativeLocalizationGraph_simDigraph`,
  `Papers.arxiv_2111_05821.isFollowerInNeighborMap_simNbr`,
  `Papers.arxiv_2111_05821.isLeaderReachableByNbr_simNbr`
- `Papers.arxiv_2111_05821.simDeltaT`, `Papers.arxiv_2111_05821.simNoiseStd`,
  `Papers.arxiv_2111_05821.simDeltaPos`,
  `Papers.arxiv_2111_05821.simOmegaMax`, `Papers.arxiv_2111_05821.simOptTime`,
  `Papers.arxiv_2111_05821.isHurwitzStable_simSysA`,
  `Papers.arxiv_2111_05821.simStateSpace_dims`,
  `Papers.arxiv_2111_05821.observabilityRank_simDiscreteSysF`
- `Papers.arxiv_2111_05821.simDisplWaypoints`, `Papers.arxiv_2111_05821.simCorridorSet`,
  `Papers.arxiv_2111_05821.simObstacleBox`, `Papers.arxiv_2111_05821.simDesiredPos`,
  `Papers.arxiv_2111_05821.simDesiredPos_follower_and_hull`,
  `Papers.arxiv_2111_05821.simDesiredPos_traj_safe`,
  `Papers.arxiv_2111_05821.simDesiredPos_actual_avoid_obstacle`,
  `Papers.arxiv_2111_05821.simDesiredPos_collisionFree`,
  `Papers.arxiv_2111_05821.sim_end_to_end_witness`

## Source correspondence

- `mainECC.tex`, Section 6 (Simulation, Table 1, lines 402–469): 8-agent team
  (`N = 8`, `V_L = {1,2,3}`, `V_F = {4..8}`),
  agent-4 neighbor example (`1, 5, 7`), `standardQuadcopter`, `Q` and `R` standard deviation
  `0.1` (variance `0.01`), sampling period `Δt = 0.01`, feedback gains `(10, 35, 50, 35)`,
  tracking radius `δ = 0.5`, maximum rotor speed `ω_r^max = 750`, and bisection cutoff
  `T* = 640`. (Because Section 6 presents the initial configuration, digraph, waypoints, and
  obstacles only graphically in `plots/*.png` without printed numerical tables in `mainECC.tex`,
  the coordinates `simLeaders`, `simFollowers`, `simDisplWaypoints`, corridor `simCorridorSet`,
  and obstacle `simObstacleBox` are explicit constructive witnesses satisfying all compiled TeX
  conditions.)

## Formalization Notes

- Section 6 (`mainECC.tex:445–470`) displays the team trajectory only graphically in
  `plots/*.png`; here `simCorridorSet = {r | 0 ≤ r 0 ≤ 22 ∧ 0 ≤ r 1 ≤ 22}` bounds the entire
  8-quadcopter formation along `simDesiredPos` (`[0, 12]^2 + [0, 10]^2 ⊆ [0, 22]^2`), and
  `simObstacleBox = {r | 23 ≤ r 0}` sits at margin `1 > simDeltaPos = 0.5`, guaranteeing obstacle
  avoidance for every quadcopter's desired and closed-loop actual trajectory.
-/

public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set Topology
open scoped Kronecker Matrix

namespace Papers.arxiv_2111_05821

section EightAgentConfiguration

/-- Planar reference positions for the `3` leaders `(0, 0), (12, 0), (0, 12)` in Section 6. -/
def simLeaders : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![12, 0]
  | 2 => WithLp.toLp 2 ![0, 12]

/-- Planar reference positions inside the leader triangle for the `5` followers (`4..8`). -/
def simFollowers : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![3, 3]
  | 1 => WithLp.toLp 2 ![6, 3]
  | 2 => WithLp.toLp 2 ![3, 6]
  | 3 => WithLp.toLp 2 ![2, 2]
  | 4 => WithLp.toLp 2 ![4, 4]

/-- Combined 8-agent planar reference configuration (`AgentIdx 5 = Fin 3 ⊕ Fin 5`). -/
def simRefPlanar : AgentIdx 5 → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim simLeaders simFollowers

/-- Explicit determinant `144` of `barycentricRefMatrix simLeaders`. -/
theorem det_barycentricRefMatrix_simLeaders :
    (barycentricRefMatrix simLeaders).det = 144 := by
  rw [Matrix.det_fin_three]; norm_num [simLeaders]

/-- The three leaders `simLeaders` are affinely independent in `ℝ²`. -/
theorem affineIndependent_simLeaders : AffineIndependent ℝ simLeaders :=
  (det_barycentricRefMatrix_ne_zero_iff_affineIndependent simLeaders).mp
    (by rw [det_barycentricRefMatrix_simLeaders]; norm_num)

private lemma barycentricWeights_sim_eq {p : EuclideanSpace ℝ (Fin 2)} {w : Fin 3 → ℝ}
    (hw : barycentricRefMatrix simLeaders *ᵥ w = ![p 0, p 1, 1]) :
    barycentricWeights simLeaders p = w := by
  have hdet : IsUnit (barycentricRefMatrix simLeaders).det :=
    det_barycentricRefMatrix_simLeaders ▸ (by norm_num)
  rw [barycentricWeights_def, ← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Closed-form barycentric weights of each follower `i : Fin 5` relative to `simLeaders`. -/
theorem barycentricWeights_simFollowers_eq (i : Fin 5) :
    barycentricWeights simLeaders (simFollowers i) =
      match i with
      | 0 => ![1 / 2, 1 / 4, 1 / 4]
      | 1 => ![1 / 4, 1 / 2, 1 / 4]
      | 2 => ![1 / 4, 1 / 4, 1 / 2]
      | 3 => ![2 / 3, 1 / 6, 1 / 6]
      | 4 => ![1 / 3, 1 / 3, 1 / 3] := by
  refine barycentricWeights_sim_eq ?_
  fin_cases i <;>
    · ext r; fin_cases r <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, simLeaders, simFollowers] <;>
        norm_num

/-- All five followers have strictly positive barycentric weights with respect to `simLeaders`. -/
theorem barycentricWeights_simFollowers_pos (i : Fin 5) (j : Fin 3) :
    0 < barycentricWeights simLeaders (simFollowers i) j := by
  rw [barycentricWeights_simFollowers_eq]
  fin_cases i <;> fin_cases j <;> norm_num

/-- All five followers lie inside the planar convex hull of `simLeaders`. -/
theorem simFollowers_mem_convexHull (i : Fin 5) :
    simFollowers i ∈ convexHull ℝ (Set.range simLeaders) :=
  (mem_convexHull_iff_nonneg_barycentricWeights affineIndependent_simLeaders _).mpr
    fun j ↦ (barycentricWeights_simFollowers_pos i j).le

/-- Barycentric weight matrix `W₀ ∈ ℝ^{5 × 3}` for the 8-agent simulation formation. -/
noncomputable def simW₀ : Matrix (Fin 5) (Fin 3) ℝ :=
  barycentricWeightSubmatrix simLeaders simFollowers

lemma simW₀_def : simW₀ = barycentricWeightSubmatrix simLeaders simFollowers := by
  unfold simW₀; rfl

/-- `simW₀` is nonzero (every entry is strictly positive). -/
theorem simW₀_ne_zero : simW₀ ≠ 0 := by
  intro h0
  have h00 := congrArg (fun M : Matrix (Fin 5) (Fin 3) ℝ ↦ M 0 0) h0
  rw [simW₀_def, barycentricWeightSubmatrix_apply, barycentricWeights_simFollowers_eq] at h00
  norm_num at h00

/-- Every distinct pair of agents in `simRefPlanar` is separated by distance at least `1` in `ℝ³`.
-/
theorem simRefPlanar_dist_ge_one {i k : AgentIdx 5} (hik : i ≠ k) :
    1 ≤ dist (embedXY (simRefPlanar i)) (embedXY (simRefPlanar k)) := by
  rw [dist_embedXY, ← Real.sqrt_one, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  rcases i with i | i <;> rcases k with k | k <;> fin_cases i <;> fin_cases k <;>
    dsimp only [Fin.zero_eta, Fin.isValue] at hik ⊢
  all_goals first
    | exact absurd rfl hik
    | norm_num [simRefPlanar, simLeaders, simFollowers, Real.dist_eq]

end EightAgentConfiguration

section CooperativeGraphAndMatrices

/-- Explicit 3-in-neighbor map on `AgentIdx 5`: follower `0` (agent `4`) observes agents
`1, 5, 7` (`Sum.inl 0, Sum.inr 1, Sum.inr 3`), and every follower reaches a leader along a
directed path. -/
def simNbr : Fin 5 → Fin 3 → AgentIdx 5
  | 0 => ![Sum.inl 0, Sum.inr 1, Sum.inr 3]
  | 1 => ![Sum.inl 0, Sum.inl 1, Sum.inr 2]
  | 2 => ![Sum.inl 1, Sum.inl 2, Sum.inl 0]
  | 3 => ![Sum.inl 0, Sum.inl 2, Sum.inr 4]
  | 4 => ![Sum.inl 1, Sum.inl 2, Sum.inr 2]

/-- Agent `4` (`Sum.inr 0`) observes agents `1, 5, 7` (`Sum.inl 0, Sum.inr 1, Sum.inr 3`). -/
theorem simNbr_zero_eq : simNbr 0 = ![Sum.inl 0, Sum.inr 1, Sum.inr 3] := by
  unfold simNbr; rfl

/-- Directed cooperative localization graph on `8` agents generated by leader GPS self-loops and
the follower relative-measurement map `simNbr`. -/
def simDigraph : Digraph (AgentIdx 5) where
  Adj u v := match v with
    | Sum.inl j => u = Sum.inl j
    | Sum.inr i => u ∈ Set.range (simNbr i)

/-- Every follower `i` has an injective 3-neighbor tuple `simNbr i` in `simDigraph`. -/
theorem isFollowerInNeighborMap_simNbr : IsFollowerInNeighborMap simDigraph simNbr := by
  rw [isFollowerInNeighborMap_iff]
  intro i
  refine ⟨fun a b hab ↦ ?_, fun k ↦ Set.mem_range_self k⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [simNbr]

/-- `simDigraph` is a valid cooperative localization digraph on `AgentIdx 5`. -/
theorem isCooperativeLocalizationGraph_simDigraph :
    IsCooperativeLocalizationGraph simDigraph := by
  rw [isCooperativeLocalizationGraph_iff]
  refine ⟨fun _ ↦ rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · rintro ⟨k, hk⟩
    fin_cases i <;> fin_cases k <;> simp [simNbr] at hk
  · have hset : simDigraph.inNeighborSet (Sum.inr i) = Set.range (simNbr i) := rfl
    rw [hset, Set.ncard_range_of_injective (isFollowerInNeighborMap_simNbr.injective i),
      Nat.card_fin]

/-- Every follower in `simNbr` is reachable from a leader (`Sum.inl ...`). -/
theorem isLeaderReachableByNbr_simNbr : IsLeaderReachableByNbr simNbr := by
  rw [isLeaderReachableByNbr_iff]
  intro i
  fin_cases i
  · exact ⟨0, Relation.ReflTransGen.single ⟨0, 0, rfl, rfl⟩⟩
  · exact ⟨0, Relation.ReflTransGen.single ⟨1, 0, rfl, rfl⟩⟩
  · exact ⟨1, Relation.ReflTransGen.single ⟨2, 0, rfl, rfl⟩⟩
  · exact ⟨0, Relation.ReflTransGen.single ⟨3, 0, rfl, rfl⟩⟩
  · exact ⟨1, Relation.ReflTransGen.single ⟨4, 0, rfl, rfl⟩⟩

/-- Discrete sampling period `Δt = 0.01` s (Section 6). -/
def simDeltaT : ℝ := 0.01
/-- Standard deviation `0.1` for process noise `Q` and measurement noise `R` (Section 6). -/
def simNoiseStd : ℝ := 0.1
/-- Tracking-error safety radius `δ = 0.5` m (Section 6). -/
def simDeltaPos : ℝ := 0.5
/-- Maximum allowed rotor angular speed `ω_r^max = 750` rad/s (Section 6). -/
def simOmegaMax : ℝ := 750
/-- Optimal travel time `T* = 640` s reported by bisection (Section 6). -/
def simOptTime : ℝ := 640

/-- Noise covariance variance equals `0.1 ^ 2 = 0.01`. -/
theorem simNoiseStd_sq_eq : simNoiseStd ^ 2 = 0.01 := by norm_num [simNoiseStd]

/-- Exact state-space dimensions for the 8-agent system: `12 * 8 = 96` states, `36` leader
inputs, and `36 * (8 - 2) = 216` measurements. -/
theorem simStateSpace_dims :
    Fintype.card (Fin 4 × (Fin 3 × AgentIdx 5)) = 96 ∧
      Fintype.card (Fin 4 × (Fin 3 × Fin 3)) = 36 ∧
      Fintype.card (Fin 4 × (Fin 3 × MeasRowIdx 5)) = 216 := by
  simp [Fintype.card_sum]

/-- Continuous-time collective matrix `collectiveSysA 10 35 50 35 simW₀` is Hurwitz stable. -/
theorem isHurwitzStable_simSysA :
    (collectiveSysA 10 35 50 35 simW₀).IsHurwitzStable := by
  rw [isHurwitzStable_collectiveSysA_iff]; norm_num

/-- Full observability and rank `96` for both continuous and discrete 8-agent collective models. -/
theorem observabilityRank_simDiscreteSysF :
    Matrix.IsObservable (collectiveSysA 10 35 50 35 simW₀) (measMatrixC simNbr) ∧
      Matrix.IsObservable (discreteSysF simDeltaT 10 35 50 35 simW₀) (measMatrixC simNbr) ∧
      Matrix.observabilityRank (collectiveSysA 10 35 50 35 simW₀) (measMatrixC simNbr) = 96 ∧
      Matrix.observabilityRank (discreteSysF simDeltaT 10 35 50 35 simW₀)
        (measMatrixC simNbr) = 96 :=
  ⟨isObservable_collectiveSysA 10 35 50 35 simW₀ isLeaderReachableByNbr_simNbr,
   isObservable_discreteSysF simDeltaT 10 35 50 35 simW₀ isLeaderReachableByNbr_simNbr,
   by simpa using (observabilityRank_collectiveSysA 10 35 50 35 simW₀
       isLeaderReachableByNbr_simNbr),
   by simpa using (observabilityRank_discreteSysF simDeltaT 10 35 50 35 simW₀
       isLeaderReachableByNbr_simNbr)⟩

end CooperativeGraphAndMatrices

section WaypointsAndSafety

/-- Concrete two-segment 3D rigid-body displacement waypoints `(0,0,0) → (10,0,0) → (10,10,5)`. -/
noncomputable def simDisplWaypoints : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![10, 0, 0]
  | 2 => WithLp.toLp 2 ![10, 10, 5]

/-- Convex obstacle-free flight corridor `{r ∈ ℝ³ | 0 ≤ r 0 ∧ r 0 ≤ 22 ∧ 0 ≤ r 1 ∧ r 1 ≤ 22}`
containing all 8 quadcopters along the two translation segments. -/
def simCorridorSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | 0 ≤ r 0 ∧ r 0 ≤ 22 ∧ 0 ≤ r 1 ∧ r 1 ≤ 22}

/-- Disjoint convex obstacle block `{r ∈ ℝ³ | 23 ≤ r 0}` separated by `1 > simDeltaPos` from
`simCorridorSet`. -/
def simObstacleBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | 23 ≤ r 0}

/-- `simCorridorSet` is convex and disjoint from `simObstacleBox`, and contains all waypoints in
`simDisplWaypoints`. -/
theorem simCorridor_convex_and_disjoint :
    Convex ℝ simCorridorSet ∧ Disjoint simCorridorSet simObstacleBox ∧
      ∀ j : Fin 3, simDisplWaypoints j ∈ simCorridorSet := by
  refine ⟨?_, Set.disjoint_left.mpr fun r hr1 hr2 ↦ ?_, fun j ↦ ?_⟩
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx22, hx1, hx122⟩
    rcases hy with ⟨hy0, hy22, hy1, hy122⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · positivity
    · calc a * x 0 + b * y 0 ≤ a * 22 + b * 22 :=
            add_le_add (mul_le_mul_of_nonneg_left hx22 ha) (mul_le_mul_of_nonneg_left hy22 hb)
        _ = 22 := by linear_combination 22 * hab
    · positivity
    · calc a * x 1 + b * y 1 ≤ a * 22 + b * 22 :=
            add_le_add (mul_le_mul_of_nonneg_left hx122 ha) (mul_le_mul_of_nonneg_left hy122 hb)
        _ = 22 := by linear_combination 22 * hab
  · rcases hr1 with ⟨_, hr22, _, _⟩
    dsimp only [simObstacleBox, Set.mem_ofPred_eq] at hr2
    linarith
  · fin_cases j <;> norm_num [simCorridorSet, simDisplWaypoints]

private lemma simRefPlanar_bounds (a : AgentIdx 5) :
    0 ≤ simRefPlanar a 0 ∧ simRefPlanar a 0 ≤ 12 ∧
      0 ≤ simRefPlanar a 1 ∧ simRefPlanar a 1 ≤ 12 := by
  rcases a with j | i
  · fin_cases j <;> norm_num [simRefPlanar, simLeaders]
  · fin_cases i <;> norm_num [simRefPlanar, simFollowers]

private lemma simDisplWaypoints_seg_bounds {j : Fin 2} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ segment ℝ (simDisplWaypoints j.castSucc) (simDisplWaypoints j.succ)) :
    0 ≤ w 0 ∧ w 0 ≤ 10 ∧ 0 ≤ w 1 ∧ w 1 ≤ 10 := by
  have hconv : Convex ℝ {r : EuclideanSpace ℝ (Fin 3) |
      0 ≤ r 0 ∧ r 0 ≤ 10 ∧ 0 ≤ r 1 ∧ r 1 ≤ 10} := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx10, hx1, hx110⟩
    rcases hy with ⟨hy0, hy10, hy1, hy110⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · positivity
    · calc a * x 0 + b * y 0 ≤ a * 10 + b * 10 :=
            add_le_add (mul_le_mul_of_nonneg_left hx10 ha) (mul_le_mul_of_nonneg_left hy10 hb)
        _ = 10 := by linear_combination 10 * hab
    · positivity
    · calc a * x 1 + b * y 1 ≤ a * 10 + b * 10 :=
            add_le_add (mul_le_mul_of_nonneg_left hx110 ha) (mul_le_mul_of_nonneg_left hy110 hb)
        _ = 10 := by linear_combination 10 * hab
  have hmem : ∀ k : Fin 3, simDisplWaypoints k ∈
      {r : EuclideanSpace ℝ (Fin 3) | 0 ≤ r 0 ∧ r 0 ≤ 10 ∧ 0 ≤ r 1 ∧ r 1 ≤ 10} := by
    intro k; fin_cases k <;> simp [simDisplWaypoints]
  exact hconv.segment_subset (hmem j.castSucc) (hmem j.succ) hw

/-- Positive segment lengths and linear time allocation for `simDisplWaypoints`. -/
theorem simDisplWaypoints_lengths_and_times :
    segmentLength simDisplWaypoints 0 = 10 ∧
      0 < segmentLength simDisplWaypoints 1 ∧
      0 < totalPathLength simDisplWaypoints ∧
      (∀ j : Fin 2, 0 < linearSegmentTime simDisplWaypoints simOptTime j) ∧
      linearSegmentTime simDisplWaypoints simOptTime 0 +
        linearSegmentTime simDisplWaypoints simOptTime 1 = simOptTime := by
  have h0 : segmentLength simDisplWaypoints 0 = 10 := by
    rw [segmentLength_apply, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    norm_num [simDisplWaypoints, Real.dist_eq]
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 0 < segmentLength simDisplWaypoints 1 := by
    rw [segmentLength_apply, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_pos]
    norm_num [simDisplWaypoints, Real.dist_eq]
  have hD : 0 < totalPathLength simDisplWaypoints :=
    totalPathLength_pos_of_segmentLength_pos (by rw [h0]; norm_num)
  refine ⟨h0, h1, hD, fun j ↦ ?_, ?_⟩
  · fin_cases j <;> dsimp
    · exact linearSegmentTime_pos (by rw [h0]; norm_num) (by norm_num [simOptTime])
    · exact linearSegmentTime_pos h1 (by norm_num [simOptTime])
  · simpa only [Fin.sum_univ_two] using sum_linearSegmentTime_eq hD simOptTime

/-- Entire piecewise-quintic displacement trajectory lies in the obstacle-free corridor union
`⋃ j, segment ℝ (simDisplWaypoints j.castSucc) (simDisplWaypoints j.succ)` and avoids
`simObstacleBox`. -/
theorem simDisplWaypoints_traj_safe (t : ℝ) :
    let T_seg := linearSegmentTime simDisplWaypoints simOptTime
    piecewiseQuinticTraj simDisplWaypoints T_seg t ∈ simCorridorSet ∧
      piecewiseQuinticTraj simDisplWaypoints T_seg t ∉ simObstacleBox := by
  intro T_seg
  have hmem := piecewiseQuinticTraj_mem_iUnion_segment (n := 2) (by omega) simDisplWaypoints
    simDisplWaypoints_lengths_and_times.2.2.2.1 t
  rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
  have hc := simCorridor_convex_and_disjoint
  have hseg : segment ℝ (simDisplWaypoints j.castSucc) (simDisplWaypoints j.succ) ⊆
      simCorridorSet :=
    hc.1.segment_subset (hc.2.2 j.castSucc) (hc.2.2 j.succ)
  exact ⟨hseg hj, Set.disjoint_left.mp hc.2.1 (hseg hj)⟩

/-- Desired 3D position trajectory of all `8` quadcopters under homogeneous translation along
`simDisplWaypoints` with duration `simOptTime = 640`. -/
noncomputable def simDesiredPos (a : AgentIdx 5) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  homogeneousDeform (fun _ _ ↦ 1)
    (piecewiseQuinticTraj simDisplWaypoints (linearSegmentTime simDisplWaypoints simOptTime)) 0 t
    (embedXY (simRefPlanar a))

private lemma simDesiredPos_eq_add (a : AgentIdx 5) (t : ℝ) :
    let T_seg := linearSegmentTime simDisplWaypoints simOptTime
    simDesiredPos a t =
      embedXY (simRefPlanar a) + piecewiseQuinticTraj simDisplWaypoints T_seg t := by
  intro T_seg
  have hd0 : piecewiseQuinticTraj simDisplWaypoints T_seg 0 = 0 := by
    have hst : segmentStartTime T_seg 0 = 0 := segmentStartTime_zero T_seg
    rw [piecewiseQuinticTraj_eq_on_segment simDisplWaypoints
      simDisplWaypoints_lengths_and_times.2.2.2.1 (j := 0)
      ⟨hst.le, by rw [hst, zero_add]; exact (simDisplWaypoints_lengths_and_times.2.2.2.1 0).le⟩,
      hst, sub_zero, quinticSegmentTraj_zero]
    ext c; fin_cases c <;> simp [simDisplWaypoints]
  rw [simDesiredPos, homogeneousDeform_def, Matrix.one_mulVec, hd0, sub_zero]

/-- Teamwide corridor containment and obstacle avoidance along `simDesiredPos`: every one of the
`8` quadcopters stays inside `simCorridorSet` and outside `simObstacleBox` for all `t : ℝ`. -/
theorem simDesiredPos_traj_safe (a : AgentIdx 5) (t : ℝ) :
    simDesiredPos a t ∈ simCorridorSet ∧ simDesiredPos a t ∉ simObstacleBox := by
  let T_seg := linearSegmentTime simDisplWaypoints simOptTime
  have hmem := piecewiseQuinticTraj_mem_iUnion_segment (n := 2) (by omega) simDisplWaypoints
    simDisplWaypoints_lengths_and_times.2.2.2.1 t
  rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
  have hdb := simDisplWaypoints_seg_bounds hj
  have hrb := simRefPlanar_bounds a
  have hx0 : (embedXY (simRefPlanar a)).ofLp 0 = (simRefPlanar a).ofLp 0 := by
    simp [embedXY_apply]
  have hx1 : (embedXY (simRefPlanar a)).ofLp 1 = (simRefPlanar a).ofLp 1 := by
    simp [embedXY_apply]
  have hcor : simDesiredPos a t ∈ simCorridorSet := by
    rw [simDesiredPos_eq_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, hx0, hx1]
    · linarith
    · linarith
    · linarith
    · linarith
  exact ⟨hcor, Set.disjoint_left.mp simCorridor_convex_and_disjoint.2.1 hcor⟩

private lemma not_mem_simObstacleBox_of_corridor_track
    {r r_d : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hTrack : SatisfiesTrackingSafety r r_d simDeltaPos 0)
    (hcor : ∀ a : AgentIdx 5, ∀ t ≥ (0 : ℝ), r_d a t ∈ simCorridorSet) :
    ∀ a : AgentIdx 5, ∀ t ≥ (0 : ℝ), r a t ∉ simObstacleBox := by
  intro a t ht hobs
  have hnorm := (satisfiesTrackingSafety_iff r r_d simDeltaPos 0).mp hTrack a t ht
  have h0 : |r a t 0 - r_d a t 0| ≤ ‖r a t - r_d a t‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r a t - r_d a t) 0
  have hlt : r a t 0 - r_d a t 0 < 0.5 := by
    have := (abs_lt.mp (h0.trans_lt hnorm)).2
    simpa [simDeltaPos] using this
  have h22 : r_d a t 0 ≤ 22 := (hcor a t ht).2.1
  have h23 : 23 ≤ r a t 0 := hobs
  linarith

/-- Actual closed-loop teamwide obstacle avoidance for `simDesiredPos`: any trajectory tracking
`simDesiredPos` within `simDeltaPos = 0.5` keeps all `8` quadcopters outside `simObstacleBox`
for all `t ≥ 0`. -/
theorem simDesiredPos_actual_avoid_obstacle
    {r : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hTrack : SatisfiesTrackingSafety r simDesiredPos simDeltaPos 0) :
    ∀ a : AgentIdx 5, ∀ t ≥ (0 : ℝ), r a t ∉ simObstacleBox :=
  not_mem_simObstacleBox_of_corridor_track hTrack fun a t _ ↦ (simDesiredPos_traj_safe a t).1

/-- `simDesiredPos` agrees with `followerDesiredPos simW₀` and keeps every follower inside the
3D convex hull of the three leaders at all times `t`. -/
theorem simDesiredPos_follower_and_hull (i : Fin 5) (t : ℝ) :
    followerDesiredPos (fun a b ↦ simW₀ a b) (fun j s ↦ simDesiredPos (Sum.inl j) s) i t =
        simDesiredPos (Sum.inr i) t ∧
      simDesiredPos (Sum.inr i) t ∈
        convexHull ℝ (Set.range fun j : Fin 3 ↦ simDesiredPos (Sum.inl j) t) := by
  have hfd :
      followerDesiredPos (fun a b ↦ simW₀ a b) (fun j s ↦ simDesiredPos (Sum.inl j) s) i t =
        simDesiredPos (Sum.inr i) t :=
    followerDesiredPos_eq_homogeneousDeform (rL₀ := simLeaders) (rF₀ := simFollowers)
      (fun _ ↦ rfl) affineIndependent_simLeaders (by ext j; rw [simW₀_def,
        barycentricWeightSubmatrix_apply])
  refine ⟨hfd, ?_⟩
  rw [← hfd]
  exact followerDesiredPos_mem_convexHull
    (fun j ↦ by
      rw [simW₀_def, barycentricWeightSubmatrix_apply]
      exact (barycentricWeights_simFollowers_pos i j).le)
    (sum_barycentricWeightSubmatrix_row affineIndependent_simLeaders simFollowers i)

/-- Uniform desired separation `2 * simDeltaPos = 1 ≤ dist (simDesiredPos i t) (simDesiredPos k t)`
for all distinct agents and all times `t ≥ 0`. -/
theorem simDesiredPos_sep {t : ℝ} (ht : 0 ≤ t) {i k : AgentIdx 5} (hik : i ≠ k) :
    2 * simDeltaPos ≤ dist (simDesiredPos i t) (simDesiredPos k t) := by
  have h := desiredDist_ge_of_homogeneousDeform_lowerBound (m := 5)
    (Q := fun _ _ ↦ 1)
    (d := piecewiseQuinticTraj simDisplWaypoints (linearSegmentTime simDisplWaypoints simOptTime))
    (t₀ := 0) (t := t) (c := 1) (δ := simDeltaPos) (r₀ := fun a ↦ embedXY (simRefPlanar a))
    (i := i) (k := k) ht (fun _ _ v ↦ by simp [Matrix.one_mulVec])
    (by norm_num [simDeltaPos]; exact simRefPlanar_dist_ge_one hik)
  simpa [simDesiredPos] using h

/-- Collision avoidance for any actual 8-agent trajectory `r` satisfying tracking safety
`SatisfiesTrackingSafety r simDesiredPos simDeltaPos 0` (`δ = 0.5`). -/
theorem simDesiredPos_collisionFree {r : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hTrack : SatisfiesTrackingSafety r simDesiredPos simDeltaPos 0) :
    ∀ t ≥ (0 : ℝ), ∀ i k : AgentIdx 5, i ≠ k → r i t ≠ r k t :=
  collisionFree_of_satisfiesTrackingSafety hTrack fun _ ht _ _ hik ↦ simDesiredPos_sep ht hik

end WaypointsAndSafety

private lemma simClampedDesiredPos_traj_safe {T_j : ℝ} (hT : 0 < T_j) (a : AgentIdx 5) (t : ℝ) :
    let Γ₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ embedXY (simLeaders j) + simDisplWaypoints 0
    let Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ embedXY (simLeaders j) + simDisplWaypoints 1
    clampedQuinticDesiredPos simW₀ Γ₀ Γ₁ T_j a t ∈ simCorridorSet := by
  dsimp only
  rw [clampedQuinticDesiredPos_eq_homogeneousDeform affineIndependent_simLeaders simW₀_def
    (simDisplWaypoints 0) (simDisplWaypoints 1) T_j a t]
  let d : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ quinticSegmentTraj (simDisplWaypoints 0) (simDisplWaypoints 1) T_j (max 0 (min s T_j))
  have hd0 : d 0 = simDisplWaypoints 0 := by
    dsimp [d]
    rw [max_eq_left (min_le_left 0 T_j), quinticSegmentTraj_zero]
  have hhom : homogeneousDeform (fun _ _ ↦ 1) d 0 t
      (embedXY (Sum.elim simLeaders simFollowers a) + simDisplWaypoints 0) =
      embedXY (simRefPlanar a) + d t := by
    rw [homogeneousDeform_def, Matrix.one_mulVec, hd0]
    ext c; simp [simRefPlanar]
  have hmem : d t ∈
      segment ℝ (simDisplWaypoints (0 : Fin 2).castSucc) (simDisplWaypoints (0 : Fin 2).succ) :=
    quinticSegmentTraj_mem_segment _ _ hT
      ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hdb := simDisplWaypoints_seg_bounds hmem
  have hrb := simRefPlanar_bounds a
  have hx0 : (embedXY (simRefPlanar a)).ofLp 0 = (simRefPlanar a).ofLp 0 := by
    simp [embedXY_apply]
  have hx1 : (embedXY (simRefPlanar a)).ofLp 1 = (simRefPlanar a).ofLp 1 := by
    simp [embedXY_apply]
  rw [hhom]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, hx0, hx1]
  · linarith
  · linarith
  · linarith
  · linarith

section EndToEndWitness

/-- **End-to-end 8-quadcopter simulation witness (Section 6)**: jointly instantiates every
section of `arXiv:2111.05821v1` on the 8-agent system (`m = 5`), `standardQuadcopter`
(Table 1), `K = (10, 35, 50, 35)`, `Δt = 0.01`, `Q = R = 0.01 • 1`, `δ = 0.5`,
`ω_r^max = 750`, and Section 6's reported travel time `simOptTime = 640`:
1. Cooperative localization digraph (`simDigraph`), agent 4 observing `{1, 5, 7}`, and leader
   reachability.
2. Positive barycentric weights `simW₀` (`≠ 0`), convex-hull containment of `simDesiredPos`,
   and teamwide corridor containment avoiding `simObstacleBox` (including tracking-radius margin
   for closed-loop actual trajectories).
3. Quartic Routh–Hurwitz stability of `collectiveSysA` and full observability rank `96` of both
   continuous and Euler-discretized dynamics.
4. Existence of a well-posed `[Nontrivial]` Gaussian probability space realizing the discrete Kalman
   filter with `L²(P)` states, zero-mean unbiased estimates/innovations, exact covariance tracking,
   and `PosDef` covariances at every step.
5. Physical `standardQuadcopter` hover-margin rotor safety (`0 < ω_j ≤ 750`), invertible
   3D feedback-linearization decoupling at hover (`thrust = m * g`), `O(T_j⁻⁴)` safe-time
   collision-free coordination threshold `T₀` together with an inhabited Duhamel Carathéodory
   closed-loop trajectory witness tracking `clampedQuinticDesiredPos simW₀ Γ₀ Γ₁ T₀` (matching
   the ODE forcing `quinticLeaderS₄ Γ₀ Γ₁ T₀`, corridor containment, and obstacle avoidance), and
   `Optimization.bisectionIter` convergence on the formal combined safety predicate
   `IsFormalTimeSafe`. -/
theorem sim_end_to_end_witness :
    let m₀ : Fin 4 × (Fin 3 × AgentIdx 5) → ℝ := fun _ ↦ 1
    let P₀ : Matrix _ _ ℝ := (0.01 : ℝ) • (1 : Matrix (Fin 4 × (Fin 3 × AgentIdx 5)) _ ℝ)
    let Q : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let R : ℕ → Matrix _ _ ℝ := fun _ ↦ (0.01 : ℝ) • 1
    let u : ℕ → Fin 4 × (Fin 3 × Fin 3) → ℝ := fun _ _ ↦ 1
    let p := standardQuadcopter
    let xHov := mkState14 0 0 0 0 (p.m * p.g) 0
    let Γ₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ embedXY (simLeaders j) + simDisplWaypoints 0
    let Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ embedXY (simLeaders j) + simDisplWaypoints 1
    let safe := IsFormalTimeSafe 10 35 50 35 simW₀ Γ₀ Γ₁ simDeltaPos p simOmegaMax
    IsCooperativeLocalizationGraph simDigraph ∧
      IsFollowerInNeighborMap simDigraph simNbr ∧
      simNbr 0 = ![Sum.inl 0, Sum.inr 1, Sum.inr 3] ∧
      IsLeaderReachableByNbr simNbr ∧
      AffineIndependent ℝ simLeaders ∧
      simW₀ ≠ 0 ∧
      (∀ i : Fin 5, ∀ j : Fin 3, 0 < barycentricWeights simLeaders (simFollowers i) j) ∧
      (∀ i : Fin 5, ∀ t : ℝ,
        simDesiredPos (Sum.inr i) t ∈
          convexHull ℝ (Set.range fun j : Fin 3 ↦ simDesiredPos (Sum.inl j) t)) ∧
      (∀ t : ℝ,
        piecewiseQuinticTraj simDisplWaypoints
            (linearSegmentTime simDisplWaypoints simOptTime) t ∈ simCorridorSet ∧
          piecewiseQuinticTraj simDisplWaypoints
            (linearSegmentTime simDisplWaypoints simOptTime) t ∉ simObstacleBox) ∧
      (∀ a : AgentIdx 5, ∀ t : ℝ,
        simDesiredPos a t ∈ simCorridorSet ∧ simDesiredPos a t ∉ simObstacleBox) ∧
      (∀ r : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3),
        SatisfiesTrackingSafety r simDesiredPos simDeltaPos 0 →
        (∀ a : AgentIdx 5, ∀ t ≥ (0 : ℝ), r a t ∉ simObstacleBox) ∧
          (∀ t ≥ (0 : ℝ), ∀ i k : AgentIdx 5, i ≠ k → r i t ≠ r k t)) ∧
      (collectiveSysA 10 35 50 35 simW₀).IsHurwitzStable ∧
      Matrix.observabilityRank (collectiveSysA 10 35 50 35 simW₀) (measMatrixC simNbr) = 96 ∧
      Matrix.observabilityRank (discreteSysF simDeltaT 10 35 50 35 simW₀)
        (measMatrixC simNbr) = 96 ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (x₀ : Ω → Fin 4 × (Fin 3 × AgentIdx 5) → ℝ)
        (η : ℕ → Ω → Fin 4 × (Fin 3 × AgentIdx 5) → ℝ)
        (ν : ℕ → Ω → Fin 4 × (Fin 3 × MeasRowIdx 5) → ℝ),
        IsWellPosedStateSpaceCov P₀ Q R ∧ IsGaussianRealization m₀ P₀ Q R P x₀ η ν ∧
        (∀ k, vecMean P (mqsStateEstError P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R m₀ u
          x₀ η ν k) = 0) ∧
        (∀ k, vecCov P (mqsStateEstError P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R m₀ u
          x₀ η ν k) = mqsFilteredCov P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R k) ∧
        (∀ k, vecMean P (fun ω ↦ mqsSeqInnovation P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R
          m₀ u (fun j ↦ mqsMeasurementSeq simDeltaT 10 35 50 35 simW₀ simNbr u x₀ η ν j ω)
          k) = 0) ∧
        (∀ k, (mqsFilteredCov P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R k).PosDef ∧
          (mqsPredictedCov P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R k).PosDef ∧
          (mqsInnovCov P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R k).PosDef)) ∧
      (p.IsPhysical ∧ IsUnit (firstThreeCols (matrixO1 0 0 0 (p.m * p.g) *
        matrixO3Repaired p 0 0)) ∧ IsUnit (decoupling3x3 p xHov)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (p_t τφ τθ τψ : ℝ),
        |p_t - p.m * p.g| < ε → |τφ| < ε → |τθ| < ε → |τψ| < ε →
        let ωSq := rotorMixingMatrixInv p.b p.l p.k *ᵥ ![p_t, τφ, τθ, τψ]
        ∀ j : Fin 4, 0 < ωSq j ∧ 0 < Real.sqrt (ωSq j) ∧ Real.sqrt (ωSq j) ≤ simOmegaMax) ∧
      (∃ T₀ : ℝ, 0 < T₀ ∧
        (∀ T_j ≥ T₀,
          let r_d := clampedQuinticDesiredPos simW₀ Γ₀ Γ₁ T_j
          ∀ (r : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3))
            (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx 5) → ℝ),
            (∀ t ≥ 0, ∀ a : AgentIdx 5, ∀ c : Fin 3, r a t c - r_d a t c = E_jet t (0, (c, a))) →
            E_jet 0 = 0 →
            ODE.IsLinearCaratheodorySolFrom
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA 10 35 50 35 simW₀))
              (Set.indicator (Icc 0 T_j) fun s ↦
                -(WithLp.toLp 2 (errorForcingVec simW₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
              0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
            (∀ t ≥ 0, ∀ i k : AgentIdx 5, i ≠ k → 2 * simDeltaPos ≤ dist (r_d i t) (r_d k t)) →
            SatisfiesTrackingSafety r r_d simDeltaPos 0 ∧
              ∀ t ≥ 0, ∀ i k : AgentIdx 5, i ≠ k → r i t ≠ r k t) ∧
        (∃ (r : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3))
          (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx 5) → ℝ),
          let r_d := clampedQuinticDesiredPos simW₀ Γ₀ Γ₁ T₀
          (∀ t ≥ 0, ∀ a : AgentIdx 5, ∀ c : Fin 3, r a t c - r_d a t c = E_jet t (0, (c, a))) ∧
          E_jet 0 = 0 ∧
          ODE.IsLinearCaratheodorySolFrom
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA 10 35 50 35 simW₀))
            (Set.indicator (Icc 0 T₀) fun s ↦
              -(WithLp.toLp 2 (errorForcingVec simW₀ (quinticLeaderS₄ Γ₀ Γ₁ T₀ s))))
            0 (fun s ↦ WithLp.toLp 2 (E_jet s)) ∧
          (∀ t ≥ 0, ∀ i k : AgentIdx 5, i ≠ k → 2 * simDeltaPos ≤ dist (r_d i t) (r_d k t)) ∧
          (∀ a : AgentIdx 5, ∀ t : ℝ, r_d a t ∈ simCorridorSet ∧ r_d a t ∉ simObstacleBox) ∧
          SatisfiesTrackingSafety r r_d simDeltaPos 0 ∧
          (∀ a : AgentIdx 5, ∀ t ≥ (0 : ℝ), r a t ∉ simObstacleBox) ∧
          ∀ t ≥ 0, ∀ i k : AgentIdx 5, i ≠ k → r i t ≠ r k t)) ∧
      (∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ¬ safe lo ∧ safe hi ∧
        let T_star := ⨆ k : ℕ, (Optimization.bisectionIter safe lo hi k).1
        T_star ∈ Icc lo hi ∧
          Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).1) atTop (𝓝 T_star) ∧
          Tendsto (fun k ↦ (Optimization.bisectionIter safe lo hi k).2) atTop (𝓝 T_star) ∧
          T_star = sInf {t ∈ Icc lo hi | safe t} ∧
          ∀ T ∈ Ioc T_star hi, safe T) := by
  intro m₀ P₀ Q R u p xHov Γ₀ Γ₁ safe
  have hCov : IsWellPosedStateSpaceCov P₀ Q R :=
    ⟨Matrix.PosSemidef.one.smul (by norm_num), fun _ ↦ Matrix.PosSemidef.one.smul (by norm_num),
      fun _ ↦ Matrix.PosDef.one.smul (by norm_num)⟩
  obtain ⟨Ω, mΩ, hNontriv, P, hP, x₀, η, ν, hGauss⟩ :=
    exists_isGaussianRealization_of_isWellPosedStateSpaceCov m₀ P₀ Q R hCov
  have hSO := hGauss.isSecondOrderRealization hCov
  have hFiltPosDef : ∀ k,
      (mqsFilteredCov P₀ simDeltaT 10 35 50 35 simW₀ simNbr Q R k).PosDef := fun k ↦ by
    cases k with
    | zero =>
      simpa [mqsFilteredCov_zero] using
        Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 0.01)
    | succ k =>
      exact posDef_mqsFilteredCov_succ_of_posDef_predictedCov simDeltaT 10 35 50 35 simW₀ simNbr
        hCov (posDef_mqsPredictedCov_of_posDef_noise simDeltaT 10 35 50 35 simW₀ simNbr hCov
          (Matrix.PosDef.one.smul (by norm_num)))
  have hmg : p.m * p.g ≠ 0 :=
    mul_ne_zero isPhysical_standardQuadcopter.m_ne_zero
      isPhysical_standardQuadcopter.g_ne_zero
  have hxHov12 : xHov 12 ≠ 0 := by
    have h12 : xHov 12 = p.m * p.g := mkState14_twelve 0 0 0 0 (p.m * p.g) 0
    rwa [h12]
  have hxHov7 : Real.cos (xHov 7) ≠ 0 := by
    have h7 : xHov 7 = 0 := mkState14_euler 0 0 0 0 (p.m * p.g) 0 1
    simp [h7]
  have hDec : IsUnit (firstThreeCols (matrixO1 0 0 0 (p.m * p.g) * matrixO3Repaired p 0 0)) :=
    isUnit_firstThreeCols_O1_mul_O3Repaired isPhysical_standardQuadcopter
      (by norm_num) hmg
  have hDec3 : IsUnit (decoupling3x3 p xHov) :=
    isUnit_decoupling3x3 isPhysical_standardQuadcopter xHov hxHov7 hxHov12
  obtain ⟨ε, hε, hrot⟩ := exists_rotorSpeedSafety_near_hover isPhysical_standardQuadcopter
    hoverRotorSpeed_lt_750_standard.2
  have hRH : 0 < (10 : ℝ) ∧ 0 < (50 : ℝ) ∧ 0 < (35 : ℝ) ∧
      (10 : ℝ) ^ 2 * 35 < (10 * 35 - 50) * 50 := by norm_num
  obtain ⟨T₀, hT₀, hcol⟩ := exists_collisionFree_of_sufficient_time (δ := simDeltaPos) simW₀
    Γ₀ Γ₁ hRH (by norm_num [simDeltaPos])
  let g₀ : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx 5)) := fun s ↦
    -(WithLp.toLp 2 (errorForcingVec simW₀ (quinticLeaderS₄ Γ₀ Γ₁ T₀ s)))
  have hg₀_cont : Continuous g₀ := (continuous_toLp_errorForcing_quintic simW₀ Γ₀ Γ₁ T₀).neg
  obtain ⟨hx0, hx_sol⟩ := duhamelCutoffSol
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA 10 35 50 35 simW₀)) hg₀_cont hT₀
  set E_wit : ℝ → Fin 4 × (Fin 3 × AgentIdx 5) → ℝ := fun t i ↦
    (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA 10 35 50 35 simW₀))
      (if t ≤ T₀ then ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA 10 35 50 35 simW₀))
          (g₀ s)
       else ∫ s in (0 : ℝ)..T₀,
        NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA 10 35 50 35 simW₀))
          (g₀ s))).ofLp i
  set r_d_wit : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    clampedQuinticDesiredPos simW₀ Γ₀ Γ₁ T₀
  set r_wit : AgentIdx 5 → ℝ → EuclideanSpace ℝ (Fin 3) := fun a t ↦
    r_d_wit a t + WithLp.toLp 2 (fun c ↦ E_wit t (0, (c, a)))
  have hdiff_wit : ∀ t ≥ 0, ∀ a : AgentIdx 5, ∀ c : Fin 3,
      r_wit a t c - r_d_wit a t c = E_wit t (0, (c, a)) := fun t _ a c ↦ by
    simp [r_wit]
  have hE0_wit : E_wit 0 = 0 := by ext i; simpa [E_wit] using congrFun (congrArg WithLp.ofLp hx0) i
  have hsep_wit : ∀ t ≥ (0 : ℝ), ∀ i k : AgentIdx 5, i ≠ k →
      2 * simDeltaPos ≤ dist (r_d_wit i t) (r_d_wit k t) := fun t _ _ _ hik ↦
    clampedQuinticDesiredPos_dist_ge affineIndependent_simLeaders simW₀_def
      (simDisplWaypoints 0) (simDisplWaypoints 1) T₀
      (fun _ _ hik' ↦ by norm_num [simDeltaPos]; exact simRefPlanar_dist_ge_one hik') t hik
  have hcol_wit := hcol T₀ le_rfl r_wit E_wit hdiff_wit hE0_wit hx_sol hsep_wit
  have hclamped_safe : ∀ a : AgentIdx 5, ∀ t : ℝ,
      r_d_wit a t ∈ simCorridorSet ∧ r_d_wit a t ∉ simObstacleBox := fun a t ↦
    let hc := simClampedDesiredPos_traj_safe hT₀ a t
    ⟨hc, Set.disjoint_left.mp simCorridor_convex_and_disjoint.2.1 hc⟩
  have hr_wit_avoid : ∀ a : AgentIdx 5, ∀ t ≥ (0 : ℝ), r_wit a t ∉ simObstacleBox :=
    not_mem_simObstacleBox_of_corridor_track hcol_wit.1 fun a t _ ↦ (hclamped_safe a t).1
  have hdist0 : dist (Γ₀ 0) (Γ₁ 0) = 10 := by
    simpa [Γ₀, Γ₁, dist_add_left, segmentLength_apply] using
      simDisplWaypoints_lengths_and_times.1
  have hdisp : ∃ j₀ : Fin 3, simDeltaPos < 9 * dist (Γ₀ j₀) (Γ₁ j₀) :=
    ⟨0, by rw [hdist0]; norm_num [simDeltaPos]⟩
  have hbis := exists_bisection_formalTimeSafe simW₀ Γ₀ Γ₁ standardQuadcopter hRH
    (by norm_num [simDeltaPos]) hdisp isPhysical_standardQuadcopter
    hoverRotorSpeed_lt_750_standard.2
  refine ⟨isCooperativeLocalizationGraph_simDigraph, isFollowerInNeighborMap_simNbr,
    simNbr_zero_eq, isLeaderReachableByNbr_simNbr, affineIndependent_simLeaders, simW₀_ne_zero,
    barycentricWeights_simFollowers_pos, fun i t ↦ (simDesiredPos_follower_and_hull i t).2,
    simDisplWaypoints_traj_safe, simDesiredPos_traj_safe,
    fun r hTrack ↦ ⟨simDesiredPos_actual_avoid_obstacle hTrack, simDesiredPos_collisionFree hTrack⟩,
    isHurwitzStable_simSysA, observabilityRank_simDiscreteSysF.2.2.1,
    observabilityRank_simDiscreteSysF.2.2.2,
    ⟨Ω, mΩ, hNontriv, P, hP, x₀, η, ν, hCov, hGauss,
      vecMean_mqsStateEstError_eq_zero simDeltaT 10 35 50 35 simW₀ simNbr u hCov hSO,
      vecCov_mqsStateEstError_eq_mqsFilteredCov simDeltaT 10 35 50 35 simW₀ simNbr u hCov hSO,
      vecMean_mqsSeqInnovation_eq_zero simDeltaT 10 35 50 35 simW₀ simNbr u hCov hSO,
      fun k ↦ ⟨hFiltPosDef k,
        posDef_mqsPredictedCov_of_posDef_noise simDeltaT 10 35 50 35 simW₀ simNbr hCov
          (Matrix.PosDef.one.smul (by norm_num)),
        posDef_mqsInnovCov simDeltaT 10 35 50 35 simW₀ simNbr hCov k⟩⟩,
    ⟨isPhysical_standardQuadcopter, hDec, hDec3⟩,
    ⟨ε, hε, fun p_t τφ τθ τψ hp hφ hθ hψ ↦ (hrot p_t τφ τθ τψ hp hφ hθ hψ).1⟩,
    ⟨T₀, hT₀, hcol,
      ⟨r_wit, E_wit, hdiff_wit, hE0_wit, hx_sol, hsep_wit, hclamped_safe,
        hcol_wit.1, hr_wit_avoid, hcol_wit.2⟩⟩,
    hbis⟩

end EndToEndWitness

attribute [nolint defsWithUnderscore] simLeaders simFollowers simRefPlanar simW₀ simNbr simDigraph
  simDeltaT simNoiseStd simDeltaPos simOmegaMax simOptTime simDisplWaypoints simCorridorSet
  simObstacleBox simDesiredPos

end Papers.arxiv_2111_05821
