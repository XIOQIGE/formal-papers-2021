module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Papers.arxiv_2105_00179.VaisalaHelpers
public import Papers.arxiv_2105_00179.Defs
import Papers.arxiv_2105_00179.QRAndBenchmark

/-!
# Väisälä's Stability Theorem on Compact Euclidean Domains

This module proves Väisälä's Hyers–Ulam stability theorem for `ε`-isometries on compact subsets
of `EuclideanSpace ℝ (Fin n)` (Section 6, Theorem 6.1, `main.tex:1967`), deduces both pointwise
global and uniform domain-restricted stability corollaries (`HasIsometryHyersUlamStabilityOn`),
and instantiates the hypotheses on closed Euclidean balls `Metric.closedBall 0 d`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_00179

/-! ### 1. Väisälä's stability theorem and Hyers–Ulam corollaries -/

section VaisalaTheorem

/-- **Väisälä's stability theorem** (uniform Hyers–Ulam form): let `D` be a compact subset of
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) admitting a maximal sequence `u` of length `n` and a constant
`K ≥ 1` such that `‖u k.succ - u 0‖ ≤ K * h_k` for all `1 ≤ k < n` and
`D \ {u_1, ..., u_n} ⊆ closedBall (u 0) (K * h_{n-1})`. Then there exists `K_star > 0` (depending
only on `n`, `D`, `u`, and `K`) such that every `ε`-isometry `f : D → EuclideanSpace ℝ (Fin n)` is
within `K_star * ε` of a global Euclidean isometry
`U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
theorem vaisala_hyers_ulam_stability {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsCompact D)
    {u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (hu : IsMaximalSequenceIn n D u)
    {K : ℝ} (hK : 1 ≤ K)
    (hi : ∀ k : Fin n, 1 ≤ (k : ℕ) →
      ‖u k.succ - u 0‖ ≤ K * maximalSeqStepDist n u k)
    (hii : D \ (Set.range fun k : Fin n ↦ u k.succ) ⊆
      Metric.closedBall (u 0)
        (K * maximalSeqStepDist n u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    ∃ K_star > 0, ∀ ε ≥ 0, ∀ f : D → EuclideanSpace ℝ (Fin n),
      Metric.IsRoughIsometricEmbedding ε f →
      ∃ U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ K_star * ε := by
  obtain ⟨R₀, hR₀⟩ := hD.isBounded.subset_closedBall (u 0)
  let R : ℝ := max K R₀
  have hR_one : 1 ≤ R := hK.trans (le_max_left K R₀)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
  have hR_bound : ∀ z ∈ D, ‖z - u 0‖ ≤ R := fun z hz ↦ by
    have hz' := Metric.mem_closedBall.mp (hR₀ hz)
    rw [dist_eq_norm] at hz'
    exact hz'.trans (le_max_right K R₀)
  let k₀ : Fin n := ⟨0, hn⟩
  let p₀ : D := ⟨u 0, hu.mem 0⟩
  rcases eq_or_lt_of_le (maximalSeqStepDist_nonneg u k₀) with h0_zero | h0_pos
  · refine ⟨R, hR_pos, fun ε hε f hf ↦ ?_⟩
    refine ⟨fun z ↦ (z - u 0) + f p₀,
      Isometry.of_dist_eq fun z₁ z₂ ↦ by simp [dist_eq_norm], fun x ↦ ?_⟩
    have hx_eq : x.1 = u 0 := by
      have hinf := hu.infDist_le k₀ x.2
      rw [← h0_zero, prefixAffineSpan_eq_singleton_of_val_eq_zero u rfl,
        AffineSubspace.coe_singleton, Metric.infDist_singleton, dist_le_zero] at hinf
      exact hinf
    have hfx := (isRoughIsometricEmbedding_subtype_iff.mp hf).2 x p₀
    rw [show f x - ((x.1 - u 0) + f p₀) = (f x - f p₀) - (x.1 - u 0) by abel,
      hx_eq, sub_self, sub_zero]
    have hnorm0 : ‖x.1 - u 0‖ = 0 := by simp [hx_eq]
    have hfx_le : ‖f x - f p₀‖ ≤ 1 * ε := by linarith [(abs_sub_le_iff.mp hfx).1]
    exact hfx_le.trans (mul_le_mul_of_nonneg_right hR_one hε)
  · obtain ⟨m, hm_one, hm_le, hm_pos, hm_zero⟩ := exists_stepDist_pos_prefix hn hu h0_pos
    obtain ⟨Q_dom, hQ_dom, hQ_dom_prop⟩ := exists_domain_qr_basis hm_le u hm_pos
    have hv'_upper : ∀ j : Fin n, (j : ℕ) < m →
        ∀ i : Fin n, (j : ℕ) < (i : ℕ) →
          (Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)).ofLp i = 0 :=
      fun j hj ↦ (hQ_dom_prop j hj).1
    have hv'_diag : ∀ j : Fin n, (j : ℕ) < m →
        0 < (Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)).ofLp j :=
      fun j hj ↦ (hQ_dom_prop j hj).2.symm ▸ hm_pos j hj
    have hv'_norm : ∀ j : Fin n, (j : ℕ) < m →
        ‖Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)‖ ≤ R := fun j _ ↦ by
      rw [norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_dom)]
      exact hR_bound (u j.succ) (hu.mem j.succ)
    obtain ⟨C_vert, hC_vert_pos, hC_vert⟩ :=
      exists_vertex_diff_bound hm_le hu hR_pos hR_bound hQ_dom hv'_upper hv'_diag m le_rfl
    let M_all : ℝ := 6 * R + 2 * R * C_vert
    have hM_all_pos : 0 < M_all := by positivity
    obtain ⟨B_all, hB_all_pos, hB_all⟩ :=
      exists_coord_bound_of_inner_bound hm_le hR_pos
        (fun j ↦ Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0))
        hv'_upper hv'_diag hv'_norm m le_rfl hM_all_pos
    let K_star : ℝ := max 3 (max C_vert (((n : ℝ) + 1) * B_all))
    have hK_star_pos : 0 < K_star := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨K_star, hK_star_pos, fun ε hε f hf ↦ ?_⟩
    by_cases hεR : R < ε
    · refine ⟨fun z ↦ (z - u 0) + f p₀,
        Isometry.of_dist_eq fun z₁ z₂ ↦ by simp [dist_eq_norm], fun x ↦ ?_⟩
      have hfx := (isRoughIsometricEmbedding_subtype_iff.mp hf).2 x p₀
      have hxR := hR_bound x.1 x.2
      have h3 : 3 ≤ K_star := le_max_left _ _
      calc ‖f x - ((x.1 - u 0) + f p₀)‖
          = ‖(f x - f p₀) - (x.1 - u 0)‖ := by congr 1; abel
        _ ≤ ‖f x - f p₀‖ + ‖x.1 - u 0‖ := norm_sub_le _ _
        _ ≤ (‖x.1 - u 0‖ + ε) + ‖x.1 - u 0‖ := by linarith [(abs_sub_le_iff.mp hfx).1]
        _ ≤ 3 * ε := by linarith
        _ ≤ K_star * ε := mul_le_mul_of_nonneg_right h3 hε
    · have hε_le_R : ε ≤ R := not_lt.mp hεR
      obtain ⟨Q_cod, hQ_cod, hQ_cod_prop⟩ :=
        exists_codomain_qr (m := m) (fun k ↦ f ⟨u k.succ, hu.mem k.succ⟩ - f p₀)
      let U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun z ↦ Matrix.toEuclideanLin Q_cod (Matrix.toEuclideanLin Q_domᵀ (z - u 0)) + f p₀
      have hU_iso : Isometry U := by
        refine Isometry.of_dist_eq fun z₁ z₂ ↦ ?_
        have hdiff : U z₁ - U z₂ =
            Matrix.toEuclideanLin Q_cod (Matrix.toEuclideanLin Q_domᵀ (z₁ - z₂)) := by
          simp only [U, add_sub_add_right_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
        rw [dist_eq_norm, dist_eq_norm, hdiff,
          norm_toEuclideanLin_of_mem_orthogonalGroup hQ_cod,
          norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_dom)]
      refine ⟨U, hU_iso, fun x ↦ ?_⟩
      have hnorm_rot : ‖f x - U x.1‖ =
          ‖Matrix.toEuclideanLin Q_codᵀ (f x - f p₀) -
            Matrix.toEuclideanLin Q_domᵀ (x.1 - u 0)‖ := by
        rw [← norm_toEuclideanLin_of_mem_orthogonalGroup
          (transpose_mem_orthogonalGroup hQ_cod) (f x - U x.1)]
        congr 1
        have hsub : f x - U x.1 =
            (f x - f p₀) -
              Matrix.toEuclideanLin Q_cod (Matrix.toEuclideanLin Q_domᵀ (x.1 - u 0)) := by
          dsimp [U]
          abel
        rw [hsub, map_sub, toEuclideanLin_transpose_apply_self hQ_cod]
      have hvert_bound : ∀ j : Fin n, (j : ℕ) < m →
          ‖Matrix.toEuclideanLin Q_codᵀ (f ⟨u j.succ, hu.mem j.succ⟩ - f p₀) -
            Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)‖ ≤ C_vert * ε :=
        hC_vert ε hε hε_le_R f hf Q_cod hQ_cod hQ_cod_prop
      rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
      · rcases mem_singleton_or_prefix_of_lt hn hm_one hm_lt hm_zero hi hii x.2 with
          hx_zero | ⟨j, hj_lt, hxj⟩
        · have hxp₀ : x = p₀ := Subtype.ext hx_zero
          rw [hxp₀]
          have hp0_zero : f p₀ - U p₀.1 = 0 := by simp [U, p₀]
          rw [hp0_zero, norm_zero]
          positivity
        · have hxj' : x = ⟨u j.succ, hu.mem j.succ⟩ := Subtype.ext hxj
          rw [hnorm_rot, hxj']
          have hC_le : C_vert ≤ K_star := (le_max_left _ _).trans (le_max_right _ _)
          exact (hvert_bound j hj_lt).trans (mul_le_mul_of_nonneg_right hC_le hε)
      · rw [hnorm_rot]
        let gx' : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q_codᵀ (f x - f p₀)
        let x' : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q_domᵀ (x.1 - u 0)
        have hinner_all : ∀ j : Fin n, (j : ℕ) < m →
            |⟪gx' - x', Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)⟫| ≤ M_all * ε := fun j hj ↦
          rotated_inner_diff_le (hu.mem 0) hR_pos.le hε_le_R hR_bound
            hQ_dom hQ_cod hf x ⟨u j.succ, hu.mem j.succ⟩ (hvert_bound j hj)
        have hcoord_all : ∀ i : Fin n, |(gx' - x').ofLp i| ≤ B_all * ε := fun i ↦
          hB_all (gx' - x') ε hε hinner_all i (hm_eq ▸ i.isLt)
        have hB_le : ((n : ℝ) + 1) * B_all ≤ K_star :=
          (le_max_right _ _).trans (le_max_right _ _)
        calc ‖gx' - x'‖
            ≤ ((n : ℝ) + 1) * (B_all * ε) :=
              norm_le_of_forall_abs_ofLp_le (gx' - x') (by positivity) hcoord_all
          _ = (((n : ℝ) + 1) * B_all) * ε := by ring
          _ ≤ K_star * ε := mul_le_mul_of_nonneg_right hB_le hε

/-- **Weak pointwise corollary** of `vaisala_hyers_ulam_stability` (secondary to
`vaisala_hyers_ulam_stability`, which is the primary uniform formalization of Theorem 6.1):
under the hypotheses of `vaisala_hyers_ulam_stability`, every `ε`-isometry
`f : D → EuclideanSpace ℝ (Fin n)` admits a global Euclidean isometry `U` and a constant
`K_star > 0` such that `‖f x - U x‖ ≤ K_star * ε` for all `x : D`. Note that because
`∃ U, ∃ K_star > 0` appears after `ε` and `f`, this pointwise signature is strictly weaker than
the uniform Hyers–Ulam statement `vaisala_hyers_ulam_stability` (where `K_star` is independent of
`ε` and `f`) and is trivially satisfiable for `ε > 0` on any bounded set. -/
theorem exists_isometry_approx_of_isMaximalSequenceIn {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsCompact D)
    {u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (hu : IsMaximalSequenceIn n D u)
    {K : ℝ} (hK : 1 ≤ K)
    (hi : ∀ k : Fin n, 1 ≤ (k : ℕ) →
      ‖u k.succ - u 0‖ ≤ K * maximalSeqStepDist n u k)
    (hii : D \ (Set.range fun k : Fin n ↦ u k.succ) ⊆
      Metric.closedBall (u 0)
        (K * maximalSeqStepDist n u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∃ K_star > 0, Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ K_star * ε := by
  have hne : Nonempty D := ⟨⟨u 0, hu.mem 0⟩⟩
  obtain ⟨K_star, hK_pos, hstab⟩ := vaisala_hyers_ulam_stability hn hD hu hK hi hii
  obtain ⟨U, hU, hbound⟩ := hstab ε hf.nonneg f hf
  exact ⟨U, K_star, hK_pos, hU, hbound⟩

/-- Domain-restricted corollary of `vaisala_hyers_ulam_stability` producing an isometry
`U : D → EuclideanSpace ℝ (Fin n)` via restriction `U₀ ∘ Subtype.val` of a global Euclidean
isometry `U₀`. -/
theorem exists_restricted_isometry_approx_of_isMaximalSequenceIn {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsCompact D)
    {u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (hu : IsMaximalSequenceIn n D u)
    {K : ℝ} (hK : 1 ≤ K)
    (hi : ∀ k : Fin n, 1 ≤ (k : ℕ) →
      ‖u k.succ - u 0‖ ≤ K * maximalSeqStepDist n u k)
    (hii : D \ (Set.range fun k : Fin n ↦ u k.succ) ⊆
      Metric.closedBall (u 0)
        (K * maximalSeqStepDist n u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    ∃ K_star > 0, ∀ ε ≥ 0, ∀ f : D → EuclideanSpace ℝ (Fin n),
      Metric.IsRoughIsometricEmbedding ε f →
      ∃ U : D → EuclideanSpace ℝ (Fin n),
        Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ K_star * ε := by
  obtain ⟨K_star, hK_pos, hstab⟩ := vaisala_hyers_ulam_stability hn hD hu hK hi hii
  refine ⟨K_star, hK_pos, fun ε hε f hf ↦ ?_⟩
  obtain ⟨U, hU, hbound⟩ := hstab ε hε f hf
  exact ⟨U ∘ Subtype.val, hU.comp isometry_subtype_coe, hbound⟩

/-- Every compact subset `D : Set (EuclideanSpace ℝ (Fin n))` (`1 ≤ n`) satisfying Väisälä's
maximal-sequence hypotheses satisfies
`HasIsometryHyersUlamStabilityOn (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) D`. -/
theorem hasIsometryHyersUlamStabilityOn_of_isMaximalSequenceIn {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsCompact D)
    {u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (hu : IsMaximalSequenceIn n D u)
    {K : ℝ} (hK : 1 ≤ K)
    (hi : ∀ k : Fin n, 1 ≤ (k : ℕ) →
      ‖u k.succ - u 0‖ ≤ K * maximalSeqStepDist n u k)
    (hii : D \ (Set.range fun k : Fin n ↦ u k.succ) ⊆
      Metric.closedBall (u 0)
        (K * maximalSeqStepDist n u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    HasIsometryHyersUlamStabilityOn (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) D := by
  rw [hasIsometryHyersUlamStabilityOn_iff]
  exact exists_restricted_isometry_approx_of_isMaximalSequenceIn hn hD hu hK hi hii

end VaisalaTheorem

/-! ### 2. Concrete witness on Euclidean closed balls -/

section ClosedBallWitness

/-- The canonical orthogonal-axes sequence `(0, d • e_0, ..., d • e_{n-1})` in
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d`. -/
noncomputable def closedBallMaximalSeq (n : ℕ) (d : ℝ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cases 0 fun k ↦ d • EuclideanSpace.single k (1 : ℝ)

/-- Definitional unfolding of `closedBallMaximalSeq`. -/
theorem closedBallMaximalSeq_def (n : ℕ) (d : ℝ) :
    closedBallMaximalSeq n d = Fin.cases 0 fun k ↦ d • EuclideanSpace.single k (1 : ℝ) := by
  funext i
  simp [closedBallMaximalSeq]

@[simp, grind =]
theorem closedBallMaximalSeq_zero (n : ℕ) (d : ℝ) :
    closedBallMaximalSeq n d 0 = 0 := by
  simp [closedBallMaximalSeq]

@[simp, grind =]
theorem closedBallMaximalSeq_succ (n : ℕ) (d : ℝ) (k : Fin n) :
    closedBallMaximalSeq n d k.succ = d • EuclideanSpace.single k (1 : ℝ) := by
  simp [closedBallMaximalSeq]

/-- Every step distance of `closedBallMaximalSeq n d` (`0 ≤ d`) equals the ball radius `d`. -/
@[simp, grind =]
theorem maximalSeqStepDist_closedBallMaximalSeq {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (k : Fin n) :
    maximalSeqStepDist n (closedBallMaximalSeq n d) k = d := by
  refine le_antisymm ?_ ?_
  · calc maximalSeqStepDist n (closedBallMaximalSeq n d) k
        ≤ ‖closedBallMaximalSeq n d k.succ - closedBallMaximalSeq n d 0‖ :=
          maximalSeqStepDist_le_norm_sub (closedBallMaximalSeq n d) k
      _ = d := by simp [norm_smul, abs_of_nonneg hd]
  · rw [maximalSeqStepDist_def, infDist_prefixAffineSpan_eq]
    have hle : Submodule.span ℝ
          ((fun j : Fin n ↦
            closedBallMaximalSeq n d j.succ - closedBallMaximalSeq n d 0) ''
            {j | (j : ℕ) < (k : ℕ)}) ≤ coordSpan n (k : ℕ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      simp only [closedBallMaximalSeq_succ, closedBallMaximalSeq_zero, sub_zero]
      have hj_lt : (j : ℕ) < (k : ℕ) := hj
      rw [SetLike.mem_coe, mem_coordSpan_iff]
      intro i hi
      have hij : i ≠ j := fun h ↦ by subst h; omega
      simp [hij]
    refine (Metric.le_infDist (Exists.intro 0 (Submodule.zero_mem _))).mpr fun y hy ↦ ?_
    have hyk : y.ofLp k = 0 := mem_coordSpan_iff.mp (hle hy) k le_rfl
    calc d = |(closedBallMaximalSeq n d k.succ - closedBallMaximalSeq n d 0 - y).ofLp k| := by
            simp [hyk, abs_of_nonneg hd]
      _ ≤ ‖closedBallMaximalSeq n d k.succ - closedBallMaximalSeq n d 0 - y‖ :=
            abs_ofLp_le_norm _ k
      _ = dist (closedBallMaximalSeq n d k.succ - closedBallMaximalSeq n d 0) y :=
            (dist_eq_norm _ _).symm

/-- For every `d ≥ 0`, `closedBallMaximalSeq n d` is a maximal sequence in
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d`. -/
theorem isMaximalSequenceIn_closedBall {n : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    IsMaximalSequenceIn n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d)
      (closedBallMaximalSeq n d) := by
  refine isMaximalSequenceIn_iff.mpr ⟨fun i ↦ ?_, fun k x hx ↦ ?_⟩
  · refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [Metric.mem_closedBall, hd]
    · simp [Metric.mem_closedBall, norm_smul, abs_of_nonneg hd]
  · rw [maximalSeqStepDist_closedBallMaximalSeq hd k]
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        prefixAffineSpan n (closedBallMaximalSeq n d) k := by
      simpa using apply_zero_mem_prefixAffineSpan (closedBallMaximalSeq n d) k
    exact (Metric.infDist_le_dist_of_mem h0).trans (Metric.mem_closedBall.mp hx)

/-- Non-degenerate intended-domain sanity check: for `1 ≤ n` and `0 < d`, the Euclidean closed ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d` with `closedBallMaximalSeq n d` and `K = 1`
jointly satisfies every hypothesis of `vaisala_hyers_ulam_stability` with strictly positive step
distances `h_k = d > 0`. -/
theorem closedBallMaximalSeq_vaisala_hypotheses {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d
    let u := closedBallMaximalSeq n d
    IsCompact D ∧
      IsMaximalSequenceIn n D u ∧
      (1 : ℝ) ≤ 1 ∧
      (∀ k : Fin n, 1 ≤ (k : ℕ) → ‖u k.succ - u 0‖ ≤ 1 * maximalSeqStepDist n u k) ∧
      (D \ (Set.range fun k : Fin n ↦ u k.succ) ⊆
        Metric.closedBall (u 0)
          (1 * maximalSeqStepDist n u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) ∧
      ∀ k : Fin n, 0 < maximalSeqStepDist n u k := by
  refine ⟨isCompact_closedBall 0 d, isMaximalSequenceIn_closedBall hd.le, le_rfl,
    fun k _ ↦ ?_, ?_, fun k ↦ ?_⟩
  · simp [maximalSeqStepDist_closedBallMaximalSeq hd.le k, norm_smul, abs_of_nonneg hd.le]
  · rw [closedBallMaximalSeq_zero, maximalSeqStepDist_closedBallMaximalSeq hd.le, one_mul]
    exact Set.sdiff_subset
  · simpa [maximalSeqStepDist_closedBallMaximalSeq hd.le k] using hd

/-- Direct specialization of Väisälä's stability theorem to Euclidean closed balls
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d` (`1 ≤ n`, `0 ≤ d`). -/
theorem exists_global_isometry_approx_closedBall {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 ≤ d) :
    ∃ K_star > 0, ∀ ε ≥ 0,
      ∀ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d → EuclideanSpace ℝ (Fin n),
        Metric.IsRoughIsometricEmbedding ε f →
        ∃ U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Isometry U ∧ ∀ x : Metric.closedBall 0 d, ‖f x - U x‖ ≤ K_star * ε := by
  refine vaisala_hyers_ulam_stability hn (isCompact_closedBall 0 d)
    (isMaximalSequenceIn_closedBall hd) le_rfl (fun k _ ↦ ?_) ?_
  · simp [maximalSeqStepDist_closedBallMaximalSeq hd k, norm_smul, abs_of_nonneg hd]
  · rw [closedBallMaximalSeq_zero, maximalSeqStepDist_closedBallMaximalSeq hd, one_mul]
    exact Set.sdiff_subset

/-- Every closed Euclidean ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d` (`1 ≤ n`,
`0 ≤ d`) satisfies restricted Hyers–Ulam stability of isometries. -/
theorem hasIsometryHyersUlamStabilityOn_closedBall {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 ≤ d) :
    HasIsometryHyersUlamStabilityOn (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (Metric.closedBall 0 d) := by
  refine hasIsometryHyersUlamStabilityOn_of_isMaximalSequenceIn hn (isCompact_closedBall 0 d)
    (isMaximalSequenceIn_closedBall hd) le_rfl (fun k _ ↦ ?_) ?_
  · simp [maximalSeqStepDist_closedBallMaximalSeq hd k, norm_smul, abs_of_nonneg hd]
  · rw [closedBallMaximalSeq_zero, maximalSeqStepDist_closedBallMaximalSeq hd, one_mul]
    exact Set.sdiff_subset

end ClosedBallWitness

end Papers.arxiv_2105_00179
