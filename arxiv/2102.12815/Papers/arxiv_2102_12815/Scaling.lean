module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12815.SimplexRadii

/-!
# Scaling Invariance and Enclosed Simplices

This module formalizes Lemmas 4.1 and 4.2 of Remie Janssen and Leonie van Steijn,
"Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets" (`arXiv:2102.12815`):

1. **Lemma 4.1 (`\label{lem:Scale}`)**: `scale_connected` (if `X` is bounded and convex and `G[X]`
   is connected, then `G[λ • X]` is connected for every `λ ≥ 1`).
2. **Lemma 4.2 (`\label{lem:EnclosedSimplex}`)**:
   `isMinimalEnclosingBall_mem_convexHull_sphere_inter` (for compact convex `X` with minimal
   enclosing ball `closedBall C r`, `C ∈ convexHull ℝ (sphere C r ∩ X)`).

## Main declarations

- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_smul_pos`
- `Papers.«arxiv-2102.12815».scale_connected_iter`
- `Papers.«arxiv-2102.12815».scale_connected`
- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_mem_convexHull_sphere_inter`

## Source correspondence

- Lemma 4.1 (`\label{lem:Scale}`): `scale_connected`, `scale_connected_iter`.
- Lemma 4.2 (`\label{lem:EnclosedSimplex}`):
  `isMinimalEnclosingBall_mem_convexHull_sphere_inter`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Scaling invariance (`lem:Scale`) and enclosed simplices (`lem:EnclosedSimplex`) -/

/-- Positive scalar multiplication scales a minimal enclosing ball `(v, r)` to
`(lam • v, lam * r)`. -/
theorem isMinimalEnclosingBall_smul_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} {v : E} {r lam : ℝ} (hlam : 0 < lam)
    (hmeb : IsMinimalEnclosingBall X v r) :
    IsMinimalEnclosingBall (lam • X) (lam • v) (lam * r) := by
  refine ⟨⟨mul_nonneg hlam.le hmeb.1.1, ?_⟩, fun w s hws ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall', dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (dist_eq_norm v x ▸ hmeb.1.dist_le hx) hlam.le
  · have hback : IsEnclosingBall X (lam⁻¹ • w) (lam⁻¹ * s) := by
      refine ⟨mul_nonneg (inv_nonneg.2 hlam.le) hws.1, fun x hx ↦ mem_closedBall'.2 ?_⟩
      have hd := hws.dist_le (mem_smul_set.2 ⟨x, hx, rfl⟩)
      have hx_eq : x = lam⁻¹ • (lam • x) := (inv_smul_smul₀ hlam.ne' x).symm
      rw [dist_eq_norm]
      conv_lhs => rw [hx_eq]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le),
        inv_mul_eq_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (dist_eq_norm w (lam • x) ▸ hd) hlam.le
    have hr_le := hmeb.2 (lam⁻¹ • w) (lam⁻¹ * s) hback
    rw [inv_mul_eq_div, le_div_iff₀' hlam] at hr_le
    exact hr_le

private lemma scale_connected_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hconv : Convex ℝ X) (h0 : (0 : E) ∈ X) {r lam : ℝ}
    (hmeb : IsMinimalEnclosingBall X 0 r) (hr1 : 1 ≤ r)
    (hconn : ((unitDistGraph E).induce X).Connected) (hlam1 : 1 ≤ lam)
    (hlam_step : lam * r ≤ r + 1) :
    ((unitDistGraph E).induce (lam • X)).Connected ∧
      ∀ z : ↥(lam • X), ∃ x : X,
        ((unitDistGraph E).induce (lam • X)).dist ⟨0, ⟨0, h0, smul_zero lam⟩⟩ z ≤
          ((unitDistGraph E).induce X).dist ⟨0, h0⟩ x + 1 := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  have hX_sub : X ⊆ lam • X := by
    intro x hx
    refine ⟨lam⁻¹ • x, ?_, smul_inv_smul₀ hlam_pos.ne' x⟩
    have h1 : lam⁻¹ • x = (1 - lam⁻¹) • (0 : E) + lam⁻¹ • x := by simp
    rw [h1]
    refine hconv h0 hx (sub_nonneg.2 (inv_le_one_of_one_le₀ hlam1)) (inv_nonneg.2 hlam_pos.le) ?_
    ring
  have h0_lam : (0 : E) ∈ lam • X := hX_sub h0
  let G := (unitDistGraph E).induce (lam • X)
  let GX := (unitDistGraph E).induce X
  have hreach_base : ∀ z : ↥(lam • X), G.Reachable ⟨0, h0_lam⟩ z ∧
      ∃ x : X, G.dist ⟨0, h0_lam⟩ z ≤ GX.dist ⟨0, h0⟩ x + 1 := by
    rintro ⟨z, hz⟩
    by_cases hzX : z ∈ X
    · have hreach := unitDistInduce_reachable_of_isometry isometry_id hX_sub
        (hconn ⟨0, h0⟩ ⟨z, hzX⟩)
      have hdist := unitDistInduce_dist_le_of_isometry isometry_id hX_sub
        (hconn ⟨0, h0⟩ ⟨z, hzX⟩)
      dsimp only [G, GX, id_eq] at hdist ⊢
      exact ⟨hreach, ⟨z, hzX⟩, by omega⟩
    · obtain ⟨x, hxX, rfl⟩ := hz
      let P : E := x
      have hP_mem : P ∈ X := hxX
      have hP_dist : dist (lam • x) P ≤ 1 := by
        rw [dist_eq_norm]
        have hsplit : lam • x - x = (lam - 1) • x := by rw [sub_smul, one_smul]
        rw [hsplit, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam1)]
        have hx_le : ‖x‖ ≤ r := by
          have hd := hmeb.1.dist_le hxX
          rwa [dist_zero_left] at hd
        nlinarith
      have hex_Q : ∃ Q ∈ X, 1 ≤ dist (lam • x) Q := by
        by_contra hno
        push Not at hno
        have hball : IsEnclosingBall X (lam • x) 1 :=
          ⟨zero_le_one, fun Q hQ ↦ mem_closedBall'.2 (hno Q hQ).le⟩
        have hr_le_one : r ≤ 1 := hmeb.2 (lam • x) 1 hball
        have hr_eq : r = 1 := le_antisymm hr_le_one hr1
        have hlamx_ne : lam • x ≠ 0 := fun h ↦ by
          apply hzX
          change lam • x ∈ X
          rw [h]
          exact h0
        have hnorm_pos : 0 < ‖lam • x‖ := norm_pos_iff.2 hlamx_ne
        let m : E := (1 / 2 : ℝ) • (lam • x)
        have hm_sq : ∀ Q ∈ X, ‖Q - m‖ ^ 2 ≤ 1 - ‖lam • x‖ ^ 2 / 4 := by
          intro Q hQ
          have hQ0 : ‖Q‖ ^ 2 ≤ 1 := by
            have hd := hmeb.1.dist_le hQ
            rw [dist_zero_left, hr_eq] at hd
            simpa using pow_le_pow_left₀ (norm_nonneg _) hd 2
          have hQz : ‖Q - lam • x‖ ^ 2 ≤ 1 := by
            have hd := (hno Q hQ).le
            rw [_root_.dist_comm, dist_eq_norm] at hd
            simpa using pow_le_pow_left₀ (norm_nonneg _) hd 2
          have hpara := @norm_add_sq_real E _ _ Q (Q - lam • x)
          have hsub_para := @norm_sub_sq_real E _ _ Q (Q - lam • x)
          have hsum_vec : Q + (Q - lam • x) = (2 : ℝ) • (Q - m) := by
            dsimp [m]; module
          have hdiff_vec : Q - (Q - lam • x) = lam • x := by abel
          rw [hsum_vec, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpara
          rw [hdiff_vec] at hsub_para
          nlinarith
        set r' : ℝ := Real.sqrt (1 - ‖lam • x‖ ^ 2 / 4)
        have hr'_lt : r' < r := by
          rw [hr_eq, Real.sqrt_lt' zero_lt_one]
          nlinarith [sq_pos_of_pos hnorm_pos]
        have henc' : IsEnclosingBall X m r' := by
          refine ⟨Real.sqrt_nonneg _, fun Q hQ ↦ mem_closedBall'.2 ?_⟩
          rw [_root_.dist_comm, dist_eq_norm]
          exact Real.le_sqrt_of_sq_le (hm_sq Q hQ)
        exact not_le_of_gt hr'_lt (hmeb.2 m r' henc')
      obtain ⟨Q, hQ_mem, hQ_dist⟩ := hex_Q
      let γ : ℝ → E := fun t ↦ (1 - t) • P + t • Q
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hdist_cont : Continuous (fun t ↦ dist (lam • x) (γ t)) :=
        continuous_const.dist hγ_cont
      have h0_le : dist (lam • x) (γ 0) ≤ 1 := by
        simpa [γ] using hP_dist
      have h1_ge : 1 ≤ dist (lam • x) (γ 1) := by
        simpa [γ] using hQ_dist
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hdist_cont.continuousOn
        ⟨h0_le, h1_ge⟩
      have hγt_X : γ t ∈ X :=
        hconv.segment_subset hP_mem hQ_mem ⟨1 - t, t, sub_nonneg.2 ht_mem.2, ht_mem.1, by ring, rfl⟩
      have hreach_γt : G.Reachable ⟨0, h0_lam⟩ ⟨γ t, hX_sub hγt_X⟩ :=
        unitDistInduce_reachable_of_isometry isometry_id hX_sub (hconn ⟨0, h0⟩ ⟨γ t, hγt_X⟩)
      have hdist_γt : G.dist ⟨0, h0_lam⟩ ⟨γ t, hX_sub hγt_X⟩ ≤ GX.dist ⟨0, h0⟩ ⟨γ t, hγt_X⟩ :=
        unitDistInduce_dist_le_of_isometry isometry_id hX_sub (hconn ⟨0, h0⟩ ⟨γ t, hγt_X⟩)
      have hadj : G.Adj ⟨γ t, hX_sub hγt_X⟩ ⟨lam • x, ⟨x, hxX, rfl⟩⟩ := by
        change dist (γ t) (lam • x) = 1
        rwa [_root_.dist_comm]
      have htri := hreach_γt.dist_triangle_left ⟨lam • x, ⟨x, hxX, rfl⟩⟩
      rw [G.dist_eq_one_iff_adj.2 hadj] at htri
      dsimp only [G, GX] at hdist_γt htri ⊢
      exact ⟨hreach_γt.trans (Adj.reachable hadj), ⟨γ t, hγt_X⟩, by omega⟩
  exact ⟨@Connected.mk _ G (fun u v ↦ (hreach_base u).1.symm.trans (hreach_base v).1) ⟨⟨0, h0_lam⟩⟩,
    fun z ↦ (hreach_base z).2⟩

/-- Iterative scaling bound for Lemma 4.1 (`\label{lem:Scale}`): if `lam * r ≤ r + n`, then
`lam • X` is connected and every point of `lam • X` lies within `n` extra unit steps of `X`. -/
theorem scale_connected_iter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hconv : Convex ℝ X) (h0 : (0 : E) ∈ X) {r : ℝ}
    (hmeb : IsMinimalEnclosingBall X 0 r) (hr1 : 1 ≤ r)
    (hconn : ((unitDistGraph E).induce X).Connected) :
    ∀ (n : ℕ) {lam : ℝ}, 1 ≤ lam → lam * r ≤ r + n →
      ((unitDistGraph E).induce (lam • X)).Connected ∧
        ∀ z : ↥(lam • X), ∃ x : X,
          ((unitDistGraph E).induce (lam • X)).dist ⟨0, ⟨0, h0, smul_zero lam⟩⟩ z ≤
            ((unitDistGraph E).induce X).dist ⟨0, h0⟩ x + n
  | 0, lam, hlam1, hlam_le => by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hlam_le1 : lam ≤ 1 := by
      simp only [Nat.cast_zero, add_zero] at hlam_le
      nlinarith
    have hlam_eq : lam = 1 := le_antisymm hlam_le1 hlam1
    have hlamX : lam • X = X := by rw [hlam_eq, one_smul]
    have hconn_lam : ((unitDistGraph E).induce (lam • X)).Connected := by
      rw [hlamX]; exact hconn
    refine ⟨hconn_lam, fun z ↦ ?_⟩
    have hzX : z.1 ∈ X := (Set.ext_iff.1 hlamX z.1).1 z.2
    refine ⟨⟨z.1, hzX⟩, ?_⟩
    have h_eq : ((unitDistGraph E).induce (lam • X)).dist ⟨0, ⟨0, h0, smul_zero lam⟩⟩ z =
        ((unitDistGraph E).induce X).dist ⟨0, h0⟩ ⟨z.1, hzX⟩ := by
      refine le_antisymm ?_ ?_
      · exact unitDistInduce_dist_le_of_isometry isometry_id
          (fun y hy ↦ (Set.ext_iff.1 hlamX y).2 hy) (hconn ⟨0, h0⟩ ⟨z.1, hzX⟩)
      · exact unitDistInduce_dist_le_of_isometry isometry_id
          (fun y hy ↦ (Set.ext_iff.1 hlamX y).1 hy)
          (hconn_lam ⟨0, ⟨0, h0, smul_zero lam⟩⟩ z)
    omega
  | n + 1, lam, hlam1, hlam_le => by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    rcases le_or_gt (lam * r) (r + n) with hprev | hgt
    · obtain ⟨hconn_n, hdist_n⟩ := scale_connected_iter hconv h0 hmeb hr1 hconn n hlam1 hprev
      refine ⟨hconn_n, fun z ↦ ?_⟩
      obtain ⟨x, hx⟩ := hdist_n z
      exact ⟨x, by omega⟩
    · set α : ℝ := 1 + (n : ℝ) / r
      have hα1 : 1 ≤ α := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg n) hr_pos.le)
      have hα_pos : 0 < α := zero_lt_one.trans_le hα1
      have hαr : α * r = r + n := by
        dsimp [α]
        rw [add_mul, one_mul, div_mul_cancel₀ _ hr_pos.ne']
      obtain ⟨hconn_α, hdist_α⟩ := scale_connected_iter hconv h0 hmeb hr1 hconn n hα1 hαr.le
      have hmeb_α : IsMinimalEnclosingBall (α • X) 0 (r + n) := by
        have h := isMinimalEnclosingBall_smul_pos hα_pos hmeb
        rwa [smul_zero, hαr] at h
      have h0_α : (0 : E) ∈ α • X := ⟨0, h0, smul_zero α⟩
      set μ : ℝ := lam / α
      have hμ1 : 1 ≤ μ := (one_le_div hα_pos).2 (by nlinarith)
      have hμ_step : μ * (r + n) ≤ (r + n) + 1 := by
        have hmul_eq : μ * (r + n) = lam * r := by
          dsimp [μ]
          rw [← hαr]
          calc (lam / α) * (α * r) = (lam / α * α) * r := by ring
            _ = lam * r := by rw [div_mul_cancel₀ _ hα_pos.ne']
        rw [hmul_eq]
        push_cast at hlam_le
        linarith
      obtain ⟨hconn_step, hdist_step⟩ :=
        scale_connected_step (hconv.smul α) h0_α hmeb_α (by linarith) hconn_α hμ1 hμ_step
      have hsmul_eq : μ • (α • X) = lam • X := by
        rw [smul_smul]
        dsimp [μ]
        rw [div_mul_cancel₀ _ hα_pos.ne']
      have hconn_lam : ((unitDistGraph E).induce (lam • X)).Connected := by
        rw [← hsmul_eq]; exact hconn_step
      refine ⟨hconn_lam, fun z ↦ ?_⟩
      have hz_step : z.1 ∈ μ • (α • X) := (Set.ext_iff.1 hsmul_eq z.1).2 z.2
      obtain ⟨w, hw⟩ := hdist_step ⟨z.1, hz_step⟩
      obtain ⟨x, hx⟩ := hdist_α w
      have hdist_eq : ((unitDistGraph E).induce (lam • X)).dist ⟨0, ⟨0, h0, smul_zero lam⟩⟩ z =
          ((unitDistGraph E).induce (μ • (α • X))).dist ⟨0, ⟨0, h0_α, smul_zero μ⟩⟩
            ⟨z.1, hz_step⟩ := by
        refine le_antisymm ?_ ?_
        · exact unitDistInduce_dist_le_of_isometry isometry_id
            (fun y hy ↦ (Set.ext_iff.1 hsmul_eq y).1 hy)
            (hconn_step ⟨0, ⟨0, h0_α, smul_zero μ⟩⟩ ⟨z.1, hz_step⟩)
        · exact unitDistInduce_dist_le_of_isometry isometry_id
            (fun y hy ↦ (Set.ext_iff.1 hsmul_eq y).2 hy)
            (hconn_lam ⟨0, ⟨0, h0, smul_zero lam⟩⟩ z)
      rw [hdist_eq]
      exact ⟨x, by omega⟩

private lemma scale_connected_of_isClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hbdd : Bornology.IsBounded X) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (hconn : ((unitDistGraph E).induce X).Connected) {lam : ℝ}
    (hlam : 1 ≤ lam) :
    ((unitDistGraph E).induce (lam • X)).Connected := by
  have hX_ne : X.Nonempty := nonempty_subtype.1 hconn.nonempty
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · obtain ⟨x₀, hx₀⟩ := hX_ne
    have hX_eq : X = {x₀} :=
      Subset.antisymm (fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨x₀, hx₀⟩))
        (singleton_subset_iff.2 hx₀)
    have hlamX_eq : lam • X = {lam • x₀} := by rw [hX_eq, smul_set_singleton]
    rw [hlamX_eq]
    exact ⟨fun u v ↦ by
      have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
      subst huv; exact Reachable.refl u⟩
  · obtain ⟨⟨C, r⟩, hmeb, _⟩ := existsUnique_isMinimalEnclosingBall hX_ne hbdd
    have hC_X : C ∈ X := hmeb.mem_of_isClosed_of_convex hclosed hconv hX_ne
    have hr1 : 1 ≤ r := by
      by_contra hr_lt
      push Not at hr_lt
      obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne12⟩ := hnt
      have hex_ne : ∃ y ∈ X, y ≠ C := by
        by_cases h1 : x₁ = C
        · exact ⟨x₂, hx₂, fun h2 ↦ hne12 (Subtype.ext (h1.trans h2.symm))⟩
        · exact ⟨x₁, hx₁, h1⟩
      obtain ⟨y, hyX, hyC⟩ := hex_ne
      obtain ⟨p⟩ := hconn ⟨C, hC_X⟩ ⟨y, hyX⟩
      cases p with
      | nil => exact hyC rfl
      | @cons _ z _ hadj _ =>
        have hd : dist C z.1 = 1 := hadj
        have hd_le : dist C z.1 ≤ r := hmeb.1.dist_le z.2
        linarith
    let Y : Set E := (-C) +ᵥ X
    have h0_Y : (0 : E) ∈ Y := ⟨C, hC_X, neg_add_cancel C⟩
    have hY_conv : Convex ℝ Y := hconv.vadd (-C)
    have hmeb_Y : IsMinimalEnclosingBall Y 0 r := by
      refine ⟨⟨hmeb.1.1, ?_⟩, fun w s hws ↦ hmeb.2 (C + w) s ⟨hws.1, ?_⟩⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [mem_closedBall', dist_zero_left]
        have hd := hmeb.1.dist_le hx
        rwa [_root_.dist_comm, dist_eq_norm, sub_eq_neg_add] at hd
      · intro x hx
        have hd := hws.dist_le ⟨x, hx, rfl⟩
        rw [mem_closedBall']
        have h_eq : dist (C + w) x = dist w (-C + x) := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
        rwa [h_eq]
    have hconn_Y : ((unitDistGraph E).induce Y).Connected :=
      (unitDistInduce_vadd_connected_iff (-C) X).2 hconn
    have hconn_lamY : ((unitDistGraph E).induce (lam • Y)).Connected :=
      (scale_connected_iter hY_conv h0_Y hmeb_Y hr1 hconn_Y (Nat.ceil (lam * r)) hlam
        (by linarith [Nat.le_ceil (lam * r)])).1
    have htrans : (lam • C) +ᵥ (lam • Y) = lam • X := by
      ext z
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor
      · rintro ⟨y, hy, hy_eq⟩
        obtain ⟨x, hx, rfl⟩ := hy
        refine ⟨x, hx, ?_⟩
        dsimp only [vadd_eq_add] at hy_eq ⊢
        have h1 : -(lam • C) + z = lam • (-C + x) := hy_eq.symm
        calc lam • x = lam • C + (-(lam • C) + z) := by
              rw [h1, smul_add, smul_neg]; abel
          _ = z := by abel
      · rintro ⟨x, hx, rfl⟩
        refine ⟨-C + x, ⟨x, hx, rfl⟩, ?_⟩
        dsimp only [vadd_eq_add]
        rw [smul_add, smul_neg]
    rw [← htrans]
    exact (unitDistInduce_vadd_connected_iff (lam • C) (lam • Y)).2 hconn_lamY

private lemma not_collinear_vadd_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hncol : ¬Collinear ℝ K) (a : E) : ¬Collinear ℝ (a +ᵥ K) := by
  intro hcol
  apply hncol
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact collinear_empty ℝ E
  · rw [collinear_iff_of_mem (mem_vadd_set.2 ⟨x₀, hx₀, rfl⟩)] at hcol
    rw [collinear_iff_of_mem hx₀]
    obtain ⟨v, hv⟩ := hcol
    refine ⟨v, fun x hx ↦ ?_⟩
    obtain ⟨t, ht⟩ := hv (a +ᵥ x) (mem_vadd_set.2 ⟨x, hx, rfl⟩)
    rw [vadd_eq_add, vadd_eq_add, vadd_eq_add] at ht
    refine ⟨t, ?_⟩
    rw [vadd_eq_add]
    calc x = (a + x) - a := (add_sub_cancel_left a x).symm
      _ = (t • v + (a + x₀)) - a := by rw [ht]
      _ = t • v + x₀ := by abel

private lemma not_collinear_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hncol : ¬Collinear ℝ K) {c : ℝ} (hc : c ≠ 0) : ¬Collinear ℝ (c • K) := by
  intro hcol
  apply hncol
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact collinear_empty ℝ E
  · rw [collinear_iff_of_mem (mem_smul_set.2 ⟨x₀, hx₀, rfl⟩)] at hcol
    rw [collinear_iff_of_mem hx₀]
    obtain ⟨v, hv⟩ := hcol
    refine ⟨v, fun x hx ↦ ?_⟩
    obtain ⟨t, ht⟩ := hv (c • x) (mem_smul_set.2 ⟨x, hx, rfl⟩)
    rw [vadd_eq_add] at ht
    refine ⟨c⁻¹ * t, ?_⟩
    rw [vadd_eq_add]
    have h1 : c • x - c • x₀ = t • v := (eq_sub_of_add_eq ht.symm).symm
    rw [← smul_sub] at h1
    have h2 : x - x₀ = (c⁻¹ * t) • v := by
      calc x - x₀ = c⁻¹ • (c • (x - x₀)) := (inv_smul_smul₀ hc _).symm
        _ = c⁻¹ • (t • v) := by rw [h1]
        _ = (c⁻¹ * t) • v := smul_smul c⁻¹ t v
    exact eq_add_of_sub_eq h2

private lemma not_collinear_exists_affineIndependent_3 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hncol : ¬Collinear ℝ X) :
    ∃ p : Fin 3 → E, range p ⊆ X ∧ AffineIndependent ℝ p := by
  have hX_ne : X.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    exact hncol (hemp ▸ collinear_empty ℝ E)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have h1 : ∀ p₀ p₁ : E, ∃ x ∈ X, x ∉ affineSpan ℝ ({p₀, p₁} : Set E) := by
    intro p₀ p₁
    by_contra hno
    push Not at hno
    apply hncol
    have hx₀_mem : x₀ ∈ affineSpan ℝ ({p₀, p₁} : Set E) := hno x₀ hx₀
    rw [collinear_iff_of_mem hx₀]
    refine ⟨p₁ - p₀, fun x hx ↦ ?_⟩
    have hx_mem := hno x hx
    have hdir : x -ᵥ x₀ ∈ (affineSpan ℝ ({p₀, p₁} : Set E)).direction :=
      AffineSubspace.vsub_mem_direction hx_mem hx₀_mem
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨t, ht⟩ := hdir
    rw [vsub_eq_sub, vsub_eq_sub] at ht
    refine ⟨-t, ?_⟩
    rw [vadd_eq_add]
    calc x = (x - x₀) + x₀ := (sub_add_cancel x x₀).symm
      _ = t • (p₀ - p₁) + x₀ := by rw [← ht]
      _ = (-t) • (p₁ - p₀) + x₀ := by rw [neg_smul, ← smul_neg, neg_sub]
  obtain ⟨p₁, hp₁, hp₁_not⟩ := h1 x₀ x₀
  have hp₀₁ : p₁ ≠ x₀ := fun h ↦
    hp₁_not (h ▸ subset_affineSpan ℝ ({x₀, x₀} : Set E) (mem_insert x₀ _))
  obtain ⟨p₂, hp₂, hp₂_not⟩ := h1 x₀ p₁
  refine ⟨![x₀, p₁, p₂], ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  · rw [affineIndependent_iff_not_collinear]
    intro hcol
    have hrange : range ![x₀, p₁, p₂] = ({x₀, p₁, p₂} : Set E) := by
      ext x
      simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.isValue, mem_insert_iff, mem_singleton_iff, IsEmpty.exists_iff, or_false]
      tauto
    rw [hrange] at hcol
    exact hp₂_not
      (hcol.mem_affineSpan_of_mem_of_ne (p₃ := p₂) (by simp) (by simp) (by simp) hp₀₁.symm)

private lemma unitRadius_isCompact_convex_connected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ncol : ¬Collinear ℝ K)
    {C : E} {r : ℝ} (hr1 : 1 ≤ r) (hmeb : IsMinimalEnclosingBall K C r) :
    ((unitDistGraph E).induce K).Connected := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨k₀, hk₀⟩ := hK_ne
  let Y : Set E := (-C) +ᵥ K
  have hY_ne : Y.Nonempty := ⟨-C + k₀, mem_vadd_set.2 ⟨k₀, hk₀, rfl⟩⟩
  have hY_comp : IsCompact Y := hK_comp.vadd (-C)
  have hY_conv : Convex ℝ Y := hK_conv.vadd (-C)
  have hY_ncol : ¬Collinear ℝ Y := not_collinear_vadd_left hK_ncol (-C)
  have hmeb_Y : IsMinimalEnclosingBall Y 0 r := by
    refine ⟨⟨hmeb.1.1, ?_⟩, fun w s hws ↦ hmeb.2 (C + w) s ⟨hws.1, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall', dist_zero_left]
      have hd := hmeb.1.dist_le hx
      rwa [_root_.dist_comm, dist_eq_norm, sub_eq_neg_add] at hd
    · intro x hx
      have hd := hws.dist_le ⟨x, hx, rfl⟩
      rw [mem_closedBall']
      have h_eq : dist (C + w) x = dist w (-C + x) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rwa [h_eq]
  let Y₁ : Set E := r⁻¹ • Y
  have hY₁_ne : Y₁.Nonempty := hY_ne.smul_set
  have hY₁_comp : IsCompact Y₁ := hY_comp.smul r⁻¹
  have hY₁_conv : Convex ℝ Y₁ := hY_conv.smul r⁻¹
  have hY₁_ncol : ¬Collinear ℝ Y₁ := not_collinear_smul_left hY_ncol (inv_ne_zero hr_pos.ne')
  have hmeb_Y₁ : IsMinimalEnclosingBall Y₁ 0 1 := by
    have h := isMinimalEnclosingBall_smul_pos (inv_pos.2 hr_pos) hmeb_Y
    rwa [smul_zero, inv_mul_cancel₀ hr_pos.ne'] at h
  have h0_conv := isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact
    hY₁_ne hY₁_comp hmeb_Y₁
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hz_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_conv
  let X₀ : Set E := range z
  have hX₀_sub : X₀ ⊆ sphere (0 : E) 1 ∩ Y₁ := hz_range
  have h0_X₀ : (0 : E) ∈ convexHull ℝ X₀ := by
    rw [← hz_sum]
    exact (convex_convexHull ℝ X₀).sum_mem
      (fun i _ ↦ (hw_pos i).le) hw_sum (fun i _ ↦ subset_convexHull ℝ X₀ (mem_range_self i))
  have hmeb_X₀ : IsMinimalEnclosingBall X₀ 0 1 :=
    isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere
      (fun s hs ↦ (hX₀_sub hs).1) h0_X₀
  have hcard_ge2 : 2 ≤ Fintype.card ι := by
    by_contra hlt
    have hcard1 : Fintype.card ι ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard1 with h0 | h1
    · have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
      simp [Finset.univ_eq_empty] at hw_sum
    · obtain ⟨⟨⟨i₀⟩, huniq⟩⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h1
      have huniv : (Finset.univ : Finset ι) = {i₀} := by
        ext i; simp [huniq i]
      have hw1 : w i₀ = 1 := by simpa [huniv] using hw_sum
      have hz0 : z i₀ = 0 := by
        have hsum0 : w i₀ • z i₀ = 0 := by simpa [huniv] using hz_sum
        rwa [hw1, one_smul] at hsum0
      have hs₀ : z i₀ ∈ sphere (0 : E) 1 := (hX₀_sub (mem_range_self i₀)).1
      rw [mem_sphere, hz0, _root_.dist_self] at hs₀
      norm_num at hs₀
  have h0_Y₁ : (0 : E) ∈ Y₁ :=
    hmeb_Y₁.mem_of_isClosed_of_convex hY₁_comp.isClosed hY₁_conv hY₁_ne
  have hX₀_Y₁ : X₀ ⊆ Y₁ := fun s hs ↦ (hX₀_sub hs).2
  have hconvX₀_Y₁ : convexHull ℝ X₀ ⊆ Y₁ := convexHull_min hX₀_Y₁ hY₁_conv
  have hreach_convX₀ : ∀ x (hx : x ∈ convexHull ℝ X₀),
      ((unitDistGraph E).induce Y₁).Reachable ⟨0, h0_Y₁⟩ ⟨x, hconvX₀_Y₁ hx⟩ := by
    rcases eq_or_lt_of_le hcard_ge2 with hcard2 | hcard_gt2
    · let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard2.symm).symm
      let P : E := z (e 0)
      let Q : E := z (e 1)
      have hPQ : P ≠ Q := fun h ↦ by
        have h01 : (0 : Fin 2) = 1 := e.injective (hz_aff.injective h)
        exact absurd h01 (by decide)
      have hX₀_eq : X₀ = ({P, Q} : Set E) := by
        ext y
        simp only [X₀, mem_range, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          have hi : e.symm i = 0 ∨ e.symm i = 1 := by
            rcases Fin.exists_fin_two.1 ⟨e.symm i, rfl⟩ with h0 | h1
            · exact Or.inl h0
            · exact Or.inr h1
          rcases hi with h0 | h1
          · left; exact congrArg z (e.symm_apply_eq.1 h0)
          · right; exact congrArg z (e.symm_apply_eq.1 h1)
        · rintro (rfl | rfl)
          · exact ⟨e 0, rfl⟩
          · exact ⟨e 1, rfl⟩
      have hP_X₀ : P ∈ X₀ := ⟨e 0, rfl⟩
      have hQ_X₀ : Q ∈ X₀ := ⟨e 1, rfl⟩
      have hex_R : ∃ R ∈ Y₁, ¬Collinear ℝ ({P, Q, R} : Set E) := by
        by_contra hno
        push Not at hno
        apply hY₁_ncol
        rw [collinear_iff_of_mem (hX₀_Y₁ hP_X₀)]
        refine ⟨Q - P, fun R hR ↦ ?_⟩
        have hcolR := hno R hR
        rw [collinear_iff_of_mem (by simp : P ∈ ({P, Q, R} : Set E))] at hcolR
        obtain ⟨v, hv⟩ := hcolR
        obtain ⟨tQ, htQ⟩ := hv Q (by simp)
        obtain ⟨tR, htR⟩ := hv R (by simp)
        rw [vadd_eq_add] at htQ htR
        have hQP_ne : Q - P ≠ 0 := sub_ne_zero.2 hPQ.symm
        have htQ_ne : tQ ≠ 0 := fun h0 ↦ hQP_ne (by rw [htQ, h0, zero_smul, zero_add, sub_self])
        refine ⟨tR * tQ⁻¹, ?_⟩
        rw [vadd_eq_add]
        have h1 : Q - P = tQ • v := by rw [htQ]; abel
        have h2 : R - P = tR • v := by rw [htR]; abel
        have h3 : R - P = (tR * tQ⁻¹) • (Q - P) := by
          rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ htQ_ne, mul_one]
        exact eq_add_of_sub_eq h3
      obtain ⟨R, hR_Y₁, hR_ncol⟩ := hex_R
      let p : Fin 3 → E := ![P, Q, R]
      have hT_range : range p = ({P, Q, R} : Set E) := by
        ext x; simp [p]; tauto
      have hp_aff : AffineIndependent ℝ p := by
        rw [affineIndependent_iff_not_collinear, hT_range]
        exact hR_ncol
      let T : Affine.Simplex ℝ E 2 := ⟨p, hp_aff⟩
      have hT_closedInt : T.closedInterior = convexHull ℝ ({P, Q, R} : Set E) := by
        rw [← T.convexHull_eq_closedInterior]
        exact congrArg (convexHull ℝ) hT_range
      have hT_sub : T.closedInterior ⊆ Y₁ := by
        rw [hT_closedInt]
        refine convexHull_min ?_ hY₁_conv
        rintro x (rfl | rfl | rfl)
        · exact hX₀_Y₁ hP_X₀
        · exact hX₀_Y₁ hQ_X₀
        · exact hR_Y₁
      have h0_PQR : (0 : E) ∈ convexHull ℝ ({P, Q, R} : Set E) :=
        convexHull_mono (by
          intro x hx
          rw [hX₀_eq] at hx
          simp only [mem_insert_iff, mem_singleton_iff] at hx
          rcases hx with rfl | rfl <;> simp) h0_X₀
      have h0_T : (0 : E) ∈ T.closedInterior := hT_closedInt ▸ h0_PQR
      have hmeb_T : IsMinimalEnclosingBall T.closedInterior 0 1 := by
        refine ⟨⟨zero_le_one, fun x hx ↦ mem_closedBall'.2 (hmeb_Y₁.1.dist_le (hT_sub hx))⟩,
          fun w s hws ↦ ?_⟩
        refine hmeb_X₀.2 w s ⟨hws.1, fun x hx ↦ mem_closedBall'.2 (hws.dist_le (hT_closedInt ▸
          subset_convexHull ℝ _ ?_))⟩
        rw [hX₀_eq] at hx
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp
      have hT_conn : ((unitDistGraph E).induce T.closedInterior).Connected :=
        simplex_connected (le_rfl : 2 ≤ 2) T hmeb_T
      intro x hx
      have hx_T : x ∈ T.closedInterior := by
        rw [hT_closedInt]
        refine convexHull_mono (fun y hy ↦ ?_) hx
        rw [hX₀_eq] at hy
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> simp
      exact unitDistInduce_reachable_of_isometry isometry_id hT_sub
        (hT_conn ⟨0, h0_T⟩ ⟨x, hx_T⟩)
    · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, Fintype.card ι = m + 1 :=
        ⟨Fintype.card ι - 1, by omega⟩
      have hm2 : 2 ≤ m := by omega
      let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm_eq).symm
      let T : Affine.Simplex ℝ E m := ⟨z ∘ e, hz_aff.comp_embedding e.toEmbedding⟩
      have hT_range : range T.points = X₀ := by
        rw [range_comp, e.range_eq_univ, image_univ]
      have hT_closedInt : T.closedInterior = convexHull ℝ X₀ := by
        rw [← T.convexHull_eq_closedInterior, hT_range]
      have hmeb_T : IsMinimalEnclosingBall T.closedInterior 0 1 := by
        refine ⟨⟨zero_le_one, fun x hx ↦
          mem_closedBall'.2 (hmeb_Y₁.1.dist_le (hconvX₀_Y₁ (hT_closedInt ▸ hx)))⟩,
          fun w s hws ↦ hmeb_X₀.2 w s ⟨hws.1, fun x hx ↦
            mem_closedBall'.2 (hws.dist_le (hT_closedInt ▸ subset_convexHull ℝ X₀ hx))⟩⟩
      have hT_conn := simplex_connected hm2 T hmeb_T
      have h0_T : (0 : E) ∈ T.closedInterior := hT_closedInt ▸ h0_X₀
      intro x hx
      exact unitDistInduce_reachable_of_isometry isometry_id (hT_closedInt ▸ hconvX₀_Y₁)
        (hT_conn ⟨0, h0_T⟩ ⟨x, hT_closedInt ▸ hx⟩)
  have hY₁_conn : ((unitDistGraph E).induce Y₁).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨0, h0_Y₁⟩, fun x ↦ ?_⟩
    have hmem_univ : x.1 ∈ ⋃ P ∈ X₀, perpHalfSpace 0 P := by
      rw [iUnion_perpHalfSpace_eq_univ h0_X₀]
      exact mem_univ x.1
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hmem_univ
    have hs_sp : s ∈ sphere (0 : E) 1 := (hX₀_sub hs).1
    have hds_norm : ‖s‖ = 1 := by simpa [dist_zero_right] using mem_sphere.1 hs_sp
    have hinner : ⟪s, x.1⟫ ≤ 0 := by
      rw [mem_perpHalfSpace] at hxs
      simpa using hxs
    have hdist_sx : 1 ≤ dist s x.1 := by
      have hsq : (1 : ℝ) ^ 2 ≤ dist s x.1 ^ 2 := by
        rw [dist_eq_norm, @norm_sub_sq_real E, hds_norm]
        nlinarith [sq_nonneg ‖x.1‖]
      nlinarith [dist_nonneg (x := s) (y := x.1)]
    have hdist_0x : dist (0 : E) x.1 ≤ 1 := hmeb_Y₁.1.dist_le x.2
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one
      (f := fun t : ℝ ↦ dist (t • s) x.1)
      ((continuous_id.smul continuous_const).dist continuous_const).continuousOn
      ⟨by simpa using hdist_0x, by simpa using hdist_sx⟩
    have hts_conv : t • s ∈ convexHull ℝ X₀ := by
      have hseg : t • s ∈ segment ℝ (0 : E) s :=
        ⟨1 - t, t, sub_nonneg.2 ht_mem.2, ht_mem.1, by ring, by simp⟩
      exact (convex_convexHull ℝ X₀).segment_subset h0_X₀
        (subset_convexHull ℝ X₀ hs) hseg
    have hadj : ((unitDistGraph E).induce Y₁).Adj ⟨t • s, hconvX₀_Y₁ hts_conv⟩ x := by
      change dist (t • s) x.1 = 1
      exact ht_eq
    exact (hreach_convX₀ _ hts_conv).trans (Adj.reachable hadj)
  have hconn_Y : ((unitDistGraph E).induce Y).Connected := by
    have hconn_rY₁ := scale_connected_of_isClosed hY₁_comp.isBounded hY₁_comp.isClosed
      hY₁_conv hY₁_conn hr1
    have hrY₁_eq : r • Y₁ = Y := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨r⁻¹ • y, ⟨y, hy, rfl⟩, smul_inv_smul₀ hr_pos.ne' y⟩⟩
      rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      dsimp only
      rwa [smul_inv_smul₀ hr_pos.ne']
    rwa [← hrY₁_eq]
  exact (unitDistInduce_vadd_connected_iff (-C) K).1 hconn_Y

/-- **Lemma 4.1 (`\label{lem:Scale}`)**: if `X ⊆ E` is a bounded convex set whose induced
unit-distance subgraph is connected, then for every `λ ≥ 1`, the induced unit-distance subgraph
of `λ • X` is also connected. -/
theorem scale_connected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hbdd : Bornology.IsBounded X)
    (hconv : Convex ℝ X) (hconn : ((unitDistGraph E).induce X).Connected) {lam : ℝ}
    (hlam : 1 ≤ lam) :
    ((unitDistGraph E).induce (lam • X)).Connected := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_gt1
  · rwa [one_smul]
  · have hX_ne : X.Nonempty := nonempty_subtype.1 hconn.nonempty
    rcases subsingleton_or_nontrivial X with hsub | hnt
    · obtain ⟨x₀, hx₀⟩ := hX_ne
      have hX_eq : X = {x₀} :=
        Subset.antisymm (fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨x₀, hx₀⟩))
          (singleton_subset_iff.2 hx₀)
      have hlamX_eq : lam • X = {lam • x₀} := by rw [hX_eq, smul_set_singleton]
      rw [hlamX_eq]
      exact ⟨fun u v ↦ by
        have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
        subst huv; exact Reachable.refl u⟩
    · obtain ⟨⟨C, r⟩, hmeb, _⟩ := existsUnique_isMinimalEnclosingBall hX_ne hbdd
      have hC_cl : C ∈ closure X := by
        have hm := hmeb.mem_closure_convexHull hX_ne
        rwa [hconv.convexHull_eq] at hm
      have hr1 : 1 ≤ r := by
        by_contra hr_lt
        push Not at hr_lt
        have hr_nonneg : 0 ≤ r := hmeb.1.1
        obtain ⟨y, hyX, hCy⟩ := Metric.mem_closure_iff.1 hC_cl ((1 - r) / 2) (by linarith)
        obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne12⟩ := hnt
        have hex_ne : ∃ z ∈ X, z ≠ y := by
          by_cases h1 : x₁ = y
          · exact ⟨x₂, hx₂, fun h2 ↦ hne12 (Subtype.ext (h1.trans h2.symm))⟩
          · exact ⟨x₁, hx₁, h1⟩
        obtain ⟨z, hzX, hzy⟩ := hex_ne
        obtain ⟨p⟩ := hconn ⟨y, hyX⟩ ⟨z, hzX⟩
        cases p with
        | nil => exact hzy rfl
        | @cons _ w _ hadj _ =>
          have hd : dist y w.1 = 1 := hadj
          have hd_le : dist y w.1 ≤ dist y C + dist C w.1 := dist_triangle y C w.1
          have hd_Cw : dist C w.1 ≤ r := hmeb.1.dist_le w.2
          rw [_root_.dist_comm] at hCy
          linarith
      have hX_ncol : ¬Collinear ℝ X := by
        intro hcol
        obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne12⟩ := hnt
        have hx12_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.2 (fun h ↦ hne12 (Subtype.ext h.symm))
        let u : E := ‖x₂ - x₁‖⁻¹ • (x₂ - x₁)
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hx12_ne)]
        have hline : ∀ y ∈ X, y - x₁ = ⟪y - x₁, u⟫ • u := by
          intro y hy
          rw [collinear_iff_of_mem hx₁] at hcol
          obtain ⟨v, hv⟩ := hcol
          obtain ⟨t₂, ht₂⟩ := hv x₂ hx₂
          obtain ⟨ty, hty⟩ := hv y hy
          rw [vadd_eq_add] at ht₂ hty
          have hv_ne : v ≠ 0 := fun h0 ↦ hx12_ne (by rw [ht₂, h0, smul_zero, zero_add, sub_self])
          have hx12_eq : x₂ - x₁ = t₂ • v := (eq_sub_of_add_eq ht₂.symm).symm
          have hyx1_eq : y - x₁ = ty • v := (eq_sub_of_add_eq hty.symm).symm
          rw [hyx1_eq]
          dsimp [u]
          simp only [hx12_eq]
          rw [real_inner_smul_left, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
            norm_smul, Real.norm_eq_abs, smul_smul, smul_smul]
          congr 1
          have ht2_ne : t₂ ≠ 0 := fun h0 ↦ hx12_ne (by rw [hx12_eq, h0, zero_smul])
          have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
          rcases lt_trichotomy t₂ 0 with hneg | rfl | hpos
          · rw [abs_of_neg hneg]
            have h1 : (-t₂ * ‖v‖)⁻¹ = -(t₂⁻¹ * ‖v‖⁻¹) := by
              rw [mul_inv, inv_neg]; ring
            rw [h1, sq]
            calc ty
                = ty * (t₂⁻¹ * t₂) ^ 2 * (‖v‖⁻¹ * ‖v‖) ^ 2 := by
                    rw [inv_mul_cancel₀ ht2_ne, inv_mul_cancel₀ hv_pos.ne']; ring
              _ = ty * (-(t₂⁻¹ * ‖v‖⁻¹) * (t₂ * (‖v‖ * ‖v‖))) * -(t₂⁻¹ * ‖v‖⁻¹) * t₂ := by ring
          · exact (ht2_ne rfl).elim
          · rw [abs_of_pos hpos]
            have h1 : (t₂ * ‖v‖)⁻¹ = t₂⁻¹ * ‖v‖⁻¹ := mul_inv t₂ ‖v‖
            rw [h1, sq]
            calc ty
                = ty * (t₂⁻¹ * t₂) ^ 2 * (‖v‖⁻¹ * ‖v‖) ^ 2 := by
                    rw [inv_mul_cancel₀ ht2_ne, inv_mul_cancel₀ hv_pos.ne']; ring
              _ = ty * (t₂⁻¹ * ‖v‖⁻¹ * (t₂ * (‖v‖ * ‖v‖))) * (t₂⁻¹ * ‖v‖⁻¹) * t₂ := by ring
        have hwalk_int : ∀ (a b : X), ((unitDistGraph E).induce X).Reachable a b →
            ∃ n : ℤ, ⟪b.1 - a.1, u⟫ = n := by
          intro a b hr
          obtain ⟨p⟩ := hr
          induction p with
          | nil => exact ⟨0, by simp⟩
          | @cons y z w hadj _ ih =>
            obtain ⟨n, hn⟩ := ih
            have hd1 : ‖z.1 - y.1‖ = 1 := by
              have h : dist y.1 z.1 = 1 := hadj
              rwa [_root_.dist_comm, dist_eq_norm] at h
            have hzy_line : z.1 - y.1 = ⟪z.1 - y.1, u⟫ • u := by
              have h1 := hline z.1 z.2
              have h2 := hline y.1 y.2
              have hsub : z.1 - y.1 = (z.1 - x₁) - (y.1 - x₁) := by abel
              rw [hsub, h1, h2, ← sub_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
                hu_norm, one_pow, mul_one]
            have habs_inner : |⟪z.1 - y.1, u⟫| = 1 := by
              have := congrArg norm hzy_line
              rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, hd1] at this
              exact this.symm
            have hsplit : w.1 - y.1 = (w.1 - z.1) + (z.1 - y.1) := by abel
            rw [hsplit, inner_add_left, hn]
            rcases abs_eq zero_le_one |>.1 habs_inner with hpos1 | hneg1
            · exact ⟨n + 1, by push_cast; linarith⟩
            · exact ⟨n - 1, by push_cast; linarith⟩
        have hnorm_pos : 0 < ‖x₂ - x₁‖ := norm_pos_iff.2 hx12_ne
        let t : ℝ := min (1 / 2) (1 / (2 * ‖x₂ - x₁‖))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
        let y : E := (1 - t) • x₁ + t • x₂
        have hyX : y ∈ X :=
          hconv.segment_subset hx₁ hx₂ ⟨1 - t, t, sub_nonneg.2 ht_le1, ht_pos.le, by ring, rfl⟩
        obtain ⟨n, hn⟩ := hwalk_int ⟨x₁, hx₁⟩ ⟨y, hyX⟩ (hconn ⟨x₁, hx₁⟩ ⟨y, hyX⟩)
        have hy_sub : y - x₁ = t • (x₂ - x₁) := by dsimp [y]; module
        have hinner_y : ⟪y - x₁, u⟫ = t * ‖x₂ - x₁‖ := by
          rw [hy_sub]
          dsimp [u]
          rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
          have hne : ‖x₂ - x₁‖ ≠ 0 := hnorm_pos.ne'
          field_simp
        have hprod_pos : 0 < (n : ℝ) := by
          have : 0 < t * ‖x₂ - x₁‖ := mul_pos ht_pos hnorm_pos
          linarith
        have hprod_lt1 : (n : ℝ) < 1 := by
          have hle : t ≤ 1 / (2 * ‖x₂ - x₁‖) := min_le_right _ _
          have hmul : t * ‖x₂ - x₁‖ ≤ 1 / 2 := by
            calc t * ‖x₂ - x₁‖ ≤ (1 / (2 * ‖x₂ - x₁‖)) * ‖x₂ - x₁‖ :=
                  mul_le_mul_of_nonneg_right hle hnorm_pos.le
              _ = 1 / 2 := by field_simp
          linarith
        have hn_pos : (0 : ℤ) < n := Int.cast_pos.1 hprod_pos
        have hn_lt1 : n < (1 : ℤ) := Int.cast_lt.1 (by simpa using hprod_lt1)
        omega
      let Z : Set E := lam • X
      let c : E := lam • C
      let R : ℝ := lam * r
      have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
      have hZ_bdd : Bornology.IsBounded Z := by
        obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hbdd
        refine (Metric.isBounded_closedBall (x := (0 : E)) (r := lam * R₀)).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        have hdx := hR₀ hx
        rw [Metric.mem_closedBall, dist_zero_right] at hdx ⊢
        rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
        exact mul_le_mul_of_nonneg_left hdx hlam_pos.le
      have hZ_conv : Convex ℝ Z := hconv.smul lam
      have hZ_ne : Z.Nonempty := hX_ne.smul_set
      have hmeb_Z : IsMinimalEnclosingBall Z c R := isMinimalEnclosingBall_smul_pos hlam_pos hmeb
      have hR_gt1 : 1 < R := by nlinarith
      have hZ_ncol : ¬Collinear ℝ Z := not_collinear_smul_left hX_ncol hlam_pos.ne'
      obtain ⟨p, hp_Z, hp_aff⟩ := not_collinear_exists_affineIndependent_3 hZ_ncol
      have hcl_comp : IsCompact (closure Z) := hZ_bdd.isCompact_closure
      have hmeb_cl : IsMinimalEnclosingBall (closure Z) c R :=
        isMinimalEnclosingBall_closure_iff.2 hmeb_Z
      have hc_conv := isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact
        hZ_ne.closure hcl_comp hmeb_cl
      obtain ⟨ι, _, z, w, hz_range, _, hw_pos, hw_sum, hz_sum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hc_conv
      set δ : ℝ := (R - 1) / (2 * (R + 1))
      have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
      have hex_x : ∀ i : ι, ∃ x ∈ Z, dist x (z i) < δ := fun i ↦ by
        obtain ⟨x, hxZ, hdx⟩ :=
          Metric.mem_closure_iff.1 (hz_range (mem_range_self i)).2 δ hδ_pos
        exact ⟨x, hxZ, by rwa [_root_.dist_comm]⟩
      choose x hx_Z hx_dist using hex_x
      rw [connected_iff_exists_forall_reachable]
      obtain ⟨z₀, hz₀⟩ := hZ_ne
      refine ⟨⟨z₀, hz₀⟩, fun v ↦ ?_⟩
      let S₀ : Set E := {z₀, v.1, p 0, p 1, p 2} ∪ range x
      have hS₀_fin : S₀.Finite :=
        (by simp : ({z₀, v.1, p 0, p 1, p 2} : Set E).Finite).union (finite_range x)
      have hS₀_sub : S₀ ⊆ Z := by
        refine union_subset ?_ (range_subset_iff.2 hx_Z)
        rintro y (rfl | rfl | rfl | rfl | rfl)
        · exact hz₀
        · exact v.2
        · exact hp_Z (mem_range_self 0)
        · exact hp_Z (mem_range_self 1)
        · exact hp_Z (mem_range_self 2)
      let K : Set E := convexHull ℝ S₀
      have hK_sub : K ⊆ Z := convexHull_min hS₀_sub hZ_conv
      have hK_comp : IsCompact K := hS₀_fin.isCompact.convexHull
      have hK_conv : Convex ℝ K := convex_convexHull ℝ S₀
      have hK_ne : K.Nonempty := ⟨z₀, subset_convexHull ℝ S₀ (Or.inl (by simp))⟩
      have hK_ncol : ¬Collinear ℝ K := by
        intro hcol
        have hp_sub : range p ⊆ K := by
          rintro _ ⟨i, rfl⟩
          fin_cases i <;> exact subset_convexHull ℝ S₀ (Or.inl (by simp))
        exact affineIndependent_iff_not_collinear.1 hp_aff (hcol.subset hp_sub)
      obtain ⟨⟨vK, sK⟩, hmeb_K, _⟩ := existsUnique_isMinimalEnclosingBall hK_ne hK_comp.isBounded
      have hsK_ge1 : 1 ≤ sK := by
        by_contra hs_lt1
        push Not at hs_lt1
        have hdist_vz : ∀ i : ι, dist vK (z i) ≤ 1 + δ := fun i ↦ by
          have hd1 := hmeb_K.1.dist_le (subset_convexHull ℝ S₀ (Or.inr (mem_range_self i)))
          have hd2 := (hx_dist i).le
          calc dist vK (z i) ≤ dist vK (x i) + dist (x i) (z i) := dist_triangle vK (x i) (z i)
            _ ≤ sK + δ := add_le_add hd1 hd2
            _ ≤ 1 + δ := by linarith
        have hsum_ge : R ^ 2 ≤ ∑ i : ι, w i * ‖z i - vK‖ ^ 2 := by
          have hterm : ∀ i : ι, ‖z i - vK‖ ^ 2 =
              R ^ 2 + 2 * ⟪z i - c, c - vK⟫ + ‖c - vK‖ ^ 2 := fun i ↦ by
            have hsplit : z i - vK = (z i - c) + (c - vK) := by abel
            have hzi_norm : ‖z i - c‖ = R := by
              have h := mem_sphere.1 (hz_range (mem_range_self i)).1
              rwa [dist_eq_norm] at h
            rw [hsplit, @norm_add_sq_real E, hzi_norm]
          simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
          have hcross : ∑ i : ι, w i * (2 * ⟪z i - c, c - vK⟫) = 0 := by
            have hpull : ∑ i : ι, w i * (2 * ⟪z i - c, c - vK⟫) =
                2 * ⟪∑ i : ι, w i • (z i - c), c - vK⟫ := by
              rw [sum_inner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left]
              ring
            rw [hpull]
            have hzero : ∑ i : ι, w i • (z i - c) = 0 := by
              simp_rw [smul_sub, Finset.sum_sub_distrib, hz_sum, ← Finset.sum_smul, hw_sum,
                one_smul, sub_self]
            rw [hzero, inner_zero_left, mul_zero]
          linarith [sq_nonneg ‖c - vK‖]
        have hsum_le : ∑ i : ι, w i * ‖z i - vK‖ ^ 2 ≤ (1 + δ) ^ 2 := by
          calc ∑ i : ι, w i * ‖z i - vK‖ ^ 2
              ≤ ∑ i : ι, w i * (1 + δ) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hd := hdist_vz i
                rw [_root_.dist_comm, dist_eq_norm] at hd
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hd 2) (hw_pos i).le
            _ = (1 + δ) ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
        have hR_le_1δ : R ≤ 1 + δ := by nlinarith [sq_nonneg (R - (1 + δ))]
        have hδ_lt : δ < (R - 1) / 2 := by
          dsimp [δ]
          rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
          nlinarith
        linarith
      have hK_conn := unitRadius_isCompact_convex_connected hK_ne hK_comp hK_conv hK_ncol
        hsK_ge1 hmeb_K
      exact unitDistInduce_reachable_of_isometry isometry_id hK_sub
        (hK_conn ⟨z₀, subset_convexHull ℝ S₀ (Or.inl (by simp))⟩
          ⟨v.1, subset_convexHull ℝ S₀ (Or.inl (by simp))⟩)

/-- **Lemma 4.2 (`\label{lem:EnclosedSimplex}`)**: if `X` is a nonempty compact convex subset of a
finite-dimensional real inner product space with minimal enclosing ball `closedBall C r`, then `C`
lies in the convex hull of `sphere C r ∩ X`. -/
theorem isMinimalEnclosingBall_mem_convexHull_sphere_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hX : X.Nonempty)
    (hcomp : IsCompact X) {C : E} {r : ℝ} (hmeb : IsMinimalEnclosingBall X C r) :
    C ∈ convexHull ℝ (sphere C r ∩ X) :=
  isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact hX hcomp hmeb

end Papers.arxiv_2102_12815
