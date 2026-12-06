module

public import Papers.arxiv_2112_12806.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# State-Dependent Delay Equation and Trajectory Estimates

Unique solvability, canonical selector `delayTime`, explicit delay and spatial bounds,
cutoff-horizon lower bounds, two-trajectory/time stability, continuity, and locality for the
implicit state-dependent delay relation $\mathfrak{c}\tau = \lVert z - x(t - \tau) \rVert$.

## Main declarations

* `existsUnique_stateDelayEq`: unique solvability in $\tau \ge 0$ of
  `stateDelayEq c x z t τ` whenever $x$ is $s$-Lipschitz on $(-\infty, t]$ with $s < c$.
* `delayTime`: canonical nonnegative selector solving
  `stateDelayEq c x z t τ`, together with `delayTime_def`, `delayTime_nonneg`,
  `stateDelayEq_delayTime`, `mul_delayTime_eq`, `eq_delayTime_of_stateDelayEq`,
  `delayTime_self`, `sub_delayTime_le`, `delayTime_le_sub_pos`, and
  `sub_pos_div_le_delayTime`.
* `delayTime_le_posDiam_div`, `norm_delayed_sub_pos_le`,
  `norm_delayed_sub_other_le`: finite-agent spatial diameter delay bounds.
* `sub_delayTime_ge_neg_cutoffHorizon`,
  `sub_delayTime_ge_neg_cutoffHorizon_of_inVelSpace`: lower bounds on
  $t - \tau_{ij}(t)$ by $-S(T)$ via `-cutoffHorizon c s (posDiam x 0) T`.
* `abs_delayTime_sub_delayTime_time_traj_le`,
  `abs_delayTime_sub_delayTime_le`,
  `abs_delayTime_sub_delayTime_le_of_bound`,
  `norm_delayed_sub_delayed_le`,
  `norm_delayed_sub_delayed_le'`,
  `abs_delayTime_sub_delayTime_same_le`,
  `continuousOn_delayTime`,
  `delayTime_congr_on`,
  `delayTime_witness_nondegenerate`: two-trajectory stability, continuity,
  past-horizon locality, and non-degenerate positive delay witness.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 3: `\label{lem:tau}` (`existsUnique_stateDelayEq`),
  `\label{lem:tauij}` (`delayTime_le_posDiam_div`), and the cutoff-horizon lower bound
  preceding Section 4 (`sub_delayTime_ge_neg_cutoffHorizon`).
* Section 5: `\label{lem:gamma-gamma}` (`norm_delayed_sub_delayed_le`,
  `abs_delayTime_sub_delayTime_le`) and `\label{eq:tau_gamma}` (`delayTime`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2112_12806

private lemma lipConst_nonneg_of_Iic {d : ℕ} {s t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|) : 0 ≤ s := by
  have h := hx (t - 1) (by linarith) t le_rfl
  have hab : |t - 1 - t| = 1 := by norm_num
  rw [hab, mul_one] at h
  exact (norm_nonneg _).trans h

private lemma stateDelayEq_unique {d : ℕ} {c s t τ₁ τ₂ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d)} (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁ : stateDelayEq c x z t τ₁)
    (hτ₂0 : 0 ≤ τ₂) (hτ₂ : stateDelayEq c x z t τ₂) : τ₁ = τ₂ := by
  have hs0 : 0 ≤ s := lipConst_nonneg_of_Iic hx
  have hc0 : 0 < c := hs0.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  rw [stateDelayEq_iff] at hτ₁ hτ₂
  have hdiff : c * |τ₁ - τ₂| ≤ s * |τ₁ - τ₂| := by
    calc
      c * |τ₁ - τ₂| = |c * τ₁ - c * τ₂| := by
        rw [← mul_sub, abs_mul, abs_of_pos hc0]
      _ = |‖z - x (t - τ₁)‖ - ‖z - x (t - τ₂)‖| := by rw [hτ₁, hτ₂]
      _ ≤ ‖(z - x (t - τ₁)) - (z - x (t - τ₂))‖ := abs_norm_sub_norm_le _ _
      _ = ‖x (t - τ₂) - x (t - τ₁)‖ := by
        congr 1; abel
      _ ≤ s * |(t - τ₂) - (t - τ₁)| := hx (t - τ₂) (by linarith) (t - τ₁) (by linarith)
      _ = s * |τ₁ - τ₂| := by
        congr 2; ring_nf
  have hle : |τ₁ - τ₂| ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

section ExistenceUniqueness

/-- For a trajectory `x` that is `s`-Lipschitz on `(-∞, t]` with `s < c`, the implicit delay
equation `c * τ = ‖z - x (t - τ)‖` admits a unique nonnegative solution `τ ≥ 0`. -/
theorem existsUnique_stateDelayEq {d : ℕ} {c s t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (z : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|) :
    ∃! τ : ℝ, 0 ≤ τ ∧ stateDelayEq c x z t τ := by
  have hs0 : 0 ≤ s := lipConst_nonneg_of_Iic hx
  have hcs : 0 < c - s := sub_pos.mpr hsc
  let B : ℝ := ‖z - x t‖ / (c - s) + 1
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos (div_nonneg (norm_nonneg _) hcs.le) zero_lt_one
  have h0B : (0 : ℝ) ≤ B := hB_pos.le
  let g : ℝ → ℝ := fun τ ↦ c * τ - ‖z - x (t - τ)‖
  have hcont_x : ContinuousOn (fun τ ↦ x (t - τ)) (Icc 0 B) := by
    have hlip : LipschitzOnWith s.toNNReal (fun τ ↦ x (t - τ)) (Icc 0 B) := by
      refine LipschitzOnWith.of_dist_le_mul fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
      rw [Real.coe_toNNReal s hs0, dist_eq_norm, Real.dist_eq]
      refine (hx (t - τ₁) (by linarith [hτ₁.1]) (t - τ₂) (by linarith [hτ₂.1])).trans_eq ?_
      have heq : (t - τ₁) - (t - τ₂) = -(τ₁ - τ₂) := by ring
      rw [heq, abs_neg]
    exact hlip.continuousOn
  have hcont_g : ContinuousOn g (Icc 0 B) :=
    (continuous_const.mul continuous_id).continuousOn.sub
      (continuousOn_const.sub hcont_x).norm
  have hg0 : g 0 ≤ 0 := by
    change c * 0 - ‖z - x (t - 0)‖ ≤ 0
    simp [norm_nonneg]
  have hxB : ‖x t - x (t - B)‖ ≤ s * B := by
    have h := hx t le_rfl (t - B) (by linarith)
    have hsub : t - (t - B) = B := by ring
    rwa [hsub, abs_of_nonneg h0B] at h
  have htri : ‖z - x (t - B)‖ ≤ ‖z - x t‖ + s * B := by
    calc
      ‖z - x (t - B)‖ = ‖(z - x t) + (x t - x (t - B))‖ := by
        congr 1; abel
      _ ≤ ‖z - x t‖ + ‖x t - x (t - B)‖ := norm_add_le _ _
      _ ≤ ‖z - x t‖ + s * B := add_le_add_right hxB _
  have hmul : (c - s) * B = ‖z - x t‖ + (c - s) := by
    dsimp [B]
    rw [mul_add, mul_div_cancel₀ _ hcs.ne', mul_one]
  have hgB : 0 ≤ g B := by
    change 0 ≤ c * B - ‖z - x (t - B)‖
    linarith
  obtain ⟨τ, hτ_mem, hgτ⟩ := intermediate_value_Icc h0B hcont_g ⟨hg0, hgB⟩
  refine ⟨τ, ⟨hτ_mem.1, ?_⟩, fun τ' ⟨hτ'0, hτ'⟩ ↦ ?_⟩
  · rw [stateDelayEq_iff]
    exact sub_eq_zero.mp hgτ
  · exact stateDelayEq_unique hsc hx hτ'0 hτ' hτ_mem.1 ((stateDelayEq_iff _ _ _ _ _).mpr
      (sub_eq_zero.mp hgτ))

end ExistenceUniqueness

section DelayTimeAPI

/-- Canonical nonnegative delay `τ ≥ 0` solving `c * τ = ‖z - x (t - τ)‖`, returning `0` when
no nonnegative solution exists. -/
noncomputable def delayTime {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ τ : ℝ, 0 ≤ τ ∧ stateDelayEq c x z t τ then h.choose else 0

/-- Definitional unfolding of `delayTime` as a classical `dite`. -/
lemma delayTime_def {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    delayTime c x z t =
      @dite ℝ (∃ τ : ℝ, 0 ≤ τ ∧ stateDelayEq c x z t τ) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- `delayTime` is unconditionally nonnegative. -/
lemma delayTime_nonneg {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 ≤ delayTime c x z t := by
  classical
  rw [delayTime_def]
  by_cases h : ∃ τ : ℝ, 0 ≤ τ ∧ stateDelayEq c x z t τ
  · rw [dite_eq_left h]
    exact h.choose_spec.1
  · rw [dite_eq_right h]

/-- Under `s`-Lipschitz continuity of `x` on `(-∞, t]` with `s < c`, `delayTime c x z t` solves
`stateDelayEq c x z t`. -/
lemma stateDelayEq_delayTime {d : ℕ} {c s t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (z : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|) :
    stateDelayEq c x z t (delayTime c x z t) := by
  classical
  have hex : ∃ τ : ℝ, 0 ≤ τ ∧ stateDelayEq c x z t τ :=
    (existsUnique_stateDelayEq z hsc hx).exists
  rw [delayTime_def, dite_eq_left hex]
  exact hex.choose_spec.2

/-- Equation `c * delayTime c x z t = ‖z - x (t - delayTime c x z t)‖` under `s < c` and
`s`-Lipschitz continuity of `x` on `(-∞, t]`. -/
lemma mul_delayTime_eq {d : ℕ} {c s t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (z : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|) :
    c * delayTime c x z t = ‖z - x (t - delayTime c x z t)‖ :=
  (stateDelayEq_iff c x z t _).mp (stateDelayEq_delayTime z hsc hx)

/-- Uniqueness characterization: any `τ ≥ 0` solving `stateDelayEq c x z t τ` equals
`delayTime c x z t` when `x` is `s`-Lipschitz on `(-∞, t]` with `s < c`. -/
lemma eq_delayTime_of_stateDelayEq {d : ℕ} {c s t τ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d)} (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|)
    (hτ0 : 0 ≤ τ) (hτ : stateDelayEq c x z t τ) :
    τ = delayTime c x z t :=
  stateDelayEq_unique hsc hx hτ0 hτ (delayTime_nonneg c x z t) (stateDelayEq_delayTime z hsc hx)

/-- At `z = x t`, the canonical delay vanishes whenever `x` is `s`-Lipschitz on `(-∞, t]` with
`s < c`. -/
lemma delayTime_self {d : ℕ} {c s t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|) :
    delayTime c x (x t) t = 0 :=
  (eq_delayTime_of_stateDelayEq hsc hx le_rfl (stateDelayEq_self_zero c x t)).symm

/-- Delayed evaluation time `t - delayTime c x z t` never exceeds `t`. -/
lemma sub_delayTime_le {d : ℕ} (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    t - delayTime c x z t ≤ t :=
  sub_le_self t (delayTime_nonneg c x z t)

/-- Upper bound `delayTime c x z t ≤ ‖z - x t‖ / (c - s)` under `s`-Lipschitz continuity of `x`
on `(-∞, t]` with `s < c`. -/
lemma delayTime_le_sub_pos {d : ℕ} {c s t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (z : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|) :
    delayTime c x z t ≤ ‖z - x t‖ / (c - s) := by
  have hcs : 0 < c - s := sub_pos.mpr hsc
  set τ : ℝ := delayTime c x z t
  have hτ0 : 0 ≤ τ := delayTime_nonneg c x z t
  have hmul : c * τ = ‖z - x (t - τ)‖ := mul_delayTime_eq z hsc hx
  have hlip : ‖x t - x (t - τ)‖ ≤ s * τ := by
    have h := hx t le_rfl (t - τ) (by linarith)
    have hsub : t - (t - τ) = τ := by ring
    rwa [hsub, abs_of_nonneg hτ0] at h
  have htri : c * τ ≤ ‖z - x t‖ + s * τ := by
    calc
      c * τ = ‖(z - x t) + (x t - x (t - τ))‖ := by
        rw [hmul]; congr 1; abel
      _ ≤ ‖z - x t‖ + ‖x t - x (t - τ)‖ := norm_add_le _ _
      _ ≤ ‖z - x t‖ + s * τ := add_le_add_right hlip _
  exact (le_div_iff₀ hcs).mpr (by linarith)

/-- Lower bound `‖z - x t‖ / (c + s) ≤ delayTime c x z t` under `s`-Lipschitz continuity of `x`
on `(-∞, t]` with `s < c`. -/
lemma sub_pos_div_le_delayTime {d : ℕ} {c s t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (z : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * |u - v|) :
    ‖z - x t‖ / (c + s) ≤ delayTime c x z t := by
  have hs0 : 0 ≤ s := lipConst_nonneg_of_Iic hx
  have hc_pos : 0 < c := hs0.trans_lt hsc
  have hcs_pos : 0 < c + s := add_pos_of_pos_of_nonneg hc_pos hs0
  set τ : ℝ := delayTime c x z t
  have hτ0 : 0 ≤ τ := delayTime_nonneg c x z t
  have hmul : c * τ = ‖z - x (t - τ)‖ := mul_delayTime_eq z hsc hx
  have hlip : ‖x (t - τ) - x t‖ ≤ s * τ := by
    have h := hx (t - τ) (by linarith) t le_rfl
    have hsub : (t - τ) - t = -τ := by ring
    rwa [hsub, abs_neg, abs_of_nonneg hτ0] at h
  have htri : ‖z - x t‖ ≤ (c + s) * τ := by
    calc
      ‖z - x t‖ = ‖(z - x (t - τ)) + (x (t - τ) - x t)‖ := by
        congr 1; abel
      _ ≤ ‖z - x (t - τ)‖ + ‖x (t - τ) - x t‖ := norm_add_le _ _
      _ ≤ c * τ + s * τ := by rw [hmul]; exact add_le_add_right hlip _
      _ = (c + s) * τ := by ring
  exact (div_le_iff₀ hcs_pos).mpr (by linarith)

end DelayTimeAPI

section DiameterBounds

/-- Pairwise delay upper bound `\tau_{ij}(t) ≤ d_x(t) / (c - s)` when agent `j`'s trajectory is
`s`-Lipschitz on `(-∞, t]` with `s < c`. -/
lemma delayTime_le_posDiam_div {N d : ℕ} {c s t : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (i j : Fin N) (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x j u - x j v‖ ≤ s * |u - v|) :
    delayTime c (x j) (x i t) t ≤ posDiam x t / (c - s) := by
  have hcs : 0 < c - s := sub_pos.mpr hsc
  exact (delayTime_le_sub_pos (x i t) hsc hx).trans
    (div_le_div_of_nonneg_right (norm_sub_le_posDiam x t i j) hcs.le)

/-- Spatial displacement of agent `j` over its state-dependent delay interval:
`‖x j (t - τ_{ij}(t)) - x j t‖ ≤ s * τ_{ij}(t)`. -/
lemma norm_delayed_sub_pos_le {N d : ℕ} {c s t : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (i j : Fin N)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x j u - x j v‖ ≤ s * |u - v|) :
    ‖x j (t - delayTime c (x j) (x i t) t) - x j t‖ ≤
      s * delayTime c (x j) (x i t) t := by
  set τ : ℝ := delayTime c (x j) (x i t) t
  have hτ0 : 0 ≤ τ := delayTime_nonneg c (x j) (x i t) t
  have h := hx (t - τ) (by linarith) t le_rfl
  have hsub : (t - τ) - t = -τ := by ring
  rwa [hsub, abs_neg, abs_of_nonneg hτ0] at h

/-- Delayed interaction distance bound `‖x j (t - τ_{ij}(t)) - x i t‖ ≤ (c / (c - s)) * d_x(t)`
when `x j` is `s`-Lipschitz on `(-∞, t]` with `s < c`. -/
lemma norm_delayed_sub_other_le {N d : ℕ} {c s t : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (i j : Fin N) (hsc : s < c)
    (hx : ∀ u ≤ t, ∀ v ≤ t, ‖x j u - x j v‖ ≤ s * |u - v|) :
    ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ ≤
      (c / (c - s)) * posDiam x t := by
  have hc0 : 0 < c := (lipConst_nonneg_of_Iic hx).trans_lt hsc
  rw [norm_sub_rev, ← mul_delayTime_eq (x i t) hsc hx]
  calc
    c * delayTime c (x j) (x i t) t ≤ c * (posDiam x t / (c - s)) :=
      mul_le_mul_of_nonneg_left (delayTime_le_posDiam_div i j hsc hx) hc0.le
    _ = (c / (c - s)) * posDiam x t := by ring

end DiameterBounds

section CutoffHorizonBounds

/-- Cutoff-horizon lower bound: for `t ∈ [0, T]`, `s`-Lipschitz trajectories on `(-∞, t]` with
`s < c`, and `d_x(t) ≤ d_x(0) + 2 s t`, every delayed time satisfies
`-cutoffHorizon c s (posDiam x 0) T ≤ t - delayTime c (x j) (x i t) t`. -/
theorem sub_delayTime_ge_neg_cutoffHorizon {N d : ℕ} {c s t T : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (i j : Fin N)
    (ht : t ∈ Icc 0 T) (hsc : s < c)
    (hx : ∀ k : Fin N, ∀ u ≤ t, ∀ v ≤ t, ‖x k u - x k v‖ ≤ s * |u - v|)
    (hd : posDiam x t ≤ posDiam x 0 + 2 * s * t) :
    -cutoffHorizon c s (posDiam x 0) T ≤ t - delayTime c (x j) (x i t) t := by
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hτ : delayTime c (x j) (x i t) t ≤ (posDiam x 0 + 2 * s * t) / (c - s) :=
    (delayTime_le_posDiam_div i j hsc (hx j)).trans (div_le_div_of_nonneg_right hd hcs.le)
  have h1 : -(c - 3 * s) * t ≤ max (-(c - 3 * s)) 0 * T := by
    calc
      -(c - 3 * s) * t ≤ max (-(c - 3 * s)) 0 * t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1
      _ ≤ max (-(c - 3 * s)) 0 * T := mul_le_mul_of_nonneg_left ht.2 (le_max_right _ _)
  rw [cutoffHorizon_def]
  have hdiv : -(posDiam x 0 + max (-(c - 3 * s)) 0 * T) / (c - s) ≤
      t - (posDiam x 0 + 2 * s * t) / (c - s) := by
    have hnum : -(posDiam x 0 + max (-(c - 3 * s)) 0 * T) ≤ (c - 3 * s) * t - posDiam x 0 := by
      linarith
    calc
      -(posDiam x 0 + max (-(c - 3 * s)) 0 * T) / (c - s)
          ≤ ((c - 3 * s) * t - posDiam x 0) / (c - s) :=
        div_le_div_of_nonneg_right hnum hcs.le
      _ = t - (posDiam x 0 + 2 * s * t) / (c - s) := by
        field_simp [hcs.ne']
        ring
  calc
    -((posDiam x 0 + max (-(c - 3 * s)) 0 * T) / (c - s))
        = -(posDiam x 0 + max (-(c - 3 * s)) 0 * T) / (c - s) := by ring
    _ ≤ t - (posDiam x 0 + 2 * s * t) / (c - s) := hdiv
    _ ≤ t - delayTime c (x j) (x i t) t := by linarith

/-- Trajectory `s`-Lipschitz continuity on `(-∞, t]` deduced from `s`-Lipschitz continuity on
`(-∞, 0]` and `HasDerivWithinAt` on `[0, t]` with derivative bounded by `s`. -/
lemma norm_sub_le_of_ic_hasDerivWithinAt {d : ℕ} {s t : ℝ}
    {x v : ℝ → EuclideanSpace ℝ (Fin d)} (ht : 0 ≤ t)
    (hx_ic : ∀ u ≤ 0, ∀ w ≤ 0, ‖x u - x w‖ ≤ s * |u - w|)
    (hderiv : ∀ u ∈ Icc 0 t, HasDerivWithinAt x (v u) (Icc 0 t) u)
    (hv : ∀ u ∈ Icc 0 t, ‖v u‖ ≤ s) :
    ∀ u ≤ t, ∀ w ≤ t, ‖x u - x w‖ ≤ s * |u - w| := by
  have hIcc : ∀ u ∈ Icc 0 t, ∀ w ∈ Icc 0 t, ‖x u - x w‖ ≤ s * |u - w| := by
    intro u hu w hw
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hv hw hu
  intro u hu w hw
  by_cases hu0 : u ≤ 0 <;> by_cases hw0 : w ≤ 0
  · exact hx_ic u hu0 w hw0
  · have hw' : w ∈ Icc 0 t := ⟨(not_le.mp hw0).le, hw⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
    calc
      ‖x u - x w‖ ≤ ‖x u - x 0‖ + ‖x 0 - x w‖ := by
        calc
          ‖x u - x w‖ = ‖(x u - x 0) + (x 0 - x w)‖ := by
            congr 1; abel
          _ ≤ ‖x u - x 0‖ + ‖x 0 - x w‖ := norm_add_le _ _
      _ ≤ s * |u - 0| + s * |0 - w| := add_le_add (hx_ic u hu0 0 le_rfl) (hIcc 0 h0_mem w hw')
      _ = s * |u - w| := by
        rw [sub_zero, zero_sub, abs_neg, abs_of_nonpos hu0, abs_of_nonneg hw'.1, abs_sub_comm,
          abs_of_nonneg (by linarith [hu0, hw'.1])]
        ring
  · have hu' : u ∈ Icc 0 t := ⟨(not_le.mp hu0).le, hu⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
    calc
      ‖x u - x w‖ ≤ ‖x u - x 0‖ + ‖x 0 - x w‖ := by
        calc
          ‖x u - x w‖ = ‖(x u - x 0) + (x 0 - x w)‖ := by
            congr 1; abel
          _ ≤ ‖x u - x 0‖ + ‖x 0 - x w‖ := norm_add_le _ _
      _ ≤ s * |u - 0| + s * |0 - w| := add_le_add (hIcc u hu' 0 h0_mem) (hx_ic 0 le_rfl w hw0)
      _ = s * |u - w| := by
        rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hu'.1, abs_of_nonpos hw0,
          abs_of_nonneg (by linarith [hu'.1, hw0])]
        ring
  · exact hIcc u ⟨(not_le.mp hu0).le, hu⟩ w ⟨(not_le.mp hw0).le, hw⟩

/-- Velocity-space variant of `sub_delayTime_ge_neg_cutoffHorizon`: when `v ∈ InVelSpace s t v`,
initial positions on `(-∞, 0]` are `s`-Lipschitz, and `x'` equals `v` on `[0, t]`, every delayed
evaluation time lies above `-cutoffHorizon c s (posDiam x 0) T`. -/
theorem sub_delayTime_ge_neg_cutoffHorizon_of_inVelSpace {N d : ℕ} {c s t T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (i j : Fin N)
    (ht : t ∈ Icc 0 T) (hsc : s < c) (hv : InVelSpace s t v)
    (hx_ic : ∀ k : Fin N, ∀ u ≤ 0, ∀ w ≤ 0, ‖x k u - x k w‖ ≤ s * |u - w|)
    (hderiv : ∀ k : Fin N, ∀ u ∈ Icc 0 t, HasDerivWithinAt (x k) (v k u) (Icc 0 t) u) :
    -cutoffHorizon c s (posDiam x 0) T ≤ t - delayTime c (x j) (x i t) t := by
  have hs0 : 0 ≤ s := (norm_nonneg (v i t)).trans (hv.norm_le i le_rfl)
  have hx : ∀ k : Fin N, ∀ u ≤ t, ∀ w ≤ t, ‖x k u - x k w‖ ≤ s * |u - w| := fun k ↦
    norm_sub_le_of_ic_hasDerivWithinAt ht.1 (hx_ic k) (hderiv k)
      fun u hu ↦ hv.norm_le k hu.2
  have hv_cont : ∀ k : Fin N, ContinuousOn (v k) (Icc 0 t) :=
    fun k ↦ (hv.continuousOn k).mono Icc_subset_Iic_self
  have hpos := posDiam_le_add_integral_velDiam (T := t) ⟨ht.1, le_rfl⟩ hv_cont hderiv
  have hint_dv : IntervalIntegrable (velDiam v) volume 0 t :=
    ((velDiam_continuousOn hv_cont).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hint_le : ∫ u in (0 : ℝ)..t, velDiam v u ≤ 2 * s * t := by
    have hconst : (∫ _ in (0 : ℝ)..t, (2 * s : ℝ)) = 2 * s * t := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    refine (intervalIntegral.integral_mono_on ht.1 hint_dv intervalIntegrable_const
      fun u hu ↦ ?_).trans_eq hconst
    exact (velDiam_le_two_mul_velRadius v u).trans
      (mul_le_mul_of_nonneg_left (hv.velRadius_le hs0 hu.2) zero_le_two)
  exact sub_delayTime_ge_neg_cutoffHorizon i j ht hsc hx (hpos.trans (add_le_add_right hint_le _))

end CutoffHorizonBounds

section StabilityContinuityLocality

/-- Joint stability of `delayTime` with respect to trajectory perturbation, target point `z`, and
evaluation time `t`. -/
theorem abs_delayTime_sub_delayTime_time_traj_le {d : ℕ} {c s T t₁ t₂ : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} (z₁ z₂ : EuclideanSpace ℝ (Fin d))
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) (hsc : s < c)
    (hx₁ : ∀ u ≤ T, ∀ v ≤ T, ‖x₁ u - x₁ v‖ ≤ s * |u - v|)
    (hx₂ : ∀ u ≤ T, ∀ v ≤ T, ‖x₂ u - x₂ v‖ ≤ s * |u - v|) :
    |delayTime c x₁ z₁ t₁ - delayTime c x₂ z₂ t₂| ≤
      (‖z₁ - z₂‖ + ‖x₁ (t₁ - delayTime c x₁ z₁ t₁) - x₂ (t₁ - delayTime c x₁ z₁ t₁)‖ +
        s * |t₁ - t₂|) / (c - s) := by
  have hs0 : 0 ≤ s := lipConst_nonneg_of_Iic hx₁
  have hc0 : 0 < c := hs0.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hx₁' : ∀ u ≤ t₁, ∀ v ≤ t₁, ‖x₁ u - x₁ v‖ ≤ s * |u - v| :=
    fun u hu v hv ↦ hx₁ u (hu.trans ht₁) v (hv.trans ht₁)
  have hx₂' : ∀ u ≤ t₂, ∀ v ≤ t₂, ‖x₂ u - x₂ v‖ ≤ s * |u - v| :=
    fun u hu v hv ↦ hx₂ u (hu.trans ht₂) v (hv.trans ht₂)
  set τ₁ : ℝ := delayTime c x₁ z₁ t₁
  set τ₂ : ℝ := delayTime c x₂ z₂ t₂
  have hτ₁0 : 0 ≤ τ₁ := delayTime_nonneg c x₁ z₁ t₁
  have hτ₂0 : 0 ≤ τ₂ := delayTime_nonneg c x₂ z₂ t₂
  have hmul₁ : c * τ₁ = ‖z₁ - x₁ (t₁ - τ₁)‖ := mul_delayTime_eq z₁ hsc hx₁'
  have hmul₂ : c * τ₂ = ‖z₂ - x₂ (t₂ - τ₂)‖ := mul_delayTime_eq z₂ hsc hx₂'
  have hx₂_lip : ‖x₂ (t₁ - τ₁) - x₂ (t₂ - τ₂)‖ ≤ s * |t₁ - t₂| + s * |τ₁ - τ₂| := by
    have h := hx₂ (t₁ - τ₁) (by linarith) (t₂ - τ₂) (by linarith)
    have htri : |(t₁ - τ₁) - (t₂ - τ₂)| ≤ |t₁ - t₂| + |τ₁ - τ₂| := by
      have heq : (t₁ - τ₁) - (t₂ - τ₂) = (t₁ - t₂) - (τ₁ - τ₂) := by ring
      rw [heq]
      exact abs_sub _ _
    exact h.trans (by
      calc
        s * |(t₁ - τ₁) - (t₂ - τ₂)| ≤ s * (|t₁ - t₂| + |τ₁ - τ₂|) :=
          mul_le_mul_of_nonneg_left htri hs0
        _ = s * |t₁ - t₂| + s * |τ₁ - τ₂| := by ring)
  have hdiff : c * |τ₁ - τ₂| ≤
      ‖z₁ - z₂‖ + ‖x₁ (t₁ - τ₁) - x₂ (t₁ - τ₁)‖ + s * |t₁ - t₂| + s * |τ₁ - τ₂| := by
    calc
      c * |τ₁ - τ₂| = |c * τ₁ - c * τ₂| := by
        rw [← mul_sub, abs_mul, abs_of_pos hc0]
      _ = |‖z₁ - x₁ (t₁ - τ₁)‖ - ‖z₂ - x₂ (t₂ - τ₂)‖| := by rw [hmul₁, hmul₂]
      _ ≤ ‖(z₁ - x₁ (t₁ - τ₁)) - (z₂ - x₂ (t₂ - τ₂))‖ := abs_norm_sub_norm_le _ _
      _ = ‖(z₁ - z₂) - ((x₁ (t₁ - τ₁) - x₂ (t₁ - τ₁)) + (x₂ (t₁ - τ₁) - x₂ (t₂ - τ₂)))‖ := by
        congr 1; abel
      _ ≤ ‖z₁ - z₂‖ + ‖(x₁ (t₁ - τ₁) - x₂ (t₁ - τ₁)) + (x₂ (t₁ - τ₁) - x₂ (t₂ - τ₂))‖ :=
        norm_sub_le _ _
      _ ≤ ‖z₁ - z₂‖ + (‖x₁ (t₁ - τ₁) - x₂ (t₁ - τ₁)‖ + ‖x₂ (t₁ - τ₁) - x₂ (t₂ - τ₂)‖) :=
        add_le_add_right (norm_add_le _ _) _
      _ ≤ ‖z₁ - z₂‖ + (‖x₁ (t₁ - τ₁) - x₂ (t₁ - τ₁)‖ + (s * |t₁ - t₂| + s * |τ₁ - τ₂|)) :=
        add_le_add_right (add_le_add_right hx₂_lip _) _
      _ = ‖z₁ - z₂‖ + ‖x₁ (t₁ - τ₁) - x₂ (t₁ - τ₁)‖ + s * |t₁ - t₂| + s * |τ₁ - τ₂| := by ring
  exact (le_div_iff₀ hcs).mpr (by linarith)

/-- Equal-time trajectory and target stability estimate for `delayTime`. -/
lemma abs_delayTime_sub_delayTime_le {d : ℕ} {c s t : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx₁ : ∀ u ≤ t, ∀ v ≤ t, ‖x₁ u - x₁ v‖ ≤ s * |u - v|)
    (hx₂ : ∀ u ≤ t, ∀ v ≤ t, ‖x₂ u - x₂ v‖ ≤ s * |u - v|) :
    |delayTime c x₁ z₁ t - delayTime c x₂ z₂ t| ≤
      (‖z₁ - z₂‖ + ‖x₁ (t - delayTime c x₁ z₁ t) - x₂ (t - delayTime c x₁ z₁ t)‖) /
        (c - s) := by
  have h := abs_delayTime_sub_delayTime_time_traj_le z₁ z₂ le_rfl le_rfl hsc hx₁ hx₂
  simpa [sub_self, abs_zero, mul_zero, add_zero] using h

/-- Uniform-bound specialization of `abs_delayTime_sub_delayTime_le` on `[a, t]`. -/
lemma abs_delayTime_sub_delayTime_le_of_bound {d : ℕ} {c s a t M : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx₁ : ∀ u ≤ t, ∀ v ≤ t, ‖x₁ u - x₁ v‖ ≤ s * |u - v|)
    (hx₂ : ∀ u ≤ t, ∀ v ≤ t, ‖x₂ u - x₂ v‖ ≤ s * |u - v|)
    (ha : a ≤ t - delayTime c x₁ z₁ t)
    (hbound : ∀ u ∈ Icc a t, ‖x₁ u - x₂ u‖ ≤ M) :
    |delayTime c x₁ z₁ t - delayTime c x₂ z₂ t| ≤ (‖z₁ - z₂‖ + M) / (c - s) := by
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hmem : t - delayTime c x₁ z₁ t ∈ Icc a t := ⟨ha, sub_delayTime_le c x₁ z₁ t⟩
  exact (abs_delayTime_sub_delayTime_le z₁ z₂ hsc hx₁ hx₂).trans
    (div_le_div_of_nonneg_right (add_le_add_right (hbound _ hmem) _) hcs.le)

/-- Stability of delayed trajectory evaluations `\Gamma_{t, z}[x] = x(t - delayTime c x z t)`:
sharp `(c / (c - s)) * (‖x₁ (t - τ₁) - x₂ (t - τ₁)‖ + (s / c) * ‖z₁ - z₂‖)` estimate. -/
theorem norm_delayed_sub_delayed_le {d : ℕ} {c s t : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx₁ : ∀ u ≤ t, ∀ v ≤ t, ‖x₁ u - x₁ v‖ ≤ s * |u - v|)
    (hx₂ : ∀ u ≤ t, ∀ v ≤ t, ‖x₂ u - x₂ v‖ ≤ s * |u - v|) :
    ‖x₁ (t - delayTime c x₁ z₁ t) - x₂ (t - delayTime c x₂ z₂ t)‖ ≤
      (c / (c - s)) *
        (‖x₁ (t - delayTime c x₁ z₁ t) - x₂ (t - delayTime c x₁ z₁ t)‖ +
          (s / c) * ‖z₁ - z₂‖) := by
  have hs0 : 0 ≤ s := lipConst_nonneg_of_Iic hx₁
  have hc0 : 0 < c := hs0.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  set τ₁ : ℝ := delayTime c x₁ z₁ t
  set τ₂ : ℝ := delayTime c x₂ z₂ t
  have hτ₁0 : 0 ≤ τ₁ := delayTime_nonneg c x₁ z₁ t
  have hτ₂0 : 0 ≤ τ₂ := delayTime_nonneg c x₂ z₂ t
  have hx₂_lip : ‖x₂ (t - τ₁) - x₂ (t - τ₂)‖ ≤ s * |τ₁ - τ₂| := by
    have h := hx₂ (t - τ₁) (by linarith) (t - τ₂) (by linarith)
    refine h.trans_eq ?_
    have heq : (t - τ₁) - (t - τ₂) = -(τ₁ - τ₂) := by ring
    rw [heq, abs_neg]
  have hτ_le := abs_delayTime_sub_delayTime_le z₁ z₂ hsc hx₁ hx₂
  calc
    ‖x₁ (t - τ₁) - x₂ (t - τ₂)‖
        = ‖(x₁ (t - τ₁) - x₂ (t - τ₁)) + (x₂ (t - τ₁) - x₂ (t - τ₂))‖ := by
          congr 1; abel
    _ ≤ ‖x₁ (t - τ₁) - x₂ (t - τ₁)‖ + ‖x₂ (t - τ₁) - x₂ (t - τ₂)‖ := norm_add_le _ _
    _ ≤ ‖x₁ (t - τ₁) - x₂ (t - τ₁)‖ + s * |τ₁ - τ₂| := add_le_add_right hx₂_lip _
    _ ≤ ‖x₁ (t - τ₁) - x₂ (t - τ₁)‖ +
          s * ((‖z₁ - z₂‖ + ‖x₁ (t - τ₁) - x₂ (t - τ₁)‖) / (c - s)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hτ_le hs0) _
    _ = (c / (c - s)) * (‖x₁ (t - τ₁) - x₂ (t - τ₁)‖ + (s / c) * ‖z₁ - z₂‖) := by
        field_simp [hc0.ne', hcs.ne']
        ring

/-- Simplified stability bound on delayed trajectory evaluations replacing `s / c` by `1`. -/
lemma norm_delayed_sub_delayed_le' {d : ℕ} {c s t : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx₁ : ∀ u ≤ t, ∀ v ≤ t, ‖x₁ u - x₁ v‖ ≤ s * |u - v|)
    (hx₂ : ∀ u ≤ t, ∀ v ≤ t, ‖x₂ u - x₂ v‖ ≤ s * |u - v|) :
    ‖x₁ (t - delayTime c x₁ z₁ t) - x₂ (t - delayTime c x₂ z₂ t)‖ ≤
      (c / (c - s)) * (‖x₁ (t - delayTime c x₁ z₁ t) - x₂ (t - delayTime c x₁ z₁ t)‖ +
        ‖z₁ - z₂‖) := by
  have hs0 : 0 ≤ s := lipConst_nonneg_of_Iic hx₁
  have hc0 : 0 < c := hs0.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hsc_div : s / c ≤ 1 := div_le_one_of_le₀ hsc.le hc0.le
  refine (norm_delayed_sub_delayed_le z₁ z₂ hsc hx₁ hx₂).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc0.le hcs.le)
  exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hsc_div) _

/-- Lipschitz dependence of `delayTime c x z t` on `(z, t)` for a fixed trajectory `x`. -/
lemma abs_delayTime_sub_delayTime_same_le {d : ℕ} {c s T t₁ t₂ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (z₁ z₂ : EuclideanSpace ℝ (Fin d))
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) (hsc : s < c)
    (hx : ∀ u ≤ T, ∀ v ≤ T, ‖x u - x v‖ ≤ s * |u - v|) :
    |delayTime c x z₁ t₁ - delayTime c x z₂ t₂| ≤ (‖z₁ - z₂‖ + s * |t₁ - t₂|) / (c - s) := by
  have h := abs_delayTime_sub_delayTime_time_traj_le z₁ z₂ ht₁ ht₂ hsc hx hx
  simpa only [sub_self, norm_zero, add_zero] using h

/-- If `z` is continuous on `S ⊆ (-∞, T]` and `x` is `s`-Lipschitz on `(-∞, T]` with `s < c`,
then both `t ↦ delayTime c x (z t) t` and `t ↦ x (t - delayTime c x (z t) t)` are continuous on
`S`. -/
theorem continuousOn_delayTime {d : ℕ} {c s T : ℝ} {S : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hS : S ⊆ Iic T) (hsc : s < c)
    (hx : ∀ u ≤ T, ∀ v ≤ T, ‖x u - x v‖ ≤ s * |u - v|)
    (hz : ContinuousOn z S) :
    ContinuousOn (fun t ↦ delayTime c x (z t) t) S ∧
      ContinuousOn (fun t ↦ x (t - delayTime c x (z t) t)) S := by
  have hs0 : 0 ≤ s := lipConst_nonneg_of_Iic hx
  have hτ_cont : ContinuousOn (fun t ↦ delayTime c x (z t) t) S := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hnonneg : ∀ᶠ t in 𝓝[S] t₀, 0 ≤ ‖delayTime c x (z t) t - delayTime c x (z t₀) t₀‖ :=
      Eventually.of_forall fun _ ↦ norm_nonneg _
    have hle : ∀ᶠ t in 𝓝[S] t₀,
        ‖delayTime c x (z t) t - delayTime c x (z t₀) t₀‖ ≤
          (‖z t - z t₀‖ + s * |t - t₀|) / (c - s) := by
      refine eventually_mem_nhdsWithin.mono fun t ht ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_delayTime_sub_delayTime_same_le (z t) (z t₀) (hS ht) (hS ht₀) hsc hx
    have hlim : Tendsto (fun t ↦ (‖z t - z t₀‖ + s * |t - t₀|) / (c - s)) (𝓝[S] t₀) (𝓝 0) := by
      have hz_sub : ContinuousWithinAt (fun t ↦ z t - z t₀) S t₀ :=
        (hz t₀ ht₀).sub continuousWithinAt_const
      have hz_lim : Tendsto (fun t ↦ ‖z t - z t₀‖) (𝓝[S] t₀) (𝓝 0) := by
        have h := hz_sub.norm
        rw [ContinuousWithinAt, sub_self, norm_zero] at h
        exact h
      have ht_sub : ContinuousWithinAt (fun t ↦ t - t₀) S t₀ :=
        continuousWithinAt_id.sub continuousWithinAt_const
      have ht_lim : Tendsto (fun t ↦ s * |t - t₀|) (𝓝[S] t₀) (𝓝 0) := by
        simpa only [sub_self, abs_zero, mul_zero] using tendsto_const_nhds.mul ht_sub.abs
      have hsum := (hz_lim.add ht_lim).div_const (c - s)
      simpa only [add_zero, zero_div] using hsum
    exact squeeze_zero' hnonneg hle hlim
  refine ⟨hτ_cont, ?_⟩
  have hx_cont : ContinuousOn x (Iic T) :=
    (LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rw [Real.coe_toNNReal s hs0, dist_eq_norm, Real.dist_eq]
      exact hx u hu v hv).continuousOn
  have hmaps : MapsTo (fun t ↦ t - delayTime c x (z t) t) S (Iic T) :=
    fun t ht ↦ (sub_delayTime_le c x (z t) t).trans (hS ht)
  exact hx_cont.comp (continuousOn_id.sub hτ_cont) hmaps

/-- Past-horizon locality: if `x₁` and `x₂` agree on `[a, t]`, both are `s`-Lipschitz on
`(-∞, t]` with `s < c`, and `a ≤ t - delayTime c x₁ z t`, then their canonical delays at
`(z, t)` coincide. -/
lemma delayTime_congr_on {d : ℕ} {c s a t : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} (z : EuclideanSpace ℝ (Fin d)) (hsc : s < c)
    (hx₁ : ∀ u ≤ t, ∀ v ≤ t, ‖x₁ u - x₁ v‖ ≤ s * |u - v|)
    (hx₂ : ∀ u ≤ t, ∀ v ≤ t, ‖x₂ u - x₂ v‖ ≤ s * |u - v|)
    (heq : EqOn x₁ x₂ (Icc a t))
    (ha : a ≤ t - delayTime c x₁ z t) :
    delayTime c x₁ z t = delayTime c x₂ z t := by
  set τ₁ : ℝ := delayTime c x₁ z t
  have hmem : t - τ₁ ∈ Icc a t := ⟨ha, sub_delayTime_le c x₁ z t⟩
  have hstate : stateDelayEq c x₂ z t τ₁ := by
    rw [stateDelayEq_iff, ← heq hmem]
    exact mul_delayTime_eq z hsc hx₁
  exact eq_delayTime_of_stateDelayEq hsc hx₂ (delayTime_nonneg c x₁ z t) hstate

/-- Non-degenerate concrete witness showing `delayTime` takes strictly positive values on
moving `1`-Lipschitz trajectories with propagation speed `c = 2`. -/
theorem delayTime_witness_nondegenerate :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)),
      x 0 ≠ x 1 ∧
      (∀ u v : ℝ, ‖x u - x v‖ ≤ 1 * |u - v|) ∧
      delayTime 2 x z 0 = 3 ∧ 0 < delayTime 2 x z 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ u • e₀
  let z : EuclideanSpace ℝ (Fin 1) := (3 : ℝ) • e₀
  have hlip : ∀ u v : ℝ, ‖x u - x v‖ ≤ 1 * |u - v| := by
    intro u v
    change ‖u • e₀ - v • e₀‖ ≤ 1 * |u - v|
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one, one_mul]
  have hne : x 0 ≠ x 1 := by
    intro heq
    have hnorm : ‖x 0 - x 1‖ = 0 := by rw [heq, sub_self, norm_zero]
    have h1 : ‖x 0 - x 1‖ = 1 := by
      change ‖(0 : ℝ) • e₀ - (1 : ℝ) • e₀‖ = 1
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀]
      norm_num
    linarith
  have hst : stateDelayEq 2 x z 0 3 := by
    rw [stateDelayEq_iff]
    change (2 : ℝ) * 3 = ‖(3 : ℝ) • e₀ - (0 - (3 : ℝ)) • e₀‖
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀]
    norm_num
  have hτ : delayTime 2 x z 0 = 3 :=
    (eq_delayTime_of_stateDelayEq (c := 2) (s := 1) (t := 0) (by norm_num)
      (fun u _ v _ ↦ hlip u v) (by norm_num) hst).symm
  refine ⟨x, z, hne, hlip, hτ, by linarith⟩

end StabilityContinuityLocality

end Papers.arxiv_2112_12806
