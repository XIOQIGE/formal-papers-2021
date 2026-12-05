module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Yashina, A. G. Tatashev, M. J.
   Fomina, "Discrete two-contour system with co-directional movement", arXiv:2104.09544,
   https://arxiv.org/abs/2104.09544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_09544.CycleRecurrence
public import «Papers».arxiv_2104_09544.FreeMovement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Criterion for Resulting in a State of Collapse (Theorem 3)

This module formalizes Section 7 (Theorem 3) of Yashina, Tatashev, and Fomina (`arXiv:2104.09544`),
establishing the exact necessary and sufficient condition for the discrete two-contour system to
result in a state of collapse from every admissible initial state, together with zero asymptotic
average cluster velocities `v₁ = v₂ = 0`.

## Main declarations

- `Papers.«arxiv-2104.09544».both_advance_segment`: Multi-step segment lemma when neither cluster
  is delayed.
- `Papers.«arxiv-2104.09544».fst_hold_snd_advance`: Multi-step segment lemma when cluster 1 is
  held at a node while cluster 2 advances.
- `Papers.«arxiv-2104.09544».fst_advance_snd_hold`: Multi-step segment lemma when cluster 1
  advances while cluster 2 is held at a node.
- `Papers.«arxiv-2104.09544».theorem3_collapse_criterion`: Exact collapse criterion (`d < l₁`
  and `n - d < l₂`) with zero average velocities `v₁ = v₂ = 0`.
- `Papers.«arxiv-2104.09544».theorem3_of_gt_sub`: The paper's stated condition `(3)` (`n - d < l₁`)
  implies universal collapse with `v₁ = v₂ = 0`.

## Source correspondence

- Section 7, Theorem 3 (`archiv-2-CM.tex:217-228`): criterion for resulting in a state of
  collapse via Lemma 2 and trajectories from `(l₁, 0)`, `(0, l₂)`, `(d + l₁, d)`, and `(d, d + l₂)`.

## Formalization notes

- In `archiv-2-CM.tex:217-218`, Theorem 3 states that collapse occurs from every initial state if
  and only if `l₁ > n - d` (Eq. (3)). Because `l₁ ≤ l₂`, collapse states also exist when
  `d < l₁ ≤ n - d < l₂` (namely `(d - 1, -1)` in 0-indexed coordinates). Here
  `theorem3_collapse_criterion` proves the exact iff condition `d < l₁ ∧ n - d < l₂`, while
  `theorem3_of_gt_sub` records the sufficiency of `n - d < l₁`. See `README.md`
  (`## Formalization Notes`) and `ErrataCounterexamples.lean`.
-/

namespace Papers.arxiv_2104_09544

open Filter Topology

public section

/-! ### Reusable multi-step trajectory segment lemmas -/

/-- If neither cluster is delayed along `k` consecutive steps starting from `x₀`, both clusters
advance by `k` cells modulo `n`. -/
lemma both_advance_segment {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (k : ℕ)
    (hfree : ∀ j < k, ¬delayed1 d l₂ (x₀.1 + (j : ZMod n), x₀.2 + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (x₀.1 + (j : ZMod n), x₀.2 + (j : ZMod n))) :
    traj d l₁ l₂ x₀ k = (x₀.1 + (k : ZMod n), x₀.2 + (k : ZMod n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcur := ih (fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj))
    obtain ⟨hnd1, hnd2⟩ := hfree k (Nat.lt_succ_self k)
    rw [traj_succ, hcur]
    ext
    · rw [step_fst_of_not_delayed1 hnd1]
      push_cast
      ring
    · rw [step_snd_of_not_delayed2 hnd2]
      push_cast
      ring

/-- If cluster 1 is delayed while cluster 2 advances for `k` consecutive steps from `(a, y₀)`,
the trajectory reaches `(a, y₀ + k)`. -/
lemma fst_hold_snd_advance {n : ℕ} (d l₁ l₂ : ℕ) (a y₀ : ZMod n) (k : ℕ)
    (hseg : ∀ j < k, delayed1 d l₂ (a, y₀ + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (a, y₀ + (j : ZMod n))) :
    traj d l₁ l₂ (a, y₀) k = (a, y₀ + (k : ZMod n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcur := ih (fun j hj ↦ hseg j (Nat.lt_succ_of_lt hj))
    obtain ⟨hd1, hnd2⟩ := hseg k (Nat.lt_succ_self k)
    rw [traj_succ, hcur]
    ext
    · exact step_fst_of_delayed1 hd1
    · rw [step_snd_of_not_delayed2 hnd2]
      push_cast
      ring

/-- If cluster 1 advances while cluster 2 is delayed for `k` consecutive steps from `(x₀, b)`,
the trajectory reaches `(x₀ + k, b)`. -/
lemma fst_advance_snd_hold {n : ℕ} (d l₁ l₂ : ℕ) (x₀ b : ZMod n) (k : ℕ)
    (hseg : ∀ j < k, ¬delayed1 d l₂ (x₀ + (j : ZMod n), b) ∧
      delayed2 d l₁ (x₀ + (j : ZMod n), b)) :
    traj d l₁ l₂ (x₀, b) k = (x₀ + (k : ZMod n), b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcur := ih (fun j hj ↦ hseg j (Nat.lt_succ_of_lt hj))
    obtain ⟨hnd1, hd2⟩ := hseg k (Nat.lt_succ_self k)
    rw [traj_succ, hcur]
    ext
    · rw [step_fst_of_not_delayed1 hnd1]
      push_cast
      ring
    · exact step_snd_of_delayed2 hd2

/-! ### Private modular helpers for collapse trajectories -/

private lemma zmod_natCast_val_lt' {n k : ℕ} (hk : k < n) : ((k : ZMod n)).val = k := by
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_natCast_ne_neg_one {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n) :
    ((k : ZMod n)) ≠ -1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  rw [zmod_eq_neg_one_iff hn, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h
  omega

private lemma zmod_natCast_ne_d_sub_one {n d k : ℕ} (hd1 : 0 < d) (hd2 : d < n) (hk : k < n)
    (hne : k + 1 ≠ d) : ((k : ZMod n)) ≠ (d : ZMod n) - 1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk, zmod_val_d_sub_one hd1 hd2] at hval
  omega

private lemma not_delayed1_of_natCast {n d l₂ k : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : k + 1 < n) (hne : k + 1 ≠ d) (y : ZMod n) :
    ¬delayed1 d l₂ ((k : ZMod n), y) := by
  simp only [delayed1_iff, atNode1_iff, atNode2_iff]
  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
  · exact zmod_natCast_ne_neg_one hn hk h1
  · exact zmod_natCast_ne_d_sub_one hd1 hd2 (by omega) hne h2

private lemma not_delayed2_of_natCast {n d l₁ k : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : k + 1 < n) (hne : k + 1 ≠ d) (x : ZMod n) :
    ¬delayed2 d l₁ (x, (k : ZMod n)) := by
  simp only [delayed2_iff, atNode1_iff, atNode2_iff]
  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
  · exact zmod_natCast_ne_neg_one hn hk h1
  · exact zmod_natCast_ne_d_sub_one hd1 hd2 (by omega) hne h2

private lemma inCollapseFrom_of_isCollapseState {n d l₁ l₂ : ℕ} {x₀ : State n} {t : ℕ}
    (hcs : IsCollapseState d l₁ l₂ (traj d l₁ l₂ x₀ t)) :
    InCollapseFrom d l₁ l₂ x₀ t := by
  obtain ⟨_, hd1, hd2⟩ := (isCollapseState_def_iff d l₁ l₂ _).mp hcs
  have hfix : step d l₁ l₂ (traj d l₁ l₂ x₀ t) = traj d l₁ l₂ x₀ t := by
    ext
    · exact step_fst_of_delayed1 hd1
    · exact step_snd_of_delayed2 hd2
  have hconst : ∀ m, traj d l₁ l₂ x₀ (t + m) = traj d l₁ l₂ x₀ t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [← Nat.add_assoc, traj_succ, ih, hfix]
  rw [inCollapseFrom_iff]
  intro s hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [hconst m]
  exact ⟨hd1, hd2⟩

private lemma resultsInCollapse_of_traj_add {n d l₁ l₂ : ℕ} {x₀ : State n} (s : ℕ)
    (h : ResultsInCollapse d l₁ l₂ (traj d l₁ l₂ x₀ s)) :
    ResultsInCollapse d l₁ l₂ x₀ := by
  obtain ⟨t₂, ht₂⟩ := (resultsInCollapse_iff d l₁ l₂ _).mp h
  refine (resultsInCollapse_iff d l₁ l₂ x₀).mpr ⟨s + t₂, ?_⟩
  rw [inCollapseFrom_iff] at ht₂ ⊢
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_assoc, traj_add]
  exact ht₂ (t₂ + k) (Nat.le_add_right t₂ k)

/-! ### Trajectories from the four canonical post-delay states under collapse parameters -/

private lemma validParams_unpack {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) :
    2 ≤ n ∧ 0 < d ∧ d < n ∧ d ≤ n ∧ d ≤ n - d ∧ l₁ < n ∧ l₂ < n :=
  ⟨hp.two_le_n, hp.d_pos, hp.d_lt_n, le_of_lt hp.d_lt_n, hp.d_le_n_sub_d,
    lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n, hp.l₂_lt_n⟩

private lemma not_delayed_neg_one_l₂_sub_one {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_le : l₁ ≤ n - d) :
    ¬delayed1 d l₂ (-1, (l₂ : ZMod n) - 1) ∧ ¬delayed2 d l₁ (-1, (l₂ : ZMod n) - 1) := by
  obtain ⟨hn, hd1, hd2, _, _, _, hl₂⟩ := validParams_unpack hp
  have hl₂_pos : 0 < l₂ := lt_of_lt_of_le hp.l₁_pos hp.l₁_le_l₂
  refine ⟨?_, ?_⟩
  · simp only [delayed1_iff, atNode1_iff, atNode2_iff]
    rintro (⟨_, ho2⟩ | ⟨ha2, _⟩)
    · rw [occupiesNode1_iff, zmod_val_d_sub_one hl₂_pos hl₂] at ho2
      omega
    · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
        ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
  · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
    rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
    · have h0 : (l₂ : ZMod n) = 0 := by
        calc
          (l₂ : ZMod n) = ((l₂ : ZMod n) - 1) + 1 := by ring
          _ = (-1) + 1 := by rw [ha1]
          _ = 0 := by ring
      have hval := congrArg ZMod.val h0
      rw [zmod_natCast_val_lt' hl₂, ZMod.val_zero] at hval
      omega
    · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
      omega
    · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
        ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩

/-- From `(0, l₂)`, when `d < l₁` and `n - d < l₂`, the system reaches the collapse state
`(d - 1, -1)` in `d` steps. -/
private lemma canonical_zero_l₂_reaches_collapse {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hd_lt : d < l₁) (hnd_lt : n - d < l₂) :
    ResultsInCollapse d l₁ l₂ (0, (l₂ : ZMod n)) := by
  obtain ⟨hn, hd1, hd2, hd_le_n, h2d, _, hl₂⟩ := validParams_unpack hp
  have h1 := both_advance_segment d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) (n - l₂ - 1) (by
    intro j hj
    have hj_lt_d : j + 1 < d := by omega
    have hlj_lt : l₂ + j + 1 < n := by omega
    have hlj_gt_d : d < l₂ + j + 1 := by omega
    refine ⟨?_, ?_⟩
    · simpa using not_delayed1_of_natCast hn hd1 hd2 (by omega) (by omega)
        ((l₂ : ZMod n) + (j : ZMod n))
    · have hcast : (l₂ : ZMod n) + (j : ZMod n) = (((l₂ + j : ℕ) : ZMod n)) := by
        push_cast
        ring
      rw [hcast]
      exact not_delayed2_of_natCast hn hd1 hd2 hlj_lt (by omega) ((0 : ZMod n) + (j : ZMod n)))
  have hstate1 :
      traj d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) (n - l₂ - 1) =
        (((n - l₂ - 1 : ℕ) : ZMod n), -1) := by
    rw [h1]
    ext
    · simp
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      ring
  have h2 := fst_advance_snd_hold d l₁ l₂ (((n - l₂ - 1 : ℕ) : ZMod n)) (-1)
    (d - (n - l₂)) (by
      intro j hj
      have hcast :
          (((n - l₂ - 1 : ℕ) : ZMod n)) + (j : ZMod n) =
            (((n - l₂ - 1 + j : ℕ) : ZMod n)) := by
        push_cast
        ring
      rw [hcast]
      have hlt_d : n - l₂ - 1 + j + 1 < d := by omega
      refine ⟨not_delayed1_of_natCast hn hd1 hd2 (by omega) (by omega) (-1), ?_⟩
      simp only [delayed2_iff, atNode1_iff]
      refine Or.inl ⟨trivial, Or.inl ?_⟩
      rw [occupiesNode1_iff, zmod_natCast_val_lt' (by omega)]
      omega)
  have hstate2 :
      traj d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) (n - l₂ - 1 + (d - (n - l₂))) =
        ((d : ZMod n) - 1, -1) := by
    rw [traj_add, hstate1, h2]
    ext
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
      ring
    · rfl
  refine (resultsInCollapse_iff d l₁ l₂ _).mpr ⟨n - l₂ - 1 + (d - (n - l₂)), ?_⟩
  apply inCollapseFrom_of_isCollapseState
  rw [hstate2]
  exact isCollapseState_d_sub_one_neg_one hp hd_lt hnd_lt

/-- From `(l₁, 0)`, when `d < l₁` and `n - d < l₂`, the system reaches a collapse state
(either `(-1, d - 1)` when `n - d < l₁`, or via `(0, l₂)` when `l₁ ≤ n - d`). -/
private lemma canonical_l₁_zero_reaches_collapse {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hd_lt : d < l₁) (hnd_lt : n - d < l₂) :
    ResultsInCollapse d l₁ l₂ ((l₁ : ZMod n), 0) := by
  obtain ⟨hn, hd1, hd2, hd_le_n, h2d, hl₁, hl₂⟩ := validParams_unpack hp
  have h1 := both_advance_segment d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) (n - l₁ - 1) (by
    intro j hj
    have hlj_lt : l₁ + j + 1 < n := by omega
    have hlj_gt_d : d < l₁ + j + 1 := by omega
    have hcast : (l₁ : ZMod n) + (j : ZMod n) = (((l₁ + j : ℕ) : ZMod n)) := by
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · rw [hcast]
      exact not_delayed1_of_natCast hn hd1 hd2 hlj_lt (by omega) ((0 : ZMod n) + (j : ZMod n))
    · dsimp only
      rw [zero_add, hcast]
      by_cases hjd : j + 1 = d
      · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
        rintro (⟨ha1, _⟩ | ⟨_, ho2 | ha2⟩)
        · exact zmod_natCast_ne_neg_one hn (by omega) ha1
        · rw [occupiesNode2_iff] at ho2
          have hsub : (((l₁ + j : ℕ) : ZMod n)) - (d : ZMod n) =
              (((l₁ + j - d : ℕ) : ZMod n)) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
          rw [hsub, zmod_natCast_val_lt' (by omega)] at ho2
          omega
        · exact zmod_natCast_ne_d_sub_one hd1 hd2 (by omega) (by omega) ha2
      · exact not_delayed2_of_natCast hn hd1 hd2 (by omega) hjd (((l₁ + j : ℕ) : ZMod n)))
  have hstate1 :
      traj d l₁ l₂ ((l₁ : ZMod n), 0) (n - l₁ - 1) =
        (-1, ((n - l₁ - 1 : ℕ) : ZMod n)) := by
    rw [h1]
    ext
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      ring
    · simp
  by_cases hnd_l₁ : n - d < l₁
  · have h2 := fst_hold_snd_advance d l₁ l₂ (-1) (((n - l₁ - 1 : ℕ) : ZMod n))
      (d - (n - l₁)) (by
        intro j hj
        have hcast :
            (((n - l₁ - 1 : ℕ) : ZMod n)) + (j : ZMod n) =
              (((n - l₁ - 1 + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        have hlt_d : n - l₁ - 1 + j + 1 < d := by omega
        refine ⟨?_, not_delayed2_of_natCast hn hd1 hd2 (by omega) (by omega) (-1)⟩
        simp only [delayed1_iff, atNode1_iff]
        refine Or.inl ⟨trivial, ?_⟩
        rw [occupiesNode1_iff, zmod_natCast_val_lt' (by omega)]
        omega)
    have hstate2 :
        traj d l₁ l₂ ((l₁ : ZMod n), 0) (n - l₁ - 1 + (d - (n - l₁))) =
          (-1, (d : ZMod n) - 1) := by
      rw [traj_add, hstate1, h2]
      ext
      · rfl
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_one]
        ring
    refine (resultsInCollapse_iff d l₁ l₂ _).mpr ⟨n - l₁ - 1 + (d - (n - l₁)), ?_⟩
    apply inCollapseFrom_of_isCollapseState
    rw [hstate2]
    exact isCollapseState_neg_one_d_sub_one hp hnd_l₁
  · have h2 := fst_hold_snd_advance d l₁ l₂ (-1) (((n - l₁ - 1 : ℕ) : ZMod n))
      (l₁ + l₂ - n) (by
        intro j hj
        have hcast :
            (((n - l₁ - 1 : ℕ) : ZMod n)) + (j : ZMod n) =
              (((n - l₁ - 1 + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        have hlt_l₂ : n - l₁ - 1 + j + 1 < l₂ := by omega
        refine ⟨?_, ?_⟩
        · simp only [delayed1_iff, atNode1_iff]
          refine Or.inl ⟨trivial, ?_⟩
          rw [occupiesNode1_iff, zmod_natCast_val_lt' (by omega)]
          exact hlt_l₂
        · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
          rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
          · exact zmod_natCast_ne_neg_one hn (by omega) ha1
          · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
            omega
          · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩)
    have hstate2 :
        traj d l₁ l₂ ((l₁ : ZMod n), 0) (n - l₁ - 1 + (l₁ + l₂ - n)) =
          (-1, (l₂ : ZMod n) - 1) := by
      rw [traj_add, hstate1, h2]
      ext
      · rfl
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_one]
        ring
    obtain ⟨hnd1_3, hnd2_3⟩ := not_delayed_neg_one_l₂_sub_one hp (by omega)
    have hstate3 :
        traj d l₁ l₂ ((l₁ : ZMod n), 0) (n - l₁ - 1 + (l₁ + l₂ - n) + 1) =
          (0, (l₂ : ZMod n)) := by
      rw [traj_succ, hstate2]
      ext
      · rw [step_fst_of_not_delayed1 hnd1_3]
        ring
      · rw [step_snd_of_not_delayed2 hnd2_3]
        ring
    apply resultsInCollapse_of_traj_add (n - l₁ - 1 + (l₁ + l₂ - n) + 1)
    rw [hstate3]
    exact canonical_zero_l₂_reaches_collapse hp hd_lt hnd_lt

/-- From `(d + l₁, d)`, when `d < l₁` and `n - d < l₂`, the system reaches a collapse state. -/
private lemma canonical_d_add_l₁_reaches_collapse {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hd_lt : d < l₁) (hnd_lt : n - d < l₂) :
    ResultsInCollapse d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) := by
  obtain ⟨hn, hd1, hd2, hd_le_n, h2d, hl₁, hl₂⟩ := validParams_unpack hp
  by_cases hge : n - d ≤ l₁
  · have hcast_dl₁ :
        (d : ZMod n) + (l₁ : ZMod n) = (((d + l₁ - n : ℕ) : ZMod n)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
      ring
    have h1 := both_advance_segment d l₁ l₂
      ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (n - 1 - l₁) (by
        intro j hj
        have hcast1 :
            (d : ZMod n) + (l₁ : ZMod n) + (j : ZMod n) =
              (((d + l₁ - n + j : ℕ) : ZMod n)) := by
          rw [hcast_dl₁]
          push_cast
          ring
        have hcast2 : (d : ZMod n) + (j : ZMod n) = (((d + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast1, hcast2]
        have hlt1 : d + l₁ - n + j + 1 < d := by omega
        have hlt2 : d + j + 1 < n := by omega
        have hgt2 : d < d + j + 1 := by omega
        exact ⟨not_delayed1_of_natCast hn hd1 hd2 (by omega) (by omega) _,
          not_delayed2_of_natCast hn hd1 hd2 hlt2 (by omega) _⟩)
    have hstate1 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (n - 1 - l₁) =
          ((d : ZMod n) - 1, (((n + d - 1 - l₁ : ℕ) : ZMod n))) := by
      rw [h1]
      ext
      · dsimp only
        rw [hcast_dl₁, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, ZMod.natCast_self]
        ring
      · dsimp only
        have hnat : d + (n - 1 - l₁) = n + d - 1 - l₁ := by omega
        rw [← hnat, Nat.cast_add]
    have h2 := fst_hold_snd_advance d l₁ l₂ ((d : ZMod n) - 1)
      (((n + d - 1 - l₁ : ℕ) : ZMod n)) (l₁ - d) (by
        intro j hj
        have hcast :
            (((n + d - 1 - l₁ : ℕ) : ZMod n)) + (j : ZMod n) =
              (((n + d - 1 - l₁ + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        have hlt : n + d - 1 - l₁ + j + 1 < n := by omega
        have hgt : d < n + d - 1 - l₁ + j + 1 := by omega
        refine ⟨?_, not_delayed2_of_natCast hn hd1 hd2 hlt (by omega) _⟩
        simp only [delayed1_iff, atNode2_iff]
        refine Or.inr ⟨trivial, ?_⟩
        rw [occupiesNode2_iff]
        have heq : n + d - 1 - l₁ + j = (n - 1 - l₁ + j) + d := by omega
        have hsub :
            (((n + d - 1 - l₁ + j : ℕ) : ZMod n)) - (d : ZMod n) =
              (((n - 1 - l₁ + j : ℕ) : ZMod n)) := by
          rw [heq, Nat.cast_add]
          ring
        rw [hsub, zmod_natCast_val_lt' (by omega)]
        omega)
    have hstate2 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (n - 1 - l₁ + (l₁ - d)) =
          ((d : ZMod n) - 1, -1) := by
      rw [traj_add, hstate1, h2]
      ext
      · rfl
      · dsimp only
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_one, ZMod.natCast_self]
        ring
    refine (resultsInCollapse_iff d l₁ l₂ _).mpr ⟨n - 1 - l₁ + (l₁ - d), ?_⟩
    apply inCollapseFrom_of_isCollapseState
    rw [hstate2]
    exact isCollapseState_d_sub_one_neg_one hp hd_lt hnd_lt
  · have h1 := both_advance_segment d l₁ l₂
      ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (n - 1 - d - l₁) (by
        intro j hj
        have hcast1 :
            (d : ZMod n) + (l₁ : ZMod n) + (j : ZMod n) =
              (((d + l₁ + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        have hcast2 : (d : ZMod n) + (j : ZMod n) = (((d + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast1, hcast2]
        exact ⟨not_delayed1_of_natCast hn hd1 hd2 (by omega) (by omega) _,
          not_delayed2_of_natCast hn hd1 hd2 (by omega) (by omega) _⟩)
    have hstate1 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (n - 1 - d - l₁) =
          (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) := by
      rw [h1]
      ext
      · dsimp only
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          ZMod.natCast_self, Nat.cast_one]
        ring
      · dsimp only
        have hnat : d + (n - 1 - d - l₁) = n - 1 - l₁ := by omega
        rw [← hnat, Nat.cast_add]
    have h2 := fst_hold_snd_advance d l₁ l₂ (-1)
      (((n - 1 - l₁ : ℕ) : ZMod n)) (l₁ + l₂ - n) (by
        intro j hj
        have hcast :
            (((n - 1 - l₁ : ℕ) : ZMod n)) + (j : ZMod n) =
              (((n - 1 - l₁ + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        refine ⟨?_, ?_⟩
        · simp only [delayed1_iff, atNode1_iff]
          refine Or.inl ⟨trivial, ?_⟩
          rw [occupiesNode1_iff, zmod_natCast_val_lt' (by omega)]
          omega
        · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
          rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
          · exact zmod_natCast_ne_neg_one hn (by omega) ha1
          · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
            omega
          · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩)
    have hstate2 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n))
            (n - 1 - d - l₁ + (l₁ + l₂ - n)) =
          (-1, (l₂ : ZMod n) - 1) := by
      rw [traj_add, hstate1, h2]
      ext
      · rfl
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_one]
        ring
    obtain ⟨hnd1_3, hnd2_3⟩ := not_delayed_neg_one_l₂_sub_one hp (by omega)
    have hstate3 :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n))
            (n - 1 - d - l₁ + (l₁ + l₂ - n) + 1) =
          (0, (l₂ : ZMod n)) := by
      rw [traj_succ, hstate2]
      ext
      · rw [step_fst_of_not_delayed1 hnd1_3]
        ring
      · rw [step_snd_of_not_delayed2 hnd2_3]
        ring
    apply resultsInCollapse_of_traj_add (n - 1 - d - l₁ + (l₁ + l₂ - n) + 1)
    rw [hstate3]
    exact canonical_zero_l₂_reaches_collapse hp hd_lt hnd_lt

/-- From `(d, d + l₂)`, when `d < l₁` and `n - d < l₂`, the system reaches a collapse state. -/
private lemma canonical_d_add_l₂_reaches_collapse {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hd_lt : d < l₁) (hnd_lt : n - d < l₂) :
    ResultsInCollapse d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) := by
  obtain ⟨hn, hd1, hd2, hd_le_n, h2d, hl₁, hl₂⟩ := validParams_unpack hp
  have hdl₂_gt : n < d + l₂ := by omega
  have hcast_dl₂ :
      (d : ZMod n) + (l₂ : ZMod n) = (((d + l₂ - n : ℕ) : ZMod n)) := by
    rw [Nat.cast_sub (le_of_lt hdl₂_gt), Nat.cast_add, ZMod.natCast_self]
    ring
  have h1 := both_advance_segment d l₁ l₂
    ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (n - l₂ - 1) (by
      intro j hj
      have hcast1 : (d : ZMod n) + (j : ZMod n) = (((d + j : ℕ) : ZMod n)) := by
        push_cast
        ring
      have hcast2 :
          (d : ZMod n) + (l₂ : ZMod n) + (j : ZMod n) =
            (((d + l₂ - n + j : ℕ) : ZMod n)) := by
        rw [hcast_dl₂]
        push_cast
        ring
      rw [hcast1, hcast2]
      exact ⟨not_delayed1_of_natCast hn hd1 hd2 (by omega) (by omega) _,
        not_delayed2_of_natCast hn hd1 hd2 (by omega) (by omega) _⟩)
  have hstate1 :
      traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (n - l₂ - 1) =
        ((((n + d - 1 - l₂ : ℕ) : ZMod n)), (d : ZMod n) - 1) := by
    rw [h1]
    ext
    · dsimp only
      have hnat : d + (n - l₂ - 1) = n + d - 1 - l₂ := by omega
      rw [← hnat, Nat.cast_add]
    · dsimp only
      rw [hcast_dl₂, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, ZMod.natCast_self]
      ring
  by_cases hnd_l₁ : n - d < l₁
  · have h2 := fst_advance_snd_hold d l₁ l₂
      (((n + d - 1 - l₂ : ℕ) : ZMod n)) ((d : ZMod n) - 1) (l₂ - d) (by
        intro j hj
        have hcast :
            (((n + d - 1 - l₂ : ℕ) : ZMod n)) + (j : ZMod n) =
              (((n + d - 1 - l₂ + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        refine ⟨not_delayed1_of_natCast hn hd1 hd2 (by omega) (by omega) _, ?_⟩
        simp only [delayed2_iff, atNode2_iff]
        refine Or.inr ⟨trivial, Or.inl ?_⟩
        rw [occupiesNode2_iff]
        have heq : n + d - 1 - l₂ + j = (n - 1 - l₂ + j) + d := by omega
        have hsub :
            (((n + d - 1 - l₂ + j : ℕ) : ZMod n)) - (d : ZMod n) =
              (((n - 1 - l₂ + j : ℕ) : ZMod n)) := by
          rw [heq, Nat.cast_add]
          ring
        rw [hsub, zmod_natCast_val_lt' (by omega)]
        omega)
    have hstate2 :
        traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (n - l₂ - 1 + (l₂ - d)) =
          (-1, (d : ZMod n) - 1) := by
      rw [traj_add, hstate1, h2]
      ext
      · dsimp only
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_one, ZMod.natCast_self]
        ring
      · rfl
    refine (resultsInCollapse_iff d l₁ l₂ _).mpr ⟨n - l₂ - 1 + (l₂ - d), ?_⟩
    apply inCollapseFrom_of_isCollapseState
    rw [hstate2]
    exact isCollapseState_neg_one_d_sub_one hp hnd_l₁
  · have h2 := fst_advance_snd_hold d l₁ l₂
      (((n + d - 1 - l₂ : ℕ) : ZMod n)) ((d : ZMod n) - 1) (l₁ + l₂ - n) (by
        intro j hj
        have hcast :
            (((n + d - 1 - l₂ : ℕ) : ZMod n)) + (j : ZMod n) =
              (((n + d - 1 - l₂ + j : ℕ) : ZMod n)) := by
          push_cast
          ring
        rw [hcast]
        refine ⟨not_delayed1_of_natCast hn hd1 hd2 (by omega) (by omega) _, ?_⟩
        simp only [delayed2_iff, atNode2_iff]
        refine Or.inr ⟨trivial, Or.inl ?_⟩
        rw [occupiesNode2_iff]
        have heq : n + d - 1 - l₂ + j = (n - 1 - l₂ + j) + d := by omega
        have hsub :
            (((n + d - 1 - l₂ + j : ℕ) : ZMod n)) - (d : ZMod n) =
              (((n - 1 - l₂ + j : ℕ) : ZMod n)) := by
          rw [heq, Nat.cast_add]
          ring
        rw [hsub, zmod_natCast_val_lt' (by omega)]
        omega)
    have hstate2 :
        traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
            (n - l₂ - 1 + (l₁ + l₂ - n)) =
          ((d : ZMod n) + (l₁ : ZMod n) - 1, (d : ZMod n) - 1) := by
      rw [traj_add, hstate1, h2]
      ext
      · dsimp only
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_add, Nat.cast_one]
        ring
      · rfl
    by_cases hl₁_eq : l₁ = n - d
    · have hstate2' :
          traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
              (n - l₂ - 1 + (l₁ + l₂ - n)) =
            (-1, (d : ZMod n) - 1) := by
        rw [hstate2]
        ext
        · have hnat : d + l₁ = n := by omega
          have hcast : (d : ZMod n) + (l₁ : ZMod n) = 0 := by
            calc
              (d : ZMod n) + (l₁ : ZMod n) = (((d + l₁ : ℕ) : ZMod n)) := by push_cast; ring
              _ = (n : ZMod n) := by rw [hnat]
              _ = 0 := ZMod.natCast_self n
          rw [hcast]
          ring
        · rfl
      have h3 := fst_hold_snd_advance d l₁ l₂ (-1) ((d : ZMod n) - 1) (l₁ + l₂ - n) (by
        intro j hj
        have hcast :
            ((d : ZMod n) - 1) + (j : ZMod n) = (((d - 1 + j : ℕ) : ZMod n)) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        refine ⟨?_, ?_⟩
        · simp only [delayed1_iff, atNode1_iff]
          refine Or.inl ⟨trivial, ?_⟩
          rw [occupiesNode1_iff, zmod_natCast_val_lt' (by omega)]
          omega
        · simp only [delayed2_iff, atNode1_iff, atNode2_iff]
          rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
          · exact zmod_natCast_ne_neg_one hn (by omega) ha1
          · rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho2
            omega
          · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩)
      have hstate3 :
          traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
              (n - l₂ - 1 + (l₁ + l₂ - n) + (l₁ + l₂ - n)) =
            (-1, (l₂ : ZMod n) - 1) := by
        rw [traj_add, hstate2', h3]
        ext
        · rfl
        · dsimp only
          have hnat : d + l₁ = n := by omega
          have hdl₁_zero : (d : ZMod n) + (l₁ : ZMod n) = 0 := by
            calc
              (d : ZMod n) + (l₁ : ZMod n) = (((d + l₁ : ℕ) : ZMod n)) := by push_cast; ring
              _ = (n : ZMod n) := by rw [hnat]
              _ = 0 := ZMod.natCast_self n
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
          calc
            (d : ZMod n) - 1 + ((l₁ : ZMod n) + (l₂ : ZMod n) - 0) =
                ((d : ZMod n) + (l₁ : ZMod n)) + (l₂ : ZMod n) - 1 := by ring
            _ = (l₂ : ZMod n) - 1 := by rw [hdl₁_zero, zero_add]
      obtain ⟨hnd1_4, hnd2_4⟩ := not_delayed_neg_one_l₂_sub_one hp (by omega)
      have hstate4 :
          traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
              (n - l₂ - 1 + (l₁ + l₂ - n) + (l₁ + l₂ - n) + 1) =
            (0, (l₂ : ZMod n)) := by
        rw [traj_succ, hstate3]
        ext
        · rw [step_fst_of_not_delayed1 hnd1_4]
          ring
        · rw [step_snd_of_not_delayed2 hnd2_4]
          ring
      apply resultsInCollapse_of_traj_add
        (n - l₂ - 1 + (l₁ + l₂ - n) + (l₁ + l₂ - n) + 1)
      rw [hstate4]
      exact canonical_zero_l₂_reaches_collapse hp hd_lt hnd_lt
    · have hnd1_3 :
          ¬delayed1 d l₂ ((d : ZMod n) + (l₁ : ZMod n) - 1, (d : ZMod n) - 1) := by
        simp only [delayed1_iff, atNode1_iff, atNode2_iff]
        rintro (⟨ha1, _⟩ | ⟨ha2, _⟩)
        · have h0 : (d : ZMod n) + (l₁ : ZMod n) = 0 := by
            calc
              (d : ZMod n) + (l₁ : ZMod n) = ((d : ZMod n) + (l₁ : ZMod n) - 1) + 1 := by ring
              _ = (-1) + 1 := by rw [ha1]
              _ = 0 := by ring
          have hcast : (d : ZMod n) + (l₁ : ZMod n) = (((d + l₁ : ℕ) : ZMod n)) := by
            push_cast
            ring
          rw [hcast] at h0
          have hval := congrArg ZMod.val h0
          rw [zmod_natCast_val_lt' (by omega), ZMod.val_zero] at hval
          omega
        · have h0 : (l₁ : ZMod n) = 0 := by
            calc
              (l₁ : ZMod n) = ((d : ZMod n) + (l₁ : ZMod n) - 1) - ((d : ZMod n) - 1) := by ring
              _ = ((d : ZMod n) - 1) - ((d : ZMod n) - 1) := by rw [ha2]
              _ = 0 := by ring
          have hval := congrArg ZMod.val h0
          rw [zmod_natCast_val_lt' hl₁, ZMod.val_zero] at hval
          omega
      have hnd2_3 :
          ¬delayed2 d l₁ ((d : ZMod n) + (l₁ : ZMod n) - 1, (d : ZMod n) - 1) := by
        simp only [delayed2_iff, atNode1_iff, atNode2_iff]
        rintro (⟨ha1, _⟩ | ⟨_, ho2 | ha2⟩)
        · exact not_atNode1_and_atNode2 hn hd1 hd2 ((d : ZMod n) - 1)
            ⟨(atNode1_iff _).mpr ha1, (atNode2_iff _ _).mpr rfl⟩
        · rw [occupiesNode2_iff] at ho2
          have hsub : ((d : ZMod n) + (l₁ : ZMod n) - 1) - (d : ZMod n) = (l₁ : ZMod n) - 1 := by
            ring
          rw [hsub, zmod_val_d_sub_one hp.l₁_pos hl₁] at ho2
          omega
        · have h0 : (l₁ : ZMod n) = 0 := by
            calc
              (l₁ : ZMod n) = ((d : ZMod n) + (l₁ : ZMod n) - 1) - ((d : ZMod n) - 1) := by ring
              _ = ((d : ZMod n) - 1) - ((d : ZMod n) - 1) := by rw [ha2]
              _ = 0 := by ring
          have hval := congrArg ZMod.val h0
          rw [zmod_natCast_val_lt' hl₁, ZMod.val_zero] at hval
          omega
      have hstate3 :
          traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n))
              (n - l₂ - 1 + (l₁ + l₂ - n) + 1) =
            ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) := by
        rw [traj_succ, hstate2]
        ext
        · rw [step_fst_of_not_delayed1 hnd1_3]
          ring
        · rw [step_snd_of_not_delayed2 hnd2_3]
          ring
      apply resultsInCollapse_of_traj_add (n - l₂ - 1 + (l₁ + l₂ - n) + 1)
      rw [hstate3]
      exact canonical_d_add_l₁_reaches_collapse hp hd_lt hnd_lt

private lemma isAdmissible_canonical_tails {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) :
    IsAdmissible d l₁ l₂ ((l₁ : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) := by
  have hl₁_pos : 0 < l₁ := hp.l₁_pos
  have hl₂_pos : 0 < l₂ := lt_of_lt_of_le hp.l₁_pos hp.l₁_le_l₂
  have hl₁ : l₁ < n := lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n
  have hl₂ := hp.l₂_lt_n
  simp only [isAdmissible_iff, occupiesNode1_iff, occupiesNode2_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, _⟩
    rw [zmod_val_d_sub_one hl₁_pos hl₁] at h1
    omega
  · rintro ⟨_, h2⟩
    have hsub : ((d : ZMod n) + (l₂ : ZMod n) - 1) - (d : ZMod n) = (l₂ : ZMod n) - 1 := by ring
    rw [hsub, zmod_val_d_sub_one hl₂_pos hl₂] at h2
    omega

/-! ### Theorem 3: Criterion for resulting in a state of collapse -/

/-- **Theorem 3 (exact criterion)** (`archiv-2-CM.tex:217-228`): Under `ValidParams n d l₁ l₂`,
the system results in a state of collapse from every admissible initial state if and only if
`d < l₁ ∧ n - d < l₂` (with zero asymptotic average velocities `v₁ = v₂ = 0`), and when
`¬(d < l₁ ∧ n - d < l₂)`, the system does not result in a state of collapse from any admissible
initial state. -/
theorem theorem3_collapse_criterion {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) :
    ((∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ → ResultsInCollapse d l₁ l₂ x₀) ↔
      (d < l₁ ∧ n - d < l₂)) ∧
    (¬(d < l₁ ∧ n - d < l₂) →
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ → ¬ResultsInCollapse d l₁ l₂ x₀) ∧
    (d < l₁ ∧ n - d < l₂ →
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ →
        Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0)) := by
  have hno : ¬(d < l₁ ∧ n - d < l₂) →
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ → ¬ResultsInCollapse d l₁ l₂ x₀ := by
    intro hnot x₀ hx₀ hcol
    obtain ⟨t₀, hcol0⟩ := (resultsInCollapse_iff d l₁ l₂ x₀).mp hcol
    have h0 := ((inCollapseFrom_iff d l₁ l₂ x₀ t₀).mp hcol0) t₀ (le_refl t₀)
    have hcs : IsCollapseState d l₁ l₂ (traj d l₁ l₂ x₀ t₀) :=
      (isCollapseState_def_iff d l₁ l₂ _).mpr ⟨isAdmissible_traj hp hx₀ t₀, h0.1, h0.2⟩
    exact hnot ((lemma3_exists_isCollapseState_iff hp).mp ⟨_, hcs⟩)
  have hyes : d < l₁ ∧ n - d < l₂ →
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ → ResultsInCollapse d l₁ l₂ x₀ := by
    rintro ⟨hd_lt, hnd_lt⟩ x₀ hx₀
    obtain ⟨t₀, T, _, hc⟩ := exists_limitCycle hp.n_pos d l₁ l₂ x₀
    by_cases hcol0 : InCollapseFrom d l₁ l₂ x₀ t₀
    · exact (resultsInCollapse_iff d l₁ l₂ x₀).mpr ⟨t₀, hcol0⟩
    · have hnot_free : ¬InFreeMovementFrom d l₁ l₂ x₀ t₀ := by
        intro hfree
        apply lemma1_not_free_movement_of_add_gt hp (by omega : n < l₁ + l₂) hx₀
        exact (resultsInFreeMovement_iff d l₁ l₂ x₀).mpr ⟨t₀, hfree⟩
      obtain ⟨t₁, _, hcases⟩ := lemma2_canonical_states_on_limit_cycle hp hc hnot_free hcol0
      apply resultsInCollapse_of_traj_add t₁
      rcases hcases with h1 | h2 | h3 | h4
      · rw [h1]
        exact canonical_l₁_zero_reaches_collapse hp hd_lt hnd_lt
      · rw [h2]
        exact canonical_zero_l₂_reaches_collapse hp hd_lt hnd_lt
      · rw [h3]
        exact canonical_d_add_l₁_reaches_collapse hp hd_lt hnd_lt
      · rw [h4]
        exact canonical_d_add_l₂_reaches_collapse hp hd_lt hnd_lt
  refine ⟨⟨?_, hyes⟩, hno, ?_⟩
  · intro hall
    have hadm := isAdmissible_canonical_tails hp
    obtain ⟨t₀, hcol0⟩ :=
      (resultsInCollapse_iff d l₁ l₂ _).mp (hall _ hadm)
    have h0 := ((inCollapseFrom_iff d l₁ l₂ _ t₀).mp hcol0) t₀ (le_refl t₀)
    have hcs : IsCollapseState d l₁ l₂
        (traj d l₁ l₂ ((l₁ : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) t₀) :=
      (isCollapseState_def_iff d l₁ l₂ _).mpr
        ⟨isAdmissible_traj hp hadm t₀, h0.1, h0.2⟩
    exact (lemma3_exists_isCollapseState_iff hp).mp ⟨_, hcs⟩
  · intro hcond x₀ hx₀
    obtain ⟨t₀, hcol0⟩ := (resultsInCollapse_iff d l₁ l₂ x₀).mp (hyes hcond x₀ hx₀)
    exact tendsto_avgVelocity_of_inCollapseFrom hcol0

/-- **Theorem 3 (paper condition `(3)`)** (`archiv-2-CM.tex:217-228`): Whenever `n - d < l₁`
(Equation `(3)`), the system results in a state of collapse from every admissible initial state
`x₀`, with average cluster velocities `v₁ = v₂ = 0`. -/
theorem theorem3_of_gt_sub {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hnd : n - d < l₁) {x₀ : State n} (hx₀ : IsAdmissible d l₁ l₂ x₀) :
    ResultsInCollapse d l₁ l₂ x₀ ∧
      Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0) := by
  have hd_lt : d < l₁ := lt_of_le_of_lt hp.d_le_n_sub_d hnd
  have hnd_lt : n - d < l₂ := lt_of_lt_of_le hnd hp.l₁_le_l₂
  obtain ⟨⟨_, hyes⟩, _, hvel⟩ := theorem3_collapse_criterion hp
  exact ⟨hyes ⟨hd_lt, hnd_lt⟩ x₀ hx₀, hvel ⟨hd_lt, hnd_lt⟩ x₀ hx₀⟩

end

end Papers.arxiv_2104_09544
