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

public import «Papers».arxiv_2104_09544.CycleLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recurrence to Canonical Post-Delay States on Non-Trivial Limit Cycles (Lemma 2)

This module proves Lemma 2 of Yashina, Tatashev, and Fomina (`arXiv:2104.09544`, Section 4):
any limit cycle that is neither in free movement nor in collapse visits at least one of the four
canonical post-delay states `(l₁, 0)`, `(0, l₂)`, `(d + l₁, d)`, or `(d, d + l₂)` modulo `n`.

## Main declarations

- `Papers.«arxiv-2104.09544».lemma2_canonical_states_on_limit_cycle`: Lemma 2
  (`archiv-2-CM.tex:95-97`).

## Source correspondence

- Section 4, Lemma 2 (`archiv-2-CM.tex:95-97`): recurrence to
  `{(l₁, 0), (0, l₂), (d + l₁, d), (d, d + l₂)}` on any limit cycle that is neither free
  movement nor collapse.

## Formalization notes

None for the statement of Lemma 2. The proof handles the boundary subcases where a delay ending
at one node coincides with the opposite cluster simultaneously arriving at the other node (in
which case the trajectory visits one of the remaining canonical states within `≤ n` steps).
-/

namespace Papers.arxiv_2104_09544

public section

/-! ### Helper lemmas for modular coordinates and multi-step segments -/

private lemma zmod_natCast_val_lt {n k : ℕ} (hk : k < n) : ((k : ZMod n)).val = k := by
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_add_natCast_sub_val {n a b : ℕ} (hb : b < n) (hlt : a < b) :
    (((a : ZMod n) - (b : ZMod n))).val = n + a - b := by
  have : NeZero n := ⟨by omega⟩
  have hcast : (a : ZMod n) - (b : ZMod n) = (((n + a - b : ℕ) : ZMod n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma not_delayed1_of_not_atNode {n d l₂ : ℕ} {x : State n}
    (h1 : x.1 ≠ -1) (h2 : x.1 ≠ (d : ZMod n) - 1) : ¬delayed1 d l₂ x := by
  simp only [delayed1_iff, atNode1_iff, atNode2_iff]
  rintro (⟨ha1, _⟩ | ⟨ha2, _⟩)
  · exact h1 ha1
  · exact h2 ha2

private lemma not_delayed2_of_not_atNode {n d l₁ : ℕ} {x : State n}
    (h1 : x.2 ≠ -1) (h2 : x.2 ≠ (d : ZMod n) - 1) : ¬delayed2 d l₁ x := by
  simp only [delayed2_iff, atNode1_iff, atNode2_iff]
  rintro (⟨ha1, _⟩ | ⟨ha2, _⟩)
  · exact h1 ha1
  · exact h2 ha2

private lemma not_occupiesNode1_of_sub_one {n l : ℕ} (hl_pos : 0 < l) (hl : l < n) :
    ¬occupiesNode1 l ((l : ZMod n) - 1) := by
  rw [occupiesNode1_iff, zmod_val_d_sub_one hl_pos hl]
  omega

private lemma not_occupiesNode2_of_add_sub_one {n d l : ℕ} (hl_pos : 0 < l) (hl : l < n) :
    ¬occupiesNode2 d l ((d : ZMod n) + (l : ZMod n) - 1) := by
  have hsub : ((d : ZMod n) + (l : ZMod n) - 1) - (d : ZMod n) = (l : ZMod n) - 1 := by ring
  rw [occupiesNode2_iff, hsub, zmod_val_d_sub_one hl_pos hl]
  omega

private lemma zmod_natCast_eq_neg_one_iff {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    ((k : ZMod n)) = -1 ↔ k + 1 = n := by
  have : NeZero n := ⟨by omega⟩
  rw [zmod_eq_neg_one_iff hn, ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_natCast_eq_d_sub_one_iff {n d k : ℕ} (hd1 : 0 < d) (hd2 : d < n) (hk : k < n) :
    ((k : ZMod n)) = (d : ZMod n) - 1 ↔ k + 1 = d := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk, zmod_val_d_sub_one hd1 hd2] at hval
    omega
  · intro h
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk, zmod_val_d_sub_one hd1 hd2]
    omega

private lemma zmod_natCast_ne_zero {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((k : ZMod n)) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkn, ZMod.val_zero] at hval
  omega

private lemma exists_transition_of_not_all (P : ℕ → Prop) (h0 : P 0) (hnot : ¬∀ k, P k) :
    ∃ k, P k ∧ ¬P (k + 1) := by
  by_contra hnone
  push Not at hnone
  apply hnot
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact hnone k ih

private lemma advance_fst_while_snd_at_neg_one {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hd_lt : d < l₁) {x₀ : State n} (hx₀ : x₀ = ((d : ZMod n), -1))
    (k : ℕ) (hk : k ≤ l₁ - d - 1) :
    traj d l₁ l₂ x₀ k = ((d : ZMod n) + (k : ZMod n), -1) := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have hd_le_n : d ≤ n := le_of_lt hd2
  have hl₁ : l₁ < n := lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    have hk' : k < l₁ - d - 1 := Nat.lt_of_succ_le hk
    have hcur := ih (le_of_lt hk')
    rw [traj_succ, hcur]
    have hdk_lt : d + k < n := by omega
    have hdk_cast : (d : ZMod n) + (k : ZMod n) = ((d + k : ℕ) : ZMod n) := by push_cast; ring
    have hnd1 : ¬delayed1 d l₂ ((d : ZMod n) + (k : ZMod n), -1) := by
      refine not_delayed1_of_not_atNode ?_ ?_
      · intro h
        dsimp only at h
        rw [hdk_cast, zmod_natCast_eq_neg_one_iff hn hdk_lt] at h
        omega
      · intro h
        dsimp only at h
        rw [hdk_cast, zmod_natCast_eq_d_sub_one_iff hd1 hd2 hdk_lt] at h
        omega
    have hd2_hold : delayed2 d l₁ ((d : ZMod n) + (k : ZMod n), -1) := by
      simp only [delayed2_iff, atNode1_iff]
      refine Or.inl ⟨trivial, Or.inl ?_⟩
      rw [occupiesNode1_iff, hdk_cast, zmod_natCast_val_lt hdk_lt]
      omega
    ext
    · rw [step_fst_of_not_delayed1 hnd1]
      push_cast
      ring
    · exact step_snd_of_delayed2 hd2_hold

private lemma advance_snd_while_fst_at_d_sub_one {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    {x₀ : State n} (hx₀ : x₀ = ((d : ZMod n) - 1, 0))
    (k : ℕ) (hk : k ≤ d + l₂ - n - 1) :
    traj d l₁ l₂ x₀ k = ((d : ZMod n) - 1, (k : ZMod n)) := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have hd_le_n : d ≤ n := le_of_lt hd2
  have hl₂ := hp.l₂_lt_n
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    have hk' : k < d + l₂ - n - 1 := Nat.lt_of_succ_le hk
    have hcur := ih (le_of_lt hk')
    rw [traj_succ, hcur]
    have hk_lt_d : k < d := by omega
    have hk_lt_n : k < n := by omega
    have hd1_hold : delayed1 d l₂ ((d : ZMod n) - 1, (k : ZMod n)) := by
      simp only [delayed1_iff, atNode2_iff]
      refine Or.inr ⟨trivial, ?_⟩
      rw [occupiesNode2_iff, zmod_add_natCast_sub_val hd2 hk_lt_d]
      omega
    have hnd2 : ¬delayed2 d l₁ ((d : ZMod n) - 1, (k : ZMod n)) := by
      refine not_delayed2_of_not_atNode ?_ ?_
      · intro h
        dsimp only at h
        rw [zmod_natCast_eq_neg_one_iff hn hk_lt_n] at h
        omega
      · intro h
        dsimp only at h
        rw [zmod_natCast_eq_d_sub_one_iff hd1 hd2 hk_lt_n] at h
        omega
    ext
    · exact step_fst_of_delayed1 hd1_hold
    · rw [step_snd_of_not_delayed2 hnd2]
      push_cast
      ring

private lemma advance_snd_while_fst_at_neg_one {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hd_lt : d < l₂) {x₀ : State n} (hx₀ : x₀ = (-1, (d : ZMod n)))
    (k : ℕ) (hk : k ≤ l₂ - d - 1) :
    traj d l₁ l₂ x₀ k = (-1, (d : ZMod n) + (k : ZMod n)) := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have hd_le_n : d ≤ n := le_of_lt hd2
  have hl₂ := hp.l₂_lt_n
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    have hk' : k < l₂ - d - 1 := Nat.lt_of_succ_le hk
    have hcur := ih (le_of_lt hk')
    rw [traj_succ, hcur]
    have hdk_lt : d + k < n := by omega
    have hdk_cast : (d : ZMod n) + (k : ZMod n) = ((d + k : ℕ) : ZMod n) := by push_cast; ring
    have hd1_hold : delayed1 d l₂ (-1, (d : ZMod n) + (k : ZMod n)) := by
      simp only [delayed1_iff, atNode1_iff]
      refine Or.inl ⟨trivial, ?_⟩
      rw [occupiesNode1_iff, hdk_cast, zmod_natCast_val_lt hdk_lt]
      omega
    have hnd2 : ¬delayed2 d l₁ (-1, (d : ZMod n) + (k : ZMod n)) := by
      refine not_delayed2_of_not_atNode ?_ ?_
      · intro h
        dsimp only at h
        rw [hdk_cast, zmod_natCast_eq_neg_one_iff hn hdk_lt] at h
        omega
      · intro h
        dsimp only at h
        rw [hdk_cast, zmod_natCast_eq_d_sub_one_iff hd1 hd2 hdk_lt] at h
        omega
    ext
    · exact step_fst_of_delayed1 hd1_hold
    · rw [step_snd_of_not_delayed2 hnd2]
      push_cast
      ring

/-! ### Non-persistence of delays on non-collapse limit cycles -/

private lemma not_delayed_both_on_noncollapse_cycle {n d l₁ l₂ : ℕ}
    {x₀ : State n} {t₀ T : ℕ} (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T)
    (hnot_col : ¬InCollapseFrom d l₁ l₂ x₀ t₀) {t : ℕ} (_ht : t ≥ t₀) :
    ¬(delayed1 d l₂ (traj d l₁ l₂ x₀ t) ∧ delayed2 d l₁ (traj d l₁ l₂ x₀ t)) := by
  rintro ⟨hd1, hd2⟩
  have hfix : step d l₁ l₂ (traj d l₁ l₂ x₀ t) = traj d l₁ l₂ x₀ t := by
    ext
    · exact step_fst_of_delayed1 hd1
    · exact step_snd_of_delayed2 hd2
  have hconst : ∀ m, traj d l₁ l₂ x₀ (t + m) = traj d l₁ l₂ x₀ t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, traj_succ, ih, hfix]
  apply hnot_col
  rw [inCollapseFrom_iff]
  intro s hs
  obtain ⟨q, hq⟩ : ∃ q, t ≤ s + q * T := ⟨t, by
    have hT := ((isLimitCycle_iff d l₁ l₂ x₀ t₀ T).mp hc).1
    nlinarith⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hq
  have hper := traj_add_mul_period hc q
  have hper_s : traj d l₁ l₂ x₀ (s + q * T) = traj d l₁ l₂ x₀ s := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
    calc
      traj d l₁ l₂ x₀ (t₀ + r + q * T) =
          traj d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + q * T)) r := by
            rw [Nat.add_right_comm, traj_add]
      _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ t₀) r := by rw [hper]
      _ = traj d l₁ l₂ x₀ (t₀ + r) := (traj_add d l₁ l₂ x₀ t₀ r).symm
  rw [← hper_s, hm, hconst m]
  exact ⟨hd1, hd2⟩

private lemma not_all_delayed1_of_not_collapse {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    {x₀ : State n} {t₀ T : ℕ} (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T)
    (hnot_col : ¬InCollapseFrom d l₁ l₂ x₀ t₀) :
    ¬∀ t ≥ t₀, delayed1 d l₂ (traj d l₁ l₂ x₀ t) := by
  have : NeZero n := ⟨hp.n_pos.ne'⟩
  intro hall1
  have hnd2_all : ∀ k, ¬delayed2 d l₁ (traj d l₁ l₂ x₀ (t₀ + k)) := fun k hd2 ↦
    not_delayed_both_on_noncollapse_cycle hc hnot_col (Nat.le_add_right t₀ k)
      ⟨hall1 _ (Nat.le_add_right t₀ k), hd2⟩
  have hconst1 : ∀ k, (traj d l₁ l₂ x₀ (t₀ + k)).1 = (traj d l₁ l₂ x₀ t₀).1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, traj_succ, step_fst_of_delayed1 (hall1 _ (Nat.le_add_right t₀ k)), ih]
  have hlin2 : ∀ k, (traj d l₁ l₂ x₀ (t₀ + k)).2 = (traj d l₁ l₂ x₀ t₀).2 + (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, traj_succ, step_snd_of_not_delayed2 (hnd2_all k), ih]
      push_cast
      ring
  let k₀ : ℕ := ((traj d l₁ l₂ x₀ t₀).1 - (traj d l₁ l₂ x₀ t₀).2).val
  have heq_both : (traj d l₁ l₂ x₀ (t₀ + k₀)).2 = (traj d l₁ l₂ x₀ (t₀ + k₀)).1 := by
    rw [hconst1 k₀, hlin2 k₀]
    simp only [k₀]
    rw [ZMod.natCast_zmod_val]
    ring
  have hd1_k₀ := hall1 (t₀ + k₀) (Nat.le_add_right t₀ k₀)
  simp only [delayed1_iff, atNode1_iff, atNode2_iff, heq_both] at hd1_k₀
  rcases hd1_k₀ with ⟨ha1, ho2⟩ | ⟨ha2, ho2⟩
  · rw [ha1] at ho2
    exact not_occupiesNode1_neg_one hp.two_le_n hp.l₂_lt_n ho2
  · rw [ha2] at ho2
    exact not_occupiesNode2_d_sub_one hp.two_le_n hp.l₂_lt_n ho2

private lemma not_all_delayed2_of_not_collapse {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    {x₀ : State n} {t₀ T : ℕ} (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T)
    (hnot_col : ¬InCollapseFrom d l₁ l₂ x₀ t₀) :
    ¬∀ t ≥ t₀, delayed2 d l₁ (traj d l₁ l₂ x₀ t) := by
  have hl₁ : l₁ < n := lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n
  have : NeZero n := ⟨hp.n_pos.ne'⟩
  intro hall2
  have hnd1_all : ∀ k, ¬delayed1 d l₂ (traj d l₁ l₂ x₀ (t₀ + k)) := fun k hd1 ↦
    not_delayed_both_on_noncollapse_cycle hc hnot_col (Nat.le_add_right t₀ k)
      ⟨hd1, hall2 _ (Nat.le_add_right t₀ k)⟩
  have hconst2 : ∀ k, (traj d l₁ l₂ x₀ (t₀ + k)).2 = (traj d l₁ l₂ x₀ t₀).2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, traj_succ, step_snd_of_delayed2 (hall2 _ (Nat.le_add_right t₀ k)), ih]
  have hlin1 : ∀ k, (traj d l₁ l₂ x₀ (t₀ + k)).1 = (traj d l₁ l₂ x₀ t₀).1 + (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, traj_succ, step_fst_of_not_delayed1 (hnd1_all k), ih]
      push_cast
      ring
  let k₀ : ℕ := ((traj d l₁ l₂ x₀ t₀).2 + (l₁ : ZMod n) - (traj d l₁ l₂ x₀ t₀).1).val
  have heq1 : (traj d l₁ l₂ x₀ (t₀ + k₀)).1 = (traj d l₁ l₂ x₀ t₀).2 + (l₁ : ZMod n) := by
    rw [hlin1 k₀]
    simp only [k₀]
    rw [ZMod.natCast_zmod_val]
    ring
  have hd2_k₀ := hall2 (t₀ + k₀) (Nat.le_add_right t₀ k₀)
  simp only [delayed2_iff, atNode1_iff, atNode2_iff, hconst2 k₀, heq1] at hd2_k₀
  rcases hd2_k₀ with ⟨ha1, ho1 | ha1_eq⟩ | ⟨ha2, ho1 | ha2_eq⟩
  · rw [ha1] at ho1
    have heq_sub : (-1 : ZMod n) + (l₁ : ZMod n) = (l₁ : ZMod n) - 1 := by ring
    rw [heq_sub] at ho1
    exact not_occupiesNode1_of_sub_one hp.l₁_pos hl₁ ho1
  · rw [ha1] at ha1_eq
    have hl₁_zero : (l₁ : ZMod n) = 0 := by
      calc
        (l₁ : ZMod n) = (-1 + (l₁ : ZMod n)) - (-1) := by ring
        _ = (-1) - (-1) := by rw [ha1_eq]
        _ = 0 := by ring
    exact zmod_natCast_ne_zero hp.l₁_pos hl₁ hl₁_zero
  · rw [ha2] at ho1
    have heq_sub : ((d : ZMod n) - 1) + (l₁ : ZMod n) = (d : ZMod n) + (l₁ : ZMod n) - 1 := by ring
    rw [heq_sub] at ho1
    exact not_occupiesNode2_of_add_sub_one hp.l₁_pos hl₁ ho1
  · rw [ha2] at ha2_eq
    have hl₁_zero : (l₁ : ZMod n) = 0 := by
      calc
        (l₁ : ZMod n) = (((d : ZMod n) - 1) + (l₁ : ZMod n)) - ((d : ZMod n) - 1) := by ring
        _ = ((d : ZMod n) - 1) - ((d : ZMod n) - 1) := by rw [ha2_eq]
        _ = 0 := by ring
    exact zmod_natCast_ne_zero hp.l₁_pos hl₁ hl₁_zero

/-! ### Lemma 2: Canonical post-delay states on non-trivial limit cycles -/

/-- **Lemma 2** (`archiv-2-CM.tex:95-97`): If, on a limit cycle starting at `t₀`, the system is
neither in a state of free movement nor in a state of collapse, then at some moment `t ≥ t₀` the
trajectory reaches one of the four states `(l₁, 0)`, `(0, l₂)`, `(d + l₁, d)`, or `(d, d + l₂)`
modulo `n`. -/
theorem lemma2_canonical_states_on_limit_cycle {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    {x₀ : State n} {t₀ T : ℕ} (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T)
    (hnot_free : ¬InFreeMovementFrom d l₁ l₂ x₀ t₀)
    (hnot_col : ¬InCollapseFrom d l₁ l₂ x₀ t₀) :
    ∃ t ≥ t₀,
      traj d l₁ l₂ x₀ t = ((l₁ : ZMod n), 0) ∨
      traj d l₁ l₂ x₀ t = (0, (l₂ : ZMod n)) ∨
      traj d l₁ l₂ x₀ t = ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) ∨
      traj d l₁ l₂ x₀ t = ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have hd_le_n : d ≤ n := le_of_lt hd2
  have h2d := hp.two_d_le
  have hl₁ : l₁ < n := lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n
  have hl₂ := hp.l₂_lt_n
  have hl₁_pos := hp.l₁_pos
  have hl₂_pos : 0 < l₂ := lt_of_lt_of_le hp.l₁_pos hp.l₁_le_l₂
  have : NeZero n := ⟨hp.n_pos.ne'⟩
  have hex_del : ∃ t₁ ≥ t₀,
      delayed1 d l₂ (traj d l₁ l₂ x₀ t₁) ∨ delayed2 d l₁ (traj d l₁ l₂ x₀ t₁) := by
    by_contra hall
    push Not at hall
    exact hnot_free ((inFreeMovementFrom_iff d l₁ l₂ x₀ t₀).mpr fun t ht ↦ hall t ht)
  obtain ⟨t₁, ht₁, hdel1 | hdel2⟩ := hex_del
  · -- Branch 1: Cluster 1 is delayed at `t₁`, and this delay ends at some `t₁ + k + 1`.
    have hnot_all : ¬∀ k, delayed1 d l₂ (traj d l₁ l₂ x₀ (t₁ + k)) := by
      intro hall
      apply not_all_delayed1_of_not_collapse hp hc hnot_col
      intro t ht
      by_cases hge : t₁ ≤ t
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
        exact hall k
      · obtain ⟨q, hq⟩ : ∃ q, t₁ ≤ t + q * T := ⟨t₁, by
          have hT := ((isLimitCycle_iff d l₁ l₂ x₀ t₀ T).mp hc).1
          nlinarith⟩
        have hper_s : traj d l₁ l₂ x₀ (t + q * T) = traj d l₁ l₂ x₀ t := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
          calc
            traj d l₁ l₂ x₀ (t₀ + r + q * T) =
                traj d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + q * T)) r := by
                  rw [Nat.add_right_comm, traj_add]
            _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ t₀) r := by rw [traj_add_mul_period hc q]
            _ = traj d l₁ l₂ x₀ (t₀ + r) := (traj_add d l₁ l₂ x₀ t₀ r).symm
        rw [← hper_s]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
        rw [hk]
        exact hall k
    obtain ⟨k, hprev, hcur0⟩ :=
      exists_transition_of_not_all (fun k ↦ delayed1 d l₂ (traj d l₁ l₂ x₀ (t₁ + k)))
        (by simpa using hdel1) hnot_all
    rw [← Nat.add_assoc, traj_succ] at hcur0
    set x := traj d l₁ l₂ x₀ (t₁ + k)
    have hx1_eq : (step d l₁ l₂ x).1 = x.1 := step_fst_of_delayed1 hprev
    simp only [delayed1_iff, atNode1_iff, atNode2_iff] at hprev hcur0
    rcases hprev with ⟨hx1_n1, ho2_n1⟩ | ⟨hx1_n2, ho2_n2⟩
    · -- Case 1: Cluster 1 was delayed at node 1 (`x.1 = -1`).
      have hx2_moves : ¬delayed2 d l₁ x := by
        intro hd2
        apply hcur0
        refine Or.inl ⟨by rw [hx1_eq]; exact hx1_n1, ?_⟩
        rw [step_snd_of_delayed2 hd2]
        exact ho2_n1
      have hx2_next : (step d l₁ l₂ x).2 = (l₂ : ZMod n) - 1 := by
        have hnot_occ : ¬occupiesNode1 l₂ (x.2 + 1) := fun ho ↦
          hcur0 (Or.inl ⟨by rw [hx1_eq]; exact hx1_n1, by rwa [step_snd_of_not_delayed2 hx2_moves]⟩)
        rw [step_snd_of_not_delayed2 hx2_moves]
        rw [occupiesNode1_iff] at ho2_n1 hnot_occ
        have hx2_ne_n1 : x.2.val + 1 ≠ n := by omega
        have hval_add : (x.2 + 1).val = x.2.val + 1 := by
          rw [zmod_val_add_one]
          split_ifs
          · contradiction
          · rfl
        rw [hval_add] at hnot_occ
        apply ZMod.val_injective
        rw [hval_add, zmod_val_d_sub_one hl₂_pos hl₂]
        omega
      have hstate1 : traj d l₁ l₂ x₀ (t₁ + k + 1) = (-1, (l₂ : ZMod n) - 1) := by
        rw [traj_succ]
        ext
        · rw [hx1_eq, hx1_n1]
        · exact hx2_next
      have hnd1_1 : ¬delayed1 d l₂ (-1, (l₂ : ZMod n) - 1) := by
        simp only [delayed1_iff, atNode1_iff, atNode2_iff]
        rintro (⟨_, ho2⟩ | ⟨ha2, _⟩)
        · exact not_occupiesNode1_of_sub_one hl₂_pos hl₂ ho2
        · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
            ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
      have hnd2_1 : ¬delayed2 d l₁ (-1, (l₂ : ZMod n) - 1) := by
        simp only [delayed2_iff, atNode1_iff, atNode2_iff]
        rintro (⟨ha1, _⟩ | ⟨ha2, ho1 | ha1_eq⟩)
        · have hl₂_zero : (l₂ : ZMod n) = 0 := by
            calc
              (l₂ : ZMod n) = ((l₂ : ZMod n) - 1) + 1 := by ring
              _ = (-1) + 1 := by rw [ha1]
              _ = 0 := by ring
          exact zmod_natCast_ne_zero hl₂_pos hl₂ hl₂_zero
        · have hl₂_eq_d : l₂ = d := by
            have hcast : (((l₂ - 1 : ℕ) : ZMod n)) = (l₂ : ZMod n) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have := (zmod_natCast_eq_d_sub_one_iff hd1 hd2 (by omega : l₂ - 1 < n)).mp
              (hcast.trans ha2)
            omega
          rw [occupiesNode2_neg_one_iff hn hd1 hd2] at ho1
          have hl₁_le_l₂ := hp.l₁_le_l₂
          have hdd : d + d ≤ n := by linarith
          omega
        · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
            ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha1_eq⟩
      refine ⟨t₁ + k + 2, by omega, Or.inr (Or.inl ?_)⟩
      rw [traj_succ, hstate1]
      ext
      · rw [step_fst_of_not_delayed1 hnd1_1]
        ring
      · rw [step_snd_of_not_delayed2 hnd2_1]
        ring
    · -- Case 2: Cluster 1 was delayed at node 2 (`x.1 = d - 1`).
      have hx2_moves : ¬delayed2 d l₁ x := by
        intro hd2
        apply hcur0
        refine Or.inr ⟨by rw [hx1_eq]; exact hx1_n2, ?_⟩
        rw [step_snd_of_delayed2 hd2]
        exact ho2_n2
      have hx2_next : (step d l₁ l₂ x).2 = (d : ZMod n) + (l₂ : ZMod n) - 1 := by
        have hnot_occ : ¬occupiesNode2 d l₂ (x.2 + 1) := fun ho ↦
          hcur0 (Or.inr ⟨by rw [hx1_eq]; exact hx1_n2, by rwa [step_snd_of_not_delayed2 hx2_moves]⟩)
        rw [step_snd_of_not_delayed2 hx2_moves]
        rw [occupiesNode2_iff] at ho2_n2 hnot_occ
        have hsub : x.2 + 1 - (d : ZMod n) = (x.2 - (d : ZMod n)) + 1 := by ring
        rw [hsub] at hnot_occ
        have hne : (x.2 - (d : ZMod n)).val + 1 ≠ n := by omega
        have hval_add : (x.2 - (d : ZMod n) + 1).val = (x.2 - (d : ZMod n)).val + 1 := by
          rw [zmod_val_add_one]
          split_ifs
          · contradiction
          · rfl
        rw [hval_add] at hnot_occ
        have hsub_eq : x.2 + 1 - (d : ZMod n) = (l₂ : ZMod n) - 1 := by
          apply ZMod.val_injective
          rw [hsub, hval_add, zmod_val_d_sub_one hl₂_pos hl₂]
          omega
        calc
          x.2 + 1 = (x.2 + 1 - (d : ZMod n)) + (d : ZMod n) := by ring
          _ = ((l₂ : ZMod n) - 1) + (d : ZMod n) := by rw [hsub_eq]
          _ = (d : ZMod n) + (l₂ : ZMod n) - 1 := by ring
      have hstate1 : traj d l₁ l₂ x₀ (t₁ + k + 1) =
          ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) := by
        rw [traj_succ]
        ext
        · rw [hx1_eq, hx1_n2]
        · exact hx2_next
      have hnd1_1 : ¬delayed1 d l₂ ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) := by
        simp only [delayed1_iff, atNode1_iff, atNode2_iff]
        rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
        · exact not_atNode1_and_atNode2 hn hd1 hd2 ((d : ZMod n) - 1)
            ⟨(atNode1_iff _).mpr ha1, (atNode2_iff _ _).mpr rfl⟩
        · exact not_occupiesNode2_of_add_sub_one hl₂_pos hl₂ ho2
      by_cases hd2_1 : delayed2 d l₁ ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1)
      · -- Subcase 2b: Cluster 2 hits node 1 (`l₂ = n - d`) with cluster 1 at node 1 (`d < l₁`).
        have h_at1 : ((d : ZMod n) + (l₂ : ZMod n) - 1) = -1 := by
          simp only [delayed2_iff, atNode1_iff, atNode2_iff] at hd2_1
          rcases hd2_1 with ⟨ha1, _⟩ | ⟨ha2, _⟩
          · exact ha1
          · have hl₂_zero : (l₂ : ZMod n) = 0 := by
              calc
                (l₂ : ZMod n) = ((d : ZMod n) + (l₂ : ZMod n) - 1) - ((d : ZMod n) - 1) := by ring
                _ = ((d : ZMod n) - 1) - ((d : ZMod n) - 1) := by rw [ha2]
                _ = 0 := by ring
            exact False.elim (zmod_natCast_ne_zero hl₂_pos hl₂ hl₂_zero)
        have hl₂_eq : l₂ = n - d := by
          have h1 : (d : ZMod n) + (l₂ : ZMod n) = 0 := by
            calc
              (d : ZMod n) + (l₂ : ZMod n) = ((d : ZMod n) + (l₂ : ZMod n) - 1) + 1 := by ring
              _ = (-1) + 1 := by rw [h_at1]
              _ = 0 := by ring
          have hcast : (d : ZMod n) + (l₂ : ZMod n) = (((d + l₂ : ℕ) : ZMod n)) := by
            push_cast
            ring
          rw [hcast] at h1
          have hval := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_zero] at hval
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hval
          have hm_le : m ≤ 1 := by nlinarith
          have hm_pos : 1 ≤ m := by nlinarith
          have hm_eq : m = 1 := by omega
          subst hm_eq
          simp only [mul_one] at hm
          omega
        have hd_lt_l₁ : d < l₁ := by
          simp only [delayed2_iff, atNode1_iff, atNode2_iff] at hd2_1
          rcases hd2_1 with ⟨_, ho1 | ha1⟩ | ⟨ha2, _⟩
          · exact (occupiesNode1_d_sub_one_iff hd1 hd2).mp ho1
          · exact False.elim (not_atNode1_and_atNode2 hn hd1 hd2 ((d : ZMod n) - 1)
              ⟨(atNode1_iff _).mpr ha1, (atNode2_iff _ _).mpr rfl⟩)
          · rw [h_at1] at ha2
            exact False.elim (not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩)
        have hstate2 : traj d l₁ l₂ x₀ (t₁ + k + 2) = ((d : ZMod n), -1) := by
          rw [traj_succ, hstate1]
          ext
          · rw [step_fst_of_not_delayed1 hnd1_1]
            ring
          · rw [step_snd_of_delayed2 hd2_1, h_at1]
        have hadv :=
          advance_fst_while_snd_at_neg_one hp hd_lt_l₁ hstate2 (l₁ - d - 1) (le_refl _)
        have hstate3 :
            traj d l₁ l₂ x₀ (t₁ + k + 2 + (l₁ - d - 1)) = ((l₁ : ZMod n) - 1, -1) := by
          rw [traj_add, hadv]
          ext
          · rw [Nat.cast_sub (by omega), Nat.cast_sub (le_of_lt hd_lt_l₁), Nat.cast_one]
            ring
          · rfl
        have hnd1_3 : ¬delayed1 d l₂ ((l₁ : ZMod n) - 1, -1) := by
          refine not_delayed1_of_not_atNode ?_ ?_
          · intro h
            dsimp only at h
            have h0 : (l₁ : ZMod n) = 0 := by
              calc
                (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
                _ = (-1) + 1 := by rw [h]
                _ = 0 := by ring
            exact zmod_natCast_ne_zero hl₁_pos hl₁ h0
          · intro h
            dsimp only at h
            have hcast : (((l₁ - 1 : ℕ) : ZMod n)) = (l₁ : ZMod n) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have := (zmod_natCast_eq_d_sub_one_iff hd1 hd2 (by omega : l₁ - 1 < n)).mp
              (hcast.trans h)
            omega
        have hnd2_3 : ¬delayed2 d l₁ ((l₁ : ZMod n) - 1, -1) := by
          simp only [delayed2_iff, atNode1_iff, atNode2_iff]
          rintro (⟨_, ho1 | ha1⟩ | ⟨ha2, _⟩)
          · exact not_occupiesNode1_of_sub_one hl₁_pos hl₁ ho1
          · have h0 : (l₁ : ZMod n) = 0 := by
              calc
                (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
                _ = (-1) + 1 := by rw [ha1]
                _ = 0 := by ring
            exact zmod_natCast_ne_zero hl₁_pos hl₁ h0
          · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
        refine ⟨t₁ + k + 2 + (l₁ - d - 1) + 1, by omega, Or.inl ?_⟩
        rw [traj_succ, hstate3]
        ext
        · rw [step_fst_of_not_delayed1 hnd1_3]
          ring
        · rw [step_snd_of_not_delayed2 hnd2_3]
          ring
      · -- Subcase 2a: Both advance to `(d, d + l₂)`.
        refine ⟨t₁ + k + 2, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [traj_succ, hstate1]
        ext
        · rw [step_fst_of_not_delayed1 hnd1_1]
          ring
        · rw [step_snd_of_not_delayed2 hd2_1]
          ring
  · -- Branch 2: Cluster 2 is delayed at `t₁`, and this delay ends at some `t₁ + k + 1`.
    have hnot_all : ¬∀ k, delayed2 d l₁ (traj d l₁ l₂ x₀ (t₁ + k)) := by
      intro hall
      apply not_all_delayed2_of_not_collapse hp hc hnot_col
      intro t ht
      by_cases hge : t₁ ≤ t
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
        exact hall k
      · obtain ⟨q, hq⟩ : ∃ q, t₁ ≤ t + q * T := ⟨t₁, by
          have hT := ((isLimitCycle_iff d l₁ l₂ x₀ t₀ T).mp hc).1
          nlinarith⟩
        have hper_s : traj d l₁ l₂ x₀ (t + q * T) = traj d l₁ l₂ x₀ t := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
          calc
            traj d l₁ l₂ x₀ (t₀ + r + q * T) =
                traj d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + q * T)) r := by
                  rw [Nat.add_right_comm, traj_add]
            _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ t₀) r := by rw [traj_add_mul_period hc q]
            _ = traj d l₁ l₂ x₀ (t₀ + r) := (traj_add d l₁ l₂ x₀ t₀ r).symm
        rw [← hper_s]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
        rw [hk]
        exact hall k
    obtain ⟨k, hprev, hcur0⟩ :=
      exists_transition_of_not_all (fun k ↦ delayed2 d l₁ (traj d l₁ l₂ x₀ (t₁ + k)))
        (by simpa using hdel2) hnot_all
    rw [← Nat.add_assoc, traj_succ] at hcur0
    set x := traj d l₁ l₂ x₀ (t₁ + k)
    have hx2_eq : (step d l₁ l₂ x).2 = x.2 := step_snd_of_delayed2 hprev
    simp only [delayed2_iff, atNode1_iff, atNode2_iff] at hprev hcur0
    rcases hprev with ⟨hx2_n1, ho1_n1⟩ | ⟨hx2_n2, ho1_n2⟩
    · -- Case 3: Cluster 2 was delayed at node 1 (`x.2 = -1`).
      have hx1_moves : ¬delayed1 d l₂ x := by
        intro hd1x
        apply hcur0
        refine Or.inl ⟨by rw [hx2_eq]; exact hx2_n1, ?_⟩
        rw [step_fst_of_delayed1 hd1x]
        exact ho1_n1
      have hx1_next : (step d l₁ l₂ x).1 = (l₁ : ZMod n) - 1 := by
        have hnot_occ : ¬(occupiesNode1 l₁ (x.1 + 1) ∨ x.1 + 1 = -1) := fun ho ↦
          hcur0 (Or.inl ⟨by rw [hx2_eq]; exact hx2_n1, by rwa [step_fst_of_not_delayed1 hx1_moves]⟩)
        rw [step_fst_of_not_delayed1 hx1_moves]
        rw [occupiesNode1_iff] at ho1_n1 hnot_occ
        have h1 : (x.1 + 1).val < l₁ := by
          rcases ho1_n1 with ho1 | ha1
          · rw [zmod_val_add_one]
            split_ifs <;> omega
          · rw [ha1]
            have : (-1 : ZMod n) + 1 = 0 := by ring
            rw [this, ZMod.val_zero]
            exact hl₁_pos
        have h2 : ¬((x.1 + 1).val + 1 < l₁) := fun h ↦ hnot_occ (Or.inl h)
        apply ZMod.val_injective
        rw [zmod_val_d_sub_one hl₁_pos hl₁]
        omega
      have hstate1 : traj d l₁ l₂ x₀ (t₁ + k + 1) = ((l₁ : ZMod n) - 1, -1) := by
        rw [traj_succ]
        ext
        · exact hx1_next
        · rw [hx2_eq, hx2_n1]
      have hnd2_1 : ¬delayed2 d l₁ ((l₁ : ZMod n) - 1, -1) := by
        simp only [delayed2_iff, atNode1_iff, atNode2_iff]
        rintro (⟨_, ho1 | ha1⟩ | ⟨ha2, _⟩)
        · exact not_occupiesNode1_of_sub_one hl₁_pos hl₁ ho1
        · have hl₁_zero : (l₁ : ZMod n) = 0 := by
            calc
              (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
              _ = (-1) + 1 := by rw [ha1]
              _ = 0 := by ring
          exact zmod_natCast_ne_zero hl₁_pos hl₁ hl₁_zero
        · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
            ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
      by_cases hd1_1 : delayed1 d l₂ ((l₁ : ZMod n) - 1, -1)
      · -- Subcase 3b: Cluster 1 hits node 2 (`l₁ = d`) with cluster 2 at node 2 (`n - d < l₂`).
        have h_at2 : ((l₁ : ZMod n) - 1) = (d : ZMod n) - 1 := by
          simp only [delayed1_iff, atNode1_iff, atNode2_iff] at hd1_1
          rcases hd1_1 with ⟨ha1, _⟩ | ⟨ha2, _⟩
          · have hl₁_zero : (l₁ : ZMod n) = 0 := by
              calc
                (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
                _ = (-1) + 1 := by rw [ha1]
                _ = 0 := by ring
            exact False.elim (zmod_natCast_ne_zero hl₁_pos hl₁ hl₁_zero)
          · exact ha2
        have hl₁_eq : l₁ = d := by
          have h1 : (l₁ : ZMod n) = (d : ZMod n) := by
            calc
              (l₁ : ZMod n) = ((l₁ : ZMod n) - 1) + 1 := by ring
              _ = ((d : ZMod n) - 1) + 1 := by rw [h_at2]
              _ = (d : ZMod n) := by ring
          have hval := congrArg ZMod.val h1
          rw [zmod_natCast_val_lt hl₁, zmod_natCast_val_lt hd2] at hval
          exact hval
        have hnd_lt_l₂ : n - d < l₂ := by
          simp only [delayed1_iff, atNode1_iff, atNode2_iff] at hd1_1
          rcases hd1_1 with ⟨_, ho2⟩ | ⟨_, ho2⟩
          · exact False.elim (not_occupiesNode1_neg_one hn hl₂ ho2)
          · exact (occupiesNode2_neg_one_iff hn hd1 hd2).mp ho2
        have hstate2 : traj d l₁ l₂ x₀ (t₁ + k + 2) = ((d : ZMod n) - 1, 0) := by
          rw [traj_succ, hstate1]
          ext
          · rw [step_fst_of_delayed1 hd1_1, h_at2]
          · rw [step_snd_of_not_delayed2 hnd2_1]
            ring
        have hadv :=
          advance_snd_while_fst_at_d_sub_one hp hstate2 (d + l₂ - n - 1) (le_refl _)
        have hstate3 : traj d l₁ l₂ x₀ (t₁ + k + 2 + (d + l₂ - n - 1)) =
            ((d : ZMod n) - 1, ((d + l₂ - n - 1 : ℕ) : ZMod n)) := by
          rw [traj_add, hadv]
        have hcast_dl₂ :
            (((d + l₂ - n - 1 : ℕ) : ZMod n)) = (d : ZMod n) + (l₂ : ZMod n) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
            ZMod.natCast_self]
          ring
        have hnd1_3 :
            ¬delayed1 d l₂ ((d : ZMod n) - 1, ((d + l₂ - n - 1 : ℕ) : ZMod n)) := by
          simp only [delayed1_iff, atNode1_iff, atNode2_iff]
          rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
          · exact not_atNode1_and_atNode2 hn hd1 hd2 ((d : ZMod n) - 1)
              ⟨(atNode1_iff _).mpr ha1, (atNode2_iff _ _).mpr rfl⟩
          · rw [hcast_dl₂] at ho2
            exact not_occupiesNode2_of_add_sub_one hl₂_pos hl₂ ho2
        have hnd2_3 :
            ¬delayed2 d l₁ ((d : ZMod n) - 1, ((d + l₂ - n - 1 : ℕ) : ZMod n)) := by
          refine not_delayed2_of_not_atNode ?_ ?_
          · intro h
            dsimp only at h
            rw [zmod_natCast_eq_neg_one_iff hn (by omega)] at h
            omega
          · intro h
            dsimp only at h
            rw [zmod_natCast_eq_d_sub_one_iff hd1 hd2 (by omega)] at h
            omega
        refine ⟨t₁ + k + 2 + (d + l₂ - n - 1) + 1, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [traj_succ, hstate3]
        ext
        · rw [step_fst_of_not_delayed1 hnd1_3]
          ring
        · rw [step_snd_of_not_delayed2 hnd2_3, hcast_dl₂]
          ring
      · -- Subcase 3a: Both advance to `(l₁, 0)`.
        refine ⟨t₁ + k + 2, by omega, Or.inl ?_⟩
        rw [traj_succ, hstate1]
        ext
        · rw [step_fst_of_not_delayed1 hd1_1]
          ring
        · rw [step_snd_of_not_delayed2 hnd2_1]
          ring
    · -- Case 4: Cluster 2 was delayed at node 2 (`x.2 = d - 1`).
      have hx1_moves : ¬delayed1 d l₂ x := by
        intro hd1x
        apply hcur0
        refine Or.inr ⟨by rw [hx2_eq]; exact hx2_n2, ?_⟩
        rw [step_fst_of_delayed1 hd1x]
        exact ho1_n2
      have hx1_next : (step d l₁ l₂ x).1 = (d : ZMod n) + (l₁ : ZMod n) - 1 := by
        have hnot_occ : ¬(occupiesNode2 d l₁ (x.1 + 1) ∨ x.1 + 1 = (d : ZMod n) - 1) := fun ho ↦
          hcur0 (Or.inr ⟨by rw [hx2_eq]; exact hx2_n2, by rwa [step_fst_of_not_delayed1 hx1_moves]⟩)
        rw [step_fst_of_not_delayed1 hx1_moves]
        rw [occupiesNode2_iff] at ho1_n2 hnot_occ
        have hsub : x.1 + 1 - (d : ZMod n) = (x.1 - (d : ZMod n)) + 1 := by ring
        have h1 : (x.1 - (d : ZMod n) + 1).val < l₁ := by
          rcases ho1_n2 with ho1 | ha2
          · rw [zmod_val_add_one]
            split_ifs <;> omega
          · have ha2' : x.1 - (d : ZMod n) = -1 := by
              rw [ha2]
              ring
            rw [ha2']
            have : (-1 : ZMod n) + 1 = 0 := by ring
            rw [this, ZMod.val_zero]
            exact hl₁_pos
        have h2 : ¬((x.1 - (d : ZMod n) + 1).val + 1 < l₁) :=
          fun h ↦ hnot_occ (Or.inl (by rwa [hsub]))
        have hval_eq : (x.1 - (d : ZMod n) + 1).val = l₁ - 1 := by omega
        have hsub_eq : x.1 + 1 - (d : ZMod n) = (l₁ : ZMod n) - 1 := by
          apply ZMod.val_injective
          rw [hsub, hval_eq, zmod_val_d_sub_one hl₁_pos hl₁]
        calc
          x.1 + 1 = (x.1 + 1 - (d : ZMod n)) + (d : ZMod n) := by ring
          _ = ((l₁ : ZMod n) - 1) + (d : ZMod n) := by rw [hsub_eq]
          _ = (d : ZMod n) + (l₁ : ZMod n) - 1 := by ring
      have hstate1 : traj d l₁ l₂ x₀ (t₁ + k + 1) =
          ((d : ZMod n) + (l₁ : ZMod n) - 1, (d : ZMod n) - 1) := by
        rw [traj_succ]
        ext
        · exact hx1_next
        · rw [hx2_eq, hx2_n2]
      have hnd2_1 : ¬delayed2 d l₁ ((d : ZMod n) + (l₁ : ZMod n) - 1, (d : ZMod n) - 1) := by
        simp only [delayed2_iff, atNode1_iff, atNode2_iff]
        rintro (⟨ha1, _⟩ | ⟨_, ho1 | ha2⟩)
        · exact not_atNode1_and_atNode2 hn hd1 hd2 ((d : ZMod n) - 1)
            ⟨(atNode1_iff _).mpr ha1, (atNode2_iff _ _).mpr rfl⟩
        · exact not_occupiesNode2_of_add_sub_one hl₁_pos hl₁ ho1
        · have hl₁_zero : (l₁ : ZMod n) = 0 := by
            calc
              (l₁ : ZMod n) = ((d : ZMod n) + (l₁ : ZMod n) - 1) - ((d : ZMod n) - 1) := by ring
              _ = ((d : ZMod n) - 1) - ((d : ZMod n) - 1) := by rw [ha2]
              _ = 0 := by ring
          exact zmod_natCast_ne_zero hl₁_pos hl₁ hl₁_zero
      by_cases hd1_1 : delayed1 d l₂ ((d : ZMod n) + (l₁ : ZMod n) - 1, (d : ZMod n) - 1)
      · -- Subcase 4b: Cluster 1 hits node 1 (`l₁ = n - d`) with cluster 2 at node 1 (`d < l₂`).
        have h_at1 : ((d : ZMod n) + (l₁ : ZMod n) - 1) = -1 := by
          simp only [delayed1_iff, atNode1_iff, atNode2_iff] at hd1_1
          rcases hd1_1 with ⟨ha1, _⟩ | ⟨ha2, _⟩
          · exact ha1
          · have hl₁_zero : (l₁ : ZMod n) = 0 := by
              calc
                (l₁ : ZMod n) = ((d : ZMod n) + (l₁ : ZMod n) - 1) - ((d : ZMod n) - 1) := by ring
                _ = ((d : ZMod n) - 1) - ((d : ZMod n) - 1) := by rw [ha2]
                _ = 0 := by ring
            exact False.elim (zmod_natCast_ne_zero hl₁_pos hl₁ hl₁_zero)
        have hl₁_eq : l₁ = n - d := by
          have h1 : (d : ZMod n) + (l₁ : ZMod n) = 0 := by
            calc
              (d : ZMod n) + (l₁ : ZMod n) = ((d : ZMod n) + (l₁ : ZMod n) - 1) + 1 := by ring
              _ = (-1) + 1 := by rw [h_at1]
              _ = 0 := by ring
          have hcast : (d : ZMod n) + (l₁ : ZMod n) = (((d + l₁ : ℕ) : ZMod n)) := by
            push_cast
            ring
          rw [hcast] at h1
          have hval := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_zero] at hval
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hval
          have hm_le : m ≤ 1 := by nlinarith
          have hm_pos : 1 ≤ m := by nlinarith
          have hm_eq : m = 1 := by omega
          subst hm_eq
          simp only [mul_one] at hm
          omega
        have hd_lt_l₂ : d < l₂ := by
          simp only [delayed1_iff, atNode1_iff, atNode2_iff] at hd1_1
          rcases hd1_1 with ⟨_, ho2⟩ | ⟨_, ho2⟩
          · exact (occupiesNode1_d_sub_one_iff hd1 hd2).mp ho2
          · exact False.elim (not_occupiesNode2_d_sub_one hn hl₂ ho2)
        have hstate2 : traj d l₁ l₂ x₀ (t₁ + k + 2) = (-1, (d : ZMod n)) := by
          rw [traj_succ, hstate1]
          ext
          · rw [step_fst_of_delayed1 hd1_1, h_at1]
          · rw [step_snd_of_not_delayed2 hnd2_1]
            ring
        have hadv :=
          advance_snd_while_fst_at_neg_one hp hd_lt_l₂ hstate2 (l₂ - d - 1) (le_refl _)
        have hstate3 :
            traj d l₁ l₂ x₀ (t₁ + k + 2 + (l₂ - d - 1)) = (-1, (l₂ : ZMod n) - 1) := by
          rw [traj_add, hadv]
          ext
          · rfl
          · rw [Nat.cast_sub (by omega), Nat.cast_sub (le_of_lt hd_lt_l₂), Nat.cast_one]
            ring
        have hnd1_3 : ¬delayed1 d l₂ (-1, (l₂ : ZMod n) - 1) := by
          simp only [delayed1_iff, atNode1_iff, atNode2_iff]
          rintro (⟨_, ho2⟩ | ⟨ha2, _⟩)
          · exact not_occupiesNode1_of_sub_one hl₂_pos hl₂ ho2
          · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩
        have hnd2_3 : ¬delayed2 d l₁ (-1, (l₂ : ZMod n) - 1) := by
          refine not_delayed2_of_not_atNode ?_ ?_
          · intro h
            dsimp only at h
            have h0 : (l₂ : ZMod n) = 0 := by
              calc
                (l₂ : ZMod n) = ((l₂ : ZMod n) - 1) + 1 := by ring
                _ = (-1) + 1 := by rw [h]
                _ = 0 := by ring
            exact zmod_natCast_ne_zero hl₂_pos hl₂ h0
          · intro h
            dsimp only at h
            have hcast : (((l₂ - 1 : ℕ) : ZMod n)) = (l₂ : ZMod n) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have := (zmod_natCast_eq_d_sub_one_iff hd1 hd2 (by omega : l₂ - 1 < n)).mp
              (hcast.trans h)
            omega
        refine ⟨t₁ + k + 2 + (l₂ - d - 1) + 1, by omega, Or.inr (Or.inl ?_)⟩
        rw [traj_succ, hstate3]
        ext
        · rw [step_fst_of_not_delayed1 hnd1_3]
          ring
        · rw [step_snd_of_not_delayed2 hnd2_3]
          ring
      · -- Subcase 4a: Both advance to `(d + l₁, d)`.
        refine ⟨t₁ + k + 2, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [traj_succ, hstate1]
        ext
        · rw [step_fst_of_not_delayed1 hd1_1]
          ring
        · rw [step_snd_of_not_delayed2 hnd2_1]
          ring

end

end Papers.arxiv_2104_09544
