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

public import «Papers».arxiv_2104_09544.IntermediateCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth Parameter Regime and Complete Velocity Spectrum (Section 8)

Formalizes the fourth parameter regime (`l₁ ≤ d`, `n - d < l₂`, `n < l₁ + l₂`) of Yashina,
Tatashev, and Fomina (`arXiv:2104.09544v1`), which lies outside the `l₁ ≤ n - d` vs `l₁ > n - d`
split between Theorems 2 and 3 (see `## Formalization Notes` in
`Papers/arxiv-2104.09544/README.md`), and establishes the unconditional four-regime velocity
spectrum:

- `Papers.«arxiv-2104.09544».fourth_regime_double_delay_cycle`: limit cycle of period
  `T = 2 * (l₁ + l₂) - n` through `(0, l₂)` and `(d, d + l₂)` with `v₁ = v₂ = n / T`.
- `Papers.«arxiv-2104.09544».fourth_regime_minimal_period`: proof that `T = 2 * (l₁ + l₂) - n` is
  the minimal positive period of `step d l₁ l₂` at `(0, l₂)`.
- `Papers.«arxiv-2104.09544».conclusion_velocity_spectrum`: unconditional Section 8 synthesis
  across all `ValidParams n d l₁ l₂` (`v ∈ {1, n / (l₁ + l₂), 0, n / (2 * (l₁ + l₂) - n)}`).
- `Papers.«arxiv-2104.09544».nonvacuity_fourth_regime`: witness `(4, 2, 2, 3)` at `(0, 3)`.
-/

namespace Papers.arxiv_2104_09544

open Filter Topology

public section

/-! ### Private multi-step segment helpers -/

private lemma step_both_free {n d l₁ l₂ : ℕ} {x : State n}
    (hnd1 : ¬delayed1 d l₂ x) (hnd2 : ¬delayed2 d l₁ x) :
    traj d l₁ l₂ x 1 = (x.1 + 1, x.2 + 1) ∧ dist1 d l₁ l₂ x 1 = 1 ∧ dist2 d l₁ l₂ x 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [traj_succ, traj_zero]; ext
    · exact step_fst_of_not_delayed1 hnd1
    · exact step_snd_of_not_delayed2 hnd2
  · rw [dist1_succ, dist1_zero, traj_zero, ite_eq_right (fun h ↦ False.elim (hnd1 h))]
  · rw [dist2_succ, dist2_zero, traj_zero, ite_eq_right (fun h ↦ False.elim (hnd2 h))]

private lemma both_seg {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (k : ℕ)
    (hf : ∀ j < k, ¬delayed1 d l₂ (x₀.1 + (j : ZMod n), x₀.2 + (j : ZMod n)) ∧
      ¬delayed2 d l₁ (x₀.1 + (j : ZMod n), x₀.2 + (j : ZMod n))) :
    traj d l₁ l₂ x₀ k = (x₀.1 + (k : ZMod n), x₀.2 + (k : ZMod n)) ∧
      dist1 d l₁ l₂ x₀ k = k ∧ dist2 d l₁ l₂ x₀ k = k := by
  refine ⟨both_advance_segment d l₁ l₂ x₀ k hf, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hd1, hd2⟩ := ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
    obtain ⟨hnd1, hnd2⟩ := hf k (Nat.lt_succ_self k)
    rw [dist1_succ, dist2_succ, hd1, hd2,
      both_advance_segment d l₁ l₂ x₀ k (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)),
      ite_eq_right (fun h ↦ False.elim (hnd1 h)), ite_eq_right (fun h ↦ False.elim (hnd2 h))]
    exact ⟨rfl, rfl⟩

private lemma hold1_seg {n : ℕ} (d l₁ l₂ : ℕ) (a y₀ : ZMod n) (k : ℕ)
    (hs : ∀ j < k, delayed1 d l₂ (a, y₀ + (j : ZMod n)) ∧ ¬delayed2 d l₁ (a, y₀ + (j : ZMod n))) :
    traj d l₁ l₂ (a, y₀) k = (a, y₀ + (k : ZMod n)) ∧
      dist1 d l₁ l₂ (a, y₀) k = 0 ∧ dist2 d l₁ l₂ (a, y₀) k = k := by
  refine ⟨fst_hold_snd_advance d l₁ l₂ a y₀ k hs, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hd1, hd2⟩ := ih (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))
    obtain ⟨hd1', hnd2⟩ := hs k (Nat.lt_succ_self k)
    rw [dist1_succ, dist2_succ, hd1, hd2,
      fst_hold_snd_advance d l₁ l₂ a y₀ k (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)),
      ite_eq_right (fun h ↦ False.elim (hnd2 h))]
    simp only [hd1', ↓reduceIte, add_zero, and_self]

private lemma hold2_seg {n : ℕ} (d l₁ l₂ : ℕ) (x₀ b : ZMod n) (k : ℕ)
    (hs : ∀ j < k, ¬delayed1 d l₂ (x₀ + (j : ZMod n), b) ∧ delayed2 d l₁ (x₀ + (j : ZMod n), b)) :
    traj d l₁ l₂ (x₀, b) k = (x₀ + (k : ZMod n), b) ∧
      dist1 d l₁ l₂ (x₀, b) k = k ∧ dist2 d l₁ l₂ (x₀, b) k = 0 := by
  refine ⟨fst_advance_snd_hold d l₁ l₂ x₀ b k hs, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hd1, hd2⟩ := ih (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))
    obtain ⟨hnd1, hd2'⟩ := hs k (Nat.lt_succ_self k)
    rw [dist1_succ, dist2_succ, hd1, hd2,
      fst_advance_snd_hold d l₁ l₂ x₀ b k (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)),
      ite_eq_right (fun h ↦ False.elim (hnd1 h))]
    simp only [hd2', ↓reduceIte, add_zero, and_self]

/-! ### Private modular arithmetic helpers -/

private lemma val_cast_lt {n k : ℕ} (hk : k < n) : ((k : ZMod n)).val = k := by
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma cast_ne_neg1 {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n) : ((k : ZMod n)) ≠ -1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  rw [zmod_eq_neg_one_iff hn, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h
  omega

private lemma cast_ne_d_sub1 {n d k : ℕ} (hd1 : 0 < d) (hd2 : d < n) (hk : k < n)
    (hne : k + 1 ≠ d) : ((k : ZMod n)) ≠ (d : ZMod n) - 1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  have hd_sub : ((d : ZMod n) - 1).val = d - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega), val_cast_lt (by omega)]
  rw [val_cast_lt hk, hd_sub] at hval
  omega

private lemma not_d1_cast {n d l₂ k : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : k + 1 < n) (hne : k + 1 ≠ d) (y : ZMod n) : ¬delayed1 d l₂ ((k : ZMod n), y) := by
  simp only [delayed1_iff, atNode1_iff, atNode2_iff]
  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
  · exact cast_ne_neg1 hn hk h1
  · exact cast_ne_d_sub1 hd1 hd2 (by omega) hne h2

private lemma not_d2_cast {n d l₁ k : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : k + 1 < n) (hne : k + 1 ≠ d) (x : ZMod n) : ¬delayed2 d l₁ (x, (k : ZMod n)) := by
  simp only [delayed2_iff, atNode1_iff, atNode2_iff]
  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
  · exact cast_ne_neg1 hn hk h1
  · exact cast_ne_d_sub1 hd1 hd2 (by omega) hne h2

private lemma not_d1_add {n d l₂ a j : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : a + j + 1 < n) (hne : a + j + 1 ≠ d) (y : ZMod n) :
    ¬delayed1 d l₂ ((a : ZMod n) + (j : ZMod n), y) := by
  rw [← Nat.cast_add]; exact not_d1_cast hn hd1 hd2 hk hne y

private lemma not_d2_add {n d l₁ b j : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    (hk : b + j + 1 < n) (hne : b + j + 1 ≠ d) (x : ZMod n) :
    ¬delayed2 d l₁ (x, (b : ZMod n) + (j : ZMod n)) := by
  rw [← Nat.cast_add]; exact not_d2_cast hn hd1 hd2 hk hne x

private lemma not_d1_d_sub1 {n d l₂ : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    {y : ZMod n} (hno : ¬occupiesNode2 d l₂ y) : ¬delayed1 d l₂ ((d : ZMod n) - 1, y) := by
  simp only [delayed1_iff, atNode1_iff, atNode2_iff]
  rintro (⟨ha1, _⟩ | ⟨_, ho2⟩)
  · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
      ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha1.symm⟩
  · exact hno ho2

private lemma not_d2_neg1 {n d l₁ : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    {x : ZMod n} (hno : ¬occupiesNode1 l₁ x) (hne : x ≠ -1) : ¬delayed2 d l₁ (x, -1) := by
  simp only [delayed2_iff, atNode1_iff, atNode2_iff]
  rintro (⟨_, ho1 | ha1⟩ | ⟨ha2, _⟩)
  · exact hno ho1
  · exact hne ha1
  · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
      ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩

private lemma not_d2_d_sub1 {n d l₁ : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n)
    {x : ZMod n} (hno : ¬occupiesNode2 d l₁ x) (hne : x ≠ (d : ZMod n) - 1) :
    ¬delayed2 d l₁ (x, (d : ZMod n) - 1) := by
  simp only [delayed2_iff, atNode1_iff, atNode2_iff]
  rintro (⟨ha1, _⟩ | ⟨_, ho2 | ha2⟩)
  · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
      ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha1.symm⟩
  · exact hno ho2
  · exact hne ha2

private lemma sub_cast_val {n a b : ℕ} (hb : b < n) (hlt : a < b) :
    (((a : ZMod n) - (b : ZMod n))).val = n + a - b := by
  have : NeZero n := ⟨by omega⟩
  have hcast : (a : ZMod n) - (b : ZMod n) = (((n + a - b : ℕ) : ZMod n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [hcast, val_cast_lt (by omega)]

private lemma occ2_neg1_iff {n d l : ℕ} (hd1 : 0 < d) (hd2 : d < n) :
    occupiesNode2 d l (-1 : ZMod n) ↔ n - d < l := by
  have : NeZero n := ⟨by omega⟩
  have hcast : (-1 : ZMod n) - (d : ZMod n) = (((n - 1 - d : ℕ) : ZMod n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [occupiesNode2_iff, hcast, val_cast_lt (by omega)]
  omega

private lemma unpack4 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    2 ≤ n ∧ 0 < d ∧ d < n ∧ 2 ≤ l₁ ∧ l₁ ≤ d ∧ l₁ < l₂ ∧ d < l₂ ∧ l₂ < n ∧
      0 < 2 * (l₁ + l₂) - n := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have h2d := hp.two_d_le
  have hl₂ := hp.l₂_lt_n
  have := hnd_l₂
  refine ⟨hn, hd1, hd2, by omega, hl₁_d, by omega, by omega, hl₂, by omega⟩

/-! ### Half 1: `(0, l₂)` to `(d, d + l₂)` in `l₁ + l₂ + d - n` steps -/

private lemma half1_pref {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ (0, (l₂ : ZMod n)) (l₁ - 1) = (((l₁ - 1 : ℕ) : ZMod n), -1) ∧
      dist1 d l₁ l₂ (0, (l₂ : ZMod n)) (l₁ - 1) = l₁ - 1 ∧
      dist2 d l₁ l₂ (0, (l₂ : ZMod n)) (l₁ - 1) = n - 1 - l₂ := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hseg1, hd1_1, hd2_1⟩ :=
    both_seg d l₁ l₂ ((0 : ZMod n), (l₂ : ZMod n)) (n - 1 - l₂) (by
      intro j hj; dsimp only; rw [zero_add]
      exact ⟨not_d1_cast hn hd1 hd2 (by omega) (by omega) _,
        not_d2_add (b := l₂) hn hd1 hd2 (by omega) (by omega) _⟩)
  have hstate1 :
      traj d l₁ l₂ (0, (l₂ : ZMod n)) (n - 1 - l₂) = (((n - 1 - l₂ : ℕ) : ZMod n), -1) := by
    rw [hseg1]; ext
    · simp
    · dsimp only
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]; ring
  obtain ⟨hseg2, hd1_2, hd2_2⟩ :=
    hold2_seg d l₁ l₂ (((n - 1 - l₂ : ℕ) : ZMod n)) (-1) (l₁ + l₂ - n) (by
      intro j hj
      refine ⟨not_d1_add (a := n - 1 - l₂) hn hd1 hd2 (by omega) (by omega) _, ?_⟩
      simp only [delayed2_iff, atNode1_iff]
      refine Or.inl ⟨trivial, Or.inl ?_⟩
      rw [occupiesNode1_iff, ← Nat.cast_add, val_cast_lt (by omega)]; omega)
  have hlen : (n - 1 - l₂) + (l₁ + l₂ - n) = l₁ - 1 := by omega
  rw [← hlen, traj_add, dist1_add, dist2_add, hstate1, hseg2, hd1_1, hd1_2, hd2_1, hd2_2]
  refine ⟨?_, by omega, by omega⟩
  ext
  · dsimp only; rw [← Nat.cast_add, hlen]
  · rfl

private lemma step_d1_dl2 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) 1 =
        ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) 1 = 1 ∧
      dist2 d l₁ l₂ ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) 1 = 1 := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hseg, hd1_1, hd2_1⟩ :=
    step_both_free (d := d) (l₁ := l₁) (l₂ := l₂)
      (x := ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1))
      (not_d1_d_sub1 hn hd1 hd2 (by
        have hsub : ((d : ZMod n) + (l₂ : ZMod n) - 1) - (d : ZMod n) = (l₂ : ZMod n) - 1 := by ring
        rw [occupiesNode2_iff, hsub, zmod_val_d_sub_one (d := l₂) (by omega) hl₂]; omega)) (by
      have hcast : (d : ZMod n) + (l₂ : ZMod n) - 1 = (((d + l₂ - n - 1 : ℕ) : ZMod n)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
          Nat.cast_one]; ring
      rw [hcast]; exact not_d2_cast hn hd1 hd2 (by omega) (by omega) _)
  rw [hseg, hd1_1, hd2_1]
  refine ⟨?_, rfl, rfl⟩
  ext <;> dsimp only <;> ring

private lemma seg_d1_dl2 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_lt : l₁ < d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ ((d : ZMod n) - 1, (((d - l₁ - 1 : ℕ) : ZMod n))) (l₁ + l₂ - n + 1) =
        ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ ((d : ZMod n) - 1, (((d - l₁ - 1 : ℕ) : ZMod n))) (l₁ + l₂ - n + 1) = 1 ∧
      dist2 d l₁ l₂ ((d : ZMod n) - 1, (((d - l₁ - 1 : ℕ) : ZMod n))) (l₁ + l₂ - n + 1) =
        l₁ + l₂ - n + 1 := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp (le_of_lt hl₁_lt) hnd_l₂ hgt
  obtain ⟨hseg3, hd1_3, hd2_3⟩ :=
    hold1_seg d l₁ l₂ ((d : ZMod n) - 1) (((d - l₁ - 1 : ℕ) : ZMod n)) (l₁ + l₂ - n) (by
      intro j hj
      refine ⟨?_, not_d2_add (b := d - l₁ - 1) hn hd1 hd2 (by omega) (by omega) _⟩
      simp only [delayed1_iff, atNode2_iff]
      refine Or.inr ⟨trivial, ?_⟩
      rw [occupiesNode2_iff, ← Nat.cast_add, sub_cast_val hd2 (by omega)]; omega)
  have hstate3 :
      traj d l₁ l₂ ((d : ZMod n) - 1, (((d - l₁ - 1 : ℕ) : ZMod n))) (l₁ + l₂ - n) =
        ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) := by
    rw [hseg3]; ext
    · rfl
    · dsimp only
      have hcast : (((d - l₁ - 1 + (l₁ + l₂ - n) + n + 1 : ℕ) : ZMod n)) =
          (d : ZMod n) + (l₂ : ZMod n) := by
        rw [show d - l₁ - 1 + (l₁ + l₂ - n) + n + 1 = d + l₂ by omega, Nat.cast_add]
      calc
        (((d - l₁ - 1 : ℕ) : ZMod n)) + ((l₁ + l₂ - n : ℕ) : ZMod n) =
            (((d - l₁ - 1 + (l₁ + l₂ - n) + n + 1 : ℕ) : ZMod n)) - 1 := by
          push_cast; rw [ZMod.natCast_self]; ring
        _ = (d : ZMod n) + (l₂ : ZMod n) - 1 := by rw [hcast]
  obtain ⟨hs4, hd1_4, hd2_4⟩ := step_d1_dl2 hp (le_of_lt hl₁_lt) hnd_l₂ hgt
  rw [traj_add, dist1_add, dist2_add, hstate3, hs4, hd1_3, hd1_4, hd2_3, hd2_4]
  exact ⟨rfl, by omega, by omega⟩

private lemma half1_lt {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_lt : l₁ < d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) (d + l₂ + 1 - n) =
        ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) (d + l₂ + 1 - n) = d - l₁ + 1 ∧
      dist2 d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) (d + l₂ + 1 - n) = d + l₂ + 1 - n := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp (le_of_lt hl₁_lt) hnd_l₂ hgt
  obtain ⟨hseg1, hd1_1, hd2_1⟩ :=
    step_both_free (d := d) (l₁ := l₁) (l₂ := l₂)
      (x := (((l₁ - 1 : ℕ) : ZMod n), (-1 : ZMod n)))
      (not_d1_cast (k := l₁ - 1) hn hd1 hd2 (by omega) (by omega) _)
      (not_d2_neg1 hn hd1 hd2 (by rw [occupiesNode1_iff, val_cast_lt (by omega)]; omega)
        (cast_ne_neg1 (k := l₁ - 1) hn (by omega)))
  have hstate1 : traj d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) 1 = ((l₁ : ZMod n), 0) := by
    rw [hseg1]; ext
    · dsimp only
      have hcast : ((l₁ - 1 + 1 : ℕ) : ZMod n) = (l₁ : ZMod n) := congrArg Nat.cast (by omega)
      push_cast at hcast; exact hcast
    · dsimp only; ring
  obtain ⟨hseg2, hd1_2, hd2_2⟩ :=
    both_seg d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) (d - l₁ - 1) (by
      intro j hj; dsimp only; rw [zero_add]
      exact ⟨not_d1_add (a := l₁) hn hd1 hd2 (by omega) (by omega) _,
        not_d2_cast hn hd1 hd2 (by omega) (by omega) _⟩)
  have hstate2 :
      traj d l₁ l₂ ((l₁ : ZMod n), 0) (d - l₁ - 1) =
        ((d : ZMod n) - 1, (((d - l₁ - 1 : ℕ) : ZMod n))) := by
    rw [hseg2]; ext
    · dsimp only
      rw [← Nat.cast_add, show l₁ + (d - l₁ - 1) = d - 1 by omega, Nat.cast_sub (by omega),
        Nat.cast_one]
    · simp
  obtain ⟨hrest, hd1_r, hd2_r⟩ := seg_d1_dl2 hp hl₁_lt hnd_l₂ hgt
  have h12 :
      traj d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) (1 + (d - l₁ - 1)) =
        ((d : ZMod n) - 1, (((d - l₁ - 1 : ℕ) : ZMod n))) := by
    rw [traj_add, hstate1, hstate2]
  have hlen1 : (1 + (d - l₁ - 1)) + (l₁ + l₂ - n + 1) = d + l₂ + 1 - n := by omega
  rw [← hlen1, traj_add, dist1_add, dist1_add, dist2_add, dist2_add,
    h12, hstate1, hrest, hd1_1, hd1_2, hd1_r, hd2_1, hd2_2, hd2_r]
  exact ⟨rfl, by omega, by omega⟩

private lemma half1_eq {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_eq : l₁ = d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) (d + l₂ + 1 - n) =
        ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) (d + l₂ + 1 - n) = 1 ∧
      dist2 d l₁ l₂ (((l₁ - 1 : ℕ) : ZMod n), -1) (d + l₂ + 1 - n) = d + l₂ + 1 - n := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp (le_of_eq hl₁_eq) hnd_l₂ hgt
  have hstart : (((l₁ - 1 : ℕ) : ZMod n)) = (d : ZMod n) - 1 := by
    rw [hl₁_eq, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hstart]
  obtain ⟨hseg1, hd1_1, hd2_1⟩ :=
    hold1_seg d l₁ l₂ ((d : ZMod n) - 1) (-1) (d + l₂ - n) (by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; rw [Nat.cast_zero, add_zero]
        refine ⟨?_, not_d2_neg1 hn hd1 hd2 (by
          rw [occupiesNode1_iff, zmod_val_d_sub_one hd1 hd2]; omega) (fun h ↦
            not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr h.symm⟩)⟩
        simp only [delayed1_iff, atNode2_iff]
        exact Or.inr ⟨trivial, (occ2_neg1_iff hd1 hd2).mpr hnd_l₂⟩
      · have hcast : (-1 : ZMod n) + (j : ZMod n) = (((j - 1 : ℕ) : ZMod n)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [hcast]
        refine ⟨?_, not_d2_cast hn hd1 hd2 (by omega) (by omega) _⟩
        simp only [delayed1_iff, atNode2_iff]
        refine Or.inr ⟨trivial, ?_⟩
        rw [occupiesNode2_iff, sub_cast_val hd2 (by omega)]; omega)
  have hstate1 :
      traj d l₁ l₂ ((d : ZMod n) - 1, -1) (d + l₂ - n) =
        ((d : ZMod n) - 1, (d : ZMod n) + (l₂ : ZMod n) - 1) := by
    rw [hseg1]; ext
    · rfl
    · dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  obtain ⟨hs2, hd1_2, hd2_2⟩ := step_d1_dl2 hp (le_of_eq hl₁_eq) hnd_l₂ hgt
  have hlen : (d + l₂ - n) + 1 = d + l₂ + 1 - n := by omega
  rw [← hlen, traj_add, dist1_add, dist2_add, hstate1, hs2, hd1_1, hd1_2, hd2_1, hd2_2]
  exact ⟨rfl, by omega, by omega⟩

private lemma half1_full {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ (0, (l₂ : ZMod n)) (l₁ + l₂ + d - n) =
        ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (0, (l₂ : ZMod n)) (l₁ + l₂ + d - n) = d ∧
      dist2 d l₁ l₂ (0, (l₂ : ZMod n)) (l₁ + l₂ + d - n) = d := by
  obtain ⟨_, hd1, _, _, _, _, _, _, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hp1, hd1_p, hd2_p⟩ := half1_pref hp hl₁_d hnd_l₂ hgt
  have hlen : (l₁ - 1) + (d + l₂ + 1 - n) = l₁ + l₂ + d - n := by omega
  rw [← hlen, traj_add, dist1_add, dist2_add, hp1, hd1_p, hd2_p]
  rcases Nat.lt_or_eq_of_le hl₁_d with hl₁_lt | hl₁_eq
  · obtain ⟨hs, hd1_s, hd2_s⟩ := half1_lt hp hl₁_lt hnd_l₂ hgt
    rw [hs, hd1_s, hd2_s]; exact ⟨rfl, by omega, by omega⟩
  · obtain ⟨hs, hd1_s, hd2_s⟩ := half1_eq hp hl₁_eq hnd_l₂ hgt
    rw [hs, hd1_s, hd2_s]; exact ⟨rfl, by omega, by omega⟩

/-! ### Half 2: `(d, d + l₂)` to `(0, l₂)` in `l₁ + l₂ - d` steps -/

private lemma half2_pref {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (l₁ - 1) =
        (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) ∧
      dist1 d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (l₁ - 1) = l₁ - 1 ∧
      dist2 d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (l₁ - 1) = n - 1 - l₂ := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  have h2d := hp.two_d_le
  have hstart_snd : (d : ZMod n) + (l₂ : ZMod n) = (((d + l₂ - n : ℕ) : ZMod n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  rw [hstart_snd]
  obtain ⟨hseg1, hd1_1, hd2_1⟩ :=
    both_seg d l₁ l₂ ((d : ZMod n), (((d + l₂ - n : ℕ) : ZMod n))) (n - 1 - l₂) (by
      intro j hj; dsimp only
      exact ⟨not_d1_add (a := d) hn hd1 hd2 (by omega) (by omega) _,
        not_d2_add (b := d + l₂ - n) hn hd1 hd2 (by omega) (by omega) _⟩)
  have hstate1 :
      traj d l₁ l₂ ((d : ZMod n), (((d + l₂ - n : ℕ) : ZMod n))) (n - 1 - l₂) =
        (((d + n - 1 - l₂ : ℕ) : ZMod n), (d : ZMod n) - 1) := by
    rw [hseg1]; ext
    · dsimp only; rw [← Nat.cast_add, show d + (n - 1 - l₂) = d + n - 1 - l₂ by omega]
    · dsimp only
      rw [← Nat.cast_add, show d + l₂ - n + (n - 1 - l₂) = d - 1 by omega,
        Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨hseg2, hd1_2, hd2_2⟩ :=
    hold2_seg d l₁ l₂ (((d + n - 1 - l₂ : ℕ) : ZMod n)) ((d : ZMod n) - 1)
      (l₁ + l₂ - n) (by
        intro j hj
        refine ⟨not_d1_add (a := d + n - 1 - l₂) hn hd1 hd2 (by omega) (by omega) _, ?_⟩
        simp only [delayed2_iff, atNode2_iff]
        refine Or.inr ⟨trivial, Or.inl ?_⟩
        have hsub : (((d + n - 1 - l₂ : ℕ) : ZMod n)) + (j : ZMod n) - (d : ZMod n) =
            (((n - 1 - l₂ + j : ℕ) : ZMod n)) := by
          rw [← Nat.cast_add, show d + n - 1 - l₂ + j = (n - 1 - l₂ + j) + d by omega,
            Nat.cast_add]; ring
        rw [occupiesNode2_iff, hsub, val_cast_lt (by omega)]; omega)
  have hlen : (n - 1 - l₂) + (l₁ + l₂ - n) = l₁ - 1 := by omega
  rw [← hlen, traj_add, dist1_add, dist2_add, hstate1, hseg2, hd1_1, hd1_2, hd2_1, hd2_2]
  refine ⟨?_, by omega, by omega⟩
  ext
  · dsimp only
    rw [← Nat.cast_add, show d + n - 1 - l₂ + (l₁ + l₂ - n) = d + l₁ - 1 by omega]
  · rfl

private lemma tail_eq_n1 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) (heq : d + l₁ = n) :
    traj d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) =
        (-1, (l₂ : ZMod n) - 1) ∧
      dist1 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) = 0 ∧
      dist2 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) = l₂ - d := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, _, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  have hstart : (((d + l₁ - 1 : ℕ) : ZMod n)) = -1 := by
    rw [heq, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]; ring
  rw [hstart]
  obtain ⟨hseg1, hd1_1, hd2_1⟩ :=
    hold1_seg d l₁ l₂ (-1) ((d : ZMod n) - 1) (l₂ - d) (by
      intro j hj
      have hcast : ((d : ZMod n) - 1) + (j : ZMod n) = (((d - 1 + j : ℕ) : ZMod n)) := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega), ← Nat.cast_add]
      rw [hcast]
      refine ⟨?_, ?_⟩
      · simp only [delayed1_iff, atNode1_iff]
        refine Or.inl ⟨trivial, ?_⟩
        rw [occupiesNode1_iff, val_cast_lt (by omega)]; omega
      · by_cases hj0 : j = 0
        · subst hj0; rw [← hcast, Nat.cast_zero, add_zero]
          exact not_d2_d_sub1 (l₁ := l₁) hn hd1 hd2
            (by rw [occ2_neg1_iff hd1 hd2]; omega)
            (fun h ↦ not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
              ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr h⟩)
        · exact not_d2_cast hn hd1 hd2 (by omega) (by omega) _)
  rw [hseg1, hd1_1, hd2_1]
  refine ⟨?_, rfl, rfl⟩
  ext
  · rfl
  · dsimp only
    calc (d : ZMod n) - 1 + ((l₂ - d : ℕ) : ZMod n) =
          ((d : ZMod n) + ((l₂ - d : ℕ) : ZMod n)) - 1 := by ring
      _ = (l₂ : ZMod n) - 1 := by rw [← Nat.cast_add, show d + (l₂ - d) = l₂ by omega]

private lemma tail_lt_mid_n1 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) (hlt : d + l₁ < n) :
    traj d l₁ l₂ (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) (l₁ + l₂ - n) =
        (-1, (l₂ : ZMod n) - 1) ∧
      dist1 d l₁ l₂ (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) (l₁ + l₂ - n) = 0 ∧
      dist2 d l₁ l₂ (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) (l₁ + l₂ - n) = l₁ + l₂ - n := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hseg1, hd1_1, hd2_1⟩ :=
    hold1_seg d l₁ l₂ (-1) (((n - 1 - l₁ : ℕ) : ZMod n)) (l₁ + l₂ - n) (by
      intro j hj
      refine ⟨?_, not_d2_add (b := n - 1 - l₁) hn hd1 hd2 (by omega) (by omega) _⟩
      simp only [delayed1_iff, atNode1_iff]
      refine Or.inl ⟨trivial, ?_⟩
      rw [occupiesNode1_iff, ← Nat.cast_add, val_cast_lt (by omega)]; omega)
  rw [hseg1, hd1_1, hd2_1]
  refine ⟨?_, rfl, rfl⟩
  ext
  · rfl
  · dsimp only
    rw [← Nat.cast_add, show n - 1 - l₁ + (l₁ + l₂ - n) = l₂ - 1 by omega,
      Nat.cast_sub (by omega), Nat.cast_one]

private lemma tail_lt_n1 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) (hlt : d + l₁ < n) :
    traj d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) =
        (-1, (l₂ : ZMod n) - 1) ∧
      dist1 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) = n - d - l₁ ∧
      dist2 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) = l₂ - d := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, _, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hseg1, hd1_1, hd2_1⟩ :=
    step_both_free (d := d) (l₁ := l₁) (l₂ := l₂)
      (x := (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1))
      (not_d1_cast (k := d + l₁ - 1) hn hd1 hd2 (by omega) (by omega) _)
      (not_d2_d_sub1 hn hd1 hd2 (by
        have hsub : (((d + l₁ - 1 : ℕ) : ZMod n)) - (d : ZMod n) = (((l₁ - 1 : ℕ) : ZMod n)) := by
          rw [show d + l₁ - 1 = (l₁ - 1) + d by omega, Nat.cast_add]; ring
        rw [occupiesNode2_iff, hsub, val_cast_lt (by omega)]; omega)
        (cast_ne_d_sub1 (k := d + l₁ - 1) hd1 hd2 (by omega) (by omega)))
  have hstate1 :
      traj d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) 1 =
        (((d + l₁ : ℕ) : ZMod n), (d : ZMod n)) := by
    rw [hseg1]; ext
    · dsimp only
      have hcast : ((d + l₁ - 1 + 1 : ℕ) : ZMod n) = (((d + l₁ : ℕ) : ZMod n)) :=
        congrArg Nat.cast (by omega)
      push_cast at hcast; rw [← Nat.cast_add] at hcast; exact hcast
    · dsimp only; ring
  obtain ⟨hseg2, hd1_2, hd2_2⟩ :=
    both_seg d l₁ l₂ (((d + l₁ : ℕ) : ZMod n), (d : ZMod n)) (n - 1 - (d + l₁)) (by
      intro j hj; dsimp only
      exact ⟨not_d1_add (a := d + l₁) hn hd1 hd2 (by omega) (by omega) _,
        not_d2_add (b := d) hn hd1 hd2 (by omega) (by omega) _⟩)
  have hstate2 :
      traj d l₁ l₂ (((d + l₁ : ℕ) : ZMod n), (d : ZMod n)) (n - 1 - (d + l₁)) =
        (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) := by
    rw [hseg2]; ext
    · dsimp only
      rw [← Nat.cast_add, show d + l₁ + (n - 1 - (d + l₁)) = n - 1 by omega,
        Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]; ring
    · dsimp only
      rw [← Nat.cast_add, show d + (n - 1 - (d + l₁)) = n - 1 - l₁ by omega]
  obtain ⟨hmid, hd1_m, hd2_m⟩ := tail_lt_mid_n1 hp hl₁_d hnd_l₂ hgt hlt
  have h12 :
      traj d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (1 + (n - 1 - (d + l₁))) =
        (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) := by
    rw [traj_add, hstate1, hstate2]
  have hlen : (1 + (n - 1 - (d + l₁))) + (l₁ + l₂ - n) = l₂ - d := by omega
  rw [← hlen, traj_add, dist1_add, dist1_add, dist2_add, dist2_add,
    h12, hstate1, hmid, hd1_1, hd1_2, hd1_m, hd2_1, hd2_2, hd2_m]
  exact ⟨rfl, by omega, by omega⟩

private lemma mid_to_n1_l2 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) =
        (-1, (l₂ : ZMod n) - 1) ∧
      dist1 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) = n - d - l₁ ∧
      dist2 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d) = l₂ - d := by
  obtain ⟨_, hd1, _, _, _, _, hd_l₂, _, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  have h2d := hp.two_d_le
  rcases Nat.lt_or_eq_of_le (by omega : d + l₁ ≤ n) with hlt | heq
  · exact tail_lt_n1 hp hl₁_d hnd_l₂ hgt hlt
  · obtain ⟨ht, hd1_t, hd2_t⟩ := tail_eq_n1 hp hl₁_d hnd_l₂ hgt heq
    exact ⟨ht, by omega, hd2_t⟩

private lemma step_n1_l2 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ (-1, (l₂ : ZMod n) - 1) 1 = (0, (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (-1, (l₂ : ZMod n) - 1) 1 = 1 ∧
      dist2 d l₁ l₂ (-1, (l₂ : ZMod n) - 1) 1 = 1 := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, hl₂, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  have h2d := hp.two_d_le
  obtain ⟨hseg, hd1_1, hd2_1⟩ :=
    step_both_free (d := d) (l₁ := l₁) (l₂ := l₂)
      (x := ((-1 : ZMod n), (l₂ : ZMod n) - 1)) (by
      simp only [delayed1_iff, atNode1_iff, atNode2_iff]
      rintro (⟨_, ho1⟩ | ⟨ha2, _⟩)
      · rw [occupiesNode1_iff, zmod_val_d_sub_one (d := l₂) (by omega) hl₂] at ho1; omega
      · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
          ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2⟩) (by
      simp only [delayed2_iff, atNode1_iff, atNode2_iff]
      rintro (⟨ha1, _⟩ | ⟨ha2, ho2 | ha2'⟩)
      · have h0 : (l₂ : ZMod n) = 0 := by
          calc (l₂ : ZMod n) = ((l₂ : ZMod n) - 1) + 1 := by ring
            _ = (-1) + 1 := by rw [ha1]
            _ = 0 := by ring
        have hval := congrArg ZMod.val h0
        rw [val_cast_lt hl₂, ZMod.val_zero] at hval; omega
      · rw [occ2_neg1_iff hd1 hd2] at ho2; omega
      · exact not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
          ⟨(atNode1_iff _).mpr rfl, (atNode2_iff _ _).mpr ha2'⟩)
  rw [hseg, hd1_1, hd2_1]
  refine ⟨?_, rfl, rfl⟩
  ext <;> dsimp only <;> ring

private lemma tail_lt_mid {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) (hlt : d + l₁ < n) :
    traj d l₁ l₂ (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) (l₁ + l₂ - n + 1) = (0, (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) (l₁ + l₂ - n + 1) = 1 ∧
      dist2 d l₁ l₂ (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) (l₁ + l₂ - n + 1) = l₁ + l₂ - n + 1 := by
  obtain ⟨h1, hd1_1, hd2_1⟩ := tail_lt_mid_n1 hp hl₁_d hnd_l₂ hgt hlt
  obtain ⟨hs2, hd1_2, hd2_2⟩ := step_n1_l2 hp hl₁_d hnd_l₂ hgt
  rw [traj_add, dist1_add, dist2_add, h1, hs2, hd1_1, hd1_2, hd2_1, hd2_2]
  exact ⟨rfl, by omega, by omega⟩

private lemma mid_to_z_l2 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d + 1) =
        (0, (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d + 1) =
        n - d - l₁ + 1 ∧
      dist2 d l₁ l₂ (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) (l₂ - d + 1) = l₂ - d + 1 := by
  obtain ⟨h1, hd1_1, hd2_1⟩ := mid_to_n1_l2 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hs2, hd1_2, hd2_2⟩ := step_n1_l2 hp hl₁_d hnd_l₂ hgt
  rw [traj_add, dist1_add, dist2_add, h1, hs2, hd1_1, hd1_2, hd2_1, hd2_2]
  exact ⟨rfl, by omega, by omega⟩

private lemma half2_full {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    traj d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (l₁ + l₂ - d) =
        (0, (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (l₁ + l₂ - d) = n - d ∧
      dist2 d l₁ l₂ ((d : ZMod n), (d : ZMod n) + (l₂ : ZMod n)) (l₁ + l₂ - d) = n - d := by
  obtain ⟨_, hd1, _, _, _, _, hd_l₂, _, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  have h2d := hp.two_d_le
  obtain ⟨hp2, hd1_p, hd2_p⟩ := half2_pref hp hl₁_d hnd_l₂ hgt
  obtain ⟨ht, hd1_t, hd2_t⟩ := mid_to_z_l2 hp hl₁_d hnd_l₂ hgt
  have hlen : (l₁ - 1) + (l₂ - d + 1) = l₁ + l₂ - d := by omega
  rw [← hlen, traj_add, dist1_add, dist2_add, hp2, hd1_p, hd2_p, ht, hd1_t, hd2_t]
  exact ⟨rfl, by omega, by omega⟩

/-! ### Reachability of `(0, l₂)` from the remaining Lemma 2 canonical states -/

private lemma reach_l1_0 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    ∃ k, traj d l₁ l₂ ((l₁ : ZMod n), 0) k = (0, (l₂ : ZMod n)) := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, _, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  have h2d := hp.two_d_le
  rcases Nat.lt_or_eq_of_le hl₁_d with hl₁_lt | hl₁_eq
  · have hseg1 := both_advance_segment d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) (d - l₁ - 1) (by
      intro j hj; dsimp only; rw [zero_add]
      exact ⟨not_d1_add (a := l₁) hn hd1 hd2 (by omega) (by omega) _,
        not_d2_cast hn hd1 hd2 (by omega) (by omega) _⟩)
    have hstate1 :
        traj d l₁ l₂ ((l₁ : ZMod n), 0) (d - l₁ - 1) =
          ((d : ZMod n) - 1, (((d - l₁ - 1 : ℕ) : ZMod n))) := by
      rw [hseg1]; ext
      · dsimp only
        rw [← Nat.cast_add, show l₁ + (d - l₁ - 1) = d - 1 by omega, Nat.cast_sub (by omega),
          Nat.cast_one]
      · simp
    refine ⟨(d - l₁ - 1) + (l₁ + l₂ - n + 1) + (l₁ + l₂ - d), ?_⟩
    rw [traj_add, traj_add, hstate1, (seg_d1_dl2 hp hl₁_lt hnd_l₂ hgt).1,
      (half2_full hp hl₁_d hnd_l₂ hgt).1]
  · have hseg := both_advance_segment d l₁ l₂ ((l₁ : ZMod n), (0 : ZMod n)) (d - 1) (by
      intro j hj; dsimp only; rw [zero_add]
      exact ⟨not_d1_add (a := l₁) hn hd1 hd2 (by omega) (by omega) _,
        not_d2_cast hn hd1 hd2 (by omega) (by omega) _⟩)
    have hstate :
        traj d l₁ l₂ ((l₁ : ZMod n), 0) (d - 1) =
          (((d + l₁ - 1 : ℕ) : ZMod n), (d : ZMod n) - 1) := by
      rw [hseg]; ext
      · dsimp only; rw [← Nat.cast_add, show l₁ + (d - 1) = d + l₁ - 1 by omega]
      · dsimp only; rw [zero_add, Nat.cast_sub (by omega), Nat.cast_one]
    refine ⟨(d - 1) + (l₂ - d + 1), ?_⟩
    rw [traj_add, hstate]
    exact (mid_to_z_l2 hp hl₁_d hnd_l₂ hgt).1

private lemma reach_d_l1 {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    ∃ k, traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) k = (0, (l₂ : ZMod n)) := by
  obtain ⟨hn, hd1, hd2, _, _, _, hd_l₂, _, _⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  have h2d := hp.two_d_le
  rcases Nat.lt_or_eq_of_le (by omega : d + l₁ ≤ n) with hlt | heq
  · have hstart : (d : ZMod n) + (l₁ : ZMod n) = (((d + l₁ : ℕ) : ZMod n)) :=
      (Nat.cast_add d l₁).symm
    have hseg := both_advance_segment d l₁ l₂
      (((d + l₁ : ℕ) : ZMod n), (d : ZMod n)) (n - 1 - (d + l₁)) (by
        intro j hj; dsimp only
        exact ⟨not_d1_add (a := d + l₁) hn hd1 hd2 (by omega) (by omega) _,
          not_d2_add (b := d) hn hd1 hd2 (by omega) (by omega) _⟩)
    have hstate :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (n - 1 - (d + l₁)) =
          (-1, (((n - 1 - l₁ : ℕ) : ZMod n))) := by
      rw [hstart, hseg]; ext
      · dsimp only
        rw [← Nat.cast_add, show d + l₁ + (n - 1 - (d + l₁)) = n - 1 by omega,
          Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]; ring
      · dsimp only
        rw [← Nat.cast_add, show d + (n - 1 - (d + l₁)) = n - 1 - l₁ by omega]
    refine ⟨(n - 1 - (d + l₁)) + (l₁ + l₂ - n + 1), ?_⟩
    rw [traj_add, hstate]
    exact (tail_lt_mid hp hl₁_d hnd_l₂ hgt hlt).1
  · have hl₁_eq : l₁ = d := by omega
    have hstart : ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) = (0, (d : ZMod n)) := by
      ext
      · dsimp only; rw [← Nat.cast_add, heq, ZMod.natCast_self]
      · rfl
    have hseg := both_advance_segment d l₁ l₂ ((0 : ZMod n), (d : ZMod n)) (d - 1) (by
      intro j hj; dsimp only; rw [zero_add]
      exact ⟨not_d1_cast hn hd1 hd2 (by omega) (by omega) _,
        not_d2_add (b := d) hn hd1 hd2 (by omega) (by omega) _⟩)
    have hstate :
        traj d l₁ l₂ ((d : ZMod n) + (l₁ : ZMod n), (d : ZMod n)) (d - 1) =
          (((l₁ - 1 : ℕ) : ZMod n), -1) := by
      rw [hstart, hseg]; ext
      · dsimp only; rw [zero_add, hl₁_eq]
      · dsimp only
        rw [← Nat.cast_add, show d + (d - 1) = n - 1 by omega,
          Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]; ring
    refine ⟨(d - 1) + (d + l₂ + 1 - n) + (l₁ + l₂ - d), ?_⟩
    rw [traj_add, traj_add, hstate, (half1_eq hp hl₁_eq hnd_l₂ hgt).1,
      (half2_full hp hl₁_d hnd_l₂ hgt).1]

/-! ### Main theorems: fourth-regime limit cycle, velocity spectrum, and non-vacuity -/

/-- **Fourth-regime limit cycle and velocity** (`arXiv:2104.09544v1`, omitted subcase of
Theorem 2 Case 1): When `l₁ ≤ d`, `n - d < l₂`, and `n < l₁ + l₂`, from every admissible initial
state `x₀`, the system enters the limit cycle passing through `(0, l₂)` and `(d, d + l₂)` of
period `T = 2 * (l₁ + l₂) - n`, on which both clusters advance `n` cells per period and have
asymptotic average velocities `v₁ = v₂ = n / (2 * (l₁ + l₂) - n)`. -/
theorem fourth_regime_double_delay_cycle {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂)
    {x₀ : State n} (hx₀ : IsAdmissible d l₁ l₂ x₀) :
    (∃ t₁, IsLimitCycle d l₁ l₂ x₀ t₁ (2 * (l₁ + l₂) - n) ∧
      traj d l₁ l₂ x₀ t₁ = (0, (l₂ : ZMod n)) ∧
      dist1 d l₁ l₂ (traj d l₁ l₂ x₀ t₁) (2 * (l₁ + l₂) - n) = n ∧
      dist2 d l₁ l₂ (traj d l₁ l₂ x₀ t₁) (2 * (l₁ + l₂) - n) = n) ∧
    Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((n : ℝ) / ((2 * (l₁ + l₂) - n : ℕ) : ℝ))) ∧
    Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((n : ℝ) / ((2 * (l₁ + l₂) - n : ℕ) : ℝ))) := by
  obtain ⟨_, hd1, hd2, _, _, _, hd_l₂, _, hT_pos⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hs1, hd1_1, hd2_1⟩ := half1_full hp hl₁_d hnd_l₂ hgt
  obtain ⟨hs2, hd1_2, hd2_2⟩ := half2_full hp hl₁_d hnd_l₂ hgt
  obtain ⟨k₁, hk₁⟩ := reach_l1_0 hp hl₁_d hnd_l₂ hgt
  obtain ⟨k₃, hk₃⟩ := reach_d_l1 hp hl₁_d hnd_l₂ hgt
  have hT_split : (l₁ + l₂ + d - n) + (l₁ + l₂ - d) = 2 * (l₁ + l₂) - n := by omega
  have hper_base :
      traj d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n) = (0, (l₂ : ZMod n)) := by
    rw [← hT_split, traj_add, hs1, hs2]
  have hd1_base : dist1 d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n) = n := by
    rw [← hT_split, dist1_add, hs1, hd1_1, hd1_2]; omega
  have hd2_base : dist2 d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n) = n := by
    rw [← hT_split, dist2_add, hs1, hd2_1, hd2_2]; omega
  obtain ⟨t₀, T, _, hc⟩ := exists_limitCycle hp.n_pos d l₁ l₂ x₀
  have hnot_free : ¬InFreeMovementFrom d l₁ l₂ x₀ t₀ := by
    intro hfree
    exact lemma1_not_free_movement_of_add_gt hp hgt hx₀
      ((resultsInFreeMovement_iff d l₁ l₂ x₀).mpr ⟨t₀, hfree⟩)
  have hnot_col : ¬InCollapseFrom d l₁ l₂ x₀ t₀ := by
    intro hcol
    obtain ⟨_, hno, _⟩ := theorem3_collapse_criterion hp
    exact hno (by omega) x₀ hx₀ ((resultsInCollapse_iff d l₁ l₂ x₀).mpr ⟨t₀, hcol⟩)
  obtain ⟨t₁, _, hcases⟩ := lemma2_canonical_states_on_limit_cycle hp hc hnot_free hnot_col
  have hex_entry : ∃ t₂, traj d l₁ l₂ x₀ t₂ = (0, (l₂ : ZMod n)) := by
    rcases hcases with h1 | h2 | h3 | h4
    · exact ⟨t₁ + k₁, by rw [traj_add, h1, hk₁]⟩
    · exact ⟨t₁, h2⟩
    · exact ⟨t₁ + k₃, by rw [traj_add, h3, hk₃]⟩
    · exact ⟨t₁ + (l₁ + l₂ - d), by rw [traj_add, h4, hs2]⟩
  obtain ⟨t₂, ht₂⟩ := hex_entry
  have hcyc : IsLimitCycle d l₁ l₂ x₀ t₂ (2 * (l₁ + l₂) - n) := by
    rw [isLimitCycle_iff]
    refine ⟨hT_pos, ?_⟩
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    calc
      traj d l₁ l₂ x₀ (t₂ + k + (2 * (l₁ + l₂) - n)) =
          traj d l₁ l₂ (traj d l₁ l₂ (traj d l₁ l₂ x₀ t₂) (2 * (l₁ + l₂) - n)) k := by
            rw [Nat.add_right_comm, traj_add, traj_add]
      _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ t₂) k := by rw [ht₂, hper_base]
      _ = traj d l₁ l₂ x₀ (t₂ + k) := (traj_add d l₁ l₂ x₀ t₂ k).symm
  have hv1 := tendsto_avgVelocity1_of_isLimitCycle hcyc
  have hv2 := tendsto_avgVelocity2_of_isLimitCycle hcyc
  rw [ht₂, hd1_base] at hv1
  rw [ht₂, hd2_base] at hv2
  refine ⟨⟨t₂, hcyc, ht₂, ?_, ?_⟩, hv1, hv2⟩
  · rw [ht₂, hd1_base]
  · rw [ht₂, hd2_base]

/-- Along the fourth-regime limit cycle starting at `(0, l₂)`, `T = 2 * (l₁ + l₂) - n` is the
minimal positive period of `step d l₁ l₂`. -/
theorem fourth_regime_minimal_period {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hl₁_d : l₁ ≤ d) (hnd_l₂ : n - d < l₂) (hgt : n < l₁ + l₂) :
    (∀ k, 0 < k → k < 2 * (l₁ + l₂) - n →
      traj d l₁ l₂ (0, (l₂ : ZMod n)) k ≠ (0, (l₂ : ZMod n))) ∧
      Function.minimalPeriod (step d l₁ l₂) (0, (l₂ : ZMod n)) = 2 * (l₁ + l₂) - n := by
  obtain ⟨hn, hd1, hd2, _, _, _, _, _, hT_pos⟩ := unpack4 hp hl₁_d hnd_l₂ hgt
  obtain ⟨hs1, hd1_1, _⟩ := half1_full hp hl₁_d hnd_l₂ hgt
  obtain ⟨hs2, hd1_2, _⟩ := half2_full hp hl₁_d hnd_l₂ hgt
  obtain ⟨hp2, _⟩ := half2_pref hp hl₁_d hnd_l₂ hgt
  obtain ⟨hmid, _⟩ := mid_to_n1_l2 hp hl₁_d hnd_l₂ hgt
  obtain ⟨_, hd1_last, _⟩ := step_n1_l2 hp hl₁_d hnd_l₂ hgt
  have hpre :
      traj d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n - 1) = (-1, (l₂ : ZMod n) - 1) := by
    have hlen : (l₁ + l₂ + d - n) + (l₁ - 1) + (l₂ - d) = 2 * (l₁ + l₂) - n - 1 := by omega
    rw [← hlen, traj_add, traj_add, hs1, hp2, hmid]
  have hper_base :
      traj d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n) = (0, (l₂ : ZMod n)) := by
    have hT_split : (l₁ + l₂ + d - n) + (l₁ + l₂ - d) = 2 * (l₁ + l₂) - n := by omega
    rw [← hT_split, traj_add, hs1, hs2]
  have hd1_one : dist1 d l₁ l₂ (0, (l₂ : ZMod n)) 1 = 1 := by
    have hnd0 : ¬delayed1 d l₂ ((0 : ZMod n), (l₂ : ZMod n)) := by
      have h := not_d1_cast (l₂ := l₂) (k := 0) hn hd1 hd2 (by omega) (by omega) (l₂ : ZMod n)
      rwa [Nat.cast_zero] at h
    rw [dist1_succ, dist1_zero, zero_add, traj_zero, ite_eq_right (fun h ↦ False.elim (hnd0 h))]
  have hd1_full : dist1 d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n) = n := by
    have hT_split : (l₁ + l₂ + d - n) + (l₁ + l₂ - d) = 2 * (l₁ + l₂) - n := by omega
    rw [← hT_split, dist1_add, hs1, hd1_1, hd1_2]; omega
  have hd1_pre : dist1 d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n - 1) = n - 1 := by
    have hstep :
        dist1 d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n) =
          dist1 d l₁ l₂ (0, (l₂ : ZMod n)) (2 * (l₁ + l₂) - n - 1) + 1 := by
      conv_lhs => rw [show 2 * (l₁ + l₂) - n = (2 * (l₁ + l₂) - n - 1) + 1 by omega]
      rw [dist1_add, hpre, hd1_last]
    omega
  have hno_ret :
      ∀ k, 0 < k → k < 2 * (l₁ + l₂) - n →
        traj d l₁ l₂ (0, (l₂ : ZMod n)) k ≠ (0, (l₂ : ZMod n)) := by
    intro k hk0 hk_lt heq
    have h1_le : 1 ≤ dist1 d l₁ l₂ (0, (l₂ : ZMod n)) k := by
      rw [← hd1_one]; exact dist1_mono hk0
    have hle_pre : dist1 d l₁ l₂ (0, (l₂ : ZMod n)) k ≤ n - 1 := by
      rw [← hd1_pre]; exact dist1_mono (by omega)
    have hfst := congrArg Prod.fst heq
    rw [traj_fst_eq_add_dist1, zero_add] at hfst
    have hval := congrArg ZMod.val hfst
    rw [val_cast_lt (by omega), ZMod.val_zero] at hval
    omega
  refine ⟨hno_ret, ?_⟩
  have hc : IsLimitCycle d l₁ l₂ (0, (l₂ : ZMod n)) 0 (2 * (l₁ + l₂) - n) := by
    rw [isLimitCycle_iff]
    refine ⟨hT_pos, fun t _ ↦ ?_⟩
    rw [Nat.add_comm, traj_add, hper_base]
  have hmin := minimalPeriod_eq_of_isLimitCycle hc (by
    intro k hk0 hk_lt
    rw [traj_zero]
    exact hno_ret k hk0 hk_lt)
  rw [traj_zero] at hmin
  exact hmin

/-- **Section 8 Conclusion (complete four-regime velocity spectrum)** (`archiv-2-CM.tex:235-240`):
For every valid parameter tuple `(n, d, l₁, l₂)`, the asymptotic average velocities of the two
clusters are equal (`v₁ = v₂`), independent of the admissible initial state `x₀`, and belong to
the four-regime spectrum `{1, n / (l₁ + l₂), 0, n / (2 * (l₁ + l₂) - n)}`. -/
theorem conclusion_velocity_spectrum {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) :
    ∃ v : ℝ,
      (v = 1 ∨ v = (n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ) ∨ v = 0 ∨
        v = (n : ℝ) / ((2 * (l₁ + l₂) - n : ℕ) : ℝ)) ∧
      ∀ x₀ : State n, IsAdmissible d l₁ l₂ x₀ →
        Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v) ∧
        Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v) := by
  by_cases hfree : l₁ + l₂ ≤ n
  · refine ⟨1, Or.inl rfl, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨_, _, hv1, hv2⟩ := theorem1_free_movement hp hfree hx₀
    exact ⟨hv1, hv2⟩
  · have hgt : n < l₁ + l₂ := by omega
    by_cases hle_nd : l₂ ≤ n - d
    · refine ⟨(n : ℝ) / ((l₁ + l₂ : ℕ) : ℝ), Or.inr (Or.inl rfl), fun x₀ hx₀ ↦ ?_⟩
      obtain ⟨_, hv1, hv2⟩ := theorem2_intermediate_cycle hp hgt hle_nd hx₀
      exact ⟨hv1, hv2⟩
    · have hnd_l₂ : n - d < l₂ := by omega
      by_cases hd_lt : d < l₁
      · refine ⟨0, Or.inr (Or.inr (Or.inl rfl)), fun x₀ hx₀ ↦ ?_⟩
        obtain ⟨_, _, hvel⟩ := theorem3_collapse_criterion hp
        exact hvel ⟨hd_lt, hnd_l₂⟩ x₀ hx₀
      · have hl₁_d : l₁ ≤ d := by omega
        refine ⟨(n : ℝ) / ((2 * (l₁ + l₂) - n : ℕ) : ℝ), Or.inr (Or.inr (Or.inr rfl)),
          fun x₀ hx₀ ↦ ?_⟩
        obtain ⟨_, hv1, hv2⟩ := fourth_regime_double_delay_cycle hp hl₁_d hnd_l₂ hgt hx₀
        exact ⟨hv1, hv2⟩

/-- Unconditional joint-hypothesis non-vacuity witness for the fourth parameter regime:
`(n, d, l₁, l₂) = (4, 2, 2, 3)` satisfies `ValidParams`, `l₁ ≤ d`, `n - d < l₂`, and
`n < l₁ + l₂`, with admissible initial state `(0, 3) : State 4`. -/
theorem nonvacuity_fourth_regime :
    ∃ n d l₁ l₂ : ℕ, ∃ x₀ : State n,
      ValidParams n d l₁ l₂ ∧ l₁ ≤ d ∧ n - d < l₂ ∧ n < l₁ + l₂ ∧
        IsAdmissible d l₁ l₂ x₀ := by
  refine ⟨4, 2, 2, 3, ((0, 3) : State 4), ⟨by omega, by omega, by omega, by omega, by omega⟩,
    by omega, by omega, by omega, ?_⟩
  decide

end

end Papers.arxiv_2104_09544
