module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.BilliardBallCore

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Section 5.1 (Trace Checker): 1-Ball & Concurrent 2-Ball BBM Trace Verification

This module provides fast `O(1)` strip-separation predicates, a sound 1-ball BBM trace checker
(`runTrace1_sound`), a concurrent 2-ball superposition checker (`checkTwoTracesSep_sound`), and
diagonal `(u, v)` bounding-box confinement lemmas for composite Margolus BBM tiles.
-/

public section

namespace Papers.arxiv_2112_11607

/-! ### Fast `O(1)` Strip Separation & Unified 1-Ball / 2-Ball Trace Checkers -/

/-- `O(1)` check that free-flying signal `s` over steps `0 ≤ j < dt` stays at `L∞ ≥ 2` from `b`. -/
@[expose] def freeSepBox (s : Sig) (dt : ℕ) (b : ℤ × ℤ × ℤ × ℤ) : Bool :=
  if dt == 0 then true else
  let m : ℤ := (dt - 1 : ℕ)
  let x0 := b.1; let x1 := b.2.1; let y0 := b.2.2.1; let y1 := b.2.2.2
  match s.dir with
  | .SE =>
    (x1 + 2 ≤ s.x) || (s.x + m + 4 ≤ x0) || (y1 + 2 ≤ s.y) || (s.y + m + 4 ≤ y0) ||
    (y0 - x1 ≥ (s.y - s.x) + 4) || (y1 - x0 ≤ (s.y - s.x) - 4)
  | .NW =>
    (x1 + 2 ≤ s.x - m - 2) || (s.x + 2 ≤ x0) || (y1 + 2 ≤ s.y - m - 2) || (s.y + 2 ≤ y0) ||
    (y0 - x1 ≥ (s.y - s.x) + 4) || (y1 - x0 ≤ (s.y - s.x) - 4)
  | .NE =>
    (x1 + 2 ≤ s.x) || (s.x + m + 4 ≤ x0) || (y1 + 2 ≤ s.y - m - 2) || (s.y + 2 ≤ y0) ||
    (x0 + y0 ≥ (s.x + s.y) + 4) || (x1 + y1 ≤ (s.x + s.y) - 4)
  | .SW =>
    (x1 + 2 ≤ s.x - m - 2) || (s.x + 2 ≤ x0) || (y1 + 2 ≤ s.y) || (s.y + m + 4 ≤ y0) ||
    (x0 + y0 ≥ (s.x + s.y) + 4) || (x1 + y1 ≤ (s.x + s.y) - 4)

theorem freeSepBox_sound (s : Sig) (dt : ℕ) (b : ℤ × ℤ × ℤ × ℤ) (h : freeSepBox s dt b = true)
    (j : ℕ) (hj : j < dt) (p q : ℤ × ℤ) (hp : (s.fly j).toConfig p = true) (hq : inBox b q) :
    2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
  have hdt : (dt == 0) = false := beq_false_of_ne (by omega)
  simp only [freeSepBox, hdt, Bool.false_eq_true, ↓reduceIte] at h
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  cases s with
  | mk d sx sy =>
    cases d <;>
      (simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq, ge_iff_le] at hp h;
       rcases hp with rfl | rfl <;>
         (simp only [abs_eq_max_neg];
          rcases h with (((((h | h) | h) | h) | h) | h) <;> omega))

/-- Check that a linear function `a + v * j` stays `≥ thr` or `≤ -thr` for all `0 ≤ j ≤ m`. -/
@[expose] def linSep (a v thr m : ℤ) : Bool :=
  (decide (thr ≤ a) && decide (thr ≤ a + v * m)) ||
  (decide (a ≤ -thr) && decide (a + v * m ≤ -thr))

private theorem linSep_sound {a v thr m j : ℤ} (h : linSep a v thr m = true)
    (hj0 : 0 ≤ j) (hjm : j ≤ m) :
    thr ≤ |a + v * j| := by
  simp only [linSep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmul : v * j ≤ max 0 (v * m) ∧ min 0 (v * m) ≤ v * j := by
    by_cases hv : 0 ≤ v
    · constructor
      · exact le_trans (Int.mul_le_mul_of_nonneg_left hjm hv) (le_max_right _ _)
      · exact le_trans (min_le_left _ _) (Int.mul_nonneg hv hj0)
    · have hv' : 0 ≤ -v := by omega
      have h1 : (-v) * j ≤ (-v) * m := Int.mul_le_mul_of_nonneg_left hjm hv'
      have h2 : 0 ≤ (-v) * j := Int.mul_nonneg hv' hj0
      constructor
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (min_le_right _ _) (by linarith)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : thr ≤ a + v * j := by
      rcases le_total 0 (v * m) with hm | hm
      · rw [min_eq_left hm] at hmul; linarith
      · rw [min_eq_right hm] at hmul; linarith
    exact le_trans this (le_abs_self _)
  · have : a + v * j ≤ -thr := by
      rcases le_total 0 (v * m) with hm | hm
      · rw [max_eq_right hm] at hmul; linarith
      · rw [max_eq_left hm] at hmul; linarith
    exact le_trans (by linarith) (neg_le_abs _)

/-- `O(1)` check that two free-flying signals `s₁, s₂` stay `L∞ ≥ 2` apart for all `0 ≤ j < dt`. -/
@[expose] def freeSepFree (s₁ s₂ : Sig) (dt : ℕ) : Bool :=
  if dt == 0 then true else
  let m : ℤ := (dt - 1 : ℕ)
  let v₁ := s₁.dir.vel; let v₂ := s₂.dir.vel
  let pairOk (o1x o1y o2x o2y : ℤ) : Bool :=
    let ax := (s₁.x + o1x) - (s₂.x + o2x); let vx := v₁.1 - v₂.1
    let ay := (s₁.y + o1y) - (s₂.y + o2y); let vy := v₁.2 - v₂.2
    linSep ax vx 2 m || linSep ay vy 2 m ||
    linSep (ax + ay) (vx + vy) 4 m || linSep (ay - ax) (vy - vx) 4 m
  pairOk 0 0 0 0 && pairOk 0 0 (2 * v₂.1) (2 * v₂.2) &&
  pairOk (2 * v₁.1) (2 * v₁.2) 0 0 && pairOk (2 * v₁.1) (2 * v₁.2) (2 * v₂.1) (2 * v₂.2)

theorem freeSepFree_sound (s₁ s₂ : Sig) (dt : ℕ) (h : freeSepFree s₁ s₂ dt = true)
    (j : ℕ) (hj : j < dt) (p q : ℤ × ℤ)
    (hp : (s₁.fly j).toConfig p = true) (hq : (s₂.fly j).toConfig q = true) :
    2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
  have hdt : (dt == 0) = false := beq_false_of_ne (by omega)
  simp only [freeSepFree, hdt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
  have checkPair : ∀ {o1x o1y o2x o2y : ℤ},
      (let ax := (s₁.x + o1x) - (s₂.x + o2x); let vx := s₁.dir.vel.1 - s₂.dir.vel.1
       let ay := (s₁.y + o1y) - (s₂.y + o2y); let vy := s₁.dir.vel.2 - s₂.dir.vel.2
       linSep ax vx 2 ((dt - 1 : ℕ) : ℤ) || linSep ay vy 2 ((dt - 1 : ℕ) : ℤ) ||
       linSep (ax + ay) (vx + vy) 4 ((dt - 1 : ℕ) : ℤ) ||
       linSep (ay - ax) (vy - vx) 4 ((dt - 1 : ℕ) : ℤ)) = true →
      p = (s₁.x + s₁.dir.vel.1 * j + o1x, s₁.y + s₁.dir.vel.2 * j + o1y) →
      q = (s₂.x + s₂.dir.vel.1 * j + o2x, s₂.y + s₂.dir.vel.2 * j + o2y) →
      2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
    intro o1x o1y o2x o2y hok hp' hq'
    dsimp only at hok
    simp only [Bool.or_eq_true] at hok
    have hj0 : (0 : ℤ) ≤ j := by omega
    have hjm : (j : ℤ) ≤ ((dt - 1 : ℕ) : ℤ) := by omega
    rw [hp', hq']; dsimp only
    have hdx : (s₁.x + s₁.dir.vel.1 * j + o1x) - (s₂.x + s₂.dir.vel.1 * j + o2x) =
        ((s₁.x + o1x) - (s₂.x + o2x)) + (s₁.dir.vel.1 - s₂.dir.vel.1) * j := by ring
    have hdy : (s₁.y + s₁.dir.vel.2 * j + o1y) - (s₂.y + s₂.dir.vel.2 * j + o2y) =
        ((s₁.y + o1y) - (s₂.y + o2y)) + (s₁.dir.vel.2 - s₂.dir.vel.2) * j := by ring
    rw [hdx, hdy]
    rcases hok with ((hok | hok) | hok) | hok
    · exact le_trans (linSep_sound hok hj0 hjm) (le_max_left _ _)
    · exact le_trans (linSep_sound hok hj0 hjm) (le_max_right _ _)
    · have h4 := linSep_sound hok hj0 hjm
      have hsum : ((s₁.x + o1x) - (s₂.x + o2x) + ((s₁.y + o1y) - (s₂.y + o2y))) +
          (s₁.dir.vel.1 - s₂.dir.vel.1 + (s₁.dir.vel.2 - s₂.dir.vel.2)) * j =
          (((s₁.x + o1x) - (s₂.x + o2x)) + (s₁.dir.vel.1 - s₂.dir.vel.1) * j) +
          (((s₁.y + o1y) - (s₂.y + o2y)) + (s₁.dir.vel.2 - s₂.dir.vel.2) * j) := by ring
      rw [hsum] at h4
      simp only [abs_eq_max_neg] at h4 ⊢; omega
    · have h4 := linSep_sound hok hj0 hjm
      have hdif : ((s₁.y + o1y) - (s₂.y + o2y) - ((s₁.x + o1x) - (s₂.x + o2x))) +
          (s₁.dir.vel.2 - s₂.dir.vel.2 - (s₁.dir.vel.1 - s₂.dir.vel.1)) * j =
          (((s₁.y + o1y) - (s₂.y + o2y)) + (s₁.dir.vel.2 - s₂.dir.vel.2) * j) -
          (((s₁.x + o1x) - (s₂.x + o2x)) + (s₁.dir.vel.1 - s₂.dir.vel.1) * j) := by ring
      rw [hdif] at h4
      simp only [abs_eq_max_neg] at h4 ⊢; omega
  simp only [Sig.fly_def, Sig.toConfig_def, Bool.or_eq_true, beq_iff_eq] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact checkPair h00 (by simpa using hp) (by simpa using hq)
  · exact checkPair h01 (by simpa using hp) (by simpa using hq)
  · exact checkPair h10 (by simpa using hp) (by simpa using hq)
  · exact checkPair h11 (by simpa using hp) (by simpa using hq)

/-! ### 1-Ball Trace & Concurrent 2-Ball Separation Theorem -/

/-- A single atomic event in a 1-ball BBM trace. -/
inductive Event1 where
  | free (dt : ℕ)
  | refl (midx : ℕ) (toDir : Dir)
  | pass (midx : ℕ) (k : PassKind)
  deriving DecidableEq, Repr

/-- Duration (even) of an `Event1`. -/
@[expose] def Event1.dur : Event1 → ℕ
  | .free dt => dt
  | .refl _ _ => 6
  | .pass _ _ => 6

/-- Linear `O(N)` check that every mirror at index `i ≠ midx` is `boxSep` from `bb`. -/
@[expose] def allOtherMirrors (midx : ℕ) (bb : ℤ × ℤ × ℤ × ℤ) : ℕ → List Mirror → Bool
  | _, [] => true
  | i, m :: rest =>
    (if i == midx then true else boxSep bb m.bbox) && allOtherMirrors midx bb (i + 1) rest

theorem allOtherMirrors_sound (midx : ℕ) (bb : ℤ × ℤ × ℤ × ℤ) (ms : List Mirror) :
    ∀ k, allOtherMirrors midx bb k ms = true →
      ∀ (j : ℕ) (hj : j < ms.length), k + j ≠ midx → boxSep bb (ms[j]'hj).bbox = true := by
  induction ms with
  | nil => intro k _ j hj; simp at hj
  | cons m rest ih =>
    intro k h j hj hne
    simp only [allOtherMirrors, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hk : (k == midx) = false := beq_false_of_ne (by omega)
      simpa [hk] using h.1
    | succ j' =>
      exact ih (k + 1) h.2 j' (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- Exposed structural equality on `Mirror` for fast reduction under the `module` system. -/
@[expose] def mirrorEq (a b : Mirror) : Bool :=
  a.x == b.x && a.y == b.y && a.w == b.w && a.h == b.h

theorem mirrorEq_eq_true {a b : Mirror} : mirrorEq a b = true ↔ a = b := by
  cases a; cases b
  simp [mirrorEq, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Check a single `Event1` against a mirror list `ms` starting from signal `s`, returning the
resulting signal on success. -/
@[expose] def stepEvent1 (ms : List Mirror) (s : Sig) : Event1 → Option Sig
  | .free dt =>
    if dt % 2 == 0 && ms.all (fun m => freeSepBox s dt m.bbox) then
      some (s.fly dt)
    else none
  | .refl midx toDir =>
    match ms[midx]?, reflSpec s toDir with
    | some m0, some (m, s', bb) =>
      if mirrorEq m m0 && allOtherMirrors midx bb 0 ms then some s' else none
    | _, _ => none
  | .pass midx k =>
    match ms[midx]?, passSpec k s with
    | some m0, some (m, s', bb) =>
      if mirrorEq m m0 && allOtherMirrors midx bb 0 ms then some s' else none
    | _, _ => none

/-- A verified timed trace entry recording `(tStart, dur, sigStart, event)` for 2-ball checking. -/
structure TimedEv where
  /-- Starting time step of this trace event. -/
  tStart : ℕ
  /-- Signal state at the start of the event. -/
  sig : Sig
  /-- Single-signal event occurring from `sig`. -/
  ev : Event1
  deriving DecidableEq, Repr

/-- Inner trace execution helper (exposed for kernel `decide` in downstream modules). -/
@[expose] def runTrace1Go (ms : List Mirror) (t : ℕ) (s : Sig) (acc : List TimedEv) :
    List Event1 → Option (Sig × ℕ × List TimedEv)
  | [] => some (s, t, acc.reverse)
  | e :: rest =>
    match stepEvent1 ms s e with
    | some s' => runTrace1Go ms (t + e.dur) s' (⟨t, s, e⟩ :: acc) rest
    | none => none

/-- Inner trace execution loop without re-checking `checkMirrors ms`. -/
@[expose] def runTrace1Raw (ms : List Mirror) (s₀ : Sig) (evs : List Event1) :
    Option (Sig × ℕ × List TimedEv) :=
  runTrace1Go ms 0 s₀ [] evs

/-- Run and check a 1-ball event trace from `s₀`, producing `(sFinal, totalTime, timedEvents)`. -/
@[expose] def runTrace1 (ms : List Mirror) (s₀ : Sig) (evs : List Event1) :
    Option (Sig × ℕ × List TimedEv) :=
  if checkMirrors ms && s₀.valid then runTrace1Raw ms s₀ evs else none

theorem runTrace1_of_raw (ms : List Mirror) (s₀ : Sig) (evs : List Event1)
    (res : Sig × ℕ × List TimedEv)
    (hcm : checkMirrors ms = true) (hval : s₀.valid = true)
    (hraw : runTrace1Raw ms s₀ evs = some res) :
    runTrace1 ms s₀ evs = some res := by
  simp [runTrace1, hcm, hval, hraw]

/-- Active spatial region of a `TimedEv` (either a free-flying signal or an interaction box). -/
@[expose] def TimedEv.region (te : TimedEv) : Option (ℤ × ℤ × ℤ × ℤ) :=
  match te.ev with
  | .free _ => none
  | .refl _ toDir => (reflSpec te.sig toDir).map (·.2.2)
  | .pass _ k => (passSpec k te.sig).map (·.2.2)

/-- Mirror index used by a `TimedEv`, if any. -/
@[expose] def TimedEv.usedMirror (te : TimedEv) : Option ℕ :=
  match te.ev with
  | .free _ => none
  | .refl i _ => some i
  | .pass i _ => some i

/-- Subset of mirrors of `ms` selected by predicate `keep : ℕ → Bool`. -/
@[expose] def subMirrorsConfig (ms : List Mirror) (keep : ℕ → Bool) : BBMConfig :=
  fun p => (List.range ms.length).any fun i =>
    keep i && match ms[i]? with | some m => m.toConfig p | none => false

/-- Subset of mirrors used by a list of `TimedEv`s. -/
@[expose] def usedMirrorsPred (tes : List TimedEv) (i : ℕ) : Bool :=
  tes.any (fun te => te.usedMirror == some i)

/-- Active cell predicate for a `TimedEv` at local offset `j < te.ev.dur`. -/
@[expose] def TimedEv.activeAt (te : TimedEv) (j : ℕ) (p : ℤ × ℤ) : Prop :=
  match te.ev with
  | .free _ => (te.sig.fly j).toConfig p = true
  | .refl _ toDir => ∃ bb, (reflSpec te.sig toDir).map (·.2.2) = some bb ∧ inBox bb p
  | .pass _ k => ∃ bb, (passSpec k te.sig).map (·.2.2) = some bb ∧ inBox bb p

private theorem subMirrorsConfig_all_true (ms : List Mirror) :
    subMirrorsConfig ms (fun _ => true) = mirrorsConfig ms := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [subMirrorsConfig, Bool.true_and, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, hget⟩
    simp only [List.getElem?_eq_getElem hi] at hget
    have hmem : ms[i] ∈ ms := List.getElem_mem hi
    have hof : ∀ (ls : List Mirror) (m : Mirror), m ∈ ls → m.toConfig p = true →
        mirrorsConfig ls p = true := by
      intro ls m hm hmp
      induction ls with
      | nil => cases hm
      | cons m0 ls ih =>
        simp only [mirrorsConfig_cons, bbmUnion_def, Bool.or_eq_true]
        rcases List.mem_cons.mp hm with rfl | htl
        · exact Or.inl hmp
        · exact Or.inr (ih htl)
    exact hof ms ms[i] hmem hget
  · intro hp
    rcases mirrorsConfig_mem_exists ms p hp with ⟨m, hm, hmp⟩
    rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi, hmp]⟩

private theorem subMirrorsConfig_mem_exists (ms : List Mirror) (keep : ℕ → Bool) (p : ℤ × ℤ)
    (hp : subMirrorsConfig ms keep p = true) :
    ∃ (i : ℕ) (hi : i < ms.length), keep i = true ∧ (ms[i]'hi).toConfig p = true := by
  simp only [subMirrorsConfig, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hp
  rcases hp with ⟨i, hi, hk, hget⟩
  simp only [List.getElem?_eq_getElem hi] at hget
  exact ⟨i, hi, hk, hget⟩

private theorem subMirrorsConfig_split (ms : List Mirror) (keep : ℕ → Bool) (idx : ℕ) (m : Mirror)
    (hget : ms[idx]? = some m) (hkeep : keep idx = true) :
    subMirrorsConfig ms keep =
      bbmUnion m.toConfig (subMirrorsConfig ms (fun i => keep i && (i != idx))) := by
  have hidx_lt : idx < ms.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  have hm_eq : ms[idx] = m := by rw [List.getElem?_eq_getElem hidx_lt] at hget; injection hget
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [subMirrorsConfig, bbmUnion_def, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨i, hi, hk, hmp⟩
    by_cases heq : i = idx
    · subst heq; rw [List.getElem?_eq_getElem hi, hm_eq] at hmp; exact Or.inl hmp
    · exact Or.inr ⟨i, hi, ⟨hk, heq⟩, hmp⟩
  · rintro (hmp | ⟨i, hi, ⟨hk, _⟩, hmp⟩)
    · exact ⟨idx, hidx_lt, hkeep, by rw [hget]; exact hmp⟩
    · exact ⟨i, hi, hk, hmp⟩

private def filterMirrors (keep : ℕ → Bool) : ℕ → List Mirror → List Mirror
  | _, [] => []
  | k, m :: rest => if keep k then m :: filterMirrors keep (k + 1) rest
                    else filterMirrors keep (k + 1) rest

/-- Any sub-collection of valid pairwise-separated mirrors is fixed by `bbmStep ph`. -/
theorem bbmStep_subMirrors_fixed (ph : Bool) (ms : List Mirror) (hv : checkMirrors ms = true)
    (keep : ℕ → Bool) :
    bbmStep ph (subMirrorsConfig ms keep) = subMirrorsConfig ms keep := by
  have hsub_eq : ∀ (k : ℕ) (ls : List Mirror),
      (fun p => (List.range ls.length).any fun i =>
        keep (k + i) && match ls[i]? with | some m => m.toConfig p | none => false) =
      mirrorsConfig (filterMirrors keep k ls) := by
    intro k ls
    induction ls generalizing k with
    | nil => funext p; simp [filterMirrors, mirrorsConfig_nil]
    | cons m0 ls ih =>
      funext p
      have hbody : ((List.range (ls.length + 1)).any fun i =>
          keep (k + i) && match (m0 :: ls)[i]? with | some m => m.toConfig p | none => false) =
          ((keep k && m0.toConfig p) ||
           ((List.range ls.length).any fun i =>
             keep (k + 1 + i) && match ls[i]? with | some m => m.toConfig p | none => false)) := by
        rw [List.range_succ_eq_map, List.any_cons, List.any_map]
        simp only [Nat.add_zero, List.getElem?_cons_zero, Function.comp_def,
          List.getElem?_cons_succ]
        congr 1
        · congr 1; funext i; rw [show k + (i + 1) = k + 1 + i by omega]
      dsimp only [List.length_cons]
      rw [hbody, congrFun (ih (k + 1)) p]
      dsimp only [filterMirrors]
      cases keep k <;> simp [mirrorsConfig_cons, bbmUnion_def]
  have hmem_filt : ∀ (k' : ℕ) (ls' : List Mirror) (m : Mirror),
      m ∈ filterMirrors keep k' ls' → m ∈ ls' := by
    intro k' ls' m hm
    induction ls' generalizing k' with
    | nil => simp [filterMirrors] at hm
    | cons a rest ihr =>
      dsimp only [filterMirrors] at hm
      split_ifs at hm
      · rcases List.mem_cons.mp hm with rfl | ht
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ihr _ ht)
      · exact List.mem_cons_of_mem _ (ihr _ hm)
  have hfilt_valid : ∀ (k : ℕ) (ls : List Mirror),
      checkMirrors ls = true → checkMirrors (filterMirrors keep k ls) = true := by
    intro k ls hls
    induction ls generalizing k with
    | nil => rfl
    | cons m0 ls ih =>
      simp only [checkMirrors_cons, Bool.and_eq_true, List.all_eq_true] at hls
      rcases hls with ⟨⟨hm0, hall⟩, hrest⟩
      dsimp only [filterMirrors]
      split_ifs
      · simp only [checkMirrors_cons, Bool.and_eq_true, List.all_eq_true]
        exact ⟨⟨hm0, fun m' hm' => hall m' (hmem_filt _ _ _ hm')⟩, ih (k + 1) hrest⟩
      · exact ih (k + 1) hrest
  have h0 : subMirrorsConfig ms keep = mirrorsConfig (filterMirrors keep 0 ms) := by
    have h0_eq := hsub_eq 0 ms
    simp only [Nat.zero_add] at h0_eq
    unfold subMirrorsConfig
    exact h0_eq
  rw [h0]
  exact bbmStep_mirrors_fixed ph (filterMirrors keep 0 ms) (hfilt_valid 0 ms hv)

theorem bbmRunFrom_subMirrors_fixed (t : ℕ) (ph : Bool) (ms : List Mirror)
    (hv : checkMirrors ms = true) (keep : ℕ → Bool) :
    bbmRunFrom t ph (subMirrorsConfig ms keep) = subMirrorsConfig ms keep := by
  induction t generalizing ph with
  | zero => rfl
  | succ t ih => rw [bbmRunFrom_succ, bbmStep_subMirrors_fixed ph ms hv keep, ih (!ph)]

private theorem checkMirrors_pair_sep (ms : List Mirror) (hv : checkMirrors ms = true)
    {a b : ℕ} (ha : a < ms.length) (hb : b < ms.length) (hab : a ≠ b) :
    boxSep (ms[a]'ha).bbox (ms[b]'hb).bbox = true := by
  induction ms generalizing a b with
  | nil => simp at ha
  | cons m0 ms ih =>
    simp only [checkMirrors_cons, Bool.and_eq_true, List.all_eq_true] at hv
    cases a with
    | zero =>
      cases b with
      | zero => exact False.elim (hab rfl)
      | succ b =>
        have hb' : b < ms.length := Nat.lt_of_succ_lt_succ hb
        simpa using hv.1.2 (ms[b]'hb') (List.getElem_mem hb')
    | succ a =>
      cases b with
      | zero =>
        have ha' : a < ms.length := Nat.lt_of_succ_lt_succ ha
        have hba := hv.1.2 (ms[a]'ha') (List.getElem_mem ha')
        simp only [List.getElem_cons_succ, List.getElem_cons_zero,
          boxSep_def, Bool.or_eq_true, decide_eq_true_eq] at hba ⊢
        omega
      | succ b =>
        exact ih hv.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (by omega)

theorem subMirrorsConfig_blockSep (ms : List Mirror) (hv : checkMirrors ms = true)
    (k₁ k₂ : ℕ → Bool) (hdisj : ∀ i < ms.length, k₁ i = true → k₂ i = false) :
    BlockSep (subMirrorsConfig ms k₁) (subMirrorsConfig ms k₂) := by
  intro p q hp hq
  rcases subMirrorsConfig_mem_exists ms k₁ p hp with ⟨i, hi, hki, hpm⟩
  rcases subMirrorsConfig_mem_exists ms k₂ q hq with ⟨j, hj, hkj, hqm⟩
  have hne : i ≠ j := by rintro rfl; rw [hdisj i hi hki] at hkj; cases hkj
  exact boxSep_sound (checkMirrors_pair_sep ms hv hi hj hne)
    ((ms[i]'hi).mem_bbox p hpm) ((ms[j]'hj).mem_bbox q hqm)

/-- Soundness of a single `stepEvent1` on ANY mirror subset `keep` containing the used mirror. -/
theorem stepEvent1_sound_sub (ms : List Mirror) (hv : checkMirrors ms = true)
    (keep : ℕ → Bool) (s s' : Sig) (hs : s.valid = true) (e : Event1)
    (he : stepEvent1 ms s e = some s')
    (hkeep : ∀ i, (TimedEv.mk 0 s e).usedMirror = some i → keep i = true) :
    bbmRun e.dur (bbmUnion (subMirrorsConfig ms keep) s.toConfig) =
      bbmUnion (subMirrorsConfig ms keep) s'.toConfig ∧
    s'.valid = true ∧
    e.dur % 2 = 0 ∧
    (∀ j < e.dur, ∀ p,
      bbmRun j (bbmUnion (subMirrorsConfig ms keep) s.toConfig) p = true →
      subMirrorsConfig ms keep p = true ∨ (TimedEv.mk 0 s e).activeAt j p) ∧
    (∀ j < e.dur, ∀ (i : ℕ) (hi : i < ms.length),
      (TimedEv.mk 0 s e).usedMirror ≠ some i →
      ∀ p q, (TimedEv.mk 0 s e).activeAt j p → (ms[i]'hi).toConfig q = true →
      2 ≤ max |p.1 - q.1| |p.2 - q.2|) := by
  have hfix : ∀ (k : ℕ) (kp : ℕ → Bool),
      bbmRun k (subMirrorsConfig ms kp) = subMirrorsConfig ms kp :=
    fun k kp => bbmRunFrom_subMirrors_fixed k false ms hv kp
  cases e with
  | free dt =>
    simp only [stepEvent1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
    split_ifs at he with hcond
    injection he with hs'; subst hs'
    rcases hcond with ⟨hdt, hall⟩
    have hsep : ∀ j < dt, BlockSep (bbmRun j (subMirrorsConfig ms keep)) (bbmRun j s.toConfig) := by
      intro j hj p q hp hq
      rw [hfix j keep] at hp
      rw [bbmRun_sig_free j s hs] at hq
      rcases subMirrorsConfig_mem_exists ms keep p hp with ⟨i, hi, _, hpm⟩
      have h2 := freeSepBox_sound s dt (ms[i]'hi).bbox (hall (ms[i]'hi) (List.getElem_mem hi))
        j hj q p hq ((ms[i]'hi).mem_bbox p hpm)
      rw [abs_sub_comm, abs_sub_comm q.2 p.2] at h2; exact h2
    have hrun : ∀ j ≤ dt, bbmRun j (bbmUnion (subMirrorsConfig ms keep) s.toConfig) =
        bbmUnion (subMirrorsConfig ms keep) (s.fly j).toConfig := by
      intro j hj
      rw [bbmRun_union_of_sep j _ _ (fun k hk => hsep k (lt_of_lt_of_le hk hj)),
        hfix j keep, bbmRun_sig_free j s hs]
    refine ⟨hrun dt (le_refl _), ?_, hdt, fun j hj p hp => ?_, fun j hj i hi _ p q hp hq => ?_⟩
    · cases s with
      | mk d x y =>
        cases d <;> simp [Sig.valid_def, Sig.validAt_def, Sig.fly_def, Dir.vel_def,
          phaseOff_false] at hs ⊢ <;> omega
    · rw [hrun j (le_of_lt hj), bbmUnion_def, Bool.or_eq_true] at hp; exact hp
    · exact freeSepBox_sound s dt (ms[i]'hi).bbox (hall (ms[i]'hi) (List.getElem_mem hi))
        j hj p q hp ((ms[i]'hi).mem_bbox q hq)
  | refl midx toDir =>
    dsimp only [Event1.dur]
    simp only [stepEvent1] at he
    cases hm0 : ms[midx]? with
    | none => simp [hm0] at he
    | some m0 =>
      cases hsp : reflSpec s toDir with
      | none => simp [hm0, hsp] at he
      | some triple =>
        rcases triple with ⟨m, s1, bb⟩
        simp only [hm0, hsp, Bool.and_eq_true, mirrorEq_eq_true] at he
        split_ifs at he with hcond
        injection he with hs'; subst hs'
        rcases hcond with ⟨rfl, hall⟩
        have hkm : keep midx = true := hkeep midx rfl
        let keep' := fun i => keep i && (i != midx)
        have hsplit := subMirrorsConfig_split ms keep midx m hm0 hkm
        have hrearr : bbmUnion (subMirrorsConfig ms keep) s.toConfig =
            bbmUnion (subMirrorsConfig ms keep') (bbmUnion s.toConfig m.toConfig) := by
          rw [hsplit]; funext p
          simp [keep', bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
        have hrearr' : bbmUnion (subMirrorsConfig ms keep) s1.toConfig =
            bbmUnion (subMirrorsConfig ms keep') (bbmUnion s1.toConfig m.toConfig) := by
          rw [hsplit]; funext p
          simp [keep', bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
        rcases reflSpec_sound s toDir m s1 bb hs hsp with ⟨h6, hs1v, hbb⟩
        have hsep : ∀ j < 6, BlockSep (bbmRun j (subMirrorsConfig ms keep'))
            (bbmRun j (bbmUnion s.toConfig m.toConfig)) := by
          intro j hj p q hp hq
          rw [hfix j keep'] at hp
          rcases subMirrorsConfig_mem_exists ms keep' p hp with ⟨i, hi, hki, hpmi⟩
          simp only [keep', Bool.and_eq_true, bne_iff_ne, ne_eq] at hki
          have hbi := allOtherMirrors_sound midx bb ms 0 hall i hi (by omega)
          have h2 := boxSep_sound hbi (hbb j hj q hq) ((ms[i]'hi).mem_bbox p hpmi)
          rw [abs_sub_comm, abs_sub_comm q.2 p.2] at h2; exact h2
        refine ⟨?_, hs1v, by decide, fun j hj p hp => ?_, fun j _ i hi hne p q hp hq => ?_⟩
        · rw [hrearr, hrearr', bbmRun_union_of_sep 6 _ _ hsep, hfix 6 keep', h6]
        · rw [hrearr, bbmRun_union_of_sep j _ _ (fun k hk => hsep k (lt_trans hk hj)),
            hfix j keep', bbmUnion_def, Bool.or_eq_true] at hp
          rcases hp with h1 | h2
          · left; rw [hsplit, bbmUnion_def, Bool.or_eq_true]; exact Or.inr h1
          · right; exact ⟨bb, by simp [hsp], hbb j hj p h2⟩
        · simp only [TimedEv.activeAt, hsp, Option.map_some, Option.some.injEq] at hp
          rcases hp with ⟨_, rfl, hpbb⟩
          have hi_ne : i ≠ midx := fun h => hne (by simp [TimedEv.usedMirror, h])
          have hbi := allOtherMirrors_sound midx bb ms 0 hall i hi (by omega)
          exact boxSep_sound hbi hpbb ((ms[i]'hi).mem_bbox q hq)
  | pass midx pk =>
    dsimp only [Event1.dur]
    simp only [stepEvent1] at he
    cases hm0 : ms[midx]? with
    | none => simp [hm0] at he
    | some m0 =>
      cases hsp : passSpec pk s with
      | none => simp [hm0, hsp] at he
      | some triple =>
        rcases triple with ⟨m, s1, bb⟩
        simp only [hm0, hsp, Bool.and_eq_true, mirrorEq_eq_true] at he
        split_ifs at he with hcond
        injection he with hs'; subst hs'
        rcases hcond with ⟨rfl, hall⟩
        have hkm : keep midx = true := hkeep midx rfl
        let keep' := fun i => keep i && (i != midx)
        have hsplit := subMirrorsConfig_split ms keep midx m hm0 hkm
        have hrearr : bbmUnion (subMirrorsConfig ms keep) s.toConfig =
            bbmUnion (subMirrorsConfig ms keep') (bbmUnion s.toConfig m.toConfig) := by
          rw [hsplit]; funext p
          simp [keep', bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
        have hrearr' : bbmUnion (subMirrorsConfig ms keep) s1.toConfig =
            bbmUnion (subMirrorsConfig ms keep') (bbmUnion s1.toConfig m.toConfig) := by
          rw [hsplit]; funext p
          simp [keep', bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
        rcases passSpec_sound pk s m s1 bb hs hsp with ⟨h6, hs1v, hbb⟩
        have hsep : ∀ j < 6, BlockSep (bbmRun j (subMirrorsConfig ms keep'))
            (bbmRun j (bbmUnion s.toConfig m.toConfig)) := by
          intro j hj p q hp hq
          rw [hfix j keep'] at hp
          rcases subMirrorsConfig_mem_exists ms keep' p hp with ⟨i, hi, hki, hpmi⟩
          simp only [keep', Bool.and_eq_true, bne_iff_ne, ne_eq] at hki
          have hbi := allOtherMirrors_sound midx bb ms 0 hall i hi (by omega)
          have h2 := boxSep_sound hbi (hbb j hj q hq) ((ms[i]'hi).mem_bbox p hpmi)
          rw [abs_sub_comm, abs_sub_comm q.2 p.2] at h2; exact h2
        refine ⟨?_, hs1v, by decide, fun j hj p hp => ?_, fun j _ i hi hne p q hp hq => ?_⟩
        · rw [hrearr, hrearr', bbmRun_union_of_sep 6 _ _ hsep, hfix 6 keep', h6]
        · rw [hrearr, bbmRun_union_of_sep j _ _ (fun k hk => hsep k (lt_trans hk hj)),
            hfix j keep', bbmUnion_def, Bool.or_eq_true] at hp
          rcases hp with h1 | h2
          · left; rw [hsplit, bbmUnion_def, Bool.or_eq_true]; exact Or.inr h1
          · right; exact ⟨bb, by simp [hsp], hbb j hj p h2⟩
        · simp only [TimedEv.activeAt, hsp, Option.map_some, Option.some.injEq] at hp
          rcases hp with ⟨_, rfl, hpbb⟩
          have hi_ne : i ≠ midx := fun h => hne (by simp [TimedEv.usedMirror, h])
          have hbi := allOtherMirrors_sound midx bb ms 0 hall i hi (by omega)
          exact boxSep_sound hbi hpbb ((ms[i]'hi).mem_bbox q hq)

/-- Soundness of `runTrace1` on ANY mirror subset `keep` containing all mirrors used by `tes`. -/
theorem runTrace1_sound_sub (ms : List Mirror) (keep : ℕ → Bool) (s₀ sFinal : Sig) (T : ℕ)
    (evs : List Event1) (tes : List TimedEv)
    (hrun : runTrace1 ms s₀ evs = some (sFinal, T, tes))
    (hkeep : ∀ te ∈ tes, ∀ i, te.usedMirror = some i → keep i = true) :
    checkMirrors ms = true ∧
    T % 2 = 0 ∧
    bbmRun T (bbmUnion (subMirrorsConfig ms keep) s₀.toConfig) =
      bbmUnion (subMirrorsConfig ms keep) sFinal.toConfig ∧
    (∀ j < T, ∀ p,
      bbmRun j (bbmUnion (subMirrorsConfig ms keep) s₀.toConfig) p = true →
      subMirrorsConfig ms keep p = true ∨
      ∃ te ∈ tes, te.tStart ≤ j ∧ j < te.tStart + te.ev.dur ∧
        te.activeAt (j - te.tStart) p) ∧
    (∀ te ∈ tes, ∀ j < te.ev.dur, ∀ (i : ℕ) (hi : i < ms.length),
      te.usedMirror ≠ some i →
      ∀ p q, te.activeAt j p → (ms[i]'hi).toConfig q = true →
      2 ≤ max |p.1 - q.1| |p.2 - q.2|) := by
  unfold runTrace1 runTrace1Raw at hrun
  split_ifs at hrun with hinit
  simp only [Bool.and_eq_true] at hinit
  rcases hinit with ⟨hms, hs0⟩
  have hgo : ∀ (t0 : ℕ) (s : Sig) (acc : List TimedEv) (rem : List Event1),
      t0 % 2 = 0 → s.valid = true →
      (∀ te ∈ acc, ∀ j < te.ev.dur, ∀ (i : ℕ) (hi : i < ms.length),
        te.usedMirror ≠ some i →
        ∀ p q, te.activeAt j p → (ms[i]'hi).toConfig q = true →
        2 ≤ max |p.1 - q.1| |p.2 - q.2|) →
      runTrace1Go ms t0 s acc rem = some (sFinal, T, tes) →
      T % 2 = 0 ∧ t0 ≤ T ∧
      bbmRun (T - t0) (bbmUnion (subMirrorsConfig ms keep) s.toConfig) =
        bbmUnion (subMirrorsConfig ms keep) sFinal.toConfig ∧
      (∀ te ∈ acc, te ∈ tes) ∧
      (∀ j, t0 ≤ j → j < T → ∀ p,
        bbmRun (j - t0) (bbmUnion (subMirrorsConfig ms keep) s.toConfig) p = true →
        subMirrorsConfig ms keep p = true ∨
        ∃ te ∈ tes, te.tStart ≤ j ∧ j < te.tStart + te.ev.dur ∧
          te.activeAt (j - te.tStart) p) ∧
      (∀ te ∈ tes, ∀ j < te.ev.dur, ∀ (i : ℕ) (hi : i < ms.length),
        te.usedMirror ≠ some i →
        ∀ p q, te.activeAt j p → (ms[i]'hi).toConfig q = true →
        2 ≤ max |p.1 - q.1| |p.2 - q.2|) := by
    intro t0 s acc rem ht0 hs hacc_sep hcall
    induction rem generalizing t0 s acc with
    | nil =>
      simp only [runTrace1Go, Option.some.injEq, Prod.mk.injEq] at hcall
      rcases hcall with ⟨rfl, rfl, rfl⟩
      exact ⟨ht0, le_refl _, by simp [bbmRun_def, bbmRunFrom_zero],
        fun te hte => List.mem_reverse.mpr hte,
        fun j hj1 hj2 => by omega,
        fun te hte => hacc_sep te (List.mem_reverse.mp hte)⟩
    | cons e rest ih =>
      simp only [runTrace1Go] at hcall
      cases hst : stepEvent1 ms s e with
      | none => simp [hst] at hcall
      | some s1 =>
        simp only [hst] at hcall
        have hmem_tes : ∀ (t' : ℕ) (s' : Sig) (a' : List TimedEv) (r' : List Event1),
            runTrace1Go ms t' s' a' r' = some (sFinal, T, tes) →
            ∀ te ∈ a', te ∈ tes := by
          intro t' s' a' r' hc
          induction r' generalizing t' s' a' with
          | nil =>
            simp only [runTrace1Go, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨_, _, rfl⟩
            intro te hte; exact List.mem_reverse.mpr hte
          | cons e' r' ihr =>
            simp only [runTrace1Go] at hc
            cases hst' : stepEvent1 ms s' e' with
            | none => simp [hst'] at hc
            | some s2 =>
              simp only [hst'] at hc
              intro te hte
              exact ihr _ _ _ hc te (List.mem_cons_of_mem _ hte)
        have hte0_in : (⟨t0, s, e⟩ : TimedEv) ∈ tes :=
          hmem_tes _ _ _ _ hcall _ (List.mem_cons_self ..)
        rcases stepEvent1_sound_sub ms hms keep s s1 hs e hst
          (fun i hi => hkeep ⟨t0, s, e⟩ hte0_in i hi) with
          ⟨he_run, hs1, hedur, he_act, he_sep⟩
        have ht1 : (t0 + e.dur) % 2 = 0 := by omega
        have hacc_sep' : ∀ te ∈ (⟨t0, s, e⟩ :: acc),
            ∀ j < te.ev.dur, ∀ (i : ℕ) (hi : i < ms.length),
            te.usedMirror ≠ some i →
            ∀ p q, te.activeAt j p → (ms[i]'hi).toConfig q = true →
            2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
          intro te hte
          rcases List.mem_cons.mp hte with rfl | htl
          · exact he_sep
          · exact hacc_sep te htl
        rcases ih (t0 + e.dur) s1 (⟨t0, s, e⟩ :: acc) ht1 hs1 hacc_sep' hcall with
          ⟨hTeven, ht1T, hrest_run, hacc_mem, hrest_j, hall_sep⟩
        have hsub : T - t0 = e.dur + (T - (t0 + e.dur)) := by omega
        refine ⟨hTeven, by omega, ?_, fun te hte => hacc_mem te (List.mem_cons_of_mem _ hte),
          ?_, hall_sep⟩
        · rw [hsub, bbmRun_add_even e.dur _ hedur, he_run, hrest_run]
        · intro j hj1 hj2 p hp
          by_cases hjlt : j < t0 + e.dur
          · rcases he_act (j - t0) (by omega) p hp with hm | ha
            · exact Or.inl hm
            · exact Or.inr ⟨⟨t0, s, e⟩, hte0_in, hj1, hjlt, ha⟩
          · have hjrew : j - t0 = e.dur + (j - (t0 + e.dur)) := by omega
            rw [hjrew, bbmRun_add_even e.dur _ hedur, he_run] at hp
            exact hrest_j j (by omega) hj2 p hp
  rcases hgo 0 s₀ [] evs rfl hs0 (fun _ h => by cases h) hrun with
    ⟨hTeven, _, hfull, _, hact, hall_sep⟩
  simp only [Nat.sub_zero] at hfull
  exact ⟨hms, hTeven, hfull, fun j hj => hact j (Nat.zero_le j) hj, hall_sep⟩

/-- Specialization of `runTrace1_sound_sub` to the full mirror list `mirrorsConfig ms`. -/
theorem runTrace1_sound (ms : List Mirror) (s₀ sFinal : Sig) (T : ℕ)
    (evs : List Event1) (tes : List TimedEv)
    (hrun : runTrace1 ms s₀ evs = some (sFinal, T, tes)) :
    checkMirrors ms = true ∧
    T % 2 = 0 ∧
    bbmRun T (bbmUnion (mirrorsConfig ms) s₀.toConfig) =
      bbmUnion (mirrorsConfig ms) sFinal.toConfig ∧
    (∀ j < T, ∀ p,
      bbmRun j (bbmUnion (mirrorsConfig ms) s₀.toConfig) p = true →
      mirrorsConfig ms p = true ∨
      ∃ te ∈ tes, te.tStart ≤ j ∧ j < te.tStart + te.ev.dur ∧
        te.activeAt (j - te.tStart) p) := by
  have h := runTrace1_sound_sub ms (fun _ => true) s₀ sFinal T evs tes hrun (fun _ _ _ _ => rfl)
  rw [subMirrorsConfig_all_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Check whether two timed 1-ball traces use disjoint mirrors and remain `L∞ ≥ 2` separated
on every overlapping time interval `[lo, hi)`. -/
@[expose] def checkTwoTracesSep (tes₁ tes₂ : List TimedEv) : Bool :=
  tes₁.all fun te₁ =>
    tes₂.all fun te₂ =>
      (match te₁.usedMirror, te₂.usedMirror with
       | some i, some j => i != j
       | _, _ => true) &&
      (let lo := max te₁.tStart te₂.tStart
       let hi := min (te₁.tStart + te₁.ev.dur) (te₂.tStart + te₂.ev.dur)
       if hi ≤ lo then true
       else
         match te₁.region, te₂.region with
         | none, none =>
           freeSepFree (te₁.sig.fly (lo - te₁.tStart)) (te₂.sig.fly (lo - te₂.tStart)) (hi - lo)
         | none, some b₂ =>
           freeSepBox (te₁.sig.fly (lo - te₁.tStart)) (hi - lo) b₂
         | some b₁, none =>
           freeSepBox (te₂.sig.fly (lo - te₂.tStart)) (hi - lo) b₁
         | some b₁, some b₂ =>
           boxSep b₁ b₂)

/-- **Concurrent 2-Ball Superposition Theorem**: if two 1-ball traces over the same mirror list
`ms` and duration `T` pass `checkTwoTracesSep`, then running both signals concurrently evolves
`mirrorsConfig ms ||| s₁ ||| s₂` to `mirrorsConfig ms ||| s₁' ||| s₂'` with exact region
tracking! -/
theorem checkTwoTracesSep_sound (ms : List Mirror) (s₁ s₁' s₂ s₂' : Sig) (T : ℕ)
    (evs₁ evs₂ : List Event1) (tes₁ tes₂ : List TimedEv)
    (h1 : runTrace1 ms s₁ evs₁ = some (s₁', T, tes₁))
    (h2 : runTrace1 ms s₂ evs₂ = some (s₂', T, tes₂))
    (hsep : checkTwoTracesSep tes₁ tes₂ = true) :
    bbmRun T (bbmUnion (mirrorsConfig ms) (bbmUnion s₁.toConfig s₂.toConfig)) =
      bbmUnion (mirrorsConfig ms) (bbmUnion s₁'.toConfig s₂'.toConfig) ∧
    (∀ j < T, ∀ p,
      bbmRun j (bbmUnion (mirrorsConfig ms) (bbmUnion s₁.toConfig s₂.toConfig)) p = true →
      mirrorsConfig ms p = true ∨
      (∃ te ∈ tes₁,
        te.tStart ≤ j ∧ j < te.tStart + te.ev.dur ∧ te.activeAt (j - te.tStart) p) ∨
      (∃ te ∈ tes₂,
        te.tStart ≤ j ∧ j < te.tStart + te.ev.dur ∧ te.activeAt (j - te.tStart) p)) := by
  let k₁ := usedMirrorsPred tes₁
  let k₂ := usedMirrorsPred tes₂
  let kR := fun i => !(k₁ i) && !(k₂ i)
  have h1_sub := runTrace1_sound_sub ms k₁ s₁ s₁' T evs₁ tes₁ h1 (fun te hte i hi =>
    List.any_eq_true.mpr ⟨te, hte, by simp [hi]⟩)
  have h2_sub := runTrace1_sound_sub ms k₂ s₂ s₂' T evs₂ tes₂ h2 (fun te hte i hi =>
    List.any_eq_true.mpr ⟨te, hte, by simp [hi]⟩)
  have hms := h1_sub.1
  simp only [checkTwoTracesSep, List.all_eq_true, Bool.and_eq_true] at hsep
  have hk12_disj : ∀ i < ms.length, k₁ i = true → k₂ i = false := by
    intro i _ hk1
    by_contra hk2
    have hk2' : k₂ i = true := Bool.eq_true_of_not_eq_false hk2
    simp only [k₁, k₂, usedMirrorsPred, List.any_eq_true, beq_iff_eq] at hk1 hk2'
    rcases hk1 with ⟨te₁, hte₁, hi₁⟩
    rcases hk2' with ⟨te₂, hte₂, hi₂⟩
    have hp := (hsep te₁ hte₁ te₂ hte₂).1
    rw [hi₁, hi₂] at hp; simp at hp
  have hsplit_all : mirrorsConfig ms =
      bbmUnion (subMirrorsConfig ms kR)
        (bbmUnion (subMirrorsConfig ms k₁) (subMirrorsConfig ms k₂)) := by
    rw [← subMirrorsConfig_all_true ms]
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [subMirrorsConfig, bbmUnion_def, kR, Bool.true_and, Bool.or_eq_true,
      List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨i, hi, hmp⟩
      cases hki1 : k₁ i <;> cases hki2 : k₂ i
      · exact Or.inl ⟨i, hi, ⟨hki1, hki2⟩, hmp⟩
      · exact Or.inr (Or.inr ⟨i, hi, hki2, hmp⟩)
      · exact Or.inr (Or.inl ⟨i, hi, hki1, hmp⟩)
      · exact Or.inr (Or.inl ⟨i, hi, hki1, hmp⟩)
    · rintro (⟨i, hi, _, hmp⟩ | ⟨i, hi, _, hmp⟩ | ⟨i, hi, _, hmp⟩) <;> exact ⟨i, hi, hmp⟩
  -- Helper: active regions of `te₁ ∈ tes₁` and `te₂ ∈ tes₂` at common time `j` are `L∞ ≥ 2` apart.
  have hact12_sep : ∀ j < T, ∀ te₁ ∈ tes₁, te₁.tStart ≤ j → j < te₁.tStart + te₁.ev.dur →
      ∀ te₂ ∈ tes₂, te₂.tStart ≤ j → j < te₂.tStart + te₂.ev.dur →
      ∀ p q, te₁.activeAt (j - te₁.tStart) p → te₂.activeAt (j - te₂.tStart) q →
      2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
    intro j _ te₁ hte₁ h1a h1b te₂ hte₂ h2a h2b p q hp hq
    have hchk := (hsep te₁ hte₁ te₂ hte₂).2
    set lo := max te₁.tStart te₂.tStart
    set hi := min (te₁.tStart + te₁.ev.dur) (te₂.tStart + te₂.ev.dur)
    have hlt : ¬(hi ≤ lo) := by omega
    simp only [hlt, ↓reduceIte] at hchk
    have hj_lo : j - lo < hi - lo := by omega
    -- Match on `(te₁.ev, te₂.ev)`
    cases hev1 : te₁.ev with
    | free dt1 =>
      simp only [TimedEv.activeAt, hev1] at hp
      have hreg1 : te₁.region = none := by simp [TimedEv.region, hev1]
      rw [hreg1] at hchk
      have hfly1 : ((te₁.sig.fly (lo - te₁.tStart)).fly (j - lo)).toConfig p = true := by
        rw [Sig.fly_add, show lo - te₁.tStart + (j - lo) = j - te₁.tStart by omega]; exact hp
      cases hev2 : te₂.ev with
      | free dt2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        have hreg2 : te₂.region = none := by simp [TimedEv.region, hev2]
        rw [hreg2] at hchk
        have hfly2 : ((te₂.sig.fly (lo - te₂.tStart)).fly (j - lo)).toConfig q = true := by
          rw [Sig.fly_add, show lo - te₂.tStart + (j - lo) = j - te₂.tStart by omega]; exact hq
        exact freeSepFree_sound _ _ (hi - lo) hchk (j - lo) hj_lo p q hfly1 hfly2
      | refl m2 d2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        rcases hq with ⟨b2, hb2, hqb2⟩
        have hreg2 : te₂.region = some b2 := by simp [TimedEv.region, hev2, hb2]
        rw [hreg2] at hchk
        exact freeSepBox_sound _ (hi - lo) b2 hchk (j - lo) hj_lo p q hfly1 hqb2
      | pass m2 pk2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        rcases hq with ⟨b2, hb2, hqb2⟩
        have hreg2 : te₂.region = some b2 := by simp [TimedEv.region, hev2, hb2]
        rw [hreg2] at hchk
        exact freeSepBox_sound _ (hi - lo) b2 hchk (j - lo) hj_lo p q hfly1 hqb2
    | refl m1 d1 =>
      simp only [TimedEv.activeAt, hev1] at hp
      rcases hp with ⟨b1, hb1, hpb1⟩
      have hreg1 : te₁.region = some b1 := by simp [TimedEv.region, hev1, hb1]
      rw [hreg1] at hchk
      cases hev2 : te₂.ev with
      | free dt2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        have hreg2 : te₂.region = none := by simp [TimedEv.region, hev2]
        rw [hreg2] at hchk
        have hfly2 : ((te₂.sig.fly (lo - te₂.tStart)).fly (j - lo)).toConfig q = true := by
          rw [Sig.fly_add, show lo - te₂.tStart + (j - lo) = j - te₂.tStart by omega]; exact hq
        have := freeSepBox_sound _ (hi - lo) b1 hchk (j - lo) hj_lo q p hfly2 hpb1
        rw [abs_sub_comm, abs_sub_comm q.2 p.2] at this; exact this
      | refl m2 d2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        rcases hq with ⟨b2, hb2, hqb2⟩
        have hreg2 : te₂.region = some b2 := by simp [TimedEv.region, hev2, hb2]
        rw [hreg2] at hchk
        exact boxSep_sound hchk hpb1 hqb2
      | pass m2 pk2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        rcases hq with ⟨b2, hb2, hqb2⟩
        have hreg2 : te₂.region = some b2 := by simp [TimedEv.region, hev2, hb2]
        rw [hreg2] at hchk
        exact boxSep_sound hchk hpb1 hqb2
    | pass m1 pk1 =>
      simp only [TimedEv.activeAt, hev1] at hp
      rcases hp with ⟨b1, hb1, hpb1⟩
      have hreg1 : te₁.region = some b1 := by simp [TimedEv.region, hev1, hb1]
      rw [hreg1] at hchk
      cases hev2 : te₂.ev with
      | free dt2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        have hreg2 : te₂.region = none := by simp [TimedEv.region, hev2]
        rw [hreg2] at hchk
        have hfly2 : ((te₂.sig.fly (lo - te₂.tStart)).fly (j - lo)).toConfig q = true := by
          rw [Sig.fly_add, show lo - te₂.tStart + (j - lo) = j - te₂.tStart by omega]; exact hq
        have := freeSepBox_sound _ (hi - lo) b1 hchk (j - lo) hj_lo q p hfly2 hpb1
        rw [abs_sub_comm, abs_sub_comm q.2 p.2] at this; exact this
      | refl m2 d2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        rcases hq with ⟨b2, hb2, hqb2⟩
        have hreg2 : te₂.region = some b2 := by simp [TimedEv.region, hev2, hb2]
        rw [hreg2] at hchk
        exact boxSep_sound hchk hpb1 hqb2
      | pass m2 pk2 =>
        simp only [TimedEv.activeAt, hev2] at hq
        rcases hq with ⟨b2, hb2, hqb2⟩
        have hreg2 : te₂.region = some b2 := by simp [TimedEv.region, hev2, hb2]
        rw [hreg2] at hchk
        exact boxSep_sound hchk hpb1 hqb2
  -- First superpose `(k₁ ||| s₁)` and `(k₂ ||| s₂)`!
  let c₁ := bbmUnion (subMirrorsConfig ms k₁) s₁.toConfig
  let c₂ := bbmUnion (subMirrorsConfig ms k₂) s₂.toConfig
  have hsep12 : ∀ j < T, BlockSep (bbmRun j c₁) (bbmRun j c₂) := by
    intro j hj p q hp hq
    rcases h1_sub.2.2.2.1 j hj p hp with hm1 | ⟨te₁, hte₁, h1a, h1b, ha1⟩
    · rcases h2_sub.2.2.2.1 j hj q hq with hm2 | ⟨te₂, hte₂, h2a, h2b, ha2⟩
      · exact subMirrorsConfig_blockSep ms hms k₁ k₂ hk12_disj p q hm1 hm2
      · rcases subMirrorsConfig_mem_exists ms k₁ p hm1 with ⟨i, hi, hki, hpm⟩
        have hne : te₂.usedMirror ≠ some i := by
          intro heq
          have hk2i : k₂ i = true := List.any_eq_true.mpr ⟨te₂, hte₂, by simp [heq]⟩
          rw [hk12_disj i hi hki] at hk2i; cases hk2i
        have := h2_sub.2.2.2.2 te₂ hte₂ (j - te₂.tStart) (by omega) i hi hne q p ha2 hpm
        rw [abs_sub_comm, abs_sub_comm q.2 p.2] at this; exact this
    · rcases h2_sub.2.2.2.1 j hj q hq with hm2 | ⟨te₂, hte₂, h2a, h2b, ha2⟩
      · rcases subMirrorsConfig_mem_exists ms k₂ q hm2 with ⟨i, hi, hki, hqm⟩
        have hne : te₁.usedMirror ≠ some i := by
          intro heq
          have hk1i : k₁ i = true := List.any_eq_true.mpr ⟨te₁, hte₁, by simp [heq]⟩
          rw [hk12_disj i hi hk1i] at hki; cases hki
        exact h1_sub.2.2.2.2 te₁ hte₁ (j - te₁.tStart) (by omega) i hi hne p q ha1 hqm
      · exact hact12_sep j hj te₁ hte₁ h1a h1b te₂ hte₂ h2a h2b p q ha1 ha2
  have hfixR : ∀ k, bbmRun k (subMirrorsConfig ms kR) = subMirrorsConfig ms kR :=
    fun k => bbmRunFrom_subMirrors_fixed k false ms hms kR
  have hsepR : ∀ j < T, BlockSep (bbmRun j (subMirrorsConfig ms kR))
      (bbmRun j (bbmUnion c₁ c₂)) := by
    intro j hj p q hp hq
    rw [hfixR j] at hp
    rw [bbmRun_union_of_sep j c₁ c₂ (fun l hl => hsep12 l (lt_trans hl hj)),
      bbmUnion_def, Bool.or_eq_true] at hq
    rcases subMirrorsConfig_mem_exists ms kR p hp with ⟨i, hi, hki, hpm⟩
    simp only [kR, Bool.and_eq_true, Bool.not_eq_true'] at hki
    rcases hq with hq1 | hq2
    · rcases h1_sub.2.2.2.1 j hj q hq1 with hm1 | ⟨te₁, hte₁, h1a, h1b, ha1⟩
      · exact subMirrorsConfig_blockSep ms hms kR k₁
          (fun l _ hl => by simp only [kR, Bool.and_eq_true, Bool.not_eq_true'] at hl; exact hl.1)
          p q hp hm1
      · have hne : te₁.usedMirror ≠ some i := by
          intro heq
          have hk1i : k₁ i = true := List.any_eq_true.mpr ⟨te₁, hte₁, by simp [heq]⟩
          rw [hki.1] at hk1i; cases hk1i
        have := h1_sub.2.2.2.2 te₁ hte₁ (j - te₁.tStart) (by omega) i hi hne q p ha1 hpm
        rw [abs_sub_comm, abs_sub_comm q.2 p.2] at this; exact this
    · rcases h2_sub.2.2.2.1 j hj q hq2 with hm2 | ⟨te₂, hte₂, h2a, h2b, ha2⟩
      · exact subMirrorsConfig_blockSep ms hms kR k₂
          (fun l _ hl => by simp only [kR, Bool.and_eq_true, Bool.not_eq_true'] at hl; exact hl.2)
          p q hp hm2
      · have hne : te₂.usedMirror ≠ some i := by
          intro heq
          have hk2i : k₂ i = true := List.any_eq_true.mpr ⟨te₂, hte₂, by simp [heq]⟩
          rw [hki.2] at hk2i; cases hk2i
        have := h2_sub.2.2.2.2 te₂ hte₂ (j - te₂.tStart) (by omega) i hi hne q p ha2 hpm
        rw [abs_sub_comm, abs_sub_comm q.2 p.2] at this; exact this
  have hrearr0 : bbmUnion (mirrorsConfig ms) (bbmUnion s₁.toConfig s₂.toConfig) =
      bbmUnion (subMirrorsConfig ms kR) (bbmUnion c₁ c₂) := by
    rw [hsplit_all]; funext p
    simp [c₁, c₂, bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have hrearr1 : bbmUnion (mirrorsConfig ms) (bbmUnion s₁'.toConfig s₂'.toConfig) =
      bbmUnion (subMirrorsConfig ms kR)
        (bbmUnion (bbmUnion (subMirrorsConfig ms k₁) s₁'.toConfig)
          (bbmUnion (subMirrorsConfig ms k₂) s₂'.toConfig)) := by
    rw [hsplit_all]; funext p
    simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  constructor
  · rw [hrearr0, hrearr1, bbmRun_union_of_sep T _ _ hsepR, hfixR T,
      bbmRun_union_of_sep T c₁ c₂ hsep12, h1_sub.2.2.1, h2_sub.2.2.1]
  · intro j hj p hp
    rw [hrearr0, bbmRun_union_of_sep j _ _ (fun l hl => hsepR l (lt_trans hl hj)), hfixR j,
      bbmRun_union_of_sep j c₁ c₂ (fun l hl => hsep12 l (lt_trans hl hj)),
      bbmUnion_def, bbmUnion_def, Bool.or_eq_true, Bool.or_eq_true] at hp
    rcases hp with hR | h1p | h2p
    · left; rw [hsplit_all, bbmUnion_def, Bool.or_eq_true]; exact Or.inl hR
    · rcases h1_sub.2.2.2.1 j hj p h1p with hm1 | ha1
      · left; rw [hsplit_all, bbmUnion_def, bbmUnion_def, Bool.or_eq_true, Bool.or_eq_true]
        exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inl ha1)
    · rcases h2_sub.2.2.2.1 j hj p h2p with hm2 | ha2
      · left; rw [hsplit_all, bbmUnion_def, bbmUnion_def, Bool.or_eq_true, Bool.or_eq_true]
        exact Or.inr (Or.inr hm2)
      · exact Or.inr (Or.inr ha2)

/-! ### Diagonal `(u, v) = (x + y, y - x)` Bounding Box Containment -/

/-- Check that every live cell of `c` stays in diagonal `(u, v)` box `[u0, u1] × [v0, v1]`. -/
@[expose] def InUVBox (u0 u1 v0 v1 : ℤ) (c : BBMConfig) : Prop :=
  ∀ p : ℤ × ℤ, c p = true →
    u0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u1 ∧ v0 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ v1

/-- Computable check that an axis-aligned box `(x0, x1, y0, y1)` lies inside
diagonal box `[u0, u1] × [v0, v1]`. -/
@[expose] def boxInUV (b : ℤ × ℤ × ℤ × ℤ) (u0 u1 v0 v1 : ℤ) : Bool :=
  decide (u0 ≤ b.1 + b.2.2.1 ∧ b.2.1 + b.2.2.2 ≤ u1 ∧
          v0 ≤ b.2.2.1 - b.2.1 ∧ b.2.2.2 - b.1 ≤ v1)

theorem boxInUV_sound {b : ℤ × ℤ × ℤ × ℤ} {u0 u1 v0 v1 : ℤ}
    (h : boxInUV b u0 u1 v0 v1 = true) {p : ℤ × ℤ} (hp : inBox b p) :
    u0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u1 ∧ v0 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ v1 := by
  simp only [boxInUV, decide_eq_true_eq] at h
  rcases hp with ⟨h1, h2, h3, h4⟩
  omega

/-- Computable check that all mirrors in `ms` and all active events in `tes` stay inside
diagonal box `[u0, u1] × [v0, v1]`. -/
@[expose] def checkTraceInUV (ms : List Mirror) (tes : List TimedEv) (u0 u1 v0 v1 : ℤ) :
    Bool :=
  ms.all (fun m => boxInUV m.bbox u0 u1 v0 v1) &&
  tes.all fun te =>
    match te.ev with
    | .free dt =>
      if dt == 0 then true else
      let s0 := te.sig; let s1 := te.sig.fly (dt - 1)
      let v := s0.dir.vel
      let bx0 := min (min s0.x (s0.x + 2 * v.1)) (min s1.x (s1.x + 2 * v.1))
      let bx1 := max (max s0.x (s0.x + 2 * v.1)) (max s1.x (s1.x + 2 * v.1))
      let by0 := min (min s0.y (s0.y + 2 * v.2)) (min s1.y (s1.y + 2 * v.2))
      let by1 := max (max s0.y (s0.y + 2 * v.2)) (max s1.y (s1.y + 2 * v.2))
      boxInUV (bx0, bx1, by0, by1) u0 u1 v0 v1
    | .refl _ toDir =>
      match reflSpec te.sig toDir with
      | some (_, _, bb) => boxInUV bb u0 u1 v0 v1
      | none => false
    | .pass _ k =>
      match passSpec k te.sig with
      | some (_, _, bb) => boxInUV bb u0 u1 v0 v1
      | none => false

theorem checkTraceInUV_sound (ms : List Mirror) (tes : List TimedEv) (u0 u1 v0 v1 : ℤ)
    (h : checkTraceInUV ms tes u0 u1 v0 v1 = true) :
    InUVBox u0 u1 v0 v1 (mirrorsConfig ms) ∧
    ∀ te ∈ tes, ∀ j < te.ev.dur, ∀ p, te.activeAt j p →
      u0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u1 ∧ v0 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ v1 := by
  simp only [checkTraceInUV, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hm_uv, hte_uv⟩
  constructor
  · intro p hp
    rcases mirrorsConfig_mem_exists ms p hp with ⟨m, hm, hmp⟩
    exact boxInUV_sound (hm_uv m hm) (m.mem_bbox p hmp)
  · intro te hte j hj p hp
    have h1 := hte_uv te hte
    cases hev : te.ev with
    | free dt =>
      rw [hev] at h1 hj
      dsimp only [Event1.dur] at hj
      simp only [TimedEv.activeAt, hev] at hp
      have hdt : (dt == 0) = false := beq_false_of_ne (by omega)
      simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h1
      have hbox : inBox (min (min te.sig.x (te.sig.x + 2 * te.sig.dir.vel.1))
            (min (te.sig.fly (dt - 1)).x ((te.sig.fly (dt - 1)).x + 2 * te.sig.dir.vel.1)),
          max (max te.sig.x (te.sig.x + 2 * te.sig.dir.vel.1))
            (max (te.sig.fly (dt - 1)).x ((te.sig.fly (dt - 1)).x + 2 * te.sig.dir.vel.1)),
          min (min te.sig.y (te.sig.y + 2 * te.sig.dir.vel.2))
            (min (te.sig.fly (dt - 1)).y ((te.sig.fly (dt - 1)).y + 2 * te.sig.dir.vel.2)),
          max (max te.sig.y (te.sig.y + 2 * te.sig.dir.vel.2))
            (max (te.sig.fly (dt - 1)).y ((te.sig.fly (dt - 1)).y + 2 * te.sig.dir.vel.2))) p := by
        cases hsig : te.sig with
        | mk d x y =>
          rw [hsig] at hp
          dsimp only [Sig.fly_def] at *
          cases d <;>
            (simp only [Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq] at hp ⊢;
             rcases hp with rfl | rfl <;>
             exact ⟨by dsimp only; omega, by dsimp only; omega,
               by dsimp only; omega, by dsimp only; omega⟩)
      exact boxInUV_sound h1 hbox
    | refl _ toDir =>
      rw [hev] at h1
      simp only [TimedEv.activeAt, hev] at hp
      rcases hp with ⟨bb, hbb, hpbb⟩
      cases hsp : reflSpec te.sig toDir with
      | none => simp [hsp] at hbb
      | some triple =>
        rcases triple with ⟨m, s', bb'⟩
        simp only [hsp, Option.map_some, Option.some.injEq] at hbb; subst hbb
        simp only [hsp] at h1
        exact boxInUV_sound h1 hpbb
    | pass _ k =>
      rw [hev] at h1
      simp only [TimedEv.activeAt, hev] at hp
      rcases hp with ⟨bb, hbb, hpbb⟩
      cases hsp : passSpec k te.sig with
      | none => simp [hsp] at hbb
      | some triple =>
        rcases triple with ⟨m, s', bb'⟩
        simp only [hsp, Option.map_some, Option.some.injEq] at hbb; subst hbb
        simp only [hsp] at h1
        exact boxInUV_sound h1 hpbb

/-- Diagonal-box separation: `v`-gap `≥ 4` or `u`-gap `≥ 4` implies `BlockSep` (`L∞ ≥ 2`). -/
theorem blockSep_of_uv_gap {c₁ c₂ : BBMConfig} {u0 u1 v0 v1 u0' u1' v0' v1' : ℤ}
    (h1 : InUVBox u0 u1 v0 v1 c₁) (h2 : InUVBox u0' u1' v0' v1' c₂)
    (hgap : u1 + 4 ≤ u0' ∨ u1' + 4 ≤ u0 ∨ v1 + 4 ≤ v0' ∨ v1' + 4 ≤ v0) :
    BlockSep c₁ c₂ := by
  intro p q hp hq
  have hp' := h1 p hp
  have hq' := h2 q hq
  simp only [abs_eq_max_neg]
  omega

/-- Splice a `90°` `SE + NE` collision into a static mirror set `ms` when the collision box
`(x, x + 8, y - 1, y + 10)` is `boxSep` from all mirrors in `ms` and inside `[u0, u1] × [v0, v1]`.
-/
theorem collSENE_with_mirrors (ms : List Mirror) (x y u0 u1 v0 v1 : ℤ)
    (hms : checkMirrors ms = true) (hx : x % 2 = 0) (hy : y % 2 = 0)
    (hsep : ms.all (fun m => boxSep (x, x + 8, y - 1, y + 10) m.bbox) = true)
    (hm_uv : ms.all (fun m => boxInUV m.bbox u0 u1 v0 v1) = true)
    (hc_uv : boxInUV (x, x + 8, y - 1, y + 10) u0 u1 v0 v1 = true) :
    bbmRun 8 (bbmUnion (mirrorsConfig ms)
        (bbmUnion (Sig.mk .SE x y).toConfig (Sig.mk .NE x (y + 9)).toConfig)) =
      bbmUnion (mirrorsConfig ms)
        (bbmUnion (Sig.mk .SE (x + 6) (y + 8)).toConfig (Sig.mk .NE (x + 6) (y + 1)).toConfig) ∧
    ∀ j < 8, InUVBox u0 u1 v0 v1
      (bbmRun j (bbmUnion (mirrorsConfig ms)
        (bbmUnion (Sig.mk .SE x y).toConfig (Sig.mk .NE x (y + 9)).toConfig))) := by
  have hcol := collSENE_sound x y hx hy
  have hfix : ∀ k, bbmRun k (mirrorsConfig ms) = mirrorsConfig ms := by
    intro k
    rw [← subMirrorsConfig_all_true ms]
    exact bbmRunFrom_subMirrors_fixed k false ms hms _
  have hsep_all : ∀ j < 8, BlockSep (bbmRun j (mirrorsConfig ms))
      (bbmRun j (bbmUnion (Sig.mk .SE x y).toConfig (Sig.mk .NE x (y + 9)).toConfig)) := by
    intro j hj p q hp hq
    rw [hfix j] at hp
    rcases mirrorsConfig_mem_exists ms p hp with ⟨m, hm, hpm⟩
    simp only [List.all_eq_true] at hsep
    have h2 := boxSep_sound (hsep m hm) (hcol.2 j hj q hq) (m.mem_bbox p hpm)
    rw [abs_sub_comm, abs_sub_comm q.2 p.2] at h2; exact h2
  constructor
  · rw [bbmRun_union_of_sep 8 _ _ hsep_all, hfix 8, hcol.1]
  · intro j hj p hp
    rw [bbmRun_union_of_sep j _ _ (fun k hk => hsep_all k (lt_trans hk hj)), hfix j,
      bbmUnion_def, Bool.or_eq_true] at hp
    rcases hp with hm | hc
    · rcases mirrorsConfig_mem_exists ms p hm with ⟨m, hmem, hpm⟩
      simp only [List.all_eq_true] at hm_uv
      exact boxInUV_sound (hm_uv m hmem) (m.mem_bbox p hpm)
    · exact boxInUV_sound hc_uv (hcol.2 j hj p hc)

/-- Combine `runTrace1_sound` and `checkTraceInUV_sound` into a single `InUVBox` invariant. -/
theorem inUVBox_of_runTrace1 (ms : List Mirror) (s₀ sFinal : Sig) (T : ℕ)
    (evs : List Event1) (tes : List TimedEv) (u0 u1 v0 v1 : ℤ)
    (hrun : runTrace1 ms s₀ evs = some (sFinal, T, tes))
    (huv : checkTraceInUV ms tes u0 u1 v0 v1 = true) :
    bbmRun T (bbmUnion (mirrorsConfig ms) s₀.toConfig) =
      bbmUnion (mirrorsConfig ms) sFinal.toConfig ∧
    ∀ j < T, InUVBox u0 u1 v0 v1 (bbmRun j (bbmUnion (mirrorsConfig ms) s₀.toConfig)) := by
  have hs := runTrace1_sound ms s₀ sFinal T evs tes hrun
  have hu := checkTraceInUV_sound ms tes u0 u1 v0 v1 huv
  refine ⟨hs.2.2.1, fun j hj p hp => ?_⟩
  rcases hs.2.2.2 j hj p hp with hm | ⟨te, hte, h1, h2, ha⟩
  · exact hu.1 p hm
  · exact hu.2 te hte (j - te.tStart) (by omega) p ha

/-- Combine `checkTwoTracesSep_sound` and `checkTraceInUV_sound` into `InUVBox`. -/
theorem inUVBox_of_checkTwoTracesSep (ms : List Mirror) (s₁ s₁' s₂ s₂' : Sig) (T : ℕ)
    (evs₁ evs₂ : List Event1) (tes₁ tes₂ : List TimedEv) (u0 u1 v0 v1 : ℤ)
    (h1 : runTrace1 ms s₁ evs₁ = some (s₁', T, tes₁))
    (h2 : runTrace1 ms s₂ evs₂ = some (s₂', T, tes₂))
    (hsep : checkTwoTracesSep tes₁ tes₂ = true)
    (huv1 : checkTraceInUV ms tes₁ u0 u1 v0 v1 = true)
    (huv2 : checkTraceInUV ms tes₂ u0 u1 v0 v1 = true) :
    bbmRun T (bbmUnion (mirrorsConfig ms) (bbmUnion s₁.toConfig s₂.toConfig)) =
      bbmUnion (mirrorsConfig ms) (bbmUnion s₁'.toConfig s₂'.toConfig) ∧
    ∀ j < T, InUVBox u0 u1 v0 v1
      (bbmRun j (bbmUnion (mirrorsConfig ms) (bbmUnion s₁.toConfig s₂.toConfig))) := by
  have hs := checkTwoTracesSep_sound ms s₁ s₁' s₂ s₂' T evs₁ evs₂ tes₁ tes₂ h1 h2 hsep
  have hu1 := checkTraceInUV_sound ms tes₁ u0 u1 v0 v1 huv1
  have hu2 := checkTraceInUV_sound ms tes₂ u0 u1 v0 v1 huv2
  refine ⟨hs.1, fun j hj p hp => ?_⟩
  rcases hs.2 j hj p hp with hm | ⟨te, hte, h1a, h1b, ha⟩ | ⟨te, hte, h2a, h2b, ha⟩
  · exact hu1.1 p hm
  · exact hu1.2 te hte (j - te.tStart) (by omega) p ha
  · exact hu2.2 te hte (j - te.tStart) (by omega) p ha

end Papers.arxiv_2112_11607

