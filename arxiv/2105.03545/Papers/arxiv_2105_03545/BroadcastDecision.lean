module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales Ponce, "The Pony Express Communication Problem", arXiv:2105.03545,
   https://arxiv.org/abs/2105.03545. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03545.BroadcastStackProof
public import Papers.arxiv_2105_03545.BroadcastPoly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 Exact `O(n^2)` Broadcast Decision Procedure (Algorithm, Runtime, Specification)

This module implements the exact `O(n^2)` Broadcast decision procedure `canBroadcastAlg` in
`Cslib.Algorithms.Lean.TimeM ℕ Bool`, proves its `O(n^2)` runtime (`canBroadcastAlg_time`), and
proves its exact soundness (`canBroadcastAlg_sound`: returning `true` implies existence of a
genuine Lipschitz `Schedule` solving Broadcast by deadline `T`). Exact completeness
(`canBroadcastAlg_complete`) is proved in `BroadcastDecisionComplete.lean`.

## Main definitions

- `speedDesc`: total transitive comparator sorting robots by decreasing speed.
- `fillTableM`: `O(n)` RAM-array table fill in `TimeM ℕ`.
- `canWHandToZOpt`, `canWDeliverToOneOpt`: `O(1)` shared-robot feasibility predicates accepting
  `Option ℝ` return deadlines (`none` when `L_fast` already solves `-1` without `w`).
- `mergeCaseBM`, `prepRLoopM`, `checkLLoopM`, `checkZLoopM`, `canBroadcastOneDirM`,
  `canBroadcastAlg`: exact `O(n^2)` Broadcast decision procedure.

## Main results

- `mergeCaseBM_iff`: exact iff characterization of the `O(n)` Case-B two-pointer merge scan.
- `canBroadcastOneDirM_time`, `canBroadcastAlg_time`: `O(n^2)` runtime bounds.
- `canBroadcastOneDirM_ret_iff`, `canBroadcastAlg_ret_iff`: exact logical characterization of
  the decision procedure return value.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-! ### Part 1: Comparator, Table Fill, and Sub-Procedures in `TimeM ℕ` -/

/-- Total transitive comparator sorting robot indices by decreasing speed. -/
noncomputable def speedDesc {n : ℕ} (r : Fin n → Robot) (a b : Fin n) : Bool :=
  decide ((r b).speed ≤ (r a).speed)

/-- Logical characterization of `speedDesc`. -/
theorem speedDesc_eq_true {n : ℕ} (r : Fin n → Robot) (a b : Fin n) :
    speedDesc r a b = true ↔ (r b).speed ≤ (r a).speed := by
  simp [speedDesc]

/-- `speedDesc` is total. -/
theorem speedDesc_total {n : ℕ} (r : Fin n → Robot) (a b : Fin n) :
    speedDesc r a b = true ∨ speedDesc r b a = true := by
  simp only [speedDesc, decide_eq_true_eq]
  exact le_total _ _

/-- `speedDesc` is transitive. -/
theorem speedDesc_trans {n : ℕ} (r : Fin n → Robot) (a b c : Fin n) :
    speedDesc r a b = true → speedDesc r b c = true → speedDesc r a c = true := by
  simp only [speedDesc, decide_eq_true_eq]
  exact fun h1 h2 ↦ le_trans h2 h1

/-- RAM-array table fill in `TimeM ℕ`, charging `1` tick per written entry. -/
def fillTableM {n : ℕ} {α : Type*} :
    List (Fin n × α) → (Fin n → α) → TimeM ℕ (Fin n → α)
  | [], arr => pure arr
  | (i, v) :: rest, arr =>
    TimeM.tick 1 >>= fun _ ↦
    fillTableM rest (fun j ↦ if j = i then v else arr j)

/-- `fillTableM` runs in exactly `entries.length` ticks. -/
theorem fillTableM_time {n : ℕ} {α : Type*} (entries : List (Fin n × α)) (arr : Fin n → α) :
    (fillTableM entries arr).time = entries.length := by
  induction entries generalizing arr with
  | nil => simp [fillTableM]
  | cons p rest ih =>
    rcases p with ⟨i, v⟩
    simp only [fillTableM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    omega

/-- Reading an entry from a `Nodup` table filled by `fillTableM` returns its written value. -/
theorem fillTableM_apply {n : ℕ} {α : Type*} {entries : List (Fin n × α)} {arr : Fin n → α}
    (hnd : (entries.map Prod.fst).Nodup) {i : Fin n} {v : α} (hmem : (i, v) ∈ entries) :
    (fillTableM entries arr).ret i = v := by
  have hkeep : ∀ (l : List (Fin n × α)) (f : Fin n → α),
      i ∉ l.map Prod.fst → (fillTableM l f).ret i = f i := by
    intro l
    induction l with
    | nil => intro f _; rfl
    | cons q tl ih =>
      rcases q with ⟨j, w⟩
      intro f hnot
      have hne : i ≠ j := fun heq ↦ hnot (heq ▸ List.mem_cons_self)
      have hnot' : i ∉ tl.map Prod.fst := fun hm ↦ hnot (List.mem_cons_of_mem _ hm)
      simp only [fillTableM, TimeM.ret_bind]
      rw [ih _ hnot']
      simp only [hne, ↓reduceIte]
  induction entries generalizing arr with
  | nil => cases hmem
  | cons q tl ih =>
    rcases q with ⟨j, w⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [fillTableM, TimeM.ret_bind]
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      rw [hkeep tl _ hnd.1]
      simp only [↓reduceIte]
    · exact ih hnd.2 hmem'

private theorem nodup_length_le_of_subset {α : Type*} :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, m, hnd, hsub => by
    classical
    rw [List.nodup_cons] at hnd
    have ha : a ∈ m := hsub a List.mem_cons_self
    have hih := nodup_length_le_of_subset tl (m.erase a) hnd.2 (fun x hx ↦ by
      have hne : x ≠ a := fun heq ↦ hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx)))
    have her := List.length_erase_of_mem ha
    have hpos : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Mark a list of `ℕ` indices as `true` in a boolean table in `TimeM ℕ`, charging `1` tick per
written index. -/
def fillBoolM : List ℕ → (ℕ → Bool) → TimeM ℕ (ℕ → Bool)
  | [], arr => pure arr
  | k :: rest, arr =>
    TimeM.tick 1 >>= fun _ ↦
    fillBoolM rest (fun j ↦ if j = k then true else arr j)

/-- `fillBoolM` runs in exactly `ks.length` ticks. -/
theorem fillBoolM_time (ks : List ℕ) (arr : ℕ → Bool) :
    (fillBoolM ks arr).time = ks.length := by
  induction ks generalizing arr with
  | nil => simp [fillBoolM]
  | cons k rest ih =>
    simp only [fillBoolM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    omega

/-- Reading from `(fillBoolM ks arr).ret` returns `true` iff `j ∈ ks ∨ arr j = true`. -/
theorem fillBoolM_apply (ks : List ℕ) (arr : ℕ → Bool) (j : ℕ) :
    (fillBoolM ks arr).ret j = true ↔ j ∈ ks ∨ arr j = true := by
  induction ks generalizing arr with
  | nil => simp [fillBoolM]
  | cons k rest ih =>
    simp only [fillBoolM, TimeM.ret_bind, ih, List.mem_cons]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]

/-- Linear-time masked backward-target loop: computes `bpeScan` over `ord.filter (!skip ·)` while
recording for every `u ∈ ord` (including skipped elements) the strictly-faster unskipped backward
front. -/
noncomputable def bpeTargetsMaskedLoopM {n : ℕ} (r : Fin n → Robot) (skip : ℕ → Bool) :
    List (Fin n) → ℝ × ℝ → Option ℝ → ℝ × ℝ → TimeM ℕ ((ℝ × ℝ) × List (Fin n × ℝ × ℝ))
  | [], curSt, _, _ => pure (curSt, [])
  | i :: rest, curSt, tierSpeed, tierSt =>
    let vi := (r i).speed
    let newTier : Bool := match tierSpeed with
      | none => true
      | some ts => decide (vi < ts)
    let tierSt' := if newTier then curSt else tierSt
    let curSt' := if skip i.val then curSt else bpeStep (r i) curSt
    TimeM.tick 1 >>= fun _ ↦
    bpeTargetsMaskedLoopM r skip rest curSt' (some vi) tierSt' >>= fun (finSt, tail) ↦
    pure (finSt, (i, tierSt') :: tail)

/-- Linear-time masked backward-target sweep over decreasing-speed list `ord`. -/
noncomputable def bpeTargetsMaskedM {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n))
    (skip : ℕ → Bool) (T : ℝ) : TimeM ℕ ((ℝ × ℝ) × List (Fin n × ℝ × ℝ)) :=
  bpeTargetsMaskedLoopM r skip ord (1, T) none (1, T)

private theorem bpeTargetsMaskedLoopM_time {n : ℕ} (r : Fin n → Robot) (skip : ℕ → Bool)
    (ord : List (Fin n)) (curSt : ℝ × ℝ) (tierSpeed : Option ℝ) (tierSt : ℝ × ℝ) :
    (bpeTargetsMaskedLoopM r skip ord curSt tierSpeed tierSt).time = ord.length := by
  induction ord generalizing curSt tierSpeed tierSt with
  | nil => simp [bpeTargetsMaskedLoopM]
  | cons i rest ih =>
    simp only [bpeTargetsMaskedLoopM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.length_cons, ih]
    omega

/-- `bpeTargetsMaskedM` runs in exactly `ord.length` ticks. -/
theorem bpeTargetsMaskedM_time {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n))
    (skip : ℕ → Bool) (T : ℝ) :
    (bpeTargetsMaskedM r ord skip T).time = ord.length :=
  bpeTargetsMaskedLoopM_time r skip ord (1, T) none (1, T)

private theorem bpeTargetsMaskedLoopM_aux {n : ℕ} {r : Fin n → Robot} {skip : ℕ → Bool} {T : ℝ}
    {pref rest : List (Fin n)} {tierSpeed : Option ℝ} {tierSt : ℝ × ℝ}
    (hsort : (pref ++ rest).Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (htier : match tierSpeed with
      | none => pref = [] ∧ tierSt = (1, T)
      | some ts =>
        (∀ x ∈ rest, (r x).speed ≤ ts) ∧
        (∀ x ∈ pref, ts ≤ (r x).speed) ∧
        tierSt = bpeScan r ((pref.filter (fun u ↦ !skip u.val)).filter
          (fun j ↦ decide (ts < (r j).speed))) T) :
    let res := (bpeTargetsMaskedLoopM r skip rest
      (bpeScan r (pref.filter (fun u ↦ !skip u.val)) T) tierSpeed tierSt).ret
    res.1 = bpeScan r ((pref ++ rest).filter (fun u ↦ !skip u.val)) T ∧
    res.2.map Prod.fst = rest ∧
    ∀ p ∈ res.2,
      p.2 = bpeScan r (((pref ++ rest).filter (fun u ↦ !skip u.val)).filter
        (fun j ↦ decide ((r p.1).speed < (r j).speed))) T := by
  induction rest generalizing pref tierSpeed tierSt with
  | nil =>
    simp [bpeTargetsMaskedLoopM]
  | cons i tl ih =>
    have hsort_app := List.pairwise_append.mp hsort
    have hi_le_pref : ∀ x ∈ pref, (r i).speed ≤ (r x).speed :=
      fun x hx ↦ hsort_app.2.2 x hx i List.mem_cons_self
    have htl_le_i : ∀ x ∈ tl, (r x).speed ≤ (r i).speed :=
      (List.pairwise_cons.mp hsort_app.2.1).1
    have hpref_gt :
        ((pref ++ i :: tl).filter (fun u ↦ !skip u.val)).filter
          (fun j ↦ decide ((r i).speed < (r j).speed)) =
        (pref.filter (fun u ↦ !skip u.val)).filter
          (fun j ↦ decide ((r i).speed < (r j).speed)) := by
      rw [List.filter_append, List.filter_append]
      have hnil : ((i :: tl).filter (fun u ↦ !skip u.val)).filter
          (fun j ↦ decide ((r i).speed < (r j).speed)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have hj' := (List.mem_filter.mp hj).1
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hj' with rfl | htl
        · exact le_rfl
        · exact htl_le_i j htl
      rw [hnil, List.append_nil]
    set newTier : Bool := match (generalizing := false) tierSpeed with
      | none => true
      | some ts => decide ((r i).speed < ts)
    set tierSt' := if newTier then bpeScan r (pref.filter (fun u ↦ !skip u.val)) T else tierSt
    have htierSt'_eq : tierSt' = bpeScan r ((pref.filter (fun u ↦ !skip u.val)).filter
        (fun j ↦ decide ((r i).speed < (r j).speed))) T := by
      cases tierSpeed with
      | none =>
        rcases htier with ⟨rfl, _⟩
        simp [tierSt', newTier]
      | some ts =>
        rcases htier with ⟨hrest_le, hpref_ge, htst⟩
        have hi_le_ts : (r i).speed ≤ ts := hrest_le i List.mem_cons_self
        by_cases hlt : (r i).speed < ts
        · have hnt : newTier = true := by simp [newTier, hlt]
          have hall : (pref.filter (fun u ↦ !skip u.val)).filter
              (fun j ↦ decide ((r i).speed < (r j).speed)) =
              pref.filter (fun u ↦ !skip u.val) :=
            List.filter_eq_self.mpr fun j hj ↦
              decide_eq_true (lt_of_lt_of_le hlt (hpref_ge j (List.mem_filter.mp hj).1))
          simp [tierSt', hnt, hall]
        · have heq : (r i).speed = ts := le_antisymm hi_le_ts (not_lt.mp hlt)
          have hnt : newTier = false := by simp [newTier, hlt]
          simp [tierSt', hnt, htst, heq]
    have hcur_step :
        (if skip i.val then bpeScan r (pref.filter (fun u ↦ !skip u.val)) T
         else bpeStep (r i) (bpeScan r (pref.filter (fun u ↦ !skip u.val)) T)) =
        bpeScan r ((pref ++ [i]).filter (fun u ↦ !skip u.val)) T := by
      rw [List.filter_append, List.filter_cons, List.filter_nil]
      cases hsk : skip i.val with
      | true => simp
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        exact (bpeScan_concat r (pref.filter (fun u ↦ !skip u.val)) i T).symm
    have htier_next :
        (∀ x ∈ tl, (r x).speed ≤ (r i).speed) ∧
        (∀ x ∈ pref ++ [i], (r i).speed ≤ (r x).speed) ∧
        tierSt' = bpeScan r (((pref ++ [i]).filter (fun u ↦ !skip u.val)).filter
          (fun j ↦ decide ((r i).speed < (r j).speed))) T := by
      refine ⟨htl_le_i, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hi_le_pref x h1
        · rw [List.mem_singleton.mp h2]
      · rw [htierSt'_eq, List.filter_append, List.filter_append]
        have hnil : ([i].filter (fun u ↦ !skip u.val)).filter
            (fun j ↦ decide ((r i).speed < (r j).speed)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj
          have hj' := List.mem_singleton.mp (List.mem_filter.mp hj).1
          simp [hj']
        rw [hnil, List.append_nil]
    have hassoc : (pref ++ [i]) ++ tl = pref ++ i :: tl := by simp
    have hih := ih (pref := pref ++ [i]) (tierSpeed := some (r i).speed) (tierSt := tierSt')
      (hassoc ▸ hsort) htier_next
    dsimp only at hih ⊢
    unfold bpeTargetsMaskedLoopM
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_cons]
    have hts_eq : (if (match (generalizing := false) tierSpeed with
        | none => true
        | some ts => decide ((r i).speed < ts)) = true
      then bpeScan r (pref.filter (fun u ↦ !skip u.val)) T else tierSt) = tierSt' := rfl
    rw [hts_eq, hcur_step]
    refine ⟨by simpa [hassoc] using hih.1, congrArg (i :: ·) hih.2.1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hpref_gt]; exact htierSt'_eq
    · simpa [hassoc] using hih.2.2 p hp'

/-- Exact specification of `bpeTargetsMaskedM` on any decreasing-speed list `ord`. -/
theorem bpeTargetsMaskedM_spec {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    {skip : ℕ → Bool} {T : ℝ}
    (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed)) :
    let res := (bpeTargetsMaskedM r ord skip T).ret
    res.1 = bpeScan r (ord.filter (fun u ↦ !skip u.val)) T ∧
    res.2.map Prod.fst = ord ∧
    ∀ p ∈ res.2,
      p.2 = bpeScan r ((ord.filter (fun u ↦ !skip u.val)).filter
        (fun j ↦ decide ((r p.1).speed < (r j).speed))) T := by
  simpa [bpeTargetsMaskedM, bpeScan_nil] using
    bpeTargetsMaskedLoopM_aux (r := r) (skip := skip) (T := T) (pref := []) (rest := ord)
      (tierSpeed := none) (tierSt := (1, T)) hsort ⟨rfl, rfl⟩

/-- Optional-return-deadline wrapper for `canWHandToZ` (`none` means `L_fast` already reaches `0`
without requiring `w` to return). -/
noncomputable def canWHandToZOpt (tW mW vw : ℝ) (tRetOpt : Option ℝ) (pz vz X Tz T : ℝ) : Bool :=
  let tRet := match tRetOpt with
    | some tr => tr
    | none => max T (T + (pz + vz * T + 1) / vw)
  canWHandToZ tW mW vw tRet pz vz X Tz

/-- Optional-return-deadline wrapper for `canWDeliverToOne`. -/
noncomputable def canWDeliverToOneOpt (tW mW vw : ℝ) (tRetOpt : Option ℝ) (T : ℝ) : Bool :=
  let tRet := match tRetOpt with
    | some tr => tr
    | none => T + 1 / vw
  canWDeliverToOne tW mW vw tRet T

/-- Exact iff characterization of `canWHandToZOpt`. -/
theorem canWHandToZOpt_iff {tW mW vw : ℝ} {tRetOpt : Option ℝ} {pz vz X Tz T : ℝ}
    (hvw : 0 < vw) (hvz : 0 < vz) (hTz : Tz ≤ T) :
    canWHandToZOpt tW mW vw tRetOpt pz vz X Tz T = true ↔
      ∃ t m : ℝ,
        0 ≤ t ∧ tW ≤ t ∧ t ≤ Tz ∧ 0 ≤ m ∧ |m - mW| ≤ vw * (t - tW) ∧
        |m - pz| ≤ vz * t ∧ X - m ≤ vz * (Tz - t) ∧
        (∀ tr : ℝ, tRetOpt = some tr → t ≤ tr ∧ m ≤ vw * (tr - t)) := by
  unfold canWHandToZOpt
  cases tRetOpt with
  | some tr =>
    simp only [canWHandToZ_iff, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨t, m, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨t, m, h1, h2, h4, h5, h6, h8, h9, h3, h7⟩
    · rintro ⟨t, m, h1, h2, h4, h5, h6, h8, h9, h3, h7⟩
      exact ⟨t, m, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | none =>
    simp only [canWHandToZ_iff, reduceCtorEq, false_implies, implies_true, and_true]
    constructor
    · rintro ⟨t, m, h1, h2, _, h4, h5, h6, _, h8, h9⟩
      exact ⟨t, m, h1, h2, h4, h5, h6, h8, h9⟩
    · rintro ⟨t, m, h1, h2, h4, h5, h6, h8, h9⟩
      set tRet := max T (T + (pz + vz * T + 1) / vw)
      have ht_le_T : t ≤ T := le_trans h4 hTz
      have ht_le_ret : t ≤ tRet := le_trans ht_le_T (le_max_left _ _)
      have hm_le_pz : m ≤ pz + vz * t := by linarith [(abs_le.mp h8).2]
      have hvzt : vz * t ≤ vz * T := mul_le_mul_of_nonneg_left ht_le_T hvz.le
      have hret_ge : T + (pz + vz * T + 1) / vw ≤ tRet := le_max_right _ _
      have hvw_ret : vw * (tRet - t) ≥ pz + vz * T + 1 := by
        have h1 : (pz + vz * T + 1) / vw ≤ tRet - t := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hvw.le
        rwa [mul_div_cancel₀ _ hvw.ne'] at h2
      exact ⟨t, m, h1, h2, ht_le_ret, h4, h5, h6, by linarith, h8, h9⟩

/-- Exact iff characterization of `canWDeliverToOneOpt`. -/
theorem canWDeliverToOneOpt_iff {tW mW vw : ℝ} {tRetOpt : Option ℝ} {T : ℝ} (hvw : 0 < vw) :
    canWDeliverToOneOpt tW mW vw tRetOpt T = true ↔
      0 ≤ tW ∧ ∃ t₁ : ℝ, tW ≤ t₁ ∧ t₁ ≤ T ∧ 1 - mW ≤ vw * (t₁ - tW) ∧
        (∀ tr : ℝ, tRetOpt = some tr → t₁ + 1 / vw ≤ tr) := by
  unfold canWDeliverToOneOpt
  cases tRetOpt with
  | some tr =>
    simp only [canWDeliverToOne_iff hvw, Option.some.injEq, forall_eq']
  | none =>
    simp only [canWDeliverToOne_iff hvw, reduceCtorEq, false_implies, implies_true, and_true]
    constructor
    · rintro ⟨h0, t₁, h1, h2, h3, _⟩; exact ⟨h0, t₁, h1, h2, h3⟩
    · rintro ⟨h0, t₁, h1, h2, h3⟩; exact ⟨h0, t₁, h1, h2, h3, by linarith⟩

/-- Two-pointer `O(|rWo| + |lLe|)` Case-B merge scan: advances `rWo` by `bpeStep` whenever
`(r l).speed < (r u).speed`, and tests each `l ∈ lLe` against the exact strictly-faster-in-`rWo`
backward front `st`. -/
noncomputable def mergeCaseBM {n : ℕ} (r : Fin n → Robot) :
    List (Fin n) → List (Fin n) → ℝ × ℝ → TimeM ℕ Bool
  | [], [], _ => pure false
  | u :: us, [], st =>
    TimeM.tick 1 >>= fun _ ↦ mergeCaseBM r us [] (bpeStep (r u) st)
  | [], l :: ls, st =>
    TimeM.tick 1 >>= fun _ ↦
    if st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2 then pure true
    else mergeCaseBM r [] ls st
  | u :: us, l :: ls, st =>
    TimeM.tick 1 >>= fun _ ↦
    if (r l).speed < (r u).speed then
      mergeCaseBM r us (l :: ls) (bpeStep (r u) st)
    else
      if st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2 then pure true
      else mergeCaseBM r (u :: us) ls st
termination_by rWo lLe _ => rWo.length + lLe.length

private theorem mergeCaseBM_time {n : ℕ} (r : Fin n → Robot) (rWo lLe : List (Fin n))
    (st : ℝ × ℝ) :
    (mergeCaseBM r rWo lLe st).time ≤ rWo.length + lLe.length := by
  induction hlen : rWo.length + lLe.length using Nat.strong_induction_on
      generalizing rWo lLe st with
  | ind k ih =>
    cases rWo with
    | nil =>
      cases lLe with
      | nil => simp [mergeCaseBM]
      | cons l ls =>
        simp only [List.length_nil, List.length_cons] at hlen
        rw [mergeCaseBM]
        by_cases hc : st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2
        · simp only [hc, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
          omega
        · simp only [hc, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
          have h1 := ih ls.length (by omega) [] ls st (by simp)
          omega
    | cons u us =>
      cases lLe with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlen
        rw [mergeCaseBM]
        simp only [TimeM.time_bind, TimeM.time_tick]
        have h1 := ih us.length (by omega) us [] (bpeStep (r u) st) (by simp)
        omega
      | cons l ls =>
        simp only [List.length_cons] at hlen
        rw [mergeCaseBM]
        by_cases hlt : (r l).speed < (r u).speed
        · simp only [hlt, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
          have h1 := ih (us.length + (l :: ls).length) (by simp only [List.length_cons]; omega)
            us (l :: ls) (bpeStep (r u) st) rfl
          simp only [List.length_cons] at h1
          omega
        · by_cases hc : st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2
          · simp only [hlt, hc, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
            omega
          · simp only [hlt, hc, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
            have h1 := ih ((u :: us).length + ls.length) (by simp only [List.length_cons]; omega)
              (u :: us) ls st rfl
            simp only [List.length_cons] at h1
            omega

private theorem mergeCaseBM_aux {n : ℕ} {r : Fin n → Robot} {T : ℝ}
    {pref rWo lLe : List (Fin n)}
    (hsortR : (pref ++ rWo).Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hsortL : lLe.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hpref : ∀ l ∈ lLe, ∀ u ∈ pref, (r l).speed < (r u).speed) :
    (mergeCaseBM r rWo lLe (bpeScan r pref T)).ret = true ↔
      ∃ l ∈ lLe,
        let st := bpeScan r ((pref ++ rWo).filter (fun u ↦ decide ((r l).speed < (r u).speed))) T
        st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2 := by
  induction hlen : rWo.length + lLe.length using Nat.strong_induction_on
      generalizing pref rWo lLe with
  | ind k ih =>
    cases rWo with
    | nil =>
      cases lLe with
      | nil => simp [mergeCaseBM]
      | cons l ls =>
        have hsortL_c := List.pairwise_cons.mp hsortL
        have hfilt_l :
            (pref ++ []).filter (fun u ↦ decide ((r l).speed < (r u).speed)) = pref := by
          rw [List.append_nil]
          exact List.filter_eq_self.mpr
            (fun u hu ↦ decide_eq_true (hpref l List.mem_cons_self u hu))
        have hih := ih ls.length (by simp only [List.length_nil, List.length_cons] at hlen; omega)
          hsortR hsortL_c.2 (fun l' hl' u hu ↦ hpref l' (List.mem_cons_of_mem _ hl') u hu)
          (by simp)
        rw [mergeCaseBM]
        by_cases hc : (bpeScan r pref T).1 ≤ 0 ∨
            (-(r l).pos + (bpeScan r pref T).1) / (r l).speed ≤ (bpeScan r pref T).2
        · simp only [hc, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, true_iff]
          exact ⟨l, List.mem_cons_self, by rw [hfilt_l]; exact hc⟩
        · simp only [hc, ↓reduceIte, TimeM.ret_bind, hih]
          constructor
          · rintro ⟨l', hl', hok⟩; exact ⟨l', List.mem_cons_of_mem _ hl', hok⟩
          · rintro ⟨l', hl', hok⟩
            rcases List.mem_cons.mp hl' with rfl | hl''
            · rw [hfilt_l] at hok; exact False.elim (hc hok)
            · exact ⟨l', hl'', hok⟩
    | cons u us =>
      cases lLe with
      | nil =>
        rw [mergeCaseBM]
        simp only [TimeM.ret_bind, List.not_mem_nil, false_and, exists_false, iff_false]
        have hassoc : (pref ++ [u]) ++ us = pref ++ u :: us := by simp
        have hstep : bpeStep (r u) (bpeScan r pref T) = bpeScan r (pref ++ [u]) T :=
          (bpeScan_concat r pref u T).symm
        rw [hstep]
        have hih := ih us.length (by simp only [List.length_cons, List.length_nil] at hlen; omega)
          (hassoc ▸ hsortR) List.Pairwise.nil (fun _ h ↦ nomatch h) (by simp)
        simpa using hih
      | cons l ls =>
        have hsortL_c := List.pairwise_cons.mp hsortL
        have hsortR_app := List.pairwise_append.mp hsortR
        have hu_ge_us : ∀ u' ∈ us, (r u').speed ≤ (r u).speed :=
          (List.pairwise_cons.mp hsortR_app.2.1).1
        rw [mergeCaseBM]
        by_cases hlt : (r l).speed < (r u).speed
        · simp only [hlt, ↓reduceIte, TimeM.ret_bind]
          have hassoc : (pref ++ [u]) ++ us = pref ++ u :: us := by simp
          have hstep : bpeStep (r u) (bpeScan r pref T) = bpeScan r (pref ++ [u]) T :=
            (bpeScan_concat r pref u T).symm
          rw [hstep]
          have hpref' : ∀ l' ∈ l :: ls, ∀ u' ∈ pref ++ [u], (r l').speed < (r u').speed := by
            intro l' hl' u' hu'
            rcases List.mem_append.mp hu' with h1 | h2
            · exact hpref l' hl' u' h1
            · rw [List.mem_singleton.mp h2]
              rcases List.mem_cons.mp hl' with rfl | hl''
              · exact hlt
              · exact lt_of_le_of_lt (hsortL_c.1 l' hl'') hlt
          have hih := ih (us.length + (l :: ls).length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (hassoc ▸ hsortR) hsortL hpref' rfl
          simpa only [hassoc] using hih
        · have hle : (r u).speed ≤ (r l).speed := not_lt.mp hlt
          have hfilt_l : (pref ++ u :: us).filter (fun x ↦ decide ((r l).speed < (r x).speed)) =
              pref := by
            rw [List.filter_append, List.filter_cons]
            have h1 : pref.filter (fun x ↦ decide ((r l).speed < (r x).speed)) = pref :=
              List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hpref l List.mem_cons_self x hx))
            have h2 : us.filter (fun x ↦ decide ((r l).speed < (r x).speed)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx; simp only [decide_eq_true_eq, not_lt]
              exact le_trans (hu_ge_us x hx) hle
            simp [h1, h2, hlt]
          have hih := ih ((u :: us).length + ls.length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            hsortR hsortL_c.2 (fun l' hl' x hx ↦ hpref l' (List.mem_cons_of_mem _ hl') x hx) rfl
          by_cases hc : (bpeScan r pref T).1 ≤ 0 ∨
              (-(r l).pos + (bpeScan r pref T).1) / (r l).speed ≤ (bpeScan r pref T).2
          · simp only [hlt, hc, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, true_iff]
            exact ⟨l, List.mem_cons_self, by rw [hfilt_l]; exact hc⟩
          · simp only [hlt, hc, ↓reduceIte, TimeM.ret_bind, hih]
            constructor
            · rintro ⟨l', hl', hok⟩; exact ⟨l', List.mem_cons_of_mem _ hl', hok⟩
            · rintro ⟨l', hl', hok⟩
              rcases List.mem_cons.mp hl' with rfl | hl''
              · rw [hfilt_l] at hok; exact False.elim (hc hok)
              · exact ⟨l', hl'', hok⟩

/-- Exact iff characterization of `mergeCaseBM` from initial state `(1, T)`. -/
theorem mergeCaseBM_iff {n : ℕ} {r : Fin n → Robot} {T : ℝ} {rWo lLe : List (Fin n)}
    (hsortR : rWo.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hsortL : lLe.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed)) :
    (mergeCaseBM r rWo lLe (1, T)).ret = true ↔
      ∃ l ∈ lLe,
        let st := bpeScan r (rWo.filter (fun u ↦ decide ((r l).speed < (r u).speed))) T
        st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2 := by
  simpa [bpeScan_nil] using
    mergeCaseBM_aux (r := r) (T := T) (pref := []) hsortR hsortL (fun _ _ _ h ↦ nomatch h)

/-- Helper loop over `ws ⊆ rDesc`: fills the return-deadline table `tRetArr` and per-`w` backward
target table `tgtArr` (excluding `chainArr w`), while testing Disjoint Case B for each `w`. -/
noncomputable def prepRLoopM {n : ℕ} (r : Fin n → Robot) (rDesc lDesc : List (Fin n))
    (chainArr : Fin n → List ℕ) (T : ℝ) :
    List (Fin n) → Bool → (Fin n → Option ℝ) → (Fin n → Fin n → ℝ × ℝ) →
      TimeM ℕ (Bool × (Fin n → Option ℝ) × (Fin n → Fin n → ℝ × ℝ))
  | [], found, tRetArr, tgtArr => pure (found, tRetArr, tgtArr)
  | w :: ws, found, tRetArr, tgtArr =>
    TimeM.tick (lDesc.length + rDesc.length + 1) >>= fun _ ↦
    let lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
    bpeTargetsM (reflectRobots r) lFast T >>= fun resN ↦
    let tRetOpt : Option ℝ :=
      if resN.1.1 ≤ 0 then none else some (resN.1.2 - resN.1.1 / (r w).speed)
    let rWo := rDesc.filter (fun u ↦ decide (u ≠ w))
    bpeTargetsM r rWo T >>= fun resR ↦
    fillBoolM (chainArr w) (fun _ ↦ false) >>= fun skipW ↦
    bpeTargetsMaskedM r rWo skipW T >>= fun resNoA ↦
    fillTableM resNoA.2 (fun _ ↦ (1, T)) >>= fun tgtArrW ↦
    let wCanNeg : Bool := match tRetOpt with
      | none => true
      | some tr => decide ((r w).pos / (r w).speed ≤ tr)
    let lLe := lDesc.filter (fun l ↦ decide ((r l).speed ≤ (r w).speed))
    (if wCanNeg then
      if resR.1.1 ≤ 0 then pure true else mergeCaseBM r rWo lLe (1, T)
     else pure false) >>= fun caseB ↦
    let tRetArr' := fun j ↦ if j = w then tRetOpt else tRetArr j
    let tgtArr' := fun j ↦ if j = w then tgtArrW else tgtArr j
    prepRLoopM r rDesc lDesc chainArr T ws (found || caseB) tRetArr' tgtArr'

/-- Helper loop checking a fixed `w ∈ lDesc` against all `z ∈ rDesc`. -/
noncomputable def checkLAgainstRM {n : ℕ} (r : Fin n → Robot) (tW vw : ℝ) (tRetOpt : Option ℝ)
    (targetsAllR : Fin n → ℝ × ℝ) (T : ℝ) : List (Fin n) → TimeM ℕ Bool
  | [] => pure false
  | z :: zs =>
    TimeM.tick 1 >>= fun _ ↦
    if canWHandToZOpt tW 0 vw tRetOpt (r z).pos (r z).speed
        (targetsAllR z).1 (targetsAllR z).2 T then pure true
    else checkLAgainstRM r tW vw tRetOpt targetsAllR T zs

/-- Step 4: check all `w ∈ lDesc` as shared robot (entering `[0, 1]` directly at `(-p_w/v_w, 0)`).
-/
noncomputable def checkLLoopM {n : ℕ} (r : Fin n → Robot) (rDesc lDesc : List (Fin n))
    (targetsAllR : Fin n → ℝ × ℝ) (T : ℝ) : List (Fin n) → TimeM ℕ Bool
  | [] => pure false
  | w :: ws =>
    TimeM.tick (lDesc.length + 1) >>= fun _ ↦
    let lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
    bpeTargetsM (reflectRobots r) lFast T >>= fun resN ↦
    let tRetOpt : Option ℝ :=
      if resN.1.1 ≤ 0 then none else some (resN.1.2 - resN.1.1 / (r w).speed)
    let tW := -(r w).pos / (r w).speed
    if canWDeliverToOneOpt tW 0 (r w).speed tRetOpt T then pure true
    else
      checkLAgainstRM r tW (r w).speed tRetOpt targetsAllR T rDesc >>= fun hit ↦
      if hit then pure true else checkLLoopM r rDesc lDesc targetsAllR T ws

/-- Helper loop checking all `(w, (tW, mW))` returned by `hbFrontStackM` for a fixed `zOpt`. -/
noncomputable def checkWStartsM {n : ℕ} (r : Fin n → Robot) (zOpt : Option (Fin n))
    (tRetArr : Fin n → Option ℝ) (tgtArr : Fin n → Fin n → ℝ × ℝ) (T : ℝ) :
    List (Fin n × ℝ × ℝ) → TimeM ℕ Bool
  | [] => pure false
  | (w, (tW, mW)) :: rest =>
    TimeM.tick 1 >>= fun _ ↦
    let tRetOpt := tRetArr w
    let hit := match zOpt with
      | none => canWDeliverToOneOpt tW mW (r w).speed tRetOpt T
      | some z =>
        canWHandToZOpt tW mW (r w).speed tRetOpt (r z).pos (r z).speed
          (tgtArr w z).1 (tgtArr w z).2 T
    if hit then pure true else checkWStartsM r zOpt tRetArr tgtArr T rest

/-- Step 5: `z`-outer-loop calling `hbFrontStackM` once per `zOpt ∈ none :: rDesc.map some`. -/
noncomputable def checkZLoopM {n : ℕ} (r : Fin n → Robot) (allHB : List (Fin n))
    (tRetArr : Fin n → Option ℝ) (tgtArr : Fin n → Fin n → ℝ × ℝ) (T : ℝ) :
    List (Option (Fin n)) → TimeM ℕ Bool
  | [] => pure false
  | zOpt :: zRest =>
    TimeM.tick (allHB.length + 1) >>= fun _ ↦
    let hbNoZ := match zOpt with
      | none => allHB
      | some z => allHB.filter (fun i ↦ decide (i ≠ z))
    hbFrontStackM r hbNoZ >>= fun wStarts ↦
    checkWStartsM r zOpt tRetArr tgtArr T wStarts >>= fun hit ↦
    if hit then pure true else checkZLoopM r allHB tRetArr tgtArr T zRest

/-- Single-direction `O(n^2)` exact Broadcast decision procedure (assuming the shared robot, if
any, visits `+1` before returning to `-1`). -/
noncomputable def canBroadcastOneDirM {n : ℕ} (r : Fin n → Robot) (T : ℝ) : TimeM ℕ Bool :=
  if T < 0 then pure false
  else
    let allIdx := List.finRange n
    let rList := allIdx.filter (fun i ↦ decide (0 ≤ (r i).pos))
    let lList := allIdx.filter (fun i ↦ decide ((r i).pos < 0))
    TimeM.tick (2 * n + 1) >>= fun _ ↦
    insSortM (speedDesc r) rList >>= fun rDesc ↦
    insSortM (speedDesc r) lList >>= fun lDesc ↦
    insSortM (hbOrder r) allIdx >>= fun allHB ↦
    bpeTargetsM r rDesc T >>= fun resR ↦
    bpeTargetsM (reflectRobots r) lDesc T >>= fun resL ↦
    if resR.1.1 ≤ 0 ∧ resL.1.1 ≤ 0 then pure true
    else
      fillTableM resR.2 (fun _ ↦ (1, T)) >>= fun targetsAllRArr ↦
      hbFrontStackChainsM r allHB >>= fun hbAll ↦
      fillTableM (hbAll.map fun p ↦ (p.1, p.2.2)) (fun _ ↦ []) >>= fun chainArr ↦
      prepRLoopM r rDesc lDesc chainArr T rDesc false (fun _ ↦ none) (fun _ _ ↦ (1, T)) >>=
        fun prepOut ↦
      if prepOut.1 then pure true
      else
        checkLLoopM r rDesc lDesc targetsAllRArr T lDesc >>= fun lHit ↦
        if lHit then pure true
        else checkZLoopM r allHB prepOut.2.1 prepOut.2.2 T (none :: rDesc.map some)

/-- Full bidirectional `O(n^2)` exact Broadcast decision procedure in `TimeM ℕ Bool`. -/
noncomputable def canBroadcastAlg {n : ℕ} (r : Fin n → Robot) (T : ℝ) : TimeM ℕ Bool :=
  canBroadcastOneDirM r T >>= fun b1 ↦
  if b1 then pure true else canBroadcastOneDirM (reflectRobots r) T

/-! ### Part 2: `O(n^2)` Runtime Analysis -/

private theorem prepRLoopM_time {n : ℕ} (r : Fin n → Robot) (rDesc lDesc : List (Fin n))
    (chainArr : Fin n → List ℕ) (B : ℕ) (hch_len : ∀ w, (chainArr w).length ≤ B) (T : ℝ)
    (hr_sort : rDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (ws : List (Fin n)) (found : Bool) (tRetArr : Fin n → Option ℝ)
    (tgtArr : Fin n → Fin n → ℝ × ℝ) :
    (prepRLoopM r rDesc lDesc chainArr T ws found tRetArr tgtArr).time ≤
      ws.length * (5 * rDesc.length + 3 * lDesc.length + B + 1) := by
  induction ws generalizing found tRetArr tgtArr with
  | nil => simp [prepRLoopM]
  | cons w ws ih =>
    unfold prepRLoopM
    simp only [TimeM.time_bind, TimeM.time_tick, bpeTargetsM_time, fillBoolM_time,
      bpeTargetsMaskedM_time, fillTableM_time, List.length_cons]
    have hlf : (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))).length ≤ lDesc.length :=
      List.length_filter_le _ _
    have hll : (lDesc.filter (fun l ↦ decide ((r l).speed ≤ (r w).speed))).length ≤ lDesc.length :=
      List.length_filter_le _ _
    have hrw : (rDesc.filter (fun u ↦ decide (u ≠ w))).length ≤ rDesc.length :=
      List.length_filter_le _ _
    set skipW := (fillBoolM (chainArr w) (fun _ ↦ false)).ret
    have htgts_len :
        (bpeTargetsMaskedM r (rDesc.filter (fun u ↦ decide (u ≠ w))) skipW T).ret.2.length ≤
          rDesc.length := by
      have hspec :=
        (bpeTargetsMaskedM_spec (hr_sort.filter (fun u ↦ decide (u ≠ w))) (skip := skipW)
          (T := T)).2.1
      have h1 : (bpeTargetsMaskedM r (rDesc.filter (fun u ↦ decide (u ≠ w))) skipW T).ret.2.length =
          (rDesc.filter (fun u ↦ decide (u ≠ w))).length := by
        rw [← List.length_map Prod.fst, hspec]
      omega
    have hcaseB : ∀ (b : Bool),
        (if b then
          if (bpeTargetsM r (rDesc.filter (fun u ↦ decide (u ≠ w))) T).ret.1.1 ≤ 0 then pure true
          else mergeCaseBM r (rDesc.filter (fun u ↦ decide (u ≠ w)))
            (lDesc.filter (fun l ↦ decide ((r l).speed ≤ (r w).speed))) (1, T)
         else pure false).time ≤ rDesc.length + lDesc.length := by
      intro b
      cases b with
      | false => simp
      | true =>
        by_cases hx : (bpeTargetsM r (rDesc.filter (fun u ↦ decide (u ≠ w))) T).ret.1.1 ≤ 0
        · simp only [hx, ↓reduceIte, TimeM.time_pure]; omega
        · simp only [hx, ↓reduceIte]
          exact le_trans (mergeCaseBM_time _ _ _ _) (by omega)
    set tRetOpt : Option ℝ :=
      if (bpeTargetsM (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1.1 ≤ 0 then none
      else some ((bpeTargetsM (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1.2 -
        (bpeTargetsM (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1.1 / (r w).speed)
    set wCanNeg : Bool := match tRetOpt with
      | none => true
      | some tr => decide ((r w).pos / (r w).speed ≤ tr)
    set tgtArrW :=
      (fillTableM (bpeTargetsMaskedM r (rDesc.filter (fun u ↦ decide (u ≠ w))) skipW T).ret.2
        (fun _ ↦ (1, T))).ret
    set caseBM : TimeM ℕ Bool :=
      if wCanNeg then
        if (bpeTargetsM r (rDesc.filter (fun u ↦ decide (u ≠ w))) T).ret.1.1 ≤ 0 then pure true
        else mergeCaseBM r (rDesc.filter (fun u ↦ decide (u ≠ w)))
          (lDesc.filter (fun l ↦ decide ((r l).speed ≤ (r w).speed))) (1, T)
      else pure false
    have hcb : caseBM.time ≤ rDesc.length + lDesc.length := hcaseB wCanNeg
    have hcw : (chainArr w).length ≤ B := hch_len w
    have hrec := ih (found || caseBM.ret)
      (fun j ↦ if j = w then tRetOpt else tRetArr j)
      (fun j ↦ if j = w then tgtArrW else tgtArr j)
    nlinarith

private theorem checkLAgainstRM_time {n : ℕ} (r : Fin n → Robot) (tW vw : ℝ)
    (tRetOpt : Option ℝ) (targetsAllR : Fin n → ℝ × ℝ) (T : ℝ) (zs : List (Fin n)) :
    (checkLAgainstRM r tW vw tRetOpt targetsAllR T zs).time ≤ zs.length := by
  induction zs with
  | nil => simp [checkLAgainstRM]
  | cons z zs ih =>
    unfold checkLAgainstRM
    by_cases hc : canWHandToZOpt tW 0 vw tRetOpt (r z).pos (r z).speed
        (targetsAllR z).1 (targetsAllR z).2 T = true
    · simp only [hc, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        List.length_cons]
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
        List.length_cons]
      omega

private theorem checkLLoopM_time {n : ℕ} (r : Fin n → Robot) (rDesc lDesc : List (Fin n))
    (targetsAllR : Fin n → ℝ × ℝ) (T : ℝ) (ws : List (Fin n)) :
    (checkLLoopM r rDesc lDesc targetsAllR T ws).time ≤
      ws.length * (2 * lDesc.length + rDesc.length + 1) := by
  induction ws with
  | nil => simp [checkLLoopM]
  | cons w ws ih =>
    unfold checkLLoopM
    simp only [TimeM.time_bind, TimeM.time_tick, bpeTargetsM_time, List.length_cons]
    have hlf : (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))).length ≤ lDesc.length :=
      List.length_filter_le _ _
    set tRetOpt : Option ℝ :=
      if (bpeTargetsM (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1.1 ≤ 0 then none
      else some ((bpeTargetsM (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1.2 -
        (bpeTargetsM (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1.1 / (r w).speed)
    by_cases hd : canWDeliverToOneOpt (-(r w).pos / (r w).speed) 0 (r w).speed tRetOpt T = true
    · simp only [hd, ↓reduceIte, TimeM.time_pure]
      nlinarith
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
      have h1 := checkLAgainstRM_time r (-(r w).pos / (r w).speed) (r w).speed tRetOpt
        targetsAllR T rDesc
      by_cases hh : (checkLAgainstRM r (-(r w).pos / (r w).speed) (r w).speed tRetOpt
          targetsAllR T rDesc).ret = true
      · simp only [hh, ↓reduceIte, TimeM.time_pure]; nlinarith
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]; nlinarith

private theorem checkWStartsM_time {n : ℕ} (r : Fin n → Robot) (zOpt : Option (Fin n))
    (tRetArr : Fin n → Option ℝ) (tgtArr : Fin n → Fin n → ℝ × ℝ) (T : ℝ)
    (ws : List (Fin n × ℝ × ℝ)) :
    (checkWStartsM r zOpt tRetArr tgtArr T ws).time ≤ ws.length := by
  induction ws with
  | nil => simp [checkWStartsM]
  | cons p rest ih =>
    rcases p with ⟨w, tW, mW⟩
    unfold checkWStartsM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    cases zOpt with
    | none =>
      by_cases hh : canWDeliverToOneOpt tW mW (r w).speed (tRetArr w) T = true
      · simp only [hh, ↓reduceIte, TimeM.time_pure]; omega
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]; omega
    | some z =>
      by_cases hh : canWHandToZOpt tW mW (r w).speed (tRetArr w) (r z).pos (r z).speed
          (tgtArr w z).1 (tgtArr w z).2 T = true
      · simp only [hh, ↓reduceIte, TimeM.time_pure]; omega
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]; omega

private theorem checkZLoopM_time {n : ℕ} (r : Fin n → Robot) (allHB : List (Fin n))
    (hsort : allHB.Pairwise (fun a b ↦ hbOrder r a b = true))
    (tRetArr : Fin n → Option ℝ) (tgtArr : Fin n → Fin n → ℝ × ℝ) (T : ℝ)
    (zList : List (Option (Fin n))) :
    (checkZLoopM r allHB tRetArr tgtArr T zList).time ≤
      zList.length * (5 * allHB.length + 1) := by
  induction zList with
  | nil => simp [checkZLoopM]
  | cons zOpt zRest ih =>
    unfold checkZLoopM
    set hbNoZ := match zOpt with
      | none => allHB
      | some z => allHB.filter (fun i ↦ decide (i ≠ z))
    have hlen_noZ : hbNoZ.length ≤ allHB.length := by
      cases zOpt with
      | none => exact le_rfl
      | some z => exact List.length_filter_le _ _
    have hsort_noZ : hbNoZ.Pairwise (fun a b ↦ hbOrder r a b = true) := by
      cases zOpt with
      | none => exact hsort
      | some z => exact hsort.filter _
    have hhb_t := hbFrontStackM_time r hbNoZ
    have hws_len : (hbFrontStackM r hbNoZ).ret.length ≤ hbNoZ.length := by
      have hm := hbFrontStackM_map_fst hsort_noZ
      have h1 : (hbFrontStackM r hbNoZ).ret.length =
          ((hbFrontStackM r hbNoZ).ret.map Prod.fst).length := (List.length_map _).symm
      rw [h1, hm]
      exact List.length_filter_le _ _
    have hcw_t := checkWStartsM_time r zOpt tRetArr tgtArr T (hbFrontStackM r hbNoZ).ret
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases hh : (checkWStartsM r zOpt tRetArr tgtArr T (hbFrontStackM r hbNoZ).ret).ret = true
    · simp only [hh, ↓reduceIte, TimeM.time_pure]; nlinarith
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]; nlinarith

/-- `canBroadcastOneDirM` runs in `O(n^2)` time (`≤ 25 * (n + 1)^2` ticks). -/
theorem canBroadcastOneDirM_time {n : ℕ} (r : Fin n → Robot) (T : ℝ) :
    (canBroadcastOneDirM r T).time ≤ 25 * (n + 1) * (n + 1) := by
  unfold canBroadcastOneDirM
  by_cases hT : T < 0
  · simp [hT]
  · simp only [hT, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
    set rList := (List.finRange n).filter (fun i ↦ decide (0 ≤ (r i).pos))
    set lList := (List.finRange n).filter (fun i ↦ decide ((r i).pos < 0))
    have hr_len : rList.length ≤ n := by
      simpa [List.length_finRange] using List.length_filter_le (fun i ↦ decide (0 ≤ (r i).pos))
        (List.finRange n)
    have hl_len : lList.length ≤ n := by
      simpa [List.length_finRange] using List.length_filter_le (fun i ↦ decide ((r i).pos < 0))
        (List.finRange n)
    set rDesc := (insSortM (speedDesc r) rList).ret
    set lDesc := (insSortM (speedDesc r) lList).ret
    set allHB := (insSortM (hbOrder r) (List.finRange n)).ret
    have hrD_len : rDesc.length ≤ n := by
      rw [(insSortM_perm (speedDesc r) rList).length_eq]; exact hr_len
    have hlD_len : lDesc.length ≤ n := by
      rw [(insSortM_perm (speedDesc r) lList).length_eq]; exact hl_len
    have hall_len : allHB.length = n := by
      rw [(insSortM_perm (hbOrder r) (List.finRange n)).length_eq, List.length_finRange]
    have hsort_rD : rDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := by
      have hp := insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) rList
      exact hp.imp (fun h ↦ (speedDesc_eq_true r _ _).mp h)
    have hsort_hb : allHB.Pairwise (fun a b ↦ hbOrder r a b = true) :=
      insSortM_pairwise (hbOrder_total r) (hbOrder_trans r) (List.finRange n)
    have hs1 := insSortM_time (speedDesc r) rList
    have hs2 := insSortM_time (speedDesc r) lList
    have hs3 := insSortM_time (hbOrder r) (List.finRange n)
    rw [List.length_finRange] at hs3
    have hb1 := bpeTargetsM_time r rDesc T
    have hb2 := bpeTargetsM_time (reflectRobots r) lDesc T
    have htgts_len : (bpeTargetsM r rDesc T).ret.2.length ≤ n := by
      have hspec := (bpeTargetsM_spec hsort_rD (T := T)).2.1
      have hlen : (bpeTargetsM r rDesc T).ret.2.length = rDesc.length := by
        rw [← List.length_map Prod.fst, hspec]
      omega
    by_cases hA : (bpeTargetsM r rDesc T).ret.1.1 ≤ 0 ∧
        (bpeTargetsM (reflectRobots r) lDesc T).ret.1.1 ≤ 0
    · simp only [hA, and_self, ↓reduceIte, TimeM.time_pure]
      nlinarith
    · simp only [hA, ↓reduceIte, TimeM.time_bind, fillTableM_time, List.length_map]
      have hhbAll_t := hbFrontStackChainsM_time r allHB
      have hhbAll_len : (hbFrontStackChainsM r allHB).ret.length ≤ n := by
        have hm := hbFrontStackChainsM_map_fst hsort_hb
        have h1 : (hbFrontStackChainsM r allHB).ret.length =
            ((hbFrontStackChainsM r allHB).ret.map Prod.fst).length := (List.length_map _).symm
        rw [h1, hm]
        exact le_trans (List.length_filter_le _ _) (le_of_eq hall_len)
      set hbAll := (hbFrontStackChainsM r allHB).ret
      set chainArr := (fillTableM (hbAll.map fun p ↦ (p.1, p.2.2)) (fun _ ↦ [])).ret
      have hch_len : ∀ w : Fin n, (chainArr w).length ≤ n := by
        have hmem_fill : ∀ (l : List (Fin n × List ℕ)) (f : Fin n → List ℕ),
            (∀ p ∈ l, p.2.length ≤ n) → (∀ j, (f j).length ≤ n) →
            ∀ j, ((fillTableM l f).ret j).length ≤ n := by
          intro l
          induction l with
          | nil => intro f _ hf j; exact hf j
          | cons q tl ihl =>
            intro f hl hf j
            rcases q with ⟨i, ch⟩
            simp only [fillTableM, TimeM.ret_bind]
            apply ihl _ (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
            intro k; by_cases hki : k = i
            · simp only [hki, ↓reduceIte]; exact hl (i, ch) List.mem_cons_self
            · simp only [hki, ↓reduceIte]; exact hf k
        refine hmem_fill (hbAll.map fun p ↦ (p.1, p.2.2)) (fun _ ↦ []) ?_ (fun _ ↦ Nat.zero_le n)
        intro p hp
        obtain ⟨⟨w', pt', ch'⟩, hmem', rfl⟩ := List.mem_map.mp hp
        have hsnd := hbFrontStackChainsM_sound hsort_hb hmem'
        have hsub : ∀ k ∈ ch', k ∈ allHB.map Fin.val := fun k hk ↦ by
          obtain ⟨i, hi, rfl⟩ := hsnd.2.2.2.2.2.2.1 k hk
          exact List.mem_map.mpr ⟨i, hi, rfl⟩
        have hle := nodup_length_le_of_subset ch' (allHB.map Fin.val) hsnd.2.2.2.2.2.1 hsub
        simpa [List.length_map, hall_len] using hle
      have hprep := prepRLoopM_time r rDesc lDesc chainArr n hch_len T hsort_rD rDesc false
        (fun _ ↦ none) (fun _ _ ↦ (1, T))
      set targetsAllRArr := (fillTableM (bpeTargetsM r rDesc T).ret.2 (fun _ ↦ (1, T))).ret
      set prepOut :=
        (prepRLoopM r rDesc lDesc chainArr T rDesc false (fun _ ↦ none) (fun _ _ ↦ (1, T))).ret
      by_cases hB : prepOut.1 = true
      · simp only [hB, ↓reduceIte, TimeM.time_pure]; nlinarith
      · simp only [hB, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
        have hL := checkLLoopM_time r rDesc lDesc targetsAllRArr T lDesc
        by_cases hLhit : (checkLLoopM r rDesc lDesc targetsAllRArr T lDesc).ret = true
        · simp only [hLhit, ↓reduceIte, TimeM.time_pure]; nlinarith
        · simp only [hLhit, Bool.false_eq_true, ↓reduceIte]
          have hZ := checkZLoopM_time r allHB hsort_hb prepOut.2.1 prepOut.2.2 T
            (none :: rDesc.map some)
          simp only [List.length_cons, List.length_map, hall_len] at hZ
          nlinarith

/-- `canBroadcastAlg` runs in `O(n^2)` time (`≤ 50 * (n + 1)^2` ticks). -/
theorem canBroadcastAlg_time {n : ℕ} (r : Fin n → Robot) (T : ℝ) :
    (canBroadcastAlg r T).time ≤ 50 * (n + 1) * (n + 1) := by
  unfold canBroadcastAlg
  have h1 := canBroadcastOneDirM_time r T
  have h2 := canBroadcastOneDirM_time (reflectRobots r) T
  by_cases hb : (canBroadcastOneDirM r T).ret = true
  · simp only [hb, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]; nlinarith
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]; nlinarith

/-! ### Part 4: Exact Specification of `canBroadcastOneDirM` and `canBroadcastAlg_sound` -/

private theorem prepRLoopM_spec {n : ℕ} {r : Fin n → Robot} {rDesc lDesc ws : List (Fin n)}
    {chainArr : Fin n → List ℕ} {T : ℝ}
    (hr_sort : rDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hr_nd : rDesc.Nodup) (hws_nd : ws.Nodup)
    (found : Bool) (tRetArr : Fin n → Option ℝ) (tgtArr : Fin n → Fin n → ℝ × ℝ) :
    let out := (prepRLoopM r rDesc lDesc chainArr T ws found tRetArr tgtArr).ret
    (out.1 = true ↔
      found = true ∨
      ∃ w ∈ ws,
        let stN := bpeScan (reflectRobots r)
          (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
        (stN.1 ≤ 0 ∨ (r w).pos / (r w).speed ≤ stN.2 - stN.1 / (r w).speed) ∧
        let rWo := rDesc.filter (fun u ↦ decide (u ≠ w))
        ((bpeScan r rWo T).1 ≤ 0 ∨
          ∃ l ∈ lDesc, (r l).speed ≤ (r w).speed ∧
            let st := bpeScan r (rWo.filter (fun u ↦ decide ((r l).speed < (r u).speed))) T
            st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2)) ∧
    (∀ w ∈ ws,
      out.2.1 w =
        (let stN := bpeScan (reflectRobots r)
          (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
         if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)) ∧
      ∀ z ∈ rDesc, z ≠ w →
        out.2.2 w z = bpeScan r (((rDesc.filter (fun u ↦ decide (u ≠ w))).filter
          (fun u ↦ !decide (u.val ∈ chainArr w))).filter
          (fun u ↦ decide ((r z).speed < (r u).speed))) T) ∧
    (∀ w ∉ ws, out.2.1 w = tRetArr w ∧ out.2.2 w = tgtArr w) := by
  induction ws generalizing found tRetArr tgtArr with
  | nil =>
    simp [prepRLoopM]
  | cons w ws ih =>
    rw [List.nodup_cons] at hws_nd
    set lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
    set lLe := lDesc.filter (fun l ↦ decide ((r l).speed ≤ (r w).speed))
    set rWo := rDesc.filter (fun u ↦ decide (u ≠ w))
    have hlF_sort :
        lFast.Pairwise (fun a b ↦ (reflectRobots r b).speed ≤ (reflectRobots r a).speed) :=
      (hl_sort.filter _).imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
    have hrWo_sort : rWo.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hr_sort.filter _
    have hlLe_sort : lLe.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hl_sort.filter _
    have hbN := bpeTargetsM_spec (r := reflectRobots r) (T := T) hlF_sort
    have hbR := bpeTargetsM_spec (r := r) (T := T) hrWo_sort
    have hmerge := mergeCaseBM_iff (r := r) (T := T) hrWo_sort hlLe_sort
    set stN := bpeScan (reflectRobots r) lFast T
    set tRetOpt : Option ℝ := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
    set skipW := (fillBoolM (chainArr w) (fun _ ↦ false)).ret
    have hskipW_eq : ∀ u : Fin n, (!skipW u.val) = (!decide (u.val ∈ chainArr w)) := fun u ↦ by
      have h := fillBoolM_apply (chainArr w) (fun _ ↦ false) u.val
      simp only [Bool.false_eq_true, or_false] at h
      by_cases hm : u.val ∈ chainArr w
      · have hs : skipW u.val = true := h.mpr hm
        simp [hs, hm]
      · have hs : skipW u.val = false := Bool.eq_false_iff.mpr fun ht ↦ hm (h.mp ht)
        simp [hs, hm]
    have hfilt_skip :
        rWo.filter (fun u ↦ !skipW u.val) = rWo.filter (fun u ↦ !decide (u.val ∈ chainArr w)) := by
      congr 1; funext u; exact hskipW_eq u
    have hbNoA := bpeTargetsMaskedM_spec (r := r) (skip := skipW) (T := T) hrWo_sort
    set tgtArrW := (fillTableM (bpeTargetsMaskedM r rWo skipW T).ret.2 (fun _ ↦ (1, T))).ret
    have htgtW_spec : ∀ z ∈ rDesc, z ≠ w →
        tgtArrW z = bpeScan r ((rWo.filter (fun u ↦ !decide (u.val ∈ chainArr w))).filter
          (fun u ↦ decide ((r z).speed < (r u).speed))) T := by
      intro z hz hzne
      have hz_rWo : z ∈ rWo := List.mem_filter.mpr ⟨hz, decide_eq_true hzne⟩
      have hnd_tgts : ((bpeTargetsMaskedM r rWo skipW T).ret.2.map Prod.fst).Nodup := by
        rw [hbNoA.2.1]; exact hr_nd.filter _
      obtain ⟨p, hp_mem, hp_fst⟩ :=
        List.mem_map.mp (show z ∈ (bpeTargetsMaskedM r rWo skipW T).ret.2.map Prod.fst by
          rw [hbNoA.2.1]; exact hz_rWo)
      have hp_snd := hbNoA.2.2 p hp_mem
      rw [hfilt_skip] at hp_snd
      have hp_eq : p = (z, bpeScan r ((rWo.filter (fun u ↦ !decide (u.val ∈ chainArr w))).filter
          (fun u ↦ decide ((r z).speed < (r u).speed))) T) :=
        Prod.ext hp_fst (hp_fst ▸ hp_snd)
      exact fillTableM_apply hnd_tgts (hp_eq ▸ hp_mem)
    set wCanNeg : Bool := match tRetOpt with
      | none => true
      | some tr => decide ((r w).pos / (r w).speed ≤ tr)
    have hwCanNeg_iff : wCanNeg = true ↔
        stN.1 ≤ 0 ∨ (r w).pos / (r w).speed ≤ stN.2 - stN.1 / (r w).speed := by
      simp only [wCanNeg, tRetOpt]
      by_cases hx : stN.1 ≤ 0
      · simp [hx]
      · simp [hx]
    set caseB : Bool := (if wCanNeg then
      if (bpeTargetsM r rWo T).ret.1.1 ≤ 0 then pure true else mergeCaseBM r rWo lLe (1, T)
      else pure false).ret
    have hcaseB_iff : caseB = true ↔
        (stN.1 ≤ 0 ∨ (r w).pos / (r w).speed ≤ stN.2 - stN.1 / (r w).speed) ∧
        ((bpeScan r rWo T).1 ≤ 0 ∨
          ∃ l ∈ lDesc, (r l).speed ≤ (r w).speed ∧
            let st := bpeScan r (rWo.filter (fun u ↦ decide ((r l).speed < (r u).speed))) T
            st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2) := by
      simp only [caseB, hbR.1]
      cases hw_c : wCanNeg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, false_iff]
        intro h; exact Bool.false_ne_true (hw_c ▸ hwCanNeg_iff.mpr h.1)
      | true =>
        simp only [↓reduceIte, hwCanNeg_iff.mp hw_c, true_and]
        by_cases hx : (bpeScan r rWo T).1 ≤ 0
        · simp [hx]
        · simp only [hx, ↓reduceIte, false_or, hmerge]
          constructor
          · rintro ⟨l, hl, hok⟩
            have hlf := List.mem_filter.mp hl
            exact ⟨l, hlf.1, of_decide_eq_true hlf.2, hok⟩
          · rintro ⟨l, hl, hle, hok⟩
            exact ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true hle⟩, hok⟩
    have hih := ih hws_nd.2 (found || caseB)
      (fun j ↦ if j = w then tRetOpt else tRetArr j)
      (fun j ↦ if j = w then tgtArrW else tgtArr j)
    have hstep_eq :
        (prepRLoopM r rDesc lDesc chainArr T (w :: ws) found tRetArr tgtArr).ret =
        (prepRLoopM r rDesc lDesc chainArr T ws (found || caseB)
          (fun j ↦ if j = w then tRetOpt else tRetArr j)
          (fun j ↦ if j = w then tgtArrW else tgtArr j)).ret := by
      conv_lhs => unfold prepRLoopM
      simp only [TimeM.ret_bind]
      have h1 : (bpeTargetsM (reflectRobots r)
          (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1 = stN := hbN.1
      rw [h1]
    dsimp only
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hih.1, Bool.or_eq_true, hcaseB_iff]
      constructor
      · rintro ((hf | hc) | ⟨w', hw', hok⟩)
        · exact Or.inl hf
        · exact Or.inr ⟨w, List.mem_cons_self, hc⟩
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', hok⟩
      · rintro (hf | ⟨w', hw', hok⟩)
        · exact Or.inl (Or.inl hf)
        · rcases List.mem_cons.mp hw' with rfl | hw''
          · exact Or.inl (Or.inr hok)
          · exact Or.inr ⟨w', hw'', hok⟩
    · intro w' hw'
      rcases List.mem_cons.mp hw' with rfl | hw''
      · have hkeep := hih.2.2 w' hws_nd.1
        refine ⟨by rw [hkeep.1]; simp only [↓reduceIte]; rfl, fun z hz hzne ↦ by
          rw [hkeep.2]; simp only [↓reduceIte]; exact htgtW_spec z hz hzne⟩
      · exact hih.2.1 w' hw''
    · intro w' hnot
      have hne : w' ≠ w := fun heq ↦ hnot (heq ▸ List.mem_cons_self)
      have hnot_ws : w' ∉ ws := fun hm ↦ hnot (List.mem_cons_of_mem _ hm)
      have hkeep := hih.2.2 w' hnot_ws
      rw [hkeep.1, hkeep.2]
      simp only [hne, ↓reduceIte, and_self]

private theorem checkLAgainstRM_iff {n : ℕ} (r : Fin n → Robot) (tW vw : ℝ) (tRetOpt : Option ℝ)
    (targetsAllR : Fin n → ℝ × ℝ) (T : ℝ) (zs : List (Fin n)) :
    (checkLAgainstRM r tW vw tRetOpt targetsAllR T zs).ret = true ↔
      ∃ z ∈ zs,
        canWHandToZOpt tW 0 vw tRetOpt (r z).pos (r z).speed
          (targetsAllR z).1 (targetsAllR z).2 T = true := by
  induction zs with
  | nil => simp [checkLAgainstRM]
  | cons z zs ih =>
    unfold checkLAgainstRM
    by_cases hc : canWHandToZOpt tW 0 vw tRetOpt (r z).pos (r z).speed
        (targetsAllR z).1 (targetsAllR z).2 T = true
    · simp only [hc, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, true_iff]
      exact ⟨z, List.mem_cons_self, hc⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, ih]
      constructor
      · rintro ⟨z', hz', hok⟩; exact ⟨z', List.mem_cons_of_mem _ hz', hok⟩
      · rintro ⟨z', hz', hok⟩
        rcases List.mem_cons.mp hz' with rfl | hz''
        · exact False.elim (hc hok)
        · exact ⟨z', hz'', hok⟩

private theorem checkLLoopM_iff {n : ℕ} {r : Fin n → Robot} {rDesc lDesc ws : List (Fin n)}
    (hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (targetsAllR : Fin n → ℝ × ℝ) (T : ℝ) :
    (checkLLoopM r rDesc lDesc targetsAllR T ws).ret = true ↔
      ∃ w ∈ ws,
        let stN := bpeScan (reflectRobots r)
          (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
        let tRetOpt : Option ℝ := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
        let tW := -(r w).pos / (r w).speed
        canWDeliverToOneOpt tW 0 (r w).speed tRetOpt T = true ∨
        ∃ z ∈ rDesc,
          canWHandToZOpt tW 0 (r w).speed tRetOpt (r z).pos (r z).speed
            (targetsAllR z).1 (targetsAllR z).2 T = true := by
  induction ws with
  | nil => simp [checkLLoopM]
  | cons w ws ih =>
    set lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
    have hlF_sort :
        lFast.Pairwise (fun a b ↦ (reflectRobots r b).speed ≤ (reflectRobots r a).speed) :=
      (hl_sort.filter _).imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
    have hbN : (bpeTargetsM (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T).ret.1 =
        bpeScan (reflectRobots r) lFast T :=
      (bpeTargetsM_spec (r := reflectRobots r) (T := T) hlF_sort).1
    unfold checkLLoopM
    simp only [TimeM.ret_bind]
    rw [hbN]
    set stN := bpeScan (reflectRobots r) lFast T
    set tRetOpt : Option ℝ := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
    set tW := -(r w).pos / (r w).speed
    by_cases hd : canWDeliverToOneOpt tW 0 (r w).speed tRetOpt T = true
    · simp only [hd, ↓reduceIte, TimeM.ret_pure, true_iff]
      exact ⟨w, List.mem_cons_self, Or.inl hd⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      by_cases hh : (checkLAgainstRM r tW (r w).speed tRetOpt targetsAllR T rDesc).ret = true
      · simp only [hh, ↓reduceIte, TimeM.ret_pure, true_iff]
        exact ⟨w, List.mem_cons_self, Or.inr ((checkLAgainstRM_iff _ _ _ _ _ _ _).mp hh)⟩
      · simp only [hh, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨w', hw', hok⟩; exact ⟨w', List.mem_cons_of_mem _ hw', hok⟩
        · rintro ⟨w', hw', hok⟩
          rcases List.mem_cons.mp hw' with rfl | hw''
          · rcases hok with h1 | h2
            · exact False.elim (hd h1)
            · exact False.elim (hh ((checkLAgainstRM_iff _ _ _ _ _ _ _).mpr h2))
          · exact ⟨w', hw'', hok⟩

private theorem checkWStartsM_iff {n : ℕ} (r : Fin n → Robot) (zOpt : Option (Fin n))
    (tRetArr : Fin n → Option ℝ) (tgtArr : Fin n → Fin n → ℝ × ℝ) (T : ℝ)
    (ws : List (Fin n × ℝ × ℝ)) :
    (checkWStartsM r zOpt tRetArr tgtArr T ws).ret = true ↔
      ∃ w tW mW, (w, (tW, mW)) ∈ ws ∧
        (match zOpt with
        | none => canWDeliverToOneOpt tW mW (r w).speed (tRetArr w) T = true
        | some z =>
          canWHandToZOpt tW mW (r w).speed (tRetArr w) (r z).pos (r z).speed
            (tgtArr w z).1 (tgtArr w z).2 T = true) := by
  induction ws with
  | nil => simp [checkWStartsM]
  | cons p rest ih =>
    rcases p with ⟨w, tW, mW⟩
    unfold checkWStartsM
    simp only [TimeM.ret_bind]
    cases zOpt with
    | none =>
      by_cases hh : canWDeliverToOneOpt tW mW (r w).speed (tRetArr w) T = true
      · simp only [hh, ↓reduceIte, TimeM.ret_pure, true_iff]
        exact ⟨w, tW, mW, List.mem_cons_self, hh⟩
      · simp only [hh, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨w', tW', mW', hm, hok⟩
          exact ⟨w', tW', mW', List.mem_cons_of_mem _ hm, hok⟩
        · rintro ⟨w', tW', mW', hm, hok⟩
          rcases List.mem_cons.mp hm with heq | hm'
          · cases heq; exact False.elim (hh hok)
          · exact ⟨w', tW', mW', hm', hok⟩
    | some z =>
      by_cases hh : canWHandToZOpt tW mW (r w).speed (tRetArr w) (r z).pos (r z).speed
          (tgtArr w z).1 (tgtArr w z).2 T = true
      · simp only [hh, ↓reduceIte, TimeM.ret_pure, true_iff]
        exact ⟨w, tW, mW, List.mem_cons_self, hh⟩
      · simp only [hh, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨w', tW', mW', hm, hok⟩
          exact ⟨w', tW', mW', List.mem_cons_of_mem _ hm, hok⟩
        · rintro ⟨w', tW', mW', hm, hok⟩
          rcases List.mem_cons.mp hm with heq | hm'
          · cases heq; exact False.elim (hh hok)
          · exact ⟨w', tW', mW', hm', hok⟩

private theorem checkZLoopM_iff {n : ℕ} (r : Fin n → Robot) (allHB : List (Fin n))
    (tRetArr : Fin n → Option ℝ) (tgtArr : Fin n → Fin n → ℝ × ℝ) (T : ℝ)
    (zList : List (Option (Fin n))) :
    (checkZLoopM r allHB tRetArr tgtArr T zList).ret = true ↔
      ∃ zOpt ∈ zList,
        let hbNoZ := match zOpt with
          | none => allHB
          | some z => allHB.filter (fun i ↦ decide (i ≠ z))
        ∃ w tW mW, (w, (tW, mW)) ∈ (hbFrontStackM r hbNoZ).ret ∧
          (match zOpt with
          | none => canWDeliverToOneOpt tW mW (r w).speed (tRetArr w) T = true
          | some z =>
            canWHandToZOpt tW mW (r w).speed (tRetArr w) (r z).pos (r z).speed
              (tgtArr w z).1 (tgtArr w z).2 T = true) := by
  induction zList with
  | nil => simp [checkZLoopM]
  | cons zOpt zRest ih =>
    unfold checkZLoopM
    simp only [TimeM.ret_bind]
    set hbNoZ := match zOpt with
      | none => allHB
      | some z => allHB.filter (fun i ↦ decide (i ≠ z))
    by_cases hh : (checkWStartsM r zOpt tRetArr tgtArr T (hbFrontStackM r hbNoZ).ret).ret = true
    · simp only [hh, ↓reduceIte, TimeM.ret_pure, true_iff]
      exact ⟨zOpt, List.mem_cons_self, (checkWStartsM_iff _ _ _ _ _ _).mp hh⟩
    · simp only [hh, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨z', hz', hok⟩; exact ⟨z', List.mem_cons_of_mem _ hz', hok⟩
      · rintro ⟨z', hz', hok⟩
        rcases List.mem_cons.mp hz' with rfl | hz''
        · exact False.elim (hh ((checkWStartsM_iff _ _ _ _ _ _).mpr hok))
        · exact ⟨z', hz'', hok⟩

/-- Exact logical characterization of `(canBroadcastOneDirM r T).ret = true`, cleanly decoupling
the `TimeM` execution from both soundness and completeness proofs. -/
theorem canBroadcastOneDirM_ret_iff {n : ℕ} (r : Fin n → Robot) (T : ℝ) :
    (canBroadcastOneDirM r T).ret = true ↔
      0 ≤ T ∧
      let rDesc := (insSortM (speedDesc r)
        ((List.finRange n).filter (fun i ↦ decide (0 ≤ (r i).pos)))).ret
      let lDesc := (insSortM (speedDesc r)
        ((List.finRange n).filter (fun i ↦ decide ((r i).pos < 0)))).ret
      let allHB := (insSortM (hbOrder r) (List.finRange n)).ret
      (((bpeScan r rDesc T).1 ≤ 0 ∧ (bpeScan (reflectRobots r) lDesc T).1 ≤ 0) ∨
       (∃ w ∈ rDesc,
         let stN := bpeScan (reflectRobots r)
           (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
         (stN.1 ≤ 0 ∨ (r w).pos / (r w).speed ≤ stN.2 - stN.1 / (r w).speed) ∧
         let rWo := rDesc.filter (fun u ↦ decide (u ≠ w))
         ((bpeScan r rWo T).1 ≤ 0 ∨
           ∃ l ∈ lDesc, (r l).speed ≤ (r w).speed ∧
             let st := bpeScan r (rWo.filter (fun u ↦ decide ((r l).speed < (r u).speed))) T
             st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2)) ∨
       (∃ w ∈ lDesc,
         let stN := bpeScan (reflectRobots r)
           (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
         let tRetOpt := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
         let tW := -(r w).pos / (r w).speed
         canWDeliverToOneOpt tW 0 (r w).speed tRetOpt T = true ∨
         ∃ z ∈ rDesc,
           let stZ := bpeScan r (rDesc.filter (fun u ↦ decide ((r z).speed < (r u).speed))) T
           canWHandToZOpt tW 0 (r w).speed tRetOpt (r z).pos (r z).speed stZ.1 stZ.2 T = true) ∨
       (∃ zOpt ∈ none :: rDesc.map some,
         let hbNoZ := match zOpt with
           | none => allHB
           | some z => allHB.filter (fun i ↦ decide (i ≠ z))
         ∃ w tW mW, (w, (tW, mW)) ∈ (hbFrontStackM r hbNoZ).ret ∧
           let stN := bpeScan (reflectRobots r)
             (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
           let tRetOpt := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
           match zOpt with
           | none => canWDeliverToOneOpt tW mW (r w).speed tRetOpt T = true
           | some z =>
             let chW := (fillTableM ((hbFrontStackChainsM r allHB).ret.map
               fun p ↦ (p.1, p.2.2)) (fun _ ↦ [])).ret w
             let rWo := (rDesc.filter (fun u ↦ decide (u ≠ w))).filter
               (fun u ↦ !decide (u.val ∈ chW))
             let stZ := bpeScan r (rWo.filter (fun u ↦ decide ((r z).speed < (r u).speed))) T
             canWHandToZOpt tW mW (r w).speed tRetOpt (r z).pos (r z).speed
               stZ.1 stZ.2 T = true)) := by
  unfold canBroadcastOneDirM
  by_cases hT : T < 0
  · simp [hT, not_le.mpr hT]
  · have hT0 : 0 ≤ T := not_lt.mp hT
    simp only [hT, ↓reduceIte, hT0, true_and, TimeM.ret_bind]
    set rList := (List.finRange n).filter (fun i ↦ decide (0 ≤ (r i).pos))
    set lList := (List.finRange n).filter (fun i ↦ decide ((r i).pos < 0))
    set rDesc := (insSortM (speedDesc r) rList).ret
    set lDesc := (insSortM (speedDesc r) lList).ret
    set allHB := (insSortM (hbOrder r) (List.finRange n)).ret
    have hr_perm : rDesc.Perm rList := insSortM_perm _ _
    have hl_perm : lDesc.Perm lList := insSortM_perm _ _
    have hall_perm : allHB.Perm (List.finRange n) := insSortM_perm _ _
    have hr_nd : rDesc.Nodup := hr_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
    have hr_sort : rDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
      (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) rList).imp
        (fun h ↦ (speedDesc_eq_true r _ _).mp h)
    have hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
      (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) lList).imp
        (fun h ↦ (speedDesc_eq_true r _ _).mp h)
    have hl_sort_ref :
        lDesc.Pairwise (fun a b ↦ (reflectRobots r b).speed ≤ (reflectRobots r a).speed) :=
      hl_sort.imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
    have hsort_hb : allHB.Pairwise (fun a b ↦ hbOrder r a b = true) :=
      insSortM_pairwise (hbOrder_total r) (hbOrder_trans r) (List.finRange n)
    have hbR := bpeTargetsM_spec (r := r) (T := T) hr_sort
    have hbL := bpeTargetsM_spec (r := reflectRobots r) (T := T) hl_sort_ref
    have hbR1 : (bpeTargetsM r rDesc T).ret.1 = bpeScan r rDesc T := hbR.1
    have hbL1 : (bpeTargetsM (reflectRobots r) lDesc T).ret.1 =
        bpeScan (reflectRobots r) lDesc T := hbL.1
    rw [hbR1, hbL1]
    by_cases hA : (bpeScan r rDesc T).1 ≤ 0 ∧ (bpeScan (reflectRobots r) lDesc T).1 ≤ 0
    · simp only [hA, and_self, ↓reduceIte, TimeM.ret_pure, true_or]
    · simp only [hA, ↓reduceIte, false_or, TimeM.ret_bind]
      set targetsAllRArr := (fillTableM (bpeTargetsM r rDesc T).ret.2 (fun _ ↦ (1, T))).ret
      have htgtsAll : ∀ z ∈ rDesc,
          targetsAllRArr z =
            bpeScan r (rDesc.filter (fun u ↦ decide ((r z).speed < (r u).speed))) T := by
        intro z hz
        have hnd_tgts : ((bpeTargetsM r rDesc T).ret.2.map Prod.fst).Nodup := by
          rw [hbR.2.1]; exact hr_nd
        obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.mp (hbR.2.1.symm ▸ hz)
        have hp_snd := hbR.2.2 p hp_mem
        have hp_eq : p =
            (z, bpeScan r (rDesc.filter (fun u ↦ decide ((r z).speed < (r u).speed))) T) :=
          Prod.ext hp_fst (hp_fst ▸ hp_snd)
        exact fillTableM_apply hnd_tgts (hp_eq ▸ hp_mem)
      set chainArr :=
        (fillTableM ((hbFrontStackChainsM r allHB).ret.map fun p ↦ (p.1, p.2.2)) (fun _ ↦ [])).ret
      have hprep := prepRLoopM_spec (r := r) (chainArr := chainArr) (T := T)
        hr_sort hl_sort hr_nd hr_nd false (fun _ ↦ none) (fun _ _ ↦ (1, T))
      set prepOut :=
        (prepRLoopM r rDesc lDesc chainArr T rDesc false (fun _ ↦ none) (fun _ _ ↦ (1, T))).ret
      have hB_iff : prepOut.1 = true ↔
          ∃ w ∈ rDesc,
            let stN := bpeScan (reflectRobots r)
              (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
            (stN.1 ≤ 0 ∨ (r w).pos / (r w).speed ≤ stN.2 - stN.1 / (r w).speed) ∧
            let rWo := rDesc.filter (fun u ↦ decide (u ≠ w))
            ((bpeScan r rWo T).1 ≤ 0 ∨
              ∃ l ∈ lDesc, (r l).speed ≤ (r w).speed ∧
                let st := bpeScan r (rWo.filter (fun u ↦ decide ((r l).speed < (r u).speed))) T
                st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2) := by
        simpa using hprep.1
      by_cases hB : prepOut.1 = true
      · simp only [hB, ↓reduceIte, TimeM.ret_pure, true_iff]
        exact Or.inl (hB_iff.mp hB)
      · have hB_false : ¬∃ w ∈ rDesc,
            let stN := bpeScan (reflectRobots r)
              (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
            (stN.1 ≤ 0 ∨ (r w).pos / (r w).speed ≤ stN.2 - stN.1 / (r w).speed) ∧
            let rWo := rDesc.filter (fun u ↦ decide (u ≠ w))
            ((bpeScan r rWo T).1 ≤ 0 ∨
              ∃ l ∈ lDesc, (r l).speed ≤ (r w).speed ∧
                let st := bpeScan r (rWo.filter (fun u ↦ decide ((r l).speed < (r u).speed))) T
                st.1 ≤ 0 ∨ (-(r l).pos + st.1) / (r l).speed ≤ st.2) :=
          fun h ↦ hB (hB_iff.mpr h)
        simp only [hB, Bool.false_eq_true, ↓reduceIte, hB_false, false_or, TimeM.ret_bind]
        have hL_iff := checkLLoopM_iff (r := r) (rDesc := rDesc) (ws := lDesc) hl_sort
          targetsAllRArr T
        have hL_equiv : (checkLLoopM r rDesc lDesc targetsAllRArr T lDesc).ret = true ↔
            ∃ w ∈ lDesc,
              let stN := bpeScan (reflectRobots r)
                (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
              let tRetOpt := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
              let tW := -(r w).pos / (r w).speed
              canWDeliverToOneOpt tW 0 (r w).speed tRetOpt T = true ∨
              ∃ z ∈ rDesc,
                let stZ := bpeScan r (rDesc.filter (fun u ↦ decide ((r z).speed < (r u).speed))) T
                canWHandToZOpt tW 0 (r w).speed tRetOpt (r z).pos (r z).speed
                  stZ.1 stZ.2 T = true := by
          rw [hL_iff]
          constructor <;> rintro ⟨w, hw, h1 | ⟨z, hz, h2⟩⟩
          · exact ⟨w, hw, Or.inl h1⟩
          · exact ⟨w, hw, Or.inr ⟨z, hz, by rwa [htgtsAll z hz] at h2⟩⟩
          · exact ⟨w, hw, Or.inl h1⟩
          · exact ⟨w, hw, Or.inr ⟨z, hz, by rwa [htgtsAll z hz]⟩⟩
        by_cases hL : (checkLLoopM r rDesc lDesc targetsAllRArr T lDesc).ret = true
        · simp only [hL, ↓reduceIte, TimeM.ret_pure, true_iff]
          exact Or.inl (hL_equiv.mp hL)
        · simp only [hL, Bool.false_eq_true, ↓reduceIte, show ¬_ from fun h ↦ hL (hL_equiv.mpr h),
            false_or]
          rw [checkZLoopM_iff]
          constructor <;> rintro ⟨zOpt, hzOpt, w, tW, mW, hws_mem, hok⟩
          · set hbNoZ := match zOpt with
              | none => allHB
              | some z => allHB.filter (fun i ↦ decide (i ≠ z))
            have hsort_noZ : hbNoZ.Pairwise (fun a b ↦ hbOrder r a b = true) := by
              cases zOpt with | none => exact hsort_hb | some z => exact hsort_hb.filter _
            have hw_snd := hbFrontStackM_sound hsort_noZ hws_mem
            have hw_rDesc : w ∈ rDesc := hr_perm.mem_iff.mpr
              (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw_snd.2.1⟩)
            have hpw := hprep.2.1 w hw_rDesc
            refine ⟨zOpt, hzOpt, w, tW, mW, hws_mem, ?_⟩
            cases zOpt with
            | none => simpa [hpw.1] using hok
            | some z =>
              have hz_rDesc : z ∈ rDesc := by
                rcases List.mem_cons.mp hzOpt with h1 | h2
                · cases h1
                · obtain ⟨z', hz', hEq⟩ := List.mem_map.mp h2
                  exact Option.some.inj hEq ▸ hz'
              have hw_ne_z : w ≠ z := by
                have hf := List.mem_filter.mp hw_snd.1
                exact of_decide_eq_true hf.2
              have htz := hpw.2 z hz_rDesc (Ne.symm hw_ne_z)
              simpa [hpw.1, htz] using hok
          · set hbNoZ := match zOpt with
              | none => allHB
              | some z => allHB.filter (fun i ↦ decide (i ≠ z))
            have hsort_noZ : hbNoZ.Pairwise (fun a b ↦ hbOrder r a b = true) := by
              cases zOpt with | none => exact hsort_hb | some z => exact hsort_hb.filter _
            have hw_snd := hbFrontStackM_sound hsort_noZ hws_mem
            have hw_rDesc : w ∈ rDesc := hr_perm.mem_iff.mpr
              (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw_snd.2.1⟩)
            have hpw := hprep.2.1 w hw_rDesc
            refine ⟨zOpt, hzOpt, w, tW, mW, hws_mem, ?_⟩
            cases zOpt with
            | none => simpa [hpw.1] using hok
            | some z =>
              have hz_rDesc : z ∈ rDesc := by
                rcases List.mem_cons.mp hzOpt with h1 | h2
                · cases h1
                · obtain ⟨z', hz', hEq⟩ := List.mem_map.mp h2
                  exact Option.some.inj hEq ▸ hz'
              have hw_ne_z : w ≠ z := by
                have hf := List.mem_filter.mp hw_snd.1
                exact of_decide_eq_true hf.2
              have htz := hpw.2 z hz_rDesc (Ne.symm hw_ne_z)
              simpa [hpw.1, htz] using hok

/-- Return value characterization of `canBroadcastAlg`. -/
theorem canBroadcastAlg_ret_iff {n : ℕ} (r : Fin n → Robot) (T : ℝ) :
    (canBroadcastAlg r T).ret = true ↔
      (canBroadcastOneDirM r T).ret = true ∨
      (canBroadcastOneDirM (reflectRobots r) T).ret = true := by
  unfold canBroadcastAlg
  by_cases h1 : (canBroadcastOneDirM r T).ret = true <;> simp [h1]

end Papers.arxiv_2105_03545
