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


public import Papers.arxiv_2112_11607.IntervalExchange

import Mathlib.Tactic.Linarith

/-!
# Rauzy–Veech Reduction Invariants

Helper invariants and list-update lemmas (`iet_getD_set_eq`, `iet_getD_set_ne`) for accelerated
Rauzy–Veech reduction of integer interval exchange transformations.
-/

namespace Papers.arxiv_2112_11607

public theorem insertAfter_spec {l : List ℕ} {target x : ℕ} (hmem : target ∈ l) (hnd : l.Nodup) :
    ∃ pre suf : List ℕ, l = pre ++ target :: suf ∧
      insertAfter l target x = pre ++ target :: x :: suf ∧ target ∉ pre := by
  induction l with
  | nil => cases hmem
  | cons h t ih =>
    rw [List.nodup_cons] at hnd
    by_cases heq : h = target
    · subst heq
      exact ⟨[], t, rfl, by simp [insertAfter_cons], by simp⟩
    · have hmem' : target ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl heq
        · exact ht
      obtain ⟨pre, suf, ht_eq, hins_eq, hnot⟩ := ih hmem' hnd.2
      refine ⟨h :: pre, suf, by simp [ht_eq], ?_, by simp [Ne.symm heq, hnot]⟩
      simp only [insertAfter_cons, heq, ↓reduceIte, List.cons_append, hins_eq]

public theorem replaceElem_spec {l : List ℕ} {old new : ℕ} (hmem : old ∈ l) (hnd : l.Nodup) :
    ∃ pre suf : List ℕ, l = pre ++ old :: suf ∧
      replaceElem l old new = pre ++ new :: suf ∧ old ∉ pre := by
  induction l with
  | nil => cases hmem
  | cons h t ih =>
    rw [List.nodup_cons] at hnd
    by_cases heq : h = old
    · subst heq
      exact ⟨[], t, rfl, by simp [replaceElem_cons], by simp⟩
    · have hmem' : old ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl heq
        · exact ht
      obtain ⟨pre, suf, ht_eq, hrep_eq, hnot⟩ := ih hmem' hnd.2
      refine ⟨h :: pre, suf, by simp [ht_eq], ?_, by simp [Ne.symm heq, hnot]⟩
      simp only [replaceElem_cons, heq, ↓reduceIte, List.cons_append, hrep_eq]

public theorem posInOrder_congr {lens₁ lens₂ ord : List ℕ} {j : ℕ}
    (h : ∀ i ∈ ord, i ≠ j → lens₁.getD i 0 = lens₂.getD i 0) :
    posInOrder lens₁ ord j = posInOrder lens₂ ord j := by
  induction ord with
  | nil => rfl
  | cons hd tl ih =>
    simp only [posInOrder_cons]
    split_ifs with heq
    · rfl
    · rw [h hd List.mem_cons_self heq, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

public theorem sum_map_congr {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ l, f i = g i) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, h hd List.mem_cons_self,
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

public theorem prod_map_congr {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ l, f i = g i) :
    (l.map f).prod = (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, h hd List.mem_cons_self,
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

public theorem posInOrder_set_eq_of_mem_before {lens pre suf : List ℕ} {id j v : ℕ}
    (hj : j ∈ pre) (hid : id ∉ pre) :
    posInOrder (lens.set id v) (pre ++ id :: suf) j = posInOrder lens (pre ++ id :: suf) j := by
  rw [posInOrder_append_left hj, posInOrder_append_left hj]
  refine posInOrder_congr fun i hi _ => ?_
  have hne : id ≠ i := fun h => hid (h ▸ hi)
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem posInOrder_set_self {lens pre suf : List ℕ} {id v : ℕ} (hid : id ∉ pre) :
    posInOrder (lens.set id v) (pre ++ id :: suf) id = posInOrder lens (pre ++ id :: suf) id := by
  rw [posInOrder_append_right hid, posInOrder_append_right hid]
  simp only [posInOrder_cons, ↓reduceIte, add_zero]
  refine sum_map_congr fun i hi => ?_
  have hne : id ≠ i := fun h => hid (h ▸ hi)
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem posInOrder_set_after {lens pre suf : List ℕ} {id j v : ℕ}
    (hnd : (pre ++ id :: suf).Nodup) (hj : j ∈ suf) (hlt : id < lens.length) :
    posInOrder (lens.set id v) (pre ++ id :: suf) j + lens.getD id 0 =
      posInOrder lens (pre ++ id :: suf) j + v := by
  have hnd_app := List.nodup_append.mp hnd
  have hnd_cons := List.nodup_cons.mp hnd_app.2.1
  have hj_not_pre : j ∉ pre := fun hm => hnd_app.2.2 j hm j (List.mem_cons_of_mem _ hj) rfl
  have hid_not_pre : id ∉ pre := fun hm => hnd_app.2.2 id hm id List.mem_cons_self rfl
  have hne_id_j : id ≠ j := fun h => hnd_cons.1 (h ▸ hj)
  rw [posInOrder_append_right hj_not_pre, posInOrder_append_right hj_not_pre]
  simp only [posInOrder_cons, hne_id_j, ↓reduceIte]
  have hpre : (pre.map fun i => (lens.set id v).getD i 0).sum =
      (pre.map fun i => lens.getD i 0).sum := by
    refine sum_map_congr fun i hi => ?_
    have hne : id ≠ i := fun h => hid_not_pre (h ▸ hi)
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  have hsuf : posInOrder (lens.set id v) suf j = posInOrder lens suf j := by
    refine posInOrder_congr fun i hi _ => ?_
    have hne : id ≠ i := fun h => hnd_cons.1 (h ▸ hi)
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  have hget : (lens.set id v).getD id 0 = v := by simp [List.getD_eq_getElem?_getD, hlt]
  rw [hpre, hsuf, hget]; omega

public theorem sum_map_set_eq {lens l : List ℕ} {id v : ℕ}
    (hnd : l.Nodup) (hmem : id ∈ l) (hlt : id < lens.length) :
    (l.map fun i => (lens.set id v).getD i 0).sum + lens.getD id 0 =
      (l.map fun i => lens.getD i 0).sum + v := by
  obtain ⟨pre, hl, hnot⟩ := suffixAfter_spec hmem hnd
  set suf := suffixAfter l id
  rw [hl] at hnd ⊢
  have hnd_app := List.nodup_append.mp hnd
  have hnd_cons := List.nodup_cons.mp hnd_app.2.1
  have hpre : (pre.map fun i => (lens.set id v).getD i 0).sum =
      (pre.map fun i => lens.getD i 0).sum := by
    refine sum_map_congr fun i hi => ?_
    have hne : id ≠ i := fun h => hnot (h ▸ hi)
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  have hsuf : (suf.map fun i => (lens.set id v).getD i 0).sum =
      (suf.map fun i => lens.getD i 0).sum := by
    refine sum_map_congr fun i hi => ?_
    have hne : id ≠ i := fun h => hnd_cons.1 (h ▸ hi)
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  have hget : (lens.set id v).getD id 0 = v := by simp [List.getD_eq_getElem?_getD, hlt]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hpre, hsuf, hget]
  omega

public theorem iet_getD_set_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

public theorem iet_getD_set_ne {l : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem iterate_add_mul_fixed {f : ℕ → ℕ} {x w : ℕ} (hfix : f^[w] x = x) :
    ∀ q r, f^[q * w + r] x = f^[r] x := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, Function.iterate_add_apply, hfix, ih]

private theorem iterate_mul_shift {f : ℕ → ℕ} {step w lo hi : ℕ}
    (hstep : ∀ y, lo ≤ y → y < hi → f^[w] y = y + step) :
    ∀ t y, lo ≤ y → (t > 0 → y + (t - 1) * step < hi) → f^[t * w] y = y + t * step := by
  intro t
  induction t with
  | zero => intro y _ _; simp
  | succ t ih =>
    intro y hlo hlast
    rw [Nat.succ_mul, Function.iterate_add_apply]
    have hlt_last : y + t * step < hi := by
      have := hlast (Nat.succ_pos t)
      simpa only [Nat.add_sub_cancel] using this
    have h1 : y < hi := by omega
    rw [hstep y hlo h1]
    cases t with
    | zero => simp
    | succ t' =>
      have hih := ih (y + step) (by omega)
        (fun _ => by rw [Nat.succ_mul] at hlt_last; simpa only [Nat.add_sub_cancel] using
          (show y + step + t' * step < hi by omega))
      rw [hih]; ring

private theorem iterate_mul_sub {f : ℕ → ℕ} {step w lo hi : ℕ}
    (hstep : ∀ y, lo ≤ y → y < hi → f^[w] y = y - step) :
    ∀ t y, lo + t * step ≤ y + step → y < hi →
      (t > 0 → lo + (t - 1) * step ≤ y) → f^[t * w] y = y - t * step := by
  intro t
  induction t with
  | zero => intro y _ _ _; simp
  | succ t ih =>
    intro y hlo hhi hlast
    rw [Nat.succ_mul, Function.iterate_add_apply]
    have hge_last : lo + t * step ≤ y := by
      have := hlast (Nat.succ_pos t)
      simpa only [Nat.add_sub_cancel] using this
    have hlo0 : lo ≤ y := by omega
    rw [hstep y hlo0 hhi]
    cases t with
    | zero => simp
    | succ t' =>
      have hih := ih (y - step)
        (by rw [Nat.succ_mul] at hlo; omega)
        (by omega)
        (fun _ => by rw [Nat.succ_mul] at hge_last; simpa only [Nat.add_sub_cancel] using
          (show lo + t' * step ≤ y - step by omega))
      rw [hih, Nat.sub_sub]; congr 1; ring

/-! ### Stack unwinding and main state invariant -/

/-- Unwinding invariant for the undo stack: any `(x, rem)` strictly inside a single step of `T`
unwinds to `(I₀.eval^[rem] x, 0)` within `[0, I₀.domainSize)`. -/
@[expose] public def StackInv (I₀ : IntIntervalExchange) (T : WeightedIIET)
    (stack : List UndoRec) : Prop :=
  ∀ x rem, x < T.totalLen → rem < T.weightAt x →
    let p := unwindStack stack (x, rem)
    p.1 < I₀.domainSize ∧ p.2 = 0 ∧ p.1 = I₀.eval^[rem] x

/-- Full loop invariant for accelerated Rauzy–Veech induction starting from `(I₀, x₀, n₀)`. -/
@[expose] public def RVInv (I₀ : IntIntervalExchange) (x₀ n₀ : ℕ) (st : RVState) : Prop :=
  Simulates I₀ st.iet ∧
  weightedSum st.iet ≤ I₀.domainSize ∧
  st.iet.lens.length = I₀.lens.length ∧
  st.iet.wts.length = I₀.lens.length ∧
  st.iet.top.length ≤ I₀.lens.length ∧
  st.rem ≤ n₀ ∧
  st.x < st.iet.totalLen ∧
  (st.done = true → st.rem < st.iet.weightAt st.x) ∧
  StackInv I₀ st.iet st.stack ∧
  I₀.eval^[st.rem] st.x = I₀.eval^[n₀] x₀

public theorem stackInv_cons {I₀ : IntIntervalExchange} {T T' : WeightedIIET}
    {stack : List UndoRec} {rec_ : UndoRec}
    (hS : StackInv I₀ T stack)
    (hstep : ∀ x rem, x < T'.totalLen → rem < T'.weightAt x →
      let p := applyUndo (x, rem) rec_
      p.1 < T.totalLen ∧ p.2 < T.weightAt p.1 ∧ I₀.eval^[p.2] p.1 = I₀.eval^[rem] x) :
    StackInv I₀ T' (rec_ :: stack) := by
  intro x rem hx hrem
  simp only [unwindStack_def, List.foldl_cons]
  have hp := hstep x rem hx hrem
  have hs := hS (applyUndo (x, rem) rec_).1 (applyUndo (x, rem) rec_).2 hp.1 hp.2.1
  exact ⟨hs.1, hs.2.1, hs.2.2.trans hp.2.2⟩

public theorem rvInv_init (I₀ : IntIntervalExchange) (hV : I₀.Valid) (x₀ n₀ : ℕ)
    (hx₀ : x₀ < I₀.domainSize) :
    RVInv I₀ x₀ n₀ { iet := I₀.toWeighted, x := x₀, rem := n₀, done := false, stack := [] } := by
  have htw : I₀.toWeighted.Valid := I₀.toWeighted_valid hV
  have htot : I₀.toWeighted.totalLen = I₀.domainSize := I₀.toWeighted_totalLen
  have hsim : Simulates I₀ I₀.toWeighted := by
    refine ⟨htw, le_of_eq htot, fun y hy => ?_⟩
    rw [htot] at hy
    rw [I₀.toWeighted_weightAt hy]
    rfl
  have hwsum : weightedSum I₀.toWeighted ≤ I₀.domainSize := by
    have hmap : (List.range I₀.lens.length).map
        (fun i => I₀.lens.getD i 0 * (List.replicate I₀.lens.length 1).getD i 0) = I₀.lens := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp [List.getD_eq_getElem?_getD, hj₂]
    dsimp only [weightedSum_def, IntIntervalExchange.toWeighted_def,
      IntIntervalExchange.domainSize_def]
    rw [hmap]
  have hstack : StackInv I₀ I₀.toWeighted [] := by
    intro x rem hx hrem
    rw [htot] at hx
    rw [I₀.toWeighted_weightAt hx] at hrem
    have h0 : rem = 0 := by omega
    subst h0
    exact ⟨hx, rfl, rfl⟩
  exact ⟨hsim, hwsum, rfl, by simp [IntIntervalExchange.toWeighted_def],
    by simp [IntIntervalExchange.toWeighted_def], le_rfl, by rw [htot]; exact hx₀,
    (fun h => by cases h), hstack, rfl⟩

/-! ### Helper for `find?` over disjoint intervals in `applyUndo` -/

private theorem find?_disjoint_eq_some {α : Type*} {l : List α}
    {start len : α → ℕ} {x : ℕ} {e : α}
    (he : e ∈ l) (hlo : start e ≤ x) (hhi : x < start e + len e)
    (hdisj : ∀ e' ∈ l, start e' ≤ x → x < start e' + len e' → e' = e) :
    l.find? (fun u => decide (start u ≤ x ∧ x < start u + len u)) = some e := by
  induction l with
  | nil => cases he
  | cons h t ih =>
    simp only [List.find?]
    by_cases hp : start h ≤ x ∧ x < start h + len h
    · have hhe : h = e := hdisj h List.mem_cons_self hp.1 hp.2
      subst hhe; simp [hp.1, hp.2]
    · simp only [decide_eq_false hp]
      have he' : e ∈ t := by
        rcases List.mem_cons.mp he with rfl | ht
        · exact absurd ⟨hlo, hhi⟩ hp
        · exact ht
      exact ih he' (fun e' he'm => hdisj e' (List.mem_cons_of_mem _ he'm))

private theorem find?_disjoint_eq_none {α : Type*} {l : List α}
    {start len : α → ℕ} {x : ℕ}
    (hnone : ∀ e ∈ l, ¬ (start e ≤ x ∧ x < start e + len e)) :
    l.find? (fun u => decide (start u ≤ x ∧ x < start u + len u)) = none := by
  rw [List.find?_eq_none]
  intro e he
  simp [hnone e he]

/-! ### Preservation of `RVInv` across all six cases of `rvStep` -/

public theorem rvStep_case_same {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (hdone : st.done = false)
    {aId : ℕ} (htop : st.iet.top.getLast? = some aId) (hbot : st.iet.bot.getLast? = some aId) :
    RVInv I₀ x₀ n₀ (rvStep st) := by
  rcases hinv with ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt, _, hstack,
    hiter⟩
  set T := st.iet
  set M := T.totalLen
  set a := T.lens.getD aId 0
  set wA := T.wts.getD aId 1
  have ha_mem : aId ∈ T.top := List.mem_of_getLast? htop
  have ha_prop := hV.2.2 aId ha_mem
  have htop_last := posInOrder_last (lens := T.lens) htop hV.1
  have hbot_last := posInOrder_last (lens := T.lens) hbot (hV.2.1.nodup_iff.mpr hV.1)
  have hsum_eq : (T.bot.map fun i => T.lens.getD i 0).sum = M := sum_map_perm hV.2.1 _
  have htp_a : T.topPos aId = M - a := by
    dsimp [WeightedIIET.topPos_def, M, WeightedIIET.totalLen_def]; omega
  have hbp_a : T.botPos aId = M - a := by dsimp [WeightedIIET.botPos_def]; omega
  have hrv : rvStep st =
      if st.x ≥ M - a then { st with rem := st.rem % wA, done := true }
      else { st with iet := { T with top := dropLast T.top, bot := dropLast T.bot } } := by
    simp [rvStep_def, hdone, htop, hbot, T, M, a, wA]
  rw [hrv]
  split_ifs with hge
  · -- Fixed interval: `T.eval st.x = st.x`, so `st.rem % wA` suffices
    have heval := T.eval_eq_of_mem hV (x := st.x) ha_mem (by rw [htp_a]; omega)
      (by rw [htp_a]; dsimp only [a, M] at *; omega)
    have hfix : I₀.eval^[wA] st.x = st.x := by
      have h1 := hsim st.x hx_lt
      rw [heval.1, heval.2, htp_a, hbp_a] at h1
      have : st.x - (M - a) + (M - a) = st.x := by omega
      rwa [this] at h1
    have hwA_pos : 0 < wA := by
      dsimp only [wA]; rw [getD_one_eq_getD_zero ha_prop.2.1]; exact ha_prop.2.2.2
    refine ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le,
      le_trans (Nat.mod_le _ _) hrem_le, hx_lt, ?_, hstack, ?_⟩
    · intro _; dsimp only; rw [heval.2]; exact Nat.mod_lt _ hwA_pos
    · have hdiv := (Nat.div_add_mod st.rem wA).symm
      rw [← hiter]
      conv_rhs => rw [hdiv, Nat.mul_comm wA, iterate_add_mul_fixed hfix]
  · -- Drop `aId` from both `top` and `bot`
    set T' : WeightedIIET := { T with top := dropLast T.top, bot := dropLast T.bot }
    have htop_eq := eq_dropLast_append_getLast htop
    have hbot_eq := eq_dropLast_append_getLast hbot
    have hnd_top' : T'.top.Nodup := by
      have h := hV.1; rw [htop_eq] at h; exact (List.nodup_append.mp h).1
    have hperm' : T'.bot.Perm T'.top := by
      have hp := hV.2.1
      rw [htop_eq, hbot_eq] at hp
      exact (List.perm_append_right_iff [aId]).mp hp
    have hsub_top : ∀ i ∈ T'.top, i ∈ T.top := fun i hi => by
      rw [htop_eq]; exact List.mem_append_left _ hi
    have hV' : T'.Valid := ⟨hnd_top', hperm', fun i hi => hV.2.2 i (hsub_top i hi)⟩
    have htot' : T'.totalLen = M - a := by
      dsimp only [T', M, WeightedIIET.totalLen_def]
      conv_rhs => rw [htop_eq]
      simp [List.map_append, List.sum_append, a]
    have hx_lt' : st.x < T'.totalLen := by omega
    have htp' : ∀ j ∈ T'.top, T'.topPos j = T.topPos j := fun j hj => by
      dsimp only [WeightedIIET.topPos_def, T']
      conv_rhs => rw [htop_eq]
      exact (posInOrder_append_left hj).symm
    have hbp' : ∀ j ∈ T'.top, T'.botPos j = T.botPos j := fun j hj => by
      dsimp only [WeightedIIET.botPos_def, T']
      conv_rhs => rw [hbot_eq]
      exact (posInOrder_append_left (hperm'.mem_iff.mpr hj)).symm
    have heval_eq : ∀ y < T'.totalLen, T'.eval y = T.eval y ∧ T'.weightAt y = T.weightAt y := by
      intro y hy
      have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hnd_top'
      set j := (findIntervalAux T'.lens T'.top y 0).1
      have hj : j ∈ T'.top := hsp.1
      have hlo : T'.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
      have hhi : y < T'.topPos j + T'.lens.getD j 0 := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
      have h1 := T'.eval_eq_of_mem hV' (x := y) hj hlo hhi
      have h2 := T.eval_eq_of_mem hV (x := y) (hsub_top j hj) (by rw [← htp' j hj]; exact hlo)
        (by rw [← htp' j hj]; exact hhi)
      rw [h1.1, h1.2, h2.1, h2.2, htp' j hj, hbp' j hj]
      exact ⟨rfl, rfl⟩
    have hsim' : Simulates I₀ T' := ⟨hV', by omega, fun y hy => by
      rw [(heval_eq y hy).1, (heval_eq y hy).2]
      exact hsim y (by omega)⟩
    have hwsum' : weightedSum T' ≤ I₀.domainSize := by
      have : weightedSum T' ≤ weightedSum T := by
        dsimp only [weightedSum_def, T']
        conv_rhs => rw [htop_eq]
        simp [List.map_append, List.sum_append]
      omega
    have htop_le' : T'.top.length ≤ I₀.lens.length := by
      have : (dropLast T.top).length ≤ T.top.length := by
        conv_rhs => rw [htop_eq]; simp
        omega
      change (dropLast T.top).length ≤ I₀.lens.length
      omega
    have hstack' : StackInv I₀ T' st.stack := fun x rem hx hrem => by
      rw [(heval_eq x hx).2] at hrem
      exact hstack x rem (by omega) hrem
    exact ⟨hsim', hwsum', hlenL, hlenW, htop_le', hrem_le, hx_lt',
      (fun h => by dsimp only at h; rw [hdone] at h; cases h), hstack', hiter⟩

public theorem rvStep_case_topAcc {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (hdone : st.done = false)
    {aId bId : ℕ} (htop : st.iet.top.getLast? = some aId) (hbot : st.iet.bot.getLast? = some bId)
    (hne : aId ≠ bId)
    (hcond : st.iet.lens.getD aId 0 >
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum > 0) :
    RVInv I₀ x₀ n₀ (rvStep st) := by
  rcases hinv with ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt, _, hstack,
    hiter⟩
  set T := st.iet
  set M := T.totalLen
  set a := T.lens.getD aId 0
  set wA := T.wts.getD aId 1
  set B := suffixAfter T.bot aId
  set S := (B.map fun i => T.lens.getD i 0).sum
  set q := (a - 1) / S
  set Mnew := M - q * S
  have ha_mem : aId ∈ T.top := List.mem_of_getLast? htop
  have ha_mem_bot : aId ∈ T.bot := hV.2.1.mem_iff.mpr ha_mem
  have ha_prop := hV.2.2 aId ha_mem
  have hnd_bot : T.bot.Nodup := hV.2.1.nodup_iff.mpr hV.1
  obtain ⟨preB, hbot_eq, ha_not_preB⟩ := suffixAfter_spec ha_mem_bot hnd_bot
  have hnd_bot_app := List.nodup_append.mp (hbot_eq ▸ hnd_bot)
  have hnd_bot_cons := List.nodup_cons.mp hnd_bot_app.2.1
  have hnd_B : B.Nodup := hnd_bot_cons.2
  have ha_not_B : aId ∉ B := hnd_bot_cons.1
  have hB_sub_top : ∀ j ∈ B, j ∈ T.top := fun j hj =>
    hV.2.1.mem_iff.mp (by rw [hbot_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  have htop_last := posInOrder_last (lens := T.lens) htop hV.1
  have htp_a : T.topPos aId = M - a := by
    dsimp [WeightedIIET.topPos_def, M, WeightedIIET.totalLen_def]; omega
  have hbot_suf := posInOrder_add_len_add_suffix (lens := T.lens) ha_mem_bot hnd_bot
  have hsum_bot : (T.bot.map fun i => T.lens.getD i 0).sum = M := sum_map_perm hV.2.1 _
  have hbp_a : T.botPos aId = M - S - a := by
    dsimp only [WeightedIIET.botPos_def, S, B, a] at *; omega
  have haS_le_M : a + S ≤ M := by
    dsimp only [WeightedIIET.botPos_def, S, B, a] at hbot_suf hsum_bot ⊢; omega
  have hcond' : a > S ∧ S > 0 := hcond
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hcond'.2
  have hqS_lt_a : q * S < a := by
    have hdm : q * S ≤ a - 1 := Nat.div_mul_le_self (a - 1) S
    omega
  have ha_le_M : a ≤ M := by dsimp only [a, M] at *; omega
  have hqS_le_M : q * S ≤ M := by omega
  have hwA_pos : 0 < wA := by
    dsimp only [wA]; rw [getD_one_eq_getD_zero ha_prop.2.1]; exact ha_prop.2.2.2
  -- On `[M - a, M)`, `T` shifts down by `S` in `wA` steps
  have hshift_a : ∀ y, M - a ≤ y → y < M → I₀.eval^[wA] y = y - S := by
    intro y hlo hhi
    have hev := T.eval_eq_of_mem hV (x := y) ha_mem (by rw [htp_a]; omega)
      (by rw [htp_a]; dsimp only [a, M] at *; omega)
    have h1 := hsim y hhi
    rw [hev.1, hev.2, htp_a, hbp_a] at h1
    rw [h1]; omega
  -- Unfold `rvStep`
  have hrv : rvStep st =
      let (x', rem', stopNow) :=
        if st.x ≥ Mnew then
          let need := (st.x - Mnew) / S + 1
          if st.rem ≥ need * wA then (st.x - need * S, st.rem - need * wA, false)
          else (st.x - (st.rem / wA) * S, st.rem % wA, true)
        else (st.x, st.rem, false)
      if stopNow then { st with x := x', rem := rem', done := true }
      else
        let entries := B.map fun j => (T.topPos j, T.lens.getD j 0, T.botPos j, T.wts.getD j 1)
        let rec_ := UndoRec.topAcc entries S wA
        let T' : WeightedIIET :=
          { T with lens := T.lens.set aId (a - q * S), wts := addWeights T.wts B (q * wA) }
        { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack } := by
    simp only [rvStep_def]
    rw [hdone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htop, hbot]
    dsimp only
    rw [ite_eq_right hne, ite_eq_left hcond]
  rw [hrv]
  -- Split on whether `stopNow` is true
  by_cases hstop : st.x ≥ Mnew ∧ ¬ (st.rem ≥ ((st.x - Mnew) / S + 1) * wA)
  · rcases hstop with ⟨hx_ge, hrem_lt⟩
    simp only [hx_ge, hrem_lt, ↓reduceIte]
    set t := st.rem / wA
    have ht_lt : t ≤ (st.x - Mnew) / S := by
      have : t < (st.x - Mnew) / S + 1 := by
        by_contra hc
        have hge : (st.x - Mnew) / S + 1 ≤ t := by omega
        have hmul : ((st.x - Mnew) / S + 1) * wA ≤ t * wA := Nat.mul_le_mul_right wA hge
        have hdm : t * wA ≤ st.rem := Nat.div_mul_le_self st.rem wA
        omega
      omega
    have htS_le : t * S ≤ st.x - Mnew :=
      le_trans (Nat.mul_le_mul_right S ht_lt) (Nat.div_mul_le_self _ S)
    have hx'_ge_Ma : M - a ≤ st.x - t * S := by omega
    have hx'_lt_M : st.x - t * S < M := by omega
    have hstep_t := iterate_mul_sub hshift_a t st.x (by omega) hx_lt
      (by intro _; rw [Nat.sub_one_mul]; omega)
    have hev := T.eval_eq_of_mem hV (x := st.x - t * S) ha_mem (by rw [htp_a]; omega)
      (by rw [htp_a]; dsimp only [a, M] at *; omega)
    refine ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le,
      le_trans (Nat.mod_le _ _) hrem_le, hx'_lt_M, ?_, hstack, ?_⟩
    · intro _; dsimp only; rw [hev.2]; exact Nat.mod_lt _ hwA_pos
    · have hdiv := (Nat.div_add_mod st.rem wA).symm
      rw [← hiter]
      conv_rhs => rw [hdiv, Nat.add_comm (wA * t), Function.iterate_add_apply, Nat.mul_comm wA t,
        hstep_t]
  · -- Non-stopping branch: construct `T'` and prove simulation + undo invariant
    set x' := if st.x ≥ Mnew then st.x - ((st.x - Mnew) / S + 1) * S else st.x
    set rem' := if st.x ≥ Mnew then st.rem - ((st.x - Mnew) / S + 1) * wA else st.rem
    have hbr : (if st.x ≥ Mnew then
        if st.rem ≥ ((st.x - Mnew) / S + 1) * wA then
          (st.x - ((st.x - Mnew) / S + 1) * S, st.rem - ((st.x - Mnew) / S + 1) * wA, false)
        else (st.x - (st.rem / wA) * S, st.rem % wA, true)
      else (st.x, st.rem, false)) = (x', rem', false) := by
      by_cases hx_ge : st.x ≥ Mnew
      · have hrem_ge : st.rem ≥ ((st.x - Mnew) / S + 1) * wA := by
          by_contra hc; exact hstop ⟨hx_ge, hc⟩
        simp [hx_ge, hrem_ge, x', rem']
      · simp [hx_ge, x', rem']
    rw [hbr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set entries := B.map fun j => (T.topPos j, T.lens.getD j 0, T.botPos j, T.wts.getD j 1)
    set rec_ := UndoRec.topAcc entries S wA
    set T' : WeightedIIET :=
      { T with lens := T.lens.set aId (a - q * S), wts := addWeights T.wts B (q * wA) }
    have hV' : T'.Valid := by
      refine ⟨hV.1, hV.2.1, fun i hi => ?_⟩
      have hip := hV.2.2 i hi
      refine ⟨by simp [T', hip.1], by simp [T', length_addWeights, hip.2.1], ?_, ?_⟩
      · by_cases hia : i = aId
        · rw [hia, show T'.lens.getD aId 0 = a - q * S from iet_getD_set_eq ha_prop.1]; omega
        · rw [show T'.lens.getD i 0 = T.lens.getD i 0 from iet_getD_set_ne (Ne.symm hia)]
          exact hip.2.2.1
      · by_cases hiB : i ∈ B
        · rw [show T'.wts.getD i 0 = T.wts.getD i 0 + q * wA from
            getD_addWeights_of_mem hnd_B hiB hip.2.1]
          omega
        · rw [show T'.wts.getD i 0 = T.wts.getD i 0 from getD_addWeights_of_not_mem hiB]
          exact hip.2.2.2
    have htot' : T'.totalLen = Mnew := by
      have hs := sum_map_set_eq (lens := T.lens) (l := T.top) (id := aId) (v := a - q * S)
        hV.1 ha_mem ha_prop.1
      dsimp only [T', WeightedIIET.totalLen_def, Mnew, M]
      omega
    have htp' : ∀ j ∈ T.top, T'.topPos j = T.topPos j := by
      intro j hj
      have htop_eq := eq_dropLast_append_getLast htop
      have hnot_dl : aId ∉ dropLast T.top := by
        intro hm; have hnd := List.nodup_append.mp (htop_eq ▸ hV.1)
        exact hnd.2.2 aId hm aId List.mem_cons_self rfl
      dsimp only [WeightedIIET.topPos_def, T']
      conv_lhs => rw [htop_eq]
      conv_rhs => rw [htop_eq]
      by_cases hja : j = aId
      · rw [hja]; exact posInOrder_set_self hnot_dl
      · have hj_dl : j ∈ dropLast T.top := by
          rw [htop_eq] at hj
          rcases List.mem_append.mp hj with h | h
          · exact h
          · simp only [List.mem_singleton] at h; exact absurd h hja
        exact posInOrder_set_eq_of_mem_before hj_dl hnot_dl
    have hbp'_notB : ∀ j ∈ T.top, j ∉ B → T'.botPos j = T.botPos j := by
      intro j hj hjB
      dsimp only [WeightedIIET.botPos_def, T']
      conv_lhs => rw [hbot_eq]
      conv_rhs => rw [hbot_eq]
      by_cases hja : j = aId
      · rw [hja]; exact posInOrder_set_self ha_not_preB
      · have hj_pre : j ∈ preB := by
          have hj_bot : j ∈ T.bot := hV.2.1.mem_iff.mpr hj
          rw [hbot_eq] at hj_bot
          rcases List.mem_append.mp hj_bot with h | h
          · exact h
          · rcases List.mem_cons.mp h with rfl | hB
            · exact absurd rfl hja
            · exact absurd hB hjB
        exact posInOrder_set_eq_of_mem_before hj_pre ha_not_preB
    have hbp'_B : ∀ j ∈ B, T'.botPos j = T.botPos j - q * S := by
      intro j hj
      have hpos := posInOrder_set_after (lens := T.lens) (pre := preB) (suf := B)
        (id := aId) (j := j) (v := a - q * S) (hbot_eq ▸ hnd_bot) hj ha_prop.1
      have hge : M - S ≤ T.botPos j := by
        dsimp only [WeightedIIET.botPos_def]
        rw [hbot_eq, posInOrder_append_right (fun hm =>
          hnd_bot_app.2.2 j hm j (List.mem_cons_of_mem _ hj) rfl)]
        have hne_aj : aId ≠ j := fun h => ha_not_B (h ▸ hj)
        simp only [posInOrder_cons, hne_aj, ↓reduceIte]
        have hpre_sum : (preB.map fun i => T.lens.getD i 0).sum = T.botPos aId := by
          dsimp only [WeightedIIET.botPos_def]
          rw [hbot_eq, posInOrder_append_right ha_not_preB]
          simp [posInOrder_cons]
        omega
      dsimp only [WeightedIIET.botPos_def, T'] at hge ⊢
      rw [hbot_eq] at hge ⊢
      dsimp only [B, a] at hpos ⊢; omega
    -- Semantic simulation for `T'`
    have hsim' : Simulates I₀ T' := by
      refine ⟨hV', by omega, fun y hy => ?_⟩
      have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
      set j := (findIntervalAux T'.lens T'.top y 0).1
      have hj : j ∈ T.top := hsp.1
      have hj_prop := hV.2.2 j hj
      have hlo' : T'.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
      have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
      have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
        by_cases hja : j = aId
        · rw [hja, show T'.lens.getD aId 0 = a - q * S from iet_getD_set_eq ha_prop.1]; omega
        · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hja)]
      have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp' j hj]; exact hlo')
        (by rw [← htp' j hj]; omega)
      by_cases hjB : j ∈ B
      · have hja : j ≠ aId := fun h => ha_not_B (h ▸ hjB)
        have hw' : T'.wts.getD j 1 = T.wts.getD j 1 + q * wA := by
          rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact getD_addWeights_of_mem hnd_B hjB hj_prop.2.1
        have hbp_ge : M - S ≤ T.botPos j := by
          dsimp only [WeightedIIET.botPos_def]
          rw [hbot_eq, posInOrder_append_right (fun hm =>
            hnd_bot_app.2.2 j hm j (List.mem_cons_of_mem _ hjB) rfl)]
          have hne_aj : aId ≠ j := fun h => ha_not_B (h ▸ hjB)
          simp only [posInOrder_cons, hne_aj, ↓reduceIte]
          have hpre_sum : (preB.map fun i => T.lens.getD i 0).sum = T.botPos aId := by
            dsimp only [WeightedIIET.botPos_def]
            rw [hbot_eq, posInOrder_append_right ha_not_preB]
            simp [posInOrder_cons]
          omega
        have hy1_lt : T.eval y < M := T.eval_lt hV (by omega)
        have hy1_ge : M - S ≤ T.eval y := by rw [hev.1]; omega
        have hq_shift := iterate_mul_sub hshift_a q (T.eval y) (by omega) hy1_lt
          (by intro _; rw [Nat.sub_one_mul]; omega)
        rw [hev'.1, hev'.2, hw', Nat.add_comm (T.wts.getD j 1), Function.iterate_add_apply,
          ← hev.2, hsim y (by omega), hq_shift, hev.1, htp' j hj, hbp'_B j hjB]
        omega
      · have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact getD_addWeights_of_not_mem hjB
        rw [hev'.1, hev'.2, hw', htp' j hj, hbp'_notB j hj hjB, ← hev.1, ← hev.2]
        exact hsim y (by omega)
    -- Weighted sum conservation
    have hwsum' : weightedSum T' ≤ I₀.domainSize := by
      have heq_ws : weightedSum T' = weightedSum T := by
        have hsub : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i ∈ T.top) → aId ∉ l →
            (l.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
              (l.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum +
              ((l.filter (· ∈ B)).map fun i => T.lens.getD i 0).sum * (q * wA) := by
          intro l hndl hsubl hnal
          induction l with
          | nil => simp
          | cons hd tl ih =>
            rw [List.nodup_cons] at hndl
            have hne_ha : hd ≠ aId := fun h => hnal (h ▸ List.mem_cons_self)
            have hhd_prop := hV.2.2 hd (hsubl hd List.mem_cons_self)
            have hlen_hd : T'.lens.getD hd 0 = T.lens.getD hd 0 :=
              iet_getD_set_ne (Ne.symm hne_ha)
            have ihtl := ih hndl.2 (fun i hi => hsubl i (List.mem_cons_of_mem _ hi))
              (fun hm => hnal (List.mem_cons_of_mem _ hm))
            by_cases hhdB : hd ∈ B
            · have hwt_hd : T'.wts.getD hd 0 = T.wts.getD hd 0 + q * wA :=
                getD_addWeights_of_mem hnd_B hhdB hhd_prop.2.1
              simp only [List.map_cons, List.sum_cons, List.filter_cons, hhdB, decide_true,
                ↓reduceIte, hlen_hd, hwt_hd, ihtl, Nat.mul_add, Nat.add_mul]
              omega
            · have hwt_hd : T'.wts.getD hd 0 = T.wts.getD hd 0 :=
                getD_addWeights_of_not_mem hhdB
              simp only [List.map_cons, List.sum_cons, List.filter_cons, hhdB, decide_false,
                Bool.false_eq_true, ↓reduceIte, hlen_hd, hwt_hd, ihtl]
              omega
        have htop_eq := eq_dropLast_append_getLast htop
        have hnd_dl : (dropLast T.top).Nodup := (List.nodup_append.mp (htop_eq ▸ hV.1)).1
        have ha_not_dl : aId ∉ dropLast T.top := by
          intro hm; exact (List.nodup_append.mp (htop_eq ▸ hV.1)).2.2 aId hm aId
            List.mem_cons_self rfl
        have hdl_sub : ∀ i ∈ dropLast T.top, i ∈ T.top := fun i hi => by
          rw [htop_eq]; exact List.mem_append_left _ hi
        have hperm_flt : ((dropLast T.top).filter (· ∈ B)).Perm B := by
          refine (List.perm_ext_iff_of_nodup (hnd_dl.filter _) hnd_B).mpr fun i => ?_
          simp only [List.mem_filter, decide_eq_true_eq]
          constructor
          · exact fun h => h.2
          · intro hiB
            have hit : i ∈ T.top := hB_sub_top i hiB
            rw [htop_eq] at hit
            rcases List.mem_append.mp hit with h | h
            · exact ⟨h, hiB⟩
            · simp only [List.mem_singleton] at h; exact absurd (h ▸ hiB) ha_not_B
        have hflt_sum : (((dropLast T.top).filter (· ∈ B)).map fun i => T.lens.getD i 0).sum = S :=
          sum_map_perm hperm_flt _
        dsimp only [weightedSum_def, T']
        conv_lhs => rw [htop_eq]
        conv_rhs => rw [htop_eq]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero]
        have hdl := hsub (dropLast T.top) hnd_dl hdl_sub ha_not_dl
        rw [hflt_sum] at hdl
        have hwa_eq : T.wts.getD aId 0 = wA := (getD_one_eq_getD_zero ha_prop.2.1).symm
        have hla' : (T.lens.set aId (a - q * S)).getD aId 0 = a - q * S := iet_getD_set_eq ha_prop.1
        have hwa' : (addWeights T.wts B (q * wA)).getD aId 0 = wA := by
          rw [getD_addWeights_of_not_mem ha_not_B, hwa_eq]
        rw [hdl, hla', hwa', hwa_eq]
        have hmul : (a - q * S) * wA + S * (q * wA) = a * wA := by
          rw [Nat.sub_mul]
          have : q * S * wA ≤ a * wA := Nat.mul_le_mul_right wA (le_of_lt hqS_lt_a)
          have hassoc : S * (q * wA) = q * S * wA := by ring
          omega
        change _ + S * (q * wA) + (a - q * S) * wA = _ + a * wA
        omega
      omega
    -- Check `x'`, `rem'`, and `I₀.eval^[rem'] x' = I₀.eval^[n₀] x₀`
    have hx'_props : x' < T'.totalLen ∧ rem' ≤ st.rem ∧ I₀.eval^[rem'] x' = I₀.eval^[n₀] x₀ := by
      by_cases hx_ge : st.x ≥ Mnew
      · have hrem_ge : st.rem ≥ ((st.x - Mnew) / S + 1) * wA := by
          by_contra hc; exact hstop ⟨hx_ge, hc⟩
        set need := (st.x - Mnew) / S + 1
        have hx'_eq : x' = st.x - need * S := by simp [x', hx_ge, need]
        have hrem'_eq : rem' = st.rem - need * wA := by simp [rem', hx_ge, need]
        have hneed_gt : (st.x - Mnew) < need * S := by
          have := Nat.lt_div_mul_add (a := st.x - Mnew) hcond'.2
          dsimp only [need]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hneed_pred : (need - 1) * S ≤ st.x - Mnew := by
          simpa [need] using Nat.div_mul_le_self (st.x - Mnew) S
        have hneed_split : need * S = (need - 1) * S + S := by
          dsimp only [need]; rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
        have hstep_n := iterate_mul_sub hshift_a need st.x (by omega) hx_lt (by intro _; omega)
        rw [hx'_eq, hrem'_eq, htot']
        refine ⟨by omega, Nat.sub_le _ _, ?_⟩
        rw [← hiter]
        conv_rhs =>
          rw [show st.rem = (st.rem - need * wA) + need * wA by omega,
            Function.iterate_add_apply, hstep_n]
      · simp only [x', rem', hx_ge, ↓reduceIte, htot']
        exact ⟨by omega, le_rfl, hiter⟩
    -- Check `StackInv` for `rec_ :: st.stack`
    have hstack' : StackInv I₀ T' (rec_ :: st.stack) := by
      refine stackInv_cons hstack fun y rem hy hrem => ?_
      have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
      set j := (findIntervalAux T'.lens T'.top y 0).1
      have hj : j ∈ T.top := hsp.1
      have hj_prop := hV.2.2 j hj
      have hlo' : T'.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
      have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
      have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
        by_cases hja : j = aId
        · rw [hja, show T'.lens.getD aId 0 = a - q * S from iet_getD_set_eq ha_prop.1]; omega
        · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hja)]
      have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp' j hj]; exact hlo')
        (by rw [← htp' j hj]; omega)
      -- Disjointness: any `k ∈ B` containing `y` must equal `j`
      have hdisj_B : ∀ k ∈ B, T.topPos k ≤ y → y < T.topPos k + T.lens.getD k 0 → k = j := by
        intro k hk hlo_k hhi_k
        have hu1 := findIntervalAux_unique (lens := T.lens) (ord := T.top) (x := y) (acc := 0)
          hV.1 (hB_sub_top k hk) (by simpa [WeightedIIET.topPos_def] using hlo_k)
          (by simpa [WeightedIIET.topPos_def] using hhi_k)
        have hu2 := findIntervalAux_unique (lens := T.lens) (ord := T.top) (x := y) (acc := 0)
          hV.1 hj (by rw [zero_add]; change T.topPos j ≤ y; rw [← htp' j hj]; exact hlo')
          (by rw [zero_add]; change y < T.topPos j + T.lens.getD j 0; rw [← htp' j hj]; omega)
        rw [hu1] at hu2; exact (Prod.mk.inj hu2).1
      dsimp only [applyUndo_def, rec_]
      by_cases hjB : j ∈ B
      · have hja : j ≠ aId := fun h => ha_not_B (h ▸ hjB)
        have hlen_j : T'.lens.getD j 0 = T.lens.getD j 0 := iet_getD_set_ne (Ne.symm hja)
        have he_mem : (T.topPos j, T.lens.getD j 0, T.botPos j, T.wts.getD j 1) ∈ entries :=
          List.mem_map.mpr ⟨j, hjB, rfl⟩
        have hfind := find?_disjoint_eq_some
          (start := fun e : ℕ × ℕ × ℕ × ℕ => e.1) (len := fun e => e.2.1) (x := y)
          he_mem (by rw [← htp' j hj]; exact hlo') (by rw [← htp' j hj, ← hlen_j]; exact hhi')
          (fun e' he' h1 h2 => by
            obtain ⟨k, hkB, rfl⟩ := List.mem_map.mp he'
            have hkj := hdisj_B k hkB h1 h2
            subst hkj; rfl)
        rw [hfind]
        dsimp only
        have hw' : T'.wts.getD j 1 = T.wts.getD j 1 + q * wA := by
          rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact getD_addWeights_of_mem hnd_B hjB hj_prop.2.1
        rw [hev'.2, hw'] at hrem
        split_ifs with hge_w
        · set y1 := y - T.topPos j + T.botPos j
          set rem1 := rem - T.wts.getD j 1
          set t := rem1 / wA
          have ht_lt_q : t < q := by
            have : rem1 < q * wA := by omega
            exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hbp_ge : M - S ≤ T.botPos j := by
            dsimp only [WeightedIIET.botPos_def]
            rw [hbot_eq, posInOrder_append_right (fun hm =>
              hnd_bot_app.2.2 j hm j (List.mem_cons_of_mem _ hjB) rfl)]
            have hne_aj : aId ≠ j := fun h => ha_not_B (h ▸ hjB)
            simp only [posInOrder_cons, hne_aj, ↓reduceIte]
            have hpre_sum : (preB.map fun i => T.lens.getD i 0).sum = T.botPos aId := by
              dsimp only [WeightedIIET.botPos_def]
              rw [hbot_eq, posInOrder_append_right ha_not_preB]
              simp [posInOrder_cons]
            omega
          have hy1_eq : y1 = T.eval y := hev.1.symm
          have hy1_lt : y1 < M := hy1_eq ▸ T.eval_lt hV (by omega)
          have hy1_ge : M - S ≤ y1 := by dsimp [y1]; omega
          have htS_lt : t * S ≤ (q - 1) * S := Nat.mul_le_mul_right S (by omega)
          have hS_le : S ≤ q * S := Nat.le_mul_of_pos_left S hq_pos
          have hq_split : (q - 1) * S + S = q * S := by rw [Nat.sub_one_mul]; omega
          have hy2_ge_Ma : M - a ≤ y1 - t * S := by omega
          have hy2_lt : y1 - t * S < M := by omega
          have hev_a := T.eval_eq_of_mem hV (x := y1 - t * S) ha_mem (by rw [htp_a]; omega)
            (by rw [htp_a]; dsimp only [a, M] at *; omega)
          have ht_split : (t - 1) * S ≤ t * S := Nat.mul_le_mul_right S (Nat.sub_le t 1)
          have hstep_t := iterate_mul_sub hshift_a t y1 (by omega) hy1_lt (by intro _; omega)
          refine ⟨hy2_lt, ?_, ?_⟩
          · dsimp only; rw [hev_a.2]; exact Nat.mod_lt _ hwA_pos
          · dsimp only
            have hdiv := Nat.div_add_mod rem1 wA
            rw [← hstep_t, ← Function.iterate_add_apply, Nat.mul_comm t wA,
              Nat.add_comm (rem1 % wA), hdiv, hy1_eq, ← hsim y (by omega), hev.2,
              ← Function.iterate_add_apply, show rem1 + T.wts.getD j 1 = rem by omega]
        · exact ⟨by omega, by dsimp only; rw [hev.2]; omega, rfl⟩
      · have hfind := find?_disjoint_eq_none
          (start := fun e : ℕ × ℕ × ℕ × ℕ => e.1) (len := fun e => e.2.1) (l := entries) (x := y)
          (fun e he h => by
            obtain ⟨k, hkB, rfl⟩ := List.mem_map.mp he
            exact hjB (hdisj_B k hkB h.1 h.2 ▸ hkB))
        rw [hfind]; dsimp only
        have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact getD_addWeights_of_not_mem hjB
        rw [hev'.2, hw', ← hev.2] at hrem
        exact ⟨by omega, hrem, rfl⟩
    exact ⟨hsim', hwsum', by simp [T', hlenL], by simp [T', length_addWeights, hlenW],
      htop_le, le_trans hx'_props.2.1 hrem_le, hx'_props.1, (fun h => by cases h), hstack',
      hx'_props.2.2⟩

private theorem botAcc_step_inv {I₀ : IntIntervalExchange} {T : WeightedIIET}
    {stack : List UndoRec} (hsim0 : Simulates I₀ T) (hwsum : weightedSum T ≤ I₀.domainSize)
    (hstack : StackInv I₀ T stack) {bId : ℕ} (hbot : T.bot.getLast? = some bId)
    (hcond : T.lens.getD bId 0 >
      ((suffixAfter T.top bId).map fun i => T.lens.getD i 0).sum ∧
      ((suffixAfter T.top bId).map fun i => T.lens.getD i 0).sum > 0) :
    let M := T.totalLen
    let b := T.lens.getD bId 0
    let wB := T.wts.getD bId 1
    let A := suffixAfter T.top bId
    let TT := (A.map fun i => T.lens.getD i 0).sum
    let q := (b - 1) / TT
    let entries := A.map fun j => (T.topPos j - q * TT, T.lens.getD j 0)
    let rec_ := UndoRec.botAcc entries TT wB q
    let T' : WeightedIIET :=
      { T with lens := T.lens.set bId (b - q * TT), wts := addWeights T.wts A (q * wB) }
    T'.totalLen = M - q * TT ∧ Simulates I₀ T' ∧ weightedSum T' ≤ I₀.domainSize ∧
      StackInv I₀ T' (rec_ :: stack) := by
  rcases hsim0 with ⟨hV, htot_le, hsim⟩
  set M := T.totalLen
  set b := T.lens.getD bId 0
  set wB := T.wts.getD bId 1
  set A := suffixAfter T.top bId
  set TT := (A.map fun i => T.lens.getD i 0).sum
  set q := (b - 1) / TT
  set Mnew := M - q * TT
  set entries := A.map fun j => (T.topPos j - q * TT, T.lens.getD j 0)
  set rec_ := UndoRec.botAcc entries TT wB q
  set T' : WeightedIIET :=
    { T with lens := T.lens.set bId (b - q * TT), wts := addWeights T.wts A (q * wB) }
  have hb_mem_bot : bId ∈ T.bot := List.mem_of_getLast? hbot
  have hb_mem : bId ∈ T.top := hV.2.1.mem_iff.mp hb_mem_bot
  have hb_prop := hV.2.2 bId hb_mem
  have hnd_bot : T.bot.Nodup := hV.2.1.nodup_iff.mpr hV.1
  obtain ⟨preA, htop_eq, hb_not_preA⟩ := suffixAfter_spec hb_mem hV.1
  have hnd_top_app := List.nodup_append.mp (htop_eq ▸ hV.1)
  have hnd_top_cons := List.nodup_cons.mp hnd_top_app.2.1
  have hnd_A : A.Nodup := hnd_top_cons.2
  have hb_not_A : bId ∉ A := hnd_top_cons.1
  have hA_sub_top : ∀ j ∈ A, j ∈ T.top := fun j hj => by
    rw [htop_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  have hbot_last := posInOrder_last (lens := T.lens) hbot hnd_bot
  have hsum_bot : (T.bot.map fun i => T.lens.getD i 0).sum = M := sum_map_perm hV.2.1 _
  have hbp_b : T.botPos bId = M - b := by dsimp [WeightedIIET.botPos_def]; omega
  have htop_suf := posInOrder_add_len_add_suffix (lens := T.lens) hb_mem hV.1
  have htp_b : T.topPos bId = M - TT - b := by
    dsimp only [WeightedIIET.topPos_def, M, WeightedIIET.totalLen_def, TT, A, b] at *; omega
  have hcond' : b > TT ∧ TT > 0 := hcond
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hcond'.2
  have hqT_lt_b : q * TT < b := by
    have hdm : q * TT ≤ b - 1 := Nat.div_mul_le_self (b - 1) TT
    omega
  have hb_TT_le_M : b + TT ≤ M := by
    dsimp only [WeightedIIET.topPos_def, M, WeightedIIET.totalLen_def, TT, A,
      b] at htop_suf ⊢; omega
  have hwB_pos : 0 < wB := by
    dsimp only [wB]; rw [getD_one_eq_getD_zero hb_prop.2.1]; exact hb_prop.2.2.2
  have hshift_b : ∀ y, M - TT - b ≤ y → y < M - TT → I₀.eval^[wB] y = y + TT := by
    intro y hlo hhi
    have hev := T.eval_eq_of_mem hV (x := y) hb_mem (by rw [htp_b]; omega)
      (by rw [htp_b]; dsimp only [b, M, TT] at *; omega)
    have h1 := hsim y (by omega)
    rw [hev.1, hev.2, htp_b, hbp_b] at h1
    rw [h1]; omega
  have hV' : T'.Valid := by
    refine ⟨hV.1, hV.2.1, fun i hi => ?_⟩
    have hip := hV.2.2 i hi
    refine ⟨by simp [T', hip.1], by simp [T', length_addWeights, hip.2.1], ?_, ?_⟩
    · by_cases hib : i = bId
      · rw [hib, show T'.lens.getD bId 0 = b - q * TT from iet_getD_set_eq hb_prop.1]; omega
      · rw [show T'.lens.getD i 0 = T.lens.getD i 0 from iet_getD_set_ne (Ne.symm hib)]
        exact hip.2.2.1
    · by_cases hiA : i ∈ A
      · rw [show T'.wts.getD i 0 = T.wts.getD i 0 + q * wB from
          getD_addWeights_of_mem hnd_A hiA hip.2.1]
        omega
      · rw [show T'.wts.getD i 0 = T.wts.getD i 0 from getD_addWeights_of_not_mem hiA]
        exact hip.2.2.2
  have htot' : T'.totalLen = Mnew := by
    have hs := sum_map_set_eq (lens := T.lens) (l := T.top) (id := bId) (v := b - q * TT)
      hV.1 hb_mem hb_prop.1
    dsimp only [T', WeightedIIET.totalLen_def, Mnew, M]
    omega
  have hbp' : ∀ j ∈ T.top, T'.botPos j = T.botPos j := by
    intro j hj
    have hbot_eq := eq_dropLast_append_getLast hbot
    have hnot_dl : bId ∉ dropLast T.bot := by
      intro hm; have hnd := List.nodup_append.mp (hbot_eq ▸ hnd_bot)
      exact hnd.2.2 bId hm bId List.mem_cons_self rfl
    dsimp only [WeightedIIET.botPos_def, T']
    conv_lhs => rw [hbot_eq]
    conv_rhs => rw [hbot_eq]
    by_cases hjb : j = bId
    · rw [hjb]; exact posInOrder_set_self hnot_dl
    · have hj_dl : j ∈ dropLast T.bot := by
        have hj_bot : j ∈ T.bot := hV.2.1.mem_iff.mpr hj
        rw [hbot_eq] at hj_bot
        rcases List.mem_append.mp hj_bot with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h hjb
      exact posInOrder_set_eq_of_mem_before hj_dl hnot_dl
  have htp'_notA : ∀ j ∈ T.top, j ∉ A → T'.topPos j = T.topPos j := by
    intro j hj hjA
    dsimp only [WeightedIIET.topPos_def, T']
    conv_lhs => rw [htop_eq]
    conv_rhs => rw [htop_eq]
    by_cases hjb : j = bId
    · rw [hjb]; exact posInOrder_set_self hb_not_preA
    · have hj_pre : j ∈ preA := by
        rw [htop_eq] at hj
        rcases List.mem_append.mp hj with h | h
        · exact h
        · rcases List.mem_cons.mp h with rfl | hA
          · exact absurd rfl hjb
          · exact absurd hA hjA
      exact posInOrder_set_eq_of_mem_before hj_pre hb_not_preA
  have htp_A_ge : ∀ j ∈ A, M - TT ≤ T.topPos j := by
    intro j hj
    dsimp only [WeightedIIET.topPos_def]
    rw [htop_eq, posInOrder_append_right (fun hm =>
      hnd_top_app.2.2 j hm j (List.mem_cons_of_mem _ hj) rfl)]
    have hne_bj : bId ≠ j := fun h => hb_not_A (h ▸ hj)
    simp only [posInOrder_cons, hne_bj, ↓reduceIte]
    have hpre_sum : (preA.map fun i => T.lens.getD i 0).sum = T.topPos bId := by
      dsimp only [WeightedIIET.topPos_def]
      rw [htop_eq, posInOrder_append_right hb_not_preA]
      simp [posInOrder_cons]
    omega
  have htp'_A : ∀ j ∈ A, T'.topPos j = T.topPos j - q * TT := by
    intro j hj
    have hpos := posInOrder_set_after (lens := T.lens) (pre := preA) (suf := A)
      (id := bId) (j := j) (v := b - q * TT) (htop_eq ▸ hV.1) hj hb_prop.1
    have hge := htp_A_ge j hj
    dsimp only [WeightedIIET.topPos_def, T'] at hge ⊢
    rw [htop_eq] at hge ⊢
    dsimp only [A, b] at hpos ⊢; omega
  have hTT_le : TT ≤ q * TT := Nat.le_mul_of_pos_left TT hq_pos
  have hsim' : Simulates I₀ T' := by
    refine ⟨hV', by omega, fun y hy => ?_⟩
    have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
      (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
    set j := (findIntervalAux T'.lens T'.top y 0).1
    have hj : j ∈ T.top := hsp.1
    have hj_prop := hV.2.2 j hj
    have hlo' : T'.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
    have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
      simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
    have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
    by_cases hjA : j ∈ A
    · have hjb : j ≠ bId := fun h => hb_not_A (h ▸ hjA)
      have hlen_j : T'.lens.getD j 0 = T.lens.getD j 0 := iet_getD_set_ne (Ne.symm hjb)
      have hw' : T'.wts.getD j 1 = T.wts.getD j 1 + q * wB := by
        rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
          getD_one_eq_getD_zero hj_prop.2.1]
        exact getD_addWeights_of_mem hnd_A hjA hj_prop.2.1
      have hge_tp := htp_A_ge j hjA
      have hy_ge : M - TT - b ≤ y := by rw [htp'_A j hjA] at hlo'; omega
      have hy_lt : y + q * TT < M := by
        have := posInOrder_add_len_le (lens := T.lens) hj
        have hhi'' := hhi'
        rw [htp'_A j hjA, hlen_j] at hhi''
        dsimp only [WeightedIIET.topPos_def] at hhi'' hge_tp
        change y + q * TT < (T.top.map fun i => T.lens.getD i 0).sum
        omega
      have hq_shift := iterate_mul_shift hshift_b q y hy_ge
        (by
          intro _
          have : y < Mnew := by omega
          have : (q - 1) * TT + TT = q * TT := by rw [Nat.sub_one_mul]; omega
          omega)
      have hev_j := T.eval_eq_of_mem hV (x := y + q * TT) hj
        (by rw [htp'_A j hjA] at hlo'; omega)
        (by rw [htp'_A j hjA, hlen_j] at hhi'; omega)
      rw [hev'.1, hev'.2, hw', Function.iterate_add_apply, hq_shift, ← hev_j.2,
        hsim (y + q * TT) hy_lt, hev_j.1, htp'_A j hjA, hbp' j hj]
      omega
    · have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
        by_cases hjb : j = bId
        · rw [hjb, show T'.lens.getD bId 0 = b - q * TT from iet_getD_set_eq hb_prop.1]; omega
        · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hjb)]
      have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
        rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
          getD_one_eq_getD_zero hj_prop.2.1]
        exact getD_addWeights_of_not_mem hjA
      have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp'_notA j hj hjA]; exact hlo')
        (by rw [← htp'_notA j hj hjA]; omega)
      rw [hev'.1, hev'.2, hw', htp'_notA j hj hjA, hbp' j hj, ← hev.1, ← hev.2]
      exact hsim y (by omega)
  have hwsum' : weightedSum T' ≤ I₀.domainSize := by
    have hpre_eq : (preA.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
        (preA.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := by
      refine sum_map_congr fun i hi => ?_
      have hne_b : i ≠ bId := fun h => hb_not_preA (h ▸ hi)
      have hnot_A : i ∉ A := fun h => hnd_top_app.2.2 i hi i (List.mem_cons_of_mem _ h) rfl
      rw [show T'.lens.getD i 0 = T.lens.getD i 0 from iet_getD_set_ne (Ne.symm hne_b),
        show T'.wts.getD i 0 = T.wts.getD i 0 from getD_addWeights_of_not_mem hnot_A]
    have hA_eq : (A.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
        (A.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum + TT * (q * wB) := by
      have hgen : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i ∈ A) →
          (l.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
            (l.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum +
            (l.map fun i => T.lens.getD i 0).sum * (q * wB) := by
        intro l hndl hsubl
        induction l with
        | nil => simp
        | cons hd tl ih =>
          rw [List.nodup_cons] at hndl
          have hhdA : hd ∈ A := hsubl hd List.mem_cons_self
          have hne_b : hd ≠ bId := fun h => hb_not_A (h ▸ hhdA)
          have hhd_prop := hV.2.2 hd (hA_sub_top hd hhdA)
          have hlen_hd : T'.lens.getD hd 0 = T.lens.getD hd 0 := iet_getD_set_ne (Ne.symm hne_b)
          have hwt_hd : T'.wts.getD hd 0 = T.wts.getD hd 0 + q * wB :=
            getD_addWeights_of_mem hnd_A hhdA hhd_prop.2.1
          have ihtl := ih hndl.2 (fun i hi => hsubl i (List.mem_cons_of_mem _ hi))
          simp only [List.map_cons, List.sum_cons, hlen_hd, hwt_hd, ihtl, Nat.mul_add,
            Nat.add_mul]
          omega
      exact hgen A hnd_A (fun _ h => h)
    have heq_ws : weightedSum T' = weightedSum T := by
      dsimp only [weightedSum_def]
      conv_lhs => rw [show T'.top = T.top from rfl, htop_eq]
      conv_rhs => rw [htop_eq]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      rw [hpre_eq, hA_eq]
      have hwb_eq : T.wts.getD bId 0 = wB := (getD_one_eq_getD_zero hb_prop.2.1).symm
      have hlb' : T'.lens.getD bId 0 = b - q * TT := iet_getD_set_eq hb_prop.1
      have hwb' : T'.wts.getD bId 0 = wB := by
        dsimp only [T']; rw [getD_addWeights_of_not_mem hb_not_A, hwb_eq]
      rw [hlb', hwb', hwb_eq]
      have hmul : (b - q * TT) * wB + TT * (q * wB) = b * wB := by
        rw [Nat.sub_mul]
        have : q * TT * wB ≤ b * wB := Nat.mul_le_mul_right wB (le_of_lt hqT_lt_b)
        have hassoc : TT * (q * wB) = q * TT * wB := by ring
        omega
      change _ + ((b - q * TT) * wB + ((A.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum +
        TT * (q * wB))) =
        _ + (b * wB + (A.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum)
      omega
    omega
  have hstack' : StackInv I₀ T' (rec_ :: stack) := by
    refine stackInv_cons hstack fun y rem hy hrem => ?_
    have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
      (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
    set j := (findIntervalAux T'.lens T'.top y 0).1
    have hj : j ∈ T.top := hsp.1
    have hj_prop := hV.2.2 j hj
    have hlo' : T'.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
    have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
      simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
    have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
    have hdisj_A : ∀ k ∈ A, T.topPos k - q * TT ≤ y →
        y < T.topPos k - q * TT + T.lens.getD k 0 → k = j := by
      intro k hk hlo_k hhi_k
      have hkb : k ≠ bId := fun h => hb_not_A (h ▸ hk)
      have hlen_k : T'.lens.getD k 0 = T.lens.getD k 0 := iet_getD_set_ne (Ne.symm hkb)
      have hu1 := findIntervalAux_unique (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        hV'.1 (hA_sub_top k hk)
        (by rw [zero_add]; change T'.topPos k ≤ y; rw [htp'_A k hk]; exact hlo_k)
        (by
          rw [zero_add]
          change y < T'.topPos k + T'.lens.getD k 0
          rw [htp'_A k hk, hlen_k]
          exact hhi_k)
      have hu2 := findIntervalAux_unique (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        hV'.1 hj (by simpa [WeightedIIET.topPos_def] using hlo')
        (by simpa [WeightedIIET.topPos_def] using hhi')
      rw [hu1] at hu2; exact (Prod.mk.inj hu2).1
    dsimp only [applyUndo_def, rec_]
    by_cases hjA : j ∈ A
    · have hjb : j ≠ bId := fun h => hb_not_A (h ▸ hjA)
      have hlen_j : T'.lens.getD j 0 = T.lens.getD j 0 := iet_getD_set_ne (Ne.symm hjb)
      have he_mem : (T.topPos j - q * TT, T.lens.getD j 0) ∈ entries :=
        List.mem_map.mpr ⟨j, hjA, rfl⟩
      have hfind := find?_disjoint_eq_some
        (start := fun e : ℕ × ℕ => e.1) (len := fun e => e.2) (x := y)
        he_mem (by rw [← htp'_A j hjA]; exact hlo')
        (by rw [← htp'_A j hjA, ← hlen_j]; exact hhi')
        (fun e' he' h1 h2 => by
          obtain ⟨k, hkA, rfl⟩ := List.mem_map.mp he'
          have hkj := hdisj_A k hkA h1 h2
          subst hkj; rfl)
      rw [hfind]
      dsimp only
      have hw' : T'.wts.getD j 1 = T.wts.getD j 1 + q * wB := by
        rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
          getD_one_eq_getD_zero hj_prop.2.1]
        exact getD_addWeights_of_mem hnd_A hjA hj_prop.2.1
      rw [hev'.2, hw'] at hrem
      set t := min q (rem / wB)
      have hge_tp := htp_A_ge j hjA
      have hy_ge : M - TT - b ≤ y := by rw [htp'_A j hjA] at hlo'; omega
      have hy_lt_Mnew : y < Mnew := by omega
      have hstep_t := iterate_mul_shift hshift_b t y hy_ge
        (by
          intro ht0
          have ht_le_q : t ≤ q := Nat.min_le_left _ _
          have : (t - 1) * TT ≤ (q - 1) * TT := Nat.mul_le_mul_right TT (by omega)
          have : (q - 1) * TT + TT = q * TT := by rw [Nat.sub_one_mul]; omega
          omega)
      have ht_wB_le : t * wB ≤ rem :=
        le_trans (Nat.mul_le_mul_right wB (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
      have hiter_eq : I₀.eval^[rem - t * wB] (y + t * TT) = I₀.eval^[rem] y := by
        rw [← hstep_t, ← Function.iterate_add_apply, Nat.sub_add_cancel ht_wB_le]
      by_cases hq_le : q ≤ rem / wB
      · have ht_eq : t = q := Nat.min_eq_left hq_le
        have hy_q_lt : y + q * TT < M := by
          have := posInOrder_add_len_le (lens := T.lens) hj
          have hhi'' := hhi'
          rw [htp'_A j hjA, hlen_j] at hhi''
          change y + q * TT < (T.top.map fun i => T.lens.getD i 0).sum
          dsimp only [WeightedIIET.topPos_def] at hhi'' hge_tp
          omega
        have hev_j := T.eval_eq_of_mem hV (x := y + q * TT) hj
          (by rw [htp'_A j hjA] at hlo'; omega)
          (by rw [htp'_A j hjA, hlen_j] at hhi'; omega)
        rw [ht_eq] at hiter_eq ht_wB_le ⊢
        refine ⟨hy_q_lt, ?_, hiter_eq⟩
        rw [hev_j.2]; omega
      · have ht_eq : t = rem / wB := Nat.min_eq_right (by omega)
        have ht_lt_q : t < q := by omega
        have hy_t_lt : y + t * TT < M - TT := by
          have : t * TT ≤ (q - 1) * TT := Nat.mul_le_mul_right TT (by omega)
          have : (q - 1) * TT + TT = q * TT := by rw [Nat.sub_one_mul]; omega
          omega
        have hev_b := T.eval_eq_of_mem hV (x := y + t * TT) hb_mem (by rw [htp_b]; omega)
          (by rw [htp_b]; dsimp only [b, M, TT] at *; omega)
        have hy_t_lt_M : y + t * TT < M := by omega
        refine ⟨hy_t_lt_M, ?_, hiter_eq⟩
        rw [hev_b.2, ht_eq]
        have hdm : rem / wB * wB + rem % wB = rem := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod rem wB
        have hsub : rem - rem / wB * wB = rem % wB :=
          Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact hdm.symm)
        rw [hsub]
        exact Nat.mod_lt rem hwB_pos
    · have hfind := find?_disjoint_eq_none
        (start := fun e : ℕ × ℕ => e.1) (len := fun e => e.2) (l := entries) (x := y)
        (fun e he h => by
          obtain ⟨k, hkA, rfl⟩ := List.mem_map.mp he
          exact hjA (hdisj_A k hkA h.1 h.2 ▸ hkA))
      rw [hfind]; dsimp only
      have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
        rw [getD_one_eq_getD_zero (by simp [T', length_addWeights, hj_prop.2.1]),
          getD_one_eq_getD_zero hj_prop.2.1]
        exact getD_addWeights_of_not_mem hjA
      have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
        by_cases hjb : j = bId
        · rw [hjb, show T'.lens.getD bId 0 = b - q * TT from iet_getD_set_eq hb_prop.1]; omega
        · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hjb)]
      have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp'_notA j hj hjA]; exact hlo')
        (by rw [← htp'_notA j hj hjA]; omega)
      rw [hev'.2, hw', ← hev.2] at hrem
      have hy_lt_M : y < M := by omega
      exact ⟨hy_lt_M, hrem, rfl⟩
  exact ⟨htot', hsim', hwsum', hstack'⟩

-- Multi-branch invariant preservation proof for accelerated bottom-induction step.
public theorem rvStep_case_botAcc {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (hdone : st.done = false)
    {aId bId : ℕ} (htop : st.iet.top.getLast? = some aId) (hbot : st.iet.bot.getLast? = some bId)
    (hne : aId ≠ bId)
    (hnot_top : ¬ (st.iet.lens.getD aId 0 >
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum > 0))
    (hcond : st.iet.lens.getD bId 0 >
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum > 0) :
    RVInv I₀ x₀ n₀ (rvStep st) := by
  rcases hinv with ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt, _, hstack,
    hiter⟩
  set T := st.iet
  set M := T.totalLen
  set b := T.lens.getD bId 0
  set wB := T.wts.getD bId 1
  set A := suffixAfter T.top bId
  set TT := (A.map fun i => T.lens.getD i 0).sum
  set q := (b - 1) / TT
  set Mnew := M - q * TT
  have hb_mem_bot : bId ∈ T.bot := List.mem_of_getLast? hbot
  have hb_mem : bId ∈ T.top := hV.2.1.mem_iff.mp hb_mem_bot
  have hb_prop := hV.2.2 bId hb_mem
  have hnd_bot : T.bot.Nodup := hV.2.1.nodup_iff.mpr hV.1
  have hbot_last := posInOrder_last (lens := T.lens) hbot hnd_bot
  have hsum_bot : (T.bot.map fun i => T.lens.getD i 0).sum = M := sum_map_perm hV.2.1 _
  have hbp_b : T.botPos bId = M - b := by dsimp [WeightedIIET.botPos_def]; omega
  have htop_suf := posInOrder_add_len_add_suffix (lens := T.lens) hb_mem hV.1
  have htp_b : T.topPos bId = M - TT - b := by
    dsimp only [WeightedIIET.topPos_def, M, WeightedIIET.totalLen_def, TT, A, b] at *; omega
  have hcond' : b > TT ∧ TT > 0 := hcond
  have hqT_lt_b : q * TT < b := by
    have hdm : q * TT ≤ b - 1 := Nat.div_mul_le_self (b - 1) TT
    omega
  have hb_TT_le_M : b + TT ≤ M := by
    dsimp only [WeightedIIET.topPos_def, M, WeightedIIET.totalLen_def, TT, A,
      b] at htop_suf ⊢; omega
  have hwB_pos : 0 < wB := by
    dsimp only [wB]; rw [getD_one_eq_getD_zero hb_prop.2.1]; exact hb_prop.2.2.2
  have hshift_b : ∀ y, M - TT - b ≤ y → y < M - TT → I₀.eval^[wB] y = y + TT := by
    intro y hlo hhi
    have hev := T.eval_eq_of_mem hV (x := y) hb_mem (by rw [htp_b]; omega)
      (by rw [htp_b]; dsimp only [b, M, TT] at *; omega)
    have h1 := hsim y (by omega)
    rw [hev.1, hev.2, htp_b, hbp_b] at h1
    rw [h1]; omega
  have hA_eval_lt : ∀ y, M - TT ≤ y → y < M → T.eval y < Mnew := by
    intro y hlo hhi
    have hsp := findIntervalAux_spec (lens := T.lens) (ord := T.top) (x := y) (acc := 0)
      (Nat.zero_le y) (by rw [zero_add]; exact hhi) hV.1
    set j := (findIntervalAux T.lens T.top y 0).1
    have hj : j ∈ T.top := hsp.1
    have hlo_j : T.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
    have hhi_j : y < T.topPos j + T.lens.getD j 0 := by
      simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
    have hj_ne_b : j ≠ bId := by
      intro heq; rw [heq] at hhi_j; rw [htp_b] at hhi_j; dsimp only [b] at *; omega
    have hbot_eq := eq_dropLast_append_getLast hbot
    have hj_dl : j ∈ dropLast T.bot := by
      have hj_bot : j ∈ T.bot := hV.2.1.mem_iff.mpr hj
      rw [hbot_eq] at hj_bot
      rcases List.mem_append.mp hj_bot with h | h
      · exact h
      · simp only [List.mem_singleton] at h; exact absurd h hj_ne_b
    have hbp_le : T.botPos j + T.lens.getD j 0 ≤ M - b := by
      have h1 := posInOrder_add_len_le (lens := T.lens) hj_dl
      have hbp_eq : T.botPos j = posInOrder T.lens (dropLast T.bot) j := by
        dsimp only [WeightedIIET.botPos_def]
        conv_lhs => rw [hbot_eq]
        exact posInOrder_append_left hj_dl
      have hsum_dl : ((dropLast T.bot).map fun i => T.lens.getD i 0).sum = M - b := by
        have : (T.bot.map fun i => T.lens.getD i 0).sum =
            ((dropLast T.bot).map fun i => T.lens.getD i 0).sum + b := by
          conv_lhs => rw [hbot_eq]
          simp [List.map_append, List.sum_append, b]
        omega
      omega
    have hev := T.eval_eq_of_mem hV (x := y) hj hlo_j hhi_j
    rw [hev.1]; omega
  have hrv : rvStep st =
      let (x1, rem1, stop1) :=
        if st.x ≥ Mnew ∧ st.x < M - TT then
          let need := (M - TT - 1 - st.x) / TT + 1
          if st.rem ≥ need * wB then (st.x + need * TT, st.rem - need * wB, false)
          else (st.x + (st.rem / wB) * TT, st.rem % wB, true)
        else (st.x, st.rem, false)
      if stop1 then { st with x := x1, rem := rem1, done := true }
      else
        let (x2, rem2, stop2) :=
          if x1 ≥ M - TT then
            let w1 := T.weightAt x1
            if rem1 ≥ w1 then (T.eval x1, rem1 - w1, false)
            else (x1, rem1, true)
          else (x1, rem1, false)
        if stop2 then { st with x := x2, rem := rem2, done := true }
        else
          let entries := A.map fun j => (T.topPos j - q * TT, T.lens.getD j 0)
          let rec_ := UndoRec.botAcc entries TT wB q
          let T' : WeightedIIET :=
            { T with lens := T.lens.set bId (b - q * TT), wts := addWeights T.wts A (q * wB) }
          { iet := T', x := x2, rem := rem2, done := false, stack := rec_ :: st.stack } := by
    simp only [rvStep_def]
    rw [hdone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htop, hbot]
    dsimp only
    rw [ite_eq_right hne, ite_eq_right hnot_top, ite_eq_left hcond]
  rw [hrv]
  by_cases hstop1 : (st.x ≥ Mnew ∧ st.x < M - TT) ∧
      ¬ (st.rem ≥ ((M - TT - 1 - st.x) / TT + 1) * wB)
  · rcases hstop1 with ⟨⟨hx_ge, hx_lt_MT⟩, hrem_lt⟩
    simp only [hx_ge, hx_lt_MT, and_self, hrem_lt, ↓reduceIte]
    set t := st.rem / wB
    have ht_le : t ≤ (M - TT - 1 - st.x) / TT := by
      have : t < (M - TT - 1 - st.x) / TT + 1 := by
        by_contra hc
        have hmul : ((M - TT - 1 - st.x) / TT + 1) * wB ≤ t * wB :=
          Nat.mul_le_mul_right wB (by omega)
        have hdm : t * wB ≤ st.rem := Nat.div_mul_le_self st.rem wB
        omega
      omega
    have htT_le : t * TT ≤ M - TT - 1 - st.x :=
      le_trans (Nat.mul_le_mul_right TT ht_le) (Nat.div_mul_le_self _ TT)
    have hx1_lt : st.x + t * TT < M - TT := by omega
    have hstep_t := iterate_mul_shift hshift_b t st.x (by omega)
      (by intro _; rw [Nat.sub_one_mul]; omega)
    have hev := T.eval_eq_of_mem hV (x := st.x + t * TT) hb_mem (by rw [htp_b]; omega)
      (by rw [htp_b]; dsimp only [b, M, TT] at *; omega)
    refine ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le,
      le_trans (Nat.mod_le _ _) hrem_le, show st.x + t * TT < M by omega, ?_, hstack, ?_⟩
    · intro _; dsimp only; rw [hev.2]; exact Nat.mod_lt _ hwB_pos
    · have hdiv := (Nat.div_add_mod st.rem wB).symm
      rw [← hiter]
      conv_rhs => rw [hdiv, Nat.add_comm (wB * t), Function.iterate_add_apply, Nat.mul_comm wB t,
        hstep_t]
  · set x1 := if st.x ≥ Mnew ∧ st.x < M - TT then
      st.x + ((M - TT - 1 - st.x) / TT + 1) * TT else st.x
    set rem1 := if st.x ≥ Mnew ∧ st.x < M - TT then
      st.rem - ((M - TT - 1 - st.x) / TT + 1) * wB else st.rem
    have hbr1 : (if st.x ≥ Mnew ∧ st.x < M - TT then
        if st.rem ≥ ((M - TT - 1 - st.x) / TT + 1) * wB then
          (st.x + ((M - TT - 1 - st.x) / TT + 1) * TT,
            st.rem - ((M - TT - 1 - st.x) / TT + 1) * wB, false)
        else (st.x + (st.rem / wB) * TT, st.rem % wB, true)
      else (st.x, st.rem, false)) = (x1, rem1, false) := by
      by_cases h1 : st.x ≥ Mnew ∧ st.x < M - TT
      · have h2 : st.rem ≥ ((M - TT - 1 - st.x) / TT + 1) * wB := by
          by_contra hc; exact hstop1 ⟨h1, hc⟩
        simp [h1, h2, x1, rem1]
      · simp [h1, x1, rem1]
    rw [hbr1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx1_props : x1 < M ∧ (x1 < Mnew ∨ M - TT ≤ x1) ∧ rem1 ≤ st.rem ∧
        I₀.eval^[rem1] x1 = I₀.eval^[n₀] x₀ := by
      by_cases h1 : st.x ≥ Mnew ∧ st.x < M - TT
      · have h2 : st.rem ≥ ((M - TT - 1 - st.x) / TT + 1) * wB := by
          by_contra hc; exact hstop1 ⟨h1, hc⟩
        set need := (M - TT - 1 - st.x) / TT + 1
        have hlt_need : M - TT - 1 - st.x < need * TT := by
          have := Nat.lt_div_mul_add (a := M - TT - 1 - st.x) hcond'.2
          dsimp only [need]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hpred : (need - 1) * TT ≤ M - TT - 1 - st.x := by
          simpa [need] using Nat.div_mul_le_self (M - TT - 1 - st.x) TT
        have hneed_split : need * TT = (need - 1) * TT + TT := by
          dsimp only [need]; rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
        have hstep_n := iterate_mul_shift hshift_b need st.x (by omega) (by intro _; omega)
        have hx1_eq : x1 = st.x + need * TT := by simp [x1, h1, need]
        have hrem1_eq : rem1 = st.rem - need * wB := by simp [rem1, h1, need]
        rw [hx1_eq, hrem1_eq]
        refine ⟨by omega, Or.inr (by omega), Nat.sub_le _ _, ?_⟩
        rw [← hiter]
        conv_rhs =>
          rw [show st.rem = (st.rem - need * wB) + need * wB by omega,
            Function.iterate_add_apply, hstep_n]
      · simp only [x1, rem1, h1, ↓reduceIte]
        exact ⟨hx_lt, by omega, le_rfl, hiter⟩
    by_cases hstop2 : x1 ≥ M - TT ∧ ¬ (rem1 ≥ T.weightAt x1)
    · rcases hstop2 with ⟨hx1_ge, hrem1_lt⟩
      simp only [hx1_ge, hrem1_lt, ↓reduceIte]
      exact ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le,
        le_trans hx1_props.2.2.1 hrem_le, hx1_props.1,
        (fun _ => by change rem1 < T.weightAt x1; omega), hstack, hx1_props.2.2.2⟩
    · set x2 := if x1 ≥ M - TT then T.eval x1 else x1
      set rem2 := if x1 ≥ M - TT then rem1 - T.weightAt x1 else rem1
      have hbr2 : (if x1 ≥ M - TT then
          if rem1 ≥ T.weightAt x1 then (T.eval x1, rem1 - T.weightAt x1, false)
          else (x1, rem1, true)
        else (x1, rem1, false)) = (x2, rem2, false) := by
        by_cases h1 : x1 ≥ M - TT
        · have h2 : rem1 ≥ T.weightAt x1 := by by_contra hc; exact hstop2 ⟨h1, hc⟩
          simp [h1, h2, x2, rem2]
        · simp [h1, x2, rem2]
      rw [hbr2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨htot', hsim', hwsum', hstack'⟩ :=
        botAcc_step_inv ⟨hV, htot_le, hsim⟩ hwsum hstack hbot hcond
      have hx2_props : x2 < Mnew ∧ rem2 ≤ rem1 ∧ I₀.eval^[rem2] x2 = I₀.eval^[n₀] x₀ := by
        by_cases h1 : x1 ≥ M - TT
        · have h2 : rem1 ≥ T.weightAt x1 := by by_contra hc; exact hstop2 ⟨h1, hc⟩
          simp only [x2, rem2, h1, ↓reduceIte]
          refine ⟨hA_eval_lt x1 h1 hx1_props.1, Nat.sub_le _ _, ?_⟩
          rw [← hx1_props.2.2.2]
          conv_rhs =>
            rw [show rem1 = (rem1 - T.weightAt x1) + T.weightAt x1 by omega,
              Function.iterate_add_apply, hsim x1 hx1_props.1]
        · simp only [x2, rem2, h1, ↓reduceIte]
          have hx1_lt_Mnew : x1 < Mnew := by rcases hx1_props.2.1 with h | h <;> omega
          exact ⟨hx1_lt_Mnew, le_rfl, hx1_props.2.2.2⟩
      exact ⟨hsim', hwsum', by simp [hlenL], by simp [length_addWeights, hlenW],
        htop_le, le_trans (le_trans hx2_props.2.1 hx1_props.2.2.1) hrem_le,
        by rw [htot']; exact hx2_props.1, (fun h => by cases h), hstack', hx2_props.2.2⟩


end Papers.arxiv_2112_11607
