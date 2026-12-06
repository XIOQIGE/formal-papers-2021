module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03605.EdgeRemovalRealizationCore
import Mathlib.Data.List.GetD

/-!
# Section 3.2 Core: Typed Gadget LTS, Backward Contradiction, and Forward SSP

Defines the Section 3.2 / 5.2 typed gadget LTS (`EEState`, `EEEvent`, `eeDetLTS`) on
`cleanHSSets H`, proves the shared SSP contradiction `ee_ssp_contradiction` and **Lemma
`lem:edge_removal_ssp_implies_hs`**, and proves the unified forward SSP separation
`ee_subLTS_hasSSP` and **Lemma `lem:edge_removal_hs_implies_ssp`**.

## Main definitions

* `EEState`, `EEEvent`, `eeDetLTS`: typed states, events, and deterministic LTS of Section 3.2.
* `mkEERegion`: region builder on sub-LTSs of `eeDetLTS`.

## Main results

* `ee_ssp_contradiction`: shared SSP contradiction for Sections 3.2 and 5.2.
* `edge_removal_ssp_implies_hs`: **Lemma `lem:edge_removal_ssp_implies_hs`**.
* `ee_subLTS_hasSSP`: unified forward SSP separation for Sections 3.2 and 5.2.
* `edge_removal_hs_implies_ssp`: **Lemma `lem:edge_removal_hs_implies_ssp`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
/-! ### Clean hitting-set properties for Sections 3.2, 4, and 5.2 -/

theorem cleanHSSets_props {H : HittingSetSystem} (hH : H.Hittable) {C : List ℕ}
    (hC : C ∈ cleanHSSets H) :
    1 ≤ C.length ∧ C.Nodup ∧ ∀ x ∈ C, x < H.numElements := by
  obtain ⟨hnd, hlt⟩ := cleanHSSets_nodup hC
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hC
  obtain ⟨Z, hZlt, hZhit⟩ := hH
  obtain ⟨x0, hx0Z, hx0M⟩ := hZhit M hM
  have hmem : x0 ∈ ((List.range H.numElements).filter fun y => M.contains y) :=
    (mem_cleanHSSets_iff H M x0).mpr ⟨hZlt x0 hx0Z, hx0M⟩
  have hpos : 0 < ((List.range H.numElements).filter fun y => M.contains y).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
  exact ⟨hpos, hnd, hlt⟩

/-! ### Typed Section 3.2 / 5.2 gadget LTS -/

/-- States of the Section 3.2 / 5.2 gadget LTS `A`. -/
inductive EEState (n : ℕ) (Cs : List (List ℕ)) : Type where
  | init
  | t (i : Fin Cs.length) (j : Fin (n + 1)) (k : Fin (Cs[i.1].length + 2))
  | d (i : Fin Cs.length) (j : Fin (n + 1)) (k : Fin (Cs[i.1].length + 1))
  | f (r : Fin n) (b : Fin 2)
  deriving DecidableEq

/-- Events of the Section 3.2 / 5.2 gadget LTS `A`. -/
inductive EEEvent (n : ℕ) (Cs : List (List ℕ)) : Type where
  | var (r : Fin n)
  | a
  | kEv (i : Fin Cs.length)
  | u (i : Fin Cs.length) (j : Fin (n + 1))
  | v (i : Fin Cs.length) (j : Fin (n + 1))
  | w (r : Fin n)
  deriving DecidableEq

instance (n : ℕ) (Cs : List (List ℕ)) : Finite (EEState n Cs) := by
  let enc : EEState n Cs →
      Unit ⊕ (Σ i : Fin Cs.length, Fin (n + 1) × Fin (Cs[i.1].length + 2)) ⊕
        (Σ i : Fin Cs.length, Fin (n + 1) × Fin (Cs[i.1].length + 1)) ⊕
        (Fin n × Fin 2)
    | .init => Sum.inl ()
    | .t i j k => Sum.inr (Sum.inl ⟨i, j, k⟩)
    | .d i j k => Sum.inr (Sum.inr (Sum.inl ⟨i, j, k⟩))
    | .f r b => Sum.inr (Sum.inr (Sum.inr (r, b)))
  exact Finite.of_injective enc fun x y h => by
    cases x <;> cases y <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq,
      Prod.mk.injEq, reduceCtorEq] at h
    · rfl
    · rcases h with ⟨rfl, h'⟩
      simp only [heq_eq_eq, Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, h'⟩
      simp only [heq_eq_eq, Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl⟩; rfl

instance (n : ℕ) (Cs : List (List ℕ)) : Finite (EEEvent n Cs) := by
  let enc : EEEvent n Cs →
      Fin n ⊕ Unit ⊕ Fin Cs.length ⊕ (Fin Cs.length × Fin (n + 1)) ⊕
        (Fin Cs.length × Fin (n + 1)) ⊕ Fin n
    | .var r => Sum.inl r
    | .a => Sum.inr (Sum.inl ())
    | .kEv i => Sum.inr (Sum.inr (Sum.inl i))
    | .u i j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))
    | .v i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    | .w r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
  exact Finite.of_injective enc fun x y h => by
    cases x <;> cases y <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    · exact congrArg EEEvent.var h
    · rfl
    · exact congrArg EEEvent.kEv h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl⟩; rfl
    · exact congrArg EEEvent.w h

/-- The `k`-th event along path gadget `T_{i,j}` (`0 ≤ k < m_i + 1`):
`k = 0 ↦ k_i`, `1 ≤ k ≤ m_i ↦ var(C_i[k - 1])`. -/
@[expose] def eeTStepEvent {n : ℕ} {Cs : List (List ℕ)}
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : ℕ) (hk : k < Cs[i.1].length + 1) : EEEvent n Cs :=
  if hk0 : k = 0 then .kEv i
  else
    .var ⟨Cs[i.1][k - 1]'(by omega),
      (hbd Cs[i.1] (List.getElem_mem i.2)).2 _ (List.getElem_mem _)⟩

theorem eeTStepEvent_eq_dite {n : ℕ} {Cs : List (List ℕ)}
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : ℕ) (hk : k < Cs[i.1].length + 1) :
    eeTStepEvent hbd i k hk =
      if hk0 : k = 0 then .kEv i
      else
        .var ⟨Cs[i.1][k - 1]'(by omega),
          (hbd Cs[i.1] (List.getElem_mem i.2)).2 _ (List.getElem_mem _)⟩ :=
  rfl

/-- The Section 3.2 / 5.2 deterministic LTS `A`. -/
@[expose] def eeDetLTS (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n) :
    DetLTS (EEState n Cs) (EEEvent n Cs) where
  init := .init
  delta s e :=
    match s with
    | .init =>
      match e with
      | .u i j => some (.t i j ⟨0, by omega⟩)
      | .v i j => some (.d i j ⟨0, by omega⟩)
      | .w r => some (.f r 0)
      | _ => none
    | .t i j k =>
      if hk : k.1 < Cs[i.1].length + 1 then
        if e = eeTStepEvent hbd i k.1 hk then some (.t i j ⟨k.1 + 1, by omega⟩) else none
      else none
    | .d i j k =>
      if hk : k.1 < Cs[i.1].length then
        if e = .a then some (.d i j ⟨k.1 + 1, by omega⟩) else none
      else
        if e = .kEv i then some (.d i j ⟨0, by omega⟩) else none
    | .f r b =>
      if b.1 = 0 then
        match e with
        | .var r' => if r' = r then some (.f r 1) else none
        | .a => some (.f r 1)
        | _ => none
      else none

theorem eeDetLTS_delta_init (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n) (e : EEEvent n Cs) :
    (eeDetLTS n Cs hbd).delta .init e =
      match e with
      | .u i j => some (.t i j ⟨0, by omega⟩)
      | .v i j => some (.d i j ⟨0, by omega⟩)
      | .w r => some (.f r 0)
      | _ => none :=
  rfl

theorem eeDetLTS_delta_t (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (j : Fin (n + 1)) (k : Fin (Cs[i.1].length + 2)) (e : EEEvent n Cs) :
    (eeDetLTS n Cs hbd).delta (.t i j k) e =
      if hk : k.1 < Cs[i.1].length + 1 then
        if e = eeTStepEvent hbd i k.1 hk then some (.t i j ⟨k.1 + 1, by omega⟩) else none
      else none :=
  rfl

theorem eeDetLTS_delta_d (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (j : Fin (n + 1)) (k : Fin (Cs[i.1].length + 1)) (e : EEEvent n Cs) :
    (eeDetLTS n Cs hbd).delta (.d i j k) e =
      if hk : k.1 < Cs[i.1].length then
        if e = .a then some (.d i j ⟨k.1 + 1, by omega⟩) else none
      else
        if e = .kEv i then some (.d i j ⟨0, by omega⟩) else none :=
  rfl

theorem eeDetLTS_delta_f (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (r : Fin n) (b : Fin 2) (e : EEEvent n Cs) :
    (eeDetLTS n Cs hbd).delta (.f r b) e =
      if b.1 = 0 then
        match e with
        | .var r' => if r' = r then some (.f r 1) else none
        | .a => some (.f r 1)
        | _ => none
      else none :=
  rfl

theorem eeDetLTS_isReachable (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n) :
    (eeDetLTS n Cs hbd).IsReachable := by
  intro s
  cases s with
  | init => exact ⟨[], (eeDetLTS n Cs hbd).path_refl _⟩
  | f r b =>
    fin_cases b
    · exact ⟨[.w r], (eeDetLTS n Cs hbd).path_single rfl⟩
    · exact ⟨[.w r, .a],
        (eeDetLTS n Cs hbd).path_cons rfl ((eeDetLTS n Cs hbd).path_single rfl)⟩
  | t i j k =>
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => exact ⟨[.u i j], (eeDetLTS n Cs hbd).path_single rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      have hk' : k < Cs[i.1].length + 1 := by omega
      have hstep : (eeDetLTS n Cs hbd).HasEdge (.t i j ⟨k, by omega⟩)
          (eeTStepEvent hbd i k hk') (.t i j ⟨k + 1, hk⟩) := by
        simp only [DetLTS.hasEdge_iff, eeDetLTS, hk', ↓reduceDIte, ↓reduceIte]
      exact ⟨w ++ [eeTStepEvent hbd i k hk'],
        (eeDetLTS n Cs hbd).path_comp hw ((eeDetLTS n Cs hbd).path_single hstep)⟩
  | d i j k =>
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => exact ⟨[.v i j], (eeDetLTS n Cs hbd).path_single rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      have hk' : k < Cs[i.1].length := by omega
      have hstep : (eeDetLTS n Cs hbd).HasEdge (.d i j ⟨k, by omega⟩)
          .a (.d i j ⟨k + 1, hk⟩) := by
        simp only [DetLTS.hasEdge_iff, eeDetLTS, hk', ↓reduceDIte, ↓reduceIte]
      exact ⟨w ++ [.a],
        (eeDetLTS n Cs hbd).path_comp hw ((eeDetLTS n Cs hbd).path_single hstep)⟩

/-! ### Lemma `lem:edge_removal_ssp_implies_hs` -/

/-- Core SSP contradiction lemma shared by Section 3.2 (edge removal) and Section 5.2 (state
removal): if in a sub-LTS `B` with SSP, some copy `T_{i,jT}` is intact, some cycle `D_{i,jD}` is
intact, and every `F_r` for `r ∈ C_i` is intact, then `False`. -/
theorem ee_ssp_contradiction {n : ℕ} {Cs : List (List ℕ)}
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    {B : SubLTS (eeDetLTS n Cs hbd)} (hSSP : B.toDetLTS.HasSSP)
    (i : Fin Cs.length) (jT jD : Fin (n + 1))
    (hT : ∀ (k : ℕ) (hk : k < Cs[i.1].length + 1),
      B.HasEdge (.t i jT ⟨k, by omega⟩) (eeTStepEvent hbd i k hk)
        (.t i jT ⟨k + 1, by omega⟩))
    (hDa : ∀ (k : ℕ) (hk : k < Cs[i.1].length),
      B.HasEdge (.d i jD ⟨k, by omega⟩) .a (.d i jD ⟨k + 1, by omega⟩))
    (hDk : B.HasEdge (.d i jD ⟨Cs[i.1].length, by omega⟩) (.kEv i)
      (.d i jD ⟨0, by omega⟩))
    (hF : ∀ r : Fin n, r.1 ∈ Cs[i.1] →
      B.HasEdge (.f r 0) (.var r) (.f r 1) ∧ B.HasEdge (.f r 0) .a (.f r 1)) :
    False := by
  have hm1 : 1 ≤ Cs[i.1].length := (hbd _ (List.getElem_mem i.2)).1
  have ht0_st : EEState.t i jT ⟨0, by omega⟩ ∈ B.states :=
    (B.delta_mem _ _ _ (hT 0 (by omega))).1
  have htend_st : EEState.t i jT ⟨Cs[i.1].length + 1, by omega⟩ ∈ B.states :=
    (B.delta_mem _ _ _ (hT Cs[i.1].length (by omega))).2.2
  have hne : (⟨EEState.t i jT ⟨0, by omega⟩, ht0_st⟩ : B.states) ≠
      ⟨EEState.t i jT ⟨Cs[i.1].length + 1, by omega⟩, htend_st⟩ := by
    intro h
    have hval := congrArg (fun x : B.states => x.1) h
    simp only [EEState.t.injEq, true_and, heq_eq_eq, Fin.mk.injEq] at hval
    omega
  obtain ⟨R, hR⟩ := hSSP _ _ hne
  have ha_ev : EEEvent.a ∈ B.events := (B.delta_mem _ _ _ (hDa 0 (by omega))).2.1
  have hk_ev : EEEvent.kEv i ∈ B.events := (B.delta_mem _ _ _ hDk).2.1
  -- Step 1: Effect along `D_{i,jD}` gives `R.effect (kEv i) = -m_i * R.effect a`.
  have hD_walk : ∀ (k : ℕ) (hk : k ≤ Cs[i.1].length)
      (h0 : EEState.d i jD ⟨0, by omega⟩ ∈ B.states)
      (hk_st : EEState.d i jD ⟨k, by omega⟩ ∈ B.states),
      (R.sup ⟨.d i jD ⟨k, by omega⟩, hk_st⟩ : ℤ) =
        (R.sup ⟨.d i jD ⟨0, by omega⟩, h0⟩ : ℤ) + (k : ℤ) * R.effect ⟨.a, ha_ev⟩ := by
    intro k
    induction k with
    | zero => intro _ h0 hk_st; simp
    | succ k ih =>
      intro hk h0 hk_st
      have htr := hDa k (by omega)
      have hm := B.delta_mem _ _ _ htr
      have htr' : B.toDetLTS.HasEdge ⟨.d i jD ⟨k, by omega⟩, hm.1⟩ ⟨.a, ha_ev⟩
          ⟨.d i jD ⟨k + 1, by omega⟩, hk_st⟩ :=
        (SubLTS.toDetLTS_hasEdge_iff B ..).mpr htr
      have hle := R.edge_le _ _ _ htr'
      have heq := R.edge_eq _ _ _ htr'
      have ih' := ih (by omega) h0 hm.1
      have hmul : ((k : ℤ) + 1) * R.effect ⟨.a, ha_ev⟩ =
          (k : ℤ) * R.effect ⟨.a, ha_ev⟩ + R.effect ⟨.a, ha_ev⟩ := by ring
      simp only [Region.effect_eq] at ih' hmul ⊢
      push_cast
      omega
  have hd0_st : EEState.d i jD ⟨0, by omega⟩ ∈ B.states := (B.delta_mem _ _ _ hDk).2.2
  have hdm_st : EEState.d i jD ⟨Cs[i.1].length, by omega⟩ ∈ B.states :=
    (B.delta_mem _ _ _ hDk).1
  have hD_end := hD_walk Cs[i.1].length le_rfl hd0_st hdm_st
  have hDk_tr' : B.toDetLTS.HasEdge ⟨.d i jD ⟨Cs[i.1].length, by omega⟩, hdm_st⟩
      ⟨.kEv i, hk_ev⟩ ⟨.d i jD ⟨0, by omega⟩, hd0_st⟩ :=
    (SubLTS.toDetLTS_hasEdge_iff B ..).mpr hDk
  have hDk_le := R.edge_le _ _ _ hDk_tr'
  have hDk_eq := R.edge_eq _ _ _ hDk_tr'
  have heff_k : R.effect ⟨.kEv i, hk_ev⟩ = -((Cs[i.1].length : ℤ) * R.effect ⟨.a, ha_ev⟩) := by
    have hmul_eq : (R.sup ⟨.d i jD ⟨Cs[i.1].length, by omega⟩, hdm_st⟩ : ℤ) =
        (R.sup ⟨.d i jD ⟨0, by omega⟩, hd0_st⟩ : ℤ) +
          (Cs[i.1].length : ℤ) * R.effect ⟨.a, ha_ev⟩ := hD_end
    have hstep_k : (R.sup ⟨.d i jD ⟨0, by omega⟩, hd0_st⟩ : ℤ) =
        (R.sup ⟨.d i jD ⟨Cs[i.1].length, by omega⟩, hdm_st⟩ : ℤ) + R.effect ⟨.kEv i, hk_ev⟩ := by
      simp only [Region.effect_eq]; omega
    omega
  -- Step 2: Every `r ∈ C_i` has `R.effect (var r) = R.effect a` via `F_r`.
  have heff_var : ∀ (r : Fin n) (hr : r.1 ∈ Cs[i.1]) (hev : EEEvent.var r ∈ B.events),
      R.effect ⟨.var r, hev⟩ = R.effect ⟨.a, ha_ev⟩ := by
    intro r hr hev
    obtain ⟨h1, h2⟩ := hF r hr
    have hm1 := B.delta_mem _ _ _ h1
    have hm2 := B.delta_mem _ _ _ h2
    have h1' : B.toDetLTS.HasEdge ⟨.f r 0, hm1.1⟩ ⟨.var r, hev⟩ ⟨.f r 1, hm1.2.2⟩ :=
      (SubLTS.toDetLTS_hasEdge_iff B ..).mpr h1
    have h2' : B.toDetLTS.HasEdge ⟨.f r 0, hm2.1⟩ ⟨.a, ha_ev⟩ ⟨.f r 1, hm2.2.2⟩ :=
      (SubLTS.toDetLTS_hasEdge_iff B ..).mpr h2
    have le1 := R.edge_le _ _ _ h1'
    have eq1 := R.edge_eq _ _ _ h1'
    have le2 := R.edge_le _ _ _ h2'
    have eq2 := R.edge_eq _ _ _ h2'
    simp only [Region.effect_eq]
    omega
  -- Step 3: Effect along `T_{i,jT}` gives `R.sup t_{m_i+1} = R.sup t_0`.
  have ht1_st : EEState.t i jT ⟨1, by omega⟩ ∈ B.states :=
    (B.delta_mem _ _ _ (hT 0 (by omega))).2.2
  have hT_step0 : (R.sup ⟨.t i jT ⟨1, by omega⟩, ht1_st⟩ : ℤ) =
      (R.sup ⟨.t i jT ⟨0, by omega⟩, ht0_st⟩ : ℤ) + R.effect ⟨.kEv i, hk_ev⟩ := by
    have htr0 : B.HasEdge (.t i jT ⟨0, by omega⟩) (.kEv i) (.t i jT ⟨1, by omega⟩) := by
      simpa [eeTStepEvent] using hT 0 (by omega)
    have htr0' : B.toDetLTS.HasEdge ⟨.t i jT ⟨0, by omega⟩, ht0_st⟩ ⟨.kEv i, hk_ev⟩
        ⟨.t i jT ⟨1, by omega⟩, ht1_st⟩ :=
      (SubLTS.toDetLTS_hasEdge_iff B ..).mpr htr0
    have le0 := R.edge_le _ _ _ htr0'
    have eq0 := R.edge_eq _ _ _ htr0'
    simp only [Region.effect_eq]
    omega
  have hT_walk : ∀ (k : ℕ) (hk : k ≤ Cs[i.1].length)
      (hk_st : EEState.t i jT ⟨k + 1, by omega⟩ ∈ B.states),
      (R.sup ⟨.t i jT ⟨k + 1, by omega⟩, hk_st⟩ : ℤ) =
        (R.sup ⟨.t i jT ⟨1, by omega⟩, ht1_st⟩ : ℤ) + (k : ℤ) * R.effect ⟨.a, ha_ev⟩ := by
    intro k
    induction k with
    | zero => intro _ hk_st; simp
    | succ k ih =>
      intro hk hk_st
      have htr := hT (k + 1) (by omega)
      have hr_lt : Cs[i.1][k]'(by omega) < n :=
        (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem _)
      let r : Fin n := ⟨Cs[i.1][k]'(by omega), hr_lt⟩
      have htr_var : B.HasEdge (.t i jT ⟨k + 1, by omega⟩) (.var r)
          (.t i jT ⟨k + 2, by omega⟩) := by
        simpa [eeTStepEvent, r] using htr
      have hm := B.delta_mem _ _ _ htr_var
      have htr' : B.toDetLTS.HasEdge ⟨.t i jT ⟨k + 1, by omega⟩, hm.1⟩ ⟨.var r, hm.2.1⟩
          ⟨.t i jT ⟨k + 2, by omega⟩, hk_st⟩ :=
        (SubLTS.toDetLTS_hasEdge_iff B ..).mpr htr_var
      have hle := R.edge_le _ _ _ htr'
      have heq := R.edge_eq _ _ _ htr'
      have heff_r := heff_var r (List.getElem_mem (by omega)) hm.2.1
      have ih' := ih (by omega) hm.1
      have hstep : (R.sup ⟨.t i jT ⟨k + 2, by omega⟩, hk_st⟩ : ℤ) =
          (R.sup ⟨.t i jT ⟨k + 1, by omega⟩, hm.1⟩ : ℤ) + R.effect ⟨.var r, hm.2.1⟩ := by
        simp only [Region.effect_eq]; omega
      rw [hstep, ih', heff_r]; push_cast; ring
  have hT_end := hT_walk Cs[i.1].length le_rfl htend_st
  have hsup_eq : (R.sup ⟨.t i jT ⟨Cs[i.1].length + 1, by omega⟩, htend_st⟩ : ℤ) =
      (R.sup ⟨.t i jT ⟨0, by omega⟩, ht0_st⟩ : ℤ) := by
    omega
  exact hR (Int.ofNat.inj hsup_eq.symm)

/-- **Lemma `lem:edge_removal_ssp_implies_hs`**: If `B` is an edge removal of `eeDetLTS` removing
at most `n = H.numElements` edges and having the SSP, then the set `Z` of elements `r < n` whose
synchronizer gadget `F_r` lost at least one edge is a hitting set of `H` with `Z.card ≤ |K|`. -/
theorem edge_removal_ssp_implies_hs {H : HittingSetSystem} (_hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {B : SubLTS (eeDetLTS H.numElements (cleanHSSets H) hbd)}
    (_hBe : B.IsEdgeRemoval) (hcard : B.removedEdges.ncard ≤ H.numElements)
    (hSSP : B.toDetLTS.HasSSP) :
    ∃ Z : Finset ℕ, Z ⊆ Finset.range H.numElements ∧
      (∀ r (hr : r < H.numElements), r ∈ Z ↔
        ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) ∨
        ¬ B.HasEdge (.f ⟨r, hr⟩ 0) .a (.f ⟨r, hr⟩ 1)) ∧
      H.IsHittingSet Z ∧ Z.card ≤ B.removedEdges.ncard := by
  classical
  let Z : Finset ℕ := (Finset.range H.numElements).filter fun r =>
    if hr : r < H.numElements then
      ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) ∨
      ¬ B.HasEdge (.f ⟨r, hr⟩ 0) .a (.f ⟨r, hr⟩ 1)
    else false
  have hZmem : ∀ r (hr : r < H.numElements), r ∈ Z ↔
      ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) ∨
      ¬ B.HasEdge (.f ⟨r, hr⟩ 0) .a (.f ⟨r, hr⟩ 1) := by
    intro r hr; simp [Z, hr]
  have hZcard : Z.card ≤ B.removedEdges.ncard := by
    let g : ℕ → EEState H.numElements (cleanHSSets H) ×
        EEEvent H.numElements (cleanHSSets H) × EEState H.numElements (cleanHSSets H) := fun r =>
      if hr : r < H.numElements then
        if ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) then
          (.f ⟨r, hr⟩ 0, .var ⟨r, hr⟩, .f ⟨r, hr⟩ 1)
        else (.f ⟨r, hr⟩ 0, .a, .f ⟨r, hr⟩ 1)
      else (.init, .a, .init)
    have hsub : g '' (Z : Set ℕ) ⊆ B.removedEdges := by
      rintro _ ⟨r, hrZ, rfl⟩
      have hf := Finset.mem_filter.mp (Finset.mem_coe.mp hrZ)
      have hr : r < H.numElements := Finset.mem_range.mp hf.1
      have hor : ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) ∨
          ¬ B.HasEdge (.f ⟨r, hr⟩ 0) .a (.f ⟨r, hr⟩ 1) := by simpa [hr] using hf.2
      simp only [g, hr, ↓reduceDIte]
      split_ifs with h1
      · change (eeDetLTS H.numElements (cleanHSSets H) hbd).HasEdge _ _ _ ∧ ¬ B.HasEdge _ _ _
        exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS], hor.resolve_left (not_not.mpr h1)⟩
      · change (eeDetLTS H.numElements (cleanHSSets H) hbd).HasEdge _ _ _ ∧ ¬ B.HasEdge _ _ _
        exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS], h1⟩
    have hinj : Set.InjOn g (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < H.numElements :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      have h2 : r₂ < H.numElements :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
      simp only [g, h1, h2, ↓reduceDIte] at heq
      have hsrc := congrArg Prod.fst heq
      split_ifs at hsrc <;> simp only [EEState.f.injEq, Fin.mk.injEq] at hsrc <;> exact hsrc.1
    calc Z.card = (Z : Set ℕ).ncard := (Set.ncard_coe_finset Z).symm
      _ = (g '' (Z : Set ℕ)).ncard := hinj.ncard_image.symm
      _ ≤ B.removedEdges.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨Z, Finset.filter_subset _ _, hZmem,
    ⟨fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1, ?_⟩, hZcard⟩
  intro M hM
  obtain ⟨i_idx, hi_lt, hi_eq⟩ := List.getElem_of_mem hM
  have hiC : i_idx < (cleanHSSets H).length := by simpa [cleanHSSets_eq_map] using hi_lt
  let i : Fin (cleanHSSets H).length := ⟨i_idx, hiC⟩
  -- Pigeonhole 1: some `jT < n + 1` has all edges of `T_{i, jT}` intact.
  have hex_T : ∃ jT : Fin (H.numElements + 1),
      ∀ (k : ℕ) (hk : k < (cleanHSSets H)[i.1].length + 1),
        B.HasEdge (.t i jT ⟨k, by omega⟩) (eeTStepEvent hbd i k hk)
          (.t i jT ⟨k + 1, by omega⟩) := by
    by_contra hall
    push Not at hall
    have hbad : ∀ j : Fin (H.numElements + 1),
        ∃ k : ℕ, ∃ hk : k < (cleanHSSets H)[i.1].length + 1,
          (EEState.t i j ⟨k, by omega⟩, eeTStepEvent hbd i k hk,
            EEState.t i j ⟨k + 1, by omega⟩) ∈ B.removedEdges := by
      intro j
      obtain ⟨k, hk, hnot⟩ := hall j
      refine ⟨k, hk, ?_⟩
      change (eeDetLTS ..).HasEdge _ _ _ ∧ ¬ B.HasEdge _ _ _
      exact ⟨by simp only [DetLTS.hasEdge_iff, eeDetLTS, hk, ↓reduceDIte, ↓reduceIte], hnot⟩
    choose! k hk hmem using hbad
    let g : Fin (H.numElements + 1) → _ := fun j =>
      (EEState.t i j ⟨k j, by have := hk j; omega⟩, eeTStepEvent hbd i (k j) (hk j),
        EEState.t i j ⟨k j + 1, by have := hk j; omega⟩)
    have hinj : Function.Injective g := fun j₁ j₂ heq => by
      simp only [g, Prod.mk.injEq, EEState.t.injEq] at heq; exact heq.1.2.1
    have hle : (Set.range g).ncard ≤ B.removedEdges.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem) (Set.toFinite _)
    have hrg : (Set.range g).ncard = H.numElements + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  -- Pigeonhole 2: some `jD < n + 1` has all edges of `D_{i, jD}` intact.
  have hex_D : ∃ jD : Fin (H.numElements + 1),
      (∀ (k : ℕ) (hk : k < (cleanHSSets H)[i.1].length),
        B.HasEdge (.d i jD ⟨k, by omega⟩) .a (.d i jD ⟨k + 1, by omega⟩)) ∧
      B.HasEdge (.d i jD ⟨(cleanHSSets H)[i.1].length, by omega⟩) (.kEv i)
        (.d i jD ⟨0, by omega⟩) := by
    by_contra hall
    push Not at hall
    have hbad : ∀ j : Fin (H.numElements + 1),
        ∃ e ∈ B.removedEdges, ∃ k, e.1 = EEState.d i j k := by
      intro j
      by_cases ha : ∀ (k : ℕ) (hk : k < (cleanHSSets H)[i.1].length),
          B.HasEdge (.d i j ⟨k, by omega⟩) .a (.d i j ⟨k + 1, by omega⟩)
      · have hnk := hall j ha
        refine ⟨(.d i j ⟨(cleanHSSets H)[i.1].length, by omega⟩, .kEv i, .d i j ⟨0, by omega⟩),
          ?_, _, rfl⟩
        change (eeDetLTS ..).HasEdge _ _ _ ∧ ¬ B.HasEdge _ _ _
        exact ⟨by simp only [DetLTS.hasEdge_iff, eeDetLTS, lt_irrefl, ↓reduceDIte, ↓reduceIte], hnk⟩
      · push Not at ha
        obtain ⟨k, hk, hna⟩ := ha
        refine ⟨(.d i j ⟨k, by omega⟩, .a, .d i j ⟨k + 1, by omega⟩), ?_, _, rfl⟩
        change (eeDetLTS ..).HasEdge _ _ _ ∧ ¬ B.HasEdge _ _ _
        exact ⟨by simp only [DetLTS.hasEdge_iff, eeDetLTS, hk, ↓reduceDIte, ↓reduceIte], hna⟩
    choose! g hg_mem hg_src using hbad
    have hinj : Function.Injective g := fun j₁ j₂ heq => by
      obtain ⟨k₁, h1⟩ := hg_src j₁
      obtain ⟨k₂, h2⟩ := hg_src j₂
      have hsrc := congrArg Prod.fst heq
      rw [h1, h2] at hsrc
      simp only [EEState.d.injEq] at hsrc
      exact hsrc.2.1
    have hle : (Set.range g).ncard ≤ B.removedEdges.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hg_mem) (Set.toFinite _)
    have hrg : (Set.range g).ncard = H.numElements + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  obtain ⟨jT, hT⟩ := hex_T
  obtain ⟨jD, hDa, hDk⟩ := hex_D
  by_contra hnot_hit
  push Not at hnot_hit
  refine ee_ssp_contradiction hbd hSSP i jT jD hT hDa hDk fun r hrC => ?_
  have hrM : r.1 ∈ M := by
    have hC_eq : (cleanHSSets H)[i.1] =
        (List.range H.numElements).filter fun y => M.contains y := by
      simp only [cleanHSSets_eq_map, i, List.getElem_map, hi_eq]
    rw [hC_eq] at hrC
    exact ((mem_cleanHSSets_iff H M r.1).mp hrC).2
  have hnotZ : r.1 ∉ Z := fun hz => hnot_hit r.1 hz hrM
  have hboth := mt (hZmem r.1 r.2).mpr hnotZ
  push Not at hboth
  exact hboth

/-! ### Lemma `lem:edge_removal_hs_implies_ssp` -/

/-- Helper constructing a `Region` on any sub-LTS `B` of `eeDetLTS`. -/
def mkEERegion {n : ℕ} {Cs : List (List ℕ)}
    {hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n}
    {B : SubLTS (eeDetLTS n Cs hbd)}
    (hsub : ∀ s e s', B.HasEdge s e s' → (eeDetLTS n Cs hbd).HasEdge s e s')
    (supI : ℕ)
    (supT : Fin Cs.length → Fin (n + 1) → ℕ → ℕ)
    (supD : Fin Cs.length → Fin (n + 1) → ℕ → ℕ)
    (supF : Fin n → Fin 2 → ℕ)
    (conInt proInt : EEEvent n Cs → ℕ)
    (hT_ok : ∀ i j (k : ℕ) (hk : k < Cs[i.1].length + 1),
      B.HasEdge (.t i j ⟨k, Nat.lt_succ_of_lt hk⟩) (eeTStepEvent hbd i k hk)
        (.t i j ⟨k + 1, Nat.succ_lt_succ hk⟩) →
      conInt (eeTStepEvent hbd i k hk) ≤ supT i j k ∧
      supT i j (k + 1) =
        supT i j k - conInt (eeTStepEvent hbd i k hk) + proInt (eeTStepEvent hbd i k hk))
    (hDa_ok : ∀ i j (k : ℕ) (hk : k < Cs[i.1].length),
      B.HasEdge (.d i j ⟨k, Nat.lt_succ_of_lt hk⟩) .a (.d i j ⟨k + 1, Nat.succ_lt_succ hk⟩) →
      conInt .a ≤ supD i j k ∧ supD i j (k + 1) = supD i j k - conInt .a + proInt .a)
    (hDk_ok : ∀ i j,
      B.HasEdge (.d i j ⟨Cs[i.1].length, Nat.lt_succ_self _⟩) (.kEv i)
        (.d i j ⟨0, Nat.zero_lt_succ _⟩) →
      conInt (.kEv i) ≤ supD i j Cs[i.1].length ∧
      supD i j 0 = supD i j Cs[i.1].length - conInt (.kEv i) + proInt (.kEv i))
    (hFx_ok : ∀ r : Fin n, B.HasEdge (.f r 0) (.var r) (.f r 1) →
      conInt (.var r) ≤ supF r 0 ∧
      supF r 1 = supF r 0 - conInt (.var r) + proInt (.var r))
    (hFa_ok : ∀ r : Fin n, B.HasEdge (.f r 0) .a (.f r 1) →
      conInt .a ≤ supF r 0 ∧
      supF r 1 = supF r 0 - conInt .a + proInt .a) :
    Region B.toDetLTS where
  sup s :=
    match s.1 with
    | .init => supI
    | .t i j k => supT i j k.1
    | .d i j k => supD i j k.1
    | .f r b => supF r b
  con e :=
    match e.1 with
    | .u i j => supI - supT i j 0
    | .v i j => supI - supD i j 0
    | .w r => supI - supF r 0
    | e' => conInt e'
  pro e :=
    match e.1 with
    | .u i j => supT i j 0 - supI
    | .v i j => supD i j 0 - supI
    | .w r => supF r 0 - supI
    | e' => proInt e'
  edge_le s e s' htr := by
    have hB : B.HasEdge s.1 e.1 s'.1 := (SubLTS.toDetLTS_hasEdge_iff B s e s').mp htr
    have hA := hsub _ _ _ hB
    rcases s with ⟨s, hs⟩; rcases e with ⟨e, he⟩; rcases s' with ⟨s', hs'⟩
    cases s with
    | init =>
      cases e <;> simp only [DetLTS.hasEdge_iff, eeDetLTS, Option.some.injEq, reduceCtorEq] at hA
      all_goals dsimp only; omega
    | t i j k =>
      simp only [DetLTS.hasEdge_iff, eeDetLTS] at hA
      split_ifs at hA with hk heq
      · simp only [Option.some.injEq] at hA
        subst hA; subst heq
        have hstep := (hT_ok i j k.1 hk hB).1
        dsimp only [eeTStepEvent] at hstep ⊢
        split_ifs at hstep ⊢ <;> exact hstep
    | d i j k =>
      simp only [DetLTS.hasEdge_iff, eeDetLTS] at hA
      split_ifs at hA with hk heq1 heq2
      · simp only [Option.some.injEq] at hA; subst hA; subst heq1
        exact (hDa_ok i j k.1 hk hB).1
      · simp only [Option.some.injEq] at hA; subst hA; subst heq2
        have hk_eq : k.1 = Cs[i.1].length := by omega
        have hB' : B.HasEdge (.d i j ⟨Cs[i.1].length, by omega⟩) (.kEv i)
            (.d i j ⟨0, by omega⟩) := by
          convert hB using 2; exact Fin.ext hk_eq.symm
        simpa [hk_eq] using (hDk_ok i j hB').1
    | f r b =>
      fin_cases b
      · cases e with
        | var r' =>
          simp only [DetLTS.hasEdge_iff, eeDetLTS, ↓reduceIte] at hA
          split_ifs at hA with hr
          · rcases hr.symm with rfl; simp only [Option.some.injEq] at hA; subst hA
            exact (hFx_ok r hB).1
        | a =>
          simp only [DetLTS.hasEdge_iff, eeDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFa_ok r hB).1
        | _ => simp [DetLTS.hasEdge_iff, eeDetLTS] at hA
      · simp [DetLTS.hasEdge_iff, eeDetLTS] at hA
  edge_eq s e s' htr := by
    have hB : B.HasEdge s.1 e.1 s'.1 := (SubLTS.toDetLTS_hasEdge_iff B s e s').mp htr
    have hA := hsub _ _ _ hB
    rcases s with ⟨s, hs⟩; rcases e with ⟨e, he⟩; rcases s' with ⟨s', hs'⟩
    cases s with
    | init =>
      cases e <;> simp only [DetLTS.hasEdge_iff, eeDetLTS, Option.some.injEq, reduceCtorEq] at hA
      all_goals subst hA; dsimp only; omega
    | t i j k =>
      simp only [DetLTS.hasEdge_iff, eeDetLTS] at hA
      split_ifs at hA with hk heq
      · simp only [Option.some.injEq] at hA
        subst hA; subst heq
        have hstep := (hT_ok i j k.1 hk hB).2
        dsimp only [eeTStepEvent] at hstep ⊢
        split_ifs at hstep ⊢ <;> exact hstep
    | d i j k =>
      simp only [DetLTS.hasEdge_iff, eeDetLTS] at hA
      split_ifs at hA with hk heq1 heq2
      · simp only [Option.some.injEq] at hA; subst hA; subst heq1
        exact (hDa_ok i j k.1 hk hB).2
      · simp only [Option.some.injEq] at hA; subst hA; subst heq2
        have hk_eq : k.1 = Cs[i.1].length := by omega
        have hB' : B.HasEdge (.d i j ⟨Cs[i.1].length, by omega⟩) (.kEv i)
            (.d i j ⟨0, by omega⟩) := by
          convert hB using 2; exact Fin.ext hk_eq.symm
        simpa [hk_eq] using (hDk_ok i j hB').2
    | f r b =>
      fin_cases b
      · cases e with
        | var r' =>
          simp only [DetLTS.hasEdge_iff, eeDetLTS, ↓reduceIte] at hA
          split_ifs at hA with hr
          · rcases hr.symm with rfl; simp only [Option.some.injEq] at hA; subst hA
            exact (hFx_ok r hB).2
        | a =>
          simp only [DetLTS.hasEdge_iff, eeDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFa_ok r hB).2
        | _ => simp [DetLTS.hasEdge_iff, eeDetLTS] at hA
      · simp [DetLTS.hasEdge_iff, eeDetLTS] at hA

/-- Prefix sum along `T_{i,j}` for the forward SSP region `R_main`, starting at `0` for `t_1`
and adding `Msum` for elements in `Z` and `1` otherwise. -/
private def eeWalkT (C : List ℕ) (Z : Finset ℕ) (Msum : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => eeWalkT C Z Msum q + if C.getD q 0 ∈ Z then Msum else 1

private lemma eeWalkT_strictMono {C : List ℕ} {Z : Finset ℕ} {Msum : ℕ} (hM : 1 ≤ Msum) :
    StrictMono (eeWalkT C Z Msum) :=
  strictMono_nat_of_lt_succ fun q => by
    simp only [eeWalkT]; split_ifs <;> omega

private lemma eeWalkT_eq_of_not_hit {C : List ℕ} {Z : Finset ℕ} {Msum : ℕ} :
    ∀ k, (∀ q < k, C.getD q 0 ∉ Z) → eeWalkT C Z Msum k = k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [eeWalkT, eeWalkT_eq_of_not_hit k (fun q hq => h q (by omega)),
      h k (Nat.lt_succ_self k), ↓reduceIte]

private lemma eeWalkT_ge_of_hit {C : List ℕ} {Z : Finset ℕ} {Msum : ℕ}
    {q0 : ℕ} (hq0 : C.getD q0 0 ∈ Z) :
    ∀ k, q0 + 1 ≤ k → Msum ≤ eeWalkT C Z Msum k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [eeWalkT]
    by_cases h : k = q0
    · subst h; simp only [hq0, ↓reduceIte]; omega
    · have := ih (by omega); omega

/-- Unified forward SSP separation theorem for Sections 3.2 (edge removal) and 5.2 (state
removal): ANY sub-LTS `B` of `eeDetLTS` whose edges are edges of `eeDetLTS` and that omits
`f(r, 0) --var(r)--> f(r, 1)` for every `r ∈ Z` (where `Z` is a hitting set of `H`) has the
SSP. -/
theorem ee_subLTS_hasSSP {H : HittingSetSystem} (_hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z)
    {B : SubLTS (eeDetLTS H.numElements (cleanHSSets H) hbd)}
    (hsub : ∀ s e s', B.HasEdge s e s' →
      (eeDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s e s')
    (hNoFx : ∀ r : Fin H.numElements, r.1 ∈ Z → ¬ B.HasEdge (.f r 0) (.var r) (.f r 1)) :
    B.toDetLTS.HasSSP := by
  classical
  let n := H.numElements
  let Cs := cleanHSSets H
  let Msum : ℕ := (Cs.map List.length).sum + 1
  -- Region 1: separates `init` from every other state.
  let Rinit : Region B.toDetLTS := mkEERegion hsub 1
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => by simp)
  -- Regions 2–4: gadget indicators for `T_{i0,j0}`, `D_{i0,j0}`, `F_{r0}`.
  let RgadT (i0 : Fin Cs.length) (j0 : Fin (n + 1)) : Region B.toDetLTS := mkEERegion hsub 0
    (fun i j _ => if i = i0 ∧ j = j0 then 1 else 0) (fun _ _ _ => 0) (fun _ _ => 0)
    (fun _ => 0) (fun _ => 0)
    (fun i j _ _ _ => by by_cases h : i = i0 ∧ j = j0 <;> simp [h])
    (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => by simp)
  let RgadD (i0 : Fin Cs.length) (j0 : Fin (n + 1)) : Region B.toDetLTS := mkEERegion hsub 0
    (fun _ _ _ => 0) (fun i j _ => if i = i0 ∧ j = j0 then 1 else 0) (fun _ _ => 0)
    (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ => by simp)
    (fun i j _ _ _ => by by_cases h : i = i0 ∧ j = j0 <;> simp [h])
    (fun i j _ => by by_cases h : i = i0 ∧ j = j0 <;> simp [h])
    (fun _ _ => by simp) (fun _ _ => by simp)
  let RgadF (r0 : Fin n) : Region B.toDetLTS := mkEERegion hsub 0
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun r _ => if r = r0 then 1 else 0)
    (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun r _ => by by_cases h : r = r0 <;> simp [h])
    (fun r _ => by by_cases h : r = r0 <;> simp [h])
  -- Region 5: `R_main`, solving ALL intra-gadget SSAs in one blow.
  let conMain : EEEvent n Cs → ℕ
    | .kEv i => Cs[i.1].length
    | _ => 0
  let proMain : EEEvent n Cs → ℕ
    | .a => 1
    | .var r => if r.1 ∈ Z then Msum else 1
    | _ => 0
  let supTMain (i : Fin Cs.length) (_ : Fin (n + 1)) (k : ℕ) : ℕ :=
    if k = 0 then Cs[i.1].length else eeWalkT Cs[i.1] Z Msum (k - 1)
  let Rmain : Region B.toDetLTS := mkEERegion hsub 0
    supTMain (fun _ _ k => k) (fun _ b => b.1) conMain proMain
    (fun i _ k hk _ => by
      by_cases hk0 : k = 0
      · subst hk0
        simp [supTMain, eeTStepEvent, conMain, proMain, eeWalkT]
      · have hq : k - 1 < (cleanHSSets H)[i.1].length := by omega
        have hstep : eeTStepEvent hbd i k hk =
            .var ⟨(cleanHSSets H)[i.1][k - 1]'hq,
              (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩ := by
          simp [eeTStepEvent, hk0]
        rw [hstep]
        have hk_eq : k + 1 - 1 = (k - 1) + 1 := by omega
        dsimp only [Cs, supTMain, conMain, proMain]
        simp only [hk0, Nat.succ_ne_zero, ↓reduceIte, Nat.zero_le, Nat.sub_zero, true_and,
          hk_eq, eeWalkT, List.getD_eq_getElem _ _ hq])
    (fun _ _ _ _ _ => by simp [conMain, proMain])
    (fun i _ _ => by dsimp only [Cs, conMain, proMain]; simp)
    (fun r htr => by
      have hrnZ : r.1 ∉ Z := fun hz => hNoFx r hz htr
      simp [conMain, proMain, hrnZ])
    (fun _ _ => by simp [conMain, proMain])
  -- Now separate any two distinct states of `B`.
  rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne
  have hne' : s₁ ≠ s₂ := fun h => hne (Subtype.ext h)
  cases s₁ with
  | init =>
    cases s₂ with
    | init => exact absurd rfl hne'
    | _ => exact ⟨Rinit, by simp [Rinit, mkEERegion]⟩
  | t i₁ j₁ k₁ =>
    cases s₂ with
    | init => exact ⟨Rinit, by simp [Rinit, mkEERegion]⟩
    | t i₂ j₂ k₂ =>
      by_cases hij : i₁ = i₂ ∧ j₁ = j₂
      · rcases hij with ⟨rfl, rfl⟩
        have hk_ne : k₁.1 ≠ k₂.1 := fun h => hne' (by congr 1; exact Fin.ext h)
        refine ⟨Rmain, ?_⟩
        simp only [Rmain, mkEERegion, supTMain]
        -- Find the least index `h < Cs[i₁].length` with `Cs[i₁][h] ∈ Z`.
        have hex_hit : ∃ q < Cs[i₁.1].length, Cs[i₁.1].getD q 0 ∈ Z := by
          have hiM : i₁.1 < H.sets.length := by simpa [Cs, cleanHSSets_eq_map] using i₁.2
          obtain ⟨x, hxZ, hxM⟩ := hZ.2 H.sets[i₁.1] (List.getElem_mem hiM)
          have hxC : x ∈ Cs[i₁.1] := by
            have hC_eq : Cs[i₁.1] = (List.range n).filter fun y => H.sets[i₁.1].contains y := by
              simp [Cs, cleanHSSets_eq_map, n]
            rw [hC_eq]
            exact (mem_cleanHSSets_iff H _ x).mpr ⟨hZ.1 x hxZ, hxM⟩
          obtain ⟨q, hq, hxq⟩ := List.getElem_of_mem hxC
          exact ⟨q, hq, by rw [List.getD_eq_getElem _ _ hq, hxq]; exact hxZ⟩
        let h := Nat.find hex_hit
        have hh_lt : h < Cs[i₁.1].length := (Nat.find_spec hex_hit).1
        have hh_mem : Cs[i₁.1].getD h 0 ∈ Z := (Nat.find_spec hex_hit).2
        have hh_min : ∀ q < h, Cs[i₁.1].getD q 0 ∉ Z := fun q hq => by
          intro hqZ
          exact Nat.find_min hex_hit hq ⟨by omega, hqZ⟩
        have hlen_lt_M : Cs[i₁.1].length < Msum := by
          have hle : Cs[i₁.1].length ≤ (Cs.map List.length).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i₁.2))
          dsimp only [Msum]; omega
        have hwalk_ne_len : ∀ k : ℕ, 1 ≤ k → k < Cs[i₁.1].length + 2 →
            eeWalkT Cs[i₁.1] Z Msum (k - 1) ≠ Cs[i₁.1].length := by
          intro k hk1 hk2
          by_cases hle : k - 1 ≤ h
          · rw [eeWalkT_eq_of_not_hit (k - 1) (fun q hq => hh_min q (by omega))]; omega
          · have := eeWalkT_ge_of_hit (Msum := Msum) hh_mem (k - 1) (by omega); omega
        by_cases h1 : k₁.1 = 0
        · have h2 : k₂.1 ≠ 0 := by omega
          simp only [h1, h2, ↓reduceIte]
          exact (hwalk_ne_len k₂.1 (by omega) k₂.2).symm
        · by_cases h2 : k₂.1 = 0
          · simp only [h1, h2, ↓reduceIte]
            exact hwalk_ne_len k₁.1 (by omega) k₁.2
          · simp only [h1, h2, ↓reduceIte]
            intro heq
            have := (eeWalkT_strictMono (C := Cs[i₁.1]) (Z := Z) (Msum := Msum)
              (by dsimp only [Msum]; omega)).injective heq
            omega
      · have hij' : ¬ (i₂ = i₁ ∧ j₂ = j₁) := fun ⟨h1, h2⟩ => hij ⟨h1.symm, h2.symm⟩
        exact ⟨RgadT i₁ j₁, by simp [RgadT, mkEERegion, hij']⟩
    | _ => exact ⟨RgadT i₁ j₁, by simp [RgadT, mkEERegion]⟩
  | d i₁ j₁ k₁ =>
    cases s₂ with
    | init => exact ⟨Rinit, by simp [Rinit, mkEERegion]⟩
    | d i₂ j₂ k₂ =>
      by_cases hij : i₁ = i₂ ∧ j₁ = j₂
      · rcases hij with ⟨rfl, rfl⟩
        have hk_ne : k₁.1 ≠ k₂.1 := fun h => hne' (by congr 1; exact Fin.ext h)
        exact ⟨Rmain, by simpa [Rmain, mkEERegion] using hk_ne⟩
      · have hij' : ¬ (i₂ = i₁ ∧ j₂ = j₁) := fun ⟨h1, h2⟩ => hij ⟨h1.symm, h2.symm⟩
        exact ⟨RgadD i₁ j₁, by simp [RgadD, mkEERegion, hij']⟩
    | _ => exact ⟨RgadD i₁ j₁, by simp [RgadD, mkEERegion]⟩
  | f r₁ b₁ =>
    cases s₂ with
    | init => exact ⟨Rinit, by simp [Rinit, mkEERegion]⟩
    | f r₂ b₂ =>
      by_cases hr : r₁ = r₂
      · subst hr
        have hb : b₁.1 ≠ b₂.1 := fun h => hne' (by congr 1; exact Fin.ext h)
        exact ⟨Rmain, by simpa [Rmain, mkEERegion] using hb⟩
      · exact ⟨RgadF r₁, by simp [RgadF, mkEERegion, Ne.symm hr]⟩
    | _ => exact ⟨RgadF r₁, by simp [RgadF, mkEERegion]⟩

/-- **Lemma `lem:edge_removal_hs_implies_ssp`**: If `Z` is a hitting set of `H`, deleting the
`|Z|` edges `{f(r, 0) --var(r)--> f(r, 1) | r ∈ Z}` produces a reachable edge removal `B` of
`eeDetLTS` with `B.removedEdges.ncard = Z.card` that has the SSP. -/
theorem edge_removal_hs_implies_ssp {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z) :
    ∃ B : SubLTS (eeDetLTS H.numElements (cleanHSSets H) hbd),
      B.IsEdgeRemoval ∧ B.removedEdges.ncard = Z.card ∧ B.toDetLTS.HasSSP := by
  classical
  let n := H.numElements
  let Cs := cleanHSSets H
  let B : SubLTS (eeDetLTS n Cs hbd) :=
    { states := Set.univ
      events := Set.univ
      init_mem := trivial
      delta := fun s e =>
        match s, e with
        | .f r b, .var r' =>
          if b.1 = 0 ∧ r' = r ∧ r.1 ∈ Z then none else (eeDetLTS n Cs hbd).delta s e
        | _, _ => (eeDetLTS n Cs hbd).delta s e
      delta_mem := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩ }
  have hsub : ∀ s e s', B.HasEdge s e s' → (eeDetLTS n Cs hbd).HasEdge s e s' := by
    intro s e s' h
    simp only [SubLTS.hasEdge_iff, B] at h
    cases s <;> cases e <;> dsimp only at h
    all_goals try exact h
    split_ifs at h
    exact h
  have hreach : B.IsReachable := by
    rintro ⟨s, _⟩
    cases s with
    | init => exact ⟨[], B.toDetLTS.path_refl _⟩
    | f r b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.w r, trivial⟩ ⟨.f r 0, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B, eeDetLTS])
        exact ⟨[⟨.w r, trivial⟩], B.toDetLTS.path_single h1⟩
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.w r, trivial⟩ ⟨.f r 0, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B, eeDetLTS])
        have h2 : B.toDetLTS.HasEdge ⟨.f r 0, trivial⟩ ⟨.a, trivial⟩ ⟨.f r 1, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B, eeDetLTS])
        exact ⟨[⟨.w r, trivial⟩, ⟨.a, trivial⟩],
          B.toDetLTS.path_cons h1 (B.toDetLTS.path_single h2)⟩
    | t i j k =>
      suffices ∀ (k : ℕ) (hk : k < Cs[i.1].length + 2),
          ∃ w, B.toDetLTS.Path B.toDetLTS.init w ⟨.t i j ⟨k, hk⟩, trivial⟩ from this k.1 k.2
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨[⟨.u i j, trivial⟩], B.toDetLTS.path_single (by
          rw [SubLTS.toDetLTS_init, SubLTS.toDetLTS_hasEdge_iff]
          simp [SubLTS.hasEdge_iff, B, eeDetLTS])⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by omega)
        have hk' : k < Cs[i.1].length + 1 := by omega
        have hstep : B.toDetLTS.HasEdge ⟨.t i j ⟨k, by omega⟩, trivial⟩
            ⟨eeTStepEvent hbd i k hk', trivial⟩ ⟨.t i j ⟨k + 1, hk⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff]
          simp only [SubLTS.hasEdge_iff, B, eeDetLTS, hk', ↓reduceDIte, ↓reduceIte]
        exact ⟨w ++ [⟨eeTStepEvent hbd i k hk', trivial⟩],
          B.toDetLTS.path_comp hw (B.toDetLTS.path_single hstep)⟩
    | d i j k =>
      suffices ∀ (k : ℕ) (hk : k < Cs[i.1].length + 1),
          ∃ w, B.toDetLTS.Path B.toDetLTS.init w ⟨.d i j ⟨k, hk⟩, trivial⟩ from this k.1 k.2
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨[⟨.v i j, trivial⟩], B.toDetLTS.path_single (by
          rw [SubLTS.toDetLTS_init, SubLTS.toDetLTS_hasEdge_iff]
          simp [SubLTS.hasEdge_iff, B, eeDetLTS])⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by omega)
        have hk' : k < Cs[i.1].length := by omega
        have hstep : B.toDetLTS.HasEdge ⟨.d i j ⟨k, by omega⟩, trivial⟩
            ⟨.a, trivial⟩ ⟨.d i j ⟨k + 1, hk⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff]
          simp only [SubLTS.hasEdge_iff, B, eeDetLTS, hk', ↓reduceDIte, ↓reduceIte]
        exact ⟨w ++ [⟨.a, trivial⟩],
          B.toDetLTS.path_comp hw (B.toDetLTS.path_single hstep)⟩
  have hrem_eq : B.removedEdges.ncard = Z.card := by
    let g : ℕ → EEState n Cs × EEEvent n Cs × EEState n Cs := fun r =>
      if hr : r < n then (.f ⟨r, hr⟩ 0, .var ⟨r, hr⟩, .f ⟨r, hr⟩ 1) else (.init, .a, .init)
    have himg : g '' (Z : Set ℕ) = B.removedEdges := by
      ext ⟨s, e, s'⟩
      simp only [Set.mem_image, Finset.mem_coe, SubLTS.mem_removedEdges_iff]
      constructor
      · rintro ⟨r, hrZ, heq⟩
        have hr : r < n := hZ.1 r hrZ
        simp only [g, hr, ↓reduceDIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS], by simp [SubLTS.hasEdge_iff, B, hrZ]⟩
      · rintro ⟨hA, hnotB⟩
        cases s with
        | f r b =>
          cases e with
          | var r' =>
            simp only [SubLTS.hasEdge_iff, B] at hnotB
            split_ifs at hnotB with hc
            · rcases hc with ⟨hb0, hr', hrZ⟩; rcases hr'.symm with rfl
              have hb : b = 0 := Fin.ext hb0; subst hb
              simp only [DetLTS.hasEdge_iff, eeDetLTS, Fin.val_zero, ↓reduceIte,
                Option.some.injEq] at hA
              subst hA
              exact ⟨r.1, hrZ, by simp [g, r.2]⟩
            · exact absurd hA hnotB
          | _ => exact absurd hA hnotB
        | _ => exact absurd hA hnotB
    have hinj : Set.InjOn g (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := hZ.1 r₁ (Finset.mem_coe.mp hr₁)
      have h2 : r₂ < n := hZ.1 r₂ (Finset.mem_coe.mp hr₂)
      simp only [g, h1, h2, ↓reduceDIte, Prod.mk.injEq, EEState.f.injEq, Fin.mk.injEq] at heq
      exact heq.1.1
    rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]
  have hssp := ee_subLTS_hasSSP hH hbd hZ hsub (fun r hrZ => by simp [SubLTS.hasEdge_iff, B, hrZ])
  exact ⟨B, ⟨hreach, hsub⟩, hrem_eq, hssp⟩


end Papers.arxiv_2112_03605
