module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.ShiftColoring
public import Papers.arxiv_2112_05344.TradeOffs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Distributed O-LOCAL Algorithms and Lower Bounds

Formalizes Section 5 of Tzalik Maimon, *Sleeping Model: Local and Dynamic Algorithms*
(`arXiv:2112.05344`, `main.tex:263–287`), together with exact counterexamples to the two
unconditional statements that fail as written and sharp repairs under standard Lean axioms:

1. **Counterexample to Lemma 5.1 (`lem:partialS`, `main.tex:270–276`) for MIS**:
   `lemma5_1_mis_counterexample` proves on a 3-vertex path (`1` edge addition) that fixing the
   previous Maximal Independent Set on `V \ S` and re-evaluating `misOLocalProblem` on `S` along an
   orientation directed from `V \ S` into `S` produces a non-maximal independent set.
2. **Sharp hereditary repair of Lemma 5.1**:
   `lemma5_1_hereditary_repair` proves that for every `HereditaryOLocalProblem` (including
   `(Δ + 1)`-vertex coloring), one global boundary exchange round plus `algorithmA` on `G[S]`
   produces a valid global solution with `1` awake round on `V \ S` and `≤ clog₂ d + 2` awake
   rounds on `S`.
3. **Universal disproof of the `O(log* β)` bound in Theorem 5.2 & Table 2 (`main.tex:281–286`)**:
   `thm5_2_logStar_beta_false` uses `sleepingProtocol_state_eq_of_ball_iso` and
   `Cslib.IsShiftColoring.logStar_le` to prove that even for hereditary `3`-coloring (`Δ = 2`,
   `α = 2`) from `G_old = ⊥` with arbitrary preprocessing `prep : Fin N → S₀`, no deterministic
   sleeping protocol can maintain a valid `3`-coloring after `t` edge additions in
   `K * (log* (min N t) + 4)` clock rounds.
4. **Sharp `log* C` repairs of Theorem 5.2 and all three Table 2 trade-offs**:
   `thm5_2_repaired`, `table2_kw_sub_repaired`, `table2_poly_clock_repaired`, and
   `table2_linear_clock_repaired` establish the exact sleeping-model update complexities for every
   `HereditaryOLocalProblem` with `α = min Δ t` and vertex IDs `< C`.

## Main definitions

* `Papers.arxiv_2112_05344.boundaryCollectProtocol`: 1-round global boundary exchange collecting
  `f_old` values of neighbors in `V \ S`.
* `Papers.arxiv_2112_05344.dynamicHereditaryProtocol`: 2-phase dynamic update combinator composing
  `boundaryCollectProtocol` with an induced-subgraph protocol on `G[S]` via `onOptionPartition`.
* `Papers.arxiv_2112_05344.cycleEmbeddingGraph`: `t`-cycle embedded into `Fin N` via an
  injective map `ZMod t → Fin N`.

## Main results

* `Papers.arxiv_2112_05344.lemma5_1_mis_counterexample`: public disproof of literal Lemma 5.1
  for `misOLocalProblem`.
* `Papers.arxiv_2112_05344.lemma5_1_hereditary_repair`: sharp repair of Lemma 5.1 for arbitrary
  `HereditaryOLocalProblem`.
* `Papers.arxiv_2112_05344.sleepingProtocol_state_eq_of_ball_iso`: `r`-hop locality bisimulation
  lemma for arbitrary deterministic sleeping protocols.
* `Papers.arxiv_2112_05344.thm5_2_logStar_beta_false`: universal disproof of the literal
  `O(log* β)` bound in Theorem 5.2 and Table 2.
* `Papers.arxiv_2112_05344.thm5_2_repaired`, `Papers.arxiv_2112_05344.table2_kw_sub_repaired`,
  `Papers.arxiv_2112_05344.table2_poly_clock_repaired`,
  `Papers.arxiv_2112_05344.table2_linear_clock_repaired`: sharp dynamic hereditary O-LOCAL
  trade-offs with `log* C`.
-/

public section

namespace Papers.arxiv_2112_05344

/-! ### Section 5.1: Counterexample to Literal Lemma 5.1 (`lem:partialS`) for MIS -/

private def misCEOld : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩

private def misCENew : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega⟩

private instance : DecidableRel misCEOld.Adj := fun u v ↦ by
  unfold misCEOld; dsimp only; infer_instance

private instance : DecidableRel misCENew.Adj := fun u v ↦ by
  unfold misCENew; dsimp only; infer_instance

/-- **Refutation of Lemma 5.1 (`lem:partialS`, `arXiv:2112.05344`, `main.tex:270–276`) as stated
for general O-LOCAL problems**: on a 3-vertex graph `G_old` with single edge `{0, 1}` and valid MIS
`f_old = {1, 2}`, adding the single edge `{1, 2}` yields `G_new` with affected set `S = {1, 2}`.
Fixing `f 0 = f_old 0 = false` on `V \ S` and re-evaluating `misOLocalProblem` on `S` along the
acyclic orientation `2 → 1` produces `f = {2}`, which is NOT a Maximal Independent Set of `G_new`
(vertex `0` can be added to `{2}`). -/
theorem lemma5_1_mis_counterexample :
    ∃ (G_old G_new : SimpleGraph (Fin 3)) (_ : DecidableRel G_new.Adj)
      (S : Finset (Fin 3)) (f_old f : Fin 3 → Bool)
      (ρS : AcyclicOrientation (G_new.induce {v : Fin 3 | v ∈ S}))
      (_ : DecidableRel ρS.toDigraph.Adj),
      (∀ u ∉ S, ∀ w, G_new.Adj u w ↔ G_old.Adj u w) ∧
      misOLocalProblem.Valid G_old (fun _ ↦ ()) f_old ∧
      (∀ u ∉ S, f u = f_old u) ∧
      (∀ (v : Fin 3) (hv : v ∈ S),
        f v = misOLocalProblem.decide ()
          (((G_new.neighborFinset v).filter fun u ↦
              u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩).val.map f)) ∧
      ¬ misOLocalProblem.Valid G_new (fun _ ↦ ()) f := by
  classical
  let S : Finset (Fin 3) := {1, 2}
  let f_old : Fin 3 → Bool := fun v ↦ decide (v ≠ 0)
  let f : Fin 3 → Bool := fun v ↦ decide (v = 2)
  let H := misCENew.induce {v : Fin 3 | v ∈ S}
  let col : {v : Fin 3 | v ∈ S} → ℕ := fun v ↦ if v.1 = 2 then 0 else 1
  have hcol : ∀ u v : {v : Fin 3 | v ∈ S}, H.Adj u v → col u ≠ col v := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    simp only [Set.mem_ofPred_eq, S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [H, misCENew, col]
  let ρS : AcyclicOrientation H := orientationOfProperColoring H col hcol
  refine ⟨misCEOld, misCENew, inferInstance, S, f_old, f, ρS, Classical.decRel _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w
    have hu0 : u = 0 := by fin_cases u <;> simp_all [S]
    subst hu0
    fin_cases w <;> simp [misCEOld, misCENew]
  · rw [misOLocalProblem_valid_iff]
    refine ⟨?_, ?_⟩
    · intro u hu v hv hne hadj
      simp only [Set.mem_ofPred_eq, f_old, decide_eq_true_eq] at hu hv
      fin_cases u <;> fin_cases v <;> simp_all [misCEOld]
    · intro T hT hsub v hvT
      simp only [Set.mem_ofPred_eq, f_old, decide_eq_true_eq]
      intro hv0
      subst hv0
      have h1T : (1 : Fin 3) ∈ T := hsub (by simp [f_old])
      exact hT hvT h1T (by decide) (by simp [misCEOld])
  · intro u hu
    have hu0 : u = 0 := by fin_cases u <;> simp_all [S]
    subst hu0
    decide
  · intro v hv
    rw [misOLocalProblem_decide]
    have hv_cases : v = 1 ∨ v = 2 := by fin_cases v <;> simp_all [S]
    rcases hv_cases with rfl | rfl
    · have h2S : (2 : Fin 3) ∈ S := by simp [S]
      have h2_mem : (2 : Fin 3) ∈ (misCENew.neighborFinset 1).filter (fun u ↦
          u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨1, hv⟩) := by
        refine Finset.mem_filter.2 ⟨(misCENew.mem_neighborFinset 1 2).2 (by simp [misCENew]),
          Or.inr ⟨h2S, ?_⟩⟩
        rw [orientationOfProperColoring_adj_iff]
        exact ⟨by simp [H, misCENew], by simp [col]⟩
      have htrue : true ∈ (((misCENew.neighborFinset 1).filter (fun u ↦
          u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨1, hv⟩)).val.map f) :=
        Multiset.mem_map.2 ⟨2, h2_mem, by decide⟩
      have hdec : decide (true ∈ (((misCENew.neighborFinset 1).filter (fun u ↦
          u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨1, hv⟩)).val.map f)) = true :=
        decide_eq_true htrue
      have hf1 : f 1 = false := by decide
      rw [hf1]
      symm
      rw [Bool.not_eq_false']
      convert hdec
    · have hnot_true : true ∉ (((misCENew.neighborFinset 2).filter (fun u ↦
          u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨2, hv⟩)).val.map f) := by
        intro hmem
        obtain ⟨u, hu_filt, _⟩ := Multiset.mem_map.1 hmem
        have hu_mem : u ∈ (misCENew.neighborFinset 2).filter (fun u ↦
            u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨2, hv⟩) := hu_filt
        obtain ⟨hu_nb, hu_cond⟩ := Finset.mem_filter.1 hu_mem
        have hadj : misCENew.Adj 2 u := (misCENew.mem_neighborFinset 2 u).1 hu_nb
        have hu1 : u = 1 := by fin_cases u <;> simp_all [misCENew]
        subst hu1
        rcases hu_cond with hnotS | ⟨huS, hadjρ⟩
        · exact hnotS (by simp [S])
        · have hlt : col ⟨1, huS⟩ < col ⟨2, hv⟩ :=
            ((orientationOfProperColoring_adj_iff H col hcol _ _).1 hadjρ).2
          simp [col] at hlt
      have hdec : decide (true ∈ (((misCENew.neighborFinset 2).filter (fun u ↦
          u ∉ S ∨ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨2, hv⟩)).val.map f)) = false :=
        decide_eq_false hnot_true
      have hf2 : f 2 = true := by decide
      rw [hf2]
      symm
      rw [Bool.not_eq_true']
      convert hdec
  · rw [misOLocalProblem_valid_iff]
    intro hmax
    have hT_ind : misCENew.IsIndepSet ({0, 2} : Set (Fin 3)) := by
      intro u hu v hv hne hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [misCENew]
    have hsub : {v : Fin 3 | f v = true} ⊆ ({0, 2} : Set (Fin 3)) := by
      intro v hv
      simp only [Set.mem_ofPred_eq, f, decide_eq_true_eq] at hv
      simp [hv]
    have h0_mem : (0 : Fin 3) ∈ {v : Fin 3 | f v = true} :=
      hmax.2 hT_ind hsub (by simp)
    simp [f] at h0_mem

/-! ### Section 5.2: Boundary Exchange and Hereditary Dynamic O-LOCAL Combinator -/

/-- Round-0 global boundary exchange protocol (`arXiv:2112.05344`, §5, `main.tex:267, 275`):
every vertex wakes once in round `0`, broadcasts `(inS, f_old v)`, and records the multiset of
`f_old` values of its neighbors in `V \ S`. -/
def boundaryCollectProtocol (I O : Type*) :
    SleepingProtocol (Bool × ℕ × I × O) (Bool × ℕ × I × O × Multiset O)
      (Bool × O) (Bool × ℕ × I × O × Multiset O) where
  init p := (p.1, p.2.1, p.2.2.1, p.2.2.2, 0)
  isAwake r _ := r == 0
  send _ s := (s.1, s.2.2.2.1)
  recv _ s ms :=
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1,
      ms.filterMap fun m ↦ if !m.1 then some m.2 else none)
  output s := s

private theorem list_filterMap_not_bool {α : Type*} (l : List (Bool × α)) :
    l.filterMap (fun m ↦ if !m.1 then some m.2 else none) =
      (l.filter fun m ↦ !m.1).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hb : a.1
    · simp only [List.filterMap_cons, List.filter_cons, List.map_cons, hb, Bool.not_false,
        ↓reduceIte, ih]
    · simp only [List.filterMap_cons, List.filter_cons, hb, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ih]

private theorem multiset_filterMap_not_bool {α : Type*} (s : Multiset (Bool × α)) :
    s.filterMap (fun m ↦ if !m.1 then some m.2 else none) =
      (s.filter fun m ↦ m.1 = false).map Prod.snd := by
  induction s using Quotient.inductionOn with
  | _ l =>
    change Multiset.ofList (l.filterMap (fun m ↦ if !m.1 then some m.2 else none)) =
      Multiset.ofList ((l.filter (fun m ↦ decide (m.1 = false))).map Prod.snd)
    congr 1
    rw [list_filterMap_not_bool]
    congr 1

/-- After 1 clock round, `boundaryCollectProtocol` equips every vertex `v` with the exact multiset
of `f_old` values from its neighbors outside `S`. -/
theorem boundaryCollectProtocol_run_one {V I O : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite]
    (S : Finset V) (uid : V → ℕ) (x : V → I) (f_old : V → O) (v : V) :
    (boundaryCollectProtocol I O).run G (fun w ↦ (decide (w ∈ S), uid w, x w, f_old w)) 1 v =
      (decide (v ∈ S), uid v, x v, f_old v,
        ((G.neighborFinset v).filter fun w ↦ w ∉ S).val.map f_old) := by
  rw [SleepingProtocol.run_eq_output_state, SleepingProtocol.state_succ]
  change (decide (v ∈ S), uid v, x v, f_old v,
      ((((G.neighborFinset v).filter fun _ ↦ true).val.map
        fun w ↦ (decide (w ∈ S), f_old w)).filterMap
        fun m ↦ if !m.1 then some m.2 else none)) = _
  congr 4
  have hfilt : (G.neighborFinset v).filter (fun _ ↦ true) = G.neighborFinset v := by
    ext w; simp
  rw [hfilt, multiset_filterMap_not_bool, Multiset.filter_map, Multiset.map_map]
  have hfeq : (G.neighborFinset v).val.filter
      ((fun m : Bool × O ↦ m.1 = false) ∘ fun w ↦ (decide (w ∈ S), f_old w)) =
      ((G.neighborFinset v).filter fun w ↦ w ∉ S).val := by
    rw [← Finset.filter_val]
    congr 1
  rw [hfeq]
  rfl

/-- Every vertex is awake for `1` round in `boundaryCollectProtocol` over `1` clock round. -/
theorem boundaryCollectProtocol_awakeRounds_one {V I O : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (inp : V → Bool × ℕ × I × O) (v : V) :
    (boundaryCollectProtocol I O).awakeRounds G inp 1 v = 1 := by
  rw [SleepingProtocol.awakeRounds_succ, SleepingProtocol.awakeRounds_zero]
  rfl

/-- Generic two-phase dynamic hereditary update protocol:
1. Run `boundaryCollectProtocol` for `1` global round (`1` awake round per vertex).
2. Run `P_inner` on the induced subgraph `G[S]` via `onOptionPartition` (vertices outside `S` stay
   permanently asleep with `0` additional awake rounds and retain `f_old`). -/
def dynamicHereditaryProtocol {I S' M' O : Type*}
    (P_inner : SleepingProtocol (ℕ × (I × Multiset O)) S' M' O) :
    SleepingProtocol (Bool × ℕ × I × O)
      ((Bool × ℕ × I × O × Multiset O) ×
        ((Bool × ℕ × I × O × Multiset O) × (Option Unit × S')))
      ((Bool × O) ⊕ (Option Unit × M')) O :=
  let phase2 :=
    ((P_inner.onOptionPartition (C := Unit)).comapInput
      fun p : Bool × ℕ × I × O × Multiset O ↦
        (if p.1 then some () else none, (p.2.1, (p.2.2.1, p.2.2.2.2)))).keepInput.mapOutput
      fun q ↦ if q.1.1 then q.2.2 else q.1.2.2.2.1
  (boundaryCollectProtocol I O).seq 1 phase2

/-- Induced partial-evaluation O-LOCAL problem on `G[S]`: given local input `(x v, ext v)`, valid
outputs are precisely evaluations of `(p, ms) ↦ P.decide p.1 (p.2 + ms)` along some acyclic
orientation of `H`. -/
private def inducedPartialOLocal.{u} {I O : Type*} (P : HereditaryOLocalProblem.{u} I O) :
    OLocalProblem.{u} (I × Multiset O) O where
  Valid H y g :=
    ∃ ρS : AcyclicOrientation H, g = evalOLocal (fun p ms ↦ P.decide p.1 (p.2 + ms)) ρS y
  decide p ms := P.decide p.1 (p.2 + ms)
  valid_eval _ ρS _ := ⟨ρS, rfl⟩

/-- `SleepingProtocol.run` on an induced subgraph is independent of `LocallyFinite` instances and
set-equality representations. -/
private theorem run_induce_congr {V I S M O : Type*} (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) (x : V → I) (R : ℕ) {T₁ T₂ : Set V} (hT : T₁ = T₂)
    [inst₁ : (G.induce T₁).LocallyFinite] [inst₂ : (G.induce T₂).LocallyFinite]
    (v : V) (hv₁ : v ∈ T₁) (hv₂ : v ∈ T₂) :
    P.run (G.induce T₁) (fun w ↦ x w.1) R ⟨v, hv₁⟩ =
      P.run (G.induce T₂) (fun w ↦ x w.1) R ⟨v, hv₂⟩ := by
  subst hT
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- `SleepingProtocol.awakeRounds` on an induced subgraph is independent of `LocallyFinite`
instances and set-equality representations. -/
private theorem awakeRounds_induce_congr {V I S M O : Type*} (P : SleepingProtocol I S M O)
    (G : SimpleGraph V) (x : V → I) (R : ℕ) {T₁ T₂ : Set V} (hT : T₁ = T₂)
    [inst₁ : (G.induce T₁).LocallyFinite] [inst₂ : (G.induce T₂).LocallyFinite]
    (v : V) (hv₁ : v ∈ T₁) (hv₂ : v ∈ T₂) :
    P.awakeRounds (G.induce T₁) (fun w ↦ x w.1) R ⟨v, hv₁⟩ =
      P.awakeRounds (G.induce T₂) (fun w ↦ x w.1) R ⟨v, hv₂⟩ := by
  subst hT
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- Master correctness and awake-complexity theorem for `dynamicHereditaryProtocol`:
if `P_inner` solves `inducedPartialOLocal P` on `G[S]` in `R_inner` clock rounds with worst-case
awake complexity `≤ B_aw`, then `dynamicHereditaryProtocol P_inner` produces a valid global
solution `P.Valid G x f` in `1 + R_inner` clock rounds, spending `1` awake round on every
vertex `v ∉ S` and at most `1 + B_aw` awake rounds on every vertex `v ∈ S`. -/
private theorem dynamicHereditaryProtocol_spec.{u} {I S' M' O : Type*}
    (P : HereditaryOLocalProblem.{u} I O)
    (P_inner : SleepingProtocol (ℕ × (I × Multiset O)) S' M' O)
    {V : Type u} [Fintype V] [DecidableEq V] (G_old G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V)
    (h_unchanged : ∀ u ∉ S, ∀ w, G.Adj u w ↔ G_old.Adj u w)
    (uid : V → ℕ) (x : V → I) (f_old : V → O)
    (h_old : P.Valid G_old x f_old)
    (R_inner B_aw : ℕ)
    (h_inner :
      let H := G.induce {v : V | v ∈ S}
      let ext : V → Multiset O :=
        fun v ↦ ((G.neighborFinset v).filter fun w ↦ w ∉ S).val.map f_old
      let y : {v : V | v ∈ S} → ℕ × (I × Multiset O) := fun w ↦ (uid w.1, (x w.1, ext w.1))
      (inducedPartialOLocal P).Valid H (fun w ↦ (x w.1, ext w.1)) (P_inner.run H y R_inner) ∧
      P_inner.awakeComplexity H y R_inner ≤ B_aw) :
    let inp : V → Bool × ℕ × I × O := fun w ↦ (decide (w ∈ S), uid w, x w, f_old w)
    let Q := dynamicHereditaryProtocol P_inner
    P.Valid G x (Q.run G inp (1 + R_inner)) ∧
    (∀ v ∉ S, Q.awakeRounds G inp (1 + R_inner) v = 1) ∧
    Q.awakeComplexity G inp (1 + R_inner) ≤ 1 + B_aw := by
  classical
  let H := G.induce {v : V | v ∈ S}
  let ext : V → Multiset O := fun v ↦ ((G.neighborFinset v).filter fun w ↦ w ∉ S).val.map f_old
  let tag : V → Option Unit := fun w ↦ if decide (w ∈ S) then some () else none
  let locIn : V → ℕ × (I × Multiset O) := fun w ↦ (uid w, (x w, ext w))
  let inp : V → Bool × ℕ × I × O := fun w ↦ (decide (w ∈ S), uid w, x w, f_old w)
  let mid : V → Bool × ℕ × I × O × Multiset O :=
    fun w ↦ (decide (w ∈ S), uid w, x w, f_old w, ext w)
  have hmid : (boundaryCollectProtocol I O).run G inp 1 = mid :=
    funext fun w ↦ boundaryCollectProtocol_run_one G S uid x f_old w
  have hS_eq : {w : V | tag w = some ()} = {v : V | v ∈ S} := by
    ext w; simp [tag]
  have hrun_notS : ∀ v ∉ S, (dynamicHereditaryProtocol P_inner).run G inp (1 + R_inner) v =
      f_old v := fun v hv ↦ by
    unfold dynamicHereditaryProtocol
    rw [SleepingProtocol.seq_run, hmid, SleepingProtocol.mapOutput_run,
      SleepingProtocol.keepInput_run]
    simp [mid, hv]
  have hrun_S : ∀ (v : V) (hv : v ∈ S),
      (dynamicHereditaryProtocol P_inner).run G inp (1 + R_inner) v =
        P_inner.run H (fun w ↦ locIn w.1) R_inner ⟨v, hv⟩ := fun v hv ↦ by
    unfold dynamicHereditaryProtocol
    rw [SleepingProtocol.seq_run, hmid, SleepingProtocol.mapOutput_run,
      SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    have htagv : tag v = some () := by simp [tag, hv]
    have hpart := SleepingProtocol.onOptionPartition_run_some P_inner G tag locIn () R_inner
      ⟨v, htagv⟩
    have hcomp : ((fun p : Bool × ℕ × I × O × Multiset O ↦
        (if p.1 then some () else none, (p.2.1, (p.2.2.1, p.2.2.2.2)))) ∘ mid) =
        fun w ↦ (tag w, locIn w) := rfl
    rw [hcomp, hpart]
    simp only [mid, hv, decide_true, ↓reduceIte]
    exact run_induce_congr P_inner G locIn R_inner hS_eq v htagv hv
  obtain ⟨⟨ρS, hρS⟩, haw_inner⟩ := h_inner
  refine ⟨?_, ?_, ?_⟩
  · refine P.valid_extend G_old G S x f_old _ h_unchanged h_old hrun_notS ρS fun v hv ↦ ?_
    rw [hrun_S v hv]
    have hev := congrFun hρS ⟨v, hv⟩
    rw [hev, evalOLocal_eq]
    change P.decide (x v) (ext v + (Finset.univ.filter fun u : {w : V | w ∈ S} ↦
      ρS.toDigraph.Adj u ⟨v, hv⟩).val.map
        (evalOLocal (fun p ms ↦ P.decide p.1 (p.2 + ms)) ρS fun w ↦ (x w.1, ext w.1))) = _
    congr 1
    let A := (G.neighborFinset v).filter fun u ↦ u ∉ S
    let B := (G.neighborFinset v).filter fun u ↦ ∃ hu : u ∈ S, ρS.toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun u huA huB ↦ by
      obtain ⟨_, hnotS⟩ := Finset.mem_filter.1 huA
      obtain ⟨_, huS, _⟩ := Finset.mem_filter.1 huB
      exact hnotS huS
    have hmap_union :
        (A ∪ B).val.map ((dynamicHereditaryProtocol P_inner).run G inp (1 + R_inner)) =
        ext v + (Finset.univ.filter fun u : {w : V | w ∈ S} ↦
          ρS.toDigraph.Adj u ⟨v, hv⟩).val.map
            (evalOLocal (fun p ms ↦ P.decide p.1 (p.2 + ms)) ρS fun w ↦ (x w.1, ext w.1)) := by
      have hval_union : (A ∪ B).val = A.val + B.val := by
        rw [← Finset.disjUnion_eq_union A B hdisj]
        rfl
      rw [hval_union, Multiset.map_add]
      congr 1
      · refine Multiset.map_congr rfl fun u hu ↦ ?_
        exact hrun_notS u (Finset.mem_filter.1 hu).2
      · have hB_eq : B = (Finset.univ.filter fun u : {w : V | w ∈ S} ↦
            ρS.toDigraph.Adj u ⟨v, hv⟩).map (Function.Embedding.subtype _) := by
          ext u
          simp only [B, Finset.mem_filter, Finset.mem_map, Function.Embedding.subtype_apply,
            Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨_, huS, hadjρ⟩
            exact ⟨⟨u, huS⟩, hadjρ, rfl⟩
          · rintro ⟨⟨u', hu'S⟩, hadjρ, rfl⟩
            exact ⟨(ρS.adj_of_toDigraph_adj hadjρ).symm, hu'S, hadjρ⟩
        rw [hB_eq, Finset.map_val, Multiset.map_map]
        refine Multiset.map_congr rfl fun u _ ↦ ?_
        change (dynamicHereditaryProtocol P_inner).run G inp (1 + R_inner) u.1 =
          evalOLocal (fun p ms ↦ P.decide p.1 (p.2 + ms)) ρS (fun w ↦ (x w.1, ext w.1)) u
        rw [hrun_S u.1 u.2, congrFun hρS u]
    rw [← hmap_union]
    congr 2
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    tauto
  · intro v hv
    unfold dynamicHereditaryProtocol
    rw [SleepingProtocol.seq_awakeRounds, boundaryCollectProtocol_awakeRounds_one, hmid,
      SleepingProtocol.mapOutput_awakeRounds, SleepingProtocol.keepInput_awakeRounds,
      SleepingProtocol.comapInput_awakeRounds]
    have htagv : tag v = none := by simp [tag, hv]
    have hcomp : ((fun p : Bool × ℕ × I × O × Multiset O ↦
        (if p.1 then some () else none, (p.2.1, (p.2.2.1, p.2.2.2.2)))) ∘ mid) =
        fun w ↦ (tag w, locIn w) := rfl
    rw [hcomp,
      SleepingProtocol.onOptionPartition_awakeRounds_none P_inner G tag locIn R_inner htagv]
  · rw [SleepingProtocol.awakeComplexity_le_iff]
    intro v
    by_cases hv : v ∈ S
    · unfold dynamicHereditaryProtocol
      rw [SleepingProtocol.seq_awakeRounds, boundaryCollectProtocol_awakeRounds_one, hmid,
        SleepingProtocol.mapOutput_awakeRounds, SleepingProtocol.keepInput_awakeRounds,
        SleepingProtocol.comapInput_awakeRounds]
      have htagv : tag v = some () := by simp [tag, hv]
      have hcomp : ((fun p : Bool × ℕ × I × O × Multiset O ↦
          (if p.1 then some () else none, (p.2.1, (p.2.2.1, p.2.2.2.2)))) ∘ mid) =
          fun w ↦ (tag w, locIn w) := rfl
      rw [hcomp, SleepingProtocol.onOptionPartition_awakeRounds_some P_inner G tag locIn () R_inner
        ⟨v, htagv⟩]
      rw [awakeRounds_induce_congr P_inner G locIn R_inner hS_eq v htagv hv]
      exact Nat.add_le_add_left
        ((P_inner.awakeRounds_le_awakeComplexity H (fun w ↦ locIn w.1) R_inner ⟨v, hv⟩).trans
          haw_inner) 1
    · unfold dynamicHereditaryProtocol
      rw [SleepingProtocol.seq_awakeRounds, boundaryCollectProtocol_awakeRounds_one, hmid,
        SleepingProtocol.mapOutput_awakeRounds, SleepingProtocol.keepInput_awakeRounds,
        SleepingProtocol.comapInput_awakeRounds]
      have htagv : tag v = none := by simp [tag, hv]
      have hcomp : ((fun p : Bool × ℕ × I × O × Multiset O ↦
          (if p.1 then some () else none, (p.2.1, (p.2.2.1, p.2.2.2.2)))) ∘ mid) =
          fun w ↦ (tag w, locIn w) := rfl
      rw [hcomp,
        SleepingProtocol.onOptionPartition_awakeRounds_none P_inner G tag locIn R_inner htagv]
      omega

/-- **Sharp Hereditary Repair of Lemma 5.1 (`lem:partialS`, `arXiv:2112.05344`,
`main.tex:270–276`)**: for any `HereditaryOLocalProblem` `P` (such as `(Δ + 1)`-coloring), given
any proper `d`-coloring `c` (`d ≥ 1`) of the affected subgraph `G[S]`, executing
`boundaryCollectProtocol` followed by `algorithmA` on `G[S]` (`h = Nat.clog 2 d`) produces a valid
global solution `P.Valid G x f` in `1 + 2 ^ (h + 1) ≤ 4 * d + 1` clock rounds, spending exactly `1`
awake round on every vertex outside `S` and at most `h + 2` awake rounds on every vertex in `S`. -/
theorem lemma5_1_hereditary_repair.{u} {I O : Type*} (P : HereditaryOLocalProblem.{u} I O)
    {d : ℕ} (hd : 1 ≤ d) :
    let h := Nat.clog 2 d
    let Q := dynamicHereditaryProtocol (algorithmA (fun p : I × Multiset O ↦ fun ms ↦
      P.decide p.1 (p.2 + ms)) h)
    let R := 1 + 2 ^ (h + 1)
    R ≤ 4 * d + 1 ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G_old G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V)
      (_h_unchanged : ∀ u ∉ S, ∀ w, G.Adj u w ↔ G_old.Adj u w)
      {c : V → ℕ} (_hc_prop : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v)
      (_hc_lt : ∀ u ∈ S, c u < d)
      (x : V → I) (f_old : V → O) (_h_old : P.Valid G_old x f_old),
      let inp : V → Bool × ℕ × I × O := fun w ↦ (decide (w ∈ S), c w, x w, f_old w)
      P.Valid G x (Q.run G inp R) ∧
      (∀ v ∉ S, Q.awakeRounds G inp R v = 1) ∧
      Q.awakeComplexity G inp R ≤ h + 2 := by
  intro h Q R
  refine ⟨by
    have := two_pow_clog_add_one_le (d := d) hd
    dsimp only [R, h]
    omega, ?_⟩
  intro V _ _ G_old G _ S h_unchanged c hc_prop hc_lt x f_old h_old
  let rule' : (I × Multiset O) → Multiset O → O := fun p ms ↦ P.decide p.1 (p.2 + ms)
  have hres := dynamicHereditaryProtocol_spec P (algorithmA rule' h) G_old G S h_unchanged c x
    f_old h_old (2 ^ (h + 1)) (h + 1) ?_
  · exact ⟨hres.1, hres.2.1, hres.2.2.trans (by omega)⟩
  · let H := G.induce {v : V | v ∈ S}
    have hcH : ∀ u v : {v : V | v ∈ S}, H.Adj u v → c u.1 ≠ c v.1 := fun u v huv ↦
      hc_prop u.1 u.2 v.1 v.2 huv
    have hltH : ∀ u : {v : V | v ∈ S}, c u.1 < 2 ^ h := fun u ↦
      lt_of_lt_of_le (hc_lt u.1 u.2) (Nat.le_pow_clog (by omega) d)
    refine ⟨⟨orientationOfProperColoring H (fun w ↦ c w.1) hcH, funext fun u ↦ ?_⟩,
      algorithmA_awakeComplexity_le rule' h H _ _ (2 ^ (h + 1))⟩
    exact algorithmA_run H rule' h (fun w ↦ c w.1) hcH hltH _ u

/-- Degree bound for the affected subgraph `G[S]` under at most `t` edge additions: every vertex
in `S` has degree in `G[S]` at most `min Δ (2 * t) ≤ 2 * min Δ t`. -/
theorem degree_induce_affected_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ t : ℕ} (hdeg : ∀ u, G.degree u ≤ Δ)
    (E_add : Finset (Sym2 V)) (hE : E_add.card ≤ t)
    (S : Finset V) (hS : ∀ v, v ∈ S ↔ ∃ e ∈ E_add, v ∈ e)
    (u : {v : V | v ∈ S}) :
    (G.induce {v : V | v ∈ S}).degree u ≤ 2 * min Δ t := by
  classical
  let H := G.induce {v : V | v ∈ S}
  have hdeg_le_Δ : H.degree u ≤ Δ := by
    have hinj : Function.Injective (Subtype.val : {v : V | v ∈ S} → V) := Subtype.val_injective
    have hsub : (H.neighborFinset u).map ⟨Subtype.val, hinj⟩ ⊆ G.neighborFinset u.1 := by
      intro z hz
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
      exact (G.mem_neighborFinset u.1 z'.1).2 ((H.mem_neighborFinset u z').1 hz')
    have hcard := (Finset.card_le_card hsub).trans
      ((G.card_neighborFinset_eq_degree u.1).trans_le (hdeg u.1))
    rw [Finset.card_map, H.card_neighborFinset_eq_degree u] at hcard
    exact hcard
  have hdeg_le_2t : H.degree u ≤ 2 * t := by
    have hcard_S : Fintype.card {v : V | v ∈ S} ≤ 2 * E_add.card := by
      let Sfin : Finset V := E_add.biUnion fun e ↦ Finset.univ.filter fun v ↦ v ∈ e
      have hSfin_eq : ∀ v : V, v ∈ Sfin ↔ v ∈ S := fun v ↦ by
        simp only [Sfin, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hS]
      have hSfin_card : Sfin.card ≤ 2 * E_add.card := by
        calc Sfin.card
            ≤ ∑ e ∈ E_add, (Finset.univ.filter fun v : V ↦ v ∈ e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ E_add, 2 := Finset.sum_le_sum fun e _ ↦ by
              induction e using Sym2.ind with
              | _ a b =>
                have hsub : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) ⊆ ({a, b} : Finset V) := by
                  intro v hv
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hv
                  simp [hv]
                exact (Finset.card_le_card hsub).trans Finset.card_le_two
          _ = 2 * E_add.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hcard_eq : Fintype.card {v : V | v ∈ S} = Sfin.card := by
        rw [Fintype.card_subtype]
        congr 1
        ext v
        simp [hSfin_eq]
      rw [hcard_eq]
      exact hSfin_card
    have hdeg_lt : H.degree u < Fintype.card {v : V | v ∈ S} := H.degree_lt_card_verts u
    omega
  change H.degree u ≤ 2 * min Δ t
  rcases le_total Δ t with hle | hle
  · rw [min_eq_left hle]; omega
  · rw [min_eq_right hle]; omega

/-! ### Section 5.3: `r`-Hop Locality Bisimulation and Universal Disproof of Theorem 5.2 -/

/-- **`r`-hop locality bisimulation for arbitrary deterministic sleeping protocols**: if `D k u v`
is a monotone family of vertex relations matching inputs at every level and matching neighborhoods
from level `k + 1` to level `k`, then any `SleepingProtocol` reaches the exact same state at `u` in
`G₁` and `v` in `G₂` after `r` clock rounds whenever `D r u v`. -/
theorem sleepingProtocol_state_eq_of_ball_iso {V₁ V₂ I S M O : Type*}
    (P : SleepingProtocol I S M O)
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (G₂ : SimpleGraph V₂) [G₂.LocallyFinite]
    (x₁ : V₁ → I) (x₂ : V₂ → I)
    (D : ℕ → V₁ → V₂ → Prop)
    (hD_mono : ∀ k u v, D (k + 1) u v → D k u v)
    (hD_in : ∀ k u v, D k u v → x₁ u = x₂ v)
    (hD_step : ∀ k u v, D (k + 1) u v →
      ∃ e : {w // G₁.Adj u w} ≃ {w // G₂.Adj v w}, ∀ w, D k w.1 (e w).1) :
    ∀ r u v, D r u v → P.state G₁ x₁ r u = P.state G₂ x₂ r v := by
  intro r
  induction r with
  | zero =>
    intro u v hD
    simp only [SleepingProtocol.state_zero, hD_in 0 u v hD]
  | succ r ih =>
    intro u v hD
    rw [SleepingProtocol.state_succ, SleepingProtocol.state_succ]
    have hst_uv : P.state G₁ x₁ r u = P.state G₂ x₂ r v := ih u v (hD_mono r u v hD)
    rw [hst_uv]
    split_ifs with haw
    · congr 1
      obtain ⟨e, he⟩ := hD_step r u v hD
      classical
      let f₁ : {w // w ∈ G₁.neighborFinset u} ≃ {w // G₁.Adj u w} :=
        Equiv.subtypeEquivRight fun w ↦ G₁.mem_neighborFinset u w
      let f₂ : {w // w ∈ G₂.neighborFinset v} ≃ {w // G₂.Adj v w} :=
        Equiv.subtypeEquivRight fun w ↦ G₂.mem_neighborFinset v w
      let e' : {w // w ∈ G₁.neighborFinset u} ≃ {w // w ∈ G₂.neighborFinset v} :=
        (f₁.trans e).trans f₂.symm
      have he' : ∀ w : {w // w ∈ G₁.neighborFinset u}, D r w.1 (e' w).1 := fun w ↦ he (f₁ w)
      have hms₁ : (((G₁.neighborFinset u).filter fun w ↦
            P.isAwake r (P.state G₁ x₁ r w)).val.map fun w ↦ P.send r (P.state G₁ x₁ r w)) =
          (((G₁.neighborFinset u).attach.filter fun w ↦
            P.isAwake r (P.state G₁ x₁ r w.1)).val.map fun w ↦ P.send r (P.state G₁ x₁ r w.1)) := by
        have hfin : (G₁.neighborFinset u).filter (fun w ↦ P.isAwake r (P.state G₁ x₁ r w)) =
            ((G₁.neighborFinset u).attach.filter fun w ↦
              P.isAwake r (P.state G₁ x₁ r w.1)).map (Function.Embedding.subtype _) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.subtype_apply,
            Finset.mem_attach, true_and]
          constructor
          · rintro ⟨hw, haw'⟩; exact ⟨⟨w, hw⟩, haw', rfl⟩
          · rintro ⟨⟨w', hw'⟩, haw', rfl⟩; exact ⟨hw', haw'⟩
        rw [hfin, Finset.map_val, Multiset.map_map]
        rfl
      have hms₂ : (((G₂.neighborFinset v).filter fun w ↦
            P.isAwake r (P.state G₂ x₂ r w)).val.map fun w ↦ P.send r (P.state G₂ x₂ r w)) =
          (((G₂.neighborFinset v).attach.filter fun w ↦
            P.isAwake r (P.state G₂ x₂ r w.1)).val.map fun w ↦ P.send r (P.state G₂ x₂ r w.1)) := by
        have hfin : (G₂.neighborFinset v).filter (fun w ↦ P.isAwake r (P.state G₂ x₂ r w)) =
            ((G₂.neighborFinset v).attach.filter fun w ↦
              P.isAwake r (P.state G₂ x₂ r w.1)).map (Function.Embedding.subtype _) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.subtype_apply,
            Finset.mem_attach, true_and]
          constructor
          · rintro ⟨hw, haw'⟩; exact ⟨⟨w, hw⟩, haw', rfl⟩
          · rintro ⟨⟨w', hw'⟩, haw', rfl⟩; exact ⟨hw', haw'⟩
        rw [hfin, Finset.map_val, Multiset.map_map]
        rfl
      rw [hms₁, hms₂]
      have hfin_map : ((G₂.neighborFinset v).attach.filter fun w ↦
            P.isAwake r (P.state G₂ x₂ r w.1)) =
          ((G₁.neighborFinset u).attach.filter fun w ↦
            P.isAwake r (P.state G₁ x₁ r w.1)).map e'.toEmbedding := by
        ext w₂
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_attach, true_and,
          Equiv.coe_toEmbedding]
        constructor
        · intro haw₂
          refine ⟨e'.symm w₂, ?_, e'.apply_symm_apply w₂⟩
          have heq := ih (e'.symm w₂).1 (e' (e'.symm w₂)).1 (he' (e'.symm w₂))
          rw [e'.apply_symm_apply] at heq
          rwa [heq]
        · rintro ⟨w₁, haw₁, rfl⟩
          have heq := ih w₁.1 (e' w₁).1 (he' w₁)
          rwa [← heq]
      rw [hfin_map, Finset.map_val, Multiset.map_map]
      refine Multiset.map_congr rfl fun w _ ↦ ?_
      change P.send r (P.state G₁ x₁ r w.1) = P.send r (P.state G₂ x₂ r (e' w).1)
      rw [ih w.1 (e' w).1 (he' w)]
    · rfl

/-- Output corollary of `sleepingProtocol_state_eq_of_ball_iso`. -/
theorem sleepingProtocol_run_eq_of_ball_iso {V₁ V₂ I S M O : Type*}
    (P : SleepingProtocol I S M O)
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (G₂ : SimpleGraph V₂) [G₂.LocallyFinite]
    (x₁ : V₁ → I) (x₂ : V₂ → I)
    (D : ℕ → V₁ → V₂ → Prop)
    (hD_mono : ∀ k u v, D (k + 1) u v → D k u v)
    (hD_in : ∀ k u v, D k u v → x₁ u = x₂ v)
    (hD_step : ∀ k u v, D (k + 1) u v →
      ∃ e : {w // G₁.Adj u w} ≃ {w // G₂.Adj v w}, ∀ w, D k w.1 (e w).1)
    {r : ℕ} {u : V₁} {v : V₂} (hD : D r u v) :
    P.run G₁ x₁ r u = P.run G₂ x₂ r v :=
  congrArg P.output (sleepingProtocol_state_eq_of_ball_iso P G₁ G₂ x₁ x₂ D hD_mono hD_in
    hD_step r u v hD)

/-- A `t`-cycle embedded into `Fin N` via an injective map `a : ZMod t → Fin N` (`t ≥ 3`). -/
def cycleEmbeddingGraph {N t : ℕ} (ht : 3 ≤ t) (a : ZMod t → Fin N)
    (ha : Function.Injective a) : SimpleGraph (Fin N) where
  Adj u v := ∃ i : ZMod t, (u = a i ∧ v = a (i + 1)) ∨ (u = a (i + 1) ∧ v = a i)
  symm := ⟨by
    rintro u v ⟨i, h | h⟩
    · exact ⟨i, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨i, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    rintro u ⟨i, h | h⟩
    · have heq : i = i + 1 := ha (h.1.symm.trans h.2)
      have h10 : (1 : ZMod t) = 0 := by linear_combination -heq
      have : NeZero t := ⟨by omega⟩
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one'' (by omega : t ≠ 1)] at hv
      omega
    · have heq : i + 1 = i := ha (h.1.symm.trans h.2)
      have h10 : (1 : ZMod t) = 0 := by linear_combination heq
      have : NeZero t := ⟨by omega⟩
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one'' (by omega : t ≠ 1)] at hv
      omega⟩

private theorem zmod_sub_one_ne_add_one {t : ℕ} (ht : 3 ≤ t) (i : ZMod t) : i - 1 ≠ i + 1 := by
  intro heq
  have h20 : (2 : ZMod t) = 0 := by linear_combination -heq
  have : NeZero t := ⟨by omega⟩
  have hval : ((2 : ℕ) : ZMod t).val = 0 := by simpa using congrArg ZMod.val h20
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < t)] at hval
  omega

/-- Exact adjacency characterization of `cycleEmbeddingGraph`. -/
theorem cycleEmbeddingGraph_adj_iff_exists {N t : ℕ} (ht : 3 ≤ t) (a : ZMod t → Fin N)
    (ha : Function.Injective a) (u v : Fin N) :
    (cycleEmbeddingGraph ht a ha).Adj u v ↔
      ∃ i : ZMod t, (u = a i ∧ v = a (i + 1)) ∨ (u = a (i + 1) ∧ v = a i) := by
  rfl

/-- Exact neighbor characterization of a cycle vertex `a i` in `cycleEmbeddingGraph`. -/
theorem cycleEmbeddingGraph_adj_iff {N t : ℕ} (ht : 3 ≤ t) (a : ZMod t → Fin N)
    (ha : Function.Injective a) (i : ZMod t) (w : Fin N) :
    (cycleEmbeddingGraph ht a ha).Adj (a i) w ↔ w = a (i - 1) ∨ w = a (i + 1) := by
  constructor
  · rintro ⟨j, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · have hij : i = j := ha h1
      subst hij; exact Or.inr rfl
    · have hij : i = j + 1 := ha h1
      have hj : j = i - 1 := by linear_combination -hij
      subst hj; exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨i - 1, Or.inr ⟨by rw [sub_add_cancel], rfl⟩⟩
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- Every vertex of `cycleEmbeddingGraph` has degree at most `2`. -/
theorem cycleEmbeddingGraph_degree_le_two {N t : ℕ} (ht : 3 ≤ t) (a : ZMod t → Fin N)
    (ha : Function.Injective a) [DecidableRel (cycleEmbeddingGraph ht a ha).Adj] (u : Fin N) :
    (cycleEmbeddingGraph ht a ha).degree u ≤ 2 := by
  classical
  by_cases hu : ∃ i : ZMod t, u = a i
  · obtain ⟨i, rfl⟩ := hu
    have hsub : (cycleEmbeddingGraph ht a ha).neighborFinset (a i) ⊆ {a (i - 1), a (i + 1)} := by
      intro w hw
      have hadj := ((cycleEmbeddingGraph ht a ha).mem_neighborFinset (a i) w).1 hw
      rcases (cycleEmbeddingGraph_adj_iff ht a ha i w).1 hadj with rfl | rfl <;> simp
    rw [← (cycleEmbeddingGraph ht a ha).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hempty : (cycleEmbeddingGraph ht a ha).neighborFinset u = ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      rintro ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact hu ⟨i, rfl⟩
      · exact hu ⟨i + 1, rfl⟩
    rw [← (cycleEmbeddingGraph ht a ha).card_neighborFinset_eq_degree, hempty, Finset.card_empty]
    omega

/-- `cycleEmbeddingGraph` is formed by at most `t` edges. -/
theorem cycleEmbeddingGraph_edge_set {N t : ℕ} (ht : 3 ≤ t) (a : ZMod t → Fin N)
    (ha : Function.Injective a) :
    ∃ E : Finset (Sym2 (Fin N)), E.card ≤ t ∧
      ∀ u v, (cycleEmbeddingGraph ht a ha).Adj u v ↔ s(u, v) ∈ E := by
  classical
  have : NeZero t := ⟨by omega⟩
  refine ⟨Finset.univ.image fun i : ZMod t ↦ s(a i, a (i + 1)), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [ZMod.card t])
  · intro u v
    simp only [cycleEmbeddingGraph, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro ⟨i, h | h⟩
      · exact ⟨i, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
      · exact ⟨i, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨i, Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨i, Or.inr ⟨h2.symm, h1.symm⟩⟩

/-- Shifting the cycle parameterization by `+1` produces the exact same graph. -/
theorem cycleEmbeddingGraph_shift {N t : ℕ} (ht : 3 ≤ t) (a : ZMod t → Fin N)
    (ha : Function.Injective a) :
    cycleEmbeddingGraph ht (fun i ↦ a (i + 1)) (ha.comp fun _ _ h ↦ by linear_combination h) =
      cycleEmbeddingGraph ht a ha := by
  ext u v
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i + 1, Or.inl h⟩
    · exact ⟨i + 1, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · refine ⟨i - 1, Or.inl ?_⟩
      simpa [sub_add_cancel] using h
    · refine ⟨i - 1, Or.inr ?_⟩
      simpa [sub_add_cancel] using h

/-- **Path locality on embedded cycles**: if two injective `t`-cycles `a, b : ZMod t → Fin N`
agree on `{0, 1, …, 2 * r}`, then every `SleepingProtocol` produces the same round-`r` output at
the midpoint `a r = b r`. -/
theorem cycleEmbeddingGraph_path_locality {N t r : ℕ} {I S M O : Type*}
    (P : SleepingProtocol I S M O) (x : Fin N → I)
    (ht : 3 ≤ t)
    (a b : ZMod t → Fin N) (ha : Function.Injective a) (hb : Function.Injective b)
    (hagree : ∀ j : Fin (2 * r + 1), a (j.val : ZMod t) = b (j.val : ZMod t)) :
    let Ga := cycleEmbeddingGraph ht a ha
    let Gb := cycleEmbeddingGraph ht b hb
    let _ : DecidableRel Ga.Adj := Classical.decRel _
    let _ : DecidableRel Gb.Adj := Classical.decRel _
    P.run Ga x r (a (r : ZMod t)) = P.run Gb x r (b (r : ZMod t)) := by
  classical
  let Ga := cycleEmbeddingGraph ht a ha
  let Gb := cycleEmbeddingGraph ht b hb
  let D : ℕ → Fin N → Fin N → Prop := fun k u v ↦
    ∃ j : ℕ, k ≤ j ∧ j + k ≤ 2 * r ∧ u = a (j : ZMod t) ∧ v = b (j : ZMod t)
  have hD_mono : ∀ k u v, D (k + 1) u v → D k u v := by
    rintro k u v ⟨j, hj1, hj2, hu, hv⟩
    exact ⟨j, by omega, by omega, hu, hv⟩
  have hD_in : ∀ k u v, D k u v → x u = x v := by
    rintro k u v ⟨j, _, hj2, rfl, rfl⟩
    have hj_lt : j < 2 * r + 1 := by omega
    rw [hagree ⟨j, hj_lt⟩]
  have hD_step : ∀ k u v, D (k + 1) u v →
      ∃ e : {w // Ga.Adj u w} ≃ {w // Gb.Adj v w}, ∀ w, D k w.1 (e w).1 := by
    rintro k u v ⟨j, hj1, hj2, rfl, rfl⟩
    let pA : {w // Ga.Adj (a (j : ZMod t)) w} :=
      ⟨a ((j : ZMod t) - 1), (cycleEmbeddingGraph_adj_iff ht a ha _ _).2 (Or.inl rfl)⟩
    let nA : {w // Ga.Adj (a (j : ZMod t)) w} :=
      ⟨a ((j : ZMod t) + 1), (cycleEmbeddingGraph_adj_iff ht a ha _ _).2 (Or.inr rfl)⟩
    let pB : {w // Gb.Adj (b (j : ZMod t)) w} :=
      ⟨b ((j : ZMod t) - 1), (cycleEmbeddingGraph_adj_iff ht b hb _ _).2 (Or.inl rfl)⟩
    let nB : {w // Gb.Adj (b (j : ZMod t)) w} :=
      ⟨b ((j : ZMod t) + 1), (cycleEmbeddingGraph_adj_iff ht b hb _ _).2 (Or.inr rfl)⟩
    have hpA_ne : pA ≠ nA := fun h ↦
      zmod_sub_one_ne_add_one ht (j : ZMod t) (ha (congrArg Subtype.val h))
    have hpB_ne : pB ≠ nB := fun h ↦
      zmod_sub_one_ne_add_one ht (j : ZMod t) (hb (congrArg Subtype.val h))
    have hA_cases : ∀ w : {w // Ga.Adj (a (j : ZMod t)) w}, w = pA ∨ w = nA := fun w ↦ by
      rcases (cycleEmbeddingGraph_adj_iff ht a ha _ w.1).1 w.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hB_cases : ∀ w : {w // Gb.Adj (b (j : ZMod t)) w}, w = pB ∨ w = nB := fun w ↦ by
      rcases (cycleEmbeddingGraph_adj_iff ht b hb _ w.1).1 w.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    let e : {w // Ga.Adj (a (j : ZMod t)) w} ≃ {w // Gb.Adj (b (j : ZMod t)) w} :=
      { toFun := fun w ↦ if w = pA then pB else nB
        invFun := fun w ↦ if w = pB then pA else nA
        left_inv := fun w ↦ by
          rcases hA_cases w with rfl | rfl
          · simp
          · simp [hpA_ne.symm, hpB_ne.symm]
        right_inv := fun w ↦ by
          rcases hB_cases w with rfl | rfl
          · simp
          · simp [hpA_ne.symm, hpB_ne.symm] }
    refine ⟨e, fun w ↦ ?_⟩
    rcases hA_cases w with rfl | rfl
    · refine ⟨j - 1, by omega, by omega, ?_, ?_⟩
      · have hcast : ((j - 1 : ℕ) : ZMod t) = (j : ZMod t) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        simp [pA, hcast]
      · have hcast : ((j - 1 : ℕ) : ZMod t) = (j : ZMod t) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        simp [e, pB, hcast]
    · refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
      · simp [nA]
      · simp [e, hpA_ne.symm, nB]
  exact sleepingProtocol_run_eq_of_ball_iso P Ga Gb x x D hD_mono hD_in hD_step
    ⟨r, le_rfl, by omega, rfl, rfl⟩

/-- Extending any strictly monotone `m`-tuple in `{0, …, N - 1}` (`m ≤ t ≤ N`) to an injective
cycle parameterization `a : ZMod t → Fin N`. -/
theorem exists_cycle_extension {N t m : ℕ} (hmt : m ≤ t) (htN : t ≤ N) (ht_pos : 0 < t)
    (w : Fin m → ℕ) (hw_mono : StrictMono w) (hw_lt : ∀ i, w i < N) :
    ∃ a : ZMod t → Fin N, Function.Injective a ∧
      ∀ j : Fin m, a (j.val : ZMod t) = ⟨w j, hw_lt j⟩ := by
  classical
  have : NeZero t := ⟨by omega⟩
  let prefixImg : Finset (Fin N) := Finset.univ.image fun j : Fin m ↦ ⟨w j, hw_lt j⟩
  have hprefix_inj : Function.Injective (fun j : Fin m ↦ (⟨w j, hw_lt j⟩ : Fin N)) := by
    intro i j hij
    exact hw_mono.injective (congrArg Fin.val hij)
  have hprefix_card : prefixImg.card = m := by
    rw [Finset.card_image_of_injective _ hprefix_inj, Finset.card_univ, Fintype.card_fin]
  let rest : Finset (Fin N) := Finset.univ \ prefixImg
  have hrest_card : t - m ≤ rest.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hprefix_card]
    omega
  obtain ⟨restSub, hrestSub_sub, hrestSub_card⟩ := Finset.exists_subset_card_eq hrest_card
  let eRest : Fin (t - m) ≃ restSub := (Fintype.equivFinOfCardEq (by simp [hrestSub_card])).symm
  let a : ZMod t → Fin N := fun z ↦
    if hz : z.val < m then ⟨w ⟨z.val, hz⟩, hw_lt _⟩
    else (eRest ⟨z.val - m, by have := ZMod.val_lt z; omega⟩).1
  refine ⟨a, ?_, ?_⟩
  · intro z₁ z₂ heq
    have hz₁_lt := ZMod.val_lt z₁
    have hz₂_lt := ZMod.val_lt z₂
    apply ZMod.val_injective t
    by_cases h1 : z₁.val < m <;> by_cases h2 : z₂.val < m
    · simp only [a, h1, h2, ↓reduceDIte] at heq
      have := hprefix_inj heq
      exact congrArg Fin.val this
    · simp only [a, h1, h2, ↓reduceDIte] at heq
      have hmem1 : (⟨w ⟨z₁.val, h1⟩, hw_lt _⟩ : Fin N) ∈ prefixImg :=
        Finset.mem_image.2 ⟨⟨z₁.val, h1⟩, Finset.mem_univ _, rfl⟩
      have hmem2 : (eRest ⟨z₂.val - m, by omega⟩).1 ∈ rest :=
        hrestSub_sub (eRest ⟨z₂.val - m, by omega⟩).2
      rw [heq] at hmem1
      exact absurd hmem1 (Finset.mem_sdiff.1 hmem2).2
    · simp only [a, h1, h2, ↓reduceDIte] at heq
      have hmem2 : (⟨w ⟨z₂.val, h2⟩, hw_lt _⟩ : Fin N) ∈ prefixImg :=
        Finset.mem_image.2 ⟨⟨z₂.val, h2⟩, Finset.mem_univ _, rfl⟩
      have hmem1 : (eRest ⟨z₁.val - m, by omega⟩).1 ∈ rest :=
        hrestSub_sub (eRest ⟨z₁.val - m, by omega⟩).2
      rw [← heq] at hmem2
      exact absurd hmem2 (Finset.mem_sdiff.1 hmem1).2
    · simp only [a, h1, h2, ↓reduceDIte] at heq
      have := eRest.injective (Subtype.ext heq)
      have hval := congrArg Fin.val this
      dsimp only at hval
      omega
  · intro j
    have hval : ((j.val : ZMod t)).val = j.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [a, hval, j.isLt, ↓reduceDIte]

/-- Core lower-bound step: on `Fin N` with `3 ≤ t ≤ N`, `2 * r + 2 ≤ t`, and
`2 * r + 3 ≤ Nat.logStar N`, no deterministic sleeping protocol `P` can properly `3`-color every
embedded `t`-cycle in `r` clock rounds. -/
private theorem no_three_coloring_of_cycles {N t r : ℕ}
    (ht3 : 3 ≤ t) (htN : t ≤ N) (h2r : 2 * r + 2 ≤ t) (hN_ls : 2 * r + 3 ≤ Nat.logStar N)
    {I S M : Type*} (P : SleepingProtocol I S M ℕ) (x : Fin N → I) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (E_add : Finset (Sym2 (Fin N))),
      E_add.card ≤ t ∧
      (∀ u v, G.Adj u v ↔ s(u, v) ∈ E_add) ∧
      (∀ u, G.degree u ≤ 2) ∧
      ¬ (deltaPlusOneColoringOLocalProblem 2).Valid G (fun _ ↦ ()) (P.run G x r) := by
  classical
  by_contra hAll
  push Not at hAll
  have hcycle_ok : ∀ (a : ZMod t → Fin N) (ha : Function.Injective a),
      let G := cycleEmbeddingGraph ht3 a ha
      let _ : DecidableRel G.Adj := Classical.decRel _
      (∀ u v, G.Adj u v → P.run G x r u ≠ P.run G x r v) ∧
      (∀ u, P.run G x r u < 3) := fun a ha ↦ by
    let G := cycleEmbeddingGraph ht3 a ha
    let _ : DecidableRel G.Adj := Classical.decRel _
    obtain ⟨E, hE_card, hE_adj⟩ := cycleEmbeddingGraph_edge_set ht3 a ha
    have hdeg := cycleEmbeddingGraph_degree_le_two ht3 a ha
    have hval := (deltaPlusOneColoringOLocalProblem_valid_iff 2 G (fun _ ↦ ()) _).1
      (hAll G (Classical.decRel _) E hE_card hE_adj hdeg)
    exact ⟨fun u v huv ↦ hval.1 u v huv (hdeg u) (hdeg v), hval.2⟩
  let χ : (Fin (2 * r + 1) → ℕ) → Fin 3 := fun w ↦
    if h : StrictMono w ∧ ∀ i, w i < N then
      let hex := exists_cycle_extension (N := N) (t := t) (m := 2 * r + 1)
        (by omega) htN (by omega) w h.1 h.2
      let a := Classical.choose hex
      let ha := (Classical.choose_spec hex).1
      let G := cycleEmbeddingGraph ht3 a ha
      let _ : DecidableRel G.Adj := Classical.decRel _
      ⟨P.run G x r (a (r : ZMod t)), (hcycle_ok a ha).2 _⟩
    else ⟨0, by omega⟩
  have hshift : Cslib.IsShiftColoring N (2 * r) χ := by
    intro w hw_mono hw_lt
    have hinit_m : StrictMono (Fin.init w) ∧ ∀ i, Fin.init w i < N :=
      ⟨fun i j hij ↦ hw_mono (Fin.castSucc_lt_castSucc_iff.2 hij), fun i ↦ hw_lt i.castSucc⟩
    have htail_m : StrictMono (Fin.tail w) ∧ ∀ i, Fin.tail w i < N :=
      ⟨fun i j hij ↦ hw_mono (Fin.succ_lt_succ_iff.2 hij), fun i ↦ hw_lt i.succ⟩
    obtain ⟨c, hc_inj, hc_agree⟩ := exists_cycle_extension (N := N) (t := t) (m := 2 * r + 2)
      h2r htN (by omega) w hw_mono hw_lt
    let Gc := cycleEmbeddingGraph ht3 c hc_inj
    let _ : DecidableRel Gc.Adj := Classical.decRel _
    have hχ_init : (χ (Fin.init w)).val = P.run Gc x r (c (r : ZMod t)) := by
      dsimp only [χ]
      split_ifs
      let hex := exists_cycle_extension (N := N) (t := t) (m := 2 * r + 1)
        (by omega) htN (by omega) (Fin.init w) hinit_m.1 hinit_m.2
      let a := Classical.choose hex
      let ha := (Classical.choose_spec hex).1
      have ha_eq := (Classical.choose_spec hex).2
      have hagree : ∀ j : Fin (2 * r + 1), a (j.val : ZMod t) = c (j.val : ZMod t) := fun j ↦ by
        dsimp only [a]
        rw [ha_eq j]
        have := hc_agree j.castSucc
        simpa [Fin.init] using this.symm
      exact cycleEmbeddingGraph_path_locality P x ht3 a c ha hc_inj hagree
    have hχ_tail : (χ (Fin.tail w)).val = P.run Gc x r (c ((r : ZMod t) + 1)) := by
      dsimp only [χ]
      split_ifs
      let hex := exists_cycle_extension (N := N) (t := t) (m := 2 * r + 1)
        (by omega) htN (by omega) (Fin.tail w) htail_m.1 htail_m.2
      let b := Classical.choose hex
      let hb := (Classical.choose_spec hex).1
      have hb_eq := (Classical.choose_spec hex).2
      let c' : ZMod t → Fin N := fun i ↦ c (i + 1)
      have hc'_inj : Function.Injective c' := hc_inj.comp fun _ _ h ↦ by linear_combination h
      have hagree : ∀ j : Fin (2 * r + 1), b (j.val : ZMod t) = c' (j.val : ZMod t) := fun j ↦ by
        dsimp only [b]
        rw [hb_eq j]
        have := hc_agree j.succ
        simpa [c', Fin.tail, Nat.cast_add, Nat.cast_one] using this.symm
      have hloc := cycleEmbeddingGraph_path_locality P x ht3 b c' hb hc'_inj hagree
      have hGeq : cycleEmbeddingGraph ht3 c' hc'_inj = Gc :=
        cycleEmbeddingGraph_shift ht3 c hc_inj
      have hrun_eq : ∀ (G₁ G₂ : SimpleGraph (Fin N)) (hG : G₁ = G₂)
          [inst₁ : G₁.LocallyFinite] [inst₂ : G₂.LocallyFinite] (u : Fin N),
          P.run G₁ x r u = P.run G₂ x r u := by
        rintro G₁ _ rfl inst₁ inst₂ u
        have : inst₁ = inst₂ := Subsingleton.elim _ _
        subst this; rfl
      exact hloc.trans (hrun_eq _ _ hGeq _)
    intro heq
    have hval_eq : (χ (Fin.init w)).val = (χ (Fin.tail w)).val := congrArg Fin.val heq
    rw [hχ_init, hχ_tail] at hval_eq
    have hadj : Gc.Adj (c (r : ZMod t)) (c ((r : ZMod t) + 1)) :=
      ⟨(r : ZMod t), Or.inl ⟨rfl, rfl⟩⟩
    exact (hcycle_ok c hc_inj).1 _ _ hadj hval_eq
  have hlb := hshift.logStar_le
  have h3_le : Nat.logStar (Fintype.card (Fin 3)) ≤ 2 := by
    rw [Fintype.card_fin, Nat.logStar_le_iff]
    decide
  omega

/-- **Universal Disproof of Theorem 5.2 and Table 2 (`arXiv:2112.05344`, `main.tex:281–286`)**:
even for hereditary `3`-coloring (`Δ = 2`, `α = min Δ t = 2`) starting from the empty graph
`G_old = ⊥` with arbitrary precomputed vertex state `prep : Fin N → S₀`, for every constant `K`
there exist `N` and `t` (`3 ≤ t ≤ N`, so `β = min N t = t`) such that NO deterministic sleeping
protocol can maintain a proper `3`-coloring after `t` edge additions in
`K * (Nat.logStar (min N t) + 4)` clock rounds (hence in particular not in `O(α² + log* β)`,
`O(α + log* α · log* β)`, `O(α log α + log* β)`, or `O_ε(α^(1 + ε) + log* β)` clock rounds). -/
theorem thm5_2_logStar_beta_false (K : ℕ) :
    ∃ N t : ℕ, 3 ≤ t ∧ t ≤ N ∧
      ∀ {S₀ S M : Type*} (P : SleepingProtocol (S₀ × Unit) S M ℕ) (prep : Fin N → S₀),
        ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (E_add : Finset (Sym2 (Fin N))),
          E_add.card ≤ t ∧
          (∀ u v, G.Adj u v ↔ s(u, v) ∈ E_add) ∧
          (∀ u, G.degree u ≤ 2) ∧
          ¬ (deltaPlusOneColoringOLocalProblem 2).Valid G (fun _ ↦ ())
              (P.run G (fun u ↦ (prep u, ())) (K * (Nat.logStar (min N t) + 4))) := by
  obtain ⟨t, ht_eq⟩ : ∃ t, t = Nat.twoTower (2 * K + 6) := ⟨_, rfl⟩
  have ht_ls : Nat.logStar t = 2 * K + 6 := ht_eq ▸ Nat.logStar_twoTower (2 * K + 6)
  have ht_ge : 2 ^ (2 * K + 6) ≤ t := by
    have h1 : 2 * K + 6 ≤ Nat.twoTower (2 * K + 5) := Nat.lt_twoTower (2 * K + 5)
    have h2 : t = 2 ^ Nat.twoTower (2 * K + 5) := by
      rw [ht_eq, show 2 * K + 6 = (2 * K + 5) + 1 by omega, Nat.twoTower_succ]
    rw [h2]
    exact Nat.pow_le_pow_right (by omega) h1
  let r := K * (Nat.logStar t + 4)
  have h2r_lt_t : 2 * r + 2 < t := by
    have hpoly : ∀ k : ℕ, 2 * (k * (2 * k + 10)) + 2 < 2 ^ (2 * k + 6) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hpow : 2 ^ (2 * (k + 1) + 6) = 4 * 2 ^ (2 * k + 6) := by
          rw [show 2 * (k + 1) + 6 = (2 * k + 6) + 2 by omega, pow_add]
          ring
        have hge64 : 64 ≤ 2 ^ (2 * k + 6) :=
          (by norm_num : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    have hr_eq : r = K * (2 * K + 10) := by dsimp only [r]; rw [ht_ls]
    rw [hr_eq]
    exact lt_of_lt_of_le (hpoly K) ht_ge
  have ht3 : 3 ≤ t := by omega
  obtain ⟨N, hN_eq⟩ : ∃ N, N = Nat.twoTower (2 * r + 10) := ⟨_, rfl⟩
  have htN : t ≤ N := by
    rw [ht_eq, hN_eq]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact Nat.twoTower_monotone (by omega)
    · have : 2 * K + 6 ≤ 2 * r + 10 := by
        dsimp only [r]; rw [ht_ls]; nlinarith
      exact Nat.twoTower_monotone this
  have hN_ls : 2 * r + 3 ≤ Nat.logStar N := by
    rw [hN_eq, Nat.logStar_twoTower]; omega
  refine ⟨N, t, ht3, htN, fun {S₀ S M} P prep ↦ ?_⟩
  rw [min_eq_right htN]
  exact no_three_coloring_of_cycles ht3 htN (by omega) hN_ls P (fun u ↦ (prep u, ()))

/-! ### Section 5.4: Sharp Repairs of Theorem 5.2 and Table 2 for Hereditary O-LOCAL Problems -/

/-- Protocol `Q` dynamically repairs `P` after at most `t` edge additions with affected set `S`
on every `Δ`-bounded-degree graph with injective IDs `< C`, in `R` clock rounds, spending `1`
awake round outside `S` and at most `B` awake rounds overall. -/
abbrev RepairsDynamicOLocal.{u} {I S' M' O : Type*} (P : HereditaryOLocalProblem.{u} I O)
    (Q : SleepingProtocol (Bool × ℕ × I × O) S' M' O) (Δ t C R B : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G_old G : SimpleGraph V) [DecidableRel G.Adj]
    (E_add : Finset (Sym2 V)) (_hE : E_add.card ≤ t)
    (S : Finset V) (_hS : ∀ v, v ∈ S ↔ ∃ e ∈ E_add, v ∈ e)
    (_h_unchanged : ∀ u ∉ S, ∀ w, G.Adj u w ↔ G_old.Adj u w)
    {uid : V → ℕ} (_hdeg : ∀ u, G.degree u ≤ Δ)
    (_huid : Function.Injective uid) (_hC : ∀ v, uid v < C)
    (x : V → I) (f_old : V → O) (_h_old : P.Valid G_old x f_old),
    let inp : V → Bool × ℕ × I × O := fun w ↦ (decide (w ∈ S), uid w, x w, f_old w)
    P.Valid G x (Q.run G inp R) ∧
    (∀ v ∉ S, Q.awakeRounds G inp R v = 1) ∧
    Q.awakeComplexity G inp R ≤ B

private theorem repairsDynamicOLocal_of_solves.{u} {I S' M' O : Type*}
    (P : HereditaryOLocalProblem.{u} I O)
    (P_inner : SleepingProtocol (ℕ × (I × Multiset O)) S' M' O)
    {Δ t C R_inner B_inner B : ℕ}
    (h_inner : SolvesOLocalOnBoundedDeg (inducedPartialOLocal P) P_inner (2 * min Δ t) C
      R_inner B_inner)
    (hB : 1 + B_inner ≤ B) :
    RepairsDynamicOLocal P (dynamicHereditaryProtocol P_inner) Δ t C (1 + R_inner) B := by
  intro V _ _ G_old G _ E_add hE S hS h_unchanged uid hdeg huid hC x f_old h_old
  let H := G.induce {v : V | v ∈ S}
  have hdegH : ∀ u : {v : V | v ∈ S}, H.degree u ≤ 2 * min Δ t :=
    fun u ↦ degree_induce_affected_le G hdeg E_add hE S hS u
  have huidH : Function.Injective (fun w : {v : V | v ∈ S} ↦ uid w.1) :=
    fun a b hab ↦ Subtype.ext (huid hab)
  have hres := dynamicHereditaryProtocol_spec P P_inner G_old G S h_unchanged uid x f_old h_old
    R_inner B_inner
    (h_inner H hdegH huidH (fun u ↦ hC u.1)
      (fun w ↦ (x w.1, ((G.neighborFinset w.1).filter fun z ↦ z ∉ S).val.map f_old)))
  exact ⟨hres.1, hres.2.1, hres.2.2.trans hB⟩

/-- **Theorem 5.2 (Repaired for `HereditaryOLocalProblem` with `log* C`, `arXiv:2112.05344`,
`main.tex:281–283`)**: after at most `t` edge additions modifying `S`, with `α = min Δ t` and
vertex IDs `< C`, composing Linial's `O(α²)`-coloring with `algorithmA` on `G[S]` (after 1 global
boundary exchange round) maintains any `HereditaryOLocalProblem` in `O(log α + log* C)` awake
rounds (`1` awake round outside `S`) and `O(α² + log* C)` clock rounds. -/
theorem thm5_2_repaired.{u} {I O : Type*} (P : HereditaryOLocalProblem.{u} I O) (Δ t C : ℕ) :
    let α := min Δ t
    let d := 576 * (2 * α + 1) ^ 2
    let h := Nat.clog 2 d
    let P_inner := composeColoringWithAlgA
      (⟨ℕ, ℕ, linialColoringProtocol (2 * α) C⟩ : PackedSleepingProtocol ℕ ℕ)
      (defectiveColoringRounds C) (d - 1)
      (fun p : I × Multiset O ↦ fun ms ↦ P.decide p.1 (p.2 + ms))
    let Q := dynamicHereditaryProtocol P_inner
    let R := 1 + (defectiveColoringRounds C + 2 ^ (h + 1))
    R ≤ 2304 * (2 * α + 1) ^ 2 + 2 * Nat.logStar C + 5 ∧
    RepairsDynamicOLocal P Q Δ t C R
      (2 * Nat.clog 2 (2 * α + 1) + 2 * Nat.logStar C + 17) := by
  intro α d h P_inner Q R
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ (2 * α + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    dsimp only [d]; omega
  have hd_sub : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
  have h2pow : 2 ^ (h + 1) ≤ 4 * d := two_pow_clog_add_one_le hd_pos
  have hh_le : h ≤ 2 * Nat.clog 2 (2 * α + 1) + 10 := by
    have h576 : Nat.clog 2 576 ≤ 10 := Nat.clog_le_of_le_pow (by norm_num : 576 ≤ 2 ^ 10)
    have hsq : Nat.clog 2 ((2 * α + 1) ^ 2) ≤ 2 * Nat.clog 2 (2 * α + 1) := by
      refine Nat.clog_le_of_le_pow ?_
      rw [mul_comm 2 (Nat.clog 2 (2 * α + 1)), pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by omega : 1 < 2) (2 * α + 1)) 2
    have hmul : Nat.clog 2 (576 * (2 * α + 1) ^ 2) ≤
        Nat.clog 2 576 + Nat.clog 2 ((2 * α + 1) ^ 2) := by
      refine Nat.clog_le_of_le_pow ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by omega : 1 < 2) _)
        (Nat.le_pow_clog (by omega : 1 < 2) _)
    dsimp only [h, d]
    omega
  refine ⟨by
    have h4 : 2 ^ (h + 1) ≤ 2304 * (2 * α + 1) ^ 2 := by
      dsimp only [d] at h2pow
      linarith
    dsimp only [R]
    rw [defectiveColoringRounds_eq]
    omega, ?_⟩
  intro V _ _ G_old G _ E_add hE S hS h_unchanged uid hdeg huid hC x f_old h_old
  let H := G.induce {v : V | v ∈ S}
  have hdegH : ∀ u : {v : V | v ∈ S}, H.degree u ≤ 2 * α :=
    fun u ↦ degree_induce_affected_le G hdeg E_add hE S hS u
  have hlin := linialColoring_spec H hdegH
    (x := fun w : {v : V | v ∈ S} ↦ uid w.1)
    (fun u v huv heq ↦ huv.ne (Subtype.ext (huid heq)))
    (fun u ↦ hC u.1)
  have hlt_sub : ∀ u : {v : V | v ∈ S},
      (linialColoringProtocol (2 * α) C).run H (fun w ↦ uid w.1)
        (defectiveColoringRounds C) u < (d - 1) + 1 := by
    intro u; rw [hd_sub]; exact hlin.2.1 u
  have hcomp := composeColoringWithAlgA_spec (inducedPartialOLocal P)
    (⟨ℕ, ℕ, linialColoringProtocol (2 * α) C⟩ : PackedSleepingProtocol ℕ ℕ)
    (defectiveColoringRounds C) (defectiveColoringRounds C) (d - 1) H
    hlin.1 hlt_sub hlin.2.2
    (fun w ↦ (x w.1, ((G.neighborFinset w.1).filter fun z ↦ z ∉ S).val.map f_old))
  have hcomp_R : defectiveColoringRounds C + 2 ^ (Nat.clog 2 ((d - 1) + 1) + 1) =
      defectiveColoringRounds C + 2 ^ (h + 1) := by rw [hd_sub]
  rw [hcomp_R] at hcomp
  have hres := dynamicHereditaryProtocol_spec P P_inner G_old G S h_unchanged uid x f_old h_old
    (defectiveColoringRounds C + 2 ^ (h + 1))
    (defectiveColoringRounds C + (Nat.clog 2 ((d - 1) + 1) + 1)) hcomp
  refine ⟨hres.1, hres.2.1, hres.2.2.trans ?_⟩
  rw [hd_sub, defectiveColoringRounds_eq]
  omega

/-- **Table 2, Row 1 (Repaired with `log* C`, `arXiv:2112.05344`, `main.tex:286`)**: dynamic
hereditary O-LOCAL update via Algorithm 1 (`tradeoff_linear_clock`) on `G[S]` achieves
`O(log² α + log* α · log* C)` awake rounds (`1` awake round outside `S`) and
`O(α + log* α · log* C)` clock rounds. -/
theorem table2_linear_clock_repaired.{u} {I O : Type*} (P : HereditaryOLocalProblem.{u} I O)
    (Δ t C : ℕ) :
    let α := min Δ t
    let P_inner := composeColoringWithAlgA (algHColoring (2 * α) C)
      (algHColoringClock (2 * α) C) (2 * α)
      (fun p : I × Multiset O ↦ fun ms ↦ P.decide p.1 (p.2 + ms))
    let Q := dynamicHereditaryProtocol P_inner
    let R := 1 + (algHColoringClock (2 * α) C + 2 ^ (Nat.clog 2 (2 * α + 1) + 1))
    R ≤ 4000 * α + 4 * (Nat.logStar (2 * α) + 1) * (Nat.logStar C + 2) + 201 ∧
    RepairsDynamicOLocal P Q Δ t C R
      (20 * (Nat.clog 2 (2 * α + 1) + 11) ^ 2 +
        4 * (Nat.logStar (2 * α) + 1) * (Nat.logStar C + 2) + 1) := by
  intro α P_inner Q R
  have htr := tradeoff_linear_clock (inducedPartialOLocal P) (2 * α) C
  exact ⟨by dsimp only [R]; linarith [htr.1],
    repairsDynamicOLocal_of_solves P P_inner htr.2 (by omega)⟩

/-- **Table 2, Row 2 (Repaired with `log* C`, `arXiv:2112.05344`, `main.tex:286`)**: dynamic
hereditary O-LOCAL update via `tradeoff_kw_sub` on `G[S]` achieves `O(log² α + log* C)` awake
rounds (`1` awake round outside `S`) and `O(α log α + log* C)` clock rounds. -/
theorem table2_kw_sub_repaired.{u} {I O : Type*} (P : HereditaryOLocalProblem.{u} I O)
    (Δ t C : ℕ) :
    let α := min Δ t
    let P_inner := composeColoringWithAlgA (kwSubColoring (2 * α) C)
      (kwSubColoringClock (2 * α) C) (2 * α)
      (fun p : I × Multiset O ↦ fun ms ↦ P.decide p.1 (p.2 + ms))
    let Q := dynamicHereditaryProtocol P_inner
    let R := 1 + (kwSubColoringClock (2 * α) C + 2 ^ (Nat.clog 2 (2 * α + 1) + 1))
    R ≤ 8 * (2 * α + 1) * (Nat.clog 2 (2 * α + 1) + 11) + 2 * Nat.logStar C + 5 ∧
    RepairsDynamicOLocal P Q Δ t C R
      ((Nat.clog 2 (2 * α + 1) + 11) ^ 2 + 2 * Nat.logStar C + 6) := by
  intro α P_inner Q R
  have htr := tradeoff_kw_sub (inducedPartialOLocal P) (2 * α) C
  exact ⟨by dsimp only [R]; linarith [htr.1],
    repairsDynamicOLocal_of_solves P P_inner htr.2 (by omega)⟩

/-- **Table 2, Row 3 (Repaired with `log* C`, `arXiv:2112.05344`, `main.tex:286`)**: for every
`ε > 0`, dynamic hereditary O-LOCAL update via `tradeoff_poly_clock` on `G[S]` achieves
`O_ε(log α + log* C)` awake rounds (`1` awake round outside `S`) and
`O_ε((α + 1)^(1 + ε) + log* C)` clock rounds. -/
theorem table2_poly_clock_repaired.{u} {I O : Type*} (P : HereditaryOLocalProblem.{u} I O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ K₂ : ℕ, ∀ (Δ t C : ℕ),
      let α := min Δ t
      let m := max 1 ⌈1 / ε⌉₊
      let P_inner := composeColoringWithAlgA (kwPolyColoring (2 * α) C m)
        (kwPolyColoringClock (2 * α) C m) (2 * α)
        (fun p : I × Multiset O ↦ fun ms ↦ P.decide p.1 (p.2 + ms))
      let Q := dynamicHereditaryProtocol P_inner
      let R := 1 + (kwPolyColoringClock (2 * α) C m + 2 ^ (Nat.clog 2 (2 * α + 1) + 1))
      (R : ℝ) ≤ K₂ * (((2 * α + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) + (Nat.logStar C : ℝ) + 1) ∧
      RepairsDynamicOLocal P Q Δ t C R
        (K₁ * (Nat.clog 2 (2 * α + 1) + Nat.logStar C + 1)) := by
  obtain ⟨K₁, K₂, htr⟩ := tradeoff_poly_clock (inducedPartialOLocal P) hε
  refine ⟨K₁ + 1, K₂ + 1, fun Δ t C ↦ ?_⟩
  intro α m P_inner Q R
  have htr' := htr (2 * α) C
  refine ⟨?_, repairsDynamicOLocal_of_solves P P_inner htr'.2 ?_⟩
  · have h1 : ((kwPolyColoringClock (2 * α) C m + 2 ^ (Nat.clog 2 (2 * α + 1) + 1) : ℕ) : ℝ) ≤
        (K₂ : ℝ) * (((2 * α + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) + (Nat.logStar C : ℝ) + 1) := htr'.1
    have hpos : (0 : ℝ) ≤ ((2 * α + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) + (Nat.logStar C : ℝ) := by
      positivity
    have hR : (R : ℝ) =
        1 + ((kwPolyColoringClock (2 * α) C m + 2 ^ (Nat.clog 2 (2 * α + 1) + 1) : ℕ) : ℝ) := by
      dsimp only [R]
      rw [Nat.cast_add, Nat.cast_one]
    rw [hR]
    have hK2 : ((K₂ + 1 : ℕ) : ℝ) = (K₂ : ℝ) + 1 := by push_cast; ring
    rw [hK2]
    nlinarith
  · have hmul : (K₁ + 1) * (Nat.clog 2 (2 * α + 1) + Nat.logStar C + 1) =
        K₁ * (Nat.clog 2 (2 * α + 1) + Nat.logStar C + 1) +
          (Nat.clog 2 (2 * α + 1) + Nat.logStar C + 1) := by ring
    omega

end Papers.arxiv_2112_05344
