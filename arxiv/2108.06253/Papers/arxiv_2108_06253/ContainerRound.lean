module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06253.ContainerProfiles

/-!
# Single-Round Multipartite Container Algorithm and Determinism

This module formalizes Subsection 5.2 (`The algorithm`) and Observations 5.4–5.5 of Section 5.3 of
Campos, Coulson, Serra, and Wötzel (`arXiv:2108.06253`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».RoundState`, `Papers.«arxiv-2108.06253».roundStateAt`,
  `Papers.«arxiv-2108.06253».roundStopStep`, `Papers.«arxiv-2108.06253».roundOut`,
  `Papers.«arxiv-2108.06253».roundActive`, `Papers.«arxiv-2108.06253».roundSigVerts`,
  `Papers.«arxiv-2108.06253».roundWasteVerts`:
  single-round container algorithm `(S1)–(S4)` and its terminal outputs.
* `Papers.«arxiv-2108.06253».obs_indep_roundOut`,
  `Papers.«arxiv-2108.06253».obs_round_determined_by_sig`:
  independence preservation (Observation 5.4) and signature determinism (Observation 5.5).

## Source correspondence

* `main.tex:957-1014` — Subsection 5.2 (`\label{sec:algorithm}`).
* `main.tex:1019-1037` — Observations 5.4 (`\label{obs:h-in-FF-Gn}`) & 5.5
  (`\label{obs:number-of-containers}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Single round of the container algorithm (`\label{sec:algorithm}`) -/

/-- Iteration state `(A^{(j)}, G_*^{(j)}, {u_0, …, u_{j-1}}, S^{(j)})` of one round. -/
structure RoundState (V E : Type*) where
  /-- Current active subhypergraph `\mathcal{A}^{(j)}`. -/
  active : MultiHypergraph V E
  /-- Current output multi-hypergraph `\mathcal{G}_*^{(j)}`. -/
  out : MultiHypergraph V E
  /-- Vertices `{u_0, …, u_{j-1}} ⊆ V_{i'}` already examined. -/
  used : Finset V
  /-- Step indices `S^{(j)} ⊆ {0, …, j-1}` with `u_k ∈ I`. -/
  sigSteps : Finset ℕ

/-- Initial round state `\mathcal{A}^{(0)} = G`, `\mathcal{G}_*^{(0)} = (V(G), ∅)`, `S = ∅`. -/
def initRoundState {V E : Type*} (G : MultiHypergraph V E) : RoundState V E where
  active := G
  out := {
    verts := G.verts
    edges := ∅
    inc := fun _ ↦ ∅
    inc_subset_verts := fun _ h ↦ False.elim (notMem_empty _ h)
    inc_eq_empty_of_notMem := fun _ _ ↦ rfl
  }
  used := ∅
  sigSteps := ∅

@[simp] lemma initRoundState_active {V E : Type*} (G : MultiHypergraph V E) :
    (initRoundState G).active = G := by rfl
@[simp] lemma initRoundState_out_verts {V E : Type*} (G : MultiHypergraph V E) :
    (initRoundState G).out.verts = G.verts := by rfl
@[simp] lemma initRoundState_out_edges {V E : Type*} (G : MultiHypergraph V E) :
    (initRoundState G).out.edges = ∅ := by rfl
@[simp] lemma initRoundState_used {V E : Type*} (G : MultiHypergraph V E) :
    (initRoundState G).used = ∅ := by rfl
@[simp] lemma initRoundState_sigSteps {V E : Type*} (G : MultiHypergraph V E) :
    (initRoundState G).sigSteps = ∅ := by rfl

/-- Stopping condition `(S1)` (`main.tex:979`). -/
def shouldStopRound {V E : Type*} [DecidableEq V] {r : ℕ} (b : ℕ)
    (parts : Fin r → Finset V) (i' : Fin r) (st : RoundState V E) : Prop :=
  b ≤ #st.sigSteps ∨ st.active.edges = ∅ ∨ parts i' \ st.used = ∅

lemma shouldStopRound_def {V E : Type*} [DecidableEq V] {r : ℕ} (b : ℕ)
    (parts : Fin r → Finset V) (i' : Fin r) (st : RoundState V E) :
    shouldStopRound b parts i' st ↔
      b ≤ #st.sigSteps ∨ st.active.edges = ∅ ∨ parts i' \ st.used = ∅ := by rfl

lemma rem_nonempty_of_not_shouldStopRound {V E : Type*} [DecidableEq V] {r : ℕ} {b : ℕ}
    {parts : Fin r → Finset V} {i' : Fin r} {st : RoundState V E}
    (h : ¬ shouldStopRound b parts i' st) : (parts i' \ st.used).Nonempty :=
  nonempty_iff_ne_empty.mpr fun hemp ↦ h (Or.inr (Or.inr hemp))

private noncomputable def rankOfVerts {V : Type*} [DecidableEq V] (verts : Finset V) (v : V) : ℕ :=
  if hv : v ∈ verts then (Fintype.equivFin verts ⟨v, hv⟩).val else 0

private noncomputable def vertScore {V E : Type*} [DecidableEq V] (A : MultiHypergraph V E)
    (verts : Finset V) (v : V) : ℕ :=
  A.degree v * (#verts + 1) + (#verts - rankOfVerts verts v)

/-- Deterministic selection `(S2)` of the `i'`-maximum vertex `u_j ∈ U` (`main.tex:968, 982`). -/
noncomputable def pickMaxDegVert {V E : Type*} [DecidableEq V] (A : MultiHypergraph V E)
    (verts U : Finset V) (hU : U.Nonempty) : V :=
  Classical.choose (Finset.exists_max_image U (vertScore A verts) hU)

lemma pickMaxDegVert_mem {V E : Type*} [DecidableEq V] (A : MultiHypergraph V E)
    (verts U : Finset V) (hU : U.Nonempty) : pickMaxDegVert A verts U hU ∈ U :=
  (Classical.choose_spec (Finset.exists_max_image U (vertScore A verts) hU)).1

lemma degree_le_pickMaxDegVert {V E : Type*} [DecidableEq V] (A : MultiHypergraph V E)
    (verts U : Finset V) (hU : U.Nonempty) {w : V} (hw : w ∈ U) :
    A.degree w ≤ A.degree (pickMaxDegVert A verts U hU) := by
  have hspec := (Classical.choose_spec (Finset.exists_max_image U (vertScore A verts) hU)).2 w hw
  change vertScore A verts w ≤ vertScore A verts (pickMaxDegVert A verts U hU) at hspec
  set vStar := pickMaxDegVert A verts U hU
  simp only [vertScore] at hspec
  have h1 : #verts - rankOfVerts verts w ≤ #verts := Nat.sub_le _ _
  have h2 : #verts - rankOfVerts verts vStar ≤ #verts := Nat.sub_le _ _
  by_contra hlt
  have hmul := Nat.mul_le_mul_right (#verts + 1) (Nat.succ_le_of_lt (not_le.mp hlt))
  rw [Nat.succ_mul] at hmul
  omega

private noncomputable def unionFinset {α : Type*} (s t : Finset α) : Finset α := by
  classical exact s ∪ t

@[simp] private lemma mem_unionFinset_iff {α : Type*} {s t : Finset α} {a : α} :
    a ∈ unionFinset s t ↔ a ∈ s ∨ a ∈ t := by
  classical simp [unionFinset]

private lemma card_unionFinset_of_disjoint {α : Type*} {s t : Finset α}
    (h : ∀ a, a ∈ s → a ∉ t) : #(unionFinset s t) = #s + #t := by
  classical
  simpa [unionFinset] using card_union_of_disjoint (Finset.disjoint_left.mpr h)

private lemma dite_pos_classical {α : Sort*} {P : Prop} {t : P → α} {f : ¬ P → α} (h : P) :
    @dite α P (Classical.dec P) t f = t h := by
  cases Classical.dec P with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private lemma dite_neg_classical {α : Sort*} {P : Prop} {t : P → α} {f : ¬ P → α} (h : ¬ P) :
    @dite α P (Classical.dec P) t f = f h := by
  cases Classical.dec P with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private lemma ite_pos_classical {α : Sort*} {P : Prop} {a b : α} (h : P) :
    @ite α P (Classical.dec P) a b = a := dite_pos_classical h

private lemma ite_neg_classical {α : Sort*} {P : Prop} {a b : α} (h : ¬ P) :
    @ite α P (Classical.dec P) a b = b := dite_neg_classical h

/-- Step `(S3)` output update `\mathcal{G}_*^{(j+1)}` when `u_j ∈ I` (`main.tex:987`). -/
noncomputable def extendOutHypergraph {V E : Type*} [DecidableEq V]
    (out active : MultiHypergraph V E) (u : V) : MultiHypergraph V E where
  verts := out.verts ∪ active.verts
  edges := unionFinset out.edges (active.incEdges u)
  inc e := @ite _ (e ∈ out.edges) (Classical.dec _) (out.inc e)
    (@ite _ (e ∈ active.incEdges u) (Classical.dec _) (active.inc e \ {u}) ∅)
  inc_subset_verts e he := by
    have hmem : e ∈ out.edges ∨ e ∈ active.incEdges u := mem_unionFinset_iff.mp he
    by_cases h1 : e ∈ out.edges
    · rw [ite_pos_classical h1]
      exact (out.inc_subset_verts h1).trans subset_union_left
    · have h2 := hmem.resolve_left h1
      rw [ite_neg_classical h1, ite_pos_classical h2]
      exact sdiff_subset.trans
        ((active.inc_subset_verts (MultiHypergraph.mem_incEdges_iff.mp h2).1).trans
          subset_union_right)
  inc_eq_empty_of_notMem e he := by
    have h1 : e ∉ out.edges := fun h ↦ he (mem_unionFinset_iff.mpr (Or.inl h))
    have h2 : e ∉ active.incEdges u := fun h ↦ he (mem_unionFinset_iff.mpr (Or.inr h))
    rw [ite_neg_classical h1, ite_neg_classical h2]

@[simp] lemma extendOutHypergraph_verts {V E : Type*} [DecidableEq V]
    (out active : MultiHypergraph V E) (u : V) :
    (extendOutHypergraph out active u).verts = out.verts ∪ active.verts := by rfl

@[simp] lemma mem_extendOutHypergraph_edges_iff {V E : Type*} [DecidableEq V]
    {out active : MultiHypergraph V E} {u : V} {e : E} :
    e ∈ (extendOutHypergraph out active u).edges ↔ e ∈ out.edges ∨ e ∈ active.incEdges u :=
  mem_unionFinset_iff

lemma extendOutHypergraph_inc_of_mem_left {V E : Type*} [DecidableEq V]
    {out active : MultiHypergraph V E} {u : V} {e : E} (he : e ∈ out.edges) :
    (extendOutHypergraph out active u).inc e = out.inc e :=
  ite_pos_classical he

lemma extendOutHypergraph_inc_of_mem_right {V E : Type*} [DecidableEq V]
    {out active : MultiHypergraph V E} {u : V} {e : E} (hnot : e ∉ out.edges)
    (he : e ∈ active.incEdges u) :
    (extendOutHypergraph out active u).inc e = active.inc e \ {u} := by
  change @ite _ (e ∈ out.edges) (Classical.dec _) _ _ = _
  rw [ite_neg_classical hnot, ite_pos_classical he]

lemma card_extendOutHypergraph_edges {V E : Type*} [DecidableEq V]
    {out active : MultiHypergraph V E} {u : V}
    (hdisj : ∀ e, e ∈ out.edges → e ∉ active.edges) :
    #(extendOutHypergraph out active u).edges = #out.edges + active.degree u := by
  rw [MultiHypergraph.degree_def]
  exact card_unionFinset_of_disjoint fun e he1 he2 ↦
    hdisj e he1 (active.incEdges_subset_edges u he2)

/-- Step `(S4)` cleanup `\mathcal{A}^{(j+1)}` (`main.tex:990-1003`). -/
noncomputable def cleanupActiveHypergraph {V E : Type*} [DecidableEq V] {r : ℕ}
    (H out' active : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (u : V) : MultiHypergraph V E :=
  let keep : E → Prop := fun e ↦
    u ∉ active.inc e ∧ ∀ v ∈ codegreeProfiles x',
      ∀ T ∈ largeCodegreeSets H out' parts r₀ m b x' v, ¬ (T ⊆ active.inc e)
  { verts := active.verts
    edges := @Finset.filter E keep (Classical.decPred _) active.edges
    inc := fun e ↦ @ite _ (e ∈ active.edges ∧ keep e) (Classical.dec _) (active.inc e) ∅
    inc_subset_verts := fun e he ↦ by
      have he' := (@Finset.mem_filter E keep (Classical.decPred _) active.edges e).mp he
      rw [ite_pos_classical he']
      exact active.inc_subset_verts he'.1
    inc_eq_empty_of_notMem := fun e he ↦
      ite_neg_classical fun h ↦
        he ((@Finset.mem_filter E keep (Classical.decPred _) active.edges e).mpr h) }

@[simp] lemma cleanupActiveHypergraph_verts {V E : Type*} [DecidableEq V] {r : ℕ}
    (H out' active : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (u : V) :
    (cleanupActiveHypergraph H out' active parts r₀ m b x' u).verts = active.verts := by rfl

@[simp] lemma mem_cleanupActiveHypergraph_edges_iff {V E : Type*} [DecidableEq V] {r : ℕ}
    {H out' active : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {x' : Fin r → ℕ} {u : V} {e : E} :
    e ∈ (cleanupActiveHypergraph H out' active parts r₀ m b x' u).edges ↔
      e ∈ active.edges ∧ u ∉ active.inc e ∧ ∀ v ∈ codegreeProfiles x',
        ∀ T ∈ largeCodegreeSets H out' parts r₀ m b x' v, ¬ (T ⊆ active.inc e) :=
  @Finset.mem_filter E _ (Classical.decPred _) active.edges e

lemma isSubhypergraph_cleanupActiveHypergraph {V E : Type*} [DecidableEq V] {r : ℕ}
    (H out' active : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (u : V) :
    (cleanupActiveHypergraph H out' active parts r₀ m b x' u).IsSubhypergraph active :=
  ⟨Subset.rfl, fun _ he ↦ (mem_cleanupActiveHypergraph_edges_iff.mp he).1, fun _ he ↦
    ite_pos_classical (mem_cleanupActiveHypergraph_edges_iff.mp he)⟩

/-- Single non-stopping iteration `(S2)–(S4)` (`main.tex:981-1003`). -/
noncomputable def roundStep {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) (j : ℕ) (st : RoundState V E)
    (h : ¬ shouldStopRound b parts i' st) : RoundState V E :=
  let u := pickMaxDegVert st.active G.verts (parts i' \ st.used)
    (rem_nonempty_of_not_shouldStopRound h)
  let out' := if u ∈ I then extendOutHypergraph st.out st.active u else st.out
  { active := cleanupActiveHypergraph H out' st.active parts r₀ m b x' u
    out := out'
    used := insert u st.used
    sigSteps := if u ∈ I then insert j st.sigSteps else st.sigSteps }

/-- State sequence `j ↦ st^{(j)}` of one round (`main.tex:974-1005`). -/
noncomputable def roundStateAt {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) : ℕ → RoundState V E
  | 0 => initRoundState G
  | j + 1 =>
    let st := roundStateAt H G parts r₀ m b x' i' I j
    @dite _ (shouldStopRound b parts i' st) (Classical.dec _) (fun _ ↦ st)
      (fun h ↦ roundStep H G parts r₀ m b x' i' I j st h)

@[simp] lemma roundStateAt_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundStateAt H G parts r₀ m b x' i' I 0 = initRoundState G := by rfl

lemma roundStateAt_succ_of_stop {V E : Type*} [DecidableEq V] {r : ℕ}
    {H G : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {x' : Fin r → ℕ} {i' : Fin r} {I : Finset V} {j : ℕ}
    (h : shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I j)) :
    roundStateAt H G parts r₀ m b x' i' I (j + 1) =
      roundStateAt H G parts r₀ m b x' i' I j :=
  dite_pos_classical h

lemma roundStateAt_succ_of_not_stop {V E : Type*} [DecidableEq V] {r : ℕ}
    {H G : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {x' : Fin r → ℕ} {i' : Fin r} {I : Finset V} {j : ℕ}
    (h : ¬ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I j)) :
    roundStateAt H G parts r₀ m b x' i' I (j + 1) =
      roundStep H G parts r₀ m b x' i' I j (roundStateAt H G parts r₀ m b x' i' I j) h :=
  dite_neg_classical h

lemma roundStep_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) (j : ℕ) (st : RoundState V E)
    (h : ¬ shouldStopRound b parts i' st) :
    let u := pickMaxDegVert st.active G.verts (parts i' \ st.used)
      (rem_nonempty_of_not_shouldStopRound h)
    let out' := if u ∈ I then extendOutHypergraph st.out st.active u else st.out
    roundStep H G parts r₀ m b x' i' I j st h =
      { active := cleanupActiveHypergraph H out' st.active parts r₀ m b x' u
        out := out'
        used := insert u st.used
        sigSteps := if u ∈ I then insert j st.sigSteps else st.sigSteps } := by rfl

/-! ### Invariants, stopping step, and Observations 5.4–5.5 (`main.tex:1012-1037`) -/

lemma roundStateAt_invariants {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) (j : ℕ) :
    let st := roundStateAt H G parts r₀ m b x' i' I j
    st.active.verts = G.verts ∧ st.active.IsSubhypergraph G ∧ st.out.verts = G.verts ∧
      (∀ e, e ∈ st.out.edges → e ∉ st.active.edges) ∧
      (∀ e ∈ st.out.edges, e ∈ G.edges ∧
        ∃ u ∈ st.used ∩ (I ∩ parts i'), u ∈ G.inc e ∧ st.out.inc e = G.inc e \ {u}) ∧
      st.used ⊆ parts i' ∧ (∀ u ∈ st.used, ∀ e ∈ st.active.edges, u ∉ st.active.inc e) ∧
      st.sigSteps ⊆ range j ∧ #st.sigSteps ≤ b ∧ #(st.used ∩ I) = #st.sigSteps := by
  induction j with
  | zero => simp
  | succ j ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hav, hasub, hov, hdisj, hout, hused, hnoinc, hsig_sub, hsig_le, hcard_eq⟩
    by_cases hstop : shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I j)
    · rw [roundStateAt_succ_of_stop hstop]
      exact ⟨hav, hasub, hov, hdisj, hout, hused, hnoinc,
        hsig_sub.trans (range_mono (Nat.le_succ j)), hsig_le, hcard_eq⟩
    · rw [roundStateAt_succ_of_not_stop hstop, roundStep_def]
      dsimp only
      set st := roundStateAt H G parts r₀ m b x' i' I j
      set u := pickMaxDegVert st.active G.verts (parts i' \ st.used)
        (rem_nonempty_of_not_shouldStopRound hstop)
      have hu_mem : u ∈ parts i' \ st.used := pickMaxDegVert_mem _ _ _ _
      have hu_part : u ∈ parts i' := (mem_sdiff.mp hu_mem).1
      have hu_not_used : u ∉ st.used := (mem_sdiff.mp hu_mem).2
      have hsig_lt : #st.sigSteps < b := not_le.mp fun hle ↦ hstop (Or.inl hle)
      set out' := if u ∈ I then extendOutHypergraph st.out st.active u else st.out
      have hcsub := isSubhypergraph_cleanupActiveHypergraph H out' st.active parts r₀ m b x' u
      refine ⟨hav, hcsub.trans hasub, ?_, ?_, ?_, insert_subset hu_part hused, ?_, ?_, ?_, ?_⟩
      · by_cases huI : u ∈ I <;> simp [out', huI, hov, hav]
      · intro e he he_act
        have he_cl := mem_cleanupActiveHypergraph_edges_iff.mp he_act
        by_cases huI : u ∈ I
        · simp only [out', huI, ↓reduceIte, mem_extendOutHypergraph_edges_iff,
            MultiHypergraph.mem_incEdges_iff] at he
          rcases he with he_old | ⟨_, hu_inc⟩
          · exact hdisj e he_old he_cl.1
          · exact he_cl.2.1 hu_inc
        · simp only [out', huI, ↓reduceIte] at he; exact hdisj e he he_cl.1
      · intro e he
        by_cases huI : u ∈ I
        · simp only [out', huI, ↓reduceIte, mem_extendOutHypergraph_edges_iff] at he ⊢
          by_cases he_old : e ∈ st.out.edges
          · obtain ⟨heG, w, hw, hwinc, hweq⟩ := hout e he_old
            exact ⟨heG, w, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hw).1,
              (mem_inter.mp hw).2⟩, hwinc, (extendOutHypergraph_inc_of_mem_left he_old).trans hweq⟩
          · obtain ⟨he_act, hu_inc⟩ := MultiHypergraph.mem_incEdges_iff.mp (he.resolve_left he_old)
            refine ⟨hasub.2.1 he_act, u, mem_inter.mpr ⟨mem_insert_self u _,
              mem_inter.mpr ⟨huI, hu_part⟩⟩, hasub.2.2 he_act ▸ hu_inc, ?_⟩
            rw [extendOutHypergraph_inc_of_mem_right he_old (he.resolve_left he_old),
              hasub.2.2 he_act]
        · simp only [out', huI, ↓reduceIte] at he ⊢
          obtain ⟨heG, w, hw, hwinc, hweq⟩ := hout e he
          exact ⟨heG, w, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hw).1,
            (mem_inter.mp hw).2⟩, hwinc, hweq⟩
      · intro w hw e he_act
        have he_cl := mem_cleanupActiveHypergraph_edges_iff.mp he_act
        rw [hcsub.2.2 he_act]
        rcases mem_insert.mp hw with rfl | hw_old
        · exact he_cl.2.1
        · exact hnoinc w hw_old e he_cl.1
      · by_cases huI : u ∈ I <;> simp only [huI, ↓reduceIte]
        · exact insert_subset (mem_range.mpr (Nat.lt_succ_self j))
            (hsig_sub.trans (range_mono (Nat.le_succ j)))
        · exact hsig_sub.trans (range_mono (Nat.le_succ j))
      · by_cases huI : u ∈ I
        · simp only [huI, ↓reduceIte]
          exact (card_insert_le j st.sigSteps).trans (Nat.succ_le_of_lt hsig_lt)
        · simp only [huI, ↓reduceIte]; exact hsig_le
      · have hj_not : j ∉ st.sigSteps := fun hj ↦ (mem_range.mp (hsig_sub hj)).ne rfl
        change #(insert u st.used ∩ I) = #(if u ∈ I then insert j st.sigSteps else st.sigSteps)
        by_cases huI : u ∈ I
        · have hins : insert u st.used ∩ I = insert u (st.used ∩ I) := by
            ext w; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨h, hwI⟩ ↦ h.elim Or.inl fun hw ↦ Or.inr ⟨hw, hwI⟩,
              fun h ↦ h.elim (fun hwu ↦ ⟨Or.inl hwu, hwu ▸ huI⟩) fun ⟨hw, hwI⟩ ↦ ⟨Or.inr hw, hwI⟩⟩
          have hu_not : u ∉ st.used ∩ I := fun hm ↦ hu_not_used (mem_inter.mp hm).1
          simp only [huI, ↓reduceIte]
          rw [hins, card_insert_of_notMem hu_not, card_insert_of_notMem hj_not, hcard_eq]
        · have hins : insert u st.used ∩ I = st.used ∩ I := by
            ext w; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨hw, hwI⟩ ↦ ⟨hw.resolve_left (by rintro rfl; exact huI hwI), hwI⟩,
              fun ⟨hw, hwI⟩ ↦ ⟨Or.inr hw, hwI⟩⟩
          simp only [huI, ↓reduceIte]
          rw [hins, hcard_eq]

lemma roundStateAt_mono {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    let st₁ := roundStateAt H G parts r₀ m b x' i' I j₁
    let st₂ := roundStateAt H G parts r₀ m b x' i' I j₂
    st₂.active.IsSubhypergraph st₁.active ∧ st₁.out.IsSubhypergraph st₂.out ∧
      st₁.used ⊆ st₂.used ∧ (shouldStopRound b parts i' st₁ → st₂ = st₁) := by
  induction hle with
  | refl =>
    exact ⟨MultiHypergraph.IsSubhypergraph.refl _, MultiHypergraph.IsSubhypergraph.refl _,
      Subset.rfl, fun _ ↦ rfl⟩
  | @step k hle ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨ha, ho, hu, hst⟩
    by_cases hstop : shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I k)
    · rw [roundStateAt_succ_of_stop hstop]; exact ⟨ha, ho, hu, hst⟩
    · rw [roundStateAt_succ_of_not_stop hstop, roundStep_def]
      dsimp only
      set stk := roundStateAt H G parts r₀ m b x' i' I k
      set u := pickMaxDegVert stk.active G.verts (parts i' \ stk.used)
        (rem_nonempty_of_not_shouldStopRound hstop)
      set out' := if u ∈ I then extendOutHypergraph stk.out stk.active u else stk.out
      have hout_sub : stk.out.IsSubhypergraph out' := by
        by_cases huI : u ∈ I
        · simp only [out', huI, ↓reduceIte]
          exact ⟨subset_union_left, fun e he ↦ mem_extendOutHypergraph_edges_iff.mpr (Or.inl he),
            fun e he ↦ (extendOutHypergraph_inc_of_mem_left he).symm⟩
        · simp only [out', huI, ↓reduceIte]; exact MultiHypergraph.IsSubhypergraph.refl _
      exact ⟨(isSubhypergraph_cleanupActiveHypergraph H out' stk.active parts r₀ m b x' u).trans ha,
        ho.trans hout_sub, hu.trans (subset_insert u _),
        fun hs₁ ↦ False.elim (hstop (hst hs₁ ▸ hs₁))⟩

lemma shouldStopRound_card_part {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I #(parts i')) := by
  by_contra hnot
  have hcard : ∀ k ≤ #(parts i') + 1,
      #(roundStateAt H G parts r₀ m b x' i' I k).used = k := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ #(parts i') := Nat.le_of_succ_le_succ hk
      have hnot_k : ¬ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I k) :=
        fun hs ↦ hnot ((roundStateAt_mono H G parts r₀ m b x' i' I hk_le).2.2.2 hs ▸ hs)
      rw [roundStateAt_succ_of_not_stop hnot_k, roundStep_def]; dsimp only
      set stk := roundStateAt H G parts r₀ m b x' i' I k
      have hu_not : pickMaxDegVert stk.active G.verts (parts i' \ stk.used)
          (rem_nonempty_of_not_shouldStopRound hnot_k) ∉ stk.used :=
        (mem_sdiff.mp (pickMaxDegVert_mem stk.active G.verts _ _)).2
      rw [card_insert_of_notMem hu_not, ih (Nat.le_of_succ_le hk)]
  have hle := card_le_card
    (roundStateAt_invariants H G parts r₀ m b x' i' I (#(parts i') + 1)).2.2.2.2.2.1
  have heq := hcard (#(parts i') + 1) le_rfl
  omega

/-- Stopping step `L ≤ |V_{i'}|` of a single round (`main.tex:979, 1012`). -/
noncomputable def roundStopStep {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) : ℕ :=
  @Nat.find (fun j ↦ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I j))
    (Classical.decPred _) ⟨#(parts i'), shouldStopRound_card_part H G parts r₀ m b x' i' I⟩

lemma shouldStopRound_roundStopStep {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    shouldStopRound b parts i'
      (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)) :=
  @Nat.find_spec (fun j ↦ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I j))
    (Classical.decPred _) ⟨#(parts i'), shouldStopRound_card_part H G parts r₀ m b x' i' I⟩

lemma not_shouldStopRound_of_lt_roundStopStep {V E : Type*} [DecidableEq V] {r : ℕ}
    {H G : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {x' : Fin r → ℕ} {i' : Fin r} {I : Finset V} {j : ℕ}
    (hj : j < roundStopStep H G parts r₀ m b x' i' I) :
    ¬ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I j) :=
  @Nat.find_min (fun k ↦ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I k))
    (Classical.decPred _) ⟨#(parts i'), shouldStopRound_card_part H G parts r₀ m b x' i' I⟩ j hj

lemma roundStopStep_le_card_part {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundStopStep H G parts r₀ m b x' i' I ≤ #(parts i') :=
  @Nat.find_min' (fun k ↦ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I k))
    (Classical.decPred _) ⟨#(parts i'), shouldStopRound_card_part H G parts r₀ m b x' i' I⟩
    #(parts i') (shouldStopRound_card_part H G parts r₀ m b x' i' I)

lemma roundStateAt_roundStopStep_eq_card_part {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I) =
      roundStateAt H G parts r₀ m b x' i' I #(parts i') :=
  ((roundStateAt_mono H G parts r₀ m b x' i' I
    (roundStopStep_le_card_part H G parts r₀ m b x' i' I)).2.2.2
    (shouldStopRound_roundStopStep H G parts r₀ m b x' i' I)).symm

/-- Output multi-hypergraph `\mathcal{G}_* = \mathcal{G}_*^{(L)}` (`main.tex:1005`). -/
noncomputable def roundOut {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) : MultiHypergraph V E :=
  (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).out

lemma roundOut_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundOut H G parts r₀ m b x' i' I =
      (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).out := by
  rfl

/-- Terminal active subhypergraph `\mathcal{A} = \mathcal{A}^{(L)}` (`main.tex:1005`). -/
noncomputable def roundActive {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) : MultiHypergraph V E :=
  (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).active

lemma roundActive_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundActive H G parts r₀ m b x' i' I =
      (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).active := by
  rfl

/-- Signature vertex set `\{u_j : j ∈ S\} ⊆ I ∩ V_{i'}` (`main.tex:965, 1032`). -/
noncomputable def roundSigVerts {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) : Finset V :=
  (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).used ∩ I

lemma roundSigVerts_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundSigVerts H G parts r₀ m b x' i' I =
      (roundStateAt H G parts r₀ m b x' i' I
        (roundStopStep H G parts r₀ m b x' i' I)).used ∩ I := by
  rfl

/-- Non-signature examined vertex set `\{u_j : j ∈ W\} ⊆ V_{i'} \setminus I` (`main.tex:1007`). -/
noncomputable def roundWasteVerts {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) : Finset V :=
  (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).used \ I

lemma roundWasteVerts_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundWasteVerts H G parts r₀ m b x' i' I =
      (roundStateAt H G parts r₀ m b x' i' I
        (roundStopStep H G parts r₀ m b x' i' I)).used \ I := by
  rfl

lemma roundSigVerts_subset {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundSigVerts H G parts r₀ m b x' i' I ⊆ I ∩ parts i' := by
  have hused := (roundStateAt_invariants H G parts r₀ m b x' i' I
    (roundStopStep H G parts r₀ m b x' i' I)).2.2.2.2.2.1
  exact fun _ hu ↦ mem_inter.mpr ⟨(mem_inter.mp hu).2, hused (mem_inter.mp hu).1⟩

lemma card_roundSigVerts_le {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    #(roundSigVerts H G parts r₀ m b x' i' I) ≤ b := by
  have hinv := roundStateAt_invariants H G parts r₀ m b x' i' I
    (roundStopStep H G parts r₀ m b x' i' I)
  exact hinv.2.2.2.2.2.2.2.2.2.trans_le hinv.2.2.2.2.2.2.2.2.1

lemma roundWasteVerts_subset {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    roundWasteVerts H G parts r₀ m b x' i' I ⊆ parts i' \ I :=
  sdiff_subset_sdiff
    (roundStateAt_invariants H G parts r₀ m b x' i' I
      (roundStopStep H G parts r₀ m b x' i' I)).2.2.2.2.2.1 Subset.rfl

lemma isPartiteBounded_roundOut {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) {G : MultiHypergraph V E} {parts : Fin r → Finset V}
    (r₀ m b : ℕ) {x : Fin r → ℕ} (hbdd : IsPartiteBounded G parts x) (i' : Fin r) (I : Finset V) :
    IsPartiteBounded (roundOut H G parts r₀ m b (x - basisVec i') i' I) parts
      (x - basisVec i') := by
  have hinv := roundStateAt_invariants H G parts r₀ m b (x - basisVec i') i' I
    (roundStopStep H G parts r₀ m b (x - basisVec i') i' I)
  rw [isPartiteBounded_iff, isPartite_def]
  refine ⟨⟨fun _ _ hij ↦ hbdd.isPartite.disjoint hij,
    hbdd.isPartite.biUnion_eq.trans hinv.2.2.1.symm⟩, fun e he k ↦ ?_⟩
  obtain ⟨heG, u, hu, huinc, hinc_eq⟩ := hinv.2.2.2.2.1 e he
  rw [show (roundOut H G parts r₀ m b (x - basisVec i') i' I).inc e = G.inc e \ {u} from hinc_eq]
  by_cases hki : k = i'
  · subst hki
    have hup : u ∈ G.inc e ∩ parts k := mem_inter.mpr ⟨huinc, (mem_inter.mp (mem_inter.mp hu).2).2⟩
    have hsd : (G.inc e \ {u}) ∩ parts k = (G.inc e ∩ parts k).erase u := by
      ext w; simp [mem_sdiff, mem_erase, and_left_comm, and_comm]
    have hle := hbdd.card_inter_le heG k
    rw [hsd, card_erase_of_mem hup]; simp only [Pi.sub_apply, basisVec_self]; omega
  · simp only [Pi.sub_apply, basisVec_ne hki, Nat.sub_zero]
    exact (card_le_card (inter_subset_inter_right sdiff_subset)).trans (hbdd.card_inter_le heG k)

/-- Observation 5.4 (`\label{obs:h-in-FF-Gn}`, `main.tex:1019-1026`): if `I` is independent in `G`,
then `I` is independent in `\mathcal{G}_*`. -/
theorem obs_indep_roundOut {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) {G : MultiHypergraph V E} (parts : Fin r → Finset V)
    (r₀ m b : ℕ) (x' : Fin r → ℕ) (i' : Fin r) {I : Finset V} (hI : IsIndepSet G I) :
    IsIndepSet (roundOut H G parts r₀ m b x' i' I) I := by
  have hinv := roundStateAt_invariants H G parts r₀ m b x' i' I
    (roundStopStep H G parts r₀ m b x' i' I)
  rw [isIndepSet_iff] at hI ⊢
  refine ⟨hI.1.trans_eq hinv.2.2.1.symm, fun e he hsub ↦ ?_⟩
  obtain ⟨heG, u, hu, _, hinc_eq⟩ := hinv.2.2.2.2.1 e he
  have huI : u ∈ I := (mem_inter.mp (mem_inter.mp hu).2).1
  refine hI.2 e heG fun w hw ↦ ?_
  by_cases hwu : w = u
  · exact hwu ▸ huI
  · exact hsub (hinc_eq.symm ▸ mem_sdiff.mpr ⟨hw, Finset.notMem_singleton.mpr hwu⟩)

/-- Observation 5.5 (`\label{obs:number-of-containers}`, `main.tex:1030-1037`): the entire round
execution and terminal outputs depend on `I` only through `{u_j : j ∈ S}`. -/
theorem obs_round_determined_by_sig {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) {I I' : Finset V}
    (hsig : roundSigVerts H G parts r₀ m b x' i' I = roundSigVerts H G parts r₀ m b x' i' I') :
    (∀ j : ℕ, roundStateAt H G parts r₀ m b x' i' I j =
        roundStateAt H G parts r₀ m b x' i' I' j) ∧
      roundStopStep H G parts r₀ m b x' i' I = roundStopStep H G parts r₀ m b x' i' I' ∧
      roundOut H G parts r₀ m b x' i' I = roundOut H G parts r₀ m b x' i' I' ∧
      roundWasteVerts H G parts r₀ m b x' i' I = roundWasteVerts H G parts r₀ m b x' i' I' := by
  have hsig_cap : (roundStateAt H G parts r₀ m b x' i' I #(parts i')).used ∩ I =
      (roundStateAt H G parts r₀ m b x' i' I' #(parts i')).used ∩ I' := by
    simpa only [roundSigVerts, roundStateAt_roundStopStep_eq_card_part] using hsig
  have hseq : ∀ j : ℕ, roundStateAt H G parts r₀ m b x' i' I j =
      roundStateAt H G parts r₀ m b x' i' I' j := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hstop : shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I j)
      · rw [roundStateAt_succ_of_stop hstop, roundStateAt_succ_of_stop (ih ▸ hstop), ih]
      · have hstop' : ¬ shouldStopRound b parts i' (roundStateAt H G parts r₀ m b x' i' I' j) :=
          ih ▸ hstop
        have hjcap : j + 1 ≤ #(parts i') := Nat.succ_le_of_lt (lt_of_not_ge fun hge ↦ hstop
          ((roundStateAt_mono H G parts r₀ m b x' i' I hge).2.2.2
            (shouldStopRound_card_part H G parts r₀ m b x' i' I) ▸
            shouldStopRound_card_part H G parts r₀ m b x' i' I))
        rw [roundStateAt_succ_of_not_stop hstop, roundStateAt_succ_of_not_stop hstop']
        let st := roundStateAt H G parts r₀ m b x' i' I j
        let u := pickMaxDegVert st.active G.verts (parts i' \ st.used)
          (rem_nonempty_of_not_shouldStopRound hstop)
        have hu_used : u ∈ (roundStateAt H G parts r₀ m b x' i' I #(parts i')).used := by
          refine (roundStateAt_mono H G parts r₀ m b x' i' I hjcap).2.2.1 ?_
          rw [roundStateAt_succ_of_not_stop hstop, roundStep_def]; exact mem_insert_self u _
        have hu_used' : u ∈ (roundStateAt H G parts r₀ m b x' i' I' #(parts i')).used := by
          refine (roundStateAt_mono H G parts r₀ m b x' i' I' hjcap).2.2.1 ?_
          rw [roundStateAt_succ_of_not_stop hstop', roundStep_def]
          simp [← ih, st, u]
        have hu_iff : u ∈ I ↔ u ∈ I' := by
          have h1 : u ∈ (roundStateAt H G parts r₀ m b x' i' I #(parts i')).used ∩ I ↔ u ∈ I :=
            ⟨fun hm ↦ (mem_inter.mp hm).2, fun hm ↦ mem_inter.mpr ⟨hu_used, hm⟩⟩
          have h2 : u ∈ (roundStateAt H G parts r₀ m b x' i' I' #(parts i')).used ∩ I' ↔ u ∈ I' :=
            ⟨fun hm ↦ (mem_inter.mp hm).2, fun hm ↦ mem_inter.mpr ⟨hu_used', hm⟩⟩
          exact h1.symm.trans ((Eq.to_iff (congrArg (u ∈ ·) hsig_cap)).trans h2)
        rw [roundStep_def, roundStep_def]
        simp only [← ih]
        by_cases huI : u ∈ I
        · have huI' : u ∈ I' := hu_iff.mp huI
          simp only [u, st] at huI huI'; simp [huI, huI']
        · have huI' : u ∉ I' := mt hu_iff.mpr huI
          simp only [u, st] at huI huI'; simp [huI, huI']
  have hL : roundStopStep H G parts r₀ m b x' i' I = roundStopStep H G parts r₀ m b x' i' I' :=
    le_antisymm
      (@Nat.find_min' _ (Classical.decPred _) _ _
        (hseq _ ▸ shouldStopRound_roundStopStep H G parts r₀ m b x' i' I'))
      (@Nat.find_min' _ (Classical.decPred _) _ _
        (hseq _ ▸ shouldStopRound_roundStopStep H G parts r₀ m b x' i' I))
  refine ⟨hseq, hL, by simp [roundOut, hL, hseq], ?_⟩
  simp only [roundWasteVerts, roundStateAt_roundStopStep_eq_card_part]
  have hused_eq : (roundStateAt H G parts r₀ m b x' i' I #(parts i')).used =
      (roundStateAt H G parts r₀ m b x' i' I' #(parts i')).used := by rw [hseq]
  ext w; simp only [mem_sdiff]
  exact ⟨fun ⟨hw, hwI⟩ ↦ ⟨hused_eq ▸ hw, fun hwI' ↦
      hwI (mem_inter.mp (hsig_cap.symm ▸ mem_inter.mpr ⟨hused_eq ▸ hw, hwI'⟩)).2⟩,
    fun ⟨hw', hwI'⟩ ↦ ⟨hused_eq.symm ▸ hw', fun hwI ↦
      hwI' (mem_inter.mp (hsig_cap ▸ mem_inter.mpr ⟨hused_eq.symm ▸ hw', hwI⟩)).2⟩⟩

end Papers.arxiv_2108_06253
