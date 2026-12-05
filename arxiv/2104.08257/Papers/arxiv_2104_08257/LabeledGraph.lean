module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Walsh, "A New Matroid Lift
   Construction and an Application to Group-Labeled Graphs", arXiv:2104.08257,
   https://arxiv.org/abs/2104.08257, DOI: https://doi.org/10.37236/10372. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08257.BiasedGraph

/-!
# Group-Labeled Graphs and the Fully $\Gamma$-Labeled Complete Graph $K_n^\Gamma$

This module formalizes the group-labeled graph definitions from Section 2 and the labeled edge
subsets $E_\alpha, E_A$ from Section 5 of Zach Walsh, *A New Matroid Lift Construction and an
Application to Group-Labeled Graphs* (`arXiv:2104.08257`).

## Main declarations

* `Papers.arxiv_2104_08257.OrientedStep`, `Papers.arxiv_2104_08257.walkGain`,
  `Papers.arxiv_2104_08257.IsSimpleClosedWalk`, `Papers.arxiv_2104_08257.cycleGains`,
  `Papers.arxiv_2104_08257.balancedCycles`,
  `Papers.arxiv_2104_08257.balancedCycles_hasThetaProperty`,
  `Papers.arxiv_2104_08257.groupBiasedGraph`,
  `Papers.arxiv_2104_08257.groupLiftMatroid`: group-labeled multigraphs `(G, dir, φ)`, walk
  and cycle gains, the theta property for balanced cycles, and Zaslavsky's group-lift matroid.
* `Papers.arxiv_2104_08257.LabeledEdge`, `Papers.arxiv_2104_08257.completeLabeledGraph`,
  `Papers.arxiv_2104_08257.canonicalDir`, `Papers.arxiv_2104_08257.canonicalGain`,
  `Papers.arxiv_2104_08257.completeBalancedCycles`,
  `Papers.arxiv_2104_08257.liftGraphMatroid`, `Papers.arxiv_2104_08257.labeledEdge`,
  `Papers.arxiv_2104_08257.labeledEdgeSet`, `Papers.arxiv_2104_08257.labeledEdgeSetOfSet`,
  `Papers.arxiv_2104_08257.balancedTriangle_mem_completeBalancedCycles`: the complete `Γ`-labeled
  graph $K_n^\Gamma$, its lift matroid $\mathrm{LG}(n, \Gamma)$, edge subsets $E_\alpha$ and
  $E_A$, and balanced 3-cycles.
-/

public section

open Set Graph Matroid
open scoped Graph Matroid Set.Notation

namespace Papers.arxiv_2104_08257

section GroupLabeled

variable {V E Γ : Type*} [Group Γ]

/-- An oriented edge traversal in a graph `G` equipped with reference orientation `dir`.
`forward = true` traverses `edge` from `(dir edge).1` to `(dir edge).2`; `forward = false`
traverses `edge` from `(dir edge).2` to `(dir edge).1`. -/
@[ext]
structure OrientedStep (G : Graph V E) (dir : E → V × V) where
  /-- The underlying edge of `G`. -/
  edge : E
  /-- Orientation direction (`true` for forward, `false` for backward). -/
  forward : Bool
  /-- Membership of `edge` in `E(G)`. -/
  mem_edgeSet : edge ∈ E(G)

namespace OrientedStep

variable {G : Graph V E} {dir : E → V × V}

/-- The starting vertex of an oriented step. -/
def src (s : OrientedStep G dir) : V := if s.forward then (dir s.edge).1 else (dir s.edge).2

/-- The ending vertex of an oriented step. -/
def dst (s : OrientedStep G dir) : V := if s.forward then (dir s.edge).2 else (dir s.edge).1

/-- Reversing the direction of an oriented step. -/
def rev (s : OrientedStep G dir) : OrientedStep G dir := ⟨s.edge, !s.forward, s.mem_edgeSet⟩

@[simp] theorem src_rev (s : OrientedStep G dir) : s.rev.src = s.dst := by
  cases s with | mk e f h => cases f <;> rfl

@[simp] theorem dst_rev (s : OrientedStep G dir) : s.rev.dst = s.src := by
  cases s with | mk e f h => cases f <;> rfl

@[simp] theorem rev_rev (s : OrientedStep G dir) : s.rev.rev = s := by
  cases s with | mk e f h => cases f <;> rfl

end OrientedStep

/-- The group gain of a single oriented step `s`: `φ s.edge` if forward, `(φ s.edge)⁻¹` if
backward. -/
@[expose]
def stepGain {G : Graph V E} {dir : E → V × V} (φ : E → Γ) (s : OrientedStep G dir) : Γ :=
  if s.forward then φ s.edge else (φ s.edge)⁻¹

/-- Unfolding characterization of `stepGain`. -/
theorem stepGain_def {G : Graph V E} {dir : E → V × V} (φ : E → Γ) (s : OrientedStep G dir) :
    stepGain φ s = if s.forward then φ s.edge else (φ s.edge)⁻¹ := rfl

@[simp]
theorem stepGain_rev {G : Graph V E} {dir : E → V × V} (φ : E → Γ) (s : OrientedStep G dir) :
    stepGain φ s.rev = (stepGain φ s)⁻¹ := by
  cases s with | mk e f h => cases f <;> simp [stepGain, OrientedStep.rev]

/-- The group gain `φ(W) = ∏ s ∈ W, stepGain φ s` of an oriented walk `W`. -/
@[expose]
def walkGain {G : Graph V E} {dir : E → V × V} (φ : E → Γ) (W : List (OrientedStep G dir)) : Γ :=
  (W.map (stepGain φ)).prod

@[simp] theorem walkGain_nil {G : Graph V E} {dir : E → V × V} (φ : E → Γ) :
    walkGain φ ([] : List (OrientedStep G dir)) = 1 := rfl

@[simp] theorem walkGain_cons {G : Graph V E} {dir : E → V × V} (φ : E → Γ)
    (s : OrientedStep G dir) (W : List (OrientedStep G dir)) :
    walkGain φ (s :: W) = stepGain φ s * walkGain φ W := rfl

@[simp] theorem walkGain_append {G : Graph V E} {dir : E → V × V} (φ : E → Γ)
    (W₁ W₂ : List (OrientedStep G dir)) :
    walkGain φ (W₁ ++ W₂) = walkGain φ W₁ * walkGain φ W₂ := by simp [walkGain]

theorem walkGain_reverse_rev {G : Graph V E} {dir : E → V × V} (φ : E → Γ)
    (W : List (OrientedStep G dir)) :
    walkGain φ (W.reverse.map OrientedStep.rev) = (walkGain φ W)⁻¹ := by
  induction W with
  | nil => simp
  | cons s W ih =>
    rw [List.reverse_cons, List.map_append, walkGain_append, walkGain_cons,
      ih, List.map_singleton, walkGain_cons, walkGain_nil, mul_one, stepGain_rev, mul_inv_rev]

/-- A list `W` of oriented steps in `(G, dir)` is a *simple closed walk* around `C : Set E` if `W`
is nonempty, consecutive steps connect head-to-tail, the walk closes up at its start vertex, the
traversed edges are distinct with set `C`, and the visited start vertices are distinct. -/
@[expose]
def IsSimpleClosedWalk (G : Graph V E) (dir : E → V × V) (C : Set E)
    (W : List (OrientedStep G dir)) : Prop :=
  ∃ (hW : W ≠ []),
    W.IsChain (fun s₁ s₂ ↦ s₁.dst = s₂.src) ∧
    (W.head hW).src = (W.getLast hW).dst ∧
    (W.map OrientedStep.edge).Nodup ∧
    {e | e ∈ W.map OrientedStep.edge} = C ∧
    (W.map OrientedStep.src).Nodup

/-- Unfolding equivalence for `IsSimpleClosedWalk`. -/
theorem isSimpleClosedWalk_def (G : Graph V E) (dir : E → V × V) (C : Set E)
    (W : List (OrientedStep G dir)) :
    IsSimpleClosedWalk G dir C W ↔
      ∃ (hW : W ≠ []),
        W.IsChain (fun s₁ s₂ ↦ s₁.dst = s₂.src) ∧
        (W.head hW).src = (W.getLast hW).dst ∧
        (W.map OrientedStep.edge).Nodup ∧
        {e | e ∈ W.map OrientedStep.edge} = C ∧
        (W.map OrientedStep.src).Nodup := Iff.rfl

/-- The set `φ(C) = {walkGain φ W | IsSimpleClosedWalk G dir C W}` of group values of simple closed
walks around `C`. -/
@[expose]
def cycleGains (G : Graph V E) (dir : E → V × V) (φ : E → Γ) (C : Set E) : Set Γ :=
  {g | ∃ W, IsSimpleClosedWalk G dir C W ∧ walkGain φ W = g}

/-- Unfolding equivalence for `cycleGains`. -/
theorem cycleGains_def (G : Graph V E) (dir : E → V × V) (φ : E → Γ) (C : Set E) :
    cycleGains G dir φ C = {g | ∃ W, IsSimpleClosedWalk G dir C W ∧ walkGain φ W = g} := rfl

/-- The set `ℬ_φ` of balanced cycles of a group-labeled graph `(G, dir, φ)`: circuits `C` of
`G.cycleMatroid` for which `1 ∈ cycleGains G dir φ C`. -/
@[expose]
def balancedCycles (G : Graph V E) (dir : E → V × V) (φ : E → Γ) : Set (Set E) :=
  {C | G.cycleMatroid.IsCircuit C ∧ (1 : Γ) ∈ cycleGains G dir φ C}

/-- Unfolding equivalence for `balancedCycles`. -/
theorem balancedCycles_def (G : Graph V E) (dir : E → V × V) (φ : E → Γ) :
    balancedCycles G dir φ =
      {C | G.cycleMatroid.IsCircuit C ∧ (1 : Γ) ∈ cycleGains G dir φ C} := rfl

/-- Membership characterization of `balancedCycles`. -/
@[simp, grind =]
theorem isBalancedCycle_iff (G : Graph V E) (dir : E → V × V) (φ : E → Γ) (C : Set E) :
    C ∈ balancedCycles G dir φ ↔
      G.cycleMatroid.IsCircuit C ∧ (1 : Γ) ∈ cycleGains G dir φ C := Iff.rfl

private noncomputable def orientedStepOfIsLink {G : Graph V E} {dir : E → V × V}
    {e : E} {u v : V} (h : G.IsLink e u v) : OrientedStep G dir := by
  classical
  exact ⟨e, decide (u = (dir e).1 ∧ v = (dir e).2), h.edge_mem⟩

private lemma orientedStepOfIsLink_src {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) : (orientedStepOfIsLink (dir := dir) h).src = u := by
  classical
  simp only [orientedStepOfIsLink, OrientedStep.src, decide_eq_true_eq]
  split_ifs with hfwd
  · exact hfwd.1.symm
  · exact ((h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem)).resolve_left hfwd).1.symm

private lemma orientedStepOfIsLink_dst {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) : (orientedStepOfIsLink (dir := dir) h).dst = v := by
  classical
  simp only [orientedStepOfIsLink, OrientedStep.dst, decide_eq_true_eq]
  split_ifs with hfwd
  · exact hfwd.2.symm
  · exact ((h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem)).resolve_left hfwd).2.symm

private lemma orientedStepOfIsLink_symm {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) (huv : u ≠ v) :
    orientedStepOfIsLink (dir := dir) h.symm = (orientedStepOfIsLink (dir := dir) h).rev := by
  classical
  ext
  · rfl
  · simp only [orientedStepOfIsLink, OrientedStep.rev]
    rcases h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [huv, huv.symm]

private noncomputable def toOrientedWalk {G : Graph V E} {dir : E → V × V} :
    ∀ {u v : V}, G.Walk u v → List (OrientedStep G dir)
  | _, _, .nil => []
  | _, _, .cons _ h p => orientedStepOfIsLink h :: toOrientedWalk p

private lemma toOrientedWalk_edges {G : Graph V E} {dir : E → V × V} {u v : V} (p : G.Walk u v) :
    (toOrientedWalk (dir := dir) p).map OrientedStep.edge = p.edges := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.edges_nil]
  | cons _ _ _ ih => simp [toOrientedWalk, orientedStepOfIsLink, Walk.edges_cons, ih]

private lemma toOrientedWalk_srcs {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u v : V} (p : G.Walk u v) :
    (toOrientedWalk (dir := dir) p).map OrientedStep.src = p.support.dropLast := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.support_nil]
  | cons e h p ih =>
    cases p with
    | nil =>
      simp [toOrientedWalk, orientedStepOfIsLink_src hdir, Walk.support_cons, Walk.support_nil]
    | cons e' h' p' =>
      rw [toOrientedWalk, List.map_cons, orientedStepOfIsLink_src hdir, Walk.support_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
      exact congrArg (_ :: ·) ih

private lemma toOrientedWalk_append {G : Graph V E} {dir : E → V × V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    toOrientedWalk (dir := dir) (p.append q) = toOrientedWalk p ++ toOrientedWalk q := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.nil_append]
  | cons _ _ _ ih => simp [toOrientedWalk, Walk.cons_append, ih]

private lemma toOrientedWalk_reverse_of_isPath {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) :
    toOrientedWalk (dir := dir) p.reverse = (toOrientedWalk p).reverse.map OrientedStep.rev := by
  induction p with
  | nil => simp [toOrientedWalk]
  | @cons a b c e h p' ih =>
    obtain ⟨hp', ha⟩ := (Walk.isPath_cons e h p').mp hp
    have hab : a ≠ b := fun hEq ↦ ha (hEq ▸ p'.start_mem_support)
    rw [Walk.reverse_cons, toOrientedWalk_append, ih hp', toOrientedWalk,
      List.reverse_cons, List.map_append]
    simp [h.symm.toWalk_eq_cons, toOrientedWalk, orientedStepOfIsLink_symm hdir h hab]

private lemma toOrientedWalk_isSimpleClosedWalk {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) :
    IsSimpleClosedWalk G dir (walkEdgeSet p) (toOrientedWalk p) := by
  have hne : toOrientedWalk (dir := dir) p ≠ [] := by
    cases p with | nil => exact (hp.ne_nil rfl).elim | cons _ _ _ => simp [toOrientedWalk]
  have hchain : ∀ {a b : V} (q : G.Walk a b),
      (toOrientedWalk (dir := dir) q).IsChain (fun s₁ s₂ ↦ s₁.dst = s₂.src) := by
    intro a b q; induction q with
    | nil => exact List.IsChain.nil
    | cons _ h q' ih =>
      cases q' with
      | nil => simp [toOrientedWalk]
      | cons _ h' q'' =>
        rw [toOrientedWalk, toOrientedWalk, List.isChain_cons_cons]
        exact ⟨(orientedStepOfIsLink_dst hdir h).trans (orientedStepOfIsLink_src hdir h').symm, ih⟩
  have hhead : ((toOrientedWalk (dir := dir) p).head hne).src = u := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ h _ => simp [toOrientedWalk, orientedStepOfIsLink_src hdir]
  have hlast : ∀ {a b : V} (q : G.Walk a b) (hq : toOrientedWalk (dir := dir) q ≠ []),
      ((toOrientedWalk (dir := dir) q).getLast hq).dst = b := by
    intro a b q; induction q with
    | nil => intro hq; exact (hq rfl).elim
    | cons _ h q' ih =>
      intro _; cases q' with
      | nil => simp [toOrientedWalk, orientedStepOfIsLink_dst hdir]
      | cons _ h' q'' =>
        have hq' : toOrientedWalk (dir := dir) (Walk.cons _ h' q'') ≠ [] := by simp [toOrientedWalk]
        simp only [toOrientedWalk]; exact ih hq'
  refine ⟨hne, hchain p, hhead.trans (hlast p hne).symm,
    (toOrientedWalk_edges p).symm ▸ (Walk.isTrail_def p).mp hp.isTrail, ?_, ?_⟩
  · ext e; simp [toOrientedWalk_edges]
  · rw [toOrientedWalk_srcs hdir]
    exact (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.support_tail_nodup

private lemma isSimpleClosedWalk_walkGain_eq_one_iff {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) (φ : E → Γ) {C : Set E}
    {W₁ W₂ : List (OrientedStep G dir)}
    (hW₁ : IsSimpleClosedWalk G dir C W₁) (hW₂ : IsSimpleClosedWalk G dir C W₂) :
    walkGain φ W₁ = 1 ↔ walkGain φ W₂ = 1 := by
  have hstep_link : ∀ s : OrientedStep G dir, G.IsLink s.edge s.src s.dst := fun s ↦ by
    have hd := hdir s.edge s.mem_edgeSet
    cases s with | mk e f h => cases f <;> simp [OrientedStep.src, OrientedStep.dst, hd, hd.symm]
  have hstep_eq_of_src : ∀ {s₁ s₂ : OrientedStep G dir},
      s₁.edge = s₂.edge → s₁.src = s₂.src → ¬ G.IsLoopAt s₁.edge s₁.src → s₁ = s₂ := by
    rintro ⟨e₁, f₁, h₁⟩ ⟨e₂, f₂, h₂⟩ rfl hsrc hnl; have hd := hdir e₁ h₁
    cases f₁ <;> cases f₂
    · rfl
    · simp only [OrientedStep.src, Bool.false_eq_true, ↓reduceIte] at hsrc
      have hloop : G.IsLink e₁ (dir e₁).2 (dir e₁).2 := by nth_rw 2 [hsrc]; exact hd.symm
      exact (hnl (isLink_self_iff.mp hloop)).elim
    · simp only [OrientedStep.src, ↓reduceIte, Bool.false_eq_true] at hsrc
      have hloop : G.IsLink e₁ (dir e₁).1 (dir e₁).1 := by nth_rw 2 [hsrc]; exact hd
      exact (hnl (isLink_self_iff.mp hloop)).elim
    · rfl
  have hlen_of_scw : ∀ {X Y : List (OrientedStep G dir)},
      IsSimpleClosedWalk G dir C X → IsSimpleClosedWalk G dir C Y → X.length = Y.length := by
    intro X Y ⟨_, _, _, hedX, hCX, _⟩ ⟨_, _, _, hedY, hCY, _⟩; classical
    have h1 : (X.map OrientedStep.edge).toFinset = (Y.map OrientedStep.edge).toFinset := by
      ext e; simp only [List.mem_toFinset]; exact Set.ext_iff.mp (hCX.trans hCY.symm) e
    have h2 := congrArg Finset.card h1
    rwa [List.toFinset_card_of_nodup hedX, List.toFinset_card_of_nodup hedY,
      List.length_map, List.length_map] at h2
  have hsrc_inj : ∀ {X : List (OrientedStep G dir)}, (X.map OrientedStep.src).Nodup →
      ∀ {i j} (hi : i < X.length) (hj : j < X.length), X[i].src = X[j].src → i = j := by
    intro X hnd i j hi hj heq; rw [List.nodup_iff_injective_getElem] at hnd
    exact Fin.ext_iff.mp (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using heq))
  have hedge_inj : ∀ {X : List (OrientedStep G dir)}, (X.map OrientedStep.edge).Nodup →
      ∀ {i j} (hi : i < X.length) (hj : j < X.length), X[i].edge = X[j].edge → i = j := by
    intro X hnd i j hi hj heq; rw [List.nodup_iff_injective_getElem] at hnd
    exact Fin.ext_iff.mp (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using heq))
  have hdst_getElem : ∀ {X : List (OrientedStep G dir)} (hX : IsSimpleClosedWalk G dir C X)
      {k} (hk : k < X.length),
      X[k].dst = (X[(k + 1) % X.length]'(Nat.mod_lt _ (by omega))).src := by
    intro X ⟨hneX, hchX, hclX, _, _, _⟩ k hk
    by_cases hk1 : k + 1 < X.length
    · have hmod : (k + 1) % X.length = k + 1 := Nat.mod_eq_of_lt hk1
      simp only [hmod]; exact List.isChain_iff_getElem.mp hchX k hk1
    · have hmod : (k + 1) % X.length = 0 := by
        have hkeq : k + 1 = X.length := by omega
        rw [hkeq, Nat.mod_self]
      simp only [hmod, ← List.head_eq_getElem hneX, hclX, List.getLast_eq_getElem]; congr 2; omega
  have hlen_eq := hlen_of_scw hW₁ hW₂
  obtain ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ := hW₁
  obtain ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩ := hW₂
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (List.length_pos_iff.mpr hne₁)) with hlen1 | hlen2
  · cases W₁ with
    | nil => exact (hne₁ rfl).elim
    | cons s₁ t₁ =>
      cases t₁ with
      | cons _ _ => simp at hlen1
      | nil =>
        cases W₂ with
        | nil => exact (hne₂ rfl).elim
        | cons s₂ t₂ =>
          cases t₂ with
          | cons _ _ => simp at hlen_eq
          | nil =>
            have hmem : s₁.edge ∈ {e | e ∈ [s₂].map OrientedStep.edge} :=
              hC₂.symm ▸ (hC₁ ▸ List.mem_map_of_mem List.mem_cons_self)
            have hedge : s₁.edge = s₂.edge := by simpa using hmem
            cases s₁ with | mk e₁ f₁ h₁ => cases s₂ with | mk e₂ f₂ h₂ =>
            dsimp at hedge; subst hedge; cases f₁ <;> cases f₂ <;> simp [walkGain, stepGain]
  · have hno_loop : ∀ {X : List (OrientedStep G dir)} (hX : IsSimpleClosedWalk G dir C X),
        2 ≤ X.length → ∀ {k} (hk : k < X.length), ¬ G.IsLoopAt X[k].edge X[k].src := by
      intro X hX hlen2 k hk hl
      have hds : X[k].dst = X[k].src := (hstep_link X[k]).right_unique (isLink_self_iff.mp hl)
      rw [hdst_getElem hX hk] at hds
      have hidx := hsrc_inj hX.2.2.2.2.2 (Nat.mod_lt _ (by omega)) hk hds
      by_cases hk1 : k + 1 < X.length
      · rw [Nat.mod_eq_of_lt hk1] at hidx; omega
      · have hmod : (k + 1) % X.length = 0 := by
          have hkeq : k + 1 = X.length := by omega
          rw [hkeq, Nat.mod_self]
        rw [hmod] at hidx; omega
    have hrot : ∀ {A B : List (OrientedStep G dir)},
        IsSimpleClosedWalk G dir C (A ++ B) → A ≠ [] → B ≠ [] →
        IsSimpleClosedWalk G dir C (B ++ A) ∧
          (walkGain φ (A ++ B) = 1 ↔ walkGain φ (B ++ A) = 1) := by
      intro A B ⟨hneAB, hchAB, hclAB, hedAB, hCAB, hsrcAB⟩ hA hB
      refine ⟨⟨List.append_ne_nil_of_left_ne_nil hB A, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [List.isChain_append] at hchAB ⊢; refine ⟨hchAB.2.1, hchAB.1, fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast hB] at hx; rw [List.head?_eq_some_head hA] at hy
        cases hx; cases hy
        rw [List.head_append_of_ne_nil hA,
          List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil A hB)] at hclAB
        exact hclAB.symm
      · rw [List.head_append_of_ne_nil hB,
          List.getLast_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hB A)]
        exact ((List.isChain_append.mp hchAB).2.2 (A.getLast hA)
          (List.getLast?_eq_some_getLast hA) (B.head hB) (List.head?_eq_some_head hB)).symm
      · rw [List.map_append] at hedAB ⊢; exact List.nodup_append_comm.mp hedAB
      · rw [← hCAB]; ext e; simp [or_comm]
      · rw [List.map_append] at hsrcAB ⊢; exact List.nodup_append_comm.mp hsrcAB
      · rw [walkGain_append, walkGain_append, mul_eq_one_iff_eq_inv, mul_eq_one_iff_inv_eq, eq_comm]
    have hrev_scw : ∀ {W : List (OrientedStep G dir)},
        IsSimpleClosedWalk G dir C W →
        IsSimpleClosedWalk G dir C (W.reverse.map OrientedStep.rev) := by
      intro W hW
      have hlenW : 2 ≤ W.length := by
        rw [hlen_of_scw hW ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩]; omega
      refine ⟨by simp [hW.1], ?_, ?_, ?_, ?_, ?_⟩
      · have hchW := List.isChain_iff_getElem.mp hW.2.1
        rw [List.isChain_iff_getElem]; intro i hi
        simp only [List.length_map, List.length_reverse] at hi
        simp only [List.getElem_map, List.getElem_reverse,
          OrientedStep.dst_rev, OrientedStep.src_rev]
        have h := hchW (W.length - 1 - (i + 1)) (by omega)
        have h2 : W[W.length - 1 - (i + 1) + 1] = W[W.length - 1 - i] := by congr 1; omega
        rw [h2] at h; exact h.symm
      · simp only [List.head_map, List.head_reverse, List.getLast_map, List.getLast_reverse,
          OrientedStep.src_rev, OrientedStep.dst_rev, hW.2.2.1]
      · have : (W.reverse.map OrientedStep.rev).map OrientedStep.edge =
            (W.map OrientedStep.edge).reverse := by rw [List.map_map, List.map_reverse]; rfl
        rw [this, List.nodup_reverse]; exact hW.2.2.2.1
      · rw [← hW.2.2.2.2.1]; ext e; simp [OrientedStep.rev]
      · rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        simp only [List.length_map, List.length_reverse] at hi hj
        simp only [List.getElem_map, List.getElem_reverse, OrientedStep.src_rev] at heq
        rw [hdst_getElem hW (by omega), hdst_getElem hW (by omega)] at heq
        have hmod := hsrc_inj hW.2.2.2.2.2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
        have hstep : ∀ a (ha : a < W.length),
            (W.length - 1 - a + 1) % W.length = if a = 0 then 0 else W.length - a := by
          intro a ha; split_ifs with ha0
          · subst ha0; have : W.length - 1 - 0 + 1 = W.length := by omega
            rw [this, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hstep i hi, hstep j hj] at hmod
        split_ifs at hmod with hi0 hj0 hj0 <;> (ext; dsimp; omega)
    have huniq_same_head : ∀ {X Y : List (OrientedStep G dir)},
        IsSimpleClosedWalk G dir C X → IsSimpleClosedWalk G dir C Y →
        ∀ (hX : X ≠ []) (hY : Y ≠ []), X.head hX = Y.head hY → X = Y := by
      intro X Y hX hY hneX hneY hheadXY
      have hlenXY := hlen_of_scw hX hY
      have hlenX2 : 2 ≤ X.length := by
        rw [hlen_of_scw hX ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩]; omega
      refine List.ext_getElem hlenXY fun k hk _ ↦ ?_
      induction k with
      | zero => simpa [List.head_eq_getElem] using hheadXY
      | succ k ih =>
        have hk' : k < X.length := Nat.lt_of_succ_lt hk
        have hprev := ih hk'
        have hsrc_eq : X[k + 1].src = (Y[k + 1]'(hlenXY ▸ hk)).src := by
          rw [← List.isChain_iff_getElem.mp hX.2.1 k hk,
            ← List.isChain_iff_getElem.mp hY.2.1 k (hlenXY ▸ hk), hprev]
        have hedge_mem : (Y[k + 1]'(hlenXY ▸ hk)).edge ∈ C := by
          rw [← hY.2.2.2.2.1]; exact List.mem_map_of_mem (List.getElem_mem _)
        rw [← hX.2.2.2.2.1] at hedge_mem
        obtain ⟨t, htX, hte⟩ := List.mem_map.mp hedge_mem
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem htX
        have hinc : G.Inc X[m].edge X[k + 1].src := by
          rw [hte, hsrc_eq]; exact (hstep_link _).inc_left
        rcases hinc.eq_or_eq_of_isLink (hstep_link X[m]) with hms | hmd
        · obtain rfl := hsrc_inj hX.2.2.2.2.2 hm hk hms.symm
          exact hstep_eq_of_src hte hsrc_eq (hno_loop hX hlenX2 hk)
        · have hprev_src : X[k + 1].src =
              (X[(m + 1) % X.length]'(Nat.mod_lt _ (by omega))).src :=
            hmd.trans (hdst_getElem hX hm)
          have hmod := hsrc_inj hX.2.2.2.2.2 hk (Nat.mod_lt _ (by omega)) hprev_src
          have hm_eq_k : m = k := by
            by_cases hm1 : m + 1 < X.length
            · rw [Nat.mod_eq_of_lt hm1] at hmod; omega
            · have hmod0 : (m + 1) % X.length = 0 := by
                have hmeq : m + 1 = X.length := by omega
                rw [hmeq, Nat.mod_self]
              rw [hmod0] at hmod; omega
          subst hm_eq_k
          have := hedge_inj hY.2.2.2.1 (hlenXY ▸ hk') (hlenXY ▸ hk)
            ((congrArg OrientedStep.edge (hprev (hlenXY ▸ hk'))).symm.trans hte)
          omega
    have hu_mem : (W₁.head hne₁).src ∈ W₂.map OrientedStep.src := by
      have hsC : (W₁.head hne₁).edge ∈ C :=
        hC₁ ▸ List.mem_map.mpr ⟨W₁.head hne₁, List.head_mem hne₁, rfl⟩
      obtain ⟨t, htW₂, hte⟩ := List.mem_map.mp (hC₂.symm ▸ hsC)
      have hinc0 : G.Inc t.edge (W₁.head hne₁).src := by rw [hte]; exact (hstep_link _).inc_left
      rcases hinc0.eq_or_eq_of_isLink (hstep_link t) with h | h
      · exact List.mem_map.mpr ⟨t, htW₂, h.symm⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htW₂
        rw [h, hdst_getElem ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩ hk]
        exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    obtain ⟨W₂', hW₂'_scw, hW₂'_gain, hne₂', hhead₂'_src⟩ :
        ∃ W₂', IsSimpleClosedWalk G dir C W₂' ∧ (walkGain φ W₂ = 1 ↔ walkGain φ W₂' = 1) ∧
          ∃ h : W₂' ≠ [], (W₂'.head h).src = (W₁.head hne₁).src := by
      obtain ⟨s, hsW₂, hssrc⟩ := List.mem_map.mp hu_mem
      obtain ⟨A, B, hW₂eq⟩ := List.append_of_mem hsW₂
      by_cases hA : A = []
      · subst hA; rw [List.nil_append] at hW₂eq
        exact ⟨s :: B, hW₂eq ▸ ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩, by rw [hW₂eq],
          List.cons_ne_nil s B, hssrc⟩
      · obtain ⟨h1, h2⟩ :=
          hrot (hW₂eq ▸ ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩) hA (List.cons_ne_nil s B)
        exact ⟨(s :: B) ++ A, h1, hW₂eq ▸ h2,
          List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil s B) A,
          by simpa [List.head_append_of_ne_nil (List.cons_ne_nil s B)] using hssrc⟩
    have hedge_head : (W₂'.head hne₂').edge ∈ C :=
      hW₂'_scw.2.2.2.2.1 ▸ List.mem_map.mpr ⟨W₂'.head hne₂', List.head_mem hne₂', rfl⟩
    obtain ⟨t, htW₁, hte⟩ := List.mem_map.mp (hC₁.symm ▸ hedge_head)
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem htW₁
    have hinc_head : G.Inc W₁[m].edge (W₁.head hne₁).src := by
      rw [hte, ← hhead₂'_src]; exact (hstep_link _).inc_left
    rcases hinc_head.eq_or_eq_of_isLink (hstep_link W₁[m]) with hms | hmd
    · rw [List.head_eq_getElem] at hms
      obtain rfl := hsrc_inj hsrc₁ (by omega) hm hms
      rw [← List.head_eq_getElem hne₁] at hte
      have hnl : ¬ G.IsLoopAt (W₂'.head hne₂').edge (W₂'.head hne₂').src := by
        have hl := hno_loop hW₂'_scw
          (hlen_of_scw hW₂'_scw ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ ▸ hlen2)
          (List.length_pos_iff.mpr hne₂')
        rwa [← List.head_eq_getElem hne₂'] at hl
      have hEq := huniq_same_head hW₂'_scw ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ hne₂' hne₁
        (hstep_eq_of_src hte.symm hhead₂'_src hnl)
      rw [hW₂'_gain, hEq]
    · rw [List.head_eq_getElem, hdst_getElem ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ hm] at hmd
      have hmod := hsrc_inj hsrc₁ (by omega) (Nat.mod_lt _ (by omega)) hmd
      have hmlast : m = W₁.length - 1 := by
        by_cases hm1 : m + 1 < W₁.length
        · rw [Nat.mod_eq_of_lt hm1] at hmod; omega
        · omega
      have hlast_eq : W₁.getLast hne₁ = W₁[m] := by simp only [List.getLast_eq_getElem, hmlast]
      let W₁R := W₁.reverse.map OrientedStep.rev
      have hW₁R := hrev_scw ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩
      have hne₁R : W₁R ≠ [] := by simp [W₁R, hne₁]
      have hstep_eq : W₂'.head hne₂' = W₁R.head hne₁R := by
        simp only [W₁R, List.head_map, List.head_reverse]; refine hstep_eq_of_src ?_ ?_ ?_
        · simp [OrientedStep.rev, hlast_eq, hte]
        · simp [OrientedStep.src_rev, ← hcl₁, hhead₂'_src]
        · have hl := hno_loop hW₂'_scw
            (hlen_of_scw hW₂'_scw ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ ▸ hlen2)
            (List.length_pos_iff.mpr hne₂')
          rwa [← List.head_eq_getElem hne₂'] at hl
      have hEq := huniq_same_head hW₂'_scw hW₁R hne₂' hne₁R hstep_eq
      rw [hW₂'_gain, hEq, walkGain_reverse_rev, inv_eq_one]

/-- For any group-labeled multigraph `(G, dir, φ)`, the balanced cycles `balancedCycles G dir φ`
satisfy the theta property. -/
theorem balancedCycles_hasThetaProperty {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) (φ : E → Γ) :
    HasThetaProperty G (balancedCycles G dir φ) := by
  refine ⟨fun _ hC ↦ hC.1, fun T hT C₁ C₂ C₃ hC₁ hC₂ hC₃ hC₁T hC₂T hC₃T
    hC₁₂ hC₂₃ hC₁₃ hC₁B hC₂B ↦ ?_⟩
  have hTfin := hT.finite; have hTrk := hT.ncard_eq_rk_add_two hTfin
  obtain ⟨hTE, x, y, hx, _, hxy, P₁, P₂, P₃, hP₁, hP₂, hP₃,
    hint₁₂, hint₂₃, hint₁₃, hed₁₂, hed₂₃, hed₁₃, hTeq⟩ := hT
  let D₁₂ := walkEdgeSet P₁ ∪ walkEdgeSet P₂
  let D₂₃ := walkEdgeSet P₂ ∪ walkEdgeSet P₃
  let D₁₃ := walkEdgeSet P₁ ∪ walkEdgeSet P₃
  have hD₁₂ := path_pair_isCircuit hx hxy hP₁ hP₂ hint₁₂ hed₁₂
  have hD₂₃ := path_pair_isCircuit hx hxy hP₂ hP₃ hint₂₃ hed₂₃
  have hD₁₃ := path_pair_isCircuit hx hxy hP₁ hP₃ hint₁₃ hed₁₃
  have hmem_three : ∀ C, G.cycleMatroid.IsCircuit C → C ⊆ T → C = D₁₂ ∨ C = D₂₃ ∨ C = D₁₃ := by
    intro C hC hCT
    have hunique : ∀ {e : E} {D : Set E}, e ∈ T → e ∉ C → G.cycleMatroid.IsCircuit D →
        D ⊆ T \ {e} → (∃ D', G.cycleMatroid.IsCircuit D' ∧ e ∈ D' ∧ D' ⊆ T) → C = D := by
      intro e D heT heC hD hDT ⟨D', hD', heD', hD'T⟩
      have hcl_eq : G.cycleMatroid.closure (T \ {e}) = G.cycleMatroid.closure T := by
        have hins := insert_sdiff_self_of_mem heT; conv_rhs => rw [← hins]
        rw [closure_insert_eq_of_mem_closure (G.cycleMatroid.closure_subset_closure
          (sdiff_subset_sdiff_left hD'T) (hD'.mem_closure_sdiff_singleton_of_mem heD'))]
      have hrk : G.cycleMatroid.rk (T \ {e}) = G.cycleMatroid.rk T := by
        rw [← rk_closure_eq, hcl_eq, rk_closure_eq]
      have hcard := ncard_sdiff_singleton_add_one heT hTfin
      have hnull : G.cycleMatroid.nullity (T \ {e}) ≤ 1 := by
        rw [nullity_def, cycleMatroid_ground,
          inter_eq_self_of_subset_left (sdiff_subset.trans hTE), hrk]
        omega
      exact (nullity_le_one_iff_forall_isCircuit_eq
        (G.cycleMatroid_ground ▸ sdiff_subset.trans hTE) hTfin.sdiff).mp hnull C D hC hD
        (subset_sdiff.mpr ⟨hCT, disjoint_singleton_right.mpr heC⟩) hDT
    by_cases hsub₁ : walkEdgeSet P₁ ⊆ C
    · by_cases hsub₂ : walkEdgeSet P₂ ⊆ C
      · exact Or.inl (hC.eq_of_dep_subset hD₁₂.dep (union_subset hsub₁ hsub₂)).symm
      · obtain ⟨e₂, he₂P₂, he₂C⟩ := not_subset.mp hsub₂
        exact Or.inr (Or.inr (hunique (hTeq ▸ Or.inl (Or.inr he₂P₂)) he₂C hD₁₃
          (subset_sdiff.mpr ⟨hTeq ▸ union_subset (subset_union_left.trans subset_union_left)
            subset_union_right, disjoint_singleton_right.mpr fun h ↦ h.elim
            (disjoint_right.mp hed₁₂ he₂P₂) (disjoint_left.mp hed₂₃ he₂P₂)⟩)
          ⟨D₁₂, hD₁₂, Or.inr he₂P₂, hTeq ▸ union_subset (subset_union_left.trans subset_union_left)
            (subset_union_right.trans subset_union_left)⟩))
    · obtain ⟨e₁, he₁P₁, he₁C⟩ := not_subset.mp hsub₁
      exact Or.inr (Or.inl (hunique (hTeq ▸ Or.inl (Or.inl he₁P₁)) he₁C hD₂₃
        (subset_sdiff.mpr ⟨hTeq ▸ union_subset (subset_union_right.trans subset_union_left)
          subset_union_right, disjoint_singleton_right.mpr fun h ↦ h.elim
          (disjoint_left.mp hed₁₂ he₁P₁) (disjoint_left.mp hed₁₃ he₁P₁)⟩)
        ⟨D₁₂, hD₁₂, Or.inl he₁P₁, hTeq ▸ union_subset (subset_union_left.trans subset_union_left)
          (subset_union_right.trans subset_union_left)⟩))
  have hbal_pair : ∀ {P Q : G.Walk x y} (hP : P.IsPath) (hQ : Q.IsPath)
      (hint : P.InternallyDisjoint Q) (hed : Disjoint (walkEdgeSet P) (walkEdgeSet Q)),
      (walkEdgeSet P ∪ walkEdgeSet Q) ∈ balancedCycles G dir φ ↔
        walkGain φ (toOrientedWalk (dir := dir) P) =
          walkGain φ (toOrientedWalk (dir := dir) Q) := by
    intro P Q hP hQ hint hed
    have hD := path_pair_isCircuit hx hxy hP hQ hint hed
    have hscw := toOrientedWalk_isSimpleClosedWalk hdir (path_pair_isCycle hxy hP hQ hint hed)
    rw [walkEdgeSet_append, walkEdgeSet_reverse] at hscw
    have hgain : walkGain φ (toOrientedWalk (dir := dir) (P.append Q.reverse)) =
        walkGain φ (toOrientedWalk (dir := dir) P) *
          (walkGain φ (toOrientedWalk (dir := dir) Q))⁻¹ := by
      rw [toOrientedWalk_append, walkGain_append, toOrientedWalk_reverse_of_isPath hdir hQ,
        walkGain_reverse_rev]
    rw [isBalancedCycle_iff, and_iff_right hD, cycleGains_def, mem_ofPred_eq]
    refine ⟨fun ⟨W, hW, hWg⟩ ↦ ?_, fun hEq ↦ ⟨_, hscw, by rw [hgain, hEq, mul_inv_cancel]⟩⟩
    have h1 := (isSimpleClosedWalk_walkGain_eq_one_iff hdir φ hW hscw).mp hWg
    rwa [hgain, mul_inv_eq_one] at h1
  have h12 := hbal_pair hP₁ hP₂ hint₁₂ hed₁₂
  have h23 := hbal_pair hP₂ hP₃ hint₂₃ hed₂₃
  have h13 := hbal_pair hP₁ hP₃ hint₁₃ hed₁₃
  rcases hmem_three C₁ hC₁ hC₁T with rfl | rfl | rfl <;>
    rcases hmem_three C₂ hC₂ hC₂T with rfl | rfl | rfl <;>
    rcases hmem_three C₃ hC₃ hC₃T with rfl | rfl | rfl <;>
    { dsimp only [D₁₂, D₂₃, D₁₃] at hC₁B hC₂B ⊢; simp_all }

/-- The biased graph `(G, balancedCycles G dir φ)` associated to a group-labeled multigraph. -/
@[expose]
def groupBiasedGraph (G : Graph V E) (dir : E → V × V)
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) (φ : E → Γ) : BiasedGraph G where
  balanced := balancedCycles G dir φ
  theta := balancedCycles_hasThetaProperty hdir φ

/-- The lift matroid of a group-labeled multigraph `(G, dir, φ)`. -/
@[expose]
noncomputable def groupLiftMatroid (G : Graph V E) (dir : E → V × V)
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) (φ : E → Γ) : Matroid E :=
  (groupBiasedGraph G dir hdir φ).liftMatroid

end GroupLabeled

section CompleteLabeledGraph

/-- Edges of the complete `Γ`-labeled graph $K_n^\Gamma$: pairs `(e, α)` where `e` is a non-loop
unordered pair of vertices in `Fin n` and `α : Γ`. -/
abbrev LabeledEdge (n : ℕ) (Γ : Type*) := {p : Sym2 (Fin n) // ¬ p.IsDiag} × Γ

/-- The complete `Γ`-labeled multigraph $K_n^\Gamma$ on vertex set `Fin n` and edge set
`LabeledEdge n Γ`. -/
@[expose]
def completeLabeledGraph (n : ℕ) (Γ : Type*) : Graph (Fin n) (LabeledEdge n Γ) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := e.1.1 = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hEq := h₁.symm.trans h₂; rw [Sym2.eq_iff] at hEq
    exact hEq.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1.1.out.1, e.1.1.out.2, (Sym2.mk_fst_out_snd_out e.1.1).symm⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp] theorem completeLabeledGraph_vertexSet (n : ℕ) (Γ : Type*) :
    V(completeLabeledGraph n Γ) = Set.univ := rfl

@[simp] theorem completeLabeledGraph_edgeSet (n : ℕ) (Γ : Type*) :
    E(completeLabeledGraph n Γ) = Set.univ := rfl

@[simp]
theorem completeLabeledGraph_isLink (n : ℕ) (Γ : Type*) (e : LabeledEdge n Γ) (u v : Fin n) :
    (completeLabeledGraph n Γ).IsLink e u v ↔ e.1.1 = s(u, v) := Iff.rfl

/-- Canonical edge orientation on $K_n^\Gamma$, orienting `({i, j}, α)` from `min i j` to
`max i j`. -/
@[expose]
def canonicalDir (n : ℕ) (Γ : Type*) (e : LabeledEdge n Γ) : Fin n × Fin n :=
  (e.1.1.lift ⟨min, min_comm⟩, e.1.1.lift ⟨max, max_comm⟩)

@[simp] theorem canonicalDir_mk (n : ℕ) (Γ : Type*) {i j : Fin n}
    (hij : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag) (α : Γ) :
    canonicalDir n Γ (⟨s(i, j), hij⟩, α) = (min i j, max i j) := rfl

theorem canonicalDir_isLink (n : ℕ) (Γ : Type*) (e : LabeledEdge n Γ) :
    (completeLabeledGraph n Γ).IsLink e (canonicalDir n Γ e).1 (canonicalDir n Γ e).2 := by
  rcases e with ⟨⟨p, _⟩, α⟩; induction p using Sym2.ind with
  | _ i j =>
    simp only [completeLabeledGraph_isLink, canonicalDir_mk]
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji, Sym2.eq_swap]

/-- Canonical `Γ`-labeling on $K_n^\Gamma$ sending `(e, α)` to `α`. -/
@[expose]
def canonicalGain (n : ℕ) (Γ : Type*) : LabeledEdge n Γ → Γ := Prod.snd

@[simp] theorem canonicalGain_apply (n : ℕ) (Γ : Type*) (e : LabeledEdge n Γ) :
    canonicalGain n Γ e = e.2 := rfl

/-- The set $\mathcal{B}_n^\Gamma$ of balanced cycles of $K_n^\Gamma$. -/
@[expose]
def completeBalancedCycles (n : ℕ) (Γ : Type*) [Group Γ] : Set (Set (LabeledEdge n Γ)) :=
  balancedCycles (completeLabeledGraph n Γ) (canonicalDir n Γ) (canonicalGain n Γ)

/-- The biased graph $(K_n^\Gamma, \mathcal{B}_n^\Gamma)$. -/
@[expose]
def completeBiasedGraph (n : ℕ) (Γ : Type*) [Group Γ] : BiasedGraph (completeLabeledGraph n Γ) :=
  groupBiasedGraph (completeLabeledGraph n Γ) (canonicalDir n Γ)
    (fun e _ ↦ canonicalDir_isLink n Γ e) (canonicalGain n Γ)

/-- The lift matroid $\mathrm{LG}(n, \Gamma)$ of $(K_n^\Gamma, \mathcal{B}_n^\Gamma)$. -/
@[expose]
noncomputable def liftGraphMatroid (n : ℕ) (Γ : Type*) [Group Γ] : Matroid (LabeledEdge n Γ) :=
  (completeBiasedGraph n Γ).liftMatroid

/-- The ground set of $\mathrm{LG}(n, \Gamma)$ is `Set.univ`. -/
@[simp, grind =] theorem liftGraphMatroid_ground (n : ℕ) (Γ : Type*) [Group Γ] :
    (liftGraphMatroid n Γ).E = Set.univ := rfl

/-- Independence characterization of $\mathrm{LG}(n, \Gamma)$. -/
@[simp, grind =] theorem liftGraphMatroid_indep_iff (n : ℕ) (Γ : Type*) [Group Γ]
    {I : Set (LabeledEdge n Γ)} :
    (liftGraphMatroid n Γ).Indep I ↔ (completeBiasedGraph n Γ).IsLiftIndep I := Iff.rfl

/-- The labeled edge `α_{ij} = ({i, j}, α)` in $K_n^\Gamma$ for distinct vertices `i ≠ j`. -/
@[expose]
def labeledEdge {n : ℕ} {Γ : Type*} (i j : Fin n) (hij : i ≠ j) (α : Γ) : LabeledEdge n Γ :=
  (⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩, α)

theorem labeledEdge_isLink {n : ℕ} {Γ : Type*} (i j : Fin n) (hij : i ≠ j) (α : Γ) :
    (completeLabeledGraph n Γ).IsLink (labeledEdge i j hij α) i j := rfl

theorem canonicalDir_labeledEdge_of_lt {n : ℕ} {Γ : Type*} {i j : Fin n} (hij : i < j) (α : Γ) :
    canonicalDir n Γ (labeledEdge i j (ne_of_lt hij) α) = (i, j) := by
  simp [labeledEdge, canonicalDir_mk, min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)]

theorem canonicalGain_labeledEdge {n : ℕ} {Γ : Type*} (i j : Fin n) (hij : i ≠ j) (α : Γ) :
    canonicalGain n Γ (labeledEdge i j hij α) = α := rfl

/-- The set $E_\alpha$ of edges of $K_n^\Gamma$ carrying group label `α`. -/
@[expose]
def labeledEdgeSet (n : ℕ) {Γ : Type*} (α : Γ) : Set (LabeledEdge n Γ) :=
  {e | ∃ (i j : Fin n) (hij : i ≠ j), e = labeledEdge i j hij α}

/-- Membership characterization of $E_\alpha$. -/
@[simp, grind =]
theorem mem_labeledEdgeSet_iff {n : ℕ} {Γ : Type*} {α : Γ} {e : LabeledEdge n Γ} :
    e ∈ labeledEdgeSet n α ↔ e.2 = α := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩; rfl
  · intro hα; rcases e with ⟨⟨p, hp⟩, β⟩; dsimp at hα; subst hα
    induction p using Sym2.ind with | _ i j => exact ⟨i, j, Sym2.mk_isDiag_iff.not.mp hp, rfl⟩

/-- The set $E_A$ of edges of $K_n^\Gamma$ carrying group labels in `A : Set Γ`. -/
@[expose]
def labeledEdgeSetOfSet (n : ℕ) {Γ : Type*} (A : Set Γ) : Set (LabeledEdge n Γ) :=
  {e | ∃ (i j : Fin n) (hij : i ≠ j) (α : Γ), α ∈ A ∧ e = labeledEdge i j hij α}

/-- Membership characterization of $E_A$. -/
@[simp, grind =]
theorem mem_labeledEdgeSetOfSet_iff {n : ℕ} {Γ : Type*} {A : Set Γ} {e : LabeledEdge n Γ} :
    e ∈ labeledEdgeSetOfSet n A ↔ e.2 ∈ A := by
  constructor
  · rintro ⟨i, j, hij, α, hα, rfl⟩; exact hα
  · intro heA; obtain ⟨i, j, hij, hEq⟩ := (mem_labeledEdgeSet_iff (α := e.2)).mpr rfl
    exact ⟨i, j, hij, e.2, heA, hEq⟩

/-- For vertices `i < j < k` in `Fin n` and group elements `α, β : Γ`, the triangle
`{α_{ij}, β_{jk}, (α * β)_{ik}}` belongs to $\mathcal{B}_n^\Gamma$. -/
theorem balancedTriangle_mem_completeBalancedCycles {n : ℕ} {Γ : Type*} [Group Γ]
    {i j k : Fin n} (hij : i < j) (hjk : j < k) (α β : Γ) :
    ({labeledEdge i j (ne_of_lt hij) α, labeledEdge j k (ne_of_lt hjk) β,
      labeledEdge i k (ne_of_lt (hij.trans hjk)) (α * β)} : Set (LabeledEdge n Γ)) ∈
      completeBalancedCycles n Γ := by
  let hik := hij.trans hjk
  let e₁₂ := labeledEdge i j (ne_of_lt hij) α
  let e₂₃ := labeledEdge j k (ne_of_lt hjk) β
  let e₁₃ := labeledEdge i k (ne_of_lt hik) (α * β)
  have hne₁₂_₂₃ : e₁₂ ≠ e₂₃ := fun hEq ↦ by
    have hs : (s(i, j) : Sym2 (Fin n)) = s(j, k) := congrArg (fun e ↦ e.1.1) hEq
    rw [Sym2.eq_iff] at hs; omega
  have hne₂₃_₁₃ : e₂₃ ≠ e₁₃ := fun hEq ↦ by
    have hs : (s(j, k) : Sym2 (Fin n)) = s(i, k) := congrArg (fun e ↦ e.1.1) hEq
    rw [Sym2.eq_iff] at hs; omega
  have hne₁₂_₁₃ : e₁₂ ≠ e₁₃ := fun hEq ↦ by
    have hs : (s(i, j) : Sym2 (Fin n)) = s(i, k) := congrArg (fun e ↦ e.1.1) hEq
    rw [Sym2.eq_iff] at hs; omega
  let p : (completeLabeledGraph n Γ).Walk i i :=
    Walk.cons e₁₂ (labeledEdge_isLink i j (ne_of_lt hij) α)
      (Walk.cons e₂₃ (labeledEdge_isLink j k (ne_of_lt hjk) β)
        (labeledEdge_isLink i k (ne_of_lt hik) (α * β)).symm.toWalk)
  have hp_cyc : p.IsCycle := by
    simp only [p, IsLink.toWalk_eq_cons, Walk.isCycle_def, Walk.edges_cons, Walk.edges_nil,
      Walk.support_cons, Walk.support_nil, List.tail_cons, ne_eq, reduceCtorEq, not_false_eq_true,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      true_and]
    refine ⟨⟨not_or.mpr ⟨hne₁₂_₂₃, hne₁₂_₁₃⟩, hne₂₃_₁₃⟩, not_or.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
  have hpC : walkEdgeSet p = {e₁₂, e₂₃, e₁₃} := by
    ext e; simp only [p, mem_walkEdgeSet_iff, IsLink.toWalk_eq_cons, Walk.edges_cons,
      Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
      mem_singleton_iff]; tauto
  let s₁₂ : OrientedStep (completeLabeledGraph n Γ) (canonicalDir n Γ) := ⟨e₁₂, true, mem_univ _⟩
  let s₂₃ : OrientedStep (completeLabeledGraph n Γ) (canonicalDir n Γ) := ⟨e₂₃, true, mem_univ _⟩
  let s₃₁ : OrientedStep (completeLabeledGraph n Γ) (canonicalDir n Γ) := ⟨e₁₃, false, mem_univ _⟩
  have hs₁₂_src : s₁₂.src = i := by
    simp [s₁₂, OrientedStep.src, e₁₂, canonicalDir_labeledEdge_of_lt hij]
  have hs₁₂_dst : s₁₂.dst = j := by
    simp [s₁₂, OrientedStep.dst, e₁₂, canonicalDir_labeledEdge_of_lt hij]
  have hs₂₃_src : s₂₃.src = j := by
    simp [s₂₃, OrientedStep.src, e₂₃, canonicalDir_labeledEdge_of_lt hjk]
  have hs₂₃_dst : s₂₃.dst = k := by
    simp [s₂₃, OrientedStep.dst, e₂₃, canonicalDir_labeledEdge_of_lt hjk]
  have hs₃₁_src : s₃₁.src = k := by
    simp [s₃₁, OrientedStep.src, e₁₃, canonicalDir_labeledEdge_of_lt hik]
  have hs₃₁_dst : s₃₁.dst = i := by
    simp [s₃₁, OrientedStep.dst, e₁₃, canonicalDir_labeledEdge_of_lt hik]
  refine ⟨cycleMatroid_isCircuit_iff.mpr ⟨i, mem_univ i, p, hp_cyc, hpC⟩, [s₁₂, s₂₃, s₃₁],
    ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hs₁₂_dst, hs₂₃_src, hs₂₃_dst, hs₃₁_src]
  · simp [hs₁₂_src, hs₃₁_dst]
  · simp [s₁₂, s₂₃, s₃₁, hne₁₂_₂₃, hne₁₂_₁₃, hne₂₃_₁₃]
  · ext e; simp only [List.map_cons, List.map_nil, mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff, s₁₂, s₂₃, s₃₁]; tauto
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, and_true]
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    rw [hs₁₂_src, hs₂₃_src, hs₃₁_src]
    simp only [Fin.ext_iff, not_false_eq_true, and_true]
    refine ⟨not_or.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
  · simp [walkGain, stepGain, s₁₂, s₂₃, s₃₁, e₁₂, e₂₃, e₁₃, labeledEdge]

end CompleteLabeledGraph

end Papers.arxiv_2104_08257
