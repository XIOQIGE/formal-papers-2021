module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yan Cao, Guantao Chen, and Songling Shan,
"An improvement to the vertex-splitting conjecture", arXiv:2103.05171 (v1),
https://arxiv.org/abs/2103.05171. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.EdgeColoring.Kierstead
public import Papers.arxiv_2103_05171.Defs

/-!
# Short-Kite Symmetry and Kempe-Shift Reductions

Intermediate Kempe-chain, degree-forcing, four-cycle symmetry, and uncolored-edge shift reductions
for the short-kite Kierstead-path adjacency theorem in Yan Cao, Guantao Chen, and Songling Shan,
*An improvement to the vertex-splitting conjecture* (`arXiv:2103.05171v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2103_05171.exists_shortKite_not_reachable_kempeGraph_deleteEdges`: `4`-cycle
  symmetry reduction ensuring that `u` is not reachable from `b'` in the `(o, γ)`-Kempe graph with
  edge `s(u, x)` removed.
- `Papers.arxiv_2103_05171.shortKite_areKempeLinked_shiftUncoloredEdge_bu`: Kempe-linkage and
  edge-avoidance lemma for the `(δ, η)`-chain between `y` and `u` obtained by shifting the
  uncolored edge from `s(a, b)` to `s(b, u)`.
- `Papers.arxiv_2103_05171.exists_shortKite_uy_eq_o`,
  `Papers.arxiv_2103_05171.shortKite_colors_props`: missing-color normalization and distinctness
  of colors around a short-kite with Kierstead paths `[a, b, u, x]` and `[b, a, c, u, y]`.

## Source correspondence

Corresponds to `SplitVertex_030821.tex` (`arXiv:2103.05171v1`):
- Section 4, preliminary degree-forcing and missing-color reductions (`LEM3`, lines 682--719):
  `exists_shortKite_uy_eq_o`, `shortKite_colors_props`.
- Section 4, Claim 2 (``, lines 720--798):
  `exists_shortKite_not_reachable_kempeGraph_deleteEdges`.
- Section 4, Claim 3 (``, lines 799--827):
  `shortKite_areKempeLinked_shiftUncoloredEdge_bu`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2103_05171
open SimpleGraph SimpleGraph.EdgeLabeling

/-! ### Graph walk, relabeling, and Kempe-swap missing-color helpers -/

section Helpers
variable {V K : Type*}

private lemma not_mem_support_of_isPath_of_adj_unique {H : SimpleGraph V} {u c a : V}
    (hau : a ≠ u) (hac : a ≠ c) (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂) :
    ∀ {v : V} (p : H.Walk v c), p.IsPath → (v = u ∨ ∃ r ∉ p.support, H.Adj v r) → a ∉ p.support
  | _, .nil, _, _ => by simp [hac]
  | v, @Walk.cons _ _ _ w _ hvw q, hp, hprev => by
    have hnodup := List.nodup_cons.mp hp.support_nodup
    have hva : v ≠ a := by
      rintro rfl; rcases hprev with rfl | ⟨r, hr_not, hvr⟩
      · exact hau rfl
      · exact hr_not (by
          rw [Walk.support_cons, ha r w hvr hvw]; exact List.mem_cons_of_mem v q.start_mem_support)
    rw [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hva.symm, not_mem_support_of_isPath_of_adj_unique hau hac ha q hp.of_cons
      (Or.inr ⟨v, hnodup.1, hvw.symm⟩)⟩
private lemma eq_of_isPath_of_deg_le_two {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : V} (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : V} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | _, _, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, @Walk.cons _ _ _ v _ h₂ q', _, _, hr, _, hrq => False.elim <| hrq <| by
    have hvr := ha v r h₂ hr; subst hvr
    rw [Walk.support_cons]; exact List.mem_cons_of_mem u q'.start_mem_support
  | u, r, @Walk.cons _ _ _ v _ h₁ p', .nil, _, _, hr, hrp, _ => False.elim <| hrp <| by
    have hvr := hb v r h₁ hr; subst hvr
    rw [Walk.support_cons]; exact List.mem_cons_of_mem u p'.start_mem_support
  | u, r, @Walk.cons _ _ _ v₁ _ h₁ p', @Walk.cons _ _ _ v₂ _ h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := fun h ↦ hrp (by
      rw [Walk.support_cons, h]; exact List.mem_cons_of_mem u p'.start_mem_support)
    have hv₂r : r ≠ v₂ := fun h ↦ hrq (by
      rw [Walk.support_cons, h]; exact List.mem_cons_of_mem u q'.start_mem_support)
    have hv : v₁ = v₂ := (hdeg2 u r v₁ v₂ hr h₁ h₂).elim (fun h ↦ False.elim (hv₁r h))
      (fun h ↦ h.elim (fun h ↦ False.elim (hv₂r h)) id)
    subst hv
    exact eq_of_isPath_of_deg_le_two hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1
private lemma not_reachable_both_of_adj_unique {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {u a b : V} (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    (hu : ∀ w₁ w₂, H.Adj u w₁ → H.Adj u w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) : ¬ H.Reachable u a ∨ ¬ H.Reachable u b := by
  by_contra h; push Not at h
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h.1.exists_isPath, h.2.exists_isPath
  cases p with
  | nil => exact hua rfl
  | cons h₁ p' => cases q with
    | nil => exact hub rfl
    | cons h₂ q' =>
      have hv := hu _ _ h₁ h₂; subst hv
      exact hab (eq_of_isPath_of_deg_le_two hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1)
private lemma reachable_of_walk_adj_imp {H₁ H₂ : SimpleGraph V} {u v : V} (p : H₁.Walk u v)
    (himp : ∀ {x y : V}, x ∈ p.support → y ∈ p.support → H₁.Adj x y → H₂.Adj x y) :
    H₂.Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q ih =>
    exact (himp (by simp) (by simp [q.start_mem_support]) hxy).reachable.trans
      (ih fun hx hy ha ↦ himp (List.mem_cons_of_mem x hx) (List.mem_cons_of_mem x hy) ha)
private def relabelDeleteEdges {G : SimpleGraph V} {e₁ e₂ : Sym2 V} (he : e₁ = e₂)
    (ψ : (G.deleteEdges {e₁}).EdgeLabeling K) : (G.deleteEdges {e₂}).EdgeLabeling K :=
  EdgeLabeling.mk (fun u v huv ↦ ψ.get u v (he ▸ huv)) (fun _ _ _ ↦ EdgeLabeling.get_comm _ _ _)
private lemma relabelDeleteEdges_get {G : SimpleGraph V} {e₁ e₂ : Sym2 V} (he : e₁ = e₂)
    (ψ : (G.deleteEdges {e₁}).EdgeLabeling K) {u v : V} (huv : (G.deleteEdges {e₂}).Adj u v) :
    (relabelDeleteEdges he ψ).get u v huv = ψ.get u v (he ▸ huv) := rfl
private lemma relabelDeleteEdges_missingColorSet {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (he : e₁ = e₂) (ψ : (G.deleteEdges {e₁}).EdgeLabeling K) (w : V) :
    (relabelDeleteEdges he ψ).missingColorSet w = ψ.missingColorSet w := by subst he; rfl
private lemma relabelDeleteEdges_isProper {G : SimpleGraph V} {e₁ e₂ : Sym2 V} (he : e₁ = e₂)
    {ψ : (G.deleteEdges {e₁}).EdgeLabeling K} (hψ : (G.deleteEdges {e₁}).IsProperEdgeColoring ψ) :
    (G.deleteEdges {e₂}).IsProperEdgeColoring (relabelDeleteEdges he ψ) := by
  subst he; exact isProperEdgeColoring_iff_forall_adj.mpr fun u w₁ w₂ h₁ h₂ hcol ↦
    isProperEdgeColoring_iff_forall_adj.mp hψ u w₁ w₂ h₁ h₂ hcol

/-- A `(α, β)`-Kempe swap preserves `missingColorSet w` when `w` misses neither `α` nor `β`. -/
lemma missingColorSet_kempeSwap_eq_of_notMem {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    {α β : K} {x w : V} (hα : α ∉ ψ.missingColorSet w) (hβ : β ∉ ψ.missingColorSet w) :
    (ψ.kempeSwap α β x).missingColorSet w = ψ.missingColorSet w := by
  classical
  by_cases hlink : ψ.AreKempeLinked α β x w
  · ext c; rw [ψ.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink]
    by_cases hcα : c = α
    · subst hcα; rw [Equiv.swap_apply_left]; exact iff_of_false hβ hα
    · by_cases hcβ : c = β
      · subst hcβ; rw [Equiv.swap_apply_right]; exact iff_of_false hα hβ
      · rw [Equiv.swap_apply_of_ne_of_ne hcα hcβ]
  · exact ψ.missingColorSet_kempeSwap_of_not_areKempeLinked hlink
/-- A Kempe swap preserves an empty `missingColorSet`. -/
lemma missingColorSet_kempeSwap_empty {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    (α β : K) (x : V) {w : V} (hm : ψ.missingColorSet w = ∅) :
    (ψ.kempeSwap α β x).missingColorSet w = ∅ :=
  (missingColorSet_kempeSwap_eq_of_notMem (hm ▸ Set.notMem_empty _)
    (hm ▸ Set.notMem_empty _)).trans hm
/-- A `(α, β)`-Kempe swap fixes a singleton `missingColorSet` `{c}` disjoint from `{α, β}`. -/
lemma missingColorSet_kempeSwap_singleton_ne {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    {α β c : K} {x w : V} (hα : α ≠ c) (hβ : β ≠ c) (hm : ψ.missingColorSet w = {c}) :
    (ψ.kempeSwap α β x).missingColorSet w = {c} :=
  (missingColorSet_kempeSwap_eq_of_notMem (hm ▸ Set.mem_singleton_iff.not.mpr hα)
    (hm ▸ Set.mem_singleton_iff.not.mpr hβ)).trans hm
/-- A `(α, β)`-Kempe swap at a linked vertex maps singleton `missingColorSet` `{α}` to `{β}`. -/
lemma missingColorSet_kempeSwap_singleton_left {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    {α β : K} {x v : V} (hlink : ψ.AreKempeLinked α β x v) (hm : ψ.missingColorSet v = {α}) :
    (ψ.kempeSwap α β x).missingColorSet v = {β} := by
  classical
  rw [ψ.missingColorSet_kempeSwap_of_areKempeLinked hlink, hm, Set.image_singleton,
    Equiv.swap_apply_left]
/-- A `(α, β)`-Kempe swap at a linked vertex maps singleton `missingColorSet` `{β}` to `{α}`. -/
lemma missingColorSet_kempeSwap_singleton_right {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    {α β : K} {x v : V} (hlink : ψ.AreKempeLinked α β x v) (hm : ψ.missingColorSet v = {β}) :
    (ψ.kempeSwap α β x).missingColorSet v = {α} := by
  classical
  rw [ψ.missingColorSet_kempeSwap_of_areKempeLinked hlink, hm, Set.image_singleton,
    Equiv.swap_apply_right]
/-- A `(α, β)`-Kempe swap fixes `kempeGraph o γ` when `{o, γ}` is disjoint from `{α, β}`. -/
lemma kempeGraph_kempeSwap_of_ne {H : SimpleGraph V} (ψ : H.EdgeLabeling K)
    {α β o γ : K} (x : V) (hoα : o ≠ α) (hoβ : o ≠ β) (hγα : γ ≠ α) (hγβ : γ ≠ β) :
    (ψ.kempeSwap α β x).kempeGraph o γ = ψ.kempeGraph o γ := by
  classical
  ext p q; simp only [kempeGraph_adj]; refine exists_congr fun hpq ↦ ?_
  by_cases hlink : ψ.AreKempeLinked α β x p
  · rw [ψ.kempeSwap_get_of_areKempeLinked hlink hpq]
    refine ⟨fun h ↦ h.elim (fun hc ↦ Or.inl ?_) (fun hc ↦ Or.inr ?_),
      fun h ↦ h.elim (fun hc ↦ Or.inl ?_) (fun hc ↦ Or.inr ?_)⟩
    · simpa [Equiv.swap_apply_of_ne_of_ne hoα hoβ] using congrArg (Equiv.swap α β) hc
    · simpa [Equiv.swap_apply_of_ne_of_ne hγα hγβ] using congrArg (Equiv.swap α β) hc
    · rw [hc, Equiv.swap_apply_of_ne_of_ne hoα hoβ]
    · rw [hc, Equiv.swap_apply_of_ne_of_ne hγα hγβ]
  · rw [ψ.kempeSwap_get_of_not_areKempeLinked hlink hpq]
/-- A `(α, β)`-Kempe swap preserves edge colors belonging to a set `S` containing `α` and `β`. -/
lemma mem_set_kempeSwap_of_mem_both {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    {α β : K} {S : Set K} {x p q : V} (hpq : H.Adj p q)
    (hα : α ∈ S) (hβ : β ∈ S) (hc : ψ.get p q hpq ∈ S) :
    (ψ.kempeSwap α β x).get p q hpq ∈ S := by
  classical
  by_cases hlink : ψ.AreKempeLinked α β x p
  · rw [ψ.kempeSwap_get_of_areKempeLinked hlink hpq]
    by_cases h1 : ψ.get p q hpq = α
    · rw [h1, Equiv.swap_apply_left]; exact hβ
    · by_cases h2 : ψ.get p q hpq = β
      · rw [h2, Equiv.swap_apply_right]; exact hα
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc
  · rw [ψ.kempeSwap_get_of_not_areKempeLinked hlink hpq]; exact hc
private lemma subset_kempeSwap_of_mem_both {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    {α β : K} {S : Set K} {x v : V} (hα : α ∈ S) (hβ : β ∈ S) (hsub : ψ.missingColorSet v ⊆ S) :
    (ψ.kempeSwap α β x).missingColorSet v ⊆ S := by
  classical
  by_cases hlink : ψ.AreKempeLinked α β x v
  · intro c hc; rw [ψ.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink] at hc
    by_cases h1 : c = α
    · exact h1 ▸ hα
    · by_cases h2 : c = β
      · exact h2 ▸ hβ
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hc; exact hsub hc
  · rw [ψ.missingColorSet_kempeSwap_of_not_areKempeLinked hlink]; exact hsub
/-- Adjacency in `G` lifts to `G.deleteEdges {s(a, b)}` whenever `p ∉ {a, b}`. -/
lemma adj_deleteEdges_of_notMem {G : SimpleGraph V} {a b p q : V}
    (hpq : G.Adj p q) (hpa : p ≠ a) (hpb : p ≠ b) : (G.deleteEdges {s(a, b)}).Adj p q :=
  deleteEdges_adj.mpr ⟨hpq, fun heq ↦
    (Sym2.mem_iff.mp ((Set.mem_singleton_iff.mp heq) ▸ Sym2.mem_mk_left p q)).elim hpa hpb⟩

end Helpers

/-! ### Short-kite distinctness, deleted-edge adjacencies, and degree forcing -/

section ShortKiteStructure
variable {V : Type*}

/-- Pairwise distinctness of the six vertices `(a, b, c, u, x, y)` of a short-kite. -/
lemma IsShortKiteIn.ne_six {G : SimpleGraph V} {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y) :
    a ≠ b ∧ a ≠ c ∧ a ≠ u ∧ a ≠ x ∧ a ≠ y ∧ b ≠ c ∧ b ≠ u ∧ b ≠ x ∧ b ≠ y ∧
    c ≠ u ∧ c ≠ x ∧ c ≠ y ∧ u ≠ x ∧ u ≠ y ∧ x ≠ y := by
  have hn := (isShortKiteIn_iff.mp hH).1
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨hab, hac, hau, hax, hay⟩, ⟨hbc, hbu, hbx, hby⟩, ⟨hcu, hcx, hcy⟩, ⟨hux, huy⟩, hxy⟩ := hn
  exact ⟨hab, hac, hau, hax, hay, hbc, hbu, hbx, hby, hcu, hcx, hcy, hux, huy, hxy⟩

/-- Adjacency of `b` and `u` in `G.deleteEdges {s(a, b)}` for a short-kite `(a, b, c, u, x, y)`. -/
lemma IsShortKiteIn.adj_bu_del {G : SimpleGraph V} {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y) : (G.deleteEdges {s(a, b)}).Adj b u :=
  adj_deleteEdges_singleton_of_ne (isShortKiteIn_iff.mp hH).2.2.1 hH.ne_six.2.2.1
private lemma IsShortKiteIn.adj_cu_del {G : SimpleGraph V} {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y) : (G.deleteEdges {s(a, b)}).Adj c u :=
  adj_deleteEdges_of_notMem (isShortKiteIn_iff.mp hH).2.2.2.1.symm
    hH.ne_six.2.1.symm hH.ne_six.2.2.2.2.2.1.symm
/-- Adjacency of `u` and `x` in `G.deleteEdges {s(a, b)}` for a short-kite `(a, b, c, u, x, y)`. -/
lemma IsShortKiteIn.adj_ux_del {G : SimpleGraph V} {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y) : (G.deleteEdges {s(a, b)}).Adj u x :=
  adj_deleteEdges_of_notMem (isShortKiteIn_iff.mp hH).2.2.2.2.2.1
    hH.ne_six.2.2.1.symm hH.ne_six.2.2.2.2.2.2.1.symm
/-- Adjacency of `u` and `y` in `G.deleteEdges {s(a, b)}` for a short-kite `(a, b, c, u, x, y)`. -/
lemma IsShortKiteIn.adj_uy_del {G : SimpleGraph V} {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y) : (G.deleteEdges {s(a, b)}).Adj u y :=
  adj_deleteEdges_of_notMem (isShortKiteIn_iff.mp hH).2.2.2.2.2.2
    hH.ne_six.2.2.1.symm hH.ne_six.2.2.2.2.2.2.1.symm
end ShortKiteStructure

section DegreeForcingAndSymmetryShift
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Kempe linkage between the endpoints `a` and `b` of an uncolored edge in a Class 2 graph. -/
lemma areKempeLinked_ab (hc2 : G.IsClassTwo) {a b : V} (hab : G.Adj a b)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    {α o : Fin G.maxDegree} (hα : α ∈ φ.missingColorSet a) (ho : o ∈ φ.missingColorSet b) :
    φ.AreKempeLinked o α a b :=
  areKempeLinked_comm.mp (multifan_areKempeLinked hc2 hφ
    (isMultifan_singleton_iff.mpr ⟨rfl, hab⟩) hα (by simp) ho)

private lemma quad_kierstead_forces_degrees (hc2 : G.IsClassTwo) {a b u x : V}
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hsub : φ.missingColorSet x ⊆ φ.missingColorSet a ∪ φ.missingColorSet b)
    (hdx : G.degree x < G.maxDegree) :
    (∃ τ, φ.missingColorSet x = {τ}) ∧ G.degree b = G.maxDegree ∧ G.degree u = G.maxDegree := by
  obtain ⟨_, hnodup, _, _, _, _, _⟩ := isKiersteadPath_quad_iff.mp hK
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hnodup
  have hxa : x ≠ a := fun h ↦ hnodup.1.2.2 h.symm
  have hxb : x ≠ b := fun h ↦ hnodup.2.1.2 h.symm
  have hpos : 1 ≤ (φ.missingColorSet x).ncard := by
    rw [hφ.ncard_missingColorSet_deleteEdges_of_ne hxa hxb]; omega
  have hle : (φ.missingColorSet x).ncard ≤ 1 := by
    simpa [Set.inter_eq_self_of_subset_left hsub] using hK.ncard_missingColorSet_inter_le_one hc2 hφ
  obtain ⟨τ, hτ⟩ := Set.ncard_eq_one.mp (le_antisymm hle hpos)
  have hmin : ¬ min (G.degree b) (G.degree u) < G.maxDegree := fun hlt ↦ by
    have helem := hK.isElementary_of_min_degree_lt hc2 hφ hlt
    have hτx : τ ∈ φ.missingColorSet x := hτ ▸ Set.mem_singleton τ
    exact (hsub hτx).elim
      (fun hτa ↦ Set.disjoint_left.mp (helem (by simp) (by simp) hxa.symm) hτa hτx)
      (fun hτb ↦ Set.disjoint_left.mp (helem (by simp) (by simp) hxb.symm) hτb hτx)
  have hmin_ge := le_min_iff.mp (le_of_not_gt hmin)
  exact ⟨⟨τ, hτ⟩, le_antisymm (G.degree_le_maxDegree b) hmin_ge.1,
    le_antisymm (G.degree_le_maxDegree u) hmin_ge.2⟩

private noncomputable def shiftShortKite_bc {a b c u x y : V} (hH : IsShortKiteIn G a b c u x y)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)) :
    (G.deleteEdges {s(a, c)}).EdgeLabeling (Fin G.maxDegree) :=
  shiftUncoloredEdge (isShortKiteIn_iff.mp hH).2.2.2.2.1.symm hH.ne_six.2.2.2.2.2.1
    (relabelDeleteEdges Sym2.eq_swap φ)

private lemma shiftShortKite_bc_props {a b c u x y : V} (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    {o : Fin G.maxDegree} (hmb : φ.missingColorSet b = {o})
    {hac_d : (G.deleteEdges {s(a, b)}).Adj a c} (hac_col : φ.get a c hac_d = o) :
    let φ' := shiftShortKite_bc hH φ
    (G.deleteEdges {s(a, c)}).IsProperEdgeColoring φ' ∧
    φ'.missingColorSet a = φ.missingColorSet a ∧ φ'.missingColorSet b = ∅ ∧
    φ'.missingColorSet c = insert o (φ.missingColorSet c) ∧
    (∀ w, w ≠ b → w ≠ a → w ≠ c → φ'.missingColorSet w = φ.missingColorSet w) ∧
    (∀ {p q : V} (hpq' : (G.deleteEdges {s(a, c)}).Adj p q)
      (hpq : (G.deleteEdges {s(a, b)}).Adj p q), φ'.get p q hpq' = φ.get p q hpq) ∧
    (∀ hab' : (G.deleteEdges {s(a, c)}).Adj a b, φ'.get a b hab' = o) := by
  obtain ⟨_, hab_adj, _, _, hca_adj, _, _⟩ := isShortKiteIn_iff.mp hH
  have hbc := hH.ne_six.2.2.2.2.2.1
  let φ_ba := relabelDeleteEdges Sym2.eq_swap φ
  have hφ_ba := relabelDeleteEdges_isProper Sym2.eq_swap hφ
  have hcol_ac_ba : φ_ba.get a c (adj_deleteEdges_singleton_of_ne hca_adj.symm hbc) = o := by
    rw [relabelDeleteEdges_get, hac_col]
  refine ⟨hφ_ba.shiftUncoloredEdge (by
      rw [hcol_ac_ba, relabelDeleteEdges_missingColorSet, hmb]; exact Set.mem_singleton o),
    by rw [shiftShortKite_bc, missingColorSet_shiftUncoloredEdge_mid hab_adj.symm hca_adj.symm
      hbc φ_ba, relabelDeleteEdges_missingColorSet],
    by rw [shiftShortKite_bc, missingColorSet_shiftUncoloredEdge_left hab_adj.symm hca_adj.symm
      hbc φ_ba, hcol_ac_ba, relabelDeleteEdges_missingColorSet, hmb]; simp,
    by rw [shiftShortKite_bc, hφ_ba.missingColorSet_shiftUncoloredEdge_right, hcol_ac_ba,
      relabelDeleteEdges_missingColorSet],
    fun w hwb hwa hwc ↦ by rw [shiftShortKite_bc, missingColorSet_shiftUncoloredEdge_of_ne
      hca_adj.symm hbc φ_ba hwb hwa hwc, relabelDeleteEdges_missingColorSet],
    fun hpq' hpq ↦ by rw [shiftShortKite_bc, shiftUncoloredEdge_get_of_ne hca_adj.symm hbc φ_ba
      hpq' (by simpa [Sym2.eq_swap] using (deleteEdges_adj.mp hpq).2), relabelDeleteEdges_get],
    fun hab' ↦ (shiftUncoloredEdge_get_ba hca_adj.symm hbc φ_ba hab').trans hcol_ac_ba⟩

private lemma shortKite_forces_missingColorSets (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    (hdx : G.degree x < G.maxDegree) (hdy : G.degree y < G.maxDegree) :
    ∃ o τ α_y : Fin G.maxDegree,
      φ.missingColorSet b = {o} ∧ φ.missingColorSet c = ∅ ∧ φ.missingColorSet u = ∅ ∧
      φ.missingColorSet x = {τ} ∧ φ.missingColorSet y = {α_y} := by
  obtain ⟨⟨τ, hmx⟩, hdb, hdu⟩ := quad_kierstead_forces_degrees hc2 hφ hK
    (Set.subset_union_left.trans hsub) hdx
  obtain ⟨_, hac, hau, _, hay, hbc, hbu, _, hby, hcu, _, hcy, _, huy, _⟩ := hH.ne_six
  obtain ⟨_, hab_adj, _, huc_adj, hca_adj, _, huy_adj⟩ := isShortKiteIn_iff.mp hH
  obtain ⟨o, hmb⟩ := (Set.ncard_eq_one (s := φ.missingColorSet b)).mp (by
    rw [hφ.ncard_missingColorSet_deleteEdges_right hab_adj, hdb]; omega)
  have hmu : φ.missingColorSet u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by
    rw [hφ.ncard_missingColorSet_deleteEdges_of_ne hau.symm hbu.symm, hdu]; omega)
  obtain ⟨_, _, _, _, _, _, ⟨hac_d, hmac⟩, ⟨hcu_d, hmcu⟩, ⟨huy_d, hmuy⟩⟩ :=
    isKiersteadPath_quint_iff.mp hKstar
  have hac_col : φ.get a c hac_d = o := Set.mem_singleton_iff.mp (hmb ▸ hmac)
  have hcu_ne_o : φ.get c u hcu_d ≠ o := fun heq ↦ hau <|
    isProperEdgeColoring_iff_forall_adj.mp hφ c a u hac_d.symm hcu_d
      ((EdgeLabeling.get_comm a c hac_d.symm).trans (hac_col.trans heq.symm))
  have hcu_ma := hmcu.resolve_left fun h ↦ hcu_ne_o (Set.mem_singleton_iff.mp (hmb ▸ h))
  obtain ⟨hφ_ac, hma_ac, _, hmc_ac, hm_other, h_unch, _⟩ :=
    shiftShortKite_bc_props hH hφ hmb hac_col
  let φ_ac := shiftShortKite_bc hH φ
  have hmy_ac := hm_other y hby.symm hay.symm hcy.symm
  have hcu_ac := adj_deleteEdges_singleton_of_ne huc_adj.symm hau
  have huy_ac := adj_deleteEdges_of_notMem huy_adj hau.symm hcu.symm
  have hK_acy : φ_ac.IsKiersteadPath G s(a, c) [a, c, u, y] := by
    refine isKiersteadPath_quad_iff.mpr ⟨rfl, by simp [hac, hau, hay, hcu, hcy, huy],
      hca_adj.symm, huc_adj.symm, huy_adj,
      ⟨hcu_ac, by rw [h_unch hcu_ac hcu_d, hma_ac]; exact hcu_ma⟩, ⟨huy_ac, ?_⟩⟩
    rw [h_unch huy_ac huy_d, hma_ac, hmc_ac]
    rcases hmuy with (h_b | h_a) | h_c
    · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp (hmb ▸ h_b))))
    · exact Or.inl h_a
    · exact Or.inr (Set.mem_insert_of_mem o h_c)
  have hsub_acy : φ_ac.missingColorSet y ⊆ φ_ac.missingColorSet a ∪ φ_ac.missingColorSet c := by
    rw [hmy_ac, hma_ac, hmc_ac]; intro γ hγ
    exact (hsub (Or.inr hγ)).elim Or.inl
      fun hγb ↦ Or.inr (Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp (hmb ▸ hγb))))
  obtain ⟨⟨α_y, hmy'⟩, hdc, _⟩ := quad_kierstead_forces_degrees hc2 hφ_ac hK_acy hsub_acy hdy
  have hmc : φ.missingColorSet c = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by
    rw [hφ.ncard_missingColorSet_deleteEdges_of_ne hac.symm hbc.symm, hdc]; omega)
  exact ⟨o, τ, α_y, hmb, hmc, hmu, hmx, hmy_ac ▸ hmy'⟩

/-- Preserves the short-kite Kierstead paths and missing-color sets under a `(o, θ)`-Kempe swap at
a vertex `v ∉ {a, b}` missing `o` or `θ`. -/
lemma shortKite_swap_outside_ab_preserves (hc2 : G.IsClassTwo) {a b c u x y v : V}
    (hH : IsShortKiteIn G a b c u x y) (hva : v ≠ a) (hvb : v ≠ b)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o θ : Fin G.maxDegree} (hmb : φ.missingColorSet b = {o}) (hmc : φ.missingColorSet c = ∅)
    (hmu : φ.missingColorSet u = ∅) (hθa : θ ∈ φ.missingColorSet a)
    (hv_miss : o ∈ φ.missingColorSet v ∨ θ ∈ φ.missingColorSet v) :
    let ψ := φ.kempeSwap o θ v
    (G.deleteEdges {s(a, b)}).IsProperEdgeColoring ψ ∧
    ψ.IsKiersteadPath G s(a, b) [a, b, u, x] ∧ ψ.IsKiersteadPath G s(a, b) [b, a, c, u, y] ∧
    ψ.missingColorSet x ∪ ψ.missingColorSet y ⊆ ψ.missingColorSet a ∪ ψ.missingColorSet b ∧
    ψ.missingColorSet a = φ.missingColorSet a ∧
    ψ.missingColorSet b = {o} ∧ ψ.missingColorSet c = ∅ ∧ ψ.missingColorSet u = ∅ := by
  classical
  have ho_b : o ∈ φ.missingColorSet b := hmb ▸ Set.mem_singleton o
  have hlink_ab := areKempeLinked_ab hc2 (isShortKiteIn_iff.mp hH).2.1 hφ hθa ho_b
  obtain ⟨hnot_va, hnot_vb⟩ := hφ.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet
    hH.ne_six.1 hlink_ab (Or.inr hθa) (Or.inl ho_b) hva hvb hv_miss
  let ψ := φ.kempeSwap o θ v
  have hma' := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_va
  have hmb' := φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_vb
  have hmc' := missingColorSet_kempeSwap_empty o θ v hmc
  have hmu' := missingColorSet_kempeSwap_empty o θ v hmu
  let S := φ.missingColorSet a ∪ φ.missingColorSet b
  have ho_S : o ∈ S := Or.inr ho_b; have hθ_S : θ ∈ S := Or.inl hθa
  obtain ⟨_, hnod4, ha01, ha12, ha23, ⟨h12, hm12⟩, ⟨h23, hm23⟩⟩ := isKiersteadPath_quad_iff.mp hK
  have hK' : ψ.IsKiersteadPath G s(a, b) [a, b, u, x] :=
    isKiersteadPath_quad_iff.mpr ⟨rfl, hnod4, ha01, ha12, ha23,
      ⟨h12, by rw [φ.kempeSwap_get_of_not_areKempeLinked hnot_vb h12, hma']; exact hm12⟩,
      ⟨h23, by rw [hma', hmb']; exact mem_set_kempeSwap_of_mem_both h23 ho_S hθ_S hm23⟩⟩
  obtain ⟨he5, hnod5, hb0, hb1, hb2, hb3, ⟨hac_d, hmac⟩, ⟨hcu_d, hmcu⟩, ⟨huy_d, hmuy⟩⟩ :=
    isKiersteadPath_quint_iff.mp hKstar
  have hKstar' : ψ.IsKiersteadPath G s(a, b) [b, a, c, u, y] :=
    isKiersteadPath_quint_iff.mpr ⟨he5, hnod5, hb0, hb1, hb2, hb3,
      ⟨hac_d, by rw [φ.kempeSwap_get_of_not_areKempeLinked hnot_va hac_d, hmb']; exact hmac⟩,
      ⟨hcu_d, by
        rw [hmb', hma', Set.union_comm]
        exact mem_set_kempeSwap_of_mem_both hcu_d ho_S hθ_S hmcu.symm⟩,
      ⟨huy_d, by
        rw [hmc', Set.union_empty, hmb', hma', Set.union_comm]
        rw [hmc, Set.union_empty, Set.union_comm] at hmuy
        exact mem_set_kempeSwap_of_mem_both huy_d ho_S hθ_S hmuy⟩⟩
  refine ⟨hφ.kempeSwap, hK', hKstar', ?_, hma', hmb'.trans hmb, hmc', hmu'⟩
  rw [hma', hmb']
  exact Set.union_subset (subset_kempeSwap_of_mem_both ho_S hθ_S (Set.subset_union_left.trans hsub))
    (subset_kempeSwap_of_mem_both ho_S hθ_S (Set.subset_union_right.trans hsub))

/-- Normalizes a short-kite coloring with sub-maximum-degree `x, y` so that `b` misses `{o}`, `c`
and `u` have empty missing-color sets, `x` and `y` miss singletons, and edge `s(u, y)` has color
`o`. -/
lemma exists_shortKite_uy_eq_o (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    (hdx : G.degree x < G.maxDegree) (hdy : G.degree y < G.maxDegree) :
    ∃ (ψ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)) (o τ γ : Fin G.maxDegree),
      (G.deleteEdges {s(a, b)}).IsProperEdgeColoring ψ ∧
      ψ.IsKiersteadPath G s(a, b) [a, b, u, x] ∧ ψ.IsKiersteadPath G s(a, b) [b, a, c, u, y] ∧
      ψ.missingColorSet x ∪ ψ.missingColorSet y ⊆ ψ.missingColorSet a ∪ ψ.missingColorSet b ∧
      ψ.missingColorSet b = {o} ∧ ψ.missingColorSet c = ∅ ∧ ψ.missingColorSet u = ∅ ∧
      ψ.missingColorSet x = {τ} ∧ ψ.missingColorSet y = {γ} ∧ ψ.get u y hH.adj_uy_del = o := by
  classical
  obtain ⟨_, _, _, _, hay, _, _, _, hby, _, _, _, _, _, _⟩ := hH.ne_six
  obtain ⟨o, τ₀, α_y, hmb₀, hmc₀, hmu₀, hmx₀, hmy₀⟩ :=
    shortKite_forces_missingColorSets hc2 hH hφ hK hKstar hsub hdx hdy
  have hmx_ex : ∀ {ω : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
      {τ' θ : Fin G.maxDegree},
      ω.missingColorSet x = {τ'} → ∃ τ'', (ω.kempeSwap o θ y).missingColorSet x = {τ''} := by
    intro ω τ' θ hmx'; by_cases hl : ω.AreKempeLinked o θ y x
    · exact ⟨Equiv.swap o θ τ', by
        rw [ω.missingColorSet_kempeSwap_of_areKempeLinked hl, hmx', Set.image_singleton]⟩
    · exact ⟨τ', (ω.missingColorSet_kempeSwap_of_not_areKempeLinked hl).trans hmx'⟩
  have step1 : ∃ (φ₁ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)) (τ₁ : _),
      (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ₁ ∧
      φ₁.IsKiersteadPath G s(a, b) [a, b, u, x] ∧ φ₁.IsKiersteadPath G s(a, b) [b, a, c, u, y] ∧
      φ₁.missingColorSet x ∪ φ₁.missingColorSet y ⊆ φ₁.missingColorSet a ∪ φ₁.missingColorSet b ∧
      φ₁.missingColorSet b = {o} ∧ φ₁.missingColorSet c = ∅ ∧ φ₁.missingColorSet u = ∅ ∧
      φ₁.missingColorSet x = {τ₁} ∧ φ₁.missingColorSet y = {o} := by
    by_cases hαo : α_y = o
    · exact ⟨φ, τ₀, hφ, hK, hKstar, hsub, hmb₀, hmc₀, hmu₀, hmx₀, hαo ▸ hmy₀⟩
    · have hα_in_a := (hsub (Or.inr (hmy₀ ▸ Set.mem_singleton α_y))).resolve_right
        fun h ↦ hαo (Set.mem_singleton_iff.mp (hmb₀ ▸ h))
      obtain ⟨hφ₁, hK₁, hKstar₁, hsub₁, _, hmb₁, hmc₁, hmu₁⟩ :=
        shortKite_swap_outside_ab_preserves hc2 hH hay.symm hby.symm hφ hK hKstar hsub
          hmb₀ hmc₀ hmu₀ hα_in_a (Or.inr (hmy₀ ▸ Set.mem_singleton α_y))
      obtain ⟨τ₁, hmx₁⟩ := hmx_ex (θ := α_y) hmx₀
      exact ⟨φ.kempeSwap o α_y y, τ₁, hφ₁, hK₁, hKstar₁, hsub₁, hmb₁, hmc₁, hmu₁, hmx₁,
        missingColorSet_kempeSwap_singleton_right (.refl φ o α_y y) hmy₀⟩
  obtain ⟨φ₁, τ₁, hφ₁, hK₁, hKstar₁, hsub₁, hmb₁, hmc₁, hmu₁, hmx₁, hmy₁⟩ := step1
  set θ := φ₁.get u y hH.adj_uy_del
  have ho_y₁ : o ∈ φ₁.missingColorSet y := hmy₁ ▸ Set.mem_singleton o
  have hθ_ne_o : θ ≠ o := fun heq ↦ mem_missingColorSet_iff.mp ho_y₁ <|
    (((EdgeLabeling.get_comm u y hH.adj_uy_del.symm).trans heq) ▸
      φ₁.mem_incidentColorSet_of_adj hH.adj_uy_del.symm)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨huy_d, hmuy₁⟩⟩ := isKiersteadPath_quint_iff.mp hKstar₁
  have hθ_eq : φ₁.get u y huy_d = θ := rfl
  rw [hθ_eq, hmc₁, Set.union_empty, hmb₁] at hmuy₁
  have hθ_in_a := hmuy₁.resolve_left fun h ↦ hθ_ne_o (Set.mem_singleton_iff.mp h)
  obtain ⟨hψ, hK₂, hKstar₂, hsub₂, _, hmb₂, hmc₂, hmu₂⟩ :=
    shortKite_swap_outside_ab_preserves hc2 hH hay.symm hby.symm hφ₁ hK₁ hKstar₁ hsub₁
      hmb₁ hmc₁ hmu₁ hθ_in_a (Or.inl ho_y₁)
  obtain ⟨τ₂, hmx₂⟩ := hmx_ex (θ := θ) hmx₁
  have huy_col : (φ₁.kempeSwap o θ y).get u y hH.adj_uy_del = o := by
    rw [EdgeLabeling.get_comm, φ₁.kempeSwap_get_of_areKempeLinked (.refl φ₁ o θ y)
      hH.adj_uy_del.symm, EdgeLabeling.get_comm]; exact Equiv.swap_apply_right o θ
  exact ⟨φ₁.kempeSwap o θ y, o, τ₂, θ, hψ, hK₂, hKstar₂, hsub₂, hmb₂, hmc₂, hmu₂, hmx₂,
    missingColorSet_kempeSwap_singleton_left (.refl φ₁ o θ y) hmy₁, huy_col⟩

/-! ### Four-cycle symmetry reduction and uncolored-edge shift to `s(b, u)` -/

/-- **Four-cycle symmetry reduction along a short-kite.** Given a short-kite `(a, b, c, u, x, y)`
in a finite simple graph `G` and a proper `G.maxDegree`-edge-coloring `φ` of
`G.deleteEdges {s(a, b)}` admitting Kierstead paths `[a, b, u, x]` and `[b, a, c, u, y]` with
`φ.missingColorSet b = {o}`, `φ.missingColorSet c = ∅`, `φ.missingColorSet u = ∅`,
`φ.missingColorSet x = {η}`, `φ.missingColorSet y = {η}`, and `φ(u, y) = o`, there exists a pair
`(b', c') ∈ {(b, c), (c, b)}` and a proper `G.maxDegree`-edge-coloring `φ'` of
`G.deleteEdges {s(a, b')}` preserving all hypotheses such that `u` is not reachable from `b'` in
`((φ'.kempeGraph o (φ'.get u x hux')).deleteEdges {s(u, x)})`. -/
theorem exists_shortKite_not_reachable_kempeGraph_deleteEdges {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o η : Fin G.maxDegree} (hmb : φ.missingColorSet b = {o}) (hmc : φ.missingColorSet c = ∅)
    (hmu : φ.missingColorSet u = ∅) (hmx : φ.missingColorSet x = {η})
    (hmy : φ.missingColorSet y = {η})
    {huy_ab : (G.deleteEdges {s(a, b)}).Adj u y} (huy_col : φ.get u y huy_ab = o) :
    ∃ (b' c' : V) (_ : IsShortKiteIn G a b' c' u x y)
      (φ' : (G.deleteEdges {s(a, b')}).EdgeLabeling (Fin G.maxDegree))
      (hux' : (G.deleteEdges {s(a, b')}).Adj u x) (huy' : (G.deleteEdges {s(a, b')}).Adj u y),
      ((b' = b ∧ c' = c) ∨ (b' = c ∧ c' = b)) ∧
      (G.deleteEdges {s(a, b')}).IsProperEdgeColoring φ' ∧
      φ'.IsKiersteadPath G s(a, b') [a, b', u, x] ∧
      φ'.IsKiersteadPath G s(a, b') [b', a, c', u, y] ∧
      φ'.missingColorSet x ∪ φ'.missingColorSet y ⊆ φ'.missingColorSet a ∪ φ'.missingColorSet b' ∧
      φ'.missingColorSet b' = {o} ∧ φ'.missingColorSet c' = ∅ ∧ φ'.missingColorSet u = ∅ ∧
      φ'.missingColorSet x = {η} ∧ φ'.missingColorSet y = {η} ∧ φ'.get u y huy' = o ∧
      ¬ ((φ'.kempeGraph o (φ'.get u x hux')).deleteEdges {s(u, x)}).Reachable u b' := by
  set γ := φ.get u x hH.adj_ux_del
  by_cases hreach : ¬ ((φ.kempeGraph o γ).deleteEdges {s(u, x)}).Reachable u b
  · exact ⟨b, c, hH, φ, hH.adj_ux_del, huy_ab, Or.inl ⟨rfl, rfl⟩, hφ, hK, hKstar, hsub, hmb, hmc,
      hmu, hmx, hmy, huy_col, hreach⟩
  · push Not at hreach
    obtain ⟨hab, hac, hau, hax, hay, hbc, hbu, hbx, hby, hcu, hcx, hcy, hux, huy, hxy⟩ := hH.ne_six
    obtain ⟨_, hab_adj, hbu_adj, huc_adj, hca_adj, hux_adj, huy_adj⟩ := isShortKiteIn_iff.mp hH
    have hH' := hH.swap_bc
    have hγ_ne_o : γ ≠ o := fun heq ↦ hxy <|
      isProperEdgeColoring_iff_forall_adj.mp hφ u x y hH.adj_ux_del huy_ab (heq.trans huy_col.symm)
    obtain ⟨_, _, _, _, _, ⟨hbu_d, hmbu⟩, ⟨_, hmux⟩⟩ := isKiersteadPath_quad_iff.mp hK
    have hγ_ma := hmux.resolve_right fun h ↦ hγ_ne_o (Set.mem_singleton_iff.mp (hmb ▸ h))
    obtain ⟨_, _, _, _, _, _, ⟨hac_d, hmac⟩, ⟨hcu_d, hmcu⟩, _⟩ :=
      isKiersteadPath_quint_iff.mp hKstar
    have hac_col : φ.get a c hac_d = o := Set.mem_singleton_iff.mp (hmb ▸ hmac)
    have hcu_ne_o : φ.get c u hcu_d ≠ o := fun heq ↦ hau <|
      isProperEdgeColoring_iff_forall_adj.mp hφ c a u hac_d.symm hcu_d
        ((EdgeLabeling.get_comm a c hac_d.symm).trans (hac_col.trans heq.symm))
    have hcu_ma := hmcu.resolve_left fun h ↦ hcu_ne_o (Set.mem_singleton_iff.mp (hmb ▸ h))
    obtain ⟨hφ', hma', hmc'_b, hmb'_c_raw, hm_other, h_unchanged, hab'_col⟩ :=
      shiftShortKite_bc_props hH hφ hmb hac_col
    let φ' := shiftShortKite_bc hH φ
    have hmb'_c : φ'.missingColorSet c = {o} := by rw [hmb'_c_raw, hmc]; simp
    have hmu' := (hm_other u hbu.symm hau.symm hcu.symm).trans hmu
    have hmx' := (hm_other x hbx.symm hax.symm hcx.symm).trans hmx
    have hmy' := (hm_other y hby.symm hay.symm hcy.symm).trans hmy
    have hux'_col : φ'.get u x hH'.adj_ux_del = γ := h_unchanged hH'.adj_ux_del hH.adj_ux_del
    have huy'_col := (h_unchanged hH'.adj_uy_del huy_ab).trans huy_col
    have hab'_d := (adj_deleteEdges_singleton_left_of_ne hab_adj.symm hbc).symm
    have hK' : φ'.IsKiersteadPath G s(a, c) [a, c, u, x] :=
      isKiersteadPath_quad_iff.mpr ⟨rfl, by simp [hac, hau, hax, hcu, hcx, hux],
        hca_adj.symm, huc_adj.symm, hux_adj,
        ⟨hH'.adj_bu_del, by rw [h_unchanged hH'.adj_bu_del hcu_d, hma']; exact hcu_ma⟩,
        ⟨hH'.adj_ux_del, Or.inl (by rw [hux'_col, hma']; exact hγ_ma)⟩⟩
    have hKstar' : φ'.IsKiersteadPath G s(a, c) [c, a, b, u, y] :=
      isKiersteadPath_quint_iff.mpr ⟨Sym2.eq_swap,
        by simp [hac.symm, hbc.symm, hcu, hcy, hab, hau, hay, hbu, hby, huy],
        hca_adj, hab_adj, hbu_adj, huy_adj,
        ⟨hab'_d, by rw [hab'_col hab'_d, hmb'_c]; exact Set.mem_singleton o⟩,
        ⟨hH'.adj_cu_del, Or.inr (by rw [h_unchanged hH'.adj_cu_del hbu_d, hma']; exact hmbu)⟩,
        ⟨hH'.adj_uy_del, Or.inl (Or.inl (by rw [huy'_col, hmb'_c]; exact Set.mem_singleton o))⟩⟩
    have hsub' : φ'.missingColorSet x ∪ φ'.missingColorSet y ⊆
        φ'.missingColorSet a ∪ φ'.missingColorSet c := by
      rw [hmx', hmy', hma', hmb'_c]; simpa only [hmx, hmy, hmb] using hsub
    refine ⟨c, b, hH', φ', hH'.adj_ux_del, hH'.adj_uy_del, Or.inr ⟨rfl, rfl⟩, hφ', hK', hKstar',
      hsub', hmb'_c, hmc'_b, hmu', hmx', hmy', huy'_col, ?_⟩
    rw [hux'_col]; intro hreach_c
    let K₀ := (φ.kempeGraph o γ).deleteEdges {s(u, x)}
    let K₁ := (φ'.kempeGraph o γ).deleteEdges {s(u, x)}
    obtain ⟨p, hp⟩ := hreach_c.exists_isPath
    have ha_notMem : a ∉ p.support := not_mem_support_of_isPath_of_adj_unique hau hac
      (fun w₁ w₂ h₁ h₂ ↦ hφ'.kempeGraph_adj_eq_of_mem_missingColorSet_right (hma' ▸ hγ_ma)
        (deleteEdges_adj.mp h₁).1 (deleteEdges_adj.mp h₂).1) p hp (Or.inl rfl)
    have hreach_uc₀ : K₀.Reachable u c := reachable_of_walk_adj_imp p fun {p₀ q₀} hx hy hadj ↦ by
      obtain ⟨⟨hpq_ac, hc_col⟩, hne_ux⟩ := (deleteEdges_adj.mp hadj).imp_left kempeGraph_adj.mp
      have hne_ab : s(p₀, q₀) ≠ s(a, b) := fun heq ↦ ha_notMem <| by
        rcases Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_left a b) with rfl | rfl; exacts [hx, hy]
      have hpq_ab : (G.deleteEdges {s(a, b)}).Adj p₀ q₀ :=
        deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hpq_ac).1, hne_ab⟩
      exact deleteEdges_adj.mpr ⟨kempeGraph_adj.mpr ⟨hpq_ab, h_unchanged hpq_ac hpq_ab ▸ hc_col⟩,
        hne_ux⟩
    have hca_K₀ : K₀.Adj c a := deleteEdges_adj.mpr
      ⟨kempeGraph_adj.mpr
        ⟨hac_d.symm, Or.inl ((EdgeLabeling.get_comm a c hac_d.symm).trans hac_col)⟩,
        fun heq ↦ (Sym2.mem_iff.mp ((Set.mem_singleton_iff.mp heq) ▸ Sym2.mem_mk_left c a)).elim
          hcu hcx⟩
    have hu_uniq₀ : ∀ w₁ w₂, K₀.Adj u w₁ → K₀.Adj u w₂ → w₁ = w₂ := fun w₁ w₂ h₁ h₂ ↦ by
      have hw₁x : w₁ ≠ x := fun h ↦ (deleteEdges_adj.mp h₁).2 (h ▸ Set.mem_singleton _)
      have hw₂x : w₂ ≠ x := fun h ↦ (deleteEdges_adj.mp h₂).2 (h ▸ Set.mem_singleton _)
      rcases hφ.kempeGraph_adj_three_eq (kempeGraph_adj.mpr ⟨hH.adj_ux_del, Or.inr rfl⟩)
          (deleteEdges_adj.mp h₁).1 (deleteEdges_adj.mp h₂).1 with h | h | h
      exacts [False.elim (hw₁x h.symm), False.elim (hw₂x h.symm), h]
    exact (not_reachable_both_of_adj_unique
      (fun _ _ _ _ h₁ h₂ h₃ ↦ hφ.kempeGraph_adj_three_eq (deleteEdges_adj.mp h₁).1
        (deleteEdges_adj.mp h₂).1 (deleteEdges_adj.mp h₃).1)
      hau.symm hbu.symm hab hu_uniq₀
      (fun _ _ h₁ h₂ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_right hγ_ma
        (deleteEdges_adj.mp h₁).1 (deleteEdges_adj.mp h₂).1)
      (fun _ _ h₁ h₂ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_left
        (hmb ▸ Set.mem_singleton o) (deleteEdges_adj.mp h₁).1 (deleteEdges_adj.mp h₂).1)).elim
      (· (hreach_uc₀.trans hca_K₀.reachable)) (· hreach)

/-- **Kempe linkage and `s(b, u)`-avoidance via uncolored-edge shift.** Given a short-kite
`(a, b, c, u, x, y)` in a finite Class 2 simple graph `G` and a proper `G.maxDegree`-edge-coloring
`φ` of `G.deleteEdges {s(a, b)}` with `φ.missingColorSet b = {o}`, `φ.missingColorSet u = ∅`,
`φ.missingColorSet x = {η}`, `φ.missingColorSet y = {η}`, `φ(u, y) = o`, `δ = φ(b, u) ∈
φ.missingColorSet a`, and `η ∈ φ.missingColorSet a \ {δ}`, shifting the uncolored edge to `s(b, u)`
yields a proper coloring `φ'` under which `[b, y]` is a multifan centered at `u`, `u` and `y` are
`(δ, η)`-Kempe linked while `a`, `b`, and `x` are `(δ, η)`-unlinked from `u`, and `y` reaches `u`
in `(φ.kempeGraph η δ).deleteEdges {s(b, u)}`. -/
theorem shortKite_areKempeLinked_shiftUncoloredEdge_bu (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) {o η : Fin G.maxDegree}
    (hmb : φ.missingColorSet b = {o}) (hmu : φ.missingColorSet u = ∅)
    (hmx : φ.missingColorSet x = {η}) (hmy : φ.missingColorSet y = {η})
    {hbu_ab : (G.deleteEdges {s(a, b)}).Adj b u} {huy_ab : (G.deleteEdges {s(a, b)}).Adj u y}
    (huy_col : φ.get u y huy_ab = o) (hδ_ma : φ.get b u hbu_ab ∈ φ.missingColorSet a)
    (hη_ma : η ∈ φ.missingColorSet a) (hη_ne_δ : η ≠ φ.get b u hbu_ab) :
    let δ := φ.get b u hbu_ab
    let φ' := shiftUncoloredEdge (isShortKiteIn_iff.mp hH).2.2.1 hH.ne_six.2.2.1 φ
    (G.deleteEdges {s(b, u)}).IsProperEdgeColoring φ' ∧ φ'.IsMultifan G s(b, u) u [b, y] ∧
    φ'.AreKempeLinked δ η u y ∧ ¬ φ'.AreKempeLinked δ η u a ∧
    ¬ φ'.AreKempeLinked δ η u b ∧ ¬ φ'.AreKempeLinked δ η u x ∧
    ((φ.kempeGraph η δ).deleteEdges {s(b, u)}).Reachable y u := by
  classical
  have hau := hH.ne_six.2.2.1
  obtain ⟨_, _, _, hax, hay, _, _, hbx, hby, _, _, _, hux, huy, hxy⟩ := hH.ne_six
  have hbu_adj := (isShortKiteIn_iff.mp hH).2.2.1
  obtain ⟨_, hab_adj, _, _, _, _, huy_adj⟩ := isShortKiteIn_iff.mp hH
  set δ := φ.get b u hbu_ab
  let φ' := shiftUncoloredEdge hbu_adj hau φ
  have hφ' : (G.deleteEdges {s(b, u)}).IsProperEdgeColoring φ' := hφ.shiftUncoloredEdge hδ_ma
  have hma' : φ'.missingColorSet a = φ.missingColorSet a \ {δ} :=
    missingColorSet_shiftUncoloredEdge_left hab_adj hbu_adj hau φ
  have hmb' := (missingColorSet_shiftUncoloredEdge_mid hab_adj hbu_adj hau φ).trans hmb
  have hmu' : φ'.missingColorSet u = {δ} := by
    rw [hφ.missingColorSet_shiftUncoloredEdge_right, hmu]; ext k; simp [δ]
  have hmx' :=
    (missingColorSet_shiftUncoloredEdge_of_ne hbu_adj hau φ hax.symm hbx.symm hux.symm).trans hmx
  have hmy' :=
    (missingColorSet_shiftUncoloredEdge_of_ne hbu_adj hau φ hay.symm hby.symm huy.symm).trans hmy
  have huy_bu := adj_deleteEdges_singleton_of_ne huy_adj hby
  have huy'_eq :=
    (shiftUncoloredEdge_get_of_ne hbu_adj hau φ huy_bu (deleteEdges_adj.mp huy_ab).2).trans huy_col
  have hF' : φ'.IsMultifan G s(b, u) u [b, y] :=
    isMultifan_pair_iff.mpr ⟨Sym2.eq_swap, hby, hbu_adj.symm, huy_adj, huy_bu,
      by rw [huy'_eq, hmb']; exact Set.mem_singleton o⟩
  have hδ_u' : δ ∈ φ'.missingColorSet u := hmu' ▸ Set.mem_singleton δ
  have hη_y' : η ∈ φ'.missingColorSet y := hmy' ▸ Set.mem_singleton η
  have hlink_uy := multifan_areKempeLinked hc2 hφ' hF' hδ_u' (by simp) hη_y'
  have hη_a' : η ∈ φ'.missingColorSet a := hma' ▸ ⟨hη_ma, hη_ne_δ⟩
  have hη_x' : η ∈ φ'.missingColorSet x := hmx' ▸ Set.mem_singleton η
  have hnot_ua : ¬ φ'.AreKempeLinked δ η u a := fun h ↦
    (hφ'.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet huy hlink_uy
      (Or.inl hδ_u') (Or.inr hη_y') hau hay (Or.inr hη_a')).1 h.symm
  have hnot_ux : ¬ φ'.AreKempeLinked δ η u x := fun h ↦
    (hφ'.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet huy hlink_uy
      (Or.inl hδ_u') (Or.inr hη_y') hux.symm hxy (Or.inr hη_x')).1 h.symm
  have hab_bu := adj_deleteEdges_singleton_left_of_ne hab_adj hau
  have hlink_ab' : φ'.AreKempeLinked δ η a b := areKempeLinked_iff.mpr
    (kempeGraph_adj.mpr ⟨hab_bu, Or.inl (shiftUncoloredEdge_get_ab hbu_adj hau φ hab_bu)⟩).reachable
  have hnot_ub : ¬ φ'.AreKempeLinked δ η u b := fun h ↦ hnot_ua (h.trans hlink_ab'.symm)
  obtain ⟨p⟩ := areKempeLinked_iff.mp hlink_uy.symm
  refine ⟨hφ', hF', hlink_uy, hnot_ua, hnot_ub, hnot_ux,
    reachable_of_walk_adj_imp p fun {v w} hv hw hadj ↦ ?_⟩
  obtain ⟨hvw_bu, hc⟩ := kempeGraph_adj.mp hadj
  have hne_ab : s(v, w) ≠ s(a, b) := fun heq ↦ hnot_ua <| by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    exacts [hlink_uy.trans (areKempeLinked_iff.mpr (p.takeUntil v hv).reachable),
      hlink_uy.trans (areKempeLinked_iff.mpr (p.takeUntil w hw).reachable)]
  rw [shiftUncoloredEdge_get_of_ne hbu_adj hau φ hvw_bu hne_ab] at hc
  exact deleteEdges_adj.mpr ⟨kempeGraph_adj.mpr
    ⟨deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hvw_bu).1, hne_ab⟩, hc.symm⟩,
    (deleteEdges_adj.mp hvw_bu).2⟩

/-- Shifting the uncolored edge from `s(a, b)` to `s(b, u)` preserves `kempeGraph o γ` when
`φ(b, u) ∉ {o, γ}`. -/
lemma kempeGraph_shiftUncoloredEdge_eq_of_ne {a b u : V} (hbu : G.Adj b u) (hau : a ≠ u)
    (φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)) {o γ : Fin G.maxDegree}
    (ho : φ.get b u (adj_deleteEdges_singleton_of_ne hbu hau) ≠ o)
    (hγ : φ.get b u (adj_deleteEdges_singleton_of_ne hbu hau) ≠ γ) :
    (shiftUncoloredEdge hbu hau φ).kempeGraph o γ = φ.kempeGraph o γ := by
  ext p q; simp only [kempeGraph_adj]; constructor
  · rintro ⟨hpq_bu, hc⟩
    have hne_ab : s(p, q) ≠ s(a, b) := fun heq ↦ by
      have hpq_col : (shiftUncoloredEdge hbu hau φ).get p q hpq_bu =
          φ.get b u (adj_deleteEdges_singleton_of_ne hbu hau) := by
        rcases Sym2.eq_iff.mp heq with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst hp <;> subst hq
        exacts [shiftUncoloredEdge_get_ab hbu hau φ hpq_bu,
          shiftUncoloredEdge_get_ba hbu hau φ hpq_bu]
      exact (hpq_col ▸ hc).elim ho hγ
    rw [shiftUncoloredEdge_get_of_ne hbu hau φ hpq_bu hne_ab] at hc
    exact ⟨deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hpq_bu).1, hne_ab⟩, hc⟩
  · rintro ⟨hpq_ab, hc⟩
    have hne_bu : s(p, q) ≠ s(b, u) := fun heq ↦ by
      have hpq_col : φ.get p q hpq_ab = φ.get b u (adj_deleteEdges_singleton_of_ne hbu hau) := by
        rcases Sym2.eq_iff.mp heq with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst p <;> subst q
        exacts [rfl, EdgeLabeling.get_comm b u hpq_ab]
      exact (hpq_col ▸ hc).elim ho hγ
    have hpq_bu : (G.deleteEdges {s(b, u)}).Adj p q :=
      deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hpq_ab).1, hne_bu⟩
    exact ⟨hpq_bu, by rwa [shiftUncoloredEdge_get_of_ne hbu hau φ hpq_bu
      (deleteEdges_adj.mp hpq_ab).2]⟩

/-- Missing-color membership at `a` and pairwise distinctness among `o, φ(b, u), φ(u, x), τ, γ`
for a normalized short-kite coloring. -/
lemma shortKite_colors_props (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o τ γ : Fin G.maxDegree} (hmb : φ.missingColorSet b = {o})
    (hmx : φ.missingColorSet x = {τ}) (hmy : φ.missingColorSet y = {γ})
    {huy_ab : (G.deleteEdges {s(a, b)}).Adj u y} (huy_col : φ.get u y huy_ab = o) :
    let α := φ.get b u hH.adj_bu_del; let β := φ.get u x hH.adj_ux_del
    α ∈ φ.missingColorSet a ∧ β ∈ φ.missingColorSet a ∧ γ ∈ φ.missingColorSet a ∧
    o ≠ α ∧ o ≠ β ∧ o ≠ γ ∧ α ≠ β ∧ β ≠ τ ∧ α ≠ γ := by
  obtain ⟨hab, _, _, _, hay, _, _, hbx, hby, _, _, _, _, _, hxy⟩ := hH.ne_six
  have hab_adj := (isShortKiteIn_iff.mp hH).2.1
  have ho_b : o ∈ φ.missingColorSet b := hmb ▸ Set.mem_singleton o
  have hdisj_ab := hc2.disjoint_missingColorSet_of_deleteEdges hφ
  obtain ⟨_, _, _, _, _, ⟨_, hα_ma⟩, ⟨_, hmux⟩⟩ := isKiersteadPath_quad_iff.mp hK
  set α := φ.get b u hH.adj_bu_del; set β := φ.get u x hH.adj_ux_del
  have hβ_ne_o : β ≠ o := fun heq ↦ hxy <|
    isProperEdgeColoring_iff_forall_adj.mp hφ u x y hH.adj_ux_del huy_ab (heq.trans huy_col.symm)
  have hβ_ma := hmux.resolve_right fun h ↦ hβ_ne_o (Set.mem_singleton_iff.mp (hmb ▸ h))
  have hγ_ne_o : γ ≠ o := fun heq ↦ mem_missingColorSet_iff.mp (hmy ▸ Set.mem_singleton γ) <|
    (((EdgeLabeling.get_comm u y huy_ab.symm).trans (huy_col.trans heq.symm)) ▸
      φ.mem_incidentColorSet_of_adj huy_ab.symm)
  have hγ_ma := (hsub (Or.inr (hmy ▸ Set.mem_singleton γ))).resolve_right
    fun h ↦ hγ_ne_o (Set.mem_singleton_iff.mp (hmb ▸ h))
  have ho_ne_α : o ≠ α := fun h ↦ Set.disjoint_left.mp hdisj_ab hα_ma (h ▸ ho_b)
  have hα_ne_β : α ≠ β := fun heq ↦ hbx <|
    isProperEdgeColoring_iff_forall_adj.mp hφ u b x hH.adj_bu_del.symm hH.adj_ux_del
      ((EdgeLabeling.get_comm b u hH.adj_bu_del.symm).trans heq)
  have hβ_ne_τ : β ≠ τ := fun heq ↦ mem_missingColorSet_iff.mp (hmx ▸ Set.mem_singleton τ) <|
    (((EdgeLabeling.get_comm u x hH.adj_ux_del.symm).trans heq) ▸
      φ.mem_incidentColorSet_of_adj hH.adj_ux_del.symm)
  have hα_ne_γ : α ≠ γ := fun heq ↦ by
    have hlink_ab := areKempeLinked_ab hc2 hab_adj hφ hα_ma ho_b
    have hlink_by : φ.AreKempeLinked o α b y := areKempeLinked_iff.mpr <|
      (kempeGraph_adj.mpr ⟨hH.adj_bu_del, Or.inr rfl⟩).reachable.trans
        (kempeGraph_adj.mpr ⟨huy_ab, Or.inl huy_col⟩).reachable
    exact (hφ.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hab hlink_ab
      (Or.inr hα_ma) (Or.inl ho_b) hay.symm hby.symm
      (Or.inr (heq.symm ▸ (hmy ▸ Set.mem_singleton γ)))).2 hlink_by.symm
  exact ⟨hα_ma, hβ_ma, hγ_ma, ho_ne_α, hβ_ne_o.symm, hγ_ne_o.symm, hα_ne_β, hβ_ne_τ, hα_ne_γ⟩

end DegreeForcingAndSymmetryShift
end Papers.arxiv_2103_05171
