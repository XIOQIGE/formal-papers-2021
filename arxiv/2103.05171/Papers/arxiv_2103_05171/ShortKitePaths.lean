module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yan Cao, Guantao Chen, and Songling Shan,
"An improvement to the vertex-splitting conjecture", arXiv:2103.05171 (v1),
https://arxiv.org/abs/2103.05171. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2103_05171.ShortKiteClaims

/-!
# Kempe Subchains, Path Ordering, and Short-Kite Endpoint Claims

Walk-level formalization of Kempe chains and subchains `P_x(α, β, φ)`, the path-ordering relation
"`P` meets `u` before `v`", and the explicit path-endpoint and edge-membership claims in Section 4
of Yan Cao, Guantao Chen, and Songling Shan, *An improvement to the vertex-splitting conjecture*
(`arXiv:2103.05171v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_05171.IsKempeSubchainFrom`,
  `Papers.arxiv_2103_05171.IsKempeSubchainFrom.endpoint_eq_and_heq`,
  `Papers.arxiv_2103_05171.exists_isKempeSubchainFrom_of_xor`: `(α, β)`-chains / subchains
  `P_x(α, β, φ)` starting at `x` and ending at a distinct vertex missing exactly one of `α` and
  `β`, together with existence and uniqueness when `x` is an endvertex.
- `Papers.arxiv_2103_05171.WalkMeetsBefore`,
  `Papers.arxiv_2103_05171.walkMeetsBefore_iff_mem_takeUntil`: the path-ordering relation "`p`
  meets `u` before `v`" (`u` lies strictly between the start of `p` and `v`).
- `Papers.arxiv_2103_05171.IsMaximalWalkFrom`,
  `Papers.arxiv_2103_05171.IsMaximalWalkFrom.endpoint_eq_and_heq`: maximal simple paths starting
  at a degree-at-most-`1` vertex in a degree-at-most-`2` subgraph.
- `Papers.arxiv_2103_05171.exists_shortKite_kempeSubchain_trichotomy`: `4`-cycle symmetry
  reduction yielding the maximal `(o, γ)`-subchain `P_u(o, γ)` avoiding `s(u, x)` and classifying
  its endpoint as `x`, a vertex outside `{a, b, c, u, x, y}`, or `a` reached after passing `c'`.
- `Papers.arxiv_2103_05171.shortKite_kempeSubchain_mem_and_meetsBefore`: proof that the unique
  `(η, δ)`-chain `P_y(η, δ)` contains the edge `s(u, b)` and meets `u` before `b`.

## Source correspondence

Corresponds to `SplitVertex_030821.tex` (`arXiv:2103.05171v1`):
- Section 4, Kempe subchain and path-order definitions (lines 633--640):
  `IsKempeSubchainFrom`, `IsKempeSubchainFrom.endpoint_eq_and_heq`,
  `exists_isKempeSubchainFrom_of_xor`, `WalkMeetsBefore`, `walkMeetsBefore_iff_mem_takeUntil`.
- Section 4, Claim 2 (``, lines 719--730):
  `IsMaximalWalkFrom`, `exists_shortKite_kempeSubchain_trichotomy`.
- Section 4, Claim 3 (``, lines 799--806):
  `shortKite_kempeSubchain_mem_and_meetsBefore`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2103_05171
open SimpleGraph SimpleGraph.EdgeLabeling

/-! ### Kempe subchains `P_x(α, β, φ)`, maximal degree-`≤ 2` paths, and `WalkMeetsBefore` -/

section KempeSubchainsAndOrder
variable {V K : Type*}

private lemma mem_support_append_iff {H : SimpleGraph V} {x y z w : V}
    (p : H.Walk x y) (q : H.Walk y z) :
    w ∈ (p.append q).support ↔ w ∈ p.support ∨ w ∈ q.support := by
  cases q with
  | nil =>
    rw [Walk.append_nil]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hw ↦ (by simpa using hw : w = y) ▸ p.end_mem_support⟩
  | cons _ r =>
    simp only [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      List.mem_cons]
    exact ⟨fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr),
      fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun h'' ↦ Or.inl (h'' ▸ p.end_mem_support)) Or.inr⟩

/-- `IsKempeSubchainFrom φ α β x z p` expresses that `p : (φ.kempeGraph α β).Walk x z` is a simple
`(α, β)`-path starting at `x` and ending at a distinct vertex `z ≠ x` missing exactly one of `α`
and `β` (`P_x(α, β, φ)` in Section 4). -/
def IsKempeSubchainFrom {H : SimpleGraph V} (φ : H.EdgeLabeling K) (α β : K) (x z : V)
    (p : (φ.kempeGraph α β).Walk x z) : Prop :=
  p.IsPath ∧ x ≠ z ∧ Xor (α ∈ φ.missingColorSet z) (β ∈ φ.missingColorSet z)

lemma isKempeSubchainFrom_def {H : SimpleGraph V} (φ : H.EdgeLabeling K) (α β : K) (x z : V)
    (p : (φ.kempeGraph α β).Walk x z) :
    IsKempeSubchainFrom φ α β x z p =
      (p.IsPath ∧ x ≠ z ∧ Xor (α ∈ φ.missingColorSet z) (β ∈ φ.missingColorSet z)) := by rfl

@[simp, grind =]
theorem isKempeSubchainFrom_iff {H : SimpleGraph V} {φ : H.EdgeLabeling K} {α β : K} {x z : V}
    {p : (φ.kempeGraph α β).Walk x z} :
    IsKempeSubchainFrom φ α β x z p ↔
      p.IsPath ∧ x ≠ z ∧ Xor (α ∈ φ.missingColorSet z) (β ∈ φ.missingColorSet z) := by rfl

/-- `WalkMeetsBefore p u v` expresses that `u` and `v` are distinct vertices on `p : H.Walk x z`
such that `u` lies on the prefix of `p` from `x` to `v` ("`p` meets `u` before `v`"). -/
def WalkMeetsBefore {H : SimpleGraph V} {x z : V} (p : H.Walk x z) (u v : V) : Prop :=
  u ≠ v ∧ ∃ (p₁ : H.Walk x u) (p₂ : H.Walk u v) (p₃ : H.Walk v z),
    p = (p₁.append p₂).append p₃

lemma walkMeetsBefore_def {H : SimpleGraph V} {x z : V} (p : H.Walk x z) (u v : V) :
    WalkMeetsBefore p u v =
      (u ≠ v ∧ ∃ (p₁ : H.Walk x u) (p₂ : H.Walk u v) (p₃ : H.Walk v z),
        p = (p₁.append p₂).append p₃) := by rfl

@[simp, grind =]
theorem walkMeetsBefore_iff {H : SimpleGraph V} {x z : V} {p : H.Walk x z} {u v : V} :
    WalkMeetsBefore p u v ↔
      u ≠ v ∧ ∃ (p₁ : H.Walk x u) (p₂ : H.Walk u v) (p₃ : H.Walk v z),
        p = (p₁.append p₂).append p₃ := by rfl

/-- If `WalkMeetsBefore p u v`, then `u ∈ p.support`. -/
theorem WalkMeetsBefore.mem_support_left {H : SimpleGraph V} {x z u v : V} {p : H.Walk x z}
    (h : WalkMeetsBefore p u v) : u ∈ p.support := by
  obtain ⟨_, p₁, p₂, p₃, rfl⟩ := h
  exact (mem_support_append_iff _ _).mpr
    (Or.inl ((mem_support_append_iff _ _).mpr (Or.inl p₁.end_mem_support)))

/-- If `WalkMeetsBefore p u v`, then `v ∈ p.support`. -/
theorem WalkMeetsBefore.mem_support_right {H : SimpleGraph V} {x z u v : V} {p : H.Walk x z}
    (h : WalkMeetsBefore p u v) : v ∈ p.support := by
  obtain ⟨_, p₁, p₂, p₃, rfl⟩ := h
  exact (mem_support_append_iff _ _).mpr (Or.inr p₃.start_mem_support)

private lemma takeUntil_append_eq {H : SimpleGraph V} [DecidableEq V] {x v z : V}
    (q : H.Walk x v) (r : H.Walk v z) (hp : (q.append r).IsPath)
    (hv : v ∈ (q.append r).support) : (q.append r).takeUntil v hv = q := by
  revert r
  induction q with
  | nil => intro r _ _; simp
  | @cons a b c hab q' ih =>
    intro r hp hv
    have hp' : (q'.append r).IsPath := by simpa [Walk.cons_append] using hp.of_cons
    have hanodup : a ∉ (q'.append r).support := by
      have hn := hp.support_nodup; rw [Walk.cons_append, Walk.support_cons] at hn
      exact (List.nodup_cons.mp hn).1
    have hac : a ≠ c := fun heq ↦ hanodup (heq.symm ▸ (mem_support_append_iff _ _).mpr
      (Or.inr r.start_mem_support))
    have hc' : c ∈ (q'.append r).support := (mem_support_append_iff _ _).mpr
      (Or.inr r.start_mem_support)
    change (Walk.cons hab (q'.append r)).takeUntil c hv = Walk.cons hab q'
    rw [Walk.takeUntil_cons hc' hac]
    exact congrArg (Walk.cons hab) (ih r hp' hc')

/-- On a simple path `p` containing `v`, `WalkMeetsBefore p u v` holds if and only if `u ≠ v` and
`u` belongs to `(p.takeUntil v hv).support`. -/
theorem walkMeetsBefore_iff_mem_takeUntil {H : SimpleGraph V} [DecidableEq V] {x z u v : V}
    {p : H.Walk x z} (hp : p.IsPath) (hv : v ∈ p.support) :
    WalkMeetsBefore p u v ↔ u ≠ v ∧ u ∈ (p.takeUntil v hv).support := by
  refine ⟨fun ⟨hne, p₁, p₂, p₃, heq⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hu⟩ ↦ ⟨hne, ?_⟩⟩
  · subst heq
    rw [takeUntil_append_eq (p₁.append p₂) p₃ hp hv]
    exact (mem_support_append_iff _ _).mpr (Or.inl p₁.end_mem_support)
  · refine ⟨(p.takeUntil v hv).takeUntil u hu, (p.takeUntil v hv).dropUntil u hu,
      p.dropUntil v hv, ?_⟩
    rw [Walk.take_spec, Walk.take_spec]

/-- `IsMaximalWalkFrom H u z p` expresses that `p : H.Walk u z` is a nontrivial simple path
(`u ≠ z`) whose endpoint `z` has no neighbor in `H` outside `p.support`. -/
def IsMaximalWalkFrom (H : SimpleGraph V) (u z : V) (p : H.Walk u z) : Prop :=
  p.IsPath ∧ u ≠ z ∧ ∀ w, H.Adj z w → w ∈ p.support

lemma isMaximalWalkFrom_def (H : SimpleGraph V) (u z : V) (p : H.Walk u z) :
    IsMaximalWalkFrom H u z p = (p.IsPath ∧ u ≠ z ∧ ∀ w, H.Adj z w → w ∈ p.support) := by rfl

@[simp, grind =]
theorem isMaximalWalkFrom_iff {H : SimpleGraph V} {u z : V} {p : H.Walk u z} :
    IsMaximalWalkFrom H u z p ↔ p.IsPath ∧ u ≠ z ∧ ∀ w, H.Adj z w → w ∈ p.support := by rfl

private lemma exists_two_adj_mem_support_of_internal {H : SimpleGraph V} :
    ∀ {u z w : V} (p : H.Walk u z), p.IsPath → w ∈ p.support → w ≠ u → w ≠ z →
      ∃ a b, a ∈ p.support ∧ b ∈ p.support ∧ a ≠ b ∧ H.Adj w a ∧ H.Adj w b
  | _, _, _, .nil, _, hw, hwu, _ => False.elim (hwu (by simpa using hw))
  | u, z, w, @Walk.cons _ _ _ v _ huv q, hp, hw, hwu, hwz => by
    have hnod := List.nodup_cons.mp hp.support_nodup
    by_cases hwv : w = v
    · subst hwv
      cases q with
      | nil => exact False.elim (hwz rfl)
      | @cons _ t _ hvt q' =>
        have hut : u ≠ t := fun h ↦ hnod.1 (by
          rw [Walk.support_cons, h]; exact List.mem_cons_of_mem w q'.start_mem_support)
        exact ⟨u, t, by simp,
          List.mem_cons_of_mem u (List.mem_cons_of_mem w q'.start_mem_support),
          hut, huv.symm, hvt⟩
    · rw [Walk.support_cons, List.mem_cons] at hw
      obtain ⟨a, b, ha, hb, hab, hwa, hwb⟩ := exists_two_adj_mem_support_of_internal q hp.of_cons
        (hw.resolve_left hwu) hwv hwz
      exact ⟨a, b, List.mem_cons_of_mem u ha, List.mem_cons_of_mem u hb, hab, hwa, hwb⟩

private lemma IsMaximalWalkFrom.adj_end_unique {H : SimpleGraph V}
    (hdeg2 : ∀ v w₁ w₂ w₃, H.Adj v w₁ → H.Adj v w₂ → H.Adj v w₃ →
      w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {u z : V} {p : H.Walk u z} (hp : IsMaximalWalkFrom H u z p)
    (hu : ∀ w₁ w₂, H.Adj u w₁ → H.Adj u w₂ → w₁ = w₂) :
    (∃ v, H.Adj z v ∧ v ∈ p.support) ∧ ∀ w₁ w₂, H.Adj z w₁ → H.Adj z w₂ → w₁ = w₂ := by
  obtain ⟨hpath, huz, hmax⟩ := hp
  have hrev_path : p.reverse.IsPath := hpath.reverse
  generalize hr : p.reverse = r at hrev_path
  cases r with
  | nil => exact False.elim (huz rfl)
  | @cons _ v _ hzv q =>
    have hmem_iff : ∀ x, x ∈ p.support ↔ x = z ∨ x ∈ q.support := fun x ↦ by
      rw [← List.mem_reverse, ← Walk.support_reverse, hr, Walk.support_cons, List.mem_cons]
    have hnod := List.nodup_cons.mp hrev_path.support_nodup
    have hall_eq_v : ∀ w, H.Adj z w → w = v := fun w hzw ↦ by
      by_contra hwv
      have hwq : w ∈ q.support :=
        ((hmem_iff w).mp (hmax w hzw)).resolve_left (H.ne_of_adj hzw).symm
      by_cases hwu : w = u
      · subst hwu
        have hqr : q.reverse.IsPath := hrev_path.of_cons.reverse
        generalize hqr_eq : q.reverse = qr at hqr
        cases qr with
        | nil => exact hwv rfl
        | @cons _ u₁ _ huu₁ qr' =>
          have hu₁z : u₁ = z := hu u₁ z huu₁ hzw.symm
          subst hu₁z
          have hz_in_qr : u₁ ∈ (Walk.cons huu₁ qr').support :=
            List.mem_cons_of_mem w qr'.start_mem_support
          rw [← hqr_eq, Walk.support_reverse, List.mem_reverse] at hz_in_qr
          exact hnod.1 hz_in_qr
      · obtain ⟨a, b, ha, hb, hab, hwa, hwb⟩ :=
          exists_two_adj_mem_support_of_internal q hrev_path.of_cons hwq hwv hwu
        have hza : z ≠ a := fun h ↦ hnod.1 (h ▸ ha)
        have hzb : z ≠ b := fun h ↦ hnod.1 (h ▸ hb)
        rcases hdeg2 w z a b hzw.symm hwa hwb with h | h | h
        exacts [hza h, hzb h, hab h]
    exact ⟨⟨v, hzv, (hmem_iff v).mpr (Or.inr q.start_mem_support)⟩,
      fun w₁ w₂ h₁ h₂ ↦ (hall_eq_v w₁ h₁).trans (hall_eq_v w₂ h₂).symm⟩

private lemma endpoint_eq_and_heq_aux {H : SimpleGraph V}
    (hdeg2 : ∀ v w₁ w₂ w₃, H.Adj v w₁ → H.Adj v w₂ → H.Adj v w₃ →
      w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {z₁ z₂ : V}
    (hz₁ : ∀ w₁ w₂, H.Adj z₁ w₁ → H.Adj z₁ w₂ → w₁ = w₂)
    (hz₂ : ∀ w₁ w₂, H.Adj z₂ w₁ → H.Adj z₂ w₂ → w₁ = w₂) :
    ∀ {u r : V} (p₁ : H.Walk u z₁) (p₂ : H.Walk u z₂),
      p₁.IsPath → p₂.IsPath → H.Adj u r → r ∉ p₁.support → r ∉ p₂.support →
      z₁ = z₂ ∧ HEq p₁ p₂
  | _, _, .nil, .nil, _, _, _, _, _ => ⟨rfl, HEq.rfl⟩
  | u, r, .nil, @Walk.cons _ _ _ v _ h₂ q₂, _, _, hr, _, hrq => False.elim <| hrq <| by
    have hvr := hz₁ v r h₂ hr; subst hvr
    rw [Walk.support_cons]; exact List.mem_cons_of_mem u q₂.start_mem_support
  | u, r, @Walk.cons _ _ _ v _ h₁ q₁, .nil, _, _, hr, hrp, _ => False.elim <| hrp <| by
    have hvr := hz₂ v r h₁ hr; subst hvr
    rw [Walk.support_cons]; exact List.mem_cons_of_mem u q₁.start_mem_support
  | u, r, @Walk.cons _ _ _ v₁ _ h₁ q₁, @Walk.cons _ _ _ v₂ _ h₂ q₂, hp₁, hp₂, hr, hr₁, hr₂ => by
    have hv₁r : r ≠ v₁ := fun h ↦ hr₁ (by
      rw [Walk.support_cons, h]; exact List.mem_cons_of_mem u q₁.start_mem_support)
    have hv₂r : r ≠ v₂ := fun h ↦ hr₂ (by
      rw [Walk.support_cons, h]; exact List.mem_cons_of_mem u q₂.start_mem_support)
    have hv : v₁ = v₂ := (hdeg2 u r v₁ v₂ hr h₁ h₂).elim (fun h ↦ False.elim (hv₁r h))
      (fun h ↦ h.elim (fun h ↦ False.elim (hv₂r h)) id)
    subst hv
    obtain ⟨hz, hq⟩ := endpoint_eq_and_heq_aux hdeg2 hz₁ hz₂ q₁ q₂ hp₁.of_cons hp₂.of_cons
      h₁.symm (List.nodup_cons.mp hp₁.support_nodup).1 (List.nodup_cons.mp hp₂.support_nodup).1
    subst hz; cases eq_of_heq hq; exact ⟨rfl, HEq.rfl⟩

private lemma endpoint_eq_and_heq_of_adj_unique {H : SimpleGraph V}
    (hdeg2 : ∀ v w₁ w₂ w₃, H.Adj v w₁ → H.Adj v w₂ → H.Adj v w₃ →
      w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {u z₁ z₂ : V} {p₁ : H.Walk u z₁} {p₂ : H.Walk u z₂}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (huz₁ : u ≠ z₁) (huz₂ : u ≠ z₂)
    (hu : ∀ w₁ w₂, H.Adj u w₁ → H.Adj u w₂ → w₁ = w₂)
    (hz₁ : ∀ w₁ w₂, H.Adj z₁ w₁ → H.Adj z₁ w₂ → w₁ = w₂)
    (hz₂ : ∀ w₁ w₂, H.Adj z₂ w₁ → H.Adj z₂ w₂ → w₁ = w₂) :
    z₁ = z₂ ∧ HEq p₁ p₂ := by
  cases p₁ with
  | nil => exact False.elim (huz₁ rfl)
  | @cons _ v₁ _ h₁ q₁ =>
    cases p₂ with
    | nil => exact False.elim (huz₂ rfl)
    | @cons _ v₂ _ h₂ q₂ =>
      have hv := hu v₁ v₂ h₁ h₂; subst hv
      obtain ⟨hz, hq⟩ := endpoint_eq_and_heq_aux hdeg2 hz₁ hz₂ q₁ q₂ hp₁.of_cons hp₂.of_cons
        h₁.symm (List.nodup_cons.mp hp₁.support_nodup).1 (List.nodup_cons.mp hp₂.support_nodup).1
      subst hz; cases eq_of_heq hq; exact ⟨rfl, HEq.rfl⟩

/-- Uniqueness of `IsMaximalWalkFrom` on a graph of maximum degree at most `2` when the starting
vertex `u` has degree at most `1`. -/
theorem IsMaximalWalkFrom.endpoint_eq_and_heq {H : SimpleGraph V}
    (hdeg2 : ∀ v w₁ w₂ w₃, H.Adj v w₁ → H.Adj v w₂ → H.Adj v w₃ →
      w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {u z₁ z₂ : V} {p₁ : H.Walk u z₁} {p₂ : H.Walk u z₂}
    (hp₁ : IsMaximalWalkFrom H u z₁ p₁) (hp₂ : IsMaximalWalkFrom H u z₂ p₂)
    (hu : ∀ w₁ w₂, H.Adj u w₁ → H.Adj u w₂ → w₁ = w₂) :
    z₁ = z₂ ∧ HEq p₁ p₂ :=
  endpoint_eq_and_heq_of_adj_unique hdeg2 hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hu
    (hp₁.adj_end_unique hdeg2 hu).2 (hp₂.adj_end_unique hdeg2 hu).2

/-- **Uniqueness of `P_x(α, β, φ)` at an endvertex.** If `φ` is a proper edge coloring and `x`
misses `α` or `β`, then `IsKempeSubchainFrom φ α β x z p` uniquely determines both the endpoint `z`
and the walk `p`. -/
theorem IsKempeSubchainFrom.endpoint_eq_and_heq {H : SimpleGraph V} {φ : H.EdgeLabeling K}
    (hφ : H.IsProperEdgeColoring φ) {α β : K} {x z₁ z₂ : V}
    (hx : α ∈ φ.missingColorSet x ∨ β ∈ φ.missingColorSet x)
    {p₁ : (φ.kempeGraph α β).Walk x z₁} {p₂ : (φ.kempeGraph α β).Walk x z₂}
    (hp₁ : IsKempeSubchainFrom φ α β x z₁ p₁) (hp₂ : IsKempeSubchainFrom φ α β x z₂ p₂) :
    z₁ = z₂ ∧ HEq p₁ p₂ :=
  endpoint_eq_and_heq_of_adj_unique
    (fun _ _ _ _ ↦ hφ.kempeGraph_adj_three_eq) hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1
    (fun _ _ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_or hx)
    (fun _ _ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_or
      (hp₁.2.2.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)))
    (fun _ _ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_or
      (hp₂.2.2.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)))

private lemma extend_isPath_to_maximal {H : SimpleGraph V} {u : V} :
    ∀ (f : Fintype V) (k : ℕ) {y : V} (p : H.Walk u y),
      p.IsPath → f.card - p.support.length ≤ k →
      ∃ (z : V) (q : H.Walk y z),
        (p.append q).IsPath ∧ ∀ w, H.Adj z w → w ∈ (p.append q).support
  | f, 0, y, p, hp, hk => by
    refine ⟨y, .nil, by simpa using hp, fun w hyw ↦ ?_⟩
    rw [Walk.append_nil]
    by_contra hnot
    have hnd : (w :: p.support).Nodup := List.nodup_cons.mpr ⟨hnot, hp.support_nodup⟩
    have hle : p.support.length + 1 ≤ f.card := by
      let _ := f; simpa using hnd.length_le_card
    omega
  | f, k + 1, y, p, hp, hk => by
    classical
    let _ := f
    by_cases hex : ∃ w, H.Adj y w ∧ w ∉ p.support
    · obtain ⟨w, hyw, hw_not⟩ := hex
      let p' : H.Walk u w := p.append (Walk.cons hyw .nil)
      have hsup' : p'.support = p.support ++ [w] := by simp [p', Walk.support_append]
      have hp' : p'.IsPath := Walk.IsPath.mk' <| by
        rw [hsup', List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton w, fun a ha b hb heq ↦ hw_not ?_⟩
        rw [List.mem_singleton.mp hb] at heq; exact heq ▸ ha
      have hlen_le : p.support.length + 1 ≤ f.card := by
        simpa [hsup'] using hp'.support_nodup.length_le_card
      have hk' : f.card - p'.support.length ≤ k := by
        rw [hsup', List.length_append, List.length_singleton]; omega
      obtain ⟨z, q, hpq, hmax⟩ := extend_isPath_to_maximal f k p' hp' hk'
      have heq_walk : p'.append q = p.append (Walk.cons hyw q) := by
        dsimp [p']; rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      rw [heq_walk] at hpq hmax
      exact ⟨z, Walk.cons hyw q, hpq, hmax⟩
    · push Not at hex
      exact ⟨y, .nil, by simpa using hp, fun w hyw ↦ by simpa using hex w hyw⟩

private lemma exists_isMaximalWalkFrom_extending [Finite V] {H : SimpleGraph V} {u y : V}
    (huy : u ≠ y) (p₀ : H.Walk u y) (hp₀ : p₀.IsPath) :
    ∃ (z : V) (q : H.Walk y z), IsMaximalWalkFrom H u z (p₀.append q) := by
  let f := Fintype.ofFinite V
  obtain ⟨z, q, hpq, hmax⟩ := extend_isPath_to_maximal f f.card p₀ hp₀ (Nat.sub_le _ _)
  have huz : u ≠ z := fun heq ↦ by
    subst heq
    have hlen0 : (p₀.append q).length = 0 := by
      cases h : p₀.append q with
      | nil => rfl
      | @cons _ w _ _ r =>
        have hnd := (h ▸ hpq : (Walk.cons _ r).IsPath).support_nodup
        exact False.elim ((List.nodup_cons.mp hnd).1 r.end_mem_support)
    rw [Walk.length_append] at hlen0
    cases p₀ with
    | nil => exact huy rfl
    | cons _ _ => simp at hlen0
  exact ⟨z, q, hpq, huz, hmax⟩

private lemma xor_missingColorSet_of_kempeGraph_adj_unique {H : SimpleGraph V}
    {φ : H.EdgeLabeling K} {α β : K} (hαβ : α ≠ β) {z v : V} (hzv : (φ.kempeGraph α β).Adj z v)
    (huniq : ∀ w₁ w₂, (φ.kempeGraph α β).Adj z w₁ → (φ.kempeGraph α β).Adj z w₂ → w₁ = w₂) :
    Xor (α ∈ φ.missingColorSet z) (β ∈ φ.missingColorSet z) := by
  obtain ⟨hadj, hcol⟩ := kempeGraph_adj.mp hzv
  rcases hcol with hα | hβ
  · refine Or.inr ⟨?_, fun hαm ↦ mem_missingColorSet_iff.mp hαm
      (hα ▸ φ.mem_incidentColorSet_of_adj hadj)⟩
    by_contra hβn
    obtain ⟨w, hzw, hwcol⟩ := mem_incidentColorSet_iff.mp (Classical.not_not.mp hβn)
    have hwv : w = v := huniq w v (kempeGraph_adj.mpr ⟨hzw, Or.inr hwcol⟩) hzv
    subst hwv; exact hαβ (hα.symm.trans hwcol)
  · refine Or.inl ⟨?_, fun hβm ↦ mem_missingColorSet_iff.mp hβm
      (hβ ▸ φ.mem_incidentColorSet_of_adj hadj)⟩
    by_contra hαn
    obtain ⟨w, hzw, hwcol⟩ := mem_incidentColorSet_iff.mp (Classical.not_not.mp hαn)
    have hwv : w = v := huniq w v (kempeGraph_adj.mpr ⟨hzw, Or.inl hwcol⟩) hzv
    subst hwv; exact hαβ (hwcol.symm.trans hβ)

/-- **Existence of `P_x(α, β, φ)` at an endvertex.** On a finite graph `H`, if `φ` is a proper edge
coloring and `x` misses `α` or `β` (but not both), then there exists an `(α, β)`-subchain
`IsKempeSubchainFrom φ α β x z p` starting at `x`. -/
theorem exists_isKempeSubchainFrom_of_xor [Finite V] {H : SimpleGraph V} {φ : H.EdgeLabeling K}
    (hφ : H.IsProperEdgeColoring φ) {α β : K} {x : V}
    (hx : Xor (α ∈ φ.missingColorSet x) (β ∈ φ.missingColorSet x)) :
    ∃ (z : V) (p : (φ.kempeGraph α β).Walk x z), IsKempeSubchainFrom φ α β x z p := by
  have hαβ : α ≠ β := fun heq ↦ hx.elim (fun h ↦ h.2 (heq ▸ h.1)) (fun h ↦ h.2 (heq.symm ▸ h.1))
  have hex_nb : ∃ y, (φ.kempeGraph α β).Adj x y := by
    rcases hx with ⟨_, hβn⟩ | ⟨_, hαn⟩
    · obtain ⟨y, hxy, hc⟩ := mem_incidentColorSet_iff.mp (Classical.not_not.mp hβn)
      exact ⟨y, kempeGraph_adj.mpr ⟨hxy, Or.inr hc⟩⟩
    · obtain ⟨y, hxy, hc⟩ := mem_incidentColorSet_iff.mp (Classical.not_not.mp hαn)
      exact ⟨y, kempeGraph_adj.mpr ⟨hxy, Or.inl hc⟩⟩
  obtain ⟨y, hxy⟩ := hex_nb
  have hne : x ≠ y := (φ.kempeGraph α β).ne_of_adj hxy
  have hp₀ : (Walk.cons hxy .nil).IsPath := Walk.IsPath.cons .nil (by simp [hne])
  obtain ⟨z, q, hp_max⟩ := exists_isMaximalWalkFrom_extending hne (Walk.cons hxy .nil) hp₀
  obtain ⟨⟨v, hzv, _⟩, hz_uniq⟩ := hp_max.adj_end_unique (fun _ _ _ _ ↦ hφ.kempeGraph_adj_three_eq)
    (fun _ _ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_or
      (hx.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)))
  exact ⟨z, (Walk.cons hxy .nil).append q, hp_max.1, hp_max.2.1,
    xor_missingColorSet_of_kempeGraph_adj_unique hαβ hzv hz_uniq⟩

private def liftWalkOfAdjImp {H₁ H₂ : SimpleGraph V} :
    ∀ {u v : V} (p : H₁.Walk u v),
      (∀ {x y : V}, x ∈ p.support → y ∈ p.support → H₁.Adj x y → H₂.Adj x y) → H₂.Walk u v
  | _, _, .nil, _ => .nil
  | x, _, @Walk.cons _ _ _ y _ hxy q, himp =>
    Walk.cons (himp (by simp) (by simp [q.start_mem_support]) hxy)
      (liftWalkOfAdjImp q fun hx hy ha ↦
        himp (List.mem_cons_of_mem x hx) (List.mem_cons_of_mem x hy) ha)

private lemma support_liftWalkOfAdjImp {H₁ H₂ : SimpleGraph V} {u v : V} (p : H₁.Walk u v)
    (himp : ∀ {x y : V}, x ∈ p.support → y ∈ p.support → H₁.Adj x y → H₂.Adj x y) :
    (liftWalkOfAdjImp p himp).support = p.support := by
  induction p with
  | nil => rfl
  | @cons x y z hxy q ih =>
    dsimp [liftWalkOfAdjImp]
    exact congrArg (x :: ·)
      (ih fun hx hy ha ↦ himp (List.mem_cons_of_mem x hx) (List.mem_cons_of_mem x hy) ha)

end KempeSubchainsAndOrder

/-! ### Walk-level short-kite subchain endpoint and edge-order claims -/

section ShortKiteSubchainClaims
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Walk-level four-cycle symmetry and `P_u(o, γ)` endpoint trichotomy (Section 4, Claim 2).**
Under the hypotheses of Case 1 of the short-kite adjacency lemma, after at most one `(b, c)`
4-cycle symmetry swap to `(b', c') ∈ {(b, c), (c, b)}`, the maximal `(o, γ)`-subchain `p` starting
at `u` in `K' = (φ'.kempeGraph o γ).deleteEdges {s(u, x)}` avoids `b'` (`¬ K'.Reachable u b'`) and
either:
1. ends at `x`,
2. ends at a vertex `z ∉ {a, b, c, u, x, y}` missing `o` or `γ` (exclusively), or
3. ends at `a` after passing through `c'` (`WalkMeetsBefore p c' a`). -/
theorem exists_shortKite_kempeSubchain_trichotomy (hc2 : G.IsClassTwo) {a b c u x y : V}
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
      (hux' : (G.deleteEdges {s(a, b')}).Adj u x) (huy' : (G.deleteEdges {s(a, b')}).Adj u y)
      (z : V) (p : ((φ'.kempeGraph o (φ'.get u x hux')).deleteEdges {s(u, x)}).Walk u z),
      ((b' = b ∧ c' = c) ∨ (b' = c ∧ c' = b)) ∧
      (G.deleteEdges {s(a, b')}).IsProperEdgeColoring φ' ∧
      φ'.IsKiersteadPath G s(a, b') [a, b', u, x] ∧
      φ'.IsKiersteadPath G s(a, b') [b', a, c', u, y] ∧
      φ'.missingColorSet x ∪ φ'.missingColorSet y ⊆ φ'.missingColorSet a ∪ φ'.missingColorSet b' ∧
      φ'.missingColorSet b' = {o} ∧ φ'.missingColorSet c' = ∅ ∧ φ'.missingColorSet u = ∅ ∧
      φ'.missingColorSet x = {η} ∧ φ'.missingColorSet y = {η} ∧ φ'.get u y huy' = o ∧
      ¬ ((φ'.kempeGraph o (φ'.get u x hux')).deleteEdges {s(u, x)}).Reachable u b' ∧
      IsMaximalWalkFrom ((φ'.kempeGraph o (φ'.get u x hux')).deleteEdges {s(u, x)}) u z p ∧
      (z = x ∨
        (z ∉ ({a, b, c, u, x, y} : Set V) ∧
          Xor (o ∈ φ'.missingColorSet z) (φ'.get u x hux' ∈ φ'.missingColorSet z)) ∨
        (z = a ∧ c' ∈ p.support ∧ WalkMeetsBefore p c' a)) := by
  obtain ⟨b', c', hH', φ', hux', huy', hbc_cases, hφ', hK', hKstar', hsub', hmb', hmc', hmu', hmx',
      hmy', huy'_col, hnot_reach⟩ :=
    exists_shortKite_not_reachable_kempeGraph_deleteEdges hH hφ hK hKstar hsub
      hmb hmc hmu hmx hmy huy_col
  obtain ⟨_, hac', hau, _, _, _, _, _, _, hcu', hcx', _, hux, huy, hxy⟩ := hH'.ne_six
  obtain ⟨_, hγ_ma', _, _, ho_ne_γ, ho_ne_η, _, hγ_ne_η, _⟩ :=
    shortKite_colors_props hc2 hH' hφ' hK' hsub' hmb' hmx' hmy' huy'_col
  set γ := φ'.get u x hux'
  let K' := (φ'.kempeGraph o γ).deleteEdges {s(u, x)}
  have huy_K' : K'.Adj u y := deleteEdges_adj.mpr
    ⟨kempeGraph_adj.mpr ⟨huy', Or.inl huy'_col⟩, fun heq ↦
      (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq)).elim (fun h ↦ hxy h.2.symm)
        (fun h ↦ huy h.2.symm)⟩
  have hu_uniq : ∀ w₁ w₂, K'.Adj u w₁ → K'.Adj u w₂ → w₁ = w₂ := fun w₁ w₂ h₁ h₂ ↦ by
    have hw₁x : w₁ ≠ x := fun h ↦ (deleteEdges_adj.mp h₁).2 (h ▸ Set.mem_singleton _)
    have hw₂x : w₂ ≠ x := fun h ↦ (deleteEdges_adj.mp h₂).2 (h ▸ Set.mem_singleton _)
    rcases hφ'.kempeGraph_adj_three_eq (kempeGraph_adj.mpr ⟨hux', Or.inr rfl⟩)
        (deleteEdges_adj.mp h₁).1 (deleteEdges_adj.mp h₂).1 with h | h | h
    exacts [False.elim (hw₁x h.symm), False.elim (hw₂x h.symm), h]
  have hp₀ : (Walk.cons huy_K' .nil).IsPath := Walk.IsPath.cons .nil (by simp [huy])
  obtain ⟨z, q, hp_max⟩ := exists_isMaximalWalkFrom_extending huy (Walk.cons huy_K' .nil) hp₀
  let p : K'.Walk u z := (Walk.cons huy_K' .nil).append q
  refine ⟨b', c', hH', φ', hux', huy', z, p, hbc_cases, hφ', hK', hKstar', hsub', hmb', hmc', hmu',
    hmx', hmy', huy'_col, hnot_reach, hp_max, ?_⟩
  by_cases hzx : z = x
  · exact Or.inl hzx
  · obtain ⟨⟨v, hzv_K', _⟩, hz_uniq_K'⟩ := hp_max.adj_end_unique
      (fun _ _ _ _ h₁ h₂ h₃ ↦ hφ'.kempeGraph_adj_three_eq (deleteEdges_adj.mp h₁).1
        (deleteEdges_adj.mp h₂).1 (deleteEdges_adj.mp h₃).1) hu_uniq
    have hzu : z ≠ u := hp_max.2.1.symm
    have hz_ne_ux : ∀ w, s(z, w) ≠ s(u, x) := fun w heq ↦
      (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left z w)).elim hzu hzx
    have hxor_z : Xor (o ∈ φ'.missingColorSet z) (γ ∈ φ'.missingColorSet z) :=
      xor_missingColorSet_of_kempeGraph_adj_unique ho_ne_γ (deleteEdges_adj.mp hzv_K').1
        fun w₁ w₂ h₁ h₂ ↦ hz_uniq_K' w₁ w₂
          (deleteEdges_adj.mpr ⟨h₁, hz_ne_ux w₁⟩) (deleteEdges_adj.mpr ⟨h₂, hz_ne_ux w₂⟩)
    by_cases hza : z = a
    · subst z
      obtain ⟨_, _, _, _, _, _, ⟨hac'_d, hmac'⟩, _, _⟩ := isKiersteadPath_quint_iff.mp hKstar'
      have hac'_col : φ'.get a c' hac'_d = o := Set.mem_singleton_iff.mp (hmb' ▸ hmac')
      have hac'_K' : K'.Adj c' a := deleteEdges_adj.mpr
        ⟨kempeGraph_adj.mpr
          ⟨hac'_d.symm, Or.inl ((EdgeLabeling.get_comm a c' hac'_d.symm).trans hac'_col)⟩,
          fun heq ↦ (Sym2.mem_iff.mp ((Set.mem_singleton_iff.mp heq) ▸ Sym2.mem_mk_left c' a)).elim
            hcu' hcx'⟩
      have hp_rev : p.reverse.IsPath := hp_max.1.reverse
      generalize hr_eq : p.reverse = r at hp_rev
      cases r with
      | nil => exact False.elim (hau.symm rfl)
      | @cons _ v₀ _ hav₀ r' =>
        have hv₀c' : v₀ = c' := hφ'.kempeGraph_adj_eq_of_mem_missingColorSet_right hγ_ma'
          (deleteEdges_adj.mp hav₀).1 (deleteEdges_adj.mp hac'_K'.symm).1
        subst hv₀c'
        have hp_decomp : p = (r'.reverse.append (Walk.cons hav₀.symm .nil)).append .nil := by
          calc p = p.reverse.reverse := p.reverse_reverse.symm
            _ = (Walk.cons hav₀ r').reverse := congrArg Walk.reverse hr_eq
            _ = (r'.reverse.append (Walk.cons hav₀.symm .nil)).append .nil := by
              rw [Walk.reverse_cons, Walk.append_nil]
        have hmeets : WalkMeetsBefore p v₀ a :=
          ⟨hac'.symm, r'.reverse, Walk.cons hav₀.symm .nil, .nil, hp_decomp⟩
        exact Or.inr (Or.inr ⟨rfl, hmeets.mem_support_left, hmeets⟩)
    · refine Or.inr (Or.inl ⟨?_, hxor_z⟩)
      have hreach_uz : ((φ'.kempeGraph o γ).deleteEdges {s(u, x)}).Reachable u z := p.reachable
      have hzb' : z ≠ b' := fun h ↦ hnot_reach (h ▸ hreach_uz)
      have hzc' : z ≠ c' := fun h ↦ by subst h; simp [hmc', Xor] at hxor_z
      have hzy : z ≠ y := fun h ↦ by
        subst h
        rcases hxor_z with ⟨ho_y, _⟩ | ⟨hγ_y, _⟩
        · exact ho_ne_η (Set.mem_singleton_iff.mp (hmy' ▸ ho_y))
        · exact hγ_ne_η (Set.mem_singleton_iff.mp (hmy' ▸ hγ_y))
      rcases hbc_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hza, hzb', hzc', hzu, hzx, hzy]

/-- **Walk-level `s(u, b)`-membership and `WalkMeetsBefore` on `P_y(η, δ)` (Section 4, Claim 3).**
Under the hypotheses of Case 1 of the short-kite adjacency lemma, the `(η, δ)`-subchain `P_y(η, δ)`
starting at `y` exists, is unique, contains the edge `s(u, b)`, and meets `u` before `b`. -/
theorem shortKite_kempeSubchain_mem_and_meetsBefore (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) {o η : Fin G.maxDegree}
    (hmb : φ.missingColorSet b = {o}) (hmu : φ.missingColorSet u = ∅)
    (hmx : φ.missingColorSet x = {η}) (hmy : φ.missingColorSet y = {η})
    {hbu_ab : (G.deleteEdges {s(a, b)}).Adj b u} {huy_ab : (G.deleteEdges {s(a, b)}).Adj u y}
    (huy_col : φ.get u y huy_ab = o) (hδ_ma : φ.get b u hbu_ab ∈ φ.missingColorSet a)
    (hη_ma : η ∈ φ.missingColorSet a) (hη_ne_δ : η ≠ φ.get b u hbu_ab) :
    let δ := φ.get b u hbu_ab
    (∃ (z : V) (p : (φ.kempeGraph η δ).Walk y z),
      IsKempeSubchainFrom φ η δ y z p ∧ s(u, b) ∈ p.edges ∧ WalkMeetsBefore p u b) ∧
    ∀ {z : V} (p : (φ.kempeGraph η δ).Walk y z),
      IsKempeSubchainFrom φ η δ y z p → s(u, b) ∈ p.edges ∧ WalkMeetsBefore p u b := by
  classical
  have hau := hH.ne_six.2.2.1
  obtain ⟨_, _, _, _, _, _, hbu, _, hby, _, _, _, _, _, _⟩ := hH.ne_six
  have hbu_adj := (isShortKiteIn_iff.mp hH).2.2.1
  set δ := φ.get b u hbu_ab
  obtain ⟨_, _, hlink_uy, hnot_ua, hnot_ub, _, _⟩ :=
    shortKite_areKempeLinked_shiftUncoloredEdge_bu hc2 hH hφ hmb hmu hmx hmy
      huy_col hδ_ma hη_ma hη_ne_δ
  let φ' := shiftUncoloredEdge hbu_adj hau φ
  obtain ⟨p', hp'⟩ := (areKempeLinked_iff.mp hlink_uy.symm).exists_isPath
  have ha_not : a ∉ p'.support := fun ha ↦
    hnot_ua (hlink_uy.trans (areKempeLinked_iff.mpr (p'.takeUntil a ha).reachable))
  have hb_not : b ∉ p'.support := fun hb ↦
    hnot_ub (hlink_uy.trans (areKempeLinked_iff.mpr (p'.takeUntil b hb).reachable))
  have himp : ∀ {v w : V}, v ∈ p'.support → w ∈ p'.support →
      (φ'.kempeGraph δ η).Adj v w → (φ.kempeGraph η δ).Adj v w := fun {v w} hv hw hadj ↦ by
    obtain ⟨hvw_bu, hc⟩ := kempeGraph_adj.mp hadj
    have hne_ab : s(v, w) ≠ s(a, b) := fun heq ↦ ha_not <| by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [hv, hw]
    rw [shiftUncoloredEdge_get_of_ne hbu_adj hau φ hvw_bu hne_ab] at hc
    exact kempeGraph_adj.mpr ⟨deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hvw_bu).1, hne_ab⟩, hc.symm⟩
  let q₁ : (φ.kempeGraph η δ).Walk y u := liftWalkOfAdjImp p' himp
  have hq₁_sup : q₁.support = p'.support := support_liftWalkOfAdjImp p' himp
  have hq₁_path : q₁.IsPath := Walk.IsPath.mk' (hq₁_sup ▸ hp'.support_nodup)
  have hb_not_q₁ : b ∉ q₁.support := hq₁_sup ▸ hb_not
  have hub_K : (φ.kempeGraph η δ).Adj u b :=
    kempeGraph_adj.mpr ⟨hbu_ab.symm, Or.inr (EdgeLabeling.get_comm b u hbu_ab.symm)⟩
  let p₀ : (φ.kempeGraph η δ).Walk y b := q₁.append (Walk.cons hub_K .nil)
  have hp₀_path : p₀.IsPath := Walk.IsPath.mk' <| by
    have hsup : p₀.support = q₁.support ++ [b] := by simp [p₀, Walk.support_append]
    rw [hsup, List.nodup_append]
    refine ⟨hq₁_path.support_nodup, List.nodup_singleton b, fun v hv w hw heq ↦ hb_not_q₁ ?_⟩
    rw [List.mem_singleton.mp hw] at heq; exact heq ▸ hv
  obtain ⟨z, p₃, hp_max⟩ := exists_isMaximalWalkFrom_extending hby.symm p₀ hp₀_path
  let p : (φ.kempeGraph η δ).Walk y z := p₀.append p₃
  have hη_y : η ∈ φ.missingColorSet y := hmy ▸ Set.mem_singleton η
  obtain ⟨⟨v, hzv, _⟩, hz_uniq⟩ := hp_max.adj_end_unique
    (fun _ _ _ _ ↦ hφ.kempeGraph_adj_three_eq)
    (fun _ _ ↦ hφ.kempeGraph_adj_eq_of_mem_missingColorSet_left hη_y)
  have hp_sub : IsKempeSubchainFrom φ η δ y z p :=
    ⟨hp_max.1, hp_max.2.1, xor_missingColorSet_of_kempeGraph_adj_unique hη_ne_δ hzv hz_uniq⟩
  have hub_mem : s(u, b) ∈ p.edges := by simp [p, p₀, Walk.edges_append]
  have hmeets : WalkMeetsBefore p u b := ⟨hbu.symm, q₁, Walk.cons hub_K .nil, p₃, rfl⟩
  refine ⟨⟨z, p, hp_sub, hub_mem, hmeets⟩, fun {z'} p' hp'_sub ↦ ?_⟩
  obtain ⟨hz_eq, hp_heq⟩ := hp_sub.endpoint_eq_and_heq hφ (Or.inl hη_y) hp'_sub
  subst hz_eq; cases eq_of_heq hp_heq
  exact ⟨hub_mem, hmeets⟩

end ShortKiteSubchainClaims
end Papers.arxiv_2103_05171
