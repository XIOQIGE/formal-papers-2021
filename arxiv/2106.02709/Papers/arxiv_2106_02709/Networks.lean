module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Networks and Representation Games `Γ_n(S)` and `Γ_ω(S)`

Formalization of networks, moves, and winning strategies from Section 3 (`main.tex:124-217,258`)
of Jaš Šemrl, *Domain Range Semigroups and Finite Representations* (`arXiv:2106.02709`).

## Main definitions

* `Papers.arxiv_2106_02709.Network`: finite network `(N, ⊤, ⊥)` over a `{D, R, *}`-structure
  (`main.tex:124`).
* `Papers.arxiv_2106_02709.Network.Consistent`: consistency condition (`main.tex:125-128`).
* `Papers.arxiv_2106_02709.netRef`, `netNRef`, `Network.addTop`, `Network.addBot`,
  `Network.Extends`: initial networks, edge updates, and network extension (`main.tex:130-146`).
* `Papers.arxiv_2106_02709.AbelardMove`, `EloiseChoice`, `applyChoice`: the six round moves
  (`main.tex:152-216`).
* `Papers.arxiv_2106_02709.HasWinningStrategyFin`, `HasWinningStrategyFinConservative`,
  `GameStrategy`, `HasWinningStrategyOmega`: winning strategies in `Γ_n(S)` and `Γ_ω(S)`.

## Main results

* `Papers.arxiv_2106_02709.hasWinningStrategyFin_iff_conservative`: equivalence of general and
  conservative winning strategies in `Γ_n(S)` (`main.tex:258`).
* `Papers.arxiv_2106_02709.hasWinningStrategyOmega_of_forall_fin`: finite-branching transfer
  from winning strategies in `Γ_n(S)` for all `n < ω` to a winning strategy in `Γ_ω(S)`
  (`main.tex:258`).
-/

public section

namespace Papers.arxiv_2106_02709

open FirstOrder SetRel

universe u v

/-! ### Networks and Consistency -/

/-- A finite network `(N, ⊤, ⊥)` over a type `S` (`main.tex:124`), with node set `Fin size`. -/
@[ext]
structure Network (S : Type u) where
  /-- Number of nodes in the network. -/
  size : ℕ
  /-- Positive label set `⊤(x, y)` on each ordered pair of nodes. -/
  top : Fin size → Fin size → Set S
  /-- Negative label set `⊥(x, y)` on each ordered pair of nodes. -/
  bot : Fin size → Fin size → Set S

namespace Network

variable {S : Type u}

/-- A network is consistent (`main.tex:125-128`) iff `⊤(x, y)` and `⊥(x, y)` are disjoint on every
edge and domain/range elements only appear in `⊤` on reflexive edges. -/
def Consistent [drLang.Structure S] (N : Network S) : Prop :=
  (∀ x y : Fin N.size, ∀ s : S, s ∈ N.top x y → s ∉ N.bot x y) ∧
  (∀ x y : Fin N.size, ∀ s t : S, s ∈ N.top x y → (s = drDom t ∨ s = drRan t) → x = y)

/-- Characterization of network consistency. -/
theorem consistent_iff [drLang.Structure S] (N : Network S) :
    N.Consistent ↔
      (∀ x y : Fin N.size, ∀ s : S, s ∈ N.top x y → s ∉ N.bot x y) ∧
      (∀ x y : Fin N.size, ∀ s t : S,
        s ∈ N.top x y → (s = drDom t ∨ s = drRan t) → x = y) := .rfl

/-- Disjointness of `⊤` and `⊥` in a consistent network. -/
theorem Consistent.disjoint [drLang.Structure S] {N : Network S} (h : N.Consistent)
    {x y : Fin N.size} {s : S} (htop : s ∈ N.top x y) : s ∉ N.bot x y :=
  h.1 x y s htop

/-- Domain and range elements in `⊤` of a consistent network occur only on reflexive edges. -/
theorem Consistent.eq_of_dom_or_ran [drLang.Structure S] {N : Network S} (h : N.Consistent)
    {x y : Fin N.size} {s t : S} (htop : s ∈ N.top x y) (hdr : s = drDom t ∨ s = drRan t) :
    x = y :=
  h.2 x y s t htop hdr

/-- Add one fresh node `Fin.last N.size` with empty labels to a network. -/
@[expose]
def addNode (N : Network S) : Network S where
  size := N.size + 1
  top x y :=
    if hx : x.1 < N.size then
      if hy : y.1 < N.size then N.top ⟨x.1, hx⟩ ⟨y.1, hy⟩ else ∅
    else ∅
  bot x y :=
    if hx : x.1 < N.size then
      if hy : y.1 < N.size then N.bot ⟨x.1, hx⟩ ⟨y.1, hy⟩ else ∅
    else ∅

/-- Size of `addNode`. -/
@[simp]
theorem size_addNode (N : Network S) : N.addNode.size = N.size + 1 := rfl

/-- Labels on old nodes in `addNode`. -/
@[simp]
theorem addNode_top_castSucc (N : Network S) (x y : Fin N.size) :
    N.addNode.top x.castSucc y.castSucc = N.top x y := by
  simp [addNode]

/-- Negative labels on old nodes in `addNode`. -/
@[simp]
theorem addNode_bot_castSucc (N : Network S) (x y : Fin N.size) :
    N.addNode.bot x.castSucc y.castSucc = N.bot x y := by
  simp [addNode]

/-- Positive labels on the fresh node as source are empty. -/
@[simp]
theorem addNode_top_last_left (N : Network S) (y : Fin (N.size + 1)) :
    N.addNode.top (Fin.last N.size) y = ∅ := by
  simp [addNode]

/-- Positive labels on the fresh node as target are empty. -/
@[simp]
theorem addNode_top_last_right (N : Network S) (x : Fin (N.size + 1)) :
    N.addNode.top x (Fin.last N.size) = ∅ := by
  simp [addNode]

/-- Negative labels on the fresh node as source are empty. -/
@[simp]
theorem addNode_bot_last_left (N : Network S) (y : Fin (N.size + 1)) :
    N.addNode.bot (Fin.last N.size) y = ∅ := by
  simp [addNode]

/-- Negative labels on the fresh node as target are empty. -/
@[simp]
theorem addNode_bot_last_right (N : Network S) (x : Fin (N.size + 1)) :
    N.addNode.bot x (Fin.last N.size) = ∅ := by
  simp [addNode]

/-- Positive label projection of `addNode`. -/
theorem addNode_top_eq (N : Network S) (x y : Fin N.addNode.size) :
    N.addNode.top x y =
      if hx : x.1 < N.size then
        if hy : y.1 < N.size then N.top ⟨x.1, hx⟩ ⟨y.1, hy⟩ else ∅
      else ∅ := rfl

/-- Negative label projection of `addNode`. -/
theorem addNode_bot_eq (N : Network S) (x y : Fin N.addNode.size) :
    N.addNode.bot x y =
      if hx : x.1 < N.size then
        if hy : y.1 < N.size then N.bot ⟨x.1, hx⟩ ⟨y.1, hy⟩ else ∅
      else ∅ := rfl

/-- Insert `a` into `⊤(x, y)` on existing nodes `x, y : Fin N.size`. -/
@[expose]
def addTopSame (N : Network S) (x y : Fin N.size) (a : S) : Network S where
  size := N.size
  top u v := if u = x ∧ v = y then insert a (N.top u v) else N.top u v
  bot := N.bot

/-- Insert `a` into `⊥(x, y)` on existing nodes `x, y : Fin N.size`. -/
@[expose]
def addBotSame (N : Network S) (x y : Fin N.size) (a : S) : Network S where
  size := N.size
  top := N.top
  bot u v := if u = x ∧ v = y then insert a (N.bot u v) else N.bot u v

/-- Size of `addTopSame`. -/
@[simp]
theorem size_addTopSame (N : Network S) (x y : Fin N.size) (a : S) :
    (N.addTopSame x y a).size = N.size := rfl

/-- Size of `addBotSame`. -/
@[simp]
theorem size_addBotSame (N : Network S) (x y : Fin N.size) (a : S) :
    (N.addBotSame x y a).size = N.size := rfl

/-- Membership in `top` after `addTopSame`. -/
theorem mem_addTopSame_top {N : Network S} {x y u v : Fin N.size} {a s : S} :
    s ∈ (N.addTopSame x y a).top u v ↔ (u = x ∧ v = y ∧ s = a) ∨ s ∈ N.top u v := by
  by_cases h : u = x ∧ v = y
  · rcases h with ⟨rfl, rfl⟩
    simp [addTopSame]
  · simp only [addTopSame, h, ↓reduceIte]
    exact ⟨.inr, fun h' ↦ h'.elim (fun ⟨hu, hv, _⟩ ↦ (h ⟨hu, hv⟩).elim) id⟩

/-- Negative labels are unchanged by `addTopSame`. -/
@[simp]
theorem addTopSame_bot (N : Network S) (x y : Fin N.size) (a : S) :
    (N.addTopSame x y a).bot = N.bot := rfl

/-- Positive labels are unchanged by `addBotSame`. -/
@[simp]
theorem addBotSame_top (N : Network S) (x y : Fin N.size) (a : S) :
    (N.addBotSame x y a).top = N.top := rfl

/-- Positive label projection of `addTopSame`. -/
theorem addTopSame_top_eq (N : Network S) (x y u v : Fin N.size) (a : S) :
    (N.addTopSame x y a).top u v =
      if u = x ∧ v = y then insert a (N.top u v) else N.top u v := rfl

/-- Negative label projection of `addBotSame`. -/
theorem addBotSame_bot_eq (N : Network S) (x y u v : Fin N.size) (a : S) :
    (N.addBotSame x y a).bot u v =
      if u = x ∧ v = y then insert a (N.bot u v) else N.bot u v := rfl

/-- Membership in `bot` after `addBotSame`. -/
theorem mem_addBotSame_bot {N : Network S} {x y u v : Fin N.size} {a s : S} :
    s ∈ (N.addBotSame x y a).bot u v ↔ (u = x ∧ v = y ∧ s = a) ∨ s ∈ N.bot u v := by
  by_cases h : u = x ∧ v = y
  · rcases h with ⟨rfl, rfl⟩
    simp [addBotSame]
  · simp only [addBotSame, h, ↓reduceIte]
    exact ⟨.inr, fun h' ↦ h'.elim (fun ⟨hu, hv, _⟩ ↦ (h ⟨hu, hv⟩).elim) id⟩

/-- The `+⊤[N, x, y, a]` operation (`main.tex:140`) allowing either endpoint to be a fresh node
`none` (standing for `x_+`). -/
@[expose]
def addTop (N : Network S) (x y : Option (Fin N.size)) (a : S) : Network S :=
  match x, y with
  | some i, some j => N.addTopSame i j a
  | some i, none => N.addNode.addTopSame i.castSucc (Fin.last N.size) a
  | none, some j => N.addNode.addTopSame (Fin.last N.size) j.castSucc a
  | none, none => N.addNode.addTopSame (Fin.last N.size) (Fin.last N.size) a

/-- Evaluation of `addTop` on two existing nodes. -/
@[simp]
theorem addTop_some_some (N : Network S) (i j : Fin N.size) (a : S) :
    N.addTop (some i) (some j) a = N.addTopSame i j a := rfl

/-- Evaluation of `addTop` with a fresh target node. -/
@[simp]
theorem addTop_some_none (N : Network S) (i : Fin N.size) (a : S) :
    N.addTop (some i) none a = N.addNode.addTopSame i.castSucc (Fin.last N.size) a := rfl

/-- Evaluation of `addTop` with a fresh source node. -/
@[simp]
theorem addTop_none_some (N : Network S) (j : Fin N.size) (a : S) :
    N.addTop none (some j) a = N.addNode.addTopSame (Fin.last N.size) j.castSucc a := rfl

/-- Evaluation of `addTop` with a fresh reflexive node. -/
@[simp]
theorem addTop_none_none (N : Network S) (a : S) :
    N.addTop none none a = N.addNode.addTopSame (Fin.last N.size) (Fin.last N.size) a := rfl

/-- The `+⊥[N, x, y, a]` operation (`main.tex:141`) allowing either endpoint to be a fresh node
`none` (standing for `x_+`). -/
@[expose]
def addBot (N : Network S) (x y : Option (Fin N.size)) (a : S) : Network S :=
  match x, y with
  | some i, some j => N.addBotSame i j a
  | some i, none => N.addNode.addBotSame i.castSucc (Fin.last N.size) a
  | none, some j => N.addNode.addBotSame (Fin.last N.size) j.castSucc a
  | none, none => N.addNode.addBotSame (Fin.last N.size) (Fin.last N.size) a

/-- Network extension `N ⊆ N'` (`main.tex:146`): `N.size ≤ N'.size` and labels on `Fin N.size`
grow monotonically under `Fin.castLE`. -/
def Extends (N N' : Network S) : Prop :=
  ∃ h : N.size ≤ N'.size,
    ∀ x y : Fin N.size,
      N.top x y ⊆ N'.top (x.castLE h) (y.castLE h) ∧
      N.bot x y ⊆ N'.bot (x.castLE h) (y.castLE h)

/-- Characterization of `Network.Extends`. -/
theorem extends_iff (N N' : Network S) :
    N.Extends N' ↔
      ∃ h : N.size ≤ N'.size,
        ∀ x y : Fin N.size,
          N.top x y ⊆ N'.top (x.castLE h) (y.castLE h) ∧
          N.bot x y ⊆ N'.bot (x.castLE h) (y.castLE h) := .rfl

/-- An injective network embedding `N ↪ N'`, generalizing `Extends` up to node relabeling. -/
def Embeds (N N' : Network S) : Prop :=
  ∃ f : Fin N.size ↪ Fin N'.size,
    ∀ x y : Fin N.size,
      N.top x y ⊆ N'.top (f x) (f y) ∧
      N.bot x y ⊆ N'.bot (f x) (f y)

/-- `Extends` is reflexive. -/
theorem Extends.refl (N : Network S) : N.Extends N :=
  ⟨le_rfl, fun _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩

/-- `Extends` is transitive. -/
theorem Extends.trans {N₁ N₂ N₃ : Network S} (h₁ : N₁.Extends N₂) (h₂ : N₂.Extends N₃) :
    N₁.Extends N₃ := by
  rcases h₁ with ⟨hle₁, hsub₁⟩
  rcases h₂ with ⟨hle₂, hsub₂⟩
  refine ⟨hle₁.trans hle₂, fun x y ↦ ?_⟩
  have h1 := hsub₁ x y
  have h2 := hsub₂ (x.castLE hle₁) (y.castLE hle₁)
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- `Extends` implies `Embeds`. -/
theorem Extends.embeds {N N' : Network S} (h : N.Extends N') : N.Embeds N' := by
  rcases h with ⟨hle, hsub⟩
  exact ⟨Fin.castLEEmb hle, hsub⟩

/-- `Embeds` is reflexive. -/
theorem Embeds.refl (N : Network S) : N.Embeds N :=
  ⟨Function.Embedding.refl _, fun _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩

/-- `Embeds` is transitive. -/
theorem Embeds.trans {N₁ N₂ N₃ : Network S} (h₁ : N₁.Embeds N₂) (h₂ : N₂.Embeds N₃) :
    N₁.Embeds N₃ := by
  rcases h₁ with ⟨f, hf⟩
  rcases h₂ with ⟨g, hg⟩
  exact ⟨f.trans g, fun x y ↦ ⟨(hf x y).1.trans (hg (f x) (f y)).1,
    (hf x y).2.trans (hg (f x) (f y)).2⟩⟩

/-- Consistency is inherited downward along network embeddings (`main.tex:146`). -/
theorem Consistent.of_embeds [drLang.Structure S] {N N' : Network S}
    (h' : N'.Consistent) (he : N.Embeds N') : N.Consistent := by
  rcases he with ⟨f, hf⟩
  refine ⟨fun x y s htop hbot ↦ h'.1 (f x) (f y) s ((hf x y).1 htop) ((hf x y).2 hbot), ?_⟩
  intro x y s t htop hdr
  exact f.injective (h'.2 (f x) (f y) s t ((hf x y).1 htop) hdr)

/-- Consistency is inherited downward along network extensions (`main.tex:146`). -/
theorem Consistent.of_extends [drLang.Structure S] {N N' : Network S}
    (h' : N'.Consistent) (he : N.Extends N') : N.Consistent :=
  h'.of_embeds he.embeds

/-- `addNode` extends the original network. -/
theorem extends_addNode (N : Network S) : N.Extends N.addNode :=
  ⟨Nat.le_succ N.size, fun x y ↦ by simp [addNode]⟩

/-- `addTopSame` extends the original network. -/
theorem extends_addTopSame (N : Network S) (x y : Fin N.size) (a : S) :
    N.Extends (N.addTopSame x y a) :=
  ⟨le_rfl, fun _ _ ↦ ⟨fun _ hs ↦ mem_addTopSame_top.mpr (.inr hs), Set.Subset.rfl⟩⟩

/-- `addBotSame` extends the original network. -/
theorem extends_addBotSame (N : Network S) (x y : Fin N.size) (a : S) :
    N.Extends (N.addBotSame x y a) :=
  ⟨le_rfl, fun _ _ ↦ ⟨Set.Subset.rfl, fun _ hs ↦ mem_addBotSame_bot.mpr (.inr hs)⟩⟩

private theorem embeds_addTopSame_of_embeds {N₁ N₂ : Network S}
    {f : Fin N₁.size ↪ Fin N₂.size}
    (hf : ∀ u v, N₁.top u v ⊆ N₂.top (f u) (f v) ∧ N₁.bot u v ⊆ N₂.bot (f u) (f v))
    {x y : Fin N₁.size} {a : S} (ha : a ∈ N₂.top (f x) (f y)) :
    ∀ u v, (N₁.addTopSame x y a).top u v ⊆ N₂.top (f u) (f v) ∧
      (N₁.addTopSame x y a).bot u v ⊆ N₂.bot (f u) (f v) := by
  intro u v
  refine ⟨fun s hs ↦ ?_, (hf u v).2⟩
  rcases mem_addTopSame_top.mp hs with ⟨hu, hv, hsa⟩ | hs
  · rw [hu, hv, hsa]; exact ha
  · exact (hf u v).1 hs

private theorem embeds_addBotSame_of_embeds {N₁ N₂ : Network S}
    {f : Fin N₁.size ↪ Fin N₂.size}
    (hf : ∀ u v, N₁.top u v ⊆ N₂.top (f u) (f v) ∧ N₁.bot u v ⊆ N₂.bot (f u) (f v))
    {x y : Fin N₁.size} {a : S} (ha : a ∈ N₂.bot (f x) (f y)) :
    ∀ u v, (N₁.addBotSame x y a).top u v ⊆ N₂.top (f u) (f v) ∧
      (N₁.addBotSame x y a).bot u v ⊆ N₂.bot (f u) (f v) := by
  intro u v
  refine ⟨(hf u v).1, fun s hs ↦ ?_⟩
  rcases mem_addBotSame_bot.mp hs with ⟨hu, hv, hsa⟩ | hs
  · rw [hu, hv, hsa]; exact ha
  · exact (hf u v).2 hs

private def extendEmb {k m : ℕ} (f : Fin k ↪ Fin m) (w : Fin m)
    (hw : ∀ i : Fin k, f i ≠ w) : Fin (k + 1) ↪ Fin m where
  toFun j := if hj : j.1 < k then f ⟨j.1, hj⟩ else w
  inj' := by
    intro j₁ j₂ h
    by_cases h₁ : j₁.1 < k <;> by_cases h₂ : j₂.1 < k
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have heq : (⟨j₁.1, h₁⟩ : Fin k) = ⟨j₂.1, h₂⟩ := f.injective h
      exact Fin.ext (congrArg (Fin.val (n := k)) heq)
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact (hw ⟨j₁.1, h₁⟩ h).elim
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact (hw ⟨j₂.1, h₂⟩ h.symm).elim
    · exact Fin.ext (by omega)

private theorem extendEmb_castSucc {k m : ℕ} (f : Fin k ↪ Fin m) (w : Fin m)
    (hw : ∀ i, f i ≠ w) (i : Fin k) :
    extendEmb f w hw i.castSucc = f i := by
  change (if hj : i.1 < k then f ⟨i.1, hj⟩ else w) = f i
  simp [i.isLt]

private theorem extendEmb_last {k m : ℕ} (f : Fin k ↪ Fin m) (w : Fin m)
    (hw : ∀ i, f i ≠ w) :
    extendEmb f w hw (Fin.last k) = w := by
  change (if hj : k < k then f ⟨k, hj⟩ else w) = w
  simp

private theorem embeds_addNode_extendEmb {N₁ N₂ : Network S}
    {f : Fin N₁.size ↪ Fin N₂.size}
    (hf : ∀ u v, N₁.top u v ⊆ N₂.top (f u) (f v) ∧ N₁.bot u v ⊆ N₂.bot (f u) (f v))
    (w : Fin N₂.size) (hw : ∀ i, f i ≠ w) :
    ∀ u v, N₁.addNode.top u v ⊆ N₂.top (extendEmb f w hw u) (extendEmb f w hw v) ∧
      N₁.addNode.bot u v ⊆ N₂.bot (extendEmb f w hw u) (extendEmb f w hw v) := by
  intro u v
  by_cases hu : u.1 < N₁.size <;> by_cases hv : v.1 < N₁.size
  · have hgu : extendEmb f w hw u = f ⟨u.1, hu⟩ := by
      change (if hj : u.1 < N₁.size then f ⟨u.1, hj⟩ else w) = f ⟨u.1, hu⟩
      simp [hu]
    have hgv : extendEmb f w hw v = f ⟨v.1, hv⟩ := by
      change (if hj : v.1 < N₁.size then f ⟨v.1, hj⟩ else w) = f ⟨v.1, hv⟩
      simp [hv]
    rw [hgu, hgv]
    simp only [addNode, hu, hv, ↓reduceDIte]
    exact hf ⟨u.1, hu⟩ ⟨v.1, hv⟩
  · simp [addNode, hu, hv]
  · simp [addNode, hu]
  · simp [addNode, hu]

end Network

/-! ### Initial Networks and Game Moves -/

/-- Reflexive initial network `N_ref[a, b]` (`main.tex:132`): one node `0`, `⊤(0, 0) = {a}`,
`⊥(0, 0) = {b}`. -/
@[expose]
def netRef {S : Type u} (a b : S) : Network S where
  size := 1
  top _ _ := {a}
  bot _ _ := {b}

/-- Size of `netRef`. -/
@[simp]
theorem size_netRef {S : Type u} (a b : S) : (netRef a b).size = 1 := rfl

/-- Positive label of `netRef`. -/
@[simp]
theorem netRef_top {S : Type u} (a b : S) (x y : Fin (netRef a b).size) :
    (netRef a b).top x y = {a} := rfl

/-- Negative label of `netRef`. -/
@[simp]
theorem netRef_bot {S : Type u} (a b : S) (x y : Fin (netRef a b).size) :
    (netRef a b).bot x y = {b} := rfl

/-- Non-reflexive initial network `N_nref[a, b]` (`main.tex:133`): two nodes `0, 1`,
`⊤(0, 1) = {a}`, `⊥(0, 1) = {b}`, and empty elsewhere. -/
@[expose]
def netNRef {S : Type u} (a b : S) : Network S where
  size := 2
  top x y := if x = 0 ∧ y = 1 then {a} else ∅
  bot x y := if x = 0 ∧ y = 1 then {b} else ∅

/-- Size of `netNRef`. -/
@[simp]
theorem size_netNRef {S : Type u} (a b : S) : (netNRef a b).size = 2 := rfl

/-- Positive label of `netNRef`. -/
theorem netNRef_top {S : Type u} (a b : S) (x y : Fin (netNRef a b).size) :
    (netNRef a b).top x y = if x.1 = 0 ∧ y.1 = 1 then {a} else ∅ := by
  dsimp only [netNRef] at x y ⊢
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]

/-- Negative label of `netNRef`. -/
theorem netNRef_bot {S : Type u} (a b : S) (x y : Fin (netNRef a b).size) :
    (netNRef a b).bot x y = if x.1 = 0 ∧ y.1 = 1 then {b} else ∅ := by
  dsimp only [netNRef] at x y ⊢
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]

/-- Positive label of `netNRef` at `(0, 1)`. -/
@[simp]
theorem netNRef_top_zero_one {S : Type u} (a b : S) :
    (netNRef a b).top (0 : Fin 2) (1 : Fin 2) = {a} := rfl

/-- Negative label of `netNRef` at `(0, 1)`. -/
@[simp]
theorem netNRef_bot_zero_one {S : Type u} (a b : S) :
    (netNRef a b).bot (0 : Fin 2) (1 : Fin 2) = {b} := rfl

/-- Eloise's four initialisation options for a pair `a ≠ b` (`main.tex:150`). -/
inductive InitChoice : Type
  /-- Reflexive network with `a ∈ ⊤`, `b ∈ ⊥`. -/
  | refAB
  /-- Non-reflexive network with `a ∈ ⊤`, `b ∈ ⊥`. -/
  | nrefAB
  /-- Reflexive network with `b ∈ ⊤`, `a ∈ ⊥`. -/
  | refBA
  /-- Non-reflexive network with `b ∈ ⊤`, `a ∈ ⊥`. -/
  | nrefBA
  deriving DecidableEq

instance : Fintype InitChoice where
  elems := {.refAB, .nrefAB, .refBA, .nrefBA}
  complete x := by cases x <;> simp

/-- Initial network chosen by Eloise for `a, b : S` and `c : InitChoice` (`main.tex:150`). -/
@[expose]
def initNetwork {S : Type u} (a b : S) : InitChoice → Network S
  | .refAB => netRef a b
  | .nrefAB => netNRef a b
  | .refBA => netRef b a
  | .nrefBA => netNRef b a

/-- `initNetwork` on `.refAB`. -/
@[simp]
theorem initNetwork_refAB {S : Type u} (a b : S) : initNetwork a b .refAB = netRef a b := rfl

/-- `initNetwork` on `.nrefAB`. -/
@[simp]
theorem initNetwork_nrefAB {S : Type u} (a b : S) : initNetwork a b .nrefAB = netNRef a b := rfl

/-- `initNetwork` on `.refBA`. -/
@[simp]
theorem initNetwork_refBA {S : Type u} (a b : S) : initNetwork a b .refBA = netRef b a := rfl

/-- `initNetwork` on `.nrefBA`. -/
@[simp]
theorem initNetwork_nrefBA {S : Type u} (a b : S) : initNetwork a b .nrefBA = netNRef b a := rfl

/-- The six legal moves available to Abelard (`∀`) on a network `N` (`main.tex:152-216`). -/
inductive AbelardMove {S : Type u} [drLang.Structure S] (N : Network S) : Type u
  /-- Witness move (`main.tex:152`): `a * b ∈ ⊤(x, z)`. -/
  | witness (x z : Fin N.size) (a b : S) (h : drComp a b ∈ N.top x z)
  /-- Composition-domain move (`main.tex:180`): `a ∈ ⊤(x, y)` and `a * b ∈ ⊤(x, z)`. -/
  | compDom (x y z : Fin N.size) (a b : S) (ha : a ∈ N.top x y) (hab : drComp a b ∈ N.top x z)
  /-- Composition move (`main.tex:182`): `a ∈ ⊤(x, y)` and `b ∈ ⊤(y, z)`. -/
  | comp (x y z : Fin N.size) (a b : S) (ha : a ∈ N.top x y) (hb : b ∈ N.top y z)
  /-- Domain-range move (`main.tex:212`): `a ∈ ⊤(x, y)`. -/
  | domRan (x y : Fin N.size) (a : S) (ha : a ∈ N.top x y)
  /-- Domain move (`main.tex:214`): `D(a) ∈ ⊤(x, x)`. -/
  | dom (x : Fin N.size) (a : S) (h : drDom a ∈ N.top x x)
  /-- Range move (`main.tex:216`): `R(a) ∈ ⊤(y, y)`. -/
  | ran (y : Fin N.size) (a : S) (h : drRan a ∈ N.top y y)

/-- Eloise's finite type of conservative response choices to an `AbelardMove` (`main.tex:152-216`).
For `witness`, `dom`, and `ran`, `some y` reuses an existing node and `none` creates a fresh node.
For `comp`, `none` adds `a * b` to `⊤(x, z)`, while `some w` adds `a` to `⊤(x, w)` and `D(b)` to
`⊥(w, w)`. -/
@[expose]
def EloiseChoice {S : Type u} [drLang.Structure S] {N : Network S} : AbelardMove N → Type
  | .witness _ _ _ _ _ => Option (Fin N.size)
  | .compDom _ _ _ _ _ _ _ => Unit
  | .comp _ _ _ _ _ _ _ => Option (Option (Fin N.size))
  | .domRan _ _ _ _ => Unit
  | .dom _ _ _ => Option (Fin N.size)
  | .ran _ _ _ => Option (Fin N.size)

instance {S : Type u} [drLang.Structure S] {N : Network S} (m : AbelardMove N) :
    Fintype (EloiseChoice m) := by
  cases m <;> dsimp only [EloiseChoice] <;> infer_instance

/-- The conservative network update resulting from Eloise's choice `c` in response to `m`
(`main.tex:152-216`). -/
@[expose]
def applyChoice {S : Type u} [drLang.Structure S] {N : Network S} :
    (m : AbelardMove N) → EloiseChoice m → Network S
  | .witness x z a b _, some y => (N.addTopSame x y a).addTopSame y z b
  | .witness x z a b _, none =>
      (N.addNode.addTopSame x.castSucc (Fin.last N.size) a).addTopSame
        (Fin.last N.size) z.castSucc b
  | .compDom _ y _ _ b _ _, () => N.addTopSame y y (drDom b)
  | .comp x _ z a b _ _, none => N.addTopSame x z (drComp a b)
  | .comp x _ _ a b _ _, some (some w) => (N.addTopSame x w a).addBotSame w w (drDom b)
  | .comp x _ _ a b _ _, some none =>
      (N.addNode.addTopSame x.castSucc (Fin.last N.size) a).addBotSame
        (Fin.last N.size) (Fin.last N.size) (drDom b)
  | .domRan x y a _, () => (N.addTopSame x x (drDom a)).addTopSame y y (drRan a)
  | .dom x a _, y => N.addTop (some x) y a
  | .ran y a _, x => N.addTop x (some y) a

/-- `applyChoice` on a witness move choosing an existing node `y`. -/
@[simp]
theorem applyChoice_witness_some {S : Type u} [drLang.Structure S] {N : Network S}
    (x z : Fin N.size) (a b : S) (h : drComp a b ∈ N.top x z) (y : Fin N.size) :
    applyChoice (.witness x z a b h) (some y) = (N.addTopSame x y a).addTopSame y z b := rfl

/-- `applyChoice` on a witness move choosing a fresh node. -/
@[simp]
theorem applyChoice_witness_none {S : Type u} [drLang.Structure S] {N : Network S}
    (x z : Fin N.size) (a b : S) (h : drComp a b ∈ N.top x z) :
    applyChoice (.witness x z a b h) none =
      (N.addNode.addTopSame x.castSucc (Fin.last N.size) a).addTopSame
        (Fin.last N.size) z.castSucc b := rfl

/-- `applyChoice` on a composition-domain move. -/
@[simp]
theorem applyChoice_compDom {S : Type u} [drLang.Structure S] {N : Network S}
    (x y z : Fin N.size) (a b : S) (ha : a ∈ N.top x y) (hab : drComp a b ∈ N.top x z) :
    applyChoice (.compDom x y z a b ha hab) () = N.addTopSame y y (drDom b) := rfl

/-- `applyChoice` on a composition move adding `a * b`. -/
@[simp]
theorem applyChoice_comp_none {S : Type u} [drLang.Structure S] {N : Network S}
    (x y z : Fin N.size) (a b : S) (ha : a ∈ N.top x y) (hb : b ∈ N.top y z) :
    applyChoice (.comp x y z a b ha hb) none = N.addTopSame x z (drComp a b) := rfl

/-- `applyChoice` on a composition move choosing an existing witness `w` for `¬ D(b)`. -/
@[simp]
theorem applyChoice_comp_some_some {S : Type u} [drLang.Structure S] {N : Network S}
    (x y z : Fin N.size) (a b : S) (ha : a ∈ N.top x y) (hb : b ∈ N.top y z) (w : Fin N.size) :
    applyChoice (.comp x y z a b ha hb) (some (some w)) =
      (N.addTopSame x w a).addBotSame w w (drDom b) := rfl

/-- `applyChoice` on a composition move choosing a fresh witness for `¬ D(b)`. -/
@[simp]
theorem applyChoice_comp_some_none {S : Type u} [drLang.Structure S] {N : Network S}
    (x y z : Fin N.size) (a b : S) (ha : a ∈ N.top x y) (hb : b ∈ N.top y z) :
    applyChoice (.comp x y z a b ha hb) (some none) =
      (N.addNode.addTopSame x.castSucc (Fin.last N.size) a).addBotSame
        (Fin.last N.size) (Fin.last N.size) (drDom b) := rfl

/-- `applyChoice` on a domain-range move. -/
@[simp]
theorem applyChoice_domRan {S : Type u} [drLang.Structure S] {N : Network S}
    (x y : Fin N.size) (a : S) (ha : a ∈ N.top x y) :
    applyChoice (.domRan x y a ha) () =
      (N.addTopSame x x (drDom a)).addTopSame y y (drRan a) := rfl

/-- `applyChoice` on a domain move. -/
@[simp]
theorem applyChoice_dom {S : Type u} [drLang.Structure S] {N : Network S}
    (x : Fin N.size) (a : S) (h : drDom a ∈ N.top x x) (y : Option (Fin N.size)) :
    applyChoice (.dom x a h) y = N.addTop (some x) y a := rfl

/-- `applyChoice` on a range move. -/
@[simp]
theorem applyChoice_ran {S : Type u} [drLang.Structure S] {N : Network S}
    (y : Fin N.size) (a : S) (h : drRan a ∈ N.top y y) (x : Option (Fin N.size)) :
    applyChoice (.ran y a h) x = N.addTop x (some y) a := rfl

/-- Every conservative move response extends the current network (`main.tex:146`). -/
theorem extends_applyChoice {S : Type u} [drLang.Structure S] {N : Network S}
    (m : AbelardMove N) (c : EloiseChoice m) : N.Extends (applyChoice m c) := by
  cases m with
  | witness x z a b _ =>
    cases c with
    | none =>
      exact (N.extends_addNode.trans (Network.extends_addTopSame _ _ _ _)).trans
        (Network.extends_addTopSame _ _ _ _)
    | some y =>
      exact (N.extends_addTopSame _ _ _).trans (Network.extends_addTopSame _ _ _ _)
  | compDom _ y _ _ b _ _ =>
    exact N.extends_addTopSame y y (drDom b)
  | comp x _ z a b _ _ =>
    cases c with
    | none => exact N.extends_addTopSame x z (drComp a b)
    | some w =>
      cases w with
      | none =>
        exact (N.extends_addNode.trans (Network.extends_addTopSame _ _ _ _)).trans
          (Network.extends_addBotSame _ _ _ _)
      | some j =>
        exact (N.extends_addTopSame _ _ _).trans (Network.extends_addBotSame _ _ _ _)
  | domRan x y a _ =>
    exact (N.extends_addTopSame _ _ _).trans (Network.extends_addTopSame _ _ _ _)
  | dom x a _ =>
    cases c with
    | none => exact N.extends_addNode.trans (Network.extends_addTopSame _ _ _ _)
    | some y => exact N.extends_addTopSame _ _ _
  | ran y a _ =>
    cases c with
    | none => exact N.extends_addNode.trans (Network.extends_addTopSame _ _ _ _)
    | some x => exact N.extends_addTopSame _ _ _

/-! ### Finite-Round and Infinite-Round Representation Games -/

section GameDefs

variable {S : Type u} [drLang.Structure S]

/-- Eloise can survive `n` additional general (non-conservative) rounds starting from `N`. -/
def CanSurvive : ℕ → Network S → Prop
  | 0, N => N.Consistent
  | n + 1, N =>
      N.Consistent ∧
      ∀ m : AbelardMove N, ∃ c : EloiseChoice m, ∃ N' : Network S,
        (applyChoice m c).Extends N' ∧ CanSurvive n N'

/-- Eloise can survive `n` additional conservative rounds starting from `N` (`main.tex:233`). -/
def CanSurviveConservative : ℕ → Network S → Prop
  | 0, N => N.Consistent
  | n + 1, N =>
      N.Consistent ∧
      ∀ m : AbelardMove N, ∃ c : EloiseChoice m, CanSurviveConservative n (applyChoice m c)

end GameDefs

/-- Eloise has a winning strategy in the `n`-round game `Γ_n(S)` (`main.tex:148-150`). -/
def HasWinningStrategyFin (S : Type u) [drLang.Structure S] (n : ℕ) : Prop :=
  ∀ a b : S, a ≠ b →
    ∃ c : InitChoice, ∃ N₀ : Network S, (initNetwork a b c).Extends N₀ ∧ CanSurvive n N₀

/-- Eloise has a conservative winning strategy in `Γ_n(S)` (`main.tex:233,253`). -/
def HasWinningStrategyFinConservative (S : Type u) [drLang.Structure S] (n : ℕ) : Prop :=
  ∀ a b : S, a ≠ b → ∃ c : InitChoice, CanSurviveConservative n (initNetwork a b c)

section GameDefs

variable {S : Type u} [drLang.Structure S]

/-- Characterization of `HasWinningStrategyFin`. -/
theorem hasWinningStrategyFin_iff (n : ℕ) :
    HasWinningStrategyFin S n ↔
      ∀ a b : S, a ≠ b →
        ∃ c : InitChoice, ∃ N₀ : Network S,
          (initNetwork a b c).Extends N₀ ∧ CanSurvive n N₀ := .rfl

/-- Characterization of `HasWinningStrategyFinConservative`. -/
theorem hasWinningStrategyFinConservative_iff (n : ℕ) :
    HasWinningStrategyFinConservative S n ↔
      ∀ a b : S, a ≠ b → ∃ c : InitChoice, CanSurviveConservative n (initNetwork a b c) := .rfl

/-- Base case of `CanSurvive`. -/
@[simp]
theorem canSurvive_zero (N : Network S) : CanSurvive 0 N ↔ N.Consistent := .rfl

/-- Step case of `CanSurvive`. -/
theorem canSurvive_succ (n : ℕ) (N : Network S) :
    CanSurvive (n + 1) N ↔
      N.Consistent ∧
      ∀ m : AbelardMove N, ∃ c : EloiseChoice m, ∃ N' : Network S,
        (applyChoice m c).Extends N' ∧ CanSurvive n N' := .rfl

/-- Base case of `CanSurviveConservative`. -/
@[simp]
theorem canSurviveConservative_zero (N : Network S) :
    CanSurviveConservative 0 N ↔ N.Consistent := .rfl

/-- Step case of `CanSurviveConservative`. -/
theorem canSurviveConservative_succ (n : ℕ) (N : Network S) :
    CanSurviveConservative (n + 1) N ↔
      N.Consistent ∧
      ∀ m : AbelardMove N, ∃ c : EloiseChoice m,
        CanSurviveConservative n (applyChoice m c) := .rfl

/-- Survival for `n` rounds implies consistency. -/
theorem CanSurvive.consistent {n : ℕ} {N : Network S} (h : CanSurvive n N) : N.Consistent := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

/-- Conservative survival for `n` rounds implies consistency. -/
theorem CanSurviveConservative.consistent {n : ℕ} {N : Network S}
    (h : CanSurviveConservative n N) : N.Consistent := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

/-- Conservative survival is antitone in the number of rounds. -/
theorem CanSurviveConservative.mono {m n : ℕ} {N : Network S}
    (h : CanSurviveConservative n N) (hmn : m ≤ n) : CanSurviveConservative m N := by
  induction m generalizing n N with
  | zero => exact h.consistent
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨h.1, fun mv ↦ let ⟨c, hc⟩ := h.2 mv; ⟨c, ih hc (Nat.le_of_succ_le_succ hmn)⟩⟩

/-- Every conservative survival yields general survival. -/
theorem CanSurviveConservative.to_canSurvive {n : ℕ} {N : Network S}
    (h : CanSurviveConservative n N) : CanSurvive n N := by
  induction n generalizing N with
  | zero => exact h
  | succ n ih =>
    exact ⟨h.1, fun m ↦ let ⟨c, hc⟩ := h.2 m; ⟨c, applyChoice m c, Network.Extends.refl _, ih hc⟩⟩

private theorem pullback_witness_target {N₁ N' : Network S}
    (f' : Fin N₁.size ↪ Fin N'.size)
    (hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧ N₁.bot u v ⊆ N'.bot (f' u) (f' v))
    {x z : Fin N₁.size} {a b : S} (w : Fin N'.size)
    (ha' : a ∈ N'.top (f' x) w) (hb' : b ∈ N'.top w (f' z))
    (h : drComp a b ∈ N₁.top x z) :
    ∃ c₁ : Option (Fin N₁.size), (applyChoice (.witness x z a b h) c₁).Embeds N' := by
  classical
  by_cases hw : ∃ j : Fin N₁.size, f' j = w
  · rcases hw with ⟨j, rfl⟩
    exact ⟨some j, f',
      Network.embeds_addTopSame_of_embeds (Network.embeds_addTopSame_of_embeds hf' ha') hb'⟩
  · push Not at hw
    let g := Network.extendEmb f' w hw
    have hg := Network.embeds_addNode_extendEmb hf' w hw
    have ha'' : a ∈ N'.top (g x.castSucc) (g (Fin.last N₁.size)) := by
      rw [Network.extendEmb_castSucc, Network.extendEmb_last]; exact ha'
    have hb'' : b ∈ N'.top (g (Fin.last N₁.size)) (g z.castSucc) := by
      rw [Network.extendEmb_last, Network.extendEmb_castSucc]; exact hb'
    exact ⟨none, g,
      Network.embeds_addTopSame_of_embeds (Network.embeds_addTopSame_of_embeds hg ha'') hb''⟩

private theorem pullback_comp_choice2_target {N₁ N' : Network S}
    (f' : Fin N₁.size ↪ Fin N'.size)
    (hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧ N₁.bot u v ⊆ N'.bot (f' u) (f' v))
    {x y z : Fin N₁.size} {a b : S} (w : Fin N'.size)
    (ha' : a ∈ N'.top (f' x) w) (hdb' : drDom b ∈ N'.bot w w)
    (ha : a ∈ N₁.top x y) (hb : b ∈ N₁.top y z) :
    ∃ c₁ : Option (Option (Fin N₁.size)), (applyChoice (.comp x y z a b ha hb) c₁).Embeds N' := by
  classical
  by_cases hw : ∃ j : Fin N₁.size, f' j = w
  · rcases hw with ⟨j, rfl⟩
    exact ⟨some (some j), f',
      Network.embeds_addBotSame_of_embeds (Network.embeds_addTopSame_of_embeds hf' ha') hdb'⟩
  · push Not at hw
    let g := Network.extendEmb f' w hw
    have hg := Network.embeds_addNode_extendEmb hf' w hw
    have ha'' : a ∈ N'.top (g x.castSucc) (g (Fin.last N₁.size)) := by
      rw [Network.extendEmb_castSucc, Network.extendEmb_last]; exact ha'
    have hdb'' : drDom b ∈ N'.bot (g (Fin.last N₁.size)) (g (Fin.last N₁.size)) := by
      rw [Network.extendEmb_last]; exact hdb'
    exact ⟨some none, g,
      Network.embeds_addBotSame_of_embeds (Network.embeds_addTopSame_of_embeds hg ha'') hdb''⟩

private theorem pullback_dom_target {N₁ N' : Network S}
    (f' : Fin N₁.size ↪ Fin N'.size)
    (hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧ N₁.bot u v ⊆ N'.bot (f' u) (f' v))
    {x : Fin N₁.size} {a : S} (w : Fin N'.size) (ha' : a ∈ N'.top (f' x) w)
    (h : drDom a ∈ N₁.top x x) :
    ∃ c₁ : Option (Fin N₁.size), (applyChoice (.dom x a h) c₁).Embeds N' := by
  classical
  by_cases hw : ∃ j : Fin N₁.size, f' j = w
  · rcases hw with ⟨j, rfl⟩
    exact ⟨some j, f', Network.embeds_addTopSame_of_embeds hf' ha'⟩
  · push Not at hw
    let g := Network.extendEmb f' w hw
    have hg := Network.embeds_addNode_extendEmb hf' w hw
    have ha'' : a ∈ N'.top (g x.castSucc) (g (Fin.last N₁.size)) := by
      rw [Network.extendEmb_castSucc, Network.extendEmb_last]; exact ha'
    exact ⟨none, g, Network.embeds_addTopSame_of_embeds hg ha''⟩

private theorem pullback_ran_target {N₁ N' : Network S}
    (f' : Fin N₁.size ↪ Fin N'.size)
    (hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧ N₁.bot u v ⊆ N'.bot (f' u) (f' v))
    {y : Fin N₁.size} {a : S} (w : Fin N'.size) (ha' : a ∈ N'.top w (f' y))
    (h : drRan a ∈ N₁.top y y) :
    ∃ c₁ : Option (Fin N₁.size), (applyChoice (.ran y a h) c₁).Embeds N' := by
  classical
  by_cases hw : ∃ j : Fin N₁.size, f' j = w
  · rcases hw with ⟨j, rfl⟩
    exact ⟨some j, f', Network.embeds_addTopSame_of_embeds hf' ha'⟩
  · push Not at hw
    let g := Network.extendEmb f' w hw
    have hg := Network.embeds_addNode_extendEmb hf' w hw
    have ha'' : a ∈ N'.top (g (Fin.last N₁.size)) (g y.castSucc) := by
      rw [Network.extendEmb_last, Network.extendEmb_castSucc]; exact ha'
    exact ⟨none, g, Network.embeds_addTopSame_of_embeds hg ha''⟩

/-- Helper lemma: given `N₁ ↪ N₂`, every move on `N₁` pushes forward to `N₂`, and any general
response `N'` extending `applyChoice m₂ c₂` pulls back to an embedding of a conservative response
on `N₁` into `N'`. -/
private theorem pullback_move_embeds {N₁ N₂ : Network S} (he : N₁.Embeds N₂)
    (m₁ : AbelardMove N₁) :
    ∃ m₂ : AbelardMove N₂,
      ∀ (c₂ : EloiseChoice m₂) (N' : Network S), (applyChoice m₂ c₂).Extends N' →
        ∃ c₁ : EloiseChoice m₁, (applyChoice m₁ c₁).Embeds N' := by
  rcases he with ⟨f, hf⟩
  cases m₁ with
  | witness x z a b h =>
    refine ⟨.witness (f x) (f z) a b ((hf x z).1 h), fun c₂ N' hExt ↦ ?_⟩
    cases c₂ with
    | some y₂ =>
      rcases hExt with ⟨hle, hsub⟩
      dsimp only [applyChoice] at hle hsub
      let f' : Fin N₁.size ↪ Fin N'.size := f.trans (Fin.castLEEmb hle)
      have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
          N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
        intro u v
        have h1 := hf u v
        have h2 := hsub (f u) (f v)
        exact ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr
            (.inr (Network.mem_addTopSame_top.mpr (.inr (h1.1 hs))))),
          h1.2.trans h2.2⟩
      have ha' : a ∈ N'.top (f' x) (y₂.castLE hle) :=
        (hsub (f x) y₂).1
          (Network.mem_addTopSame_top.mpr
            (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))))
      have hb' : b ∈ N'.top (y₂.castLE hle) (f' z) :=
        (hsub y₂ (f z)).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact pullback_witness_target f' hf' (y₂.castLE hle) ha' hb' h
    | none =>
      rcases hExt with ⟨hle, hsub⟩
      dsimp only [applyChoice] at hle hsub
      let f' : Fin N₁.size ↪ Fin N'.size :=
        (f.trans Fin.castSuccEmb).trans (Fin.castLEEmb hle)
      have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
          N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
        intro u v
        have h1 := hf u v
        have h2 := hsub (f u).castSucc (f v).castSucc
        refine ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr
            (.inr (Network.mem_addTopSame_top.mpr (.inr ?_)))),
          fun s hs ↦ h2.2 ?_⟩
        · rw [Network.addNode_top_castSucc]; exact h1.1 hs
        · change s ∈ N₂.addNode.bot (f u).castSucc (f v).castSucc
          rw [Network.addNode_bot_castSucc]; exact h1.2 hs
      have ha' : a ∈ N'.top (f' x) ((Fin.last N₂.size).castLE hle) :=
        (hsub (f x).castSucc (Fin.last N₂.size)).1
          (Network.mem_addTopSame_top.mpr
            (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))))
      have hb' : b ∈ N'.top ((Fin.last N₂.size).castLE hle) (f' z) :=
        (hsub (Fin.last N₂.size) (f z).castSucc).1
          (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact pullback_witness_target f' hf' ((Fin.last N₂.size).castLE hle) ha' hb' h
  | compDom x y z a b ha hab =>
    refine ⟨.compDom (f x) (f y) (f z) a b ((hf x y).1 ha) ((hf x z).1 hab), fun _ N' hExt ↦ ?_⟩
    rcases hExt with ⟨hle, hsub⟩
    dsimp only [applyChoice] at hle hsub
    let f' : Fin N₁.size ↪ Fin N'.size := f.trans (Fin.castLEEmb hle)
    have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
        N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
      intro u v
      have h1 := hf u v
      have h2 := hsub (f u) (f v)
      exact ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr (.inr (h1.1 hs))),
        h1.2.trans h2.2⟩
    have hd' : drDom b ∈ N'.top (f' y) (f' y) :=
      (hsub (f y) (f y)).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
    exact ⟨(), f', Network.embeds_addTopSame_of_embeds hf' hd'⟩
  | comp x y z a b ha hb =>
    refine ⟨.comp (f x) (f y) (f z) a b ((hf x y).1 ha) ((hf y z).1 hb), fun c₂ N' hExt ↦ ?_⟩
    cases c₂ with
    | none =>
      rcases hExt with ⟨hle, hsub⟩
      dsimp only [applyChoice] at hle hsub
      let f' : Fin N₁.size ↪ Fin N'.size := f.trans (Fin.castLEEmb hle)
      have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
          N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
        intro u v
        have h1 := hf u v
        have h2 := hsub (f u) (f v)
        exact ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr (.inr (h1.1 hs))),
          h1.2.trans h2.2⟩
      have hab' : drComp a b ∈ N'.top (f' x) (f' z) :=
        (hsub (f x) (f z)).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact ⟨none, f', Network.embeds_addTopSame_of_embeds hf' hab'⟩
    | some wOpt =>
      cases wOpt with
      | some w₂ =>
        rcases hExt with ⟨hle, hsub⟩
        dsimp only [applyChoice] at hle hsub
        let f' : Fin N₁.size ↪ Fin N'.size := f.trans (Fin.castLEEmb hle)
        have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
            N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
          intro u v
          have h1 := hf u v
          have h2 := hsub (f u) (f v)
          exact ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr (.inr (h1.1 hs))),
            fun s hs ↦ h2.2 (Network.mem_addBotSame_bot.mpr (.inr (h1.2 hs)))⟩
        have ha' : a ∈ N'.top (f' x) (w₂.castLE hle) :=
          (hsub (f x) w₂).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        have hdb' : drDom b ∈ N'.bot (w₂.castLE hle) (w₂.castLE hle) :=
          (hsub w₂ w₂).2 (Network.mem_addBotSame_bot.mpr (.inl ⟨rfl, rfl, rfl⟩))
        exact pullback_comp_choice2_target f' hf' (w₂.castLE hle) ha' hdb' ha hb
      | none =>
        rcases hExt with ⟨hle, hsub⟩
        dsimp only [applyChoice] at hle hsub
        let f' : Fin N₁.size ↪ Fin N'.size :=
          (f.trans Fin.castSuccEmb).trans (Fin.castLEEmb hle)
        have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
            N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
          intro u v
          have h1 := hf u v
          have h2 := hsub (f u).castSucc (f v).castSucc
          refine ⟨fun s hs ↦ h2.1 ?_, fun s hs ↦ h2.2 ?_⟩
          · exact (Network.mem_addTopSame_top (N := N₂.addNode)).mpr
              (.inr (by rw [Network.addNode_top_castSucc]; exact h1.1 hs))
          · exact Network.mem_addBotSame_bot.mpr (.inr (by
              change s ∈ N₂.addNode.bot (f u).castSucc (f v).castSucc
              rw [Network.addNode_bot_castSucc]; exact h1.2 hs))
        have ha' : a ∈ N'.top (f' x) ((Fin.last N₂.size).castLE hle) :=
          (hsub (f x).castSucc (Fin.last N₂.size)).1 (by
            change a ∈ (N₂.addNode.addTopSame (f x).castSucc (Fin.last N₂.size) a).top
              (f x).castSucc (Fin.last N₂.size)
            exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        have hdb' : drDom b ∈ N'.bot ((Fin.last N₂.size).castLE hle)
            ((Fin.last N₂.size).castLE hle) :=
          (hsub (Fin.last N₂.size) (Fin.last N₂.size)).2
            (Network.mem_addBotSame_bot.mpr (.inl ⟨rfl, rfl, rfl⟩))
        exact pullback_comp_choice2_target f' hf' ((Fin.last N₂.size).castLE hle) ha' hdb' ha hb
  | domRan x y a ha =>
    refine ⟨.domRan (f x) (f y) a ((hf x y).1 ha), fun _ N' hExt ↦ ?_⟩
    rcases hExt with ⟨hle, hsub⟩
    dsimp only [applyChoice] at hle hsub
    let f' : Fin N₁.size ↪ Fin N'.size := f.trans (Fin.castLEEmb hle)
    have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
        N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
      intro u v
      have h1 := hf u v
      have h2 := hsub (f u) (f v)
      exact ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr
        (.inr (Network.mem_addTopSame_top.mpr (.inr (h1.1 hs))))), h1.2.trans h2.2⟩
    have hd' : drDom a ∈ N'.top (f' x) (f' x) :=
      (hsub (f x) (f x)).1
        (Network.mem_addTopSame_top.mpr
          (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))))
    have hr' : drRan a ∈ N'.top (f' y) (f' y) :=
      (hsub (f y) (f y)).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
    exact ⟨(), f',
      Network.embeds_addTopSame_of_embeds (Network.embeds_addTopSame_of_embeds hf' hd') hr'⟩
  | dom x a h =>
    refine ⟨.dom (f x) a ((hf x x).1 h), fun c₂ N' hExt ↦ ?_⟩
    cases c₂ with
    | some y₂ =>
      rcases hExt with ⟨hle, hsub⟩
      dsimp only [applyChoice, Network.addTop] at hle hsub
      let f' : Fin N₁.size ↪ Fin N'.size := f.trans (Fin.castLEEmb hle)
      have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
          N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
        intro u v
        have h1 := hf u v
        have h2 := hsub (f u) (f v)
        exact ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr (.inr (h1.1 hs))),
          h1.2.trans h2.2⟩
      have ha' : a ∈ N'.top (f' x) (y₂.castLE hle) :=
        (hsub (f x) y₂).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact pullback_dom_target f' hf' (y₂.castLE hle) ha' h
    | none =>
      rcases hExt with ⟨hle, hsub⟩
      dsimp only [applyChoice, Network.addTop] at hle hsub
      let f' : Fin N₁.size ↪ Fin N'.size :=
        (f.trans Fin.castSuccEmb).trans (Fin.castLEEmb hle)
      have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
          N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
        intro u v
        have h1 := hf u v
        have h2 := hsub (f u).castSucc (f v).castSucc
        refine ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr (.inr ?_)),
          fun s hs ↦ h2.2 ?_⟩
        · rw [Network.addNode_top_castSucc]; exact h1.1 hs
        · change s ∈ N₂.addNode.bot (f u).castSucc (f v).castSucc
          rw [Network.addNode_bot_castSucc]; exact h1.2 hs
      have ha' : a ∈ N'.top (f' x) ((Fin.last N₂.size).castLE hle) :=
        (hsub (f x).castSucc (Fin.last N₂.size)).1
          (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact pullback_dom_target f' hf' ((Fin.last N₂.size).castLE hle) ha' h
  | ran y a h =>
    refine ⟨.ran (f y) a ((hf y y).1 h), fun c₂ N' hExt ↦ ?_⟩
    cases c₂ with
    | some x₂ =>
      rcases hExt with ⟨hle, hsub⟩
      dsimp only [applyChoice, Network.addTop] at hle hsub
      let f' : Fin N₁.size ↪ Fin N'.size := f.trans (Fin.castLEEmb hle)
      have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
          N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
        intro u v
        have h1 := hf u v
        have h2 := hsub (f u) (f v)
        exact ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr (.inr (h1.1 hs))),
          h1.2.trans h2.2⟩
      have ha' : a ∈ N'.top (x₂.castLE hle) (f' y) :=
        (hsub x₂ (f y)).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact pullback_ran_target f' hf' (x₂.castLE hle) ha' h
    | none =>
      rcases hExt with ⟨hle, hsub⟩
      dsimp only [applyChoice, Network.addTop] at hle hsub
      let f' : Fin N₁.size ↪ Fin N'.size :=
        (f.trans Fin.castSuccEmb).trans (Fin.castLEEmb hle)
      have hf' : ∀ u v, N₁.top u v ⊆ N'.top (f' u) (f' v) ∧
          N₁.bot u v ⊆ N'.bot (f' u) (f' v) := by
        intro u v
        have h1 := hf u v
        have h2 := hsub (f u).castSucc (f v).castSucc
        refine ⟨fun s hs ↦ h2.1 (Network.mem_addTopSame_top.mpr (.inr ?_)),
          fun s hs ↦ h2.2 ?_⟩
        · rw [Network.addNode_top_castSucc]; exact h1.1 hs
        · change s ∈ N₂.addNode.bot (f u).castSucc (f v).castSucc
          rw [Network.addNode_bot_castSucc]; exact h1.2 hs
      have ha' : a ∈ N'.top ((Fin.last N₂.size).castLE hle) (f' y) :=
        (hsub (Fin.last N₂.size) (f y).castSucc).1
          (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact pullback_ran_target f' hf' ((Fin.last N₂.size).castLE hle) ha' h

/-- General survival on `N₂` implies conservative survival on any `N₁` embedding into `N₂`
(`main.tex:258`). -/
theorem CanSurvive.to_conservative_of_embeds {n : ℕ} {N₁ N₂ : Network S}
    (h : CanSurvive n N₂) (he : N₁.Embeds N₂) : CanSurviveConservative n N₁ := by
  induction n generalizing N₁ N₂ with
  | zero => exact h.of_embeds he
  | succ n ih =>
    refine ⟨h.1.of_embeds he, fun m₁ ↦ ?_⟩
    obtain ⟨m₂, hpull⟩ := pullback_move_embeds he m₁
    obtain ⟨c₂, N', hExt, hSurv⟩ := h.2 m₂
    obtain ⟨c₁, hEmb⟩ := hpull c₂ N' hExt
    exact ⟨c₁, ih hSurv hEmb⟩

/-- General survival and conservative survival coincide (`main.tex:258`). -/
theorem canSurvive_iff_conservative (n : ℕ) (N : Network S) :
    CanSurvive n N ↔ CanSurviveConservative n N :=
  ⟨fun h ↦ h.to_conservative_of_embeds (Network.Embeds.refl N),
    CanSurviveConservative.to_canSurvive⟩

/-- Eloise has a winning strategy in `Γ_n(S)` iff she has a conservative winning strategy
(`main.tex:258`). -/
theorem hasWinningStrategyFin_iff_conservative (n : ℕ) :
    HasWinningStrategyFin S n ↔ HasWinningStrategyFinConservative S n := by
  constructor
  · intro h a b hab
    obtain ⟨c, N₀, hExt, hSurv⟩ := h a b hab
    exact ⟨c, hSurv.to_conservative_of_embeds hExt.embeds⟩
  · intro h a b hab
    obtain ⟨c, hSurv⟩ := h a b hab
    exact ⟨c, initNetwork a b c, Network.Extends.refl _, hSurv.to_canSurvive⟩

/-! ### Infinite-Round Game `Γ_ω(S)` -/

end GameDefs

/-- A strategy for Eloise in the infinite-round game `Γ_ω(S)` (`main.tex:148-225`). -/
structure GameStrategy (S : Type u) [drLang.Structure S] where
  /-- Initialisation response `N₀` to Abelard's choice `a ≠ b`. -/
  init : ∀ a b : S, a ≠ b → Network S
  /-- Response `N_{k+1}` to a legal Abelard move on `N_k`. -/
  answer : ∀ N : Network S, AbelardMove N → Network S

/-- Networks reachable under a strategy `σ`. -/
inductive GameStrategy.Reachable {S : Type u} [drLang.Structure S] (σ : GameStrategy S) :
    Network S → Prop
  /-- Any initial network played by `σ`. -/
  | init (a b : S) (hab : a ≠ b) : σ.Reachable (σ.init a b hab)
  /-- Any response played by `σ` from a reachable network. -/
  | answer {N : Network S} (m : AbelardMove N) : σ.Reachable N → σ.Reachable (σ.answer N m)

/-- A strategy `σ` for `Γ_ω(S)` is winning iff every initial network and every move response is a
legal extension and every reachable network is consistent (`main.tex:148-216`). -/
structure GameStrategy.IsWinning {S : Type u} [drLang.Structure S] (σ : GameStrategy S) : Prop where
  /-- Every initial play extends one of the four initial networks. -/
  init_legal : ∀ (a b : S) (hab : a ≠ b),
    ∃ c : InitChoice, (initNetwork a b c).Extends (σ.init a b hab)
  /-- Every move response extends a conservative choice for that move. -/
  answer_legal : ∀ (N : Network S) (m : AbelardMove N), σ.Reachable N →
    ∃ c : EloiseChoice m, (applyChoice m c).Extends (σ.answer N m)
  /-- Every reachable network is consistent. -/
  consistent : ∀ N : Network S, σ.Reachable N → N.Consistent

/-- Eloise has a winning strategy in `Γ_ω(S)` (`main.tex:220`). -/
def HasWinningStrategyOmega (S : Type u) [drLang.Structure S] : Prop :=
  ∃ σ : GameStrategy S, σ.IsWinning

section GameDefs

variable {S : Type u} [drLang.Structure S]

/-- Characterization of `HasWinningStrategyOmega`. -/
theorem hasWinningStrategyOmega_iff :
    HasWinningStrategyOmega S ↔ ∃ σ : GameStrategy S, σ.IsWinning := .rfl

/-- Positional characterization of `HasWinningStrategyOmega`: Eloise has a winning strategy in
`Γ_ω(S)` iff there exists a set `W` of consistent networks containing a valid opening for every
`a ≠ b` and closed under legal responses to every Abelard move. -/
theorem hasWinningStrategyOmega_iff_winningSet :
    HasWinningStrategyOmega S ↔
      ∃ W : Set (Network S),
        (∀ N ∈ W, N.Consistent) ∧
        (∀ a b : S, a ≠ b →
          ∃ c : InitChoice, ∃ N₀ ∈ W, (initNetwork a b c).Extends N₀) ∧
        (∀ N ∈ W, ∀ m : AbelardMove N,
          ∃ c : EloiseChoice m, ∃ N' ∈ W, (applyChoice m c).Extends N') := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨{N | σ.Reachable N}, fun N hN ↦ hσ.consistent N hN, ?_, ?_⟩
    · intro a b hab
      obtain ⟨c, hc⟩ := hσ.init_legal a b hab
      exact ⟨c, σ.init a b hab, .init a b hab, hc⟩
    · intro N hN m
      obtain ⟨c, hc⟩ := hσ.answer_legal N m hN
      exact ⟨c, σ.answer N m, .answer m hN, hc⟩
  · rintro ⟨W, hCons, hInit, hStep⟩
    classical
    let σ : GameStrategy S :=
      { init := fun a b hab ↦
          let h := hInit a b hab
          Classical.choose (Classical.choose_spec h)
        answer := fun N m ↦
          if hN : N ∈ W then
            let h := hStep N hN m
            Classical.choose (Classical.choose_spec h)
          else N }
    have hReach : ∀ N, σ.Reachable N → N ∈ W := by
      intro N hR
      induction hR with
      | init a b hab =>
        exact (Classical.choose_spec (Classical.choose_spec (hInit a b hab))).1
      | answer m hR ih =>
        dsimp only [σ]
        simp only [ih, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hStep _ ih m))).1
    refine ⟨σ, ?_, ?_, fun N hR ↦ hCons N (hReach N hR)⟩
    · intro a b hab
      exact ⟨Classical.choose (hInit a b hab),
        (Classical.choose_spec (Classical.choose_spec (hInit a b hab))).2⟩
    · intro N m hR
      have hN : N ∈ W := hReach N hR
      refine ⟨Classical.choose (hStep N hN m), ?_⟩
      dsimp only [σ]
      simp only [hN, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hStep N hN m))).2

/-- A winning strategy in `Γ_ω(S)` yields a winning strategy in `Γ_n(S)` for every `n`. -/
theorem HasWinningStrategyOmega.to_fin (h : HasWinningStrategyOmega S) (n : ℕ) :
    HasWinningStrategyFin S n := by
  obtain ⟨W, hCons, hInit, hStep⟩ := hasWinningStrategyOmega_iff_winningSet.mp h
  have hSurv : ∀ k N, N ∈ W → CanSurvive k N := by
    intro k
    induction k with
    | zero => exact fun N hN ↦ hCons N hN
    | succ k ih =>
      intro N hN
      refine ⟨hCons N hN, fun m ↦ ?_⟩
      obtain ⟨c, N', hN', hExt⟩ := hStep N hN m
      exact ⟨c, N', hExt, ih N' hN'⟩
  intro a b hab
  obtain ⟨c, N₀, hN₀, hExt⟩ := hInit a b hab
  exact ⟨c, N₀, hExt, hSurv n N₀ hN₀⟩

private theorem exists_ge_of_infinite_fiber {α : Type*} {f : ℕ → α} {c : α}
    (hc : Infinite (f ⁻¹' {c})) (n : ℕ) : ∃ m ≥ n, f m = c := by
  by_contra h
  push Not at h
  have hfin : Finite (f ⁻¹' {c}) :=
    Finite.of_injective
      (f := fun m : f ⁻¹' {c} ↦ (⟨m.1, lt_of_not_ge fun hge ↦ h m.1 hge m.2⟩ : Fin n))
      (fun a b hab ↦ Subtype.ext (congrArg Fin.val hab))
  exact not_finite (f ⁻¹' {c})

/-- Because Eloise has only finitely many conservative responses to each move, having a winning
strategy in `Γ_n(S)` for all `n < ω` implies having a winning strategy in `Γ_ω(S)`
(`main.tex:258`). -/
theorem hasWinningStrategyOmega_of_forall_fin (h : ∀ n : ℕ, HasWinningStrategyFin S n) :
    HasWinningStrategyOmega S := by
  have hc : ∀ n : ℕ, HasWinningStrategyFinConservative S n :=
    fun n ↦ (hasWinningStrategyFin_iff_conservative n).mp (h n)
  rw [hasWinningStrategyOmega_iff_winningSet]
  refine ⟨{N | ∀ n : ℕ, CanSurviveConservative n N}, fun N hN ↦ hN 0, ?_, ?_⟩
  · intro a b hab
    let f : ℕ → InitChoice := fun n ↦ Classical.choose (hc n a b hab)
    have hf : ∀ n, CanSurviveConservative n (initNetwork a b (f n)) :=
      fun n ↦ Classical.choose_spec (hc n a b hab)
    obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber f
    refine ⟨c, initNetwork a b c, ?_, Network.Extends.refl _⟩
    intro n
    obtain ⟨m, hnm, hm_eq⟩ := exists_ge_of_infinite_fiber hc_inf n
    have hcm : CanSurviveConservative m (initNetwork a b c) := by
      rw [← hm_eq]
      exact hf m
    exact hcm.mono hnm
  · intro N hN mv
    let f : ℕ → EloiseChoice mv := fun n ↦ Classical.choose ((hN (n + 1)).2 mv)
    have hf : ∀ n, CanSurviveConservative n (applyChoice mv (f n)) :=
      fun n ↦ Classical.choose_spec ((hN (n + 1)).2 mv)
    obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber f
    refine ⟨c, applyChoice mv c, ?_, Network.Extends.refl _⟩
    intro n
    obtain ⟨m, hnm, hm_eq⟩ := exists_ge_of_infinite_fiber hc_inf n
    have hcm : CanSurviveConservative m (applyChoice mv c) := by
      rw [← hm_eq]
      exact hf m
    exact hcm.mono hnm

end GameDefs

end Papers.arxiv_2106_02709
