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

public import Papers.arxiv_2106_02709.Networks
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Representation by Games (Lemma 1)

Formalization of Lemma 1 (`lem:winStrat`, `main.tex:218-225`) of Jaš Šemrl, *Domain Range
Semigroups and Finite Representations* (`arXiv:2106.02709`): a countable `{D, R, *}`-structure is
representable if and only if Eloise has a winning strategy in `Γ_ω(S)`.

## Main results

* `Papers.arxiv_2106_02709.DRRepresentation.hasWinningStrategyOmega`: any `{D, R, *}`-structure
  admitting a representation over an arbitrary base `X : Type v` yields a winning strategy in
  `Γ_ω(S)` (`main.tex:224`).
* `Papers.arxiv_2106_02709.representable_iff_hasWinningStrategyOmega`: Lemma 1 (`lem:winStrat`,
  `main.tex:218-225`).
-/

public section

namespace Papers.arxiv_2106_02709

open FirstOrder SetRel

universe u v

section Realised

variable {S : Type u} [drLang.Structure S]

/-! ### Forward Direction: Representable Implies `Γ_ω` Win -/

/-- A network `N` is faithfully realised inside a `{D, R, *}`-representation `θ` if there is an
injective valuation `f : Fin N.size ↪ X` sending `⊤` labels into `θ` and `⊥` labels outside `θ`. -/
private def RealisedIn {X : Type v} (θ : DRRepresentation S X) (N : Network S) : Prop :=
  ∃ f : Fin N.size ↪ X,
    (∀ x y : Fin N.size, ∀ s ∈ N.top x y, (f x, f y) ∈ θ s) ∧
    (∀ x y : Fin N.size, ∀ s ∈ N.bot x y, (f x, f y) ∉ θ s)

private theorem RealisedIn.consistent {X : Type v} {θ : DRRepresentation S X} {N : Network S}
    (h : RealisedIn θ N) : N.Consistent := by
  rcases h with ⟨f, htop, hbot⟩
  rw [Network.consistent_iff]
  refine ⟨fun x y s hs hsb ↦ hbot x y s hsb (htop x y s hs), ?_⟩
  intro x y s t hs hdr
  have hmem := htop x y s hs
  rcases hdr with rfl | rfl
  · rw [θ.coe_dom] at hmem
    exact f.injective (eq_of_mem_relDom hmem)
  · rw [θ.coe_ran] at hmem
    exact f.injective (eq_of_mem_relRan hmem)

private def extendVal {k : ℕ} {X : Type v} (f : Fin k ↪ X) (v₀ : X) (hv : ∀ i, f i ≠ v₀) :
    Fin (k + 1) ↪ X where
  toFun j := if hj : j.1 < k then f ⟨j.1, hj⟩ else v₀
  inj' := by
    intro j₁ j₂ h
    by_cases h₁ : j₁.1 < k <;> by_cases h₂ : j₂.1 < k
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have heq : (⟨j₁.1, h₁⟩ : Fin k) = ⟨j₂.1, h₂⟩ := f.injective h
      exact Fin.ext (congrArg (Fin.val (n := k)) heq)
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact (hv ⟨j₁.1, h₁⟩ h).elim
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact (hv ⟨j₂.1, h₂⟩ h.symm).elim
    · exact Fin.ext (by omega)

private theorem extendVal_castSucc {k : ℕ} {X : Type v} (f : Fin k ↪ X) (v₀ : X)
    (hv : ∀ i, f i ≠ v₀) (i : Fin k) : extendVal f v₀ hv i.castSucc = f i := by
  change (if hj : i.1 < k then f ⟨i.1, hj⟩ else v₀) = f i
  simp [i.isLt]

private theorem extendVal_last {k : ℕ} {X : Type v} (f : Fin k ↪ X) (v₀ : X)
    (hv : ∀ i, f i ≠ v₀) : extendVal f v₀ hv (Fin.last k) = v₀ := by
  change (if hj : k < k then f ⟨k, hj⟩ else v₀) = v₀
  simp

private theorem realised_addNode_extendVal {X : Type v} {θ : DRRepresentation S X} {N : Network S}
    {f : Fin N.size ↪ X}
    (htop : ∀ x y, ∀ s ∈ N.top x y, (f x, f y) ∈ θ s)
    (hbot : ∀ x y, ∀ s ∈ N.bot x y, (f x, f y) ∉ θ s)
    (v₀ : X) (hv : ∀ i, f i ≠ v₀) :
    (∀ x y, ∀ s ∈ N.addNode.top x y, (extendVal f v₀ hv x, extendVal f v₀ hv y) ∈ θ s) ∧
    (∀ x y, ∀ s ∈ N.addNode.bot x y, (extendVal f v₀ hv x, extendVal f v₀ hv y) ∉ θ s) := by
  constructor
  · intro x y s hs
    by_cases hx : x.1 < N.size <;> by_cases hy : y.1 < N.size
    · have hgx : extendVal f v₀ hv x = f ⟨x.1, hx⟩ := by
        change (if hj : x.1 < N.size then f ⟨x.1, hj⟩ else v₀) = f ⟨x.1, hx⟩
        simp [hx]
      have hgy : extendVal f v₀ hv y = f ⟨y.1, hy⟩ := by
        change (if hj : y.1 < N.size then f ⟨y.1, hj⟩ else v₀) = f ⟨y.1, hy⟩
        simp [hy]
      rw [hgx, hgy]
      rw [Network.addNode_top_eq] at hs
      simp only [hx, hy, ↓reduceDIte] at hs
      exact htop ⟨x.1, hx⟩ ⟨y.1, hy⟩ s hs
    · rw [Network.addNode_top_eq] at hs; simp [hx, hy] at hs
    · rw [Network.addNode_top_eq] at hs; simp [hx] at hs
    · rw [Network.addNode_top_eq] at hs; simp [hx] at hs
  · intro x y s hs
    by_cases hx : x.1 < N.size <;> by_cases hy : y.1 < N.size
    · have hgx : extendVal f v₀ hv x = f ⟨x.1, hx⟩ := by
        change (if hj : x.1 < N.size then f ⟨x.1, hj⟩ else v₀) = f ⟨x.1, hx⟩
        simp [hx]
      have hgy : extendVal f v₀ hv y = f ⟨y.1, hy⟩ := by
        change (if hj : y.1 < N.size then f ⟨y.1, hj⟩ else v₀) = f ⟨y.1, hy⟩
        simp [hy]
      rw [hgx, hgy]
      rw [Network.addNode_bot_eq] at hs
      simp only [hx, hy, ↓reduceDIte] at hs
      exact hbot ⟨x.1, hx⟩ ⟨y.1, hy⟩ s hs
    · rw [Network.addNode_bot_eq] at hs; simp [hx, hy] at hs
    · rw [Network.addNode_bot_eq] at hs; simp [hx] at hs
    · rw [Network.addNode_bot_eq] at hs; simp [hx] at hs

private theorem realised_addTopSame {X : Type v} {θ : DRRepresentation S X} {N : Network S}
    {f : Fin N.size ↪ X}
    (htop : ∀ u v, ∀ s ∈ N.top u v, (f u, f v) ∈ θ s)
    (hbot : ∀ u v, ∀ s ∈ N.bot u v, (f u, f v) ∉ θ s)
    {x y : Fin N.size} {a : S} (ha : (f x, f y) ∈ θ a) :
    (∀ u v, ∀ s ∈ (N.addTopSame x y a).top u v, (f u, f v) ∈ θ s) ∧
    (∀ u v, ∀ s ∈ (N.addTopSame x y a).bot u v, (f u, f v) ∉ θ s) := by
  refine ⟨fun u v s hs ↦ ?_, hbot⟩
  rcases Network.mem_addTopSame_top.mp hs with ⟨hu, hv, hsa⟩ | hs
  · rw [hu, hv, hsa]; exact ha
  · exact htop u v s hs

private theorem realised_addBotSame {X : Type v} {θ : DRRepresentation S X} {N : Network S}
    {f : Fin N.size ↪ X}
    (htop : ∀ u v, ∀ s ∈ N.top u v, (f u, f v) ∈ θ s)
    (hbot : ∀ u v, ∀ s ∈ N.bot u v, (f u, f v) ∉ θ s)
    {x y : Fin N.size} {a : S} (ha : (f x, f y) ∉ θ a) :
    (∀ u v, ∀ s ∈ (N.addBotSame x y a).top u v, (f u, f v) ∈ θ s) ∧
    (∀ u v, ∀ s ∈ (N.addBotSame x y a).bot u v, (f u, f v) ∉ θ s) := by
  refine ⟨htop, fun u v s hs ↦ ?_⟩
  rcases Network.mem_addBotSame_bot.mp hs with ⟨hu, hv, hsa⟩ | hs
  · rw [hu, hv, hsa]; exact ha
  · exact hbot u v s hs

private theorem realised_netRef {X : Type v} {θ : DRRepresentation S X} {a b : S} {u : X}
    (ha : (u, u) ∈ θ a) (hb : (u, u) ∉ θ b) : RealisedIn θ (netRef a b) := by
  let f : Fin 1 ↪ X := ⟨fun _ ↦ u, fun i j _ ↦ Subsingleton.elim i j⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y s hs
    rw [netRef_top] at hs
    rw [Set.mem_singleton_iff.mp hs]; exact ha
  · intro x y s hs
    rw [netRef_bot] at hs
    rw [Set.mem_singleton_iff.mp hs]; exact hb

private theorem realised_netNRef {X : Type v} {θ : DRRepresentation S X} {a b : S} {u v : X}
    (huv : u ≠ v) (ha : (u, v) ∈ θ a) (hb : (u, v) ∉ θ b) : RealisedIn θ (netNRef a b) := by
  let f : Fin 2 ↪ X :=
    ⟨fun i ↦ if i = 0 then u else v, by
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact (huv (by simpa using hij)).elim
      | ⟨1, _⟩, ⟨0, _⟩ => exact (huv (by simpa using hij.symm)).elim
      | ⟨1, _⟩, ⟨1, _⟩ => rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y s hs
    rw [netNRef_top] at hs
    by_cases hxy : x.1 = 0 ∧ y.1 = 1
    · rcases hxy with ⟨hx0, hy1⟩
      have hx' : (⟨x.1, x.2⟩ : Fin 2) = (0 : Fin 2) := Fin.ext hx0
      have hy' : (⟨y.1, y.2⟩ : Fin 2) = (1 : Fin 2) := Fin.ext hy1
      simp only [hx0, hy1, and_self, ↓reduceIte, Set.mem_singleton_iff] at hs
      change (f ⟨x.1, x.2⟩, f ⟨y.1, y.2⟩) ∈ θ s
      rw [hs, hx', hy']; exact ha
    · simp [hxy] at hs
  · intro x y s hs
    rw [netNRef_bot] at hs
    by_cases hxy : x.1 = 0 ∧ y.1 = 1
    · rcases hxy with ⟨hx0, hy1⟩
      have hx' : (⟨x.1, x.2⟩ : Fin 2) = (0 : Fin 2) := Fin.ext hx0
      have hy' : (⟨y.1, y.2⟩ : Fin 2) = (1 : Fin 2) := Fin.ext hy1
      simp only [hx0, hy1, and_self, ↓reduceIte, Set.mem_singleton_iff] at hs
      change (f ⟨x.1, x.2⟩, f ⟨y.1, y.2⟩) ∉ θ s
      rw [hs, hx', hy']; exact hb
    · simp [hxy] at hs

/-- Any `{D, R, *}`-representation over an arbitrary base `X : Type v` yields a winning strategy
for Eloise in `Γ_ω(S)` (`main.tex:224`, forward direction of Lemma 1). -/
theorem DRRepresentation.hasWinningStrategyOmega {X : Type v} (θ : DRRepresentation S X) :
    HasWinningStrategyOmega S := by
  classical
  rw [hasWinningStrategyOmega_iff_winningSet]
  refine ⟨{N | RealisedIn θ N}, fun N hN ↦ hN.consistent, ?_, ?_⟩
  · -- Initialisation: pick a pair `(u, v) ∈ X × X` separating `θ a` and `θ b`.
    intro a b hab
    have hne : θ a ≠ θ b := fun heq ↦ hab (θ.coe_injective heq)
    have hsep : (∃ p, p ∈ θ a ∧ p ∉ θ b) ∨ (∃ p, p ∈ θ b ∧ p ∉ θ a) := by
      by_contra h
      push Not at h
      apply hne
      ext p
      exact ⟨h.1 p, h.2 p⟩
    rcases hsep with ⟨⟨u, v⟩, hu, hv⟩ | ⟨⟨u, v⟩, hu, hv⟩
    · by_cases huv : u = v
      · subst huv
        exact ⟨.refAB, netRef a b, realised_netRef hu hv, Network.Extends.refl _⟩
      · exact ⟨.nrefAB, netNRef a b, realised_netNRef huv hu hv, Network.Extends.refl _⟩
    · by_cases huv : u = v
      · subst huv
        exact ⟨.refBA, netRef b a, realised_netRef hu hv, Network.Extends.refl _⟩
      · exact ⟨.nrefBA, netNRef b a, realised_netNRef huv hu hv, Network.Extends.refl _⟩
  · -- Step preservation for each of the six Abelard moves.
    rintro N ⟨f, htop, hbot⟩ mv
    cases mv with
    | witness x z a b h =>
      have hmem := htop x z (drComp a b) h
      rw [θ.coe_comp, mem_relDComp_iff] at hmem
      obtain ⟨⟨v₀, hxa, hbz⟩, _⟩ := hmem
      by_cases hv : ∃ y : Fin N.size, f y = v₀
      · rcases hv with ⟨y, rfl⟩
        have h1 := realised_addTopSame htop hbot hxa
        have h2 := realised_addTopSame h1.1 h1.2 hbz
        exact ⟨some y, applyChoice (.witness x z a b h) (some y), ⟨f, h2.1, h2.2⟩,
          Network.Extends.refl _⟩
      · push Not at hv
        let g := extendVal f v₀ hv
        have hg := realised_addNode_extendVal htop hbot v₀ hv
        have hxa' : (g x.castSucc, g (Fin.last N.size)) ∈ θ a := by
          rw [extendVal_castSucc, extendVal_last]; exact hxa
        have hbz' : (g (Fin.last N.size), g z.castSucc) ∈ θ b := by
          rw [extendVal_last, extendVal_castSucc]; exact hbz
        have h1 := realised_addTopSame hg.1 hg.2 (x := x.castSucc) (y := Fin.last N.size)
          (a := a) hxa'
        have h2 := realised_addTopSame h1.1 h1.2 (x := Fin.last N.size) (y := z.castSucc)
          (a := b) hbz'
        exact ⟨none, applyChoice (.witness x z a b h) none, ⟨g, h2.1, h2.2⟩,
          Network.Extends.refl _⟩
    | compDom x y z a b ha hab =>
      have hha := htop x y a ha
      have hhab := htop x z (drComp a b) hab
      rw [θ.coe_comp, mem_relDComp_iff] at hhab
      have hdb : (f y, f y) ∈ θ (drDom b) := by
        rw [θ.coe_dom, mem_relDom_diag_iff]
        exact hhab.2 (f y) hha
      have h1 := realised_addTopSame htop hbot hdb
      exact ⟨(), applyChoice (.compDom x y z a b ha hab) (), ⟨f, h1.1, h1.2⟩,
        Network.Extends.refl _⟩
    | comp x y z a b ha hb =>
      have hha := htop x y a ha
      have hhb := htop y z b hb
      by_cases hdom : ∀ w : X, (f x, w) ∈ θ a → ∃ u, (w, u) ∈ θ b
      · have hcomp : (f x, f z) ∈ θ (drComp a b) := by
          rw [θ.coe_comp, mem_relDComp_iff]
          exact ⟨⟨f y, hha, hhb⟩, hdom⟩
        have h1 := realised_addTopSame htop hbot hcomp
        exact ⟨none, applyChoice (.comp x y z a b ha hb) none, ⟨f, h1.1, h1.2⟩,
          Network.Extends.refl _⟩
      · push Not at hdom
        obtain ⟨v₀, hxv₀, hv₀ndom⟩ := hdom
        have hv₀not : (v₀, v₀) ∉ θ (drDom b) := by
          rw [θ.coe_dom, mem_relDom_diag_iff]
          rintro ⟨u, hu⟩
          exact hv₀ndom u hu
        by_cases hv : ∃ w : Fin N.size, f w = v₀
        · rcases hv with ⟨w, rfl⟩
          have h1 := realised_addTopSame htop hbot hxv₀
          have h2 := realised_addBotSame h1.1 h1.2 hv₀not
          exact ⟨some (some w), applyChoice (.comp x y z a b ha hb) (some (some w)),
            ⟨f, h2.1, h2.2⟩, Network.Extends.refl _⟩
        · push Not at hv
          let g := extendVal f v₀ hv
          have hg := realised_addNode_extendVal htop hbot v₀ hv
          have hxv' : (g x.castSucc, g (Fin.last N.size)) ∈ θ a := by
            rw [extendVal_castSucc, extendVal_last]; exact hxv₀
          have hnot' : (g (Fin.last N.size), g (Fin.last N.size)) ∉ θ (drDom b) := by
            rw [extendVal_last]; exact hv₀not
          have h1 := realised_addTopSame hg.1 hg.2 (x := x.castSucc) (y := Fin.last N.size)
            (a := a) hxv'
          have h2 := realised_addBotSame h1.1 h1.2 (x := Fin.last N.size) (y := Fin.last N.size)
            (a := drDom b) hnot'
          exact ⟨some none, applyChoice (.comp x y z a b ha hb) (some none),
            ⟨g, h2.1, h2.2⟩, Network.Extends.refl _⟩
    | domRan x y a ha =>
      have hha := htop x y a ha
      have hd : (f x, f x) ∈ θ (drDom a) := by
        rw [θ.coe_dom, mem_relDom_diag_iff]
        exact ⟨f y, hha⟩
      have hr : (f y, f y) ∈ θ (drRan a) := by
        rw [θ.coe_ran, mem_relRan_diag_iff]
        exact ⟨f x, hha⟩
      have h1 := realised_addTopSame htop hbot hd
      have h2 := realised_addTopSame h1.1 h1.2 hr
      exact ⟨(), applyChoice (.domRan x y a ha) (), ⟨f, h2.1, h2.2⟩, Network.Extends.refl _⟩
    | dom x a h =>
      have hmem := htop x x (drDom a) h
      rw [θ.coe_dom, mem_relDom_diag_iff] at hmem
      obtain ⟨v₀, hxv₀⟩ := hmem
      by_cases hv : ∃ y : Fin N.size, f y = v₀
      · rcases hv with ⟨y, rfl⟩
        have h1 := realised_addTopSame htop hbot hxv₀
        exact ⟨some y, applyChoice (.dom x a h) (some y), ⟨f, h1.1, h1.2⟩, Network.Extends.refl _⟩
      · push Not at hv
        let g := extendVal f v₀ hv
        have hg := realised_addNode_extendVal htop hbot v₀ hv
        have hxv' : (g x.castSucc, g (Fin.last N.size)) ∈ θ a := by
          rw [extendVal_castSucc, extendVal_last]; exact hxv₀
        have h1 := realised_addTopSame hg.1 hg.2 (x := x.castSucc) (y := Fin.last N.size)
          (a := a) hxv'
        exact ⟨none, applyChoice (.dom x a h) none, ⟨g, h1.1, h1.2⟩, Network.Extends.refl _⟩
    | ran y a h =>
      have hmem := htop y y (drRan a) h
      rw [θ.coe_ran, mem_relRan_diag_iff] at hmem
      obtain ⟨v₀, hv₀y⟩ := hmem
      by_cases hv : ∃ x : Fin N.size, f x = v₀
      · rcases hv with ⟨x, rfl⟩
        have h1 := realised_addTopSame htop hbot hv₀y
        exact ⟨some x, applyChoice (.ran y a h) (some x), ⟨f, h1.1, h1.2⟩, Network.Extends.refl _⟩
      · push Not at hv
        let g := extendVal f v₀ hv
        have hg := realised_addNode_extendVal htop hbot v₀ hv
        have hvy' : (g (Fin.last N.size), g y.castSucc) ∈ θ a := by
          rw [extendVal_last, extendVal_castSucc]; exact hv₀y
        have h1 := realised_addTopSame hg.1 hg.2 (x := Fin.last N.size) (y := y.castSucc)
          (a := a) hvy'
        exact ⟨none, applyChoice (.ran y a h) none, ⟨g, h1.1, h1.2⟩, Network.Extends.refl _⟩

/-! ### Backward Direction: `Γ_ω` Win Implies Representable for Countable Structures -/

private inductive MoveSpec (S : Type u) : Type u
  | witness (x z : ℕ) (a b : S)
  | compDom (x y z : ℕ) (a b : S)
  | comp (x y z : ℕ) (a b : S)
  | domRan (x y : ℕ) (a : S)
  | dom (x : ℕ) (a : S)
  | ran (y : ℕ) (a : S)

omit [drLang.Structure S] in
private theorem countable_moveSpec [Countable S] : Countable (MoveSpec S) := by
  let enc : MoveSpec S →
      (ℕ × ℕ × S × S) ⊕ (ℕ × ℕ × ℕ × S × S) ⊕ (ℕ × ℕ × ℕ × S × S) ⊕
      (ℕ × ℕ × S) ⊕ (ℕ × S) ⊕ (ℕ × S)
    | .witness x z a b => .inl (x, z, a, b)
    | .compDom x y z a b => .inr (.inl (x, y, z, a, b))
    | .comp x y z a b => .inr (.inr (.inl (x, y, z, a, b)))
    | .domRan x y a => .inr (.inr (.inr (.inl (x, y, a))))
    | .dom x a => .inr (.inr (.inr (.inr (.inl (x, a)))))
    | .ran y a => .inr (.inr (.inr (.inr (.inr (y, a)))))
  refine Function.Injective.countable (f := enc) ?_
  intro m₁ m₂ h
  cases m₁ <;> cases m₂ <;> simp_all [enc]

/-- Decode a scheduled `MoveSpec` into an applicable `AbelardMove N`, if its preconditions hold. -/
private noncomputable def tryDecodeMove (N : Network S) (sp : MoveSpec S) :
    Option (AbelardMove N) := by
  classical
  exact match sp with
  | .witness x z a b =>
      if h : ∃ (hx : x < N.size) (hz : z < N.size), drComp a b ∈ N.top ⟨x, hx⟩ ⟨z, hz⟩ then
        some (.witness ⟨x, h.1⟩ ⟨z, h.2.1⟩ a b h.2.2)
      else none
  | .compDom x y z a b =>
      if h : ∃ (hx : x < N.size) (hy : y < N.size) (hz : z < N.size),
          a ∈ N.top ⟨x, hx⟩ ⟨y, hy⟩ ∧ drComp a b ∈ N.top ⟨x, hx⟩ ⟨z, hz⟩ then
        some (.compDom ⟨x, h.1⟩ ⟨y, h.2.1⟩ ⟨z, h.2.2.1⟩ a b h.2.2.2.1 h.2.2.2.2)
      else none
  | .comp x y z a b =>
      if h : ∃ (hx : x < N.size) (hy : y < N.size) (hz : z < N.size),
          a ∈ N.top ⟨x, hx⟩ ⟨y, hy⟩ ∧ b ∈ N.top ⟨y, hy⟩ ⟨z, hz⟩ then
        some (.comp ⟨x, h.1⟩ ⟨y, h.2.1⟩ ⟨z, h.2.2.1⟩ a b h.2.2.2.1 h.2.2.2.2)
      else none
  | .domRan x y a =>
      if h : ∃ (hx : x < N.size) (hy : y < N.size), a ∈ N.top ⟨x, hx⟩ ⟨y, hy⟩ then
        some (.domRan ⟨x, h.1⟩ ⟨y, h.2.1⟩ a h.2.2)
      else none
  | .dom x a =>
      if h : ∃ (hx : x < N.size), drDom a ∈ N.top ⟨x, hx⟩ ⟨x, hx⟩ then
        some (.dom ⟨x, h.1⟩ a h.2)
      else none
  | .ran y a =>
      if h : ∃ (hy : y < N.size), drRan a ∈ N.top ⟨y, hy⟩ ⟨y, hy⟩ then
        some (.ran ⟨y, h.1⟩ a h.2)
      else none

/-- Fair play chain generated by a winning strategy `σ` from `a ≠ b` using schedule `sched`. -/
private noncomputable def playChain (σ : GameStrategy S) (sched : ℕ → MoveSpec S)
    (a b : S) (hab : a ≠ b) : ℕ → Network S
  | 0 => σ.init a b hab
  | k + 1 =>
      let prev := playChain σ sched a b hab k
      match tryDecodeMove prev (sched k) with
      | some m => σ.answer prev m
      | none => prev

private theorem playChain_reachable (σ : GameStrategy S) (sched : ℕ → MoveSpec S)
    (a b : S) (hab : a ≠ b) (k : ℕ) : σ.Reachable (playChain σ sched a b hab k) := by
  induction k with
  | zero => exact .init a b hab
  | succ k ih =>
    dsimp only [playChain]
    cases h : tryDecodeMove (playChain σ sched a b hab k) (sched k) with
    | none => exact ih
    | some m => exact .answer m ih

private theorem playChain_extends_step (σ : GameStrategy S) (hσ : σ.IsWinning)
    (sched : ℕ → MoveSpec S) (a b : S) (hab : a ≠ b) (k : ℕ) :
    (playChain σ sched a b hab k).Extends (playChain σ sched a b hab (k + 1)) := by
  dsimp only [playChain]
  cases h : tryDecodeMove (playChain σ sched a b hab k) (sched k) with
  | none => exact Network.Extends.refl _
  | some m =>
    obtain ⟨c, hc⟩ := hσ.answer_legal _ m (playChain_reachable σ sched a b hab k)
    exact (extends_applyChoice m c).trans hc

private theorem playChain_extends_le (σ : GameStrategy S) (hσ : σ.IsWinning)
    (sched : ℕ → MoveSpec S) (a b : S) (hab : a ≠ b) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (playChain σ sched a b hab k₁).Extends (playChain σ sched a b hab k₂) := by
  induction hle with
  | refl => exact Network.Extends.refl _
  | step _ ih => exact ih.trans (playChain_extends_step σ hσ sched a b hab _)

end Realised

/-- A single-pair homomorphism built as the limit network `N_ω[a ≠ b]` (`main.tex:224`). -/
private structure DRHom (S : Type u) [drLang.Structure S] (X : Type v) where
  toFun : S → SetRel X X
  map_dom : ∀ a, toFun (drDom a) = relDom (toFun a)
  map_ran : ∀ a, toFun (drRan a) = relRan (toFun a)
  map_comp : ∀ a b, toFun (drComp a b) = relDComp (toFun a) (toFun b)

section LimitRep

variable {S : Type u} [drLang.Structure S]

private theorem exists_separating_hom [Countable S] (σ : GameStrategy S) (hσ : σ.IsWinning)
    (a₀ b₀ : S) (hab₀ : a₀ ≠ b₀) :
    ∃ (X : Type) (h : DRHom S X), h.toFun a₀ ≠ h.toFun b₀ := by
  have : Countable (MoveSpec S) := countable_moveSpec
  have : Nonempty (MoveSpec S) := ⟨.dom 0 a₀⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (MoveSpec S)
  let sched : ℕ → MoveSpec S := fun k ↦ enum (Nat.unpair k).1
  have hsched : ∀ sp : MoveSpec S, ∀ k₀ : ℕ, ∃ k ≥ k₀, sched k = sp := by
    intro sp k₀
    obtain ⟨m, hm⟩ := henum sp
    refine ⟨Nat.pair m k₀, Nat.right_le_pair m k₀, ?_⟩
    simp [sched, Nat.unpair_pair, hm]
  let N : ℕ → Network S := playChain σ sched a₀ b₀ hab₀
  have hExt : ∀ {k₁ k₂}, k₁ ≤ k₂ → (N k₁).Extends (N k₂) :=
    fun hle ↦ playChain_extends_le σ hσ sched a₀ b₀ hab₀ hle
  have hCons : ∀ k, (N k).Consistent :=
    fun k ↦ hσ.consistent _ (playChain_reachable σ sched a₀ b₀ hab₀ k)
  let X : Type := {i : ℕ // ∃ k, i < (N k).size}
  let topLim (s : S) : SetRel X X :=
    {(x, y) | ∃ k, ∃ (hx : x.1 < (N k).size) (hy : y.1 < (N k).size),
      s ∈ (N k).top ⟨x.1, hx⟩ ⟨y.1, hy⟩}
  let botLim (s : S) : SetRel X X :=
    {(x, y) | ∃ k, ∃ (hx : x.1 < (N k).size) (hy : y.1 < (N k).size),
      s ∈ (N k).bot ⟨x.1, hx⟩ ⟨y.1, hy⟩}
  have hmonoTop : ∀ {k₁ k₂} (hle : k₁ ≤ k₂) {x y : ℕ}
      (hx₁ : x < (N k₁).size) (hy₁ : y < (N k₁).size) (s : S),
      s ∈ (N k₁).top ⟨x, hx₁⟩ ⟨y, hy₁⟩ →
      ∃ (hx₂ : x < (N k₂).size) (hy₂ : y < (N k₂).size),
        s ∈ (N k₂).top ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by
    intro k₁ k₂ hle x y hx₁ hy₁ s hs
    obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp (hExt hle)
    exact ⟨lt_of_lt_of_le hx₁ hsz, lt_of_lt_of_le hy₁ hsz, (hsub ⟨x, hx₁⟩ ⟨y, hy₁⟩).1 hs⟩
  have hmonoBot : ∀ {k₁ k₂} (hle : k₁ ≤ k₂) {x y : ℕ}
      (hx₁ : x < (N k₁).size) (hy₁ : y < (N k₁).size) (s : S),
      s ∈ (N k₁).bot ⟨x, hx₁⟩ ⟨y, hy₁⟩ →
      ∃ (hx₂ : x < (N k₂).size) (hy₂ : y < (N k₂).size),
        s ∈ (N k₂).bot ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by
    intro k₁ k₂ hle x y hx₁ hy₁ s hs
    obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp (hExt hle)
    exact ⟨lt_of_lt_of_le hx₁ hsz, lt_of_lt_of_le hy₁ hsz, (hsub ⟨x, hx₁⟩ ⟨y, hy₁⟩).2 hs⟩
  have hdisj : ∀ s x y, (x, y) ∈ topLim s → (x, y) ∉ botLim s := by
    rintro s x y ⟨k₁, hx₁, hy₁, htop⟩ ⟨k₂, hx₂, hy₂, hbot⟩
    let k := max k₁ k₂
    obtain ⟨hxk, hyk, htop'⟩ := hmonoTop (le_max_left k₁ k₂) hx₁ hy₁ s htop
    obtain ⟨_, _, hbot'⟩ := hmonoBot (le_max_right k₁ k₂) hx₂ hy₂ s hbot
    exact (hCons k).disjoint htop' hbot'
  have hdom : ∀ a, topLim (drDom a) = relDom (topLim a) := by
    intro a
    ext ⟨x, y⟩
    constructor
    · rintro ⟨k₀, hx₀, hy₀, hmem⟩
      have hxy : x = y :=
        Subtype.ext (congrArg Fin.val ((hCons k₀).eq_of_dom_or_ran hmem (.inl rfl)))
      subst hxy
      obtain ⟨k, hkk₀, hsp⟩ := hsched (.dom x.1 a) k₀
      obtain ⟨hxk, _, hmemk⟩ := hmonoTop hkk₀ hx₀ hy₀ (drDom a) hmem
      have hdec : tryDecodeMove (N k) (sched k) = some (.dom ⟨x.1, hxk⟩ a hmemk) := by
        simp only [hsp, tryDecodeMove]
        have hcond : ∃ (hx : x.1 < (N k).size), drDom a ∈ (N k).top ⟨x.1, hx⟩ ⟨x.1, hx⟩ :=
          ⟨hxk, hmemk⟩
        simp only [hcond, ↓reduceDIte]
      have hstep : N (k + 1) = σ.answer (N k) (.dom ⟨x.1, hxk⟩ a hmemk) := by
        change playChain σ sched a₀ b₀ hab₀ (k + 1) = _
        dsimp only [playChain]
        rw [hdec]
      obtain ⟨c, hcExt⟩ := hσ.answer_legal (N k) (.dom ⟨x.1, hxk⟩ a hmemk)
        (playChain_reachable σ sched a₀ b₀ hab₀ k)
      rw [← hstep] at hcExt
      rw [mem_relDom_diag_iff]
      cases c with
      | some w =>
        rw [applyChoice_dom, Network.addTop_some_some] at hcExt
        obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
        have hwa : a ∈ (N (k + 1)).top (Fin.castLE hsz ⟨x.1, hxk⟩) (Fin.castLE hsz w) :=
          (hsub ⟨x.1, hxk⟩ w).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        exact ⟨⟨w.1, k + 1, lt_of_lt_of_le w.2 hsz⟩, k + 1, lt_of_lt_of_le hxk hsz,
          lt_of_lt_of_le w.2 hsz, hwa⟩
      | none =>
        rw [applyChoice_dom, Network.addTop_some_none] at hcExt
        obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
        have hwa : a ∈ (N (k + 1)).top (Fin.castLE hsz (⟨x.1, hxk⟩ : Fin (N k).size).castSucc)
            (Fin.castLE hsz (Fin.last (N k).size)) :=
          (hsub (⟨x.1, hxk⟩ : Fin (N k).size).castSucc (Fin.last (N k).size)).1
            (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        exact ⟨⟨(N k).size, k + 1, lt_of_lt_of_le (Nat.lt_succ_self _) hsz⟩, k + 1,
          lt_of_lt_of_le (Nat.lt_succ_of_lt hxk) hsz,
          lt_of_lt_of_le (Nat.lt_succ_self _) hsz, hwa⟩
    · intro hxy
      rw [mem_relDom_iff] at hxy
      rcases hxy with ⟨rfl, z, k₀, hx₀, hz₀, hmem⟩
      obtain ⟨k, hkk₀, hsp⟩ := hsched (.domRan x.1 z.1 a) k₀
      obtain ⟨hxk, hzk, hmemk⟩ := hmonoTop hkk₀ hx₀ hz₀ a hmem
      have hdec : tryDecodeMove (N k) (sched k) =
          some (.domRan ⟨x.1, hxk⟩ ⟨z.1, hzk⟩ a hmemk) := by
        simp only [hsp, tryDecodeMove]
        have hcond : ∃ (hx : x.1 < (N k).size) (hz : z.1 < (N k).size),
            a ∈ (N k).top ⟨x.1, hx⟩ ⟨z.1, hz⟩ := ⟨hxk, hzk, hmemk⟩
        simp only [hcond, ↓reduceDIte]
      have hstep : N (k + 1) = σ.answer (N k) (.domRan ⟨x.1, hxk⟩ ⟨z.1, hzk⟩ a hmemk) := by
        change playChain σ sched a₀ b₀ hab₀ (k + 1) = _
        dsimp only [playChain]
        rw [hdec]
      obtain ⟨c, hcExt⟩ := hσ.answer_legal (N k) (.domRan ⟨x.1, hxk⟩ ⟨z.1, hzk⟩ a hmemk)
        (playChain_reachable σ sched a₀ b₀ hab₀ k)
      cases c
      rw [← hstep, applyChoice_domRan] at hcExt
      obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
      have hda : drDom a ∈ (N (k + 1)).top (Fin.castLE hsz ⟨x.1, hxk⟩)
          (Fin.castLE hsz ⟨x.1, hxk⟩) :=
        (hsub ⟨x.1, hxk⟩ ⟨x.1, hxk⟩).1
          (Network.mem_addTopSame_top.mpr
            (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))))
      exact ⟨k + 1, lt_of_lt_of_le hxk hsz, lt_of_lt_of_le hxk hsz, hda⟩
  have hran : ∀ a, topLim (drRan a) = relRan (topLim a) := by
    intro a
    ext ⟨x, y⟩
    constructor
    · rintro ⟨k₀, hx₀, hy₀, hmem⟩
      have hxy : x = y :=
        Subtype.ext (congrArg Fin.val ((hCons k₀).eq_of_dom_or_ran hmem (.inr rfl)))
      subst hxy
      obtain ⟨k, hkk₀, hsp⟩ := hsched (.ran x.1 a) k₀
      obtain ⟨hxk, _, hmemk⟩ := hmonoTop hkk₀ hx₀ hy₀ (drRan a) hmem
      have hdec : tryDecodeMove (N k) (sched k) = some (.ran ⟨x.1, hxk⟩ a hmemk) := by
        simp only [hsp, tryDecodeMove]
        have hcond : ∃ (hx : x.1 < (N k).size), drRan a ∈ (N k).top ⟨x.1, hx⟩ ⟨x.1, hx⟩ :=
          ⟨hxk, hmemk⟩
        simp only [hcond, ↓reduceDIte]
      have hstep : N (k + 1) = σ.answer (N k) (.ran ⟨x.1, hxk⟩ a hmemk) := by
        change playChain σ sched a₀ b₀ hab₀ (k + 1) = _
        dsimp only [playChain]
        rw [hdec]
      obtain ⟨c, hcExt⟩ := hσ.answer_legal (N k) (.ran ⟨x.1, hxk⟩ a hmemk)
        (playChain_reachable σ sched a₀ b₀ hab₀ k)
      rw [← hstep] at hcExt
      rw [mem_relRan_diag_iff]
      cases c with
      | some w =>
        rw [applyChoice_ran, Network.addTop_some_some] at hcExt
        obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
        have hwa : a ∈ (N (k + 1)).top (Fin.castLE hsz w) (Fin.castLE hsz ⟨x.1, hxk⟩) :=
          (hsub w ⟨x.1, hxk⟩).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        exact ⟨⟨w.1, k + 1, lt_of_lt_of_le w.2 hsz⟩, k + 1, lt_of_lt_of_le w.2 hsz,
          lt_of_lt_of_le hxk hsz, hwa⟩
      | none =>
        rw [applyChoice_ran, Network.addTop_none_some] at hcExt
        obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
        have hwa : a ∈ (N (k + 1)).top (Fin.castLE hsz (Fin.last (N k).size))
            (Fin.castLE hsz (⟨x.1, hxk⟩ : Fin (N k).size).castSucc) :=
          (hsub (Fin.last (N k).size) (⟨x.1, hxk⟩ : Fin (N k).size).castSucc).1
            (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        exact ⟨⟨(N k).size, k + 1, lt_of_lt_of_le (Nat.lt_succ_self _) hsz⟩, k + 1,
          lt_of_lt_of_le (Nat.lt_succ_self _) hsz,
          lt_of_lt_of_le (Nat.lt_succ_of_lt hxk) hsz, hwa⟩
    · intro hxy
      rw [mem_relRan_iff] at hxy
      rcases hxy with ⟨rfl, z, k₀, hz₀, hx₀, hmem⟩
      obtain ⟨k, hkk₀, hsp⟩ := hsched (.domRan z.1 x.1 a) k₀
      obtain ⟨hzk, hxk, hmemk⟩ := hmonoTop hkk₀ hz₀ hx₀ a hmem
      have hdec : tryDecodeMove (N k) (sched k) =
          some (.domRan ⟨z.1, hzk⟩ ⟨x.1, hxk⟩ a hmemk) := by
        simp only [hsp, tryDecodeMove]
        have hcond : ∃ (hz : z.1 < (N k).size) (hx : x.1 < (N k).size),
            a ∈ (N k).top ⟨z.1, hz⟩ ⟨x.1, hx⟩ := ⟨hzk, hxk, hmemk⟩
        simp only [hcond, ↓reduceDIte]
      have hstep : N (k + 1) = σ.answer (N k) (.domRan ⟨z.1, hzk⟩ ⟨x.1, hxk⟩ a hmemk) := by
        change playChain σ sched a₀ b₀ hab₀ (k + 1) = _
        dsimp only [playChain]
        rw [hdec]
      obtain ⟨c, hcExt⟩ := hσ.answer_legal (N k) (.domRan ⟨z.1, hzk⟩ ⟨x.1, hxk⟩ a hmemk)
        (playChain_reachable σ sched a₀ b₀ hab₀ k)
      cases c
      rw [← hstep, applyChoice_domRan] at hcExt
      obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
      have hra : drRan a ∈ (N (k + 1)).top (Fin.castLE hsz ⟨x.1, hxk⟩)
          (Fin.castLE hsz ⟨x.1, hxk⟩) :=
        (hsub ⟨x.1, hxk⟩ ⟨x.1, hxk⟩).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
      exact ⟨k + 1, lt_of_lt_of_le hxk hsz, lt_of_lt_of_le hxk hsz, hra⟩
  have hcomp : ∀ a b, topLim (drComp a b) = relDComp (topLim a) (topLim b) := by
    intro a b
    ext ⟨x, z⟩
    rw [mem_relDComp_iff]
    constructor
    · rintro ⟨k₀, hx₀, hz₀, hmem⟩
      constructor
      · -- Witness move gives `y` with `(x, y) ∈ topLim a` and `(y, z) ∈ topLim b`.
        obtain ⟨k, hkk₀, hsp⟩ := hsched (.witness x.1 z.1 a b) k₀
        obtain ⟨hxk, hzk, hmemk⟩ := hmonoTop hkk₀ hx₀ hz₀ (drComp a b) hmem
        have hdec : tryDecodeMove (N k) (sched k) =
            some (.witness ⟨x.1, hxk⟩ ⟨z.1, hzk⟩ a b hmemk) := by
          simp only [hsp, tryDecodeMove]
          have hcond : ∃ (hx : x.1 < (N k).size) (hz : z.1 < (N k).size),
              drComp a b ∈ (N k).top ⟨x.1, hx⟩ ⟨z.1, hz⟩ := ⟨hxk, hzk, hmemk⟩
          simp only [hcond, ↓reduceDIte]
        have hstep : N (k + 1) = σ.answer (N k) (.witness ⟨x.1, hxk⟩ ⟨z.1, hzk⟩ a b hmemk) := by
          change playChain σ sched a₀ b₀ hab₀ (k + 1) = _
          dsimp only [playChain]
          rw [hdec]
        obtain ⟨c, hcExt⟩ := hσ.answer_legal (N k) (.witness ⟨x.1, hxk⟩ ⟨z.1, hzk⟩ a b hmemk)
          (playChain_reachable σ sched a₀ b₀ hab₀ k)
        rw [← hstep] at hcExt
        cases c with
        | some y =>
          rw [applyChoice_witness_some] at hcExt
          obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
          have ha' : a ∈ (N (k + 1)).top (Fin.castLE hsz ⟨x.1, hxk⟩) (Fin.castLE hsz y) :=
            (hsub ⟨x.1, hxk⟩ y).1
              (Network.mem_addTopSame_top.mpr
                (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))))
          have hb' : b ∈ (N (k + 1)).top (Fin.castLE hsz y) (Fin.castLE hsz ⟨z.1, hzk⟩) :=
            (hsub y ⟨z.1, hzk⟩).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
          exact ⟨⟨y.1, k + 1, lt_of_lt_of_le y.2 hsz⟩,
            ⟨k + 1, lt_of_lt_of_le hxk hsz, lt_of_lt_of_le y.2 hsz, ha'⟩,
            ⟨k + 1, lt_of_lt_of_le y.2 hsz, lt_of_lt_of_le hzk hsz, hb'⟩⟩
        | none =>
          rw [applyChoice_witness_none] at hcExt
          obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
          have ha' : a ∈ (N (k + 1)).top (Fin.castLE hsz (⟨x.1, hxk⟩ : Fin (N k).size).castSucc)
              (Fin.castLE hsz (Fin.last (N k).size)) :=
            (hsub (⟨x.1, hxk⟩ : Fin (N k).size).castSucc (Fin.last (N k).size)).1
              (Network.mem_addTopSame_top.mpr
                (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))))
          have hb' : b ∈ (N (k + 1)).top (Fin.castLE hsz (Fin.last (N k).size))
              (Fin.castLE hsz (⟨z.1, hzk⟩ : Fin (N k).size).castSucc) :=
            (hsub (Fin.last (N k).size) (⟨z.1, hzk⟩ : Fin (N k).size).castSucc).1
              (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
          exact ⟨⟨(N k).size, k + 1, lt_of_lt_of_le (Nat.lt_succ_self _) hsz⟩,
            ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_of_lt hxk) hsz,
              lt_of_lt_of_le (Nat.lt_succ_self _) hsz, ha'⟩,
            ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self _) hsz,
              lt_of_lt_of_le (Nat.lt_succ_of_lt hzk) hsz, hb'⟩⟩
      · -- Composition-domain move gives `(y, y) ∈ topLim (drDom b) = relDom (topLim b)`.
        rintro y ⟨k₁, hx₁, hy₁, ha₁⟩
        let k₂ := max k₀ k₁
        obtain ⟨k, hkk₂, hsp⟩ := hsched (.compDom x.1 y.1 z.1 a b) k₂
        obtain ⟨hxk, hzk, hmemk⟩ :=
          hmonoTop ((le_max_left k₀ k₁).trans hkk₂) hx₀ hz₀ (drComp a b) hmem
        obtain ⟨_, hyk, hak⟩ := hmonoTop ((le_max_right k₀ k₁).trans hkk₂) hx₁ hy₁ a ha₁
        have hdec : tryDecodeMove (N k) (sched k) =
            some (.compDom ⟨x.1, hxk⟩ ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ a b hak hmemk) := by
          simp only [hsp, tryDecodeMove]
          have hcond : ∃ (hx : x.1 < (N k).size) (hy : y.1 < (N k).size) (hz : z.1 < (N k).size),
              a ∈ (N k).top ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧
              drComp a b ∈ (N k).top ⟨x.1, hx⟩ ⟨z.1, hz⟩ := ⟨hxk, hyk, hzk, hak, hmemk⟩
          simp only [hcond, ↓reduceDIte]
        have hstep : N (k + 1) =
            σ.answer (N k) (.compDom ⟨x.1, hxk⟩ ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ a b hak hmemk) := by
          change playChain σ sched a₀ b₀ hab₀ (k + 1) = _
          dsimp only [playChain]
          rw [hdec]
        obtain ⟨c, hcExt⟩ := hσ.answer_legal (N k)
          (.compDom ⟨x.1, hxk⟩ ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ a b hak hmemk)
          (playChain_reachable σ sched a₀ b₀ hab₀ k)
        cases c
        rw [← hstep, applyChoice_compDom] at hcExt
        obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
        have hdb : drDom b ∈ (N (k + 1)).top (Fin.castLE hsz ⟨y.1, hyk⟩)
            (Fin.castLE hsz ⟨y.1, hyk⟩) :=
          (hsub ⟨y.1, hyk⟩ ⟨y.1, hyk⟩).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        have hdom_mem : (y, y) ∈ topLim (drDom b) :=
          ⟨k + 1, lt_of_lt_of_le hyk hsz, lt_of_lt_of_le hyk hsz, hdb⟩
        rw [hdom b, mem_relDom_diag_iff] at hdom_mem
        exact hdom_mem
    · -- Composition move forces `a * b ∈ topLim (x, z)` since choice 2 contradicts consistency.
      rintro ⟨⟨y, ⟨k₁, hx₁, hy₁, ha₁⟩, ⟨k₂, hy₂, hz₂, hb₂⟩⟩, hdomB⟩
      let k₀ := max k₁ k₂
      obtain ⟨k, hkk₀, hsp⟩ := hsched (.comp x.1 y.1 z.1 a b) k₀
      obtain ⟨hxk, hyk, hak⟩ := hmonoTop ((le_max_left k₁ k₂).trans hkk₀) hx₁ hy₁ a ha₁
      obtain ⟨_, hzk, hbk⟩ := hmonoTop ((le_max_right k₁ k₂).trans hkk₀) hy₂ hz₂ b hb₂
      have hdec : tryDecodeMove (N k) (sched k) =
          some (.comp ⟨x.1, hxk⟩ ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ a b hak hbk) := by
        simp only [hsp, tryDecodeMove]
        have hcond : ∃ (hx : x.1 < (N k).size) (hy : y.1 < (N k).size) (hz : z.1 < (N k).size),
            a ∈ (N k).top ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧ b ∈ (N k).top ⟨y.1, hy⟩ ⟨z.1, hz⟩ :=
          ⟨hxk, hyk, hzk, hak, hbk⟩
        simp only [hcond, ↓reduceDIte]
      have hstep : N (k + 1) =
          σ.answer (N k) (.comp ⟨x.1, hxk⟩ ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ a b hak hbk) := by
        change playChain σ sched a₀ b₀ hab₀ (k + 1) = _
        dsimp only [playChain]
        rw [hdec]
      obtain ⟨c, hcExt⟩ := hσ.answer_legal (N k)
        (.comp ⟨x.1, hxk⟩ ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ a b hak hbk)
        (playChain_reachable σ sched a₀ b₀ hab₀ k)
      rw [← hstep] at hcExt
      cases c with
      | none =>
        rw [applyChoice_comp_none] at hcExt
        obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
        have hab' : drComp a b ∈
            (N (k + 1)).top (Fin.castLE hsz ⟨x.1, hxk⟩) (Fin.castLE hsz ⟨z.1, hzk⟩) :=
          (hsub ⟨x.1, hxk⟩ ⟨z.1, hzk⟩).1 (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
        exact ⟨k + 1, lt_of_lt_of_le hxk hsz, lt_of_lt_of_le hzk hsz, hab'⟩
      | some wOpt =>
        exfalso
        cases wOpt with
        | some w =>
          rw [applyChoice_comp_some_some] at hcExt
          obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
          have hwa : a ∈ (N (k + 1)).top (Fin.castLE hsz ⟨x.1, hxk⟩) (Fin.castLE hsz w) :=
            (hsub ⟨x.1, hxk⟩ w).1 (by
              change a ∈ ((N k).addTopSame ⟨x.1, hxk⟩ w a).top ⟨x.1, hxk⟩ w
              exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
          have hwb : drDom b ∈ (N (k + 1)).bot (Fin.castLE hsz w) (Fin.castLE hsz w) :=
            (hsub w w).2 (Network.mem_addBotSame_bot.mpr (.inl ⟨rfl, rfl, rfl⟩))
          let w' : X := ⟨w.1, k + 1, lt_of_lt_of_le w.2 hsz⟩
          have htop_a : (x, w') ∈ topLim a :=
            ⟨k + 1, lt_of_lt_of_le hxk hsz, lt_of_lt_of_le w.2 hsz, hwa⟩
          have htop_db : (w', w') ∈ topLim (drDom b) := by
            rw [hdom b, mem_relDom_diag_iff]
            exact hdomB w' htop_a
          have hbot_db : (w', w') ∈ botLim (drDom b) :=
            ⟨k + 1, lt_of_lt_of_le w.2 hsz, lt_of_lt_of_le w.2 hsz, hwb⟩
          exact hdisj (drDom b) w' w' htop_db hbot_db
        | none =>
          rw [applyChoice_comp_some_none] at hcExt
          obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
          have hwa : a ∈ (N (k + 1)).top (Fin.castLE hsz (⟨x.1, hxk⟩ : Fin (N k).size).castSucc)
              (Fin.castLE hsz (Fin.last (N k).size)) :=
            (hsub (⟨x.1, hxk⟩ : Fin (N k).size).castSucc (Fin.last (N k).size)).1 (by
              change a ∈ ((N k).addNode.addTopSame (⟨x.1, hxk⟩ : Fin (N k).size).castSucc
                (Fin.last (N k).size) a).top
                (⟨x.1, hxk⟩ : Fin (N k).size).castSucc (Fin.last (N k).size)
              exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩))
          have hwb : drDom b ∈ (N (k + 1)).bot (Fin.castLE hsz (Fin.last (N k).size))
              (Fin.castLE hsz (Fin.last (N k).size)) :=
            (hsub (Fin.last (N k).size) (Fin.last (N k).size)).2
              (Network.mem_addBotSame_bot.mpr (.inl ⟨rfl, rfl, rfl⟩))
          let w' : X := ⟨(N k).size, k + 1, lt_of_lt_of_le (Nat.lt_succ_self _) hsz⟩
          have htop_a : (x, w') ∈ topLim a :=
            ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_of_lt hxk) hsz,
              lt_of_lt_of_le (Nat.lt_succ_self _) hsz, hwa⟩
          have htop_db : (w', w') ∈ topLim (drDom b) := by
            rw [hdom b, mem_relDom_diag_iff]
            exact hdomB w' htop_a
          have hbot_db : (w', w') ∈ botLim (drDom b) :=
            ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self _) hsz,
              lt_of_lt_of_le (Nat.lt_succ_self _) hsz, hwb⟩
          exact hdisj (drDom b) w' w' htop_db hbot_db
  -- Separation of `a₀` and `b₀` comes directly from `N 0 = σ.init a₀ b₀ hab₀`.
  have hsep : topLim a₀ ≠ topLim b₀ := by
    obtain ⟨c, hcExt⟩ := hσ.init_legal a₀ b₀ hab₀
    cases c with
    | refAB =>
      rw [initNetwork_refAB] at hcExt
      obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
      have h0 : 0 < (N 0).size := lt_of_lt_of_le Nat.zero_lt_one (size_netRef a₀ b₀ ▸ hsz)
      let x0 : X := ⟨0, 0, h0⟩
      let u0 : Fin (netRef a₀ b₀).size := (0 : Fin 1)
      have htop0 : (x0, x0) ∈ topLim a₀ :=
        ⟨0, h0, h0, (hsub u0 u0).1 (by rw [netRef_top]; rfl)⟩
      have hbot0 : (x0, x0) ∈ botLim b₀ :=
        ⟨0, h0, h0, (hsub u0 u0).2 (by rw [netRef_bot]; rfl)⟩
      intro heq
      exact hdisj b₀ x0 x0 (heq ▸ htop0) hbot0
    | nrefAB =>
      rw [initNetwork_nrefAB] at hcExt
      obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
      have h0 : 0 < (N 0).size := lt_of_lt_of_le (by omega) (size_netNRef a₀ b₀ ▸ hsz)
      have h1 : 1 < (N 0).size := lt_of_lt_of_le (by omega) (size_netNRef a₀ b₀ ▸ hsz)
      let x0 : X := ⟨0, 0, h0⟩
      let x1 : X := ⟨1, 0, h1⟩
      let u0 : Fin (netNRef a₀ b₀).size := (0 : Fin 2)
      let u1 : Fin (netNRef a₀ b₀).size := (1 : Fin 2)
      have htop0 : (x0, x1) ∈ topLim a₀ :=
        ⟨0, h0, h1, (hsub u0 u1).1 (by rw [netNRef_top]; simp [u0, u1])⟩
      have hbot0 : (x0, x1) ∈ botLim b₀ :=
        ⟨0, h0, h1, (hsub u0 u1).2 (by rw [netNRef_bot]; simp [u0, u1])⟩
      intro heq
      exact hdisj b₀ x0 x1 (heq ▸ htop0) hbot0
    | refBA =>
      rw [initNetwork_refBA] at hcExt
      obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
      have h0 : 0 < (N 0).size := lt_of_lt_of_le Nat.zero_lt_one (size_netRef b₀ a₀ ▸ hsz)
      let x0 : X := ⟨0, 0, h0⟩
      let u0 : Fin (netRef b₀ a₀).size := (0 : Fin 1)
      have htop0 : (x0, x0) ∈ topLim b₀ :=
        ⟨0, h0, h0, (hsub u0 u0).1 (by rw [netRef_top]; rfl)⟩
      have hbot0 : (x0, x0) ∈ botLim a₀ :=
        ⟨0, h0, h0, (hsub u0 u0).2 (by rw [netRef_bot]; rfl)⟩
      intro heq
      exact hdisj a₀ x0 x0 (heq.symm ▸ htop0) hbot0
    | nrefBA =>
      rw [initNetwork_nrefBA] at hcExt
      obtain ⟨hsz, hsub⟩ := (Network.extends_iff _ _).mp hcExt
      have h0 : 0 < (N 0).size := lt_of_lt_of_le (by omega) (size_netNRef b₀ a₀ ▸ hsz)
      have h1 : 1 < (N 0).size := lt_of_lt_of_le (by omega) (size_netNRef b₀ a₀ ▸ hsz)
      let x0 : X := ⟨0, 0, h0⟩
      let x1 : X := ⟨1, 0, h1⟩
      let u0 : Fin (netNRef b₀ a₀).size := (0 : Fin 2)
      let u1 : Fin (netNRef b₀ a₀).size := (1 : Fin 2)
      have htop0 : (x0, x1) ∈ topLim b₀ :=
        ⟨0, h0, h1, (hsub u0 u1).1 (by rw [netNRef_top]; simp [u0, u1])⟩
      have hbot0 : (x0, x1) ∈ botLim a₀ :=
        ⟨0, h0, h1, (hsub u0 u1).2 (by rw [netNRef_bot]; simp [u0, u1])⟩
      intro heq
      exact hdisj a₀ x0 x1 (heq.symm ▸ htop0) hbot0
  exact ⟨X, ⟨topLim, hdom, hran, hcomp⟩, hsep⟩

/-- Lemma 1 (`lem:winStrat`, `main.tex:218-225`): a countable `{D, R, *}`-structure `S` is
representable if and only if Eloise has a winning strategy in `Γ_ω(S)`. -/
theorem representable_iff_hasWinningStrategyOmega [Countable S] :
    DRRepresentable S ↔ HasWinningStrategyOmega S := by
  constructor
  · intro hrep
    rcases drRepresentable_iff.mp hrep with ⟨X, ⟨θ⟩⟩
    exact θ.hasWinningStrategyOmega
  · intro hwin
    rcases hasWinningStrategyOmega_iff.mp hwin with ⟨σ, hσ⟩
    let Pairs := {p : S × S // p.1 ≠ p.2}
    have hcomp : ∀ p : Pairs, ∃ (X : Type) (h : DRHom S X), h.toFun p.1.1 ≠ h.toFun p.1.2 :=
      fun p ↦ exists_separating_hom σ hσ p.1.1 p.1.2 p.2
    let Xp : Pairs → Type := fun p ↦ Classical.choose (hcomp p)
    let hp : ∀ p : Pairs, DRHom S (Xp p) :=
      fun p ↦ Classical.choose (Classical.choose_spec (hcomp p))
    have hsep : ∀ p : Pairs, (hp p).toFun p.1.1 ≠ (hp p).toFun p.1.2 :=
      fun p ↦ Classical.choose_spec (Classical.choose_spec (hcomp p))
    let X : Type u := Σ p : Pairs, Xp p
    let toFun (s : S) : SetRel X X :=
      {(u, v) | ∃ h : u.1 = v.1, (h ▸ u.2, v.2) ∈ (hp v.1).toFun s}
    have hmem : ∀ s (p : Pairs) (x y : Xp p),
        (⟨p, x⟩, ⟨p, y⟩) ∈ toFun s ↔ (x, y) ∈ (hp p).toFun s := by
      intro s p x y
      constructor
      · rintro ⟨_, hxy⟩
        exact hxy
      · intro hxy
        exact ⟨rfl, hxy⟩
    refine drRepresentable_iff.mpr ⟨X, ⟨{
      toFun := toFun
      injective := by
        intro a b hab
        by_contra hne
        let p : Pairs := ⟨(a, b), hne⟩
        apply hsep p
        ext ⟨x, y⟩
        have heq := Set.ext_iff.mp hab (⟨p, x⟩, ⟨p, y⟩)
        simpa only [hmem] using heq
      map_dom := by
        intro a
        ext ⟨⟨p, x⟩, ⟨q, y⟩⟩
        rw [mem_relDom_iff]
        constructor
        · rintro ⟨hpq, hxy⟩
          dsimp only at hpq
          cases hpq
          dsimp only at hxy
          rw [(hp p).map_dom, mem_relDom_iff] at hxy
          rcases hxy with ⟨rfl, z, hxz⟩
          exact ⟨rfl, ⟨p, z⟩, ⟨rfl, hxz⟩⟩
        · rintro ⟨heq, ⟨r, z⟩, hr, hxz⟩
          cases heq
          dsimp only at hr
          cases hr
          dsimp only at hxz
          refine ⟨rfl, ?_⟩
          dsimp only
          rw [(hp p).map_dom, mem_relDom_diag_iff]
          exact ⟨z, hxz⟩
      map_ran := by
        intro a
        ext ⟨⟨p, x⟩, ⟨q, y⟩⟩
        rw [mem_relRan_iff]
        constructor
        · rintro ⟨hpq, hxy⟩
          dsimp only at hpq
          cases hpq
          dsimp only at hxy
          rw [(hp p).map_ran, mem_relRan_iff] at hxy
          rcases hxy with ⟨rfl, z, hzx⟩
          exact ⟨rfl, ⟨p, z⟩, ⟨rfl, hzx⟩⟩
        · rintro ⟨heq, ⟨r, z⟩, hr, hzx⟩
          cases heq
          dsimp only at hr
          cases hr
          dsimp only at hzx
          refine ⟨rfl, ?_⟩
          dsimp only
          rw [(hp p).map_ran, mem_relRan_diag_iff]
          exact ⟨z, hzx⟩
      map_comp := by
        intro a b
        ext ⟨⟨p, x⟩, ⟨q, y⟩⟩
        rw [mem_relDComp_iff]
        constructor
        · rintro ⟨hpq, hxy⟩
          dsimp only at hpq
          cases hpq
          dsimp only at hxy
          rw [(hp p).map_comp, mem_relDComp_iff] at hxy
          rcases hxy with ⟨⟨z, hxz, hzy⟩, hdom⟩
          refine ⟨⟨⟨p, z⟩, ⟨rfl, hxz⟩, ⟨rfl, hzy⟩⟩, ?_⟩
          rintro ⟨r, z'⟩ ⟨hr, hxz'⟩
          dsimp only at hr
          cases hr
          dsimp only at hxz'
          obtain ⟨w, hw⟩ := hdom z' hxz'
          exact ⟨⟨p, w⟩, ⟨rfl, hw⟩⟩
        · rintro ⟨⟨⟨r, z⟩, ⟨hr₁, hxz⟩, ⟨hr₂, hzy⟩⟩, hdom⟩
          dsimp only at hr₁ hr₂
          cases hr₁
          cases hr₂
          dsimp only at hxz hzy
          refine ⟨rfl, ?_⟩
          dsimp only
          rw [(hp p).map_comp, mem_relDComp_iff]
          refine ⟨⟨z, hxz, hzy⟩, ?_⟩
          intro z' hxz'
          obtain ⟨⟨s, w⟩, hs, hw⟩ := hdom ⟨p, z'⟩ ⟨rfl, hxz'⟩
          dsimp only at hs
          cases hs
          dsimp only at hw
          exact ⟨w, hw⟩
    }⟩⟩

end LimitRep

end Papers.arxiv_2106_02709
