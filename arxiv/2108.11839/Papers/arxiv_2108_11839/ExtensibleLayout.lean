module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel S. Joslin, Paul C. Kainen, Shannon
   Overbay, "On dispersability of some products of cycles", arXiv:2108.11839,
   https://arxiv.org/abs/2108.11839. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingBookEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# En-Bloc Layouts, Extensible Seeds, and Hidden Parity Separation

This module formalizes the Section 3 structural definitions (en-bloc layouts, seeds satisfying
conditions `(a)` and `(b)`, and extensible matching book embeddings) and proves the hidden parity
separation lemma for Joslin–Kainen–Overbay (*On dispersability of some products of cycles*,
`arXiv:2108.11839`).

## Main declarations

- `Papers.arxiv_2108_11839.IsEnBlocLayout`, `Papers.arxiv_2108_11839.IsExtensibleSeed`,
  `Papers.arxiv_2108_11839.IsExtensibleMBE`: en-bloc vertex orderings on `V × Fin s`, seed
  blocks satisfying conditions `(a)` and `(b)`, and extensible `(t + 3)`-page matching book
  embeddings of `H □ C_s`.
- `Papers.arxiv_2108_11839.block_interval_of_lt`,
  `Papers.arxiv_2108_11839.symm_snd_of_mem_block_of_lt`,
  `Papers.arxiv_2108_11839.snd_eq_of_between_of_lt`: contiguous block interval and spine
  locality properties for linearly block-ordered layouts.
- `Papers.arxiv_2108_11839.hidden_parity_separation`,
  `Papers.arxiv_2108_11839.IsExtensibleSeed.exists_separated_colors`: any `(t + 3)`-page
  en-bloc matching book embedding of `H □ C_s` (`s ≥ 3`, `H` `t`-regular non-bipartite)
  satisfying `(a)` and `(b)` at block `j` necessarily avoids *distinct* unused colors `β ≠ α`
  on its before and after matchings.

## Source correspondence

- `MJMS-mbt-prod-odd-cycles_final.tex` (Section 3, lines
  184–198): definitions of en bloc layout, before/after matchings, extensible matching book
  embedding, and seed conditions `(a)` and `(b)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_11839

open SimpleGraph

/-! ### En-bloc layouts, seeds, and extensible matching book embeddings -/

/-- A spine ordering `ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))` is *en bloc* if some cyclic
shift `finAddPerm d` places the blocks `V × {j}` in strictly increasing counterclockwise order
`0, 1, ..., s - 1`. -/
def IsEnBlocLayout (V : Type*) [Fintype V] (s : ℕ)
    (ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))) : Prop :=
  ∃ d : Fin (Fintype.card (V × Fin s)),
    ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → finAddPerm d (ω v₁) < finAddPerm d (ω v₂)

/-- Definitional expansion of `IsEnBlocLayout`. -/
theorem isEnBlocLayout_def (V : Type*) [Fintype V] (s : ℕ)
    (ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))) :
    IsEnBlocLayout V s ω =
      (∃ d : Fin (Fintype.card (V × Fin s)),
        ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) := by
  rfl

/-- Characterization of `IsEnBlocLayout`. -/
theorem isEnBlocLayout_iff {V : Type*} [Fintype V] {s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))} :
    IsEnBlocLayout V s ω ↔
      ∃ d : Fin (Fintype.card (V × Fin s)),
        ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → finAddPerm d (ω v₁) < finAddPerm d (ω v₂) :=
  Iff.rfl

/-- Any ordering placing blocks in strictly increasing linear order is en bloc (witnessed by
`d = 0`). -/
theorem IsEnBlocLayout.of_lt {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (hs : 0 < s)
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (h : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω v₁ < ω v₂) :
    IsEnBlocLayout V s ω := by
  have hpos : 0 < Fintype.card (V × Fin s) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos hs
  let _ : NeZero (Fintype.card (V × Fin s)) := ⟨hpos.ne'⟩
  refine ⟨0, fun v₁ v₂ hv ↦ ?_⟩
  simpa [finAddPerm_apply] using h v₁ v₂ hv

/-- Cyclic shifts of the spine preserve en-bloc layouts. -/
theorem IsEnBlocLayout.comp_finAdd {V : Type*} [Fintype V] {s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (h : IsEnBlocLayout V s ω) (d' : Fin (Fintype.card (V × Fin s))) :
    IsEnBlocLayout V s (ω.trans (finAddPerm d')) := by
  obtain ⟨d, hd⟩ := h
  have : NeZero (Fintype.card (V × Fin s)) := ⟨d.pos.ne'⟩
  refine ⟨d - d', fun v₁ v₂ hv ↦ ?_⟩
  simpa [finAddPerm_apply, add_assoc, add_sub_cancel] using hd v₁ v₂ hv

/-- In a linearly block-ordered layout `ω`, every vertex `(x, j)` occupies the contiguous block
interval `[Fintype.card V * j.val, Fintype.card V * (j.val + 1))`. -/
theorem block_interval_of_lt {V : Type*} [Fintype V] {s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (h : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω v₁ < ω v₂) (x : V) (j : Fin s) :
    Fintype.card V * j.val ≤ (ω (x, j)).val ∧
      (ω (x, j)).val < Fintype.card V * (j.val + 1) := by
  classical
  let N := Fintype.card (V × Fin s)
  have hN : N = Fintype.card V * s := by simp [N, Fintype.card_prod]
  let Slt : Finset (V × Fin s) := Finset.univ ×ˢ Finset.Iio j
  have hSlt_card : Slt.card = Fintype.card V * j.val := by
    simp [Slt, Finset.card_product, Fin.card_Iio]
  have hle : Slt.card ≤ (ω (x, j)).val := by
    rw [← Finset.card_range (ω (x, j)).val]
    refine Finset.card_le_card_of_injOn (fun p ↦ (ω p).val)
      (fun p hp ↦ by
        simp only [Slt, Finset.mem_coe, Finset.mem_product, Finset.mem_Iio] at hp
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Fin.lt_def.mp (h p (x, j) hp.2))))
      (fun p₁ _ p₂ _ heq ↦ ω.injective (Fin.ext heq))
  let Sgt : Finset (V × Fin s) := Finset.univ ×ˢ Finset.Ioi j
  have hSgt_card : Sgt.card = Fintype.card V * (s - (j.val + 1)) := by
    simp [Sgt, Finset.card_product, Fin.card_Ioi, show s - 1 - j.val = s - (j.val + 1) by omega]
  have hgt : Sgt.card ≤ (Finset.Ioo (ω (x, j)).val N).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (ω p).val)
      (fun p hp ↦ by
        simp only [Sgt, Finset.mem_coe, Finset.mem_product, Finset.mem_Ioi] at hp
        exact Finset.mem_coe.mpr (Finset.mem_Ioo.mpr
          ⟨Fin.lt_def.mp (h (x, j) p hp.2), (ω p).isLt⟩))
      (fun p₁ _ p₂ _ heq ↦ ω.injective (Fin.ext heq))
  rw [Nat.card_Ioo] at hgt
  have hsplit : Fintype.card V * (j.val + 1) + Fintype.card V * (s - (j.val + 1)) = N := by
    rw [← Nat.mul_add, hN]; congr 1; omega
  have hωLt : (ω (x, j)).val < N := (ω (x, j)).isLt
  omega

/-- Any spine position in `[Fintype.card V * j.val, Fintype.card V * (j.val + 1))` corresponds
to a vertex in block `j` under a linearly block-ordered layout. -/
theorem symm_snd_of_mem_block_of_lt {V : Type*} [Fintype V] {s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (h : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω v₁ < ω v₂) {j : Fin s}
    {p : Fin (Fintype.card (V × Fin s))}
    (hlo : Fintype.card V * j.val ≤ p.val) (hhi : p.val < Fintype.card V * (j.val + 1)) :
    (ω.symm p).2 = j := by
  have hint := block_interval_of_lt h (ω.symm p).1 (ω.symm p).2
  rw [Prod.mk.eta, ω.apply_symm_apply] at hint
  rcases lt_trichotomy (ω.symm p).2 j with hlt | heq | hgt
  · have hlt' : (ω.symm p).2.val + 1 ≤ j.val := hlt
    have hmul : Fintype.card V * ((ω.symm p).2.val + 1) ≤ Fintype.card V * j.val :=
      Nat.mul_le_mul_left _ hlt'
    omega
  · exact heq
  · have hgt' : j.val + 1 ≤ (ω.symm p).2.val := hgt
    have hmul : Fintype.card V * (j.val + 1) ≤ Fintype.card V * (ω.symm p).2.val :=
      Nat.mul_le_mul_left _ hgt'
    omega

/-- Any vertex placed between two vertices of the same block lies in that same block. -/
theorem snd_eq_of_between_of_lt {V : Type*} [Fintype V] {s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (h : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω v₁ < ω v₂)
    {v₁ v₂ w : V × Fin s} (hsnd : v₁.2 = v₂.2) (h₁ : ω v₁ ≤ ω w) (h₂ : ω w ≤ ω v₂) :
    w.2 = v₁.2 := by
  rcases lt_trichotomy w.2 v₁.2 with hlt | heq | hgt
  · exact False.elim (not_lt_of_ge h₁ (h w v₁ hlt))
  · exact heq
  · rw [hsnd] at hgt
    exact False.elim (not_lt_of_ge h₂ (h v₂ w hgt))

/-- Block `j : Fin s` is an *extensible seed* in `(H □ cycleGraph s, c)` if:
(a) the internal edges of block `j` avoid two distinct colors `c₁ ≠ c₂`, and
(b) neither the before-matching `(x, j - 1) — (x, j)` nor the after-matching
`(x, j) — (x, j + 1)` contains edges of both `c₁` and `c₂`. -/
def IsExtensibleSeed {V : Type*} (H : SimpleGraph V) (t s : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j : Fin s) : Prop :=
  let _ : NeZero s := ⟨j.pos.ne'⟩
  ∃ c₁ c₂ : Fin (t + 3), c₁ ≠ c₂ ∧
    (∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j) (x₂, j)),
      c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₁ ∧ c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₂) ∧
    (∃ u ∈ ({c₁, c₂} : Set (Fin (t + 3))),
      ∀ x (h : (H □ cycleGraph s).Adj (x, j - 1) (x, j)),
        c ⟨s((x, j - 1), (x, j)), h⟩ ≠ u) ∧
    (∃ v ∈ ({c₁, c₂} : Set (Fin (t + 3))),
      ∀ x (h : (H □ cycleGraph s).Adj (x, j) (x, j + 1)),
        c ⟨s((x, j), (x, j + 1)), h⟩ ≠ v)

/-- Definitional expansion of `IsExtensibleSeed`. -/
theorem isExtensibleSeed_def {V : Type*} (H : SimpleGraph V) (t s : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j : Fin s) :
    let _ : NeZero s := ⟨j.pos.ne'⟩
    IsExtensibleSeed H t s c j =
      (∃ c₁ c₂ : Fin (t + 3), c₁ ≠ c₂ ∧
        (∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j) (x₂, j)),
          c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₁ ∧ c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₂) ∧
        (∃ u ∈ ({c₁, c₂} : Set (Fin (t + 3))),
          ∀ x (h : (H □ cycleGraph s).Adj (x, j - 1) (x, j)),
            c ⟨s((x, j - 1), (x, j)), h⟩ ≠ u) ∧
        (∃ v ∈ ({c₁, c₂} : Set (Fin (t + 3))),
          ∀ x (h : (H □ cycleGraph s).Adj (x, j) (x, j + 1)),
            c ⟨s((x, j), (x, j + 1)), h⟩ ≠ v)) := by
  rfl

/-- Characterization of `IsExtensibleSeed`. -/
theorem isExtensibleSeed_iff {V : Type*} {H : SimpleGraph V} {t s : ℕ}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))} {j : Fin s} :
    let _ : NeZero s := ⟨j.pos.ne'⟩
    IsExtensibleSeed H t s c j ↔
      ∃ c₁ c₂ : Fin (t + 3), c₁ ≠ c₂ ∧
        (∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j) (x₂, j)),
          c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₁ ∧ c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₂) ∧
        (∃ u ∈ ({c₁, c₂} : Set (Fin (t + 3))),
          ∀ x (h : (H □ cycleGraph s).Adj (x, j - 1) (x, j)),
            c ⟨s((x, j - 1), (x, j)), h⟩ ≠ u) ∧
        (∃ v ∈ ({c₁, c₂} : Set (Fin (t + 3))),
          ∀ x (h : (H □ cycleGraph s).Adj (x, j) (x, j + 1)),
            c ⟨s((x, j), (x, j + 1)), h⟩ ≠ v) :=
  Iff.rfl

/-- A `(t + 3)`-page matching book embedding `(ω, c)` of `H □ cycleGraph s` is *extensible* if
`ω` is en bloc and some block `j : Fin s` is an extensible seed. -/
def IsExtensibleMBE {V : Type*} [Fintype V] (H : SimpleGraph V) (t s : ℕ)
    (ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) : Prop :=
  IsEnBlocLayout V s ω ∧ (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω c ∧
    ∃ j : Fin s, IsExtensibleSeed H t s c j

/-- Definitional expansion of `IsExtensibleMBE`. -/
theorem isExtensibleMBE_def {V : Type*} [Fintype V] (H : SimpleGraph V) (t s : ℕ)
    (ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) :
    IsExtensibleMBE H t s ω c =
      (IsEnBlocLayout V s ω ∧ (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω c ∧
        ∃ j : Fin s, IsExtensibleSeed H t s c j) := by
  rfl

/-- Characterization of `IsExtensibleMBE`. -/
theorem isExtensibleMBE_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {t s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))} :
    IsExtensibleMBE H t s ω c ↔
      IsEnBlocLayout V s ω ∧ (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω c ∧
        ∃ j : Fin s, IsExtensibleSeed H t s c j :=
  Iff.rfl

/-- Projection to the en-bloc layout property. -/
theorem IsExtensibleMBE.isEnBlocLayout {V : Type*} [Fintype V] {H : SimpleGraph V} {t s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (h : IsExtensibleMBE H t s ω c) : IsEnBlocLayout V s ω :=
  h.1

/-- Projection to the underlying `(t + 3)`-page matching book embedding. -/
theorem IsExtensibleMBE.isMatchingBookEmbedding {V : Type*} [Fintype V] {H : SimpleGraph V}
    {t s : ℕ} {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (h : IsExtensibleMBE H t s ω c) :
    (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω c :=
  h.2.1

/-- Projection to an extensible seed block. -/
theorem IsExtensibleMBE.exists_seed {V : Type*} [Fintype V] {H : SimpleGraph V} {t s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (h : IsExtensibleMBE H t s ω c) : ∃ j : Fin s, IsExtensibleSeed H t s c j :=
  h.2.2

/-- Cyclic shifts of the spine preserve extensible matching book embeddings. -/
theorem IsExtensibleMBE.comp_finAdd {V : Type*} [Fintype V] {H : SimpleGraph V} {t s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (h : IsExtensibleMBE H t s ω c) (d : Fin (Fintype.card (V × Fin s))) :
    IsExtensibleMBE H t s (ω.trans (finAddPerm d)) c :=
  ⟨h.1.comp_finAdd d, h.2.1.comp_finAdd d, h.2.2⟩

/-! ### Cycle arithmetic helpers and hidden parity separation -/

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ b = a + 1 ∨ b = a - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hmem : b ∈ (cycleGraph (m + 3)).neighborSet a ↔ b = a - 1 ∨ b = a + 1 := by
    rw [cycleGraph_neighborSet]; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact hmem.trans or_comm

private lemma cycleGraph_boxProd_degree_eq {V : Type*} {H : SimpleGraph V} [H.LocallyFinite]
    {t s : ℕ} (hreg : H.IsRegularOfDegree t) (hs : 3 ≤ s) (v : V × Fin s)
    {inst : Fintype ((H □ cycleGraph s).neighborSet v)} :
    @SimpleGraph.degree _ (H □ cycleGraph s) v inst = t + 2 := by
  let inst' := SimpleGraph.boxProdFintypeNeighborSet (G := H) (H := cycleGraph s) v
  have h : @SimpleGraph.degree _ (H □ cycleGraph s) v inst' = t + 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 3 := ⟨s - 3, by omega⟩
    rw [degree_boxProd, hreg v.1, cycleGraph_degree_three_le]
  rwa [Subsingleton.elim inst inst']

private lemma even_card_of_involution {V : Type*} (f : V → V) :
    ∀ n : ℕ, ∀ s : Finset V, s.card = n →
      (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) → Even s.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hf
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨hfx, hffx, hne⟩ := hf x hx
      let s' := (s.erase x).erase (f x)
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase x).card :=
          Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, hfx⟩)
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hf' : ∀ y ∈ s', f y ∈ s' ∧ f (f y) = y ∧ f y ≠ y := fun y hy ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hy
        obtain ⟨hfys, hffy, hfyne⟩ := hf y hy.2.2
        exact ⟨Finset.mem_erase.mpr ⟨fun heq ↦ hy.2.1 (by rw [← hffx, ← heq, hffy]),
          Finset.mem_erase.mpr ⟨fun heq ↦ hy.1 (by rw [← hffy, heq]), hfys⟩⟩, hffy, hfyne⟩
      rw [← hcard']
      exact (ih s'.card (by omega) s' rfl hf').add ⟨1, rfl⟩

/-- **Hidden parity separation**: if `H` is `t`-regular and non-bipartite, `s ≥ 3`, and an
en-bloc `(t + 3)`-page matching book embedding of `H □ C_s` avoids `{c₁, c₂}` inside block `j`,
`u ∈ {c₁, c₂}` in the before-matching of `j`, and `v ∈ {c₁, c₂}` in the after-matching of `j`,
then necessarily `u ≠ v`. -/
theorem hidden_parity_separation {V : Type*} [Fintype V] {H : SimpleGraph V} [H.LocallyFinite]
    {t s : ℕ} [NeZero s] (hreg : H.IsRegularOfDegree t) (hnb : ¬ H.IsBipartite) (hs : 3 ≤ s)
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hlen : IsEnBlocLayout V s ω)
    (hmbe : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω c)
    {j : Fin s} {c₁ c₂ u v : Fin (t + 3)}
    (hcne : c₁ ≠ c₂)
    (hint : ∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j) (x₂, j)),
      c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₁ ∧ c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ c₂)
    (hu : u ∈ ({c₁, c₂} : Set (Fin (t + 3))))
    (hbefore : ∀ x (h : (H □ cycleGraph s).Adj (x, j - 1) (x, j)),
      c ⟨s((x, j - 1), (x, j)), h⟩ ≠ u)
    (hv : v ∈ ({c₁, c₂} : Set (Fin (t + 3))))
    (hafter : ∀ x (h : (H □ cycleGraph s).Adj (x, j) (x, j + 1)),
      c ⟨s((x, j), (x, j + 1)), h⟩ ≠ v) :
    u ≠ v := by
  classical
  intro huv
  subst huv
  obtain ⟨d, hord⟩ := hlen
  let ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)) := ω.trans (finAddPerm d)
  have hord₀ : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂ := hord
  have hmbe₀ : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω₀ c := hmbe.comp_finAdd d
  let G := H □ cycleGraph s
  have hav_all : ∀ (x : V) (w : G.neighborSet (x, j)),
      c ⟨s((x, j), w.1), w.2⟩ ≠ u := by
    intro x ⟨⟨y, k⟩, hadj⟩
    rcases boxProd_adj.mp hadj with ⟨_, rfl⟩ | ⟨hk, rfl⟩
    · have h12 := hint x y hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact h12.1
      · exact h12.2
    · rcases (cycleGraph_adj_iff_add_one hs j k).mp hk with rfl | rfl
      · exact hafter x hadj
      · have hadj' : G.Adj (x, j - 1) (x, j) := hadj.symm
        have hsub : (⟨s((x, j), (x, j - 1)), hadj⟩ : G.edgeSet) =
            ⟨s((x, j - 1), (x, j)), hadj'⟩ := Subtype.ext Sym2.eq_swap
        rw [hsub]
        exact hbefore x hadj'
  have hbij : ∀ x : V,
      Function.Bijective (fun w : G.neighborSet (x, j) ↦
        (⟨c ⟨s((x, j), w.1), w.2⟩, hav_all x w⟩ : {κ : Fin (t + 3) // κ ≠ u})) := by
    intro x
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro w₁ w₂ heq
      have hcol : c ⟨s((x, j), w₁.1), w₁.2⟩ = c ⟨s((x, j), w₂.1), w₂.2⟩ :=
        congrArg Subtype.val heq
      have hprop := isProperEdgeColoring_iff_forall_adj.mp hmbe₀.isProperEdgeColoring
      exact Subtype.ext (hprop (x, j) w₁.1 w₂.1 w₁.2 w₂.2 hcol)
    · rw [card_neighborSet_eq_degree, cycleGraph_boxProd_degree_eq hreg hs (x, j)]
      have hcard_sub : Fintype.card {κ : Fin (t + 3) // κ ≠ u} + 1 = Fintype.card (Fin (t + 3)) :=
        Fintype.card_subtype_compl (fun κ ↦ κ = u) ▸ by simp
      rw [Fintype.card_fin] at hcard_sub
      omega
  have step : ∀ x y : V, H.Adj x y → ω₀ (x, j) < ω₀ (y, j) →
      (ω₀ (x, j)).val % 2 ≠ (ω₀ (y, j)).val % 2 := by
    intro x y hadj hlt
    have hadjG : G.Adj (x, j) (y, j) := boxProd_adj_left.mpr hadj
    let κ : Fin (t + 3) := c ⟨s((x, j), (y, j)), hadjG⟩
    have hκ : κ ≠ u := hav_all x ⟨(y, j), hadjG⟩
    let mateG : V → V × Fin s := fun z ↦ ((hbij z).2 ⟨κ, hκ⟩).choose.1
    have hmateG_adj : ∀ z, G.Adj (z, j) (mateG z) := fun z ↦ ((hbij z).2 ⟨κ, hκ⟩).choose.2
    have hmateG_col : ∀ z, c ⟨s((z, j), mateG z), hmateG_adj z⟩ = κ :=
      fun z ↦ congrArg Subtype.val ((hbij z).2 ⟨κ, hκ⟩).choose_spec
    have hmateG_uniq : ∀ z w (hw : G.Adj (z, j) w), c ⟨s((z, j), w), hw⟩ = κ → w = mateG z := by
      intro z w hw hcol
      have hinj := (hbij z).1 (a₁ := ⟨w, hw⟩) (a₂ := ⟨mateG z, hmateG_adj z⟩)
        (Subtype.ext (hcol.trans (hmateG_col z).symm))
      exact congrArg Subtype.val hinj
    have hmate_x : mateG x = (y, j) := (hmateG_uniq x (y, j) hadjG rfl).symm
    have hmate_y : mateG y = (x, j) := by
      symm
      refine hmateG_uniq y (x, j) hadjG.symm ?_
      dsimp [κ]
      congr 1
      exact Subtype.ext Sym2.eq_swap
    let S : Finset V := Finset.univ.filter fun z ↦ ω₀ (x, j) < ω₀ (z, j) ∧ ω₀ (z, j) < ω₀ (y, j)
    let mateV : V → V := fun z ↦ (mateG z).1
    have hS_inv : ∀ z ∈ S, mateV z ∈ S ∧ mateV (mateV z) = z ∧ mateV z ≠ z := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨_, hxz, hzy⟩ := hz
      have hIcc : ω₀ (mateG z) ∈ Set.Icc (chordLo ω₀ s((x, j), (y, j)))
          (chordHi ω₀ s((x, j), (y, j))) := by
        by_contra hnot
        have hzIoo : ω₀ (z, j) ∈ Set.Ioo (chordLo ω₀ s((x, j), (y, j)))
            (chordHi ω₀ s((x, j), (y, j))) := by
          simp [chordLo_mk, chordHi_mk, min_eq_left hlt.le, max_eq_right hlt.le, hxz, hzy]
        have hcross := IsChordCrossing.of_mem_Ioo_of_not_mem_Icc hzIoo hnot
        exact hmbe₀.isNoncrossing.ne_of_isChordCrossing (e₁ := ⟨s((x, j), (y, j)), hadjG⟩)
          (e₂ := ⟨s((z, j), mateG z), hmateG_adj z⟩) hcross (hmateG_col z).symm
      rw [Set.mem_Icc, chordLo_mk, chordHi_mk, min_eq_left hlt.le, max_eq_right hlt.le] at hIcc
      have hsnd_eq : (mateG z).2 = j :=
        snd_eq_of_between_of_lt hord₀ (v₁ := (x, j)) (v₂ := (y, j)) rfl hIcc.1 hIcc.2
      have hmate_eq : mateG z = (mateV z, j) := Prod.ext rfl hsnd_eq
      have hback : mateG (mateV z) = (z, j) := by
        symm
        refine hmateG_uniq (mateV z) (z, j) (hmate_eq ▸ (hmateG_adj z).symm) ?_
        have hswap : s((mateV z, j), (z, j)) = s((z, j), mateG z) := by
          rw [hmate_eq, Sym2.eq_swap]
        rw [← hmateG_col z]
        congr 1
        exact Subtype.ext hswap
      have hne_x : mateV z ≠ x := by
        intro hzx
        have hback' := hback
        rw [hzx, hmate_x] at hback'
        exact hzy.ne (congrArg (fun p ↦ ω₀ p) hback'.symm)
      have hne_y : mateV z ≠ y := by
        intro hzy'
        have hback' := hback
        rw [hzy', hmate_y] at hback'
        exact hxz.ne' (congrArg (fun p ↦ ω₀ p) hback'.symm)
      have hne_self : mateV z ≠ z := by
        intro heq
        have hadj_self := hmateG_adj z
        rw [hmate_eq, heq] at hadj_self
        exact G.loopless.irrefl (z, j) hadj_self
      have hmem_S : mateV z ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (by simpa [hmate_eq] using hIcc.1)
            (fun heq ↦ hne_x (Prod.ext_iff.mp (ω₀.injective heq.symm)).1),
          lt_of_le_of_ne (by simpa [hmate_eq] using hIcc.2)
            (fun heq ↦ hne_y (Prod.ext_iff.mp (ω₀.injective heq)).1)⟩
      exact ⟨hmem_S, congrArg Prod.fst hback, hne_self⟩
    have heven : Even S.card := even_card_of_involution mateV S.card S rfl hS_inv
    have hScard : S.card = (Finset.Ioo (ω₀ (x, j)).val (ω₀ (y, j)).val).card := by
      refine Finset.card_bij (fun z _ ↦ (ω₀ (z, j)).val) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz
        exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp hz.2.1, Fin.lt_def.mp hz.2.2⟩
      · intro z₁ _ z₂ _ heq
        exact (Prod.ext_iff.mp (ω₀.injective (Fin.ext heq))).1
      · intro m hm
        rw [Finset.mem_Ioo] at hm
        have hm_lt : m < Fintype.card (V × Fin s) := hm.2.trans (ω₀ (y, j)).isLt
        let p : Fin (Fintype.card (V × Fin s)) := ⟨m, hm_lt⟩
        have hsnd_p : (ω₀.symm p).2 = j := by
          refine snd_eq_of_between_of_lt hord₀ (v₁ := (x, j)) (v₂ := (y, j)) rfl ?_ ?_
          · rw [ω₀.apply_symm_apply]; exact hm.1.le
          · rw [ω₀.apply_symm_apply]; exact hm.2.le
        refine ⟨(ω₀.symm p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have hη : ((ω₀.symm p).1, j) = ω₀.symm p := Prod.ext rfl hsnd_p.symm
          rw [hη, ω₀.apply_symm_apply]
          exact Fin.lt_def.mpr hm.1
        · have hη : ((ω₀.symm p).1, j) = ω₀.symm p := Prod.ext rfl hsnd_p.symm
          rw [hη, ω₀.apply_symm_apply]
          exact Fin.lt_def.mpr hm.2
        · have hη : ((ω₀.symm p).1, j) = ω₀.symm p := Prod.ext rfl hsnd_p.symm
          rw [hη, ω₀.apply_symm_apply]
    rw [hScard, Nat.card_Ioo] at heven
    have hval_lt : (ω₀ (x, j)).val < (ω₀ (y, j)).val := hlt
    obtain ⟨q, hq⟩ := heven
    omega
  apply hnb
  refine ⟨Coloring.mk (fun x ↦ ⟨(ω₀ (x, j)).val % 2, Nat.mod_lt _ two_pos⟩) ?_⟩
  intro x y hadj hcol
  have hmod_eq : (ω₀ (x, j)).val % 2 = (ω₀ (y, j)).val % 2 := Fin.mk.inj hcol
  rcases lt_trichotomy (ω₀ (x, j)) (ω₀ (y, j)) with hlt | heq | hgt
  · exact step x y hadj hlt hmod_eq
  · exact H.ne_of_adj hadj (Prod.ext_iff.mp (ω₀.injective heq)).1
  · exact step y x hadj.symm hgt hmod_eq.symm

/-- Under the hypotheses of `hidden_parity_separation`, every extensible seed `j` has two
distinct colors `β ≠ α` avoided internally in block `j`, with `β` avoided on the before-matching
and `α` avoided on the after-matching. -/
theorem IsExtensibleSeed.exists_separated_colors {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] {t s : ℕ} (hreg : H.IsRegularOfDegree t) (hnb : ¬ H.IsBipartite)
    (hs : 3 ≤ s) {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hlen : IsEnBlocLayout V s ω)
    (hmbe : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω c)
    {j : Fin s} (hseed : IsExtensibleSeed H t s c j) :
    let _ : NeZero s := ⟨by omega⟩
    ∃ β α : Fin (t + 3), β ≠ α ∧
      (∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j) (x₂, j)),
        c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ β ∧ c ⟨s((x₁, j), (x₂, j)), h⟩ ≠ α) ∧
      (∀ x (h : (H □ cycleGraph s).Adj (x, j - 1) (x, j)),
        c ⟨s((x, j - 1), (x, j)), h⟩ ≠ β) ∧
      (∀ x (h : (H □ cycleGraph s).Adj (x, j) (x, j + 1)),
        c ⟨s((x, j), (x, j + 1)), h⟩ ≠ α) := by
  let _ : NeZero s := ⟨by omega⟩
  obtain ⟨c₁, c₂, hcne, hint, ⟨u, hu, hbef⟩, ⟨v, hv, haft⟩⟩ := hseed
  have huv : u ≠ v :=
    hidden_parity_separation hreg hnb hs hlen hmbe hcne hint hu hbef hv haft
  refine ⟨u, v, huv, fun x₁ x₂ h ↦ ?_, hbef, haft⟩
  have h12 := hint x₁ x₂ h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact h12
  · exact ⟨h12.2, h12.1⟩
  · exact absurd rfl huv

end Papers.arxiv_2108_11839
