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
public import Papers.arxiv_2108_11839.BaseEmbeddings
public import Papers.arxiv_2108_11839.ExtensibleLayout
public import Papers.arxiv_2108_11839.ReplicationConstruction
public import Papers.arxiv_2108_11839.ReplicationNoncrossing
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.SimpleGraph.MatchingBookProduct
import Mathlib.Tactic.FinCases

/-!
# Theorem 1, Seed Verification, and Figure 4 (`C_3 □ C_5`)

This module completes Section 3 (Theorem 1 and Figure 4) of Joslin–Kainen–Overbay (*On
dispersability of some products of cycles*, `arXiv:2108.11839`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_11839.extended_isMatchingBookEmbedding`,
  `Papers.arxiv_2108_11839.extended_isExtensibleMBE`,
  `Papers.arxiv_2108_11839.ExtendsEmbedding`,
  `Papers.arxiv_2108_11839.extended_extendsEmbedding`: proof that the replicated construction
  is an extensible `(t + 3)`-page matching book embedding faithfully extending `(ω, c)`.
- `Papers.arxiv_2108_11839.theorem_1`,
  `Papers.arxiv_2108_11839.extends_isExtensibleMBE_iter`,
  `Papers.arxiv_2108_11839.matchingBookThickness_le_of_isExtensibleMBE`,
  `Papers.arxiv_2108_11839.isNearlyDispersable_of_isExtensibleMBE`: Theorem 1 and its iterated
  extension and near-dispersability consequences for all `n ≥ s` with `2 ∣ (n - s)`.
- `Papers.arxiv_2108_11839.lemma1_isExtensibleMBE`,
  `Papers.arxiv_2108_11839.lemma2_isExtensibleMBE`,
  `Papers.arxiv_2108_11839.figure4Order`, `Papers.arxiv_2108_11839.figure4Coloring`,
  `Papers.arxiv_2108_11839.figure4_C3_boxProd_C5`: seed verification for Lemmas 1 and 2 and
  explicit `C_3 □ C_5` specialization (Figure 4).

## Source correspondence

- `MJMS-mbt-prod-odd-cycles_final.tex` (Section 3, lines
  194–217): Lemma 1 and Lemma 2 seeds, Theorem 1, and Figure 4 (`C3C5`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_11839

open SimpleGraph

/-! ### Cycle arithmetic and helper lemmas -/

private lemma fin_sub_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    (a - 1).val = if 0 < a.val then a.val - 1 else n - 1 := by
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_sub, h1]
  have ha := a.isLt
  split_ifs with h
  · rw [show n - 1 + a.val = (a.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show a.val = 0 by omega, add_zero, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj a (a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [cycleGraph_adj]; exact Or.inr (by simp [add_sub_cancel_left])

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj (a - 1) a := by
  simpa [sub_add_cancel] using cycleGraph_adj_add_one hn (a - 1)

private lemma edgeSet_mk_eq_of_eq {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} :
    (⟨s(u₁, v₁), h₁⟩ : G.edgeSet) = ⟨s(u₂, v₂), h₂⟩ := by
  subst hu hv; rfl

private lemma cycleGraph_boxProd_degree_eq {V : Type*} {H : SimpleGraph V} [H.LocallyFinite]
    {t s : ℕ} (hreg : H.IsRegularOfDegree t) (hs : 3 ≤ s) (v : V × Fin s)
    {inst : Fintype ((H □ cycleGraph s).neighborSet v)} :
    @SimpleGraph.degree _ (H □ cycleGraph s) v inst = t + 2 := by
  let inst' := SimpleGraph.boxProdFintypeNeighborSet (G := H) (H := cycleGraph s) v
  have h : @SimpleGraph.degree _ (H □ cycleGraph s) v inst' = t + 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 3 := ⟨s - 3, by omega⟩
    rw [degree_boxProd, hreg v.1, cycleGraph_degree_three_le]
  rwa [Subsingleton.elim inst inst']

private lemma nonempty_of_not_isBipartite {V : Type*} {H : SimpleGraph V}
    (hnb : ¬ H.IsBipartite) : Nonempty V := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  exact hnb ⟨Coloring.mk (fun v ↦ isEmptyElim v) fun {v} ↦ isEmptyElim v⟩

/-! ### Extensibility and Theorem 1 -/

/-- The replicated `(t + 3)`-page layout and coloring form a valid matching book embedding of
`H □ cycleGraph (s + r)`. -/
theorem extended_isMatchingBookEmbedding {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
    {t s : ℕ} (hs : 3 ≤ s) (r : ℕ) (hr_pos : 0 < r) (hr_even : Even r)
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hmbe : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω₀ c)
    {j₀ : Fin s} {β α : Fin (t + 3)} (hβα : β ≠ α)
    (hint : ∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
      c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α)
    (hbef : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
        c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β)
    (haft : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
        c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α) :
    (H □ cycleGraph (s + r)).IsMatchingBookEmbedding (t + 3)
      (extendedOrder r ω₀ hord j₀) (extendedColoring hs r c j₀ β α) := by
  let _ : NeZero (s + r) := ⟨by omega⟩
  let _ : NeZero s := ⟨by omega⟩
  rw [isMatchingBookEmbedding_iff]
  exact ⟨isNoncrossing_extendedColoring hs r hr_pos hr_even hord hmbe hβα hint hbef haft,
    extended_surjective hs r hmbe.surjective j₀ β α⟩

/-- The replicated `(t + 3)`-page layout and coloring form an *extensible* matching book embedding
of `H □ cycleGraph (s + r)` (with copy `0` of `j₀` serving as a seed). -/
theorem extended_isExtensibleMBE {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
    {t s : ℕ} (hs : 3 ≤ s) (r : ℕ) (hr_pos : 0 < r) (hr_even : Even r)
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hmbe : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω₀ c)
    {j₀ : Fin s} {β α : Fin (t + 3)} (hβα : β ≠ α)
    (hint : ∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
      c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α)
    (hbef : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
        c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β)
    (haft : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
        c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α) :
    IsExtensibleMBE H t (s + r)
      (extendedOrder r ω₀ hord j₀) (extendedColoring hs r c j₀ β α) := by
  let _ : NeZero (s + r) := ⟨by omega⟩
  let _ : NeZero s := ⟨by omega⟩
  rw [isExtensibleMBE_iff]
  refine ⟨extendedOrder_isEnBlocLayout r (by omega) ω₀ hord j₀,
    extended_isMatchingBookEmbedding hs r hr_pos hr_even hord hmbe hβα hint hbef haft, ?_⟩
  let j₀' := extendBeforeIdx s r j₀ j₀
  have hj₀'_val : j₀'.val = j₀.val := by simp [j₀', extendBeforeIdx_val]
  have hproj_j₀' : extendProjBlock j₀ j₀' = j₀ := extendProjBlock_beforeIdx j₀ j₀
  refine ⟨j₀', isExtensibleSeed_iff.mpr ⟨β, α, hβα, fun x₁ x₂ h ↦ ?_,
    ⟨β, by simp, fun x h ↦ ?_⟩, ⟨α, by simp, fun x h ↦ ?_⟩⟩⟩
  · rw [extendedColoring_internal hs r c j₀ β α j₀' h]
    have hJ : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀) :=
      boxProd_adj_left.mpr (boxProd_adj_left.mp h)
    rw [edgeSet_mk_eq_of_eq (congrArg (x₁, ·) hproj_j₀') (congrArg (x₂, ·) hproj_j₀') (h₂ := hJ)]
    exact hint x₁ x₂ hJ
  · have hj := j₀.isLt
    have hsub_val : (j₀' - 1).val = if 0 < j₀.val then j₀.val - 1 else s + r - 1 := by
      rw [fin_sub_one_val (by omega), hj₀'_val]
    have hnot : ¬ (j₀.val ≤ (j₀' - 1).val ∧ (j₀' - 1).val < j₀.val + r) := by
      rw [hsub_val]; split_ifs <;> omega
    have hJ : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ (j₀' - 1))
        (x, extendProjBlock j₀ (j₀' - 1) + 1) :=
      boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
    have h' : (H □ cycleGraph (s + r)).Adj (x, j₀' - 1) (x, (j₀' - 1) + 1) := by
      simpa [sub_add_cancel] using h
    rw [edgeSet_mk_eq_of_eq rfl (congrArg (x, ·) (sub_add_cancel j₀' 1).symm) (h₂ := h'),
      extendedColoring_oldBridge hs r c j₀ β α x (j₀' - 1) hnot h' hJ]
    have hproj_sub : extendProjBlock j₀ (j₀' - 1) = j₀ - 1 := by
      have hsucc := extendProjBlock_succ_of_not_bridge hs hnot
      rw [sub_add_cancel, hproj_j₀'] at hsucc
      exact eq_sub_of_add_eq hsucc.symm
    have hJb : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀) :=
      boxProd_adj_right.mpr (cycleGraph_adj_sub_one hs j₀)
    rw [edgeSet_mk_eq_of_eq (congrArg (x, ·) hproj_sub)
      (congrArg (x, ·) (by rw [hproj_sub, sub_add_cancel])) (h₂ := hJb)]
    exact hbef x hJb
  · have hb : j₀.val ≤ j₀'.val ∧ j₀'.val < j₀.val + r := by omega
    rw [extendedColoring_newBridge hs r c j₀ β α x j₀' hb h,
      ite_eq_left_iff.mpr (fun heq ↦ absurd (by simp [hj₀'_val]) heq)]
    exact hβα

/-- Faithful extension predicate relating `(ω', c')` on `H □ C_{s+r}` to `(ω, c)` on
`H □ C_s`: some seed `j₀ : Fin s` is replicated into `r + 1` alternating-orientation copies
`j₀ + δ` (`0 ≤ δ ≤ r`) joined by monochromatic alternating `β, α` bridges while preserving
unsplit block orderings, internal colorings, the before-matching of copy `0`, the after-matching
of copy `r`, and all unsplit cycle edges. -/
def ExtendsEmbedding {V : Type*} [Fintype V] (H : SimpleGraph V) (t s r : ℕ)
    (ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3)))
    (ω' : V × Fin (s + r) ≃ Fin (Fintype.card (V × Fin (s + r))))
    (c' : (H □ cycleGraph (s + r)).EdgeLabeling (Fin (t + 3))) : Prop :=
  ∃ j₀ : Fin s, IsExtensibleSeed H t s c j₀ ∧
    let _ : NeZero s := ⟨j₀.pos.ne'⟩
    let _ : NeZero (s + r) := ⟨Nat.ne_of_gt (Nat.add_pos_left j₀.pos r)⟩
    (∃ d : Fin (Fintype.card (V × Fin s)), ∃ d' : Fin (Fintype.card (V × Fin (s + r))),
      (∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
      (∀ v₁ v₂ : V × Fin (s + r), v₁.2 < v₂.2 →
        finAddPerm d' (ω' v₁) < finAddPerm d' (ω' v₂)) ∧
      (∀ v₁ v₂ : V × Fin s,
        finAddPerm d' (ω' (v₁.1, extendBeforeIdx s r j₀ v₁.2)) <
          finAddPerm d' (ω' (v₂.1, extendBeforeIdx s r j₀ v₂.2)) ↔
        finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
      (∀ v₁ v₂ : V × Fin s,
        finAddPerm d' (ω' (v₁.1, extendAfterIdx s r j₀ v₁.2)) <
          finAddPerm d' (ω' (v₂.1, extendAfterIdx s r j₀ v₂.2)) ↔
        finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
      (∀ (x₁ x₂ : V) (δ : Fin (r + 1)),
        (finAddPerm d' (ω' (x₁, extendCopyIdx s r j₀ δ)) <
          finAddPerm d' (ω' (x₂, extendCopyIdx s r j₀ δ))) ↔
        if δ.val % 2 = 1 then finAddPerm d (ω (x₂, j₀)) < finAddPerm d (ω (x₁, j₀))
        else finAddPerm d (ω (x₁, j₀)) < finAddPerm d (ω (x₂, j₀)))) ∧
    (∀ (x₁ x₂ : V) (k : Fin (s + r))
        (h' : (H □ cycleGraph (s + r)).Adj (x₁, k) (x₂, k))
        (h : (H □ cycleGraph s).Adj (x₁, extendProjBlock j₀ k) (x₂, extendProjBlock j₀ k)),
      c' ⟨s((x₁, k), (x₂, k)), h'⟩ =
        c ⟨s((x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k)), h⟩) ∧
    (∀ (x : V) (k : Fin s), k ≠ j₀ →
        ∀ (h' : (H □ cycleGraph (s + r)).Adj
          (x, extendBeforeIdx s r j₀ k) (x, extendBeforeIdx s r j₀ k + 1))
        (h : (H □ cycleGraph s).Adj (x, k) (x, k + 1)),
      c' ⟨s((x, extendBeforeIdx s r j₀ k), (x, extendBeforeIdx s r j₀ k + 1)), h'⟩ =
        c ⟨s((x, k), (x, k + 1)), h⟩) ∧
    (∀ (x : V)
        (h' : (H □ cycleGraph (s + r)).Adj
          (x, extendAfterIdx s r j₀ j₀) (x, extendAfterIdx s r j₀ j₀ + 1))
        (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
      c' ⟨s((x, extendAfterIdx s r j₀ j₀), (x, extendAfterIdx s r j₀ j₀ + 1)), h'⟩ =
        c ⟨s((x, j₀), (x, j₀ + 1)), h⟩) ∧
    (∃ β α : Fin (t + 3), β ≠ α ∧
      (∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
        c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α) ∧
      (∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
        c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β) ∧
      (∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
        c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α) ∧
      (∀ (x : V) (a : Fin (s + r)), j₀.val ≤ a.val ∧ a.val < j₀.val + r →
          ∀ (h' : (H □ cycleGraph (s + r)).Adj (x, a) (x, a + 1)),
        c' ⟨s((x, a), (x, a + 1)), h'⟩ = if (a.val - j₀.val) % 2 = 0 then β else α))

/-- Definitional expansion of `ExtendsEmbedding`. -/
theorem extendsEmbedding_def {V : Type*} [Fintype V] (H : SimpleGraph V) (t s r : ℕ)
    (ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3)))
    (ω' : V × Fin (s + r) ≃ Fin (Fintype.card (V × Fin (s + r))))
    (c' : (H □ cycleGraph (s + r)).EdgeLabeling (Fin (t + 3))) :
    ExtendsEmbedding H t s r ω c ω' c' =
      (∃ j₀ : Fin s, IsExtensibleSeed H t s c j₀ ∧
        let _ : NeZero s := ⟨j₀.pos.ne'⟩
        let _ : NeZero (s + r) := ⟨Nat.ne_of_gt (Nat.add_pos_left j₀.pos r)⟩
        (∃ d : Fin (Fintype.card (V × Fin s)), ∃ d' : Fin (Fintype.card (V × Fin (s + r))),
          (∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
          (∀ v₁ v₂ : V × Fin (s + r), v₁.2 < v₂.2 →
            finAddPerm d' (ω' v₁) < finAddPerm d' (ω' v₂)) ∧
          (∀ v₁ v₂ : V × Fin s,
            finAddPerm d' (ω' (v₁.1, extendBeforeIdx s r j₀ v₁.2)) <
              finAddPerm d' (ω' (v₂.1, extendBeforeIdx s r j₀ v₂.2)) ↔
            finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
          (∀ v₁ v₂ : V × Fin s,
            finAddPerm d' (ω' (v₁.1, extendAfterIdx s r j₀ v₁.2)) <
              finAddPerm d' (ω' (v₂.1, extendAfterIdx s r j₀ v₂.2)) ↔
            finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
          (∀ (x₁ x₂ : V) (δ : Fin (r + 1)),
            (finAddPerm d' (ω' (x₁, extendCopyIdx s r j₀ δ)) <
              finAddPerm d' (ω' (x₂, extendCopyIdx s r j₀ δ))) ↔
            if δ.val % 2 = 1 then finAddPerm d (ω (x₂, j₀)) < finAddPerm d (ω (x₁, j₀))
            else finAddPerm d (ω (x₁, j₀)) < finAddPerm d (ω (x₂, j₀)))) ∧
        (∀ (x₁ x₂ : V) (k : Fin (s + r))
            (h' : (H □ cycleGraph (s + r)).Adj (x₁, k) (x₂, k))
            (h : (H □ cycleGraph s).Adj (x₁, extendProjBlock j₀ k) (x₂, extendProjBlock j₀ k)),
          c' ⟨s((x₁, k), (x₂, k)), h'⟩ =
            c ⟨s((x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k)), h⟩) ∧
        (∀ (x : V) (k : Fin s), k ≠ j₀ →
            ∀ (h' : (H □ cycleGraph (s + r)).Adj
              (x, extendBeforeIdx s r j₀ k) (x, extendBeforeIdx s r j₀ k + 1))
            (h : (H □ cycleGraph s).Adj (x, k) (x, k + 1)),
          c' ⟨s((x, extendBeforeIdx s r j₀ k), (x, extendBeforeIdx s r j₀ k + 1)), h'⟩ =
            c ⟨s((x, k), (x, k + 1)), h⟩) ∧
        (∀ (x : V)
            (h' : (H □ cycleGraph (s + r)).Adj
              (x, extendAfterIdx s r j₀ j₀) (x, extendAfterIdx s r j₀ j₀ + 1))
            (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
          c' ⟨s((x, extendAfterIdx s r j₀ j₀), (x, extendAfterIdx s r j₀ j₀ + 1)), h'⟩ =
            c ⟨s((x, j₀), (x, j₀ + 1)), h⟩) ∧
        (∃ β α : Fin (t + 3), β ≠ α ∧
          (∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
            c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α) ∧
          (∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
            c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β) ∧
          (∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
            c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α) ∧
          (∀ (x : V) (a : Fin (s + r)), j₀.val ≤ a.val ∧ a.val < j₀.val + r →
              ∀ (h' : (H □ cycleGraph (s + r)).Adj (x, a) (x, a + 1)),
            c' ⟨s((x, a), (x, a + 1)), h'⟩ = if (a.val - j₀.val) % 2 = 0 then β else α))) := by
  rfl

/-- Characterization of `ExtendsEmbedding`. -/
theorem extendsEmbedding_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {t s r : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    {ω' : V × Fin (s + r) ≃ Fin (Fintype.card (V × Fin (s + r)))}
    {c' : (H □ cycleGraph (s + r)).EdgeLabeling (Fin (t + 3))} :
    ExtendsEmbedding H t s r ω c ω' c' ↔
      ∃ j₀ : Fin s, IsExtensibleSeed H t s c j₀ ∧
        let _ : NeZero s := ⟨j₀.pos.ne'⟩
        let _ : NeZero (s + r) := ⟨Nat.ne_of_gt (Nat.add_pos_left j₀.pos r)⟩
        (∃ d : Fin (Fintype.card (V × Fin s)), ∃ d' : Fin (Fintype.card (V × Fin (s + r))),
          (∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
          (∀ v₁ v₂ : V × Fin (s + r), v₁.2 < v₂.2 →
            finAddPerm d' (ω' v₁) < finAddPerm d' (ω' v₂)) ∧
          (∀ v₁ v₂ : V × Fin s,
            finAddPerm d' (ω' (v₁.1, extendBeforeIdx s r j₀ v₁.2)) <
              finAddPerm d' (ω' (v₂.1, extendBeforeIdx s r j₀ v₂.2)) ↔
            finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
          (∀ v₁ v₂ : V × Fin s,
            finAddPerm d' (ω' (v₁.1, extendAfterIdx s r j₀ v₁.2)) <
              finAddPerm d' (ω' (v₂.1, extendAfterIdx s r j₀ v₂.2)) ↔
            finAddPerm d (ω v₁) < finAddPerm d (ω v₂)) ∧
          (∀ (x₁ x₂ : V) (δ : Fin (r + 1)),
            (finAddPerm d' (ω' (x₁, extendCopyIdx s r j₀ δ)) <
              finAddPerm d' (ω' (x₂, extendCopyIdx s r j₀ δ))) ↔
            if δ.val % 2 = 1 then finAddPerm d (ω (x₂, j₀)) < finAddPerm d (ω (x₁, j₀))
            else finAddPerm d (ω (x₁, j₀)) < finAddPerm d (ω (x₂, j₀)))) ∧
        (∀ (x₁ x₂ : V) (k : Fin (s + r))
            (h' : (H □ cycleGraph (s + r)).Adj (x₁, k) (x₂, k))
            (h : (H □ cycleGraph s).Adj (x₁, extendProjBlock j₀ k) (x₂, extendProjBlock j₀ k)),
          c' ⟨s((x₁, k), (x₂, k)), h'⟩ =
            c ⟨s((x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k)), h⟩) ∧
        (∀ (x : V) (k : Fin s), k ≠ j₀ →
            ∀ (h' : (H □ cycleGraph (s + r)).Adj
              (x, extendBeforeIdx s r j₀ k) (x, extendBeforeIdx s r j₀ k + 1))
            (h : (H □ cycleGraph s).Adj (x, k) (x, k + 1)),
          c' ⟨s((x, extendBeforeIdx s r j₀ k), (x, extendBeforeIdx s r j₀ k + 1)), h'⟩ =
            c ⟨s((x, k), (x, k + 1)), h⟩) ∧
        (∀ (x : V)
            (h' : (H □ cycleGraph (s + r)).Adj
              (x, extendAfterIdx s r j₀ j₀) (x, extendAfterIdx s r j₀ j₀ + 1))
            (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
          c' ⟨s((x, extendAfterIdx s r j₀ j₀), (x, extendAfterIdx s r j₀ j₀ + 1)), h'⟩ =
            c ⟨s((x, j₀), (x, j₀ + 1)), h⟩) ∧
        (∃ β α : Fin (t + 3), β ≠ α ∧
          (∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
            c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α) ∧
          (∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
            c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β) ∧
          (∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
            c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α) ∧
          (∀ (x : V) (a : Fin (s + r)), j₀.val ≤ a.val ∧ a.val < j₀.val + r →
              ∀ (h' : (H □ cycleGraph (s + r)).Adj (x, a) (x, a + 1)),
            c' ⟨s((x, a), (x, a + 1)), h'⟩ = if (a.val - j₀.val) % 2 = 0 then β else α)) :=
  Iff.rfl

private lemma extendsEmbedding_of_finAdd_left {V : Type*} [Fintype V] {H : SimpleGraph V}
    {t s r : ℕ} {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {d : Fin (Fintype.card (V × Fin s))} {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    {ω' : V × Fin (s + r) ≃ Fin (Fintype.card (V × Fin (s + r)))}
    {c' : (H □ cycleGraph (s + r)).EdgeLabeling (Fin (t + 3))}
    (h : ExtendsEmbedding H t s r (ω.trans (finAddPerm d)) c ω' c') :
    ExtendsEmbedding H t s r ω c ω' c' := by
  obtain ⟨j₀, hseed, ⟨d₁, d', h1, h2, h3, h4, h5⟩, hrest⟩ := h
  have : NeZero (Fintype.card (V × Fin s)) := ⟨d.pos.ne'⟩
  have hadd : ∀ v, finAddPerm (d + d₁) (ω v) = finAddPerm d₁ ((ω.trans (finAddPerm d)) v) :=
    fun v ↦ by simp [finAddPerm_apply, add_assoc]
  refine ⟨j₀, hseed, ⟨d + d₁, d', ?_, h2, ?_, ?_, ?_⟩, hrest⟩
  · intro v₁ v₂ hv; simpa [hadd] using h1 v₁ v₂ hv
  · intro v₁ v₂; simpa [hadd] using h3 v₁ v₂
  · intro v₁ v₂; simpa [hadd] using h4 v₁ v₂
  · intro x₁ x₂ δ; simpa [hadd] using h5 x₁ x₂ δ

/-- Explicit seed replication `extendedOrder`, `extendedColoring` faithfully extends a linearly
block-ordered embedding `(ω₀, c)`. -/
theorem extended_extendsEmbedding {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
    {t s : ℕ} (hs : 3 ≤ s) (r : ℕ) (hr_even : Even r)
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    {j₀ : Fin s} {β α : Fin (t + 3)} (hβα : β ≠ α)
    (hint : ∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
      c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α)
    (hbef : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
        c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β)
    (haft : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
        c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α) :
    ExtendsEmbedding H t s r ω₀ c
      (extendedOrder r ω₀ hord j₀) (extendedColoring hs r c j₀ β α) := by
  let _ : NeZero s := ⟨by omega⟩
  let _ : NeZero (s + r) := ⟨by omega⟩
  have hpos0 : 0 < Fintype.card (V × Fin s) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos Fintype.card_pos (by omega)
  have hpos1 : 0 < Fintype.card (V × Fin (s + r)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos Fintype.card_pos (by omega)
  let _ : NeZero (Fintype.card (V × Fin s)) := ⟨hpos0.ne'⟩
  let _ : NeZero (Fintype.card (V × Fin (s + r))) := ⟨hpos1.ne'⟩
  have hseed : IsExtensibleSeed H t s c j₀ :=
    isExtensibleSeed_iff.mpr ⟨β, α, hβα, hint, ⟨β, by simp, hbef⟩, ⟨α, by simp, haft⟩⟩
  refine ⟨j₀, hseed, ⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ hv; simpa [finAddPerm_apply] using hord v₁ v₂ hv
  · intro v₁ v₂ hv
    simpa [finAddPerm_apply] using extendedOrder_lt_of_snd_lt r ω₀ hord j₀ hv
  · intro v₁ v₂
    simpa [finAddPerm_apply] using extendedOrder_beforeIdx_lt_iff r ω₀ hord j₀ v₁ v₂
  · intro v₁ v₂
    simpa [finAddPerm_apply] using extendedOrder_afterIdx_lt_iff r hr_even ω₀ hord j₀ v₁ v₂
  · intro x₁ x₂ δ
    simp only [finAddPerm_apply, add_zero]
    rw [extendedOrder_lt_iff_of_snd_eq r ω₀ hord j₀ x₁ x₂ (extendCopyIdx s r j₀ δ),
      extendProjBlock_copyIdx, extendIsReversed_copyIdx]
    by_cases hmod : δ.val % 2 = 1 <;> simp [hmod]
  · intro x₁ x₂ k h' h
    rw [extendedColoring_internal hs r c j₀ β α k h']
  · intro x k hk h' h
    have hval : k.val ≠ j₀.val := fun heq ↦ hk (Fin.ext heq)
    have hnot : ¬ (j₀.val ≤ (extendBeforeIdx s r j₀ k).val ∧
        (extendBeforeIdx s r j₀ k).val < j₀.val + r) := by
      simp only [extendBeforeIdx_val]; split_ifs <;> omega
    have hpa : extendProjBlock j₀ (extendBeforeIdx s r j₀ k) = k := extendProjBlock_beforeIdx j₀ k
    have hS : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ (extendBeforeIdx s r j₀ k))
        (x, extendProjBlock j₀ (extendBeforeIdx s r j₀ k) + 1) :=
      boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
    rw [extendedColoring_oldBridge hs r c j₀ β α x (extendBeforeIdx s r j₀ k) hnot h' hS]
    congr 1
    exact edgeSet_mk_eq_of_eq (congrArg (x, ·) hpa) (congrArg (x, ·) (congrArg (· + 1) hpa))
  · intro x h' h
    have hnot : ¬ (j₀.val ≤ (extendAfterIdx s r j₀ j₀).val ∧
        (extendAfterIdx s r j₀ j₀).val < j₀.val + r) := by
      rw [extendAfterIdx_val, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl _))]; omega
    have hpa : extendProjBlock j₀ (extendAfterIdx s r j₀ j₀) = j₀ := extendProjBlock_afterIdx j₀ j₀
    have hS : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ (extendAfterIdx s r j₀ j₀))
        (x, extendProjBlock j₀ (extendAfterIdx s r j₀ j₀) + 1) :=
      boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
    rw [extendedColoring_oldBridge hs r c j₀ β α x (extendAfterIdx s r j₀ j₀) hnot h' hS]
    congr 1
    exact edgeSet_mk_eq_of_eq (congrArg (x, ·) hpa) (congrArg (x, ·) (congrArg (· + 1) hpa))
  · exact ⟨β, α, hβα, hint, hbef, haft, fun x a ha h' ↦
      extendedColoring_newBridge hs r c j₀ β α x a ha h'⟩

/-- **Theorem 1 (`thm:extend`)**: if `H` is `t`-regular and non-bipartite, `s ≥ 3`, and
`H □ C_s` has an extensible `(t + 3)`-page matching book embedding `(ω, c)`, then for every even
`r > 0`, `H □ C_{s+r}` admits an extensible `(t + 3)`-page matching book embedding `(ω', c')`
faithfully extending `(ω, c)`. -/
theorem theorem_1 {V : Type*} [Fintype V] {H : SimpleGraph V} [H.LocallyFinite] {t s : ℕ}
    (hreg : H.IsRegularOfDegree t) (hnb : ¬ H.IsBipartite) (hs : 3 ≤ s)
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hext : IsExtensibleMBE H t s ω c) {r : ℕ} (hr_pos : 0 < r) (hr_even : Even r) :
    ∃ (ω' : V × Fin (s + r) ≃ Fin (Fintype.card (V × Fin (s + r))))
      (c' : (H □ cycleGraph (s + r)).EdgeLabeling (Fin (t + 3))),
      IsExtensibleMBE H t (s + r) ω' c' ∧ ExtendsEmbedding H t s r ω c ω' c' := by
  have : Nonempty V := nonempty_of_not_isBipartite hnb
  let _ : NeZero s := ⟨by omega⟩
  obtain ⟨d, hord⟩ := isEnBlocLayout_iff.mp hext.isEnBlocLayout
  let ω₀ := ω.trans (finAddPerm d)
  have hmbe₀ : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω₀ c :=
    hext.isMatchingBookEmbedding.comp_finAdd d
  obtain ⟨j₀, hseed⟩ := hext.exists_seed
  obtain ⟨β, α, hβα, hint, hbef, haft⟩ :=
    hseed.exists_separated_colors hreg hnb hs hext.isEnBlocLayout hext.isMatchingBookEmbedding
  refine ⟨extendedOrder r ω₀ hord j₀, extendedColoring hs r c j₀ β α,
    extended_isExtensibleMBE hs r hr_pos hr_even hord hmbe₀ hβα hint hbef haft,
    extendsEmbedding_of_finAdd_left
      (extended_extendsEmbedding hs r hr_even hord hβα hint hbef haft)⟩

/-- Iterated form of Theorem 1: if `H □ C_s` admits an extensible `(t + 3)`-page matching book
embedding (`s ≥ 3`, `H` `t`-regular non-bipartite), then `H □ C_n` admits an extensible
`(t + 3)`-page matching book embedding for every `n ≥ s` of the same parity (`Even (n - s)`). -/
theorem extends_isExtensibleMBE_iter {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] {t s : ℕ} (hreg : H.IsRegularOfDegree t) (hnb : ¬ H.IsBipartite)
    (hs : 3 ≤ s) {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hext : IsExtensibleMBE H t s ω c) {n : ℕ} (hsn : s ≤ n) (heven : Even (n - s)) :
    ∃ (ω' : V × Fin n ≃ Fin (Fintype.card (V × Fin n)))
      (c' : (H □ cycleGraph n).EdgeLabeling (Fin (t + 3))),
      IsExtensibleMBE H t n ω' c' := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hsn
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨ω, c, hext⟩
  · obtain ⟨ω', c', hext', _⟩ :=
      theorem_1 hreg hnb hs hext hr_pos (by simpa using heven)
    exact ⟨ω', c', hext'⟩

/-- Any extensible `(t + 3)`-page matching book embedding of `H □ C_s` certifies
`mbt(H □ C_s) ≤ t + 3`. -/
theorem matchingBookThickness_le_of_isExtensibleMBE {V : Type*} [Fintype V] {H : SimpleGraph V}
    {t s : ℕ} {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hext : IsExtensibleMBE H t s ω c) :
    (H □ cycleGraph s).matchingBookThickness ≤ t + 3 :=
  matchingBookThickness_le_of_isMatchingBookEmbedding hext.isMatchingBookEmbedding

/-- Any `t`-regular non-bipartite graph `H` and `s ≥ 3` such that `H □ C_s` admits an extensible
`(t + 3)`-page matching book embedding yields `(H □ C_s).IsNearlyDispersable`. -/
theorem isNearlyDispersable_of_isExtensibleMBE {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] {t s : ℕ} [DecidableRel (H □ cycleGraph s).Adj]
    (hreg : H.IsRegularOfDegree t) (hnb : ¬ H.IsBipartite) (hs : 3 ≤ s)
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hext : IsExtensibleMBE H t s ω c) :
    (H □ cycleGraph s).IsNearlyDispersable := by
  have ⟨x₀⟩ := nonempty_of_not_isBipartite hnb
  have : Nonempty (V × Fin s) := ⟨(x₀, ⟨0, by omega⟩)⟩
  have hmax : (H □ cycleGraph s).maxDegree = t + 2 :=
    IsRegularOfDegree.maxDegree_eq (H □ cycleGraph s)
      (fun v ↦ cycleGraph_boxProd_degree_eq hreg hs v)
  have hnb_prod : ¬ (H □ cycleGraph s).IsBipartite :=
    @not_isBipartite_boxProd_left _ _ ⟨⟨0, by omega⟩⟩ H (cycleGraph s) hnb
  have hlb : (H □ cycleGraph s).maxDegree + 1 ≤ (H □ cycleGraph s).matchingBookThickness :=
    IsRegularOfDegree.maxDegree_add_one_le_matchingBookThickness
      (fun v ↦ cycleGraph_boxProd_degree_eq hreg hs v) hnb_prod
  have hub := matchingBookThickness_le_of_isExtensibleMBE hext
  rw [isNearlyDispersable_iff, hmax]
  omega

/-! ### Extensibility of Lemmas 1 and 2 and Figure 4 (`C_3 □ C_5`) -/

/-- The Lemma 1 matching book embedding of `C_3 □ C_3` is extensible (witnessed by every block,
in particular seed `j₀ = 1`). -/
theorem lemma1_isExtensibleMBE :
    IsExtensibleMBE (cycleGraph 3) 2 3 lemma1Order lemma1Coloring :=
  isExtensibleMBE_iff.mpr
    ⟨IsEnBlocLayout.of_lt (by decide) fun _ _ hv ↦ lemma1Order_lt_of_snd_lt hv,
      lemma1_isMatchingBookEmbedding,
      ⟨1, isExtensibleSeed_iff.mpr (lemma1Coloring_block_seed 1)⟩⟩

/-- The Lemma 2 matching book embedding of `C_5 □ C_5` is extensible (witnessed by blocks
`0, 1, 3, 4`, in particular seed `j₀ = 0`). -/
theorem lemma2_isExtensibleMBE :
    IsExtensibleMBE (cycleGraph 5) 2 5 lemma2Order lemma2Coloring :=
  isExtensibleMBE_iff.mpr
    ⟨IsEnBlocLayout.of_lt (by decide) fun _ _ hv ↦ lemma2Order_lt_of_snd_lt hv,
      lemma2_isMatchingBookEmbedding,
      ⟨0, isExtensibleSeed_iff.mpr (lemma2Coloring_block_seed 0 (by decide))⟩⟩

/-- Explicit `5`-page spine ordering of `C_3 □ C_5` obtained by extending `lemma1Order` at seed
`j₀ = 1` with `r = 2`, realizing `(1,2,3, 6,5,4, 7,8,9, 12,11,10, 13,14,15)` (Figure 4). -/
def figure4Order : Fin 3 × Fin 5 ≃ Fin (Fintype.card (Fin 3 × Fin 5)) :=
  extendedOrder 2 lemma1Order (fun _ _ hv ↦ lemma1Order_lt_of_snd_lt hv) 1

/-- Explicit `5`-page edge coloring of `C_3 □ C_5` obtained by extending `lemma1Coloring` at seed
`j₀ = 1` with `r = 2`, alternating bridges `β = 1` (Black) and `α = 4` (Purple) (Figure 4). -/
def figure4Coloring : (cycleGraph 3 □ cycleGraph 5).EdgeLabeling (Fin 5) :=
  extendedColoring (by decide : 3 ≤ 3) 2 lemma1Coloring 1 1 4

/-- **Figure 4 (`C3C5`)**: applying Theorem 1's replication construction to Lemma 1 at seed
`j₀ = 1` with `r = 2`, `β = 1` (Black), `α = 4` (Purple) produces a `5`-page extensible matching
book embedding `(figure4Order, figure4Coloring)` of `C_3 □ C_5` extending
`(lemma1Order, lemma1Coloring)`, placing the `15` vertices in the exact Figure 4 spine order
`(1,2,3, 6,5,4, 7,8,9, 12,11,10, 13,14,15)`, with monochromatic bridge matchings `0→1` (color `4`,
Purple), `1→2` (color `1`, Black), `2→3` (color `4`, Purple), and `3→4` (color `1`, Black), and
certifying that `C_3 □ C_5` is nearly dispersable. -/
theorem figure4_C3_boxProd_C5 :
    IsExtensibleMBE (cycleGraph 3) 2 5 figure4Order figure4Coloring ∧
    ExtendsEmbedding (cycleGraph 3) 2 3 2 lemma1Order lemma1Coloring
      figure4Order figure4Coloring ∧
    (∀ i : Fin 3, ∀ j : Fin 5,
      (figure4Order (i, j)).val =
        3 * j.val + if j = 1 ∨ j = 3 then 2 - i.val else i.val) ∧
    (∀ (i : Fin 3) (h : (cycleGraph 3 □ cycleGraph 5).Adj (i, 0) (i, 1)),
      figure4Coloring ⟨s((i, 0), (i, 1)), h⟩ = 4) ∧
    (∀ (i : Fin 3) (h : (cycleGraph 3 □ cycleGraph 5).Adj (i, 1) (i, 2)),
      figure4Coloring ⟨s((i, 1), (i, 2)), h⟩ = 1) ∧
    (∀ (i : Fin 3) (h : (cycleGraph 3 □ cycleGraph 5).Adj (i, 2) (i, 3)),
      figure4Coloring ⟨s((i, 2), (i, 3)), h⟩ = 4) ∧
    (∀ (i : Fin 3) (h : (cycleGraph 3 □ cycleGraph 5).Adj (i, 3) (i, 4)),
      figure4Coloring ⟨s((i, 3), (i, 4)), h⟩ = 1) ∧
    (cycleGraph 3 □ cycleGraph 5).IsNearlyDispersable := by
  have hlt : ∀ v₁ v₂ : Fin 3 × Fin 3, v₁.2 < v₂.2 → lemma1Order v₁ < lemma1Order v₂ :=
    fun _ _ hv ↦ lemma1Order_lt_of_snd_lt hv
  have hint : ∀ i₁ i₂ (h : (cycleGraph 3 □ cycleGraph 3).Adj (i₁, 1) (i₂, 1)),
      lemma1Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ 1 ∧
        lemma1Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ 4 :=
    lemma1Coloring_block1_avoids
  have hbef : ∀ i (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, 1 - 1) (i, 1)),
      lemma1Coloring ⟨s((i, 1 - 1), (i, 1)), h⟩ ≠ 1 := fun i h ↦ by
    change lemma1Coloring ⟨s((i, 0), (i, 1)), h⟩ ≠ 1
    rw [lemma1Coloring_before_block1_eq i h]
    decide
  have haft : ∀ i (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, 1) (i, 1 + 1)),
      lemma1Coloring ⟨s((i, 1), (i, 1 + 1)), h⟩ ≠ 4 := fun i h ↦ by
    change lemma1Coloring ⟨s((i, 1), (i, 2)), h⟩ ≠ 4
    rw [lemma1Coloring_after_block1_eq i h]
    decide
  have hext : IsExtensibleMBE (cycleGraph 3) 2 5 figure4Order figure4Coloring :=
    extended_isExtensibleMBE (by decide : 3 ≤ 3) 2 (by decide) ⟨1, rfl⟩ hlt
      lemma1_isMatchingBookEmbedding (j₀ := 1) (by decide : (1 : Fin 5) ≠ 4) hint hbef haft
  refine ⟨hext,
    extended_extendsEmbedding (by decide : 3 ≤ 3) 2 ⟨1, rfl⟩ hlt (j₀ := 1)
      (by decide : (1 : Fin 5) ≠ 4) hint hbef haft,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp [figure4Order]
    rw [extendedOrder_apply_val]
    fin_cases i <;> fin_cases j <;>
      simp [lemma1Order_apply_val, extendProjBlock_val, extendIsReversed_def, Fin.ext_iff]
  · intro i h
    have hp0 : extendProjBlock (r := 2) (1 : Fin 3) 0 = 0 := by ext; simp
    have h0' : (cycleGraph 3 □ cycleGraph 3).Adj (i, extendProjBlock (r := 2) (1 : Fin 3) 0)
        (i, extendProjBlock (r := 2) (1 : Fin 3) 0 + 1) :=
      boxProd_adj_right.mpr (cycleGraph_adj_add_one (by decide : 3 ≤ 3) _)
    change extendedColoring (by decide : 3 ≤ 3) 2 lemma1Coloring 1 1 4
      ⟨s((i, (0 : Fin 5)), (i, (0 : Fin 5) + 1)), h⟩ = 4
    rw [extendedColoring_oldBridge (by decide) 2 lemma1Coloring 1 1 4 i 0 (by decide) h h0']
    have h0'' : (cycleGraph 3 □ cycleGraph 3).Adj (i, 0) (i, 1) := by simpa [hp0] using h0'
    rw [edgeSet_mk_eq_of_eq (congrArg (i, ·) hp0)
      (congrArg (i, ·) (by rw [hp0]; decide)) (h₂ := h0'')]
    exact lemma1Coloring_before_block1_eq i h0''
  · intro i h
    change extendedColoring (by decide : 3 ≤ 3) 2 lemma1Coloring 1 1 4
      ⟨s((i, (1 : Fin 5)), (i, (1 : Fin 5) + 1)), h⟩ = 1
    rw [extendedColoring_newBridge (by decide) 2 lemma1Coloring 1 1 4 i 1 (by decide) h]
    decide
  · intro i h
    change extendedColoring (by decide : 3 ≤ 3) 2 lemma1Coloring 1 1 4
      ⟨s((i, (2 : Fin 5)), (i, (2 : Fin 5) + 1)), h⟩ = 4
    rw [extendedColoring_newBridge (by decide) 2 lemma1Coloring 1 1 4 i 2 (by decide) h]
    decide
  · intro i h
    have hp3 : extendProjBlock (r := 2) (1 : Fin 3) 3 = 1 := by ext; simp
    have h3' : (cycleGraph 3 □ cycleGraph 3).Adj (i, extendProjBlock (r := 2) (1 : Fin 3) 3)
        (i, extendProjBlock (r := 2) (1 : Fin 3) 3 + 1) :=
      boxProd_adj_right.mpr (cycleGraph_adj_add_one (by decide : 3 ≤ 3) _)
    change extendedColoring (by decide : 3 ≤ 3) 2 lemma1Coloring 1 1 4
      ⟨s((i, (3 : Fin 5)), (i, (3 : Fin 5) + 1)), h⟩ = 1
    rw [extendedColoring_oldBridge (by decide) 2 lemma1Coloring 1 1 4 i 3 (by decide) h h3']
    have h3'' : (cycleGraph 3 □ cycleGraph 3).Adj (i, 1) (i, 2) := by simpa [hp3] using h3'
    rw [edgeSet_mk_eq_of_eq (congrArg (i, ·) hp3)
      (congrArg (i, ·) (by rw [hp3]; decide)) (h₂ := h3'')]
    exact lemma1Coloring_after_block1_eq i h3''
  · refine isNearlyDispersable_of_isExtensibleMBE (fun _ ↦ cycleGraph_degree_three_le)
      (fun ⟨col⟩ ↦ ?_) (by decide : 3 ≤ 5) hext
    have h01 := col.valid (by decide : (cycleGraph 3).Adj 0 1)
    have h12 := col.valid (by decide : (cycleGraph 3).Adj 1 2)
    have h02 := col.valid (by decide : (cycleGraph 3).Adj 0 2)
    generalize col 0 = c0 at h01 h02
    generalize col 1 = c1 at h01 h12
    generalize col 2 = c2 at h12 h02
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

end Papers.arxiv_2108_11839
