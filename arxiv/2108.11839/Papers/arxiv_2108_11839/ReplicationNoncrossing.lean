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
public import Papers.arxiv_2108_11839.ExtensibleLayout
public import Papers.arxiv_2108_11839.ReplicationConstruction
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Noncrossing and Surjectivity Proofs for Seed Replication

This module proves that the replicated `(t + 3)`-page edge coloring `extendedColoring` along
`extendedOrder` is noncrossing and surjective, completing the matching-book-embedding verification
for Theorem 1 of Joslin–Kainen–Overbay (*On dispersability of some products of cycles*,
`arXiv:2108.11839`).

## Main declarations

- `Papers.arxiv_2108_11839.isNoncrossing_extendedColoring`: `extendedColoring` is a noncrossing
  edge coloring along `extendedOrder` whenever `r > 0` is even and `β ≠ α` are separated at `j₀`.
- `Papers.arxiv_2108_11839.extended_surjective`: `extendedColoring` uses all `t + 3` pages
  surjectively whenever `c` is surjective.

## Source correspondence

- `MJMS-mbt-prod-odd-cycles_final.tex` (Section 3, proof of
  Theorem 1, lines 208–211).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_11839

open SimpleGraph

/-! ### Cycle arithmetic and edge helpers -/

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    (a + 1).val = if a.val + 1 < n then a.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have := a.isLt; rw [show a.val + 1 = n by omega, Nat.mod_self]

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj a (a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [cycleGraph_adj]; exact Or.inr (by simp [add_sub_cancel_left])

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj (a - 1) a := by
  simpa [sub_add_cancel] using cycleGraph_adj_add_one hn (a - 1)

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ b = a + 1 ∨ b = a - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hmem : b ∈ (cycleGraph (m + 3)).neighborSet a ↔ b = a - 1 ∨ b = a + 1 := by
    rw [cycleGraph_neighborSet]; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact hmem.trans or_comm

private lemma edgeSet_mk_eq_of_eq {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} :
    (⟨s(u₁, v₁), h₁⟩ : G.edgeSet) = ⟨s(u₂, v₂), h₂⟩ := by
  subst hu hv; rfl

private lemma adj_of_edgeSet_eq {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {u v : V}
    (he : e.1 = s(u, v)) : G.Adj u v := by
  rw [← mem_edgeSet, ← he]; exact e.2

private lemma boxProd_cycle_edge_cases {V : Type*} {H : SimpleGraph V} {s r : ℕ}
    (hs : 3 ≤ s) [NeZero (s + r)] (j₀ : Fin s) (e : (H □ cycleGraph (s + r)).edgeSet) :
    (∃ x₁ x₂ k, H.Adj x₁ x₂ ∧ e.1 = s((x₁, k), (x₂, k))) ∨
    (∃ x a, j₀.val ≤ a.val ∧ a.val < j₀.val + r ∧ e.1 = s((x, a), (x, a + 1))) ∨
    (∃ x a, ¬ (j₀.val ≤ a.val ∧ a.val < j₀.val + r) ∧ e.1 = s((x, a), (x, a + 1))) := by
  obtain ⟨e_sym, he⟩ := e
  induction e_sym using Sym2.ind with | _ p q =>
  rcases p with ⟨x₁, k₁⟩
  rcases q with ⟨x₂, k₂⟩
  rw [mem_edgeSet, boxProd_adj] at he
  rcases he with ⟨hH, rfl⟩ | ⟨hk, rfl⟩
  · exact Or.inl ⟨x₁, x₂, k₁, hH, rfl⟩
  · rcases (cycleGraph_adj_iff_add_one (by omega) k₁ k₂).mp hk with rfl | rfl
    · by_cases hb : j₀.val ≤ k₁.val ∧ k₁.val < j₀.val + r
      · exact Or.inr (Or.inl ⟨x₁, k₁, hb.1, hb.2, rfl⟩)
      · exact Or.inr (Or.inr ⟨x₁, k₁, hb, rfl⟩)
    · have hsub : s((x₁, k₁), (x₁, k₁ - 1)) = s((x₁, k₁ - 1), (x₁, (k₁ - 1) + 1)) := by
        rw [sub_add_cancel]; exact Sym2.eq_swap
      by_cases hb : j₀.val ≤ (k₁ - 1).val ∧ (k₁ - 1).val < j₀.val + r
      · exact Or.inr (Or.inl ⟨x₁, k₁ - 1, hb.1, hb.2, hsub⟩)
      · exact Or.inr (Or.inr ⟨x₁, k₁ - 1, hb, hsub⟩)

/-! ### Chord-crossing pullback and block-separation lemmas -/

private lemma isChordCrossing_map_mono {U U' W α β : Type*} [LinearOrder α] [LinearOrder β]
    {p : U → α} {q : U' → β} {f : W → U} {g : W → U'} (hp : Function.Injective (p ∘ f))
    (hmono : ∀ a b, p (f a) < p (f b) → q (g a) < q (g b)) {u₁ u₂ v₁ v₂ : W}
    (h : IsChordCrossing p s(f u₁, f u₂) s(f v₁, f v₂)) :
    IsChordCrossing q s(g u₁, g u₂) s(g v₁, g v₂) := by
  have hle : ∀ a b, p (f a) ≤ p (f b) → q (g a) ≤ q (g b) := fun a b hab ↦
    (lt_or_eq_of_le hab).elim (fun hlt ↦ (hmono a b hlt).le)
      (fun heq ↦ le_of_eq (congrArg (q ∘ g) (hp heq)))
  rw [isChordCrossing_iff] at h ⊢
  rcases le_total (p (f u₁)) (p (f u₂)) with hu | hu <;>
    rcases le_total (p (f v₁)) (p (f v₂)) with hv | hv <;>
    simp only [chordLo_mk, chordHi_mk, min_eq_left, min_eq_right, max_eq_left, max_eq_right,
      hu, hv, hle _ _ hu, hle _ _ hv] at h ⊢
  all_goals rcases h with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  all_goals first
    | exact Or.inl ⟨hmono _ _ c1, hmono _ _ c2, hmono _ _ c3⟩
    | exact Or.inr ⟨hmono _ _ c1, hmono _ _ c2, hmono _ _ c3⟩

private lemma isChordCrossing_map_anti {U U' W α β : Type*} [LinearOrder α] [LinearOrder β]
    {p : U → α} {q : U' → β} {f : W → U} {g : W → U'} (hp : Function.Injective (p ∘ f))
    (hanti : ∀ a b, p (f a) < p (f b) → q (g b) < q (g a)) {u₁ u₂ v₁ v₂ : W}
    (h : IsChordCrossing p s(f u₁, f u₂) s(f v₁, f v₂)) :
    IsChordCrossing q s(g u₁, g u₂) s(g v₁, g v₂) := by
  have hle : ∀ a b, p (f a) ≤ p (f b) → q (g b) ≤ q (g a) := fun a b hab ↦
    (lt_or_eq_of_le hab).elim (fun hlt ↦ (hanti a b hlt).le)
      (fun heq ↦ le_of_eq (congrArg (q ∘ g) (hp heq).symm))
  rw [isChordCrossing_iff] at h ⊢
  rcases le_total (p (f u₁)) (p (f u₂)) with hu | hu <;>
    rcases le_total (p (f v₁)) (p (f v₂)) with hv | hv <;>
    simp only [chordLo_mk, chordHi_mk, min_eq_left, min_eq_right, max_eq_left, max_eq_right,
      hu, hv, hle _ _ hu, hle _ _ hv] at h ⊢
  all_goals rcases h with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  all_goals first
    | exact Or.inr ⟨hanti _ _ c3, hanti _ _ c2, hanti _ _ c1⟩
    | exact Or.inl ⟨hanti _ _ c3, hanti _ _ c2, hanti _ _ c1⟩

private lemma snd_mem_Icc_of_Ioo {V : Type*} [Fintype V] [Nonempty V] {s r : ℕ}
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂} {j₀ : Fin s}
    {p₁ q₁ z : V × Fin (s + r)} (hle : p₁.2 ≤ q₁.2)
    (hlo : chordLo (extendedOrder r ω₀ hord j₀) s(p₁, q₁) < extendedOrder r ω₀ hord j₀ z)
    (hhi : extendedOrder r ω₀ hord j₀ z < chordHi (extendedOrder r ω₀ hord j₀) s(p₁, q₁)) :
    p₁.2 ≤ z.2 ∧ z.2 ≤ q₁.2 := by
  have hmono : ∀ u v : V × Fin (s + r), u.2 < v.2 →
      extendedOrder r ω₀ hord j₀ u < extendedOrder r ω₀ hord j₀ v :=
    fun _ _ h ↦ extendedOrder_lt_of_snd_lt r ω₀ hord j₀ h
  simp only [chordLo_mk, chordHi_mk, min_lt_iff, lt_max_iff] at hlo hhi
  refine ⟨?_, ?_⟩
  · by_contra hlt; rw [not_le] at hlt
    rcases hlo with h | h
    · exact (hmono z p₁ hlt).not_gt h
    · exact (hmono z q₁ (lt_of_lt_of_le hlt hle)).not_gt h
  · by_contra hlt; rw [not_le] at hlt
    rcases hhi with h | h
    · exact (hmono p₁ z (lt_of_le_of_lt hle hlt)).not_gt h
    · exact (hmono q₁ z hlt).not_gt h

private lemma exists_mem_of_isChordCrossing_block {V : Type*} [Fintype V] [Nonempty V] {s r : ℕ}
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂} {j₀ : Fin s}
    {p₁ q₁ p₂ q₂ : V × Fin (s + r)} (hle : p₁.2 ≤ q₁.2)
    (h : IsChordCrossing (extendedOrder r ω₀ hord j₀) s(p₁, q₁) s(p₂, q₂)) :
    (p₁.2 ≤ p₂.2 ∧ p₂.2 ≤ q₁.2) ∨ (p₁.2 ≤ q₂.2 ∧ q₂.2 ≤ q₁.2) := by
  rw [isChordCrossing_iff] at h
  rcases h with ⟨h1, h2, _⟩ | ⟨_, h2, h3⟩
  · rcases le_total (extendedOrder r ω₀ hord j₀ p₂) (extendedOrder r ω₀ hord j₀ q₂) with
      hpq | hqp
    · have heq : chordLo (extendedOrder r ω₀ hord j₀) s(p₂, q₂) =
          extendedOrder r ω₀ hord j₀ p₂ := by simp [chordLo_mk, min_eq_left hpq]
      rw [heq] at h1 h2
      exact Or.inl (snd_mem_Icc_of_Ioo hle h1 h2)
    · have heq : chordLo (extendedOrder r ω₀ hord j₀) s(p₂, q₂) =
          extendedOrder r ω₀ hord j₀ q₂ := by simp [chordLo_mk, min_eq_right hqp]
      rw [heq] at h1 h2
      exact Or.inr (snd_mem_Icc_of_Ioo hle h1 h2)
  · rcases le_total (extendedOrder r ω₀ hord j₀ p₂) (extendedOrder r ω₀ hord j₀ q₂) with
      hpq | hqp
    · have heq : chordHi (extendedOrder r ω₀ hord j₀) s(p₂, q₂) =
          extendedOrder r ω₀ hord j₀ q₂ := by simp [chordHi_mk, max_eq_right hpq]
      rw [heq] at h2 h3
      exact Or.inr (snd_mem_Icc_of_Ioo hle h2 h3)
    · have heq : chordHi (extendedOrder r ω₀ hord j₀) s(p₂, q₂) =
          extendedOrder r ω₀ hord j₀ p₂ := by simp [chordHi_mk, max_eq_left hqp]
      rw [heq] at h2 h3
      exact Or.inl (snd_mem_Icc_of_Ioo hle h2 h3)

private lemma not_isChordCrossing_disjoint_block {V : Type*} [Fintype V] [Nonempty V] {s r : ℕ}
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂} {j₀ : Fin s}
    {p₁ q₁ p₂ q₂ : V × Fin (s + r)}
    (h₁ : p₁.2 < p₂.2) (h₂ : p₁.2 < q₂.2) (h₃ : q₁.2 < p₂.2) (h₄ : q₁.2 < q₂.2) :
    ¬ IsChordCrossing (extendedOrder r ω₀ hord j₀) s(p₁, q₁) s(p₂, q₂) := by
  have hmono : ∀ u v : V × Fin (s + r), u.2 < v.2 →
      extendedOrder r ω₀ hord j₀ u < extendedOrder r ω₀ hord j₀ v :=
    fun _ _ h ↦ extendedOrder_lt_of_snd_lt r ω₀ hord j₀ h
  have hhi_lo : chordHi (extendedOrder r ω₀ hord j₀) s(p₁, q₁) <
      chordLo (extendedOrder r ω₀ hord j₀) s(p₂, q₂) := by
    simp only [chordHi_mk, chordLo_mk, max_lt_iff, lt_min_iff]
    exact ⟨⟨hmono _ _ h₁, hmono _ _ h₃⟩, ⟨hmono _ _ h₂, hmono _ _ h₄⟩⟩
  intro hc
  rw [isChordCrossing_iff] at hc
  rcases hc with ⟨_, h2, _⟩ | ⟨h1, h2, h3⟩
  · exact hhi_lo.not_gt h2
  · exact hhi_lo.not_gt ((h1.trans h2).trans h3)

private lemma not_isChordCrossing_nested_block {V : Type*} [Fintype V] [Nonempty V] {s r : ℕ}
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂} {j₀ : Fin s}
    {p₁ q₁ p₂ q₂ : V × Fin (s + r)}
    (h₁ : p₁.2 < p₂.2) (h₂ : p₁.2 < q₂.2) (h₃ : p₂.2 < q₁.2) (h₄ : q₂.2 < q₁.2) :
    ¬ IsChordCrossing (extendedOrder r ω₀ hord j₀) s(p₁, q₁) s(p₂, q₂) := by
  have hmono : ∀ u v : V × Fin (s + r), u.2 < v.2 →
      extendedOrder r ω₀ hord j₀ u < extendedOrder r ω₀ hord j₀ v :=
    fun _ _ h ↦ extendedOrder_lt_of_snd_lt r ω₀ hord j₀ h
  have hpq : extendedOrder r ω₀ hord j₀ p₁ < extendedOrder r ω₀ hord j₀ q₁ :=
    (hmono _ _ h₁).trans (hmono _ _ h₃)
  have hlo : chordLo (extendedOrder r ω₀ hord j₀) s(p₁, q₁) <
      chordLo (extendedOrder r ω₀ hord j₀) s(p₂, q₂) := by
    simp only [chordLo_mk, min_eq_left hpq.le, lt_min_iff]
    exact ⟨hmono _ _ h₁, hmono _ _ h₂⟩
  have hhi : chordHi (extendedOrder r ω₀ hord j₀) s(p₂, q₂) <
      chordHi (extendedOrder r ω₀ hord j₀) s(p₁, q₁) := by
    simp only [chordHi_mk, max_eq_right hpq.le, max_lt_iff]
    exact ⟨hmono _ _ h₃, hmono _ _ h₄⟩
  intro hc
  rw [isChordCrossing_iff] at hc
  rcases hc with ⟨_, _, h3⟩ | ⟨h1, _, _⟩
  · exact hhi.not_gt h3
  · exact hlo.not_gt h1

private lemma isNoncrossing_newBridge {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
    {t s : ℕ} (hs : 3 ≤ s) (r : ℕ) [NeZero (s + r)] [NeZero s] (hr_pos : 0 < r) (hr_even : Even r)
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))} {j₀ : Fin s} {β α : Fin (t + 3)}
    (hβα : β ≠ α)
    (hint : ∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
      c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α)
    (hbef : ∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
      c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β)
    (haft : ∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
      c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α)
    (x : V) (a : Fin (s + r)) (ha : j₀.val ≤ a.val ∧ a.val < j₀.val + r)
    (hae : (H □ cycleGraph (s + r)).Adj (x, a) (x, a + 1))
    (e : (H □ cycleGraph (s + r)).edgeSet)
    (hcr : IsChordCrossing (extendedOrder r ω₀ hord j₀) s((x, a), (x, a + 1)) e.1)
    (hce : extendedColoring hs r c j₀ β α ⟨s((x, a), (x, a + 1)), hae⟩ =
      extendedColoring hs r c j₀ β α e) :
    False := by
  have hj := j₀.isLt
  have ha1_val : (a + 1).val = a.val + 1 := by
    rw [fin_add_one_val (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  have hlt_a : extendedOrder r ω₀ hord j₀ (x, a) < extendedOrder r ω₀ hord j₀ (x, a + 1) :=
    extendedOrder_lt_of_snd_lt r ω₀ hord j₀ (show a < a + 1 from Fin.lt_def.mpr (by omega))
  have htouch : ∀ p q : V × Fin (s + r),
      IsChordCrossing (extendedOrder r ω₀ hord j₀) s((x, a), (x, a + 1)) s(p, q) →
      p.2 = a ∨ p.2 = a + 1 ∨ q.2 = a ∨ q.2 = a + 1 := by
    intro p q hpq
    rcases exists_mem_of_isChordCrossing_block (by change a.val ≤ (a + 1).val; omega) hpq with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : a.val ≤ p.2.val ∧ p.2.val ≤ (a + 1).val := ⟨h1, h2⟩
      rcases (show p.2.val = a.val ∨ p.2.val = a.val + 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext (h.trans ha1_val.symm)))
    · have : a.val ≤ q.2.val ∧ q.2.val ≤ (a + 1).val := ⟨h1, h2⟩
      rcases (show q.2.val = a.val ∨ q.2.val = a.val + 1 by omega) with h | h
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext (h.trans ha1_val.symm))))
  rw [extendedColoring_newBridge hs r c j₀ β α x a ha hae] at hce
  rcases boxProd_cycle_edge_cases hs j₀ e with
    ⟨y₁, y₂, k, hH, he_eq⟩ | ⟨y, b, hb₁, hb₂, he_eq⟩ | ⟨y, b, hnot, he_eq⟩
  · have hcr' : IsChordCrossing (extendedOrder r ω₀ hord j₀)
        s((x, a), (x, a + 1)) s((y₁, k), (y₂, k)) := he_eq ▸ hcr
    have hk_eq : k = a ∨ k = a + 1 := by
      rcases htouch (y₁, k) (y₂, k) hcr' with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inr h
    have hproj : extendProjBlock j₀ k = j₀ := by
      have hk_val : k.val = a.val ∨ k.val = a.val + 1 :=
        hk_eq.elim (fun h ↦ Or.inl (congrArg Fin.val h))
          (fun h ↦ Or.inr ((congrArg Fin.val h).trans ha1_val))
      ext; simp only [extendProjBlock_val]; split_ifs <;> omega
    have he_sub : e = ⟨s((y₁, k), (y₂, k)), adj_of_edgeSet_eq he_eq⟩ := Subtype.ext he_eq
    rw [he_sub, extendedColoring_internal hs r c j₀ β α k (adj_of_edgeSet_eq he_eq)] at hce
    have hJ : (H □ cycleGraph s).Adj (y₁, j₀) (y₂, j₀) := boxProd_adj_left.mpr hH
    rw [edgeSet_mk_eq_of_eq (congrArg (y₁, ·) hproj) (congrArg (y₂, ·) hproj) (h₂ := hJ)] at hce
    have hint' := hint y₁ y₂ hJ
    split_ifs at hce <;> [exact hint'.1 hce.symm; exact hint'.2 hce.symm]
  · have hcr' : IsChordCrossing (extendedOrder r ω₀ hord j₀)
        s((x, a), (x, a + 1)) s((y, b), (y, b + 1)) := he_eq ▸ hcr
    have hb1_val : (b + 1).val = b.val + 1 := by
      rw [fin_add_one_val (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    rcases eq_or_ne a b with rfl | hab
    · have hlt_b : extendedOrder r ω₀ hord j₀ (y, a) <
          extendedOrder r ω₀ hord j₀ (y, a + 1) :=
        extendedOrder_lt_of_snd_lt r ω₀ hord j₀ (show a < a + 1 from Fin.lt_def.mpr (by omega))
      have hproj_a : extendProjBlock j₀ a = j₀ := by
        ext; simp only [extendProjBlock_val]; split_ifs <;> omega
      have hproj_a1 : extendProjBlock j₀ (a + 1) = j₀ := by
        ext; simp only [extendProjBlock_val, ha1_val]; split_ifs <;> omega
      have hflip : ∀ u v : V, extendedOrder r ω₀ hord j₀ (u, a) <
            extendedOrder r ω₀ hord j₀ (v, a) ↔
          extendedOrder r ω₀ hord j₀ (v, a + 1) <
            extendedOrder r ω₀ hord j₀ (u, a + 1) := fun u v ↦ by
        rw [extendedOrder_lt_iff_of_snd_eq r ω₀ hord j₀ u v a,
          extendedOrder_lt_iff_of_snd_eq r ω₀ hord j₀ v u (a + 1),
          extendIsReversed_succ ha.1 ha.2, hproj_a, hproj_a1]
        cases extendIsReversed (r := r) j₀ a <;> simp
      rw [isChordCrossing_iff, chordLo_mk, chordHi_mk, chordLo_mk, chordHi_mk,
        min_eq_left hlt_a.le, max_eq_right hlt_a.le,
        min_eq_left hlt_b.le, max_eq_right hlt_b.le] at hcr'
      rcases hcr' with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact lt_asymm h3 ((hflip x y).mp h1)
      · exact lt_asymm h3 ((hflip y x).mp h1)
    · have ht := htouch (y, b) (y, b + 1) hcr'
      dsimp at ht
      have hadj_b := adj_of_edgeSet_eq he_eq
      have he_sub : e = ⟨s((y, b), (y, b + 1)), hadj_b⟩ := Subtype.ext he_eq
      rw [he_sub, extendedColoring_newBridge hs r c j₀ β α y b ⟨hb₁, hb₂⟩ hadj_b] at hce
      have hpar : (a.val - j₀.val) % 2 = (b.val - j₀.val) % 2 := by
        split_ifs at hce with h1 h2
        · omega
        · exact absurd hce hβα
        · exact absurd hce.symm hβα
        · omega
      rcases ht with h | h | h | h
      · exact hab h.symm
      · have : b.val = a.val + 1 := (congrArg Fin.val h).trans ha1_val
        omega
      · have : b.val + 1 = a.val := hb1_val.symm.trans (congrArg Fin.val h)
        omega
      · have : b.val + 1 = a.val + 1 := hb1_val.symm.trans ((congrArg Fin.val h).trans ha1_val)
        omega
  · have hcr' : IsChordCrossing (extendedOrder r ω₀ hord j₀)
        s((x, a), (x, a + 1)) s((y, b), (y, b + 1)) := he_eq ▸ hcr
    have ht := htouch (y, b) (y, b + 1) hcr'
    dsimp at ht
    have hS : (H □ cycleGraph s).Adj (y, extendProjBlock j₀ b) (y, extendProjBlock j₀ b + 1) :=
      boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
    have hadj_b := adj_of_edgeSet_eq he_eq
    have he_sub : e = ⟨s((y, b), (y, b + 1)), hadj_b⟩ := Subtype.ext he_eq
    rw [he_sub, extendedColoring_oldBridge hs r c j₀ β α y b hnot hadj_b hS] at hce
    have hcases : ((b + 1).val = j₀.val ∧ a.val = j₀.val) ∨
        (b.val = j₀.val + r ∧ a.val + 1 = j₀.val + r) := by
      rcases ht with h | h | h | h
      · exfalso; have : b.val = a.val := congrArg Fin.val h; omega
      · have : b.val = a.val + 1 := (congrArg Fin.val h).trans ha1_val
        exact Or.inr ⟨by omega, by omega⟩
      · have hbv1 : (b + 1).val = a.val := congrArg Fin.val h
        rw [fin_add_one_val (by omega)] at hbv1
        split_ifs at hbv1 <;> exact Or.inl ⟨by rw [fin_add_one_val (by omega)]; split_ifs; omega,
          by omega⟩
      · exfalso; have : b.val = a.val := congrArg Fin.val (add_right_cancel h); omega
    rcases hcases with ⟨hbj, haj⟩ | ⟨hbr, har⟩
    · have hpb1 : extendProjBlock j₀ (b + 1) = j₀ := by
        ext; rw [extendProjBlock_val, hbj]; split_ifs <;> omega
      have hsucc := extendProjBlock_succ_of_not_bridge hs hnot
      rw [hpb1] at hsucc
      have hpb : extendProjBlock j₀ b = j₀ - 1 := eq_sub_of_add_eq hsucc.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [haj]) h)] at hce
      have hJ : (H □ cycleGraph s).Adj (y, j₀ - 1) (y, j₀) :=
        boxProd_adj_right.mpr (cycleGraph_adj_sub_one hs j₀)
      rw [edgeSet_mk_eq_of_eq (congrArg (y, ·) hpb)
        (congrArg (y, ·) (by rw [hpb, sub_add_cancel])) (h₂ := hJ)] at hce
      exact hbef y hJ hce.symm
    · obtain ⟨m, rfl⟩ := hr_even
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hce
      have hpb : extendProjBlock j₀ b = j₀ := by
        ext; simp only [extendProjBlock_val]; split_ifs <;> omega
      have hJ : (H □ cycleGraph s).Adj (y, j₀) (y, j₀ + 1) :=
        boxProd_adj_right.mpr (cycleGraph_adj_add_one hs j₀)
      rw [edgeSet_mk_eq_of_eq (congrArg (y, ·) hpb)
        (congrArg (y, ·) (congrArg (· + 1) hpb)) (h₂ := hJ)] at hce
      exact haft y hJ hce.symm

private lemma isNoncrossing_midInt {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V}
    {t s : ℕ} (hs : 3 ≤ s) (r : ℕ) [NeZero (s + r)] [NeZero s] (hr_pos : 0 < r) (hr_even : Even r)
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hmbe : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω₀ c)
    {j₀ : Fin s} {β α : Fin (t + 3)} (hβα : β ≠ α)
    (hint : ∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
      c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α)
    (hbef : ∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
      c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β)
    (haft : ∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
      c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α)
    (x₁ x₂ : V) (k : Fin (s + r)) (hH : H.Adj x₁ x₂) (hk : j₀.val < k.val ∧ k.val < j₀.val + r)
    (e : (H □ cycleGraph (s + r)).edgeSet)
    (hcr : IsChordCrossing (extendedOrder r ω₀ hord j₀) s((x₁, k), (x₂, k)) e.1)
    (hce : extendedColoring hs r c j₀ β α ⟨s((x₁, k), (x₂, k)), boxProd_adj_left.mpr hH⟩ =
      extendedColoring hs r c j₀ β α e) :
    False := by
  have hblk : ∀ p q : V × Fin (s + r),
      IsChordCrossing (extendedOrder r ω₀ hord j₀) s((x₁, k), (x₂, k)) s(p, q) →
      p.2 = k ∨ q.2 = k := by
    intro p q hpq
    rcases exists_mem_of_isChordCrossing_block (le_refl k) hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (le_antisymm h2 h1)
    · exact Or.inr (le_antisymm h2 h1)
  rcases boxProd_cycle_edge_cases hs j₀ e with
    ⟨y₁, y₂, k', hH', he_eq⟩ | ⟨y, b, hb₁, hb₂, he_eq⟩ | ⟨y, b, _, he_eq⟩
  · have hcr' : IsChordCrossing (extendedOrder r ω₀ hord j₀)
        s((x₁, k), (x₂, k)) s((y₁, k'), (y₂, k')) := he_eq ▸ hcr
    have hk_eq : k = k' := ((hblk (y₁, k') (y₂, k') hcr').elim id id).symm
    subst k'
    have he_sub : e = ⟨s((y₁, k), (y₂, k)), adj_of_edgeSet_eq he_eq⟩ := Subtype.ext he_eq
    rw [extendedColoring_internal hs r c j₀ β α k (boxProd_adj_left.mpr hH), he_sub,
      extendedColoring_internal hs r c j₀ β α k (adj_of_edgeSet_eq he_eq)] at hce
    have hinj : Function.Injective (fun u : V ↦ extendedOrder r ω₀ hord j₀ (u, k)) :=
      fun u₁ u₂ hu ↦ (Prod.ext_iff.mp ((extendedOrder r ω₀ hord j₀).injective hu)).1
    have hcr₀ : IsChordCrossing ω₀ s((x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k))
        s((y₁, extendProjBlock j₀ k), (y₂, extendProjBlock j₀ k)) := by
      cases hrev : extendIsReversed (r := r) j₀ k
      · refine isChordCrossing_map_mono (f := fun u : V ↦ (u, k))
          (g := fun u : V ↦ (u, extendProjBlock j₀ k)) hinj (fun a b hab ↦ ?_) hcr'
        rw [extendedOrder_lt_iff_of_snd_eq r ω₀ hord j₀ a b k, hrev] at hab
        simpa using hab
      · refine isChordCrossing_map_anti (f := fun u : V ↦ (u, k))
          (g := fun u : V ↦ (u, extendProjBlock j₀ k)) hinj (fun a b hab ↦ ?_) hcr'
        rw [extendedOrder_lt_iff_of_snd_eq r ω₀ hord j₀ a b k, hrev] at hab
        simpa using hab
    exact hmbe.isNoncrossing.ne_of_isChordCrossing
      (e₁ := ⟨s((x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k)), boxProd_adj_left.mpr hH⟩)
      (e₂ := ⟨s((y₁, extendProjBlock j₀ k), (y₂, extendProjBlock j₀ k)), boxProd_adj_left.mpr hH'⟩)
      hcr₀ hce
  · have hadj_b := adj_of_edgeSet_eq he_eq
    have he_sub : e = ⟨s((y, b), (y, b + 1)), hadj_b⟩ := Subtype.ext he_eq
    rw [he_sub] at hce
    exact isNoncrossing_newBridge hs r hr_pos hr_even hord hβα hint hbef haft y b ⟨hb₁, hb₂⟩
      hadj_b ⟨s((x₁, k), (x₂, k)), boxProd_adj_left.mpr hH⟩
      (isChordCrossing_symm (he_eq ▸ hcr)) hce.symm
  · rcases hblk (y, b) (y, b + 1) (he_eq ▸ hcr) with hb_eq | hb1_eq
    · have : b.val = k.val := congrArg Fin.val hb_eq; omega
    · have hbv : (b + 1).val = k.val := congrArg Fin.val hb1_eq
      rw [fin_add_one_val (by omega)] at hbv; split_ifs at hbv <;> omega

private lemma not_isChordCrossing_before_after {V : Type*} [Fintype V] [Nonempty V] {s r : ℕ}
    (hs : 3 ≤ s) (hr_pos : 0 < r) [NeZero (s + r)]
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂) (j₀ : Fin s)
    {p₁ q₁ p₂ q₂ : V × Fin (s + r)}
    (hp₁ : p₁.2.val = j₀.val ∨ (p₁.2 + 1).val = j₀.val)
    (hq₁ : q₁.2.val = j₀.val ∨ (q₁.2 + 1).val = j₀.val)
    (hp₂ : p₂.2.val = j₀.val + r ∨ p₂.2.val = (⟨j₀.val + r, by omega⟩ + 1 : Fin (s + r)).val)
    (hq₂ : q₂.2.val = j₀.val + r ∨ q₂.2.val = (⟨j₀.val + r, by omega⟩ + 1 : Fin (s + r)).val) :
    ¬ IsChordCrossing (extendedOrder r ω₀ hord j₀) s(p₁, q₁) s(p₂, q₂) := by
  have hsucc : ∀ z : Fin (s + r), (z + 1).val = j₀.val →
      (j₀.val = 0 ∧ z.val = s + r - 1) ∨ (0 < j₀.val ∧ z.val = j₀.val - 1) := fun z hz ↦ by
    rw [fin_add_one_val (by omega)] at hz; split_ifs at hz <;> [exact Or.inr ⟨by omega, by omega⟩;
      exact Or.inl ⟨hz.symm, by omega⟩]
  have hwrap : ∀ {u₁ u₂ v₁ v₂ : V × Fin (s + r)},
      (u₁.2.val = 0 ∨ u₁.2.val = s + r - 1) → (u₂.2.val = 0 ∨ u₂.2.val = s + r - 1) →
      (0 < v₁.2.val ∧ v₁.2.val < s + r - 1) → (0 < v₂.2.val ∧ v₂.2.val < s + r - 1) →
      ¬ IsChordCrossing (extendedOrder r ω₀ hord j₀) s(u₁, u₂) s(v₁, v₂) := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hc
    rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
    · exact not_isChordCrossing_disjoint_block (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) hc
    · exact not_isChordCrossing_nested_block (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) hc
    · rw [Sym2.eq_swap] at hc
      exact not_isChordCrossing_nested_block (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) hc
    · exact not_isChordCrossing_disjoint_block (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
        (isChordCrossing_symm hc)
  have hjlt := j₀.isLt
  have hnext : (⟨j₀.val + r, by omega⟩ + 1 : Fin (s + r)).val =
      if j₀.val + r + 1 < s + r then j₀.val + r + 1 else 0 :=
    fin_add_one_val (by omega) ⟨j₀.val + r, by omega⟩
  rw [hnext] at hp₂ hq₂
  by_cases hj0 : j₀.val = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)] at hp₂ hq₂
    refine hwrap
      (hp₁.elim (fun h ↦ Or.inl (by omega))
        (fun h ↦ (hsucc p₁.2 h).elim (fun ⟨_, hz⟩ ↦ Or.inr hz) (fun ⟨hp, _⟩ ↦ by omega)))
      (hq₁.elim (fun h ↦ Or.inl (by omega))
        (fun h ↦ (hsucc q₁.2 h).elim (fun ⟨_, hz⟩ ↦ Or.inr hz) (fun ⟨hp, _⟩ ↦ by omega)))
      (hp₂.elim (fun h ↦ by omega) (fun h ↦ by omega))
      (hq₂.elim (fun h ↦ by omega) (fun h ↦ by omega))
  · have hp1v : p₁.2.val = j₀.val ∨ p₁.2.val = j₀.val - 1 := hp₁.elim Or.inl
      (fun h ↦ (hsucc p₁.2 h).elim (fun ⟨hz, _⟩ ↦ absurd hz hj0) (fun ⟨_, hz⟩ ↦ Or.inr hz))
    have hq1v : q₁.2.val = j₀.val ∨ q₁.2.val = j₀.val - 1 := hq₁.elim Or.inl
      (fun h ↦ (hsucc q₁.2 h).elim (fun ⟨hz, _⟩ ↦ absurd hz hj0) (fun ⟨_, hz⟩ ↦ Or.inr hz))
    by_cases hjlast : j₀.val + 1 = s
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hp₂ hq₂
      intro hc
      exact hwrap
        (hp₂.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl h))
        (hq₂.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl h))
        (hp1v.elim (fun h ↦ by omega) (fun h ↦ by omega))
        (hq1v.elim (fun h ↦ by omega) (fun h ↦ by omega))
        (isChordCrossing_symm hc)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)] at hp₂ hq₂
      refine not_isChordCrossing_disjoint_block ?_ ?_ ?_ ?_
      all_goals (rcases hp1v with h1 | h1 <;> rcases hq1v with h2 | h2 <;>
        rcases hp₂ with hp | hp <;> rcases hq₂ with hq | hq <;> exact Fin.lt_def.mpr (by omega))

/-! ### Noncrossing and surjectivity theorems for `extendedColoring` -/

/-- Under separated unused colors `β ≠ α` at seed `j₀` and even `r > 0`, `extendedColoring` is
a noncrossing `(t + 3)`-edge coloring of `H □ cycleGraph (s + r)` along `extendedOrder`. -/
theorem isNoncrossing_extendedColoring {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ) (hr_pos : 0 < r) (hr_even : Even r)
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
    (H □ cycleGraph (s + r)).IsNoncrossingEdgeColoring
      (extendedOrder r ω₀ hord j₀) (extendedColoring hs r c j₀ β α) := by
  let _ : NeZero (s + r) := ⟨by omega⟩
  let _ : NeZero s := ⟨by omega⟩
  rw [isNoncrossingEdgeColoring_iff]
  refine ⟨isProperEdgeColoring_extendedColoring hs r hr_pos hr_even hmbe hβα hint hbef haft,
    fun e₁ e₂ hcross hcol ↦ ?_⟩
  let InBefore (e : (H □ cycleGraph (s + r)).edgeSet) : Prop :=
    ∃ u₁ u₂ : V × Fin s,
      e.1 = s((u₁.1, extendBeforeIdx s r j₀ u₁.2), (u₂.1, extendBeforeIdx s r j₀ u₂.2)) ∧
      ∃ hu : (H □ cycleGraph s).Adj u₁ u₂,
        extendedColoring hs r c j₀ β α e = c ⟨s(u₁, u₂), hu⟩
  let InAfter (e : (H □ cycleGraph (s + r)).edgeSet) : Prop :=
    ∃ u₁ u₂ : V × Fin s,
      e.1 = s((u₁.1, extendAfterIdx s r j₀ u₁.2), (u₂.1, extendAfterIdx s r j₀ u₂.2)) ∧
      ∃ hu : (H □ cycleGraph s).Adj u₁ u₂,
        extendedColoring hs r c j₀ β α e = c ⟨s(u₁, u₂), hu⟩
  let BefEnd (e : (H □ cycleGraph (s + r)).edgeSet) : Prop :=
    ∃ p₁ q₁ : V × Fin (s + r), e.1 = s(p₁, q₁) ∧
      (p₁.2.val = j₀.val ∨ (p₁.2 + 1).val = j₀.val) ∧
      (q₁.2.val = j₀.val ∨ (q₁.2 + 1).val = j₀.val)
  let AftEnd (e : (H □ cycleGraph (s + r)).edgeSet) : Prop :=
    ∃ p₂ q₂ : V × Fin (s + r), e.1 = s(p₂, q₂) ∧
      (p₂.2.val = j₀.val + r ∨ p₂.2.val = (⟨j₀.val + r, by omega⟩ + 1 : Fin (s + r)).val) ∧
      (q₂.2.val = j₀.val + r ∨ q₂.2.val = (⟨j₀.val + r, by omega⟩ + 1 : Fin (s + r)).val)
  have hpull_before : ∀ e₁ e₂, InBefore e₁ → InBefore e₂ →
      IsChordCrossing (extendedOrder r ω₀ hord j₀) e₁.1 e₂.1 →
      extendedColoring hs r c j₀ β α e₁ = extendedColoring hs r c j₀ β α e₂ → False := by
    rintro e₁ e₂ ⟨u₁, u₂, he₁, hu, hc₁⟩ ⟨v₁, v₂, he₂, hv, hc₂⟩ hcr hce
    rw [he₁, he₂] at hcr
    have hcr₀ : IsChordCrossing ω₀ s(u₁, u₂) s(v₁, v₂) :=
      isChordCrossing_map_mono (f := fun v : V × Fin s ↦ (v.1, extendBeforeIdx s r j₀ v.2))
        (g := id) (fun a b hab ↦ by
          have := Prod.ext_iff.mp ((extendedOrder r ω₀ hord j₀).injective hab)
          exact Prod.ext this.1 ((extendBeforeIdx_strictMono j₀).injective this.2))
        (fun a b hab ↦ (extendedOrder_beforeIdx_lt_iff r ω₀ hord j₀ a b).mp hab) hcr
    exact hmbe.isNoncrossing.ne_of_isChordCrossing (e₁ := ⟨s(u₁, u₂), hu⟩)
      (e₂ := ⟨s(v₁, v₂), hv⟩) hcr₀ (hc₁.symm.trans (hce.trans hc₂))
  have hpull_after : ∀ e₁ e₂, InAfter e₁ → InAfter e₂ →
      IsChordCrossing (extendedOrder r ω₀ hord j₀) e₁.1 e₂.1 →
      extendedColoring hs r c j₀ β α e₁ = extendedColoring hs r c j₀ β α e₂ → False := by
    rintro e₁ e₂ ⟨u₁, u₂, he₁, hu, hc₁⟩ ⟨v₁, v₂, he₂, hv, hc₂⟩ hcr hce
    rw [he₁, he₂] at hcr
    have hcr₀ : IsChordCrossing ω₀ s(u₁, u₂) s(v₁, v₂) :=
      isChordCrossing_map_mono (f := fun v : V × Fin s ↦ (v.1, extendAfterIdx s r j₀ v.2))
        (g := id) (fun a b hab ↦ by
          have := Prod.ext_iff.mp ((extendedOrder r ω₀ hord j₀).injective hab)
          exact Prod.ext this.1 ((extendAfterIdx_strictMono j₀).injective this.2))
        (fun a b hab ↦ (extendedOrder_afterIdx_lt_iff r hr_even ω₀ hord j₀ a b).mp hab) hcr
    exact hmbe.isNoncrossing.ne_of_isChordCrossing (e₁ := ⟨s(u₁, u₂), hu⟩)
      (e₂ := ⟨s(v₁, v₂), hv⟩) hcr₀ (hc₁.symm.trans (hce.trans hc₂))
  have hclassify : ∀ e : (H □ cycleGraph (s + r)).edgeSet,
      (∃ x₁ x₂ k, H.Adj x₁ x₂ ∧ j₀.val < k.val ∧ k.val < j₀.val + r ∧
        e.1 = s((x₁, k), (x₂, k))) ∨
      (∃ x a, j₀.val ≤ a.val ∧ a.val < j₀.val + r ∧ e.1 = s((x, a), (x, a + 1))) ∨
      ((BefEnd e ∧ InBefore e) ∨ (AftEnd e ∧ InAfter e) ∨ (InBefore e ∧ InAfter e)) := by
    intro e
    have hfix : ∀ z : Fin (s + r), z.val < j₀.val ∨ j₀.val + r < z.val →
        extendBeforeIdx s r j₀ (extendProjBlock j₀ z) = z ∧
        extendAfterIdx s r j₀ (extendProjBlock j₀ z) = z := fun z hz ↦ by
      constructor <;> (ext; simp only [extendBeforeIdx_val, extendAfterIdx_val,
        extendProjBlock_val]; split_ifs <;> omega)
    rcases boxProd_cycle_edge_cases hs j₀ e with
      ⟨x₁, x₂, k, hH, he_eq⟩ | ⟨x, a, ha₁, ha₂, he_eq⟩ | ⟨x, a, hnot, he_eq⟩
    · by_cases hk : j₀.val < k.val ∧ k.val < j₀.val + r
      · exact Or.inl ⟨x₁, x₂, k, hH, hk.1, hk.2, he_eq⟩
      · right; right
        have he_sub : e = ⟨s((x₁, k), (x₂, k)), adj_of_edgeSet_eq he_eq⟩ := Subtype.ext he_eq
        have hcol_e : extendedColoring hs r c j₀ β α e =
            c ⟨s((x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k)),
              boxProd_adj_left.mpr hH⟩ := by
          rw [he_sub, extendedColoring_internal hs r c j₀ β α k (adj_of_edgeSet_eq he_eq)]
        rcases (show k.val = j₀.val ∨ k.val = j₀.val + r ∨
            (k.val < j₀.val ∨ j₀.val + r < k.val) by omega) with hkj | hkr | hk_out
        · have hbef_k : extendBeforeIdx s r j₀ j₀ = k := by
            ext; simp only [extendBeforeIdx_val]; split_ifs <;> omega
          have hproj_k : extendProjBlock j₀ k = j₀ := by
            ext; simp only [extendProjBlock_val]; split_ifs <;> omega
          have hcol_e' : extendedColoring hs r c j₀ β α e =
              c ⟨s((x₁, j₀), (x₂, j₀)), boxProd_adj_left.mpr hH⟩ := by
            rw [hcol_e, edgeSet_mk_eq_of_eq (congrArg (x₁, ·) hproj_k) (congrArg (x₂, ·) hproj_k)]
          exact Or.inl ⟨⟨(x₁, k), (x₂, k), he_eq, Or.inl hkj, Or.inl hkj⟩,
            (x₁, j₀), (x₂, j₀), by rw [hbef_k]; exact he_eq, boxProd_adj_left.mpr hH, hcol_e'⟩
        · have haft_k : extendAfterIdx s r j₀ j₀ = k := by
            ext; simp only [extendAfterIdx_val]; split_ifs <;> omega
          have hproj_k : extendProjBlock j₀ k = j₀ := by
            ext; simp only [extendProjBlock_val]; split_ifs <;> omega
          have hcol_e' : extendedColoring hs r c j₀ β α e =
              c ⟨s((x₁, j₀), (x₂, j₀)), boxProd_adj_left.mpr hH⟩ := by
            rw [hcol_e, edgeSet_mk_eq_of_eq (congrArg (x₁, ·) hproj_k) (congrArg (x₂, ·) hproj_k)]
          exact Or.inr (Or.inl ⟨⟨(x₁, k), (x₂, k), he_eq, Or.inl hkr, Or.inl hkr⟩,
            (x₁, j₀), (x₂, j₀), by rw [haft_k]; exact he_eq, boxProd_adj_left.mpr hH, hcol_e'⟩)
        · obtain ⟨hbef_k, haft_k⟩ := hfix k hk_out
          exact Or.inr (Or.inr
            ⟨⟨(x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k),
                by rw [hbef_k]; exact he_eq, boxProd_adj_left.mpr hH, hcol_e⟩,
             ⟨(x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k),
                by rw [haft_k]; exact he_eq, boxProd_adj_left.mpr hH, hcol_e⟩⟩)
    · exact Or.inr (Or.inl ⟨x, a, ha₁, ha₂, he_eq⟩)
    · right; right
      have hadj_a := adj_of_edgeSet_eq he_eq
      have he_sub : e = ⟨s((x, a), (x, a + 1)), hadj_a⟩ := Subtype.ext he_eq
      have hsucc := extendProjBlock_succ_of_not_bridge hs hnot
      have hS : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ a) (x, extendProjBlock j₀ a + 1) :=
        boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
      have hcol_e : extendedColoring hs r c j₀ β α e =
          c ⟨s((x, extendProjBlock j₀ a), (x, extendProjBlock j₀ a + 1)), hS⟩ := by
        rw [he_sub, extendedColoring_oldBridge hs r c j₀ β α x a hnot hadj_a hS]
      by_cases ha_bef : (a + 1).val = j₀.val
      · have hbef_a : extendBeforeIdx s r j₀ (extendProjBlock j₀ a) = a := by
          rw [fin_add_one_val (by omega)] at ha_bef
          split_ifs at ha_bef
          · exact (hfix a (Or.inl (by omega))).1
          · exact (hfix a (Or.inr (by omega))).1
        have hbef_a1 : extendBeforeIdx s r j₀ (extendProjBlock j₀ a + 1) = a + 1 := by
          rw [← hsucc]
          ext; simp only [extendBeforeIdx_val, extendProjBlock_val]; split_ifs <;> omega
        exact Or.inl ⟨⟨(x, a), (x, a + 1), he_eq, Or.inr ha_bef, Or.inl ha_bef⟩,
          (x, extendProjBlock j₀ a), (x, extendProjBlock j₀ a + 1),
          by rw [hbef_a, hbef_a1]; exact he_eq, hS, hcol_e⟩
      · by_cases ha_aft : a.val = j₀.val + r
        · have haft_a : extendAfterIdx s r j₀ (extendProjBlock j₀ a) = a := by
            ext; simp only [extendAfterIdx_val, extendProjBlock_val]; split_ifs <;> omega
          have ha1_out : (a + 1).val < j₀.val ∨ j₀.val + r < (a + 1).val := by
            rw [fin_add_one_val (by omega)]; split_ifs <;> [right; left] <;> omega
          have haft_a1 : extendAfterIdx s r j₀ (extendProjBlock j₀ a + 1) = a + 1 := by
            rw [← hsucc]; exact (hfix (a + 1) ha1_out).2
          have ha1_eq : (a + 1).val = (⟨j₀.val + r, by omega⟩ + 1 : Fin (s + r)).val :=
            congrArg (fun z : Fin (s + r) ↦ (z + 1).val) (Fin.ext ha_aft)
          exact Or.inr (Or.inl ⟨⟨(x, a), (x, a + 1), he_eq, Or.inl ha_aft, Or.inr ha1_eq⟩,
            (x, extendProjBlock j₀ a), (x, extendProjBlock j₀ a + 1),
            by rw [haft_a, haft_a1]; exact he_eq, hS, hcol_e⟩)
        · have hj := j₀.isLt
          have ha := a.isLt
          have ha_out : a.val < j₀.val ∨ j₀.val + r < a.val := by omega
          have ha1_out : (a + 1).val < j₀.val ∨ j₀.val + r < (a + 1).val := by
            rw [fin_add_one_val (by omega)] at ha_bef ⊢
            split_ifs at ha_bef ⊢ <;> omega
          obtain ⟨hbef_a, haft_a⟩ := hfix a ha_out
          obtain ⟨hbef_a1, haft_a1⟩ := hfix (a + 1) ha1_out
          rw [hsucc] at hbef_a1 haft_a1
          exact Or.inr (Or.inr
            ⟨⟨(x, extendProjBlock j₀ a), (x, extendProjBlock j₀ a + 1),
                by rw [hbef_a, hbef_a1]; exact he_eq, hS, hcol_e⟩,
             ⟨(x, extendProjBlock j₀ a), (x, extendProjBlock j₀ a + 1),
                by rw [haft_a, haft_a1]; exact he_eq, hS, hcol_e⟩⟩)
  rcases hclassify e₁ with ⟨x₁, x₂, k, hH, hk₁, hk₂, he₁⟩ | ⟨x, a, ha₁, ha₂, he₁⟩ | hc₁
  · have he₁_sub : e₁ = ⟨s((x₁, k), (x₂, k)), adj_of_edgeSet_eq he₁⟩ := Subtype.ext he₁
    rw [he₁_sub] at hcross hcol
    exact isNoncrossing_midInt hs r hr_pos hr_even hord hmbe hβα hint hbef haft x₁ x₂ k hH
      ⟨hk₁, hk₂⟩ e₂ hcross hcol
  · have he₁_sub : e₁ = ⟨s((x, a), (x, a + 1)), adj_of_edgeSet_eq he₁⟩ := Subtype.ext he₁
    rw [he₁_sub] at hcross hcol
    exact isNoncrossing_newBridge hs r hr_pos hr_even hord hβα hint hbef haft x a ⟨ha₁, ha₂⟩
      (adj_of_edgeSet_eq he₁) e₂ hcross hcol
  · rcases hclassify e₂ with ⟨y₁, y₂, k, hH, hk₁, hk₂, he₂⟩ | ⟨y, a, ha₁, ha₂, he₂⟩ | hc₂
    · have he₂_sub : e₂ = ⟨s((y₁, k), (y₂, k)), adj_of_edgeSet_eq he₂⟩ := Subtype.ext he₂
      rw [he₂_sub] at hcross hcol
      exact isNoncrossing_midInt hs r hr_pos hr_even hord hmbe hβα hint hbef haft y₁ y₂ k hH
        ⟨hk₁, hk₂⟩ e₁ (isChordCrossing_symm hcross) hcol.symm
    · have he₂_sub : e₂ = ⟨s((y, a), (y, a + 1)), adj_of_edgeSet_eq he₂⟩ := Subtype.ext he₂
      rw [he₂_sub] at hcross hcol
      exact isNoncrossing_newBridge hs r hr_pos hr_even hord hβα hint hbef haft y a ⟨ha₁, ha₂⟩
        (adj_of_edgeSet_eq he₂) e₁ (isChordCrossing_symm hcross) hcol.symm
    · rcases hc₁ with ⟨⟨p₁, q₁, he₁, hp₁, hq₁⟩, ib₁⟩ | ⟨⟨p₂, q₂, he₁, hp₂, hq₂⟩, ia₁⟩ |
          ⟨ib₁, ia₁⟩ <;>
        rcases hc₂ with ⟨⟨p₁', q₁', he₂, hp₁', hq₁'⟩, ib₂⟩ | ⟨⟨p₂', q₂', he₂, hp₂', hq₂'⟩, ia₂⟩ |
          ⟨ib₂, ia₂⟩
      · exact hpull_before e₁ e₂ ib₁ ib₂ hcross hcol
      · rw [he₁, he₂] at hcross
        exact not_isChordCrossing_before_after hs hr_pos hord j₀ hp₁ hq₁ hp₂' hq₂' hcross
      · exact hpull_before e₁ e₂ ib₁ ib₂ hcross hcol
      · rw [he₁, he₂] at hcross
        exact not_isChordCrossing_before_after hs hr_pos hord j₀ hp₁' hq₁' hp₂ hq₂
          (isChordCrossing_symm hcross)
      · exact hpull_after e₁ e₂ ia₁ ia₂ hcross hcol
      · exact hpull_after e₁ e₂ ia₁ ia₂ hcross hcol
      · exact hpull_before e₁ e₂ ib₁ ib₂ hcross hcol
      · exact hpull_after e₁ e₂ ia₁ ia₂ hcross hcol
      · exact hpull_before e₁ e₂ ib₁ ib₂ hcross hcol

/-- Whenever `c` is surjective on `Fin (t + 3)`, so is `extendedColoring hs r c j₀ β α`. -/
theorem extended_surjective {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s)
    (r : ℕ) [NeZero (s + r)] [NeZero s]
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))} (hsurj : Function.Surjective c)
    (j₀ : Fin s) (β α : Fin (t + 3)) :
    Function.Surjective (extendedColoring hs r c j₀ β α) := by
  intro κ
  obtain ⟨e, rfl⟩ := hsurj κ
  obtain ⟨e_sym, he⟩ := e
  induction e_sym using Sym2.ind with | _ p q =>
  rcases p with ⟨x₁, k₁⟩
  rcases q with ⟨x₂, k₂⟩
  rw [mem_edgeSet, boxProd_adj] at he
  rcases he with ⟨hH, rfl⟩ | ⟨hk, rfl⟩
  · let k' := extendBeforeIdx s r j₀ k₁
    have hk' : extendProjBlock j₀ k' = k₁ := extendProjBlock_beforeIdx j₀ k₁
    have h' : (H □ cycleGraph (s + r)).Adj (x₁, k') (x₂, k') := boxProd_adj_left.mpr hH
    refine ⟨⟨s((x₁, k'), (x₂, k')), h'⟩, ?_⟩
    rw [extendedColoring_internal hs r c j₀ β α k' h']
    congr 1
    exact edgeSet_mk_eq_of_eq (congrArg (x₁, ·) hk') (congrArg (x₂, ·) hk')
  · have hbridge : ∀ (k : Fin s) (hk' : (cycleGraph s).Adj k (k + 1)),
        ∃ e' : (H □ cycleGraph (s + r)).edgeSet,
          extendedColoring hs r c j₀ β α e' =
            c ⟨s((x₁, k), (x₁, k + 1)), boxProd_adj_right.mpr hk'⟩ := by
      intro k hk'
      rcases eq_or_ne k j₀ with rfl | hkj
      · let a := extendAfterIdx s r k k
        have ha : ¬ (k.val ≤ a.val ∧ a.val < k.val + r) := by
          dsimp [a]
          rw [extendAfterIdx_val, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl _))]
          omega
        have hpa : extendProjBlock k a = k := extendProjBlock_afterIdx k k
        have h' : (H □ cycleGraph (s + r)).Adj (x₁, a) (x₁, a + 1) :=
          boxProd_adj_right.mpr (cycleGraph_adj_add_one (by omega) a)
        refine ⟨⟨s((x₁, a), (x₁, a + 1)), h'⟩, ?_⟩
        rw [extendedColoring_oldBridge hs r c k β α x₁ a ha h'
          (boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _))]
        congr 1
        exact edgeSet_mk_eq_of_eq (congrArg (x₁, ·) hpa)
          (congrArg (x₁, ·) (congrArg (· + 1) hpa))
      · let a := extendBeforeIdx s r j₀ k
        have hval : k.val ≠ j₀.val := fun h ↦ hkj (Fin.ext h)
        have ha : ¬ (j₀.val ≤ a.val ∧ a.val < j₀.val + r) := by
          simp only [a, extendBeforeIdx_val]; split_ifs <;> omega
        have hpa : extendProjBlock j₀ a = k := extendProjBlock_beforeIdx j₀ k
        have h' : (H □ cycleGraph (s + r)).Adj (x₁, a) (x₁, a + 1) :=
          boxProd_adj_right.mpr (cycleGraph_adj_add_one (by omega) a)
        refine ⟨⟨s((x₁, a), (x₁, a + 1)), h'⟩, ?_⟩
        rw [extendedColoring_oldBridge hs r c j₀ β α x₁ a ha h'
          (boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _))]
        congr 1
        exact edgeSet_mk_eq_of_eq (congrArg (x₁, ·) hpa)
          (congrArg (x₁, ·) (congrArg (· + 1) hpa))
    rcases (cycleGraph_adj_iff_add_one hs k₁ k₂).mp hk with rfl | rfl
    · exact hbridge k₁ hk
    · have hadj' : (cycleGraph s).Adj (k₁ - 1) ((k₁ - 1) + 1) := by
        simpa [sub_add_cancel] using cycleGraph_adj_sub_one hs k₁
      obtain ⟨e', he'⟩ := hbridge (k₁ - 1) hadj'
      exact ⟨e', he'.trans (congrArg c (Subtype.ext
        ((congrArg (fun z ↦ s((x₁, k₁ - 1), (x₁, z))) (sub_add_cancel k₁ 1)).trans
          Sym2.eq_swap)))⟩

end Papers.arxiv_2108_11839
