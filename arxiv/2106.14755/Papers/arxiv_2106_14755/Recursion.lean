module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Brown, "Counting Divisions of a
   $2\times n$ Rectangular Grid", arXiv:2106.14755, https://arxiv.org/abs/2106.14755. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14755.Defs

/-!
# Recursive Relations for Divisions of a $2 \times n$ Rectangular Grid

This module proves the coupled recursive formulas for counting connected divisions of a $2 \times n$
rectangular grid into $k$ pieces, together with the two-piece closed forms of Durham and Richmond,
under standard Lean axioms.

## Main declarations
- `embedLeft`, `newTop`, `newBot`, `restrictSet`, `isPiece_restrictSet`, `restrictDiv`,
  `isDivision_restrictDiv`: restricting pieces and divisions to the leftmost $n$ columns.
- `divisionStepEquiv`, `sepDivisionStepEquiv`: explicit bijections decomposing
  $\mathcal{D}_k(n + 1)$ and $\mathcal{S}_k(n + 1)$.
- `divisionCount_succ_split`, `divisionCount_succ`, `sepDivisionCount_succ`: Theorem 1, its
  intermediate split identity, and Theorem 2.
- `sepDivisionCount_two`, `divisionCount_two`: $s_2(n) = 2n - 1$ and $d_2(n) = 2n^2 - n$
  for $n \ge 1$.
-/

public section

namespace Papers.arxiv_2106_14755

open Combinatorics.Grid

section GridExtension

private abbrev Sq (n : ℕ) := Fin 2 × Fin n

/-- Inclusion of the $2 \times n$ board as the leftmost $n$ columns of the $2 \times (n + 1)$
board, sending $(r, c)$ to $(r, c)$ via `Fin.castSucc`. -/
def embedLeft {n : ℕ} : Fin 2 × Fin n ↪ Fin 2 × Fin (n + 1) where
  toFun u := (u.1, u.2.castSucc)
  inj' u v h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.castSucc_injective n h.2)

/-- Unapplied definitional form of `embedLeft`. -/
lemma embedLeft_def {n : ℕ} :
    (embedLeft : Fin 2 × Fin n → Fin 2 × Fin (n + 1)) = fun u ↦ (u.1, u.2.castSucc) := by rfl

/-- Evaluation of `embedLeft`. -/
@[simp] lemma embedLeft_apply {n : ℕ} (u : Fin 2 × Fin n) :
    embedLeft u = (u.1, u.2.castSucc) := by rfl

/-- The newly added top-right square $(0, n)$ of the $2 \times (n + 1)$ board. -/
def newTop (n : ℕ) : Fin 2 × Fin (n + 1) := (0, Fin.last n)

/-- The newly added bottom-right square $(1, n)$ of the $2 \times (n + 1)$ board. -/
def newBot (n : ℕ) : Fin 2 × Fin (n + 1) := (1, Fin.last n)

/-- Definitional form of `newTop`. -/
lemma newTop_def (n : ℕ) : newTop n = (0, Fin.last n) := by rfl

/-- Definitional form of `newBot`. -/
lemma newBot_def (n : ℕ) : newBot n = (1, Fin.last n) := by rfl

/-- Row coordinate of `newTop`. -/
@[simp] lemma newTop_fst (n : ℕ) : (newTop n).1 = 0 := by rfl

/-- Column coordinate of `newTop`. -/
@[simp] lemma newTop_snd (n : ℕ) : (newTop n).2 = Fin.last n := by rfl

/-- Row coordinate of `newBot`. -/
@[simp] lemma newBot_fst (n : ℕ) : (newBot n).1 = 1 := by rfl

/-- Column coordinate of `newBot`. -/
@[simp] lemma newBot_snd (n : ℕ) : (newBot n).2 = Fin.last n := by rfl

private lemma newTop_ne_newBot (n : ℕ) : newTop n ≠ newBot n := fun h ↦ by
  have := congrArg Prod.fst h; simp at this

private lemma embedLeft_ne_of_snd {n : ℕ} (u : Sq n) {x : Sq (n + 1)} (hx : x.2 = Fin.last n) :
    embedLeft u ≠ x := fun h ↦ by
  have := congrArg (fun p : Sq (n + 1) ↦ p.2.1) h
  simp only [embedLeft_apply, Fin.val_castSucc, hx, Fin.val_last] at this; omega

private lemma embedLeft_ne_newTop {n : ℕ} (u : Sq n) : embedLeft u ≠ newTop n :=
  embedLeft_ne_of_snd u rfl

private lemma embedLeft_ne_newBot {n : ℕ} (u : Sq n) : embedLeft u ≠ newBot n :=
  embedLeft_ne_of_snd u rfl

private lemma rightTop_succ (n : ℕ) : rightTop (Nat.succ_pos n) = newTop n :=
  Prod.ext (by simp) (Fin.ext (by simp))

private lemma rightBot_succ (n : ℕ) : rightBot (Nat.succ_pos n) = newBot n :=
  Prod.ext (by simp) (Fin.ext (by simp))

private lemma eq_embedLeft_or_newTop_or_newBot {n : ℕ} (x : Sq (n + 1)) :
    (∃ u : Sq n, x = embedLeft u) ∨ x = newTop n ∨ x = newBot n := by
  rcases x with ⟨r, c⟩
  by_cases hc : c.1 < n
  · exact Or.inl ⟨(r, ⟨c.1, hc⟩), Prod.ext rfl (Fin.ext rfl)⟩
  · have hcn : c = Fin.last n := Fin.ext (by simp; omega)
    fin_cases r <;> [exact Or.inr (Or.inl (Prod.ext rfl hcn));
      exact Or.inr (Or.inr (Prod.ext rfl hcn))]

private lemma rectGridGraph_adj_embedLeft_iff {n : ℕ} {u v : Sq n} :
    (rectGridGraph 2 (n + 1)).Adj (embedLeft u) (embedLeft v) ↔ (rectGridGraph 2 n).Adj u v := by
  simp only [rectGridGraph_adj_iff, embedLeft_apply, Fin.ext_iff, Fin.val_castSucc]

private lemma rectGridGraph_adj_newTop_newBot (n : ℕ) :
    (rectGridGraph 2 (n + 1)).Adj (newTop n) (newBot n) := by
  rw [← rightTop_succ, ← rightBot_succ]; exact rectGridGraph_adj_rightTop_rightBot (Nat.succ_pos n)

private lemma rectGridGraph_adj_newTop_embedLeft_rightTop {n : ℕ} (hn : 1 ≤ n) :
    (rectGridGraph 2 (n + 1)).Adj (newTop n) (embedLeft (rightTop hn)) :=
  rectGridGraph_adj_iff.mpr (Or.inl ⟨by simp, Or.inr (by simp; omega)⟩)

private lemma rectGridGraph_adj_newBot_embedLeft_rightBot {n : ℕ} (hn : 1 ≤ n) :
    (rectGridGraph 2 (n + 1)).Adj (newBot n) (embedLeft (rightBot hn)) :=
  rectGridGraph_adj_iff.mpr (Or.inl ⟨by simp, Or.inr (by simp; omega)⟩)

private lemma adj_newTop_imp {n : ℕ} (hn : 1 ≤ n) {y : Sq (n + 1)}
    (hadj : (rectGridGraph 2 (n + 1)).Adj (newTop n) y) :
    y = newBot n ∨ y = embedLeft (rightTop hn) := by
  rw [rectGridGraph_adj_iff] at hadj
  rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · simp only [newTop_fst, newTop_snd, Fin.val_last] at hr hc
    exact Or.inr (Prod.ext (by simp [← hr]) (Fin.ext (by simp; omega)))
  · simp only [newTop_fst, newTop_snd, Fin.val_zero] at hr hc
    exact Or.inl (Prod.ext (Fin.ext (by simp; omega)) (by simp [← hc]))

private lemma adj_newBot_imp {n : ℕ} (hn : 1 ≤ n) {y : Sq (n + 1)}
    (hadj : (rectGridGraph 2 (n + 1)).Adj (newBot n) y) :
    y = newTop n ∨ y = embedLeft (rightBot hn) := by
  rw [rectGridGraph_adj_iff] at hadj
  rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · simp only [newBot_fst, newBot_snd, Fin.val_last] at hr hc
    exact Or.inr (Prod.ext (by simp [← hr]) (Fin.ext (by simp; omega)))
  · simp only [newBot_fst, newBot_snd, Fin.val_one] at hr hc
    exact Or.inl (Prod.ext (Fin.ext (by simp; omega)) (by simp [← hc]))

private lemma eq_rightTop_or_rightBot_of_adj_last {n : ℕ} (hn : 1 ≤ n) {u : Sq n} {z : Sq (n + 1)}
    (hadj : (rectGridGraph 2 (n + 1)).Adj (embedLeft u) z) (hz : z.2.1 = n) :
    u = rightTop hn ∨ u = rightBot hn := by
  rw [rectGridGraph_adj_iff] at hadj
  have huc : u.2.1 = n - 1 := by
    rcases hadj with ⟨_, hc⟩ | ⟨hc, _⟩
    · simp only [embedLeft_apply, Fin.val_castSucc] at hc; omega
    · have := congrArg Fin.val hc; simp only [embedLeft_apply, Fin.val_castSucc] at this; omega
  rcases u with ⟨r, c⟩
  fin_cases r <;> [exact Or.inl (Prod.ext (by simp) (Fin.ext (by simpa using huc)));
    exact Or.inr (Prod.ext (by simp) (Fin.ext (by simpa using huc)))]

/-- Restriction of a subset of the $2 \times (n + 1)$ board to the leftmost $n$ columns. -/
noncomputable def restrictSet {n : ℕ} (P' : Finset (Fin 2 × Fin (n + 1))) :
    Finset (Fin 2 × Fin n) :=
  P'.preimage embedLeft (embedLeft.injective.injOn)

/-- Definitional form of `restrictSet`. -/
lemma restrictSet_def {n : ℕ} (P' : Finset (Fin 2 × Fin (n + 1))) :
    restrictSet P' = P'.preimage embedLeft (embedLeft.injective.injOn) := by rfl

/-- Membership characterization for `restrictSet`. -/
@[simp] lemma mem_restrictSet {n : ℕ} {P' : Finset (Fin 2 × Fin (n + 1))} {u : Fin 2 × Fin n} :
    u ∈ restrictSet P' ↔ embedLeft u ∈ P' :=
  Finset.mem_preimage

/-- Restricting the empty set yields the empty set. -/
@[simp] lemma restrictSet_empty (n : ℕ) :
    restrictSet (∅ : Finset (Fin 2 × Fin (n + 1))) = ∅ := by ext u; simp

/-- Restricting the full board yields the full $2 \times n$ board. -/
@[simp] lemma restrictSet_univ (n : ℕ) :
    restrictSet (Finset.univ : Finset (Fin 2 × Fin (n + 1))) = Finset.univ := by ext u; simp

/-- Restricting a lifted subset recovers the original subset. -/
@[simp] lemma restrictSet_map_embedLeft {n : ℕ} (P : Finset (Fin 2 × Fin n)) :
    restrictSet (P.map embedLeft) = P := by ext u; simp

/-- Restriction commutes with finite unions. -/
lemma restrictSet_union {n : ℕ} (P' Q' : Finset (Fin 2 × Fin (n + 1))) :
    restrictSet (P' ∪ Q') = restrictSet P' ∪ restrictSet Q' := by ext u; simp

private lemma isPiece_map_embedLeft {n : ℕ} {P : Finset (Sq n)} (hP : IsPiece n P) :
    IsPiece (n + 1) (P.map embedLeft) := by
  rw [isPiece_iff] at hP ⊢
  rcases hP.nonempty with ⟨⟨u₀, hu₀⟩⟩
  have : Nonempty ((P.map embedLeft : Finset (Sq (n + 1))) : Set (Sq (n + 1))) :=
    ⟨⟨embedLeft u₀, by simpa using hu₀⟩⟩
  let φ : (rectGridGraph 2 n).induce (P : Set (Sq n)) →g
      (rectGridGraph 2 (n + 1)).induce
        ((P.map embedLeft : Finset (Sq (n + 1))) : Set (Sq (n + 1))) :=
    { toFun := fun a ↦ ⟨embedLeft a.1, by simp⟩
      map_rel' := fun h ↦ rectGridGraph_adj_embedLeft_iff.mpr h }
  refine ⟨fun x y ↦ ?_⟩
  rcases (by simpa using x.2 : ∃ u ∈ P, embedLeft u = x.1) with ⟨u, hu, hux⟩
  rcases (by simpa using y.2 : ∃ v ∈ P, embedLeft v = y.1) with ⟨v, hv, hvy⟩
  rcases hP.preconnected ⟨u, hu⟩ ⟨v, hv⟩ with ⟨w⟩
  exact ⟨(w.map φ).copy (Subtype.ext hux) (Subtype.ext hvy)⟩

private lemma isPiece_insert {n : ℕ} {P : Finset (Sq n)} {u v : Sq n}
    (hP : IsPiece n P) (hv : v ∈ P) (hadj : (rectGridGraph 2 n).Adj u v) :
    IsPiece n (insert u P) := by
  rw [isPiece_iff] at hP ⊢
  have : Nonempty ((insert u P : Finset (Sq n)) : Set (Sq n)) := ⟨⟨u, by simp⟩⟩
  let ι : (rectGridGraph 2 n).induce (P : Set (Sq n)) →g
      (rectGridGraph 2 n).induce ((insert u P : Finset (Sq n)) : Set (Sq n)) :=
    { toFun := fun a ↦ ⟨a.1, by simp [a.2]⟩, map_rel' := id }
  have hto : ∀ x : ((insert u P : Finset (Sq n)) : Set (Sq n)),
      ((rectGridGraph 2 n).induce ((insert u P : Finset (Sq n)) : Set (Sq n))).Reachable
        ⟨v, by simp [hv]⟩ x := fun x ↦ by
    rcases (by simpa using x.2 : x.1 = u ∨ x.1 ∈ P) with hxu | hxP
    · exact SimpleGraph.Adj.reachable (by simpa [hxu] using hadj.symm)
    · rcases hP.preconnected ⟨v, hv⟩ ⟨x.1, hxP⟩ with ⟨w⟩
      exact ⟨(w.map ι).copy rfl (Subtype.ext rfl)⟩
  exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩

private lemma first_return_of_walk {n : ℕ} (hn : 1 ≤ n) {P' : Finset (Sq (n + 1))}
    {a b : (P' : Set (Sq (n + 1)))}
    (p : ((rectGridGraph 2 (n + 1)).induce (P' : Set (Sq (n + 1)))).Walk a b)
    (ha : a.1.2.1 = n) (hb : b.1.2.1 < n) :
    ∃ (u : (restrictSet P' : Set (Sq n)))
      (q : ((rectGridGraph 2 (n + 1)).induce (P' : Set (Sq (n + 1)))).Walk
        ⟨embedLeft u.1, mem_restrictSet.mp u.2⟩ b),
      (u.1 = rightTop hn ∨ u.1 = rightBot hn) ∧ q.length < p.length := by
  induction p with
  | nil => omega
  | @cons a z b hstep p' ih =>
    by_cases hz : z.1.2.1 < n
    · let u₀ : Sq n := (z.1.1, ⟨z.1.2.1, hz⟩)
      have hzu : embedLeft u₀ = z.1 := Prod.ext rfl (Fin.ext rfl)
      exact ⟨⟨u₀, mem_restrictSet.mpr (hzu ▸ z.2)⟩, p'.copy (Subtype.ext hzu.symm) rfl,
        eq_rightTop_or_rightBot_of_adj_last hn (by simpa [hzu] using hstep.symm) ha, by simp⟩
    · rcases ih (by omega) hb with ⟨u, q, hu, hlen⟩
      exact ⟨u, q, hu, by simp; omega⟩

/-- Restricting a piece of the $2 \times (n + 1)$ board ($n \ge 1$) to the leftmost $n$ columns
preserves connectedness whenever the restriction is nonempty. -/
theorem isPiece_restrictSet {n : ℕ} (hn : 1 ≤ n) {P' : Finset (Fin 2 × Fin (n + 1))}
    (hP' : IsPiece (n + 1) P') (hne : (restrictSet P').Nonempty) :
    IsPiece n (restrictSet P') := by
  rw [isPiece_iff] at hP' ⊢
  rcases hne with ⟨u₀, hu₀⟩
  have : Nonempty ((restrictSet P' : Finset (Sq n)) : Set (Sq n)) := ⟨⟨u₀, hu₀⟩⟩
  let G := (rectGridGraph 2 n).induce (restrictSet P' : Set (Sq n))
  let G' := (rectGridGraph 2 (n + 1)).induce (P' : Set (Sq (n + 1)))
  have hwalk : ∀ L : ℕ, ∀ (x y : (restrictSet P' : Set (Sq n)))
      (a b : (P' : Set (Sq (n + 1)))) (w : G'.Walk a b),
      a.1 = embedLeft x.1 → b.1 = embedLeft y.1 → w.length ≤ L → G.Reachable x y := by
    intro L; induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro x y a b w hax hby hw
      cases w with
      | nil =>
        have hxy : x = y := Subtype.ext (embedLeft.injective (hax.symm.trans hby))
        subst hxy; exact SimpleGraph.Reachable.refl _
      | @cons _ z _ hstep w' =>
        simp only [SimpleGraph.Walk.length_cons] at hw
        have hstep' : (rectGridGraph 2 (n + 1)).Adj (embedLeft x.1) z.1 := hax ▸ hstep
        by_cases hz : z.1.2.1 < n
        · let z₀ : Sq n := (z.1.1, ⟨z.1.2.1, hz⟩)
          have hzu : embedLeft z₀ = z.1 := Prod.ext rfl (Fin.ext rfl)
          have hxz : G.Reachable x ⟨z₀, mem_restrictSet.mpr (hzu ▸ z.2)⟩ :=
            SimpleGraph.Adj.reachable
              (rectGridGraph_adj_embedLeft_iff.mp (by simpa [hzu] using hstep'))
          exact hxz.trans (ih w'.length (by omega) _ y z b w' hzu.symm hby le_rfl)
        · have hzn : z.1.2.1 = n := by omega
          have hx_right := eq_rightTop_or_rightBot_of_adj_last hn hstep' hzn
          rcases first_return_of_walk hn w' hzn (by rw [hby]; exact y.1.2.isLt) with
            ⟨u, q, hu_right, hqlen⟩
          have hxu : G.Reachable x u := by
            rcases hx_right with hxt | hxb <;> rcases hu_right with hut | hub
            · exact Subtype.ext (hxt.trans hut.symm) ▸ SimpleGraph.Reachable.refl x
            · exact SimpleGraph.Adj.reachable
                (by simpa [G, hxt, hub] using rectGridGraph_adj_rightTop_rightBot hn)
            · exact SimpleGraph.Adj.reachable
                (by simpa [G, hxb, hut] using (rectGridGraph_adj_rightTop_rightBot hn).symm)
            · exact Subtype.ext (hxb.trans hub.symm) ▸ SimpleGraph.Reachable.refl x
          exact hxu.trans (ih q.length (by omega) u y _ b q rfl hby le_rfl)
  refine ⟨fun x y ↦ ?_⟩
  rcases hP'.preconnected ⟨embedLeft x.1, mem_restrictSet.mp x.2⟩
      ⟨embedLeft y.1, mem_restrictSet.mp y.2⟩ with ⟨w⟩
  exact hwalk w.length x y _ _ w rfl rfl le_rfl

/-- Restriction of a partition of the $2 \times (n + 1)$ board to the leftmost $n$ columns,
obtained by restricting each part and discarding empty restrictions. -/
noncomputable def restrictDiv {n : ℕ}
    (D' : Finpartition (Finset.univ : Finset (Fin 2 × Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin 2 × Fin n)) :=
  Finpartition.ofErase (D'.parts.image restrictSet)
    (by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro P hP Q hQ hne
      simp only [Finset.mem_coe, Finset.mem_image] at hP hQ
      rcases hP with ⟨P', hP', rfl⟩; rcases hQ with ⟨Q', hQ', rfl⟩
      have hdisj : Disjoint P' Q' := D'.disjoint hP' hQ' (fun h ↦ hne (congrArg restrictSet h))
      change Disjoint (restrictSet P') (restrictSet Q')
      rw [Finset.disjoint_left] at hdisj ⊢
      exact fun u huP huQ ↦ hdisj (mem_restrictSet.mp huP) (mem_restrictSet.mp huQ))
    (by
      rw [Finset.sup_image, Function.id_comp,
        D'.sup_parts_apply restrictSet_union (restrictSet_empty n), restrictSet_univ])

/-- Parts of `restrictDiv`. -/
lemma restrictDiv_parts {n : ℕ}
    (D' : Finpartition (Finset.univ : Finset (Fin 2 × Fin (n + 1)))) :
    (restrictDiv D').parts = (D'.parts.image restrictSet).erase ∅ := by rfl

/-- Membership characterization for the parts of `restrictDiv`. -/
lemma mem_restrictDiv_parts {n : ℕ}
    {D' : Finpartition (Finset.univ : Finset (Fin 2 × Fin (n + 1)))}
    {P : Finset (Fin 2 × Fin n)} :
    P ∈ (restrictDiv D').parts ↔ P.Nonempty ∧ ∃ P' ∈ D'.parts, restrictSet P' = P := by
  rw [restrictDiv_parts, Finset.mem_erase, Finset.mem_image, Finset.nonempty_iff_ne_empty]

/-- The part of `restrictDiv D'` containing `u` is the restriction of the part of `D'` containing
`embedLeft u`. -/
@[simp] lemma restrictDiv_part {n : ℕ}
    (D' : Finpartition (Finset.univ : Finset (Fin 2 × Fin (n + 1)))) (u : Fin 2 × Fin n) :
    (restrictDiv D').part u = restrictSet (D'.part (embedLeft u)) := by
  have hu : u ∈ restrictSet (D'.part (embedLeft u)) :=
    mem_restrictSet.mpr (D'.mem_part_self.mpr (Finset.mem_univ _))
  exact (restrictDiv D').part_eq_of_mem
    (mem_restrictDiv_parts.mpr ⟨⟨u, hu⟩, _, D'.part_mem.mpr (Finset.mem_univ _), rfl⟩) hu

/-- Restricting a division of the $2 \times (n + 1)$ board ($n \ge 1$) yields a division of the
$2 \times n$ board. -/
theorem isDivision_restrictDiv {n : ℕ} (hn : 1 ≤ n)
    {D' : Finpartition (Finset.univ : Finset (Fin 2 × Fin (n + 1)))}
    (hD' : IsDivision (n + 1) D') :
    IsDivision n (restrictDiv D') := by
  rw [isDivision_iff]
  intro P hP
  rcases mem_restrictDiv_parts.mp hP with ⟨hne, P', hP', rfl⟩
  exact isPiece_restrictSet hn (hD'.isPiece_of_mem hP') hne

end GridExtension

section PartitionExtension

private abbrev BoardPart (n : ℕ) := Finpartition (Finset.univ : Finset (Fin 2 × Fin n))
private abbrev Label (n : ℕ) := Finset (Fin 2 × Fin n) ⊕ Fin 2

private lemma finpartition_ext_part_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    {D₁ D₂ : Finpartition (Finset.univ : Finset α)}
    (h : ∀ x y, D₁.part x = D₁.part y ↔ D₂.part x = D₂.part y) : D₁ = D₂ := by
  have hpart : ∀ x, D₁.part x = D₂.part x := fun x ↦ by
    ext y; rw [D₁.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
      D₂.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x), h y x]
  ext P; constructor <;> intro hP
  · rcases D₁.nonempty_of_mem_parts hP with ⟨u, hu⟩
    rw [← D₁.part_eq_of_mem hP hu, hpart u]; exact D₂.part_mem.mpr (Finset.mem_univ u)
  · rcases D₂.nonempty_of_mem_parts hP with ⟨u, hu⟩
    rw [← D₂.part_eq_of_mem hP hu, ← hpart u]; exact D₁.part_mem.mpr (Finset.mem_univ u)

private lemma card_parts_ofSetoid_ker {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) [DecidableRel (Setoid.ker f).r] :
    (Finpartition.ofSetoid (Setoid.ker f)).parts.card = (Finset.univ.image f).card := by
  let D := Finpartition.ofSetoid (Setoid.ker f)
  let g : β → Finset α := fun c ↦ Finset.univ.filter (fun z ↦ f z = c)
  have hpart : ∀ x : α, D.part x = g (f x) := fun x ↦ by
    ext z; simp only [D, g, Finpartition.mem_part_ofSetoid_iff_rel, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact eq_comm
  have hparts : D.parts = (Finset.univ.image f).image g := by
    ext P; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · intro hP; rcases D.nonempty_of_mem_parts hP with ⟨x, hx⟩
      exact ⟨f x, ⟨x, rfl⟩, (hpart x).symm.trans (D.part_eq_of_mem hP hx)⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [← hpart x]; exact D.part_mem.mpr (Finset.mem_univ x)
  rw [show (Finpartition.ofSetoid (Setoid.ker f)).parts = _ from hparts]
  refine Finset.card_image_of_injOn fun c₁ hc₁ c₂ _ hgc ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hc₁
  rcases hc₁ with ⟨x₁, rfl⟩
  have hx₁ : x₁ ∈ g (f x₁) := by simp [g]
  rw [hgc] at hx₁; simpa [g] using hx₁

private noncomputable def extendLabel {n : ℕ} (D : BoardPart n) (a b : Label n) (x : Sq (n + 1)) :
    Label n :=
  if h : x.2.1 < n then Sum.inl (D.part (x.1, ⟨x.2.1, h⟩)) else if x.1 = 0 then a else b

private lemma extendLabel_embedLeft {n : ℕ} (D : BoardPart n) (a b : Label n) (u : Sq n) :
    extendLabel D a b (embedLeft u) = Sum.inl (D.part u) := by
  simp only [extendLabel, embedLeft_apply, Fin.val_castSucc, u.2.isLt, ↓reduceDIte]

private lemma extendLabel_newTop {n : ℕ} (D : BoardPart n) (a b : Label n) :
    extendLabel D a b (newTop n) = a := by simp [extendLabel]

private lemma extendLabel_newBot {n : ℕ} (D : BoardPart n) (a b : Label n) :
    extendLabel D a b (newBot n) = b := by simp [extendLabel]

private noncomputable def extendWith {n : ℕ} (D : BoardPart n) (a b : Label n) :
    BoardPart (n + 1) := by classical exact Finpartition.ofSetoid (Setoid.ker (extendLabel D a b))

private lemma mem_part_extendWith_iff {n : ℕ} (D : BoardPart n) (a b : Label n)
    (x y : Sq (n + 1)) :
    y ∈ (extendWith D a b).part x ↔ extendLabel D a b x = extendLabel D a b y := by
  classical exact Finpartition.mem_part_ofSetoid_iff_rel

private lemma part_extendWith_eq_iff {n : ℕ} (D : BoardPart n) (a b : Label n) (x y : Sq (n + 1)) :
    (extendWith D a b).part x = (extendWith D a b).part y ↔
      extendLabel D a b x = extendLabel D a b y := by
  rw [← (extendWith D a b).mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y),
    mem_part_extendWith_iff, eq_comm]

private lemma isSeparated_extendWith_iff {n : ℕ} (D : BoardPart n) (a b : Label n) :
    IsSeparated (extendWith D a b) ↔ a ≠ b := by
  rw [isSeparated_iff (Nat.succ_pos n), rightTop_succ, rightBot_succ,
    ne_eq, part_extendWith_eq_iff, extendLabel_newTop, extendLabel_newBot]

private lemma restrictDiv_extendWith {n : ℕ} (D : BoardPart n) (a b : Label n) :
    restrictDiv (extendWith D a b) = D := by
  apply finpartition_ext_part_eq_iff; intro u v
  rw [← (restrictDiv (extendWith D a b)).mem_part_iff_part_eq_part (Finset.mem_univ _)
      (Finset.mem_univ _), ← D.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
  simp only [restrictDiv_part, mem_restrictSet, mem_part_extendWith_iff, extendLabel_embedLeft,
    Sum.inl.injEq, eq_comm, D.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ v)]

private lemma restrictSet_part_extendWith {n : ℕ} (D : BoardPart n) (a b : Label n)
    (x : Sq (n + 1)) :
    restrictSet ((extendWith D a b).part x) =
      match extendLabel D a b x with
      | Sum.inl P => if P ∈ D.parts then P else ∅
      | Sum.inr _ => ∅ := by
  ext u; simp only [mem_restrictSet, mem_part_extendWith_iff, extendLabel_embedLeft]
  cases extendLabel D a b x with
  | inl P =>
    simp only [Sum.inl.injEq]
    by_cases hP : P ∈ D.parts
    · simp only [hP, ↓reduceIte]; rw [eq_comm]; exact D.part_eq_iff_mem hP
    · simp only [hP, ↓reduceIte, Finset.notMem_empty, iff_false]
      exact fun h ↦ hP (h ▸ D.part_mem.mpr (Finset.mem_univ u))
  | inr _ => simp

private lemma image_extendLabel {n : ℕ} (D : BoardPart n) (a b : Label n) :
    Finset.univ.image (extendLabel D a b) =
      insert a (insert b (D.parts.image (Sum.inl : _ → Label n))) := by
  ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]; constructor
  · rintro ⟨x, rfl⟩; rcases eq_embedLeft_or_newTop_or_newBot x with ⟨u, rfl⟩ | rfl | rfl
    · exact Or.inr (Or.inr ⟨D.part u, D.part_mem.mpr (Finset.mem_univ u),
        (extendLabel_embedLeft D a b u).symm⟩)
    · exact Or.inl (extendLabel_newTop D a b)
    · exact Or.inr (Or.inl (extendLabel_newBot D a b))
  · rintro (h | h | ⟨P, hP, rfl⟩)
    · exact ⟨newTop n, (extendLabel_newTop D a b).trans h.symm⟩
    · exact ⟨newBot n, (extendLabel_newBot D a b).trans h.symm⟩
    · rcases D.nonempty_of_mem_parts hP with ⟨u, hu⟩
      exact ⟨embedLeft u, by rw [extendLabel_embedLeft, D.part_eq_of_mem hP hu]⟩

private def labelAdded {n : ℕ} : Label n → Label n → ℕ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1
  | Sum.inr i, Sum.inr j => if i = j then 1 else 2

private lemma card_parts_extendWith_eq {n : ℕ} (D : BoardPart n) (a b : Label n)
    (ha : ∀ P, a = Sum.inl P → P ∈ D.parts) (hb : ∀ P, b = Sum.inl P → P ∈ D.parts) :
    (extendWith D a b).parts.card = D.parts.card + labelAdded a b := by
  classical
  change (Finpartition.ofSetoid (Setoid.ker (extendLabel D a b))).parts.card = _
  rw [card_parts_ofSetoid_ker, image_extendLabel]
  have hcard : (D.parts.image (Sum.inl : _ → Label n)).card = D.parts.card :=
    Finset.card_image_of_injective D.parts Sum.inl_injective
  cases a with
  | inl P =>
    have hPm := Finset.mem_image_of_mem (Sum.inl : _ → Label n) (ha P rfl)
    cases b with
    | inl Q =>
      rw [Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (hb Q rfl)),
        Finset.insert_eq_of_mem hPm, hcard]; rfl
    | inr _ =>
      rw [Finset.insert_comm, Finset.insert_eq_of_mem hPm,
        Finset.card_insert_of_notMem (by simp), hcard]; rfl
  | inr i =>
    cases b with
    | inl Q =>
      rw [Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (hb Q rfl)),
        Finset.card_insert_of_notMem (by simp), hcard]; rfl
    | inr j =>
      by_cases hij : i = j
      · subst hij; simp only [labelAdded, ↓reduceIte, Finset.insert_idem]
        rw [Finset.card_insert_of_notMem (by simp), hcard]
      · simp only [labelAdded, hij, ↓reduceIte]; rw [Finset.card_insert_of_notMem (by simp [hij]),
          Finset.card_insert_of_notMem (by simp), hcard]

private lemma ext_part_extendWith {n : ℕ} {D : BoardPart n} {a b : Label n} {x : Sq (n + 1)}
    {S : Finset (Sq (n + 1))} (hL : ∀ u, Sum.inl (D.part u) = extendLabel D a b x ↔ embedLeft u ∈ S)
    (hT : a = extendLabel D a b x ↔ newTop n ∈ S) (hB : b = extendLabel D a b x ↔ newBot n ∈ S) :
    (extendWith D a b).part x = S := by
  ext z; rw [mem_part_extendWith_iff, eq_comm]
  rcases eq_embedLeft_or_newTop_or_newBot z with ⟨u, rfl⟩ | rfl | rfl
  · rw [extendLabel_embedLeft]; exact hL u
  · rw [extendLabel_newTop]; exact hT
  · rw [extendLabel_newBot]; exact hB

private lemma mem_ite_singleton {α : Type*} {p : Prop} [Decidable p] {x y : α} :
    x ∈ (if p then ({y} : Finset α) else ∅) ↔ p ∧ x = y := by split_ifs <;> simp_all

private lemma isDivision_extendWith {n : ℕ} (hn : 1 ≤ n) {D : BoardPart n} (hD : IsDivision n D)
    {a b : Label n}
    (ha : ∀ P, a = Sum.inl P → P = D.part (rightTop hn) ∨ (a = b ∧ P = D.part (rightBot hn)))
    (hb : ∀ P, b = Sum.inl P → P = D.part (rightBot hn) ∨ (a = b ∧ P = D.part (rightTop hn))) :
    IsDivision (n + 1) (extendWith D a b) := by
  classical
  rw [isDivision_iff]; intro P' hP'
  rcases (extendWith D a b).nonempty_of_mem_parts hP' with ⟨x, hx⟩
  rw [← (extendWith D a b).part_eq_of_mem hP' hx]
  have hmem : extendLabel D a b x ∈
      insert a (insert b (D.parts.image (Sum.inl : _ → Label n))) := by
    rw [← image_extendLabel]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  cases hc : extendLabel D a b x with
  | inl P =>
    have hP_parts : P ∈ D.parts := by
      rw [hc] at hmem
      simp only [Finset.mem_insert, Finset.mem_image, Sum.inl.injEq, exists_eq_right] at hmem
      rcases hmem with h1 | h2 | h3
      · rcases ha P h1.symm with rfl | ⟨_, rfl⟩ <;> exact D.part_mem.mpr (Finset.mem_univ _)
      · rcases hb P h2.symm with rfl | ⟨_, rfl⟩ <;> exact D.part_mem.mpr (Finset.mem_univ _)
      · exact h3
    have hT : IsPiece (n + 1) (insert (newTop n) ((D.part (rightTop hn)).map embedLeft)) :=
      isPiece_insert (isPiece_map_embedLeft (hD.isPiece_part _))
        (Finset.mem_map_of_mem _ (D.mem_part_self.mpr (Finset.mem_univ _)))
        (rectGridGraph_adj_newTop_embedLeft_rightTop hn)
    have hB : IsPiece (n + 1) (insert (newBot n) ((D.part (rightBot hn)).map embedLeft)) :=
      isPiece_insert (isPiece_map_embedLeft (hD.isPiece_part _))
        (Finset.mem_map_of_mem _ (D.mem_part_self.mpr (Finset.mem_univ _)))
        (rectGridGraph_adj_newBot_embedLeft_rightBot hn)
    let S : Finset (Sq (n + 1)) := (if a = Sum.inl P then {newTop n} else ∅) ∪
      ((if b = Sum.inl P then {newBot n} else ∅) ∪ P.map embedLeft)
    have hpart : (extendWith D a b).part x = S := ext_part_extendWith
      (fun u ↦ by simp [-embedLeft_apply, S, hc, mem_ite_singleton, D.part_eq_iff_mem hP_parts,
        embedLeft_ne_newTop, embedLeft_ne_newBot])
      (by simp [-embedLeft_apply, S, hc, mem_ite_singleton, embedLeft_ne_newTop, newTop_ne_newBot])
      (by simp [-embedLeft_apply, S, hc, mem_ite_singleton, embedLeft_ne_newBot,
        (newTop_ne_newBot n).symm])
    rw [hpart]
    by_cases haP : a = Sum.inl P <;> by_cases hbP : b = Sum.inl P
    · simp only [S, haP, hbP, ↓reduceIte, Finset.singleton_union]
      rcases ha P haP with rfl | ⟨_, rfl⟩
      · rw [Finset.insert_comm]
        exact isPiece_insert hT (by simp) (rectGridGraph_adj_newTop_newBot n).symm
      · exact isPiece_insert hB (by simp) (rectGridGraph_adj_newTop_newBot n)
    · simp only [S, haP, hbP, ↓reduceIte, Finset.empty_union, Finset.singleton_union]
      exact (ha P haP).elim (fun h ↦ h ▸ hT) (fun ⟨hab, _⟩ ↦ absurd (hab.symm.trans haP) hbP)
    · simp only [S, haP, hbP, ↓reduceIte, Finset.empty_union, Finset.singleton_union]
      exact (hb P hbP).elim (fun h ↦ h ▸ hB) (fun ⟨hab, _⟩ ↦ absurd (hab.trans hbP) haP)
    · simp only [S, haP, hbP, ↓reduceIte, Finset.empty_union]
      exact isPiece_map_embedLeft (hD.isPiece_of_mem hP_parts)
  | inr i =>
    have hab : a = Sum.inr i ∨ b = Sum.inr i := by
      rw [hc] at hmem
      simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false, exists_false,
        or_false] at hmem
      exact hmem.imp Eq.symm Eq.symm
    let S : Finset (Sq (n + 1)) :=
      (if a = Sum.inr i then {newTop n} else ∅) ∪ (if b = Sum.inr i then {newBot n} else ∅)
    have hpart : (extendWith D a b).part x = S := ext_part_extendWith
      (fun u ↦ by simp [-embedLeft_apply, S, hc, mem_ite_singleton,
        embedLeft_ne_newTop, embedLeft_ne_newBot])
      (by simp [S, hc, mem_ite_singleton, newTop_ne_newBot])
      (by simp [S, hc, mem_ite_singleton, (newTop_ne_newBot n).symm])
    rw [hpart]
    by_cases hai : a = Sum.inr i <;> by_cases hbi : b = Sum.inr i
    · simp only [S, hai, hbi, ↓reduceIte, Finset.singleton_union]
      exact (isPiece_pair_iff (newTop_ne_newBot n)).mpr (rectGridGraph_adj_newTop_newBot n)
    · simp only [S, hai, hbi, ↓reduceIte, Finset.union_empty]; exact isPiece_singleton (newTop n)
    · simp only [S, hai, hbi, ↓reduceIte, Finset.empty_union]; exact isPiece_singleton (newBot n)
    · exact hab.elim (absurd · hai) (absurd · hbi)

private noncomputable def topLabel {n : ℕ} (D' : BoardPart (n + 1)) : Label n := by
  classical
  exact if (restrictSet (D'.part (newTop n))).Nonempty then
    Sum.inl (restrictSet (D'.part (newTop n))) else Sum.inr 0

private noncomputable def botLabel {n : ℕ} (D' : BoardPart (n + 1)) : Label n := by
  classical
  exact if (restrictSet (D'.part (newBot n))).Nonempty then
    Sum.inl (restrictSet (D'.part (newBot n)))
  else if D'.part (newTop n) = D'.part (newBot n) then Sum.inr 0 else Sum.inr 1

private lemma topLabel_extendWith {n : ℕ} (D : BoardPart n) {a b : Label n}
    (ha : ∀ P, a = Sum.inl P → P ∈ D.parts) (ha0 : ∀ i, a = Sum.inr i → i = 0) :
    topLabel (extendWith D a b) = a := by
  classical
  have hr := restrictSet_part_extendWith D a b (newTop n)
  rw [extendLabel_newTop] at hr; simp only [topLabel, hr]
  cases a with
  | inl P => have hP := ha P rfl; simp [hP, D.nonempty_of_mem_parts hP]
  | inr i => simp [ha0 i rfl]

private lemma botLabel_extendWith {n : ℕ} (D : BoardPart n) {a b : Label n}
    (hb : ∀ P, b = Sum.inl P → P ∈ D.parts) (hb0 : ∀ i, b = Sum.inr i → (i = 0 ↔ a = b)) :
    botLabel (extendWith D a b) = b := by
  classical
  have hr := restrictSet_part_extendWith D a b (newBot n)
  rw [extendLabel_newBot] at hr
  simp only [botLabel, hr, part_extendWith_eq_iff, extendLabel_newTop, extendLabel_newBot]
  cases b with
  | inl P => have hP := hb P rfl; simp [hP, D.nonempty_of_mem_parts hP]
  | inr i =>
    simp only [Finset.not_nonempty_empty, ↓reduceIte]
    have hiff := hb0 i rfl; fin_cases i <;> simp at hiff ⊢ <;> simp [hiff]

private lemma part_eq_of_restrictSet_eq {n : ℕ} (D' : BoardPart (n + 1)) {x y : Sq (n + 1)}
    (hne : (restrictSet (D'.part x)).Nonempty)
    (heq : restrictSet (D'.part x) = restrictSet (D'.part y)) : D'.part x = D'.part y := by
  rcases hne with ⟨u, hu⟩
  exact D'.eq_of_mem_parts (D'.part_mem.mpr (Finset.mem_univ x))
    (D'.part_mem.mpr (Finset.mem_univ y)) (mem_restrictSet.mp hu) (mem_restrictSet.mp (heq ▸ hu))

private lemma extendWith_restrictDiv_eq {n : ℕ} (D' : BoardPart (n + 1)) :
    extendWith (restrictDiv D') (topLabel D') (botLabel D') = D' := by
  apply finpartition_ext_part_eq_iff; intro x y; rw [part_extendWith_eq_iff]
  have hL : ∀ z : Sq (n + 1),
      extendLabel (restrictDiv D') (topLabel D') (botLabel D') z =
        if (restrictSet (D'.part z)).Nonempty then Sum.inl (restrictSet (D'.part z))
        else if D'.part (newTop n) = D'.part z then Sum.inr 0 else Sum.inr 1 := fun z ↦ by
    rcases eq_embedLeft_or_newTop_or_newBot z with ⟨u, rfl⟩ | rfl | rfl
    · have hne : (restrictSet (D'.part (embedLeft u))).Nonempty :=
        ⟨u, mem_restrictSet.mpr (D'.mem_part_self.mpr (Finset.mem_univ _))⟩
      rw [extendLabel_embedLeft, restrictDiv_part]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hne h).symm
    · rw [extendLabel_newTop]; simp [topLabel]
    · rw [extendLabel_newBot]; simp [botLabel]
  rw [hL x, hL y]
  by_cases hx : (restrictSet (D'.part x)).Nonempty <;>
    by_cases hy : (restrictSet (D'.part y)).Nonempty
  · simp only [hx, hy, ↓reduceIte, Sum.inl.injEq]
    exact ⟨part_eq_of_restrictSet_eq D' hx, fun h ↦ by rw [h]⟩
  · simp only [hx, hy, ↓reduceIte]; split_ifs <;> exact iff_of_false (by simp) (fun h ↦ hy (h ▸ hx))
  · simp only [hx, hy, ↓reduceIte]
    split_ifs <;> exact iff_of_false (by simp) (fun h ↦ hx (h.symm ▸ hy))
  · simp only [hx, hy, ↓reduceIte]
    split_ifs with htx hty hty
    · exact iff_of_true rfl (htx.symm.trans hty)
    · exact iff_of_false (by simp) (fun hxy ↦ hty (htx.trans hxy))
    · exact iff_of_false (by simp) (fun hxy ↦ htx (hty.trans hxy.symm))
    · refine iff_of_true rfl ?_
      have hbot : ∀ z, ¬ (restrictSet (D'.part z)).Nonempty →
          D'.part (newTop n) ≠ D'.part z → D'.part z = D'.part (newBot n) := fun z hz hnt ↦ by
        rcases eq_embedLeft_or_newTop_or_newBot z with ⟨u, rfl⟩ | rfl | rfl
        · exact absurd ⟨u, mem_restrictSet.mpr (D'.mem_part_self.mpr (Finset.mem_univ _))⟩ hz
        · exact absurd rfl hnt
        · rfl
      exact (hbot x hx htx).trans (hbot y hy hty).symm

private lemma restrictSet_part_eq_part_of_mem {n : ℕ} (D' : BoardPart (n + 1))
    {x : Sq (n + 1)} {u : Sq n} (hu : u ∈ restrictSet (D'.part x)) :
    restrictSet (D'.part x) = (restrictDiv D').part u :=
  ((restrictDiv D').part_eq_of_mem (mem_restrictDiv_parts.mpr
    ⟨⟨u, hu⟩, _, D'.part_mem.mpr (Finset.mem_univ x), rfl⟩) hu).symm

private lemma restrictSet_part_of_adj_unique {n : ℕ} {D' : BoardPart (n + 1)}
    (hD' : IsDivision (n + 1) D') {x y : Sq (n + 1)} {u : Sq n}
    (hadj : ∀ z, (rectGridGraph 2 (n + 1)).Adj x z → z = y ∨ z = embedLeft u)
    (hneq : ∀ v : Sq n, embedLeft v ≠ x)
    (hne : D'.part x ≠ D'.part y) (hx : (restrictSet (D'.part x)).Nonempty) :
    restrictSet (D'.part x) = (restrictDiv D').part u := by
  rcases hx with ⟨v, hv⟩
  rcases (isPiece_iff.mp (hD'.isPiece_part x)).preconnected
      ⟨x, D'.mem_part_self.mpr (Finset.mem_univ _)⟩
      ⟨embedLeft v, mem_restrictSet.mp hv⟩ with ⟨w⟩
  cases w with
  | nil => exact absurd rfl (hneq v)
  | @cons _ z _ hz _ =>
    rcases hadj z.1 hz with hzy | hzu
    · exfalso; have hy : y ∈ D'.part x := hzy ▸ z.2
      rw [D'.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)] at hy
      exact hne hy.symm
    · exact restrictSet_part_eq_part_of_mem D' (mem_restrictSet.mpr (hzu ▸ z.2))

private lemma rightTop_or_rightBot_mem_restrictSet {n : ℕ} (hn : 1 ≤ n)
    {P' : Finset (Sq (n + 1))} (hP' : IsPiece (n + 1) P')
    (htop : newTop n ∈ P') (hne : (restrictSet P').Nonempty) :
    rightTop hn ∈ restrictSet P' ∨ rightBot hn ∈ restrictSet P' := by
  rcases hne with ⟨y, hy⟩
  rcases (isPiece_iff.mp hP').preconnected ⟨newTop n, htop⟩
      ⟨embedLeft y, mem_restrictSet.mp hy⟩ with ⟨w⟩
  rcases first_return_of_walk hn w (by simp) y.2.isLt with ⟨u, _, hu, _⟩
  rcases hu with h | h <;> [exact Or.inl (h ▸ u.2); exact Or.inr (h ▸ u.2)]

end PartitionExtension

section StepBijections

private abbrev StepSum (k n : ℕ) :=
  {D // D ∈ divisions (k - 2) n} ⊕
  ({D // D ∈ divisions (k - 1) n} × Fin 3) ⊕
  {D // D ∈ togetherDivisions k n} ⊕
  ({D // D ∈ sepDivisions k n} × Fin 3)

private noncomputable def stepLabels {k n : ℕ} (hn : 1 ≤ n) :
    StepSum k n → BoardPart n × Label n × Label n
  | Sum.inl ⟨D, _⟩ => (D, Sum.inr 0, Sum.inr 1)
  | Sum.inr (Sum.inl (⟨D, _⟩, 0)) => (D, Sum.inr 0, Sum.inr 0)
  | Sum.inr (Sum.inl (⟨D, _⟩, 1)) => (D, Sum.inl (D.part (rightTop hn)), Sum.inr 1)
  | Sum.inr (Sum.inl (⟨D, _⟩, 2)) => (D, Sum.inr 0, Sum.inl (D.part (rightBot hn)))
  | Sum.inr (Sum.inr (Sum.inl ⟨D, _⟩)) =>
    (D, Sum.inl (D.part (rightTop hn)), Sum.inl (D.part (rightTop hn)))
  | Sum.inr (Sum.inr (Sum.inr (⟨D, _⟩, 0))) =>
    (D, Sum.inl (D.part (rightTop hn)), Sum.inl (D.part (rightTop hn)))
  | Sum.inr (Sum.inr (Sum.inr (⟨D, _⟩, 1))) =>
    (D, Sum.inl (D.part (rightBot hn)), Sum.inl (D.part (rightBot hn)))
  | Sum.inr (Sum.inr (Sum.inr (⟨D, _⟩, 2))) =>
    (D, Sum.inl (D.part (rightTop hn)), Sum.inl (D.part (rightBot hn)))

private lemma stepLabels_isDivision {k n : ℕ} (hn : 1 ≤ n) (x : StepSum k n) :
    IsDivision (n + 1)
      (extendWith (stepLabels hn x).1 (stepLabels hn x).2.1 (stepLabels hn x).2.2) := by
  rcases x with ⟨D, hD⟩ | (⟨⟨D, hD⟩, i⟩ | (⟨D, hD⟩ | ⟨⟨D, hD⟩, i⟩))
  all_goals try fin_cases i
  all_goals dsimp only [stepLabels]
  all_goals first
    | have hdiv := (mem_divisions.mp hD).1
    | have hdiv := (mem_divisions.mp (mem_togetherDivisions.mp hD).1).1
    | have hdiv := (mem_divisions.mp (mem_sepDivisions.mp hD).1).1
  all_goals apply isDivision_extendWith hn hdiv <;> (intro P h; cases h)
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩

private lemma stepLabels_card {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (x : StepSum k n) :
    (extendWith (stepLabels hn x).1 (stepLabels hn x).2.1 (stepLabels hn x).2.2).parts.card =
      k := by
  have hadd : (extendWith (stepLabels hn x).1 (stepLabels hn x).2.1
      (stepLabels hn x).2.2).parts.card =
      (stepLabels hn x).1.parts.card + labelAdded (stepLabels hn x).2.1 (stepLabels hn x).2.2 := by
    apply card_parts_extendWith_eq
    all_goals rcases x with ⟨D, _⟩ | (⟨⟨D, _⟩, i⟩ | (⟨D, _⟩ | ⟨⟨D, _⟩, i⟩))
    all_goals try fin_cases i
    all_goals dsimp only [stepLabels]; intro P h; cases h
    all_goals exact D.part_mem.mpr (Finset.mem_univ _)
  rw [hadd]
  rcases x with ⟨D, hD⟩ | (⟨⟨D, hD⟩, i⟩ | (⟨D, hD⟩ | ⟨⟨D, hD⟩, i⟩))
  all_goals try fin_cases i
  all_goals dsimp only [stepLabels]
  all_goals first
    | have hcard := (mem_divisions.mp hD).2
    | have hcard := (mem_divisions.mp (mem_togetherDivisions.mp hD).1).2
    | have hcard := (mem_divisions.mp (mem_sepDivisions.mp hD).1).2
  all_goals simp only [labelAdded, Fin.isValue, zero_ne_one, ↓reduceIte]; omega

private noncomputable def divisionStepInv {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (x : StepSum k n) : {D' // D' ∈ divisions k (n + 1)} :=
  ⟨extendWith (stepLabels hn x).1 (stepLabels hn x).2.1 (stepLabels hn x).2.2,
    mem_divisions.mpr ⟨stepLabels_isDivision hn x, stepLabels_card hn hk x⟩⟩

private lemma labels_divisionStepInv {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (x : StepSum k n) :
    topLabel (divisionStepInv hn hk x).1 = (stepLabels hn x).2.1 ∧
      botLabel (divisionStepInv hn hk x).1 = (stepLabels hn x).2.2 := by
  constructor
  · rcases x with ⟨D, _⟩ | (⟨⟨D, _⟩, i⟩ | (⟨D, _⟩ | ⟨⟨D, _⟩, i⟩))
    all_goals try fin_cases i
    all_goals dsimp only [divisionStepInv, stepLabels]; apply topLabel_extendWith
    all_goals intro _ h; cases h
    all_goals first | exact D.part_mem.mpr (Finset.mem_univ _) | rfl
  · rcases x with ⟨D, _⟩ | (⟨⟨D, _⟩, i⟩ | (⟨D, _⟩ | ⟨⟨D, _⟩, i⟩))
    all_goals try fin_cases i
    all_goals dsimp only [divisionStepInv, stepLabels]; apply botLabel_extendWith
    all_goals intro _ h; cases h
    all_goals first | exact D.part_mem.mpr (Finset.mem_univ _) | simp

private lemma divisionStepInv_injective {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Function.Injective (divisionStepInv (k := k) (n := n) hn hk) := by
  intro x y hxy
  have hval : (divisionStepInv hn hk x).1 = (divisionStepInv hn hk y).1 := congrArg Subtype.val hxy
  have hD : (stepLabels hn x).1 = (stepLabels hn y).1 := by
    simpa only [divisionStepInv, restrictDiv_extendWith] using congrArg restrictDiv hval
  have ha : (stepLabels hn x).2.1 = (stepLabels hn y).2.1 := by
    rw [← (labels_divisionStepInv hn hk x).1, ← (labels_divisionStepInv hn hk y).1, hval]
  have hb : (stepLabels hn x).2.2 = (stepLabels hn y).2.2 := by
    rw [← (labels_divisionStepInv hn hk x).2, ← (labels_divisionStepInv hn hk y).2, hval]
  rcases x with ⟨Dx, hDx⟩ | (⟨⟨Dx, hDx⟩, ix⟩ | (⟨Dx, hDx⟩ | ⟨⟨Dx, hDx⟩, ix⟩)) <;>
    rcases y with ⟨Dy, hDy⟩ | (⟨⟨Dy, hDy⟩, iy⟩ | (⟨Dy, hDy⟩ | ⟨⟨Dy, hDy⟩, iy⟩))
  all_goals try fin_cases ix
  all_goals try fin_cases iy
  all_goals dsimp only [stepLabels] at hD ha hb
  all_goals subst hD
  all_goals try rfl
  all_goals try (refine absurd ha ?_; simp; done)
  all_goals try (refine absurd hb ?_; simp; done)
  all_goals try (
    exact absurd (mem_togetherDivisions.mp hDx).2 (mem_sepDivisions.mp hDy).2.not_isTogether)
  all_goals try (
    exact absurd (mem_togetherDivisions.mp hDy).2 (mem_sepDivisions.mp hDx).2.not_isTogether)
  all_goals
    have hne := (isSeparated_iff hn).mp (mem_sepDivisions.mp hDx).2
    first | exact absurd (Sum.inl.inj ha) hne | exact absurd (Sum.inl.inj ha).symm hne
          | exact absurd (Sum.inl.inj hb) hne | exact absurd (Sum.inl.inj hb).symm hne

private lemma divisionStepInv_surjective {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Function.Surjective (divisionStepInv (k := k) (n := n) hn hk) := by
  rintro ⟨D', hD'⟩
  let D := restrictDiv D'
  rcases mem_divisions.mp hD' with ⟨hdiv', hcard'⟩
  have hdiv : IsDivision n D := isDivision_restrictDiv hn hdiv'
  have hcard_eq : D'.parts.card = D.parts.card + labelAdded (topLabel D') (botLabel D') := by
    conv_lhs => rw [← extendWith_restrictDiv_eq D']
    refine card_parts_extendWith_eq D (topLabel D') (botLabel D') (fun P hP ↦ ?_) (fun P hP ↦ ?_)
    · by_cases htop : (restrictSet (D'.part (newTop n))).Nonempty
      · simp only [topLabel, htop, ↓reduceIte, Sum.inl.injEq] at hP
        exact mem_restrictDiv_parts.mpr ⟨hP ▸ htop, _, D'.part_mem.mpr (Finset.mem_univ _), hP⟩
      · simp only [topLabel, htop, ↓reduceIte, reduceCtorEq] at hP
    · by_cases hbot : (restrictSet (D'.part (newBot n))).Nonempty
      · simp only [botLabel, hbot, ↓reduceIte, Sum.inl.injEq] at hP
        exact mem_restrictDiv_parts.mpr ⟨hP ▸ hbot, _, D'.part_mem.mpr (Finset.mem_univ _), hP⟩
      · simp only [botLabel, hbot, ↓reduceIte] at hP; split_ifs at hP
  have hit : ∀ x, (stepLabels hn x).1 = D → topLabel D' = (stepLabels hn x).2.1 →
      botLabel D' = (stepLabels hn x).2.2 → ∃ x, divisionStepInv hn hk x = ⟨D', hD'⟩ :=
    fun x h1 h2 h3 ↦ ⟨x, Subtype.ext <| by
      change extendWith (stepLabels hn x).1 (stepLabels hn x).2.1 (stepLabels hn x).2.2 = D'
      rw [h1, ← h2, ← h3, extendWith_restrictDiv_eq]⟩
  have hteq_of :=
    restrictSet_part_of_adj_unique hdiv' (fun _ ↦ adj_newTop_imp hn) embedLeft_ne_newTop
  have hbeq_of := fun hne : D'.part (newTop n) ≠ D'.part (newBot n) ↦
    restrictSet_part_of_adj_unique hdiv' (fun _ ↦ adj_newBot_imp hn) embedLeft_ne_newBot hne.symm
  by_cases htop : (restrictSet (D'.part (newTop n))).Nonempty <;>
    by_cases hbot : (restrictSet (D'.part (newBot n))).Nonempty
  · have htl : topLabel D' = Sum.inl (restrictSet (D'.part (newTop n))) := by simp [topLabel, htop]
    have hbl : botLabel D' = Sum.inl (restrictSet (D'.part (newBot n))) := by simp [botLabel, hbot]
    have hD_div : D ∈ divisions k n := mem_divisions.mpr
      ⟨hdiv, by rw [htl, hbl] at hcard_eq; simp only [labelAdded] at hcard_eq; omega⟩
    by_cases hsame : D'.part (newTop n) = D'.part (newBot n)
    · have hrt_or := rightTop_or_rightBot_mem_restrictSet hn
        (hdiv'.isPiece_part (newTop n)) (D'.mem_part_self.mpr (Finset.mem_univ _)) htop
      by_cases hT : IsTogether D
      · have hreq : restrictSet (D'.part (newTop n)) = D.part (rightTop hn) :=
          hrt_or.elim (restrictSet_part_eq_part_of_mem D')
            (fun h ↦ (restrictSet_part_eq_part_of_mem D' h).trans ((isTogether_iff hn).mp hT).symm)
        exact hit (Sum.inr (Sum.inr (Sum.inl ⟨D, mem_togetherDivisions.mpr ⟨hD_div, hT⟩⟩))) rfl
          (htl.trans (congrArg Sum.inl hreq)) (hbl.trans (congrArg Sum.inl (hsame ▸ hreq)))
      · have hS := (isSeparated_iff_not_isTogether hn).mpr hT
        rcases hrt_or with h | h
        · have hreq := restrictSet_part_eq_part_of_mem D' h
          exact hit (Sum.inr (Sum.inr (Sum.inr (⟨D, mem_sepDivisions.mpr ⟨hD_div, hS⟩⟩, 0)))) rfl
            (htl.trans (congrArg Sum.inl hreq)) (hbl.trans (congrArg Sum.inl (hsame ▸ hreq)))
        · have hreq := restrictSet_part_eq_part_of_mem D' h
          exact hit (Sum.inr (Sum.inr (Sum.inr (⟨D, mem_sepDivisions.mpr ⟨hD_div, hS⟩⟩, 1)))) rfl
            (htl.trans (congrArg Sum.inl hreq)) (hbl.trans (congrArg Sum.inl (hsame ▸ hreq)))
    · have hteq := hteq_of hsame htop; have hbeq := hbeq_of hsame hbot
      have hS : IsSeparated D := (isSeparated_iff hn).mpr fun hpart ↦
        hsame (part_eq_of_restrictSet_eq D' htop (hteq.trans (hpart.trans hbeq.symm)))
      exact hit (Sum.inr (Sum.inr (Sum.inr (⟨D, mem_sepDivisions.mpr ⟨hD_div, hS⟩⟩, 2)))) rfl
        (htl.trans (congrArg Sum.inl hteq)) (hbl.trans (congrArg Sum.inl hbeq))
  · have hsame : D'.part (newTop n) ≠ D'.part (newBot n) := fun h ↦ hbot (h ▸ htop)
    have htl : topLabel D' = Sum.inl (D.part (rightTop hn)) := by
      rw [topLabel, ite_eq_left_iff.mpr (fun h ↦ absurd htop h), hteq_of hsame htop]
    have hbl : botLabel D' = Sum.inr 1 := by simp [botLabel, hbot, hsame]
    have hD_card : D.parts.card = k - 1 := by
      rw [htl, hbl] at hcard_eq; simp only [labelAdded] at hcard_eq; omega
    exact hit (Sum.inr (Sum.inl (⟨D, mem_divisions.mpr ⟨hdiv, hD_card⟩⟩, 1))) rfl htl hbl
  · have hsame : D'.part (newTop n) ≠ D'.part (newBot n) := fun h ↦ htop (h.symm ▸ hbot)
    have htl : topLabel D' = Sum.inr 0 := by simp [topLabel, htop]
    have hbl : botLabel D' = Sum.inl (D.part (rightBot hn)) := by
      rw [botLabel, ite_eq_left_iff.mpr (fun h ↦ absurd hbot h), hbeq_of hsame hbot]
    have hD_card : D.parts.card = k - 1 := by
      rw [htl, hbl] at hcard_eq; simp only [labelAdded] at hcard_eq; omega
    exact hit (Sum.inr (Sum.inl (⟨D, mem_divisions.mpr ⟨hdiv, hD_card⟩⟩, 2))) rfl htl hbl
  · have htl : topLabel D' = Sum.inr 0 := by simp [topLabel, htop]
    by_cases hsame : D'.part (newTop n) = D'.part (newBot n)
    · have hbl : botLabel D' = Sum.inr 0 := by simp [botLabel, hbot, hsame]
      have hD_card : D.parts.card = k - 1 := by
        rw [htl, hbl] at hcard_eq; simp only [labelAdded, ↓reduceIte] at hcard_eq; omega
      exact hit (Sum.inr (Sum.inl (⟨D, mem_divisions.mpr ⟨hdiv, hD_card⟩⟩, 0))) rfl htl hbl
    · have hbl : botLabel D' = Sum.inr 1 := by simp [botLabel, hbot, hsame]
      have hD_card : D.parts.card = k - 2 := by
        rw [htl, hbl] at hcard_eq
        simp only [labelAdded, Fin.isValue, zero_ne_one, ↓reduceIte] at hcard_eq; omega
      exact hit (Sum.inl ⟨D, mem_divisions.mpr ⟨hdiv, hD_card⟩⟩) rfl htl hbl

/-- Explicit bijection decomposing $\mathcal{D}_k(n + 1)$ into extensions of
$\mathcal{D}_{k-2}(n)$, $\mathcal{D}_{k-1}(n)$ (three ways), $\mathcal{T}_k(n)$ (one way), and
$\mathcal{S}_k(n)$ (three ways), for $n \ge 1$ and $k \ge 2$. -/
noncomputable def divisionStepEquiv {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    {D' // D' ∈ divisions k (n + 1)} ≃
      {D // D ∈ divisions (k - 2) n} ⊕
      ({D // D ∈ divisions (k - 1) n} × Fin 3) ⊕
      {D // D ∈ togetherDivisions k n} ⊕
      ({D // D ∈ sepDivisions k n} × Fin 3) :=
  (Equiv.ofBijective (divisionStepInv hn hk)
    ⟨divisionStepInv_injective hn hk, divisionStepInv_surjective hn hk⟩).symm

private abbrev SepStepSum (k n : ℕ) :=
  {D // D ∈ divisions (k - 2) n} ⊕
  ({D // D ∈ divisions (k - 1) n} × Fin 2) ⊕
  {D // D ∈ sepDivisions k n}

private def sepEmbed {k n : ℕ} : SepStepSum k n → StepSum k n
  | Sum.inl d => Sum.inl d
  | Sum.inr (Sum.inl (d, 0)) => Sum.inr (Sum.inl (d, 1))
  | Sum.inr (Sum.inl (d, 1)) => Sum.inr (Sum.inl (d, 2))
  | Sum.inr (Sum.inr d) => Sum.inr (Sum.inr (Sum.inr (d, 2)))

private noncomputable def sepDivisionStepInv {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (x : SepStepSum k n) : {D' // D' ∈ sepDivisions k (n + 1)} :=
  ⟨(divisionStepInv hn hk (sepEmbed x)).1, mem_sepDivisions.mpr
    ⟨(divisionStepInv hn hk (sepEmbed x)).2, by
      rcases x with d | (⟨d, i⟩ | d)
      all_goals try fin_cases i
      all_goals dsimp only [divisionStepInv, sepEmbed, stepLabels]
      all_goals rw [isSeparated_extendWith_iff]
      all_goals first
        | (simp; done)
        | simpa using (isSeparated_iff hn).mp (mem_sepDivisions.mp d.2).2⟩⟩

private lemma sepDivisionStepInv_bijective {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Function.Bijective (sepDivisionStepInv (k := k) (n := n) hn hk) := by
  constructor
  · intro x y hxy
    have hval : (sepDivisionStepInv hn hk x).1 = (sepDivisionStepInv hn hk y).1 :=
      congrArg Subtype.val hxy
    have h := divisionStepInv_injective hn hk (Subtype.ext hval)
    rcases x with d₁ | (⟨d₁, i₁⟩ | d₁) <;> rcases y with d₂ | (⟨d₂, i₂⟩ | d₂)
    all_goals try fin_cases i₁
    all_goals try fin_cases i₂
    all_goals simp [sepEmbed] at h
    all_goals simp [h]
  · rintro ⟨D', hD'⟩
    rcases mem_sepDivisions.mp hD' with ⟨hdiv', hsep'⟩
    rcases divisionStepInv_surjective hn hk ⟨D', hdiv'⟩ with ⟨x, hx⟩
    have hval : (divisionStepInv hn hk x).1 = D' := congrArg Subtype.val hx
    rw [← hval] at hsep'
    rcases x with d | (⟨d, i⟩ | (d | ⟨d, i⟩))
    all_goals try fin_cases i
    all_goals first
      | (exfalso; simp [divisionStepInv, stepLabels, isSeparated_extendWith_iff] at hsep'; done)
      | exact ⟨Sum.inl d, Subtype.ext hval⟩
      | exact ⟨Sum.inr (Sum.inl (d, 0)), Subtype.ext hval⟩
      | exact ⟨Sum.inr (Sum.inl (d, 1)), Subtype.ext hval⟩
      | exact ⟨Sum.inr (Sum.inr d), Subtype.ext hval⟩

/-- Explicit bijection decomposing $\mathcal{S}_k(n + 1)$ into the separated extensions of
$\mathcal{D}_{k-2}(n)$ (one way), $\mathcal{D}_{k-1}(n)$ (two ways), and $\mathcal{S}_k(n)$
(one way), for $n \ge 1$ and $k \ge 2$. -/
noncomputable def sepDivisionStepEquiv {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    {D' // D' ∈ sepDivisions k (n + 1)} ≃
      {D // D ∈ divisions (k - 2) n} ⊕
      ({D // D ∈ divisions (k - 1) n} × Fin 2) ⊕
      {D // D ∈ sepDivisions k n} :=
  (Equiv.ofBijective (sepDivisionStepInv hn hk) (sepDivisionStepInv_bijective hn hk)).symm

end StepBijections

section RecursionsAndTwoPieceFormulas

/-- Intermediate split recursion for $d_k(n + 1)$ in terms of $t_k(n)$ and $s_k(n)$:
$d_k(n + 1) = d_{k-2}(n) + 3 d_{k-1}(n) + t_k(n) + 3 s_k(n)$ for $n \ge 1$ and $k \ge 2$. -/
theorem divisionCount_succ_split {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    divisionCount k (n + 1) =
      divisionCount (k - 2) n + 3 * divisionCount (k - 1) n +
      togetherDivisionCount k n + 3 * sepDivisionCount k n := by
  classical
  have h := Fintype.card_congr (divisionStepEquiv hn hk)
  simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [divisionCount_def, divisionCount_def, divisionCount_def,
    togetherDivisionCount_def, sepDivisionCount_def]; omega

/-- Primary recursion for the number of divisions of a $2 \times n$ board into $k$ pieces:
$d_k(n + 1) = d_{k-2}(n) + 3 d_{k-1}(n) + d_k(n) + 2 s_k(n)$ for $n \ge 1$ and $k \ge 2$. -/
theorem divisionCount_succ {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    divisionCount k (n + 1) =
      divisionCount (k - 2) n + 3 * divisionCount (k - 1) n +
      divisionCount k n + 2 * sepDivisionCount k n := by
  have hsplit := divisionCount_succ_split (k := k) hn hk
  have htot := divisionCount_eq_sep_add_together (k := k) hn; omega

/-- Recursion for the number of separated divisions of a $2 \times n$ board into $k$ pieces:
$s_k(n + 1) = d_{k-2}(n) + 2 d_{k-1}(n) + s_k(n)$ for $n \ge 1$ and $k \ge 2$. -/
theorem sepDivisionCount_succ {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    sepDivisionCount k (n + 1) =
      divisionCount (k - 2) n + 2 * divisionCount (k - 1) n + sepDivisionCount k n := by
  classical
  have h := Fintype.card_congr (sepDivisionStepEquiv hn hk)
  simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [sepDivisionCount_def, divisionCount_def, divisionCount_def, sepDivisionCount_def]; omega

/-- Closed form for separated $2$-piece divisions: $s_2(n) = 2n - 1$ for all $n \ge 1$. -/
theorem sepDivisionCount_two {n : ℕ} (hn : 1 ≤ n) : sepDivisionCount 2 n = 2 * n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact sepDivisionCount_two_one
  | succ m hm ih =>
    rw [sepDivisionCount_succ hm le_rfl, divisionCount_zero hm, divisionCount_one hm, ih]; omega

/-- Durham–Richmond closed form for $2$-piece divisions: $d_2(n) = 2n^2 - n$ for all $n \ge 1$. -/
theorem divisionCount_two {n : ℕ} (hn : 1 ≤ n) : divisionCount 2 n = 2 * n ^ 2 - n := by
  induction n, hn using Nat.le_induction with
  | base => exact divisionCount_two_one
  | succ m hm ih =>
    rw [divisionCount_succ hm le_rfl, divisionCount_zero hm, divisionCount_one hm, ih,
      sepDivisionCount_two hm]
    have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    have hm_le : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_self m
    rw [hsq]; omega

end RecursionsAndTwoPieceFormulas

end Papers.arxiv_2106_14755
