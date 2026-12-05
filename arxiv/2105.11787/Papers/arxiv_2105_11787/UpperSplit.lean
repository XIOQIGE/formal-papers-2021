module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songpon Sriwongsa and Pawaton Kaemawichanurat, "Quasi-strongly regular graphs of grade three with
diameter two", arXiv:2105.11787 (v1), https://arxiv.org/abs/2105.11787. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_11787.Defs

import Papers.arxiv_2105_11787.UpperBound

/-!
# Split-Neighbor `G₂` Identification (``, ``) (`arXiv:2105.11787v1`)

Formalizes Lemma 4 (``: `sqsrGradeThree_twelve_adj_Z_nonempty`) and Lemma 3 (``:
`sqsrGradeThree_twelve_iso_sqsrG2_of_split`) from Subsection 3.1 (``) of Sriwongsa and
Kaemawichanurat (*Quasi-strongly regular graphs of grade three with diameter two*,
`SQSR.tex`).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_adj_Z_nonempty`: every vertex outside `{x, y, x₁,
  y₁} ∪ Z` is
  adjacent to at least one vertex in `Z` (for `n = 12`).
- `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_iso_sqsrG2_of_split`: existence of a
  split-neighbor vertex in
  `Z` implies `Nonempty (G ≃g sqsrG2)`.

## Source correspondence

From `SQSR.tex` (Subsection 3.1, ``):
- Lemma 4 (``): `sqsrGradeThree_twelve_adj_Z_nonempty`.
- Lemma 3 (``): `sqsrGradeThree_twelve_iso_sqsrG2_of_split`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section UpperSplit

private lemma nodup_of_perm12 {V : Type*} {l₁ l₂ : List V}
    (hnd : l₁.Nodup) (hp : l₁.Perm l₂) : l₂.Nodup :=
  hp.nodup_iff.mp hnd

private lemma list_nodup_get_ne {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : Fin l.length} (hij : i ≠ j) : l.get i ≠ l.get j :=
  fun heq ↦ hij ((List.nodup_iff_injective_get.mp hnd) heq)

private lemma nodup12_ne {V : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : V}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11].Nodup)
    {i j : Fin 12} (hij : i ≠ j) :
    (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] i) ≠
      (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] j) := by
  intro heq
  apply list_nodup_get_ne hnd (show (⟨i.1, i.2⟩ : Fin 12) ≠ ⟨j.1, j.2⟩ from hij)
  fin_cases i <;> fin_cases j <;> exact heq

private lemma set_swap_1_3 {V : Type*} [DecidableEq V] {a b c d : V} :
    ({a, b, c, d} : Finset V) = {a, d, c, b} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inr (Or.inr h)),
      Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h)],
    by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inr (Or.inr h)),
      Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h)]⟩

private lemma set_swap_1_2 {V : Type*} [DecidableEq V] {a b c d : V} :
    ({a, b, c, d} : Finset V) = {a, c, b, d} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))],
    by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]⟩

private lemma set_swap_2_3 {V : Type*} [DecidableEq V] {a b c d : V} :
    ({a, b, c, d} : Finset V) = {a, b, d, c} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inl h),
      Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))],
    by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inl h),
      Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]⟩

private lemma nodup_perm_swap46 {V : Type*} {x y x1 y1 u1 u2 u3 b1 b2 b3 b4 b5 : V}
    (hnd : [x, y, x1, y1, u1, u2, u3, b1, b2, b3, b4, b5].Nodup) :
    [x, y, x1, y1, u3, u2, u1, b1, b2, b3, b4, b5].Nodup := by
  refine nodup_of_perm12 hnd ?_
  refine List.Perm.cons x (List.Perm.cons y (List.Perm.cons x1 (List.Perm.cons y1 ?_)))
  exact ((List.Perm.swap u2 u1 _).trans (List.Perm.cons u2 (List.Perm.swap u3 u1 _))).trans
    (List.Perm.swap u3 u2 _)

private lemma nodup_perm_swap45 {V : Type*} {x y x1 y1 z1 z2 z3 a1 a2 a3 a4 a5 : V}
    (hnd : [x, y, x1, y1, z1, z2, z3, a1, a2, a3, a4, a5].Nodup) :
    [x, y, x1, y1, z2, z1, z3, a1, a2, a3, a4, a5].Nodup := by
  refine nodup_of_perm12 hnd ?_
  refine List.Perm.cons x (List.Perm.cons y (List.Perm.cons x1 (List.Perm.cons y1 ?_)))
  exact List.Perm.swap z2 z1 _

private lemma nodup_perm_swap56 {V : Type*} {x y x1 y1 z1 z2 z3 a1 a2 a3 a4 a5 : V}
    (hnd : [x, y, x1, y1, z1, z2, z3, a1, a2, a3, a4, a5].Nodup) :
    [x, y, x1, y1, z1, z3, z2, a1, a2, a3, a4, a5].Nodup := by
  refine nodup_of_perm12 hnd ?_
  refine List.Perm.cons x (List.Perm.cons y (List.Perm.cons x1 (List.Perm.cons y1
    (List.Perm.cons z1 ?_))))
  exact List.Perm.swap z3 z2 _

private lemma nodup_perm_swap78 {V : Type*} {x y x1 y1 u1 u2 u3 b1 b2 a3 a4 a5 : V}
    (hnd : [x, y, x1, y1, u1, u2, u3, b1, b2, a3, a4, a5].Nodup) :
    [x, y, x1, y1, u1, u2, u3, b2, b1, a3, a4, a5].Nodup := by
  refine nodup_of_perm12 hnd ?_
  refine List.Perm.cons x (List.Perm.cons y (List.Perm.cons x1 (List.Perm.cons y1
    (List.Perm.cons u1 (List.Perm.cons u2 (List.Perm.cons u3 ?_))))))
  exact List.Perm.swap b2 b1 _

private lemma nodup_perm_swap1011 {V : Type*} {x y x1 y1 u1 u2 u3 b1 b2 a3 b4 b5 : V}
    (hnd : [x, y, x1, y1, u1, u2, u3, b1, b2, a3, b4, b5].Nodup) :
    [x, y, x1, y1, u1, u2, u3, b1, b2, a3, b5, b4].Nodup := by
  refine nodup_of_perm12 hnd ?_
  refine List.Perm.cons x (List.Perm.cons y (List.Perm.cons x1 (List.Perm.cons y1
    (List.Perm.cons u1 (List.Perm.cons u2 (List.Perm.cons u3
    (List.Perm.cons b1 (List.Perm.cons b2 (List.Perm.cons a3 ?_)))))))))
  exact List.Perm.swap b5 b4 _

variable {V : Type*} [Fintype V]

private lemma split_nadj_of_nmem {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : V} {S : Finset V} (hEq : G.neighborFinset p = S) (hq : q ∉ S) : ¬ G.Adj q p := by
  intro hadj
  classical
  have hmem : q ∈ G.neighborFinset p := (mem_neighborFinset G p q).mpr hadj.symm
  rw [hEq] at hmem
  exact hq hmem

private lemma nodup12_univ [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : V}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11].Nodup) :
    Finset.univ = ({v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11} : Finset V) := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [hG.isQSRWith.card_eq]
  have hlen : ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] : List V).length = 12 := rfl
  rw [← List.toFinset_card_of_nodup hnd] at hlen
  simpa [List.toFinset_cons] using hlen

private lemma neighbor_eq_four_of_adj [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4)) {p q0 q1 q2 q3 : V}
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h03 : q0 ≠ q3)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hq0 : G.Adj p q0) (hq1 : G.Adj p q1) (hq2 : G.Adj p q2) (hq3 : G.Adj p q3) :
    G.neighborFinset p = {q0, q1, q2, q3} := by
  have hsub : ({q0, q1, q2, q3} : Finset V) ⊆ G.neighborFinset p := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h <;> rw [h]
    exacts [(mem_neighborFinset G p q0).mpr hq0, (mem_neighborFinset G p q1).mpr hq1,
      (mem_neighborFinset G p q2).mpr hq2, (mem_neighborFinset G p q3).mpr hq3]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [hG.isQSRWith.card_neighborFinset_eq p,
    Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma adj_of_neighborFinset_subset_four [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4)) {p q0 q1 q2 q3 : V}
    (hsub : G.neighborFinset p ⊆ {q0, q1, q2, q3}) : G.Adj p q3 := by
  by_contra hnq3
  have hsub3 : G.neighborFinset p ⊆ {q0, q1, q2} := by
    intro w hw
    have hw4 := hsub hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw4 ⊢
    rcases hw4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [h] at hw; exact (hnq3 ((mem_neighborFinset G p q3).mp hw)).elim
  have hle3 := (Finset.card_le_card hsub3).trans Finset.card_le_three
  rw [hG.isQSRWith.card_neighborFinset_eq p] at hle3
  omega

private lemma twelve_iso_from_all_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 w1 u2 w3 b1 b2 b3 b4 b5 : V}
    (hnd2 : [x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5].Nodup)
    (hxx1 : G.Adj x x1) (hxw1 : G.Adj x w1) (hxu2 : G.Adj x u2) (hxw3 : G.Adj x w3)
    (hyy1 : G.Adj y y1) (hyw1 : G.Adj y w1) (hyu2 : G.Adj y u2) (hyw3 : G.Adj y w3)
    (hx1y1 : G.Adj x1 y1) (hb1x1 : G.Adj x1 b1) (hb2x1 : G.Adj x1 b2)
    (hb4y1 : G.Adj y1 b4) (hb5y1 : G.Adj y1 b5)
    (hu2b2 : G.Adj u2 b2) (hu2b4 : G.Adj u2 b4)
    (hb5b2 : G.Adj b5 b2) (hb1b4 : G.Adj b1 b4)
    (hb3w1 : G.Adj b3 w1) (hb3w3 : G.Adj b3 w3) (hb1w1 : G.Adj b1 w1) (hb5w3 : G.Adj b5 w3)
    (hb2b3 : G.Adj b2 b3) (hb4b3 : G.Adj b4 b3) (hb1b5 : G.Adj b1 b5) :
    Nonempty (G ≃g sqsrG2) := by
  classical
  have hV_univ := nodup12_univ hG hnd2
  have hne2 : ∀ {i j : Fin 12}, i ≠ j →
      (![x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5] i) ≠
      (![x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5] j) := fun hij ↦ nodup12_ne hnd2 hij
  let f : Fin 12 → V := ![x, y, x1, w1, u2, w3, y1, b1, b2, b3, b4, b5]
  have hf_inj : Function.Injective f := by
    let p : Fin 12 → Fin 12 := ![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]
    have hp_inj : Function.Injective p := by decide
    have hmap_idx : ∀ k : Fin 12,
        f k = ![x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5] (p k) := by
      intro k; fin_cases k <;> rfl
    intro i j hij
    by_contra hne_ij
    rw [hmap_idx i, hmap_idx j] at hij
    exact hne2 (fun hp_eq ↦ hne_ij (hp_inj hp_eq)) hij
  have hf_surj : Function.Surjective f := by
    intro v
    have hv : v ∈ ({x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5} : Finset V) :=
      hV_univ ▸ Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨6, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩,
      ⟨5, h.symm⟩, ⟨7, h.symm⟩, ⟨8, h.symm⟩, ⟨9, h.symm⟩, ⟨10, h.symm⟩, ⟨11, h.symm⟩]
  let e : Fin 12 ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hmap : ∀ i j : Fin 12, sqsrG2.Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      try exact absurd hij (sqsrG2_not_adj_of_decide rfl)
    all_goals dsimp [f]
    all_goals first
      | exact hxx1 | exact hxx1.symm | exact hxw1 | exact hxw1.symm
      | exact hxu2 | exact hxu2.symm | exact hxw3 | exact hxw3.symm
      | exact hyw1 | exact hyw1.symm | exact hyu2 | exact hyu2.symm
      | exact hyw3 | exact hyw3.symm | exact hyy1 | exact hyy1.symm
      | exact hx1y1 | exact hx1y1.symm | exact hb1x1.symm | exact hb1x1
      | exact hb2x1.symm | exact hb2x1 | exact hb1w1.symm | exact hb1w1
      | exact hb3w1.symm | exact hb3w1 | exact hu2b2 | exact hu2b2.symm
      | exact hu2b4 | exact hu2b4.symm | exact hb3w3.symm | exact hb3w3
      | exact hb5w3.symm | exact hb5w3 | exact hb4y1.symm | exact hb4y1
      | exact hb5y1.symm | exact hb5y1 | exact hb1b4 | exact hb1b4.symm
      | exact hb1b5 | exact hb1b5.symm | exact hb5b2.symm | exact hb5b2
      | exact hb2b3 | exact hb2b3.symm | exact hb4b3.symm | exact hb4b3
  have hmap_iff : ∀ i j : Fin 12, sqsrG2.Adj i j ↔ G.Adj (f i) (f j) := by
    intro i j
    refine ⟨hmap i j, fun hadj ↦ ?_⟩
    by_contra hna
    have hsub_nbr : Finset.image f (sqsrG2.neighborFinset i) ⊆ G.neighborFinset (f i) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
      exact (mem_neighborFinset G (f i) (f r)).mpr
        (hmap i r ((mem_neighborFinset sqsrG2 i r).mp hr))
    have hcard_eq : (Finset.image f (sqsrG2.neighborFinset i)).card =
        (G.neighborFinset (f i)).card := by
      rw [Finset.card_image_of_injective _ hf_inj,
        isSQSRWith_sqsrG2.isQSRWith.card_neighborFinset_eq i,
        hG.isQSRWith.card_neighborFinset_eq (f i)]
    have heq_nbr := Finset.eq_of_subset_of_card_le hsub_nbr hcard_eq.ge
    have hfj_in : f j ∈ G.neighborFinset (f i) := (mem_neighborFinset G (f i) (f j)).mpr hadj
    rw [← heq_nbr, Finset.mem_image] at hfj_in
    rcases hfj_in with ⟨j', hj', hjj'⟩
    have heq_j := hf_inj hjj'
    subst heq_j
    exact hna ((mem_neighborFinset sqsrG2 i j').mp hj')
  exact ⟨({ toEquiv := e, map_rel_iff' := fun {i j} ↦ (hmap_iff i j).symm } : sqsrG2 ≃g G).symm⟩

private lemma twelve_split_build_iso {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 w1 u2 w3 b1 b2 b3 b4 b5 : V}
    (hnd2 : [x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5].Nodup)
    (hux2 : G.neighborFinset x = {x1, w1, u2, w3})
    (huy2 : G.neighborFinset y = {y1, w1, u2, w3})
    (hx1_eq : G.neighborFinset x1 = {x, y1, b1, b2})
    (hy1_eq : G.neighborFinset y1 = {y, x1, b4, b5})
    (hu2_eq : G.neighborFinset u2 = {x, y, b2, b4})
    (hx1y1 : G.Adj x1 y1) (hb1x1 : G.Adj x1 b1) (hb2x1 : G.Adj x1 b2)
    (hb4y1 : G.Adj y1 b4) (hb5y1 : G.Adj y1 b5)
    (hu2b2 : G.Adj u2 b2) (hu2b4 : G.Adj u2 b4)
    (hb5b2 : G.Adj b5 b2) (hb1b4 : G.Adj b1 b4)
    (hb3w1 : G.Adj b3 w1) (hb3w3 : G.Adj b3 w3) (hb1w1 : G.Adj b1 w1) (hb5w3 : G.Adj b5 w3) :
    Nonempty (G ≃g sqsrG2) := by
  have hV_univ := nodup12_univ hG hnd2
  have hne2 : ∀ {i j : Fin 12}, i ≠ j →
      (![x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5] i) ≠
      (![x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5] j) := fun hij ↦ nodup12_ne hnd2 hij
  have hxx1 : G.Adj x x1 := (mem_neighborFinset G x x1).mp (by rw [hux2]; simp)
  have hxw1 : G.Adj x w1 := (mem_neighborFinset G x w1).mp (by rw [hux2]; simp)
  have hxu2 : G.Adj x u2 := (mem_neighborFinset G x u2).mp (by rw [hux2]; simp)
  have hxw3 : G.Adj x w3 := (mem_neighborFinset G x w3).mp (by rw [hux2]; simp)
  have hyy1 : G.Adj y y1 := (mem_neighborFinset G y y1).mp (by rw [huy2]; simp)
  have hyw1 : G.Adj y w1 := (mem_neighborFinset G y w1).mp (by rw [huy2]; simp)
  have hyu2 : G.Adj y u2 := (mem_neighborFinset G y u2).mp (by rw [huy2]; simp)
  have hyw3 : G.Adj y w3 := (mem_neighborFinset G y w3).mp (by rw [huy2]; simp)
  have hw1_eq : G.neighborFinset w1 = {x, y, b1, b3} :=
    neighbor_eq_four_of_adj hG
      (hne2 (by decide : (0 : Fin 12) ≠ 1)) (hne2 (by decide : (0 : Fin 12) ≠ 7))
      (hne2 (by decide : (0 : Fin 12) ≠ 9)) (hne2 (by decide : (1 : Fin 12) ≠ 7))
      (hne2 (by decide : (1 : Fin 12) ≠ 9)) (hne2 (by decide : (7 : Fin 12) ≠ 9))
      hxw1.symm hyw1.symm hb1w1.symm hb3w1.symm
  have hw3_eq : G.neighborFinset w3 = {x, y, b3, b5} :=
    neighbor_eq_four_of_adj hG
      (hne2 (by decide : (0 : Fin 12) ≠ 1)) (hne2 (by decide : (0 : Fin 12) ≠ 9))
      (hne2 (by decide : (0 : Fin 12) ≠ 11)) (hne2 (by decide : (1 : Fin 12) ≠ 9))
      (hne2 (by decide : (1 : Fin 12) ≠ 11)) (hne2 (by decide : (9 : Fin 12) ≠ 11))
      hxw3.symm hyw3.symm hb3w3.symm hb5w3.symm
  have h28 : b2 ≠ x1 := hne2 (by decide : (8 : Fin 12) ≠ 2)
  have h48 : b2 ≠ w1 := hne2 (by decide : (8 : Fin 12) ≠ 4)
  have h58 : b2 ≠ u2 := hne2 (by decide : (8 : Fin 12) ≠ 5)
  have h68 : b2 ≠ w3 := hne2 (by decide : (8 : Fin 12) ≠ 6)
  have h38 : b2 ≠ y1 := hne2 (by decide : (8 : Fin 12) ≠ 3)
  have h18 : b2 ≠ y := hne2 (by decide : (8 : Fin 12) ≠ 1)
  have ha8 : b2 ≠ b4 := hne2 (by decide : (8 : Fin 12) ≠ 10)
  have hb8 : b2 ≠ b5 := hne2 (by decide : (8 : Fin 12) ≠ 11)
  have h08 : b2 ≠ x := hne2 (by decide : (8 : Fin 12) ≠ 0)
  have h78 : b2 ≠ b1 := hne2 (by decide : (8 : Fin 12) ≠ 7)
  have h98 : b2 ≠ b3 := hne2 (by decide : (8 : Fin 12) ≠ 9)
  have hb2_nadj_b1 : ¬ G.Adj b2 b1 := sqsrGradeThree_nadj_of_commonNeighbor hG hb2x1.symm hb1x1.symm
  have hb2_nadj_b4 : ¬ G.Adj b2 b4 := sqsrGradeThree_nadj_of_commonNeighbor hG hu2b2.symm hu2b4.symm
  have hb2b3 : G.Adj b2 b3 := by
    refine adj_of_neighborFinset_subset_four hG (q0 := x1) (q1 := u2) (q2 := b5) fun w hw ↦ ?_
    have hadj := (mem_neighborFinset G b2 w).mp hw
    have hwV : w ∈ ({x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5} : Finset V) :=
      hV_univ ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV ⊢
    rcases hwV with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
    exacts [(split_nadj_of_nmem hux2 (by simp [h28, h48, h58, h68]) hadj).elim,
      (split_nadj_of_nmem huy2 (by simp [h38, h48, h58, h68]) hadj).elim,
      Or.inl h,
      (split_nadj_of_nmem hy1_eq (by simp [h18, h28, ha8, hb8]) hadj).elim,
      (split_nadj_of_nmem hw1_eq (by simp [h08, h18, h78, h98]) hadj).elim,
      Or.inr (Or.inl h),
      (split_nadj_of_nmem hw3_eq (by simp [h08, h18, h98, hb8]) hadj).elim,
      (hb2_nadj_b1 hadj).elim,
      (G.loopless.irrefl b2 hadj).elim,
      Or.inr (Or.inr (Or.inr h)),
      (hb2_nadj_b4 hadj).elim,
      Or.inr (Or.inr (Or.inl h))]
  have h2a : b4 ≠ x1 := hne2 (by decide : (10 : Fin 12) ≠ 2)
  have h4a : b4 ≠ w1 := hne2 (by decide : (10 : Fin 12) ≠ 4)
  have h5a : b4 ≠ u2 := hne2 (by decide : (10 : Fin 12) ≠ 5)
  have h6a : b4 ≠ w3 := hne2 (by decide : (10 : Fin 12) ≠ 6)
  have h3a : b4 ≠ y1 := hne2 (by decide : (10 : Fin 12) ≠ 3)
  have h0a : b4 ≠ x := hne2 (by decide : (10 : Fin 12) ≠ 0)
  have h7a : b4 ≠ b1 := hne2 (by decide : (10 : Fin 12) ≠ 7)
  have h1a : b4 ≠ y := hne2 (by decide : (10 : Fin 12) ≠ 1)
  have h9a : b4 ≠ b3 := hne2 (by decide : (10 : Fin 12) ≠ 9)
  have hba : b4 ≠ b5 := hne2 (by decide : (10 : Fin 12) ≠ 11)
  have hb4b3 : G.Adj b4 b3 := by
    refine adj_of_neighborFinset_subset_four hG (q0 := y1) (q1 := u2) (q2 := b1) fun w hw ↦ ?_
    have hadj := (mem_neighborFinset G b4 w).mp hw
    have hwV : w ∈ ({x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5} : Finset V) :=
      hV_univ ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV ⊢
    rcases hwV with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
    exacts [(split_nadj_of_nmem hux2 (by simp [h2a, h4a, h5a, h6a]) hadj).elim,
      (split_nadj_of_nmem huy2 (by simp [h3a, h4a, h5a, h6a]) hadj).elim,
      (split_nadj_of_nmem hx1_eq (by simp [h0a, h3a, h7a, ha8.symm]) hadj).elim,
      Or.inl h,
      (split_nadj_of_nmem hw1_eq (by simp [h0a, h1a, h7a, h9a]) hadj).elim,
      Or.inr (Or.inl h),
      (split_nadj_of_nmem hw3_eq (by simp [h0a, h1a, h9a, hba]) hadj).elim,
      Or.inr (Or.inr (Or.inl h)),
      (hb2_nadj_b4 hadj.symm).elim,
      Or.inr (Or.inr (Or.inr h)),
      (G.loopless.irrefl b4 hadj).elim,
      (sqsrGradeThree_nadj_of_commonNeighbor hG hb4y1.symm hb5y1.symm hadj).elim]
  have h27 : b1 ≠ x1 := hne2 (by decide : (7 : Fin 12) ≠ 2)
  have h47 : b1 ≠ w1 := hne2 (by decide : (7 : Fin 12) ≠ 4)
  have h57 : b1 ≠ u2 := hne2 (by decide : (7 : Fin 12) ≠ 5)
  have h67 : b1 ≠ w3 := hne2 (by decide : (7 : Fin 12) ≠ 6)
  have h37 : b1 ≠ y1 := hne2 (by decide : (7 : Fin 12) ≠ 3)
  have h17 : b1 ≠ y := hne2 (by decide : (7 : Fin 12) ≠ 1)
  have hb7 : b1 ≠ b5 := hne2 (by decide : (7 : Fin 12) ≠ 11)
  have h07 : b1 ≠ x := hne2 (by decide : (7 : Fin 12) ≠ 0)
  have h97 : b1 ≠ b3 := hne2 (by decide : (7 : Fin 12) ≠ 9)
  have hb1b5 : G.Adj b1 b5 := by
    refine adj_of_neighborFinset_subset_four hG (q0 := x1) (q1 := w1) (q2 := b4) fun w hw ↦ ?_
    have hadj := (mem_neighborFinset G b1 w).mp hw
    have hwV : w ∈ ({x, y, x1, y1, w1, u2, w3, b1, b2, b3, b4, b5} : Finset V) :=
      hV_univ ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV ⊢
    rcases hwV with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
    exacts [(split_nadj_of_nmem hux2 (by simp [h27, h47, h57, h67]) hadj).elim,
      (split_nadj_of_nmem huy2 (by simp [h37, h47, h57, h67]) hadj).elim,
      Or.inl h,
      (split_nadj_of_nmem hy1_eq (by simp [h17, h27, h7a.symm, hb7]) hadj).elim,
      Or.inr (Or.inl h),
      (split_nadj_of_nmem hu2_eq (by simp [h07, h17, h78.symm, h7a.symm]) hadj).elim,
      (split_nadj_of_nmem hw3_eq (by simp [h07, h17, h97, hb7]) hadj).elim,
      (G.loopless.irrefl b1 hadj).elim,
      (hb2_nadj_b1 hadj.symm).elim,
      (sqsrGradeThree_nadj_of_commonNeighbor hG hb1w1 hb3w1 hadj).elim,
      Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr h))]
  exact twelve_iso_from_all_edges hG hnd2 hxx1 hxw1 hxu2 hxw3 hyy1 hyw1 hyu2 hyw3
    hx1y1 hb1x1 hb2x1 hb4y1 hb5y1 hu2b2 hu2b4 hb5b2 hb1b4 hb3w1 hb3w3 hb1w1 hb5w3
    hb2b3 hb4b3 hb1b5

private lemma twelve_split_b3_adj_v3 {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 v1 u2 v3 b1 b2 b3 b4 b5 : V}
    (hnd' : [x, y, x1, y1, v1, u2, v3, b1, b2, b3, b4, b5].Nodup)
    (hux' : G.neighborFinset x = {x1, v1, u2, v3})
    (huy' : G.neighborFinset y = {y1, v1, u2, v3})
    (hx1_eq : G.neighborFinset x1 = {x, y1, b1, b2})
    (hy1_eq : G.neighborFinset y1 = {y, x1, b4, b5})
    (hu2_eq : G.neighborFinset u2 = {x, y, b2, b4})
    (hb5b2 : G.Adj b5 b2) (hb1b4 : G.Adj b1 b4) (hb3v1 : G.Adj b3 v1) :
    G.Adj b3 v3 := by
  have hV_univ := nodup12_univ hG hnd'
  have hne' : ∀ {i j : Fin 12}, i ≠ j →
      (![x, y, x1, y1, v1, u2, v3, b1, b2, b3, b4, b5] i) ≠
      (![x, y, x1, y1, v1, u2, v3, b1, b2, b3, b4, b5] j) := fun hij ↦ nodup12_ne hnd' hij
  have h09 : b3 ≠ x := hne' (by decide : (9 : Fin 12) ≠ 0)
  have h39 : b3 ≠ y1 := hne' (by decide : (9 : Fin 12) ≠ 3)
  have h79 : b3 ≠ b1 := hne' (by decide : (9 : Fin 12) ≠ 7)
  have h89 : b3 ≠ b2 := hne' (by decide : (9 : Fin 12) ≠ 8)
  have h19 : b3 ≠ y := hne' (by decide : (9 : Fin 12) ≠ 1)
  have h29 : b3 ≠ x1 := hne' (by decide : (9 : Fin 12) ≠ 2)
  have ha9 : b3 ≠ b4 := hne' (by decide : (9 : Fin 12) ≠ 10)
  have hb9 : b3 ≠ b5 := hne' (by decide : (9 : Fin 12) ≠ 11)
  have h49 : b3 ≠ v1 := hne' (by decide : (9 : Fin 12) ≠ 4)
  have h59 : b3 ≠ u2 := hne' (by decide : (9 : Fin 12) ≠ 5)
  have h69 : b3 ≠ v3 := hne' (by decide : (9 : Fin 12) ≠ 6)
  have ha7 : b1 ≠ b4 := hne' (by decide : (7 : Fin 12) ≠ 10)
  have h8b : b5 ≠ b2 := hne' (by decide : (11 : Fin 12) ≠ 8)
  by_contra hb3_nv3
  have hsub : G.neighborFinset b3 ⊆ {v1, b1, b2, b4, b5} := by
    intro w hw
    have hadj := (mem_neighborFinset G b3 w).mp hw
    have hwV : w ∈ ({x, y, x1, y1, v1, u2, v3, b1, b2, b3, b4, b5} : Finset V) :=
      hV_univ ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV ⊢
    rcases hwV with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
    exacts [(split_nadj_of_nmem hux' (by simp [h29, h49, h59, h69]) hadj).elim,
      (split_nadj_of_nmem huy' (by simp [h39, h49, h59, h69]) hadj).elim,
      (split_nadj_of_nmem hx1_eq (by simp [h09, h39, h79, h89]) hadj).elim,
      (split_nadj_of_nmem hy1_eq (by simp [h19, h29, ha9, hb9]) hadj).elim,
      Or.inl h,
      (split_nadj_of_nmem hu2_eq (by simp [h09, h19, h89, ha9]) hadj).elim,
      (hb3_nv3 hadj).elim,
      Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      (G.loopless.irrefl b3 hadj).elim,
      Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))]
  have hsub4 : G.neighborFinset b3 \ {v1} ⊆ {b1, b2, b4, b5} := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hw3, hwnv1⟩
    have hw5 := hsub hw3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw5 hwnv1 ⊢
    exact hw5.resolve_left hwnv1
  have hcard3 : 3 ≤ (G.neighborFinset b3 \ {v1}).card := by
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G b3 v1).mpr hb3v1)),
      Finset.card_singleton, hG.isQSRWith.card_neighborFinset_eq b3]
  have hdisj_pairs : Disjoint ({b1, b4} : Finset V) {b2, b5} := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    exacts [hne' (by decide : (7 : Fin 12) ≠ 8) (h1.symm.trans h2),
      hne' (by decide : (7 : Fin 12) ≠ 11) (h1.symm.trans h2),
      hne' (by decide : (10 : Fin 12) ≠ 8) (h1.symm.trans h2),
      hne' (by decide : (10 : Fin 12) ≠ 11) (h1.symm.trans h2)]
  have hunion_4 : ({b1, b4} : Finset V) ∪ {b2, b5} = {b1, b2, b4, b5} := by
    ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ((h | h) | (h | h)); exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))],
      by rintro (h | h | h | h); exacts [Or.inl (Or.inl h), Or.inr (Or.inl h),
        Or.inl (Or.inr h), Or.inr (Or.inr h)]⟩
  have hsum_ge3 : 3 ≤ ((G.neighborFinset b3 \ {v1}) ∩ {b1, b4}).card +
      ((G.neighborFinset b3 \ {v1}) ∩ {b2, b5}).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦
        Finset.disjoint_left.mp hdisj_pairs (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2),
      ← Finset.inter_union_distrib_left, hunion_4, Finset.inter_eq_left.mpr hsub4]
    exact hcard3
  have hle2_a : ((G.neighborFinset b3 \ {v1}) ∩ {b1, b4}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  have hle2_b : ((G.neighborFinset b3 \ {v1}) ∩ {b2, b5}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  by_cases ha : ((G.neighborFinset b3 \ {v1}) ∩ {b1, b4}).card = 2
  · have heq : (G.neighborFinset b3 \ {v1}) ∩ {b1, b4} = {b1, b4} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [ha, Finset.card_pair ha7])
    have hb1_in : b1 ∈ G.neighborFinset b3 :=
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self b1 _)).1).1
    have hb4_in : b4 ∈ G.neighborFinset b3 :=
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp
        (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b4))).1).1
    exact sqsrGradeThree_nadj_of_commonNeighbor hG
      ((mem_neighborFinset G b3 b1).mp hb1_in).symm
      ((mem_neighborFinset G b3 b4).mp hb4_in).symm hb1b4
  · have hb : ((G.neighborFinset b3 \ {v1}) ∩ {b2, b5}).card = 2 := by omega
    have heq : (G.neighborFinset b3 \ {v1}) ∩ {b2, b5} = {b2, b5} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hb, Finset.card_pair h8b.symm])
    have hb2_in : b2 ∈ G.neighborFinset b3 :=
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self b2 _)).1).1
    have hb5_in : b5 ∈ G.neighborFinset b3 :=
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp
        (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b5))).1).1
    exact sqsrGradeThree_nadj_of_commonNeighbor hG
      ((mem_neighborFinset G b3 b2).mp hb2_in).symm
      ((mem_neighborFinset G b3 b5).mp hb5_in).symm hb5b2.symm

private lemma twelve_split_finish {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 v1 u2 v3 b1 b2 b3 b4 b5 : V}
    (hnd' : [x, y, x1, y1, v1, u2, v3, b1, b2, b3, b4, b5].Nodup)
    (hux' : G.neighborFinset x = {x1, v1, u2, v3})
    (huy' : G.neighborFinset y = {y1, v1, u2, v3})
    (hx1_eq : G.neighborFinset x1 = {x, y1, b1, b2})
    (hy1_eq : G.neighborFinset y1 = {y, x1, b4, b5})
    (hu2_eq : G.neighborFinset u2 = {x, y, b2, b4})
    (hx1y1 : G.Adj x1 y1) (hb1x1 : G.Adj x1 b1) (hb2x1 : G.Adj x1 b2)
    (hb4y1 : G.Adj y1 b4) (hb5y1 : G.Adj y1 b5)
    (hu2b2 : G.Adj u2 b2) (hu2b4 : G.Adj u2 b4)
    (hb5b2 : G.Adj b5 b2) (hb1b4 : G.Adj b1 b4) (hb3v1 : G.Adj b3 v1) :
    Nonempty (G ≃g sqsrG2) := by
  have hne' : ∀ {i j : Fin 12}, i ≠ j →
      (![x, y, x1, y1, v1, u2, v3, b1, b2, b3, b4, b5] i) ≠
      (![x, y, x1, y1, v1, u2, v3, b1, b2, b3, b4, b5] j) := fun hij ↦ nodup12_ne hnd' hij
  have hb3v3 := twelve_split_b3_adj_v3 hG hnd' hux' huy' hx1_eq hy1_eq hu2_eq hb5b2 hb1b4 hb3v1
  have hxv1 : G.Adj x v1 := (mem_neighborFinset G x v1).mp (by rw [hux']; simp)
  have hyv1 : G.Adj y v1 := (mem_neighborFinset G y v1).mp (by rw [huy']; simp)
  have hxv3 : G.Adj x v3 := (mem_neighborFinset G x v3).mp (by rw [hux']; simp)
  have hyv3 : G.Adj y v3 := (mem_neighborFinset G y v3).mp (by rw [huy']; simp)
  have h09 : b3 ≠ x := hne' (by decide : (9 : Fin 12) ≠ 0)
  have h19 : b3 ≠ y := hne' (by decide : (9 : Fin 12) ≠ 1)
  have h79 : b3 ≠ b1 := hne' (by decide : (9 : Fin 12) ≠ 7)
  have hb9 : b3 ≠ b5 := hne' (by decide : (9 : Fin 12) ≠ 11)
  have h27 : b1 ≠ x1 := hne' (by decide : (7 : Fin 12) ≠ 2)
  have h37 : b1 ≠ y1 := hne' (by decide : (7 : Fin 12) ≠ 3)
  have h47 : b1 ≠ v1 := hne' (by decide : (7 : Fin 12) ≠ 4)
  have h57 : b1 ≠ u2 := hne' (by decide : (7 : Fin 12) ≠ 5)
  have h67 : b1 ≠ v3 := hne' (by decide : (7 : Fin 12) ≠ 6)
  have h17 : b1 ≠ y := hne' (by decide : (7 : Fin 12) ≠ 1)
  have h07 : b1 ≠ x := hne' (by decide : (7 : Fin 12) ≠ 0)
  have h87 : b1 ≠ b2 := hne' (by decide : (7 : Fin 12) ≠ 8)
  have ha7 : b1 ≠ b4 := hne' (by decide : (7 : Fin 12) ≠ 10)
  have hb7 : b1 ≠ b5 := hne' (by decide : (7 : Fin 12) ≠ 11)
  have h8b : b5 ≠ b2 := hne' (by decide : (11 : Fin 12) ≠ 8)
  have hb1_v1_or_v3 : G.Adj b1 v1 ∨ G.Adj b1 v3 := by
    obtain ⟨w, hwb1, hwy⟩ := sqsrGradeThree_four_exists_commonNeighbor hG h17
      (split_nadj_of_nmem huy' (by simp [h37, h47, h57, h67]))
    have hw_in : w ∈ G.neighborFinset y := (mem_neighborFinset G y w).mpr hwy
    rw [huy'] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h | h | h | h <;> rw [h] at hwb1
    exacts [(split_nadj_of_nmem hy1_eq (by simp [h17, h27, ha7, hb7]) hwb1).elim,
      Or.inl hwb1,
      (split_nadj_of_nmem hu2_eq (by simp [h07, h17, h87, ha7]) hwb1).elim,
      Or.inr hwb1]
  have h2b : b5 ≠ x1 := hne' (by decide : (11 : Fin 12) ≠ 2)
  have h4b : b5 ≠ v1 := hne' (by decide : (11 : Fin 12) ≠ 4)
  have h5b : b5 ≠ u2 := hne' (by decide : (11 : Fin 12) ≠ 5)
  have h6b : b5 ≠ v3 := hne' (by decide : (11 : Fin 12) ≠ 6)
  have h0b : b5 ≠ x := hne' (by decide : (11 : Fin 12) ≠ 0)
  have h1b : b5 ≠ y := hne' (by decide : (11 : Fin 12) ≠ 1)
  have h3b : b5 ≠ y1 := hne' (by decide : (11 : Fin 12) ≠ 3)
  have hab : b5 ≠ b4 := hne' (by decide : (11 : Fin 12) ≠ 10)
  have hb5_v1_or_v3 : G.Adj b5 v1 ∨ G.Adj b5 v3 := by
    obtain ⟨w, hwb5, hwx⟩ := sqsrGradeThree_four_exists_commonNeighbor hG h0b
      (split_nadj_of_nmem hux' (by simp [h2b, h4b, h5b, h6b]))
    have hw_in : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hwx
    rw [hux'] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h | h | h | h <;> rw [h] at hwb5
    exacts [(split_nadj_of_nmem hx1_eq (by simp [h0b, h3b, hb7.symm, h8b]) hwb5).elim,
      Or.inl hwb5,
      (split_nadj_of_nmem hu2_eq (by simp [h0b, h1b, h8b, hab]) hwb5).elim,
      Or.inr hwb5]
  have h01 : x ≠ y := hne' (by decide : (0 : Fin 12) ≠ 1)
  have hbw15 : (G.Adj b1 v1 ∧ G.Adj b5 v3) ∨ (G.Adj b1 v3 ∧ G.Adj b5 v1) := by
    rcases hb1_v1_or_v3 with h11 | h13 <;> rcases hb5_v1_or_v3 with h51 | h53
    · exfalso
      have hsub : ({x, y, b3, b1, b5} : Finset V) ⊆ G.neighborFinset v1 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h | h | h | h <;> rw [h]
        exacts [(mem_neighborFinset G v1 x).mpr hxv1.symm,
          (mem_neighborFinset G v1 y).mpr hyv1.symm,
          (mem_neighborFinset G v1 b3).mpr hb3v1.symm,
          (mem_neighborFinset G v1 b1).mpr h11.symm,
          (mem_neighborFinset G v1 b5).mpr h51.symm]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [h01, h09.symm, h07.symm, h0b.symm]),
        Finset.card_insert_of_notMem (by simp [h19.symm, h17.symm, h1b.symm]),
        Finset.card_insert_of_notMem (by simp [h79, hb9]),
        Finset.card_insert_of_notMem (by simp [hb7]), Finset.card_singleton,
        hG.isQSRWith.card_neighborFinset_eq v1] at hle
      omega
    · exact Or.inl ⟨h11, h53⟩
    · exact Or.inr ⟨h13, h51⟩
    · exfalso
      have hsub : ({x, y, b3, b1, b5} : Finset V) ⊆ G.neighborFinset v3 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h | h | h | h <;> rw [h]
        exacts [(mem_neighborFinset G v3 x).mpr hxv3.symm,
          (mem_neighborFinset G v3 y).mpr hyv3.symm,
          (mem_neighborFinset G v3 b3).mpr hb3v3.symm,
          (mem_neighborFinset G v3 b1).mpr h13.symm,
          (mem_neighborFinset G v3 b5).mpr h53.symm]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [h01, h09.symm, h07.symm, h0b.symm]),
        Finset.card_insert_of_notMem (by simp [h19.symm, h17.symm, h1b.symm]),
        Finset.card_insert_of_notMem (by simp [h79, hb9]),
        Finset.card_insert_of_notMem (by simp [hb7]), Finset.card_singleton,
        hG.isQSRWith.card_neighborFinset_eq v3] at hle
      omega
  rcases hbw15 with ⟨h11, h53⟩ | ⟨h13, h51⟩
  · exact twelve_split_build_iso hG hnd' hux' huy' hx1_eq hy1_eq hu2_eq
      hx1y1 hb1x1 hb2x1 hb4y1 hb5y1 hu2b2 hu2b4 hb5b2 hb1b4 hb3v1 hb3v3 h11 h53
  · exact twelve_split_build_iso hG (nodup_perm_swap46 hnd')
      (hux'.trans set_swap_1_3) (huy'.trans set_swap_1_3) hx1_eq hy1_eq hu2_eq
      hx1y1 hb1x1 hb2x1 hb4y1 hb5y1 hu2b2 hu2b4 hb5b2 hb1b4 hb3v3 hb3v1 h13 h51

private lemma twelve_split_core {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 u1 u2 u3 b1 b2 b3 b4 b5 : V}
    (hnd : [x, y, x1, y1, u1, u2, u3, b1, b2, b3, b4, b5].Nodup)
    (hux : G.neighborFinset x = {x1, u1, u2, u3})
    (huy : G.neighborFinset y = {y1, u1, u2, u3})
    (hx1y1 : G.Adj x1 y1) (hb1x1 : G.Adj x1 b1) (hb2x1 : G.Adj x1 b2)
    (hb4y1 : G.Adj y1 b4) (hb5y1 : G.Adj y1 b5)
    (hu2b2 : G.Adj u2 b2) (hu2b4 : G.Adj u2 b4) :
    Nonempty (G ≃g sqsrG2) := by
  have hne : ∀ {i j : Fin 12}, i ≠ j →
      (![x, y, x1, y1, u1, u2, u3, b1, b2, b3, b4, b5] i) ≠
      (![x, y, x1, y1, u1, u2, u3, b1, b2, b3, b4, b5] j) := fun hij ↦ nodup12_ne hnd hij
  have hxu2 : G.Adj x u2 := (mem_neighborFinset G x u2).mp (by rw [hux]; simp)
  have hxx1 : G.Adj x x1 := (mem_neighborFinset G x x1).mp (by rw [hux]; simp)
  have hyu2 : G.Adj y u2 := (mem_neighborFinset G y u2).mp (by rw [huy]; simp)
  have hyy1 : G.Adj y y1 := (mem_neighborFinset G y y1).mp (by rw [huy]; simp)
  have hu2_eq : G.neighborFinset u2 = {x, y, b2, b4} :=
    neighbor_eq_four_of_adj hG
      (hne (by decide : (0 : Fin 12) ≠ 1)) (hne (by decide : (0 : Fin 12) ≠ 8))
      (hne (by decide : (0 : Fin 12) ≠ 10)) (hne (by decide : (1 : Fin 12) ≠ 8))
      (hne (by decide : (1 : Fin 12) ≠ 10)) (hne (by decide : (8 : Fin 12) ≠ 10))
      hxu2.symm hyu2.symm hu2b2 hu2b4
  have hx1_eq : G.neighborFinset x1 = {x, y1, b1, b2} :=
    neighbor_eq_four_of_adj hG
      (hne (by decide : (0 : Fin 12) ≠ 3)) (hne (by decide : (0 : Fin 12) ≠ 7))
      (hne (by decide : (0 : Fin 12) ≠ 8)) (hne (by decide : (3 : Fin 12) ≠ 7))
      (hne (by decide : (3 : Fin 12) ≠ 8)) (hne (by decide : (7 : Fin 12) ≠ 8))
      hxx1.symm hx1y1 hb1x1 hb2x1
  have hy1_eq : G.neighborFinset y1 = {y, x1, b4, b5} :=
    neighbor_eq_four_of_adj hG
      (hne (by decide : (1 : Fin 12) ≠ 2)) (hne (by decide : (1 : Fin 12) ≠ 10))
      (hne (by decide : (1 : Fin 12) ≠ 11)) (hne (by decide : (2 : Fin 12) ≠ 10))
      (hne (by decide : (2 : Fin 12) ≠ 11)) (hne (by decide : (10 : Fin 12) ≠ 11))
      hyy1.symm hx1y1.symm hb4y1 hb5y1
  have h0b : b5 ≠ x := hne (by decide : (11 : Fin 12) ≠ 0)
  have h1b : b5 ≠ y := hne (by decide : (11 : Fin 12) ≠ 1)
  have h2b : b5 ≠ x1 := hne (by decide : (11 : Fin 12) ≠ 2)
  have h3b : b5 ≠ y1 := hne (by decide : (11 : Fin 12) ≠ 3)
  have h4b : b5 ≠ u1 := hne (by decide : (11 : Fin 12) ≠ 4)
  have h5b : b5 ≠ u2 := hne (by decide : (11 : Fin 12) ≠ 5)
  have h6b : b5 ≠ u3 := hne (by decide : (11 : Fin 12) ≠ 6)
  have h8b : b5 ≠ b2 := hne (by decide : (11 : Fin 12) ≠ 8)
  have hab : b5 ≠ b4 := hne (by decide : (11 : Fin 12) ≠ 10)
  have hb5b2 : G.Adj b5 b2 := by
    obtain ⟨w, hwb5, hwu2⟩ := sqsrGradeThree_four_exists_commonNeighbor hG h5b
      (split_nadj_of_nmem hu2_eq (by simp [h0b, h1b, h8b, hab]))
    have hw_in : w ∈ G.neighborFinset u2 := (mem_neighborFinset G u2 w).mpr hwu2
    rw [hu2_eq] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h | h | h | h <;> rw [h] at hwb5
    exacts [(split_nadj_of_nmem hux (by simp [h2b, h4b, h5b, h6b]) hwb5).elim,
      (split_nadj_of_nmem huy (by simp [h3b, h4b, h5b, h6b]) hwb5).elim,
      hwb5, (sqsrGradeThree_nadj_of_commonNeighbor hG hb4y1.symm hb5y1.symm hwb5.symm).elim]
  have h07 : b1 ≠ x := hne (by decide : (7 : Fin 12) ≠ 0)
  have h17 : b1 ≠ y := hne (by decide : (7 : Fin 12) ≠ 1)
  have h27 : b1 ≠ x1 := hne (by decide : (7 : Fin 12) ≠ 2)
  have h37 : b1 ≠ y1 := hne (by decide : (7 : Fin 12) ≠ 3)
  have h47 : b1 ≠ u1 := hne (by decide : (7 : Fin 12) ≠ 4)
  have h57 : b1 ≠ u2 := hne (by decide : (7 : Fin 12) ≠ 5)
  have h67 : b1 ≠ u3 := hne (by decide : (7 : Fin 12) ≠ 6)
  have h87 : b1 ≠ b2 := hne (by decide : (7 : Fin 12) ≠ 8)
  have ha7 : b1 ≠ b4 := hne (by decide : (7 : Fin 12) ≠ 10)
  have hb1b4 : G.Adj b1 b4 := by
    obtain ⟨w, hwb1, hwu2⟩ := sqsrGradeThree_four_exists_commonNeighbor hG h57
      (split_nadj_of_nmem hu2_eq (by simp [h07, h17, h87, ha7]))
    have hw_in : w ∈ G.neighborFinset u2 := (mem_neighborFinset G u2 w).mpr hwu2
    rw [hu2_eq] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h | h | h | h <;> rw [h] at hwb1
    exacts [(split_nadj_of_nmem hux (by simp [h27, h47, h57, h67]) hwb1).elim,
      (split_nadj_of_nmem huy (by simp [h37, h47, h57, h67]) hwb1).elim,
      (sqsrGradeThree_nadj_of_commonNeighbor hG hb1x1.symm hb2x1.symm hwb1).elim, hwb1]
  have h09 : b3 ≠ x := hne (by decide : (9 : Fin 12) ≠ 0)
  have h19 : b3 ≠ y := hne (by decide : (9 : Fin 12) ≠ 1)
  have h29 : b3 ≠ x1 := hne (by decide : (9 : Fin 12) ≠ 2)
  have h39 : b3 ≠ y1 := hne (by decide : (9 : Fin 12) ≠ 3)
  have h49 : b3 ≠ u1 := hne (by decide : (9 : Fin 12) ≠ 4)
  have h59 : b3 ≠ u2 := hne (by decide : (9 : Fin 12) ≠ 5)
  have h69 : b3 ≠ u3 := hne (by decide : (9 : Fin 12) ≠ 6)
  have h79 : b3 ≠ b1 := hne (by decide : (9 : Fin 12) ≠ 7)
  have h89 : b3 ≠ b2 := hne (by decide : (9 : Fin 12) ≠ 8)
  have ha9 : b3 ≠ b4 := hne (by decide : (9 : Fin 12) ≠ 10)
  have hb3_u1_or_u3 : G.Adj b3 u1 ∨ G.Adj b3 u3 := by
    obtain ⟨w, hwb3, hwx⟩ := sqsrGradeThree_four_exists_commonNeighbor hG h09
      (split_nadj_of_nmem hux (by simp [h29, h49, h59, h69]))
    have hw_in : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hwx
    rw [hux] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h | h | h | h <;> rw [h] at hwb3
    exacts [(split_nadj_of_nmem hx1_eq (by simp [h09, h39, h79, h89]) hwb3).elim,
      Or.inl hwb3,
      (split_nadj_of_nmem hu2_eq (by simp [h09, h19, h89, ha9]) hwb3).elim,
      Or.inr hwb3]
  rcases hb3_u1_or_u3 with h31 | h33
  · exact twelve_split_finish hG hnd hux huy hx1_eq hy1_eq hu2_eq
      hx1y1 hb1x1 hb2x1 hb4y1 hb5y1 hu2b2 hu2b4 hb5b2 hb1b4 h31
  · exact twelve_split_finish hG (nodup_perm_swap46 hnd)
      (hux.trans set_swap_1_3) (huy.trans set_swap_1_3) hx1_eq hy1_eq hu2_eq
      hx1y1 hb1x1 hb2x1 hb4y1 hb5y1 hu2b2 hu2b4 hb5b2 hb1b4 h33

private lemma twelve_split_disj {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 u1 u2 u3 a1 a2 a3 a4 a5 : V}
    (hnd : [x, y, x1, y1, u1, u2, u3, a1, a2, a3, a4, a5].Nodup)
    (hux : G.neighborFinset x = {x1, u1, u2, u3})
    (huy : G.neighborFinset y = {y1, u1, u2, u3})
    (hx1y1 : G.Adj x1 y1) (hx1a1 : G.Adj x1 a1) (hx1a2 : G.Adj x1 a2)
    (hy1a4 : G.Adj y1 a4) (hy1a5 : G.Adj y1 a5)
    (hcard1 : (G.neighborFinset u2 ∩ ({a1, a2} : Finset V)).card = 1)
    (hcard2 : (G.neighborFinset u2 ∩ ({a4, a5} : Finset V)).card = 1) :
    Nonempty (G ≃g sqsrG2) := by
  obtain ⟨b2, hb2⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨b4, hb4⟩ := Finset.card_eq_one.mp hcard2
  have hb2_mem : b2 ∈ G.neighborFinset u2 ∩ {a1, a2} := hb2 ▸ Finset.mem_singleton_self b2
  have hb4_mem : b4 ∈ G.neighborFinset u2 ∩ {a4, a5} := hb4 ▸ Finset.mem_singleton_self b4
  have hu2b2 : G.Adj u2 b2 := (mem_neighborFinset G u2 b2).mp (Finset.mem_inter.mp hb2_mem).1
  have hu2b4 : G.Adj u2 b4 := (mem_neighborFinset G u2 b4).mp (Finset.mem_inter.mp hb4_mem).1
  have hb2_in : b2 ∈ ({a1, a2} : Finset V) := (Finset.mem_inter.mp hb2_mem).2
  have hb4_in : b4 ∈ ({a4, a5} : Finset V) := (Finset.mem_inter.mp hb4_mem).2
  rcases Finset.mem_insert.mp hb2_in with rfl | hb2'
  · rcases Finset.mem_insert.mp hb4_in with rfl | hb4'
    · exact twelve_split_core hG (nodup_perm_swap78 hnd) hux huy
        hx1y1 hx1a2 hx1a1 hy1a4 hy1a5 hu2b2 hu2b4
    · rw [Finset.mem_singleton] at hb4'; subst hb4'
        ; exact twelve_split_core hG (nodup_perm_swap1011 (nodup_perm_swap78 hnd)) hux huy
            hx1y1 hx1a2 hx1a1 hy1a5 hy1a4 hu2b2 hu2b4
  · rw [Finset.mem_singleton] at hb2'; subst hb2'
    rcases Finset.mem_insert.mp hb4_in with rfl | hb4'
    · exact twelve_split_core hG hnd hux huy
        hx1y1 hx1a1 hx1a2 hy1a4 hy1a5 hu2b2 hu2b4
    · rw [Finset.mem_singleton] at hb4'; subst hb4'
      exact twelve_split_core hG (nodup_perm_swap1011 hnd) hux huy
        hx1y1 hx1a1 hx1a2 hy1a5 hy1a4 hu2b2 hu2b4

/-- In an `SQSR(12, 4, 0; 3, 2, 1)` graph decomposed around non-adjacent vertices `x, y` with
`Z = N(x) ∩ N(y) = {z₁, z₂, z₃}` and `N(x) = {x₁} ∪ Z`, `N(y) = {y₁} ∪ Z`, `x₁ ~ y₁`, every
remaining vertex `a ∉ {x, y, x₁, y₁, z₁, z₂, z₃}` is adjacent to at least one vertex in `Z`. -/
theorem sqsrGradeThree_twelve_adj_Z_nonempty
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 : V}
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3})
    (hx1y1 : G.Adj x1 y1)
    {a : V} (ha : a ∉ ({x, y, x1, y1, z1, z2, z3} : Finset V)) :
    G.Adj a z1 ∨ G.Adj a z2 ∨ G.Adj a z3 :=
  sqsrGradeThree_four_degZ_ge_one hG hx_eq hy_eq hx1y1 ha

/-- Under the `SQSR(12, 4, 0; 3, 2, 1)` decomposition around `x, y` with `Z = {z₁, z₂, z₃}`,
`N_H(x₁) = {a₁, a₂}`, `N_H(y₁) = {a₄, a₅}`, and `H = {a₁, a₂, a₃, a₄, a₅}`, if some `z ∈ Z` is
adjacent to exactly one vertex in `{a₁, a₂}` and one vertex in `{a₄, a₅}`, then `G` is isomorphic
to `sqsrG2`. -/
theorem sqsrGradeThree_twelve_iso_sqsrG2_of_split {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 a1 a2 a3 a4 a5 : V}
    (hdist : [x, y, x1, y1, z1, z2, z3, a1, a2, a3, a4, a5].Nodup)
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3})
    (hx1y1 : G.Adj x1 y1)
    (hx1a1 : G.Adj x1 a1) (hx1a2 : G.Adj x1 a2)
    (hy1a4 : G.Adj y1 a4) (hy1a5 : G.Adj y1 a5)
    (hz : ∃ i : Fin 3,
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a1, a2} : Finset V)).card = 1 ∧
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a4, a5} : Finset V)).card = 1) :
    Nonempty (G ≃g sqsrG2) := by
  rcases hz with ⟨i, hix, hiy⟩
  fin_cases i
  · exact twelve_split_disj hG (nodup_perm_swap45 hdist)
      (hx_eq.trans set_swap_1_2) (hy_eq.trans set_swap_1_2)
      hx1y1 hx1a1 hx1a2 hy1a4 hy1a5 hix hiy
  · exact twelve_split_disj hG hdist hx_eq hy_eq hx1y1 hx1a1 hx1a2 hy1a4 hy1a5 hix hiy
  · exact twelve_split_disj hG (nodup_perm_swap56 hdist)
      (hx_eq.trans set_swap_2_3) (hy_eq.trans set_swap_2_3)
      hx1y1 hx1a1 hx1a2 hy1a4 hy1a5 hix hiy

end UpperSplit

end Papers.arxiv_2105_11787
