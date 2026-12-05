module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.Nonpackability

import Mathlib.Data.Fintype.Basic

/-!
# Classification of Convex-Packable Plane Hamiltonian CGGs

This module completes Proposition 7 (`prop:Theta5`) and the uniqueness of plane Hamiltonian
realizations from Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric
Graphs*, `arXiv:2111.03933`):

- **Proposition 7 (`prop:Theta5`, classification)**: `plane_hamiltonian_cgg_classification` —
  every convex-packable plane CGG `G` on `k ≥ 3` vertices containing the outer Hamiltonian cycle
  `C_k` satisfies `k ≤ 6` and is convex-isomorphic to one of `C_3`, `C_4`, `Θ₁`, `Θ₂`, `Θ₃`, or
  `Θ₄`.

## Main declarations

- `Papers.arxiv_2111_03933.plane_hamiltonian_cgg_classification` (Proposition 7).

## Source correspondence

- Section 2.2 (`prop:Theta5`) and Section 3 (`sec:geometric`) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

section PlanarCGGClassification

private def normPair {m : ℕ} (p : Fin m × Fin m) : Fin m × Fin m :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

private theorem normPair_mk_eq_iff {m : ℕ} (p q : Fin m × Fin m) :
    normPair p = normPair q ↔ s(p.1, p.2) = s(q.1, q.2) := by
  unfold normPair
  rw [Sym2.eq_iff]
  split_ifs with hp hq hq
  · constructor
    · intro h; exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Prod.ext h1 h2
      · have hpeq : p.1 = p.2 := le_antisymm hp (h2 ▸ h1 ▸ hq)
        exact Prod.ext (by rw [hpeq, h2]) (by rw [← hpeq, h1])
  · constructor
    · intro h; exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exfalso; apply hq; exact h2 ▸ h1 ▸ hp
      · exact Prod.ext h1 h2
  · constructor
    · intro h; exact Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exfalso; apply hp; exact h2 ▸ h1 ▸ hq
      · exact Prod.ext h2 h1
  · constructor
    · intro h; exact Or.inl ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Prod.ext h2 h1
      · exfalso; apply hq; exact h1 ▸ h2 ▸ le_of_not_ge hp

private theorem normPair_idem {m : ℕ} (p : Fin m × Fin m) :
    normPair (normPair p) = normPair p := by
  unfold normPair
  split_ifs with h1 h2
  · rfl
  · rfl
  · exfalso; exact h2 (le_of_not_ge h1)

private theorem cyclicCrosses_normPair_iff {n : ℕ} (p q : Fin n × Fin n) :
    CyclicCrosses (normPair p).1 (normPair p).2 (normPair q).1 (normPair q).2 ↔
      CyclicCrosses p.1 p.2 q.1 q.2 := by
  have hswap_l : ∀ a b c d : Fin n, CyclicCrosses b a c d ↔ CyclicCrosses a b c d := by
    intro a b c d; rw [CyclicCrosses_def, CyclicCrosses_def]; tauto
  have hswap_r : ∀ a b c d : Fin n, CyclicCrosses a b d c ↔ CyclicCrosses a b c d := by
    intro a b c d; rw [CyclicCrosses_def, CyclicCrosses_def]; tauto
  unfold normPair
  split_ifs
  · exact Iff.rfl
  · exact hswap_r _ _ _ _
  · exact hswap_l _ _ _ _
  · exact (hswap_l _ _ _ _).trans (hswap_r _ _ _ _)

private theorem cyclicCrosses_normPair_right_iff {n : ℕ} (a b : Fin n) (q : Fin n × Fin n) :
    CyclicCrosses a b (normPair q).1 (normPair q).2 ↔ CyclicCrosses a b q.1 q.2 := by
  unfold normPair
  split_ifs
  · exact Iff.rfl
  · rw [CyclicCrosses_def, CyclicCrosses_def]; tauto

private def diag6Table : Fin 9 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)]

private theorem diag6Table_complete (e : Sym2 (Fin 6)) (hne1 : edgeCyclicLen e ≠ 1)
    (hnd : ¬ e.IsDiag) : ∃ i : Fin 9, e = s((diag6Table i).1, (diag6Table i).2) := by
  induction e using Sym2.ind with
  | _ u v =>
    revert u v
    decide

private def pairEqSet {α : Type*} (a b x y : α) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

private theorem pairEqSet_iff_finset {α : Type*} [DecidableEq α] (a b x y : α) :
    pairEqSet a b x y ↔ ({a, b} : Finset α) = {x, y} := by
  unfold pairEqSet
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm a b
  · intro h
    have ha : a ∈ ({x, y} : Finset α) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({x, y} : Finset α) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hx : x ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ ({a, b} : Finset α) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb hx hy
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      subst_vars <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

private def tripleEqSet {α : Type*} (a b c x y z : α) : Prop :=
  (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
  (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
  (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)

private theorem tripleEqSet_to_finset {α : Type*} [DecidableEq α] {a b c x y z : α}
    (h : tripleEqSet a b c x y z) : ({a, b, c} : Finset α) = {x, y, z} := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private def applyDih6 (s : Fin 6) (rfl_b : Bool) (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  let g := fun x : Fin 6 ↦ finShift s.val (if rfl_b then finReflect x else x)
  normPair (g p.1, g p.2)

private theorem dih6_comp (s₁ s₂ : Fin 6) (b₁ b₂ : Bool) :
    ∃ s : Fin 6,
      (∀ p : Fin 6 × Fin 6, applyDih6 s₂ b₂ (applyDih6 s₁ b₁ p) = applyDih6 s false p) ∨
      (∀ p : Fin 6 × Fin 6, applyDih6 s₂ b₂ (applyDih6 s₁ b₁ p) = applyDih6 s true p) := by
  have hpt : ∀ (s₁ s₂ : Fin 6) (b₁ b₂ : Bool),
      ∃ s : Fin 6,
        (∀ x : Fin 6,
          finShift s₂.val (if b₂ then finReflect (finShift s₁.val (if b₁ then finReflect x else x))
            else finShift s₁.val (if b₁ then finReflect x else x)) = finShift s.val x) ∨
        (∀ x : Fin 6,
          finShift s₂.val (if b₂ then finReflect (finShift s₁.val (if b₁ then finReflect x else x))
            else finShift s₁.val (if b₁ then finReflect x else x)) =
            finShift s.val (finReflect x)) := by
    intro a₁ a₂ c₁ c₂
    revert a₁ a₂ c₁ c₂
    decide
  obtain ⟨s, hs⟩ := hpt s₁ s₂ b₁ b₂
  refine ⟨s, ?_⟩
  rcases hs with h | h
  · left
    intro p
    unfold applyDih6
    dsimp only
    have h1 : normPair (finShift s₁.val (if b₁ then finReflect p.1 else p.1),
        finShift s₁.val (if b₁ then finReflect p.2 else p.2)) =
        (finShift s₁.val (if b₁ then finReflect p.1 else p.1),
         finShift s₁.val (if b₁ then finReflect p.2 else p.2)) ∨
        normPair (finShift s₁.val (if b₁ then finReflect p.1 else p.1),
        finShift s₁.val (if b₁ then finReflect p.2 else p.2)) =
        (finShift s₁.val (if b₁ then finReflect p.2 else p.2),
         finShift s₁.val (if b₁ then finReflect p.1 else p.1)) := by
      unfold normPair; split_ifs <;> simp
    rcases h1 with h1 | h1
    · rw [h1, h p.1, h p.2]; rfl
    · rw [h1, h p.1, h p.2]
      exact (normPair_mk_eq_iff _ _).mpr Sym2.eq_swap
  · right
    intro p
    unfold applyDih6
    dsimp only
    have h1 : normPair (finShift s₁.val (if b₁ then finReflect p.1 else p.1),
        finShift s₁.val (if b₁ then finReflect p.2 else p.2)) =
        (finShift s₁.val (if b₁ then finReflect p.1 else p.1),
         finShift s₁.val (if b₁ then finReflect p.2 else p.2)) ∨
        normPair (finShift s₁.val (if b₁ then finReflect p.1 else p.1),
        finShift s₁.val (if b₁ then finReflect p.2 else p.2)) =
        (finShift s₁.val (if b₁ then finReflect p.2 else p.2),
         finShift s₁.val (if b₁ then finReflect p.1 else p.1)) := by
      unfold normPair; split_ifs <;> simp
    rcases h1 with h1 | h1
    · rw [h1, h p.1, h p.2]; rfl
    · rw [h1, h p.1, h p.2]
      exact (normPair_mk_eq_iff _ _).mpr Sym2.eq_swap

private theorem diag6_first_canon (a : Fin 9) :
    ∃ s : Fin 6,
      (applyDih6 s false (diag6Table a) = (0, 2) ∨
       applyDih6 s false (diag6Table a) = (0, 3)) ∨
      (applyDih6 s true (diag6Table a) = (0, 2) ∨
       applyDih6 s true (diag6Table a) = (0, 3)) := by
  unfold applyDih6
  dsimp only
  revert a
  decide

private def tripleEqBool (a b c x y z : Fin 6 × Fin 6) : Bool :=
  (decide (a = x) && decide (b = y) && decide (c = z)) ||
  (decide (a = x) && decide (b = z) && decide (c = y)) ||
  (decide (a = y) && decide (b = x) && decide (c = z)) ||
  (decide (a = y) && decide (b = z) && decide (c = x)) ||
  (decide (a = z) && decide (b = x) && decide (c = y)) ||
  (decide (a = z) && decide (b = y) && decide (c = x))

private theorem tripleEqBool_spec {a b c x y z : Fin 6 × Fin 6}
    (h : tripleEqBool a b c x y z = true) : tripleEqSet a b c x y z := by
  unfold tripleEqBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold tripleEqSet
  tauto

private def inOpenCwArcBool (a b x : Fin 6) : Bool :=
  decide (0 < cwDist a x) && decide (cwDist a x < cwDist a b)

private def cyclicCrossesBool (a b c d : Fin 6) : Bool :=
  (inOpenCwArcBool a b c && inOpenCwArcBool b a d) ||
  (inOpenCwArcBool a b d && inOpenCwArcBool b a c)

private theorem cyclicCrossesBool_eq_true_iff (a b c d : Fin 6) :
    cyclicCrossesBool a b c d = true ↔ CyclicCrosses a b c d := by
  unfold cyclicCrossesBool inOpenCwArcBool
  simp only [CyclicCrosses_def, InOpenCwArc_def, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]

private def diag6CanonCheck (p₀ : Fin 6 × Fin 6) (b c : Fin 9) : Bool :=
  let pb₀ := normPair (diag6Table b)
  let pc₀ := normPair (diag6Table c)
  if decide (p₀ = pb₀) || decide (p₀ = pc₀) || decide (pb₀ = pc₀) then true
  else if cyclicCrossesBool p₀.1 p₀.2 (diag6Table b).1 (diag6Table b).2 ||
      cyclicCrossesBool p₀.1 p₀.2 (diag6Table c).1 (diag6Table c).2 ||
      cyclicCrossesBool (diag6Table b).1 (diag6Table b).2
        (diag6Table c).1 (diag6Table c).2 then true
  else
    (List.finRange 6).any fun s ↦
      (let pa := applyDih6 s false p₀
       let pb := applyDih6 s false (diag6Table b)
       let pc := applyDih6 s false (diag6Table c)
       tripleEqBool pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ||
       tripleEqBool pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ||
       tripleEqBool pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) ||
      (let pa := applyDih6 s true p₀
       let pb := applyDih6 s true (diag6Table b)
       let pc := applyDih6 s true (diag6Table c)
       tripleEqBool pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ||
       tripleEqBool pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ||
       tripleEqBool pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0)))

private theorem diag6CanonCheck_sound {p₀ : Fin 6 × Fin 6} {b c : Fin 9}
    (hchk : diag6CanonCheck p₀ b c = true)
    (hab : p₀ ≠ normPair (diag6Table b))
    (hac : p₀ ≠ normPair (diag6Table c))
    (hbc : normPair (diag6Table b) ≠ normPair (diag6Table c))
    (hnc1 : ¬ CyclicCrosses p₀.1 p₀.2 (diag6Table b).1 (diag6Table b).2)
    (hnc2 : ¬ CyclicCrosses p₀.1 p₀.2 (diag6Table c).1 (diag6Table c).2)
    (hnc3 : ¬ CyclicCrosses (diag6Table b).1 (diag6Table b).2
      (diag6Table c).1 (diag6Table c).2) :
    ∃ s : Fin 6,
      (let pa := applyDih6 s false p₀
       let pb := applyDih6 s false (diag6Table b)
       let pc := applyDih6 s false (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) ∨
      (let pa := applyDih6 s true p₀
       let pb := applyDih6 s true (diag6Table b)
       let pc := applyDih6 s true (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) := by
  unfold diag6CanonCheck at hchk
  dsimp only at hchk
  have h1 : (decide (p₀ = normPair (diag6Table b)) ||
      decide (p₀ = normPair (diag6Table c)) ||
      decide (normPair (diag6Table b) = normPair (diag6Table c))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨hab, hac⟩, hbc⟩
  have h2 : (cyclicCrossesBool p₀.1 p₀.2 (diag6Table b).1 (diag6Table b).2 ||
      cyclicCrossesBool p₀.1 p₀.2 (diag6Table c).1 (diag6Table c).2 ||
      cyclicCrossesBool (diag6Table b).1 (diag6Table b).2
        (diag6Table c).1 (diag6Table c).2) = false := by
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Bool.or_eq_true, cyclicCrossesBool_eq_true_iff]
    tauto
  rw [h1, h2] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true] at hchk
  obtain ⟨s, hs⟩ := hchk
  refine ⟨s, ?_⟩
  rcases hs with ((h | h) | h) | ((h | h) | h)
  · exact Or.inl (Or.inl (tripleEqBool_spec h))
  · exact Or.inl (Or.inr (Or.inl (tripleEqBool_spec h)))
  · exact Or.inl (Or.inr (Or.inr (tripleEqBool_spec h)))
  · exact Or.inr (Or.inl (tripleEqBool_spec h))
  · exact Or.inr (Or.inr (Or.inl (tripleEqBool_spec h)))
  · exact Or.inr (Or.inr (Or.inr (tripleEqBool_spec h)))

private theorem diag6_canon_02 (b c : Fin 9)
    (hab : (0, 2) ≠ normPair (diag6Table b))
    (hac : (0, 2) ≠ normPair (diag6Table c))
    (hbc : normPair (diag6Table b) ≠ normPair (diag6Table c))
    (hnc1 : ¬ CyclicCrosses 0 2 (diag6Table b).1 (diag6Table b).2)
    (hnc2 : ¬ CyclicCrosses 0 2 (diag6Table c).1 (diag6Table c).2)
    (hnc3 : ¬ CyclicCrosses (diag6Table b).1 (diag6Table b).2
      (diag6Table c).1 (diag6Table c).2) :
    ∃ s : Fin 6,
      (let pa := applyDih6 s false (0, 2)
       let pb := applyDih6 s false (diag6Table b)
       let pc := applyDih6 s false (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) ∨
      (let pa := applyDih6 s true (0, 2)
       let pb := applyDih6 s true (diag6Table b)
       let pc := applyDih6 s true (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) := by
  have hall : ∀ b c : Fin 9, diag6CanonCheck (0, 2) b c = true := by decide
  exact diag6CanonCheck_sound (hall b c) hab hac hbc hnc1 hnc2 hnc3

private theorem diag6_canon_03 (b c : Fin 9)
    (hab : (0, 3) ≠ normPair (diag6Table b))
    (hac : (0, 3) ≠ normPair (diag6Table c))
    (hbc : normPair (diag6Table b) ≠ normPair (diag6Table c))
    (hnc1 : ¬ CyclicCrosses 0 3 (diag6Table b).1 (diag6Table b).2)
    (hnc2 : ¬ CyclicCrosses 0 3 (diag6Table c).1 (diag6Table c).2)
    (hnc3 : ¬ CyclicCrosses (diag6Table b).1 (diag6Table b).2
      (diag6Table c).1 (diag6Table c).2) :
    ∃ s : Fin 6,
      (let pa := applyDih6 s false (0, 3)
       let pb := applyDih6 s false (diag6Table b)
       let pc := applyDih6 s false (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) ∨
      (let pa := applyDih6 s true (0, 3)
       let pb := applyDih6 s true (diag6Table b)
       let pc := applyDih6 s true (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) := by
  have hall : ∀ b c : Fin 9, diag6CanonCheck (0, 3) b c = true := by decide
  exact diag6CanonCheck_sound (hall b c) hab hac hbc hnc1 hnc2 hnc3

private theorem dihedral_orbit_fin6_prod (a b c : Fin 9)
    (hab : normPair (diag6Table a) ≠ normPair (diag6Table b))
    (hac : normPair (diag6Table a) ≠ normPair (diag6Table c))
    (hbc : normPair (diag6Table b) ≠ normPair (diag6Table c))
    (hnc1 : ¬ CyclicCrosses (diag6Table a).1 (diag6Table a).2
      (diag6Table b).1 (diag6Table b).2)
    (hnc2 : ¬ CyclicCrosses (diag6Table a).1 (diag6Table a).2
      (diag6Table c).1 (diag6Table c).2)
    (hnc3 : ¬ CyclicCrosses (diag6Table b).1 (diag6Table b).2
      (diag6Table c).1 (diag6Table c).2) :
    ∃ s : Fin 6,
      (let pa := applyDih6 s false (diag6Table a)
       let pb := applyDih6 s false (diag6Table b)
       let pc := applyDih6 s false (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) ∨
      (let pa := applyDih6 s true (diag6Table a)
       let pb := applyDih6 s true (diag6Table b)
       let pc := applyDih6 s true (diag6Table c)
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
       tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) := by
  obtain ⟨s₁, h1⟩ := diag6_first_canon a
  have hex₁ : ∃ b₁ : Bool, applyDih6 s₁ b₁ (diag6Table a) = (0, 2) ∨
      applyDih6 s₁ b₁ (diag6Table a) = (0, 3) := by
    rcases h1 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨b₁, ha_canon⟩ := hex₁
  have dih_inj : ∀ {p q : Fin 6 × Fin 6},
      normPair p ≠ normPair q → applyDih6 s₁ b₁ p ≠ applyDih6 s₁ b₁ q := by
    intro p q hpq heq
    apply hpq
    unfold applyDih6 at heq
    dsimp only at heq
    rw [normPair_mk_eq_iff] at heq ⊢
    let f : Fin 6 ≃ Fin 6 :=
      if b₁ then (finReflectEquiv 6).trans (finShiftEquiv 6 s₁.val) else finShiftEquiv 6 s₁.val
    have hf_apply : ∀ x : Fin 6, f x = finShift s₁.val (if b₁ then finReflect x else x) := by
      intro x; cases b₁ <;> rfl
    have heq' : Sym2.map f s(p.1, p.2) = Sym2.map f s(q.1, q.2) := by
      simpa [hf_apply] using heq
    exact Sym2.map.injective f.injective heq'
  have dih_nc : ∀ {p q : Fin 6 × Fin 6},
      ¬ CyclicCrosses p.1 p.2 q.1 q.2 →
      ¬ CyclicCrosses (applyDih6 s₁ b₁ p).1 (applyDih6 s₁ b₁ p).2
        (applyDih6 s₁ b₁ q).1 (applyDih6 s₁ b₁ q).2 := by
    intro p q hnc hc
    apply hnc
    unfold applyDih6 at hc
    dsimp only at hc
    have hc' := (cyclicCrosses_normPair_iff _ _).mp hc
    rw [cyclicCrosses_finShift] at hc'
    cases b₁
    · exact hc'
    · exact (cyclicCrosses_finReflect _ _ _ _).mp hc'
  have hb_ex : ∃ b' : Fin 9, applyDih6 s₁ b₁ (diag6Table b) = normPair (diag6Table b') := by
    have hne1 : edgeCyclicLen s((applyDih6 s₁ b₁ (diag6Table b)).1,
        (applyDih6 s₁ b₁ (diag6Table b)).2) ≠ 1 := by
      have : ∀ (s : Fin 6) (rfl_b : Bool) (i : Fin 9),
          edgeCyclicLen s((applyDih6 s rfl_b (diag6Table i)).1,
            (applyDih6 s rfl_b (diag6Table i)).2) ≠ 1 := by
        intro s rfl_b i; unfold applyDih6; dsimp only; revert s rfl_b i; decide
      exact this s₁ b₁ b
    have hnd : ¬ (s((applyDih6 s₁ b₁ (diag6Table b)).1,
        (applyDih6 s₁ b₁ (diag6Table b)).2)).IsDiag := by
      have : ∀ (s : Fin 6) (rfl_b : Bool) (i : Fin 9),
          ¬ (s((applyDih6 s rfl_b (diag6Table i)).1,
            (applyDih6 s rfl_b (diag6Table i)).2)).IsDiag := by
        intro s rfl_b i; unfold applyDih6; dsimp only; revert s rfl_b i; decide
      exact this s₁ b₁ b
    obtain ⟨b', hb'⟩ := diag6Table_complete _ hne1 hnd
    refine ⟨b', ?_⟩
    unfold applyDih6
    dsimp only
    rw [← normPair_idem (finShift s₁.val (if b₁ then finReflect (diag6Table b).1
      else (diag6Table b).1), finShift s₁.val (if b₁ then finReflect (diag6Table b).2
      else (diag6Table b).2)), normPair_mk_eq_iff]
    exact hb'
  have hc_ex : ∃ c' : Fin 9, applyDih6 s₁ b₁ (diag6Table c) = normPair (diag6Table c') := by
    have hne1 : edgeCyclicLen s((applyDih6 s₁ b₁ (diag6Table c)).1,
        (applyDih6 s₁ b₁ (diag6Table c)).2) ≠ 1 := by
      have : ∀ (s : Fin 6) (rfl_b : Bool) (i : Fin 9),
          edgeCyclicLen s((applyDih6 s rfl_b (diag6Table i)).1,
            (applyDih6 s rfl_b (diag6Table i)).2) ≠ 1 := by
        intro s rfl_b i; unfold applyDih6; dsimp only; revert s rfl_b i; decide
      exact this s₁ b₁ c
    have hnd : ¬ (s((applyDih6 s₁ b₁ (diag6Table c)).1,
        (applyDih6 s₁ b₁ (diag6Table c)).2)).IsDiag := by
      have : ∀ (s : Fin 6) (rfl_b : Bool) (i : Fin 9),
          ¬ (s((applyDih6 s rfl_b (diag6Table i)).1,
            (applyDih6 s rfl_b (diag6Table i)).2)).IsDiag := by
        intro s rfl_b i; unfold applyDih6; dsimp only; revert s rfl_b i; decide
      exact this s₁ b₁ c
    obtain ⟨c', hc'⟩ := diag6Table_complete _ hne1 hnd
    refine ⟨c', ?_⟩
    unfold applyDih6
    dsimp only
    rw [← normPair_idem (finShift s₁.val (if b₁ then finReflect (diag6Table c).1
      else (diag6Table c).1), finShift s₁.val (if b₁ then finReflect (diag6Table c).2
      else (diag6Table c).2)), normPair_mk_eq_iff]
    exact hc'
  obtain ⟨b', hb'⟩ := hb_ex
  obtain ⟨c', hc'⟩ := hc_ex
  have hnc_b' : ∀ {p : Fin 6 × Fin 6},
      ¬ CyclicCrosses p.1 p.2 (applyDih6 s₁ b₁ (diag6Table b)).1
        (applyDih6 s₁ b₁ (diag6Table b)).2 →
      ¬ CyclicCrosses p.1 p.2 (diag6Table b').1 (diag6Table b').2 := by
    intro p hnc
    rw [hb'] at hnc
    rwa [cyclicCrosses_normPair_right_iff] at hnc
  have hnc_c' : ∀ {p : Fin 6 × Fin 6},
      ¬ CyclicCrosses p.1 p.2 (applyDih6 s₁ b₁ (diag6Table c)).1
        (applyDih6 s₁ b₁ (diag6Table c)).2 →
      ¬ CyclicCrosses p.1 p.2 (diag6Table c').1 (diag6Table c').2 := by
    intro p hnc
    rw [hc'] at hnc
    rwa [cyclicCrosses_normPair_right_iff] at hnc
  have hnc_b'c' : ¬ CyclicCrosses (diag6Table b').1 (diag6Table b').2
      (diag6Table c').1 (diag6Table c').2 := by
    have h1 := dih_nc hnc3
    rw [hb', hc'] at h1
    exact fun hc ↦ h1 ((cyclicCrosses_normPair_iff (diag6Table b') (diag6Table c')).mpr hc)
  have finish_step : ∀ {p₀ : Fin 6 × Fin 6},
      applyDih6 s₁ b₁ (diag6Table a) = p₀ →
      (∃ s₂ : Fin 6,
        (let pa := applyDih6 s₂ false p₀
         let pb := applyDih6 s₂ false (diag6Table b')
         let pc := applyDih6 s₂ false (diag6Table c')
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) ∨
        (let pa := applyDih6 s₂ true p₀
         let pb := applyDih6 s₂ true (diag6Table b')
         let pc := applyDih6 s₂ true (diag6Table c')
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0)))) →
      ∃ s : Fin 6,
        (let pa := applyDih6 s false (diag6Table a)
         let pb := applyDih6 s false (diag6Table b)
         let pc := applyDih6 s false (diag6Table c)
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) ∨
        (let pa := applyDih6 s true (diag6Table a)
         let pb := applyDih6 s true (diag6Table b)
         let pc := applyDih6 s true (diag6Table c)
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
         tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0))) := by
    intro p₀ hp₀ ⟨s₂, h2⟩
    have hex₂ : ∃ b₂ : Bool,
        let pa := applyDih6 s₂ b₂ p₀
        let pb := applyDih6 s₂ b₂ (diag6Table b')
        let pc := applyDih6 s₂ b₂ (diag6Table c')
        tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
        tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
        tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0)) := by
      rcases h2 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b₂, h2'⟩ := hex₂
    obtain ⟨s, hs⟩ := dih6_comp s₁ s₂ b₁ b₂
    have apply_norm : ∀ p : Fin 6 × Fin 6, applyDih6 s₂ b₂ (normPair p) = applyDih6 s₂ b₂ p := by
      intro p
      unfold applyDih6
      dsimp only
      rw [normPair_mk_eq_iff]
      have hsym : s((normPair p).1, (normPair p).2) = s(p.1, p.2) :=
        (normPair_mk_eq_iff (normPair p) p).mp (normPair_idem p)
      let f : Fin 6 ≃ Fin 6 :=
        if b₂ then (finReflectEquiv 6).trans (finShiftEquiv 6 s₂.val) else finShiftEquiv 6 s₂.val
      have hf_apply : ∀ x : Fin 6, f x = finShift s₂.val (if b₂ then finReflect x else x) := by
        intro x; cases b₂ <;> rfl
      have hmap := congrArg (Sym2.map f) hsym
      simpa [hf_apply] using hmap
    refine ⟨s, ?_⟩
    rcases hs with hs | hs
    · left
      dsimp only
      rw [← hs, ← hs, ← hs, hp₀, hb', hc', apply_norm, apply_norm]
      exact h2'
    · right
      dsimp only
      rw [← hs, ← hs, ← hs, hp₀, hb', hc', apply_norm, apply_norm]
      exact h2'
  rcases ha_canon with ha02 | ha03
  · refine finish_step ha02 (diag6_canon_02 b' c' ?_ ?_ ?_ ?_ ?_ hnc_b'c')
    · rw [← ha02, ← hb']; exact dih_inj hab
    · rw [← ha02, ← hc']; exact dih_inj hac
    · rw [← hb', ← hc']; exact dih_inj hbc
    · exact hnc_b' (ha02 ▸ dih_nc hnc1)
    · exact hnc_c' (ha02 ▸ dih_nc hnc2)
  · refine finish_step ha03 (diag6_canon_03 b' c' ?_ ?_ ?_ ?_ ?_ hnc_b'c')
    · rw [← ha03, ← hb']; exact dih_inj hab
    · rw [← ha03, ← hc']; exact dih_inj hac
    · rw [← hb', ← hc']; exact dih_inj hbc
    · exact hnc_b' (ha03 ▸ dih_nc hnc1)
    · exact hnc_c' (ha03 ▸ dih_nc hnc2)

private theorem dihedral_orbit_fin6 (a b c : Fin 9)
    (hab : s((diag6Table a).1, (diag6Table a).2) ≠ s((diag6Table b).1, (diag6Table b).2))
    (hac : s((diag6Table a).1, (diag6Table a).2) ≠ s((diag6Table c).1, (diag6Table c).2))
    (hbc : s((diag6Table b).1, (diag6Table b).2) ≠ s((diag6Table c).1, (diag6Table c).2))
    (hnc1 : ¬ CyclicCrosses (diag6Table a).1 (diag6Table a).2
      (diag6Table b).1 (diag6Table b).2)
    (hnc2 : ¬ CyclicCrosses (diag6Table a).1 (diag6Table a).2
      (diag6Table c).1 (diag6Table c).2)
    (hnc3 : ¬ CyclicCrosses (diag6Table b).1 (diag6Table b).2
      (diag6Table c).1 (diag6Table c).2) :
    ∃ s : Fin 6, ∃ rfl_b : Bool,
      let g := fun x : Fin 6 ↦ finShift s.val (if rfl_b then finReflect x else x)
      let img : Finset (Sym2 (Fin 6)) :=
        {s(g (diag6Table a).1, g (diag6Table a).2),
         s(g (diag6Table b).1, g (diag6Table b).2),
         s(g (diag6Table c).1, g (diag6Table c).2)}
      img = theta3Chords ∨ img = theta4Chords ∨ img = theta5Chords := by
  classical
  have hab' : normPair (diag6Table a) ≠ normPair (diag6Table b) :=
    fun h ↦ hab ((normPair_mk_eq_iff _ _).mp h)
  have hac' : normPair (diag6Table a) ≠ normPair (diag6Table c) :=
    fun h ↦ hac ((normPair_mk_eq_iff _ _).mp h)
  have hbc' : normPair (diag6Table b) ≠ normPair (diag6Table c) :=
    fun h ↦ hbc ((normPair_mk_eq_iff _ _).mp h)
  obtain ⟨s, hprod⟩ := dihedral_orbit_fin6_prod a b c hab' hac' hbc' hnc1 hnc2 hnc3
  have hex : ∃ rfl_b : Bool,
      let pa := applyDih6 s rfl_b (diag6Table a)
      let pb := applyDih6 s rfl_b (diag6Table b)
      let pc := applyDih6 s rfl_b (diag6Table c)
      tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 5)) (normPair (3, 5)) ∨
      tripleEqSet pa pb pc (normPair (0, 2)) (normPair (0, 3)) (normPair (0, 4)) ∨
      tripleEqSet pa pb pc (normPair (0, 2)) (normPair (2, 4)) (normPair (4, 0)) := by
    rcases hprod with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨rfl_b, hnorm⟩ := hex
  refine ⟨s, rfl_b, ?_⟩
  dsimp only [applyDih6] at hnorm ⊢
  let g := fun x : Fin 6 ↦ finShift s.val (if rfl_b then finReflect x else x)
  have hpair_img : ∀ p : Fin 6 × Fin 6,
      s(p.1, p.2) = s((normPair p).1, (normPair p).2) := by
    intro p
    unfold normPair
    split_ifs
    · rfl
    · exact Sym2.eq_swap
  have himg_eq :
      ({s(g (diag6Table a).1, g (diag6Table a).2),
        s(g (diag6Table b).1, g (diag6Table b).2),
        s(g (diag6Table c).1, g (diag6Table c).2)} : Finset (Sym2 (Fin 6))) =
        ({normPair (g (diag6Table a).1, g (diag6Table a).2),
          normPair (g (diag6Table b).1, g (diag6Table b).2),
          normPair (g (diag6Table c).1, g (diag6Table c).2)} :
            Finset (Fin 6 × Fin 6)).image (fun p ↦ s(p.1, p.2)) := by
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [← hpair_img (g (diag6Table a).1, g (diag6Table a).2),
      ← hpair_img (g (diag6Table b).1, g (diag6Table b).2),
      ← hpair_img (g (diag6Table c).1, g (diag6Table c).2)]
  have hth3_eq : theta3Chords =
      ({normPair (0, 2), normPair (2, 5), normPair (3, 5)} : Finset (Fin 6 × Fin 6)).image
        (fun p ↦ s(p.1, p.2)) := by
    rw [theta3Chords_def]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [← hpair_img (0, 2), ← hpair_img (2, 5), ← hpair_img (3, 5)]
  have hth4_eq : theta4Chords =
      ({normPair (0, 2), normPair (0, 3), normPair (0, 4)} : Finset (Fin 6 × Fin 6)).image
        (fun p ↦ s(p.1, p.2)) := by
    rw [theta4Chords_def]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [← hpair_img (0, 2), ← hpair_img (0, 3), ← hpair_img (0, 4)]
  have hth5_eq : theta5Chords =
      ({normPair (0, 2), normPair (2, 4), normPair (4, 0)} : Finset (Fin 6 × Fin 6)).image
        (fun p ↦ s(p.1, p.2)) := by
    rw [theta5Chords_def]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [← hpair_img (0, 2), ← hpair_img (2, 4), ← hpair_img (4, 0)]
  rw [himg_eq, hth3_eq, hth4_eq, hth5_eq]
  rcases hnorm with h | h | h
  · left; exact congrArg _ (tripleEqSet_to_finset h)
  · right; left; exact congrArg _ (tripleEqSet_to_finset h)
  · right; right; exact congrArg _ (tripleEqSet_to_finset h)

private def c5Table : Fin 5 → Fin 5 × Fin 5 :=
  ![(0, 2), (1, 3), (2, 4), (3, 0), (4, 1)]

private theorem dihedral_orbit_fin5_prod (i j : Fin 5)
    (hij : normPair (c5Table i) ≠ normPair (c5Table j))
    (hnc : ¬ CyclicCrosses (c5Table i).1 (c5Table i).2 (c5Table j).1 (c5Table j).2) :
    ∃ s : Fin 5,
      (let g := fun x : Fin 5 ↦ finShift s.val x
       pairEqSet (normPair (g (c5Table i).1, g (c5Table i).2))
         (normPair (g (c5Table j).1, g (c5Table j).2))
         (normPair (0, 2)) (normPair (0, 3))) ∨
      (let g := fun x : Fin 5 ↦ finShift s.val (finReflect x)
       pairEqSet (normPair (g (c5Table i).1, g (c5Table i).2))
         (normPair (g (c5Table j).1, g (c5Table j).2))
         (normPair (0, 2)) (normPair (0, 3))) := by
  dsimp only
  simp only [CyclicCrosses_def, InOpenCwArc_def] at hnc
  unfold pairEqSet
  revert i j
  decide

/-- **Proposition 7 (`prop:Theta5`, full classification)**: Every convex-packable plane CGG `G` on
`k ≥ 3` vertices containing the outer Hamiltonian cycle `C_k` is convex-isomorphic to one of `C_3`,
`C_4`, `Θ₁`, `Θ₂`, `Θ₃`, or `Θ₄`. -/
theorem plane_hamiltonian_cgg_classification {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph (Fin k)}
    (hplane : IsPlaneCGG G) (hham : convexCycle k ≤ G) (hpack : IsConvexPackable G) :
    (∃ (_ : k = 3), AreConvexIso G (convexCycle 3)) ∨
    (∃ (_ : k = 4), AreConvexIso G (convexCycle 4)) ∨
    (∃ (_ : k = 4), AreConvexIso G theta1) ∨
    (∃ (_ : k = 5), AreConvexIso G theta2) ∨
    (∃ (_ : k = 6), AreConvexIso G theta3) ∨
    (∃ (_ : k = 6), AreConvexIso G theta4) := by
  classical
  have hcyc_convex : IsConvexEdgeSet G (convexCycle k).edgeFinset :=
    isConvexEdgeSet_of_isExtremalPair
      (fun e he ↦ SimpleGraph.edgeSet_mono hham (SimpleGraph.mem_edgeFinset.mp he))
      (fun e he ↦ by
        have hmem := SimpleGraph.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ u v => exact hmem.2.2)
  have hcard_cyc : (convexCycle k).edgeFinset.card = k := cggEdgeCount_convexCycle hk
  have hsq_le : k ^ 2 ≤ 4 * cggEdgeCount G := by
    by_contra hgt
    rw [not_le] at hgt
    have hgt' : 4 * cggEdgeCount G < (convexCycle k).edgeFinset.card ^ 2 := by
      rw [hcard_cyc]; exact hgt
    exact not_isConvexPackable_of_card_sq_gt hcyc_convex hgt' hpack
  have hedge_le : cggEdgeCount G ≤ 2 * k - 3 :=
    cggEdgeCount_le_two_mul_sub_three_of_isPlaneCGG hk hplane
  have hk_le6 : k ≤ 6 := by
    by_contra hgt
    have hk7 : 7 ≤ k := by omega
    have hsub_le : 3 ≤ 2 * k := by omega
    have h1 : 4 * cggEdgeCount G ≤ 4 * (2 * k - 3) := by omega
    have h2 : 4 * (2 * k - 3) < k ^ 2 := by
      zify [hsub_le] at hk7 ⊢
      nlinarith
    omega
  have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have heq : G = convexCycle 3 := by
      refine le_antisymm (fun u v huv ↦ ?_) hham
      have hne : u ≠ v := huv.ne
      refine ⟨by omega, hne, ?_⟩
      rw [IsExtremalPair_def, cyclicLen_def, cwDist_def, cwDist_def]
      rcases u with ⟨_ | _ | _ | u, hu⟩ <;> rcases v with ⟨_ | _ | _ | v, hv⟩ <;>
        simp_all <;> omega
    subst heq
    exact AreConvexIso.refl _
  · right
    have hedge_ge4 : 4 ≤ cggEdgeCount G := by
      have hle := Finset.card_le_card (SimpleGraph.edgeFinset_mono hham)
      change (convexCycle 4).edgeFinset.card ≤ G.edgeFinset.card at hle
      have hc4_cyc : (convexCycle 4).edgeFinset.card = 4 := cggEdgeCount_convexCycle (by omega)
      change 4 ≤ G.edgeFinset.card
      omega
    have hedge_le5 : cggEdgeCount G ≤ 5 := by omega
    have h45 : cggEdgeCount G = 4 ∨ cggEdgeCount G = 5 := by omega
    rcases h45 with hc4 | hc5
    · left
      refine ⟨rfl, ?_⟩
      have heq : G = convexCycle 4 := by
        have hsub : (convexCycle 4).edgeFinset ⊆ G.edgeFinset :=
          SimpleGraph.edgeFinset_mono hham
        have hc4' : G.edgeFinset.card = 4 := by
          rw [cggEdgeCount_eq_card_edgeFinset] at hc4; exact hc4
        have heq_set : (convexCycle 4).edgeFinset = G.edgeFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard_cyc, hc4'])
        ext u v
        change s(u, v) ∈ G.edgeSet ↔ s(u, v) ∈ (convexCycle 4).edgeSet
        rw [← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, heq_set]
      subst heq
      exact AreConvexIso.refl _
    · right; left
      refine ⟨rfl, ?_⟩
      have hc5' : G.edgeFinset.card = 5 := by
        rw [cggEdgeCount_eq_card_edgeFinset] at hc5; exact hc5
      have h02_or_13 : G.Adj 0 2 ∨ G.Adj 1 3 := by
        by_contra hneither
        push Not at hneither
        have hle : G ≤ convexCycle 4 := by
          intro u v huv
          by_cases hext : IsExtremalPair u v
          · exact ⟨by omega, huv.ne, hext⟩
          · exfalso
            rw [IsExtremalPair_def, cyclicLen_def, cwDist_def, cwDist_def] at hext
            fin_cases u <;> fin_cases v <;>
              (dsimp only at hext huv ⊢
               simp only [Fin.reduceFinMk] at hext huv ⊢
               first
               | exact G.ne_of_adj huv rfl
               | exact hext (by decide)
               | exact hneither.1 huv
               | exact hneither.2 huv
               | exact hneither.1 huv.symm
               | exact hneither.2 huv.symm)
        have hle4 : G.edgeFinset.card ≤ 4 :=
          (Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)).trans_eq hcard_cyc
        omega
      rcases h02_or_13 with h02 | h13
      · have heq : G = theta1 := by
          have hsub : theta1.edgeFinset ⊆ G.edgeFinset := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with
            | _ u v =>
              change theta1.Adj u v at he
              rw [theta1_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at he
              rcases he with he | ⟨he, _⟩
              · exact hham he
              · simp only [theta1Chords_def, Finset.coe_singleton, Set.mem_singleton_iff,
                  Sym2.eq_iff] at he
                rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h02
                · exact h02.symm
          have hth1_card : theta1.edgeFinset.card = 5 := cggEdgeCount_theta1
          have heq_set : theta1.edgeFinset = G.edgeFinset :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hth1_card, hc5'])
          ext u v
          change s(u, v) ∈ G.edgeSet ↔ s(u, v) ∈ theta1.edgeSet
          rw [← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, heq_set]
        subst heq
        exact AreConvexIso.refl _
      · have heq_shift : G.map (finShiftEquiv 4 1).toEmbedding = theta1 := by
          set G' := G.map (finShiftEquiv 4 1).toEmbedding
          have hham' : convexCycle 4 ≤ G' := by
            intro u v huv
            rw [SimpleGraph.map_adj]
            refine ⟨finShift 3 u, finShift 3 v, hham ?_, ?_, ?_⟩
            · rw [convexCycle_adj_iff] at huv ⊢
              refine ⟨huv.1, ?_, ?_⟩
              · intro h
                exact huv.2.1 ((finShift_injective 3) h)
              · rw [IsExtremalPair_def] at huv ⊢
                simpa [cyclicLen_finShift] using huv.2.2
            · clear hham huv; revert u v; decide
            · clear hham huv; revert u v; decide
          have h02' : G'.Adj 0 2 := by
            rw [SimpleGraph.map_adj]
            refine ⟨3, 1, h13.symm, ?_, ?_⟩
            · decide
            · decide
          have hsub : theta1.edgeFinset ⊆ G'.edgeFinset := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with
            | _ u v =>
              change theta1.Adj u v at he
              rw [theta1_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at he
              rcases he with he | ⟨he, _⟩
              · exact hham' he
              · simp only [theta1Chords_def, Finset.coe_singleton, Set.mem_singleton_iff,
                  Sym2.eq_iff] at he
                rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h02'
                · exact h02'.symm
          have hcG' : G'.edgeFinset.card = 5 := by
            have hcard_map : G'.edgeFinset.card = G.edgeFinset.card := by
              refine Finset.card_bij (fun e _ ↦ Sym2.map (finShiftEquiv 4 1).symm e) ?_ ?_ ?_
              · intro e he
                rw [SimpleGraph.mem_edgeFinset] at he ⊢
                induction e using Sym2.ind with
                | _ a b =>
                  change G'.Adj a b at he
                  rw [SimpleGraph.map_adj] at he
                  rcases he with ⟨u, v, huv, rfl, rfl⟩
                  have hsymm : ∀ x : Fin 4, (finShiftEquiv 4 1).symm (finShift 1 x) = x := by
                    intro x; revert x; decide
                  change G.Adj ((finShiftEquiv 4 1).symm (finShift 1 u))
                    ((finShiftEquiv 4 1).symm (finShift 1 v))
                  rw [hsymm u, hsymm v]
                  exact huv
              · intro e₁ _ e₂ _ h
                exact Sym2.map.injective (finShiftEquiv 4 1).symm.injective h
              · intro e he
                rw [SimpleGraph.mem_edgeFinset] at he
                induction e using Sym2.ind with
                | _ u v =>
                  have hsymm : ∀ x : Fin 4, (finShiftEquiv 4 1).symm (finShift 1 x) = x := by
                    intro x; revert x; decide
                  refine ⟨s(finShift 1 u, finShift 1 v), ?_, ?_⟩
                  · rw [SimpleGraph.mem_edgeFinset]
                    change G'.Adj (finShift 1 u) (finShift 1 v)
                    rw [SimpleGraph.map_adj]
                    exact ⟨u, v, he, rfl, rfl⟩
                  · simp [hsymm]
            omega
          have hth1_card : theta1.edgeFinset.card = 5 := cggEdgeCount_theta1
          have heq_set : theta1.edgeFinset = G'.edgeFinset :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hth1_card, hcG'])
          ext u v
          change s(u, v) ∈ G'.edgeSet ↔ s(u, v) ∈ theta1.edgeSet
          rw [← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, heq_set]
        refine ⟨⟨finShiftEquiv 4 1, fun u v ↦ ?_, fun {u v} ↦ ?_⟩⟩
        · simp [cyclicLen_finShift]
        · change theta1.Adj (finShift 1 u) (finShift 1 v) ↔ G.Adj u v
          rw [← heq_shift, SimpleGraph.map_adj]
          constructor
          · rintro ⟨a, b, hab, ha, hb⟩
            have ha' : a = u := (finShift_injective 1) ha
            have hb' : b = v := (finShift_injective 1) hb
            rwa [← ha', ← hb']
          · intro huv
            exact ⟨u, v, huv, rfl, rfl⟩
  · right; right; right; left
    refine ⟨rfl, ?_⟩
    have hc7 : G.edgeFinset.card = 7 := by
      change cggEdgeCount G = 7 at *; omega
    have hout : ∀ e : Sym2 (Fin 5), s(e.out.1, e.out.2) = e := fun e ↦ Quot.out_eq e
    let chords5 : Finset (Sym2 (Fin 5)) := G.edgeFinset \ (convexCycle 5).edgeFinset
    have hchords_card : chords5.card = 2 := by
      have hsub : (convexCycle 5).edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hham
      rw [Finset.card_sdiff_of_subset hsub, hc7, hcard_cyc]
    have hchords_prop : ∀ e ∈ chords5, G.Adj e.out.1 e.out.2 ∧ edgeCyclicLen e ≠ 1 := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have hadj : G.Adj e.out.1 e.out.2 := by
        have := he.1
        rw [SimpleGraph.mem_edgeFinset, ← hout e] at this
        exact this
      refine ⟨hadj, fun h1 ↦ he.2 ?_⟩
      rw [SimpleGraph.mem_edgeFinset]
      have hne : e.out.1 ≠ e.out.2 := hadj.ne
      have hlen : IsExtremalPair e.out.1 e.out.2 := by
        rw [IsExtremalPair_def]
        rw [← edgeCyclicLen_mk, hout e]
        exact h1
      have hmem : (convexCycle 5).Adj e.out.1 e.out.2 := ⟨by omega, hne, hlen⟩
      change s(e.out.1, e.out.2) ∈ (convexCycle 5).edgeSet at hmem
      rwa [hout e] at hmem
    obtain ⟨e₁, e₂, hne12, hch_eq⟩ := Finset.card_eq_two.mp hchords_card
    have h1 := hchords_prop e₁ (hch_eq ▸ Finset.mem_insert_self _ _)
    have h2 := hchords_prop e₂ (hch_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hex_c5 : ∀ e : Sym2 (Fin 5), edgeCyclicLen e ≠ 1 → ¬ e.IsDiag →
        ∃ i : Fin 5, e = s((c5Table i).1, (c5Table i).2) := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        revert u v
        decide
    have hnd₁ : ¬ e₁.IsDiag := by
      have hne := h1.1.ne
      rw [← hout e₁, Sym2.mk_isDiag_iff]
      exact hne
    have hnd₂ : ¬ e₂.IsDiag := by
      have hne := h2.1.ne
      rw [← hout e₂, Sym2.mk_isDiag_iff]
      exact hne
    obtain ⟨i₁, rfl⟩ := hex_c5 e₁ h1.2 hnd₁
    obtain ⟨i₂, rfl⟩ := hex_c5 e₂ h2.2 hnd₂
    have hadj₁ : G.Adj (c5Table i₁).1 (c5Table i₁).2 := by
      have hadj' : s((s((c5Table i₁).1, (c5Table i₁).2)).out.1,
          (s((c5Table i₁).1, (c5Table i₁).2)).out.2) ∈ G.edgeSet := h1.1
      rwa [hout] at hadj'
    have hadj₂ : G.Adj (c5Table i₂).1 (c5Table i₂).2 := by
      have hadj' : s((s((c5Table i₂).1, (c5Table i₂).2)).out.1,
          (s((c5Table i₂).1, (c5Table i₂).2)).out.2) ∈ G.edgeSet := h2.1
      rwa [hout] at hadj'
    have hnc : ¬ CyclicCrosses (c5Table i₁).1 (c5Table i₁).2 (c5Table i₂).1 (c5Table i₂).2 :=
      hplane hadj₁ hadj₂
    have hne12' : normPair (c5Table i₁) ≠ normPair (c5Table i₂) :=
      fun h ↦ hne12 ((normPair_mk_eq_iff _ _).mp h)
    obtain ⟨s, hprod5⟩ := dihedral_orbit_fin5_prod i₁ i₂ hne12' hnc
    have hex5 : ∃ b : Bool,
        let g := fun x : Fin 5 ↦ finShift s.val (if b then finReflect x else x)
        pairEqSet (normPair (g (c5Table i₁).1, g (c5Table i₁).2))
          (normPair (g (c5Table i₂).1, g (c5Table i₂).2))
          (normPair (0, 2)) (normPair (0, 3)) := by
      rcases hprod5 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hnorm_chords⟩ := hex5
    have hmap_chords :
        let g := fun x : Fin 5 ↦ finShift s.val (if b then finReflect x else x)
        ({s(g (c5Table i₁).1, g (c5Table i₁).2), s(g (c5Table i₂).1, g (c5Table i₂).2)} :
          Finset (Sym2 (Fin 5))) = theta2Chords := by
      dsimp only
      let g := fun x : Fin 5 ↦ finShift s.val (if b then finReflect x else x)
      rw [theta2Chords_def, ← pairEqSet_iff_finset]
      unfold pairEqSet at hnorm_chords ⊢
      rcases hnorm_chords with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨(normPair_mk_eq_iff _ _).mp h1', (normPair_mk_eq_iff _ _).mp h2'⟩
      · exact Or.inr ⟨(normPair_mk_eq_iff _ _).mp h1', (normPair_mk_eq_iff _ _).mp h2'⟩
    let f : Fin 5 ≃ Fin 5 :=
      if b then (finReflectEquiv 5).trans (finShiftEquiv 5 s.val) else finShiftEquiv 5 s.val
    have hf_dih :
        (∃ t : ℕ, ∀ i, f i = finShift t i) ∨ (∃ t : ℕ, ∀ i, f i = finShift t (finReflect i)) := by
      cases b
      · exact Or.inl ⟨s.val, fun _ ↦ rfl⟩
      · exact Or.inr ⟨s.val, fun _ ↦ rfl⟩
    have hf_len : ∀ u v : Fin 5, cyclicLen (f u) (f v) = cyclicLen u v := by
      intro u v
      rcases hf_dih with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht u, ht v, cyclicLen_finShift]
      · rw [ht u, ht v, cyclicLen_finShift, cyclicLen_finReflect]
    have hf_apply : ∀ i, f i = finShift s.val (if b then finReflect i else i) := by
      intro i; cases b <;> rfl
    refine ⟨⟨f, hf_len, ?_⟩⟩
    have hedge_eq : G.edgeFinset.image (Sym2.map f) = theta2.edgeFinset := by
      have hdecomp : G.edgeFinset = (convexCycle 5).edgeFinset ∪ chords5 :=
        (Finset.union_sdiff_of_subset (SimpleGraph.edgeFinset_mono hham)).symm
      have hcyc_img :
          (convexCycle 5).edgeFinset.image (Sym2.map f) = (convexCycle 5).edgeFinset := by
        ext e
        rw [Finset.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩
          rw [SimpleGraph.mem_edgeFinset] at he' ⊢
          induction e' using Sym2.ind with
          | _ u v =>
            refine ⟨by omega, fun h ↦ he'.2.1 (f.injective h), ?_⟩
            change cyclicLen (f u) (f v) = 1
            rw [hf_len]
            exact he'.2.2
        · intro he
          rw [SimpleGraph.mem_edgeFinset] at he
          refine ⟨Sym2.map f.symm e, ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with
            | _ u v =>
              refine ⟨by omega, fun h ↦ he.2.1 (f.symm.injective h), ?_⟩
              change cyclicLen (f.symm u) (f.symm v) = 1
              have hlen := hf_len (f.symm u) (f.symm v)
              simp only [Equiv.apply_symm_apply] at hlen
              rw [← hlen]
              exact he.2.2
          · induction e using Sym2.ind with
            | _ u v => simp
      have hth2_decomp : theta2.edgeFinset = (convexCycle 5).edgeFinset ∪ theta2Chords := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union]
        induction e using Sym2.ind with
        | _ u v =>
          change theta2.Adj u v ↔ (convexCycle 5).Adj u v ∨ s(u, v) ∈ theta2Chords
          rw [theta2_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
          simp only [Finset.mem_coe, ne_eq]
          constructor
          · rintro (h | ⟨h, _⟩)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · refine Or.inr ⟨h, ?_⟩
              revert u v h
              decide
      have hch_img : chords5.image (Sym2.map f) = theta2Chords := by
        rw [hch_eq, Finset.image_insert, Finset.image_singleton]
        simpa [hf_apply] using hmap_chords
      rw [hdecomp, Finset.image_union, hcyc_img, hch_img, hth2_decomp]
    intro u v
    change s(f u, f v) ∈ theta2.edgeSet ↔ s(u, v) ∈ G.edgeSet
    rw [← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, ← hedge_eq]
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨e', he', heq⟩
      have heq' : e' = s(u, v) := Sym2.map.injective f.injective heq
      rwa [heq'] at he'
    · intro h
      exact Finset.mem_image.mpr ⟨s(u, v), h, rfl⟩
  · right; right; right; right
    have hc9 : G.edgeFinset.card = 9 := by
      change cggEdgeCount G = 9 at *; omega
    have hout : ∀ e : Sym2 (Fin 6), s(e.out.1, e.out.2) = e := fun e ↦ Quot.out_eq e
    let chords6 : Finset (Sym2 (Fin 6)) := G.edgeFinset \ (convexCycle 6).edgeFinset
    have hchords_card : chords6.card = 3 := by
      have hsub : (convexCycle 6).edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hham
      rw [Finset.card_sdiff_of_subset hsub, hc9, hcard_cyc]
    have hchords_prop : ∀ e ∈ chords6, G.Adj e.out.1 e.out.2 ∧ edgeCyclicLen e ≠ 1 := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have hadj : G.Adj e.out.1 e.out.2 := by
        have := he.1
        rw [SimpleGraph.mem_edgeFinset, ← hout e] at this
        exact this
      refine ⟨hadj, fun h1 ↦ he.2 ?_⟩
      rw [SimpleGraph.mem_edgeFinset]
      have hne : e.out.1 ≠ e.out.2 := hadj.ne
      have hlen : IsExtremalPair e.out.1 e.out.2 := by
        rw [IsExtremalPair_def]
        rw [← edgeCyclicLen_mk, hout e]
        exact h1
      have hmem : (convexCycle 6).Adj e.out.1 e.out.2 := ⟨by omega, hne, hlen⟩
      change s(e.out.1, e.out.2) ∈ (convexCycle 6).edgeSet at hmem
      rwa [hout e] at hmem
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, hch_eq⟩ := Finset.card_eq_three.mp hchords_card
    have h1 := hchords_prop e₁ (hch_eq ▸ by simp)
    have h2 := hchords_prop e₂ (hch_eq ▸ by simp)
    have h3 := hchords_prop e₃ (hch_eq ▸ by simp)
    have hnd₁ : ¬ e₁.IsDiag := by
      have hne := h1.1.ne
      rw [← hout e₁, Sym2.mk_isDiag_iff]
      exact hne
    have hnd₂ : ¬ e₂.IsDiag := by
      have hne := h2.1.ne
      rw [← hout e₂, Sym2.mk_isDiag_iff]
      exact hne
    have hnd₃ : ¬ e₃.IsDiag := by
      have hne := h3.1.ne
      rw [← hout e₃, Sym2.mk_isDiag_iff]
      exact hne
    obtain ⟨i₁, rfl⟩ := diag6Table_complete e₁ h1.2 hnd₁
    obtain ⟨i₂, rfl⟩ := diag6Table_complete e₂ h2.2 hnd₂
    obtain ⟨i₃, rfl⟩ := diag6Table_complete e₃ h3.2 hnd₃
    have hadj₁ : G.Adj (diag6Table i₁).1 (diag6Table i₁).2 := by
      have hadj' : s((s((diag6Table i₁).1, (diag6Table i₁).2)).out.1,
          (s((diag6Table i₁).1, (diag6Table i₁).2)).out.2) ∈ G.edgeSet := h1.1
      rwa [hout] at hadj'
    have hadj₂ : G.Adj (diag6Table i₂).1 (diag6Table i₂).2 := by
      have hadj' : s((s((diag6Table i₂).1, (diag6Table i₂).2)).out.1,
          (s((diag6Table i₂).1, (diag6Table i₂).2)).out.2) ∈ G.edgeSet := h2.1
      rwa [hout] at hadj'
    have hadj₃ : G.Adj (diag6Table i₃).1 (diag6Table i₃).2 := by
      have hadj' : s((s((diag6Table i₃).1, (diag6Table i₃).2)).out.1,
          (s((diag6Table i₃).1, (diag6Table i₃).2)).out.2) ∈ G.edgeSet := h3.1
      rwa [hout] at hadj'
    have hnc12 : ¬ CyclicCrosses (diag6Table i₁).1 (diag6Table i₁).2
        (diag6Table i₂).1 (diag6Table i₂).2 := hplane hadj₁ hadj₂
    have hnc13 : ¬ CyclicCrosses (diag6Table i₁).1 (diag6Table i₁).2
        (diag6Table i₃).1 (diag6Table i₃).2 := hplane hadj₁ hadj₃
    have hnc23 : ¬ CyclicCrosses (diag6Table i₂).1 (diag6Table i₂).2
        (diag6Table i₃).1 (diag6Table i₃).2 := hplane hadj₂ hadj₃
    obtain ⟨s, b, hmap_chords⟩ := dihedral_orbit_fin6 i₁ i₂ i₃ h12 h13 h23 hnc12 hnc13 hnc23
    let f : Fin 6 ≃ Fin 6 :=
      if b then (finReflectEquiv 6).trans (finShiftEquiv 6 s.val) else finShiftEquiv 6 s.val
    have hf_dih :
        (∃ t : ℕ, ∀ i, f i = finShift t i) ∨ (∃ t : ℕ, ∀ i, f i = finShift t (finReflect i)) := by
      cases b
      · exact Or.inl ⟨s.val, fun _ ↦ rfl⟩
      · exact Or.inr ⟨s.val, fun _ ↦ rfl⟩
    have hf_len : ∀ u v : Fin 6, cyclicLen (f u) (f v) = cyclicLen u v := by
      intro u v
      rcases hf_dih with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht u, ht v, cyclicLen_finShift]
      · rw [ht u, ht v, cyclicLen_finShift, cyclicLen_finReflect]
    have hf_apply : ∀ i, f i = finShift s.val (if b then finReflect i else i) := by
      intro i; cases b <;> rfl
    have hcyc_img : (convexCycle 6).edgeFinset.image (Sym2.map f) = (convexCycle 6).edgeFinset := by
      ext e
      rw [Finset.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩
        rw [SimpleGraph.mem_edgeFinset] at he' ⊢
        induction e' using Sym2.ind with
        | _ u v =>
          refine ⟨by omega, fun h ↦ he'.2.1 (f.injective h), ?_⟩
          change cyclicLen (f u) (f v) = 1
          rw [hf_len]
          exact he'.2.2
      · intro he
        rw [SimpleGraph.mem_edgeFinset] at he
        refine ⟨Sym2.map f.symm e, ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ u v =>
            refine ⟨by omega, fun h ↦ he.2.1 (f.symm.injective h), ?_⟩
            change cyclicLen (f.symm u) (f.symm v) = 1
            have hlen := hf_len (f.symm u) (f.symm v)
            simp only [Equiv.apply_symm_apply] at hlen
            rw [← hlen]
            exact he.2.2
        · induction e using Sym2.ind with
          | _ u v => simp
    have hdecomp : G.edgeFinset = (convexCycle 6).edgeFinset ∪ chords6 :=
      (Finset.union_sdiff_of_subset (SimpleGraph.edgeFinset_mono hham)).symm
    have hch_img :
        chords6.image (Sym2.map f) =
          {s(f (diag6Table i₁).1, f (diag6Table i₁).2),
           s(f (diag6Table i₂).1, f (diag6Table i₂).2),
           s(f (diag6Table i₃).1, f (diag6Table i₃).2)} := by
      rw [hch_eq, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      simp
    have hbuild_iso :
        ∀ {H : SimpleGraph (Fin 6)} {C : Finset (Sym2 (Fin 6))},
          H.edgeFinset = (convexCycle 6).edgeFinset ∪ C →
          chords6.image (Sym2.map f) = C →
          AreConvexIso G H := by
      intro H C hH hC
      refine ⟨⟨f, hf_len, ?_⟩⟩
      have hedge_eq : G.edgeFinset.image (Sym2.map f) = H.edgeFinset := by
        rw [hdecomp, Finset.image_union, hcyc_img, hC, hH]
      intro u v
      change s(f u, f v) ∈ H.edgeSet ↔ s(u, v) ∈ G.edgeSet
      rw [← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, ← hedge_eq]
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨e', he', heq⟩
        have heq' : e' = s(u, v) := Sym2.map.injective f.injective heq
        rwa [heq'] at he'
      · intro h
        exact Finset.mem_image.mpr ⟨s(u, v), h, rfl⟩
    have hmem_chords :
        chords6.image (Sym2.map f) = theta3Chords ∨
        chords6.image (Sym2.map f) = theta4Chords ∨
        chords6.image (Sym2.map f) = theta5Chords := by
      rw [hch_img]
      simpa [hf_apply] using hmap_chords
    rcases hmem_chords with h3 | h4 | h5
    · left
      refine ⟨rfl, hbuild_iso ?_ h3⟩
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union]
      induction e using Sym2.ind with
      | _ u v =>
        change theta3.Adj u v ↔ (convexCycle 6).Adj u v ∨ s(u, v) ∈ theta3Chords
        rw [theta3_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
        simp only [Finset.mem_coe, ne_eq]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · refine Or.inr ⟨h, ?_⟩
            revert u v h
            decide
    · right
      refine ⟨rfl, hbuild_iso ?_ h4⟩
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union]
      induction e using Sym2.ind with
      | _ u v =>
        change theta4.Adj u v ↔ (convexCycle 6).Adj u v ∨ s(u, v) ∈ theta4Chords
        rw [theta4_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
        simp only [Finset.mem_coe, ne_eq]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · refine Or.inr ⟨h, ?_⟩
            revert u v h
            decide
    · exfalso
      have hiso5 : AreConvexIso G theta5 := by
        refine hbuild_iso ?_ h5
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union]
        induction e using Sym2.ind with
        | _ u v =>
          change theta5.Adj u v ↔ (convexCycle 6).Adj u v ∨ s(u, v) ∈ theta5Chords
          rw [theta5_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
          simp only [Finset.mem_coe, ne_eq]
          constructor
          · rintro (h | ⟨h, _⟩)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · refine Or.inr ⟨h, ?_⟩
              revert u v h
              decide
      exact not_isConvexPackable_theta5 (hiso5.isConvexPackable_iff.mp hpack)

end PlanarCGGClassification

end Papers.arxiv_2111_03933
