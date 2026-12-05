module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.Tameness

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

/-!
# `J` Is Neither Tame Nor an `sp`-Variety (`arXiv:2101.07495`, Propositions 3.5 & 3.12)

Under standard Lean axioms, this module proves that the variety `J` (`MonoidVariety.jTrivial`) of
finite `J`-trivial monoids is neither tame nor an `sp`-variety of monoids:

* `langJWitness`: the regular language `(a + b)* a c⁺` over `Fin 3`, proved regular and
  `p`-recognized by programs over a finite `J`-trivial subword monoid (`SubwordSet (Fin 3) 3`),
  yet outside `L(QEJ)`.
* **Proposition 3.12 (`not_isTame_jTrivial`)**: `¬IsTame MonoidVariety.jTrivial`.
* **Proposition 3.5 (`\label{prop-J-sp-variety}`, `not_isSpVariety_jTrivial`)**:
  `¬IsSpVariety MonoidVariety.jTrivial`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-- Witness language `(a + b)* a c⁺` over `Fin 3` (`0 = a`, `1 = b`, `2 = c`,
Section 3.3, p. 11). -/
def langJWitness : _root_.Language (Fin 3) :=
  {w : List (Fin 3) | ∃ (u : List (Fin 3)) (k : ℕ),
    0 < k ∧ (∀ x ∈ u, x = 0 ∨ x = 1) ∧ w = u ++ [0] ++ List.replicate k 2}

@[ext]
private structure EndFin4 where
  fn : Fin 4 → Fin 4

private instance instFiniteEndFin4 : Finite EndFin4 :=
  Finite.of_injective EndFin4.fn fun _ _ ↦ EndFin4.ext

private instance instMonoidEndFin4 : Monoid EndFin4 where
  mul f g := ⟨fun s ↦ g.fn (f.fn s)⟩
  one := ⟨id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

private def stepJ (a : Fin 3) (q : Fin 4) : Fin 4 :=
  if q = 3 then 3
  else if q = 2 then (if a = 2 then 2 else 3)
  else if a = 0 then 1
  else if a = 1 then 0
  else if q = 0 then 3
  else 2

/-- `langJWitness` is a regular language. -/
theorem langJWitness_isRegular : langJWitness.IsRegular := by
  let ψ : FreeMonoid (Fin 3) →* EndFin4 := FreeMonoid.lift fun a ↦ ⟨stepJ a⟩
  have hψ_fold : ∀ (w : List (Fin 3)) (s : Fin 4),
      (ψ (FreeMonoid.ofList w)).fn s = w.foldl (fun q a ↦ stepJ a q) s := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons a w ih =>
      intro s
      have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
      rw [h1, map_mul, FreeMonoid.lift_eval_of]
      exact ih (stepJ a s)
  have hfold_ab : ∀ (u : List (Fin 3)), (∀ x ∈ u, x = 0 ∨ x = 1) →
      u.foldl (fun q a ↦ stepJ a q) 0 = 0 ∨ u.foldl (fun q a ↦ stepJ a q) 0 = 1 := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro _; exact Or.inl rfl
    | append_singleton u a ih =>
      intro hu
      have hu' : ∀ x ∈ u, x = 0 ∨ x = 1 := fun x hx ↦ hu x (List.mem_append_left [a] hx)
      have ha : a = 0 ∨ a = 1 := hu a (List.mem_append_right u (List.mem_singleton_self a))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih hu' with h0 | h1 <;> rcases ha with rfl | rfl
      · rw [h0]; decide
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h1]; decide
  have hfold_rep2 : ∀ (k : ℕ), 0 < k →
      (List.replicate k (2 : Fin 3)).foldl (fun q a ↦ stepJ a q) 1 = 2 := by
    intro k hk
    induction k with
    | zero => exact absurd rfl (Nat.ne_of_gt hk)
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · rfl
      · rw [List.replicate_succ', List.foldl_append, ih hk']
        rfl
  have hfold_01_inv : ∀ (w : List (Fin 3)),
      (w.foldl (fun q a ↦ stepJ a q) 0 = 0 → ∀ x ∈ w, x = 0 ∨ x = 1) ∧
      (w.foldl (fun q a ↦ stepJ a q) 0 = 1 →
        (∀ x ∈ w, x = 0 ∨ x = 1) ∧ ∃ u, w = u ++ [0]) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨fun _ _ hx ↦ absurd hx (List.not_mem_nil), fun h ↦ (by cases h)⟩
    | append_singleton w a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hq : w.foldl (fun s b ↦ stepJ b s) 0 = q
      fin_cases q <;> fin_cases a
      all_goals dsimp [stepJ]
      · exact ⟨fun h ↦ (by cases h), fun _ ↦
          ⟨fun x hx ↦ by
              rcases List.mem_append.mp hx with hxw | hxa
              · exact ih.1 hq x hxw
              · exact Or.inl (List.mem_singleton.mp hxa),
            ⟨w, rfl⟩⟩⟩
      · exact ⟨fun _ x hx ↦ by
            rcases List.mem_append.mp hx with hxw | hxa
            · exact ih.1 hq x hxw
            · exact Or.inr (List.mem_singleton.mp hxa),
          fun h ↦ (by cases h)⟩
      · exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
      · exact ⟨fun h ↦ (by cases h), fun _ ↦
          ⟨fun x hx ↦ by
              rcases List.mem_append.mp hx with hxw | hxa
              · exact (ih.2 hq).1 x hxw
              · exact Or.inl (List.mem_singleton.mp hxa),
            ⟨w, rfl⟩⟩⟩
      · exact ⟨fun _ x hx ↦ by
            rcases List.mem_append.mp hx with hxw | hxa
            · exact (ih.2 hq).1 x hxw
            · exact Or.inr (List.mem_singleton.mp hxa),
          fun h ↦ (by cases h)⟩
      all_goals exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  have hfold_2_inv : ∀ (w : List (Fin 3)),
      w.foldl (fun q a ↦ stepJ a q) 0 = 2 → w ∈ langJWitness := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro h; cases h
    | append_singleton w a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hq : w.foldl (fun s b ↦ stepJ b s) 0 = q
      fin_cases q <;> fin_cases a
      all_goals dsimp [stepJ]
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _
        obtain ⟨hab, u, rfl⟩ := (hfold_01_inv w).2 hq
        exact ⟨u, 1, Nat.one_pos, fun x hx ↦ hab x (List.mem_append_left [0] hx), rfl⟩
      · intro h; cases h
      · intro h; cases h
      · intro _
        obtain ⟨u, k, hk, hu, rfl⟩ := ih hq
        exact ⟨u, k + 1, Nat.succ_pos k, hu,
          by rw [List.replicate_succ', ← List.append_assoc]⟩
      all_goals (intro h; cases h)
  have hrec : ((ψ ∘ FreeMonoid.ofList) ⁻¹' {f : EndFin4 | f.fn 0 = 2} :
      _root_.Language (Fin 3)) = langJWitness := by
    ext w
    change (ψ (FreeMonoid.ofList w)).fn 0 = 2 ↔ w ∈ langJWitness
    rw [hψ_fold]
    refine ⟨hfold_2_inv w, ?_⟩
    rintro ⟨u, k, hk, hu, rfl⟩
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases hfold_ab u hu with h0 | h1
    · rw [h0]; exact hfold_rep2 k hk
    · rw [h1]; exact hfold_rep2 k hk
  rw [← hrec]
  exact _root_.Language.IsRegular.of_finite_monoid ψ _

@[ext]
private structure SubwordSet (α : Type*) (k : ℕ) where
  carrier : Set (BoundedWord α k)
  nil_mem : ⟨[], Nat.zero_le k⟩ ∈ carrier

private instance instFiniteSubwordSet (α : Type*) [Finite α] (k : ℕ) :
    Finite (SubwordSet α k) :=
  Finite.of_injective SubwordSet.carrier fun _ _ ↦ SubwordSet.ext

private instance instMonoidSubwordSet (α : Type*) (k : ℕ) : Monoid (SubwordSet α k) where
  mul A B :=
    { carrier := {u | ∃ (u₁ u₂ : BoundedWord α k),
        u₁ ∈ A.carrier ∧ u₂ ∈ B.carrier ∧ u.1 = u₁.1 ++ u₂.1}
      nil_mem := ⟨⟨[], Nat.zero_le k⟩, ⟨[], Nat.zero_le k⟩, A.nil_mem, B.nil_mem, rfl⟩ }
  one :=
    { carrier := {u | u.1 = []}
      nil_mem := rfl }
  mul_assoc A B C := SubwordSet.ext <| Set.ext fun u ↦ by
    constructor
    · rintro ⟨u₁₂, u₃, ⟨u₁, u₂, h₁, h₂, h12⟩, h₃, hu⟩
      have hu₂₃_le : (u₂.1 ++ u₃.1).length ≤ k := by
        have hlen := u.2
        rw [hu, h12, List.length_append, List.length_append] at hlen
        rw [List.length_append]
        omega
      exact ⟨u₁, ⟨u₂.1 ++ u₃.1, hu₂₃_le⟩, h₁, ⟨u₂, u₃, h₂, h₃, rfl⟩,
        by rw [hu, h12, List.append_assoc]⟩
    · rintro ⟨u₁, u₂₃, h₁, ⟨u₂, u₃, h₂, h₃, h23⟩, hu⟩
      have hu₁₂_le : (u₁.1 ++ u₂.1).length ≤ k := by
        have hlen := u.2
        rw [hu, h23, List.length_append, List.length_append] at hlen
        rw [List.length_append]
        omega
      exact ⟨⟨u₁.1 ++ u₂.1, hu₁₂_le⟩, u₃, ⟨u₁, u₂, h₁, h₂, rfl⟩, h₃,
        by rw [hu, h23, List.append_assoc]⟩
  one_mul A := SubwordSet.ext <| Set.ext fun u ↦ by
    constructor
    · rintro ⟨u₁, u₂, hu₁ : u₁.1 = [], hu₂, hu⟩
      have hEq : u = u₂ := Subtype.ext (by rw [hu, hu₁, List.nil_append])
      exact hEq ▸ hu₂
    · intro hu
      exact ⟨⟨[], Nat.zero_le k⟩, u, rfl, hu, rfl⟩
  mul_one A := SubwordSet.ext <| Set.ext fun u ↦ by
    constructor
    · rintro ⟨u₁, u₂, hu₁, hu₂ : u₂.1 = [], hu⟩
      have hEq : u = u₁ := Subtype.ext (by rw [hu, hu₂, List.append_nil])
      exact hEq ▸ hu₁
    · intro hu
      exact ⟨u, ⟨[], Nat.zero_le k⟩, hu, rfl, (List.append_nil u.1).symm⟩

private lemma subwordSet_jTrivial (α : Type*) [Finite α] (k : ℕ) :
    MonoidVariety.jTrivial.Contains (SubwordSet α k) := by
  rw [MonoidVariety.contains_jTrivial_iff, Monoid.isJTrivial_iff_eq_of_eqJ]
  have hsub_left : ∀ A B : SubwordSet α k, A.carrier ⊆ (A * B).carrier := fun A B u hu ↦
    ⟨u, ⟨[], Nat.zero_le k⟩, hu, B.nil_mem, (List.append_nil u.1).symm⟩
  have hsub_right : ∀ A B : SubwordSet α k, B.carrier ⊆ (A * B).carrier := fun A B u hu ↦
    ⟨⟨[], Nat.zero_le k⟩, u, A.nil_mem, hu, rfl⟩
  rintro A B ⟨⟨X, Y, hB⟩, ⟨X', Y', hA⟩⟩
  apply SubwordSet.ext
  apply Set.Subset.antisymm
  · rw [hB]
    exact Set.Subset.trans (hsub_right X A) (hsub_left (X * A) Y)
  · rw [hA]
    exact Set.Subset.trans (hsub_right X' B) (hsub_left (X' * B) Y')

private lemma sublist_two_cons_of_not_mem {B R t : List (Fin 3)} (hB : (2 : Fin 3) ∉ B)
    (h : List.Sublist (2 :: t) (B ++ R)) : List.Sublist (2 :: t) R := by
  induction B with
  | nil => simpa using h
  | cons b B ih =>
    have hb2 : b ≠ 2 := fun hEq ↦ hB (hEq ▸ List.mem_cons_self)
    have hB' : (2 : Fin 3) ∉ B := fun hm ↦ hB (List.mem_cons_of_mem b hm)
    rw [List.cons_append] at h
    cases h with
    | cons _ h' => exact ih hB' h'
    | cons_cons _ _ => exact absurd rfl hb2.symm

/-- `langJWitness` belongs to `P(J)` (`ProgVariety (Fin 3) MonoidVariety.jTrivial`). -/
theorem langJWitness_mem_prog_jTrivial :
    langJWitness ∈ ProgVariety (Fin 3) MonoidVariety.jTrivial := by
  have hne_triv : MonoidVariety.jTrivial ≠ MonoidVariety.trivial :=
    ne_of_gt MonoidVariety.trivial_lt_jTrivial
  have hcl := lemma_simple_closure_P MonoidVariety.jTrivial
  let L_a0 : _root_.Language (Fin 3) := {w : List (Fin 3) | ∃ h : 0 < w.length, w[0]'h = 0}
  let L_a1 : _root_.Language (Fin 3) := {w : List (Fin 3) | ∃ h : 0 < w.length, w[0]'h = 1}
  let L_end2 : _root_.Language (Fin 3) :=
    {w : List (Fin 3) | ∃ h : 1 ≤ w.length, w[w.length - 1 + 0]'(by omega) = 2}
  let L_ends : _root_.Language (Fin 3) :=
    (L_a0 + L_a1) ⊓ L_end2 ⊓
      (({([] : List (Fin 3))} : _root_.Language (Fin 3)) +
        ({[0]} : _root_.Language (Fin 3)) +
        ({[1]} : _root_.Language (Fin 3)) +
        ({[2]} : _root_.Language (Fin 3)))ᶜ
  have hL_ends_prog : L_ends ∈ ProgVariety (Fin 3) MonoidVariety.jTrivial :=
    hcl.2.2.2.1 _
      (hcl.2.2.2.1 _
        (hcl.2.2.1 _ (progVariety_letter_at hne_triv (Fin 3) 0 0)
          (progVariety_letter_at hne_triv (Fin 3) 0 1))
        (progVariety_letter_from_end hne_triv (Fin 3) 1 0 Nat.zero_lt_one 2))
      (hcl.2.1 _
        (hcl.2.2.1 _
          (hcl.2.2.1 _
            (hcl.2.2.1 _ (progVariety_singleton hne_triv [])
              (progVariety_singleton hne_triv [0]))
            (progVariety_singleton hne_triv [1]))
          (progVariety_singleton hne_triv [2])))
  let stepSub : Fin 3 → SubwordSet (Fin 3) 3 := fun a ↦
    ⟨{u | u.1 = [] ∨ u.1 = [a]}, Or.inl rfl⟩
  have hprod_sub : ∀ (z : List (Fin 3)) (u : BoundedWord (Fin 3) 3),
      u ∈ ((z.map stepSub).prod).carrier ↔ List.Sublist u.1 z := by
    intro z
    induction z with
    | nil =>
      intro u
      change u.1 = [] ↔ List.Sublist u.1 []
      simp
    | cons a z ih =>
      intro u
      rw [List.map_cons, List.prod_cons]
      change (∃ u₁ u₂ : BoundedWord (Fin 3) 3,
        (u₁.1 = [] ∨ u₁.1 = [a]) ∧ u₂ ∈ ((z.map stepSub).prod).carrier ∧
          u.1 = u₁.1 ++ u₂.1) ↔ List.Sublist u.1 (a :: z)
      constructor
      · rintro ⟨u₁, u₂, hu₁ | hu₁, hu₂, hu⟩
        · have hu2 : List.Sublist u₂.1 z := (ih u₂).mp hu₂
          rw [hu, hu₁, List.nil_append]
          exact List.Sublist.cons a hu2
        · have hu2 : List.Sublist u₂.1 z := (ih u₂).mp hu₂
          rw [hu, hu₁, List.singleton_append]
          exact List.Sublist.cons_cons a hu2
      · intro hsub
        rcases u with ⟨l, hl⟩
        dsimp at hsub
        cases hsub with
        | cons _ h' =>
          exact ⟨⟨[], by decide⟩, ⟨l, hl⟩, Or.inl rfl, (ih ⟨l, hl⟩).mpr h', rfl⟩
        | @cons_cons t _ _ h' =>
          have ht : t.length ≤ 3 := le_trans (Nat.le_succ _) hl
          exact ⟨⟨[a], by simp⟩, ⟨t, ht⟩, Or.inr rfl, (ih ⟨t, ht⟩).mpr h', rfl⟩
  let b_ca : BoundedWord (Fin 3) 3 := ⟨[2, 0], by decide⟩
  let b_cb : BoundedWord (Fin 3) 3 := ⟨[2, 1], by decide⟩
  let b_cca : BoundedWord (Fin 3) 3 := ⟨[2, 2, 0], by decide⟩
  let b_caa : BoundedWord (Fin 3) 3 := ⟨[2, 0, 0], by decide⟩
  let F_sub : Set (SubwordSet (Fin 3) 3) :=
    {A | b_ca ∈ A.carrier ∧ b_cb ∉ A.carrier ∧ b_cca ∉ A.carrier ∧ b_caa ∉ A.carrier}
  let dupList : List (Fin 3) → List (Fin 3) := fun w ↦
    (List.range (w.length - 1)).flatMap fun i ↦ [w.getD (i + 1) 0, w.getD i 0]
  let L_dup : _root_.Language (Fin 3) :=
    {w : List (Fin 3) | 2 ≤ w.length ∧
      List.Sublist [2, 0] (dupList w) ∧
      ¬(List.Sublist [2, 1] (dupList w)) ∧
      ¬(List.Sublist [2, 2, 0] (dupList w)) ∧
      ¬(List.Sublist [2, 0, 0] (dupList w))}
  have hL_dup_prog : L_dup ∈ ProgVariety (Fin 3) MonoidVariety.jTrivial := by
    refine ⟨SubwordSet (Fin 3) 3, inferInstance, inferInstance,
      subwordSet_jTrivial (Fin 3) 3, fun n ↦ 2 * n,
      polynomiallyBounded_iff_le.mpr ⟨2, 1, fun n ↦ by
        rw [pow_one, Nat.mul_add, Nat.mul_one]; omega⟩, fun n ↦ ?_⟩
    by_cases hn2 : 2 ≤ n
    · let progInstrs : List (Instruction (Fin n) (Fin 3) (SubwordSet (Fin 3) 3)) :=
        (List.finRange (n - 1)).flatMap fun i ↦
          [⟨⟨i.val + 1, by omega⟩, stepSub⟩, ⟨⟨i.val, by omega⟩, stepSub⟩]
      let P : MonoidProgram (Fin n) (Fin 3) (SubwordSet (Fin 3) 3) := FreeMonoid.ofList progInstrs
      refine ⟨P, F_sub, fun x ↦ ?_, ?_⟩
      · rw [Language.slice_eq_true_iff]
        have hmap_eq : progInstrs.map (fun I ↦ I.eval x) =
            (dupList (List.ofFn x)).map stepSub := by
          dsimp [progInstrs, dupList]
          have hfin_val : List.range (n - 1) = (List.finRange (n - 1)).map Fin.val := by
            apply List.ext_getElem <;> simp
          rw [List.length_ofFn, hfin_val, List.flatMap_map, List.map_flatMap, List.map_flatMap]
          congr 1
          funext i
          have hi1 : i.val + 1 < n := by omega
          have hi0 : i.val < n := by omega
          have hget1 : (List.ofFn x).getD (i.val + 1) 0 = x ⟨i.val + 1, hi1⟩ := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi1),
              List.getElem_ofFn, Option.getD_some]
          have hget0 : (List.ofFn x).getD i.val 0 = x ⟨i.val, hi0⟩ := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi0),
              List.getElem_ofFn, Option.getD_some]
          dsimp [Function.comp_def, Instruction.eval]
          rw [hget1, hget0]
          rfl
        have hPeval : P.eval x = ((dupList (List.ofFn x)).map stepSub).prod := by
          rw [MonoidProgram.eval_eq_prod]
          change (progInstrs.map (fun I ↦ I.eval x)).prod = _
          rw [hmap_eq]
        change (2 ≤ (List.ofFn x).length ∧ List.Sublist [2, 0] (dupList (List.ofFn x)) ∧
          ¬(List.Sublist [2, 1] (dupList (List.ofFn x))) ∧
          ¬(List.Sublist [2, 2, 0] (dupList (List.ofFn x))) ∧
          ¬(List.Sublist [2, 0, 0] (dupList (List.ofFn x)))) ↔ P.eval x ∈ F_sub
        simp only [List.length_ofFn, hn2, true_and, hPeval, F_sub, Set.mem_ofPred_eq,
          hprod_sub]
        rfl
      · change progInstrs.length ≤ 2 * n
        have hlen_p : progInstrs.length = 2 * (n - 1) := by
          dsimp [progInstrs]
          rw [List.length_flatMap]
          simp [List.map_const', Nat.mul_comm]
        omega
    · refine ⟨1, ∅, fun x ↦ ?_, Nat.zero_le _⟩
      rw [Language.slice_eq_true_iff]
      change (2 ≤ (List.ofFn x).length ∧ _) ↔ _
      simp only [List.length_ofFn, hn2, false_and, MonoidProgram.eval_one,
        Set.mem_empty_iff_false]
  have hEq : langJWitness = L_ends ⊓ L_dup := by
    refine Set.ext fun w ↦ ?_
    constructor
    · rintro ⟨u, k, hk, hu, rfl⟩
      let w₀ := u ++ [0] ++ List.replicate k 2
      change w₀ ∈ L_ends ∧ w₀ ∈ L_dup
      have hlen_w : w₀.length = u.length + 1 + k := by simp [w₀]; omega
      have hlen2 : 2 ≤ w₀.length := by omega
      have hfirst : w₀[0]'(by omega) = 0 ∨ w₀[0]'(by omega) = 1 := by
        cases u with
        | nil => exact Or.inl rfl
        | cons a u' =>
          have ha := hu a List.mem_cons_self
          simpa [w₀] using ha
      have hlast : w₀[w₀.length - 1 + 0]'(by omega) = 2 := by
        have hidx : w₀.length - 1 + 0 = (u ++ [0]).length + (k - 1) := by
          simp [hlen_w]; omega
        have hlt_w : (u ++ [0]).length + (k - 1) < w₀.length := by
          simp [hlen_w]; omega
        have hEq_g : w₀[w₀.length - 1 + 0]'(by omega) = w₀[(u ++ [0]).length + (k - 1)]'hlt_w := by
          congr 1
        rw [hEq_g, List.getElem_append_right (Nat.le_add_right _ _), List.getElem_replicate]
      have hends : w₀ ∈ L_ends := by
        refine ⟨⟨?_, ⟨by omega, hlast⟩⟩, ?_⟩
        · rcases hfirst with h0 | h1
          · exact (_root_.Language.mem_add _ _ w₀).mpr (Or.inl ⟨by omega, h0⟩)
          · exact (_root_.Language.mem_add _ _ w₀).mpr (Or.inr ⟨by omega, h1⟩)
        · intro hshort
          rcases (_root_.Language.mem_add _ _ w₀).mp hshort with h123 | h4
          · rcases (_root_.Language.mem_add _ _ w₀).mp h123 with h12 | h3
            · rcases (_root_.Language.mem_add _ _ w₀).mp h12 with h1 | h2
              · have h := congrArg List.length (Set.mem_singleton_iff.mp h1)
                rw [List.length_nil] at h; omega
              · have h := congrArg List.length (Set.mem_singleton_iff.mp h2)
                rw [List.length_singleton] at h; omega
            · have h := congrArg List.length (Set.mem_singleton_iff.mp h3)
              rw [List.length_singleton] at h; omega
          · have h := congrArg List.length (Set.mem_singleton_iff.mp h4)
            rw [List.length_singleton] at h; omega
      refine ⟨hends, hlen2, ?_⟩
      have hsplit_range : List.range (w₀.length - 1) =
          (List.range u.length ++ [u.length]) ++
            (List.range (k - 1)).map (fun j ↦ u.length + 1 + j) := by
        have hr1 : List.range (u.length + 1) = List.range u.length ++ [u.length] :=
          List.range_succ
        have hr2 : List.range ((u.length + 1) + (k - 1)) =
            List.range (u.length + 1) ++
              (List.range (k - 1)).map ((u.length + 1) + ·) :=
          List.range_add
        rw [show w₀.length - 1 = u.length + 1 + (k - 1) by omega, hr2, hr1]
      let B_pref : List (Fin 3) :=
        (List.range u.length).flatMap fun i ↦ [w₀.getD (i + 1) 0, w₀.getD i 0]
      let C_suff : List (Fin 3) :=
        ((List.range (k - 1)).map ((u.length + 1) + ·)).flatMap fun i ↦
          [w₀.getD (i + 1) 0, w₀.getD i 0]
      have hmid_pair : [w₀.getD (u.length + 1) 0, w₀.getD u.length 0] = [2, 0] := by
        have hg1 : w₀.getD (u.length + 1) 0 = 2 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega)]
          have hEq1 : w₀[u.length + 1]'(by omega) =
              ((u ++ [0]) ++ List.replicate k 2)[(u ++ [0]).length + 0]'(by simp; omega) := by
            congr 1; simp
          rw [hEq1, List.getElem_append_right (Nat.le_add_right _ _), List.getElem_replicate,
            Option.getD_some]
        have hg0 : w₀.getD u.length 0 = 0 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hlt0 : u.length < (u ++ [0]).length := by simp
          change ((u ++ [0]) ++ List.replicate k 2)[u.length]'(by simp) = 0
          rw [List.getElem_append_left hlt0, List.getElem_append_right (le_refl u.length)]
          simp
        rw [hg1, hg0]
      have hdup_decomp : dupList w₀ = B_pref ++ (2 :: 0 :: C_suff) := by
        dsimp [dupList]
        rw [hsplit_range, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
          hmid_pair, List.append_assoc]
        rfl
      have hB_no2 : (2 : Fin 3) ∉ B_pref := by
        intro hmem
        rcases List.mem_flatMap.mp hmem with ⟨i, hi, hpair⟩
        have hil : i < u.length := List.mem_range.mp hi
        have hgi : ∀ j ≤ u.length, w₀.getD j 0 = 0 ∨ w₀.getD j 0 = 1 := fun j hj ↦ by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [List.getElem_append_left (by rw [List.length_append, List.length_singleton]; omega)]
          by_cases hju : j < u.length
          · rw [List.getElem_append_left hju]
            exact hu _ (List.getElem_mem hju)
          · have hjeq : j = u.length := by omega
            subst hjeq
            rw [List.getElem_append_right (le_refl u.length)]
            exact Or.inl (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with hEq2 | hEq2
        · rcases hgi (i + 1) (by omega) with h0 | h1
          · rw [h0] at hEq2; exact absurd hEq2 (by decide)
          · rw [h1] at hEq2; exact absurd hEq2 (by decide)
        · rcases hgi i (by omega) with h0 | h1
          · rw [h0] at hEq2; exact absurd hEq2 (by decide)
          · rw [h1] at hEq2; exact absurd hEq2 (by decide)
      have hC_all2 : ∀ z ∈ C_suff, z = (2 : Fin 3) := by
        intro z hz
        rcases List.mem_flatMap.mp hz with ⟨i, hi, hpair⟩
        rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
        have hjl : j < k - 1 := List.mem_range.mp hj
        have hgi2 : ∀ m : ℕ, u.length + 1 ≤ m → m < w₀.length → w₀.getD m 0 = 2 :=
          fun m hm1 hm2 ↦ by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm2, Option.getD_some]
            rw [List.getElem_append_right (by simpa using hm1), List.getElem_replicate]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl
        · exact hgi2 (u.length + 1 + j + 1) (by omega) (by omega)
        · exact hgi2 (u.length + 1 + j) (by omega) (by omega)
      rw [hdup_decomp]
      refine ⟨(List.sublist_append_left [2, 0] C_suff).trans
        (List.sublist_append_right B_pref ([2, 0] ++ C_suff)), ?_, ?_, ?_⟩
      · intro hbad
        have h' := sublist_two_cons_of_not_mem hB_no2 hbad
        have hmem1 : (1 : Fin 3) ∈ (2 :: 0 :: C_suff) := h'.subset (by simp)
        simp only [List.mem_cons] at hmem1
        rcases hmem1 with h12 | h10 | h1C
        · exact absurd h12 (by decide)
        · exact absurd h10 (by decide)
        · exact absurd (hC_all2 1 h1C) (by decide)
      · intro hbad
        have h' := sublist_two_cons_of_not_mem hB_no2 hbad
        cases h' with
        | cons _ h2 =>
          cases h2 with
          | cons _ h3 =>
            exact absurd (hC_all2 0 (h3.subset (by simp))) (by decide)
        | cons_cons _ h2 =>
          cases h2 with
          | cons _ h3 =>
            exact absurd (hC_all2 0 (h3.subset (by simp))) (by decide)
      · intro hbad
        have h' := sublist_two_cons_of_not_mem hB_no2 hbad
        cases h' with
        | cons _ h2 =>
          cases h2 with
          | cons _ h3 =>
            exact absurd (hC_all2 0 (h3.subset (by simp))) (by decide)
        | cons_cons _ h2 =>
          cases h2 with
          | cons _ h3 =>
            exact absurd (hC_all2 0 (h3.subset (by simp))) (by decide)
          | cons_cons _ h3 =>
            exact absurd (hC_all2 0 (h3.subset (by simp))) (by decide)
    · rintro ⟨⟨⟨hfirst_or, ⟨_, hlast⟩⟩, _⟩, hlen2, hca, hncb, hncca, hncaa⟩
      have hw0_ne2 : w[0]'(by omega) ≠ 2 := by
        rcases (_root_.Language.mem_add _ _ w).mp hfirst_or with ⟨_, h0⟩ | ⟨_, h1⟩
        · intro h2; rw [h0] at h2; exact absurd h2 (by decide)
        · intro h2; rw [h1] at h2; exact absurd h2 (by decide)
      classical
      have hex2 : ∃ m : ℕ, ∃ hm : m < w.length, w[m]'hm = 2 :=
        ⟨w.length - 1, by omega, by simpa using hlast⟩
      obtain ⟨m, ⟨hm_lt, hm_eq2⟩, hm_min⟩ :
          ∃ m : ℕ, (∃ hm : m < w.length, w[m]'hm = 2) ∧
            ∀ j < m, ¬ ∃ hj : j < w.length, w[j]'hj = 2 :=
        ⟨Nat.find hex2, Nat.find_spec hex2, fun j hjm ↦ Nat.find_min hex2 hjm⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_z : m = 0 := by omega
        subst hm_z
        exact hw0_ne2 hm_eq2
      have hbefore : ∀ (j : ℕ) (hjm : j < m), w[j]'(by omega) = 0 ∨ w[j]'(by omega) = 1 :=
        fun j hjm ↦ by
          have hne2 : w[j]'(by omega) ≠ 2 := fun h2 ↦
            hm_min j hjm ⟨by omega, h2⟩
          rcases h : w[j]'(by omega) with ⟨v, hv⟩
          have hv2 : v ≠ 2 := fun hv2 ↦ hne2 (by rw [h]; ext; exact hv2)
          have h01 : v = 0 ∨ v = 1 := by omega
          rcases h01 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hblock_sub : ∀ (i : ℕ) (hi : i < w.length - 1),
          List.Sublist [w[i + 1]'(by omega), w[i]'(by omega)] (dupList w) := fun i hi ↦ by
        dsimp [dupList]
        have hsplit : List.range (w.length - 1) =
            List.range i ++ [i] ++ (List.range (w.length - 1 - (i + 1))).map ((i + 1) + ·) := by
          have h1 : List.range (i + 1) = List.range i ++ [i] := List.range_succ
          have h2 : List.range ((i + 1) + (w.length - 1 - (i + 1))) =
              List.range (i + 1) ++
                (List.range (w.length - 1 - (i + 1))).map ((i + 1) + ·) :=
            List.range_add
          rw [show i + 1 + (w.length - 1 - (i + 1)) = w.length - 1 by omega] at h2
          rw [h2, h1, List.append_assoc]
        rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
        have hg1 : w.getD (i + 1) 0 = w[i + 1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hg0 : w.getD i 0 = w[i]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hg1, hg0]
        exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      have htwo_blocks_sub : ∀ (i j : ℕ) (hij : i < j) (hj : j < w.length - 1),
          List.Sublist ([w[i + 1]'(by omega), w[i]'(by omega)] ++
            [w[j + 1]'(by omega), w[j]'(by omega)]) (dupList w) := fun i j hij hj ↦ by
        dsimp [dupList]
        have h1 : List.range (w.length - 1) =
            List.range i ++ [i] ++
              (List.range (j - (i + 1))).map ((i + 1) + ·) ++ [j] ++
              (List.range (w.length - 1 - (j + 1))).map ((j + 1) + ·) := by
          have ha : List.range ((j + 1) + (w.length - 1 - (j + 1))) =
              List.range (j + 1) ++
                (List.range (w.length - 1 - (j + 1))).map ((j + 1) + ·) :=
            List.range_add
          rw [show j + 1 + (w.length - 1 - (j + 1)) = w.length - 1 by omega] at ha
          have hb : List.range (j + 1) = List.range j ++ [j] := List.range_succ
          have hc : List.range ((i + 1) + (j - (i + 1))) =
              List.range (i + 1) ++ (List.range (j - (i + 1))).map ((i + 1) + ·) :=
            List.range_add
          rw [show i + 1 + (j - (i + 1)) = j by omega] at hc
          have hd : List.range (i + 1) = List.range i ++ [i] := List.range_succ
          rw [ha, hb, hc, hd]
        rw [h1]
        simp only [List.flatMap_append, List.flatMap_singleton]
        have hg_i1 : w.getD (i + 1) 0 = w[i + 1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hg_i0 : w.getD i 0 = w[i]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hg_j1 : w.getD (j + 1) 0 = w[j + 1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hg_j0 : w.getD j 0 = w[j]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hg_i1, hg_i0, hg_j1, hg_j0]
        let A₁ := (List.range i).flatMap fun r ↦ [w.getD (r + 1) 0, w.getD r 0]
        let P₁ := [w[i + 1]'(by omega), w[i]'(by omega)]
        let A₂ := ((List.range (j - (i + 1))).map ((i + 1) + ·)).flatMap fun r ↦
          [w.getD (r + 1) 0, w.getD r 0]
        let P₂ := [w[j + 1]'(by omega), w[j]'(by omega)]
        let A₃ := ((List.range (w.length - 1 - (j + 1))).map ((j + 1) + ·)).flatMap fun r ↦
          [w.getD (r + 1) 0, w.getD r 0]
        change List.Sublist (P₁ ++ P₂) (A₁ ++ P₁ ++ A₂ ++ P₂ ++ A₃)
        have hs1 : List.Sublist P₁ (A₁ ++ P₁) := List.sublist_append_right A₁ P₁
        have hs2 : List.Sublist P₂ (A₂ ++ P₂) := List.sublist_append_right A₂ P₂
        have hs12 : List.Sublist (P₁ ++ P₂) ((A₁ ++ P₁) ++ (A₂ ++ P₂)) := hs1.append hs2
        rw [← List.append_assoc (A₁ ++ P₁) A₂ P₂] at hs12
        exact hs12.trans (List.sublist_append_left _ A₃)
      have hm1_eq0 : w[m - 1]'(by omega) = 0 := by
        rcases hbefore (m - 1) (by omega) with h0 | h1
        · exact h0
        · have hsub := hblock_sub (m - 1) (by omega)
          have hwm : w[m - 1 + 1]'(by omega) = 2 := by
            have hidx : m - 1 + 1 = m := by omega
            simpa [hidx] using hm_eq2
          rw [hwm, h1] at hsub
          exact absurd hsub hncb
      have hafter : ∀ j : ℕ, m ≤ j → (hj : j < w.length) → w[j]'hj = 2 := fun j hmj hj ↦ by
        rcases eq_or_lt_of_le hmj with rfl | hgt
        · exact hm_eq2
        · have hpair := htwo_blocks_sub (m - 1) (j - 1) (by omega) (by omega)
          have hwm : w[m - 1 + 1]'(by omega) = 2 := by
            have hidx : m - 1 + 1 = m := by omega
            simpa [hidx] using hm_eq2
          have hwj : w[j - 1 + 1]'(by omega) = w[j]'hj := by congr 1; omega
          rw [hwm, hm1_eq0, hwj] at hpair
          have h3 : List.Sublist [2, 0, w[j]'hj] (dupList w) := by
            have hsub3 : List.Sublist [2, 0, w[j]'hj] [2, 0, w[j]'hj, w[j - 1]'(by omega)] :=
              List.Sublist.cons_cons 2 (List.Sublist.cons_cons 0
                (List.Sublist.cons_cons (w[j]'hj) (List.nil_sublist _)))
            exact hsub3.trans hpair
          rcases h : w[j]'hj with ⟨v, hv⟩
          have hv0 : v ≠ 0 := fun hv0 ↦ by
            subst hv0
            rw [h] at h3
            exact hncaa h3
          have hv1 : v ≠ 1 := fun hv1 ↦ by
            subst hv1
            rw [h] at h3
            have h21 : List.Sublist [2, 1] [2, 0, (⟨1, hv⟩ : Fin 3)] :=
              List.Sublist.cons_cons 2 (List.Sublist.cons 0
                (List.Sublist.cons_cons 1 (List.nil_sublist _)))
            exact hncb (h21.trans h3)
          ext
          change v = 2
          omega
      refine ⟨w.take (m - 1), w.length - m, by omega, ?_, ?_⟩
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_take]
        have hj_lt : j < m - 1 := by rw [List.length_take] at hj; omega
        exact hbefore j (by omega)
      · apply List.ext_getElem
        · simp only [List.length_append, List.length_take, List.length_singleton,
            List.length_replicate]; omega
        · intro j hj₁ hj₂
          by_cases hlt1 : j < m - 1
          · rw [List.getElem_append_left
                (by rw [List.length_append, List.length_take, List.length_singleton]; omega),
              List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
          · by_cases hlt2 : j < m
            · have hjeq : j = m - 1 := by omega
              subst hjeq
              rw [List.getElem_append_left
                  (by rw [List.length_append, List.length_take, List.length_singleton]; omega),
                List.getElem_append_right (by rw [List.length_take]; omega)]
              simpa using hm1_eq0
            · rw [List.getElem_append_right
                (by rw [List.length_append, List.length_take, List.length_singleton]; omega),
                List.getElem_replicate]
              exact hafter j (Nat.not_lt.mp hlt2) hj₁
  rw [hEq]
  exact hcl.2.2.2.1 _ hL_ends_prog hL_dup_prog

/-- **Proposition 3.12**: the variety `J` (`MonoidVariety.jTrivial`) of finite `J`-trivial monoids
is **not** tame (Section 3.3, p. 11). -/
theorem not_isTame_jTrivial : ¬IsTame MonoidVariety.jTrivial := by
  intro htame
  have hsub := isTame_iff_prog_inter_reg_subset_quasi_essentially.mp htame (Fin 3)
  obtain ⟨_, hQEV⟩ := hsub ⟨langJWitness_mem_prog_jTrivial, langJWitness_isRegular⟩
  let _ : Finite langJWitness.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid langJWitness).mp langJWitness_isRegular
  let η := syntacticStamp langJWitness
  let s := η.stabilityIndex
  have hs : 0 < s := η.stabilityIndex_pos
  let η' := η.stableStamp
  have hs1' : η'.stabilityIndex = 1 :=
    (η'.isStable_iff_stabilityIndex_eq_one).mp η.isStable_stableStamp
  rcases hQEV with ⟨N, _, _, hJN_var, μ, hEss⟩
  have hJN : Monoid.IsJTrivial N := (MonoidVariety.contains_jTrivial_iff N).mp hJN_var
  let ω := Semigroup.idempotentPower N
  have hω : 0 < ω := Semigroup.idempotentPower_pos N
  let ba : BlockAlphabet (Fin 3) s := ⟨List.replicate s 0, List.length_replicate⟩
  let bb : BlockAlphabet (Fin 3) s := ⟨List.replicate s 1, List.length_replicate⟩
  let bc : BlockAlphabet (Fin 3) s := ⟨List.replicate s 2, List.length_replicate⟩
  let UV_ω : List (BlockAlphabet (Fin 3) s) := (List.replicate ω [bb, ba]).flatten
  have hμ_pow : ∀ k : ℕ,
      μ.evalList ((List.replicate k [bb, ba]).flatten) =
        (μ.evalList [bb] * μ.evalList [ba]) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ', List.flatten_append, Stamp.evalList_append, ih,
        List.flatten_singleton, show ([bb, ba] : List _) = [bb] ++ [ba] from rfl,
        Stamp.evalList_append, pow_succ]
  have hμ_eq : μ.evalList UV_ω = μ.evalList (UV_ω ++ [bb]) := by
    rw [Stamp.evalList_append, hμ_pow ω]
    exact (hJN (μ.evalList [bb]) (μ.evalList [ba])).1
  have hη'_eq := hEss UV_ω (UV_ω ++ [bb]) hμ_eq [ba] [bc]
    (by rw [hs1']; rfl) (by rw [hs1']; rfl)
  have hη_eq : η.evalList (blockFlattenHom (Fin 3) s ([ba] ++ UV_ω ++ [bc])) =
      η.evalList (blockFlattenHom (Fin 3) s ([ba] ++ (UV_ω ++ [bb]) ++ [bc])) := by
    rw [← η.val_stableStamp_evalList, ← η.val_stableStamp_evalList, hη'_eq]
  have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hη_eq) [] []
  simp only [List.nil_append, List.append_nil] at hmy
  have hflat_UV_01 : ∀ x ∈ blockFlattenHom (Fin 3) s UV_ω, x = (0 : Fin 3) ∨ x = 1 := by
    have hind : ∀ k : ℕ, ∀ x ∈ blockFlattenHom (Fin 3) s ((List.replicate k [bb, ba]).flatten),
        x = (0 : Fin 3) ∨ x = 1 := by
      intro k
      induction k with
      | zero => intro _ hx; simp [_root_.Language.Hom.map_nil] at hx
      | succ k ih =>
        intro x hx
        rw [List.replicate_succ, List.flatten_cons,
          show ([bb, ba] : List _) ++ _ = [bb] ++ ([ba] ++ _) from rfl,
          _root_.Language.Hom.map_append, _root_.Language.Hom.map_append,
          blockFlattenHom_singleton, blockFlattenHom_singleton] at hx
        rcases List.mem_append.mp hx with hxb | hxrest
        · exact Or.inr (List.eq_of_mem_replicate hxb)
        · rcases List.mem_append.mp hxrest with hxa | hxk
          · exact Or.inl (List.eq_of_mem_replicate hxa)
          · exact ih x hxk
    exact hind ω
  have hw1_in : blockFlattenHom (Fin 3) s ([ba] ++ UV_ω ++ [bc]) ∈ langJWitness := by
    have hUV_end : ∃ P : List (Fin 3),
        blockFlattenHom (Fin 3) s ([ba] ++ UV_ω) = P ++ [0] ∧
          ∀ x ∈ P, x = (0 : Fin 3) ∨ x = 1 := by
      obtain ⟨m, hm_ω⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hω)
      have hUV_eq : UV_ω = (List.replicate (m + 1) [bb, ba]).flatten := by
        dsimp [UV_ω]; rw [hm_ω]
      have hrep_last : (List.replicate (m + 1) [bb, ba]).flatten =
          (List.replicate m [bb, ba]).flatten ++ [bb] ++ [ba] := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        simp [List.append_assoc]
      rw [hUV_eq, hrep_last, ← List.append_assoc, ← List.append_assoc,
        _root_.Language.Hom.map_append, blockFlattenHom_singleton]
      have hba_split : ba.1 = List.replicate (s - 1) 0 ++ [0] := by
        dsimp [ba]
        conv_lhs => rw [← Nat.sub_add_cancel hs, List.replicate_succ']
      rw [hba_split, ← List.append_assoc]
      refine ⟨blockFlattenHom (Fin 3) s ([ba] ++ (List.replicate m [bb, ba]).flatten ++ [bb]) ++
        List.replicate (s - 1) 0, rfl, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · rw [_root_.Language.Hom.map_append, _root_.Language.Hom.map_append,
          blockFlattenHom_singleton, blockFlattenHom_singleton] at hx1
        rcases List.mem_append.mp hx1 with hx1a | hx1b
        · rcases List.mem_append.mp hx1a with hba_m | hmid_m
          · exact Or.inl (List.eq_of_mem_replicate hba_m)
          · have hsub_all : List.Sublist
                (blockFlattenHom (Fin 3) s ((List.replicate m [bb, ba]).flatten))
                (blockFlattenHom (Fin 3) s UV_ω) := by
              rw [hUV_eq, hrep_last, List.append_assoc, _root_.Language.Hom.map_append]
              exact List.sublist_append_left _ _
            exact hflat_UV_01 x (hsub_all.subset hmid_m)
        · exact Or.inr (List.eq_of_mem_replicate hx1b)
      · exact Or.inl (List.eq_of_mem_replicate hx2)
    obtain ⟨P, hP_eq, hP_01⟩ := hUV_end
    refine ⟨P, s, hs, hP_01, ?_⟩
    rw [_root_.Language.Hom.map_append, hP_eq, blockFlattenHom_singleton]
  have hw2_in : blockFlattenHom (Fin 3) s ([ba] ++ (UV_ω ++ [bb]) ++ [bc]) ∈ langJWitness :=
    hmy.mp hw1_in
  rcases hw2_in with ⟨u, k, hk, _, hEq2⟩
  rw [← List.append_assoc, _root_.Language.Hom.map_append, _root_.Language.Hom.map_append,
    blockFlattenHom_singleton, blockFlattenHom_singleton] at hEq2
  let pre := blockFlattenHom (Fin 3) s ([ba] ++ UV_ω)
  change pre ++ List.replicate s 1 ++ List.replicate s 2 =
    u ++ [0] ++ List.replicate k 2 at hEq2
  have hlen_eq := congrArg List.length hEq2
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen_eq
  by_cases hks : k ≤ s
  · have hidx_lt : u.length < (pre ++ List.replicate s 1 ++ List.replicate s 2).length := by
      simp only [List.length_append, List.length_replicate]; omega
    have hget_rhs : (u ++ [0] ++ List.replicate k 2)[u.length]'(by simp) = 0 := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl u.length)]
      simp
    have hget_lhs : (pre ++ List.replicate s 1 ++ List.replicate s 2)[u.length]'hidx_lt ≠ 0 := by
      by_cases hlt_s : k < s
      · rw [List.getElem_append_right
          (by rw [List.length_append, List.length_replicate]; omega), List.getElem_replicate]
        decide
      · rw [List.getElem_append_left
            (by rw [List.length_append, List.length_replicate]; omega),
          List.getElem_append_right (by omega), List.getElem_replicate]
        decide
    exact hget_lhs (by simpa only [hEq2] using hget_rhs)
  · have hgt : s < k := Nat.not_le.mp hks
    have hidx_lt : pre.length + (s - 1) < (u ++ [0] ++ List.replicate k 2).length := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
    have hget_lhs : (pre ++ List.replicate s 1 ++ List.replicate s 2)[pre.length + (s - 1)]'(by
        simp only [List.length_append, List.length_replicate]; omega) = 1 := by
      rw [List.getElem_append_left (by rw [List.length_append, List.length_replicate]; omega),
        List.getElem_append_right (Nat.le_add_right pre.length (s - 1)), List.getElem_replicate]
    have hget_rhs : (u ++ [0] ++ List.replicate k 2)[pre.length + (s - 1)]'hidx_lt = 2 := by
      rw [List.getElem_append_right (by rw [List.length_append, List.length_singleton]; omega),
        List.getElem_replicate]
    have h12 : (1 : Fin 3) = 2 := by
      calc
        (1 : Fin 3) = (pre ++ List.replicate s 1 ++ List.replicate s 2)[pre.length + (s - 1)]'(by
            simp only [List.length_append, List.length_replicate]; omega) := hget_lhs.symm
        _ = (u ++ [0] ++ List.replicate k 2)[pre.length + (s - 1)]'hidx_lt := by simp only [hEq2]
        _ = 2 := hget_rhs
    exact absurd h12 (by decide)

/-- **Proposition 3.5 (`\label{prop-J-sp-variety}`)**: `J` (`MonoidVariety.jTrivial`) is **not**
an `sp`-variety of finite monoids (Section 3.1, p. 8). -/
theorem not_isSpVariety_jTrivial : ¬IsSpVariety MonoidVariety.jTrivial :=
  fun hsp ↦ not_isTame_jTrivial (isTame_of_isSpVariety hsp)

end Papers.arxiv_2101_07495
