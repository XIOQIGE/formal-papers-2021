module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02956.DigraphThm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional Homomorphism Decomposition for `SA^1` (Claims 1–3)

Proves the hard direction `(1) → (4)` of Theorem `thm:SA1` (`main.tex:442-527`): from any feasible
solution of `SA^1(A, B)`, extracts a rational solution with positive common denominator `m` via
`Matrix.exists_int_nonneg_mulVec_eq` (from `CslibFrontier`), constructs finite permutation-orbit
structures `X₁` and `X₂` indexed by the constraints of `A`, and proves Claims 1, 2, and 3
(`A → X₁`, `X₂ → B`, and `HasCommonEquitablePartition X₁ X₂`, hence `FractionalIso X₁ X₂`).

## Main results

* `sa1_implies_decomp_fin`: `(1) → (4)` of Theorem `thm:SA1` in terms of `FractionalIso`.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Step 1: Rational `SA^1` solution via `CslibFrontier` -/

private lemma exists_int_sa1 {σ : RelSig.{u}} [Finite σ.Rel] {α : Type v} {β : Type w}
    [Finite α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (sol : SASolution 1 A B) :
    ∃ (m : ℕ) (nVar : α → β → ℕ) (nConstr : ∀ c : Constraint A, (c.varFinset → β) → ℕ),
      0 < m ∧
      (∀ a : α, ∑ b : β, nVar a b = m) ∧
      (∀ (c : Constraint A) (u : c.varFinset) (b : β),
        ∑ g : c.varFinset → β, (if g u = b then nConstr c g else 0) = nVar u.1 b) ∧
      (∀ (c : Constraint A) (f : c.varFinset → β),
        (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∉ B.rel c.sym → nConstr c f = 0) := by
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype α
  classical
  let Valid (c : Constraint A) :=
    {f : c.varFinset → β // (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym}
  let Var := (α × β) ⊕ Σ c : Constraint A, Valid c
  let Eqn := α ⊕ Σ c : Constraint A, c.varFinset × β
  let M : Matrix Eqn Var ℤ := Matrix.of fun e v ↦
    match e, v with
    | .inl a, .inl (a', _) => if a' = a then 1 else 0
    | .inl _, .inr _ => 0
    | .inr ⟨_, (u, b)⟩, .inl (a', b') => if a' = u.1 ∧ b' = b then 1 else 0
    | .inr ⟨c, (u, b)⟩, .inr ⟨c', g⟩ =>
        if h : c' = c then if g.1 ⟨u.1, h.symm ▸ u.2⟩ = b then -1 else 0 else 0
  let rhs : Eqn → ℤ := fun e ↦ match e with | .inl _ => 1 | .inr _ => 0
  have hM : ∀ e v, |M e v| ≤ (1 : ℕ) := fun e v ↦ by
    cases e with
    | inl a =>
      cases v with
      | inl p => dsimp only [M, Matrix.of_apply]; split_ifs <;> norm_num
      | inr _ => dsimp only [M, Matrix.of_apply]; norm_num
    | inr e' =>
      rcases e' with ⟨c, ⟨u, b⟩⟩
      cases v with
      | inl p => dsimp only [M, Matrix.of_apply]; split_ifs <;> norm_num
      | inr v' =>
        rcases v' with ⟨c', g⟩
        dsimp only [M, Matrix.of_apply]
        split_ifs <;> norm_num
  have hrhs : ∀ e, |rhs e| ≤ (1 : ℕ) := fun e ↦ by cases e <;> norm_num
  let x : Var → ℝ := fun v ↦
    match v with
    | .inl (a, b) => sol.pVar {a} (by simp) (by simp) (fun _ ↦ b)
    | .inr ⟨c, g⟩ => sol.pConstr c g.1
  have hx : 0 ≤ x := fun v ↦ by
    cases v with
    | inl p => exact (sol.pVar_mem_Icc {p.1} (by simp) (by simp) (fun _ ↦ p.2)).1
    | inr q => exact (sol.pConstr_mem_Icc q.1 q.2.1).1
  have hMx : Matrix.mulVec (M.map (Int.cast : ℤ → ℝ)) x = fun e ↦ (rhs e : ℝ) := by
    ext e
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    change ∑ i : (α × β) ⊕ Σ c : Constraint A, Valid c, ((M e i : ℤ) : ℝ) * x i = (rhs e : ℝ)
    rw [Fintype.sum_sum_type]
    cases e with
    | inl a =>
      have h2 : ∑ q : Σ c : Constraint A, Valid c,
          ((M (.inl a) (.inr q) : ℤ) : ℝ) * x (.inr q) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [M]
      rw [h2, add_zero]
      simp only [M, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, Int.cast_one, one_mul, rhs, Int.cast_one]
        have hsa1 := sol.sa1 {a} (by simp) (by simp)
        rw [finSum_eq_sum] at hsa1
        rw [← hsa1]
        let e1 : β ≃ (({a} : Finset α) → β) :=
          { toFun := fun b _ ↦ b
            invFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ funext fun ⟨z, hz⟩ ↦ by
              have hza : z = a := Finset.mem_singleton.1 hz
              subst hza; rfl }
        exact Fintype.sum_equiv e1 _ _ fun _ ↦ rfl
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha']
      · intro h; exact (h (Finset.mem_univ a)).elim
    | inr e' =>
      rcases e' with ⟨c, ⟨u, b⟩⟩
      have h1 : ∑ p : α × β, ((M (.inr ⟨c, (u, b)⟩) (.inl p) : ℤ) : ℝ) * x (.inl p) =
          sol.pVar {u.1} (by simp) (by simp) (fun _ ↦ b) := by
        rw [Finset.sum_eq_single (u.1, b)]
        · simp [M, x]
        · intro p _ hp
          have hne : ¬(p.1 = u.1 ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
          simp [M, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ q : Σ c' : Constraint A, Valid c',
          ((M (.inr ⟨c, (u, b)⟩) (.inr q) : ℤ) : ℝ) * x (.inr q) =
          -(∑ g : Valid c, if g.1 u = b then sol.pConstr c g.1 else 0) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single c]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          dsimp only [M, Matrix.of_apply, x]
          simp only [↓reduceDIte]
          split_ifs with hg <;> simp
        · intro c' _ hc'
          exact Finset.sum_eq_zero fun g _ ↦ by simp [M, hc']
        · intro h; exact (h (Finset.mem_univ c)).elim
      rw [h1, h2]
      dsimp only [rhs]
      rw [Int.cast_zero, ← sub_eq_add_neg, sub_eq_zero]
      have hsa3 := sol.sa3 c {u.1} (Finset.singleton_subset_iff.2 u.2)
        (by simp) (by simp) (fun _ ↦ b)
      rw [finSum_eq_sum] at hsa3
      rw [hsa3]
      symm
      have hsub : ∑ g : Valid c, (if g.1 u = b then sol.pConstr c g.1 else 0) =
          ∑ g ∈ Finset.univ.filter (fun g : c.varFinset → β ↦
              (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym),
            (if g u = b then sol.pConstr c g else 0) :=
        (Finset.sum_subtype (Finset.univ.filter fun g : c.varFinset → β ↦
            (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym)
          (fun _ ↦ by simp) (fun g ↦ if g u = b then sol.pConstr c g else 0)).symm
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hiff : (∀ v : ({u.1} : Finset α), g ⟨v.1, Finset.singleton_subset_iff.2 u.2 v.2⟩ = b) ↔
          g u = b := by
        constructor
        · intro hv; exact hv ⟨u.1, Finset.mem_singleton_self u.1⟩
        · intro hg ⟨z, hz⟩
          have hzu : z = u.1 := Finset.mem_singleton.1 hz
          subst hzu; exact hg
      by_cases hval : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym
      · simp only [hval, ↓reduceIte, hiff]
      · simp only [hval, ↓reduceIte, sol.sa4 c g hval, ite_self]
  obtain ⟨d, p, hd, hp, hMp, _, _⟩ := Matrix.exists_int_nonneg_mulVec_eq hM hrhs hx hMx
  let m : ℕ := d.toNat
  have hm_cast : (m : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hm_pos : 0 < m := by omega
  let nVar : α → β → ℕ := fun a b ↦ (p (.inl (a, b))).toNat
  let nConstr : ∀ c : Constraint A, (c.varFinset → β) → ℕ := fun c f ↦
    if hf : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym then
      (p (.inr ⟨c, ⟨f, hf⟩⟩)).toNat
    else 0
  refine ⟨m, nVar, nConstr, hm_pos, ?_, ?_, ?_⟩
  · intro a
    have hrow := congrFun hMp (.inl a)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, rhs, mul_one] at hrow
    change ∑ i : (α × β) ⊕ Σ c : Constraint A, Valid c, M (.inl a) i * p i = d at hrow
    rw [Fintype.sum_sum_type] at hrow
    have hzero : ∑ q : Σ c : Constraint A, Valid c, M (.inl a) (.inr q) * p (.inr q) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [M]
    rw [hzero, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single a] at hrow
    · simp only [M, Matrix.of_apply, ↓reduceIte, one_mul] at hrow
      have hcast : ((∑ b : β, nVar a b : ℕ) : ℤ) = (m : ℤ) := by
        rw [Nat.cast_sum, hm_cast, ← hrow]
        refine Finset.sum_congr rfl fun b _ ↦ Int.toNat_of_nonneg (hp (.inl (a, b)))
      exact_mod_cast hcast
    · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [M, ha']
    · intro h; exact (h (Finset.mem_univ a)).elim
  · intro c u b
    have hrow := congrFun hMp (.inr ⟨c, (u, b)⟩)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, rhs, mul_zero] at hrow
    change ∑ i : (α × β) ⊕ Σ c' : Constraint A, Valid c',
      M (.inr ⟨c, (u, b)⟩) i * p i = 0 at hrow
    rw [Fintype.sum_sum_type] at hrow
    have h1 : ∑ q : α × β, M (.inr ⟨c, (u, b)⟩) (.inl q) * p (.inl q) = p (.inl (u.1, b)) := by
      rw [Finset.sum_eq_single (u.1, b)]
      · simp [M]
      · intro q _ hq
        have hne : ¬(q.1 = u.1 ∧ q.2 = b) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
        simp [M, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : ∑ q : Σ c' : Constraint A, Valid c', M (.inr ⟨c, (u, b)⟩) (.inr q) * p (.inr q) =
        -(∑ g : Valid c, if g.1 u = b then p (.inr ⟨c, g⟩) else 0) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single c]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        dsimp only [M, Matrix.of_apply]
        simp only [↓reduceDIte]
        split_ifs <;> simp
      · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [M, hc']
      · intro h; exact (h (Finset.mem_univ c)).elim
    rw [h1, h2, ← sub_eq_add_neg, sub_eq_zero] at hrow
    have hcast : ((∑ g : c.varFinset → β, if g u = b then nConstr c g else 0 : ℕ) : ℤ) =
        (nVar u.1 b : ℤ) := by
      rw [Nat.cast_sum, Int.toNat_of_nonneg (hp (.inl (u.1, b))), hrow]
      have hsub : ∑ g : Valid c, (if g.1 u = b then p (.inr ⟨c, g⟩) else 0) =
          ∑ g ∈ Finset.univ.filter (fun g : c.varFinset → β ↦
              (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym),
            if hg : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym then
              if g u = b then p (.inr ⟨c, ⟨g, hg⟩⟩) else 0
            else 0 := by
        rw [Finset.sum_filter]
        symm
        rw [← Finset.sum_filter]
        have h1 : (∑ g ∈ Finset.univ.filter (fun g : c.varFinset → β ↦
              (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym),
            if hg : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym then
              if g u = b then p (.inr ⟨c, ⟨g, hg⟩⟩) else 0
            else 0) =
            ∑ g : Valid c,
              if hg : (fun i ↦ g.1 ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym then
                if g.1 u = b then p (.inr ⟨c, ⟨g.1, hg⟩⟩) else 0
              else 0 :=
          Finset.sum_subtype _ (fun _ ↦ by simp) _
        rw [h1]
        exact Finset.sum_congr rfl fun g _ ↦ by simp [g.2]
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hval : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym
      · simp only [hval, ↓reduceIte, ↓reduceDIte, nConstr]
        split_ifs
        · exact Int.toNat_of_nonneg (hp (.inr ⟨c, ⟨g, hval⟩⟩))
        · rfl
      · simp only [hval, ↓reduceIte, ↓reduceDIte, nConstr, ite_self, Nat.cast_zero]
    exact_mod_cast hcast
  · intro c f hf
    simp [nConstr, hf]

private lemma multiset_card_sum {ι γ : Type*} (s : Finset ι) (f : ι → Multiset γ) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]

private lemma exists_tuple_of_counts {γ : Type*} [Fintype γ] [DecidableEq γ]
    {m : ℕ} (cnt : γ → ℕ) (hsum : ∑ x : γ, cnt x = m) :
    ∃ t : Fin m → γ, ∀ x : γ, (Finset.univ.filter fun i : Fin m ↦ t i = x).card = cnt x := by
  let M : Multiset γ := ∑ x : γ, Multiset.replicate (cnt x) x
  have hcard : M.card = m := by
    rw [show M = ∑ x : γ, Multiset.replicate (cnt x) x from rfl, multiset_card_sum]
    simpa only [Multiset.card_replicate] using hsum
  let L : List γ := M.toList
  have hlen : L.length = m := by
    rw [Multiset.length_toList]
    exact hcard
  let t : Fin m → γ := fun i ↦ L.get (Fin.cast hlen.symm i)
  refine ⟨t, fun x ↦ ?_⟩
  have hcount : M.count x = cnt x := by
    simp only [M, Multiset.count_sum', Multiset.count_replicate]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hLcount : L.count x = M.count x := by
    rw [← Multiset.coe_count, Multiset.coe_toList]
  have hlist : ∀ l : List γ,
      l.count x = (Finset.univ.filter fun i : Fin l.length ↦ l.get i = x).card := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin l.length, if l.get i = x then 1 else 0) +
          (if (a == x) = true then 1 else 0) =
        ∑ i : Fin (l.length + 1), if (a :: l).get i = x then 1 else 0
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero,
        Fin.val_succ, beq_iff_eq]
      by_cases hax : a = x
      · subst hax; simp [Nat.add_comm]
      · simp [hax]
  rw [← hcount, ← hLcount, hlist L]
  refine Finset.card_bij (fun i _ ↦ Fin.cast hlen.symm i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    refine ⟨Fin.cast hlen j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by ext; simp⟩
    simpa [t] using (Finset.mem_filter.1 hj).2

/-! ### Step 2: Permutation-orbit carrier `SAOrbitY` and canonical representatives -/

/-- The set `Y` of copy-indexed tuples in `(β × Fin m)^m` (`main.tex:443-449`), where copies of
each `b ∈ β` are numbered `0, …, mult(b) - 1`. -/
@[ext]
structure SAOrbitY (β : Type w) (m : ℕ) where
  /-- The underlying injective tuple `Fin m → β × Fin m`. -/
  toFun : Fin m → β × Fin m
  /-- Injectivity of the copy-indexed tuple. -/
  injective : Function.Injective toFun
  /-- Each copy index is strictly less than the multiplicity of its `β`-coordinate. -/
  bound : ∀ i : Fin m, (toFun i).2.val <
    (@Finset.filter (Fin m) (fun j ↦ (toFun j).1 = (toFun i).1)
      (Classical.decPred _) Finset.univ).card

instance SAOrbitY.instDecidableEq (β : Type w) [DecidableEq β] (m : ℕ) :
    DecidableEq (SAOrbitY β m) := fun a b ↦
  decidable_of_iff (a.toFun = b.toFun) SAOrbitY.ext_iff.symm

noncomputable instance SAOrbitY.instFintype (β : Type w) [Fintype β] (m : ℕ) :
    Fintype (SAOrbitY β m) := by
  let e : SAOrbitY β m ≃ {y : Fin m → β × Fin m //
      Function.Injective y ∧ ∀ i : Fin m, (y i).2.val <
        (@Finset.filter (Fin m) (fun j ↦ (y j).1 = (y i).1)
          (Classical.decPred _) Finset.univ).card} :=
    { toFun := fun y ↦ ⟨y.toFun, y.injective, y.bound⟩
      invFun := fun y ↦ ⟨y.1, y.2.1, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact @Fintype.ofEquiv _ _ (@Subtype.fintype _ _ (Classical.decPred _) inferInstance) e.symm

/-- Projection `Π : SAOrbitY β m → (Fin m → β)` (`main.tex:449`). -/
def saOrbitProj {β : Type w} {m : ℕ} (y : SAOrbitY β m) : Fin m → β :=
  fun i ↦ (y.toFun i).1

private def saOrbitMset {β : Type w} {m : ℕ} (y : SAOrbitY β m) : Multiset β :=
  Finset.univ.val.map (saOrbitProj y)

/-- Right permutation action `y ∘ τ` of `Equiv.Perm (Fin m)` on `SAOrbitY β m` (`main.tex:451`). -/
def saOrbitPerm {β : Type w} {m : ℕ} (y : SAOrbitY β m) (τ : Equiv.Perm (Fin m)) :
    SAOrbitY β m where
  toFun := y.toFun ∘ τ
  injective := y.injective.comp τ.injective
  bound i := by
    have hcard :
        (@Finset.filter (Fin m) (fun j ↦ (y.toFun (τ j)).1 = (y.toFun (τ i)).1)
          (Classical.decPred _) Finset.univ).card =
        (@Finset.filter (Fin m) (fun j ↦ (y.toFun j).1 = (y.toFun (τ i)).1)
          (Classical.decPred _) Finset.univ).card := by
      refine Finset.card_bij (fun j _ ↦ τ j) ?_ ?_ ?_
      · intro j hj
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2⟩
      · intro j₁ _ j₂ _ h; exact τ.injective h
      · intro j hj
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hj
        refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨Finset.mem_univ _, by simpa using hj.2⟩
    change (y.toFun (τ i)).2.val <
      (@Finset.filter (Fin m) (fun j ↦ (y.toFun (τ j)).1 = (y.toFun (τ i)).1)
        (Classical.decPred _) Finset.univ).card
    rw [hcard]
    exact y.bound (τ i)

private lemma saOrbitPerm_one {β : Type w} {m : ℕ} (y : SAOrbitY β m) :
    saOrbitPerm y 1 = y :=
  SAOrbitY.ext rfl

private lemma saOrbitPerm_mul {β : Type w} {m : ℕ} (y : SAOrbitY β m)
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    saOrbitPerm (saOrbitPerm y τ₁) τ₂ = saOrbitPerm y (τ₁ * τ₂) :=
  SAOrbitY.ext rfl

/-- The right permutation action on `SAOrbitY β m` is free (injective in the permutation). -/
theorem saOrbitPerm_injective {β : Type w} {m : ℕ} (y : SAOrbitY β m) :
    Function.Injective (saOrbitPerm y) := fun τ₁ τ₂ h ↦ by
  ext i
  exact congrArg Fin.val (y.injective (congrFun (congrArg SAOrbitY.toFun h) i))

/-- Projection commutes with the right permutation action on `SAOrbitY β m`. -/
theorem saOrbitProj_saOrbitPerm {β : Type w} {m : ℕ} (y : SAOrbitY β m)
    (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    saOrbitProj (saOrbitPerm y τ) k = saOrbitProj y (τ k) := by rfl

private lemma multiset_count_map_eq_card_filter {γ δ : Type*} [Fintype γ] [DecidableEq δ]
    (f : γ → δ) (d : δ) :
    (Finset.univ.val.map f).count d = (Finset.univ.filter fun i : γ ↦ f i = d).card := by
  rw [Multiset.count_map]
  change (Finset.univ.val.filter fun i : γ ↦ d = f i).card =
    (Finset.univ.filter fun i : γ ↦ f i = d).val.card
  rw [Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

private lemma saOrbitMset_perm {β : Type w} {m : ℕ} (y : SAOrbitY β m)
    (τ : Equiv.Perm (Fin m)) :
    saOrbitMset (saOrbitPerm y τ) = saOrbitMset y := by
  classical
  ext b
  rw [saOrbitMset, saOrbitMset, multiset_count_map_eq_card_filter,
    multiset_count_map_eq_card_filter]
  exact Finset.card_bij (fun i _ ↦ τ i)
    (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ _ _ h ↦ τ.injective h)
    (fun i hi ↦ ⟨τ.symm i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa [saOrbitProj, saOrbitPerm] using (Finset.mem_filter.1 hi).2⟩, τ.apply_symm_apply i⟩)

private lemma saOrbitY_range_eq {β : Type w} [Fintype β] [DecidableEq β] {m : ℕ}
    (y : SAOrbitY β m) :
    Finset.univ.image y.toFun =
      (Finset.univ.filter fun p : β × Fin m ↦
        p.2.val < (saOrbitMset y).count p.1) := by
  have hcnt : ∀ b : β, (saOrbitMset y).count b =
      (Finset.univ.filter fun j : Fin m ↦ (y.toFun j).1 = b).card := fun b ↦
    multiset_count_map_eq_card_filter (saOrbitProj y) b
  have hsub : Finset.univ.image y.toFun ⊆
      Finset.univ.filter fun p : β × Fin m ↦ p.2.val < (saOrbitMset y).count p.1 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hcnt]
    convert y.bound i
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ y.injective, Finset.card_fin]
  have hle : (Finset.univ.filter fun p : β × Fin m ↦
      p.2.val < (saOrbitMset y).count p.1).card ≤ m := by
    let S := Finset.univ.image (saOrbitProj y)
    have hsubS : (Finset.univ.filter fun p : β × Fin m ↦
        p.2.val < (saOrbitMset y).count p.1) ⊆
        S.biUnion (fun b ↦ (Finset.univ.filter fun k : Fin m ↦
          k.val < (saOrbitMset y).count b).image fun k ↦ (b, k)) := by
      intro ⟨b, k⟩ hp
      have hk := (Finset.mem_filter.1 hp).2
      have hb : b ∈ S := by
        rw [hcnt] at hk
        obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hk)
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, (Finset.mem_filter.1 hj).2⟩
      exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2
        ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩, rfl⟩⟩
    calc (Finset.univ.filter fun p : β × Fin m ↦
            p.2.val < (saOrbitMset y).count p.1).card
        ≤ (S.biUnion fun b ↦ (Finset.univ.filter fun k : Fin m ↦
            k.val < (saOrbitMset y).count b).image fun k ↦ (b, k)).card :=
          Finset.card_le_card hsubS
      _ ≤ ∑ b ∈ S, ((Finset.univ.filter fun k : Fin m ↦
            k.val < (saOrbitMset y).count b).image fun k ↦ (b, k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b ∈ S, (saOrbitMset y).count b := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
          have hcard_lt : (Finset.univ.filter fun k : Fin m ↦
              k.val < (saOrbitMset y).count b).card ≤ (saOrbitMset y).count b := by
            have hinj : Function.Injective (fun k : {k : Fin m // k.val < (saOrbitMset y).count b} ↦
                (⟨k.1.val, k.2⟩ : Fin ((saOrbitMset y).count b))) := fun _ _ h ↦
              Subtype.ext (Fin.ext (congrArg (Fin.val : Fin ((saOrbitMset y).count b) → ℕ) h))
            have hle' := Fintype.card_le_of_injective _ hinj
            simpa [Fintype.card_subtype] using hle'
          exact hcard_lt
      _ = ∑ b ∈ S, (Finset.univ.filter fun j : Fin m ↦ (y.toFun j).1 = b).card :=
          Finset.sum_congr rfl fun b _ ↦ hcnt b
      _ = m := by
          rw [← Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦ Finset.disjoint_filter.2
            fun j _ h1 h2 ↦ hne (h1.symm.trans h2))]
          have huniv : S.biUnion (fun b ↦ Finset.univ.filter fun j : Fin m ↦ (y.toFun j).1 = b) =
              Finset.univ := by
            ext j
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨(y.toFun j).1, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩, rfl⟩
          rw [huniv, Finset.card_fin]
  exact hle

private lemma existsUnique_perm_of_mset_eq {β : Type w} [Finite β] {m : ℕ}
    {y₁ y₂ : SAOrbitY β m} (h : saOrbitMset y₁ = saOrbitMset y₂) :
    ∃! τ : Equiv.Perm (Fin m), saOrbitPerm y₁ τ = y₂ := by
  cases nonempty_fintype β
  classical
  have hrange : Finset.univ.image y₁.toFun = Finset.univ.image y₂.toFun := by
    rw [saOrbitY_range_eq y₁, saOrbitY_range_eq y₂, h]
  have hmem : ∀ i : Fin m, ∃ j : Fin m, y₁.toFun j = y₂.toFun i := fun i ↦ by
    have hi : y₂.toFun i ∈ Finset.univ.image y₁.toFun := by
      rw [hrange]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hi
    exact ⟨j, hj⟩
  let f : Fin m → Fin m := fun i ↦ (hmem i).choose
  have hf : ∀ i, y₁.toFun (f i) = y₂.toFun i := fun i ↦ (hmem i).choose_spec
  have hfinj : Function.Injective f := fun i₁ i₂ heq ↦
    y₂.injective ((hf i₁).symm.trans ((congrArg y₁.toFun heq).trans (hf i₂)))
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  refine ⟨τ, SAOrbitY.ext (funext fun i ↦ hf i), fun τ' hτ' ↦ saOrbitPerm_injective y₁ ?_⟩
  exact hτ'.trans (SAOrbitY.ext (funext fun i ↦ hf i)).symm

/-- Canonical ordering `y^b ∈ SAOrbitY β m` (`main.tex:458`) numbering copies of `b i` in
increasing index order. -/
noncomputable def canonY {β : Type w} {m : ℕ} (b : Fin m → β) : SAOrbitY β m := by
  classical
  refine ⟨fun i ↦ (b i, ⟨(Finset.univ.filter fun j : Fin m ↦ j < i ∧ b j = b i).card, ?_⟩), ?_, ?_⟩
  · have hlt : (Finset.univ.filter fun j : Fin m ↦ j < i ∧ b j = b i).card <
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hi := Finset.mem_filter.1 (heq ▸ Finset.mem_univ i)
      exact lt_irrefl i hi.2.1
    simpa using hlt
  · intro i₁ i₂ heq
    have hb : b i₁ = b i₂ := congrArg Prod.fst heq
    have hc : (Finset.univ.filter fun j : Fin m ↦ j < i₁ ∧ b j = b i₁).card =
        (Finset.univ.filter fun j : Fin m ↦ j < i₂ ∧ b j = b i₂).card :=
      congrArg (fun p : β × Fin m ↦ p.2.val) heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      have hss : (Finset.univ.filter fun j : Fin m ↦ j < i₁ ∧ b j = b i₁) ⊂
          (Finset.univ.filter fun j : Fin m ↦ j < i₂ ∧ b j = b i₂) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, fun hEq ↦ ?_⟩
        · obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_trans hj1 hlt, hj2.trans hb⟩
        · have hi1 : i₁ ∈ Finset.univ.filter fun j : Fin m ↦ j < i₂ ∧ b j = b i₂ :=
            Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hlt, hb⟩
          rw [← hEq] at hi1
          exact lt_irrefl i₁ (Finset.mem_filter.1 hi1).2.1
      exact (ne_of_lt (Finset.card_lt_card hss)) hc
    · rfl
    · exfalso
      have hss : (Finset.univ.filter fun j : Fin m ↦ j < i₂ ∧ b j = b i₂) ⊂
          (Finset.univ.filter fun j : Fin m ↦ j < i₁ ∧ b j = b i₁) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, fun hEq ↦ ?_⟩
        · obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_trans hj1 hgt, hj2.trans hb.symm⟩
        · have hi2 : i₂ ∈ Finset.univ.filter fun j : Fin m ↦ j < i₁ ∧ b j = b i₁ :=
            Finset.mem_filter.2 ⟨Finset.mem_univ i₂, hgt, hb.symm⟩
          rw [← hEq] at hi2
          exact lt_irrefl i₂ (Finset.mem_filter.1 hi2).2.1
      exact (ne_of_gt (Finset.card_lt_card hss)) hc
  · intro i
    convert Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2
        ⟨(fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2.2⟩ :
          (Finset.univ.filter fun j : Fin m ↦ j < i ∧ b j = b i) ⊆
          (Finset.univ.filter fun j : Fin m ↦ b j = b i)),
        fun hEq ↦ by
          have hi : i ∈ Finset.univ.filter fun j : Fin m ↦ b j = b i :=
            Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
          rw [← hEq] at hi
          exact lt_irrefl i (Finset.mem_filter.1 hi).2.1⟩)

/-- Projection recovers the underlying tuple from `canonY`. -/
theorem saOrbitProj_canonY {β : Type w} {m : ℕ} (b : Fin m → β) :
    saOrbitProj (canonY b) = b := by rfl

private lemma saOrbitMset_canonY {β : Type w} {m : ℕ} (b : Fin m → β) :
    saOrbitMset (canonY b) = Finset.univ.val.map b := rfl

/-- Arbitrary fixed representative `⟨U⟩ ∈ SAOrbitY β m` for a size-`m` multiset `U` of `β`
(`main.tex:456`). -/
private noncomputable def repY {β : Type w} {m : ℕ} (U : Multiset β) (hU : U.card = m) :
    SAOrbitY β m :=
  canonY (fun i : Fin m ↦ U.toList.get (Fin.cast (by rw [Multiset.length_toList, hU]) i))

private lemma saOrbitMset_repY {β : Type w} {m : ℕ} (U : Multiset β) (hU : U.card = m) :
    saOrbitMset (repY U hU) = U := by
  classical
  rw [repY, saOrbitMset_canonY]
  have hlen : U.toList.length = m := by rw [Multiset.length_toList, hU]
  have heq : (Finset.univ.val.map fun i : Fin m ↦
      U.toList.get (Fin.cast hlen.symm i)) = Multiset.ofList U.toList := by
    have hfin : (Finset.univ : Finset (Fin m)).val = Multiset.ofList (List.finRange m) := rfl
    rw [hfin]
    change Multiset.ofList (List.map (fun i : Fin m ↦ U.toList.get (Fin.cast hlen.symm i))
      (List.finRange m)) = Multiset.ofList U.toList
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp
  rw [heq, Multiset.coe_toList]

/-- Representative `⟨b⟩ = ⟨{{b_1, …, b_m}}⟩ ∈ SAOrbitY β m` (`main.tex:457-458`). -/
noncomputable def angleY {β : Type w} {m : ℕ} (b : Fin m → β) : SAOrbitY β m :=
  repY (Finset.univ.val.map b) (by simp)

private lemma saOrbitMset_angleY {β : Type w} {m : ℕ} (b : Fin m → β) :
    saOrbitMset (angleY b) = Finset.univ.val.map b :=
  saOrbitMset_repY _ _

/-- Two tuples with the same multiset of entries have the same `angleY` representative. -/
theorem angleY_eq_of_mset_eq {β : Type w} {m : ℕ} {b₁ b₂ : Fin m → β}
    (h : Finset.univ.val.map b₁ = Finset.univ.val.map b₂) :
    angleY b₁ = angleY b₂ := by
  unfold angleY
  congr 1

/-! ### Step 3: Permutation-orbit structures `X₁`, `X₂` and Claims 1–3 -/

/-- The repaired construction of `X₁` and `X₂` (`main.tex:461-478`, indexed by `J = Constraint A`
using the rational `SA^1` solution) and proofs of Claims 1–3 (`main.tex:480-527`). -/
private theorem sa1_implies_decomp_orbit {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (sol : SASolution 1 A B) :
    ∃ (m : ℕ) (X₁ X₂ : RelStruct σ (α × SAOrbitY β m)),
      Nonempty (RelHom A X₁) ∧ HasCommonEquitablePartition X₁ X₂ ∧ Nonempty (RelHom X₂ B) := by
  classical
  obtain ⟨m, nVar, nConstr, hm_pos, hVar_sum, hMarg, hInvalid⟩ := exists_int_sa1 sol
  have hConstr_sum : ∀ c : Constraint A, ∑ g : c.varFinset → β, nConstr c g = m := fun c ↦ by
    let u₀ : c.varFinset := ⟨c.tuple ⟨0, σ.arity_pos c.sym⟩, c.tuple_mem_varFinset _⟩
    calc ∑ g : c.varFinset → β, nConstr c g
        = ∑ g : c.varFinset → β, ∑ b : β, (if g u₀ = b then nConstr c g else 0) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_eq_single (g u₀)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ b : β, ∑ g : c.varFinset → β, (if g u₀ = b then nConstr c g else 0) :=
          Finset.sum_comm
      _ = ∑ b : β, nVar u₀.1 b := Finset.sum_congr rfl fun b _ ↦ hMarg c u₀ b
      _ = m := hVar_sum u₀.1
  let Gfun : ∀ c : Constraint A, Fin m → (c.varFinset → β) := fun c ↦
    (exists_tuple_of_counts (nConstr c) (hConstr_sum c)).choose
  have hGfun_cnt : ∀ (c : Constraint A) (g : c.varFinset → β),
      (Finset.univ.filter fun k : Fin m ↦ Gfun c k = g).card = nConstr c g := fun c ↦
    (exists_tuple_of_counts (nConstr c) (hConstr_sum c)).choose_spec
  have hGfun_valid : ∀ (c : Constraint A) (k : Fin m),
      (fun i ↦ Gfun c k ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym := fun c k ↦ by
    by_contra hnot
    have h0 := hInvalid c (Gfun c k) hnot
    have hpos : 0 < (Finset.univ.filter fun k' : Fin m ↦ Gfun c k' = Gfun c k).card :=
      Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩⟩
    rw [hGfun_cnt c (Gfun c k), h0] at hpos
    exact Nat.lt_irrefl 0 hpos
  let bMat : ∀ (c : Constraint A), Fin (σ.arity c.sym) → Fin m → β := fun c s k ↦
    Gfun c k ⟨c.tuple s, c.tuple_mem_varFinset s⟩
  have hbMat_eq : ∀ (c : Constraint A) {s₁ s₂ : Fin (σ.arity c.sym)},
      c.tuple s₁ = c.tuple s₂ → bMat c s₁ = bMat c s₂ := fun c {s₁ s₂} h ↦ funext fun k ↦ by
    dsimp only [bMat]
    congr 1; exact Subtype.ext h
  let varMset : α → Multiset β := fun a ↦ ∑ b : β, Multiset.replicate (nVar a b) b
  have hvarMset_card : ∀ a : α, (varMset a).card = m := fun a ↦ by
    rw [show varMset a = ∑ b : β, Multiset.replicate (nVar a b) b from rfl, multiset_card_sum]
    simpa only [Multiset.card_replicate] using hVar_sum a
  have hbMat_mset : ∀ (c : Constraint A) (s : Fin (σ.arity c.sym)),
      Finset.univ.val.map (bMat c s) = varMset (c.tuple s) := fun c s ↦ by
    ext b
    let u : c.varFinset := ⟨c.tuple s, c.tuple_mem_varFinset s⟩
    have hrhs : (varMset (c.tuple s)).count b = nVar u.1 b := by
      simp only [varMset, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_eq_single b]
      · simp [u]
      · intro b' _ hb'; simp [hb']
      · intro h; exact (h (Finset.mem_univ b)).elim
    rw [hrhs, ← hMarg c u b, multiset_count_map_eq_card_filter]
    have hpart : (Finset.univ.filter fun k : Fin m ↦ bMat c s k = b) =
        (Finset.univ.filter fun g : c.varFinset → β ↦ g u = b).biUnion
          (fun g ↦ Finset.univ.filter fun k : Fin m ↦ Gfun c k = g) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hk; exact ⟨Gfun c k, hk, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact hg
    rw [hpart, Finset.card_biUnion (fun g₁ _ g₂ _ hne ↦ Finset.disjoint_filter.2
      fun k _ h1 h2 ↦ hne (h1.symm.trans h2)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs
    · exact hGfun_cnt c g
    · rfl
  let XVert := α × SAOrbitY β m
  let permX : XVert → Equiv.Perm (Fin m) → XVert := fun x τ ↦ (x.1, saOrbitPerm x.2 τ)
  let tup1 : ∀ (c : Constraint A) (τ : Equiv.Perm (Fin m)), Fin (σ.arity c.sym) → XVert :=
    fun c τ s ↦ permX (c.tuple s, angleY (bMat c s)) τ
  let tup2 : ∀ (c : Constraint A) (τ : Equiv.Perm (Fin m)), Fin (σ.arity c.sym) → XVert :=
    fun c τ s ↦ permX (c.tuple s, canonY (bMat c s)) τ
  let X₁ : RelStruct σ XVert :=
    { rel := fun R ↦ @Finset.filter (Fin (σ.arity R) → XVert)
        (fun t ↦ ∃ (c : Constraint A) (hR : c.sym = R) (τ : Equiv.Perm (Fin m)),
          t = fun s ↦ tup1 c τ (Fin.cast (congrArg σ.arity hR.symm) s))
        (Classical.decPred _) Finset.univ }
  let X₂ : RelStruct σ XVert :=
    { rel := fun R ↦ @Finset.filter (Fin (σ.arity R) → XVert)
        (fun t ↦ ∃ (c : Constraint A) (hR : c.sym = R) (τ : Equiv.Perm (Fin m)),
          t = fun s ↦ tup2 c τ (Fin.cast (congrArg σ.arity hR.symm) s))
        (Classical.decPred _) Finset.univ }
  have hmemX₁ : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → XVert), t ∈ X₁.rel R ↔
      ∃ (c : Constraint A) (hR : c.sym = R) (τ : Equiv.Perm (Fin m)),
        t = fun s ↦ tup1 c τ (Fin.cast (congrArg σ.arity hR.symm) s) := fun R t ↦
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ t))
  have hmemX₂ : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → XVert), t ∈ X₂.rel R ↔
      ∃ (c : Constraint A) (hR : c.sym = R) (τ : Equiv.Perm (Fin m)),
        t = fun s ↦ tup2 c τ (Fin.cast (congrArg σ.arity hR.symm) s) := fun R t ↦
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ t))
  -- Claim 1 (`cla:2`): `A → X₁`
  have hClaim1 : Nonempty (RelHom A X₁) := by
    refine ⟨{ toFun := fun a ↦ (a, repY (varMset a) (hvarMset_card a)), map_rel' := ?_ }⟩
    intro R t ht
    let c : Constraint A := Constraint.mk R t ht
    refine (hmemX₁ R _).2 ⟨c, rfl, 1, funext fun s ↦ ?_⟩
    dsimp only [Function.comp_apply, tup1, permX, Fin.cast_refl]
    rw [saOrbitPerm_one]
    congr 1
    unfold angleY
    congr 1
    exact (hbMat_mset c s).symm
  -- Claim 2: `X₂ → B`
  have hClaim2 : Nonempty (RelHom X₂ B) := by
    refine ⟨{ toFun := fun x ↦ saOrbitProj x.2 ⟨0, hm_pos⟩, map_rel' := ?_ }⟩
    intro R t ht
    obtain ⟨c, hR, τ, rfl⟩ := (hmemX₂ R t).1 ht
    rcases c with ⟨Rc, ⟨u, hu⟩⟩
    dsimp only [Constraint.sym_sigma] at hR
    subst hR
    have hfun : (fun s ↦ saOrbitProj (tup2 (Constraint.mk Rc u hu) τ s).2 ⟨0, hm_pos⟩) =
        fun s ↦ Gfun (Constraint.mk Rc u hu) (τ ⟨0, hm_pos⟩)
          ⟨u s, (Constraint.mk Rc u hu).tuple_mem_varFinset s⟩ := funext fun s ↦ rfl
    change (fun s ↦ saOrbitProj (tup2 (Constraint.mk Rc u hu) τ s).2 ⟨0, hm_pos⟩) ∈ B.rel Rc
    rw [hfun]
    exact hGfun_valid (Constraint.mk Rc u hu) (τ ⟨0, hm_pos⟩)
  -- Constraint indexing bijections for `X₁` and `X₂`
  let mkC1 : Constraint A × Equiv.Perm (Fin m) → Constraint X₁ := fun ⟨c, τ⟩ ↦
    Constraint.mk c.sym (tup1 c τ) ((hmemX₁ c.sym (tup1 c τ)).2 ⟨c, rfl, τ, rfl⟩)
  let mkC2 : Constraint A × Equiv.Perm (Fin m) → Constraint X₂ := fun ⟨c, τ⟩ ↦
    Constraint.mk c.sym (tup2 c τ) ((hmemX₂ c.sym (tup2 c τ)).2 ⟨c, rfl, τ, rfl⟩)
  have hmkC1_bij : Function.Bijective mkC1 := by
    constructor
    · rintro ⟨c₁, τ₁⟩ ⟨c₂, τ₂⟩ heq
      have hsym : c₁.sym = c₂.sym := congrArg (Constraint.sym (A := X₁)) heq
      rcases c₁ with ⟨R₁, ⟨u₁, hu₁⟩⟩; rcases c₂ with ⟨R₂, ⟨u₂, hu₂⟩⟩
      dsimp only [Constraint.sym_sigma] at hsym; subst hsym
      have htup : tup1 (Constraint.mk R₁ u₁ hu₁) τ₁ = tup1 (Constraint.mk R₁ u₂ hu₂) τ₂ :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
      have hu : u₁ = u₂ := funext fun s ↦ congrArg Prod.fst (congrFun htup s)
      subst hu
      have h0 : saOrbitPerm (angleY (bMat (Constraint.mk R₁ u₁ hu₁) ⟨0, σ.arity_pos R₁⟩)) τ₁ =
          saOrbitPerm (angleY (bMat (Constraint.mk R₁ u₁ hu₁) ⟨0, σ.arity_pos R₁⟩)) τ₂ :=
        congrArg Prod.snd (congrFun htup ⟨0, σ.arity_pos R₁⟩)
      exact Prod.ext rfl (saOrbitPerm_injective _ h0)
    · rintro ⟨R, ⟨t, ht⟩⟩
      obtain ⟨c, hR, τ, rfl⟩ := (hmemX₁ R t).1 ht
      rcases c with ⟨Rc, ⟨u, hu⟩⟩
      dsimp only [Constraint.sym_sigma] at hR; subst hR
      exact ⟨(Constraint.mk Rc u hu, τ), rfl⟩
  have hmkC2_bij : Function.Bijective mkC2 := by
    constructor
    · rintro ⟨c₁, τ₁⟩ ⟨c₂, τ₂⟩ heq
      have hsym : c₁.sym = c₂.sym := congrArg (Constraint.sym (A := X₂)) heq
      rcases c₁ with ⟨R₁, ⟨u₁, hu₁⟩⟩; rcases c₂ with ⟨R₂, ⟨u₂, hu₂⟩⟩
      dsimp only [Constraint.sym_sigma] at hsym; subst hsym
      have htup : tup2 (Constraint.mk R₁ u₁ hu₁) τ₁ = tup2 (Constraint.mk R₁ u₂ hu₂) τ₂ :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
      have hu : u₁ = u₂ := funext fun s ↦ congrArg Prod.fst (congrFun htup s)
      subst hu
      have h0 : saOrbitPerm (canonY (bMat (Constraint.mk R₁ u₁ hu₁) ⟨0, σ.arity_pos R₁⟩)) τ₁ =
          saOrbitPerm (canonY (bMat (Constraint.mk R₁ u₁ hu₁) ⟨0, σ.arity_pos R₁⟩)) τ₂ :=
        congrArg Prod.snd (congrFun htup ⟨0, σ.arity_pos R₁⟩)
      exact Prod.ext rfl (saOrbitPerm_injective _ h0)
    · rintro ⟨R, ⟨t, ht⟩⟩
      obtain ⟨c, hR, τ, rfl⟩ := (hmemX₂ R t).1 ht
      rcases c with ⟨Rc, ⟨u, hu⟩⟩
      dsimp only [Constraint.sym_sigma] at hR; subst hR
      exact ⟨(Constraint.mk Rc u hu, τ), rfl⟩
  let eC1 : Constraint A × Equiv.Perm (Fin m) ≃ Constraint X₁ := Equiv.ofBijective mkC1 hmkC1_bij
  let eC2 : Constraint A × Equiv.Perm (Fin m) ≃ Constraint X₂ := Equiv.ofBijective mkC2 hmkC2_bij
  have heC1_inv : ∀ p, eC1.symm (mkC1 p) = p := fun p ↦ eC1.symm_apply_apply p
  have heC2_inv : ∀ p, eC2.symm (mkC2 p) = p := fun p ↦ eC2.symm_apply_apply p
  -- Claim 3 (`cla:3`): `HasCommonEquitablePartition X₁ X₂`
  let orbitKey : XVert → α × Multiset β := fun x ↦ (x.1, saOrbitMset x.2)
  let Keys : Finset (α × Multiset β) := Finset.univ.image orbitKey
  let eI : Keys ≃ Fin Keys.card := Fintype.equivFinOfCardEq (Fintype.card_coe Keys)
  let eJ : Constraint A ≃ Fin (Fintype.card (Constraint A)) := Fintype.equivFin (Constraint A)
  let elemCls : XVert → Fin Keys.card := fun x ↦
    eI ⟨orbitKey x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let constrCls1 : Constraint X₁ → Fin (Fintype.card (Constraint A)) := fun C ↦ eJ (eC1.symm C).1
  let constrCls2 : Constraint X₂ → Fin (Fintype.card (Constraint A)) := fun C ↦ eJ (eC2.symm C).1
  have helemCls_iff : ∀ x₁ x₂ : XVert, elemCls x₁ = elemCls x₂ ↔
      ∃ τ : Equiv.Perm (Fin m), permX x₁ τ = x₂ := fun x₁ x₂ ↦ by
    constructor
    · intro h
      have hk : orbitKey x₁ = orbitKey x₂ := congrArg Subtype.val (eI.injective h)
      have ha : x₁.1 = x₂.1 := congrArg (Prod.fst : α × Multiset β → α) hk
      have hm : saOrbitMset x₁.2 = saOrbitMset x₂.2 := congrArg Prod.snd hk
      obtain ⟨τ, hτ, _⟩ := existsUnique_perm_of_mset_eq hm
      exact ⟨τ, Prod.ext ha hτ⟩
    · rintro ⟨τ, rfl⟩
      exact congrArg eI (Subtype.ext (Prod.ext rfl (saOrbitMset_perm x₁.2 τ).symm))
  have hlabel1_perm : ∀ (x : XVert) (c : Constraint A) (τ ρ : Equiv.Perm (Fin m)),
      labelMatrix X₁ (permX x ρ) (mkC1 (c, τ * ρ)) = labelMatrix X₁ x (mkC1 (c, τ)) :=
    fun x c τ ρ ↦ by
      refine Sigma.ext rfl (heq_of_eq ?_)
      change labelSet X₁ (permX x ρ) (mkC1 (c, τ * ρ)) = labelSet X₁ x (mkC1 (c, τ))
      refine Finset.ext fun (s : Fin (σ.arity c.sym)) ↦ ?_
      refine (mem_labelSet_iff X₁ (permX x ρ) (mkC1 (c, τ * ρ)) s).trans
        (Iff.trans ?_ (mem_labelSet_iff X₁ x (mkC1 (c, τ)) s).symm)
      change permX (c.tuple s, angleY (bMat c s)) (τ * ρ) = permX x ρ ↔
        permX (c.tuple s, angleY (bMat c s)) τ = x
      constructor
      · intro h
        have h1' : c.tuple s = x.1 := congrArg Prod.fst h
        have h2' : saOrbitPerm (saOrbitPerm (angleY (bMat c s)) τ) ρ = saOrbitPerm x.2 ρ := by
          rw [saOrbitPerm_mul]; exact congrArg Prod.snd h
        have h2'' : saOrbitPerm (angleY (bMat c s)) τ = x.2 := by
          have := congrArg (fun y ↦ saOrbitPerm y ρ⁻¹) h2'
          simpa only [saOrbitPerm_mul, mul_assoc, mul_inv_cancel, mul_one,
            saOrbitPerm_one] using this
        exact Prod.ext h1' h2''
      · intro h
        have h1' : c.tuple s = x.1 := congrArg Prod.fst h
        have h2' : saOrbitPerm (angleY (bMat c s)) τ = x.2 := congrArg Prod.snd h
        exact Prod.ext h1' (by dsimp only [permX]; rw [← saOrbitPerm_mul, h2'])
  have hlabel2_perm : ∀ (x : XVert) (c : Constraint A) (τ ρ : Equiv.Perm (Fin m)),
      labelMatrix X₂ (permX x ρ) (mkC2 (c, τ * ρ)) = labelMatrix X₂ x (mkC2 (c, τ)) :=
    fun x c τ ρ ↦ by
      refine Sigma.ext rfl (heq_of_eq ?_)
      change labelSet X₂ (permX x ρ) (mkC2 (c, τ * ρ)) = labelSet X₂ x (mkC2 (c, τ))
      refine Finset.ext fun (s : Fin (σ.arity c.sym)) ↦ ?_
      refine (mem_labelSet_iff X₂ (permX x ρ) (mkC2 (c, τ * ρ)) s).trans
        (Iff.trans ?_ (mem_labelSet_iff X₂ x (mkC2 (c, τ)) s).symm)
      change permX (c.tuple s, canonY (bMat c s)) (τ * ρ) = permX x ρ ↔
        permX (c.tuple s, canonY (bMat c s)) τ = x
      constructor
      · intro h
        have h1' : c.tuple s = x.1 := congrArg Prod.fst h
        have h2' : saOrbitPerm (saOrbitPerm (canonY (bMat c s)) τ) ρ = saOrbitPerm x.2 ρ := by
          rw [saOrbitPerm_mul]; exact congrArg Prod.snd h
        have h2'' : saOrbitPerm (canonY (bMat c s)) τ = x.2 := by
          have := congrArg (fun y ↦ saOrbitPerm y ρ⁻¹) h2'
          simpa only [saOrbitPerm_mul, mul_assoc, mul_inv_cancel, mul_one,
            saOrbitPerm_one] using this
        exact Prod.ext h1' h2''
      · intro h
        have h1' : c.tuple s = x.1 := congrArg Prod.fst h
        have h2' : saOrbitPerm (canonY (bMat c s)) τ = x.2 := congrArg Prod.snd h
        exact Prod.ext h1' (by dsimp only [permX]; rw [← saOrbitPerm_mul, h2'])
  have hrepI : ∀ i : Fin Keys.card, ∃ x : XVert, elemCls x = i := fun i ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 (eI.symm i).2
    refine ⟨x, ?_⟩
    change eI ⟨orbitKey x, _⟩ = i
    have hsub : (⟨orbitKey x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ : Keys) = eI.symm i :=
      Subtype.ext hx
    rw [hsub, eI.apply_symm_apply]
  -- Constancy of `cParam` and `dParam` for both `X₁` and `X₂`
  let cP1 : Label σ → Fin Keys.card → Fin (Fintype.card (Constraint A)) → ℕ := fun ℓ i j ↦
    Nat.card {C : Constraint X₁ // constrCls1 C = j ∧ labelMatrix X₁ (hrepI i).choose C = ℓ}
  let dP1 : Label σ → Fin (Fintype.card (Constraint A)) → Fin Keys.card → ℕ := fun ℓ j i ↦
    Nat.card {x : XVert // elemCls x = i ∧ labelMatrix X₁ x (mkC1 (eJ.symm j, 1)) = ℓ}
  let cP2 : Label σ → Fin Keys.card → Fin (Fintype.card (Constraint A)) → ℕ := fun ℓ i j ↦
    Nat.card {C : Constraint X₂ // constrCls2 C = j ∧ labelMatrix X₂ (hrepI i).choose C = ℓ}
  let dP2 : Label σ → Fin (Fintype.card (Constraint A)) → Fin Keys.card → ℕ := fun ℓ j i ↦
    Nat.card {x : XVert // elemCls x = i ∧ labelMatrix X₂ x (mkC2 (eJ.symm j, 1)) = ℓ}
  have hc1_eq : ∀ (i : Fin Keys.card) (x : XVert), elemCls x = i →
      ∀ (ℓ : Label σ) (j : Fin (Fintype.card (Constraint A))),
      Nat.card {C : Constraint X₁ // constrCls1 C = j ∧ labelMatrix X₁ x C = ℓ} = cP1 ℓ i j := by
    intro i x hx ℓ j
    obtain ⟨ρ, hρ⟩ := (helemCls_iff (hrepI i).choose x).1 ((hrepI i).choose_spec.trans hx.symm)
    subst hρ
    refine Nat.card_congr
      { toFun := fun ⟨C, hCj, hCl⟩ ↦
          let p := eC1.symm C
          ⟨mkC1 (p.1, p.2 * ρ⁻¹),
            (congrArg (fun q ↦ eJ q.1) (heC1_inv (p.1, p.2 * ρ⁻¹))).trans hCj, by
            have hCeq : C = mkC1 (p.1, p.2) := (eC1.apply_symm_apply C).symm
            rw [hCeq] at hCl
            have hl := hlabel1_perm (hrepI i).choose p.1 (p.2 * ρ⁻¹) ρ
            rw [mul_assoc, inv_mul_cancel, mul_one] at hl
            exact hl.symm.trans hCl⟩
        invFun := fun ⟨C, hCj, hCl⟩ ↦
          let p := eC1.symm C
          ⟨mkC1 (p.1, p.2 * ρ),
            (congrArg (fun q ↦ eJ q.1) (heC1_inv (p.1, p.2 * ρ))).trans hCj, by
            have hCeq : C = mkC1 (p.1, p.2) := (eC1.apply_symm_apply C).symm
            rw [hCeq] at hCl
            exact (hlabel1_perm (hrepI i).choose p.1 p.2 ρ).trans hCl⟩
        left_inv := fun ⟨C, _, _⟩ ↦ Subtype.ext (by
          have hq := heC1_inv ((eC1.symm C).1, (eC1.symm C).2 * ρ⁻¹)
          have h1 := congrArg Prod.fst hq
          have h2 := congrArg Prod.snd hq
          have hpair : ((eC1.symm (mkC1 ((eC1.symm C).1, (eC1.symm C).2 * ρ⁻¹))).1,
              (eC1.symm (mkC1 ((eC1.symm C).1, (eC1.symm C).2 * ρ⁻¹))).2 * ρ) = eC1.symm C :=
            Prod.ext h1 (by rw [h2, mul_assoc, inv_mul_cancel, mul_one])
          exact (congrArg mkC1 hpair).trans (eC1.apply_symm_apply C))
        right_inv := fun ⟨C, _, _⟩ ↦ Subtype.ext (by
          have hq := heC1_inv ((eC1.symm C).1, (eC1.symm C).2 * ρ)
          have h1 := congrArg Prod.fst hq
          have h2 := congrArg Prod.snd hq
          have hpair : ((eC1.symm (mkC1 ((eC1.symm C).1, (eC1.symm C).2 * ρ))).1,
              (eC1.symm (mkC1 ((eC1.symm C).1, (eC1.symm C).2 * ρ))).2 * ρ⁻¹) = eC1.symm C :=
            Prod.ext h1 (by rw [h2, mul_assoc, mul_inv_cancel, mul_one])
          exact (congrArg mkC1 hpair).trans (eC1.apply_symm_apply C)) }
  have hc2_eq : ∀ (i : Fin Keys.card) (x : XVert), elemCls x = i →
      ∀ (ℓ : Label σ) (j : Fin (Fintype.card (Constraint A))),
      Nat.card {C : Constraint X₂ // constrCls2 C = j ∧ labelMatrix X₂ x C = ℓ} = cP2 ℓ i j := by
    intro i x hx ℓ j
    obtain ⟨ρ, hρ⟩ := (helemCls_iff (hrepI i).choose x).1 ((hrepI i).choose_spec.trans hx.symm)
    subst hρ
    refine Nat.card_congr
      { toFun := fun ⟨C, hCj, hCl⟩ ↦
          let p := eC2.symm C
          ⟨mkC2 (p.1, p.2 * ρ⁻¹),
            (congrArg (fun q ↦ eJ q.1) (heC2_inv (p.1, p.2 * ρ⁻¹))).trans hCj, by
            have hCeq : C = mkC2 (p.1, p.2) := (eC2.apply_symm_apply C).symm
            rw [hCeq] at hCl
            have hl := hlabel2_perm (hrepI i).choose p.1 (p.2 * ρ⁻¹) ρ
            rw [mul_assoc, inv_mul_cancel, mul_one] at hl
            exact hl.symm.trans hCl⟩
        invFun := fun ⟨C, hCj, hCl⟩ ↦
          let p := eC2.symm C
          ⟨mkC2 (p.1, p.2 * ρ),
            (congrArg (fun q ↦ eJ q.1) (heC2_inv (p.1, p.2 * ρ))).trans hCj, by
            have hCeq : C = mkC2 (p.1, p.2) := (eC2.apply_symm_apply C).symm
            rw [hCeq] at hCl
            exact (hlabel2_perm (hrepI i).choose p.1 p.2 ρ).trans hCl⟩
        left_inv := fun ⟨C, _, _⟩ ↦ Subtype.ext (by
          have hq := heC2_inv ((eC2.symm C).1, (eC2.symm C).2 * ρ⁻¹)
          have h1 := congrArg Prod.fst hq
          have h2 := congrArg Prod.snd hq
          have hpair : ((eC2.symm (mkC2 ((eC2.symm C).1, (eC2.symm C).2 * ρ⁻¹))).1,
              (eC2.symm (mkC2 ((eC2.symm C).1, (eC2.symm C).2 * ρ⁻¹))).2 * ρ) = eC2.symm C :=
            Prod.ext h1 (by rw [h2, mul_assoc, inv_mul_cancel, mul_one])
          exact (congrArg mkC2 hpair).trans (eC2.apply_symm_apply C))
        right_inv := fun ⟨C, _, _⟩ ↦ Subtype.ext (by
          have hq := heC2_inv ((eC2.symm C).1, (eC2.symm C).2 * ρ)
          have h1 := congrArg Prod.fst hq
          have h2 := congrArg Prod.snd hq
          have hpair : ((eC2.symm (mkC2 ((eC2.symm C).1, (eC2.symm C).2 * ρ))).1,
              (eC2.symm (mkC2 ((eC2.symm C).1, (eC2.symm C).2 * ρ))).2 * ρ⁻¹) = eC2.symm C :=
            Prod.ext h1 (by rw [h2, mul_assoc, mul_inv_cancel, mul_one])
          exact (congrArg mkC2 hpair).trans (eC2.apply_symm_apply C)) }
  have hd1_eq : ∀ (j : Fin (Fintype.card (Constraint A))) (C : Constraint X₁), constrCls1 C = j →
      ∀ (ℓ : Label σ) (i : Fin Keys.card),
      Nat.card {x : XVert // elemCls x = i ∧ labelMatrix X₁ x C = ℓ} = dP1 ℓ j i := by
    intro j C hCj ℓ i
    let p := eC1.symm C
    have hp1 : p.1 = eJ.symm j := eJ.injective (hCj.trans (eJ.apply_symm_apply j).symm)
    have hCeq : C = mkC1 (eJ.symm j, p.2) := by
      have := (eC1.apply_symm_apply C).symm
      rw [← hp1]; exact this
    rw [hCeq]
    refine Nat.card_congr
      { toFun := fun ⟨x, hxi, hxl⟩ ↦
          ⟨permX x p.2⁻¹,
            ((helemCls_iff x (permX x p.2⁻¹)).2 ⟨p.2⁻¹, rfl⟩).symm.trans hxi,
            by
              have hl := hlabel1_perm (permX x p.2⁻¹) (eJ.symm j) 1 p.2
              simp only [one_mul] at hl
              have hxp : permX (permX x p.2⁻¹) p.2 = x :=
                Prod.ext rfl (by
                  dsimp only [permX]; rw [saOrbitPerm_mul, inv_mul_cancel, saOrbitPerm_one])
              rw [hxp] at hl
              exact hl.symm.trans hxl⟩
        invFun := fun ⟨x, hxi, hxl⟩ ↦
          ⟨permX x p.2,
            ((helemCls_iff x (permX x p.2)).2 ⟨p.2, rfl⟩).symm.trans hxi,
            by
              have hl := hlabel1_perm x (eJ.symm j) 1 p.2
              simp only [one_mul] at hl
              exact hl.trans hxl⟩
        left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (Prod.ext rfl (by
          dsimp only [permX]; rw [saOrbitPerm_mul, inv_mul_cancel, saOrbitPerm_one]))
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (Prod.ext rfl (by
          dsimp only [permX]; rw [saOrbitPerm_mul, mul_inv_cancel, saOrbitPerm_one])) }
  have hd2_eq : ∀ (j : Fin (Fintype.card (Constraint A))) (C : Constraint X₂), constrCls2 C = j →
      ∀ (ℓ : Label σ) (i : Fin Keys.card),
      Nat.card {x : XVert // elemCls x = i ∧ labelMatrix X₂ x C = ℓ} = dP2 ℓ j i := by
    intro j C hCj ℓ i
    let p := eC2.symm C
    have hp1 : p.1 = eJ.symm j := eJ.injective (hCj.trans (eJ.apply_symm_apply j).symm)
    have hCeq : C = mkC2 (eJ.symm j, p.2) := by
      have := (eC2.apply_symm_apply C).symm
      rw [← hp1]; exact this
    rw [hCeq]
    refine Nat.card_congr
      { toFun := fun ⟨x, hxi, hxl⟩ ↦
          ⟨permX x p.2⁻¹,
            ((helemCls_iff x (permX x p.2⁻¹)).2 ⟨p.2⁻¹, rfl⟩).symm.trans hxi,
            by
              have hl := hlabel2_perm (permX x p.2⁻¹) (eJ.symm j) 1 p.2
              simp only [one_mul] at hl
              have hxp : permX (permX x p.2⁻¹) p.2 = x :=
                Prod.ext rfl (by
                  dsimp only [permX]; rw [saOrbitPerm_mul, inv_mul_cancel, saOrbitPerm_one])
              rw [hxp] at hl
              exact hl.symm.trans hxl⟩
        invFun := fun ⟨x, hxi, hxl⟩ ↦
          ⟨permX x p.2,
            ((helemCls_iff x (permX x p.2)).2 ⟨p.2, rfl⟩).symm.trans hxi,
            by
              have hl := hlabel2_perm x (eJ.symm j) 1 p.2
              simp only [one_mul] at hl
              exact hl.trans hxl⟩
        left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (Prod.ext rfl (by
          dsimp only [permX]; rw [saOrbitPerm_mul, inv_mul_cancel, saOrbitPerm_one]))
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (Prod.ext rfl (by
          dsimp only [permX]; rw [saOrbitPerm_mul, mul_inv_cancel, saOrbitPerm_one])) }
  -- Block sizes: every `P_i` and `Q^d_j` has size `m! = Fintype.card (Equiv.Perm (Fin m))`
  have hP_card : ∀ i : Fin Keys.card,
      Nat.card {x : XVert // elemCls x = i} = Fintype.card (Equiv.Perm (Fin m)) := fun i ↦ by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.symm (Equiv.ofBijective
      (fun τ : Equiv.Perm (Fin m) ↦ (⟨permX (hrepI i).choose τ,
        ((helemCls_iff (hrepI i).choose _).2 ⟨τ, rfl⟩).symm.trans (hrepI i).choose_spec⟩ :
        {x : XVert // elemCls x = i})) ?_))
    constructor
    · intro τ₁ τ₂ h
      exact saOrbitPerm_injective _ (congrArg (fun p : {x : XVert // elemCls x = i} ↦ p.1.2) h)
    · rintro ⟨x, hx⟩
      obtain ⟨τ, hτ⟩ := (helemCls_iff (hrepI i).choose x).1 ((hrepI i).choose_spec.trans hx.symm)
      exact ⟨τ, Subtype.ext hτ⟩
  have hQ1_card : ∀ j : Fin (Fintype.card (Constraint A)),
      Nat.card {C : Constraint X₁ // constrCls1 C = j} = Fintype.card (Equiv.Perm (Fin m)) :=
    fun j ↦ by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_congr (Equiv.symm
        { toFun := fun τ ↦ ⟨mkC1 (eJ.symm j, τ),
            (congrArg (fun q ↦ eJ q.1) (heC1_inv (eJ.symm j, τ))).trans (eJ.apply_symm_apply j)⟩
          invFun := fun C ↦ (eC1.symm C.1).2
          left_inv := fun τ ↦ congrArg Prod.snd (heC1_inv (eJ.symm j, τ))
          right_inv := fun ⟨C, hCj⟩ ↦ Subtype.ext (by
            change mkC1 (eJ.symm j, (eC1.symm C).2) = C
            have h1 : (eC1.symm C).1 = eJ.symm j :=
              eJ.injective (hCj.trans (eJ.apply_symm_apply j).symm)
            rw [← h1]
            exact eC1.apply_symm_apply C) })
  have hQ2_card : ∀ j : Fin (Fintype.card (Constraint A)),
      Nat.card {C : Constraint X₂ // constrCls2 C = j} = Fintype.card (Equiv.Perm (Fin m)) :=
    fun j ↦ by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.card_congr (Equiv.symm
        { toFun := fun τ ↦ ⟨mkC2 (eJ.symm j, τ),
            (congrArg (fun q ↦ eJ q.1) (heC2_inv (eJ.symm j, τ))).trans (eJ.apply_symm_apply j)⟩
          invFun := fun C ↦ (eC2.symm C.1).2
          left_inv := fun τ ↦ congrArg Prod.snd (heC2_inv (eJ.symm j, τ))
          right_inv := fun ⟨C, hCj⟩ ↦ Subtype.ext (by
            change mkC2 (eJ.symm j, (eC2.symm C).2) = C
            have h1 : (eC2.symm C).1 = eJ.symm j :=
              eJ.injective (hCj.trans (eJ.apply_symm_apply j).symm)
            rw [← h1]
            exact eC2.apply_symm_apply C) })
  -- Equality `dP1 = dP2`
  have hdP_eq : dP1 = dP2 := by
    funext ⟨R, S⟩ j i
    generalize hc_eq : eJ.symm j = c
    by_cases hR : c.sym = R
    · rcases c with ⟨Rc, ⟨u, hu⟩⟩
      dsimp only [Constraint.sym_sigma] at hR; subst hR
      let c' : Constraint A := Constraint.mk Rc u hu
      have hc' : eJ.symm j = c' := hc_eq
      have hnonempty : ∀ S' : Finset (Fin (σ.arity Rc)), S'.Nonempty →
          dP1 ⟨Rc, S'⟩ j i = dP2 ⟨Rc, S'⟩ j i := fun S' ⟨s₀, hs₀⟩ ↦ by
        dsimp only [dP1, dP2]
        rw [hc']
        let x1 : XVert := (u s₀, angleY (bMat c' s₀))
        let x2 : XVert := (u s₀, canonY (bMat c' s₀))
        have hP_iff : elemCls x1 = i ↔ elemCls x2 = i := by
          have heq : elemCls x1 = elemCls x2 := (helemCls_iff x1 x2).2 (by
            have hm : saOrbitMset (angleY (bMat c' s₀)) = saOrbitMset (canonY (bMat c' s₀)) := by
              rw [saOrbitMset_angleY, saOrbitMset_canonY]
            obtain ⟨τ, hτ, _⟩ := existsUnique_perm_of_mset_eq hm
            exact ⟨τ, Prod.ext rfl hτ⟩)
          rw [heq]
        have hl1_iff : ∀ x : XVert, labelMatrix X₁ x (mkC1 (c', 1)) = ⟨Rc, S'⟩ ↔
            x = x1 ∧ ∀ s : Fin (σ.arity Rc), (u s = u s₀ ↔ s ∈ S') := fun x ↦ by
          constructor
          · intro hl
            have hset : labelSet X₁ x (mkC1 (c', 1)) = S' := eq_of_heq (Sigma.mk.inj hl).2
            have hs0_mem : s₀ ∈ labelSet X₁ x (mkC1 (c', 1)) := hset.symm ▸ hs₀
            have hx1 : x = x1 := by
              have h := (mem_labelSet_iff X₁ x (mkC1 (c', 1)) s₀).1 hs0_mem
              exact h.symm.trans (Prod.ext rfl (saOrbitPerm_one _))
            subst hx1
            refine ⟨rfl, fun s ↦ ?_⟩
            have hmem : s ∈ S' ↔ (mkC1 (c', 1)).tuple s = x1 := by
              rw [← hset]; exact mem_labelSet_iff X₁ x1 (mkC1 (c', 1)) s
            refine Iff.trans ?_ hmem.symm
            change u s = u s₀ ↔
              (u s, saOrbitPerm (angleY (bMat c' s)) 1) = (u s₀, angleY (bMat c' s₀))
            rw [saOrbitPerm_one]
            exact ⟨fun h ↦ Prod.ext h (congrArg angleY (hbMat_eq c' h)),
              fun h ↦ congrArg Prod.fst h⟩
          · rintro ⟨rfl, hiff⟩
            refine Sigma.ext rfl (heq_of_eq ?_)
            change labelSet X₁ x1 (mkC1 (c', 1)) = S'
            ext s
            rw [mem_labelSet_iff]
            change (u s, saOrbitPerm (angleY (bMat c' s)) 1) = (u s₀, angleY (bMat c' s₀)) ↔ _
            rw [saOrbitPerm_one]
            exact ⟨fun h ↦ (hiff s).1 (congrArg Prod.fst h),
              fun hs ↦ Prod.ext ((hiff s).2 hs) (congrArg angleY (hbMat_eq c' ((hiff s).2 hs)))⟩
        have hl2_iff : ∀ x : XVert, labelMatrix X₂ x (mkC2 (c', 1)) = ⟨Rc, S'⟩ ↔
            x = x2 ∧ ∀ s : Fin (σ.arity Rc), (u s = u s₀ ↔ s ∈ S') := fun x ↦ by
          constructor
          · intro hl
            have hset : labelSet X₂ x (mkC2 (c', 1)) = S' := eq_of_heq (Sigma.mk.inj hl).2
            have hs0_mem : s₀ ∈ labelSet X₂ x (mkC2 (c', 1)) := hset.symm ▸ hs₀
            have hx2 : x = x2 := by
              have h := (mem_labelSet_iff X₂ x (mkC2 (c', 1)) s₀).1 hs0_mem
              exact h.symm.trans (Prod.ext rfl (saOrbitPerm_one _))
            subst hx2
            refine ⟨rfl, fun s ↦ ?_⟩
            have hmem : s ∈ S' ↔ (mkC2 (c', 1)).tuple s = x2 := by
              rw [← hset]; exact mem_labelSet_iff X₂ x2 (mkC2 (c', 1)) s
            refine Iff.trans ?_ hmem.symm
            change u s = u s₀ ↔
              (u s, saOrbitPerm (canonY (bMat c' s)) 1) = (u s₀, canonY (bMat c' s₀))
            rw [saOrbitPerm_one]
            exact ⟨fun h ↦ Prod.ext h (congrArg canonY (hbMat_eq c' h)),
              fun h ↦ congrArg Prod.fst h⟩
          · rintro ⟨rfl, hiff⟩
            refine Sigma.ext rfl (heq_of_eq ?_)
            change labelSet X₂ x2 (mkC2 (c', 1)) = S'
            ext s
            rw [mem_labelSet_iff]
            change (u s, saOrbitPerm (canonY (bMat c' s)) 1) = (u s₀, canonY (bMat c' s₀)) ↔ _
            rw [saOrbitPerm_one]
            exact ⟨fun h ↦ (hiff s).1 (congrArg Prod.fst h),
              fun hs ↦ Prod.ext ((hiff s).2 hs) (congrArg canonY (hbMat_eq c' ((hiff s).2 hs)))⟩
        refine Nat.card_congr
          { toFun := fun ⟨x, hxi, hxl⟩ ↦
              ⟨x2, hP_iff.1 (((hl1_iff x).1 hxl).1 ▸ hxi),
                (hl2_iff x2).2 ⟨rfl, ((hl1_iff x).1 hxl).2⟩⟩
            invFun := fun ⟨x, hxi, hxl⟩ ↦
              ⟨x1, hP_iff.2 (((hl2_iff x).1 hxl).1 ▸ hxi),
                (hl1_iff x1).2 ⟨rfl, ((hl2_iff x).1 hxl).2⟩⟩
            left_inv := fun ⟨x, _, hxl⟩ ↦ Subtype.ext (((hl1_iff x).1 hxl).1).symm
            right_inv := fun ⟨x, _, hxl⟩ ↦ Subtype.ext (((hl2_iff x).1 hxl).1).symm }
      by_cases hSne : S.Nonempty
      · exact hnonempty S hSne
      · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSne
        subst hSempty
        have hsum1 : ∑ S' : Finset (Fin (σ.arity Rc)), dP1 ⟨Rc, S'⟩ j i =
            Nat.card {x : XVert // elemCls x = i} := by
          simp_rw [dP1, hc', Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [← Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ Finset.disjoint_filter.2
            fun x _ h1 h2 ↦ hne (by have hEq := h1.2.symm.trans h2.2; cases hEq; rfl))]
          congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, hxi, _⟩ ↦ hxi, fun hxi ↦ ⟨labelSet X₁ x (mkC1 (c', 1)), hxi, rfl⟩⟩
        have hsum2 : ∑ S' : Finset (Fin (σ.arity Rc)), dP2 ⟨Rc, S'⟩ j i =
            Nat.card {x : XVert // elemCls x = i} := by
          simp_rw [dP2, hc', Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [← Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ Finset.disjoint_filter.2
            fun x _ h1 h2 ↦ hne (by have hEq := h1.2.symm.trans h2.2; cases hEq; rfl))]
          congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, hxi, _⟩ ↦ hxi, fun hxi ↦ ⟨labelSet X₂ x (mkC2 (c', 1)), hxi, rfl⟩⟩
        have htot : ∑ S' : Finset (Fin (σ.arity Rc)), dP1 ⟨Rc, S'⟩ j i =
            ∑ S' : Finset (Fin (σ.arity Rc)), dP2 ⟨Rc, S'⟩ j i := hsum1.trans hsum2.symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin (σ.arity Rc)))),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin (σ.arity Rc))))] at htot
        have hrest : ∑ S' ∈ Finset.univ.erase ∅, dP1 ⟨Rc, S'⟩ j i =
            ∑ S' ∈ Finset.univ.erase ∅, dP2 ⟨Rc, S'⟩ j i :=
          Finset.sum_congr rfl fun S' hS' ↦
            hnonempty S' (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hS').1)
        omega
    · have h01 : dP1 ⟨R, S⟩ j i = 0 := by
        dsimp only [dP1]; rw [Nat.card_eq_zero]
        left; refine ⟨fun ⟨x, _, hl⟩ ↦ ?_⟩
        rw [hc_eq] at hl
        exact hR (congrArg Sigma.fst hl)
      have h02 : dP2 ⟨R, S⟩ j i = 0 := by
        dsimp only [dP2]; rw [Nat.card_eq_zero]
        left; refine ⟨fun ⟨x, _, hl⟩ ↦ ?_⟩
        rw [hc_eq] at hl
        exact hR (congrArg Sigma.fst hl)
      exact h01.trans h02.symm
  -- Equality `cP1 = cP2` via double counting on `P_i × Q^d_j`
  have hcP_eq : cP1 = cP2 := by
    funext ℓ i j
    have hdc1 : Fintype.card (Equiv.Perm (Fin m)) * cP1 ℓ i j =
        Fintype.card (Equiv.Perm (Fin m)) * dP1 ℓ j i := by
      have hL : Nat.card {p : {x : XVert // elemCls x = i} ×
          {C : Constraint X₁ // constrCls1 C = j} // labelMatrix X₁ p.1.1 p.2.1 = ℓ} =
          Fintype.card (Equiv.Perm (Fin m)) * cP1 ℓ i j := by
        rw [Nat.card_eq_fintype_card]
        let e : {p : {x : XVert // elemCls x = i} ×
            {C : Constraint X₁ // constrCls1 C = j} // labelMatrix X₁ p.1.1 p.2.1 = ℓ} ≃
            Σ x : {x : XVert // elemCls x = i},
              {C : Constraint X₁ // constrCls1 C = j ∧ labelMatrix X₁ x.1 C = ℓ} :=
          { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
            invFun := fun q ↦ ⟨⟨q.1, ⟨q.2.1, q.2.2.1⟩⟩, q.2.2.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun q ↦ by rcases q with ⟨_, ⟨_, _, _⟩⟩; rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        have hterm : ∀ x : {x : XVert // elemCls x = i},
            Fintype.card {C : Constraint X₁ // constrCls1 C = j ∧ labelMatrix X₁ x.1 C = ℓ} =
            cP1 ℓ i j := fun x ↦ by
          rw [← Nat.card_eq_fintype_card]; exact hc1_eq i x.1 x.2 ℓ j
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Nat.card_eq_fintype_card, hP_card i]
      have hR : Nat.card {p : {x : XVert // elemCls x = i} ×
          {C : Constraint X₁ // constrCls1 C = j} // labelMatrix X₁ p.1.1 p.2.1 = ℓ} =
          Fintype.card (Equiv.Perm (Fin m)) * dP1 ℓ j i := by
        rw [Nat.card_eq_fintype_card]
        let e : {p : {x : XVert // elemCls x = i} ×
            {C : Constraint X₁ // constrCls1 C = j} // labelMatrix X₁ p.1.1 p.2.1 = ℓ} ≃
            Σ C : {C : Constraint X₁ // constrCls1 C = j},
              {x : XVert // elemCls x = i ∧ labelMatrix X₁ x C.1 = ℓ} :=
          { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1.1, p.1.1.2, p.2⟩⟩
            invFun := fun q ↦ ⟨⟨⟨q.2.1, q.2.2.1⟩, q.1⟩, q.2.2.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun q ↦ by rcases q with ⟨_, ⟨_, _, _⟩⟩; rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        have hterm : ∀ C : {C : Constraint X₁ // constrCls1 C = j},
            Fintype.card {x : XVert // elemCls x = i ∧ labelMatrix X₁ x C.1 = ℓ} =
            dP1 ℓ j i := fun C ↦ by
          rw [← Nat.card_eq_fintype_card]; exact hd1_eq j C.1 C.2 ℓ i
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Nat.card_eq_fintype_card, hQ1_card j]
      exact hL.symm.trans hR
    have hdc2 : Fintype.card (Equiv.Perm (Fin m)) * cP2 ℓ i j =
        Fintype.card (Equiv.Perm (Fin m)) * dP2 ℓ j i := by
      have hL : Nat.card {p : {x : XVert // elemCls x = i} ×
          {C : Constraint X₂ // constrCls2 C = j} // labelMatrix X₂ p.1.1 p.2.1 = ℓ} =
          Fintype.card (Equiv.Perm (Fin m)) * cP2 ℓ i j := by
        rw [Nat.card_eq_fintype_card]
        let e : {p : {x : XVert // elemCls x = i} ×
            {C : Constraint X₂ // constrCls2 C = j} // labelMatrix X₂ p.1.1 p.2.1 = ℓ} ≃
            Σ x : {x : XVert // elemCls x = i},
              {C : Constraint X₂ // constrCls2 C = j ∧ labelMatrix X₂ x.1 C = ℓ} :=
          { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
            invFun := fun q ↦ ⟨⟨q.1, ⟨q.2.1, q.2.2.1⟩⟩, q.2.2.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun q ↦ by rcases q with ⟨_, ⟨_, _, _⟩⟩; rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        have hterm : ∀ x : {x : XVert // elemCls x = i},
            Fintype.card {C : Constraint X₂ // constrCls2 C = j ∧ labelMatrix X₂ x.1 C = ℓ} =
            cP2 ℓ i j := fun x ↦ by
          rw [← Nat.card_eq_fintype_card]; exact hc2_eq i x.1 x.2 ℓ j
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Nat.card_eq_fintype_card, hP_card i]
      have hR : Nat.card {p : {x : XVert // elemCls x = i} ×
          {C : Constraint X₂ // constrCls2 C = j} // labelMatrix X₂ p.1.1 p.2.1 = ℓ} =
          Fintype.card (Equiv.Perm (Fin m)) * dP2 ℓ j i := by
        rw [Nat.card_eq_fintype_card]
        let e : {p : {x : XVert // elemCls x = i} ×
            {C : Constraint X₂ // constrCls2 C = j} // labelMatrix X₂ p.1.1 p.2.1 = ℓ} ≃
            Σ C : {C : Constraint X₂ // constrCls2 C = j},
              {x : XVert // elemCls x = i ∧ labelMatrix X₂ x C.1 = ℓ} :=
          { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1.1, p.1.1.2, p.2⟩⟩
            invFun := fun q ↦ ⟨⟨⟨q.2.1, q.2.2.1⟩, q.1⟩, q.2.2.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun q ↦ by rcases q with ⟨_, ⟨_, _, _⟩⟩; rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        have hterm : ∀ C : {C : Constraint X₂ // constrCls2 C = j},
            Fintype.card {x : XVert // elemCls x = i ∧ labelMatrix X₂ x C.1 = ℓ} =
            dP2 ℓ j i := fun C ↦ by
          rw [← Nat.card_eq_fintype_card]; exact hd2_eq j C.1 C.2 ℓ i
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Nat.card_eq_fintype_card, hQ2_card j]
      exact hL.symm.trans hR
    have hpos_perm : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos_iff.2 ⟨1⟩
    rw [hdP_eq] at hdc1
    exact Nat.eq_of_mul_eq_mul_left hpos_perm (hdc1.trans hdc2.symm)
  have hClaim3 : HasCommonEquitablePartition X₁ X₂ := by
    rw [hasCommonEquitablePartition_iff]
    let P1 : EquitablePartition X₁ (Fin Keys.card) (Fin (Fintype.card (Constraint A))) :=
      ⟨elemCls, constrCls1, cP1, dP1, hc1_eq, hd1_eq⟩
    let P2 : EquitablePartition X₂ (Fin Keys.card) (Fin (Fintype.card (Constraint A))) :=
      ⟨elemCls, constrCls2, cP2, dP2, hc2_eq, hd2_eq⟩
    exact ⟨Keys.card, Fintype.card (Constraint A), P1, P2, hcP_eq, hdP_eq,
      fun i ↦ rfl, fun j ↦ (hQ1_card j).trans (hQ2_card j).symm⟩
  exact ⟨m, X₁, X₂, hClaim1, hClaim3, hClaim2⟩

/-- Main decomposition of `SA^1` (`main.tex:442-527`): if `SA^1(A, B)` is feasible, then there
exist finite `σ`-structures `X₁` and `X₂` on finite types `Fin n₁` and `Fin n₂` such that
`A → X₁`, `FractionalIso X₁ X₂`, and `X₂ → B`. -/
theorem sa1_implies_decomp_fin {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Finite α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : SAFeasible 1 A B) :
    ∃ (n₁ n₂ : ℕ) (X₁ : RelStruct σ (Fin n₁)) (X₂ : RelStruct σ (Fin n₂)),
      Nonempty (RelHom A X₁) ∧ FractionalIso X₁ X₂ ∧ Nonempty (RelHom X₂ B) := by
  cases nonempty_fintype α
  classical
  obtain ⟨sol⟩ := (saFeasible_iff 1 A B).1 h
  obtain ⟨m, X₁, X₂, ⟨h1⟩, hcep, ⟨h2⟩⟩ := sa1_implies_decomp_orbit sol
  have hfiso : FractionalIso X₁ X₂ := (theorem_digraph X₁ X₂).2.1.2 hcep
  let n := Fintype.card (α × SAOrbitY β m)
  let e : (α × SAOrbitY β m) ≃ Fin n := Fintype.equivFin _
  let X₁' : RelStruct σ (Fin n) := X₁.comapEquiv e.symm
  let X₂' : RelStruct σ (Fin n) := X₂.comapEquiv e.symm
  let iso1 : RelIso X₁ X₁' := (RelStruct.comapEquivIso X₁ e.symm).symm
  let iso2 : RelIso X₂ X₂' := (RelStruct.comapEquivIso X₂ e.symm).symm
  refine ⟨n, n, X₁', X₂', ⟨iso1.toRelHom.comp h1⟩, ?_, ⟨h2.comp iso2.symm.toRelHom⟩⟩
  exact fractionalIso_trans (fractionalIso_trans (fractionalIso_of_relIso iso1.symm) hfiso)
    (fractionalIso_of_relIso iso2)

end Papers.arxiv_2107_02956
