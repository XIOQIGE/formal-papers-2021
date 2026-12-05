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

public import Papers.arxiv_2107_02956.SheraliAdams
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Section 4 Applications

Formalizes Section 4 (`main.tex:529-558`) of `arXiv:2107.02956`:

- **Section 4 Corollary** (`main.tex:533-535`): `saFeasible_iff_of_wlEquiv` proves that for
  `1 ≤ k` and `WLEquiv k A A'`, `SAFeasible k A B ↔ SAFeasible k A' B`. Also proves the Case-1
  counterexample `sec4_corollary_literal_counterexample` to the literal typo `A ≡_k B` in
  `main.tex:534`.
- **Loop-Free Incomparability Lemma** (`main.tex:557`): `exists_loopFree_hom_and_csp_iff` proves
  via an elementary pigeonhole construction that for every finite `A, B` there is a finite
  loop-free structure `A'` with `A' → A` and `(A → B) ↔ (A' → B)`.
- **Comparison of `SA^1` and `BLP`** (`main.tex:544, 557`): `sa1_imp_blp`,
  `blp_imp_sa1_of_isLoopFree`, and `blpFeasible_comp_relHom`.
- **Kun et al. (2012) Characterization**: `blpDecidesCSP_iff_hasSymPolymorphisms` proves from
  first principles (via `Matrix.exists_int_nonneg_mulVec_eq` from `CslibFrontier` and the
  multiset power `Sym^m(B)`) that `BLP` decides `CSP(B)` iff `B` has symmetric polymorphisms of
  all positive arities (`Cslib.Logic.IsPolymorphism`).
- **Section 4 Application Lemma** (`main.tex:547-555`): `csp_wl1_characterization` proves the
  4-way equivalence between `CSPClosedUnderWL1 B`, `SA1DecidesCSP B`, `BLPDecidesCSP B`, and
  `HasSymPolymorphisms B`.

## Main definitions

* `CSPClosedUnderWL1`: `CSP(B)` is closed under `1`-WL equivalence.
* `SA1DecidesCSP`: `SA^1` decides `CSP(B)`.
* `BLPDecidesCSP`: `BLP` decides `CSP(B)`.

## Main results

* `saFeasible_iff_of_wlEquiv`: Section 4 Corollary (`main.tex:533-535`).
* `sec4_corollary_literal_counterexample`: Case-1 counterexample to literal `A ≡_k B` typo.
* `exists_loopFree_hom_and_csp_iff`: Loop-free incomparability lemma (`main.tex:557`).
* `blpDecidesCSP_iff_hasSymPolymorphisms`: Kun et al. (2012) BLP / symmetric-polymorphism theorem.
* `csp_wl1_characterization`: Section 4 Application Lemma (`main.tex:547-555`).
-/

public section

namespace Papers.arxiv_2107_02956

universe u v v' w

/-! ### Basic properties of `WLEquiv`, `SAFeasible`, and `BLPFeasible` -/

/-- `WLEquiv k` is reflexive. -/
theorem wlEquiv_refl {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (k : ℕ) (A : RelStruct σ α) : WLEquiv k A A :=
  (wlEquiv_iff k A A).2 (fractionalIso_refl (starStruct k A))

/-- `WLEquiv k` is symmetric. -/
theorem wlEquiv_symm {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] {k : ℕ} {A : RelStruct σ α} {B : RelStruct σ β}
    (h : WLEquiv k A B) : WLEquiv k B A :=
  (wlEquiv_iff k B A).2 (fractionalIso_symm ((wlEquiv_iff k A B).1 h))

/-- `WLEquiv k` is transitive. -/
theorem wlEquiv_trans {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type v'} {γ : Type w}
    [Fintype α] [Fintype β] [Fintype γ] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β} {C : RelStruct σ γ}
    (hAB : WLEquiv k A B) (hBC : WLEquiv k B C) : WLEquiv k A C :=
  (wlEquiv_iff k A C).2 (fractionalIso_trans ((wlEquiv_iff k A B).1 hAB)
    ((wlEquiv_iff k B C).1 hBC))

/-- Every homomorphism `A → B` yields a feasible `SA^k(A, B)` solution for every `k ≥ 1`. -/
theorem relHom_imp_saFeasible {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    {k : ℕ} (A : RelStruct σ α) (B : RelStruct σ β) (h : RelHom A B) :
    SAFeasible k A B := by
  classical
  refine (saFeasible_iff k A B).2 ⟨{
    pVar := fun U _ _ f ↦ if ∀ u : U, f u = h u.1 then 1 else 0
    pConstr := fun c f ↦ if ∀ u : c.varFinset, f u = h u.1 then 1 else 0
    pVar_mem_Icc := fun _ _ _ _ ↦ by split_ifs <;> constructor <;> norm_num
    pConstr_mem_Icc := fun _ _ ↦ by split_ifs <;> constructor <;> norm_num
    sa1 := fun U _ _ ↦ by
      rw [finSum_eq_sum, Finset.sum_eq_single (fun u : U ↦ h u.1)]
      · simp
      · intro f _ hf
        have hne : ¬ ∀ u : U, f u = h u.1 := fun hall ↦ hf (funext hall)
        simp only [eq_false hne, ↓reduceIte]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    sa2 := fun U V hUV _ _ _ _ f ↦ by
      rw [finSum_eq_sum]
      by_cases hf : ∀ u : U, f u = h u.1
      · simp only [eq_true hf, ↓reduceIte]
        rw [Finset.sum_eq_single (fun v : V ↦ h v.1)]
        · have hall : ∀ u : U, h u.1 = f u := fun u ↦ (hf u).symm
          simp only [eq_true hall, ↓reduceIte]
          simp
        · intro g _ hg
          have hne : ¬ ∀ v : V, g v = h v.1 := fun hall ↦ hg (funext hall)
          simp only [eq_false hne, ↓reduceIte, ite_self]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · simp only [eq_false hf, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        by_cases hres : ∀ u : U, g ⟨u.1, hUV u.2⟩ = f u
        · have hne : ¬ ∀ v : V, g v = h v.1 := fun hg ↦
            hf fun u ↦ (hres u).symm.trans (hg ⟨u.1, hUV u.2⟩)
          simp only [eq_true hres, eq_false hne, ↓reduceIte]
        · simp only [eq_false hres, ↓reduceIte]
    sa3 := fun c U hUc _ _ f ↦ by
      rw [finSum_eq_sum]
      by_cases hf : ∀ u : U, f u = h u.1
      · simp only [eq_true hf, ↓reduceIte]
        rw [Finset.sum_eq_single (fun v : c.varFinset ↦ h v.1)]
        · have hall : ∀ u : U, h u.1 = f u := fun u ↦ (hf u).symm
          simp only [eq_true hall, ↓reduceIte]
          simp
        · intro g _ hg
          have hne : ¬ ∀ v : c.varFinset, g v = h v.1 := fun hall ↦ hg (funext hall)
          simp only [eq_false hne, ↓reduceIte, ite_self]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · simp only [eq_false hf, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        by_cases hres : ∀ u : U, g ⟨u.1, hUc u.2⟩ = f u
        · have hne : ¬ ∀ v : c.varFinset, g v = h v.1 := fun hg ↦
            hf fun u ↦ (hres u).symm.trans (hg ⟨u.1, hUc u.2⟩)
          simp only [eq_true hres, eq_false hne, ↓reduceIte]
        · simp only [eq_false hres, ↓reduceIte]
    sa4 := fun c f hnot ↦ by
      have hne : ¬ ∀ u : c.varFinset, f u = h u.1 := fun hall ↦ by
        apply hnot
        have hEq : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) = h ∘ c.tuple :=
          funext fun i ↦ hall ⟨c.tuple i, c.tuple_mem_varFinset i⟩
        rw [hEq]
        exact h.map_rel c.mem
      simp only [eq_false hne, ↓reduceIte]
  }⟩

/-- Every homomorphism `A → B` yields a feasible `BLP(A, B)` solution. -/
theorem relHom_imp_blpFeasible {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) (h : RelHom A B) :
    BLPFeasible A B := by
  classical
  refine (blpFeasible_iff A B).2 ⟨{
    pVar := fun a b ↦ if h a = b then 1 else 0
    pConstr := fun c t ↦ if h ∘ c.tuple = t.1 then 1 else 0
    pVar_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    pConstr_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
    sum_pVar := fun a ↦ by
      rw [Finset.sum_eq_single (h a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    marginal := fun c i b ↦ by
      let t₀ : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym} :=
        ⟨h ∘ c.tuple, h.map_rel c.mem⟩
      rw [Finset.sum_eq_single t₀]
      · simp only [t₀, ↓reduceIte]
        rfl
      · intro t _ ht
        have hne : h ∘ c.tuple ≠ t.1 := fun heq ↦ ht (Subtype.ext heq.symm)
        simp only [eq_false hne, ↓reduceIte, ite_self]
      · intro h0; exact (h0 (Finset.mem_univ t₀)).elim
  }⟩

/-! ### Section 4 Corollary (`main.tex:533-535`) and Case-1 counterexample -/

private lemma saFeasible_of_wlEquiv {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {α' : Type v'} {β : Type w} [Fintype α] [Fintype α'] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) {A : RelStruct σ α} {A' : RelStruct σ α'} (B : RelStruct σ β)
    (hwl : WLEquiv k A A') (hSA : SAFeasible k A B) :
    SAFeasible k A' B := by
  classical
  have hdecomp : ExistsWL1Decomp (starStruct k A) (starStruct k B) :=
    (theorem_SAk hk A B).2.1 ((theorem_SAk hk A B).1.1 hSA)
  rcases (existsWL1Decomp_iff _ _).1 hdecomp with ⟨n₁, n₂, X₁, X₂, ⟨h1⟩, h12, ⟨h2⟩⟩
  let SA := starStruct k A
  let SA' := starStruct k A'
  let SB := starStruct k B
  let eA : StarElem A k ≃ Fin (Fintype.card (StarElem A k)) := Fintype.equivFin _
  let eA' : StarElem A' k ≃ Fin (Fintype.card (StarElem A' k)) := Fintype.equivFin _
  let eB : StarElem B k ≃ Fin (Fintype.card (StarElem B k)) := Fintype.equivFin _
  let SA_fin := SA.comapEquiv eA.symm
  let SA'_fin := SA'.comapEquiv eA'.symm
  let SB_fin := SB.comapEquiv eB.symm
  let isoA : RelIso SA SA_fin := (RelStruct.comapEquivIso SA eA.symm).symm
  let isoA' : RelIso SA' SA'_fin := (RelStruct.comapEquivIso SA' eA'.symm).symm
  let isoB : RelIso SB_fin SB := RelStruct.comapEquivIso SB eB.symm
  have hfiso : FractionalIso SA'_fin SA_fin :=
    fractionalIso_trans (fractionalIso_of_relIso isoA'.symm)
      (fractionalIso_trans (fractionalIso_symm ((wlEquiv_iff k A A').1 hwl))
        (fractionalIso_of_relIso isoA))
  have hwl01 : WLEquiv 1 SA'_fin SA_fin :=
    (wlEquiv_one_iff_fractionalIso SA'_fin SA_fin).2 hfiso
  let dims : Fin 5 → ℕ :=
    ![Fintype.card (StarElem A' k), Fintype.card (StarElem A k), n₁, n₂,
      Fintype.card (StarElem B k)]
  let Xs : ∀ i : Fin 5, RelStruct (starSig σ k) (Fin (dims i)) := fun i ↦
    match i with
    | ⟨0, _⟩ => SA'_fin
    | ⟨1, _⟩ => SA_fin
    | ⟨2, _⟩ => X₁
    | ⟨3, _⟩ => X₂
    | ⟨4, _⟩ => SB_fin
  apply (theorem_SAk hk A' B).1.2
  refine (existsWL1Chain_iff SA' SB).2 ⟨4, dims, Xs, ⟨isoA'⟩, ⟨isoB⟩, fun i ↦ ?_⟩
  fin_cases i
  · exact Or.inr hwl01
  · exact Or.inl ⟨h1.comp isoA.symm.toRelHom⟩
  · exact Or.inr h12
  · exact Or.inl ⟨isoB.symm.toRelHom.comp h2⟩

/-- **Section 4 Corollary** (`main.tex:533-535`, repaired from literal typo `A ≡_k B` to
`A ≡_k A'`): for every `k ≥ 1`, feasibility of `SA^k(A, B)` is invariant under `k`-WL
equivalence in the first argument. -/
theorem saFeasible_iff_of_wlEquiv {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {α' : Type v'} {β : Type w} [Fintype α] [Fintype α'] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) {A : RelStruct σ α} {A' : RelStruct σ α'} (B : RelStruct σ β)
    (hwl : WLEquiv k A A') :
    SAFeasible k A B ↔ SAFeasible k A' B :=
  ⟨saFeasible_of_wlEquiv hk B hwl, saFeasible_of_wlEquiv hk B (wlEquiv_symm hwl)⟩

/-- Case-1 counterexample to the literal statement of the Section 4 Corollary (`main.tex:533-535`),
which writes `A ≡_k B` in place of `A ≡_k A'`: on `A = B = (Fin 2, ∅)` and `A' = K_2`, all three
are loop-free undirected graphs with `A ≡_1 B` and `SA^1(A, B)` feasible, yet `SA^1(A', B)` is
infeasible. -/
theorem sec4_corollary_literal_counterexample :
    ∃ (A A' B : RelStruct graphSig (Fin 2)),
      IsGraph A ∧ IsGraph A' ∧ IsGraph B ∧
      IsLoopFree A ∧ IsLoopFree A' ∧ IsLoopFree B ∧
      WLEquiv 1 A B ∧ SAFeasible 1 A B ∧ ¬ SAFeasible 1 A' B := by
  let A : RelStruct graphSig (Fin 2) := { rel := fun () ↦ ∅ }
  let A' : RelStruct graphSig (Fin 2) := { rel := fun () ↦ {![(0 : Fin 2), 1], ![1, 0]} }
  have hGA : IsGraph A := (isGraph_iff A).2
    ⟨fun _ _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ Finset.notMem_empty _ h⟩
  have hlfA : IsLoopFree A := (isLoopFree_iff A).2 fun () _ h ↦ (Finset.notMem_empty _ h).elim
  have hA'_mem : ∀ t : Fin 2 → Fin 2, t ∈ A'.rel () ↔ t = ![0, 1] ∨ t = ![1, 0] := fun t ↦ by
    change t ∈ ({![(0 : Fin 2), 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ↔ _
    simp
  have hGA' : IsGraph A' := (isGraph_iff A').2 <| by
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · rw [hA'_mem] at h ⊢
      rcases h with h1 | h2
      · right; funext i; fin_cases i
        · exact congrFun h1 1
        · exact congrFun h1 0
      · left; funext i; fin_cases i
        · exact congrFun h2 1
        · exact congrFun h2 0
    · rw [hA'_mem] at h
      rcases h with h1 | h2
      · exact absurd ((congrFun h1 0).symm.trans (congrFun h1 1)) (by decide)
      · exact absurd ((congrFun h2 0).symm.trans (congrFun h2 1)) (by decide)
  have hlfA' : IsLoopFree A' := (isLoopFree_iff A').2 fun () t ht i j hij ↦ by
    rcases (hA'_mem t).1 ht with rfl | rfl <;>
      (fin_cases i <;> fin_cases j <;> (try rfl) <;> exact absurd hij (by decide))
  have hSA_AB : SAFeasible 1 A A :=
    relHom_imp_saFeasible A A { toFun := id, map_rel' := fun _ _ h ↦ h }
  have hnot : ¬ SAFeasible 1 A' A := by
    intro hSA
    obtain ⟨sol⟩ := (saFeasible_iff 1 A' A).1 hSA
    let c : Constraint A' := Constraint.mk () ![0, 1] ((hA'_mem ![0, 1]).2 (Or.inl rfl))
    have hsum1 := saSolution_sum_pConstr_eq_one (by omega) sol c
    rw [finSum_eq_sum] at hsum1
    have hsum0 : ∑ f : c.varFinset → Fin 2, sol.pConstr c f = 0 :=
      Finset.sum_eq_zero fun f _ ↦ sol.sa4 c f (Finset.notMem_empty _)
    linarith
  exact ⟨A, A', A, hGA, hGA', hGA, hlfA, hlfA', hlfA, wlEquiv_refl 1 A, hSA_AB, hnot⟩

/-! ### Loop-Free Incomparability Lemma (`main.tex:557`) -/

private lemma exists_fiber_card_ge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (r : ℕ) (hcard : r * Fintype.card β < Fintype.card α) :
    ∃ b : β, r < (Finset.univ.filter fun a : α ↦ f a = b).card := by
  by_contra h
  push Not at h
  have hsum : Fintype.card α =
      ∑ b : β, (Finset.univ.filter fun a : α ↦ f a = b).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ ↦ Finset.mem_univ _)
  have hle : ∑ b : β, (Finset.univ.filter fun a : α ↦ f a = b).card ≤ r * Fintype.card β := by
    calc ∑ b : β, (Finset.univ.filter fun a : α ↦ f a = b).card
        ≤ ∑ _b : β, r := Finset.sum_le_sum fun b _ ↦ h b
      _ = Fintype.card β * r := by simp
      _ = r * Fintype.card β := Nat.mul_comm _ _
  omega

private lemma exists_inj_mem_of_card_ge {γ : Type*}
    {s : ℕ} (S : Fin s → Finset γ) (hS : ∀ i : Fin s, s ≤ (S i).card) :
    ∃ f : Fin s → γ, Function.Injective f ∧ ∀ i : Fin s, f i ∈ S i := by
  classical
  have haux : ∀ k : ℕ, (hk : k ≤ s) →
      ∃ f : Fin k → γ, Function.Injective f ∧
        ∀ i : Fin k, f i ∈ S ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hfinj, hfmem⟩ := ih (Nat.le_of_succ_le hk)
      let i_k : Fin s := ⟨k, hk⟩
      let U : Finset γ := Finset.univ.image f
      have hU_card : U.card ≤ k := by
        calc U.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      have hdiff_pos : 0 < (S i_k \ U).card := by
        have h1 : (S i_k).card - U.card ≤ (S i_k \ U).card := Finset.le_card_sdiff U (S i_k)
        have h2 := hS i_k
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hdiff_pos
      obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.1 hx
      let f' : Fin (k + 1) → γ := fun i ↦
        if hi : i.val < k then f ⟨i.val, hi⟩ else x
      refine ⟨f', ?_, ?_⟩
      · intro i j hij
        dsimp only [f'] at hij
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (congrArg (fun a : Fin k ↦ a.val) (hfinj hij))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact (hxU (Finset.mem_image.2 ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩)).elim
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact (hxU (Finset.mem_image.2 ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩)).elim
        · have hi_eq : i.val = k := by omega
          have hj_eq : j.val = k := by omega
          exact Fin.ext (hi_eq.trans hj_eq.symm)
      · intro i
        dsimp only [f']
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          exact hfmem ⟨i.val, hi⟩
        · simp only [hi, ↓reduceDIte]
          have hi_eq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin s) = i_k :=
            Fin.ext (by dsimp [i_k]; omega)
          rw [hi_eq]
          exact hxS
  obtain ⟨f, hfinj, hfmem⟩ := haux s le_rfl
  exact ⟨f, hfinj, fun i ↦ hfmem i⟩

/-- **Loop-Free Incomparability Lemma** (`main.tex:557`): for every finite `σ`-structures `A` and
`B`, there exists a finite loop-free `σ`-structure `A'` such that `A' → A` and
`(A → B) ↔ (A' → B)`. -/
theorem exists_loopFree_hom_and_csp_iff {σ : RelSig.{u}} [Finite σ.Rel]
    {α : Type v} {β : Type w} [Finite α] [Finite β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    ∃ (n : ℕ) (A' : RelStruct σ (Fin n)),
      IsLoopFree A' ∧ Nonempty (RelHom A' A) ∧
      (Nonempty (RelHom A B) ↔ Nonempty (RelHom A' B)) := by
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype α
  cases nonempty_fintype β
  classical
  by_cases hα : IsEmpty α
  · let A0 : RelStruct σ (Fin 0) := { rel := fun _ ↦ ∅ }
    refine ⟨0, A0,
      (isLoopFree_iff A0).2 fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
      ⟨{ toFun := Fin.elim0, map_rel' := fun _ _ h ↦ (Finset.notMem_empty _ h).elim }⟩,
      ⟨fun _ ↦ ⟨{ toFun := Fin.elim0, map_rel' := fun _ _ h ↦ (Finset.notMem_empty _ h).elim }⟩,
       fun _ ↦ ⟨{
         toFun := fun a ↦ hα.elim a
         map_rel' := fun R t _ ↦ hα.elim (t ⟨0, σ.arity_pos R⟩) }⟩⟩⟩
  · rw [not_isEmpty_iff] at hα
    obtain ⟨a₀⟩ := hα
    by_cases hβ : IsEmpty β
    · refine ⟨1, { rel := fun _ ↦ ∅ },
        (isLoopFree_iff _).2 fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
        ⟨{ toFun := fun _ ↦ a₀, map_rel' := fun _ _ h ↦ (Finset.notMem_empty _ h).elim }⟩,
        ⟨fun ⟨h⟩ ↦ hβ.elim (h a₀), fun ⟨h⟩ ↦ hβ.elim (h 0)⟩⟩
    · let r : ℕ := (Finset.univ : Finset σ.Rel).sup σ.arity
      have hr : ∀ R : σ.Rel, σ.arity R ≤ r := fun R ↦
        Finset.le_sup (f := σ.arity) (Finset.mem_univ R)
      let M : ℕ := r * Fintype.card β + 1
      let A₀ : RelStruct σ (α × Fin M) :=
        { rel := fun R ↦
            Finset.univ.filter fun t : Fin (σ.arity R) → α × Fin M ↦
              (fun i ↦ (t i).1) ∈ A.rel R ∧ Function.Injective (fun i ↦ (t i).2) }
      have hA₀_mem : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → α × Fin M),
          t ∈ A₀.rel R ↔
            (fun i ↦ (t i).1) ∈ A.rel R ∧ Function.Injective (fun i ↦ (t i).2) := fun R t ↦ by
        simp [A₀]
      have hlf₀ : IsLoopFree A₀ := (isLoopFree_iff A₀).2 fun R t ht i j hij ↦
        ((hA₀_mem R t).1 ht).2 (congrArg Prod.snd hij)
      let π : RelHom A₀ A :=
        { toFun := Prod.fst
          map_rel' := fun R t ht ↦ ((hA₀_mem R t).1 ht).1 }
      have hiff₀ : Nonempty (RelHom A B) ↔ Nonempty (RelHom A₀ B) := by
        constructor
        · rintro ⟨h⟩; exact ⟨h.comp π⟩
        · rintro ⟨g⟩
          have hfiber : ∀ a : α, ∃ b : β,
              r < (Finset.univ.filter fun j : Fin M ↦ g (a, j) = b).card := fun a ↦
            exists_fiber_card_ge (fun j : Fin M ↦ g (a, j)) r (by simp [M])
          let hfun : α → β := fun a ↦ (hfiber a).choose
          have hfun_card : ∀ a : α,
              r < (Finset.univ.filter fun j : Fin M ↦ g (a, j) = hfun a).card :=
            fun a ↦ (hfiber a).choose_spec
          refine ⟨{ toFun := hfun, map_rel' := fun R t ht ↦ ?_ }⟩
          let S : Fin (σ.arity R) → Finset (Fin M) := fun i ↦
            Finset.univ.filter fun j : Fin M ↦ g (t i, j) = hfun (t i)
          have hS : ∀ i : Fin (σ.arity R), σ.arity R ≤ (S i).card := fun i ↦ by
            have h1 := hr R
            have h2 := hfun_card (t i)
            dsimp only [S]
            omega
          obtain ⟨j, hj_inj, hj_mem⟩ := exists_inj_mem_of_card_ge S hS
          let t' : Fin (σ.arity R) → α × Fin M := fun i ↦ (t i, j i)
          have ht' : t' ∈ A₀.rel R := (hA₀_mem R t').2 ⟨ht, hj_inj⟩
          have hgt' : g ∘ t' = hfun ∘ t := funext fun i ↦ (Finset.mem_filter.1 (hj_mem i)).2
          rw [← hgt']
          exact g.map_rel ht'
      let e : (α × Fin M) ≃ Fin (Fintype.card (α × Fin M)) := Fintype.equivFin _
      let A' := A₀.comapEquiv e.symm
      let iso : RelIso A' A₀ := RelStruct.comapEquivIso A₀ e.symm
      have hlf' : IsLoopFree A' := (isLoopFree_iff A').2 fun R t ht _ _ hij ↦ by
        have ht₀ : iso.toRelHom ∘ t ∈ A₀.rel R := iso.toRelHom.map_rel ht
        exact (isLoopFree_iff A₀).1 hlf₀ R (iso.toRelHom ∘ t) ht₀ (congrArg iso.toRelHom hij)
      refine ⟨Fintype.card (α × Fin M), A', hlf', ⟨π.comp iso.toRelHom⟩, hiff₀.trans ?_⟩
      exact ⟨fun ⟨g⟩ ↦ ⟨g.comp iso.toRelHom⟩, fun ⟨g⟩ ↦ ⟨g.comp iso.symm.toRelHom⟩⟩

/-! ### Comparison of `SA^1` and `BLP` (`main.tex:544, 557`) -/

/-- Feasibility of `BLP` pulls back along homomorphisms in the first argument. -/
theorem blpFeasible_comp_relHom {σ : RelSig.{u}} {α : Type v} {α' : Type v'} {β : Type w}
    [Fintype β] {A' : RelStruct σ α'} {A : RelStruct σ α} {B : RelStruct σ β}
    (h : RelHom A' A) (hblp : BLPFeasible A B) :
    BLPFeasible A' B := by
  obtain ⟨sol⟩ := (blpFeasible_iff A B).1 hblp
  exact (blpFeasible_iff A' B).2 ⟨{
    pVar := fun a' b ↦ sol.pVar (h a') b
    pConstr := fun c' t ↦ sol.pConstr (h.mapConstraint c') t
    pVar_nonneg := fun a' b ↦ sol.pVar_nonneg (h a') b
    pConstr_nonneg := fun c' t ↦ sol.pConstr_nonneg (h.mapConstraint c') t
    sum_pVar := fun a' ↦ sol.sum_pVar (h a')
    marginal := fun c' i b ↦ sol.marginal (h.mapConstraint c') i b
  }⟩

/-- Every feasible `SA^1(A, B)` solution yields a feasible `BLP(A, B)` solution. -/
theorem sa1_imp_blp {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β} (hSA : SAFeasible 1 A B) :
    BLPFeasible A B := by
  classical
  obtain ⟨sol⟩ := (saFeasible_iff 1 A B).1 hSA
  let pV : α → β → ℝ := fun a b ↦ sol.pVar {a} (by simp) (by simp) (fun _ ↦ b)
  let pC : ∀ (c : Constraint A), {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym} → ℝ :=
    fun c t ↦ ∑ f : c.varFinset → β,
      if (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) = t.1 then sol.pConstr c f else 0
  refine (blpFeasible_iff A B).2 ⟨{
    pVar := pV
    pConstr := pC
    pVar_nonneg := fun a b ↦ (sol.pVar_mem_Icc {a} (by simp) (by simp) (fun _ ↦ b)).1
    pConstr_nonneg := fun c t ↦ Finset.sum_nonneg fun f _ ↦ by
      split_ifs
      · exact (sol.pConstr_mem_Icc c f).1
      · exact le_rfl
    sum_pVar := fun a ↦ by
      have hsa1 := sol.sa1 {a} (by simp) (by simp)
      rw [finSum_eq_sum] at hsa1
      rw [← hsa1]
      let e : β ≃ (({a} : Finset α) → β) :=
        { toFun := fun b _ ↦ b
          invFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ funext fun ⟨z, hz⟩ ↦ by
            have hza : z = a := Finset.mem_singleton.1 hz
            subst hza; rfl }
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    marginal := fun c i b ↦ by
      have hsa3 := sol.sa3 c {c.tuple i} (Finset.singleton_subset_iff.2 (c.tuple_mem_varFinset i))
        (by simp) (by simp) (fun _ ↦ b)
      rw [finSum_eq_sum] at hsa3
      change sol.pVar {c.tuple i} _ _ (fun _ ↦ b) = _
      rw [hsa3]
      symm
      have hrhs : ∑ t : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym},
            @ite ℝ (t.1 i = b) (Classical.propDecidable _) (pC c t) 0 =
          ∑ t : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym},
            ∑ f : c.varFinset → β,
              if t.1 i = b ∧ (fun j ↦ f ⟨c.tuple j, c.tuple_mem_varFinset j⟩) = t.1 then
                sol.pConstr c f
              else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [pC]
        by_cases hti : t.1 i = b
        · simp only [eq_true hti, ↓reduceIte, true_and]
        · simp only [eq_false hti, ↓reduceIte, false_and, Finset.sum_const_zero]
      rw [hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hiff : (∀ v : ({c.tuple i} : Finset α),
            f ⟨v.1, Finset.singleton_subset_iff.2 (c.tuple_mem_varFinset i) v.2⟩ = b) ↔
          f ⟨c.tuple i, c.tuple_mem_varFinset i⟩ = b := by
        constructor
        · intro hv; exact hv ⟨c.tuple i, Finset.mem_singleton_self _⟩
        · intro hf ⟨z, hz⟩
          have hz' : z = c.tuple i := Finset.mem_singleton.1 hz
          subst hz'; exact hf
      let tf : Fin (σ.arity c.sym) → β := fun j ↦ f ⟨c.tuple j, c.tuple_mem_varFinset j⟩
      by_cases hmem : tf ∈ B.rel c.sym
      · rw [Finset.sum_eq_single (⟨tf, hmem⟩ : {t // t ∈ B.rel c.sym})]
        · by_cases hfb : f ⟨c.tuple i, c.tuple_mem_varFinset i⟩ = b
          · have hfb' : ∀ v : ({c.tuple i} : Finset α),
                f ⟨v.1, Finset.singleton_subset_iff.2 (c.tuple_mem_varFinset i) v.2⟩ = b :=
              hiff.2 hfb
            simp only [tf, eq_true hfb, eq_true hfb', ↓reduceIte, and_self]
          · have hfb' : ¬ ∀ v : ({c.tuple i} : Finset α),
                f ⟨v.1, Finset.singleton_subset_iff.2 (c.tuple_mem_varFinset i) v.2⟩ = b :=
              fun hv ↦ hfb (hiff.1 hv)
            simp only [tf, eq_false hfb, eq_false hfb', ↓reduceIte, false_and]
        · intro t _ ht
          have hne : tf ≠ t.1 := fun heq ↦ ht (Subtype.ext heq.symm)
          have hne' : ¬(t.1 i = b ∧ (fun j ↦ f ⟨c.tuple j, c.tuple_mem_varFinset j⟩) = t.1) :=
            fun h ↦ hne h.2
          simp only [eq_false hne', ↓reduceIte]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · have h0 : sol.pConstr c f = 0 := sol.sa4 c f hmem
        simp only [h0, ite_self, Finset.sum_const_zero]
  }⟩

/-- On loop-free instances `A`, every feasible `BLP(A, B)` solution yields a feasible `SA^1(A, B)`
solution (`main.tex:544, 557`). -/
theorem blp_imp_sa1_of_isLoopFree {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (hA : IsLoopFree A) (hblp : BLPFeasible A B) :
    SAFeasible 1 A B := by
  classical
  obtain ⟨sol⟩ := (blpFeasible_iff A B).1 hblp
  have hpVar_le : ∀ a b, sol.pVar a b ≤ 1 := fun a b ↦ by
    rw [← sol.sum_pVar a]
    exact Finset.single_le_sum (fun b' _ ↦ sol.pVar_nonneg a b') (Finset.mem_univ b)
  have hpConstr_sum : ∀ c : Constraint A,
      ∑ t : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym}, sol.pConstr c t = 1 := by
    intro c
    let i₀ : Fin (σ.arity c.sym) := ⟨0, σ.arity_pos c.sym⟩
    calc ∑ t : {t // t ∈ B.rel c.sym}, sol.pConstr c t
        = ∑ t : {t // t ∈ B.rel c.sym}, ∑ b : β, if t.1 i₀ = b then sol.pConstr c t else 0 :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [Finset.sum_eq_single (t.1 i₀)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
      _ = ∑ b : β, ∑ t : {t // t ∈ B.rel c.sym}, if t.1 i₀ = b then sol.pConstr c t else 0 :=
          Finset.sum_comm
      _ = ∑ b : β, sol.pVar (c.tuple i₀) b :=
          Finset.sum_congr rfl fun b _ ↦ (sol.marginal c i₀ b).symm
      _ = 1 := sol.sum_pVar (c.tuple i₀)
  have hpConstr_le : ∀ (c : Constraint A) (t : {t // t ∈ B.rel c.sym}), sol.pConstr c t ≤ 1 :=
    fun c t ↦ by
      rw [← hpConstr_sum c]
      exact Finset.single_le_sum (fun t' _ ↦ sol.pConstr_nonneg c t') (Finset.mem_univ t)
  have hsingle : ∀ (U : Finset α), 1 ≤ U.card → U.card ≤ 1 → ∃ a : α, U = {a} :=
    fun U h1 h2 ↦ Finset.card_eq_one.1 (by omega)
  let pV : ∀ (U : Finset α), 1 ≤ U.card → U.card ≤ 1 → (U → β) → ℝ := fun U h1 h2 f ↦
    let a := (hsingle U h1 h2).choose
    have ha : a ∈ U := (hsingle U h1 h2).choose_spec ▸ Finset.mem_singleton_self a
    sol.pVar a (f ⟨a, ha⟩)
  have hpV_eq : ∀ (U : Finset α) (h1 : 1 ≤ U.card) (h2 : U.card ≤ 1) (f : U → β)
      (a : α) (ha : a ∈ U), pV U h1 h2 f = sol.pVar a (f ⟨a, ha⟩) := by
    intro U h1 h2 f a ha
    dsimp only [pV]
    have ha' : a = (hsingle U h1 h2).choose :=
      Finset.mem_singleton.1 ((hsingle U h1 h2).choose_spec ▸ ha)
    subst ha'
    rfl
  let pC : ∀ (c : Constraint A), (c.varFinset → β) → ℝ := fun c f ↦
    if ht : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym then
      sol.pConstr c ⟨fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩, ht⟩
    else 0
  refine (saFeasible_iff 1 A B).2 ⟨{
    pVar := pV
    pConstr := pC
    pVar_mem_Icc := fun U h1 h2 f ↦ ⟨sol.pVar_nonneg _ _, hpVar_le _ _⟩
    pConstr_mem_Icc := fun c f ↦ by
      dsimp only [pC]
      split_ifs with ht
      · exact ⟨sol.pConstr_nonneg c _, hpConstr_le c _⟩
      · exact ⟨le_rfl, zero_le_one⟩
    sa1 := fun U h1 h2 ↦ by
      rw [finSum_eq_sum]
      obtain ⟨a, rfl⟩ := hsingle U h1 h2
      let e : β ≃ (({a} : Finset α) → β) :=
        { toFun := fun b _ ↦ b
          invFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ funext fun ⟨z, hz⟩ ↦ by
            have hza : z = a := Finset.mem_singleton.1 hz
            subst hza; rfl }
      rw [← Fintype.sum_equiv e (fun b ↦ sol.pVar a b) (fun f ↦ pV {a} h1 h2 f)
        (fun b ↦ (hpV_eq {a} h1 h2 (e b) a (Finset.mem_singleton_self a)).symm)]
      exact sol.sum_pVar a
    sa2 := fun U V hUV hU1 hU2 hV1 hV2 f ↦ by
      rw [finSum_eq_sum]
      have hEq : U = V := Finset.eq_of_subset_of_card_le hUV (by omega)
      subst hEq
      rw [Finset.sum_eq_single f]
      · simp
      · intro g _ hg
        have hne : ¬ ∀ u : U, g u = f u := fun hall ↦ hg (funext hall)
        simp only [eq_false hne, ↓reduceIte]
      · intro h0; exact (h0 (Finset.mem_univ f)).elim
    sa3 := fun c U hUc hU1 hU2 f ↦ by
      rw [finSum_eq_sum]
      obtain ⟨a, rfl⟩ := hsingle U hU1 hU2
      have ha_c : a ∈ c.varFinset := hUc (Finset.mem_singleton_self a)
      obtain ⟨i₀, hi₀⟩ := (Constraint.mem_varFinset_iff c a).1 ha_c
      let b : β := f ⟨a, Finset.mem_singleton_self a⟩
      have hp_eq : sol.pVar a b = sol.pVar (c.tuple i₀) b :=
        congrArg (fun x ↦ sol.pVar x b) hi₀.symm
      rw [hpV_eq {a} hU1 hU2 f a (Finset.mem_singleton_self a)]
      change sol.pVar a b = _
      rw [hp_eq, sol.marginal c i₀ b]
      have hinj : Function.Injective c.tuple := fun _ _ hij ↦
        (isLoopFree_iff A).1 hA c.sym c.tuple c.mem hij
      let eIdx : Fin (σ.arity c.sym) ≃ c.varFinset :=
        Equiv.ofBijective (fun i ↦ ⟨c.tuple i, c.tuple_mem_varFinset i⟩)
          ⟨fun i j h ↦ hinj (congrArg Subtype.val h),
           fun ⟨x, hx⟩ ↦ by
             obtain ⟨i, hi⟩ := (Constraint.mem_varFinset_iff c x).1 hx
             exact ⟨i, Subtype.ext hi⟩⟩
      let eFun : (c.varFinset → β) ≃ (Fin (σ.arity c.sym) → β) :=
        { toFun := fun g i ↦ g (eIdx i)
          invFun := fun t u ↦ t (eIdx.symm u)
          left_inv := fun g ↦ funext fun u ↦ congrArg g (eIdx.apply_symm_apply u)
          right_inv := fun t ↦ funext fun i ↦ congrArg t (eIdx.symm_apply_apply i) }
      have hsum_all :
          ∑ g : c.varFinset → β,
            @ite ℝ (∀ u : ({a} : Finset α), g ⟨u.1, hUc u.2⟩ = f u) (Classical.propDecidable _)
              (pC c g) 0 =
          ∑ t : Fin (σ.arity c.sym) → β,
            if ht : t ∈ B.rel c.sym then
              if t i₀ = b then sol.pConstr c ⟨t, ht⟩ else 0
            else 0 := by
        refine Fintype.sum_equiv eFun _ _ fun g ↦ ?_
        have hcond : (∀ u : ({a} : Finset α), g ⟨u.1, hUc u.2⟩ = f u) ↔ eFun g i₀ = b := by
          constructor
          · intro hg
            have h1 := hg ⟨a, Finset.mem_singleton_self a⟩
            have h2 : (eIdx i₀ : c.varFinset) = ⟨a, hUc (Finset.mem_singleton_self a)⟩ :=
              Subtype.ext hi₀
            simpa [eFun, b, h2] using h1
          · intro hg ⟨z, hz⟩
            have hza : z = a := Finset.mem_singleton.1 hz
            subst hza
            have h2 : (eIdx i₀ : c.varFinset) = ⟨z, hUc hz⟩ := Subtype.ext hi₀
            simpa [eFun, b, h2] using hg
        have heFun : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) = eFun g := rfl
        dsimp only [pC]
        by_cases ht : eFun g ∈ B.rel c.sym
        · have ht' : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym :=
            heFun.symm ▸ ht
          simp only [ht, ht', ↓reduceDIte]
          by_cases hgb : eFun g i₀ = b
          · simp only [eq_true hgb, eq_true (hcond.2 hgb), ↓reduceIte]
            rfl
          · simp only [eq_false hgb, eq_false (fun h ↦ hgb (hcond.1 h)), ↓reduceIte]
        · have ht' : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∉ B.rel c.sym :=
            fun hm ↦ ht (heFun ▸ hm)
          simp only [ht, ht', ↓reduceDIte, ite_self]
      rw [hsum_all]
      symm
      have hfilt :
          (∑ t : Fin (σ.arity c.sym) → β,
            if ht : t ∈ B.rel c.sym then
              if t i₀ = b then sol.pConstr c ⟨t, ht⟩ else 0
            else 0) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (σ.arity c.sym) → β ↦ t ∈ B.rel c.sym),
            if ht : t ∈ B.rel c.sym then
              if t i₀ = b then sol.pConstr c ⟨t, ht⟩ else 0
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t ∈ B.rel c.sym <;> simp [ht]
      rw [hfilt]
      calc ∑ t ∈ Finset.univ.filter (fun t : Fin (σ.arity c.sym) → β ↦ t ∈ B.rel c.sym),
            (if ht : t ∈ B.rel c.sym then if t i₀ = b then sol.pConstr c ⟨t, ht⟩ else 0 else 0)
          = ∑ t : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym},
              (if ht : t.1 ∈ B.rel c.sym then
                if t.1 i₀ = b then sol.pConstr c ⟨t.1, ht⟩ else 0 else 0) :=
            Finset.sum_subtype _ (fun _ ↦ by simp) _
        _ = ∑ t : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym},
              @ite ℝ (t.1 i₀ = b) (Classical.propDecidable _) (sol.pConstr c t) 0 :=
            Finset.sum_congr rfl fun t _ ↦ by simp only [t.2, ↓reduceDIte]
    sa4 := fun c f hnot ↦ by simp [pC, hnot]
  }⟩

/-! ### Kun et al. (2012): `BLP` decides `CSP(B)` iff `B` has symmetric polymorphisms -/

/-- `CSP(B)` is closed under `1`-WL equivalence (`main.tex:550`). -/
def CSPClosedUnderWL1 {σ : RelSig.{u}} [Fintype σ.Rel] {β : Type w}
    (B : RelStruct σ β) : Prop :=
  ∀ {n₁ n₂ : ℕ} (A₁ : RelStruct σ (Fin n₁)) (A₂ : RelStruct σ (Fin n₂)),
    WLEquiv 1 A₁ A₂ → (Nonempty (RelHom A₁ B) ↔ Nonempty (RelHom A₂ B))

/-- Characterization of `CSPClosedUnderWL1`. -/
theorem cspClosedUnderWL1_iff {σ : RelSig.{u}} [Fintype σ.Rel] {β : Type w}
    (B : RelStruct σ β) :
    CSPClosedUnderWL1 B ↔
      ∀ {n₁ n₂ : ℕ} (A₁ : RelStruct σ (Fin n₁)) (A₂ : RelStruct σ (Fin n₂)),
        WLEquiv 1 A₁ A₂ → (Nonempty (RelHom A₁ B) ↔ Nonempty (RelHom A₂ B)) :=
  Iff.rfl

/-- `SA^1` decides `CSP(B)` (`main.tex:551`). -/
def SA1DecidesCSP {σ : RelSig.{u}} {β : Type w} [Fintype β]
    (B : RelStruct σ β) : Prop :=
  ∀ {n : ℕ} (A : RelStruct σ (Fin n)), SAFeasible 1 A B ↔ Nonempty (RelHom A B)

/-- Characterization of `SA1DecidesCSP`. -/
theorem sa1DecidesCSP_iff {σ : RelSig.{u}} {β : Type w} [Fintype β]
    (B : RelStruct σ β) :
    SA1DecidesCSP B ↔
      ∀ {n : ℕ} (A : RelStruct σ (Fin n)), SAFeasible 1 A B ↔ Nonempty (RelHom A B) :=
  Iff.rfl

/-- `BLP` decides `CSP(B)` (`main.tex:552`). -/
def BLPDecidesCSP {σ : RelSig.{u}} {β : Type w} [Fintype β]
    (B : RelStruct σ β) : Prop :=
  ∀ {n : ℕ} (A : RelStruct σ (Fin n)), BLPFeasible A B ↔ Nonempty (RelHom A B)

/-- Characterization of `BLPDecidesCSP`. -/
theorem blpDecidesCSP_iff {σ : RelSig.{u}} {β : Type w} [Fintype β]
    (B : RelStruct σ β) :
    BLPDecidesCSP B ↔
      ∀ {n : ℕ} (A : RelStruct σ (Fin n)), BLPFeasible A B ↔ Nonempty (RelHom A B) :=
  Iff.rfl

private lemma sum_multiset_count_eq_card {β : Type*} [Fintype β] [DecidableEq β]
    (M : Multiset β) :
    ∑ b : β, M.count b = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma count_map_univ {m : ℕ} {γ : Type*} [DecidableEq γ]
    (f : Fin m → γ) (x : γ) :
    (Finset.univ.val.map f).count x = (Finset.univ.filter fun k : Fin m ↦ f k = x).card := by
  rw [Multiset.count_map]
  change (Finset.univ.val.filter fun k : Fin m ↦ x = f k).card =
    (Finset.univ.filter fun k : Fin m ↦ f k = x).val.card
  rw [Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma map_univ_toList_get {m : ℕ} {γ : Type*}
    (M : Multiset γ) (hM : M.card = m) :
    Finset.univ.val.map
      (fun k : Fin m ↦ M.toList.get (Fin.cast (by rw [Multiset.length_toList, hM]) k)) = M := by
  have hlen : M.toList.length = m := by rw [Multiset.length_toList, hM]
  have hlist :
      Finset.univ.val.map
        (fun k : Fin m ↦ M.toList.get (Fin.cast (by rw [Multiset.length_toList, hM]) k)) =
      Multiset.ofList M.toList := by
    change Multiset.ofList (List.map _ (List.finRange m)) = Multiset.ofList M.toList
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2; simp
  rw [hlist, Multiset.coe_toList]

private lemma map_univ_comp_perm {m : ℕ} {γ : Type*}
    (f : Fin m → γ) (τ : Equiv.Perm (Fin m)) :
    Finset.univ.val.map (f ∘ τ) = Finset.univ.val.map f := by
  classical
  ext x
  rw [count_map_univ, count_map_univ]
  exact Finset.card_bij (fun k _ ↦ τ k)
    (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
    (fun _ _ _ _ h ↦ τ.injective h)
    (fun k hk ↦ ⟨τ.symm k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.1 hk).2⟩, τ.apply_symm_apply k⟩)

private lemma exists_perm_comp_eq_of_map_eq {m : ℕ} {β : Type*}
    {u v : Fin m → β} (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ τ : Equiv.Perm (Fin m), v ∘ τ = u := by
  classical
  have hcard : ∀ b : β,
      Fintype.card {k : Fin m // u k = b} = Fintype.card {k : Fin m // v k = b} := fun b ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    convert (count_map_univ u b).symm.trans
      ((congrArg (fun M : Multiset β ↦ M.count b) h).trans (count_map_univ v b))
  let e : ∀ b : β, {k : Fin m // u k = b} ≃ {k : Fin m // v k = b} :=
    fun b ↦ Fintype.equivOfCardEq (hcard b)
  let τ : Equiv.Perm (Fin m) :=
    (Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv v))
  refine ⟨τ, funext fun k ↦ ?_⟩
  exact (e (u k) ⟨k, rfl⟩).2

private lemma card_sum_replicate {ι γ : Type*} [Fintype ι] (n : ι → ℕ) (g : ι → γ) :
    (∑ i : ι, Multiset.replicate (n i) (g i)).card = ∑ i : ι, n i := by
  classical
  have h : ∀ S : Finset ι, (∑ i ∈ S, Multiset.replicate (n i) (g i)).card = ∑ i ∈ S, n i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add,
        Multiset.card_replicate, ih]
  exact h Finset.univ

private lemma count_map_sum_replicate {ι γ δ : Type*} [Fintype ι] [DecidableEq δ]
    (n : ι → ℕ) (f : ι → γ) (g : γ → δ) (d : δ) :
    ((∑ i : ι, Multiset.replicate (n i) (f i)).map g).count d =
      ∑ i : ι, if g (f i) = d then n i else 0 := by
  classical
  have h : ∀ S : Finset ι,
      ((∑ i ∈ S, Multiset.replicate (n i) (f i)).map g).count d =
        ∑ i ∈ S, if g (f i) = d then n i else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.count_add,
        Multiset.map_replicate, Multiset.count_replicate, ih]
  exact h Finset.univ

private lemma exists_int_blp {σ : RelSig.{u}} [Finite σ.Rel] {α : Type v} {β : Type w}
    [Finite α] [Fintype β] [DecidableEq β] {A : RelStruct σ α} {B : RelStruct σ β}
    (sol : BLPSolution A B) :
    ∃ (m : ℕ) (nVar : α → β → ℕ)
      (nConstr : ∀ c : Constraint A, {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym} → ℕ),
      0 < m ∧
      (∀ a : α, ∑ b : β, nVar a b = m) ∧
      (∀ (c : Constraint A) (i : Fin (σ.arity c.sym)) (b : β),
        ∑ t : {t // t ∈ B.rel c.sym}, (if t.1 i = b then nConstr c t else 0) =
          nVar (c.tuple i) b) := by
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype α
  classical
  let Valid (c : Constraint A) := {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym}
  let Var := (α × β) ⊕ Σ c : Constraint A, Valid c
  let Eqn := α ⊕ Σ c : Constraint A, Fin (σ.arity c.sym) × β
  let M : Matrix Eqn Var ℤ := Matrix.of fun e v ↦
    match e, v with
    | .inl a, .inl (a', _) => if a' = a then 1 else 0
    | .inl _, .inr _ => 0
    | .inr ⟨c, (i, b)⟩, .inl (a', b') => if a' = c.tuple i ∧ b' = b then 1 else 0
    | .inr ⟨c, (i, b)⟩, .inr ⟨c', t⟩ =>
        if h : c' = c then
          if t.1 (Fin.cast (congrArg (fun x : Constraint A ↦ σ.arity x.sym) h.symm) i) = b then
            -1
          else 0
        else 0
  let rhs : Eqn → ℤ := fun e ↦ match e with | .inl _ => 1 | .inr _ => 0
  have hM : ∀ e v, |M e v| ≤ (1 : ℕ) := fun e v ↦ by
    cases e with
    | inl _ =>
      cases v with
      | inl _ => dsimp only [M, Matrix.of_apply]; split_ifs <;> norm_num
      | inr _ => dsimp only [M, Matrix.of_apply]; norm_num
    | inr e' =>
      rcases e' with ⟨_, ⟨_, _⟩⟩
      cases v with
      | inl _ => dsimp only [M, Matrix.of_apply]; split_ifs <;> norm_num
      | inr v' =>
        rcases v' with ⟨_, _⟩
        dsimp only [M, Matrix.of_apply]; split_ifs <;> norm_num
  have hrhs : ∀ e, |rhs e| ≤ (1 : ℕ) := fun e ↦ by cases e <;> norm_num
  let x : Var → ℝ := fun v ↦
    match v with
    | .inl (a, b) => sol.pVar a b
    | .inr ⟨c, t⟩ => sol.pConstr c t
  have hx : 0 ≤ x := fun v ↦ by
    cases v with
    | inl p => exact sol.pVar_nonneg p.1 p.2
    | inr q => exact sol.pConstr_nonneg q.1 q.2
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
      · simp only [↓reduceIte, Int.cast_one, one_mul, rhs, Int.cast_one, x]
        exact sol.sum_pVar a
      · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha']
      · intro h; exact (h (Finset.mem_univ a)).elim
    | inr e' =>
      rcases e' with ⟨c, ⟨i, b⟩⟩
      have h1 : ∑ p : α × β, ((M (.inr ⟨c, (i, b)⟩) (.inl p) : ℤ) : ℝ) * x (.inl p) =
          sol.pVar (c.tuple i) b := by
        rw [Finset.sum_eq_single (c.tuple i, b)]
        · simp [M, x]
        · intro p _ hp
          have hne : ¬(p.1 = c.tuple i ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
          simp [M, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ q : Σ c' : Constraint A, Valid c',
          ((M (.inr ⟨c, (i, b)⟩) (.inr q) : ℤ) : ℝ) * x (.inr q) =
          -(∑ t : Valid c, if t.1 i = b then sol.pConstr c t else 0) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single c]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [M, Matrix.of_apply, x]
          simp only [↓reduceDIte, Fin.cast_refl, id_eq]
          split_ifs <;> simp
        · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [M, hc']
        · intro h; exact (h (Finset.mem_univ c)).elim
      rw [h1, h2]
      dsimp only [rhs]
      rw [Int.cast_zero, ← sub_eq_add_neg, sub_eq_zero]
      convert sol.marginal c i b
  obtain ⟨d, p, hd, hp, hMp, _, _⟩ := Matrix.exists_int_nonneg_mulVec_eq hM hrhs hx hMx
  let m : ℕ := d.toNat
  have hm_cast : (m : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hm_pos : 0 < m := by omega
  let nVar : α → β → ℕ := fun a b ↦ (p (.inl (a, b))).toNat
  let nConstr : ∀ c : Constraint A, Valid c → ℕ := fun c t ↦ (p (.inr ⟨c, t⟩)).toNat
  refine ⟨m, nVar, nConstr, hm_pos, ?_, ?_⟩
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
        exact Finset.sum_congr rfl fun b _ ↦ Int.toNat_of_nonneg (hp (.inl (a, b)))
      exact_mod_cast hcast
    · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [M, ha']
    · intro h; exact (h (Finset.mem_univ a)).elim
  · intro c i b
    have hrow := congrFun hMp (.inr ⟨c, (i, b)⟩)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, rhs, mul_zero] at hrow
    change ∑ j : (α × β) ⊕ Σ c' : Constraint A, Valid c',
      M (.inr ⟨c, (i, b)⟩) j * p j = 0 at hrow
    rw [Fintype.sum_sum_type] at hrow
    have h1 : ∑ q : α × β, M (.inr ⟨c, (i, b)⟩) (.inl q) * p (.inl q) = p (.inl (c.tuple i, b)) :=
      by
        rw [Finset.sum_eq_single (c.tuple i, b)]
        · simp [M]
        · intro q _ hq
          have hne : ¬(q.1 = c.tuple i ∧ q.2 = b) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
          simp [M, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : ∑ q : Σ c' : Constraint A, Valid c', M (.inr ⟨c, (i, b)⟩) (.inr q) * p (.inr q) =
        -(∑ t : Valid c, if t.1 i = b then p (.inr ⟨c, t⟩) else 0) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single c]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [M, Matrix.of_apply]
        simp only [↓reduceDIte, Fin.cast_refl, id_eq]
        split_ifs <;> simp
      · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [M, hc']
      · intro h; exact (h (Finset.mem_univ c)).elim
    rw [h1, h2, ← sub_eq_add_neg, sub_eq_zero] at hrow
    have hcast : ((∑ t : Valid c, if t.1 i = b then nConstr c t else 0 : ℕ) : ℤ) =
        (nVar (c.tuple i) b : ℤ) := by
      rw [Nat.cast_sum, Int.toNat_of_nonneg (hp (.inl (c.tuple i, b))), hrow]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs
      · exact Int.toNat_of_nonneg (hp (.inr ⟨c, t⟩))
      · rfl
    exact_mod_cast hcast

/-- **Kun et al. (2012) Characterization** (`main.tex:544, 557`): for a fixed finite `σ`-structure
`B`, the Basic Linear Programming relaxation `BLP` decides `CSP(B)` if and only if `B` admits
symmetric polymorphisms (`Cslib.Logic.IsPolymorphism`) of all positive arities. -/
theorem blpDecidesCSP_iff_hasSymPolymorphisms {σ : RelSig.{u}} [Finite σ.Rel]
    {β : Type w} [Fintype β] (B : RelStruct σ β) :
    BLPDecidesCSP B ↔ HasSymPolymorphisms B := by
  cases nonempty_fintype σ.Rel
  classical
  constructor
  · intro hBLP
    refine (hasSymPolymorphisms_iff B).2 fun m hm ↦ ?_
    by_cases hβ : IsEmpty β
    · refine ⟨fun x ↦ hβ.elim (x ⟨0, hm⟩), (isSymPolymorphism_iff B m _).2 ⟨?_, ?_⟩⟩
      · intro R a _
        exact hβ.elim (a ⟨0, hm⟩ ⟨0, σ.arity_pos R⟩)
      · intro _ x
        exact hβ.elim (x ⟨0, hm⟩)
    · have hU_fin : {M : Multiset β | M.card = m}.Finite := by
        refine ((Set.finite_univ : (Set.univ : Set (Fin m → β)).Finite).image
          (fun x : Fin m → β ↦ Finset.univ.val.map x)).subset fun M hM ↦ ?_
        exact ⟨fun k ↦ M.toList.get (Fin.cast (by rw [Multiset.length_toList, hM]) k),
          Set.mem_univ _, map_univ_toList_get M hM⟩
      let SymElem := {M : Multiset β // M.card = m}
      obtain ⟨_⟩ : Nonempty (Fintype SymElem) :=
        ⟨Fintype.ofFinset hU_fin.toFinset fun M ↦ hU_fin.mem_toFinset⟩
      let SymB : RelStruct σ SymElem :=
        { rel := fun R ↦
            Finset.univ.filter fun t : Fin (σ.arity R) → SymElem ↦
              ∃ T : Fin m → {u : Fin (σ.arity R) → β // u ∈ B.rel R},
                ∀ i : Fin (σ.arity R), Finset.univ.val.map (fun k ↦ (T k).1 i) = (t i).1 }
      have hSymB_mem : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → SymElem),
          t ∈ SymB.rel R ↔
            ∃ T : Fin m → {u : Fin (σ.arity R) → β // u ∈ B.rel R},
              ∀ i : Fin (σ.arity R), Finset.univ.val.map (fun k ↦ (T k).1 i) = (t i).1 :=
        fun R t ↦ by simp [SymB]
      have hblp_sym : BLPFeasible SymB B := by
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm)
        let T_of : ∀ c : Constraint SymB,
            Fin m → {u : Fin (σ.arity c.sym) → β // u ∈ B.rel c.sym} :=
          fun c ↦ ((hSymB_mem c.sym c.tuple).1 c.mem).choose
        have hT_of : ∀ (c : Constraint SymB) (i : Fin (σ.arity c.sym)),
            Finset.univ.val.map (fun k ↦ (T_of c k).1 i) = (c.tuple i).1 :=
          fun c ↦ ((hSymB_mem c.sym c.tuple).1 c.mem).choose_spec
        refine (blpFeasible_iff SymB B).2 ⟨{
          pVar := fun M b ↦ (M.1.count b : ℝ) / (m : ℝ)
          pConstr := fun c u ↦
            ((Finset.univ.filter fun k : Fin m ↦ T_of c k = u).card : ℝ) / (m : ℝ)
          pVar_nonneg := fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          pConstr_nonneg := fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          sum_pVar := fun M ↦ by
            rw [← Finset.sum_div, ← Nat.cast_sum, sum_multiset_count_eq_card, M.2, div_self hmR]
          marginal := fun c i b ↦ by
            have hsum_ite :
                ∑ u : {u : Fin (σ.arity c.sym) → β // u ∈ B.rel c.sym},
                  @ite ℝ (u.1 i = b) (Classical.propDecidable _)
                    (((Finset.univ.filter fun k : Fin m ↦ T_of c k = u).card : ℝ) / (m : ℝ))
                    0 =
                ((∑ u ∈ Finset.univ.filter
                    (fun u : {u // u ∈ B.rel c.sym} ↦ u.1 i = b),
                  (Finset.univ.filter fun k : Fin m ↦ T_of c k = u).card : ℕ) : ℝ) /
                  (m : ℝ) := by
              rw [Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
            rw [hsum_ite]
            congr 1
            norm_cast
            rw [← hT_of c i, count_map_univ]
            calc (Finset.univ.filter fun k : Fin m ↦ (T_of c k).1 i = b).card
                = ∑ u ∈ Finset.univ.filter (fun u : {u // u ∈ B.rel c.sym} ↦ u.1 i = b),
                    ((Finset.univ.filter fun k : Fin m ↦ (T_of c k).1 i = b).filter
                      fun k ↦ T_of c k = u).card :=
                  Finset.card_eq_sum_card_fiberwise (f := T_of c)
                    (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
                      (Finset.mem_filter.1 hk).2⟩)
              _ = ∑ u ∈ Finset.univ.filter (fun u : {u // u ∈ B.rel c.sym} ↦ u.1 i = b),
                    (Finset.univ.filter fun k : Fin m ↦ T_of c k = u).card :=
                  Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card (by
                    ext k
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.1 hu).2, h⟩⟩)
        }⟩
      let e : SymElem ≃ Fin (Fintype.card SymElem) := Fintype.equivFin SymElem
      let SymB_fin := SymB.comapEquiv e.symm
      let iso : RelIso SymB_fin SymB := RelStruct.comapEquivIso SymB e.symm
      have hblp_fin : BLPFeasible SymB_fin B := blpFeasible_comp_relHom iso.toRelHom hblp_sym
      obtain ⟨g_fin⟩ := ((blpDecidesCSP_iff B).1 hBLP SymB_fin).1 hblp_fin
      let g : RelHom SymB B := g_fin.comp iso.symm.toRelHom
      let f : (Fin m → β) → β := fun x ↦ g ⟨Finset.univ.val.map x, by simp⟩
      refine ⟨f, (isSymPolymorphism_iff B m f).2 ⟨?_, ?_⟩⟩
      · intro R a ha
        let t : Fin (σ.arity R) → SymElem := fun i ↦
          ⟨Finset.univ.val.map (fun k : Fin m ↦ a k i), by simp⟩
        have ht : t ∈ SymB.rel R := (hSymB_mem R t).2 ⟨fun k ↦ ⟨a k, ha k⟩, fun _ ↦ rfl⟩
        exact g.map_rel ht
      · intro τ x
        change g ⟨Finset.univ.val.map (x ∘ τ), _⟩ = g ⟨Finset.univ.val.map x, _⟩
        congr 1
        exact Subtype.ext (map_univ_comp_perm x τ)
  · intro hsym
    refine (blpDecidesCSP_iff B).2 fun {n} A ↦
      ⟨fun hblp ↦ ?_, fun ⟨h⟩ ↦ relHom_imp_blpFeasible A B h⟩
    obtain ⟨sol⟩ := (blpFeasible_iff A B).1 hblp
    obtain ⟨m, nVar, nConstr, hm_pos, hsum_var, hmarg⟩ := exists_int_blp sol
    obtain ⟨f, hf⟩ := (hasSymPolymorphisms_iff B).1 hsym m hm_pos
    obtain ⟨hf_poly, hf_sym⟩ := (isSymPolymorphism_iff B m f).1 hf
    let MVar : Fin n → Multiset β := fun a ↦ ∑ b : β, Multiset.replicate (nVar a b) b
    have hMVar_card : ∀ a : Fin n, (MVar a).card = m := fun a ↦ by
      dsimp only [MVar]
      rw [card_sum_replicate (nVar a) (fun b : β ↦ b), hsum_var a]
    let vec : Fin n → Fin m → β := fun a k ↦
      (MVar a).toList.get (Fin.cast (by rw [Multiset.length_toList, hMVar_card a]) k)
    have hvec_map : ∀ a : Fin n, Finset.univ.val.map (vec a) = MVar a := fun a ↦
      map_univ_toList_get (MVar a) (hMVar_card a)
    refine ⟨{ toFun := fun a ↦ f (vec a), map_rel' := fun R t ht ↦ ?_ }⟩
    let c : Constraint A := Constraint.mk R t ht
    let Valid := {u : Fin (σ.arity c.sym) → β // u ∈ B.rel c.sym}
    let MConstr : Multiset Valid := ∑ u : Valid, Multiset.replicate (nConstr c u) u
    have hMConstr_card : MConstr.card = m := by
      dsimp only [MConstr]
      rw [card_sum_replicate (nConstr c) (fun u : Valid ↦ u)]
      let i₀ : Fin (σ.arity c.sym) := ⟨0, σ.arity_pos c.sym⟩
      calc ∑ u : Valid, nConstr c u
          = ∑ u : Valid, ∑ b : β, if u.1 i₀ = b then nConstr c u else 0 :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.sum_eq_single (u.1 i₀)]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · intro h0; exact (h0 (Finset.mem_univ _)).elim
        _ = ∑ b : β, ∑ u : Valid, if u.1 i₀ = b then nConstr c u else 0 := Finset.sum_comm
        _ = ∑ b : β, nVar (c.tuple i₀) b := Finset.sum_congr rfl fun b _ ↦ hmarg c i₀ b
        _ = m := hsum_var (c.tuple i₀)
    let row : Fin m → Valid := fun k ↦
      MConstr.toList.get (Fin.cast (by rw [Multiset.length_toList, hMConstr_card]) k)
    have hrow_map : Finset.univ.val.map row = MConstr := map_univ_toList_get MConstr hMConstr_card
    have hpoly : (fun i : Fin (σ.arity c.sym) ↦ f (fun k ↦ (row k).1 i)) ∈ B.rel c.sym :=
      hf_poly c.sym (fun k ↦ (row k).1) (fun k ↦ (row k).2)
    have heq : (fun i : Fin (σ.arity c.sym) ↦ f (vec (c.tuple i))) =
        fun i : Fin (σ.arity c.sym) ↦ f (fun k ↦ (row k).1 i) := by
      funext i
      have hmap_eq : Finset.univ.val.map (fun k : Fin m ↦ (row k).1 i) =
          Finset.univ.val.map (vec (c.tuple i)) := by
        rw [hvec_map (c.tuple i)]
        have h1 : Finset.univ.val.map (fun k : Fin m ↦ (row k).1 i) =
            MConstr.map (fun u : Valid ↦ u.1 i) := by
          rw [← hrow_map, Multiset.map_map]; rfl
        rw [h1]
        ext b
        dsimp only [MConstr]
        rw [count_map_sum_replicate (nConstr c) (fun u : Valid ↦ u) (fun u : Valid ↦ u.1 i) b,
          hmarg c i b]
        have hMVar_cnt : (MVar (c.tuple i)).count b = nVar (c.tuple i) b := by
          have := count_map_sum_replicate (nVar (c.tuple i)) (fun b' : β ↦ b') id b
          simpa [MVar] using this
        exact hMVar_cnt.symm
      obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_map_eq hmap_eq
      rw [← hτ, hf_sym τ (vec (c.tuple i))]
    change (fun i : Fin (σ.arity c.sym) ↦ f (vec (c.tuple i))) ∈ B.rel c.sym
    rw [heq]
    exact hpoly

/-! ### Section 4 Application Lemma (`main.tex:547-555`) -/

/-- **Section 4 Application Lemma** (`main.tex:547-555`): for a fixed finite `σ`-structure `B`,
the following four conditions are equivalent:
1. `CSP(B)` is closed under `1`-WL equivalence (`CSPClosedUnderWL1 B`);
2. `SA^1` decides `CSP(B)` (`SA1DecidesCSP B`);
3. `BLP` decides `CSP(B)` (`BLPDecidesCSP B`);
4. `B` has symmetric polymorphisms of all positive arities (`HasSymPolymorphisms B`). -/
theorem csp_wl1_characterization {σ : RelSig.{u}} [Fintype σ.Rel]
    {β : Type w} [Fintype β] (B : RelStruct σ β) :
    (CSPClosedUnderWL1 B ↔ SA1DecidesCSP B) ∧
    (SA1DecidesCSP B ↔ BLPDecidesCSP B) ∧
    (BLPDecidesCSP B ↔ HasSymPolymorphisms B) := by
  have h12 : CSPClosedUnderWL1 B → SA1DecidesCSP B := by
    intro hclosed
    refine (sa1DecidesCSP_iff B).2 fun {n} A ↦
      ⟨fun hSA ↦ ?_, fun ⟨h⟩ ↦ relHom_imp_saFeasible A B h⟩
    have hdecomp : ExistsWL1Decomp A B :=
      (theorem_SA1 A B).2.2.1 ((theorem_SA1 A B).2.1.1 ((theorem_SA1 A B).1.1 hSA))
    rcases (existsWL1Decomp_iff A B).1 hdecomp with ⟨n₁, n₂, X₁, X₂, ⟨h1⟩, hwl, ⟨h2⟩⟩
    obtain ⟨h1B⟩ := ((cspClosedUnderWL1_iff B).1 hclosed X₁ X₂ hwl).2 ⟨h2⟩
    exact ⟨h1B.comp h1⟩
  have h21 : SA1DecidesCSP B → CSPClosedUnderWL1 B := by
    intro hSA
    refine (cspClosedUnderWL1_iff B).2 fun {n₁ n₂} A₁ A₂ hwl ↦ ?_
    constructor
    · rintro ⟨h1⟩
      have hdecomp : ExistsWL1Decomp A₂ B := (existsWL1Decomp_iff A₂ B).2
        ⟨n₂, n₁, A₂, A₁, ⟨{ toFun := id, map_rel' := fun _ _ h ↦ h }⟩, wlEquiv_symm hwl, ⟨h1⟩⟩
      have hsa : SAFeasible 1 A₂ B :=
        (theorem_SA1 A₂ B).1.2 ((theorem_SA1 A₂ B).2.1.2 ((theorem_SA1 A₂ B).2.2.2 hdecomp))
      exact ((sa1DecidesCSP_iff B).1 hSA A₂).1 hsa
    · rintro ⟨h2⟩
      have hdecomp : ExistsWL1Decomp A₁ B := (existsWL1Decomp_iff A₁ B).2
        ⟨n₁, n₂, A₁, A₂, ⟨{ toFun := id, map_rel' := fun _ _ h ↦ h }⟩, hwl, ⟨h2⟩⟩
      have hsa : SAFeasible 1 A₁ B :=
        (theorem_SA1 A₁ B).1.2 ((theorem_SA1 A₁ B).2.1.2 ((theorem_SA1 A₁ B).2.2.2 hdecomp))
      exact ((sa1DecidesCSP_iff B).1 hSA A₁).1 hsa
  have h23 : SA1DecidesCSP B → BLPDecidesCSP B := by
    intro hSA
    refine (blpDecidesCSP_iff B).2 fun {n} A ↦
      ⟨fun hblp ↦ ?_, fun ⟨h⟩ ↦ relHom_imp_blpFeasible A B h⟩
    obtain ⟨n', A', hlf', ⟨hA'A⟩, hiff⟩ := exists_loopFree_hom_and_csp_iff A B
    have hblp' : BLPFeasible A' B := blpFeasible_comp_relHom hA'A hblp
    have hsa' : SAFeasible 1 A' B := blp_imp_sa1_of_isLoopFree hlf' hblp'
    exact hiff.2 (((sa1DecidesCSP_iff B).1 hSA A').1 hsa')
  have h32 : BLPDecidesCSP B → SA1DecidesCSP B := by
    intro hBLP
    refine (sa1DecidesCSP_iff B).2 fun {n} A ↦
      ⟨fun hSA ↦ ?_, fun ⟨h⟩ ↦ relHom_imp_saFeasible A B h⟩
    exact ((blpDecidesCSP_iff B).1 hBLP A).1 (sa1_imp_blp hSA)
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩, blpDecidesCSP_iff_hasSymPolymorphisms B⟩

end Papers.arxiv_2107_02956
