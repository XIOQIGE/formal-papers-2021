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

public import Papers.arxiv_2107_02956.SheraliAdams1
public import Papers.arxiv_2107_02956.StarSherali
public import Papers.arxiv_2107_02956.StarLevel1
import Mathlib.Tactic.Linarith

/-!
# Sherali-Adams Characterization Theorems (`thm:SA1` and `thm:SAk`)

Proves the two main theorems of `arXiv:2107.02956`:
- **Theorem `thm:SA1`** (`main.tex:388-403`): 4-way equivalence between `SA^1(A, B)` feasibility,
  left-stochastic incidence-matrix domination over nonempty labels (`HasLeftStochasticDom`),
  existence of a finite chain of homomorphisms and `1`-WL equivalences (`ExistsWL1Chain`), and
  existence of a 3-step decomposition `A → X₁ ≡_1 X₂ → B` (`ExistsWL1Decomp`), together with
  exact left-stochastic intertwining (`HasLeftStochasticIntertwining`) when `A` and `B` are
  loop-free.
- **Theorem `thm:SAk`** (`main.tex:376-383`): for every `k ≥ 1`, 3-way equivalence between
  `SA^k(A, B)` feasibility, `ExistsWL1Chain (starStruct k A) (starStruct k B)`, and
  `ExistsWL1Decomp (starStruct k A) (starStruct k B)`.

Also proves `theorem_SA1_literal_emptyLabel_counterexample`, showing that the literal statements
of items `(2)` and `(5)` of Theorem `thm:SA1` (`main.tex:392-393, 400-401`) fail when the empty
coordinate label `S = ∅` is included, even for homomorphic loop-free graphs.

## Main definitions

* `HasLeftStochasticDom`: left-stochastic matrix domination over nonempty labels (item `(2)`).
* `HasLeftStochasticIntertwining`: exact left-stochastic intertwining over nonempty labels
  (item `(5)`).
* `ExistsWL1Chain`: finite chain `X_0, …, X_n` with `X_0 ≅ A`, `X_n ≅ B`, and each step
  `X_i → X_{i+1}` or `X_i ≡_1 X_{i+1}`.
* `ExistsWL1Decomp`: 3-step decomposition `A → X₁ ≡_1 X₂ → B`.

## Main results

* `theorem_SA1`, `theorem_SA1_loopFree`: Theorem `thm:SA1` (`main.tex:388-403`).
* `theorem_SA1_literal_emptyLabel_counterexample`: Case-1 counterexample to literal items `(2)`
  and `(5)` with `S = ∅`.
* `theorem_SAk`: Theorem `thm:SAk` (`main.tex:376-383`).
* `claim3_literal_universalJ_counterexample`: Case-1 counterexample to the literal universal-`J`
  construction of `main.tex:463-478, 500-502`.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Predicate definitions for Theorems `thm:SA1` and `thm:SAk` -/

/-- Left-stochastic matrix domination characterization of `SA^1(A, B)` (condition `(2)` of
Theorem `thm:SA1`, repaired to nonempty labels `ℓ = (R, S)` with `S ≠ ∅`). -/
def HasLeftStochasticDom {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
    IsLeftStochastic X ∧ IsLeftStochastic Y ∧
    ∀ ℓ : Label σ, ℓ.IsNonempty →
      ∀ (b : β) (cA : Constraint A),
        (X * incidenceMatrix A ℓ) b cA ≤
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity ℓ.1)) ↦ ℓ.2 ⊆ S'),
            (incidenceMatrix B ⟨ℓ.1, S'⟩ * Y) b cA

/-- Characterization of `HasLeftStochasticDom`. -/
theorem hasLeftStochasticDom_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) :
    HasLeftStochasticDom A B ↔
      ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
        IsLeftStochastic X ∧ IsLeftStochastic Y ∧
        ∀ ℓ : Label σ, ℓ.IsNonempty →
          ∀ (b : β) (cA : Constraint A),
            (X * incidenceMatrix A ℓ) b cA ≤
              ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity ℓ.1)) ↦ ℓ.2 ⊆ S'),
                (incidenceMatrix B ⟨ℓ.1, S'⟩ * Y) b cA :=
  Iff.rfl

/-- Exact left-stochastic intertwining over nonempty labels (condition `(5)` of Theorem `thm:SA1`
for loop-free structures, repaired to nonempty labels `ℓ.IsNonempty`). -/
def HasLeftStochasticIntertwining {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
    IsLeftStochastic X ∧ IsLeftStochastic Y ∧
    ∀ ℓ : Label σ, ℓ.IsNonempty →
      X * incidenceMatrix A ℓ = incidenceMatrix B ℓ * Y

/-- Characterization of `HasLeftStochasticIntertwining`. -/
theorem hasLeftStochasticIntertwining_iff {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    HasLeftStochasticIntertwining A B ↔
      ∃ (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
        IsLeftStochastic X ∧ IsLeftStochastic Y ∧
        ∀ ℓ : Label σ, ℓ.IsNonempty →
          X * incidenceMatrix A ℓ = incidenceMatrix B ℓ * Y :=
  Iff.rfl

/-- Existence of a finite chain `X_0, …, X_n` of finite `σ`-structures with `X_0 ≅ A`, `X_n ≅ B`,
and each step either a homomorphism `X_i → X_{i+1}` or `1`-WL equivalence `X_i ≡_1 X_{i+1}`
(condition `(3)` of Theorem `thm:SA1` / condition `(2)` of Theorem `thm:SAk`). -/
def ExistsWL1Chain {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  ∃ (n : ℕ) (dims : Fin (n + 1) → ℕ) (X : ∀ i : Fin (n + 1), RelStruct σ (Fin (dims i))),
    Nonempty (RelIso A (X 0)) ∧
    Nonempty (RelIso (X ⟨n, Nat.lt_succ_self n⟩) B) ∧
    ∀ i : Fin n,
      Nonempty (RelHom (X i.castSucc) (X i.succ)) ∨ WLEquiv 1 (X i.castSucc) (X i.succ)

/-- Characterization of `ExistsWL1Chain`. -/
theorem existsWL1Chain_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) :
    ExistsWL1Chain A B ↔
      ∃ (n : ℕ) (dims : Fin (n + 1) → ℕ) (X : ∀ i : Fin (n + 1), RelStruct σ (Fin (dims i))),
        Nonempty (RelIso A (X 0)) ∧
        Nonempty (RelIso (X ⟨n, Nat.lt_succ_self n⟩) B) ∧
        ∀ i : Fin n,
          Nonempty (RelHom (X i.castSucc) (X i.succ)) ∨ WLEquiv 1 (X i.castSucc) (X i.succ) :=
  Iff.rfl

/-- Existence of finite `σ`-structures `X₁, X₂` with `A → X₁`, `X₁ ≡_1 X₂`, and `X₂ → B`
(condition `(4)` of Theorem `thm:SA1` / condition `(3)` of Theorem `thm:SAk`). -/
def ExistsWL1Decomp {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) : Prop :=
  ∃ (n₁ n₂ : ℕ) (X₁ : RelStruct σ (Fin n₁)) (X₂ : RelStruct σ (Fin n₂)),
    Nonempty (RelHom A X₁) ∧ WLEquiv 1 X₁ X₂ ∧ Nonempty (RelHom X₂ B)

/-- Characterization of `ExistsWL1Decomp`. -/
theorem existsWL1Decomp_iff {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β) :
    ExistsWL1Decomp A B ↔
      ∃ (n₁ n₂ : ℕ) (X₁ : RelStruct σ (Fin n₁)) (X₂ : RelStruct σ (Fin n₂)),
        Nonempty (RelHom A X₁) ∧ WLEquiv 1 X₁ X₂ ∧ Nonempty (RelHom X₂ B) :=
  Iff.rfl

/-! ### Left-stochastic matrix helpers -/

private lemma incidenceMatrix_mul_nonneg {σ : RelSig.{u}} {α : Type v} {β : Type w}
    [Fintype σ.Rel] {A : RelStruct σ α} {B : RelStruct σ β}
    {Y : Matrix (Constraint B) (Constraint A) ℝ} (hY : ∀ cB cA, 0 ≤ Y cB cA)
    (ℓ : Label σ) (b : β) (cA : Constraint A) : 0 ≤ (incidenceMatrix B ℓ * Y) b cA :=
  Finset.sum_nonneg fun cB _ ↦ mul_nonneg (incidenceMatrix_nonneg B ℓ b cB) (hY cB cA)

private lemma sum_superset_incidenceMatrix_mul {σ : RelSig.{u}} [Fintype σ.Rel] [DecidableEq σ.Rel]
    {α : Type v} {β : Type w} {A : RelStruct σ α} {B : RelStruct σ β}
    (Y : Matrix (Constraint B) (Constraint A) ℝ) (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
    (b : β) (cA : Constraint A) :
    ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity R)) ↦ S ⊆ S'),
      (incidenceMatrix B ⟨R, S'⟩ * Y) b cA =
      ∑ cB : Constraint B,
        if hR : cB.sym = R then
          if S ⊆ Finset.image (Fin.cast (congrArg σ.arity hR)) (labelSet B b cB) then Y cB cA else 0
        else 0 := by
  classical
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cB _ ↦ ?_
  rw [← Finset.sum_mul]
  by_cases hR : cB.sym = R
  · subst hR
    simp only [↓reduceDIte, Fin.cast_refl, Finset.image_id]
    by_cases hsub : S ⊆ labelSet B b cB
    · simp only [eq_true hsub, ↓reduceIte]
      rw [Finset.sum_eq_single (labelSet B b cB)]
      · rw [(incidenceMatrix_apply_eq_one_iff B ⟨cB.sym, labelSet B b cB⟩ b cB).2 rfl, one_mul]
      · intro S' _ hne
        have hneq : labelMatrix B b cB ≠ ⟨cB.sym, S'⟩ :=
          fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2).symm
        simp only [incidenceMatrix_apply, hneq, ↓reduceIte]
      · intro hnot
        exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub⟩)).elim
    · simp only [eq_false hsub, ↓reduceIte]
      have h0 : ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity cB.sym)) ↦ S ⊆ S'),
          incidenceMatrix B ⟨cB.sym, S'⟩ b cB = 0 :=
        Finset.sum_eq_zero fun S' hS' ↦ by
          have hSS' : S ⊆ S' := (Finset.mem_filter.1 hS').2
          have hneq : labelMatrix B b cB ≠ ⟨cB.sym, S'⟩ := fun heq ↦
            hsub ((eq_of_heq (Sigma.mk.inj heq).2) ▸ hSS')
          simp only [incidenceMatrix_apply, hneq, ↓reduceIte]
      rw [h0, zero_mul]
  · simp only [hR, ↓reduceDIte]
    have h0 : ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity R)) ↦ S ⊆ S'),
        incidenceMatrix B ⟨R, S'⟩ b cB = 0 :=
      Finset.sum_eq_zero fun S' _ ↦ by
        have hneq : labelMatrix B b cB ≠ ⟨R, S'⟩ := fun h ↦ hR (congrArg Sigma.fst h)
        simp only [incidenceMatrix_apply, hneq, ↓reduceIte]
    rw [h0, zero_mul]

private lemma mul_incidenceMatrix_nonempty_eq {σ : RelSig.{u}} [DecidableEq σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] (A : RelStruct σ α) (X : Matrix β α ℝ)
    (R : σ.Rel) (S : Finset (Fin (σ.arity R))) {i₀ : Fin (σ.arity R)} (hi₀ : i₀ ∈ S)
    (b : β) (cA : Constraint A) :
    (X * incidenceMatrix A ⟨R, S⟩) b cA =
      if hR : cA.sym = R then
        if labelSet A (cA.tuple (Fin.cast (congrArg σ.arity hR.symm) i₀)) cA =
            S.image (Fin.cast (congrArg σ.arity hR.symm)) then
          X b (cA.tuple (Fin.cast (congrArg σ.arity hR.symm) i₀))
        else 0
      else 0 := by
  classical
  simp only [Matrix.mul_apply]
  by_cases hR : cA.sym = R
  · subst hR
    simp only [↓reduceDIte, Fin.cast_refl, id_eq, Finset.image_id]
    rw [Finset.sum_eq_single (cA.tuple i₀)]
    · rw [incidenceMatrix_apply]
      split_ifs with h1 h2 h2
      · rw [mul_one]
      · exact (h2 (eq_of_heq (Sigma.mk.inj h1).2)).elim
      · exact (h1 (Sigma.ext rfl (heq_of_eq h2))).elim
      · rw [mul_zero]
    · intro a _ ha
      have hneq : labelMatrix A a cA ≠ ⟨cA.sym, S⟩ := fun hl ↦ by
        have hS : labelSet A a cA = S := eq_of_heq (Sigma.mk.inj hl).2
        have hi : i₀ ∈ labelSet A a cA := hS.symm ▸ hi₀
        exact ha ((mem_labelSet_iff A a cA i₀).1 hi).symm
      simp only [incidenceMatrix_apply, hneq, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hR, ↓reduceDIte]
    exact Finset.sum_eq_zero fun a _ ↦ by
      have hneq : labelMatrix A a cA ≠ ⟨R, S⟩ := fun h ↦ hR (congrArg Sigma.fst h)
      simp only [incidenceMatrix_apply, hneq, ↓reduceIte, mul_zero]

private lemma card_labelSet_le_one_of_isLoopFree {σ : RelSig.{u}} {α : Type v}
    {A : RelStruct σ α} (hA : IsLoopFree A) (a : α) (c : Constraint A) :
    (labelSet A a c).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj ↦ ?_
  have hi' := (mem_labelSet_iff A a c i).1 hi
  have hj' := (mem_labelSet_iff A a c j).1 hj
  exact (isLoopFree_iff A).1 hA c.sym c.tuple c.mem (hi'.trans hj'.symm)

private lemma labelSet_eq_singleton_of_isLoopFree {σ : RelSig.{u}} {α : Type v}
    {A : RelStruct σ α} (hA : IsLoopFree A) (c : Constraint A) (i : Fin (σ.arity c.sym)) :
    labelSet A (c.tuple i) c = {i} := by
  ext j
  rw [mem_labelSet_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ (isLoopFree_iff A).1 hA c.sym c.tuple c.mem h, fun h ↦ h ▸ rfl⟩

/-! ### Equivalence `(1) ↔ (2)` and loop-free `(1) ↔ (5)` of Theorem `thm:SA1` -/

private lemma sa1_imp_dom_and_loopFree {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : SAFeasible 1 A B) :
    HasLeftStochasticDom A B ∧
      (IsLoopFree A → IsLoopFree B → HasLeftStochasticIntertwining A B) := by
  classical
  obtain ⟨sol⟩ := (saFeasible_iff 1 A B).1 h
  let X : Matrix β α ℝ := Matrix.of fun b a ↦ sol.pVar {a} (by simp) (by simp) (fun _ ↦ b)
  let Valid (cA : Constraint A) :=
    {f : cA.varFinset → β // (fun i ↦ f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) ∈ B.rel cA.sym}
  let mkB : ∀ (cA : Constraint A), Valid cA → Constraint B := fun cA f ↦
    Constraint.mk cA.sym (fun i ↦ f.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) f.2
  have hmkB_inj : ∀ cA : Constraint A, Function.Injective (mkB cA) := fun cA f₁ f₂ heq ↦ by
    have htup : (fun i ↦ f₁.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) =
        (fun i ↦ f₂.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
    refine Subtype.ext (funext fun ⟨a, ha⟩ ↦ ?_)
    obtain ⟨i, hi⟩ := (Constraint.mem_varFinset_iff cA a).1 ha
    have hu : (⟨a, ha⟩ : cA.varFinset) = ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ :=
      Subtype.ext hi.symm
    rw [hu]
    exact congrFun htup i
  let Y : Matrix (Constraint B) (Constraint A) ℝ := Matrix.of fun cB cA ↦
    if h : ∃ f : Valid cA, mkB cA f = cB then sol.pConstr cA h.choose.1 else 0
  have hY_mkB : ∀ (cA : Constraint A) (f : Valid cA), Y (mkB cA f) cA = sol.pConstr cA f.1 := by
    intro cA f
    have hex : ∃ f' : Valid cA, mkB cA f' = mkB cA f := ⟨f, rfl⟩
    simp only [Y, Matrix.of_apply, hex, ↓reduceDIte]
    have heq : hex.choose = f := hmkB_inj cA hex.choose_spec
    rw [heq]
  have hX : IsLeftStochastic X := (isLeftStochastic_iff X).2 <| by
    refine ⟨fun b a ↦ (sol.pVar_mem_Icc {a} (by simp) (by simp) (fun _ ↦ b)).1, fun a ↦ ?_⟩
    have hsa1 := sol.sa1 {a} (by simp) (by simp)
    rw [finSum_eq_sum] at hsa1
    rw [← hsa1]
    let e1 : β ≃ (({a} : Finset α) → β) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun ⟨z, hz⟩ ↦ by
          have hza : z = a := Finset.mem_singleton.1 hz; subst hza; rfl }
    exact Fintype.sum_equiv e1 _ _ fun _ ↦ rfl
  have hY : IsLeftStochastic Y := (isLeftStochastic_iff Y).2 <| by
    refine ⟨fun cB cA ↦ ?_, fun cA ↦ ?_⟩
    · dsimp only [Y, Matrix.of_apply]
      split_ifs with hex
      · exact (sol.pConstr_mem_Icc cA hex.choose.1).1
      · exact le_rfl
    · have hsa5 := saSolution_sum_pConstr_eq_one le_rfl sol cA
      rw [finSum_eq_sum] at hsa5
      rw [← hsa5]
      have hvalid : ∑ f : cA.varFinset → β, sol.pConstr cA f =
          ∑ f : Valid cA, sol.pConstr cA f.1 := by
        symm
        rw [← Finset.sum_subtype (Finset.univ.filter fun f : cA.varFinset → β ↦
            (fun i ↦ f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) ∈ B.rel cA.sym)
          (fun _ ↦ by simp), Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs with hf
        · rfl
        · exact (sol.sa4 cA f hf).symm
      rw [hvalid]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (mkB cA)))]
      · rw [Finset.sum_image (fun f₁ _ f₂ _ h ↦ hmkB_inj cA h)]
        exact Finset.sum_congr rfl fun f _ ↦ hY_mkB cA f
      · intro cB _ hnot
        have hno : ¬∃ f : Valid cA, mkB cA f = cB := by
          rintro ⟨f, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ f))
        simp [Y, hno]
  have hY_sym : ∀ cB cA, Y cB cA ≠ 0 → cB.sym = cA.sym := fun cB cA hne ↦ by
    dsimp only [Y, Matrix.of_apply] at hne
    split_ifs at hne with hex
    · exact congrArg Constraint.sym hex.choose_spec.symm
    · exact (hne rfl).elim
  have hdom_all : ∀ (R : σ.Rel) (S : Finset (Fin (σ.arity R))) {i₀ : Fin (σ.arity R)} (hi₀ : i₀ ∈ S)
      (b : β) (cA : Constraint A),
      (X * incidenceMatrix A ⟨R, S⟩) b cA ≤
        ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity R)) ↦ S ⊆ S'),
          (incidenceMatrix B ⟨R, S'⟩ * Y) b cA ∧
      (∀ (hR : cA.sym = R),
        labelSet A (cA.tuple (Fin.cast (congrArg σ.arity hR.symm) i₀)) cA =
          S.image (Fin.cast (congrArg σ.arity hR.symm)) →
        (X * incidenceMatrix A ⟨R, S⟩) b cA =
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity R)) ↦ S ⊆ S'),
            (incidenceMatrix B ⟨R, S'⟩ * Y) b cA) := by
    intro R S i₀ hi₀ b cA
    rw [mul_incidenceMatrix_nonempty_eq A X R S hi₀ b cA,
      sum_superset_incidenceMatrix_mul Y R S b cA]
    by_cases hR : cA.sym = R
    · subst hR
      simp only [↓reduceDIte, Fin.cast_refl, id_eq, Finset.image_id]
      have hRHS_eq :
          ∑ cB : Constraint B,
            (if hRB : cB.sym = cA.sym then
              if S ⊆ Finset.image (Fin.cast (congrArg σ.arity hRB)) (labelSet B b cB) then
                Y cB cA
              else 0
            else 0) =
          ∑ f : Valid cA,
            if ∀ i ∈ S, f.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ = b then
              sol.pConstr cA f.1
            else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (mkB cA)))]
        · rw [Finset.sum_image (fun f₁ _ f₂ _ h ↦ hmkB_inj cA h)]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have hsym : (mkB cA f).sym = cA.sym := rfl
          simp only [hsym, ↓reduceDIte, hY_mkB cA f]
          have hiff :
              S ⊆ Finset.image (Fin.cast (congrArg σ.arity hsym)) (labelSet B b (mkB cA f)) ↔
                ∀ i ∈ S, f.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ = b := by
            rw [Finset.subset_iff]
            refine forall₂_congr fun i _ ↦ ?_
            rw [Finset.mem_image]
            constructor
            · rintro ⟨a, ha, rfl⟩
              exact (mem_labelSet_iff B b (mkB cA f) a).1 ha
            · intro h
              exact ⟨i, (mem_labelSet_iff B b (mkB cA f) i).2 h, rfl⟩
          simp only [hiff]
        · intro cB _ hnot
          have hno : ¬∃ f : Valid cA, mkB cA f = cB := by
            rintro ⟨f, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ f))
          have hY0 : Y cB cA = 0 := by simp [Y, hno]
          split_ifs <;> simp [hY0]
      rw [hRHS_eq]
      by_cases hS : labelSet A (cA.tuple i₀) cA = S
      · simp only [eq_true hS, ↓reduceIte]
        have hsa3 := sol.sa3 cA {cA.tuple i₀}
          (Finset.singleton_subset_iff.2 (cA.tuple_mem_varFinset i₀))
          (by simp) (by simp) (fun _ ↦ b)
        rw [finSum_eq_sum] at hsa3
        have hEq : X b (cA.tuple i₀) =
            ∑ f : Valid cA,
              if ∀ i ∈ S, f.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ = b then
                sol.pConstr cA f.1
              else 0 := by
          change sol.pVar {cA.tuple i₀} _ _ (fun _ ↦ b) = _
          rw [hsa3]
          have hsub : ∑ f : Valid cA,
                (if ∀ i ∈ S, f.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ = b then
                  sol.pConstr cA f.1
                else 0) =
              ∑ f ∈ Finset.univ.filter (fun f : cA.varFinset → β ↦
                  (fun i ↦ f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) ∈ B.rel cA.sym),
                (if ∀ i ∈ S, f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ = b then
                  sol.pConstr cA f
                else 0) :=
            (Finset.sum_subtype (Finset.univ.filter fun f : cA.varFinset → β ↦
                (fun i ↦ f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) ∈ B.rel cA.sym)
              (fun _ ↦ by simp)
              (fun f ↦ if ∀ i ∈ S, f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ = b then
                sol.pConstr cA f else 0)).symm
          rw [hsub, Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have hiff : (∀ i ∈ S, f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ = b) ↔
              ∀ u : ({cA.tuple i₀} : Finset α),
                f ⟨u.1, Finset.singleton_subset_iff.2 (cA.tuple_mem_varFinset i₀) u.2⟩ = b := by
            constructor
            · intro hall ⟨z, hz⟩
              have hzeq : z = cA.tuple i₀ := Finset.mem_singleton.1 hz
              subst hzeq; exact hall i₀ hi₀
            · intro hu i hi
              have ht : cA.tuple i = cA.tuple i₀ :=
                (mem_labelSet_iff A (cA.tuple i₀) cA i).1 (hS.symm ▸ hi)
              have hsub' : (⟨cA.tuple i, cA.tuple_mem_varFinset i⟩ : cA.varFinset) =
                  ⟨cA.tuple i₀, cA.tuple_mem_varFinset i₀⟩ := Subtype.ext ht
              rw [hsub']; exact hu ⟨cA.tuple i₀, Finset.mem_singleton_self _⟩
          by_cases hval : (fun i ↦ f ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) ∈ B.rel cA.sym
          · simp only [hval, ↓reduceIte, hiff]; split_ifs <;> rfl
          · simp only [hval, ↓reduceIte, sol.sa4 cA f hval, ite_self]
        exact ⟨le_of_eq hEq, fun _ _ ↦ hEq⟩
      · simp only [eq_false hS, ↓reduceIte]
        refine ⟨Finset.sum_nonneg fun f _ ↦ by
            split_ifs <;> [exact (sol.pConstr_mem_Icc cA f.1).1; exact le_rfl],
          fun _ hS' ↦ hS'.elim⟩
    · simp only [hR]
      have h0 : ∑ cB : Constraint B,
          (if hRB : cB.sym = R then
            if S ⊆ Finset.image (Fin.cast (congrArg σ.arity hRB)) (labelSet B b cB) then
              Y cB cA
            else 0
          else 0) = 0 :=
        Finset.sum_eq_zero fun cB _ ↦ by
          split_ifs with hRB
          · by_contra hne
            exact hR (hRB.symm.trans (hY_sym cB cA hne)).symm
          · rfl
          · rfl
      rw [h0]
      exact ⟨le_rfl, fun hR' _ ↦ hR'.elim⟩
  refine ⟨⟨X, Y, hX, hY, fun ⟨R, S⟩ hne b cA ↦ by
      obtain ⟨i₀, hi₀⟩ := (label_isNonempty_iff ⟨R, S⟩).1 hne
      exact (hdom_all R S hi₀ b cA).1⟩,
    fun hlfA hlfB ↦ ⟨X, Y, hX, hY, fun ⟨R, S⟩ hne ↦ ?_⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (σ.arity R), i₀ ∈ S := (label_isNonempty_iff ⟨R, S⟩).1 hne
  clear hne
  ext b cA
  by_cases hSsing : S = {i₀}
  · subst hSsing
    by_cases hR : cA.sym = R
    · subst hR
      have hEq := (hdom_all cA.sym {i₀} (Finset.mem_singleton_self i₀) b cA).2 rfl
        (by simp [labelSet_eq_singleton_of_isLoopFree hlfA cA i₀])
      rw [hEq]
      rw [Finset.sum_eq_single ({i₀} : Finset (Fin (σ.arity cA.sym)))]
      · intro S' hS' hne
        have hsub : {i₀} ⊆ S' := (Finset.mem_filter.1 hS').2
        have hgt : 1 < S'.card := by
          have hss : ({i₀} : Finset (Fin (σ.arity cA.sym))) ⊂ S' :=
            Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hne⟩
          simpa using Finset.card_lt_card hss
        simp only [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun cB _ ↦ ?_
        have hneq : labelMatrix B b cB ≠ ⟨cA.sym, S'⟩ := fun hl ↦ by
          have hsym : cB.sym = cA.sym := congrArg Sigma.fst hl
          rcases cB with ⟨RB, ⟨tB, htB⟩⟩
          dsimp only [Constraint.sym_sigma] at hsym
          subst hsym
          have hEqS : labelSet B b (Constraint.mk cA.sym tB htB) = S' :=
            eq_of_heq (Sigma.mk.inj hl).2
          have hcard : (labelSet B b (Constraint.mk cA.sym tB htB)).card = S'.card :=
            congrArg Finset.card hEqS
          have hle := card_labelSet_le_one_of_isLoopFree hlfB b (Constraint.mk cA.sym tB htB)
          omega
        simp only [incidenceMatrix_apply, hneq, ↓reduceIte, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.Subset.rfl⟩)).elim
    · have hL : (X * incidenceMatrix A ⟨R, {i₀}⟩) b cA = 0 := by
        rw [mul_incidenceMatrix_nonempty_eq A X R {i₀} (Finset.mem_singleton_self i₀) b cA]
        simp only [hR, ↓reduceDIte]
      have hR' : (incidenceMatrix B ⟨R, {i₀}⟩ * Y) b cA = 0 := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun cB _ ↦ ?_
        by_cases hY0 : Y cB cA = 0
        · rw [hY0, mul_zero]
        · have hsym := hY_sym cB cA hY0
          have hneq : labelMatrix B b cB ≠ ⟨R, {i₀}⟩ :=
            fun h ↦ hR (hsym.symm.trans (congrArg Sigma.fst h))
          simp only [incidenceMatrix_apply, hneq, ↓reduceIte, zero_mul]
      exact hL.trans hR'.symm
  · have hgt : 1 < S.card := by
      have hss : ({i₀} : Finset (Fin (σ.arity R))) ⊂ S :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hi₀, Ne.symm hSsing⟩
      simpa using Finset.card_lt_card hss
    have hL : (X * incidenceMatrix A ⟨R, S⟩) b cA = 0 := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hneq : labelMatrix A a cA ≠ ⟨R, S⟩ := fun hl ↦ by
        have hsym : cA.sym = R := congrArg Sigma.fst hl
        subst hsym
        have hEqS : labelSet A a cA = S := eq_of_heq (Sigma.mk.inj hl).2
        have hcard : (labelSet A a cA).card = S.card := congrArg Finset.card hEqS
        have hle := card_labelSet_le_one_of_isLoopFree hlfA a cA
        omega
      simp only [incidenceMatrix_apply, hneq, ↓reduceIte, mul_zero]
    have hR' : (incidenceMatrix B ⟨R, S⟩ * Y) b cA = 0 := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun cB _ ↦ ?_
      have hneq : labelMatrix B b cB ≠ ⟨R, S⟩ := fun hl ↦ by
        have hsym : cB.sym = R := congrArg Sigma.fst hl
        subst hsym
        have hEqS : labelSet B b cB = S := eq_of_heq (Sigma.mk.inj hl).2
        have hcard : (labelSet B b cB).card = S.card := congrArg Finset.card hEqS
        have hle := card_labelSet_le_one_of_isLoopFree hlfB b cB
        omega
      simp only [incidenceMatrix_apply, hneq, ↓reduceIte, zero_mul]
    exact hL.trans hR'.symm

private lemma hasLeftStochasticDom_imp_sa1 {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : HasLeftStochasticDom A B) :
    SAFeasible 1 A B := by
  classical
  rcases (hasLeftStochasticDom_iff A B).1 h with ⟨X, Y, hX, hY, hdom⟩
  -- For every `cA : Constraint A` and `a₀ ∈ cA.varFinset`, squeeze the sum over `b : β` to equality
  have hSqueeze : ∀ (cA : Constraint A) (a₀ : α) (ha₀ : a₀ ∈ cA.varFinset),
      (∀ b : β, X b a₀ = ∑ cB : Constraint B,
        if hR : cB.sym = cA.sym then
          if labelSet A a₀ cA ⊆ Finset.image (Fin.cast (congrArg σ.arity hR)) (labelSet B b cB) then
            Y cB cA
          else 0
        else 0) ∧
      (∀ cB : Constraint B, 0 < Y cB cA →
        ∃ (hR : cB.sym = cA.sym),
          ∀ i ∈ labelSet A a₀ cA, ∀ j ∈ labelSet A a₀ cA,
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) i) =
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) j)) := by
    intro cA a₀ ha₀
    obtain ⟨i₀, hi₀⟩ := (Constraint.mem_varFinset_iff cA a₀).1 ha₀
    let S := labelSet A a₀ cA
    have hi₀S : i₀ ∈ S := (mem_labelSet_iff A a₀ cA i₀).2 hi₀
    let rhsB : β → ℝ := fun b ↦ ∑ cB : Constraint B,
      if hR : cB.sym = cA.sym then
        if S ⊆ Finset.image (Fin.cast (congrArg σ.arity hR)) (labelSet B b cB) then Y cB cA else 0
      else 0
    have hle_b : ∀ b : β, X b a₀ ≤ rhsB b := fun b ↦ by
      have hd := hdom ⟨cA.sym, S⟩ ((label_isNonempty_iff ⟨cA.sym, S⟩).2 ⟨i₀, hi₀S⟩) b cA
      rw [mul_incidenceMatrix_nonempty_eq A X cA.sym S hi₀S b cA,
        sum_superset_incidenceMatrix_mul Y cA.sym S b cA] at hd
      simpa [hi₀, S, rhsB] using hd
    have hsum_cB : ∀ (R : σ.Rel) (S' : Finset (Fin (σ.arity R))) (i₀' : Fin (σ.arity R)),
        i₀' ∈ S' → ∀ (cB : Constraint B) (hR : cB.sym = R),
        (∑ b : β,
          if S' ⊆ Finset.image (Fin.cast (congrArg σ.arity hR)) (labelSet B b cB) then
            Y cB cA
          else 0) =
        if ∀ i ∈ S', ∀ j ∈ S',
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) i) =
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) j) then
          Y cB cA
        else 0 := by
      rintro _ S' i₀' hi₀' cB rfl
      simp only [Fin.cast_refl, id_eq, Finset.image_id]
      by_cases hconst : ∀ i ∈ S', ∀ j ∈ S', cB.tuple i = cB.tuple j
      · simp only [eq_true hconst, ↓reduceIte]
        rw [Finset.sum_eq_single (cB.tuple i₀')]
        · have hsub : S' ⊆ labelSet B (cB.tuple i₀') cB := fun i hi ↦
            (mem_labelSet_iff B (cB.tuple i₀') cB i).2 (hconst i hi i₀' hi₀')
          simp only [eq_true hsub, ↓reduceIte]
        · intro b _ hb
          have hnsub : ¬ S' ⊆ labelSet B b cB := fun hsub ↦
            hb ((mem_labelSet_iff B b cB i₀').1 (hsub hi₀')).symm
          simp only [eq_false hnsub, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [eq_false hconst, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnsub : ¬ S' ⊆ labelSet B b cB := fun hsub ↦ hconst fun i hi j hj ↦
          ((mem_labelSet_iff B b cB i).1 (hsub hi)).trans
            ((mem_labelSet_iff B b cB j).1 (hsub hj)).symm
        simp only [eq_false hnsub, ↓reduceIte]
    have hsum_rhs : ∑ b : β, rhsB b =
        ∑ cB : Constraint B,
          (if hR : cB.sym = cA.sym then
            if ∀ i ∈ S, ∀ j ∈ S,
                cB.tuple (Fin.cast (congrArg σ.arity hR.symm) i) =
                cB.tuple (Fin.cast (congrArg σ.arity hR.symm) j) then
              Y cB cA
            else 0
          else 0) := by
      dsimp only [rhsB]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cB _ ↦ ?_
      by_cases hR : cB.sym = cA.sym
      · simp only [hR, ↓reduceDIte]
        exact hsum_cB cA.sym S i₀ hi₀S cB hR
      · simp [hR]
    have hsum_le_one : ∑ b : β, rhsB b ≤ 1 := by
      rw [hsum_rhs, ← hY.sum_col cA]
      refine Finset.sum_le_sum fun cB _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hY.nonneg cB cA
      · exact hY.nonneg cB cA
    have hsum_eq : ∑ b : β, X b a₀ = ∑ b : β, rhsB b :=
      le_antisymm (Finset.sum_le_sum fun b _ ↦ hle_b b) (by linarith [hX.sum_col a₀])
    have heq_b : ∀ b : β, X b a₀ = rhsB b := fun b ↦
      (Finset.sum_eq_sum_iff_of_le (fun b' _ ↦ hle_b b')).1 hsum_eq b (Finset.mem_univ b)
    have hsum_cB_eq : ∑ cB : Constraint B,
        (if hR : cB.sym = cA.sym then
          if ∀ i ∈ S, ∀ j ∈ S,
              cB.tuple (Fin.cast (congrArg σ.arity hR.symm) i) =
              cB.tuple (Fin.cast (congrArg σ.arity hR.symm) j) then
            Y cB cA
          else 0
        else 0) = ∑ cB : Constraint B, Y cB cA := by
      rw [← hsum_rhs, ← hsum_eq, hX.sum_col a₀, hY.sum_col cA]
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le (fun cB _ ↦ by
      split_ifs <;> [exact le_rfl; exact hY.nonneg cB cA; exact hY.nonneg cB cA])).1 hsum_cB_eq
    refine ⟨heq_b, fun cB hpos ↦ ?_⟩
    have hc := hterm_eq cB (Finset.mem_univ cB)
    by_cases hR : cB.sym = cA.sym
    · refine ⟨hR, ?_⟩
      by_contra hnot
      have hnotS : ¬ ∀ i ∈ S, ∀ j ∈ S,
          cB.tuple (Fin.cast (congrArg σ.arity hR.symm) i) =
          cB.tuple (Fin.cast (congrArg σ.arity hR.symm) j) := hnot
      simp only [hR, ↓reduceDIte, eq_false hnotS, ↓reduceIte] at hc
      linarith
    · simp only [hR, ↓reduceDIte] at hc
      linarith
  have hY_support : ∀ (cA : Constraint A) (cB : Constraint B), 0 < Y cB cA →
      ∃ (hR : cB.sym = cA.sym) (g : cA.varFinset → β),
        (fun i ↦ g ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) =
          fun i ↦ cB.tuple (Fin.cast (congrArg σ.arity hR.symm) i) := by
    intro cA cB hpos
    let s₀ : Fin (σ.arity cA.sym) := ⟨0, σ.arity_pos cA.sym⟩
    obtain ⟨hR, _⟩ := (hSqueeze cA (cA.tuple s₀) (cA.tuple_mem_varFinset s₀)).2 cB hpos
    refine ⟨hR, fun ⟨a, ha⟩ ↦
      cB.tuple (Fin.cast (congrArg σ.arity hR.symm)
        ((Constraint.mem_varFinset_iff cA a).1 ha).choose),
      funext fun i ↦ ?_⟩
    let j := ((Constraint.mem_varFinset_iff cA (cA.tuple i)).1 (cA.tuple_mem_varFinset i)).choose
    have hj : cA.tuple j = cA.tuple i :=
      ((Constraint.mem_varFinset_iff cA (cA.tuple i)).1 (cA.tuple_mem_varFinset i)).choose_spec
    obtain ⟨hR', hconst⟩ := (hSqueeze cA (cA.tuple i) (cA.tuple_mem_varFinset i)).2 cB hpos
    exact hconst j ((mem_labelSet_iff A _ cA j).2 hj) i ((mem_labelSet_iff A _ cA i).2 rfl)
  -- Construct `SASolution 1 A B`
  let elemOf : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ 1 → α := fun V h1 _ ↦
    (Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)).choose
  have helemOf_mem : ∀ (V : Finset α) (h1 : 1 ≤ V.card) (hk : V.card ≤ 1),
      elemOf V h1 hk ∈ V := fun V h1 _ ↦
    (Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)).choose_spec
  have helemOf_eq : ∀ (V : Finset α) (h1 : 1 ≤ V.card) (hk : V.card ≤ 1) (x : α),
      x ∈ V → x = elemOf V h1 hk := fun V h1 hk x hx ↦
    Finset.card_le_one.1 hk x hx (elemOf V h1 hk) (helemOf_mem V h1 hk)
  let pVar : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ 1 → (V → β) → ℝ := fun V h1 hk f ↦
    X (f ⟨elemOf V h1 hk, helemOf_mem V h1 hk⟩) (elemOf V h1 hk)
  let pConstr : ∀ (c : Constraint A), (c.varFinset → β) → ℝ := fun c f ↦
    if hf : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym then
      Y (Constraint.mk c.sym (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) hf) c
    else 0
  refine (saFeasible_iff 1 A B).2 ⟨{
    pVar := pVar
    pConstr := pConstr
    pVar_mem_Icc := fun V h1 hk f ↦
      ⟨hX.nonneg _ _, by
        calc X (f ⟨elemOf V h1 hk, helemOf_mem V h1 hk⟩) (elemOf V h1 hk)
            ≤ ∑ b : β, X b (elemOf V h1 hk) :=
              Finset.single_le_sum (fun b _ ↦ hX.nonneg b _) (Finset.mem_univ _)
          _ = 1 := hX.sum_col _⟩
    pConstr_mem_Icc := fun c f ↦ by
      dsimp only [pConstr]
      split_ifs with hf
      · refine ⟨hY.nonneg _ _, ?_⟩
        calc Y (Constraint.mk c.sym (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) hf) c
            ≤ ∑ cB : Constraint B, Y cB c :=
              Finset.single_le_sum (fun cB _ ↦ hY.nonneg cB c) (Finset.mem_univ _)
          _ = 1 := hY.sum_col c
      · exact ⟨le_rfl, zero_le_one⟩
    sa1 := fun V h1 hk ↦ by
      rw [finSum_eq_sum]
      let e1 : (V → β) ≃ β :=
        { toFun := fun f ↦ f ⟨elemOf V h1 hk, helemOf_mem V h1 hk⟩
          invFun := fun b _ ↦ b
          left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦
            congrArg f (Subtype.ext (helemOf_eq V h1 hk x hx).symm)
          right_inv := fun _ ↦ rfl }
      exact (Fintype.sum_equiv e1
        (fun f ↦ pVar V h1 hk f) (fun b ↦ X b (elemOf V h1 hk)) (fun _ ↦ rfl)).trans
        (hX.sum_col _)
    sa2 := fun U V hUV hU1 hUk hV1 hVk f ↦ by
      have hUVeq : U = V := Finset.eq_of_subset_of_card_le hUV (by omega)
      subst hUVeq
      rw [finSum_eq_sum, Finset.sum_eq_single f]
      · simp
      · intro g _ hg
        have hne : ¬ ∀ u : U, g ⟨u.1, hUV u.2⟩ = f u := fun hall ↦ hg (funext fun u ↦ hall u)
        simp only [eq_false hne, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ f)).elim
    sa3 := fun c U hUc hU1 hUk f ↦ by
      rw [finSum_eq_sum]
      let a₀ := elemOf U hU1 hUk
      have ha₀U : a₀ ∈ U := helemOf_mem U hU1 hUk
      have ha₀c : a₀ ∈ c.varFinset := hUc ha₀U
      let b₀ := f ⟨a₀, ha₀U⟩
      change X b₀ a₀ = _
      rw [(hSqueeze c a₀ ha₀c).1 b₀]
      let Valid := {g : c.varFinset → β //
        (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym}
      let mkB : Valid → Constraint B := fun g ↦
        Constraint.mk c.sym (fun i ↦ g.1 ⟨c.tuple i, c.tuple_mem_varFinset i⟩) g.2
      have hmkB_inj : Function.Injective mkB := fun g₁ g₂ heq ↦ by
        have htup := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
        refine Subtype.ext (funext fun ⟨a, ha⟩ ↦ ?_)
        obtain ⟨i, hi⟩ := (Constraint.mem_varFinset_iff c a).1 ha
        have hu : (⟨a, ha⟩ : c.varFinset) = ⟨c.tuple i, c.tuple_mem_varFinset i⟩ :=
          Subtype.ext hi.symm
        rw [hu]; exact congrFun htup i
      have hL : ∑ cB : Constraint B,
          (if hR : cB.sym = c.sym then
            if labelSet A a₀ c ⊆ Finset.image (Fin.cast (congrArg σ.arity hR)) (labelSet B b₀ cB)
            then Y cB c else 0
          else 0) =
          ∑ g : Valid, if g.1 ⟨a₀, ha₀c⟩ = b₀ then Y (mkB g) c else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkB))]
        · rw [Finset.sum_image (fun g₁ _ g₂ _ h ↦ hmkB_inj h)]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hsym : (mkB g).sym = c.sym := rfl
          simp only [hsym, ↓reduceDIte]
          obtain ⟨i₀, hi₀⟩ := (Constraint.mem_varFinset_iff c a₀).1 ha₀c
          have hiff : labelSet A a₀ c ⊆
              Finset.image (Fin.cast (congrArg σ.arity hsym)) (labelSet B b₀ (mkB g)) ↔
              g.1 ⟨a₀, ha₀c⟩ = b₀ := by
            constructor
            · intro hsub
              have h1 := hsub ((mem_labelSet_iff A a₀ c i₀).2 hi₀)
              obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 h1
              have ha_eq : a = i₀ := Fin.ext (congrArg Fin.val hae)
              subst ha_eq
              have hval := (mem_labelSet_iff B b₀ (mkB g) a).1 ha
              have hu : (⟨c.tuple a, c.tuple_mem_varFinset a⟩ : c.varFinset) = ⟨a₀, ha₀c⟩ :=
                Subtype.ext hi₀
              change g.1 ⟨c.tuple a, c.tuple_mem_varFinset a⟩ = b₀ at hval
              rw [hu] at hval
              exact hval
            · intro hga i hi
              have hti : c.tuple i = a₀ := (mem_labelSet_iff A a₀ c i).1 hi
              have hu : (⟨c.tuple i, c.tuple_mem_varFinset i⟩ : c.varFinset) = ⟨a₀, ha₀c⟩ :=
                Subtype.ext hti
              refine Finset.mem_image.2 ⟨i, (mem_labelSet_iff B b₀ (mkB g) i).2 ?_, rfl⟩
              change g.1 ⟨c.tuple i, c.tuple_mem_varFinset i⟩ = b₀
              rw [hu]; exact hga
          simp only [hiff]
        · intro cB _ hnot
          by_cases hY0 : Y cB c = 0
          · split_ifs <;> simp [hY0]
          · exfalso
            have hpos : 0 < Y cB c := lt_of_le_of_ne (hY.nonneg cB c) (Ne.symm hY0)
            obtain ⟨hR, g, hg⟩ := hY_support c cB hpos
            rcases cB with ⟨RB, ⟨tB, htB⟩⟩
            dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR hnot
            subst hR
            have hg' : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) = tB :=
              funext fun i ↦ (congrFun hg i).trans (congrArg tB (Fin.cast_eq_self _))
            have hgval : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym := by
              rw [hg']; exact htB
            apply hnot
            exact Finset.mem_image.2 ⟨⟨g, hgval⟩, Finset.mem_univ _,
              Sigma.ext rfl (heq_of_eq (Subtype.ext hg'))⟩
      rw [hL]
      have hsub : (∑ g ∈ Finset.univ.filter (fun g : c.varFinset → β ↦
              (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym),
            (if g ⟨a₀, ha₀c⟩ = b₀ then pConstr c g else 0)) =
          ∑ g : Valid, (if g.1 ⟨a₀, ha₀c⟩ = b₀ then pConstr c g.1 else 0) :=
        Finset.sum_subtype _ (fun _ ↦ by simp) _
      have hsub' : ∑ g : Valid, (if g.1 ⟨a₀, ha₀c⟩ = b₀ then Y (mkB g) c else 0) =
          ∑ g ∈ Finset.univ.filter (fun g : c.varFinset → β ↦
              (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym),
            (if g ⟨a₀, ha₀c⟩ = b₀ then pConstr c g else 0) := by
        rw [hsub]
        refine Finset.sum_congr rfl fun g _ ↦ by
          simp only [pConstr, g.2, ↓reduceDIte]; rfl
      rw [hsub', Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hiff : (∀ u : U, g ⟨u.1, hUc u.2⟩ = f u) ↔ g ⟨a₀, ha₀c⟩ = b₀ := by
        constructor
        · intro hall; exact hall ⟨a₀, ha₀U⟩
        · intro hg ⟨x, hx⟩
          have hxa : x = a₀ := helemOf_eq U hU1 hUk x hx
          subst hxa; exact hg
      by_cases hval : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym
      · simp only [hval, ↓reduceIte, pConstr, ↓reduceDIte, hiff]
      · simp only [hval, ↓reduceIte, pConstr, ↓reduceDIte, ite_self]
    sa4 := fun c f hf ↦ by simp [pConstr, hf]
  }⟩

/-! ### Implications `(4) → (3) → (2)` of Theorem `thm:SA1` -/

private lemma hasLeftStochasticDom_of_fractionalIso {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : FractionalIso A B) :
    HasLeftStochasticDom A B := by
  classical
  rcases (fractionalIso_iff A B).1 h with ⟨X, Y, hX, hY, hinter⟩
  refine ⟨X, Y, hX.isLeftStochastic, hY.isLeftStochastic, fun ℓ _ b cA ↦ ?_⟩
  rw [(hinter ℓ).1]
  exact Finset.single_le_sum (fun S' _ ↦ incidenceMatrix_mul_nonneg hY.nonneg ⟨ℓ.1, S'⟩ b cA)
    (Finset.mem_filter.2 ⟨Finset.mem_univ ℓ.2, Finset.Subset.rfl⟩)

private lemma hasLeftStochasticDom_comp_fractionalIso {σ : RelSig.{u}} [Fintype σ.Rel]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : RelStruct σ α} {B : RelStruct σ β} {C : RelStruct σ γ}
    (hAB : FractionalIso A B) (hBC : HasLeftStochasticDom B C) :
    HasLeftStochasticDom A C := by
  classical
  rcases (fractionalIso_iff A B).1 hAB with ⟨X₁, Y₁, hX₁, hY₁, hinter₁⟩
  rcases (hasLeftStochasticDom_iff B C).1 hBC with ⟨X₂, Y₂, hX₂, hY₂, hdom₂⟩
  refine ⟨X₂ * X₁, Y₂ * Y₁, hX₂.mul hX₁.isLeftStochastic, hY₂.mul hY₁.isLeftStochastic,
    fun ℓ hℓ c cA ↦ ?_⟩
  rw [Matrix.mul_assoc, (hinter₁ ℓ).1, ← Matrix.mul_assoc, Matrix.mul_apply]
  calc ∑ cB : Constraint B, (X₂ * incidenceMatrix B ℓ) c cB * Y₁ cB cA
      ≤ ∑ cB : Constraint B,
          (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity ℓ.1)) ↦ ℓ.2 ⊆ S'),
            (incidenceMatrix C ⟨ℓ.1, S'⟩ * Y₂) c cB) * Y₁ cB cA :=
        Finset.sum_le_sum fun cB _ ↦
          mul_le_mul_of_nonneg_right (hdom₂ ℓ hℓ c cB) (hY₁.nonneg cB cA)
    _ = ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity ℓ.1)) ↦ ℓ.2 ⊆ S'),
          (incidenceMatrix C ⟨ℓ.1, S'⟩ * (Y₂ * Y₁)) c cA := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S' _ ↦ ?_
        rw [← Matrix.mul_assoc, Matrix.mul_apply]

private lemma hasLeftStochasticDom_comp_relHom {σ : RelSig.{u}} [Fintype σ.Rel]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : RelStruct σ α} {B : RelStruct σ β} {C : RelStruct σ γ}
    (h : RelHom A B) (hBC : HasLeftStochasticDom B C) :
    HasLeftStochasticDom A C := by
  classical
  rcases (hasLeftStochasticDom_iff B C).1 hBC with ⟨X₂, Y₂, hX₂, hY₂, hdom₂⟩
  let X₁ : Matrix β α ℝ := Matrix.of fun b a ↦ if h a = b then 1 else 0
  let Y₁ : Matrix (Constraint B) (Constraint A) ℝ :=
    Matrix.of fun cB cA ↦ if h.mapConstraint cA = cB then 1 else 0
  have hX₁ : IsLeftStochastic X₁ := (isLeftStochastic_iff X₁).2 <| by
    refine ⟨fun b a ↦ by simp only [X₁, Matrix.of_apply]; split_ifs <;> norm_num, fun a ↦ ?_⟩
    simp only [X₁, Matrix.of_apply]
    rw [Finset.sum_eq_single (h a)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hY₁ : IsLeftStochastic Y₁ := (isLeftStochastic_iff Y₁).2 <| by
    refine ⟨fun cB cA ↦ by simp only [Y₁, Matrix.of_apply]; split_ifs <;> norm_num, fun cA ↦ ?_⟩
    simp only [Y₁, Matrix.of_apply]
    rw [Finset.sum_eq_single (h.mapConstraint cA)]
    · simp
    · intro cB _ hcB; simp [Ne.symm hcB]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨X₂ * X₁, Y₂ * Y₁, hX₂.mul hX₁, hY₂.mul hY₁, fun ⟨R, S⟩ hne c cA ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := (label_isNonempty_iff ⟨R, S⟩).1 hne
  rw [mul_incidenceMatrix_nonempty_eq A (X₂ * X₁) R S hi₀ c cA]
  have hRHS_eq : ∀ S' : Finset (Fin (σ.arity R)),
      (incidenceMatrix C ⟨R, S'⟩ * (Y₂ * Y₁)) c cA =
        (incidenceMatrix C ⟨R, S'⟩ * Y₂) c (h.mapConstraint cA) := fun S' ↦ by
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (h.mapConstraint cA)]
    · simp [Y₁]
    · intro cB _ hcB; simp [Y₁, Ne.symm hcB]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  simp_rw [hRHS_eq]
  by_cases hR : cA.sym = R
  · subst hR
    simp only [↓reduceDIte, Fin.cast_refl, id_eq, Finset.image_id]
    by_cases hS : labelSet A (cA.tuple i₀) cA = S
    · simp only [eq_true hS, ↓reduceIte]
      have hXprod : (X₂ * X₁) c (cA.tuple i₀) = X₂ c (h (cA.tuple i₀)) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (h (cA.tuple i₀))]
        · simp [X₁]
        · intro b _ hb; simp [X₁, Ne.symm hb]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hXprod]
      let cB : Constraint B := h.mapConstraint cA
      let S₁ : Finset (Fin (σ.arity cA.sym)) := labelSet B (h (cA.tuple i₀)) cB
      have hSS₁ : S ⊆ S₁ := fun i hi ↦ by
        have hti : cA.tuple i = cA.tuple i₀ :=
          (mem_labelSet_iff A (cA.tuple i₀) cA i).1 (hS.symm ▸ hi)
        exact (mem_labelSet_iff B (h (cA.tuple i₀)) cB i).2 (congrArg h hti)
      have hi₀S₁ : i₀ ∈ S₁ := hSS₁ hi₀
      have hXB : X₂ c (h (cA.tuple i₀)) = (X₂ * incidenceMatrix B ⟨cA.sym, S₁⟩) c cB := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (h (cA.tuple i₀))]
        · rw [(incidenceMatrix_apply_eq_one_iff B ⟨cA.sym, S₁⟩ (h (cA.tuple i₀)) cB).2 rfl, mul_one]
        · intro b _ hb
          have hneq : labelMatrix B b cB ≠ ⟨cA.sym, S₁⟩ := fun hl ↦ by
            have hEqS : labelSet B b cB = S₁ := eq_of_heq (Sigma.mk.inj hl).2
            have hi : i₀ ∈ labelSet B b cB := hEqS.symm ▸ hi₀S₁
            exact hb ((mem_labelSet_iff B b cB i₀).1 hi).symm
          rw [(incidenceMatrix_apply_eq_zero_iff B ⟨cA.sym, S₁⟩ b cB).2 hneq, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hXB]
      calc (X₂ * incidenceMatrix B ⟨cA.sym, S₁⟩) c cB
          ≤ ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity cA.sym)) ↦ S₁ ⊆ S'),
              (incidenceMatrix C ⟨cA.sym, S'⟩ * Y₂) c cB :=
            hdom₂ ⟨cA.sym, S₁⟩ ((label_isNonempty_iff ⟨cA.sym, S₁⟩).2 ⟨i₀, hi₀S₁⟩) c cB
        _ ≤ ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity cA.sym)) ↦ S ⊆ S'),
              (incidenceMatrix C ⟨cA.sym, S'⟩ * Y₂) c cB :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun S' hS' ↦ Finset.mem_filter.2
                ⟨Finset.mem_univ S', hSS₁.trans (Finset.mem_filter.1 hS').2⟩)
              (fun S' _ _ ↦ incidenceMatrix_mul_nonneg hY₂.nonneg ⟨cA.sym, S'⟩ c cB)
    · simp only [eq_false hS, ↓reduceIte]
      exact Finset.sum_nonneg fun S' _ ↦
        incidenceMatrix_mul_nonneg hY₂.nonneg ⟨cA.sym, S'⟩ c (h.mapConstraint cA)
  · simp only [hR, ↓reduceDIte]
    exact Finset.sum_nonneg fun S' _ ↦
      incidenceMatrix_mul_nonneg hY₂.nonneg ⟨R, S'⟩ c (h.mapConstraint cA)

private lemma existsWL1Chain_imp_hasLeftStochasticDom {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : ExistsWL1Chain A B) :
    HasLeftStochasticDom A B := by
  rcases (existsWL1Chain_iff A B).1 h with ⟨n, dims, X, ⟨iso0⟩, ⟨isoN⟩, hsteps⟩
  have hchain : ∀ (m : ℕ) (ds : Fin (m + 1) → ℕ)
      (Xs : ∀ i : Fin (m + 1), RelStruct σ (Fin (ds i))),
      (∀ i : Fin m,
        Nonempty (RelHom (Xs i.castSucc) (Xs i.succ)) ∨
        WLEquiv 1 (Xs i.castSucc) (Xs i.succ)) →
      HasLeftStochasticDom (Xs 0) (Xs ⟨m, Nat.lt_succ_self m⟩) := by
    intro m
    induction m with
    | zero =>
      intro ds Xs _
      exact hasLeftStochasticDom_of_fractionalIso (fractionalIso_refl (Xs 0))
    | succ m ih =>
      intro ds Xs hst
      have htail : HasLeftStochasticDom (Xs 1) (Xs ⟨m + 1, Nat.lt_succ_self _⟩) :=
        ih (fun i ↦ ds i.succ) (fun i ↦ Xs i.succ) (fun i ↦ hst i.succ)
      rcases hst 0 with h0 | hwl0
      · obtain ⟨f0⟩ := h0
        exact hasLeftStochasticDom_comp_relHom f0 htail
      · exact hasLeftStochasticDom_comp_fractionalIso
          ((wlEquiv_one_iff_fractionalIso _ _).1 hwl0) htail
  have hmid := hchain n dims X hsteps
  exact hasLeftStochasticDom_comp_fractionalIso (fractionalIso_of_relIso iso0)
    (by
      -- Compose `hmid` on the right with `isoN : RelIso (X n) B` via `SAFeasible 1` or directly
      -- Note: composing `HasLeftStochasticDom` on the right with `isoN` is trivial via `isoN`!
      rcases (hasLeftStochasticDom_iff _ _).1 hmid with ⟨Xm, Ym, hXm, hYm, hdm⟩
      rcases (fractionalIso_iff _ _).1 (fractionalIso_of_relIso isoN) with
        ⟨Xiso, Yiso, hXiso, hYiso, hiso⟩
      refine ⟨Xiso * Xm, Yiso * Ym, hXiso.isLeftStochastic.mul hXm, hYiso.isLeftStochastic.mul hYm,
        fun ℓ hℓ b c0 ↦ ?_⟩
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      calc ∑ x : Fin (dims ⟨n, Nat.lt_succ_self n⟩),
            Xiso b x * (Xm * incidenceMatrix (X 0) ℓ) x c0
          ≤ ∑ x : Fin (dims ⟨n, Nat.lt_succ_self n⟩),
              Xiso b x *
                (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity ℓ.1)) ↦ ℓ.2 ⊆ S'),
                  (incidenceMatrix (X ⟨n, Nat.lt_succ_self n⟩) ⟨ℓ.1, S'⟩ * Ym) x c0) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hdm ℓ hℓ x c0) (hXiso.nonneg b x)
        _ = ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (σ.arity ℓ.1)) ↦ ℓ.2 ⊆ S'),
              (incidenceMatrix B ⟨ℓ.1, S'⟩ * (Yiso * Ym)) b c0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S' _ ↦ ?_
            have h1 : ∑ x : Fin (dims ⟨n, Nat.lt_succ_self n⟩),
                Xiso b x * (incidenceMatrix (X ⟨n, Nat.lt_succ_self n⟩) ⟨ℓ.1, S'⟩ * Ym) x c0 =
                (Xiso * (incidenceMatrix (X ⟨n, Nat.lt_succ_self n⟩) ⟨ℓ.1, S'⟩ * Ym)) b c0 := rfl
            rw [h1, ← Matrix.mul_assoc, (hiso ⟨ℓ.1, S'⟩).1, Matrix.mul_assoc])

private lemma existsWL1Decomp_imp_existsWL1Chain {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Finite α] [Finite β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : ExistsWL1Decomp A B) :
    ExistsWL1Chain A B := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rcases (existsWL1Decomp_iff A B).1 h with ⟨n₁, n₂, X₁, X₂, ⟨h1⟩, hwl, ⟨h2⟩⟩
  let eA : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let A_fin : RelStruct σ (Fin (Fintype.card α)) := A.comapEquiv eA.symm
  let B_fin : RelStruct σ (Fin (Fintype.card β)) := B.comapEquiv eB.symm
  let isoA : RelIso A A_fin := (RelStruct.comapEquivIso A eA.symm).symm
  let isoB : RelIso B_fin B := RelStruct.comapEquivIso B eB.symm
  let dims : Fin 4 → ℕ := ![Fintype.card α, n₁, n₂, Fintype.card β]
  let Xs : ∀ i : Fin 4, RelStruct σ (Fin (dims i)) := fun i ↦
    match i with
    | ⟨0, _⟩ => A_fin
    | ⟨1, _⟩ => X₁
    | ⟨2, _⟩ => X₂
    | ⟨3, _⟩ => B_fin
  refine ⟨3, dims, Xs, ⟨isoA⟩, ⟨isoB⟩, fun i ↦ ?_⟩
  fin_cases i
  · exact Or.inl ⟨h1.comp isoA.symm.toRelHom⟩
  · exact Or.inr hwl
  · exact Or.inl ⟨isoB.symm.toRelHom.comp h2⟩

/-! ### Main theorems: Theorem `thm:SA1`, loop-free `(5)`, counterexample, and Theorem `thm:SAk` -/

/-- **Theorem `thm:SA1`** (`main.tex:388-396`): for finite `σ`-structures `A` and `B`, the
following four conditions are equivalent:
1. `SA^1(A, B)` is feasible (`SAFeasible 1 A B`);
2. there exist left-stochastic matrices `X, Y` satisfying the incidence-matrix domination
   inequality for all nonempty labels (`HasLeftStochasticDom A B`);
3. there exists a finite chain `X_0, …, X_n` from `A` to `B` whose steps are homomorphisms or
   `1`-WL equivalences (`ExistsWL1Chain A B`);
4. there exist finite `σ`-structures `X₁, X₂` with `A → X₁`, `X₁ ≡_1 X₂`, and `X₂ → B`
   (`ExistsWL1Decomp A B`). -/
theorem theorem_SA1 {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    (SAFeasible 1 A B ↔ HasLeftStochasticDom A B) ∧
    (HasLeftStochasticDom A B ↔ ExistsWL1Chain A B) ∧
    (ExistsWL1Chain A B ↔ ExistsWL1Decomp A B) := by
  have h12 : SAFeasible 1 A B → HasLeftStochasticDom A B := fun h ↦ (sa1_imp_dom_and_loopFree h).1
  have h21 : HasLeftStochasticDom A B → SAFeasible 1 A B := hasLeftStochasticDom_imp_sa1
  have h14 : SAFeasible 1 A B → ExistsWL1Decomp A B := fun h ↦ by
    obtain ⟨n₁, n₂, X₁, X₂, hA1, hfiso, h2B⟩ := sa1_implies_decomp_fin h
    exact ⟨n₁, n₂, X₁, X₂, hA1, (wlEquiv_one_iff_fractionalIso X₁ X₂).2 hfiso, h2B⟩
  have h43 : ExistsWL1Decomp A B → ExistsWL1Chain A B := existsWL1Decomp_imp_existsWL1Chain
  have h32 : ExistsWL1Chain A B → HasLeftStochasticDom A B :=
    existsWL1Chain_imp_hasLeftStochasticDom
  exact ⟨⟨h12, h21⟩, ⟨fun h ↦ h43 (h14 (h21 h)), h32⟩, ⟨fun h ↦ h14 (h21 (h32 h)), h43⟩⟩

/-- **Theorem `thm:SA1`, item `(5)`** (`main.tex:397-403`): when `A` and `B` are loop-free,
`SA^1(A, B)` is feasible if and only if there exist left-stochastic matrices `X, Y` satisfying
`X * M_A^ℓ = M_B^ℓ * Y` for all nonempty labels `ℓ`. -/
theorem theorem_SA1_loopFree {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (hA : IsLoopFree A) (hB : IsLoopFree B) :
    SAFeasible 1 A B ↔ HasLeftStochasticIntertwining A B := by
  refine ⟨fun h ↦ (sa1_imp_dom_and_loopFree h).2 hA hB, fun h ↦ ?_⟩
  rcases (hasLeftStochasticIntertwining_iff A B).1 h with ⟨X, Y, hX, hY, hinter⟩
  apply (theorem_SA1 A B).1.2
  refine ⟨X, Y, hX, hY, fun ℓ hℓ b cA ↦ ?_⟩
  rw [hinter ℓ hℓ]
  exact Finset.single_le_sum (fun S' _ ↦ incidenceMatrix_mul_nonneg hY.nonneg ⟨ℓ.1, S'⟩ b cA)
    (Finset.mem_filter.2 ⟨Finset.mem_univ ℓ.2, Finset.Subset.rfl⟩)

/-- Case-1 counterexample to the literal statements of items `(2)` and `(5)` of Theorem `thm:SA1`
(`main.tex:392-393, 400-401`) when the empty coordinate label `S = ∅` is included: on the
loop-free undirected graphs `A = K_1 ⊔ K_1 ⊔ K_1 ⊔ K_2` (5 vertices, 1 undirected edge `{3, 4}`)
and `B = K_2`, we have `A → B` and `SAFeasible 1 A B`, yet no left-stochastic matrices `(X, Y)`
satisfy either the literal domination inequality `(2)` or the literal equality `(5)` at
`ℓ = ((), ∅)`. -/
theorem theorem_SA1_literal_emptyLabel_counterexample :
    ∃ (A : RelStruct graphSig (Fin 5)) (B : RelStruct graphSig (Fin 2)),
      IsGraph A ∧ IsGraph B ∧ IsLoopFree A ∧ IsLoopFree B ∧
      Nonempty (RelHom A B) ∧ SAFeasible 1 A B ∧
      (¬ ∃ (X : Matrix (Fin 2) (Fin 5) ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
        IsLeftStochastic X ∧ IsLeftStochastic Y ∧
        ∀ (b : Fin 2) (cA : Constraint A),
          (X * incidenceMatrix A ⟨(), ∅⟩) b cA ≤
            ∑ S' : Finset (Fin 2), (incidenceMatrix B ⟨(), S'⟩ * Y) b cA) ∧
      (¬ ∃ (X : Matrix (Fin 2) (Fin 5) ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
        IsLeftStochastic X ∧ IsLeftStochastic Y ∧
        X * incidenceMatrix A ⟨(), ∅⟩ = incidenceMatrix B ⟨(), ∅⟩ * Y) := by
  let A : RelStruct graphSig (Fin 5) := { rel := fun () ↦ {![(3 : Fin 5), 4], ![4, 3]} }
  let B : RelStruct graphSig (Fin 2) := { rel := fun () ↦ {![(0 : Fin 2), 1], ![1, 0]} }
  have hA_mem : ∀ t : Fin 2 → Fin 5, t ∈ A.rel () ↔ t = ![3, 4] ∨ t = ![4, 3] := fun t ↦ by
    change t ∈ ({![(3 : Fin 5), 4], ![4, 3]} : Finset (Fin 2 → Fin 5)) ↔ _
    simp
  have hB_mem : ∀ t : Fin 2 → Fin 2, t ∈ B.rel () ↔ t = ![0, 1] ∨ t = ![1, 0] := fun t ↦ by
    change t ∈ ({![(0 : Fin 2), 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ↔ _
    simp
  have hGA : IsGraph A := (isGraph_iff A).2 <| by
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · rw [hA_mem] at h ⊢
      rcases h with h1 | h2
      · right; funext i; fin_cases i
        · exact congrFun h1 1
        · exact congrFun h1 0
      · left; funext i; fin_cases i
        · exact congrFun h2 1
        · exact congrFun h2 0
    · rw [hA_mem] at h
      rcases h with h1 | h2
      · have h0 := congrFun h1 0; have h1' := congrFun h1 1
        exact absurd (h0.symm.trans h1') (by decide)
      · have h0 := congrFun h2 0; have h1' := congrFun h2 1
        exact absurd (h0.symm.trans h1') (by decide)
  have hGB : IsGraph B := (isGraph_iff B).2 <| by
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · rw [hB_mem] at h ⊢
      rcases h with h1 | h2
      · right; funext i; fin_cases i
        · exact congrFun h1 1
        · exact congrFun h1 0
      · left; funext i; fin_cases i
        · exact congrFun h2 1
        · exact congrFun h2 0
    · rw [hB_mem] at h
      rcases h with h1 | h2
      · have h0 := congrFun h1 0; have h1' := congrFun h1 1
        exact absurd (h0.symm.trans h1') (by decide)
      · have h0 := congrFun h2 0; have h1' := congrFun h2 1
        exact absurd (h0.symm.trans h1') (by decide)
  have hlfA : IsLoopFree A := (isLoopFree_iff A).2 fun () t ht i j hij ↦ by
    rcases (hA_mem t).1 ht with rfl | rfl <;>
      (fin_cases i <;> fin_cases j <;> (try rfl) <;> exact absurd hij (by decide))
  have hlfB : IsLoopFree B := (isLoopFree_iff B).2 fun () t ht i j hij ↦ by
    rcases (hB_mem t).1 ht with rfl | rfl <;>
      (fin_cases i <;> fin_cases j <;> (try rfl) <;> exact absurd hij (by decide))
  let hAB : RelHom A B :=
    { toFun := ![0, 0, 0, 0, 1]
      map_rel' := fun () t ht ↦ (hB_mem (fun i : Fin 2 ↦ ![0, 0, 0, 0, 1] (t i))).2 (by
        rcases (hA_mem t).1 ht with h1 | h2
        · left; funext i; fin_cases i <;> simp [h1]
        · right; funext i; fin_cases i <;> simp [h2]) }
  have hSA : SAFeasible 1 A B := by
    apply (theorem_SA1 A B).1.2
    apply (theorem_SA1 A B).2.1.2
    apply (theorem_SA1 A B).2.2.2
    refine ⟨2, 2, B, B, ⟨hAB⟩, (wlEquiv_one_iff_fractionalIso B B).2 (fractionalIso_refl B),
      ⟨{ toFun := id, map_rel' := fun _ _ h ↦ h }⟩⟩
  have hno_dom : ¬ ∃ (X : Matrix (Fin 2) (Fin 5) ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
      IsLeftStochastic X ∧ IsLeftStochastic Y ∧
      ∀ (b : Fin 2) (cA : Constraint A),
        (X * incidenceMatrix A ⟨(), ∅⟩) b cA ≤
          ∑ S' : Finset (Fin 2), (incidenceMatrix B ⟨(), S'⟩ * Y) b cA := by
    rintro ⟨X, Y, hX, hY, hle⟩
    let cA : Constraint A := Constraint.mk () ![3, 4] ((hA_mem ![3, 4]).2 (Or.inl rfl))
    have hL : ∀ b : Fin 2, (X * incidenceMatrix A ⟨(), ∅⟩) b cA = X b 0 + X b 1 + X b 2 := by
      intro b
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      have h012 : ∀ a : Fin 5, a ≠ 3 → a ≠ 4 → incidenceMatrix A ⟨(), ∅⟩ a cA = 1 :=
        fun a ha3 ha4 ↦ by
          have hset : labelSet A a cA = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi ↦ by
            have h := (mem_labelSet_iff A a cA i).1 hi
            have hi2 : i.val < 2 := i.isLt
            have h01 : i.val = 0 ∨ i.val = 1 := by omega
            rcases h01 with hv | hv
            · have : i = ⟨0, Nat.zero_lt_two⟩ := Fin.ext hv
              subst this; exact ha3 h.symm
            · have : i = ⟨1, Nat.one_lt_two⟩ := Fin.ext hv
              subst this; exact ha4 h.symm
          exact (incidenceMatrix_apply_eq_one_iff A ⟨(), ∅⟩ a cA).2 (Sigma.ext rfl (heq_of_eq hset))
      have h3 : incidenceMatrix A ⟨(), ∅⟩ 3 cA = 0 := by
        have hl : labelMatrix A 3 cA ≠ ⟨(), ∅⟩ := fun h ↦ by
          have hS : labelSet A 3 cA = (∅ : Finset (Fin 2)) := eq_of_heq (Sigma.mk.inj h).2
          let i0 : Fin (graphSig.arity cA.sym) := ⟨0, Nat.zero_lt_two⟩
          have hmem : i0 ∈ labelSet A 3 cA := (mem_labelSet_iff A 3 cA i0).2 rfl
          rw [hS] at hmem; exact Finset.notMem_empty _ hmem
        exact (incidenceMatrix_apply_eq_zero_iff A ⟨(), ∅⟩ 3 cA).2 hl
      have h4 : incidenceMatrix A ⟨(), ∅⟩ 4 cA = 0 := by
        have hl : labelMatrix A 4 cA ≠ ⟨(), ∅⟩ := fun h ↦ by
          have hS : labelSet A 4 cA = (∅ : Finset (Fin 2)) := eq_of_heq (Sigma.mk.inj h).2
          let i1 : Fin (graphSig.arity cA.sym) := ⟨1, Nat.one_lt_two⟩
          have hmem : i1 ∈ labelSet A 4 cA := (mem_labelSet_iff A 4 cA i1).2 rfl
          rw [hS] at hmem; exact Finset.notMem_empty _ hmem
        exact (incidenceMatrix_apply_eq_zero_iff A ⟨(), ∅⟩ 4 cA).2 hl
      rw [h012 0 (by decide) (by decide), h012 1 (by decide) (by decide),
        h012 2 (by decide) (by decide), h3, h4]; ring
    have hR : ∀ b : Fin 2, ∑ S' : Finset (Fin 2), (incidenceMatrix B ⟨(), S'⟩ * Y) b cA = 1 := by
      intro b
      have hsum : ∑ S' : Finset (Fin 2), (incidenceMatrix B ⟨(), S'⟩ * Y) b cA =
          ∑ cB : Constraint B,
            (∑ S' : Finset (Fin 2), incidenceMatrix B ⟨(), S'⟩ b cB) * Y cB cA := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun cB _ ↦ (Finset.sum_mul ..).symm
      rw [hsum]
      have hone : ∀ cB : Constraint B,
          ∑ S' : Finset (Fin 2), incidenceMatrix B ⟨(), S'⟩ b cB = 1 := fun cB ↦ by
        rcases cB with ⟨⟨⟩, ⟨tB, htB⟩⟩
        let cB' : Constraint B := ⟨(), ⟨tB, htB⟩⟩
        let S₀ : Finset (Fin 2) := labelSet B b cB'
        have hEq : labelMatrix B b cB' = ⟨(), S₀⟩ := rfl
        rw [Finset.sum_eq_single S₀]
        · exact (incidenceMatrix_apply_eq_one_iff B ⟨(), S₀⟩ b cB').2 hEq
        · intro S' _ hne
          have hneq : labelMatrix B b cB' ≠ ⟨(), S'⟩ := fun h ↦
            hne (eq_of_heq (Sigma.mk.inj (hEq.symm.trans h)).2).symm
          exact (incidenceMatrix_apply_eq_zero_iff B ⟨(), S'⟩ b cB').2 hneq
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hone, one_mul]
      exact hY.sum_col cA
    have hsum_le : ∑ b : Fin 2, (X * incidenceMatrix A ⟨(), ∅⟩) b cA ≤
        ∑ b : Fin 2, ∑ S' : Finset (Fin 2), (incidenceMatrix B ⟨(), S'⟩ * Y) b cA :=
      Finset.sum_le_sum fun b _ ↦ hle b cA
    simp_rw [hL, hR] at hsum_le
    have hLHS : ∑ b : Fin 2, (X b 0 + X b 1 + X b 2) = 3 := by
      simp only [Finset.sum_add_distrib, hX.sum_col]
      norm_num
    have hRHS : ∑ _b : Fin 2, (1 : ℝ) = 2 := by norm_num
    linarith
  have hno_eq : ¬ ∃ (X : Matrix (Fin 2) (Fin 5) ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ),
      IsLeftStochastic X ∧ IsLeftStochastic Y ∧
      X * incidenceMatrix A ⟨(), ∅⟩ = incidenceMatrix B ⟨(), ∅⟩ * Y := by
    rintro ⟨X, Y, hX, hY, heq⟩
    apply hno_dom
    refine ⟨X, Y, hX, hY, fun b cA ↦ ?_⟩
    rw [heq]
    exact Finset.single_le_sum (fun S' _ ↦ incidenceMatrix_mul_nonneg hY.nonneg ⟨(), S'⟩ b cA)
      (Finset.mem_univ ∅)
  exact ⟨A, B, hGA, hGB, hlfA, hlfB, ⟨hAB⟩, hSA, hno_dom, hno_eq⟩

/-- **Theorem `thm:SAk`** (`main.tex:376-383`): for every `k ≥ 1` and finite `σ`-structures
`A` and `B`, the following three conditions are equivalent:
1. `SA^k(A, B)` is feasible (`SAFeasible k A B`);
2. there exists a finite chain `X_0, …, X_n` from `A*_k` to `B*_k` whose steps are homomorphisms
   or `1`-WL equivalences (`ExistsWL1Chain (starStruct k A) (starStruct k B)`);
3. there exist finite `σ*_k`-structures `X₁, X₂` with `A*_k → X₁`, `X₁ ≡_1 X₂`, and
   `X₂ → B*_k` (`ExistsWL1Decomp (starStruct k A) (starStruct k B)`). -/
theorem theorem_SAk {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (A : RelStruct σ α) (B : RelStruct σ β) :
    (SAFeasible k A B ↔ ExistsWL1Chain (starStruct k A) (starStruct k B)) ∧
    (ExistsWL1Chain (starStruct k A) (starStruct k B) ↔
      ExistsWL1Decomp (starStruct k A) (starStruct k B)) := by
  have h1 := theorem_SA1 (starStruct k A) (starStruct k B)
  exact ⟨(saFeasible_iff_star_sa1 hk A B).trans (h1.1.trans h1.2.1), h1.2.2⟩

/-! ### Case-1 counterexample to the literal universal-`J` construction of `main.tex:463-478` -/

private lemma graph_card_constraint_eq {γ : Type*} (X : RelStruct graphSig γ) :
    Nat.card (Constraint X) = (X.rel ()).card := by
  let e : Constraint X ≃ {t // t ∈ X.rel ()} :=
    { toFun := fun ⟨(), t⟩ ↦ t
      invFun := fun t ↦ ⟨(), t⟩
      left_inv := fun ⟨(), _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_constraint_eq_sum_classes {σ : RelSig.{u}} [Fintype σ.Rel]
    {γ : Type*} [Fintype γ] {n k : ℕ} (X : RelStruct σ γ)
    (P : EquitablePartition X (Fin n) (Fin k)) :
    Nat.card (Constraint X) = ∑ j : Fin k, Nat.card {C : Constraint X // P.constrClass C = j} := by
  classical
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_filter.2
    fun C _ h1 h2 ↦ hne (h1.symm.trans h2))]
  have huniv : (Finset.univ : Finset (Fin k)).biUnion
      (fun j ↦ Finset.univ.filter fun C : Constraint X ↦ P.constrClass C = j) = Finset.univ := by
    ext C; simp
  rw [huniv, Finset.card_univ]

private lemma card_constraint_eq_of_commonEquitable {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (hcep : HasCommonEquitablePartition A B) :
    Nat.card (Constraint A) = Nat.card (Constraint B) := by
  rcases (hasCommonEquitablePartition_iff A B).1 hcep with ⟨n, k, PA, PB, _, _, _, hQeq⟩
  rw [card_constraint_eq_sum_classes A PA, card_constraint_eq_sum_classes B PB]
  exact Finset.sum_congr rfl fun j _ ↦ hQeq j

/-- Counterexample witnessing that the literal universal-`J` construction of `main.tex:463-478`
fails disjointness of `Q^1_j` and Claim 3 (`cla:3`, `main.tex:500-502`): for
`A = (Fin 2, {![0,1]})`, `B = (Fin 2, Finset.univ)`, `m = 2`, the universal index set `J`
contains distinct triplets `j₁ = ((), {{![0,0], ![1,1]}}, ![0,1])` and
`j₂ = ((), {{![0,1], ![1,0]}}, ![0,1])` whose `Q^1` blocks coincide while all `Q^2` blocks are
pairwise disjoint, giving `|C_{X₁}| < |C_{X₂}|` and `¬ HasCommonEquitablePartition X₁ X₂`. -/
theorem claim3_literal_universalJ_counterexample :
    ∃ (X₁ X₂ : RelStruct graphSig (Fin 2 × SAOrbitY (Fin 2) 2)),
      (∀ (a : Fin 2 → Fin 2) (T : Multiset (Fin 2 → Fin 2)) (hT : T.card = 2),
        (∀ s s' : Fin 2, a s = a s' → ∀ t ∈ T, t s = t s') →
        let ord : Fin 2 → (Fin 2 → Fin 2) := fun k ↦
          T.toList.get (Fin.cast (by rw [Multiset.length_toList, hT]) k)
        let bCol : Fin 2 → Fin 2 → Fin 2 := fun s k ↦ ord k s
        (∀ τ : Equiv.Perm (Fin 2),
          (fun s ↦ (a s, saOrbitPerm (angleY (bCol s)) τ)) ∈ X₁.rel ()) ∧
        (∀ τ : Equiv.Perm (Fin 2),
          (fun s ↦ (a s, saOrbitPerm (canonY (bCol s)) τ)) ∈ X₂.rel ())) ∧
      Nat.card (Constraint X₁) < Nat.card (Constraint X₂) ∧
      ¬ HasCommonEquitablePartition X₁ X₂ := by
  classical
  have hM2_fin : {T : Multiset (Fin 2 → Fin 2) | T.card = 2}.Finite := by
    refine ((Set.finite_univ : (Set.univ : Set ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))).Finite).image
      (fun p ↦ ({p.1, p.2} : Multiset (Fin 2 → Fin 2)))).subset fun T hT ↦ ?_
    have hne : T ≠ 0 := fun h0 ↦ by simp [h0] at hT
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hx
    have hS : S.card = 1 := by simpa using hT
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 hS
    exact ⟨(x, y), Set.mem_univ _, rfl⟩
  let M2 : Finset (Multiset (Fin 2 → Fin 2)) := hM2_fin.toFinset
  have hM2_iff : ∀ T : Multiset (Fin 2 → Fin 2), T ∈ M2 ↔ T.card = 2 := fun T ↦
    hM2_fin.mem_toFinset
  let JLit : Finset ((Fin 2 → Fin 2) × Multiset (Fin 2 → Fin 2)) :=
    ((Finset.univ : Finset (Fin 2 → Fin 2)) ×ˢ M2).filter fun p ↦
      ∀ s s' : Fin 2, p.1 s = p.1 s' → ∀ t ∈ p.2, t s = t s'
  have hJLit_mem : ∀ (a : Fin 2 → Fin 2) (T : Multiset (Fin 2 → Fin 2)),
      (a, T) ∈ JLit ↔ T.card = 2 ∧ ∀ s s' : Fin 2, a s = a s' → ∀ t ∈ T, t s = t s' :=
    fun a T ↦ by
      simp only [JLit, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hM2_iff]
  let ordOf : ∀ j : JLit, Fin 2 → (Fin 2 → Fin 2) := fun j k ↦
    j.1.2.toList.get (Fin.cast (by rw [Multiset.length_toList, ((hJLit_mem _ _).1 j.2).1]) k)
  let bColOf : ∀ j : JLit, Fin 2 → Fin 2 → Fin 2 := fun j s k ↦ ordOf j k s
  let Q1 : JLit → Finset (Fin 2 → Fin 2 × SAOrbitY (Fin 2) 2) := fun j ↦
    Finset.univ.image
      (fun τ : Equiv.Perm (Fin 2) ↦ fun s ↦ (j.1.1 s, saOrbitPerm (angleY (bColOf j s)) τ))
  let Q2 : JLit → Finset (Fin 2 → Fin 2 × SAOrbitY (Fin 2) 2) := fun j ↦
    Finset.univ.image
      (fun τ : Equiv.Perm (Fin 2) ↦ fun s ↦ (j.1.1 s, saOrbitPerm (canonY (bColOf j s)) τ))
  let X₁_rel : Finset (Fin 2 → Fin 2 × SAOrbitY (Fin 2) 2) :=
    Set.toFinset {t : Fin 2 → Fin 2 × SAOrbitY (Fin 2) 2 | ∃ j : JLit, t ∈ Q1 j}
  let X₂_rel : Finset (Fin 2 → Fin 2 × SAOrbitY (Fin 2) 2) :=
    Set.toFinset {t : Fin 2 → Fin 2 × SAOrbitY (Fin 2) 2 | ∃ j : JLit, t ∈ Q2 j}
  let X₁ : RelStruct graphSig (Fin 2 × SAOrbitY (Fin 2) 2) := { rel := fun () ↦ X₁_rel }
  let X₂ : RelStruct graphSig (Fin 2 × SAOrbitY (Fin 2) 2) := { rel := fun () ↦ X₂_rel }
  have hX1_eq : X₁_rel = (Finset.univ : Finset JLit).biUnion Q1 := by
    ext t
    rw [Set.mem_toFinset, Finset.mem_biUnion]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  have hX2_eq : X₂_rel = (Finset.univ : Finset JLit).biUnion Q2 := by
    ext t
    rw [Set.mem_toFinset, Finset.mem_biUnion]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  have hQ1_card : ∀ j : JLit, (Q1 j).card = 2 := fun j ↦ by
    dsimp only [Q1]
    rw [Finset.card_image_of_injective _ fun τ₁ τ₂ h ↦
      saOrbitPerm_injective _ (congrArg Prod.snd (congrFun h (0 : Fin 2)))]
    decide
  have hQ2_card : ∀ j : JLit, (Q2 j).card = 2 := fun j ↦ by
    dsimp only [Q2]
    rw [Finset.card_image_of_injective _ fun τ₁ τ₂ h ↦
      saOrbitPerm_injective _ (congrArg Prod.snd (congrFun h (0 : Fin 2)))]
    decide
  have hQ2_recover : ∀ (j : JLit) (t : Fin 2 → Fin 2 × SAOrbitY (Fin 2) 2), t ∈ Q2 j →
      (fun s ↦ (t s).1) = j.1.1 ∧
      Finset.univ.val.map (fun k : Fin 2 ↦ fun s : Fin 2 ↦ saOrbitProj (t s).2 k) = j.1.2 := by
    intro j t ht
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨rfl, ?_⟩
    have hfun : (fun k : Fin 2 ↦ fun s : Fin 2 ↦
        saOrbitProj (saOrbitPerm (canonY (bColOf j s)) τ) k) = fun k ↦ ordOf j (τ k) := by
      funext k s
      rw [saOrbitProj_saOrbitPerm, saOrbitProj_canonY]
    rw [hfun]
    have hperm : Finset.univ.val.map (fun k : Fin 2 ↦ ordOf j (τ k)) =
        Finset.univ.val.map (ordOf j) := by
      have hcnt : ∀ (f : Fin 2 → (Fin 2 → Fin 2)) (u : Fin 2 → Fin 2),
          (Finset.univ.val.map f).count u = (Finset.univ.filter fun k : Fin 2 ↦ f k = u).card :=
        fun f u ↦ by
          rw [Multiset.count_map]
          change (Finset.univ.val.filter fun k : Fin 2 ↦ u = f k).card =
            (Finset.univ.filter fun k : Fin 2 ↦ f k = u).val.card
          rw [Finset.filter_val]
          exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
      ext u
      rw [hcnt, hcnt]
      exact Finset.card_bij (fun k _ ↦ τ k)
        (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
        (fun _ _ _ _ h ↦ τ.injective h)
        (fun k hk ↦ ⟨τ.symm k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.1 hk).2⟩, τ.apply_symm_apply k⟩)
    rw [hperm]
    have hlen : j.1.2.toList.length = 2 := by
      rw [Multiset.length_toList]; exact ((hJLit_mem _ _).1 j.2).1
    have hlist : (Finset.univ : Finset (Fin 2)).val.map (ordOf j) =
        Multiset.ofList j.1.2.toList := by
      change Multiset.ofList (List.map (ordOf j) (List.finRange 2)) =
        Multiset.ofList j.1.2.toList
      congr 1
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2; simp [ordOf]
    rw [hlist, Multiset.coe_toList]
  have hQ2_disj : Set.PairwiseDisjoint (Finset.univ : Finset JLit) Q2 := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.2 fun t ht1 ht2 ↦ hne ?_
    obtain ⟨ha1, hT1⟩ := hQ2_recover j₁ t ht1
    obtain ⟨ha2, hT2⟩ := hQ2_recover j₂ t ht2
    exact Subtype.ext (Prod.ext (ha1.symm.trans ha2) (hT1.symm.trans hT2))
  let a₀ : Fin 2 → Fin 2 := ![0, 1]
  let T₁ : Multiset (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}
  let T₂ : Multiset (Fin 2 → Fin 2) := {![0, 1], ![1, 0]}
  have hj1_mem : (a₀, T₁) ∈ JLit := (hJLit_mem a₀ T₁).2 ⟨rfl, fun s s' h _ _ ↦ by
    have hs : s = s' := by fin_cases s <;> fin_cases s' <;> simp [a₀] at h ⊢
    subst hs; rfl⟩
  have hj2_mem : (a₀, T₂) ∈ JLit := (hJLit_mem a₀ T₂).2 ⟨rfl, fun s s' h _ _ ↦ by
    have hs : s = s' := by fin_cases s <;> fin_cases s' <;> simp [a₀] at h ⊢
    subst hs; rfl⟩
  let j₁ : JLit := ⟨(a₀, T₁), hj1_mem⟩
  let j₂ : JLit := ⟨(a₀, T₂), hj2_mem⟩
  have hj_ne : j₁ ≠ j₂ := by
    intro h
    have hT : T₁ = T₂ := congrArg (fun j : JLit ↦ j.1.2) h
    have hmem : (![0, 0] : Fin 2 → Fin 2) ∈ T₂ := by rw [← hT]; simp [T₁]
    rcases Multiset.mem_cons.1 hmem with h0 | h0
    · exact absurd (congrFun h0 1) (by decide)
    · exact absurd (congrFun (Multiset.mem_singleton.1 h0) 0) (by decide)
  have hQ1_eq : Q1 j₁ = Q1 j₂ := by
    have hcol : ∀ s : Fin 2, angleY (bColOf j₁ s) = angleY (bColOf j₂ s) := fun s ↦ by
      apply angleY_eq_of_mset_eq
      have hm : ∀ (j : JLit), Finset.univ.val.map (bColOf j s) = j.1.2.map (fun t ↦ t s) :=
        fun j ↦ by
          have hlen : j.1.2.toList.length = 2 := by
            rw [Multiset.length_toList]; exact ((hJLit_mem _ _).1 j.2).1
          have hlist : (Finset.univ : Finset (Fin 2)).val.map (ordOf j) =
              Multiset.ofList j.1.2.toList := by
            change Multiset.ofList (List.map (ordOf j) (List.finRange 2)) =
              Multiset.ofList j.1.2.toList
            congr 1
            apply List.ext_getElem
            · simp [hlen]
            · intro i h1 h2; simp [ordOf]
          have hmap : Finset.univ.val.map (bColOf j s) =
              (Finset.univ.val.map (ordOf j)).map (fun t ↦ t s) := by
            rw [Multiset.map_map]; rfl
          rw [hmap, hlist, Multiset.coe_toList]
      rw [hm j₁, hm j₂]
      fin_cases s
      · change Multiset.map (fun t : Fin 2 → Fin 2 ↦ t 0)
            ((![0, 0] : Fin 2 → Fin 2) ::ₘ {![1, 1]}) =
          Multiset.map (fun t : Fin 2 → Fin 2 ↦ t 0)
            ((![0, 1] : Fin 2 → Fin 2) ::ₘ {![1, 0]})
        rw [Multiset.map_cons, Multiset.map_singleton, Multiset.map_cons, Multiset.map_singleton]
        rfl
      · change Multiset.map (fun t : Fin 2 → Fin 2 ↦ t 1)
            ((![0, 0] : Fin 2 → Fin 2) ::ₘ {![1, 1]}) =
          Multiset.map (fun t : Fin 2 → Fin 2 ↦ t 1)
            ((![0, 1] : Fin 2 → Fin 2) ::ₘ {![1, 0]})
        rw [Multiset.map_cons, Multiset.map_singleton, Multiset.map_cons, Multiset.map_singleton]
        exact Multiset.pair_comm (0 : Fin 2) 1
    dsimp only [Q1]
    congr 1; funext τ s
    exact Prod.ext rfl (congrArg (fun y ↦ saOrbitPerm y τ) (hcol s))
  have hcard_lt : (X₁.rel ()).card < (X₂.rel ()).card := by
    have hX2_card : X₂_rel.card = 2 * Fintype.card JLit := by
      rw [hX2_eq, Finset.card_biUnion (fun a ha b hb hne ↦ hQ2_disj ha hb hne)]
      simp_rw [hQ2_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    have hX1_sub : (Finset.univ : Finset JLit).biUnion Q1 =
        ((Finset.univ : Finset JLit).erase j₂).biUnion Q1 := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hjj : j = j₂
        · subst hjj; exact ⟨j₁, ⟨hj_ne, trivial⟩, hQ1_eq.symm ▸ hj⟩
        · exact ⟨j, ⟨hjj, trivial⟩, hj⟩
      · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩
    have hX1_card : X₁_rel.card ≤ 2 * (Fintype.card JLit - 1) := by
      rw [hX1_eq, hX1_sub]
      calc (((Finset.univ : Finset JLit).erase j₂).biUnion Q1).card
          ≤ ∑ j ∈ (Finset.univ : Finset JLit).erase j₂, (Q1 j).card := Finset.card_biUnion_le
        _ = 2 * (Fintype.card JLit - 1) := by
            simp_rw [hQ1_card, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₂),
              Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    have hJpos : 0 < Fintype.card JLit := Fintype.card_pos_iff.2 ⟨j₁⟩
    change X₁_rel.card < X₂_rel.card
    omega
  have hConstr_lt : Nat.card (Constraint X₁) < Nat.card (Constraint X₂) := by
    rw [graph_card_constraint_eq X₁, graph_card_constraint_eq X₂]
    exact hcard_lt
  refine ⟨X₁, X₂, ?_, hConstr_lt, fun hcep ↦ ?_⟩
  · intro a T hT hcompat
    let j : JLit := ⟨(a, T), (hJLit_mem a T).2 ⟨hT, hcompat⟩⟩
    have hbCol_eq : ∀ s : Fin 2,
        bColOf j s = fun k ↦ (T.toList.get (Fin.cast (by rw [Multiset.length_toList, hT]) k)) s :=
      fun _ ↦ rfl
    refine ⟨fun τ ↦ Set.mem_toFinset.2 ?_, fun τ ↦ Set.mem_toFinset.2 ?_⟩
    · refine ⟨j, Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, funext fun s ↦ ?_⟩⟩
      exact congrArg (fun f ↦ (a s, saOrbitPerm (angleY f) τ)) (hbCol_eq s)
    · refine ⟨j, Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, funext fun s ↦ ?_⟩⟩
      exact congrArg (fun f ↦ (a s, saOrbitPerm (canonY f) τ)) (hbCol_eq s)
  · have hEqC := card_constraint_eq_of_commonEquitable hcep
    omega

end Papers.arxiv_2107_02956
