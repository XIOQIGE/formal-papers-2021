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

public import Papers.arxiv_2107_02956.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Star Transformation and `SA^k` Reduction (Lemma `le:starkSherali`)

Formalizes Lemma `le:starkSherali` (`main.tex:294-296, 621-656`), showing that for every `k ≥ 1`
and finite relational structures `A`, `B`, the `k`-th level Sherali-Adams relaxation `SA^k(A, B)`
is feasible if and only if `SA^1(A*_k, B*_k)` is feasible.

## Main results

* `saSolution_sum_pConstr_eq_one`: every `SASolution k A B` (`1 ≤ k`) satisfies equation `(SA5)`,
  i.e., `∑ f, sol.pConstr c f = 1`.
* `saFeasible_iff_star_sa1`: Lemma `le:starkSherali`, `SAFeasible k A B ↔ SAFeasible 1 (starStruct
  k A) (starStruct k B)` for `1 ≤ k`.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Equation `(SA5)` for any `SASolution k` with `1 ≤ k` -/

/-- Every feasible solution of `SA^k(A, B)` (`1 ≤ k`) satisfies `(SA5)`: the constraint variables
`p_{R(a)}(f)` sum to `1` over all `f : {a} → B`. -/
theorem saSolution_sum_pConstr_eq_one {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) {A : RelStruct σ α} {B : RelStruct σ β}
    (sol : SASolution k A B) (c : Constraint A) :
    finSum (fun f : c.varFinset → β ↦ sol.pConstr c f) = 1 := by
  classical
  let s₀ : Fin (σ.arity c.sym) := ⟨0, σ.arity_pos c.sym⟩
  let a₀ : α := c.tuple s₀
  have ha₀ : a₀ ∈ c.varFinset := c.tuple_mem_varFinset s₀
  let U : Finset α := {a₀}
  have hUc : U ⊆ c.varFinset := Finset.singleton_subset_iff.2 ha₀
  have hU1 : 1 ≤ U.card := by simp [U]
  have hUk : U.card ≤ k := by simpa [U] using hk
  have h1 : finSum (fun f : U → β ↦ sol.pVar U hU1 hUk f) = 1 := sol.sa1 U hU1 hUk
  rw [finSum_eq_sum] at h1 ⊢
  rw [← h1]
  have hsa3 : ∀ f : U → β, sol.pVar U hU1 hUk f =
      ∑ g : c.varFinset → β,
        if (∀ u : U, g ⟨u.1, hUc u.2⟩ = f u) then sol.pConstr c g else 0 := by
    intro f
    have h := sol.sa3 c U hUc hU1 hUk f
    rw [finSum_eq_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> rfl
  simp_rw [hsa3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let f₀ : U → β := fun u ↦ g ⟨u.1, hUc u.2⟩
  rw [Finset.sum_eq_single f₀]
  · simp [f₀]
  · intro f _ hf
    simp only [ite_eq_right_iff]
    intro hall
    exact (hf (funext fun u ↦ (hall u).symm)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Helper definitions for Lemma `le:starkSherali` -/

private noncomputable def tupleImage {α : Type v} {n : ℕ} (a : Fin n → α) : Finset α := by
  classical
  exact Finset.univ.image a

private lemma mem_tupleImage {α : Type v} {n : ℕ} (a : Fin n → α) (x : α) :
    x ∈ tupleImage a ↔ ∃ i : Fin n, a i = x := by
  classical
  simp [tupleImage]

private lemma card_tupleImage_pos {α : Type v} {n : ℕ} (hn : 0 < n) (a : Fin n → α) :
    1 ≤ (tupleImage a).card := by
  classical
  exact Finset.card_pos.2 ⟨a ⟨0, hn⟩, (mem_tupleImage a _).2 ⟨⟨0, hn⟩, rfl⟩⟩

private lemma card_tupleImage_le {α : Type v} {n : ℕ} (a : Fin n → α) :
    (tupleImage a).card ≤ n := by
  classical
  calc (tupleImage a).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

private def RespectsTuple {α : Type v} {β : Type w} {n : ℕ}
    (a : Fin n → α) (b : Fin n → β) : Prop :=
  ∀ i₁ i₂ : Fin n, a i₁ = a i₂ → b i₁ = b i₂

private noncomputable def liftToImage {α : Type v} {β : Type w} {n : ℕ}
    (a : Fin n → α) (b : Fin n → β) : tupleImage a → β :=
  fun x ↦ b ((mem_tupleImage a x.1).1 x.2).choose

private lemma liftToImage_apply {α : Type v} {β : Type w} {n : ℕ}
    {a : Fin n → α} {b : Fin n → β} (h : RespectsTuple a b) (i : Fin n) :
    liftToImage a b ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩ = b i :=
  h _ i ((mem_tupleImage a (a i)).1 ((mem_tupleImage a _).2 ⟨i, rfl⟩)).choose_spec

private lemma liftToImage_comp {α : Type v} {β : Type w} {n : ℕ}
    (a : Fin n → α) (f : tupleImage a → β) :
    liftToImage a (fun i ↦ f ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩) = f := by
  funext x
  have hspec := ((mem_tupleImage a x.1).1 x.2).choose_spec
  change f ⟨a _, _⟩ = f x
  congr 1
  exact Subtype.ext hspec

private noncomputable def liftToVarFinset {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} (c : Constraint A) (b : Fin (σ.arity c.sym) → β) : c.varFinset → β :=
  fun x ↦ b ((c.mem_varFinset_iff x.1).1 x.2).choose

private lemma liftToVarFinset_apply {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} (c : Constraint A) {b : Fin (σ.arity c.sym) → β}
    (h : RespectsTuple c.tuple b) (i : Fin (σ.arity c.sym)) :
    liftToVarFinset c b ⟨c.tuple i, c.tuple_mem_varFinset i⟩ = b i :=
  h _ i ((c.mem_varFinset_iff (c.tuple i)).1 (c.tuple_mem_varFinset i)).choose_spec

private lemma liftToVarFinset_comp {σ : RelSig.{u}} {α : Type v} {β : Type w}
    {A : RelStruct σ α} (c : Constraint A) (f : c.varFinset → β) :
    liftToVarFinset c (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) = f := by
  funext x
  have hspec := ((c.mem_varFinset_iff x.1).1 x.2).choose_spec
  change f ⟨c.tuple _, _⟩ = f x
  congr 1
  exact Subtype.ext hspec

private lemma card_eq_one_of_le {α : Type*} {V : Finset α} (h1 : 1 ≤ V.card) (h2 : V.card ≤ 1) :
    ∃ x : α, V = {x} :=
  Finset.card_eq_one.1 (le_antisymm h2 h1)

/-! ### Forward direction of Lemma `le:starkSherali`: `SA^k(A, B) → SA^1(A*_k, B*_k)` -/

private noncomputable def starElemWeight {σ : RelSig.{u}}
    {α : Type v} {β : Type w} [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    (x : StarElem A k) (y : StarElem B k) : ℝ := by
  classical
  exact match x, y with
    | .inl ⟨j, a⟩, .inl ⟨j', b⟩ =>
      if h : j' = j then
        let b' : Fin (j.val + 1) → β := fun i ↦ b (Fin.cast (congrArg (·.val + 1) h.symm) i)
        if RespectsTuple a b' then
          sol.pVar (tupleImage a) (card_tupleImage_pos (Nat.succ_pos _) a)
            (le_trans (card_tupleImage_le a) j.isLt) (liftToImage a b')
        else 0
      else 0
    | .inr c, .inr cB =>
      if h : cB.sym = c.sym then
        let b' : Fin (σ.arity c.sym) → β :=
          fun i ↦ cB.tuple (Fin.cast (congrArg σ.arity h.symm) i)
        if RespectsTuple c.tuple b' then
          sol.pConstr c (liftToVarFinset c b')
        else 0
      else 0
    | _, _ => 0

private lemma starElemWeight_mem_Icc {σ : RelSig.{u}}
    {α : Type v} {β : Type w} [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    (x : StarElem A k) (y : StarElem B k) :
    0 ≤ starElemWeight sol x y ∧ starElemWeight sol x y ≤ 1 := by
  classical
  cases x with
  | inl p =>
    rcases p with ⟨j, a⟩
    cases y with
    | inl q =>
      rcases q with ⟨j', b⟩
      unfold starElemWeight; dsimp only
      split_ifs
      · exact sol.pVar_mem_Icc _ _ _ _
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
    | inr _ => unfold starElemWeight; exact ⟨le_rfl, zero_le_one⟩
  | inr c =>
    cases y with
    | inl _ => unfold starElemWeight; exact ⟨le_rfl, zero_le_one⟩
    | inr cB =>
      unfold starElemWeight; dsimp only
      split_ifs
      · exact sol.pConstr_mem_Icc _ _
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩

private lemma starElemWeight_inl_inl {σ : RelSig.{u}}
    {α : Type v} {β : Type w} [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    (j : Fin k) (a : Fin (j.val + 1) → α) (f : tupleImage a → β) :
    starElemWeight sol (.inl ⟨j, a⟩) (.inl ⟨j, fun i ↦ f ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩⟩) =
      sol.pVar (tupleImage a) (card_tupleImage_pos (Nat.succ_pos _) a)
        (le_trans (card_tupleImage_le a) j.isLt) f := by
  classical
  unfold starElemWeight; dsimp only
  have hresp : RespectsTuple a (fun i ↦ f ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩) := by
    intro i₁ i₂ h
    exact congrArg f (Subtype.ext h)
  simp only [↓reduceDIte, Fin.cast_refl, id_eq, hresp, ↓reduceIte, liftToImage_comp]

private lemma starElemWeight_inr_inr {σ : RelSig.{u}}
    {α : Type v} {β : Type w} [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    (c : Constraint A) (f : c.varFinset → β)
    (hf : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym) :
    starElemWeight sol (.inr c) (.inr (Constraint.mk c.sym _ hf)) = sol.pConstr c f := by
  classical
  unfold starElemWeight; dsimp only
  have hresp : RespectsTuple c.tuple (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) := by
    intro i₁ i₂ h
    exact congrArg f (Subtype.ext h)
  split_ifs with h1 h2
  · change sol.pConstr c (liftToVarFinset c (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩)) = _
    rw [liftToVarFinset_comp]
  · exact (h2 hresp).elim
  · exact (h1 rfl).elim

private lemma starElemWeight_inl_ne_zero {σ : RelSig.{u}}
    {α : Type v} {β : Type w} [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    {j : Fin k} {a : Fin (j.val + 1) → α} {y : StarElem B k}
    (hne : starElemWeight sol (.inl ⟨j, a⟩) y ≠ 0) :
    ∃ b : Fin (j.val + 1) → β, y = .inl ⟨j, b⟩ ∧ RespectsTuple a b := by
  classical
  cases y with
  | inr _ => unfold starElemWeight at hne; exact (hne rfl).elim
  | inl q =>
    rcases q with ⟨j', b⟩
    unfold starElemWeight at hne; dsimp only at hne
    split_ifs at hne with hjj hresp
    · subst hjj; exact ⟨b, rfl, hresp⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim

private lemma starElemWeight_inr_ne_zero {σ : RelSig.{u}}
    {α : Type v} {β : Type w} [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    {c : Constraint A} {y : StarElem B k}
    (hne : starElemWeight sol (.inr c) y ≠ 0) :
    ∃ (tB : Fin (σ.arity c.sym) → β) (htB : tB ∈ B.rel c.sym),
      y = .inr (Constraint.mk c.sym tB htB) ∧ RespectsTuple c.tuple tB := by
  classical
  cases y with
  | inl _ => unfold starElemWeight at hne; exact (hne rfl).elim
  | inr cB =>
    unfold starElemWeight at hne; dsimp only at hne
    split_ifs at hne with hR hresp
    · rcases cB with ⟨RB, ⟨tB, htB⟩⟩
      dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR hresp ⊢
      subst hR
      exact ⟨tB, htB, rfl, hresp⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim

private lemma sum_starElemWeight_eq_one {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype β] {k : ℕ} (hk : 1 ≤ k)
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    (x : StarElem A k) :
    ∑ y : StarElem B k, starElemWeight sol x y = 1 := by
  classical
  cases x with
  | inl p =>
    rcases p with ⟨j, a⟩
    let emb : (tupleImage a → β) → StarElem B k :=
      fun f ↦ .inl ⟨j, fun i ↦ f ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro f₁ f₂ h
      have hb : (fun i ↦ f₁ ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩) =
          (fun i ↦ f₂ ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩) :=
        eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      funext u
      obtain ⟨i, hi⟩ := (mem_tupleImage a u.1).1 u.2
      have := congrFun hb i
      convert this using 2 <;> exact Subtype.ext hi.symm
    have hzero : ∀ y : StarElem B k, y ∉ Set.range emb →
        starElemWeight sol (.inl ⟨j, a⟩) y = 0 := by
      intro y hy
      by_contra hne
      obtain ⟨b, rfl, hresp⟩ := starElemWeight_inl_ne_zero sol hne
      apply hy
      refine ⟨liftToImage a b, ?_⟩
      dsimp only [emb]
      congr 2
      funext i
      exact liftToImage_apply hresp i
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
      (fun y _ hy ↦ hzero y (by simpa [Finset.mem_image] using hy))]
    rw [Finset.sum_image (fun f₁ _ f₂ _ h ↦ hemb_inj h)]
    have hrew : ∀ f : tupleImage a → β, starElemWeight sol (.inl ⟨j, a⟩) (emb f) =
        sol.pVar (tupleImage a) (card_tupleImage_pos (Nat.succ_pos _) a)
          (le_trans (card_tupleImage_le a) j.isLt) f := fun f ↦ starElemWeight_inl_inl sol j a f
    simp_rw [hrew]
    rw [← finSum_eq_sum]
    exact sol.sa1 _ _ _
  | inr c =>
    let S : Finset (c.varFinset → β) :=
      Finset.univ.filter fun f ↦ (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym
    have hsum_S : ∑ f ∈ S, sol.pConstr c f = 1 := by
      rw [← saSolution_sum_pConstr_eq_one hk sol c, finSum_eq_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf ↦ ?_
      have hnot : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∉ B.rel c.sym := by
        simpa [S] using hf
      exact sol.sa4 c f hnot
    rw [← hsum_S]
    let emb : {f : c.varFinset → β // f ∈ S} → StarElem B k :=
      fun f ↦ .inr (Constraint.mk c.sym (fun i ↦ f.1 ⟨c.tuple i, c.tuple_mem_varFinset i⟩)
        (Finset.mem_filter.1 f.2).2)
    have hemb_inj : Function.Injective emb := by
      intro f₁ f₂ h
      have hb : (fun i ↦ f₁.1 ⟨c.tuple i, c.tuple_mem_varFinset i⟩) =
          (fun i ↦ f₂.1 ⟨c.tuple i, c.tuple_mem_varFinset i⟩) :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
      apply Subtype.ext
      funext u
      obtain ⟨i, hi⟩ := (c.mem_varFinset_iff u.1).1 u.2
      have := congrFun hb i
      convert this using 2 <;> exact Subtype.ext hi.symm
    have hzero : ∀ y : StarElem B k, y ∉ Set.range emb → starElemWeight sol (.inr c) y = 0 := by
      intro y hy
      by_contra hne
      obtain ⟨tB, htB, rfl, hresp⟩ := starElemWeight_inr_ne_zero sol hne
      apply hy
      let f := liftToVarFinset c tB
      have hft : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) = tB :=
        funext fun i ↦ liftToVarFinset_apply c hresp i
      refine ⟨⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hft.symm ▸ htB⟩⟩, ?_⟩
      dsimp only [emb]
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext hft)))
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
      (fun y _ hy ↦ hzero y (by simpa [Finset.mem_image] using hy))]
    rw [Finset.sum_image (fun f₁ _ f₂ _ h ↦ hemb_inj h)]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact starElemWeight_inr_inr sol c f.1 (Finset.mem_filter.1 f.2).2

private lemma sa_to_star_sa1 {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ} (hk : 1 ≤ k)
    {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B) :
    SAFeasible 1 (starStruct k A) (starStruct k B) := by
  classical
  rw [saFeasible_iff]
  let qVar : ∀ (V : Finset (StarElem A k)), 1 ≤ V.card → V.card ≤ 1 →
      (V → StarElem B k) → ℝ := fun V h1 h2 g ↦
    let hx := card_eq_one_of_le h1 h2
    have hmem : hx.choose ∈ V :=
      (congrArg (hx.choose ∈ ·) hx.choose_spec).mpr (Finset.mem_singleton_self _)
    starElemWeight sol hx.choose (g ⟨hx.choose, hmem⟩)
  have hqVar_eq : ∀ (V : Finset (StarElem A k)) (h1 : 1 ≤ V.card) (h2 : V.card ≤ 1)
      (g : V → StarElem B k) (x : StarElem A k) (hx : x ∈ V),
      qVar V h1 h2 g = starElemWeight sol x (g ⟨x, hx⟩) := by
    intro V h1 h2 g x hx
    dsimp only [qVar]
    have hEq : x = (card_eq_one_of_le h1 h2).choose := by
      have hspec := (card_eq_one_of_le h1 h2).choose_spec
      rw [hspec, Finset.mem_singleton] at hx
      exact hx
    subst hEq; rfl
  let qConstr : ∀ (C : Constraint (starStruct k A)),
      (C.varFinset → StarElem B k) → ℝ := fun C g ↦
    if (fun i ↦ g ⟨C.tuple i, C.tuple_mem_varFinset i⟩) ∈ (starStruct k B).rel C.sym then
      starElemWeight sol (C.tuple ⟨0, (starSig σ k).arity_pos C.sym⟩)
        (g ⟨C.tuple ⟨0, (starSig σ k).arity_pos C.sym⟩, C.tuple_mem_varFinset _⟩)
    else 0
  refine ⟨{
    pVar := qVar
    pConstr := qConstr
    pVar_mem_Icc := fun _ _ _ _ ↦ starElemWeight_mem_Icc sol _ _
    pConstr_mem_Icc := fun _ _ ↦ by
      dsimp only [qConstr]; split_ifs
      · exact starElemWeight_mem_Icc sol _ _
      · exact ⟨le_rfl, zero_le_one⟩
    sa1 := fun V h1 h2 ↦ by
      obtain ⟨x, rfl⟩ := card_eq_one_of_le h1 h2
      rw [finSum_eq_sum]
      let e : (({x} : Finset (StarElem A k)) → StarElem B k) ≃ StarElem B k :=
        { toFun := fun g ↦ g ⟨x, Finset.mem_singleton_self x⟩
          invFun := fun y _ ↦ y
          left_inv := fun g ↦ funext fun u ↦ by
            have hu : u = ⟨x, Finset.mem_singleton_self x⟩ :=
              Subtype.ext (Finset.mem_singleton.1 u.2)
            rw [hu]
          right_inv := fun _ ↦ rfl }
      rw [← sum_starElemWeight_eq_one hk sol x]
      exact Fintype.sum_equiv e _ _ fun g ↦ hqVar_eq {x} h1 h2 g x (Finset.mem_singleton_self x)
    sa2 := fun U V hUV hU1 _ _ hVk f ↦ by
      have hEq : U = V := Finset.eq_of_subset_of_card_le hUV (le_trans hVk hU1)
      subst hEq
      rw [finSum_eq_sum, Finset.sum_eq_single f]
      · simp
      · intro g _ hne
        simp only [ite_eq_right_iff]; intro hall; exact (hne (funext hall)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    sa3 := fun C U hUc hU1 hUk f ↦ by
      obtain ⟨u₀, rfl⟩ := card_eq_one_of_le hU1 hUk
      have hu₀_mem : u₀ ∈ C.varFinset := hUc (Finset.mem_singleton_self u₀)
      let y₀ : StarElem B k := f ⟨u₀, Finset.mem_singleton_self u₀⟩
      rw [hqVar_eq {u₀} hU1 hUk f u₀ (Finset.mem_singleton_self u₀), finSum_eq_sum]
      have hcond : ∀ g : C.varFinset → StarElem B k,
          (∀ u : ({u₀} : Finset _), g ⟨u.1, hUc u.2⟩ = f u) ↔ g ⟨u₀, hu₀_mem⟩ = y₀ := by
        intro g
        refine ⟨fun h ↦ h ⟨u₀, Finset.mem_singleton_self u₀⟩, fun h u ↦ ?_⟩
        have hu : u = ⟨u₀, Finset.mem_singleton_self u₀⟩ :=
          Subtype.ext (Finset.mem_singleton.1 u.2)
        subst hu; exact h
      have hsum_rew : (∑ g : C.varFinset → StarElem B k,
            @ite ℝ (∀ u : ({u₀} : Finset _), g ⟨u.1, hUc u.2⟩ = f u)
              (Classical.propDecidable _) (qConstr C g) 0) =
          ∑ g : C.varFinset → StarElem B k,
            if g ⟨u₀, hu₀_mem⟩ = y₀ then qConstr C g else 0 := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 ((hcond g).1 h1)).elim
        · exact (h1 ((hcond g).2 h2)).elim
        · rfl
      refine Eq.trans ?_ hsum_rew.symm
      change starElemWeight sol u₀ y₀ = _
      clear hsum_rew hcond
      clear_value y₀
      rcases C with ⟨R, ⟨t, ht⟩⟩
      cases R with
      | tupEq j S =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at t ht
        let C₀ : Constraint (starStruct k A) := Constraint.mk (.tupEq j S) t ht
        have hu₀_mem : u₀ ∈ C₀.varFinset := hu₀_mem
        change starElemWeight sol u₀ y₀ =
          ∑ g : C₀.varFinset → StarElem B k, if g ⟨u₀, hu₀_mem⟩ = y₀ then qConstr C₀ g else 0
        obtain ⟨a, ha0, haS⟩ := (mem_starStruct_tupEq_iff k A j S t).1 ht
        have hu₀_eq : u₀ = t 0 := by
          obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff u₀).1 hu₀_mem
          fin_cases i; exact hi.symm
        let g₀ : C₀.varFinset → StarElem B k := fun _ ↦ y₀
        rw [Finset.sum_eq_single g₀]
        · simp only [g₀, ↓reduceIte, qConstr]
          split_ifs with hmem
          · change starElemWeight sol u₀ y₀ = starElemWeight sol (t 0) y₀; rw [hu₀_eq]
          · by_contra hne
            rw [hu₀_eq, ha0] at hne
            obtain ⟨b, rfl, hresp⟩ := starElemWeight_inl_ne_zero sol hne
            apply hmem
            exact (mem_starStruct_tupEq_iff k B j S _).2
              ⟨b, rfl, fun i hi i' hi' ↦ hresp i i' (haS i hi i' hi')⟩
        · intro g _ hne
          simp only [ite_eq_right_iff]; intro hg; exfalso; apply hne; funext v
          obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff v.1).1 v.2
          fin_cases i
          have hv : v = ⟨u₀, hu₀_mem⟩ := Subtype.ext (hi.symm.trans hu₀_eq.symm)
          rw [hv, hg]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | relEq R₀ S =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at t ht
        let C₀ : Constraint (starStruct k A) := Constraint.mk (.relEq R₀ S) t ht
        have hu₀_mem : u₀ ∈ C₀.varFinset := hu₀_mem
        change starElemWeight sol u₀ y₀ =
          ∑ g : C₀.varFinset → StarElem B k, if g ⟨u₀, hu₀_mem⟩ = y₀ then qConstr C₀ g else 0
        obtain ⟨a, haA, ha0, haS⟩ := (mem_starStruct_relEq_iff k A R₀ S t).1 ht
        have hu₀_eq : u₀ = t 0 := by
          obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff u₀).1 hu₀_mem
          fin_cases i; exact hi.symm
        let g₀ : C₀.varFinset → StarElem B k := fun _ ↦ y₀
        rw [Finset.sum_eq_single g₀]
        · simp only [g₀, ↓reduceIte, qConstr]
          split_ifs with hmem
          · change starElemWeight sol u₀ y₀ = starElemWeight sol (t 0) y₀; rw [hu₀_eq]
          · by_contra hne
            rw [hu₀_eq, ha0] at hne
            obtain ⟨tB, htB, rfl, hresp⟩ := starElemWeight_inr_ne_zero sol hne
            apply hmem
            exact (mem_starStruct_relEq_iff k B R₀ S _).2
              ⟨tB, htB, rfl, fun i hi i' hi' ↦ hresp i i' (haS i hi i' hi')⟩
        · intro g _ hne
          simp only [ite_eq_right_iff]; intro hg; exfalso; apply hne; funext v
          obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff v.1).1 v.2
          fin_cases i
          have hv : v = ⟨u₀, hu₀_mem⟩ := Subtype.ext (hi.symm.trans hu₀_eq.symm)
          rw [hv, hg]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | tupProj j j' idx =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at t ht
        obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff k A j j' idx t).1 ht
        let C₀ : Constraint (starStruct k A) := Constraint.mk (.tupProj j j' idx) t ht
        have hu₀_mem : u₀ ∈ C₀.varFinset := hu₀_mem
        change starElemWeight sol u₀ y₀ =
          ∑ g : C₀.varFinset → StarElem B k, if g ⟨u₀, hu₀_mem⟩ = y₀ then qConstr C₀ g else 0
        have h0_mem : t 0 ∈ C₀.varFinset := (C₀.mem_varFinset_iff (t 0)).2 ⟨(0 : Fin 2), rfl⟩
        have h1_mem : t 1 ∈ C₀.varFinset := (C₀.mem_varFinset_iff (t 1)).2 ⟨(1 : Fin 2), rfl⟩
        have hu₀_cases : u₀ = t 0 ∨ u₀ = t 1 := by
          obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff u₀).1 hu₀_mem
          fin_cases i
          · exact Or.inl hi.symm
          · exact Or.inr hi.symm
        rcases hu₀_cases with hu₀_eq | hu₀_eq
        · -- Case `u₀ = t 0 = .inl ⟨j, a⟩`
          by_cases hzero : starElemWeight sol u₀ y₀ = 0
          · rw [hzero]; symm
            refine Finset.sum_eq_zero fun g _ ↦ ?_
            split_ifs with hg
            · dsimp only [qConstr]; split_ifs
              · change starElemWeight sol (t 0) (g ⟨t 0, h0_mem⟩) = 0
                have hgt : g ⟨t 0, h0_mem⟩ = y₀ := by
                  have hsub : (⟨t 0, h0_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ :=
                    Subtype.ext hu₀_eq.symm
                  exact (congrArg g hsub).trans hg
                rw [hgt, ← hu₀_eq]; exact hzero
              · rfl
            · rfl
          · have hne' : starElemWeight sol (.inl ⟨j, a⟩) y₀ ≠ 0 := by rwa [← ha0, ← hu₀_eq]
            obtain ⟨b, hy₀, hresp⟩ := starElemWeight_inl_ne_zero sol hne'
            let g₀ : C₀.varFinset → StarElem B k :=
              fun v ↦ if v.1 = t 0 then .inl ⟨j, b⟩ else .inl ⟨j', b ∘ idx⟩
            have hg₀_0 : g₀ ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ := by
              dsimp only [g₀]; simp only [↓reduceIte]; rfl
            have hg₀_1 : g₀ ⟨t 1, h1_mem⟩ = .inl ⟨j', b ∘ idx⟩ := by
              dsimp only [g₀]; by_cases ht01 : t 1 = t 0
              · simp only [ht01, ↓reduceIte]
                rcases Sigma.mk.inj (Sum.inl.inj (ha1.symm.trans (ht01.trans ha0))) with ⟨hjj', hba⟩
                subst hjj'
                have hcomp : a ∘ idx = a := eq_of_heq hba
                congr 2; funext i; exact (hresp (idx i) i (congrFun hcomp i)).symm
              · simp only [ht01, ↓reduceIte]; rfl
            rw [Finset.sum_eq_single g₀]
            · have hg₀_u : g₀ ⟨u₀, hu₀_mem⟩ = y₀ := by
                have : (⟨u₀, hu₀_mem⟩ : C₀.varFinset) = ⟨t 0, h0_mem⟩ := Subtype.ext hu₀_eq
                rw [this, hg₀_0, ← hy₀]
              simp only [hg₀_u, ↓reduceIte, qConstr]
              have hmem : (fun i ↦ g₀ ⟨C₀.tuple i, C₀.tuple_mem_varFinset i⟩) ∈
                  (starStruct k B).rel C₀.sym :=
                (mem_starStruct_tupProj_iff k B j j' idx _).2 ⟨b, hg₀_0, hg₀_1⟩
              simp only [hmem, ↓reduceIte]
              change starElemWeight sol u₀ y₀ = starElemWeight sol (t 0) (g₀ ⟨t 0, h0_mem⟩)
              rw [hu₀_eq, hg₀_0, hy₀]
            · intro g _ hne
              simp only [ite_eq_right_iff]; intro hg; dsimp only [qConstr]; split_ifs with hmem
              · obtain ⟨b', hb0, hb1⟩ := (mem_starStruct_tupProj_iff k B j j' idx _).1 hmem
                have hg0 : g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ := by
                  have : (⟨t 0, h0_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ := Subtype.ext hu₀_eq.symm
                  rw [this, hg, hy₀]
                have hb_eq : b' = b := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb0.symm.trans hg0))).2
                subst hb_eq; exfalso; apply hne; funext v
                obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff v.1).1 v.2
                fin_cases i
                · have hv : v = ⟨t 0, h0_mem⟩ := Subtype.ext hi.symm; rw [hv, hg0, hg₀_0]
                · have hv : v = ⟨t 1, h1_mem⟩ := Subtype.ext hi.symm
                  change g ⟨t 1, h1_mem⟩ = _ at hb1
                  rw [hv, hb1, hg₀_1]
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
        · -- Case `u₀ = t 1 = .inl ⟨j', a ∘ idx⟩`
          by_cases hvalid : ∃ b' : Fin (j'.val + 1) → β, y₀ = .inl ⟨j', b'⟩ ∧
              RespectsTuple (a ∘ idx) b'
          · obtain ⟨b', hy₀, hresp'⟩ := hvalid
            let V' := tupleImage (a ∘ idx)
            let Va := tupleImage a
            have hsub : V' ⊆ Va := fun x hx ↦ by
              obtain ⟨r, hr⟩ := (mem_tupleImage (a ∘ idx) x).1 hx
              exact (mem_tupleImage a x).2 ⟨idx r, hr⟩
            let f' : V' → β := liftToImage (a ∘ idx) b'
            have hb'_eq : b' = fun r ↦ f' ⟨a (idx r), (mem_tupleImage (a ∘ idx) _).2 ⟨r, rfl⟩⟩ :=
              funext fun r ↦ (liftToImage_apply hresp' r).symm
            have hlhs : starElemWeight sol u₀ y₀ =
                sol.pVar V' (card_tupleImage_pos (Nat.succ_pos _) _)
                  (le_trans (card_tupleImage_le _) j'.isLt) f' := by
              rw [hu₀_eq, ha1, hy₀, hb'_eq]; exact starElemWeight_inl_inl sol j' (a ∘ idx) f'
            rw [hlhs, sol.sa2 V' Va hsub _ _ (card_tupleImage_pos (Nat.succ_pos _) a)
              (le_trans (card_tupleImage_le a) j.isLt) f', finSum_eq_sum]
            let Gext := {h : Va → β // ∀ u : V', h ⟨u.1, hsub u.2⟩ = f' u}
            let emb : Gext → (C₀.varFinset → StarElem B k) := fun h v ↦
              if v.1 = t 0 then
                .inl ⟨j, fun i ↦ h.1 ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩⟩
              else .inl ⟨j', b'⟩
            have hemb_0 : ∀ h : Gext, emb h ⟨t 0, h0_mem⟩ =
                .inl ⟨j, fun i ↦ h.1 ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩⟩ := fun _ ↦ by
              dsimp only [emb]; simp only [↓reduceIte]; rfl
            have hemb_1 : ∀ h : Gext, emb h ⟨t 1, h1_mem⟩ = .inl ⟨j', b'⟩ := fun h ↦ by
              dsimp only [emb]; by_cases ht01 : t 1 = t 0
              · simp only [ht01, ↓reduceIte]
                rcases Sigma.mk.inj (Sum.inl.inj (ha1.symm.trans (ht01.trans ha0))) with ⟨hjj, hba⟩
                subst hjj
                have hcomp : a ∘ idx = a := eq_of_heq hba
                congr 2; funext r
                have h1 := h.2 ⟨a (idx r), (mem_tupleImage (a ∘ idx) _).2 ⟨r, rfl⟩⟩
                have h2 := congrFun hb'_eq r
                have h3 : a (idx r) = a r := congrFun hcomp r
                rw [h2, ← h1]; exact congrArg h.1 (Subtype.ext h3.symm)
              · simp only [ht01, ↓reduceIte]; rfl
            have hemb_inj : Function.Injective emb := by
              intro h₁ h₂ heq
              have h0eq := congrFun heq ⟨t 0, h0_mem⟩
              rw [hemb_0, hemb_0] at h0eq
              have hfeq : (fun i ↦ h₁.1 ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩) =
                  (fun i ↦ h₂.1 ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩) :=
                eq_of_heq (Sigma.mk.inj (Sum.inl.inj h0eq)).2
              apply Subtype.ext; funext v
              obtain ⟨i, hi⟩ := (mem_tupleImage a v.1).1 v.2
              have := congrFun hfeq i
              convert this using 2 <;> exact Subtype.ext hi.symm
            have hsum_lhs : (∑ h : Va → β,
                @ite ℝ (∀ u : V', h ⟨u.1, hsub u.2⟩ = f' u) (Classical.propDecidable _)
                  (sol.pVar Va (card_tupleImage_pos (Nat.succ_pos _) a)
                    (le_trans (card_tupleImage_le a) j.isLt) h) 0) =
                ∑ h : Gext, sol.pVar Va (card_tupleImage_pos (Nat.succ_pos _) a)
                  (le_trans (card_tupleImage_le a) j.isLt) h.1 := by
              rw [← Finset.sum_subtype (Finset.univ.filter fun h : Va → β ↦
                  ∀ u : V', h ⟨u.1, hsub u.2⟩ = f' u) (fun _ ↦ by simp)]
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
            rw [hsum_lhs]; symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun h₁ _ h₂ _ h ↦ hemb_inj h)]
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              have hu : emb h ⟨u₀, hu₀_mem⟩ = y₀ := by
                have : (⟨u₀, hu₀_mem⟩ : C₀.varFinset) = ⟨t 1, h1_mem⟩ := Subtype.ext hu₀_eq
                rw [this, hemb_1, ← hy₀]
              simp only [hu, ↓reduceIte, qConstr]
              have hmem : (fun i ↦ emb h ⟨C₀.tuple i, C₀.tuple_mem_varFinset i⟩) ∈
                  (starStruct k B).rel C₀.sym := by
                refine (mem_starStruct_tupProj_iff k B j j' idx _).2
                  ⟨fun i ↦ h.1 ⟨a i, (mem_tupleImage a _).2 ⟨i, rfl⟩⟩, hemb_0 h, ?_⟩
                change emb h ⟨t 1, h1_mem⟩ = _
                rw [hemb_1 h]; congr 2; funext r
                rw [congrFun hb'_eq r]
                exact (h.2 ⟨a (idx r), (mem_tupleImage (a ∘ idx) _).2 ⟨r, rfl⟩⟩).symm
              simp only [hmem, ↓reduceIte]
              change starElemWeight sol (t 0) (emb h ⟨t 0, h0_mem⟩) = _
              rw [hemb_0 h, ha0]; exact starElemWeight_inl_inl sol j a h.1
            · intro g _ hnot
              split_ifs with hg
              · dsimp only [qConstr]; split_ifs with hmem
                · by_contra hne
                  obtain ⟨b, hb0, hb1⟩ := (mem_starStruct_tupProj_iff k B j j' idx _).1 hmem
                  change starElemWeight sol (t 0) (g ⟨t 0, h0_mem⟩) ≠ 0 at hne
                  change g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ at hb0
                  have hne1 : starElemWeight sol (t 0) (.inl ⟨j, b⟩) ≠ 0 := by rwa [← hb0]
                  rw [ha0] at hne1
                  obtain ⟨b₁, hb₁eq, hresp⟩ := starElemWeight_inl_ne_zero sol hne1
                  have hbeq : b₁ = b := eq_of_heq (Sigma.mk.inj (Sum.inl.inj hb₁eq)).2.symm
                  subst b₁
                  have hb1' : b ∘ idx = b' := by
                    have hg1 : g ⟨t 1, h1_mem⟩ = .inl ⟨j', b'⟩ := by
                      have : (⟨t 1, h1_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ :=
                        Subtype.ext hu₀_eq.symm
                      rw [this, hg, hy₀]
                    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb1.symm.trans hg1))).2
                  let h : Gext := ⟨liftToImage a b, fun u ↦ by
                    obtain ⟨r, hr⟩ := (mem_tupleImage (a ∘ idx) u.1).1 u.2
                    have h1 := liftToImage_apply hresp (idx r)
                    have h2 := liftToImage_apply hresp' r
                    have hu' : u = ⟨a (idx r), (mem_tupleImage (a ∘ idx) _).2 ⟨r, rfl⟩⟩ :=
                      Subtype.ext hr.symm
                    rw [hu']
                    change liftToImage a b ⟨a (idx r), _⟩ =
                      liftToImage (a ∘ idx) b' ⟨(a ∘ idx) r, _⟩
                    rw [h2, ← congrFun hb1' r]; exact h1⟩
                  apply hnot
                  refine Finset.mem_image.2 ⟨h, Finset.mem_univ _, funext fun v ↦ ?_⟩
                  obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff v.1).1 v.2
                  fin_cases i
                  · have hv : v = ⟨t 0, h0_mem⟩ := Subtype.ext hi.symm
                    rw [hv, hemb_0, hb0]; congr 2; funext r; exact liftToImage_apply hresp r
                  · have hv : v = ⟨t 1, h1_mem⟩ := Subtype.ext hi.symm
                    change g ⟨t 1, h1_mem⟩ = _ at hb1
                    rw [hv, hemb_1, hb1, hb1']
                · rfl
              · rfl
          · have hzero_lhs : starElemWeight sol u₀ y₀ = 0 := by
              by_contra hne; rw [hu₀_eq, ha1] at hne
              exact hvalid (starElemWeight_inl_ne_zero sol hne)
            rw [hzero_lhs]; symm
            refine Finset.sum_eq_zero fun g _ ↦ ?_
            split_ifs with hg
            · dsimp only [qConstr]; split_ifs with hmem
              · by_contra hne
                obtain ⟨b, hb0, hb1⟩ := (mem_starStruct_tupProj_iff k B j j' idx _).1 hmem
                change starElemWeight sol (t 0) (g ⟨t 0, h0_mem⟩) ≠ 0 at hne
                change g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ at hb0
                have hne1 : starElemWeight sol (t 0) (.inl ⟨j, b⟩) ≠ 0 := by rwa [← hb0]
                rw [ha0] at hne1
                obtain ⟨b₁, hb₁eq, hresp⟩ := starElemWeight_inl_ne_zero sol hne1
                have hbeq : b₁ = b := eq_of_heq (Sigma.mk.inj (Sum.inl.inj hb₁eq)).2.symm
                subst b₁
                have hg1 : g ⟨t 1, h1_mem⟩ = y₀ := by
                  have : (⟨t 1, h1_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ := Subtype.ext hu₀_eq.symm
                  rw [this, hg]
                exact hvalid ⟨b ∘ idx, hg1.symm.trans hb1,
                  fun r₁ r₂ hr ↦ hresp (idx r₁) (idx r₂) hr⟩
              · rfl
            · rfl
      | relProj R₀ j idx =>
        dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
          starSig_arity_relEq, starSig_arity_relProj] at t ht
        obtain ⟨a, haA, ha0, ha1⟩ := (mem_starStruct_relProj_iff k A R₀ j idx t).1 ht
        let cA : Constraint A := Constraint.mk R₀ a haA
        let C₀ : Constraint (starStruct k A) := Constraint.mk (.relProj R₀ j idx) t ht
        have hu₀_mem : u₀ ∈ C₀.varFinset := hu₀_mem
        change starElemWeight sol u₀ y₀ =
          ∑ g : C₀.varFinset → StarElem B k, if g ⟨u₀, hu₀_mem⟩ = y₀ then qConstr C₀ g else 0
        have h0_mem : t 0 ∈ C₀.varFinset := (C₀.mem_varFinset_iff (t 0)).2 ⟨(0 : Fin 2), rfl⟩
        have h1_mem : t 1 ∈ C₀.varFinset := (C₀.mem_varFinset_iff (t 1)).2 ⟨(1 : Fin 2), rfl⟩
        have ht01_ne : t 1 ≠ t 0 := by rw [ha0, ha1]; exact Sum.inl_ne_inr
        have hu₀_cases : u₀ = t 0 ∨ u₀ = t 1 := by
          obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff u₀).1 hu₀_mem
          fin_cases i
          · exact Or.inl hi.symm
          · exact Or.inr hi.symm
        rcases hu₀_cases with hu₀_eq | hu₀_eq
        · -- Case `u₀ = t 0 = .inr cA`
          by_cases hzero : starElemWeight sol u₀ y₀ = 0
          · rw [hzero]; symm
            refine Finset.sum_eq_zero fun g _ ↦ ?_
            split_ifs with hg
            · dsimp only [qConstr]; split_ifs
              · change starElemWeight sol (t 0) (g ⟨t 0, h0_mem⟩) = 0
                have hgt : g ⟨t 0, h0_mem⟩ = y₀ := by
                  have hsub : (⟨t 0, h0_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ :=
                    Subtype.ext hu₀_eq.symm
                  exact (congrArg g hsub).trans hg
                rw [hgt, ← hu₀_eq]; exact hzero
              · rfl
            · rfl
          · have hne' : starElemWeight sol (.inr cA) y₀ ≠ 0 := by rwa [← ha0, ← hu₀_eq]
            obtain ⟨tB, htB, hy₀, _⟩ := starElemWeight_inr_ne_zero sol hne'
            dsimp only [cA, Constraint.sym_mk] at tB htB hy₀
            change y₀ = .inr (Constraint.mk R₀ tB htB) at hy₀
            let g₀ : C₀.varFinset → StarElem B k :=
              fun v ↦ if v.1 = t 0 then .inr (Constraint.mk R₀ tB htB) else .inl ⟨j, tB ∘ idx⟩
            have hg₀_0 : g₀ ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R₀ tB htB) := by
              dsimp only [g₀]; simp only [↓reduceIte]; rfl
            have hg₀_1 : g₀ ⟨t 1, h1_mem⟩ = .inl ⟨j, tB ∘ idx⟩ := by
              dsimp only [g₀]; simp only [ht01_ne, ↓reduceIte]; rfl
            rw [Finset.sum_eq_single g₀]
            · have hg₀_u : g₀ ⟨u₀, hu₀_mem⟩ = y₀ := by
                have : (⟨u₀, hu₀_mem⟩ : C₀.varFinset) = ⟨t 0, h0_mem⟩ := Subtype.ext hu₀_eq
                rw [this, hg₀_0, ← hy₀]
              simp only [hg₀_u, ↓reduceIte, qConstr]
              have hmem : (fun i ↦ g₀ ⟨C₀.tuple i, C₀.tuple_mem_varFinset i⟩) ∈
                  (starStruct k B).rel C₀.sym :=
                (mem_starStruct_relProj_iff k B R₀ j idx _).2 ⟨tB, htB, hg₀_0, hg₀_1⟩
              simp only [hmem, ↓reduceIte]
              change starElemWeight sol u₀ y₀ = starElemWeight sol (t 0) (g₀ ⟨t 0, h0_mem⟩)
              rw [hu₀_eq, hg₀_0, hy₀]
            · intro g _ hne
              simp only [ite_eq_right_iff]; intro hg; dsimp only [qConstr]; split_ifs with hmem
              · obtain ⟨tB', htB', hb0, hb1⟩ := (mem_starStruct_relProj_iff k B R₀ j idx _).1 hmem
                have hg0 : g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R₀ tB htB) := by
                  have : (⟨t 0, h0_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ := Subtype.ext hu₀_eq.symm
                  rw [this, hg, hy₀]
                have htB_eq : tB' = tB := congrArg Subtype.val
                  (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hb0.symm.trans hg0))).2)
                subst htB_eq; exfalso; apply hne; funext v
                obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff v.1).1 v.2
                fin_cases i
                · have hv : v = ⟨t 0, h0_mem⟩ := Subtype.ext hi.symm; rw [hv, hg0, hg₀_0]
                · have hv : v = ⟨t 1, h1_mem⟩ := Subtype.ext hi.symm
                  change g ⟨t 1, h1_mem⟩ = _ at hb1
                  rw [hv, hb1, hg₀_1]
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
        · -- Case `u₀ = t 1 = .inl ⟨j, a ∘ idx⟩`
          by_cases hvalid : ∃ b' : Fin (j.val + 1) → β, y₀ = .inl ⟨j, b'⟩ ∧
              RespectsTuple (a ∘ idx) b'
          · obtain ⟨b', hy₀, hresp'⟩ := hvalid
            let V' := tupleImage (a ∘ idx)
            have hsub : V' ⊆ cA.varFinset := fun x hx ↦ by
              obtain ⟨r, hr⟩ := (mem_tupleImage (a ∘ idx) x).1 hx
              exact (cA.mem_varFinset_iff x).2 ⟨idx r, hr⟩
            let f' : V' → β := liftToImage (a ∘ idx) b'
            have hb'_eq : b' = fun r ↦ f' ⟨a (idx r), (mem_tupleImage (a ∘ idx) _).2 ⟨r, rfl⟩⟩ :=
              funext fun r ↦ (liftToImage_apply hresp' r).symm
            have hlhs : starElemWeight sol u₀ y₀ =
                sol.pVar V' (card_tupleImage_pos (Nat.succ_pos _) _)
                  (le_trans (card_tupleImage_le _) j.isLt) f' := by
              rw [hu₀_eq, ha1, hy₀, hb'_eq]; exact starElemWeight_inl_inl sol j (a ∘ idx) f'
            rw [hlhs, sol.sa3 cA V' hsub _ _ f', finSum_eq_sum]
            let Gext := {h : cA.varFinset → β //
              (∀ u : V', h ⟨u.1, hsub u.2⟩ = f' u) ∧
              (fun i ↦ h ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) ∈ B.rel R₀}
            let emb : Gext → (C₀.varFinset → StarElem B k) := fun h v ↦
              if v.1 = t 0 then
                .inr (Constraint.mk R₀ (fun i ↦ h.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) h.2.2)
              else .inl ⟨j, b'⟩
            have hemb_0 : ∀ h : Gext, emb h ⟨t 0, h0_mem⟩ =
                .inr (Constraint.mk R₀ (fun i ↦ h.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩)
                  h.2.2) := fun _ ↦ by dsimp only [emb]; simp only [↓reduceIte]; rfl
            have hemb_1 : ∀ h : Gext, emb h ⟨t 1, h1_mem⟩ = .inl ⟨j, b'⟩ := fun _ ↦ by
              dsimp only [emb]; simp only [ht01_ne, ↓reduceIte]; rfl
            have hemb_inj : Function.Injective emb := by
              intro h₁ h₂ heq
              have h0eq := congrFun heq ⟨t 0, h0_mem⟩
              rw [hemb_0, hemb_0] at h0eq
              have hfeq : (fun i ↦ h₁.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) =
                  (fun i ↦ h₂.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) :=
                congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h0eq)).2)
              apply Subtype.ext; funext v
              obtain ⟨i, hi⟩ := (cA.mem_varFinset_iff v.1).1 v.2
              have := congrFun hfeq i
              convert this using 2 <;> exact Subtype.ext hi.symm
            have hsum_lhs : (∑ h : cA.varFinset → β,
                @ite ℝ (∀ u : V', h ⟨u.1, hsub u.2⟩ = f' u) (Classical.propDecidable _)
                  (sol.pConstr cA h) 0) =
                ∑ h : Gext, sol.pConstr cA h.1 := by
              let S := Finset.univ.filter fun h : cA.varFinset → β ↦
                (∀ u : V', h ⟨u.1, hsub u.2⟩ = f' u) ∧
                (fun i ↦ h ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) ∈ B.rel R₀
              calc (∑ h : cA.varFinset → β,
                      @ite ℝ (∀ u : V', h ⟨u.1, hsub u.2⟩ = f' u) (Classical.propDecidable _)
                        (sol.pConstr cA h) 0)
                  = ∑ h ∈ S, sol.pConstr cA h := by
                    rw [← Finset.sum_subset (Finset.subset_univ S)]
                    · refine Finset.sum_congr rfl fun h hh ↦ by
                        simp [(Finset.mem_filter.1 hh).2.1]
                    · intro h _ hnot; split_ifs with h1
                      · exact sol.sa4 cA h fun hm ↦
                          hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hm⟩)
                      · rfl
                _ = ∑ h : Gext, sol.pConstr cA h.1 := by
                    rw [← Finset.sum_subtype S (fun _ ↦ by simp [S])]
            rw [hsum_lhs]; symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun h₁ _ h₂ _ h ↦ hemb_inj h)]
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              have hu : emb h ⟨u₀, hu₀_mem⟩ = y₀ := by
                have : (⟨u₀, hu₀_mem⟩ : C₀.varFinset) = ⟨t 1, h1_mem⟩ := Subtype.ext hu₀_eq
                rw [this, hemb_1, ← hy₀]
              simp only [hu, ↓reduceIte, qConstr]
              have hmem : (fun i ↦ emb h ⟨C₀.tuple i, C₀.tuple_mem_varFinset i⟩) ∈
                  (starStruct k B).rel C₀.sym := by
                refine (mem_starStruct_relProj_iff k B R₀ j idx _).2
                  ⟨fun i ↦ h.1 ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩, h.2.2, hemb_0 h, ?_⟩
                change emb h ⟨t 1, h1_mem⟩ = _
                rw [hemb_1 h]; congr 2; funext r
                rw [congrFun hb'_eq r]
                exact (h.2.1 ⟨a (idx r), (mem_tupleImage (a ∘ idx) _).2 ⟨r, rfl⟩⟩).symm
              simp only [hmem, ↓reduceIte]
              change starElemWeight sol (t 0) (emb h ⟨t 0, h0_mem⟩) = _
              rw [hemb_0 h, ha0]; exact starElemWeight_inr_inr sol cA h.1 h.2.2
            · intro g _ hnot
              split_ifs with hg
              · dsimp only [qConstr]; split_ifs with hmem
                · by_contra hne
                  obtain ⟨tB, htB, hb0, hb1⟩ := (mem_starStruct_relProj_iff k B R₀ j idx _).1 hmem
                  change starElemWeight sol (t 0) (g ⟨t 0, h0_mem⟩) ≠ 0 at hne
                  change g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R₀ tB htB) at hb0
                  have hne1 : starElemWeight sol (t 0) (.inr (Constraint.mk R₀ tB htB)) ≠ 0 := by
                    rwa [← hb0]
                  rw [ha0] at hne1
                  obtain ⟨tB₁, htB₁, hb₁eq, hresp⟩ := starElemWeight_inr_ne_zero sol hne1
                  have htBeq : tB₁ = tB :=
                    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hb₁eq)).2).symm
                  subst tB₁
                  have hb1' : tB ∘ idx = b' := by
                    have hg1 : g ⟨t 1, h1_mem⟩ = .inl ⟨j, b'⟩ := by
                      have : (⟨t 1, h1_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ :=
                        Subtype.ext hu₀_eq.symm
                      rw [this, hg, hy₀]
                    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb1.symm.trans hg1))).2
                  have hlift_eq : (fun i ↦ liftToVarFinset cA tB
                      ⟨cA.tuple i, cA.tuple_mem_varFinset i⟩) = tB :=
                    funext fun i ↦ liftToVarFinset_apply cA hresp i
                  let h : Gext := ⟨liftToVarFinset cA tB, fun u ↦ by
                    obtain ⟨r, hr⟩ := (mem_tupleImage (a ∘ idx) u.1).1 u.2
                    have h1 := liftToVarFinset_apply cA hresp (idx r)
                    have h2 := liftToImage_apply hresp' r
                    have hu' : u = ⟨a (idx r), (mem_tupleImage (a ∘ idx) _).2 ⟨r, rfl⟩⟩ :=
                      Subtype.ext hr.symm
                    rw [hu']
                    change liftToVarFinset cA tB ⟨cA.tuple (idx r), _⟩ =
                      liftToImage (a ∘ idx) b' ⟨(a ∘ idx) r, _⟩
                    rw [h2, ← congrFun hb1' r]; exact h1, hlift_eq.symm ▸ htB⟩
                  apply hnot
                  refine Finset.mem_image.2 ⟨h, Finset.mem_univ _, funext fun v ↦ ?_⟩
                  obtain ⟨i, hi⟩ := (C₀.mem_varFinset_iff v.1).1 v.2
                  fin_cases i
                  · have hv : v = ⟨t 0, h0_mem⟩ := Subtype.ext hi.symm
                    rw [hv, hemb_0, hb0]
                    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext hlift_eq)))
                  · have hv : v = ⟨t 1, h1_mem⟩ := Subtype.ext hi.symm
                    change g ⟨t 1, h1_mem⟩ = _ at hb1
                    rw [hv, hemb_1, hb1, hb1']
                · rfl
              · rfl
          · have hzero_lhs : starElemWeight sol u₀ y₀ = 0 := by
              by_contra hne; rw [hu₀_eq, ha1] at hne
              exact hvalid (starElemWeight_inl_ne_zero sol hne)
            rw [hzero_lhs]; symm
            refine Finset.sum_eq_zero fun g _ ↦ ?_
            split_ifs with hg
            · dsimp only [qConstr]; split_ifs with hmem
              · by_contra hne
                obtain ⟨tB, htB, hb0, hb1⟩ := (mem_starStruct_relProj_iff k B R₀ j idx _).1 hmem
                change starElemWeight sol (t 0) (g ⟨t 0, h0_mem⟩) ≠ 0 at hne
                change g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R₀ tB htB) at hb0
                have hne1 : starElemWeight sol (t 0) (.inr (Constraint.mk R₀ tB htB)) ≠ 0 := by
                  rwa [← hb0]
                rw [ha0] at hne1
                obtain ⟨tB₁, _, hb₁eq, hresp⟩ := starElemWeight_inr_ne_zero sol hne1
                have htBeq : tB₁ = tB :=
                  congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hb₁eq)).2).symm
                subst tB₁
                have hg1 : g ⟨t 1, h1_mem⟩ = y₀ := by
                  have : (⟨t 1, h1_mem⟩ : C₀.varFinset) = ⟨u₀, hu₀_mem⟩ := Subtype.ext hu₀_eq.symm
                  rw [this, hg]
                exact hvalid ⟨tB ∘ idx, hg1.symm.trans hb1,
                  fun r₁ r₂ hr ↦ hresp (idx r₁) (idx r₂) hr⟩
              · rfl
            · rfl
    sa4 := fun C g hnot ↦ by dsimp only [qConstr]; simp [hnot]
  }⟩

/-! ### Reverse direction of Lemma `le:starkSherali`: `SA^1(A*_k, B*_k) → SA^k(A, B)` -/

private noncomputable def starSingleVal {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β}
    (q : SASolution 1 (starStruct k A) (starStruct k B))
    (x : StarElem A k) (y : StarElem B k) : ℝ :=
  q.pVar {x} (by simp) (by simp) (fun _ ↦ y)

private lemma starSingleVal_eq_unary {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β}
    (q : SASolution 1 (starStruct k A) (starStruct k B))
    (C : Constraint (starStruct k A)) (h1 : (starSig σ k).arity C.sym = 1)
    (x : StarElem A k) (hx : C.tuple ⟨0, by rw [h1]; decide⟩ = x) (y : StarElem B k) :
    starSingleVal q x y = q.pConstr C (fun _ ↦ y) := by
  classical
  have hmem : x ∈ C.varFinset := (C.mem_varFinset_iff x).2 ⟨⟨0, by rw [h1]; decide⟩, hx⟩
  have hsub : ({x} : Finset _) ⊆ C.varFinset := Finset.singleton_subset_iff.2 hmem
  have hsa3 := q.sa3 C {x} hsub (by simp) (by simp) (fun _ ↦ y)
  rw [finSum_eq_sum] at hsa3
  change starSingleVal q x y = _ at hsa3
  rw [hsa3]
  rw [Finset.sum_eq_single (fun _ ↦ y)]
  · simp
  · intro g _ hne
    simp only [ite_eq_right_iff]; intro hall; exfalso; apply hne; funext v
    obtain ⟨i, hi⟩ := (C.mem_varFinset_iff v.1).1 v.2
    have hi0 : i = ⟨0, by rw [h1]; decide⟩ := Fin.ext (by omega)
    have hv : v = ⟨x, hmem⟩ := Subtype.ext (hi.symm.trans (hi0 ▸ hx))
    rw [hv]; exact hall ⟨x, Finset.mem_singleton_self x⟩
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma starSingleVal_inl_support {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β}
    (q : SASolution 1 (starStruct k A) (starStruct k B))
    (j : Fin k) (a : Fin (j.val + 1) → α) (y : StarElem B k)
    (hne : starSingleVal q (.inl ⟨j, a⟩) y ≠ 0) :
    ∃ b : Fin (j.val + 1) → β, y = .inl ⟨j, b⟩ ∧ RespectsTuple a b := by
  classical
  let C₀ : Constraint (starStruct k A) :=
    Constraint.mk (.tupEq j ∅) (fun _ ↦ .inl ⟨j, a⟩)
      ((mem_starStruct_tupEq_iff k A j ∅ _).2 ⟨a, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩)
  have hne0 : q.pConstr C₀ (fun _ ↦ y) ≠ 0 := by
    rwa [← starSingleVal_eq_unary q C₀ rfl (.inl ⟨j, a⟩) rfl y]
  have hmem0 : (fun _ : Fin 1 ↦ y) ∈ (starStruct k B).rel (.tupEq j ∅) := by
    by_contra hnot; exact hne0 (q.sa4 C₀ (fun _ ↦ y) hnot)
  obtain ⟨b, hb, _⟩ := (mem_starStruct_tupEq_iff k B j ∅ _).1 hmem0
  refine ⟨b, hb, fun i₁ i₂ ha ↦ ?_⟩
  let S : Finset (Fin (j.val + 1)) := {i₁, i₂}
  have hS : ∀ r ∈ S, ∀ r' ∈ S, a r = a r' := by
    intro r hr r' hr'
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr hr'
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
    · rfl
    · exact ha
    · exact ha.symm
    · rfl
  let CS : Constraint (starStruct k A) :=
    Constraint.mk (.tupEq j S) (fun _ ↦ .inl ⟨j, a⟩)
      ((mem_starStruct_tupEq_iff k A j S _).2 ⟨a, rfl, hS⟩)
  have hneS : q.pConstr CS (fun _ ↦ y) ≠ 0 := by
    rwa [← starSingleVal_eq_unary q CS rfl (.inl ⟨j, a⟩) rfl y]
  have hmemS : (fun _ : Fin 1 ↦ y) ∈ (starStruct k B).rel (.tupEq j S) := by
    by_contra hnot; exact hneS (q.sa4 CS (fun _ ↦ y) hnot)
  obtain ⟨b', hb', hbS⟩ := (mem_starStruct_tupEq_iff k B j S _).1 hmemS
  have hbb : b' = b := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb'.symm.trans hb))).2
  subst hbb
  exact hbS i₁ (by simp [S]) i₂ (by simp [S])

private lemma starSingleVal_inr_support {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β}
    (q : SASolution 1 (starStruct k A) (starStruct k B))
    (c : Constraint A) (y : StarElem B k)
    (hne : starSingleVal q (.inr c) y ≠ 0) :
    ∃ (b : Fin (σ.arity c.sym) → β) (hb : b ∈ B.rel c.sym),
      y = .inr (Constraint.mk c.sym b hb) ∧ RespectsTuple c.tuple b := by
  classical
  rcases c with ⟨R, ⟨a, ha⟩⟩
  let cA : Constraint A := Constraint.mk R a ha
  let C₀ : Constraint (starStruct k A) :=
    Constraint.mk (.relEq R ∅) (fun _ ↦ .inr cA)
      ((mem_starStruct_relEq_iff k A R ∅ _).2 ⟨a, ha, rfl,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩)
  have hne0 : q.pConstr C₀ (fun _ ↦ y) ≠ 0 := by
    rwa [← starSingleVal_eq_unary q C₀ rfl (.inr cA) rfl y]
  have hmem0 : (fun _ : Fin 1 ↦ y) ∈ (starStruct k B).rel (.relEq R ∅) := by
    by_contra hnot; exact hne0 (q.sa4 C₀ (fun _ ↦ y) hnot)
  obtain ⟨b, hbB, hb, _⟩ := (mem_starStruct_relEq_iff k B R ∅ _).1 hmem0
  refine ⟨b, hbB, hb, ?_⟩
  intro i₁ i₂ haeq
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at i₁ i₂ haeq ⊢
  let S : Finset (Fin (σ.arity R)) := {i₁, i₂}
  have hS : ∀ r ∈ S, ∀ r' ∈ S, a r = a r' := by
    intro r hr r' hr'
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr hr'
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
    · rfl
    · exact haeq
    · exact haeq.symm
    · rfl
  let CS : Constraint (starStruct k A) :=
    Constraint.mk (.relEq R S) (fun _ ↦ .inr cA)
      ((mem_starStruct_relEq_iff k A R S _).2 ⟨a, ha, rfl, hS⟩)
  have hneS : q.pConstr CS (fun _ ↦ y) ≠ 0 := by
    rwa [← starSingleVal_eq_unary q CS rfl (.inr cA) rfl y]
  have hmemS : (fun _ : Fin 1 ↦ y) ∈ (starStruct k B).rel (.relEq R S) := by
    by_contra hnot; exact hneS (q.sa4 CS (fun _ ↦ y) hnot)
  obtain ⟨b', hbB', hb', hbS⟩ := (mem_starStruct_relEq_iff k B R S _).1 hmemS
  have hbb : b' = b :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hb'.symm.trans hb))).2)
  subst hbb
  exact hbS i₁ (by simp [S]) i₂ (by simp [S])

private lemma starSingleVal_tupProj_marginal {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] [DecidableEq β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β}
    (q : SASolution 1 (starStruct k A) (starStruct k B))
    (j j' : Fin k) (a : Fin (j.val + 1) → α)
    (idx : Fin (j'.val + 1) → Fin (j.val + 1)) (b' : Fin (j'.val + 1) → β) :
    starSingleVal q (.inl ⟨j', a ∘ idx⟩) (.inl ⟨j', b'⟩) =
      ∑ b : Fin (j.val + 1) → β,
        if b ∘ idx = b' then starSingleVal q (.inl ⟨j, a⟩) (.inl ⟨j, b⟩) else 0 := by
  classical
  let t : Fin 2 → StarElem A k := ![.inl ⟨j, a⟩, .inl ⟨j', a ∘ idx⟩]
  have ht : t ∈ (starStruct k A).rel (.tupProj j j' idx) :=
    (mem_starStruct_tupProj_iff k A j j' idx t).2 ⟨a, rfl, rfl⟩
  let C : Constraint (starStruct k A) := Constraint.mk (.tupProj j j' idx) t ht
  have h0_mem : t 0 ∈ C.varFinset := (C.mem_varFinset_iff (t 0)).2 ⟨(0 : Fin 2), rfl⟩
  have h1_mem : t 1 ∈ C.varFinset := (C.mem_varFinset_iff (t 1)).2 ⟨(1 : Fin 2), rfl⟩
  have hval0 : ∀ b : Fin (j.val + 1) → β,
      starSingleVal q (.inl ⟨j, a⟩) (.inl ⟨j, b⟩) =
        ∑ g : C.varFinset → StarElem B k,
          if g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ ∧ g ⟨t 1, h1_mem⟩ = .inl ⟨j', b ∘ idx⟩ then
            q.pConstr C g else 0 := by
    intro b
    have hsa3 := q.sa3 C {t 0} (Finset.singleton_subset_iff.2 h0_mem)
      (by simp) (by simp) (fun _ ↦ .inl ⟨j, b⟩)
    rw [finSum_eq_sum] at hsa3
    change starSingleVal q (.inl ⟨j, a⟩) (.inl ⟨j, b⟩) = _ at hsa3
    rw [hsa3]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hcond : (∀ u : ({t 0} : Finset _), g ⟨u.1, Finset.singleton_subset_iff.2 h0_mem u.2⟩ =
        .inl ⟨j, b⟩) ↔ g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ := by
      refine ⟨fun h ↦ h ⟨t 0, Finset.mem_singleton_self _⟩, fun h u ↦ ?_⟩
      have hu : u = ⟨t 0, Finset.mem_singleton_self _⟩ :=
        Subtype.ext (Finset.mem_singleton.1 u.2)
      subst hu; exact h
    split_ifs with h1 h2 h2
    · rfl
    · refine q.sa4 C g fun hmem ↦ ?_
      obtain ⟨b₁, hb0, hb1⟩ := (mem_starStruct_tupProj_iff k B j j' idx _).1 hmem
      have hg0 : g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ := hcond.1 h1
      have hbeq : b₁ = b := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb0.symm.trans hg0))).2
      subst hbeq; exact h2 ⟨hg0, hb1⟩
    · exact (h1 (hcond.2 h2.1)).elim
    · rfl
  have hval1 : starSingleVal q (.inl ⟨j', a ∘ idx⟩) (.inl ⟨j', b'⟩) =
      ∑ g : C.varFinset → StarElem B k,
        if g ⟨t 1, h1_mem⟩ = .inl ⟨j', b'⟩ then q.pConstr C g else 0 := by
    have hsa3 := q.sa3 C {t 1} (Finset.singleton_subset_iff.2 h1_mem)
      (by simp) (by simp) (fun _ ↦ .inl ⟨j', b'⟩)
    rw [finSum_eq_sum] at hsa3
    change starSingleVal q (.inl ⟨j', a ∘ idx⟩) (.inl ⟨j', b'⟩) = _ at hsa3
    rw [hsa3]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hcond : (∀ u : ({t 1} : Finset _), g ⟨u.1, Finset.singleton_subset_iff.2 h1_mem u.2⟩ =
        .inl ⟨j', b'⟩) ↔ g ⟨t 1, h1_mem⟩ = .inl ⟨j', b'⟩ := by
      refine ⟨fun h ↦ h ⟨t 1, Finset.mem_singleton_self _⟩, fun h u ↦ ?_⟩
      have hu : u = ⟨t 1, Finset.mem_singleton_self _⟩ :=
        Subtype.ext (Finset.mem_singleton.1 u.2)
      subst hu; exact h
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hcond.1 h1)).elim
    · exact (h1 (hcond.2 h2)).elim
    · rfl
  rw [hval1]; simp_rw [hval0]
  have hrew : ∀ b : Fin (j.val + 1) → β,
      (if b ∘ idx = b' then
        ∑ g : C.varFinset → StarElem B k,
          if g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ ∧ g ⟨t 1, h1_mem⟩ = .inl ⟨j', b ∘ idx⟩ then
            q.pConstr C g else 0
      else 0) =
      ∑ g : C.varFinset → StarElem B k,
        if b ∘ idx = b' ∧ g ⟨t 0, h0_mem⟩ = .inl ⟨j, b⟩ ∧ g ⟨t 1, h1_mem⟩ = .inl ⟨j', b'⟩ then
          q.pConstr C g else 0 := by
    intro b; split_ifs with hbi
    · refine Finset.sum_congr rfl fun g _ ↦ by simp [hbi]
    · symm; refine Finset.sum_eq_zero fun g _ ↦ by simp [hbi]
  simp_rw [hrew]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg1 : g ⟨t 1, h1_mem⟩ = .inl ⟨j', b'⟩
  · by_cases hmem : (fun i ↦ g ⟨C.tuple i, C.tuple_mem_varFinset i⟩) ∈
        (starStruct k B).rel (.tupProj j j' idx)
    · obtain ⟨b₀, hb0, hb1⟩ := (mem_starStruct_tupProj_iff k B j j' idx _).1 hmem
      have hb0' : g ⟨t 0, h0_mem⟩ = .inl ⟨j, b₀⟩ := hb0
      have hb1' : g ⟨t 1, h1_mem⟩ = .inl ⟨j', b₀ ∘ idx⟩ := hb1
      have hb0_idx : b₀ ∘ idx = b' :=
        eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb1'.symm.trans hg1))).2
      symm; rw [Finset.sum_eq_single b₀]
      · split_ifs with h1
        · rfl
        · exact (h1 ⟨hb0_idx, hb0', hg1⟩).elim
      · intro b _ hne; simp only [ite_eq_right_iff]; rintro ⟨_, hgb0, _⟩
        exact (hne (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb0'.symm.trans hgb0))).2).symm).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [q.sa4 C g hmem]; simp
  · simp [hg1]

private lemma starSingleVal_relProj_marginal {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] [DecidableEq β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β}
    (q : SASolution 1 (starStruct k A) (starStruct k B))
    (c : Constraint A) (j : Fin k)
    (idx : Fin (j.val + 1) → Fin (σ.arity c.sym)) (b' : Fin (j.val + 1) → β) :
    starSingleVal q (.inl ⟨j, c.tuple ∘ idx⟩) (.inl ⟨j, b'⟩) =
      ∑ b : {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym},
        if b.1 ∘ idx = b' then
          starSingleVal q (.inr c) (.inr (Constraint.mk c.sym b.1 b.2))
        else 0 := by
  classical
  rcases c with ⟨R, ⟨a, ha⟩⟩
  let cA : Constraint A := Constraint.mk R a ha
  let t : Fin 2 → StarElem A k := ![.inr cA, .inl ⟨j, a ∘ idx⟩]
  have ht : t ∈ (starStruct k A).rel (.relProj R j idx) :=
    (mem_starStruct_relProj_iff k A R j idx t).2 ⟨a, ha, rfl, rfl⟩
  let C : Constraint (starStruct k A) := Constraint.mk (.relProj R j idx) t ht
  have h0_mem : t 0 ∈ C.varFinset := (C.mem_varFinset_iff (t 0)).2 ⟨(0 : Fin 2), rfl⟩
  have h1_mem : t 1 ∈ C.varFinset := (C.mem_varFinset_iff (t 1)).2 ⟨(1 : Fin 2), rfl⟩
  have hval0 : ∀ b : {t : Fin (σ.arity R) → β // t ∈ B.rel R},
      starSingleVal q (.inr cA) (.inr (Constraint.mk R b.1 b.2)) =
        ∑ g : C.varFinset → StarElem B k,
          if g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R b.1 b.2) ∧
              g ⟨t 1, h1_mem⟩ = .inl ⟨j, b.1 ∘ idx⟩ then
            q.pConstr C g else 0 := by
    intro b
    have hsa3 := q.sa3 C {t 0} (Finset.singleton_subset_iff.2 h0_mem)
      (by simp) (by simp) (fun _ ↦ .inr (Constraint.mk R b.1 b.2))
    rw [finSum_eq_sum] at hsa3
    change starSingleVal q (.inr cA) (.inr (Constraint.mk R b.1 b.2)) = _ at hsa3
    rw [hsa3]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hcond : (∀ u : ({t 0} : Finset _), g ⟨u.1, Finset.singleton_subset_iff.2 h0_mem u.2⟩ =
        .inr (Constraint.mk R b.1 b.2)) ↔
        g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R b.1 b.2) := by
      refine ⟨fun h ↦ h ⟨t 0, Finset.mem_singleton_self _⟩, fun h u ↦ ?_⟩
      have hu : u = ⟨t 0, Finset.mem_singleton_self _⟩ :=
        Subtype.ext (Finset.mem_singleton.1 u.2)
      subst hu; exact h
    split_ifs with h1 h2 h2
    · rfl
    · refine q.sa4 C g fun hmem ↦ ?_
      obtain ⟨b₁, hb₁, hb0, hb1⟩ := (mem_starStruct_relProj_iff k B R j idx _).1 hmem
      have hg0 : g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R b.1 b.2) := hcond.1 h1
      have hbeq : b₁ = b.1 :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hb0.symm.trans hg0))).2)
      subst hbeq; exact h2 ⟨hg0, hb1⟩
    · exact (h1 (hcond.2 h2.1)).elim
    · rfl
  have hval1 : starSingleVal q (.inl ⟨j, a ∘ idx⟩) (.inl ⟨j, b'⟩) =
      ∑ g : C.varFinset → StarElem B k,
        if g ⟨t 1, h1_mem⟩ = .inl ⟨j, b'⟩ then q.pConstr C g else 0 := by
    have hsa3 := q.sa3 C {t 1} (Finset.singleton_subset_iff.2 h1_mem)
      (by simp) (by simp) (fun _ ↦ .inl ⟨j, b'⟩)
    rw [finSum_eq_sum] at hsa3
    change starSingleVal q (.inl ⟨j, a ∘ idx⟩) (.inl ⟨j, b'⟩) = _ at hsa3
    rw [hsa3]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hcond : (∀ u : ({t 1} : Finset _), g ⟨u.1, Finset.singleton_subset_iff.2 h1_mem u.2⟩ =
        .inl ⟨j, b'⟩) ↔ g ⟨t 1, h1_mem⟩ = .inl ⟨j, b'⟩ := by
      refine ⟨fun h ↦ h ⟨t 1, Finset.mem_singleton_self _⟩, fun h u ↦ ?_⟩
      have hu : u = ⟨t 1, Finset.mem_singleton_self _⟩ :=
        Subtype.ext (Finset.mem_singleton.1 u.2)
      subst hu; exact h
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hcond.1 h1)).elim
    · exact (h1 (hcond.2 h2)).elim
    · rfl
  change starSingleVal q (.inl ⟨j, a ∘ idx⟩) (.inl ⟨j, b'⟩) =
    ∑ b : {t : Fin (σ.arity R) → β // t ∈ B.rel R},
      if b.1 ∘ idx = b' then
        starSingleVal q (.inr cA) (.inr (Constraint.mk R b.1 b.2))
      else 0
  rw [hval1]
  have hrhs_rew : (∑ b : {t : Fin (σ.arity R) → β // t ∈ B.rel R},
      if b.1 ∘ idx = b' then
        starSingleVal q (.inr cA) (.inr (Constraint.mk R b.1 b.2))
      else 0) =
      ∑ b : {t : Fin (σ.arity R) → β // t ∈ B.rel R},
        ∑ g : C.varFinset → StarElem B k,
          if b.1 ∘ idx = b' ∧ g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R b.1 b.2) ∧
              g ⟨t 1, h1_mem⟩ = .inl ⟨j, b'⟩ then
            q.pConstr C g else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hval0 b]
    split_ifs with hbi
    · refine Finset.sum_congr rfl fun g _ ↦ by
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 ⟨hbi, h1.1, hbi ▸ h1.2⟩).elim
        · exact (h1 ⟨h2.2.1, hbi.symm ▸ h2.2.2⟩).elim
        · rfl
    · symm; refine Finset.sum_eq_zero fun g _ ↦ by simp [hbi]
  rw [hrhs_rew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg1 : g ⟨t 1, h1_mem⟩ = (.inl ⟨j, b'⟩ : StarElem B k)
  · by_cases hmem : (fun i ↦ g ⟨C.tuple i, C.tuple_mem_varFinset i⟩) ∈
        (starStruct k B).rel (.relProj R j idx)
    · obtain ⟨b₀, hb₀, hb0, hb1⟩ := (mem_starStruct_relProj_iff k B R j idx _).1 hmem
      have hb0' : g ⟨t 0, h0_mem⟩ = .inr (Constraint.mk R b₀ hb₀) := hb0
      have hb1' : g ⟨t 1, h1_mem⟩ = .inl ⟨j, b₀ ∘ idx⟩ := hb1
      have hb0_idx : b₀ ∘ idx = b' :=
        eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hb1'.symm.trans hg1))).2
      symm; rw [Finset.sum_eq_single (⟨b₀, hb₀⟩ : {t // t ∈ B.rel R})]
      · split_ifs with h1
        · rfl
        · exact (h1 ⟨hb0_idx, hb0', hg1⟩).elim
      · intro b _ hne; simp only [ite_eq_right_iff]; rintro ⟨_, hgb0, _⟩
        have hbeq : b₀ = b.1 :=
          congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hb0'.symm.trans hgb0))).2)
        exact (hne (Subtype.ext hbeq.symm)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [q.sa4 C g hmem]; simp
  · simp [hg1]

private lemma star_sa1_to_sa {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ}
    {A : RelStruct σ α} {B : RelStruct σ β}
    (q : SASolution 1 (starStruct k A) (starStruct k B)) :
    SAFeasible k A B := by
  classical
  rw [saFeasible_iff]
  let enumV : ∀ (V : Finset α) (h1 : 1 ≤ V.card), Fin (V.card - 1 + 1) ≃ V := fun V h1 ↦
    (Fintype.equivFinOfCardEq (by simp; omega : Fintype.card V = V.card - 1 + 1)).symm
  let pVar : ∀ (V : Finset α) (h1 : 1 ≤ V.card) (hkV : V.card ≤ k), (V → β) → ℝ :=
    fun V h1 hkV f ↦
      let jV : Fin k := ⟨V.card - 1, by omega⟩
      let aV : Fin (jV.val + 1) → α := fun i ↦ (enumV V h1 i).1
      starSingleVal q (.inl ⟨jV, aV⟩) (.inl ⟨jV, fun i ↦ f (enumV V h1 i)⟩)
  let pConstr : ∀ (c : Constraint A), (c.varFinset → β) → ℝ := fun c f ↦
    if hf : (fun i ↦ f ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym then
      starSingleVal q (.inr c) (.inr (Constraint.mk c.sym _ hf))
    else 0
  refine ⟨{
    pVar := pVar
    pConstr := pConstr
    pVar_mem_Icc := fun _ _ _ _ ↦ q.pVar_mem_Icc _ _ _ _
    pConstr_mem_Icc := fun _ _ ↦ by
      dsimp only [pConstr]; split_ifs
      · exact q.pVar_mem_Icc _ _ _ _
      · exact ⟨le_rfl, zero_le_one⟩
    sa1 := fun V h1 hkV ↦ by
      let jV : Fin k := ⟨V.card - 1, by omega⟩
      let aV : Fin (jV.val + 1) → α := fun i ↦ (enumV V h1 i).1
      let xV : StarElem A k := .inl ⟨jV, aV⟩
      have hq1 := q.sa1 ({xV} : Finset (StarElem A k)) (by simp) (by simp)
      rw [finSum_eq_sum] at hq1 ⊢
      let e1 : (({xV} : Finset (StarElem A k)) → StarElem B k) ≃ StarElem B k :=
        { toFun := fun g ↦ g ⟨xV, Finset.mem_singleton_self xV⟩
          invFun := fun y _ ↦ y
          left_inv := fun g ↦ funext fun u ↦ by
            have hu : u = ⟨xV, Finset.mem_singleton_self xV⟩ :=
              Subtype.ext (Finset.mem_singleton.1 u.2)
            rw [hu]
          right_inv := fun _ ↦ rfl }
      have hsum_y : ∑ y : StarElem B k, starSingleVal q xV y = 1 := by
        rw [← hq1]; symm
        exact Fintype.sum_equiv e1 _ _ fun g ↦ by
          change q.pVar _ _ _ g = q.pVar _ _ _ (fun _ ↦ g ⟨xV, Finset.mem_singleton_self xV⟩)
          congr 1; funext u
          have hu : u = ⟨xV, Finset.mem_singleton_self xV⟩ :=
            Subtype.ext (Finset.mem_singleton.1 u.2)
          rw [hu]
      rw [← hsum_y]
      let emb : (V → β) → StarElem B k := fun f ↦ .inl ⟨jV, fun i ↦ f (enumV V h1 i)⟩
      have hemb_inj : Function.Injective emb := by
        intro f₁ f₂ h
        have hb : (fun i ↦ f₁ (enumV V h1 i)) = (fun i ↦ f₂ (enumV V h1 i)) :=
          eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
        funext u; simpa using congrFun hb ((enumV V h1).symm u)
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun f₁ _ f₂ _ h ↦ hemb_inj h)]
      · intro y _ hy
        by_contra hne
        obtain ⟨b, rfl, _⟩ := starSingleVal_inl_support q jV aV y hne
        apply hy
        refine Finset.mem_image.2 ⟨fun u ↦ b ((enumV V h1).symm u), Finset.mem_univ _, ?_⟩
        exact congrArg (fun f : Fin (jV.val + 1) → β ↦ (Sum.inl ⟨jV, f⟩ : StarElem B k))
          (funext fun i ↦ congrArg b ((enumV V h1).symm_apply_apply i))
    sa2 := fun U V hUV hU1 hUk hV1 hVk f ↦ by
      let jU : Fin k := ⟨U.card - 1, by omega⟩
      let jV : Fin k := ⟨V.card - 1, by omega⟩
      let aU : Fin (jU.val + 1) → α := fun i ↦ (enumV U hU1 i).1
      let aV : Fin (jV.val + 1) → α := fun i ↦ (enumV V hV1 i).1
      let idx : Fin (jU.val + 1) → Fin (jV.val + 1) :=
        fun r ↦ (enumV V hV1).symm ⟨(enumV U hU1 r).1, hUV (enumV U hU1 r).2⟩
      have ha_comp : aV ∘ idx = aU := funext fun r ↦ by simp [aV, aU, idx]
      have hmarg := starSingleVal_tupProj_marginal q jV jU aV idx (fun r ↦ f (enumV U hU1 r))
      rw [ha_comp] at hmarg
      change starSingleVal q (.inl ⟨jU, aU⟩) (.inl ⟨jU, fun r ↦ f (enumV U hU1 r)⟩) = _
      rw [hmarg, finSum_eq_sum]
      let eB : (Fin (jV.val + 1) → β) ≃ (V → β) :=
        Equiv.arrowCongr (enumV V hV1) (Equiv.refl β)
      refine Fintype.sum_equiv eB _ _ fun b ↦ ?_
      have hcond : (b ∘ idx = fun r ↦ f (enumV U hU1 r)) ↔
          (∀ u : U, eB b ⟨u.1, hUV u.2⟩ = f u) := by
        refine ⟨fun h u ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
        · simpa [eB, idx] using congrFun h ((enumV U hU1).symm u)
        · simpa [eB, idx] using h (enumV U hU1 r)
      split_ifs with h1 h2 h2
      · dsimp only [pVar]; congr 3; simp [eB]
      · exact (h2 (hcond.1 h1)).elim
      · exact (h1 (hcond.2 h2)).elim
      · rfl
    sa3 := fun c U hUc hU1 hUk f ↦ by
      let jU : Fin k := ⟨U.card - 1, by omega⟩
      let aU : Fin (jU.val + 1) → α := fun i ↦ (enumV U hU1 i).1
      let idx : Fin (jU.val + 1) → Fin (σ.arity c.sym) :=
        fun r ↦ ((c.mem_varFinset_iff (aU r)).1 (hUc (enumV U hU1 r).2)).choose
      have ha_comp : c.tuple ∘ idx = aU := funext fun r ↦
        ((c.mem_varFinset_iff (aU r)).1 (hUc (enumV U hU1 r).2)).choose_spec
      have hmarg := starSingleVal_relProj_marginal q c jU idx (fun r ↦ f (enumV U hU1 r))
      rw [ha_comp] at hmarg
      change starSingleVal q (.inl ⟨jU, aU⟩) (.inl ⟨jU, fun r ↦ f (enumV U hU1 r)⟩) = _
      rw [hmarg, finSum_eq_sum]
      let S : Finset (c.varFinset → β) :=
        Finset.univ.filter fun g ↦
          (∀ u : U, g ⟨u.1, hUc u.2⟩ = f u) ∧
          (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∈ B.rel c.sym
      have hrhs : (∑ g : c.varFinset → β,
          @ite ℝ (∀ u : U, g ⟨u.1, hUc u.2⟩ = f u) (Classical.propDecidable _) (pConstr c g) 0) =
          ∑ g ∈ S, pConstr c g := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun g hg ↦ by simp [(Finset.mem_filter.1 hg).2.1]
        · intro g _ hnot; split_ifs with h1
          · have h2 : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) ∉ B.rel c.sym :=
              fun hm ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hm⟩)
            dsimp only [pConstr]; simp [h2]
          · rfl
      refine Eq.trans ?_ hrhs.symm
      let emb : {g : c.varFinset → β // g ∈ S} →
          {t : Fin (σ.arity c.sym) → β // t ∈ B.rel c.sym} :=
        fun g ↦ ⟨fun i ↦ g.1 ⟨c.tuple i, c.tuple_mem_varFinset i⟩, (Finset.mem_filter.1 g.2).2.2⟩
      have hemb_inj : Function.Injective emb := by
        intro g₁ g₂ h
        have hval := congrArg Subtype.val h
        apply Subtype.ext; funext v
        obtain ⟨i, hi⟩ := (c.mem_varFinset_iff v.1).1 v.2
        have hv : v = ⟨c.tuple i, c.tuple_mem_varFinset i⟩ := Subtype.ext hi.symm
        rw [hv]; exact congrFun hval i
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun g₁ _ g₂ _ h ↦ hemb_inj h), ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hgi : (emb g).1 ∘ idx = fun r ↦ f (enumV U hU1 r) := by
          funext r
          have h1 := (Finset.mem_filter.1 g.2).2.1 (enumV U hU1 r)
          have h2 : c.tuple (idx r) = (enumV U hU1 r).1 := congrFun ha_comp r
          have hu : (⟨c.tuple (idx r), c.tuple_mem_varFinset (idx r)⟩ : c.varFinset) =
              ⟨(enumV U hU1 r).1, hUc (enumV U hU1 r).2⟩ := Subtype.ext h2
          exact (congrArg g.1 hu).trans h1
        split_ifs with h1
        · simp only [pConstr, (Finset.mem_filter.1 g.2).2.2, ↓reduceDIte]; rfl
        · exact (h1 hgi).elim
      · intro b _ hnot
        split_ifs with hbi
        · by_contra hne
          obtain ⟨b₁, hb₁, heq_b, hresp⟩ :=
            starSingleVal_inr_support q c (.inr (Constraint.mk c.sym b.1 b.2)) hne
          have hbeq : b₁ = b.1 :=
            congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq_b)).2).symm
          subst hbeq
          let g : c.varFinset → β := liftToVarFinset c b.1
          have hg_comp : (fun i ↦ g ⟨c.tuple i, c.tuple_mem_varFinset i⟩) = b.1 :=
            funext fun i ↦ liftToVarFinset_apply c hresp i
          have hg_ext : ∀ u : U, g ⟨u.1, hUc u.2⟩ = f u := by
            intro u
            let r := (enumV U hU1).symm u
            have hr : c.tuple (idx r) = u.1 := by simpa [aU, r] using congrFun ha_comp r
            have h1 := liftToVarFinset_apply c hresp (idx r)
            have h2 := congrFun hbi r
            dsimp only [Function.comp_apply] at h2
            rw [h2] at h1
            have hu : (⟨u.1, hUc u.2⟩ : c.varFinset) =
                ⟨c.tuple (idx r), c.tuple_mem_varFinset (idx r)⟩ := Subtype.ext hr.symm
            rw [hu]; simpa [r] using h1
          have hgS : g ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hg_ext, hg_comp.symm ▸ b.2⟩
          apply hnot
          exact Finset.mem_image.2 ⟨⟨g, hgS⟩, Finset.mem_univ _, Subtype.ext hg_comp⟩
        · rfl
    sa4 := fun c f hnot ↦ by dsimp only [pConstr]; simp [hnot]
  }⟩

/-- **Lemma `le:starkSherali`** (`main.tex:294-296, 621-656`): for every `k ≥ 1`, `SA^k(A, B)` is
feasible if and only if `SA^1(A*_k, B*_k)` is feasible. -/
theorem saFeasible_iff_star_sa1 {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {k : ℕ} (hk : 1 ≤ k)
    (A : RelStruct σ α) (B : RelStruct σ β) :
    SAFeasible k A B ↔ SAFeasible 1 (starStruct k A) (starStruct k B) :=
  ⟨fun h ↦ by obtain ⟨sol⟩ := (saFeasible_iff k A B).1 h; exact sa_to_star_sa1 hk sol,
   fun h ↦ by obtain ⟨q⟩ := (saFeasible_iff 1 _ _).1 h; exact star_sa1_to_sa q⟩

end Papers.arxiv_2107_02956
