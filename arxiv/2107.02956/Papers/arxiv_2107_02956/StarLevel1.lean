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
import Mathlib.Tactic.Linarith

/-!
# Level-1 Star Fractional Isomorphism Equivalence

Formalizes the remark at `main.tex:354` showing that at level `k = 1`, `WLEquiv 1 A B`
(fractional isomorphism of `A*_1` and `B*_1`) is equivalent to `FractionalIso A B`.

## Main results

* `wlEquiv_one_iff_fractionalIso`: `WLEquiv 1 A B ↔ FractionalIso A B`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Syntactically typed wrappers for `starStruct 1` -/

private lemma fin1_eq_zero (i : Fin 1) : i = 0 := Subsingleton.elim i 0

private lemma fin_zero_add_one_eq (i : Fin ((0 : Fin 1).val + 1)) : i = (0 : Fin 1) :=
  Fin.ext (by omega)

private lemma fun_fin1_ext {α : Type*} {a b : Fin ((0 : Fin 1).val + 1) → α}
    (h : a (0 : Fin 1) = b (0 : Fin 1)) : a = b :=
  funext fun i ↦ by rw [fin_zero_add_one_eq i]; exact h

private def starRel {σ : RelSig.{u}} (R : StarRel σ 1) : (starSig σ 1).Rel := R

private def starInl {σ : RelSig.{u}} {δ : Type v} {D : RelStruct σ δ}
    (p : Σ j : Fin 1, Fin (j.val + 1) → δ) : StarElem D 1 := Sum.inl p

private def starInr {σ : RelSig.{u}} {δ : Type v} {D : RelStruct σ δ}
    (c : Constraint D) : StarElem D 1 := Sum.inr c

private def starIdx0 {σ : RelSig.{u}} (R : StarRel σ 1) :
    Fin ((starSig σ 1).arity (starRel R)) := ⟨0, (starSig σ 1).arity_pos (starRel R)⟩

private def starIdx1_tupProj {σ : RelSig.{u}}
    (idx : Fin ((0 : Fin 1).val + 1) → Fin ((0 : Fin 1).val + 1)) :
    Fin ((starSig σ 1).arity (starRel (.tupProj 0 0 idx))) :=
  ⟨1, by dsimp [starRel, starSig_arity_tupProj]; omega⟩

private def starIdx1_relProj {σ : RelSig.{u}} (R₀ : σ.Rel)
    (idx : Fin ((0 : Fin 1).val + 1) → Fin (σ.arity R₀)) :
    Fin ((starSig σ 1).arity (starRel (.relProj R₀ 0 idx))) :=
  ⟨1, by dsimp [starRel, starSig_arity_relProj]; omega⟩

private lemma starIdx0_ne_starIdx1_relProj {σ : RelSig.{u}} (R₀ : σ.Rel)
    (idx : Fin ((0 : Fin 1).val + 1) → Fin (σ.arity R₀)) :
    starIdx0 (.relProj R₀ 0 idx) ≠ starIdx1_relProj R₀ idx := fun h ↦ by
  have := congrArg Fin.val h; simp [starIdx0, starIdx1_relProj] at this

private lemma star1_tupEq_fin_eq {σ : RelSig.{u}} (j : Fin 1) (S : Finset (Fin (j.val + 1)))
    (i : Fin ((starSig σ 1).arity (starRel (.tupEq j S)))) : i = starIdx0 (.tupEq j S) := by
  rcases i with ⟨v, hv⟩; dsimp only [starRel, starSig_arity_tupEq] at hv
  exact Fin.ext (by dsimp [starIdx0]; omega)

private lemma star1_relEq_fin_eq {σ : RelSig.{u}} (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
    (i : Fin ((starSig σ 1).arity (starRel (.relEq R S)))) : i = starIdx0 (.relEq R S) := by
  rcases i with ⟨v, hv⟩; dsimp only [starRel, starSig_arity_relEq] at hv
  exact Fin.ext (by dsimp [starIdx0]; omega)

private lemma star1_tupProj_fin_cases {σ : RelSig.{u}}
    (idx : Fin ((0 : Fin 1).val + 1) → Fin ((0 : Fin 1).val + 1))
    (i : Fin ((starSig σ 1).arity (starRel (.tupProj 0 0 idx)))) :
    i = starIdx0 (.tupProj 0 0 idx) ∨ i = starIdx1_tupProj idx := by
  rcases i with ⟨v, hv⟩; dsimp only [starRel, starSig_arity_tupProj] at hv
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  exacts [Or.inl (Fin.ext rfl), Or.inr (Fin.ext rfl)]

private lemma star1_relProj_fin_cases {σ : RelSig.{u}} (R₀ : σ.Rel)
    (idx : Fin ((0 : Fin 1).val + 1) → Fin (σ.arity R₀))
    (i : Fin ((starSig σ 1).arity (starRel (.relProj R₀ 0 idx)))) :
    i = starIdx0 (.relProj R₀ 0 idx) ∨ i = starIdx1_relProj R₀ idx := by
  rcases i with ⟨v, hv⟩; dsimp only [starRel, starSig_arity_relProj] at hv
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  exacts [Or.inl (Fin.ext rfl), Or.inr (Fin.ext rfl)]

private lemma starElem_cases {σ : RelSig.{u}} {δ : Type v} {D : RelStruct σ δ}
    {motive : StarElem D 1 → Prop}
    (hinl : ∀ p, motive (starInl p)) (hinr : ∀ c, motive (starInr c)) (x : StarElem D 1) :
    motive x := by cases x with | inl p => exact hinl p | inr c => exact hinr c

private lemma starRel_cases {σ : RelSig.{u}} {motive : (starSig σ 1).Rel → Prop}
    (h1 : ∀ j S, motive (starRel (.tupEq j S)))
    (h2 : ∀ j j' idx, motive (starRel (.tupProj j j' idx)))
    (h3 : ∀ R S, motive (starRel (.relEq R S)))
    (h4 : ∀ R j idx, motive (starRel (.relProj R j idx)))
    (R : (starSig σ 1).Rel) : motive R := by
  cases R with
  | tupEq j S => exact h1 j S | tupProj j j' idx => exact h2 j j' idx
  | relEq R S => exact h3 R S | relProj R j idx => exact h4 R j idx

private lemma sum_starElem {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v} [Fintype δ]
    {D : RelStruct σ δ} (f : StarElem D 1 → ℝ) :
    ∑ x : StarElem D 1, f x =
      (∑ p : Σ j : Fin 1, Fin (j.val + 1) → δ, f (starInl p)) + ∑ c : Constraint D, f (starInr c) :=
  Fintype.sum_sum_type f

private def fin1TupleEquiv (δ : Type v) : δ ≃ (Σ j : Fin 1, Fin (j.val + 1) → δ) where
  toFun d := ⟨0, fun _ ↦ d⟩
  invFun p := p.2 ⟨0, by omega⟩
  left_inv _ := rfl
  right_inv := fun ⟨j, a⟩ ↦ by
    have hj : j = 0 := fin1_eq_zero j; subst hj; exact Sigma.ext rfl (heq_of_eq (fun_fin1_ext rfl))

private lemma isDoublyStochastic_transpose {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : IsDoublyStochastic M) : IsDoublyStochastic Mᵀ := by
  rw [isDoublyStochastic_iff] at hM ⊢; exact ⟨fun i j ↦ hM.1 j i, hM.2.2, hM.2.1⟩

private noncomputable def coordInd {σ : RelSig.{u}} {δ : Type v} (D : RelStruct σ δ)
    (R : σ.Rel) (s₀ : Fin (σ.arity R)) (d : δ) (c : Constraint D) : ℝ :=
  @ite ℝ (∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = d)
    (Classical.propDecidable _) 1 0

private noncomputable def relEqInd {σ : RelSig.{u}} {δ : Type v} (D : RelStruct σ δ)
    (R : σ.Rel) (S : Finset (Fin (σ.arity R))) (c : Constraint D) : ℝ :=
  @ite ℝ (∃ hR : c.sym = R, ∀ s ∈ S, ∀ s' ∈ S,
    c.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
    c.tuple (Fin.cast (congrArg σ.arity hR.symm) s')) (Classical.propDecidable _) 1 0

private lemma coordInd_pos {σ : RelSig.{u}} {δ : Type v} (D : RelStruct σ δ)
    {R : σ.Rel} {s₀ : Fin (σ.arity R)} {d : δ} {c : Constraint D}
    (h : ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = d) :
    coordInd D R s₀ d c = 1 := by simp only [coordInd, h, ↓reduceIte]

private lemma coordInd_neg {σ : RelSig.{u}} {δ : Type v} (D : RelStruct σ δ)
    {R : σ.Rel} {s₀ : Fin (σ.arity R)} {d : δ} {c : Constraint D}
    (h : ¬∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = d) :
    coordInd D R s₀ d c = 0 := by simp only [coordInd, h, ↓reduceIte]

/-! ### Generic incidence-matrix lemmas -/

private lemma labelMatrix_eq_iff {σ : RelSig.{u}} {α : Type v} {A : RelStruct σ α}
    {a : α} {c : Constraint A} {R : σ.Rel} {S : Finset (Fin (σ.arity R))} :
    labelMatrix A a c = ⟨R, S⟩ ↔
      ∃ hR : c.sym = R, ∀ i : Fin (σ.arity R),
        c.tuple (Fin.cast (congrArg σ.arity hR.symm) i) = a ↔ i ∈ S := by
  refine ⟨fun hlab ↦ ?_, ?_⟩
  · have hR : c.sym = R := (Sigma.mk.inj hlab).1
    subst hR
    have hset : labelSet A a c = S := eq_of_heq (Sigma.mk.inj hlab).2
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [← hset, mem_labelSet_iff]; rfl
  · rintro ⟨hR, hall⟩
    subst hR
    refine Sigma.ext rfl (heq_of_eq ?_)
    change labelSet A a c = S
    ext i; rw [mem_labelSet_iff]; exact hall i

private lemma incidenceMatrix_empty_eq_sub {σ : RelSig.{u}} {α : Type v}
    (A : RelStruct σ α) (R : σ.Rel) (a : α) (c : Constraint A) :
    incidenceMatrix A ⟨R, ∅⟩ a c =
      (@ite ℝ (c.sym = R) (Classical.propDecidable _) 1 0) -
        ∑ S' ∈ Finset.univ.erase (∅ : Finset (Fin (σ.arity R))),
          incidenceMatrix A ⟨R, S'⟩ a c := by
  by_cases hR : c.sym = R
  · subst hR
    have h1 := sum_incidenceMatrix_eq_one A a c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset _))] at h1
    simp only [↓reduceIte]; linarith
  · simp only [hR, ↓reduceIte]
    have hz : ∀ S' : Finset (Fin (σ.arity R)), incidenceMatrix A ⟨R, S'⟩ a c = 0 := fun S' ↦
      (incidenceMatrix_apply_eq_zero_iff A ⟨R, S'⟩ a c).2 fun h ↦ hR (Sigma.mk.inj h).1
    rw [hz ∅, Finset.sum_eq_zero fun S' _ ↦ hz S', sub_zero]

private lemma fractionalIso_empty_mul_left {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hX : IsDoublyStochastic X) (hY : IsDoublyStochastic Y)
    (hY_sym : ∀ cB cA, Y cB cA ≠ 0 → cA.sym = cB.sym)
    (hnonempty : ∀ (R : σ.Rel) (S : Finset (Fin (σ.arity R))), S.Nonempty →
      X * incidenceMatrix A ⟨R, S⟩ = incidenceMatrix B ⟨R, S⟩ * Y)
    (R : σ.Rel) :
    X * incidenceMatrix A ⟨R, ∅⟩ = incidenceMatrix B ⟨R, ∅⟩ * Y := by
  rw [isDoublyStochastic_iff] at hX hY
  ext b cA
  simp only [Matrix.mul_apply, incidenceMatrix_empty_eq_sub, mul_sub, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_mul, hX.2.1 b, one_mul]
    by_cases hR : cA.sym = R
    · simp only [hR, ↓reduceIte]
      refine (hY.2.2 cA).symm.trans (Finset.sum_congr rfl fun cB _ ↦ ?_)
      by_cases hY0 : Y cB cA = 0
      · simp [hY0]
      · simp [← hY_sym cB cA hY0, hR]
    · simp only [hR, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun cB _ ↦ ?_
      by_cases hY0 : Y cB cA = 0
      · simp [hY0]
      · simp [← hY_sym cB cA hY0, hR]
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    have hne : S'.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS')
    exact congrFun (congrFun (hnonempty R S' hne) b) cA

private lemma fractionalIso_of_nonempty {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hX : IsDoublyStochastic X) (hY : IsDoublyStochastic Y)
    (hY_sym : ∀ cB cA, Y cB cA ≠ 0 → cA.sym = cB.sym)
    (hnonempty : ∀ (R : σ.Rel) (S : Finset (Fin (σ.arity R))), S.Nonempty →
      X * incidenceMatrix A ⟨R, S⟩ = incidenceMatrix B ⟨R, S⟩ * Y ∧
      incidenceMatrix A ⟨R, S⟩ * Yᵀ = Xᵀ * incidenceMatrix B ⟨R, S⟩) :
    FractionalIso A B := by
  rw [fractionalIso_iff]
  refine ⟨X, Y, hX, hY, fun ⟨R, S⟩ ↦ ?_⟩
  by_cases hS : S.Nonempty
  · exact hnonempty R S hS
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
    subst hS0
    refine ⟨fractionalIso_empty_mul_left X Y hX hY hY_sym (fun R' S' h ↦ (hnonempty R' S' h).1) R,
      (fractionalIso_empty_mul_left Xᵀ Yᵀ (isDoublyStochastic_transpose hX)
        (isDoublyStochastic_transpose hY) (fun cA cB h ↦ (hY_sym cB cA h).symm)
        (fun R' S' h ↦ (hnonempty R' S' h).2.symm) R).symm⟩

private lemma sum_incidenceMatrix_col_nonempty {σ : RelSig.{u}} {α : Type v} [Fintype α]
    (A : RelStruct σ α) (R : σ.Rel) (S : Finset (Fin (σ.arity R))) (hS : S.Nonempty)
    (c : Constraint A) :
    ∑ a : α, incidenceMatrix A ⟨R, S⟩ a c =
      @ite ℝ (∃ hR : c.sym = R, ∃ a : α,
        ∀ i : Fin (σ.arity R), c.tuple (Fin.cast (congrArg σ.arity hR.symm) i) = a ↔ i ∈ S)
        (Classical.propDecidable _) 1 0 := by
  classical
  simp_rw [incidenceMatrix_apply]
  split_ifs with hcond
  · rcases hcond with ⟨hR, a₀, ha₀⟩
    rw [Finset.sum_eq_single a₀]
    · simp only [labelMatrix_eq_iff.2 ⟨hR, ha₀⟩, ↓reduceIte]
    · intro a _ hne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hlab
      obtain ⟨_, ha⟩ := labelMatrix_eq_iff.1 hlab
      obtain ⟨s₀, hs₀⟩ := hS
      exact hne (((ha s₀).2 hs₀).symm.trans ((ha₀ s₀).2 hs₀))
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    intro hlab
    obtain ⟨hR, ha⟩ := labelMatrix_eq_iff.1 hlab
    exact hcond ⟨hR, a, ha⟩

private lemma sum_incidenceMatrix_mem_coord {σ : RelSig.{u}} {α : Type v}
    (A : RelStruct σ α) (R₀ : σ.Rel) (s₀ : Fin (σ.arity R₀)) (a : α) (c : Constraint A) :
    ∑ T : Finset (Fin (σ.arity R₀)),
        (if s₀ ∈ T then incidenceMatrix A ⟨R₀, T⟩ a c else 0) = coordInd A R₀ s₀ a c := by
  classical
  by_cases hR : c.sym = R₀
  · subst hR
    rw [Finset.sum_eq_single (labelSet A a c)]
    · have h1 : incidenceMatrix A ⟨c.sym, labelSet A a c⟩ a c = 1 :=
        (incidenceMatrix_apply_eq_one_iff A _ a c).2 rfl
      rw [h1]; dsimp only [coordInd]
      split_ifs with h1' h2 h2
      · rfl
      · exact (h2 ⟨rfl, (mem_labelSet_iff A a c s₀).1 h1'⟩).elim
      · rcases h2 with ⟨_, h2⟩; exact (h1' ((mem_labelSet_iff A a c s₀).2 h2)).elim
      · rfl
    · intro T _ hne
      split_ifs
      · exact (incidenceMatrix_apply_eq_zero_iff A _ a c).2 fun h ↦
          hne (eq_of_heq (Sigma.mk.inj h).2).symm
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [coordInd_neg A (fun ⟨h, _⟩ ↦ hR h)]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    split_ifs
    · exact (incidenceMatrix_apply_eq_zero_iff A _ a c).2 fun h ↦ hR (Sigma.mk.inj h).1
    · rfl

/-! ### Helper lemmas for `starStruct 1` constraints and labels -/

private lemma star1_constr_inj {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v} [Fintype δ]
    (D : RelStruct σ δ) {C₁ C₂ : Constraint (starStruct 1 D)} (hsym : C₁.sym = C₂.sym)
    (h0 : C₁.tuple ⟨0, (starSig σ 1).arity_pos C₁.sym⟩ =
      C₂.tuple ⟨0, (starSig σ 1).arity_pos C₂.sym⟩) : C₁ = C₂ := by
  rcases C₁ with ⟨R₁, ⟨t₁, ht₁⟩⟩; rcases C₂ with ⟨R₂, ⟨t₂, ht₂⟩⟩
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hsym h0 ⊢
  subst hsym
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ ?_)))
  cases R₁ with
  | tupEq _ _ | relEq _ _ =>
    dsimp only [starSig_arity_tupEq, starSig_arity_relEq] at i
    have hi : i = (0 : Fin 1) := Fin.ext (by omega); subst hi; exact h0
  | tupProj j j' idx =>
    have hj : j = 0 := fin1_eq_zero j; subst hj; have hj' : j' = 0 := fin1_eq_zero j'; subst hj'
    dsimp only [starSig_arity_tupProj] at t₁ ht₁ t₂ ht₂ i
    obtain ⟨a₁, ha10, ha11⟩ := (mem_starStruct_tupProj_iff 1 D 0 0 idx t₁).1 ht₁
    obtain ⟨a₂, ha20, ha21⟩ := (mem_starStruct_tupProj_iff 1 D 0 0 idx t₂).1 ht₂
    have haeq : a₁ = a₂ :=
      eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha10.symm.trans (h0.trans ha20)))).2
    subst haeq; fin_cases i; exacts [h0, ha11.trans ha21.symm]
  | relProj R₀ j idx =>
    have hj : j = 0 := fin1_eq_zero j; subst hj
    dsimp only [starSig_arity_relProj] at t₁ ht₁ t₂ ht₂ i
    obtain ⟨a₁, ha₁, ha10, ha11⟩ := (mem_starStruct_relProj_iff 1 D R₀ 0 idx t₁).1 ht₁
    obtain ⟨a₂, ha₂, ha20, ha21⟩ := (mem_starStruct_relProj_iff 1 D R₀ 0 idx t₂).1 ht₂
    have haeq : a₁ = a₂ :=
      congrArg Subtype.val
        (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (ha10.symm.trans (h0.trans ha20)))).2)
    subst haeq; fin_cases i; exacts [h0, ha11.trans ha21.symm]

private lemma star1_labelMatrix_relProj_snd_iff {σ : RelSig.{u}} [Fintype σ.Rel]
    {δ : Type v} [Fintype δ] (D : RelStruct σ δ) (R₀ : σ.Rel)
    (idx : Fin ((0 : Fin 1).val + 1) → Fin (σ.arity R₀)) (x : StarElem D 1)
    (C : Constraint (starStruct 1 D)) :
    labelMatrix (starStruct 1 D) x C =
        ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩ ↔
      ∃ hsym : C.sym = starRel (.relProj R₀ 0 idx),
        x = C.tuple (Fin.cast (congrArg (starSig σ 1).arity hsym.symm)
          (starIdx1_relProj R₀ idx)) := by
  rw [labelMatrix_eq_iff]
  refine ⟨fun ⟨hsym, hall⟩ ↦ ⟨hsym, ((hall (starIdx1_relProj R₀ idx)).2 (by simp)).symm⟩, ?_⟩
  rintro ⟨hsym, hx⟩
  refine ⟨hsym, fun i ↦ ?_⟩
  rcases C with ⟨R', ⟨t, ht⟩⟩
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hsym hx ⊢
  subst hsym
  obtain ⟨_, _, ha0, ha1⟩ := (mem_starStruct_relProj_iff 1 D R₀ 0 idx t).1 ht
  rcases star1_relProj_fin_cases R₀ idx i with rfl | rfl
  · refine ⟨fun h ↦ ?_,
      fun h ↦ (starIdx0_ne_starIdx1_relProj R₀ idx (Finset.mem_singleton.1 h)).elim⟩
    have h01 : t (starIdx0 (.relProj R₀ 0 idx)) = t (starIdx1_relProj R₀ idx) := h.trans hx
    exact (Sum.inr_ne_inl (ha0.symm.trans (h01.trans ha1))).elim
  · exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ hx.symm⟩

private lemma sum_incidenceMatrix_row_star1_tupEq {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} [Fintype α] (A : RelStruct σ α) (x : StarElem A 1) :
    ∑ C : Constraint (starStruct 1 A),
        incidenceMatrix (starStruct 1 A) ⟨starRel (.tupEq 0 ∅), {starIdx0 (.tupEq 0 ∅)}⟩ x C =
      match x with | .inl _ => 1 | .inr _ => 0 := by
  classical
  simp_rw [incidenceMatrix_apply]
  induction x using starElem_cases with
  | hinl p =>
    rcases p with ⟨j, a⟩
    have hj : j = 0 := fin1_eq_zero j; subst hj
    let C₀ : Constraint (starStruct 1 A) :=
      Constraint.mk (starRel (.tupEq 0 ∅)) (fun _ ↦ starInl ⟨0, a⟩)
        ((mem_starStruct_tupEq_iff 1 A 0 ∅ _).2 ⟨a, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩)
    rw [Finset.sum_eq_single C₀]
    · have hlab : labelMatrix (starStruct 1 A) (starInl ⟨0, a⟩) C₀ =
          ⟨starRel (.tupEq 0 ∅), {starIdx0 (.tupEq 0 ∅)}⟩ :=
        labelMatrix_eq_iff.2 ⟨rfl, fun i ↦ by
          rw [star1_tupEq_fin_eq 0 ∅ i]; exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ rfl⟩⟩
      simp only [hlab, ↓reduceIte]; rfl
    · intro C _ hne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hlab; apply hne
      obtain ⟨hR', hall⟩ := labelMatrix_eq_iff.1 hlab
      have ht0 := (hall (starIdx0 (.tupEq 0 ∅))).2 (Finset.mem_singleton_self _)
      rcases C with ⟨R', ⟨t, ht⟩⟩
      dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' ht0
      subst hR'; exact star1_constr_inj A rfl ht0
    · intro h; exact (h (Finset.mem_univ _)).elim
  | hinr c =>
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    intro hlab
    obtain ⟨hR', hall⟩ := labelMatrix_eq_iff.1 hlab
    have ht0 := (hall (starIdx0 (.tupEq 0 ∅))).2 (Finset.mem_singleton_self _)
    rcases C with ⟨R', ⟨t, ht⟩⟩
    dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' ht0; subst hR'
    obtain ⟨_, ha0, _⟩ := (mem_starStruct_tupEq_iff 1 A 0 ∅ t).1 ht
    exact Sum.inl_ne_inr (ha0.symm.trans ht0)

private lemma sum_incidenceMatrix_row_star1_relEq {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} [Fintype α] (A : RelStruct σ α) (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
    (x : StarElem A 1) :
    ∑ C : Constraint (starStruct 1 A),
        incidenceMatrix (starStruct 1 A) ⟨starRel (.relEq R S), {starIdx0 (.relEq R S)}⟩ x C =
      match x with | .inl _ => 0 | .inr c => relEqInd A R S c := by
  classical
  simp_rw [incidenceMatrix_apply]
  induction x using starElem_cases with
  | hinl p =>
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    intro hlab
    obtain ⟨hR', hall⟩ := labelMatrix_eq_iff.1 hlab
    have ht0 := (hall (starIdx0 (.relEq R S))).2 (Finset.mem_singleton_self _)
    rcases C with ⟨R', ⟨t, ht⟩⟩
    dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' ht0; subst hR'
    obtain ⟨_, _, ha0, _⟩ := (mem_starStruct_relEq_iff 1 A R S t).1 ht
    exact Sum.inr_ne_inl (ha0.symm.trans ht0)
  | hinr c =>
    change _ = relEqInd A R S c
    dsimp only [relEqInd]
    split_ifs with hcond
    · rcases hcond with ⟨hR, hS⟩
      subst hR
      let C₀ : Constraint (starStruct 1 A) :=
        Constraint.mk (starRel (.relEq c.sym S)) (fun _ ↦ starInr c)
          ((mem_starStruct_relEq_iff 1 A c.sym S _).2 ⟨c.tuple, c.2.2, rfl, hS⟩)
      rw [Finset.sum_eq_single C₀]
      · have hlab : labelMatrix (starStruct 1 A) (starInr c) C₀ =
            ⟨starRel (.relEq c.sym S), {starIdx0 (.relEq c.sym S)}⟩ :=
          labelMatrix_eq_iff.2 ⟨rfl, fun i ↦ by
            rw [star1_relEq_fin_eq c.sym S i]
            exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ rfl⟩⟩
        simp only [hlab, ↓reduceIte]
      · intro C _ hne
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hlab; apply hne
        obtain ⟨hR', hall⟩ := labelMatrix_eq_iff.1 hlab
        have ht0 := (hall (starIdx0 (.relEq c.sym S))).2 (Finset.mem_singleton_self _)
        exact star1_constr_inj A hR' (by
          rcases C with ⟨R', ⟨t, ht⟩⟩
          dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' ht0 ⊢
          subst hR'; exact ht0)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun C _ ↦ ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hlab; apply hcond
      obtain ⟨hR', hall⟩ := labelMatrix_eq_iff.1 hlab
      have ht0 := (hall (starIdx0 (.relEq R S))).2 (Finset.mem_singleton_self _)
      rcases C with ⟨R', ⟨t, ht⟩⟩
      dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' ht0; subst hR'
      obtain ⟨a', ha', ha0, haS⟩ := (mem_starStruct_relEq_iff 1 A R S t).1 ht
      have hc : Constraint.mk R a' ha' = c := Sum.inr.inj (ha0.symm.trans ht0)
      subst hc
      exact ⟨rfl, haS⟩

private lemma star1_relProj_mul_transpose {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} [Fintype α] (A : RelStruct σ α) (R : σ.Rel) (s₀ : Fin (σ.arity R))
    (a : α) (c : Constraint A) :
    (incidenceMatrix (starStruct 1 A)
        ⟨starRel (.relProj R 0 (fun _ ↦ s₀)), {starIdx1_relProj R (fun _ ↦ s₀)}⟩ *
      (incidenceMatrix (starStruct 1 A)
        ⟨starRel (.relProj R 0 (fun _ ↦ s₀)), {starIdx0 (.relProj R 0 (fun _ ↦ s₀))}⟩)ᵀ)
      (starInl ⟨0, fun _ ↦ a⟩) (starInr c) = coordInd A R s₀ a c := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceMatrix_apply]
  dsimp only [coordInd]
  split_ifs with hcond
  · rcases hcond with ⟨hR, ht⟩
    subst hR
    let C₀ : Constraint (starStruct 1 A) :=
      Constraint.mk (starRel (.relProj c.sym 0 (fun _ ↦ s₀)))
        ![starInr c, starInl ⟨0, fun _ ↦ a⟩]
        ((mem_starStruct_relProj_iff 1 A c.sym 0 (fun _ ↦ s₀) _).2
          ⟨c.tuple, c.2.2, rfl,
            congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (funext fun _ ↦ ht.symm)))⟩)
    rw [Finset.sum_eq_single C₀]
    · have h1 : labelMatrix (starStruct 1 A) (starInl ⟨0, fun _ ↦ a⟩) C₀ =
          ⟨starRel (.relProj c.sym 0 (fun _ ↦ s₀)), {starIdx1_relProj c.sym (fun _ ↦ s₀)}⟩ :=
        (star1_labelMatrix_relProj_snd_iff A c.sym (fun _ ↦ s₀) _ C₀).2 ⟨rfl, rfl⟩
      have h0 : labelMatrix (starStruct 1 A) (starInr c) C₀ =
          ⟨starRel (.relProj c.sym 0 (fun _ ↦ s₀)),
            {starIdx0 (.relProj c.sym 0 (fun _ ↦ s₀))}⟩ := by
        refine labelMatrix_eq_iff.2 ⟨rfl, fun i ↦ ?_⟩
        rcases star1_relProj_fin_cases c.sym (fun _ ↦ s₀) i with rfl | rfl
        · exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ (Sum.inl_ne_inr h).elim,
            fun h ↦ (starIdx0_ne_starIdx1_relProj c.sym _ (Finset.mem_singleton.1 h).symm).elim⟩
      simp only [h1, h0, ↓reduceIte, mul_one]
    · intro C _ hne
      by_cases h1 : labelMatrix (starStruct 1 A) (starInl ⟨0, fun _ ↦ a⟩) C =
          ⟨starRel (.relProj c.sym 0 (fun _ ↦ s₀)), {starIdx1_relProj c.sym (fun _ ↦ s₀)}⟩
      · by_cases h0 : labelMatrix (starStruct 1 A) (starInr c) C =
            ⟨starRel (.relProj c.sym 0 (fun _ ↦ s₀)), {starIdx0 (.relProj c.sym 0 (fun _ ↦ s₀))}⟩
        · exfalso; apply hne
          obtain ⟨hR', hall0⟩ := labelMatrix_eq_iff.1 h0
          have ht0 := (hall0 (starIdx0 (.relProj c.sym 0 (fun _ ↦ s₀)))).2
            (Finset.mem_singleton_self _)
          exact star1_constr_inj A hR' (by
            rcases C with ⟨R', ⟨t, htC⟩⟩
            dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' ht0 ⊢
            subst hR'; exact ht0)
        · simp only [h0, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun C _ ↦ ?_
    by_cases h1 : labelMatrix (starStruct 1 A) (starInl ⟨0, fun _ ↦ a⟩) C =
        ⟨starRel (.relProj R 0 (fun _ ↦ s₀)), {starIdx1_relProj R (fun _ ↦ s₀)}⟩
    · by_cases h0 : labelMatrix (starStruct 1 A) (starInr c) C =
          ⟨starRel (.relProj R 0 (fun _ ↦ s₀)), {starIdx0 (.relProj R 0 (fun _ ↦ s₀))}⟩
      · exfalso; apply hcond
        obtain ⟨hR', hall0⟩ := labelMatrix_eq_iff.1 h0
        have ht0 := (hall0 (starIdx0 (.relProj R 0 (fun _ ↦ s₀)))).2 (Finset.mem_singleton_self _)
        obtain ⟨_, hx1⟩ := (star1_labelMatrix_relProj_snd_iff A R (fun _ ↦ s₀) _ C).1 h1
        rcases C with ⟨R', ⟨t, htC⟩⟩
        dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' ht0 hx1
        subst hR'
        obtain ⟨u, hu, ha0, ha1⟩ := (mem_starStruct_relProj_iff 1 A R 0 (fun _ ↦ s₀) t).1 htC
        have hc : Constraint.mk R u hu = c := Sum.inr.inj (ha0.symm.trans ht0)
        subst hc
        have hf := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (ha1.symm.trans hx1.symm))).2
        exact ⟨rfl, congrFun hf (0 : Fin 1)⟩
      · simp only [h0, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-! ### Direction `(→)`: `FractionalIso (starStruct 1 A) (starStruct 1 B) → FractionalIso A B` -/

private lemma star1_fractionalIso_rowSum_eq {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    {Xs : Matrix (StarElem B 1) (StarElem A 1) ℝ}
    {Ys : Matrix (Constraint (starStruct 1 B)) (Constraint (starStruct 1 A)) ℝ}
    (hYs : IsDoublyStochastic Ys)
    (hinter : ∀ ℓ : Label (starSig σ 1),
      Xs * incidenceMatrix (starStruct 1 A) ℓ = incidenceMatrix (starStruct 1 B) ℓ * Ys)
    (ℓ : Label (starSig σ 1)) (y : StarElem B 1) :
    ∑ x : StarElem A 1, Xs y x * (∑ C : Constraint (starStruct 1 A),
        incidenceMatrix (starStruct 1 A) ℓ x C) =
      ∑ C : Constraint (starStruct 1 B), incidenceMatrix (starStruct 1 B) ℓ y C := by
  rw [isDoublyStochastic_iff] at hYs
  calc ∑ x : StarElem A 1, Xs y x * (∑ C, incidenceMatrix (starStruct 1 A) ℓ x C)
      = ∑ C : Constraint (starStruct 1 A), (Xs * incidenceMatrix (starStruct 1 A) ℓ) y C := by
        simp_rw [Finset.mul_sum, Matrix.mul_apply]; exact Finset.sum_comm
    _ = ∑ C : Constraint (starStruct 1 A), (incidenceMatrix (starStruct 1 B) ℓ * Ys) y C := by
        rw [hinter ℓ]
    _ = ∑ CB : Constraint (starStruct 1 B),
          incidenceMatrix (starStruct 1 B) ℓ y CB * (∑ CA, Ys CB CA) := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ CB : Constraint (starStruct 1 B), incidenceMatrix (starStruct 1 B) ℓ y CB := by
        simp_rw [hYs.2.1, mul_one]

private lemma pair_eq_forall_mem {ι : Type*} [DecidableEq ι] {δ : Type*} {f : ι → δ} {s s₀ : ι}
    (heq : f s = f s₀) :
    ∀ i ∈ ({s, s₀} : Finset ι), ∀ i' ∈ ({s, s₀} : Finset ι), f i = f i' := by
  intro i hi i' hi'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
  rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
  exacts [rfl, heq, heq.symm, rfl]

private lemma incidenceMatrix_eq_ite_coordInd {σ : RelSig.{u}} {δ : Type v} (D : RelStruct σ δ)
    (R : σ.Rel) (S : Finset (Fin (σ.arity R))) {s₀ : Fin (σ.arity R)} (hs₀ : s₀ ∈ S)
    (d : δ) (c : Constraint D) :
    incidenceMatrix D ⟨R, S⟩ d c =
      @ite ℝ (∃ hR : c.sym = R, ∀ s : Fin (σ.arity R),
          c.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
            c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) ↔ s ∈ S)
        (Classical.propDecidable _) (coordInd D R s₀ d c) 0 := by
  rw [incidenceMatrix_apply]; dsimp only [coordInd]
  split_ifs with hlab hP hE hP hE
  · rfl
  · obtain ⟨hR, hall⟩ := labelMatrix_eq_iff.1 hlab
    exact (hE ⟨hR, (hall s₀).2 hs₀⟩).elim
  · obtain ⟨hR, hall⟩ := labelMatrix_eq_iff.1 hlab
    exact (hP ⟨hR, fun s ↦ by rw [(hall s₀).2 hs₀]; exact hall s⟩).elim
  · rcases hP with ⟨hR, hall⟩; rcases hE with ⟨_, hu0⟩
    exact (hlab (labelMatrix_eq_iff.2 ⟨hR, fun s ↦ by rw [← hu0]; exact hall s⟩)).elim
  · rfl
  · rfl

private lemma star1_zero_of_rowSum_relEq {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    {M : Matrix (StarElem B 1) (StarElem A 1) ℝ} (hM : ∀ y x, 0 ≤ M y x)
    (hrow : ∀ (ℓ : Label (starSig σ 1)) (y : StarElem B 1),
      ∑ x : StarElem A 1, M y x * (∑ C, incidenceMatrix (starStruct 1 A) ℓ x C) =
        ∑ C, incidenceMatrix (starStruct 1 B) ℓ y C)
    (R : σ.Rel) (S : Finset (Fin (σ.arity R))) (cB : Constraint B) (cA : Constraint A)
    (hA : ∃ hR : cA.sym = R, ∀ s ∈ S, ∀ s' ∈ S,
      cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
      cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s'))
    (hB : ¬∃ hR : cB.sym = R, ∀ s ∈ S, ∀ s' ∈ S,
      cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
      cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s')) :
    M (starInr cB) (starInr cA) = 0 := by
  have h0 := hrow ⟨starRel (.relEq R S), {starIdx0 (.relEq R S)}⟩ (starInr cB)
  simp_rw [sum_incidenceMatrix_row_star1_relEq] at h0
  have h0' : ∑ x : StarElem A 1, M (starInr cB) x *
      (match x with | .inl _ => (0 : ℝ) | .inr c => relEqInd A R S c) = 0 := by
    simpa [starInr, relEqInd, hB] using h0
  have hnonneg : ∀ x : StarElem A 1, 0 ≤ M (starInr cB) x *
      (match x with | .inl _ => (0 : ℝ) | .inr c => relEqInd A R S c) :=
    starElem_cases (fun _ ↦ by change 0 ≤ _ * 0; rw [mul_zero]) (fun _ ↦ by
      change 0 ≤ _ * relEqInd A R S _; dsimp only [relEqInd]; split_ifs
      · rw [mul_one]; exact hM _ _
      · rw [mul_zero])
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnonneg x)).1 h0'
    (starInr cA) (Finset.mem_univ _)
  change M (starInr cB) (starInr cA) * relEqInd A R S cA = 0 at hterm
  simpa only [relEqInd, hA, ↓reduceIte, mul_one] using hterm

private lemma star1_zero_of_rowSum_tupEq {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    {M : Matrix (StarElem B 1) (StarElem A 1) ℝ} (hM : ∀ y x, 0 ≤ M y x)
    (hrow : ∀ (ℓ : Label (starSig σ 1)) (y : StarElem B 1),
      ∑ x : StarElem A 1, M y x * (∑ C, incidenceMatrix (starStruct 1 A) ℓ x C) =
        ∑ C, incidenceMatrix (starStruct 1 B) ℓ y C)
    (cB : Constraint B) (p : Σ j : Fin 1, Fin (j.val + 1) → α) :
    M (starInr cB) (starInl p) = 0 := by
  have h0 := hrow ⟨starRel (.tupEq 0 ∅), {starIdx0 (.tupEq 0 ∅)}⟩ (starInr cB)
  simp_rw [sum_incidenceMatrix_row_star1_tupEq] at h0
  have h0' : ∑ x : StarElem A 1,
      M (starInr cB) x * (match x with | .inl _ => (1 : ℝ) | .inr _ => 0) = 0 := h0
  have hnonneg : ∀ x : StarElem A 1,
      0 ≤ M (starInr cB) x * (match x with | .inl _ => (1 : ℝ) | .inr _ => 0) :=
    starElem_cases (fun _ ↦ by change 0 ≤ _ * 1; rw [mul_one]; exact hM _ _)
      (fun _ ↦ by change 0 ≤ _ * 0; rw [mul_zero])
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnonneg x)).1 h0'
    (starInl p) (Finset.mem_univ _)
  change M (starInr cB) (starInl p) * 1 = 0 at hterm; rwa [mul_one] at hterm

private lemma star1_coord_comm_left {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    {Xs : Matrix (StarElem B 1) (StarElem A 1) ℝ}
    {Ys : Matrix (Constraint (starStruct 1 B)) (Constraint (starStruct 1 A)) ℝ}
    (hinter : ∀ ℓ : Label (starSig σ 1),
      Xs * incidenceMatrix (starStruct 1 A) ℓ = incidenceMatrix (starStruct 1 B) ℓ * Ys ∧
      incidenceMatrix (starStruct 1 A) ℓ * Ysᵀ = Xsᵀ * incidenceMatrix (starStruct 1 B) ℓ)
    (hXs_inl_inr : ∀ (q : Σ j : Fin 1, Fin (j.val + 1) → β) (cA : Constraint A),
      Xs (starInl q) (starInr cA) = 0)
    (R : σ.Rel) (s₀ : Fin (σ.arity R)) :
    (Matrix.of fun b a ↦ Xs (starInl (fin1TupleEquiv β b)) (starInl (fin1TupleEquiv α a))) *
        (Matrix.of fun a c ↦ coordInd A R s₀ a c) =
      (Matrix.of fun b c ↦ coordInd B R s₀ b c) *
        (Matrix.of fun cB cA ↦ Xs (starInr cB) (starInr cA)) := by
  let ℓ0 : Label (starSig σ 1) :=
    ⟨starRel (.relProj R 0 (fun _ ↦ s₀)), {starIdx0 (.relProj R 0 (fun _ ↦ s₀))}⟩
  let ℓ1 : Label (starSig σ 1) :=
    ⟨starRel (.relProj R 0 (fun _ ↦ s₀)), {starIdx1_relProj R (fun _ ↦ s₀)}⟩
  let PA_mat := incidenceMatrix (starStruct 1 A) ℓ1 * (incidenceMatrix (starStruct 1 A) ℓ0)ᵀ
  let PB_mat := incidenceMatrix (starStruct 1 B) ℓ1 * (incidenceMatrix (starStruct 1 B) ℓ0)ᵀ
  have hprod : Xs * PA_mat = PB_mat * Xs := by
    calc Xs * PA_mat
        = (Xs * incidenceMatrix (starStruct 1 A) ℓ1) * (incidenceMatrix (starStruct 1 A) ℓ0)ᵀ :=
          (Matrix.mul_assoc _ _ _).symm
      _ = incidenceMatrix (starStruct 1 B) ℓ1 * (incidenceMatrix (starStruct 1 A) ℓ0 * Ysᵀ)ᵀ := by
          rw [(hinter ℓ1).1, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = PB_mat * Xs := by
          rw [(hinter ℓ0).2, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  ext b cA
  have h_entry := congrFun (congrFun hprod (starInl (fin1TupleEquiv β b))) (starInr cA)
  simp only [Matrix.mul_apply] at h_entry ⊢
  rw [sum_starElem, sum_starElem] at h_entry
  have hz1 : ∑ c : Constraint A, Xs (starInl (fin1TupleEquiv β b)) (starInr c) *
      PA_mat (starInr c) (starInr cA) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by rw [hXs_inl_inr, zero_mul]
  have hz2 : ∑ q : Σ j : Fin 1, Fin (j.val + 1) → β,
      PB_mat (starInl (fin1TupleEquiv β b)) (starInl q) * Xs (starInl q) (starInr cA) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by rw [hXs_inl_inr, mul_zero]
  rw [hz1, add_zero, hz2, zero_add] at h_entry
  have hl : ∑ a : α, Xs (starInl (fin1TupleEquiv β b)) (starInl (fin1TupleEquiv α a)) *
      coordInd A R s₀ a cA =
      ∑ p, Xs (starInl (fin1TupleEquiv β b)) (starInl p) * PA_mat (starInl p) (starInr cA) := by
    refine Fintype.sum_equiv (fin1TupleEquiv α) _ _ fun a ↦ ?_
    congr 1; exact (star1_relProj_mul_transpose A R s₀ a cA).symm
  have hr : ∑ cB : Constraint B, coordInd B R s₀ b cB * Xs (starInr cB) (starInr cA) =
      ∑ cB : Constraint B, PB_mat (starInl (fin1TupleEquiv β b)) (starInr cB) *
        Xs (starInr cB) (starInr cA) := by
    refine Finset.sum_congr rfl fun cB _ ↦ ?_
    congr 1; exact (star1_relProj_mul_transpose B R s₀ b cB).symm
  dsimp only [Matrix.of_apply]; rw [hl, hr]; exact h_entry

private lemma star1_nonempty_mul_left {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (R : σ.Rel) (S : Finset (Fin (σ.arity R))) {s₀ : Fin (σ.arity R)} (hs₀ : s₀ ∈ S)
    (hcc : X * (Matrix.of fun a c ↦ coordInd A R s₀ a c) =
      (Matrix.of fun b c ↦ coordInd B R s₀ b c) * Y)
    (hP_pres : ∀ cB cA, Y cB cA ≠ 0 →
      ((∃ hR : cA.sym = R, ∀ s : Fin (σ.arity R),
          cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
            cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) ↔ s ∈ S) ↔
       (∃ hR : cB.sym = R, ∀ s : Fin (σ.arity R),
          cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) ↔ s ∈ S))) :
    X * incidenceMatrix A ⟨R, S⟩ = incidenceMatrix B ⟨R, S⟩ * Y := by
  ext b cA
  simp only [Matrix.mul_apply, incidenceMatrix_eq_ite_coordInd A R S hs₀,
    incidenceMatrix_eq_ite_coordInd B R S hs₀]
  by_cases hPA : ∃ hR : cA.sym = R, ∀ s : Fin (σ.arity R),
      cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
        cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) ↔ s ∈ S
  · simp only [hPA, ↓reduceIte]
    have hcc1 := congrFun (congrFun hcc b) cA
    simp only [Matrix.mul_apply, Matrix.of_apply] at hcc1
    rw [hcc1]
    refine Finset.sum_congr rfl fun cB _ ↦ ?_
    by_cases hY0 : Y cB cA = 0
    · simp [hY0]
    · simp [(hP_pres cB cA hY0).1 hPA]
  · simp only [hPA, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    symm; refine Finset.sum_eq_zero fun cB _ ↦ ?_
    by_cases hY0 : Y cB cA = 0
    · simp [hY0]
    · have hnotB : ¬∃ hR : cB.sym = R, ∀ s : Fin (σ.arity R),
          cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) ↔ s ∈ S :=
        fun hB ↦ hPA ((hP_pres cB cA hY0).2 hB)
      simp only [hnotB, ↓reduceIte, zero_mul]

private lemma star1_fractionalIso_imp_base {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : FractionalIso (starStruct 1 A) (starStruct 1 B)) :
    FractionalIso A B := by
  classical
  rw [fractionalIso_iff] at h
  rcases h with ⟨Xs, Ys, hXs_ds0, hYs_ds0, hinter⟩
  have hrow_eq := star1_fractionalIso_rowSum_eq hYs_ds0 (fun ℓ ↦ (hinter ℓ).1)
  have hcol_eq := star1_fractionalIso_rowSum_eq (isDoublyStochastic_transpose hYs_ds0)
    (fun ℓ ↦ (hinter ℓ).2.symm)
  have hXs := (isDoublyStochastic_iff _).1 hXs_ds0
  have hXs_inr_inl := star1_zero_of_rowSum_tupEq hXs.1 hrow_eq
  have hXs_inl_inr : ∀ (q : Σ j : Fin 1, Fin (j.val + 1) → β) (cA : Constraint A),
      Xs (starInl q) (starInr cA) = 0 := fun q cA ↦
    star1_zero_of_rowSum_tupEq (M := Xsᵀ) (fun y x ↦ hXs.1 x y) hcol_eq cA q
  let eA := fin1TupleEquiv α
  let eB := fin1TupleEquiv β
  let X : Matrix β α ℝ := Matrix.of fun b a ↦ Xs (starInl (eB b)) (starInl (eA a))
  let Y : Matrix (Constraint B) (Constraint A) ℝ :=
    Matrix.of fun cB cA ↦ Xs (starInr cB) (starInr cA)
  have hX_ds : IsDoublyStochastic X := by
    rw [isDoublyStochastic_iff]
    refine ⟨fun _ _ ↦ hXs.1 _ _, fun b ↦ ?_, fun a ↦ ?_⟩
    · have hr := hXs.2.1 (starInl (eB b))
      rw [sum_starElem, Finset.sum_eq_zero (fun cA _ ↦ hXs_inl_inr (eB b) cA), add_zero] at hr
      rw [← hr]; exact Fintype.sum_equiv eA _ _ fun _ ↦ rfl
    · have hc := hXs.2.2 (starInl (eA a))
      rw [sum_starElem, Finset.sum_eq_zero (fun cB _ ↦ hXs_inr_inl cB (eA a)), add_zero] at hc
      rw [← hc]; exact Fintype.sum_equiv eB _ _ fun _ ↦ rfl
  have hY_ds : IsDoublyStochastic Y := by
    rw [isDoublyStochastic_iff]
    refine ⟨fun _ _ ↦ hXs.1 _ _, fun cB ↦ ?_, fun cA ↦ ?_⟩
    · have hr := hXs.2.1 (starInr cB)
      rw [sum_starElem, Finset.sum_eq_zero (fun p _ ↦ hXs_inr_inl cB p), zero_add] at hr; exact hr
    · have hc := hXs.2.2 (starInr cA)
      rw [sum_starElem, Finset.sum_eq_zero (fun q _ ↦ hXs_inl_inr q cA), zero_add] at hc; exact hc
  have hY_relEq : ∀ (cB : Constraint B) (cA : Constraint A), Y cB cA ≠ 0 →
      ∀ (R : σ.Rel) (S : Finset (Fin (σ.arity R))),
        (∃ hR : cA.sym = R, ∀ s ∈ S, ∀ s' ∈ S,
          cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
          cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s')) ↔
        (∃ hR : cB.sym = R, ∀ s ∈ S, ∀ s' ∈ S,
          cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
          cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s')) :=
    fun cB cA hne R S ↦
      ⟨fun hA ↦ by_contra fun hB ↦ hne (star1_zero_of_rowSum_relEq hXs.1 hrow_eq R S cB cA hA hB),
       fun hB ↦ by_contra fun hA ↦ hne
        (star1_zero_of_rowSum_relEq (M := Xsᵀ) (fun y x ↦ hXs.1 x y) hcol_eq R S cA cB hB hA)⟩
  have hinterT : ∀ ℓ : Label (starSig σ 1),
      Xsᵀ * incidenceMatrix (starStruct 1 B) ℓ = incidenceMatrix (starStruct 1 A) ℓ * Ysᵀ ∧
      incidenceMatrix (starStruct 1 B) ℓ * (Ysᵀ)ᵀ = (Xsᵀ)ᵀ * incidenceMatrix (starStruct 1 A) ℓ :=
    fun ℓ ↦ ⟨(hinter ℓ).2.symm, by simp only [Matrix.transpose_transpose]; exact (hinter ℓ).1.symm⟩
  refine fractionalIso_of_nonempty X Y hX_ds hY_ds (fun cB cA hne ↦ ?_) (fun R S hS ↦ ?_)
  · exact ((by simpa using hY_relEq cB cA hne cA.sym ∅ : cA.sym = cA.sym ↔ cB.sym = cA.sym).1
      rfl).symm
  · obtain ⟨s₀, hs₀⟩ := hS
    have hcc1 := star1_coord_comm_left hinter hXs_inl_inr R s₀
    have hcc2 := star1_coord_comm_left (A := B) (B := A) hinterT
      (fun p cB ↦ hXs_inr_inl cB p) R s₀
    have hP_pres : ∀ cB cA, Y cB cA ≠ 0 →
        ((∃ hR : cA.sym = R, ∀ s : Fin (σ.arity R),
            cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
              cA.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) ↔ s ∈ S) ↔
         (∃ hR : cB.sym = R, ∀ s : Fin (σ.arity R),
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
              cB.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) ↔ s ∈ S)) := by
      intro cB cA hne
      have hsym : cA.sym = R ↔ cB.sym = R := by simpa using hY_relEq cB cA hne R ∅
      have hpair : ∀ (hRA : cA.sym = R) (hRB : cB.sym = R) (s : Fin (σ.arity R)),
          cA.tuple (Fin.cast (congrArg σ.arity hRA.symm) s) =
            cA.tuple (Fin.cast (congrArg σ.arity hRA.symm) s₀) ↔
          cB.tuple (Fin.cast (congrArg σ.arity hRB.symm) s) =
            cB.tuple (Fin.cast (congrArg σ.arity hRB.symm) s₀) := by
        intro hRA hRB s
        have h := hY_relEq cB cA hne R {s, s₀}
        exact ⟨fun heq ↦ (h.1 ⟨hRA, pair_eq_forall_mem heq⟩).2 s (by simp) s₀ (by simp),
          fun heq ↦ (h.2 ⟨hRB, pair_eq_forall_mem heq⟩).2 s (by simp) s₀ (by simp)⟩
      exact ⟨fun ⟨hRA, hall⟩ ↦ ⟨hsym.1 hRA, fun s ↦ (hpair hRA (hsym.1 hRA) s).symm.trans (hall s)⟩,
        fun ⟨hRB, hall⟩ ↦ ⟨hsym.2 hRB, fun s ↦ (hpair (hsym.2 hRB) hRB s).trans (hall s)⟩⟩
    exact ⟨star1_nonempty_mul_left X Y R S hs₀ hcc1 hP_pres,
      (star1_nonempty_mul_left Xᵀ Yᵀ R S hs₀ hcc2
        (fun cA cB h ↦ (hP_pres cB cA h).symm)).symm⟩

/-! ### Direction `(←)`: `FractionalIso A B → FractionalIso (starStruct 1 A) (starStruct 1 B)` -/

private lemma star1_labelMatrix_hit0_tupEq {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v}
    [Fintype δ] (D : RelStruct σ δ) (j : Fin 1) (S₀ : Finset (Fin (j.val + 1)))
    (x : StarElem D 1) (C : Constraint (starStruct 1 D)) (hsym : C.sym = starRel (.tupEq j S₀)) :
    labelMatrix (starStruct 1 D) x C = ⟨starRel (.tupEq j S₀), {starIdx0 (.tupEq j S₀)}⟩ ↔
      x = C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩ := by
  rw [labelMatrix_eq_iff]; rcases C with ⟨R', ⟨t, ht⟩⟩
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hsym ⊢; subst hsym
  refine ⟨fun ⟨_, hall⟩ ↦ ((hall (starIdx0 (.tupEq j S₀))).2 (Finset.mem_singleton_self _)).symm,
    fun hx ↦ ⟨rfl, fun i ↦ by
      rw [star1_tupEq_fin_eq j S₀ i]; exact ⟨fun _ ↦ by simp, fun _ ↦ hx.symm⟩⟩⟩

private lemma star1_labelMatrix_hit0_relEq {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v}
    [Fintype δ] (D : RelStruct σ δ) (R₀ : σ.Rel) (S₀ : Finset (Fin (σ.arity R₀)))
    (x : StarElem D 1) (C : Constraint (starStruct 1 D)) (hsym : C.sym = starRel (.relEq R₀ S₀)) :
    labelMatrix (starStruct 1 D) x C = ⟨starRel (.relEq R₀ S₀), {starIdx0 (.relEq R₀ S₀)}⟩ ↔
      x = C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩ := by
  rw [labelMatrix_eq_iff]; rcases C with ⟨R', ⟨t, ht⟩⟩
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hsym ⊢; subst hsym
  refine ⟨fun ⟨_, hall⟩ ↦ ((hall (starIdx0 (.relEq R₀ S₀))).2 (Finset.mem_singleton_self _)).symm,
    fun hx ↦ ⟨rfl, fun i ↦ by
      rw [star1_relEq_fin_eq R₀ S₀ i]; exact ⟨fun _ ↦ by simp, fun _ ↦ hx.symm⟩⟩⟩

private lemma star1_labelMatrix_hit0_tupProj {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v}
    [Fintype δ] (D : RelStruct σ δ) (idx : Fin ((0 : Fin 1).val + 1) → Fin ((0 : Fin 1).val + 1))
    (x : StarElem D 1) (C : Constraint (starStruct 1 D))
    (hsym : C.sym = starRel (.tupProj 0 0 idx)) :
    labelMatrix (starStruct 1 D) x C =
        ⟨starRel (.tupProj 0 0 idx), {starIdx0 (.tupProj 0 0 idx), starIdx1_tupProj idx}⟩ ↔
      x = C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩ := by
  rw [labelMatrix_eq_iff]; rcases C with ⟨R', ⟨t, ht⟩⟩
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hsym ⊢; subst hsym
  obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff 1 D 0 0 idx t).1 ht
  have h01 : t (starIdx1_tupProj idx) = t (starIdx0 (.tupProj 0 0 idx)) := by
    have hcomp : a ∘ idx = a := fun_fin1_ext (congrArg a (fin_zero_add_one_eq _))
    rw [hcomp] at ha1; exact ha1.trans ha0.symm
  refine ⟨fun ⟨_, hall⟩ ↦ ((hall (starIdx0 (.tupProj 0 0 idx))).2 (by simp)).symm,
    fun hx ↦ ⟨rfl, fun i ↦ ?_⟩⟩
  rcases star1_tupProj_fin_cases idx i with rfl | rfl
  · exact ⟨fun _ ↦ Finset.mem_insert_self _ _, fun _ ↦ hx.symm⟩
  · exact ⟨fun _ ↦ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      fun _ ↦ h01.trans hx.symm⟩

private lemma star1_labelMatrix_hit0_relProj {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v}
    [Fintype δ] (D : RelStruct σ δ) (R₀ : σ.Rel)
    (idx : Fin ((0 : Fin 1).val + 1) → Fin (σ.arity R₀))
    (x : StarElem D 1) (C : Constraint (starStruct 1 D))
    (hsym : C.sym = starRel (.relProj R₀ 0 idx)) :
    labelMatrix (starStruct 1 D) x C =
        ⟨starRel (.relProj R₀ 0 idx), {starIdx0 (.relProj R₀ 0 idx)}⟩ ↔
      x = C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩ := by
  rw [labelMatrix_eq_iff]; rcases C with ⟨R', ⟨t, ht⟩⟩
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hsym ⊢; subst hsym
  obtain ⟨_, _, ha0, ha1⟩ := (mem_starStruct_relProj_iff 1 D R₀ 0 idx t).1 ht
  refine ⟨fun ⟨_, hall⟩ ↦
      ((hall (starIdx0 (.relProj R₀ 0 idx))).2 (Finset.mem_singleton_self _)).symm,
    fun hx ↦ ⟨rfl, fun i ↦ ?_⟩⟩
  rcases star1_relProj_fin_cases R₀ idx i with rfl | rfl
  · exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ hx.symm⟩
  · refine ⟨fun h ↦ ?_,
      fun h ↦ (starIdx0_ne_starIdx1_relProj R₀ idx (Finset.mem_singleton.1 h).symm).elim⟩
    have h10 : t (starIdx1_relProj R₀ idx) = t (starIdx0 (.relProj R₀ 0 idx)) := h.trans hx
    exact (Sum.inl_ne_inr (ha1.symm.trans (h10.trans ha0))).elim

private lemma star1_labelMatrix_tupProj_ne {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v}
    [Fintype δ] (D : RelStruct σ δ) (idx : Fin ((0 : Fin 1).val + 1) → Fin ((0 : Fin 1).val + 1))
    {S : Finset (Fin ((starSig σ 1).arity (starRel (.tupProj 0 0 idx))))} (hS : S.Nonempty)
    (hne : S ≠ {starIdx0 (.tupProj 0 0 idx), starIdx1_tupProj idx})
    (x : StarElem D 1) (C : Constraint (starStruct 1 D)) :
    labelMatrix (starStruct 1 D) x C ≠ ⟨starRel (.tupProj 0 0 idx), S⟩ := by
  intro hlab
  obtain ⟨hR', hall⟩ := labelMatrix_eq_iff.1 hlab
  rcases C with ⟨R', ⟨t, ht⟩⟩; dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' hall
  subst hR'
  obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff 1 D 0 0 idx t).1 ht
  have h01 : t (starIdx0 (.tupProj 0 0 idx)) = t (starIdx1_tupProj idx) := by
    have hcomp : a ∘ idx = a := fun_fin1_ext (congrArg a (fin_zero_add_one_eq _))
    rw [hcomp] at ha1; exact ha0.trans ha1.symm
  obtain ⟨r₀, hr₀⟩ := hS
  have htr : t r₀ = x := (hall r₀).2 hr₀
  have ht0 : t (starIdx0 (.tupProj 0 0 idx)) = x := by
    rcases star1_tupProj_fin_cases idx r₀ with rfl | rfl; exacts [htr, h01.trans htr]
  apply hne; ext i; rcases star1_tupProj_fin_cases idx i with rfl | rfl
  exacts [⟨fun _ ↦ Finset.mem_insert_self _ _, fun _ ↦ (hall _).1 ht0⟩,
    ⟨fun _ ↦ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      fun _ ↦ (hall _).1 (h01.symm.trans ht0)⟩]

private lemma star1_labelMatrix_relProj_ne {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v}
    [Fintype δ] (D : RelStruct σ δ) (R₀ : σ.Rel)
    (idx : Fin ((0 : Fin 1).val + 1) → Fin (σ.arity R₀))
    {S : Finset (Fin ((starSig σ 1).arity (starRel (.relProj R₀ 0 idx))))} (hS : S.Nonempty)
    (hne0 : S ≠ {starIdx0 (.relProj R₀ 0 idx)}) (hne1 : S ≠ {starIdx1_relProj R₀ idx})
    (x : StarElem D 1) (C : Constraint (starStruct 1 D)) :
    labelMatrix (starStruct 1 D) x C ≠ ⟨starRel (.relProj R₀ 0 idx), S⟩ := by
  intro hlab
  obtain ⟨hR', hall⟩ := labelMatrix_eq_iff.1 hlab
  rcases C with ⟨R', ⟨t, ht⟩⟩; dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' hall
  subst hR'
  obtain ⟨_, _, ha0, ha1⟩ := (mem_starStruct_relProj_iff 1 D R₀ 0 idx t).1 ht
  have h01 : t (starIdx0 (.relProj R₀ 0 idx)) ≠ t (starIdx1_relProj R₀ idx) := by
    intro h; exact Sum.inr_ne_inl (ha0.symm.trans (h.trans ha1))
  obtain ⟨r₀, hr₀⟩ := hS
  have htr : t r₀ = x := (hall r₀).2 hr₀
  rcases star1_relProj_fin_cases R₀ idx r₀ with rfl | rfl
  · apply hne0; ext i; rcases star1_relProj_fin_cases R₀ idx i with rfl | rfl
    · exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ (hall _).1 htr⟩
    · exact ⟨fun hm ↦ (h01 (htr.trans ((hall _).2 hm).symm)).elim,
        fun hm ↦ (starIdx0_ne_starIdx1_relProj R₀ idx (Finset.mem_singleton.1 hm).symm).elim⟩
  · apply hne1; ext i; rcases star1_relProj_fin_cases R₀ idx i with rfl | rfl
    · exact ⟨fun hm ↦ (h01 (((hall _).2 hm).trans htr.symm)).elim,
        fun hm ↦ (starIdx0_ne_starIdx1_relProj R₀ idx (Finset.mem_singleton.1 hm)).elim⟩
    · exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ (hall _).1 htr⟩

private def star1Xs {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β)
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ) :
    Matrix (StarElem B 1) (StarElem A 1) ℝ :=
  Matrix.of fun y x ↦ match y, x with
    | .inl ⟨_, b⟩, .inl ⟨_, a⟩ => X (b ⟨0, by omega⟩) (a ⟨0, by omega⟩)
    | .inr cB, .inr cA => Y cB cA
    | _, _ => 0

private noncomputable def star1Ys {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β)
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ) :
    Matrix (Constraint (starStruct 1 B)) (Constraint (starStruct 1 A)) ℝ :=
  Matrix.of fun CB CA ↦
    @ite ℝ (CB.sym = CA.sym) (Classical.propDecidable _)
      (star1Xs A B X Y (CB.tuple ⟨0, (starSig σ 1).arity_pos CB.sym⟩)
        (CA.tuple ⟨0, (starSig σ 1).arity_pos CA.sym⟩)) 0

private lemma star1Xs_transpose {σ : RelSig.{u}} {α : Type v} {β : Type w}
    (A : RelStruct σ α) (B : RelStruct σ β)
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ) :
    (star1Xs A B X Y)ᵀ = star1Xs B A Xᵀ Yᵀ := by
  ext x y; cases x <;> cases y <;> rfl

private lemma star1Ys_transpose {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β)
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ) :
    (star1Ys A B X Y)ᵀ = star1Ys B A Xᵀ Yᵀ := by
  ext CA CB
  simp only [Matrix.transpose_apply, star1Ys, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · exact congrFun (congrFun (star1Xs_transpose A B X Y) _) _
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · rfl

private lemma base_Y_preserves_sym_and_pat {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hX : IsDoublyStochastic X) (hY : IsDoublyStochastic Y)
    (hinter : ∀ ℓ : Label σ, X * incidenceMatrix A ℓ = incidenceMatrix B ℓ * Y ∧
      incidenceMatrix A ℓ * Yᵀ = Xᵀ * incidenceMatrix B ℓ) :
    (∀ cB cA, Y cB cA ≠ 0 → cA.sym = cB.sym) ∧
    (∀ cB cA, Y cB cA ≠ 0 → ∀ (R : σ.Rel) (hRA : cA.sym = R) (hRB : cB.sym = R)
      (s₁ s₂ : Fin (σ.arity R)),
      cA.tuple (Fin.cast (congrArg σ.arity hRA.symm) s₁) =
        cA.tuple (Fin.cast (congrArg σ.arity hRA.symm) s₂) ↔
      cB.tuple (Fin.cast (congrArg σ.arity hRB.symm) s₁) =
        cB.tuple (Fin.cast (congrArg σ.arity hRB.symm) s₂)) := by
  classical
  rw [isDoublyStochastic_iff] at hX hY
  have hY_cls : ∀ (R : σ.Rel) (S : Finset (Fin (σ.arity R))), S.Nonempty →
      ∀ (cB : Constraint B) (cA : Constraint A), Y cB cA ≠ 0 →
        ((∃ hR : cA.sym = R, ∃ a : α, ∀ i : Fin (σ.arity R),
            cA.tuple (Fin.cast (congrArg σ.arity hR.symm) i) = a ↔ i ∈ S) ↔
         (∃ hR : cB.sym = R, ∃ b : β, ∀ i : Fin (σ.arity R),
            cB.tuple (Fin.cast (congrArg σ.arity hR.symm) i) = b ↔ i ∈ S)) := by
    intro R S hS cB cA hne
    let fA : Constraint A → ℝ := fun c ↦ ∑ a : α, incidenceMatrix A ⟨R, S⟩ a c
    let fB : Constraint B → ℝ := fun c ↦ ∑ b : β, incidenceMatrix B ⟨R, S⟩ b c
    have hfA_eq := fun c ↦ sum_incidenceMatrix_col_nonempty A R S hS c
    have hfB_eq := fun c ↦ sum_incidenceMatrix_col_nonempty B R S hS c
    have hrow : ∑ c : Constraint A, fA c * Y cB c = fB cB := by
      calc ∑ c : Constraint A, (∑ a : α, incidenceMatrix A ⟨R, S⟩ a c) * Y cB c
          = ∑ a : α, (incidenceMatrix A ⟨R, S⟩ * Yᵀ) a cB := by
            simp_rw [Finset.sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
            exact Finset.sum_comm
        _ = ∑ a : α, (Xᵀ * incidenceMatrix B ⟨R, S⟩) a cB := by rw [(hinter ⟨R, S⟩).2]
        _ = ∑ b : β, (∑ a : α, X b a) * incidenceMatrix B ⟨R, S⟩ b cB := by
            simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_comm
        _ = ∑ b : β, incidenceMatrix B ⟨R, S⟩ b cB := by simp_rw [hX.2.1, one_mul]
    have hfA_01 : ∀ c, 0 ≤ fA c ∧ fA c ≤ 1 := fun c ↦ by
      change 0 ≤ ∑ a, incidenceMatrix A ⟨R, S⟩ a c ∧ ∑ a, incidenceMatrix A ⟨R, S⟩ a c ≤ 1
      rw [hfA_eq]; split_ifs <;> norm_num
    constructor
    · intro hA; by_contra hB
      have hfB0 : fB cB = 0 := by simp only [fB, hfB_eq, hB, ↓reduceIte]
      rw [hfB0] at hrow
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦
        mul_nonneg (hfA_01 c).1 (hY.1 cB c))).1 hrow cA (Finset.mem_univ _)
      have hfA1 : fA cA = 1 := by simp only [fA, hfA_eq, hA, ↓reduceIte]
      rw [hfA1, one_mul] at hterm; exact hne hterm
    · intro hB; by_contra hA
      have hfB1 : fB cB = 1 := by simp only [fB, hfB_eq, hB, ↓reduceIte]
      rw [hfB1] at hrow
      have h1 : ∑ c : Constraint A, (1 - fA c) * Y cB c = 0 := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hY.2.1 cB, hrow, sub_self]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦
        mul_nonneg (sub_nonneg.2 (hfA_01 c).2) (hY.1 cB c))).1 h1 cA (Finset.mem_univ _)
      have hfA0 : fA cA = 0 := by simp only [fA, hfA_eq, hA, ↓reduceIte]
      rw [hfA0, sub_zero, one_mul] at hterm; exact hne hterm
  refine ⟨fun cB cA hne ↦ ?_, fun cB cA hne R hRA hRB s₁ s₂ ↦ ?_⟩
  · let R := cA.sym
    let s₀ : Fin (σ.arity R) := ⟨0, σ.arity_pos R⟩
    let a₀ := cA.tuple s₀
    have hS : (labelSet A a₀ cA).Nonempty := ⟨s₀, (mem_labelSet_iff A a₀ cA s₀).2 rfl⟩
    exact ((hY_cls R _ hS cB cA hne).1
      ⟨rfl, a₀, fun i ↦ (mem_labelSet_iff A a₀ cA i).symm⟩).1.symm
  · rcases cA with ⟨R₁, ⟨uA, huA⟩⟩; rcases cB with ⟨R₂, ⟨uB, huB⟩⟩
    dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hRA hRB ⊢
    subst R₁; subst R₂
    let cA' : Constraint A := Constraint.mk R uA huA
    let cB' : Constraint B := Constraint.mk R uB huB
    refine ⟨fun h12 ↦ ?_, fun h12 ↦ ?_⟩
    · have hS : (labelSet A (uA s₁) cA').Nonempty := ⟨s₁, (mem_labelSet_iff A _ cA' s₁).2 rfl⟩
      obtain ⟨_, b, hb⟩ := (hY_cls R _ hS cB' cA' hne).1
        ⟨rfl, uA s₁, fun i ↦ (mem_labelSet_iff A _ cA' i).symm⟩
      exact ((hb s₁).2 ((mem_labelSet_iff A _ cA' s₁).2 rfl)).trans
        ((hb s₂).2 ((mem_labelSet_iff A _ cA' s₂).2 h12.symm)).symm
    · have hS : (labelSet B (uB s₁) cB').Nonempty := ⟨s₁, (mem_labelSet_iff B _ cB' s₁).2 rfl⟩
      obtain ⟨_, a, ha⟩ := (hY_cls R _ hS cB' cA' hne).2
        ⟨rfl, uB s₁, fun i ↦ (mem_labelSet_iff B _ cB' i).symm⟩
      exact ((ha s₁).2 ((mem_labelSet_iff B _ cB' s₁).2 rfl)).trans
        ((ha s₂).2 ((mem_labelSet_iff B _ cB' s₂).2 h12.symm)).symm

private lemma star1_hasC_iff {σ : RelSig.{u}} [Fintype σ.Rel] {δ : Type v} [Fintype δ]
    (D : RelStruct σ δ) (R : (starSig σ 1).Rel) (x : StarElem D 1) :
    (∃ C : Constraint (starStruct 1 D), C.sym = R ∧
        C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩ = x) ↔
      match R, x with
      | .tupEq _ _, .inl _ => True
      | .tupProj _ _ _, .inl _ => True
      | .relEq R₀ S, .inr c => ∃ hR : c.sym = R₀, ∀ s ∈ S, ∀ s' ∈ S,
          c.tuple (Fin.cast (congrArg σ.arity hR.symm) s) =
          c.tuple (Fin.cast (congrArg σ.arity hR.symm) s')
      | .relProj R₀ _ _, .inr c => c.sym = R₀
      | _, _ => False := by
  induction R using starRel_cases with
  | h1 j S =>
    have hj : j = 0 := fin1_eq_zero j; subst hj
    cases x with
    | inl p =>
      rcases p with ⟨jp, a⟩; have := fin1_eq_zero jp; subst this
      exact iff_true_intro ⟨Constraint.mk (starRel (.tupEq 0 S)) (fun _ ↦ starInl ⟨0, a⟩)
        ((mem_starStruct_tupEq_iff 1 D 0 S _).2 ⟨a, rfl, fun i _ i' _ ↦
          congrArg a ((fin_zero_add_one_eq i).trans (fin_zero_add_one_eq i').symm)⟩), rfl, rfl⟩
    | inr c =>
      exact iff_false_intro fun ⟨⟨R', ⟨t, ht⟩⟩, hR', h0⟩ ↦ by
        dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' h0; subst hR'
        exact Sum.inl_ne_inr
          (((mem_starStruct_tupEq_iff 1 D 0 S t).1 ht).choose_spec.1.symm.trans h0)
  | h2 j j' idx =>
    have hj : j = 0 := fin1_eq_zero j; subst hj; have hj' : j' = 0 := fin1_eq_zero j'; subst hj'
    cases x with
    | inl p =>
      rcases p with ⟨jp, a⟩; have := fin1_eq_zero jp; subst this
      exact iff_true_intro ⟨Constraint.mk (starRel (.tupProj 0 0 idx))
        ![starInl ⟨0, a⟩, starInl ⟨0, a ∘ idx⟩]
        ((mem_starStruct_tupProj_iff 1 D 0 0 idx _).2 ⟨a, rfl, rfl⟩), rfl, rfl⟩
    | inr c =>
      exact iff_false_intro fun ⟨⟨R', ⟨t, ht⟩⟩, hR', h0⟩ ↦ by
        dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' h0; subst hR'
        exact Sum.inl_ne_inr
          (((mem_starStruct_tupProj_iff 1 D 0 0 idx t).1 ht).choose_spec.1.symm.trans h0)
  | h3 R₀ S =>
    cases x with
    | inl p =>
      exact iff_false_intro fun ⟨⟨R', ⟨t, ht⟩⟩, hR', h0⟩ ↦ by
        dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' h0; subst hR'
        obtain ⟨_, _, ha0, _⟩ := (mem_starStruct_relEq_iff 1 D R₀ S t).1 ht
        exact Sum.inr_ne_inl (ha0.symm.trans h0)
    | inr c =>
      refine ⟨fun ⟨⟨R', ⟨t, ht⟩⟩, hR', h0⟩ ↦ ?_, fun ⟨hR, hS⟩ ↦ ?_⟩
      · dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' h0; subst hR'
        obtain ⟨a, ha, ha0, haS⟩ := (mem_starStruct_relEq_iff 1 D R₀ S t).1 ht
        have hc : Constraint.mk R₀ a ha = c := Sum.inr.inj (ha0.symm.trans h0)
        subst hc; exact ⟨rfl, haS⟩
      · rcases c with ⟨R', ⟨a, ha⟩⟩
        dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR hS ⊢; subst hR
        exact ⟨Constraint.mk (starRel (.relEq R' S)) (fun _ ↦ starInr (Constraint.mk R' a ha))
          ((mem_starStruct_relEq_iff 1 D R' S _).2 ⟨a, ha, rfl, hS⟩), rfl, rfl⟩
  | h4 R₀ j idx =>
    have hj : j = 0 := fin1_eq_zero j; subst hj
    cases x with
    | inl p =>
      exact iff_false_intro fun ⟨⟨R', ⟨t, ht⟩⟩, hR', h0⟩ ↦ by
        dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' h0; subst hR'
        obtain ⟨_, _, ha0, _⟩ := (mem_starStruct_relProj_iff 1 D R₀ 0 idx t).1 ht
        exact Sum.inr_ne_inl (ha0.symm.trans h0)
    | inr c =>
      refine ⟨fun ⟨⟨R', ⟨t, ht⟩⟩, hR', h0⟩ ↦ ?_, fun hR ↦ ?_⟩
      · dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hR' h0; subst hR'
        obtain ⟨a, ha, ha0, _⟩ := (mem_starStruct_relProj_iff 1 D R₀ 0 idx t).1 ht
        have hc : Constraint.mk R₀ a ha = c := Sum.inr.inj (ha0.symm.trans h0)
        subst hc; rfl
      · rcases c with ⟨R', ⟨a, ha⟩⟩; dsimp only [Constraint.sym_sigma, starRel] at hR; subst R'
        exact ⟨Constraint.mk (starRel (.relProj R₀ 0 idx))
          ![starInr (Constraint.mk R₀ a ha), starInl ⟨0, a ∘ idx⟩]
          ((mem_starStruct_relProj_iff 1 D R₀ 0 idx _).2 ⟨a, ha, rfl, rfl⟩), rfl, rfl⟩

private lemma star1Xs_hasC {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hY_sym : ∀ cB cA, Y cB cA ≠ 0 → cA.sym = cB.sym)
    (hY_pat : ∀ cB cA, Y cB cA ≠ 0 → ∀ (R : σ.Rel) (hRA : cA.sym = R) (hRB : cB.sym = R)
      (s₁ s₂ : Fin (σ.arity R)),
      cA.tuple (Fin.cast (congrArg σ.arity hRA.symm) s₁) =
        cA.tuple (Fin.cast (congrArg σ.arity hRA.symm) s₂) ↔
      cB.tuple (Fin.cast (congrArg σ.arity hRB.symm) s₁) =
        cB.tuple (Fin.cast (congrArg σ.arity hRB.symm) s₂))
    (R : (starSig σ 1).Rel) (y : StarElem B 1) (x : StarElem A 1) (hne : star1Xs A B X Y y x ≠ 0) :
    (∃ C : Constraint (starStruct 1 A), C.sym = R ∧
        C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩ = x) ↔
      (∃ C : Constraint (starStruct 1 B), C.sym = R ∧
        C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩ = y) := by
  rw [star1_hasC_iff A R x, star1_hasC_iff B R y]
  cases y with
  | inl _ =>
    cases x with
    | inl _ => cases R <;> rfl
    | inr _ => exact (hne rfl).elim
  | inr cB =>
    cases x with
    | inl _ => exact (hne rfl).elim
    | inr cA =>
      have hsym := hY_sym cB cA hne
      cases R with
      | tupEq _ _ => rfl
      | tupProj _ _ _ => rfl
      | relEq R₀ S =>
        exact ⟨fun ⟨hRA, hS⟩ ↦ ⟨hsym.symm.trans hRA, fun s hs s' hs' ↦
            (hY_pat cB cA hne R₀ hRA (hsym.symm.trans hRA) s s').1 (hS s hs s' hs')⟩,
          fun ⟨hRB, hS⟩ ↦ ⟨hsym.trans hRB, fun s hs s' hs' ↦
            (hY_pat cB cA hne R₀ (hsym.trans hRB) hRB s s').2 (hS s hs s' hs')⟩⟩
      | relProj R₀ _ _ => exact ⟨fun h ↦ hsym.symm.trans h, fun h ↦ hsym.trans h⟩

private lemma star1Xs_rowSum_eq_one {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hXr : ∀ b, ∑ a, X b a = 1) (hYr : ∀ cB, ∑ cA, Y cB cA = 1) (y : StarElem B 1) :
    ∑ x : StarElem A 1, star1Xs A B X Y y x = 1 := by
  induction y using starElem_cases with
  | hinl q =>
    rw [sum_starElem]
    have hz : ∑ c : Constraint A, star1Xs A B X Y (starInl q) (starInr c) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hz, add_zero, ← hXr (q.2 ⟨0, by omega⟩)]
    symm; exact Fintype.sum_equiv (fin1TupleEquiv _) _ _ fun _ ↦ rfl
  | hinr cB =>
    rw [sum_starElem]
    have hz : ∑ p : Σ j : Fin 1, Fin (j.val + 1) → α,
        star1Xs A B X Y (starInr cB) (starInl p) = 0 := Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hz, zero_add]; exact hYr cB

private lemma star1Xs_isDoublyStochastic {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hX : IsDoublyStochastic X) (hY : IsDoublyStochastic Y) :
    IsDoublyStochastic (star1Xs A B X Y) := by
  rw [isDoublyStochastic_iff] at hX hY ⊢
  refine ⟨fun y x ↦ ?_, star1Xs_rowSum_eq_one X Y hX.2.1 hY.2.1, fun x ↦ ?_⟩
  · cases y <;> cases x <;> dsimp only [star1Xs, Matrix.of_apply]
    exacts [hX.1 _ _, le_rfl, le_rfl, hY.1 _ _]
  · simpa only [← star1Xs_transpose, Matrix.transpose_apply] using
      star1Xs_rowSum_eq_one (A := B) (B := A) Xᵀ Yᵀ hX.2.2 hY.2.2 x

private lemma star1Ys_rowSum_eq_one {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hX : IsDoublyStochastic X) (hY : IsDoublyStochastic Y)
    (hinter : ∀ ℓ : Label σ, X * incidenceMatrix A ℓ = incidenceMatrix B ℓ * Y ∧
      incidenceMatrix A ℓ * Yᵀ = Xᵀ * incidenceMatrix B ℓ)
    (CB : Constraint (starStruct 1 B)) :
    ∑ CA : Constraint (starStruct 1 A), star1Ys A B X Y CB CA = 1 := by
  classical
  have hXs_ds :=
    (isDoublyStochastic_iff _).1 (star1Xs_isDoublyStochastic (A := A) (B := B) X Y hX hY)
  obtain ⟨hY_sym, hY_pat⟩ := base_Y_preserves_sym_and_pat X Y hX hY hinter
  rw [← hXs_ds.2.1 (CB.tuple ⟨0, (starSig σ 1).arity_pos CB.sym⟩)]
  let s := Finset.univ.filter (fun CA : Constraint (starStruct 1 A) ↦ CA.sym = CB.sym)
  let f : Constraint (starStruct 1 A) → StarElem A 1 :=
    fun CA ↦ CA.tuple ⟨0, (starSig σ 1).arity_pos CA.sym⟩
  have hsub : ∑ CA : Constraint (starStruct 1 A), star1Ys A B X Y CB CA =
      ∑ CA ∈ s, star1Xs A B X Y (CB.tuple ⟨0, (starSig σ 1).arity_pos CB.sym⟩) (f CA) := by
    symm
    calc ∑ CA ∈ s, star1Xs A B X Y (CB.tuple ⟨0, (starSig σ 1).arity_pos CB.sym⟩) (f CA)
        = ∑ CA ∈ s, star1Ys A B X Y CB CA := Finset.sum_congr rfl fun CA hCA ↦ by
            have hsym : CB.sym = CA.sym := (Finset.mem_filter.1 hCA).2.symm
            simp only [star1Ys, Matrix.of_apply, hsym, ↓reduceIte, f]
      _ = ∑ CA : Constraint (starStruct 1 A), star1Ys A B X Y CB CA :=
            Finset.sum_subset (Finset.subset_univ _) fun CA _ hnot ↦ by
              have hne : CB.sym ≠ CA.sym := fun h ↦ hnot (by simp [s, h])
              simp only [star1Ys, Matrix.of_apply, hne, ↓reduceIte]
  rw [hsub, ← Finset.sum_image (fun C₁ h₁ C₂ h₂ h ↦
    star1_constr_inj A ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm) h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot ↦ ?_
  by_contra hne
  obtain ⟨CA, hsym, h0⟩ := (star1Xs_hasC X Y hY_sym hY_pat CB.sym _ x hne).2 ⟨CB, rfl, rfl⟩
  exact hnot (Finset.mem_image.2 ⟨CA, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsym⟩, h0⟩)

private lemma star1_intertwining_left {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (X : Matrix β α ℝ) (Y : Matrix (Constraint B) (Constraint A) ℝ)
    (hX : IsDoublyStochastic X) (hY : IsDoublyStochastic Y)
    (hinter : ∀ ℓ : Label σ, X * incidenceMatrix A ℓ = incidenceMatrix B ℓ * Y ∧
      incidenceMatrix A ℓ * Yᵀ = Xᵀ * incidenceMatrix B ℓ)
    (R : (starSig σ 1).Rel) (S : Finset (Fin ((starSig σ 1).arity R))) (hS : S.Nonempty) :
    star1Xs A B X Y * incidenceMatrix (starStruct 1 A) ⟨R, S⟩ =
      incidenceMatrix (starStruct 1 B) ⟨R, S⟩ * star1Ys A B X Y := by
  classical
  obtain ⟨hY_sym, hY_pat⟩ := base_Y_preserves_sym_and_pat X Y hX hY hinter
  have hhit0 : ∀ (R₀ : (starSig σ 1).Rel) (S₀ : Finset (Fin ((starSig σ 1).arity R₀))),
      (∀ (x : StarElem A 1) (C : Constraint (starStruct 1 A)), C.sym = R₀ →
        (labelMatrix (starStruct 1 A) x C = ⟨R₀, S₀⟩ ↔
          x = C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩)) →
      (∀ (y : StarElem B 1) (C : Constraint (starStruct 1 B)), C.sym = R₀ →
        (labelMatrix (starStruct 1 B) y C = ⟨R₀, S₀⟩ ↔
          y = C.tuple ⟨0, (starSig σ 1).arity_pos C.sym⟩)) →
      star1Xs A B X Y * incidenceMatrix (starStruct 1 A) ⟨R₀, S₀⟩ =
        incidenceMatrix (starStruct 1 B) ⟨R₀, S₀⟩ * star1Ys A B X Y := by
    intro R₀ S₀ honlyA honlyB
    ext y CA
    simp only [Matrix.mul_apply, incidenceMatrix_apply]
    by_cases hsym : CA.sym = R₀
    · rw [Finset.sum_eq_single (CA.tuple ⟨0, (starSig σ 1).arity_pos CA.sym⟩)]
      · simp only [(honlyA _ CA hsym).2 rfl, ↓reduceIte, mul_one]
        by_cases hex : ∃ CB : Constraint (starStruct 1 B), CB.sym = R₀ ∧
            CB.tuple ⟨0, (starSig σ 1).arity_pos CB.sym⟩ = y
        · obtain ⟨CB, hCBsym, hCB0⟩ := hex
          symm; rw [Finset.sum_eq_single CB]
          · simp only [(honlyB y CB hCBsym).2 hCB0.symm, ↓reduceIte, one_mul,
              star1Ys, Matrix.of_apply, hCBsym.trans hsym.symm, hCB0]
          · intro CB' _ hne
            by_cases hlab : labelMatrix (starStruct 1 B) y CB' = ⟨R₀, S₀⟩
            · exfalso; apply hne
              have hsym' : CB'.sym = R₀ := (Sigma.mk.inj hlab).1
              exact star1_constr_inj B (hsym'.trans hCBsym.symm)
                (((honlyB y CB' hsym').1 hlab).symm.trans hCB0.symm)
            · simp [hlab]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hzero : star1Xs A B X Y y (CA.tuple ⟨0, (starSig σ 1).arity_pos CA.sym⟩) = 0 := by
            by_contra hne
            exact hex ((star1Xs_hasC X Y hY_sym hY_pat R₀ y _ hne).1 ⟨CA, hsym, rfl⟩)
          rw [hzero]; symm
          refine Finset.sum_eq_zero fun CB _ ↦ ?_
          by_cases hlab : labelMatrix (starStruct 1 B) y CB = ⟨R₀, S₀⟩
          · exfalso; apply hex
            have hsym' : CB.sym = R₀ := (Sigma.mk.inj hlab).1
            exact ⟨CB, hsym', ((honlyB y CB hsym').1 hlab).symm⟩
          · simp [hlab]
      · intro x _ hne
        have hnot : labelMatrix (starStruct 1 A) x CA ≠ ⟨R₀, S₀⟩ := fun hlab ↦
          hne ((honlyA x CA hsym).1 hlab)
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun x _ ↦ by
        have : labelMatrix (starStruct 1 A) x CA ≠ ⟨R₀, S₀⟩ := fun h ↦ hsym (Sigma.mk.inj h).1
        simp [this]]
      symm; refine Finset.sum_eq_zero fun CB _ ↦ ?_
      by_cases hCBsym : CB.sym = R₀
      · have hne : CB.sym ≠ CA.sym := by rw [hCBsym]; exact Ne.symm hsym
        simp only [star1Ys, Matrix.of_apply, hne, ↓reduceIte, mul_zero]
      · have : labelMatrix (starStruct 1 B) y CB ≠ ⟨R₀, S₀⟩ := fun h ↦ hCBsym (Sigma.mk.inj h).1
        simp [this]
  revert S hS
  induction R using starRel_cases with
  | h1 j S₀ =>
    intro S hS
    have hS_eq : S = {starIdx0 (.tupEq j S₀)} := by
      ext r; rw [star1_tupEq_fin_eq j S₀ r]
      obtain ⟨r', hr'⟩ := hS; rw [star1_tupEq_fin_eq j S₀ r'] at hr'; simp [hr']
    subst hS_eq
    exact hhit0 (starRel (.tupEq j S₀)) {starIdx0 (.tupEq j S₀)}
      (star1_labelMatrix_hit0_tupEq A j S₀) (star1_labelMatrix_hit0_tupEq B j S₀)
  | h2 j j' idx =>
    intro S hS
    have hj : j = 0 := fin1_eq_zero j; subst hj
    have hj' : j' = 0 := fin1_eq_zero j'; subst hj'
    by_cases hS01 : S = {starIdx0 (.tupProj 0 0 idx), starIdx1_tupProj idx}
    · subst hS01
      exact hhit0 (starRel (.tupProj 0 0 idx)) {starIdx0 (.tupProj 0 0 idx), starIdx1_tupProj idx}
        (star1_labelMatrix_hit0_tupProj A idx) (star1_labelMatrix_hit0_tupProj B idx)
    · have hA : incidenceMatrix (starStruct 1 A) ⟨starRel (.tupProj 0 0 idx), S⟩ = 0 := by
        ext x C; exact (incidenceMatrix_apply_eq_zero_iff _ _ _ _).2
          (star1_labelMatrix_tupProj_ne A idx hS hS01 x C)
      have hB : incidenceMatrix (starStruct 1 B) ⟨starRel (.tupProj 0 0 idx), S⟩ = 0 := by
        ext y C; exact (incidenceMatrix_apply_eq_zero_iff _ _ _ _).2
          (star1_labelMatrix_tupProj_ne B idx hS hS01 y C)
      rw [hA, hB]; simp
  | h3 R₀ S₀ =>
    intro S hS
    have hS_eq : S = {starIdx0 (.relEq R₀ S₀)} := by
      ext r; rw [star1_relEq_fin_eq R₀ S₀ r]
      obtain ⟨r', hr'⟩ := hS; rw [star1_relEq_fin_eq R₀ S₀ r'] at hr'; simp [hr']
    subst hS_eq
    exact hhit0 (starRel (.relEq R₀ S₀)) {starIdx0 (.relEq R₀ S₀)}
      (star1_labelMatrix_hit0_relEq A R₀ S₀) (star1_labelMatrix_hit0_relEq B R₀ S₀)
  | h4 R₀ j idx =>
    intro S hS
    have hj : j = 0 := fin1_eq_zero j; subst hj
    by_cases hS0 : S = {starIdx0 (.relProj R₀ 0 idx)}
    · subst hS0
      exact hhit0 (starRel (.relProj R₀ 0 idx)) {starIdx0 (.relProj R₀ 0 idx)}
        (star1_labelMatrix_hit0_relProj A R₀ idx) (star1_labelMatrix_hit0_relProj B R₀ idx)
    · by_cases hS1 : S = {starIdx1_relProj R₀ idx}
      · subst hS1
        let s₀ := idx (0 : Fin 1)
        ext y CA
        simp only [Matrix.mul_apply, incidenceMatrix_apply]
        by_cases hsym : CA.sym = starRel (.relProj R₀ 0 idx)
        · rcases CA with ⟨R', ⟨tA, htA⟩⟩
          dsimp only [Constraint.sym_sigma] at hsym; subst hsym
          obtain ⟨a, ha, ha0, ha1⟩ := (mem_starStruct_relProj_iff 1 A R₀ 0 idx tA).1 htA
          let cA : Constraint A := Constraint.mk R₀ a ha
          let CA' : Constraint (starStruct 1 A) :=
            Constraint.mk (starRel (.relProj R₀ 0 idx)) tA htA
          change ∑ x : StarElem A 1, star1Xs A B X Y y x *
              (@ite ℝ (labelMatrix (starStruct 1 A) x CA' =
                ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩)
                (Classical.propDecidable _) 1 0) =
            ∑ CB : Constraint (starStruct 1 B),
              (@ite ℝ (labelMatrix (starStruct 1 B) y CB =
                ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩)
                (Classical.propDecidable _) 1 0) * star1Ys A B X Y CB CA'
          induction y using starElem_cases with
          | hinl q =>
            rcases q with ⟨jq, b⟩
            have hjq : jq = 0 := fin1_eq_zero jq; subst hjq
            let b₀ := b (0 : Fin 1)
            have hlhs : ∑ x : StarElem A 1, star1Xs A B X Y (starInl ⟨0, b⟩) x *
                (@ite ℝ (labelMatrix (starStruct 1 A) x CA' =
                  ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩)
                  (Classical.propDecidable _) 1 0) = X b₀ (a s₀) := by
              rw [Finset.sum_eq_single (starInl ⟨0, a ∘ idx⟩)]
              · have h1 : labelMatrix (starStruct 1 A) (starInl ⟨0, a ∘ idx⟩) CA' =
                    ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩ :=
                  (star1_labelMatrix_relProj_snd_iff A R₀ idx _ CA').2 ⟨rfl, ha1.symm⟩
                simp only [h1, ↓reduceIte, mul_one]; rfl
              · intro x _ hne
                have hnot : labelMatrix (starStruct 1 A) x CA' ≠
                    ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩ := fun h ↦
                  hne (((star1_labelMatrix_relProj_snd_iff A R₀ idx x CA').1 h).2.trans ha1)
                simp [hnot]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hXeq : X b₀ (a s₀) = ∑ cB : Constraint B, coordInd B R₀ s₀ b₀ cB * Y cB cA := by
              have h1 : X b₀ (a s₀) = ∑ a' : α, X b₀ a' * coordInd A R₀ s₀ a' cA := by
                rw [Finset.sum_eq_single (a s₀)]
                · have hc1 : coordInd A R₀ s₀ (a s₀) cA = 1 := coordInd_pos A ⟨rfl, rfl⟩
                  rw [hc1, mul_one]
                · intro a' _ hne; rw [coordInd_neg A (fun ⟨_, h⟩ ↦ hne h.symm), mul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              rw [h1]
              simp_rw [← sum_incidenceMatrix_mem_coord A R₀ s₀,
                ← sum_incidenceMatrix_mem_coord B R₀ s₀, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
              refine Finset.sum_congr rfl fun T _ ↦ ?_
              split_ifs
              · exact congrFun (congrFun (hinter ⟨R₀, T⟩).1 b₀) cA
              · simp
            rw [hlhs, hXeq]
            let sB := Finset.univ.filter (fun cB : Constraint B ↦ cB.sym = R₀)
            let emb : {cB : Constraint B // cB.sym = R₀} → Constraint (starStruct 1 B) :=
              fun cB ↦
                let tB : Fin ((starSig σ 1).arity (starRel (.relProj R₀ 0 idx))) → StarElem B 1 :=
                  ![starInr cB.1, starInl ⟨0, fun r ↦
                    cB.1.tuple (Fin.cast (congrArg σ.arity cB.2.symm) (idx r))⟩]
                Constraint.mk (starRel (.relProj R₀ 0 idx)) tB (by
                  rcases cB with ⟨⟨RB', ⟨u, hu⟩⟩, hRB'⟩
                  dsimp only [Constraint.sym_sigma] at hRB'; subst RB'
                  exact (mem_starStruct_relProj_iff 1 B R₀ 0 idx _).2 ⟨u, hu, rfl, rfl⟩)
            have hemb_inj : Function.Injective emb := fun c₁ c₂ h ↦ by
              have ht0 := congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)) (0 : Fin 2)
              exact Subtype.ext (Sum.inr.inj ht0)
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hemb_inj h)]
              have hsub_sum : ∑ cB : Constraint B, coordInd B R₀ s₀ b₀ cB * Y cB cA =
                  ∑ cB : {cB : Constraint B // cB.sym = R₀},
                    coordInd B R₀ s₀ b₀ cB.1 * Y cB.1 cA := by
                symm
                calc ∑ cB : {cB : Constraint B // cB.sym = R₀},
                      coordInd B R₀ s₀ b₀ cB.1 * Y cB.1 cA
                    = ∑ cB ∈ sB, coordInd B R₀ s₀ b₀ cB * Y cB cA :=
                      (Finset.sum_subtype sB (p := fun cB : Constraint B ↦ cB.sym = R₀)
                        (fun _ ↦ by simp [sB]) (fun cB ↦ coordInd B R₀ s₀ b₀ cB * Y cB cA)).symm
                  _ = ∑ cB : Constraint B, coordInd B R₀ s₀ b₀ cB * Y cB cA :=
                      Finset.sum_subset (Finset.subset_univ _) fun cB _ hnot ↦ by
                        have hR : cB.sym ≠ R₀ := by simpa [sB] using hnot
                        rw [coordInd_neg B (fun ⟨h, _⟩ ↦ hR h), zero_mul]
              rw [hsub_sum]
              refine Finset.sum_congr rfl fun cB _ ↦ ?_
              have hYeq : star1Ys A B X Y (emb cB) CA' = Y cB.1 cA := by
                have hsym' : (emb cB).sym = CA'.sym := rfl
                simp only [star1Ys, Matrix.of_apply, hsym', ↓reduceIte]
                change star1Xs A B X Y (starInr cB.1) (tA (0 : Fin 2)) = Y cB.1 cA
                rw [ha0]; rfl
              rw [hYeq]; congr 1
              have hiff : (labelMatrix (starStruct 1 B) (starInl ⟨0, b⟩) (emb cB) =
                  ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩) ↔
                  (∃ hR : cB.1.sym = R₀,
                    cB.1.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = b₀) := by
                rw [star1_labelMatrix_relProj_snd_iff B R₀ idx _ (emb cB)]
                refine ⟨fun ⟨_, hx⟩ ↦ ⟨cB.2, ?_⟩, fun ⟨_, hb⟩ ↦ ⟨rfl, ?_⟩⟩
                · exact (congrFun (eq_of_heq (Sigma.mk.inj (Sum.inl.inj hx)).2) (0 : Fin 1)).symm
                · change starInl ⟨0, b⟩ = starInl ⟨0, _⟩
                  congr 2; exact fun_fin1_ext hb.symm
              dsimp only [coordInd]
              split_ifs with h1 h2 h2
              exacts [rfl, (h2 (hiff.1 h1)).elim, (h1 (hiff.2 h2)).elim, rfl]
            · intro CB _ hnot
              by_cases hCBsym : CB.sym = starRel (.relProj R₀ 0 idx)
              · exfalso; apply hnot
                rcases CB with ⟨RB', ⟨tB, htB⟩⟩
                dsimp only [Constraint.sym_sigma] at hCBsym; subst hCBsym
                obtain ⟨u, hu, hb0, hb1⟩ := (mem_starStruct_relProj_iff 1 B R₀ 0 idx tB).1 htB
                refine Finset.mem_image.2 ⟨⟨Constraint.mk R₀ u hu, rfl⟩, Finset.mem_univ _, ?_⟩
                refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun r ↦ ?_)))
                rcases star1_relProj_fin_cases R₀ idx r with rfl | rfl
                exacts [hb0.symm, hb1.symm]
              · have hne : CB.sym ≠ CA'.sym := hCBsym
                simp only [star1Ys, Matrix.of_apply, hne, ↓reduceIte, mul_zero]
          | hinr cB =>
            refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (Finset.sum_eq_zero fun CB _ ↦ ?_).symm
            · by_cases hlab : labelMatrix (starStruct 1 A) x CA' =
                  ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩
              · obtain ⟨_, hx⟩ := (star1_labelMatrix_relProj_snd_iff A R₀ idx x CA').1 hlab
                rw [hx]; change star1Xs A B X Y (starInr cB) (tA (1 : Fin 2)) * _ = 0
                rw [ha1]; exact zero_mul _
              · simp only [hlab, ↓reduceIte, mul_zero]
            · by_cases hlab : labelMatrix (starStruct 1 B) (starInr cB) CB =
                  ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩
              · obtain ⟨hCBsym, hx⟩ := (star1_labelMatrix_relProj_snd_iff B R₀ idx _ CB).1 hlab
                rcases CB with ⟨RB', ⟨tB, htB⟩⟩
                dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hCBsym hx; subst hCBsym
                obtain ⟨_, _, _, hb1⟩ := (mem_starStruct_relProj_iff 1 B R₀ 0 idx tB).1 htB
                exact (Sum.inr_ne_inl (hx.trans hb1)).elim
              · simp only [hlab, ↓reduceIte, zero_mul]
        · refine (Finset.sum_eq_zero fun x _ ↦ by
              have : labelMatrix (starStruct 1 A) x CA ≠
                  ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩ :=
                fun h ↦ hsym (Sigma.mk.inj h).1
              simp [this]).trans (Finset.sum_eq_zero fun CB _ ↦ ?_).symm
          by_cases hCBsym : CB.sym = starRel (.relProj R₀ 0 idx)
          · have hne : CB.sym ≠ CA.sym := by rw [hCBsym]; exact Ne.symm hsym
            simp only [star1Ys, Matrix.of_apply, hne, ↓reduceIte, mul_zero]
          · have : labelMatrix (starStruct 1 B) y CB ≠
                ⟨starRel (.relProj R₀ 0 idx), {starIdx1_relProj R₀ idx}⟩ :=
              fun h ↦ hCBsym (Sigma.mk.inj h).1
            simp [this]
      · have hA : incidenceMatrix (starStruct 1 A) ⟨starRel (.relProj R₀ 0 idx), S⟩ = 0 := by
          ext x C; exact (incidenceMatrix_apply_eq_zero_iff _ _ _ _).2
            (star1_labelMatrix_relProj_ne A R₀ idx hS hS0 hS1 x C)
        have hB : incidenceMatrix (starStruct 1 B) ⟨starRel (.relProj R₀ 0 idx), S⟩ = 0 := by
          ext y C; exact (incidenceMatrix_apply_eq_zero_iff _ _ _ _).2
            (star1_labelMatrix_relProj_ne B R₀ idx hS hS0 hS1 y C)
        rw [hA, hB]; simp

private lemma base_fractionalIso_imp_star1 {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] {A : RelStruct σ α} {B : RelStruct σ β}
    (h : FractionalIso A B) : FractionalIso (starStruct 1 A) (starStruct 1 B) := by
  rw [fractionalIso_iff] at h; rcases h with ⟨X, Y, hX, hY, hinter⟩
  have hinterT : ∀ ℓ : Label σ, Xᵀ * incidenceMatrix B ℓ = incidenceMatrix A ℓ * Yᵀ ∧
      incidenceMatrix B ℓ * (Yᵀ)ᵀ = (Xᵀ)ᵀ * incidenceMatrix A ℓ := fun ℓ ↦
    ⟨(hinter ℓ).2.symm, by simp only [Matrix.transpose_transpose]; exact (hinter ℓ).1.symm⟩
  have hXs_ds := star1Xs_isDoublyStochastic X Y hX hY
  have hYs_ds : IsDoublyStochastic (star1Ys A B X Y) := by
    rw [isDoublyStochastic_iff]
    refine ⟨fun CB CA ↦ by
        simp only [star1Ys, Matrix.of_apply]; split_ifs
        exacts [((isDoublyStochastic_iff _).1 hXs_ds).1 _ _, le_rfl],
      star1Ys_rowSum_eq_one X Y hX hY hinter, fun CA ↦ by
        simpa only [← star1Ys_transpose, Matrix.transpose_apply] using
          star1Ys_rowSum_eq_one (A := B) (B := A) Xᵀ Yᵀ
            (isDoublyStochastic_transpose hX) (isDoublyStochastic_transpose hY) hinterT CA⟩
  refine fractionalIso_of_nonempty (star1Xs A B X Y) (star1Ys A B X Y) hXs_ds hYs_ds
    (fun CB CA hne ↦ by
      by_contra hsym; apply hne; simp only [star1Ys, Matrix.of_apply, Ne.symm hsym, ↓reduceIte])
    (fun R S hS ↦ ⟨star1_intertwining_left X Y hX hY hinter R S hS, ?_⟩)
  have h2 := star1_intertwining_left (A := B) (B := A) Xᵀ Yᵀ
    (isDoublyStochastic_transpose hX) (isDoublyStochastic_transpose hY) hinterT R S hS
  rw [← star1Xs_transpose, ← star1Ys_transpose] at h2; exact h2.symm

/-- Remark at `main.tex:354`: at level `k = 1`, `WLEquiv 1 A B` (fractional isomorphism of
`A*_1` and `B*_1`) coincides with `FractionalIso A B`. -/
theorem wlEquiv_one_iff_fractionalIso {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β] (A : RelStruct σ α) (B : RelStruct σ β) :
    WLEquiv 1 A B ↔ FractionalIso A B :=
  (wlEquiv_iff _ _ _).trans ⟨star1_fractionalIso_imp_base, base_fractionalIso_imp_star1⟩

end Papers.arxiv_2107_02956
