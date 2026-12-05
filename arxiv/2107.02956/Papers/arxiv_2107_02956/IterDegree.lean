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

public import Papers.arxiv_2107_02956.Indecomposable
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Multiset.Count
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Iterated Degree Sequence Equivalence (`(2) ↔ (3)` of Theorem `le:digraph`)

Formalizes the equivalence between identical iterated degree sequences and common equitable
partitions in Theorem `le:digraph` (`main.tex:713-734`).

## Main results

* `commonEquitablePartition_imp_sameIterDegreeSeq`: Theorem `le:digraph`, `(3) → (2)`.
* `sameIterDegreeSeq_imp_commonEquitablePartition`: Theorem `le:digraph`, `(2) → (3)`.
* `fractionalIso_iff_sameIterDegreeSeq`: Theorem `le:digraph`, `(1) ↔ (2)`.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Theorem `le:digraph`: `(3) → (2)` -/

/-- Theorem `le:digraph`, `(3) → (2)` (`main.tex:713-730`): a common equitable partition implies
identical iterated degree sequences. -/
theorem commonEquitablePartition_imp_sameIterDegreeSeq {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : HasCommonEquitablePartition A B) : HasSameIterDegreeSeq A B := by
  classical
  rw [hasCommonEquitablePartition_iff] at h
  rcases h with ⟨n, m, PA, PB, hcEq, hdEq, hPcard, hQcard⟩
  have hconst : ∀ k : ℕ,
      (∀ (i : Fin n) (a : α) (b : β), PA.elemClass a = i → PB.elemClass b = i →
        iterDegree A k (.inl a) = iterDegree B k (.inl b)) ∧
      (∀ (j : Fin m) (ca : Constraint A) (cb : Constraint B),
        PA.constrClass ca = j → PB.constrClass cb = j →
        iterDegree A k (.inr ca) = iterDegree B k (.inr cb)) ∧
      (∀ (i : Fin n) (a₁ a₂ : α), PA.elemClass a₁ = i → PA.elemClass a₂ = i →
        iterDegree A k (.inl a₁) = iterDegree A k (.inl a₂)) ∧
      (∀ (j : Fin m) (c₁ c₂ : Constraint A), PA.constrClass c₁ = j → PA.constrClass c₂ = j →
        iterDegree A k (.inr c₁) = iterDegree A k (.inr c₂)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ _ _ _ _ ↦ by rw [iterDegree_zero_inl, iterDegree_zero_inl],
        fun _ _ _ _ _ ↦ by rw [iterDegree_zero_inr, iterDegree_zero_inr],
        fun _ _ _ _ _ ↦ by rw [iterDegree_zero_inl, iterDegree_zero_inl],
        fun _ _ _ _ _ ↦ by rw [iterDegree_zero_inr, iterDegree_zero_inr]⟩
    | succ k ih =>
      rcases ih with ⟨ihAB_e, ihAB_c, ihAA_e, ihAA_c⟩
      have hstep_elem : ∀ (i : Fin n) (a : α) (b : β), PA.elemClass a = i → PB.elemClass b = i →
          iterDegree A (k + 1) (.inl a) = iterDegree B (k + 1) (.inl b) := by
        intro i a b ha hb
        rw [iterDegree_succ_inl, iterDegree_succ_inl]
        apply Multiset.ext.2
        intro ⟨ℓ, δ⟩
        rw [Multiset.count_map, Multiset.count_map]
        have hcountA :
            (Multiset.filter (fun c : Constraint A ↦ (ℓ, δ) =
              (labelMatrix A a c, iterDegree A k (.inr c))) Finset.univ.val).card =
            ∑ j : Fin m, if ∃ c : Constraint A, PA.constrClass c = j ∧ iterDegree A k (.inr c) = δ
              then PA.cParam ℓ i j else 0 := by
          calc (Multiset.filter (fun c : Constraint A ↦
                  (ℓ, δ) = (labelMatrix A a c, iterDegree A k (.inr c))) Finset.univ.val).card
              = (Finset.univ.filter fun c : Constraint A ↦
                  labelMatrix A a c = ℓ ∧ iterDegree A k (.inr c) = δ).card := by
                    rw [← Finset.filter_val, Finset.card_val]
                    congr 1; ext c; simp [Prod.mk.injEq, eq_comm]
            _ = ∑ j : Fin m, (Finset.univ.filter fun c : Constraint A ↦
                  PA.constrClass c = j ∧ labelMatrix A a c = ℓ ∧
                  iterDegree A k (.inr c) = δ).card := by
                    rw [← Finset.card_biUnion]
                    · congr 1; ext c; simp
                    · intro j₁ _ j₂ _ hne
                      simp only [Function.onFun]
                      rw [Finset.disjoint_left]
                      intro c h1 h2
                      simp only [Finset.mem_filter] at h1 h2
                      exact hne (h1.2.1.symm.trans h2.2.1)
            _ = ∑ j : Fin m, if ∃ c : Constraint A, PA.constrClass c = j ∧
                  iterDegree A k (.inr c) = δ then PA.cParam ℓ i j else 0 := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    split_ifs with hex
                    · rcases hex with ⟨c₀, hc₀j, hc₀δ⟩
                      rw [← PA.eq_cParam i a ha ℓ j, Nat.card_eq_fintype_card, Fintype.card_subtype]
                      congr 1; ext c
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun ⟨hj, hℓ, _⟩ ↦ ⟨hj, hℓ⟩, fun ⟨hj, hℓ⟩ ↦
                        ⟨hj, hℓ, (ihAA_c j c c₀ hj hc₀j).trans hc₀δ⟩⟩
                    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro c _ ⟨hj, _, hδ⟩
                      exact hex ⟨c, hj, hδ⟩
        have hcountB :
            (Multiset.filter (fun c : Constraint B ↦ (ℓ, δ) =
              (labelMatrix B b c, iterDegree B k (.inr c))) Finset.univ.val).card =
            ∑ j : Fin m, if ∃ c : Constraint B, PB.constrClass c = j ∧ iterDegree B k (.inr c) = δ
              then PB.cParam ℓ i j else 0 := by
          have ihBB_c : ∀ (j : Fin m) (c₁ c₂ : Constraint B),
              PB.constrClass c₁ = j → PB.constrClass c₂ = j →
              iterDegree B k (.inr c₁) = iterDegree B k (.inr c₂) := by
            intro j c₁ c₂ h1 h2
            have hpos : 0 < Nat.card {c : Constraint A // PA.constrClass c = j} := by
              rw [hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨c₁, h1⟩⟩, inferInstance⟩
            obtain ⟨⟨ca, hca⟩⟩ := (Nat.card_pos_iff.1 hpos).1
            exact (ihAB_c j ca c₁ hca h1).symm.trans (ihAB_c j ca c₂ hca h2)
          calc (Multiset.filter (fun c : Constraint B ↦
                  (ℓ, δ) = (labelMatrix B b c, iterDegree B k (.inr c))) Finset.univ.val).card
              = (Finset.univ.filter fun c : Constraint B ↦
                  labelMatrix B b c = ℓ ∧ iterDegree B k (.inr c) = δ).card := by
                    rw [← Finset.filter_val, Finset.card_val]
                    congr 1; ext c; simp [Prod.mk.injEq, eq_comm]
            _ = ∑ j : Fin m, (Finset.univ.filter fun c : Constraint B ↦
                  PB.constrClass c = j ∧ labelMatrix B b c = ℓ ∧
                  iterDegree B k (.inr c) = δ).card := by
                    rw [← Finset.card_biUnion]
                    · congr 1; ext c; simp
                    · intro j₁ _ j₂ _ hne
                      simp only [Function.onFun]
                      rw [Finset.disjoint_left]
                      intro c h1 h2
                      simp only [Finset.mem_filter] at h1 h2
                      exact hne (h1.2.1.symm.trans h2.2.1)
            _ = ∑ j : Fin m, if ∃ c : Constraint B, PB.constrClass c = j ∧
                  iterDegree B k (.inr c) = δ then PB.cParam ℓ i j else 0 := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    split_ifs with hex
                    · rcases hex with ⟨c₀, hc₀j, hc₀δ⟩
                      rw [← PB.eq_cParam i b hb ℓ j, Nat.card_eq_fintype_card, Fintype.card_subtype]
                      congr 1; ext c
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun ⟨hj, hℓ, _⟩ ↦ ⟨hj, hℓ⟩, fun ⟨hj, hℓ⟩ ↦
                        ⟨hj, hℓ, (ihBB_c j c c₀ hj hc₀j).trans hc₀δ⟩⟩
                    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro c _ ⟨hj, _, hδ⟩
                      exact hex ⟨c, hj, hδ⟩
        rw [hcountA, hcountB, hcEq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hiff : (∃ c : Constraint A, PA.constrClass c = j ∧ iterDegree A k (.inr c) = δ) ↔
            (∃ c : Constraint B, PB.constrClass c = j ∧ iterDegree B k (.inr c) = δ) := by
          constructor
          · rintro ⟨ca, hca, hδ⟩
            have hpos : 0 < Nat.card {c : Constraint B // PB.constrClass c = j} := by
              rw [← hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨ca, hca⟩⟩, inferInstance⟩
            obtain ⟨⟨cb, hcb⟩⟩ := (Nat.card_pos_iff.1 hpos).1
            exact ⟨cb, hcb, (ihAB_c j ca cb hca hcb).symm.trans hδ⟩
          · rintro ⟨cb, hcb, hδ⟩
            have hpos : 0 < Nat.card {c : Constraint A // PA.constrClass c = j} := by
              rw [hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨cb, hcb⟩⟩, inferInstance⟩
            obtain ⟨⟨ca, hca⟩⟩ := (Nat.card_pos_iff.1 hpos).1
            exact ⟨ca, hca, (ihAB_c j ca cb hca hcb).trans hδ⟩
        simp only [hiff]
      have hstep_constr : ∀ (j : Fin m) (ca : Constraint A) (cb : Constraint B),
          PA.constrClass ca = j → PB.constrClass cb = j →
          iterDegree A (k + 1) (.inr ca) = iterDegree B (k + 1) (.inr cb) := by
        intro j ca cb hca hcb
        rw [iterDegree_succ_inr, iterDegree_succ_inr]
        apply Multiset.ext.2
        intro ⟨ℓ, δ⟩
        rw [Multiset.count_map, Multiset.count_map]
        have hcountA :
            (Multiset.filter (fun a : α ↦ (ℓ, δ) =
              (labelMatrix A a ca, iterDegree A k (.inl a))) Finset.univ.val).card =
            ∑ i : Fin n, if ∃ a : α, PA.elemClass a = i ∧ iterDegree A k (.inl a) = δ
              then PA.dParam ℓ j i else 0 := by
          calc (Multiset.filter (fun a : α ↦
                  (ℓ, δ) = (labelMatrix A a ca, iterDegree A k (.inl a))) Finset.univ.val).card
              = (Finset.univ.filter fun a : α ↦
                  labelMatrix A a ca = ℓ ∧ iterDegree A k (.inl a) = δ).card := by
                    rw [← Finset.filter_val, Finset.card_val]
                    congr 1; ext a; simp [Prod.mk.injEq, eq_comm]
            _ = ∑ i : Fin n, (Finset.univ.filter fun a : α ↦
                  PA.elemClass a = i ∧ labelMatrix A a ca = ℓ ∧
                  iterDegree A k (.inl a) = δ).card := by
                    rw [← Finset.card_biUnion]
                    · congr 1; ext a; simp
                    · intro i₁ _ i₂ _ hne
                      simp only [Function.onFun]
                      rw [Finset.disjoint_left]
                      intro a h1 h2
                      simp only [Finset.mem_filter] at h1 h2
                      exact hne (h1.2.1.symm.trans h2.2.1)
            _ = ∑ i : Fin n, if ∃ a : α, PA.elemClass a = i ∧
                  iterDegree A k (.inl a) = δ then PA.dParam ℓ j i else 0 := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    split_ifs with hex
                    · rcases hex with ⟨a₀, ha₀i, ha₀δ⟩
                      rw [← PA.eq_dParam j ca hca ℓ i, Nat.card_eq_fintype_card,
                        Fintype.card_subtype]
                      congr 1; ext a
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun ⟨hi, hℓ, _⟩ ↦ ⟨hi, hℓ⟩, fun ⟨hi, hℓ⟩ ↦
                        ⟨hi, hℓ, (ihAA_e i a a₀ hi ha₀i).trans ha₀δ⟩⟩
                    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro a _ ⟨hi, _, hδ⟩
                      exact hex ⟨a, hi, hδ⟩
        have hcountB :
            (Multiset.filter (fun b : β ↦ (ℓ, δ) =
              (labelMatrix B b cb, iterDegree B k (.inl b))) Finset.univ.val).card =
            ∑ i : Fin n, if ∃ b : β, PB.elemClass b = i ∧ iterDegree B k (.inl b) = δ
              then PB.dParam ℓ j i else 0 := by
          have ihBB_e : ∀ (i : Fin n) (b₁ b₂ : β), PB.elemClass b₁ = i → PB.elemClass b₂ = i →
              iterDegree B k (.inl b₁) = iterDegree B k (.inl b₂) := by
            intro i b₁ b₂ h1 h2
            have hpos : 0 < Nat.card {a : α // PA.elemClass a = i} := by
              rw [hPcard i]; exact Nat.card_pos_iff.2 ⟨⟨⟨b₁, h1⟩⟩, inferInstance⟩
            obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.1 hpos).1
            exact (ihAB_e i a b₁ ha h1).symm.trans (ihAB_e i a b₂ ha h2)
          calc (Multiset.filter (fun b : β ↦
                  (ℓ, δ) = (labelMatrix B b cb, iterDegree B k (.inl b))) Finset.univ.val).card
              = (Finset.univ.filter fun b : β ↦
                  labelMatrix B b cb = ℓ ∧ iterDegree B k (.inl b) = δ).card := by
                    rw [← Finset.filter_val, Finset.card_val]
                    congr 1; ext b; simp [Prod.mk.injEq, eq_comm]
            _ = ∑ i : Fin n, (Finset.univ.filter fun b : β ↦
                  PB.elemClass b = i ∧ labelMatrix B b cb = ℓ ∧
                  iterDegree B k (.inl b) = δ).card := by
                    rw [← Finset.card_biUnion]
                    · congr 1; ext b; simp
                    · intro i₁ _ i₂ _ hne
                      simp only [Function.onFun]
                      rw [Finset.disjoint_left]
                      intro b h1 h2
                      simp only [Finset.mem_filter] at h1 h2
                      exact hne (h1.2.1.symm.trans h2.2.1)
            _ = ∑ i : Fin n, if ∃ b : β, PB.elemClass b = i ∧
                  iterDegree B k (.inl b) = δ then PB.dParam ℓ j i else 0 := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    split_ifs with hex
                    · rcases hex with ⟨b₀, hb₀i, hb₀δ⟩
                      rw [← PB.eq_dParam j cb hcb ℓ i, Nat.card_eq_fintype_card,
                        Fintype.card_subtype]
                      congr 1; ext b
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun ⟨hi, hℓ, _⟩ ↦ ⟨hi, hℓ⟩, fun ⟨hi, hℓ⟩ ↦
                        ⟨hi, hℓ, (ihBB_e i b b₀ hi hb₀i).trans hb₀δ⟩⟩
                    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro b _ ⟨hi, _, hδ⟩
                      exact hex ⟨b, hi, hδ⟩
        rw [hcountA, hcountB, hdEq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiff : (∃ a : α, PA.elemClass a = i ∧ iterDegree A k (.inl a) = δ) ↔
            (∃ b : β, PB.elemClass b = i ∧ iterDegree B k (.inl b) = δ) := by
          constructor
          · rintro ⟨a, ha, hδ⟩
            have hpos : 0 < Nat.card {b : β // PB.elemClass b = i} := by
              rw [← hPcard i]; exact Nat.card_pos_iff.2 ⟨⟨⟨a, ha⟩⟩, inferInstance⟩
            obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 hpos).1
            exact ⟨b, hb, (ihAB_e i a b ha hb).symm.trans hδ⟩
          · rintro ⟨b, hb, hδ⟩
            have hpos : 0 < Nat.card {a : α // PA.elemClass a = i} := by
              rw [hPcard i]; exact Nat.card_pos_iff.2 ⟨⟨⟨b, hb⟩⟩, inferInstance⟩
            obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.1 hpos).1
            exact ⟨a, ha, (ihAB_e i a b ha hb).trans hδ⟩
        simp only [hiff]
      refine ⟨hstep_elem, hstep_constr, fun i a₁ a₂ h1 h2 ↦ ?_, fun j c₁ c₂ h1 h2 ↦ ?_⟩
      · have hpos : 0 < Nat.card {b : β // PB.elemClass b = i} := by
          rw [← hPcard i]; exact Nat.card_pos_iff.2 ⟨⟨⟨a₁, h1⟩⟩, inferInstance⟩
        obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 hpos).1
        exact (hstep_elem i a₁ b h1 hb).trans (hstep_elem i a₂ b h2 hb).symm
      · have hpos : 0 < Nat.card {c : Constraint B // PB.constrClass c = j} := by
          rw [← hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨c₁, h1⟩⟩, inferInstance⟩
        obtain ⟨⟨cb, hcb⟩⟩ := (Nat.card_pos_iff.1 hpos).1
        exact (hstep_constr j c₁ cb h1 hcb).trans (hstep_constr j c₂ cb h2 hcb).symm
  rw [hasSameIterDegreeSeq_iff]
  intro k
  rcases hconst k with ⟨hAB_e, hAB_c, _, _⟩
  have he : ∀ i : Fin n, {a : α // PA.elemClass a = i} ≃ {b : β // PB.elemClass b = i} := fun i ↦
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hPcard i)
  have hc : ∀ j : Fin m,
      {c : Constraint A // PA.constrClass c = j} ≃ {c : Constraint B // PB.constrClass c = j} :=
    fun j ↦ Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hQcard j)
  let eElem : α ≃ β :=
    (Equiv.sigmaFiberEquiv PA.elemClass).symm.trans
      ((Equiv.sigmaCongrRight he).trans (Equiv.sigmaFiberEquiv PB.elemClass))
  let eConstr : Constraint A ≃ Constraint B :=
    (Equiv.sigmaFiberEquiv PA.constrClass).symm.trans
      ((Equiv.sigmaCongrRight hc).trans (Equiv.sigmaFiberEquiv PB.constrClass))
  let eAll : α ⊕ Constraint A ≃ β ⊕ Constraint B := Equiv.sumCongr eElem eConstr
  have hmap : ∀ x : α ⊕ Constraint A, iterDegree A k x = iterDegree B k (eAll x) := by
    intro x
    cases x with
    | inl a =>
      have hcls : PB.elemClass (eElem a) = PA.elemClass a := (he (PA.elemClass a) ⟨a, rfl⟩).2
      exact hAB_e (PA.elemClass a) a (eElem a) rfl hcls
    | inr c =>
      have hcls : PB.constrClass (eConstr c) = PA.constrClass c :=
        (hc (PA.constrClass c) ⟨c, rfl⟩).2
      exact hAB_c (PA.constrClass c) c (eConstr c) rfl hcls
  have hcomp : iterDegree A k = iterDegree B k ∘ eAll := funext hmap
  rw [hcomp, ← Multiset.map_map]
  congr 1
  have huniv : Finset.univ.val.map eAll = (Finset.univ : Finset (β ⊕ Constraint B)).val := by
    ext y
    rw [Multiset.count_map]
    have hfilt : Multiset.filter (fun x ↦ y = eAll x) Finset.univ.val = {eAll.symm y} := by
      have : Finset.univ.filter (fun x ↦ y = eAll x) = {eAll.symm y} := by
        ext x; simp [eq_comm, Equiv.eq_symm_apply]
      simpa [Finset.filter_val] using congrArg Finset.val this
    rw [hfilt, Multiset.card_singleton]
    simp
  exact huniv

/-! ### Theorem `le:digraph`: `(2) → (3)` -/

private noncomputable def truncElem {σ : RelSig.{u}} :
    (k : ℕ) → IterDegree σ (k + 2) → IterDegree σ (k + 1)
  | 0, m => m.map fun p ↦ (p.1, ULift.up true)
  | k + 1, m => m.map fun p ↦ (p.1, truncConstr k p.2)
where
  truncConstr : (k : ℕ) → IterDegree σ (k + 2) → IterDegree σ (k + 1)
    | 0, m => m.map fun p ↦ (p.1, ULift.up false)
    | k + 1, m => m.map fun p ↦ (p.1, truncElem k p.2)

private lemma truncElem_iterDegree {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} [Fintype α]
    (A : RelStruct σ α) :
    ∀ k : ℕ,
      (∀ a : α, truncElem k (iterDegree A (k + 2) (.inl a)) = iterDegree A (k + 1) (.inl a)) ∧
      (∀ c : Constraint A,
        truncElem.truncConstr k (iterDegree A (k + 2) (.inr c)) =
        iterDegree A (k + 1) (.inr c)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun a ↦ ?_, fun c ↦ ?_⟩
    · simp only [truncElem, iterDegree_succ_inl, iterDegree_zero_inr, Multiset.map_map,
        Function.comp_def]
      rfl
    · simp only [truncElem.truncConstr, iterDegree_succ_inr, iterDegree_zero_inl, Multiset.map_map,
        Function.comp_def]
      rfl
  | succ k ih =>
    refine ⟨fun a ↦ ?_, fun c ↦ ?_⟩
    · simp only [truncElem, iterDegree_succ_inl, Multiset.map_map, Function.comp_def]
      exact congrArg (fun f ↦ Multiset.map f Finset.univ.val) (funext fun c ↦ Prod.ext rfl (ih.2 c))
    · simp only [truncElem.truncConstr, iterDegree_succ_inr, Multiset.map_map, Function.comp_def]
      exact congrArg (fun f ↦ Multiset.map f Finset.univ.val) (funext fun a ↦ Prod.ext rfl (ih.1 a))

private lemma iterDegree_inl_ne_inr_both {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (hcardC : Fintype.card (Constraint A) = Fintype.card (Constraint B)) :
    ∀ k : ℕ,
      (∀ (a : α) (c : Constraint B), iterDegree A k (.inl a) ≠ iterDegree B k (.inr c)) ∧
      (∀ (b : β) (c : Constraint A), iterDegree B k (.inl b) ≠ iterDegree A k (.inr c)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩
    · rw [iterDegree_zero_inl, iterDegree_zero_inr] at h
      exact Bool.false_ne_true (congrArg ULift.down h)
    · rw [iterDegree_zero_inl, iterDegree_zero_inr] at h
      exact Bool.false_ne_true (congrArg ULift.down h)
  | succ k ih =>
    refine ⟨fun a cB heq ↦ ?_, fun b cA heq ↦ ?_⟩
    · have hposA : 0 < Fintype.card (Constraint A) := by
        rw [hcardC]; exact Fintype.card_pos_iff.2 ⟨cB⟩
      obtain ⟨cA⟩ := Fintype.card_pos_iff.1 hposA
      rw [iterDegree_succ_inl, iterDegree_succ_inr] at heq
      have hmem : (labelMatrix A a cA, iterDegree A k (.inr cA)) ∈
          (Finset.univ : Finset (Constraint A)).val.map
            (fun c ↦ (labelMatrix A a c, iterDegree A k (.inr c))) :=
        Multiset.mem_map_of_mem _ (Finset.mem_univ cA)
      rw [heq, Multiset.mem_map] at hmem
      rcases hmem with ⟨b, _, hpair⟩
      exact ih.2 b cA (Prod.mk.inj hpair).2
    · have hposB : 0 < Fintype.card (Constraint B) := by
        rw [← hcardC]; exact Fintype.card_pos_iff.2 ⟨cA⟩
      obtain ⟨cB⟩ := Fintype.card_pos_iff.1 hposB
      rw [iterDegree_succ_inl, iterDegree_succ_inr] at heq
      have hmem : (labelMatrix B b cB, iterDegree B k (.inr cB)) ∈
          (Finset.univ : Finset (Constraint B)).val.map
            (fun c ↦ (labelMatrix B b c, iterDegree B k (.inr c))) :=
        Multiset.mem_map_of_mem _ (Finset.mem_univ cB)
      rw [heq, Multiset.mem_map] at hmem
      rcases hmem with ⟨a, _, hpair⟩
      exact ih.1 a cB (Prod.mk.inj hpair).2

/-- Theorem `le:digraph`, `(2) → (3)` (`main.tex:732-734`): identical iterated degree sequences
imply the existence of a common equitable partition. -/
theorem sameIterDegreeSeq_imp_commonEquitablePartition {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β}
    (h : HasSameIterDegreeSeq A B) : HasCommonEquitablePartition A B := by
  classical
  rw [hasSameIterDegreeSeq_iff] at h
  have h0 := h 0
  have hcardC : Fintype.card (Constraint A) = Fintype.card (Constraint B) := by
    have h0' :
        (Finset.univ : Finset (α ⊕ Constraint A)).val.map (fun x ↦ (iterDegree A 0 x).down) =
        (Finset.univ : Finset (β ⊕ Constraint B)).val.map (fun x ↦ (iterDegree B 0 x).down) := by
      simpa only [Multiset.map_map, Function.comp_def] using
        congrArg (Multiset.map (fun u : IterDegree σ 0 ↦ u.down)) h0
    have hcnt := congrArg (Multiset.count true) h0'
    rw [Multiset.count_map, Multiset.count_map] at hcnt
    have hA : (Multiset.filter
        (fun x : α ⊕ Constraint A ↦ true = (iterDegree A 0 x).down)
        Finset.univ.val).card = Fintype.card (Constraint A) := by
      rw [← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
            | .inl a, hx => by rw [iterDegree_zero_inl] at hx; cases hx
            | .inr c, _ => c
          invFun := fun c ↦ ⟨.inr c, by rw [iterDegree_zero_inr]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            cases x with
            | inl a => rw [iterDegree_zero_inl] at hx; cases hx
            | inr c => rfl
          right_inv := fun _ ↦ rfl }
    have hB : (Multiset.filter
        (fun x : β ⊕ Constraint B ↦ true = (iterDegree B 0 x).down)
        Finset.univ.val).card = Fintype.card (Constraint B) := by
      rw [← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
            | .inl b, hx => by rw [iterDegree_zero_inl] at hx; cases hx
            | .inr c, _ => c
          invFun := fun c ↦ ⟨.inr c, by rw [iterDegree_zero_inr]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            cases x with
            | inl b => rw [iterDegree_zero_inl] at hx; cases hx
            | inr c => rfl
          right_inv := fun _ ↦ rfl }
    rw [← hA, ← hB]
    exact hcnt
  have hdisj := iterDegree_inl_ne_inr_both hcardC
  have hsame_split : ∀ k : ℕ,
      (Finset.univ : Finset α).val.map (fun a ↦ iterDegree A k (.inl a)) =
        (Finset.univ : Finset β).val.map (fun b ↦ iterDegree B k (.inl b)) ∧
      (Finset.univ : Finset (Constraint A)).val.map (fun c ↦ iterDegree A k (.inr c)) =
        (Finset.univ : Finset (Constraint B)).val.map (fun c ↦ iterDegree B k (.inr c)) := by
    intro k
    have hk := h k
    have hsumA : (Finset.univ : Finset (α ⊕ Constraint A)).val.map (iterDegree A k) =
        (Finset.univ : Finset α).val.map (fun a ↦ iterDegree A k (.inl a)) +
        (Finset.univ : Finset (Constraint A)).val.map (fun c ↦ iterDegree A k (.inr c)) := by
      ext δ
      rw [Multiset.count_add, Multiset.count_map, Multiset.count_map, Multiset.count_map]
      simp only [← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype, ← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
            | .inl a, hx => .inl ⟨a, hx⟩
            | .inr c, hx => .inr ⟨c, hx⟩
          invFun := fun
            | .inl ⟨a, hx⟩ => ⟨.inl a, hx⟩
            | .inr ⟨c, hx⟩ => ⟨.inr c, hx⟩
          left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
    have hsumB : (Finset.univ : Finset (β ⊕ Constraint B)).val.map (iterDegree B k) =
        (Finset.univ : Finset β).val.map (fun b ↦ iterDegree B k (.inl b)) +
        (Finset.univ : Finset (Constraint B)).val.map (fun c ↦ iterDegree B k (.inr c)) := by
      ext δ
      rw [Multiset.count_add, Multiset.count_map, Multiset.count_map, Multiset.count_map]
      simp only [← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype, ← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
            | .inl b, hx => .inl ⟨b, hx⟩
            | .inr c, hx => .inr ⟨c, hx⟩
          invFun := fun
            | .inl ⟨b, hx⟩ => ⟨.inl b, hx⟩
            | .inr ⟨c, hx⟩ => ⟨.inr c, hx⟩
          left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
          right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
    rw [hsumA, hsumB] at hk
    constructor
    · ext δ
      have hcnt := congrArg (Multiset.count δ) hk
      rw [Multiset.count_add, Multiset.count_add] at hcnt
      by_cases hmem : δ ∈ (Finset.univ : Finset α).val.map (fun a ↦ iterDegree A k (.inl a))
      · rw [Multiset.mem_map] at hmem
        rcases hmem with ⟨a, _, rfl⟩
        have hzeroA : Multiset.count (iterDegree A k (.inl a))
            ((Finset.univ : Finset (Constraint A)).val.map
              (fun c ↦ iterDegree A k (.inr c))) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨c, _, hc⟩
          have hA_refl : Fintype.card (Constraint A) = Fintype.card (Constraint A) := rfl
          exact (iterDegree_inl_ne_inr_both hA_refl k).1 a c hc.symm
        have hzeroB : Multiset.count (iterDegree A k (.inl a))
            ((Finset.univ : Finset (Constraint B)).val.map
              (fun c ↦ iterDegree B k (.inr c))) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨c, _, hc⟩
          exact (hdisj k).1 a c hc.symm
        omega
      · rw [Multiset.count_eq_zero.2 hmem]
        by_contra hne
        have hpos : 0 < Multiset.count δ
            ((Finset.univ : Finset β).val.map (fun b ↦ iterDegree B k (.inl b))) := by omega
        have hmemB := Multiset.count_pos.1 hpos
        rw [Multiset.mem_map] at hmemB
        rcases hmemB with ⟨b, _, rfl⟩
        have hzeroA : Multiset.count (iterDegree B k (.inl b))
            ((Finset.univ : Finset (Constraint A)).val.map
              (fun c ↦ iterDegree A k (.inr c))) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨c, _, hc⟩
          exact (hdisj k).2 b c hc.symm
        rw [Multiset.count_eq_zero.2 hmem, hzeroA] at hcnt
        omega
    · ext δ
      have hcnt := congrArg (Multiset.count δ) hk
      rw [Multiset.count_add, Multiset.count_add] at hcnt
      by_cases hmem : δ ∈ (Finset.univ : Finset (Constraint A)).val.map
          (fun c ↦ iterDegree A k (.inr c))
      · rw [Multiset.mem_map] at hmem
        rcases hmem with ⟨c, _, rfl⟩
        have hzeroA : Multiset.count (iterDegree A k (.inr c))
            ((Finset.univ : Finset α).val.map (fun a ↦ iterDegree A k (.inl a))) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨a, _, ha⟩
          have hA_refl : Fintype.card (Constraint A) = Fintype.card (Constraint A) := rfl
          exact (iterDegree_inl_ne_inr_both hA_refl k).1 a c ha
        have hzeroB : Multiset.count (iterDegree A k (.inr c))
            ((Finset.univ : Finset β).val.map (fun b ↦ iterDegree B k (.inl b))) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨b, _, hb⟩
          exact (hdisj k).2 b c hb
        omega
      · rw [Multiset.count_eq_zero.2 hmem]
        by_contra hne
        have hpos : 0 < Multiset.count δ
            ((Finset.univ : Finset (Constraint B)).val.map (fun c ↦ iterDegree B k (.inr c))) := by
          omega
        have hmemB := Multiset.count_pos.1 hpos
        rw [Multiset.mem_map] at hmemB
        rcases hmemB with ⟨c, _, rfl⟩
        have hzeroA : Multiset.count (iterDegree B k (.inr c))
            ((Finset.univ : Finset α).val.map (fun a ↦ iterDegree A k (.inl a))) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨a, _, ha⟩
          exact (hdisj k).1 a c ha
        rw [Multiset.count_eq_zero.2 hmem, hzeroA] at hcnt
        omega
  let fE : (k : ℕ) → α ⊕ β → IterDegree σ (k + 1) :=
    fun k x ↦ Sum.elim (fun a ↦ iterDegree A (k + 1) (.inl a))
      (fun b ↦ iterDegree B (k + 1) (.inl b)) x
  let fC : (k : ℕ) → Constraint A ⊕ Constraint B → IterDegree σ (k + 1) :=
    fun k x ↦ Sum.elim (fun c ↦ iterDegree A (k + 1) (.inr c))
      (fun c ↦ iterDegree B (k + 1) (.inr c)) x
  let nE : ℕ → ℕ := fun k ↦ (Finset.univ.image (fE k)).card
  let nC : ℕ → ℕ := fun k ↦ (Finset.univ.image (fC k)).card
  have hE_mono : ∀ k, nE k ≤ nE (k + 1) := by
    intro k
    have hcomp : Finset.univ.image (fE k) =
        (Finset.univ.image (fE (k + 1))).image (truncElem k) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      cases x with
      | inl a => exact ((truncElem_iterDegree A k).1 a).symm
      | inr b => exact ((truncElem_iterDegree B k).1 b).symm
    dsimp only [nE]
    rw [hcomp]
    exact Finset.card_image_le
  have hC_mono : ∀ k, nC k ≤ nC (k + 1) := by
    intro k
    have hcomp : Finset.univ.image (fC k) =
        (Finset.univ.image (fC (k + 1))).image (truncElem.truncConstr k) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      cases x with
      | inl c => exact ((truncElem_iterDegree A k).2 c).symm
      | inr c => exact ((truncElem_iterDegree B k).2 c).symm
    dsimp only [nC]
    rw [hcomp]
    exact Finset.card_image_le
  have hbound : ∀ k, nE k + nC k ≤
      Fintype.card (α ⊕ β) + Fintype.card (Constraint A ⊕ Constraint B) :=
    fun k ↦ Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hstab : ∃ k : ℕ, nE k = nE (k + 1) ∧ nC k = nC (k + 1) := by
    set N := Fintype.card (α ⊕ β) + Fintype.card (Constraint A ⊕ Constraint B)
    by_contra hno
    push Not at hno
    have hstrict : ∀ k, nE k + nC k + 1 ≤ nE (k + 1) + nC (k + 1) := by
      intro k
      have h1 := hE_mono k
      have h2 := hC_mono k
      by_cases heq : nE k = nE (k + 1)
      · have hne := hno k heq
        omega
      · omega
    have hind : ∀ k, nE 0 + nC 0 + k ≤ nE k + nC k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => linarith [hstrict k]
    linarith [hind (N + 1), hbound (N + 1)]
  obtain ⟨k₀, hstabE, hstabC⟩ := hstab
  have hinjE : ∀ x y : α ⊕ β, fE k₀ x = fE k₀ y → fE (k₀ + 1) x = fE (k₀ + 1) y := by
    have himg : (Finset.univ.image (fE (k₀ + 1))).image (truncElem k₀) =
        Finset.univ.image (fE k₀) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      cases x with
      | inl a => exact (truncElem_iterDegree A k₀).1 a
      | inr b => exact (truncElem_iterDegree B k₀).1 b
    have hcard_eq : ((Finset.univ.image (fE (k₀ + 1))).image (truncElem k₀)).card =
        (Finset.univ.image (fE (k₀ + 1))).card := by
      rw [himg]; exact hstabE
    have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
    intro x y hxy
    apply hinjOn (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    have hx : truncElem k₀ (fE (k₀ + 1) x) = fE k₀ x := by
      cases x with
      | inl a => exact (truncElem_iterDegree A k₀).1 a
      | inr b => exact (truncElem_iterDegree B k₀).1 b
    have hy : truncElem k₀ (fE (k₀ + 1) y) = fE k₀ y := by
      cases y with
      | inl a => exact (truncElem_iterDegree A k₀).1 a
      | inr b => exact (truncElem_iterDegree B k₀).1 b
    rw [hx, hy, hxy]
  have hinjC : ∀ x y : Constraint A ⊕ Constraint B,
      fC k₀ x = fC k₀ y → fC (k₀ + 1) x = fC (k₀ + 1) y := by
    have himg : (Finset.univ.image (fC (k₀ + 1))).image (truncElem.truncConstr k₀) =
        Finset.univ.image (fC k₀) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      cases x with
      | inl c => exact (truncElem_iterDegree A k₀).2 c
      | inr c => exact (truncElem_iterDegree B k₀).2 c
    have hcard_eq : ((Finset.univ.image (fC (k₀ + 1))).image (truncElem.truncConstr k₀)).card =
        (Finset.univ.image (fC (k₀ + 1))).card := by
      rw [himg]; exact hstabC
    have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
    intro x y hxy
    apply hinjOn (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    have hx : truncElem.truncConstr k₀ (fC (k₀ + 1) x) = fC k₀ x := by
      cases x with
      | inl c => exact (truncElem_iterDegree A k₀).2 c
      | inr c => exact (truncElem_iterDegree B k₀).2 c
    have hy : truncElem.truncConstr k₀ (fC (k₀ + 1) y) = fC k₀ y := by
      cases y with
      | inl c => exact (truncElem_iterDegree A k₀).2 c
      | inr c => exact (truncElem_iterDegree B k₀).2 c
    rw [hx, hy, hxy]
  let SE : Finset (IterDegree σ (k₀ + 1)) := Finset.univ.image (fE k₀)
  let SC : Finset (IterDegree σ (k₀ + 1)) := Finset.univ.image (fC k₀)
  let eE : SE ≃ Fin SE.card := Fintype.equivFinOfCardEq (Fintype.card_coe SE)
  let eC : SC ≃ Fin SC.card := Fintype.equivFinOfCardEq (Fintype.card_coe SC)
  let pA : α → Fin SE.card :=
    fun a ↦ eE ⟨fE k₀ (.inl a), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let pB : β → Fin SE.card :=
    fun b ↦ eE ⟨fE k₀ (.inr b), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let qA : Constraint A → Fin SC.card :=
    fun c ↦ eC ⟨fC k₀ (.inl c), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let qB : Constraint B → Fin SC.card :=
    fun c ↦ eC ⟨fC k₀ (.inr c), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcA_eq : ∀ (a : α) (ℓ : Label σ) (j : Fin SC.card),
      Nat.card {c : Constraint A // qA c = j ∧ labelMatrix A a c = ℓ} =
      Multiset.count (ℓ, (eC.symm j).1) (fE (k₀ + 1) (.inl a)) := by
    intro a ℓ j
    change Nat.card _ = Multiset.count (ℓ, (eC.symm j).1) (iterDegree A (k₀ + 2) (.inl a))
    rw [iterDegree_succ_inl, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [← Finset.filter_val, Finset.card_val]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hq, hℓ⟩
      refine ⟨hℓ.symm, ?_⟩
      have h1 := congrArg (fun x ↦ (eC.symm x).1) hq
      dsimp only [qA, fC, Sum.elim] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    · rintro ⟨hℓ, hδ⟩
      refine ⟨?_, hℓ.symm⟩
      apply eC.symm.injective
      ext
      dsimp only [qA, fC, Sum.elim]
      rw [Equiv.symm_apply_apply]
      exact hδ.symm
  have hcB_eq : ∀ (b : β) (ℓ : Label σ) (j : Fin SC.card),
      Nat.card {c : Constraint B // qB c = j ∧ labelMatrix B b c = ℓ} =
      Multiset.count (ℓ, (eC.symm j).1) (fE (k₀ + 1) (.inr b)) := by
    intro b ℓ j
    change Nat.card _ = Multiset.count (ℓ, (eC.symm j).1) (iterDegree B (k₀ + 2) (.inl b))
    rw [iterDegree_succ_inl, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [← Finset.filter_val, Finset.card_val]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hq, hℓ⟩
      refine ⟨hℓ.symm, ?_⟩
      have h1 := congrArg (fun x ↦ (eC.symm x).1) hq
      dsimp only [qB, fC, Sum.elim] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    · rintro ⟨hℓ, hδ⟩
      refine ⟨?_, hℓ.symm⟩
      apply eC.symm.injective
      ext
      dsimp only [qB, fC, Sum.elim]
      rw [Equiv.symm_apply_apply]
      exact hδ.symm
  have hdA_eq : ∀ (c : Constraint A) (ℓ : Label σ) (i : Fin SE.card),
      Nat.card {a : α // pA a = i ∧ labelMatrix A a c = ℓ} =
      Multiset.count (ℓ, (eE.symm i).1) (fC (k₀ + 1) (.inl c)) := by
    intro c ℓ i
    change Nat.card _ = Multiset.count (ℓ, (eE.symm i).1) (iterDegree A (k₀ + 2) (.inr c))
    rw [iterDegree_succ_inr, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [← Finset.filter_val, Finset.card_val]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hℓ⟩
      refine ⟨hℓ.symm, ?_⟩
      have h1 := congrArg (fun x ↦ (eE.symm x).1) hp
      dsimp only [pA, fE, Sum.elim] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    · rintro ⟨hℓ, hδ⟩
      refine ⟨?_, hℓ.symm⟩
      apply eE.symm.injective
      ext
      dsimp only [pA, fE, Sum.elim]
      rw [Equiv.symm_apply_apply]
      exact hδ.symm
  have hdB_eq : ∀ (c : Constraint B) (ℓ : Label σ) (i : Fin SE.card),
      Nat.card {b : β // pB b = i ∧ labelMatrix B b c = ℓ} =
      Multiset.count (ℓ, (eE.symm i).1) (fC (k₀ + 1) (.inr c)) := by
    intro c ℓ i
    change Nat.card _ = Multiset.count (ℓ, (eE.symm i).1) (iterDegree B (k₀ + 2) (.inr c))
    rw [iterDegree_succ_inr, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [← Finset.filter_val, Finset.card_val]
    congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hℓ⟩
      refine ⟨hℓ.symm, ?_⟩
      have h1 := congrArg (fun x ↦ (eE.symm x).1) hp
      dsimp only [pB, fE, Sum.elim] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    · rintro ⟨hℓ, hδ⟩
      refine ⟨?_, hℓ.symm⟩
      apply eE.symm.injective
      ext
      dsimp only [pB, fE, Sum.elim]
      rw [Equiv.symm_apply_apply]
      exact hδ.symm
  have hrepE : ∀ i : Fin SE.card, ∃ x : α ⊕ β, fE k₀ x = (eE.symm i).1 := by
    intro i
    have hmem := (eE.symm i).2
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  have hrepC : ∀ j : Fin SC.card, ∃ x : Constraint A ⊕ Constraint B, fC k₀ x = (eC.symm j).1 := by
    intro j
    have hmem := (eC.symm j).2
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  let cP : Label σ → Fin SE.card → Fin SC.card → ℕ :=
    fun ℓ i j ↦ Multiset.count (ℓ, (eC.symm j).1) (fE (k₀ + 1) (hrepE i).choose)
  let dP : Label σ → Fin SC.card → Fin SE.card → ℕ :=
    fun ℓ j i ↦ Multiset.count (ℓ, (eE.symm i).1) (fC (k₀ + 1) (hrepC j).choose)
  let PA : EquitablePartition A (Fin SE.card) (Fin SC.card) :=
    { elemClass := pA
      constrClass := qA
      cParam := cP
      dParam := dP
      eq_cParam := fun i a ha ℓ j ↦ by
        rw [hcA_eq a ℓ j]
        have heq : fE k₀ (.inl a) = fE k₀ (hrepE i).choose := by
          have := congrArg (fun x ↦ (eE.symm x).1) ha
          simpa [pA] using this.trans (hrepE i).choose_spec.symm
        rw [hinjE _ _ heq]
      eq_dParam := fun j c hc ℓ i ↦ by
        rw [hdA_eq c ℓ i]
        have heq : fC k₀ (.inl c) = fC k₀ (hrepC j).choose := by
          have := congrArg (fun x ↦ (eC.symm x).1) hc
          simpa [qA] using this.trans (hrepC j).choose_spec.symm
        rw [hinjC _ _ heq] }
  let PB : EquitablePartition B (Fin SE.card) (Fin SC.card) :=
    { elemClass := pB
      constrClass := qB
      cParam := cP
      dParam := dP
      eq_cParam := fun i b hb ℓ j ↦ by
        rw [hcB_eq b ℓ j]
        have heq : fE k₀ (.inr b) = fE k₀ (hrepE i).choose := by
          have := congrArg (fun x ↦ (eE.symm x).1) hb
          simpa [pB] using this.trans (hrepE i).choose_spec.symm
        rw [hinjE _ _ heq]
      eq_dParam := fun j c hc ℓ i ↦ by
        rw [hdB_eq c ℓ i]
        have heq : fC k₀ (.inr c) = fC k₀ (hrepC j).choose := by
          have := congrArg (fun x ↦ (eC.symm x).1) hc
          simpa [qB] using this.trans (hrepC j).choose_spec.symm
        rw [hinjC _ _ heq] }
  rw [hasCommonEquitablePartition_iff]
  refine ⟨SE.card, SC.card, PA, PB, rfl, rfl, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hcnt := congrArg (Multiset.count (eE.symm i).1) (hsame_split (k₀ + 1)).1
    rw [Multiset.count_map, Multiset.count_map] at hcnt
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    simp only [← Finset.filter_val, Finset.card_val] at hcnt
    convert hcnt using 2
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PA, pA]
      constructor
      · intro h
        have h1 := congrArg (fun x ↦ (eE.symm x).1) h
        dsimp only [fE, Sum.elim] at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1.symm
      · intro h
        apply eE.symm.injective
        ext
        dsimp only [fE, Sum.elim]
        rw [Equiv.symm_apply_apply]
        exact h.symm
    · ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PB, pB]
      constructor
      · intro h
        have h1 := congrArg (fun x ↦ (eE.symm x).1) h
        dsimp only [fE, Sum.elim] at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1.symm
      · intro h
        apply eE.symm.injective
        ext
        dsimp only [fE, Sum.elim]
        rw [Equiv.symm_apply_apply]
        exact h.symm
  · have hcnt := congrArg (Multiset.count (eC.symm j).1) (hsame_split (k₀ + 1)).2
    rw [Multiset.count_map, Multiset.count_map] at hcnt
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    simp only [← Finset.filter_val, Finset.card_val] at hcnt
    convert hcnt using 2
    · ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PA, qA]
      constructor
      · intro h
        have h1 := congrArg (fun x ↦ (eC.symm x).1) h
        dsimp only [fC, Sum.elim] at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1.symm
      · intro h
        apply eC.symm.injective
        ext
        dsimp only [fC, Sum.elim]
        rw [Equiv.symm_apply_apply]
        exact h.symm
    · ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PB, qB]
      constructor
      · intro h
        have h1 := congrArg (fun x ↦ (eC.symm x).1) h
        dsimp only [fC, Sum.elim] at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1.symm
      · intro h
        apply eC.symm.injective
        ext
        dsimp only [fC, Sum.elim]
        rw [Equiv.symm_apply_apply]
        exact h.symm

/-- Equivalence of conditions (1) and (2) in Theorem `le:digraph`. -/
theorem fractionalIso_iff_sameIterDegreeSeq {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    FractionalIso A B ↔ HasSameIterDegreeSeq A B :=
  (fractionalIso_iff_commonEquitablePartition A B).trans
    ⟨commonEquitablePartition_imp_sameIterDegreeSeq, sameIterDegreeSeq_imp_commonEquitablePartition⟩

end Papers.arxiv_2107_02956
