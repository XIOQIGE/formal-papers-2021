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
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Graph Equivalence `(1) ↔ (5)` and Disjoint-Union Equitable Partitions

Formalizes the graph specialization `(1) ↔ (5)` of Theorem `le:digraph` (`main.tex:756-773`) and
the disjoint-union characterization of common equitable partitions (`main.tex:665-672`).

## Main results

* `fractionalIso_imp_graphAdjComm`: Theorem `le:digraph`, `(1) → (5)` for graphs.
* `graphAdjComm_imp_commonEquitablePartition`: Theorem `le:digraph`, `(5) → (3)` for graphs.
* `fractionalIso_iff_graphAdjComm`: Theorem `le:digraph`, `(1) ↔ (5)` for graphs.
* `commonEquitablePartition_iff_sum`: common equitable partition characterization on `A.sum B`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Theorem `le:digraph`: Graph equivalence `(1) ↔ (5)` (`main.tex:756-773`) -/

private lemma graph_labelMatrix_cases {γ : Type*} {G : RelStruct graphSig γ} (hG : IsGraph G)
    (x : γ) (c : Constraint G) :
    (labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩ ↔ graphFst c = x) ∧
    (labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩ ↔ graphSnd c = x) ∧
    (labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩ ↔ graphFst c ≠ x ∧ graphSnd c ≠ x) ∧
    labelMatrix G x c ≠ ⟨(), {(0 : Fin 2), (1 : Fin 2)}⟩ := by
  cases c with
  | mk R t =>
    cases R
    have ht01 : t.1 (0 : Fin 2) ≠ t.1 (1 : Fin 2) := by
      intro heq
      have ht : ![t.1 (0 : Fin 2), t.1 (0 : Fin 2)] = t.1 := by
        ext i; fin_cases i <;> simp [heq]
      exact hG.irrefl (t.1 (0 : Fin 2)) (ht.symm ▸ t.2)
    have hlab_eq : ∀ S : Finset (Fin 2),
        labelMatrix G x ⟨PUnit.unit, t⟩ = ⟨(), S⟩ ↔ ∀ i : Fin 2, t.1 i = x ↔ i ∈ S := by
      intro S
      constructor
      · intro h i
        have hS : labelSet G x ⟨PUnit.unit, t⟩ = S := eq_of_heq (Sigma.mk.inj h).2
        rw [← hS]
        exact (mem_labelSet_iff G x ⟨PUnit.unit, t⟩ i).symm
      · intro h
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext i
        exact (mem_labelSet_iff G x ⟨PUnit.unit, t⟩ i).trans (h i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hlab_eq {(0 : Fin 2)}).trans ⟨fun h ↦ (h (0 : Fin 2)).2 (by simp), fun hx0 i ↦ ?_⟩
      simp only [graphFst_sigma] at hx0
      fin_cases i
      · exact iff_of_true hx0 (by decide)
      · exact iff_of_false (fun hx1 ↦ ht01 (hx0.trans hx1.symm)) (by decide)
    · refine (hlab_eq {(1 : Fin 2)}).trans ⟨fun h ↦ (h (1 : Fin 2)).2 (by simp), fun hx1 i ↦ ?_⟩
      simp only [graphSnd_sigma] at hx1
      fin_cases i
      · exact iff_of_false (fun hx0 ↦ ht01 (hx0.trans hx1.symm)) (by decide)
      · exact iff_of_true hx1 (by decide)
    · refine (hlab_eq (∅ : Finset (Fin 2))).trans ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ i ↦ ?_⟩
      · exact ⟨fun hx0 ↦ by simpa [graphFst_sigma] using (h (0 : Fin 2)).1 hx0,
          fun hx1 ↦ by simpa [graphSnd_sigma] using (h (1 : Fin 2)).1 hx1⟩
      · simp only [graphFst_sigma, graphSnd_sigma] at h0 h1
        fin_cases i
        · simp only [Finset.notMem_empty, iff_false]; exact h0
        · simp only [Finset.notMem_empty, iff_false]; exact h1
    · intro h01
      have hall := (hlab_eq {(0 : Fin 2), (1 : Fin 2)}).1 h01
      have h0 : t.1 (0 : Fin 2) = x := (hall (0 : Fin 2)).2 (by simp)
      have h1 : t.1 (1 : Fin 2) = x := (hall (1 : Fin 2)).2 (by simp)
      exact ht01 (h0.trans h1.symm)

private lemma fin2_finset_cases (S : Finset (Fin 2)) :
    S = {0} ∨ S = {1} ∨ S = ∅ ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]

private lemma graph_adjMatrix_eq_incidence_mul_transpose {α : Type v}
    {A : RelStruct graphSig α} (hA : IsGraph A) :
    adjMatrix A = incidenceMatrix A ⟨(), {(0 : Fin 2)}⟩ *
      (incidenceMatrix A ⟨(), {(1 : Fin 2)}⟩)ᵀ := by
  classical
  ext u v
  rw [adjMatrix_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, incidenceMatrix_apply]
  by_cases huv : ![u, v] ∈ A.rel ()
  · simp only [huv, ↓reduceIte]
    let c0 : Constraint A := Constraint.mk () ![u, v] huv
    rw [Finset.sum_eq_single c0]
    · have hl0 : labelMatrix A u c0 = ⟨(), {(0 : Fin 2)}⟩ :=
        (graph_labelMatrix_cases hA u c0).1.2 rfl
      have hl1 : labelMatrix A v c0 = ⟨(), {(1 : Fin 2)}⟩ :=
        (graph_labelMatrix_cases hA v c0).2.1.2 rfl
      simp [hl0, hl1]
    · intro c _ hc
      by_cases h0 : labelMatrix A u c = ⟨(), {(0 : Fin 2)}⟩
      · by_cases h1 : labelMatrix A v c = ⟨(), {(1 : Fin 2)}⟩
        · exfalso
          apply hc
          cases c with
          | mk R t =>
            cases R
            have ht0 : t.1 (0 : Fin 2) = u :=
              (graph_labelMatrix_cases hA u ⟨PUnit.unit, t⟩).1.1 h0
            have ht1 : t.1 (1 : Fin 2) = v :=
              (graph_labelMatrix_cases hA v ⟨PUnit.unit, t⟩).2.1.1 h1
            refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
            ext i; fin_cases i
            · exact ht0
            · exact ht1
        · simp [h1]
      · simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [huv, ↓reduceIte]
    refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
    by_cases h0 : labelMatrix A u c = ⟨(), {(0 : Fin 2)}⟩
    · by_cases h1 : labelMatrix A v c = ⟨(), {(1 : Fin 2)}⟩
      · exfalso
        have ht0 : graphFst c = u := (graph_labelMatrix_cases hA u c).1.1 h0
        have ht1 : graphSnd c = v := (graph_labelMatrix_cases hA v c).2.1.1 h1
        have hmem := graphFst_graphSnd_mem c
        rw [ht0, ht1] at hmem
        exact huv hmem
      · simp [h1]
    · simp [h0]

/-- Theorem `le:digraph`, `(1) → (5)` (`main.tex:756-766`): for graphs, fractional isomorphism
implies `X * N_A = N_B * X` for some doubly stochastic `X`. -/
theorem fractionalIso_imp_graphAdjComm {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct graphSig α} {B : RelStruct graphSig β}
    (hA : IsGraph A) (hB : IsGraph B) (h : FractionalIso A B) :
    ∃ X : Matrix β α ℝ, IsDoublyStochastic X ∧ X * adjMatrix A = adjMatrix B * X := by
  rw [fractionalIso_iff] at h
  rcases h with ⟨X, Y, hX, _, hinter⟩
  refine ⟨X, hX, ?_⟩
  rw [graph_adjMatrix_eq_incidence_mul_transpose hA,
      graph_adjMatrix_eq_incidence_mul_transpose hB]
  have h0 := (hinter ⟨(), {(0 : Fin 2)}⟩).1
  have h1T : Y * (incidenceMatrix A ⟨(), {(1 : Fin 2)}⟩)ᵀ =
      (incidenceMatrix B ⟨(), {(1 : Fin 2)}⟩)ᵀ * X := by
    have h1 := congrArg Matrix.transpose (hinter ⟨(), {(1 : Fin 2)}⟩).2
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h1
  calc X * (incidenceMatrix A ⟨(), {(0 : Fin 2)}⟩ * (incidenceMatrix A ⟨(), {(1 : Fin 2)}⟩)ᵀ)
      = (X * incidenceMatrix A ⟨(), {(0 : Fin 2)}⟩) *
          (incidenceMatrix A ⟨(), {(1 : Fin 2)}⟩)ᵀ :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (incidenceMatrix B ⟨(), {(0 : Fin 2)}⟩ * Y) *
          (incidenceMatrix A ⟨(), {(1 : Fin 2)}⟩)ᵀ := by rw [h0]
    _ = incidenceMatrix B ⟨(), {(0 : Fin 2)}⟩ *
          (Y * (incidenceMatrix A ⟨(), {(1 : Fin 2)}⟩)ᵀ) :=
          Matrix.mul_assoc _ _ _
    _ = incidenceMatrix B ⟨(), {(0 : Fin 2)}⟩ *
          ((incidenceMatrix B ⟨(), {(1 : Fin 2)}⟩)ᵀ * X) := by rw [h1T]
    _ = (incidenceMatrix B ⟨(), {(0 : Fin 2)}⟩ *
          (incidenceMatrix B ⟨(), {(1 : Fin 2)}⟩)ᵀ) * X :=
          (Matrix.mul_assoc _ _ _).symm

private lemma graph_equitable_from_vertex_partition {γ : Type*} [Fintype γ]
    {G : RelStruct graphSig γ} (hG : IsGraph G) {nI : ℕ}
    (pG : γ → Fin nI) (degC : Fin nI → Fin nI → ℕ) (pSize : Fin nI → ℕ)
    (hpSize : ∀ i : Fin nI, Nat.card {x : γ // pG x = i} = pSize i)
    (hdeg : ∀ (i₁ i₂ : Fin nI) (x : γ), pG x = i₁ →
      Nat.card {x' : γ // pG x' = i₂ ∧ ![x, x'] ∈ G.rel ()} = degC i₁ i₂) :
    let ePair : Fin nI × Fin nI ≃ Fin (nI * nI) := finProdFinEquiv
    let qSize : Fin (nI * nI) → ℕ :=
      fun j ↦ pSize (ePair.symm j).1 * degC (ePair.symm j).1 (ePair.symm j).2
    let cP : Label graphSig → Fin nI → Fin (nI * nI) → ℕ := fun ℓ i j ↦
      let i₁ := (ePair.symm j).1
      let i₂ := (ePair.symm j).2
      match ℓ with
      | ⟨(), S⟩ =>
        let S' : Finset (Fin 2) := S
        if S' = {(0 : Fin 2)} then (if i = i₁ then degC i₁ i₂ else 0)
        else if S' = {(1 : Fin 2)} then (if i = i₂ then degC i₂ i₁ else 0)
        else if S' = (∅ : Finset (Fin 2)) then
          qSize j - (if i = i₁ then degC i₁ i₂ else 0) - (if i = i₂ then degC i₂ i₁ else 0)
        else 0
    let dP : Label graphSig → Fin (nI * nI) → Fin nI → ℕ := fun ℓ j i ↦
      let i₁ := (ePair.symm j).1
      let i₂ := (ePair.symm j).2
      match ℓ with
      | ⟨(), S⟩ =>
        let S' : Finset (Fin 2) := S
        if S' = {(0 : Fin 2)} then (if i = i₁ then 1 else 0)
        else if S' = {(1 : Fin 2)} then (if i = i₂ then 1 else 0)
        else if S' = (∅ : Finset (Fin 2)) then
          pSize i - (if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0)
        else 0
    ∃ PG : EquitablePartition G (Fin nI) (Fin (nI * nI)),
      PG.elemClass = pG ∧ PG.cParam = cP ∧ PG.dParam = dP ∧
      ∀ j : Fin (nI * nI), Nat.card {c : Constraint G // PG.constrClass c = j} = qSize j := by
  classical
  intro ePair qSize cP dP
  let qG : Constraint G → Fin (nI * nI) := fun c ↦ ePair (pG (graphFst c), pG (graphSnd c))
  have hQcard : ∀ j : Fin (nI * nI), Nat.card {c : Constraint G // qG c = j} = qSize j := by
    intro j
    rcases hp : ePair.symm j with ⟨i₁, i₂⟩
    have hqSize_j : qSize j = pSize i₁ * degC i₁ i₂ := by simp [qSize, hp]
    rw [hqSize_j, ← hpSize i₁, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    have hsum : (Finset.univ.filter fun c : Constraint G ↦ qG c = j).card =
        ∑ x ∈ Finset.univ.filter (fun x : γ ↦ pG x = i₁),
          (Finset.univ.filter fun x' : γ ↦ pG x' = i₂ ∧ ![x, x'] ∈ G.rel ()).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun c _ ↦ ⟨graphFst c, graphSnd c⟩) (fun c hc ↦ ?_)
        (fun c₁ _ c₂ _ h ↦ ?_) (fun x hx ↦ ?_)
      · rw [Finset.mem_filter] at hc
        have hpair : (pG (graphFst c), pG (graphSnd c)) = (i₁, i₂) := by
          have := congrArg ePair.symm hc.2; simpa [qG, hp] using this
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2, graphFst_graphSnd_mem c⟩
      · cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
          cases R₁; cases R₂
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          have h0 : t₁.1 (0 : Fin 2) = t₂.1 (0 : Fin 2) := congrArg Sigma.fst h
          have h1 : t₁.1 (1 : Fin 2) = t₂.1 (1 : Fin 2) := eq_of_heq (Sigma.mk.inj h).2
          ext k; fin_cases k
          · exact h0
          · exact h1
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨Constraint.mk () ![x.1, x.2] hx.2.2, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change ePair (pG x.1, pG x.2) = j
        rw [hx.1, hx.2.1]
        exact (congrArg ePair hp).symm.trans (ePair.apply_symm_apply j)
    rw [hsum]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : γ ↦ pG x = i₁),
        (Finset.univ.filter fun x' : γ ↦ pG x' = i₂ ∧ ![x, x'] ∈ G.rel ()).card =
          degC i₁ i₂ := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [← hdeg i₁ i₂ x hx.2, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  let PG : EquitablePartition G (Fin nI) (Fin (nI * nI)) :=
    { elemClass := pG
      constrClass := qG
      cParam := cP
      dParam := dP
      eq_cParam := fun i x hx ℓ j ↦ by
        rcases ℓ with ⟨R, S⟩
        cases R
        rcases hp : ePair.symm j with ⟨i₁, i₂⟩
        have h0_card : Nat.card {c : Constraint G // qG c = j ∧
            labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩} =
            if i = i₁ then degC i₁ i₂ else 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          split_ifs with hi
          · rw [← hdeg i₁ i₂ x (hx.trans hi), Nat.card_eq_fintype_card, Fintype.card_subtype]
            refine Finset.card_bij (fun c _ ↦ graphSnd c) (fun c hc ↦ ?_)
              (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun x' hx' ↦ ?_)
            · rw [Finset.mem_filter] at hc
              have hpair : (pG (graphFst c), pG (graphSnd c)) = (i₁, i₂) := by
                have := congrArg ePair.symm hc.2.1; simpa [qG, hp] using this
              have hc0 : graphFst c = x := (graph_labelMatrix_cases hG x c).1.1 hc.2.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(Prod.mk.inj hpair).2, hc0 ▸ graphFst_graphSnd_mem c⟩
            · rw [Finset.mem_filter] at hc₁ hc₂
              have h1 : graphFst c₁ = x := (graph_labelMatrix_cases hG x c₁).1.1 hc₁.2.2
              have h2 : graphFst c₂ = x := (graph_labelMatrix_cases hG x c₂).1.1 hc₂.2.2
              cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
                cases R₁; cases R₂
                refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
                have h0 : t₁.1 (0 : Fin 2) = t₂.1 (0 : Fin 2) := h1.trans h2.symm
                have h1' : t₁.1 (1 : Fin 2) = t₂.1 (1 : Fin 2) := h
                ext k; fin_cases k
                · exact h0
                · exact h1'
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
              refine ⟨Constraint.mk () ![x, x'] hx'.2, ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, (graph_labelMatrix_cases hG x _).1.2 rfl⟩
              change ePair (pG x, pG x') = j
              rw [hx, hi, hx'.1]
              exact (congrArg ePair hp).symm.trans (ePair.apply_symm_apply j)
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _ ⟨hq, hl⟩
            have hpair : (pG (graphFst c), pG (graphSnd c)) = (i₁, i₂) := by
              have := congrArg ePair.symm hq; simpa [qG, hp] using this
            have hc0 : graphFst c = x := (graph_labelMatrix_cases hG x c).1.1 hl
            exact hi (hx.symm.trans (hc0 ▸ (Prod.mk.inj hpair).1))
        have h1_card : Nat.card {c : Constraint G // qG c = j ∧
            labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩} =
            if i = i₂ then degC i₂ i₁ else 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          split_ifs with hi
          · rw [← hdeg i₂ i₁ x (hx.trans hi), Nat.card_eq_fintype_card, Fintype.card_subtype]
            refine Finset.card_bij (fun c _ ↦ graphFst c) (fun c hc ↦ ?_)
              (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun x' hx' ↦ ?_)
            · rw [Finset.mem_filter] at hc
              have hpair : (pG (graphFst c), pG (graphSnd c)) = (i₁, i₂) := by
                have := congrArg ePair.symm hc.2.1; simpa [qG, hp] using this
              have hc1 : graphSnd c = x := (graph_labelMatrix_cases hG x c).2.1.1 hc.2.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(Prod.mk.inj hpair).1, hG.symm (hc1 ▸ graphFst_graphSnd_mem c)⟩
            · rw [Finset.mem_filter] at hc₁ hc₂
              have h1 : graphSnd c₁ = x := (graph_labelMatrix_cases hG x c₁).2.1.1 hc₁.2.2
              have h2 : graphSnd c₂ = x := (graph_labelMatrix_cases hG x c₂).2.1.1 hc₂.2.2
              cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
                cases R₁; cases R₂
                refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
                have h0 : t₁.1 (0 : Fin 2) = t₂.1 (0 : Fin 2) := h
                have h1' : t₁.1 (1 : Fin 2) = t₂.1 (1 : Fin 2) := h1.trans h2.symm
                ext k; fin_cases k
                · exact h0
                · exact h1'
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
              refine ⟨Constraint.mk () ![x', x] (hG.symm hx'.2), ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, (graph_labelMatrix_cases hG x _).2.1.2 rfl⟩
              change ePair (pG x', pG x) = j
              rw [hx, hi, hx'.1]
              exact (congrArg ePair hp).symm.trans (ePair.apply_symm_apply j)
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _ ⟨hq, hl⟩
            have hpair : (pG (graphFst c), pG (graphSnd c)) = (i₁, i₂) := by
              have := congrArg ePair.symm hq; simpa [qG, hp] using this
            have hc1 : graphSnd c = x := (graph_labelMatrix_cases hG x c).2.1.1 hl
            exact hi (hx.symm.trans (hc1 ▸ (Prod.mk.inj hpair).2))
        have hsplit : Nat.card {c : Constraint G // qG c = j} =
            Nat.card {c : Constraint G // qG c = j ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩} +
            Nat.card {c : Constraint G // qG c = j ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩} +
            Nat.card {c : Constraint G // qG c = j ∧
              labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩} := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have h01_ne : (⟨(), {(0 : Fin 2)}⟩ : Label graphSig) ≠ ⟨(), {(1 : Fin 2)}⟩ := by
            intro h; exact absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide)
          have h0e_ne : (⟨(), {(0 : Fin 2)}⟩ : Label graphSig) ≠ ⟨(), ∅⟩ := by
            intro h; exact absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide)
          have h1e_ne : (⟨(), {(1 : Fin 2)}⟩ : Label graphSig) ≠ ⟨(), ∅⟩ := by
            intro h; exact absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide)
          have hdisj01 : Disjoint
              (Finset.univ.filter fun c : Constraint G ↦
                qG c = j ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩)
              (Finset.univ.filter fun c : Constraint G ↦
                qG c = j ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩) := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact h01_ne (h1.2.2.symm.trans h2.2.2)
          have hdisj2 : Disjoint
              ((Finset.univ.filter fun c : Constraint G ↦
                qG c = j ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩) ∪
               (Finset.univ.filter fun c : Constraint G ↦
                qG c = j ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩))
              (Finset.univ.filter fun c : Constraint G ↦
                qG c = j ∧ labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩) := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with h1 | h1
            · exact h0e_ne (h1.2.2.symm.trans h2.2.2)
            · exact h1e_ne (h1.2.2.symm.trans h2.2.2)
          rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj2]
          congr 1; ext c
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hq
            have hcase : ∀ (R' : Unit) (S' : Finset (Fin 2)),
                labelMatrix G x c = ⟨R', S'⟩ →
                (qG c = j ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩) ∨
                (qG c = j ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩) ∨
                (qG c = j ∧ labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩) := by
              intro R' S' hlab
              cases R'
              rcases fin2_finset_cases S' with rfl | rfl | rfl | rfl
              · exact Or.inl ⟨hq, hlab⟩
              · exact Or.inr (Or.inl ⟨hq, hlab⟩)
              · exact Or.inr (Or.inr ⟨hq, hlab⟩)
              · exact ((graph_labelMatrix_cases hG x c).2.2.2 hlab).elim
            rcases hcase (labelMatrix G x c).1 (labelMatrix G x c).2 rfl with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
        rcases fin2_finset_cases S with rfl | rfl | rfl | rfl
        · dsimp only [cP]; rw [hp]; simp only [↓reduceIte]
          exact h0_card
        · dsimp only [cP]; rw [hp]
          simp only [show ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {0} by decide, ↓reduceIte]
          exact h1_card
        · dsimp only [cP]; rw [hp]
          simp only [show (∅ : Finset (Fin 2)) ≠ {(0 : Fin 2)} by decide,
            show (∅ : Finset (Fin 2)) ≠ {(1 : Fin 2)} by decide, ↓reduceIte]
          change Nat.card {c : Constraint G // qG c = j ∧
            labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩} =
            qSize j - (if i = i₁ then degC i₁ i₂ else 0) - (if i = i₂ then degC i₂ i₁ else 0)
          rw [← hQcard j, hsplit, h0_card, h1_card]
          omega
        · dsimp only [cP]; rw [hp]
          simp only [show ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ {0} by decide,
            show ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ {1} by decide,
            show ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ ∅ by decide, ↓reduceIte]
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro c _ ⟨_, hl⟩
          exact (graph_labelMatrix_cases hG x c).2.2.2 hl
      eq_dParam := fun j c hc ℓ i ↦ by
        rcases ℓ with ⟨R, S⟩
        cases R
        rcases hp : ePair.symm j with ⟨i₁, i₂⟩
        have hpair : (pG (graphFst c), pG (graphSnd c)) = (i₁, i₂) := by
          have := congrArg ePair.symm hc; simpa [qG, hp] using this
        have h0_card : Nat.card {x : γ // pG x = i ∧
            labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩} =
            if i = i₁ then 1 else 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          split_ifs with hi
          · have hfilt : (Finset.univ.filter fun x : γ ↦
                pG x = i ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩) = {graphFst c} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                (graph_labelMatrix_cases hG x c).1]
              exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦
                ⟨hx ▸ (Prod.mk.inj hpair).1.trans hi.symm, hx.symm⟩⟩
            rw [hfilt, Finset.card_singleton]
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨hx, hl⟩
            have hx0 := (graph_labelMatrix_cases hG x c).1.1 hl
            exact hi (hx.symm.trans (hx0 ▸ (Prod.mk.inj hpair).1))
        have h1_card : Nat.card {x : γ // pG x = i ∧
            labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩} =
            if i = i₂ then 1 else 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          split_ifs with hi
          · have hfilt : (Finset.univ.filter fun x : γ ↦
                pG x = i ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩) = {graphSnd c} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                (graph_labelMatrix_cases hG x c).2.1]
              exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦
                ⟨hx ▸ (Prod.mk.inj hpair).2.trans hi.symm, hx.symm⟩⟩
            rw [hfilt, Finset.card_singleton]
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨hx, hl⟩
            have hx1 := (graph_labelMatrix_cases hG x c).2.1.1 hl
            exact hi (hx.symm.trans (hx1 ▸ (Prod.mk.inj hpair).2))
        have hsplit : Nat.card {x : γ // pG x = i} =
            Nat.card {x : γ // pG x = i ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩} +
            Nat.card {x : γ // pG x = i ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩} +
            Nat.card {x : γ // pG x = i ∧
              labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩} := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have h01_ne : (⟨(), {(0 : Fin 2)}⟩ : Label graphSig) ≠ ⟨(), {(1 : Fin 2)}⟩ := by
            intro h; exact absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide)
          have h0e_ne : (⟨(), {(0 : Fin 2)}⟩ : Label graphSig) ≠ ⟨(), ∅⟩ := by
            intro h; exact absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide)
          have h1e_ne : (⟨(), {(1 : Fin 2)}⟩ : Label graphSig) ≠ ⟨(), ∅⟩ := by
            intro h; exact absurd (eq_of_heq (Sigma.mk.inj h).2) (by decide)
          have hdisj01 : Disjoint
              (Finset.univ.filter fun x : γ ↦
                pG x = i ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩)
              (Finset.univ.filter fun x : γ ↦
                pG x = i ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact h01_ne (h1.2.2.symm.trans h2.2.2)
          have hdisj2 : Disjoint
              ((Finset.univ.filter fun x : γ ↦
                pG x = i ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩) ∪
               (Finset.univ.filter fun x : γ ↦
                pG x = i ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩))
              (Finset.univ.filter fun x : γ ↦
                pG x = i ∧ labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with h1 | h1
            · exact h0e_ne (h1.2.2.symm.trans h2.2.2)
            · exact h1e_ne (h1.2.2.symm.trans h2.2.2)
          rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj2]
          congr 1; ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            have hcase : ∀ (R' : Unit) (S' : Finset (Fin 2)),
                labelMatrix G x c = ⟨R', S'⟩ →
                (pG x = i ∧ labelMatrix G x c = ⟨(), {(0 : Fin 2)}⟩) ∨
                (pG x = i ∧ labelMatrix G x c = ⟨(), {(1 : Fin 2)}⟩) ∨
                (pG x = i ∧ labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩) := by
              intro R' S' hlab
              cases R'
              rcases fin2_finset_cases S' with rfl | rfl | rfl | rfl
              · exact Or.inl ⟨hx, hlab⟩
              · exact Or.inr (Or.inl ⟨hx, hlab⟩)
              · exact Or.inr (Or.inr ⟨hx, hlab⟩)
              · exact ((graph_labelMatrix_cases hG x c).2.2.2 hlab).elim
            rcases hcase (labelMatrix G x c).1 (labelMatrix G x c).2 rfl with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        rcases fin2_finset_cases S with rfl | rfl | rfl | rfl
        · dsimp only [dP]; rw [hp]; simp only [↓reduceIte]
          exact h0_card
        · dsimp only [dP]; rw [hp]
          simp only [show ({(1 : Fin 2)} : Finset (Fin 2)) ≠ {0} by decide, ↓reduceIte]
          exact h1_card
        · dsimp only [dP]; rw [hp]
          simp only [show (∅ : Finset (Fin 2)) ≠ {(0 : Fin 2)} by decide,
            show (∅ : Finset (Fin 2)) ≠ {(1 : Fin 2)} by decide, ↓reduceIte]
          change Nat.card {x : γ // pG x = i ∧
            labelMatrix G x c = ⟨(), (∅ : Finset (Fin 2))⟩} =
            pSize i - (if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0)
          rw [← hpSize i, hsplit, h0_card, h1_card]
          omega
        · dsimp only [dP]; rw [hp]
          simp only [show ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ {0} by decide,
            show ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ {1} by decide,
            show ({(0 : Fin 2), 1} : Finset (Fin 2)) ≠ ∅ by decide, ↓reduceIte]
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro x _ ⟨_, hl⟩
          exact (graph_labelMatrix_cases hG x c).2.2.2 hl }
  exact ⟨PG, rfl, rfl, rfl, hQcard⟩

/-- Theorem `le:digraph`, `(5) → (3)` (`main.tex:769-772`): for graphs, `X * N_A = N_B * X`
with doubly stochastic `X` implies the existence of a common equitable partition. -/
theorem graphAdjComm_imp_commonEquitablePartition {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] {A : RelStruct graphSig α} {B : RelStruct graphSig β}
    (hA : IsGraph A) (hB : IsGraph B)
    (h : ∃ X : Matrix β α ℝ, IsDoublyStochastic X ∧ X * adjMatrix A = adjMatrix B * X) :
    HasCommonEquitablePartition A B := by
  classical
  rcases h with ⟨X, hX, hcomm⟩
  have hsymA : (adjMatrix A)ᵀ = adjMatrix A := by
    ext u v
    rw [Matrix.transpose_apply, adjMatrix_apply, adjMatrix_apply]
    by_cases h1 : ![v, u] ∈ A.rel () <;> by_cases h2 : ![u, v] ∈ A.rel ()
    · simp [h1, h2]
    · exact (h2 (hA.symm h1)).elim
    · exact (h1 (hA.symm h2)).elim
    · simp [h1, h2]
  have hsymB : (adjMatrix B)ᵀ = adjMatrix B := by
    ext u v
    rw [Matrix.transpose_apply, adjMatrix_apply, adjMatrix_apply]
    by_cases h1 : ![v, u] ∈ B.rel () <;> by_cases h2 : ![u, v] ∈ B.rel ()
    · simp [h1, h2]
    · exact (h2 (hB.symm h1)).elim
    · exact (h1 (hB.symm h2)).elim
    · simp [h1, h2]
  have hcomm2 : adjMatrix A * Xᵀ = Xᵀ * adjMatrix B := by
    have hT := congrArg Matrix.transpose hcomm
    simp only [Matrix.transpose_mul, hsymA, hsymB] at hT
    exact hT
  let I := (supportGraph X).ConnectedComponent
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let pA : α → Fin (Fintype.card I) := fun a ↦ eI ((supportGraph X).connectedComponentMk (.inr a))
  let pB : β → Fin (Fintype.card I) := fun b ↦ eI ((supportGraph X).connectedComponentMk (.inl b))
  have hzeroX : ∀ (b : β) (a : α),
      (supportGraph X).connectedComponentMk (.inl b) ≠
      (supportGraph X).connectedComponentMk (.inr a) → X b a = 0 := by
    intro b a hne
    by_contra hnz
    exact hne (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable ((supportGraph_adj_inl_inr X b a).2 hnz)))
  have hPcard : ∀ i : Fin (Fintype.card I),
      Nat.card {a : α // pA a = i} = Nat.card {b : β // pB b = i} := by
    intro i
    have ⟨hXiDS, _⟩ := block_doublyStochastic_and_indecomposable hX (eI.symm i)
    have hcard := hXiDS.card_eq
    have heA : {a : α // pA a = i} ≃
        {a : α // (supportGraph X).connectedComponentMk (.inr a) = eI.symm i} :=
      Equiv.subtypeEquivRight fun a ↦
        ⟨fun h ↦ eI.injective (by simpa [pA] using h), fun h ↦ by simp [pA, h]⟩
    have heB : {b : β // pB b = i} ≃
        {b : β // (supportGraph X).connectedComponentMk (.inl b) = eI.symm i} :=
      Equiv.subtypeEquivRight fun b ↦
        ⟨fun h ↦ eI.injective (by simpa [pB] using h), fun h ↦ by simp [pB, h]⟩
    rw [Nat.card_congr heA, Nat.card_congr heB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact hcard.symm
  have hedge : ∀ (i₁ i₂ : Fin (Fintype.card I)),
      ∃ c : ℕ,
        (∀ a : α, pA a = i₁ → Nat.card {a' : α // pA a' = i₂ ∧ ![a, a'] ∈ A.rel ()} = c) ∧
        (∀ b : β, pB b = i₁ → Nat.card {b' : β // pB b' = i₂ ∧ ![b, b'] ∈ B.rel ()} = c) := by
    intro i₁ i₂
    set c₁ := eI.symm i₁
    set c₂ := eI.symm i₂
    let V₁ := {b : β // (supportGraph X).connectedComponentMk (.inl b) = c₁}
    let W₁ := {a : α // (supportGraph X).connectedComponentMk (.inr a) = c₁}
    let V₂ := {b : β // (supportGraph X).connectedComponentMk (.inl b) = c₂}
    let W₂ := {a : α // (supportGraph X).connectedComponentMk (.inr a) = c₂}
    let X₁ : Matrix V₁ W₁ ℝ := Matrix.of fun b a ↦ X b.1 a.1
    let X₂ : Matrix V₂ W₂ ℝ := Matrix.of fun b a ↦ X b.1 a.1
    let N₁ : Matrix W₁ W₂ ℝ := Matrix.of fun a₁ a₂ ↦ adjMatrix A a₁.1 a₂.1
    let N₂ : Matrix V₁ V₂ ℝ := Matrix.of fun b₁ b₂ ↦ adjMatrix B b₁.1 b₂.1
    have ⟨hX₁DS, hX₁Ind⟩ := block_doublyStochastic_and_indecomposable hX c₁
    have ⟨hX₂DS, hX₂Ind⟩ := block_doublyStochastic_and_indecomposable hX c₂
    have hM1 : X₁ * N₁ = N₂ * X₂ := by
      ext b a₂
      have hfull := congrFun (congrFun hcomm b.1) a₂.1
      simp only [Matrix.mul_apply, X₁, X₂, N₁, N₂, Matrix.of_apply] at hfull ⊢
      have hL : (∑ a : W₁, X b.1 a.1 * adjMatrix A a.1 a₂.1) =
          ∑ a : α, X b.1 a * adjMatrix A a a₂.1 :=
        sum_subtype_eq_sum_of_zero
          (fun a ↦ (supportGraph X).connectedComponentMk (.inr a) = c₁)
          (fun a ↦ X b.1 a * adjMatrix A a a₂.1)
          fun a ha ↦ by rw [hzeroX b.1 a (by rw [b.2]; exact Ne.symm ha), zero_mul]
      have hR : (∑ b' : V₂, adjMatrix B b.1 b'.1 * X b'.1 a₂.1) =
          ∑ b' : β, adjMatrix B b.1 b' * X b' a₂.1 :=
        sum_subtype_eq_sum_of_zero
          (fun b' ↦ (supportGraph X).connectedComponentMk (.inl b') = c₂)
          (fun b' ↦ adjMatrix B b.1 b' * X b' a₂.1)
          fun b' hb' ↦ by rw [hzeroX b' a₂.1 (by rw [a₂.2]; exact hb'), mul_zero]
      exact hL.trans (hfull.trans hR.symm)
    have hM2 : N₁ * X₂ᵀ = X₁ᵀ * N₂ := by
      ext a₁ b₂
      have hfull := congrFun (congrFun hcomm2 a₁.1) b₂.1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, X₁, X₂, N₁, N₂,
        Matrix.of_apply] at hfull ⊢
      have hL : (∑ a₂ : W₂, adjMatrix A a₁.1 a₂.1 * X b₂.1 a₂.1) =
          ∑ a₂ : α, adjMatrix A a₁.1 a₂ * X b₂.1 a₂ :=
        sum_subtype_eq_sum_of_zero
          (fun a₂ ↦ (supportGraph X).connectedComponentMk (.inr a₂) = c₂)
          (fun a₂ ↦ adjMatrix A a₁.1 a₂ * X b₂.1 a₂)
          fun a₂ ha₂ ↦ by rw [hzeroX b₂.1 a₂ (by rw [b₂.2]; exact Ne.symm ha₂), mul_zero]
      have hR : (∑ b₁ : V₁, X b₁.1 a₁.1 * adjMatrix B b₁.1 b₂.1) =
          ∑ b₁ : β, X b₁ a₁.1 * adjMatrix B b₁ b₂.1 :=
        sum_subtype_eq_sum_of_zero
          (fun b₁ ↦ (supportGraph X).connectedComponentMk (.inl b₁) = c₁)
          (fun b₁ ↦ X b₁ a₁.1 * adjMatrix B b₁ b₂.1)
          fun b₁ hb₁ ↦ by rw [hzeroX b₁ a₁.1 (by rw [a₁.2]; exact hb₁), zero_mul]
      exact hL.trans (hfull.trans hR.symm)
    obtain ⟨⟨cR, hc1, hc2⟩, _⟩ :=
      indecomposable_matrix_row_col_const_rect hX₁DS hX₁Ind hX₂DS hX₂Ind hM1 hM2
    have hN1_row : ∀ a : W₁,
        (Nat.card {a' : α // pA a' = i₂ ∧ ![a.1, a'] ∈ A.rel ()} : ℝ) = cR := by
      intro a
      have h1 := congrFun hc1 a
      simp only [Matrix.mulVec, dotProduct, N₁, Matrix.of_apply, mul_one] at h1
      simp_rw [adjMatrix_apply] at h1
      have hsum : (∑ a' : W₂, @ite ℝ (![a.1, a'.1] ∈ A.rel ()) (Classical.propDecidable _) 1 0) =
          (Nat.card {a' : α // pA a' = i₂ ∧ ![a.1, a'] ∈ A.rel ()} : ℝ) := by
        have hs := sum_subtype_indicator
          (fun a' : α ↦ (supportGraph X).connectedComponentMk (.inr a') = c₂)
          (fun a' : α ↦ ![a.1, a'] ∈ A.rel ())
        refine (Finset.sum_congr rfl fun a' _ ↦ by split_ifs <;> rfl).trans (hs.trans ?_)
        congr 1
        refine Nat.card_congr (Equiv.subtypeEquivRight fun a' ↦ and_congr_left' ?_)
        exact ⟨fun h ↦ by simp [pA, h, c₂], fun h ↦ eI.injective (by simpa [pA, c₂] using h)⟩
      exact hsum.symm.trans h1
    have hN2_row : ∀ b : V₁,
        (Nat.card {b' : β // pB b' = i₂ ∧ ![b.1, b'] ∈ B.rel ()} : ℝ) = cR := by
      intro b
      have h2 := congrFun hc2 b
      simp only [Matrix.mulVec, dotProduct, N₂, Matrix.of_apply, mul_one] at h2
      simp_rw [adjMatrix_apply] at h2
      have hsum : (∑ b' : V₂, @ite ℝ (![b.1, b'.1] ∈ B.rel ()) (Classical.propDecidable _) 1 0) =
          (Nat.card {b' : β // pB b' = i₂ ∧ ![b.1, b'] ∈ B.rel ()} : ℝ) := by
        have hs := sum_subtype_indicator
          (fun b' : β ↦ (supportGraph X).connectedComponentMk (.inl b') = c₂)
          (fun b' : β ↦ ![b.1, b'] ∈ B.rel ())
        refine (Finset.sum_congr rfl fun b' _ ↦ by split_ifs <;> rfl).trans (hs.trans ?_)
        congr 1
        refine Nat.card_congr (Equiv.subtypeEquivRight fun b' ↦ and_congr_left' ?_)
        exact ⟨fun h ↦ by simp [pB, h, c₂], fun h ↦ eI.injective (by simpa [pB, c₂] using h)⟩
      exact hsum.symm.trans h2
    by_cases hne : Nonempty W₁
    · refine ⟨Nat.card {a' : α // pA a' = i₂ ∧ ![hne.some.1, a'] ∈ A.rel ()},
        fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · have ha' : (supportGraph X).connectedComponentMk (.inr a) = c₁ :=
          eI.injective (by simpa [pA, c₁] using ha)
        exact_mod_cast (hN1_row ⟨a, ha'⟩).trans (hN1_row hne.some).symm
      · have hb' : (supportGraph X).connectedComponentMk (.inl b) = c₁ :=
          eI.injective (by simpa [pB, c₁] using hb)
        exact_mod_cast (hN2_row ⟨b, hb'⟩).trans (hN1_row hne.some).symm
    · have hneV : ¬Nonempty V₁ := by
        intro hV
        have hcard := hX₁DS.card_eq
        have h0 : Fintype.card W₁ = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)
        rw [h0] at hcard
        exact (Fintype.card_pos_iff.2 hV).ne' hcard
      refine ⟨0, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · exact (hne ⟨⟨a, eI.injective (by simpa [pA, c₁] using ha)⟩⟩).elim
      · exact (hneV ⟨⟨b, eI.injective (by simpa [pB, c₁] using hb)⟩⟩).elim
  let degC : Fin (Fintype.card I) → Fin (Fintype.card I) → ℕ :=
    fun i₁ i₂ ↦ (hedge i₁ i₂).choose
  let pSize : Fin (Fintype.card I) → ℕ := fun i ↦ Nat.card {a : α // pA a = i}
  obtain ⟨PA, hpA_eq, hcA_eq, hdA_eq, hqA_card⟩ :=
    graph_equitable_from_vertex_partition hA pA degC pSize (fun _ ↦ rfl)
      (fun i₁ i₂ a ha ↦ (hedge i₁ i₂).choose_spec.1 a ha)
  obtain ⟨PB, hpB_eq, hcB_eq, hdB_eq, hqB_card⟩ :=
    graph_equitable_from_vertex_partition hB pB degC pSize (fun i ↦ (hPcard i).symm)
      (fun i₁ i₂ b hb ↦ (hedge i₁ i₂).choose_spec.2 b hb)
  rw [hasCommonEquitablePartition_iff]
  refine ⟨Fintype.card I, Fintype.card I * Fintype.card I, PA, PB,
    hcA_eq.trans hcB_eq.symm, hdA_eq.trans hdB_eq.symm, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hpA_eq, hpB_eq]; exact hPcard i
  · rw [hqA_card j, hqB_card j]

/-- Equivalence of conditions (1) and (5) in Theorem `le:digraph` for graphs. -/
theorem fractionalIso_iff_graphAdjComm {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct graphSig α} {B : RelStruct graphSig β}
    (hA : IsGraph A) (hB : IsGraph B) :
    FractionalIso A B ↔
      ∃ X : Matrix β α ℝ, IsDoublyStochastic X ∧ X * adjMatrix A = adjMatrix B * X :=
  ⟨fractionalIso_imp_graphAdjComm hA hB,
   fun h ↦ commonEquitablePartition_imp_fractionalIso
     (graphAdjComm_imp_commonEquitablePartition hA hB h)⟩

/-! ### Disjoint-union characterization of common equitable partitions (`main.tex:665-672`) -/

/-- Two `σ`-structures `A` and `B` have a common equitable partition iff their disjoint union
`A.sum B` has an equitable partition with equal class sizes in `A` and `B`. -/
theorem commonEquitablePartition_iff_sum {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    HasCommonEquitablePartition A B ↔
      ∃ (n m : ℕ) (P : EquitablePartition (A.sum B) (Fin n) (Fin m)),
        (∀ i : Fin n,
          Nat.card {a : α // P.elemClass (.inl a) = i} =
          Nat.card {b : β // P.elemClass (.inr b) = i}) ∧
        (∀ j : Fin m,
          Nat.card {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j} =
          Nat.card {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j}) := by
  classical
  have hlab_inl_inl : ∀ (a : α) (c : Constraint A),
      labelMatrix (A.sum B) (.inl a) ((A.inlHom B).mapConstraint c) = labelMatrix A a c := by
    intro a c
    refine Sigma.ext rfl (heq_of_eq ?_)
    change labelSet (A.sum B) (.inl a) ((A.inlHom B).mapConstraint c) = labelSet A a c
    ext i
    have h1 := mem_labelSet_iff (A.sum B) (.inl a) ((A.inlHom B).mapConstraint c) i
    have h2 := mem_labelSet_iff A a c i
    refine h1.trans (Iff.trans ?_ h2.symm)
    change (A.inlHom B) (c.tuple i) = Sum.inl a ↔ c.tuple i = a
    rw [RelStruct.inlHom_apply, Sum.inl.inj_iff]
  have hlab_inr_inr : ∀ (b : β) (c : Constraint B),
      labelMatrix (A.sum B) (.inr b) ((A.inrHom B).mapConstraint c) = labelMatrix B b c := by
    intro b c
    refine Sigma.ext rfl (heq_of_eq ?_)
    change labelSet (A.sum B) (.inr b) ((A.inrHom B).mapConstraint c) = labelSet B b c
    ext i
    have h1 := mem_labelSet_iff (A.sum B) (.inr b) ((A.inrHom B).mapConstraint c) i
    have h2 := mem_labelSet_iff B b c i
    refine h1.trans (Iff.trans ?_ h2.symm)
    change (A.inrHom B) (c.tuple i) = Sum.inr b ↔ c.tuple i = b
    rw [RelStruct.inrHom_apply, Sum.inr.inj_iff]
  have hlab_inl_inr : ∀ (a : α) (c : Constraint B),
      labelMatrix (A.sum B) (.inl a) ((A.inrHom B).mapConstraint c) = ⟨c.sym, ∅⟩ := by
    intro a c
    refine Sigma.ext rfl (heq_of_eq ?_)
    change labelSet (A.sum B) (.inl a) ((A.inrHom B).mapConstraint c) = ∅
    ext i
    rw [mem_labelSet_iff (A.sum B)]
    simp only [Finset.notMem_empty, iff_false]
    change (A.inrHom B) (c.tuple i) ≠ Sum.inl a
    rw [RelStruct.inrHom_apply]
    exact Sum.inr_ne_inl
  have hlab_inr_inl : ∀ (b : β) (c : Constraint A),
      labelMatrix (A.sum B) (.inr b) ((A.inlHom B).mapConstraint c) = ⟨c.sym, ∅⟩ := by
    intro b c
    refine Sigma.ext rfl (heq_of_eq ?_)
    change labelSet (A.sum B) (.inr b) ((A.inlHom B).mapConstraint c) = ∅
    ext i
    rw [mem_labelSet_iff (A.sum B)]
    simp only [Finset.notMem_empty, iff_false]
    change (A.inlHom B) (c.tuple i) ≠ Sum.inr b
    rw [RelStruct.inlHom_apply]
    exact Sum.inl_ne_inr
  constructor
  · intro h
    rw [hasCommonEquitablePartition_iff] at h
    rcases h with ⟨n, m, PA, PB, hcEq, hdEq, hPcard, hQcard⟩
    let eC := constraintSumEquiv A B
    let elemC : α ⊕ β → Fin n := Sum.elim PA.elemClass PB.elemClass
    let constrC : Constraint (A.sum B) → Fin m := fun c ↦
      Sum.elim PA.constrClass PB.constrClass (eC.symm c)
    have hconstr_inl : ∀ c : Constraint A,
        constrC ((A.inlHom B).mapConstraint c) = PA.constrClass c := fun c ↦ by
      dsimp only [constrC]
      rw [← constraintSumEquiv_inl A B c]
      change Sum.elim PA.constrClass PB.constrClass (eC.symm (eC (.inl c))) = PA.constrClass c
      rw [Equiv.symm_apply_apply]; rfl
    have hconstr_inr : ∀ c : Constraint B,
        constrC ((A.inrHom B).mapConstraint c) = PB.constrClass c := fun c ↦ by
      dsimp only [constrC]
      rw [← constraintSumEquiv_inr A B c]
      change Sum.elim PA.constrClass PB.constrClass (eC.symm (eC (.inr c))) = PB.constrClass c
      rw [Equiv.symm_apply_apply]; rfl
    have hsym_unique_A : ∀ (j : Fin m) (c₁ c₂ : Constraint A),
        PA.constrClass c₁ = j → PA.constrClass c₂ = j → c₁.sym = c₂.sym := by
      intro j c₁ c₂ h1 h2
      let a₀ := c₂.tuple ⟨0, σ.arity_pos c₂.sym⟩
      let i₀ := PA.elemClass a₀
      let ℓ₀ := labelMatrix A a₀ c₂
      have hpos : 0 < PA.dParam ℓ₀ j i₀ := by
        rw [← PA.eq_dParam j c₂ h2 ℓ₀ i₀]
        exact Nat.card_pos_iff.2 ⟨⟨⟨a₀, rfl, rfl⟩⟩, inferInstance⟩
      rw [← PA.eq_dParam j c₁ h1 ℓ₀ i₀] at hpos
      obtain ⟨⟨a', _, hlab'⟩⟩ := (Nat.card_pos_iff.1 hpos).1
      exact (Sigma.mk.inj hlab').1
    have hsym_unique_AB : ∀ (j : Fin m) (ca : Constraint A) (cb : Constraint B),
        PA.constrClass ca = j → PB.constrClass cb = j → ca.sym = cb.sym := by
      intro j ca cb h1 h2
      let b₀ := cb.tuple ⟨0, σ.arity_pos cb.sym⟩
      let i₀ := PB.elemClass b₀
      let ℓ₀ := labelMatrix B b₀ cb
      have hpos : 0 < PA.dParam ℓ₀ j i₀ := by
        rw [hdEq, ← PB.eq_dParam j cb h2 ℓ₀ i₀]
        exact Nat.card_pos_iff.2 ⟨⟨⟨b₀, rfl, rfl⟩⟩, inferInstance⟩
      rw [← PA.eq_dParam j ca h1 ℓ₀ i₀] at hpos
      obtain ⟨⟨a', _, hlab'⟩⟩ := (Nat.card_pos_iff.1 hpos).1
      exact (Sigma.mk.inj hlab').1
    have hsym_count_eq : ∀ (j : Fin m) (R : σ.Rel),
        Nat.card {c : Constraint A // PA.constrClass c = j ∧ c.sym = R} =
        Nat.card {c : Constraint B // PB.constrClass c = j ∧ c.sym = R} := by
      intro j R
      by_cases hA_ex : ∃ c : Constraint A, PA.constrClass c = j ∧ c.sym = R
      · rcases hA_ex with ⟨c₀, hc₀j, hc₀R⟩
        calc Nat.card {c : Constraint A // PA.constrClass c = j ∧ c.sym = R}
            = Nat.card {c : Constraint A // PA.constrClass c = j} :=
                Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
                  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hsym_unique_A j c c₀ h hc₀j).trans hc₀R⟩⟩)
          _ = Nat.card {c : Constraint B // PB.constrClass c = j} := hQcard j
          _ = Nat.card {c : Constraint B // PB.constrClass c = j ∧ c.sym = R} :=
                Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
                  ⟨fun h ↦ ⟨h, (hsym_unique_AB j c₀ c hc₀j h).symm.trans hc₀R⟩, fun h ↦ h.1⟩)
      · have hB_not : ¬∃ c : Constraint B, PB.constrClass c = j ∧ c.sym = R := by
          rintro ⟨c₀, hc₀j, hc₀R⟩
          have hposQ : 0 < Nat.card {c : Constraint A // PA.constrClass c = j} := by
            rw [hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨c₀, hc₀j⟩⟩, inferInstance⟩
          obtain ⟨⟨ca, hca⟩⟩ := (Nat.card_pos_iff.1 hposQ).1
          exact hA_ex ⟨ca, hca, (hsym_unique_AB j ca c₀ hca hc₀j).trans hc₀R⟩
        have h0A : Nat.card {c : Constraint A // PA.constrClass c = j ∧ c.sym = R} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨c, h1, h2⟩ ↦ hA_ex ⟨c, h1, h2⟩⟩
        have h0B : Nat.card {c : Constraint B // PB.constrClass c = j ∧ c.sym = R} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨c, h1, h2⟩ ↦ hB_not ⟨c, h1, h2⟩⟩
        rw [h0A, h0B]
    let cSum : Label σ → Fin n → Fin m → ℕ := fun ℓ i j ↦
      PA.cParam ℓ i j + if ℓ.2 = ∅ then
        Nat.card {c : Constraint B // PB.constrClass c = j ∧ c.sym = ℓ.1} else 0
    let dSum : Label σ → Fin m → Fin n → ℕ := fun ℓ j i ↦
      PA.dParam ℓ j i +
        if ℓ.2 = ∅ ∧ ∃ ca : Constraint A, PA.constrClass ca = j ∧ ca.sym = ℓ.1 then
          Nat.card {b : β // PB.elemClass b = i} else 0
    let PSum : EquitablePartition (A.sum B) (Fin n) (Fin m) :=
      { elemClass := elemC
        constrClass := constrC
        cParam := cSum
        dParam := dSum
        eq_cParam := fun i x hx ℓ j ↦ by
          have heq_card :
              Nat.card {c : Constraint (A.sum B) //
                constrC c = j ∧ labelMatrix (A.sum B) x c = ℓ} =
              Nat.card {ca : Constraint A //
                PA.constrClass ca = j ∧
                labelMatrix (A.sum B) x ((A.inlHom B).mapConstraint ca) = ℓ} +
              Nat.card {cb : Constraint B //
                PB.constrClass cb = j ∧
                labelMatrix (A.sum B) x ((A.inrHom B).mapConstraint cb) = ℓ} := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              ← Fintype.card_sum]
            let e1 : {c : Constraint (A.sum B) //
                constrC c = j ∧ labelMatrix (A.sum B) x c = ℓ} ≃
                {y : Constraint A ⊕ Constraint B //
                  constrC (eC y) = j ∧ labelMatrix (A.sum B) x (eC y) = ℓ} :=
              Equiv.subtypeEquiv eC.symm fun c ↦ by simp only [Equiv.apply_symm_apply]
            let e2 : {y : Constraint A ⊕ Constraint B //
                constrC (eC y) = j ∧ labelMatrix (A.sum B) x (eC y) = ℓ} ≃
                {ca : Constraint A //
                  PA.constrClass ca = j ∧
                  labelMatrix (A.sum B) x ((A.inlHom B).mapConstraint ca) = ℓ} ⊕
                {cb : Constraint B //
                  PB.constrClass cb = j ∧
                  labelMatrix (A.sum B) x ((A.inrHom B).mapConstraint cb) = ℓ} :=
              { toFun := fun
                  | ⟨.inl ca, h⟩ => .inl ⟨ca, by
                      simp only [eC, constraintSumEquiv_inl, hconstr_inl] at h; exact h⟩
                  | ⟨.inr cb, h⟩ => .inr ⟨cb, by
                      simp only [eC, constraintSumEquiv_inr, hconstr_inr] at h; exact h⟩
                invFun := fun
                  | .inl ⟨ca, h⟩ => ⟨.inl ca, by
                      simp only [eC, constraintSumEquiv_inl, hconstr_inl]; exact h⟩
                  | .inr ⟨cb, h⟩ => ⟨.inr cb, by
                      simp only [eC, constraintSumEquiv_inr, hconstr_inr]; exact h⟩
                left_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl
                right_inv := fun y ↦ by cases y <;> rfl }
            exact Fintype.card_congr (e1.trans e2)
          rw [heq_card]
          cases x with
          | inl a =>
            simp_rw [hlab_inl_inl, hlab_inl_inr]
            rw [PA.eq_cParam i a hx ℓ j]
            simp only [cSum]
            congr 1
            split_ifs with h0
            · refine Nat.card_congr (Equiv.subtypeEquivRight fun cb ↦ and_congr_right fun _ ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 ⊢; rw [h0]
              exact ⟨fun h ↦ (Sigma.mk.inj h).1, fun h ↦ by subst h; rfl⟩
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ h0 ?_⟩
              rcases ℓ with ⟨R, S⟩
              have h1 := (Sigma.mk.inj hlab).1; subst h1
              exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
          | inr b =>
            simp_rw [hlab_inr_inl, hlab_inr_inr]
            rw [PB.eq_cParam i b hx ℓ j, ← hcEq, add_comm]
            simp only [cSum]
            congr 1
            split_ifs with h0
            · rw [← hsym_count_eq j ℓ.1]
              refine Nat.card_congr (Equiv.subtypeEquivRight fun ca ↦ and_congr_right fun _ ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 ⊢; rw [h0]
              exact ⟨fun h ↦ (Sigma.mk.inj h).1, fun h ↦ by subst h; rfl⟩
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ h0 ?_⟩
              rcases ℓ with ⟨R, S⟩
              have h1 := (Sigma.mk.inj hlab).1; subst h1
              exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
        eq_dParam := fun j c hc ℓ i ↦ by
          have heq_card :
              Nat.card {x : α ⊕ β // elemC x = i ∧ labelMatrix (A.sum B) x c = ℓ} =
              Nat.card {a : α // PA.elemClass a = i ∧ labelMatrix (A.sum B) (.inl a) c = ℓ} +
              Nat.card {b : β // PB.elemClass b = i ∧ labelMatrix (A.sum B) (.inr b) c = ℓ} := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              ← Fintype.card_sum]
            refine Fintype.card_congr
              { toFun := fun
                  | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
                  | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
                invFun := fun
                  | .inl ⟨a, h⟩ => ⟨.inl a, h⟩
                  | .inr ⟨b, h⟩ => ⟨.inr b, h⟩
                left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
                right_inv := fun y ↦ by cases y <;> rfl }
          rw [heq_card]
          rcases hce : eC.symm c with ca | cb
          · have hc' : c = (A.inlHom B).mapConstraint ca := by
              have := congrArg eC hce; simpa [eC] using this
            subst hc'
            rw [hconstr_inl] at hc
            simp_rw [hlab_inl_inl, hlab_inr_inl]
            rw [PA.eq_dParam j ca hc ℓ i]
            simp only [dSum]
            congr 1
            split_ifs with hcond
            · rcases hcond with ⟨h0, ⟨ca', hca'j, hca'R⟩⟩
              have hR : ca.sym = ℓ.1 := (hsym_unique_A j ca ca' hc hca'j).trans hca'R
              refine Nat.card_congr (Equiv.subtypeEquivRight fun b ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 hR ⊢; rw [h0, hR]; simp
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ hcond ⟨?_, ⟨ca, hc, (Sigma.mk.inj hlab).1⟩⟩⟩
              rcases ℓ with ⟨R, S⟩
              have h1 := (Sigma.mk.inj hlab).1; subst h1
              exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
          · have hc' : c = (A.inrHom B).mapConstraint cb := by
              have := congrArg eC hce; simpa [eC] using this
            subst hc'
            rw [hconstr_inr] at hc
            simp_rw [hlab_inl_inr, hlab_inr_inr]
            rw [PB.eq_dParam j cb hc ℓ i, ← hdEq, add_comm]
            simp only [dSum]
            congr 1
            split_ifs with hcond
            · rcases hcond with ⟨h0, ⟨ca', hca'j, hca'R⟩⟩
              have hR : cb.sym = ℓ.1 := (hsym_unique_AB j ca' cb hca'j hc).symm.trans hca'R
              rw [← hPcard i]
              refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 hR ⊢; rw [h0, hR]; simp
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ hcond ⟨?_, ?_⟩⟩
              · rcases ℓ with ⟨R, S⟩
                have h1 := (Sigma.mk.inj hlab).1; subst h1
                exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
              · have hposQ : 0 < Nat.card {c : Constraint A // PA.constrClass c = j} := by
                  rw [hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨cb, hc⟩⟩, inferInstance⟩
                obtain ⟨⟨ca', hca'⟩⟩ := (Nat.card_pos_iff.1 hposQ).1
                exact ⟨ca', hca', (hsym_unique_AB j ca' cb hca' hc).trans (Sigma.mk.inj hlab).1⟩ }
    refine ⟨n, m, PSum, hPcard, fun j ↦ ?_⟩
    simpa only [PSum, hconstr_inl, hconstr_inr] using hQcard j
  · rintro ⟨n, m, P, hPcard, hQcard⟩
    let eC := constraintSumEquiv A B
    let pA : α → Fin n := fun a ↦ P.elemClass (.inl a)
    let pB : β → Fin n := fun b ↦ P.elemClass (.inr b)
    let qA : Constraint A → Fin m := fun c ↦ P.constrClass ((A.inlHom B).mapConstraint c)
    let qB : Constraint B → Fin m := fun c ↦ P.constrClass ((A.inrHom B).mapConstraint c)
    have hsym_unique : ∀ (j : Fin m) (c₁ c₂ : Constraint (A.sum B)),
        P.constrClass c₁ = j → P.constrClass c₂ = j → c₁.sym = c₂.sym := by
      intro j c₁ c₂ h1 h2
      let x₀ := c₂.tuple ⟨0, σ.arity_pos c₂.sym⟩
      let i₀ := P.elemClass x₀
      let ℓ₀ := labelMatrix (A.sum B) x₀ c₂
      have hpos : 0 < P.dParam ℓ₀ j i₀ := by
        rw [← P.eq_dParam j c₂ h2 ℓ₀ i₀]
        exact Nat.card_pos_iff.2 ⟨⟨⟨x₀, rfl, rfl⟩⟩, inferInstance⟩
      rw [← P.eq_dParam j c₁ h1 ℓ₀ i₀] at hpos
      obtain ⟨⟨x', _, hlab'⟩⟩ := (Nat.card_pos_iff.1 hpos).1
      exact (Sigma.mk.inj hlab').1
    have hsym_count_eq : ∀ (j : Fin m) (R : σ.Rel),
        Nat.card {c : Constraint A // qA c = j ∧ c.sym = R} =
        Nat.card {c : Constraint B // qB c = j ∧ c.sym = R} := by
      intro j R
      by_cases hA_ex : ∃ c : Constraint A, qA c = j ∧ c.sym = R
      · rcases hA_ex with ⟨c₀, hc₀j, hc₀R⟩
        calc Nat.card {c : Constraint A // qA c = j ∧ c.sym = R}
            = Nat.card {c : Constraint A // qA c = j} :=
                Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
                  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hsym_unique j _ _ h hc₀j).trans hc₀R⟩⟩)
          _ = Nat.card {c : Constraint B // qB c = j} := hQcard j
          _ = Nat.card {c : Constraint B // qB c = j ∧ c.sym = R} :=
                Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
                  ⟨fun h ↦ ⟨h, (hsym_unique j _ _ h hc₀j).trans hc₀R⟩, fun h ↦ h.1⟩)
      · have hB_not : ¬∃ c : Constraint B, qB c = j ∧ c.sym = R := by
          rintro ⟨c₀, hc₀j, hc₀R⟩
          have hposQ : 0 < Nat.card {c : Constraint A // qA c = j} := by
            rw [hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨c₀, hc₀j⟩⟩, inferInstance⟩
          obtain ⟨⟨ca, hca⟩⟩ := (Nat.card_pos_iff.1 hposQ).1
          exact hA_ex ⟨ca, hca, (hsym_unique j _ _ hca hc₀j).trans hc₀R⟩
        have h0A : Nat.card {c : Constraint A // qA c = j ∧ c.sym = R} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨c, h1, h2⟩ ↦ hA_ex ⟨c, h1, h2⟩⟩
        have h0B : Nat.card {c : Constraint B // qB c = j ∧ c.sym = R} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨c, h1, h2⟩ ↦ hB_not ⟨c, h1, h2⟩⟩
        rw [h0A, h0B]
    have hsplit_c : ∀ (x : α ⊕ β) (ℓ : Label σ) (j : Fin m),
        Nat.card {c : Constraint (A.sum B) //
          P.constrClass c = j ∧ labelMatrix (A.sum B) x c = ℓ} =
        Nat.card {ca : Constraint A //
          qA ca = j ∧ labelMatrix (A.sum B) x ((A.inlHom B).mapConstraint ca) = ℓ} +
        Nat.card {cb : Constraint B //
          qB cb = j ∧ labelMatrix (A.sum B) x ((A.inrHom B).mapConstraint cb) = ℓ} := by
      intro x ℓ j
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Fintype.card_sum]
      let e1 : {c : Constraint (A.sum B) //
          P.constrClass c = j ∧ labelMatrix (A.sum B) x c = ℓ} ≃
          {y : Constraint A ⊕ Constraint B //
            P.constrClass (eC y) = j ∧ labelMatrix (A.sum B) x (eC y) = ℓ} :=
        Equiv.subtypeEquiv eC.symm fun c ↦ by simp only [Equiv.apply_symm_apply]
      let e2 : {y : Constraint A ⊕ Constraint B //
          P.constrClass (eC y) = j ∧ labelMatrix (A.sum B) x (eC y) = ℓ} ≃
          {ca : Constraint A //
            qA ca = j ∧ labelMatrix (A.sum B) x ((A.inlHom B).mapConstraint ca) = ℓ} ⊕
          {cb : Constraint B //
            qB cb = j ∧ labelMatrix (A.sum B) x ((A.inrHom B).mapConstraint cb) = ℓ} :=
        { toFun := fun
            | ⟨.inl ca, h⟩ => .inl ⟨ca, by simp only [eC, constraintSumEquiv_inl] at h; exact h⟩
            | ⟨.inr cb, h⟩ => .inr ⟨cb, by simp only [eC, constraintSumEquiv_inr] at h; exact h⟩
          invFun := fun
            | .inl ⟨ca, h⟩ => ⟨.inl ca, by simp only [eC, constraintSumEquiv_inl]; exact h⟩
            | .inr ⟨cb, h⟩ => ⟨.inr cb, by simp only [eC, constraintSumEquiv_inr]; exact h⟩
          left_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl
          right_inv := fun y ↦ by cases y <;> rfl }
      exact Fintype.card_congr (e1.trans e2)
    have hsplit_d : ∀ (c : Constraint (A.sum B)) (ℓ : Label σ) (i : Fin n),
        Nat.card {x : α ⊕ β // P.elemClass x = i ∧ labelMatrix (A.sum B) x c = ℓ} =
        Nat.card {a : α // pA a = i ∧ labelMatrix (A.sum B) (.inl a) c = ℓ} +
        Nat.card {b : β // pB b = i ∧ labelMatrix (A.sum B) (.inr b) c = ℓ} := by
      intro c ℓ i
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun
            | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
            | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
          invFun := fun
            | .inl ⟨a, h⟩ => ⟨.inl a, h⟩
            | .inr ⟨b, h⟩ => ⟨.inr b, h⟩
          left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
          right_inv := fun y ↦ by cases y <;> rfl }
    let cSub : Label σ → Fin n → Fin m → ℕ := fun ℓ i j ↦
      P.cParam ℓ i j - if ℓ.2 = ∅ then
        Nat.card {c : Constraint B // qB c = j ∧ c.sym = ℓ.1} else 0
    let dSub : Label σ → Fin m → Fin n → ℕ := fun ℓ j i ↦
      P.dParam ℓ j i -
        if ℓ.2 = ∅ ∧ ∃ ca : Constraint A, qA ca = j ∧ ca.sym = ℓ.1 then
          Nat.card {b : β // pB b = i} else 0
    let PA : EquitablePartition A (Fin n) (Fin m) :=
      { elemClass := pA
        constrClass := qA
        cParam := cSub
        dParam := dSub
        eq_cParam := fun i a ha ℓ j ↦ by
          have hP := P.eq_cParam i (.inl a) ha ℓ j
          rw [hsplit_c] at hP
          simp_rw [hlab_inl_inl, hlab_inl_inr] at hP
          have hB_term : Nat.card {cb : Constraint B // qB cb = j ∧ (⟨cb.sym, ∅⟩ : Label σ) = ℓ} =
              if ℓ.2 = ∅ then Nat.card {c : Constraint B // qB c = j ∧ c.sym = ℓ.1} else 0 := by
            split_ifs with h0
            · refine Nat.card_congr (Equiv.subtypeEquivRight fun cb ↦ and_congr_right fun _ ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 ⊢; rw [h0]
              exact ⟨fun h ↦ (Sigma.mk.inj h).1, fun h ↦ by subst h; rfl⟩
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ h0 ?_⟩
              rcases ℓ with ⟨R, S⟩
              have h1 := (Sigma.mk.inj hlab).1; subst h1
              exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
          rw [hB_term] at hP
          dsimp only [cSub]
          omega
        eq_dParam := fun j ca hca ℓ i ↦ by
          have hP := P.eq_dParam j ((A.inlHom B).mapConstraint ca) hca ℓ i
          rw [hsplit_d] at hP
          simp_rw [hlab_inl_inl, hlab_inr_inl] at hP
          have hB_term : Nat.card {b : β // pB b = i ∧ (⟨ca.sym, ∅⟩ : Label σ) = ℓ} =
              if ℓ.2 = ∅ ∧ ∃ ca' : Constraint A, qA ca' = j ∧ ca'.sym = ℓ.1 then
                Nat.card {b : β // pB b = i} else 0 := by
            split_ifs with hcond
            · rcases hcond with ⟨h0, ⟨ca', hca'j, hca'R⟩⟩
              have hR : ca.sym = ℓ.1 := (hsym_unique j _ _ hca hca'j).trans hca'R
              refine Nat.card_congr (Equiv.subtypeEquivRight fun b ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 hR ⊢; rw [h0, hR]; simp
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ hcond ⟨?_, ⟨ca, hca, (Sigma.mk.inj hlab).1⟩⟩⟩
              rcases ℓ with ⟨R, S⟩
              have h1 := (Sigma.mk.inj hlab).1; subst h1
              exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
          rw [hB_term] at hP
          dsimp only [dSub]
          omega }
    let PB : EquitablePartition B (Fin n) (Fin m) :=
      { elemClass := pB
        constrClass := qB
        cParam := cSub
        dParam := dSub
        eq_cParam := fun i b hb ℓ j ↦ by
          have hP := P.eq_cParam i (.inr b) hb ℓ j
          rw [hsplit_c] at hP
          simp_rw [hlab_inr_inl, hlab_inr_inr] at hP
          have hA_term : Nat.card {ca : Constraint A // qA ca = j ∧ (⟨ca.sym, ∅⟩ : Label σ) = ℓ} =
              if ℓ.2 = ∅ then Nat.card {c : Constraint B // qB c = j ∧ c.sym = ℓ.1} else 0 := by
            split_ifs with h0
            · rw [← hsym_count_eq j ℓ.1]
              refine Nat.card_congr (Equiv.subtypeEquivRight fun ca ↦ and_congr_right fun _ ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 ⊢; rw [h0]
              exact ⟨fun h ↦ (Sigma.mk.inj h).1, fun h ↦ by subst h; rfl⟩
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ h0 ?_⟩
              rcases ℓ with ⟨R, S⟩
              have h1 := (Sigma.mk.inj hlab).1; subst h1
              exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
          rw [hA_term] at hP
          dsimp only [cSub]
          omega
        eq_dParam := fun j cb hcb ℓ i ↦ by
          have hP := P.eq_dParam j ((A.inrHom B).mapConstraint cb) hcb ℓ i
          rw [hsplit_d] at hP
          simp_rw [hlab_inl_inr, hlab_inr_inr] at hP
          have hA_term : Nat.card {a : α // pA a = i ∧ (⟨cb.sym, ∅⟩ : Label σ) = ℓ} =
              if ℓ.2 = ∅ ∧ ∃ ca' : Constraint A, qA ca' = j ∧ ca'.sym = ℓ.1 then
                Nat.card {b : β // pB b = i} else 0 := by
            split_ifs with hcond
            · rcases hcond with ⟨h0, ⟨ca', hca'j, hca'R⟩⟩
              have hR : cb.sym = ℓ.1 := (hsym_unique j _ _ hcb hca'j).trans hca'R
              rw [← hPcard i]
              refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
              rcases ℓ with ⟨R, S⟩; dsimp only at h0 hR ⊢; rw [h0, hR]
              simp [pA]
            · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
              refine ⟨fun ⟨_, _, hlab⟩ ↦ hcond ⟨?_, ?_⟩⟩
              · rcases ℓ with ⟨R, S⟩
                have h1 := (Sigma.mk.inj hlab).1; subst h1
                exact (eq_of_heq (Sigma.mk.inj hlab).2).symm
              · have hposQ : 0 < Nat.card {c : Constraint A // qA c = j} := by
                  rw [hQcard j]; exact Nat.card_pos_iff.2 ⟨⟨⟨cb, hcb⟩⟩, inferInstance⟩
                obtain ⟨⟨ca', hca'⟩⟩ := (Nat.card_pos_iff.1 hposQ).1
                exact ⟨ca', hca', (hsym_unique j _ _ hca' hcb).trans (Sigma.mk.inj hlab).1⟩
          rw [hA_term] at hP
          dsimp only [dSub]
          omega }
    rw [hasCommonEquitablePartition_iff]
    exact ⟨n, m, PA, PB, rfl, rfl, hPcard, hQcard⟩

end Papers.arxiv_2107_02956
