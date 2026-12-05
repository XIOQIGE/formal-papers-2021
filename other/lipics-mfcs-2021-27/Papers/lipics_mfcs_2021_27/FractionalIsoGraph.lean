module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_27.FractionalIso

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Count

/-!
# Graph Specialization of Fractional Isomorphism (Theorem 2 `(1) ↔ (5)`)

Proves the graph specialization of Theorem 2 from Butti and Dalmau (LIPIcs MFCS 2021,
`doi:10.4230/LIPIcs.MFCS.2021.27`): for graph structures (`IsGraphStructure`), fractional
isomorphism (`FracIso A B`) is equivalent to the existence of a doubly stochastic matrix `X`
intertwining their adjacency matrices (`X * adjMatrix A = adjMatrix B * X`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-- For a graph structure `A`, the adjacency matrix factorizes as
`M_A^{({0}, ())} * (M_A^{({1}, ())})ᵀ`. -/
private theorem adjMatrix_eq_incMatrix_mul_transpose {α : Type v}
    {A : RelStructure graphSignature α} (hA : IsGraphStructure A) :
    adjMatrix A = incMatrix A ⟨(), {0}⟩ * (incMatrix A ⟨(), {1}⟩)ᵀ := by
  classical
  have hA' := isGraphStructure_iff.1 hA
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases huv : ![u, v] ∈ A.rel ()
  · rw [adjMatrix_apply_of_mem huv]
    have hne : u ≠ v := fun h ↦ hA'.2 u (h ▸ huv)
    let c₀ : Constraint A := ⟨(), ![u, v], huv⟩
    rw [Finset.sum_eq_single c₀]
    · have h0 : HasLabel A u c₀ ⟨(), {0}⟩ := hasLabel_iff.2 <| by
        refine ⟨rfl, fun i ↦ ?_⟩
        fin_cases i
        · simp [c₀]
        · simp [c₀, hne.symm]
      have h1 : HasLabel A v c₀ ⟨(), {1}⟩ := hasLabel_iff.2 <| by
        refine ⟨rfl, fun i ↦ ?_⟩
        fin_cases i
        · simp [c₀, hne]
        · simp [c₀]
      rw [incMatrix_apply_of_hasLabel h0, incMatrix_apply_of_hasLabel h1, mul_one]
    · intro c _ hc
      by_cases h0 : HasLabel A u c ⟨(), {0}⟩
      · by_cases h1 : HasLabel A v c ⟨(), {1}⟩
        · exfalso
          apply hc
          rcases hasLabel_iff.1 h0 with ⟨_, hp0⟩
          rcases hasLabel_iff.1 h1 with ⟨_, hp1⟩
          have hc0 : c.tuple 0 = u := (hp0 0).2 (Finset.mem_singleton_self 0)
          have hc1 : c.tuple 1 = v := (hp1 1).2 (Finset.mem_singleton_self 1)
          ext
          refine heq_of_eq (funext fun i ↦ ?_)
          fin_cases i <;> simp [c₀, hc0, hc1]
        · rw [incMatrix_apply_of_not_hasLabel h1, mul_zero]
      · rw [incMatrix_apply_of_not_hasLabel h0, zero_mul]
    · intro hne'; exact (hne' (Finset.mem_univ c₀)).elim
  · rw [adjMatrix_apply_of_not_mem huv]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h0 : HasLabel A u c ⟨(), {0}⟩
    · by_cases h1 : HasLabel A v c ⟨(), {1}⟩
      · exfalso
        rcases hasLabel_iff.1 h0 with ⟨_, hp0⟩
        rcases hasLabel_iff.1 h1 with ⟨_, hp1⟩
        have hc0 : c.tuple 0 = u := (hp0 0).2 (Finset.mem_singleton_self 0)
        have hc1 : c.tuple 1 = v := (hp1 1).2 (Finset.mem_singleton_self 1)
        have heq : c.tuple = ![u, v] := funext fun i ↦ by fin_cases i <;> simp [hc0, hc1]
        exact huv (heq ▸ c.mem)
      · rw [incMatrix_apply_of_not_hasLabel h1, mul_zero]
    · rw [incMatrix_apply_of_not_hasLabel h0, zero_mul]

/-- Color refinement rounds for a graph structure over `graphSignature`. -/
private def GraphColor : ℕ → Type
  | 0 => Unit
  | k + 1 => Multiset (GraphColor k)

private noncomputable def graphColor {α : Type v} [Fintype α]
    (A : RelStructure graphSignature α) : (k : ℕ) → α → GraphColor k
  | 0, _ => ()
  | k + 1, u =>
      (@Finset.filter α (fun v ↦ ![u, v] ∈ A.rel ()) (Classical.decPred _) Finset.univ).val.map
        (graphColor A k)

private def truncateGraphColor : (k : ℕ) → GraphColor (k + 1) → GraphColor k
  | 0, _ => ()
  | k + 1, ms => ms.map (truncateGraphColor k)

private theorem truncateGraphColor_graphColor {α : Type v} [Fintype α]
    (A : RelStructure graphSignature α) :
    ∀ k u, truncateGraphColor k (graphColor A (k + 1) u) = graphColor A k u
  | 0, _ => rfl
  | k + 1, u => by
    change Multiset.map (truncateGraphColor k)
      (Multiset.map (graphColor A (k + 1)) _) = Multiset.map (graphColor A k) _
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun v _ ↦ truncateGraphColor_graphColor A k v

private theorem graph_pos_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ ((0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S) := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact .inr (.inr (.inr ⟨h0, h1⟩))
  · refine .inr (.inl ?_)
    ext t; fin_cases t <;> simp [h0, h1]
  · refine .inr (.inr (.inl ?_))
    ext t; fin_cases t <;> simp [h0, h1]
  · refine .inl ?_
    ext t; fin_cases t <;> simp [h0, h1]

private theorem graph_hasLabel_cases {γ : Type u} {G : RelStructure graphSignature γ}
    (hG : IsGraphStructure G) (u : γ) (c : Constraint G) (pos : Finset (Fin 2)) :
    (pos = {0} → (HasLabel G u c ⟨(), pos⟩ ↔ c.tuple 0 = u)) ∧
    (pos = {1} → (HasLabel G u c ⟨(), pos⟩ ↔ c.tuple 1 = u)) ∧
    (pos = ∅ → (HasLabel G u c ⟨(), pos⟩ ↔ c.tuple 0 ≠ u ∧ c.tuple 1 ≠ u)) ∧
    ((0 : Fin 2) ∈ pos ∧ (1 : Fin 2) ∈ pos → ¬HasLabel G u c ⟨(), pos⟩) := by
  have hG' := isGraphStructure_iff.1 hG
  have hne : c.tuple 0 ≠ c.tuple 1 := fun h ↦ by
    have heq : c.tuple = ![c.tuple 0, c.tuple 0] := funext fun t ↦ by
      fin_cases t
      · rfl
      · exact h.symm
    exact hG'.2 (c.tuple 0) (heq ▸ c.mem)
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_, fun hl ↦ ?_, fun ⟨h0, h1⟩ hlab ↦ ?_⟩
  · constructor
    · intro hlab
      rcases hasLabel_iff.1 hlab with ⟨_, hpos⟩
      have h0m : (0 : Fin 2) ∈ pos := by rw [hl]; exact Finset.mem_singleton_self 0
      cases c.rel
      exact (hpos 0).2 h0m
    · intro hc0
      refine hasLabel_iff.2 ⟨Subsingleton.elim _ _, fun t ↦ ?_⟩
      cases c.rel
      fin_cases t
      · simp [hl, hc0]
      · simp [hl, hc0 ▸ hne.symm]
  · constructor
    · intro hlab
      rcases hasLabel_iff.1 hlab with ⟨_, hpos⟩
      have h1m : (1 : Fin 2) ∈ pos := by rw [hl]; exact Finset.mem_singleton_self 1
      cases c.rel
      exact (hpos 1).2 h1m
    · intro hc1
      refine hasLabel_iff.2 ⟨Subsingleton.elim _ _, fun t ↦ ?_⟩
      cases c.rel
      fin_cases t
      · simp [hl, hc1 ▸ hne]
      · simp [hl, hc1]
  · constructor
    · intro hlab
      rcases hasLabel_iff.1 hlab with ⟨_, hpos⟩
      cases c.rel
      exact ⟨fun h0 ↦ by have := (hpos 0).1 h0; simp [hl] at this,
        fun h1 ↦ by have := (hpos 1).1 h1; simp [hl] at this⟩
    · rintro ⟨h0, h1⟩
      refine hasLabel_iff.2 ⟨Subsingleton.elim _ _, fun t ↦ ?_⟩
      cases c.rel
      fin_cases t <;> simp [hl, h0, h1]
  · rcases hasLabel_iff.1 hlab with ⟨_, hpos⟩
    cases c.rel
    have hc0 : c.tuple 0 = u := (hpos 0).2 h0
    have hc1 : c.tuple 1 = u := (hpos 1).2 h1
    exact hne (hc0.trans hc1.symm)

private theorem graph_count_c {γ : Type u} [Fintype γ] [DecidableEq γ]
    {G : RelStructure graphSignature γ}
    {m : ℕ} (ePair : Fin m × Fin m ≃ Fin (m * m))
    (sizeP : Fin m → ℕ) (deg : Fin m → Fin m → ℕ)
    (hG : IsGraphStructure G) (pG : γ → Fin m)
    (hdegG : ∀ i a j, pG a = i →
      (Finset.univ.filter fun w : γ ↦ ![a, w] ∈ G.rel () ∧ pG w = j).card = deg i j)
    (hqG_card : ∀ p : Fin m × Fin m,
      (Finset.univ.filter fun c : Constraint G ↦
        ePair (pG (c.tuple 0), pG (c.tuple 1)) = ePair p).card = sizeP p.1 * deg p.1 p.2)
    (i : Fin m) (a : γ) (idx : Fin (m * m)) (l : Label graphSignature) (hpa : pG a = i) :
    Nat.card {c : Constraint G //
      ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx ∧ HasLabel G a c l} =
    let p := ePair.symm idx
    if l.pos = {0} then (if i = p.1 then deg p.1 p.2 else 0)
    else if l.pos = {1} then (if i = p.2 then deg p.2 p.1 else 0)
    else if l.pos = ∅ then
      sizeP p.1 * deg p.1 p.2 - (if i = p.1 then deg p.1 p.2 else 0) -
        (if i = p.2 then deg p.2 p.1 else 0)
    else 0 := by
  classical
  rcases l with ⟨⟨⟩, pos⟩
  have hG' := isGraphStructure_iff.1 hG
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set p := ePair.symm idx with hp_def
  have hidx : ePair p = idx := ePair.apply_symm_apply idx
  have h0_cnt : (Finset.univ.filter fun c : Constraint G ↦
      ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx ∧ c.tuple 0 = a).card =
      if i = p.1 then deg p.1 p.2 else 0 := by
    by_cases hi : i = p.1
    · simp only [hi, ite_true]; rw [← hdegG p.1 a p.2 (hpa.trans hi)]
      refine Finset.card_bij (fun (c : Constraint G) _ ↦ c.tuple 1) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        have hq : pG (c.tuple 0) = p.1 ∧ pG (c.tuple 1) = p.2 :=
          Prod.mk.inj (ePair.injective (hc.1.trans hidx.symm))
        have heq : c.tuple = ![a, c.tuple 1] := funext fun t ↦ by
          fin_cases t
          · exact hc.2
          · rfl
        exact ⟨heq ▸ c.mem, hq.2⟩
      · intro c₁ hc₁ c₂ hc₂ h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        ext
        refine heq_of_eq (funext fun t ↦ ?_)
        fin_cases t
        · exact hc₁.2.trans hc₂.2.symm
        · exact h1
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨⟨(), ![a, w], hw.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, rfl⟩
        have hp0 : (pG a, pG w) = p := Prod.ext (hpa.trans hi) hw.2
        simpa [hp0] using hidx
    · simp only [hi, ite_false]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ ⟨hq, hc0⟩
      have := (Prod.mk.inj (ePair.injective (hq.trans hidx.symm))).1
      exact hi (hpa.symm.trans (hc0 ▸ this))
  have h1_cnt : (Finset.univ.filter fun c : Constraint G ↦
      ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx ∧ c.tuple 1 = a).card =
      if i = p.2 then deg p.2 p.1 else 0 := by
    by_cases hi : i = p.2
    · simp only [hi, ite_true]; rw [← hdegG p.2 a p.1 (hpa.trans hi)]
      refine Finset.card_bij (fun (c : Constraint G) _ ↦ c.tuple 0) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        have hq : pG (c.tuple 0) = p.1 ∧ pG (c.tuple 1) = p.2 :=
          Prod.mk.inj (ePair.injective (hc.1.trans hidx.symm))
        have heq : c.tuple = ![c.tuple 0, a] := funext fun t ↦ by
          fin_cases t
          · rfl
          · exact hc.2
        exact ⟨hG'.1 (c.tuple 0) a (heq ▸ c.mem), hq.1⟩
      · intro c₁ hc₁ c₂ hc₂ h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        ext
        refine heq_of_eq (funext fun t ↦ ?_)
        fin_cases t
        · exact h0
        · exact hc₁.2.trans hc₂.2.symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨⟨(), ![w, a], hG'.1 a w hw.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, rfl⟩
        have hp0 : (pG w, pG a) = p := Prod.ext hw.2 (hpa.trans hi)
        simpa [hp0] using hidx
    · simp only [hi, ite_false]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ ⟨hq, hc1⟩
      have := (Prod.mk.inj (ePair.injective (hq.trans hidx.symm))).2
      exact hi (hpa.symm.trans (hc1 ▸ this))
  rcases graph_pos_cases pos with hE | h0 | h1 | h01
  · subst hE
    have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    dsimp only
    simp only [hne0, hne1, ite_false, ite_true]
    have htot : (Finset.univ.filter fun c : Constraint G ↦
        ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx).card =
        sizeP p.1 * deg p.1 p.2 := by
      rw [← hidx]; exact hqG_card p
    have hpart : (Finset.univ.filter fun c : Constraint G ↦
          ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx).card =
        (Finset.univ.filter fun c : Constraint G ↦
          ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx ∧ HasLabel G a c ⟨(), ∅⟩).card +
        (Finset.univ.filter fun c : Constraint G ↦
          ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx ∧ c.tuple 0 = a).card +
        (Finset.univ.filter fun c : Constraint G ↦
          ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx ∧ c.tuple 1 = a).card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hne : c.tuple 0 ≠ c.tuple 1 := fun h ↦ by
        have heq : c.tuple = ![c.tuple 0, c.tuple 0] := funext fun t ↦ by
          fin_cases t
          · rfl
          · exact h.symm
        exact hG'.2 (c.tuple 0) (heq ▸ c.mem)
      have hlabE := (graph_hasLabel_cases hG a c ∅).2.2.1 rfl
      by_cases hq : ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx
      · by_cases hc0 : c.tuple 0 = a
        · have hc1 : c.tuple 1 ≠ a := fun h ↦ hne (hc0.trans h.symm)
          have hnl : ¬HasLabel G a c ⟨(), ∅⟩ := fun hl ↦ (hlabE.1 hl).1 hc0
          simp [hc0, hc1, hnl]
        · by_cases hc1 : c.tuple 1 = a
          · have hnl : ¬HasLabel G a c ⟨(), ∅⟩ := fun hl ↦ (hlabE.1 hl).2 hc1
            simp [hc0, hc1, hnl]
          · have hl : HasLabel G a c ⟨(), ∅⟩ := hlabE.2 ⟨hc0, hc1⟩
            simp [hq, hc0, hc1, hl]
      · simp [hq]
    rw [h0_cnt, h1_cnt] at hpart
    rw [← htot, hpart, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]
  · subst h0
    dsimp only
    simp only [ite_true]
    rw [← h0_cnt]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ (graph_hasLabel_cases hG a c {0}).1 rfl
  · subst h1
    have hne0 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    dsimp only
    simp only [hne0, ite_false, ite_true]
    rw [← h1_cnt]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ (graph_hasLabel_cases hG a c {1}).2.1 rfl
  · have hne0 : pos ≠ {0} := fun h ↦ by rw [h] at h01; exact absurd h01.2 (by decide)
    have hne1 : pos ≠ {1} := fun h ↦ by rw [h] at h01; exact absurd h01.1 (by decide)
    have hneE : pos ≠ ∅ := fun h ↦ by rw [h] at h01; exact Finset.notMem_empty 0 h01.1
    dsimp only
    simp only [hne0, hne1, hneE, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ ⟨_, hlab⟩
    exact (graph_hasLabel_cases hG a c pos).2.2.2 h01 hlab

private theorem graph_count_d {γ : Type u} [Fintype γ] {G : RelStructure graphSignature γ}
    {m : ℕ} (ePair : Fin m × Fin m ≃ Fin (m * m)) (sizeP : Fin m → ℕ)
    (hG : IsGraphStructure G) (pG : γ → Fin m)
    (hpG_card : ∀ i, (Finset.univ.filter fun a : γ ↦ pG a = i).card = sizeP i)
    (idx : Fin (m * m)) (c : Constraint G) (i : Fin m) (l : Label graphSignature)
    (hqc : ePair (pG (c.tuple 0), pG (c.tuple 1)) = idx) :
    Nat.card {a : γ // pG a = i ∧ HasLabel G a c l} =
    let p := ePair.symm idx
    if l.pos = {0} then (if i = p.1 then 1 else 0)
    else if l.pos = {1} then (if i = p.2 then 1 else 0)
    else if l.pos = ∅ then
      sizeP i - (if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0)
    else 0 := by
  classical
  rcases l with ⟨⟨⟩, pos⟩
  have hG' := isGraphStructure_iff.1 hG
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set p := ePair.symm idx with hp_def
  have hpq : pG (c.tuple 0) = p.1 ∧ pG (c.tuple 1) = p.2 :=
    Prod.mk.inj (ePair.injective (hqc.trans (ePair.apply_symm_apply idx).symm))
  have hne : c.tuple 0 ≠ c.tuple 1 := fun h ↦ by
    have heq : c.tuple = ![c.tuple 0, c.tuple 0] := funext fun t ↦ by
      fin_cases t
      · rfl
      · exact h.symm
    exact hG'.2 (c.tuple 0) (heq ▸ c.mem)
  have h0_cnt : (Finset.univ.filter fun a : γ ↦ pG a = i ∧ c.tuple 0 = a).card =
      if i = p.1 then 1 else 0 := by
    by_cases hi : i = p.1
    · simp only [hi, ite_true]; rw [Finset.card_eq_one]
      refine ⟨c.tuple 0, ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, ha⟩ ↦ ha.symm, fun ha ↦ ⟨ha ▸ hpq.1, ha.symm⟩⟩
    · simp only [hi, ite_false]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ ⟨hpa, ha⟩
      exact hi (hpa.symm.trans (ha ▸ hpq.1))
  have h1_cnt : (Finset.univ.filter fun a : γ ↦ pG a = i ∧ c.tuple 1 = a).card =
      if i = p.2 then 1 else 0 := by
    by_cases hi : i = p.2
    · simp only [hi, ite_true]; rw [Finset.card_eq_one]
      refine ⟨c.tuple 1, ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, ha⟩ ↦ ha.symm, fun ha ↦ ⟨ha ▸ hpq.2, ha.symm⟩⟩
    · simp only [hi, ite_false]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ ⟨hpa, ha⟩
      exact hi (hpa.symm.trans (ha ▸ hpq.2))
  rcases graph_pos_cases pos with hE | h0 | h1 | h01
  · subst hE
    have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    dsimp only
    simp only [hne0, hne1, ite_false, ite_true]
    have hpart : (Finset.univ.filter fun a : γ ↦ pG a = i).card =
        (Finset.univ.filter fun a : γ ↦ pG a = i ∧ HasLabel G a c ⟨(), ∅⟩).card +
        (Finset.univ.filter fun a : γ ↦ pG a = i ∧ c.tuple 0 = a).card +
        (Finset.univ.filter fun a : γ ↦ pG a = i ∧ c.tuple 1 = a).card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hlabE := (graph_hasLabel_cases hG a c ∅).2.2.1 rfl
      by_cases hpa : pG a = i
      · by_cases hc0 : c.tuple 0 = a
        · have hc1 : c.tuple 1 ≠ a := fun h ↦ hne (hc0.trans h.symm)
          have hnl : ¬HasLabel G a c ⟨(), ∅⟩ := fun hl ↦ (hlabE.1 hl).1 hc0
          simp [hpa, hc0, hc1, hnl]
        · by_cases hc1 : c.tuple 1 = a
          · have hnl : ¬HasLabel G a c ⟨(), ∅⟩ := fun hl ↦ (hlabE.1 hl).2 hc1
            simp [hpa, hc0, hc1, hnl]
          · have hl : HasLabel G a c ⟨(), ∅⟩ := hlabE.2 ⟨hc0, hc1⟩
            simp [hpa, hc0, hc1, hl]
      · simp [hpa]
    rw [h0_cnt, h1_cnt] at hpart
    rw [← hpG_card i, hpart, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]
  · subst h0
    dsimp only
    simp only [ite_true]
    rw [← h0_cnt]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ (graph_hasLabel_cases hG a c {0}).1 rfl
  · subst h1
    have hne0 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    dsimp only
    simp only [hne0, ite_false, ite_true]
    rw [← h1_cnt]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ (graph_hasLabel_cases hG a c {1}).2.1 rfl
  · have hne0 : pos ≠ {0} := fun h ↦ by rw [h] at h01; exact absurd h01.2 (by decide)
    have hne1 : pos ≠ {1} := fun h ↦ by rw [h] at h01; exact absurd h01.1 (by decide)
    have hneE : pos ≠ ∅ := fun h ↦ by rw [h] at h01; exact Finset.notMem_empty 0 h01.1
    dsimp only
    simp only [hne0, hne1, hneE, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ ⟨_, hlab⟩
    exact (graph_hasLabel_cases hG a c pos).2.2.2 h01 hlab

/-- Theorem 2 `(1) ↔ (5)` for graphs: two graph structures are fractionally isomorphic iff
there exists a doubly stochastic matrix `X` intertwining their adjacency matrices
`X * N_A = N_B * X`. -/
theorem fracIso_iff_exists_doublyStochastic_adjMatrix {α : Type v} {β : Type w}
    [Fintype α] [Fintype β] {A : RelStructure graphSignature α}
    {B : RelStructure graphSignature β} (hA : IsGraphStructure A) (hB : IsGraphStructure B) :
    FracIso A B ↔
      ∃ X : Matrix β α ℝ, IsDoublyStochastic X ∧ X * adjMatrix A = adjMatrix B * X := by
  classical
  have hA' := isGraphStructure_iff.1 hA
  have hB' := isGraphStructure_iff.1 hB
  constructor
  · intro hfi
    obtain ⟨X, Y, hX, _, hXY⟩ := fracIso_iff.1 hfi
    refine ⟨X, hX, ?_⟩
    rw [adjMatrix_eq_incMatrix_mul_transpose hA, adjMatrix_eq_incMatrix_mul_transpose hB]
    have h0 := (hXY ⟨(), {0}⟩).1
    have h1 := congrArg Matrix.transpose (hXY ⟨(), {1}⟩).2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h1
    calc X * (incMatrix A ⟨(), {0}⟩ * (incMatrix A ⟨(), {1}⟩)ᵀ)
        = (X * incMatrix A ⟨(), {0}⟩) * (incMatrix A ⟨(), {1}⟩)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (incMatrix B ⟨(), {0}⟩ * Y) * (incMatrix A ⟨(), {1}⟩)ᵀ := by rw [h0]
      _ = incMatrix B ⟨(), {0}⟩ * (Y * (incMatrix A ⟨(), {1}⟩)ᵀ) := Matrix.mul_assoc _ _ _
      _ = incMatrix B ⟨(), {0}⟩ * ((incMatrix B ⟨(), {1}⟩)ᵀ * X) := by rw [h1]
      _ = (incMatrix B ⟨(), {0}⟩ * (incMatrix B ⟨(), {1}⟩)ᵀ) * X := (Matrix.mul_assoc _ _ _).symm
  · rintro ⟨X, hX, hXN⟩
    have hsymA : (adjMatrix A)ᵀ = adjMatrix A := by
      ext u v
      simp only [Matrix.transpose_apply]
      by_cases h : ![v, u] ∈ A.rel ()
      · rw [adjMatrix_apply_of_mem h, adjMatrix_apply_of_mem (hA'.1 v u h)]
      · have h' : ![u, v] ∉ A.rel () := fun hv ↦ h (hA'.1 u v hv)
        rw [adjMatrix_apply_of_not_mem h, adjMatrix_apply_of_not_mem h']
    have hsymB : (adjMatrix B)ᵀ = adjMatrix B := by
      ext u v
      simp only [Matrix.transpose_apply]
      by_cases h : ![v, u] ∈ B.rel ()
      · rw [adjMatrix_apply_of_mem h, adjMatrix_apply_of_mem (hB'.1 v u h)]
      · have h' : ![u, v] ∉ B.rel () := fun hv ↦ h (hB'.1 u v hv)
        rw [adjMatrix_apply_of_not_mem h, adjMatrix_apply_of_not_mem h']
    have hXN_T : Xᵀ * adjMatrix B = adjMatrix A * Xᵀ := by
      have := congrArg Matrix.transpose hXN
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymA, hsymB] at this
      exact this.symm
    have hsupp : ∀ k u v, 0 < X v u → graphColor A k u = graphColor B k v := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro u v hpos
        refine Multiset.ext.2 fun col ↦ ?_
        let vA : α → ℝ := fun a ↦ if graphColor A k a = col then 1 else 0
        let vB : β → ℝ := fun b ↦ if graphColor B k b = col then 1 else 0
        have hv := mulVec_indicator_of_support hX ih col
        have h1 : X *ᵥ (adjMatrix A *ᵥ vA) = adjMatrix B *ᵥ vB := by
          rw [Matrix.mulVec_mulVec, hXN, ← Matrix.mulVec_mulVec, hv.1]
        have h2 : Xᵀ *ᵥ (adjMatrix B *ᵥ vB) = adjMatrix A *ᵥ vA := by
          rw [Matrix.mulVec_mulVec, hXN_T, ← Matrix.mulVec_mulVec, hv.2]
        have heq := eq_of_doublyStochastic_intertwine hX h1 h2 hpos
        have hcntA_nat : (graphColor A (k + 1) u).count col =
            (Finset.univ.filter fun w ↦ ![u, w] ∈ A.rel () ∧ graphColor A k w = col).card := by
          simp only [graphColor, Multiset.count_map]
          rw [← Finset.filter_val, ← Finset.card_def]
          congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
        have hcntA : ((graphColor A (k + 1) u).count col : ℝ) = (adjMatrix A *ᵥ vA) u := by
          rw [hcntA_nat, Finset.card_filter, Nat.cast_sum]
          simp only [Matrix.mulVec, dotProduct, vA]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hadj : ![u, w] ∈ A.rel ()
          · by_cases hcol : graphColor A k w = col <;>
              simp [hadj, hcol, adjMatrix_apply_of_mem hadj]
          · simp [hadj, adjMatrix_apply_of_not_mem hadj]
        have hcntB_nat : (graphColor B (k + 1) v).count col =
            (Finset.univ.filter fun w ↦ ![v, w] ∈ B.rel () ∧ graphColor B k w = col).card := by
          simp only [graphColor, Multiset.count_map]
          rw [← Finset.filter_val, ← Finset.card_def]
          congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
        have hcntB : ((graphColor B (k + 1) v).count col : ℝ) = (adjMatrix B *ᵥ vB) v := by
          rw [hcntB_nat, Finset.card_filter, Nat.cast_sum]
          simp only [Matrix.mulVec, dotProduct, vB]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hadj : ![v, w] ∈ B.rel ()
          · by_cases hcol : graphColor B k w = col <;>
              simp [hadj, hcol, adjMatrix_apply_of_mem hadj]
          · simp [hadj, adjMatrix_apply_of_not_mem hadj]
        exact_mod_cast hcntA.trans (heq.trans hcntB.symm)
    let colU : (k : ℕ) → α ⊕ β → GraphColor k :=
      fun k ↦ Sum.elim (graphColor A k) (graphColor B k)
    let img : (k : ℕ) → Finset (GraphColor k) := fun k ↦ Finset.univ.image (colU k)
    have himg_eq : ∀ k, (img (k + 1)).image (truncateGraphColor k) = img k := by
      intro k; ext c
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨u | v, rfl⟩, rfl⟩
        · exact ⟨.inl u, (truncateGraphColor_graphColor A k u).symm⟩
        · exact ⟨.inr v, (truncateGraphColor_graphColor B k v).symm⟩
      · rintro ⟨u | v, rfl⟩
        · exact ⟨graphColor A (k + 1) u, ⟨.inl u, rfl⟩, truncateGraphColor_graphColor A k u⟩
        · exact ⟨graphColor B (k + 1) v, ⟨.inr v, rfl⟩, truncateGraphColor_graphColor B k v⟩
    have hmono : ∀ k, (img k).card ≤ (img (k + 1)).card := fun k ↦ by
      rw [← himg_eq k]; exact Finset.card_image_le
    let N := Fintype.card (α ⊕ β)
    have hex_stab : ∃ k ≤ N, (img (k + 1)).card = (img k).card := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ t ≤ N + 1, t ≤ (img t).card := by
        intro t
        induction t with
        | zero => intro _; exact Nat.zero_le _
        | succ t ih =>
          intro ht
          have := ih (by omega)
          have := hmono t
          have := hno t (by omega)
          omega
      have h1 := hgrow (N + 1) le_rfl
      have h2 : (img (N + 1)).card ≤ N := Finset.card_image_le
      omega
    obtain ⟨k, _, hstab⟩ := hex_stab
    have hinj : Set.InjOn (truncateGraphColor k) (img (k + 1)) := by
      rw [← Finset.card_image_iff, himg_eq k, hstab]
    have hlift : ∀ x y : α ⊕ β, colU k x = colU k y → colU (k + 1) x = colU (k + 1) y := by
      intro x y hxy
      refine hinj (Finset.mem_image_of_mem _ (Finset.mem_univ x))
        (Finset.mem_image_of_mem _ (Finset.mem_univ y)) ?_
      cases x <;> cases y <;>
        simpa only [colU, Sum.elim_inl, Sum.elim_inr, truncateGraphColor_graphColor] using hxy
    have hms_eq := multiset_map_eq_of_doublyStochastic_support hX (hsupp k)
    let m := (img k).card
    let eV : ↥(img k) ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe (img k))
    let pA : α → Fin m :=
      fun a ↦ eV ⟨graphColor A k a, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl a))⟩
    let pB : β → Fin m :=
      fun b ↦ eV ⟨graphColor B k b, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr b))⟩
    have hpA_iff : ∀ a i, pA a = i ↔ graphColor A k a = (eV.symm i).1 := fun a i ↦ by
      constructor
      · intro hpa
        exact congrArg Subtype.val ((eV.eq_symm_apply).2 (by simpa [pA] using hpa))
      · intro hcol
        change eV ⟨graphColor A k a, _⟩ = i
        have hsub : (⟨graphColor A k a,
              Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl a))⟩ : ↥(img k)) = eV.symm i :=
          Subtype.ext hcol
        rw [hsub, Equiv.apply_symm_apply]
    have hpB_iff : ∀ b i, pB b = i ↔ graphColor B k b = (eV.symm i).1 := fun b i ↦ by
      constructor
      · intro hpb
        exact congrArg Subtype.val ((eV.eq_symm_apply).2 (by simpa [pB] using hpb))
      · intro hcol
        change eV ⟨graphColor B k b, _⟩ = i
        have hsub : (⟨graphColor B k b,
              Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr b))⟩ : ↥(img k)) = eV.symm i :=
          Subtype.ext hcol
        rw [hsub, Equiv.apply_symm_apply]
    have hpCard : ∀ i : Fin m,
        Nat.card {a : α // pA a = i} = Nat.card {b : β // pB b = i} := by
      intro i
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      have hcnt := congrArg (Multiset.count (eV.symm i).1) hms_eq
      simp only [Multiset.count_map] at hcnt
      have h1 : (Finset.univ.filter fun a : α ↦ pA a = i).card =
          (Multiset.filter (fun a : α ↦ (eV.symm i).1 = graphColor A k a)
            Finset.univ.val).card := by
        rw [Finset.card_def, ← Finset.filter_val]
        congr 2; ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpA_iff, eq_comm]
      have h2 : (Finset.univ.filter fun b : β ↦ pB b = i).card =
          (Multiset.filter (fun b : β ↦ (eV.symm i).1 = graphColor B k b)
            Finset.univ.val).card := by
        rw [Finset.card_def, ← Finset.filter_val]
        congr 2; ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpB_iff, eq_comm]
      rw [h1, h2, hcnt]
    have hmemA : ∀ i : Fin m, ∃ a : α, pA a = i := by
      intro i
      rcases Finset.mem_image.1 (eV.symm i).property with ⟨a | b, _, hab⟩
      · exact ⟨a, (hpA_iff a i).2 hab⟩
      · have hinB : graphColor B k b ∈ (Finset.univ : Finset β).val.map (graphColor B k) :=
          Multiset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩
        rw [← hms_eq] at hinB
        rcases Multiset.mem_map.1 hinB with ⟨a, _, ha⟩
        exact ⟨a, (hpA_iff a i).2 (ha.trans hab)⟩
    let rep : Fin m → α := fun i ↦ (hmemA i).choose
    let deg : Fin m → Fin m → ℕ :=
      fun i j ↦ (graphColor A (k + 1) (rep i)).count (eV.symm j).1
    have hdegA : ∀ i a j, pA a = i →
        (Finset.univ.filter fun w : α ↦ ![a, w] ∈ A.rel () ∧ pA w = j).card = deg i j := by
      intro i a j hpa
      have hcol : graphColor A k a = graphColor A k (rep i) :=
        ((hpA_iff a i).1 hpa).trans ((hpA_iff (rep i) i).1 (hmemA i).choose_spec).symm
      have hstep : graphColor A (k + 1) a = graphColor A (k + 1) (rep i) :=
        hlift (.inl a) (.inl (rep i)) hcol
      dsimp only [deg]
      rw [← hstep, graphColor, Multiset.count_map, Finset.card_def, ← Finset.filter_val]
      congr 2
      rw [Finset.filter_filter]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpA_iff, eq_comm]
    have hdegB : ∀ i b j, pB b = i →
        (Finset.univ.filter fun w : β ↦ ![b, w] ∈ B.rel () ∧ pB w = j).card = deg i j := by
      intro i b j hpb
      have hcol : graphColor B k b = graphColor A k (rep i) :=
        ((hpB_iff b i).1 hpb).trans ((hpA_iff (rep i) i).1 (hmemA i).choose_spec).symm
      have hstep : graphColor B (k + 1) b = graphColor A (k + 1) (rep i) :=
        hlift (.inr b) (.inl (rep i)) hcol
      dsimp only [deg]
      rw [← hstep, graphColor, Multiset.count_map, Finset.card_def, ← Finset.filter_val]
      congr 2
      rw [Finset.filter_filter]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpB_iff, eq_comm]
    apply fracIso_of_hasCommonEquitablePartition
    rw [hasCommonEquitablePartition_iff]
    let ePair : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
    let qA : Constraint A → Fin (m * m) := fun c ↦ ePair (pA (c.tuple 0), pA (c.tuple 1))
    let qB : Constraint B → Fin (m * m) := fun c ↦ ePair (pB (c.tuple 0), pB (c.tuple 1))
    let sizeP : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun a : α ↦ pA a = i).card
    have hqCard_A : ∀ p : Fin m × Fin m,
        (Finset.univ.filter fun c : Constraint A ↦ qA c = ePair p).card =
          sizeP p.1 * deg p.1 p.2 := by
      intro ⟨i, j⟩
      have hbij : (Finset.univ.filter fun c : Constraint A ↦ qA c = ePair (i, j)).card =
          ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = i),
            (Finset.univ.filter fun w : α ↦ ![a, w] ∈ A.rel () ∧ pA w = j).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (t := Finset.univ.filter fun a : α ↦ pA a = i) (g := fun c : Constraint A ↦ c.tuple 0)]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          refine Finset.card_bij (fun c _ ↦ c.tuple 1) ?_ ?_ ?_
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have hq : pA (c.tuple 0) = i ∧ pA (c.tuple 1) = j :=
              Prod.mk.inj (ePair.injective hc.1)
            have heq : c.tuple = ![a, c.tuple 1] := funext fun t ↦ by
              fin_cases t
              · exact hc.2
              · rfl
            exact ⟨heq ▸ c.mem, hq.2⟩
          · intro c₁ hc₁ c₂ hc₂ h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
            ext
            refine heq_of_eq (funext fun t ↦ ?_)
            fin_cases t
            · exact hc₁.2.trans hc₂.2.symm
            · exact h1
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hw
            refine ⟨⟨(), ![a, w], hw.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, qA]
            exact ⟨by simp [ha, hw.2], rfl⟩
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact (Prod.mk.inj (ePair.injective hc)).1
      rw [hbij]
      calc ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = i),
            (Finset.univ.filter fun w : α ↦ ![a, w] ∈ A.rel () ∧ pA w = j).card
          = ∑ _ ∈ Finset.univ.filter (fun a : α ↦ pA a = i), deg i j :=
            Finset.sum_congr rfl fun a ha ↦ hdegA i a j (Finset.mem_filter.1 ha).2
        _ = sizeP i * deg i j := by simp [sizeP]
    have hqCard_B : ∀ p : Fin m × Fin m,
        (Finset.univ.filter fun c : Constraint B ↦ qB c = ePair p).card =
          sizeP p.1 * deg p.1 p.2 := by
      intro ⟨i, j⟩
      have hbij : (Finset.univ.filter fun c : Constraint B ↦ qB c = ePair (i, j)).card =
          ∑ b ∈ Finset.univ.filter (fun b : β ↦ pB b = i),
            (Finset.univ.filter fun w : β ↦ ![b, w] ∈ B.rel () ∧ pB w = j).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (t := Finset.univ.filter fun b : β ↦ pB b = i) (g := fun c : Constraint B ↦ c.tuple 0)]
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          refine Finset.card_bij (fun c _ ↦ c.tuple 1) ?_ ?_ ?_
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have hq : pB (c.tuple 0) = i ∧ pB (c.tuple 1) = j :=
              Prod.mk.inj (ePair.injective hc.1)
            have heq : c.tuple = ![b, c.tuple 1] := funext fun t ↦ by
              fin_cases t
              · exact hc.2
              · rfl
            exact ⟨heq ▸ c.mem, hq.2⟩
          · intro c₁ hc₁ c₂ hc₂ h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
            ext
            refine heq_of_eq (funext fun t ↦ ?_)
            fin_cases t
            · exact hc₁.2.trans hc₂.2.symm
            · exact h1
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hw
            refine ⟨⟨(), ![b, w], hw.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, qB]
            exact ⟨by simp [hb, hw.2], rfl⟩
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact (Prod.mk.inj (ePair.injective hc)).1
      rw [hbij]
      have hcardB : (Finset.univ.filter fun b : β ↦ pB b = i).card = sizeP i := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hpCard i,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
      calc ∑ b ∈ Finset.univ.filter (fun b : β ↦ pB b = i),
            (Finset.univ.filter fun w : β ↦ ![b, w] ∈ B.rel () ∧ pB w = j).card
          = ∑ _ ∈ Finset.univ.filter (fun b : β ↦ pB b = i), deg i j :=
            Finset.sum_congr rfl fun b hb ↦ hdegB i b j (Finset.mem_filter.1 hb).2
        _ = sizeP i * deg i j := by simp [hcardB]
    let cParam : Fin m → Fin (m * m) → Label graphSignature → ℕ := fun i idx l ↦
      let p := ePair.symm idx
      if l.pos = {0} then (if i = p.1 then deg p.1 p.2 else 0)
      else if l.pos = {1} then (if i = p.2 then deg p.2 p.1 else 0)
      else if l.pos = ∅ then
        sizeP p.1 * deg p.1 p.2 - (if i = p.1 then deg p.1 p.2 else 0) -
          (if i = p.2 then deg p.2 p.1 else 0)
      else 0
    let dParam : Fin (m * m) → Fin m → Label graphSignature → ℕ := fun idx i l ↦
      let p := ePair.symm idx
      if l.pos = {0} then (if i = p.1 then 1 else 0)
      else if l.pos = {1} then (if i = p.2 then 1 else 0)
      else if l.pos = ∅ then
        sizeP i - (if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0)
      else 0
    refine ⟨m, m * m, pA, pB, qA, qB, cParam, dParam, hpCard, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      have hidx : ePair (ePair.symm idx) = idx := ePair.apply_symm_apply idx
      rw [← hidx, hqCard_A (ePair.symm idx), hqCard_B (ePair.symm idx)]
    · exact fun i a idx l hpa ↦
        graph_count_c ePair sizeP deg hA pA hdegA hqCard_A i a idx l hpa
    · exact fun i b idx l hpb ↦
        graph_count_c ePair sizeP deg hB pB hdegB hqCard_B i b idx l hpb
    · exact fun idx c i l hqc ↦
        graph_count_d ePair sizeP hA pA (fun _ ↦ rfl) idx c i l hqc
    · exact fun idx c i l hqc ↦
        graph_count_d ePair sizeP hB pB (fun j ↦ by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hpCard j,
            Nat.card_eq_fintype_card, Fintype.card_subtype]) idx c i l hqc

end Papers.lipics_mfcs_2021_27
