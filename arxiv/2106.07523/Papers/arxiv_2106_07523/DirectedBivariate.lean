module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.Chentsov
public import Papers.arxiv_2106_07523.PerfectCorrelation

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Cantor and Chentsov Bivariate Directed Realizations (Proposition 6.2 & Section 6.1)

Formalizes the Cantor-space formulation of Proposition 6.2 (``) and the
Section 6.1 Chentsov arbitrary bivariate realization along directed closure-parent edges
`w ∈ G.parentSet (G.vertexClosure v)` from Robin J. Evans, *Dependency in DAG models with
Hidden Variables* (`arXiv:2106.07523v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
  SimpleGraph
open scoped ENNReal

universe u w

private def boolToZMod2' (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma boolToZMod2'_injective : Function.Injective boolToZMod2' := by
  intro a b h; cases a <;> cases b <;> revert h <;> decide

private lemma boolToZMod2'_xor (a b : Bool) :
    boolToZMod2' (xor a b) = boolToZMod2' a + boolToZMod2' b := by
  cases a <;> cases b <;> decide

private lemma boolToZMod2'_fold_xor {α : Type*} (s : Finset α) (f : α → Bool) :
    boolToZMod2' (s.fold xor false f) = ∑ x ∈ s, boolToZMod2' (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, boolToZMod2'_xor, ih, Finset.sum_insert ha]

private lemma cantorXorFinset_apply' {E : Type*} (s : Finset E) (x : E → (ℕ → Bool)) (n : ℕ) :
    cantorXorFinset s x n = s.fold xor false (fun e ↦ x e n) := by
  classical
  rw [cantorXorFinset_def]
  induction s using Finset.induction_on with
  | empty => simp [cantorZero_apply]
  | @insert a s ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, cantorXor_apply, ih]

private lemma iIndepFun_of_isEmpty' {ι Ω : Type*} [IsEmpty ι] {β : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : ∀ i, Ω → β i) : iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S _ _
  have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
  subst hS; simp

private lemma map_prod_pi_shift_eq {I α β : Type*} [Fintype I] [MeasurableSpace α]
    [MeasurableSpace β] {μ_w : Measure α} {μ : Measure β}
    [IsProbabilityMeasure μ] {op : β → β → β} (hop : Measurable (Function.uncurry op))
    (hmp : ∀ b₀ : β, μ.map (fun b ↦ op b b₀) = μ) {δ : α → I → β} (hδ : Measurable δ) :
    (μ_w.prod (Measure.pi fun _ : I ↦ μ)).map
        (fun q : α × (I → β) ↦ (q.1, fun i ↦ op (q.2 i) (δ q.1 i))) =
      μ_w.prod (Measure.pi fun _ : I ↦ μ) := by
  let Q : Measure (I → β) := Measure.pi fun _ : I ↦ μ
  let Ξ : α × (I → β) → α × (I → β) := fun q ↦ (q.1, fun i ↦ op (q.2 i) (δ q.1 i))
  have hΞ : Measurable Ξ := measurable_fst.prodMk <| measurable_pi_iff.mpr fun i ↦ by
    have hp : Measurable (fun q : α × (I → β) ↦ (q.2 i, δ q.1 i)) :=
      ((measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : α × (I → β) → _))).prodMk
        ((measurable_pi_apply i).comp (hδ.comp measurable_fst))
    simpa [Function.comp_def] using Measurable.comp hop hp
  have hslice : ∀ a : α, Q.map (fun z i ↦ op (z i) (δ a i)) = Q := fun a ↦ by
    have hop_a : ∀ i : I, Measurable (fun b ↦ op b (δ a i)) := fun i ↦ by
      have hp : Measurable (fun b : β ↦ (b, δ a i)) := measurable_id.prodMk measurable_const
      simpa [Function.comp_def] using Measurable.comp hop hp
    have hind : iIndepFun (fun (i : I) (z : I → β) ↦ op (z i) (δ a i)) Q :=
      (iIndepFun_pi fun _ : I ↦ aemeasurable_id).comp (fun i b ↦ op b (δ a i)) hop_a
    have hmarg : ∀ i : I, Q.map (fun z : I → β ↦ op (z i) (δ a i)) = μ := fun i ↦ by
      change Q.map ((fun b ↦ op b (δ a i)) ∘ Function.eval i) = μ
      rw [← Measure.map_map (hop_a i) (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : I ↦ μ) i).map_eq, hmp (δ a i)]
    have hmap := hind.map_fun_eq_pi_map fun i ↦
      ((hop_a i).comp (measurable_pi_apply i)).aemeasurable
    simpa [Q, Function.comp_def, hmarg] using hmap
  ext s hs
  rw [Measure.map_apply hΞ hs, Measure.prod_apply (hΞ hs), Measure.prod_apply hs]
  refine lintegral_congr fun a ↦ ?_
  have hτ : Measurable (fun z : I → β ↦ fun i ↦ op (z i) (δ a i)) :=
    measurable_pi_iff.mpr fun i ↦ by
      have hp : Measurable (fun z : I → β ↦ (z i, δ a i)) :=
        (measurable_pi_apply i).prodMk measurable_const
      simpa [Function.comp_def] using Measurable.comp hop hp
  have hpre : Prod.mk a ⁻¹' (Ξ ⁻¹' s) =
      (fun z : I → β ↦ fun i ↦ op (z i) (δ a i)) ⁻¹' (Prod.mk a ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply hτ (measurable_prodMk_left hs), hslice a]

private noncomputable def embeddingCantor (α : Type*) [MeasurableSpace α] [StandardBorelSpace α] :
    α → (ℕ → Bool) :=
  ((MeasurableEquiv.Set.univ ℝ).symm.trans
    (PolishSpace.measurableEquivNatBoolOfNotCountable Cardinal.not_countable_real)) ∘
      embeddingReal α

private lemma measurableEmbedding_embeddingCantor (α : Type*) [MeasurableSpace α]
    [StandardBorelSpace α] : MeasurableEmbedding (embeddingCantor α) :=
  (((MeasurableEquiv.Set.univ ℝ).symm.trans
    (PolishSpace.measurableEquivNatBoolOfNotCountable
      Cardinal.not_countable_real)).measurableEmbedding).comp (measurableEmbedding_embeddingReal α)

private lemma outDeg_le_one_of_isConvergingForest {U : Type*} {D : Digraph U} {B : Set U}
    (hF : IsConvergingForest D B) {x y₁ y₂ : U} (h₁ : D.Adj x y₁) (h₂ : D.Adj x y₂) :
    y₁ = y₂ := by
  rcases isConvergingForest_iff.mp hF with ⟨_, hB, h1, _⟩
  by_cases hx : x ∈ B
  · have hm : y₁ ∈ D.outNeighborSet x := h₁
    rw [hB x hx] at hm; exact hm.elim
  · obtain ⟨_, -, huniq⟩ := h1 x hx
    exact (huniq y₁ h₁).trans (huniq y₂ h₂).symm

private lemma reflTransGen_total_of_outDeg_le_one {U : Type*} {D : Digraph U}
    (hdet : ∀ ⦃x y₁ y₂ : U⦄, D.Adj x y₁ → D.Adj x y₂ → y₁ = y₂) {x a b : U}
    (ha : ReflTransGen D.Adj x a) (hb : ReflTransGen D.Adj x b) :
    ReflTransGen D.Adj a b ∨ ReflTransGen D.Adj b a := by
  induction ha using ReflTransGen.head_induction_on with
  | refl => exact .inl hb
  | @head z y hzy hya ih =>
    rcases ReflTransGen.cases_head hb with rfl | ⟨y', hzy', hy'b⟩
    · exact .inr (.head hzy hya)
    · exact ih ((hdet hzy hzy') ▸ hy'b)

private lemma chain_inParent_dichotomy {U : Type*} {D : Digraph U} {v' : U}
    (hF : IsConvergingForest D {v'}) (c₀' u : U) :
    (u = c₀' → ∀ p, D.Adj p u → ¬ ReflTransGen D.Adj c₀' p) ∧
      (u ≠ c₀' → ReflTransGen D.Adj c₀' u →
        ∃! p : U, D.Adj p u ∧ ReflTransGen D.Adj c₀' p) ∧
      (¬ ReflTransGen D.Adj c₀' u → ∀ p, D.Adj p u → ¬ ReflTransGen D.Adj c₀' p) ∧
      ReflTransGen D.Adj c₀' v' := by
  have hacyc : D.IsAcyclic := (isConvergingForest_iff.mp hF).1
  have hdet := fun ⦃x y₁ y₂ : U⦄ (h₁ : D.Adj x y₁) (h₂ : D.Adj x y₂) ↦
    outDeg_le_one_of_isConvergingForest hF h₁ h₂
  refine ⟨fun huc p hpu hcp ↦ ?_, fun hne hcu ↦ ?_, fun hnc p hpu hcp ↦ hnc (hcp.tail hpu), ?_⟩
  · subst huc; exact hacyc p (TransGen.head' hpu hcp)
  · rcases (reflTransGen_iff_eq_or_transGen.mp hcu) with heq | htr
    · exact (hne heq).elim
    · obtain ⟨p₀, hcp₀, hp₀u⟩ := TransGen.tail'_iff.mp htr
      refine ⟨p₀, ⟨hp₀u, hcp₀⟩, fun p₁ ⟨hp₁u, hcp₁⟩ ↦ by_contra fun hp₁₀ ↦ ?_⟩
      rcases reflTransGen_total_of_outDeg_le_one hdet hcp₁ hcp₀ with h10 | h01
      · rcases ReflTransGen.cases_head h10 with heq | ⟨q, hp₁q, hqp₀⟩
        · exact hp₁₀ heq
        · have hqu : q = u := hdet hp₁q hp₁u
          subst q; exact hacyc u (TransGen.tail' hqp₀ hp₀u)
      · rcases ReflTransGen.cases_head h01 with heq | ⟨q, hp₀q, hqp₁⟩
        · exact hp₁₀ heq.symm
        · have hqu : q = u := hdet hp₀q hp₀u
          subst q; exact hacyc u (TransGen.tail' hqp₁ hp₁u)
  · obtain ⟨b, hb, hcb⟩ := (isConvergingForest_iff.mp hF).2.2.2 c₀'
    exact (Set.mem_singleton_iff.mp hb) ▸ hcb

/-! ### 2. Topological `Fin k` Bridge and One-Root + Parent Subgraph -/

private noncomputable def treeTransportDir {U : Type*} (T : SimpleGraph U) {k : ℕ}
    (σ : U ≃ Fin k) : SimpleGraph (Fin k) where
  Adj i j := T.Adj (σ.symm i) (σ.symm j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

private lemma isTree_treeTransportDir {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {k : ℕ}
    (σ : U ≃ Fin k) : (treeTransportDir T σ).IsTree := by
  let iso : treeTransportDir T σ ≃g T :=
    { toFun := σ.symm, invFun := σ, left_inv := σ.apply_symm_apply,
      right_inv := σ.symm_apply_apply, map_rel_iff' := .rfl }
  exact iso.isTree_iff.mpr hT

private noncomputable def dirToPredFinsetDir {U : Type*} (D : Digraph U) {k : ℕ} (σ : U ≃ Fin k)
    (i : Fin k) : Finset {j : Fin k // j < i} :=
  @Finset.filter {j : Fin k // j < i}
    (fun j ↦ D.Adj (σ.symm j.1) (σ.symm i)) (Classical.decPred _) Finset.univ

private lemma mem_dirToPredFinsetDir {U : Type*} {D : Digraph U} {k : ℕ} (σ : U ≃ Fin k)
    {i : Fin k} {j : {j : Fin k // j < i}} :
    j ∈ dirToPredFinsetDir D σ i ↔ D.Adj (σ.symm j.1) (σ.symm i) := by
  classical simp [dirToPredFinsetDir]

private lemma card_outNeighborSet_oneRoot {U : Type*} {D : Digraph U} {v' : U}
    (hF : IsConvergingForest D {v'}) {k : ℕ} (σ : U ≃ Fin k)
    (hσ : ∀ ⦃u v : U⦄, D.Adj u v → σ u < σ v) :
    (outNeighborSet (dirToPredFinsetDir D σ) (σ v')).card = 0 ∧
      ∀ i : Fin k, i ≠ σ v' → (outNeighborSet (dirToPredFinsetDir D σ) i).card = 1 := by
  rcases isConvergingForest_iff.mp hF with ⟨_, hB, h1, _⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_outNeighborSet] at hj
    rcases hj with ⟨_, hmem⟩
    have hadj := (mem_dirToPredFinsetDir σ).mp hmem
    rw [σ.symm_apply_apply] at hadj
    have hm : σ.symm j ∈ D.outNeighborSet v' := hadj
    rw [hB v' rfl] at hm; exact hm
  · have hne : σ.symm i ≠ v' := fun h ↦ hi (σ.symm_apply_eq.mp h)
    obtain ⟨w, huw, huniq⟩ := h1 (σ.symm i) (fun h ↦ hne (Set.mem_singleton_iff.mp h))
    rw [Finset.card_eq_one]
    refine ⟨σ w, Finset.ext fun j ↦ ?_⟩
    rw [mem_outNeighborSet, Finset.mem_singleton]
    refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun hj ↦ ?_⟩
    · exact σ.symm_apply_eq.mp (huniq _ ((mem_dirToPredFinsetDir σ).mp hmem))
    · subst hj
      have hlt : i < σ w := by simpa [σ.apply_symm_apply] using hσ huw
      exact ⟨hlt, (mem_dirToPredFinsetDir σ).mpr (by simpa [σ.symm_apply_apply] using huw)⟩

private lemma treePredCantorSeq_oneRoot_eq_zero {k : ℕ} (T : SimpleGraph (Fin k))
    [Fintype T.edgeSet] (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) (r : Fin k)
    (hr_zero : (outNeighborSet S r).card = 0)
    (h_one : ∀ i : Fin k, i ≠ r → (outNeighborSet S i).card = 1)
    (z : T.edgeFinset → (ℕ → Bool)) :
    treePredCantorSeq T S z r = cantorZero := by
  have h := cantorXorFinset_treePredCantorSeq_eq_zero_of_convergingForest T S {r}
    (fun b hb ↦ (Finset.mem_singleton.mp hb) ▸ hr_zero)
    (fun i hi ↦ h_one i fun h ↦ hi (Finset.mem_singleton.mpr h)) z
  rwa [cantorXorFinset_singleton] at h

private lemma chainShift_zmod_step {U : Type*} {D : Digraph U} {v' : U}
    (hF : IsConvergingForest D {v'}) (c₀' : U) {k : ℕ} (σ : U ≃ Fin k)
    (hσ : ∀ ⦃u v : U⦄, D.Adj u v → σ u < σ v) {M : Type*} [AddCommMonoid M]
    (w₀ : M) (u : U) [DecidablePred (ReflTransGen D.Adj c₀')] [DecidableEq U] :
    (∑ j ∈ (dirToPredFinsetDir D σ (σ u)).attach,
        if ReflTransGen D.Adj c₀' (σ.symm j.1.1) then w₀ else 0) +
      (if u = c₀' then w₀ else 0) =
      if ReflTransGen D.Adj c₀' u then w₀ else 0 := by
  obtain ⟨hc0, h1, hnc, -⟩ := chain_inParent_dichotomy hF c₀' u
  by_cases huc : u = c₀'
  · subst huc
    have hzero : ∑ j ∈ (dirToPredFinsetDir D σ (σ u)).attach,
        (if ReflTransGen D.Adj u (σ.symm j.1.1) then w₀ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hadj := (mem_dirToPredFinsetDir σ).mp j.2
        rw [σ.symm_apply_apply] at hadj
        have hnc0 := hc0 rfl _ hadj
        simp [hnc0]
    have hrefl : ReflTransGen D.Adj u u := .refl
    simp [hzero, hrefl]
  · simp only [huc, ↓reduceIte, add_zero]
    by_cases hcu : ReflTransGen D.Adj c₀' u
    · simp only [hcu, ↓reduceIte]
      obtain ⟨p₀, ⟨hp₀u, hcp₀⟩, huniq⟩ := h1 huc hcu
      have hj₀_mem : (⟨σ p₀, hσ hp₀u⟩ : {j : Fin k // j < σ u}) ∈
          dirToPredFinsetDir D σ (σ u) :=
        (mem_dirToPredFinsetDir σ).mpr (by simpa [σ.symm_apply_apply] using hp₀u)
      let a₀ : dirToPredFinsetDir D σ (σ u) := ⟨⟨σ p₀, hσ hp₀u⟩, hj₀_mem⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ a₀)]
      have ha₀ : (if ReflTransGen D.Adj c₀' (σ.symm a₀.1.1) then w₀ else 0) = w₀ := by
        dsimp only [a₀]; simp [σ.symm_apply_apply, hcp₀]
      have hrest : ∑ j ∈ (dirToPredFinsetDir D σ (σ u)).attach.erase a₀,
          (if ReflTransGen D.Adj c₀' (σ.symm j.1.1) then w₀ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          obtain ⟨hne_a₀, _⟩ := Finset.mem_erase.mp hj
          by_cases hcj : ReflTransGen D.Adj c₀' (σ.symm j.1.1)
          · exfalso; apply hne_a₀
            have hadj := (mem_dirToPredFinsetDir σ).mp j.2
            rw [σ.symm_apply_apply] at hadj
            have heq := huniq (σ.symm j.1.1) ⟨hadj, hcj⟩
            exact Subtype.ext (Subtype.ext (σ.symm_apply_eq.mp heq))
          · simp [hcj]
      rw [ha₀, hrest, add_zero]
    · simp only [hcu, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hadj := (mem_dirToPredFinsetDir σ).mp j.2
        rw [σ.symm_apply_apply] at hadj
        have hncj := hnc hcu _ hadj
        simp [hncj]

private lemma chainShift_cantor_step {U : Type*} {D : Digraph U} {v' : U}
    (hF : IsConvergingForest D {v'}) (c₀' : U) {k : ℕ} (σ : U ≃ Fin k)
    (hσ : ∀ ⦃u v : U⦄, D.Adj u v → σ u < σ v) (w₀ : ℕ → Bool) (u : U)
    [DecidablePred (ReflTransGen D.Adj c₀')] [DecidableEq U] :
    cantorXor
      (cantorXorFinset (dirToPredFinsetDir D σ (σ u)).attach
        (fun j ↦ if ReflTransGen D.Adj c₀' (σ.symm j.1.1) then w₀ else cantorZero))
      (if u = c₀' then w₀ else cantorZero) =
      if ReflTransGen D.Adj c₀' u then w₀ else cantorZero := by
  funext n
  apply boolToZMod2'_injective
  rw [cantorXor_apply, boolToZMod2'_xor, cantorXorFinset_apply', boolToZMod2'_fold_xor]
  have hterm : ∀ p : Prop, ∀ [Decidable p],
      boolToZMod2' ((if p then w₀ else cantorZero) n) =
        if p then boolToZMod2' (w₀ n) else 0 := fun p _ ↦ by
    by_cases hp : p <;> simp [hp, boolToZMod2', cantorZero_apply]
  simp_rw [hterm]
  exact chainShift_zmod_step hF c₀' σ hσ (boolToZMod2' (w₀ n)) u

private def oneRootParentSubgraph {V : Type u} (C : Set V) (w c₀ : V)
    (H_C : MixedGraph C) : MixedGraph (insert w C : Set V) where
  dir := ⟨fun a b ↦
    (∃ (ha : a.1 ∈ C) (hb : b.1 ∈ C), H_C.dir.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
      (a.1 = w ∧ b.1 = c₀)⟩
  bidir :=
    { Adj := fun a b ↦ ∃ (ha : a.1 ∈ C) (hb : b.1 ∈ C), H_C.bidir.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩
      symm := ⟨fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩ }

private lemma oneRootParentSubgraph_le_fixSet {V : Type u} {G : MixedGraph V} {C : Set V}
    {w c₀ : V} (hwC : w ∉ C) (hc₀ : c₀ ∈ C) (hwc₀ : G.dir.Adj w c₀)
    {H_C : MixedGraph C} (hHC_le : H_C ≤ G.induce C) :
    oneRootParentSubgraph C w c₀ H_C ≤ (G.fixSet {w}).induce (insert w C) := by
  rw [MixedGraph.le_iff]
  refine ⟨fun a b hab ↦ ?_, fun a b ⟨ha, hb, hab⟩ ↦ ?_⟩
  · rw [dir_induce, Digraph.induce_adj, dir_fixSet, Digraph.deleteInEdges_adj,
      Set.mem_singleton_iff]
    rcases hab with ⟨ha, hb, hd⟩ | ⟨haw_eq, hb_eq⟩
    · have hg : G.dir.Adj a.1 b.1 := by
        have h1 := hHC_le.1 hd; rwa [dir_induce, Digraph.induce_adj] at h1
      exact ⟨fun hbw ↦ hwC (hbw ▸ hb), hg⟩
    · rw [haw_eq, hb_eq]
      exact ⟨fun hbw ↦ hwC (hbw ▸ hc₀), hwc₀⟩
  · rw [bidir_induce]
    change (G.fixSet {w}).bidir.Adj a.1 b.1
    rw [bidir_fixSet_adj, Set.mem_singleton_iff, Set.mem_singleton_iff]
    have hg : G.bidir.Adj a.1 b.1 := by
      have h2 := hHC_le.2 hab; rwa [bidir_induce] at h2
    exact ⟨fun haw ↦ hwC (haw ▸ ha), fun hbw ↦ hwC (hbw ▸ hb), hg⟩

private noncomputable def oneRootEdgeEquiv {V : Type u} {C : Set V} {w c₀ : V}
    {H_C : MixedGraph C} {k : ℕ} (σ : C ≃ Fin k)
    [Fintype (treeTransportDir H_C.bidir σ).edgeSet] :
    (treeTransportDir H_C.bidir σ).edgeFinset ≃
      (oneRootParentSubgraph C w c₀ H_C).bidir.edgeSet := by
  let emb : Fin k → (insert w C : Set V) :=
    fun i ↦ ⟨(σ.symm i).1, Set.mem_insert_of_mem w (σ.symm i).2⟩
  have hemb_inj : Function.Injective emb :=
    fun i₁ i₂ h ↦ σ.symm.injective (Subtype.ext (Subtype.mk.inj h))
  refine Equiv.ofBijective (fun e ↦ ⟨Sym2.map emb e.1, ?_⟩) ⟨?_, ?_⟩
  · have he := (treeTransportDir H_C.bidir σ).mem_edgeFinset.mp e.2
    rcases e with ⟨s, _⟩
    induction s using Sym2.ind with
    | _ i j =>
      exact (oneRootParentSubgraph C w c₀ H_C).bidir.mem_edgeSet.mpr
        ⟨(σ.symm i).2, (σ.symm j).2, (treeTransportDir H_C.bidir σ).mem_edgeSet.mp he⟩
  · intro e₁ e₂ h
    exact Subtype.ext (Sym2.map.injective hemb_inj (Subtype.mk.inj h))
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      rcases (oneRootParentSubgraph C w c₀ H_C).bidir.mem_edgeSet.mp hs with ⟨ha, hb, hab⟩
      have hadj : (treeTransportDir H_C.bidir σ).Adj (σ ⟨a.1, ha⟩) (σ ⟨b.1, hb⟩) := by
        dsimp [treeTransportDir]; simpa [σ.symm_apply_apply] using hab
      refine ⟨⟨s(σ ⟨a.1, ha⟩, σ ⟨b.1, hb⟩),
        (treeTransportDir H_C.bidir σ).mem_edgeFinset.mpr
          ((treeTransportDir H_C.bidir σ).mem_edgeSet.mpr hadj)⟩, ?_⟩
      ext : 1; simp [emb]

private lemma mem_oneRootEdgeEquiv {V : Type u} {C : Set V} {w c₀ : V} {H_C : MixedGraph C}
    {k : ℕ} (σ : C ≃ Fin k) [Fintype (treeTransportDir H_C.bidir σ).edgeSet]
    (e : (treeTransportDir H_C.bidir σ).edgeFinset) (u : C) :
    (⟨u.1, Set.mem_insert_of_mem w u.2⟩ : (insert w C : Set V)) ∈
      (oneRootEdgeEquiv (w := w) (c₀ := c₀) σ e).1 ↔ σ u ∈ e.1 := by
  let emb : Fin k → (insert w C : Set V) :=
    fun i ↦ ⟨(σ.symm i).1, Set.mem_insert_of_mem w (σ.symm i).2⟩
  have hemb_inj : Function.Injective emb :=
    fun i₁ i₂ h ↦ σ.symm.injective (Subtype.ext (Subtype.mk.inj h))
  have hemb : emb (σ u) = ⟨u.1, Set.mem_insert_of_mem w u.2⟩ := by simp [emb]
  rw [← hemb]
  change emb (σ u) ∈ Sym2.map emb e.1 ↔ σ u ∈ e.1
  rw [Sym2.mem_map]
  exact ⟨fun ⟨i, hi, h⟩ ↦ hemb_inj h ▸ hi, fun h ↦ ⟨σ u, h, rfl⟩⟩

private lemma closure_pair_eq_vertexClosure_of_mem {V : Type u} {G : MixedGraph V} {v w : V}
    (hw : w ∈ G.vertexClosure v) : G.closure {v, w} = G.vertexClosure v := by
  rw [G.vertexClosure_def] at hw ⊢
  have hv : v ∈ G.closure {v} := G.subset_closure {v} rfl
  have hsub1 : ({v} : Set V) ⊆ {v, w} := by simp
  have hsub2 : ({v, w} : Set V) ⊆ G.closure {v} := fun x hx ↦ by
    rcases hx with rfl | hx'; exacts [hv, (Set.mem_singleton_iff.mp hx') ▸ hw]
  exact Set.Subset.antisymm
    (by simpa [G.closure_idem] using G.closure_mono hsub2)
    (G.closure_mono hsub1)

/-! ### 3. Direct-Arc Realizations (`G.dir.Adj w v`) -/

/-- Direct-arc equal-variable realization: if `G.dir.Adj w v` in a finite ADMG `G`, then `G`
realizes equal mutually independent `μ`-distributed random variables at `(v, w)` for ANY measurable
space `α` and probability measure `μ`. -/
theorem realizesEqualIndep_of_dir_adj {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {α : Type w} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {v w : V}
    (hadj : G.dir.Adj w v) :
    RealizesEqualIndep G α μ v w := by
  classical
  have hvw : v ≠ w := (hG.isAcyclic_dir.ne_of_transGen (.single hadj)).symm
  let S₂ : Set V := {v, w}
  let v₂ : S₂ := ⟨v, .inl rfl⟩
  let w₂ : S₂ := ⟨w, .inr rfl⟩
  let H₂ : MixedGraph S₂ :=
    { dir := ⟨fun a b ↦ a = w₂ ∧ b = v₂⟩, bidir := ⊥ }
  have hH₂_le : H₂ ≤ G.induce S₂ := by
    rw [MixedGraph.le_iff]
    refine ⟨fun a b hab ↦ ?_, fun _ _ h ↦ h.elim⟩
    rcases hab with ⟨rfl, rfl⟩
    rw [dir_induce, Digraph.induce_adj]; exact hadj
  have hH₂_admg : H₂.IsADMG := (hG.induce S₂).anti hH₂_le
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  let _ : Fintype H₂.bidir.edgeSet := Fintype.ofFinite _
  let P₀ : Measure (S₂ → α) := Measure.pi fun _ ↦ μ
  let f : ∀ a : S₂, (∀ _ : H₂.dir.inNeighborSet a, α) →
      (∀ _ : {e : H₂.bidir.edgeSet // a ∈ e.1}, Unit) → α → α :=
    fun a pa _ ε ↦ if hav : a = v₂ then
      pa ⟨w₂, Digraph.mem_inNeighborSet_iff.mpr ⟨rfl, hav⟩⟩ else ε
  have hf : ∀ a : S₂, Measurable (fun p : (∀ _ : H₂.dir.inNeighborSet a, α) ×
      (∀ _ : {e : H₂.bidir.edgeSet // a ∈ e.1}, Unit) × α ↦ f a p.1 p.2.1 p.2.2) := fun a ↦ by
    dsimp only [f]
    by_cases hav : a = v₂
    · simp only [hav, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hav, ↓reduceDIte]; exact measurable_snd.comp measurable_snd
  let X : (S₂ → α) → (S₂ → α) := fun ω _ ↦ ω w₂
  have hX_m : Measurable X := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply w₂
  have heval : ∀ ω : S₂ → α,
      evalLatent (𝒳 := fun _ ↦ α) (ℰ := fun _ ↦ α) (ℋ := fun _ ↦ Unit) hH₂_admg f
        (fun a ↦ ω a) (fun _ ↦ ()) = X ω := fun ω ↦ by
    symm; refine eq_evalLatent_of_forall_eq hH₂_admg fun a ↦ ?_
    dsimp only [X, f]
    by_cases hav : a = v₂
    · simp [hav]
    · have haw : a = w₂ := by
        rcases a.2 with h1 | h2
        · exact (hav (Subtype.ext h1)).elim
        · exact Subtype.ext (Set.mem_singleton_iff.mp h2)
      subst haw; simp [hav]
  have _ : IsEmpty H₂.bidir.edgeSet := ⟨fun e ↦ by have h := e.property; simp [H₂] at h⟩
  have hHM : InMarginalModel (G.induce S₂) (P₀.map X) :=
    InMarginalModel.mono hH₂_le (hG.induce S₂) <|
      InMarginalModel.of_state_type0_latent_model (𝒳 := fun _ ↦ α) (ℰ := fun _ ↦ α)
        (ℋ := fun _ ↦ Unit) hH₂_admg P₀ (fun a ω ↦ ω a) (fun _ _ ↦ ()) f hf
        (iIndepFun_pi fun _ ↦ aemeasurable_id) (iIndepFun_of_isEmpty' _)
        (indepFun_const_right _ _) (fun a ↦ measurable_pi_apply a) (fun _ ↦ measurable_const)
        (by congr 1; funext ω; exact heval ω)
  have hempty : IsEmpty ({v₂, w₂}ᶜ : Set S₂) := ⟨fun u ↦ u.2 <| by
    rcases u.1.2 with h1 | h2
    · exact .inl (Subtype.ext h1)
    · exact .inr (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h2)))⟩
  have hS₂ : RealizesEqualIndep (G.induce S₂) α μ v₂ w₂ := by
    refine realizesEqualIndep_iff.mpr ⟨P₀.map X, hHM, ?_, ?_, ?_, iIndepFun_of_isEmpty' _⟩
    · have hdiag_m : Measurable (fun b : α ↦ (b, b)) := measurable_id.prodMk measurable_id
      rw [Measure.map_map ((measurable_pi_apply v₂).prodMk (measurable_pi_apply w₂)) hX_m,
        show ((fun x : S₂ → α ↦ (x v₂, x w₂)) ∘ X) = (fun b ↦ (b, b)) ∘ Function.eval w₂ from rfl,
        ← Measure.map_map hdiag_m (measurable_pi_apply w₂),
        (measurePreserving_eval (fun _ : S₂ ↦ μ) w₂).map_eq]
    · intro u huv huw
      exact (hempty.false ⟨u, fun h ↦ by
        rcases h with h1 | h2 <;> [exact huv h1; exact huw (Set.mem_singleton_iff.mp h2)]⟩).elim
    · rw [indepFun_map_iff hX_m ((measurable_pi_apply v₂).prodMk (measurable_pi_apply w₂))
        (measurable_pi_iff.mpr fun u ↦ hempty.elim u)]
      have hc : ((fun (x : S₂ → α) (u : ({v₂, w₂}ᶜ : Set S₂)) ↦ x u.1) ∘ X) =
          fun _ ↦ hempty.elim := funext fun _ ↦ funext fun u ↦ hempty.elim u
      rw [hc]; exact indepFun_const_right _ _
  exact RealizesEqualIndep.of_induce hG (Set.mem_insert v {w}) (Set.mem_insert_of_mem v rfl) hS₂

/-- Direct-arc Chentsov bivariate realization: if `G.dir.Adj w v` in a finite ADMG `G`, then for
nonempty standard Borel `𝒳 v` (and arbitrary measurable `𝒳 w`, `[∀ u, Nonempty (𝒳 u)]`), `G`
realizes ANY bivariate probability measure `ν` on `𝒳 v × 𝒳 w` without requiring any intermediate
Cantor state spaces. -/
theorem realizesBivariateIndep_of_dir_adj {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} [StandardBorelSpace (𝒳 v)] (hadj : G.dir.Adj w v)
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν := by
  classical
  have hvw : v ≠ w := (hG.isAcyclic_dir.ne_of_transGen (.single hadj)).symm
  let S₂ : Set V := {v, w}
  let v₂ : S₂ := ⟨v, .inl rfl⟩
  let w₂ : S₂ := ⟨w, .inr rfl⟩
  have hvw₂ : v₂ ≠ w₂ := fun h ↦ hvw (congrArg Subtype.val h)
  let H₂ : MixedGraph S₂ :=
    { dir := ⟨fun a b ↦ a = w₂ ∧ b = v₂⟩, bidir := ⊥ }
  have hH₂_le : H₂ ≤ G.induce S₂ := by
    rw [MixedGraph.le_iff]
    refine ⟨fun a b hab ↦ ?_, fun _ _ h ↦ h.elim⟩
    rcases hab with ⟨rfl, rfl⟩
    rw [dir_induce, Digraph.induce_adj]; exact hadj
  have hH₂_admg : H₂.IsADMG := (hG.induce S₂).anti hH₂_le
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  let _ : Fintype H₂.bidir.edgeSet := Fintype.ofFinite _
  let ν' : Measure (𝒳 w × 𝒳 v) := ν.map Prod.swap
  have _ : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hunif : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  let μ_unif_up : Measure (ULift.{w} ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).map ULift.up
  have _ : IsProbabilityMeasure μ_unif_up :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr hunif
  let ℰ_c : Type w := 𝒳 w × ULift.{w} ℝ
  let μ_c : Measure ℰ_c := ν'.fst.prod μ_unif_up
  let P₀ : Measure (S₂ → ℰ_c) := Measure.pi fun _ ↦ μ_c
  let f : ∀ a : S₂, (∀ b : H₂.dir.inNeighborSet a, 𝒳 b.1.1) →
      (∀ _ : {e : H₂.bidir.edgeSet // a ∈ e.1}, Unit) → ℰ_c → 𝒳 a.1 :=
    fun a pa _ ε ↦
      if hav : a = v₂ then
        hav ▸ chentsovKernelFun ν'
          (pa ⟨w₂, Digraph.mem_inNeighborSet_iff.mpr ⟨rfl, hav⟩⟩, ε.2.down)
      else
        have haw : a = w₂ := by
          rcases a.2 with h1 | h2
          · exact (hav (Subtype.ext h1)).elim
          · exact Subtype.ext (Set.mem_singleton_iff.mp h2)
        haw ▸ ε.1
  have hf : ∀ a : S₂, Measurable (fun p : (∀ b : H₂.dir.inNeighborSet a, 𝒳 b.1.1) ×
      (∀ _ : {e : H₂.bidir.edgeSet // a ∈ e.1}, Unit) × ℰ_c ↦ f a p.1 p.2.1 p.2.2) := fun a ↦ by
    dsimp only [f]
    by_cases hav : a = v₂
    · subst hav; simp only [↓reduceDIte]
      exact (measurable_chentsovKernelFun ν').comp
        (((measurable_pi_apply _).comp measurable_fst).prodMk
          (measurable_down.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    · have haw : a = w₂ := by
        rcases a.2 with h1 | h2
        · exact (hav (Subtype.ext h1)).elim
        · exact Subtype.ext (Set.mem_singleton_iff.mp h2)
      subst haw; simp only [hav, ↓reduceDIte]
      exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  let X : (S₂ → ℰ_c) → (∀ a : S₂, 𝒳 a.1) := fun ω a ↦
    if hav : a = v₂ then
      hav ▸ chentsovKernelFun ν' ((ω w₂).1, (ω v₂).2.down)
    else
      have haw : a = w₂ := by
        rcases a.2 with h1 | h2
        · exact (hav (Subtype.ext h1)).elim
        · exact Subtype.ext (Set.mem_singleton_iff.mp h2)
      haw ▸ (ω w₂).1
  have hX_m : Measurable X := measurable_pi_iff.mpr fun a ↦ by
    dsimp only [X]
    by_cases hav : a = v₂
    · subst hav; simp only [↓reduceDIte]
      exact (measurable_chentsovKernelFun ν').comp
        ((measurable_fst.comp (measurable_pi_apply w₂)).prodMk
          (measurable_down.comp (measurable_snd.comp (measurable_pi_apply v₂))))
    · have haw : a = w₂ := by
        rcases a.2 with h1 | h2
        · exact (hav (Subtype.ext h1)).elim
        · exact Subtype.ext (Set.mem_singleton_iff.mp h2)
      subst haw; simp only [hav, ↓reduceDIte]
      exact measurable_fst.comp (measurable_pi_apply w₂)
  have heval : ∀ ω : S₂ → ℰ_c,
      evalLatent (𝒳 := fun a : S₂ ↦ 𝒳 a.1) (ℰ := fun _ ↦ ℰ_c) (ℋ := fun _ ↦ Unit) hH₂_admg f
        (fun a ↦ ω a) (fun _ ↦ ()) = X ω := fun ω ↦ by
    symm; refine eq_evalLatent_of_forall_eq hH₂_admg fun a ↦ ?_
    dsimp only [X, f]
    by_cases hav : a = v₂
    · subst hav; simp [hvw₂.symm]
    · have haw : a = w₂ := by
        rcases a.2 with h1 | h2
        · exact (hav (Subtype.ext h1)).elim
        · exact Subtype.ext (Set.mem_singleton_iff.mp h2)
      subst haw; simp [hav]
  have _ : IsEmpty H₂.bidir.edgeSet := ⟨fun e ↦ by have h := e.property; simp [H₂] at h⟩
  have hHM : InMarginalModel (G.induce S₂) (P₀.map X) :=
    InMarginalModel.mono hH₂_le (hG.induce S₂) <|
      InMarginalModel.of_state_type0_latent_model (𝒳 := fun a : S₂ ↦ 𝒳 a.1) (ℰ := fun _ ↦ ℰ_c)
        (ℋ := fun _ ↦ Unit) hH₂_admg P₀ (fun a ω ↦ ω a) (fun _ _ ↦ ()) f hf
        (iIndepFun_pi fun _ ↦ aemeasurable_id) (iIndepFun_of_isEmpty' _)
        (indepFun_const_right _ _) (fun a ↦ measurable_pi_apply a) (fun _ ↦ measurable_const)
        (by congr 1; funext ω; exact heval ω)
  have hempty : IsEmpty ({v₂, w₂}ᶜ : Set S₂) := ⟨fun u ↦ u.2 <| by
    rcases u.1.2 with h1 | h2
    · exact .inl (Subtype.ext h1)
    · exact .inr (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h2)))⟩
  have hS₂ : RealizesBivariateIndep (𝒳 := fun a : S₂ ↦ 𝒳 a.1) (G.induce S₂) v₂ w₂ ν := by
    refine realizesBivariateIndep_iff.mpr ⟨P₀.map X, hHM, ?_, ?_, iIndepFun_of_isEmpty' _⟩
    · have hW : Measurable (fun ω : S₂ → ℰ_c ↦ (ω w₂).1) :=
        measurable_fst.comp (measurable_pi_apply w₂)
      have hU : Measurable (fun ω : S₂ → ℰ_c ↦ (ω v₂).2.down) :=
        measurable_down.comp (measurable_snd.comp (measurable_pi_apply v₂))
      have hWU : IndepFun (fun ω : S₂ → ℰ_c ↦ (ω w₂).1) (fun ω ↦ (ω v₂).2.down) P₀ :=
        ((iIndepFun_pi fun _ : S₂ ↦ aemeasurable_id).indepFun hvw₂.symm).comp
          measurable_fst (measurable_down.comp measurable_snd)
      have hWlaw : P₀.map (fun ω ↦ (ω w₂).1) = ν'.fst := by
        change P₀.map (Prod.fst ∘ Function.eval w₂) = ν'.fst
        rw [← Measure.map_map measurable_fst (measurable_pi_apply w₂),
          (measurePreserving_eval (fun _ : S₂ ↦ μ_c) w₂).map_eq, map_fst_prod]
      have hUlaw : P₀.map (fun ω ↦ (ω v₂).2.down) = volume.restrict (Ioo (0 : ℝ) 1) := by
        change P₀.map ((ULift.down ∘ Prod.snd) ∘ Function.eval v₂) = _
        rw [← Measure.map_map (measurable_down.comp measurable_snd) (measurable_pi_apply v₂),
          (measurePreserving_eval (fun _ : S₂ ↦ μ_c) v₂).map_eq,
          ← Measure.map_map measurable_down measurable_snd, map_snd_prod]
        dsimp only [μ_unif_up]
        rw [Measure.map_map measurable_down measurable_up]
        exact Measure.map_id
      have hswap_eq := map_chentsovKernelFun_indepFun P₀ ν' hW hU hWU hWlaw hUlaw
      rw [Measure.map_map ((measurable_pi_apply v₂).prodMk (measurable_pi_apply w₂)) hX_m]
      let rawPair : (S₂ → ℰ_c) → 𝒳 w × 𝒳 v :=
        fun ω ↦ ((ω w₂).1, chentsovKernelFun ν' ((ω w₂).1, (ω v₂).2.down))
      have hraw_m : Measurable rawPair :=
        hW.prodMk ((measurable_chentsovKernelFun ν').comp (hW.prodMk hU))
      have hcomp : ((fun x : ∀ a : S₂, 𝒳 a.1 ↦ (x v₂, x w₂)) ∘ X) = Prod.swap ∘ rawPair := by
        funext ω; simp [X, rawPair, hvw₂.symm]
      rw [hcomp, ← Measure.map_map measurable_swap hraw_m, hswap_eq]
      dsimp only [ν']; rw [Measure.map_map measurable_swap measurable_swap]; simp
    · rw [indepFun_map_iff hX_m ((measurable_pi_apply v₂).prodMk (measurable_pi_apply w₂))
        (measurable_pi_iff.mpr fun u ↦ hempty.elim u)]
      have hc : ((fun (x : ∀ a : S₂, 𝒳 a.1) (u : ({v₂, w₂}ᶜ : Set S₂)) ↦ x u.1) ∘ X) =
          fun _ ↦ hempty.elim := funext fun _ ↦ funext fun u ↦ hempty.elim u
      rw [hc]; exact indepFun_const_right _ _
  exact RealizesBivariateIndep.of_induce hG (Set.mem_insert v {w}) (Set.mem_insert_of_mem v rfl) hS₂

/-! ### 4. Cantor-Space and Chentsov Closure-Parent Realizations (Proposition 6.2 & Section 6.1) -/

private lemma oneRootParent_cantor_core {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {v w c₀ : V} (hw_not : w ∉ G.closure {v}) (hc₀ : c₀ ∈ G.closure {v})
    (hc₀_ne : c₀ ≠ v) (hwc₀ : G.dir.Adj w c₀)
    {𝒳 : (insert w (G.closure {v}) : Set V) → Type w} [∀ a, MeasurableSpace (𝒳 a)]
    {ℰ_w : Type w} {ℰ_v : Type} [MeasurableSpace ℰ_w] [MeasurableSpace ℰ_v]
    (μ_w : Measure ℰ_w) (μ_v : Measure ℰ_v) [IsProbabilityMeasure μ_w] [IsProbabilityMeasure μ_v]
    (g_w : ℰ_w → 𝒳 ⟨w, Set.mem_insert w _⟩) (hg_w : Measurable g_w)
    (enc : 𝒳 ⟨w, Set.mem_insert w _⟩ → (ℕ → Bool)) (henc : Measurable enc)
    (g_v : (ℕ → Bool) → ℰ_v → 𝒳 ⟨v, Set.mem_insert_of_mem w (G.subset_closure {v} rfl)⟩)
    (hg_v : Measurable (Function.uncurry g_v))
    (φ : ∀ u : G.closure {v}, u.1 ≠ v → (ℕ → Bool) →
      𝒳 ⟨u.1, Set.mem_insert_of_mem w u.2⟩)
    (hφ : ∀ u hu, Measurable (φ u hu))
    (ψ : ∀ u : G.closure {v}, u.1 ≠ v →
      𝒳 ⟨u.1, Set.mem_insert_of_mem w u.2⟩ → (ℕ → Bool))
    (hψ : ∀ u hu, Measurable (ψ u hu))
    (hψ_inv : ∀ u hu b, ψ u hu (φ u hu b) = b) :
    ∃ P_U : Measure (∀ a : (insert w (G.closure {v}) : Set V), 𝒳 a),
      let U : Set V := insert w (G.closure {v})
      let vU : U := ⟨v, Set.mem_insert_of_mem w (G.subset_closure {v} rfl)⟩
      let wU : U := ⟨w, Set.mem_insert w _⟩
      InMarginalModel (G.induce U) P_U ∧
      P_U.map (fun x ↦ (x vU, x wU)) =
        (μ_w.prod μ_v).map (fun q ↦ (g_v (enc (g_w q.1)) q.2, g_w q.1)) ∧
      (∀ u : G.closure {v}, (hu : u.1 ≠ v) →
        P_U.map (fun x ↦ x ⟨u.1, Set.mem_insert_of_mem w u.2⟩) =
          fairCoinMeasure.map (φ u hu)) ∧
      IndepFun (fun x ↦ (x vU, x wU))
        (fun (x : ∀ a : U, 𝒳 a) (a : ({vU, wU}ᶜ : Set U)) ↦ x a.1) P_U ∧
      iIndepFun (fun (a : ({vU, wU}ᶜ : Set U)) (x : ∀ b : U, 𝒳 b) ↦ x a.1) P_U := by
  classical
  let C : Set V := G.closure {v}
  have hvC : v ∈ C := G.subset_closure {v} rfl
  have hvw : v ≠ w := fun h ↦ hw_not (h ▸ hvC)
  let U : Set V := insert w C
  let vU : U := ⟨v, Set.mem_insert_of_mem w hvC⟩
  let wU : U := ⟨w, Set.mem_insert w C⟩
  have hvU_ne : vU ≠ wU := fun h ↦ hvw (Subtype.mk.inj h)
  have hconn_C : G.IsBidirectedConnected C := by
    dsimp only [C]; rw [← G.vertexClosure_def]; exact G.isBidirectedConnected_vertexClosure v
  obtain ⟨H_C, hHC_spec⟩ := exists_isMinimalClosureTreeSubgraph hconn_C
  obtain ⟨hHC_le, hHC_dir, hHC_tree⟩ := isMinimalClosureTreeSubgraph_iff.mp hHC_spec
  let v' : C := ⟨v, hvC⟩
  let c₀' : C := ⟨c₀, hc₀⟩
  have hc₀'_ne : c₀' ≠ v' := fun h ↦ hc₀_ne (congrArg Subtype.val h)
  have hB : (Subtype.val ⁻¹' ({v} : Set V) : Set C) = {v'} := by ext u; simp [v', Subtype.ext_iff]
  rw [hB] at hHC_dir
  have hHC_acyc : H_C.dir.IsAcyclic := (isConvergingForest_iff.mp hHC_dir).1
  let _ : Fintype C := Fintype.ofFinite C
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hHC_acyc
  let k := Fintype.card C
  let T' := treeTransportDir H_C.bidir σ
  let _ : Fintype T'.edgeSet := Fintype.ofFinite _
  have hT' : T'.IsTree := isTree_treeTransportDir hHC_tree σ
  let S_pred := dirToPredFinsetDir H_C.dir σ
  obtain ⟨hr_zero, h_one⟩ := card_outNeighborSet_oneRoot hHC_dir σ hσ
  have hr_empty : outNeighborSet S_pred (σ v') = ∅ := Finset.card_eq_zero.mp hr_zero
  let H_U := oneRootParentSubgraph C w c₀ H_C
  have hHU_le : H_U ≤ G.induce U :=
    (oneRootParentSubgraph_le_fixSet hw_not hc₀ hwc₀ hHC_le).trans
      (induce_mono_graph (G.fixSet_le {w}) U)
  have hHU_admg : H_U.IsADMG := (hG.induce U).anti hHU_le
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype H_U.bidir.edgeSet := Fintype.ofFinite _
  let eEdge := oneRootEdgeEquiv (w := w) (c₀ := c₀) (H_C := H_C) σ
  let μ_v_up : Measure (ULift.{w} ℰ_v) := μ_v.map ULift.up
  have _ : IsProbabilityMeasure μ_v_up :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  let ℰ_c : Type w := ℰ_w × ULift.{w} ℰ_v
  let μ_c : Measure ℰ_c := μ_w.prod μ_v_up
  let Q_obs : Measure (U → ℰ_c) := Measure.pi fun _ ↦ μ_c
  let Q_edge : Measure (H_U.bidir.edgeSet → (ℕ → Bool)) := Measure.pi fun _ ↦ fairCoinMeasure
  let Ω := (U → ℰ_c) × (H_U.bidir.edgeSet → (ℕ → Bool))
  let P₀ : Measure Ω := Q_obs.prod Q_edge
  have hp_ne : ∀ {u : C} (j : S_pred (σ u)), (σ.symm j.1.1).1 ≠ v := fun {u} j hpv ↦ by
    have hadj : H_C.dir.Adj (σ.symm j.1.1) u := by
      have := (mem_dirToPredFinsetDir σ).mp j.2; rwa [σ.symm_apply_apply] at this
    have hp_eq : σ.symm j.1.1 = v' := Subtype.ext hpv
    rw [hp_eq] at hadj
    have hm : u ∈ H_C.dir.outNeighborSet v' := hadj
    rw [(isConvergingForest_iff.mp hHC_dir).2.1 v' rfl] at hm; exact hm
  let f : ∀ a : U, (∀ q : H_U.dir.inNeighborSet a, 𝒳 q.1) →
      (∀ _ : {e : H_U.bidir.edgeSet // a ∈ e.1}, ℕ → Bool) → ℰ_c → 𝒳 a :=
    fun a pa lat ε ↦
      if haC : a.1 ∈ C then
        let u : C := ⟨a.1, haC⟩
        let predXor := cantorXorFinset (S_pred (σ u)).attach fun j ↦
          let p : C := σ.symm j.1.1
          have hadj_C : H_C.dir.Adj p u := by
            have := (mem_dirToPredFinsetDir σ).mp j.2; rwa [σ.symm_apply_apply] at this
          have hadj_U : H_U.dir.Adj ⟨p.1, Set.mem_insert_of_mem w p.2⟩ a := .inl ⟨p.2, haC, hadj_C⟩
          ψ p (hp_ne j)
            (pa ⟨⟨p.1, Set.mem_insert_of_mem w p.2⟩, Digraph.mem_inNeighborSet_iff.mpr hadj_U⟩)
        let edgeXor := cantorXorFinset (incidentEdges T' (σ u)) fun e ↦
          if hm : a ∈ (eEdge e).1 then lat ⟨eEdge e, hm⟩ else cantorZero
        if huv : u.1 = v then
          have hav : a = vU := Subtype.ext huv
          hav ▸ g_v (cantorXor predXor edgeXor) ε.2.down
        else
          let wXor := if huc : u = c₀' then
            have hadj_w : H_U.dir.Adj wU a := .inr ⟨rfl, congrArg Subtype.val huc⟩
            enc (pa ⟨wU, Digraph.mem_inNeighborSet_iff.mpr hadj_w⟩)
          else cantorZero
          φ u huv (cantorXor (cantorXor predXor wXor) edgeXor)
      else
        have haw : a = wU := Subtype.ext (Or.resolve_right a.2 haC)
        haw ▸ g_w ε.1
  have hf : ∀ a : U, Measurable (fun p : (∀ q : H_U.dir.inNeighborSet a, 𝒳 q.1) ×
      (∀ _ : {e : H_U.bidir.edgeSet // a ∈ e.1}, ℕ → Bool) × ℰ_c ↦ f a p.1 p.2.1 p.2.2) :=
    fun a ↦ by
      dsimp only [f]
      by_cases haC : a.1 ∈ C
      · simp only [haC, ↓reduceDIte]
        let u : C := ⟨a.1, haC⟩
        have hm_pred : Measurable (fun p : (∀ q : H_U.dir.inNeighborSet a, 𝒳 q.1) ×
            (∀ _ : {e : H_U.bidir.edgeSet // a ∈ e.1}, ℕ → Bool) × ℰ_c ↦
            cantorXorFinset (S_pred (σ u)).attach fun j ↦
              let p' : C := σ.symm j.1.1
              have hadj_C : H_C.dir.Adj p' u := by
                have := (mem_dirToPredFinsetDir σ).mp j.2; rwa [σ.symm_apply_apply] at this
              have hadj_U : H_U.dir.Adj ⟨p'.1, Set.mem_insert_of_mem w p'.2⟩ a :=
                .inl ⟨p'.2, haC, hadj_C⟩
              ψ p' (hp_ne j) (p.1 ⟨⟨p'.1, Set.mem_insert_of_mem w p'.2⟩,
                Digraph.mem_inNeighborSet_iff.mpr hadj_U⟩)) :=
          measurable_cantorXorFinset _ fun j _ ↦
            (hψ _ _).comp ((measurable_pi_apply _).comp measurable_fst)
        have hm_edge : Measurable (fun p : (∀ q : H_U.dir.inNeighborSet a, 𝒳 q.1) ×
            (∀ _ : {e : H_U.bidir.edgeSet // a ∈ e.1}, ℕ → Bool) × ℰ_c ↦
            cantorXorFinset (incidentEdges T' (σ u)) fun e ↦
              if hm : a ∈ (eEdge e).1 then p.2.1 ⟨eEdge e, hm⟩ else cantorZero) :=
          measurable_cantorXorFinset _ fun e _ ↦ by
            by_cases hm : a ∈ (eEdge e).1
            · simp only [hm, ↓reduceDIte]
              exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
            · simp only [hm, ↓reduceDIte]; exact measurable_const
        by_cases huv : a.1 = v
        · have hav : a = vU := Subtype.ext huv; subst hav
          simp only [vU, ↓reduceDIte]
          have hm_in := (hm_pred.cantorXor hm_edge).prodMk
            (measurable_down.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
          simpa [Function.comp_def] using Measurable.comp hg_v hm_in
        · simp only [huv, ↓reduceDIte]
          have hm_w : Measurable (fun p : (∀ q : H_U.dir.inNeighborSet a, 𝒳 q.1) ×
              (∀ _ : {e : H_U.bidir.edgeSet // a ∈ e.1}, ℕ → Bool) × ℰ_c ↦
              if huc : u = c₀' then
                have hadj_w : H_U.dir.Adj wU a := .inr ⟨rfl, congrArg Subtype.val huc⟩
                enc (p.1 ⟨wU, Digraph.mem_inNeighborSet_iff.mpr hadj_w⟩)
              else cantorZero) := by
            by_cases huc : u = c₀'
            · simp only [huc, ↓reduceDIte]
              exact henc.comp ((measurable_pi_apply _).comp measurable_fst)
            · simp only [huc, ↓reduceDIte]; exact measurable_const
          exact (hφ u huv).comp ((hm_pred.cantorXor hm_w).cantorXor hm_edge)
      · have haw : a = wU := Subtype.ext (Or.resolve_right a.2 haC); subst haw
        simp only [haC, ↓reduceDIte]
        exact hg_w.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  let rawY : Ω → C → (ℕ → Bool) := fun ω u ↦
    cantorXor (treePredCantorSeq T' S_pred (fun e ↦ ω.2 (eEdge e)) (σ u))
      (if ReflTransGen H_C.dir.Adj c₀' u then enc (g_w (ω.1 wU).1) else cantorZero)
  let X : Ω → ∀ a : U, 𝒳 a := fun ω a ↦
    if haC : a.1 ∈ C then
      let u : C := ⟨a.1, haC⟩
      if huv : u.1 = v then
        have hav : a = vU := Subtype.ext huv
        hav ▸ g_v (enc (g_w (ω.1 wU).1)) (ω.1 vU).2.down
      else φ u huv (rawY ω u)
    else
      have haw : a = wU := Subtype.ext (Or.resolve_right a.2 haC)
      haw ▸ g_w (ω.1 wU).1
  have hY0_meas : ∀ i : Fin k,
      Measurable (fun η : H_U.bidir.edgeSet → (ℕ → Bool) ↦
        treePredCantorSeq T' S_pred (fun e ↦ η (eEdge e)) i) := fun ⟨i, hi⟩ ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hstep : (fun η : H_U.bidir.edgeSet → (ℕ → Bool) ↦
          treePredCantorSeq T' S_pred (fun e ↦ η (eEdge e)) ⟨i, hi⟩) =
          fun η ↦ cantorXor
            (cantorXorFinset (S_pred ⟨i, hi⟩).attach
              fun j ↦ treePredCantorSeq T' S_pred (fun e ↦ η (eEdge e)) j.1.1)
            (cantorXorFinset (incidentEdges T' ⟨i, hi⟩) fun e ↦ η (eEdge e)) := by
        funext η; rw [treePredCantorSeq_def, treeEdgeCantorXor_def]
      rw [hstep]
      exact (measurable_cantorXorFinset _ fun j _ ↦ ih j.1.1.1 j.1.2 j.1.1.2).cantorXor
        (measurable_cantorXorFinset _ fun e _ ↦ measurable_pi_apply (eEdge e))
  have hrawY_m : ∀ u : C, Measurable (fun ω ↦ rawY ω u) := fun u ↦ by
    refine ((hY0_meas (σ u)).comp measurable_snd).cantorXor ?_
    by_cases hcu : ReflTransGen H_C.dir.Adj c₀' u
    · simp only [hcu, ↓reduceIte]
      exact henc.comp (hg_w.comp (measurable_fst.comp
        ((measurable_pi_apply wU).comp measurable_fst)))
    · simp only [hcu, ↓reduceIte]; exact measurable_const
  have hX_m : Measurable X := measurable_pi_iff.mpr fun a ↦ by
    dsimp only [X]
    by_cases haC : a.1 ∈ C
    · by_cases huv : a.1 = v
      · have hav : a = vU := Subtype.ext huv; subst hav
        simp only [haC, vU, ↓reduceDIte]
        have hm1 : Measurable (fun ω : Ω ↦ enc (g_w (ω.1 wU).1)) :=
          henc.comp (hg_w.comp (measurable_fst.comp
            ((measurable_pi_apply wU).comp measurable_fst)))
        have hm2 : Measurable (fun ω : Ω ↦ (ω.1 vU).2.down) :=
          measurable_down.comp (measurable_snd.comp
            ((measurable_pi_apply vU).comp measurable_fst))
        simpa [Function.comp_def] using Measurable.comp hg_v (hm1.prodMk hm2)
      · simp only [haC, huv, ↓reduceDIte]
        exact (hφ ⟨a.1, haC⟩ huv).comp (hrawY_m ⟨a.1, haC⟩)
    · have haw : a = wU := Subtype.ext (Or.resolve_right a.2 haC); subst haw
      simp only [haC, ↓reduceDIte]
      exact hg_w.comp (measurable_fst.comp ((measurable_pi_apply wU).comp measurable_fst))
  have heval : ∀ ω : Ω,
      evalLatent (ℰ := fun _ ↦ ℰ_c) (ℋ := fun _ ↦ ℕ → Bool) hHU_admg f
        (fun a ↦ ω.1 a) (fun e ↦ ω.2 e) = X ω := fun ω ↦ by
    symm; refine eq_evalLatent_of_forall_eq hHU_admg fun a ↦ ?_
    dsimp only [X, f]
    by_cases haC : a.1 ∈ C
    · let u : C := ⟨a.1, haC⟩
      have hedge_eq : (cantorXorFinset (incidentEdges T' (σ u)) fun e ↦
            if hm : a ∈ (eEdge e).1 then ω.2 (eEdge e) else cantorZero) =
          treeEdgeCantorXor T' (fun e ↦ ω.2 (eEdge e)) (σ u) := by
        rw [treeEdgeCantorXor_def, cantorXorFinset_def, cantorXorFinset_def]
        refine Finset.fold_congr fun e he ↦ ?_
        have ha_mem : a ∈ (eEdge e).1 :=
          (mem_oneRootEdgeEquiv σ e u).mpr (mem_incidentEdges.mp he)
        simp only [ha_mem, ↓reduceDIte]
      have hpred_eq : (cantorXorFinset (S_pred (σ u)).attach fun j ↦
            let p : C := σ.symm j.1.1
            ψ p (hp_ne j) (X ω ⟨p.1, Set.mem_insert_of_mem w p.2⟩)) =
          cantorXor
            (cantorXorFinset (S_pred (σ u)).attach fun j ↦
              treePredCantorSeq T' S_pred (fun e ↦ ω.2 (eEdge e)) j.1.1)
            (cantorXorFinset (S_pred (σ u)).attach fun j ↦
              if ReflTransGen H_C.dir.Adj c₀' (σ.symm j.1.1) then
                enc (g_w (ω.1 wU).1) else cantorZero) := by
        have hterm : ∀ j : S_pred (σ u),
            ψ (σ.symm j.1.1) (hp_ne j)
              (X ω ⟨(σ.symm j.1.1).1, Set.mem_insert_of_mem w (σ.symm j.1.1).2⟩) =
            rawY ω (σ.symm j.1.1) := fun j ↦ by
          have hjC : (σ.symm j.1.1).1 ∈ C := (σ.symm j.1.1).2
          have hjv : (σ.symm j.1.1).1 ≠ v := hp_ne j
          simp only [X, hjC, hjv, ↓reduceDIte, Subtype.eta]
          exact hψ_inv _ _ _
        simp_rw [hterm, rawY]
        funext n
        apply boolToZMod2'_injective
        simp only [cantorXor_apply, cantorXorFinset_apply', boolToZMod2'_xor,
          boolToZMod2'_fold_xor, Finset.sum_add_distrib, σ.apply_symm_apply]
      have hraw_eq : cantorXor
          (cantorXor
            (cantorXorFinset (S_pred (σ u)).attach fun j ↦
              let p : C := σ.symm j.1.1
              ψ p (hp_ne j) (X ω ⟨p.1, Set.mem_insert_of_mem w p.2⟩))
            (if u = c₀' then enc (g_w (ω.1 wU).1) else cantorZero))
          (cantorXorFinset (incidentEdges T' (σ u)) fun e ↦
            if hm : a ∈ (eEdge e).1 then ω.2 (eEdge e) else cantorZero) = rawY ω u := by
        rw [hpred_eq, hedge_eq]
        have h0_step := treePredCantorSeq_def T' S_pred (fun e ↦ ω.2 (eEdge e)) (σ u)
        have hc_step := chainShift_cantor_step hHC_dir c₀' σ hσ (enc (g_w (ω.1 wU).1)) u
        dsimp only [rawY]
        rw [h0_step, ← hc_step]
        funext n; simp only [cantorXor_apply]; cases (cantorXorFinset (S_pred (σ u)).attach
          (fun j ↦ treePredCantorSeq T' S_pred (fun e ↦ ω.2 (eEdge e)) j.1.1) n) <;>
          cases (cantorXorFinset (S_pred (σ u)).attach (fun j ↦
            if ReflTransGen H_C.dir.Adj c₀' (σ.symm j.1.1) then enc (g_w (ω.1 wU).1)
            else cantorZero) n) <;>
          cases ((if u = c₀' then enc (g_w (ω.1 wU).1) else cantorZero) n) <;>
          cases (treeEdgeCantorXor T' (fun e ↦ ω.2 (eEdge e)) (σ u) n) <;> rfl
      by_cases huv : a.1 = v
      · have hav : a = vU := Subtype.ext huv; subst hav
        simp only [haC, vU, ↓reduceDIte]
        have hu_eq : u = v' := Subtype.ext rfl
        have huc_ne : u ≠ c₀' := hu_eq ▸ hc₀'_ne.symm
        have hraw_v : cantorXor
            (cantorXorFinset (S_pred (σ u)).attach fun j ↦
              let p : C := σ.symm j.1.1
              ψ p (hp_ne j) (X ω ⟨p.1, Set.mem_insert_of_mem w p.2⟩))
            (cantorXorFinset (incidentEdges T' (σ u)) fun e ↦
              if hm : vU ∈ (eEdge e).1 then ω.2 (eEdge e) else cantorZero) =
            enc (g_w (ω.1 wU).1) := by
          have hr' := hraw_eq
          simp only [huc_ne, ↓reduceIte, cantorXor_zero] at hr'
          rw [hr']; dsimp only [rawY]
          have hv0 := treePredCantorSeq_oneRoot_eq_zero T' S_pred (σ v') hr_zero h_one
            (fun e ↦ ω.2 (eEdge e))
          have hcv : ReflTransGen H_C.dir.Adj c₀' v' :=
            (chain_inParent_dichotomy hHC_dir c₀' v').2.2.2
          rw [hu_eq, hv0]; simp [hcv, zero_cantorXor]
        rw [hraw_v]
      · simp only [haC, huv, ↓reduceDIte]
        have hw_val : (if huc : u = c₀' then enc (X ω wU) else cantorZero) =
            if u = c₀' then enc (g_w (ω.1 wU).1) else cantorZero := by
          by_cases huc : u = c₀' <;> simp [huc, X, wU, C, hw_not]
        rw [hw_val, hraw_eq]
    · have haw : a = wU := Subtype.ext (Or.resolve_right a.2 haC); subst haw
      simp [haC]
  have hE_ind : iIndepFun (fun (a : U) (ω : Ω) ↦ ω.1 a) P₀ :=
    (iIndepFun_map_iff measurable_fst fun a ↦ measurable_pi_apply a).mp <| by
      rw [map_fst_prod]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hH_ind : iIndepFun (fun (e : H_U.bidir.edgeSet) (ω : Ω) ↦ ω.2 e) P₀ :=
    (iIndepFun_map_iff measurable_snd fun e ↦ measurable_pi_apply e).mp <| by
      rw [map_snd_prod]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hEH_ind : IndepFun (fun (ω : Ω) (a : U) ↦ ω.1 a)
      (fun (ω : Ω) (e : H_U.bidir.edgeSet) ↦ ω.2 e) P₀ := indepFun_prod measurable_id measurable_id
  have hHM : InMarginalModel (G.induce U) (P₀.map X) :=
    InMarginalModel.mono hHU_le (hG.induce U) <|
      InMarginalModel.of_state_type0_latent_model (ℰ := fun _ ↦ ℰ_c) (ℋ := fun _ ↦ ℕ → Bool)
        hHU_admg P₀ (fun a ω ↦ ω.1 a) (fun e ω ↦ ω.2 e) f hf
        hE_ind hH_ind hEH_ind
        (fun a ↦ (measurable_pi_apply a).comp measurable_fst)
        (fun e ↦ (measurable_pi_apply e).comp measurable_snd)
        (by congr 1; funext ω; exact heval ω)
  let I := {i : Fin k // i ≠ σ v'}
  let Y0 : (H_U.bidir.edgeSet → (ℕ → Bool)) → I → (ℕ → Bool) :=
    fun η i ↦ treePredCantorSeq T' S_pred (fun e ↦ η (eEdge e)) i.1
  have hY0_m : Measurable Y0 := measurable_pi_iff.mpr fun i ↦ hY0_meas i.1
  have hZ_ind_Q : iIndepFun (fun (e : T'.edgeFinset) (η : H_U.bidir.edgeSet → (ℕ → Bool)) ↦
      η (eEdge e)) Q_edge :=
    (iIndepFun_pi fun _ : H_U.bidir.edgeSet ↦ aemeasurable_id).precomp eEdge.injective
  have hZ_law_Q : ∀ e : T'.edgeFinset,
      Q_edge.map (fun η : H_U.bidir.edgeSet → (ℕ → Bool) ↦ η (eEdge e)) = fairCoinMeasure :=
    fun e ↦ (measurePreserving_eval (fun _ : H_U.bidir.edgeSet ↦ fairCoinMeasure) (eEdge e)).map_eq
  obtain ⟨hY0_ind_Q, hY0_law_Q⟩ := iIndepFun_treePredCantorSeq_ne hT' S_pred hr_empty
    hZ_ind_Q (fun e ↦ measurable_pi_apply (eEdge e)) hZ_law_Q
  have hY0_pi : Q_edge.map Y0 = Measure.pi fun _ : I ↦ fairCoinMeasure := by
    have hm := hY0_ind_Q.map_fun_eq_pi_map fun (i : I) ↦ (hY0_meas i.1).aemeasurable
    simpa [Y0, Function.comp_def, hY0_law_Q] using hm
  let pairObs : (U → ℰ_c) → ℰ_w × ℰ_v := fun z ↦ ((z wU).1, (z vU).2.down)
  have hpairObs_m : Measurable pairObs :=
    (measurable_fst.comp (measurable_pi_apply wU)).prodMk
      (measurable_down.comp (measurable_snd.comp (measurable_pi_apply vU)))
  have hpairObs_law : Q_obs.map pairObs = μ_w.prod μ_v := by
    have hmW : Measurable (fun z : U → ℰ_c ↦ (z wU).1) :=
      measurable_fst.comp (measurable_pi_apply wU)
    have hmV : Measurable (fun z : U → ℰ_c ↦ (z vU).2.down) :=
      measurable_down.comp (measurable_snd.comp (measurable_pi_apply vU))
    have hind_wv : IndepFun (fun z : U → ℰ_c ↦ (z wU).1)
        (fun z ↦ (z vU).2.down) Q_obs :=
      ((iIndepFun_pi fun _ : U ↦ aemeasurable_id).indepFun hvU_ne.symm).comp
        measurable_fst (measurable_down.comp measurable_snd)
    dsimp only [pairObs]
    rw [hind_wv.map_prod_eq_prod_map_map hmW.aemeasurable hmV.aemeasurable]
    have hL : Q_obs.map (fun z ↦ (z wU).1) = μ_w := by
      change Q_obs.map (Prod.fst ∘ Function.eval wU) = μ_w
      rw [← Measure.map_map measurable_fst (measurable_pi_apply wU),
        (measurePreserving_eval (fun _ : U ↦ μ_c) wU).map_eq, map_fst_prod]
    have hR : Q_obs.map (fun z ↦ (z vU).2.down) = μ_v := by
      change Q_obs.map ((ULift.down ∘ Prod.snd) ∘ Function.eval vU) = μ_v
      rw [← Measure.map_map (measurable_down.comp measurable_snd) (measurable_pi_apply vU),
        (measurePreserving_eval (fun _ : U ↦ μ_c) vU).map_eq,
        ← Measure.map_map measurable_down measurable_snd, map_snd_prod]
      dsimp only [μ_v_up]
      rw [Measure.map_map measurable_down measurable_up]
      exact Measure.map_id
    rw [hL, hR]
  let δ : ℰ_w × ℰ_v → I → (ℕ → Bool) := fun q i ↦
    if ReflTransGen H_C.dir.Adj c₀' (σ.symm i.1) then enc (g_w q.1) else cantorZero
  have hδ_m : Measurable δ := measurable_pi_iff.mpr fun i ↦ by
    dsimp only [δ]
    by_cases hci : ReflTransGen H_C.dir.Adj c₀' (σ.symm i.1)
    · simp only [hci, ↓reduceIte]; exact henc.comp (hg_w.comp measurable_fst)
    · simp only [hci, ↓reduceIte]; exact measurable_const
  let fullMap : Ω → (ℰ_w × ℰ_v) × (I → (ℕ → Bool)) :=
    fun ω ↦ (pairObs ω.1, fun i ↦ cantorXor (Y0 ω.2 i) (δ (pairObs ω.1) i))
  have hfull_m : Measurable fullMap :=
    (hpairObs_m.comp measurable_fst).prodMk <| measurable_pi_iff.mpr fun i ↦
      (((measurable_pi_apply i).comp (hY0_m.comp measurable_snd)).cantorXor
        ((measurable_pi_apply i).comp (hδ_m.comp (hpairObs_m.comp measurable_fst))))
  have hjoint_I : P₀.map fullMap =
      (μ_w.prod μ_v).prod (Measure.pi fun _ : I ↦ fairCoinMeasure) := by
    have h1 : fullMap =
        (fun q : (ℰ_w × ℰ_v) × (I → (ℕ → Bool)) ↦
          (q.1, fun i ↦ cantorXor (q.2 i) (δ q.1 i))) ∘ Prod.map pairObs Y0 := rfl
    have hsh_m : Measurable (fun q : (ℰ_w × ℰ_v) × (I → (ℕ → Bool)) ↦
        (q.1, fun i ↦ cantorXor (q.2 i) (δ q.1 i))) :=
      measurable_fst.prodMk <| measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_snd).cantorXor
          ((measurable_pi_apply i).comp (hδ_m.comp measurable_fst))
    rw [h1, ← Measure.map_map hsh_m (hpairObs_m.prodMap hY0_m),
      ← Measure.map_prod_map Q_obs Q_edge hpairObs_m hY0_m, hpairObs_law, hY0_pi]
    exact map_prod_pi_shift_eq measurable_cantorXor
      (fun b₀ ↦ (measurePreserving_cantorXor_right b₀).map_eq) hδ_m
  let restEquiv : ({vU, wU}ᶜ : Set U) ≃ I :=
    { toFun := fun a ↦
        have haC : a.1.1 ∈ C := Or.resolve_left a.1.2 fun haw ↦
          a.2 (Set.mem_insert_of_mem vU (Set.mem_singleton_iff.mpr (Subtype.ext haw)))
        ⟨σ ⟨a.1.1, haC⟩, fun h ↦ by
          have heqC : (⟨a.1.1, haC⟩ : C) = v' := σ.injective h
          exact a.2 (Set.mem_insert_iff.mpr (.inl (Subtype.ext (Subtype.mk.inj heqC))))⟩
      invFun := fun i ↦
        ⟨⟨(σ.symm i.1).1, Set.mem_insert_of_mem w (σ.symm i.1).2⟩, fun h ↦ by
          rcases Set.mem_insert_iff.mp h with hv_eq | hw_eq
          · exact i.2 (σ.symm_apply_eq.mp (Subtype.ext (Subtype.mk.inj hv_eq)))
          · exact hw_not ((Subtype.mk.inj (Set.mem_singleton_iff.mp hw_eq)) ▸ (σ.symm i.1).2)⟩
      left_inv := fun a ↦ by ext; simp
      right_inv := fun i ↦ by ext1; simp }
  have hX_vw : ∀ ω : Ω, (X ω vU, X ω wU) =
      (g_v (enc (g_w (pairObs ω.1).1)) (pairObs ω.1).2, g_w (pairObs ω.1).1) := fun ω ↦ by
    simp [X, vU, wU, C, hvC, hw_not, pairObs]
  have hX_rest : ∀ (ω : Ω) (a : ({vU, wU}ᶜ : Set U)),
      let haC : a.1.1 ∈ C := Or.resolve_left a.1.2 fun haw ↦
        a.2 (Set.mem_insert_of_mem vU (Set.mem_singleton_iff.mpr (Subtype.ext haw)))
      have huv : a.1.1 ≠ v := fun hv ↦ a.2 (.inl (Subtype.ext hv))
      X ω a.1 = φ ⟨a.1.1, haC⟩ huv ((fullMap ω).2 (restEquiv a)) := fun ω a ↦ by
    intro haC huv
    dsimp only [X, rawY, fullMap, Y0, δ, restEquiv, pairObs]
    simp [haC, huv, σ.symm_apply_apply]
  refine ⟨P₀.map X, hHM, ?_, ?_, ?_, ?_⟩
  · have hout_m : Measurable (fun q : ℰ_w × ℰ_v ↦ (g_v (enc (g_w q.1)) q.2, g_w q.1)) :=
      (hg_v.comp ((henc.comp (hg_w.comp measurable_fst)).prodMk measurable_snd)).prodMk
        (hg_w.comp measurable_fst)
    rw [Measure.map_map ((measurable_pi_apply vU).prodMk (measurable_pi_apply wU)) hX_m,
      show ((fun x : ∀ a : U, 𝒳 a ↦ (x vU, x wU)) ∘ X) =
        ((fun q : ℰ_w × ℰ_v ↦ (g_v (enc (g_w q.1)) q.2, g_w q.1)) ∘ Prod.fst) ∘ fullMap from
        funext hX_vw,
      ← Measure.map_map (hout_m.comp measurable_fst) hfull_m, hjoint_I,
      ← Measure.map_map hout_m measurable_fst, map_fst_prod]
  · intro u hu
    let a : ({vU, wU}ᶜ : Set U) := ⟨⟨u.1, Set.mem_insert_of_mem w u.2⟩, fun h ↦ by
      rcases Set.mem_insert_iff.mp h with h1 | h2
      · exact hu (Subtype.mk.inj h1)
      · exact hw_not ((Subtype.mk.inj (Set.mem_singleton_iff.mp h2)) ▸ u.2)⟩
    rw [Measure.map_map (measurable_pi_apply a.1) hX_m]
    have hcomp : ((fun x : ∀ b : U, 𝒳 b ↦ x a.1) ∘ X) =
        ((φ u hu ∘ Function.eval (restEquiv a)) ∘ Prod.snd) ∘ fullMap :=
      funext fun ω ↦ hX_rest ω a
    have hev_m : Measurable (Function.eval (restEquiv a) : (I → (ℕ → Bool)) → (ℕ → Bool)) :=
      measurable_pi_apply (restEquiv a)
    rw [hcomp,
      ← Measure.map_map (((hφ u hu).comp hev_m).comp measurable_snd) hfull_m,
      hjoint_I, ← Measure.map_map ((hφ u hu).comp hev_m) measurable_snd,
      map_snd_prod, ← Measure.map_map (hφ u hu) hev_m,
      (measurePreserving_eval (fun _ : I ↦ fairCoinMeasure) (restEquiv a)).map_eq]
  · rw [indepFun_map_iff hX_m ((measurable_pi_apply vU).prodMk (measurable_pi_apply wU))
      (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1)]
    have hind_base : IndepFun (Prod.fst : (ℰ_w × ℰ_v) × (I → (ℕ → Bool)) → ℰ_w × ℰ_v) Prod.snd
        (P₀.map fullMap) := by
      rw [hjoint_I]; exact indepFun_prod measurable_id measurable_id
    have hind_pull := (indepFun_map_iff (f := Prod.fst) (g := Prod.snd) hfull_m
      measurable_fst measurable_snd).mp hind_base
    let φ_vw : ℰ_w × ℰ_v → 𝒳 vU × 𝒳 wU := fun q ↦ (g_v (enc (g_w q.1)) q.2, g_w q.1)
    let ψ_rest : (I → (ℕ → Bool)) → ∀ a : ({vU, wU}ᶜ : Set U), 𝒳 a.1 := fun z a ↦
      let haC : a.1.1 ∈ C := Or.resolve_left a.1.2 fun haw ↦
        a.2 (Set.mem_insert_of_mem vU (Set.mem_singleton_iff.mpr (Subtype.ext haw)))
      have huv : a.1.1 ≠ v := fun hv ↦ a.2 (.inl (Subtype.ext hv))
      φ ⟨a.1.1, haC⟩ huv (z (restEquiv a))
    have hφ_vw_m : Measurable φ_vw :=
      (hg_v.comp ((henc.comp (hg_w.comp measurable_fst)).prodMk measurable_snd)).prodMk
        (hg_w.comp measurable_fst)
    have hψ_rest_m : Measurable ψ_rest :=
      measurable_pi_iff.mpr fun a ↦ (hφ _ _).comp (measurable_pi_apply (restEquiv a))
    have hp := hind_pull.comp hφ_vw_m hψ_rest_m
    refine hp.congr (Filter.EventuallyEq.of_eq (funext fun ω ↦ (hX_vw ω).symm))
      (Filter.EventuallyEq.of_eq (funext fun ω ↦ funext fun a ↦ (hX_rest ω a).symm))
  · rw [iIndepFun_map_iff hX_m fun a ↦ measurable_pi_apply a.1]
    have hpi_snd : P₀.map (Prod.snd ∘ fullMap) = Measure.pi fun _ : I ↦ fairCoinMeasure := by
      rw [← Measure.map_map measurable_snd hfull_m, hjoint_I, map_snd_prod]
    have hind_I : iIndepFun (fun (i : I) (ω : Ω) ↦ (fullMap ω).2 i) P₀ := by
      have hm := (iIndepFun_map_iff (μ := P₀) (Y := fun (i : I) (z : I → (ℕ → Bool)) ↦ z i)
        (Φ := Prod.snd ∘ fullMap) (measurable_snd.comp hfull_m)
        fun i ↦ measurable_pi_apply i).mp
      rw [hpi_snd] at hm
      exact hm (iIndepFun_pi fun _ : I ↦ aemeasurable_id)
    let φ_a : ∀ a : ({vU, wU}ᶜ : Set U), (ℕ → Bool) → 𝒳 a.1 := fun a ↦
      let haC : a.1.1 ∈ C := Or.resolve_left a.1.2 fun haw ↦
        a.2 (Set.mem_insert_of_mem vU (Set.mem_singleton_iff.mpr (Subtype.ext haw)))
      have huv : a.1.1 ≠ v := fun hv ↦ a.2 (.inl (Subtype.ext hv))
      φ ⟨a.1.1, haC⟩ huv
    have hind_rest := (hind_I.precomp restEquiv.injective).comp φ_a (fun _ ↦ hφ _ _)
    convert hind_rest using 1; funext a ω; exact hX_rest ω a

/-- **Proposition 6.2 (``, Cantor space `ℕ → Bool`)**: if `w ∈ G.parentSet
(G.vertexClosure v)` in a finite ADMG `G`, then `G` realizes equal mutually independent
`fairCoinMeasure` random variables at `(v, w)`. -/
theorem realizesEqualIndep_cantor_of_mem_parentSet_vertexClosure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hw : w ∈ G.parentSet (G.vertexClosure v)) :
    RealizesEqualIndep G (ℕ → Bool) fairCoinMeasure v w := by
  classical
  have hvw : v ≠ w :=
    (hG.isAcyclic_dir.ne_of_transGen (G.transGen_of_mem_parentSet_vertexClosure hw)).symm
  by_cases hw_mem : w ∈ G.vertexClosure v
  · refine realizesEqualIndep_cantor_of_isBidirectedConnected_closure hG hvw ?_
    rw [closure_pair_eq_vertexClosure_of_mem hw_mem]
    exact G.isBidirectedConnected_vertexClosure v
  · have hw_C : w ∈ G.parentSet (G.closure {v}) := G.vertexClosure_def v ▸ hw
    have hw_notC : w ∉ G.closure {v} := G.vertexClosure_def v ▸ hw_mem
    obtain ⟨c₀, hc₀, hwc₀⟩ := mem_parentSet_iff.mp hw_C
    by_cases hcv : c₀ = v
    · exact realizesEqualIndep_of_dir_adj hG fairCoinMeasure (hcv ▸ hwc₀)
    · obtain ⟨P_U, hM_U, hpair_U, hmarg_U, hInd_U, hiInd_U⟩ :=
        oneRootParent_cantor_core hG hw_notC hc₀ hcv hwc₀
          (𝒳 := fun _ ↦ ℕ → Bool) fairCoinMeasure (Measure.dirac ())
          id measurable_id id measurable_id (fun b _ ↦ b) measurable_fst
          (fun _ _ ↦ id) (fun _ _ ↦ measurable_id)
          (fun _ _ ↦ id) (fun _ _ ↦ measurable_id) (fun _ _ _ ↦ rfl)
      have hvU : v ∈ insert w (G.closure {v}) :=
        Set.mem_insert_of_mem w (G.subset_closure {v} rfl)
      have hwU : w ∈ insert w (G.closure {v}) := Set.mem_insert w _
      dsimp only [id_eq] at hpair_U hmarg_U
      refine RealizesEqualIndep.of_induce hG hvU hwU
        (realizesEqualIndep_iff.mpr ⟨P_U, hM_U, ?_, ?_, hInd_U, hiInd_U⟩)
      · rw [hpair_U]
        have hdiag_m : Measurable (fun b : ℕ → Bool ↦ (b, b)) :=
          measurable_id.prodMk measurable_id
        have hcomp : (fun q : (ℕ → Bool) × Unit ↦ (q.1, q.1)) =
            (fun b : ℕ → Bool ↦ (b, b)) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map hdiag_m measurable_fst, map_fst_prod]
      · intro a hav haw
        have haC : a.1 ∈ G.closure {v} := Or.resolve_left a.2 fun h ↦ haw (Subtype.ext h)
        have huv : a.1 ≠ v := fun h ↦ hav (Subtype.ext h)
        simpa [Measure.map_id] using hmarg_U ⟨a.1, haC⟩ huv

/-- **Proposition 6.2 (``, arbitrary bivariate law on standard Borel spaces,
Section 6.1)**: if `w ∈ G.parentSet (G.vertexClosure v)` in a finite ADMG `G` and every
intermediate vertex `u ∈ G.vertexClosure v \ {v, w}` is measurably isomorphic to Cantor space
`ℕ → Bool`, then `G` realizes ANY bivariate probability measure `ν` on `𝒳 v × 𝒳 w` for nonempty
standard Borel `𝒳 v, 𝒳 w` (`[∀ u, Nonempty (𝒳 u)]`). -/
theorem realizesBivariateIndep_of_mem_parentSet_vertexClosure_of_equiv {V : Type u}
    {𝒳 : V → Type w} [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, Nonempty (𝒳 u)]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} [StandardBorelSpace (𝒳 v)]
    [StandardBorelSpace (𝒳 w)] (hw : w ∈ G.parentSet (G.vertexClosure v))
    (hunc : ∀ u ∈ G.vertexClosure v \ {v, w}, 𝒳 u ≃ᵐ (ℕ → Bool))
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν := by
  classical
  have hvw : v ≠ w :=
    (hG.isAcyclic_dir.ne_of_transGen (G.transGen_of_mem_parentSet_vertexClosure hw)).symm
  by_cases hw_mem : w ∈ G.vertexClosure v
  · refine realizesBivariateIndep_of_isBidirectedConnected_closure_of_equiv hG hvw ?_ ?_ ν
    · rw [closure_pair_eq_vertexClosure_of_mem hw_mem]
      exact G.isBidirectedConnected_vertexClosure v
    · rwa [closure_pair_eq_vertexClosure_of_mem hw_mem]
  · have hw_C : w ∈ G.parentSet (G.closure {v}) := G.vertexClosure_def v ▸ hw
    have hw_notC : w ∉ G.closure {v} := G.vertexClosure_def v ▸ hw_mem
    have hunc_C : ∀ u ∈ G.closure {v} \ {v, w}, 𝒳 u ≃ᵐ (ℕ → Bool) :=
      G.vertexClosure_def v ▸ hunc
    obtain ⟨c₀, hc₀, hwc₀⟩ := mem_parentSet_iff.mp hw_C
    by_cases hcv : c₀ = v
    · exact realizesBivariateIndep_of_dir_adj hG (hcv ▸ hwc₀) ν
    · let ν' : Measure (𝒳 w × 𝒳 v) := ν.map Prod.swap
      have _ : IsProbabilityMeasure ν' :=
        (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
      have hunif : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      let heW := measurableEmbedding_embeddingCantor (𝒳 w)
      let g_v : (ℕ → Bool) → ℝ → 𝒳 v := fun b t ↦ chentsovKernelFun ν' (heW.invFun b, t)
      have hg_v : Measurable (Function.uncurry g_v) :=
        (measurable_chentsovKernelFun ν').comp
          ((heW.measurable_invFun.comp measurable_fst).prodMk measurable_snd)
      let φ : ∀ u : G.closure {v}, u.1 ≠ v → (ℕ → Bool) → 𝒳 u.1 := fun u huv b ↦
        (hunc_C u.1 ⟨u.2, fun h ↦ by
          rcases h with h1 | h2
          · exact huv h1
          · exact hw_notC ((Set.mem_singleton_iff.mp h2) ▸ u.2)⟩).symm b
      let ψ : ∀ u : G.closure {v}, u.1 ≠ v → 𝒳 u.1 → (ℕ → Bool) := fun u huv x ↦
        hunc_C u.1 ⟨u.2, fun h ↦ by
          rcases h with h1 | h2
          · exact huv h1
          · exact hw_notC ((Set.mem_singleton_iff.mp h2) ▸ u.2)⟩ x
      obtain ⟨P_U, hM_U, hpair_U, -, hInd_U, hiInd_U⟩ :=
        oneRootParent_cantor_core hG hw_notC hc₀ hcv hwc₀
          (𝒳 := fun a ↦ 𝒳 a.1) ν'.fst (volume.restrict (Ioo (0 : ℝ) 1))
          id measurable_id (embeddingCantor (𝒳 w)) heW.measurable g_v hg_v
          φ (fun _ _ ↦ (hunc_C _ _).symm.measurable)
          ψ (fun _ _ ↦ (hunc_C _ _).measurable)
          (fun _ _ b ↦ (hunc_C _ _).apply_symm_apply b)
      have hvU : v ∈ insert w (G.closure {v}) :=
        Set.mem_insert_of_mem w (G.subset_closure {v} rfl)
      have hwU : w ∈ insert w (G.closure {v}) := Set.mem_insert w _
      dsimp only [id_eq] at hpair_U
      refine RealizesBivariateIndep.of_induce hG hvU hwU
        (realizesBivariateIndep_iff.mpr ⟨P_U, hM_U, ?_, hInd_U, hiInd_U⟩)
      rw [hpair_U]
      let rawPair : 𝒳 w × ℝ → 𝒳 w × 𝒳 v := fun q ↦ (q.1, chentsovKernelFun ν' q)
      have hraw_m : Measurable rawPair := measurable_fst.prodMk (measurable_chentsovKernelFun ν')
      have hcomp : (fun q : 𝒳 w × ℝ ↦ (g_v (embeddingCantor (𝒳 w) q.1) q.2, q.1)) =
          Prod.swap ∘ rawPair := by
        funext q; dsimp only [Function.comp_apply, Prod.swap, g_v, rawPair]
        rw [heW.leftInverse_invFun]
      rw [hcomp, ← Measure.map_map measurable_swap hraw_m, map_chentsovKernelFun_prod_eq ν']
      dsimp only [ν']; rw [Measure.map_map measurable_swap measurable_swap]; simp

/-- **Proposition 6.2 (``, arbitrary bivariate law on uncountable standard Borel
spaces, Section 6.1)**: if `w ∈ G.parentSet (G.vertexClosure v)` in a finite ADMG `G` and every
intermediate space `𝒳 u` (`u ∈ G.vertexClosure v \ {v, w}`) is uncountable standard Borel, then
`G` realizes any bivariate probability measure `ν` on `𝒳 v × 𝒳 w` independently of all other
observed variables (which are mutually independent). -/
theorem realizesBivariateIndep_of_mem_parentSet_vertexClosure_of_uncountable {V : Type u}
    {𝒳 : V → Type w} [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, StandardBorelSpace (𝒳 u)]
    [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hw : w ∈ G.parentSet (G.vertexClosure v))
    (hunc : ∀ u ∈ G.vertexClosure v \ {v, w}, ¬ Countable (𝒳 u))
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν :=
  realizesBivariateIndep_of_mem_parentSet_vertexClosure_of_equiv hG hw
    (fun u hu ↦ PolishSpace.measurableEquivNatBoolOfNotCountable (hunc u hu)) ν

end Papers.arxiv_2106_07523
