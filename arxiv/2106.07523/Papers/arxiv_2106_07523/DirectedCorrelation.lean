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

public import Papers.arxiv_2106_07523.PerfectCorrelation

/-!
# Directed Closure-Parent Correlation (Proposition 6.2, Remark 6.5, and Remark 8.3)

Formalizes discrete Proposition 6.2 (``), its `ZMod m` extension (Remark 6.5),
and Remark 8.3 (interventional clamping on `X_w`) from Robin J. Evans, *Dependency in DAG
models with Hidden Variables* (`arXiv:2106.07523v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
  SimpleGraph
open scoped ENNReal

universe u w

/-! ### 1. Probability Shift, Standard Borel Cantor Embedding, and One-Root Chain Algebra -/

private noncomputable def zmod2EquivBool' : ZMod 2 ≃ᵐ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private lemma map_zmod2EquivBool'_unifZMod :
    (unifZMod 2).map zmod2EquivBool' = fairCoinBit := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply zmod2EquivBool'.measurable (measurableSet_singleton b),
    show zmod2EquivBool' ⁻¹' ({b} : Set Bool) = {zmod2EquivBool'.symm b} by
      ext x; simp [zmod2EquivBool'.eq_symm_apply],
    unifZMod_singleton, fairCoinBit_singleton]
  norm_num

private lemma map_add_right_unifZMod (m : ℕ) [NeZero m] (b₀ : ZMod m) :
    (unifZMod m).map (fun b ↦ b + b₀) = unifZMod m := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    show (fun b : ZMod m ↦ b + b₀) ⁻¹' ({y} : Set (ZMod m)) = {y - b₀} by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_sub_iff_add_eq],
    unifZMod_singleton, unifZMod_singleton]

private lemma map_dirac_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (g : α → β) (hg : Measurable g) (a : α) :
    (Measure.dirac a).map g = Measure.dirac (g a) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.dirac_apply' _ (hg hs), Measure.dirac_apply' _ hs]; rfl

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
      ((measurable_pi_apply i).comp measurable_snd).prodMk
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

private lemma treePredZModSeq_oneRoot_eq_zero (m : ℕ) {k : ℕ} {T : SimpleGraph (Fin k)}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : Fin k)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (hr_zero : (outNeighborSet S r).card = 0)
    (h_one : ∀ i : Fin k, i ≠ r → (outNeighborSet S i).card = 1)
    (z : T.edgeFinset → ZMod m) :
    treePredZModSeq m hT r (fun _ ↦ false) S z r = 0 := by
  let x : Fin k → ZMod m := treePredZModSeq m hT r (fun _ ↦ false) S z
  have hy : ∀ i : Fin k, treeEdgeZModSum m hT r (fun _ ↦ false) z i =
      x i - ∑ j ∈ (S i).attach, x j.1.1 := fun i ↦
    eq_sub_of_add_eq' (treePredZModSeq_def m hT r (fun _ ↦ false) S z i).symm
  have hsum_zero : ∑ i : Fin k, treeEdgeZModSum m hT r (fun _ ↦ false) z i = 0 := by
    have hs := sum_side_false_treeEdgeZModSum_eq_sum_side_true m hT r (fun _ ↦ false) z
    simpa using hs
  simp_rw [hy] at hsum_zero
  rw [Finset.sum_sub_distrib] at hsum_zero
  have hdouble : ∑ i : Fin k, ∑ j ∈ (S i).attach, x j.1.1 =
      ∑ j : Fin k, (outNeighborSet S j).card • x j := by
    have hinner : ∀ i : Fin k, ∑ j ∈ (S i).attach, x j.1.1 =
        ∑ j : Fin k, if (∃ h : j < i, ⟨j, h⟩ ∈ S i) then x j else 0 := fun i ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun j _ ↦ j.1.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.1.2, j.2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun j hj ↦ let ⟨_, hlt, hmem⟩ := Finset.mem_filter.mp hj;
          ⟨⟨⟨j, hlt⟩, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hinner]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    congr 2; ext i; simp [mem_outNeighborSet]
  rw [hdouble, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    hr_zero, zero_nsmul, sub_zero] at hsum_zero
  have hrest : ∑ j ∈ Finset.univ.erase r, (x j - (outNeighborSet S j).card • x j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [h_one j (Finset.mem_erase.mp hj).1, one_nsmul, sub_self]
  rw [hrest, add_zero] at hsum_zero
  exact hsum_zero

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

/-! ### 3. `ZMod m` One-Root + Parent Realization, Remark 8.3, and Proposition 6.2 -/

/-- **Remark 8.3 (`arXiv:2106.07523v1`, lines 1972–1978, `ZMod m` formulation)**: when
`w ∈ G.parentSet (G.vertexClosure v)` and `w ∉ G.vertexClosure v` in a finite ADMG `G`, for ANY
marginal probability measure `μ_w` on `ZMod m` (`[NeZero m]` — including `Measure.dirac x_w` under
intervention on `X_w`), the post-intervention ADMG `G.fixSet {w}` (and hence `G`) supports a
distribution `P` in its marginal model such that `(X_v, X_w)` has diagonal law
`μ_w.map (a ↦ (a, a))`, every `u ∉ {v, w}` has marginal `unifZMod m`, `(X_v, X_w)` is independent
of `(X_u)_{u ∉ {v, w}}`, and `(X_u)_{u ∉ {v, w}}` are mutually independent. -/
theorem exists_inMarginalModel_fixSet_zmod_of_mem_parentSet_notMem {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) (m : ℕ) [NeZero m] {v w : V}
    (hw : w ∈ G.parentSet (G.vertexClosure v)) (hw_not : w ∉ G.vertexClosure v)
    (μ_w : Measure (ZMod m)) [IsProbabilityMeasure μ_w] :
    ∃ P : Measure (V → ZMod m),
      InMarginalModel (G.fixSet {w}) P ∧
      P.map (fun x ↦ (x v, x w)) = μ_w.map (fun a ↦ (a, a)) ∧
      (∀ u, u ≠ v → u ≠ w → P.map (fun x ↦ x u) = unifZMod m) ∧
      IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P ∧
      iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : V → ZMod m) ↦ x u.1) P := by
  classical
  set C : Set V := G.closure {v}
  have hC_vc : G.vertexClosure v = C := G.vertexClosure_def v
  have hvC : v ∈ C := G.subset_closure {v} rfl
  have hw_C : w ∈ G.parentSet C := hC_vc ▸ hw
  have hw_notC : w ∉ C := hC_vc ▸ hw_not
  have hvw : v ≠ w := fun h ↦ hw_notC (h ▸ hvC)
  obtain ⟨c₀, hc₀, hwc₀⟩ := mem_parentSet_iff.mp hw_C
  have hconn_C : G.IsBidirectedConnected C := hC_vc ▸ G.isBidirectedConnected_vertexClosure v
  obtain ⟨H_C, hHC_spec⟩ := exists_isMinimalClosureTreeSubgraph hconn_C
  obtain ⟨hHC_le, hHC_dir, hHC_tree⟩ := isMinimalClosureTreeSubgraph_iff.mp hHC_spec
  let v' : C := ⟨v, hvC⟩
  let c₀' : C := ⟨c₀, hc₀⟩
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
  set U : Set V := insert w C
  let H_U := oneRootParentSubgraph C w c₀ H_C
  have hfix_admg : (G.fixSet {w}).IsADMG := hG.anti (G.fixSet_le {w})
  have hHU_le : H_U ≤ (G.fixSet {w}).induce U :=
    oneRootParentSubgraph_le_fixSet hw_notC hc₀ hwc₀ hHC_le
  have hHU_admg : H_U.IsADMG := (hfix_admg.induce U).anti hHU_le
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype H_U.bidir.edgeSet := Fintype.ofFinite _
  let eEdge := oneRootEdgeEquiv (w := w) (c₀ := c₀) (H_C := H_C) σ
  let vU : U := ⟨v, Set.mem_insert_of_mem w hvC⟩
  let wU : U := ⟨w, Set.mem_insert w C⟩
  let Ω := ZMod m × (H_U.bidir.edgeSet → ZMod m)
  let Q_edge : Measure (H_U.bidir.edgeSet → ZMod m) := Measure.pi fun _ ↦ unifZMod m
  let P₀ : Measure Ω := μ_w.prod Q_edge
  let Z : T'.edgeFinset → Ω → ZMod m := fun e ω ↦ ω.2 (eEdge e)
  have hZ_ind_Q : iIndepFun (fun (e : T'.edgeFinset) (η : H_U.bidir.edgeSet → ZMod m) ↦
      η (eEdge e)) Q_edge :=
    (iIndepFun_pi fun _ : H_U.bidir.edgeSet ↦ aemeasurable_id).precomp eEdge.injective
  have hZ_law_Q : ∀ e : T'.edgeFinset,
      Q_edge.map (fun η : H_U.bidir.edgeSet → ZMod m ↦ η (eEdge e)) = unifZMod m := fun e ↦
    (measurePreserving_eval (fun _ : H_U.bidir.edgeSet ↦ unifZMod m) (eEdge e)).map_eq
  obtain ⟨hX0_ind_Q, hX0_law_Q⟩ := iIndepFun_treePredZModSeq_ne m hT' (fun _ ↦ false) S_pred
    hr_empty hZ_ind_Q (fun e ↦ measurable_pi_apply (eEdge e)) hZ_law_Q
  let f : ∀ a : U, (∀ _ : H_U.dir.inNeighborSet a, ZMod m) →
      (∀ _ : {e : H_U.bidir.edgeSet // a ∈ e.1}, ZMod m) → ZMod m → ZMod m :=
    fun a pa lat ε ↦
      if haC : a.1 ∈ C then
        let u : C := ⟨a.1, haC⟩
        (∑ j ∈ (S_pred (σ u)).attach,
          let p : C := σ.symm j.1.1
          have hadj_C : H_C.dir.Adj p u := by
            have := (mem_dirToPredFinsetDir σ).mp j.2; rwa [σ.symm_apply_apply] at this
          have hadj_U : H_U.dir.Adj ⟨p.1, Set.mem_insert_of_mem w p.2⟩ a :=
            .inl ⟨p.2, haC, hadj_C⟩
          pa ⟨⟨p.1, Set.mem_insert_of_mem w p.2⟩, Digraph.mem_inNeighborSet_iff.mpr hadj_U⟩) +
        (if huc : u = c₀' then
          have hadj_w : H_U.dir.Adj wU a := .inr ⟨rfl, congrArg Subtype.val huc⟩
          pa ⟨wU, Digraph.mem_inNeighborSet_iff.mpr hadj_w⟩
        else 0) +
        ∑ e : T'.edgeFinset, treeEdgeSign m hT' (σ v') (fun _ ↦ false) e (σ u) *
          (if hm : a ∈ (eEdge e).1 then lat ⟨eEdge e, hm⟩ else 0)
      else ε
  let X : Ω → U → ZMod m := fun ω a ↦
    if haC : a.1 ∈ C then
      let u : C := ⟨a.1, haC⟩
      treePredZModSeq m hT' (σ v') (fun _ ↦ false) S_pred (fun e ↦ Z e ω) (σ u) +
        if ReflTransGen H_C.dir.Adj c₀' u then ω.1 else 0
    else ω.1
  have hE_ind : iIndepFun (fun (a : U) (ω : Ω) ↦ if a = wU then ω.1 else 0) P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases hwS : wU ∈ S
    · have hrest : ∀ a ∈ S.erase wU,
          ((fun ω : Ω ↦ if a = wU then ω.1 else 0) ⁻¹' sets a) =
            if (0 : ZMod m) ∈ sets a then Set.univ else ∅ := fun a ha ↦ by
        have hne : a ≠ wU := (Finset.mem_erase.mp ha).1
        ext ω; simp [hne]
      by_cases hall : ∀ a ∈ S.erase wU, (0 : ZMod m) ∈ sets a
      · have hI : (⋂ a ∈ S, (fun ω : Ω ↦ if a = wU then ω.1 else 0) ⁻¹' sets a) =
            Prod.fst ⁻¹' sets wU := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
          refine ⟨fun h ↦ by simpa using h wU hwS, fun hwω a ha ↦ ?_⟩
          by_cases haw : a = wU
          · subst haw; simpa using hwω
          · simp [haw, hall a (Finset.mem_erase.mpr ⟨haw, ha⟩)]
        rw [hI, ← Finset.mul_prod_erase S _ hwS]
        have hp1 : ∏ a ∈ S.erase wU, P₀ ((fun ω : Ω ↦ if a = wU then ω.1 else 0) ⁻¹' sets a) = 1 :=
          Finset.prod_eq_one fun a ha ↦ by
            have hall_a := hall a ha
            rw [hrest a ha]; simp [hall_a]
        rw [hp1, mul_one]; simp
      · push Not at hall; obtain ⟨a₀, ha₀, hn0⟩ := hall
        have ha₀_S : a₀ ∈ S := Finset.mem_of_mem_erase ha₀
        have he0 : ((fun ω : Ω ↦ if a₀ = wU then ω.1 else 0) ⁻¹' sets a₀) = ∅ := by
          rw [hrest a₀ ha₀]; simp [hn0]
        have hI : (⋂ a ∈ S, (fun ω : Ω ↦ if a = wU then ω.1 else 0) ⁻¹' sets a) = ∅ :=
          Set.eq_empty_of_subset_empty fun _ hω ↦ he0 ▸ Set.mem_iInter₂.mp hω a₀ ha₀_S
        rw [hI, measure_empty, eq_comm]
        exact Finset.prod_eq_zero ha₀_S (by rw [he0, measure_empty])
    · by_cases hall : ∀ a ∈ S, (0 : ZMod m) ∈ sets a
      · have hI : (⋂ a ∈ S, (fun ω : Ω ↦ if a = wU then ω.1 else 0) ⁻¹' sets a) = Set.univ := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
          intro a ha; have hne : a ≠ wU := fun h ↦ hwS (h ▸ ha); simp [hne, hall a ha]
        rw [hI, measure_univ, eq_comm]
        exact Finset.prod_eq_one fun a ha ↦ by
          have hne : a ≠ wU := fun h ↦ hwS (h ▸ ha)
          have hu_eq : ((fun ω : Ω ↦ if a = wU then ω.1 else 0) ⁻¹' sets a) = Set.univ := by
            ext ω; simp [hne, hall a ha]
          rw [hu_eq, measure_univ]
      · push Not at hall; obtain ⟨a₀, ha₀, hn0⟩ := hall
        have hne : a₀ ≠ wU := fun h ↦ hwS (h ▸ ha₀)
        have he0 : ((fun ω : Ω ↦ if a₀ = wU then ω.1 else 0) ⁻¹' sets a₀) = ∅ := by
          ext ω; simp [hne, hn0]
        have hI' : (⋂ a ∈ S, (fun ω : Ω ↦ if a = wU then ω.1 else 0) ⁻¹' sets a) = ∅ :=
          Set.eq_empty_of_subset_empty fun _ hω ↦ he0 ▸ Set.mem_iInter₂.mp hω a₀ ha₀
        rw [hI', measure_empty, eq_comm]
        exact Finset.prod_eq_zero ha₀ (by rw [he0, measure_empty])
  have heval : ∀ ω : Ω,
      evalLatent hHU_admg f (fun a ↦ if a = wU then ω.1 else 0) (fun e ↦ ω.2 e) = X ω := fun ω ↦ by
    symm; refine eq_evalLatent_of_forall_eq hHU_admg fun a ↦ ?_
    dsimp only [X, f]
    by_cases haC : a.1 ∈ C
    · simp only [haC, ↓reduceDIte]
      let u : C := ⟨a.1, haC⟩
      have h_edge : ∑ e : T'.edgeFinset, treeEdgeSign m hT' (σ v') (fun _ ↦ false) e (σ u) *
            (if hm : a ∈ (eEdge e).1 then ω.2 (eEdge e) else 0) =
          treeEdgeZModSum m hT' (σ v') (fun _ ↦ false) (fun e ↦ Z e ω) (σ u) := by
        rw [treeEdgeZModSum_def]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hmem : σ u ∈ e.1
        · have ha_mem : a ∈ (eEdge e).1 := (mem_oneRootEdgeEquiv σ e u).mpr hmem
          simp only [ha_mem, ↓reduceDIte]; rfl
        · have ha_nmem : a ∉ (eEdge e).1 := fun h ↦ hmem ((mem_oneRootEdgeEquiv σ e u).mp h)
          have hsign0 : treeEdgeSign m hT' (σ v') (fun _ ↦ false) e (σ u) = 0 :=
            treeEdgeSign_eq_zero_of_notMem m hT' (σ v') (fun _ ↦ false) hmem
          simp [hsign0, ha_nmem]
      have hw_val : (if huc : u = c₀' then X ω wU else 0) = if u = c₀' then ω.1 else 0 := by
        by_cases huc : u = c₀'
        · simp [huc, X, wU, hw_notC]
        · simp [huc]
      have hpa_sum : (∑ j ∈ (S_pred (σ u)).attach,
          X ω ⟨(σ.symm j.1.1).1, Set.mem_insert_of_mem w (σ.symm j.1.1).2⟩) =
          (∑ j ∈ (S_pred (σ u)).attach,
            treePredZModSeq m hT' (σ v') (fun _ ↦ false) S_pred (fun e ↦ Z e ω) j.1.1) +
          ∑ j ∈ (S_pred (σ u)).attach,
            if ReflTransGen H_C.dir.Adj c₀' (σ.symm j.1.1) then ω.1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjC : (σ.symm j.1.1).1 ∈ C := (σ.symm j.1.1).2
        simp only [X, hjC, ↓reduceDIte, Subtype.eta, σ.apply_symm_apply]
      rw [h_edge, hw_val, hpa_sum]
      have h0_step := treePredZModSeq_def m hT' (σ v') (fun _ ↦ false) S_pred (fun e ↦ Z e ω) (σ u)
      have hc_step := chainShift_zmod_step hHC_dir c₀' σ hσ ω.1 u
      calc treePredZModSeq m hT' (σ v') (fun _ ↦ false) S_pred (fun e ↦ Z e ω) (σ u) +
            (if ReflTransGen H_C.dir.Adj c₀' u then ω.1 else 0)
        _ = ((∑ j ∈ (S_pred (σ u)).attach,
              treePredZModSeq m hT' (σ v') (fun _ ↦ false) S_pred (fun e ↦ Z e ω) j.1.1) +
              treeEdgeZModSum m hT' (σ v') (fun _ ↦ false) (fun e ↦ Z e ω) (σ u)) +
            ((∑ j ∈ (S_pred (σ u)).attach,
              if ReflTransGen H_C.dir.Adj c₀' (σ.symm j.1.1) then ω.1 else 0) +
              (if u = c₀' then ω.1 else 0)) := by rw [← h0_step, hc_step]
        _ = _ := by abel
    · have haw : a = wU := Subtype.ext (Or.resolve_right a.2 haC)
      subst haw; simp [haC]
  have hH_ind : iIndepFun (fun (e : H_U.bidir.edgeSet) (ω : Ω) ↦ ω.2 e) P₀ :=
    (iIndepFun_map_iff measurable_snd fun e ↦ measurable_pi_apply e).mp <| by
      rw [map_snd_prod]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hEH_ind : IndepFun (fun (ω : Ω) (a : U) ↦ if a = wU then ω.1 else 0)
      (fun (ω : Ω) (e : H_U.bidir.edgeSet) ↦ ω.2 e) P₀ := by
    have hp := (indepFun_prod (μ := μ_w) (ν := Q_edge) measurable_id measurable_id).comp
      (φ := fun (w₀ : ZMod m) (a : U) ↦ if a = wU then w₀ else 0)
      (ψ := id) Measurable.of_discrete measurable_id
    exact hp
  have hHM : InMarginalModel ((G.fixSet {w}).induce U) (P₀.map X) :=
    InMarginalModel.mono hHU_le (hfix_admg.induce U) <|
      InMarginalModel.of_type0_latent_model hHU_admg P₀
        (fun a ω ↦ if a = wU then ω.1 else 0) (fun e ω ↦ ω.2 e) f
        (fun _ ↦ Measurable.of_discrete) hE_ind hH_ind hEH_ind
        (fun _ ↦ Measurable.of_discrete) (fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
        (by congr 1; funext ω; exact heval ω)
  have hXv_eq : ∀ ω : Ω, X ω vU = ω.1 ∧ X ω wU = ω.1 := fun ω ↦ by
    refine ⟨?_, by simp [X, wU, hw_notC]⟩
    have hv0 := treePredZModSeq_oneRoot_eq_zero m hT' (σ v') S_pred hr_zero h_one (fun e ↦ Z e ω)
    have hcv : ReflTransGen H_C.dir.Adj c₀' v' := (chain_inParent_dichotomy hHC_dir c₀' v').2.2.2
    simp [X, vU, hvC, v', hv0, hcv]
  let I := {i : Fin k // i ≠ σ v'}
  let Y0 : (H_U.bidir.edgeSet → ZMod m) → I → ZMod m :=
    fun η i ↦ treePredZModSeq m hT' (σ v') (fun _ ↦ false) S_pred (fun e ↦ η (eEdge e)) i.1
  have hY0_pi : Q_edge.map Y0 = Measure.pi fun _ : I ↦ unifZMod m := by
    have hm := hX0_ind_Q.map_fun_eq_pi_map fun _ ↦ Measurable.of_discrete.aemeasurable
    simpa [Y0, hX0_law_Q] using hm
  let δ : ZMod m → I → ZMod m :=
    fun w₀ i ↦ if ReflTransGen H_C.dir.Adj c₀' (σ.symm i.1) then w₀ else 0
  have hjoint_I : P₀.map (fun ω : Ω ↦ (ω.1, fun i : I ↦ Y0 ω.2 i + δ ω.1 i)) =
      μ_w.prod (Measure.pi fun _ : I ↦ unifZMod m) := by
    have h1 : (fun ω : Ω ↦ (ω.1, fun i : I ↦ Y0 ω.2 i + δ ω.1 i)) =
        (fun q : ZMod m × (I → ZMod m) ↦ (q.1, fun i ↦ q.2 i + δ q.1 i)) ∘
          Prod.map id Y0 := rfl
    rw [h1, ← Measure.map_map Measurable.of_discrete (measurable_id.prodMap Measurable.of_discrete),
      ← Measure.map_prod_map μ_w Q_edge measurable_id Measurable.of_discrete, Measure.map_id,
      hY0_pi]
    exact map_prod_pi_shift_eq Measurable.of_discrete (map_add_right_unifZMod m)
      Measurable.of_discrete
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
          · exact hw_notC ((Subtype.mk.inj (Set.mem_singleton_iff.mp hw_eq)) ▸ (σ.symm i.1).2)⟩
      left_inv := fun a ↦ by ext; simp
      right_inv := fun i ↦ by ext1; simp }
  have hX_rest : ∀ (ω : Ω) (a : ({vU, wU}ᶜ : Set U)),
      X ω a.1 = Y0 ω.2 (restEquiv a) + δ ω.1 (restEquiv a) := fun ω a ↦ by
    have haC : a.1.1 ∈ C := Or.resolve_left a.1.2 fun haw ↦
      a.2 (Set.mem_insert_of_mem vU (Set.mem_singleton_iff.mpr (Subtype.ext haw)))
    dsimp only [X, Z, Y0, δ, restEquiv]; simp [haC, σ.symm_apply_apply]
  have hU_real : ∃ P_U : Measure (U → ZMod m),
      InMarginalModel ((G.fixSet {w}).induce U) P_U ∧
      P_U.map (fun x ↦ (x vU, x wU)) = μ_w.map (fun a ↦ (a, a)) ∧
      (∀ u : U, u ≠ vU → u ≠ wU → P_U.map (fun x ↦ x u) = unifZMod m) ∧
      IndepFun (fun x ↦ (x vU, x wU)) (fun x (u : ({vU, wU}ᶜ : Set U)) ↦ x u.1) P_U ∧
      iIndepFun (fun (u : ({vU, wU}ᶜ : Set U)) (x : U → ZMod m) ↦ x u.1) P_U := by
    refine ⟨P₀.map X, hHM, ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      have hcomp : ((fun x : U → ZMod m ↦ (x vU, x wU)) ∘ X) =
          (fun a ↦ (a, a)) ∘ Prod.fst :=
        funext fun ω ↦ Prod.ext (hXv_eq ω).1 (hXv_eq ω).2
      rw [hcomp, ← Measure.map_map Measurable.of_discrete measurable_fst, map_fst_prod]
    · intro u huv huw
      let a : ({vU, wU}ᶜ : Set U) := ⟨u, fun h ↦ by
        rcases Set.mem_insert_iff.mp h with h1 | h2
        exacts [huv h1, huw (Set.mem_singleton_iff.mp h2)]⟩
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      have hcomp : ((fun x : U → ZMod m ↦ x u) ∘ X) =
          (Function.eval (restEquiv a) ∘ Prod.snd) ∘
            (fun ω : Ω ↦ (ω.1, fun i : I ↦ Y0 ω.2 i + δ ω.1 i)) :=
        funext fun ω ↦ hX_rest ω a
      have hev_m : Measurable (Function.eval (restEquiv a) : (I → ZMod m) → ZMod m) :=
        measurable_pi_apply (restEquiv a)
      rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hjoint_I,
        ← Measure.map_map hev_m measurable_snd, map_snd_prod,
        (measurePreserving_eval (fun _ : I ↦ unifZMod m) (restEquiv a)).map_eq]
    · rw [indepFun_map_iff Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete]
      have hind_base : IndepFun (Prod.fst : ZMod m × (I → ZMod m) → ZMod m) Prod.snd
          (P₀.map (fun ω : Ω ↦ (ω.1, fun i : I ↦ Y0 ω.2 i + δ ω.1 i))) := by
        rw [hjoint_I]; exact indepFun_prod measurable_id measurable_id
      have hind_pull := (indepFun_map_iff (f := Prod.fst) (g := Prod.snd) Measurable.of_discrete
        measurable_fst measurable_snd).mp hind_base
      have hp := hind_pull.comp (φ := fun a : ZMod m ↦ (a, a))
        (ψ := fun (z : I → ZMod m) (a : ({vU, wU}ᶜ : Set U)) ↦ z (restEquiv a))
        Measurable.of_discrete Measurable.of_discrete
      refine hp.congr (Filter.EventuallyEq.of_eq (funext fun ω ↦ ?_))
        (Filter.EventuallyEq.of_eq (funext fun ω ↦ funext fun a ↦ (hX_rest ω a).symm))
      exact Prod.ext (hXv_eq ω).1.symm (hXv_eq ω).2.symm
    · rw [iIndepFun_map_iff Measurable.of_discrete fun _ ↦ Measurable.of_discrete]
      have hpi_snd : P₀.map (fun ω : Ω ↦ fun i : I ↦ Y0 ω.2 i + δ ω.1 i) =
          Measure.pi fun _ : I ↦ unifZMod m := by
        change P₀.map (Prod.snd ∘ fun ω : Ω ↦ (ω.1, fun i : I ↦ Y0 ω.2 i + δ ω.1 i)) = _
        rw [← Measure.map_map measurable_snd Measurable.of_discrete, hjoint_I, map_snd_prod]
      have hind_I : iIndepFun (fun (i : I) (ω : Ω) ↦ Y0 ω.2 i + δ ω.1 i) P₀ := by
        have hm := (iIndepFun_map_iff (μ := P₀) (Y := fun (i : I) (z : I → ZMod m) ↦ z i)
          (Φ := fun ω : Ω ↦ fun i : I ↦ Y0 ω.2 i + δ ω.1 i) Measurable.of_discrete
          fun i ↦ measurable_pi_apply i).mp
        rw [hpi_snd] at hm
        exact hm (iIndepFun_pi fun _ : I ↦ aemeasurable_id)
      have hind_rest := hind_I.precomp restEquiv.injective
      convert hind_rest using 1; funext a ω; exact hX_rest ω a
  rcases hU_real with ⟨P_U, hM_U, hpair_U, hmarg_U, hInd_U, hiInd_U⟩
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  have _ : IsProbabilityMeasure P_U := hM_U.isProbabilityMeasure
  let μ_out : ∀ _ : (Uᶜ : Set V), Measure (ZMod m) := fun _ ↦ unifZMod m
  rcases InMarginalModel.of_induce_prod_indep (𝒳 := fun _ ↦ ZMod m) hfix_admg hM_U μ_out with
    ⟨hMG, hMargU, hMargOut, -, -⟩
  have hP_eq := induceProdMeasure_eq (𝒳 := fun _ ↦ ZMod m) P_U μ_out
  refine ⟨induceProdMeasure P_U μ_out, hMG, ?_, ?_, ?_, ?_⟩
  · have hcomp : (fun x : V → ZMod m ↦ (x v, x w)) =
        (fun y : U → ZMod m ↦ (y vU, y wU)) ∘ (fun x (u : U) ↦ x u.1) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hMargU, hpair_U]
  · intro u huv huw
    by_cases hu : u ∈ U
    · have hcomp : (fun x : V → ZMod m ↦ x u) =
          (fun y : U → ZMod m ↦ y ⟨u, hu⟩) ∘ (fun x (a : U) ↦ x a.1) := rfl
      rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hMargU]
      exact hmarg_U ⟨u, hu⟩ (fun h ↦ huv (congrArg Subtype.val h))
        (fun h ↦ huw (congrArg Subtype.val h))
    · exact hMargOut u hu
  · -- Independence properties match the exact `induceProdMeasure` proof
    let Q_out : Measure ((Uᶜ : Set V) → ZMod m) := Measure.pi μ_out
    rw [hP_eq, indepFun_map_iff (measurable_combineSubgraphConfig (𝒳 := fun _ ↦ ZMod m))
      Measurable.of_discrete Measurable.of_discrete]
    have hmem_rest : ∀ {u : ({v, w}ᶜ : Set V)} (hu : u.1 ∈ U),
        (⟨u.1, hu⟩ : U) ∈ ({vU, wU}ᶜ : Set U) := fun {u} hu h_in ↦ u.2 <| by
      rcases Set.mem_insert_iff.mp h_in with h1 | h2
      · exact Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val h1))
      · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (Set.mem_singleton_iff.mp h2))))
    let glue : (({vU, wU}ᶜ : Set U) → ZMod m) × ((Uᶜ : Set V) → ZMod m) →
        ({v, w}ᶜ : Set V) → ZMod m :=
      fun q u ↦ if hu : u.1 ∈ U then q.1 ⟨⟨u.1, hu⟩, hmem_rest hu⟩ else q.2 ⟨u.1, hu⟩
    have hp := (indepFun_prod_left (μ₂ := Q_out)
      ((measurable_pi_apply vU).prodMk (measurable_pi_apply wU))
      (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1) hInd_U).comp
      measurable_id Measurable.of_discrete (ψ := glue)
    have hL : (id ∘ fun p : (U → ZMod m) × ((Uᶜ : Set V) → ZMod m) ↦ (p.1 vU, p.1 wU)) =
        ((fun x : V → ZMod m ↦ (x v, x w)) ∘ combineSubgraphConfig (𝒳 := fun _ ↦ ZMod m)) := by
      funext p; dsimp
      rw [combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ ZMod m) p vU.2,
        combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ ZMod m) p wU.2]
    have hR : (glue ∘ fun p : (U → ZMod m) × ((Uᶜ : Set V) → ZMod m) ↦
        (fun u : ({vU, wU}ᶜ : Set U) ↦ p.1 u.1, p.2)) =
        ((fun (x : V → ZMod m) (u : ({v, w}ᶜ : Set V)) ↦ x u.1) ∘
          combineSubgraphConfig (𝒳 := fun _ ↦ ZMod m)) := by
      funext p u; dsimp only [Function.comp_apply, glue]
      by_cases hu : u.1 ∈ U
      · simp only [hu, ↓reduceDIte, combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ ZMod m) p hu]
      · simp only [hu, ↓reduceDIte, combineSubgraphConfig_of_notMem (𝒳 := fun _ ↦ ZMod m) p hu]
    rwa [hL, hR] at hp
  · let Q_out : Measure ((Uᶜ : Set V) → ZMod m) := Measure.pi μ_out
    rw [hP_eq, iIndepFun_map_iff (μ := P_U.prod Q_out)
      (measurable_combineSubgraphConfig (𝒳 := fun _ ↦ ZMod m))
      (fun (u : ({v, w}ᶜ : Set V)) ↦ measurable_pi_apply u.1)]
    let T_set : Set ({v, w}ᶜ : Set V) := {u | u.1 ∈ U}
    have hmem_rest : ∀ u : T_set, (⟨u.1.1, u.2⟩ : U) ∈ ({vU, wU}ᶜ : Set U) := fun u h_in ↦
      u.1.2 <| by
        rcases Set.mem_insert_iff.mp h_in with h1 | h2
        · exact Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val h1))
        · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
            (congrArg Subtype.val (Set.mem_singleton_iff.mp h2))))
    let embT : T_set ↪ ({vU, wU}ᶜ : Set U) :=
      ⟨fun u ↦ ⟨⟨u.1.1, u.2⟩, hmem_rest u⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))⟩
    let embC : (T_setᶜ : Set ({v, w}ᶜ : Set V)) ↪ (Uᶜ : Set V) :=
      ⟨fun b ↦ ⟨b.1.1, b.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : (Uᶜ : Set V) → V) h))⟩
    let Z₁ : ∀ _ : T_set, (U → ZMod m) × ((Uᶜ : Set V) → ZMod m) → ZMod m :=
      fun u p ↦ p.1 ⟨u.1.1, u.2⟩
    let Z₂ : ∀ _ : (T_setᶜ : Set ({v, w}ᶜ : Set V)),
        (U → ZMod m) × ((Uᶜ : Set V) → ZMod m) → ZMod m := fun b p ↦ p.2 ⟨b.1.1, b.2⟩
    have hZ₁_ind : iIndepFun Z₁ (P_U.prod Q_out) := by
      have hm : iIndepFun (fun (u : T_set) (y : U → ZMod m) ↦ y (embT u).1)
          ((P_U.prod Q_out).map Prod.fst) := by
        rw [map_fst_prod]; exact hiInd_U.precomp embT.injective
      exact (iIndepFun_map_iff measurable_fst fun u ↦ measurable_pi_apply (embT u).1).mp hm
    have hZ₂_ind : iIndepFun Z₂ (P_U.prod Q_out) := by
      have hm : iIndepFun (fun (b : (T_setᶜ : Set ({v, w}ᶜ : Set V)))
          (z : (Uᶜ : Set V) → ZMod m) ↦ z (embC b)) ((P_U.prod Q_out).map Prod.snd) := by
        rw [map_snd_prod]; exact (iIndepFun_pi fun _ ↦ aemeasurable_id).precomp embC.injective
      exact (iIndepFun_map_iff measurable_snd fun b ↦ measurable_pi_apply (embC b)).mp hm
    have hZ₁₂_ind : IndepFun (fun p u ↦ Z₁ u p) (fun p b ↦ Z₂ b p) (P_U.prod Q_out) := by
      have hp := (indepFun_prod (μ := P_U) (ν := Q_out) measurable_id measurable_id).comp
        (φ := fun (y : U → ZMod m) (u : T_set) ↦ y ⟨u.1.1, u.2⟩)
        (ψ := fun (z : (Uᶜ : Set V) → ZMod m) (b : (T_setᶜ : Set ({v, w}ᶜ : Set V))) ↦
          z ⟨b.1.1, b.2⟩)
        Measurable.of_discrete Measurable.of_discrete
      exact hp
    exact iIndepFun_of_compl_cases T_set (fun _ ↦ Measurable.of_discrete)
      (fun _ ↦ Measurable.of_discrete) hZ₁_ind hZ₂_ind hZ₁₂_ind
      (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ ↦ id) (fun _ ↦ measurable_id)
      (fun u p ↦ combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ ZMod m) p u.2)
      (fun b p ↦ combineSubgraphConfig_of_notMem (𝒳 := fun _ ↦ ZMod m) p b.2)

/-- **Remark 8.3 (`arXiv:2106.07523v1`, lines 1972–1978, binary clamping `do(X_w = x_w)`)**: when
`w ∈ G.parentSet (G.vertexClosure v)` and `w ∉ G.vertexClosure v` in a finite ADMG `G`, for every
clamped value `x_w : Bool`, there exists `P` in `InMarginalModel (G.fixSet {w})` (and hence in
`InMarginalModel G`) under which `X_v = x_w` and `X_w = x_w` with probability `1` while all
remaining observed variables `(X_u)_{u ∉ {v, w}}` are mutually independent `fairCoinBit` random
variables. -/
theorem exists_inMarginalModel_fixSet_dirac_bool {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hw : w ∈ G.parentSet (G.vertexClosure v))
    (hw_not : w ∉ G.vertexClosure v) (x_w : Bool) :
    ∃ P : Measure (V → Bool),
      InMarginalModel (G.fixSet {w}) P ∧
      InMarginalModel G P ∧
      P {x | x v = x_w ∧ x w = x_w} = 1 ∧
      (∀ u, u ≠ v → u ≠ w → P.map (fun x ↦ x u) = fairCoinBit) ∧
      iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : V → Bool) ↦ x u.1) P := by
  let a₀ : ZMod 2 := zmod2EquivBool'.symm x_w
  obtain ⟨P₂, hM₂, hpair₂, hmarg₂, -, hiInd₂⟩ :=
    exists_inMarginalModel_fixSet_zmod_of_mem_parentSet_notMem hG 2 hw hw_not (Measure.dirac a₀)
  let Ψ : (V → ZMod 2) → (V → Bool) := fun x u ↦ zmod2EquivBool' (x u)
  have hΨ : Measurable Ψ := Measurable.of_discrete
  have hfix_admg : (G.fixSet {w}).IsADMG := hG.anti (G.fixSet_le {w})
  have hM_bool : InMarginalModel (G.fixSet {w}) (P₂.map Ψ) := by
    rcases inMarginalModel_iff_exists_mechanism.mp hM₂ with
      ⟨_, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ, mℋ, E, H, f, hf, hIndep, hE, hH, hP_eq⟩
    let f' : ∀ z : V, (∀ a : (G.fixSet {w}).dir.inNeighborSet z, Bool) →
        (∀ e' : {e' : (G.fixSet {w}).bidir.edgeSet // z ∈ e'.1}, ℋ e'.1) → ℰ z → Bool :=
      fun z pa lat ε ↦ zmod2EquivBool' (f z (fun a ↦ zmod2EquivBool'.symm (pa a)) lat ε)
    have hf' : ∀ z : V, Measurable (fun p : (∀ a : (G.fixSet {w}).dir.inNeighborSet z, Bool) ×
        (∀ e' : {e' : (G.fixSet {w}).bidir.edgeSet // z ∈ e'.1}, ℋ e'.1) × ℰ z ↦
        f' z p.1 p.2.1 p.2.2) := fun z ↦
      zmod2EquivBool'.measurable.comp <| (hf z).comp <|
        (measurable_pi_iff.mpr fun a ↦
          zmod2EquivBool'.symm.measurable.comp
            ((measurable_pi_apply a).comp measurable_fst)).prodMk measurable_snd
    have heval : ∀ ω : Ω, evalLatent hfix_admg f' (fun z ↦ E z ω) (fun e' ↦ H e' ω) =
        Ψ (evalLatent (𝒳 := fun _ ↦ ZMod 2) hfix_admg f (fun z ↦ E z ω) (fun e' ↦ H e' ω)) :=
      fun ω ↦ by
        symm; refine eq_evalLatent_of_forall_eq hfix_admg fun z ↦ ?_
        dsimp only [Ψ, f']
        have hstep :=
          evalLatent_apply (𝒳 := fun _ ↦ ZMod 2) hfix_admg f (fun z ↦ E z ω) (fun e' ↦ H e' ω) z
        simp [← hstep]
    have hmap : P₀.map (fun ω ↦ evalLatent hfix_admg f' (fun z ↦ E z ω) (fun e' ↦ H e' ω)) =
        P₂.map Ψ := by
      rw [show (fun ω ↦ evalLatent hfix_admg f' (fun z ↦ E z ω) (fun e' ↦ H e' ω)) =
        Ψ ∘ (fun ω ↦ evalLatent (𝒳 := fun _ ↦ ZMod 2) hfix_admg f
          (fun z ↦ E z ω) (fun e' ↦ H e' ω)) from funext heval,
        ← Measure.map_map hΨ
          (measurable_evalLatent_comp (𝒳 := fun _ ↦ ZMod 2) hfix_admg hf hE hH),
        hP_eq hfix_admg]
    exact InMarginalModel.of_latent_model hfix_admg P₀ E H f' hf' hIndep hE hH hmap
  refine ⟨P₂.map Ψ, hM_bool, hM_bool.mono (G.fixSet_le {w}) hG, ?_, ?_, ?_⟩
  · have hpair_bool : (P₂.map Ψ).map (fun x : V → Bool ↦ (x v, x w)) =
        Measure.dirac (x_w, x_w) := by
      rw [Measure.map_map Measurable.of_discrete hΨ,
        show ((fun x : V → Bool ↦ (x v, x w)) ∘ Ψ) =
          Prod.map zmod2EquivBool' zmod2EquivBool' ∘ (fun x : V → ZMod 2 ↦ (x v, x w)) from rfl,
        ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hpair₂,
        map_dirac_eq (fun a : ZMod 2 ↦ (a, a)) Measurable.of_discrete a₀,
        map_dirac_eq (Prod.map zmod2EquivBool' zmod2EquivBool') Measurable.of_discrete (a₀, a₀)]
      simp [a₀]
    have hset : {x : V → Bool | x v = x_w ∧ x w = x_w} =
        (fun x : V → Bool ↦ (x v, x w)) ⁻¹' {(x_w, x_w)} := by ext x; simp
    rw [hset, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpair_bool,
      Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  · intro u huv huw
    rw [Measure.map_map Measurable.of_discrete hΨ,
      show ((fun x : V → Bool ↦ x u) ∘ Ψ) = zmod2EquivBool' ∘ (fun x : V → ZMod 2 ↦ x u) from rfl,
      ← Measure.map_map zmod2EquivBool'.measurable Measurable.of_discrete, hmarg₂ u huv huw,
      map_zmod2EquivBool'_unifZMod]
  · rw [iIndepFun_map_iff hΨ fun _ ↦ Measurable.of_discrete]
    exact hiInd₂.comp (fun _ ↦ zmod2EquivBool') (fun _ ↦ zmod2EquivBool'.measurable)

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

/-- **Proposition 6.2 (``, `ZMod m` and `Remark 6.5`)**: if `w ∈ G.parentSet
(G.vertexClosure v)` in a finite ADMG `G`, then `G` realizes equal mutually independent `unifZMod m`
random variables at `(v, w)` for every `[NeZero m]`. -/
theorem realizesEqualIndep_zmod_of_mem_parentSet_vertexClosure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) (m : ℕ) [NeZero m] {v w : V}
    (hw : w ∈ G.parentSet (G.vertexClosure v)) :
    RealizesEqualIndep G (ZMod m) (unifZMod m) v w := by
  have hvw : v ≠ w :=
    (hG.isAcyclic_dir.ne_of_transGen (G.transGen_of_mem_parentSet_vertexClosure hw)).symm
  by_cases hw_mem : w ∈ G.vertexClosure v
  · refine realizesEqualIndep_zmod_of_isBidirectedConnected_closure hG m hvw ?_
    rw [closure_pair_eq_vertexClosure_of_mem hw_mem]
    exact G.isBidirectedConnected_vertexClosure v
  · obtain ⟨P, hM, hpair, hmarg, hInd, hiInd⟩ :=
      exists_inMarginalModel_fixSet_zmod_of_mem_parentSet_notMem hG m hw hw_mem (unifZMod m)
    exact (realizesEqualIndep_iff.mpr ⟨P, hM, hpair, hmarg, hInd, hiInd⟩).mono (G.fixSet_le {w}) hG

/-- **Proposition 6.2 (`` and `Remark 6.5`, arbitrary finite `k`-state space)**: if
`w ∈ G.parentSet (G.vertexClosure v)` in a finite ADMG `G`, then for any finite nonempty discrete
measurable space `α`, `G` realizes equal mutually independent `uniformFintypeMeasure α` random
variables at `(v, w)`. -/
theorem realizesEqualIndep_fintype_of_mem_parentSet_vertexClosure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) (α : Type w) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {v w : V}
    (hw : w ∈ G.parentSet (G.vertexClosure v)) :
    RealizesEqualIndep G α (uniformFintypeMeasure α) v w := by
  let _ : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  let e : ZMod (Fintype.card α) ≃ᵐ α :=
    { toEquiv := ((Fintype.equivFin α).trans (ZMod.finEquiv (Fintype.card α)).toEquiv).symm
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  exact realizesEqualIndep_map_mod0_type0
    { toFun := e, invFun := e.symm, measurable_toFun := e.measurable,
      measurable_invFun := e.symm.measurable,
      map_toFun := by rw [uniformFintypeMeasure_def]; rfl,
      map_invFun := by
        rw [uniformFintypeMeasure_def]; dsimp only
        rw [Measure.map_map e.symm.measurable Measurable.of_discrete]
        change (unifZMod (Fintype.card α)).map (e.symm ∘ e) = unifZMod (Fintype.card α)
        simp,
      left_inv_ae := Filter.Eventually.of_forall fun _ ↦ by simp,
      right_inv_ae := Filter.Eventually.of_forall fun _ ↦ by simp }
    (realizesEqualIndep_zmod_of_mem_parentSet_vertexClosure hG (Fintype.card α) hw)

/-- **Proposition 6.2 (``, `Bool` formulation)**: if `w ∈ G.parentSet
(G.vertexClosure v)` in a finite ADMG `G`, then `G` realizes equal mutually independent
`fairCoinBit` random variables at `(v, w)`. -/
theorem realizesEqualIndep_bool_of_mem_parentSet_vertexClosure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hw : w ∈ G.parentSet (G.vertexClosure v)) :
    RealizesEqualIndep G Bool fairCoinBit v w :=
  map_zmod2EquivBool'_unifZMod ▸
    (realizesEqualIndep_zmod_of_mem_parentSet_vertexClosure hG 2 hw).map_equiv zmod2EquivBool'

end Papers.arxiv_2106_07523
