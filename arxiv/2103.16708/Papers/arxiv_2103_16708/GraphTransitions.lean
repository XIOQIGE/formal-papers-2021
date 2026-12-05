module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16708.Transitions

/-!
# Graph Monotonicity and One-Step Edge-Link and Neighborhood Conditional Bounds

Provides trajectory monotonicity of the preferential attachment multigraph `paGraph`, vertex
neighborhood cardinality `paNeighborCard`, and bootstrap edge count `bpEdgeCount` on
`IsValidPATraj`, together with one-step transition and conditional expectation lower bounds for
single-pair edge insertion, disjoint-set edge insertion, and neighborhood growth.

## Main declarations

- `Papers.arxiv_2103_16708.IsValidPATraj.paGraph_isLink_step`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paGraph_isLink_mono`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paGraph_adj_mono`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paNeighborCard_mono`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paNeighborCard_step_bound`,
  `Papers.arxiv_2103_16708.IsValidPATraj.bpEdgeCount_paGraph_mono`: monotonicity on valid
  trajectories.
- `Papers.arxiv_2103_16708.paStepMeasure_isLink_singleton_ge`,
  `Papers.arxiv_2103_16708.condExp_paGraph_isLink_singleton_ge`,
  `Papers.arxiv_2103_16708.paStepMeasure_isLink_disjoint_ge`,
  `Papers.arxiv_2103_16708.condExp_paGraph_isLink_disjoint_ge`: one-step edge-link conditional
  lower bounds.
- `Papers.arxiv_2103_16708.paStepMeasure_neighborCard_inc_ge`,
  `Papers.arxiv_2103_16708.condExp_paNeighborCard_inc_ge`: one-step neighborhood growth
  conditional lower bounds.

## Source correspondence

- `bootstrap.tex` (Lemma 3.4, Lemma 3.5):
  `paStepMeasure_isLink_singleton_ge`, `condExp_paGraph_isLink_singleton_ge`,
  `paStepMeasure_isLink_disjoint_ge`, `condExp_paGraph_isLink_disjoint_ge`.
- `bootstrap.tex` (Lemma 3.6):
  `paStepMeasure_neighborCard_inc_ge`, `condExp_paNeighborCard_inc_ge`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 1. Monotonicity of `paGraph`, `paNeighborCard`, and `bpEdgeCount` on `IsValidPATraj` -/

private lemma paState_isLink_step {n : ℕ} {s : PAState n} {s' : PAState (n + 1)}
    (hstep : (∃ u, s' = s.vertexStep u) ∨ (∃ u₁ u₂, s' = s.edgeStep u₁ u₂))
    {e x y : ℕ} (hlink : s.toGraph.IsLink e x y) :
    s'.toGraph.IsLink e x y := by
  rw [PAState.toGraph_isLink] at hlink ⊢
  rcases hlink with ⟨he, he1, hxy⟩
  have he' : e - 1 < n + 1 + 1 := Nat.lt_succ_of_lt he
  refine ⟨he', he1, ?_⟩
  have hcast : (⟨e - 1, he'⟩ : Fin (n + 2)) = (⟨e - 1, he⟩ : Fin (n + 1)).castSucc := rfl
  have hedges : s'.edges ⟨e - 1, he'⟩ =
      ((s.edges ⟨e - 1, he⟩).1.castSucc, (s.edges ⟨e - 1, he⟩).2.castSucc) := by
    rw [hcast]
    rcases hstep with ⟨u, rfl⟩ | ⟨u₁, u₂, rfl⟩
    · exact PAState.vertexStep_edges_castSucc s u ⟨e - 1, he⟩
    · exact PAState.edgeStep_edges_castSucc s u₁ u₂ ⟨e - 1, he⟩
  rw [hedges]
  simpa only [Fin.val_castSucc] using hxy

private lemma paState_adj_step {n : ℕ} {s : PAState n} {s' : PAState (n + 1)}
    (hstep : (∃ u, s' = s.vertexStep u) ∨ (∃ u₁ u₂, s' = s.edgeStep u₁ u₂))
    {x y : ℕ} (hadj : s.toGraph.Adj x y) :
    s'.toGraph.Adj x y := by
  obtain ⟨e, he⟩ := hadj
  exact ⟨e, paState_isLink_step hstep he⟩

private def paStateNeighborCard {n : ℕ} (s : PAState n) (v : ℕ) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ s.toGraph.Adj v u)
    (Classical.decPred _) (Finset.Icc 1 s.vertexCount))

private lemma paStateNeighborCard_def {n : ℕ} (s : PAState n) (v : ℕ) :
    paStateNeighborCard s v =
      @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ s.toGraph.Adj v u)
        (Classical.decPred _) (Finset.Icc 1 s.vertexCount)) :=
  rfl

private lemma paStateNeighborCard_le {n : ℕ} (s : PAState n) (v : ℕ) :
    paStateNeighborCard s v ≤ n + 1 := by
  classical
  rw [paStateNeighborCard_def]
  exact (@Finset.card_filter_le ℕ (Finset.Icc 1 s.vertexCount) (fun u ↦ s.toGraph.Adj v u)
    (Classical.decPred _)).trans
    ((Nat.card_Icc 1 s.vertexCount).symm ▸ (by simpa using s.vertexCount_le))

private lemma paNeighborCard_eq_paStateNeighborCard (t v : ℕ) (ω : PAOmega) :
    paNeighborCard t v ω = paStateNeighborCard (ω (t - 1)) v := by
  rw [paNeighborCard_def, paStateNeighborCard_def]
  refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
  simp only [Finset.mem_filter, paGraph_def]

lemma IsValidPATraj.paGraph_isLink_step {ω : PAOmega} (hω : IsValidPATraj ω)
    {t e x y : ℕ} (ht : 1 ≤ t) (h : (paGraph t ω).IsLink e x y) :
    (paGraph (t + 1) ω).IsLink e x y := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hsub2 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
  rw [paGraph_def] at h ⊢
  have h' : (ω n).toGraph.IsLink e x y := by cases hsub1; exact h
  have hstep : (∃ u, ω (n + 1) = (ω n).vertexStep u) ∨
      (∃ u₁ u₂, ω (n + 1) = (ω n).edgeStep u₁ u₂) := by
    rcases ((isValidPATraj_iff ω).mp hω).2 n with ⟨u, _, hu⟩ | ⟨u₁, _, u₂, _, hu⟩
    · exact Or.inl ⟨u, hu⟩
    · exact Or.inr ⟨u₁, u₂, hu⟩
  have hnext := paState_isLink_step hstep h'
  cases hsub2
  exact hnext

lemma IsValidPATraj.paGraph_isLink_mono {ω : PAOmega} (hω : IsValidPATraj ω)
    {t₁ t₂ e x y : ℕ} (ht₁ : 1 ≤ t₁) (h : t₁ ≤ t₂) (hlink : (paGraph t₁ ω).IsLink e x y) :
    (paGraph t₂ ω).IsLink e x y := by
  induction t₂, h using Nat.le_induction with
  | base => exact hlink
  | succ k hk ih => exact hω.paGraph_isLink_step (ht₁.trans hk) ih

lemma IsValidPATraj.paGraph_adj_mono {ω : PAOmega} (hω : IsValidPATraj ω)
    {t₁ t₂ x y : ℕ} (ht₁ : 1 ≤ t₁) (h : t₁ ≤ t₂) (hadj : (paGraph t₁ ω).Adj x y) :
    (paGraph t₂ ω).Adj x y := by
  obtain ⟨e, he⟩ := hadj
  exact ⟨e, hω.paGraph_isLink_mono ht₁ h he⟩

lemma IsValidPATraj.paNeighborCard_mono {ω : PAOmega} (hω : IsValidPATraj ω)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h : t₁ ≤ t₂) (v : ℕ) :
    paNeighborCard t₁ v ω ≤ paNeighborCard t₂ v ω := by
  rw [paNeighborCard_def, paNeighborCard_def]
  have hvc : paVertexCount t₁ ω ≤ paVertexCount t₂ ω := hω.paVertexCount_mono ht₁ h
  rw [paVertexCount_def, paVertexCount_def] at hvc
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
  exact ⟨⟨hu.1.1, hu.1.2.trans hvc⟩, hω.paGraph_adj_mono ht₁ h hu.2⟩

lemma IsValidPATraj.paNeighborCard_step_bound {ω : PAOmega} (hω : IsValidPATraj ω)
    {t : ℕ} (ht : 1 ≤ t) (v : ℕ) :
    paNeighborCard t v ω ≤ paNeighborCard (t + 1) v ω ∧
      paNeighborCard (t + 1) v ω - paNeighborCard t v ω ≤ 1 := by
  refine ⟨hω.paNeighborCard_mono ht (Nat.le_succ t) v, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hstep : (∃ u, ω (n + 1) = (ω n).vertexStep u) ∨
      (∃ u₁ u₂, ω (n + 1) = (ω n).edgeStep u₁ u₂) := by
    rcases ((isValidPATraj_iff ω).mp hω).2 n with ⟨u, _, hu⟩ | ⟨u₁, _, u₂, _, hu⟩
    · exact Or.inl ⟨u, hu⟩
    · exact Or.inr ⟨u₁, u₂, hu⟩
  let a : ℕ := ((ω (n + 1)).edges (Fin.last (n + 1))).1.1 + 1
  let b : ℕ := ((ω (n + 1)).edges (Fin.last (n + 1))).2.1 + 1
  let w : ℕ := if v = a then b else a
  rw [paNeighborCard_eq_paStateNeighborCard, paNeighborCard_eq_paStateNeighborCard]
  have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hsub2 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
  rw [show paStateNeighborCard (ω (n + 1 - 1)) v = paStateNeighborCard (ω n) v by
        cases hsub1; rfl,
      show paStateNeighborCard (ω (n + 1 + 1 - 1)) v = paStateNeighborCard (ω (n + 1)) v by
        cases hsub2; rfl]
  rw [paStateNeighborCard_def, paStateNeighborCard_def]
  have hsub :
      @Finset.filter ℕ (fun u ↦ (ω (n + 1)).toGraph.Adj v u) (Classical.decPred _)
        (Finset.Icc 1 (ω (n + 1)).vertexCount) ⊆
      insert w (@Finset.filter ℕ (fun u ↦ (ω n).toGraph.Adj v u) (Classical.decPred _)
        (Finset.Icc 1 (ω n).vertexCount)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hu ⊢
    obtain ⟨_, e, he⟩ := hu
    rw [PAState.toGraph_isLink] at he
    rcases he with ⟨hlt, he1, hxy⟩
    by_cases hlt0 : e - 1 < n + 1
    · right
      have hcast : (⟨e - 1, hlt⟩ : Fin (n + 2)) = (⟨e - 1, hlt0⟩ : Fin (n + 1)).castSucc := rfl
      have hedges : (ω (n + 1)).edges ⟨e - 1, hlt⟩ =
          (((ω n).edges ⟨e - 1, hlt0⟩).1.castSucc,
           ((ω n).edges ⟨e - 1, hlt0⟩).2.castSucc) := by
        rw [hcast]
        rcases hstep with ⟨u₀, hu₀⟩ | ⟨u₁, u₂, hu₀⟩
        · rw [hu₀]; exact PAState.vertexStep_edges_castSucc (ω n) u₀ ⟨e - 1, hlt0⟩
        · rw [hu₀]; exact PAState.edgeStep_edges_castSucc (ω n) u₁ u₂ ⟨e - 1, hlt0⟩
      rw [hedges, Fin.val_castSucc, Fin.val_castSucc] at hxy
      have hlink0 : (ω n).toGraph.IsLink e v u := by
        rw [PAState.toGraph_isLink]
        exact ⟨hlt0, he1, hxy⟩
      have hu_mem : u ∈ (ω n).toGraph.vertexSet := hlink0.right_mem
      rw [PAState.toGraph_vertexSet, Set.mem_ofPred_eq] at hu_mem
      exact ⟨hu_mem, ⟨e, hlink0⟩⟩
    · left
      have heq_last : (⟨e - 1, hlt⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
        ext; change e - 1 = n + 1; omega
      rw [heq_last] at hxy
      rcases hxy with ⟨hva, rfl⟩ | ⟨hvb, rfl⟩
      · have hva' : v = a := hva
        change b = if v = a then b else a
        exact (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hva')).symm
      · by_cases hva : v = a
        · have hab : b = a := hvb.symm.trans hva
          change a = if v = a then b else a
          rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hva)]
          exact hab.symm
        · change a = if v = a then b else a
          exact (ite_eq_right_iff.mpr fun hp ↦ False.elim (hva hp)).symm
  have hcard :
      #(@Finset.filter ℕ (fun u ↦ (ω (n + 1)).toGraph.Adj v u) (Classical.decPred _)
        (Finset.Icc 1 (ω (n + 1)).vertexCount)) ≤
      #(@Finset.filter ℕ (fun u ↦ (ω n).toGraph.Adj v u) (Classical.decPred _)
        (Finset.Icc 1 (ω n).vertexCount)) + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

lemma IsValidPATraj.bpEdgeCount_paGraph_mono {ω : PAOmega} (hω : IsValidPATraj ω)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h : t₁ ≤ t₂) {J₁ J₂ : Finset ℕ} (hJ : J₁ ⊆ J₂) (v : ℕ) :
    bpEdgeCount (paGraph t₁ ω) (Finset.Icc 1 t₁) J₁ v ≤
      bpEdgeCount (paGraph t₂ ω) (Finset.Icc 1 t₂) J₂ v := by
  classical
  rw [bpEdgeCount_eq_card_filter, bpEdgeCount_eq_card_filter]
  refine Finset.card_le_card fun e he ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at he ⊢
  obtain ⟨⟨he1, het₁⟩, u, hu, hlink⟩ := he
  exact ⟨⟨he1, het₁.trans h⟩, u, hJ hu, hω.paGraph_isLink_mono ht₁ h hlink⟩

/-! ### 2. One-step edge-link conditional lower bounds -/

private lemma edgeStep_isLink_last {n : ℕ} (s : PAState n) {u₁ u₂ : Fin (n + 1)}
    (hu₁ : u₁ ≤ s.lastVert) (hu₂ : u₂ ≤ s.lastVert) :
    (s.edgeStep u₁ u₂).toGraph.IsLink (n + 2) (u₁.1 + 1) (u₂.1 + 1) := by
  rw [PAState.toGraph_isLink]
  have hlt : n + 2 - 1 < n + 1 + 1 := by omega
  refine ⟨hlt, by omega, Or.inl ?_⟩
  have hlast : (⟨n + 2 - 1, hlt⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
    ext; change n + 2 - 1 = n + 1; omega
  rw [hlast, PAState.edgeStep_edges_last]
  simp only [Fin.val_castSucc, min_eq_left hu₁, min_eq_left hu₂, and_self]

private lemma paDegree_succ {n i : ℕ} (ω : PAOmega) (hi1 : 1 ≤ i)
    (hiV : i ≤ (ω n).vertexCount) :
    ∃ hlt : i - 1 < n + 1, paDegree (n + 1) i ω = (ω n).degFin ⟨i - 1, hlt⟩ := by
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hlt : i - 1 < n + 1 := by
    have := (ω n).vertexCount_le
    omega
  refine ⟨hlt, ?_⟩
  obtain ⟨hlt0, hd0⟩ := paDegree_eq_degFin (t := n + 1) ω hi1
    (by rw [paVertexCount_def, hsub]; exact hiV)
  rw [hd0]
  cases hsub
  rfl

/-- One-step lower bound on the probability that edge `n + 2` links `j + 1` and `vStar + 1`. -/
theorem paStepMeasure_isLink_singleton_ge (f : ℝ → ℝ) (n : ℕ) (s : PAState n)
    {j vStar : Fin (n + 1)} (hj : j ≤ s.lastVert) (hv : vStar ≤ s.lastVert) :
    (1 - paStepProb f n) *
        ((s.degFin j : ℝ) * (s.degFin vStar : ℝ) / (4 * ((n : ℝ) + 1) ^ 2)) ≤
      ∫ s', (@ite ℝ (s'.toGraph.IsLink (n + 2) (j.1 + 1) (vStar.1 + 1))
          (Classical.propDecidable _) 1 0)
        ∂(paStepMeasure f n s) := by
  classical
  let Ψ : PAState (n + 1) → ℝ := fun s' ↦
    if s'.toGraph.IsLink (n + 2) (j.1 + 1) (vStar.1 + 1) then 1 else 0
  change (1 - paStepProb f n) *
      ((s.degFin j : ℝ) * (s.degFin vStar : ℝ) / (4 * ((n : ℝ) + 1) ^ 2)) ≤
    ∫ s', Ψ s' ∂(paStepMeasure f n s)
  rw [integral_paStepMeasure]
  have hΨ_nn : ∀ s', 0 ≤ Ψ s' := fun s' ↦ by
    change 0 ≤ if s'.toGraph.IsLink (n + 2) (j.1 + 1) (vStar.1 + 1) then (1 : ℝ) else 0
    split_ifs <;> positivity
  have hv_nn : 0 ≤ paStepProb f n *
      ∑ u : Fin (n + 1), ((s.degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.vertexStep u) := by
    refine mul_nonneg (paStepProb_nonneg f n) (Finset.sum_nonneg fun u _ ↦ ?_)
    exact mul_nonneg (by positivity) (hΨ_nn _)
  have he_term_nn : ∀ u₁ u₂ : Fin (n + 1),
      0 ≤ ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
        ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.edgeStep u₁ u₂) := by
    intro u₁ u₂
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hΨ_nn _)
  have hsingle : ((s.degFin j : ℝ) / (2 * ((n : ℝ) + 1))) *
      ((s.degFin vStar : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.edgeStep j vStar) ≤
      ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
        ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.edgeStep u₁ u₂) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun u₁ ↦ ∑ u₂ : Fin (n + 1),
      ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
        ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.edgeStep u₁ u₂))
      (fun u₁ _ ↦ Finset.sum_nonneg fun u₂ _ ↦ he_term_nn u₁ u₂) (Finset.mem_univ j))
    exact Finset.single_le_sum (fun u₂ _ ↦ he_term_nn j u₂) (Finset.mem_univ vStar)
  have hΨ_one : Ψ (s.edgeStep j vStar) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (edgeStep_isLink_last s hj hv))
  have hbound : (s.degFin j : ℝ) * (s.degFin vStar : ℝ) / (4 * ((n : ℝ) + 1) ^ 2) ≤
      ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
        ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.edgeStep u₁ u₂) := by
    refine le_trans ?_ hsingle
    rw [hΨ_one, mul_one]
    have hnz : (n : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((s.degFin j : ℝ) / (2 * ((n : ℝ) + 1))) *
        ((s.degFin vStar : ℝ) / (2 * ((n : ℝ) + 1))) =
        (s.degFin j : ℝ) * (s.degFin vStar : ℝ) / (4 * ((n : ℝ) + 1) ^ 2) := by
      field_simp [hnz]
      ring
    exact hmul.symm.le
  have hprob_nn : 0 ≤ 1 - paStepProb f n := sub_nonneg.mpr (paStepProb_le_one f n)
  exact le_add_of_nonneg_of_le hv_nn (mul_le_mul_of_nonneg_left hbound hprob_nn)

/-- Conditional expectation lower bound for adding an edge between two `ℱ_s`-measurable vertices
at step `s → s + 1`. -/
theorem condExp_paGraph_isLink_singleton_ge (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (j vStar : PAOmega → ℕ)
    (hj_meas : Measurable[paFiltration (s - 1)] j)
    (hv_meas : Measurable[paFiltration (s - 1)] vStar)
    (hj_bnd : ∀ ω, 1 ≤ j ω ∧ j ω ≤ paVertexCount s ω)
    (hv_bnd : ∀ ω, 1 ≤ vStar ω ∧ vStar ω ≤ paVertexCount s ω) :
    (fun ω ↦ (1 - paStepProb f (s - 1)) *
        ((paDegree s (j ω) ω : ℝ) * (paDegree s (vStar ω) ω : ℝ) / (4 * (s : ℝ) ^ 2))) ≤ᵐ[paLaw f]
      (paLaw f)[fun ω ↦
        @ite ℝ ((paGraph (s + 1) ω).IsLink (s + 1) (j ω) (vStar ω))
          (Classical.propDecidable _) 1 0 |
        paFiltration (s - 1)] := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub] at hj_meas hv_meas ⊢
  let Φ : PAOmega → PAState (n + 1) → ℝ := fun ω s' ↦
    if s'.toGraph.IsLink (n + 2) (j ω) (vStar ω) then 1 else 0
  have hΦ_meas : ∀ s', Measurable[paFiltration n] (fun ω ↦ Φ ω s') := fun s' ↦
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦
      if s'.toGraph.IsLink (n + 2) p.1 p.2 then (1 : ℝ) else 0)).comp
      (hj_meas.prodMk hv_meas)
  have hΦ_int : ∀ s', Integrable (fun ω ↦ Φ ω s') (paLaw f) := fun s' ↦ by
    refine Integrable.of_bound ((hΦ_meas s').mono (paFiltration.le n) le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change |if s'.toGraph.IsLink (n + 2) (j ω) (vStar ω) then (1 : ℝ) else 0| ≤ 1
    split_ifs <;> norm_num
  have hcond := condExp_paLaw_step_hist f n Φ hΦ_meas hΦ_int
  have hfn_eq : (fun ω ↦
      if (paGraph (n + 1 + 1) ω).IsLink (n + 1 + 1) (j ω) (vStar ω) then (1 : ℝ) else 0) =
      fun ω ↦ Φ ω (ω (n + 1)) := by
    ext ω
    have hsub2 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
    rw [paGraph_def]
    cases hsub2
    rfl
  rw [hfn_eq]
  filter_upwards [hcond] with ω hω
  rw [hω]
  obtain ⟨hj1, hjV⟩ := hj_bnd ω
  obtain ⟨hv1, hvV⟩ := hv_bnd ω
  rw [paVertexCount_def, hsub] at hjV hvV
  obtain ⟨hj_lt, hdj⟩ := paDegree_succ ω hj1 hjV
  obtain ⟨hv_lt, hdv⟩ := paDegree_succ ω hv1 hvV
  let jFin : Fin (n + 1) := ⟨j ω - 1, hj_lt⟩
  let vFin : Fin (n + 1) := ⟨vStar ω - 1, hv_lt⟩
  have hj_last : jFin ≤ (ω n).lastVert := by
    rw [PAState.vertexCount_def] at hjV
    change j ω - 1 ≤ (ω n).lastVert.1
    omega
  have hv_last : vFin ≤ (ω n).lastVert := by
    rw [PAState.vertexCount_def] at hvV
    change vStar ω - 1 ≤ (ω n).lastVert.1
    omega
  have hstep := paStepMeasure_isLink_singleton_ge f n (ω n) hj_last hv_last
  have hj_val : jFin.1 + 1 = j ω := Nat.sub_add_cancel hj1
  have hv_val : vFin.1 + 1 = vStar ω := Nat.sub_add_cancel hv1
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hj_val, hv_val] at hstep
  rw [hdj, hdv, ← hcast]
  exact hstep

/-- One-step lower bound on the probability that edge `n + 2` joins two disjoint sets `A` and `B`
of active vertices. -/
theorem paStepMeasure_isLink_disjoint_ge (f : ℝ → ℝ) (n : ℕ) (s : PAState n)
    {A B : Finset ℕ} (hA : A ⊆ Finset.Icc 1 s.vertexCount)
    (hB : B ⊆ Finset.Icc 1 s.vertexCount) (hdisj : Disjoint A B) :
    (1 - paStepProb f n) *
        ((∑ a ∈ A, if h1 : a - 1 < n + 1 then (s.degFin ⟨a - 1, h1⟩ : ℝ) else 0) *
         (∑ b ∈ B, if h2 : b - 1 < n + 1 then (s.degFin ⟨b - 1, h2⟩ : ℝ) else 0)) /
        (2 * ((n : ℝ) + 1) ^ 2) ≤
      ∫ s', (@ite ℝ (∃ a ∈ A, ∃ b ∈ B, s'.toGraph.IsLink (n + 2) a b)
          (@Finset.decidableExistsAndFinsetCoe _ A _ fun _ ↦
            @Finset.decidableExistsAndFinsetCoe _ B _ fun _ ↦ Classical.propDecidable _)
          1 0)
        ∂(paStepMeasure f n s) := by
  classical
  let Ψ : PAState (n + 1) → ℝ := fun s' ↦
    if ∃ a ∈ A, ∃ b ∈ B, s'.toGraph.IsLink (n + 2) a b then 1 else 0
  change (1 - paStepProb f n) *
      ((∑ a ∈ A, if h1 : a - 1 < n + 1 then (s.degFin ⟨a - 1, h1⟩ : ℝ) else 0) *
       (∑ b ∈ B, if h2 : b - 1 < n + 1 then (s.degFin ⟨b - 1, h2⟩ : ℝ) else 0)) /
      (2 * ((n : ℝ) + 1) ^ 2) ≤
    ∫ s', Ψ s' ∂(paStepMeasure f n s)
  rw [integral_paStepMeasure]
  have hΨ_nn : ∀ s', 0 ≤ Ψ s' := fun s' ↦ by
    change 0 ≤ if ∃ a ∈ A, ∃ b ∈ B, s'.toGraph.IsLink (n + 2) a b then (1 : ℝ) else 0
    split_ifs <;> positivity
  have hv_nn : 0 ≤ paStepProb f n *
      ∑ u : Fin (n + 1), ((s.degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.vertexStep u) := by
    refine mul_nonneg (paStepProb_nonneg f n) (Finset.sum_nonneg fun u _ ↦ ?_)
    exact mul_nonneg (by positivity) (hΨ_nn _)
  let Afin : Finset (Fin (n + 1)) := Finset.univ.filter (fun u : Fin (n + 1) ↦ u.1 + 1 ∈ A)
  let Bfin : Finset (Fin (n + 1)) := Finset.univ.filter (fun u : Fin (n + 1) ↦ u.1 + 1 ∈ B)
  have hAfin_sum : ∑ u ∈ Afin, (s.degFin u : ℝ) =
      ∑ a ∈ A, if h1 : a - 1 < n + 1 then (s.degFin ⟨a - 1, h1⟩ : ℝ) else 0 := by
    refine Finset.sum_bij (fun u _ ↦ u.1 + 1) ?_ ?_ ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ heq
      ext; omega
    · intro a ha
      have ha_mem := Finset.mem_Icc.mp (hA ha)
      have hlt : a - 1 < n + 1 := by have := s.vertexCount_le; omega
      refine ⟨⟨a - 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [Nat.sub_add_cancel ha_mem.1] using ha
      · exact Nat.sub_add_cancel ha_mem.1
    · intro u hu
      have hlt : (u.1 + 1) - 1 < n + 1 := by simpa using u.2
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨u.1 + 1 - 1, hlt⟩ : Fin (n + 1)) = u := by ext; simp
      rw [hfin]
  have hBfin_sum : ∑ u ∈ Bfin, (s.degFin u : ℝ) =
      ∑ b ∈ B, if h2 : b - 1 < n + 1 then (s.degFin ⟨b - 1, h2⟩ : ℝ) else 0 := by
    refine Finset.sum_bij (fun u _ ↦ u.1 + 1) ?_ ?_ ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ heq
      ext; omega
    · intro b hb
      have hb_mem := Finset.mem_Icc.mp (hB hb)
      have hlt : b - 1 < n + 1 := by have := s.vertexCount_le; omega
      refine ⟨⟨b - 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [Nat.sub_add_cancel hb_mem.1] using hb
      · exact Nat.sub_add_cancel hb_mem.1
    · intro u hu
      have hlt : (u.1 + 1) - 1 < n + 1 := by simpa using u.2
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨u.1 + 1 - 1, hlt⟩ : Fin (n + 1)) = u := by ext; simp
      rw [hfin]
  have hAfin_last : ∀ u ∈ Afin, u ≤ s.lastVert := by
    intro u hu
    have hu_mem := Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hu).2)
    rw [PAState.vertexCount_def] at hu_mem
    change u.1 ≤ s.lastVert.1
    omega
  have hBfin_last : ∀ u ∈ Bfin, u ≤ s.lastVert := by
    intro u hu
    have hu_mem := Finset.mem_Icc.mp (hB (Finset.mem_filter.mp hu).2)
    rw [PAState.vertexCount_def] at hu_mem
    change u.1 ≤ s.lastVert.1
    omega
  have hdisj_fin : Disjoint Afin Bfin := by
    rw [Finset.disjoint_left]
    intro u huA huB
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp huA).2 (Finset.mem_filter.mp huB).2
  have hdisj_prod : Disjoint (Afin ×ˢ Bfin) (Bfin ×ˢ Afin) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hdisj_fin hp1.1 hp2.1
  let w : Fin (n + 1) → Fin (n + 1) → ℝ := fun u₁ u₂ ↦
    ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) * ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1)))
  have hw_nn : ∀ u₁ u₂, 0 ≤ w u₁ u₂ := fun u₁ u₂ ↦ by positivity
  have hΨ_AB : ∀ p ∈ Afin ×ˢ Bfin, Ψ (s.edgeStep p.1 p.2) = 1 := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨p.1.1 + 1, (Finset.mem_filter.mp hp.1).2,
      p.2.1 + 1, (Finset.mem_filter.mp hp.2).2,
      edgeStep_isLink_last s (hAfin_last p.1 hp.1) (hBfin_last p.2 hp.2)⟩)
  have hΨ_BA : ∀ p ∈ Bfin ×ˢ Afin, Ψ (s.edgeStep p.1 p.2) = 1 := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨p.2.1 + 1, (Finset.mem_filter.mp hp.2).2,
      p.1.1 + 1, (Finset.mem_filter.mp hp.1).2,
      (edgeStep_isLink_last s (hBfin_last p.1 hp.1) (hAfin_last p.2 hp.2)).symm⟩)
  have hprod_sum :
      (∑ p ∈ (Afin ×ˢ Bfin) ∪ (Bfin ×ˢ Afin), w p.1 p.2 * Ψ (s.edgeStep p.1 p.2)) ≤
      ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1), w u₁ u₂ * Ψ (s.edgeStep u₁ u₂) := by
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ ↦ mul_nonneg (hw_nn p.1 p.2) (hΨ_nn _)
  have hnz : (n : ℝ) + 1 ≠ 0 := by positivity
  have hAB_val : ∑ p ∈ Afin ×ˢ Bfin, w p.1 p.2 * Ψ (s.edgeStep p.1 p.2) =
      (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
        (4 * ((n : ℝ) + 1) ^ 2) := by
    calc ∑ p ∈ Afin ×ˢ Bfin, w p.1 p.2 * Ψ (s.edgeStep p.1 p.2)
        = ∑ p ∈ Afin ×ˢ Bfin, w p.1 p.2 := Finset.sum_congr rfl fun p hp ↦ by
            rw [hΨ_AB p hp, mul_one]
      _ = (∑ u₁ ∈ Afin, (s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
            (∑ u₂ ∈ Bfin, (s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) := by
          rw [Finset.sum_product']
          exact (Finset.sum_mul_sum Afin Bfin
            (fun u₁ ↦ (s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1)))
            (fun u₂ ↦ (s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1)))).symm
      _ = (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
            (4 * ((n : ℝ) + 1) ^ 2) := by
          rw [← Finset.sum_div, ← Finset.sum_div]
          field_simp [hnz]
          ring
  have hBA_val : ∑ p ∈ Bfin ×ˢ Afin, w p.1 p.2 * Ψ (s.edgeStep p.1 p.2) =
      (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
        (4 * ((n : ℝ) + 1) ^ 2) := by
    calc ∑ p ∈ Bfin ×ˢ Afin, w p.1 p.2 * Ψ (s.edgeStep p.1 p.2)
        = ∑ p ∈ Bfin ×ˢ Afin, w p.1 p.2 := Finset.sum_congr rfl fun p hp ↦ by
            rw [hΨ_BA p hp, mul_one]
      _ = (∑ u₁ ∈ Bfin, (s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
            (∑ u₂ ∈ Afin, (s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) := by
          rw [Finset.sum_product']
          exact (Finset.sum_mul_sum Bfin Afin
            (fun u₁ ↦ (s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1)))
            (fun u₂ ↦ (s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1)))).symm
      _ = (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
            (4 * ((n : ℝ) + 1) ^ 2) := by
          rw [← Finset.sum_div, ← Finset.sum_div]
          field_simp [hnz]
          ring
  have hsum_ge :
      (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
        (2 * ((n : ℝ) + 1) ^ 2) ≤
      ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1), w u₁ u₂ * Ψ (s.edgeStep u₁ u₂) := by
    refine le_trans ?_ hprod_sum
    rw [Finset.sum_union hdisj_prod, hAB_val, hBA_val]
    have halg : (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
          (4 * ((n : ℝ) + 1) ^ 2) +
        (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
          (4 * ((n : ℝ) + 1) ^ 2) =
        (∑ u ∈ Afin, (s.degFin u : ℝ)) * (∑ u ∈ Bfin, (s.degFin u : ℝ)) /
          (2 * ((n : ℝ) + 1) ^ 2) := by
      field_simp [hnz]
      ring
    exact halg.symm.le
  rw [hAfin_sum, hBfin_sum] at hsum_ge
  have hprob_nn : 0 ≤ 1 - paStepProb f n := sub_nonneg.mpr (paStepProb_le_one f n)
  have hmul_le := mul_le_mul_of_nonneg_left hsum_ge hprob_nn
  rw [← mul_div_assoc] at hmul_le
  exact le_add_of_nonneg_of_le hv_nn hmul_le

/-- Conditional expectation lower bound for adding an edge between two `ℱ_s`-measurable disjoint
vertex sets `A` and `B` at step `s → s + 1`. -/
theorem condExp_paGraph_isLink_disjoint_ge (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (A B : PAOmega → Finset ℕ)
    (hA_meas : ∀ i ∈ Finset.Icc 1 s, MeasurableSet[paFiltration (s - 1)] {ω | i ∈ A ω})
    (hB_meas : ∀ i ∈ Finset.Icc 1 s, MeasurableSet[paFiltration (s - 1)] {ω | i ∈ B ω})
    (hA_sub : ∀ ω, A ω ⊆ Finset.Icc 1 (paVertexCount s ω))
    (hB_sub : ∀ ω, B ω ⊆ Finset.Icc 1 (paVertexCount s ω))
    (hdisj : ∀ ω, Disjoint (A ω) (B ω)) :
    (fun ω ↦ (1 - paStepProb f (s - 1)) *
        ((∑ a ∈ A ω, (paDegree s a ω : ℝ)) * (∑ b ∈ B ω, (paDegree s b ω : ℝ))) /
        (2 * (s : ℝ) ^ 2)) ≤ᵐ[paLaw f]
      (paLaw f)[fun ω ↦
        @ite ℝ (∃ a ∈ A ω, ∃ b ∈ B ω, (paGraph (s + 1) ω).IsLink (s + 1) a b)
          (@Finset.decidableExistsAndFinsetCoe _ (A ω) _ fun _ ↦
            @Finset.decidableExistsAndFinsetCoe _ (B ω) _ fun _ ↦ Classical.propDecidable _)
          1 0 |
        paFiltration (s - 1)] := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub] at hA_meas hB_meas ⊢
  let Φ : PAOmega → PAState (n + 1) → ℝ := fun ω s' ↦
    if ∃ a ∈ A ω, ∃ b ∈ B ω, s'.toGraph.IsLink (n + 2) a b then 1 else 0
  have hΦ_meas : ∀ s', Measurable[paFiltration n] (fun ω ↦ Φ ω s') := by
    intro s'
    let S : Set PAOmega := {ω | ∃ a ∈ A ω, ∃ b ∈ B ω, s'.toGraph.IsLink (n + 2) a b}
    have hS_eq : S = ⋃ a ∈ Finset.Icc 1 (n + 1), ⋃ b ∈ Finset.Icc 1 (n + 1),
        if s'.toGraph.IsLink (n + 2) a b then {ω | a ∈ A ω} ∩ {ω | b ∈ B ω} else ∅ := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      constructor
      · rintro ⟨a, ha, b, hb, hlink⟩
        have ha_sub := Finset.mem_Icc.mp (hA_sub ω ha)
        have hb_sub := Finset.mem_Icc.mp (hB_sub ω hb)
        have hvc : paVertexCount (n + 1) ω ≤ n + 1 := paVertexCount_le_of_pos (Nat.succ_pos n) ω
        refine ⟨a, ⟨ha_sub.1, ha_sub.2.trans hvc⟩, b, ⟨hb_sub.1, hb_sub.2.trans hvc⟩, ?_⟩
        simp [hlink, ha, hb]
      · rintro ⟨a, _, b, _, hmem⟩
        by_cases hlink : s'.toGraph.IsLink (n + 2) a b
        · simp only [hlink, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmem
          exact ⟨a, hmem.1, b, hmem.2, hlink⟩
        · simp [hlink] at hmem
    have hS_meas : MeasurableSet[paFiltration n] S := by
      rw [hS_eq]
      refine Finset.measurableSet_biUnion _ fun a ha ↦
        Finset.measurableSet_biUnion _ fun b hb ↦ ?_
      split_ifs
      · exact (hA_meas a ha).inter (hB_meas b hb)
      · exact @MeasurableSet.empty _ (paFiltration n)
    have hΦ_eq : (fun ω ↦ Φ ω s') = S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      change (if ∃ a ∈ A ω, ∃ b ∈ B ω, s'.toGraph.IsLink (n + 2) a b then (1 : ℝ) else 0) =
        S.indicator (fun _ ↦ (1 : ℝ)) ω
      split_ifs with h
      · have hS : ω ∈ S := h
        exact (Set.indicator_of_mem hS (fun _ ↦ (1 : ℝ))).symm
      · have hS : ω ∉ S := h
        exact (Set.indicator_of_notMem hS (fun _ ↦ (1 : ℝ))).symm
    rw [hΦ_eq]
    exact measurable_const.indicator hS_meas
  have hΦ_int : ∀ s', Integrable (fun ω ↦ Φ ω s') (paLaw f) := fun s' ↦ by
    refine Integrable.of_bound ((hΦ_meas s').mono (paFiltration.le n) le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change |if ∃ a ∈ A ω, ∃ b ∈ B ω, s'.toGraph.IsLink (n + 2) a b then (1 : ℝ) else 0| ≤ 1
    split_ifs <;> norm_num
  have hcond := condExp_paLaw_step_hist f n Φ hΦ_meas hΦ_int
  have hfn_eq : (fun ω ↦
      if ∃ a ∈ A ω, ∃ b ∈ B ω, (paGraph (n + 1 + 1) ω).IsLink (n + 1 + 1) a b
        then (1 : ℝ) else 0) =
      fun ω ↦ Φ ω (ω (n + 1)) := by
    ext ω
    have hsub2 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
    rw [paGraph_def]
    cases hsub2
    rfl
  rw [hfn_eq]
  filter_upwards [hcond] with ω hω
  rw [hω]
  have hAω : A ω ⊆ Finset.Icc 1 (ω n).vertexCount := by
    have h := hA_sub ω
    rwa [paVertexCount_def, hsub] at h
  have hBω : B ω ⊆ Finset.Icc 1 (ω n).vertexCount := by
    have h := hB_sub ω
    rwa [paVertexCount_def, hsub] at h
  have hstep := paStepMeasure_isLink_disjoint_ge f n (ω n) hAω hBω (hdisj ω)
  have hsumA : ∑ a ∈ A ω, (if h1 : a - 1 < n + 1 then ((ω n).degFin ⟨a - 1, h1⟩ : ℝ) else 0) =
      ∑ a ∈ A ω, (paDegree (n + 1) a ω : ℝ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_mem := Finset.mem_Icc.mp (hAω ha)
    obtain ⟨hlt, hd⟩ := paDegree_succ ω ha_mem.1 ha_mem.2
    simp only [hlt, ↓reduceDIte, hd]
  have hsumB : ∑ b ∈ B ω, (if h2 : b - 1 < n + 1 then ((ω n).degFin ⟨b - 1, h2⟩ : ℝ) else 0) =
      ∑ b ∈ B ω, (paDegree (n + 1) b ω : ℝ) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_mem := Finset.mem_Icc.mp (hBω hb)
    obtain ⟨hlt, hd⟩ := paDegree_succ ω hb_mem.1 hb_mem.2
    simp only [hlt, ↓reduceDIte, hd]
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hsumA, hsumB, hcast] at hstep
  exact hstep

/-! ### 3. One-step `paNeighborCard` conditional expectation lower bound -/

private lemma vertexStep_adj_newVert {n : ℕ} (s : PAState n) {v : Fin (n + 1)}
    (hv : v ≤ s.lastVert) :
    (s.vertexStep v).toGraph.Adj (v.1 + 1) (s.vertexStep v).vertexCount := by
  refine ⟨n + 2, ?_⟩
  rw [PAState.toGraph_isLink]
  have hlt : n + 2 - 1 < n + 1 + 1 := by omega
  refine ⟨hlt, by omega, Or.inr ?_⟩
  have hlast : (⟨n + 2 - 1, hlt⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
    ext; change n + 2 - 1 = n + 1; omega
  rw [hlast, PAState.vertexStep_edges_last, PAState.vertexCount_def, PAState.vertexStep_lastVert]
  simp only [Fin.val_castSucc, min_eq_left hv, and_self]

private lemma paStateNeighborCard_vertexStep_le {n : ℕ} (s : PAState n) (u : Fin (n + 1))
    (x : ℕ) : paStateNeighborCard s x ≤ paStateNeighborCard (s.vertexStep u) x := by
  rw [paStateNeighborCard_def, paStateNeighborCard_def]
  refine Finset.card_le_card fun y hy ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
  exact ⟨⟨hy.1.1, hy.1.2.trans (by rw [vertexCount_vertexStep]; exact Nat.le_succ _)⟩,
    paState_adj_step (Or.inl ⟨u, rfl⟩) hy.2⟩

private lemma paStateNeighborCard_edgeStep_le {n : ℕ} (s : PAState n) (u₁ u₂ : Fin (n + 1))
    (x : ℕ) : paStateNeighborCard s x ≤ paStateNeighborCard (s.edgeStep u₁ u₂) x := by
  rw [paStateNeighborCard_def, paStateNeighborCard_def]
  refine Finset.card_le_card fun y hy ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
  exact ⟨⟨hy.1.1, hy.1.2.trans (by rw [vertexCount_edgeStep])⟩,
    paState_adj_step (Or.inr ⟨u₁, u₂, rfl⟩) hy.2⟩

private lemma paStateNeighborCard_vertexStep_succ_le {n : ℕ} (s : PAState n)
    {v : Fin (n + 1)} (hv : v ≤ s.lastVert) :
    paStateNeighborCard s (v.1 + 1) + 1 ≤ paStateNeighborCard (s.vertexStep v) (v.1 + 1) := by
  let w : ℕ := (s.vertexStep v).vertexCount
  have hw_eq : w = s.vertexCount + 1 := vertexCount_vertexStep s v
  rw [paStateNeighborCard_def, paStateNeighborCard_def]
  have hw_notMem : w ∉ @Finset.filter ℕ (fun u ↦ s.toGraph.Adj (v.1 + 1) u)
      (Classical.decPred _) (Finset.Icc 1 s.vertexCount) := by
    simp only [Finset.mem_filter, Finset.mem_Icc, hw_eq]
    omega
  have hsub : insert w (@Finset.filter ℕ (fun u ↦ s.toGraph.Adj (v.1 + 1) u)
      (Classical.decPred _) (Finset.Icc 1 s.vertexCount)) ⊆
      @Finset.filter ℕ (fun u ↦ (s.vertexStep v).toGraph.Adj (v.1 + 1) u)
        (Classical.decPred _) (Finset.Icc 1 (s.vertexStep v).vertexCount) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
    rcases hy with rfl | ⟨⟨hy1, hy2⟩, hadj⟩
    · exact ⟨⟨by omega, le_rfl⟩, vertexStep_adj_newVert s hv⟩
    · exact ⟨⟨hy1, hy2.trans (by rw [vertexCount_vertexStep]; exact Nat.le_succ _)⟩,
        paState_adj_step (Or.inl ⟨v, rfl⟩) hadj⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hw_notMem] at hcard
  exact hcard

/-- One-step lower bound on the probability that the newly born vertex connects to `v + 1`. -/
theorem paStepMeasure_neighborCard_inc_ge (f : ℝ → ℝ) (n : ℕ) (s : PAState n)
    {v : Fin (n + 1)} (hv : v ≤ s.lastVert) :
    paStepProb f n * ((s.degFin v : ℝ) / (2 * ((n : ℝ) + 1))) ≤
      ∫ s', (@ite ℝ (s.vertexCount + 1 ≤ s'.vertexCount ∧
          s'.toGraph.Adj (v.1 + 1) s'.vertexCount)
          (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) 1 0)
        ∂(paStepMeasure f n s) := by
  classical
  let Ψ : PAState (n + 1) → ℝ := fun s' ↦
    if s.vertexCount + 1 ≤ s'.vertexCount ∧ s'.toGraph.Adj (v.1 + 1) s'.vertexCount
      then 1 else 0
  change paStepProb f n * ((s.degFin v : ℝ) / (2 * ((n : ℝ) + 1))) ≤
    ∫ s', Ψ s' ∂(paStepMeasure f n s)
  rw [integral_paStepMeasure]
  have hΨ_nn : ∀ s', 0 ≤ Ψ s' := fun s' ↦ by
    change 0 ≤ if s.vertexCount + 1 ≤ s'.vertexCount ∧
      s'.toGraph.Adj (v.1 + 1) s'.vertexCount then (1 : ℝ) else 0
    split_ifs <;> positivity
  have he_nn : 0 ≤ (1 - paStepProb f n) *
      ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
        ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.edgeStep u₁ u₂) := by
    refine mul_nonneg (sub_nonneg.mpr (paStepProb_le_one f n))
      (Finset.sum_nonneg fun u₁ _ ↦ Finset.sum_nonneg fun u₂ _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hΨ_nn _)
  have hΨ_one : Ψ (s.vertexStep v) = 1 :=
    ite_eq_left_iff.mpr fun h ↦
      False.elim (h ⟨by rw [vertexCount_vertexStep], vertexStep_adj_newVert s hv⟩)
  have hsingle : (s.degFin v : ℝ) / (2 * ((n : ℝ) + 1)) ≤
      ∑ u : Fin (n + 1), ((s.degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.vertexStep u) := by
    have hle := Finset.single_le_sum (f := fun u : Fin (n + 1) ↦
      ((s.degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.vertexStep u))
      (fun u _ ↦ mul_nonneg (by positivity) (hΨ_nn _)) (Finset.mem_univ v)
    rwa [hΨ_one, mul_one] at hle
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left hsingle (paStepProb_nonneg f n)) he_nn

/-- Conditional expectation lower bound for one-step neighborhood growth `Γ_{s+1}(v) - Γ_s(v)`
for an `ℱ_s`-measurable vertex `v`. -/
theorem condExp_paNeighborCard_inc_ge (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (v : PAOmega → ℕ)
    (hv_meas : Measurable[paFiltration (s - 1)] v)
    (hv_bnd : ∀ ω, 1 ≤ v ω ∧ v ω ≤ paVertexCount s ω) :
    (fun ω ↦ paStepProb f (s - 1) * ((paDegree s (v ω) ω : ℝ) / (2 * (s : ℝ)))) ≤ᵐ[paLaw f]
      (paLaw f)[fun ω ↦
        (paNeighborCard (s + 1) (v ω) ω : ℝ) - (paNeighborCard s (v ω) ω : ℝ) |
        paFiltration (s - 1)] := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub] at hv_meas ⊢
  let Φ : PAOmega → PAState (n + 1) → ℝ := fun ω s' ↦
    (paStateNeighborCard s' (v ω) : ℝ) - (paStateNeighborCard (ω n) (v ω) : ℝ)
  have hΦ_meas : ∀ s', Measurable[paFiltration n] (fun ω ↦ Φ ω s') := fun s' ↦ by
    have h1 : Measurable[paFiltration n] (fun ω ↦ (paStateNeighborCard s' (v ω) : ℝ)) :=
      (Measurable.of_discrete (f := fun x : ℕ ↦ (paStateNeighborCard s' x : ℝ))).comp hv_meas
    have h2p : Measurable[paFiltration n] (fun ω ↦ (ω n, v ω)) :=
      (measurable_paEval (le_rfl : n ≤ n)).prodMk hv_meas
    have h2 := (Measurable.of_discrete (f := fun p : PAState n × ℕ ↦
      (paStateNeighborCard p.1 p.2 : ℝ))).comp h2p
    exact h1.sub h2
  have hΦ_int : ∀ s', Integrable (fun ω ↦ Φ ω s') (paLaw f) := fun s' ↦ by
    refine Integrable.of_bound ((hΦ_meas s').mono (paFiltration.le n) le_rfl).aestronglyMeasurable
      ((n : ℝ) + 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : (paStateNeighborCard s' (v ω) : ℝ) ≤ (n : ℝ) + 2 := by
      exact_mod_cast paStateNeighborCard_le s' (v ω)
    have h2 : (paStateNeighborCard (ω n) (v ω) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast paStateNeighborCard_le (ω n) (v ω)
    have h1_nn : 0 ≤ (paStateNeighborCard s' (v ω) : ℝ) := Nat.cast_nonneg _
    have h2_nn : 0 ≤ (paStateNeighborCard (ω n) (v ω) : ℝ) := Nat.cast_nonneg _
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hle : -((n : ℝ) + 2) ≤ -(paStateNeighborCard (ω n) (v ω) : ℝ) := by linarith
      exact hle.trans (le_add_of_nonneg_left h1_nn)
    · exact (sub_le_self _ h2_nn).trans h1
  have hcond := condExp_paLaw_step_hist f n Φ hΦ_meas hΦ_int
  have hfn_eq : (fun ω ↦
      (paNeighborCard (n + 1 + 1) (v ω) ω : ℝ) - (paNeighborCard (n + 1) (v ω) ω : ℝ)) =
      fun ω ↦ Φ ω (ω (n + 1)) := by
    ext ω
    have hsub2 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
    rw [paNeighborCard_eq_paStateNeighborCard, paNeighborCard_eq_paStateNeighborCard]
    have h1 : paStateNeighborCard (ω (n + 1 + 1 - 1)) (v ω) =
        paStateNeighborCard (ω (n + 1)) (v ω) := by cases hsub2; rfl
    have h2 : paStateNeighborCard (ω (n + 1 - 1)) (v ω) =
        paStateNeighborCard (ω n) (v ω) := by cases hsub; rfl
    rw [h1, h2]
  rw [hfn_eq]
  filter_upwards [hcond] with ω hω
  rw [hω, integral_paStepMeasure]
  obtain ⟨hv1, hvV⟩ := hv_bnd ω
  rw [paVertexCount_def, hsub] at hvV
  obtain ⟨hv_lt, hdv⟩ := paDegree_succ ω hv1 hvV
  let vFin : Fin (n + 1) := ⟨v ω - 1, hv_lt⟩
  have hv_last : vFin ≤ (ω n).lastVert := by
    rw [PAState.vertexCount_def] at hvV
    change v ω - 1 ≤ (ω n).lastVert.1
    omega
  have hv_val : vFin.1 + 1 = v ω := Nat.sub_add_cancel hv1
  have hv_nn : ∀ u : Fin (n + 1), 0 ≤ Φ ω ((ω n).vertexStep u) := fun u ↦ by
    refine sub_nonneg.mpr ?_
    exact_mod_cast paStateNeighborCard_vertexStep_le (ω n) u (v ω)
  have he_nn : 0 ≤ (1 - paStepProb f n) *
      ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
        (((ω n).degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          (((ω n).degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Φ ω ((ω n).edgeStep u₁ u₂) := by
    refine mul_nonneg (sub_nonneg.mpr (paStepProb_le_one f n))
      (Finset.sum_nonneg fun u₁ _ ↦ Finset.sum_nonneg fun u₂ _ ↦ ?_)
    have hΦ_nn : 0 ≤ Φ ω ((ω n).edgeStep u₁ u₂) := by
      refine sub_nonneg.mpr ?_
      exact_mod_cast paStateNeighborCard_edgeStep_le (ω n) u₁ u₂ (v ω)
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hΦ_nn
  have hΦ_one : 1 ≤ Φ ω ((ω n).vertexStep vFin) := by
    refine le_sub_iff_add_le'.mpr ?_
    have hsucc := paStateNeighborCard_vertexStep_succ_le (ω n) hv_last
    rw [hv_val] at hsucc
    exact_mod_cast hsucc
  have hsingle : ((ω n).degFin vFin : ℝ) / (2 * ((n : ℝ) + 1)) ≤
      ∑ u : Fin (n + 1), (((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1))) *
        Φ ω ((ω n).vertexStep u) := by
    have hle := Finset.single_le_sum (f := fun u : Fin (n + 1) ↦
      (((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Φ ω ((ω n).vertexStep u))
      (fun u _ ↦ mul_nonneg (by positivity) (hv_nn u)) (Finset.mem_univ vFin)
    have hmul : ((ω n).degFin vFin : ℝ) / (2 * ((n : ℝ) + 1)) ≤
        (((ω n).degFin vFin : ℝ) / (2 * ((n : ℝ) + 1))) * Φ ω ((ω n).vertexStep vFin) := by
      calc ((ω n).degFin vFin : ℝ) / (2 * ((n : ℝ) + 1))
          = (((ω n).degFin vFin : ℝ) / (2 * ((n : ℝ) + 1))) * 1 := (mul_one _).symm
        _ ≤ (((ω n).degFin vFin : ℝ) / (2 * ((n : ℝ) + 1))) *
              Φ ω ((ω n).vertexStep vFin) :=
            mul_le_mul_of_nonneg_left hΦ_one (by positivity)
    exact hmul.trans hle
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hdv, ← hcast]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left hsingle (paStepProb_nonneg f n)) he_nn

end Papers.arxiv_2103_16708
