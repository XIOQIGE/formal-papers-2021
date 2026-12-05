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

public import Papers.arxiv_2106_07523.LinearMinimality
public import Papers.arxiv_2106_07523.MainTheorem

/-!
# Multivariate Non-Extension Counterexample and Exponential Search Family

Formalizes the two remaining structural examples of Section 9.1 and Appendix D.2 of
`arXiv:2106.07523v1` under standard Lean axioms:

1. **Four-vertex three-way equality counterexample**: `figCounterExmADMG`, `figCounterExmMArG`,
   `figCounterExmTripleMeasure`, `figCounterExm_aridProjection_and_marg_realizable`, and
   `not_exists_triple_equal_indep_figCounterExmADMG`, proving that `figCounterExmADMG` has maximal
   arid projection `figCounterExmMArG`, that `figCounterExmMArG` realizes three-way fair-coin
   equality `X_a = X_c = X_d` a.s. independently of `X_b`, and that **no** distribution in the
   marginal model `InMarginalModel figCounterExmADMG` (over arbitrary measurable latent state
   spaces) can satisfy `X_a = X_c = X_d` a.s. with fair-coin `X_a` independent of `X_b`
   (`` and Section 9.1).
2. **Parameterized `(2k + 2)`-vertex difficult family**: `CompVert`, `CompDistrictVert`,
   `figCompADMG`, `figCompDistrict`, `figCompDistrict_bidir_adj_iff`,
   `figCompDistrict_search_complexity`, and `figCompADMG_algMini1_spec`, proving for every `k ≥ 1`
   that the district of `v` has `3 ^ k - 1` nonempty ancestral candidate hulls on `{v}ᶜ`, that
   `ancestors {z_1, ..., z_k}` is the **unique** nonempty almost-encapsulated ancestral hull among
   all `3 ^ k - 1` candidates, and that `algMini1` (`else` branch) directly recovers `{v, w}` in
   `≤ 10 * (2 * k + 2) + 2` elementary steps (``, ``).

## Main declarations

- `Papers.arxiv_2106_07523.figCounterExmADMG`
- `Papers.arxiv_2106_07523.figCounterExmMArG`
- `Papers.arxiv_2106_07523.figCounterExmTripleMeasure`
- `Papers.arxiv_2106_07523.figCounterExm_aridProjection_and_marg_realizable`
- `Papers.arxiv_2106_07523.not_exists_triple_equal_indep_figCounterExmADMG`
- `Papers.arxiv_2106_07523.CompVert`
- `Papers.arxiv_2106_07523.CompDistrictVert`
- `Papers.arxiv_2106_07523.figCompADMG`
- `Papers.arxiv_2106_07523.figCompDistrict`
- `Papers.arxiv_2106_07523.figCompDistrict_bidir_adj_iff`
- `Papers.arxiv_2106_07523.figCompDistrict_search_complexity`
- `Papers.arxiv_2106_07523.figCompADMG_algMini1_spec`

## Source correspondence

- `` and Section 9.1 (lines 1800–1859 and 2005–2031), and
  `` and `` (Appendix D.2, lines 2603–2660) of
  `arXiv:2106.07523v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
  SimpleGraph
open scoped ENNReal ProbabilityTheory

/-! ### Internal helpers -/

private lemma isAcyclic_of_rank_type {U : Type*} {D : Digraph U} (rk : U → ℕ)
    (hlt : ∀ ⦃u v : U⦄, D.Adj u v → rk u < rk v) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htr : ∀ {u v : U}, TransGen D.Adj u v → rk u < rk v := fun h ↦ by
    induction h with
    | single hadj => exact hlt hadj
    | tail _ hadj ih => exact ih.trans (hlt hadj)
  exact fun v hvv ↦ Nat.lt_irrefl (rk v) (htr hvv)

private lemma eq_of_reachable_isolated {V : Type*} {B : SimpleGraph V} {u₀ v : V}
    (hiso : ∀ w, ¬ B.Adj u₀ w) (h : B.Reachable u₀ v) : u₀ = v := by
  rcases h with ⟨p⟩
  cases p with
  | nil => rfl
  | @cons _ w _ hadj _ => exact False.elim (hiso w hadj)

private lemma arcCount_eq_sum_card_filter {U : Type*} [Fintype U] (D : Digraph U)
    [DecidableRel D.Adj] :
    D.arcCount = ∑ u : U, (Finset.univ.filter (fun w ↦ D.Adj u w)).card := by
  rw [← D.sum_outDegree_eq_arcCount]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [D.outDegree_eq_ncard, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [Digraph.mem_outNeighborSet_iff]

private lemma iIndepFun_unit {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : iIndepFun (fun (_ : I) (_ : Ω) ↦ ()) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  by_cases hall : ∀ i ∈ s, () ∈ sets i
  · have hI : (⋂ i ∈ s, (fun _ : Ω ↦ ()) ⁻¹' sets i) = Set.univ := by
      ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
    rw [hI, measure_univ, eq_comm]
    exact Finset.prod_eq_one fun i hi ↦ by
      have : (fun _ : Ω ↦ ()) ⁻¹' sets i = Set.univ := by ext _; simp [hall i hi]
      rw [this, measure_univ]
  · push Not at hall; rcases hall with ⟨i₀, hi₀, hn₀⟩
    have h0 : (fun _ : Ω ↦ ()) ⁻¹' sets i₀ = ∅ := by ext; simp [hn₀]
    have hI : (⋂ i ∈ s, (fun _ : Ω ↦ ()) ⁻¹' sets i) = ∅ :=
      Set.eq_empty_of_subset_empty fun _ hω ↦ h0 ▸ Set.mem_iInter₂.mp hω i₀ hi₀
    rw [hI, measure_empty, eq_comm]; exact Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])

private lemma indepFun_const_right {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → α) (c : β) :
    IndepFun f (fun _ ↦ c) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases hc : c ∈ t
  · have ht : (fun _ : Ω ↦ c) ⁻¹' t = Set.univ := by ext _; simp [hc]
    rw [ht, Set.inter_univ, measure_univ, mul_one]
  · have ht : (fun _ : Ω ↦ c) ⁻¹' t = ∅ := by ext _; simp [hc]
    rw [ht, Set.inter_empty, measure_empty, mul_zero]

private lemma cast_apply_eq {ι Ω : Type*} {β : ι → Type*} {i j : ι} (h : i = j)
    (H : ∀ k, Ω → β k) (ω : Ω) : h ▸ H i ω = H j ω := by
  subst h; rfl

/-! ### 1. Three-way equality counterexample (`` and Section 9.1) -/

/-- Four-vertex ADMG on `Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = d`), with directed arcs
`0 → 1`, `1 → 2`, `1 → 3` and bidirected edges `1 ↔ 2`, `1 ↔ 3`.

Source correspondence: ``(a) (lines 1800–1827 and 2017–2031) of
`arXiv:2106.07523v1`. -/
def figCounterExmADMG : MixedGraph (Fin 4) where
  dir := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Maximal arid projection of `figCounterExmADMG` on `Fin 4` (`0 = a`, `1 = b`, `2 = c`,
`3 = d`), with directed arcs `0 → 1`, `0 → 2`, `0 → 3`, `1 → 2`, `1 → 3` and bidirected edge
`2 ↔ 3`.

Source correspondence: ``(b) (lines 1828–1859 and 2017–2024) of
`arXiv:2106.07523v1`. -/
def figCounterExmMArG : MixedGraph (Fin 4) where
  dir := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)⟩
  bidir :=
    { Adj := fun u v ↦ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Binary distribution on `Fin 4 → Bool` (`0 = a`, `1 = b`, `2 = c`, `3 = d`) setting
`X_a = X_c = X_d` to a fair coin bit and `X_b` to an independent fair coin bit.

Source correspondence: `` and Section 9.1 (lines 1854–1856 and 2019–2024)
of `arXiv:2106.07523v1`. -/
noncomputable def figCounterExmTripleMeasure : Measure (Fin 4 → Bool) :=
  (Measure.pi fun _ : Fin 2 ↦ fairCoinBit).map (fun z i ↦ if i = 1 then z 1 else z 0)

/-- Exact maximal arid projection `figCounterExmADMG.aridProjection = figCounterExmMArG` and
positive realizability of `figCounterExmTripleMeasure` inside `InMarginalModel figCounterExmMArG`,
with `X_a = X_c = X_d` almost surely, `X_a, X_b ~ fairCoinBit`, and `(X_a, X_c, X_d)` independent
of `X_b`.

Source correspondence: `` and Section 9.1 (lines 1800–1859 and 2017–2024)
of `arXiv:2106.07523v1`. -/
theorem figCounterExm_aridProjection_and_marg_realizable :
    figCounterExmADMG.IsADMG ∧
      figCounterExmADMG.aridProjection = figCounterExmMArG ∧
      InMarginalModel figCounterExmMArG figCounterExmTripleMeasure ∧
      figCounterExmTripleMeasure {x | x 0 = x 2 ∧ x 0 = x 3} = 1 ∧
      figCounterExmTripleMeasure.map (fun x ↦ x 0) = fairCoinBit ∧
      figCounterExmTripleMeasure.map (fun x ↦ x 1) = fairCoinBit ∧
      IndepFun (fun x ↦ (x 0, x 2, x 3)) (fun x ↦ x 1) figCounterExmTripleMeasure := by
  have hacycG : figCounterExmADMG.dir.IsAcyclic := isAcyclic_of_rank_type (fun i ↦ i.1)
    fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp [figCounterExmADMG] at h ⊢
  have hadmgG : figCounterExmADMG.IsADMG := isADMG_iff.mpr hacycG
  have hacycM : figCounterExmMArG.dir.IsAcyclic := isAcyclic_of_rank_type (fun i ↦ i.1)
    fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp [figCounterExmMArG] at h ⊢
  have hadmgM : figCounterExmMArG.IsADMG := isADMG_iff.mpr hacycM
  have hiso0 : ∀ w : Fin 4, ¬ figCounterExmADMG.bidir.Adj 0 w := fun w hw ↦ by
    fin_cases w <;> simp [figCounterExmADMG] at hw
  have hfix0 : figCounterExmADMG.IsFixable 0 :=
    figCounterExmADMG.isFixable_iff_forall.mpr fun u hbi _ ↦
      (eq_of_reachable_isolated hiso0 hbi).symm
  have hfix3 : figCounterExmADMG.IsFixable 3 :=
    figCounterExmADMG.isFixable_of_children_eq_empty (by ext x; simp [figCounterExmADMG])
  have hreach012 : figCounterExmADMG.IsReachableSet ({0, 1, 2} : Set (Fin 4)) := by
    have h := figCounterExmADMG.isReachableSet_univ.sdiff_singleton
      (figCounterExmADMG.isFixableIn_univ_iff.mpr hfix3)
    rwa [show (Set.univ : Set (Fin 4)) \ {3} = {0, 1, 2} by ext x; fin_cases x <;> simp] at h
  have hreach01 : figCounterExmADMG.IsReachableSet ({0, 1} : Set (Fin 4)) := by
    have hfix2' : figCounterExmADMG.IsFixableIn ({0, 1, 2} : Set (Fin 4)) 2 :=
      figCounterExmADMG.isFixableIn_of_forall_not_adj (by simp) fun w _ h ↦ by
        fin_cases w <;> simp [figCounterExmADMG] at h
    have h := hreach012.sdiff_singleton hfix2'
    rwa [show ({0, 1, 2} : Set (Fin 4)) \ {2} = {0, 1} by ext x; fin_cases x <;> simp] at h
  have hvc0 : figCounterExmADMG.vertexClosure 0 = {0} := by
    have hfix1' : figCounterExmADMG.IsFixableIn ({0, 1} : Set (Fin 4)) 1 :=
      figCounterExmADMG.isFixableIn_of_forall_not_adj (by simp) fun w hw h ↦ by
        fin_cases w <;> simp [figCounterExmADMG] at hw h
    have h := hreach01.sdiff_singleton hfix1'
    rw [show ({0, 1} : Set (Fin 4)) \ {1} = {0} by ext x; fin_cases x <;> simp] at h
    exact Subset.antisymm (figCounterExmADMG.vertexClosure_subset_of_isReachableSet h rfl)
      (Set.singleton_subset_iff.mpr (figCounterExmADMG.self_mem_vertexClosure 0))
  have hvc1 : figCounterExmADMG.vertexClosure 1 = {1} := by
    have hfix0' : figCounterExmADMG.IsFixableIn ({0, 1} : Set (Fin 4)) 0 := by
      rw [figCounterExmADMG.isFixableIn_iff_forall_of_mem (by simp)]
      intro u hu hbi _
      exact (congrArg Subtype.val (eq_of_reachable_isolated
        (fun w hw ↦ hiso0 w.1 (by rwa [figCounterExmADMG.bidir_induce] at hw)) hbi)).symm
    have h := hreach01.sdiff_singleton hfix0'
    rw [show ({0, 1} : Set (Fin 4)) \ {0} = {1} by ext x; fin_cases x <;> simp] at h
    exact Subset.antisymm (figCounterExmADMG.vertexClosure_subset_of_isReachableSet h rfl)
      (Set.singleton_subset_iff.mpr (figCounterExmADMG.self_mem_vertexClosure 1))
  have hreach123 : figCounterExmADMG.IsReachableSet ({1, 2, 3} : Set (Fin 4)) := by
    have h := figCounterExmADMG.isReachableSet_univ.sdiff_singleton
      (figCounterExmADMG.isFixableIn_univ_iff.mpr hfix0)
    rwa [show (Set.univ : Set (Fin 4)) \ {0} = {1, 2, 3} by ext x; fin_cases x <;> simp] at h
  have hvc2 : figCounterExmADMG.vertexClosure 2 = {1, 2} := by
    have hfix3' : figCounterExmADMG.IsFixableIn ({1, 2, 3} : Set (Fin 4)) 3 :=
      figCounterExmADMG.isFixableIn_of_forall_not_adj (by simp) fun w _ h ↦ by
        fin_cases w <;> simp [figCounterExmADMG] at h
    have h := hreach123.sdiff_singleton hfix3'
    rw [show ({1, 2, 3} : Set (Fin 4)) \ {3} = {1, 2} by ext x; fin_cases x <;> simp] at h
    refine Subset.antisymm (figCounterExmADMG.vertexClosure_subset_of_isReachableSet h (by simp)) ?_
    rw [figCounterExmADMG.vertexClosure_def]
    refine figCounterExmADMG.subset_closure_of_isDistAncClosed
      (figCounterExmADMG.isDistAncClosed_iff.mpr ⟨by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩)
    · refine ⟨2, rfl, by simp, ?_⟩
      rw [figCounterExmADMG.bidir_induce]
      rcases hx with rfl | rfl
      · exact SimpleGraph.Adj.reachable (by simp [figCounterExmADMG])
      · exact .refl _
    · refine ⟨2, rfl, by simp, ?_⟩
      rcases hx with rfl | rfl
      · refine .single ?_
        rw [figCounterExmADMG.dir_induce, Digraph.induce_adj]
        simp [figCounterExmADMG]
      · exact .refl
  have hvc3 : figCounterExmADMG.vertexClosure 3 = {1, 3} := by
    have hfix2' : figCounterExmADMG.IsFixableIn ({1, 2, 3} : Set (Fin 4)) 2 :=
      figCounterExmADMG.isFixableIn_of_forall_not_adj (by simp) fun w _ h ↦ by
        fin_cases w <;> simp [figCounterExmADMG] at h
    have h := hreach123.sdiff_singleton hfix2'
    rw [show ({1, 2, 3} : Set (Fin 4)) \ {2} = {1, 3} by ext x; fin_cases x <;> simp] at h
    refine Subset.antisymm (figCounterExmADMG.vertexClosure_subset_of_isReachableSet h (by simp)) ?_
    rw [figCounterExmADMG.vertexClosure_def]
    refine figCounterExmADMG.subset_closure_of_isDistAncClosed
      (figCounterExmADMG.isDistAncClosed_iff.mpr ⟨by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩)
    · refine ⟨3, rfl, by simp, ?_⟩
      rw [figCounterExmADMG.bidir_induce]
      rcases hx with rfl | rfl
      · exact SimpleGraph.Adj.reachable (by simp [figCounterExmADMG])
      · exact .refl _
    · refine ⟨3, rfl, by simp, ?_⟩
      rcases hx with rfl | rfl
      · refine .single ?_
        rw [figCounterExmADMG.dir_induce, Digraph.induce_adj]
        simp [figCounterExmADMG]
      · exact .refl
  have hcl23 : figCounterExmADMG.closure ({2, 3} : Set (Fin 4)) = {1, 2, 3} := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (figCounterExmADMG.subset_closure_of_isDistAncClosed
        (figCounterExmADMG.isDistAncClosed_iff.mpr ⟨by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩))
    · have hnot0 : x ≠ 0 := fun h0 ↦ by
        obtain ⟨b, hb, hbi⟩ := figCounterExmADMG.mem_districtSet_iff.mp
          (figCounterExmADMG.closure_subset_districtSet _ hx)
        have heq := eq_of_reachable_isolated hiso0 (h0 ▸ hbi).symm
        rcases hb with rfl | rfl <;> exact absurd heq (by decide)
      fin_cases x <;> simp at hnot0 ⊢
    · rcases hx with rfl | rfl | rfl
      · refine ⟨2, by simp, by simp, ?_⟩
        rw [figCounterExmADMG.bidir_induce]
        exact SimpleGraph.Adj.reachable (by simp [figCounterExmADMG])
      · exact ⟨2, by simp, by simp, .refl _⟩
      · exact ⟨3, by simp, by simp, .refl _⟩
    · rcases hx with rfl | rfl | rfl
      · refine ⟨2, by simp, by simp, .single ?_⟩
        rw [figCounterExmADMG.dir_induce, Digraph.induce_adj]; simp [figCounterExmADMG]
      · exact ⟨2, by simp, by simp, .refl⟩
      · exact ⟨3, by simp, by simp, .refl⟩
  have hconn123 : figCounterExmADMG.IsBidirectedConnected ({1, 2, 3} : Set (Fin 4)) := by
    refine figCounterExmADMG.isBidirectedConnected_iff.mpr ⟨⟨1, by simp⟩, fun u hu v hv ↦ ?_⟩
    have hr1 : ∀ x (hx : x ∈ ({1, 2, 3} : Set (Fin 4))),
        (figCounterExmADMG.bidir.induce ({1, 2, 3} : Set (Fin 4))).Reachable ⟨1, by simp⟩ ⟨x, hx⟩ :=
      fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact .refl _
        · exact SimpleGraph.Adj.reachable (by simp [figCounterExmADMG])
        · exact SimpleGraph.Adj.reachable (by simp [figCounterExmADMG])
    exact (hr1 u hu).symm.trans (hr1 v hv)
  have hno0_conn : ∀ w : Fin 4, w ≠ 0 →
      ¬ figCounterExmADMG.IsBidirectedConnected (figCounterExmADMG.closure {0, w}) := by
    intro w hw0 hconn
    have h0_mem : (0 : Fin 4) ∈ figCounterExmADMG.closure {0, w} :=
      figCounterExmADMG.subset_closure {0, w} (by simp)
    have hw_mem : w ∈ figCounterExmADMG.closure {0, w} :=
      figCounterExmADMG.subset_closure {0, w} (by simp)
    have hr := (figCounterExmADMG.isBidirectedConnected_iff.mp hconn).2 h0_mem hw_mem
    have heq := congrArg Subtype.val (eq_of_reachable_isolated (fun z hz ↦ hiso0 z.1 hz) hr)
    exact hw0 heq.symm
  have harid_eq : figCounterExmADMG.aridProjection = figCounterExmMArG := by
    ext u v
    · rw [figCounterExmADMG.aridProjection_dir_adj]
      fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hvc0, figCounterExmADMG.mem_parentSet_iff]
        fin_cases u <;> simp [figCounterExmMArG, figCounterExmADMG]
      · rw [hvc1, figCounterExmADMG.mem_parentSet_iff]
        fin_cases u <;> simp [figCounterExmMArG, figCounterExmADMG]
      · rw [hvc2, figCounterExmADMG.mem_parentSet_iff]
        fin_cases u <;> simp [figCounterExmMArG, figCounterExmADMG]
      · rw [hvc3, figCounterExmADMG.mem_parentSet_iff]
        fin_cases u <;> simp [figCounterExmMArG, figCounterExmADMG]
    · have h23_bi : figCounterExmADMG.aridProjection.bidir.Adj 2 3 := by
        refine (figCounterExmADMG.aridProjection_bidir_adj 2 3).mpr ⟨by decide, hcl23 ▸ hconn123,
          ?_, ?_⟩
        · rw [hvc3, figCounterExmADMG.mem_parentSet_iff]
          rintro ⟨z, hz, h2z⟩; rcases hz with rfl | rfl <;> simp [figCounterExmADMG] at h2z
        · rw [hvc2, figCounterExmADMG.mem_parentSet_iff]
          rintro ⟨z, hz, h3z⟩; rcases hz with rfl | rfl <;> simp [figCounterExmADMG] at h3z
      have hn12_bi : ¬ figCounterExmADMG.aridProjection.bidir.Adj 1 2 := by
        rw [figCounterExmADMG.aridProjection_bidir_adj]
        rintro ⟨-, -, hnot, -⟩
        exact hnot (figCounterExmADMG.mem_parentSet_iff.mpr
          ⟨2, hvc2 ▸ by simp, by simp [figCounterExmADMG]⟩)
      have hn13_bi : ¬ figCounterExmADMG.aridProjection.bidir.Adj 1 3 := by
        rw [figCounterExmADMG.aridProjection_bidir_adj]
        rintro ⟨-, -, hnot, -⟩
        exact hnot (figCounterExmADMG.mem_parentSet_iff.mpr
          ⟨3, hvc3 ▸ by simp, by simp [figCounterExmADMG]⟩)
      fin_cases u <;> fin_cases v
      · simp [figCounterExmMArG]
      · simp [figCounterExmMArG, hno0_conn 1 (by decide)]
      · simp [figCounterExmMArG, hno0_conn 2 (by decide)]
      · simp [figCounterExmMArG, hno0_conn 3 (by decide)]
      · rw [SimpleGraph.adj_comm]
        simp [figCounterExmMArG, hno0_conn 1 (by decide)]
      · simp [figCounterExmMArG]
      · exact iff_of_false hn12_bi (by simp [figCounterExmMArG])
      · exact iff_of_false hn13_bi (by simp [figCounterExmMArG])
      · rw [SimpleGraph.adj_comm]
        simp [figCounterExmMArG, hno0_conn 2 (by decide)]
      · rw [SimpleGraph.adj_comm]
        exact iff_of_false hn12_bi (by simp [figCounterExmMArG])
      · simp [figCounterExmMArG]
      · exact iff_of_true h23_bi (by simp [figCounterExmMArG])
      · rw [SimpleGraph.adj_comm]
        simp [figCounterExmMArG, hno0_conn 3 (by decide)]
      · rw [SimpleGraph.adj_comm]
        exact iff_of_false hn13_bi (by simp [figCounterExmMArG])
      · rw [SimpleGraph.adj_comm]
        exact iff_of_true h23_bi (by simp [figCounterExmMArG])
      · simp [figCounterExmMArG]
  -- Positive realizability of `figCounterExmTripleMeasure` in `figCounterExmMArG`
  let P₂ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinBit
  let E : ∀ _ : Fin 4, (Fin 2 → Bool) → Bool := fun v z ↦ match v with
    | 0 => z 0
    | 1 => z 1
    | 2 => false
    | 3 => false
  let H : ∀ _ : figCounterExmMArG.bidir.edgeSet, (Fin 2 → Bool) → Unit := fun _ _ ↦ ()
  have h0_in2 : (0 : Fin 4) ∈ figCounterExmMArG.dir.inNeighborSet 2 := by
    simp [Digraph.mem_inNeighborSet_iff, figCounterExmMArG]
  have h0_in3 : (0 : Fin 4) ∈ figCounterExmMArG.dir.inNeighborSet 3 := by
    simp [Digraph.mem_inNeighborSet_iff, figCounterExmMArG]
  let f : ∀ v : Fin 4, (∀ _ : figCounterExmMArG.dir.inNeighborSet v, Bool) →
      (∀ _ : {e : figCounterExmMArG.bidir.edgeSet // v ∈ e.1}, Unit) → Bool → Bool :=
    fun v pa _ ε ↦ match v with
      | 0 => ε
      | 1 => ε
      | 2 => pa ⟨0, h0_in2⟩
      | 3 => pa ⟨0, h0_in3⟩
  have hf : ∀ v : Fin 4, Measurable
      (fun p : (∀ _ : figCounterExmMArG.dir.inNeighborSet v, Bool) ×
          (∀ _ : {e : figCounterExmMArG.bidir.edgeSet // v ∈ e.1}, Unit) × Bool ↦
        f v p.1 p.2.1 p.2.2) := fun _ ↦ Measurable.of_discrete
  have hE_ind : iIndepFun E P₂ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₀₁ : Finset (Fin 2) := S.preimage (fun j : Fin 2 ↦ j.castSucc.castSucc)
      (Fin.castSucc_injective _ |>.comp (Fin.castSucc_injective _) |>.injOn)
    by_cases h23 : (2 ∈ S → false ∈ sets 2) ∧ (3 ∈ S → false ∈ sets 3)
    · have hinter : (⋂ v ∈ S, E v ⁻¹' sets v) =
          ⋂ j ∈ S₀₁, (fun z : Fin 2 → Bool ↦ z j) ⁻¹' sets j.castSucc.castSucc := by
        ext z; simp only [Set.mem_iInter, Set.mem_preimage, S₀₁, Finset.mem_preimage]
        refine ⟨fun h j hj ↦ ?_, fun h v hv ↦ ?_⟩
        · fin_cases j <;> [exact h 0 hj; exact h 1 hj]
        · fin_cases v
          · exact h 0 hv
          · exact h 1 hv
          · exact h23.1 hv
          · exact h23.2 hv
      have hprod : (∏ v ∈ S, P₂ (E v ⁻¹' sets v)) =
          ∏ j ∈ S₀₁, P₂ ((fun z : Fin 2 → Bool ↦ z j) ⁻¹' sets j.castSucc.castSucc) := by
        have h1_23 : ∀ v ∈ S, v = 2 ∨ v = 3 → P₂ (E v ⁻¹' sets v) = 1 := by
          rintro v hv (rfl | rfl)
          · have hpre : E 2 ⁻¹' sets 2 = Set.univ := by ext _; simp [E, h23.1 hv]
            rw [hpre, measure_univ]
          · have hpre : E 3 ⁻¹' sets 3 = Set.univ := by ext _; simp [E, h23.2 hv]
            rw [hpre, measure_univ]
        rw [← Finset.prod_filter_of_ne (p := fun v : Fin 4 ↦ v = 0 ∨ v = 1)
          (fun v hv hp ↦ by
            by_contra h01
            push Not at h01
            exact hp (h1_23 v hv (by fin_cases v <;> tauto)))]
        refine Finset.prod_bij (fun v _ ↦ ⟨v.1, by
            fin_cases v <;> simp_all⟩)
          (fun v hv ↦ ?_) (fun a ha b hb h ↦ ?_) (fun j hj ↦ ?_) (fun v hv ↦ ?_)
        · rcases (Finset.mem_filter.mp hv).2 with rfl | rfl <;>
            exact Finset.mem_preimage.mpr (Finset.mem_filter.mp hv).1
        · rcases (Finset.mem_filter.mp ha).2 with rfl | rfl <;>
            rcases (Finset.mem_filter.mp hb).2 with rfl | rfl <;> simp_all
        · fin_cases j <;> simp only [S₀₁, Finset.mem_preimage] at hj
          · exact ⟨0, Finset.mem_filter.mpr ⟨hj, .inl rfl⟩, rfl⟩
          · exact ⟨1, Finset.mem_filter.mpr ⟨hj, .inr rfl⟩, rfl⟩
        · rcases (Finset.mem_filter.mp hv).2 with rfl | rfl <;> rfl
      rw [hinter, hprod]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_pi (μ := fun _ : Fin 2 ↦ fairCoinBit) fun _ ↦ aemeasurable_id))
        S₀₁ fun j _ ↦ MeasurableSet.of_discrete
    · push Not at h23
      have hex : ∃ v₀ ∈ S, E v₀ ⁻¹' sets v₀ = ∅ := by
        by_cases h2 : 2 ∈ S ∧ false ∉ sets 2
        · exact ⟨2, h2.1, by ext _; simp [E, h2.2]⟩
        · have h3 : 3 ∈ S ∧ false ∉ sets 3 := by tauto
          exact ⟨3, h3.1, by ext _; simp [E, h3.2]⟩
      obtain ⟨v₀, hv₀S, hempty⟩ := hex
      have hI : (⋂ v ∈ S, E v ⁻¹' sets v) = ∅ :=
        Set.eq_empty_of_subset_empty fun _ hz ↦ hempty ▸ Set.mem_iInter₂.mp hz v₀ hv₀S
      rw [hI, measure_empty, eq_comm]
      exact Finset.prod_eq_zero hv₀S (by rw [hempty, measure_empty])
  have heval_eq : ∀ z : Fin 2 → Bool,
      evalLatent hadmgM f (fun v ↦ E v z) (fun e ↦ H e z) =
        fun i : Fin 4 ↦ if i = 1 then z 1 else z 0 := fun z ↦
    (eq_evalLatent_of_forall_eq hadmgM fun v ↦ by fin_cases v <;> rfl).symm
  have hM_triple : InMarginalModel figCounterExmMArG figCounterExmTripleMeasure :=
    InMarginalModel.of_type0_latent_model hadmgM P₂ E H f hf hE_ind iIndepFun_unit
      (indepFun_const_right (fun z v ↦ E v z) fun _ ↦ ())
      (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete)
      (by simp_rw [heval_eq]; rfl)
  let φ : (Fin 2 → Bool) → (Fin 4 → Bool) := fun z i ↦ if i = 1 then z 1 else z 0
  have hφ_m : Measurable φ := Measurable.of_discrete
  have heq_as : figCounterExmTripleMeasure {x | x 0 = x 2 ∧ x 0 = x 3} = 1 := by
    rw [figCounterExmTripleMeasure, Measure.map_apply hφ_m MeasurableSet.of_discrete]
    have hpre : φ ⁻¹' {x : Fin 4 → Bool | x 0 = x 2 ∧ x 0 = x 3} = Set.univ := by
      ext z; simp [φ]
    rw [hpre, measure_univ]
  have hmarg0 : figCounterExmTripleMeasure.map (fun x ↦ x 0) = fairCoinBit := by
    rw [figCounterExmTripleMeasure, Measure.map_map (measurable_pi_apply 0) hφ_m]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinBit) 0).map_eq
  have hmarg1 : figCounterExmTripleMeasure.map (fun x ↦ x 1) = fairCoinBit := by
    rw [figCounterExmTripleMeasure, Measure.map_map (measurable_pi_apply 1) hφ_m]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinBit) 1).map_eq
  have hind_triple :
      IndepFun (fun x ↦ (x 0, x 2, x 3)) (fun x ↦ x 1) figCounterExmTripleMeasure := by
    rw [figCounterExmTripleMeasure,
      indepFun_map_iff hφ_m Measurable.of_discrete (measurable_pi_apply 1)]
    have hind01 : IndepFun (fun z : Fin 2 → Bool ↦ z 0) (fun z : Fin 2 → Bool ↦ z 1) P₂ :=
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ fairCoinBit) fun _ ↦ aemeasurable_id).indepFun
        (by decide : (0 : Fin 2) ≠ 1)
    exact hind01.comp (Measurable.of_discrete : Measurable fun b : Bool ↦ (b, b, b)) measurable_id
  exact ⟨hadmgG, harid_eq, hM_triple, heq_as, hmarg0, hmarg1, hind_triple⟩

private lemma ae_xor_of_fairCoinBit_gate {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P₀ : Measure Ω} {X₀ X₁ Xk : Ω → Bool} {U : Ω → β}
    {g : Bool → β → Bool} (hX₀_m : Measurable X₀)
    (hg_m : ∀ b, Measurable (g b)) (hInd : IndepFun X₀ U P₀)
    (hlaw₀ : P₀.map X₀ = fairCoinBit) (heq_gate : ∀ ω, Xk ω = g (X₁ ω) (U ω))
    (hae_eq : P₀ {ω | X₀ ω ≠ Xk ω} = 0) :
    P₀ {ω | X₁ ω ≠ xor (X₀ ω) (g false (U ω))} = 0 := by
  let CSet : Set β := {u | g false u = g true u}
  have hC_m : MeasurableSet CSet :=
    ((hg_m false).prodMk (hg_m true)) (MeasurableSet.of_discrete :
      MeasurableSet {p : Bool × Bool | p.1 = p.2})
  have hhalf_true : P₀ (X₀ ⁻¹' {true}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply hX₀_m (measurableSet_singleton true), hlaw₀, fairCoinBit_singleton]
  have hhalf_false : P₀ (X₀ ⁻¹' {false}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply hX₀_m (measurableSet_singleton false), hlaw₀, fairCoinBit_singleton]
  have hhalf_ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  have hC_false : P₀ (U ⁻¹' (CSet ∩ g false ⁻¹' {false})) = 0 := by
    have hsub : X₀ ⁻¹' {true} ∩ U ⁻¹' (CSet ∩ g false ⁻¹' {false}) ⊆ {ω | X₀ ω ≠ Xk ω} := by
      rintro ω ⟨hx₀, hC, hgf⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, CSet, Set.mem_ofPred_eq] at hx₀ hC hgf
      intro heq; rw [hx₀, heq_gate ω] at heq
      cases h1 : X₁ ω
      · rw [h1, hgf] at heq; cases heq
      · rw [h1, ← hC, hgf] at heq; cases heq
    have h0 := measure_mono_null hsub hae_eq
    rw [(indepFun_iff_measure_inter_preimage_eq_mul.mp hInd) _ _
      (measurableSet_singleton true) (hC_m.inter (hg_m false (measurableSet_singleton false))),
      hhalf_true] at h0
    exact (mul_eq_zero.mp h0).resolve_left hhalf_ne
  have hC_true : P₀ (U ⁻¹' (CSet ∩ g false ⁻¹' {true})) = 0 := by
    have hsub : X₀ ⁻¹' {false} ∩ U ⁻¹' (CSet ∩ g false ⁻¹' {true}) ⊆ {ω | X₀ ω ≠ Xk ω} := by
      rintro ω ⟨hx₀, hC, hgf⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, CSet, Set.mem_ofPred_eq] at hx₀ hC hgf
      intro heq; rw [hx₀, heq_gate ω] at heq
      cases h1 : X₁ ω
      · rw [h1, hgf] at heq; cases heq
      · rw [h1, ← hC, hgf] at heq; cases heq
    have h0 := measure_mono_null hsub hae_eq
    rw [(indepFun_iff_measure_inter_preimage_eq_mul.mp hInd) _ _
      (measurableSet_singleton false) (hC_m.inter (hg_m false (measurableSet_singleton true))),
      hhalf_false] at h0
    exact (mul_eq_zero.mp h0).resolve_left hhalf_ne
  have hC_null : P₀ (U ⁻¹' CSet) = 0 := by
    have hunion : U ⁻¹' CSet =
        U ⁻¹' (CSet ∩ g false ⁻¹' {false}) ∪ U ⁻¹' (CSet ∩ g false ⁻¹' {true}) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
      cases g false (U ω) <;> simp
    rw [hunion]; exact measure_union_null hC_false hC_true
  have hsub_xor : {ω | X₁ ω ≠ xor (X₀ ω) (g false (U ω))} ⊆
      {ω | X₀ ω ≠ Xk ω} ∪ U ⁻¹' CSet := by
    intro ω hne
    by_cases hC : U ω ∈ CSet
    · exact .inr hC
    · refine .inl fun heq ↦ hne ?_
      have hne_g : g false (U ω) ≠ g true (U ω) := hC
      rw [heq, heq_gate ω]
      cases X₁ ω
      · cases g false (U ω) <;> rfl
      · revert hne_g; cases g false (U ω) <;> cases g true (U ω) <;> decide
  exact measure_mono_null hsub_xor (measure_union_null hae_eq hC_null)

/-- **Unconditional three-way equality impossibility in `figCounterExmADMG`**: there is **no**
distribution `P` in the marginal model `InMarginalModel figCounterExmADMG` (over arbitrary
measurable exogenous and hidden state spaces) satisfying `X_a = X_c = X_d` almost surely,
`X_a ~ fairCoinBit`, and `X_a ⊥ X_b`.

Source correspondence: `` and Section 9.1 (lines 1854–1856 and 2017–2031)
of `arXiv:2106.07523v1`. -/
theorem not_exists_triple_equal_indep_figCounterExmADMG :
    ¬ ∃ P : Measure (Fin 4 → Bool),
        InMarginalModel figCounterExmADMG P ∧
        P {x | x 0 = x 2 ∧ x 0 = x 3} = 1 ∧
        P.map (fun x ↦ x 0) = fairCoinBit ∧
        IndepFun (fun x ↦ x 0) (fun x ↦ x 1) P := by
  rintro ⟨P, hM, heq1, hlaw0, hInd01⟩
  let G := figCounterExmADMG
  rcases inMarginalModel_iff_exists_mechanism.mp hM with
    ⟨hG, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ, mℋ, E, H, f, hf, hIndep, hE, hH, hP_map⟩
  let X : Ω → Fin 4 → Bool := fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)
  have hX_m : Measurable X := measurable_evalLatent_comp hG hf hE hH
  have hP_eq : P = P₀.map X := (hP_map hG).symm
  have hX0_m : Measurable (fun ω ↦ X ω 0) := (measurable_pi_apply 0).comp hX_m
  have hX1_m : Measurable (fun ω ↦ X ω 1) := (measurable_pi_apply 1).comp hX_m
  have hlaw0_P₀ : P₀.map (fun ω ↦ X ω 0) = fairCoinBit := by
    change P₀.map ((fun x : Fin 4 → Bool ↦ x 0) ∘ X) = fairCoinBit
    rw [← Measure.map_map (measurable_pi_apply 0) hX_m, ← hP_eq, hlaw0]
  have hInd01_P₀ : IndepFun (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P₀ := by
    have h := hInd01; rw [hP_eq, indepFun_map_iff hX_m (measurable_pi_apply 0)
      (measurable_pi_apply 1)] at h
    exact h
  have hnull_triple : P₀ {ω | ¬ (X ω 0 = X ω 2 ∧ X ω 0 = X ω 3)} = 0 := by
    have hcompl : P ({x : Fin 4 → Bool | x 0 = x 2 ∧ x 0 = x 3}ᶜ) = 0 := by
      have _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
      exact (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr heq1
    rw [hP_eq, Measure.map_apply hX_m MeasurableSet.of_discrete] at hcompl
    exact hcompl
  have hae02 : P₀ {ω | X ω 0 ≠ X ω 2} = 0 := by
    refine measure_mono_null (fun ω hne ↦ ?_) hnull_triple
    exact fun h ↦ hne h.1
  have hae03 : P₀ {ω | X ω 0 ≠ X ω 3} = 0 := by
    refine measure_mono_null (fun ω hne ↦ ?_) hnull_triple
    exact fun h ↦ hne h.2
  let ec : G.bidir.edgeSet := ⟨s(1, 2), by simp [G, figCounterExmADMG]⟩
  let ed : G.bidir.edgeSet := ⟨s(1, 3), by simp [G, figCounterExmADMG]⟩
  have hec_ne_ed : ec ≠ ed := fun h ↦ by
    have hs : (s((1 : Fin 4), 2) : Sym2 (Fin 4)) = s(1, 3) := congrArg Subtype.val h
    simp at hs
  have hEmptyIn0 : ∀ u : G.dir.inNeighborSet 0, False := fun ⟨u, hu⟩ ↦ by
    have hadj := Digraph.mem_inNeighborSet_iff.mp hu
    fin_cases u <;> simp [G, figCounterExmADMG] at hadj
  have hEmptyBi0 : ∀ e : {e : G.bidir.edgeSet // (0 : Fin 4) ∈ e.1}, False := by
    rintro ⟨⟨q, hq⟩, h0q⟩
    induction q using Sym2.ind with
    | _ x y => fin_cases x <;> fin_cases y <;> simp [G, figCounterExmADMG] at hq h0q
  have hin2_eq1 : ∀ u : G.dir.inNeighborSet 2, u.1 = 1 := fun ⟨u, hu⟩ ↦ by
    have hadj := Digraph.mem_inNeighborSet_iff.mp hu
    fin_cases u <;> simp [G, figCounterExmADMG] at hadj ⊢
  have hin3_eq1 : ∀ u : G.dir.inNeighborSet 3, u.1 = 1 := fun ⟨u, hu⟩ ↦ by
    have hadj := Digraph.mem_inNeighborSet_iff.mp hu
    fin_cases u <;> simp [G, figCounterExmADMG] at hadj ⊢
  have hbi2_eq_ec : ∀ e : {e : G.bidir.edgeSet // (2 : Fin 4) ∈ e.1}, e.1 = ec := by
    rintro ⟨⟨q, hq⟩, h2q⟩
    apply Subtype.ext
    induction q using Sym2.ind with
    | _ x y =>
      fin_cases x <;> fin_cases y <;> simp [G, figCounterExmADMG, ec, Sym2.eq_swap] at hq h2q ⊢
  have hbi3_eq_ed : ∀ e : {e : G.bidir.edgeSet // (3 : Fin 4) ∈ e.1}, e.1 = ed := by
    rintro ⟨⟨q, hq⟩, h3q⟩
    apply Subtype.ext
    induction q using Sym2.ind with
    | _ x y =>
      fin_cases x <;> fin_cases y <;> simp [G, figCounterExmADMG, ed, Sym2.eq_swap] at hq h3q ⊢
  let g₀ : ℰ 0 → Bool := fun ε₀ ↦
    f 0 (fun u ↦ (hEmptyIn0 u).elim) (fun e ↦ (hEmptyBi0 e).elim) ε₀
  have hg₀_m : Measurable g₀ :=
    (hf 0).comp <| (measurable_pi_iff.mpr fun u ↦ (hEmptyIn0 u).elim).prodMk <|
      (measurable_pi_iff.mpr fun e ↦ (hEmptyBi0 e).elim).prodMk measurable_id
  have hX0_eq : ∀ ω, X ω 0 = g₀ (E 0 ω) := fun ω ↦ by
    dsimp only [X, g₀]; rw [evalLatent_apply]
    congr 1
    · funext u; exact (hEmptyIn0 u).elim
    · funext e; exact (hEmptyBi0 e).elim
  let g₂ : Bool → ℋ ec × ℰ 2 → Bool := fun b p ↦
    f 2 (fun _ ↦ b) (fun e ↦ (hbi2_eq_ec e).symm ▸ p.1) p.2
  have hg₂_m : ∀ b, Measurable (g₂ b) := fun b ↦
    (hf 2).comp <| (measurable_const).prodMk <|
      (measurable_pi_iff.mpr fun e ↦
        measurable_cast_family (hbi2_eq_ec e).symm measurable_fst).prodMk measurable_snd
  have hX2_eq : ∀ ω, X ω 2 = g₂ (X ω 1) (H ec ω, E 2 ω) := fun ω ↦ by
    dsimp only [X, g₂]; rw [evalLatent_apply]
    congr 1
    · funext u; rw [hin2_eq1 u]
    · funext e; exact (cast_apply_eq (hbi2_eq_ec e).symm H ω).symm
  let g₃ : Bool → ℋ ed × ℰ 3 → Bool := fun b p ↦
    f 3 (fun _ ↦ b) (fun e ↦ (hbi3_eq_ed e).symm ▸ p.1) p.2
  have hg₃_m : ∀ b, Measurable (g₃ b) := fun b ↦
    (hf 3).comp <| (measurable_const).prodMk <|
      (measurable_pi_iff.mpr fun e ↦
        measurable_cast_family (hbi3_eq_ed e).symm measurable_fst).prodMk measurable_snd
  have hX3_eq : ∀ ω, X ω 3 = g₃ (X ω 1) (H ed ω, E 3 ω) := fun ω ↦ by
    dsimp only [X, g₃]; rw [evalLatent_apply]
    congr 1
    · funext u; rw [hin3_eq1 u]
    · funext e; exact (cast_apply_eq (hbi3_eq_ed e).symm H ω).symm
  let Uc : Ω → ℋ ec × ℰ 2 := fun ω ↦ (H ec ω, E 2 ω)
  let Ud : Ω → ℋ ed × ℰ 3 := fun ω ↦ (H ed ω, E 3 ω)
  have hZ_m : ∀ z, Measurable (exogVars E H z) := by
    rw [exogVars_def]
    rintro (v | e)
    · exact measurable_up.comp (hE v)
    · exact measurable_up.comp (hH e)
  let S₀ : Set (Fin 4 ⊕ G.bidir.edgeSet) := {.inl 0}
  let Sc : Set (Fin 4 ⊕ G.bidir.edgeSet) := {.inr ec, .inl 2}
  let Sd : Set (Fin 4 ⊕ G.bidir.edgeSet) := {.inr ed, .inl 3}
  have hdisj_0c : Disjoint S₀ Sc := by
    rw [Set.disjoint_left]; rintro _ rfl (h | h) <;> simp at h
  have hdisj_0d : Disjoint S₀ Sd := by
    rw [Set.disjoint_left]; rintro _ rfl (h | h) <;> simp at h
  have hdisj_cd : Disjoint Sc Sd := by
    rw [Set.disjoint_left]; rintro _ (rfl | rfl) (h | h)
    · exact hec_ne_ed (Sum.inr.inj h)
    · simp at h
    · simp at h
    · exact absurd (Sum.inl.inj h) (by decide)
  have evalM_inl : ∀ (S : Set (Fin 4 ⊕ G.bidir.edgeSet)) (v : Fin 4) (hv : .inl v ∈ S),
      Measurable (fun z : ∀ y : S, ExogSpace ℰ ℋ y.1 ↦ (z ⟨.inl v, hv⟩).down) :=
    fun S v hv ↦ measurable_down.comp (measurable_pi_apply (⟨.inl v, hv⟩ : S))
  have evalM_inr : ∀ (S : Set (Fin 4 ⊕ G.bidir.edgeSet)) (e : G.bidir.edgeSet) (he : .inr e ∈ S),
      Measurable (fun z : ∀ y : S, ExogSpace ℰ ℋ y.1 ↦ (z ⟨.inr e, he⟩).down) :=
    fun S e he ↦ measurable_down.comp (measurable_pi_apply (⟨.inr e, he⟩ : S))
  have hφ0_m : Measurable (fun z : ∀ x : S₀, ExogSpace ℰ ℋ x.1 ↦ g₀ (z ⟨.inl 0, rfl⟩).down) :=
    hg₀_m.comp (f := fun z : ∀ x : S₀, ExogSpace ℰ ℋ x.1 ↦ (z ⟨.inl 0, rfl⟩).down)
      (evalM_inl S₀ 0 rfl)
  have hInd_0_Uc : IndepFun (fun ω ↦ X ω 0) Uc P₀ := by
    have hcomp := (hIndep.indepFun_set S₀ Sc hdisj_0c hZ_m).comp
      (φ := fun z ↦ g₀ (z ⟨.inl 0, rfl⟩).down)
      (ψ := fun z ↦ ((z ⟨.inr ec, by simp [Sc]⟩).down, (z ⟨.inl 2, by simp [Sc]⟩).down))
      hφ0_m
      ((evalM_inr Sc ec (by simp [Sc])).prodMk (evalM_inl Sc 2 (by simp [Sc])))
    have hL : ((fun (z : ∀ x : S₀, ExogSpace ℰ ℋ x.1) ↦ g₀ (z ⟨.inl 0, rfl⟩).down) ∘
        fun ω (x : S₀) ↦ exogVars E H x.1 ω) = fun ω ↦ X ω 0 := by
      funext ω; simp [Function.comp_apply, exogVars_inl, hX0_eq]
    have hR : ((fun (z : ∀ x : Sc, ExogSpace ℰ ℋ x.1) ↦
          ((z ⟨.inr ec, by simp [Sc]⟩).down, (z ⟨.inl 2, by simp [Sc]⟩).down)) ∘
        fun ω (x : Sc) ↦ exogVars E H x.1 ω) = Uc := by
      funext ω; simp [Function.comp_apply, exogVars_inr, exogVars_inl, Uc]
    rwa [hL, hR] at hcomp
  have hInd_0_Ud : IndepFun (fun ω ↦ X ω 0) Ud P₀ := by
    have hcomp := (hIndep.indepFun_set S₀ Sd hdisj_0d hZ_m).comp
      (φ := fun z ↦ g₀ (z ⟨.inl 0, rfl⟩).down)
      (ψ := fun z ↦ ((z ⟨.inr ed, by simp [Sd]⟩).down, (z ⟨.inl 3, by simp [Sd]⟩).down))
      hφ0_m
      ((evalM_inr Sd ed (by simp [Sd])).prodMk (evalM_inl Sd 3 (by simp [Sd])))
    have hL : ((fun (z : ∀ x : S₀, ExogSpace ℰ ℋ x.1) ↦ g₀ (z ⟨.inl 0, rfl⟩).down) ∘
        fun ω (x : S₀) ↦ exogVars E H x.1 ω) = fun ω ↦ X ω 0 := by
      funext ω; simp [Function.comp_apply, exogVars_inl, hX0_eq]
    have hR : ((fun (z : ∀ x : Sd, ExogSpace ℰ ℋ x.1) ↦
          ((z ⟨.inr ed, by simp [Sd]⟩).down, (z ⟨.inl 3, by simp [Sd]⟩).down)) ∘
        fun ω (x : Sd) ↦ exogVars E H x.1 ω) = Ud := by
      funext ω; simp [Function.comp_apply, exogVars_inr, exogVars_inl, Ud]
    rwa [hL, hR] at hcomp
  have hInd_Uc_Ud : IndepFun Uc Ud P₀ := by
    have hcomp := (hIndep.indepFun_set Sc Sd hdisj_cd hZ_m).comp
      (φ := fun z ↦ ((z ⟨.inr ec, by simp [Sc]⟩).down, (z ⟨.inl 2, by simp [Sc]⟩).down))
      (ψ := fun z ↦ ((z ⟨.inr ed, by simp [Sd]⟩).down, (z ⟨.inl 3, by simp [Sd]⟩).down))
      ((evalM_inr Sc ec (by simp [Sc])).prodMk (evalM_inl Sc 2 (by simp [Sc])))
      ((evalM_inr Sd ed (by simp [Sd])).prodMk (evalM_inl Sd 3 (by simp [Sd])))
    have hL : ((fun (z : ∀ x : Sc, ExogSpace ℰ ℋ x.1) ↦
          ((z ⟨.inr ec, by simp [Sc]⟩).down, (z ⟨.inl 2, by simp [Sc]⟩).down)) ∘
        fun ω (x : Sc) ↦ exogVars E H x.1 ω) = Uc := by
      funext ω; simp [Function.comp_apply, exogVars_inr, exogVars_inl, Uc]
    have hR : ((fun (z : ∀ x : Sd, ExogSpace ℰ ℋ x.1) ↦
          ((z ⟨.inr ed, by simp [Sd]⟩).down, (z ⟨.inl 3, by simp [Sd]⟩).down)) ∘
        fun ω (x : Sd) ↦ exogVars E H x.1 ω) = Ud := by
      funext ω; simp [Function.comp_apply, exogVars_inr, exogVars_inl, Ud]
    rwa [hL, hR] at hcomp
  let Γc : Ω → Bool := fun ω ↦ g₂ false (Uc ω)
  let Γd : Ω → Bool := fun ω ↦ g₃ false (Ud ω)
  have hxor_c : P₀ {ω | X ω 1 ≠ xor (X ω 0) (Γc ω)} = 0 :=
    ae_xor_of_fairCoinBit_gate hX0_m hg₂_m hInd_0_Uc hlaw0_P₀ hX2_eq hae02
  have hxor_d : P₀ {ω | X ω 1 ≠ xor (X ω 0) (Γd ω)} = 0 :=
    ae_xor_of_fairCoinBit_gate hX0_m hg₃_m hInd_0_Ud hlaw0_P₀ hX3_eq hae03
  have hΓ_eq : P₀ {ω | Γc ω ≠ Γd ω} = 0 := by
    refine measure_mono_null (fun ω (hne : Γc ω ≠ Γd ω) ↦ ?_) (measure_union_null hxor_c hxor_d)
    by_cases hc : X ω 1 = xor (X ω 0) (Γc ω)
    · refine .inr fun hd ↦ hne ?_
      have h12 : xor (X ω 0) (Γc ω) = xor (X ω 0) (Γd ω) := hc.symm.trans hd
      revert h12
      cases X ω 0 <;> cases Γc ω <;> cases Γd ω <;> decide
    · exact .inl hc
  have hInd_Γ : IndepFun Γc Γd P₀ := hInd_Uc_Ud.comp (hg₂_m false) (hg₃_m false)
  have hprod_0 : P₀ (Γc ⁻¹' {true}) * P₀ (Γd ⁻¹' {false}) = 0 := by
    rw [← (indepFun_iff_measure_inter_preimage_eq_mul.mp hInd_Γ) _ _
      (measurableSet_singleton true) (measurableSet_singleton false)]
    refine measure_mono_null (fun ω ⟨hc, hd⟩ ↦ ?_) hΓ_eq
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hc hd
    simp [hc, hd]
  have hex_const : ∃ c₀ : Bool, P₀ {ω | X ω 1 ≠ xor (X ω 0) c₀} = 0 := by
    rcases mul_eq_zero.mp hprod_0 with hc0 | hd0
    · refine ⟨false, measure_mono_null (fun ω (hne : X ω 1 ≠ xor (X ω 0) false) ↦ ?_)
        (measure_union_null hxor_c hc0)⟩
      by_cases hcf : Γc ω = true
      · exact .inr hcf
      · refine .inl fun hx ↦ hne ?_
        rw [hx]; revert hcf; cases X ω 0 <;> cases Γc ω <;> decide
    · refine ⟨true, measure_mono_null (fun ω (hne : X ω 1 ≠ xor (X ω 0) true) ↦ ?_)
        (measure_union_null hxor_d hd0)⟩
      by_cases hdf : Γd ω = false
      · exact .inr hdf
      · refine .inl fun hx ↦ hne ?_
        rw [hx]; revert hdf; cases X ω 0 <;> cases Γd ω <;> decide
  obtain ⟨c₀, hc₀⟩ := hex_const
  have hhalf_t : P₀ ((fun ω ↦ X ω 0) ⁻¹' {true}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply hX0_m (measurableSet_singleton true), hlaw0_P₀, fairCoinBit_singleton]
  have hhalf_f : P₀ ((fun ω ↦ X ω 0) ⁻¹' {false}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply hX0_m (measurableSet_singleton false), hlaw0_P₀, fairCoinBit_singleton]
  have hhalf_ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  have hX1_tc : P₀ ((fun ω ↦ X ω 1) ⁻¹' {xor true c₀}) = 0 := by
    have h0 : P₀ (((fun ω ↦ X ω 0) ⁻¹' {false}) ∩ ((fun ω ↦ X ω 1) ⁻¹' {xor true c₀})) = 0 :=
      measure_mono_null (fun ω ⟨h0, h1⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
        change X ω 1 ≠ xor (X ω 0) c₀
        rw [h0, h1]; cases c₀ <;> decide) hc₀
    rw [(indepFun_iff_measure_inter_preimage_eq_mul.mp hInd01_P₀) _ _
      (measurableSet_singleton false) (measurableSet_singleton _), hhalf_f] at h0
    exact (mul_eq_zero.mp h0).resolve_left hhalf_ne
  have hX1_fc : P₀ ((fun ω ↦ X ω 1) ⁻¹' {xor false c₀}) = 0 := by
    have h0 : P₀ (((fun ω ↦ X ω 0) ⁻¹' {true}) ∩ ((fun ω ↦ X ω 1) ⁻¹' {xor false c₀})) = 0 :=
      measure_mono_null (fun ω ⟨h0, h1⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
        change X ω 1 ≠ xor (X ω 0) c₀
        rw [h0, h1]; cases c₀ <;> decide) hc₀
    rw [(indepFun_iff_measure_inter_preimage_eq_mul.mp hInd01_P₀) _ _
      (measurableSet_singleton true) (measurableSet_singleton _), hhalf_t] at h0
    exact (mul_eq_zero.mp h0).resolve_left hhalf_ne
  have huniv_null : P₀ Set.univ = 0 := by
    have hunion : (Set.univ : Set Ω) =
        ((fun ω ↦ X ω 1) ⁻¹' {xor true c₀}) ∪ ((fun ω ↦ X ω 1) ⁻¹' {xor false c₀}) := by
      ext ω; simp only [Set.mem_univ, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff,
        true_iff]
      cases X ω 1 <;> cases c₀ <;> decide
    rw [hunion]; exact measure_union_null hX1_tc hX1_fc
  rw [measure_univ] at huniv_null
  exact one_ne_zero huniv_null

/-! ### 2. Parameterized `(2k + 2)`-vertex family (``, ``) -/

/-- Vertex type `Fin k ⊕ Fin k ⊕ Bool` of cardinality `2 * k + 2` for the parameterized ADMG
family of ``: `.inl i` represents `y_{i+1}`, `.inr (.inl i)` represents `z_{i+1}`,
`.inr (.inr false)` represents `v`, and `.inr (.inr true)` represents `w`.

Source correspondence: `` and `` (lines 2603–2660) of
`arXiv:2106.07523v1`. -/
abbrev CompVert (k : ℕ) : Type := Fin k ⊕ Fin k ⊕ Bool

/-- Vertex type `Fin k ⊕ Fin k ⊕ Unit` of cardinality `2 * k + 1` for the district of `v` in
``: `.inl i` represents `y_{i+1}`, `.inr (.inl i)` represents `z_{i+1}`, and
`.inr (.inr ())` represents `v`.

Source correspondence: `` and `` (lines 2603–2660) of
`arXiv:2106.07523v1`. -/
abbrev CompDistrictVert (k : ℕ) : Type := Fin k ⊕ Fin k ⊕ Unit

/-- Canonical embedding of `CompDistrictVert k` (`district v`) into `CompVert k`. -/
def embedCompDistrict {k : ℕ} : CompDistrictVert k ↪ CompVert k where
  toFun
    | .inl i => .inl i
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr ()) => .inr (.inr false)
  inj' a b h := by
    rcases a with i | (i | ⟨⟩) <;> rcases b with j | (j | ⟨⟩) <;> simp_all

/-- Linear path-index equivalence `CompDistrictVert k ≃ Fin (2 * k + 1)` ordering the bidirected
tree of `` as `v (0) — y_1 (1) — ... — y_k (k) — z_k (k+1) — ... — z_1 (2k)`. -/
def compDistrictPathEquiv (k : ℕ) : CompDistrictVert k ≃ Fin (2 * k + 1) where
  toFun
    | .inr (.inr ()) => ⟨0, by omega⟩
    | .inl i => ⟨i.1 + 1, by omega⟩
    | .inr (.inl i) => ⟨2 * k - i.1, by omega⟩
  invFun m :=
    if h0 : m.1 = 0 then .inr (.inr ())
    else if hle : m.1 ≤ k then .inl ⟨m.1 - 1, by omega⟩
    else .inr (.inl ⟨2 * k - m.1, by omega⟩)
  left_inv u := by
    rcases u with i | (i | ⟨⟩)
    · have hle : i.1 + 1 ≤ k := by omega
      simp [hle]
    · have h0 : 2 * k - i.1 ≠ 0 := by omega
      have hle : ¬ (2 * k - i.1 ≤ k) := by omega
      suffices (⟨2 * k - (2 * k - i.1), by omega⟩ : Fin k) = i by simp [h0, hle, this]
      apply Fin.ext; dsimp; omega
    · simp
  right_inv m := by
    apply Fin.ext
    by_cases h0 : m.1 = 0
    · simp [h0]
    · by_cases hle : m.1 ≤ k
      · simp only [h0, hle, ↓reduceDIte]; omega
      · simp only [h0, hle, ↓reduceDIte]; omega

/-- Induced `(2k + 1)`-vertex district ADMG of ``, with directed converging forest
`y_i → z_i → v` onto `{v}` and bidirected path tree `v ↔ y_1 ↔ ... ↔ y_k ↔ z_k ↔ ... ↔ z_1`.

Source correspondence: `` and `` (lines 2603–2660) of
`arXiv:2106.07523v1`. -/
def figCompDistrict (k : ℕ) : MixedGraph (CompDistrictVert k) where
  dir := ⟨fun u₁ u₂ ↦
    (∃ i : Fin k, u₁ = .inl i ∧ u₂ = .inr (.inl i)) ∨
      (∃ i : Fin k, u₁ = .inr (.inl i) ∧ u₂ = .inr (.inr ()))⟩
  bidir :=
    { Adj := fun u₁ u₂ ↦
        (SimpleGraph.pathGraph (2 * k + 1)).Adj
          (compDistrictPathEquiv k u₁) (compDistrictPathEquiv k u₂)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.ne rfl⟩ }

/-- Full `(2k + 2)`-vertex ADMG family of ``, adjoining vertex `w`
(`.inr (.inr true)`) with the sole directed arc `w → v` (`.inr (.inr true) → .inr (.inr false)`).

Source correspondence: `` and `` (lines 2603–2660) of
`arXiv:2106.07523v1`. -/
def figCompADMG (k : ℕ) : MixedGraph (CompVert k) where
  dir := ⟨fun u₁ u₂ ↦
    (∃ i : Fin k, u₁ = .inl i ∧ u₂ = .inr (.inl i)) ∨
      (∃ i : Fin k, u₁ = .inr (.inl i) ∧ u₂ = .inr (.inr false)) ∨
      (u₁ = .inr (.inr true) ∧ u₂ = .inr (.inr false))⟩
  bidir :=
    { Adj := fun u₁ u₂ ↦
        ∃ a b : CompDistrictVert k, embedCompDistrict a = u₁ ∧ embedCompDistrict b = u₂ ∧
          (figCompDistrict k).bidir.Adj a b
      symm := ⟨fun _ _ ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, ha, hb, h⟩ ↦
        h.ne (embedCompDistrict.injective (ha.trans hb.symm))⟩ }

private instance instDecidableBidirFigCompDistrict (k : ℕ) :
    DecidableRel (figCompDistrict k).bidir.Adj :=
  fun u₁ u₂ ↦ decidable_of_iff
    ((SimpleGraph.pathGraph (2 * k + 1)).Adj
      (compDistrictPathEquiv k u₁) (compDistrictPathEquiv k u₂))
    (by simp [figCompDistrict])

/-- Decidable directed adjacency on `figCompADMG k`. -/
instance instDecidableDirFigCompADMG (k : ℕ) : DecidableRel (figCompADMG k).dir.Adj :=
  fun u₁ u₂ ↦ decidable_of_iff
    ((∃ i : Fin k, u₁ = .inl i ∧ u₂ = .inr (.inl i)) ∨
      (∃ i : Fin k, u₁ = .inr (.inl i) ∧ u₂ = .inr (.inr false)) ∨
      (u₁ = .inr (.inr true) ∧ u₂ = .inr (.inr false)))
    (by simp [figCompADMG])

/-- Decidable bidirected adjacency on `figCompADMG k`. -/
instance instDecidableBidirFigCompADMG (k : ℕ) : DecidableRel (figCompADMG k).bidir.Adj :=
  fun u₁ u₂ ↦ decidable_of_iff
    (∃ a b : CompDistrictVert k, embedCompDistrict a = u₁ ∧ embedCompDistrict b = u₂ ∧
      (SimpleGraph.pathGraph (2 * k + 1)).Adj
        (compDistrictPathEquiv k a) (compDistrictPathEquiv k b))
    (by simp [figCompADMG, figCompDistrict])

/-- Explicit characterization of the four bidirected edge families in `figCompDistrict k` (`1 ≤ k`):
`v ↔ y_1`, `y_i ↔ y_{i+1}`, `y_k ↔ z_k`, and `z_{i+1} ↔ z_i`.

Source correspondence: `` (lines 2643–2652) of `arXiv:2106.07523v1`. -/
theorem figCompDistrict_bidir_adj_iff {k : ℕ} (hk : 1 ≤ k) (u₁ u₂ : CompDistrictVert k) :
    (figCompDistrict k).bidir.Adj u₁ u₂ ↔
      (u₁ = .inr (.inr ()) ∧ u₂ = .inl ⟨0, hk⟩) ∨
      (u₂ = .inr (.inr ()) ∧ u₁ = .inl ⟨0, hk⟩) ∨
      (∃ i j : Fin k, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧ u₁ = .inl i ∧ u₂ = .inl j) ∨
      (u₁ = .inl ⟨k - 1, by omega⟩ ∧ u₂ = .inr (.inl ⟨k - 1, by omega⟩)) ∨
      (u₂ = .inl ⟨k - 1, by omega⟩ ∧ u₁ = .inr (.inl ⟨k - 1, by omega⟩)) ∨
      (∃ i j : Fin k, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
        u₁ = .inr (.inl i) ∧ u₂ = .inr (.inl j)) := by
  change (SimpleGraph.pathGraph (2 * k + 1)).Adj
      (compDistrictPathEquiv k u₁) (compDistrictPathEquiv k u₂) ↔ _
  rw [SimpleGraph.pathGraph_adj]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases u₁ with i | (i | ⟨⟩) <;> rcases u₂ with j | (j | ⟨⟩) <;>
      simp only [compDistrictPathEquiv, Equiv.coe_fn_mk] at h
    · exact .inr (.inr (.inl ⟨i, j, by omega, rfl, rfl⟩))
    · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, hj]; exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · have hi : i = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hi]; exact .inr (.inl ⟨rfl, rfl⟩)
    · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, hj]; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨i, j, by omega, rfl, rfl⟩))))
    · omega
    · have hj : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hj]; exact .inl ⟨rfl, rfl⟩
    · omega
    · omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl⟩)
    · simp [compDistrictPathEquiv]
    · simp [compDistrictPathEquiv]
    · simp only [compDistrictPathEquiv, Equiv.coe_fn_mk]; omega
    · simp only [compDistrictPathEquiv, Equiv.coe_fn_mk]; omega
    · simp only [compDistrictPathEquiv, Equiv.coe_fn_mk]; omega
    · simp only [compDistrictPathEquiv, Equiv.coe_fn_mk]; omega

private def candCompSet {k : ℕ} (f : Fin k → Fin 3) : Set (CompDistrictVert k) :=
  {u | match u with
    | .inl i => 1 ≤ (f i).1
    | .inr (.inl i) => (f i).1 = 2
    | .inr (.inr ()) => False}

private lemma figCompDistrict_reflTransGen_iff {k : ℕ} {x y : CompDistrictVert k} :
    ReflTransGen (figCompDistrict k).dir.Adj x y ↔
      x = y ∨ (∃ i : Fin k, x = .inl i ∧ (y = .inr (.inl i) ∨ y = .inr (.inr ()))) ∨
        (∃ i : Fin k, x = .inr (.inl i) ∧ y = .inr (.inr ())) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · rcases ih with rfl | ⟨i, _, hbi⟩ | ⟨i, _, hbi⟩
        · exact .inr (.inl ⟨j, rfl, .inl rfl⟩)
        · simp at hbi
        · simp at hbi
      · rcases ih with rfl | ⟨i, rfl, hbi⟩ | ⟨i, _, hbi⟩
        · exact .inr (.inr ⟨j, rfl, rfl⟩)
        · rcases hbi with _ | h
          · exact .inr (.inl ⟨i, rfl, .inr rfl⟩)
          · simp at h
        · simp at hbi
  · rintro (rfl | ⟨i, rfl, rfl | rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact .refl
    · exact .single (.inl ⟨i, rfl, rfl⟩)
    · exact ReflTransGen.tail (r := (figCompDistrict k).dir.Adj)
        (ReflTransGen.single (r := (figCompDistrict k).dir.Adj) (.inl ⟨i, rfl, rfl⟩))
        (.inr ⟨i, rfl, rfl⟩)
    · exact .single (.inr ⟨i, rfl, rfl⟩)

/-- **Exponential candidate count and unique almost-encapsulated hull on ``**:
for every `k ≥ 1`, `(figCompDistrict k).bidir` is a spanning tree, `(figCompDistrict k).dir` is a
converging forest onto `{v}`, there are `3 ^ k - 1` nonempty ancestral candidate hulls
`ancestors A` (`A ⊆ {v}ᶜ`), and `ancestors {z_1, ..., z_k}` (`= {v}ᶜ`) is the **unique** candidate
among all `3 ^ k - 1` that satisfies `IsAlmostEncapsulated`.

Source correspondence: `` and `` (lines 2605–2611 and 2615–2660)
of `arXiv:2106.07523v1`. -/
theorem figCompDistrict_search_complexity {k : ℕ} (hk : 1 ≤ k) :
    let H := figCompDistrict k
    let v₀ : CompDistrictVert k := .inr (.inr ())
    let Z : Set (CompDistrictVert k) := Set.range fun i : Fin k ↦ Sum.inr (Sum.inl i)
    H.IsADMG ∧
      H.bidir.IsTree ∧
      IsConvergingForest H.dir {v₀} ∧
      Nat.card {D : Set (CompDistrictVert k) |
        ∃ A ⊆ ({v₀}ᶜ : Set (CompDistrictVert k)), A.Nonempty ∧ D = H.ancestors A} = 3 ^ k - 1 ∧
      IsAlmostEncapsulated H (H.ancestors Z) ∧
      (∀ A : Set (CompDistrictVert k), A.Nonempty → A ⊆ ({v₀}ᶜ : Set (CompDistrictVert k)) →
        (IsAlmostEncapsulated H (H.ancestors A) ↔ H.ancestors A = H.ancestors Z)) := by
  intro H v₀ Z
  let rk : CompDistrictVert k → ℕ
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr ()) => 2
  have hacyc : H.dir.IsAcyclic := isAcyclic_of_rank_type rk fun u₁ u₂ h ↦ by
    rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> simp [rk]
  have hadmg : H.IsADMG := isADMG_iff.mpr hacyc
  let isoPath : H.bidir ≃g SimpleGraph.pathGraph (2 * k + 1) :=
    { toFun := compDistrictPathEquiv k
      invFun := (compDistrictPathEquiv k).symm
      left_inv := (compDistrictPathEquiv k).left_inv
      right_inv := (compDistrictPathEquiv k).right_inv
      map_rel_iff' := .rfl }
  have htree : H.bidir.IsTree :=
    isoPath.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one (2 * k))
  have hF : IsConvergingForest H.dir {v₀} := by
    refine isConvergingForest_iff_of_finite.mpr ⟨hacyc, fun b hb ↦ ?_, fun u hu ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hb with rfl
      ext w; simp [Digraph.mem_outNeighborSet_iff, H, figCompDistrict, v₀]
    · rcases u with i | (i | ⟨⟩)
      · refine ⟨.inr (.inl i), .inl ⟨i, rfl, rfl⟩, fun w hw ↦ ?_⟩
        rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, -⟩
        · rw [Sum.inl.inj hj]
        · simp at hj
      · refine ⟨v₀, .inr ⟨i, rfl, rfl⟩, fun w hw ↦ ?_⟩
        rcases hw with ⟨j, hj, -⟩ | ⟨_, _, rfl⟩
        · simp at hj
        · rfl
      · exact (hu rfl).elim
  -- Candidate set bijection with `{f : Fin k → Fin 3 // f ≠ 0}`
  have hcand_inj : Function.Injective (candCompSet (k := k)) := fun f g hfg ↦ by
    funext i
    have hy := Set.ext_iff.mp hfg (.inl i)
    have hz := Set.ext_iff.mp hfg (.inr (.inl i))
    simp only [candCompSet, Set.mem_ofPred_eq] at hy hz
    apply Fin.ext; omega
  have hcand_empty_iff : ∀ f : Fin k → Fin 3, candCompSet f = ∅ ↔ f = fun _ ↦ 0 := fun f ↦ by
    refine ⟨fun he ↦ funext fun i ↦ ?_, fun hf ↦ ?_⟩
    · have hy : ¬ (1 ≤ (f i).1) := by
        simpa [candCompSet] using Set.ext_iff.mp he (.inl i)
      apply Fin.ext; dsimp; omega
    · subst hf; ext u; rcases u with i | (i | ⟨⟩) <;> simp [candCompSet]
  have hcand_anc : ∀ f : Fin k → Fin 3,
      candCompSet f ⊆ ({v₀}ᶜ : Set (CompDistrictVert k)) ∧
        H.ancestors (candCompSet f) = candCompSet f := fun f ↦ by
    refine ⟨fun u hu hv ↦ by subst hv; simp [candCompSet, v₀] at hu,
      Subset.antisymm (fun u hu ↦ ?_) (H.subset_ancestors _)⟩
    obtain ⟨w, hw, huw⟩ := H.mem_ancestors_iff.mp hu
    rw [figCompDistrict_reflTransGen_iff] at huw
    rcases huw with rfl | ⟨i, rfl, rfl | rfl⟩ | ⟨i, rfl, rfl⟩
    · exact hw
    · simp only [candCompSet, Set.mem_ofPred_eq] at hw ⊢; omega
    · simp [candCompSet] at hw
    · simp [candCompSet] at hw
  have hanc_eq_cand : ∀ A : Set (CompDistrictVert k), A ⊆ ({v₀}ᶜ : Set (CompDistrictVert k)) →
      ∃ f : Fin k → Fin 3, H.ancestors A = candCompSet f := fun A hAsub ↦ by
    classical
    refine ⟨fun i ↦ if Sum.inr (Sum.inl i) ∈ A then 2 else if Sum.inl i ∈ A then 1 else 0, ?_⟩
    ext u
    rw [H.mem_ancestors_iff]
    rcases u with i | (i | ⟨⟩)
    · simp only [candCompSet, Set.mem_ofPred_eq, H, figCompDistrict_reflTransGen_iff]
      by_cases hz : Sum.inr (Sum.inl i) ∈ A
      · simp only [hz, ↓reduceIte]; exact ⟨fun _ ↦ by decide,
          fun _ ↦ ⟨.inr (.inl i), hz, .inr (.inl ⟨i, rfl, .inl rfl⟩)⟩⟩
      · by_cases hy : Sum.inl i ∈ A
        · simp only [hz, ↓reduceIte, hy]; exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨.inl i, hy, .inl rfl⟩⟩
        · simp only [hz, ↓reduceIte, hy]; refine ⟨fun ⟨w, hwA, h⟩ ↦ ?_, fun h ↦ by omega⟩
          rcases h with rfl | ⟨j, hj, rfl | rfl⟩ | ⟨j, hj, -⟩
          · exact (hy hwA).elim
          · cases Sum.inl.inj hj; exact (hz hwA).elim
          · exact (hAsub hwA rfl).elim
          · simp at hj
    · simp only [candCompSet, Set.mem_ofPred_eq, H, figCompDistrict_reflTransGen_iff]
      by_cases hz : Sum.inr (Sum.inl i) ∈ A
      · simp only [hz, ↓reduceIte]; exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨.inr (.inl i), hz, .inl rfl⟩⟩
      · by_cases hy : Sum.inl i ∈ A
        · simp only [hz, ↓reduceIte, hy]; refine ⟨fun ⟨w, hwA, h⟩ ↦ ?_, fun h ↦ by omega⟩
          rcases h with rfl | ⟨j, hj, -⟩ | ⟨_, _, rfl⟩
          · exact (hz hwA).elim
          · simp at hj
          · exact (hAsub hwA rfl).elim
        · simp only [hz, ↓reduceIte, hy]; refine ⟨fun ⟨w, hwA, h⟩ ↦ ?_, fun h ↦ by omega⟩
          rcases h with rfl | ⟨j, hj, -⟩ | ⟨_, _, rfl⟩
          · exact (hz hwA).elim
          · simp at hj
          · exact (hAsub hwA rfl).elim
    · simp only [candCompSet, Set.mem_ofPred_eq, iff_false]
      rintro ⟨w, hwA, hw⟩
      rw [figCompDistrict_reflTransGen_iff] at hw
      rcases hw with rfl | ⟨i, hi, -⟩ | ⟨i, hi, -⟩
      · exact hAsub hwA rfl
      · simp at hi
      · simp at hi
  let CandType := {D : Set (CompDistrictVert k) |
    ∃ A ⊆ ({v₀}ᶜ : Set (CompDistrictVert k)), A.Nonempty ∧ D = H.ancestors A}
  have hcard_cand : Nat.card CandType = 3 ^ k - 1 := by
    classical
    let eCand : {f : Fin k → Fin 3 // f ≠ fun _ ↦ 0} ≃ CandType :=
      Equiv.ofBijective
        (fun f ↦ ⟨candCompSet f.1, candCompSet f.1, (hcand_anc f.1).1,
          Set.nonempty_iff_ne_empty.mpr ((hcand_empty_iff f.1).not.mpr f.2),
          (hcand_anc f.1).2.symm⟩)
        ⟨fun a b h ↦ Subtype.ext (hcand_inj (congrArg Subtype.val h)),
          fun ⟨D, A, hAsub, hAne, hDA⟩ ↦ by
            obtain ⟨f, hf⟩ := hanc_eq_cand A hAsub
            have hf0 : f ≠ fun _ ↦ 0 := fun h0 ↦ by
              have hem : candCompSet f = ∅ := (hcand_empty_iff f).mpr h0
              obtain ⟨x, hxA⟩ := hAne
              have hxD : x ∈ candCompSet f := hf ▸ H.subset_ancestors A hxA
              rw [hem] at hxD; exact hxD
            exact ⟨⟨f, hf0⟩, Subtype.ext (hf.symm.trans hDA.symm)⟩⟩
    rw [← Nat.card_congr eCand, Nat.card_eq_fintype_card]
    have hcard_compl := Finset.card_compl ({fun _ : Fin k ↦ (0 : Fin 3)} : Finset (Fin k → Fin 3))
    rw [Finset.card_singleton, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
      Fintype.card_fin] at hcard_compl
    have hbij : Fintype.card {f : Fin k → Fin 3 // f ≠ fun _ ↦ 0} =
        (({fun _ : Fin k ↦ (0 : Fin 3)} : Finset (Fin k → Fin 3))ᶜ).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, by simp [x.2]⟩
          invFun := fun x ↦ ⟨x.1, fun h ↦ Finset.mem_compl.mp x.2 (Finset.mem_singleton.mpr h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hbij, hcard_compl]
  have hancZ : H.ancestors Z = ({v₀}ᶜ : Set (CompDistrictVert k)) := by
    ext u
    rw [H.mem_ancestors_iff]
    rcases u with i | (i | ⟨⟩)
    · refine iff_of_true ⟨.inr (.inl i), ⟨i, rfl⟩, .single (.inl ⟨i, rfl, rfl⟩)⟩ ?_
      simp [v₀]
    · refine iff_of_true ⟨.inr (.inl i), ⟨i, rfl⟩, .refl⟩ ?_
      simp [v₀]
    · refine iff_of_false ?_ (by simp [v₀])
      rintro ⟨w, ⟨i, rfl⟩, hw⟩
      rw [figCompDistrict_reflTransGen_iff] at hw
      simp at hw
  have hencZ : IsAlmostEncapsulated H (H.ancestors Z) := by
    have hconn0 : (H.induce ({v₀} : Set (CompDistrictVert k))).bidir.Connected :=
      { nonempty := ⟨⟨v₀, rfl⟩⟩
        preconnected := fun a b ↦ Subsingleton.elim a b ▸ .refl a }
    have h := isAlmostEncapsulated_compl_of_isTree_induce htree ⟨v₀, rfl⟩ hconn0
    rwa [hancZ]
  have huniqZ : ∀ A : Set (CompDistrictVert k), A.Nonempty →
      A ⊆ ({v₀}ᶜ : Set (CompDistrictVert k)) → IsAlmostEncapsulated H (H.ancestors A) →
      H.ancestors A = H.ancestors Z := by
    intro A hAne hAsub hencA
    let D := H.ancestors A
    have hDB : D ⊆ Set.univ \ {v₀} :=
      ancestors_subset_sdiff_of_isConvergingForest hF fun x hx ↦ ⟨trivial, hAsub hx⟩
    have hv₀Dc : v₀ ∈ Dᶜ := fun hvD ↦ (hDB hvD).2 rfl
    have hconnDc : (H.bidir.induce Dᶜ).Connected := by
      have htrDc := isTree_bidir_induce_compl_of_isAlmostEncapsulated htree ⟨v₀, hv₀Dc⟩ hencA
      rw [H.bidir_induce] at htrDc
      exact htrDc.connected
    have hancD : H.dir.IsAncestralSet D := by
      change H.dir.IsAncestralSet (H.ancestors A)
      rw [H.ancestors_def]; exact H.dir.isAncestralSet_ancestorSet A
    -- Transport `Dᶜ` to `pathGraph (2 * k + 1)` to deduce upward-closure on path indices
    let S_idx : Set (Fin (2 * k + 1)) := {m | (compDistrictPathEquiv k).symm m ∈ D}
    have h0_not_S : (⟨0, by omega⟩ : Fin (2 * k + 1)) ∉ S_idx := by
      change (compDistrictPathEquiv k).symm ⟨0, by omega⟩ ∉ D
      have hsymm0 : (compDistrictPathEquiv k).symm ⟨0, by omega⟩ = v₀ := by
        simp [compDistrictPathEquiv, v₀]
      rw [hsymm0]; exact hv₀Dc
    have hupward : ∀ {a b : Fin (2 * k + 1)}, a.1 ≤ b.1 → a ∈ S_idx → b ∈ S_idx := by
      intro a b hab haS
      by_contra hbS
      rcases eq_or_lt_of_le hab with heq | hlt
      · exact hbS ((Fin.ext heq) ▸ haS)
      have hv_in : v₀ ∈ Dᶜ := hv₀Dc
      have hb_in : (compDistrictPathEquiv k).symm b ∈ Dᶜ := hbS
      obtain ⟨p⟩ := hconnDc.preconnected ⟨v₀, hv_in⟩ ⟨(compDistrictPathEquiv k).symm b, hb_in⟩
      have hwalk_lt : ∀ {x y : ↥(Dᶜ)}, (H.bidir.induce Dᶜ).Walk x y →
          (compDistrictPathEquiv k x.1).1 < a.1 → (compDistrictPathEquiv k y.1).1 < a.1 := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x w y hadj _ ih =>
          intro hx_lt
          apply ih
          have hstep : (compDistrictPathEquiv k x.1).1 + 1 = (compDistrictPathEquiv k w.1).1 ∨
              (compDistrictPathEquiv k w.1).1 + 1 = (compDistrictPathEquiv k x.1).1 :=
            SimpleGraph.pathGraph_adj.mp hadj
          have hw_ne : compDistrictPathEquiv k w.1 ≠ a := fun hwa ↦ by
            have hw_eq : w.1 = (compDistrictPathEquiv k).symm a := by
              rw [← hwa, Equiv.symm_apply_apply]
            exact w.2 (hw_eq ▸ haS)
          have hw_val_ne : (compDistrictPathEquiv k w.1).1 ≠ a.1 :=
            fun hv ↦ hw_ne (Fin.ext hv)
          omega
      have hv_idx : (compDistrictPathEquiv k v₀).1 = 0 := by simp [compDistrictPathEquiv, v₀]
      have ha_pos : 0 < a.1 :=
        Nat.pos_of_ne_zero fun ha0 ↦ h0_not_S ((Fin.ext ha0 : a = ⟨0, by omega⟩) ▸ haS)
      have hb_lt := hwalk_lt p (hv_idx ▸ ha_pos)
      rw [Equiv.apply_symm_apply] at hb_lt
      omega
    obtain ⟨u₀, hu₀A⟩ := hAne
    have hu₀D : u₀ ∈ D := H.subset_ancestors A hu₀A
    let m₀ := compDistrictPathEquiv k u₀
    have hm₀S : m₀ ∈ S_idx := by
      change (compDistrictPathEquiv k).symm (compDistrictPathEquiv k u₀) ∈ D
      rwa [Equiv.symm_apply_apply]
    have h2k_S : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) ∈ S_idx :=
      hupward (Nat.le_of_lt_succ m₀.2) hm₀S
    have hz0_eq : (compDistrictPathEquiv k).symm ⟨2 * k, by omega⟩ = .inr (.inl ⟨0, hk⟩) := by
      have h0 : 2 * k ≠ 0 := by omega
      have hle : ¬ (2 * k ≤ k) := by omega
      simp [compDistrictPathEquiv, h0, hle]
    have hz0_D : (.inr (.inl ⟨0, hk⟩) : CompDistrictVert k) ∈ D := hz0_eq ▸ h2k_S
    have hy0_D : (.inl ⟨0, hk⟩ : CompDistrictVert k) ∈ D :=
      hancD (.inl ⟨⟨0, hk⟩, rfl, rfl⟩) hz0_D
    have h1_S : (⟨1, by omega⟩ : Fin (2 * k + 1)) ∈ S_idx := by
      change (compDistrictPathEquiv k).symm ⟨1, by omega⟩ ∈ D
      have hy0_eq : (compDistrictPathEquiv k).symm ⟨1, by omega⟩ = .inl ⟨0, hk⟩ := by
        simp [compDistrictPathEquiv, hk]
      rwa [hy0_eq]
    rw [hancZ]
    refine Subset.antisymm (fun x hxD hv ↦ hv₀Dc (hv ▸ hxD)) fun x hx_ne ↦ ?_
    have hm_ge1 : 1 ≤ (compDistrictPathEquiv k x).1 := by
      rcases x with i | (i | ⟨⟩)
      · simp [compDistrictPathEquiv]
      · simp only [compDistrictPathEquiv, Equiv.coe_fn_mk]; omega
      · exact (hx_ne rfl).elim
    have hxS := hupward hm_ge1 h1_S
    change (compDistrictPathEquiv k).symm (compDistrictPathEquiv k x) ∈ D at hxS
    rwa [Equiv.symm_apply_apply] at hxS
  exact ⟨hadmg, htree, hF, hcard_cand, hencZ, fun A hne hsub ↦
    ⟨huniqZ A hne hsub, fun heq ↦ heq ▸ hencZ⟩⟩

/-- **Linear-time `algMini1` recovery on ``**: for every `k ≥ 1`, `figCompADMG k`
is a `(2k + 2)`-vertex ADMG in which `w` lies outside `district v`, `algMini1` (`else` branch)
returns `{v, w}` in `≤ 10 * (2 * k + 2) + 2` elementary steps without exponential search, and
`figCompADMG k` realizes `X_v = X_w` independently of all `2k` remaining variables.

Source correspondence: `` and `` (lines 2612–2614 and 2615–2660)
of `arXiv:2106.07523v1`. -/
theorem figCompADMG_algMini1_spec {k : ℕ} (hk : 1 ≤ k) :
    let v : CompVert k := .inr (.inr false)
    let w : CompVert k := .inr (.inr true)
    (figCompADMG k).IsADMG ∧
      Fintype.card (CompVert k) = 2 * k + 2 ∧
      (figCompADMG k).district v = Set.range embedCompDistrict ∧
      w ∉ (figCompADMG k).district v ∧
      (∃ hTv : ((figCompADMG k).induce ((figCompADMG k).district v)).bidir.IsTree,
        algMini1 hTv w = ({v, w} : Set (CompVert k)) ∧
          algMiniStepCount hTv w ≤ 10 * (2 * k + 2) + 2) ∧
      RealizesEqualIndep (figCompADMG k) Bool fairCoinBit v w := by
  intro v w
  let G := figCompADMG k
  let rk : CompVert k → ℕ
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr true) => 1
    | .inr (.inr false) => 2
  have hacyc : G.dir.IsAcyclic := isAcyclic_of_rank_type rk fun u₁ u₂ h ↦ by
    rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rk]
  have hadmg : G.IsADMG := isADMG_iff.mpr hacyc
  have hcard : Fintype.card (CompVert k) = 2 * k + 2 := by
    simp only [CompVert, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; omega
  have hiso_w : ∀ z : CompVert k, ¬ G.bidir.Adj w z := by
    rintro z ⟨a, _, ha, -, -⟩
    let isW : CompVert k → Bool
      | .inr (.inr b) => b
      | _ => false
    have hfalse : isW (embedCompDistrict a) = false := by rcases a with _ | (_ | ⟨⟩) <;> rfl
    exact Bool.false_ne_true (hfalse.symm.trans (congrArg isW ha))
  have hw_not_dist : w ∉ G.district v := fun hw ↦ by
    have heq := eq_of_reachable_isolated hiso_w (G.mem_district_iff.mp hw).symm
    simp [v, w] at heq
  have htree_dist0 : (figCompDistrict k).bidir.IsTree :=
    (figCompDistrict_search_complexity hk).2.1
  have hdist_v : G.district v = Set.range embedCompDistrict := by
    ext u
    rw [G.mem_district_iff]
    refine ⟨fun hr ↦ ?_, ?_⟩
    · rcases u with i | (i | b)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr (.inl i), rfl⟩
      · cases b
        · exact ⟨.inr (.inr ()), rfl⟩
        · exact (hw_not_dist (G.mem_district_iff.mpr hr)).elim
    · rintro ⟨a, rfl⟩
      obtain ⟨p⟩ := htree_dist0.connected (.inr (.inr ())) a
      have liftW : ∀ {x y : CompDistrictVert k}, (figCompDistrict k).bidir.Walk x y →
          G.bidir.Reachable (embedCompDistrict x) (embedCompDistrict y) := fun q ↦ by
        induction q with
        | nil => exact .refl _
        | @cons x z y hadj _ ih =>
          have hadjG : G.bidir.Adj (embedCompDistrict x) (embedCompDistrict z) :=
            ⟨x, z, rfl, rfl, hadj⟩
          exact hadjG.reachable.trans ih
      exact liftW p
  let toDist : CompDistrictVert k → G.district v := fun a ↦
    ⟨embedCompDistrict a, hdist_v ▸ ⟨a, rfl⟩⟩
  let fromDist : G.district v → CompDistrictVert k := fun u ↦
    match hu : u.1 with
    | .inl i => .inl i
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr false) => .inr (.inr ())
    | .inr (.inr true) => False.elim (hw_not_dist (by simpa [hu, w] using u.2))
  let isoDist : (G.induce (G.district v)).bidir ≃g (figCompDistrict k).bidir :=
    { toFun := fromDist
      invFun := toDist
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        rcases u with i | (i | b)
        · rfl
        · rfl
        · cases b
          · rfl
          · exact (hw_not_dist hu).elim
      right_inv := fun a ↦ by rcases a with i | (i | ⟨⟩) <;> rfl
      map_rel_iff' := by
        rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        change (figCompDistrict k).bidir.Adj (fromDist ⟨u₁, hu₁⟩) (fromDist ⟨u₂, hu₂⟩) ↔ _
        rw [G.bidir_induce]
        have h1 : embedCompDistrict (fromDist ⟨u₁, hu₁⟩) = u₁ := by
          rcases u₁ with i | (i | b)
          · rfl
          · rfl
          · cases b
            · rfl
            · exact (hw_not_dist hu₁).elim
        have h2 : embedCompDistrict (fromDist ⟨u₂, hu₂⟩) = u₂ := by
          rcases u₂ with i | (i | b)
          · rfl
          · rfl
          · cases b
            · rfl
            · exact (hw_not_dist hu₂).elim
        refine ⟨fun hadj ↦ ⟨_, _, h1, h2, hadj⟩, fun ⟨a, b, ha, hb, hadj⟩ ↦ ?_⟩
        dsimp at ha hb
        rw [embedCompDistrict.injective (h1.trans ha.symm),
          embedCompDistrict.injective (h2.trans hb.symm)]
        exact hadj }
  have hTv : (G.induce (G.district v)).bidir.IsTree := isoDist.isTree_iff.mpr htree_dist0
  have hdesc_vw : G.descendants ({v, w} : Set (CompVert k)) = ({v, w} : Set (CompVert k)) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (G.subset_descendants _)
    obtain ⟨u, hu, hux⟩ := G.mem_descendants_iff.mp hx
    have hstep : ∀ {a b : CompVert k}, ReflTransGen G.dir.Adj a b →
        (a = v ∨ a = w) → (b = v ∨ b = w) := by
      intro a b h
      induction h with
      | refl => exact id
      | @tail m c _ hmc ih =>
        intro ha
        rcases ih ha with rfl | rfl <;>
          (rcases hmc with ⟨i, hm, -⟩ | ⟨i, hm, -⟩ | ⟨hm, rfl⟩ <;> simp [v, w] at hm ⊢)
    exact Set.mem_insert_iff.mpr (hstep hux (by simpa using hu))
  have halg : algMini1 hTv w = ({v, w} : Set (CompVert k)) := by
    rw [algMini1_of_notMem_district hTv hw_not_dist]
    have hpath₀ : ∀ x ∈ ({v, w} : Set (CompVert k)),
        districtPathVertices hTv x ⊆ ({v, w} : Set (CompVert k)) := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxw
      · rw [districtPathVertices_of_mem hTv (G.self_mem_district v)]
        simp [treePathVertices_self]
      · rcases Set.mem_singleton_iff.mp hxw with rfl
        rw [districtPathVertices_of_notMem hTv hw_not_dist]; exact Set.empty_subset _
    obtain ⟨hsub, -, -, hmin⟩ := algMiniLoop_properties hTv hpath₀
    exact Subset.antisymm (hmin ({v, w} : Set (CompVert k)) Subset.rfl hdesc_vw hpath₀) hsub
  -- Edge bounds `arcCount ≤ 2k + 1` and `bidir.edgeFinset.card ≤ 2k + 1`
  have harc : (figCompADMG k).dir.arcCount ≤ Fintype.card (CompVert k) - 1 := by
    rw [arcCount_eq_sum_card_filter, hcard]
    have hout : ∀ u : CompVert k,
        (Finset.univ.filter (fun z ↦ (figCompADMG k).dir.Adj u z)).card =
          if u ≠ v then 1 else 0 := fun u ↦ by
      rcases u with i | (i | b)
      · have hset : Finset.univ.filter (fun z ↦ (figCompADMG k).dir.Adj (.inl i) z) =
            {.inr (.inl i)} := by
          ext z; simp [figCompADMG]
        simp [hset, v]
      · have hset : Finset.univ.filter (fun z ↦ (figCompADMG k).dir.Adj (.inr (.inl i)) z) =
            {v} := by
          ext z; simp [figCompADMG, v]
        simp [hset, v]
      · cases b
        · have hset : Finset.univ.filter (fun z ↦ (figCompADMG k).dir.Adj v z) = ∅ := by
            ext z; simp [figCompADMG, v]
          simp [hset, v]
        · have hset : Finset.univ.filter (fun z ↦ (figCompADMG k).dir.Adj w z) = {v} := by
            ext z; simp [figCompADMG, v, w]
          simp [hset, v, w]
    simp_rw [hout]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hnot : v ∉ Finset.univ.filter (fun x : CompVert k ↦ x ≠ v) := by simp
    have hlt : (Finset.univ.filter fun x : CompVert k ↦ x ≠ v).card <
        Fintype.card (CompVert k) :=
      Finset.card_lt_card ⟨Finset.subset_univ _, fun hall ↦ hnot (hall (Finset.mem_univ v))⟩
    omega
  have hbi_card : (figCompADMG k).bidir.edgeFinset.card ≤ Fintype.card (CompVert k) - 1 := by
    have htree_card : (figCompDistrict k).bidir.edgeFinset.card = 2 * k := by
      have hc := card_edgeFinset_of_isTree htree_dist0
      simp only [CompDistrictVert, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hc
      omega
    let mapEdge : Sym2 (CompDistrictVert k) → Sym2 (CompVert k) := Sym2.map embedCompDistrict
    have hsub_img : (figCompADMG k).bidir.edgeFinset ⊆
        (figCompDistrict k).bidir.edgeFinset.image mapEdge := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨a, b, rfl, rfl, hab⟩ := he
        refine Finset.mem_image.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩
    have hle_img := (Finset.card_le_card hsub_img).trans Finset.card_image_le
    rw [htree_card] at hle_img
    rw [hcard]
    omega
  have hsteps : algMiniStepCount hTv w ≤ 10 * (2 * k + 2) + 2 := by
    rw [← hcard]
    exact algMiniStepCount_le hTv harc hbi_card fun hw ↦ (hw_not_dist hw).elim
  have hadj_wv : G.Adj w v :=
    MixedGraph.adj_iff.mpr ⟨by simp [v, w], .inl (.inr (.inr ⟨rfl, rfl⟩))⟩
  have hreal : RealizesEqualIndep G Bool fairCoinBit v w :=
    (realizesEqualIndep_bool_of_denselyConnected hadmg hadj_wv.denselyConnected).symm
  exact ⟨hadmg, hcard, hdist_v, hw_not_dist, ⟨hTv, halg, hsteps⟩, hreal⟩

end Papers.arxiv_2106_07523
