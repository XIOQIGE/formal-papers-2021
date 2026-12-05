module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milena Mihail, Thorben Tröbst, "Online
   Matching with High Probability", arXiv:2112.07228, https://arxiv.org/abs/2112.07228. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07228.FullyOnlineMatching.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fully Online Matching Concentration (Theorem `thm:fom_concentration`)

This module completes Section 3 (`sec:fully_online_matching`) and Theorem 2
(`thm:fom_concentration`, `main.tex:117–124`) of Milena Mihail and Thorben Tröbst,
*Online Matching with High Probability* (`arXiv:2112.07228`).

## Main definitions

* `Papers.arxiv_2112_07228.fomExpectedMatchingSize`: expected matching size of Algorithm 3.
* `Papers.arxiv_2112_07228.fomCompetitiveRatio`: the competitive ratio `ρ` of Fully Online
  Ranking.

## Main results

* `Papers.arxiv_2112_07228.half_le_fomCompetitiveRatio`,
  `Papers.arxiv_2112_07228.fomCompetitiveRatio_le_one`, and
  `Papers.arxiv_2112_07228.fomCompetitiveRatio_mul_le`.
* `Papers.arxiv_2112_07228.fom_concentration` and
  `Papers.arxiv_2112_07228.fom_concentration_of_competitive` (Theorem `thm:fom_concentration`,
  `main.tex:117–124`): if `G` admits a matching of size `n`, then for every `α > 0`,
  `P[|M| < (ρ - α) * n] < exp (-α^2 * n)`.
-/

public section

namespace Papers.arxiv_2112_07228

open MeasureTheory Finset

/-- Two departure lists with the same elements and the same strict `departureTime` order are
equal. -/
private theorem eq_of_nodup_pairwise_lt {V : Type*} (t : V → ℕ)
    {l₁ l₂ : List V} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hpw₁ : l₁.Pairwise (fun u v => t u < t v))
    (hpw₂ : l₂.Pairwise (fun u v => t u < t v))
    (hmem : ∀ v, v ∈ l₁ ↔ v ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have hab : a = b := by
        by_contra hne
        have ha_in : a ∈ bs :=
          (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
        have hb_in : b ∈ as :=
          (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
        have h1 : t a < t b := (List.pairwise_cons.mp hpw₁).1 b hb_in
        have h2 : t b < t a := (List.pairwise_cons.mp hpw₂).1 a ha_in
        exact lt_asymm h1 h2
      subst hab
      congr 1
      have hnda := List.nodup_cons.mp hnd₁
      have hndb := List.nodup_cons.mp hnd₂
      refine ih hnda.2 hndb.2 (List.pairwise_cons.mp hpw₁).2 (List.pairwise_cons.mp hpw₂).2
        fun v => ?_
      constructor
      · intro hv
        have hne : v ≠ a := fun h => hnda.1 (h ▸ hv)
        exact (List.mem_cons.mp ((hmem v).mp (List.mem_cons_of_mem a hv))).resolve_left hne
      · intro hv
        have hne : v ≠ a := fun h => hndb.1 (h ▸ hv)
        exact (List.mem_cons.mp ((hmem v).mpr (List.mem_cons_of_mem a hv))).resolve_left hne

/-- The departure order of `inst.induce T` mapped into `V` equals `inst.departureOrder` filtered to
`T`. -/
private theorem map_val_departureOrder_induce {V : Type*} [Fintype V] [DecidableEq V]
    (inst : FOMInstance V) (T : Finset V) :
    (inst.induce T).departureOrder.map Subtype.val =
      inst.departureOrder.filter (fun v => decide (v ∈ T)) := by
  refine eq_of_nodup_pairwise_lt inst.departureTime ?_ ?_ ?_ ?_ ?_
  · exact (inst.induce T).nodup_departureOrder.map Subtype.val_injective
  · exact inst.nodup_departureOrder.filter _
  · exact List.pairwise_map.mpr
      ((inst.induce T).pairwise_departureOrder.imp fun h => by
        simpa only [FOMInstance.induce_departureTime] using h)
  · exact inst.pairwise_departureOrder.filter _
  · intro v
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, FOMInstance.mem_departureOrder,
      true_and]
    constructor
    · rintro ⟨⟨u, huT⟩, rfl⟩; exact huT
    · intro hvT; exact ⟨⟨v, hvT⟩, rfl⟩

/-- `fomRankingSize` is almost everywhere independent of the tie-breaker `ord`. -/
private theorem fomRankingSize_congr_ord_ae {V : Type*} [Fintype V]
    (inst : FOMInstance V) (ord₁ ord₂ : V ≃ Fin (Fintype.card V)) :
    fomRankingSize inst ord₁ =ᵐ[uniformCube V] fomRankingSize inst ord₂ := by
  filter_upwards [ae_injective_uniformCube (ι := V)] with x hx
  rw [fomRankingSize_eq_length, fomRankingSize_eq_length,
    fomRankingPairs_congr_ord inst ord₁ ord₂ x hx]

/-- Expected matching size of Fully Online Ranking (Algorithm 3) on `inst`. -/
noncomputable def fomExpectedMatchingSize {V : Type*} [Fintype V]
    (inst : FOMInstance V) : ℝ :=
  ∫ x, fomRankingSize inst (Fintype.equivFin V) x ∂uniformCube V

theorem integral_fomRankingSize_eq_expected {V : Type*} [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V)) :
    ∫ x, fomRankingSize inst ord x ∂uniformCube V = fomExpectedMatchingSize inst :=
  integral_congr_ae (fomRankingSize_congr_ord_ae inst ord (Fintype.equivFin V))

/-- Isomorphism invariance of `fomExpectedMatchingSize`. -/
theorem fomExpectedMatchingSize_mapEquiv {V W : Type*} [Fintype V] [Fintype W]
    (inst : FOMInstance V) (e : V ≃ W) :
    fomExpectedMatchingSize (inst.mapEquiv e) = fomExpectedMatchingSize inst := by
  let φ : (V → unitInterval) ≃ᵐ (W → unitInterval) :=
    MeasurableEquiv.piCongrLeft (fun _ : W => unitInterval) e
  have hmp : MeasurePreserving φ (uniformCube V) (uniformCube W) :=
    measurePreserving_piCongrLeft (fun _ : W => (volume : Measure unitInterval)) e
  rw [← integral_fomRankingSize_eq_expected (inst.mapEquiv e) (Fintype.equivFin W),
    ← integral_fomRankingSize_eq_expected inst (Fintype.equivFin V)]
  rw [← hmp.integral_comp' (fomRankingSize (inst.mapEquiv e) (Fintype.equivFin W))]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_uniformCube (ι := V)] with x hx
  have hcoord : ∀ v : V, φ x (e v) = x v := fun v =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : W => unitInterval) e x v
  have hdep : inst.departureOrder.map e.toEmbedding = (inst.mapEquiv e).departureOrder := by
    refine eq_of_nodup_pairwise_lt (inst.mapEquiv e).departureTime
      (inst.nodup_departureOrder.map e.injective) (inst.mapEquiv e).nodup_departureOrder
      (List.pairwise_map.mpr (by
        refine inst.pairwise_departureOrder.imp fun h => ?_
        simpa only [Equiv.coe_toEmbedding, FOMInstance.mapEquiv_departureTime] using h))
      (inst.mapEquiv e).pairwise_departureOrder ?_
    intro w
    simp only [List.mem_map, FOMInstance.mem_departureOrder, true_and, iff_true,
      Equiv.coe_toEmbedding]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  have hcomap : (inst.mapEquiv e).graph.comap e.toEmbedding = inst.graph := by
    ext u v
    simp only [SimpleGraph.comap_adj, Equiv.coe_toEmbedding, FOMInstance.mapEquiv_graph_adj]
  have hmap := fomRunPairs_map_embedding (inst.mapEquiv e).graph e.toEmbedding
    (rankKey_injective (φ x) (Fintype.equivFin W)) Finset.univ inst.departureOrder
  have huniv : Finset.univ.map e.toEmbedding = (Finset.univ : Finset W) := by
    ext w
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  rw [hcomap, huniv, hdep] at hmap
  have hrpW : fomRunPairs (inst.mapEquiv e).graph (rankKey (φ x) (Fintype.equivFin W))
      (rankKey_injective (φ x) (Fintype.equivFin W)) Finset.univ (inst.mapEquiv e).departureOrder =
      fomRankingPairs (inst.mapEquiv e) (Fintype.equivFin W) (φ x) :=
    fomRankingPairs_eq_of_congr_order (inst.mapEquiv e) (Fintype.equivFin W) (φ x)
      (rankKey_injective (φ x) (Fintype.equivFin W)) fun _ _ => Iff.rfl
  have hlen : (fomRankingPairs (inst.mapEquiv e) (Fintype.equivFin W) (φ x)).length =
      (fomRunPairs inst.graph (rankKey (φ x) (Fintype.equivFin W) ∘ e.toEmbedding)
        ((rankKey_injective (φ x) (Fintype.equivFin W)).comp e.injective)
        Finset.univ inst.departureOrder).length := by
    rw [← hrpW, ← hmap, List.length_map]
  have hcongr :
      fomRunPairs inst.graph (rankKey (φ x) (Fintype.equivFin W) ∘ e.toEmbedding)
        ((rankKey_injective (φ x) (Fintype.equivFin W)).comp e.injective)
        Finset.univ inst.departureOrder =
      fomRankingPairs inst (Fintype.equivFin V) x := by
    refine fomRankingPairs_eq_of_congr_order inst (Fintype.equivFin V) x _ fun a b => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding]
    rw [rankKey_le_iff, rankKey_le_iff, rankLt_iff, rankLt_iff]
    constructor
    · rintro (hab | hlt)
      · exact Or.inl (e.injective hab)
      · rcases hlt with h1 | ⟨heq, _⟩
        · rw [hcoord a, hcoord b] at h1
          exact Or.inr (Or.inl h1)
        · rw [hcoord a, hcoord b] at heq
          exact Or.inl (hx (Subtype.ext heq))
    · rintro (rfl | hlt)
      · exact Or.inl rfl
      · rcases hlt with h1 | ⟨heq, _⟩
        · exact Or.inr (Or.inl (by rwa [hcoord a, hcoord b]))
        · exact Or.inl (congrArg e (hx (Subtype.ext heq)))
  rw [fomRankingSize_eq_length, fomRankingSize_eq_length, hlen, hcongr]

/-- **The competitive ratio `ρ` of Fully Online Ranking** (Algorithm 3): the infimum of
`E[|M(H)|] / |M*|` over all finite Fully Online Matching instances `H` and nonempty matchings `M*`.
As remarked in `main.tex:126`, Huang et al. (STOC 2018) proved `ρ > 0.521` (and `ρ = W(1) ≈ 0.567`
on bipartite instances); elementary maximality guarantees `1 / 2 ≤ ρ ≤ 1`. -/
noncomputable def fomCompetitiveRatio : ℝ :=
  sInf { r : ℝ | ∃ (m : ℕ) (inst : FOMInstance (Fin m)) (M : inst.graph.Subgraph),
    M.IsMatching ∧ 0 < M.edgeSet.ncard ∧
    r = fomExpectedMatchingSize inst / (M.edgeSet.ncard : ℝ) }

/-- Concrete 2-vertex, 1-edge FOM instance witnessing nonemptiness of the ratio set and `ρ ≤ 1`. -/
private def singleEdgeFOM : FOMInstance (Fin 2) where
  graph := SimpleGraph.fromEdgeSet {s((0 : Fin 2), (1 : Fin 2))}
  arrivalTime _ := 0
  departureTime v := v.1 + 1
  arrival_lt_departure _ := by omega
  departure_injective u v h := Fin.ext (Nat.succ.inj h)
  overlap _ _ _ := by omega

private theorem singleEdgeFOM_ratio :
    ∃ M : singleEdgeFOM.graph.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = 1 ∧
      fomExpectedMatchingSize singleEdgeFOM / (M.edgeSet.ncard : ℝ) = 1 := by
  have hadj01 : singleEdgeFOM.graph.Adj 0 1 := by simp [singleEdgeFOM]
  let M : singleEdgeFOM.graph.Subgraph := singleEdgeFOM.graph.subgraphOfAdj hadj01
  have hM : M.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hadj01
  have hMcard : M.edgeSet.ncard = 1 := by
    have hes : M.edgeSet = {s((0 : Fin 2), (1 : Fin 2))} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [M, SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.subgraphOfAdj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        tauto
    rw [hes, Set.ncard_singleton]
  have hE : fomExpectedMatchingSize singleEdgeFOM = 1 := by
    let ord2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Fintype.equivFin (Fin 2)
    rw [← integral_fomRankingSize_eq_expected singleEdgeFOM ord2]
    have hconst : ∀ x : Fin 2 → unitInterval,
        fomRankingSize singleEdgeFOM ord2 x = 1 := by
      intro x
      have hle1 : (fomRankingPairs singleEdgeFOM ord2 x).length ≤ 1 := by
        have hcons := two_mul_length_fomRankingPairs_le_card singleEdgeFOM ord2 x
        have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
        omega
      have hge1 : 1 ≤ 2 * (fomRankingPairs singleEdgeFOM ord2 x).length := by
        have := card_le_two_mul_fomRankingSize singleEdgeFOM ord2 x hM
        omega
      have hlen : (fomRankingPairs singleEdgeFOM ord2 x).length = 1 := by omega
      rw [fomRankingSize_eq_length, hlen]
      norm_num
    simp [hconst]
  exact ⟨M, hM, hMcard, by rw [hE, hMcard]; norm_num⟩

private theorem half_le_ratio_of_fom {V : Type*} [Fintype V] (inst : FOMInstance V)
    {M : inst.graph.Subgraph} (hM : M.IsMatching) (hpos : 0 < M.edgeSet.ncard) :
    (1 / 2 : ℝ) ≤ fomExpectedMatchingSize inst / (M.edgeSet.ncard : ℝ) := by
  have hmpos : (0 : ℝ) < (M.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr hpos
  rw [le_div_iff₀ hmpos, ← integral_fomRankingSize_eq_expected inst (Fintype.equivFin V)]
  have hint : Integrable (fomRankingSize inst (Fintype.equivFin V)) (uniformCube V) := by
    refine (integrable_const (Fintype.card V : ℝ)).mono'
      (measurable_fomRankingSize inst (Fintype.equivFin V)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (fomRankingSize_nonneg inst (Fintype.equivFin V) x)]
    have hcons := two_mul_length_fomRankingPairs_le_card inst (Fintype.equivFin V) x
    have hle : (fomRankingPairs inst (Fintype.equivFin V) x).length ≤ Fintype.card V := by omega
    rw [fomRankingSize_eq_length]
    exact_mod_cast hle
  have hpt : ∀ x : V → unitInterval,
      (1 / 2 : ℝ) * (M.edgeSet.ncard : ℝ) ≤ fomRankingSize inst (Fintype.equivFin V) x := by
    intro x
    have h := card_le_two_mul_fomRankingSize inst (Fintype.equivFin V) x hM
    have h' : (M.edgeSet.ncard : ℝ) ≤ 2 * fomRankingSize inst (Fintype.equivFin V) x := by
      rw [fomRankingSize_eq_length]
      exact_mod_cast h
    linarith
  calc (1 / 2 : ℝ) * (M.edgeSet.ncard : ℝ)
      = ∫ _x, (1 / 2 : ℝ) * (M.edgeSet.ncard : ℝ) ∂uniformCube V := by simp
    _ ≤ ∫ x, fomRankingSize inst (Fintype.equivFin V) x ∂uniformCube V :=
        integral_mono (integrable_const _) hint hpt

/-- `fomCompetitiveRatio` is at least `1 / 2` (since Fully Online Ranking is greedy). -/
theorem half_le_fomCompetitiveRatio : (1 / 2 : ℝ) ≤ fomCompetitiveRatio := by
  obtain ⟨M, hM, hcard, hratio⟩ := singleEdgeFOM_ratio
  refine le_csInf ⟨1, 2, singleEdgeFOM, M, hM, by omega, hratio.symm⟩ ?_
  rintro r ⟨m, inst, M', hM', hpos, rfl⟩
  exact half_le_ratio_of_fom inst hM' hpos

/-- `fomCompetitiveRatio` is at most `1`. -/
theorem fomCompetitiveRatio_le_one : fomCompetitiveRatio ≤ 1 := by
  obtain ⟨M, hM, hcard, hratio⟩ := singleEdgeFOM_ratio
  refine csInf_le ⟨1 / 2, ?_⟩ ⟨2, singleEdgeFOM, M, hM, by omega, hratio.symm⟩
  rintro r ⟨m, inst, M', hM', hpos, rfl⟩
  exact half_le_ratio_of_fom inst hM' hpos

/-- Every finite FOM instance `inst` and every matching `M` satisfy
`fomCompetitiveRatio * |M| ≤ E[|M_ranking(inst)|]`. -/
theorem fomCompetitiveRatio_mul_le {V : Type*} [Fintype V] (inst : FOMInstance V)
    {M : inst.graph.Subgraph} (hM : M.IsMatching) :
    fomCompetitiveRatio * (M.edgeSet.ncard : ℝ) ≤ fomExpectedMatchingSize inst := by
  by_cases h0 : M.edgeSet.ncard = 0
  · rw [h0, Nat.cast_zero, mul_zero,
      ← integral_fomRankingSize_eq_expected inst (Fintype.equivFin V)]
    exact integral_nonneg fun x => fomRankingSize_nonneg inst (Fintype.equivFin V) x
  · have hpos : 0 < M.edgeSet.ncard := Nat.pos_of_ne_zero h0
    have hmpos : (0 : ℝ) < (M.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr hpos
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let inst' : FOMInstance (Fin (Fintype.card V)) := inst.mapEquiv e
    let iso : inst.graph ≃g inst'.graph :=
      { toEquiv := e
        map_rel_iff' := fun {u v} => inst.mapEquiv_graph_adj e u v }
    let M' : inst'.graph.Subgraph := M.map iso.toHom
    have hM' : M'.IsMatching := (SimpleGraph.Subgraph.Iso.isMatching_map iso).mpr hM
    have hcard_eq : M'.edgeSet.ncard = M.edgeSet.ncard := by
      have himg : M'.edgeSet = (Sym2.map e) '' M.edgeSet := by
        ext s
        induction s using Sym2.ind with
        | _ a b =>
          simp only [M', SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.map_adj,
            Set.mem_image]
          constructor
          · rintro ⟨u, v, huv, rfl, rfl⟩
            exact ⟨s(u, v), huv, rfl⟩
          · rintro ⟨t, ht, hteq⟩
            induction t using Sym2.ind with
            | _ u v =>
              change s(e u, e v) = s(a, b) at hteq
              rcases Sym2.eq_iff.mp hteq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨u, v, ht, rfl, rfl⟩
              · exact ⟨v, u, ht.symm, rfl, rfl⟩
      rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
    have hbdd : BddBelow { r : ℝ | ∃ (m : ℕ) (H : FOMInstance (Fin m)) (M₀ : H.graph.Subgraph),
        M₀.IsMatching ∧ 0 < M₀.edgeSet.ncard ∧
        r = fomExpectedMatchingSize H / (M₀.edgeSet.ncard : ℝ) } := by
      refine ⟨1 / 2, ?_⟩
      rintro r ⟨m, H, M₀, hM₀, hp₀, rfl⟩
      exact half_le_ratio_of_fom H hM₀ hp₀
    have hmem : fomExpectedMatchingSize inst' / (M'.edgeSet.ncard : ℝ) ∈
        { r : ℝ | ∃ (m : ℕ) (H : FOMInstance (Fin m)) (M₀ : H.graph.Subgraph),
          M₀.IsMatching ∧ 0 < M₀.edgeSet.ncard ∧
          r = fomExpectedMatchingSize H / (M₀.edgeSet.ncard : ℝ) } :=
      ⟨Fintype.card V, inst', M', hM', hcard_eq ▸ hpos, rfl⟩
    have hle := csInf_le hbdd hmem
    change fomCompetitiveRatio ≤ fomExpectedMatchingSize inst' / (M'.edgeSet.ncard : ℝ) at hle
    rw [fomExpectedMatchingSize_mapEquiv, hcard_eq] at hle
    exact (le_div_iff₀ hmpos).mp hle

/-- **Theorem `thm:fom_concentration` (`main.tex:117–124`, general competitive-ratio form):**
if `inst` admits a matching `M` of size `n` and Fully Online Ranking is `ρ`-competitive on the
induced subgraph covered by `M`, then for every `α > 0`,
`P_{x ~ Δ^V}[|M_ranking(x)| < (ρ - α) * n] < exp (-α^2 * n)`. -/
theorem fom_concentration_of_competitive {V : Type*} [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V))
    {M : inst.graph.Subgraph} (hM : M.IsMatching) {ρ : ℝ}
    (hρ : ρ * (M.edgeSet.ncard : ℝ) ≤ fomExpectedMatchingSize (inst.induce (matchingVerts M)))
    {α : ℝ} (hα : 0 < α) :
    (uniformCube V).real
        {x | fomRankingSize inst ord x < (ρ - α) * (M.edgeSet.ncard : ℝ)} <
      Real.exp (-α ^ 2 * (M.edgeSet.ncard : ℝ)) := by
  classical
  by_cases hM0 : M.edgeSet.ncard = 0
  · have hempty :
        {x : V → unitInterval |
          fomRankingSize inst ord x < (ρ - α) * (M.edgeSet.ncard : ℝ)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hM0, Nat.cast_zero,
        mul_zero]
      exact fomRankingSize_nonneg inst ord x
    rw [hempty, measureReal_empty]
    exact Real.exp_pos _
  · set T : Finset V := matchingVerts M
    have hTcard : T.card = 2 * M.edgeSet.ncard := by
      have hdeg := (SimpleGraph.Subgraph.isMatching_iff_forall_degree (M := M)).mp hM
      have hhand := M.coe.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : M.verts, M.coe.degree v = T.card := by
        have h1 : ∀ v : M.verts, M.coe.degree v = 1 := fun v => by
          rw [SimpleGraph.Subgraph.coe_degree]
          convert hdeg v.1 v.2
        have hTeq : T = M.verts.toFinset := by
          ext v; simp [T, mem_matchingVerts_iff]
        simp [h1, hTeq]
      have hedge : M.coe.edgeFinset.card = M.edgeSet.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              SimpleGraph.Subgraph.coe_adj] at he
            change s(u.1, v.1) ∈ M.edgeSet.toFinset
            simp only [Set.mem_toFinset, SimpleGraph.Subgraph.mem_edgeSet]
            exact he
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective Subtype.val_injective h
        · intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Set.mem_toFinset, SimpleGraph.Subgraph.mem_edgeSet] at he
            exact ⟨s(⟨u, he.fst_mem⟩, ⟨v, he.snd_mem⟩), by
              simp [SimpleGraph.mem_edgeFinset, he], rfl⟩
      calc T.card = ∑ v : M.verts, M.coe.degree v := hsum.symm
        _ = 2 * M.coe.edgeFinset.card := by convert hhand
        _ = 2 * M.edgeSet.ncard := by rw [hedge]
    have hMpos : (0 : ℝ) < (M.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    let instT : FOMInstance T := inst.induce T
    let ordT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
    have hconcT :
        (uniformCube T).real
            {y | fomRankingSize instT ordT y < (ρ - α) * (M.edgeSet.ncard : ℝ)} <
          Real.exp (-α ^ 2 * (M.edgeSet.ncard : ℝ)) := by
      have hET : ρ * (M.edgeSet.ncard : ℝ) ≤
          ∫ y, fomRankingSize instT ordT y ∂uniformCube T := by
        rw [integral_fomRankingSize_eq_expected]
        exact hρ
      have hsub :
          {y : T → unitInterval |
            fomRankingSize instT ordT y < (ρ - α) * (M.edgeSet.ncard : ℝ)} ⊆
          {y : T → unitInterval |
            fomRankingSize instT ordT y <
              (∫ z, fomRankingSize instT ordT z ∂uniformCube T) - α * (M.edgeSet.ncard : ℝ)} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        linarith
      have hmono := measureReal_mono (μ := uniformCube T) hsub
      have hc_sum : (∑ _i : T, (1 : ℝ) ^ 2) = 2 * (M.edgeSet.ncard : ℝ) := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          mul_one]
        exact_mod_cast hTcard
      have hmc := mcdiarmid_lower_tail (fomRankingSize instT ordT)
        (measurable_fomRankingSize instT ordT) (fun _ : T => (1 : ℝ)) (fun _ => by norm_num)
        (by rw [hc_sum]; positivity)
        (fun y i θ => by
          rw [abs_sub_comm]
          exact fom_bounded_diffs instT ordT y i θ)
        (mul_pos hα hMpos)
      have hexp : -2 * (α * (M.edgeSet.ncard : ℝ)) ^ 2 / (∑ _i : T, (1 : ℝ) ^ 2) =
          -α ^ 2 * (M.edgeSet.ncard : ℝ) := by
        rw [hc_sum]
        field_simp [hMpos.ne']
      rw [hexp] at hmc
      exact hmono.trans_lt hmc
    let proj : (V → unitInterval) → (T → unitInterval) := fun x u => x u.1
    have hmp : MeasurePreserving proj (uniformCube V) (uniformCube T) :=
      measurePreserving_restrict_uniformCube T
    have hle_ae : ∀ᵐ x ∂uniformCube V,
        fomRankingSize instT ordT (proj x) ≤ fomRankingSize inst ord x := by
      filter_upwards [ae_injective_uniformCube (ι := V)] with x hx
      have hmap := fomRunPairs_map_embedding inst.graph (Function.Embedding.subtype (· ∈ T))
        (rankKey_injective x ord) Finset.univ instT.departureOrder
      have hcomap : inst.graph.comap (Function.Embedding.subtype (· ∈ T)) = instT.graph :=
        (inst.induce_graph T).symm
      have huniv : Finset.univ.map (Function.Embedding.subtype (· ∈ T)) = T := by
        ext v; simp
      have hdep : instT.departureOrder.map (Function.Embedding.subtype (· ∈ T)) =
          inst.departureOrder.filter (fun v => decide (v ∈ T)) :=
        map_val_departureOrder_induce inst T
      rw [hcomap, huniv, hdep] at hmap
      have hfilt := fomRunPairs_filter_deps inst.graph (rankKey_injective x ord) T
        inst.departureOrder (· ∈ T) (fun _ h => h)
      have hlen1 : (fomRunPairs instT.graph
          (rankKey x ord ∘ (Function.Embedding.subtype (· ∈ T)))
          ((rankKey_injective x ord).comp Subtype.val_injective)
          Finset.univ instT.departureOrder).length =
        (fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
          T inst.departureOrder).length := by
        rw [← hfilt, ← hmap, List.length_map]
      have hcongr : fomRankingPairs instT ordT (proj x) =
          fomRunPairs instT.graph (rankKey x ord ∘ (Function.Embedding.subtype (· ∈ T)))
            ((rankKey_injective x ord).comp Subtype.val_injective)
            Finset.univ instT.departureOrder := by
        symm
        refine fomRankingPairs_eq_of_congr_order instT ordT (proj x) _ fun a b => ?_
        simp only [Function.comp_apply, Function.Embedding.coe_subtype]
        rw [rankKey_le_iff, rankKey_le_iff, rankLt_iff, rankLt_iff]
        constructor
        · rintro (hab | hlt)
          · exact Or.inl (Subtype.ext hab)
          · rcases hlt with h1 | ⟨heq, _⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (Subtype.ext (hx (Subtype.ext heq)))
        · rintro (rfl | hlt)
          · exact Or.inl rfl
          · rcases hlt with h1 | ⟨heq, _⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (hx (Subtype.ext heq))
      have hsub := fom_ranking_subset_le inst.graph (rankKey_injective x ord) T inst.departureOrder
      rw [fomRankingSize_eq_length, fomRankingSize_eq_length]
      have hlen2 : (fomRankingPairs inst ord x).length =
          (fomRunPairs inst.graph (rankKey x ord) (rankKey_injective x ord)
            Finset.univ inst.departureOrder).length :=
        congrArg List.length
          (fomRankingPairs_eq_of_congr_order inst ord x (rankKey_injective x ord)
            fun _ _ => Iff.rfl).symm
      exact_mod_cast (by rw [hcongr, hlen1, hlen2]; exact hsub)
    have hprob_le :
        (uniformCube V).real
            {x | fomRankingSize inst ord x < (ρ - α) * (M.edgeSet.ncard : ℝ)} ≤
          (uniformCube V).real
            (proj ⁻¹' {y : T → unitInterval |
              fomRankingSize instT ordT y < (ρ - α) * (M.edgeSet.ncard : ℝ)}) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      refine measure_mono_ae ?_
      filter_upwards [hle_ae] with x hx hlt
      exact lt_of_le_of_lt hx hlt
    have hpre_eq :
        (uniformCube V).real
            (proj ⁻¹' {y : T → unitInterval |
              fomRankingSize instT ordT y < (ρ - α) * (M.edgeSet.ncard : ℝ)}) =
          (uniformCube T).real
            {y : T → unitInterval |
              fomRankingSize instT ordT y < (ρ - α) * (M.edgeSet.ncard : ℝ)} := by
      have hmT : MeasurableSet
          {y : T → unitInterval |
            fomRankingSize instT ordT y < (ρ - α) * (M.edgeSet.ncard : ℝ)} :=
        measurableSet_lt (measurable_fomRankingSize instT ordT) measurable_const
      rw [Measure.real, Measure.real, hmp.measure_preimage hmT.nullMeasurableSet]
    exact (hprob_le.trans_eq hpre_eq).trans_lt hconcT

/-- **Theorem `thm:fom_concentration` (`main.tex:117–124`):**
let `inst` be an instance of the Fully Online Matching Problem admitting a matching `M` of size `n`,
and let `ρ = fomCompetitiveRatio` be the competitive ratio of Fully Online Ranking. Then for any
`α > 0`, `P_{x ~ Δ^V}[|M_ranking(x)| < (ρ - α) * n] < exp (-α^2 * n)`. -/
theorem fom_concentration {V : Type*} [Fintype V]
    (inst : FOMInstance V) (ord : V ≃ Fin (Fintype.card V))
    {M : inst.graph.Subgraph} (hM : M.IsMatching) {α : ℝ} (hα : 0 < α) :
    (uniformCube V).real
        {x | fomRankingSize inst ord x < (fomCompetitiveRatio - α) * (M.edgeSet.ncard : ℝ)} <
      Real.exp (-α ^ 2 * (M.edgeSet.ncard : ℝ)) := by
  set T : Finset V := matchingVerts M
  let MT : (inst.induce T).graph.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => M.Adj u.1 v.1
      adj_sub := fun h => by
        rw [inst.induce_graph T]
        exact M.adj_sub h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hMT : MT.IsMatching := by
    intro v _
    obtain ⟨w, hvw, huniq⟩ := hM ((mem_matchingVerts_iff M v.1).mp v.2)
    refine ⟨⟨w, (mem_matchingVerts_iff M w).mpr hvw.snd_mem⟩, hvw,
      fun u hu => Subtype.ext (huniq u.1 hu)⟩
  have hMT_card : MT.edgeSet.ncard = M.edgeSet.ncard := by
    have himg : M.edgeSet = (Sym2.map Subtype.val) '' MT.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.Subgraph.mem_edgeSet, Set.mem_image]
        constructor
        · intro huv
          exact ⟨s(⟨u, (mem_matchingVerts_iff M u).mpr huv.fst_mem⟩,
              ⟨v, (mem_matchingVerts_iff M v).mpr huv.snd_mem⟩), huv, rfl⟩
        · rintro ⟨t, ht, hteq⟩
          induction t using Sym2.ind with
          | _ a b =>
            change s(a.1, b.1) = s(u, v) at hteq
            rcases Sym2.eq_iff.mp hteq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ht
            · exact ht.symm
    rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hρ : fomCompetitiveRatio * (M.edgeSet.ncard : ℝ) ≤
      fomExpectedMatchingSize (inst.induce T) := by
    rw [← hMT_card]
    exact fomCompetitiveRatio_mul_le (inst.induce T) hMT
  exact fom_concentration_of_competitive inst ord hM hρ hα

/-- Concrete non-vacuity witness for `fom_concentration` on a 4-vertex path `P_4` with a perfect
matching of size `2`. -/
theorem fom_concentration_witness :
    ∃ (inst : FOMInstance (Fin 4)) (M : inst.graph.Subgraph),
      M.IsMatching ∧ M.edgeSet.ncard = 2 ∧
      (uniformCube (Fin 4)).real
          {x | fomRankingSize inst (Equiv.refl (Fin 4)) x <
            (fomCompetitiveRatio - (1 / 4 : ℝ)) * (M.edgeSet.ncard : ℝ)} <
        Real.exp (-(1 / 4 : ℝ) ^ 2 * (M.edgeSet.ncard : ℝ)) := by
  let inst : FOMInstance (Fin 4) :=
    { graph := SimpleGraph.fromEdgeSet
        {s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)}
      arrivalTime _ := 0
      departureTime v := v.1 + 1
      arrival_lt_departure _ := by omega
      departure_injective u v h := Fin.ext (Nat.succ.inj h)
      overlap _ _ _ := by omega }
  have h01 : inst.graph.Adj 0 1 := by simp [inst]
  have h23 : inst.graph.Adj 2 3 := by simp [inst]
  let M : inst.graph.Subgraph :=
    inst.graph.subgraphOfAdj h01 ⊔ inst.graph.subgraphOfAdj h23
  have hM : M.IsMatching := by
    refine (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h01).sup
      (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h23) ?_
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have h1 := SimpleGraph.Subgraph.support_subset_verts _ hv1
    have h2 := SimpleGraph.Subgraph.support_subset_verts _ hv2
    simp only [SimpleGraph.subgraphOfAdj, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)
  have hcard : M.edgeSet.ncard = 2 := by
    have hes : M.edgeSet = {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [M, SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.sup_adj,
          SimpleGraph.subgraphOfAdj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
        tauto
    rw [hes, Set.ncard_pair (by decide)]
  exact ⟨inst, M, hM, hcard, fom_concentration inst (Equiv.refl (Fin 4)) hM (by norm_num)⟩

end Papers.arxiv_2112_07228
