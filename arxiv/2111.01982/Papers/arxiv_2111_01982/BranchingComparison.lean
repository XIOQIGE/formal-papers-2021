module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Axel La Salle, "First and
   second moments of the size distribution of bond percolation clusters on regular graphs",
   arXiv:2111.01982, https://arxiv.org/abs/2111.01982. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.AdaptiveDeferred
public import Papers.arxiv_2111_01982.Coupling
public import TauCeti.Probability.StochasticOrder

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Branching Pushforward Law, Stochastic Domination, and Moment Bounds

This module establishes the distributional equivalence, first-order stochastic domination, and
cluster-size moment bounds for the monotone branching coupling constructed in
`Papers.arxiv_2111_01982.Coupling`:

1. **Pushforward law via adaptive deferred decisions**: proving that under `coupledMeasure G p` on
   any finite $D$-regular graph $G$, the coupled Ulam–Harris offspring configuration
   `coupledTree r G D x` has the exact two-stage Galton–Watson law `branchingMeasure D p`.
2. **Stochastic domination and cluster-size moment bounds**: deducing first-order stochastic
   domination $Y_n \preceq X_n$ for every generation $n \ge 0$, the $k$-th moment comparison
   $\mathbb{E}[S^k] \le \mathbb{E}[\bar X_{N - 1}^k]$, and the per-vertex and uniform-vertex
   first- and second-moment bounds across all $p \in [0, 1]$ (both rational $\nu \ne 1$ and
   critical $\nu = 1$).

## Main declarations

- `Papers.arxiv_2111_01982.coupledTree_law`: proof that
  `(coupledMeasure G p).map (coupledTree r G D x) = branchingMeasure D p`.
- `Papers.arxiv_2111_01982.branching_particle_domination`: upper-tail and CDF stochastic
  domination $Y_n \preceq X_n$.
- `Papers.arxiv_2111_01982.integral_clusterSize_pow_le_branchingTotalProgeny`: $k$-th moment
  comparison $\mathbb{E}[S^k] \le \mathbb{E}[\bar X_{N - 1}^k]$.
- `Papers.arxiv_2111_01982.branching_moment_bounds_at`,
  `Papers.arxiv_2111_01982.branching_moment_bounds`,
  `Papers.arxiv_2111_01982.branching_moment_bounds_all`,
  `Papers.arxiv_2111_01982.branching_moment_bounds_critical`: per-vertex and uniform-vertex
  first- and second-moment upper bounds for bond percolation cluster sizes.

## Source correspondence

- `lanchier_lasalle.tex`, Section 3 (`\label{sec:branching}`,
  lines 115–120 and 209–281):
  - Pushforward law and Lemma 2:
    `coupledTree_law`, `branching_particle_domination`.
  - Moment comparison `\eqref{eq:wet-branching}`:
    `integral_clusterSize_pow_le_branchingTotalProgeny`.
  - Theorem 1:
    `branching_moment_bounds_at`, `branching_moment_bounds`, `branching_moment_bounds_all`,
    `branching_moment_bounds_critical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_01982

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Pushforward law of the coupled branching tree -/

section PushforwardLaw

private lemma measurable_coupledCoins_eval {V : Type*} (G : SimpleGraph V)
    (i : G.edgeSet ⊕ (List ℕ × ℕ)) :
    Measurable (fun ω : CoupledSpace G ↦ coupledCoins G ω i) := by
  simp_rw [coupledCoins_def]
  rcases i with e | k
  · exact (measurable_pi_apply e).comp measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

private lemma map_coupledCoins_eq_infinitePi {V : Type*} (G : SimpleGraph V) (p : unitInterval) :
    (coupledMeasure G p).map
        (fun ω (i : G.edgeSet ⊕ (List ℕ × ℕ)) ↦ coupledCoins G ω i) =
      Measure.infinitePi (fun _ : G.edgeSet ⊕ (List ℕ × ℕ) ↦
        ProbabilityTheory.bernoulliMeasure true false p) := by
  classical
  let μ : G.edgeSet ⊕ (List ℕ × ℕ) → Measure Bool :=
    fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p
  refine Measure.eq_infinitePi μ fun F C hC ↦ ?_
  let F₁ : Finset G.edgeSet := F.preimage Sum.inl Sum.inl_injective.injOn
  let F₂ : Finset (List ℕ × ℕ) := F.preimage Sum.inr Sum.inr_injective.injOn
  have hmeas : Measurable (fun ω (i : G.edgeSet ⊕ (List ℕ × ℕ)) ↦ coupledCoins G ω i) :=
    measurable_pi_iff.mpr (measurable_coupledCoins_eval G)
  have hpre : (fun ω (i : G.edgeSet ⊕ (List ℕ × ℕ)) ↦ coupledCoins G ω i) ⁻¹'
        Set.pi (F : Set (G.edgeSet ⊕ (List ℕ × ℕ))) C =
      Set.pi (F₁ : Set G.edgeSet) (fun e ↦ C (Sum.inl e)) ×ˢ
        Set.pi (F₂ : Set (List ℕ × ℕ)) (fun k ↦ C (Sum.inr k)) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, coupledCoins_def]
    constructor
    · intro h
      exact ⟨fun e he ↦ h (Sum.inl e) (Finset.mem_preimage.mp he),
        fun k hk ↦ h (Sum.inr k) (Finset.mem_preimage.mp hk)⟩
    · rintro ⟨h1, h2⟩ (e | k) hi
      · exact h1 e (Finset.mem_preimage.mpr hi)
      · exact h2 k (Finset.mem_preimage.mpr hi)
  rw [Measure.map_apply hmeas (MeasurableSet.pi F.countable_toSet fun i _ ↦ hC i),
    hpre, coupledMeasure_def, Measure.prod_prod,
    SimpleGraph.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ (fun e _ ↦ hC (Sum.inl e)),
    Measure.infinitePi_pi _ (fun k _ ↦ hC (Sum.inr k))]
  have hunion : F₁.image Sum.inl ∪ F₂.image Sum.inr = F := by
    ext (e | k) <;> simp [F₁, F₂]
  have hdisj : Disjoint (F₁.image Sum.inl) (F₂.image Sum.inr) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rcases Finset.mem_image.mp hi1 with ⟨e, _, rfl⟩
      rcases Finset.mem_image.mp hi2 with ⟨k, _, h⟩
      exact Sum.inr_ne_inl h
  dsimp only [μ]
  have h1 : (∏ i ∈ F₁.image Sum.inl, ProbabilityTheory.bernoulliMeasure true false p (C i)) =
      ∏ e ∈ F₁, ProbabilityTheory.bernoulliMeasure true false p (C (Sum.inl e)) :=
    Finset.prod_image fun e₁ _ e₂ _ h ↦ Sum.inl.inj h
  have h2 : (∏ i ∈ F₂.image Sum.inr, ProbabilityTheory.bernoulliMeasure true false p (C i)) =
      ∏ k ∈ F₂, ProbabilityTheory.bernoulliMeasure true false p (C (Sum.inr k)) :=
    Finset.prod_image fun k₁ _ k₂ _ h ↦ Sum.inr.inj h
  rw [← h1, ← h2, ← Finset.prod_union hdisj, hunion]

private lemma iIndepFun_coupledCoins {V : Type*} (G : SimpleGraph V) (p : unitInterval) :
    iIndepFun (fun (i : G.edgeSet ⊕ (List ℕ × ℕ)) (ω : CoupledSpace G) ↦ coupledCoins G ω i)
      (coupledMeasure G p) := by
  let Z : (G.edgeSet ⊕ (List ℕ × ℕ)) → CoupledSpace G → Bool := fun i ω ↦ coupledCoins G ω i
  let μ : (G.edgeSet ⊕ (List ℕ × ℕ)) → Measure Bool :=
    fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p
  have hZ : ∀ i, Measurable (Z i) := measurable_coupledCoins_eval G
  have hmap := map_coupledCoins_eq_infinitePi G p
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s f hf
  have hmeas : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.mpr hZ
  have hpre : (⋂ i ∈ s, Z i ⁻¹' f i) =
      (fun ω i ↦ Z i ω) ⁻¹'
        (⋂ i ∈ s, (fun g : (G.edgeSet ⊕ (List ℕ × ℕ)) → Bool ↦ g i) ⁻¹' f i) := by
    ext ω; simp
  rw [hpre, ← Measure.map_apply hmeas
      (Finset.measurableSet_biInter s fun i hi ↦ (measurable_pi_apply i) (hf i hi)),
    hmap, (TauCeti.Probability.iIndepFun_eval_infinitePi μ).meas_biInter
      (fun i hi ↦ ⟨f i, hf i hi, rfl⟩)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hmap, Measure.map_apply hmeas ((measurable_pi_apply i) (hf i hi))]
  rfl

private lemma measure_inter_forall_sum_bernoulli {Ω I J : Type*}
    {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {Z : I → Ω → Bool} (hZ : ∀ i, Measurable (Z i))
    (p : unitInterval) {A : Set Ω} {F_src : Finset I}
    (hmap : (P.restrict A).map (fun ω (i : F_src) ↦ Z i.1 ω) =
      P A • Measure.pi (fun _ : F_src ↦ ProbabilityTheory.bernoulliMeasure true false p))
    {F_out : Finset J} {blk : J → Finset I}
    (hblk_sub : ∀ u ∈ F_out, blk u ⊆ F_src)
    (hblk_disj : (F_out : Set J).PairwiseDisjoint blk)
    {Y : J → Ω → ℕ}
    (hY_eq : ∀ u ∈ F_out, ∀ ω ∈ A,
      Y u ω = ∑ i ∈ blk u, if Z i ω then (1 : ℕ) else 0)
    {C : J → Set ℕ} (hC : ∀ u ∈ F_out, MeasurableSet (C u)) :
    P (A ∩ {ω | ∀ u ∈ F_out, Y u ω ∈ C u}) =
      P A * ∏ u ∈ F_out, ProbabilityTheory.binomial (blk u).card p (C u) := by
  classical
  let μ_pi : Measure (F_src → Bool) :=
    Measure.pi (fun _ : F_src ↦ ProbabilityTheory.bernoulliMeasure true false p)
  let blk' : F_out → Finset F_src := fun u ↦
    (blk u.1).attach.map
      ⟨fun i ↦ ⟨i.1, hblk_sub u.1 u.2 i.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let Ψ : (F_src → Bool) → (F_out → ℕ) :=
    fun f u ↦ ∑ i ∈ blk' u, if f i then 1 else 0
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun u ↦
    Finset.measurable_sum (blk' u) fun i _ ↦
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
  have hΦ_meas : Measurable (fun ω (i : F_src) ↦ Z i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ hZ i.1
  have hpi_meas : MeasurableSet (Set.univ.pi fun u : F_out ↦ C u.1) :=
    MeasurableSet.univ_pi fun u ↦ hC u.1 u.2
  have hset : A ∩ {ω | ∀ u ∈ F_out, Y u ω ∈ C u} =
      A ∩ (fun ω (i : F_src) ↦ Z i.1 ω) ⁻¹'
        (Ψ ⁻¹' Set.univ.pi fun u : F_out ↦ C u.1) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left, Subtype.forall]
    refine and_congr_right fun hω ↦ forall₂_congr fun u hu ↦ ?_
    have hsum : Ψ (fun i : F_src ↦ Z i.1 ω) ⟨u, hu⟩ = Y u ω := by
      rw [hY_eq u hu ω hω]
      dsimp only [Ψ, blk']
      rw [Finset.sum_map]
      exact Finset.sum_attach (blk u) fun i ↦ if Z i ω then (1 : ℕ) else 0
    rw [hsum]
  rw [hset, Set.inter_comm, ← Measure.restrict_apply (hΦ_meas (hΨ_meas hpi_meas)),
    ← Measure.map_apply hΦ_meas (hΨ_meas hpi_meas), hmap, smul_apply, smul_eq_mul,
    ← Measure.map_apply hΨ_meas hpi_meas]
  let W : F_src → (F_src → Bool) → Bool := fun i f ↦ f i
  have hW_indep : iIndepFun W μ_pi := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hΨu_meas : ∀ u : F_out,
      Measurable[TauCeti.Probability.blockSigma W (blk' u : Set F_src)] (fun f ↦ Ψ f u) :=
    fun u ↦ Finset.measurable_sum (blk' u) fun i hi ↦
      Measurable.ite (measurableSet_eq_fun
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := W) hi) measurable_const)
        measurable_const measurable_const
  have hdisj' : Pairwise (Function.onFun Disjoint fun u : F_out ↦ (blk' u : Set F_src)) := by
    intro u₁ u₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨i, hi⟩ h1 h2
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, blk'] at h1 h2
    rcases h1 with ⟨a₁, ha₁, h1⟩
    rcases h2 with ⟨a₂, ha₂, h2⟩
    obtain rfl : a₁ = i := Subtype.mk.inj h1
    obtain rfl : a₂ = a₁ := Subtype.mk.inj h2
    exact Finset.disjoint_left.mp (hblk_disj u₁.2 u₂.2 (Subtype.coe_ne_coe.mpr hne)) ha₁ ha₂
  have hindep_Ψ : iIndepFun (fun u : F_out ↦ fun f ↦ Ψ f u) μ_pi := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S g hg
    induction S using Finset.induction with
    | empty => simp
    | insert u S hu ih =>
      have hins : (⋂ i ∈ insert u S, (fun f ↦ Ψ f i) ⁻¹' g i) =
          (fun f ↦ Ψ f u) ⁻¹' g u ∩ ⋂ i ∈ S, (fun f ↦ Ψ f i) ⁻¹' g i := by
        ext f
        simp
      rw [hins, Finset.prod_insert hu]
      have hdisj_S : Disjoint (blk' u : Set F_src) (⋃ v ∈ S, (blk' v : Set F_src)) :=
        Set.disjoint_iUnion₂_right.mpr fun v hv ↦ hdisj' (fun h ↦ hu (h ▸ hv))
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
        hW_indep measurable_pi_apply hdisj_S
      have hm1 : MeasurableSet[TauCeti.Probability.blockSigma W (blk' u : Set F_src)]
          ((fun f ↦ Ψ f u) ⁻¹' g u) :=
        (hΨu_meas u) (hg u (Finset.mem_insert_self u S))
      have hm2 : MeasurableSet[TauCeti.Probability.blockSigma W
          (⋃ v ∈ S, (blk' v : Set F_src))] (⋂ v ∈ S, (fun f ↦ Ψ f v) ⁻¹' g v) :=
        Finset.measurableSet_biInter S fun v hv ↦
          TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hv) _
            ((hΨu_meas v) (hg v (Finset.mem_insert_of_mem hv)))
      rw [(hind.indepSet_of_measurableSet hm1 hm2).measure_inter_eq_mul,
        ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv)]
  have hlaw_Ψ : ∀ u : F_out,
      HasLaw (fun f ↦ Ψ f u) (ProbabilityTheory.binomial (blk u.1).card p) μ_pi := by
    intro u
    let X_u : blk' u → (F_src → Bool) → ℕ := fun i f ↦ if f i.1 then 1 else 0
    have hXu_indep : iIndepFun X_u μ_pi :=
      (hW_indep.precomp Subtype.val_injective).comp
        (fun _ b ↦ if b then (1 : ℕ) else 0) (fun _ ↦ measurable_of_countable _)
    have hXu_law : ∀ i : blk' u,
        HasLaw (X_u i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) μ_pi := by
      intro i
      refine ⟨((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
        (measurable_pi_apply i.1)).aemeasurable, ?_⟩
      have hev : Measurable (Function.eval i.1 : (F_src → Bool) → Bool) := measurable_pi_apply i.1
      have hcomp : X_u i =
          (fun b : Bool ↦ if b then (1 : ℕ) else 0) ∘ Function.eval i.1 := rfl
      rw [hcomp, ← Measure.map_map (measurable_of_countable _) hev,
        (measurePreserving_eval (fun _ : F_src ↦
          ProbabilityTheory.bernoulliMeasure true false p) i.1).map_eq]
      simp [ProbabilityTheory.map_bernoulliMeasure]
    have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hXu_indep hXu_law
    have hcard : Fintype.card (blk' u) = (blk u.1).card := by
      rw [Fintype.card_coe]
      simp [blk']
    have hfun : (fun f ↦ ∑ i : blk' u, X_u i f) = (fun f ↦ Ψ f u) := by
      ext f
      dsimp only [Ψ, X_u]
      exact Finset.sum_coe_sort (blk' u) fun i ↦ if f i then (1 : ℕ) else 0
    rwa [hcard, hfun] at hsum_law
  have hmap_Ψ : μ_pi.map Ψ =
      Measure.pi (fun u : F_out ↦ ProbabilityTheory.binomial (blk u.1).card p) := by
    rw [hindep_Ψ.map_fun_eq_pi_map fun u ↦ (hlaw_Ψ u).aemeasurable]
    exact congrArg Measure.pi (funext fun u ↦ (hlaw_Ψ u).map_eq)
  rw [hmap_Ψ, Measure.pi_pi]
  congr 1
  exact Finset.prod_attach F_out (fun u ↦ ProbabilityTheory.binomial (blk u).card p (C u))

private lemma measurableSet_exploreTrace_eq {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (t : ℕ) (st : ExploreState V) :
    MeasurableSet {ω : CoupledSpace G | exploreTrace r G D x ω t = st} := by
  classical
  induction t generalizing st with
  | zero =>
    have hset : {ω : CoupledSpace G | exploreTrace r G D x ω 0 = st} =
        if initExploreState x = st then Set.univ else ∅ := by
      ext ω
      simp [exploreTrace_zero]
    rw [hset]
    split_ifs <;> simp
  | succ t ih =>
    have heq : {ω : CoupledSpace G | exploreTrace r G D x ω (t + 1) = st} =
        ⋃ st₀ : ExploreState V, {ω | exploreTrace r G D x ω t = st₀} ∩
          {ω | stepExploreState r G D st₀
            (fun i ↦ if i ∈ stepSrc r G D st₀ then coupledCoins G ω i else false) = st} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
      rw [exploreTrace_succ, stepExploreState_congr_stepSrc r G D (exploreTrace r G D x ω t)
        (coins₂ := fun i ↦ if i ∈ stepSrc r G D (exploreTrace r G D x ω t) then
          coupledCoins G ω i else false)
        (fun i hi ↦ by simp [hi])]
    rw [heq]
    refine MeasurableSet.iUnion fun st₀ ↦ (ih st₀).inter ?_
    let F_st := stepSrc r G D st₀
    let g : (F_st → Bool) → ExploreState V := fun φ ↦
      stepExploreState r G D st₀ (fun i ↦ if hi : i ∈ F_st then φ ⟨i, hi⟩ else false)
    have hpre : {ω : CoupledSpace G |
          stepExploreState r G D st₀
            (fun i ↦ if i ∈ F_st then coupledCoins G ω i else false) = st} =
        (fun ω (i : F_st) ↦ coupledCoins G ω i.1) ⁻¹' {φ : F_st → Bool | g φ = st} := rfl
    have hmeas_Φ : Measurable (fun ω : CoupledSpace G ↦ fun i : F_st ↦ coupledCoins G ω i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_coupledCoins_eval G i.1
    rw [hpre]
    exact hmeas_Φ (Set.Countable.measurableSet (Set.to_countable _))

private lemma findSome?_congr_mem {α β : Type*} {l : List α} {f₁ f₂ : α → Option β}
    (h : ∀ x ∈ l, f₁ x = f₂ x) :
    l.findSome? f₁ = l.findSome? f₂ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    dsimp only [List.findSome?]
    rw [h a (by simp)]
    cases f₂ a
    · exact ih fun x hx ↦ h x (by simp [hx])
    · rfl

private lemma measurableSet_findAssignedCount_eq {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (u : List ℕ) (v : Option ℕ) :
    MeasurableSet {ω : CoupledSpace G | findAssignedCount r G D x ω u = v} := by
  classical
  let T := 3 * Fintype.card V
  let f_find : (Fin (T + 1) → ExploreState V) → Option ℕ := fun tr ↦
    (List.range T).findSome? fun t ↦
      if ht : t < T then
        match (tr ⟨t, Nat.lt_succ_of_lt ht⟩).curQueue with
        | (_, w) :: _ =>
          if w = u then some (tr ⟨t + 1, Nat.succ_lt_succ ht⟩).lastCount else none
        | [] => none
      else none
  have heq : {ω : CoupledSpace G | findAssignedCount r G D x ω u = v} =
      ⋃ tr : Fin (T + 1) → ExploreState V,
        if f_find tr = v then ⋂ s : Fin (T + 1), {ω | exploreTrace r G D x ω s.1 = tr s}
        else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    have hff : findAssignedCount r G D x ω u = f_find (fun s ↦ exploreTrace r G D x ω s.1) := by
      rw [findAssignedCount_def]
      refine findSome?_congr_mem fun t ht ↦ ?_
      dsimp only
      split_ifs with h
      · rfl
      · exact False.elim (h (List.mem_range.mp ht))
    rw [hff]
    constructor
    · intro hω
      exact ⟨fun s ↦ exploreTrace r G D x ω s.1, by simp [hω]⟩
    · rintro ⟨tr, htr⟩
      split_ifs at htr with hS
      · have hfun : (fun s : Fin (T + 1) ↦ exploreTrace r G D x ω s.1) = tr :=
          funext fun s ↦ Set.mem_iInter.mp htr s
        rwa [hfun]
      · exact False.elim htr
  rw [heq]
  refine MeasurableSet.iUnion fun tr ↦ ?_
  split_ifs
  · exact MeasurableSet.iInter fun s ↦ measurableSet_exploreTrace_eq r G D x s.1 (tr s)
  · exact MeasurableSet.empty

private lemma measurable_coupledTree_eval {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (u : List ℕ) :
    Measurable (fun ω : CoupledSpace G ↦ coupledTree r G D x ω u) := by
  classical
  have haux_meas : Measurable (fun ω : CoupledSpace G ↦
      ∑ j : Fin (targetTrialCount D u), if ω.2 (u, j.1) then (1 : ℕ) else 0) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_eq_fun
        ((measurable_pi_apply (u, j.1)).comp measurable_snd) measurable_const)
        measurable_const measurable_const
  intro S _
  have hpre : (fun ω : CoupledSpace G ↦ coupledTree r G D x ω u) ⁻¹' S =
      (⋃ c : ℕ, {ω | findAssignedCount r G D x ω u = some c} ∩
        if c ∈ S then Set.univ else ∅) ∪
      ({ω | findAssignedCount r G D x ω u = none} ∩
        (fun ω : CoupledSpace G ↦
          ∑ j : Fin (targetTrialCount D u), if ω.2 (u, j.1) then (1 : ℕ) else 0) ⁻¹' S) := by
    ext ω
    simp only [coupledTree_def, Set.mem_preimage, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases findAssignedCount r G D x ω u <;> simp
  rw [hpre]
  exact (MeasurableSet.iUnion fun c ↦
    (measurableSet_findAssignedCount_eq r G D x u (some c)).inter (by split_ifs <;> simp)).union
    ((measurableSet_findAssignedCount_eq r G D x u none).inter (haux_meas trivial))

private lemma measurable_coupledTree {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) :
    Measurable (coupledTree r G D x) :=
  measurable_pi_iff.mpr fun u ↦ measurable_coupledTree_eval r G D x u

/-- Pushforward law of `coupledTree r G D x` under `coupledMeasure G p`: on any finite graph
$G$ and target degree $D$,
`(coupledMeasure G p).map (coupledTree r G D x) = branchingMeasure D p`. -/
theorem coupledTree_law {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (D : ℕ) (x : V) (p : unitInterval) :
    (coupledMeasure G p).map (coupledTree r G D x) = branchingMeasure D p := by
  classical
  let P := coupledMeasure G p
  let I := G.edgeSet ⊕ (List ℕ × ℕ)
  let Z : I → CoupledSpace G → Bool := fun i ω ↦ coupledCoins G ω i
  let μ : I → Measure Bool := fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p
  let ν : List ℕ → Measure ℕ := fun u ↦ ProbabilityTheory.binomial (targetTrialCount D u) p
  let Y : List ℕ → CoupledSpace G → ℕ := fun u ω ↦ coupledTree r G D x ω u
  have hZ : ∀ i : I, Measurable (Z i) := measurable_coupledCoins_eval G
  have hmap_Z := map_coupledCoins_eq_infinitePi G p
  have hZ_law : ∀ i : I, P.map (Z i) = μ i := fun i ↦ by
    change P.map ((fun f : I → Bool ↦ f i) ∘ (fun ω j ↦ Z j ω)) = μ i
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hZ), hmap_Z,
      Measure.infinitePi_map_eval]
  have hZ_indep : iIndepFun Z P := iIndepFun_coupledCoins G p
  let hist : ∀ t : ℕ, CoupledSpace G → (Fin (t + 1) → ExploreState V) :=
    fun t ω s ↦ exploreTrace r G D x ω s.1
  let ℱ : ℕ → MeasurableSpace (CoupledSpace G) := fun t ↦ MeasurableSpace.comap (hist t) ⊤
  let D_src : ℕ → CoupledSpace G → Finset I :=
    fun t ω ↦ stepSrc r G D (exploreTrace r G D x ω t)
  let R_src : ℕ → CoupledSpace G → Set I :=
    fun t ω ↦ ((Finset.range t).biUnion fun s ↦ D_src s ω : Finset I)
  let B_out : ℕ → CoupledSpace G → Finset (List ℕ) :=
    fun t ω ↦ stepOut (exploreTrace r G D x ω t)
  let A_out : ℕ → CoupledSpace G → Set (List ℕ) :=
    fun t ω ↦ ((Finset.range t).biUnion fun s ↦ B_out s ω : Finset (List ℕ))
  have hℱ0 : ℱ 0 = ⊥ := by
    have hconst : hist 0 = fun _ ↦ fun _ ↦ initExploreState x := by
      funext ω ⟨s, hs⟩
      obtain rfl : s = 0 := by omega
      rfl
    dsimp only [ℱ]
    rw [hconst, MeasurableSpace.comap_const]
  have hℱ_mono : Monotone ℱ := monotone_nat_of_le_succ fun t ↦ by
    have hcomp :
        hist t = (fun f : Fin (t + 2) → ExploreState V ↦ f ∘ Fin.castSucc) ∘ hist (t + 1) :=
      rfl
    dsimp only [ℱ]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  have hℱ_le : ∀ t, ℱ t ≤ (inferInstance : MeasurableSpace (CoupledSpace G)) := by
    intro t S ⟨U, _, hU⟩
    subst hU
    have heq : hist t ⁻¹' U =
        ⋃ f : Fin (t + 1) → ExploreState V,
          if f ∈ U then ⋂ s : Fin (t + 1), {ω | exploreTrace r G D x ω s.1 = f s} else ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hω
        exact ⟨hist t ω, by simp [hω, hist]⟩
      · rintro ⟨f, hf⟩
        split_ifs at hf with hfU
        · have hfun : hist t ω = f := funext fun s ↦ Set.mem_iInter.mp hf s
          rwa [hfun]
        · exact False.elim hf
    rw [heq]
    refine MeasurableSet.iUnion fun f ↦ ?_
    split_ifs
    · exact MeasurableSet.iInter fun s ↦ measurableSet_exploreTrace_eq r G D x s.1 (f s)
    · exact MeasurableSet.empty
  have hℱ_step : ∀ t (d : Finset I) (A' : Set (CoupledSpace G)), MeasurableSet[ℱ (t + 1)] A' →
      ∃ A'' : Set (CoupledSpace G),
        MeasurableSet[ℱ t ⊔ TauCeti.Probability.blockSigma Z (d : Set I)] A'' ∧
        A' ∩ {ω | D_src t ω = d} = A'' ∩ {ω | D_src t ω = d} := by
    rintro t d A' ⟨S, _, rfl⟩
    have ht1 : t < t + 2 := by omega
    have ht2 : t + 1 < t + 2 := by omega
    let piece : (Fin (t + 2) → ExploreState V) → Set (CoupledSpace G) := fun f ↦
      if f ∈ S ∧ stepSrc r G D (f ⟨t, ht1⟩) = d then
        {ω | hist t ω = f ∘ Fin.castSucc} ∩
          {ω | stepExploreState r G D (f ⟨t, ht1⟩)
            (fun i ↦ if i ∈ d then Z i ω else false) = f ⟨t + 1, ht2⟩}
      else ∅
    refine ⟨⋃ f : Fin (t + 2) → ExploreState V, piece f, ?_, ?_⟩
    · refine @MeasurableSet.iUnion _ _ (ℱ t ⊔ TauCeti.Probability.blockSigma Z (d : Set I)) _ _
        fun f ↦ ?_
      dsimp only [piece]
      split_ifs
      · refine @MeasurableSet.inter _ (ℱ t ⊔ TauCeti.Probability.blockSigma Z (d : Set I)) _ _
          ((le_sup_left : ℱ t ≤ ℱ t ⊔ TauCeti.Probability.blockSigma Z (d : Set I)) _
            ⟨({f ∘ Fin.castSucc} : Set (Fin (t + 1) → ExploreState V)), trivial, rfl⟩) ?_
        let g : (d → Bool) → ExploreState V := fun φ ↦
          stepExploreState r G D (f ⟨t, ht1⟩)
            (fun i ↦ if hi : i ∈ d then φ ⟨i, hi⟩ else false)
        have hpre : {ω : CoupledSpace G |
              stepExploreState r G D (f ⟨t, ht1⟩)
                (fun i ↦ if i ∈ d then Z i ω else false) = f ⟨t + 1, ht2⟩} =
            (fun ω (i : d) ↦ Z i.1 ω) ⁻¹' {φ : d → Bool | g φ = f ⟨t + 1, ht2⟩} := rfl
        rw [hpre]
        refine (le_sup_right : TauCeti.Probability.blockSigma Z (d : Set I) ≤
          ℱ t ⊔ TauCeti.Probability.blockSigma Z (d : Set I)) _ ?_
        rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
        exact ⟨_, Set.Countable.measurableSet (Set.to_countable _), rfl⟩
      · exact @MeasurableSet.empty _ (ℱ t ⊔ TauCeti.Probability.blockSigma Z (d : Set I))
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, piece]
      constructor
      · rintro ⟨hS, hd⟩
        refine ⟨⟨hist (t + 1) ω, ?_⟩, hd⟩
        have hsrc : stepSrc r G D (hist (t + 1) ω ⟨t, ht1⟩) = d := hd
        split_ifs with hcond
        · refine ⟨rfl, ?_⟩
          change stepExploreState r G D (exploreTrace r G D x ω t)
              (fun i ↦ if i ∈ d then Z i ω else false) =
            exploreTrace r G D x ω (t + 1)
          rw [exploreTrace_succ]
          dsimp only [D_src] at hd
          symm
          exact stepExploreState_congr_stepSrc r G D (exploreTrace r G D x ω t)
            (fun i hi ↦ by simp [Z, hd ▸ hi])
        · exact False.elim (hcond ⟨hS, hsrc⟩)
      · rintro ⟨⟨f, hf⟩, hd⟩
        split_ifs at hf with hcond
        · rcases hf with ⟨hhist, hstep⟩
          have hfun : hist (t + 1) ω = f := by
            funext ⟨s, hs⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
            · exact congrFun hhist ⟨s, hs'⟩
            · have ht_eq : exploreTrace r G D x ω t = f ⟨t, ht1⟩ :=
                congrFun hhist ⟨t, Nat.lt_succ_self t⟩
              change exploreTrace r G D x ω (t + 1) = f ⟨t + 1, hs⟩
              have hfin : (⟨t + 1, hs⟩ : Fin (t + 2)) = ⟨t + 1, ht2⟩ := rfl
              rw [hfin, exploreTrace_succ, ht_eq]
              have hstep' : stepExploreState r G D (f ⟨t, ht1⟩)
                  (fun i ↦ if i ∈ d then Z i ω else false) = f ⟨t + 1, ht2⟩ := hstep
              refine Eq.trans ?_ hstep'
              exact stepExploreState_congr_stepSrc r G D (f ⟨t, ht1⟩)
                fun i hi ↦ by dsimp only [Z]; simp [hcond.2 ▸ hi]
          exact ⟨hfun ▸ hcond.1, hd⟩
        · exact False.elim hf
  have h0_unused : UnusedCoordProductLaw P Z μ (ℱ 0) (R_src 0) := by
    have hR0 : R_src 0 = fun _ ↦ ∅ := funext fun ω ↦ by simp [R_src]
    rw [hR0, hℱ0]
    exact unusedCoordProductLaw_initial hZ hZ_indep hZ_law
      (indep_bot_left (TauCeti.Probability.blockSigma Z Set.univ))
  have hR_meas : ∀ t (F : Finset I), MeasurableSet[ℱ t] {ω | Disjoint (F : Set I) (R_src t ω)} :=
    fun t F ↦ by
      refine ⟨{f : Fin (t + 1) → ExploreState V |
        Disjoint (F : Set I) (((Finset.range t).attach.biUnion fun s ↦
          stepSrc r G D (f ⟨s.1, Nat.lt_succ_of_lt (Finset.mem_range.mp s.2)⟩) : Finset I) :
            Set I)},
        trivial, ?_⟩
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hist]
      suffices h : (((Finset.range t).attach.biUnion fun s ↦
          stepSrc r G D (exploreTrace r G D x ω s.1) : Finset I) : Set I) = R_src t ω by
        rw [h]
      ext i
      simp [R_src, D_src]
  have hD_meas : ∀ t (d : Finset I), MeasurableSet[ℱ t] {ω | D_src t ω = d} := fun t d ↦
    ⟨{f : Fin (t + 1) → ExploreState V | stepSrc r G D (f ⟨t, Nat.lt_succ_self t⟩) = d},
     trivial, rfl⟩
  have hD_disj : ∀ t ω, Disjoint (D_src t ω : Set I) (R_src t ω) := fun t ω ↦ by
    dsimp only [D_src, R_src]
    rw [Finset.disjoint_coe, Finset.disjoint_biUnion_right]
    intro s hs
    exact (disjoint_stepSrc_of_lt r G D x ω (Finset.mem_range.mp hs)).symm
  have hU_all : ∀ t, UnusedCoordProductLaw P Z μ (ℱ t) (R_src t) :=
    (unusedCoordProductLaw_nat_limit hZ hℱ_le hℱ_mono hR_meas
      (fun t ω ↦ by
        dsimp only [R_src]
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.coe_union, Set.union_comm])
      hD_meas hD_disj hℱ_step h0_unused).1
  have hY_meas : ∀ u, Measurable (Y u) := fun u ↦ measurable_coupledTree_eval r G D x u
  have hA_meas : ∀ t u, MeasurableSet[ℱ t] {ω | u ∈ A_out t ω} := fun t u ↦
    ⟨{f : Fin (t + 1) → ExploreState V |
      ∃ s : Fin t, u ∈ stepOut (f ⟨s.1, Nat.lt_succ_of_lt s.2⟩)},
     trivial, by ext ω; simp [A_out, B_out, hist, Fin.exists_iff]⟩
  have hY_assigned : ∀ t (u : List ℕ) (U : Set ℕ), MeasurableSet U →
      MeasurableSet[ℱ t] {ω | u ∈ A_out t ω ∧ Y u ω ∈ U} := by
    intro t u U _
    refine ⟨{f : Fin (t + 1) → ExploreState V |
      ∃ s : Fin t, stepOut (f ⟨s.1, Nat.lt_succ_of_lt s.2⟩) = {u} ∧
        (f ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩).lastCount ∈ U},
      trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_out, B_out, Finset.mem_coe,
      Finset.mem_biUnion, Finset.mem_range, hist]
    constructor
    · intro h
      rcases h with ⟨s, hso, hlast⟩
      rcases hcq : (exploreTrace r G D x ω s.1).curQueue with _ | ⟨⟨z, v⟩, rest⟩
      · simp [stepOut_def, hcq] at hso
      · simp only [stepOut_def, hcq, Finset.singleton_inj] at hso
        subst hso
        dsimp only [Y]
        exact ⟨⟨s.1, s.2, by simp [stepOut_def, hcq]⟩,
          (coupledTree_eq_lastCount r G D x ω hcq) ▸ hlast⟩
    · intro h
      rcases h with ⟨⟨s, hs, hus⟩, hY⟩
      rcases hcq : (exploreTrace r G D x ω s).curQueue with _ | ⟨⟨z, v⟩, rest⟩
      · simp [stepOut_def, hcq] at hus
      · simp only [stepOut_def, hcq, Finset.mem_singleton] at hus
        subst hus
        dsimp only [Y] at hY
        exact ⟨⟨s, hs⟩, by simp [stepOut_def, hcq],
          (coupledTree_eq_lastCount r G D x ω hcq).symm ▸ hY⟩
  have hB_meas : ∀ t (d : Finset (List ℕ)), MeasurableSet[ℱ t] {ω | B_out t ω = d} := fun t d ↦
    ⟨{f : Fin (t + 1) → ExploreState V | stepOut (f ⟨t, Nat.lt_succ_self t⟩) = d},
     trivial, rfl⟩
  have hB_disj : ∀ t ω, Disjoint (B_out t ω : Set (List ℕ)) (A_out t ω) := fun t ω ↦ by
    dsimp only [B_out, A_out]
    rw [Finset.disjoint_coe, Finset.disjoint_biUnion_right]
    intro s hs
    exact (disjoint_stepOut_of_lt r G D x ω (Finset.mem_range.mp hs)).symm
  have hB_law : ∀ t (d : Finset (List ℕ)) (E : Set (CoupledSpace G)),
      MeasurableSet[ℱ t] E → E ⊆ {ω | B_out t ω = d} →
      ∀ (C : List ℕ → Set ℕ), (∀ u ∈ d, MeasurableSet (C u)) →
        P (E ∩ {ω | ∀ u ∈ d, Y u ω ∈ C u}) = P E * ∏ u ∈ d, ν u (C u) := by
    intro t d E hE hEd C hC
    have hE_part : ∀ (S : Set (CoupledSpace G)),
        S = ⋃ st : ExploreState V, S ∩ {ω | exploreTrace r G D x ω t = st} := fun S ↦ by ext; simp
    have hpair : Pairwise (fun st₁ st₂ : ExploreState V ↦
        Disjoint {ω : CoupledSpace G | exploreTrace r G D x ω t = st₁}
          {ω | exploreTrace r G D x ω t = st₂}) :=
      fun st₁ st₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hC_meas : MeasurableSet {ω : CoupledSpace G | ∀ u ∈ d, Y u ω ∈ C u} := by
      convert Finset.measurableSet_biInter d fun u hu ↦ (hY_meas u) (hC u hu)
      simp
    nth_rw 1 [hE_part (E ∩ {ω | ∀ u ∈ d, Y u ω ∈ C u})]
    nth_rw 2 [hE_part E]
    rw [measure_iUnion (fun s₁ s₂ h ↦ (hpair h).mono Set.inter_subset_right Set.inter_subset_right)
        (fun st ↦
          ((hℱ_le t _ hE).inter hC_meas).inter (measurableSet_exploreTrace_eq r G D x t st)),
      measure_iUnion (fun s₁ s₂ h ↦ (hpair h).mono Set.inter_subset_right Set.inter_subset_right)
        (fun st ↦ (hℱ_le t _ hE).inter (measurableSet_exploreTrace_eq r G D x t st)),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun st ↦ ?_
    let E_st := E ∩ {ω | exploreTrace r G D x ω t = st}
    have hEst_meas : MeasurableSet[ℱ t] E_st :=
      hE.inter ⟨{f : Fin (t + 1) → ExploreState V | f ⟨t, Nat.lt_succ_self t⟩ = st}, trivial, rfl⟩
    by_cases hst_d : stepOut st = d
    · rcases hcq : st.curQueue with _ | ⟨⟨z, u⟩, rest⟩
      · have hd_empty : d = ∅ := by rw [← hst_d, stepOut_def, hcq]
        subst hd_empty
        simp
      · have hd_sing : d = {u} := by rw [← hst_d, stepOut_def, hcq]
        subst hd_sing
        let F_st := stepSrc r G D st
        have hdisj_Est : E_st ∩ {ω | Disjoint (F_st : Set I) (R_src t ω)} = E_st := by
          rw [Set.inter_eq_left]
          intro ω ⟨_, htr⟩
          dsimp only [F_st, D_src] at *
          rw [← htr]
          exact hD_disj t ω
        have hmap_Est := (hU_all t).map_restrict_eq hZ hEst_meas F_st
        rw [hdisj_Est] at hmap_Est
        have hY_st : ∀ v ∈ ({u} : Finset (List ℕ)), ∀ ω ∈ E_st,
            Y v ω = ∑ i ∈ F_st, if Z i ω then (1 : ℕ) else 0 := by
          intro v hv ω ⟨_, htr⟩
          rw [Finset.mem_singleton.mp hv]
          have hcq_ω : (exploreTrace r G D x ω t).curQueue = (z, u) :: rest := htr.symm ▸ hcq
          dsimp only [Y]
          rw [coupledTree_eq_lastCount r G D x ω hcq_ω]
          have hlast : (exploreTrace r G D x ω (t + 1)).lastCount =
              ∑ j : Fin (targetTrialCount D u),
                if Z (trialCoord r G D st.occ z u j) ω then 1 else 0 := by
            rw [exploreTrace_succ, stepExploreState_def, hcq_ω, htr]
          rw [hlast]
          dsimp only [F_st]
          rw [stepSrc_def, hcq]
          symm
          exact Finset.sum_image fun j₁ _ j₂ _ h ↦ trialCoord_injective r G D st.occ z u h
        have hres := measure_inter_forall_sum_bernoulli hZ p hmap_Est
          (fun _ _ ↦ Finset.Subset.refl _) (by simp) hY_st hC
        have hcard_Fst : F_st.card = targetTrialCount D u := by
          dsimp only [F_st]
          rw [stepSrc_def, hcq,
            Finset.card_image_of_injective _ (trialCoord_injective r G D st.occ z u),
            Finset.card_univ, Fintype.card_fin]
        have hset_eq : E ∩ {ω | ∀ v ∈ ({u} : Finset (List ℕ)), Y v ω ∈ C v} ∩
            {ω | exploreTrace r G D x ω t = st} =
            E_st ∩ {ω | ∀ v ∈ ({u} : Finset (List ℕ)), Y v ω ∈ C v} := by
          ext ω
          simp only [E_st, Set.mem_inter_iff, Set.mem_ofPred_eq]
          tauto
        rw [hset_eq]
        simpa [E_st, hcard_Fst, ν] using hres
    · have hemp : E ∩ {ω | ∀ u ∈ d, Y u ω ∈ C u} ∩ {ω | exploreTrace r G D x ω t = st} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hωE, _⟩, htr⟩
        have hB := hEd hωE
        simp only [B_out, htr, Set.mem_ofPred_eq] at hB
        exact hst_d hB
      have hemp2 : E ∩ {ω | exploreTrace r G D x ω t = st} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hωE, htr⟩
        have hB := hEd hωE
        simp only [B_out, htr, Set.mem_ofPred_eq] at hB
        exact hst_d hB
      rw [hemp, hemp2]
      simp
  have hunused : UnusedCoordProductLaw P Y ν (⨆ t, ℱ t) (fun ω ↦ ⋃ t, A_out t ω) := by
    let T := 3 * Fintype.card V
    have hsup_eq : (⨆ t, ℱ t) = ℱ T := by
      refine le_antisymm (iSup_le fun t ↦ ?_) (le_iSup ℱ T)
      rcases le_total t T with htT | hTt
      · exact hℱ_mono htT
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTt
        let proj : (Fin (T + 1) → ExploreState V) → (Fin (T + k + 1) → ExploreState V) :=
          fun f s ↦ if hs : s.1 < T + 1 then f ⟨s.1, hs⟩ else f ⟨T, Nat.lt_succ_self T⟩
        have hcomp : hist (T + k) = proj ∘ hist T := by
          funext ω ⟨s, hs⟩
          simp only [Function.comp_apply, proj, hist]
          split_ifs with hsT
          · rfl
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ s by omega)
            exact exploreTrace_add_eq_of_terminal r G D x ω m
        dsimp only [ℱ]
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
    have hB_term : ∀ ω (t : ℕ), T ≤ t → B_out t ω = ∅ := by
      intro ω t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hcq := (exploreTrace_terminal_of_le r G D x ω le_rfl).1
      dsimp only [B_out]
      rw [stepOut_def, exploreTrace_add_eq_of_terminal r G D x ω k, hcq]
    have hD_term : ∀ ω (t : ℕ), T ≤ t → D_src t ω = ∅ := by
      intro ω t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hcq := (exploreTrace_terminal_of_le r G D x ω le_rfl).1
      dsimp only [D_src]
      rw [stepSrc_def, exploreTrace_add_eq_of_terminal r G D x ω k, hcq]
    have hA_eq : (fun ω ↦ ⋃ t, A_out t ω) = A_out T := by
      ext ω u
      simp only [Set.mem_iUnion, A_out, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨?_, fun h ↦ ⟨T, h⟩⟩
      rintro ⟨t, s, hst, hus⟩
      by_cases hsT : s < T
      · exact ⟨s, hsT, hus⟩
      · simp [hB_term ω s (by omega)] at hus
    rw [hsup_eq, hA_eq]
    intro A hA F C hC
    let A' := A ∩ {ω | Disjoint (F : Set (List ℕ)) (A_out T ω)}
    have hA'_meas : MeasurableSet[ℱ T] A' :=
      hA.inter ⟨{f : Fin (T + 1) → ExploreState V |
        ∀ u ∈ F, ∀ s : Fin T, u ∉ stepOut (f ⟨s.1, Nat.lt_succ_of_lt s.2⟩)},
       trivial, by ext ω; simp [A_out, B_out, hist, Set.disjoint_left, Fin.forall_iff]⟩
    let blk : List ℕ → Finset I := fun u ↦
      (Finset.univ : Finset (Fin (targetTrialCount D u))).image fun j ↦ Sum.inr (u, j.1)
    let F_src : Finset I := F.biUnion blk
    have hdisj_A' : A' ∩ {ω | Disjoint (F_src : Set I) (R_src T ω)} = A' := by
      rw [Set.inter_eq_left]
      rintro ω ⟨_, hdisj⟩
      change Disjoint (F_src : Set I) (R_src T ω)
      dsimp only [R_src]
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro i hiF hiR
      simp only [F_src, blk, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and] at hiF
      rcases hiF with ⟨u, huF, j, rfl⟩
      simp only [D_src, Finset.mem_biUnion, Finset.mem_range] at hiR
      rcases hiR with ⟨s, hsT, his⟩
      rcases hcq : (exploreTrace r G D x ω s).curQueue with _ | ⟨⟨z, v⟩, rest⟩
      · simp [stepSrc_def, hcq] at his
      · simp only [stepSrc_def, hcq, Finset.mem_image, Finset.mem_univ, true_and] at his
        rcases his with ⟨k, hk⟩
        rw [trialCoord_def] at hk
        dsimp only at hk
        by_cases hkc :
            (k : ℕ) < (candNeighbors r G (exploreTrace r G D x ω s).occ z).length
        · simp only [hkc, ↓reduceDIte] at hk
          exact False.elim (Sum.inl_ne_inr hk)
        · simp only [hkc, ↓reduceDIte] at hk
          obtain ⟨huv, _⟩ := Prod.mk.inj (Sum.inr.inj hk)
          subst huv
          refine Set.disjoint_left.mp hdisj huF (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨s, Finset.mem_range.mpr hsT, ?_⟩))
          simp [B_out, stepOut_def, hcq]
    have hmap_A' := (hU_all T).map_restrict_eq hZ hA'_meas F_src
    rw [hdisj_A'] at hmap_A'
    have hblk_mem : ∀ u i, i ∈ blk u ↔
        ∃ j : Fin (targetTrialCount D u), Sum.inr (u, j.1) = i := fun u i ↦ by
      dsimp only [blk]
      rw [Finset.mem_image]
      simp
    have hblk_disj : (F : Set (List ℕ)).PairwiseDisjoint blk := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i h1 h2
      rw [hblk_mem] at h1 h2
      rcases h1 with ⟨j₁, rfl⟩
      rcases h2 with ⟨j₂, h2⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
      exact hne h2.1.symm
    have hY_A' : ∀ u ∈ F, ∀ ω ∈ A',
        Y u ω = ∑ i ∈ blk u, if Z i ω then (1 : ℕ) else 0 := by
      intro u huF ω ⟨_, hdisj⟩
      have hnot : ∀ t, u ∉ stepOut (exploreTrace r G D x ω t) := by
        intro t
        by_cases htT : t < T
        · exact fun h ↦ Set.disjoint_left.mp hdisj huF
            (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htT, h⟩))
        · intro h
          rw [show stepOut (exploreTrace r G D x ω t) = B_out t ω from rfl,
            hB_term ω t (by omega)] at h
          exact Finset.notMem_empty u h
      dsimp only [Y]
      rw [coupledTree_eq_aux_of_notMem r G D x ω hnot]
      symm
      exact Finset.sum_image fun j₁ _ j₂ _ h ↦ Fin.ext (Prod.mk.inj (Sum.inr.inj h)).2
    have hres := measure_inter_forall_sum_bernoulli hZ p hmap_A'
      (fun u hu ↦ Finset.subset_biUnion_of_mem blk hu) hblk_disj hY_A' hC
    have hcard_blk : ∀ u, (blk u).card = targetTrialCount D u := fun u ↦ by
      have hinj : Function.Injective fun j : Fin (targetTrialCount D u) ↦
          (Sum.inr (u, j.1) : I) := fun j₁ j₂ h ↦
        Fin.ext (Prod.mk.inj (Sum.inr.inj h)).2
      exact (Finset.card_image_of_injective Finset.univ hinj).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
    simpa [A', hcard_blk, ν] using hres
  have hfinal := (adaptive_deferred_output_nat (le_of_eq hℱ0.symm) hℱ_le hℱ_mono ν
    (fun ω ↦ by
      dsimp only [A_out]
      rw [Finset.range_zero, Finset.biUnion_empty, Finset.coe_empty])
    (fun t ω ↦ by
      dsimp only [A_out]
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.coe_union, Set.union_comm])
    hY_meas hA_meas hY_assigned hB_meas hB_disj hB_law hunused).1
  have hpi_eq : Measure.infinitePi ν = branchingMeasure D p := by
    rw [branchingMeasure_def, ProbabilityTheory.gwTwoStageTreeMeasure_def]
    congr 1 with u
    by_cases hu : u = [] <;> simp [ν, targetTrialCount_def, hu]
  exact hfinal.trans hpi_eq

end PushforwardLaw

/-! ### 2. Stochastic domination and branching moment bounds -/

section StochasticDominationAndMoments

/-- First-order stochastic domination $Y_n \preceq X_n$ of the birth process generation size
by the two-stage Galton–Watson generation size: upper-tail and CDF comparisons for every
generation $n \ge 0$. -/
theorem branching_particle_domination {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (x : V)
    (p : unitInterval) (n : ℕ) :
    (∀ k : ℕ,
      (G.bondMeasure p) {ω₁ | k ≤ birthGenCount r G ω₁ x n} ≤
        (branchingMeasure D p) {τ | k ≤ branchingGen τ n}) ∧
      ∀ t : ℝ,
        cdf ((branchingMeasure D p).map fun τ ↦ (branchingGen τ n : ℝ)) t ≤
          cdf ((G.bondMeasure p).map fun ω₁ ↦ (birthGenCount r G ω₁ x n : ℝ)) t := by
  classical
  let P := coupledMeasure G p
  have hmp_fst : MeasurePreserving Prod.fst P (G.bondMeasure p) := measurePreserving_fst
  have hmp_tree : MeasurePreserving (coupledTree r G D x) P (branchingMeasure D p) :=
    ⟨measurable_coupledTree r G D x, coupledTree_law r G D x p⟩
  have hmeas_Y : Measurable (fun ω₁ : G.edgeSet → Bool ↦ birthGenCount r G ω₁ x n) :=
    fun s _ ↦ by rw [measurableSpace_pi_bool_eq_top]; trivial
  refine ⟨fun k ↦ ?_, fun t ↦ ?_⟩
  · change (G.bondMeasure p) ((fun ω₁ ↦ birthGenCount r G ω₁ x n) ⁻¹' Set.Ici k) ≤
      (branchingMeasure D p) ((fun τ ↦ branchingGen τ n) ⁻¹' Set.Ici k)
    rw [← hmp_fst.measure_preimage (hmeas_Y measurableSet_Ici).nullMeasurableSet,
      ← hmp_tree.measure_preimage ((measurable_branchingGen n) measurableSet_Ici).nullMeasurableSet]
    exact measure_mono fun ω hω ↦ le_trans hω (birthGenCount_le_branchingGen r G D hreg x n ω)
  · have hmeas_YR : Measurable (fun ω₁ : G.edgeSet → Bool ↦ (birthGenCount r G ω₁ x n : ℝ)) :=
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp hmeas_Y
    have hmeas_XR : Measurable (fun τ : List ℕ → ℕ ↦ (branchingGen τ n : ℝ)) :=
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_branchingGen n)
    have hlaw_Y : HasLaw (fun ω : CoupledSpace G ↦ (birthGenCount r G ω.1 x n : ℝ))
        ((G.bondMeasure p).map fun ω₁ ↦ (birthGenCount r G ω₁ x n : ℝ)) P :=
      ⟨(hmeas_YR.comp measurable_fst).aemeasurable, by
        rw [show (fun ω : CoupledSpace G ↦ (birthGenCount r G ω.1 x n : ℝ)) =
            (fun ω₁ : G.edgeSet → Bool ↦ (birthGenCount r G ω₁ x n : ℝ)) ∘ Prod.fst from rfl,
          ← Measure.map_map hmeas_YR measurable_fst, hmp_fst.map_eq]⟩
    have hlaw_X : HasLaw (fun ω : CoupledSpace G ↦ (branchingGen (coupledTree r G D x ω) n : ℝ))
        ((branchingMeasure D p).map fun τ ↦ (branchingGen τ n : ℝ)) P :=
      ⟨(hmeas_XR.comp (measurable_coupledTree r G D x)).aemeasurable, by
        rw [show (fun ω : CoupledSpace G ↦ (branchingGen (coupledTree r G D x ω) n : ℝ)) =
            (fun τ : List ℕ → ℕ ↦ (branchingGen τ n : ℝ)) ∘ coupledTree r G D x from rfl,
          ← Measure.map_map hmeas_XR (measurable_coupledTree r G D x), hmp_tree.map_eq]⟩
    exact hlaw_Y.cdf_le_of_ae_le hlaw_X
      (ae_of_all P fun ω ↦ Nat.cast_le.mpr (birthGenCount_le_branchingGen r G D hreg x n ω)) t

/-- Comparison of $k$-th moments between the open bond cluster size $S = |C_x|$ and the
cumulative total progeny $\bar X_{N - 1}$ of the two-stage branching process up to generation
$N - 1$, where $N = |V|$. -/
theorem integral_clusterSize_pow_le_branchingTotalProgeny {V : Type*} [Fintype V]
    (r : LinearOrder V) (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ)
    (hreg : G.IsRegularOfDegree D) (x : V) (p : unitInterval) (k : ℕ) :
    ∫ ω₁, (clusterSize G ω₁ x : ℝ) ^ k ∂(G.bondMeasure p) ≤
      ∫ τ, (branchingTotalProgeny τ (Fintype.card V - 1) : ℝ) ^ k ∂(branchingMeasure D p) := by
  let _ : Nonempty V := ⟨x⟩
  let P := coupledMeasure G p
  have hmp_fst : MeasurePreserving Prod.fst P (G.bondMeasure p) := measurePreserving_fst
  have hmp_tree : MeasurePreserving (coupledTree r G D x) P (branchingMeasure D p) :=
    ⟨measurable_coupledTree r G D x, coupledTree_law r G D x p⟩
  have hf_meas : StronglyMeasurable (fun ω₁ : G.edgeSet → Bool ↦ (clusterSize G ω₁ x : ℝ) ^ k) :=
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ k)).comp
      (measurable_clusterSize G x)).stronglyMeasurable
  have hg_meas : StronglyMeasurable
      (fun τ : List ℕ → ℕ ↦ (branchingTotalProgeny τ (Fintype.card V - 1) : ℝ) ^ k) :=
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ k)).comp
      (measurable_branchingTotalProgeny (Fintype.card V - 1))).stronglyMeasurable
  rw [← hmp_fst.map_eq, integral_map measurable_fst.aemeasurable hf_meas.aestronglyMeasurable,
    ← hmp_tree.map_eq,
    integral_map (measurable_coupledTree r G D x).aemeasurable hg_meas.aestronglyMeasurable]
  have hint1 : Integrable (fun ω : CoupledSpace G ↦ (clusterSize G ω.1 x : ℝ) ^ k) P := by
    change Integrable ((fun ω₁ : G.edgeSet → Bool ↦ (clusterSize G ω₁ x : ℝ) ^ k) ∘ Prod.fst) P
    rw [← integrable_map_measure]
    · rw [hmp_fst.map_eq]
      exact integrable_clusterSize_pow G p x k
    · rw [hmp_fst.map_eq]
      exact hf_meas.aestronglyMeasurable
    · exact measurable_fst.aemeasurable
  have hint2 : Integrable (fun ω : CoupledSpace G ↦
      (branchingTotalProgeny (coupledTree r G D x ω) (Fintype.card V - 1) : ℝ) ^ k) P := by
    change Integrable
      ((fun τ : List ℕ → ℕ ↦ (branchingTotalProgeny τ (Fintype.card V - 1) : ℝ) ^ k) ∘
        coupledTree r G D x) P
    rw [← integrable_map_measure]
    · rw [hmp_tree.map_eq]
      exact integrable_branchingTotalProgeny_pow D p (Fintype.card V - 1) k
    · rw [hmp_tree.map_eq]
      exact hg_meas.aestronglyMeasurable
    · exact (measurable_coupledTree r G D x).aemeasurable
  refine integral_mono_ae hint1 hint2 (ae_of_all P fun ω ↦ ?_)
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) k
  rw [clusterSize_def, ncard_bondCluster_eq_sum_birthGenCount r G ω.1 x,
    branchingTotalProgeny_eq_sum, Nat.sub_add_cancel Fintype.card_pos]
  exact Finset.sum_le_sum fun n _ ↦ birthGenCount_le_branchingGen r G D hreg x n ω

/-- Per-vertex first- and second-moment upper bounds for the open bond cluster size $S = |C_x|$
on a finite $D$-regular graph $G$ with $N = |V|$ vertices and parameter $p \in [0, 1]$ in the
non-critical regime $\nu = (D - 1) p \ne 1$. -/
theorem branching_moment_bounds_at {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (p : unitInterval) (x : V)
    (hν : ((D : ℝ) - 1) * p ≠ 1) :
    let R : ℕ := Fintype.card V - 1
    let ν : ℝ := ((D : ℝ) - 1) * p
    ∫ ω, (clusterSize G ω x : ℝ) ∂(G.bondMeasure p) ≤
        1 + (D : ℝ) * p * ((1 - ν ^ R) / (1 - ν)) ∧
      ∫ ω, (clusterSize G ω x : ℝ) ^ 2 ∂(G.bondMeasure p) ≤
        (1 + (D : ℝ) * p * ((1 - ν ^ R) / (1 - ν))) ^ 2 +
          (D : ℝ) * p * (1 - p) / (1 - ν) ^ 2 *
            ((1 - ν ^ R) * (1 + ν ^ (R + 1)) / (1 - ν) - 2 * (R : ℝ) * ν ^ R) := by
  classical
  let r : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  refine ⟨?_, ?_⟩
  · simpa only [pow_one, integral_branchingTotalProgeny D p (Fintype.card V - 1) hν] using
      integral_clusterSize_pow_le_branchingTotalProgeny r G D hreg x p 1
  · simpa only [integral_branchingTotalProgeny_sq D p (Fintype.card V - 1) hν] using
      integral_clusterSize_pow_le_branchingTotalProgeny r G D hreg x p 2

/-- Uniform-vertex first- and second-moment upper bounds for the open bond cluster size $S$ on
a nonempty finite $D$-regular graph $G$ with $N = |V|$ vertices and parameter $p \in [0, 1]$
when $\nu = (D - 1) p \ne 1$. -/
theorem branching_moment_bounds {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ)
    (hreg : G.IsRegularOfDegree D) (p : unitInterval) (hν : ((D : ℝ) - 1) * p ≠ 1) :
    let R : ℕ := Fintype.card V - 1
    let ν : ℝ := ((D : ℝ) - 1) * p
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ∂(percolationModelMeasure G p) ≤
        1 + (D : ℝ) * p * ((1 - ν ^ R) / (1 - ν)) ∧
      ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ 2 ∂(percolationModelMeasure G p) ≤
        (1 + (D : ℝ) * p * ((1 - ν ^ R) / (1 - ν))) ^ 2 +
          (D : ℝ) * p * (1 - p) / (1 - ν) ^ 2 *
            ((1 - ν ^ R) * (1 + ν ^ (R + 1)) / (1 - ν) - 2 * (R : ℝ) * ν ^ R) :=
  ⟨integral_clusterSize_le_of_forall G p fun x ↦
    (branching_moment_bounds_at G D hreg p x hν).1,
   integral_clusterSize_pow_le_of_forall G p 2 fun x ↦
    (branching_moment_bounds_at G D hreg p x hν).2⟩

/-- Unconditional finite-sum first- and second-moment upper bounds for the open bond cluster
size $S$ on a nonempty finite $D$-regular graph $G$ with $N = |V|$ vertices for all
$p \in [0, 1]$ (including the critical parameter $(D - 1) p = 1$). -/
theorem branching_moment_bounds_all {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ)
    (hreg : G.IsRegularOfDegree D) (p : unitInterval) :
    let R : ℕ := Fintype.card V - 1
    let ν : ℝ := ((D : ℝ) - 1) * p
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ∂(percolationModelMeasure G p) ≤
        1 + (D : ℝ) * p * ∑ k ∈ Finset.range R, ν ^ k ∧
      ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ 2 ∂(percolationModelMeasure G p) ≤
        (1 + (D : ℝ) * p * ∑ k ∈ Finset.range R, ν ^ k) ^ 2 +
          (D : ℝ) * p * (1 - p) * ∑ j ∈ Finset.range R, ν ^ j *
            (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2 := by
  classical
  let r : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  refine ⟨integral_clusterSize_le_of_forall G p fun x ↦ ?_,
    integral_clusterSize_pow_le_of_forall G p 2 fun x ↦ ?_⟩
  · simpa only [pow_one, integral_branchingTotalProgeny_sum D p (Fintype.card V - 1)] using
      integral_clusterSize_pow_le_branchingTotalProgeny r G D hreg x p 1
  · simpa only [integral_branchingTotalProgeny_sq_sum D p (Fintype.card V - 1)] using
      integral_clusterSize_pow_le_branchingTotalProgeny r G D hreg x p 2

/-- Critical-regime first- and second-moment upper bounds for the open bond cluster size $S$ on
a nonempty finite $D$-regular graph $G$ with $N = |V|$ vertices when $(D - 1) p = 1$. -/
theorem branching_moment_bounds_critical {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (D : ℕ) (hreg : G.IsRegularOfDegree D) (p : unitInterval)
    (hν : ((D : ℝ) - 1) * p = 1) :
    let R : ℕ := Fintype.card V - 1
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ∂(percolationModelMeasure G p) ≤
        1 + (D : ℝ) * p * (R : ℝ) ∧
      ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ 2 ∂(percolationModelMeasure G p) ≤
        (1 + (D : ℝ) * p * (R : ℝ)) ^ 2 +
          (D : ℝ) * p * (1 - p) * ((R : ℝ) * ((R : ℝ) + 1) * (2 * (R : ℝ) + 1) / 6) := by
  classical
  let r : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  refine ⟨integral_clusterSize_le_of_forall G p fun x ↦ ?_,
    integral_clusterSize_pow_le_of_forall G p 2 fun x ↦ ?_⟩
  · simpa only [pow_one,
      integral_branchingTotalProgeny_of_nu_eq_one D p (Fintype.card V - 1) hν] using
      integral_clusterSize_pow_le_branchingTotalProgeny r G D hreg x p 1
  · simpa only [
      integral_branchingTotalProgeny_sq_of_nu_eq_one D p (Fintype.card V - 1) hν] using
      integral_clusterSize_pow_le_branchingTotalProgeny r G D hreg x p 2

end StochasticDominationAndMoments

end Papers.arxiv_2111_01982
