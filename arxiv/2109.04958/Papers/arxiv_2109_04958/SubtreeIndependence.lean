module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Chiaradonna, Nicolas Lanchier,
   "Bidirectional bond percolation model for the spread of information in financial markets",
   arXiv:2109.04958 (v1), https://arxiv.org/abs/2109.04958. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04958.SubtreeMoments
public import Papers.arxiv_2109_04958.ClusterMeasurability

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Marginal Subtree Progeny Laws and Mutual Independence of Partition Observables

Formalizes the distributional identities and disjoint-block independence structure for the subtree
partition observables in Chiaradonna and Lanchier (`arXiv:2109.04958v1`, Sections 2–5):

1. **Source survival and truncated geometric upward distance law**:
   `ae_replicate_zero_mem_ulamHarrisAliveSet`,
   `bidirGWMeasure_real_replicate_zero_mem_ulamHarrisAliveSet`, and
   `map_highestWetDist_bidirGWMeasure` (`\label{lem:D}`).
2. **Subtree total progeny pushforward laws (`\label{eq:subtrees}`)**:
   `map_subtreeWetSize_bidirGWMeasure` and `map_subtreeDiffWetSize_zero_bidirGWMeasure`,
   identifying the laws of $S(x_j)$ and $S(x_j \setminus x_{j+1})$ under `bidirGWMeasure μ p q`
   with `totalProgenyLaw` and `diffProgenyLaw`.
3. **Mutual independence of disjoint subtree observables**:
   `subtreePartitionObs`, `iIndepFun_subtreePartitionObs_bidirGWMeasure`,
   `indepFun_highestWetDist_subtreeDiffWetSize`, and `indepFun_pair_subtreePartitionObs`,
   established via disjoint coordinate blocks of the Ulam–Harris offspring and bidirectional bond
   product measure.

## Main declarations

- `ae_replicate_zero_mem_ulamHarrisAliveSet`,
  `bidirGWMeasure_real_replicate_zero_mem_ulamHarrisAliveSet`,
  `map_highestWetDist_bidirGWMeasure`: almost-sure survival and truncated geometric upward
  distance law.
- `map_subtreeWetSize_bidirGWMeasure`, `map_subtreeDiffWetSize_zero_bidirGWMeasure`: subtree
  total progeny pushforward laws (`\label{eq:subtrees}`).
- `subtreePartitionObs`, `iIndepFun_subtreePartitionObs_bidirGWMeasure`,
  `indepFun_highestWetDist_subtreeDiffWetSize`, `indepFun_pair_subtreePartitionObs`: mutual
  independence of the subtree partition observables.

## Source correspondence

- `percolation.tex` (`arXiv:2109.04958v1`):
  - Section 3 (`\label{lem:D}`, `\eqref{eq:subtrees}`, lines 183–287).
  - Section 4 (`\eqref{eq:size}`, lines 306–320) & Section 5 (`\eqref{eq:second}`, lines 365–378).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2109_04958

/-! ### 0. Private disjoint-block independence helpers -/

section Helpers

universe u

private lemma iIndepFun_of_blockSigma {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : ∀ k, Ω → β k} (hZ : iIndepFun Z μ) (hZ_meas : ∀ k, Measurable (Z k))
    {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {B : ι → Set κ} (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {f : ∀ i, Ω → γ i} (hf : ∀ i, Measurable[TauCeti.Probability.blockSigma Z (B i)] (f i)) :
    iIndepFun f μ := by
  classical
  have hprob : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hs
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi ↦ hB (fun heq ↦ ha (heq ▸ hi))
    have hs_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ s, B i)]
        (⋂ i ∈ s, f i ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦
        TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
          (hf i (hs i (Finset.mem_insert_of_mem hi)))
    rw [(Indep_iff _ _ _).1 (TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisj)
      _ _ (hf a (hs a (Finset.mem_insert_self a s))) hs_meas,
      ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]

private abbrev SumType {ι κ : Type*} (β : ι → Type u) (γ : κ → Type u) : ι ⊕ κ → Type u :=
  Sum.elim β γ

@[instance_reducible]
private def sumMeasSpace {ι κ : Type*} {β : ι → Type u} {γ : κ → Type u}
    [inst_β : ∀ i, MeasurableSpace (β i)] [inst_γ : ∀ j, MeasurableSpace (γ j)] :
    ∀ k : ι ⊕ κ, MeasurableSpace (SumType β γ k) :=
  Sum.rec inst_β inst_γ

attribute [local instance] sumMeasSpace

private def sumFun {Ω₁ Ω₂ ι κ : Type*} {β : ι → Type u} {γ : κ → Type u}
    (X : ∀ i, Ω₁ → β i) (Y : ∀ j, Ω₂ → γ j) :
    ∀ k : ι ⊕ κ, Ω₁ × Ω₂ → SumType β γ k :=
  Sum.rec (fun i p ↦ X i p.1) (fun j p ↦ Y j p.2)

private lemma iIndepFun_prod_sumElim {Ω₁ Ω₂ ι κ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {β : ι → Type u} {γ : κ → Type u}
    [inst_β : ∀ i, MeasurableSpace (β i)] [inst_γ : ∀ j, MeasurableSpace (γ j)]
    {X : ∀ i, Ω₁ → β i} {Y : ∀ j, Ω₂ → γ j}
    (hX : iIndepFun X P₁) (hY : iIndepFun Y P₂) :
    iIndepFun (β := SumType β γ) (m := sumMeasSpace) (sumFun X Y) (P₁.prod P₂) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul (m := sumMeasSpace)]; intro S sets hS
  let S₁ : Finset ι := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset κ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hS_split : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by
    ext k; cases k <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨j, _, heq⟩; cases heq
  have hinter : (⋂ k ∈ S, sumFun X Y k ⁻¹' sets k) =
      (⋂ i ∈ S₁, X i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, Y j ⁻¹' sets (Sum.inr j)) := by
    ext ⟨ω₁, ω₂⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂,
      Finset.mem_preimage, sumFun]
    refine ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
      fun ⟨h₁, h₂⟩ k hk ↦ ?_⟩
    cases k with | inl i => exact h₁ i hk | inr j => exact h₂ j hk
  rw [hinter, Measure.prod_prod,
    hX.measure_inter_preimage_eq_mul S₁
      (fun i hi ↦ hS (Sum.inl i) (Finset.mem_preimage.mp hi)),
    hY.measure_inter_preimage_eq_mul S₂
      (fun j hj ↦ hS (Sum.inr j) (Finset.mem_preimage.mp hj))]
  nth_rw 1 [hS_split]
  rw [Finset.prod_union hdisj, Finset.prod_image Sum.inl_injective.injOn,
    Finset.prod_image Sum.inr_injective.injOn]
  refine congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ ?_) (Finset.prod_congr rfl fun j _ ↦ ?_)
  · have h1 : sumFun X Y (Sum.inl i) ⁻¹' sets (Sum.inl i) =
        (X i ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ := by
      ext p; simp only [sumFun, Set.mem_prod, Set.mem_univ, and_true]; exact Iff.rfl
    rw [h1, Measure.prod_prod, measure_univ, mul_one]
  · have h2 : sumFun X Y (Sum.inr j) ⁻¹' sets (Sum.inr j) =
        Set.univ ×ˢ (Y j ⁻¹' sets (Sum.inr j)) := by
      ext p; simp only [sumFun, Set.mem_prod, Set.mem_univ, true_and]; exact Iff.rfl
    rw [h2, Measure.prod_prod, measure_univ, one_mul]

private lemma map_prod_infinitePi_eval {α β γ : Type u} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (P₁ : Measure α) (P₂ : Measure β)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {f : α × β → γ} (hf : Measurable f) :
    ((Measure.infinitePi fun _ : ℕ ↦ P₁).prod (Measure.infinitePi fun _ : ℕ ↦ P₂)).map
      (fun u i ↦ f (u.1 i, u.2 i)) = Measure.infinitePi fun _ : ℕ ↦ (P₁.prod P₂).map f := by
  let M := (Measure.infinitePi fun _ : ℕ ↦ P₁).prod (Measure.infinitePi fun _ : ℕ ↦ P₂)
  have hm : Measurable (fun (u : (ℕ → α) × (ℕ → β)) (i : ℕ) ↦ f (u.1 i, u.2 i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)]
  let W := sumFun (fun (i : ℕ) (x : ℕ → α) ↦ x i) (fun (j : ℕ) (y : ℕ → β) ↦ y j)
  have hW : iIndepFun W M := iIndepFun_prod_sumElim
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P₁) (X := fun _ (x : α) ↦ x) fun _ ↦ measurable_id)
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P₂) (X := fun _ (x : β) ↦ x) fun _ ↦ measurable_id)
  have hind : iIndepFun (fun (i : ℕ) (u : (ℕ → α) × (ℕ → β)) ↦ f (u.1 i, u.2 i)) M := by
    refine iIndepFun_of_blockSigma hW
      (fun k : ℕ ⊕ ℕ ↦ by
        cases k with
        | inl i => exact (measurable_pi_apply i).comp measurable_fst
        | inr j => exact (measurable_pi_apply j).comp measurable_snd)
      (B := fun i : ℕ ↦ ({Sum.inl i, Sum.inr i} : Set (ℕ ⊕ ℕ))) (fun i j hij ↦ ?_) fun i ↦ ?_
    · dsimp only; rw [Set.disjoint_left]; intro k hk₁ hk₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk₁ hk₂
      rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h <;> simp_all
    · let g : (∀ k : ({Sum.inl i, Sum.inr i} : Set (ℕ ⊕ ℕ)),
          SumType (fun _ : ℕ ↦ α) (fun _ : ℕ ↦ β) k.1) → γ :=
        fun y ↦ f (y ⟨Sum.inl i, by simp⟩, y ⟨Sum.inr i, by simp⟩)
      have hg : Measurable[TauCeti.Probability.blockSigma W {Sum.inl i, Sum.inr i}]
          (g ∘ fun u ↦ fun k : ({Sum.inl i, Sum.inr i} : Set (ℕ ⊕ ℕ)) ↦ W k u) :=
        (hf.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).comp
          (Measurable.of_comap_le (TauCeti.Probability.blockSigma_eq_comap_restrict W _).ge)
      exact hg
  have hpre : ((fun u : (ℕ → α) × (ℕ → β) ↦ fun i ↦ f (u.1 i, u.2 i)) ⁻¹'
      (↑s : Set ℕ).pi fun x ↦ t x) =
      ⋂ i ∈ s, (fun u ↦ f (u.1 i, u.2 i)) ⁻¹' t i := by
    ext u; simp [Set.mem_pi]
  rw [hpre, hind.measure_inter_preimage_eq_mul s fun i _ ↦ ht i]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmarg : M.map (fun u ↦ (u.1 i, u.2 i)) = P₁.prod P₂ := by
    rw [show (fun u : (ℕ → α) × (ℕ → β) ↦ (u.1 i, u.2 i)) =
        Prod.map (fun a : ℕ → α ↦ a i) (fun b : ℕ → β ↦ b i) from rfl,
      ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hm_proj : Measurable (fun u : (ℕ → α) × (ℕ → β) ↦ (u.1 i, u.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hcomp_i : (fun u : (ℕ → α) × (ℕ → β) ↦ f (u.1 i, u.2 i)) =
      f ∘ (fun u ↦ (u.1 i, u.2 i)) := rfl
  rw [hcomp_i, ← Measure.map_apply (hf.comp hm_proj) (ht i),
    ← Measure.map_map hf hm_proj, hmarg]

private lemma measurable_sum_range_mul {Ω : Type*} [MeasurableSpace Ω] {N : Ω → ℕ}
    {ξ Z : ℕ → Ω → ℕ} (hN : Measurable N) (hξ : ∀ i, Measurable (ξ i))
    (hZ : ∀ i, Measurable (Z i)) :
    Measurable (fun ω ↦ ∑ i ∈ Finset.range (N ω), ξ i ω * Z i ω) :=
  (measurable_from_prod_countable_left
    (f := fun p : Ω × ℕ ↦ ∑ i ∈ Finset.range p.2, ξ i p.1 * Z i p.1)
    fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦ (hξ i).mul (hZ i)).comp
    (measurable_id.prodMk hN)

end Helpers

/-! ### 1. Marginal laws and almost-sure source survival -/

section MarginalsAndSurvival

private lemma clampUnit_coe_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clampUnit p : ℝ) = p := by
  simp [clampUnit, min_eq_right hp1, max_eq_right hp0]

private lemma map_fst_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) (P₂ : Measure β) [IsProbabilityMeasure P₂] :
    (P₁.prod P₂).map Prod.fst = P₁ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.prod_apply (measurable_fst hs)]
  have h : ∀ x : α, P₂ (Prod.mk x ⁻¹' (Prod.fst ⁻¹' s)) = s.indicator 1 x := fun x ↦ by
    by_cases hx : x ∈ s <;> simp [Set.preimage, hx]
  simp_rw [h]; exact lintegral_indicator_one hs

private lemma map_snd_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) (P₂ : Measure β) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    (P₁.prod P₂).map Prod.snd = P₂ := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.prod_apply (measurable_snd hs)]
  simp [Set.preimage]

private lemma bidirGWMeasure_map_treeDown (μ : Measure ℕ) (p q : ℝ) :
    (bidirGWMeasure μ p q).map (fun c ↦ (c.1, c.2.1)) =
      (gwTreeMeasure μ).prod (bernoulliHomMeasure (List ℕ) (clampUnit p)) := by
  rw [bidirGWMeasure_def, show (fun c : BidirGWConfig ↦ (c.1, c.2.1)) =
      Prod.map id (Prod.fst : (List ℕ → Bool) × (List ℕ → Bool) → List ℕ → Bool) from rfl,
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, map_fst_prod_prob]

private lemma bidirGWMeasure_map_up (μ : Measure ℕ) [IsProbabilityMeasure μ] (p q : ℝ) :
    (bidirGWMeasure μ p q).map (fun c ↦ c.2.2) = bernoulliHomMeasure (List ℕ) (clampUnit q) := by
  rw [bidirGWMeasure_def, show (fun c : BidirGWConfig ↦ c.2.2) =
      (Prod.snd : (List ℕ → Bool) × (List ℕ → Bool) → List ℕ → Bool) ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_snd measurable_snd, map_snd_prod_prob, map_snd_prod_prob]

private lemma measurableSet_replicate_zero_mem_ulamHarrisAliveSet (r : ℕ) :
    MeasurableSet {c : BidirGWConfig | List.replicate r 0 ∈ ulamHarrisAliveSet c.1} := by
  have h1 : ∀ u : List ℕ, Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u) := by
    intro u; induction u using List.reverseRecOn with
    | nil => simp [measurable_const]
    | append_singleton w i ihw =>
      simp_rw [ulamHarrisAlive_snoc]
      exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
        (ihw.prodMk ((measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp
          (measurable_pi_apply w)))
  exact (measurableSet_singleton true).preimage ((h1 (List.replicate r 0)).comp measurable_fst)

/-- When $\mu(\{0\}) = 0$, the canonical distance-$r$ source vertex `List.replicate r 0` is
almost surely alive under `bidirGWMeasure μ p q`. -/
theorem ae_replicate_zero_mem_ulamHarrisAliveSet (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (p q : ℝ) (r : ℕ) :
    ∀ᵐ c ∂bidirGWMeasure μ p q, List.replicate r 0 ∈ ulamHarrisAliveSet c.1 := by
  induction r with
  | zero => exact Eventually.of_forall fun c ↦ nil_mem_ulamHarrisAliveSet c.1
  | succ r ih =>
    have hmeas : Measurable (fun c : BidirGWConfig ↦ c.1 (List.replicate r 0)) :=
      (measurable_pi_apply (List.replicate r 0)).comp measurable_fst
    have hmap : (bidirGWMeasure μ p q).map (fun c ↦ c.1 (List.replicate r 0)) = μ := by
      rw [show (fun c : BidirGWConfig ↦ c.1 (List.replicate r 0)) =
          (fun ω : List ℕ → ℕ ↦ ω (List.replicate r 0)) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply _) measurable_fst, bidirGWMeasure_def,
        map_fst_prod_prob, gwTreeMeasure_map_eval]
    have hpos : ∀ᵐ c ∂bidirGWMeasure μ p q, 0 < c.1 (List.replicate r 0) := by
      rw [ae_iff, show {c : BidirGWConfig | ¬ 0 < c.1 (List.replicate r 0)} =
          (fun c ↦ c.1 (List.replicate r 0)) ⁻¹' {0} by ext c; simp,
        ← Measure.map_apply hmeas (measurableSet_singleton 0), hmap, hμ0]
    filter_upwards [ih, hpos] with c hc_alive hc_pos
    rw [List.replicate_succ', mem_ulamHarrisAliveSet_snoc_iff]; exact ⟨hc_alive, hc_pos⟩

/-- Real probability that `List.replicate r 0` is alive equals $1$ when $\mu(\{0\}) = 0$. -/
theorem bidirGWMeasure_real_replicate_zero_mem_ulamHarrisAliveSet (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hμ0 : μ {0} = 0) (p q : ℝ) (r : ℕ) :
    (bidirGWMeasure μ p q).real {c | List.replicate r 0 ∈ ulamHarrisAliveSet c.1} = 1 := by
  have hcompl : (bidirGWMeasure μ p q)
      {c | List.replicate r 0 ∈ ulamHarrisAliveSet c.1}ᶜ = 0 :=
    ae_iff.mp (ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r)
  have hreal := probReal_compl_eq_one_sub (μ := bidirGWMeasure μ p q)
    (measurableSet_replicate_zero_mem_ulamHarrisAliveSet r)
  rw [Measure.real, hcompl, ENNReal.toReal_zero] at hreal; linarith

private def finHighestWetDist (r : ℕ) (b : Fin r → Bool) : ℕ :=
  ((Finset.range (r + 1)).filter (fun k ↦ ∀ m : Fin r, m.1 < k → b m = true)).sup id

private lemma finHighestWetDist_cons_false {r : ℕ} (b' : Fin r → Bool) :
    finHighestWetDist (r + 1) (Fin.cons (α := fun _ ↦ Bool) false b') = 0 := by
  refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (Nat.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_range, id_eq] at hk ⊢
  by_contra hne; have := hk.2 ⟨0, Nat.succ_pos r⟩ (by simp; omega); simp at this

private lemma finHighestWetDist_cons_true {r : ℕ} (b' : Fin r → Bool) :
    finHighestWetDist (r + 1) (Fin.cons (α := fun _ ↦ Bool) true b') =
      finHighestWetDist r b' + 1 := by
  let F₁ := (Finset.range (r + 2)).filter
    (fun k ↦ ∀ m : Fin (r + 1), m.1 < k → Fin.cons (α := fun _ ↦ Bool) true b' m = true)
  let F₀ := (Finset.range (r + 1)).filter (fun k ↦ ∀ m : Fin r, m.1 < k → b' m = true)
  have hF₁ : F₁ = insert 0 (F₀.image (· + 1)) := by
    ext k; simp only [F₁, F₀, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_image]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, Nat.add_right_cancel_iff, exists_eq_right, false_or,
        Nat.add_lt_add_iff_right, and_congr_right_iff]
      intro _; refine ⟨fun h m hm ↦ by simpa using h m.succ (Nat.succ_lt_succ hm), fun h m hm ↦ ?_⟩
      cases m using Fin.cases with
      | zero => simp
      | succ m' => simpa using h m' (Nat.lt_of_succ_lt_succ hm)
  change F₁.sup id = F₀.sup id + 1
  rw [hF₁, Finset.sup_insert, Finset.sup_image, id_eq, Nat.zero_max]
  refine le_antisymm
    (Finset.sup_le fun k hk ↦ Nat.add_le_add_right (Finset.le_sup (f := id) hk) 1) ?_
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup F₀ ⟨0, by simp [F₀]⟩ id
  rw [ha_eq]; exact Finset.le_sup (f := id ∘ (· + 1)) ha

private lemma map_finHighestWetDist_bernoulliHomMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (r : ℕ) :
    (bernoulliHomMeasure (Fin r) (clampUnit q)).map (finHighestWetDist r) =
      truncatedGeomLaw q r := by
  induction r with
  | zero =>
    rw [show finHighestWetDist 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [finHighestWetDist],
      Measure.map_const, measure_univ, one_smul]
    simp [truncatedGeomLaw_def, ENNReal.ofReal_one]
  | succ r ih =>
    let e : (Bool × (Fin r → Bool)) ≃ᵐ (Fin (r + 1) → Bool) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ Bool) 0).symm
    have hmap_e : ((bernoulliMeasure true false (clampUnit q)).prod
        (bernoulliHomMeasure (Fin r) (clampUnit q))).map e =
        bernoulliHomMeasure (Fin (r + 1)) (clampUnit q) := by
      rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
        bernoulliProdMeasure_def, Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
      exact (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (r + 1) ↦ bernoulliMeasure true false (clampUnit q)) 0).symm.map_eq
    rw [← hmap_e, Measure.map_map (measurable_of_countable _) e.measurable]
    have hcomp : ∀ p : Bool × (Fin r → Bool),
        finHighestWetDist (r + 1) (e p) = if p.1 then finHighestWetDist r p.2 + 1 else 0 := by
      rintro ⟨a, b'⟩
      have he_eq : e (a, b') = Fin.cons (α := fun _ ↦ Bool) a b' := by
        ext i; cases i using Fin.cases <;> simp [e]
      rw [he_eq]; cases a
      · rw [finHighestWetDist_cons_false]; rfl
      · rw [finHighestWetDist_cons_true]; rfl
    have hcomp' : finHighestWetDist (r + 1) ∘ ⇑e =
        fun p : Bool × (Fin r → Bool) ↦ if p.1 then finHighestWetDist r p.2 + 1 else 0 :=
      funext hcomp
    rw [hcomp']
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs,
      Measure.prod_apply (measurable_of_countable _ hs)]
    have hq_coe : (clampUnit q : ℝ) = q := clampUnit_coe_of_mem_Icc hq0 hq1
    have hq_symm : ((unitInterval.symm (clampUnit q) : unitInterval) : ℝ) = 1 - q := by
      simp [unitInterval.coe_symm_eq, hq_coe]
    rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, hq_coe, hq_symm]
    have hpre_true :
        Prod.mk true ⁻¹' (fun p : Bool × (Fin r → Bool) ↦
          if p.1 = true then finHighestWetDist r p.2 + 1 else 0) ⁻¹' s =
        (fun x ↦ x + 1) ∘ finHighestWetDist r ⁻¹' s := by
      ext b'; simp
    have hfalse_term :
        (bernoulliHomMeasure (Fin r) (clampUnit q))
          (Prod.mk false ⁻¹' (fun p : Bool × (Fin r → Bool) ↦
            if p.1 = true then finHighestWetDist r p.2 + 1 else 0) ⁻¹' s) =
        s.indicator 1 0 := by
      by_cases h0 : 0 ∈ s
      · have hpre : Prod.mk false ⁻¹' (fun p : Bool × (Fin r → Bool) ↦
            if p.1 = true then finHighestWetDist r p.2 + 1 else 0) ⁻¹' s = Set.univ := by
          ext b'; simp [h0]
        simp [hpre, Set.indicator, h0]
      · have hpre : Prod.mk false ⁻¹' (fun p : Bool × (Fin r → Bool) ↦
            if p.1 = true then finHighestWetDist r p.2 + 1 else 0) ⁻¹' s = ∅ := by
          ext b'; simp [h0]
        simp [hpre, Set.indicator, h0]
    rw [hpre_true, hfalse_term,
      ← Measure.map_apply (measurable_of_countable _) hs,
      ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), ih,
      Measure.map_apply (measurable_of_countable _) hs,
      truncatedGeomLaw_apply, truncatedGeomLaw_apply]
    simp only [Finset.sum_range_succ', pow_zero, one_mul, pow_succ', mul_assoc]
    rw [mul_add, Finset.mul_sum, add_right_comm]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hq0]; rfl
    · rw [← mul_assoc, ← ENNReal.ofReal_mul hq0]; rfl

/-- Under `bidirGWMeasure μ p q`, the upward wet distance `highestWetDist · x` has the
truncated geometric law `truncatedGeomLaw q x.length`. -/
theorem map_highestWetDist_bidirGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : List ℕ) :
    (bidirGWMeasure μ p q).map (fun c ↦ highestWetDist c x) = truncatedGeomLaw q x.length := by
  let f : Fin x.length → List ℕ := fun m ↦ x.take (x.length - m.1)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq; have hlen := congrArg List.length heq
    simp only [f, List.length_take_of_le (Nat.sub_le x.length _)] at hlen; ext; omega
  have hfactor : (fun c : BidirGWConfig ↦ highestWetDist c x) =
      finHighestWetDist x.length ∘ (fun b : List ℕ → Bool ↦ fun m : Fin x.length ↦ b (f m)) ∘
        (Prod.snd ∘ Prod.snd) := by
    funext c; simp only [Function.comp_apply, highestWetDist_def, finHighestWetDist, f]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _; exact ⟨fun h m hm ↦ h m.1 hm, fun h m hm ↦ h ⟨m, by omega⟩ hm⟩
  have hm_proj : Measurable (fun b : List ℕ → Bool ↦ fun m : Fin x.length ↦ b (f m)) :=
    measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (f m)
  rw [hfactor, ← Measure.map_map (measurable_of_countable _)
      (hm_proj.comp (measurable_snd.comp measurable_snd)),
    ← Measure.map_map hm_proj (measurable_snd.comp measurable_snd),
    show Measure.map (Prod.snd ∘ Prod.snd) (bidirGWMeasure μ p q) =
      (bidirGWMeasure μ p q).map (fun c ↦ c.2.2) from rfl,
    bidirGWMeasure_map_up, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj hf_inj, ← bernoulliProdMeasure_def,
    ← bernoulliHomMeasure_def, map_finHighestWetDist_bernoulliHomMeasure hq0 hq1]

end MarginalsAndSurvival

/-! ### 2. Subtree progeny pushforward laws -/

section SubtreeProgenyLaws

private def shiftTreePair (v : List ℕ) (z : (List ℕ → ℕ) × (List ℕ → Bool)) :
    (List ℕ → ℕ) × (List ℕ → Bool) :=
  (ulamHarrisShift v z.1, fun w ↦ z.2 (v ++ w))

private lemma measurePreserving_shiftTreePair (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p₀ : unitInterval) (v : List ℕ) :
    MeasurePreserving (shiftTreePair v)
      ((gwTreeMeasure μ).prod (bernoulliHomMeasure (List ℕ) p₀))
      ((gwTreeMeasure μ).prod (bernoulliHomMeasure (List ℕ) p₀)) := by
  refine (measurePreserving_ulamHarrisShift_gwTreeMeasure μ v).prod
    ⟨measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (v ++ w), ?_⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ List.append_cancel_left h)

private lemma subtreeWetFinset_congr_up (ω : List ℕ → ℕ) (b b₁' b₂' : List ℕ → Bool)
    (m : ℕ) (u : List ℕ) :
    subtreeWetFinset (ω, b, b₁') m u = subtreeWetFinset (ω, b, b₂') m u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    simp only [subtreeWetFinset_succ]; congr 2; ext i; split_ifs with hopen
    · rw [ih (u ++ [i])]
    · rfl

private lemma subtreeWetFinset_shift (ω : List ℕ → ℕ) (b b' : List ℕ → Bool)
    (m : ℕ) (u : List ℕ) :
    subtreeWetFinset (ω, b, b') m u =
      subtreeWetFinset (ulamHarrisShift u ω, fun w ↦ b (u ++ w), b') m [] := by
  induction m generalizing ω b u with
  | zero => rfl
  | succ m ih =>
    simp only [subtreeWetFinset_succ, ulamHarrisShift_apply, List.append_nil, List.nil_append]
    refine congrArg (insert []) (Finset.biUnion_congr rfl fun i _ ↦ ?_)
    split_ifs with hopen
    · refine congrArg (Finset.image (fun w ↦ i :: w)) ?_
      rw [ih ω b (u ++ [i])]
      have hsh : (ulamHarrisShift (u ++ [i]) ω, fun w ↦ b (u ++ [i] ++ w), b') =
          (ulamHarrisShift [i] (ulamHarrisShift u ω), fun w ↦ b (u ++ ([i] ++ w)), b') := by
        ext w <;> simp [ulamHarrisShift_apply, List.append_assoc]
      rw [hsh]
      exact (ih (ulamHarrisShift u ω) (fun w ↦ b (u ++ w)) [i]).symm
    · rfl

private lemma subtreeWetFinset_congr_ne_nil (ω : List ℕ → ℕ) {b₁ b₂ : List ℕ → Bool}
    (hb : ∀ w : List ℕ, w ≠ [] → b₁ w = b₂ w) (b' : List ℕ → Bool) (m : ℕ) (u : List ℕ) :
    subtreeWetFinset (ω, b₁, b') m u = subtreeWetFinset (ω, b₂, b') m u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    simp only [subtreeWetFinset_succ]; congr 2; ext i
    by_cases hopen : b₁ (u ++ [i]) = true
    · have hopen₂ : b₂ (u ++ [i]) = true := (hb (u ++ [i]) (by simp)).symm.trans hopen
      simp [hopen, hopen₂, ih (u ++ [i])]
    · have hopen₂ : b₂ (u ++ [i]) ≠ true := fun h ↦ hopen ((hb (u ++ [i]) (by simp)).trans h)
      simp [hopen, hopen₂]

private def boolTailPart (b : List ℕ → Bool) (i : ℕ) (w : List ℕ) : Bool :=
  if w = [] then false else b (i :: w)

private lemma map_sum_range_mul_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {ξ Z : ℕ → Ω → ℕ}
    (hN_meas : Measurable N) (hξ_meas : ∀ i, Measurable (ξ i))
    (hZ_meas : ∀ i, Measurable (Z i))
    {ν ρ : Measure ℕ} [IsProbabilityMeasure ρ] (p : ℝ)
    (hjoint : P.map (fun ω ↦ (N ω, fun i ↦ ξ i ω, fun i ↦ Z i ω)) =
      ν.prod ((Measure.infinitePi fun _ : ℕ ↦
          ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
        (Measure.infinitePi fun _ : ℕ ↦ ρ))) :
    P.map (fun ω ↦ ∑ i ∈ Finset.range (N ω), ξ i ω * Z i ω) =
      compoundRandomSumMeasure
        (compoundRandomSumMeasure ν
          (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p))) ρ := by
  let bp := ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)
  let evalSum : ℕ × (ℕ → ℕ) × (ℕ → ℕ) → ℕ :=
    fun t ↦ ∑ i ∈ Finset.range t.1, t.2.1 i * t.2.2 i
  have heval_meas : Measurable evalSum :=
    measurable_from_prod_countable_right
      (f := fun t : ℕ × ((ℕ → ℕ) × (ℕ → ℕ)) ↦ ∑ i ∈ Finset.range t.1, t.2.1 i * t.2.2 i)
      fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦
        ((measurable_pi_apply i).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
  rw [show (fun ω ↦ ∑ i ∈ Finset.range (N ω), ξ i ω * Z i ω) =
      evalSum ∘ (fun ω ↦ (N ω, fun i ↦ ξ i ω, fun i ↦ Z i ω)) from rfl,
    ← Measure.map_map heval_meas
      (hN_meas.prodMk ((measurable_pi_iff.mpr hξ_meas).prodMk (measurable_pi_iff.mpr hZ_meas))),
    hjoint, compoundRandomSumMeasure_assoc]
  let η := compoundRandomSumMeasure bp ρ
  have hlaw0 : (bp.prod ρ).map (fun a : ℕ × ℕ ↦ a.1 * a.2) = η := by
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs, Measure.prod_apply
      (measurable_of_countable _ hs), show bp =
        (unitInterval.toNNReal (clampUnit p) • Measure.dirac (1 : ℕ) +
          unitInterval.toNNReal (unitInterval.symm (clampUnit p)) • Measure.dirac (0 : ℕ)) from rfl,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, compoundRandomSumMeasure_apply, tsum_eq_add_tsum_ite (b := 0),
      tsum_eq_add_tsum_ite (b := 1)]
    · rw [Measure.convolutionPower_zero, Measure.convolutionPower_one]
      have h0_mass : bp {0} = (unitInterval.toNNReal (unitInterval.symm (clampUnit p)) : ℝ≥0∞) := by
        simp [bp]
      have h1_mass : bp {1} = (unitInterval.toNNReal (clampUnit p) : ℝ≥0∞) := by
        simp [bp]
      rw [h0_mass, h1_mass, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases h0 : 0 ∈ s
        · have hp0 : Prod.mk 0 ⁻¹' (fun a : ℕ × ℕ ↦ a.1 * a.2) ⁻¹' s = Set.univ := by
            ext b; simp [h0]
          simp [h0, hp0]
        · have hp0 : Prod.mk 0 ⁻¹' (fun a : ℕ × ℕ ↦ a.1 * a.2) ⁻¹' s = ∅ := by
            ext b; simp [h0]
          simp [h0, hp0]
      · have hp1 : Prod.mk 1 ⁻¹' (fun a : ℕ × ℕ ↦ a.1 * a.2) ⁻¹' s = s := by
          ext b; simp
        rw [hp1]
        refine (add_zero _).symm.trans (congrArg₂ (· + ·) ?_ ?_)
        · by_cases h1 : 1 ∈ s <;> simp
        · symm; rw [tsum_eq_zero_iff]; intro m
          split_ifs with hm1 hm0
          · simp
          · simp
          · have hneq0 : 0 ≠ m := Ne.symm hm0
            have hneq1 : 1 ≠ m := Ne.symm hm1
            simp [bp, hneq0, hneq1]
  have hQ_sum : ∀ n : ℕ,
      ((Measure.infinitePi fun _ : ℕ ↦ bp).prod
        (Measure.infinitePi fun _ : ℕ ↦ ρ)).map
          (fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range n, q.1 i * q.2 i) =
        η.convolutionPower n := by
    intro n
    have hpi := map_prod_infinitePi_eval bp ρ
      (measurable_of_countable (fun a : ℕ × ℕ ↦ a.1 * a.2))
    dsimp only at hpi; rw [hlaw0] at hpi
    have hconv : (Measure.infinitePi fun _ : ℕ ↦ η).map
        (fun z : ℕ → ℕ ↦ ∑ i ∈ Finset.range n, z i) = η.convolutionPower n := by
      have h0 :=
        ((iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) fun _ ↦ measurable_id
          ).hasLaw_finset_sum_convolutionPower (μ := η)
          (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩)
          (Finset.range n)).map_eq
      have hfun : (∑ i ∈ Finset.range n, fun ω : ℕ → ℕ ↦ ω i) =
          fun z ↦ ∑ i ∈ Finset.range n, z i :=
        funext fun z ↦ Finset.sum_apply z _ _
      rw [Finset.card_range, hfun] at h0
      exact h0
    rw [show (fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range n, q.1 i * q.2 i) =
        (fun z : ℕ → ℕ ↦ ∑ i ∈ Finset.range n, z i) ∘ (fun q i ↦ q.1 i * q.2 i) from rfl,
      ← Measure.map_map (g := fun z : ℕ → ℕ ↦ ∑ i ∈ Finset.range n, z i)
        (f := fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ fun i ↦ q.1 i * q.2 i)
        (Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)), hpi, hconv]
  ext s hs
  rw [Measure.map_apply heval_meas hs, Measure.prod_apply (heval_meas hs),
    compoundRandomSumMeasure_def, Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
  congr 1 with n
  have hm_sum_n : Measurable (fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range n, q.1 i * q.2 i) :=
    Finset.measurable_sum (Finset.range n) fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)
  rw [show Prod.mk n ⁻¹' (evalSum ⁻¹' s) =
      (fun q : (ℕ → ℕ) × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range n, q.1 i * q.2 i) ⁻¹' s from rfl,
    ← Measure.map_apply hm_sum_n hs, hQ_sum n]

private lemma map_bool_toNat_bernoulliMeasure (p : ℝ) :
    (bernoulliMeasure true false (clampUnit p)).map Bool.toNat =
      ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p) := by
  simp

private lemma map_bernoulliHom_head_tail (p : ℝ) :
    let B_p := bernoulliHomMeasure (List ℕ) (clampUnit p)
    let B_tail := B_p.map (fun b w ↦ if w = [] then false else b w)
    B_p.map (fun b ↦ (fun i : ℕ ↦ (b [i]).toNat, fun i : ℕ ↦ boolTailPart b i)) =
      (Measure.infinitePi fun _ : ℕ ↦
          ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
        (Measure.infinitePi fun _ : ℕ ↦ B_tail) := by
  intro B_p B_tail
  let e : ℕ → List ℕ := fun i ↦ [i]
  let g : ℕ × {w : List ℕ // w ≠ []} → List ℕ := fun q ↦ q.1 :: q.2.1
  have heg_disj : Disjoint (Set.range e) (Set.range g) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨⟨j, ⟨w, hw⟩⟩, heq⟩
    cases w with | nil => exact hw rfl | cons _ _ => simp [e, g] at heq
  have hsplit := TauCeti.Probability.infinitePi_map_pair_comp
    (fun _ : List ℕ ↦ bernoulliMeasure true false (clampUnit p))
    (by rintro ⟨i₁, ⟨w₁, _⟩⟩ ⟨i₂, ⟨w₂, _⟩⟩ heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl)
    heg_disj
  rw [Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ List.singleton_inj.mp h] at hsplit
  let φ₁ : (ℕ → Bool) → (ℕ → ℕ) := fun a i ↦ (a i).toNat
  let φ₂ : (ℕ × {w : List ℕ // w ≠ []} → Bool) → (ℕ → List ℕ → Bool) :=
    fun y i w ↦ if hw : w = [] then false else y (i, ⟨w, hw⟩)
  have hφ₁ : Measurable φ₁ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_of_countable Bool.toNat).comp (measurable_pi_apply i)
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun w ↦ by
    by_cases hw : w = [] <;> simp [φ₂, hw, measurable_pi_apply]
  have hcomp : (fun b : List ℕ → Bool ↦
      (fun i : ℕ ↦ (b [i]).toNat, fun i : ℕ ↦ boolTailPart b i)) =
      Prod.map φ₁ φ₂ ∘ (fun b ↦ (fun i ↦ b (e i), fun q ↦ b (g q))) := by
    funext b; ext i w <;> simp [φ₁, φ₂, e, g, boolTailPart]
  have hm_eg : Measurable (fun b : List ℕ → Bool ↦ (fun i ↦ b (e i), fun q ↦ b (g q))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)).prodMk
      (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (g q))
  have hB_eq : B_p = Measure.infinitePi fun _ : List ℕ ↦
      bernoulliMeasure true false (clampUnit p) := rfl
  rw [hcomp, ← Measure.map_map (hφ₁.prodMap hφ₂) hm_eg, hB_eq, hsplit,
    ← Measure.map_prod_map _ _ hφ₁ hφ₂]
  congr 1
  · rw [Measure.infinitePi_map_pi (Y := fun _ : ℕ ↦ ℕ) _
        (fun _ ↦ measurable_of_countable Bool.toNat),
      map_bool_toNat_bernoulliMeasure p]
  · let cl : ({w : List ℕ // w ≠ []} → Bool) → (List ℕ → Bool) :=
      fun z w ↦ if hw : w = [] then false else z ⟨w, hw⟩
    have hcl_meas : Measurable cl := measurable_pi_iff.mpr fun w ↦ by
      by_cases hw : w = [] <;> simp [cl, hw, measurable_pi_apply]
    have hφ₂_eq : φ₂ = (fun (u : ℕ → {w : List ℕ // w ≠ []} → Bool) (i : ℕ) ↦ cl (u i)) ∘
        (MeasurableEquiv.curry ℕ {w : List ℕ // w ≠ []} Bool) := rfl
    have hB_proj : B_p.map (fun b (w : {w : List ℕ // w ≠ []}) ↦ b w.1) =
        Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} ↦
          bernoulliMeasure true false (clampUnit p) :=
      Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
    have hB_tail : (Measure.infinitePi fun _ : {w : List ℕ // w ≠ []} ↦
        bernoulliMeasure true false (clampUnit p)).map cl = B_tail := by
      rw [← hB_proj, Measure.map_map hcl_meas
        (measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1)]
      rfl
    have hm_cl_pi : Measurable (fun (u : ℕ → {w : List ℕ // w ≠ []} → Bool) (i : ℕ) ↦ cl (u i)) :=
      measurable_pi_iff.mpr fun i ↦ hcl_meas.comp (measurable_pi_apply i)
    rw [hφ₂_eq, ← Measure.map_map hm_cl_pi (MeasurableEquiv.measurable _),
      Measure.infinitePi_map_curry
        (μ := fun (_ : ℕ) (_ : {w : List ℕ // w ≠ []}) ↦ bernoulliMeasure true false (clampUnit p)),
      Measure.infinitePi_map_pi (Y := fun _ : ℕ ↦ (List ℕ → Bool)) _ (fun _ ↦ hcl_meas)]
    simp_rw [hB_tail]

private lemma subtreeSize_laws_treeDown (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : ℝ) (m : ℕ) :
    let P_td := (gwTreeMeasure μ).prod (bernoulliHomMeasure (List ℕ) (clampUnit p))
    P_td.map (fun z ↦ subtreeWetSize (z.1, z.2, fun _ ↦ false) m []) =
      totalProgenyLaw (thinnedOffspringPlusLaw μ p) m ∧
    (μ {0} = 0 →
      P_td.map (fun z ↦ subtreeDiffWetSize (z.1, z.2, fun _ ↦ false) m [] 0) =
        diffProgenyLaw (thinnedOffspringMinusLaw μ p) (thinnedOffspringPlusLaw μ p) m) := by
  have : IsProbabilityMeasure (thinnedOffspringPlusLaw μ p) :=
    instIsProbabilityMeasureCompoundRandomSumMeasure μ
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p))
  intro P_td
  let B_p := bernoulliHomMeasure (List ℕ) (clampUnit p)
  let B_tail := B_p.map (fun b w ↦ if w = [] then false else b w)
  have hm_tail_fn : Measurable
      (fun (b : List ℕ → Bool) (w : List ℕ) ↦ if w = [] then false else b w) :=
    measurable_pi_iff.mpr fun w ↦ by by_cases hw : w = [] <;> simp [hw, measurable_pi_apply]
  have : IsProbabilityMeasure B_tail :=
    (Measure.isProbabilityMeasure_map_iff hm_tail_fn.aemeasurable).mpr inferInstance
  have hm_head : ∀ i, Measurable (fun b : List ℕ → Bool ↦ (b [i]).toNat) :=
    fun i ↦ (measurable_of_countable Bool.toNat).comp (measurable_pi_apply [i])
  have hm_tail : ∀ i, Measurable (fun b : List ℕ → Bool ↦ boolTailPart b i) := fun i ↦
    measurable_pi_iff.mpr fun w ↦ by
      by_cases hw : w = [] <;> simp [boolTailPart, hw, measurable_pi_apply]
  induction m with
  | zero =>
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [show (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
          subtreeWetSize (z.1, z.2, fun _ ↦ false) 0 []) = fun _ ↦ 1 from
          funext fun _ ↦ by simp [subtreeWetSize_def, subtreeWetFinset_zero],
        Measure.map_const, measure_univ, one_smul, totalProgenyLaw_zero]
    · rw [show (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
          subtreeDiffWetSize (z.1, z.2, fun _ ↦ false) 0 [] 0) = fun _ ↦ 1 from
          funext fun _ ↦ by simp [subtreeDiffWetSize_zero],
        Measure.map_const, measure_univ, one_smul, diffProgenyLaw_zero]
  | succ m ih =>
    let ρ := totalProgenyLaw (thinnedOffspringPlusLaw μ p) m
    have := instIsProbabilityMeasureTotalProgenyLaw (thinnedOffspringPlusLaw μ p) m
    have hm_root : Measurable (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
        subtreeWetSize (z.1, z.2, fun _ ↦ false) m []) :=
      (measurable_subtreeWetSize m []).comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hρ_law : ((gwTreeMeasure μ).prod B_tail).map
        (fun z ↦ subtreeWetSize (z.1, z.2, fun _ ↦ false) m []) = ρ := by
      have hm_cl : Measurable (fun b : List ℕ → Bool ↦ fun w : List ℕ ↦
          if w = [] then false else b w) :=
        measurable_pi_iff.mpr fun w ↦ by
          by_cases hw : w = [] <;> simp [hw, measurable_pi_apply]
      have hprod_eq : (gwTreeMeasure μ).prod B_tail =
          P_td.map (Prod.map id (fun b w ↦ if w = [] then false else b w)) := by
        rw [← Measure.map_prod_map _ _ measurable_id hm_cl, Measure.map_id]
      have hcongr : (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
          subtreeWetSize (z.1, z.2, fun _ ↦ false) m []) ∘
          Prod.map id (fun b w ↦ if w = [] then false else b w) =
          fun z ↦ subtreeWetSize (z.1, z.2, fun _ ↦ false) m [] := by
        funext ⟨ω, b⟩
        exact congrArg Finset.card
          (subtreeWetFinset_congr_ne_nil ω (fun w hw ↦ by simp [hw]) _ m []).symm
      rw [hprod_eq, Measure.map_map hm_root (measurable_id.prodMap hm_cl), hcongr]; exact ih.1
    let N_fn : (List ℕ → ℕ) × (List ℕ → Bool) → ℕ := fun z ↦ z.1 []
    let ξ_fn : ℕ → (List ℕ → ℕ) × (List ℕ → Bool) → ℕ := fun i z ↦ (z.2 [i]).toNat
    let Z_fn : ℕ → (List ℕ → ℕ) × (List ℕ → Bool) → ℕ := fun i z ↦
      subtreeWetSize (ulamHarrisShift [i] z.1, boolTailPart z.2 i, fun _ ↦ false) m []
    have hN_meas : Measurable N_fn := (measurable_pi_apply []).comp measurable_fst
    have hξ_meas : ∀ i, Measurable (ξ_fn i) := fun i ↦ (hm_head i).comp measurable_snd
    have hZ_meas : ∀ i, Measurable (Z_fn i) := fun i ↦ hm_root.comp
      (((measurable_ulamHarrisShift [i]).comp measurable_fst).prodMk
        ((hm_tail i).comp measurable_snd))
    have hjoint_plus : P_td.map (fun z ↦ (N_fn z, fun i ↦ ξ_fn i z, fun i ↦ Z_fn i z)) =
        μ.prod ((Measure.infinitePi fun _ : ℕ ↦
            ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
          (Measure.infinitePi fun _ : ℕ ↦ ρ)) := by
      let Ψ : (ℕ → List ℕ → ℕ) × (ℕ → List ℕ → Bool) → (ℕ → ℕ) :=
        fun u i ↦ subtreeWetSize (u.1 i, u.2 i, fun _ ↦ false) m []
      have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun i ↦
        (measurable_subtreeWetSize m []).comp
          (((measurable_pi_apply i).comp measurable_fst).prodMk
            (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))
      have hΨ_law : ((Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ).prod
          (Measure.infinitePi fun _ : ℕ ↦ B_tail)).map Ψ =
          Measure.infinitePi fun _ : ℕ ↦ ρ := by
        rw [map_prod_infinitePi_eval _ _ hm_root, hρ_law]
      let Φ : (ℕ × (ℕ → List ℕ → ℕ)) × ((ℕ → ℕ) × (ℕ → List ℕ → Bool)) →
          ℕ × (ℕ → ℕ) × (ℕ → ℕ) := fun t ↦ (t.1.1, t.2.1, Ψ (t.1.2, t.2.2))
      have hΦ_meas : Measurable Φ :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (hΨ_meas.comp ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd))))
      have hm₁ : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)) :=
        (measurable_pi_apply []).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
      have hm₂ : Measurable (fun b : List ℕ → Bool ↦
          (fun i ↦ (b [i]).toNat, fun i ↦ boolTailPart b i)) :=
        (measurable_pi_iff.mpr hm_head).prodMk (measurable_pi_iff.mpr hm_tail)
      let e₁ : (ℕ × (ℕ → List ℕ → ℕ)) × ((ℕ → ℕ) × (ℕ → List ℕ → Bool)) ≃ᵐ
          ℕ × ((ℕ → List ℕ → ℕ) × ((ℕ → ℕ) × (ℕ → List ℕ → Bool))) :=
        MeasurableEquiv.prodAssoc
      let e₂ : (ℕ → List ℕ → ℕ) × ((ℕ → ℕ) × (ℕ → List ℕ → Bool)) ≃ᵐ
          ((ℕ → List ℕ → ℕ) × (ℕ → ℕ)) × (ℕ → List ℕ → Bool) :=
        MeasurableEquiv.prodAssoc.symm
      let e₃ : (ℕ → List ℕ → ℕ) × (ℕ → ℕ) ≃ᵐ (ℕ → ℕ) × (ℕ → List ℕ → ℕ) :=
        MeasurableEquiv.prodComm
      let e₄ : ((ℕ → ℕ) × (ℕ → List ℕ → ℕ)) × (ℕ → List ℕ → Bool) ≃ᵐ
          (ℕ → ℕ) × ((ℕ → List ℕ → ℕ) × (ℕ → List ℕ → Bool)) :=
        MeasurableEquiv.prodAssoc
      let eMid := e₂.trans ((e₃.prodCongr (MeasurableEquiv.refl _)).trans e₄)
      let eAll := e₁.trans ((MeasurableEquiv.refl ℕ).prodCongr eMid)
      have heAll_mp : MeasurePreserving eAll
          ((μ.prod (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ)).prod
            ((Measure.infinitePi fun _ : ℕ ↦
                ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
              (Measure.infinitePi fun _ : ℕ ↦ B_tail)))
          (μ.prod ((Measure.infinitePi fun _ : ℕ ↦
              ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
            ((Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ).prod
              (Measure.infinitePi fun _ : ℕ ↦ B_tail)))) :=
        (MeasureTheory.measurePreserving_prodAssoc _ _ _).trans
          ((MeasurePreserving.id μ).prod
            (((MeasureTheory.measurePreserving_prodAssoc _ _ _).symm).trans
              (((Measure.measurePreserving_swap).prod
                (MeasurePreserving.id _)).trans
                (MeasureTheory.measurePreserving_prodAssoc _ _ _))))
      have hΦ_comp : Φ = (Prod.map id (Prod.map id Ψ)) ∘ eAll := by
        ext t <;> rfl
      rw [show (fun z ↦ (N_fn z, fun i ↦ ξ_fn i z, fun i ↦ Z_fn i z)) =
          Φ ∘ Prod.map (fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω))
            (fun b ↦ (fun i ↦ (b [i]).toNat, fun i ↦ boolTailPart b i)) from rfl,
        ← Measure.map_map hΦ_meas (hm₁.prodMap hm₂),
        ← Measure.map_prod_map _ _ hm₁ hm₂, gwTreeMeasure_map_root_shift μ,
        map_bernoulliHom_head_tail p, hΦ_comp,
        ← Measure.map_map (measurable_id.prodMap (measurable_id.prodMap hΨ_meas)) eAll.measurable,
        heAll_mp.map_eq,
        ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hΨ_meas),
        ← Measure.map_prod_map _ _ measurable_id hΨ_meas, Measure.map_id, Measure.map_id, hΨ_law]
    have hZ_congr : ∀ (ω : List ℕ → ℕ) (b : List ℕ → Bool) (i : ℕ),
        subtreeWetSize (ω, b, fun _ ↦ false) m [i] =
          subtreeWetSize (ulamHarrisShift [i] ω, boolTailPart b i, fun _ ↦ false) m [] := by
      intro ω b i; simp only [subtreeWetSize_def]; rw [subtreeWetFinset_shift]
      exact congrArg Finset.card (subtreeWetFinset_congr_ne_nil (ulamHarrisShift [i] ω)
        (fun w hw ↦ by simp [boolTailPart, hw]) _ m [])
    refine ⟨?_, fun hμ0 ↦ ?_⟩
    · have hrec_plus : (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
          subtreeWetSize (z.1, z.2, fun _ ↦ false) (m + 1) []) =
          (· + 1) ∘ (fun z ↦ ∑ i ∈ Finset.range (N_fn z), ξ_fn i z * Z_fn i z) := by
        funext ⟨ω, b⟩
        simp only [Function.comp_apply, subtreeWetSize_def, subtreeWetFinset_succ, N_fn, ξ_fn, Z_fn]
        have hnotMem : ([] : List ℕ) ∉ (Finset.range (ω [])).biUnion fun i ↦
            if b ([] ++ [i]) = true then
              (subtreeWetFinset (ω, b, fun _ ↦ false) m ([] ++ [i])).image (fun w ↦ i :: w)
            else ∅ := by
          simp only [Finset.mem_biUnion, Finset.mem_range, List.nil_append, not_exists, not_and]
          intro i _ hmem; by_cases hopen : b [i] = true <;> simp [hopen] at hmem
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_biUnion]
        · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [List.nil_append]
          by_cases hopen : b [i] = true
          · simp only [hopen, ↓reduceIte, Bool.toNat_true, one_mul,
              Finset.card_image_of_injective _ List.cons_injective]; exact hZ_congr ω b i
          · simp [hopen]
        · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
          simp only [List.nil_append] at hwi hwj
          by_cases h1 : b [i] = true <;> by_cases h2 : b [j] = true
          · simp only [h1, h2, ↓reduceIte, Finset.mem_image] at hwi hwj
            rcases hwi with ⟨a, _, rfl⟩; rcases hwj with ⟨c, _, heq⟩
            exact (List.cons.inj heq).1.symm
          · simp [h2] at hwj
          · simp [h1] at hwi
          · simp [h1] at hwi
      rw [hrec_plus, ← Measure.map_map (measurable_of_countable _)
          (measurable_sum_range_mul hN_meas hξ_meas hZ_meas),
        map_sum_range_mul_bernoulli hN_meas hξ_meas hZ_meas p hjoint_plus,
        ← thinnedOffspringPlusLaw_def, ← totalProgenyLaw_succ]
    · have hae_pos : ∀ᵐ z ∂P_td, 1 ≤ N_fn z := by
        rw [ae_iff, show {z : (List ℕ → ℕ) × (List ℕ → Bool) | ¬ 1 ≤ N_fn z} =
            N_fn ⁻¹' {0} by ext z; simp [N_fn]]
        have hN_law : P_td.map N_fn = μ := by
          rw [show N_fn = (fun ω : List ℕ → ℕ ↦ ω []) ∘ Prod.fst from rfl,
            ← Measure.map_map (measurable_pi_apply []) measurable_fst,
            map_fst_prod_prob, gwTreeMeasure_map_eval]
        rw [← Measure.map_apply hN_meas (measurableSet_singleton 0), hN_law, hμ0]
      have hae_eq : (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
          subtreeDiffWetSize (z.1, z.2, fun _ ↦ false) (m + 1) [] 0) =ᵐ[P_td]
          (fun z ↦ (∑ j ∈ Finset.range (N_fn z - 1), ξ_fn (j + 1) z * Z_fn (j + 1) z) + 1) := by
        filter_upwards [hae_pos] with ⟨ω, b⟩ hpos
        simp only [subtreeDiffWetSize_succ, N_fn, ξ_fn, Z_fn, List.nil_append]
        rw [add_comm]; congr 1
        have herase : (Finset.range (ω [])).erase 0 =
            (Finset.range (ω [] - 1)).image (· + 1) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_image]
          cases k with | zero => simp | succ j => simp; omega
        rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hopen : b [j + 1] = true
        · simp only [hopen, ↓reduceIte, Bool.toNat_true, one_mul]; exact hZ_congr ω b (j + 1)
        · simp [hopen]
      have hm_sh1 : Measurable (fun (a : ℕ → ℕ) j ↦ a (j + 1)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1)
      have hm_sub1 : Measurable (fun n : ℕ ↦ n - 1) := measurable_of_countable _
      have hshift_prod :
          ((Measure.infinitePi fun _ : ℕ ↦
              ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
            (Measure.infinitePi fun _ : ℕ ↦ ρ)).map
            (Prod.map (fun a j ↦ a (j + 1)) (fun b j ↦ b (j + 1))) =
          (Measure.infinitePi fun _ : ℕ ↦
              ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
            (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
        rw [← Measure.map_prod_map _ _ hm_sh1 hm_sh1,
          Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.succ.inj h),
          Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.succ.inj h)]
      let G : ℕ × (ℕ → ℕ) × (ℕ → ℕ) → ℕ × (ℕ → ℕ) × (ℕ → ℕ) :=
        Prod.map (· - 1) (Prod.map (fun a j ↦ a (j + 1)) (fun b j ↦ b (j + 1)))
      have hjoint_minus : P_td.map (fun z ↦
          (N_fn z - 1, fun j ↦ ξ_fn (j + 1) z, fun j ↦ Z_fn (j + 1) z)) =
          (shiftedMinusOneLaw μ).prod
            ((Measure.infinitePi fun _ : ℕ ↦
                ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)).prod
              (Measure.infinitePi fun _ : ℕ ↦ ρ)) := by
        have htuple_meas : Measurable (fun z ↦ (N_fn z, fun i ↦ ξ_fn i z, fun i ↦ Z_fn i z)) :=
          hN_meas.prodMk ((measurable_pi_iff.mpr hξ_meas).prodMk (measurable_pi_iff.mpr hZ_meas))
        rw [show (fun z ↦ (N_fn z - 1, fun j ↦ ξ_fn (j + 1) z, fun j ↦ Z_fn (j + 1) z)) =
            G ∘ (fun z ↦ (N_fn z, fun i ↦ ξ_fn i z, fun i ↦ Z_fn i z)) from rfl,
          ← Measure.map_map (hm_sub1.prodMap (hm_sh1.prodMap hm_sh1)) htuple_meas, hjoint_plus,
          ← Measure.map_prod_map _ _ hm_sub1 (hm_sh1.prodMap hm_sh1),
          shiftedMinusOneLaw_def, hshift_prod]
      have hm_sum1 : Measurable (fun z ↦
          ∑ j ∈ Finset.range (N_fn z - 1), ξ_fn (j + 1) z * Z_fn (j + 1) z) :=
        measurable_sum_range_mul (hm_sub1.comp hN_meas)
          (fun j ↦ hξ_meas (j + 1)) (fun j ↦ hZ_meas (j + 1))
      rw [Measure.map_congr hae_eq,
        show (fun z ↦ (∑ j ∈ Finset.range (N_fn z - 1), ξ_fn (j + 1) z * Z_fn (j + 1) z) + 1) =
          (· + 1) ∘ (fun z ↦ ∑ j ∈ Finset.range (N_fn z - 1), ξ_fn (j + 1) z * Z_fn (j + 1) z)
          from rfl,
        ← Measure.map_map (measurable_of_countable _) hm_sum1,
        map_sum_range_mul_bernoulli (N := fun z ↦ N_fn z - 1) (hm_sub1.comp hN_meas)
          (fun j ↦ hξ_meas (j + 1)) (fun j ↦ hZ_meas (j + 1)) p hjoint_minus,
        ← thinnedOffspringMinusLaw_def, ← diffProgenyLaw_succ]

private lemma map_shiftTreePair_treeDown (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℝ) (u : List ℕ) :
    (bidirGWMeasure μ p q).map (shiftTreePair u ∘ fun c : BidirGWConfig ↦ (c.1, c.2.1)) =
      (gwTreeMeasure μ).prod (bernoulliHomMeasure (List ℕ) (clampUnit p)) := by
  have hm_sh : Measurable (shiftTreePair u) :=
    ((measurable_ulamHarrisShift u).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (u ++ w)).comp measurable_snd)
  have hm_proj : Measurable (fun c : BidirGWConfig ↦ (c.1, c.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [← Measure.map_map hm_sh hm_proj, bidirGWMeasure_map_treeDown,
    (measurePreserving_shiftTreePair μ (clampUnit p) u).map_eq]

private lemma measurable_shiftTreePair_proj (u : List ℕ) :
    Measurable (shiftTreePair u ∘ fun c : BidirGWConfig ↦ (c.1, c.2.1)) :=
  ((measurable_ulamHarrisShift u).comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (u ++ w)).comp
      (measurable_fst.comp measurable_snd))

/-- Under `bidirGWMeasure μ p q`, the downward subtree size `subtreeWetSize · m u` has law
`totalProgenyLaw (thinnedOffspringPlusLaw μ p) m`. -/
theorem map_subtreeWetSize_bidirGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℝ) (m : ℕ) (u : List ℕ) :
    (bidirGWMeasure μ p q).map (fun c ↦ subtreeWetSize c m u) =
      totalProgenyLaw (thinnedOffspringPlusLaw μ p) m := by
  have hfactor : (fun c : BidirGWConfig ↦ subtreeWetSize c m u) =
      (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦ subtreeWetSize (z.1, z.2, fun _ ↦ false) m []) ∘
        (shiftTreePair u ∘ fun c : BidirGWConfig ↦ (c.1, c.2.1)) := by
    funext ⟨ω, b, b'⟩; simp only [Function.comp_apply, shiftTreePair, subtreeWetSize_def]
    rw [subtreeWetFinset_shift]
    exact congrArg Finset.card (subtreeWetFinset_congr_up _ _ b' _ m [])
  have hm_root : Measurable (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
      subtreeWetSize (z.1, z.2, fun _ ↦ false) m []) :=
    (measurable_subtreeWetSize m []).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  rw [hfactor, ← Measure.map_map hm_root (measurable_shiftTreePair_proj u),
    map_shiftTreePair_treeDown]
  exact (subtreeSize_laws_treeDown μ p m).1

/-- Under `bidirGWMeasure μ p q` with $\mu(\{0\}) = 0$, the excluded-child subtree size
`subtreeDiffWetSize · m u 0` has law
`diffProgenyLaw (thinnedOffspringMinusLaw μ p) (thinnedOffspringPlusLaw μ p) m`. -/
theorem map_subtreeDiffWetSize_zero_bidirGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (p q : ℝ) (m : ℕ) (u : List ℕ) :
    (bidirGWMeasure μ p q).map (fun c ↦ subtreeDiffWetSize c m u 0) =
      diffProgenyLaw (thinnedOffspringMinusLaw μ p) (thinnedOffspringPlusLaw μ p) m := by
  have hfactor : (fun c : BidirGWConfig ↦ subtreeDiffWetSize c m u 0) =
      (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
        subtreeDiffWetSize (z.1, z.2, fun _ ↦ false) m [] 0) ∘
        (shiftTreePair u ∘ fun c : BidirGWConfig ↦ (c.1, c.2.1)) := by
    funext ⟨ω, b, b'⟩
    cases m with
    | zero => simp [subtreeDiffWetSize_zero]
    | succ m =>
      simp only [Function.comp_apply, shiftTreePair, subtreeDiffWetSize_succ,
        ulamHarrisShift_apply, List.append_nil, List.nil_append, subtreeWetSize_def]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hopen : b (u ++ [i]) = true
      · simp only [hopen, ↓reduceIte]
        rw [subtreeWetFinset_shift,
          subtreeWetFinset_shift (ulamHarrisShift u ω) (fun w ↦ b (u ++ w)),
          subtreeWetFinset_congr_up _ _ b' (fun _ ↦ false) m []]
        congr 1; ext w; simp [List.append_assoc]
      · simp [hopen]
  have hm_root : Measurable (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
      subtreeDiffWetSize (z.1, z.2, fun _ ↦ false) m [] 0) :=
    (measurable_subtreeDiffWetSize m [] 0).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  rw [hfactor, ← Measure.map_map hm_root (measurable_shiftTreePair_proj u),
    map_shiftTreePair_treeDown]
  exact (subtreeSize_laws_treeDown μ p m).2 hμ0

end SubtreeProgenyLaws

/-! ### 3. Mutual independence via disjoint Ulam–Harris coordinate blocks -/

section MutualIndependence

attribute [local instance] sumMeasSpace

private abbrev BidirCoord := List ℕ ⊕ List ℕ ⊕ List ℕ

private def BidirCoordType (k : BidirCoord) : Type :=
  SumType (fun _ : List ℕ ↦ ℕ)
    (SumType (fun _ : List ℕ ↦ Bool) (fun _ : List ℕ ↦ Bool)) k

private instance instMeasurableSpaceBidirCoordType (k : BidirCoord) :
    MeasurableSpace (BidirCoordType k) :=
  sumMeasSpace (β := fun _ : List ℕ ↦ ℕ)
    (γ := SumType (fun _ : List ℕ ↦ Bool) (fun _ : List ℕ ↦ Bool))
    (inst_γ := sumMeasSpace) k

private def bidirCoordEval (k : BidirCoord) (c : BidirGWConfig) : BidirCoordType k :=
  match k with
  | Sum.inl u => c.1 u
  | Sum.inr j => match j with | Sum.inl u => c.2.1 u | Sum.inr u => c.2.2 u

private lemma measurable_bidirCoordEval (k : BidirCoord) : Measurable (bidirCoordEval k) := by
  rcases k with u | u | u
  · exact (measurable_pi_apply u).comp measurable_fst
  · exact (measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)

private lemma iIndepFun_bidirCoordEval (μ : Measure ℕ) [IsProbabilityMeasure μ] (p q : ℝ) :
    iIndepFun bidirCoordEval (bidirGWMeasure μ p q) := by
  have h₂₃ := iIndepFun_prod_sumElim
    (iIndepFun_eval_bernoulliProdMeasure (fun _ : List ℕ ↦ clampUnit p))
    (iIndepFun_eval_bernoulliProdMeasure (fun _ : List ℕ ↦ clampUnit q))
  have heval : bidirCoordEval =
      sumFun (fun (u : List ℕ) (ω : List ℕ → ℕ) ↦ ω u)
        (sumFun (fun (u : List ℕ) (b : List ℕ → Bool) ↦ b u)
          (fun (u : List ℕ) (b' : List ℕ → Bool) ↦ b' u)) := by
    funext k p; cases k with | inl _ => rfl | inr j => cases j <;> rfl
  rw [bidirGWMeasure_def, heval,
    show bernoulliHomMeasure (List ℕ) (clampUnit p) =
      bernoulliProdMeasure fun _ : List ℕ ↦ clampUnit p from rfl,
    show bernoulliHomMeasure (List ℕ) (clampUnit q) =
      bernoulliProdMeasure fun _ : List ℕ ↦ clampUnit q from rfl]
  exact iIndepFun_prod_sumElim (iIndepFun_eval_gwTreeMeasure μ) h₂₃

private def subtreeDownBlock (u : List ℕ) : Set BidirCoord :=
  (Sum.inl '' {v : List ℕ | u <+: v}) ∪
    (Sum.inr '' (Sum.inl '' {v : List ℕ | u <+: v ∧ u.length < v.length}))

private lemma measurable_subtreeWetSize_blockSigma (m : ℕ) (u : List ℕ) :
    Measurable[TauCeti.Probability.blockSigma bidirCoordEval (subtreeDownBlock u)]
      (fun c : BidirGWConfig ↦ subtreeWetSize c m u) := by
  induction m generalizing u with
  | zero =>
    rw [show (fun c : BidirGWConfig ↦ subtreeWetSize c 0 u) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [subtreeWetSize_def, subtreeWetFinset_zero]]
    exact measurable_const
  | succ m ih =>
    simp only [subtreeWetSize_def, subtreeWetFinset_succ]
    have hnotMem : ∀ c : BidirGWConfig, ([] : List ℕ) ∉ (Finset.range (c.1 u)).biUnion fun i ↦
        if c.2.1 (u ++ [i]) = true then
          (subtreeWetFinset c m (u ++ [i])).image (fun w ↦ i :: w)
        else ∅ := by
      intro c; simp only [Finset.mem_biUnion, Finset.mem_range, not_exists, not_and]
      intro i _ hmem; by_cases hopen : c.2.1 (u ++ [i]) = true <;> simp [hopen] at hmem
    have heq : (fun c : BidirGWConfig ↦ (insert ([] : List ℕ) ((Finset.range (c.1 u)).biUnion
        fun i ↦ if c.2.1 (u ++ [i]) = true then
          (subtreeWetFinset c m (u ++ [i])).image (fun w ↦ i :: w)
        else ∅)).card) =
        fun c ↦ 1 + ∑ i ∈ Finset.range (c.1 u),
          (if c.2.1 (u ++ [i]) = true then 1 else 0) * subtreeWetSize c m (u ++ [i]) := by
      funext c; rw [Finset.card_insert_of_notMem (hnotMem c), Finset.card_biUnion, add_comm]
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hopen : c.2.1 (u ++ [i]) = true
        · simp [hopen, Finset.card_image_of_injective _ List.cons_injective, subtreeWetSize_def]
        · simp [hopen]
      · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
        by_cases h1 : c.2.1 (u ++ [i]) = true <;> by_cases h2 : c.2.1 (u ++ [j]) = true
        · simp only [h1, h2, ↓reduceIte, Finset.mem_image] at hwi hwj
          rcases hwi with ⟨a, _, rfl⟩; rcases hwj with ⟨b, _, heq⟩; exact (List.cons.inj heq).1.symm
        · simp [h2] at hwj
        · simp [h1] at hwi
        · simp [h1] at hwi
    rw [heq]
    have hN : Measurable[TauCeti.Probability.blockSigma bidirCoordEval (subtreeDownBlock u)]
        (bidirCoordEval (Sum.inl u)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Or.inl ⟨u, List.prefix_refl u, rfl⟩)
    refine measurable_const.add
      (@measurable_sum_range_mul BidirGWConfig
        (TauCeti.Probability.blockSigma bidirCoordEval (subtreeDownBlock u)) _ _ _
        hN (fun i ↦ ?_) (fun i ↦ ?_))
    · have hb : Measurable[TauCeti.Probability.blockSigma bidirCoordEval (subtreeDownBlock u)]
          (bidirCoordEval (Sum.inr (Sum.inl (u ++ [i])))) :=
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Or.inr ⟨_, ⟨u ++ [i], ⟨List.prefix_append u [i], by simp⟩, rfl⟩, rfl⟩)
      exact (measurable_of_countable fun b : Bool ↦ if b = true then (1 : ℕ) else 0).comp hb
    · refine (ih (u ++ [i])).mono (TauCeti.Probability.blockSigma_mono ?_) le_rfl
      rintro _ (⟨v, hv, rfl⟩ | ⟨_, ⟨v, ⟨hv, hlen⟩, rfl⟩, rfl⟩)
      · exact Or.inl ⟨v, (List.prefix_append u [i]).trans hv, rfl⟩
      · exact Or.inr ⟨_, ⟨v, ⟨(List.prefix_append u [i]).trans hv,
          lt_trans (by simp) hlen⟩, rfl⟩, rfl⟩

/-- Indexed family of cluster partition observables for source `List.replicate r 0` and
truncation radius $R$: index $0$ is `highestWetDist c (List.replicate r 0)`, index $1$ is
`subtreeWetSize c (R - r) (List.replicate r 0)`, and index $i + 1$ ($1 \le i \le r$) is
`subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0`. -/
def subtreePartitionObs (R r : ℕ) (idx : Fin (r + 2)) (c : BidirGWConfig) : ℕ :=
  if idx.1 = 0 then highestWetDist c (List.replicate r 0)
  else if idx.1 = 1 then subtreeWetSize c (R - r) (List.replicate r 0)
  else subtreeDiffWetSize c (R - (r - (idx.1 - 1))) (List.replicate (r - (idx.1 - 1)) 0) 0

/-- Evaluation of `subtreePartitionObs` at index `0`. -/
@[simp, grind =]
theorem subtreePartitionObs_zero (R r : ℕ) (c : BidirGWConfig) :
    subtreePartitionObs R r 0 c = highestWetDist c (List.replicate r 0) := rfl

/-- Evaluation of `subtreePartitionObs` at index `1`. -/
@[simp, grind =]
theorem subtreePartitionObs_one (R r : ℕ) (c : BidirGWConfig) :
    subtreePartitionObs R r 1 c = subtreeWetSize c (R - r) (List.replicate r 0) := rfl

/-- Evaluation of `subtreePartitionObs` at index `idx` with `2 ≤ idx.1`. -/
theorem subtreePartitionObs_of_two_le (R r : ℕ) (idx : Fin (r + 2)) (hidx : 2 ≤ idx.1)
    (c : BidirGWConfig) :
    subtreePartitionObs R r idx c =
      subtreeDiffWetSize c (R - (r - (idx.1 - 1))) (List.replicate (r - (idx.1 - 1)) 0) 0 := by
  simp [subtreePartitionObs, show idx.1 ≠ 0 by omega, show idx.1 ≠ 1 by omega]

/-- Measurability of each component `subtreePartitionObs R r idx` on `BidirGWConfig`. -/
theorem measurable_subtreePartitionObs (R r : ℕ) (idx : Fin (r + 2)) :
    Measurable (subtreePartitionObs R r idx) := by
  unfold subtreePartitionObs; split_ifs
  · exact measurable_highestWetDist _
  · exact measurable_subtreeWetSize _ _
  · exact measurable_subtreeDiffWetSize _ _ _

private def subtreePartitionBlock (r : ℕ) (idx : Fin (r + 2)) : Set BidirCoord :=
  if idx.1 = 0 then
    Sum.inr '' (Sum.inr '' Set.univ)
  else if idx.1 = 1 then
    subtreeDownBlock (List.replicate r 0)
  else
    let k := r - (idx.1 - 1)
    (Sum.inl '' ({List.replicate k 0} ∪
        {v : List ℕ | ∃ j ≠ 0, List.replicate k 0 ++ [j] <+: v})) ∪
      (Sum.inr '' (Sum.inl '' {v : List ℕ | ∃ j ≠ 0, List.replicate k 0 ++ [j] <+: v}))

private lemma not_replicate_prefix_snoc_ne_zero {k a j : ℕ} {v : List ℕ}
    (ha : k < a) (hj : j ≠ 0) (hp1 : List.replicate a 0 <+: v)
    (hp2 : List.replicate k 0 ++ [j] <+: v) : False := by
  rcases hp1 with ⟨t₁, rfl⟩; rcases hp2 with ⟨t₂, heq⟩
  have h0 : j = 0 := by
    simpa [List.getElem?_append, show k < a by omega] using congrArg (fun l : List ℕ ↦ l[k]?) heq
  exact hj h0

private lemma not_mem_inr_inr_union_inl_inr_inl {A B : Set (List ℕ)} {u : List ℕ} :
    Sum.inr (Sum.inr u) ∉ (Sum.inl '' A) ∪ (Sum.inr '' (Sum.inl '' B)) := by
  rintro (⟨_, _, h⟩ | ⟨_, ⟨_, _, h⟩, ⟨⟩⟩) <;> cases h

private lemma pairwise_disjoint_subtreePartitionBlock (r : ℕ) :
    Pairwise fun i j : Fin (r + 2) ↦
      Disjoint (subtreePartitionBlock r i) (subtreePartitionBlock r j) := by
  have hsymm : ∀ a b : Fin (r + 2), a.1 < b.1 →
      Disjoint (subtreePartitionBlock r a) (subtreePartitionBlock r b) := by
    intro a b hab; rw [Set.disjoint_left]; intro z hza hzb
    by_cases ha0 : a.1 = 0
    · simp only [subtreePartitionBlock, ha0, ↓reduceIte, Set.mem_image, Set.mem_univ,
        true_and] at hza
      rcases hza with ⟨_, ⟨u, rfl⟩, rfl⟩
      simp only [subtreePartitionBlock, show b.1 ≠ 0 by omega, ↓reduceIte,
        subtreeDownBlock] at hzb
      split_ifs at hzb <;> exact not_mem_inr_inr_union_inl_inr_inl hzb
    · by_cases ha1 : a.1 = 1
      · have hkr : r - (b.1 - 1) < r := by omega
        simp only [subtreePartitionBlock, subtreeDownBlock, ha1, show b.1 ≠ 0 by omega,
          show b.1 ≠ 1 by omega, ↓reduceIte, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] at hza hzb
        rcases hza with ⟨v, hv, rfl⟩ | ⟨_, ⟨v, ⟨hv, _⟩, rfl⟩, rfl⟩
        · rcases hzb with ⟨v', hv', heq⟩ | ⟨_, _, heq⟩ <;> cases heq
          rcases hv' with rfl | ⟨j, hj, hp2⟩
          · have hlen := hv.length_le; simp at hlen; omega
          · exact not_replicate_prefix_snoc_ne_zero hkr hj hv hp2
        · rcases hzb with ⟨_, _, heq⟩ | ⟨_, ⟨v', ⟨j, hj, hp2⟩, rfl⟩, heq⟩ <;> cases heq
          exact not_replicate_prefix_snoc_ne_zero hkr hj hv hp2
      · have hk₂₁ : r - (b.1 - 1) < r - (a.1 - 1) := by omega
        simp only [subtreePartitionBlock, ha0, ha1, show b.1 ≠ 0 by omega, show b.1 ≠ 1 by omega,
          ↓reduceIte, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          at hza hzb
        rcases hza with ⟨v, hv₁, rfl⟩ | ⟨_, ⟨v, ⟨j₁, hj₁, hp₁⟩, rfl⟩, rfl⟩
        · rcases hzb with ⟨v', hv₂, heq⟩ | ⟨_, _, heq⟩ <;> cases heq
          rcases hv₁ with rfl | ⟨j₁, hj₁, hp₁⟩
          · rcases hv₂ with hv2_eq | ⟨j₂, hj₂, hp₂⟩
            · have := congrArg List.length hv2_eq; simp at this; omega
            · exact not_replicate_prefix_snoc_ne_zero hk₂₁ hj₂ (List.prefix_refl _) hp₂
          · rcases hv₂ with rfl | ⟨j₂, hj₂, hp₂⟩
            · have hlen := hp₁.length_le; simp at hlen; omega
            · exact not_replicate_prefix_snoc_ne_zero hk₂₁ hj₂
                ((List.prefix_append _ _).trans hp₁) hp₂
        · rcases hzb with ⟨_, _, heq⟩ | ⟨_, ⟨v', ⟨j₂, hj₂, hp₂⟩, rfl⟩, heq⟩ <;> cases heq
          exact not_replicate_prefix_snoc_ne_zero hk₂₁ hj₂
            ((List.prefix_append _ _).trans hp₁) hp₂
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hsymm i j hlt
  · exact (hsymm j i hgt).symm

/-- **Mutual independence of the subtree partition observables**: under `bidirGWMeasure μ p q`,
the upward wet distance `highestWetDist · (List.replicate r 0)`, the downward subtree size
`subtreeWetSize · (R - r) (List.replicate r 0)`, and the excluded-child subtree sizes
`subtreeDiffWetSize · (R - (r - i)) (List.replicate (r - i) 0) 0` ($1 \le i \le r$) are mutually
independent. -/
theorem iIndepFun_subtreePartitionObs_bidirGWMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℝ) (R r : ℕ) :
    iIndepFun (subtreePartitionObs R r) (bidirGWMeasure μ p q) := by
  refine iIndepFun_of_blockSigma (iIndepFun_bidirCoordEval μ p q) measurable_bidirCoordEval
    (pairwise_disjoint_subtreePartitionBlock r) fun idx ↦ ?_
  by_cases h0 : idx.1 = 0
  · let B₀ : Set BidirCoord := Sum.inr '' (Sum.inr '' Set.univ)
    have hB : subtreePartitionBlock r idx = B₀ := by simp [subtreePartitionBlock, h0, B₀]
    have hobs : subtreePartitionObs R r idx = fun c ↦ highestWetDist c (List.replicate r 0) := by
      funext c; simp [subtreePartitionObs, h0]
    rw [hB, hobs]
    have hup : ∀ m : ℕ, Measurable[TauCeti.Probability.blockSigma bidirCoordEval B₀]
        (bidirCoordEval
          (Sum.inr (Sum.inr ((List.replicate r 0).take ((List.replicate r 0).length - m))))) :=
      fun m ↦ TauCeti.Probability.measurable_blockSigma_of_mem ⟨_, ⟨_, mem_univ _, rfl⟩, rfl⟩
    have hm_set : ∀ k : ℕ, MeasurableSet[TauCeti.Probability.blockSigma bidirCoordEval B₀]
        {c : BidirGWConfig | ∀ m < k,
          c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true} := by
      intro k; induction k with
      | zero => simp [MeasurableSet.univ]
      | succ k ihk =>
        have heq : {c : BidirGWConfig | ∀ m < k + 1,
            c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true} =
            {c : BidirGWConfig | ∀ m < k,
              c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true} ∩
            {c : BidirGWConfig |
              c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - k)) = true} := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨fun m hm ↦ h m (Nat.lt_succ_of_lt hm), h k (Nat.lt_succ_self k)⟩,
            fun ⟨h2, h3⟩ m hm ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
              · exact h2 m hlt
              · exact h3⟩
        rw [heq]; exact ihk.inter ((hup k) (measurableSet_singleton true))
    simp only [highestWetDist_def]
    induction (Finset.range ((List.replicate r 0).length + 1)) using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert a s ha ihs =>
      have heq_ins : (fun c : BidirGWConfig ↦
          ((insert a s).filter (fun k ↦ ∀ m ∈ Finset.range k,
            c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true)).sup id) =
          fun c ↦ max (if ∀ m < a,
              c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true
            then a else 0)
            ((s.filter (fun k ↦ ∀ m ∈ Finset.range k,
              c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true)).sup
              id) := by
        funext c
        by_cases hca : ∀ m < a,
            c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true
        · have hmem : ∀ m ∈ Finset.range a,
              c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true :=
            fun m hm ↦ hca m (Finset.mem_range.mp hm)
          rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Finset.sup_insert,
            ite_eq_left_iff.mpr fun h ↦ absurd hca h, id_eq]
        · have hnot : ¬ ∀ m ∈ Finset.range a,
              c.2.2 ((List.replicate r 0).take ((List.replicate r 0).length - m)) = true :=
            fun h ↦ hca fun m hm ↦ h m (Finset.mem_range.mpr hm)
          rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
            ite_eq_right_iff.mpr fun h ↦ absurd h hca, Nat.zero_max]
      rw [heq_ins]
      exact (Measurable.ite (hm_set a) measurable_const measurable_const).max ihs
  · by_cases h1 : idx.1 = 1
    · have hB : subtreePartitionBlock r idx = subtreeDownBlock (List.replicate r 0) := by
        simp [subtreePartitionBlock, h1]
      have hobs : subtreePartitionObs R r idx =
          fun c ↦ subtreeWetSize c (R - r) (List.replicate r 0) := by
        funext c; simp [subtreePartitionObs, h1]
      rw [hB, hobs]
      exact measurable_subtreeWetSize_blockSigma (R - r) (List.replicate r 0)
    · set m := R - (r - (idx.1 - 1))
      set u := List.replicate (r - (idx.1 - 1)) 0
      let B_idx : Set BidirCoord :=
        (Sum.inl '' ({u} ∪ {v : List ℕ | ∃ j ≠ 0, u ++ [j] <+: v})) ∪
          (Sum.inr '' (Sum.inl '' {v : List ℕ | ∃ j ≠ 0, u ++ [j] <+: v}))
      have hB : subtreePartitionBlock r idx = B_idx := by
        simp [subtreePartitionBlock, h0, h1, B_idx, u]
      have hobs : subtreePartitionObs R r idx = fun c ↦ subtreeDiffWetSize c m u 0 := by
        funext c; simp [subtreePartitionObs, h0, h1, m, u]
      rw [hB, hobs]
      cases m with
      | zero =>
        rw [show (fun c : BidirGWConfig ↦ subtreeDiffWetSize c 0 u 0) = fun _ ↦ 1 from
          funext fun _ ↦ by simp [subtreeDiffWetSize_zero]]
        exact measurable_const
      | succ m =>
        simp only [subtreeDiffWetSize_succ]
        have hrew : (fun c : BidirGWConfig ↦ 1 + ∑ x ∈ (Finset.range (c.1 u)).erase 0,
            if c.2.1 (u ++ [x]) = true then subtreeWetSize c m (u ++ [x]) else 0) =
            fun c ↦ 1 + ∑ j ∈ Finset.range (c.1 u),
              (if j = 0 then 0 else if c.2.1 (u ++ [j]) = true then 1 else 0) *
                (if j = 0 then 0 else subtreeWetSize c m (u ++ [j])) := by
          funext c; congr 1
          rw [← Finset.filter_ne', Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j = 0 <;> by_cases hopen : c.2.1 (u ++ [j]) = true <;>
            simp [hj0, hopen]
        rw [hrew]
        have hN : Measurable[TauCeti.Probability.blockSigma bidirCoordEval B_idx]
            (bidirCoordEval (Sum.inl u)) :=
          TauCeti.Probability.measurable_blockSigma_of_mem (Or.inl ⟨u, Or.inl rfl, rfl⟩)
        refine measurable_const.add
          (@measurable_sum_range_mul BidirGWConfig
            (TauCeti.Probability.blockSigma bidirCoordEval B_idx) _ _ _
            hN (fun j ↦ ?_) (fun j ↦ ?_))
        · by_cases hj0 : j = 0
          · subst hj0; simp [measurable_const]
          · simp only [hj0, ↓reduceIte]
            have hb : Measurable[TauCeti.Probability.blockSigma bidirCoordEval B_idx]
                (bidirCoordEval (Sum.inr (Sum.inl (u ++ [j])))) :=
              TauCeti.Probability.measurable_blockSigma_of_mem
                (Or.inr ⟨_, ⟨u ++ [j], ⟨j, hj0, List.prefix_refl _⟩, rfl⟩, rfl⟩)
            exact (measurable_of_countable fun b : Bool ↦ if b = true then (1 : ℕ) else 0).comp hb
        · by_cases hj0 : j = 0
          · subst hj0; simp [measurable_const]
          · simp only [hj0, ↓reduceIte]
            refine (measurable_subtreeWetSize_blockSigma m (u ++ [j])).mono
              (TauCeti.Probability.blockSigma_mono ?_) le_rfl
            rintro _ (⟨v, hv, rfl⟩ | ⟨_, ⟨v, ⟨hv, _⟩, rfl⟩, rfl⟩)
            · exact Or.inl ⟨v, Or.inr ⟨j, hj0, hv⟩, rfl⟩
            · exact Or.inr ⟨_, ⟨v, ⟨j, hj0, hv⟩, rfl⟩, rfl⟩

/-- Pairwise independence between `highestWetDist · (List.replicate r 0)` and each excluded-child
subtree size `subtreeDiffWetSize · (R - (r - i)) (List.replicate (r - i) 0) 0` for
$1 \le i \le r$. -/
theorem indepFun_highestWetDist_subtreeDiffWetSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℝ) (R r i : ℕ) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    IndepFun (fun c ↦ highestWetDist c (List.replicate r 0))
      (fun c ↦ subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0)
      (bidirGWMeasure μ p q) := by
  have hind := (iIndepFun_subtreePartitionObs_bidirGWMeasure μ p q R r).indepFun
    (show (⟨0, by omega⟩ : Fin (r + 2)) ≠ ⟨i + 1, by omega⟩ by simp)
  unfold subtreePartitionObs at hind; simpa [show i ≠ 0 by omega] using hind

/-- Pairwise independence between any pair of distinct `subtreePartitionObs` coordinates and a
third distinct coordinate. -/
theorem indepFun_pair_subtreePartitionObs (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℝ) (R r : ℕ) {a₀ a₁ b : Fin (r + 2)} (hb₀ : b ≠ a₀) (hb₁ : b ≠ a₁) :
    IndepFun (fun c ↦ (subtreePartitionObs R r a₀ c, subtreePartitionObs R r a₁ c))
      (subtreePartitionObs R r b) (bidirGWMeasure μ p q) := by
  have hdisj : Disjoint ({a₀, a₁} : Finset (Fin (r + 2))) {b} := by
    rw [Finset.disjoint_singleton_right]; simp [hb₀, hb₁]
  have hind := (iIndepFun_subtreePartitionObs_bidirGWMeasure μ p q R r).indepFun_finset
    {a₀, a₁} {b} hdisj (measurable_subtreePartitionObs R r)
  exact hind.comp
    ((measurable_pi_apply (⟨a₀, by simp⟩ : ({a₀, a₁} : Finset (Fin (r + 2))))).prodMk
      (measurable_pi_apply (⟨a₁, by simp⟩ : ({a₀, a₁} : Finset (Fin (r + 2))))))
    (measurable_pi_apply (⟨b, by simp⟩ : ({b} : Finset (Fin (r + 2)))))

end MutualIndependence

end Papers.arxiv_2109_04958
