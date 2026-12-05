module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin S.
   Krejca, Louise Molitor, "The Flip Schelling Process on Random Geometric and Erd\"os-R\'enyi
   Graphs", arXiv:2102.09856, https://arxiv.org/abs/2102.09856. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2102_09856.Defs
import PaperLib.Probability.Percolation.BernoulliProduct
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2102_09856.DecisiveAndRandomWalk

/-!
# Monochrome Edge Fraction on Erdős–Rényi Random Graphs

This module formalizes the upper bound on the expected fraction of monochrome edges after one
round of the Flip-Schelling-Process (FSP) on Erdős–Rényi random graphs `G(n, p)` with expected
average degree `\bar{\delta} = (n - 1) p = o(\sqrt{n})`, verified under standard Lean axioms.

## Main declarations

- `erAvgDegree`: expected average degree `(n - 1) * p` of `G(n, p)`.
- `er_prob_adj`, `er_indepFun_adj_commonNeighborCard`, `er_hasLaw_commonNeighborCard`: edge
  inclusion probability, independence between edge presence and common neighborhood size, and the
  exact `Bin(n - 2, p^2)` law of the common neighborhood cardinality.
- `er_prob_commonNeighborCard_zero`, `er_prob_commonNeighborCard_pos`,
  `er_prob_commonNeighborCard_pos_le`, `er_prob_commonNeighborCard_pos_le_mul_n`: exact
  probability of an edge having zero common neighbors and Bernoulli-inequality upper bounds for
  positive common neighborhood size.
- `er_adj_and_monochrome_prob_le`, `er_adj_and_monochrome_prob_le_paper`,
  `er_edge_monochrome_cond_prob_le`, `er_edge_monochrome_cond_prob_le_paper`,
  `er_expected_edgeFinset_card`, `er_expected_monochrome_div_expected_edges_le`: upper bounds on
  the joint, edge-conditional, and ratio-of-expectations monochrome probabilities.
- `fsp_integral_monochromeEdgeFraction_le`, `er_expected_monochromeEdgeFraction_quant`:
  deterministic FSP fiber bound and unconditional quantitative upper bound
  `1 / 2 + 8 / √n + n * p ^ 2` for `E[monochromeEdgeFraction]` for all `2 ≤ n` and `p ∈ [0, 1]`.
- `er_expected_monochromeEdgeFraction_asymptotic`, `er_edge_monochrome_prob_asymptotic`:
  asymptotic `1 / 2 + o(1)` upper bounds whenever `(n - 1) p = o(√n)`.
- `er_constant_degree_monochrome_upper_bound`: intended-domain non-vacuity witness at expected
  average degree `4`.

## Source correspondence

- `arxiv_random_schelling.tex` (arXiv:2102.09856), Section 2
  (expected average degree of `G(n, p)`) and Section 4 (Erdős–Rényi graphs).
-/

public section

namespace Papers.arxiv_2102_09856

open scoped ENNReal NNReal ProbabilityTheory
open Asymptotics Filter MeasureTheory ProbabilityTheory SimpleGraph

/-! ### Part 1: Expected Average Degree and Common Neighborhood Distribution in `G(n, p)` -/

/-- The expected average degree `(n - 1) * p` of an Erdős–Rényi random graph `G(n, p)`. -/
def erAvgDegree (n : ℕ) (p : unitInterval) : ℝ :=
  ((n : ℝ) - 1) * (p : ℝ)

theorem erAvgDegree_def (n : ℕ) (p : unitInterval) :
    erAvgDegree n p = ((n : ℝ) - 1) * (p : ℝ) := by rfl

/-- Canonical classical decidability for `G.Adj` on finite graphs `SimpleGraph (Fin n)`, used to
state measurable/integrable observables over `erdosRenyiMeasure (Fin n) p` cleanly. -/
private noncomputable abbrev decAdj {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj :=
  Classical.decRel G.Adj

/-- Canonical classical `Fintype` instance on `G.edgeSet` for `G : SimpleGraph (Fin n)`. -/
private noncomputable abbrev fintypeEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype G.edgeSet :=
  @SimpleGraph.fintypeEdgeSet (Fin n) G _ (decAdj G)

private abbrev NonDiagEdge (n : ℕ) : Type :=
  {e : Sym2 (Fin n) // ¬ e.IsDiag}

private abbrev otherVertex {n : ℕ} (u v : Fin n) : Type :=
  {w : Fin n // w ≠ u ∧ w ≠ v}

private lemma card_nonDiagEdge (n : ℕ) : Fintype.card (NonDiagEdge n) = n.choose 2 := by
  simpa [NonDiagEdge, Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)

private lemma measurableSet_of_eq_top {α : Type*} {m : MeasurableSpace α} (h : m = ⊤)
    (s : Set α) : @MeasurableSet α m s := by
  subst h; trivial

private lemma measurableSet_simpleGraph {n : ℕ} (s : Set (SimpleGraph (Fin n))) :
    MeasurableSet s :=
  measurableSet_of_eq_top (SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)) s

private lemma discreteMeasurableSpace_simpleGraph (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph (Fin n)) :=
  ⟨measurableSet_simpleGraph⟩

private lemma discreteMeasurableSpace_boolFun {ι : Type*} [Finite ι] :
    DiscreteMeasurableSpace (ι → Bool) :=
  ⟨fun s ↦ measurableSet_of_eq_top measurableSpace_pi_bool_eq_top s⟩

private lemma measurable_of_simpleGraph {n : ℕ} {α : Type*} [MeasurableSpace α]
    (f : SimpleGraph (Fin n) → α) : Measurable f :=
  fun s _ ↦ measurableSet_simpleGraph (f ⁻¹' s)

private lemma measurable_of_boolFun {ι α : Type*} [Finite ι] [MeasurableSpace α]
    (f : (ι → Bool) → α) : Measurable f := by
  have := discreteMeasurableSpace_boolFun (ι := ι); exact .of_discrete

private lemma measurableSet_fsp {n : ℕ} (s : Set ((Fin n → Bool) × (Fin n → Bool))) :
    MeasurableSet s := by
  have := discreteMeasurableSpace_boolFun (ι := Fin n); exact MeasurableSet.of_discrete

private lemma measurableSet_erFsp {n : ℕ}
    (s : Set (SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)))) :
    MeasurableSet s := by
  have := discreteMeasurableSpace_simpleGraph n
  have := discreteMeasurableSpace_boolFun (ι := Fin n)
  exact MeasurableSet.of_discrete

private lemma integrable_of_er {n : ℕ} (p : unitInterval) (f : SimpleGraph (Fin n) → ℝ) :
    Integrable f (erdosRenyiMeasure (Fin n) p) := by
  have := discreteMeasurableSpace_simpleGraph n; exact Integrable.of_finite

private lemma integrable_of_fsp {n : ℕ} (f : ((Fin n → Bool) × (Fin n → Bool)) → ℝ) :
    Integrable f (fspMeasure (Fin n)) := by
  have := discreteMeasurableSpace_boolFun (ι := Fin n); exact Integrable.of_finite

private lemma integrable_of_erFsp_prod {n : ℕ} (p : unitInterval)
    (f : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) → ℝ) :
    Integrable f ((erdosRenyiMeasure (Fin n) p).prod (fspMeasure (Fin n))) := by
  have := discreteMeasurableSpace_simpleGraph n
  have := discreteMeasurableSpace_boolFun (ι := Fin n)
  exact Integrable.of_finite

private lemma integrable_of_erFsp {n : ℕ} (p : unitInterval)
    (f : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) → ℝ) :
    Integrable f (erFspMeasure n p) := by
  rw [erFspMeasure_def]; exact integrable_of_erFsp_prod p f

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum' t hft), ih hft]

private lemma measureReal_inter_preimage_eq_mul_of_indepFun
    {Ω β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ : Measure Ω} {f : Ω → β₁} {g : Ω → β₂} (h : IndepFun f g μ)
    {s : Set β₁} {t : Set β₂} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real (f ⁻¹' s ∩ g ⁻¹' t) = μ.real (f ⁻¹' s) * μ.real (g ⁻¹' t) := by
  have hm := (indepFun_iff_measure_inter_preimage_eq_mul.mp h) s t hs ht
  simp only [Measure.real, hm, ENNReal.toReal_mul]

private lemma erFspMeasure_real_eq_integral {n : ℕ} (p : unitInterval)
    (A : Set (SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)))) :
    (erFspMeasure n p).real A =
      ∫ G, (fspMeasure (Fin n)).real {ω₂ | (G, ω₂) ∈ A} ∂(erdosRenyiMeasure (Fin n) p) := by
  rw [← integral_indicator_one (measurableSet_erFsp A), erFspMeasure_def,
    integral_prod _ (integrable_of_erFsp_prod p _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  dsimp only
  have hsec :
      (fun ω₂ ↦ A.indicator (1 : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) → ℝ)
          (G, ω₂)) =
        {ω₂ | (G, ω₂) ∈ A}.indicator (1 : ((Fin n → Bool) × (Fin n → Bool)) → ℝ) := by
    ext ω₂; simp [Set.indicator]
  rw [hsec, integral_indicator_one (measurableSet_fsp _)]

private lemma er_prob_edge_mem {n : ℕ} (p : unitInterval) (e : NonDiagEdge n) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet} = (p : ℝ) := by
  rw [erdosRenyiMeasure_real_apply, bernoulliHomMeasure_def]
  have hpre :
      edgeBoolEquiv (Fin n) ⁻¹' {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet} =
        {ω : NonDiagEdge n → Bool | ω e = true} := by
    ext ω; exact edgeBoolEquiv_mem_edgeSet (Fin n) ω e
  rw [hpre, bernoulliProdMeasure_real_eval_true]

/-- Under `G(n, p)`, any two distinct vertices `u` and `v` are adjacent with probability `p`. -/
theorem er_prob_adj {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | G.Adj u v} = (p : ℝ) := by
  let e : NonDiagEdge n := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  have hset : {G : SimpleGraph (Fin n) | G.Adj u v} =
      {G : SimpleGraph (Fin n) | e.1 ∈ G.edgeSet} := by
    ext G; simp [e]
  rw [hset]; exact er_prob_edge_mem p e

private lemma er_prob_two_edges_mem {n : ℕ} (p : unitInterval) {e₁ e₂ : NonDiagEdge n}
    (hne : e₁ ≠ e₂) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | e₁.1 ∈ G.edgeSet ∧ e₂.1 ∈ G.edgeSet} =
      (p : ℝ) * (p : ℝ) := by
  rw [erdosRenyiMeasure_real_apply, bernoulliHomMeasure_def]
  have hpre :
      edgeBoolEquiv (Fin n) ⁻¹'
          {G : SimpleGraph (Fin n) | e₁.1 ∈ G.edgeSet ∧ e₂.1 ∈ G.edgeSet} =
        ((fun ω : NonDiagEdge n → Bool ↦ ω e₁) ⁻¹' {true}) ∩
          ((fun ω : NonDiagEdge n → Bool ↦ ω e₂) ⁻¹' {true}) := by
    ext ω; simp [edgeBoolEquiv_mem_edgeSet]
  rw [hpre]
  have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : NonDiagEdge n ↦ p)).indepFun hne
  rw [measureReal_inter_preimage_eq_mul_of_indepFun hind
    (MeasurableSet.singleton true) (MeasurableSet.singleton true)]
  simpa only [Set.preimage, Set.mem_singleton_iff] using
    congrArg₂ (· * ·) (bernoulliProdMeasure_real_eval_true (fun _ : NonDiagEdge n ↦ p) e₁)
      (bernoulliProdMeasure_real_eval_true (fun _ : NonDiagEdge n ↦ p) e₂)

private lemma map_precomp_bernoulliHomMeasure {α β : Type*} {g : α → β}
    (hg : Function.Injective g) (p : unitInterval) :
    (bernoulliHomMeasure β p).map (fun ω a ↦ ω (g a)) = bernoulliHomMeasure α p := by
  let e : α ≃ Set.range g := Equiv.ofInjective g hg
  have hcomp :
      (fun (ω : β → Bool) (a : α) ↦ ω (g a)) =
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm) ∘ (Set.range g).domRestrict := by
    ext ω a; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Set.domRestrict, e]
  have hm_dom : Measurable ((Set.range g).domRestrict : (β → Bool) → (Set.range g → Bool)) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply x.1
  rw [hcomp, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    ← Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm).measurable hm_dom,
    map_domRestrict_bernoulliProdMeasure]
  simpa using map_piCongrLeft_bernoulliProdMeasure (fun _ : α ↦ p) e.symm

private lemma map_and_bernoulliHomMeasure {W : Type*} [Finite W] (p : unitInterval) :
    (bernoulliHomMeasure (W × Bool) p).map (fun η w ↦ η (w, false) && η (w, true)) =
      bernoulliHomMeasure W ⟨(p : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [p.2.1, p.2.2]⟩⟩ := by
  classical
  have := Fintype.ofFinite W
  let f : (W × Bool → Bool) → (W → Bool) := fun η w ↦ η (w, false) && η (w, true)
  refine Measure.ext_of_measureReal_singleton fun τ ↦ ?_
  rw [map_measureReal_apply (measurable_of_boolFun f) (MeasurableSet.singleton τ),
    bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  let A : Finset (W × Bool → Bool) := Finset.univ.filter fun η ↦ f η = τ
  have hpre : f ⁻¹' {τ} = (A : Set (W × Bool → Bool)) := by ext η; simp [A]
  rw [hpre, bernoulliProdMeasure_real_apply_finset]
  let φ : (W → Bool × Bool) ≃ (W × Bool → Bool) :=
    { toFun := fun g x ↦ if x.2 then (g x.1).2 else (g x.1).1
      invFun := fun η w ↦ (η (w, false), η (w, true))
      left_inv := fun g ↦ by ext w <;> rfl
      right_inv := fun η ↦ by ext ⟨w, b⟩; cases b <;> rfl }
  let S : W → Finset (Bool × Bool) := fun w ↦
    Finset.univ.filter fun b : Bool × Bool ↦ (b.1 && b.2) = τ w
  have hbij :
      ∑ η ∈ A, ∏ x : W × Bool,
          (p : ℝ) ^ (η x).toNat * (1 - (p : ℝ)) ^ (1 - (η x).toNat) =
        ∑ g ∈ Fintype.piFinset S, ∏ w : W,
          ((p : ℝ) ^ (g w).1.toNat * (1 - (p : ℝ)) ^ (1 - (g w).1.toNat)) *
          ((p : ℝ) ^ (g w).2.toNat * (1 - (p : ℝ)) ^ (1 - (g w).2.toNat)) := by
    refine Finset.sum_bij (fun η _ ↦ φ.symm η) ?_ (fun _ _ _ _ h ↦ φ.symm.injective h) ?_ ?_
    · intro η hη
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hη
      rw [Fintype.mem_piFinset]
      intro w; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, φ]; exact congrFun hη w
    · intro g hg
      refine ⟨φ g, ?_, φ.symm_apply_apply g⟩
      rw [Fintype.mem_piFinset] at hg
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      ext w; have hw := hg w
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw; simpa [f, φ] using hw
    · intro η _
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Fintype.prod_bool]; simp [φ, mul_comm]
  rw [hbij]
  have hprod_sum := Finset.prod_univ_sum S (fun (_ : W) (b : Bool × Bool) ↦
    ((p : ℝ) ^ b.1.toNat * (1 - (p : ℝ)) ^ (1 - b.1.toNat)) *
      ((p : ℝ) ^ b.2.toNat * (1 - (p : ℝ)) ^ (1 - b.2.toNat)))
  refine hprod_sum.symm.trans (Finset.prod_congr rfl fun w _ ↦ ?_)
  have hsum4 : ∀ h : Bool × Bool → ℝ,
      ∑ b ∈ S w, h b =
        (if (false && false) = τ w then h (false, false) else 0) +
        (if (false && true) = τ w then h (false, true) else 0) +
        (if (true && false) = τ w then h (true, false) else 0) +
        (if (true && true) = τ w then h (true, true) else 0) := by
    intro h; rw [Finset.sum_filter, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring
  rw [hsum4]; cases τ w <;> simp <;> ring

private lemma card_otherVertex {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Fintype.card (otherVertex u v) = n - 2 := by
  have hcard :
      Fintype.card (otherVertex u v) = ((Finset.univ : Finset (Fin n)) \ {u, v}).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun w ↦ ⟨w.1, by simp [w.2.1, w.2.2]⟩
        invFun := fun w ↦ ⟨w.1, by
          have hw := w.2
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hw
          exact hw⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  rw [hcard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair huv]

private def pairEdge {n : ℕ} (u v : Fin n) (x : otherVertex u v × Bool) : NonDiagEdge n :=
  if x.2 then ⟨s(v, x.1.1), Sym2.mk_isDiag_iff.not.mpr x.1.2.2.symm⟩
  else ⟨s(u, x.1.1), Sym2.mk_isDiag_iff.not.mpr x.1.2.1.symm⟩

private lemma pairEdge_injective {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Function.Injective (pairEdge u v) := by
  rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ h
  have h1 : (pairEdge u v (w₁, b₁)).1 = (pairEdge u v (w₂, b₂)).1 := congrArg Subtype.val h
  cases b₁ <;> cases b₂ <;> simp only [pairEdge, Bool.false_eq_true, ↓reduceIte, Sym2.eq,
    Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h1
  · rcases h1 with ⟨_, hw⟩ | ⟨hwu, _⟩
    · exact Prod.ext (Subtype.ext hw) rfl
    · exact absurd hwu.symm w₂.2.1
  · rcases h1 with ⟨huv', _⟩ | ⟨huw, _⟩
    · exact absurd huv' huv
    · exact absurd huw.symm w₂.2.1
  · rcases h1 with ⟨hvu, _⟩ | ⟨hvw, _⟩
    · exact absurd hvu.symm huv
    · exact absurd hvw.symm w₂.2.2
  · rcases h1 with ⟨_, hw⟩ | ⟨hwv, _⟩
    · exact Prod.ext (Subtype.ext hw) rfl
    · exact absurd hwv.symm w₂.2.2

private lemma pairEdge_ne_base {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (x : otherVertex u v × Bool) :
    pairEdge u v x ≠ ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ := by
  intro h
  have h1 : (pairEdge u v x).1 = s(u, v) := congrArg Subtype.val h
  rcases x with ⟨w, b⟩
  cases b <;> simp only [pairEdge, Bool.false_eq_true, ↓reduceIte, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.swap_prod_mk] at h1
  · rcases h1 with ⟨_, hwv⟩ | ⟨_, hwu⟩
    · exact w.2.2 hwv
    · exact w.2.1 hwu
  · rcases h1 with ⟨hvu, _⟩ | ⟨_, hwv⟩
    · exact huv hvu.symm
    · exact w.2.1 hwv

private lemma commonNeighborCard_edgeBoolEquiv {n : ℕ} {u v : Fin n}
    (ω : NonDiagEdge n → Bool) :
    @commonNeighborCard (Fin n) _ _ (edgeBoolEquiv (Fin n) ω) (decAdj _) u v =
      (Finset.univ.filter fun w : otherVertex u v ↦
        (ω (pairEdge u v (w, false)) && ω (pairEdge u v (w, true))) = true).card := by
  let _ := decAdj (edgeBoolEquiv (Fin n) ω)
  rw [commonNeighborCard_def]
  refine Finset.card_bij (fun w hw ↦ ⟨w, by
      rw [mem_commonNeighborFinset] at hw; exact ⟨hw.1.ne.symm, hw.2.ne.symm⟩⟩)
    ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  · intro w hw
    rw [mem_commonNeighborFinset, edgeBoolEquiv_adj, edgeBoolEquiv_adj] at hw
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [pairEdge, hw.1.2, hw.2.2]⟩
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hwand : ω (pairEdge u v (w, false)) = true ∧ ω (pairEdge u v (w, true)) = true := by
      simpa [Bool.and_eq_true] using hw.2
    refine ⟨w.1, ?_, Subtype.ext rfl⟩
    rw [mem_commonNeighborFinset, edgeBoolEquiv_adj, edgeBoolEquiv_adj]
    exact ⟨⟨w.2.1.symm, by simpa [pairEdge] using hwand.1⟩,
      ⟨w.2.2.symm, by simpa [pairEdge] using hwand.2⟩⟩

/-- In `G(n, p)`, whether `{u, v}` is an edge is independent of the common neighborhood
cardinality `commonNeighborCard G u v`. -/
theorem er_indepFun_adj_commonNeighborCard {n : ℕ} (p : unitInterval) {u v : Fin n}
    (huv : u ≠ v) :
    IndepFun (fun G : SimpleGraph (Fin n) ↦ @decide (G.Adj u v) (Classical.propDecidable _))
      (fun G ↦ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v)
      (erdosRenyiMeasure (Fin n) p) := by
  classical
  let e0 : NonDiagEdge n := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  let S : Set (NonDiagEdge n) := {e0}
  let T : Set (NonDiagEdge n) := Set.range (pairEdge u v)
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]; rintro e heS ⟨x, rfl⟩
    rw [Set.mem_singleton_iff] at heS; exact pairEdge_ne_base huv x heS
  have hind_dom :=
    indepFun_domRestrict_bernoulliProdMeasure (fun _ : NonDiagEdge n ↦ p) hdisj
  let g₁ : (S → Bool) → Bool := fun z ↦ z ⟨e0, Set.mem_singleton e0⟩
  let g₂ : (T → Bool) → ℕ := fun z ↦
    (Finset.univ.filter fun w : otherVertex u v ↦
      (z ⟨pairEdge u v (w, false), Set.mem_range_self _⟩ &&
        z ⟨pairEdge u v (w, true), Set.mem_range_self _⟩) = true).card
  have hind_ω :
      IndepFun (g₁ ∘ S.domRestrict) (g₂ ∘ T.domRestrict)
        (bernoulliHomMeasure (NonDiagEdge n) p) := by
    rw [bernoulliHomMeasure_def]
    exact hind_dom.comp (measurable_of_boolFun g₁) (measurable_of_boolFun g₂)
  have h1 :
      (fun G : SimpleGraph (Fin n) ↦ @decide (G.Adj u v) (Classical.propDecidable _)) ∘
        edgeBoolEquiv (Fin n) = g₁ ∘ S.domRestrict := by
    ext ω; simp only [Function.comp_apply, g₁, Set.domRestrict]
    by_cases h : ω e0 = true <;> simp [edgeBoolEquiv_adj, huv, e0, h]
  have h2 :
      (fun G : SimpleGraph (Fin n) ↦ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) ∘
        edgeBoolEquiv (Fin n) = g₂ ∘ T.domRestrict := by
    ext ω; simp only [Function.comp_apply, g₂, Set.domRestrict]
    rw [commonNeighborCard_edgeBoolEquiv (u := u) (v := v) ω]; congr 1
  have hm_eq : Measurable (edgeBoolEquiv (Fin n)) := measurable_of_boolFun _
  rw [erdosRenyiMeasure_def,
    indepFun_iff_map_prod_eq_prod_map_map (measurable_of_simpleGraph _).aemeasurable
      (measurable_of_simpleGraph _).aemeasurable,
    Measure.map_map (measurable_of_simpleGraph _) hm_eq,
    Measure.map_map (measurable_of_simpleGraph _) hm_eq,
    Measure.map_map (measurable_of_simpleGraph _) hm_eq]
  change (bernoulliHomMeasure (NonDiagEdge n) p).map
      (fun ω ↦ (((fun G : SimpleGraph (Fin n) ↦
          @decide (G.Adj u v) (Classical.propDecidable _)) ∘ edgeBoolEquiv (Fin n)) ω,
        ((fun G : SimpleGraph (Fin n) ↦
          @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) ∘
            edgeBoolEquiv (Fin n)) ω)) =
    ((bernoulliHomMeasure (NonDiagEdge n) p).map
        ((fun G : SimpleGraph (Fin n) ↦
          @decide (G.Adj u v) (Classical.propDecidable _)) ∘ edgeBoolEquiv (Fin n))).prod
      ((bernoulliHomMeasure (NonDiagEdge n) p).map
        ((fun G : SimpleGraph (Fin n) ↦
          @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) ∘ edgeBoolEquiv (Fin n)))
  rw [h1, h2]
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_of_boolFun _).aemeasurable
    (measurable_of_boolFun _).aemeasurable).mp hind_ω

/-- In `G(n, p)`, the number of common neighbors of any two distinct vertices `u ≠ v` has exact
law `Bin(n - 2, p^2)`. -/
theorem er_hasLaw_commonNeighborCard {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦
        @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v)
      (ProbabilityTheory.binomial (n - 2)
        ⟨(p : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [p.2.1, p.2.2]⟩⟩)
      (erdosRenyiMeasure (Fin n) p) := by
  classical
  let pSq : unitInterval := ⟨(p : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [p.2.1, p.2.2]⟩⟩
  refine ⟨(measurable_of_simpleGraph _).aemeasurable, ?_⟩
  have hm_eq : Measurable (edgeBoolEquiv (Fin n)) := measurable_of_boolFun _
  rw [erdosRenyiMeasure_def, Measure.map_map (measurable_of_simpleGraph _) hm_eq]
  let f₁ : (NonDiagEdge n → Bool) → (otherVertex u v × Bool → Bool) :=
    fun ω x ↦ ω (pairEdge u v x)
  let f₂ : (otherVertex u v × Bool → Bool) → (otherVertex u v → Bool) :=
    fun η w ↦ η (w, false) && η (w, true)
  let f₃ : (otherVertex u v → Bool) → Set (otherVertex u v) := fun τ ↦ {w | τ w = true}
  have hcomp :
      (fun G : SimpleGraph (Fin n) ↦
          @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) ∘ edgeBoolEquiv (Fin n) =
        Set.ncard ∘ f₃ ∘ f₂ ∘ f₁ := by
    ext ω
    simp only [Function.comp_apply, commonNeighborCard_edgeBoolEquiv, f₁, f₂, f₃]
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  change (bernoulliHomMeasure (NonDiagEdge n) p).map
      ((fun G : SimpleGraph (Fin n) ↦
          @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) ∘ edgeBoolEquiv (Fin n)) =
    ProbabilityTheory.binomial (n - 2) pSq
  rw [hcomp,
    ← Measure.map_map (measurable_of_finite _) (measurable_of_boolFun _),
    ← Measure.map_map (measurable_of_boolFun _) (measurable_of_boolFun _),
    ← Measure.map_map (measurable_of_boolFun _) (measurable_of_boolFun _),
    map_precomp_bernoulliHomMeasure (pairEdge_injective huv) p,
    map_and_bernoulliHomMeasure p,
    map_trueSet_bernoulliHomMeasure_eq_setBernoulli]
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [map_ncard_setBernoulli_real_singleton Set.finite_univ, binomial_real_singleton,
    Set.ncard_univ, Nat.card_eq_fintype_card, card_otherVertex huv]

/-- Under `G(n, p)`, the probability that `u ≠ v` are adjacent and have no common neighbors is
`p * (1 - p ^ 2) ^ (n - 2)`. -/
theorem er_prob_commonNeighborCard_zero {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          G.Adj u v ∧ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v = 0} =
      (p : ℝ) * (1 - (p : ℝ) ^ 2) ^ (n - 2) := by
  classical
  have hset :
      {G : SimpleGraph (Fin n) |
          G.Adj u v ∧ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v = 0} =
        ((fun G : SimpleGraph (Fin n) ↦
            @decide (G.Adj u v) (Classical.propDecidable _)) ⁻¹' {true}) ∩
          ((fun G : SimpleGraph (Fin n) ↦
            @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) ⁻¹' {0}) := by
    ext G; simp
  rw [hset, measureReal_inter_preimage_eq_mul_of_indepFun
    (er_indepFun_adj_commonNeighborCard p huv)
    (MeasurableSet.singleton true) (MeasurableSet.singleton 0)]
  have h1 :
      (erdosRenyiMeasure (Fin n) p).real
          ((fun G : SimpleGraph (Fin n) ↦
              @decide (G.Adj u v) (Classical.propDecidable _)) ⁻¹' {true}) = (p : ℝ) := by
    simpa [Set.preimage] using er_prob_adj p huv
  have h2 :
      (erdosRenyiMeasure (Fin n) p).real
          ((fun G : SimpleGraph (Fin n) ↦
              @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) ⁻¹' {0}) =
        (1 - (p : ℝ) ^ 2) ^ (n - 2) := by
    have hlaw := er_hasLaw_commonNeighborCard p huv
    rw [← map_measureReal_apply (measurable_of_simpleGraph _) (MeasurableSet.singleton 0),
      hlaw.map_eq, binomial_real_zero]
  rw [h1, h2]

/-- Under `G(n, p)`, the probability that `u ≠ v` are adjacent and share at least one common
neighbor is `p * (1 - (1 - p ^ 2) ^ (n - 2))`. -/
theorem er_prob_commonNeighborCard_pos {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          G.Adj u v ∧ 0 < @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v} =
      (p : ℝ) * (1 - (1 - (p : ℝ) ^ 2) ^ (n - 2)) := by
  classical
  have hunion :
      {G : SimpleGraph (Fin n) | G.Adj u v} =
        {G | G.Adj u v ∧ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v = 0} ∪
          {G | G.Adj u v ∧ 0 < @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos (@commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) with
        h0 | hpos
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, hpos⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj :
      Disjoint
        {G : SimpleGraph (Fin n) |
          G.Adj u v ∧ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v = 0}
        {G : SimpleGraph (Fin n) |
          G.Adj u v ∧ 0 < @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v} := by
    rw [Set.disjoint_left]; intro G h1 h2
    have hc0 := h1.2; have hcp := h2.2; omega
  have hadd :
      (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | G.Adj u v} =
        (erdosRenyiMeasure (Fin n) p).real
            {G | G.Adj u v ∧ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v = 0} +
          (erdosRenyiMeasure (Fin n) p).real
            {G | G.Adj u v ∧ 0 < @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v} := by
    rw [hunion, measureReal_union hdisj (measurableSet_simpleGraph _)]
  rw [er_prob_adj p huv, er_prob_commonNeighborCard_zero p huv] at hadd
  linarith

private lemma one_sub_pow_le_mul (p : unitInterval) (k : ℕ) :
    1 - (1 - (p : ℝ) ^ 2) ^ k ≤ (k : ℝ) * (p : ℝ) ^ 2 := by
  have hge : (-2 : ℝ) ≤ -((p : ℝ) ^ 2) := by nlinarith [p.2.1, p.2.2]
  have hbern := one_add_mul_le_pow hge k
  rw [show (1 : ℝ) + -((p : ℝ) ^ 2) = 1 - (p : ℝ) ^ 2 by ring] at hbern
  linarith

/-- Bernoulli-inequality upper bound on the probability that `u ≠ v` are adjacent and have a
nonempty common neighborhood in `G(n, p)`. -/
theorem er_prob_commonNeighborCard_pos_le {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          G.Adj u v ∧ 0 < @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v} ≤
      (p : ℝ) * ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  rw [er_prob_commonNeighborCard_pos p huv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_sub_pow_le_mul p (n - 2)) p.2.1

/-- Weakened `n * p ^ 2` form of `er_prob_commonNeighborCard_pos_le`. -/
theorem er_prob_commonNeighborCard_pos_le_mul_n {n : ℕ} (p : unitInterval) {u v : Fin n}
    (huv : u ≠ v) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          G.Adj u v ∧ 0 < @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v} ≤
      (p : ℝ) * ((n : ℝ) * (p : ℝ) ^ 2) := by
  have hle : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
  have h1 := er_prob_commonNeighborCard_pos_le p huv
  have h2 := mul_le_mul_of_nonneg_right hle (mul_nonneg p.2.1 (sq_nonneg (p : ℝ)))
  linarith

/-! ### Part 2: Edge-Conditional and Ratio-of-Expectations Monochrome Upper Bounds -/

/-- Joint upper bound on the event that `{u, v}` is an edge of `G ~ G(n, p)` and is monochrome
after one FSP round, sharpening the law-of-total-probability split via `Pr[M | N_{u∩v} = 0] = 1/2`
and `Pr[M | N_{u∩v} > 0] ≤ 1`. -/
theorem er_adj_and_monochrome_prob_le {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    (erFspMeasure n p).real
        {ω | ω.1.Adj u v ∧ ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} ≤
      (p : ℝ) * (1 / 2 + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 / 2) := by
  classical
  rw [erFspMeasure_real_eq_integral]
  let E0 : Set (SimpleGraph (Fin n)) :=
    {G | G.Adj u v ∧ @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v = 0}
  let Epos : Set (SimpleGraph (Fin n)) :=
    {G | G.Adj u v ∧ 0 < @commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v}
  have hpt : ∀ G : SimpleGraph (Fin n),
      (fspMeasure (Fin n)).real
          {ω₂ | G.Adj u v ∧ ω₂ ∈ @monochromeEvent (Fin n) _ G (Classical.decRel _) u v} ≤
        (1 / 2 : ℝ) * E0.indicator (1 : SimpleGraph (Fin n) → ℝ) G +
          Epos.indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
    intro G
    by_cases hadj : G.Adj u v
    · rcases Nat.eq_zero_or_pos (@commonNeighborCard (Fin n) _ _ G (Classical.decRel _) u v) with
        h0 | hpos
      · have hE0 : G ∈ E0 := ⟨hadj, h0⟩
        have hEpos : G ∉ Epos := fun h ↦ by have hp := h.2; omega
        have hset :
            {ω₂ | G.Adj u v ∧ ω₂ ∈ @monochromeEvent (Fin n) _ G (Classical.decRel _) u v} =
              @monochromeEvent (Fin n) _ G (Classical.decRel _) u v := by
          ext ω₂; simp [hadj]
        rw [hset, @monochrome_prob_eq_half_of_commonNeighborCard_zero (Fin n) _ _ G
          (Classical.decRel _) _ _ hadj h0]
        simp [Set.indicator_of_mem hE0, Set.indicator_of_notMem hEpos]
      · have hE0 : G ∉ E0 := fun h ↦ by have hz := h.2; omega
        have hEpos : G ∈ Epos := ⟨hadj, hpos⟩
        simp only [Set.indicator_of_notMem hE0, Set.indicator_of_mem hEpos, mul_zero, zero_add]
        exact measureReal_le_one
    · have hE0 : G ∉ E0 := fun h ↦ hadj h.1
      have hEpos : G ∉ Epos := fun h ↦ hadj h.1
      have hset :
          {ω₂ | G.Adj u v ∧ ω₂ ∈ @monochromeEvent (Fin n) _ G (Classical.decRel _) u v} = ∅ := by
        ext ω₂; simp [hadj]
      rw [hset]; simp [Set.indicator_of_notMem hE0, Set.indicator_of_notMem hEpos]
  have hint := integral_mono (integrable_of_er p _) (integrable_of_er p _) hpt
  rw [integral_add (integrable_of_er p _) (integrable_of_er p _), integral_const_mul,
    integral_indicator_one (measurableSet_simpleGraph E0),
    integral_indicator_one (measurableSet_simpleGraph Epos),
    er_prob_commonNeighborCard_zero p huv, er_prob_commonNeighborCard_pos p huv] at hint
  have hbern := one_sub_pow_le_mul p (n - 2)
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hEq :
      (∫ G, (fspMeasure (Fin n)).real
          {ω₂ | (G, ω₂) ∈ {ω : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) |
            ω.1.Adj u v ∧ ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v}}
          ∂(erdosRenyiMeasure (Fin n) p)) =
        ∫ G, (fspMeasure (Fin n)).real
          {ω₂ | G.Adj u v ∧ ω₂ ∈ @monochromeEvent (Fin n) _ G (Classical.decRel _) u v}
          ∂(erdosRenyiMeasure (Fin n) p) := rfl
  rw [hEq]; nlinarith

/-- Paper-form weakened upper bound `p * (1 / 2 + n * p ^ 2)` on the joint edge-and-monochrome
probability. -/
theorem er_adj_and_monochrome_prob_le_paper {n : ℕ} (p : unitInterval) {u v : Fin n}
    (huv : u ≠ v) :
    (erFspMeasure n p).real
        {ω | ω.1.Adj u v ∧ ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} ≤
      (p : ℝ) * (1 / 2 + (n : ℝ) * (p : ℝ) ^ 2) := by
  have hle : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
  have h1 := er_adj_and_monochrome_prob_le p huv
  have hp2 : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
  have h2 : 1 / 2 + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 / 2 ≤ 1 / 2 + (n : ℝ) * (p : ℝ) ^ 2 := by
    nlinarith
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 p.2.1)

private lemma erFspMeasure_real_adj {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    (erFspMeasure n p).real {ω | ω.1.Adj u v} = (p : ℝ) := by
  have hset :
      {ω : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) | ω.1.Adj u v} =
        {G : SimpleGraph (Fin n) | G.Adj u v} ×ˢ Set.univ := by
    ext ω; simp
  rw [hset, erFspMeasure_def, Measure.real, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.real, er_prob_adj p huv]

/-- Edge-conditional monochrome probability upper bound: for `p > 0` and `u ≠ v`,
`Pr[M | {u, v} ∈ E(G)] ≤ 1 / 2 + (n - 2) * p ^ 2 / 2`. -/
theorem er_edge_monochrome_cond_prob_le {n : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    {u v : Fin n} (huv : u ≠ v) :
    ((erFspMeasure n p)[|{ω | ω.1.Adj u v}]).real
        {ω | ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} ≤
      1 / 2 + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 / 2 := by
  have hcond :
      ((erFspMeasure n p)[|{ω | ω.1.Adj u v}]).real
          {ω | ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} =
        ((erFspMeasure n p).real {ω | ω.1.Adj u v})⁻¹ *
          (erFspMeasure n p).real
            {ω | ω.1.Adj u v ∧
              ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} := by
    rw [Measure.real, ProbabilityTheory.cond_apply (measurableSet_erFsp _), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← Measure.real, ← Measure.real]
    rfl
  rw [hcond, erFspMeasure_real_adj p huv]
  have hmul := mul_le_mul_of_nonneg_left (er_adj_and_monochrome_prob_le p huv)
    (inv_nonneg.mpr (le_of_lt hp))
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hp), one_mul] at hmul

/-- Paper-form weakened edge-conditional bound `Pr[M | {u, v} ∈ E(G)] ≤ 1 / 2 + n * p ^ 2`. -/
theorem er_edge_monochrome_cond_prob_le_paper {n : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    {u v : Fin n} (huv : u ≠ v) :
    ((erFspMeasure n p)[|{ω | ω.1.Adj u v}]).real
        {ω | ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} ≤
      1 / 2 + (n : ℝ) * (p : ℝ) ^ 2 := by
  have hle : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
  have h1 := er_edge_monochrome_cond_prob_le hp huv
  have hp2 : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
  nlinarith

private lemma edgeFinset_card_eq_sum_nonDiagEdge {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) =
      ∑ e : NonDiagEdge n,
        {H : SimpleGraph (Fin n) | e.1 ∈ H.edgeSet}.indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
  let _ := decAdj G
  let _ := fintypeEdges G
  have hcard :
      G.edgeFinset.card =
        (Finset.univ.filter fun e : NonDiagEdge n ↦ e.1 ∈ G.edgeSet).card := by
    refine Finset.card_bij (fun e he ↦ ⟨e, G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)⟩)
      (fun e he ↦ by simpa using G.mem_edgeFinset.mp he)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨e.1, G.mem_edgeFinset.mpr he, Subtype.ext rfl⟩)
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : e.1 ∈ G.edgeSet <;> simp [Set.indicator, h]

private lemma er_expected_edgeFinset_card_graph (n : ℕ) (p : unitInterval) :
    ∫ G, ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ)
        ∂(erdosRenyiMeasure (Fin n) p) =
      (n.choose 2 : ℝ) * (p : ℝ) := by
  have hfun :
      (fun G : SimpleGraph (Fin n) ↦
          ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ)) =
        fun G ↦ ∑ e : NonDiagEdge n,
          {H : SimpleGraph (Fin n) | e.1 ∈ H.edgeSet}.indicator
            (1 : SimpleGraph (Fin n) → ℝ) G :=
    funext edgeFinset_card_eq_sum_nonDiagEdge
  rw [hfun, integral_finset_sum' _ fun _ _ ↦ integrable_of_er p _]
  simp_rw [integral_indicator_one (measurableSet_simpleGraph _), er_prob_edge_mem p]
  rw [Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul]

/-- The expected number of edges of `G ~ G(n, p)` under the joint measure `erFspMeasure n p` is
`n.choose 2 * p`. -/
theorem er_expected_edgeFinset_card (n : ℕ) (p : unitInterval) :
    ∫ ω, ((@SimpleGraph.edgeFinset (Fin n) ω.1
        (@SimpleGraph.fintypeEdgeSet (Fin n) ω.1 _ (Classical.decRel _))).card : ℝ)
        ∂(erFspMeasure n p) =
      (n.choose 2 : ℝ) * (p : ℝ) := by
  rw [erFspMeasure_def, integral_prod _ (integrable_of_erFsp_prod p _)]
  have hinner :
      (∫ G, (∫ _ω₂, ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ)
          ∂(fspMeasure (Fin n))) ∂(erdosRenyiMeasure (Fin n) p)) =
        ∫ G, ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ)
          ∂(erdosRenyiMeasure (Fin n) p) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    dsimp only; rw [integral_const, probReal_univ, one_smul]
  have hbeta :
      (∫ x, (∫ y, ((@SimpleGraph.edgeFinset (Fin n) (x, y).1 (fintypeEdges (x, y).1)).card : ℝ)
          ∂(fspMeasure (Fin n))) ∂(erdosRenyiMeasure (Fin n) p)) =
        ∫ G, (∫ _ω₂, ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ)
          ∂(fspMeasure (Fin n))) ∂(erdosRenyiMeasure (Fin n) p) := rfl
  rw [hbeta, hinner]
  exact er_expected_edgeFinset_card_graph n p

private noncomputable def edgeMonoPred {n : ℕ} (G : SimpleGraph (Fin n))
    (ω₂ : (Fin n → Bool) × (Fin n → Bool)) (e : Sym2 (Fin n)) : Bool :=
  Sym2.lift ⟨fun u v ↦
      decide (@fspStep (Fin n) _ G (decAdj G) ω₂.1 ω₂.2 u =
        @fspStep (Fin n) _ G (decAdj G) ω₂.1 ω₂.2 v),
    fun u v ↦ by simp [eq_comm]⟩ e

private lemma monochromeEdgeCount_eq_sum_nonDiagEdge {n : ℕ} (G : SimpleGraph (Fin n))
    (ω₂ : (Fin n → Bool) × (Fin n → Bool)) :
    (@monochromeEdgeCount (Fin n) _ G (decAdj G) ω₂ : ℝ) =
      ∑ e : NonDiagEdge n,
        {ω : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) |
          e.1 ∈ ω.1.edgeSet ∧ edgeMonoPred ω.1 ω.2 e.1 = true}.indicator
          (1 : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) → ℝ) (G, ω₂) := by
  let _ := decAdj G
  rw [monochromeEdgeCount_def]
  have hcard :
      (G.edgeFinset.filter fun e ↦ edgeMonoPred G ω₂ e = true).card =
        (Finset.univ.filter fun e : NonDiagEdge n ↦
          e.1 ∈ G.edgeSet ∧ edgeMonoPred G ω₂ e.1 = true).card := by
    refine Finset.card_bij
      (fun e he ↦
        ⟨e, G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)⟩)
      (fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heG, hm⟩
        simp [G.mem_edgeFinset.mp heG, hm])
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨e.1, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he.1, he.2⟩, Subtype.ext rfl⟩)
  change ((G.edgeFinset.filter fun e ↦ edgeMonoPred G ω₂ e = true).card : ℝ) = _
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : e.1 ∈ G.edgeSet ∧ edgeMonoPred G ω₂ e.1 = true <;> simp [Set.indicator, h]

/-- Ratio-of-expectations upper bound: for `2 ≤ n` and `p > 0`,
`E[#M] / E[#E] ≤ 1 / 2 + (n - 2) * p ^ 2 / 2`. -/
theorem er_expected_monochrome_div_expected_edges_le {n : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    (∫ ω, (@monochromeEdgeCount (Fin n) _ ω.1 (Classical.decRel _) ω.2 : ℝ)
        ∂(erFspMeasure n p)) /
        (∫ ω, ((@SimpleGraph.edgeFinset (Fin n) ω.1
            (@SimpleGraph.fintypeEdgeSet (Fin n) ω.1 _ (Classical.decRel _))).card : ℝ)
          ∂(erFspMeasure n p)) ≤
      1 / 2 + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 / 2 := by
  have hnum :
      ∫ ω, (@monochromeEdgeCount (Fin n) _ ω.1 (Classical.decRel _) ω.2 : ℝ)
          ∂(erFspMeasure n p) ≤
        (n.choose 2 : ℝ) * ((p : ℝ) * (1 / 2 + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 / 2)) := by
    have hfun :
        (fun ω : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) ↦
          (@monochromeEdgeCount (Fin n) _ ω.1 (Classical.decRel _) ω.2 : ℝ)) =
          fun ω ↦ ∑ e : NonDiagEdge n,
            {x : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) |
              e.1 ∈ x.1.edgeSet ∧ edgeMonoPred x.1 x.2 e.1 = true}.indicator
              (1 : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) → ℝ) ω :=
      funext fun ω ↦ monochromeEdgeCount_eq_sum_nonDiagEdge ω.1 ω.2
    rw [hfun, integral_finset_sum' _ fun _ _ ↦ integrable_of_erFsp p _]
    simp_rw [integral_indicator_one (measurableSet_erFsp _)]
    calc
      ∑ e : NonDiagEdge n,
          (erFspMeasure n p).real {x | e.1 ∈ x.1.edgeSet ∧ edgeMonoPred x.1 x.2 e.1 = true}
        ≤ ∑ _e : NonDiagEdge n,
            (p : ℝ) * (1 / 2 + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 / 2) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
            have hset :
                {x : SimpleGraph (Fin n) × ((Fin n → Bool) × (Fin n → Bool)) |
                  s(u, v) ∈ x.1.edgeSet ∧ edgeMonoPred x.1 x.2 s(u, v) = true} =
                  {x | x.1.Adj u v ∧
                    x.2 ∈ @monochromeEvent (Fin n) _ x.1 (Classical.decRel _) u v} := by
              ext x; simp [edgeMonoPred, mem_monochromeEvent_iff]
            rw [hset]; exact er_adj_and_monochrome_prob_le p huv
      _ = (n.choose 2 : ℝ) * ((p : ℝ) * (1 / 2 + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul]
  rw [er_expected_edgeFinset_card]
  have hden_pos : 0 < (n.choose 2 : ℝ) * (p : ℝ) :=
    mul_pos (by exact_mod_cast Nat.choose_pos hn) hp
  rw [div_le_iff₀ hden_pos]; linarith

/-! ### Part 3: Deterministic FSP Fiber Bound and Literal Expected Fraction Bound -/

private noncomputable def edgeCommonNeighborCard {n : ℕ} (G : SimpleGraph (Fin n))
    (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun u v ↦ @commonNeighborCard (Fin n) _ _ G (decAdj G) u v,
    fun u v ↦ @commonNeighborCard_comm (Fin n) _ _ G (decAdj G) u v⟩ e

private noncomputable def triangleEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).filter
    fun e ↦ 0 < edgeCommonNeighborCard G e).card

/-- Deterministic FSP fiber upper bound on the expected fraction of monochrome edges for any fixed
finite graph `G`: edges with no common neighbors contribute `1 / 2`, while edges in at least one
triangle contribute at most `1`. -/
theorem fsp_integral_monochromeEdgeFraction_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∫ ω₂, monochromeEdgeFraction G ω₂ ∂(fspMeasure (Fin n)) ≤
      1 / 2 +
        ((G.edgeFinset.filter fun e ↦
            0 < Sym2.lift ⟨fun u v ↦ commonNeighborCard G u v,
              fun u v ↦ commonNeighborCard_comm G u v⟩ e).card : ℝ) /
          (2 * (G.edgeFinset.card : ℝ)) := by
  by_cases hE : G.edgeFinset.card = 0
  · have hzero : ∀ ω₂, monochromeEdgeFraction G ω₂ = 0 := fun ω₂ ↦ by
      rw [monochromeEdgeFraction_def, hE, Nat.cast_zero, div_zero]
    simp_rw [hzero]; rw [integral_zero]
    have hnn :
        0 ≤ ((G.edgeFinset.filter fun e ↦
            0 < Sym2.lift ⟨fun u v ↦ commonNeighborCard G u v,
              fun u v ↦ commonNeighborCard_comm G u v⟩ e).card : ℝ) /
          (2 * (G.edgeFinset.card : ℝ)) := by positivity
    linarith
  · have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hE
    let cEdge : Sym2 (Fin n) → ℕ :=
      Sym2.lift ⟨fun u v ↦ commonNeighborCard G u v, fun u v ↦ commonNeighborCard_comm G u v⟩
    let mPred : ((Fin n → Bool) × (Fin n → Bool)) → Sym2 (Fin n) → Bool := fun ω₂ e ↦
      Sym2.lift ⟨fun u v ↦ decide (fspStep G ω₂.1 ω₂.2 u = fspStep G ω₂.1 ω₂.2 v),
        fun u v ↦ by simp [eq_comm]⟩ e
    have hcount :
        ∫ ω₂, (monochromeEdgeCount G ω₂ : ℝ) ∂(fspMeasure (Fin n)) ≤
          (G.edgeFinset.card : ℝ) * (1 / 2) +
            ((G.edgeFinset.filter fun e ↦ 0 < cEdge e).card : ℝ) * (1 / 2) := by
      have hfun :
          (fun ω₂ ↦ (monochromeEdgeCount G ω₂ : ℝ)) =
            fun ω₂ ↦ ∑ e ∈ G.edgeFinset,
              {x : (Fin n → Bool) × (Fin n → Bool) | mPred x e = true}.indicator
                (1 : ((Fin n → Bool) × (Fin n → Bool)) → ℝ) ω₂ := by
        ext ω₂
        rw [monochromeEdgeCount_def]
        change ((G.edgeFinset.filter fun e ↦ mPred ω₂ e = true).card : ℝ) = _
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases h : mPred ω₂ e = true <;> simp [Set.indicator, h]
      rw [hfun, integral_finset_sum' _ fun _ _ ↦ integrable_of_fsp _]
      have hterm : ∀ e ∈ G.edgeFinset,
          ∫ ω₂, {x | mPred x e = true}.indicator
              (1 : ((Fin n → Bool) × (Fin n → Bool)) → ℝ) ω₂ ∂(fspMeasure (Fin n)) ≤
            (1 / 2 : ℝ) + if 0 < cEdge e then (1 / 2 : ℝ) else 0 := by
        intro e he
        rw [integral_indicator_one (measurableSet_fsp _)]
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          have hset :
              {x : (Fin n → Bool) × (Fin n → Bool) | mPred x s(u, v) = true} =
                monochromeEvent G u v := by ext x; simp [mPred, mem_monochromeEvent_iff]
          rw [hset]
          by_cases hpos : 0 < cEdge s(u, v)
          · simp only [hpos, ↓reduceIte]
            have hle : (fspMeasure (Fin n)).real (monochromeEvent G u v) ≤ 1 := measureReal_le_one
            linarith
          · have h0 : commonNeighborCard G u v = 0 := by
              simpa [cEdge] using Nat.eq_zero_of_not_pos hpos
            rw [monochrome_prob_eq_half_of_commonNeighborCard_zero G huv h0]; simp [hpos]
      calc
        ∑ e ∈ G.edgeFinset,
            ∫ ω₂, {x | mPred x e = true}.indicator
              (1 : ((Fin n → Bool) × (Fin n → Bool)) → ℝ) ω₂ ∂(fspMeasure (Fin n))
          ≤ ∑ e ∈ G.edgeFinset,
              ((1 / 2 : ℝ) + if 0 < cEdge e then (1 / 2 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = (G.edgeFinset.card : ℝ) * (1 / 2) +
              ((G.edgeFinset.filter fun e ↦ 0 < cEdge e).card : ℝ) * (1 / 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp
    have hfrac :
        ∫ ω₂, monochromeEdgeFraction G ω₂ ∂(fspMeasure (Fin n)) =
          (∫ ω₂, (monochromeEdgeCount G ω₂ : ℝ) ∂(fspMeasure (Fin n))) /
            (G.edgeFinset.card : ℝ) := by
      simp_rw [monochromeEdgeFraction_def]; exact integral_div (G.edgeFinset.card : ℝ) _
    rw [hfrac]
    change (∫ ω₂, (monochromeEdgeCount G ω₂ : ℝ) ∂(fspMeasure (Fin n))) /
        (G.edgeFinset.card : ℝ) ≤
      1 / 2 + ((G.edgeFinset.filter fun e ↦ 0 < cEdge e).card : ℝ) / (2 * (G.edgeFinset.card : ℝ))
    rw [div_le_iff₀ hEpos]
    have hmul :
        (1 / 2 + ((G.edgeFinset.filter fun e ↦ 0 < cEdge e).card : ℝ) /
            (2 * (G.edgeFinset.card : ℝ))) * (G.edgeFinset.card : ℝ) =
          (G.edgeFinset.card : ℝ) * (1 / 2) +
            ((G.edgeFinset.filter fun e ↦ 0 < cEdge e).card : ℝ) * (1 / 2) := by
      field_simp [ne_of_gt hEpos]
    linarith

private lemma fsp_integral_monochromeEdgeFraction_le_triangle {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∫ ω₂, @monochromeEdgeFraction (Fin n) _ G (decAdj G) ω₂ ∂(fspMeasure (Fin n)) ≤
      1 / 2 + (triangleEdgeCount G : ℝ) /
        (2 * ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ)) := by
  let _ := decAdj G
  convert fsp_integral_monochromeEdgeFraction_le G using 2
  simp only [triangleEdgeCount, edgeCommonNeighborCard]
  congr 1

private lemma er_prob_triangleEdgeCount_pos_le {n : ℕ} (p : unitInterval) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | 0 < triangleEdgeCount G} ≤
      (n.choose 3 : ℝ) * (p : ℝ) ^ 3 := by
  have hsub :
      {G : SimpleGraph (Fin n) | 0 < triangleEdgeCount G} ⊆
        ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
          {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} := by
    intro G hG
    let _ := decAdj G
    rw [Set.mem_ofPred_eq, triangleEdgeCount, Finset.card_pos] at hG
    rcases hG with ⟨e, he⟩
    rcases Finset.mem_filter.mp he with ⟨heG, hpos⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp heG
      have hpos' : 0 < commonNeighborCard G u v := by simpa [edgeCommonNeighborCard] using hpos
      rw [commonNeighborCard_def, Finset.card_pos] at hpos'
      rcases hpos' with ⟨w, hw⟩; rw [mem_commonNeighborFinset] at hw
      let S : Finset (Fin n) := {u, v, w}
      have hScard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv.ne, hw.1.ne]),
          Finset.card_insert_of_notMem (by simp [hw.2.ne]), Finset.card_singleton]
      have hSclique : G.IsClique (S : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact huv
        · exact hw.1
        · exact huv.symm
        · exact absurd rfl hxy
        · exact hw.2
        · exact hw.1.symm
        · exact hw.2.symm
        · exact absurd rfl hxy
      exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) hSclique
  calc
    (erdosRenyiMeasure (Fin n) p).real {G | 0 < triangleEdgeCount G}
      ≤ (erdosRenyiMeasure (Fin n) p).real
          (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
          (erdosRenyiMeasure (Fin n) p).real {G | G.IsClique (S : Set (Fin n))} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, (p : ℝ) ^ 3 := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [erdosRenyiMeasure_real_isClique, (Finset.mem_powersetCard.mp hS).2]; norm_num
    _ = (n.choose 3 : ℝ) * (p : ℝ) ^ 3 := by simp [Finset.card_powersetCard]

private lemma er_expected_monochromeEdgeFraction_small_p {n : ℕ} (p : unitInterval) :
    ∫ ω, @monochromeEdgeFraction (Fin n) _ ω.1 (decAdj ω.1) ω.2 ∂(erFspMeasure n p) ≤
      1 / 2 + (n : ℝ) ^ 3 * (p : ℝ) ^ 3 / 2 := by
  rw [erFspMeasure_def, integral_prod _ (integrable_of_erFsp_prod p _)]
  dsimp only
  have hpt : ∀ G : SimpleGraph (Fin n),
      (∫ ω₂, @monochromeEdgeFraction (Fin n) _ G (decAdj G) ω₂ ∂(fspMeasure (Fin n))) ≤
        1 / 2 + (1 / 2 : ℝ) * {H : SimpleGraph (Fin n) | 0 < triangleEdgeCount H}.indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
    intro G
    let _ := decAdj G
    by_cases htri : 0 < triangleEdgeCount G
    · rw [Set.indicator_of_mem htri, Pi.one_apply, mul_one]
      have hle : ∫ ω₂, monochromeEdgeFraction G ω₂ ∂(fspMeasure (Fin n)) ≤ 1 := by
        calc
          ∫ ω₂, monochromeEdgeFraction G ω₂ ∂(fspMeasure (Fin n))
            ≤ ∫ _ω₂, (1 : ℝ) ∂(fspMeasure (Fin n)) :=
              integral_mono (integrable_of_fsp _) (integrable_of_fsp _)
                (monochromeEdgeFraction_le_one G)
          _ = 1 := by simp
      linarith
    · rw [Set.indicator_of_notMem htri]
      have h0 : triangleEdgeCount G = 0 := Nat.eq_zero_of_not_pos htri
      have hfib := fsp_integral_monochromeEdgeFraction_le_triangle G
      rw [h0] at hfib; simpa using hfib
  have hint := integral_mono (integrable_of_er p _) (integrable_of_er p _) hpt
  rw [integral_add (integrable_of_er p _) (integrable_of_er p _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_indicator_one (measurableSet_simpleGraph _)] at hint
  have hch : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hnat : n.choose 3 ≤ n ^ 3 := by
      have h1 : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
        have := Nat.descFactorial_eq_factorial_mul_choose n 3
        simp [Nat.descFactorial_succ, Nat.factorial] at this; linarith
      have h2 : n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
      have h3 : n ^ 3 = n * n * n := by ring
      omega
    exact_mod_cast hnat
  have htri := er_prob_triangleEdgeCount_pos_le (n := n) p
  have hp3 : 0 ≤ (p : ℝ) ^ 3 := pow_nonneg p.2.1 3
  nlinarith

private lemma er_edgeCount_second_central_moment (n : ℕ) (p : unitInterval) :
    ∫ G, (((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) -
        (n.choose 2 : ℝ) * (p : ℝ)) ^ 2 ∂(erdosRenyiMeasure (Fin n) p) =
      (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let I : NonDiagEdge n → SimpleGraph (Fin n) → ℝ := fun e G ↦
    {H : SimpleGraph (Fin n) | e.1 ∈ H.edgeSet}.indicator (1 : SimpleGraph (Fin n) → ℝ) G
  have hdiff : ∀ G : SimpleGraph (Fin n),
      ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) -
          (n.choose 2 : ℝ) * (p : ℝ) =
        ∑ e : NonDiagEdge n, (I e G - (p : ℝ)) := by
    intro G
    rw [edgeFinset_card_eq_sum_nonDiagEdge G, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul]
  have hsq : ∀ G : SimpleGraph (Fin n),
      (((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) -
          (n.choose 2 : ℝ) * (p : ℝ)) ^ 2 =
        ∑ e₁ : NonDiagEdge n, ∑ e₂ : NonDiagEdge n, (I e₁ G - (p : ℝ)) * (I e₂ G - (p : ℝ)) := by
    intro G; rw [hdiff G, sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finset_sum' _ fun _ _ ↦ integrable_of_er p _]
  have hinner : ∀ e₁ : NonDiagEdge n,
      ∫ G, (∑ e₂ : NonDiagEdge n, (I e₁ G - (p : ℝ)) * (I e₂ G - (p : ℝ)))
          ∂(erdosRenyiMeasure (Fin n) p) =
        (p : ℝ) * (1 - (p : ℝ)) := by
    intro e₁
    rw [integral_finset_sum' _ fun _ _ ↦ integrable_of_er p _, Finset.sum_eq_single e₁]
    · have hdiag : ∀ G : SimpleGraph (Fin n),
          (I e₁ G - (p : ℝ)) * (I e₁ G - (p : ℝ)) =
            (1 - 2 * (p : ℝ)) * I e₁ G + (p : ℝ) ^ 2 := by
        intro G; by_cases h : e₁.1 ∈ G.edgeSet <;> simp [I, Set.indicator, h] <;> ring
      simp_rw [hdiag]
      rw [integral_add (integrable_of_er p _) (integrable_of_er p _), integral_const_mul,
        integral_indicator_one (measurableSet_simpleGraph _), er_prob_edge_mem p e₁,
        integral_const, probReal_univ, one_smul]
      ring
    · intro e₂ _ hne
      have hoff : ∀ G : SimpleGraph (Fin n),
          (I e₁ G - (p : ℝ)) * (I e₂ G - (p : ℝ)) =
            {H : SimpleGraph (Fin n) | e₁.1 ∈ H.edgeSet ∧ e₂.1 ∈ H.edgeSet}.indicator
              (1 : SimpleGraph (Fin n) → ℝ) G - (p : ℝ) * I e₁ G - (p : ℝ) * I e₂ G +
              (p : ℝ) ^ 2 := by
        intro G
        by_cases h1 : e₁.1 ∈ G.edgeSet <;> by_cases h2 : e₂.1 ∈ G.edgeSet <;>
          simp [I, Set.indicator, h1, h2] <;> ring
      simp_rw [hoff]
      rw [integral_add (integrable_of_er p _) (integrable_of_er p _),
        integral_sub (integrable_of_er p _) (integrable_of_er p _),
        integral_sub (integrable_of_er p _) (integrable_of_er p _),
        integral_const_mul, integral_const_mul,
        integral_indicator_one (measurableSet_simpleGraph _),
        integral_indicator_one (measurableSet_simpleGraph _),
        integral_indicator_one (measurableSet_simpleGraph _),
        er_prob_two_edges_mem p hne.symm, er_prob_edge_mem p e₁, er_prob_edge_mem p e₂,
        integral_const, probReal_univ, one_smul]
      ring
    · intro h; exact absurd (Finset.mem_univ e₁) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul, ← mul_assoc]

private lemma er_prob_edgeFinset_card_le_half_mean {n : ℕ} {p : unitInterval}
    (hμ : 0 < (n.choose 2 : ℝ) * (p : ℝ)) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) ≤
            (n.choose 2 : ℝ) * (p : ℝ) / 2} ≤
      4 / ((n.choose 2 : ℝ) * (p : ℝ)) := by
  set μ : ℝ := (n.choose 2 : ℝ) * (p : ℝ)
  let A : Set (SimpleGraph (Fin n)) :=
    {G | ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) ≤ μ / 2}
  have hpt : ∀ G : SimpleGraph (Fin n),
      (μ / 2) ^ 2 * A.indicator (1 : SimpleGraph (Fin n) → ℝ) G ≤
        (((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) - μ) ^ 2 := by
    intro G
    by_cases hG : G ∈ A
    · rw [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
      have hle :
          ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) ≤ μ / 2 := hG
      nlinarith
    · rw [Set.indicator_of_notMem hG, mul_zero]; exact sq_nonneg _
  have hint := integral_mono (integrable_of_er p _) (integrable_of_er p _) hpt
  rw [integral_const_mul, integral_indicator_one (measurableSet_simpleGraph A),
    er_edgeCount_second_central_moment n p] at hint
  have hle_μ : μ * (1 - (p : ℝ)) ≤ μ := by nlinarith [p.2.1]
  rw [le_div_iff₀ hμ]; nlinarith

private lemma er_expected_triangleEdgeCount_le {n : ℕ} (p : unitInterval) :
    ∫ G, (triangleEdgeCount G : ℝ) ∂(erdosRenyiMeasure (Fin n) p) ≤
      (n.choose 2 : ℝ) * (p : ℝ) * (((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
  have hfun : ∀ G : SimpleGraph (Fin n),
      (triangleEdgeCount G : ℝ) =
        ∑ e : NonDiagEdge n,
          {H : SimpleGraph (Fin n) | e.1 ∈ H.edgeSet ∧ 0 < edgeCommonNeighborCard H e.1}.indicator
            (1 : SimpleGraph (Fin n) → ℝ) G := by
    intro G
    let _ := decAdj G
    have hcard :
        triangleEdgeCount G =
          (Finset.univ.filter fun e : NonDiagEdge n ↦
            e.1 ∈ G.edgeSet ∧ 0 < edgeCommonNeighborCard G e.1).card := by
      rw [triangleEdgeCount]
      refine Finset.card_bij
        (fun e he ↦ ⟨e, G.not_isDiag_of_mem_edgeSet
          (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)⟩)
        (fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨heG, hpos⟩; simp [G.mem_edgeFinset.mp heG, hpos])
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun e he ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨e.1, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he.1, he.2⟩, Subtype.ext rfl⟩)
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : e.1 ∈ G.edgeSet ∧ 0 < edgeCommonNeighborCard G e.1 <;> simp [Set.indicator, h]
  simp_rw [hfun]
  rw [integral_finset_sum' _ fun _ _ ↦ integrable_of_er p _]
  simp_rw [integral_indicator_one (measurableSet_simpleGraph _)]
  calc
    ∑ e : NonDiagEdge n,
        (erdosRenyiMeasure (Fin n) p).real
          {H | e.1 ∈ H.edgeSet ∧ 0 < edgeCommonNeighborCard H e.1}
      ≤ ∑ _e : NonDiagEdge n, (p : ℝ) * ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
          have hset :
              {H : SimpleGraph (Fin n) |
                  s(u, v) ∈ H.edgeSet ∧ 0 < edgeCommonNeighborCard H s(u, v)} =
                {H | H.Adj u v ∧
                  0 < @commonNeighborCard (Fin n) _ _ H (Classical.decRel _) u v} := by
            ext H; simp [edgeCommonNeighborCard]
          rw [hset]; exact er_prob_commonNeighborCard_pos_le p huv
    _ = (n.choose 2 : ℝ) * (p : ℝ) * (((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul]; ring

private lemma er_expected_monochromeEdgeFraction_large_p {n : ℕ} {p : unitInterval}
    (hμ : 0 < (n.choose 2 : ℝ) * (p : ℝ)) :
    ∫ ω, @monochromeEdgeFraction (Fin n) _ ω.1 (decAdj ω.1) ω.2 ∂(erFspMeasure n p) ≤
      1 / 2 + 2 / ((n.choose 2 : ℝ) * (p : ℝ)) + ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  set μ : ℝ := (n.choose 2 : ℝ) * (p : ℝ)
  let A : Set (SimpleGraph (Fin n)) :=
    {G | ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) ≤ μ / 2}
  rw [erFspMeasure_def, integral_prod _ (integrable_of_erFsp_prod p _)]
  dsimp only
  have hpt : ∀ G : SimpleGraph (Fin n),
      (∫ ω₂, @monochromeEdgeFraction (Fin n) _ G (decAdj G) ω₂ ∂(fspMeasure (Fin n))) ≤
        1 / 2 + (1 / 2 : ℝ) * A.indicator (1 : SimpleGraph (Fin n) → ℝ) G +
          (triangleEdgeCount G : ℝ) / μ := by
    intro G
    let _ := decAdj G
    by_cases hG : G ∈ A
    · rw [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
      have hle : ∫ ω₂, monochromeEdgeFraction G ω₂ ∂(fspMeasure (Fin n)) ≤ 1 := by
        calc
          ∫ ω₂, monochromeEdgeFraction G ω₂ ∂(fspMeasure (Fin n))
            ≤ ∫ _ω₂, (1 : ℝ) ∂(fspMeasure (Fin n)) :=
              integral_mono (integrable_of_fsp _) (integrable_of_fsp _)
                (monochromeEdgeFraction_le_one G)
          _ = 1 := by simp
      have hnn : 0 ≤ (triangleEdgeCount G : ℝ) / μ := by positivity
      linarith
    · rw [Set.indicator_of_notMem hG, mul_zero, add_zero]
      have hgt :
          μ / 2 < ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) :=
        lt_of_not_ge hG
      have hden : μ ≤ 2 * ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ) := by
        linarith
      have hfib := fsp_integral_monochromeEdgeFraction_le_triangle G
      have hdiv :
          (triangleEdgeCount G : ℝ) /
              (2 * ((@SimpleGraph.edgeFinset (Fin n) G (fintypeEdges G)).card : ℝ)) ≤
            (triangleEdgeCount G : ℝ) / μ :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hμ hden
      linarith
  have hint := integral_mono (integrable_of_er p _) (integrable_of_er p _) hpt
  rw [integral_add (integrable_of_er p _) (integrable_of_er p _),
    integral_add (integrable_of_er p _) (integrable_of_er p _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_one (measurableSet_simpleGraph A), integral_div] at hint
  have hA : (erdosRenyiMeasure (Fin n) p).real A ≤ 4 / μ :=
    er_prob_edgeFinset_card_le_half_mean (n := n) (p := p) hμ
  have hA_half : (1 / 2 : ℝ) * (erdosRenyiMeasure (Fin n) p).real A ≤ 2 / μ := by
    calc
      (1 / 2 : ℝ) * (erdosRenyiMeasure (Fin n) p).real A ≤ (1 / 2 : ℝ) * (4 / μ) := by linarith
      _ = 2 / μ := by ring
  have htri := er_expected_triangleEdgeCount_le (n := n) p
  have htri_div :
      (∫ G, (triangleEdgeCount G : ℝ) ∂(erdosRenyiMeasure (Fin n) p)) / μ ≤
        ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
    rw [div_le_iff₀ hμ]; linarith
  linarith

/-- Unconditional quantitative upper bound on the expected fraction of monochrome edges in
`G(n, p)` after one FSP round, valid for every `2 ≤ n` and every `p ∈ [0, 1]`. -/
theorem er_expected_monochromeEdgeFraction_quant {n : ℕ} (hn : 2 ≤ n) (p : unitInterval) :
    ∫ ω, @monochromeEdgeFraction (Fin n) _ ω.1 (Classical.decRel _) ω.2 ∂(erFspMeasure n p) ≤
      1 / 2 + 8 / Real.sqrt n + (n : ℝ) * (p : ℝ) ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  by_cases hsmall : (n : ℝ) ^ 3 * (p : ℝ) ^ 2 ≤ 1
  · have hbound := er_expected_monochromeEdgeFraction_small_p (n := n) p
    have hsq_le : ((n : ℝ) ^ 3 * (p : ℝ) ^ 3) ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := by
      have hcube : ((n : ℝ) ^ 3 * (p : ℝ) ^ 2) ^ 3 ≤ 1 := by
        have hnn : 0 ≤ (n : ℝ) ^ 3 * (p : ℝ) ^ 2 := by positivity
        nlinarith [sq_nonneg ((n : ℝ) ^ 3 * (p : ℝ) ^ 2)]
      have hpow_eq :
          ((n : ℝ) ^ 3 * (p : ℝ) ^ 3) ^ 2 = ((n : ℝ) ^ 3 * (p : ℝ) ^ 2) ^ 3 / (n : ℝ) ^ 3 := by
        field_simp [show (n : ℝ) ≠ 0 by linarith]
      have hden_le : (1 : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith
      rw [hpow_eq, div_pow, one_pow, Real.sq_sqrt (by linarith)]
      exact le_trans (div_le_div_of_nonneg_right hcube (by positivity)) hden_le
    have hcube_le : (n : ℝ) ^ 3 * (p : ℝ) ^ 3 ≤ 1 / Real.sqrt (n : ℝ) := by
      have h1 : 0 ≤ (n : ℝ) ^ 3 * (p : ℝ) ^ 3 := by positivity
      have h2 : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
      nlinarith
    have hnp2 : 0 ≤ (n : ℝ) * (p : ℝ) ^ 2 := by positivity
    have h1div : (1 / Real.sqrt (n : ℝ)) / 2 ≤ 8 / Real.sqrt (n : ℝ) := by
      rw [show (1 / Real.sqrt (n : ℝ)) / 2 = (1 / 2) / Real.sqrt (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsq_pos)
    linarith
  · push Not at hsmall
    have hp_pos : 0 < (p : ℝ) := by
      by_contra hp0'
      have hpz : (p : ℝ) = 0 := le_antisymm (le_of_not_gt hp0') p.2.1
      rw [hpz] at hsmall; norm_num at hsmall
    have hch_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      have hnat : n * (n - 1) = 2 * n.choose 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have hR : (n : ℝ) * ((n : ℝ) - 1) = 2 * (n.choose 2 : ℝ) := by
        have hcast : ((n * (n - 1) : ℕ) : ℝ) = ((2 * n.choose 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul,
          Nat.cast_ofNat] at hcast
        exact hcast
      nlinarith
    set μ : ℝ := (n.choose 2 : ℝ) * (p : ℝ)
    have hμ_ge : (n : ℝ) ^ 2 / 4 * (p : ℝ) ≤ μ :=
      mul_le_mul_of_nonneg_right hch_ge (le_of_lt hp_pos)
    have hμ_sq : (Real.sqrt (n : ℝ) / 4) ^ 2 < μ ^ 2 := by
      have h1 : (Real.sqrt (n : ℝ) / 4) ^ 2 = (n : ℝ) / 16 := by
        rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
      have h2 :
          ((n : ℝ) ^ 2 / 4 * (p : ℝ)) ^ 2 = ((n : ℝ) / 16) * ((n : ℝ) ^ 3 * (p : ℝ) ^ 2) := by
        ring
      have h3 : (n : ℝ) / 16 < ((n : ℝ) / 16) * ((n : ℝ) ^ 3 * (p : ℝ) ^ 2) := by nlinarith
      have h4 : ((n : ℝ) ^ 2 / 4 * (p : ℝ)) ^ 2 ≤ μ ^ 2 := by
        have hnn : 0 ≤ (n : ℝ) ^ 2 / 4 * (p : ℝ) := by positivity
        nlinarith
      linarith
    have hμ_gt : Real.sqrt (n : ℝ) / 4 < μ := by
      have hμ_nn : 0 ≤ μ := by positivity
      nlinarith
    have hμ_pos : 0 < μ := lt_trans (by positivity) hμ_gt
    have hinv : 2 / μ ≤ 8 / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ hμ_pos hsq_pos]; linarith
    have hbound := er_expected_monochromeEdgeFraction_large_p (n := n) (p := p) hμ_pos
    have hsub_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
    have hp2 : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
    nlinarith

/-! ### Part 4: Headline Asymptotic Theorems (`Thm:ER`) and Non-Vacuity Witness -/

private lemma tendsto_mul_sq_of_erAvgDegree_isLittleO (p : ℕ → unitInterval)
    (hdeg : (fun n ↦ erAvgDegree n (p n)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (nhds 0) := by
  have hsq :
      Tendsto (fun n : ℕ ↦ 4 * (erAvgDegree n (p n) / Real.sqrt (n : ℝ)) ^ 2) atTop (nhds 0) := by
    simpa using (hdeg.tendsto_div_nhds_zero.pow 2).const_mul (4 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  rw [erAvgDegree_def, div_pow, hsq_n, mul_div_assoc', le_div_iff₀ (by linarith)]
  have hp2 : 0 ≤ (p n : ℝ) ^ 2 := sq_nonneg _
  have hsq_le : ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith

private lemma tendsto_eight_div_sqrt :
    Tendsto (fun n : ℕ ↦ (8 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Main Erdős–Rényi theorem (literal expected fraction of monochrome edges): for any edge
probability sequence `p n` with expected average degree `(n - 1) * p n = o(√n)`, the expected
fraction of monochrome edges after one round of the FSP is at most `1 / 2 + o(1)`. -/
theorem er_expected_monochromeEdgeFraction_asymptotic (p : ℕ → unitInterval)
    (hdeg : (fun n ↦ erAvgDegree n (p n)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        ∫ ω, @monochromeEdgeFraction (Fin n) _ ω.1 (Classical.decRel _) ω.2
            ∂(erFspMeasure n (p n)) ≤
          1 / 2 + ε n := by
  refine ⟨fun n ↦ 8 / Real.sqrt (n : ℝ) + (n : ℝ) * (p n : ℝ) ^ 2, ?_, ?_⟩
  · simpa using tendsto_eight_div_sqrt.add (tendsto_mul_sq_of_erAvgDegree_isLittleO p hdeg)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h := er_expected_monochromeEdgeFraction_quant hn (p n); linarith

/-- Main Erdős–Rényi theorem (edge-conditional monochrome probability and ratio of expectations):
for any eventually positive edge probability sequence `p n` with `(n - 1) * p n = o(√n)`, both the
conditional monochrome probability given `{u, v} ∈ E(G)` and the ratio `E[#M] / E[#E]` are at most
`1 / 2 + o(1)`. -/
theorem er_edge_monochrome_prob_asymptotic (p : ℕ → unitInterval)
    (hdeg : (fun n ↦ erAvgDegree n (p n)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ)))
    (hpos : ∀ᶠ n in atTop, 0 < (p n : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        (∀ u v : Fin n, u ≠ v →
          ((erFspMeasure n (p n))[|{ω | ω.1.Adj u v}]).real
              {ω | ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} ≤
            1 / 2 + ε n) ∧
        (∫ ω, (@monochromeEdgeCount (Fin n) _ ω.1 (Classical.decRel _) ω.2 : ℝ)
            ∂(erFspMeasure n (p n))) /
            (∫ ω, ((@SimpleGraph.edgeFinset (Fin n) ω.1
                (@SimpleGraph.fintypeEdgeSet (Fin n) ω.1 _ (Classical.decRel _))).card : ℝ)
              ∂(erFspMeasure n (p n))) ≤
          1 / 2 + ε n := by
  refine ⟨fun n ↦ (n : ℝ) * (p n : ℝ) ^ 2, tendsto_mul_sq_of_erAvgDegree_isLittleO p hdeg, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hpos] with n hn hp
  refine ⟨fun u v huv ↦ er_edge_monochrome_cond_prob_le_paper hp huv, ?_⟩
  have h1 := er_expected_monochrome_div_expected_edges_le hn hp
  have hsub : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
  have hp2 : 0 ≤ (p n : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Intended-domain non-vacuity witness at constant expected average degree `4` (for all `n ≥ 5`),
showing joint satisfiability of the hypotheses of `er_expected_monochromeEdgeFraction_asymptotic`
and `er_edge_monochrome_prob_asymptotic` on the same degree regime used for random geometric
graphs. -/
theorem er_constant_degree_monochrome_upper_bound :
    ∃ p : ℕ → unitInterval,
      (∀ n, 5 ≤ n → erAvgDegree n (p n) = 4) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          ∫ ω, @monochromeEdgeFraction (Fin n) _ ω.1 (Classical.decRel _) ω.2
              ∂(erFspMeasure n (p n)) ≤ 1 / 2 + ε n ∧
          (∀ u v : Fin n, u ≠ v →
            ((erFspMeasure n (p n))[|{ω | ω.1.Adj u v}]).real
                {ω | ω.2 ∈ @monochromeEvent (Fin n) _ ω.1 (Classical.decRel _) u v} ≤
              1 / 2 + ε n) ∧
          (∫ ω, (@monochromeEdgeCount (Fin n) _ ω.1 (Classical.decRel _) ω.2 : ℝ)
              ∂(erFspMeasure n (p n))) /
              (∫ ω, ((@SimpleGraph.edgeFinset (Fin n) ω.1
                  (@SimpleGraph.fintypeEdgeSet (Fin n) ω.1 _ (Classical.decRel _))).card : ℝ)
                ∂(erFspMeasure n (p n))) ≤
            1 / 2 + ε n := by
  let p : ℕ → unitInterval := fun n ↦
    ⟨if n ≤ 1 then 0 else min 1 (4 / ((n : ℝ) - 1)), by
      split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith
        exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have hdeg4 : ∀ n, 5 ≤ n → erAvgDegree n (p n) = 4 := by
    intro n hn
    have hnot : ¬ n ≤ 1 := by omega
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle1 : 4 / ((n : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [erAvgDegree_def]; simp only [p, hnot, ↓reduceIte, min_eq_right hle1]
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
  have hdeg_o : (fun n ↦ erAvgDegree n (p n)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hn))))]
    have h4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 5] with n hn; rw [hdeg4 n hn]
  have hpos : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnot : ¬ n ≤ 1 := by omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
    simp only [p, hnot, ↓reduceIte, lt_min_iff]; exact ⟨zero_lt_one, by positivity⟩
  obtain ⟨ε₁, hε₁, hf₁⟩ := er_expected_monochromeEdgeFraction_asymptotic p hdeg_o
  obtain ⟨ε₂, hε₂, hf₂⟩ := er_edge_monochrome_prob_asymptotic p hdeg_o hpos
  refine ⟨p, hdeg4, fun n ↦ max (ε₁ n) (ε₂ n), by simpa using hε₁.max hε₂, ?_⟩
  filter_upwards [hf₁, hf₂] with n h1 ⟨h2a, h2b⟩
  exact ⟨le_trans h1 (by linarith [le_max_left (ε₁ n) (ε₂ n)]),
    fun u v huv ↦ le_trans (h2a u v huv) (by linarith [le_max_right (ε₁ n) (ε₂ n)]),
    le_trans h2b (by linarith [le_max_right (ε₁ n) (ε₂ n)])⟩

end Papers.arxiv_2102_09856
