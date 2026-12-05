module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaraj Dash, Sam Staton, "Monads for
   Measurable Queries in Probabilistic Databases", arXiv:2112.14048,
   https://arxiv.org/abs/2112.14048, DOI: https://doi.org/10.4204/EPTCS.351.3. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2112_14048.BALG
public import Papers.arxiv_2112_14048.GiryDistributive

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Probabilistic Database Queries and Generative Examples

Formalization of the probabilistic database examples in Sections 1.2 and 5.2–5.4 of Swaraj Dash
and Sam Staton, *Monads for Measurable Queries in Probabilistic Databases* (`arXiv:2112.14048`),
together with joint non-vacuity witnesses on continuous and multi-element domains.

## Main definitions

* `MovieFact`, `highGrossingActors`, `probHighGrossingActors`: the movie database schema and
  high-grossing actors query lifted to probabilistic databases (Section 1.2).
* `normalKernel`, `addNoise`: randomizing attributes with Gaussian noise (Section 5.2).
* `bagPUnitEquivNat`, `poissonBagKernel`, `bernoulliBagKernel`, `addRemove`: `B(1) ≃ᵐ ℕ`,
  Poisson/Bernoulli bag kernels, and random record addition/deletion (Section 5.3).
* `GDatalogSchema`, `bernoulliBool`, `gdatalogStep`, `gdatalogAlarm`: the 5-stage non-recursive
  GDatalog burglary/earthquake/alarm program in `P ∘ B` (Section 5.4).

## Main results

* `measurable_highGrossingActors`, `measurable_probHighGrossingActors`: measurability of the
  movie query and its Giry pushforward (Section 1.2).
* `measurable_normalKernel`, `measurable_addNoise`, `addNoise_eq_comprehension`: measurability
  and comprehension equivalence for `addNoise` (Section 5.2).
* `measurable_poissonBagKernel`, `measurable_bernoulliBagKernel`, `measurable_addRemove`:
  measurability of `addRemove` (Section 5.3).
* `standardBorelSpace_gdatalogSchema`, `measurable_gdatalogAlarm`: measurability of the
  non-recursive GDatalog alarm program (Section 5.4).
* `nonvacuity_witness_continuous_probdb`, `nonvacuity_witness_movie_query`: joint non-vacuity
  witnesses on continuous Gaussian distributions and multi-element bags.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14048

universe u

private theorem measurable_of_sum_fst {A B C D : Type u}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {f : (A ⊕ B) × C → D}
    (hl : Measurable fun p : A × C ↦ f (Sum.inl p.1, p.2))
    (hr : Measurable fun p : B × C ↦ f (Sum.inr p.1, p.2)) : Measurable f := by
  have hcomp : f = (Sum.elim (fun p : A × C ↦ f (Sum.inl p.1, p.2))
      (fun p : B × C ↦ f (Sum.inr p.1, p.2))) ∘ MeasurableEquiv.sumProdDistrib A B C := by
    funext ⟨x, c⟩
    cases x <;> rfl
  rw [hcomp]
  exact (hl.sumElim hr).comp (MeasurableEquiv.sumProdDistrib A B C).measurable

private theorem measurable_of_sum_snd {A B C D : Type u}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {f : A × (B ⊕ C) → D}
    (hl : Measurable fun p : A × B ↦ f (p.1, Sum.inl p.2))
    (hr : Measurable fun p : A × C ↦ f (p.1, Sum.inr p.2)) : Measurable f := by
  have hcomp : f = (fun q : (B ⊕ C) × A ↦ f (q.2, q.1)) ∘ Prod.swap := rfl
  rw [hcomp]
  exact (measurable_of_sum_fst (hl.comp measurable_swap) (hr.comp measurable_swap)).comp
    measurable_swap

/-! ### Section 1.2: Movie Schema and Measurable Query -/

/-- Section 1.1 (`main.tex:66-68`): Movie database record schema
`MovieFact = cast : (Actor × Movie) ⊎ gross : (Movie × ℝ)`. -/
abbrev MovieFact (Actor Movie : Type u) : Type u :=
  (Actor × Movie) ⊕ (Movie × ℝ)

/-- Section 1.2 (`main.tex:78-109`): Query *"Which actors appeared in films that grossed more than
$200,000,000?"* defined in monad comprehension form. -/
noncomputable def highGrossingActors {Actor Movie : Type u} [DecidableEq Movie]
    (b : Bag (MovieFact Actor Movie)) : Bag Actor :=
  bagBind (fun x ↦ bagBind (fun y ↦
    match x, y with
    | Sum.inl (a, m), Sum.inr (m', r) =>
      if m = m' ∧ r > 200000000 then bagUnit a else 0
    | _, _ => 0) b) b

/-- Measurability of the movie query `q : B(MovieFact) → B(Actor)` (`main.tex:96-109`). -/
@[fun_prop]
theorem measurable_highGrossingActors {Actor Movie : Type u}
    [MeasurableSpace Actor] [StandardBorelSpace Actor]
    [MeasurableSpace Movie] [StandardBorelSpace Movie] [DecidableEq Movie] :
    Measurable (highGrossingActors (Actor := Actor) (Movie := Movie)) := by
  have : StandardBorelSpace (MovieFact Actor Movie) := standardBorelSpace_sum
  let checkPair : MovieFact Actor Movie × MovieFact Actor Movie → Bag Actor := fun p ↦
    match p.1, p.2 with
    | Sum.inl (a, m), Sum.inr (m', r) =>
      if m = m' ∧ r > 200000000 then bagUnit a else 0
    | _, _ => 0
  have hcheck : Measurable checkPair := by
    refine measurable_of_sum_fst ?_ measurable_const
    refine measurable_of_sum_snd measurable_const ?_
    refine Measurable.ite ?_ (measurable_bagUnit.comp (measurable_fst.comp measurable_fst))
      measurable_const
    exact (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  have hq : highGrossingActors (Actor := Actor) (Movie := Movie) =
      fun b ↦ bagJoin (bagMap checkPair (balgProduct (b, b))) := by
    funext b
    apply Bag.ext
    rw [highGrossingActors, toMultiset_bagBind, ← bagBind_eq_bagJoin_bagMap, toMultiset_bagBind,
      toMultiset_balgProduct, Multiset.product, Multiset.bind_assoc]
    congr 1
    funext x
    rw [toMultiset_bagBind, Multiset.bind_map]
  rw [hq]
  exact measurable_bagJoin.comp <| (measurable_bagMap hcheck).comp <|
    measurable_balgProduct.comp (measurable_id.prodMk measurable_id)

/-- Lifted probabilistic movie query `P(q) : P(B(MovieFact)) → P(B(Actor))` (`main.tex:83`). -/
noncomputable def probHighGrossingActors {Actor Movie : Type u} [DecidableEq Movie]
    [MeasurableSpace Actor] [MeasurableSpace Movie] :
    ProbabilityMeasure (Bag (MovieFact Actor Movie)) → ProbabilityMeasure (Bag Actor) :=
  giryMap highGrossingActors

@[fun_prop]
theorem measurable_probHighGrossingActors {Actor Movie : Type u}
    [MeasurableSpace Actor] [StandardBorelSpace Actor]
    [MeasurableSpace Movie] [StandardBorelSpace Movie] [DecidableEq Movie] :
    Measurable (probHighGrossingActors (Actor := Actor) (Movie := Movie)) :=
  measurable_giryMap measurable_highGrossingActors

/-! ### Section 5.2: Randomizing Attributes (`addNoise`) -/

/-- Normal distribution kernel `normal(·, v) : ℝ → P(ℝ)` with fixed variance `v : ℝ≥0`
(`main.tex:769-778`). -/
noncomputable def normalKernel (v : ℝ≥0) (r : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal r v, inferInstance⟩

/-- Measurability of the Gaussian kernel `r ↦ N(r, v) : ℝ → P(ℝ)` (`main.tex:769-778`). -/
@[fun_prop]
theorem measurable_normalKernel (v : ℝ≥0) : Measurable (normalKernel v) := by
  refine Measurable.subtype_mk ?_
  by_cases hv : v = 0
  · subst hv
    have h : (fun r : ℝ ↦ gaussianReal r 0) = Measure.dirac := funext gaussianReal_zero_var
    rw [h]
    exact Measure.measurable_dirac
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun r : ℝ ↦ gaussianReal r v s) =
        fun r ↦ ∫⁻ x, s.indicator (gaussianPDF r v) x ∂volume := by
      funext r
      rw [gaussianReal_apply r hv s, lintegral_indicator hs]
    rw [hfun]
    have hind : Measurable (fun p : ℝ × ℝ ↦ s.indicator (gaussianPDF p.1 v) p.2) := by
      have hpdf : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2) :=
        measurable_uncurry_gaussianPDF.comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      have hset : MeasurableSet (Set.univ ×ˢ s : Set (ℝ × ℝ)) := MeasurableSet.univ.prod hs
      have heq : (fun p : ℝ × ℝ ↦ s.indicator (gaussianPDF p.1 v) p.2) =
          (Set.univ ×ˢ s).indicator (fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2) := by
        funext ⟨r, x⟩
        by_cases hx : x ∈ s <;> simp [hx]
      rw [heq]
      exact hpdf.indicator hset
    exact hind.lintegral_prod_right'

/-- Section 5.2 (`main.tex:769-773`): `addNoise : B(Movie × ℝ) → P(B(Movie × ℝ))` randomizing
the gross attribute via a normal distribution with variance `v` (in the paper `v = 100000`). -/
noncomputable def addNoise {Movie : Type u} [MeasurableSpace Movie] (v : ℝ≥0)
    (b : Bag (Movie × ℝ)) : ProbabilityMeasure (Bag (Movie × ℝ)) :=
  distr (bagMap giryStrength (bagMap (Prod.map id (normalKernel v)) b))

@[fun_prop]
theorem measurable_addNoise {Movie : Type u} [MeasurableSpace Movie] [StandardBorelSpace Movie]
    (v : ℝ≥0) : Measurable (addNoise (Movie := Movie) v) :=
  measurable_distr.comp <| (measurable_bagMap measurable_giryStrength).comp <|
    measurable_bagMap (measurable_id.prodMap (measurable_normalKernel v))

/-- Equivalence (`main.tex:774-781`) between the categorical definition of `addNoise` and its
`P ∘ B` monad-comprehension form `⦃ (m, r') | (m, r) ← b, r' ← normal(r, v) ⦄`. -/
theorem addNoise_eq_comprehension {Movie : Type u} [MeasurableSpace Movie]
    [StandardBorelSpace Movie] (v : ℝ≥0) (b : Bag (Movie × ℝ)) :
    addNoise v b =
      giryMap bagJoin (giryJoin (giryMap distr (giryUnit (bagMap (fun mr : Movie × ℝ ↦
        giryMap bagUnit (giryStrength (mr.1, normalKernel v mr.2))) b)))) := by
  rw [giryMap_giryUnit measurable_distr, giryJoin_giryUnit]
  have hmap : bagMap (fun mr : Movie × ℝ ↦
        giryMap bagUnit (giryStrength (mr.1, normalKernel v mr.2))) b =
      bagMap (giryMap bagUnit)
        (bagMap giryStrength (bagMap (Prod.map id (normalKernel v)) b)) := by
    rw [← bagMap_comp, ← bagMap_comp]
    rfl
  rw [hmap, ← distr_naturality measurable_bagUnit,
    ← giryMap_comp measurable_bagJoin (measurable_bagMap measurable_bagUnit)]
  have hid : (bagJoin ∘ bagMap (bagUnit (X := Movie × ℝ))) = id :=
    funext bagJoin_bagMap_bagUnit
  rw [hid, giryMap_id]
  rfl

/-! ### Section 5.3: Adding and Removing Random Records (`B(1) ≅ ℕ`, Poisson, Bernoulli) -/

/-- Section 5.3 (`main.tex:794`): Measurable isomorphism `B(1) ≃ᵐ ℕ`. -/
def bagPUnitEquivNat : Bag PUnit.{u + 1} ≃ᵐ ℕ where
  toFun b := b.card
  invFun n := ⟨Multiset.replicate n PUnit.unit⟩
  left_inv b := by
    induction b using Bag.induction with
    | empty =>
      apply Bag.ext
      simp
    | cons u b ih =>
      cases u
      apply Bag.ext
      simp only [Bag.card_cons, Bag.toMultiset_cons, Multiset.replicate_succ]
      exact congrArg (PUnit.unit ::ₘ ·) (congrArg Bag.toMultiset ih)
  right_inv n := by
    induction n with
    | zero => exact Bag.card_zero
    | succ n ih =>
      have hcons : (⟨Multiset.replicate (n + 1) PUnit.unit⟩ : Bag PUnit.{u + 1}) =
          Bag.cons PUnit.unit ⟨Multiset.replicate n PUnit.unit⟩ :=
        Bag.ext (by simp [Multiset.replicate_succ])
      dsimp only
      rw [hcons, Bag.card_cons]
      exact congrArg (· + 1) ih
  measurable_toFun := Bag.measurable_card
  measurable_invFun := measurable_of_countable _

/-- Section 5.3 (`main.tex:794-795`): Poisson distribution viewed as a measurable map
`ℝ≥0 → P(B(1))`. -/
noncomputable def poissonBagKernel (r : ℝ≥0) : ProbabilityMeasure (Bag PUnit.{u + 1}) :=
  giryMap bagPUnitEquivNat.symm ⟨poissonMeasure r, inferInstance⟩

@[fun_prop]
theorem measurable_poissonBagKernel : Measurable (poissonBagKernel.{u}) := by
  refine (measurable_giryMap bagPUnitEquivNat.symm.measurable).comp ?_
  refine Measurable.subtype_mk ?_
  change Measurable (fun r : ℝ≥0 ↦
    Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) • Measure.dirac n)
  exact TauCeti.MeasureTheory.measurable_sum_smul_dirac fun n ↦ by fun_prop

/-- Bernoulli keep/drop distribution `I → P(B(1))` returning `⦃⋆⦄` with probability `p` and `∅`
with probability `1 - p` (`main.tex:802`). -/
noncomputable def bernoulliBagKernel (p : I) : ProbabilityMeasure (Bag PUnit.{u + 1}) :=
  ⟨bernoulliMeasure (Bag.singleton PUnit.unit) 0 p, inferInstance⟩

@[fun_prop]
theorem measurable_bernoulliBagKernel : Measurable (bernoulliBagKernel.{u}) := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun p : I ↦
    (toNNReal p : ℝ≥0∞) • Measure.dirac (Bag.singleton PUnit.unit) +
      (toNNReal (σ p) : ℝ≥0∞) • Measure.dirac (0 : Bag PUnit.{u + 1}))
  have h1 : Measurable (fun p : I ↦ (toNNReal p : ℝ≥0∞)) := by
    have heq : (fun p : I ↦ (toNNReal p : ℝ≥0∞)) = fun p : I ↦ ENNReal.ofReal (p : ℝ) := by
      funext p
      rw [ENNReal.ofReal_eq_coe_nnreal p.prop.1]
      rfl
    rw [heq]
    exact ENNReal.measurable_ofReal.comp measurable_subtype_coe
  have h2 : Measurable (fun p : I ↦ (toNNReal (σ p) : ℝ≥0∞)) := by
    have heq : (fun p : I ↦ (toNNReal (σ p) : ℝ≥0∞)) =
        fun p : I ↦ ENNReal.ofReal (1 - (p : ℝ)) := by
      funext p
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.prop.2)]
      rfl
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_subtype_coe)
  exact (h1.smul_measure _).add (h2.smul_measure _)

/-- Section 5.3 (`main.tex:797-806`): Random deletion and Poisson addition of actor–movie records
`addRemove : B(Actor × Movie) → P(B(Actor × Movie))`. -/
noncomputable def addRemove {Actor Movie : Type u} [MeasurableSpace Actor] [MeasurableSpace Movie]
    (pKeep : I) (rate : ℝ≥0)
    (rActor : ProbabilityMeasure Actor) (rMovie : ProbabilityMeasure Movie)
    (b : Bag (Actor × Movie)) : ProbabilityMeasure (Bag (Actor × Movie)) :=
  let kept : ProbabilityMeasure (Bag (Actor × Movie)) :=
    giryMap bagJoin <| distr <| bagMap (fun am : Actor × Movie ↦
      giryMap (fun u : Bag PUnit.{u + 1} ↦ bagMap (fun _ ↦ am) u) (bernoulliBagKernel pKeep)) b
  let added : ProbabilityMeasure (Bag (Actor × Movie)) :=
    giryBind (fun u : Bag PUnit.{u + 1} ↦
      distr (bagMap (fun _ ↦ rActor.prod rMovie) u)) (poissonBagKernel rate)
  probBagUnion (kept, added)

/-- Measurability of `addRemove : B(Actor × Movie) → P(B(Actor × Movie))` (`main.tex:801-806`).
-/
@[fun_prop]
theorem measurable_addRemove {Actor Movie : Type u}
    [MeasurableSpace Actor] [StandardBorelSpace Actor]
    [MeasurableSpace Movie] [StandardBorelSpace Movie]
    (pKeep : I) (rate : ℝ≥0)
    (rActor : ProbabilityMeasure Actor) (rMovie : ProbabilityMeasure Movie) :
    Measurable (addRemove pKeep rate rActor rMovie) := by
  have hkeep_row : Measurable (fun am : Actor × Movie ↦
      giryMap (fun u : Bag PUnit.{u + 1} ↦ bagMap (fun _ ↦ am) u)
        (bernoulliBagKernel pKeep)) := by
    have hfun : (fun am : Actor × Movie ↦
        giryMap (fun u : Bag PUnit.{u + 1} ↦ bagMap (fun _ ↦ am) u)
          (bernoulliBagKernel pKeep)) =
        (fun p : ProbabilityMeasure (Bag PUnit.{u + 1}) × (Actor × Movie) ↦
          p.1.map (fun u ↦ bagMap (fun _ ↦ p.2) u)) ∘
          (fun am ↦ (bernoulliBagKernel pKeep, am)) := by
      funext am
      apply ProbabilityMeasure.toMeasure_injective
      rw [Function.comp_apply, toMeasure_giryMap, ProbabilityMeasure.toMeasure_map]
    rw [hfun]
    refine (TauCeti.MeasureTheory.measurable_probabilityMeasure_map_of_measurable_uncurry
      (f := fun (am : Actor × Movie) (u : Bag PUnit.{u + 1}) ↦ bagMap (fun _ ↦ am) u) ?_).comp
      (measurable_const.prodMk measurable_id)
    have hconst : (fun p : (Actor × Movie) × Bag PUnit.{u + 1} ↦ bagMap (fun _ ↦ p.1) p.2) =
        fun p ↦ bagMap Prod.fst (bagStrength p) := by
      funext ⟨am, u⟩
      simp [← bagMap_comp, Function.comp_def]
    change Measurable (fun p : (Actor × Movie) × Bag PUnit.{u + 1} ↦ bagMap (fun _ ↦ p.1) p.2)
    rw [hconst]
    exact (measurable_bagMap measurable_fst).comp measurable_bagStrength
  have hkept : Measurable (fun b : Bag (Actor × Movie) ↦
      giryMap bagJoin <| distr <| bagMap (fun am : Actor × Movie ↦
        giryMap (fun u : Bag PUnit.{u + 1} ↦ bagMap (fun _ ↦ am) u)
          (bernoulliBagKernel pKeep)) b) :=
    (measurable_giryMap measurable_bagJoin).comp <| measurable_distr.comp <|
      measurable_bagMap hkeep_row
  exact measurable_probBagUnion.comp (hkept.prodMk measurable_const)

/-! ### Section 5.4: Non-Recursive GDatalog Alarm Program -/

/-- Section 5.4 (`main.tex:837-843`): Schema for the burglary/earthquake/alarm GDatalog program
as a 6-way tagged disjoint union. -/
abbrev GDatalogSchema (City House : Type u) : Type u :=
  (City × Bool) ⊕ ((City × I) ⊕
    ((House × City) ⊕ ((House × Bool) ⊕ ((House × Bool) ⊕ House))))

/-- The GDatalog schema is standard Borel whenever `City` and `House` are standard Borel. -/
theorem standardBorelSpace_gdatalogSchema {City House : Type u}
    [MeasurableSpace City] [StandardBorelSpace City]
    [MeasurableSpace House] [StandardBorelSpace House] :
    StandardBorelSpace (GDatalogSchema City House) := by
  have : StandardBorelSpace ((House × Bool) ⊕ House) := standardBorelSpace_sum
  have : StandardBorelSpace ((House × Bool) ⊕ ((House × Bool) ⊕ House)) :=
    standardBorelSpace_sum
  have : StandardBorelSpace
      ((House × City) ⊕ ((House × Bool) ⊕ ((House × Bool) ⊕ House))) :=
    standardBorelSpace_sum
  have : StandardBorelSpace
      ((City × I) ⊕ ((House × City) ⊕ ((House × Bool) ⊕ ((House × Bool) ⊕ House)))) :=
    standardBorelSpace_sum
  exact standardBorelSpace_sum

/-- Bernoulli distribution on `Bool` with success probability `p : I`. -/
noncomputable def bernoulliBool (p : I) : ProbabilityMeasure Bool :=
  ⟨bernoulliMeasure true false p, inferInstance⟩

@[fun_prop]
theorem measurable_bernoulliBool : Measurable bernoulliBool := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun p : I ↦
    (toNNReal p : ℝ≥0∞) • Measure.dirac true +
      (toNNReal (σ p) : ℝ≥0∞) • Measure.dirac false)
  have h1 : Measurable (fun p : I ↦ (toNNReal p : ℝ≥0∞)) := by
    have heq : (fun p : I ↦ (toNNReal p : ℝ≥0∞)) = fun p : I ↦ ENNReal.ofReal (p : ℝ) := by
      funext p
      rw [ENNReal.ofReal_eq_coe_nnreal p.prop.1]
      rfl
    rw [heq]
    exact ENNReal.measurable_ofReal.comp measurable_subtype_coe
  have h2 : Measurable (fun p : I ↦ (toNNReal (σ p) : ℝ≥0∞)) := by
    have heq : (fun p : I ↦ (toNNReal (σ p) : ℝ≥0∞)) =
        fun p : I ↦ ENNReal.ofReal (1 - (p : ℝ)) := by
      funext p
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.prop.2)]
      rfl
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_subtype_coe)
  exact (h1.smul_measure _).add (h2.smul_measure _)

/-- One GDatalog rule step extending a deterministic bag `b` with random facts drawn from a
kernel `k : B(X) → P(B(X))` via `b ↦ δ_b ⊎_P k(b)`. -/
noncomputable def gdatalogStep {X : Type u} [MeasurableSpace X]
    (k : Bag X → ProbabilityMeasure (Bag X)) (b : Bag X) : ProbabilityMeasure (Bag X) :=
  probBagUnion (giryUnit b, k b)

@[fun_prop]
theorem measurable_gdatalogStep {X : Type u} [MeasurableSpace X]
    {k : Bag X → ProbabilityMeasure (Bag X)} (hk : Measurable k) :
    Measurable (gdatalogStep k) :=
  measurable_probBagUnion.comp (measurable_giryUnit.prodMk hk)

/-- Section 5.4 (`main.tex:846-856`): The 5-stage non-recursive GDatalog alarm program translated
into the composite `P ∘ B` monad, mapping an initial deterministic database `b : B(X)` to a
probabilistic database in `P(B(X))`. -/
noncomputable def gdatalogAlarm {City House : Type u} [DecidableEq City]
    [MeasurableSpace City] [MeasurableSpace House]
    (pEq pTrigEq pTrigBurg : I) (b : Bag (GDatalogSchema City House)) :
    ProbabilityMeasure (Bag (GDatalogSchema City House)) :=
  let X := GDatalogSchema City House
  let eqTag : City × Bool → X := Sum.inl
  let burgTag : House × Bool → X := fun hb ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl hb)))
  let trigTag : House × Bool → X := fun hb ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl hb))))
  let alarmTag : House → X := fun h ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr h))))
  let k₁ : Bag X → ProbabilityMeasure (Bag X) := fun b0 ↦
    giryMap bagJoin <| distr <| bagMap (fun r : X ↦ match r with
      | Sum.inr (Sum.inl (c, _)) =>
          giryMap (fun z ↦ bagUnit (eqTag (c, z))) (bernoulliBool pEq)
      | _ => giryUnit 0) b0
  let k₂ : Bag X → ProbabilityMeasure (Bag X) := fun b1 ↦
    giryMap bagJoin <| distr <| bagMap (fun p : X × X ↦ match p.1, p.2 with
      | Sum.inr (Sum.inl (c, r)), Sum.inr (Sum.inr (Sum.inl (h, c'))) =>
          if c = c' then giryMap (fun z ↦ bagUnit (burgTag (h, z))) (bernoulliBool r)
          else giryUnit 0
      | _, _ => giryUnit 0) (balgProduct (b1, b1))
  let k₃ : Bag X → ProbabilityMeasure (Bag X) := fun b2 ↦
    giryMap bagJoin <| distr <| bagMap (fun p : X × X ↦ match p.1, p.2 with
      | Sum.inr (Sum.inr (Sum.inl (h, c))), Sum.inl (c', true) =>
          if c = c' then giryMap (fun z ↦ bagUnit (trigTag (h, z))) (bernoulliBool pTrigEq)
          else giryUnit 0
      | _, _ => giryUnit 0) (balgProduct (b2, b2))
  let k₄ : Bag X → ProbabilityMeasure (Bag X) := fun b3 ↦
    giryMap bagJoin <| distr <| bagMap (fun r : X ↦ match r with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, true)))) =>
          giryMap (fun z ↦ bagUnit (trigTag (h, z))) (bernoulliBool pTrigBurg)
      | _ => giryUnit 0) b3
  let k₅ : Bag X → ProbabilityMeasure (Bag X) := fun b4 ↦
    giryUnit <| bagBind (fun r : X ↦ match r with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, true))))) => bagUnit (alarmTag h)
      | _ => 0) b4
  let b1 := gdatalogStep k₁ b
  let b2 := giryBind (gdatalogStep k₂) b1
  let b3 := giryBind (gdatalogStep k₃) b2
  let b4 := giryBind (gdatalogStep k₄) b3
  giryBind (gdatalogStep k₅) b4

/-- Section 5.4 (`main.tex:857-858`): Measurability of the 5-stage GDatalog alarm program
`B(X) → P(B(X))`. -/
@[fun_prop]
theorem measurable_gdatalogAlarm {City House : Type u}
    [MeasurableSpace City] [StandardBorelSpace City] [DecidableEq City]
    [MeasurableSpace House] [StandardBorelSpace House]
    (pEq pTrigEq pTrigBurg : I) :
    Measurable (gdatalogAlarm (City := City) (House := House) pEq pTrigEq pTrigBurg) := by
  have : StandardBorelSpace (GDatalogSchema City House) := standardBorelSpace_gdatalogSchema
  let X := GDatalogSchema City House
  let eqTag : City × Bool → X := Sum.inl
  let burgTag : House × Bool → X := fun hb ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl hb)))
  let trigTag : House × Bool → X := fun hb ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl hb))))
  let alarmTag : House → X := fun h ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr h))))
  have heqTag : Measurable eqTag := measurable_inl
  have hburgTag : Measurable burgTag :=
    measurable_inr.comp (measurable_inr.comp (measurable_inr.comp measurable_inl))
  have htrigTag : Measurable trigTag :=
    measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
      (measurable_inr.comp measurable_inl)))
  have halarmTag : Measurable alarmTag :=
    measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
      (measurable_inr.comp (measurable_inr.comp measurable_id))))
  have hbern_map : ∀ {A : Type u} [MeasurableSpace A] (g : A × Bool → X) (hg : Measurable g)
      (p : A → I) (hp : Measurable p),
      Measurable (fun a : A ↦
        giryMap (fun z : Bool ↦ bagUnit (g (a, z))) (bernoulliBool (p a))) := by
    intro A _ g hg p hp
    have hfun : (fun a : A ↦
        giryMap (fun z : Bool ↦ bagUnit (g (a, z))) (bernoulliBool (p a))) =
        (fun q : ProbabilityMeasure Bool × A ↦ q.1.map (fun z ↦ bagUnit (g (q.2, z)))) ∘
          (fun a ↦ (bernoulliBool (p a), a)) := by
      funext a
      apply ProbabilityMeasure.toMeasure_injective
      rw [Function.comp_apply, toMeasure_giryMap, ProbabilityMeasure.toMeasure_map]
    rw [hfun]
    exact (TauCeti.MeasureTheory.measurable_probabilityMeasure_map_of_measurable_uncurry
      (f := fun (a : A) (z : Bool) ↦ bagUnit (g (a, z)))
      (measurable_bagUnit.comp hg)).comp ((measurable_bernoulliBool.comp hp).prodMk measurable_id)
  have hf1 : Measurable (fun r : X ↦ match r with
      | Sum.inr (Sum.inl (c, _)) =>
          giryMap (fun z ↦ bagUnit (eqTag (c, z))) (bernoulliBool pEq)
      | _ => giryUnit (0 : Bag X)) := by
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum ?_ measurable_const
    exact hbern_map (fun p : (City × I) × Bool ↦ eqTag (p.1.1, p.2))
      (heqTag.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (fun _ ↦ pEq) measurable_const
  have hk1 : Measurable (fun b0 : Bag X ↦
      giryMap bagJoin <| distr <| bagMap (fun r : X ↦ match r with
        | Sum.inr (Sum.inl (c, _)) =>
            giryMap (fun z ↦ bagUnit (eqTag (c, z))) (bernoulliBool pEq)
        | _ => giryUnit 0) b0) :=
    (measurable_giryMap measurable_bagJoin).comp (measurable_distr.comp (measurable_bagMap hf1))
  have hf2 : Measurable (fun p : X × X ↦ match p.1, p.2 with
      | Sum.inr (Sum.inl (c, r)), Sum.inr (Sum.inr (Sum.inl (h, c'))) =>
          if c = c' then giryMap (fun z ↦ bagUnit (burgTag (h, z))) (bernoulliBool r)
          else giryUnit 0
      | _, _ => giryUnit (0 : Bag X)) := by
    refine measurable_of_sum_fst measurable_const ?_
    refine measurable_of_sum_fst ?_ measurable_const
    refine measurable_of_sum_snd measurable_const ?_
    refine measurable_of_sum_snd measurable_const ?_
    refine measurable_of_sum_snd ?_ measurable_const
    refine Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_snd)) ?_ measurable_const
    exact hbern_map (fun p : ((City × I) × (House × City)) × Bool ↦ burgTag (p.1.2.1, p.2))
      (hburgTag.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))
      (fun p ↦ p.1.2) (measurable_snd.comp measurable_fst)
  have hk2 : Measurable (fun b1 : Bag X ↦
      giryMap bagJoin <| distr <| bagMap (fun p : X × X ↦ match p.1, p.2 with
        | Sum.inr (Sum.inl (c, r)), Sum.inr (Sum.inr (Sum.inl (h, c'))) =>
            if c = c' then giryMap (fun z ↦ bagUnit (burgTag (h, z))) (bernoulliBool r)
            else giryUnit 0
        | _, _ => giryUnit 0) (balgProduct (b1, b1))) :=
    (measurable_giryMap measurable_bagJoin).comp <| measurable_distr.comp <|
      (measurable_bagMap hf2).comp <|
        measurable_balgProduct.comp (measurable_id.prodMk measurable_id)
  have hf3 : Measurable (fun p : X × X ↦ match p.1, p.2 with
      | Sum.inr (Sum.inr (Sum.inl (h, c))), Sum.inl (c', true) =>
          if c = c' then giryMap (fun z ↦ bagUnit (trigTag (h, z))) (bernoulliBool pTrigEq)
          else giryUnit 0
      | _, _ => giryUnit (0 : Bag X)) := by
    refine measurable_of_sum_fst measurable_const ?_
    refine measurable_of_sum_fst measurable_const ?_
    refine measurable_of_sum_fst ?_ measurable_const
    refine measurable_of_sum_snd ?_ measurable_const
    have h3 : Measurable (fun p : (House × City) × (City × Bool) ↦
        if p.2.2 = true ∧ p.1.2 = p.2.1 then
          giryMap (fun z ↦ bagUnit (trigTag (p.1.1, z))) (bernoulliBool pTrigEq)
        else giryUnit (0 : Bag X)) := by
      refine Measurable.ite
        (((measurable_snd.comp measurable_snd) (measurableSet_singleton true)).inter
          (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
            (measurable_fst.comp measurable_snd))) ?_ measurable_const
      exact hbern_map (fun p : ((House × City) × (City × Bool)) × Bool ↦ trigTag (p.1.1.1, p.2))
        (htrigTag.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd))
        (fun _ ↦ pTrigEq) measurable_const
    convert h3 using 1
    funext ⟨⟨h, c⟩, ⟨c', b⟩⟩
    cases b <;> simp
  have hk3 : Measurable (fun b2 : Bag X ↦
      giryMap bagJoin <| distr <| bagMap (fun p : X × X ↦ match p.1, p.2 with
        | Sum.inr (Sum.inr (Sum.inl (h, c))), Sum.inl (c', true) =>
            if c = c' then giryMap (fun z ↦ bagUnit (trigTag (h, z))) (bernoulliBool pTrigEq)
            else giryUnit 0
        | _, _ => giryUnit 0) (balgProduct (b2, b2))) :=
    (measurable_giryMap measurable_bagJoin).comp <| measurable_distr.comp <|
      (measurable_bagMap hf3).comp <|
        measurable_balgProduct.comp (measurable_id.prodMk measurable_id)
  have hf4 : Measurable (fun r : X ↦ match r with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, true)))) =>
          giryMap (fun z ↦ bagUnit (trigTag (h, z))) (bernoulliBool pTrigBurg)
      | _ => giryUnit (0 : Bag X)) := by
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum ?_ measurable_const
    have h4 : Measurable (fun hb : House × Bool ↦ if hb.2 = true then
        giryMap (fun z ↦ bagUnit (trigTag (hb.1, z))) (bernoulliBool pTrigBurg)
        else giryUnit (0 : Bag X)) := by
      refine Measurable.ite (measurable_snd (measurableSet_singleton true)) ?_ measurable_const
      exact hbern_map (fun p : (House × Bool) × Bool ↦ trigTag (p.1.1, p.2))
        (htrigTag.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (fun _ ↦ pTrigBurg) measurable_const
    convert h4 using 1
    funext ⟨h, b⟩
    cases b <;> rfl
  have hk4 : Measurable (fun b3 : Bag X ↦
      giryMap bagJoin <| distr <| bagMap (fun r : X ↦ match r with
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, true)))) =>
            giryMap (fun z ↦ bagUnit (trigTag (h, z))) (bernoulliBool pTrigBurg)
        | _ => giryUnit 0) b3) :=
    (measurable_giryMap measurable_bagJoin).comp (measurable_distr.comp (measurable_bagMap hf4))
  have hf5 : Measurable (fun r : X ↦ match r with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, true))))) => bagUnit (alarmTag h)
      | _ => (0 : Bag X)) := by
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum measurable_const ?_
    refine measurable_fun_sum ?_ measurable_const
    have h5 : Measurable (fun hb : House × Bool ↦
        if hb.2 = true then bagUnit (alarmTag hb.1) else (0 : Bag X)) :=
      Measurable.ite (measurable_snd (measurableSet_singleton true))
        (measurable_bagUnit.comp (halarmTag.comp measurable_fst)) measurable_const
    convert h5 using 1
    funext ⟨h, b⟩
    cases b <;> rfl
  have hk5 : Measurable (fun b4 : Bag X ↦
      giryUnit <| bagBind (fun r : X ↦ match r with
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (h, true))))) => bagUnit (alarmTag h)
        | _ => 0) b4) :=
    measurable_giryUnit.comp (measurable_bagBind hf5)
  exact (measurable_giryBind (measurable_gdatalogStep hk5)).comp <|
    (measurable_giryBind (measurable_gdatalogStep hk4)).comp <|
      (measurable_giryBind (measurable_gdatalogStep hk3)).comp <|
        (measurable_giryBind (measurable_gdatalogStep hk2)).comp
          (measurable_gdatalogStep hk1)

/-! ### Joint Non-Vacuity Witnesses on Intended Continuous & Multi-Element Domains -/

/-- Non-degenerate witness on `ℝ` showing `bagFold`, `bagMonad`, `giryMonad`, `distr`, and
`probBagMonad` are jointly inhabited and compute nontrivial values on continuous distributions. -/
theorem nonvacuity_witness_continuous_probdb :
    ∃ (b : Bag (ℕ × ℝ)) (μ : ProbabilityMeasure (Bag (ℕ × ℝ))),
      b.card = 2 ∧
      μ = addNoise (100000 : ℝ≥0) b ∧
      (μ : Measure (Bag (ℕ × ℝ))) { c : Bag (ℕ × ℝ) | c.card = 2 } = 1 := by
  let b : Bag (ℕ × ℝ) := Bag.cons (1, 250000000) (Bag.cons (2, 150000000) 0)
  have hbcard : b.card = 2 := by
    simp [b]
  refine ⟨b, addNoise (100000 : ℝ≥0) b, hbcard, rfl, ?_⟩
  have hcard : ∀ (p q : ProbabilityMeasure (ℕ × ℝ)),
      (distr (Bag.cons p (Bag.cons q 0)) : Measure (Bag (ℕ × ℝ)))
        { c : Bag (ℕ × ℝ) | c.card = 2 } = 1 := by
    intro p q
    rw [distr_cons, distr_cons, distr_zero]
    have hset : MeasurableSet { c : Bag (ℕ × ℝ) | c.card = 2 } :=
      Bag.measurable_card (measurableSet_singleton 2)
    rw [toMeasure_distrAcc, Measure.map_apply measurable_bagAdd hset,
      Measure.prod_apply (measurable_bagAdd hset)]
    have hinner : ∀ x : ℕ × ℝ,
        (distrAcc (q, giryUnit 0) : Measure (Bag (ℕ × ℝ)))
          (Prod.mk x ⁻¹' (bagAdd ⁻¹' { c : Bag (ℕ × ℝ) | c.card = 2 })) = 1 := by
      intro x
      have hs1 : MeasurableSet
          (Prod.mk x ⁻¹' (bagAdd ⁻¹' { c : Bag (ℕ × ℝ) | c.card = 2 })) :=
        measurable_prodMk_left (measurable_bagAdd hset)
      rw [toMeasure_distrAcc, Measure.map_apply measurable_bagAdd hs1,
        Measure.prod_apply (measurable_bagAdd hs1)]
      have hinner2 : ∀ y : ℕ × ℝ,
          (giryUnit (0 : Bag (ℕ × ℝ)) : Measure (Bag (ℕ × ℝ)))
            (Prod.mk y ⁻¹' (bagAdd ⁻¹'
              (Prod.mk x ⁻¹' (bagAdd ⁻¹' { c : Bag (ℕ × ℝ) | c.card = 2 })))) = 1 := by
        intro y
        rw [toMeasure_giryUnit, Measure.dirac_apply' _
          (measurable_prodMk_left (measurable_bagAdd hs1))]
        simp
      simp_rw [hinner2]
      simp
    simp_rw [hinner]
    simp
  have hnoise : addNoise (100000 : ℝ≥0) b =
      distr (Bag.cons (giryStrength (1, normalKernel 100000 250000000))
        (Bag.cons (giryStrength (2, normalKernel 100000 150000000)) 0)) := by
    simp only [addNoise, b, bagMap_cons, bagMap_zero, Prod.map_apply, id_eq]
  rw [hnoise]
  exact hcard _ _

/-- Non-degenerate witness for the movie query `highGrossingActors` on `MovieFact ℕ ℕ`:
actor `1` appears in movie `10` grossing `300,000,000` (selected), while actor `2` appears only
in movie `20` grossing `50,000,000` (excluded). -/
theorem nonvacuity_witness_movie_query :
    highGrossingActors (Actor := ℕ) (Movie := ℕ)
      ⟨{Sum.inl (1, 10), Sum.inl (2, 20), Sum.inr (10, 300000000), Sum.inr (20, 50000000)}⟩ =
      Bag.singleton 1 := by
  have hb : (⟨{Sum.inl (1, 10), Sum.inl (2, 20), Sum.inr (10, 300000000),
        Sum.inr (20, 50000000)}⟩ : Bag (MovieFact ℕ ℕ)) =
      Bag.cons (Sum.inl (1, 10)) (Bag.cons (Sum.inl (2, 20))
        (Bag.cons (Sum.inr (10, 300000000)) (Bag.cons (Sum.inr (20, 50000000)) 0))) := by
    apply Bag.ext
    simp only [Bag.toMultiset_cons, Bag.toMultiset_zero, Multiset.insert_eq_cons]
    rfl
  rw [hb]
  have h1 : (300000000 : ℝ) > 200000000 := by norm_num
  have h2 : ¬ ((50000000 : ℝ) > 200000000) := by norm_num
  simp only [highGrossingActors, bagBind_cons, bagBind_zero, bagUnit_eq_singleton,
    h1, h2, and_true, and_false, ↓reduceIte, add_zero, zero_add]
  norm_num

end Papers.arxiv_2112_14048
