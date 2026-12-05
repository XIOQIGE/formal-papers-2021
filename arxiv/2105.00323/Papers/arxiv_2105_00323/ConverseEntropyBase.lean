module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.Operational

import Papers.arxiv_2105_00323.Concentration
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-PMF Conditional Entropy Calculus and Virtual-Channel Coupling

This module provides the finite-PMF conditional Shannon entropy (`condEntropyRVReal`, measured in
nats) calculus, chain rules, product-law conditioning identities, and the OR-coupled virtual
broadcast erasure channel construction for `arXiv:2105.00323v1`.

## Main declarations

- **Finite-PMF conditional entropy calculus**: `pProd`, `condEntropyRVReal_congr`,
  `condEntropyRVReal_congr_right_mutual`, `condEntropyRVReal_of_equiv`,
  `condEntropyRVReal_pProd_eq_sum`, `condEntropyRVReal_indep_factor_right`,
  `condEntropyRVReal_indep_drop_right`, `condEntropyRVReal_indep_active`,
  `condEntropyRVReal_pi_fin`, `condEntropyRVReal_blockErasureOutput_le`.
- **OR-coupled virtual channel law**:
  `virtualTildeParam`, `bernoulliBoolPMF_or_coupling_all`, `pmf_pi_or_coupling`,
  `iidBernoulliPMF_or_coupling`, `MsgCache`, `VirtualChannelSample`, `msgCachePMF`,
  `virtualChannelPMF`, `virtualS1`, `condEntropyRVReal_virtual_rx1_eq_joint`,
  `condEntropyRVReal_virtual_rx2_eq_joint`, `condEntropyRVReal_virtual_msgCache_eq_joint`.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. Finite-PMF conditional entropy and product-law infrastructure -/

section FinitePMFInfrastructure

/-- Pushforward real singleton measure of a finite PMF agrees with the mapped PMF weight. -/
lemma pmf_toMeasure_map_real {Ω Z : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (p : PMF Ω) (f : Ω → Z) (z : Z) :
    (p.toMeasure.map f).real {z} = (p.map f z).toReal := by
  cases nonempty_fintype Ω
  rw [PMF.toMeasure_map (p := p) (f := f) Measurable.of_discrete, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]

/-- Pointwise congruence for `condEntropyRVReal` in both random variables. -/
lemma condEntropyRVReal_congr {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    {U₁ U₂ : Ω → X} {V₁ V₂ : Ω → Y} (P : Measure Ω)
    (hU : ∀ ω, U₁ ω = U₂ ω) (hV : ∀ ω, V₁ ω = V₂ ω) :
    condEntropyRVReal U₁ V₁ P = condEntropyRVReal U₂ V₂ P := by
  rw [show U₁ = U₂ from funext hU, show V₁ = V₂ from funext hV]

/-- Conditioning-variable invariance under mutually determining transformations. -/
lemma condEntropyRVReal_congr_right_mutual {Ω X Y₁ Y₂ : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [Fintype Y₂] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : Ω → X) {V₁ : Ω → Y₁} {V₂ : Ω → Y₂}
    (g₁₂ : Y₁ → Y₂) (h₁₂ : ∀ ω, V₂ ω = g₁₂ (V₁ ω))
    (g₂₁ : Y₂ → Y₁) (h₂₁ : ∀ ω, V₁ ω = g₂₁ (V₂ ω)) :
    condEntropyRVReal U V₁ P = condEntropyRVReal U V₂ P := by
  cases nonempty_fintype Ω
  refine le_antisymm ?_ ?_
  · rw [show V₂ = g₁₂ ∘ V₁ from funext h₁₂]
    exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  · rw [show V₁ = g₂₁ ∘ V₂ from funext h₂₁]
    exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete

/-- Equality of `condEntropyRVReal` when two finite PMF models induce the same joint law. -/
lemma condEntropyRVReal_eq_of_pmf_map_eq
    {Ω₁ Ω₂ X Y : Type*} [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    {p₁ : PMF Ω₁} {p₂ : PMF Ω₂} {U₁ : Ω₁ → X} {V₁ : Ω₁ → Y} {U₂ : Ω₂ → X} {V₂ : Ω₂ → Y}
    (h : p₁.map (fun ω ↦ (U₁ ω, V₁ ω)) = p₂.map (fun ω ↦ (U₂ ω, V₂ ω))) :
    condEntropyRVReal U₁ V₁ p₁.toMeasure = condEntropyRVReal U₂ V₂ p₂.toMeasure := by
  cases nonempty_fintype Ω₁; cases nonempty_fintype Ω₂
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    p₁.toMeasure_map (f := fun ω ↦ (U₁ ω, V₁ ω)) Measurable.of_discrete,
    p₂.toMeasure_map (f := fun ω ↦ (U₂ ω, V₂ ω)) Measurable.of_discrete, h]

/-- Pushforward of a finite PMF along an equivalence matching weights via `e.symm`. -/
lemma pmf_map_equiv_eq {α β : Type*} [Finite α]
    (p : PMF α) (q : PMF β) (e : α ≃ β) (h : ∀ b, p (e.symm b) = q b) :
    p.map e = q := by
  classical
  cases nonempty_fintype α
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [h b]
  · intro a _ hne; simp [show b ≠ e a from fun hb ↦ hne (by rw [hb, e.symm_apply_apply])]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Invariance of `condEntropyRVReal` under a probability-preserving sample-space equivalence. -/
lemma condEntropyRVReal_of_equiv {Ω₁ Ω₂ X Y : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    {p₁ : PMF Ω₁} {p₂ : PMF Ω₂} (e : Ω₁ ≃ Ω₂) (he : ∀ z, p₁ (e.symm z) = p₂ z)
    (U : Ω₂ → X) (V : Ω₂ → Y) :
    condEntropyRVReal (fun ω ↦ U (e ω)) (fun ω ↦ V (e ω)) p₁.toMeasure =
      condEntropyRVReal U V p₂.toMeasure := by
  refine condEntropyRVReal_eq_of_pmf_map_eq ?_
  rw [← pmf_map_equiv_eq p₁ p₂ e he, PMF.map_comp]; rfl

/-- Reduction of `shannonEntropyRVReal` on `p.toMeasure` to `pmfShannonEntropyReal (p.map U)`. -/
lemma shannonEntropyRVReal_toMeasure_eq_pmf
    {Ω X : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF Ω) (U : Ω → X) :
    shannonEntropyRVReal U p.toMeasure = pmfShannonEntropyReal (p.map U) := by
  cases nonempty_fintype Ω
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map (p := p) (f := U) Measurable.of_discrete,
    shannonEntropyReal_toMeasure]

/-- Change of variables for expectations over a mapped finite PMF. -/
lemma sum_pmf_map_toReal_mul {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    (p : PMF Ω) (V : Ω → Y) (φ : Y → ℝ) :
    ∑ y : Y, (p.map V y).toReal * φ y = ∑ ω : Ω, (p ω).toReal * φ (V ω) := by
  classical
  have hmap (y : Y) : (p.map V y).toReal = ∑ ω : Ω, if y = V ω then (p ω).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> [exact p.apply_ne_top ω; simp]]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (V ω)]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Independent product PMF on `A × B`. -/
noncomputable def pProd {A B : Type*} (pA : PMF A) (pB : PMF B) : PMF (A × B) :=
  pA.bind fun a ↦ pB.map fun b ↦ (a, b)

@[simp]
lemma pProd_apply {A B : Type*} [Finite A] [Finite B]
    (pA : PMF A) (pB : PMF B) (ab : A × B) :
    pProd pA pB ab = pA ab.1 * pB ab.2 := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype B
  rcases ab with ⟨a, b⟩
  rw [pProd, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    rw [PMF.map_apply, tsum_fintype]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ by simp [ha'.symm])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- First marginal of an independent product PMF `pProd pA pB`. -/
lemma pProd_map_fst {A B : Type*} [Finite A] [Finite B] (pA : PMF A) (pB : PMF B) :
    (pProd pA pB).map Prod.fst = pA := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype B
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [pProd_apply]
  rw [Finset.sum_eq_single a]
  · simp [← Finset.mul_sum, show ∑ b, pB b = 1 by have := pB.tsum_coe; rwa [tsum_fintype] at this]
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Second-coordinate pushforward of an independent product PMF `pProd pA pB`. -/
lemma pProd_map_snd {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (pA : PMF A) (pB : PMF B) (g : B → C) :
    (pProd pA pB).map (fun ab ↦ (ab.1, g ab.2)) = pProd pA (pB.map g) := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype B; cases nonempty_fintype C
  ext ⟨a, c⟩
  rw [pProd_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_; by_cases hc : c = g b <;> simp [hc]
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Expansion of `condEntropyRVReal` conditioned on the second factor of `pProd pA pB`. -/
lemma condEntropyRVReal_pProd_eq_sum {A B X Y : Type*}
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pA : PMF A) (pB : PMF B) (U : A → B → X) (V : A → B → Y) :
    condEntropyRVReal (fun ab : A × B ↦ U ab.1 ab.2)
        (fun ab : A × B ↦ (V ab.1 ab.2, ab.2)) (pProd pA pB).toMeasure =
      ∑ b : B, (pB b).toReal *
        condEntropyRVReal (fun a ↦ U a b) (fun a ↦ V a b) pA.toMeasure := by
  classical
  cases nonempty_fintype A
  have hmarg (y : Y) (b : B) :
      (pProd pA pB).map (fun ab ↦ (V ab.1 ab.2, ab.2)) (y, b) =
        (pA.map fun a ↦ V a b) y * pB b := by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · by_cases hy : y = V a b <;> simp [hy]
    · intro b' _ hb'; simp [hb'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpair (x : X) (y : Y) (b : B) :
      (pProd pA pB).map (fun ab ↦ (U ab.1 ab.2, (V ab.1 ab.2, ab.2))) (x, (y, b)) =
        (pA.map fun a ↦ (U a b, V a b)) (x, y) * pB b := by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · by_cases hxy : (x, y) = (U a b, V a b)
      · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; simp
      · have hxy' : (x, (y, b)) ≠ (U a b, (V a b, b)) := fun h ↦
          hxy (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        simp [hxy, hxy']
    · intro b' _ hb'; simp [hb'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [condEntropyRVReal_def, condEntropyReal_def]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable,
    Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable,
    pmf_toMeasure_map_real, pmf_toMeasure_map_real, pmf_toMeasure_map_real,
    pmf_toMeasure_map_real, hpair, hmarg y b, ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases hb : (pB b).toReal = 0
  · simp [hb]
  · rw [mul_div_mul_right _ _ hb]; ring

/-- Replacement of an independent noise variable `ab.2` by `g ab.2` when `ab.1` is independent. -/
lemma condEntropyRVReal_indep_factor_right {A B X Y C : Type*}
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (pA : PMF A) (pB : PMF B) (U : A → X) (g : B → C) (F : A → C → Y) :
    condEntropyRVReal (fun ab : A × B ↦ U ab.1)
        (fun ab : A × B ↦ (F ab.1 (g ab.2), ab.2)) (pProd pA pB).toMeasure =
      condEntropyRVReal (fun ab : A × B ↦ U ab.1)
        (fun ab : A × B ↦ (F ab.1 (g ab.2), g ab.2)) (pProd pA pB).toMeasure := by
  have hpush : condEntropyRVReal (fun ab : A × B ↦ U ab.1)
        (fun ab : A × B ↦ (F ab.1 (g ab.2), g ab.2)) (pProd pA pB).toMeasure =
      condEntropyRVReal (fun ac : A × C ↦ U ac.1)
        (fun ac : A × C ↦ (F ac.1 ac.2, ac.2)) (pProd pA (pB.map g)).toMeasure := by
    refine condEntropyRVReal_eq_of_pmf_map_eq ?_
    rw [← pProd_map_snd pA pB g, PMF.map_comp]; rfl
  rw [hpush, condEntropyRVReal_pProd_eq_sum pA pB (fun a _ ↦ U a) (fun a b ↦ F a (g b)),
    condEntropyRVReal_pProd_eq_sum pA (pB.map g) (fun a _ ↦ U a) F,
    sum_pmf_map_toReal_mul pB g (fun c ↦ condEntropyRVReal U (fun a ↦ F a c) pA.toMeasure)]

/-- Dropping an independent conditioning factor `ab.2` from `condEntropyRVReal`. -/
lemma condEntropyRVReal_indep_drop_right {A B X Y : Type*}
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pA : PMF A) (pB : PMF B) (U : A → X) (V : A → Y) :
    condEntropyRVReal (fun ab : A × B ↦ U ab.1)
        (fun ab : A × B ↦ (V ab.1, ab.2)) (pProd pA pB).toMeasure =
      condEntropyRVReal U V pA.toMeasure := by
  rw [condEntropyRVReal_pProd_eq_sum pA pB (fun a _ ↦ U a) (fun a _ ↦ V a),
    ← Finset.sum_mul, pB.sum_toReal_eq_one, one_mul]

/-- Invariance of `condEntropyRVReal` under left post-composition by an injective function. -/
lemma condEntropyRVReal_comp_injective_left {Ω X₁ X₂ Y : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF Ω) (U : Ω → X₁) (V : Ω → Y) {f : X₁ → X₂} (hf : Function.Injective f) :
    condEntropyRVReal (fun ω ↦ f (U ω)) V p.toMeasure = condEntropyRVReal U V p.toMeasure := by
  cases nonempty_fintype Ω
  have h1 := shannonEntropyRVReal_prod_eq_right (U := fun ω ↦ f (U ω)) (V := V)
    (P := p.toMeasure) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h2 := shannonEntropyRVReal_prod_eq_right (U := U) (V := V)
    (P := p.toMeasure) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hjoint : shannonEntropyRVReal (fun ω ↦ (f (U ω), V ω)) p.toMeasure =
      shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) p.toMeasure := by
    rw [shannonEntropyRVReal_toMeasure_eq_pmf, shannonEntropyRVReal_toMeasure_eq_pmf,
      show (p.map fun ω ↦ (f (U ω), V ω)) = (p.map fun ω ↦ (U ω, V ω)).map (Prod.map f id) by
        rw [PMF.map_comp]; rfl,
      pmfShannonEntropyReal_map_of_injective _ (hf.prodMap Function.injective_id)]
  linarith

/-- Selective-observation conditional entropy formula for an independent erasure state `S`. -/
lemma condEntropyRVReal_indep_active {A S α Z : Type*}
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pA : PMF A) (pS : PMF S) (X_t : A → ZMod 2) (H : A → Z)
    (active : S → Bool) (f : S → ZMod 2 → α)
    (hconst : ∀ s, active s = false → ∀ x, f s x = f s 0)
    (hinj : ∀ s, active s = true → Function.Injective (f s)) :
    condEntropyRVReal (fun ω : A × S ↦ f ω.2 (X_t ω.1))
        (fun ω : A × S ↦ (H ω.1, ω.2)) (pProd pA pS).toMeasure =
      (∑ s : S, if active s then (pS s).toReal else 0) *
        condEntropyRVReal X_t H pA.toMeasure := by
  cases nonempty_fintype A
  rw [condEntropyRVReal_pProd_eq_sum pA pS (fun a s ↦ f s (X_t a)) (fun a _ ↦ H a),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  cases hact : active s with
  | false =>
    rw [show (fun a ↦ f s (X_t a)) = fun _ ↦ f s 0 from funext fun a ↦ hconst s hact (X_t a),
      condEntropyRVReal_const_left _ Measurable.of_discrete.aemeasurable]
    simp
  | true =>
    simp [condEntropyRVReal_comp_injective_left pA X_t H (hinj s hact)]

/-- Conditional entropy chain rule over a finite coordinate index `Fin n`. -/
lemma condEntropyRVReal_pi_fin {Ω Z : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {n : ℕ} {α : Fin n → Type*} [∀ t, Fintype (α t)]
    [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : ∀ t : Fin n, Ω → α t) (W : Ω → Z) :
    condEntropyRVReal (fun ω (t : Fin n) ↦ U t ω) W P =
      ∑ t : Fin n,
        condEntropyRVReal (U t)
          (fun ω ↦ (fun (j : {ℓ : Fin n // ℓ < t}) ↦ U j.1 ω, W ω)) P := by
  cases nonempty_fintype Ω
  induction n with
  | zero =>
    rw [show (fun ω (t : Fin 0) ↦ U t ω) = fun _ ↦ default by ext ω t; exact t.elim0,
      condEntropyRVReal_const_left default Measurable.of_discrete.aemeasurable]
    simp
  | succ m ih =>
    let eLeft : (∀ t : Fin (m + 1), α t) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hsplit : condEntropyRVReal (fun ω (t : Fin (m + 1)) ↦ U t ω) W P =
        condEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) W P := by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
        eLeft ∘ fun ω (t : Fin (m + 1)) ↦ U t ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRVReal_comp_equiv_left eLeft Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).symm
    rw [hsplit, condEntropyRVReal_prod_left Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      ih (fun j ↦ U j.castSucc), Fin.sum_univ_castSucc]
    have hlast : condEntropyRVReal (U (Fin.last m))
          (fun ω ↦ (fun j : Fin m ↦ U j.castSucc ω, W ω)) P =
        condEntropyRVReal (U (Fin.last m))
          (fun ω ↦ (fun ℓ : {ℓ : Fin (m + 1) // ℓ < Fin.last m} ↦ U ℓ.1 ω, W ω)) P :=
      condEntropyRVReal_congr_right_mutual (P := P) (U (Fin.last m))
        (fun pz ↦ (fun ℓ : {ℓ : Fin (m + 1) // ℓ < Fin.last m} ↦ pz.1 ⟨ℓ.1.val, ℓ.2⟩, pz.2))
        (fun _ ↦ rfl)
        (fun pz ↦ (fun j : Fin m ↦ pz.1 ⟨j.castSucc, Fin.castSucc_lt_last j⟩, pz.2))
        (fun _ ↦ rfl)
    have hprev (j : Fin m) :
        condEntropyRVReal (U j.castSucc)
          (fun ω ↦ (fun ℓ : {ℓ : Fin m // ℓ < j} ↦ U ℓ.1.castSucc ω, W ω)) P =
        condEntropyRVReal (U j.castSucc)
          (fun ω ↦ (fun ℓ : {ℓ : Fin (m + 1) // ℓ < j.castSucc} ↦ U ℓ.1 ω, W ω)) P :=
      condEntropyRVReal_congr_right_mutual (P := P) (U j.castSucc)
        (fun pz ↦ (fun ℓ : {ℓ : Fin (m + 1) // ℓ < j.castSucc} ↦ pz.1 ⟨⟨ℓ.1.val,
          (Fin.lt_def.mp ℓ.2).trans j.isLt⟩, ℓ.2⟩, pz.2)) (fun _ ↦ rfl)
        (fun pz ↦ (fun ℓ : {ℓ : Fin m // ℓ < j} ↦ pz.1 ⟨ℓ.1.castSucc,
          Fin.castSucc_lt_castSucc_iff.mpr ℓ.2⟩, pz.2)) (fun _ ↦ rfl)
    rw [hlast]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ hprev j)

/-- Constant-codomain variant of `condEntropyRVReal_pi_fin` for `U : Ω → Fin n → α`. -/
lemma condEntropyRVReal_pi_fin_const {Ω α Z : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → Fin n → α) (W : Ω → Z) :
    condEntropyRVReal U W P =
      ∑ t : Fin n,
        condEntropyRVReal (fun ω ↦ U ω t)
          (fun ω ↦ (fun (j : {ℓ : Fin n // ℓ < t}) ↦ U ω j.1, W ω)) P :=
  condEntropyRVReal_pi_fin (α := fun _ ↦ α) (P := P) (fun t ω ↦ U ω t) W

private lemma real_mul_log_div_le_half (a s : ℝ) (ha : 0 ≤ a) (has : a ≤ s) :
    a * Real.log (s / a) ≤ a * Real.log 2 + (s / 2 - a) := by
  by_cases haz : a = 0
  · have hs0 : 0 ≤ s := ha.trans has
    simp [haz]; linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    have hspos : 0 < s := hapos.trans_le has
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (s / a) / 2 by positivity)
    rw [Real.log_div (div_pos hspos hapos).ne' two_ne_zero] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha
    have hrhs : a * (s / a / 2 - 1) = s / 2 - a := by field_simp [haz]
    linarith

private lemma sum_zmod2_mul_log_div_le {w : ZMod 2 → ℝ} (hw : ∀ z, 0 ≤ w z) :
    (∑ z : ZMod 2, w z * Real.log ((∑ u : ZMod 2, w u) / w z)) ≤
      (∑ u : ZMod 2, w u) * Real.log 2 := by
  let s : ℝ := ∑ u : ZMod 2, w u
  have hterm (z : ZMod 2) : w z * Real.log (s / w z) ≤ w z * Real.log 2 + (s / 2 - w z) :=
    real_mul_log_div_le_half (w z) s (hw z)
      (Finset.single_le_sum (fun u _ ↦ hw u) (Finset.mem_univ z))
  calc
    ∑ z : ZMod 2, w z * Real.log (s / w z) ≤
        ∑ z : ZMod 2, (w z * Real.log 2 + (s / 2 - w z)) := Finset.sum_le_sum fun z _ ↦ hterm z
    _ = s * Real.log 2 := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, ZMod.card 2, nsmul_eq_mul,
          show ∑ z : ZMod 2, w z = s from rfl]
        ring

private lemma condEntropyRVReal_blockErasureOutput_step
    {Ω Y : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {k : ℕ} (p : PMF Ω) (S : Ω → Fin k → Bool) (X : Ω → Fin k → ZMod 2)
    (V : Ω → Y) (π : Y → Fin k → Bool) (hπ : ∀ ω, S ω = π (V ω))
    {q : ℝ} (hq : ∀ t : Fin k, ∑ ω : Ω, (p ω).toReal * (if S ω t then 1 else 0) = q)
    (t : Fin k) :
    condEntropyRVReal (fun ω ↦ erasureSymbol (S ω t) (X ω t)) V p.toMeasure ≤
      q * Real.log 2 := by
  classical
  let U_t : Ω → ZMod 2 := fun ω ↦ erasureSymbol (π (V ω) t) (X ω t)
  refine (condEntropyRVReal_congr (U₂ := U_t) (V₂ := V) p.toMeasure
    (fun ω ↦ by dsimp [U_t]; rw [hπ ω]) (fun _ ↦ rfl)).trans_le ?_
  have hq' : ∑ y : Y, (p.map V y).toReal * (if π y t then 1 else 0) = q := by
    rw [sum_pmf_map_toReal_mul p V (fun y ↦ if π y t then 1 else 0)]
    calc
      ∑ ω : Ω, (p ω).toReal * (if π (V ω) t then 1 else 0) =
          ∑ ω : Ω, (p ω).toReal * (if S ω t then 1 else 0) :=
        Finset.sum_congr rfl fun ω _ ↦ by rw [hπ ω]
      _ = q := hq t
  rw [condEntropyRVReal_def, condEntropyReal_def, ← hq', Finset.sum_mul]
  let ρ : Measure (ZMod 2 × Y) := p.toMeasure.map fun ω ↦ (U_t ω, V ω)
  have hsnd (y : Y) : ρ.snd.real {y} = (p.map V y).toReal := by
    rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, pmf_toMeasure_map_real]
  have hreal_pair (y : Y) (z : ZMod 2) :
      ρ.real {(z, y)} = ∑ ω : Ω, if (z, y) = (U_t ω, V ω) then (p ω).toReal else 0 := by
    rw [pmf_toMeasure_map_real, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> [exact p.apply_ne_top ω; simp]]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  have hreal_snd (y : Y) :
      ρ.snd.real {y} = ∑ ω : Ω, if y = V ω then (p ω).toReal else 0 := by
    rw [hsnd, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> [exact p.apply_ne_top ω; simp]]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  have hsum_z (y : Y) : ∑ z : ZMod 2, ρ.real {(z, y)} = ρ.snd.real {y} := by
    simp_rw [hreal_pair, hreal_snd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hV : y = V ω
    · rw [Finset.sum_eq_single (U_t ω)]
      · simp [hV]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hV]
  have hzero (y : Y) (z : ZMod 2) (h : ∀ ω, V ω = y → U_t ω ≠ z) : ρ.real {(z, y)} = 0 := by
    rw [hreal_pair]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hV : V ω = y
    · simp [Ne.symm (h ω hV)]
    · simp [Ne.symm hV]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  change (∑ z : ZMod 2, ρ.real {(z, y)} * Real.log (ρ.snd.real {y} / ρ.real {(z, y)})) ≤
    (p.map V y).toReal * (if π y t then 1 else 0) * Real.log 2
  rw [← hsnd y]
  cases hb : π y t with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul]
    have hsum0 :
        ∑ z : ZMod 2, ρ.real {(z, y)} * Real.log (ρ.snd.real {y} / ρ.real {(z, y)}) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z = 0
      · subst hz
        have h0eq : ρ.real {(0, y)} = ρ.snd.real {y} := by
          rw [← hsum_z y, Finset.sum_eq_single 0]
          · intro z _ hz0
            exact hzero y z fun ω hV ↦ by simp [U_t, hV, hb, hz0.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0eq]
        by_cases hs : ρ.snd.real {y} = 0 <;> simp [hs]
      · simp [hzero y z fun ω hV ↦ by simp [U_t, hV, hb, Ne.symm hz]]
    exact hsum0.le
  | true =>
    simp only [↓reduceIte, mul_one]
    have hbound := sum_zmod2_mul_log_div_le (w := fun z ↦ ρ.real {(z, y)})
      (fun _ ↦ measureReal_nonneg)
    simpa only [hsum_z y] using hbound

/-- Upper bound $H(Y^k \mid V) \le k q \ln 2$ for a binary erasure vector whose state $S^k$ is
determined by $V$ and has marginal non-erasure probability $q$ at each coordinate. -/
lemma condEntropyRVReal_blockErasureOutput_le
    {Ω Y : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {k : ℕ} (p : PMF Ω) (S : Ω → Fin k → Bool) (X : Ω → Fin k → ZMod 2)
    (V : Ω → Y) (π : Y → Fin k → Bool) (hπ : ∀ ω, S ω = π (V ω))
    {q : ℝ} (hq : ∀ t : Fin k, ∑ ω : Ω, (p ω).toReal * (if S ω t then 1 else 0) = q) :
    condEntropyRVReal (fun ω ↦ blockErasureOutput (S ω) (X ω)) V p.toMeasure ≤
      (k : ℝ) * q * Real.log 2 := by
  classical
  rw [show (fun ω ↦ blockErasureOutput (S ω) (X ω)) = fun ω t ↦ erasureSymbol (S ω t) (X ω t) by
      ext ω t; simp,
    condEntropyRVReal_pi_fin (fun t ω ↦ erasureSymbol (S ω t) (X ω t)) V]
  have hle (t : Fin k) :
      condEntropyRVReal (fun ω ↦ erasureSymbol (S ω t) (X ω t))
          (fun ω ↦ (fun j : {ℓ : Fin k // ℓ < t} ↦ erasureSymbol (S ω j.1) (X ω j.1), V ω))
          p.toMeasure ≤
        q * Real.log 2 := by
    have hcomp := condEntropyRVReal_le_comp_right
      (U := fun ω ↦ erasureSymbol (S ω t) (X ω t))
      (V := fun ω ↦ (fun j : {ℓ : Fin k // ℓ < t} ↦ erasureSymbol (S ω j.1) (X ω j.1), V ω))
      (P := p.toMeasure)
      (h := Prod.snd)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable measurable_snd
    exact hcomp.trans (condEntropyRVReal_blockErasureOutput_step p S X V π hπ hq t)
  refine (Finset.sum_le_sum fun t _ ↦ hle t).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Coordinate-splitting equivalence isolating index `t : Fin n` from `Fin n → Bool`. -/
def splitCoordEquiv {n : ℕ} (t : Fin n) :
    (Fin n → Bool) ≃ ({ℓ : Fin n // ℓ ≠ t} → Bool) × Bool where
  toFun s := (fun ℓ ↦ s ℓ.1, s t)
  invFun p ℓ := if h : ℓ = t then p.2 else p.1 ⟨ℓ, h⟩
  left_inv s := by ext ℓ; by_cases h : ℓ = t <;> simp [h]
  right_inv := fun ⟨r, b⟩ ↦ Prod.ext (funext fun ⟨ℓ, h⟩ ↦ by simp [h]) (by simp)

@[simp, grind =]
theorem splitCoordEquiv_apply {n : ℕ} (t : Fin n) (s : Fin n → Bool) :
    splitCoordEquiv t s = (fun ℓ : {ℓ : Fin n // ℓ ≠ t} ↦ s ℓ.1, s t) := by rfl

@[simp, grind =]
theorem splitCoordEquiv_symm_apply_ne {n : ℕ} {t ℓ : Fin n} (h : ℓ ≠ t)
    (rb : ({ℓ : Fin n // ℓ ≠ t} → Bool) × Bool) :
    (splitCoordEquiv t).symm rb ℓ = rb.1 ⟨ℓ, h⟩ := dite_eq_right h

@[simp, grind =]
theorem splitCoordEquiv_symm_apply_self {n : ℕ} (t : Fin n)
    (rb : ({ℓ : Fin n // ℓ ≠ t} → Bool) × Bool) :
    (splitCoordEquiv t).symm rb t = rb.2 := dite_eq_left rfl

/-- Factorization of `iidBernoulliPMF n δ` along `splitCoordEquiv t`. -/
lemma iidBernoulliPMF_splitCoord {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (t : Fin n) (rb : ({ℓ : Fin n // ℓ ≠ t} → Bool) × Bool) :
    iidBernoulliPMF n δ h0 h1 ((splitCoordEquiv t).symm rb) =
      pProd (PMF.pi fun _ : {ℓ : Fin n // ℓ ≠ t} ↦ bernoulliBoolPMF δ h0 h1)
        (bernoulliBoolPMF δ h0 h1) rb := by
  classical
  rcases rb with ⟨r, b⟩
  rw [iidBernoulliPMF_apply, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ t),
    pProd_apply, PMF.pi_apply]
  congr 1
  · symm
    exact Finset.prod_bij (fun (ℓ : {ℓ : Fin n // ℓ ≠ t}) _ ↦ ℓ.1)
      (fun ℓ _ ↦ Finset.mem_erase.mpr ⟨ℓ.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun ℓ _ ↦ by simp [splitCoordEquiv_symm_apply_ne ℓ.2])
  · simp [splitCoordEquiv_symm_apply_self]

end FinitePMFInfrastructure

/-! ### 2. Virtual OR-coupled channel law -/

section VirtualChannelCoupling

/-- Guarded virtual erasure parameter $\tilde{\delta} = \delta_1 / \delta_2$ when $\delta_2 > 0$
and $0$ when $\delta_2 \le 0$. -/
noncomputable def virtualTildeParam (δ₁ δ₂ : ℝ) : ℝ :=
  if 0 < δ₂ then δ₁ / δ₂ else 0

lemma virtualTildeParam_def (δ₁ δ₂ : ℝ) :
    virtualTildeParam δ₁ δ₂ = if 0 < δ₂ then δ₁ / δ₂ else 0 := by rfl

theorem virtualTildeParam_nonneg {δ₁ δ₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) :
    0 ≤ virtualTildeParam δ₁ δ₂ := by
  rw [virtualTildeParam_def]; split_ifs with h <;> [exact div_nonneg hδ₁0 h.le; exact le_rfl]

theorem virtualTildeParam_le_one {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) :
    virtualTildeParam δ₁ δ₂ ≤ 1 := by
  rw [virtualTildeParam_def]; split_ifs with h <;> [exact (div_le_one h).mpr h12; exact zero_le_one]

/-- Unconditional single-step Bernoulli OR-coupling law for all $0 \le \delta_1 \le \delta_2
\le 1$. -/
theorem bernoulliBoolPMF_or_coupling_all {δ₁ δ₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂)
    (hδ₂1 : δ₂ ≤ 1) :
    ((bernoulliBoolPMF δ₂ (hδ₁0.trans h12) hδ₂1).bind fun s₂ ↦
      (bernoulliBoolPMF (virtualTildeParam δ₁ δ₂) (virtualTildeParam_nonneg hδ₁0)
        (virtualTildeParam_le_one h12)).map fun sTilde ↦ s₂ || sTilde) =
      bernoulliBoolPMF δ₁ hδ₁0 (h12.trans hδ₂1) := by
  rcases eq_or_lt_of_le (hδ₁0.trans h12) with hδ₂0 | hδ₂_pos
  · obtain rfl : δ₂ = 0 := hδ₂0.symm
    obtain rfl : δ₁ = 0 := le_antisymm h12 hδ₁0
    ext b
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp_rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, bernoulliBoolPMF_apply,
      virtualTildeParam_def]
    cases b <;> simp
  · have hparam : bernoulliBoolPMF (virtualTildeParam δ₁ δ₂) (virtualTildeParam_nonneg hδ₁0)
        (virtualTildeParam_le_one h12) =
        bernoulliBoolPMF (δ₁ / δ₂) (div_nonneg hδ₁0 hδ₂_pos.le)
          ((div_le_one hδ₂_pos).mpr h12) := by ext b; simp [virtualTildeParam_def, hδ₂_pos]
    simp_rw [hparam]
    exact bernoulliBoolPMF_or_coupling hδ₁0 h12 hδ₂1 hδ₂_pos

/-- Coordinate-indexed i.i.d. Bernoulli OR-coupling law on `ι → Bool`. -/
lemma pmf_pi_or_coupling {ι : Type*} [Fintype ι] {δ₁ δ₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1) :
    (pProd (PMF.pi fun _ : ι ↦ bernoulliBoolPMF δ₂ (hδ₁0.trans h12) hδ₂1)
      (PMF.pi fun _ : ι ↦ bernoulliBoolPMF (virtualTildeParam δ₁ δ₂)
        (virtualTildeParam_nonneg hδ₁0) (virtualTildeParam_le_one h12))).map
      (fun p i ↦ p.1 i || p.2 i) =
      PMF.pi fun _ : ι ↦ bernoulliBoolPMF δ₁ hδ₁0 (h12.trans hδ₂1) := by
  classical
  let p₂ := bernoulliBoolPMF δ₂ (hδ₁0.trans h12) hδ₂1
  let pT := bernoulliBoolPMF (virtualTildeParam δ₁ δ₂) (virtualTildeParam_nonneg hδ₁0)
    (virtualTildeParam_le_one h12)
  have h1 (b : Bool) : (∑ a : Bool × Bool, if b = (a.1 || a.2) then p₂ a.1 * pT a.2 else 0) =
      bernoulliBoolPMF δ₁ hδ₁0 (h12.trans hδ₂1) b := by
    have hc := congrArg (fun q : PMF Bool ↦ q b) (bernoulliBoolPMF_or_coupling_all hδ₁0 h12 hδ₂1)
    simp only [PMF.bind_apply, tsum_fintype] at hc
    simp_rw [PMF.map_apply, tsum_fintype, Finset.mul_sum] at hc
    rw [Fintype.sum_prod_type]
    convert hc using 2 with s₂ _
    exact Finset.sum_congr rfl fun sT _ ↦ by split_ifs <;> simp [p₂, pT]
  ext s
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  simp_rw [← h1]
  rw [Fintype.prod_sum]
  let eProd : ((i : ι) → Bool × Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun pq i ↦ (pq.1 i, pq.2 i), left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← eProd.sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [eProd, Equiv.coe_fn_mk, pProd_apply, PMF.pi_apply]
  by_cases hall : ∀ i : ι, s i = ((f i).1 || (f i).2)
  · simp only [funext hall, ↓reduceIte, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [p₂, pT]
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hne : s ≠ fun i ↦ (f i).1 || (f i).2 := fun h ↦ hi₀ (congrFun h i₀)
    simp only [hne, ↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

/-- Blockwise i.i.d. Bernoulli OR-coupling law on `Fin n → Bool`. -/
theorem iidBernoulliPMF_or_coupling (n : ℕ) {δ₁ δ₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂)
    (hδ₂1 : δ₂ ≤ 1) :
    ((iidBernoulliPMF n δ₂ (hδ₁0.trans h12) hδ₂1).bind fun s₂ ↦
      (iidBernoulliPMF n (virtualTildeParam δ₁ δ₂) (virtualTildeParam_nonneg hδ₁0)
        (virtualTildeParam_le_one h12)).map fun sTilde t ↦ s₂ t || sTilde t) =
      iidBernoulliPMF n δ₁ hδ₁0 (h12.trans hδ₂1) := by
  have h := pmf_pi_or_coupling (ι := Fin n) hδ₁0 h12 hδ₂1
  rw [← iidBernoulliPMF_def, ← iidBernoulliPMF_def, ← iidBernoulliPMF_def] at h
  rw [← h]; ext s
  rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [PMF.map_apply, tsum_fintype, Finset.mul_sum, pProd_apply]
  exact Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun sT _ ↦ by split_ifs <;> simp

/-- Message and cache-mask tuple `(w₁, w₂, e₁, e₂)`. -/
abbrev MsgCache (m₁ m₂ : ℕ) :=
  (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × (Fin m₂ → Bool) × (Fin m₁ → Bool)

/-- Sample space `((w₁, w₂, e₁, e₂), (s₂, sTilde))` of the OR-coupled virtual channel. -/
abbrev VirtualChannelSample (n m₁ m₂ : ℕ) :=
  MsgCache m₁ m₂ × ((Fin n → Bool) × (Fin n → Bool))

/-- Joint PMF of the independent messages and cache-mask vectors `(w₁, w₂, e₁, e₂)`. -/
noncomputable def msgCachePMF (m₁ m₂ : ℕ) (ε₁ ε₂ : ℝ)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : PMF (MsgCache m₁ m₂) :=
  pProd (PMF.uniformFintype (Fin m₁ → ZMod 2))
    (pProd (PMF.uniformFintype (Fin m₂ → ZMod 2))
      (pProd (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1) (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1)))

@[simp]
theorem msgCachePMF_apply (m₁ m₂ : ℕ) (ε₁ ε₂ : ℝ)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (a : MsgCache m₁ m₂) :
    msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 a =
      PMF.uniformFintype (Fin m₁ → ZMod 2) a.1 *
        (PMF.uniformFintype (Fin m₂ → ZMod 2) a.2.1 *
          (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 a.2.2.1 *
            iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 a.2.2.2)) := by
  simp [msgCachePMF]

/-- Probability mass function of the OR-coupled virtual broadcast erasure channel. -/
noncomputable def virtualChannelPMF (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    PMF (VirtualChannelSample n m₁ m₂) :=
  pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
    (pProd (iidBernoulliPMF n δ₂ (hδ₁0.trans h12) hδ₂1)
      (iidBernoulliPMF n (virtualTildeParam δ₁ δ₂) (virtualTildeParam_nonneg hδ₁0)
        (virtualTildeParam_le_one h12)))

/-- Coupled stronger-receiver channel state $S_1'[t] = S_2[t] \lor \tilde{S}[t]$. -/
def virtualS1 {n m₁ m₂ : ℕ} (ω : VirtualChannelSample n m₁ m₂) : Fin n → Bool :=
  fun t ↦ ω.2.1 t || ω.2.2 t

lemma virtualS1_def {n m₁ m₂ : ℕ} (ω : VirtualChannelSample n m₁ m₂) :
    virtualS1 ω = fun t ↦ ω.2.1 t || ω.2.2 t := by rfl

@[simp, grind =]
theorem virtualS1_apply {n m₁ m₂ : ℕ} (ω : VirtualChannelSample n m₁ m₂) (t : Fin n) :
    virtualS1 ω t = (ω.2.1 t || ω.2.2 t) := by rfl

/-- Marginalization of `s₂` in `jointChannelPMF` for receiver-1 observables. -/
lemma condEntropyRVReal_joint_rx1_drop_s2 {n m₁ m₂ : ℕ} {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (U : MsgCache m₁ m₂ × (Fin n → Bool) → X) (V : MsgCache m₁ m₂ × (Fin n → Bool) → Y) :
    condEntropyRVReal
        (fun ω : JointChannelSample n m₁ m₂ ↦ U ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₁))
        (fun ω : JointChannelSample n m₁ m₂ ↦
          (V ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₁), ω.2.2.s₂))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      condEntropyRVReal U V
        (pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
          (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1)).toMeasure := by
  let e : JointChannelSample n m₁ m₂ ≃ (MsgCache m₁ m₂ × (Fin n → Bool)) × (Fin n → Bool) :=
    { toFun := fun ω ↦ (((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₁), ω.2.2.s₂)
      invFun := fun z ↦ (z.1.1.1, z.1.1.2.1, ⟨z.1.2, z.2, z.1.1.2.2.1, z.1.1.2.2.2⟩)
      left_inv := fun ⟨_, _, ⟨_, _, _, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ ↦ rfl }
  refine (condEntropyRVReal_of_equiv e
    (p₂ := pProd (pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
      (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1)) (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1))
    (fun ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ ↦ by
      simp only [e, Equiv.coe_fn_symm_mk, jointChannelPMF_apply, globalStateCachePMF_apply,
        pProd_apply, msgCachePMF, PMF.uniformFintype_apply]; ac_rfl)
    (fun z ↦ U z.1) (fun z ↦ (V z.1, z.2))).trans ?_
  exact condEntropyRVReal_indep_drop_right _ _ U V

/-- Marginalization of `s₁` in `jointChannelPMF` for receiver-2 observables. -/
lemma condEntropyRVReal_joint_rx2_drop_s1 {n m₁ m₂ : ℕ} {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (U : MsgCache m₁ m₂ × (Fin n → Bool) → X) (V : MsgCache m₁ m₂ × (Fin n → Bool) → Y) :
    condEntropyRVReal
        (fun ω : JointChannelSample n m₁ m₂ ↦ U ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₂))
        (fun ω : JointChannelSample n m₁ m₂ ↦
          (V ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₂), ω.2.2.s₁))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      condEntropyRVReal U V
        (pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
          (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1)).toMeasure := by
  let e : JointChannelSample n m₁ m₂ ≃ (MsgCache m₁ m₂ × (Fin n → Bool)) × (Fin n → Bool) :=
    { toFun := fun ω ↦ (((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₂), ω.2.2.s₁)
      invFun := fun z ↦ (z.1.1.1, z.1.1.2.1, ⟨z.2, z.1.2, z.1.1.2.2.1, z.1.1.2.2.2⟩)
      left_inv := fun ⟨_, _, ⟨_, _, _, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ ↦ rfl }
  refine (condEntropyRVReal_of_equiv e
    (p₂ := pProd (pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
      (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1)) (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1))
    (fun ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ ↦ by
      simp only [e, Equiv.coe_fn_symm_mk, jointChannelPMF_apply, globalStateCachePMF_apply,
        pProd_apply, msgCachePMF, PMF.uniformFintype_apply]; ac_rfl)
    (fun z ↦ U z.1) (fun z ↦ (V z.1, z.2))).trans ?_
  exact condEntropyRVReal_indep_drop_right _ _ U V

/-- Receiver-1 conditional entropy bridge from `virtualChannelPMF` to `jointChannelPMF`. -/
theorem condEntropyRVReal_virtual_rx1_eq_joint {n m₁ m₂ : ℕ} {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (U : MsgCache m₁ m₂ × (Fin n → Bool) → X) (V : MsgCache m₁ m₂ × (Fin n → Bool) → Y) :
    condEntropyRVReal (fun ω : VirtualChannelSample n m₁ m₂ ↦ U (ω.1, virtualS1 ω))
        (fun ω : VirtualChannelSample n m₁ m₂ ↦ V (ω.1, virtualS1 ω))
        (virtualChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      condEntropyRVReal
        (fun ω : JointChannelSample n m₁ m₂ ↦ U ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₁))
        (fun ω : JointChannelSample n m₁ m₂ ↦
          (V ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₁), ω.2.2.s₂))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  rw [condEntropyRVReal_joint_rx1_drop_s2]
  refine condEntropyRVReal_eq_of_pmf_map_eq ?_
  have hmap : (virtualChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).map
      (fun ω ↦ (ω.1, virtualS1 ω)) =
      pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
        (iidBernoulliPMF n δ₁ hδ₁0 (h12.trans hδ₂1)) := by
    let gOr (pq : (Fin n → Bool) × (Fin n → Bool)) (t : Fin n) : Bool := pq.1 t || pq.2 t
    rw [virtualChannelPMF,
      show (fun ω : VirtualChannelSample n m₁ m₂ ↦ (ω.1, virtualS1 ω)) =
        fun ab ↦ (ab.1, gOr ab.2) from rfl, pProd_map_snd]
    congr 1
    simp only [iidBernoulliPMF_def]
    exact pmf_pi_or_coupling hδ₁0 h12 hδ₂1
  rw [← hmap, PMF.map_comp]; rfl

/-- Receiver-2 conditional entropy bridge from `virtualChannelPMF` to `jointChannelPMF`. -/
theorem condEntropyRVReal_virtual_rx2_eq_joint {n m₁ m₂ : ℕ} {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (U : MsgCache m₁ m₂ × (Fin n → Bool) → X) (V : MsgCache m₁ m₂ × (Fin n → Bool) → Y) :
    condEntropyRVReal (fun ω : VirtualChannelSample n m₁ m₂ ↦ U (ω.1, ω.2.1))
        (fun ω : VirtualChannelSample n m₁ m₂ ↦ V (ω.1, ω.2.1))
        (virtualChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      condEntropyRVReal
        (fun ω : JointChannelSample n m₁ m₂ ↦ U ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₂))
        (fun ω : JointChannelSample n m₁ m₂ ↦
          (V ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₂), ω.2.2.s₁))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  rw [condEntropyRVReal_joint_rx2_drop_s1]
  refine condEntropyRVReal_eq_of_pmf_map_eq ?_
  have hmap : (virtualChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).map
      (fun ω ↦ (ω.1, ω.2.1)) =
      pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
        (iidBernoulliPMF n δ₂ (hδ₁0.trans h12) hδ₂1) := by
    rw [virtualChannelPMF, pProd_map_snd, pProd_map_fst]
  rw [← hmap, PMF.map_comp]; rfl

/-- Message-and-cache conditional entropy bridge from `virtualChannelPMF` to `jointChannelPMF`. -/
theorem condEntropyRVReal_virtual_msgCache_eq_joint {n m₁ m₂ : ℕ} {X Y C : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (U : MsgCache m₁ m₂ → X) (V : MsgCache m₁ m₂ → Y)
    (g : (Fin n → Bool) × (Fin n → Bool) → C) :
    condEntropyRVReal (fun ω : VirtualChannelSample n m₁ m₂ ↦ U ω.1)
        (fun ω : VirtualChannelSample n m₁ m₂ ↦ (V ω.1, g ω.2))
        (virtualChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      condEntropyRVReal
        (fun ω : JointChannelSample n m₁ m₂ ↦ U (ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂))
        (fun ω : JointChannelSample n m₁ m₂ ↦
          ((V (ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₁), ω.2.2.s₂))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  rw [virtualChannelPMF,
    ← condEntropyRVReal_indep_factor_right _ _ U g (fun a _ ↦ V a),
    condEntropyRVReal_indep_drop_right,
    condEntropyRVReal_joint_rx1_drop_s2 _ _ _ _ _ _ _ _ _ _ _ _
      (fun z ↦ U z.1) (fun z ↦ (V z.1, z.2)),
    condEntropyRVReal_indep_drop_right]

end VirtualChannelCoupling

end Papers.arxiv_2105_00323

end
