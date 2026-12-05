module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Romero, Alejandro Díaz-Caro, "A Note
   on Confluence in Typed Probabilistic Lambda Calculi", arXiv:2106.06633,
   https://arxiv.org/abs/2106.06633, DOI: https://doi.org/10.4204/EPTCS.357.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Tactic.NormNum

/-! # Probabilistic Rewriting Over Distributions

Abstract probabilistic rewriting on `PMF`, convex-combination distribution lifting following
Díaz-Caro & Martínez (2017) and Faggian (2019), Probabilistic Newman's Lemma (Section 2 of
`arXiv:2106.06633`), and confluence of deterministic reduction strategies (Section 3.1).

## Main definitions

* `halfPMF`: uniform `1/2`–`1/2` distribution on two elements.
* `BaseRel`: underlying non-probabilistic reduction relation of a `Term → PMF Term` step relation.
* `IsNormalDist`: distribution supported entirely on normal forms.
* `ConvexStep`: finite convex combination of identity and single-step reductions from one element.
* `DistStep`, `DistSteps`: single-step and multi-step reduction on `PMF α`.

## Main results

* `probabilistic_newman`: Probabilistic Newman's Lemma — strong normalization and local
  confluence at terms imply global confluence and unique normal-form distributions.
* `deterministic_strategy_confluent`: every deterministic (`Relator.RightUnique`) strategy on
  strongly normalizing terms is probabilistically confluent.
-/

public section

namespace Papers.arxiv_2106_06633

universe u v

section PMFHelpers

variable {α : Type u} {β : Type v} {γ : Type*}

/-- Pushforward of a `PMF` along a function, defined via `PMF.bind` and `PMF.pure`. -/
@[expose] noncomputable def pmfMap (f : α → β) (p : PMF α) : PMF β :=
  p.bind (PMF.pure ∘ f)

/-- Congruence of `PMF.bind` on the support of the distribution. -/
theorem pmfBind_congr {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hzero : p a = 0 := (PMF.apply_eq_zero_iff p a).mpr ha
    simp [hzero]

/-- Pointwise mass formula for `pmfMap`. -/
theorem pmfMap_apply [DecidableEq β] (f : α → β) (p : PMF α) (b : β) :
    pmfMap f p b = ∑' a, if b = f a then p a else 0 := by
  simp only [pmfMap, PMF.bind_apply, Function.comp_apply, PMF.pure_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases h : b = f a <;> simp [h]

/-- Pushing forward a Dirac distribution `PMF.pure a`. -/
@[simp] theorem pmfMap_pure (f : α → β) (a : α) :
    pmfMap f (PMF.pure a) = PMF.pure (f a) := by
  simp [pmfMap]

/-- Identity law for `pmfMap`. -/
@[simp] theorem pmfMap_id (p : PMF α) : pmfMap id p = p := by
  simp [pmfMap]

/-- Lambda-identity law for `pmfMap`. -/
@[simp] theorem pmfMap_id' (p : PMF α) : pmfMap (fun a ↦ a) p = p :=
  pmfMap_id p

/-- Congruence of `pmfMap` on the support of the distribution. -/
theorem pmfMap_congr {f g : α → β} {p : PMF α} (h : ∀ a ∈ p.support, f a = g a) :
    pmfMap f p = pmfMap g p := by
  simp only [pmfMap]
  exact pmfBind_congr fun a ha ↦ by simp [h a ha]

/-- Mapping a function that is constant on the support yields a Dirac distribution. -/
theorem pmfMap_const_of_support {f : α → β} {p : PMF α} {c : β}
    (h : ∀ a ∈ p.support, f a = c) : pmfMap f p = PMF.pure c := by
  simp only [pmfMap]
  calc
    p.bind (PMF.pure ∘ f) = p.bind (fun _ ↦ PMF.pure c) :=
      pmfBind_congr fun a ha ↦ by simp [h a ha]
    _ = PMF.pure c := by simp

/-- Commutativity of `PMF.bind` and `pmfMap` over two independent distributions. -/
theorem pmfBind_pmfMap_comm (μ₁ : PMF α) (μ₂ : PMF β) (f : α → β → γ) :
    μ₁.bind (fun a ↦ pmfMap (fun b ↦ f a b) μ₂) =
      μ₂.bind (fun b ↦ pmfMap (fun a ↦ f a b) μ₁) := by
  simp only [pmfMap, Function.comp_def]
  exact PMF.bind_comm μ₁ μ₂ (fun a b ↦ PMF.pure (f a b))

/-- Functoriality of `pmfMap`. -/
theorem pmfMap_comp (f : α → β) (g : β → γ) (p : PMF α) :
    pmfMap g (pmfMap f p) = pmfMap (g ∘ f) p := by
  simp [pmfMap, PMF.bind_bind, Function.comp_def]

/-- Associativity of `pmfMap` after `PMF.bind`. -/
theorem pmfMap_bind (p : PMF α) (f : α → PMF β) (g : β → γ) :
    pmfMap g (p.bind f) = p.bind (fun a ↦ pmfMap g (f a)) := by
  simp [pmfMap, PMF.bind_bind]

/-- Associativity of `PMF.bind` after `pmfMap`. -/
theorem bind_pmfMap (p : PMF α) (f : α → β) (g : β → PMF γ) :
    (pmfMap f p).bind g = p.bind (g ∘ f) := by
  simp [pmfMap, PMF.bind_bind, Function.comp_def]

/-- Support of `pmfMap f p`. -/
@[simp] theorem support_pmfMap (f : α → β) (p : PMF α) :
    (pmfMap f p).support = f '' p.support := by
  ext b
  simp only [pmfMap, PMF.mem_support_bind_iff, Function.comp_apply, PMF.mem_support_pure_iff,
    Set.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h.symm⟩⟩

/-- Membership in the support of `pmfMap f p`. -/
theorem mem_support_pmfMap_iff (f : α → β) (p : PMF α) (b : β) :
    b ∈ (pmfMap f p).support ↔ ∃ a ∈ p.support, f a = b := by
  rw [support_pmfMap, Set.mem_image]

/-- Construct a `PMF` on a `Fintype` from weights summing to `1`. -/
private noncomputable def pmfOfFintype [Fintype α] (f : α → ENNReal) (h : ∑ a, f a = 1) : PMF α :=
  ⟨f, by rw [← h]; exact hasSum_fintype f⟩

/-- Construct a `PMF` supported on a `Finset` from weights summing to `1`. -/
private noncomputable def pmfOfFinset (f : α → ENNReal) (s : Finset α)
    (h : ∑ a ∈ s, f a = 1) (h' : ∀ a ∉ s, f a = 0) : PMF α :=
  ⟨f, by rw [← h]; exact hasSum_sum_of_ne_finset_zero h'⟩

/-- Bernoulli distribution on `Bool` with parameter `p ≤ 1`. -/
noncomputable def bernoulliPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ cond b (p : ENNReal) (1 - (p : ENNReal)), by
    have hsum : ∑ b : Bool, cond b (p : ENNReal) (1 - (p : ENNReal)) = 1 := by
      rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      have hle : (p : ENNReal) ≤ 1 := by exact_mod_cast hp
      exact add_tsub_cancel_of_le hle
    convert hasSum_fintype (fun b : Bool ↦ cond b (p : ENNReal) (1 - (p : ENNReal)))
    exact hsum.symm⟩

/-- Pointwise mass of `bernoulliPMF`. -/
theorem bernoulliPMF_apply (p : NNReal) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = cond b (p : ENNReal) (1 - (p : ENNReal)) := by
  rfl

end PMFHelpers

section HalfPMF

variable {α : Type u} {β : Type v}

/-- Fair `1/2`–`1/2` distribution choosing between `a` and `b`. -/
@[expose] noncomputable def halfPMF (a b : α) : PMF α :=
  pmfMap (fun c ↦ cond c a b) (bernoulliPMF (1 / 2 : NNReal) (by norm_num))

/-- Pointwise mass formula for `halfPMF a b`. -/
theorem halfPMF_apply [DecidableEq α] (a b x : α) :
    halfPMF a b x = (if x = a then (1 / 2 : ENNReal) else 0) +
      (if x = b then (1 / 2 : ENNReal) else 0) := by
  rw [halfPMF, pmfMap_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, bernoulliPMF_apply]
  have h1 : ((1 / 2 : NNReal) : ENNReal) = (1 / 2 : ENNReal) := by norm_num
  have h2 : (1 : ENNReal) - (1 / 2 : ENNReal) = (1 / 2 : ENNReal) := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm]
  simp only [h1, h2]

/-- Mass of `halfPMF a b` at `a` when `a ≠ b`. -/
theorem halfPMF_apply_left {a b : α} (hab : a ≠ b) :
    halfPMF a b a = (1 / 2 : ENNReal) := by
  classical
  simp [halfPMF_apply, hab]

/-- Mass of `halfPMF a b` at `b` when `a ≠ b`. -/
theorem halfPMF_apply_right {a b : α} (hab : a ≠ b) :
    halfPMF a b b = (1 / 2 : ENNReal) := by
  classical
  simp [halfPMF_apply, Ne.symm hab]

/-- `halfPMF a a = PMF.pure a`. -/
@[simp] theorem halfPMF_self (a : α) : halfPMF a a = PMF.pure a := by
  classical
  ext x
  by_cases h : x = a
  · subst h
    simp [halfPMF_apply, ENNReal.inv_two_add_inv_two]
  · simp [halfPMF_apply, h]

/-- Support of `halfPMF a b` is `{a, b}`. -/
@[simp] theorem support_halfPMF (a b : α) : (halfPMF a b).support = {a, b} := by
  classical
  ext x
  rw [PMF.mem_support_iff, halfPMF_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : x = b <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- `halfPMF a b` has finite support. -/
theorem halfPMF_support_finite (a b : α) : (halfPMF a b).support.Finite := by
  rw [support_halfPMF]
  exact Set.toFinite _

/-- Mapping a function over `halfPMF a b` gives `halfPMF (f a) (f b)`. -/
@[simp] theorem map_halfPMF (f : α → β) (a b : α) :
    pmfMap f (halfPMF a b) = halfPMF (f a) (f b) := by
  simp only [halfPMF, pmfMap_comp]
  congr 1
  ext c
  cases c <;> rfl

/-- `halfPMF` is symmetric. -/
theorem halfPMF_comm (a b : α) : halfPMF a b = halfPMF b a := by
  classical
  ext x
  rw [halfPMF_apply, halfPMF_apply, add_comm]

/-- A `halfPMF` on distinct elements is never equal to a Dirac distribution. -/
theorem halfPMF_ne_pure {a b c : α} (hab : a ≠ b) : halfPMF a b ≠ PMF.pure c := by
  intro h
  have hsupp := congrArg PMF.support h
  rw [support_halfPMF, PMF.support_pure] at hsupp
  have ha : a = c := by
    have : a ∈ ({c} : Set α) := hsupp ▸ Set.mem_insert a {b}
    exact Set.mem_singleton_iff.mp this
  have hb : b = c := by
    have : b ∈ ({c} : Set α) := hsupp ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    exact Set.mem_singleton_iff.mp this
  exact hab (ha.trans hb.symm)

/-- Two `halfPMF` distributions are equal iff they have the same unordered pair of endpoints. -/
theorem halfPMF_eq_halfPMF_iff {a b c d : α} :
    halfPMF a b = halfPMF c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hsupp := congrArg PMF.support h
    rw [support_halfPMF, support_halfPMF] at hsupp
    have ha : a = c ∨ a = d := by
      have : a ∈ ({c, d} : Set α) := hsupp ▸ Set.mem_insert a {b}
      simpa using this
    have hb : b = c ∨ b = d := by
      have : b ∈ ({c, d} : Set α) := hsupp ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
      simpa using this
    have hc : c = a ∨ c = b := by
      have : c ∈ ({a, b} : Set α) := hsupp.symm ▸ Set.mem_insert c {d}
      simpa using this
    have hd : d = a ∨ d = b := by
      have : d ∈ ({a, b} : Set α) := hsupp.symm ▸ Set.mem_insert_of_mem c (Set.mem_singleton d)
      simpa using this
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hd with hd | hd <;> exact Or.inl ⟨rfl, hd.symm⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hc with hc | hc <;> exact Or.inl ⟨hc.symm, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact halfPMF_comm a b

/-- Binding a function over `halfPMF a b` averages `f a` and `f b`. -/
theorem bind_halfPMF_apply (a b : α) (f : α → PMF β) (y : β) :
    ((halfPMF a b).bind f) y = (1 / 2 : ENNReal) * f a y + (1 / 2 : ENNReal) * f b y := by
  rw [halfPMF, bind_pmfMap, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Function.comp_apply, Bool.cond_true, Bool.cond_false, bernoulliPMF_apply]
  have h1 : ((1 / 2 : NNReal) : ENNReal) = (1 / 2 : ENNReal) := by norm_num
  have h2 : (1 : ENNReal) - (1 / 2 : ENNReal) = (1 / 2 : ENNReal) := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm]
  simp only [h1, h2]

end HalfPMF

section DistRewriting

variable {α : Type u} {β : Type v}

/-- Underlying term-to-term reduction relation of a probabilistic step relation `Step`. -/
@[expose] def BaseRel (Step : α → PMF α → Prop) (a b : α) : Prop :=
  ∃ μ, Step a μ ∧ b ∈ μ.support

/-- A distribution is in normal form if every element in its support is `BaseRel Step`-normal. -/
@[expose] def IsNormalDist (Step : α → PMF α → Prop) (D : PMF α) : Prop :=
  ∀ a ∈ D.support, Relation.Normal (BaseRel Step) a

/-- An element is `BaseRel Step`-normal iff it has no outgoing `Step` transition. -/
theorem normal_baseRel_iff (Step : α → PMF α → Prop) (a : α) :
    Relation.Normal (BaseRel Step) a ↔ ∀ μ, ¬ Step a μ := by
  rw [Relation.normal_iff]
  constructor
  · intro h μ hstep
    obtain ⟨b, hb⟩ := μ.support_nonempty
    exact h b ⟨μ, hstep, hb⟩
  · rintro h b ⟨μ, hstep, _⟩
    exact h μ hstep

/-- One-step convex lifting from a single element `a`: a finite convex combination of
`PMF.pure a` and single-step reducts `μ` with `Step a μ`. -/
@[expose] def ConvexStep (Step : α → PMF α → Prop) (a : α) (ν : PMF α) : Prop :=
  ∃ (n : ℕ) (w : PMF (Fin n)) (μ : Fin n → PMF α),
    (∀ i ∈ w.support, μ i = PMF.pure a ∨ Step a (μ i)) ∧ ν = w.bind μ

/-- Reflexivity of `ConvexStep`. -/
theorem ConvexStep.refl (Step : α → PMF α → Prop) (a : α) :
    ConvexStep Step a (PMF.pure a) :=
  ⟨1, PMF.pure 0, fun _ ↦ PMF.pure a, fun _ _ ↦ Or.inl rfl, by simp⟩

/-- Lifting a single `Step a μ` into `ConvexStep`. -/
theorem ConvexStep.single {Step : α → PMF α → Prop} {a : α} {μ : PMF α} (h : Step a μ) :
    ConvexStep Step a μ :=
  ⟨1, PMF.pure 0, fun _ ↦ μ, fun _ _ ↦ Or.inr h, by simp⟩

/-- `ConvexStep` is closed under finite convex combinations (`PMF.bind` over `Fin n`). -/
theorem ConvexStep.bind_fin {Step : α → PMF α → Prop} {a : α} {n : ℕ}
    (w : PMF (Fin n)) (ν : Fin n → PMF α)
    (hν : ∀ i ∈ w.support, ConvexStep Step a (ν i)) :
    ConvexStep Step a (w.bind ν) := by
  classical
  have hex : ∀ i : Fin n, ∃ (m : ℕ) (u : PMF (Fin m)) (ρ : Fin m → PMF α),
      (i ∈ w.support → (∀ j ∈ u.support, ρ j = PMF.pure a ∨ Step a (ρ j)) ∧ ν i = u.bind ρ) := by
    intro i
    by_cases hi : i ∈ w.support
    · obtain ⟨m, u, ρ, h1, h2⟩ := hν i hi
      exact ⟨m, u, ρ, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨1, PMF.pure 0, fun _ ↦ PMF.pure a, fun h ↦ absurd h hi⟩
  choose m u ρ hspec using hex
  let e : (Σ i : Fin n, Fin (m i)) ≃ Fin (Fintype.card (Σ i : Fin n, Fin (m i))) :=
    Fintype.equivFin _
  let wFlat : PMF (Fin (Fintype.card (Σ i : Fin n, Fin (m i)))) :=
    pmfMap e (w.bind (fun i ↦ pmfMap (fun j ↦ (⟨i, j⟩ : Σ i : Fin n, Fin (m i))) (u i)))
  let ρFlat : Fin (Fintype.card (Σ i : Fin n, Fin (m i))) → PMF α :=
    fun k ↦ ρ (e.symm k).1 (e.symm k).2
  refine ⟨_, wFlat, ρFlat, ?_, ?_⟩
  · intro k hk
    simp only [wFlat, mem_support_pmfMap_iff, PMF.mem_support_bind_iff] at hk
    obtain ⟨⟨i, j⟩, ⟨i', hi', j', hj', hij⟩, rfl⟩ := hk
    have hEq : (⟨i', j'⟩ : Σ i : Fin n, Fin (m i)) = ⟨i, j⟩ := hij
    cases hEq
    have hρ : ρFlat (e ⟨i, j⟩) = ρ i j := by
      dsimp only [ρFlat]
      rw [Equiv.symm_apply_apply]
    rw [hρ]
    exact (hspec i hi').1 j hj'
  · simp only [wFlat, bind_pmfMap, Function.comp_def, PMF.bind_bind]
    refine pmfBind_congr (fun i hi ↦ ?_)
    rw [(hspec i hi).2]
    refine pmfBind_congr (fun j _ ↦ ?_)
    dsimp only [ρFlat]
    rw [Equiv.symm_apply_apply]

/-- `ConvexStep` is closed under finitely-supported `PMF.bind` over an arbitrary index type. -/
theorem ConvexStep.bind_finite {Step : α → PMF α → Prop} {a : α} {ι : Type*}
    (w : PMF ι) (hw : w.support.Finite) (ν : ι → PMF α)
    (hν : ∀ i ∈ w.support, ConvexStep Step a (ν i)) :
    ConvexStep Step a (w.bind ν) := by
  classical
  let s : Finset ι := hw.toFinset
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  have hsum : ∑ k : Fin s.card, w (e.symm k).1 = 1 := by
    rw [Equiv.sum_comp e.symm (fun x : s ↦ w x.1)]
    rw [Finset.sum_coe_sort s (fun x ↦ w x)]
    have htsum : ∑ x ∈ s, w x = ∑' x, w x := by
      refine (tsum_eq_sum fun x hx ↦ ?_).symm
      rw [PMF.apply_eq_zero_iff]
      intro hmem
      exact hx (hw.mem_toFinset.mpr hmem)
    rw [htsum, PMF.tsum_coe]
  let wFin : PMF (Fin s.card) := pmfOfFintype (fun k ↦ w (e.symm k).1) hsum
  let νFin : Fin s.card → PMF α := fun k ↦ ν (e.symm k).1
  have hEq : w.bind ν = wFin.bind νFin := by
    ext y
    rw [PMF.bind_apply, PMF.bind_apply]
    have htsum : (∑' x, w x * ν x y) = ∑ x ∈ s, w x * ν x y := by
      refine tsum_eq_sum fun x hx ↦ ?_
      have hwx : w x = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hmem
        exact hx (hw.mem_toFinset.mpr hmem)
      simp [hwx]
    rw [htsum, tsum_fintype, ← Finset.sum_coe_sort s (fun x ↦ w x * ν x y),
      ← Equiv.sum_comp e.symm (fun x : s ↦ w x.1 * ν x.1 y)]
    rfl
  rw [hEq]
  refine ConvexStep.bind_fin wFin νFin fun k hk ↦ ?_
  have hne : w (e.symm k).1 ≠ 0 := (PMF.mem_support_iff wFin k).mp hk
  exact hν (e.symm k).1 ((PMF.mem_support_iff w _).mpr hne)

/-- Any element in the support of a `ConvexStep` target is either `a` or a `BaseRel` reduct. -/
theorem ConvexStep.mem_support_baseRel {Step : α → PMF α → Prop} {a b : α} {ν : PMF α}
    (h : ConvexStep Step a ν) (hb : b ∈ ν.support) :
    b = a ∨ BaseRel Step a b := by
  obtain ⟨n, w, μ, hμ, rfl⟩ := h
  rw [PMF.mem_support_bind_iff] at hb
  obtain ⟨i, hi, hbi⟩ := hb
  rcases hμ i hi with hEq | hstep
  · rw [hEq, PMF.mem_support_pure_iff] at hbi
    exact Or.inl hbi
  · exact Or.inr ⟨μ i, hstep, hbi⟩

/-- If `a` is normal, its only `ConvexStep` target is `PMF.pure a`. -/
theorem ConvexStep.eq_pure_of_normal {Step : α → PMF α → Prop} {a : α} {ν : PMF α}
    (hn : Relation.Normal (BaseRel Step) a) (h : ConvexStep Step a ν) :
    ν = PMF.pure a := by
  obtain ⟨n, w, μ, hμ, rfl⟩ := h
  have hall : ∀ i ∈ w.support, μ i = PMF.pure a := by
    intro i hi
    rcases hμ i hi with hEq | hstep
    · exact hEq
    · exact ((normal_baseRel_iff Step a).mp hn (μ i) hstep).elim
  calc
    w.bind μ = w.bind (fun _ ↦ PMF.pure a) := pmfBind_congr hall
    _ = PMF.pure a := by simp

/-- If every `Step` outcome has finite support, so does every `ConvexStep` outcome. -/
theorem ConvexStep.support_finite {Step : α → PMF α → Prop}
    (hfin : ∀ a μ, Step a μ → μ.support.Finite) {a : α} {ν : PMF α}
    (h : ConvexStep Step a ν) : ν.support.Finite := by
  obtain ⟨n, w, μ, hμ, rfl⟩ := h
  rw [PMF.support_bind]
  refine Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ ?_
  rcases hμ i hi with hEq | hstep
  · rw [hEq, PMF.support_pure]
    exact Set.finite_singleton a
  · exact hfin a (μ i) hstep

/-- One-step distribution reduction: apply a `ConvexStep` kernel pointwise on `D.support`. -/
@[expose] def DistStep (Step : α → PMF α → Prop) (D D' : PMF α) : Prop :=
  ∃ κ : α → PMF α, (∀ a ∈ D.support, ConvexStep Step a (κ a)) ∧ D' = D.bind κ

/-- Multi-step distribution reduction: reflexive-transitive closure of `DistStep`. -/
abbrev DistSteps (Step : α → PMF α → Prop) : PMF α → PMF α → Prop :=
  Relation.ReflTransGen (DistStep Step)

/-- `DistStep` is reflexive. -/
theorem DistStep.refl (Step : α → PMF α → Prop) (D : PMF α) : DistStep Step D D :=
  ⟨PMF.pure, fun a _ ↦ ConvexStep.refl Step a, by simp⟩

/-- A single term step `Step a μ` yields `DistStep Step (PMF.pure a) μ`. -/
theorem DistStep.single {Step : α → PMF α → Prop} {a : α} {μ : PMF α} (h : Step a μ) :
    DistStep Step (PMF.pure a) μ :=
  ⟨fun _ ↦ μ, fun _ hb ↦ by
    rw [PMF.mem_support_pure_iff] at hb
    subst hb
    exact ConvexStep.single h, by simp⟩

/-- A single term step `Step a μ` yields `DistSteps Step (PMF.pure a) μ`. -/
theorem DistSteps.single {Step : α → PMF α → Prop} {a : α} {μ : PMF α} (h : Step a μ) :
    DistSteps Step (PMF.pure a) μ :=
  Relation.ReflTransGen.single (DistStep.single h)

/-- `DistStep` from `PMF.pure a` is equivalent to `ConvexStep`. -/
theorem distStep_pure_iff (Step : α → PMF α → Prop) (a : α) (D' : PMF α) :
    DistStep Step (PMF.pure a) D' ↔ ConvexStep Step a D' := by
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    simpa using hκ a (by simp)
  · intro h
    exact ⟨fun _ ↦ D', fun x hx ↦ by
      rw [PMF.mem_support_pure_iff] at hx
      subst hx
      exact h, by simp⟩

/-- Normal distributions are fixed points of `DistStep`. -/
theorem DistStep.eq_of_normal {Step : α → PMF α → Prop} {D D' : PMF α}
    (hn : IsNormalDist Step D) (h : DistStep Step D D') : D' = D := by
  obtain ⟨κ, hκ, rfl⟩ := h
  calc
    D.bind κ = D.bind PMF.pure :=
      pmfBind_congr fun a ha ↦ (hκ a ha).eq_pure_of_normal (hn a ha)
    _ = D := by simp

/-- Normal distributions are fixed points of `DistSteps`. -/
theorem DistSteps.eq_of_normal {Step : α → PMF α → Prop} {D D' : PMF α}
    (hn : IsNormalDist Step D) (h : DistSteps Step D D') : D' = D := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact hstep.eq_of_normal hn

/-- `DistStep` preserves finite support whenever `Step` has finite support. -/
theorem DistStep.support_finite {Step : α → PMF α → Prop}
    (hfin : ∀ a μ, Step a μ → μ.support.Finite) {D D' : PMF α}
    (hD : D.support.Finite) (h : DistStep Step D D') : D'.support.Finite := by
  obtain ⟨κ, hκ, rfl⟩ := h
  rw [PMF.support_bind]
  exact hD.biUnion fun a ha ↦ (hκ a ha).support_finite hfin

/-- `DistSteps` preserves finite support whenever `Step` has finite support. -/
theorem DistSteps.support_finite {Step : α → PMF α → Prop}
    (hfin : ∀ a μ, Step a μ → μ.support.Finite) {D D' : PMF α}
    (hD : D.support.Finite) (h : DistSteps Step D D') : D'.support.Finite := by
  induction h with
  | refl => exact hD
  | tail _ hstep ih => exact hstep.support_finite hfin ih

/-- Every element in the support of a `DistStep` target is reachable in `≤ 1` `BaseRel` step. -/
theorem DistStep.mem_support_reachable {Step : α → PMF α → Prop} {D D' : PMF α}
    (h : DistStep Step D D') {b : α} (hb : b ∈ D'.support) :
    ∃ a ∈ D.support, b = a ∨ BaseRel Step a b := by
  obtain ⟨κ, hκ, rfl⟩ := h
  rw [PMF.mem_support_bind_iff] at hb
  obtain ⟨a, ha, hba⟩ := hb
  exact ⟨a, ha, (hκ a ha).mem_support_baseRel hba⟩

/-- Every element in the support of a `DistSteps` target is reachable by `BaseRel` steps. -/
theorem DistSteps.mem_support_reachable {Step : α → PMF α → Prop} {D D' : PMF α}
    (h : DistSteps Step D D') {b : α} (hb : b ∈ D'.support) :
    ∃ a ∈ D.support, Relation.ReflTransGen (BaseRel Step) a b := by
  induction h generalizing b with
  | refl => exact ⟨b, hb, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨c, hc, hcb⟩ := hstep.mem_support_reachable hb
    obtain ⟨a, ha, hac⟩ := ih hc
    rcases hcb with rfl | hcb
    · exact ⟨a, ha, hac⟩
    · exact ⟨a, ha, hac.tail hcb⟩

/-- `DistStep` preserves any predicate closed under `BaseRel`. -/
theorem DistStep.preserves_pred {Step : α → PMF α → Prop} {P : α → Prop}
    (hP : ∀ a b, P a → BaseRel Step a b → P b) {D D' : PMF α}
    (hD : ∀ a ∈ D.support, P a) (h : DistStep Step D D') :
    ∀ b ∈ D'.support, P b := by
  intro b hb
  obtain ⟨a, ha, rfl | hab⟩ := h.mem_support_reachable hb
  · exact hD b ha
  · exact hP a b (hD a ha) hab

/-- `DistSteps` preserves any predicate closed under `BaseRel`. -/
theorem DistSteps.preserves_pred {Step : α → PMF α → Prop} {P : α → Prop}
    (hP : ∀ a b, P a → BaseRel Step a b → P b) {D D' : PMF α}
    (hD : ∀ a ∈ D.support, P a) (h : DistSteps Step D D') :
    ∀ b ∈ D'.support, P b := by
  induction h with
  | refl => exact hD
  | tail _ hstep ih => exact hstep.preserves_pred hP ih

/-- Decomposition of `DistStep` through `PMF.bind`. -/
theorem DistStep.bind_decomp {Step : α → PMF α → Prop} {ι : Type*}
    {D : PMF ι} {g : ι → PMF α} {E : PMF α}
    (h : DistStep Step (D.bind g) E) :
    ∃ g' : ι → PMF α, (∀ i ∈ D.support, DistStep Step (g i) (g' i)) ∧ E = D.bind g' := by
  obtain ⟨κ, hκ, rfl⟩ := h
  refine ⟨fun i ↦ (g i).bind κ, ?_, PMF.bind_bind D g κ⟩
  intro i hi
  refine ⟨κ, fun a ha ↦ hκ a ?_, rfl⟩
  rw [PMF.mem_support_bind_iff]
  exact ⟨i, hi, ha⟩

/-- Decomposition of `k`-step `DistStep` through `PMF.bind`. -/
theorem relatesInSteps_distStep_bind_decomp {Step : α → PMF α → Prop} {ι : Type*} :
    ∀ {k : ℕ} {D : PMF ι} {g : ι → PMF α} {E : PMF α},
      Relation.RelatesInSteps (DistStep Step) (D.bind g) E k →
      ∃ g' : ι → PMF α,
        (∀ i ∈ D.support, Relation.RelatesInSteps (DistStep Step) (g i) (g' i) k) ∧
        E = D.bind g'
  | 0, D, g, E, h => by
    cases h
    exact ⟨g, fun i _ ↦ .refl (g i), rfl⟩
  | k + 1, D, g, E, h => by
    cases h with
    | tail _ mid _ hinit hlast =>
      obtain ⟨g₁, hg₁, rfl⟩ := relatesInSteps_distStep_bind_decomp hinit
      obtain ⟨g₂, hg₂, rfl⟩ := hlast.bind_decomp
      exact ⟨g₂, fun i hi ↦ .tail _ _ _ k (hg₁ i hi) (hg₂ i hi), rfl⟩

/-- Decomposition of `DistSteps` through `PMF.bind`. -/
theorem DistSteps.bind_decomp {Step : α → PMF α → Prop} {ι : Type*}
    {D : PMF ι} {g : ι → PMF α} {E : PMF α}
    (h : DistSteps Step (D.bind g) E) :
    ∃ g' : ι → PMF α, (∀ i ∈ D.support, DistSteps Step (g i) (g' i)) ∧ E = D.bind g' := by
  obtain ⟨k, hk⟩ := h.relatesInSteps
  obtain ⟨g', hg', rfl⟩ := relatesInSteps_distStep_bind_decomp hk
  exact ⟨g', fun i hi ↦ (hg' i hi).reflTransGen, rfl⟩

/-- Compatibility of `DistStep` with finitely-supported `PMF.bind` (convex closure). -/
theorem DistStep.bind_right {Step : α → PMF α → Prop} {ι : Type*}
    {w : PMF ι} (hw : w.support.Finite) {f g : ι → PMF α}
    (h : ∀ i ∈ w.support, DistStep Step (f i) (g i)) :
    DistStep Step (w.bind f) (w.bind g) := by
  classical
  have hκex : ∀ i : ι, ∃ κ : α → PMF α,
      i ∈ w.support → (∀ a ∈ (f i).support, ConvexStep Step a (κ a)) ∧ g i = (f i).bind κ := by
    intro i
    by_cases hi : i ∈ w.support
    · obtain ⟨κ, h1, h2⟩ := h i hi
      exact ⟨κ, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨PMF.pure, fun h' ↦ absurd h' hi⟩
  choose κ hκ using hκex
  let s : Finset ι := hw.toFinset
  let M : α → ENNReal := fun a ↦ (w.bind f) a
  have hM_eq : ∀ a, M a = ∑ i ∈ s, w i * f i a := by
    intro a
    simp only [M, PMF.bind_apply]
    refine tsum_eq_sum fun i hi ↦ ?_
    have hwi : w i = 0 := by
      rw [PMF.apply_eq_zero_iff]
      intro hmem
      exact hi (hw.mem_toFinset.mpr hmem)
    simp [hwi]
  have hM_ne_top : ∀ a, M a ≠ ⊤ := fun a ↦ PMF.apply_ne_top (w.bind f) a
  let u : (a : α) → a ∈ (w.bind f).support → PMF ι := fun a ha ↦
    pmfOfFinset (fun i ↦ w i * f i a / M a) s
      (by
        have hpos : M a ≠ 0 := (PMF.mem_support_iff (w.bind f) a).mp ha
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← hM_eq a, ← div_eq_mul_inv]
        exact ENNReal.div_self hpos (hM_ne_top a))
      (fun i hi ↦ by
        have hwi : w i = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hmem
          exact hi (hw.mem_toFinset.mpr hmem)
        simp [hwi])
  let κComb : α → PMF α := fun a ↦
    if ha : a ∈ (w.bind f).support then (u a ha).bind (fun i ↦ κ i a) else PMF.pure a
  refine ⟨κComb, ?_, ?_⟩
  · intro a ha
    simp only [κComb, ha, ↓reduceDIte]
    have hufin : (u a ha).support.Finite := by
      refine Set.Finite.subset s.finite_toSet ?_
      intro i hi
      by_contra hns
      have hwi : w i = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hmem
        exact hns (hw.mem_toFinset.mpr hmem)
      have hzero : u a ha i = 0 := by
        change w i * f i a / M a = 0
        simp [hwi]
      exact (PMF.mem_support_iff (u a ha) i).mp hi hzero
    refine ConvexStep.bind_finite (u a ha) hufin (fun i ↦ κ i a) ?_
    intro i hi
    have hne : w i * f i a / M a ≠ 0 := (PMF.mem_support_iff (u a ha) i).mp hi
    have hwi : i ∈ w.support := by
      rw [PMF.mem_support_iff]
      intro hzero
      exact hne (by simp [hzero])
    have hfa : a ∈ (f i).support := by
      rw [PMF.mem_support_iff]
      intro hzero
      exact hne (by simp [hzero])
    exact (hκ i hwi).1 a hfa
  · ext y
    rw [PMF.bind_apply, PMF.bind_apply]
    have hterm : ∀ a, (w.bind f) a * κComb a y = ∑ i ∈ s, w i * (f i a * κ i a y) := by
      intro a
      by_cases ha : a ∈ (w.bind f).support
      · have hpos : M a ≠ 0 := (PMF.mem_support_iff (w.bind f) a).mp ha
        simp only [κComb, ha, ↓reduceDIte, PMF.bind_apply]
        have hts : (∑' i, u a ha i * κ i a y) = ∑ i ∈ s, (w i * f i a / M a) * κ i a y := by
          refine tsum_eq_sum fun i hi ↦ ?_
          have hwi : w i = 0 := by
            rw [PMF.apply_eq_zero_iff]
            intro hmem
            exact hi (hw.mem_toFinset.mpr hmem)
          have hzero : u a ha i = 0 := by
            change w i * f i a / M a = 0
            simp [hwi]
          simp [hzero]
        rw [hts, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcancel : M a * (w i * f i a / M a) = w i * f i a := by
          rw [mul_comm (M a), ENNReal.div_mul_cancel hpos (hM_ne_top a)]
        calc
          M a * ((w i * f i a / M a) * κ i a y)
              = (M a * (w i * f i a / M a)) * κ i a y := (mul_assoc _ _ _).symm
          _ = (w i * f i a) * κ i a y := by rw [hcancel]
          _ = w i * (f i a * κ i a y) := mul_assoc _ _ _
      · have hzero : M a = 0 := (PMF.apply_eq_zero_iff (w.bind f) a).mpr ha
        have hsum0 : ∑ i ∈ s, w i * f i a = 0 := by rw [← hM_eq a, hzero]
        have heach0 : ∀ i ∈ s, w i * f i a = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum0)
        calc
          (w.bind f) a * κComb a y = 0 := by simp [show (w.bind f) a = 0 from hzero]
          _ = ∑ i ∈ s, w i * (f i a * κ i a y) := by
            symm
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [← mul_assoc, heach0 i hi, zero_mul]
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    have htsum_g : (∑' i, w i * g i y) = ∑ i ∈ s, w i * g i y := by
      refine tsum_eq_sum fun i hi ↦ ?_
      have hwi : w i = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hmem
        exact hi (hw.mem_toFinset.mpr hmem)
      simp [hwi]
    rw [htsum_g]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hwi : i ∈ w.support := hw.mem_toFinset.mp hi
    rw [(hκ i hwi).2, PMF.bind_apply, ENNReal.tsum_mul_left]

/-- Padding a `RelatesInSteps (DistStep Step)` derivation using reflexivity. -/
theorem relatesInSteps_distStep_mono {Step : α → PMF α → Prop} {k m : ℕ} {D E : PMF α}
    (hkm : k ≤ m) (h : Relation.RelatesInSteps (DistStep Step) D E k) :
    Relation.RelatesInSteps (DistStep Step) D E m := by
  induction hkm with
  | refl => exact h
  | @step m' _ ih => exact .tail D E E m' ih (DistStep.refl Step E)

/-- Compatibility of `k`-step `DistStep` with finitely-supported `PMF.bind`. -/
theorem relatesInSteps_distStep_bind_right {Step : α → PMF α → Prop} {ι : Type*}
    {w : PMF ι} (hw : w.support.Finite) :
    ∀ {k : ℕ} {f g : ι → PMF α},
      (∀ i ∈ w.support, Relation.RelatesInSteps (DistStep Step) (f i) (g i) k) →
      Relation.RelatesInSteps (DistStep Step) (w.bind f) (w.bind g) k
  | 0, f, g, h => by
    have heq : w.bind f = w.bind g := pmfBind_congr fun i hi ↦ (h i hi).zero
    rw [heq]
    exact .refl _
  | k + 1, f, g, h => by
    classical
    have hsplit : ∀ {X Y : PMF α}, Relation.RelatesInSteps (DistStep Step) X Y (k + 1) →
        ∃ mid, Relation.RelatesInSteps (DistStep Step) X mid k ∧ DistStep Step mid Y := by
      intro X Y hXY
      match hXY with
      | .tail _ mid _ _ hinit hlast => exact ⟨mid, hinit, hlast⟩
    have hex : ∀ i : ι, ∃ hMid : PMF α,
        i ∈ w.support →
          Relation.RelatesInSteps (DistStep Step) (f i) hMid k ∧ DistStep Step hMid (g i) := by
      intro i
      by_cases hi : i ∈ w.support
      · obtain ⟨mid, hinit, hlast⟩ := hsplit (h i hi)
        exact ⟨mid, fun _ ↦ ⟨hinit, hlast⟩⟩
      · exact ⟨f i, fun h' ↦ absurd h' hi⟩
    choose mid hmid using hex
    have h1 : Relation.RelatesInSteps (DistStep Step) (w.bind f) (w.bind mid) k :=
      relatesInSteps_distStep_bind_right hw fun i hi ↦ (hmid i hi).1
    have h2 : DistStep Step (w.bind mid) (w.bind g) :=
      DistStep.bind_right hw fun i hi ↦ (hmid i hi).2
    exact .tail _ _ _ k h1 h2

/-- Compatibility of `DistSteps` with finitely-supported `PMF.bind`. -/
theorem DistSteps.bind_right {Step : α → PMF α → Prop} {ι : Type*}
    {w : PMF ι} (hw : w.support.Finite) {f g : ι → PMF α}
    (h : ∀ i ∈ w.support, DistSteps Step (f i) (g i)) :
    DistSteps Step (w.bind f) (w.bind g) := by
  classical
  have hk : ∀ i : ι, ∃ k : ℕ,
      i ∈ w.support → Relation.RelatesInSteps (DistStep Step) (f i) (g i) k := by
    intro i
    by_cases hi : i ∈ w.support
    · obtain ⟨k, hk⟩ := (h i hi).relatesInSteps
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h' ↦ absurd h' hi⟩
  choose k hk using hk
  let K : ℕ := hw.toFinset.sup k
  refine (relatesInSteps_distStep_bind_right (k := K) hw fun i hi ↦ ?_).reflTransGen
  have hle : k i ≤ K := Finset.le_sup (f := k) (hw.mem_toFinset.mpr hi)
  exact relatesInSteps_distStep_mono hle (hk i hi)

/-- Lifting pointwise `DistSteps` from `pmfMap f w` to `w.bind g`. -/
theorem DistSteps.pmfMap_to_bind {Step : α → PMF α → Prop} {ι : Type*}
    {w : PMF ι} (hw : w.support.Finite) {f : ι → α} {g : ι → PMF α}
    (h : ∀ i ∈ w.support, DistSteps Step (PMF.pure (f i)) (g i)) :
    DistSteps Step (pmfMap f w) (w.bind g) :=
  DistSteps.bind_right hw (f := PMF.pure ∘ f) (g := g) h

/-- Lifting pointwise `DistSteps` from `pmfMap f w` to `pmfMap g w`. -/
theorem DistSteps.pmfMap_to_pmfMap {Step : α → PMF α → Prop} {ι : Type*}
    {w : PMF ι} (hw : w.support.Finite) {f g : ι → α}
    (h : ∀ i ∈ w.support, DistSteps Step (PMF.pure (f i)) (PMF.pure (g i))) :
    DistSteps Step (pmfMap f w) (pmfMap g w) :=
  DistSteps.bind_right hw (f := PMF.pure ∘ f) (g := PMF.pure ∘ g) h

/-- `ConvexStep` is preserved under a map `φ` preserving `Step`. -/
theorem ConvexStep.map {Step₁ : α → PMF α → Prop} {Step₂ : β → PMF β → Prop}
    (φ : α → β) {a : α} {ν : PMF α}
    (hφ : ∀ μ, Step₁ a μ → Step₂ (φ a) (pmfMap φ μ))
    (h : ConvexStep Step₁ a ν) :
    ConvexStep Step₂ (φ a) (pmfMap φ ν) := by
  obtain ⟨n, w, μ, hμ, rfl⟩ := h
  refine ⟨n, w, fun i ↦ pmfMap φ (μ i), ?_, pmfMap_bind w μ φ⟩
  intro i hi
  rcases hμ i hi with hEq | hstep
  · left
    dsimp only
    rw [hEq, pmfMap_pure]
  · right
    exact hφ (μ i) hstep

/-- `DistStep` is preserved under a map `φ` preserving `Step` on `D.support`. -/
theorem DistStep.map {Step₁ : α → PMF α → Prop} {Step₂ : β → PMF β → Prop}
    (φ : α → β) {D D' : PMF α} (hD : D.support.Finite)
    (hφ : ∀ a ∈ D.support, ∀ μ, Step₁ a μ → Step₂ (φ a) (pmfMap φ μ))
    (h : DistStep Step₁ D D') :
    DistStep Step₂ (pmfMap φ D) (pmfMap φ D') := by
  obtain ⟨κ, hκ, rfl⟩ := h
  rw [pmfMap, pmfMap_bind]
  refine DistStep.bind_right hD fun a ha ↦ ?_
  rw [Function.comp_apply, distStep_pure_iff]
  exact (hκ a ha).map φ (hφ a ha)

/-- `DistSteps` is preserved under a map `φ` preserving `Step` on a `BaseRel`-closed set `P`. -/
theorem DistSteps.map {Step₁ : α → PMF α → Prop} {Step₂ : β → PMF β → Prop}
    {P : α → Prop} (hP : ∀ a b, P a → BaseRel Step₁ a b → P b)
    (hfin : ∀ a μ, Step₁ a μ → μ.support.Finite)
    (φ : α → β)
    (hφ : ∀ a, P a → ∀ μ, Step₁ a μ → Step₂ (φ a) (pmfMap φ μ))
    {D D' : PMF α} (hD : D.support.Finite) (hDP : ∀ a ∈ D.support, P a)
    (h : DistSteps Step₁ D D') :
    DistSteps Step₂ (pmfMap φ D) (pmfMap φ D') := by
  induction h with
  | refl => exact .refl
  | @tail B C hAB hBC ih =>
    have hBfin : B.support.Finite := DistSteps.support_finite hfin hD hAB
    have hBP : ∀ a ∈ B.support, P a := DistSteps.preserves_pred hP hDP hAB
    exact ih.tail (hBC.map φ hBfin (fun a ha ↦ hφ a (hBP a ha)))

/-! ### Probabilistic Newman's Lemma -/

/-- Auxiliary property: `a` has a normal-form distribution `N` reachable from every reduct `D`. -/
private def HasUniqueNF (Step : α → PMF α → Prop) (a : α) : Prop :=
  ∃ N : PMF α,
    IsNormalDist Step N ∧
    DistSteps Step (PMF.pure a) N ∧
    (∀ D, DistSteps Step (PMF.pure a) D → DistSteps Step D N)

/-- **Probabilistic Newman's Lemma (per-term unique normal form)** (Section 2, citing DCM17):
on a `BaseRel`-closed strongly normalizing set `P` where `Step` has finite supports and is
locally confluent at terms, every `a` with `P a` has a unique normal-form distribution `N`
reachable from every distribution `D` derived from `PMF.pure a`. -/
theorem probabilistic_newman_unique_nf {Step : α → PMF α → Prop}
    {P : α → Prop}
    (hP : ∀ a b, P a → BaseRel Step a b → P b)
    (hfin : ∀ a μ, Step a μ → μ.support.Finite)
    (hSN : ∀ a, P a → Relation.SN (BaseRel Step) a)
    (hLC : ∀ a μ₁ μ₂, P a → Step a μ₁ → Step a μ₂ →
      ∃ ν, DistSteps Step μ₁ ν ∧ DistSteps Step μ₂ ν)
    {a : α} (ha : P a) :
    ∃ N : PMF α,
      IsNormalDist Step N ∧
      DistSteps Step (PMF.pure a) N ∧
      (∀ D, DistSteps Step (PMF.pure a) D → DistSteps Step D N) := by
  classical
  have hacc : Acc (Function.swap (Relation.TransGen (BaseRel Step))) a :=
    (hSN a ha).transGen
  induction hacc with
  | intro a _ ih =>
    have hih : ∀ b, Relation.TransGen (BaseRel Step) a b → HasUniqueNF Step b := by
      intro b hab
      have hb : P b := by
        induction hab with
        | single hstep => exact hP a _ ha hstep
        | tail _ hstep ihp => exact hP _ _ ihp hstep
      exact ih b hab hb
    -- Choose the canonical normal-form distribution for every strict descendant of `a`.
    let nfSub : α → PMF α := fun b ↦
      if h : HasUniqueNF Step b then Classical.choose h else PMF.pure b
    have hnf_spec : ∀ b, Relation.TransGen (BaseRel Step) a b →
        IsNormalDist Step (nfSub b) ∧
        DistSteps Step (PMF.pure b) (nfSub b) ∧
        (∀ D, DistSteps Step (PMF.pure b) D → DistSteps Step D (nfSub b)) := by
      intro b hab
      have h := hih b hab
      simp only [nfSub, h, ↓reduceDIte]
      exact Classical.choose_spec h
    -- Key helper: for any finitely-supported `μ` whose support lies strictly below `a`,
    -- `μ.bind nfSub` is normal and reached from every `D` derived from `μ`.
    have hsub_key : ∀ μ : PMF α, μ.support.Finite →
        (∀ b ∈ μ.support, Relation.TransGen (BaseRel Step) a b) →
        IsNormalDist Step (μ.bind nfSub) ∧
        DistSteps Step μ (μ.bind nfSub) ∧
        (∀ D, DistSteps Step μ D → DistSteps Step D (μ.bind nfSub)) := by
      intro μ hμfin hμbelow
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rw [PMF.mem_support_bind_iff] at hc
        obtain ⟨b, hb, hcb⟩ := hc
        exact (hnf_spec b (hμbelow b hb)).1 c hcb
      · conv_lhs => rw [← PMF.bind_pure μ]
        exact DistSteps.bind_right hμfin fun b hb ↦ (hnf_spec b (hμbelow b hb)).2.1
      · intro D hD
        have hD' : DistSteps Step (μ.bind PMF.pure) D := by simpa using hD
        obtain ⟨g, hg, rfl⟩ := DistSteps.bind_decomp hD'
        exact DistSteps.bind_right hμfin fun b hb ↦ (hnf_spec b (hμbelow b hb)).2.2 (g b) (hg b hb)
    -- Now split on whether `a` is normal or reducible.
    by_cases hnorm : Relation.Normal (BaseRel Step) a
    · refine ⟨PMF.pure a, fun x hx ↦ ?_, .refl, fun D hD ↦ ?_⟩
      · rw [PMF.mem_support_pure_iff] at hx
        subst hx
        exact hnorm
      · have hnd : IsNormalDist Step (PMF.pure a) := fun x hx ↦ by
          rw [PMF.mem_support_pure_iff] at hx; subst hx; exact hnorm
        rw [DistSteps.eq_of_normal hnd hD]
    · have hex : ∃ μ₀, Step a μ₀ := by
        by_contra hno
        push Not at hno
        exact hnorm ((normal_baseRel_iff Step a).mpr hno)
      obtain ⟨μ₀, hμ₀⟩ := hex
      have hμ₀below : ∀ b ∈ μ₀.support, Relation.TransGen (BaseRel Step) a b :=
        fun b hb ↦ .single ⟨μ₀, hμ₀, hb⟩
      have hkey₀ := hsub_key μ₀ (hfin a μ₀ hμ₀) hμ₀below
      let N : PMF α := μ₀.bind nfSub
      -- Every single step `Step a μ₁` yields the same normal form `N`.
      have hall_step : ∀ μ₁, Step a μ₁ → μ₁.bind nfSub = N := by
        intro μ₁ hμ₁
        obtain ⟨ν, hν₀, hν₁⟩ := hLC a μ₀ μ₁ ha hμ₀ hμ₁
        have hμ₁below : ∀ b ∈ μ₁.support, Relation.TransGen (BaseRel Step) a b :=
          fun b hb ↦ .single ⟨μ₁, hμ₁, hb⟩
        have hkey₁ := hsub_key μ₁ (hfin a μ₁ hμ₁) hμ₁below
        have hνfin : ν.support.Finite := DistSteps.support_finite hfin (hfin a μ₀ hμ₀) hν₀
        have hνbelow : ∀ c ∈ ν.support, Relation.TransGen (BaseRel Step) a c := by
          intro c hc
          obtain ⟨b, hb, hbc⟩ := DistSteps.mem_support_reachable hν₀ hc
          have hbase : Relation.TransGen (BaseRel Step) a b := hμ₀below b hb
          clear hb hc
          induction hbc with
          | refl => exact hbase
          | tail _ hstep ih' => exact ih'.tail hstep
        have hkeyν := hsub_key ν hνfin hνbelow
        have h0_eq : N = ν.bind nfSub := by
          have h1 : DistSteps Step ν N := hkey₀.2.2 ν hν₀
          have h2 : DistSteps Step (ν.bind nfSub) N := by
            have h1' : DistSteps Step (ν.bind PMF.pure) N := by simpa using h1
            obtain ⟨g, hg, hN⟩ := DistSteps.bind_decomp h1'
            have hg_eq : ∀ c ∈ ν.support, g c = nfSub c := by
              intro c hc
              have hgc_norm : IsNormalDist Step (g c) := by
                intro d hd
                apply hkey₀.1 d
                change d ∈ N.support
                rw [hN, PMF.mem_support_bind_iff]
                exact ⟨c, hc, hd⟩
              have hto := (hnf_spec c (hνbelow c hc)).2.2 (g c) (hg c hc)
              exact (DistSteps.eq_of_normal hgc_norm hto).symm
            rw [hN, pmfBind_congr hg_eq]
          exact DistSteps.eq_of_normal hkeyν.1 h2
        have h1_eq : μ₁.bind nfSub = ν.bind nfSub := by
          have h1 : DistSteps Step ν (μ₁.bind nfSub) := hkey₁.2.2 ν hν₁
          have h1' : DistSteps Step (ν.bind PMF.pure) (μ₁.bind nfSub) := by simpa using h1
          obtain ⟨g, hg, hN1⟩ := DistSteps.bind_decomp h1'
          have hg_eq : ∀ c ∈ ν.support, g c = nfSub c := by
            intro c hc
            have hgc_norm : IsNormalDist Step (g c) := by
              intro d hd
              apply hkey₁.1 d
              rw [hN1, PMF.mem_support_bind_iff]
              exact ⟨c, hc, hd⟩
            have hto := (hnf_spec c (hνbelow c hc)).2.2 (g c) (hg c hc)
            exact (DistSteps.eq_of_normal hgc_norm hto).symm
          rw [hN1, pmfBind_congr hg_eq]
        rw [h1_eq, ← h0_eq]
      refine ⟨N, hkey₀.1, (DistSteps.single hμ₀).trans hkey₀.2.1, ?_⟩
      -- Show `∀ D, DistSteps Step (PMF.pure a) D → DistSteps Step D N` by induction on steps `k`.
      have hsucc_head : ∀ {k : ℕ} {X Y : PMF α},
          Relation.RelatesInSteps (DistStep Step) X Y (k + 1) →
          ∃ Z, DistStep Step X Z ∧ Relation.RelatesInSteps (DistStep Step) Z Y k := by
        intro k X Y h
        induction k generalizing X Y with
        | zero =>
          match h with
          | .tail _ mid _ _ h0 h1 =>
            cases h0
            exact ⟨Y, h1, .refl Y⟩
        | succ k ih' =>
          match h with
          | .tail _ mid _ _ hinit hlast =>
            obtain ⟨Z, hXZ, hZmid⟩ := ih' hinit
            exact ⟨Z, hXZ, .tail Z mid Y k hZmid hlast⟩
      intro D hD
      obtain ⟨k, hk⟩ := hD.relatesInSteps
      clear hD
      induction k generalizing D with
      | zero =>
        cases hk
        exact (DistSteps.single hμ₀).trans hkey₀.2.1
      | succ k ihk =>
        obtain ⟨mid, hstep, hrest⟩ := hsucc_head hk
        have hconv : ConvexStep Step a mid := (distStep_pure_iff Step a mid).mp hstep
        obtain ⟨n, w, μ, hμ, hEq⟩ := hconv
        rw [hEq] at hrest
        obtain ⟨g, hg, rfl⟩ := relatesInSteps_distStep_bind_decomp hrest
        have htarget : ∀ i ∈ w.support, DistSteps Step (g i) N := by
          intro i hi
          rcases hμ i hi with hPure | hStep_i
          · have hgi : Relation.RelatesInSteps (DistStep Step) (PMF.pure a) (g i) k := by
              simpa [hPure] using hg i hi
            exact ihk _ hgi
          · have hbelow_i : ∀ b ∈ (μ i).support, Relation.TransGen (BaseRel Step) a b :=
              fun b hb ↦ .single ⟨μ i, hStep_i, hb⟩
            have hkey_i := hsub_key (μ i) (hfin a (μ i) hStep_i) hbelow_i
            have hgi : DistSteps Step (μ i) (g i) := (hg i hi).reflTransGen
            have hto := hkey_i.2.2 (g i) hgi
            rwa [hall_step (μ i) hStep_i] at hto
        have hbind := DistSteps.bind_right (Set.toFinite w.support) htarget
        simpa using hbind

/-- **Probabilistic Newman's Lemma (global confluence on distributions)** (Section 2, citing
DCM17): under strong normalization and local confluence at terms, `DistStep Step` is globally
confluent on finitely-supported distributions over `P`, and every such distribution has a
unique normal-form distribution. -/
theorem probabilistic_newman {Step : α → PMF α → Prop}
    {P : α → Prop}
    (hP : ∀ a b, P a → BaseRel Step a b → P b)
    (hfin : ∀ a μ, Step a μ → μ.support.Finite)
    (hSN : ∀ a, P a → Relation.SN (BaseRel Step) a)
    (hLC : ∀ a μ₁ μ₂, P a → Step a μ₁ → Step a μ₂ →
      ∃ ν, DistSteps Step μ₁ ν ∧ DistSteps Step μ₂ ν)
    {D D₁ D₂ : PMF α} (hDfin : D.support.Finite) (hDP : ∀ a ∈ D.support, P a)
    (h1 : DistSteps Step D D₁) (h2 : DistSteps Step D D₂) :
    ∃ ν : PMF α, IsNormalDist Step ν ∧ DistSteps Step D₁ ν ∧ DistSteps Step D₂ ν := by
  classical
  have huniq : ∀ a, P a → HasUniqueNF Step a :=
    fun a ha ↦ probabilistic_newman_unique_nf hP hfin hSN hLC ha
  let nf : α → PMF α := fun a ↦
    if h : P a then Classical.choose (huniq a h) else PMF.pure a
  have hnf_spec : ∀ a, (ha : P a) →
      IsNormalDist Step (nf a) ∧
      DistSteps Step (PMF.pure a) (nf a) ∧
      (∀ E, DistSteps Step (PMF.pure a) E → DistSteps Step E (nf a)) := by
    intro a ha
    simp only [nf, ha, ↓reduceDIte]
    exact Classical.choose_spec (huniq a ha)
  have hD1' : DistSteps Step (D.bind PMF.pure) D₁ := by simpa using h1
  have hD2' : DistSteps Step (D.bind PMF.pure) D₂ := by simpa using h2
  obtain ⟨g₁, hg₁, rfl⟩ := DistSteps.bind_decomp hD1'
  obtain ⟨g₂, hg₂, rfl⟩ := DistSteps.bind_decomp hD2'
  refine ⟨D.bind nf, ?_, ?_, ?_⟩
  · intro b hb
    rw [PMF.mem_support_bind_iff] at hb
    obtain ⟨a, ha, hba⟩ := hb
    exact (hnf_spec a (hDP a ha)).1 b hba
  · exact DistSteps.bind_right hDfin fun a ha ↦ (hnf_spec a (hDP a ha)).2.2 (g₁ a) (hg₁ a ha)
  · exact DistSteps.bind_right hDfin fun a ha ↦ (hnf_spec a (hDP a ha)).2.2 (g₂ a) (hg₂ a ha)

/-- **Deterministic strategy confluence** (Section 3.1): any deterministic (`Relator.RightUnique`)
reduction strategy on strongly normalizing terms is probabilistically confluent with unique
normal-form distributions. -/
theorem deterministic_strategy_confluent {Step : α → PMF α → Prop}
    {P : α → Prop}
    (hP : ∀ a b, P a → BaseRel Step a b → P b)
    (hfin : ∀ a μ, Step a μ → μ.support.Finite)
    (hSN : ∀ a, P a → Relation.SN (BaseRel Step) a)
    (hDet : Relator.RightUnique Step)
    {D D₁ D₂ : PMF α} (hDfin : D.support.Finite) (hDP : ∀ a ∈ D.support, P a)
    (h1 : DistSteps Step D D₁) (h2 : DistSteps Step D D₂) :
    ∃ ν : PMF α, IsNormalDist Step ν ∧ DistSteps Step D₁ ν ∧ DistSteps Step D₂ ν := by
  refine probabilistic_newman hP hfin hSN ?_ hDfin hDP h1 h2
  intro a μ₁ μ₂ _ h1' h2'
  have hEq : μ₁ = μ₂ := hDet h1' h2'
  subst hEq
  exact ⟨μ₁, .refl, .refl⟩

end DistRewriting

end Papers.arxiv_2106_06633
