module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13615.AntiConcentration
public import Mathlib.Order.Antichain

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Combinatorics.SetFamily.LYM
import TauCeti.Data.Nat.Choose.Central

/-!
# Antichains and Linear Forms in Product Measures on the Sign Cube

This module formalizes the product-measure antichain bound and full-support linear-form
anti-concentration inequality for Gal Yehuda and Amir Yehudayoff, *A lower bound for essential
covers of the cube* (`arXiv:2105.13615v1`), Sections 2.4 and 4:

- **Antichains in general `{1, -1}`-supported product distributions**: `antichain_pi_measure_le`
  and `exists_antichain_pi_measure_le`, bounding `(Measure.pi μ).real A ≤
  6 / √(Var[fun z ↦ ∑ j, z j; Measure.pi μ])` for any coordinatewise antichain `A : Set (ι → ℝ)`
  under any product probability measure `Measure.pi μ` supported on `{1, -1}^ι` with positive
  coordinate-sum variance, proved via a two-stage active/idle Bernoulli coupling, Sperner's theorem
  on active slices, and the multiplicative Chernoff lower-tail bound.
- **Full-support linear forms in `{1, -1}`-supported product distributions**:
  `dotProduct_eq_pi_measure_le_of_ne_zero`, `dotProduct_eq_pi_measure_le`, and
  `exists_dotProduct_eq_pi_measure_le`, deduced from `antichain_pi_measure_le` via coordinatewise
  sign-flipping (`z' = s ⊙ z`) preserving product structure and coordinate-sum variance.

## Main declarations

- `Papers.arxiv_2105_13615.antichain_pi_measure_le`
- `Papers.arxiv_2105_13615.exists_antichain_pi_measure_le`
- `Papers.arxiv_2105_13615.dotProduct_eq_pi_measure_le_of_ne_zero`
- `Papers.arxiv_2105_13615.dotProduct_eq_pi_measure_le`
- `Papers.arxiv_2105_13615.exists_dotProduct_eq_pi_measure_le`

## Source correspondence

- `main.tex`:
  - Section 4 (`Theorem 15`, ``):
    `antichain_pi_measure_le`, `exists_antichain_pi_measure_le`.
  - Section 2.4 and Section 4 (`Claim 11`, ``):
    `dotProduct_eq_pi_measure_le_of_ne_zero`, `dotProduct_eq_pi_measure_le`,
    `exists_dotProduct_eq_pi_measure_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Finset NNReal ENNReal unitInterval

/-! ### 1. Two-stage active/idle Bernoulli coupling -/

section Coupling

private noncomputable def clampUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma coe_clampUnit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnit x : ℝ) = x := by simp [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

private lemma ofReal_coe_unitInterval (u : unitInterval) :
    ENNReal.ofReal (u : ℝ) = ((unitInterval.toNNReal u : ℝ≥0) : ℝ≥0∞) := by
  change ENNReal.ofReal ((unitInterval.toNNReal u : ℝ≥0) : ℝ) = _
  exact ENNReal.ofReal_coe_nnreal

private noncomputable def activeProb (p : ℝ) : ℝ := 2 * min p (1 - p)

private lemma activeProb_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    activeProb p ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [activeProb]
  exact ⟨by linarith [le_min hp.1 (sub_nonneg.mpr hp.2)],
    by linarith [min_le_left p (1 - p), min_le_right p (1 - p)]⟩

private lemma two_mul_var_le_activeProb {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    2 * p * (1 - p) ≤ activeProb p := by
  dsimp [activeProb]; rcases le_total p (1 - p) with hle | hle
  · rw [min_eq_left hle]; nlinarith [hp.1, hp.2]
  · rw [min_eq_right hle]; nlinarith [hp.1, hp.2]

private noncomputable def idleBias (p : ℝ) : ℝ :=
  if activeProb p = 1 then 0 else (p - activeProb p / 2) / (1 - activeProb p)

private lemma idleBias_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    idleBias p ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [idleBias]; split_ifs with hr1
  · exact ⟨le_rfl, zero_le_one⟩
  · have hr := activeProb_mem_Icc hp
    have hden : 0 < 1 - activeProb p := sub_pos.mpr (lt_of_le_of_ne hr.2 hr1)
    have hr_half : activeProb p / 2 = min p (1 - p) := by dsimp [activeProb]; ring
    exact ⟨div_nonneg (by rw [hr_half]; linarith [min_le_left p (1 - p)]) hden.le,
      (div_le_one hden).mpr
        (by rw [hr_half]; dsimp [activeProb]; linarith [min_le_right p (1 - p)])⟩

private lemma active_idle_identity (p : ℝ) :
    activeProb p / 2 + (1 - activeProb p) * idleBias p = p := by
  dsimp [idleBias]; split_ifs with hr1
  · have hmin : min p (1 - p) = 1 / 2 := by dsimp [activeProb] at hr1; linarith
    linarith [hmin ▸ min_le_left p (1 - p), hmin ▸ min_le_right p (1 - p)]
  · have hden : 1 - activeProb p ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    field_simp [hden]; ring

private noncomputable def coordCouplingWt (p : ℝ) (bu : Bool × Bool) : ℝ :=
  if bu.1 then activeProb p / 2
  else (1 - activeProb p) * (if bu.2 then idleBias p else 1 - idleBias p)

private lemma coordCouplingWt_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (bu : Bool × Bool) :
    0 ≤ coordCouplingWt p bu := by
  have hr := activeProb_mem_Icc hp; have hq := idleBias_mem_Icc hp
  dsimp [coordCouplingWt]; cases bu.1 <;> cases bu.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hq.2)
  · exact mul_nonneg (sub_nonneg.mpr hr.2) hq.1
  all_goals linarith [hr.1]

private noncomputable def coordCouplingMeasure (p : ℝ) : Measure (Bool × Bool) :=
  ∑ bu : Bool × Bool, ENNReal.ofReal (coordCouplingWt p bu) • Measure.dirac bu

private lemma coordCouplingMeasure_apply (p : ℝ) (s : Set (Bool × Bool)) :
    coordCouplingMeasure p s =
      ∑ bu : Bool × Bool, ENNReal.ofReal (coordCouplingWt p bu) * Measure.dirac bu s := by
  simp [coordCouplingMeasure]

private lemma isProbabilityMeasure_coordCouplingMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coordCouplingMeasure p) := by
  refine ⟨?_⟩; rw [coordCouplingMeasure_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun bu _ ↦ coordCouplingWt_nonneg hp bu),
    show ∑ bu : Bool × Bool, coordCouplingWt p bu = 1 by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, coordCouplingWt, Bool.false_eq_true,
        ↓reduceIte]; ring, ENNReal.ofReal_one]

private lemma coordCouplingMeasure_real_singleton {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (bu : Bool × Bool) : (coordCouplingMeasure p).real {bu} = coordCouplingWt p bu := by
  rw [measureReal_def, coordCouplingMeasure_apply, Finset.sum_eq_single bu]
  · simp [ENNReal.toReal_ofReal (coordCouplingWt_nonneg hp bu)]
  · intro bu' _ hne; simp [Measure.dirac_apply' _ (measurableSet_singleton bu), hne]
  · intro hmem; exact absurd (Finset.mem_univ bu) hmem

private lemma measure_bool_eq_of_singleton {μB νB : Measure Bool}
    [IsProbabilityMeasure μB] [IsProbabilityMeasure νB]
    (ht : μB {true} = νB {true}) (hf : μB {false} = νB {false}) : μB = νB := by
  ext s _; by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
  · rw [show s = Set.univ by ext b; cases b <;> simp [h1, h2], measure_univ, measure_univ]
  · rw [show s = {true} by ext b; cases b <;> simp [h1, h2], ht]
  · rw [show s = {false} by ext b; cases b <;> simp [h1, h2], hf]
  · rw [show s = ∅ by ext b; cases b <;> simp [h1, h2], measure_empty, measure_empty]

private lemma map_coordCouplingMeasure_eq_bernoulli {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool × Bool → Bool) (pair1 pair2 : Bool → Bool × Bool) (u : unitInterval)
    (hpre : ∀ b : Bool, f ⁻¹' ({b} : Set Bool) = {pair1 b} ∪ {pair2 b})
    (hne : ∀ b : Bool, pair1 b ≠ pair2 b)
    (htrue : coordCouplingWt p (pair1 true) + coordCouplingWt p (pair2 true) = (u : ℝ))
    (hfalse : coordCouplingWt p (pair1 false) + coordCouplingWt p (pair2 false) =
      (unitInterval.symm u : ℝ)) :
    (coordCouplingMeasure p).map f = bernoulliMeasure true false u := by
  have : IsProbabilityMeasure (coordCouplingMeasure p) :=
    isProbabilityMeasure_coordCouplingMeasure hp
  have hsing : ∀ b : Bool, (coordCouplingMeasure p).map f {b} =
      bernoulliMeasure true false u {b} := fun b ↦ by
    rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton b), hpre b,
      measure_union (Set.disjoint_singleton.mpr (hne b)) (measurableSet_singleton _)]
    have hreal : ∀ xy : Bool × Bool,
        coordCouplingMeasure p {xy} = ENNReal.ofReal (coordCouplingWt p xy) := fun xy ↦ by
      rw [← coordCouplingMeasure_real_singleton hp xy, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hreal, hreal,
      ← ENNReal.ofReal_add (coordCouplingWt_nonneg hp _) (coordCouplingWt_nonneg hp _)]
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
        hfalse, ofReal_coe_unitInterval]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
        htrue, ofReal_coe_unitInterval]
  exact measure_bool_eq_of_singleton (hsing true) (hsing false)

private lemma map_fst_coordCouplingMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coordCouplingMeasure p).map Prod.fst =
      bernoulliMeasure true false (clampUnit (activeProb p)) := by
  have hclamp : (clampUnit (activeProb p) : ℝ) = activeProb p :=
    coe_clampUnit_of_mem_Icc (activeProb_mem_Icc hp)
  refine map_coordCouplingMeasure_eq_bernoulli hp Prod.fst
    (fun b ↦ (b, true)) (fun b ↦ (b, false)) (clampUnit (activeProb p))
    (fun b ↦ by ext ⟨b', u'⟩; cases u' <;> simp [eq_comm]) (fun b ↦ by cases b <;> decide)
    (by simp only [coordCouplingWt, ↓reduceIte, hclamp]; ring)
    (by simp only [coordCouplingWt, Bool.false_eq_true, ↓reduceIte,
      unitInterval.coe_symm_eq, hclamp]; ring)

private lemma map_snd_coordCouplingMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coordCouplingMeasure p).map Prod.snd = bernoulliMeasure true false (clampUnit p) := by
  have hclamp : (clampUnit p : ℝ) = p := coe_clampUnit_of_mem_Icc hp
  refine map_coordCouplingMeasure_eq_bernoulli hp Prod.snd
    (fun u ↦ (true, u)) (fun u ↦ (false, u)) (clampUnit p)
    (fun u ↦ by ext ⟨b', u'⟩; cases b' <;> simp [eq_comm]) (fun u ↦ by cases u <;> decide)
    (by simp only [coordCouplingWt, Bool.false_eq_true, ↓reduceIte, hclamp]
        exact active_idle_identity p)
    (by simp only [coordCouplingWt, Bool.false_eq_true, ↓reduceIte,
      unitInterval.coe_symm_eq, hclamp]; linarith [active_idle_identity p])

end Coupling

/-! ### 2. Antichain probability bound in `{1, -1}`-supported product measures -/

section AntichainBound

private lemma card_active_slice_le_choose {ι : Type*} [DecidableEq ι]
    {A : Set (ι → ℝ)} (hA : IsAntichain (· ≤ ·) A) (act : Finset ι)
    (uOut : {j : ι // j ∉ act} → Bool) (F : Finset (act → Bool))
    (hF : ∀ uIn ∈ F,
      SignCube.vertex (fun j ↦ if hj : j ∈ act then uIn ⟨j, hj⟩ else uOut ⟨j, hj⟩) ∈ A) :
    (F.card : ℝ) ≤ (act.card.choose (act.card / 2) : ℝ) := by
  classical
  let extendU : (act → Bool) → ι → Bool :=
    fun uIn j ↦ if hj : j ∈ act then uIn ⟨j, hj⟩ else uOut ⟨j, hj⟩
  let toSet : (act → Bool) → Finset act :=
    fun uIn ↦ Finset.univ.filter fun j : act ↦ uIn j = true
  have hinj : Set.InjOn toSet (F : Set (act → Bool)) := by
    intro u₁ _ u₂ _ hEq; ext j
    have hj := Finset.ext_iff.mp hEq j
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases hu₁ : u₁ j <;> cases hu₂ : u₂ j <;> simp_all
  have hanti : IsAntichain (· ⊆ ·)
      ((F.image toSet : Finset (Finset act)) : Set (Finset act)) := by
    intro S₁ hS₁ S₂ hS₂ hne hsub
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hS₁ hS₂
    obtain ⟨u₁, hu₁F, rfl⟩ := hS₁; obtain ⟨u₂, hu₂F, rfl⟩ := hS₂
    have hu₁A : SignCube.vertex (extendU u₁) ∈ A := hF u₁ hu₁F
    have hu₂A : SignCube.vertex (extendU u₂) ∈ A := hF u₂ hu₂F
    have hxne : SignCube.vertex (extendU u₁) ≠ SignCube.vertex (extendU u₂) := by
      intro heq; apply hne; congr 1
      ext j; simpa [extendU, j.2] using congrFun (SignCube.vertex_injective heq) j.1
    refine hA hu₁A hu₂A hxne fun j ↦ ?_
    simp only [SignCube.vertex_apply]; dsimp only [extendU]
    by_cases hj : j ∈ act
    · simp only [hj, ↓reduceDIte]
      cases hu1 : u₁ ⟨j, hj⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; cases u₂ ⟨j, hj⟩ <;> norm_num
      · have hj2 : ⟨j, hj⟩ ∈ toSet u₂ := hsub (by simp [toSet, hu1])
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj2; simp [hj2]
    · simp only [hj, ↓reduceDIte, le_refl]
  exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le
    (by simpa [Fintype.card_coe] using hanti.sperner)

private lemma fiber_antichain_bound {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) {A : Set (ι → ℝ)}
    (hA : IsAntichain (· ≤ ·) A) (b : ι → Bool) :
    let μProd : Measure (ι → Bool × Bool) := Measure.pi fun j ↦ coordCouplingMeasure (p j)
    let act : Finset ι := Finset.univ.filter (fun j : ι ↦ b j = true)
    μProd.real {ω : ι → Bool × Bool |
        (fun j ↦ (ω j).1) = b ∧ SignCube.vertex (fun j ↦ (ω j).2) ∈ A} ≤
      (1 / Real.sqrt ((act.card : ℝ) + 1)) *
        μProd.real {ω : ι → Bool × Bool | (fun j ↦ (ω j).1) = b} := by
  classical
  intro μProd act
  have : ∀ j, IsProbabilityMeasure (coordCouplingMeasure (p j)) := fun j ↦
    isProbabilityMeasure_coordCouplingMeasure (hp j)
  have hwt_prod : ∀ u : ι → Bool,
      μProd.real {fun j ↦ (b j, u j)} = ∏ j : ι, coordCouplingWt (p j) (b j, u j) := fun u ↦ by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ coordCouplingMeasure_real_singleton (hp j) (b j, u j)
  let extendU : (act → Bool) → ({j : ι // j ∉ act} → Bool) → ι → Bool :=
    fun uIn uOut j ↦ if hj : j ∈ act then uIn ⟨j, hj⟩ else uOut ⟨j, hj⟩
  let splitU : (ι → Bool) ≃ ((act → Bool) × ({j : ι // j ∉ act} → Bool)) :=
    { toFun := fun u ↦ (fun j ↦ u j.1, fun j ↦ u j.1), invFun := fun uv ↦ extendU uv.1 uv.2
      left_inv := fun u ↦ funext fun j ↦ by by_cases hj : j ∈ act <;> simp [extendU, hj]
      right_inv := fun uv ↦ Prod.ext
        (funext fun j ↦ by simp [extendU, j.2]) (funext fun j ↦ by simp [extendU, j.2]) }
  let extendOut : ({j : ι // j ∉ act} → Bool) → ι → Bool :=
    fun uOut j ↦ if hj : j ∈ act then false else uOut ⟨j, hj⟩
  let wOut : ({j : ι // j ∉ act} → Bool) → ℝ := fun uOut ↦
    ∏ j ∈ actᶜ, (1 - activeProb (p j)) *
      (if extendOut uOut j then idleBias (p j) else 1 - idleBias (p j))
  have hwOut_nn : ∀ uOut, 0 ≤ wOut uOut := fun uOut ↦ Finset.prod_nonneg fun j _ ↦ by
    have hr := activeProb_mem_Icc (hp j); have hq := idleBias_mem_Icc (hp j)
    cases extendOut uOut j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hq.2)
    · exact mul_nonneg (sub_nonneg.mpr hr.2) hq.1
  let P_act : ℝ := ∏ j ∈ act, (activeProb (p j) / 2)
  have hP_act_nn : 0 ≤ P_act :=
    Finset.prod_nonneg fun j _ ↦ by linarith [(activeProb_mem_Icc (hp j)).1]
  have hwt_splitU : ∀ (uIn : act → Bool) (uOut : {j : ι // j ∉ act} → Bool),
      μProd.real {fun j ↦ (b j, extendU uIn uOut j)} = P_act * wOut uOut := fun uIn uOut ↦ by
    rw [hwt_prod, ← Finset.prod_mul_prod_compl act]; congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [coordCouplingWt, (Finset.mem_filter.mp hj).2]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnot : j ∉ act := by simpa using hj
      have hbj : b j = false := by cases h : b j <;> simp_all [act]
      simp [coordCouplingWt, hbj, extendU, extendOut, hnot]
  have hmeas_all : μProd.real {ω : ι → Bool × Bool | (fun j ↦ (ω j).1) = b} =
      (2 ^ act.card : ℝ) * P_act * ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut := by
    have hset : {ω : ι → Bool × Bool | (fun j ↦ (ω j).1) = b} =
        ⋃ u : ι → Bool, ({fun j ↦ (b j, u j)} : Set (ι → Bool × Bool)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨fun j ↦ (ω j).2, funext fun j ↦ Prod.ext (congrFun h j) rfl⟩,
        by rintro ⟨u, rfl⟩; rfl⟩
    rw [hset, measureReal_iUnion_fintype
      (fun u₁ u₂ hne ↦ Set.disjoint_singleton.mpr fun heq ↦
        hne (funext fun j ↦ congrArg Prod.snd (congrFun heq j)))
      (fun _ ↦ measurableSet_singleton _),
      ← Equiv.sum_comp splitU.symm, Fintype.sum_prod_type_right]
    change ∑ uOut, ∑ uIn, μProd.real {fun j ↦ (b j, extendU uIn uOut j)} = _
    simp_rw [hwt_splitU, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  let U_A : Finset (ι → Bool) := Finset.univ.filter fun u : ι → Bool ↦ SignCube.vertex u ∈ A
  have hsetA : {ω : ι → Bool × Bool |
      (fun j ↦ (ω j).1) = b ∧ SignCube.vertex (fun j ↦ (ω j).2) ∈ A} =
      ⋃ u ∈ U_A, ({fun j ↦ (b j, u j)} : Set (ι → Bool × Bool)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, U_A]
    exact ⟨fun ⟨hb, hA'⟩ ↦ ⟨fun j ↦ (ω j).2, hA',
      funext fun j ↦ Prod.ext (congrFun hb j) rfl⟩, by rintro ⟨u, hA', rfl⟩; exact ⟨rfl, hA'⟩⟩
  have hmeasA : μProd.real {ω : ι → Bool × Bool |
      (fun j ↦ (ω j).1) = b ∧ SignCube.vertex (fun j ↦ (ω j).2) ∈ A} ≤
      (act.card.choose (act.card / 2) : ℝ) * P_act *
        ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut := by
    rw [hsetA, measureReal_biUnion_finset
      (fun u₁ _ u₂ _ hne ↦ Set.disjoint_singleton.mpr fun heq ↦
        hne (funext fun j ↦ congrArg Prod.snd (congrFun heq j)))
      (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
    dsimp only [U_A]
    rw [Finset.sum_filter, ← Equiv.sum_comp splitU.symm, Fintype.sum_prod_type_right]
    change ∑ uOut, ∑ uIn,
        (if SignCube.vertex (extendU uIn uOut) ∈ A
          then μProd.real {fun j ↦ (b j, extendU uIn uOut j)} else 0) ≤ _
    calc
      ∑ uOut : {j : ι // j ∉ act} → Bool, ∑ uIn : act → Bool,
          (if SignCube.vertex (extendU uIn uOut) ∈ A
            then μProd.real {fun j ↦ (b j, extendU uIn uOut j)} else 0)
        ≤ ∑ uOut : {j : ι // j ∉ act} → Bool,
            (act.card.choose (act.card / 2) : ℝ) * (P_act * wOut uOut) := by
          refine Finset.sum_le_sum fun uOut _ ↦ ?_
          have hcard_eq : (∑ uIn : act → Bool,
              (if SignCube.vertex (extendU uIn uOut) ∈ A
                then μProd.real {fun j ↦ (b j, extendU uIn uOut j)} else 0)) =
              ((Finset.univ.filter fun uIn : act → Bool ↦
                SignCube.vertex (extendU uIn uOut) ∈ A).card : ℝ) * (P_act * wOut uOut) := by
            simp_rw [hwt_splitU, ← Finset.sum_boole, Finset.sum_mul, ite_mul, zero_mul, one_mul]
          rw [hcard_eq]
          exact mul_le_mul_of_nonneg_right
            (card_active_slice_le_choose hA act uOut _ fun _ hm ↦ (Finset.mem_filter.mp hm).2)
            (mul_nonneg hP_act_nn (hwOut_nn uOut))
      _ = (act.card.choose (act.card / 2) : ℝ) * P_act *
            ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
  have hchoose : (act.card.choose (act.card / 2) : ℝ) ≤
       (1 / Real.sqrt ((act.card : ℝ) + 1)) * (2 ^ act.card : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    exact Nat.choose_middle_mul_sqrt_le_two_pow act.card
  rw [hmeas_all]; refine hmeasA.trans ?_
  have hnonneg : 0 ≤ P_act * ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut :=
    mul_nonneg hP_act_nn (Finset.sum_nonneg fun uOut _ ↦ hwOut_nn uOut)
  calc
    (act.card.choose (act.card / 2) : ℝ) * P_act *
        ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut
      = (act.card.choose (act.card / 2) : ℝ) *
          (P_act * ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut) := by ring
    _ ≤ ((1 / Real.sqrt ((act.card : ℝ) + 1)) * (2 ^ act.card : ℝ)) *
          (P_act * ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut) :=
        mul_le_mul_of_nonneg_right hchoose hnonneg
    _ = (1 / Real.sqrt ((act.card : ℝ) + 1)) *
          ((2 ^ act.card : ℝ) * P_act * ∑ uOut : {j : ι // j ∉ act} → Bool, wOut uOut) := by ring

private lemma sum_inv_sqrt_active_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) {σSq : ℝ} (hvar : 0 < σSq)
    (hσSq_eq : σSq = ∑ j : ι, 4 * p j * (1 - p j)) :
    let νB : Measure (ι → Bool) :=
      Measure.pi fun j : ι ↦ bernoulliMeasure true false (clampUnit (activeProb (p j)))
    let act : (ι → Bool) → Finset ι := fun b ↦ Finset.univ.filter (fun j : ι ↦ b j = true)
    ∑ b : ι → Bool, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b} ≤
      6 / Real.sqrt σSq := by
  classical
  intro νB act
  let X : ι → (ι → Bool) → ℝ := fun j b ↦ if b j then 1 else 0
  have hX_indep : iIndepFun X νB := (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp
    (fun _ (c : Bool) ↦ if c then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)
  have hX_meas : ∀ j ∈ (Finset.univ : Finset ι), AEMeasurable (X j) νB := fun j _ ↦
    (measurable_of_countable (X j)).aemeasurable
  have hX_01 : ∀ j ∈ (Finset.univ : Finset ι), ∀ᵐ b ∂νB, X j b ∈ Set.Icc (0 : ℝ) 1 :=
    fun j _ ↦ ae_of_all _ fun b ↦ by cases h : b j <;> simp [X, h]
  have hX_int : ∀ j : ι, νB[X j] = activeProb (p j) := fun j ↦ by
    have hev := measurePreserving_eval
      (fun j : ι ↦ bernoulliMeasure true false (clampUnit (activeProb (p j)))) j
    let g : Bool → ℝ := fun c ↦ if c = true then 1 else 0
    have h1 : (∫ c : Bool, g c ∂bernoulliMeasure true false (clampUnit (activeProb (p j)))) =
        ∫ b : ι → Bool, g (Function.eval j b) ∂
          (Measure.pi fun j : ι ↦ bernoulliMeasure true false (clampUnit (activeProb (p j)))) := by
      rw [← hev.map_eq, integral_map (measurable_pi_apply j).aemeasurable
        (measurable_of_countable g).aestronglyMeasurable]
    change ∫ b : ι → Bool, g (Function.eval j b) ∂
      (Measure.pi fun j : ι ↦ bernoulliMeasure true false (clampUnit (activeProb (p j)))) = _
    rw [← h1]; dsimp only [g]; rw [integral_bernoulliMeasure]
    simp [coe_clampUnit_of_mem_Icc (activeProb_mem_Icc (hp j))]
  let mAct : ℝ := ∑ j : ι, activeProb (p j)
  have hmAct_ge : σSq / 2 ≤ mAct := by
    rw [hσSq_eq, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ by linarith [two_mul_var_le_activeProb (hp j)]
  have hchernoff : νB.real {b : ι → Bool | ((act b).card : ℝ) ≤ mAct / 2} ≤
      Real.exp (-σSq / 16) := by
    have hc := hX_indep.measureReal_sum_le_one_sub_mul_le_exp
      (s := Finset.univ) (δ := 1 / 2) hX_meas hX_01 (by norm_num)
    rw [Finset.sum_congr rfl fun j _ ↦ hX_int j] at hc
    have hev_eq : {b : ι → Bool | ((act b).card : ℝ) ≤ mAct / 2} =
        {b : ι → Bool | ∑ j ∈ (Finset.univ : Finset ι), X j b ≤ (1 - 1 / 2) * mAct} := by
      ext b; simp only [Set.mem_ofPred_eq, X, act, Finset.sum_boole]
      constructor <;> intro h <;> linarith
    rw [hev_eq]; exact hc.trans (Real.exp_le_exp.mpr (by linarith))
  let stdDev : ℝ := Real.sqrt σSq
  have hstd_pos : 0 < stdDev := Real.sqrt_pos.mpr hvar
  have hstd_sq : stdDev ^ 2 = σSq := Real.sq_sqrt hvar.le
  let Bad : Finset (ι → Bool) := Finset.univ.filter fun b ↦ ((act b).card : ℝ) ≤ mAct / 2
  have hBad_sum : ∑ b ∈ Bad, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b} ≤
      4 / stdDev := by
    have hle1 : ∑ b ∈ Bad, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b} ≤
        ∑ b ∈ Bad, νB.real {b} := Finset.sum_le_sum fun b _ ↦ by
      have hsq_ge : 1 ≤ Real.sqrt (((act b).card : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((act b).card : ℝ) + 1) :=
              Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (act b).card])
      exact mul_le_of_le_one_left measureReal_nonneg ((div_le_one (by positivity)).mpr hsq_ge)
    have hBad_eq : ∑ b ∈ Bad, νB.real {b} =
        νB.real {b : ι → Bool | ((act b).card : ℝ) ≤ mAct / 2} := by
      rw [show {b : ι → Bool | ((act b).card : ℝ) ≤ mAct / 2} =
          ⋃ b ∈ Bad, ({b} : Set (ι → Bool)) by ext b; simp [Bad], measureReal_biUnion_finset
        (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
    have hexp_le : Real.exp (-σSq / 16) ≤ 4 / stdDev := by
      rw [← hstd_sq, neg_div, Real.exp_neg]
      have h1 : 1 + stdDev ^ 2 / 16 ≤ Real.exp (stdDev ^ 2 / 16) := by
        linarith [Real.add_one_le_exp (stdDev ^ 2 / 16)]
      refine (inv_anti₀ (by positivity) h1).trans ?_
      rw [← one_div, div_le_div_iff₀ (by positivity) hstd_pos]
      nlinarith [sq_nonneg (stdDev / 2 - 1)]
    exact hle1.trans (hBad_eq ▸ hchernoff.trans hexp_le)
  have hGood_sum : ∑ b ∈ Badᶜ, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b} ≤
      2 / stdDev := by
    have hle2 : ∑ b ∈ Badᶜ, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b} ≤
        (2 / stdDev) * ∑ b ∈ Badᶜ, νB.real {b} := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb ↦ ?_
      have hgt : mAct / 2 < ((act b).card : ℝ) := by simpa [Bad] using hb
      have hge_sq : (stdDev / 2) ^ 2 ≤ ((act b).card : ℝ) + 1 := by
        have h1 : stdDev ^ 2 / 4 ≤ mAct / 2 := by linarith [hstd_sq, hmAct_ge]
        linarith [show (stdDev / 2) ^ 2 = stdDev ^ 2 / 4 by ring]
      have hsqrt_ge : stdDev / 2 ≤ Real.sqrt (((act b).card : ℝ) + 1) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ stdDev / 2)]; exact Real.sqrt_le_sqrt hge_sq
      have hcoeff : 1 / Real.sqrt (((act b).card : ℝ) + 1) ≤ 2 / stdDev := by
        rw [div_le_div_iff₀ (by positivity) hstd_pos]; linarith
      exact mul_le_mul_of_nonneg_right hcoeff measureReal_nonneg
    have hprob_le : ∑ b ∈ Badᶜ, νB.real {b} ≤ 1 := by
      rw [← measureReal_biUnion_finset (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _),
        show (⋃ b ∈ Badᶜ, ({b} : Set (ι → Bool))) = ((Badᶜ : Finset (ι → Bool)) : Set (ι → Bool))
          by ext b; simp]
      exact measureReal_le_one
    exact hle2.trans ((mul_le_mul_of_nonneg_left hprob_le (by positivity)).trans_eq (mul_one _))
  calc ∑ b : ι → Bool, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b}
      = (∑ b ∈ Bad, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b}) +
          (∑ b ∈ Badᶜ, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b}) :=
        (Finset.sum_add_sum_compl Bad _).symm
    _ ≤ 4 / stdDev + 2 / stdDev := add_le_add hBad_sum hGood_sum
    _ = 6 / Real.sqrt σSq := by dsimp [stdDev]; ring

/-- For any product probability measure `Measure.pi μ` on `ι → ℝ` whose marginals satisfy
`μ j {1, -1} = 1`, if the variance of the coordinate sum `∑ j, z j` is strictly positive, then
every coordinatewise antichain `A : Set (ι → ℝ)` satisfies
`(Measure.pi μ).real A ≤ 6 / √(Var[fun z ↦ ∑ j, z j; Measure.pi μ])`. -/
theorem antichain_pi_measure_le {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j : ι, μ j ({1, -1} : Set ℝ) = 1)
    (hvar : 0 < Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ])
    {A : Set (ι → ℝ)} (hA : IsAntichain (· ≤ ·) A) :
    (Measure.pi μ).real A ≤
      6 / Real.sqrt (Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ]) := by
  classical
  let p : ι → ℝ := fun j ↦ (μ j).real {1}
  have hp : ∀ j : ι, p j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hinst : ∀ j : ι, IsProbabilityMeasure (coordCouplingMeasure (p j)) := fun j ↦
    isProbabilityMeasure_coordCouplingMeasure (hp j)
  have hsf_fst : ∀ j : ι, SigmaFinite ((coordCouplingMeasure (p j)).map Prod.fst) := fun j ↦ by
    rw [map_fst_coordCouplingMeasure (hp j)]; infer_instance
  have hsf_snd : ∀ j : ι, SigmaFinite ((coordCouplingMeasure (p j)).map Prod.snd) := fun j ↦ by
    rw [map_snd_coordCouplingMeasure (hp j)]; infer_instance
  let μProd : Measure (ι → Bool × Bool) := Measure.pi fun j ↦ coordCouplingMeasure (p j)
  let νB : Measure (ι → Bool) :=
    Measure.pi fun j : ι ↦ bernoulliMeasure true false (clampUnit (activeProb (p j)))
  let νU : Measure (ι → Bool) :=
    Measure.pi fun j : ι ↦ bernoulliMeasure true false (clampUnit (p j))
  have hpi_eq : Measure.pi μ = νU.map SignCube.vertex := by
    rw [pi_eq_map_signCubeVertex_of_sign_support hsupp]
    refine congr_arg (fun m : Measure (ι → Bool) ↦ m.map SignCube.vertex) ?_
    refine congr_arg Measure.pi (funext fun j ↦ ?_)
    exact congr_arg (bernoulliMeasure true false)
      (Subtype.ext (coe_clampUnit_of_mem_Icc (hp j)).symm)
  have hmap_fst : μProd.map (fun ω : ι → Bool × Bool ↦ fun j ↦ (ω j).1) = νB :=
    (Measure.pi_map_pi (μ := fun j : ι ↦ coordCouplingMeasure (p j)) (f := fun _ ↦ Prod.fst)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)).trans
      (congr_arg Measure.pi (funext fun j ↦ map_fst_coordCouplingMeasure (hp j)))
  have hmap_snd : μProd.map (fun ω : ι → Bool × Bool ↦ fun j ↦ (ω j).2) = νU :=
    (Measure.pi_map_pi (μ := fun j : ι ↦ coordCouplingMeasure (p j)) (f := fun _ ↦ Prod.snd)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)).trans
      (congr_arg Measure.pi (funext fun j ↦ map_snd_coordCouplingMeasure (hp j)))
  let U_A : Finset (ι → Bool) := Finset.univ.filter fun u : ι → Bool ↦ SignCube.vertex u ∈ A
  have hA_le_νU : (Measure.pi μ).real A ≤ νU.real (U_A : Set (ι → Bool)) := by
    let T : Finset (ι → ℝ) := U_A.image SignCube.vertex
    have hA_sub : A ⊆ (T : Set (ι → ℝ)) ∪ (Set.range SignCube.vertex)ᶜ := fun x hx ↦ by
      by_cases hrange : x ∈ Set.range SignCube.vertex
      · obtain ⟨u, rfl⟩ := hrange
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, by simp [U_A, hx], rfl⟩))
      · exact Or.inr hrange
    have hnull_compl : Measure.pi μ (Set.range SignCube.vertex)ᶜ = 0 := by
      have hrange_eq : Set.range (SignCube.vertex : (ι → Bool) → (ι → ℝ)) =
          ((Finset.univ.image SignCube.vertex : Finset (ι → ℝ)) : Set (ι → ℝ)) := by ext x; simp
      have hm : MeasurableSet (Set.range (SignCube.vertex : (ι → Bool) → (ι → ℝ))) :=
        hrange_eq ▸ Finset.measurableSet _
      rw [prob_compl_eq_zero_iff hm, hpi_eq, Measure.map_apply (measurable_signCubeVertex ι) hm,
        show SignCube.vertex ⁻¹' Set.range (SignCube.vertex : (ι → Bool) → (ι → ℝ)) = Set.univ by
          ext u; simp, measure_univ]
    have hA_le_T : (Measure.pi μ).real A ≤ (Measure.pi μ).real (T : Set (ι → ℝ)) :=
      (measureReal_mono hA_sub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (by simp [measureReal_def, hnull_compl]))
    have hT_eq : (Measure.pi μ).real (T : Set (ι → ℝ)) =
        νU.real (SignCube.vertex ⁻¹' (T : Set (ι → ℝ))) := by
      rw [hpi_eq, measureReal_def,
        Measure.map_apply (measurable_signCubeVertex ι) (Finset.measurableSet T), measureReal_def]
    have hpre_T : SignCube.vertex ⁻¹' (T : Set (ι → ℝ)) = (U_A : Set (ι → Bool)) := by
      ext u; simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, T]
      exact ⟨fun ⟨u', hu', heq⟩ ↦ SignCube.vertex_injective heq ▸ hu', fun hu ↦ ⟨u, hu, rfl⟩⟩
    rwa [hT_eq, hpre_T] at hA_le_T
  have hνU_eq : νU.real (U_A : Set (ι → Bool)) =
      ∑ b : ι → Bool, μProd.real {ω : ι → Bool × Bool |
        (fun j ↦ (ω j).1) = b ∧ SignCube.vertex (fun j ↦ (ω j).2) ∈ A} := by
    simp only [measureReal_def, ← hmap_snd,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    have hpre : (fun ω : ι → Bool × Bool ↦ fun j ↦ (ω j).2) ⁻¹' (U_A : Set (ι → Bool)) =
        ⋃ b ∈ (Finset.univ : Finset (ι → Bool)), {ω : ι → Bool × Bool |
          (fun j ↦ (ω j).1) = b ∧ SignCube.vertex (fun j ↦ (ω j).2) ∈ A} := by ext ω; simp [U_A]
    rw [hpre, measure_biUnion_finset
      (f := fun b : ι → Bool ↦ {ω : ι → Bool × Bool |
        (fun j ↦ (ω j).1) = b ∧ SignCube.vertex (fun j ↦ (ω j).2) ∈ A})
      (fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1))
      (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hνB_singleton : ∀ b : ι → Bool,
      μProd.real {ω : ι → Bool × Bool | (fun j ↦ (ω j).1) = b} = νB.real {b} := fun b ↦ by
    simp only [measureReal_def, ← hmap_fst,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]; rfl
  let act : (ι → Bool) → Finset ι := fun b ↦ Finset.univ.filter (fun j : ι ↦ b j = true)
  calc (Measure.pi μ).real A
      ≤ νU.real (U_A : Set (ι → Bool)) := hA_le_νU
    _ = ∑ b : ι → Bool, μProd.real {ω : ι → Bool × Bool |
          (fun j ↦ (ω j).1) = b ∧ SignCube.vertex (fun j ↦ (ω j).2) ∈ A} := hνU_eq
    _ ≤ ∑ b : ι → Bool, (1 / Real.sqrt (((act b).card : ℝ) + 1)) * νB.real {b} :=
        Finset.sum_le_sum fun b _ ↦ (fiber_antichain_bound hp hA b).trans_eq
          (by rw [hνB_singleton])
    _ ≤ 6 / Real.sqrt (Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ]) :=
        sum_inv_sqrt_active_card_le hp hvar (variance_sum_pi_of_sign_support hsupp)

/-- Existential-constant form of the antichain bound in `{1, -1}`-supported product probability
measures: there exists `C > 0` such that `(Measure.pi μ).real A ≤ C / √(Var[∑ z_j; Measure.pi μ])`
whenever `0 < Var[∑ z_j; Measure.pi μ]` and `IsAntichain (· ≤ ·) A`. -/
theorem exists_antichain_pi_measure_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)],
        (∀ j : ι, μ j ({1, -1} : Set ℝ) = 1) →
        0 < Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ] →
        ∀ {A : Set (ι → ℝ)}, IsAntichain (· ≤ ·) A →
          (Measure.pi μ).real A ≤
            C / Real.sqrt (Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ]) :=
  ⟨6, by norm_num, fun {ι} _ {μ} _ hsupp hvar {A} hA ↦ antichain_pi_measure_le hsupp hvar hA⟩

end AntichainBound

/-! ### 3. Full-support linear forms in `{1, -1}`-supported product measures -/

section LinearFormBound

/-- For any product probability measure `Measure.pi μ` on `ι → ℝ` supported on `{1, -1}^ι` with
strictly positive coordinate-sum variance, every vector `v : ι → ℝ` with `∀ j, v j ≠ 0` and every
threshold `γ : ℝ` satisfy
`(Measure.pi μ).real {z | v ⬝ᵥ z = γ} ≤ 6 / √(Var[fun z ↦ ∑ j, z j; Measure.pi μ])`. -/
theorem dotProduct_eq_pi_measure_le_of_ne_zero {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j : ι, μ j ({1, -1} : Set ℝ) = 1)
    (hvar : 0 < Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ])
    {v : ι → ℝ} (hv : ∀ j : ι, v j ≠ 0) (γ : ℝ) :
    (Measure.pi μ).real {z | v ⬝ᵥ z = γ} ≤
      6 / Real.sqrt (Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ]) := by
  let sSign : ι → ℝ := fun j ↦ if 0 < v j then 1 else -1
  let vAbs : ι → ℝ := fun j ↦ |v j|
  have hvAbs_pos : ∀ j : ι, 0 < vAbs j := fun j ↦ abs_pos.mpr (hv j)
  have hsSign_sq : ∀ j : ι, sSign j ^ 2 = 1 := fun j ↦ by dsimp [sSign]; split_ifs <;> norm_num
  have hsSign_mul : ∀ j : ι, vAbs j * sSign j = v j := fun j ↦ by
    dsimp [sSign, vAbs]; split_ifs with hpos
    · rw [mul_one, abs_of_pos hpos]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (hv j))]; ring
  let fCoord : ι → ℝ → ℝ := fun j x ↦ sSign j * x
  have hfCoord_meas : ∀ j : ι, Measurable (fCoord j) := fun j ↦ measurable_const.mul measurable_id
  let μ' : ι → Measure ℝ := fun j ↦ (μ j).map (fCoord j)
  have hprob' : ∀ j : ι, IsProbabilityMeasure (μ' j) := fun j ↦
    ⟨by rw [Measure.map_apply (hfCoord_meas j) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp' : ∀ j : ι, μ' j ({1, -1} : Set ℝ) = 1 := fun j ↦ by
    rw [Measure.map_apply (hfCoord_meas j) ((measurableSet_singleton (-1)).insert 1)]
    have hpre : fCoord j ⁻¹' ({1, -1} : Set ℝ) = ({1, -1} : Set ℝ) := by
      ext x; dsimp [fCoord, sSign]; split_ifs
      · simp
      · simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, neg_one_mul]
        constructor <;> rintro (h | h) <;> [exact Or.inr (by linarith);
          exact Or.inl (by linarith); exact Or.inr (by linarith); exact Or.inl (by linarith)]
    rw [hpre]; exact hsupp j
  let flip : (ι → ℝ) → (ι → ℝ) := fun z j ↦ fCoord j (z j)
  have hflip_meas : Measurable flip :=
    Measurable.of_eval fun j ↦ (hfCoord_meas j).comp (measurable_pi_apply j)
  have hsf' : ∀ j : ι, SigmaFinite ((μ j).map (fCoord j)) := fun j ↦ inferInstance
  have hmap_flip : (Measure.pi μ).map flip = Measure.pi μ' :=
    Measure.pi_map_pi (μ := μ) (f := fCoord) (fun j ↦ (hfCoord_meas j).aemeasurable)
  have hvar_eq : Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ'] =
      Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ] := by
    have hfun : (fun z : ι → ℝ ↦ ∑ j : ι, z j) = ∑ j : ι, fun z : ι → ℝ ↦ id (z j) := by
      ext z; simp
    rw [hfun, variance_sum_pi (fun j ↦ memLp_two_id_of_sign_support (hsupp' j)),
      variance_sum_pi (fun j ↦ memLp_two_id_of_sign_support (hsupp j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [μ', fCoord]; rw [variance_id_map (hfCoord_meas j).aemeasurable]
    change Var[fun x : ℝ ↦ sSign j * id x; μ j] = Var[id; μ j]
    rw [variance_const_mul, hsSign_sq j, one_mul]
  have hpre_eq : {z : ι → ℝ | v ⬝ᵥ z = γ} = flip ⁻¹' {y : ι → ℝ | vAbs ⬝ᵥ y = γ} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, dotProduct, flip, fCoord]
    rw [show ∑ j : ι, vAbs j * (sSign j * z j) = ∑ j : ι, v j * z j from
      Finset.sum_congr rfl fun j _ ↦ by linear_combination hsSign_mul j * z j]
  have hmeas_ev : MeasurableSet {y : ι → ℝ | vAbs ⬝ᵥ y = γ} := by
    have hm : Measurable (fun y : ι → ℝ ↦ vAbs ⬝ᵥ y) := by
      simp_rw [dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    exact hm (measurableSet_singleton γ)
  have hanti : IsAntichain (· ≤ ·) {y : ι → ℝ | vAbs ⬝ᵥ y = γ} := by
    intro x hx y hy hne hxy; simp only [Set.mem_ofPred_eq] at hx hy
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    have hlt : vAbs ⬝ᵥ x < vAbs ⬝ᵥ y :=
      Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hvAbs_pos j).le)
        ⟨j₀, Finset.mem_univ j₀,
          mul_lt_mul_of_pos_left (lt_of_le_of_ne (hxy j₀) hj₀) (hvAbs_pos j₀)⟩
    linarith
  have hmap_real : (Measure.pi μ).real (flip ⁻¹' {y : ι → ℝ | vAbs ⬝ᵥ y = γ}) =
      (Measure.pi μ').real {y : ι → ℝ | vAbs ⬝ᵥ y = γ} := by
    simp only [← hmap_flip, measureReal_def, Measure.map_apply hflip_meas hmeas_ev]
  rw [hpre_eq, hmap_real, ← hvar_eq]
  exact antichain_pi_measure_le hsupp' (hvar_eq.symm ▸ hvar) hanti

private lemma forall_ne_zero_of_ncard_support_eq_card {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : (Function.support v).ncard = Fintype.card ι) :
    ∀ j : ι, v j ≠ 0 := by
  classical
  rw [ncard_support_eq_card_filter] at hv
  have hall : Finset.univ.filter (fun j : ι ↦ v j ≠ 0) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hv])
  intro j
  have hmem : j ∈ Finset.univ.filter (fun j : ι ↦ v j ≠ 0) := by
    rw [hall]
    exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hmem).2

/-- Support-ncard form of full-support linear-form anti-concentration on `{1, -1}^ι`: for any
product probability measure `Measure.pi μ` with `μ j {1, -1} = 1` and positive coordinate-sum
variance, every `v : ι → ℝ` with `(Function.support v).ncard = Fintype.card ι` and `γ : ℝ` satisfy
`(Measure.pi μ).real {z | v ⬝ᵥ z = γ} ≤ 6 / √(Var[fun z ↦ ∑ j, z j; Measure.pi μ])`. -/
theorem dotProduct_eq_pi_measure_le {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j : ι, μ j ({1, -1} : Set ℝ) = 1)
    (hvar : 0 < Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ])
    {v : ι → ℝ} (hv : (Function.support v).ncard = Fintype.card ι) (γ : ℝ) :
    (Measure.pi μ).real {z | v ⬝ᵥ z = γ} ≤
      6 / Real.sqrt (Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ]) :=
  dotProduct_eq_pi_measure_le_of_ne_zero hsupp hvar
    (forall_ne_zero_of_ncard_support_eq_card hv) γ

/-- Existential-constant form of full-support linear-form anti-concentration in `{1, -1}`-supported
product probability measures: there exists `C > 0` such that whenever `μ j {1, -1} = 1`,
`0 < Var[fun z ↦ ∑ j, z j; Measure.pi μ]`, and `(Function.support v).ncard = Fintype.card ι`,
`(Measure.pi μ).real {z | v ⬝ᵥ z = γ} ≤ C / √(Var[fun z ↦ ∑ j, z j; Measure.pi μ])`. -/
theorem exists_dotProduct_eq_pi_measure_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)],
        (∀ j : ι, μ j ({1, -1} : Set ℝ) = 1) →
        0 < Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ] →
        ∀ {v : ι → ℝ}, (Function.support v).ncard = Fintype.card ι → ∀ (γ : ℝ),
          (Measure.pi μ).real {z | v ⬝ᵥ z = γ} ≤
            C / Real.sqrt (Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ]) :=
  ⟨6, by norm_num, fun {ι} _ {μ} _ hsupp hvar {v} hv γ ↦
    dotProduct_eq_pi_measure_le hsupp hvar hv γ⟩

end LinearFormBound

end Papers.arxiv_2105_13615
