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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.McDiarmid.Basic

/-!
# McDiarmid's Inequality and Uniform Unit-Cube Utilities

This module provides the probabilistic infrastructure for the formalization of
*Online Matching with High Probability* (`arXiv:2112.07228`):

* `Papers.arxiv_2112_07228.uniformCube`: the uniform probability measure on `[0, 1]^ι`.
* `Papers.arxiv_2112_07228.mcdiarmid_lower_tail` and
  `Papers.arxiv_2112_07228.mcdiarmid_inequality`: strict lower-tail McDiarmid's inequality
  (Lemma `lem:mcdiarmid`), derived from
  `TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences` via a strict Chernoff bound.
* `Papers.arxiv_2112_07228.orderSimplex`,
  `Papers.arxiv_2112_07228.integral_eq_avg_of_orderSimplex`, and
  `Papers.arxiv_2112_07228.measureReal_eq_avg_of_orderSimplex`: exact correspondence between
  i.i.d. uniform continuous ranks in `[0, 1]^ι` and uniformly random permutations of `ι`.
* `Papers.arxiv_2112_07228.measurable_of_score_order`: measurability criterion for functions
  piecewise measurable with respect to pairwise score comparisons.
-/

public section

namespace Papers.arxiv_2112_07228

open MeasureTheory
open scoped NNReal ENNReal

/-- The uniform probability distribution on the unit cube `[0, 1]^ι`. -/
noncomputable abbrev uniformCube (ι : Type*) [Fintype ι] :
    Measure (ι → unitInterval) :=
  Measure.pi (fun _ : ι => (volume : Measure unitInterval))

/-- Restricting coordinates of `uniformCube ι` to a finite subset `T : Finset ι` is
measure-preserving onto `uniformCube T`. -/
theorem measurePreserving_restrict_uniformCube {ι : Type*} [Fintype ι]
    (T : Finset ι) :
    MeasurePreserving (fun (x : ι → unitInterval) (u : T) => x u.1)
      (uniformCube ι) (uniformCube T) := by
  classical
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : ι => unitInterval) (μ := fun _ : ι => (volume : Measure unitInterval))
    (fun u : ι => u ∈ T)
  have h2 := measurePreserving_fst
    (μ := @Measure.pi {u : ι // u ∈ T} (fun _ => unitInterval) (Subtype.fintype fun u => u ∈ T)
      _ (fun _ => (volume : Measure unitInterval)))
    (ν := Measure.pi (fun _ : {u : ι // u ∉ T} => (volume : Measure unitInterval)))
  have hcomp : MeasurePreserving (fun (x : ι → unitInterval) (u : T) => x u.1)
      (uniformCube ι)
      (@Measure.pi {u : ι // u ∈ T} (fun _ => unitInterval) (Subtype.fintype fun u => u ∈ T)
        _ (fun _ => (volume : Measure unitInterval))) :=
    h2.comp h1
  convert hcomp using 1
  congr 1
  exact Subsingleton.elim _ _

/-! ### Strict one-sided McDiarmid's inequality -/

/-- Strict Chernoff bound for a sub-Gaussian random variable with positive variance proxy `v > 0`:
for `t > 0`, `P(Z > t) < exp (-t^2 / (2 * v))`. -/
private theorem measureReal_gt_lt_exp_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : ProbabilityTheory.HasSubgaussianMGF Z v μ)
    (hZm : Measurable Z) (hv : (0 : ℝ) < (v : ℝ)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < Z ω} < Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  set lam : ℝ := t / (v : ℝ) with hlam_def
  have hlam : 0 < lam := div_pos ht hv
  set S : Set Ω := {ω | t < Z ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hZm
  set g : Ω → ℝ := S.indicator (fun _ => Real.exp (lam * t))
  set h : Ω → ℝ := fun ω => Real.exp (lam * Z ω)
  have hg_int : Integrable g μ := (integrable_const _).indicator hS
  have hh_int : Integrable h μ := hZ.integrable_exp_mul lam
  have hpt : ∀ ω, g ω < h ω := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [g, Set.indicator_of_mem hω, h]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hω hlam)
    · simp only [g, Set.indicator_of_notMem hω, h]
      exact Real.exp_pos _
  have hdiff_pos : 0 < ∫ ω, (h ω - g ω) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.mpr (hpt ω).le) (hh_int.sub hg_int)]
    have hsupp : Function.support (fun ω => h ω - g ω) = Set.univ := by
      ext ω
      simp [Function.mem_support, sub_ne_zero, (hpt ω).ne']
    rw [hsupp]
    simp
  have hint_lt : ∫ ω, g ω ∂μ < ∫ ω, h ω ∂μ := by
    rw [integral_sub hh_int hg_int] at hdiff_pos
    linarith
  have hg_val : ∫ ω, g ω ∂μ = μ.real S * Real.exp (lam * t) := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
  have hmgf : ∫ ω, h ω ∂μ ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2) := by
    simpa [h, ProbabilityTheory.mgf] using hZ.mgf_le lam
  have hmul_lt : μ.real S * Real.exp (lam * t) < Real.exp ((v : ℝ) * lam ^ 2 / 2) :=
    hg_val ▸ hint_lt.trans_le hmgf
  have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
  have hdiv : μ.real S < Real.exp ((v : ℝ) * lam ^ 2 / 2) / Real.exp (lam * t) :=
    (lt_div_iff₀ hexp_pos).mpr hmul_lt
  rw [← Real.exp_sub] at hdiv
  have hexp_eq : (v : ℝ) * lam ^ 2 / 2 - lam * t = -t ^ 2 / (2 * (v : ℝ)) := by
    rw [hlam_def]
    field_simp [hv.ne']
    ring
  rwa [hexp_eq] at hdiv

/-- **McDiarmid's Inequality** on `[0, 1]^ι` (strict lower-tail form, arbitrary finite index type).
Derived from `TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences`. -/
theorem mcdiarmid_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → unitInterval) → ℝ) (hf : Measurable f) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hc_pos : 0 < ∑ i, c i ^ 2)
    (hbd : ∀ (x : ι → unitInterval) (i : ι) (θ : unitInterval),
      |f (Function.update x i θ) - f x| ≤ c i)
    {t : ℝ} (ht : 0 < t) :
    (uniformCube ι).real {x | f x < (∫ y, f y ∂uniformCube ι) - t} <
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hbd' : ∀ (i : ι) (x x' : ι → unitInterval),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i := by
    intro i x x' hxx'
    have hx' : x' = Function.update x i (x' i) := by
      funext l
      by_cases hl : l = i
      · subst hl; simp
      · rw [Function.update_of_ne hl]; exact (hxx' l hl).symm
    rw [hx', abs_sub_comm]
    exact hbd x i (x' i)
  have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : ι => (volume : Measure unitInterval)) f hf c hbd'
  have hneg := hsub.neg
  set v : ℝ≥0 := ∑ i, (c i).toNNReal ^ 2 / 4
  have hv_coe : (v : ℝ) = (∑ i, c i ^ 2) / 4 := by
    rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hv_pos : (0 : ℝ) < (v : ℝ) := by rw [hv_coe]; positivity
  have hZm : Measurable (-(fun x => f x - ∫ y, f y ∂uniformCube ι)) :=
    (hf.sub measurable_const).neg
  have htail := measureReal_gt_lt_exp_of_hasSubgaussianMGF hneg hZm hv_pos ht
  have hset : {x | f x < (∫ y, f y ∂uniformCube ι) - t} =
      {x | t < (-(fun x => f x - ∫ y, f y ∂uniformCube ι)) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  have hexp : -t ^ 2 / (2 * (v : ℝ)) = -2 * t ^ 2 / ∑ i, c i ^ 2 := by
    rw [hv_coe]
    field_simp [hc_pos.ne']
    ring
  rw [hset, ← hexp]
  exact htail

/-- **Lemma `lem:mcdiarmid` (`main.tex:101–112`, McDiarmid's Inequality [McDiarmid 1989]):**
for `c : Fin n → ℝ` with `c_i ≥ 0` and `∑ c_i^2 > 0`, a measurable function
`f : [0, 1]^n → ℝ` with coordinate differences bounded by `c_i`, and `t > 0`,
`P[f(x) < E[f] - t] < exp (-2 t^2 / ∑ c_i^2)` under the uniform distribution on `[0, 1]^n`. -/
theorem mcdiarmid_inequality {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hc_pos : 0 < ∑ i, c i ^ 2)
    (f : (Fin n → unitInterval) → ℝ) (hf : Measurable f)
    (hbd : ∀ (x : Fin n → unitInterval) (i : Fin n) (θ : unitInterval),
      |f (Function.update x i θ) - f x| ≤ c i)
    {t : ℝ} (ht : 0 < t) :
    (uniformCube (Fin n)).real {x | f x < (∫ y, f y ∂uniformCube (Fin n)) - t} <
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) :=
  mcdiarmid_lower_tail f hf c hc hc_pos hbd ht

/-! ### Measurability via finite pairwise score-comparison cells -/

/-- Boolean pairwise comparison matrix for coordinate scores `score i (x i)`. -/
noncomputable def scoreCmpMatrix {ι : Type*} (score : ι → unitInterval → ℝ)
    (x : ι → unitInterval) : ι × ι → Bool :=
  fun p => decide (score p.1 (x p.1) ≤ score p.2 (x p.2))

theorem scoreCmpMatrix_apply {ι : Type*} (score : ι → unitInterval → ℝ)
    (x : ι → unitInterval) (p : ι × ι) :
    scoreCmpMatrix score x p = decide (score p.1 (x p.1) ≤ score p.2 (x p.2)) := by
  rfl

theorem measurable_scoreCmpMatrix {ι : Type*}
    (score : ι → unitInterval → ℝ) (hscore : ∀ i, Measurable (score i)) :
    Measurable (scoreCmpMatrix score) := by
  classical
  refine Measurable.of_eval fun p => ?_
  have hle : MeasurableSet {x : ι → unitInterval | score p.1 (x p.1) ≤ score p.2 (x p.2)} :=
    measurableSet_le ((hscore p.1).comp (measurable_pi_apply p.1))
      ((hscore p.2).comp (measurable_pi_apply p.2))
  intro s _
  change MeasurableSet ((fun x : ι → unitInterval =>
    decide (score p.1 (x p.1) ≤ score p.2 (x p.2))) ⁻¹' s)
  have hpre : (fun x : ι → unitInterval => decide (score p.1 (x p.1) ≤ score p.2 (x p.2))) ⁻¹' s =
      (if true ∈ s then {x | score p.1 (x p.1) ≤ score p.2 (x p.2)} else ∅) ∪
      (if false ∈ s then {x | score p.1 (x p.1) ≤ score p.2 (x p.2)}ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union]
    by_cases h : score p.1 (x p.1) ≤ score p.2 (x p.2)
    · simp [h]
    · simp [h]
  rw [hpre]
  exact MeasurableSet.union (by split_ifs <;> simp [hle]) (by split_ifs <;> simp [hle.compl])

/-- If `f` agrees on each score-comparison cell `scoreCmpMatrix score x = M` with a measurable
function `piece M`, then `f` is measurable. -/
theorem measurable_of_score_order_piecewise {ι : Type*} [Finite ι]
    (score : ι → unitInterval → ℝ) (hscore : ∀ i, Measurable (score i))
    (piece : (ι × ι → Bool) → (ι → unitInterval) → ℝ)
    (hpiece : ∀ M, Measurable (piece M))
    (f : (ι → unitInterval) → ℝ)
    (hf : ∀ x, f x = piece (scoreCmpMatrix score x) x) :
    Measurable f := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have heq : f = fun x =>
      ∑ M : ι × ι → Bool, if scoreCmpMatrix score x = M then piece M x else 0 := by
    funext x
    rw [Finset.sum_ite_eq Finset.univ (scoreCmpMatrix score x) (fun M => piece M x)]
    simp [hf x]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun M _ => ?_
  have hM : MeasurableSet {x : ι → unitInterval | scoreCmpMatrix score x = M} :=
    (measurable_scoreCmpMatrix score hscore) (MeasurableSet.singleton M)
  exact Measurable.ite hM (hpiece M) measurable_const

/-- If `f` depends only on the pairwise score comparison matrix `scoreCmpMatrix score x`, then `f`
is measurable. -/
theorem measurable_of_score_order {ι : Type*} [Finite ι]
    (score : ι → unitInterval → ℝ) (hscore : ∀ i, Measurable (score i))
    (f : (ι → unitInterval) → ℝ)
    (hdep : ∀ x y, scoreCmpMatrix score x = scoreCmpMatrix score y → f x = f y) :
    Measurable f := by
  classical
  let piece : (ι × ι → Bool) → (ι → unitInterval) → ℝ := fun M _ =>
    if h : ∃ x, scoreCmpMatrix score x = M then f h.choose else 0
  refine measurable_of_score_order_piecewise score hscore piece (fun _ => measurable_const) f ?_
  intro x
  have hex : ∃ y, scoreCmpMatrix score y = scoreCmpMatrix score x := ⟨x, rfl⟩
  simp only [piece, dite_eq_left hex]
  exact hdep x hex.choose hex.choose_spec.symm

/-! ### Order simplices and uniform random permutations on `[0, 1]^ι` -/

/-- The open order simplex associated with a ranking bijection `π : ι ≃ Fin (Fintype.card ι)`:
points `x ∈ [0, 1]^ι` strictly ordered according to `π`. -/
def orderSimplex {ι : Type*} [Fintype ι] (π : ι ≃ Fin (Fintype.card ι)) :
    Set (ι → unitInterval) :=
  {x | ∀ u v, π u < π v → x u < x v}

theorem mem_orderSimplex_iff {ι : Type*} [Fintype ι] {π : ι ≃ Fin (Fintype.card ι)}
    {x : ι → unitInterval} :
    x ∈ orderSimplex π ↔ ∀ u v, π u < π v → x u < x v := by
  rfl

theorem measurableSet_orderSimplex {ι : Type*} [Fintype ι] (π : ι ≃ Fin (Fintype.card ι)) :
    MeasurableSet (orderSimplex π) := by
  have h : orderSimplex π =
      ⋂ p : {p : ι × ι // π p.1 < π p.2}, {x : ι → unitInterval | x p.1.1 < x p.1.2} := by
    ext x
    simp [orderSimplex]
  rw [h]
  exact MeasurableSet.iInter fun p =>
    measurableSet_lt (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)

theorem pairwiseDisjoint_orderSimplex {ι : Type*} [Fintype ι] :
    Pairwise fun π₁ π₂ : ι ≃ Fin (Fintype.card ι) =>
      Disjoint (orderSimplex π₁) (orderSimplex π₂) := by
  intro π₁ π₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hne_fun : ∃ u, π₁ u ≠ π₂ u := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  have hinv : ∃ u v, π₁ u < π₁ v ∧ π₂ v < π₂ u := by
    classical
    let S : Finset ι := Finset.univ.filter fun u => π₁ u ≠ π₂ u
    have hSne : S.Nonempty := by
      obtain ⟨u, hu⟩ := hne_fun
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    obtain ⟨u, huS, humin⟩ := S.exists_min_image π₁ hSne
    have hune : π₁ u ≠ π₂ u := (Finset.mem_filter.mp huS).2
    let v := π₂.symm (π₁ u)
    have huv : v ≠ u := by
      intro h
      apply hune
      have := congrArg π₂ h
      simpa [v] using this
    have hv_not_lt : ¬ (π₁ v < π₁ u) := by
      intro hlt
      have hv_eq : π₁ v = π₂ v := by
        by_contra hvne
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvne⟩
        exact not_le_of_gt hlt (humin v hvS)
      have : π₂ v = π₁ u := π₂.apply_symm_apply (π₁ u)
      exact hlt.ne (hv_eq.trans this)
    have h1 : π₁ u < π₁ v :=
      lt_of_le_of_ne (not_lt.mp hv_not_lt) (fun h => huv (π₁.injective h.symm))
    by_cases hcmp : π₁ u < π₂ u
    · exact ⟨u, v, h1, by simpa [v] using hcmp⟩
    · have hgt : π₂ u < π₁ u := lt_of_le_of_ne (not_lt.mp hcmp) hune.symm
      let w := π₁.symm (π₂ u)
      have hw_lt : π₁ w < π₁ u := by simpa [w] using hgt
      have hw_eq : π₁ w = π₂ w := by
        by_contra hwne
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwne⟩
        exact not_le_of_gt hw_lt (humin w hwS)
      have : π₂ w = π₂ u := by simpa [w] using hw_eq.symm
      exact absurd (π₂.injective this) (fun h => hw_lt.ne (congrArg π₁ h))
  obtain ⟨u, v, h1, h2⟩ := hinv
  exact lt_asymm (hx₁ u v h1) (hx₂ v u h2)

/-- Coordinate equality `{x | x u = x v}` for `u ≠ v` has measure `0` under `uniformCube ι`. -/
private theorem measure_eq_coord_zero {ι : Type*} [Fintype ι]
    {u v : ι} (huv : u ≠ v) :
    uniformCube ι {x | x u = x v} = 0 := by
  classical
  have hm : MeasurableSet {x : ι → unitInterval | x u = x v} :=
    measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)
  have hind : Measurable ({x : ι → unitInterval | x u = x v}.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hm
  rw [← lintegral_indicator_one hm]
  change ∫⁻ x, {x : ι → unitInterval | x u = x v}.indicator (fun _ => (1 : ℝ≥0∞)) x
      ∂Measure.pi (fun _ : ι => (volume : Measure unitInterval)) = 0
  rw [← TauCeti.lintegral_pi_update (fun _ : ι => (volume : Measure unitInterval)) hind u]
  have hinner : ∀ x : ι → unitInterval,
      ∫⁻ y : unitInterval,
        {z : ι → unitInterval | z u = z v}.indicator (fun _ => (1 : ℝ≥0∞))
          (Function.update x u y) ∂volume = 0 := by
    intro x
    have hfun : (fun y : unitInterval =>
        {z : ι → unitInterval | z u = z v}.indicator (fun _ => (1 : ℝ≥0∞))
          (Function.update x u y)) =
        ({x v} : Set unitInterval).indicator 1 := by
      funext y
      by_cases hy : y = x v
      · simp [hy, Function.update_self, Function.update_of_ne huv.symm]
      · simp [hy, Function.update_self, Function.update_of_ne huv.symm]
    rw [hfun, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]
  simp [hinner]

/-- Almost every point in `[0, 1]^ι` has pairwise distinct coordinates. -/
theorem ae_injective_uniformCube {ι : Type*} [Fintype ι] :
    ∀ᵐ x ∂uniformCube ι, Function.Injective x := by
  have hcompl : {x : ι → unitInterval | ¬ Function.Injective x} =
      ⋃ p : {p : ι × ι // p.1 ≠ p.2}, {x : ι → unitInterval | x p.1.1 = x p.1.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨u, v, heq, hne⟩
      exact ⟨(u, v), hne, heq⟩
    · rintro ⟨⟨u, v⟩, hne, heq⟩
      exact ⟨u, v, heq, hne⟩
  rw [ae_iff]
  change uniformCube ι {x : ι → unitInterval | ¬ Function.Injective x} = 0
  rw [hcompl]
  exact measure_iUnion_null fun p => measure_eq_coord_zero p.2

/-- Every injective `x : ι → unitInterval` belongs to some `orderSimplex π`. -/
private theorem exists_mem_orderSimplex_of_injective {ι : Type*} [Fintype ι]
    {x : ι → unitInterval} (hx : Function.Injective x) :
    ∃ π : ι ≃ Fin (Fintype.card ι), x ∈ orderSimplex π := by
  classical
  let s : Finset unitInterval := Finset.univ.image x
  have hscard : s.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
  let eS : Fin (Fintype.card ι) ≃o s := s.orderIsoOfFin hscard
  let eX : ι ≃ s :=
    Equiv.ofBijective (fun u => ⟨x u, Finset.mem_image_of_mem x (Finset.mem_univ u)⟩)
      ⟨fun u v h => hx (congrArg Subtype.val h),
        fun ⟨y, hy⟩ => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨u, rfl⟩⟩
  refine ⟨eX.trans eS.toEquiv.symm, fun u v huv => ?_⟩
  have hlt : eS (eX.trans eS.toEquiv.symm u) < eS (eX.trans eS.toEquiv.symm v) :=
    eS.strictMono huv
  have hlt' : eX u < eX v := by simpa [Equiv.trans_apply] using hlt
  exact Subtype.mk_lt_mk.mp hlt'

/-- All order simplices have identical measure under `uniformCube ι`. -/
private theorem measure_orderSimplex_eq_of_perm {ι : Type*} [Fintype ι]
    (π₁ π₂ : ι ≃ Fin (Fintype.card ι)) :
    uniformCube ι (orderSimplex π₁) = uniformCube ι (orderSimplex π₂) := by
  let e : ι ≃ ι := π₁.trans π₂.symm
  let φ : (ι → unitInterval) ≃ᵐ (ι → unitInterval) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => unitInterval) e
  have hmp : MeasurePreserving φ (uniformCube ι) (uniformCube ι) :=
    measurePreserving_piCongrLeft (fun _ : ι => (volume : Measure unitInterval)) e
  have hpre : φ ⁻¹' orderSimplex π₂ = orderSimplex π₁ := by
    ext x
    simp only [Set.mem_preimage, orderSimplex, Set.mem_ofPred_eq]
    constructor
    · intro hx u v huv
      have h1 : φ x (e u) = x u :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => unitInterval) e x u
      have h2 : φ x (e v) = x v :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => unitInterval) e x v
      rw [← h1, ← h2]
      refine hx (e u) (e v) ?_
      simpa [e] using huv
    · intro hx u v huv
      have h1 : φ x u = x (e.symm u) := by
        have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => unitInterval) e x
          (e.symm u)
        simpa using this
      have h2 : φ x v = x (e.symm v) := by
        have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => unitInterval) e x
          (e.symm v)
        simpa using this
      rw [h1, h2]
      refine hx (e.symm u) (e.symm v) ?_
      simpa [e] using huv
  rw [← hpre, hmp.measure_preimage (measurableSet_orderSimplex π₂).nullMeasurableSet]

/-- Each order simplex `orderSimplex π` has probability `1 / |ι|!` under `uniformCube ι`. -/
theorem measure_orderSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : ι ≃ Fin (Fintype.card ι)) :
    uniformCube ι (orderSimplex π) =
      ((Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞))⁻¹ := by
  have hunion : uniformCube ι (⋃ τ : ι ≃ Fin (Fintype.card ι), orderSimplex τ) = 1 := by
    have hsub : {x : ι → unitInterval | Function.Injective x} ⊆
        ⋃ τ : ι ≃ Fin (Fintype.card ι), orderSimplex τ := by
      intro x hx
      obtain ⟨τ, hτ⟩ := exists_mem_orderSimplex_of_injective hx
      exact Set.mem_iUnion.mpr ⟨τ, hτ⟩
    have h1 : uniformCube ι {x : ι → unitInterval | Function.Injective x} = 1 := by
      have hcompl : uniformCube ι {x : ι → unitInterval | Function.Injective x}ᶜ = 0 := by
        change uniformCube ι {x : ι → unitInterval | ¬ Function.Injective x} = 0
        exact ae_iff.mp (ae_injective_uniformCube (ι := ι))
      have hm : uniformCube ι Set.univ ≤
          uniformCube ι {x : ι → unitInterval | Function.Injective x} +
            uniformCube ι {x : ι → unitInterval | Function.Injective x}ᶜ := by
        calc uniformCube ι Set.univ
            = uniformCube ι ({x | Function.Injective x} ∪ {x | Function.Injective x}ᶜ) := by
              rw [Set.union_compl_self]
          _ ≤ _ := measure_union_le _ _
      rw [measure_univ, hcompl, add_zero] at hm
      exact le_antisymm prob_le_one hm
    exact le_antisymm prob_le_one (h1 ▸ measure_mono hsub)
  rw [measure_iUnion pairwiseDisjoint_orderSimplex measurableSet_orderSimplex] at hunion
  rw [tsum_fintype] at hunion
  have hconst : ∑ τ : ι ≃ Fin (Fintype.card ι), uniformCube ι (orderSimplex τ) =
      (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞) * uniformCube ι (orderSimplex π) := by
    calc ∑ τ : ι ≃ Fin (Fintype.card ι), uniformCube ι (orderSimplex τ)
        = ∑ _τ : ι ≃ Fin (Fintype.card ι), uniformCube ι (orderSimplex π) :=
          Finset.sum_congr rfl fun τ _ => measure_orderSimplex_eq_of_perm τ π
      _ = (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞) * uniformCube ι (orderSimplex π) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hconst] at hunion
  have hne0 : (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnetop : (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc uniformCube ι (orderSimplex π)
      = 1 * uniformCube ι (orderSimplex π) := (one_mul _).symm
    _ = ((Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞))⁻¹ *
          ((Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞) * uniformCube ι (orderSimplex π)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop]
    _ = ((Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ≥0∞))⁻¹ := by
        rw [hunion, mul_one]

theorem measureReal_orderSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : ι ≃ Fin (Fintype.card ι)) :
    (uniformCube ι).real (orderSimplex π) =
      ((Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ))⁻¹ := by
  simp [Measure.real, measure_orderSimplex]

/-- If `f : (ι → unitInterval) → ℝ` is constant with value `F π` on each open order simplex
`orderSimplex π`, then its expectation under `uniformCube ι` is the uniform average of `F π`. -/
theorem integral_eq_avg_of_orderSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → unitInterval) → ℝ) (F : (ι ≃ Fin (Fintype.card ι)) → ℝ)
    (hf : ∀ π, ∀ x ∈ orderSimplex π, f x = F π) :
    ∫ x, f x ∂uniformCube ι =
      (∑ π : ι ≃ Fin (Fintype.card ι), F π) /
        (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ) := by
  let g : (ι → unitInterval) → ℝ :=
    fun x => ∑ π : ι ≃ Fin (Fintype.card ι), (orderSimplex π).indicator (fun _ => F π) x
  have hfg : f =ᵐ[uniformCube ι] g := by
    filter_upwards [ae_injective_uniformCube (ι := ι)] with x hx
    obtain ⟨π, hπ⟩ := exists_mem_orderSimplex_of_injective hx
    rw [hf π x hπ]
    dsimp only [g]
    rw [Finset.sum_eq_single π]
    · simp [Set.indicator_of_mem hπ]
    · intro τ _ hτ
      have hnot : x ∉ orderSimplex τ :=
        Set.disjoint_left.mp (pairwiseDisjoint_orderSimplex hτ.symm) hπ
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ π) h
  rw [integral_congr_ae hfg]
  rw [integral_finsetSum Finset.univ fun π _ =>
    (integrable_const (F π)).indicator (measurableSet_orderSimplex π)]
  have hterm : ∀ π : ι ≃ Fin (Fintype.card ι),
      ∫ x, (orderSimplex π).indicator (fun _ => F π) x ∂uniformCube ι =
        ((Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ))⁻¹ * F π := fun π => by
    rw [integral_indicator (measurableSet_orderSimplex π), setIntegral_const, smul_eq_mul,
      measureReal_orderSimplex]
  simp_rw [hterm, ← Finset.mul_sum, div_eq_inv_mul]

/-- If `f` agrees with `F π` on each `orderSimplex π`, then the probability of `P (f x)` under
`uniformCube ι` equals the uniform fraction of permutations `π` satisfying `P (F π)`. -/
theorem measureReal_eq_avg_of_orderSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → unitInterval) → ℝ) (F : (ι ≃ Fin (Fintype.card ι)) → ℝ)
    (hf : ∀ π, ∀ x ∈ orderSimplex π, f x = F π)
    (P : ℝ → Prop) [DecidablePred P] :
    (uniformCube ι).real {x | P (f x)} =
      ((Finset.univ.filter fun π : ι ≃ Fin (Fintype.card ι) => P (F π)).card : ℝ) /
        (Fintype.card (ι ≃ Fin (Fintype.card ι)) : ℝ) := by
  let A : Finset (ι ≃ Fin (Fintype.card ι)) := Finset.univ.filter fun π => P (F π)
  let S : Set (ι → unitInterval) := ⋃ π ∈ A, orderSimplex π
  have hae : ({x | P (f x)} : Set (ι → unitInterval)) =ᵐ[uniformCube ι] S := by
    have hset : ∀ᵐ x ∂uniformCube ι, x ∈ ({x | P (f x)} : Set (ι → unitInterval)) ↔ x ∈ S := by
      filter_upwards [ae_injective_uniformCube (ι := ι)] with x hx
      obtain ⟨π, hπ⟩ := exists_mem_orderSimplex_of_injective hx
      simp only [S, A, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      change P (f x) ↔ ∃ τ, P (F τ) ∧ x ∈ orderSimplex τ
      rw [hf π x hπ]
      constructor
      · intro hP
        exact ⟨π, hP, hπ⟩
      · rintro ⟨τ, hP, hτ⟩
        by_cases h : τ = π
        · rwa [← h]
        · exact absurd hτ (Set.disjoint_left.mp (pairwiseDisjoint_orderSimplex (Ne.symm h)) hπ)
    exact Filter.eventuallyEqSet_iff.mpr hset
  rw [Measure.real, measure_congr hae]
  have hdisj : Set.PairwiseDisjoint (A : Set (ι ≃ Fin (Fintype.card ι))) orderSimplex :=
    fun _ _ _ _ h => pairwiseDisjoint_orderSimplex h
  rw [measure_biUnion_finset hdisj (fun π _ => measurableSet_orderSimplex π)]
  simp_rw [measure_orderSimplex]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

end Papers.arxiv_2112_07228
