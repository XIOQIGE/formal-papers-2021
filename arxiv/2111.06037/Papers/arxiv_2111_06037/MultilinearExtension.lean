module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Constrained Stochastic
   Submodular Maximization with State-Dependent Costs", arXiv:2111.06037 (v1),
   https://arxiv.org/abs/2111.06037. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06037.Preliminaries
public import Mathlib.Analysis.Convex.Hull

/-!
# Multilinear Extension, Outer Constraint Polytope, and Product State Measure

This module formalizes the continuous relaxation machinery from Section 3 of Shaojie Tang,
*Constrained Stochastic Submodular Maximization with State-Dependent Costs*, under standard Lean
axioms:

1. **Outer Constraint Polytope**: characteristic vectors `setIndicatorVec`, convex hull relaxation
   `outerPolytope`, and scaled polytopes `scaledOuterPolytope` with box bounds and monotonicity
   in the scaling factor.
2. **Multilinear Extension and Coordinatewise Calculus**: the multilinear extension
   `multilinearExtension` of a set function `fbar : Finset I → ℝ`, coordinatewise discrete
   partials `multilinearMarginal`, affine coordinate decomposition, Lipschitz bounds on marginals,
   and the second-order step lower bound `multilinearExtension_step_lower_bound`.
3. **Product State Distribution and Expectation Bridge**: the coordinate mixture distribution
   `mixedCoordPMF`, the product state distribution `mixedStatePMF` over `[0; B]^I`, expectation
   `mixedStateExpectation`, exact equality `multilinearExtension_eq_mixedStateExpectation` with
   the multilinear extension of `subsetExpectedUtility`, and the diminishing-returns marginal
   comparison `expect_join_unitExtVec_sub_le`.
-/

public section

namespace Papers.arxiv_2111_06037

open scoped BigOperators ENNReal

/-! ### Outer constraint polytope -/

section OuterPolytope

variable {I : Type*}

/-- Characteristic indicator vector $\mathbf{1}_S \in \mathbb{R}^I$ of a finite subset
$S \subseteq I$. -/
def setIndicatorVec [DecidableEq I] (S : Finset I) : I → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Unfolding formula for `setIndicatorVec`. -/
lemma setIndicatorVec_def [DecidableEq I] (S : Finset I) :
    setIndicatorVec S = fun i ↦ if i ∈ S then 1 else 0 := by unfold setIndicatorVec; rfl

/-- Pointwise evaluation of `setIndicatorVec`. -/
@[simp, grind =]
lemma setIndicatorVec_apply [DecidableEq I] (S : Finset I) (i : I) :
    setIndicatorVec S i = if i ∈ S then 1 else 0 := by unfold setIndicatorVec; rfl

/-- Evaluating `setIndicatorVec S` at an element `i ∈ S` gives `1`. -/
lemma setIndicatorVec_of_mem [DecidableEq I] {S : Finset I} {i : I} (hi : i ∈ S) :
    setIndicatorVec S i = 1 := by simp [hi]

/-- Evaluating `setIndicatorVec S` at an element `i ∉ S` gives `0`. -/
lemma setIndicatorVec_of_notMem [DecidableEq I] {S : Finset I} {i : I} (hi : i ∉ S) :
    setIndicatorVec S i = 0 := by simp [hi]

/-- Every coordinate of `setIndicatorVec S` is nonnegative. -/
lemma setIndicatorVec_nonneg [DecidableEq I] (S : Finset I) (i : I) :
    0 ≤ setIndicatorVec S i := by simp only [setIndicatorVec_apply]; split_ifs <;> norm_num

/-- Every coordinate of `setIndicatorVec S` is at most `1`. -/
lemma setIndicatorVec_le_one [DecidableEq I] (S : Finset I) (i : I) :
    setIndicatorVec S i ≤ 1 := by simp only [setIndicatorVec_apply]; split_ifs <;> norm_num

/-- The indicator vector of the empty set is `0`. -/
@[simp]
lemma setIndicatorVec_empty [DecidableEq I] : (setIndicatorVec (∅ : Finset I)) = 0 := by
  ext i; simp

/-- Polytope relaxation $P_{\mathcal{I}^{out}} = \mathrm{conv}\{\mathbf{1}_S \mid S \in
\mathcal{I}^{out}\} \subseteq [0, 1]^I$ of an outer constraint family. -/
def outerPolytope [DecidableEq I] (outerFamily : Set (Finset I)) : Set (I → ℝ) :=
  convexHull ℝ (setIndicatorVec '' outerFamily)

/-- Unfolding formula for `outerPolytope`. -/
lemma outerPolytope_def [DecidableEq I] (outerFamily : Set (Finset I)) :
    outerPolytope outerFamily = convexHull ℝ (setIndicatorVec '' outerFamily) := by
  unfold outerPolytope; rfl

/-- `outerPolytope outerFamily` is a convex subset of `I → ℝ`. -/
lemma convex_outerPolytope [DecidableEq I] (outerFamily : Set (Finset I)) :
    Convex ℝ (outerPolytope outerFamily) := by
  rw [outerPolytope_def]; exact convex_convexHull ℝ _

/-- For every `S ∈ outerFamily`, `setIndicatorVec S` belongs to `outerPolytope outerFamily`. -/
lemma setIndicatorVec_mem_outerPolytope [DecidableEq I] {outerFamily : Set (Finset I)}
    {S : Finset I} (hS : S ∈ outerFamily) : setIndicatorVec S ∈ outerPolytope outerFamily := by
  rw [outerPolytope_def]; exact subset_convexHull ℝ _ ⟨S, hS, rfl⟩

/-- When `∅ ∈ outerFamily`, `0` belongs to `outerPolytope outerFamily`. -/
lemma zero_mem_outerPolytope [DecidableEq I] {outerFamily : Set (Finset I)}
    (hempty : ∅ ∈ outerFamily) : (0 : I → ℝ) ∈ outerPolytope outerFamily := by
  rw [← setIndicatorVec_empty (I := I)]; exact setIndicatorVec_mem_outerPolytope hempty

/-- Every vector in `outerPolytope outerFamily` is coordinatewise nonnegative. -/
lemma outerPolytope_nonneg [DecidableEq I] {outerFamily : Set (Finset I)} {x : I → ℝ}
    (hx : x ∈ outerPolytope outerFamily) (i : I) : 0 ≤ x i := by
  rw [outerPolytope_def] at hx
  refine convexHull_min ?_ (show Convex ℝ {y : I → ℝ | 0 ≤ y i} from
    fun _ hy₁ _ hy₂ _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)) hx
  rintro y ⟨S, _, rfl⟩; exact setIndicatorVec_nonneg S i

/-- Every vector in `outerPolytope outerFamily` is coordinatewise at most `1`. -/
lemma outerPolytope_le_one [DecidableEq I] {outerFamily : Set (Finset I)} {x : I → ℝ}
    (hx : x ∈ outerPolytope outerFamily) (i : I) : x i ≤ 1 := by
  rw [outerPolytope_def] at hx
  refine convexHull_min ?_ (show Convex ℝ {y : I → ℝ | y i ≤ 1} from
    fun _ hy₁ _ hy₂ a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
      nlinarith [mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb]) hx
  rintro y ⟨S, _, rfl⟩; exact setIndicatorVec_le_one S i

/-- Any finite convex combination of indicator vectors `setIndicatorVec (S j)` with
`S j ∈ outerFamily` belongs to `outerPolytope outerFamily`. -/
lemma finsetSum_smul_setIndicatorVec_mem_outerPolytope [DecidableEq I]
    {outerFamily : Set (Finset I)} {J : Type*} (t : Finset J) (w : J → ℝ) (S : J → Finset I)
    (hw0 : ∀ j ∈ t, 0 ≤ w j) (hw1 : ∑ j ∈ t, w j = 1) (hS : ∀ j ∈ t, S j ∈ outerFamily) :
    (∑ j ∈ t, w j • setIndicatorVec (S j)) ∈ outerPolytope outerFamily :=
  (convex_outerPolytope outerFamily).sum_mem hw0 hw1
    fun j hj ↦ setIndicatorVec_mem_outerPolytope (hS j hj)

/-- Scaled outer constraint polytope $d \cdot P_{\mathcal{I}^{out}} = \{d \cdot x \mid x \in
P_{\mathcal{I}^{out}}\}$. -/
def scaledOuterPolytope [DecidableEq I] (outerFamily : Set (Finset I)) (d : ℝ) : Set (I → ℝ) :=
  (fun x : I → ℝ ↦ d • x) '' outerPolytope outerFamily

/-- Unfolding formula for `scaledOuterPolytope`. -/
lemma scaledOuterPolytope_def [DecidableEq I] (outerFamily : Set (Finset I)) (d : ℝ) :
    scaledOuterPolytope outerFamily d =
      (fun x : I → ℝ ↦ d • x) '' outerPolytope outerFamily := by
  unfold scaledOuterPolytope; rfl

/-- Membership characterization for `scaledOuterPolytope`. -/
@[simp, grind =]
lemma mem_scaledOuterPolytope_iff [DecidableEq I] {outerFamily : Set (Finset I)} {d : ℝ}
    {y : I → ℝ} :
    y ∈ scaledOuterPolytope outerFamily d ↔ ∃ x ∈ outerPolytope outerFamily, d • x = y := by
  unfold scaledOuterPolytope; rfl

/-- For `0 ≤ d`, every vector in `scaledOuterPolytope outerFamily d` is nonnegative. -/
lemma scaledOuterPolytope_nonneg [DecidableEq I] {outerFamily : Set (Finset I)} {d : ℝ}
    (hd : 0 ≤ d) {y : I → ℝ} (hy : y ∈ scaledOuterPolytope outerFamily d) (i : I) : 0 ≤ y i := by
  obtain ⟨x, hx, rfl⟩ := mem_scaledOuterPolytope_iff.mp hy
  exact mul_nonneg hd (outerPolytope_nonneg hx i)

/-- For `0 ≤ d`, every coordinate of a vector in `scaledOuterPolytope outerFamily d` is at most
`d`. -/
lemma scaledOuterPolytope_le [DecidableEq I] {outerFamily : Set (Finset I)} {d : ℝ}
    (hd : 0 ≤ d) {y : I → ℝ} (hy : y ∈ scaledOuterPolytope outerFamily d) (i : I) : y i ≤ d := by
  obtain ⟨x, hx, rfl⟩ := mem_scaledOuterPolytope_iff.mp hy
  simpa using mul_le_mul_of_nonneg_left (outerPolytope_le_one hx i) hd

/-- For `0 ≤ d ≤ 1`, every coordinate of a vector in `scaledOuterPolytope outerFamily d` is at
most `1`. -/
lemma scaledOuterPolytope_le_one [DecidableEq I] {outerFamily : Set (Finset I)} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {y : I → ℝ} (hy : y ∈ scaledOuterPolytope outerFamily d)
    (i : I) : y i ≤ 1 :=
  (scaledOuterPolytope_le hd0 hy i).trans hd1

/-- When `∅ ∈ outerFamily` and `0 ≤ d₁ ≤ d₂`, `d₁ • P ⊆ d₂ • P`. -/
lemma scaledOuterPolytope_subset_of_le [DecidableEq I] {outerFamily : Set (Finset I)}
    (hempty : ∅ ∈ outerFamily) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    scaledOuterPolytope outerFamily d₁ ⊆ scaledOuterPolytope outerFamily d₂ := by
  intro y hy; obtain ⟨x, hx, rfl⟩ := mem_scaledOuterPolytope_iff.mp hy
  by_cases hd₂0 : d₂ = 0
  · obtain rfl : d₁ = 0 := le_antisymm (hd.trans hd₂0.le) hd₁
    rw [hd₂0]; exact mem_scaledOuterPolytope_iff.mpr ⟨x, hx, rfl⟩
  · have hd₂ : 0 < d₂ := lt_of_le_of_ne (hd₁.trans hd) (Ne.symm hd₂0)
    have hmem := (convex_outerPolytope outerFamily) hx (zero_mem_outerPolytope hempty)
      (div_nonneg hd₁ hd₂.le) (sub_nonneg.mpr ((div_le_one hd₂).mpr hd)) (add_sub_cancel _ _)
    refine mem_scaledOuterPolytope_iff.mpr ⟨_, hmem, ?_⟩
    ext i; simp [← mul_assoc, mul_div_cancel₀ _ hd₂0]

end OuterPolytope

/-! ### Multilinear extension and coordinatewise calculus -/

section MultilinearCalculus

variable {I : Type*}

/-- The multilinear extension
$F(\overline{x}) = \sum_{U \subseteq I} \left(\prod_{i \in U} \overline{x}(i)\right)
\left(\prod_{i \notin U} (1 - \overline{x}(i))\right) \overline{f}(U)$
of a set function $\overline{f} : 2^I \to \mathbb{R}$. -/
noncomputable def multilinearExtension [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ U : Finset I, (∏ i ∈ U, x i) * (∏ i ∈ Finset.univ \ U, (1 - x i)) * fbar U

/-- Unfolding formula for `multilinearExtension`. -/
lemma multilinearExtension_def [Fintype I] [DecidableEq I] (fbar : Finset I → ℝ) (x : I → ℝ) :
    multilinearExtension fbar x =
      ∑ U : Finset I, (∏ i ∈ U, x i) * (∏ i ∈ Finset.univ \ U, (1 - x i)) * fbar U := by
  unfold multilinearExtension; rfl

/-- Evaluating `multilinearExtension fbar` at `0` recovers `fbar ∅`. -/
@[simp]
lemma multilinearExtension_zero [Fintype I] [DecidableEq I] (fbar : Finset I → ℝ) :
    multilinearExtension fbar 0 = fbar ∅ := by
  rw [multilinearExtension_def, Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ ∅)]
  · simp
  · intro U _ hU; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    simp [Finset.prod_eq_zero hi]

/-- Evaluating `multilinearExtension fbar` at `setIndicatorVec S` recovers `fbar S`. -/
lemma multilinearExtension_indicator [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (S : Finset I) :
    multilinearExtension fbar (setIndicatorVec S) = fbar S := by
  rw [multilinearExtension_def, Finset.sum_eq_single_of_mem S (Finset.mem_univ S)]
  · rw [Finset.prod_eq_one fun _ hi ↦ setIndicatorVec_of_mem hi,
      Finset.prod_eq_one fun _ hi ↦ by
        rw [setIndicatorVec_of_notMem (Finset.mem_sdiff.mp hi).2, sub_zero],
      one_mul, one_mul]
  · intro U _ hUS; by_cases hsub : U ⊆ S
    · obtain ⟨i, hiS, hiU⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hUS⟩)
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩)
        (by rw [setIndicatorVec_of_mem hiS, sub_self]), mul_zero, zero_mul]
    · obtain ⟨i, hiU, hiS⟩ := Finset.not_subset.mp hsub
      rw [Finset.prod_eq_zero hiU (setIndicatorVec_of_notMem hiS), zero_mul, zero_mul]

private lemma multilinearExtension_const_one [Fintype I] [DecidableEq I] (x : I → ℝ) :
    multilinearExtension (fun _ ↦ (1 : ℝ)) x = 1 := by
  rw [multilinearExtension_def]; simp_rw [mul_one]
  have hprod := Finset.prod_add x (fun i ↦ 1 - x i) Finset.univ
  have hleft : ∏ i ∈ (Finset.univ : Finset I), (x i + (1 - x i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ add_sub_cancel (x i) 1
  rwa [hprod, Finset.powerset_univ] at hleft

/-- Coordinatewise discrete marginal of `multilinearExtension fbar` at `x` along coordinate `i`:
$\Delta_i F(x) = F(x[i \leftarrow 1]) - F(x[i \leftarrow 0])$. -/
noncomputable def multilinearMarginal [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  multilinearExtension fbar (Function.update x i 1) -
    multilinearExtension fbar (Function.update x i 0)

/-- Unfolding formula for `multilinearMarginal`. -/
lemma multilinearMarginal_def [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) :
    multilinearMarginal fbar x i =
      multilinearExtension fbar (Function.update x i 1) -
        multilinearExtension fbar (Function.update x i 0) := by
  unfold multilinearMarginal; rfl

@[simp]
private lemma multilinearMarginal_update_self [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) (t : ℝ) :
    multilinearMarginal fbar (Function.update x i t) i = multilinearMarginal fbar x i := by
  simp [multilinearMarginal_def]

private lemma multilinearExtension_split [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) :
    multilinearExtension fbar x =
      ∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ i ∉ U),
        ((∏ j ∈ U, x j) * (∏ j ∈ (Finset.univ \ U).erase i, (1 - x j))) *
          (x i * fbar (insert i U) + (1 - x i) * fbar U) := by
  rw [multilinearExtension_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset I ↦ i ∈ U)]
  have hmem : (∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ i ∈ U),
      (∏ j ∈ U, x j) * (∏ j ∈ Finset.univ \ U, (1 - x j)) * fbar U) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ i ∉ U),
        ((∏ j ∈ U, x j) * (∏ j ∈ (Finset.univ \ U).erase i, (1 - x j))) *
          (x i * fbar (insert i U)) := by
    symm; refine Finset.sum_bij (fun U _ ↦ insert i U)
      (fun U _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i U⟩)
      (fun U₁ hU₁ U₂ hU₂ h ↦ by rw [← Finset.erase_insert (Finset.mem_filter.mp hU₁).2,
        ← Finset.erase_insert (Finset.mem_filter.mp hU₂).2, h])
      (fun V hV ↦ ⟨V.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i V⟩,
        Finset.insert_erase (Finset.mem_filter.mp hV).2⟩) (fun U hU ↦ ?_)
    have hp : ∏ j ∈ insert i U, x j = x i * ∏ j ∈ U, x j := by
      rw [← Finset.mul_prod_erase (insert i U) x (Finset.mem_insert_self i U),
        Finset.erase_insert (Finset.mem_filter.mp hU).2]
    have hs : Finset.univ \ insert i U = (Finset.univ \ U).erase i := by
      ext j; simp [Finset.mem_erase, Finset.mem_insert, not_or]
    rw [hp, hs]; ring
  have hnot : (∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ ¬ i ∈ U),
      (∏ j ∈ U, x j) * (∏ j ∈ Finset.univ \ U, (1 - x j)) * fbar U) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ i ∉ U),
        ((∏ j ∈ U, x j) * (∏ j ∈ (Finset.univ \ U).erase i, (1 - x j))) *
          ((1 - x i) * fbar U) :=
    Finset.sum_congr rfl fun U hU ↦ by
      have hi_d : i ∈ Finset.univ \ U :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hU).2⟩
      rw [← Finset.mul_prod_erase (Finset.univ \ U) (fun j ↦ 1 - x j) hi_d]; ring
  rw [hmem, hnot, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun U _ ↦ by ring

private lemma multilinearExtension_split_update [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) (t : ℝ) :
    multilinearExtension fbar (Function.update x i t) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ i ∉ U),
        ((∏ j ∈ U, x j) * (∏ j ∈ (Finset.univ \ U).erase i, (1 - x j))) *
          (t * fbar (insert i U) + (1 - t) * fbar U) := by
  rw [multilinearExtension_split]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hp1 : ∏ j ∈ U, Function.update x i t j = ∏ j ∈ U, x j := Finset.prod_congr rfl
    fun j hj ↦ Function.update_of_ne (ne_of_mem_of_not_mem hj (Finset.mem_filter.mp hU).2) t x
  have hp2 : ∏ j ∈ (Finset.univ \ U).erase i, (1 - Function.update x i t j) =
      ∏ j ∈ (Finset.univ \ U).erase i, (1 - x j) := Finset.prod_congr rfl
    fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj) t x]
  rw [hp1, hp2, Function.update_self]

/-- Affine coordinate decomposition of `multilinearExtension fbar` along coordinate `i`. -/
lemma multilinearExtension_eq_affine [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) :
    multilinearExtension fbar x =
      multilinearExtension fbar (Function.update x i 0) +
        x i * multilinearMarginal fbar x i := by
  rw [multilinearMarginal_def, multilinearExtension_split fbar x i,
    multilinearExtension_split_update fbar x i 1, multilinearExtension_split_update fbar x i 0]
  simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun U _ ↦ by ring

/-- Change in `multilinearExtension fbar` when updating coordinate `i` of `x` to `t`. -/
lemma multilinearExtension_update_sub [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) (t : ℝ) :
    multilinearExtension fbar (Function.update x i t) - multilinearExtension fbar x =
      (t - x i) * multilinearMarginal fbar x i := by
  have h1 := multilinearExtension_eq_affine fbar (Function.update x i t) i
  have h2 := multilinearExtension_eq_affine fbar x i
  simp only [Function.update_self, Function.update_idem, multilinearMarginal_update_self] at h1
  linarith

private lemma multilinearMarginal_eq_sum [Fintype I] [DecidableEq I]
    (fbar : Finset I → ℝ) (x : I → ℝ) (i : I) :
    multilinearMarginal fbar x i =
      ∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ i ∉ U),
        ((∏ j ∈ U, x j) * (∏ j ∈ (Finset.univ \ U).erase i, (1 - x j))) *
          (fbar (insert i U) - fbar U) := by
  rw [multilinearMarginal_def, multilinearExtension_split_update fbar x i 1,
    multilinearExtension_split_update fbar x i 0, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun U _ ↦ by ring

private lemma multilinearMarginal_weights_sum_eq_one [Fintype I] [DecidableEq I]
    (x : I → ℝ) (i : I) :
    (∑ U ∈ Finset.univ.filter (fun U : Finset I ↦ i ∉ U),
      (∏ j ∈ U, x j) * (∏ j ∈ (Finset.univ \ U).erase i, (1 - x j))) = 1 := by
  have h := multilinearExtension_split_update (fun _ ↦ (1 : ℝ)) x i 1
  rw [multilinearExtension_const_one] at h; simpa using h.symm

/-- For a monotone set function `fbar` and `x ∈ [0, 1]^I`, every coordinate marginal
`multilinearMarginal fbar x i` is nonnegative. -/
lemma multilinearMarginal_nonneg [Fintype I] [DecidableEq I] {fbar : Finset I → ℝ}
    (hf : Monotone fbar) {x : I → ℝ} (hx : ∀ j, x j ∈ Set.Icc 0 1) (i : I) :
    0 ≤ multilinearMarginal fbar x i := by
  rw [multilinearMarginal_eq_sum]
  exact Finset.sum_nonneg fun U _ ↦ mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ (hx j).1)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hx j).2))
    (sub_nonneg.mpr (hf (Finset.subset_insert i U)))

/-- For a monotone set function `fbar` and `x ∈ [0, 1]^I`, every coordinate marginal satisfies
`|multilinearMarginal fbar x i| ≤ fbar Finset.univ - fbar ∅`. -/
lemma multilinearMarginal_abs_le [Fintype I] [DecidableEq I] {fbar : Finset I → ℝ}
    (hf : Monotone fbar) {x : I → ℝ} (hx : ∀ j, x j ∈ Set.Icc 0 1) (i : I) :
    |multilinearMarginal fbar x i| ≤ fbar Finset.univ - fbar ∅ := by
  rw [abs_of_nonneg (multilinearMarginal_nonneg hf hx i), multilinearMarginal_eq_sum]
  refine (Finset.sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub (hf (Finset.subset_univ _)) (hf (Finset.empty_subset _)))
    (mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hx j).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hx j).2))).trans_eq ?_
  rw [← Finset.sum_mul, multilinearMarginal_weights_sum_eq_one x i, one_mul]

/-- Coordinatewise Lipschitz bound on `multilinearMarginal fbar`: updating coordinate `j` of
`x ∈ [0, 1]^I` to `t` changes `multilinearMarginal fbar x i` by at most
`(fbar Finset.univ - fbar ∅) * |t - x j|`. -/
lemma multilinearMarginal_update_sub_abs_le [Fintype I] [DecidableEq I]
    {fbar : Finset I → ℝ} (hf : Monotone fbar) {x : I → ℝ} (hx : ∀ k, x k ∈ Set.Icc 0 1)
    (j i : I) (t : ℝ) :
    |multilinearMarginal fbar (Function.update x j t) i - multilinearMarginal fbar x i| ≤
      (fbar Finset.univ - fbar ∅) * |t - x j| := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [multilinearMarginal_update_self, sub_self, abs_zero]
    exact mul_nonneg (sub_nonneg.mpr (hf (Finset.empty_subset _))) (abs_nonneg _)
  · have hdiff : multilinearMarginal fbar (Function.update x j t) i -
        multilinearMarginal fbar x i =
        (t - x j) * (multilinearMarginal fbar (Function.update x i 1) j -
          multilinearMarginal fbar (Function.update x i 0) j) := by
      rw [multilinearMarginal_def, multilinearMarginal_def,
        Function.update_comm hij.symm t 1 x, Function.update_comm hij.symm t 0 x]
      have h1 := multilinearExtension_update_sub fbar (Function.update x i 1) j t
      have h0 := multilinearExtension_update_sub fbar (Function.update x i 0) j t
      rw [Function.update_of_ne hij.symm 1 x] at h1
      rw [Function.update_of_ne hij.symm 0 x] at h0
      linarith
    have hx1 : ∀ k, Function.update x i 1 k ∈ Set.Icc 0 1 := fun k ↦ by
      rcases eq_or_ne k i with rfl | hk <;> simp [*, hx k]
    have hx0 : ∀ k, Function.update x i 0 k ∈ Set.Icc 0 1 := fun k ↦ by
      rcases eq_or_ne k i with rfl | hk <;> simp [*, hx k]
    have hmdiff : |multilinearMarginal fbar (Function.update x i 1) j -
        multilinearMarginal fbar (Function.update x i 0) j| ≤ fbar Finset.univ - fbar ∅ :=
      abs_sub_le_iff.mpr
        ⟨by linarith [multilinearMarginal_nonneg hf hx0 j,
            le_of_abs_le (multilinearMarginal_abs_le hf hx1 j)],
         by linarith [multilinearMarginal_nonneg hf hx1 j,
            le_of_abs_le (multilinearMarginal_abs_le hf hx0 j)]⟩
    rw [hdiff, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hmdiff (abs_nonneg _)

/-- Second-order step lower bound for the multilinear extension of a monotone set function:
for `x ∈ [0, 1]^I`, `z ∈ [0, 1]^I`, and `δ ≥ 0` with `x + δ • z ≤ 1`,
$F(x + \delta z) - F(x) \ge \delta \sum_{i \in I} z_i \Delta_i F(x) -
2 |I| \left(\sum_{i \in I} z_i\right) (\overline{f}(I) - \overline{f}(\emptyset)) \delta^2$. -/
theorem multilinearExtension_step_lower_bound [Fintype I] [DecidableEq I]
    {fbar : Finset I → ℝ} (hf : Monotone fbar) {x z : I → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hxz1 : ∀ i, x i + δ * z i ≤ 1) :
    multilinearExtension fbar (x + δ • z) - multilinearExtension fbar x ≥
      δ * (∑ i : I, z i * multilinearMarginal fbar x i) -
        2 * (Fintype.card I : ℝ) * (∑ i : I, z i) *
          (fbar Finset.univ - fbar ∅) * δ ^ 2 := by
  let n : ℕ := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let y : ℕ → I → ℝ := fun k i ↦ if (e.symm i).val < k then x i + δ * z i else x i
  have hy0 : y 0 = x := by ext i; simp [y]
  have hyn : y n = x + δ • z := by ext i; simp [y, (e.symm i).isLt]
  have hy_mem : ∀ (k : ℕ) (i : I), y k i ∈ Set.Icc 0 1 := fun k i ↦ by
    simp only [y]; split_ifs
    · exact ⟨add_nonneg (hx i).1 (mul_nonneg hδ0 (hz0 i)), hxz1 i⟩
    · exact hx i
  have hy_succ : ∀ k : Fin n,
      y (k.val + 1) = Function.update (y k.val) (e k) (x (e k) + δ * z (e k)) := fun k ↦ by
    ext i; rcases eq_or_ne i (e k) with rfl | hik
    · simp [y]
    · have hne : (e.symm i).val ≠ k.val :=
        fun h ↦ hik (e.symm.injective (Fin.ext (by simpa using h)))
      simp [y, hik, show (e.symm i).val < k.val + 1 ↔ (e.symm i).val < k.val by omega]
  have hy_at_k : ∀ k : Fin n, y k.val (e k) = x (e k) := fun k ↦ by simp [y]
  have hm_bound : ∀ k ≤ n, ∀ i : I,
      |multilinearMarginal fbar (y k) i - multilinearMarginal fbar x i| ≤
        (k : ℝ) * (fbar Finset.univ - fbar ∅) * δ := by
    intro k hk i; induction k with
    | zero => rw [hy0, sub_self, abs_zero, Nat.cast_zero, zero_mul, zero_mul]
    | succ k ih =>
      let k' : Fin n := ⟨k, hk⟩
      have hlip := multilinearMarginal_update_sub_abs_le hf (hy_mem k) (e k') i
        (x (e k') + δ * z (e k'))
      rw [← hy_succ k', hy_at_k k', add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg hδ0 (hz0 (e k')))] at hlip
      have hstep := hlip.trans (mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_left (hz1 (e k')) hδ0)
        (sub_nonneg.mpr (hf (Finset.empty_subset _))))
      have ih' := ih (Nat.le_of_succ_le hk)
      have htri := abs_sub_le (multilinearMarginal fbar (y (k + 1)) i)
        (multilinearMarginal fbar (y k) i) (multilinearMarginal fbar x i)
      push_cast; linarith
  have htel_F : multilinearExtension fbar (x + δ • z) - multilinearExtension fbar x =
      ∑ k : Fin n, (δ * z (e k)) * multilinearMarginal fbar (y k.val) (e k) := by
    have htel : (∑ k : Fin n,
        (multilinearExtension fbar (y (k.val + 1)) - multilinearExtension fbar (y k.val))) =
        multilinearExtension fbar (y n) - multilinearExtension fbar (y 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦
        multilinearExtension fbar (y (m + 1)) - multilinearExtension fbar (y m)),
        Finset.sum_range_sub (fun m ↦ multilinearExtension fbar (y m))]
    rw [← hyn, ← hy0, ← htel]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hy_succ k, multilinearExtension_update_sub, hy_at_k k, add_sub_cancel_left]
  have hsum_lb : ∑ k : Fin n,
      (δ * z (e k)) * multilinearMarginal fbar (y k.val) (e k) ≥
      δ * (∑ i : I, z i * multilinearMarginal fbar x i) -
        (n : ℝ) * (∑ i : I, z i) * (fbar Finset.univ - fbar ∅) * δ ^ 2 := by
    calc ∑ k : Fin n, (δ * z (e k)) * multilinearMarginal fbar (y k.val) (e k)
        ≥ ∑ k : Fin n, (δ * (z (e k) * multilinearMarginal fbar x (e k)) -
            (n : ℝ) * z (e k) * (fbar Finset.univ - fbar ∅) * δ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hk_le : (k.val : ℝ) ≤ n := Nat.cast_le.mpr k.isLt.le
            have hm_k := (abs_sub_le_iff.mp (hm_bound k.val k.isLt.le (e k))).2
            have hdn : 0 ≤ (fbar Finset.univ - fbar ∅) * δ :=
              mul_nonneg (sub_nonneg.mpr (hf (Finset.empty_subset _))) hδ0
            have hm_lb : multilinearMarginal fbar x (e k) -
                (n : ℝ) * (fbar Finset.univ - fbar ∅) * δ ≤
                multilinearMarginal fbar (y k.val) (e k) := by
              nlinarith [mul_le_mul_of_nonneg_right hk_le hdn]
            linarith [mul_le_mul_of_nonneg_left hm_lb (mul_nonneg hδ0 (hz0 (e k)))]
      _ = δ * (∑ i : I, z i * multilinearMarginal fbar x i) -
            (n : ℝ) * (∑ i : I, z i) * (fbar Finset.univ - fbar ∅) * δ ^ 2 := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            e.sum_comp (fun i ↦ z i * multilinearMarginal fbar x i), e.sum_comp z]
  have herr_nn : 0 ≤ (n : ℝ) * (∑ i : I, z i) * (fbar Finset.univ - fbar ∅) * δ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (Finset.sum_nonneg fun i _ ↦ hz0 i)) (sub_nonneg.mpr (hf (Finset.empty_subset _))))
      (sq_nonneg δ)
  change multilinearExtension fbar (x + δ • z) - multilinearExtension fbar x ≥
    δ * (∑ i : I, z i * multilinearMarginal fbar x i) -
      2 * (n : ℝ) * (∑ i : I, z i) * (fbar Finset.univ - fbar ∅) * δ ^ 2
  linarith

end MultilinearCalculus

/-! ### Product state distribution and multilinear expectation bridge -/

section MixedStateMeasure

open ProbabilityTheory

variable {I : Type*} {B : ℕ}

/-- Coordinate distribution `h(i, ·)` on `[0; B] = Fin (B + 1)` assigning `1 - xi` to `0` and
`xi * pi s` to `s.succ`. -/
noncomputable def mixedCoordPMF (pi : PMF (Fin B)) (xi : ℝ) (hx0 : 0 ≤ xi) (hx1 : xi ≤ 1) :
    PMF (Fin (B + 1)) :=
  PMF.ofFintype (Fin.cons (ENNReal.ofReal (1 - xi)) fun s ↦ ENNReal.ofReal xi * pi s) (by
    have hpi : ∑ s : Fin B, pi s = 1 := by simpa [tsum_fintype] using pi.tsum_coe
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, hpi, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hx1) hx0,
      sub_add_cancel, ENNReal.ofReal_one])

/-- Unfolding formula for `mixedCoordPMF`. -/
lemma mixedCoordPMF_def (pi : PMF (Fin B)) (xi : ℝ) (hx0 : 0 ≤ xi) (hx1 : xi ≤ 1) :
    mixedCoordPMF pi xi hx0 hx1 =
      PMF.ofFintype (Fin.cons (ENNReal.ofReal (1 - xi)) fun s ↦ ENNReal.ofReal xi * pi s) (by
        have hpi : ∑ s : Fin B, pi s = 1 := by simpa [tsum_fintype] using pi.tsum_coe
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← Finset.mul_sum, hpi, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hx1) hx0,
          sub_add_cancel, ENNReal.ofReal_one]) := by
  unfold mixedCoordPMF; rfl

/-- Evaluating `mixedCoordPMF` at `0` gives `ENNReal.ofReal (1 - xi)`. -/
@[simp, grind =]
lemma mixedCoordPMF_zero (pi : PMF (Fin B)) (xi : ℝ) (hx0 : 0 ≤ xi) (hx1 : xi ≤ 1) :
    mixedCoordPMF pi xi hx0 hx1 0 = ENNReal.ofReal (1 - xi) := by unfold mixedCoordPMF; rfl

/-- Evaluating `mixedCoordPMF` at `s.succ` gives `ENNReal.ofReal xi * pi s`. -/
@[simp, grind =]
lemma mixedCoordPMF_succ (pi : PMF (Fin B)) (xi : ℝ) (hx0 : 0 ≤ xi) (hx1 : xi ≤ 1)
    (s : Fin B) : mixedCoordPMF pi xi hx0 hx1 s.succ = ENNReal.ofReal xi * pi s := by
  unfold mixedCoordPMF; rfl

/-- Product state distribution `h` on `[0; B]^I = I → Fin (B + 1)` with independent coordinate
marginals `mixedCoordPMF (p i) (x i)`. -/
noncomputable def mixedStatePMF [Fintype I] (p : I → PMF (Fin B)) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) : PMF (I → Fin (B + 1)) :=
  prodPMF fun i ↦ mixedCoordPMF (p i) (x i) (hx0 i) (hx1 i)

/-- Unfolding formula for `mixedStatePMF`. -/
lemma mixedStatePMF_def [Fintype I] (p : I → PMF (Fin B)) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    mixedStatePMF p x hx0 hx1 =
      prodPMF fun i ↦ mixedCoordPMF (p i) (x i) (hx0 i) (hx1 i) := by
  unfold mixedStatePMF; rfl

/-- Evaluating `mixedStatePMF` at a state vector `v : I → Fin (B + 1)`. -/
@[simp, grind =]
lemma mixedStatePMF_apply [Fintype I] (p : I → PMF (Fin B)) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (v : I → Fin (B + 1)) :
    mixedStatePMF p x hx0 hx1 v =
      ∏ i : I, mixedCoordPMF (p i) (x i) (hx0 i) (hx1 i) (v i) := by
  rw [mixedStatePMF_def, prodPMF_apply]

/-- Real-valued probability mass `(mixedStatePMF p x hx0 hx1 v).toReal`. -/
lemma toReal_mixedStatePMF_apply [Fintype I] (p : I → PMF (Fin B)) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (v : I → Fin (B + 1)) :
    (mixedStatePMF p x hx0 hx1 v).toReal =
      ∏ i : I, (mixedCoordPMF (p i) (x i) (hx0 i) (hx1 i) (v i)).toReal := by
  rw [mixedStatePMF_def, toReal_prodPMF_apply]

/-- Expectation $\mathbb{E}_{v \sim h}[g(v)]$ of a function $g : [0; B]^I \to \mathbb{R}$ under
`mixedStatePMF p x hx0 hx1`. -/
noncomputable def mixedStateExpectation [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (g : (I → Fin (B + 1)) → ℝ) : ℝ :=
  ∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal * g v

/-- Unfolding formula for `mixedStateExpectation`. -/
lemma mixedStateExpectation_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (g : (I → Fin (B + 1)) → ℝ) :
    mixedStateExpectation p x hx0 hx1 g =
      ∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal * g v := by
  unfold mixedStateExpectation; rfl

/-- Monotonicity of `mixedStateExpectation`. -/
lemma mixedStateExpectation_mono [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {g₁ g₂ : (I → Fin (B + 1)) → ℝ} (hg : ∀ v, g₁ v ≤ g₂ v) :
    mixedStateExpectation p x hx0 hx1 g₁ ≤ mixedStateExpectation p x hx0 hx1 g₂ :=
  Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hg v) ENNReal.toReal_nonneg

/-- Nonnegativity of `mixedStateExpectation` for nonnegative functions. -/
lemma mixedStateExpectation_nonneg [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {g : (I → Fin (B + 1)) → ℝ} (hg : ∀ v, 0 ≤ g v) :
    0 ≤ mixedStateExpectation p x hx0 hx1 g :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg v)

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  have h := congrArg ENNReal.toReal (by simpa [tsum_fintype] using q.tsum_coe)
  rwa [ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), ENNReal.toReal_one] at h

/-- Expectation of a constant function under `mixedStatePMF` equals that constant. -/
lemma mixedStateExpectation_const [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (c : ℝ) :
    mixedStateExpectation p x hx0 hx1 (fun _ ↦ c) = c := by
  rw [mixedStateExpectation_def, ← Finset.sum_mul,
    pmf_sum_toReal_eq_one (mixedStatePMF p x hx0 hx1), one_mul]

private lemma restrictRealization_eq_iff [Fintype I] [DecidableEq I]
    (φ : I → Fin B) (U : Finset I) (v : I → Fin (B + 1)) :
    restrictRealization φ U = v ↔
      U = Finset.univ.filter (fun i ↦ v i ≠ 0) ∧
        ∀ i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0), (φ i).succ = v i := by
  let U₀ : Finset I := Finset.univ.filter fun i ↦ v i ≠ 0
  refine ⟨fun h ↦ ?_, fun ⟨hU, hφ⟩ ↦ ?_⟩
  · have hU : U = U₀ := by
      ext i; simp only [U₀, Finset.mem_filter, Finset.mem_univ, true_and, ← h]
      by_cases hi : i ∈ U <;> simp [hi]
    exact ⟨hU, fun i hi ↦ by rw [← h, restrictRealization_of_mem φ (hU ▸ hi)]⟩
  · subst hU; ext i; by_cases hi : i ∈ U₀
    · rw [restrictRealization_of_mem φ hi, hφ i hi]
    · rw [restrictRealization_of_notMem φ hi, (by simpa [U₀] using hi : v i = 0)]

private lemma sum_restrictRealization_eq [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (v : I → Fin (B + 1)) :
    (∑ U : Finset I, ∑ φ : I → Fin B,
      (if restrictRealization φ U = v then (1 : ℝ) else 0) *
        ((∏ i ∈ U, x i) * (∏ i ∈ Finset.univ \ U, (1 - x i)) * (prodPMF p φ).toReal)) =
      (mixedStatePMF p x hx0 hx1 v).toReal := by
  let U₀ : Finset I := Finset.univ.filter fun i ↦ v i ≠ 0
  rw [Finset.sum_eq_single_of_mem U₀ (Finset.mem_univ U₀)]
  · let g : I → Fin B → ℝ := fun i s ↦
      if i ∈ U₀ then x i * (if s.succ = v i then (p i s).toReal else 0)
      else (1 - x i) * (p i s).toReal
    have hterm_eq : ∀ φ : I → Fin B,
        (if restrictRealization φ U₀ = v then (1 : ℝ) else 0) *
          ((∏ i ∈ U₀, x i) * (∏ i ∈ Finset.univ \ U₀, (1 - x i)) * (prodPMF p φ).toReal) =
          ∏ i : I, g i (φ i) := fun φ ↦ by
      by_cases hφ : restrictRealization φ U₀ = v
      · have hφi : ∀ i ∈ U₀, (φ i).succ = v i :=
          ((restrictRealization_eq_iff φ U₀ v).mp hφ).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hφ h), one_mul, toReal_prodPMF_apply]
        have hg : ∏ i : I, g i (φ i) =
            (∏ i : I, if i ∈ U₀ then x i else 1 - x i) * ∏ i : I, (p i (φ i)).toReal := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ U₀ <;> simp [g, hi, hφi]
        rw [hg, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
          show Finset.univ.filter (fun i ↦ i ∉ U₀) = Finset.univ \ U₀ by ext; simp, mul_assoc]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hφ), zero_mul]
        have hex : ∃ i ∈ U₀, (φ i).succ ≠ v i := by
          by_contra h; push Not at h
          exact hφ ((restrictRealization_eq_iff φ U₀ v).mpr ⟨rfl, h⟩)
        obtain ⟨i, hi, hne⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi, hne])).symm
    simp_rw [hterm_eq]; rw [← Fintype.prod_sum g, toReal_mixedStatePMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ U₀
    · obtain ⟨s₀, hs₀⟩ := Fin.exists_succ_eq_of_ne_zero (Finset.mem_filter.mp hi).2
      have hvi : v i = s₀.succ := hs₀.symm
      rw [hvi, mixedCoordPMF_succ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hx0 i)]
      simp [g, hi, hvi]
    · have hvi0 : v i = 0 := by simpa [U₀] using hi
      rw [hvi0, mixedCoordPMF_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr (hx1 i))]
      simp [g, hi, ← Finset.mul_sum, pmf_sum_toReal_eq_one (p i)]
  · intro U _ hU; exact Finset.sum_eq_zero fun φ _ ↦ by
      have hr : restrictRealization φ U ≠ v :=
        fun h ↦ hU ((restrictRealization_eq_iff φ U v).mp h).1
      simp [hr]

/-- Exact bridge between the multilinear extension of `subsetExpectedUtility p f` at `x` and
the expectation $\mathbb{E}_{v \sim h}[f(v)]$ under `mixedStatePMF p x hx0 hx1`. -/
theorem multilinearExtension_eq_mixedStateExpectation [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    multilinearExtension (subsetExpectedUtility p f) x =
      mixedStateExpectation p x hx0 hx1 f := by
  rw [multilinearExtension_def, mixedStateExpectation_def]; simp_rw [subsetExpectedUtility_def]
  have hterm : ∀ (U : Finset I) (φ : I → Fin B),
      (∏ i ∈ U, x i) * (∏ i ∈ Finset.univ \ U, (1 - x i)) *
        ((prodPMF p φ).toReal * f (restrictRealization φ U)) =
      ∑ v : I → Fin (B + 1),
        (if restrictRealization φ U = v then (1 : ℝ) else 0) *
          ((∏ i ∈ U, x i) * (∏ i ∈ Finset.univ \ U, (1 - x i)) * (prodPMF p φ).toReal) *
          f v := fun U φ ↦ by
    rw [Finset.sum_eq_single_of_mem (restrictRealization φ U) (Finset.mem_univ _)]
    · simp only [↓reduceIte, one_mul]; ring
    · intro v _ hv; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hv), zero_mul, zero_mul]
  simp_rw [Finset.mul_sum, hterm]
  conv_lhs => enter [2, U]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [sum_restrictRealization_eq p x hx0 hx1 v]

/-- Diminishing-returns inequality comparing joining `unitExtVec i s.succ` at `v` against
updating coordinate `i` from `0` to `s.succ`. -/
lemma join_unitExtVec_sub_le [DecidableEq I] {f : (I → Fin (B + 1)) → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (v : I → Fin (B + 1)) (i : I) (s : Fin B) :
    f (v ⊔ unitExtVec i s.succ) - f v ≤
      f (Function.update v i s.succ) - f (Function.update v i 0) := by
  have hdr := isDRSubmodular_of_mono_isSubmodular hf_mono hf_sub
  have huv : Function.update v i 0 ≤ v := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hsup : Function.update v i 0 ⊔ unitExtVec i s.succ = Function.update v i s.succ := by
    ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
  simpa [hsup] using (isDRSubmodular_iff.mp hdr) huv i s.succ

private lemma mixedStateExpectation_update_coord [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i : I)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    multilinearExtension (subsetExpectedUtility p f) (Function.update x i t) =
      t * (∑ s : Fin B, (p i s).toReal *
        mixedStateExpectation p x hx0 hx1 (fun v ↦ f (Function.update v i s.succ))) +
      (1 - t) * mixedStateExpectation p x hx0 hx1 (fun v ↦ f (Function.update v i 0)) := by
  have hxt0 : ∀ j, 0 ≤ Function.update x i t j := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*, hx0 j]
  have hxt1 : ∀ j, Function.update x i t j ≤ 1 := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*, hx1 j]
  rw [multilinearExtension_eq_mixedStateExpectation p f (Function.update x i t) hxt0 hxt1,
    mixedStateExpectation_def]
  simp_rw [toReal_mixedStatePMF_apply]
  let Q : I → Fin (B + 1) → ℝ := fun j a ↦
    (mixedCoordPMF (p j) (x j) (hx0 j) (hx1 j) a).toReal
  have hupdate_exp : ∀ a : Fin (B + 1),
      mixedStateExpectation p x hx0 hx1 (fun v ↦ f (Function.update v i a)) =
        ∑ vo : OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          otherTypeDist Q i vo * f (extendProfile i a vo) := fun a ↦ by
    rw [mixedStateExpectation_def]; simp_rw [toReal_mixedStatePMF_apply]
    change (∑ v : I → Fin (B + 1), prodTypeDist Q v * f (Function.update v i a)) = _
    rw [sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun vo _ ↦ ?_
    have hvi : ∀ vi : Fin (B + 1),
        prodTypeDist Q (extendProfile i vi vo) * f (Function.update (extendProfile i vi vo) i a) =
        Q i vi * (otherTypeDist Q i vo * f (extendProfile i a vo)) := fun vi ↦ by
      have hext : Function.update (extendProfile i vi vo) i a = extendProfile i a vo := by
        ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
      rw [hext, prodTypeDist_extendProfile]; ring
    simp_rw [hvi, ← Finset.sum_mul]
    rw [pmf_sum_toReal_eq_one (mixedCoordPMF (p i) (x i) (hx0 i) (hx1 i)), one_mul]
  change (∑ v : I → Fin (B + 1), prodTypeDist (fun j a ↦
    (mixedCoordPMF (p j) (Function.update x i t j) (hxt0 j) (hxt1 j) a).toReal) v * f v) = _
  rw [sum_typeProfile_eq_sum_otherTypes i]
  have hQ_other : ∀ vo, otherTypeDist (fun j a ↦
      (mixedCoordPMF (p j) (Function.update x i t j) (hxt0 j) (hxt1 j) a).toReal) i vo =
      otherTypeDist Q i vo := fun vo ↦ Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [Q, hj]
  simp_rw [prodTypeDist_extendProfile, hQ_other, Fin.sum_univ_succ]
  have hz : ∀ vo : OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      (mixedCoordPMF (p i) (Function.update x i t i) (hxt0 i) (hxt1 i) 0).toReal *
        otherTypeDist Q i vo * f (extendProfile i 0 vo) =
      (1 - t) * (otherTypeDist Q i vo * f (extendProfile i 0 vo)) := fun vo ↦ by
    simp only [Function.update_self, mixedCoordPMF_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
    ring
  have hs : ∀ (s : Fin B) (vo : OtherTypes (fun _ : I ↦ Fin (B + 1)) i),
      (mixedCoordPMF (p i) (Function.update x i t i) (hxt0 i) (hxt1 i) s.succ).toReal *
        otherTypeDist Q i vo * f (extendProfile i s.succ vo) =
      t * ((p i s).toReal * (otherTypeDist Q i vo * f (extendProfile i s.succ vo))) :=
    fun s vo ↦ by
      simp only [Function.update_self, mixedCoordPMF_succ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ht0]; ring
  simp_rw [hz, hs, ← Finset.mul_sum, ← hupdate_exp, add_comm]

/-- Expected marginal gain of joining `unitExtVec i s.succ` under `v ~ mixedStatePMF p x` and
`s ~ p i` is bounded above by `multilinearMarginal (subsetExpectedUtility p f) x i`. -/
theorem expect_join_unitExtVec_sub_le [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i : I) :
    mixedStateExpectation p x hx0 hx1
        (fun v ↦ ∑ s : Fin B, (p i s).toReal * (f (v ⊔ unitExtVec i s.succ) - f v)) ≤
      multilinearMarginal (subsetExpectedUtility p f) x i := by
  refine (mixedStateExpectation_mono p x hx0 hx1 fun v ↦ Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (join_unitExtVec_sub_le hf_mono hf_sub v i s)
      ENNReal.toReal_nonneg).trans_eq ?_
  have hF1 := mixedStateExpectation_update_coord p f x hx0 hx1 i 1 zero_le_one le_rfl
  have hF0 := mixedStateExpectation_update_coord p f x hx0 hx1 i 0 le_rfl zero_le_one
  simp only [one_mul, sub_self, zero_mul, add_zero, zero_add, sub_zero] at hF1 hF0
  rw [multilinearMarginal_def, hF1, hF0, mixedStateExpectation_def]
  have hterm : ∀ (v : I → Fin (B + 1)) (s : Fin B),
      (mixedStatePMF p x hx0 hx1 v).toReal *
        ((p i s).toReal * (f (Function.update v i s.succ) - f (Function.update v i 0))) =
      (p i s).toReal * ((mixedStatePMF p x hx0 hx1 v).toReal * f (Function.update v i s.succ)) -
        (p i s).toReal * ((mixedStatePMF p x hx0 hx1 v).toReal * f (Function.update v i 0)) :=
    fun v s ↦ by ring
  simp_rw [Finset.mul_sum, hterm]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← mixedStateExpectation_def,
    ← Finset.sum_mul, pmf_sum_toReal_eq_one (p i), one_mul]

end MixedStateMeasure

end Papers.arxiv_2111_06037
