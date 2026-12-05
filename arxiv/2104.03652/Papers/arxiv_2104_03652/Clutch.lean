module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Vanaret, "Interval constraint
   programming for globally solving catalog-based categorical optimization", arXiv:2104.03652
   (arXiv:2104.03652v5), https://arxiv.org/abs/2104.03652, DOI:
   https://doi.org/10.1007/s10898-023-01362-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_03652.Defs

/-!
# Complete Theory of the `CLUTCH` Catalog-Based Contractor

Correction, catalog preservation, Galois optimality, Euclidean convex-hull comparison across
dimensions one and two, imperative fold permutation invariance, the three-case post-condition
cardinality trichotomy, certified subspace pruning, iterated propagation, 2B (hull) consistency and
its strict weakness relative to Generalized Arc Consistency, and incremental active-catalog list
filtering for the `CLUTCH` (Catalog LookUp Then Convex Hull) contractor (`arXiv:2104.03652v5`).

## Main declarations

- `coe_clutch_subset`, `clutch_correction`, `coe_clutch_inter_catalog`,
  `coe_clutchProd_inter_catalogSet`, `isContractor_feasibleSet_clutchProd`,
  `coe_clutchProd_inter_feasibleSet`, `clutch_mono`, `clutch_mono_catalog`,
  `clutch_le_of_inter_subset`, `subset_coe_iff_clutch_le`, `clutch_le_of_isContractor`,
  `clutchProd_mono`, `clutchProd_mono_catalog`.
- `convexHull_inter_subset_clutch`, `coe_clutch_eq_convexHull_of_unique`,
  `coe_clutch_eq_convexHull_fin1`, `exists_fin2_convexHull_inter_ssubset_clutch`,
  `clutchLoop_perm`, `clutchLoop_toList`.
- `clutch_eq_bot_iff`, `clutch_ne_bot_iff`, `clutchProd_prod_eq_bot_iff`, `clutchProd_eq_bot_iff`,
  `disjoint_feasibleSet_of_clutchProd_eq_bot`, `clutch_eq_pure_iff`, `coe_clutch_eq_inter_iff`,
  `infinite_coe_clutch_of_two_le_card`, `ssubset_coe_clutch_iff`,
  `ssubset_coe_clutch_iff_nontrivial`, `clutch_trichotomy`, `clutch_set_trichotomy`,
  `isContractor_iterate_clutchProd_comp`.
- `clutch_bound_attained`, `clutch_not_gac_fin2`, `clutchFilterList`, `clutchFilterList_def`,
  `clutchFilterList_nil`, `clutchFilterList_length_le`, `mem_clutchFilterList_iff`,
  `clutchFilterList_toFinset`, `clutchLoop_clutchFilterList`, `clutchLoop_filter_exact`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- `\label{sec:clutch}`, `\label{alg:clutch}`: `coe_clutch_subset`, `clutch_correction`,
  `coe_clutch_inter_catalog`, `coe_clutchProd_inter_catalogSet`,
  `isContractor_feasibleSet_clutchProd`,
  `coe_clutchProd_inter_feasibleSet`, `clutch_mono`, `clutch_mono_catalog`,
  `clutch_le_of_inter_subset`, `subset_coe_iff_clutch_le`, `clutch_le_of_isContractor`,
  `convexHull_inter_subset_clutch`, `coe_clutch_eq_convexHull_of_unique`,
  `coe_clutch_eq_convexHull_fin1`, `exists_fin2_convexHull_inter_ssubset_clutch`, `clutchLoop_perm`,
  `clutchLoop_toList`, `clutch_eq_bot_iff`, `clutchProd_prod_eq_bot_iff`, `clutchProd_eq_bot_iff`,
  `disjoint_feasibleSet_of_clutchProd_eq_bot`, `clutch_eq_pure_iff`, `coe_clutch_eq_inter_iff`,
  `infinite_coe_clutch_of_two_le_card`, `ssubset_coe_clutch_iff`,
  `ssubset_coe_clutch_iff_nontrivial`, `clutch_trichotomy`, `clutch_set_trichotomy`,
  `isContractor_iterate_clutchProd_comp`, `clutch_bound_attained`, `clutch_not_gac_fin2`,
  `clutchFilterList`, `clutchFilterList_def`, `clutchFilterList_nil`, `clutchFilterList_length_le`,
  `mem_clutchFilterList_iff`, `clutchFilterList_toFinset`, `clutchLoop_clutchFilterList`,
  `clutchLoop_filter_exact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

private def catItem32 : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else 2
private def catItem7m3 : Fin 2 → ℝ := fun j ↦ if j = 0 then 7 else -3
private noncomputable def twoItemCatalog : Finset (Fin 2 → ℝ) := by
  classical exact {catItem32, catItem7m3}

/-! ### Part 4: Complete theory of the `CLUTCH` catalog-based contractor -/

section ClutchTheory
variable {ιₓ ιᵧ κ : Type*}

/-- Set-level contractiveness `(clutch C Y : Set (ιᵧ → ℝ)) ⊆ (Y : Set (ιᵧ → ℝ))` of `CLUTCH`. -/
theorem coe_clutch_subset (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    (clutch C Y : Set (ιᵧ → ℝ)) ⊆ (Y : Set (ιᵧ → ℝ)) :=
  Interval.coe_subset_coe.2 (clutch_le C Y)

/-- Chabert--Jaulin correction property of `CLUTCH`: `clutch C Y` encloses all catalog items in `Y`
and is contained in `Y`. -/
theorem clutch_correction (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) ⊆ (clutch C Y : Set (ιᵧ → ℝ)) ∧
      (clutch C Y : Set (ιᵧ → ℝ)) ⊆ (Y : Set (ιᵧ → ℝ)) :=
  ⟨coe_inter_subset_clutch C Y, coe_clutch_subset C Y⟩

/-- `CLUTCH` preserves the exact set of catalog items inside `Y`:
`(clutch C Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))`. -/
@[simp] theorem coe_clutch_inter_catalog (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    (clutch C Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) =
      (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) :=
  (isContractor_clutch C).inter_eq Y

/-- Joint `clutchProd P.catalog` preserves the exact catalog-consistent subset `B ∩ P.catalogSet`
on every continuous-property box `B`. -/
@[simp] theorem coe_clutchProd_inter_catalogSet (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    (clutchProd P.catalog B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.catalogSet =
      (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.catalogSet := by
  rw [P.catalogSet_def]; exact (isContractor_clutchProd P.catalog).inter_eq B

/-- `clutchProd P.catalog` is a valid Chabert--Jaulin contractor for the full feasible region
`P.feasibleSet`. -/
theorem isContractor_feasibleSet_clutchProd (P : MixedCategoricalProblem ιₓ ιᵧ κ) :
    IsContractor P.feasibleSet (clutchProd P.catalog) := by
  refine (isContractor_clutchProd P.catalog).mono_set ?_
  rw [P.feasibleSet_eq_inter, P.catalogSet_def]; exact inter_subset_right

/-- Joint `clutchProd P.catalog` preserves all feasible solutions inside any box `B`. -/
@[simp] theorem coe_clutchProd_inter_feasibleSet (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    (clutchProd P.catalog B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet =
      (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet :=
  (isContractor_feasibleSet_clutchProd P).inter_eq B

/-- Monotonicity of `clutch C` with respect to the property box `Y`. -/
theorem clutch_mono (C : Finset (ιᵧ → ℝ)) : Monotone (clutch C) := fun _ _ hY ↦ by
  rw [clutch_def, clutch_def]; exact finsetHullContractor_mono C hY

/-- Monotonicity of `clutch C Y` with respect to catalog inclusion `C₁ ⊆ C₂`. -/
theorem clutch_mono_catalog {C₁ C₂ : Finset (ιᵧ → ℝ)} (h : C₁ ⊆ C₂) (Y : Interval (ιᵧ → ℝ)) :
    clutch C₁ Y ≤ clutch C₂ Y := by
  classical
  rw [clutch_eq_boxHull_filter, clutch_eq_boxHull_filter]
  exact Interval.boxHull_mono (Finset.filter_subset_filter _ h)

/-- Smallest-box optimality of `CLUTCH`: any box `Y'` enclosing `(Y : Set (ιᵧ → ℝ)) ∩ C` satisfies
`clutch C Y ≤ Y'`. -/
theorem clutch_le_of_inter_subset {C : Finset (ιᵧ → ℝ)} {Y Y' : Interval (ιᵧ → ℝ)}
    (h : (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) ⊆ (Y' : Set (ιᵧ → ℝ))) :
    clutch C Y ≤ Y' := by
  rw [clutch_def]; exact finsetHullContractor_le_of_inter_subset h

/-- Galois universal characterization of `CLUTCH`: a box `Y'` contains all catalog items in `Y` if
and only if `clutch C Y ≤ Y'`. -/
theorem subset_coe_iff_clutch_le {C : Finset (ιᵧ → ℝ)} {Y Y' : Interval (ιᵧ → ℝ)} :
    (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) ⊆ (Y' : Set (ιᵧ → ℝ)) ↔ clutch C Y ≤ Y' :=
  ⟨clutch_le_of_inter_subset,
    fun h ↦ (coe_inter_subset_clutch C Y).trans (Interval.coe_subset_coe.2 h)⟩

/-- Pointwise optimality of `clutch C` among all Chabert--Jaulin contractors for the catalog
`(C : Set (ιᵧ → ℝ))`. -/
theorem clutch_le_of_isContractor {C : Finset (ιᵧ → ℝ)}
    {K : Interval (ιᵧ → ℝ) → Interval (ιᵧ → ℝ)} (hK : IsContractor (C : Set (ιᵧ → ℝ)) K)
    (Y : Interval (ιᵧ → ℝ)) : clutch C Y ≤ K Y := by
  rw [clutch_def]; exact finsetHullContractor_le_of_isContractor hK Y

/-- Monotonicity of `clutchProd C` on joint continuous-property boxes. -/
theorem clutchProd_mono (C : Finset (ιᵧ → ℝ)) : Monotone (clutchProd (ιₓ := ιₓ) C) := by
  intro B₁ B₂ hB
  cases B₁ with
  | bot => exact bot_le
  | coe s₁ => cases B₂ with
    | bot => exact (WithBot.not_coe_le_bot s₁ hB).elim
    | coe s₂ =>
      rw [Interval.coe_le_coe] at hB
      rw [clutchProd_def, clutchProd_def, Interval.prodMap_coe, Interval.prodMap_coe]
      exact Interval.prod_mono (Interval.coe_le_coe.2 ⟨hB.1.1, hB.2.1⟩)
        (clutch_mono C (Interval.coe_le_coe.2 ⟨hB.1.2, hB.2.2⟩))

/-- Monotonicity of `clutchProd C B` with respect to catalog inclusion `C₁ ⊆ C₂`. -/
theorem clutchProd_mono_catalog {C₁ C₂ : Finset (ιᵧ → ℝ)} (h : C₁ ⊆ C₂)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : clutchProd (ιₓ := ιₓ) C₁ B ≤ clutchProd C₂ B := by
  cases B with
  | bot => exact le_rfl
  | coe _ =>
    rw [clutchProd_def, clutchProd_def, Interval.prodMap_coe, Interval.prodMap_coe]
    exact Interval.prod_mono le_rfl (clutch_mono_catalog h _)

/-- The Euclidean convex hull of `(Y : Set (ιᵧ → ℝ)) ∩ C` is always contained in `clutch C Y`. -/
theorem convexHull_inter_subset_clutch (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    convexHull ℝ ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))) ⊆ (clutch C Y : Set (ιᵧ → ℝ)) :=
  convexHull_min (coe_inter_subset_clutch C Y) (Interval.convex_coe (clutch C Y))

/-- Over any one-dimensional property index type `[Unique ιᵧ]`, the `CLUTCH` box hull coincides
with the Euclidean convex hull of `(Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))`. -/
theorem coe_clutch_eq_convexHull_of_unique [Unique ιᵧ] (C : Finset (ιᵧ → ℝ))
    (Y : Interval (ιᵧ → ℝ)) :
    (clutch C Y : Set (ιᵧ → ℝ)) =
      convexHull ℝ ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))) := by
  refine Subset.antisymm ?_ (convexHull_inter_subset_clutch C Y)
  classical
  let S : Finset (ιᵧ → ℝ) := C.filter (· ∈ Y)
  have hS_coe : (S : Set (ιᵧ → ℝ)) = (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) := by
    ext y; simp [S, and_comm]
  rw [clutch_eq_boxHull_filter, ← hS_coe]
  change (Interval.boxHull S : Set (ιᵧ → ℝ)) ⊆ convexHull ℝ (S : Set (ιᵧ → ℝ))
  rcases S.eq_empty_or_nonempty with hemp | hS
  · rw [hemp]; simp
  · let i₀ : ιᵧ := default
    let S₀ : Finset ℝ := S.image fun y ↦ y i₀
    obtain ⟨yMin, hyMinS, hyMinEq⟩ := Finset.mem_image.1 (S₀.min'_mem (hS.image _))
    obtain ⟨yMax, hyMaxS, hyMaxEq⟩ := Finset.mem_image.1 (S₀.max'_mem (hS.image _))
    have hle_minmax : yMin ≤ yMax := fun i ↦ by
      rw [Subsingleton.elim i i₀, hyMinEq]
      exact Finset.min'_le S₀ (yMax i₀) (Finset.mem_image_of_mem _ hyMaxS)
    let B₀ : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨yMin, yMax⟩, hle_minmax⟩
    have hS_sub : (S : Set (ιᵧ → ℝ)) ⊆ ((B₀ : Interval (ιᵧ → ℝ)) : Set (ιᵧ → ℝ)) := fun y hy ↦
      ⟨fun i ↦ Subsingleton.elim i i₀ ▸
        hyMinEq.le.trans (Finset.min'_le S₀ (y i₀) (Finset.mem_image_of_mem _ hy)),
       fun i ↦ Subsingleton.elim i i₀ ▸
        (Finset.le_max' S₀ (y i₀) (Finset.mem_image_of_mem _ hy)).trans hyMaxEq.ge⟩
    intro z hz
    have hzB := Interval.coe_boxHull_subset_of_subset hS_sub hz
    have hz_lo : yMin i₀ ≤ z i₀ := hzB.1 i₀
    have hz_hi : z i₀ ≤ yMax i₀ := hzB.2 i₀
    rcases eq_or_lt_of_le (hle_minmax i₀) with heq | hlt
    · have hz_eq : z = yMin := by ext i; rw [Subsingleton.elim i i₀]; linarith
      exact hz_eq ▸ subset_convexHull ℝ (S : Set (ιᵧ → ℝ)) hyMinS
    · let t : ℝ := (z i₀ - yMin i₀) / (yMax i₀ - yMin i₀)
      have hpos : 0 < yMax i₀ - yMin i₀ := sub_pos.2 hlt
      have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.2 hz_lo) hpos.le
      have ht₁ : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hpos).2 (by linarith))
      have hcomb : (1 - t) • yMin + t • yMax = z := by
        ext i; rw [Subsingleton.elim i i₀, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        dsimp only [t]; field_simp [hpos.ne']; ring
      exact hcomb ▸ (convex_convexHull ℝ (S : Set (ιᵧ → ℝ)))
        (subset_convexHull ℝ _ hyMinS) (subset_convexHull ℝ _ hyMaxS) ht₁ ht₀ (sub_add_cancel 1 t)

/-- One-dimensional exact convex-hull identity for `CLUTCH` over `Fin 1 → ℝ`:
`(clutch C Y : Set (Fin 1 → ℝ)) = convexHull ℝ ((Y : Set (Fin 1 → ℝ)) ∩ (C : Set (Fin 1 → ℝ)))`. -/
theorem coe_clutch_eq_convexHull_fin1 (C : Finset (Fin 1 → ℝ)) (Y : Interval (Fin 1 → ℝ)) :
    (clutch C Y : Set (Fin 1 → ℝ)) =
      convexHull ℝ ((Y : Set (Fin 1 → ℝ)) ∩ (C : Set (Fin 1 → ℝ))) :=
  coe_clutch_eq_convexHull_of_unique C Y

/-- In dimension two (`Fin 2 → ℝ`), the Euclidean convex hull of `(Y : Set (Fin 2 → ℝ)) ∩ C` can be
a strict subset of the axis-aligned `CLUTCH` box hull `(clutch C Y : Set (Fin 2 → ℝ))` whenever two
catalog items in `Y` are not axis-aligned. -/
theorem exists_fin2_convexHull_inter_ssubset_clutch :
    ∃ (C : Finset (Fin 2 → ℝ)) (Y : NonemptyInterval (Fin 2 → ℝ)),
      convexHull ℝ (((Y : Interval (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∩ (C : Set (Fin 2 → ℝ))) ⊂
        (clutch C Y : Set (Fin 2 → ℝ)) := by
  classical
  let Y : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then 0 else -4, fun j ↦ if j = 0 then 8 else 4⟩,
      fun j ↦ by fin_cases j <;> norm_num⟩
  refine ⟨twoItemCatalog, Y, ssubset_iff_subset_ne.2 ⟨convexHull_inter_subset_clutch _ _, ?_⟩⟩
  intro heq
  let corner : Fin 2 → ℝ := catItem32 ⊓ catItem7m3
  have h32_mem : catItem32 ∈ clutch twoItemCatalog Y :=
    coe_inter_subset_clutch twoItemCatalog Y
      ⟨⟨fun j ↦ by fin_cases j <;> norm_num [Y, catItem32],
        fun j ↦ by fin_cases j <;> norm_num [Y, catItem32]⟩, by simp [twoItemCatalog]⟩
  have h7m3_mem : catItem7m3 ∈ clutch twoItemCatalog Y :=
    coe_inter_subset_clutch twoItemCatalog Y
      ⟨⟨fun j ↦ by fin_cases j <;> norm_num [Y, catItem7m3],
        fun j ↦ by fin_cases j <;> norm_num [Y, catItem7m3]⟩, by simp [twoItemCatalog]⟩
  have hcorner_clutch : corner ∈ (clutch twoItemCatalog Y : Set (Fin 2 → ℝ)) := by
    cases hcl : clutch twoItemCatalog Y with
    | bot => rw [hcl] at h32_mem; cases h32_mem
    | coe _ =>
      rw [hcl] at h32_mem h7m3_mem
      exact ⟨le_inf h32_mem.1 h7m3_mem.1, inf_le_of_left_le h32_mem.2⟩
  let halfspace : Set (Fin 2 → ℝ) := {y | 23 ≤ 5 * y 0 + 4 * y 1}
  have hconv_half : Convex ℝ halfspace := by
    intro u hu v hv a b ha hb hab
    simp only [halfspace, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    have ha23 : 23 * a ≤ a * (5 * u 0 + 4 * u 1) := by nlinarith
    have hb23 : 23 * b ≤ b * (5 * v 0 + 4 * v 1) := by nlinarith
    linarith
  have hinter_sub :
      (((Y : Interval (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∩ (twoItemCatalog : Set (Fin 2 → ℝ))) ⊆
        halfspace := by
    rintro y ⟨_, hyC⟩
    simp only [twoItemCatalog, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hyC
    rcases hyC with rfl | rfl <;> norm_num [halfspace, catItem32, catItem7m3]
  have hcorner_half : corner ∈ halfspace :=
    convexHull_min hinter_sub hconv_half (heq ▸ hcorner_clutch)
  have hcorner0 : corner 0 = 3 := by norm_num [corner, catItem32, catItem7m3]
  have hcorner1 : corner 1 = -3 := by norm_num [corner, catItem32, catItem7m3]
  simp only [halfspace, mem_ofPred_eq, hcorner0, hcorner1] at hcorner_half
  norm_num at hcorner_half

/-- Permutation invariance (catalog-enumeration order independence) of the imperative `clutchLoop`
procedure. -/
theorem clutchLoop_perm {L₁ L₂ : List (ιᵧ → ℝ)} (h : L₁.Perm L₂) (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] : clutchLoop Y L₁ = clutchLoop Y L₂ := by
  classical
  have hfin : L₁.toFinset = L₂.toFinset := by ext y; simp [h.mem_iff]
  rw [clutchLoop_eq_clutch, clutchLoop_eq_clutch, hfin]

/-- Evaluating `clutchLoop Y` on `C.toList` computes `clutch C Y`. -/
theorem clutchLoop_toList (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] : clutchLoop Y C.toList = clutch C Y := by
  classical rw [clutchLoop_eq_clutch, Finset.toList_toFinset]

/-- Refutation post-condition of `CLUTCH`: `clutch C Y = ⊥` if and only if no catalog item belongs
to `Y`. -/
@[simp] theorem clutch_eq_bot_iff {C : Finset (ιᵧ → ℝ)} {Y : Interval (ιᵧ → ℝ)} :
    clutch C Y = ⊥ ↔ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = ∅ := by
  rw [clutch_def, finsetHullContractor_eq_bot_iff]

/-- Non-emptiness post-condition of `CLUTCH`: `clutch C Y ≠ ⊥` if and only if `Y` contains at least
one catalog item. -/
theorem clutch_ne_bot_iff {C : Finset (ιᵧ → ℝ)} {Y : Interval (ιᵧ → ℝ)} :
    clutch C Y ≠ ⊥ ↔ ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))).Nonempty := by
  rw [ne_eq, clutch_eq_bot_iff, nonempty_iff_ne_empty]

/-- Coupled product refutation: `clutchProd C (X.prod Y) = ⊥` if and only if `X = ⊥` or `Y`
contains no catalog item. -/
theorem clutchProd_prod_eq_bot_iff {C : Finset (ιᵧ → ℝ)}
    {X : Interval (ιₓ → ℝ)} {Y : Interval (ιᵧ → ℝ)} :
    clutchProd C (X.prod Y) = ⊥ ↔ X = ⊥ ∨ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = ∅ := by
  rw [clutchProd_prod, Interval.prod_eq_bot_iff, clutch_eq_bot_iff]

/-- General joint-box refutation characterization: `clutchProd C B = ⊥` if and only if `B` contains
no point whose property component lies in `C`. -/
theorem clutchProd_eq_bot_iff {C : Finset (ιᵧ → ℝ)} {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} :
    clutchProd C B = ⊥ ↔ (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ {z | z.2 ∈ C} = ∅ := by
  refine ⟨(isContractor_clutchProd C).disjoint_of_eq_bot, fun hemp ↦ ?_⟩
  cases B with
  | bot => exact clutchProd_bot C
  | coe s =>
    let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
    let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
    have hsprod : (sX : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ)) = s := rfl
    rw [← hsprod, clutchProd_prod_eq_bot_iff]
    refine Or.inr (eq_empty_iff_forall_notMem.2 fun y ⟨hyY, hyC⟩ ↦ ?_)
    have hmem : (sX.fst, y) ∈
        ((s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ {z | z.2 ∈ C} :=
      ⟨⟨⟨le_rfl, hyY.1⟩, ⟨sX.fst_le_snd, hyY.2⟩⟩, hyC⟩
    rw [hemp] at hmem; exact hmem

/-- Certified subspace pruning soundness: if `clutchProd P.catalog B = ⊥`, then `B` contains no
feasible point of `P`. -/
theorem disjoint_feasibleSet_of_clutchProd_eq_bot {P : MixedCategoricalProblem ιₓ ιᵧ κ}
    {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} (hbot : clutchProd P.catalog B = ⊥) :
    (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet = ∅ :=
  (isContractor_feasibleSet_clutchProd P).disjoint_of_eq_bot hbot

/-- Singleton-assignment post-condition of `CLUTCH`: `clutch C Y = Interval.pure y₀` if and only if
`y₀` is the unique catalog item in `Y`. -/
theorem clutch_eq_pure_iff {C : Finset (ιᵧ → ℝ)} {Y : Interval (ιᵧ → ℝ)} {y₀ : ιᵧ → ℝ} :
    clutch C Y = Interval.pure y₀ ↔ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = {y₀} := by
  rw [clutch_def, finsetHullContractor_eq_pure_iff]

/-- Exact-recovery characterization of `CLUTCH`: `(clutch C Y : Set (ιᵧ → ℝ))` equals
`(Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))` if and only if at most one catalog item lies in `Y`. -/
theorem coe_clutch_eq_inter_iff {C : Finset (ιᵧ → ℝ)} {Y : Interval (ιᵧ → ℝ)} :
    (clutch C Y : Set (ιᵧ → ℝ)) = (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) ↔
      ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))).Subsingleton := by
  classical
  have hcoe : ((C.filter (· ∈ Y) : Finset (ιᵧ → ℝ)) : Set (ιᵧ → ℝ)) =
      (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) := by ext y; simp [and_comm]
  rw [clutch_def, coe_finsetHullContractor_eq_inter_iff C Y, ← hcoe, Finset.card_le_one]; rfl

/-- Whenever `Y` contains at least two catalog items of `C`, the contracted box `clutch C Y` is an
infinite continuum relaxation. -/
theorem infinite_coe_clutch_of_two_le_card (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] (hcard : 2 ≤ (C.filter (· ∈ Y)).card) :
    (clutch C Y : Set (ιᵧ → ℝ)).Infinite := by
  rw [clutch_def]; exact infinite_coe_finsetHullContractor_of_two_le_card C Y hcard

/-- Strict-relaxation post-condition of `CLUTCH`: `(Y : Set (ιᵧ → ℝ)) ∩ C` is a strict subset of
`(clutch C Y : Set (ιᵧ → ℝ))` if and only if `2 ≤ (C.filter (· ∈ Y)).card`. -/
theorem ssubset_coe_clutch_iff (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] :
    ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))) ⊂ (clutch C Y : Set (ιᵧ → ℝ)) ↔
      2 ≤ (C.filter (· ∈ Y)).card := by
  rw [clutch_def, ssubset_coe_finsetHullContractor_iff C Y]

/-- Set-level strict-relaxation characterization of `CLUTCH`: `(Y : Set (ιᵧ → ℝ)) ∩ C` is a strict
subset of `(clutch C Y : Set (ιᵧ → ℝ))` if and only if `(Y : Set (ιᵧ → ℝ)) ∩ C` contains at least
two distinct catalog items. -/
theorem ssubset_coe_clutch_iff_nontrivial {C : Finset (ιᵧ → ℝ)} {Y : Interval (ιᵧ → ℝ)} :
    ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))) ⊂ (clutch C Y : Set (ιᵧ → ℝ)) ↔
      ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))).Nontrivial := by
  classical
  have hcoe : ((C.filter (· ∈ Y) : Finset (ιᵧ → ℝ)) : Set (ιᵧ → ℝ)) =
      (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) := by ext y; simp [and_comm]
  have hcard : 2 ≤ (C.filter (· ∈ Y)).card ↔ 1 < (C.filter (· ∈ Y)).card := by omega
  rw [ssubset_coe_clutch_iff C Y, ← hcoe, hcard, Finset.one_lt_card]; rfl

/-- Unified three-case post-condition trichotomy upon completion of `CLUTCH`:
1. `Y ∩ C = ∅` and `clutch C Y = ⊥` (refutation);
2. `Y ∩ C = {y₀}` for a unique item `y₀ ∈ C` in `Y`, and `clutch C Y = Interval.pure y₀`
   (categorical assignment);
3. `2 ≤ (C.filter (· ∈ Y)).card`, `Y ∩ C ⊂ clutch C Y`, and `(clutch C Y : Set (ιᵧ → ℝ))` is
   infinite (strict relaxation requiring further branching or filtering). -/
theorem clutch_trichotomy (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] :
    (clutch C Y = ⊥ ∧ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = ∅) ∨
      (∃ y₀ ∈ C, y₀ ∈ Y ∧ clutch C Y = Interval.pure y₀ ∧
        (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = {y₀}) ∨
      (2 ≤ (C.filter (· ∈ Y)).card ∧
        ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))) ⊂ (clutch C Y : Set (ιᵧ → ℝ)) ∧
        (clutch C Y : Set (ιᵧ → ℝ)).Infinite) := by
  have hcoe : ((C.filter (· ∈ Y) : Finset (ιᵧ → ℝ)) : Set (ιᵧ → ℝ)) =
      (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) := by ext y; simp [and_comm]
  rcases lt_trichotomy (C.filter (· ∈ Y)).card 1 with h0 | h1 | h2
  · have hemp_fin : C.filter (· ∈ Y) = ∅ := Finset.card_eq_zero.1 (by omega)
    have hemp : (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = ∅ := by
      rw [← hcoe, hemp_fin, Finset.coe_empty]
    exact Or.inl ⟨clutch_eq_bot_iff.2 hemp, hemp⟩
  · obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.1 h1
    obtain ⟨hyC, hyY⟩ := Finset.mem_filter.1 (by simp [hy₀] : y₀ ∈ C.filter (· ∈ Y))
    have hsing : (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = {y₀} := by
      rw [← hcoe, hy₀, Finset.coe_singleton]
    exact Or.inr (Or.inl ⟨y₀, hyC, hyY, clutch_eq_pure_iff.2 hsing, hsing⟩)
  · have hge : 2 ≤ (C.filter (· ∈ Y)).card := by omega
    exact Or.inr
      (Or.inr ⟨hge, (ssubset_coe_clutch_iff C Y).2 hge,
        infinite_coe_clutch_of_two_le_card C Y hge⟩)

/-- Decidability-free set formulation of the three-case `CLUTCH` post-condition trichotomy. -/
theorem clutch_set_trichotomy (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    (clutch C Y = ⊥ ∧ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = ∅) ∨
      (∃ y₀ ∈ C, y₀ ∈ Y ∧ clutch C Y = Interval.pure y₀ ∧
        (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) = {y₀}) ∨
      (((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))).Nontrivial ∧
        ((Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))) ⊂ (clutch C Y : Set (ιᵧ → ℝ)) ∧
        (clutch C Y : Set (ιᵧ → ℝ)).Infinite) := by
  classical
  rcases clutch_trichotomy C Y with h0 | h1 | ⟨_, hss, hinf⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨ssubset_coe_clutch_iff_nontrivial.1 hss, hss, hinf⟩)

/-- Iterated constraint propagation alternating a nonlinear constraint contractor `K` with
`clutchProd P.catalog` preserves contractor soundness for `P.constraintSet ∩ P.catalogSet` at every
iteration depth `n : ℕ`, forming a decreasing chain of contracted boxes. -/
theorem isContractor_iterate_clutchProd_comp {P : MixedCategoricalProblem ιₓ ιᵧ κ}
    {K : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    (hK : IsContractor P.constraintSet K) (n : ℕ) :
    IsContractor (P.constraintSet ∩ P.catalogSet) ((clutchProd P.catalog ∘ K)^[n]) ∧
      ∀ B, (clutchProd P.catalog ∘ K)^[n + 1] B ≤ (clutchProd P.catalog ∘ K)^[n] B := by
  have hstep : IsContractor (P.constraintSet ∩ P.catalogSet) (clutchProd P.catalog ∘ K) := by
    have hcat : IsContractor P.catalogSet (clutchProd P.catalog) :=
      P.catalogSet_def ▸ isContractor_clutchProd P.catalog
    exact (hcat.mono_set inter_subset_right).comp (hK.mono_set inter_subset_left)
  refine ⟨?_, fun B ↦ ?_⟩
  · induction n with
    | zero => exact isContractor_id _
    | succ _ ih => rw [Function.iterate_succ]; exact ih.comp hstep
  · rw [Function.iterate_succ']; exact hstep.le _

/-! #### 2B (hull) consistency and separation from Generalized Arc Consistency -/

private lemma exists_inf'_coord {S : Finset (ιᵧ → ℝ)} (hS : S.Nonempty) (j : ιᵧ) :
    ∃ y ∈ S, y j = (S.inf' hS id) j := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, rfl⟩
  | cons a T _ hT ih =>
    rw [Finset.inf'_cons hT, id_eq, Pi.inf_apply]
    rcases le_total (a j) ((T.inf' hT id) j) with hle | hle
    · exact ⟨a, Finset.mem_cons_self a T, (inf_of_le_left hle).symm⟩
    · obtain ⟨y, hyT, hyj⟩ := ih
      exact ⟨y, Finset.mem_cons_of_mem hyT, hyj.trans (inf_of_le_right hle).symm⟩

private lemma exists_sup'_coord {S : Finset (ιᵧ → ℝ)} (hS : S.Nonempty) (j : ιᵧ) :
    ∃ y ∈ S, y j = (S.sup' hS id) j := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, rfl⟩
  | cons a T _ hT ih =>
    rw [Finset.sup'_cons hT, id_eq, Pi.sup_apply]
    rcases le_total ((T.sup' hT id) j) (a j) with hle | hle
    · exact ⟨a, Finset.mem_cons_self a T, (sup_of_le_left hle).symm⟩
    · obtain ⟨y, hyT, hyj⟩ := ih
      exact ⟨y, Finset.mem_cons_of_mem hyT, hyj.trans (sup_of_le_right hle).symm⟩

/-- 2B (hull) consistency of `CLUTCH`: whenever `clutch C Y` is a nonempty box `s`, every
coordinate lower bound `s.fst j` and every coordinate upper bound `s.snd j` is attained by at least
one catalog item in `(Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ))`. -/
theorem clutch_bound_attained {C : Finset (ιᵧ → ℝ)} {Y : Interval (ιᵧ → ℝ)}
    {s : NonemptyInterval (ιᵧ → ℝ)} (hs : clutch C Y = (s : Interval (ιᵧ → ℝ))) (j : ιᵧ) :
    (∃ y ∈ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)), y j = s.fst j) ∧
      (∃ y ∈ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)), y j = s.snd j) := by
  classical
  let S : Finset (ιᵧ → ℝ) := C.filter (· ∈ Y)
  have hS_ne : S.Nonempty := by
    rw [← Interval.boxHull_ne_bot_iff, ← clutch_eq_boxHull_filter, hs]
    exact WithBot.coe_ne_bot
  have hcoe :
      ((⟨⟨S.inf' hS_ne id, S.sup' hS_ne id⟩,
        Finset.inf'_le_of_le id hS_ne.choose_spec (Finset.le_sup' id hS_ne.choose_spec)⟩ :
        NonemptyInterval (ιᵧ → ℝ)) : Interval (ιᵧ → ℝ)) = (s : Interval (ιᵧ → ℝ)) := by
    rw [← Interval.boxHull_eq_coe_of_nonempty hS_ne, ← clutch_eq_boxHull_filter, hs]
  have hs_eq :
      (⟨⟨S.inf' hS_ne id, S.sup' hS_ne id⟩,
        Finset.inf'_le_of_le id hS_ne.choose_spec (Finset.le_sup' id hS_ne.choose_spec)⟩ :
        NonemptyInterval (ιᵧ → ℝ)) = s := Interval.coe_inj.1 hcoe
  have hmem_inter : ∀ {y}, y ∈ S → y ∈ (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) := by
    intro y hy
    obtain ⟨hyC, hyY⟩ := Finset.mem_filter.1 hy
    exact ⟨hyY, hyC⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hyS, hyj⟩ := exists_inf'_coord hS_ne j
    refine ⟨y, hmem_inter hyS, ?_⟩
    rw [← hs_eq]; exact hyj
  · obtain ⟨y, hyS, hyj⟩ := exists_sup'_coord hS_ne j
    refine ⟨y, hmem_inter hyS, ?_⟩
    rw [← hs_eq]; exact hyj

/-- Concrete separation witness in `Fin 2 → ℝ` showing that 2B (hull) consistency enforced by
`CLUTCH` is strictly weaker than Generalized Arc Consistency: the interior point `p = (5, 0)` lies
in `clutch C Y`, yet `p ∉ C` and its first coordinate `p 0 = 5` has no support in the coordinate
projection `{y 0 | y ∈ (Y : Set (Fin 2 → ℝ)) ∩ C}`. -/
theorem clutch_not_gac_fin2 :
    ∃ (C : Finset (Fin 2 → ℝ)) (Y : NonemptyInterval (Fin 2 → ℝ)) (p : Fin 2 → ℝ),
      p ∈ clutch C Y ∧ p ∉ C ∧
        p 0 ∉ (fun y : Fin 2 → ℝ ↦ y 0) ''
          (((Y : Interval (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∩ (C : Set (Fin 2 → ℝ))) := by
  classical
  let Y : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then 0 else -4, fun j ↦ if j = 0 then 8 else 4⟩,
      fun j ↦ by fin_cases j <;> norm_num⟩
  let p : Fin 2 → ℝ := fun j ↦ if j = 0 then (5 : ℝ) else 0
  have h32_mem : catItem32 ∈ clutch twoItemCatalog Y :=
    coe_inter_subset_clutch twoItemCatalog Y
      ⟨⟨fun j ↦ by fin_cases j <;> norm_num [Y, catItem32],
        fun j ↦ by fin_cases j <;> norm_num [Y, catItem32]⟩, by simp [twoItemCatalog]⟩
  have h7m3_mem : catItem7m3 ∈ clutch twoItemCatalog Y :=
    coe_inter_subset_clutch twoItemCatalog Y
      ⟨⟨fun j ↦ by fin_cases j <;> norm_num [Y, catItem7m3],
        fun j ↦ by fin_cases j <;> norm_num [Y, catItem7m3]⟩, by simp [twoItemCatalog]⟩
  refine ⟨twoItemCatalog, Y, p, ?_, ?_, ?_⟩
  · cases hcl : clutch twoItemCatalog Y with
    | bot => rw [hcl] at h32_mem; cases h32_mem
    | coe s =>
      rw [hcl] at h32_mem h7m3_mem
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases j
        · have h0 : s.fst 0 ≤ 3 := by simpa [catItem32] using h32_mem.1 0
          have hp0 : p 0 = 5 := by norm_num [p]
          change s.fst 0 ≤ p 0; linarith
        · have h1 : s.fst 1 ≤ -3 := by simpa [catItem7m3] using h7m3_mem.1 1
          have hp1 : p 1 = 0 := by norm_num [p]
          change s.fst 1 ≤ p 1; linarith
      · fin_cases j
        · have h0 : 7 ≤ s.snd 0 := by simpa [catItem7m3] using h7m3_mem.2 0
          have hp0 : p 0 = 5 := by norm_num [p]
          change p 0 ≤ s.snd 0; linarith
        · have h1 : 2 ≤ s.snd 1 := by simpa [catItem32] using h32_mem.2 1
          have hp1 : p 1 = 0 := by norm_num [p]
          change p 1 ≤ s.snd 1; linarith
  · intro hpC
    simp only [twoItemCatalog, Finset.mem_insert, Finset.mem_singleton] at hpC
    rcases hpC with h32 | h7m3
    · have h0 : p 0 = catItem32 0 := congrArg (fun f ↦ f 0) h32
      norm_num [p, catItem32] at h0
    · have h0 : p 0 = catItem7m3 0 := congrArg (fun f ↦ f 0) h7m3
      norm_num [p, catItem7m3] at h0
  · rintro ⟨y, ⟨_, hyC⟩, hy0⟩
    simp only [twoItemCatalog, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hyC
    rcases hyC with rfl | rfl <;> norm_num [p, catItem32, catItem7m3] at hy0

/-! #### Incremental active-catalog list filtering -/

/-- Active-catalog list filter discarding catalog items outside a contracted box `Y`. -/
def clutchFilterList (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (L : List (ιᵧ → ℝ)) : List (ιᵧ → ℝ) :=
  L.filter fun y ↦ decide (y ∈ Y)

/-- Unfolded `List.filter` definition of `clutchFilterList`. -/
theorem clutchFilterList_def (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (L : List (ιᵧ → ℝ)) :
    clutchFilterList Y L = L.filter (fun y ↦ decide (y ∈ Y)) := rfl

@[simp] theorem clutchFilterList_nil (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)] :
    clutchFilterList Y [] = [] := rfl

/-- Filtering an active-catalog list by a box `Y` never increases its length. -/
theorem clutchFilterList_length_le (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (L : List (ιᵧ → ℝ)) : (clutchFilterList Y L).length ≤ L.length :=
  List.length_filter_le _ L

@[simp, grind =] theorem mem_clutchFilterList_iff (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] {L : List (ιᵧ → ℝ)} {y : ιᵧ → ℝ} :
    y ∈ clutchFilterList Y L ↔ y ∈ L ∧ y ∈ Y := by
  simp [clutchFilterList_def]

/-- Converting a filtered active-catalog list to a `Finset` commutes with filtering by `Y`. -/
theorem clutchFilterList_toFinset [DecidableEq (ιᵧ → ℝ)] (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] (L : List (ιᵧ → ℝ)) :
    (clutchFilterList Y L).toFinset = L.toFinset.filter (· ∈ Y) := by
  ext y; simp

/-- Filtering `L` by `Y` before running `clutchLoop Y` produces the exact same contracted box. -/
@[simp] theorem clutchLoop_clutchFilterList (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (L : List (ιᵧ → ℝ)) : clutchLoop Y (clutchFilterList Y L) = clutchLoop Y L := by
  induction L with
  | nil => rfl
  | cons y tl ih =>
    by_cases hy : y ∈ Y
    · have hcons : clutchFilterList Y (y :: tl) = y :: clutchFilterList Y tl := by
        simp [clutchFilterList_def, hy]
      rw [hcons, clutchLoop_cons, clutchLoop_cons, ih]
    · have hcons : clutchFilterList Y (y :: tl) = clutchFilterList Y tl := by
        simp [clutchFilterList_def, hy]
      rw [hcons, clutchLoop_cons, clutchStep_of_notMem Y _ hy, ih]

/-- Exactness and invariant preservation of the incremental active-catalog list `L`: whenever `L`
contains every item of `C` inside `Y` and only items of `C`, contracting `Y` to a sub-box `Y' ≤ Y`
preserves both invariants for `clutchFilterList Y' L` and makes browsing `L` (or
`clutchFilterList Y' L`) compute the exact full-catalog contraction `clutch C Y'`. -/
theorem clutchLoop_filter_exact (C : Finset (ιᵧ → ℝ)) (Y Y' : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y')] {L : List (ιᵧ → ℝ)} (hY : Y' ≤ Y)
    (hsub : ∀ y ∈ C, y ∈ Y → y ∈ L) (hL : ∀ y ∈ L, y ∈ C) :
    (∀ y ∈ C, y ∈ Y' → y ∈ clutchFilterList Y' L) ∧
      (∀ y ∈ clutchFilterList Y' L, y ∈ C) ∧
      clutchLoop Y' L = clutch C Y' ∧
      clutchLoop Y' (clutchFilterList Y' L) = clutch C Y' := by
  have hloop : clutchLoop Y' L = clutch C Y' := by
    classical
    rw [clutchLoop_eq_clutch, clutch_eq_boxHull_filter, clutch_eq_boxHull_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun ⟨hyL, hy'⟩ ↦ ⟨hL y hyL, hy'⟩,
      fun ⟨hyC, hy'⟩ ↦ ⟨hsub y hyC (Interval.coe_subset_coe.2 hY hy'), hy'⟩⟩
  refine ⟨fun y hyC hy' ↦ (mem_clutchFilterList_iff Y').2
      ⟨hsub y hyC (Interval.coe_subset_coe.2 hY hy'), hy'⟩,
    fun y hy ↦ hL y ((mem_clutchFilterList_iff Y').1 hy).1, hloop, ?_⟩
  rw [clutchLoop_clutchFilterList, hloop]

end ClutchTheory

end Papers.arxiv_2104_03652
