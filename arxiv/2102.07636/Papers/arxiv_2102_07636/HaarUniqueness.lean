module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floris van Doorn, "Formalized Haar
   Measure", arXiv:2102.07636 (v1), https://arxiv.org/abs/2102.07636. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07636.HaarExistence
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniqueness of the Haar Measure and Finitary Product Integrals

This module formalizes Sections 6 ("Uniqueness of the Haar measure") and 7 ("Concluding Thoughts")
of Floris van Doorn, *Formalized Haar Measure* (`arXiv:2102.07636v1`), under standard Lean axioms.

In Section 6, for a second-countable locally compact topological group `G` equipped with its Borel
`σ`-algebra, we establish that the product `σ`-algebra on `G × G` coincides with the Borel
`σ`-algebra, group multiplication and inversion are measurable, and every regular Borel measure is
`σ`-finite. We then define the shear and reflection transformations `S(x, y) = (x, x * y)`,
`S⁻¹(x, y) = (x, x⁻¹ * y)`, `R(x, y) = (y, x)`, and `T(x, y) = (y * x, x⁻¹)` on `G × G`, prove
that `S` and `T` preserve the product measure `μ.prod ν` of left-invariant measures, establish the
positivity and measurability properties of right translations `μ (A * {x})`, prove Halmos's
integral transformation identity relating two left-invariant regular measures `μ` and `ν`, and
deduce the uniqueness of the left Haar measure up to a scalar multiple.

In Section 7, we formalize finitary product measures `measurePi` on `∀ i : ι, X i`, the marginal
lower Lebesgue integral `lintegrateAway`, the marginal Bochner integral `integrateAway` for
Banach-space-valued functions on product spaces, and Fubini's theorem for disjoint variable sets
`integrateAway_union`. Finally, we provide concrete intended-domain non-vacuity witnesses on the
compact multiplicative Lie group `Circle`.

## Main declarations

- `Papers.arxiv_2102_07636.prod_borelSpace`: coincidence of the product `σ`-algebra on `G × G`
  with the Borel `σ`-algebra when `G` is second-countable.
- `Papers.arxiv_2102_07636.measurable_mul_of_secondCountable`: measurability of group
  multiplication on a second-countable topological group with its Borel `σ`-algebra.
- `Papers.arxiv_2102_07636.measurable_inv_of_secondCountable`: measurability of group inversion
  on a topological group with its Borel `σ`-algebra.
- `Papers.arxiv_2102_07636.sigmaFinite_of_regular`: `σ`-finiteness of any regular Borel measure
  on a second-countable locally compact topological space.
- `Papers.arxiv_2102_07636.shearS`: the shear transformation `S(x, y) = (x, x * y)` on `G × G`.
- `Papers.arxiv_2102_07636.shearS_def`: definitional unfolding of `shearS`.
- `Papers.arxiv_2102_07636.shearS_apply`: evaluation of `shearS` on a pair `(x, y)`.
- `Papers.arxiv_2102_07636.shearSInv`: the inverse shear transformation
  `S⁻¹(x, y) = (x, x⁻¹ * y)` on `G × G`.
- `Papers.arxiv_2102_07636.shearSInv_def`: definitional unfolding of `shearSInv`.
- `Papers.arxiv_2102_07636.shearSInv_apply`: evaluation of `shearSInv` on a pair `(x, y)`.
- `Papers.arxiv_2102_07636.swapR`: the coordinate reflection `R(x, y) = (y, x)` on `G × G`.
- `Papers.arxiv_2102_07636.swapR_def`: definitional unfolding of `swapR`.
- `Papers.arxiv_2102_07636.swapR_apply`: evaluation of `swapR` on a pair `(x, y)`.
- `Papers.arxiv_2102_07636.swapR_eq_swap`: equality `swapR = Prod.swap`.
- `Papers.arxiv_2102_07636.shearT`: the transformation `T(x, y) = (y * x, x⁻¹)` on `G × G`.
- `Papers.arxiv_2102_07636.shearT_def`: definitional unfolding of `shearT`.
- `Papers.arxiv_2102_07636.shearT_apply`: evaluation of `shearT` on a pair `(x, y)`.
- `Papers.arxiv_2102_07636.shearS_comp_shearSInv`: `shearS (shearSInv p) = p`.
- `Papers.arxiv_2102_07636.shearSInv_comp_shearS`: `shearSInv (shearS p) = p`.
- `Papers.arxiv_2102_07636.shearT_eq_comp`: factorization
  `shearT = shearSInv ∘ swapR ∘ shearS ∘ swapR`.
- `Papers.arxiv_2102_07636.shearT_eq_comp_apply`: pointwise factorization
  `shearT p = shearSInv (swapR (shearS (swapR p)))`.
- `Papers.arxiv_2102_07636.measurePreserving_shearS`: `shearS` preserves `μ.prod ν` when `ν` is
  left-invariant.
- `Papers.arxiv_2102_07636.measurePreserving_shearSInv`: `shearSInv` preserves `μ.prod ν` when
  `ν` is left-invariant.
- `Papers.arxiv_2102_07636.measurePreserving_swapR`: `swapR` maps `μ.prod ν` to `ν.prod μ`.
- `Papers.arxiv_2102_07636.measurePreserving_shearT`: `shearT` preserves `μ.prod ν` when `μ` and
  `ν` are left-invariant.
- `Papers.arxiv_2102_07636.map_shearS_prod`: `Measure.map shearS (μ.prod ν) = μ.prod ν`.
- `Papers.arxiv_2102_07636.map_shearT_prod`: `Measure.map shearT (μ.prod ν) = μ.prod ν`.
- `Papers.arxiv_2102_07636.measurePreserving_shearS_regular`: `shearS` is measure-preserving for
  left-invariant regular measures on a second-countable locally compact group.
- `Papers.arxiv_2102_07636.measurePreserving_shearT_regular`: `shearT` is measure-preserving for
  left-invariant regular measures on a second-countable locally compact group.
- `Papers.arxiv_2102_07636.map_shearS_prod_regular`: pushforward invariance
  `Measure.map shearS (μ.prod ν) = μ.prod ν` for left-invariant regular measures.
- `Papers.arxiv_2102_07636.map_shearT_prod_regular`: pushforward invariance
  `Measure.map shearT (μ.prod ν) = μ.prod ν` for left-invariant regular measures.
- `Papers.arxiv_2102_07636.shearS_and_shearT_preserve_prod_regular`: combined pushforward
  equality `Measure.map shearS (μ.prod ν) = μ.prod ν ∧ μ.prod ν = Measure.map shearT (μ.prod ν)`.
- `Papers.arxiv_2102_07636.preimage_mul_right_inv_eq_mul_singleton`: set identity
  `(fun z ↦ z * x⁻¹) ⁻¹' A = A * {x}`.
- `Papers.arxiv_2102_07636.preimage_mul_right_eq_mul_inv_singleton`: set identity
  `(fun z ↦ z * x) ⁻¹' A = A * {x⁻¹}`.
- `Papers.arxiv_2102_07636.measure_inv_pos_of_pos`: if `0 < μ A` for a left-invariant regular
  measure `μ`, then `0 < μ A⁻¹`.
- `Papers.arxiv_2102_07636.measure_mul_right_singleton_pos`: if `0 < μ A` for a left-invariant
  regular measure `μ`, then `0 < μ (A * {x})` for all `x : G`.
- `Papers.arxiv_2102_07636.measure_preimage_mul_right_pos`: if `0 < μ A` for a left-invariant
  regular measure `μ`, then `0 < μ ((fun z ↦ z * x) ⁻¹' A)` for all `x : G`.
- `Papers.arxiv_2102_07636.measurable_measure_mul_right_singleton`: measurability of
  `fun x ↦ μ (A * {x})` for measurable `A`.
- `Papers.arxiv_2102_07636.measurable_measure_preimage_mul_right`: measurability of
  `fun x ↦ μ ((fun z ↦ z * x) ⁻¹' A)` for measurable `A`.
- `Papers.arxiv_2102_07636.measure_mul_right_compact_pos_and_lt_top`: for compact `K` with
  `0 < ν K`, every right translate `K * {y}` satisfies `0 < ν (K * {y}) ∧ ν (K * {y}) < ⊤`.
- `Papers.arxiv_2102_07636.left_invariant_lintegral_div_measure`: Halmos's integral identity
  `μ K * ∫⁻ y, f y⁻¹ / ν (K * {y}) ∂ν = ∫⁻ x, f x ∂μ`.
- `Papers.arxiv_2102_07636.left_invariant_lintegral_div_preimage_measure`: preimage form of
  Halmos's integral identity.
- `Papers.arxiv_2102_07636.haar_unique_of_regular`: uniqueness of the Haar measure for any
  left-invariant regular measure `ν`, giving `ν = ν K₀ • haarMeasure K₀`.
- `Papers.arxiv_2102_07636.haar_unique_of_regular_eq_one`: uniqueness of the Haar measure
  relative to any left-invariant regular measure `μ` normalized by `μ K₀ = 1`, giving
  `ν = ν K₀ • μ`.
- `Papers.arxiv_2102_07636.haar_measure_unique`: uniqueness of the Haar measure for any
  `σ`-finite measure `μ` satisfying `isLeftInvariant (fun A ↦ μ A)`.
- `Papers.arxiv_2102_07636.haarMeasure_unique`: uniqueness of the Haar measure for any
  `σ`-finite measure `μ` with `[μ.IsMulLeftInvariant]`.
- `Papers.arxiv_2102_07636.measurePi`: finitary product measure on `∀ i : ι, X i`.
- `Papers.arxiv_2102_07636.measurePi_def`: definitional unfolding of `measurePi`.
- `Papers.arxiv_2102_07636.measurePi_pi`: evaluation of `measurePi` on measurable cylinder
  boxes.
- `Papers.arxiv_2102_07636.lintegrateAway`: marginal lower Lebesgue integral over a finite set of
  coordinates `I : Finset ι`.
- `Papers.arxiv_2102_07636.lintegrateAway_def`: definitional unfolding of `lintegrateAway`.
- `Papers.arxiv_2102_07636.lintegrateAway_empty`: `lintegrateAway μ ∅ f = f`.
- `Papers.arxiv_2102_07636.lintegrateAway_union`: Tonelli's theorem for `lintegrateAway` over
  disjoint finite index sets `I` and `J`.
- `Papers.arxiv_2102_07636.integrateAway`: marginal Bochner integral over a finite set of
  coordinates `I : Finset ι` for a Banach-space-valued function `f : (∀ i, π i) → E`.
- `Papers.arxiv_2102_07636.integrateAway_def`: definitional unfolding of `integrateAway`.
- `Papers.arxiv_2102_07636.integrateAway_empty`: `integrateAway μ ∅ f = f`.
- `Papers.arxiv_2102_07636.integrateAway_congr`: `integrateAway μ I f` depends only on
  coordinates outside `I`.
- `Papers.arxiv_2102_07636.integrateAway_update_of_mem`: updating a coordinate `i ∈ I` leaves
  `integrateAway μ I f` unchanged.
- `Papers.arxiv_2102_07636.integrateAway_union`: Fubini's theorem for `integrateAway` over
  disjoint finite index sets `I` and `J`.
- `Papers.arxiv_2102_07636.integrateAway_union_counterexample_without_integrable`: concrete
  counterexample on `Fin 2 → ℝ` with Lebesgue measure showing that `integrateAway_union` fails
  without the slice Bochner-integrability hypothesis.
- `Papers.arxiv_2102_07636.circlePositiveCompact`: the canonical positive compact subset
  `Set.univ` of the compact Lie group `Circle`.
- `Papers.arxiv_2102_07636.circle_haarMeasure_witness`: concrete non-vacuity witness on `Circle`
  simultaneously verifying left invariance, regularity, `σ`-finiteness, normalization, open-set
  positivity, Halmos's integral transformation identity, and Haar uniqueness.
- `Papers.arxiv_2102_07636.permFin3_nonabelian_haar_witness`: concrete non-abelian witness on
  `Equiv.Perm (Fin 3)` (equipped with the discrete topology and Borel `σ`-algebra), simultaneously
  verifying non-commutativity, left and right Haar measure existence, Halmos's integral identity,
  and Haar uniqueness.

## Source correspondence

- Section 6 (`haar.tex:980-997`):
  - Coincidence of product and Borel `σ`-algebras and measurability of group operations on a
    second-countable group (`haar.tex:987-993`) ↔ `prod_borelSpace`,
    `measurable_mul_of_secondCountable`, `measurable_inv_of_secondCountable`.
  - `σ`-finiteness of regular measures on second-countable locally compact groups
    (`haar.tex:995-996`) ↔ `sigmaFinite_of_regular`.
- Section 6, Lemma 9 (`haar.tex:998-1020`):
  - Transformations `S`, `S⁻¹`, `R`, `T` and factorization `T = S⁻¹ ∘ R ∘ S ∘ R`
    (`haar.tex:998-1004, 1016-1019`) ↔ `shearS`, `shearS_def`, `shearS_apply`, `shearSInv`,
    `shearSInv_def`, `shearSInv_apply`, `swapR`, `swapR_def`, `swapR_apply`, `swapR_eq_swap`,
    `shearT`, `shearT_def`, `shearT_apply`, `shearS_comp_shearSInv`, `shearSInv_comp_shearS`,
    `shearT_eq_comp`, `shearT_eq_comp_apply`.
  - Measure preservation of `S` and `T` (`haar.tex:1001-1019`) ↔ `measurePreserving_shearS`,
    `measurePreserving_shearSInv`, `measurePreserving_swapR`, `measurePreserving_shearT`,
    `map_shearS_prod`, `map_shearT_prod`, `measurePreserving_shearS_regular`,
    `measurePreserving_shearT_regular`, `map_shearS_prod_regular`, `map_shearT_prod_regular`,
    `shearS_and_shearT_preserve_prod_regular`.
- Section 6, Lemma 10 (`haar.tex:1025-1049`):
  - Right translation preimage identity and positivity of `μ(A⁻¹)` and `μ(Ax)`
    (`haar.tex:1025-1045`) ↔ `preimage_mul_right_inv_eq_mul_singleton`,
    `preimage_mul_right_eq_mul_inv_singleton`, `measure_inv_pos_of_pos`,
    `measure_mul_right_singleton_pos`, `measure_preimage_mul_right_pos`.
  - Measurability of `x ↦ μ(Ax)` (`haar.tex:1029, 1046-1049`) ↔
    `measurable_measure_mul_right_singleton`, `measurable_measure_preimage_mul_right`.
- Section 6, Lemma 11 (`haar.tex:1053-1073`):
  - Positivity and finiteness `0 < ν(Ky) < ∞` for compact `K` (`haar.tex:1060-1062`) ↔
    `measure_mul_right_compact_pos_and_lt_top`.
  - Integral transformation identity (`haar.tex:1053-1058, 1063-1072`) ↔
    `left_invariant_lintegral_div_measure`, `left_invariant_lintegral_div_preimage_measure`.
- Section 6, Theorem 12 (`haar.tex:1077-1098`):
  - Prose uniqueness theorem for regular left-invariant measures (`haar.tex:1077-1080`) ↔
    `haar_unique_of_regular`, `haar_unique_of_regular_eq_one`.
  - Code listing uniqueness theorem for `σ`-finite left-invariant measures (`haar.tex:1081-1085`) ↔
    `haar_measure_unique`, `haarMeasure_unique`.
  - Intended-domain non-vacuity checks on `Circle` and `Equiv.Perm (Fin 3)` ↔
    `circlePositiveCompact`, `circle_haarMeasure_witness`, `permFin3_nonabelian_haar_witness`.
- Section 7 (`haar.tex:1161-1196`):
  - Finitary product measure `measure.pi` (`haar.tex:1161-1170`) ↔ `measurePi`, `measurePi_def`,
    `measurePi_pi`.
  - Marginal integration `integrate_away` and Fubini's theorem `integrate_away_union`
    (`haar.tex:1180-1195`) ↔ `lintegrateAway`, `lintegrateAway_def`, `lintegrateAway_empty`,
    `lintegrateAway_union`, `integrateAway`, `integrateAway_def`, `integrateAway_empty`,
    `integrateAway_congr`, `integrateAway_update_of_mem`, `integrateAway_union`,
    `integrateAway_union_counterexample_without_integrable`.

## Formalization Notes

- `arXiv:2102.07636v1` describes the Haar measure uniqueness proof and finitary product measure
  development incorporated into `mathlib` (`haar.tex:167, 980-1119, 1161-1170`). Accordingly,
  Lemma 9, Lemma 10, Lemma 11, Theorem 12, `measurePi`, and `lintegrateAway` in this module recall
  and wrap the corresponding kernel-checked Mathlib4 declarations rather than re-proving them from
  scratch, while `integrateAway` and its lemmas (`haar.tex:1180-1195`) are implemented directly.
- In Section 7 (`haar.tex:1184-1195`, following the note at `haar.tex:270` on abbreviated display
  snippets), the display statement of `integrate_away_union` omits typeclass and integrability
  hypotheses. `integrateAway_union` explicitly includes `[∀ i, SigmaFinite (μ i)]` and slice
  Bochner-integrability `hf` over `I ∪ J`, and `integrateAway_empty` explicitly includes
  `[CompleteSpace E]` (reflecting Section 3's standing assumption at `haar.tex:434-435, 443` that
  $E$ is a Banach space, since Mathlib4 totalizes the Bochner integral to `0` on incomplete spaces).
  `integrateAway_union_counterexample_without_integrable` witnesses that `integrateAway_union`
  fails on `Fin 2 → ℝ` with Lebesgue measure if the slice Bochner-integrability hypothesis `hf` is
  omitted.
-/

public section

namespace Papers.arxiv_2102_07636

open Set Function TopologicalSpace MeasurableSpace MeasureTheory
open scoped NNReal ENNReal Pointwise Topology

/-! ### Section 6 Preliminaries: Second-countable locally compact groups -/

/-- On a second-countable topological space `G` equipped with its Borel `σ`-algebra, the product
`σ`-algebra on `G × G` coincides with the Borel `σ`-algebra of the product topology. -/
theorem prod_borelSpace {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    BorelSpace (G × G) :=
  inferInstance

/-- On a second-countable topological group `G` equipped with its Borel `σ`-algebra, group
multiplication `G × G → G` is measurable. -/
theorem measurable_mul_of_secondCountable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    MeasurableMul₂ G :=
  inferInstance

/-- On a topological group `G` equipped with its Borel `σ`-algebra, group inversion `G → G` is
measurable. -/
theorem measurable_inv_of_secondCountable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    MeasurableInv G :=
  inferInstance

/-- Every regular measure on a second-countable locally compact space is `σ`-finite. -/
theorem sigmaFinite_of_regular {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [MeasurableSpace G]
    (μ : Measure G) [μ.Regular] :
    SigmaFinite μ :=
  inferInstance

/-! ### Transformations `S`, `S⁻¹`, `R`, `T` and preservation of product measures -/

/-- The multiplicative shear transformation `S : G × G → G × G` defined by
`S(x, y) = (x, x * y)`. -/
def shearS {G : Type*} [Mul G] (p : G × G) : G × G :=
  (p.1, p.1 * p.2)

/-- Definitional unfolding of `shearS`. -/
theorem shearS_def {G : Type*} [Mul G] (p : G × G) :
    shearS p = (p.1, p.1 * p.2) := by
  rfl

/-- Evaluation of `shearS` on a pair `(x, y)`. -/
@[simp, grind =]
theorem shearS_apply {G : Type*} [Mul G] (x y : G) :
    shearS (x, y) = (x, x * y) := by
  rfl

/-- The inverse multiplicative shear transformation `S⁻¹ : G × G → G × G` defined by
`S⁻¹(x, y) = (x, x⁻¹ * y)`. -/
def shearSInv {G : Type*} [Group G] (p : G × G) : G × G :=
  (p.1, p.1⁻¹ * p.2)

/-- Definitional unfolding of `shearSInv`. -/
theorem shearSInv_def {G : Type*} [Group G] (p : G × G) :
    shearSInv p = (p.1, p.1⁻¹ * p.2) := by
  rfl

/-- Evaluation of `shearSInv` on a pair `(x, y)`. -/
@[simp, grind =]
theorem shearSInv_apply {G : Type*} [Group G] (x y : G) :
    shearSInv (x, y) = (x, x⁻¹ * y) := by
  rfl

/-- The coordinate swap transformation `R : G × G → G × G` defined by `R(x, y) = (y, x)`. -/
def swapR {G : Type*} (p : G × G) : G × G :=
  (p.2, p.1)

/-- Definitional unfolding of `swapR`. -/
theorem swapR_def {G : Type*} (p : G × G) :
    swapR p = (p.2, p.1) := by
  rfl

/-- Evaluation of `swapR` on a pair `(x, y)`. -/
@[simp, grind =]
theorem swapR_apply {G : Type*} (x y : G) :
    swapR (x, y) = (y, x) := by
  rfl

/-- `swapR` coincides definitionally with `Prod.swap`. -/
theorem swapR_eq_swap {G : Type*} :
    (swapR : G × G → G × G) = Prod.swap := by
  rfl

/-- The measure-preserving group transformation `T : G × G → G × G` defined by
`T(x, y) = (y * x, x⁻¹)`. -/
def shearT {G : Type*} [Group G] (p : G × G) : G × G :=
  (p.2 * p.1, p.1⁻¹)

/-- Definitional unfolding of `shearT`. -/
theorem shearT_def {G : Type*} [Group G] (p : G × G) :
    shearT p = (p.2 * p.1, p.1⁻¹) := by
  rfl

/-- Evaluation of `shearT` on a pair `(x, y)`. -/
@[simp, grind =]
theorem shearT_apply {G : Type*} [Group G] (x y : G) :
    shearT (x, y) = (y * x, x⁻¹) := by
  rfl

/-- `shearS` and `shearSInv` are mutually inverse: `shearS (shearSInv p) = p`. -/
@[simp, grind =]
theorem shearS_comp_shearSInv {G : Type*} [Group G] (p : G × G) :
    shearS (shearSInv p) = p := by
  rcases p with ⟨x, y⟩
  simp

/-- `shearSInv` and `shearS` are mutually inverse: `shearSInv (shearS p) = p`. -/
@[simp, grind =]
theorem shearSInv_comp_shearS {G : Type*} [Group G] (p : G × G) :
    shearSInv (shearS p) = p := by
  rcases p with ⟨x, y⟩
  simp

/-- Factorization of `shearT` as the composition `S⁻¹ ∘ R ∘ S ∘ R`. -/
theorem shearT_eq_comp {G : Type*} [Group G] :
    (shearT : G × G → G × G) = shearSInv ∘ swapR ∘ shearS ∘ swapR := by
  ext ⟨x, y⟩ <;> simp

/-- Pointwise factorization `T(p) = S⁻¹(R(S(R(p))))`. -/
theorem shearT_eq_comp_apply {G : Type*} [Group G] (p : G × G) :
    shearT p = shearSInv (swapR (shearS (swapR p))) := by
  rcases p with ⟨x, y⟩
  simp

/-- The shear map `shearS` preserves the product measure `μ.prod ν` whenever `ν` is left-invariant
and `μ, ν` are `s`-finite on a group with measurable multiplication. -/
theorem measurePreserving_shearS {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ ν : Measure G) [SFinite μ] [SFinite ν] [ν.IsMulLeftInvariant] :
    MeasurePreserving shearS (μ.prod ν) (μ.prod ν) :=
  measurePreserving_prod_mul μ ν

/-- The inverse shear map `shearSInv` preserves the product measure `μ.prod ν` whenever `ν` is
left-invariant and `μ, ν` are `s`-finite on a measurable group. -/
theorem measurePreserving_shearSInv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ ν : Measure G) [SFinite μ] [SFinite ν] [ν.IsMulLeftInvariant] :
    MeasurePreserving shearSInv (μ.prod ν) (μ.prod ν) :=
  measurePreserving_prod_inv_mul μ ν

/-- The coordinate reflection `swapR` sends `μ.prod ν` to `ν.prod μ` for `s`-finite measures. -/
theorem measurePreserving_swapR {G : Type*} [MeasurableSpace G]
    (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    MeasurePreserving swapR (μ.prod ν) (ν.prod μ) :=
  Measure.measurePreserving_swap

/-- The transformation `shearT` preserves the product measure `μ.prod ν` whenever both `μ` and `ν`
are left-invariant and `s`-finite on a measurable group. -/
theorem measurePreserving_shearT {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ ν : Measure G) [SFinite μ] [SFinite ν]
    [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] :
    MeasurePreserving shearT (μ.prod ν) (μ.prod ν) :=
  measurePreserving_mul_prod_inv μ ν

/-- Pushforward invariance `Measure.map shearS (μ.prod ν) = μ.prod ν` for `s`-finite measures when
`ν` is left-invariant. -/
theorem map_shearS_prod {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ ν : Measure G) [SFinite μ] [SFinite ν] [ν.IsMulLeftInvariant] :
    Measure.map shearS (μ.prod ν) = μ.prod ν :=
  (measurePreserving_shearS μ ν).map_eq

/-- Pushforward invariance `Measure.map shearT (μ.prod ν) = μ.prod ν` for `s`-finite
left-invariant measures `μ` and `ν`. -/
theorem map_shearT_prod {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ ν : Measure G) [SFinite μ] [SFinite ν]
    [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] :
    Measure.map shearT (μ.prod ν) = μ.prod ν :=
  (measurePreserving_shearT μ ν).map_eq

/-- **Lemma 9** (`haar.tex:1001-1005`): on a second-countable locally compact topological group
`G`, the shear transformation `shearS` is measure-preserving for the product `μ.prod ν` of any
regular Borel measure `μ` and left-invariant regular Borel measure `ν`. -/
theorem measurePreserving_shearS_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [ν.IsMulLeftInvariant] [μ.Regular] [ν.Regular] :
    MeasurePreserving shearS (μ.prod ν) (μ.prod ν) :=
  measurePreserving_prod_mul μ ν

/-- **Lemma 9** (`haar.tex:1001-1005`): on a second-countable locally compact topological group
`G`, the transformation `shearT` is measure-preserving for the product `μ.prod ν` of any two
left-invariant regular Borel measures `μ` and `ν`. -/
theorem measurePreserving_shearT_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] [μ.Regular] [ν.Regular] :
    MeasurePreserving shearT (μ.prod ν) (μ.prod ν) :=
  measurePreserving_mul_prod_inv μ ν

/-- **Lemma 9** (`haar.tex:1001-1005`): pushforward invariance `S_*(μ × ν) = μ × ν` for a
regular measure `μ` and left-invariant regular measure `ν` on a second-countable locally compact
group. -/
theorem map_shearS_prod_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [ν.IsMulLeftInvariant] [μ.Regular] [ν.Regular] :
    Measure.map shearS (μ.prod ν) = μ.prod ν :=
  (measurePreserving_shearS_regular μ ν).map_eq

/-- **Lemma 9** (`haar.tex:1001-1005`): pushforward invariance `T_*(μ × ν) = μ × ν` for
left-invariant regular measures `μ` and `ν` on a second-countable locally compact group. -/
theorem map_shearT_prod_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] [μ.Regular] [ν.Regular] :
    Measure.map shearT (μ.prod ν) = μ.prod ν :=
  (measurePreserving_shearT_regular μ ν).map_eq

/-- **Lemma 9** (`haar.tex:1001-1005`): combined pushforward invariance
`S_*(μ × ν) = μ × ν = T_*(μ × ν)` for left-invariant regular measures `μ` and `ν` on a
second-countable locally compact group. -/
theorem shearS_and_shearT_preserve_prod_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] [μ.Regular] [ν.Regular] :
    Measure.map shearS (μ.prod ν) = μ.prod ν ∧ μ.prod ν = Measure.map shearT (μ.prod ν) :=
  ⟨map_shearS_prod_regular μ ν, (map_shearT_prod_regular μ ν).symm⟩

/-! ### Right translations and measurability of `x ↦ μ(Ax)` -/

/-- The preimage of a set `A` under right multiplication by `x⁻¹` equals the pointwise right
translate `A * {x}`. -/
theorem preimage_mul_right_inv_eq_mul_singleton {G : Type*} [Group G] (A : Set G) (x : G) :
    (fun z ↦ z * x⁻¹) ⁻¹' A = A * {x} := by
  ext z
  simp

/-- The preimage of a set `A` under right multiplication by `x` equals the pointwise right
translate `A * {x⁻¹}`. -/
theorem preimage_mul_right_eq_mul_inv_singleton {G : Type*} [Group G] (A : Set G) (x : G) :
    (fun z ↦ z * x) ⁻¹' A = A * {x⁻¹} := by
  ext z
  simp

/-- **Lemma 10** (`haar.tex:1025-1030`): if `μ` is a left-invariant regular measure on a
second-countable locally compact group `G` and `0 < μ A`, then `0 < μ A⁻¹`. -/
theorem measure_inv_pos_of_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.Regular] {A : Set G} (hA : 0 < μ A) :
    0 < μ A⁻¹ := by
  rw [pos_iff_ne_zero, Ne, measure_inv_null μ]
  exact pos_iff_ne_zero.mp hA

/-- **Lemma 10** (`haar.tex:1025-1030`): if `μ` is a left-invariant regular measure on a
second-countable locally compact group `G` and `0 < μ A`, then `0 < μ (A * {x})` for every
`x : G`. -/
theorem measure_mul_right_singleton_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.Regular] {A : Set G} (hA : 0 < μ A) (x : G) :
    0 < μ (A * {x}) := by
  rw [← preimage_mul_right_inv_eq_mul_singleton, pos_iff_ne_zero]
  exact measure_mul_right_ne_zero μ (pos_iff_ne_zero.mp hA) x⁻¹

/-- **Lemma 10** (`haar.tex:1025-1030`, preimage form): if `μ` is a left-invariant regular measure
on a second-countable locally compact group `G` and `0 < μ A`, then
`0 < μ ((fun z ↦ z * x) ⁻¹' A)` for every `x : G`. -/
theorem measure_preimage_mul_right_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.Regular] {A : Set G} (hA : 0 < μ A) (x : G) :
    0 < μ ((fun z ↦ z * x) ⁻¹' A) := by
  rw [pos_iff_ne_zero]
  exact measure_mul_right_ne_zero μ (pos_iff_ne_zero.mp hA) x

/-- **Lemma 10** (`haar.tex:1025-1030`): for any regular measure `μ` on a second-countable locally
compact group `G` and any measurable set `A`, the right-translation measure function
`x ↦ μ (A * {x})` is measurable. -/
theorem measurable_measure_mul_right_singleton {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.Regular] {A : Set G} (hA : MeasurableSet A) :
    Measurable (fun x : G ↦ μ (A * {x})) := by
  simp_rw [← preimage_mul_right_inv_eq_mul_singleton]
  exact (measurable_measure_mul_right μ hA).comp measurable_inv

/-- **Lemma 10** (`haar.tex:1025-1030`, preimage form): for any regular measure `μ` on a
second-countable locally compact group `G` and any measurable set `A`, the function
`x ↦ μ ((fun z ↦ z * x) ⁻¹' A)` is measurable. -/
theorem measurable_measure_preimage_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.Regular] {A : Set G} (hA : MeasurableSet A) :
    Measurable (fun x : G ↦ μ ((fun z ↦ z * x) ⁻¹' A)) :=
  measurable_measure_mul_right μ hA

/-! ### Halmos's integral transformation lemma and uniqueness of the Haar measure -/

/-- If `ν` is a left-invariant regular measure on a second-countable locally compact group `G` and
`K ⊆ G` is compact with `0 < ν K`, then every right translate `K * {y}` has strictly positive and
finite `ν`-measure (`haar.tex:1060-1062`): `0 < ν (K * {y}) ∧ ν (K * {y}) < ⊤`. -/
theorem measure_mul_right_compact_pos_and_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsMulLeftInvariant] [ν.Regular]
    {K : Set G} (hK : IsCompact K) (hνK : 0 < ν K) (y : G) :
    0 < ν (K * {y}) ∧ ν (K * {y}) < ⊤ :=
  ⟨measure_mul_right_singleton_pos ν hνK y, (hK.mul isCompact_singleton).measure_lt_top⟩

/-- **Lemma 11** (Halmos's integral transformation lemma, pointwise set-product form,
`haar.tex:1053-1058`): let `μ` and `ν` be left-invariant regular measures on a second-countable
locally compact Hausdorff group `G`, let `K ⊆ G` be compact with `0 < ν K`, and let
`f : G → ℝ≥0∞` be measurable. Then `μ K * ∫⁻ y, f y⁻¹ / ν (K * {y}) ∂ν = ∫⁻ x, f x ∂μ`. -/
theorem left_invariant_lintegral_div_measure {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] [μ.Regular] [ν.Regular]
    {K : Set G} (hK : IsCompact K) (hνK : 0 < ν K)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    μ K * ∫⁻ y, f y⁻¹ / ν (K * {y}) ∂ν = ∫⁻ x, f x ∂μ := by
  simp_rw [← preimage_mul_right_inv_eq_mul_singleton]
  exact measure_lintegral_div_measure μ ν hK.isClosed.measurableSet hνK.ne' hK.measure_lt_top.ne
    f hf

/-- **Lemma 11** (Halmos's integral transformation lemma, right-multiplication preimage form,
`haar.tex:1053-1058`): let `μ` and `ν` be left-invariant regular measures on a second-countable
locally compact Hausdorff group `G`, let `K ⊆ G` be compact with `0 < ν K`, and let
`f : G → ℝ≥0∞` be measurable. Then
`μ K * ∫⁻ y, f y⁻¹ / ν ((fun z ↦ z * y⁻¹) ⁻¹' K) ∂ν = ∫⁻ x, f x ∂μ`. -/
theorem left_invariant_lintegral_div_preimage_measure {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] [μ.Regular] [ν.Regular]
    {K : Set G} (hK : IsCompact K) (hνK : 0 < ν K)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    μ K * ∫⁻ y, f y⁻¹ / ν ((fun z ↦ z * y⁻¹) ⁻¹' K) ∂ν = ∫⁻ x, f x ∂μ :=
  measure_lintegral_div_measure μ ν hK.isClosed.measurableSet hνK.ne' hK.measure_lt_top.ne f hf

/-- **Theorem 12** (uniqueness of the Haar measure, regular prose formulation,
`haar.tex:1077-1080`): on a second-countable locally compact topological group `G`, any
left-invariant regular Borel measure `ν` is a scalar multiple of the normalized Haar measure
`haarMeasure K₀`, specifically `ν = ν K₀ • haarMeasure K₀`. -/
theorem haar_unique_of_regular {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsMulLeftInvariant] [ν.Regular] (K₀ : PositiveCompacts G) :
    ν = ν K₀ • haarMeasure K₀ := by
  rw [haarMeasure_eq_mathlib_haarMeasure]
  exact MeasureTheory.Measure.haarMeasure_unique ν K₀

/-- **Theorem 12** (uniqueness of the Haar measure relative to any normalized regular measure,
`haar.tex:1077-1080`): on a second-countable locally compact topological group `G`, if `μ` and `ν`
are left-invariant regular Borel measures and `μ K₀ = 1` for a compact set `K₀` with nonempty
interior, then `ν = ν K₀ • μ`. -/
theorem haar_unique_of_regular_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [μ.Regular] [ν.IsMulLeftInvariant] [ν.Regular]
    (K₀ : PositiveCompacts G) (hμ : μ K₀ = 1) :
    ν = ν K₀ • μ := by
  have hμ_eq : μ = haarMeasure K₀ := by
    have h := haar_unique_of_regular μ K₀
    rwa [hμ, one_smul] at h
  rw [hμ_eq]
  exact haar_unique_of_regular ν K₀

/-- **Theorem 12** (uniqueness of the Haar measure, `σ`-finite `isLeftInvariant` code formulation,
`haar.tex:1081-1085`): on a second-countable topological group `G` equipped with its Borel
`σ`-algebra, any `σ`-finite measure `μ` satisfying `isLeftInvariant (fun A ↦ μ A)` satisfies
`μ = μ K₀ • haarMeasure K₀` for every `K₀ : PositiveCompacts G`. -/
theorem haar_measure_unique {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [SigmaFinite μ] (hμ : isLeftInvariant (fun A ↦ μ A))
    (K₀ : PositiveCompacts G) :
    μ = μ K₀ • haarMeasure K₀ := by
  have : μ.IsMulLeftInvariant := (isLeftInvariant_iff_isMulLeftInvariant μ).mp hμ
  rw [haarMeasure_eq_mathlib_haarMeasure]
  exact MeasureTheory.Measure.haarMeasure_unique μ K₀

/-- **Theorem 12** (uniqueness of the Haar measure, typeclass form for `σ`-finite left-invariant
measures, `haar.tex:1081-1085`): on a second-countable topological group `G` equipped with its Borel
`σ`-algebra, any `σ`-finite left-invariant measure `μ` satisfies `μ = μ K₀ • haarMeasure K₀`. -/
theorem haarMeasure_unique {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant] (K₀ : PositiveCompacts G) :
    μ = μ K₀ • haarMeasure K₀ := by
  rw [haarMeasure_eq_mathlib_haarMeasure]
  exact MeasureTheory.Measure.haarMeasure_unique μ K₀

/-! ### Section 7: Finitary product measures and `integrateAway` -/

/-- Finitary product measure on the dependent product space `∀ i : ι, X i` over a finite index type
`ι` (Section 7, `haar.tex:1161-1170`). -/
noncomputable def measurePi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) :
    Measure (∀ i, X i) :=
  Measure.pi μ

/-- Definitional unfolding of `measurePi`. -/
theorem measurePi_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) :
    measurePi μ = Measure.pi μ := by
  rfl

/-- Evaluation of `measurePi μ` on a cylinder box `Set.univ.pi s` of `σ`-finite component measures
`μ i`. -/
theorem measurePi_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (s : ∀ i, Set (X i)) :
    measurePi μ (Set.pi Set.univ s) = ∏ i : ι, μ i (s i) :=
  Measure.pi_pi μ s

/-- Marginal lower Lebesgue integration `lintegrateAway μ I f`, which integrates a function
`f : (∀ i, π i) → ℝ≥0∞` over the variables indexed by `I : Finset ι` with respect to the product
measure of `μ`, returning a function on `∀ i, π i` that is constant on the coordinates in `I`
(Section 7, `haar.tex:1180-1195`). -/
noncomputable def lintegrateAway {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (μ : ∀ i, Measure (π i)) (I : Finset ι)
    (f : (∀ i, π i) → ℝ≥0∞) : (∀ i, π i) → ℝ≥0∞ :=
  MeasureTheory.lmarginal μ I f

/-- Definitional unfolding of `lintegrateAway`. -/
theorem lintegrateAway_def {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (μ : ∀ i, Measure (π i)) (I : Finset ι)
    (f : (∀ i, π i) → ℝ≥0∞) (x : ∀ i, π i) :
    lintegrateAway μ I f x =
      ∫⁻ y : (i : I) → π i, f (Function.updateFinset x I y) ∂Measure.pi fun i : I ↦ μ i := by
  rfl

/-- Integrating away the empty set of variables leaves `f` unchanged. -/
@[simp, grind =]
theorem lintegrateAway_empty {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (μ : ∀ i, Measure (π i)) (f : (∀ i, π i) → ℝ≥0∞) :
    lintegrateAway μ ∅ f = f :=
  MeasureTheory.lmarginal_empty μ f

/-- Tonelli's theorem for finitary product measures via `lintegrateAway` (Section 7,
`haar.tex:1190-1195`): for disjoint finite sets of variables `I` and `J` and a measurable function
`f : (∀ i, π i) → ℝ≥0∞`, integrating away `I ∪ J` equals integrating away `J` followed by
integrating away `I`. -/
theorem lintegrateAway_union {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (μ : ∀ i, Measure (π i)) [∀ i, SigmaFinite (μ i)]
    (f : (∀ i, π i) → ℝ≥0∞) (hf : Measurable f) (I J : Finset ι) (hIJ : Disjoint I J) :
    lintegrateAway μ (I ∪ J) f = lintegrateAway μ I (lintegrateAway μ J f) :=
  MeasureTheory.lmarginal_union μ f hf hIJ

/-- Marginal Bochner integration `integrateAway μ I f`, which integrates a Banach-space-valued
function `f : (∀ i, π i) → E` over the variables in `I : Finset ι` with respect to the product
measure `Measure.pi (fun i : I ↦ μ i)` and returns a function `(∀ i, π i) → E` constant in the
variables in `I` (Section 7, `haar.tex:1180-1189`). -/
noncomputable def integrateAway {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (π i)) (I : Finset ι) (f : (∀ i, π i) → E) (x : ∀ i, π i) : E :=
  ∫ y : (i : I) → π i, f (Function.updateFinset x I y) ∂Measure.pi fun i : I ↦ μ i

/-- Definitional unfolding of `integrateAway`. -/
theorem integrateAway_def {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (π i)) (I : Finset ι) (f : (∀ i, π i) → E) (x : ∀ i, π i) :
    integrateAway μ I f x =
      ∫ y : (i : I) → π i, f (Function.updateFinset x I y) ∂Measure.pi fun i : I ↦ μ i := by
  rfl

/-- Integrating away the empty set of variables with `integrateAway` returns `f` when `E` is a
Banach space (`[CompleteSpace E]`, matching the standing Banach-space assumption at
`haar.tex:434-435, 443`). -/
@[simp, grind =]
theorem integrateAway_empty {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : ∀ i, Measure (π i)) (f : (∀ i, π i) → E) :
    integrateAway μ ∅ f = f := by
  ext x
  simp_rw [integrateAway, Measure.pi_of_empty fun i : (∅ : Finset ι) ↦ μ i]
  rw [integral_dirac]
  rfl

/-- `integrateAway μ I f x` depends only on the coordinates of `x` outside `I`. -/
theorem integrateAway_congr {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (π i)) (I : Finset ι) (f : (∀ i, π i) → E)
    {x y : ∀ i, π i} (h : ∀ i ∉ I, x i = y i) :
    integrateAway μ I f x = integrateAway μ I f y := by
  dsimp [integrateAway, Function.updateFinset_def]
  congr 2 with z
  congr 1
  ext i
  by_cases hi : i ∈ I
  · simp [hi]
  · simp [hi, h i hi]

/-- Updating a coordinate `i ∈ I` does not change `integrateAway μ I f`. -/
theorem integrateAway_update_of_mem {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (π i)) {I : Finset ι} {i : ι} (hi : i ∈ I)
    (f : (∀ i, π i) → E) (x : ∀ i, π i) (y : π i) :
    integrateAway μ I f (Function.update x i y) = integrateAway μ I f x := by
  apply integrateAway_congr
  intro j hj
  have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
  exact Function.update_of_ne hne y x

/-- **Fubini's Theorem for Finitary Product Measures via `integrateAway`** (Section 7,
`haar.tex:1190-1195`): for `σ`-finite component measures `μ i`, disjoint finite sets of variables
`I` and `J`, and a function `f : (∀ i, π i) → E` whose slices over `I ∪ J` are Bochner
integrable, integrating away `I ∪ J` is equal to integrating away `J` followed by integrating away
`I`. -/
theorem integrateAway_union {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (π i)) [∀ i, SigmaFinite (μ i)]
    (f : (∀ i, π i) → E) (I J : Finset ι) (hIJ : Disjoint I J)
    (hf : ∀ x, Integrable (fun y : (i : ↥(I ∪ J)) → π i ↦ f (Function.updateFinset x (I ∪ J) y))
      (Measure.pi fun i : ↥(I ∪ J) ↦ μ i)) :
    integrateAway μ (I ∪ J) f = integrateAway μ I (integrateAway μ J f) := by
  ext x
  let e := MeasurableEquiv.piFinsetUnion π hIJ
  have hmp := measurePreserving_piFinsetUnion hIJ μ
  have hint : Integrable
      (fun y : ((i : I) → π i) × ((j : J) → π j) ↦ f (Function.updateFinset x (I ∪ J) (e y)))
      ((Measure.pi fun i : I ↦ μ i).prod (Measure.pi fun j : J ↦ μ j)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hf x)
  calc
    integrateAway μ (I ∪ J) f x
      = ∫ y : (i : ↥(I ∪ J)) → π i, f (Function.updateFinset x (I ∪ J) y)
          ∂Measure.pi fun i : ↥(I ∪ J) ↦ μ i := rfl
    _ = ∫ y : ((i : I) → π i) × ((j : J) → π j), f (Function.updateFinset x (I ∪ J) (e y))
          ∂(Measure.pi fun i : I ↦ μ i).prod (Measure.pi fun j : J ↦ μ j) := by
        rw [← hmp.integral_comp e.measurableEmbedding]
    _ = ∫ y : (i : I) → π i, ∫ z : (j : J) → π j,
          f (Function.updateFinset x (I ∪ J) (e (y, z)))
          ∂Measure.pi fun j : J ↦ μ j ∂Measure.pi fun i : I ↦ μ i :=
        integral_prod _ hint
    _ = integrateAway μ I (integrateAway μ J f) x := by
        simp_rw [integrateAway, e, Function.updateFinset_updateFinset hIJ]
        rfl

/-- Counterexample showing that the slice Bochner-integrability hypothesis `hf` in
`integrateAway_union` cannot be omitted from the abbreviated Section 7 display snippet
(`haar.tex:1193-1195`): on `Fin 2 → ℝ` with Lebesgue measure (`volume`), for `I = {0}` and
`J = {1}`, there exists a measurable function `f : (Fin 2 → ℝ) → ℝ` such that
`integrateAway (fun _ ↦ volume) (I ∪ J) f ≠`
`integrateAway (fun _ ↦ volume) I (integrateAway (fun _ ↦ volume) J f)`. -/
theorem integrateAway_union_counterexample_without_integrable :
    ∃ (f : (Fin 2 → ℝ) → ℝ),
      Measurable f ∧
      Disjoint ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) ∧
      integrateAway (fun _ : Fin 2 ↦ (volume : Measure ℝ)) ({0} ∪ {1}) f ≠
        integrateAway (fun _ : Fin 2 ↦ (volume : Measure ℝ)) {0}
          (integrateAway (fun _ : Fin 2 ↦ (volume : Measure ℝ)) {1} f) := by
  classical
  let μ : Fin 2 → Measure ℝ := fun _ ↦ volume
  let I : Finset (Fin 2) := {0}
  let J : Finset (Fin 2) := {1}
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦
    if x 0 ∈ Set.Icc (0 : ℝ) 1 then (if x 1 ∈ Set.Icc (0 : ℝ) 1 then 1 else 0)
    else if x 0 ∈ Set.Ioc (1 : ℝ) 2 then 1 else 0
  refine ⟨f, ?_, by decide, ?_⟩
  · refine Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply 0)) ?_ ?_
    · exact Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply 1))
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_Ioc.preimage (measurable_pi_apply 0))
        measurable_const measurable_const
  · intro h_eq
    have h0 := congrFun h_eq (0 : Fin 2 → ℝ)
    have h_not_int :
        ¬ Integrable (fun y : (i : ↥(I ∪ J)) → ℝ ↦
            f (Function.updateFinset (0 : Fin 2 → ℝ) (I ∪ J) y))
          (Measure.pi fun i : ↥(I ∪ J) ↦ μ i) := by
      intro hint
      let S : Set ((i : ↥(I ∪ J)) → ℝ) :=
        Set.pi Set.univ fun i : ↥(I ∪ J) ↦ if i.1 = 0 then Set.Ioc (1 : ℝ) 2 else Set.univ
      have hS_meas : MeasurableSet S := by
        refine MeasurableSet.univ_pi fun i ↦ ?_
        split_ifs <;> [exact measurableSet_Ioc; exact MeasurableSet.univ]
      have hS_vol : (Measure.pi fun i : ↥(I ∪ J) ↦ μ i) S = ⊤ := by
        rw [Measure.pi_pi]
        have h0_mem : (0 : Fin 2) ∈ I ∪ J := by simp [I]
        have h1_mem : (1 : Fin 2) ∈ I ∪ J := by simp [J]
        have h01 : (⟨0, h0_mem⟩ : ↥(I ∪ J)) ≠ ⟨1, h1_mem⟩ := by simp
        have h_univ : (Finset.univ : Finset ↥(I ∪ J)) = {⟨0, h0_mem⟩, ⟨1, h1_mem⟩} := by
          ext ⟨a, ha⟩
          fin_cases a <;> simp [Subtype.ext_iff]
        rw [h_univ, Finset.prod_pair h01]
        simp only [μ, ite_true, Fin.isValue, one_ne_zero, ite_false]
        have h_univ_top : (volume : Measure ℝ) Set.univ = ⊤ := by simp
        rw [h_univ_top, ENNReal.mul_top]
        simp [Real.volume_Ioc]
      have h_le :
          (Measure.pi fun i : ↥(I ∪ J) ↦ μ i) S ≤
            ∫⁻ y : (i : ↥(I ∪ J)) → ℝ,
              ‖f (Function.updateFinset (0 : Fin 2 → ℝ) (I ∪ J) y)‖ₑ
              ∂Measure.pi fun i : ↥(I ∪ J) ↦ μ i := by
        calc
          (Measure.pi fun i : ↥(I ∪ J) ↦ μ i) S
            = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂Measure.pi fun i : ↥(I ∪ J) ↦ μ i := by
              rw [setLIntegral_const, one_mul]
          _ ≤ ∫⁻ y in S, ‖f (Function.updateFinset (0 : Fin 2 → ℝ) (I ∪ J) y)‖ₑ
                ∂Measure.pi fun i : ↥(I ∪ J) ↦ μ i := by
              refine setLIntegral_mono' hS_meas fun y hy ↦ ?_
              have h0_mem : (0 : Fin 2) ∈ I ∪ J := by simp [I]
              have hy0 : y ⟨0, h0_mem⟩ ∈ Set.Ioc (1 : ℝ) 2 := by
                simpa [S] using hy ⟨0, h0_mem⟩ (Set.mem_univ _)
              have hnot : y ⟨0, h0_mem⟩ ∉ Set.Icc (0 : ℝ) 1 := by
                intro hcc
                linarith [hy0.1, hcc.2]
              have hupd0 : Function.updateFinset (0 : Fin 2 → ℝ) (I ∪ J) y 0 =
                  y ⟨0, h0_mem⟩ := by
                simp [Function.updateFinset_def, h0_mem]
              have hf1 : f (Function.updateFinset (0 : Fin 2 → ℝ) (I ∪ J) y) = 1 := by
                dsimp only [f]
                rw [hupd0]
                split_ifs
                rfl
              rw [hf1]
              simp
          _ ≤ ∫⁻ y, ‖f (Function.updateFinset (0 : Fin 2 → ℝ) (I ∪ J) y)‖ₑ
                ∂Measure.pi fun i : ↥(I ∪ J) ↦ μ i :=
              setLIntegral_le_lintegral S _
      rw [hS_vol, top_le_iff] at h_le
      exact hint.2.ne h_le
    have h_lhs : integrateAway μ (I ∪ J) f (0 : Fin 2 → ℝ) = 0 :=
      MeasureTheory.integral_undef h_not_int
    have h_inner : ∀ x : Fin 2 → ℝ,
        integrateAway μ J f x = if x 0 ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
      intro x
      let eJ := (MeasurableEquiv.piUnique fun _ : ({1} : Finset (Fin 2)) ↦ ℝ).symm
      have hmpJ : MeasurePreserving eJ volume (Measure.pi fun j : J ↦ μ j) :=
        (MeasureTheory.measurePreserving_piUnique fun j : ({1} : Finset (Fin 2)) ↦ μ j).symm
      rw [integrateAway_def, ← hmpJ.integral_comp eJ.measurableEmbedding]
      have h_upd : ∀ r : ℝ,
          Function.updateFinset x J (eJ r) = Function.update x 1 r := by
        intro r
        ext k
        fin_cases k
        · have h0not : (0 : Fin 2) ∉ J := by simp [J]
          simp [Function.updateFinset_def, h0not]
        · have h1mem : (1 : Fin 2) ∈ J := by simp [J]
          simp [Function.updateFinset_def, h1mem, eJ]
      simp_rw [h_upd]
      rcases Classical.em (x 0 ∈ Set.Icc (0 : ℝ) 1) with hx0 | hx0
      · have h_ind : (fun r : ℝ ↦ f (Function.update x 1 r)) =
            (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
          ext r
          rw [Set.indicator_apply]
          dsimp only [f]
          rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
          split_ifs <;> rfl
        have h_ite : (if x 0 ∈ Set.Icc (0 : ℝ) 1 then (1 : ℝ) else 0) = 1 := by
          split_ifs
          rfl
        rw [h_ite, h_ind, integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le zero_le_one]
        norm_num
      · have h_ite : (if x 0 ∈ Set.Icc (0 : ℝ) 1 then (1 : ℝ) else 0) = 0 := by
          split_ifs
          rfl
        rw [h_ite]
        rcases Classical.em (x 0 ∈ Set.Ioc (1 : ℝ) 2) with hx0' | hx0'
        · have h_const : (fun r : ℝ ↦ f (Function.update x 1 r)) = fun _ ↦ (1 : ℝ) := by
            ext r
            dsimp only [f]
            rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            split_ifs
            rfl
          rw [h_const, integral_const]
          simp [measureReal_def]
        · have h_zero : (fun r : ℝ ↦ f (Function.update x 1 r)) = fun _ ↦ (0 : ℝ) := by
            ext r
            dsimp only [f]
            rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            split_ifs
            rfl
          rw [h_zero, integral_zero]
    have h_rhs : integrateAway μ I (integrateAway μ J f) (0 : Fin 2 → ℝ) = 1 := by
      let eI := (MeasurableEquiv.piUnique fun _ : ({0} : Finset (Fin 2)) ↦ ℝ).symm
      have hmpI : MeasurePreserving eI volume (Measure.pi fun i : I ↦ μ i) :=
        (MeasureTheory.measurePreserving_piUnique fun i : ({0} : Finset (Fin 2)) ↦ μ i).symm
      rw [integrateAway_def, ← hmpI.integral_comp eI.measurableEmbedding]
      have h_fn :
          (fun r : ℝ ↦
            integrateAway μ J f (Function.updateFinset (0 : Fin 2 → ℝ) I (eI r))) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
        ext r
        rw [h_inner]
        have h0mem : (0 : Fin 2) ∈ I := by simp [I]
        have hupd0 : Function.updateFinset (0 : Fin 2 → ℝ) I (eI r) 0 = r := by
          simp [Function.updateFinset_def, h0mem, eI]
        rw [hupd0, Set.indicator_apply]
      rw [h_fn, integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le zero_le_one]
      norm_num
    rw [h_lhs, h_rhs] at h0
    norm_num at h0

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- The canonical positive compact subset `Set.univ` of the compact multiplicative Lie group
`Circle`. -/
def circlePositiveCompact : PositiveCompacts Circle :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Concrete intended-domain non-vacuity witness on the compact multiplicative Lie group `Circle`,
simultaneously verifying that `haarMeasure circlePositiveCompact` is left-invariant, regular,
`σ`-finite, normalized to `1` on `circlePositiveCompact`, strictly positive on nonempty open sets,
satisfies Halmos's integral transformation identity on `circlePositiveCompact`, and uniquely
characterizes all left-invariant regular Borel measures on `Circle`. -/
theorem circle_haarMeasure_witness :
    isLeftInvariant (fun A ↦ haarMeasure circlePositiveCompact A) ∧
      (haarMeasure circlePositiveCompact).IsMulLeftInvariant ∧
      (haarMeasure circlePositiveCompact).Regular ∧
      SigmaFinite (haarMeasure circlePositiveCompact) ∧
      haarMeasure circlePositiveCompact circlePositiveCompact = 1 ∧
      (∀ U : Set Circle, IsOpen U → U.Nonempty → 0 < haarMeasure circlePositiveCompact U) ∧
      (∀ (f : Circle → ℝ≥0∞), Measurable f →
        haarMeasure circlePositiveCompact circlePositiveCompact *
          ∫⁻ y, f y⁻¹ /
            haarMeasure circlePositiveCompact ((circlePositiveCompact : Set Circle) * {y})
            ∂haarMeasure circlePositiveCompact =
          ∫⁻ x, f x ∂haarMeasure circlePositiveCompact) ∧
      (∀ (ν : Measure Circle) [ν.IsMulLeftInvariant] [ν.Regular],
        ν = ν circlePositiveCompact • haarMeasure circlePositiveCompact) := by
  refine ⟨haarMeasure_isLeftInvariant circlePositiveCompact, inferInstance, inferInstance,
    inferInstance, haarMeasure_self circlePositiveCompact, ?_, ?_, ?_⟩
  · intro U hU hne
    have hne_zero : haarMeasure circlePositiveCompact ≠ 0 := by
      intro h0
      have h1 := haarMeasure_self circlePositiveCompact
      rw [h0] at h1
      simp at h1
    exact regular_leftInvariant_measure_pos_of_isOpen
      (haarMeasure circlePositiveCompact) hne_zero hU hne
  · intro f hf
    have hpos : 0 < haarMeasure circlePositiveCompact circlePositiveCompact := by
      rw [haarMeasure_self]
      exact zero_lt_one
    exact left_invariant_lintegral_div_measure
      (haarMeasure circlePositiveCompact) (haarMeasure circlePositiveCompact)
      circlePositiveCompact.isCompact hpos hf
  · intro ν _ _
    exact haar_unique_of_regular ν circlePositiveCompact

/-- Concrete non-abelian intended-domain witness on the symmetric group `Equiv.Perm (Fin 3)`
equipped with the discrete topology and Borel `σ`-algebra, verifying non-commutativity together
with existence of normalized left and right Haar measures, Halmos's integral transformation
identity, and Haar uniqueness. -/
theorem permFin3_nonabelian_haar_witness :
    (∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x) ∧
      let : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
      let : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
      let : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
      let : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
      let K₀ : PositiveCompacts (Equiv.Perm (Fin 3)) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
      (haarMeasure K₀).IsMulLeftInvariant ∧
        (haarMeasure K₀).Regular ∧
        haarMeasure K₀ K₀ = 1 ∧
        (invMeasure (haarMeasure K₀)).IsMulRightInvariant ∧
        (∀ (f : Equiv.Perm (Fin 3) → ℝ≥0∞), Measurable f →
          haarMeasure K₀ K₀ *
            ∫⁻ y, f y⁻¹ / haarMeasure K₀ ((K₀ : Set (Equiv.Perm (Fin 3))) * {y})
              ∂haarMeasure K₀ =
            ∫⁻ x, f x ∂haarMeasure K₀) ∧
        (∀ (ν : Measure (Equiv.Perm (Fin 3))) [ν.IsMulLeftInvariant] [ν.Regular],
          ν = ν K₀ • haarMeasure K₀) := by
  refine ⟨⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, by decide⟩, ?_⟩
  let : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
  let : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let K₀ : PositiveCompacts (Equiv.Perm (Fin 3)) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  refine ⟨inferInstance, inferInstance, haarMeasure_self K₀,
    (invMeasure_haarMeasure_isRightHaar K₀).2.2, ?_, ?_⟩
  · intro f hf
    have hpos : 0 < haarMeasure K₀ K₀ := by
      rw [haarMeasure_self]
      exact zero_lt_one
    exact left_invariant_lintegral_div_measure (haarMeasure K₀) (haarMeasure K₀)
      K₀.isCompact hpos hf
  · intro ν _ _
    exact haar_unique_of_regular ν K₀

end Papers.arxiv_2102_07636
