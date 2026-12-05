module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.OrderStatisticSort

/-!
# Rank-Space Product Uniform Measure, Fubini Coordinate Splitting, and Random Permutations

Probabilistic and measure-theoretic infrastructure for random-rank online algorithms on finite
bipartite graphs (`arXiv:2107.10777`), backed by
`PaperLib.Probability.Combinatorics.RandomPermutation.OrderStatisticSort`:

1. **Rank space and exponential prices**: defines the product uniform measure `rankMeasure A` on
   `A → ℝ` and exponential prices `rankPrice w j = Real.exp (w j - 1)`, with order/range lemmas.
2. **Almost-everywhere distinctness**: recalls coordinates lie in `(0, 1]` a.e. under
   `rankMeasure A`, and positive bid products `c i j * (1 - Real.exp (w j - 1))` are a.e. pairwise
   distinct jointly and coordinatewise.
3. **Single-coordinate Fubini splitting**: recalls `mergeRankCoord` and `splitRankCoordEquiv`,
   measure preservation onto `(TauCeti.Probability.uniformMeasure 0 1).prod (rankMeasure _)`, and
   `∫ x in 0..1, if x < t then e^(x-1) else 0`.
4. **Uniform random permutations**: defines `sortPerm` sorting `S` by `w : S → ℝ` (with linear-order
   tie-breaking `orderTie`) and proves
   `(rankMeasure S).map sortPerm = uniformOn (Set.univ : Set (Equiv.Perm S))`.

## Main declarations

- `rankMeasure`, `rankPrice`, `mergeRankCoord`, `splitRankCoordEquiv`.
- `ae_rankMeasure_mem_Ioc`, `ae_rankMeasure_pairwise_ne`,
  `ae_rankMeasure_pairwise_pos_mul_one_sub_exp_ne`, `ae_uniformMeasure_mul_one_sub_exp_ne`.
- `measurePreserving_splitRankCoord`, `integral_rankMeasure_split`,
  `integral_exp_sub_one_indicator_Iio`, `sortPerm`, `map_sortPerm_rankMeasure`,
  `integral_sortPerm_rankMeasure`, `orderTie`.

## Source correspondence

- `\label{sec.bipartite}`,
  `\label{fig.Revenue}` (`Online.tex`, lines 8, 70–73, 195–217): `rankMeasure`, `rankPrice`,
  `sortPerm`, `map_sortPerm_rankMeasure`, `integral_rankMeasure_split`,
  `integral_exp_sub_one_indicator_Iio`.
- `\label{alg.main}`, `\label{lem.star}` (`Single-Valued.tex`, lines 60–61, 106, 216–257) and
  `\label{alg.adwords}`, `\label{lem.B-star-gen}` (`Adwords.tex`, lines 88, 118–119, 175–218):
  `ae_rankMeasure_pairwise_pos_mul_one_sub_exp_ne`, `ae_uniformMeasure_mul_one_sub_exp_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

section RankAndPrice

variable {A : Type*}

/-- The uniform product probability measure on rank vectors `w : A → ℝ`, giving each index
`j : A` an independent `TauCeti.Probability.uniformMeasure 0 1` coordinate. -/
public abbrev rankMeasure (A : Type*) [Fintype A] : Measure (A → ℝ) :=
  ProbabilityTheory.uniformPiMeasure A

/-- Definitional unfolding of `rankMeasure`. -/
theorem rankMeasure_def (A : Type*) [Fintype A] :
    rankMeasure A = Measure.pi fun _ : A ↦ TauCeti.Probability.uniformMeasure 0 1 :=
  ProbabilityTheory.uniformPiMeasure_def A

/-- The exponential price `exp (w j - 1)` assigned to `j : A` under rank vector `w : A → ℝ`. -/
def rankPrice (w : A → ℝ) (j : A) : ℝ :=
  Real.exp (w j - 1)

/-- Definitional unfolding of `rankPrice`. -/
theorem rankPrice_def (w : A → ℝ) (j : A) :
    rankPrice w j = Real.exp (w j - 1) := by
  rfl

/-- Strict monotonicity equivalence for exponential prices. -/
@[simp, grind =]
theorem rankPrice_lt_iff (w : A → ℝ) (a b : A) :
    rankPrice w a < rankPrice w b ↔ w a < w b := by
  simp [rankPrice_def]

/-- Monotonicity equivalence for exponential prices. -/
@[simp, grind =]
theorem rankPrice_le_iff (w : A → ℝ) (a b : A) :
    rankPrice w a ≤ rankPrice w b ↔ w a ≤ w b := by
  simp [rankPrice_def]

/-- Injectivity equivalence for exponential prices. -/
@[simp, grind =]
theorem rankPrice_eq_iff (w : A → ℝ) (a b : A) :
    rankPrice w a = rankPrice w b ↔ w a = w b := by
  simp [rankPrice_def]

/-- Exponential prices are strictly positive everywhere. -/
theorem rankPrice_pos (w : A → ℝ) (j : A) : 0 < rankPrice w j :=
  Real.exp_pos _

/-- If `w j ≤ 1`, then `rankPrice w j ≤ 1`. -/
theorem rankPrice_le_one_of_le_one {w : A → ℝ} {j : A} (hw : w j ≤ 1) :
    rankPrice w j ≤ 1 := by
  rw [rankPrice_def, Real.exp_le_one_iff]
  linarith

/-- If `w j ∈ [0, 1]`, then `rankPrice w j ∈ [e⁻¹, 1]`. -/
theorem rankPrice_mem_Icc_of_mem_Icc {w : A → ℝ} {j : A} (hw : w j ∈ Set.Icc (0 : ℝ) 1) :
    rankPrice w j ∈ Set.Icc (Real.exp (-1)) 1 := by
  rw [rankPrice_def, Set.mem_Icc]
  exact ⟨Real.exp_le_exp.mpr (by linarith [hw.1]), Real.exp_le_one_iff.mpr (by linarith [hw.2])⟩

/-- If `w j ∈ (0, 1]`, then `1 - rankPrice w j ∈ [0, 1 - e⁻¹)`. -/
theorem one_sub_rankPrice_mem_Ico_of_mem_Ioc {w : A → ℝ} {j : A}
    (hw : w j ∈ Set.Ioc (0 : ℝ) 1) :
    1 - rankPrice w j ∈ Set.Ico 0 (1 - (Real.exp 1)⁻¹) := by
  rw [Set.mem_Ico, rankPrice_def]
  have h1 : Real.exp (w j - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw.2])
  have h2 : (Real.exp 1)⁻¹ < Real.exp (w j - 1) := by
    rw [← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (by linarith [hw.1])
  exact ⟨by linarith, by linarith⟩

/-- Measurability of `w ↦ rankPrice w j` on `A → ℝ`. -/
@[fun_prop]
theorem measurable_rankPrice (j : A) : Measurable (fun w : A → ℝ ↦ rankPrice w j) := by
  have : (fun w : A → ℝ ↦ rankPrice w j) = fun w ↦ Real.exp (w j - 1) := rfl
  rw [this]
  exact ((measurable_pi_apply j).sub measurable_const).exp

end RankAndPrice

section CoordinateSplitting

variable {A : Type*}

/-- Combines a coordinate value `x : ℝ` at index `j : A` with values `wRest` on `{k : A // k ≠ j}`
to form a full rank vector `A → ℝ`. -/
public abbrev mergeRankCoord [DecidableEq A] (j : A) (x : ℝ)
    (wRest : {k : A // k ≠ j} → ℝ) : A → ℝ :=
  ProbabilityTheory.mergeCoord j x wRest

/-- Definitional unfolding of `mergeRankCoord`. -/
theorem mergeRankCoord_def [DecidableEq A] (j : A) (x : ℝ) (wRest : {k : A // k ≠ j} → ℝ) :
    mergeRankCoord j x wRest = fun k ↦ if h : k = j then x else wRest ⟨k, h⟩ :=
  ProbabilityTheory.mergeCoord_def j x wRest

/-- Evaluating `mergeRankCoord j x wRest` at `j` yields `x`. -/
theorem mergeRankCoord_self [DecidableEq A] (j : A) (x : ℝ) (wRest : {k : A // k ≠ j} → ℝ) :
    mergeRankCoord j x wRest j = x :=
  ProbabilityTheory.mergeCoord_self j x wRest

/-- Evaluating `mergeRankCoord j x wRest` at `k ≠ j` yields `wRest ⟨k, h⟩`. -/
theorem mergeRankCoord_of_ne [DecidableEq A] {j k : A} (h : k ≠ j) (x : ℝ)
    (wRest : {m : A // m ≠ j} → ℝ) :
    mergeRankCoord j x wRest k = wRest ⟨k, h⟩ :=
  ProbabilityTheory.mergeCoord_of_ne h x wRest

/-- Evaluating `mergeRankCoord j x wRest` at `k : {m : A // m ≠ j}` recovers `wRest k`. -/
theorem mergeRankCoord_subtype [DecidableEq A] (j : A) (x : ℝ) (wRest : {m : A // m ≠ j} → ℝ)
    (k : {m : A // m ≠ j}) :
    mergeRankCoord j x wRest k.1 = wRest k :=
  ProbabilityTheory.mergeCoord_subtype j x wRest k

/-- Measurability of `mergeRankCoord j` on `ℝ × ({k : A // k ≠ j} → ℝ)`. -/
theorem measurable_mergeRankCoord [DecidableEq A] (j : A) :
    Measurable (fun p : ℝ × ({k : A // k ≠ j} → ℝ) ↦ mergeRankCoord j p.1 p.2) :=
  ProbabilityTheory.measurable_mergeCoord j

/-- Splitting `A → ℝ` into coordinate `j` and the remaining coordinates `{k : A // k ≠ j}` as a
`MeasurableEquiv`. -/
public abbrev splitRankCoordEquiv [DecidableEq A] (j : A) :
    (A → ℝ) ≃ᵐ ℝ × ({k : A // k ≠ j} → ℝ) :=
  ProbabilityTheory.splitCoordEquiv j

/-- Evaluation of `splitRankCoordEquiv`. -/
theorem splitRankCoordEquiv_apply [DecidableEq A] (j : A) (w : A → ℝ) :
    splitRankCoordEquiv j w = (w j, fun k : {k : A // k ≠ j} ↦ w k.1) :=
  ProbabilityTheory.splitCoordEquiv_apply j w

/-- Inverse evaluation of `splitRankCoordEquiv`. -/
theorem splitRankCoordEquiv_symm_apply [DecidableEq A] (j : A) (x : ℝ)
    (wRest : {k : A // k ≠ j} → ℝ) :
    (splitRankCoordEquiv j).symm (x, wRest) = mergeRankCoord j x wRest :=
  ProbabilityTheory.splitCoordEquiv_symm_apply j x wRest

section FintypeSplit

variable [Fintype A]

/-- Splitting `rankMeasure A` at `j : A` preserves measure into
`(TauCeti.Probability.uniformMeasure 0 1).prod (rankMeasure {k : A // k ≠ j})`. -/
theorem measurePreserving_splitRankCoord [DecidableEq A] (j : A) :
    MeasurePreserving (splitRankCoordEquiv j) (rankMeasure A)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (rankMeasure {k : A // k ≠ j})) :=
  ProbabilityTheory.measurePreserving_splitCoord j

/-- The inverse map `(x, wRest) ↦ mergeRankCoord j x wRest` is measure-preserving from the product
measure to `rankMeasure A`. -/
theorem measurePreserving_mergeRankCoord [DecidableEq A] (j : A) :
    MeasurePreserving (fun p : ℝ × ({k : A // k ≠ j} → ℝ) ↦ mergeRankCoord j p.1 p.2)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (rankMeasure {k : A // k ≠ j}))
      (rankMeasure A) :=
  ProbabilityTheory.measurePreserving_mergeCoord j

/-- Every coordinate of `rankMeasure A` lies in `(0, 1]` almost surely. -/
theorem ae_rankMeasure_mem_Ioc :
    ∀ᵐ w ∂rankMeasure A, ∀ j : A, w j ∈ Set.Ioc (0 : ℝ) 1 :=
  ProbabilityTheory.ae_uniformPi_mem_Ioc

/-- A bounded measurable real function on `rankMeasure A` is integrable. -/
theorem integrable_rankMeasure_of_bound {f : (A → ℝ) → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ w, ‖f w‖ ≤ C) :
    Integrable f (rankMeasure A) :=
  ProbabilityTheory.integrable_uniformPi_of_bound hf C hC

/-- A measurable real function bounded almost surely on `rankMeasure A` is integrable. -/
theorem integrable_rankMeasure_of_ae_bound {f : (A → ℝ) → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ᵐ w ∂rankMeasure A, ‖f w‖ ≤ C) :
    Integrable f (rankMeasure A) :=
  ProbabilityTheory.integrable_uniformPi_of_ae_bound hf C hC

/-- Single-coordinate Fubini formula for expectations over `rankMeasure A`: splitting out
coordinate `j : A` integrates first over `x ∈ [0, 1]` and then over `wRest` under
`rankMeasure {k : A // k ≠ j}`. -/
theorem integral_rankMeasure_split [DecidableEq A] (j : A) {f : (A → ℝ) → ℝ}
    (hf : Integrable f (rankMeasure A)) :
    ∫ w, f w ∂rankMeasure A =
      ∫ wRest, (∫ x in (0 : ℝ)..1, f (mergeRankCoord j x wRest))
        ∂rankMeasure {k : A // k ≠ j} :=
  ProbabilityTheory.integral_uniformPi_split j hf

end FintypeSplit

/-- Evaluates the truncated exponential integral `∫ x in 0..1, if x < t then e^(x-1) else 0`
for `t ∈ [0, 1]`. -/
theorem integral_exp_sub_one_indicator_Iio {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, (if x < t then Real.exp (x - 1) else 0) =
      Real.exp (t - 1) - (Real.exp 1)⁻¹ :=
  ProbabilityTheory.integral_exp_sub_one_indicator_Iio ht

end CoordinateSplitting

section AlmostEverywhereDistinct

variable {A : Type*}

/-- Given fixed coordinates `wRest : {k : A // k ≠ j} → ℝ` and strictly positive coefficients
`c : Q → A → ℝ`, for `uniformMeasure 0 1`-almost every `x : ℝ`, coordinate `j` has effective bid
distinct from every `k ≠ j` at every query `i : Q`. -/
theorem ae_uniformMeasure_mul_one_sub_exp_ne {Q : Type*} [Finite Q] [Finite A]
    (j : A) (c : Q → A → ℝ) (hc : ∀ i k, 0 < c i k) (wRest : {k : A // k ≠ j} → ℝ) :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1,
      ∀ i : Q, ∀ k : {k : A // k ≠ j},
        c i j * (1 - Real.exp (x - 1)) ≠ c i k.1 * (1 - Real.exp (wRest k - 1)) :=
  ProbabilityTheory.ae_uniformMeasure_mul_one_sub_exp_ne j c hc wRest

/-- Under `rankMeasure A`, for any positive coefficients `c : Q → A → ℝ` on finite types `Q, A`,
effective bids `c i j * (1 - rankPrice w j)` are almost surely pairwise distinct at every
query `i`. -/
theorem ae_rankMeasure_pairwise_pos_mul_one_sub_exp_ne {Q : Type*} [Finite Q] [Fintype A]
    (c : Q → A → ℝ) (hc : ∀ i j, 0 < c i j) :
    ∀ᵐ w ∂rankMeasure A,
      ∀ i : Q, Pairwise fun j k : A ↦
        c i j * (1 - rankPrice w j) ≠ c i k * (1 - rankPrice w k) := by
  simp_rw [rankPrice_def]
  exact ProbabilityTheory.ae_uniformPi_pairwise_pos_mul_one_sub_exp_ne c hc

/-- Almost everywhere under `rankMeasure A`, all coordinates `w j` are pairwise distinct. -/
theorem ae_rankMeasure_pairwise_ne [Fintype A] :
    ∀ᵐ w ∂rankMeasure A, Pairwise fun j k : A ↦ w j ≠ w k :=
  ProbabilityTheory.ae_uniformPi_pairwise_ne

/-- Almost everywhere under `rankMeasure A`, `w : A → ℝ` is injective. -/
theorem ae_rankMeasure_injective [Fintype A] :
    ∀ᵐ w ∂rankMeasure A, Function.Injective w :=
  ProbabilityTheory.ae_uniformPi_injective

end AlmostEverywhereDistinct

section UniformPermEquivalence

/-- Canonical order isomorphism from `Fin (Fintype.card S)` to `S`. -/
def finOrderIsoUniv (S : Type*) [Fintype S] [LinearOrder S] :
    Fin (Fintype.card S) ≃o S :=
  (Finset.univ.orderIsoOfFin Finset.card_univ).trans
    { toEquiv := Equiv.subtypeUnivEquiv Finset.mem_univ
      map_rel_iff' := Iff.rfl }

/-- Two permutations of a finite linear order with the same strict order relation are equal. -/
private lemma perm_eq_of_lt_iff {S : Type*} [Finite S] [LinearOrder S] {α β : Equiv.Perm S}
    (hord : ∀ a b : S, α a < α b ↔ β a < β b) :
    α = β := by
  let _ := Fintype.ofFinite S
  have hcnt : ∀ (p : Equiv.Perm S) (a : S),
      (Finset.univ.filter fun b : S ↦ p b < p a).card =
        (Finset.univ.filter fun y : S ↦ y < p a).card := by
    intro p a
    rw [← Finset.card_image_of_injective (Finset.univ.filter fun b : S ↦ p b < p a) p.injective]
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb, hby⟩ ↦ hby ▸ hb,
      fun hy ↦ ⟨p.symm y, (p.apply_symm_apply y).symm ▸ hy, p.apply_symm_apply y⟩⟩
  have hlt_cnt : StrictMono fun x : S ↦ (Finset.univ.filter fun y : S ↦ y < x).card := by
    intro x₁ x₂ hx
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.trans hx
    · exact ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx⟩,
        fun h ↦ lt_irrefl x₁ (Finset.mem_filter.mp h).2⟩
  ext a
  apply hlt_cnt.injective
  dsimp only
  rw [← hcnt α a, ← hcnt β a]
  exact congrArg Finset.card
    (Finset.ext fun b ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hord b a)

variable {S : Type*} [Fintype S] [LinearOrder S]

/-- Canonical sorting permutation of `S` associated with a rank vector `w : S → ℝ`:
when `w` has distinct entries, `(sortPerm w) j < (sortPerm w) k ↔ w j < w k`. -/
def sortPerm (w : S → ℝ) : Equiv.Perm S :=
  let e := finOrderIsoUniv S
  (e.toEquiv.symm.trans (Tuple.sort fun i ↦ w (e i)).symm).trans e.toEquiv

/-- Definitional unfolding of `sortPerm`. -/
theorem sortPerm_def (w : S → ℝ) :
    sortPerm w =
      let e := finOrderIsoUniv S
      (e.toEquiv.symm.trans (Tuple.sort fun i ↦ w (e i)).symm).trans e.toEquiv := by
  rfl

/-- `sortPerm w` orders `S` by increasing `w` with linear-order tie-breaking. -/
theorem sortPerm_lt_iff (w : S → ℝ) (j k : S) :
    sortPerm w j < sortPerm w k ↔ w j < w k ∨ (w j = w k ∧ j < k) := by
  let e := finOrderIsoUniv S
  let σ := Tuple.sort (fun i ↦ w (e i))
  let x := σ.symm (e.symm j)
  let y := σ.symm (e.symm k)
  have hj : j = e (σ x) := by simp [x]
  have hk : k = e (σ y) := by simp [y]
  have hsort := (Tuple.eq_sort_iff (f := fun i ↦ w (e i)) (σ := σ)).mp rfl
  have hLHS : sortPerm w j < sortPerm w k ↔ x < y := by
    rw [sortPerm_def]
    change e (σ.symm (e.symm j)) < e (σ.symm (e.symm k)) ↔ x < y
    exact e.strictMono.lt_iff_lt
  have hJK : j < k ↔ σ x < σ y := by
    rw [hj, hk]
    exact e.strictMono.lt_iff_lt
  rw [hLHS, hJK, congrArg w hj, congrArg w hk]
  constructor
  · intro hxy
    rcases lt_or_eq_of_le (hsort.1 hxy.le) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne (hsort.2 hxy.le heq) fun hσ ↦ hxy.ne (σ.injective hσ)⟩
  · rintro (hlt | ⟨heq, hσlt⟩)
    · exact lt_of_not_ge fun hle ↦ (hsort.1 hle).not_gt hlt
    · exact lt_of_not_ge fun hle ↦ (hsort.2 hle heq.symm).not_gt hσlt

/-- Non-strict comparison under `sortPerm w` for arbitrary `w : S → ℝ`. -/
theorem sortPerm_le_iff (w : S → ℝ) (j k : S) :
    sortPerm w j ≤ sortPerm w k ↔ w j < w k ∨ (w j = w k ∧ j ≤ k) := by
  rw [le_iff_lt_or_eq, sortPerm_lt_iff]
  constructor
  · rintro ((hlt | ⟨heq, hlt'⟩) | heqp)
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hlt'.le⟩
    · have hjk := (sortPerm w).injective heqp
      subst hjk
      exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (hlt | ⟨heq, hle⟩)
    · exact Or.inl (Or.inl hlt)
    · rcases lt_or_eq_of_le hle with hlt' | rfl
      · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
      · exact Or.inr rfl

/-- Applying `sortPerm w` preserves strict inequalities from an injective rank vector `w`. -/
theorem sortPerm_lt_iff_of_injective {w : S → ℝ} (hw : Function.Injective w) (j k : S) :
    sortPerm w j < sortPerm w k ↔ w j < w k := by
  rw [sortPerm_lt_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ absurd (hw heq) hlt.ne, Or.inl⟩

/-- On injective vectors `w : S → ℝ`, `sortPerm w` agrees with `Equiv.Perm.orderSortPerm w` up to
left multiplication by the canonical order-vs-`Fintype.equivFin` permutation. -/
private lemma sortPerm_eq_mul_orderSortPerm {w : S → ℝ} (hw : Function.Injective w) :
    sortPerm w =
      ((Fintype.equivFin S).trans (finOrderIsoUniv S).toEquiv) * Equiv.Perm.orderSortPerm w := by
  let σ : Equiv.Perm S := (Fintype.equivFin S).trans (finOrderIsoUniv S).toEquiv
  refine perm_eq_of_lt_iff fun a b ↦ ?_
  rw [sortPerm_lt_iff_of_injective hw a b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  change w a < w b ↔
    finOrderIsoUniv S (Fintype.equivFin S (Equiv.Perm.orderSortPerm w a)) <
      finOrderIsoUniv S (Fintype.equivFin S (Equiv.Perm.orderSortPerm w b))
  rw [(finOrderIsoUniv S).strictMono.lt_iff_lt, Fin.lt_def,
    Equiv.Perm.orderSortPerm_lt_iff_of_injective hw a b]

/-- `sortPerm` is measurable as a function from `S → ℝ` to `Equiv.Perm S` when `Equiv.Perm S`
carries any measurable space. -/
theorem measurable_sortPerm (mPerm : MeasurableSpace (Equiv.Perm S)) :
    @Measurable (S → ℝ) (Equiv.Perm S) _ mPerm (sortPerm : (S → ℝ) → Equiv.Perm S) := by
  let _ := mPerm
  refine measurable_to_countable' fun σ ↦ ?_
  let e := finOrderIsoUniv S
  let τ : Equiv.Perm (Fin (Fintype.card S)) :=
    (e.toEquiv.trans σ.symm).trans e.toEquiv.symm
  have hpre : sortPerm ⁻¹' {σ} =
      {w : S → ℝ | Tuple.sort (fun i ↦ w (e i)) = τ} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, sortPerm_def]
    constructor <;> intro h
    · refine Equiv.ext fun i ↦ ?_
      have hsym := congrArg (fun g : Equiv.Perm S ↦ g.symm (e i)) h
      have h1 : e ((Tuple.sort fun k ↦ w (e k)) i) = σ.symm (e i) := by
        simpa [e] using hsym
      refine e.injective ?_
      change e ((Tuple.sort fun k ↦ w (e k)) i) = e (e.symm (σ.symm (e i)))
      rw [e.apply_symm_apply]
      exact h1
    · have hsymm : (Tuple.sort fun i ↦ w (e i)).symm = τ.symm := congrArg Equiv.symm h
      rw [hsymm]
      ext s
      simp [e, τ]
  rw [hpre]
  have hchar : {w : S → ℝ | Tuple.sort (fun i ↦ w (e i)) = τ} =
      {w : S → ℝ | Monotone (fun i ↦ w (e (τ i))) ∧
        ∀ i j : Fin (Fintype.card S), i ≤ j → w (e (τ i)) = w (e (τ j)) → τ i ≤ τ j} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, eq_comm]
    exact Tuple.eq_sort_iff (f := fun i ↦ w (e i)) (σ := τ)
  rw [hchar]
  have hm : {w : S → ℝ | Monotone fun i ↦ w (e (τ i))} =
      ⋂ i : Fin (Fintype.card S), ⋂ j : Fin (Fintype.card S),
        if i ≤ j then {w : S → ℝ | w (e (τ i)) ≤ w (e (τ j))} else Set.univ := by
    ext w
    simp [Monotone]
  have hs : {w : S → ℝ | ∀ i j : Fin (Fintype.card S),
      i ≤ j → w (e (τ i)) = w (e (τ j)) → τ i ≤ τ j} =
      ⋂ i : Fin (Fintype.card S), ⋂ j : Fin (Fintype.card S),
        if i ≤ j ∧ ¬ τ i ≤ τ j then
          {w : S → ℝ | w (e (τ i)) ≠ w (e (τ j))}
        else Set.univ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i j
      split_ifs with hij
      · intro heq
        exact hij.2 (h i j hij.1 heq)
      · exact Set.mem_univ _
    · intro h i j hij heq
      by_contra hnot
      have hcontra := h i j
      have hcontra' : w (e (τ i)) ≠ w (e (τ j)) := by
        simpa [hij, hnot] using hcontra
      exact hcontra' heq
  have hsplit : {w : S → ℝ | Monotone (fun i ↦ w (e (τ i))) ∧
        ∀ i j : Fin (Fintype.card S), i ≤ j → w (e (τ i)) = w (e (τ j)) → τ i ≤ τ j} =
      {w : S → ℝ | Monotone fun i ↦ w (e (τ i))} ∩
        {w : S → ℝ | ∀ i j : Fin (Fintype.card S),
          i ≤ j → w (e (τ i)) = w (e (τ j)) → τ i ≤ τ j} := rfl
  rw [hsplit, hm, hs]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.univ
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact (measurableSet_eq_fun (measurable_pi_apply (e (τ i)))
        (measurable_pi_apply (e (τ j)))).compl
    · exact MeasurableSet.univ

/-- **Equivalence between i.i.d. continuous uniform ranks and uniform permutations**:
pushing `rankMeasure S` forward along `sortPerm` yields
`uniformOn (Set.univ : Set (Equiv.Perm S))`. -/
theorem map_sortPerm_rankMeasure (mPerm : MeasurableSpace (Equiv.Perm S))
    [hm : @MeasurableSingletonClass (Equiv.Perm S) mPerm] :
    @Measure.map (S → ℝ) (Equiv.Perm S) _ mPerm sortPerm (rankMeasure S) =
      @uniformOn (Equiv.Perm S) mPerm Set.univ := by
  let _ := mPerm
  let σ : Equiv.Perm S := (Fintype.equivFin S).trans (finOrderIsoUniv S).toEquiv
  have horder_meas : Measurable (Equiv.Perm.orderSortPerm : (S → ℝ) → Equiv.Perm S) :=
    Equiv.Perm.measurable_orderSortPerm mPerm
  have hae : (fun w : S → ℝ ↦ sortPerm w) =ᵐ[rankMeasure S]
      fun w : S → ℝ ↦ σ * Equiv.Perm.orderSortPerm w := by
    filter_upwards [ae_rankMeasure_injective] with w hw
    exact sortPerm_eq_mul_orderSortPerm hw
  calc
    @Measure.map (S → ℝ) (Equiv.Perm S) _ mPerm sortPerm (rankMeasure S)
        = (rankMeasure S).map (fun w : S → ℝ ↦ σ * Equiv.Perm.orderSortPerm w) :=
          Measure.map_congr hae
    _ = ((rankMeasure S).map Equiv.Perm.orderSortPerm).map (σ * ·) :=
          (Measure.map_map (measurable_of_countable _) horder_meas).symm
    _ = (uniformOn (Set.univ : Set (Equiv.Perm S))).map (σ * ·) := by
          rw [show rankMeasure S = ProbabilityTheory.uniformPiMeasure S from rfl,
            Equiv.Perm.map_orderSortPerm_uniformPiMeasure_eq_uniformOn mPerm]
    _ = uniformOn (Set.univ : Set (Equiv.Perm S)) := by
          rw [← @Equiv.Perm.uniformMeasure_def S mPerm,
            @Equiv.Perm.map_mulLeft_uniformMeasure S mPerm hm σ]

/-- Expectation of any real observable of `sortPerm w` under `rankMeasure S` equals its
expectation under `uniformOn (Set.univ : Set (Equiv.Perm S))`. -/
theorem integral_sortPerm_rankMeasure (mPerm : MeasurableSpace (Equiv.Perm S))
    [hm : @MeasurableSingletonClass (Equiv.Perm S) mPerm] (f : Equiv.Perm S → ℝ) :
    ∫ w, f (sortPerm w) ∂rankMeasure S =
      @MeasureTheory.integral (Equiv.Perm S) ℝ _ _ _
        (@uniformOn (Equiv.Perm S) mPerm Set.univ) f := by
  let _ := mPerm
  have hint : Integrable f (@uniformOn (Equiv.Perm S) mPerm Set.univ) := by
    rw [← @Equiv.Perm.uniformMeasure_def S mPerm]
    exact @Equiv.Perm.integrable_uniformMeasure S ℝ _ mPerm hm _ f
  have hmap := map_sortPerm_rankMeasure (S := S) mPerm
  have hint' : Integrable f (@Measure.map (S → ℝ) (Equiv.Perm S) _ mPerm sortPerm
      (rankMeasure S)) := by
    rwa [hmap]
  rw [← hmap, integral_map (measurable_sortPerm mPerm).aemeasurable hint'.aestronglyMeasurable]

end UniformPermEquivalence

section OrderTie

variable (S : Type*) [Fintype S] [LinearOrder S]

/-- Order-induced numeric index on a linearly ordered finite type `S`. -/
def orderTie (j : S) : ℕ :=
  ((finOrderIsoUniv S).symm j).val

/-- Definitional unfolding of `orderTie`. -/
theorem orderTie_def (j : S) :
    orderTie S j = ((finOrderIsoUniv S).symm j).val := by
  rfl

/-- Strict monotonicity equivalence for `orderTie`. -/
@[simp, grind =]
theorem orderTie_lt_iff {a b : S} : orderTie S a < orderTie S b ↔ a < b := by
  rw [orderTie_def, orderTie_def]
  exact (finOrderIsoUniv S).symm.strictMono.lt_iff_lt

/-- Monotonicity equivalence for `orderTie`. -/
@[simp, grind =]
theorem orderTie_le_iff {a b : S} : orderTie S a ≤ orderTie S b ↔ a ≤ b := by
  rw [orderTie_def, orderTie_def]
  exact (finOrderIsoUniv S).symm.le_iff_le

/-- `orderTie S` is injective. -/
theorem orderTie_injective : Function.Injective (orderTie S) :=
  fun _ _ h ↦ (finOrderIsoUniv S).symm.injective (Fin.ext h)

end OrderTie

end Papers.arxiv_2107_10777
