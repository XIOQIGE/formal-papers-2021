module

/- Source paper attribution (adapted work):
   Adapted from: Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Logic.ManyValued.UnitCopula
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2102_00064.Chains

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Special Cases of the Choquet–Sugeno-Like Operator

This module formalizes the symmetric-capacity quotient characterization from Section 2 and the
special-case constructions, integral bridges, and counterexamples in Section 3 (Examples 3.1(c),
3.4, 3.5, and 3.6, together with the measure-domain congruence remark after Definition 3.2) of
Boczek, Hutník, and Kaluszka, *Choquet-Sugeno-like operator based on relation and conditional
aggregation operators* (`arXiv:2102.00064v1`). All results are proved under standard Lean axioms.

## Main declarations

- `MonotoneMeasure.normalize`, `isSymmetric_and_isCapacity_iff_exists_div`: characterization of
  symmetric capacities as ratios $\mu(D) = \nu(D) / \nu(X)$ for symmetric monotone measures $\nu$
  with $\nu(X) > 0$.
- `decompChain_fin_two_eq`: explicit enumeration of $\mathcal{H}_{\text{chain}}$ on `Fin 2`.
- `choquetSugenoTerm_congr_measures`, `choquetSugenoOp_congr_measures`: dependence of
  `choquetSugenoOp` solely on $\mu$ and $\widehat{\mu}$ restricted to
  $\bigcup_{\mathcal{D} \in \mathcal{H}} \mathcal{D}$.
- `upperSugenoGenOp`, `upperSugenoOp`, `sugenoIntegral`, `shilkretIntegral`, `extendUnitOp`:
  upper Sugeno-like operators, bridges to `IsConjunctor` ($q$-integral) and `IsSemiCopula`
  (seminormed fuzzy integral) on `unitInterval`, the repaired $t$-level-set representation
  `upperSugenoOp_eq_sSup_levelSet` with counterexample `ex33_levelSet_ne`, and the finite-space
  order-statistic maximum `upperSugenoOp_eq_sup'_sorted`.
- `choquetSugenoOp_diagonal_infFamily_eq`, `genLebesgueOp`, `intervalPartDecomp`,
  `stieltjesIntervalMeasure`, `choquetSugenoOp_intervalPartDecomp_stieltjes_eq`, `decompUniv`,
  `choquetSugenoOp_decompUniv_mul_eq`: diagonal summation over $\mathscr{A}^{\inf}$, generalized
  Lebesgue integral on $\mathcal{H}_{\text{part}}$, lower Darboux–Stieltjes integral on $(a, b]$,
  and min-max integral on $\{\{X\}\}$.
- `fDecompIntegral`, `panIntegral`, `choquetSugenoOp_decompPart_eq_fDecompIntegral`,
  `ex35_fDecompIntegral_lt_choquetSugenoOp`: the $\mathrm{F}$-decomposition integral, coincidence
  with `choquetSugenoOp` on $\mathcal{H}_{\text{part}}$, Pan-integral specialization, and strict
  separation counterexample on `Fin 3` when $\mathcal{H} \neq \mathcal{H}_{\text{part}}$.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- Section 2 (`lines 239--240`): `MonotoneMeasure.normalize`,
  `isSymmetric_and_isCapacity_iff_exists_div`.
- `\label{ex:3.1}`(c) (`lines 292--294`): `decompChain_fin_two_eq`.
- Remark after `\label{def:choqsug}` (`lines 315--317`): `choquetSugenoTerm_congr_measures`,
  `choquetSugenoOp_congr_measures`.
- `\label{ex:3.3}` (Example 3.4), `\label{n:sug0}`--`\label{n:sug3}` (`lines 322--347`):
  `upperSugenoGenOp`, `choquetSugenoOp_decompSingleton_eq_upperSugenoGenOp`, `upperSugenoOp`,
  `upperSugenoGenOp_infFamily_eq_upperSugenoOp`, `extendUnitOp`,
  `upperSugenoOp_extendUnitOp_mem_Icc`, `upperSugenoOp_extendUnitOp_const_of_isSemiCopula`,
  `sugenoIntegral`, `shilkretIntegral`, `upperSugenoOp_extendUnitOp_godel_eq_sugenoIntegral`,
  `upperSugenoOp_extendUnitOp_product_eq_shilkretIntegral`, `upperSugenoOp_eq_sSup_levelSet`,
  `ex33_levelSet_ne`, `upperSugenoOp_eq_sup'_sorted`.
- `\label{ex:3.4}` (Example 3.5), `\label{n:leb1}`--`\label{n:leb2}` (`lines 350--374`):
  `choquetSugenoOp_diagonal_infFamily_eq`, `genLebesgueOp`,
  `choquetSugenoOp_decompPart_eq_genLebesgueOp`, `subIoc`, `IsIntervalMesh`, `intervalPartDecomp`,
  `intervalPartDecomp_subset_decompPart`, `stieltjesIntervalMeasure`,
  `stieltjesIntervalMeasure_of_nonempty`, `stieltjesIntervalMeasure_Ioc`,
  `darbouxStieltjes_bddAbove`, `choquetSugenoOp_intervalPartDecomp_stieltjes_eq`, `decompUniv`,
  `choquetSugenoOp_decompUniv_mul_eq`.
- `\label{ex:3.5}` (Example 3.6), `\label{n:pan1}`--`\label{n:pan2}` (`lines 378--400`):
  `fDecompIntegralSet`, `fDecompIntegral`, `panIntegral`, `fDecompIntegral_bddAbove_of_finite`,
  `choquetSugenoOp_decompPart_eq_fDecompIntegral_of_bddAbove`,
  `choquetSugenoOp_decompPart_eq_fDecompIntegral`,
  `choquetSugenoOp_decompPart_mul_eq_panIntegral`, `ex35Set1`, `ex35Set2`, `ex35Set3`,
  `ex35Decomp`, `ex35Measure`, `ex35Measure_of_nonempty`, `ex35Fun`, `ex35Decomp_ne_decompPart`,
  `ex35_choquetSugenoOp_eq`, `ex35_fDecompIntegral_eq`,
  `ex35_fDecompIntegral_lt_choquetSugenoOp`.

## Formalization notes

In Example 3.4 (`\label{ex:3.3}`, `\eqref{n:sug2}` = Equation `(8)`, `lines 334--338` of
`arXiv:2102.00064v1`), the $t$-level-set
representation $\sup_{D \in \Sigma_0} \mathrm{F}(\inf_{x \in D} f(x), \mu(D)) =
\sup_{t \ge 0} \mathrm{F}(t, \mu(\{f \ge t\}))$ is stated assuming only that $\mathrm{F} :
[0, \infty)^2 \to [0, \infty)$ is nondecreasing. Without $\mathrm{F}(t, 0) = 0$ for $t > 0$,
empty level sets $\{f \ge t\} = \emptyset$ for $t > \sup_X f$ contribute $\mathrm{F}(t, 0)$ to
the right-hand side: `ex33_levelSet_ne` exhibits bounded nondecreasing $\mathrm{F}(x, z) =
\min(x, 1)$ on `Fin 2` with uniform capacity $\mu$ and $f = 0$, where both supremum sets are
nonempty and bounded above, yet the left-hand side is $0$ and the right-hand side is $1$.
Theorem `upperSugenoOp_eq_sSup_levelSet` proves the sharp repaired identity under
$\mathrm{F}(t, 0) = 0$ for all $t > 0$.
-/

public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Symmetric capacity quotient characterization -/

/-- Normalization $\mu(D) = \nu(D) / \nu(X)$ of a monotone measure $\nu$ by its total mass. -/
noncomputable def MonotoneMeasure.normalize {X : Type*} [MeasurableSpace X]
    (ν : MonotoneMeasure X) : MonotoneMeasure X where
  toFun D := ν D / ν Set.univ
  map_empty' := by simp
  nonneg' _ hD := div_nonneg (ν.nonneg hD) (ν.nonneg MeasurableSet.univ)
  mono' _ _ hC hD hCD :=
    div_le_div_of_nonneg_right (ν.mono hC hD hCD) (ν.nonneg MeasurableSet.univ)

/-- Evaluation of `MonotoneMeasure.normalize`. -/
@[simp, grind =]
theorem MonotoneMeasure.normalize_apply {X : Type*} [MeasurableSpace X]
    (ν : MonotoneMeasure X) (D : Set X) :
    ν.normalize D = ν D / ν Set.univ := by rfl

/-- Normalizing a monotone measure with strictly positive total mass produces a capacity. -/
theorem MonotoneMeasure.isCapacity_normalize {X : Type*} [MeasurableSpace X]
    {ν : MonotoneMeasure X} (hpos : 0 < ν Set.univ) :
    ν.normalize.IsCapacity := by
  rw [MonotoneMeasure.isCapacity_iff, MonotoneMeasure.normalize_apply]
  exact div_self hpos.ne'

/-- Normalizing a symmetric monotone measure preserves symmetry. -/
theorem MonotoneMeasure.isSymmetric_normalize {X : Type*} [MeasurableSpace X]
    {ν : MonotoneMeasure X} (hsym : ν.IsSymmetric) :
    ν.normalize.IsSymmetric := fun _ _ hcard ↦ by
  simp only [MonotoneMeasure.normalize_apply, hsym hcard]

/-- A monotone measure $\mu$ is both symmetric and a capacity if and only if it arises as a ratio
$\mu(D) = \nu(D) / \nu(X)$ for some symmetric monotone measure $\nu$ with $\nu(X) > 0$. -/
theorem isSymmetric_and_isCapacity_iff_exists_div {X : Type*} [MeasurableSpace X]
    {μ : MonotoneMeasure X} :
    μ.IsSymmetric ∧ μ.IsCapacity ↔
      ∃ ν : MonotoneMeasure X, ν.IsSymmetric ∧ 0 < ν Set.univ ∧
        ∀ D : Set X, μ D = ν D / ν Set.univ := by
  refine ⟨fun ⟨hsym, hcap⟩ ↦ ?_, fun ⟨ν, hsym, hpos, hdiv⟩ ↦ ?_⟩
  · rw [MonotoneMeasure.isCapacity_iff] at hcap
    exact ⟨μ, hsym, hcap.symm ▸ zero_lt_one, fun D ↦ by rw [hcap, div_one]⟩
  · refine ⟨fun C D hcard ↦ by rw [hdiv C, hdiv D, hsym hcard], ?_⟩
    rw [MonotoneMeasure.isCapacity_iff, hdiv Set.univ]
    exact div_self hpos.ne'

/-! ### Explicit chain decomposition system on `Fin 2` -/

private lemma mem_sigma0_fin_two_iff {D : Set (Fin 2)} :
    D ∈ nonemptyMeasurableSets (Fin 2) ↔ D = {0} ∨ D = {1} ∨ D = Set.univ := by
  rw [mem_nonemptyMeasurableSets_iff]
  constructor
  · rintro ⟨-, hne⟩
    classical
    by_cases h0 : (0 : Fin 2) ∈ D <;> by_cases h1 : (1 : Fin 2) ∈ D
    · exact Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1]))
    · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1])
    · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1]))
    · obtain ⟨x, hx⟩ := hne
      fin_cases x <;> contradiction
  · rintro (rfl | rfl | rfl) <;> exact ⟨MeasurableSet.of_discrete, by simp⟩

/-- Explicit enumeration of all chains in `decompChain (Fin 2)` on a two-point space:
$\mathcal{H}_{\text{chain}} = \{\{\{0\}\}, \{\{1\}\}, \{X\}, \{\{0\}, X\}, \{\{1\}, X\}\}$. -/
theorem decompChain_fin_two_eq :
    (decompChain (Fin 2) : Set (Set (Set (Fin 2)))) =
      {{{0}}, {{1}}, {Set.univ}, {{0}, Set.univ}, {{1}, Set.univ}} := by
  ext 𝒟
  simp only [SetLike.mem_coe, mem_decompChain_iff, isFiniteChain_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hne, hsub, hchain⟩
    have hnotboth : ¬ (({0} : Set (Fin 2)) ∈ 𝒟 ∧ ({1} : Set (Fin 2)) ∈ 𝒟) := by
      rintro ⟨h0, h1⟩
      have hne01 : ({0} : Set (Fin 2)) ≠ {1} := fun h ↦ by
        have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ Set.mem_singleton 0
        norm_num at this
      rcases hchain h0 h1 hne01 with h01 | h10
      · have := h01 (Set.mem_singleton 0); norm_num at this
      · have := h10 (Set.mem_singleton 1); norm_num at this
    have hmem_cases : ∀ D ∈ 𝒟, D = {0} ∨ D = {1} ∨ D = Set.univ :=
      fun D hD ↦ mem_sigma0_fin_two_iff.mp (hsub hD)
    classical
    by_cases h0 : ({0} : Set (Fin 2)) ∈ 𝒟 <;>
      by_cases h1 : ({1} : Set (Fin 2)) ∈ 𝒟 <;>
      by_cases hu : (Set.univ : Set (Fin 2)) ∈ 𝒟
    · exact False.elim (hnotboth ⟨h0, h1⟩)
    · exact False.elim (hnotboth ⟨h0, h1⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun D ↦ ⟨fun hD ↦ ?_, ?_⟩))))
      · rcases hmem_cases D hD with rfl | rfl | rfl; exacts [Or.inl rfl, (h1 hD).elim, Or.inr rfl]
      · rintro (rfl | rfl) <;> assumption
    · refine Or.inl (Set.ext fun D ↦ ⟨fun hD ↦ ?_, fun h ↦ h.symm ▸ h0⟩)
      rcases hmem_cases D hD with rfl | rfl | rfl; exacts [rfl, (h1 hD).elim, (hu hD).elim]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Set.ext fun D ↦ ⟨fun hD ↦ ?_, ?_⟩))))
      · rcases hmem_cases D hD with rfl | rfl | rfl; exacts [(h0 hD).elim, Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl) <;> assumption
    · refine Or.inr (Or.inl (Set.ext fun D ↦ ⟨fun hD ↦ ?_, fun h ↦ h.symm ▸ h1⟩))
      rcases hmem_cases D hD with rfl | rfl | rfl; exacts [(h0 hD).elim, rfl, (hu hD).elim]
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun D ↦ ⟨fun hD ↦ ?_, fun h ↦ h.symm ▸ hu⟩)))
      rcases hmem_cases D hD with rfl | rfl | rfl; exacts [(h0 hD).elim, (h1 hD).elim, rfl]
    · obtain ⟨D, hD⟩ := hne
      rcases hmem_cases D hD with rfl | rfl | rfl <;> contradiction
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Set.toFinite _, Set.singleton_nonempty _, fun _ h ↦ h ▸
        mem_sigma0_fin_two_iff.mpr (Or.inl rfl), Set.subsingleton_singleton.isChain⟩
    · exact ⟨Set.toFinite _, Set.singleton_nonempty _, fun _ h ↦ h ▸
        mem_sigma0_fin_two_iff.mpr (Or.inr (Or.inl rfl)), Set.subsingleton_singleton.isChain⟩
    · exact ⟨Set.toFinite _, Set.singleton_nonempty _, fun _ h ↦ h ▸
        mem_sigma0_fin_two_iff.mpr (Or.inr (Or.inr rfl)), Set.subsingleton_singleton.isChain⟩
    · refine ⟨Set.toFinite _, Set.insert_nonempty _ _, ?_, ?_⟩
      · rintro D (rfl | rfl); exacts [mem_sigma0_fin_two_iff.mpr (Or.inl rfl),
          mem_sigma0_fin_two_iff.mpr (Or.inr (Or.inr rfl))]
      · rintro A (rfl | rfl) B (rfl | rfl) hne <;> simp at hne ⊢
    · refine ⟨Set.toFinite _, Set.insert_nonempty _ _, ?_, ?_⟩
      · rintro D (rfl | rfl); exacts [mem_sigma0_fin_two_iff.mpr (Or.inr (Or.inl rfl)),
          mem_sigma0_fin_two_iff.mpr (Or.inr (Or.inr rfl))]
      · rintro A (rfl | rfl) B (rfl | rfl) hne <;> simp at hne ⊢

/-! ### Congruence of `choquetSugenoOp` on $\bigcup_{\mathcal{D} \in \mathcal{H}} \mathcal{D}$ -/

/-- On any collection $\mathcal{D} \in \mathcal{H}$, `choquetSugenoTerm` depends on $\mu$ and
$\widehat{\mu}$ only through their values on $\mathcal{D}$. -/
theorem choquetSugenoTerm_congr_measures {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) {μ₁ μ₂ : MonotoneMeasure X} {μhat₁ μhat₂ : SignedSetFun X}
    (f : NonnegBddMeasFun X) {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ)
    (hμ : ∀ D ∈ 𝒟, μ₁ D = μ₂ D ∧ μhat₁ D = μhat₂ D) :
    choquetSugenoTerm ℛ L 𝒜 𝒜hat μ₁ μhat₁ f 𝒟 =
      choquetSugenoTerm ℛ L 𝒜 𝒜hat μ₂ μhat₂ f 𝒟 := by
  rw [choquetSugenoTerm_def, choquetSugenoTerm_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hp1 | hp1, hp2 | hp2⟩ := ℛ.mem_domain h𝒟 hp
  · rw [(hμ p.1 hp1).1, (hμ p.2 hp2).2]
  · simp [(hμ p.1 hp1).1, hp2]
  · simp [hp1, (hμ p.2 hp2).2]
  · simp [hp1, hp2]

/-- `choquetSugenoOp` depends on $\mu$ and $\widehat{\mu}$ only through their values on
$\bigcup_{\mathcal{D} \in \mathcal{H}} \mathcal{D}$. -/
theorem choquetSugenoOp_congr_measures {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) {μ₁ μ₂ : MonotoneMeasure X} {μhat₁ μhat₂ : SignedSetFun X}
    (f : NonnegBddMeasFun X)
    (hμ : ∀ D ∈ ⋃₀ (ℋ : Set (Set (Set X))), μ₁ D = μ₂ D ∧ μhat₁ D = μhat₂ D) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ₁ μhat₁ f =
      choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ₂ μhat₂ f := by
  rw [choquetSugenoOp_def, choquetSugenoOp_def]
  congr 1; ext y; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨𝒟, h𝒟, hy⟩ ↦ ⟨𝒟, h𝒟,
      (choquetSugenoTerm_congr_measures ℛ L 𝒜 𝒜hat f h𝒟 (fun D hD ↦ hμ D ⟨𝒟, h𝒟, hD⟩)).symm.trans
        hy⟩,
    fun ⟨𝒟, h𝒟, hy⟩ ↦ ⟨𝒟, h𝒟,
      (choquetSugenoTerm_congr_measures ℛ L 𝒜 𝒜hat f h𝒟 (fun D hD ↦ hμ D ⟨𝒟, h𝒟, hD⟩)).trans hy⟩⟩

/-! ### Upper Sugeno-like operators, fuzzy conjunctions, semicopulas, and level sets -/

/-- Generalized upper Sugeno-like operator
$\mathrm{CS}^{\mathrm{F}}_{\mathcal{H}_{\text{sing}}, \mathscr{A}}(f, \mu) =
\sup_{D \in \Sigma_0} \mathrm{F}(\mathsf{A}(f \mid D), \mu(D))$ with respect to an FCA
$\mathscr{A}$. -/
noncomputable def upperSugenoGenOp {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (𝒜 : CondAggFamily X) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) : ℝ :=
  sSup ((fun D ↦ F (𝒜.eval D f) (μ D)) '' nonemptyMeasurableSets X)

/-- Definitional unfolding of `upperSugenoGenOp`. -/
theorem upperSugenoGenOp_def {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (𝒜 : CondAggFamily X) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) :
    upperSugenoGenOp F 𝒜 μ f =
      sSup ((fun D ↦ F (𝒜.eval D f) (μ D)) '' nonemptyMeasurableSets X) := by rfl

/-- On `decompSingleton X` with the diagonal relation and kernel
$\mathrm{L}(x, y, z, w) = \mathrm{F}(x, z)$, `choquetSugenoOp` reduces to `upperSugenoGenOp`. -/
theorem choquetSugenoOp_decompSingleton_eq_upperSugenoGenOp {X : Type*} [MeasurableSpace X]
    [Nonempty X] (F : ℝ → ℝ → ℝ) (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X)
    (hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ decompSingleton X → 𝒟.Finite :=
      fun _ ⟨_, _, h⟩ ↦ h ▸ Set.finite_singleton _) :
    choquetSugenoOp (decompSingleton X) (RelationFamily.diagonal (decompSingleton X) hfin)
        (fun x _ z _ ↦ F x z) 𝒜 𝒜hat μ μhat f =
      upperSugenoGenOp F 𝒜 μ f := by
  rw [choquetSugenoOp_def, upperSugenoGenOp_def]
  congr 1; ext y; simp only [Set.mem_image, SetLike.mem_coe, mem_decompSingleton_iff]
  have hsingle : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X),
      choquetSugenoTerm (RelationFamily.diagonal (decompSingleton X) hfin)
          (fun x _ z _ ↦ F x z) 𝒜 𝒜hat μ μhat f {D} = F (𝒜.eval D f) (μ D) := by
    intro D hD
    have hmem : ({D} : Set (Set X)) ∈ decompSingleton X := ⟨D, hD, rfl⟩
    have hto : (hfin hmem).toFinset = {D} := by ext E; simp
    rw [choquetSugenoTerm_def, RelationFamily.diagonal_rel_eq _ hfin hmem, hto,
      Finset.image_singleton, Finset.sum_singleton]
  exact ⟨fun ⟨_, ⟨D, hD, rfl⟩, hy⟩ ↦ ⟨D, hD, (hsingle D hD).symm.trans hy⟩,
    fun ⟨D, hD, hy⟩ ↦ ⟨{D}, ⟨D, hD, rfl⟩, (hsingle D hD).trans hy⟩⟩

/-- Upper Sugeno-like operator
$\overline{\mathrm{S}}^{\mathrm{F}}_\mu(f) =
\sup_{D \in \Sigma_0} \mathrm{F}(\inf_{x \in D} f(x), \mu(D))$. -/
noncomputable def upperSugenoOp {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  sSup ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X)

/-- Definitional unfolding of `upperSugenoOp`. -/
theorem upperSugenoOp_def {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    upperSugenoOp F μ f =
      sSup ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X) := by rfl

/-- Specializing `upperSugenoGenOp` to $\mathscr{A}^{\inf}$ recovers `upperSugenoOp`. -/
theorem upperSugenoGenOp_infFamily_eq_upperSugenoOp {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    upperSugenoGenOp F (infFamily X) μ f = upperSugenoOp F μ f := by
  rw [upperSugenoGenOp_def, upperSugenoOp_def]
  congr 1; ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨D, hD, hy⟩ ↦
      ⟨D, hD, (congrArg (fun x ↦ F x (μ D)) (infFamily_eval_of_mem hD f)).symm.trans hy⟩,
    fun ⟨D, hD, hy⟩ ↦
      ⟨D, hD, (congrArg (fun x ↦ F x (μ D)) (infFamily_eval_of_mem hD f)).trans hy⟩⟩

/-- The Sugeno integral $\sup_{D \in \Sigma_0} \min(\inf_{x \in D} f(x), \mu(D))$. -/
noncomputable def sugenoIntegral {X : Type*} [MeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  upperSugenoOp min μ f

/-- Definitional unfolding of `sugenoIntegral`. -/
theorem sugenoIntegral_def {X : Type*} [MeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    sugenoIntegral μ f = upperSugenoOp min μ f := by rfl

/-- The Shilkret integral $\sup_{D \in \Sigma_0} (\inf_{x \in D} f(x)) \cdot \mu(D)$. -/
noncomputable def shilkretIntegral {X : Type*} [MeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  upperSugenoOp (· * ·) μ f

/-- Definitional unfolding of `shilkretIntegral`. -/
theorem shilkretIntegral_def {X : Type*} [MeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    shilkretIntegral μ f = upperSugenoOp (· * ·) μ f := by rfl

/-- Clamped real extension of a binary operation $G : [0, 1]^2 \to [0, 1]$ via metric projection
onto $[0, 1]$. -/
noncomputable def extendUnitOp (G : unitInterval → unitInterval → unitInterval) (x z : ℝ) : ℝ :=
  G (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one z)

/-- Definitional unfolding of `extendUnitOp`. -/
theorem extendUnitOp_def (G : unitInterval → unitInterval → unitInterval) :
    extendUnitOp G =
      fun x z ↦ (G (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one z) : ℝ) := by
  rfl

/-- Evaluation of `extendUnitOp`. -/
@[simp, grind =]
theorem extendUnitOp_apply (G : unitInterval → unitInterval → unitInterval) (x z : ℝ) :
    extendUnitOp G x z =
      G (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one z) := by rfl

/-- On `unitInterval`, `extendUnitOp G` agrees with `G`. -/
theorem extendUnitOp_coe (G : unitInterval → unitInterval → unitInterval)
    (u v : unitInterval) : extendUnitOp G u v = G u v := by
  simp [extendUnitOp_apply, Set.projIcc_val]

/-- On `Set.Icc 0 1`, `extendUnitOp G` agrees with `G`. -/
theorem extendUnitOp_of_mem_Icc (G : unitInterval → unitInterval → unitInterval)
    {x z : ℝ} (hx : x ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    extendUnitOp G x z = G ⟨x, hx⟩ ⟨z, hz⟩ := by
  rw [extendUnitOp_apply, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one hz]

/-- Every value of `extendUnitOp G` lies in $[0, 1]$. -/
theorem extendUnitOp_mem_Icc (G : unitInterval → unitInterval → unitInterval) (x z : ℝ) :
    extendUnitOp G x z ∈ Set.Icc 0 1 := by
  rw [extendUnitOp_apply]
  exact (G (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one z)).2

/-- If `G` is a binary aggregation on `unitInterval`, then `extendUnitOp G` is jointly monotone
on $\mathbb{R}^2$. -/
theorem extendUnitOp_mono_of_isBinaryAggregation {G : unitInterval → unitInterval → unitInterval}
    (hG : IsBinaryAggregation G) {x₁ x₂ z₁ z₂ : ℝ} (hx : x₁ ≤ x₂) (hz : z₁ ≤ z₂) :
    extendUnitOp G x₁ z₁ ≤ extendUnitOp G x₂ z₂ := by
  simp only [extendUnitOp_apply, Subtype.coe_le_coe]
  exact hG.mono (Set.monotone_projIcc zero_le_one hx) (Set.monotone_projIcc zero_le_one hz)

/-- For any conjunctor (fuzzy conjunction) `G`, `extendUnitOp G t 0 = 0` for all
$t \in \mathbb{R}$. -/
theorem extendUnitOp_zero_right_of_isConjunctor {G : unitInterval → unitInterval → unitInterval}
    (hG : IsConjunctor G) (t : ℝ) : extendUnitOp G t 0 = 0 := by
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp [Set.projIcc_left]
  rw [extendUnitOp_apply, h0, (isConjunctor_iff.mp hG).2.2]
  rfl

/-- For any conjunctor (fuzzy conjunction) `G`, `extendUnitOp G 0 z = 0` for all
$z \in \mathbb{R}$. -/
theorem extendUnitOp_zero_left_of_isConjunctor {G : unitInterval → unitInterval → unitInterval}
    (hG : IsConjunctor G) (z : ℝ) : extendUnitOp G 0 z = 0 := by
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp [Set.projIcc_left]
  rw [extendUnitOp_apply, h0, (isConjunctor_iff.mp hG).2.1]
  rfl

/-- On a nonempty measurable space, `upperSugenoOp (extendUnitOp G) μ f` takes values in $[0, 1]$
(in particular for every $q$-integral where `IsConjunctor G`). -/
theorem upperSugenoOp_extendUnitOp_mem_Icc {X : Type*} [MeasurableSpace X] [Nonempty X]
    (G : unitInterval → unitInterval → unitInterval) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X) :
    upperSugenoOp (extendUnitOp G) μ f ∈ Set.Icc 0 1 := by
  rw [upperSugenoOp_def]
  have huniv : (Set.univ : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  have hbdd : BddAbove
      ((fun D ↦ extendUnitOp G (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X) :=
    ⟨1, by rintro _ ⟨D, -, rfl⟩; exact (extendUnitOp_mem_Icc G _ _).2⟩
  refine ⟨(extendUnitOp_mem_Icc G (sInf (f '' Set.univ)) (μ Set.univ)).1.trans
      (le_csSup hbdd ⟨Set.univ, huniv, rfl⟩), ?_⟩
  refine csSup_le ⟨_, ⟨Set.univ, huniv, rfl⟩⟩ ?_
  rintro _ ⟨D, -, rfl⟩
  exact (extendUnitOp_mem_Icc G _ _).2

/-- Idempotency of the seminormed fuzzy integral: for any semicopula `S`, capacity $\mu \in
\mathbf{M}^1$, and constant $b \in [0, 1]$ on a nonempty measurable space,
`upperSugenoOp (extendUnitOp S) μ (const b) = b`. -/
theorem upperSugenoOp_extendUnitOp_const_of_isSemiCopula {X : Type*} [MeasurableSpace X]
    [Nonempty X] {S : unitInterval → unitInterval → unitInterval} (hS : IsSemiCopula S)
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
    upperSugenoOp (extendUnitOp S) μ
      (NonnegBddMeasFun.const b (Set.mem_Icc.mp hb).1) = b := by
  let hb0 : 0 ≤ b := (Set.mem_Icc.mp hb).1
  change upperSugenoOp (extendUnitOp S) μ (NonnegBddMeasFun.const b hb0) = b
  rw [upperSugenoOp_def]
  have huniv : (Set.univ : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  have hbdd : BddAbove ((fun D ↦
      extendUnitOp S (sInf ((NonnegBddMeasFun.const b hb0) '' D)) (μ D)) ''
        nonemptyMeasurableSets X) :=
    ⟨1, by rintro _ ⟨D, -, rfl⟩; exact (extendUnitOp_mem_Icc S _ _).2⟩
  have heval_one : extendUnitOp S b 1 = b := by
    rw [extendUnitOp_of_mem_Icc S hb ⟨zero_le_one, le_rfl⟩]
    exact congrArg Subtype.val ((isSemiCopula_iff.mp hS).2.2 ⟨b, hb⟩)
  have hconst_img : ∀ {D : Set X}, D.Nonempty →
      (NonnegBddMeasFun.const (X := X) b hb0) '' D = {b} := fun {D} hne ↦ by
    ext y; simp only [Set.mem_image, NonnegBddMeasFun.const_apply, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, h.symm⟩⟩
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨Set.univ, huniv, rfl⟩⟩ ?_
    rintro _ ⟨D, hD, rfl⟩
    dsimp only
    rw [hconst_img hD.2, csInf_singleton]
    exact (extendUnitOp_mono_of_isBinaryAggregation (isSemiCopula_iff.mp hS).1 le_rfl
      (μ.le_one_of_isCapacity hμ hD.1)).trans_eq heval_one
  · have hval : extendUnitOp S (sInf ((NonnegBddMeasFun.const (X := X) b hb0) '' Set.univ))
        (μ Set.univ) = b := by
      rw [hconst_img huniv.2, csInf_singleton, MonotoneMeasure.isCapacity_iff.mp hμ, heval_one]
    exact hval.symm.trans_le (le_csSup hbdd ⟨Set.univ, huniv, rfl⟩)

private lemma upperSugenoOp_extendUnitOp_eq_of_eq_on_Icc {X : Type*} [MeasurableSpace X]
    {G : unitInterval → unitInterval → unitInterval} {F : ℝ → ℝ → ℝ}
    (hGF : ∀ u v : unitInterval, (G u v : ℝ) = F u v)
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded) :
    upperSugenoOp (extendUnitOp G) μ f = upperSugenoOp F μ f := by
  rw [upperSugenoOp_def, upperSugenoOp_def]; congr 1; ext y; simp only [Set.mem_image]
  have hpt : ∀ D ∈ nonemptyMeasurableSets X,
      extendUnitOp G (sInf (f '' D)) (μ D) = F (sInf (f '' D)) (μ D) := fun D hD ↦ by
    obtain ⟨x₀, hx₀⟩ := hD.2
    have hi : sInf (f '' D) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csInf (hD.2.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x),
        (csInf_le (f.bddBelow_image D) ⟨x₀, hx₀, rfl⟩).trans
          (NonnegBddMeasFun.isUnitBounded_iff.mp hf x₀)⟩
    rw [extendUnitOp_of_mem_Icc G hi ⟨μ.nonneg hD.1, μ.le_one_of_isCapacity hμ hD.1⟩]
    exact hGF ⟨_, hi⟩ ⟨_, ⟨μ.nonneg hD.1, μ.le_one_of_isCapacity hμ hD.1⟩⟩
  exact ⟨fun ⟨D, hD, hy⟩ ↦ ⟨D, hD, (hpt D hD).symm.trans hy⟩,
    fun ⟨D, hD, hy⟩ ↦ ⟨D, hD, (hpt D hD).trans hy⟩⟩

/-- On unit-bounded data $(f, \mu) \in \mathbf{F}^1 \times \mathbf{M}^1$, the seminormed fuzzy
integral associated with the Gödel t-norm `TNorm.godel` equals `sugenoIntegral`. -/
theorem upperSugenoOp_extendUnitOp_godel_eq_sugenoIntegral {X : Type*} [MeasurableSpace X]
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded) :
    upperSugenoOp (extendUnitOp TNorm.godel) μ f = sugenoIntegral μ f := by
  rw [sugenoIntegral_def]
  exact upperSugenoOp_extendUnitOp_eq_of_eq_on_Icc
    (fun u v ↦ by rw [TNorm.godel_apply]; rfl) hμ hf

/-- On unit-bounded data $(f, \mu) \in \mathbf{F}^1 \times \mathbf{M}^1$, the seminormed fuzzy
integral associated with the product t-norm `TNorm.product` equals `shilkretIntegral`. -/
theorem upperSugenoOp_extendUnitOp_product_eq_shilkretIntegral {X : Type*} [MeasurableSpace X]
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {f : NonnegBddMeasFun X} (hf : f.IsUnitBounded) :
    upperSugenoOp (extendUnitOp TNorm.product) μ f = shilkretIntegral μ f := by
  rw [shilkretIntegral_def]
  exact upperSugenoOp_extendUnitOp_eq_of_eq_on_Icc
    (fun u v ↦ by rw [TNorm.product_apply]; rfl) hμ hf

/-- Repaired $t$-level-set representation of `upperSugenoOp`: if $\mathrm{F}$ is nonnegative and
nondecreasing on $[0, \infty)^2$ and satisfies $\mathrm{F}(t, 0) = 0$ for all $t > 0$, then both
the conditional-set and $t$-level-set supremum sets are nonempty and bounded above, and
$\overline{\mathrm{S}}^{\mathrm{F}}_\mu(f) = \sup_{t \ge 0} \mathrm{F}(t, \mu(\{f \ge t\}))$. -/
theorem upperSugenoOp_eq_sSup_levelSet {X : Type*} [MeasurableSpace X] [Nonempty X]
    {F : ℝ → ℝ → ℝ}
    (hF_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → F x₁ z₁ ≤ F x₂ z₂)
    (hF_nonneg : ∀ ⦃x z : ℝ⦄, 0 ≤ x → 0 ≤ z → 0 ≤ F x z)
    (hF_zero : ∀ ⦃t : ℝ⦄, 0 < t → F t 0 = 0)
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    (((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X).Nonempty ∧
      BddAbove ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X)) ∧
    (((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0).Nonempty ∧
      BddAbove ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0)) ∧
    upperSugenoOp F μ f = sSup ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0) := by
  have huniv : (Set.univ : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  have hS₁_ne : ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X).Nonempty :=
    ⟨_, ⟨Set.univ, huniv, rfl⟩⟩
  have hS₂_ne : ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0).Nonempty :=
    ⟨_, ⟨0, (le_rfl : (0 : ℝ) ∈ Set.Ici 0), rfl⟩⟩
  obtain ⟨M₀, hM₀⟩ := f.bddAbove_range
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hf_le_M : ∀ x : X, f x ≤ M := fun x ↦ (hM₀ ⟨x, rfl⟩).trans (le_max_left M₀ 0)
  have hμ_univ_nonneg : 0 ≤ μ Set.univ := μ.nonneg MeasurableSet.univ
  have hS₁_bdd : BddAbove ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X) := by
    refine ⟨F M (μ Set.univ), ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hD.2
    exact hF_mono (le_csInf (hD.2.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x))
      ((csInf_le (f.bddBelow_image D) ⟨x₀, hx₀, rfl⟩).trans (hf_le_M x₀))
      (μ.nonneg hD.1) (μ.mono hD.1 MeasurableSet.univ (Set.subset_univ D))
  have hS₂_bdd : BddAbove ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0) := by
    refine ⟨F M (μ Set.univ), ?_⟩
    rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
    dsimp only
    rcases le_or_gt t M with htM | hMt
    · exact hF_mono ht htM (μ.nonneg (f.measurableSet_levelSet t))
        (μ.mono (f.measurableSet_levelSet t) MeasurableSet.univ (Set.subset_univ _))
    · have hlev_empty : f.levelSet t = ∅ := by
        ext x
        simp only [NonnegBddMeasFun.mem_levelSet_iff, Set.mem_empty_iff_false, iff_false, not_le]
        exact (hf_le_M x).trans_lt hMt
      rw [hlev_empty, MonotoneMeasure.map_empty, hF_zero (hM_nonneg.trans_lt hMt)]
      exact hF_nonneg hM_nonneg hμ_univ_nonneg
  refine ⟨⟨hS₁_ne, hS₁_bdd⟩, ⟨hS₂_ne, hS₂_bdd⟩, ?_⟩
  rw [upperSugenoOp_def]
  apply le_antisymm
  · refine csSup_le hS₁_ne ?_
    rintro _ ⟨D, hD, rfl⟩
    let t₀ := sInf (f '' D)
    have ht₀ : 0 ≤ t₀ := le_csInf (hD.2.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x)
    have hsub : D ⊆ f.levelSet t₀ := fun x hx ↦ csInf_le (f.bddBelow_image D) ⟨x, hx, rfl⟩
    exact (hF_mono ht₀ le_rfl (μ.nonneg hD.1)
      (μ.mono hD.1 (f.measurableSet_levelSet t₀) hsub)).trans (le_csSup hS₂_bdd ⟨t₀, ht₀, rfl⟩)
  · have hsup₁_nonneg :
        0 ≤ sSup ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X) :=
      (hF_nonneg (le_csInf (huniv.2.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x))
        hμ_univ_nonneg).trans (le_csSup hS₁_bdd ⟨Set.univ, huniv, rfl⟩)
    refine csSup_le hS₂_ne ?_
    rintro _ ⟨t, ht : 0 ≤ t, rfl⟩; dsimp only
    rcases (f.levelSet t).eq_empty_or_nonempty with hemp | hne
    · have ht_pos : 0 < t := ht.lt_of_ne' fun h0 ↦ by
        obtain ⟨x₀⟩ := ‹Nonempty X›
        have hx₀ : x₀ ∈ f.levelSet t := h0 ▸ f.nonneg x₀
        rw [hemp] at hx₀; exact hx₀
      rw [hemp, MonotoneMeasure.map_empty, hF_zero ht_pos]; exact hsup₁_nonneg
    · have hmem : f.levelSet t ∈ nonemptyMeasurableSets X := ⟨f.measurableSet_levelSet t, hne⟩
      have htle : t ≤ sInf (f '' f.levelSet t) :=
        le_csInf (hne.image f) (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      exact (hF_mono ht htle (μ.nonneg hmem.1) le_rfl).trans
        (le_csSup hS₁_bdd ⟨f.levelSet t, hmem, rfl⟩)

/-- For any conjunctor (fuzzy conjunction) `G`, `upperSugenoOp (extendUnitOp G)` admits the
$t$-level-set representation on every nonempty measurable space. -/
theorem upperSugenoOp_extendUnitOp_eq_sSup_levelSet_of_isConjunctor {X : Type*}
    [MeasurableSpace X] [Nonempty X] {G : unitInterval → unitInterval → unitInterval}
    (hG : IsConjunctor G) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    upperSugenoOp (extendUnitOp G) μ f =
      sSup ((fun t ↦ extendUnitOp G t (μ (f.levelSet t))) '' Set.Ici 0) :=
  (upperSugenoOp_eq_sSup_levelSet
    (fun _ _ _ _ _ hx _ hz ↦ extendUnitOp_mono_of_isBinaryAggregation (isConjunctor_iff.mp hG).1
      hx hz)
    (fun x z _ _ ↦ (extendUnitOp_mem_Icc G x z).1)
    (fun t _ ↦ extendUnitOp_zero_right_of_isConjunctor hG t) μ f).2.2

/-- For any semicopula `S`, `upperSugenoOp (extendUnitOp S)` admits the $t$-level-set
representation on every nonempty measurable space. -/
theorem upperSugenoOp_extendUnitOp_eq_sSup_levelSet_of_isSemiCopula {X : Type*}
    [MeasurableSpace X] [Nonempty X] {S : unitInterval → unitInterval → unitInterval}
    (hS : IsSemiCopula S) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    upperSugenoOp (extendUnitOp S) μ f =
      sSup ((fun t ↦ extendUnitOp S t (μ (f.levelSet t))) '' Set.Ici 0) :=
  upperSugenoOp_extendUnitOp_eq_sSup_levelSet_of_isConjunctor
    hS.isConjunctiveAggregation.isConjunctor μ f

/-- $t$-level-set representation of `sugenoIntegral`. -/
theorem sugenoIntegral_eq_sSup_levelSet {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    sugenoIntegral μ f = sSup ((fun t ↦ min t (μ (f.levelSet t))) '' Set.Ici 0) := by
  rw [sugenoIntegral_def]
  exact (upperSugenoOp_eq_sSup_levelSet (fun _ _ _ _ _ hx _ hz ↦ min_le_min hx hz)
    (fun _ _ hx hz ↦ le_min hx hz) (fun _ ht ↦ min_eq_right ht.le) μ f).2.2

/-- $t$-level-set representation of `shilkretIntegral`. -/
theorem shilkretIntegral_eq_sSup_levelSet {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    shilkretIntegral μ f = sSup ((fun t ↦ t * μ (f.levelSet t)) '' Set.Ici 0) := by
  rw [shilkretIntegral_def]
  exact (upperSugenoOp_eq_sSup_levelSet
    (fun _ _ _ _ hx₁ hx hz₁ hz ↦ mul_le_mul hx hz hz₁ (hx₁.trans hx))
    (fun _ _ hx hz ↦ mul_nonneg hx hz) (fun _ _ ↦ mul_zero _) μ f).2.2

/-- Counterexample showing that without $\mathrm{F}(t, 0) = 0$ for $t > 0$, the $t$-level-set
formula for `upperSugenoOp` fails even for bounded nondecreasing $\mathrm{F}(x, z) = \min(x, 1)$
on `Fin 2` with the uniform symmetric capacity and unit-bounded $f = 0$. -/
theorem ex33_levelSet_ne :
    let F : ℝ → ℝ → ℝ := fun x _ ↦ min x 1
    let μ : MonotoneMeasure (Fin 2) := MonotoneMeasure.uniformCapacity
    let f : NonnegBddMeasFun (Fin 2) := 0
    (∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → F x₁ z₁ ≤ F x₂ z₂) ∧
    (∀ ⦃x z : ℝ⦄, 0 ≤ x → 0 ≤ z → F x z ∈ Set.Icc 0 1) ∧
    μ.IsSymmetric ∧ μ.IsCapacity ∧ f.IsUnitBounded ∧
    ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets (Fin 2)).Nonempty ∧
    BddAbove ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets (Fin 2)) ∧
    ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0).Nonempty ∧
    BddAbove ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0) ∧
    upperSugenoOp F μ f = 0 ∧
    sSup ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0) = 1 ∧
    upperSugenoOp F μ f ≠ sSup ((fun t ↦ F t (μ (f.levelSet t))) '' Set.Ici 0) := by
  dsimp only
  have huniv : (Set.univ : Set (Fin 2)) ∈ nonemptyMeasurableSets (Fin 2) :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  have hS₁_eq : ((fun D ↦ min (sInf ((0 : NonnegBddMeasFun (Fin 2)) '' D)) 1) ''
      nonemptyMeasurableSets (Fin 2)) = {0} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    have himg : ∀ {D : Set (Fin 2)}, D.Nonempty → (0 : NonnegBddMeasFun (Fin 2)) '' D = {0} :=
      fun {D} hne ↦ by
        ext v; simp only [Set.mem_image, NonnegBddMeasFun.zero_apply, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, h.symm⟩⟩
    refine ⟨?_, fun hy ↦ ⟨Set.univ, huniv, ?_⟩⟩
    · rintro ⟨D, hD, rfl⟩
      rw [himg hD.2, csInf_singleton, min_eq_left zero_le_one]
    · rw [hy, himg huniv.2, csInf_singleton, min_eq_left zero_le_one]
  have hS₂_bdd : BddAbove ((fun t : ℝ ↦ min t 1) '' Set.Ici 0) :=
    ⟨1, by rintro _ ⟨t, -, rfl⟩; exact min_le_right t 1⟩
  have hS₂_sup : sSup ((fun t : ℝ ↦ min t 1) '' Set.Ici 0) = 1 :=
    le_antisymm
      (csSup_le ⟨_, ⟨0, (le_rfl : (0 : ℝ) ∈ Set.Ici 0), rfl⟩⟩
        (by rintro _ ⟨t, -, rfl⟩; exact min_le_right t 1))
      (le_csSup hS₂_bdd ⟨1, zero_le_one, min_self 1⟩)
  have hSug : upperSugenoOp (fun x _ ↦ min x 1) (MonotoneMeasure.uniformCapacity (X := Fin 2)) 0 =
      0 := by rw [upperSugenoOp_def, hS₁_eq, csSup_singleton]
  exact ⟨fun _ _ _ _ _ hx _ _ ↦ min_le_min_right 1 hx,
    fun x _ hx _ ↦ ⟨le_min hx zero_le_one, min_le_right x 1⟩,
    MonotoneMeasure.isSymmetric_uniformCapacity, MonotoneMeasure.isCapacity_uniformCapacity,
    fun _ ↦ zero_le_one, hS₁_eq ▸ Set.singleton_nonempty 0, hS₁_eq ▸ bddAbove_singleton,
    ⟨_, ⟨0, (le_rfl : (0 : ℝ) ∈ Set.Ici 0), rfl⟩⟩, hS₂_bdd, hSug, hS₂_sup,
    by rw [hSug, hS₂_sup]; norm_num⟩

/-- Finite-space order-statistic representation of `upperSugenoOp`: on any nonempty finite
discrete measurable space, for any binary function $\mathrm{F}$ nondecreasing on $[0, \infty)^2$
and any sorting bijection $\sigma$ of $f$,
$\overline{\mathrm{S}}^{\mathrm{F}}_\mu(f) = \max_{i} \mathrm{F}(f(\sigma(i)), \mu(B_{(i)}))$. -/
theorem upperSugenoOp_eq_sup'_sorted {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {F : ℝ → ℝ → ℝ}
    (hF_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → F x₁ z₁ ≤ F x₂ z₂)
    (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X}
    (hσ : IsSortingEquiv f σ) :
    upperSugenoOp F μ f =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (Fintype.card X) ↦ F (f (σ i)) (μ (suffixSet σ i.1))) := by
  rw [upperSugenoOp_def]
  have huniv : (Set.univ : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  have hbdd : BddAbove ((fun D ↦ F (sInf (f '' D)) (μ D)) '' nonemptyMeasurableSets X) :=
    ((Set.toFinite (nonemptyMeasurableSets X)).image _).bddAbove
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨Set.univ, huniv, rfl⟩⟩ ?_
    rintro _ ⟨D, hD, rfl⟩
    classical
    let S : Finset (Fin (Fintype.card X)) := Finset.univ.filter (fun i ↦ σ i ∈ D)
    have hS_ne : S.Nonempty :=
      let ⟨x, hx⟩ := hD.2
      ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩
    let i₀ := S.min' hS_ne
    have hi₀_mem : σ i₀ ∈ D := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hsub : D ⊆ suffixSet σ i₀.1 := fun x hx ↦
      Finset.min'_le S (σ.symm x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩)
    exact (hF_mono (le_csInf (hD.2.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x))
      (csInf_le (f.bddBelow_image D) ⟨σ i₀, hi₀_mem, rfl⟩) (μ.nonneg hD.1)
      (μ.mono hD.1 (suffixSet_mem_sigma0 σ i₀).1 hsub)).trans
        (Finset.le_sup' (fun i ↦ F (f (σ i)) (μ (suffixSet σ i.1))) (Finset.mem_univ i₀))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hmem : suffixSet σ i.1 ∈ nonemptyMeasurableSets X := suffixSet_mem_sigma0 σ i
    have hinf_eq : sInf (f '' suffixSet σ i.1) = f (σ i) := by
      rw [← infFamily_eval_of_mem hmem f, infFamily_eval_suffixSet hσ i]
    rw [← hinf_eq]
    exact le_csSup hbdd ⟨suffixSet σ i.1, hmem, rfl⟩

/-! ### Generalized Lebesgue integral, Darboux–Stieltjes integral, and min-max integral -/

/-- Along the diagonal relation on any decomposition system $\mathcal{H}$ of finite collections,
`choquetSugenoOp` with $\mathscr{A}^{\inf}$ and kernel $\mathrm{L}(x, y, z, w) = \mathrm{F}(x, z)$
reduces to $\sup_{\mathcal{D} \in \mathcal{H}} \sum_{D \in \mathcal{D}}
\mathrm{F}(\mathsf{A}^{\inf}(f \mid D), \mu(D))$. -/
theorem choquetSugenoOp_diagonal_infFamily_eq {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ ℋ → 𝒟.Finite)
    (F : ℝ → ℝ → ℝ) (𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ (RelationFamily.diagonal ℋ hfin) (fun x _ z _ ↦ F x z)
        (infFamily X) 𝒜hat μ μhat f =
      sSup (Set.range fun 𝒟 : ℋ ↦
        ∑ D ∈ (hfin 𝒟.2).toFinset, F ((infFamily X).eval D f) (μ D)) := by
  rw [choquetSugenoOp_def]
  congr 1; ext y; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_range]
  have hterm : ∀ (𝒟 : Set (Set X)) (h𝒟 : 𝒟 ∈ ℋ),
      choquetSugenoTerm (RelationFamily.diagonal ℋ hfin) (fun x _ z _ ↦ F x z)
          (infFamily X) 𝒜hat μ μhat f 𝒟 =
        ∑ D ∈ (hfin h𝒟).toFinset, F ((infFamily X).eval D f) (μ D) := by
    intro 𝒟 h𝒟
    rw [choquetSugenoTerm_def, RelationFamily.diagonal_rel_eq ℋ hfin h𝒟, Finset.sum_image]
    intro A _ B _ hAB; exact congrArg Prod.fst hAB
  exact ⟨fun ⟨𝒟, h𝒟, hy⟩ ↦ ⟨⟨𝒟, h𝒟⟩, (hterm 𝒟 h𝒟).symm.trans hy⟩,
    fun ⟨⟨𝒟, h𝒟⟩, hy⟩ ↦ ⟨𝒟, h𝒟, (hterm 𝒟 h𝒟).trans hy⟩⟩

/-- Generalized Lebesgue integral for sum on $\mathcal{H}_{\text{part}}$ with respect to a binary
operation `mulOp` ($\otimes$). -/
noncomputable def genLebesgueOp {X : Type*} [MeasurableSpace X] [Nonempty X]
    (mulOp : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  sSup (Set.range fun P : decompPart X ↦
    ∑ D ∈ P.2.1.toFinset, mulOp ((infFamily X).eval D f) (μ D))

/-- Definitional unfolding of `genLebesgueOp`. -/
theorem genLebesgueOp_def {X : Type*} [MeasurableSpace X] [Nonempty X]
    (mulOp : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    genLebesgueOp mulOp μ f =
      sSup (Set.range fun P : decompPart X ↦
        ∑ D ∈ P.2.1.toFinset, mulOp ((infFamily X).eval D f) (μ D)) := by rfl

/-- Specializing `choquetSugenoOp` to `decompPart X`, the diagonal relation, and
$\mathscr{A}^{\inf}$ yields `genLebesgueOp`. -/
theorem choquetSugenoOp_decompPart_eq_genLebesgueOp {X : Type*} [MeasurableSpace X] [Nonempty X]
    (mulOp : ℝ → ℝ → ℝ) (𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X) :
    choquetSugenoOp (decompPart X) (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
        (fun x _ z _ ↦ mulOp x z) (infFamily X) 𝒜hat μ μhat f =
      genLebesgueOp mulOp μ f := by
  rw [genLebesgueOp_def]
  exact choquetSugenoOp_diagonal_infFamily_eq (decompPart X) (fun _ h ↦ h.1) mulOp 𝒜hat μ μhat f

/-- Half-open subinterval $(u, v] \cap (a, b]$ viewed as a subset of `Set.Ioc a b`. -/
def subIoc (a b u v : ℝ) : Set (Set.Ioc a b) :=
  {x : Set.Ioc a b | u < x.1 ∧ x.1 ≤ v}

/-- Definitional unfolding of `subIoc`. -/
theorem subIoc_def (a b u v : ℝ) :
    subIoc a b u v = {x : Set.Ioc a b | u < x.1 ∧ x.1 ≤ v} := by rfl

/-- Membership in `subIoc a b u v`. -/
@[simp, grind =]
theorem mem_subIoc_iff {a b u v : ℝ} {x : Set.Ioc a b} :
    x ∈ subIoc a b u v ↔ u < x.1 ∧ x.1 ≤ v := by rfl

private lemma image_val_subIoc {a b u v : ℝ} (hau : a ≤ u) (hvb : v ≤ b) :
    (Subtype.val : Set.Ioc a b → ℝ) '' subIoc a b u v = Set.Ioc u v := by
  ext y; simp only [Set.mem_image, mem_subIoc_iff, Set.mem_Ioc]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx,
    fun ⟨huy, hyv⟩ ↦ ⟨⟨y, ⟨hau.trans_lt huy, hyv.trans hvb⟩⟩, ⟨huy, hyv⟩, rfl⟩⟩

private lemma subIoc_mem_sigma0 {a b u v : ℝ} (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    subIoc a b u v ∈ nonemptyMeasurableSets (Set.Ioc a b) := by
  refine ⟨?_, ⟨⟨v, ⟨hau.trans_lt huv, hvb⟩⟩, ⟨huv, le_rfl⟩⟩⟩
  change MeasurableSet ((Subtype.val : Set.Ioc a b → ℝ) ⁻¹' Set.Ioc u v)
  exact measurable_subtype_coe measurableSet_Ioc

/-- Predicate characterizing a strictly increasing mesh $a = x_0 < x_1 < \dots < x_k = b$ of
$[a, b]$. -/
def IsIntervalMesh (a b : ℝ) (k : ℕ) (pts : Fin (k + 1) → ℝ) : Prop :=
  StrictMono pts ∧ pts 0 = a ∧ pts (Fin.last k) = b

/-- Characterization of `IsIntervalMesh`. -/
@[simp, grind =]
theorem isIntervalMesh_iff {a b : ℝ} {k : ℕ} {pts : Fin (k + 1) → ℝ} :
    IsIntervalMesh a b k pts ↔ StrictMono pts ∧ pts 0 = a ∧ pts (Fin.last k) = b := by rfl

private lemma mesh_subIoc_injective {a b : ℝ} {k : ℕ} {pts : Fin (k + 1) → ℝ}
    (hmesh : IsIntervalMesh a b k pts) :
    Function.Injective (fun i : Fin k ↦ subIoc a b (pts i.castSucc) (pts i.succ)) ∧
      (∀ i j : Fin k, i ≠ j →
        Disjoint (subIoc a b (pts i.castSucc) (pts i.succ))
          (subIoc a b (pts j.castSucc) (pts j.succ))) := by
  obtain ⟨hmono, h0, hlast⟩ := hmesh
  have hdisj_lt : ∀ {i j : Fin k}, i < j →
      Disjoint (subIoc a b (pts i.castSucc) (pts i.succ))
        (subIoc a b (pts j.castSucc) (pts j.succ)) := fun {i j} hij ↦ by
    rw [Set.disjoint_left]; intro x hxi hxj
    rw [mem_subIoc_iff] at hxi hxj
    have hpts : pts i.succ ≤ pts j.castSucc := hmono.monotone (show i.succ ≤ j.castSucc from hij)
    linarith [hxi.2, hxj.1]
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (subIoc a b (pts i.castSucc) (pts i.succ))
        (subIoc a b (pts j.castSucc) (pts j.succ)) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt; exacts [hdisj_lt hlt, (hdisj_lt hgt).symm]
  refine ⟨fun i j heq ↦ ?_, hdisj⟩
  by_contra hij
  have hd := hdisj i j hij
  dsimp only at heq; rw [heq, disjoint_self] at hd
  exact (subIoc_mem_sigma0 (h0 ▸ hmono.monotone (Fin.zero_le j.castSucc))
    (hmono Fin.castSucc_lt_succ) (hlast ▸ hmono.monotone (Fin.le_last j.succ))).2.ne_empty hd

private lemma isFinitePartition_mesh {a b : ℝ} {k : ℕ} (_hk : 0 < k) {pts : Fin (k + 1) → ℝ}
    (hmesh : IsIntervalMesh a b k pts) :
    IsFinitePartition (Set.range fun i : Fin k ↦ subIoc a b (pts i.castSucc) (pts i.succ)) := by
  obtain ⟨hmono, h0, hlast⟩ := hmesh
  refine ⟨Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact subIoc_mem_sigma0 (h0 ▸ hmono.monotone (Fin.zero_le i.castSucc))
      (hmono Fin.castSucc_lt_succ) (hlast ▸ hmono.monotone (Fin.le_last i.succ))
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, mem_subIoc_iff,
      Set.mem_univ, iff_true]
    classical
    let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun j ↦ x.1 ≤ pts j)
    have hS_ne : S.Nonempty :=
      ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast.symm ▸ x.2.2⟩⟩
    let j₀ := S.min' hS_ne
    have hj₀_le : x.1 ≤ pts j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hj₀_ne : j₀ ≠ 0 := fun heq ↦ by rw [heq, h0] at hj₀_le; linarith [x.2.1]
    obtain ⟨i, hi_eq⟩ := Fin.exists_succ_eq.mpr hj₀_ne
    refine ⟨i, ?_, hi_eq ▸ hj₀_le⟩
    by_contra! hle
    have hmin_le : j₀ ≤ i.castSucc :=
      Finset.min'_le S i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [← hi_eq] at hmin_le
    exact (lt_of_lt_of_le Fin.castSucc_lt_succ hmin_le).false
  · rintro A ⟨i, rfl⟩ B ⟨j, rfl⟩ hAB
    have hij : i ≠ j :=
      fun h ↦ hAB (congrArg (fun idx : Fin k ↦ subIoc a b (pts idx.castSucc) (pts idx.succ)) h)
    exact (mesh_subIoc_injective ⟨hmono, h0, hlast⟩).2 i j hij

/-- Decomposition system $\mathcal{H}_{\text{part}}^*$ of all finite half-open interval partitions
$\{(x_i, x_{i+1}] : 0 \le i < k\}$ of $(a, b]$ ($a < b$). -/
def intervalPartDecomp (a b : ℝ) (hab : a < b) : DecompSystem (Set.Ioc a b) where
  collections := {𝒟 : Set (Set (Set.Ioc a b)) |
    ∃ (k : ℕ) (_ : 0 < k) (pts : Fin (k + 1) → ℝ), IsIntervalMesh a b k pts ∧
      𝒟 = Set.range fun i : Fin k ↦ subIoc a b (pts i.castSucc) (pts i.succ)}
  nonempty' := by
    refine ⟨_, 1, Nat.one_pos, ![a, b], ⟨fun i j hij ↦ ?_, rfl, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij.ne rfl)
    · simpa using hab
    · exact False.elim (Nat.not_lt_zero _ hij)
    · exact False.elim (hij.ne rfl)
  subset_sigma0' := by
    rintro _ ⟨k, hk, pts, hmesh, rfl⟩
    exact (isFinitePartition_mesh hk hmesh).2.1

/-- Membership in `intervalPartDecomp a b hab`. -/
@[simp, grind =]
theorem mem_intervalPartDecomp_iff {a b : ℝ} (hab : a < b) {𝒟 : Set (Set (Set.Ioc a b))} :
    𝒟 ∈ intervalPartDecomp a b hab ↔
      ∃ (k : ℕ) (_ : 0 < k) (pts : Fin (k + 1) → ℝ), IsIntervalMesh a b k pts ∧
        𝒟 = Set.range fun i : Fin k ↦ subIoc a b (pts i.castSucc) (pts i.succ) := by rfl

/-- Every interval partition in `intervalPartDecomp a b hab` is a finite measurable partition in
`decompPart (Set.Ioc a b)`. -/
theorem intervalPartDecomp_subset_decompPart {a b : ℝ} (hab : a < b) :
    (intervalPartDecomp a b hab : Set (Set (Set (Set.Ioc a b)))) ⊆
      ((@decompPart (Set.Ioc a b) inferInstance ⟨⟨b, hab, le_rfl⟩⟩ :
          DecompSystem (Set.Ioc a b)) : Set (Set (Set (Set.Ioc a b)))) := by
  rintro 𝒟 ⟨k, hk, pts, hmesh, rfl⟩
  exact isFinitePartition_mesh hk hmesh

private noncomputable def stieltjesVal (G : ℝ → ℝ) {a b : ℝ} (D : Set (Set.Ioc a b)) : ℝ := by
  classical
  exact if D.Nonempty then
    G (sSup ((Subtype.val : Set.Ioc a b → ℝ) '' D)) -
      G (sInf ((Subtype.val : Set.Ioc a b → ℝ) '' D))
  else 0

private lemma sInf_sSup_image_mem_Icc {a b : ℝ} {D : Set (Set.Ioc a b)} (hne : D.Nonempty) :
    let E := (Subtype.val : Set.Ioc a b → ℝ) '' D
    sInf E ∈ Set.Icc a b ∧ sSup E ∈ Set.Icc a b ∧ sInf E ≤ sSup E := by
  intro E
  have hE_ne : E.Nonempty := hne.image _
  have hE_bddB : BddBelow E := ⟨a, by rintro _ ⟨x, -, rfl⟩; exact x.2.1.le⟩
  have hE_bddA : BddAbove E := ⟨b, by rintro _ ⟨x, -, rfl⟩; exact x.2.2⟩
  have ha_inf : a ≤ sInf E := le_csInf hE_ne (by rintro _ ⟨x, -, rfl⟩; exact x.2.1.le)
  have hsup_b : sSup E ≤ b := csSup_le hE_ne (by rintro _ ⟨x, -, rfl⟩; exact x.2.2)
  obtain ⟨y₀, hy₀⟩ := hE_ne
  have hinf_sup : sInf E ≤ sSup E := (csInf_le hE_bddB hy₀).trans (le_csSup hE_bddA hy₀)
  exact ⟨⟨ha_inf, hinf_sup.trans hsup_b⟩, ⟨ha_inf.trans hinf_sup, hsup_b⟩, hinf_sup⟩

private lemma stieltjesVal_nonneg {G : ℝ → ℝ} {a b : ℝ} (hG : MonotoneOn G (Set.Icc a b))
    (D : Set (Set.Ioc a b)) : 0 ≤ stieltjesVal G D := by
  classical
  dsimp only [stieltjesVal]
  split_ifs with hne
  · obtain ⟨hinf, hsup, hle⟩ := sInf_sSup_image_mem_Icc hne
    exact sub_nonneg.mpr (hG hinf hsup hle)
  · exact le_rfl

/-- Monotone measure $\mu_G$ on `Set.Ioc a b` induced by a function $G$ nondecreasing on $[a, b]$,
assigning $G(\sup D) - G(\inf D)$ to nonempty subsets $D \subseteq (a, b]$ and $0$ to
$\emptyset$. -/
noncomputable def stieltjesIntervalMeasure (G : ℝ → ℝ) (a b : ℝ) (_hab : a < b)
    (hG : MonotoneOn G (Set.Icc a b)) : MonotoneMeasure (Set.Ioc a b) where
  toFun := stieltjesVal G
  map_empty' := by classical simp [stieltjesVal]
  nonneg' D _ := stieltjesVal_nonneg hG D
  mono' C D _ _ hCD := by
    classical
    by_cases hC : C.Nonempty
    · have hD : D.Nonempty := hC.mono hCD
      dsimp only [stieltjesVal]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hC).elim, ite_eq_left_iff.mpr fun hd ↦ (hd hD).elim]
      obtain ⟨hinfC, hsupC, -⟩ := sInf_sSup_image_mem_Icc hC
      obtain ⟨hinfD, hsupD, -⟩ := sInf_sSup_image_mem_Icc hD
      have hED_bddB : BddBelow ((Subtype.val : Set.Ioc a b → ℝ) '' D) :=
        ⟨a, by rintro _ ⟨x, -, rfl⟩; exact x.2.1.le⟩
      have hED_bddA : BddAbove ((Subtype.val : Set.Ioc a b → ℝ) '' D) :=
        ⟨b, by rintro _ ⟨x, -, rfl⟩; exact x.2.2⟩
      have hG_sup := hG hsupC hsupD (csSup_le_csSup hED_bddA (hC.image _) (Set.image_mono hCD))
      have hG_inf := hG hinfD hinfC (csInf_le_csInf hED_bddB (hC.image _) (Set.image_mono hCD))
      linarith
    · have h0 : stieltjesVal G C = 0 := by
        dsimp only [stieltjesVal]; exact ite_eq_right_iff.mpr fun hc ↦ (hC hc).elim
      rw [h0]; exact stieltjesVal_nonneg hG D

/-- On any nonempty subset $D \subseteq (a, b]$, `stieltjesIntervalMeasure` evaluates to
$G(\sup D) - G(\inf D)$. -/
theorem stieltjesIntervalMeasure_of_nonempty (G : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hG : MonotoneOn G (Set.Icc a b)) {D : Set (Set.Ioc a b)} (hD : D.Nonempty) :
    stieltjesIntervalMeasure G a b hab hG D =
      G (sSup ((Subtype.val : Set.Ioc a b → ℝ) '' D)) -
        G (sInf ((Subtype.val : Set.Ioc a b → ℝ) '' D)) := by
  change stieltjesVal G D = _; dsimp only [stieltjesVal]
  classical exact ite_eq_left_iff.mpr fun h ↦ (h hD).elim

/-- Evaluation of `stieltjesIntervalMeasure` on a half-open subinterval $(u, v] \subseteq (a, b]$:
$\mu_G((u, v]) = G(v) - G(u)$. -/
@[simp, grind =]
theorem stieltjesIntervalMeasure_Ioc {G : ℝ → ℝ} {a b u v : ℝ} (hab : a < b)
    (hG : MonotoneOn G (Set.Icc a b)) (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    stieltjesIntervalMeasure G a b hab hG (subIoc a b u v) = G v - G u := by
  change stieltjesVal G (subIoc a b u v) = G v - G u
  dsimp only [stieltjesVal]
  have hmem := subIoc_mem_sigma0 hau huv hvb
  classical
  rw [ite_eq_left_iff.mpr fun h ↦ (h hmem.2).elim, image_val_subIoc hau hvb]
  have hsup : sSup (Set.Ioc u v) = v :=
    le_antisymm (csSup_le ⟨v, huv, le_rfl⟩ fun _ hx ↦ hx.2)
      (le_csSup ⟨v, fun _ hx ↦ hx.2⟩ ⟨huv, le_rfl⟩)
  have hinf : sInf (Set.Ioc u v) = u := by
    refine le_antisymm ?_ (le_csInf ⟨v, huv, le_rfl⟩ fun _ hx ↦ hx.1.le)
    by_contra! hlt
    let m := min ((u + sInf (Set.Ioc u v)) / 2) v
    have hle := csInf_le ⟨u, fun _ (hx : _ ∈ Set.Ioc u v) ↦ hx.1.le⟩
      (show m ∈ Set.Ioc u v from ⟨lt_min (by linarith) huv, min_le_right _ _⟩)
    linarith [min_le_left ((u + sInf (Set.Ioc u v)) / 2) v]
  rw [hsup, hinf]

private lemma sum_sub_telescope : ∀ (k : ℕ) (g : Fin (k + 1) → ℝ),
    (∑ i : Fin k, (g i.succ - g i.castSucc)) = g (Fin.last k) - g 0
  | 0, g => by simp
  | k + 1, g => by
    have hcomm : ∀ i : Fin k, (i.castSucc).succ = (i.succ).castSucc := fun _ ↦ rfl
    rw [Fin.sum_univ_castSucc]
    simp only [hcomm]
    rw [sum_sub_telescope k (fun j ↦ g j.castSucc)]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [Fin.castSucc_zero, hlast]
    ring

/-- The set of lower Darboux–Stieltjes mesh sums on $(a, b]$ is nonempty and bounded above. -/
theorem darbouxStieltjes_bddAbove {G : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hG : MonotoneOn G (Set.Icc a b)) (f : NonnegBddMeasFun (Set.Ioc a b)) :
    {s : ℝ | ∃ (k : ℕ) (_ : 0 < k) (pts : Fin (k + 1) → ℝ), IsIntervalMesh a b k pts ∧
      s = ∑ i : Fin k, (G (pts i.succ) - G (pts i.castSucc)) *
        sInf (f '' subIoc a b (pts i.castSucc) (pts i.succ))}.Nonempty ∧
    BddAbove {s : ℝ | ∃ (k : ℕ) (_ : 0 < k) (pts : Fin (k + 1) → ℝ), IsIntervalMesh a b k pts ∧
      s = ∑ i : Fin k, (G (pts i.succ) - G (pts i.castSucc)) *
        sInf (f '' subIoc a b (pts i.castSucc) (pts i.succ))} := by
  have hmesh1 : IsIntervalMesh a b 1 ![a, b] := by
    refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij.ne rfl)
    · simpa using hab
    · exact False.elim (Nat.not_lt_zero _ hij)
    · exact False.elim (hij.ne rfl)
  refine ⟨⟨_, 1, Nat.one_pos, ![a, b], hmesh1, rfl⟩, ?_⟩
  obtain ⟨M₀, hM₀⟩ := f.bddAbove_range
  let M := max M₀ 0
  refine ⟨(G b - G a) * M, ?_⟩
  rintro _ ⟨k, _, pts, ⟨hmono, h0, hlast⟩, rfl⟩
  calc
    ∑ i : Fin k, (G (pts i.succ) - G (pts i.castSucc)) *
        sInf (f '' subIoc a b (pts i.castSucc) (pts i.succ))
      ≤ ∑ i : Fin k, (G (pts i.succ) - G (pts i.castSucc)) * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hau : a ≤ pts i.castSucc := h0 ▸ hmono.monotone (Fin.zero_le i.castSucc)
        have huv : pts i.castSucc < pts i.succ := hmono Fin.castSucc_lt_succ
        have hvb : pts i.succ ≤ b := hlast ▸ hmono.monotone (Fin.le_last i.succ)
        obtain ⟨x₀, hx₀⟩ := (subIoc_mem_sigma0 hau huv hvb).2
        exact mul_le_mul_of_nonneg_left
          ((csInf_le (f.bddBelow_image _) ⟨x₀, hx₀, rfl⟩).trans
            ((hM₀ ⟨x₀, rfl⟩).trans (le_max_left M₀ 0)))
          (sub_nonneg.mpr (hG ⟨hau, huv.le.trans hvb⟩ ⟨hau.trans huv.le, hvb⟩ huv.le))
    _ = (∑ i : Fin k, (G (pts i.succ) - G (pts i.castSucc))) * M := by rw [Finset.sum_mul]
    _ = (G b - G a) * M := by
        rw [sum_sub_telescope k (fun j ↦ G (pts j)), h0, hlast]

/-- Lower Darboux–Stieltjes representation of `choquetSugenoOp` on `intervalPartDecomp a b hab`
with product kernel and `stieltjesIntervalMeasure`. -/
theorem choquetSugenoOp_intervalPartDecomp_stieltjes_eq {G : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hG : MonotoneOn G (Set.Icc a b)) (𝒜hat : CondAggFamily (Set.Ioc a b))
    (μhat : SignedSetFun (Set.Ioc a b)) (f : NonnegBddMeasFun (Set.Ioc a b))
    (hfin : ∀ ⦃𝒟 : Set (Set (Set.Ioc a b))⦄, 𝒟 ∈ intervalPartDecomp a b hab → 𝒟.Finite :=
      fun _ h ↦ by obtain ⟨_, _, _, _, rfl⟩ := mem_intervalPartDecomp_iff hab |>.mp h
                   exact Set.finite_range _) :
    choquetSugenoOp (intervalPartDecomp a b hab)
        (RelationFamily.diagonal (intervalPartDecomp a b hab) hfin)
        (fun x _ z _ ↦ x * z) (infFamily (Set.Ioc a b)) 𝒜hat
        (stieltjesIntervalMeasure G a b hab hG) μhat f =
      sSup {s : ℝ | ∃ (k : ℕ) (_ : 0 < k) (pts : Fin (k + 1) → ℝ), IsIntervalMesh a b k pts ∧
        s = ∑ i : Fin k, (G (pts i.succ) - G (pts i.castSucc)) *
          sInf (f '' subIoc a b (pts i.castSucc) (pts i.succ))} := by
  rw [choquetSugenoOp_diagonal_infFamily_eq]
  congr 1; ext s; simp only [Set.mem_range, Set.mem_ofPred]
  have hmesh_sum : ∀ (k : ℕ) (hk : 0 < k) (pts : Fin (k + 1) → ℝ)
      (hmesh : IsIntervalMesh a b k pts) (h𝒟 : (Set.range fun i : Fin k ↦
        subIoc a b (pts i.castSucc) (pts i.succ)) ∈ intervalPartDecomp a b hab),
      (∑ D ∈ (hfin h𝒟).toFinset,
          (infFamily (Set.Ioc a b)).eval D f * stieltjesIntervalMeasure G a b hab hG D) =
        ∑ i : Fin k, (G (pts i.succ) - G (pts i.castSucc)) *
          sInf (f '' subIoc a b (pts i.castSucc) (pts i.succ)) := by
    intro k _ pts hmesh h𝒟
    let I : Fin k → Set (Set.Ioc a b) := fun i ↦ subIoc a b (pts i.castSucc) (pts i.succ)
    have hto : (hfin h𝒟).toFinset = Finset.univ.image I := by ext D; simp [I]
    rw [hto, Finset.sum_image (fun i _ j _ hij ↦ (mesh_subIoc_injective hmesh).1 hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hmono, h0, hlast⟩ := hmesh
    have hau : a ≤ pts i.castSucc := h0 ▸ hmono.monotone (Fin.zero_le i.castSucc)
    have huv : pts i.castSucc < pts i.succ := hmono Fin.castSucc_lt_succ
    have hvb : pts i.succ ≤ b := hlast ▸ hmono.monotone (Fin.le_last i.succ)
    rw [infFamily_eval_of_mem (subIoc_mem_sigma0 hau huv hvb) f,
      stieltjesIntervalMeasure_Ioc hab hG hau huv hvb, mul_comm]
  constructor
  · rintro ⟨⟨𝒟, h𝒟⟩, rfl⟩
    obtain ⟨k, hk, pts, hmesh, hEq⟩ := (mem_intervalPartDecomp_iff hab).mp h𝒟
    subst hEq
    exact ⟨k, hk, pts, hmesh, hmesh_sum k hk pts hmesh h𝒟⟩
  · rintro ⟨k, hk, pts, hmesh, rfl⟩
    have h𝒟 : (Set.range fun i : Fin k ↦ subIoc a b (pts i.castSucc) (pts i.succ)) ∈
        intervalPartDecomp a b hab :=
      (mem_intervalPartDecomp_iff hab).mpr ⟨k, hk, pts, hmesh, rfl⟩
    exact ⟨⟨_, h𝒟⟩, hmesh_sum k hk pts hmesh h𝒟⟩

/-- Trivial partition decomposition system $\mathcal{H}_{\text{part}}^{**} = \{\{X\}\}$ on a
nonempty measurable space. -/
def decompUniv (X : Type*) [MeasurableSpace X] [Nonempty X] : DecompSystem X where
  collections := {{Set.univ}}
  nonempty' := Set.singleton_nonempty _
  subset_sigma0' := by rintro _ rfl D rfl; exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩

/-- Membership in `decompUniv X`. -/
@[simp, grind =]
theorem mem_decompUniv_iff {X : Type*} [MeasurableSpace X] [Nonempty X] {𝒟 : Set (Set X)} :
    𝒟 ∈ decompUniv X ↔ 𝒟 = {Set.univ} := by rfl

/-- Min-max integral specialization: on `decompUniv X` with product kernel and
$\mathscr{A}^{\inf}$, `choquetSugenoOp` equals $\mu(X) \cdot \inf_{x \in X} f(x)$. -/
theorem choquetSugenoOp_decompUniv_mul_eq {X : Type*} [MeasurableSpace X] [Nonempty X]
    (𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X)
    (hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ decompUniv X → 𝒟.Finite :=
      fun _ h ↦ (mem_decompUniv_iff.mp h) ▸ Set.finite_singleton _) :
    choquetSugenoOp (decompUniv X) (RelationFamily.diagonal (decompUniv X) hfin)
        (fun x _ z _ ↦ x * z) (infFamily X) 𝒜hat μ μhat f =
      μ Set.univ * sInf (f '' Set.univ) := by
  rw [choquetSugenoOp_diagonal_infFamily_eq]
  have hmem : ({Set.univ} : Set (Set X)) ∈ decompUniv X := mem_decompUniv_iff.mpr rfl
  have hval : ∑ D ∈ (hfin hmem).toFinset, (infFamily X).eval D f * μ D =
      μ Set.univ * sInf (f '' Set.univ) := by
    have hto : (hfin hmem).toFinset = {Set.univ} := by ext D; simp
    rw [hto, Finset.sum_singleton,
      infFamily_eval_of_mem ⟨MeasurableSet.univ, Set.univ_nonempty⟩ f, mul_comm]
  have hrange : (Set.range fun 𝒟 : decompUniv X ↦
      ∑ D ∈ (hfin 𝒟.2).toFinset, (infFamily X).eval D f * μ D) =
        {μ Set.univ * sInf (f '' Set.univ)} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ hy ▸ ⟨⟨{Set.univ}, hmem⟩, hval⟩⟩
    rintro ⟨⟨𝒟, h𝒟⟩, rfl⟩
    have hEq := mem_decompUniv_iff.mp h𝒟; subst hEq; exact hval
  rw [hrange, csSup_singleton]

/-! ### $\mathrm{F}$-decomposition integral, Pan-integral, and `Fin 3` counterexample -/

/-- Set of admissible sub-decomposition sums defining `fDecompIntegral`. -/
def fDecompIntegralSet {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (ℋ : DecompSystem X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    Set ℝ :=
  {s : ℝ | ∃ 𝒟 ∈ ℋ, ∃ hfin : 𝒟.Finite, ∃ a : Set X → ℝ,
    (∀ D ∈ 𝒟, 0 ≤ a D) ∧
    (∀ x : X, ∑ D ∈ hfin.toFinset, D.indicator (fun _ ↦ a D) x ≤ f x) ∧
    s = ∑ D ∈ hfin.toFinset, F (a D) (μ D)}

/-- Definitional unfolding of `fDecompIntegralSet`. -/
theorem fDecompIntegralSet_def {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (ℋ : DecompSystem X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fDecompIntegralSet F ℋ μ f =
      {s : ℝ | ∃ 𝒟 ∈ ℋ, ∃ hfin : 𝒟.Finite, ∃ a : Set X → ℝ,
        (∀ D ∈ 𝒟, 0 ≤ a D) ∧
        (∀ x : X, ∑ D ∈ hfin.toFinset, D.indicator (fun _ ↦ a D) x ≤ f x) ∧
        s = ∑ D ∈ hfin.toFinset, F (a D) (μ D)} := by rfl

/-- The $\mathrm{F}$-decomposition integral
$\mathcal{I}^{\mathrm{F}}_{\mathcal{H}, \mu}(f) =
\sup \{\sum_{D \in \mathcal{D}} \mathrm{F}(a_D, \mu(D)) :
\sum_{D \in \mathcal{D}} a_D \mathbf{1}_D \le f,\; \mathcal{D} \in \mathcal{H}\}$. -/
noncomputable def fDecompIntegral {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (ℋ : DecompSystem X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  sSup (fDecompIntegralSet F ℋ μ f)

/-- Definitional unfolding of `fDecompIntegral`. -/
theorem fDecompIntegral_def {X : Type*} [MeasurableSpace X]
    (F : ℝ → ℝ → ℝ) (ℋ : DecompSystem X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    fDecompIntegral F ℋ μ f =
      sSup {s : ℝ | ∃ 𝒟 ∈ ℋ, ∃ hfin : 𝒟.Finite, ∃ a : Set X → ℝ,
        (∀ D ∈ 𝒟, 0 ≤ a D) ∧
        (∀ x : X, ∑ D ∈ hfin.toFinset, D.indicator (fun _ ↦ a D) x ≤ f x) ∧
        s = ∑ D ∈ hfin.toFinset, F (a D) (μ D)} := by rfl

/-- The Pan-integral $\mathcal{I}^{\cdot}_{\mathcal{H}, \mu}(f)$ associated with standard addition
and multiplication. -/
noncomputable def panIntegral {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  fDecompIntegral (· * ·) ℋ μ f

/-- Definitional unfolding of `panIntegral`. -/
theorem panIntegral_def {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    panIntegral ℋ μ f = fDecompIntegral (· * ·) ℋ μ f := by rfl

/-- On any finite space `X`, `fDecompIntegralSet F ℋ μ f` is nonempty and bounded above whenever
$\mathrm{F}$ is nondecreasing on $[0, \infty)^2$. -/
theorem fDecompIntegral_bddAbove_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    {F : ℝ → ℝ → ℝ}
    (hF_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → F x₁ z₁ ≤ F x₂ z₂)
    (ℋ : DecompSystem X) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    (fDecompIntegralSet F ℋ μ f).Nonempty ∧ BddAbove (fDecompIntegralSet F ℋ μ f) := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [fDecompIntegralSet_def]
  obtain ⟨𝒟₀, h𝒟₀⟩ := ℋ.nonempty
  refine ⟨⟨_, 𝒟₀, h𝒟₀, Set.toFinite 𝒟₀, fun _ ↦ 0, fun _ _ ↦ le_rfl,
    fun x ↦ by simp [f.nonneg x], rfl⟩, ?_⟩
  obtain ⟨M₀, hM₀⟩ := f.bddAbove_range
  let M := max M₀ 0
  let B := max (F M (μ Set.univ)) 0
  refine ⟨(Fintype.card (Set X) : ℝ) * B, ?_⟩
  rintro _ ⟨𝒟, h𝒟, hfin, a, ha0, hale, rfl⟩
  have hterm_le : ∀ D ∈ hfin.toFinset, F (a D) (μ D) ≤ B := by
    intro D hD_mem
    have hD : D ∈ 𝒟 := hfin.mem_toFinset.mp hD_mem
    have hD_sig := ℋ.mem_sigma0 h𝒟 hD
    obtain ⟨x₀, hx₀⟩ := hD_sig.2
    have hsingle : D.indicator (fun _ ↦ a D) x₀ ≤
        ∑ E ∈ hfin.toFinset, E.indicator (fun _ ↦ a E) x₀ := by
      refine Finset.single_le_sum (f := fun E : Set X ↦ E.indicator (fun _ ↦ a E) x₀)
        (fun E hE ↦ ?_) hD_mem
      classical
      by_cases hxE : x₀ ∈ E
      · simp [Set.indicator_of_mem hxE, ha0 E (hfin.mem_toFinset.mp hE)]
      · simp [Set.indicator_of_notMem hxE]
    rw [Set.indicator_of_mem hx₀] at hsingle
    have haD_le : a D ≤ M :=
      (hsingle.trans (hale x₀)).trans ((hM₀ ⟨x₀, rfl⟩).trans (le_max_left M₀ 0))
    exact (hF_mono (ha0 D hD) haD_le (μ.nonneg hD_sig.1)
      (μ.mono hD_sig.1 MeasurableSet.univ (Set.subset_univ D))).trans (le_max_left _ 0)
  calc
    ∑ D ∈ hfin.toFinset, F (a D) (μ D)
      ≤ ∑ _D ∈ hfin.toFinset, B := Finset.sum_le_sum hterm_le
    _ = (hfin.toFinset.card : ℝ) * B := by simp
    _ ≤ (Fintype.card (Set X) : ℝ) * B :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (le_max_right _ 0)

private lemma decompPart_cofinal_fDecompIntegral {X : Type*} [MeasurableSpace X] [Nonempty X]
    {F : ℝ → ℝ → ℝ}
    (hF_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → F x₁ z₁ ≤ F x₂ z₂)
    (𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    ((choquetSugenoTerm (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
        (fun x _ z _ ↦ F x z) (infFamily X) 𝒜hat μ μhat f) ''
      (decompPart X : Set (Set (Set X)))) ⊆ fDecompIntegralSet F (decompPart X) μ f ∧
    ∀ s ∈ fDecompIntegralSet F (decompPart X) μ f,
      ∃ P ∈ decompPart X, s ≤
        choquetSugenoTerm (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
          (fun x _ z _ ↦ F x z) (infFamily X) 𝒜hat μ μhat f P := by
  rw [fDecompIntegralSet_def]
  have hterm_eq : ∀ {P : Set (Set X)} (hP : P ∈ decompPart X),
      choquetSugenoTerm (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
          (fun x _ z _ ↦ F x z) (infFamily X) 𝒜hat μ μhat f P =
        ∑ D ∈ hP.1.toFinset, F ((infFamily X).eval D f) (μ D) := fun {P} hP ↦ by
    rw [choquetSugenoTerm_def, RelationFamily.diagonal_rel_eq (decompPart X) (fun _ h ↦ h.1) hP,
      Finset.sum_image]
    intro A _ B _ hAB; exact congrArg Prod.fst hAB
  refine ⟨?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    refine ⟨P, hP, hP.1, fun D ↦ (infFamily X).eval D f,
      fun D _ ↦ (infFamily X).eval_nonneg D f, fun x ↦ ?_, hterm_eq hP⟩
    obtain ⟨D₀, hD₀P, hxD₀⟩ := Set.mem_sUnion.mp (hP.2.2.1.symm ▸ Set.mem_univ x)
    have hsum_eq : ∑ D ∈ hP.1.toFinset, D.indicator (fun _ ↦ (infFamily X).eval D f) x =
        (infFamily X).eval D₀ f := by
      rw [Finset.sum_eq_single D₀]
      · exact Set.indicator_of_mem hxD₀ _
      · intro D hD_mem hD_ne
        exact Set.indicator_of_notMem
          (Set.disjoint_right.mp (hP.2.2.2 (hP.1.mem_toFinset.mp hD_mem) hD₀P hD_ne) hxD₀) _
      · exact fun hnot ↦ (hnot (hP.1.mem_toFinset.mpr hD₀P)).elim
    rw [hsum_eq, infFamily_eval_of_mem (hP.2.1 hD₀P) f]
    exact csInf_le (f.bddBelow_image D₀) ⟨x, hxD₀, rfl⟩
  · rintro _ ⟨P, hP, hfin, a, ha0, hale, rfl⟩
    refine ⟨P, hP, ?_⟩
    rw [hterm_eq hP]
    have hfin_eq : hfin.toFinset = hP.1.toFinset := rfl
    rw [← hfin_eq]
    refine Finset.sum_le_sum fun D₀ hD₀_mem ↦ ?_
    have hD₀P : D₀ ∈ P := hfin.mem_toFinset.mp hD₀_mem
    have hD₀_sig := hP.2.1 hD₀P
    refine hF_mono (ha0 D₀ hD₀P) ?_ (μ.nonneg hD₀_sig.1) le_rfl
    rw [infFamily_eval_of_mem hD₀_sig f]
    refine le_csInf (hD₀_sig.2.image f) ?_
    rintro _ ⟨x, hxD₀, rfl⟩
    have hsum_eq : ∑ D ∈ hfin.toFinset, D.indicator (fun _ ↦ a D) x = a D₀ := by
      rw [Finset.sum_eq_single D₀]
      · exact Set.indicator_of_mem hxD₀ _
      · intro D hD_mem hD_ne
        exact Set.indicator_of_notMem
          (Set.disjoint_right.mp (hP.2.2.2 (hfin.mem_toFinset.mp hD_mem) hD₀P hD_ne) hxD₀) _
      · exact fun hnot ↦ (hnot hD₀_mem).elim
    linarith [hale x]

/-- Coincidence of `choquetSugenoOp` on `decompPart X` with `fDecompIntegral` on any nonempty
measurable space whenever the partition collection sums are bounded above. -/
theorem choquetSugenoOp_decompPart_eq_fDecompIntegral_of_bddAbove {X : Type*}
    [MeasurableSpace X] [Nonempty X] {F : ℝ → ℝ → ℝ}
    (hF_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → F x₁ z₁ ≤ F x₂ z₂)
    (𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X)
    (hbdd : BddAbove ((choquetSugenoTerm
      (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
      (fun x _ z _ ↦ F x z) (infFamily X) 𝒜hat μ μhat f) ''
      (decompPart X : Set (Set (Set X))))) :
    BddAbove (fDecompIntegralSet F (decompPart X) μ f) ∧
      choquetSugenoOp (decompPart X) (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
          (fun x _ z _ ↦ F x z) (infFamily X) 𝒜hat μ μhat f =
        fDecompIntegral F (decompPart X) μ f := by
  obtain ⟨hsub, hcof⟩ := decompPart_cofinal_fDecompIntegral hF_mono 𝒜hat μ μhat f
  obtain ⟨B, hB⟩ := hbdd
  have hbdd₂ : BddAbove (fDecompIntegralSet F (decompPart X) μ f) :=
    ⟨B, fun s hs ↦ let ⟨P, hP, hsP⟩ := hcof s hs; hsP.trans (hB ⟨P, hP, rfl⟩)⟩
  have hS₁_ne : ((choquetSugenoTerm
      (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
      (fun x _ z _ ↦ F x z) (infFamily X) 𝒜hat μ μhat f) ''
      (decompPart X : Set (Set (Set X)))).Nonempty := (decompPart X).nonempty.image _
  refine ⟨hbdd₂, ?_⟩
  rw [choquetSugenoOp_def, fDecompIntegral_def, ← fDecompIntegralSet_def]
  refine le_antisymm (csSup_le_csSup hbdd₂ hS₁_ne hsub)
    (csSup_le (hS₁_ne.mono hsub) fun s hs ↦ ?_)
  obtain ⟨P, hP, hsP⟩ := hcof s hs
  exact hsP.trans (le_csSup ⟨B, hB⟩ ⟨P, hP, rfl⟩)

/-- Unconditional coincidence of `choquetSugenoOp` on `decompPart X` with `fDecompIntegral` on
any nonempty finite measurable space, for every binary function $\mathrm{F}$ nondecreasing on
$[0, \infty)^2$. -/
theorem choquetSugenoOp_decompPart_eq_fDecompIntegral {X : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] {F : ℝ → ℝ → ℝ}
    (hF_mono : ∀ ⦃x₁ x₂ z₁ z₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z₁ → z₁ ≤ z₂ → F x₁ z₁ ≤ F x₂ z₂)
    (𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    choquetSugenoOp (decompPart X) (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
        (fun x _ z _ ↦ F x z) (infFamily X) 𝒜hat μ μhat f =
      fDecompIntegral F (decompPart X) μ f :=
  (choquetSugenoOp_decompPart_eq_fDecompIntegral_of_bddAbove hF_mono 𝒜hat μ μhat f
    (choquetSugenoTerm_bddAbove_of_finite _ _ _ _ _ _ _)).2

/-- Pan-integral coincidence on `decompPart X` for any nonempty finite measurable space. -/
theorem choquetSugenoOp_decompPart_mul_eq_panIntegral {X : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] (𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    choquetSugenoOp (decompPart X) (RelationFamily.diagonal (decompPart X) (fun _ h ↦ h.1))
        (fun x _ z _ ↦ x * z) (infFamily X) 𝒜hat μ μhat f =
      panIntegral (decompPart X) μ f := by
  rw [panIntegral_def]
  exact choquetSugenoOp_decompPart_eq_fDecompIntegral
    (fun _ _ _ _ hx₁ hx hz₁ hz ↦ mul_le_mul hx hz hz₁ (hx₁.trans hx)) 𝒜hat μ μhat f

/-- First set $D_1 = \{0\}$ in the three-point non-partition counterexample. -/
def ex35Set1 : Set (Fin 3) := {0}

/-- Definitional unfolding of `ex35Set1`. -/
theorem ex35Set1_def : ex35Set1 = {0} := by rfl

/-- Second set $D_2 = \{0, 2\}$ in the three-point non-partition counterexample. -/
def ex35Set2 : Set (Fin 3) := {0, 2}

/-- Definitional unfolding of `ex35Set2`. -/
theorem ex35Set2_def : ex35Set2 = {0, 2} := by rfl

/-- Third set $D_3 = X$ in the three-point non-partition counterexample. -/
def ex35Set3 : Set (Fin 3) := Set.univ

/-- Definitional unfolding of `ex35Set3`. -/
theorem ex35Set3_def : ex35Set3 = Set.univ := by rfl

private lemma ex35_sets_pairwise_ne :
    ex35Set1 ≠ ex35Set2 ∧ ex35Set1 ≠ ex35Set3 ∧ ex35Set2 ≠ ex35Set3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (2 : Fin 3) ∈ ex35Set1 := h ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 2)
    simp [ex35Set1] at this
  · have : (1 : Fin 3) ∈ ex35Set1 := h ▸ Set.mem_univ 1
    simp [ex35Set1] at this
  · have : (1 : Fin 3) ∈ ex35Set2 := h ▸ Set.mem_univ 1
    simp [ex35Set2] at this

/-- Non-partition decomposition system $\mathcal{H} = \{\{D_1, D_2, D_3\}\}$ on `Fin 3`. -/
def ex35Decomp : DecompSystem (Fin 3) where
  collections := {{ex35Set1, ex35Set2, ex35Set3}}
  nonempty' := Set.singleton_nonempty _
  subset_sigma0' := by
    rintro _ rfl D (rfl | rfl | rfl)
    · exact ⟨MeasurableSet.of_discrete, ⟨0, Set.mem_singleton 0⟩⟩
    · exact ⟨MeasurableSet.of_discrete, ⟨0, by simp [ex35Set2]⟩⟩
    · exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩

/-- Membership in `ex35Decomp`. -/
@[simp, grind =]
theorem mem_ex35Decomp_iff {𝒟 : Set (Set (Fin 3))} :
    𝒟 ∈ ex35Decomp ↔ 𝒟 = {ex35Set1, ex35Set2, ex35Set3} := by rfl

/-- `ex35Decomp` is distinct from `decompPart (Fin 3)` since $D_1 \cap D_2 \neq \emptyset$. -/
theorem ex35Decomp_ne_decompPart : ex35Decomp ≠ decompPart (Fin 3) := by
  intro heq
  have hmem : ({ex35Set1, ex35Set2, ex35Set3} : Set (Set (Fin 3))) ∈ decompPart (Fin 3) :=
    heq ▸ mem_ex35Decomp_iff.mpr rfl
  have hdisj : Disjoint ex35Set1 ex35Set2 :=
    hmem.2.2.2 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      ex35_sets_pairwise_ne.1
  exact Set.disjoint_left.mp hdisj (show (0 : Fin 3) ∈ ex35Set1 from Set.mem_singleton 0)
    (show (0 : Fin 3) ∈ ex35Set2 from Set.mem_insert 0 {2})

private noncomputable def ex35Val (C : Set (Fin 3)) : ℝ := by
  classical exact if C.Nonempty then 1 else 0

/-- Indicator capacity $\mu(C) = 1$ for $C \neq \emptyset$ and $\mu(\emptyset) = 0$ on `Fin 3`. -/
noncomputable def ex35Measure : MonotoneMeasure (Fin 3) where
  toFun := ex35Val
  map_empty' := by classical simp [ex35Val]
  nonneg' C _ := by classical dsimp [ex35Val]; split_ifs <;> norm_num
  mono' C D _ _ hCD := by
    classical dsimp [ex35Val]; by_cases hC : C.Nonempty
    · simp [hC, hC.mono hCD]
    · simp [hC]; split_ifs <;> norm_num

/-- `ex35Measure` assigns mass `1` to every nonempty subset of `Fin 3`. -/
theorem ex35Measure_of_nonempty (C : Set (Fin 3)) (hC : C.Nonempty) : ex35Measure C = 1 := by
  change ex35Val C = 1; dsimp only [ex35Val]
  classical exact ite_eq_left_iff.mpr fun h ↦ (h hC).elim

/-- Nonnegative function $f = (2/5, 1/5, 3/10)$ on `Fin 3`. -/
noncomputable def ex35Fun : NonnegBddMeasFun (Fin 3) :=
  NonnegBddMeasFun.ofFinite ![2 / 5, 1 / 5, 3 / 10] (fun i ↦ by fin_cases i <;> norm_num)

/-- Evaluation of `ex35Fun`. -/
@[simp, grind =]
theorem ex35Fun_apply (i : Fin 3) :
    ex35Fun i = (![2 / 5, 1 / 5, 3 / 10] : Fin 3 → ℝ) i := by rfl

/-- On `ex35Decomp`, `choquetSugenoOp` with product kernel and $\mathscr{A}^{\inf}$ equals
$9 / 10$. -/
theorem ex35_choquetSugenoOp_eq (𝒜hat : CondAggFamily (Fin 3)) (μhat : SignedSetFun (Fin 3))
    (hfin : ∀ ⦃𝒟 : Set (Set (Fin 3))⦄, 𝒟 ∈ ex35Decomp → 𝒟.Finite :=
      fun _ _ ↦ Set.toFinite _) :
    choquetSugenoOp ex35Decomp (RelationFamily.diagonal ex35Decomp hfin)
        (fun x _ z _ ↦ x * z) (infFamily (Fin 3)) 𝒜hat ex35Measure μhat ex35Fun = 9 / 10 := by
  rw [choquetSugenoOp_diagonal_infFamily_eq]
  obtain ⟨hne12, hne13, hne23⟩ := ex35_sets_pairwise_ne
  have hmem : ({ex35Set1, ex35Set2, ex35Set3} : Set (Set (Fin 3))) ∈ ex35Decomp :=
    mem_ex35Decomp_iff.mpr rfl
  have hinf1 : (infFamily (Fin 3)).eval ex35Set1 ex35Fun = 2 / 5 := by
    have heq : ex35Set1 = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by ext x; simp [ex35Set1]
    rw [heq, infFamily_eval_finset {0} (Finset.singleton_nonempty 0)]; simp [ex35Fun_apply]
  have hinf2 : (infFamily (Fin 3)).eval ex35Set2 ex35Fun = 3 / 10 := by
    have heq : ex35Set2 = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by ext x; simp [ex35Set2]
    rw [heq, infFamily_eval_finset {0, 2} (by simp)]
    norm_num [Finset.inf'_insert, Finset.inf'_singleton, ex35Fun_apply]
  have hinf3 : (infFamily (Fin 3)).eval ex35Set3 ex35Fun = 1 / 5 := by
    have heq : ex35Set3 = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
      ext x; simp [ex35Set3]
    rw [heq, infFamily_eval_finset Finset.univ Finset.univ_nonempty]
    have huniv_eq : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    simp only [huniv_eq]; norm_num [Finset.inf'_insert, Finset.inf'_singleton, ex35Fun_apply]
  have hval : ∑ D ∈ (hfin hmem).toFinset, (infFamily (Fin 3)).eval D ex35Fun * ex35Measure D =
      9 / 10 := by
    classical
    have hto : (hfin hmem).toFinset = {ex35Set1, ex35Set2, ex35Set3} := by ext D; simp
    rw [hto, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton, hinf1, hinf2, hinf3,
      ex35Measure_of_nonempty ex35Set1 ⟨0, Set.mem_singleton 0⟩,
      ex35Measure_of_nonempty ex35Set2 ⟨0, Set.mem_insert 0 {2}⟩,
      ex35Measure_of_nonempty ex35Set3 ⟨0, Set.mem_univ 0⟩]; norm_num
  have hrange : (Set.range fun 𝒟 : ex35Decomp ↦
      ∑ D ∈ (hfin 𝒟.2).toFinset, (infFamily (Fin 3)).eval D ex35Fun * ex35Measure D) =
        {9 / 10} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ hy ▸ ⟨⟨_, hmem⟩, hval⟩⟩
    rintro ⟨⟨𝒟, h𝒟⟩, rfl⟩; have hEq := mem_ex35Decomp_iff.mp h𝒟; subst hEq; exact hval
  rw [hrange, csSup_singleton]

/-- On `ex35Decomp`, the admissible sub-decomposition sums are bounded above and
`fDecompIntegral (· * ·) ex35Decomp ex35Measure ex35Fun = 2 / 5` ($\le f(0)$). -/
theorem ex35_fDecompIntegral_eq :
    BddAbove (fDecompIntegralSet (· * ·) ex35Decomp ex35Measure ex35Fun) ∧
      fDecompIntegral (· * ·) ex35Decomp ex35Measure ex35Fun = 2 / 5 ∧
      fDecompIntegral (· * ·) ex35Decomp ex35Measure ex35Fun ≤ ex35Fun 0 := by
  have hbdd := (fDecompIntegral_bddAbove_of_finite
    (fun _ _ _ _ hx₁ hx hz₁ hz ↦ mul_le_mul hx hz hz₁ (hx₁.trans hx))
    ex35Decomp ex35Measure ex35Fun).2
  obtain ⟨hne12, hne13, hne23⟩ := ex35_sets_pairwise_ne
  have hμ1 := ex35Measure_of_nonempty ex35Set1 ⟨0, Set.mem_singleton 0⟩
  have hμ2 := ex35Measure_of_nonempty ex35Set2 ⟨0, Set.mem_insert 0 {2}⟩
  have hμ3 := ex35Measure_of_nonempty ex35Set3 ⟨0, Set.mem_univ 0⟩
  have heq : fDecompIntegral (· * ·) ex35Decomp ex35Measure ex35Fun = 2 / 5 := by
    rw [fDecompIntegral_def, ← fDecompIntegralSet_def]
    have hmem25 : (2 / 5 : ℝ) ∈ fDecompIntegralSet (· * ·) ex35Decomp ex35Measure ex35Fun := by
      rw [fDecompIntegralSet_def]; classical
      let 𝒟₀ : Set (Set (Fin 3)) := {ex35Set1, ex35Set2, ex35Set3}
      have hfin₀ : 𝒟₀.Finite := Set.toFinite 𝒟₀
      let a : Set (Fin 3) → ℝ := fun D ↦ if D = ex35Set1 then 2 / 5 else 0
      have ha1 : a ex35Set1 = 2 / 5 := by simp [a]
      have ha2 : a ex35Set2 = 0 := ite_eq_right_iff.mpr fun h ↦ (hne12 h.symm).elim
      have ha3 : a ex35Set3 = 0 := ite_eq_right_iff.mpr fun h ↦ (hne13 h.symm).elim
      have hto : hfin₀.toFinset = {ex35Set1, ex35Set2, ex35Set3} := by ext D; simp [𝒟₀]
      refine ⟨𝒟₀, mem_ex35Decomp_iff.mpr rfl, hfin₀, a, ?_, ?_, ?_⟩
      · intro D _; dsimp [a]; split_ifs <;> norm_num
      · intro x
        rw [hto, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
          Finset.sum_singleton, ha1, ha2, ha3]
        simp only [Set.indicator_apply, ite_self, add_zero]
        fin_cases x <;> norm_num [ex35Set1, ex35Fun_apply, Set.indicator_of_mem,
          Set.indicator_of_notMem]
      · rw [hto, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
          Finset.sum_singleton, ha1, ha2, ha3, hμ1, hμ2, hμ3]; norm_num
    refine le_antisymm (csSup_le ⟨2 / 5, hmem25⟩ ?_) (le_csSup hbdd hmem25)
    rw [fDecompIntegralSet_def]
    rintro _ ⟨𝒟, h𝒟, hfin, a, -, hale, rfl⟩
    have hEq := mem_ex35Decomp_iff.mp h𝒟; subst hEq; classical
    have hto : hfin.toFinset = {ex35Set1, ex35Set2, ex35Set3} := by ext D; simp
    have hx0 := hale 0
    rw [hto, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton] at hx0 ⊢
    have hm1 : (0 : Fin 3) ∈ ex35Set1 := Set.mem_singleton 0
    have hm2 : (0 : Fin 3) ∈ ex35Set2 := Set.mem_insert 0 {2}
    have hm3 : (0 : Fin 3) ∈ ex35Set3 := Set.mem_univ 0
    rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hm3,
      ex35Fun_apply] at hx0
    rw [hμ1, hμ2, hμ3]; simp only [Matrix.cons_val_zero] at hx0; linarith
  refine ⟨hbdd, heq, ?_⟩
  rw [heq, ex35Fun_apply]; norm_num

/-- Strict inequality $\mathcal{I}^{\cdot}_{\mathcal{H}, \mu}(f) <
\mathrm{CS}^{\cdot}_{\mathcal{H}, \mathscr{A}^{\inf}}(f, \mu)$ on `Fin 3` when
$\mathcal{H} \neq \mathcal{H}_{\text{part}}$, showing that the partition hypothesis is
essential. -/
theorem ex35_fDecompIntegral_lt_choquetSugenoOp (𝒜hat : CondAggFamily (Fin 3))
    (μhat : SignedSetFun (Fin 3))
    (hfin : ∀ ⦃𝒟 : Set (Set (Fin 3))⦄, 𝒟 ∈ ex35Decomp → 𝒟.Finite :=
      fun _ _ ↦ Set.toFinite _) :
    fDecompIntegral (· * ·) ex35Decomp ex35Measure ex35Fun <
      choquetSugenoOp ex35Decomp (RelationFamily.diagonal ex35Decomp hfin)
        (fun x _ z _ ↦ x * z) (infFamily (Fin 3)) 𝒜hat ex35Measure μhat ex35Fun := by
  rw [ex35_fDecompIntegral_eq.2.1, ex35_choquetSugenoOp_eq 𝒜hat μhat hfin]; norm_num

end Papers.arxiv_2102_00064
