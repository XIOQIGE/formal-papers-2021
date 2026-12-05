module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Leitner, Ivana Ljubić, Michele
   Monaci, Markus Sinnl, Kübra Tanınmış, "An Exact Method for Fortification Games",
   arXiv:2111.13400, https://arxiv.org/abs/2111.13400, DOI:
   https://doi.org/10.1016/j.ejor.2022.10.038. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2111_13400.Separation
public import Papers.arxiv_2111_13400.Strengthening
import Mathlib.Topology.Algebra.Ring.Real
/-!
# Three-Level 0-1 Fortification Games: Algorithmic Details and Cut Generation
Algorithmic procedures and separation enhancements from Section 2.4 (`lines 684–687`) and
Section 3 (*Algorithmic Details for an Efficient Implementation*, `lines 711–910`) of Markus
Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, and Kübra Tanınmış, *An Exact Method for
Fortification Games* (`arXiv:2111.13400v2`, `main_v2.tex`).
## Main declarations
- **Lifted separation equality closure**: `FortificationGame.liftedSepOptVal_eq_fortVal_of_le`.
- **Algorithm 1 (`InitialFortificationCuts`)**: `FortificationGame.greedyCandSet`,
  `FortificationGame.IsRatioMax`, `FortificationGame.isRatioMax_iff_div`,
  `FortificationGame.InitialCutStep`, `FortificationGame.InitialCutChain`,
  `FortificationGame.InitialCutRun`, `FortificationGame.InitialCutRun.step_bound`,
  `FortificationGame.InitialCutRun.mem_interdictSet`,
  `FortificationGame.InitialCutRun.fortCut_valid`, `FortificationGame.exists_initialCutRun`,
  `FortificationGame.initialCut_invalid_without_budget_guard`.
- **Algorithm 2 (`GreedyInterdiction`)**: `FortificationGame.greedySepCandSet`,
  `FortificationGame.IsSepRatioMax`, `FortificationGame.isSepRatioMax_iff_div`,
  `FortificationGame.GreedySepStep`, `FortificationGame.GreedySepChain`,
  `FortificationGame.GreedySepRun`, `FortificationGame.GreedySepRun.step_bound`,
  `FortificationGame.GreedySepRun.mem_interdictSetAt`,
  `FortificationGame.GreedySepRun.violated_fortCut`, `FortificationGame.exists_greedySepRun`,
  `FortificationGame.VerbatimGreedySepStep`, `FortificationGame.VerbatimGreedySepChain`,
  `FortificationGame.VerbatimGreedySepRun`,
  `FortificationGame.twoAssetKnapsackGame_greedyInterdiction_verbatim_not_mem_interdictSetAt`.
- **Solution limit, cutoff, and stored cuts**:
  `FortificationGame.interdictVal_ge_of_mem_sepFeasible`,
  `FortificationGame.violated_fortCut_of_mem_sepFeasible_gt`,
  `FortificationGame.sepCutoffFeasible`, `FortificationGame.liftedSepCutoffFeasible`,
  `FortificationGame.violated_fortCut_of_mem_sepCutoffFeasible`,
  `FortificationGame.violated_fortCut_of_mem_liftedSepCutoffFeasible`,
  `FortificationGame.fortVal_lt_of_sepCutoffFeasible_empty`,
  `FortificationGame.fortVal_lt_of_liftedSepCutoffFeasible_empty`,
  `FortificationGame.fortVal_le_of_sepCutoffFeasible_empty_int`,
  `FortificationGame.fortVal_le_of_liftedSepCutoffFeasible_empty_int`,
  `FortificationGame.sepFeasibleSubset`, `FortificationGame.sepFeasible_subset_sepFeasibleSubset`,
  `FortificationGame.fortVal_le_sSup_sepFeasibleSubset`.
- **Algorithm 3 (`EnumerativeStrengthening`)**:
  `FortificationGame.exists_isMinOn_enumStrengtheningCoeff`,
  `FortificationGame.isEnumCoeffCond_of_exists_recourse`,
  `FortificationGame.interdictVal_sub_fortDrop_le_sub_recourseMinNoInterdict`,
  `FortificationGame.EnumWhileStep`, `FortificationGame.enumWhileAux`,
  `FortificationGame.enumWhileLoop`, `FortificationGame.enumWhileLoop_step_of_cond`,
  `FortificationGame.enumWhileLoop_mono`, `FortificationGame.enumWhileLoop_le_deprecCost`,
  `FortificationGame.sum_enumWhileLoop_ge`, `FortificationGame.enumStrengthenAux`,
  `FortificationGame.enumStrengthenList`, `FortificationGame.enumStrengthenList_bounds`,
  `FortificationGame.enumStrengthenList_isEnumStrengtheningCoeff`,
  `FortificationGame.enumStrengthenList_isEnumStrengtheningCoeff_of_fortifiable`.
- **Witness verification**: `FortificationGame.twoAssetKnapsackGame_algorithms_witness`.
## Source correspondence

Covers `main_v2.tex`: Section 2.4 (`lines 684–687`), Section 3.1
(`\label{alg:InitialCuts}`, lines 753–775), Section 3.2 (`\label{section:separationProcedure}`,
`\label{alg:GreedyInterdiction}`, `lines 781–854`), and Section 3.3
(`\label{section:lifting details}`, `\label{alg:EnumLift}`, lines 856–910). Ratios `d_i / g_i` and
`d_i (1 - w^*_i) / g_i` are expressed by cross-multiplication (`IsRatioMax`, `IsSepRatioMax`),
agreeing with division whenever `0 < g_i`. Exact cutoff infeasibility requires `θ^* + ε ≤ l` for
`(SEP-L)`, and stored-cut upper bounds require `Y₀.Nonempty`. The upper bound
`Δ_P ≤ Φ_I(\hat{x}) - min_{y ∈ Y} c^T y` holds for skipping individual `P`-iterations once
`∑_{i ∈ P} \tilde{d}_i` reaches that bound.

## Formalization notes

1. **Algorithm 1 initial budget check (lines 758–760)**: without checking `g_{i₀} ≤ B_I` before
   setting `\hat{x} ← e_{i₀}` and `\hat{B}_I ← B_I - g_{i₀}`, `\hat{x}` can violate the
   interdiction budget (`\hat{x} ∉ X`) and produce an invalid fortification cut
   (`initialCut_invalid_without_budget_guard`).
2. **Algorithm 2 candidate filter (line 809)**: `R_N = {i ∈ N : \hat{x}_i = 0, y^*_i = 1,
   g_i ≤ \hat{B}_I}` omits `w^*_i = 0` (`x_i ≤ 1 - w^*_i`); when all eligible recourse assets are
   fortified, the greedy step can select an asset with `w^*_i = 1` and return `\hat{x} ∉ X(w^*)`
   (`twoAssetKnapsackGame_greedyInterdiction_verbatim_not_mem_interdictSetAt`).
-/

@[expose] public section

namespace Papers.arxiv_2111_13400

namespace FortificationGame

/-! ### Lifted separation equality closure (Theorem 4) -/

section Theorem4Equality

variable {N : Type*}

/-- Equality closure for `(SEP-L)`: under binary nonempty `G.recourseSet`, `0 ≤ G.deprecCost`,
nonempty `G.interdictSetAt wStar`, `θStar < l`, and `G.liftedSepOptVal wStar l ≤ θStar`, the
lifted separation value coincides with `G.fortVal wStar`. -/
theorem liftedSepOptVal_eq_fortVal_of_le [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (hd : ∀ i, 0 ≤ G.deprecCost i) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty)
    {l θStar : ℝ} (hl : θStar < l) (hle : G.liftedSepOptVal wStar l ≤ θStar) :
    G.liftedSepOptVal wStar l = G.fortVal wStar :=
  le_antisymm (G.liftedSepOptVal_le_fortVal hY hYne hne l)
    (G.fortVal_le_of_liftedSepOptVal_le hY hYne hd hne (hle.trans_lt hl) le_rfl)

end Theorem4Equality

/-! ### Shared greedy-selection and trajectory helpers -/

section GreedyHelpers

variable {N : Type*}

private lemma exists_crossMul_max {α : Type*} (S : Finset α) (hSne : S.Nonempty)
    (num den : α → ℝ) (hnum : ∀ i ∈ S, 0 ≤ num i) (hden : ∀ i ∈ S, 0 ≤ den i) :
    ∃ i ∈ S, ∀ j ∈ S, num j * den i ≤ num i * den j := by
  classical
  by_cases hzero : ∃ i ∈ S, den i = 0 ∧ 0 < num i
  · obtain ⟨i, hi, hdi, hni⟩ := hzero
    exact ⟨i, hi, fun j hj ↦ by rw [hdi, mul_zero]; exact mul_nonneg hni.le (hden j hj)⟩
  · push Not at hzero
    let Spos : Finset α := S.filter fun i ↦ 0 < den i
    by_cases hpos : Spos.Nonempty
    · obtain ⟨i, hiPos, himax⟩ := Finset.exists_max_image Spos (fun k ↦ num k / den k) hpos
      have hiS : i ∈ S := (Finset.mem_filter.mp hiPos).1
      have hdiPos : 0 < den i := (Finset.mem_filter.mp hiPos).2
      refine ⟨i, hiS, fun j hjS ↦ ?_⟩
      by_cases hdjPos : 0 < den j
      · exact (div_le_div_iff₀ hdjPos hdiPos).mp (himax j (Finset.mem_filter.mpr ⟨hjS, hdjPos⟩))
      · have hdj0 : den j = 0 := le_antisymm (not_lt.mp hdjPos) (hden j hjS)
        rw [hdj0, le_antisymm (hzero j hjS hdj0) (hnum j hjS), zero_mul, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hpos
      obtain ⟨i, hiS⟩ := hSne
      have hden0 : ∀ k ∈ S, den k = 0 := fun k hk ↦ le_antisymm (not_lt.mp fun hlt ↦ by
        have hkPos : k ∈ Spos := Finset.mem_filter.mpr ⟨hk, hlt⟩
        simp [hpos] at hkPos) (hden k hk)
      exact ⟨i, hiS, fun j hjS ↦ by rw [hden0 i hiS, hden0 j hjS, mul_zero, mul_zero]⟩

private lemma greedyStep_invariant [Fintype N] [DecidableEq N] (G : FortificationGame N)
    {x : N → ℝ} {b : ℝ} {iStar : N} (hxBin : Optimization.IsBinaryVec x)
    (hx0 : x iStar = 0) (hcost : G.interdictCost iStar ≤ b) :
    Optimization.IsBinaryVec (Function.update x iStar 1) ∧
      0 ≤ b - G.interdictCost iStar ∧
      G.interdictCost ⬝ᵥ Function.update x iStar 1 + (b - G.interdictCost iStar) =
        G.interdictCost ⬝ᵥ x + b ∧
      (support (Function.update x iStar 1)).card = (support x).card + 1 := by
  have hx'Bin : Optimization.IsBinaryVec (Function.update x iStar 1) := fun j ↦ by
    by_cases hj : j = iStar
    · subst hj; rw [Function.update_self]; exact Optimization.isBinary_one
    · rw [Function.update_of_ne hj]; exact hxBin j
  have hsum : G.interdictCost ⬝ᵥ Function.update x iStar 1 =
      G.interdictCost ⬝ᵥ x + G.interdictCost iStar := by
    simp only [dotProduct]
    rw [← Finset.sum_erase_add (a := iStar) _ _ (Finset.mem_univ iStar),
      ← Finset.sum_erase_add (a := iStar) (f := fun j ↦ G.interdictCost j * x j) _
        (Finset.mem_univ iStar)]
    have hrest : ∑ j ∈ Finset.univ.erase iStar,
        G.interdictCost j * Function.update x iStar 1 j =
        ∑ j ∈ Finset.univ.erase iStar, G.interdictCost j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self, hx0, mul_one, mul_zero, add_zero]
  have hcard : (support (Function.update x iStar 1)).card = (support x).card + 1 := by
    have hsupp : support (Function.update x iStar 1) = insert iStar (support x) := by
      ext j; simp only [mem_support_iff, Finset.mem_insert]
      by_cases hj : j = iStar <;> simp [hj]
    rw [hsupp, Finset.card_insert_of_notMem (by rw [mem_support_iff, hx0]; norm_num)]
  exact ⟨hx'Bin, sub_nonneg.mpr hcost, by linarith, hcard⟩

private lemma single_one_invariant [Fintype N] [DecidableEq N] (G : FortificationGame N) (i₀ : N) :
    Optimization.IsBinaryVec (Pi.single i₀ (1 : ℝ)) ∧
      G.interdictCost ⬝ᵥ Pi.single i₀ (1 : ℝ) + (G.interdictBudget - G.interdictCost i₀) =
        G.interdictBudget ∧
      (support (Pi.single i₀ (1 : ℝ))).card = 1 := by
  have hbin : Optimization.IsBinaryVec (Pi.single i₀ (1 : ℝ)) := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; rw [Pi.single_eq_same]; exact Optimization.isBinary_one
    · rw [Pi.single_eq_of_ne hj]; exact Optimization.isBinary_zero
  have hdot : G.interdictCost ⬝ᵥ Pi.single i₀ (1 : ℝ) = G.interdictCost i₀ := by
    simp [dotProduct, Pi.single_apply]
  have hsupp : support (Pi.single i₀ (1 : ℝ)) = {i₀} := by
    ext j; simp only [mem_support_iff, Finset.mem_singleton]
    by_cases hj : j = i₀ <;> simp [hj]
  exact ⟨hbin, by linarith, by rw [hsupp, Finset.card_singleton]⟩

private lemma card_sdiff_support_lt [Fintype N] [DecidableEq N] {x : N → ℝ} {iStar : N}
    (hcard : (support (Function.update x iStar 1)).card = (support x).card + 1)
    {m : ℕ} (hm : (Finset.univ \ support x).card = m) :
    (Finset.univ \ support (Function.update x iStar 1)).card < m := by
  have h1 : (support x).card ≤ Fintype.card N := Finset.card_le_univ _
  have h2 : (support (Function.update x iStar 1)).card ≤ Fintype.card N := Finset.card_le_univ _
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hm ⊢; omega

end GreedyHelpers

/-! ### Section 3.1: Algorithm 1 (`InitialFortificationCuts`) -/

section Algorithm1

variable {N : Type*}

/-- Greedy candidate set `{i ∈ N : x_i = 0, y^*_i = 1, g_i ≤ remBudget}` for initial
cut generation and verbatim greedy separation. -/
noncomputable def greedyCandSet [Fintype N] (G : FortificationGame N) (x yStar : N → ℝ)
    (remBudget : ℝ) : Finset N :=
  @Finset.filter N
    (fun i ↦ x i = 0 ∧ yStar i = 1 ∧ G.interdictCost i ≤ remBudget)
    (Classical.decPred _) Finset.univ

lemma greedyCandSet_def [Fintype N] (G : FortificationGame N) (x yStar : N → ℝ) (rem : ℝ) :
    G.greedyCandSet x yStar rem = @Finset.filter N
      (fun i ↦ x i = 0 ∧ yStar i = 1 ∧ G.interdictCost i ≤ rem)
      (Classical.decPred _) Finset.univ := rfl
@[simp, grind =]
lemma mem_greedyCandSet_iff [Fintype N] (G : FortificationGame N) {x yStar : N → ℝ} {rem : ℝ}
    {i : N} : i ∈ G.greedyCandSet x yStar rem ↔
      x i = 0 ∧ yStar i = 1 ∧ G.interdictCost i ≤ rem := by simp [greedyCandSet]

/-- Cross-multiplied depreciation-to-interdiction-cost maximality of `i` over `S`. -/
def IsRatioMax (G : FortificationGame N) (S : Finset N) (i : N) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, G.deprecCost j * G.interdictCost i ≤ G.deprecCost i * G.interdictCost j
lemma isRatioMax_def (G : FortificationGame N) (S : Finset N) (i : N) : G.IsRatioMax S i =
    (i ∈ S ∧ ∀ j ∈ S, G.deprecCost j * G.interdictCost i ≤ G.deprecCost i * G.interdictCost j) :=
  rfl
@[simp, grind =]
lemma isRatioMax_iff (G : FortificationGame N) {S : Finset N} {i : N} : G.IsRatioMax S i ↔
    i ∈ S ∧ ∀ j ∈ S, G.deprecCost j * G.interdictCost i ≤ G.deprecCost i * G.interdictCost j :=
  Iff.rfl

/-- On any candidate set with strictly positive interdiction costs, `IsRatioMax` matches
`d_i / g_i` maximality. -/
theorem isRatioMax_iff_div (G : FortificationGame N) {S : Finset N}
    (hg : ∀ k ∈ S, 0 < G.interdictCost k) {i : N} :
    G.IsRatioMax S i ↔ i ∈ S ∧ ∀ j ∈ S,
      G.deprecCost j / G.interdictCost j ≤ G.deprecCost i / G.interdictCost i := by
  rw [isRatioMax_iff]
  exact and_congr_right fun hi ↦
    ⟨fun h j hj ↦ (div_le_div_iff₀ (hg j hj) (hg i hi)).mpr (h j hj),
     fun h j hj ↦ (div_le_div_iff₀ (hg j hj) (hg i hi)).mp (h j hj)⟩

/-- Single greedy augmentation step of `InitialFortificationCuts`. -/
def InitialCutStep [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (x : N → ℝ) (rem : ℝ) (x' : N → ℝ) (rem' : ℝ) : Prop :=
  ∃ yStar ∈ G.recourseSet, IsMinOn (G.recourseObj x) G.recourseSet yStar ∧
    ∃ iStar, G.IsRatioMax (G.greedyCandSet x yStar rem) iStar ∧
      x' = Function.update x iStar 1 ∧ rem' = rem - G.interdictCost iStar
lemma initialCutStep_def [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (x : N → ℝ) (rem : ℝ) (x' : N → ℝ) (rem' : ℝ) :
    G.InitialCutStep x rem x' rem' = (∃ yStar ∈ G.recourseSet,
      IsMinOn (G.recourseObj x) G.recourseSet yStar ∧ ∃ iStar, G.IsRatioMax
        (G.greedyCandSet x yStar rem) iStar ∧ x' = Function.update x iStar 1 ∧
        rem' = rem - G.interdictCost iStar) := rfl
@[simp, grind =]
lemma initialCutStep_iff [Fintype N] [DecidableEq N] (G : FortificationGame N)
    {x : N → ℝ} {rem : ℝ} {x' : N → ℝ} {rem' : ℝ} : G.InitialCutStep x rem x' rem' ↔
      (∃ yStar ∈ G.recourseSet, IsMinOn (G.recourseObj x) G.recourseSet yStar ∧
        ∃ iStar, G.IsRatioMax (G.greedyCandSet x yStar rem) iStar ∧
          x' = Function.update x iStar 1 ∧ rem' = rem - G.interdictCost iStar) := Iff.rfl

/-- Inductive terminating greedy chain for `InitialFortificationCuts`. -/
inductive InitialCutChain [Fintype N] [DecidableEq N] (G : FortificationGame N) :
    (N → ℝ) → ℝ → (N → ℝ) → ℝ → ℕ → Prop
  | stop (x : N → ℝ) (rem : ℝ) (yStar : N → ℝ) (hy : yStar ∈ G.recourseSet)
      (hmin : IsMinOn (G.recourseObj x) G.recourseSet yStar)
      (hemp : G.greedyCandSet x yStar rem = ∅) : InitialCutChain G x rem x rem 0
  | step {x x' xFin : N → ℝ} {b b' bFin : ℝ} {k : ℕ}
      (hstep : G.InitialCutStep x b x' b') (hrest : InitialCutChain G x' b' xFin bFin k) :
      InitialCutChain G x b xFin bFin (k + 1)

/-- Terminating `InitialCutChain` trajectory from `(Pi.single i₀ 1, B_I - g i₀)`. -/
def InitialCutRun [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (i₀ : N) (xHat : N → ℝ) (remFin : ℝ) (k : ℕ) : Prop :=
  G.InitialCutChain (Pi.single i₀ 1) (G.interdictBudget - G.interdictCost i₀) xHat remFin k

lemma initialCutRun_def [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (i₀ : N) (xHat : N → ℝ) (remFin : ℝ) (k : ℕ) : G.InitialCutRun i₀ xHat remFin k =
      G.InitialCutChain (Pi.single i₀ 1) (G.interdictBudget - G.interdictCost i₀)
        xHat remFin k := rfl
@[simp, grind =]
lemma initialCutRun_iff [Fintype N] [DecidableEq N] (G : FortificationGame N)
    {i₀ : N} {xHat : N → ℝ} {remFin : ℝ} {k : ℕ} : G.InitialCutRun i₀ xHat remFin k ↔
      G.InitialCutChain (Pi.single i₀ 1) (G.interdictBudget - G.interdictCost i₀)
        xHat remFin k := Iff.rfl

private lemma initialCutChain_invariant [Fintype N] [DecidableEq N] {G : FortificationGame N}
    {x₀ xFin : N → ℝ} {b₀ bFin : ℝ} {k : ℕ}
    (hrun : G.InitialCutChain x₀ b₀ xFin bFin k) (hx0 : Optimization.IsBinaryVec x₀)
    (hb0 : 0 ≤ b₀) : Optimization.IsBinaryVec xFin ∧ 0 ≤ bFin ∧
      G.interdictCost ⬝ᵥ xFin + bFin = G.interdictCost ⬝ᵥ x₀ + b₀ ∧
      (support xFin).card = (support x₀).card + k := by
  induction hrun with
  | stop x b _ _ _ _ => exact ⟨hx0, hb0, rfl, rfl⟩
  | step hstep _ ih =>
    rcases (G.initialCutStep_iff).mp hstep with ⟨_, _, _, iStar, hmax, rfl, rfl⟩
    have hmem := ((G.mem_greedyCandSet_iff).mp ((G.isRatioMax_iff).mp hmax).1)
    have hinv := G.greedyStep_invariant hx0 hmem.1 hmem.2.2
    obtain ⟨h1, h2, h3, h4⟩ := ih hinv.1 hinv.2.1
    exact ⟨h1, h2, by linarith [hinv.2.2.1], by omega⟩

/-- Every terminating `InitialCutRun` finishes in at most `Fintype.card N` steps. -/
theorem InitialCutRun.step_bound [Fintype N] [DecidableEq N] {G : FortificationGame N}
    {i₀ : N} {xHat : N → ℝ} {remFin : ℝ} {k : ℕ}
    (hrun : G.InitialCutRun i₀ xHat remFin k) (hb : G.interdictCost i₀ ≤ G.interdictBudget) :
    k ≤ Fintype.card N := by
  have hs := G.single_one_invariant i₀
  have hinv := initialCutChain_invariant ((G.initialCutRun_iff).mp hrun) hs.1 (sub_nonneg.mpr hb)
  have hle : (support xHat).card ≤ Fintype.card N := Finset.card_le_univ _; omega

/-- Every terminating `InitialCutRun` outputs `xHat ∈ G.interdictSet` when `g i₀ ≤ B_I`. -/
theorem InitialCutRun.mem_interdictSet [Fintype N] [DecidableEq N] {G : FortificationGame N}
    {i₀ : N} {xHat : N → ℝ} {remFin : ℝ} {k : ℕ}
    (hrun : G.InitialCutRun i₀ xHat remFin k) (hb : G.interdictCost i₀ ≤ G.interdictBudget) :
    xHat ∈ G.interdictSet := by
  have hs := G.single_one_invariant i₀
  have hinv := initialCutChain_invariant ((G.initialCutRun_iff).mp hrun) hs.1 (sub_nonneg.mpr hb)
  exact (G.mem_interdictSet_iff).mpr ⟨hinv.1, by linarith [hinv.2.1, hinv.2.2.1, hs.2.1]⟩

/-- Every terminating `InitialCutRun` yields a valid fortification cut. -/
theorem InitialCutRun.fortCut_valid [Fintype N] [DecidableEq N] {G : FortificationGame N}
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {i₀ : N} {xHat : N → ℝ} {remFin : ℝ} {k : ℕ}
    (hb : G.interdictCost i₀ ≤ G.interdictBudget) (hrun : G.InitialCutRun i₀ xHat remFin k) :
    ∀ w θ, G.IsValueFuncFeasible w θ → G.fortCutRHS xHat w ≤ θ :=
  fun _ _ hfeas ↦ G.fortCut_valid hg hd hY hYne hfeas xHat (hrun.mem_interdictSet hb)

private lemma exists_initialCutChain [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty) :
    ∀ (m : ℕ) (x : N → ℝ) (remBudget : ℝ), Optimization.IsBinaryVec x →
      (Finset.univ \ support x).card = m →
      ∃ xHat remFin k, G.InitialCutChain x remBudget xHat remFin k := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x remBudget hxBin hm
    obtain ⟨yStar, hyStar, hmin⟩ := G.exists_isMinOn_recourseObj hY hYne x
    let S : Finset N := G.greedyCandSet x yStar remBudget
    by_cases hSne : S.Nonempty
    · obtain ⟨iStar, hiS, himax⟩ := exists_crossMul_max S hSne G.deprecCost G.interdictCost
        (fun i _ ↦ hd i) (fun i _ ↦ hg i)
      have hmem := (G.mem_greedyCandSet_iff).mp hiS
      have hinv := G.greedyStep_invariant hxBin hmem.1 hmem.2.2
      obtain ⟨xHat, remFin, k, hchain⟩ := ih _ (card_sdiff_support_lt hinv.2.2.2 hm)
        (Function.update x iStar 1) (remBudget - G.interdictCost iStar) hinv.1 rfl
      exact ⟨xHat, remFin, k + 1, InitialCutChain.step
        ⟨yStar, hyStar, hmin, iStar, ⟨hiS, himax⟩, rfl, rfl⟩ hchain⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨x, remBudget, 0, InitialCutChain.stop x remBudget yStar hyStar hmin hSne⟩

/-- Existence, step bound `≤ Fintype.card N`, feasibility, and cut validity for `InitialCutRun`. -/
theorem exists_initialCutRun [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (i₀ : N) (hbudget : G.interdictCost i₀ ≤ G.interdictBudget) :
    ∃ xHat remFin k, G.InitialCutRun i₀ xHat remFin k ∧ k ≤ Fintype.card N ∧
      xHat ∈ G.interdictSet ∧ G.recourseMinNoInterdict ≤ G.interdictVal xHat ∧
      (∀ y0, IsMinOn (G.recourseObj 0) G.recourseSet y0 →
        G.recourseObj 0 y0 ≤ G.interdictVal xHat) ∧
      ∀ w θ, G.IsValueFuncFeasible w θ → G.fortCutRHS xHat w ≤ θ := by
  have hs := G.single_one_invariant i₀
  obtain ⟨xHat, remFin, k, hchain⟩ := G.exists_initialCutChain hg hd hY hYne _ (Pi.single i₀ 1)
    (G.interdictBudget - G.interdictCost i₀) hs.1 rfl
  have hrun : G.InitialCutRun i₀ xHat remFin k := (G.initialCutRun_iff).mpr hchain
  have hmem := hrun.mem_interdictSet hbudget
  have hxBin := ((G.mem_interdictSet_iff).mp hmem).1
  have hmono : G.recourseMinNoInterdict ≤ G.interdictVal xHat := by
    rw [recourseMinNoInterdict_apply]
    exact G.interdictVal_mono_left hd hY hYne fun i ↦ (hxBin i).nonneg
  have hrec0_le : ∀ y0, IsMinOn (G.recourseObj 0) G.recourseSet y0 →
      G.recourseObj 0 y0 ≤ G.interdictVal xHat := fun y0 hy0min ↦
    (G.le_interdictVal hYne 0 fun _ hy ↦ hy0min hy).trans
      (by simpa [recourseMinNoInterdict_apply] using hmono)
  exact ⟨xHat, remFin, k, hrun, hrun.step_bound hbudget, hmem, hmono, hrec0_le,
    hrun.fortCut_valid hg hd hY hYne hbudget⟩

/-- Without `G.interdictCost i₀ ≤ G.interdictBudget`, unguarded `InitialCutRun` returns
`Pi.single i₀ 1` outside `G.interdictSet` and generates an invalid fortification cut. -/
theorem initialCut_invalid_without_budget_guard :
    let G : FortificationGame (Fin 1) :=
      { fortCost := fun _ ↦ 2, interdictCost := fun _ ↦ 2, deprecCost := fun _ ↦ 5,
        recourseCost := fun _ ↦ -5, fortBudget := 1, interdictBudget := 1,
        recourseSet := {y | Optimization.IsBinaryVec y} }
    let y0 : Fin 1 → ℝ := fun _ ↦ 1
    let xHat : Fin 1 → ℝ := Pi.single 0 1
    (∀ i, 0 ≤ G.fortCost i) ∧ (∀ i, 0 ≤ G.interdictCost i) ∧
    (∀ i, 0 ≤ G.deprecCost i) ∧ (∀ i, G.recourseCost i ≤ 0) ∧
    0 < G.fortBudget ∧ 0 < G.interdictBudget ∧
    G.recourseSet.Nonempty ∧ (∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) ∧
    y0 ∈ G.recourseSet ∧ IsMinOn (G.recourseObj 0) G.recourseSet y0 ∧ y0 0 = 1 ∧
    G.interdictBudget < G.interdictCost 0 ∧
    G.InitialCutRun 0 xHat (G.interdictBudget - G.interdictCost 0) 0 ∧
    xHat ∉ G.interdictSet ∧ G.IsValueFuncFeasible 0 G.optVal ∧ G.optVal < G.fortCutRHS xHat 0 := by
  intro G y0 xHat
  have hYbin : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y := fun _ hy ↦ hy
  have hy0mem : y0 ∈ G.recourseSet := fun _ ↦ Optimization.isBinary_one
  have hy0min : IsMinOn (G.recourseObj 0) G.recourseSet y0 := by
    rw [isMinOn_iff]; intro y hy
    simp only [recourseObj_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.zero_apply, mul_zero, zero_mul, add_zero, G, y0]
    linarith [(hy 0).le_one]
  have hx1min : IsMinOn (G.recourseObj xHat) G.recourseSet y0 := by
    rw [isMinOn_iff]; intro y _; simp [recourseObj_apply, dotProduct, xHat, G, y0]
  have hemp : G.greedyCandSet xHat y0 (G.interdictBudget - G.interdictCost 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; fin_cases i
    have hm := ((G.mem_greedyCandSet_iff).mp hi).1; simp [xHat] at hm
  have hnot : xHat ∉ G.interdictSet := fun hx ↦ by
    have hd := ((G.mem_interdictSet_iff).mp hx).2; simp [dotProduct, xHat, G] at hd
  have hW_eq : G.fortSet = {0} := by
    ext w; simp only [mem_fortSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwBin, hdot⟩ ↦ ?_, by
      rintro rfl; exact ⟨Optimization.isBinaryVec_zero, by simp [G]⟩⟩
    ext i; fin_cases i; rcases (Optimization.isBinary_iff (w 0)).mp (hwBin 0) with h0 | h1 <;>
      [exact h0; simp [dotProduct, G, h1] at hdot]
  have hX0_eq : G.interdictSetAt 0 = {0} := by
    ext x; simp only [mem_interdictSetAt_iff, mem_interdictSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hxBin, hdot⟩, _⟩ ↦ ?_, by
      rintro rfl; exact ⟨⟨Optimization.isBinaryVec_zero, by simp [G]⟩, fun _ ↦ by norm_num⟩⟩
    ext i; fin_cases i; rcases (Optimization.isBinary_iff (x 0)).mp (hxBin 0) with h0 | h1 <;>
      [exact h0; simp [dotProduct, G, h1] at hdot]
  have hval0 : G.interdictVal 0 = -5 := le_antisymm
    ((G.interdictVal_le_recourseObj hYbin 0 hy0mem).trans
      (by simp [recourseObj_apply, dotProduct, G, y0]))
    (G.le_interdictVal ⟨y0, hy0mem⟩ 0 fun y hy ↦ by
      have h1 := isMinOn_iff.mp hy0min y hy
      simp only [recourseObj_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.zero_apply, mul_zero, zero_mul, add_zero, G, y0] at h1 ⊢
      linarith)
  have hfort0 : G.fortVal 0 = -5 := by
    rw [fortVal_apply, hX0_eq, Set.image_singleton, csSup_singleton, hval0]
  have hopt : G.optVal = -5 := by
    rw [optVal_apply, hW_eq, Set.image_singleton, csInf_singleton, hfort0]
  have hvalx : G.interdictVal xHat = 0 := le_antisymm
    ((G.interdictVal_le_recourseObj hYbin xHat hy0mem).trans
      (by simp [recourseObj_apply, dotProduct, xHat, G, y0]))
    (G.le_interdictVal ⟨y0, hy0mem⟩ xHat fun y hy ↦ by
      have h1 := isMinOn_iff.mp hx1min y hy
      simp [recourseObj_apply, dotProduct, xHat, G, y0] at h1 ⊢)
  exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    by norm_num, by norm_num, ⟨y0, hy0mem⟩, hYbin, hy0mem, hy0min, rfl, by norm_num,
    (G.initialCutRun_iff).mpr (InitialCutChain.stop xHat _ y0 hy0mem hx1min hemp), hnot,
    (G.isValueFuncFeasible_iff 0 G.optVal).mpr
      ⟨by rw [hW_eq]; exact Set.mem_singleton 0, by rw [hfort0, hopt]⟩,
    by rw [hopt, fortCutRHS_apply, hvalx]; simp⟩

end Algorithm1

/-! ### Section 3.2: Algorithm 2 (`GreedyInterdiction`), lower cutoff, and stored cuts -/

section Algorithm2AndSeparationEnhancements

variable {N : Type*}

/-- Corrected candidate set for `GreedyInterdiction`, filtering `wStar i = 0`. -/
noncomputable def greedySepCandSet [Fintype N] (G : FortificationGame N) (wStar x yStar : N → ℝ)
    (remBudget : ℝ) : Finset N :=
  @Finset.filter N
    (fun i ↦ x i = 0 ∧ yStar i = 1 ∧ wStar i = 0 ∧ G.interdictCost i ≤ remBudget)
    (Classical.decPred _) Finset.univ

lemma greedySepCandSet_def [Fintype N] (G : FortificationGame N) (wStar x yStar : N → ℝ)
    (rem : ℝ) : G.greedySepCandSet wStar x yStar rem = @Finset.filter N
      (fun i ↦ x i = 0 ∧ yStar i = 1 ∧ wStar i = 0 ∧ G.interdictCost i ≤ rem)
      (Classical.decPred _) Finset.univ := rfl
@[simp, grind =]
lemma mem_greedySepCandSet_iff [Fintype N] (G : FortificationGame N) {wStar x yStar : N → ℝ}
    {rem : ℝ} {i : N} : i ∈ G.greedySepCandSet wStar x yStar rem ↔
      x i = 0 ∧ yStar i = 1 ∧ wStar i = 0 ∧ G.interdictCost i ≤ rem := by simp [greedySepCandSet]

/-- Cross-multiplied maximality of `d_i * (1 - wStar i) / g_i` over `S`. -/
def IsSepRatioMax (G : FortificationGame N) (wStar : N → ℝ) (S : Finset N) (i : N) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, G.deprecCost j * (1 - wStar j) * G.interdictCost i ≤
    G.deprecCost i * (1 - wStar i) * G.interdictCost j
lemma isSepRatioMax_def (G : FortificationGame N) (wStar : N → ℝ) (S : Finset N) (i : N) :
    G.IsSepRatioMax wStar S i = (i ∈ S ∧ ∀ j ∈ S, G.deprecCost j * (1 - wStar j) *
      G.interdictCost i ≤ G.deprecCost i * (1 - wStar i) * G.interdictCost j) := rfl
@[simp, grind =]
lemma isSepRatioMax_iff (G : FortificationGame N) {wStar : N → ℝ} {S : Finset N} {i : N} :
    G.IsSepRatioMax wStar S i ↔ i ∈ S ∧ ∀ j ∈ S, G.deprecCost j * (1 - wStar j) *
      G.interdictCost i ≤ G.deprecCost i * (1 - wStar i) * G.interdictCost j := Iff.rfl

/-- On any candidate set with strictly positive interdiction costs, `IsSepRatioMax` matches
maximizing `d_i * (1 - wStar i) / g_i`. -/
theorem isSepRatioMax_iff_div (G : FortificationGame N) {wStar : N → ℝ} {S : Finset N}
    (hg : ∀ k ∈ S, 0 < G.interdictCost k) {i : N} : G.IsSepRatioMax wStar S i ↔ i ∈ S ∧ ∀ j ∈ S,
      G.deprecCost j * (1 - wStar j) / G.interdictCost j ≤
        G.deprecCost i * (1 - wStar i) / G.interdictCost i := by
  rw [isSepRatioMax_iff]
  exact and_congr_right fun hi ↦
    ⟨fun h j hj ↦ (div_le_div_iff₀ (hg j hj) (hg i hi)).mpr (h j hj),
     fun h j hj ↦ (div_le_div_iff₀ (hg j hj) (hg i hi)).mp (h j hj)⟩

/-- Single greedy step of the corrected `GreedyInterdiction` separation loop. -/
def GreedySepStep [Fintype N] [DecidableEq N] (G : FortificationGame N) (wStar : N → ℝ)
    (x : N → ℝ) (rem : ℝ) (x' : N → ℝ) (rem' : ℝ) : Prop :=
  ∃ yStar ∈ G.recourseSet, IsMinOn (G.recourseObj x) G.recourseSet yStar ∧
    ∃ iStar, G.IsSepRatioMax wStar (G.greedySepCandSet wStar x yStar rem) iStar ∧
      x' = Function.update x iStar 1 ∧ rem' = rem - G.interdictCost iStar
lemma greedySepStep_def [Fintype N] [DecidableEq N] (G : FortificationGame N) (wStar : N → ℝ)
    (x : N → ℝ) (rem : ℝ) (x' : N → ℝ) (rem' : ℝ) :
    G.GreedySepStep wStar x rem x' rem' = (∃ yStar ∈ G.recourseSet,
      IsMinOn (G.recourseObj x) G.recourseSet yStar ∧ ∃ iStar, G.IsSepRatioMax wStar
        (G.greedySepCandSet wStar x yStar rem) iStar ∧ x' = Function.update x iStar 1 ∧
        rem' = rem - G.interdictCost iStar) := rfl
@[simp, grind =]
lemma greedySepStep_iff [Fintype N] [DecidableEq N] (G : FortificationGame N) {wStar x : N → ℝ}
    {rem : ℝ} {x' : N → ℝ} {rem' : ℝ} : G.GreedySepStep wStar x rem x' rem' ↔
      (∃ yStar ∈ G.recourseSet, IsMinOn (G.recourseObj x) G.recourseSet yStar ∧
        ∃ iStar, G.IsSepRatioMax wStar (G.greedySepCandSet wStar x yStar rem) iStar ∧
          x' = Function.update x iStar 1 ∧ rem' = rem - G.interdictCost iStar) := Iff.rfl

/-- Inductive terminating greedy chain for corrected `GreedyInterdiction`. -/
inductive GreedySepChain [Fintype N] [DecidableEq N] (G : FortificationGame N) (wStar : N → ℝ) :
    (N → ℝ) → ℝ → (N → ℝ) → ℝ → ℕ → Prop
  | stop (x : N → ℝ) (rem : ℝ) (yStar : N → ℝ) (hy : yStar ∈ G.recourseSet)
      (hmin : IsMinOn (G.recourseObj x) G.recourseSet yStar)
      (hemp : G.greedySepCandSet wStar x yStar rem = ∅) : GreedySepChain G wStar x rem x rem 0
  | step {x x' xFin : N → ℝ} {b b' bFin : ℝ} {k : ℕ}
      (hstep : G.GreedySepStep wStar x b x' b')
      (hrest : GreedySepChain G wStar x' b' xFin bFin k) :
      GreedySepChain G wStar x b xFin bFin (k + 1)

/-- Terminating run of corrected `GreedyInterdiction` starting from `(0, G.interdictBudget)`. -/
def GreedySepRun [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (wStar xHat : N → ℝ) (remFin : ℝ) (k : ℕ) : Prop :=
  G.GreedySepChain wStar 0 G.interdictBudget xHat remFin k
lemma greedySepRun_def [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (wStar xHat : N → ℝ) (remFin : ℝ) (k : ℕ) : G.GreedySepRun wStar xHat remFin k =
      G.GreedySepChain wStar 0 G.interdictBudget xHat remFin k := rfl
@[simp, grind =]
lemma greedySepRun_iff [Fintype N] [DecidableEq N] (G : FortificationGame N)
    {wStar xHat : N → ℝ} {remFin : ℝ} {k : ℕ} : G.GreedySepRun wStar xHat remFin k ↔
      G.GreedySepChain wStar 0 G.interdictBudget xHat remFin k := Iff.rfl

private lemma greedySepChain_invariant [Fintype N] [DecidableEq N] {G : FortificationGame N}
    {wStar x₀ xFin : N → ℝ} {b₀ bFin : ℝ} {k : ℕ} (hrun : G.GreedySepChain wStar x₀ b₀ xFin bFin k)
    (hx0 : Optimization.IsBinaryVec x₀) (hx0w : ∀ i, x₀ i ≤ 1 - wStar i) (hb0 : 0 ≤ b₀) :
    Optimization.IsBinaryVec xFin ∧ (∀ i, xFin i ≤ 1 - wStar i) ∧ 0 ≤ bFin ∧
      G.interdictCost ⬝ᵥ xFin + bFin = G.interdictCost ⬝ᵥ x₀ + b₀ ∧
      (support xFin).card = (support x₀).card + k := by
  induction hrun with
  | stop x b _ _ _ _ => exact ⟨hx0, hx0w, hb0, rfl, rfl⟩
  | @step xCur x' _ bCur b' _ _ hstep _ ih =>
    rcases (G.greedySepStep_iff).mp hstep with ⟨_, _, _, iStar, hmax, rfl, rfl⟩
    have hmem := ((G.mem_greedySepCandSet_iff).mp ((G.isSepRatioMax_iff).mp hmax).1)
    have hinv := G.greedyStep_invariant hx0 hmem.1 hmem.2.2.2
    have hx'w : ∀ j, Function.update xCur iStar 1 j ≤ 1 - wStar j := fun j ↦ by
      by_cases hj : j = iStar
      · subst hj; rw [Function.update_self, hmem.2.2.1, sub_zero]
      · rw [Function.update_of_ne hj]; exact hx0w j
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hinv.1 hx'w hinv.2.1
    exact ⟨h1, h2, h3, by linarith [hinv.2.2.1], by omega⟩

private lemma support_zero_card [Fintype N] : (support (0 : N → ℝ)).card = 0 := by
  rw [show support (0 : N → ℝ) = ∅ by ext i; simp, Finset.card_empty]

/-- Every terminating `GreedySepRun` completes in at most `Fintype.card N` steps. -/
theorem GreedySepRun.step_bound [Fintype N] [DecidableEq N] {G : FortificationGame N}
    (hBi : 0 ≤ G.interdictBudget) {wStar : N → ℝ} (hw1 : ∀ i, wStar i ≤ 1)
    {xHat : N → ℝ} {remFin : ℝ} {k : ℕ} (hrun : G.GreedySepRun wStar xHat remFin k) :
    k ≤ Fintype.card N := by
  have hinv := greedySepChain_invariant ((G.greedySepRun_iff).mp hrun)
    Optimization.isBinaryVec_zero (fun i ↦ by simpa using hw1 i) hBi
  have h0 : (support (0 : N → ℝ)).card = 0 := support_zero_card
  have hle : (support xHat).card ≤ Fintype.card N := Finset.card_le_univ _; omega

/-- Every terminating `GreedySepRun` outputs `xHat ∈ G.interdictSetAt wStar` when
`0 ≤ G.interdictBudget` and `∀ i, wStar i ≤ 1`. -/
theorem GreedySepRun.mem_interdictSetAt [Fintype N] [DecidableEq N] {G : FortificationGame N}
    (hBi : 0 ≤ G.interdictBudget) {wStar : N → ℝ} (hw1 : ∀ i, wStar i ≤ 1)
    {xHat : N → ℝ} {remFin : ℝ} {k : ℕ} (hrun : G.GreedySepRun wStar xHat remFin k) :
    xHat ∈ G.interdictSetAt wStar := by
  have hinv := greedySepChain_invariant ((G.greedySepRun_iff).mp hrun)
    Optimization.isBinaryVec_zero (fun i ↦ by simpa using hw1 i) hBi
  have hdot0 : G.interdictCost ⬝ᵥ (0 : N → ℝ) = 0 := by simp [dotProduct]
  refine (G.mem_interdictSetAt_iff).mpr ⟨(G.mem_interdictSet_iff).mpr ⟨hinv.1, ?_⟩, hinv.2.1⟩
  linarith [hinv.2.2.1, hinv.2.2.2.1, hdot0]

/-- Whenever `xHat` is returned by `GreedySepRun` with `0 ≤ wStar ≤ 1` and
`θStar < G.interdictVal xHat`, `xHat` yields a violated fortification cut. -/
theorem GreedySepRun.violated_fortCut [Fintype N] [DecidableEq N] {G : FortificationGame N}
    (hBi : 0 ≤ G.interdictBudget) {wStar : N → ℝ} (hw0 : ∀ i, 0 ≤ wStar i)
    (hw1 : ∀ i, wStar i ≤ 1) {xHat : N → ℝ} {remFin : ℝ} {k : ℕ}
    (hrun : G.GreedySepRun wStar xHat remFin k) {θStar : ℝ}
    (hgt : θStar < G.interdictVal xHat) : θStar < G.fortCutRHS xHat wStar := by
  rwa [G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt (hrun.mem_interdictSetAt hBi hw1) hw0]

private lemma exists_greedySepChain [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (wStar : N → ℝ) :
    ∀ (m : ℕ) (x : N → ℝ) (remBudget : ℝ), Optimization.IsBinaryVec x →
      (Finset.univ \ support x).card = m →
      ∃ xHat remFin k, G.GreedySepChain wStar x remBudget xHat remFin k := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x remBudget hxBin hm
    obtain ⟨yStar, hyStar, hmin⟩ := G.exists_isMinOn_recourseObj hY hYne x
    let S : Finset N := G.greedySepCandSet wStar x yStar remBudget
    by_cases hSne : S.Nonempty
    · obtain ⟨iStar, hiS, himax⟩ := exists_crossMul_max S hSne
        (fun i ↦ G.deprecCost i * (1 - wStar i)) G.interdictCost
        (fun i hi ↦ by
          rw [((G.mem_greedySepCandSet_iff).mp hi).2.2.1, sub_zero, mul_one]; exact hd i)
        (fun i _ ↦ hg i)
      have hmem := (G.mem_greedySepCandSet_iff).mp hiS
      have hinv := G.greedyStep_invariant hxBin hmem.1 hmem.2.2.2
      obtain ⟨xHat, remFin, k, hchain⟩ := ih _ (card_sdiff_support_lt hinv.2.2.2 hm)
        (Function.update x iStar 1) (remBudget - G.interdictCost iStar) hinv.1 rfl
      exact ⟨xHat, remFin, k + 1, GreedySepChain.step
        ⟨yStar, hyStar, hmin, iStar, ⟨hiS, himax⟩, rfl, rfl⟩ hchain⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨x, remBudget, 0, GreedySepChain.stop x remBudget yStar hyStar hmin hSne⟩

/-- Existence, termination within `Fintype.card N` steps, `xHat ∈ G.interdictSetAt wStar`,
and violated fortification cut when `0 ≤ wStar` and `θStar < G.interdictVal xHat`. -/
theorem exists_greedySepRun [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (hBi : 0 ≤ G.interdictBudget) (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {wStar : N → ℝ} (hw1 : ∀ i, wStar i ≤ 1) :
    ∃ xHat remFin k, G.GreedySepRun wStar xHat remFin k ∧ k ≤ Fintype.card N ∧
      xHat ∈ G.interdictSetAt wStar ∧ ∀ θStar, (∀ i, 0 ≤ wStar i) →
        θStar < G.interdictVal xHat → θStar < G.fortCutRHS xHat wStar := by
  obtain ⟨xHat, remFin, k, hchain⟩ := G.exists_greedySepChain hg hd hY hYne wStar _
    0 G.interdictBudget Optimization.isBinaryVec_zero rfl
  have hrun : G.GreedySepRun wStar xHat remFin k := (G.greedySepRun_iff).mpr hchain
  exact ⟨xHat, remFin, k, hrun, hrun.step_bound hBi hw1, hrun.mem_interdictSetAt hBi hw1,
    fun _ hw0 hgt ↦ hrun.violated_fortCut hBi hw0 hw1 hgt⟩

/-- Verbatim single step of `GreedyInterdiction` omitting `wStar i = 0`. -/
def VerbatimGreedySepStep [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (wStar : N → ℝ) (x : N → ℝ) (rem : ℝ) (x' : N → ℝ) (rem' : ℝ) : Prop :=
  ∃ yStar ∈ G.recourseSet, IsMinOn (G.recourseObj x) G.recourseSet yStar ∧
    ∃ iStar, G.IsSepRatioMax wStar (G.greedyCandSet x yStar rem) iStar ∧
      x' = Function.update x iStar 1 ∧ rem' = rem - G.interdictCost iStar

lemma verbatimGreedySepStep_def [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (wStar : N → ℝ) (x : N → ℝ) (rem : ℝ) (x' : N → ℝ) (rem' : ℝ) :
    G.VerbatimGreedySepStep wStar x rem x' rem' = (∃ yStar ∈ G.recourseSet,
      IsMinOn (G.recourseObj x) G.recourseSet yStar ∧ ∃ iStar, G.IsSepRatioMax wStar
        (G.greedyCandSet x yStar rem) iStar ∧ x' = Function.update x iStar 1 ∧
        rem' = rem - G.interdictCost iStar) := rfl
@[simp, grind =]
lemma verbatimGreedySepStep_iff [Fintype N] [DecidableEq N] (G : FortificationGame N)
    {wStar x : N → ℝ} {rem : ℝ} {x' : N → ℝ} {rem' : ℝ} :
    G.VerbatimGreedySepStep wStar x rem x' rem' ↔ (∃ yStar ∈ G.recourseSet,
      IsMinOn (G.recourseObj x) G.recourseSet yStar ∧ ∃ iStar, G.IsSepRatioMax wStar
        (G.greedyCandSet x yStar rem) iStar ∧ x' = Function.update x iStar 1 ∧
        rem' = rem - G.interdictCost iStar) := Iff.rfl

/-- Verbatim inductive greedy chain of `GreedyInterdiction` using `G.greedyCandSet`. -/
inductive VerbatimGreedySepChain [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (wStar : N → ℝ) : (N → ℝ) → ℝ → (N → ℝ) → ℝ → ℕ → Prop
  | stop (x : N → ℝ) (rem : ℝ) (yStar : N → ℝ) (hy : yStar ∈ G.recourseSet)
      (hmin : IsMinOn (G.recourseObj x) G.recourseSet yStar)
      (hemp : G.greedyCandSet x yStar rem = ∅) : VerbatimGreedySepChain G wStar x rem x rem 0
  | step {x x' xFin : N → ℝ} {b b' bFin : ℝ} {k : ℕ}
      (hstep : G.VerbatimGreedySepStep wStar x b x' b')
      (hrest : VerbatimGreedySepChain G wStar x' b' xFin bFin k) :
      VerbatimGreedySepChain G wStar x b xFin bFin (k + 1)

/-- Verbatim terminating greedy separation run starting from `(0, G.interdictBudget)`. -/
def VerbatimGreedySepRun [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (wStar xHat : N → ℝ) (remFin : ℝ) (k : ℕ) : Prop :=
  G.VerbatimGreedySepChain wStar 0 G.interdictBudget xHat remFin k

lemma verbatimGreedySepRun_def [Fintype N] [DecidableEq N] (G : FortificationGame N)
    (wStar xHat : N → ℝ) (remFin : ℝ) (k : ℕ) : G.VerbatimGreedySepRun wStar xHat remFin k =
      G.VerbatimGreedySepChain wStar 0 G.interdictBudget xHat remFin k := rfl
@[simp, grind =]
lemma verbatimGreedySepRun_iff [Fintype N] [DecidableEq N] (G : FortificationGame N)
    {wStar xHat : N → ℝ} {remFin : ℝ} {k : ℕ} : G.VerbatimGreedySepRun wStar xHat remFin k ↔
      G.VerbatimGreedySepChain wStar 0 G.interdictBudget xHat remFin k := Iff.rfl

private lemma twoAsset_y1_mem :
    (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) ∈ twoAssetKnapsackGame.recourseSet :=
  ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩

private lemma twoAsset_y0_mem :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈ twoAssetKnapsackGame.recourseSet :=
  ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩

private lemma twoAsset_y1_unique_min_at_zero {y : Fin 2 → ℝ}
    (hy : y ∈ twoAssetKnapsackGame.recourseSet)
    (hmin : IsMinOn (twoAssetKnapsackGame.recourseObj 0) twoAssetKnapsackGame.recourseSet y) :
    y = fun i ↦ if i = 0 then 0 else 1 := by
  have hle := isMinOn_iff.mp hmin _ twoAsset_y1_mem
  rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
  simp only [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost,
    dotProduct, Fin.sum_univ_two, Pi.zero_apply, mul_zero, zero_mul, add_zero] at hle
  norm_num at hle; ext i
  fin_cases i <;> rcases (Optimization.isBinary_iff (y 0)).mp (hy.1 0) with h0 | h0 <;>
    rcases (Optimization.isBinary_iff (y 1)).mp (hy.1 1) with h1 | h1 <;>
    simp [h0, h1] at hle ⊢ <;> linarith [hy.2]

private lemma twoAsset_y1_isMin_at_zero :
    IsMinOn (twoAssetKnapsackGame.recourseObj 0) twoAssetKnapsackGame.recourseSet
      (fun i ↦ if i = 0 then 0 else 1) := by
  rw [isMinOn_iff]; intro y hy; rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
  simp only [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost,
    dotProduct, Fin.sum_univ_two, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  norm_num; linarith [(hy.1 0).nonneg, hy.2]

/-- With the verbatim greedy candidate set (omitting `wStar i = 0`), on
`twoAssetKnapsackGame` at `w^* = ![0, 1]`, the unique greedy trajectory selects `i^* = 1`
(from `y^* = ![0, 1]`) and outputs `xHat = ![0, 1] ∉ interdictSetAt w^*`. -/
theorem twoAssetKnapsackGame_greedyInterdiction_verbatim_not_mem_interdictSetAt :
    let wStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    wStar ∈ twoAssetKnapsackGame.fortSet ∧
    twoAssetKnapsackGame.fortVal wStar = twoAssetKnapsackGame.optVal ∧
    twoAssetKnapsackGame.VerbatimGreedySepRun wStar wStar 0 1 ∧
    (∀ xHat remFin k, twoAssetKnapsackGame.VerbatimGreedySepRun wStar xHat remFin k →
      xHat = wStar ∧ remFin = 0 ∧ k = 1) ∧
    wStar ∉ twoAssetKnapsackGame.interdictSetAt wStar := by
  intro wStar
  have hspec := twoAssetKnapsackGame_spec; have hsep := twoAssetKnapsackGame_sep_witness
  have hw_fort : wStar ∈ twoAssetKnapsackGame.fortSet := by
    rw [mem_fortSet_iff, twoAssetKnapsackGame_fortCost, twoAssetKnapsackGame_fortBudget]
    exact ⟨fun i ↦ by fin_cases i <;> simp [wStar], by simp [dotProduct, wStar]⟩
  have hcand0 : twoAssetKnapsackGame.greedyCandSet 0 wStar
      twoAssetKnapsackGame.interdictBudget = {1} := by
    ext i; rw [mem_greedyCandSet_iff, twoAssetKnapsackGame_interdictCost,
      twoAssetKnapsackGame_interdictBudget]
    fin_cases i <;> simp [wStar]
  have hmax1 : twoAssetKnapsackGame.IsSepRatioMax wStar
      (twoAssetKnapsackGame.greedyCandSet 0 wStar twoAssetKnapsackGame.interdictBudget) 1 := by
    rw [hcand0, isSepRatioMax_iff]
    exact ⟨Finset.mem_singleton_self 1, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]⟩
  have hupd1 : Function.update (0 : Fin 2 → ℝ) 1 1 = wStar := by ext i; fin_cases i <;> simp [wStar]
  have hstep1 : twoAssetKnapsackGame.VerbatimGreedySepStep wStar 0
      twoAssetKnapsackGame.interdictBudget wStar 0 := by
    refine ⟨wStar, twoAsset_y1_mem, twoAsset_y1_isMin_at_zero, 1, hmax1, hupd1.symm, ?_⟩
    rw [twoAssetKnapsackGame_interdictBudget, twoAssetKnapsackGame_interdictCost]; norm_num
  have hemp0 : ∀ y, twoAssetKnapsackGame.greedyCandSet wStar y 0 = ∅ := fun y ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    have hc := ((twoAssetKnapsackGame.mem_greedyCandSet_iff).mp hi).2.2
    rw [twoAssetKnapsackGame_interdictCost] at hc; norm_num at hc
  have hrun_ex : twoAssetKnapsackGame.VerbatimGreedySepRun wStar wStar 0 1 := by
    rw [verbatimGreedySepRun_iff]
    obtain ⟨y1, hy1, hmin1⟩ := twoAssetKnapsackGame.exists_isMinOn_recourseObj
      hspec.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 wStar
    exact VerbatimGreedySepChain.step hstep1
      (VerbatimGreedySepChain.stop wStar 0 y1 hy1 hmin1 (hemp0 y1))
  have huniq : ∀ xHat remFin k,
      twoAssetKnapsackGame.VerbatimGreedySepRun wStar xHat remFin k →
        xHat = wStar ∧ remFin = 0 ∧ k = 1 := by
    intro xHat remFin k hrun; rw [verbatimGreedySepRun_iff] at hrun
    cases hrun with
    | stop _ _ y0 hy0 hmin0 hemp =>
      have hy0eq := twoAsset_y1_unique_min_at_zero hy0 hmin0
      change twoAssetKnapsackGame.greedyCandSet 0 y0 twoAssetKnapsackGame.interdictBudget = ∅
        at hemp
      rw [hy0eq, hcand0] at hemp; simp at hemp
    | step hstep hrest =>
      rcases (twoAssetKnapsackGame.verbatimGreedySepStep_iff).mp hstep with
        ⟨y0, hy0, hmin0, iStar, hmax, rfl, rfl⟩
      rw [twoAsset_y1_unique_min_at_zero hy0 hmin0, hcand0] at hmax
      obtain rfl : iStar = 1 :=
        Finset.mem_singleton.mp ((twoAssetKnapsackGame.isSepRatioMax_iff).mp hmax).1
      rw [hupd1, twoAssetKnapsackGame_interdictBudget, twoAssetKnapsackGame_interdictCost,
        sub_self] at hrest
      cases hrest with
      | stop _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | step hstep2 _ =>
        rcases (twoAssetKnapsackGame.verbatimGreedySepStep_iff).mp hstep2 with
          ⟨y2, _, _, i2, hmax2, _, _⟩
        have hmem2 := ((twoAssetKnapsackGame.isSepRatioMax_iff).mp hmax2).1
        rw [hemp0 y2] at hmem2; simp at hmem2
  exact ⟨hw_fort, hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hspec.2.2.2.2.2.2.2.2.2.2.1.symm,
    hrun_ex, huniq, fun hmem ↦ by
      have hle := ((twoAssetKnapsackGame.mem_interdictSetAt_iff).mp hmem).2 1
      simp only [wStar] at hle; norm_num at hle⟩

/-- Any feasible `(x, t)` in `(SEP)` satisfies `t ≤ G.interdictVal x`. -/
theorem interdictVal_ge_of_mem_sepFeasible [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} {x : N → ℝ} {t : ℝ} (hmem : (x, t) ∈ G.sepFeasible wStar) :
    t ≤ G.interdictVal x := by
  have hsep := (G.mem_sepFeasible_iff).mp hmem
  refine G.le_interdictVal hYne x fun y hy ↦ ?_
  rw [← G.sepCutRHS_eq_recourseObj]
  refine hsep.2 y ?_; rwa [G.extremePointsRecourse_eq hY]

/-- Solution-limit criterion for `(SEP)`: any `(x, t) ∈ G.sepFeasible wStar` with `θStar < t`
yields `x ∈ G.interdictSetAt wStar` and `θStar < G.fortCutRHS x wStar`. -/
theorem violated_fortCut_of_mem_sepFeasible_gt [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hw0 : ∀ i, 0 ≤ wStar i) {θStar : ℝ} {x : N → ℝ} {t : ℝ}
    (hmem : (x, t) ∈ G.sepFeasible wStar) (hgt : θStar < t) :
    x ∈ G.interdictSetAt wStar ∧ θStar < G.fortCutRHS x wStar := by
  have hx_at : x ∈ G.interdictSetAt wStar := ((G.mem_sepFeasible_iff).mp hmem).1
  rw [G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hx_at hw0]
  exact ⟨hx_at, hgt.trans_le (G.interdictVal_ge_of_mem_sepFeasible hY hYne hmem)⟩

/-- Lower-cutoff feasible set of `(SEP)` at fortification `wStar` and cutoff `cutoff`. -/
def sepCutoffFeasible [Fintype N] (G : FortificationGame N) (wStar : N → ℝ)
    (cutoff : ℝ) : Set ((N → ℝ) × ℝ) :=
  {p ∈ G.sepFeasible wStar | cutoff ≤ p.2}

lemma sepCutoffFeasible_def [Fintype N] (G : FortificationGame N) (wStar : N → ℝ) (cutoff : ℝ) :
    G.sepCutoffFeasible wStar cutoff = {p ∈ G.sepFeasible wStar | cutoff ≤ p.2} := rfl
@[simp, grind =] lemma mem_sepCutoffFeasible_iff [Fintype N] (G : FortificationGame N)
    {wStar : N → ℝ} {cutoff : ℝ} {p : (N → ℝ) × ℝ} :
    p ∈ G.sepCutoffFeasible wStar cutoff ↔ p ∈ G.sepFeasible wStar ∧ cutoff ≤ p.2 := Iff.rfl

/-- Lower-cutoff feasible set of `(SEP-L)` at fortification `wStar`, bound `l`, and `cutoff`. -/
def liftedSepCutoffFeasible [Fintype N] (G : FortificationGame N) (wStar : N → ℝ)
    (l cutoff : ℝ) : Set ((N → ℝ) × ℝ) := {p ∈ G.liftedSepFeasible wStar l | cutoff ≤ p.2}
lemma liftedSepCutoffFeasible_def [Fintype N] (G : FortificationGame N) (wStar : N → ℝ)
    (l cutoff : ℝ) : G.liftedSepCutoffFeasible wStar l cutoff =
      {p ∈ G.liftedSepFeasible wStar l | cutoff ≤ p.2} := rfl
@[simp, grind =] lemma mem_liftedSepCutoffFeasible_iff [Fintype N] (G : FortificationGame N)
    {wStar : N → ℝ} {l cutoff : ℝ} {p : (N → ℝ) × ℝ} :
    p ∈ G.liftedSepCutoffFeasible wStar l cutoff ↔
      p ∈ G.liftedSepFeasible wStar l ∧ cutoff ≤ p.2 := Iff.rfl

/-- Any `(x, t) ∈ G.sepCutoffFeasible wStar (θStar + ε)` with `0 < ε` yields a violated cut. -/
theorem violated_fortCut_of_mem_sepCutoffFeasible [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hw0 : ∀ i, 0 ≤ wStar i) {θStar ε : ℝ} (hε : 0 < ε)
    {x : N → ℝ} {t : ℝ} (hmem : (x, t) ∈ G.sepCutoffFeasible wStar (θStar + ε)) :
    x ∈ G.interdictSetAt wStar ∧ θStar < G.fortCutRHS x wStar := by
  have hc := (G.mem_sepCutoffFeasible_iff).mp hmem; have hle : θStar + ε ≤ t := hc.2
  exact G.violated_fortCut_of_mem_sepFeasible_gt hY hYne hw0 hc.1 (by linarith)

/-- Any `(x, t) ∈ G.liftedSepCutoffFeasible wStar l (θStar + ε)` with `0 < ε` yields a violated
cut. -/
theorem violated_fortCut_of_mem_liftedSepCutoffFeasible [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hw0 : ∀ i, 0 ≤ wStar i) {l θStar ε : ℝ} (hε : 0 < ε)
    {x : N → ℝ} {t : ℝ} (hmem : (x, t) ∈ G.liftedSepCutoffFeasible wStar l (θStar + ε)) :
    x ∈ G.interdictSetAt wStar ∧ θStar < G.fortCutRHS x wStar := by
  have hc := (G.mem_liftedSepCutoffFeasible_iff).mp hmem; have hle : θStar + ε ≤ t := hc.2
  have hv := G.violated_fortCut_of_mem_liftedSepFeasible hY hYne hw0 (θStar := θStar)
    hc.1 (by linarith)
  exact ⟨((G.mem_liftedSepFeasible_iff).mp hc.1).1, hv.2.2.2⟩

/-- When `(SEP)` is empty at cutoff `θStar + ε`, we have `G.fortVal wStar < θStar + ε`. -/
theorem fortVal_lt_of_sepCutoffFeasible_empty [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty) {θStar ε : ℝ}
    (hemp : G.sepCutoffFeasible wStar (θStar + ε) = ∅) : G.fortVal wStar < θStar + ε := by
  obtain ⟨p, hp, hgreat⟩ := G.exists_isGreatest_sep hY hYne hne
  have hopt : p.2 = G.fortVal wStar := by
    rw [← G.sepOptVal_eq_fortVal hY hYne hne, sepOptVal_apply, hgreat.csSup_eq]
  have hnot : p ∉ G.sepCutoffFeasible wStar (θStar + ε) := by rw [hemp]; simp
  rw [mem_sepCutoffFeasible_iff] at hnot; push Not at hnot; rw [← hopt]; exact hnot hp

/-- When `(SEP-L)` is empty at cutoff `θStar + ε` with `θStar + ε ≤ l`, we have
`G.fortVal wStar < θStar + ε`. -/
theorem fortVal_lt_of_liftedSepCutoffFeasible_empty [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (hd : ∀ i, 0 ≤ G.deprecCost i) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty)
    {l θStar ε : ℝ} (hl : θStar + ε ≤ l)
    (hemp : G.liftedSepCutoffFeasible wStar l (θStar + ε) = ∅) :
    G.fortVal wStar < θStar + ε := by
  obtain ⟨p, hp, hgreat⟩ := G.exists_isGreatest_liftedSep hY hYne hne l
  have hopt : p.2 = G.liftedSepOptVal wStar l := by rw [liftedSepOptVal_apply, hgreat.csSup_eq]
  have hnot : p ∉ G.liftedSepCutoffFeasible wStar l (θStar + ε) := by rw [hemp]; simp
  rw [mem_liftedSepCutoffFeasible_iff] at hnot; push Not at hnot
  have hlt : G.liftedSepOptVal wStar l < θStar + ε := by rw [← hopt]; exact hnot hp
  rwa [← G.liftedSepOptVal_eq_fortVal_of_le hY hYne hd hne (hlt.trans_le hl) le_rfl]

private lemma le_of_lt_add_of_int {a b ε : ℝ} (ha : ∃ n : ℤ, a = n) (hb : ∃ m : ℤ, b = m)
    (hε1 : ε ≤ 1) (hlt : a < b + ε) : a ≤ b := by
  obtain ⟨n, rfl⟩ := ha; obtain ⟨m, rfl⟩ := hb
  exact_mod_cast Int.lt_add_one_iff.mp
    (by exact_mod_cast (show (n : ℝ) < (m : ℝ) + 1 by linarith))

/-- Integer exactness of the `(SEP)` lower cutoff when `G.fortVal wStar`, `θStar` are integers
and `ε ≤ 1`. -/
theorem fortVal_le_of_sepCutoffFeasible_empty_int [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty) {θStar ε : ℝ}
    (hIntF : ∃ n : ℤ, G.fortVal wStar = n) (hIntT : ∃ m : ℤ, θStar = m)
    (hε1 : ε ≤ 1) (hemp : G.sepCutoffFeasible wStar (θStar + ε) = ∅) :
    G.fortVal wStar ≤ θStar :=
  le_of_lt_add_of_int hIntF hIntT hε1 (G.fortVal_lt_of_sepCutoffFeasible_empty hY hYne hne hemp)

/-- Integer exactness of the `(SEP-L)` lower cutoff when `G.fortVal wStar`, `θStar` are
integers, `ε ≤ 1`, and `θStar + ε ≤ l`. -/
theorem fortVal_le_of_liftedSepCutoffFeasible_empty_int [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (hd : ∀ i, 0 ≤ G.deprecCost i) {wStar : N → ℝ} (hne : (G.interdictSetAt wStar).Nonempty)
    {l θStar ε : ℝ} (hIntF : ∃ n : ℤ, G.fortVal wStar = n) (hIntT : ∃ m : ℤ, θStar = m)
    (hε1 : ε ≤ 1) (hl : θStar + ε ≤ l)
    (hemp : G.liftedSepCutoffFeasible wStar l (θStar + ε) = ∅) :
    G.fortVal wStar ≤ θStar :=
  le_of_lt_add_of_int hIntF hIntT hε1
    (G.fortVal_lt_of_liftedSepCutoffFeasible_empty hY hYne hd hne hl hemp)

/-- Stored-cut relaxation of `(SEP)` imposing interdiction cuts only for `y ∈ Y₀`. -/
def sepFeasibleSubset [Fintype N] (G : FortificationGame N) (Y₀ : Set (N → ℝ))
    (wStar : N → ℝ) : Set ((N → ℝ) × ℝ) :=
  {p | p.1 ∈ G.interdictSetAt wStar ∧ ∀ y ∈ Y₀, p.2 ≤ G.sepCutRHS y p.1}
lemma sepFeasibleSubset_def [Fintype N] (G : FortificationGame N) (Y₀ : Set (N → ℝ))
    (wStar : N → ℝ) : G.sepFeasibleSubset Y₀ wStar =
      {p | p.1 ∈ G.interdictSetAt wStar ∧ ∀ y ∈ Y₀, p.2 ≤ G.sepCutRHS y p.1} := rfl
@[simp, grind =] lemma mem_sepFeasibleSubset_iff [Fintype N] (G : FortificationGame N)
    {Y₀ : Set (N → ℝ)} {wStar : N → ℝ} {p : (N → ℝ) × ℝ} : p ∈ G.sepFeasibleSubset Y₀ wStar ↔
      p.1 ∈ G.interdictSetAt wStar ∧ ∀ y ∈ Y₀, p.2 ≤ G.sepCutRHS y p.1 := Iff.rfl

/-- Stored-cut inclusion for `(SEP)`. -/
theorem sepFeasible_subset_sepFeasibleSubset [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) {Y₀ : Set (N → ℝ)}
    (hY₀ : Y₀ ⊆ G.recourseSet) (wStar : N → ℝ) :
    G.sepFeasible wStar ⊆ G.sepFeasibleSubset Y₀ wStar := by
  intro p hp; rw [mem_sepFeasible_iff] at hp; rw [mem_sepFeasibleSubset_iff]
  refine ⟨hp.1, fun y hy ↦ hp.2 y ?_⟩; rw [G.extremePointsRecourse_eq hY]; exact hY₀ hy

/-- Stored-cut upper bound for `(SEP)` when `∅ ≠ Y₀ ⊆ G.recourseSet`. -/
theorem fortVal_le_sSup_sepFeasibleSubset [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) {Y₀ : Set (N → ℝ)}
    (hY₀ne : Y₀.Nonempty) (hY₀ : Y₀ ⊆ G.recourseSet) {wStar : N → ℝ}
    (hne : (G.interdictSetAt wStar).Nonempty) :
    G.fortVal wStar ≤ sSup (Prod.snd '' G.sepFeasibleSubset Y₀ wStar) := by
  have hYne : G.recourseSet.Nonempty := hY₀ne.mono hY₀
  obtain ⟨p, hp, _⟩ := G.exists_isGreatest_sep hY hYne hne; obtain ⟨y₀, hy₀⟩ := hY₀ne
  obtain ⟨xMax, _, hmax⟩ := Set.exists_max_image (G.interdictSetAt wStar)
    (fun x ↦ G.sepCutRHS y₀ x) (G.finite_interdictSetAt wStar) hne
  have hbdd : BddAbove (Prod.snd '' G.sepFeasibleSubset Y₀ wStar) := ⟨G.sepCutRHS y₀ xMax, by
    rintro _ ⟨q, hq, rfl⟩; rw [mem_sepFeasibleSubset_iff] at hq
    exact (hq.2 y₀ hy₀).trans (hmax q.1 hq.1)⟩
  rw [← G.sepOptVal_eq_fortVal hY hYne hne, sepOptVal_apply]
  exact csSup_le_csSup hbdd ⟨p.2, p, hp, rfl⟩
    (Set.image_mono (G.sepFeasible_subset_sepFeasibleSubset hY hY₀ wStar))

end Algorithm2AndSeparationEnhancements

/-! ### Section 3.3: Algorithm 3 (`EnumerativeStrengthening`) -/

section Algorithm3

variable {N : Type*}

/-- LP attainment for enumerative strengthening: minimizing `∑ i ∈ support xHat, dTilde i` over
nonnegative `dTilde` satisfying `G.IsEnumStrengtheningCoeff xHat dTilde` attains its minimum. -/
theorem exists_isMinOn_enumStrengtheningCoeff [Fintype N] (G : FortificationGame N)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (xHat : N → ℝ) :
    let S : Set (N → ℝ) := {dTilde | (∀ i, 0 ≤ dTilde i) ∧ G.IsEnumStrengtheningCoeff xHat dTilde}
    ∃ dTilde ∈ S, IsMinOn (fun d ↦ ∑ i ∈ support xHat, d i) S dTilde := by
  intro S
  have hne : S.Nonempty :=
    ⟨G.deprecCost, hd, G.isEnumStrengtheningCoeff_deprecCost hd hY hYne xHat⟩
  have hsub : S ⊆ Set.univ.pi (fun i ↦ Set.Icc (0 : ℝ) (G.deprecCost i)) := fun d hdMem i _ ↦
    ⟨hdMem.1 i, ((G.isEnumStrengtheningCoeff_iff xHat d).mp hdMem.2).1 i⟩
  have hbox : IsCompact (Set.univ.pi (fun i : N ↦ Set.Icc (0 : ℝ) (G.deprecCost i))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_i : ∀ i : N, Continuous (fun d : N → ℝ ↦ d i) := fun i ↦ continuous_apply i
  have hS_eq : S =
      (⋂ i : N, (fun d : N → ℝ ↦ d i) ⁻¹' Set.Ici 0) ∩
      (⋂ i : N, (fun d : N → ℝ ↦ d i) ⁻¹' Set.Iic (G.deprecCost i)) ∩
      (⋂ (P : Finset N) (_ : P ⊆ support xHat) (_ : ∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1),
        (fun d : N → ℝ ↦ ∑ i ∈ P, d i) ⁻¹'
          Set.Ici (G.interdictVal xHat - G.interdictVal (fortDrop xHat P))) := by
    ext d; simp only [S, Set.mem_ofPred_eq, isEnumStrengtheningCoeff_iff, isEnumCoeffCond_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; tauto
  have hclosed : IsClosed S := by
    rw [hS_eq]
    exact ((isClosed_iInter fun i ↦ isClosed_Ici.preimage (hcont_i i)).inter
      (isClosed_iInter fun i ↦ isClosed_Iic.preimage (hcont_i i))).inter
      (isClosed_iInter fun P ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_Ici.preimage (continuous_finsetSum P fun i _ ↦ hcont_i i))
  exact (hbox.of_isClosed_subset hclosed hsub).exists_isMinOn hne
    (continuous_finsetSum (support xHat) fun i _ ↦ hcont_i i).continuousOn

/-- Recourse-realizable reduction for enumerative strengthening: checking
`Δ_P ≤ ∑ i ∈ P, dTilde i` on fortifiable `P ⊆ support xHat` admitting `y ∈ G.recourseSet`
with `∀ i ∈ P, y i = 1` suffices for `G.IsEnumCoeffCond xHat dTilde`. -/
theorem isEnumCoeffCond_of_exists_recourse [Fintype N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {xHat dTilde : N → ℝ} (hd0 : ∀ i, 0 ≤ dTilde i)
    (hred : ∀ P ⊆ support xHat, (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) →
      (∃ y ∈ G.recourseSet, ∀ i ∈ P, y i = 1) →
      G.interdictVal xHat - G.interdictVal (fortDrop xHat P) ≤ ∑ i ∈ P, dTilde i) :
    G.IsEnumCoeffCond xHat dTilde := by
  classical
  rw [isEnumCoeffCond_iff]; intro P hP ⟨w, hw, hPw⟩
  obtain ⟨yStar, hyStar, hmin⟩ := G.exists_isMinOn_recourseObj hY hYne (fortDrop xHat P)
  let Q : Finset N := P.filter fun i ↦ yStar i = 1
  have hQP : Q ⊆ P := Finset.filter_subset _ P
  have hQbound := hred Q (hQP.trans hP) ⟨w, hw, fun i hi ↦ hPw i (hQP hi)⟩
    ⟨yStar, hyStar, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  have hobj_eq : G.recourseObj (fortDrop xHat P) yStar = G.recourseObj (fortDrop xHat Q) yStar := by
    simp only [recourseObj_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiQ : i ∈ Q
    · rw [fortDrop_of_mem (hQP hiQ), fortDrop_of_mem hiQ]
    · by_cases hiP : i ∈ P
      · have hy0 : yStar i = 0 := (hY yStar hyStar i).eq_zero_of_ne_one fun hy1 ↦
          hiQ (Finset.mem_filter.mpr ⟨hiP, hy1⟩)
        rw [hy0, mul_zero, mul_zero]
      · rw [fortDrop_of_notMem hiP, fortDrop_of_notMem fun h ↦ hiP (hQP h)]
  have hPval : G.interdictVal (fortDrop xHat P) = G.recourseObj (fortDrop xHat P) yStar :=
    le_antisymm (G.interdictVal_le_recourseObj hY (fortDrop xHat P) hyStar)
      (G.le_interdictVal hYne (fortDrop xHat P) fun _ hy ↦ hmin hy)
  have hQval : G.interdictVal (fortDrop xHat Q) ≤ G.interdictVal (fortDrop xHat P) := by
    rw [hPval, hobj_eq]; exact G.interdictVal_le_recourseObj hY (fortDrop xHat Q) hyStar
  have hsum_le : ∑ i ∈ Q, dTilde i ≤ ∑ i ∈ P, dTilde i :=
    Finset.sum_le_sum_of_subset_of_nonneg hQP fun i _ _ ↦ hd0 i
  linarith

/-- Upper bound on `Δ_P`: `Φ_I(xHat) - Φ_I(fortDrop xHat P) ≤ Φ_I(xHat) - G.recourseMinNoInterdict`.
-/
theorem interdictVal_sub_fortDrop_le_sub_recourseMinNoInterdict [Fintype N]
    (G : FortificationGame N) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {xHat : N → ℝ} (hx : ∀ i, 0 ≤ xHat i) (P : Finset N) :
    G.interdictVal xHat - G.interdictVal (fortDrop xHat P) ≤
      G.interdictVal xHat - G.recourseMinNoInterdict := by
  have h0le : ∀ i, (0 : N → ℝ) i ≤ fortDrop xHat P i := fun i ↦ by
    by_cases hi : i ∈ P <;> [rw [fortDrop_of_mem hi]; rw [fortDrop_of_notMem hi]]
    · exact le_rfl
    · exact hx i
  have hmono : G.recourseMinNoInterdict ≤ G.interdictVal (fortDrop xHat P) := by
    rw [recourseMinNoInterdict_apply]; exact G.interdictVal_mono_left hd hY hYne h0le
  linarith

/-- Single nondeterministic update step of `EnumerativeStrengthening`'s inner `while` loop. -/
def EnumWhileStep (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    (dTilde dTilde' : N → ℝ) : Prop :=
  ∑ i ∈ P, dTilde i < ΔP ∧ ∃ i ∈ P, dTilde i < G.deprecCost i ∧
    dTilde' = fun j ↦ @ite ℝ (j = i) (Classical.propDecidable _)
      (dTilde i + min (G.deprecCost i - dTilde i) (ΔP - ∑ k ∈ P, dTilde k)) (dTilde j)

lemma enumWhileStep_def (G : FortificationGame N) (P : Finset N) (ΔP : ℝ) (dTilde dTilde' : N → ℝ) :
    G.EnumWhileStep P ΔP dTilde dTilde' = (∑ i ∈ P, dTilde i < ΔP ∧
      ∃ i ∈ P, dTilde i < G.deprecCost i ∧ dTilde' = fun j ↦ @ite ℝ (j = i)
        (Classical.propDecidable _) (dTilde i + min (G.deprecCost i - dTilde i)
          (ΔP - ∑ k ∈ P, dTilde k)) (dTilde j)) := rfl
@[simp, grind =]
lemma enumWhileStep_iff (G : FortificationGame N) {P : Finset N} {ΔP : ℝ}
    {dTilde dTilde' : N → ℝ} :
    G.EnumWhileStep P ΔP dTilde dTilde' ↔ ∑ i ∈ P, dTilde i < ΔP ∧
      ∃ i ∈ P, dTilde i < G.deprecCost i ∧ dTilde' = fun j ↦ @ite ℝ (j = i)
        (Classical.propDecidable _) (dTilde i + min (G.deprecCost i - dTilde i)
          (ΔP - ∑ k ∈ P, dTilde k)) (dTilde j) := Iff.rfl

private noncomputable def enumMeasure (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    (dTilde : N → ℝ) : ℕ :=
  @ite ℕ (∑ j ∈ P, dTilde j < ΔP) (Classical.propDecidable _) 1 0 +
    (@Finset.filter N (fun j ↦ dTilde j < G.deprecCost j) (Classical.decPred _) P).card

private lemma enumMeasure_le (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    (dTilde : N → ℝ) : enumMeasure G P ΔP dTilde ≤ P.card + 1 := by
  dsimp only [enumMeasure]
  have h2 : (@Finset.filter N (fun j ↦ dTilde j < G.deprecCost j)
      (Classical.decPred _) P).card ≤ P.card := Finset.card_filter_le _ _
  split_ifs <;> omega

private lemma enumWhile_measure_lt (G : FortificationGame N) {P : Finset N} {ΔP : ℝ}
    {dTilde : N → ℝ} (hlt : ∑ i ∈ P, dTilde i < ΔP) {i : N} (hi : i ∈ P)
    (hdi : dTilde i < G.deprecCost i) :
    let δ := min (G.deprecCost i - dTilde i) (ΔP - ∑ k ∈ P, dTilde k)
    let dTilde' := fun j ↦ @ite ℝ (j = i) (Classical.propDecidable _) (dTilde i + δ) (dTilde j)
    enumMeasure G P ΔP dTilde' < enumMeasure G P ΔP dTilde := by
  classical
  intro δ dTilde'; dsimp only [enumMeasure]
  let F := @Finset.filter N (fun j ↦ dTilde j < G.deprecCost j) (Classical.decPred _) P
  let F' := @Finset.filter N (fun j ↦ dTilde' j < G.deprecCost j) (Classical.decPred _) P
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hdi) (sub_pos.mpr hlt)
  have hmono : ∀ j, dTilde j ≤ dTilde' j := fun j ↦ by
    dsimp only [dTilde']; split_ifs with hj <;> [subst hj; exact le_rfl]; linarith
  have hFsub : F' ⊆ F := fun j hj ↦ by
    simp only [Finset.mem_filter, F, F'] at hj ⊢; exact ⟨hj.1, lt_of_le_of_lt (hmono j) hj.2⟩
  have hflag1 : @ite ℕ (∑ j ∈ P, dTilde j < ΔP) (Classical.propDecidable _) 1 0 = 1 :=
    ite_eq_left hlt
  change @ite ℕ (∑ j ∈ P, dTilde' j < ΔP) (Classical.propDecidable _) 1 0 + F'.card <
    @ite ℕ (∑ j ∈ P, dTilde j < ΔP) (Classical.propDecidable _) 1 0 + F.card
  by_cases hbranch : G.deprecCost i - dTilde i ≤ ΔP - ∑ k ∈ P, dTilde k
  · have hsat : dTilde' i = G.deprecCost i := by
      dsimp only [dTilde', δ]; rw [ite_eq_left rfl, min_eq_left hbranch]; ring
    have hiF' : i ∉ F' := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
    have hcard : F'.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hFsub, fun heq ↦ hiF' (heq ▸ Finset.mem_filter.mpr ⟨hi, hdi⟩)⟩)
    have hflag2 : @ite ℕ (∑ j ∈ P, dTilde' j < ΔP) (Classical.propDecidable _) 1 0 ≤ 1 := by
      split_ifs <;> omega
    omega
  · have hδeq : δ = ΔP - ∑ k ∈ P, dTilde k := min_eq_right (not_le.mp hbranch).le
    have hsum_d := Finset.add_sum_erase P dTilde hi
    have hsum_d' := Finset.add_sum_erase P dTilde' hi
    have hrest : ∑ x ∈ P.erase i, dTilde' x = ∑ x ∈ P.erase i, dTilde x :=
      Finset.sum_congr rfl fun x hx ↦ by
        dsimp only [dTilde']; exact ite_eq_right (Finset.ne_of_mem_erase hx)
    have hi_eq : dTilde' i = dTilde i + δ := by dsimp only [dTilde']; exact ite_eq_left rfl
    have hsum_eq : ∑ j ∈ P, dTilde' j = ΔP := by linarith
    have hflag2 : @ite ℕ (∑ j ∈ P, dTilde' j < ΔP) (Classical.propDecidable _) 1 0 = 0 :=
      ite_eq_right (by linarith)
    have hcard : F'.card ≤ F.card := Finset.card_le_card hFsub
    omega

/-- Fuel-indexed auxiliary loop for `enumWhileLoop`. -/
noncomputable def enumWhileAux (G : FortificationGame N) (P : Finset N) (ΔP : ℝ) :
    ℕ → (N → ℝ) → N → ℝ
  | 0, dTilde => dTilde
  | n + 1, dTilde =>
      if h : ∑ i ∈ P, dTilde i < ΔP ∧ ∃ i ∈ P, dTilde i < G.deprecCost i then
        let i := h.2.choose
        let δ := min (G.deprecCost i - dTilde i) (ΔP - ∑ k ∈ P, dTilde k)
        let dTilde' :=
          fun j ↦ @ite ℝ (j = i) (Classical.propDecidable _) (dTilde i + δ) (dTilde j)
        G.enumWhileAux P ΔP n dTilde'
      else dTilde

@[simp, grind =] lemma enumWhileAux_zero (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    (dTilde : N → ℝ) : G.enumWhileAux P ΔP 0 dTilde = dTilde := rfl
@[simp, grind =] lemma enumWhileAux_succ (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    (n : ℕ) (dTilde : N → ℝ) : G.enumWhileAux P ΔP (n + 1) dTilde =
      if h : ∑ i ∈ P, dTilde i < ΔP ∧ ∃ i ∈ P, dTilde i < G.deprecCost i then
        let i := h.2.choose
        let δ := min (G.deprecCost i - dTilde i) (ΔP - ∑ k ∈ P, dTilde k)
        G.enumWhileAux P ΔP n
          (fun j ↦ @ite ℝ (j = i) (Classical.propDecidable _) (dTilde i + δ) (dTilde j))
      else dTilde := rfl

/-- Constructive terminating inner `while` loop of `EnumerativeStrengthening`. -/
noncomputable def enumWhileLoop (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    (dTilde : N → ℝ) : N → ℝ :=
  G.enumWhileAux P ΔP (P.card + 1) dTilde

lemma enumWhileLoop_def (G : FortificationGame N) (P : Finset N) (ΔP : ℝ) (dTilde : N → ℝ) :
    G.enumWhileLoop P ΔP dTilde = G.enumWhileAux P ΔP (P.card + 1) dTilde := rfl
@[simp, grind =] lemma enumWhileLoop_apply (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    (dTilde : N → ℝ) (i : N) :
    G.enumWhileLoop P ΔP dTilde i = G.enumWhileAux P ΔP (P.card + 1) dTilde i := rfl

private lemma enumWhileAux_spec (G : FortificationGame N) (P : Finset N) (ΔP : ℝ) :
    ∀ (n : ℕ) (dTilde : N → ℝ), (∀ j, dTilde j ≤ G.enumWhileAux P ΔP n dTilde j) ∧
      ((∀ j, dTilde j ≤ G.deprecCost j) →
        ∀ j, G.enumWhileAux P ΔP n dTilde j ≤ G.deprecCost j) ∧
      (enumMeasure G P ΔP dTilde ≤ n →
        G.enumWhileAux P ΔP n dTilde = G.enumWhileAux P ΔP (n + 1) dTilde ∧
        ((∀ j, dTilde j ≤ G.deprecCost j) → ΔP ≤ ∑ i ∈ P, G.deprecCost i →
          ΔP ≤ ∑ i ∈ P, G.enumWhileAux P ΔP n dTilde i)) := by
  classical
  intro n; induction n with
  | zero =>
    intro dTilde; refine ⟨fun _ ↦ le_rfl, fun hd1 ↦ hd1, fun hm ↦ ?_⟩
    have hnot_lt : ¬ ∑ j ∈ P, dTilde j < ΔP := by
      dsimp only [enumMeasure] at hm; split_ifs at hm <;> omega
    refine ⟨by dsimp only [enumWhileAux]; rw [dite_eq_right fun h ↦ hnot_lt h.1],
      fun _ _ ↦ not_lt.mp hnot_lt⟩
  | succ n ih =>
    intro dTilde
    by_cases h : ∑ i ∈ P, dTilde i < ΔP ∧ ∃ i ∈ P, dTilde i < G.deprecCost i
    · let i := h.2.choose; let δ := min (G.deprecCost i - dTilde i) (ΔP - ∑ k ∈ P, dTilde k)
      let dTilde' := fun j ↦ @ite ℝ (j = i) (Classical.propDecidable _) (dTilde i + δ) (dTilde j)
      have hδ : 0 < δ := lt_min (sub_pos.mpr h.2.choose_spec.2) (sub_pos.mpr h.1)
      have hmono : ∀ j, dTilde j ≤ dTilde' j := fun j ↦ by
        dsimp only [dTilde']; split_ifs with hj <;> [subst hj; exact le_rfl]; linarith
      have hle : (∀ j, dTilde j ≤ G.deprecCost j) → ∀ j, dTilde' j ≤ G.deprecCost j :=
        fun hd1 j ↦ by
          dsimp only [dTilde']; split_ifs with hj
          · rw [hj]; linarith [min_le_left (G.deprecCost i - dTilde i) (ΔP - ∑ m ∈ P, dTilde m)]
          · exact hd1 j
      have hEq1 : G.enumWhileAux P ΔP (n + 1) dTilde = G.enumWhileAux P ΔP n dTilde' :=
        dite_eq_left h
      have hEq2 : G.enumWhileAux P ΔP (n + 2) dTilde = G.enumWhileAux P ΔP (n + 1) dTilde' :=
        dite_eq_left h
      obtain ⟨ih1, ih2, ih3⟩ := ih dTilde'
      refine ⟨fun j ↦ by rw [hEq1]; exact (hmono j).trans (ih1 j),
        fun hd1 j ↦ by rw [hEq1]; exact ih2 (hle hd1) j, fun hm ↦ ?_⟩
      have hmlt : enumMeasure G P ΔP dTilde' < enumMeasure G P ΔP dTilde :=
        G.enumWhile_measure_lt h.1 h.2.choose_spec.1 h.2.choose_spec.2
      obtain ⟨heq_step, hsum_step⟩ := ih3 (Nat.lt_succ_iff.mp (lt_of_lt_of_le hmlt hm))
      exact ⟨by rw [hEq1, hEq2, heq_step], fun hd1 hcap ↦ by
        rw [hEq1]; exact hsum_step (hle hd1) hcap⟩
    · have hEq1 : G.enumWhileAux P ΔP (n + 1) dTilde = dTilde := dite_eq_right h
      have hEq2 : G.enumWhileAux P ΔP (n + 2) dTilde = dTilde := dite_eq_right h
      refine ⟨fun j ↦ by rw [hEq1], fun hd1 j ↦ by rw [hEq1]; exact hd1 j, fun _ ↦
        ⟨by rw [hEq1, hEq2], fun _ hcap ↦ ?_⟩⟩
      rw [hEq1]; push Not at h
      by_cases hlt : ∑ i ∈ P, dTilde i < ΔP
      · exact hcap.trans (Finset.sum_le_sum (h hlt))
      · exact not_lt.mp hlt

private lemma enumWhileAux_eq_of_le (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    {n m : ℕ} (hnm : n ≤ m) {dTilde : N → ℝ} (hm : enumMeasure G P ΔP dTilde ≤ n) :
    G.enumWhileAux P ΔP n dTilde = G.enumWhileAux P ΔP m dTilde := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (ih (by omega)).trans ((G.enumWhileAux_spec P ΔP (n + d) dTilde).2.2 (by omega)).1

/-- Each active step of `enumWhileLoop` satisfies `G.EnumWhileStep` and preserves output. -/
theorem enumWhileLoop_step_of_cond (G : FortificationGame N) {P : Finset N} {ΔP : ℝ}
    {dTilde : N → ℝ} (hlt : ∑ i ∈ P, dTilde i < ΔP) (hex : ∃ i ∈ P, dTilde i < G.deprecCost i) :
    let i := hex.choose
    let δ := min (G.deprecCost i - dTilde i) (ΔP - ∑ k ∈ P, dTilde k)
    let dTilde' := fun j ↦ @ite ℝ (j = i) (Classical.propDecidable _) (dTilde i + δ) (dTilde j)
    G.EnumWhileStep P ΔP dTilde dTilde' ∧
      G.enumWhileLoop P ΔP dTilde = G.enumWhileLoop P ΔP dTilde' := by
  classical
  have hcond : ∑ i ∈ P, dTilde i < ΔP ∧ ∃ i ∈ P, dTilde i < G.deprecCost i := ⟨hlt, hex⟩
  refine ⟨⟨hlt, hex.choose, hex.choose_spec.1, hex.choose_spec.2, rfl⟩, ?_⟩
  rw [enumWhileLoop_def, enumWhileLoop_def]; dsimp only [enumWhileAux]; rw [dite_eq_left hcond]
  have hmlt : enumMeasure G P ΔP (fun j ↦ @ite ℝ (j = hex.choose) (Classical.propDecidable _)
      (dTilde hex.choose + min (G.deprecCost hex.choose - dTilde hex.choose)
        (ΔP - ∑ k ∈ P, dTilde k)) (dTilde j)) < enumMeasure G P ΔP dTilde :=
    G.enumWhile_measure_lt hlt hex.choose_spec.1 hex.choose_spec.2
  have hmle := enumMeasure_le G P ΔP dTilde
  exact G.enumWhileAux_eq_of_le P ΔP (Nat.le_succ _) (by omega)

/-- `enumWhileLoop` is coordinatewise monotone (`dTilde ≤ G.enumWhileLoop P ΔP dTilde`). -/
theorem enumWhileLoop_mono (G : FortificationGame N) (P : Finset N) (ΔP : ℝ) (dTilde : N → ℝ) :
    ∀ j, dTilde j ≤ G.enumWhileLoop P ΔP dTilde j :=
  (G.enumWhileAux_spec P ΔP (P.card + 1) dTilde).1

/-- `enumWhileLoop` preserves `dTilde ≤ G.deprecCost`. -/
theorem enumWhileLoop_le_deprecCost (G : FortificationGame N) (P : Finset N) (ΔP : ℝ)
    {dTilde : N → ℝ} (hd1 : ∀ j, dTilde j ≤ G.deprecCost j) :
    ∀ j, G.enumWhileLoop P ΔP dTilde j ≤ G.deprecCost j :=
  (G.enumWhileAux_spec P ΔP (P.card + 1) dTilde).2.1 hd1

/-- Postcondition of `enumWhileLoop`: when `dTilde ≤ G.deprecCost` and `ΔP ≤ ∑ i ∈ P, d_i`,
the output satisfies `ΔP ≤ ∑ i ∈ P, G.enumWhileLoop P ΔP dTilde i`. -/
theorem sum_enumWhileLoop_ge (G : FortificationGame N) (P : Finset N) {ΔP : ℝ}
    (hcap : ΔP ≤ ∑ i ∈ P, G.deprecCost i) {dTilde : N → ℝ}
    (hd1 : ∀ j, dTilde j ≤ G.deprecCost j) :
    ΔP ≤ ∑ i ∈ P, G.enumWhileLoop P ΔP dTilde i :=
  ((G.enumWhileAux_spec P ΔP (P.card + 1) dTilde).2.2 (enumMeasure_le G P ΔP dTilde)).2 hd1 hcap

/-- Recursive pass of `EnumerativeStrengthening` over `L : List (Finset N)`, returning early
when `dNext = G.deprecCost`. -/
noncomputable def enumStrengthenAux [Fintype N] (G : FortificationGame N) (xHat : N → ℝ) :
    List (Finset N) → (N → ℝ) → N → ℝ
  | [], dTilde => dTilde
  | P :: rest, dTilde =>
      let ΔP := G.interdictVal xHat - G.interdictVal (fortDrop xHat P)
      let dNext := G.enumWhileLoop P ΔP dTilde
      @ite (N → ℝ) (dNext = G.deprecCost) (Classical.propDecidable _)
        dNext (G.enumStrengthenAux xHat rest dNext)

@[simp, grind =] lemma enumStrengthenAux_nil [Fintype N] (G : FortificationGame N)
    (xHat dTilde : N → ℝ) : G.enumStrengthenAux xHat [] dTilde = dTilde := rfl
@[simp, grind =] lemma enumStrengthenAux_cons [Fintype N] (G : FortificationGame N)
    (xHat : N → ℝ) (P : Finset N) (rest : List (Finset N)) (dTilde : N → ℝ) :
    G.enumStrengthenAux xHat (P :: rest) dTilde =
      let ΔP := G.interdictVal xHat - G.interdictVal (fortDrop xHat P)
      let dNext := G.enumWhileLoop P ΔP dTilde
      @ite (N → ℝ) (dNext = G.deprecCost) (Classical.propDecidable _)
        dNext (G.enumStrengthenAux xHat rest dNext) := rfl

/-- Constructive `EnumerativeStrengthening` pass over `L : List (Finset N)` starting from `0`. -/
noncomputable def enumStrengthenList [Fintype N] (G : FortificationGame N) (xHat : N → ℝ)
    (L : List (Finset N)) : N → ℝ := G.enumStrengthenAux xHat L 0
lemma enumStrengthenList_def [Fintype N] (G : FortificationGame N) (xHat : N → ℝ)
    (L : List (Finset N)) : G.enumStrengthenList xHat L = G.enumStrengthenAux xHat L 0 := rfl
@[simp, grind =] lemma enumStrengthenList_apply [Fintype N] (G : FortificationGame N)
    (xHat : N → ℝ) (L : List (Finset N)) (i : N) :
    G.enumStrengthenList xHat L i = G.enumStrengthenAux xHat L 0 i := rfl

private lemma enumStrengthenAux_bounds [Fintype N] (G : FortificationGame N) (xHat : N → ℝ)
    (L : List (Finset N)) (dTilde : N → ℝ) (hd1 : ∀ i, dTilde i ≤ G.deprecCost i) :
    (∀ i, dTilde i ≤ G.enumStrengthenAux xHat L dTilde i) ∧
      (∀ i, G.enumStrengthenAux xHat L dTilde i ≤ G.deprecCost i) := by
  induction L generalizing dTilde with
  | nil => exact ⟨fun _ ↦ le_rfl, hd1⟩
  | cons P rest ih =>
    dsimp only [enumStrengthenAux]
    let ΔP := G.interdictVal xHat - G.interdictVal (fortDrop xHat P)
    let dNext := G.enumWhileLoop P ΔP dTilde
    have h1 := G.enumWhileLoop_mono P ΔP dTilde; have h2 := G.enumWhileLoop_le_deprecCost P ΔP hd1
    obtain ⟨ih1, ih2⟩ := ih dNext h2
    split_ifs <;> [exact ⟨h1, h2⟩; exact ⟨fun i ↦ (h1 i).trans (ih1 i), ih2⟩]

/-- Coordinate bounds `0 ≤ dTilde i ≤ G.deprecCost i` for `enumStrengthenList`. -/
theorem enumStrengthenList_bounds [Fintype N] (G : FortificationGame N)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (xHat : N → ℝ) (L : List (Finset N)) (i : N) :
    0 ≤ G.enumStrengthenList xHat L i ∧ G.enumStrengthenList xHat L i ≤ G.deprecCost i :=
  ⟨(G.enumStrengthenAux_bounds xHat L 0 hd).1 i, (G.enumStrengthenAux_bounds xHat L 0 hd).2 i⟩

private lemma interdictVal_sub_fortDrop_le_sum_deprecCost [Fintype N] (G : FortificationGame N)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {xHat : N → ℝ} {R : Finset N} (hR : R ⊆ support xHat) :
    G.interdictVal xHat - G.interdictVal (fortDrop xHat R) ≤ ∑ i ∈ R, G.deprecCost i := by
  classical
  refine sub_le_comm.mp (G.le_interdictVal hYne (fortDrop xHat R) fun y hy ↦ ?_)
  have hle : G.interdictVal xHat ≤ G.recourseObj xHat y := G.interdictVal_le_recourseObj hY xHat hy
  have hdiff : G.recourseObj xHat y - G.recourseObj (fortDrop xHat R) y =
      ∑ i ∈ R, G.deprecCost i * y i := by
    simp only [recourseObj_apply]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl R]
    have h1 : ∑ i ∈ R,
        (G.deprecCost i * xHat i * y i - G.deprecCost i * fortDrop xHat R i * y i) =
        ∑ i ∈ R, G.deprecCost i * y i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mem_support_iff.mp (hR hi), fortDrop_of_mem hi]; ring
    have h2 : ∑ i ∈ Rᶜ,
        (G.deprecCost i * xHat i * y i - G.deprecCost i * fortDrop xHat R i * y i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [fortDrop_of_notMem (Finset.mem_compl.mp hi), sub_self]
    rw [h1, h2, add_zero]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ R) ↦
    mul_le_of_le_one_right (hd i) (hY y hy i).le_one]

private lemma enumStrengthenAux_mem_le [Fintype N] (G : FortificationGame N)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (xHat : N → ℝ) (L : List (Finset N))
    (hLsub : ∀ P ∈ L, P ⊆ support xHat) {dTilde : N → ℝ}
    (hd1 : ∀ i, dTilde i ≤ G.deprecCost i) :
    ∀ P ∈ L, G.interdictVal xHat - G.interdictVal (fortDrop xHat P) ≤
      ∑ i ∈ P, G.enumStrengthenAux xHat L dTilde i := by
  induction L generalizing dTilde with
  | nil => intro P hP; simp at hP
  | cons Q rest ih =>
    intro P hP; dsimp only [enumStrengthenAux]
    let ΔQ := G.interdictVal xHat - G.interdictVal (fortDrop xHat Q)
    let dNext := G.enumWhileLoop Q ΔQ dTilde
    have hdNext := G.enumWhileLoop_le_deprecCost Q ΔQ hd1
    have hPcap := G.interdictVal_sub_fortDrop_le_sum_deprecCost hd hY hYne (hLsub P hP)
    have hQcap := G.interdictVal_sub_fortDrop_le_sum_deprecCost hd hY hYne
      (hLsub Q List.mem_cons_self)
    rcases List.mem_cons.mp hP with rfl | hPrest
    · have hQge : ΔQ ≤ ∑ i ∈ P, dNext i := G.sum_enumWhileLoop_ge P hQcap hd1
      split_ifs <;> [exact hQge; exact hQge.trans (Finset.sum_le_sum fun i _ ↦
        (G.enumStrengthenAux_bounds xHat rest dNext hdNext).1 i)]
    · split_ifs with heq
      · have heq' : G.enumWhileLoop Q ΔQ dTilde = G.deprecCost := heq; rw [heq']; exact hPcap
      · exact ih (fun R hR ↦ hLsub R (List.mem_cons_of_mem Q hR)) hdNext P hPrest

/-- Soundness of `enumStrengthenList`: when `L` covers every nonempty fortifiable
recourse-realizable subset `P ⊆ support xHat`, the output satisfies
`G.IsEnumStrengtheningCoeff`. -/
theorem enumStrengthenList_isEnumStrengtheningCoeff [Fintype N] (G : FortificationGame N)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (xHat : N → ℝ) (L : List (Finset N))
    (hLsub : ∀ P ∈ L, P ⊆ support xHat)
    (hLcov : ∀ P ⊆ support xHat, P.Nonempty → (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) →
      (∃ y ∈ G.recourseSet, ∀ i ∈ P, y i = 1) → P ∈ L) :
    G.IsEnumStrengtheningCoeff xHat (G.enumStrengthenList xHat L) := by
  have hbounds := G.enumStrengthenList_bounds hd xHat L
  refine (G.isEnumStrengtheningCoeff_iff xHat (G.enumStrengthenList xHat L)).mpr
    ⟨fun i ↦ (hbounds i).2, G.isEnumCoeffCond_of_exists_recourse hY hYne
      (fun i ↦ (hbounds i).1) fun P hPsub hPw hPy ↦ ?_⟩
  by_cases hPne : P.Nonempty
  · exact G.enumStrengthenAux_mem_le hd hY hYne xHat L hLsub hd P (hLcov P hPsub hPne hPw hPy)
  · rw [Finset.not_nonempty_iff_eq_empty] at hPne; subst hPne
    simp [show fortDrop xHat (∅ : Finset N) = xHat from
      funext fun i ↦ fortDrop_of_notMem (Finset.notMem_empty i)]

/-- Specialization of `enumStrengthenList_isEnumStrengtheningCoeff` when `L` covers all nonempty
fortifiable subsets `P ⊆ support xHat`. -/
theorem enumStrengthenList_isEnumStrengtheningCoeff_of_fortifiable [Fintype N]
    (G : FortificationGame N) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (xHat : N → ℝ) (L : List (Finset N)) (hLsub : ∀ P ∈ L, P ⊆ support xHat)
    (hLcov : ∀ P ⊆ support xHat, P.Nonempty → (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) → P ∈ L) :
    G.IsEnumStrengtheningCoeff xHat (G.enumStrengthenList xHat L) :=
  G.enumStrengthenList_isEnumStrengtheningCoeff hd hY hYne xHat L hLsub
    fun P hP hne hw _ ↦ hLcov P hP hne hw

end Algorithm3

/-! ### Intended-domain witness verification -/

section Witness

/-- End-to-end verification on `twoAssetKnapsackGame` exercising `InitialCutRun`, corrected
`GreedySepRun`, lower cutoff (`sepCutoffFeasible` and `liftedSepCutoffFeasible`), and
`enumStrengthenList` (returning `dTilde = ![0, 1]`). -/
theorem twoAssetKnapsackGame_algorithms_witness :
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let w₁ : Fin 2 → ℝ := xStar
    let dTilde : Fin 2 → ℝ := xStar
    twoAssetKnapsackGame.InitialCutRun 1 xStar
        (twoAssetKnapsackGame.interdictBudget - twoAssetKnapsackGame.interdictCost 1) 0 ∧
      xStar ∈ twoAssetKnapsackGame.interdictSet ∧ twoAssetKnapsackGame.fortCutRHS xStar w₁ ≤ -3 ∧
      twoAssetKnapsackGame.GreedySepRun 0 xStar 0 1 ∧
      xStar ∈ twoAssetKnapsackGame.interdictSetAt 0 ∧
      (-3 : ℝ) < twoAssetKnapsackGame.fortCutRHS xStar 0 ∧
      twoAssetKnapsackGame.GreedySepRun w₁ 0 twoAssetKnapsackGame.interdictBudget 0 ∧
      (0 : Fin 2 → ℝ) ∈ twoAssetKnapsackGame.interdictSetAt w₁ ∧
      (xStar, (-2 : ℝ)) ∈ twoAssetKnapsackGame.sepCutoffFeasible 0 (-5 / 2) ∧
      (xStar, (-2 : ℝ)) ∈ twoAssetKnapsackGame.liftedSepCutoffFeasible 0 (-2) (-5 / 2) ∧
      twoAssetKnapsackGame.sepCutoffFeasible w₁ (-5 / 2) = ∅ ∧
      twoAssetKnapsackGame.liftedSepCutoffFeasible w₁ (-2) (-5 / 2) = ∅ ∧
      twoAssetKnapsackGame.fortVal w₁ ≤ -3 ∧
      twoAssetKnapsackGame.enumStrengthenList xStar [{1}] = dTilde ∧
      twoAssetKnapsackGame.IsEnumStrengtheningCoeff xStar
        (twoAssetKnapsackGame.enumStrengthenList xStar [{1}]) ∧
      twoAssetKnapsackGame.enumCutRHS
        (twoAssetKnapsackGame.enumStrengthenList xStar [{1}]) xStar w₁ = -3 := by
  intro xStar w₁ dTilde
  have hspec := twoAssetKnapsackGame_spec; have hBi := hspec.2.2.2.2.2.1
  have hYne := hspec.2.2.2.2.2.2.2.1; have hYbin := hspec.2.2.2.2.2.2.2.2.1
  have hsep := twoAssetKnapsackGame_sep_witness
  have hstr := twoAssetKnapsackGame_strengthening_witness
  have hval_xStar : twoAssetKnapsackGame.interdictVal xStar = -2 := by
    have hfort := hstr.2.2.2.2.2.2.1
    rw [fortCutRHS_apply, twoAssetKnapsackGame_deprecCost] at hfort
    rw [show ∑ i : Fin 2, (if i = 0 then (2 : ℝ) else 3) * xStar i * w₁ i = 3 by
      simp [Fin.sum_univ_two, xStar, w₁]] at hfort; linarith
  have hxStar_min : IsMinOn (twoAssetKnapsackGame.recourseObj xStar)
      twoAssetKnapsackGame.recourseSet (fun i ↦ if i = 0 then 1 else 0) := by
    rw [isMinOn_iff]; intro y hy; rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
    simp [recourseObj_apply, dotProduct, Fin.sum_univ_two, xStar]; linarith [(hy.1 0).le_one]
  have halg1 : twoAssetKnapsackGame.InitialCutRun 1 xStar
      (twoAssetKnapsackGame.interdictBudget - twoAssetKnapsackGame.interdictCost 1) 0 := by
    rw [initialCutRun_iff, show Pi.single (1 : Fin 2) (1 : ℝ) = xStar by
      ext i; fin_cases i <;> simp [xStar]]
    refine InitialCutChain.stop xStar _ _ twoAsset_y0_mem hxStar_min ?_
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    have hc := ((twoAssetKnapsackGame.mem_greedyCandSet_iff).mp hi).2.2
    rw [twoAssetKnapsackGame_interdictBudget, twoAssetKnapsackGame_interdictCost] at hc
    fin_cases i <;> norm_num at hc
  have halg2_0 : twoAssetKnapsackGame.GreedySepRun 0 xStar 0 1 := by
    have hcand : twoAssetKnapsackGame.greedySepCandSet 0 0 xStar
        twoAssetKnapsackGame.interdictBudget = {1} := by
      ext i; rw [mem_greedySepCandSet_iff]; fin_cases i <;> simp [xStar]
    rw [greedySepRun_iff]
    refine GreedySepChain.step ⟨xStar, twoAsset_y1_mem, twoAsset_y1_isMin_at_zero, 1,
      by rw [hcand, isSepRatioMax_iff]; exact ⟨Finset.mem_singleton_self 1,
        fun j hj ↦ by rw [Finset.mem_singleton.mp hj]⟩,
      (by ext i; fin_cases i <;> simp [xStar] :
        Function.update (0 : Fin 2 → ℝ) 1 1 = xStar).symm, rfl⟩ ?_
    rw [show twoAssetKnapsackGame.interdictBudget - twoAssetKnapsackGame.interdictCost 1 = 0 by
      simp]
    refine GreedySepChain.stop xStar 0 _ twoAsset_y0_mem hxStar_min ?_
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    have hc := ((twoAssetKnapsackGame.mem_greedySepCandSet_iff).mp hi).2.2.2
    simp at hc; norm_num at hc
  have halg2_w1 :
      twoAssetKnapsackGame.GreedySepRun w₁ 0 twoAssetKnapsackGame.interdictBudget 0 := by
    rw [greedySepRun_iff]; refine GreedySepChain.stop 0 _ xStar twoAsset_y1_mem
      twoAsset_y1_isMin_at_zero (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        have hm := (twoAssetKnapsackGame.mem_greedySepCandSet_iff).mp hi
        fin_cases i <;> simp [w₁, xStar] at hm)
  have henum_eq : twoAssetKnapsackGame.enumStrengthenList xStar [{1}] = dTilde := by
    have hdrop1 : fortDrop xStar ({1} : Finset (Fin 2)) = 0 := by
      ext i; fin_cases i <;> simp [xStar]
    have hdelta : twoAssetKnapsackGame.interdictVal xStar -
        twoAssetKnapsackGame.interdictVal (fortDrop xStar {1}) = 1 := by
      rw [hdrop1, hval_xStar, hsep.2.2.2.2.2.2.2.2.2.2.2.2.1]; norm_num
    have hwhile1 : twoAssetKnapsackGame.enumWhileLoop ({1} : Finset (Fin 2)) 1 0 = dTilde := by
      have hcond1 : ∑ i ∈ ({1} : Finset (Fin 2)), (0 : Fin 2 → ℝ) i < 1 ∧
          ∃ i ∈ ({1} : Finset (Fin 2)), (0 : Fin 2 → ℝ) i < twoAssetKnapsackGame.deprecCost i :=
        ⟨by norm_num, 1, Finset.mem_singleton_self 1, by simp⟩
      have hstep := twoAssetKnapsackGame.enumWhileLoop_step_of_cond
        (P := ({1} : Finset (Fin 2))) (ΔP := 1) (dTilde := 0) hcond1.1 hcond1.2
      have hupd : (fun j ↦ @ite ℝ (j = hcond1.2.choose) (Classical.propDecidable _)
          ((0 : Fin 2 → ℝ) hcond1.2.choose + min (twoAssetKnapsackGame.deprecCost hcond1.2.choose -
            (0 : Fin 2 → ℝ) hcond1.2.choose) (1 - ∑ k ∈ ({1} : Finset (Fin 2)),
            (0 : Fin 2 → ℝ) k)) ((0 : Fin 2 → ℝ) j)) = dTilde := by
        ext j; rw [Finset.mem_singleton.mp hcond1.2.choose_spec.1, twoAssetKnapsackGame_deprecCost]
        fin_cases j <;> simp [dTilde, xStar]
      rw [hstep.2, hupd, enumWhileLoop_def, show ({1} : Finset (Fin 2)).card + 1 = 2 by simp,
        enumWhileAux_succ, dite_eq_right]
      intro h; have hlt := h.1; simp [dTilde, xStar] at hlt
    have hne_deprec : dTilde ≠ twoAssetKnapsackGame.deprecCost := fun heq ↦ by
      have h1 := congr_fun heq 1; rw [twoAssetKnapsackGame_deprecCost] at h1
      simp only [dTilde, xStar] at h1; norm_num at h1
    rw [enumStrengthenList_def, enumStrengthenAux_cons]; dsimp only
    rw [hdelta, hwhile1, ite_eq_right hne_deprec, enumStrengthenAux_nil]
  refine ⟨halg1, hstr.2.2.1, ((twoAssetKnapsackGame.isFortCutFeasible_iff w₁ (-3)).mp
      hsep.2.2.2.2.2.2.2.2.2.2.1).2 xStar hstr.2.2.1,
    halg2_0, halg2_0.mem_interdictSetAt hBi fun _ ↦ by norm_num, hsep.2.2.2.2.2.1, halg2_w1,
    hsep.2.2.2.2.2.2.2.2.2.2.2.1,
    (twoAssetKnapsackGame.mem_sepCutoffFeasible_iff).mpr ⟨hsep.1, by norm_num⟩,
    (twoAssetKnapsackGame.mem_liftedSepCutoffFeasible_iff).mpr ⟨hsep.2.1, by norm_num⟩,
    ?_, ?_, by linarith [hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2], henum_eq, henum_eq ▸ hstr.2.2.2.1,
    henum_eq ▸ hstr.2.2.2.2.2.2.2.1⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨x, t⟩ hmem
    have hc := (twoAssetKnapsackGame.mem_sepCutoffFeasible_iff).mp hmem
    linarith [twoAssetKnapsackGame.interdictVal_ge_of_mem_sepFeasible hYbin hYne hc.1,
      twoAssetKnapsackGame.interdictVal_le_fortVal ((twoAssetKnapsackGame.mem_sepFeasible_iff).mp
        hc.1).1, hc.2, hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  · rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨x, t⟩ hmem
    have hc := (twoAssetKnapsackGame.mem_liftedSepCutoffFeasible_iff).mp hmem
    linarith [twoAssetKnapsackGame.interdictVal_ge_of_mem_liftedSepFeasible hYbin hYne hc.1,
      twoAssetKnapsackGame.interdictVal_le_fortVal
        ((twoAssetKnapsackGame.mem_liftedSepFeasible_iff).mp hc.1).1,
      hc.2, hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

end Witness

end FortificationGame

end Papers.arxiv_2111_13400
