module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonGaussianLimit
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2111_03526.Moments

/-!
# Moment Pair Decompositions, Disjoint-Pair Approximations, and Gaussian Limits

Develops the central-moment combinatorics and Gaussian subsequence-reduction machinery used across
the three regimes of Section 3 (`\label{sec:mainProofIf}`) of
`solutions-systems-draft_06.tex`:

1. **Tuple central-moment expansion (`\label{eq:kth_moment}`)**: `goodTupleFinset`
   (`𝔖_k`), `pairedTupleFinset` (`𝔖'_k`), exact reduction of
   `centralMoment (typeSolCount A Pset b n) k (randIntSet n p)` to `goodTupleFinset`, and the
   nonnegative `pairCov` sum for `Var[typeSolCount]`.
2. **Fixed-point-free involutions and disjoint-pair products**: `fpfInvolutionFinset` with
   cardinality `(2 * t)! / (2 ^ t * t!)`, exact factorization of `pairedTupleFinset` integrals over
   orbit pairs, and `disjointPairProdSum` error bounds against `(∑ pairCov) ^ t`.
3. **Standardized random variables and Gaussian subsequence principle**: `stdRV`,
   `\label{eq:moment_goal}` to `TendstoInDistribution` via the method of moments, and compactness
   subsequence reduction over `[0, 1]` splitting into `0 < a < 1`, `a = 1`, and `a = 0`.

## Main declarations

* `goodTupleFinset`, `pairedTupleFinset`,
  `centralMoment_typeSolCount_eq_sum_goodTupleFinset`,
  `variance_typeSolCount_eq_sum_goodTupleFinset_two`: exact `k`-th central
  moment (`\label{eq:kth_moment}`) and variance expansions.
* `fpfInvolutionFinset`, `card_fpfInvolutionFinset_two_mul`,
  `sum_pairedTupleFinset_integral_eq`,
  `disjointPairProdSum`, `pow_sub_disjointPairProdSum_le`:
  fixed-point-free involution counting and disjoint-pair sum approximation.
* `stdRV`, `tendstoInDistribution_gaussianReal_of_moment_goal`,
  `tendstoInDistribution_gaussianReal_of_cases_Icc`: method-of-moments criterion
  (`\label{eq:moment_goal}`) and `[0, 1]`-limit subsequence reduction.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:mainProofIf}`:
* `\label{eq:moment_goal}`: `tendstoInDistribution_gaussianReal_of_moment_goal`.
* `\label{eq:kth_moment}`: `centralMoment_typeSolCount_eq_sum_goodTupleFinset`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Finset Nat ProbabilityTheory Topology

/-! ### 1. Tuple central-moment and variance expansions (`\label{eq:kth_moment}`) -/


section GoodTuples

/-- Finset `𝔖_k` of `k`-tuples of type-`Pset` solutions in `[n]` where every coordinate solution
intersects at least one other coordinate solution. -/
noncomputable def goodTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ) :
    Finset (Fin k → Fin m → ℤ) :=
  @Finset.filter (Fin k → Fin m → ℤ)
    (fun χ ↦ ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j)))
    (Classical.decPred _) (Fintype.piFinset fun _ : Fin k ↦ typeSolFinset A Pset b n)

theorem goodTupleFinset_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ) :
    goodTupleFinset A Pset b n k = @Finset.filter (Fin k → Fin m → ℤ)
      (fun χ ↦ ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j)))
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin k ↦ typeSolFinset A Pset b n) := rfl

@[simp, grind =]
theorem mem_goodTupleFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n k : ℕ}
    {χ : Fin k → Fin m → ℤ} :
    χ ∈ goodTupleFinset A Pset b n k ↔
      (∀ i, χ i ∈ typeSolFinset A Pset b n) ∧
        ∀ i, ∃ j, j ≠ i ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j)) := by
  rw [goodTupleFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]

@[simp]
theorem goodTupleFinset_one {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    goodTupleFinset A Pset b n 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro χ hχ
  obtain ⟨j, hj, _⟩ := (mem_goodTupleFinset.mp hχ).2 0
  exact hj (Subsingleton.elim j 0)

/-- Finset `𝔖'_k` of `k`-tuples in `goodTupleFinset` whose solutions partition into unique pairs
(`∃! j ≠ i` with overlapping vertex image). -/
noncomputable def pairedTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ) :
    Finset (Fin k → Fin m → ℤ) :=
  @Finset.filter (Fin k → Fin m → ℤ)
    (fun χ ↦ ∀ i : Fin k, ∃! j : Fin k, j ≠ i ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j)))
    (Classical.decPred _) (goodTupleFinset A Pset b n k)

theorem pairedTupleFinset_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ) :
    pairedTupleFinset A Pset b n k = @Finset.filter (Fin k → Fin m → ℤ)
      (fun χ ↦ ∀ i : Fin k, ∃! j : Fin k, j ≠ i ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j)))
      (Classical.decPred _) (goodTupleFinset A Pset b n k) := rfl

@[simp, grind =]
theorem mem_pairedTupleFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n k : ℕ}
    {χ : Fin k → Fin m → ℤ} :
    χ ∈ pairedTupleFinset A Pset b n k ↔
      (∀ i, χ i ∈ typeSolFinset A Pset b n) ∧
        ∀ i, ∃! j, j ≠ i ∧ ¬ Disjoint (solImg (χ i)) (solImg (χ j)) := by
  rw [pairedTupleFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_goodTupleFinset]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i ↦ (h2 i).exists⟩, h2⟩⟩

theorem pairedTupleFinset_subset_goodTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ) :
    pairedTupleFinset A Pset b n k ⊆ goodTupleFinset A Pset b n k := fun _ hχ ↦
  mem_goodTupleFinset.mpr
    ⟨(mem_pairedTupleFinset.mp hχ).1, fun i ↦ ((mem_pairedTupleFinset.mp hχ).2 i).exists⟩

end GoodTuples


section MomentIdentities

/-- **Exact `k`-th central moment formula (`\label{eq:kth_moment}`):**
`centralMoment (typeSolCount A Pset b n) k (randIntSet n p)` equals the sum over
`χ ∈ goodTupleFinset A Pset b n k` of `𝔼[∏ i, solSetCentered p (χ i)]`. -/
theorem centralMoment_typeSolCount_eq_sum_goodTupleFinset {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ)
    (p : unitInterval) :
    centralMoment (typeSolCount A Pset b n) k (randIntSet n p) =
      ∑ χ ∈ goodTupleFinset A Pset b n k,
        ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p := by
  classical
  have hpow (S : Set ℤ) :
      (typeSolCount A Pset b n S - ∫ T, typeSolCount A Pset b n T ∂randIntSet n p) ^ k =
        ∑ χ ∈ Fintype.piFinset (fun _ : Fin k ↦ typeSolFinset A Pset b n),
          ∏ i : Fin k, solSetCentered p (χ i) S := by
    rw [typeSolCount_sub_integral, Finset.sum_pow']
  change ∫ S, (typeSolCount A Pset b n S -
      ∫ T, typeSolCount A Pset b n T ∂randIntSet n p) ^ k ∂randIntSet n p = _
  simp_rw [hpow]
  rw [integral_finsetSum _ fun χ _ ↦
    (memLp_prod_solSetCentered p Finset.univ χ 1).integrable le_rfl]
  symm
  refine Finset.sum_subset (fun χ hχ ↦ Fintype.mem_piFinset.mpr (mem_goodTupleFinset.mp hχ).1)
    fun χ hχ hχ' ↦ ?_
  rw [Fintype.mem_piFinset] at hχ
  rw [mem_goodTupleFinset, not_and] at hχ'
  have hnot := hχ' hχ
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  refine integral_prod_solSetCentered_eq_zero_of_isolated p Finset.univ (Finset.mem_univ i₀) ?_
    fun j _ hji ↦ hi₀ j hji
  exact solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hχ i₀)).2.2

/-- Exact variance of `typeSolCount A Pset b n` under `randIntSet n p` as a nonnegative sum of
`pairCov` over `goodTupleFinset ... 2`. -/
theorem variance_typeSolCount_eq_sum_goodTupleFinset_two {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (p : unitInterval) :
    Var[typeSolCount A Pset b n; randIntSet n p] =
      ∑ χ ∈ goodTupleFinset A Pset b n 2, pairCov p (solImg (χ 0)) (solImg (χ 1)) := by
  rw [← centralMoment_two_eq_variance (measurable_typeSolCount A Pset b n).aemeasurable,
    centralMoment_typeSolCount_eq_sum_goodTupleFinset]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hmem := (mem_goodTupleFinset.mp hχ).1
  have h0 := solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hmem 0)).2.2
  have h1 := solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hmem 1)).2.2
  simp_rw [Fin.prod_univ_two]
  exact integral_solSetCentered_mul_solSetCentered p h0 h1

theorem sum_le_variance_typeSolCount {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n : ℕ}
    (p : unitInterval) {S₂ : Finset (Fin 2 → Fin m → ℤ)}
    (hS₂ : S₂ ⊆ goodTupleFinset A Pset b n 2) :
    ∑ χ ∈ S₂, pairCov p (solImg (χ 0)) (solImg (χ 1)) ≤
      Var[typeSolCount A Pset b n; randIntSet n p] := by
  rw [variance_typeSolCount_eq_sum_goodTupleFinset_two]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS₂ fun _ _ _ ↦ pairCov_nonneg p _ _

end MomentIdentities

/-! ### 2. Fixed-point-free involutions and disjoint-pair sums -/

section FPFInvolutions

/-- Finset of fixed-point-free involutions on `Fin k`. -/
def fpfInvolutionFinset (k : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun σ ↦ ∀ i : Fin k, σ (σ i) = i ∧ σ i ≠ i

theorem fpfInvolutionFinset_def (k : ℕ) :
    fpfInvolutionFinset k = Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
      ∀ i : Fin k, σ (σ i) = i ∧ σ i ≠ i := rfl

@[simp, grind =]
theorem mem_fpfInvolutionFinset {k : ℕ} {σ : Equiv.Perm (Fin k)} :
    σ ∈ fpfInvolutionFinset k ↔ ∀ i : Fin k, σ (σ i) = i ∧ σ i ≠ i := by
  simp [fpfInvolutionFinset_def]

/-- Odd-degree fixed-point-free involutions do not exist (`fpfInvolutionFinset (2 * t + 1) = ∅`). -/
theorem fpfInvolutionFinset_odd (t : ℕ) : fpfInvolutionFinset (2 * t + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_fpfInvolutionFinset] at hσ
  let L := Finset.univ.filter fun i : Fin (2 * t + 1) ↦ i < σ i
  let R := Finset.univ.filter fun i : Fin (2 * t + 1) ↦ σ i < i
  have hpart : Disjoint L R ∧ L ∪ R = Finset.univ := by
    refine ⟨Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, R] at h1 h2
      omega
    · ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, L, R]
      exact lt_or_gt_of_ne (hσ i).2.symm
  have hcard_eq : #L = #R := by
    refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, R] at hi ⊢
      rw [(hσ i).1]; exact hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hj
      refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hσ j).1]; exact hj⟩,
        (hσ j).1⟩
  have hsum : #L + #R = 2 * t + 1 := by
    rw [← Finset.card_union_of_disjoint hpart.1, hpart.2, Finset.card_univ, Fintype.card_fin]
  omega

private def fpfRem {t : ℕ}
    (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) : Finset (Fin (2 * t + 2)) :=
  (Finset.univ.erase 0).erase j.1

private lemma card_fpfRem {t : ℕ}
    (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) : #(fpfRem j) = 2 * t := by
  have hj0 : j.1 ∈ Finset.univ.erase (0 : Fin (2 * t + 2)) := j.2
  rw [fpfRem, Finset.card_erase_of_mem hj0, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin]
  omega

private def fpfRemEquiv {t : ℕ}
    (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) : Fin (2 * t) ≃ ↥(fpfRem j) :=
  ((fpfRem j).orderIsoOfFin (card_fpfRem j)).toEquiv

private def fpfMkEquiv {t : ℕ}
    (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) :
    (Fin (2 * t) ⊕ Fin 2) ≃ Fin (2 * t + 2) :=
  let e := fpfRemEquiv j
  { toFun := Sum.elim (fun a ↦ (e a).1) (fun b ↦ if b = 0 then 0 else j.1)
    invFun := fun i ↦ if hi : i ∈ fpfRem j then Sum.inl (e.symm ⟨i, hi⟩)
      else Sum.inr (if i = 0 then 0 else 1)
    left_inv := by
      rintro (a | b)
      · have hmem : (e a).1 ∈ fpfRem j := (e a).2
        dsimp only [Sum.elim_inl]
        rw [dite_eq_left hmem]
        exact congrArg Sum.inl (e.symm_apply_apply a)
      · fin_cases b
        · have h0 : (0 : Fin (2 * t + 2)) ∉ fpfRem j := by simp [fpfRem]
          simp [dite_eq_right h0]
        · have hj0 : j.1 ≠ 0 := (Finset.mem_erase.mp j.2).1
          have hjr : j.1 ∉ fpfRem j := by simp [fpfRem]
          simp [dite_eq_right hjr, hj0]
    right_inv := fun i ↦ by
      by_cases hi : i ∈ fpfRem j
      · dsimp only
        rw [dite_eq_left hi, Sum.elim_inl]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      · have hmem : i = 0 ∨ i = j.1 := by
          simp only [fpfRem, Finset.mem_erase, Finset.mem_univ, and_true, not_and,
            not_not] at hi
          by_cases hj : i = j.1
          · exact Or.inr hj
          · exact Or.inl (hi hj)
        rcases hmem with rfl | rfl
        · simp [dite_eq_right hi]
        · have hj0 : j.1 ≠ 0 := (Finset.mem_erase.mp j.2).1
          simp [dite_eq_right hi, hj0] }

private lemma fpfMkEquiv_inl {t : ℕ} (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2))))
    (a : Fin (2 * t)) : fpfMkEquiv j (Sum.inl a) = (fpfRemEquiv j a).1 := rfl

private lemma fpfMkEquiv_inr_zero {t : ℕ} (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) :
    fpfMkEquiv j (Sum.inr 0) = 0 := rfl

private lemma fpfMkEquiv_inr_one {t : ℕ} (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) :
    fpfMkEquiv j (Sum.inr 1) = j.1 := rfl

private def fpfMapPair {t : ℕ}
    (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) (τ : Equiv.Perm (Fin (2 * t))) :
    Equiv.Perm (Fin (2 * t + 2)) :=
  (fpfMkEquiv j).symm.trans ((Equiv.sumCongr τ (Equiv.swap 0 1)).trans (fpfMkEquiv j))

private lemma fpfMapPair_mem {t : ℕ}
    (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) {τ : Equiv.Perm (Fin (2 * t))}
    (hτ : τ ∈ fpfInvolutionFinset (2 * t)) :
    fpfMapPair j τ ∈ fpfInvolutionFinset (2 * t + 2) := by
  rw [mem_fpfInvolutionFinset] at hτ ⊢
  intro i
  obtain ⟨x, rfl⟩ := (fpfMkEquiv j).surjective i
  refine ⟨?_, ?_⟩
  · simp only [fpfMapPair, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]
    rcases x with a | b
    · simp [(hτ a).1]
    · fin_cases b <;> simp
  · simp only [fpfMapPair, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      ne_eq, (fpfMkEquiv j).apply_eq_iff_eq]
    rcases x with a | b
    · simp [(hτ a).2]
    · fin_cases b <;> simp

private lemma fpfMapPair_zero {t : ℕ}
    (j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2)))) (τ : Equiv.Perm (Fin (2 * t))) :
    fpfMapPair j τ 0 = j.1 := by
  calc fpfMapPair j τ 0
      = fpfMapPair j τ (fpfMkEquiv j (Sum.inr 0)) :=
        congrArg (fpfMapPair j τ) (fpfMkEquiv_inr_zero j).symm
    _ = fpfMkEquiv j (Sum.inr 1) := by simp [fpfMapPair]
    _ = j.1 := fpfMkEquiv_inr_one j

private lemma fpfMapPair_injective {t : ℕ} :
    ∀ p₁ ∈ Finset.univ.sigma (fun _ : ↥(Finset.univ.erase (0 : Fin (2 * t + 2))) ↦
        fpfInvolutionFinset (2 * t)),
      ∀ p₂ ∈ Finset.univ.sigma (fun _ : ↥(Finset.univ.erase (0 : Fin (2 * t + 2))) ↦
        fpfInvolutionFinset (2 * t)),
      fpfMapPair p₁.1 p₁.2 = fpfMapPair p₂.1 p₂.2 → p₁ = p₂ := by
  intro p₁ _ p₂ _ h
  have hj_eq : p₁.1 = p₂.1 := Subtype.ext <| by
    calc p₁.1.1 = fpfMapPair p₁.1 p₁.2 0 := (fpfMapPair_zero p₁.1 p₁.2).symm
      _ = fpfMapPair p₂.1 p₂.2 0 := congrFun (congrArg DFunLike.coe h) 0
      _ = p₂.1.1 := fpfMapPair_zero p₂.1 p₂.2
  rcases p₁ with ⟨j₁, τ₁⟩
  rcases p₂ with ⟨j₂, τ₂⟩
  dsimp at hj_eq
  subst hj_eq
  congr 1
  refine Equiv.ext fun a ↦ ?_
  have hcon := congrArg (fpfMkEquiv j₁).symm
    (congrFun (congrArg DFunLike.coe h) (fpfMkEquiv j₁ (Sum.inl a)))
  simpa [fpfMapPair] using hcon

private lemma fpfMapPair_surjective {t : ℕ} {σ : Equiv.Perm (Fin (2 * t + 2))}
    (hσ : σ ∈ fpfInvolutionFinset (2 * t + 2)) :
    ∃ p ∈ Finset.univ.sigma (fun _ : ↥(Finset.univ.erase (0 : Fin (2 * t + 2))) ↦
      fpfInvolutionFinset (2 * t)), fpfMapPair p.1 p.2 = σ := by
  rw [mem_fpfInvolutionFinset] at hσ
  let j : ↥(Finset.univ.erase (0 : Fin (2 * t + 2))) :=
    ⟨σ 0, Finset.mem_erase.mpr ⟨(hσ 0).2, Finset.mem_univ _⟩⟩
  have hpres : ∀ i ∈ fpfRem j, σ i ∈ fpfRem j := fun i hi ↦ by
    simp only [fpfRem, Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    refine ⟨?_, ?_⟩
    · intro hj1; apply hi.2; calc i = σ (σ i) := (hσ i).1.symm
        _ = σ j.1 := by rw [hj1]
        _ = 0 := (hσ 0).1
    · intro h0; apply hi.1; calc i = σ (σ i) := (hσ i).1.symm
        _ = j.1 := by rw [h0]
  let τFun (a : Fin (2 * t)) : Fin (2 * t) :=
    (fpfRemEquiv j).symm ⟨σ (fpfRemEquiv j a).1, hpres _ (fpfRemEquiv j a).2⟩
  have he_τ (a : Fin (2 * t)) : (fpfRemEquiv j (τFun a)).1 = σ (fpfRemEquiv j a).1 :=
    congrArg Subtype.val
      ((fpfRemEquiv j).apply_symm_apply ⟨σ (fpfRemEquiv j a).1, hpres _ (fpfRemEquiv j a).2⟩)
  have hτ_inv (a : Fin (2 * t)) : τFun (τFun a) = a :=
    (fpfRemEquiv j).injective (Subtype.ext (by rw [he_τ, he_τ, (hσ _).1]))
  let τ : Equiv.Perm (Fin (2 * t)) :=
    { toFun := τFun, invFun := τFun, left_inv := hτ_inv, right_inv := hτ_inv }
  have hτ_mem : τ ∈ fpfInvolutionFinset (2 * t) :=
    mem_fpfInvolutionFinset.mpr fun a ↦ ⟨hτ_inv a, fun heq ↦ (hσ (fpfRemEquiv j a).1).2 <| by
      calc σ (fpfRemEquiv j a).1 = (fpfRemEquiv j (τFun a)).1 := (he_τ a).symm
        _ = (fpfRemEquiv j (τ a)).1 := rfl
        _ = (fpfRemEquiv j a).1 := by rw [heq]⟩
  refine ⟨⟨j, τ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hτ_mem⟩, ?_⟩
  refine Equiv.ext fun i ↦ ?_
  dsimp only
  obtain ⟨x, rfl⟩ := (fpfMkEquiv j).surjective i
  rcases x with a | b
  · have h1 : fpfMapPair j τ (fpfMkEquiv j (Sum.inl a)) = fpfMkEquiv j (Sum.inl (τ a)) := by
      simp [fpfMapPair]
    rw [h1, fpfMkEquiv_inl, fpfMkEquiv_inl]
    exact he_τ a
  · fin_cases b
    · change fpfMapPair j τ (fpfMkEquiv j (Sum.inr 0)) = σ (fpfMkEquiv j (Sum.inr 0))
      rw [fpfMkEquiv_inr_zero]
      exact fpfMapPair_zero j τ
    · change fpfMapPair j τ (fpfMkEquiv j (Sum.inr 1)) = σ (fpfMkEquiv j (Sum.inr 1))
      rw [fpfMkEquiv_inr_one]
      have h0 : σ j.1 = 0 := (hσ 0).1
      calc fpfMapPair j τ j.1 = fpfMapPair j τ (fpfMkEquiv j (Sum.inr 1)) :=
            congrArg (fpfMapPair j τ) (fpfMkEquiv_inr_one j).symm
        _ = fpfMkEquiv j (Sum.inr 0) := by simp [fpfMapPair]
        _ = 0 := fpfMkEquiv_inr_zero j
        _ = σ j.1 := h0.symm

private lemma card_fpfInvolutionFinset_step (t : ℕ) :
    #(fpfInvolutionFinset (2 * t + 2)) = (2 * t + 1) * #(fpfInvolutionFinset (2 * t)) := by
  have htarg_card : #(Finset.univ.erase (0 : Fin (2 * t + 2))) = 2 * t + 1 := by simp
  have hbij :
      #(Finset.univ.sigma (fun _ : ↥(Finset.univ.erase (0 : Fin (2 * t + 2))) ↦
        fpfInvolutionFinset (2 * t))) = #(fpfInvolutionFinset (2 * t + 2)) :=
    Finset.card_bij (fun p _ ↦ fpfMapPair p.1 p.2)
      (fun p hp ↦ fpfMapPair_mem p.1 (Finset.mem_sigma.mp hp).2)
      fpfMapPair_injective
      (fun _ hσ ↦ let ⟨p, hp, heq⟩ := fpfMapPair_surjective hσ; ⟨p, hp, heq⟩)
  rw [← hbij, Finset.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    htarg_card, smul_eq_mul]

/-- Exact cardinality `#(fpfInvolutionFinset (2 * t)) = (2 * t)! / (2 ^ t * t!)`. -/
theorem card_fpfInvolutionFinset_two_mul (t : ℕ) :
    #(fpfInvolutionFinset (2 * t)) * (2 ^ t * t !) = (2 * t)! := by
  induction t with
  | zero => simp [fpfInvolutionFinset_def]
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, card_fpfInvolutionFinset_step]
    have hfac : (2 * t + 2)! = (2 * t + 2) * (2 * t + 1) * (2 * t)! := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    rw [hfac, ← ih, pow_succ, Nat.factorial_succ]
    ring

/-- Quotient form `#(fpfInvolutionFinset (2 * t)) = ((2 * t)! : ℝ) / ((2 : ℝ) ^ t * t!)`. -/
theorem card_fpfInvolutionFinset_two_mul_real (t : ℕ) :
    (#(fpfInvolutionFinset (2 * t)) : ℝ) = ((2 * t)! : ℝ) / ((2 : ℝ) ^ t * (t ! : ℝ)) := by
  have hden : (2 : ℝ) ^ t * (t ! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  exact_mod_cast card_fpfInvolutionFinset_two_mul t

/-- Any `χ ∈ pairedTupleFinset` induces a unique fixed-point-free involution pairing each `i`
with its unique overlapping partner. -/
theorem existsUnique_fpfInvolution_of_mem_pairedTupleFinset {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n k : ℕ}
    {χ : Fin k → Fin m → ℤ} (hχ : χ ∈ pairedTupleFinset A Pset b n k) :
    ∃! σ ∈ fpfInvolutionFinset k, ∀ i : Fin k, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i))) := by
  have huniq := (mem_pairedTupleFinset.mp hχ).2
  choose f hf_prop using fun i ↦ (huniq i).exists
  have hf_inv (i : Fin k) : f (f i) = i :=
    (huniq (f i)).unique ⟨(hf_prop (f i)).1, (hf_prop (f i)).2⟩
      ⟨(hf_prop i).1.symm, fun hdj ↦ (hf_prop i).2 hdj.symm⟩
  let σ : Equiv.Perm (Fin k) :=
    { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv }
  refine ⟨σ, ⟨mem_fpfInvolutionFinset.mpr fun i ↦ ⟨hf_inv i, (hf_prop i).1⟩,
    fun i ↦ (hf_prop i).2⟩, fun σ' ⟨hσ', hdj'⟩ ↦ ?_⟩
  refine Equiv.ext fun i ↦ ?_
  exact (huniq i).unique ⟨(mem_fpfInvolutionFinset.mp hσ' i).2, hdj' i⟩ (hf_prop i)

/-- Product sum over `t`-tuples in `s` with pairwise disjoint vertex supports `V`. -/
noncomputable def disjointPairProdSum {β : Type*}
    (s : Finset β) (V : β → Finset ℤ) (w : β → ℝ) (t : ℕ) : ℝ :=
  ∑ u ∈ @Finset.filter (Fin t → β)
      (fun u ↦ Pairwise fun a b : Fin t ↦ Disjoint (V (u a)) (V (u b)))
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin t ↦ s),
    ∏ a : Fin t, w (u a)

theorem disjointPairProdSum_def {β : Type*}
    (s : Finset β) (V : β → Finset ℤ) (w : β → ℝ) (t : ℕ) :
    disjointPairProdSum s V w t = ∑ u ∈ @Finset.filter (Fin t → β)
      (fun u ↦ Pairwise fun a b : Fin t ↦ Disjoint (V (u a)) (V (u b)))
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin t ↦ s),
      ∏ a : Fin t, w (u a) := rfl

theorem disjointPairProdSum_mono {β : Type*}
    {s₁ s₂ : Finset β} (hs : s₁ ⊆ s₂) (V : β → Finset ℤ) {w : β → ℝ}
    (hw : ∀ y ∈ s₂, 0 ≤ w y) (t : ℕ) :
    disjointPairProdSum s₁ V w t ≤ disjointPairProdSum s₂ V w t := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro u hu
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset] at hu ⊢
    exact ⟨fun a ↦ hs (hu.1 a), hu.2⟩
  · intro u hu _
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset] at hu
    exact Finset.prod_nonneg fun a _ ↦ hw (u a) (hu.1 a)

theorem disjointPairProdSum_le_pow {β : Type*}
    (s : Finset β) (V : β → Finset ℤ) {w : β → ℝ} (hw : ∀ y ∈ s, 0 ≤ w y) (t : ℕ) :
    disjointPairProdSum s V w t ≤ (∑ y ∈ s, w y) ^ t := by
  classical
  rw [disjointPairProdSum_def, Finset.sum_pow']
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro u hu _
  rw [Fintype.mem_piFinset] at hu
  exact Finset.prod_nonneg fun a _ ↦ hw (u a) (hu a)

private lemma sum_filter_not_disjoint_le {β : Type*}
    (s : Finset β) (V : β → Finset ℤ) {w : β → ℝ}
    {t : ℕ} {a b : Fin t} (hab : a ≠ b) :
    (∑ u ∈ @Finset.filter (Fin t → β) (fun u ↦ ¬ Disjoint (V (u a)) (V (u b)))
        (Classical.decPred _) (Fintype.piFinset fun _ : Fin t ↦ s),
        ∏ c : Fin t, w (u c)) ≤
      (∑ y ∈ s, w y) ^ (t - 2) *
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂) := by
  classical
  let R : Finset (Fin t) := ({a, b} : Finset (Fin t))ᶜ
  have hR_card : #R = t - 2 := by
    rw [Finset.card_compl, Finset.card_pair hab, Fintype.card_fin]
  let P_ovl := (s ×ˢ s).filter fun q : β × β ↦ ¬ Disjoint (V q.1) (V q.2)
  let P_rest := Fintype.piFinset fun _ : ↥R ↦ s
  let mkU (p : (β × β) × (↥R → β)) (c : Fin t) : β :=
    if hc : c = a then p.1.1 else if hcb : c = b then p.1.2
    else p.2 ⟨c, Finset.mem_compl.mpr (by simp [hc, hcb])⟩
  have hmkU_a (p) : mkU p a = p.1.1 := by simp [mkU]
  have hmkU_b (p) : mkU p b = p.1.2 := by simp [mkU, hab.symm]
  have hmkU_rest (p) (c : ↥R) : mkU p c.1 = p.2 c := by
    have hc : c.1 ≠ a ∧ c.1 ≠ b := by
      simpa [R, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using c.2
    simp [mkU, hc.1, hc.2]
  have hsum_eq :
      (∑ u ∈ @Finset.filter (Fin t → β) (fun u ↦ ¬ Disjoint (V (u a)) (V (u b)))
          (Classical.decPred _) (Fintype.piFinset fun _ : Fin t ↦ s),
          ∏ c : Fin t, w (u c)) =
        ∑ p ∈ P_ovl ×ˢ P_rest, (w p.1.1 * w p.1.2) * ∏ c : ↥R, w (p.2 c) := by
    refine Finset.sum_bij (fun u _ ↦ ((u a, u b), fun c : ↥R ↦ u c.1))
      (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun u _ ↦ ?_)
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset] at hu
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨⟨⟨hu.1 a, hu.1 b⟩, hu.2⟩, fun c ↦ hu.1 c.1⟩
    · ext c
      by_cases hc : c = a
      · subst hc; exact congrArg (fun p : (β × β) × (↥R → β) ↦ p.1.1) h
      · by_cases hcb : c = b
        · subst hcb; exact congrArg (fun p : (β × β) × (↥R → β) ↦ p.1.2) h
        · have hcR : c ∈ R := Finset.mem_compl.mpr (by simp [hc, hcb])
          exact congrArg (fun p : (β × β) × (↥R → β) ↦ p.2 ⟨c, hcR⟩) h
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
      refine ⟨mkU p, ?_, ?_⟩
      · rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]
        refine ⟨fun c ↦ ?_, ?_⟩
        · by_cases hc : c = a
          · rw [hc, hmkU_a]; exact hp.1.1.1
          · by_cases hcb : c = b
            · rw [hcb, hmkU_b]; exact hp.1.1.2
            · have hcR : c ∈ R := Finset.mem_compl.mpr (by simp [hc, hcb])
              simpa [hmkU_rest p ⟨c, hcR⟩] using hp.2 ⟨c, hcR⟩
        · rw [hmkU_a, hmkU_b]; exact hp.1.2
      · ext
        · exact hmkU_a p
        · exact hmkU_b p
        · exact hmkU_rest p _
    · have hmul := Finset.prod_compl_mul_prod ({a, b} : Finset (Fin t)) (fun c ↦ w (u c))
      change (∏ c ∈ R, w (u c)) * (∏ c ∈ ({a, b} : Finset (Fin t)), w (u c)) =
        ∏ c : Fin t, w (u c) at hmul
      rw [← hmul, Finset.prod_pair hab]
      have hprodR : (∏ c : ↥R, w (u c.1)) = ∏ c ∈ R, w (u c) :=
        Finset.prod_coe_sort R (fun c ↦ w (u c))
      rw [hprodR, mul_comm]
  rw [hsum_eq, Finset.sum_product]
  have hrest_eq : (∑ g ∈ P_rest, ∏ c : ↥R, w (g c)) = (∑ y ∈ s, w y) ^ (t - 2) := by
    rw [Finset.sum_prod_piFinset s (fun _ y ↦ w y), Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hR_card]
  have hovl_eq : (∑ q ∈ P_ovl, w q.1 * w q.2) =
      ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
    by_cases hd : Disjoint (V y₁) (V y₂) <;> simp [hd]
  simp_rw [← Finset.mul_sum, hrest_eq, ← Finset.sum_mul, hovl_eq]
  rw [mul_comm]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hs'_sub : s'.biUnion t ⊆ (insert i s').biUnion t :=
      Finset.biUnion_subset_biUnion_of_subset_left t (Finset.subset_insert i s')
    have hun : ∑ x ∈ t i ∪ s'.biUnion t, f x ≤
        ∑ x ∈ t i, f x + ∑ x ∈ s'.biUnion t, f x := by
      have hsplit : t i ∪ s'.biUnion t = t i ∪ (s'.biUnion t \ t i) :=
        Finset.union_sdiff_self_eq_union.symm
      rw [hsplit, Finset.sum_union disjoint_sdiff_self_right]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset : s'.biUnion t \ t i ⊆ s'.biUnion t)
        fun x hx _ ↦ hf x (hs'_sub hx)]
    refine hun.trans ?_
    gcongr
    exact ih fun x hx ↦ hf x (hs'_sub hx)

/-- Bound `(∑ y ∈ s, w y) ^ t - disjointPairProdSum s V w t` by the pairwise-overlapping sum. -/
theorem pow_sub_disjointPairProdSum_le {β : Type*}
    (s : Finset β) (V : β → Finset ℤ) {w : β → ℝ} (hw : ∀ y ∈ s, 0 ≤ w y) (t : ℕ) :
    (∑ y ∈ s, w y) ^ t - disjointPairProdSum s V w t ≤
      (t : ℝ) ^ 2 * (∑ y ∈ s, w y) ^ (t - 2) *
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂) := by
  classical
  rw [disjointPairProdSum_def, Finset.sum_pow']
  let P := Fintype.piFinset fun _ : Fin t ↦ s
  let pairs := (Finset.univ : Finset (Fin t × Fin t)).filter fun p ↦ p.1 ≠ p.2
  have hsub : P.filter (fun u ↦ ¬ Pairwise fun a b : Fin t ↦ Disjoint (V (u a)) (V (u b))) ⊆
      pairs.biUnion fun p ↦ P.filter (fun u ↦ ¬ Disjoint (V (u p.1)) (V (u p.2))) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hnot : ∃ a b : Fin t, a ≠ b ∧ ¬ Disjoint (V (u a)) (V (u b)) := by
      by_contra h
      apply hu.2
      intro a b hab
      by_contra hd
      exact h ⟨a, b, hab, hd⟩
    obtain ⟨a, b, hab, hdj⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
      Finset.mem_filter.mpr ⟨hu.1, hdj⟩⟩
  have hdiff : (∑ u ∈ P, ∏ a, w (u a)) -
      (∑ u ∈ @Finset.filter (Fin t → β)
          (fun u ↦ Pairwise fun a b ↦ Disjoint (V (u a)) (V (u b)))
          (Classical.decPred _) P,
        ∏ a, w (u a)) =
      ∑ u ∈ P.filter (fun u ↦ ¬ Pairwise fun a b ↦ Disjoint (V (u a)) (V (u b))),
        ∏ a, w (u a) := by
    rw [sub_eq_iff_eq_add, add_comm, Finset.filter_congr_decidable]
    exact (Finset.sum_filter_add_sum_filter_not P _ _).symm
  have hnn : ∀ u ∈ pairs.biUnion (fun p ↦ P.filter (fun u ↦ ¬ Disjoint (V (u p.1)) (V (u p.2)))),
      0 ≤ ∏ a : Fin t, w (u a) := fun u hu ↦ by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hp
    exact Finset.prod_nonneg fun a _ ↦ hw (u a) (hp.1 a)
  have hle1 : (∑ u ∈ P.filter (fun u ↦ ¬ Pairwise fun a b ↦ Disjoint (V (u a)) (V (u b))),
        ∏ a, w (u a)) ≤
      ∑ p ∈ pairs, ∑ u ∈ P.filter (fun u ↦ ¬ Disjoint (V (u p.1)) (V (u p.2))),
        ∏ a, w (u a) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ hnn u hu).trans
      (sum_biUnion_le_of_nonneg pairs _ hnn)
  have hle2 : ∑ p ∈ pairs, ∑ u ∈ P.filter (fun u ↦ ¬ Disjoint (V (u p.1)) (V (u p.2))),
        ∏ a, w (u a) ≤
      ∑ _p ∈ pairs, ((∑ y ∈ s, w y) ^ (t - 2) *
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂)) :=
    Finset.sum_le_sum fun p hp ↦ by
      convert sum_filter_not_disjoint_le s V (Finset.mem_filter.mp hp).2
  have hpairs_le : (#pairs : ℝ) ≤ (t : ℝ) ^ 2 := by
    have hcard : #pairs ≤ t * t :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact_mod_cast (by simpa [sq] using hcard : #pairs ≤ t ^ 2)
  have hrhs_nn : 0 ≤ (∑ y ∈ s, w y) ^ (t - 2) *
      ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂) := by
    refine mul_nonneg (pow_nonneg (Finset.sum_nonneg hw) _) ?_
    refine Finset.sum_nonneg fun y₁ hy₁ ↦ Finset.sum_nonneg fun y₂ hy₂ ↦ ?_
    by_cases hd : Disjoint (V y₁) (V y₂)
    · simp [hd]
    · simp [hd, mul_nonneg (hw y₁ hy₁) (hw y₂ hy₂)]
  calc (∑ u ∈ P, ∏ a, w (u a)) -
        (∑ u ∈ @Finset.filter (Fin t → β)
            (fun u ↦ Pairwise fun a b ↦ Disjoint (V (u a)) (V (u b)))
            (Classical.decPred _) P,
          ∏ a, w (u a))
      = ∑ u ∈ P.filter (fun u ↦ ¬ Pairwise fun a b ↦ Disjoint (V (u a)) (V (u b))),
          ∏ a, w (u a) := hdiff
    _ ≤ ∑ _p ∈ pairs, ((∑ y ∈ s, w y) ^ (t - 2) *
          ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂)) :=
        hle1.trans hle2
    _ = (#pairs : ℝ) * ((∑ y ∈ s, w y) ^ (t - 2) *
          ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t : ℝ) ^ 2 * (∑ y ∈ s, w y) ^ (t - 2) *
          ∑ y₁ ∈ s, ∑ y₂ ∈ s, (if Disjoint (V y₁) (V y₂) then 0 else w y₁ * w y₂) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hpairs_le hrhs_nn

private lemma card_fpfLtSet {t : ℕ} {σ : Equiv.Perm (Fin (2 * t))}
    (hσ : σ ∈ fpfInvolutionFinset (2 * t)) :
    #(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i) = t := by
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let R := Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i
  let R' := Finset.univ.filter fun i : Fin (2 * t) ↦ σ i < i
  have hdj : Disjoint R R' := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at h1 h2; omega
  have hun : R ∪ R' = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, R, R']
    exact lt_or_gt_of_ne (hσp i).2.symm
  have hcard_eq : #R = #R' :=
    Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hi ⊢
        rw [(hσp i).1]; exact hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hj ⊢
        rw [(hσp j).1]; exact hj, (hσp j).1⟩)
  have hsum : #R + #R' = 2 * t := by
    rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fin]
  have h2 : 2 * #R = 2 * t := by
    calc 2 * #R = #R + #R := two_mul #R
      _ = #R + #R' := by rw [hcard_eq]
      _ = 2 * t := hsum
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2

private noncomputable def mkPairedTuple {m t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (R : Finset (Fin (2 * t))) (e : Fin t ≃ ↥R) (u : Fin t → Fin 2 → Fin m → ℤ)
    (i : Fin (2 * t)) : Fin m → ℤ :=
  by
    classical
    exact if hi : i ∈ R then u (e.symm ⟨i, hi⟩) 0
    else if hsi : σ i ∈ R then u (e.symm ⟨σ i, hsi⟩) 1 else 0

private lemma mkPairedTuple_apply_e {m t : ℕ} {σ : Equiv.Perm (Fin (2 * t))}
    {R : Finset (Fin (2 * t))} (e : Fin t ≃ ↥R) (u : Fin t → Fin 2 → Fin m → ℤ) (a : Fin t) :
    mkPairedTuple σ R e u (e a).1 = u a 0 := by
  classical
  simp [mkPairedTuple, (e a).2]

private lemma mkPairedTuple_apply_sigma_e {m t : ℕ} {σ : Equiv.Perm (Fin (2 * t))}
    (hσ : σ ∈ fpfInvolutionFinset (2 * t))
    (e : Fin t ≃ ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i))
    (u : Fin t → Fin 2 → Fin m → ℤ) (a : Fin t) :
    mkPairedTuple σ _ e u (σ (e a).1) = u a 1 := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  have hnot : σ (e a).1 ∉ Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσp _).1, not_lt]
    exact ((Finset.mem_filter.mp (e a).2).2).le
  have hss : σ (σ (e a).1) ∈ Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i := by
    rw [(hσp _).1]; exact (e a).2
  have heq : (⟨σ (σ (e a).1), hss⟩ :
      ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i)) = e a := Subtype.ext (hσp _).1
  simp only [mkPairedTuple, dite_eq_right hnot, dite_eq_left hss, heq, Equiv.symm_apply_apply]

private lemma mkPairedTuple_mem_lhs {r m t : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n : ℕ}
    {σ : Equiv.Perm (Fin (2 * t))} (hσ : σ ∈ fpfInvolutionFinset (2 * t))
    (e : Fin t ≃ ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i))
    {u : Fin t → Fin 2 → Fin m → ℤ}
    (hu1 : ∀ a, u a ∈ goodTupleFinset A Pset b n 2)
    (hu2 : Pairwise fun a b : Fin t ↦
      Disjoint (solImg (u a 0) ∪ solImg (u a 1)) (solImg (u b 0) ∪ solImg (u b 1))) :
    mkPairedTuple σ _ e u ∈ (pairedTupleFinset A Pset b n (2 * t)).filter
      (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))) := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let R := Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i
  have hget_orb (c : Fin (2 * t)) : ∃ a : Fin t, (c = (e a).1 ∨ c = σ (e a).1) ∧
      mkPairedTuple σ R e u c = (if c = (e a).1 then u a 0 else u a 1) := by
    by_cases hc : c ∈ R
    · obtain ⟨a, ha⟩ := e.surjective ⟨c, hc⟩
      have hceq : c = (e a).1 := congrArg Subtype.val ha.symm
      exact ⟨a, Or.inl hceq, by simp [hceq, mkPairedTuple_apply_e]⟩
    · have hsc : σ c ∈ R := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσp c).1, R]
        exact lt_of_le_of_ne (not_lt.mp (by simpa [R] using hc)) (hσp c).2
      obtain ⟨a, ha⟩ := e.surjective ⟨σ c, hsc⟩
      have hceq : c = σ (e a).1 := by
        have := congrArg Subtype.val ha.symm; rw [← this, (hσp c).1]
      have hne : c ≠ (e a).1 := fun h ↦ hc (h ▸ (e a).2)
      exact ⟨a, Or.inr hceq, by rw [hceq, mkPairedTuple_apply_sigma_e hσ e]; simp [← hceq, hne]⟩
  have h_ovl (i : Fin (2 * t)) :
      ¬ Disjoint (solImg (mkPairedTuple σ R e u i)) (solImg (mkPairedTuple σ R e u (σ i))) := by
    obtain ⟨a, ha, _⟩ := hget_orb i
    have hovl_a : ¬ Disjoint (solImg (u a 0)) (solImg (u a 1)) := by
      obtain ⟨j, hj, hdj⟩ := (mem_goodTupleFinset.mp (hu1 a)).2 0
      fin_cases j
      · exact absurd rfl hj
      · exact hdj
    rcases ha with hi | hi
    · rw [hi, mkPairedTuple_apply_e, mkPairedTuple_apply_sigma_e hσ e]
      exact hovl_a
    · rw [hi, mkPairedTuple_apply_sigma_e hσ e, (hσp _).1, mkPairedTuple_apply_e]
      exact fun h ↦ hovl_a h.symm
  have hdisj (i j : Fin (2 * t)) (hji : j ≠ i) (hjs : j ≠ σ i) :
      Disjoint (solImg (mkPairedTuple σ R e u i)) (solImg (mkPairedTuple σ R e u j)) := by
    obtain ⟨a₁, ha₁, hv₁⟩ := hget_orb i
    obtain ⟨a₂, ha₂, hv₂⟩ := hget_orb j
    have ha_ne : a₁ ≠ a₂ := by
      rintro rfl
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h
      · exact hji h
      · exact hjs h
      · exact hjs (by rw [h, (hσp _).1])
      · exact hji (by rw [h])
    have hsub₁ : solImg (mkPairedTuple σ R e u i) ⊆ solImg (u a₁ 0) ∪ solImg (u a₁ 1) := by
      rw [hv₁]
      split_ifs <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right
    have hsub₂ : solImg (mkPairedTuple σ R e u j) ⊆ solImg (u a₂ 0) ∪ solImg (u a₂ 1) := by
      rw [hv₂]
      split_ifs <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right
    exact (hu2 ha_ne).mono hsub₁ hsub₂
  rw [Finset.mem_filter, mem_pairedTupleFinset]
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, h_ovl⟩
  · obtain ⟨a, _, hv⟩ := hget_orb i
    rw [hv]
    split_ifs
    · exact (mem_goodTupleFinset.mp (hu1 a)).1 0
    · exact (mem_goodTupleFinset.mp (hu1 a)).1 1
  · refine ⟨σ i, ⟨(hσp i).2, h_ovl i⟩, fun j ⟨hji, hdj⟩ ↦ ?_⟩
    by_contra hjs
    exact hdj (hdisj i j hji hjs)

private lemma integral_prod_mkPairedTuple_eq {r m t : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n : ℕ}
    (p : unitInterval) {σ : Equiv.Perm (Fin (2 * t))} (hσ : σ ∈ fpfInvolutionFinset (2 * t))
    (e : Fin t ≃ ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i))
    {u : Fin t → Fin 2 → Fin m → ℤ}
    (hu1 : ∀ a, u a ∈ goodTupleFinset A Pset b n 2)
    (hu2 : Pairwise fun a b : Fin t ↦
      Disjoint (solImg (u a 0) ∪ solImg (u a 1)) (solImg (u b 0) ∪ solImg (u b 1))) :
    ∫ S, (∏ i : Fin (2 * t), solSetCentered p (mkPairedTuple σ _ e u i) S) ∂randIntSet n p =
      ∏ a : Fin t, pairCov p (solImg (u a 0)) (solImg (u a 1)) := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let R := Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i
  let χ := mkPairedTuple σ R e u
  have hV_disj : (R : Set (Fin (2 * t))).PairwiseDisjoint
      fun c ↦ (solImg (χ c) ∪ solImg (χ (σ c)) : Set ℤ) := by
    intro c₁ hc₁ c₂ hc₂ hcne
    obtain ⟨a₁, ha₁⟩ := e.surjective ⟨c₁, hc₁⟩
    obtain ⟨a₂, ha₂⟩ := e.surjective ⟨c₂, hc₂⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hcne <|
      congrArg Subtype.val (ha₁.symm.trans ((congrArg e h).trans ha₂))
    have hc₁e : c₁ = (e a₁).1 := congrArg Subtype.val ha₁.symm
    have hc₂e : c₂ = (e a₂).1 := congrArg Subtype.val ha₂.symm
    dsimp only [Function.onFun]
    rw [hc₁e, hc₂e]
    dsimp only [χ, R]
    rw [mkPairedTuple_apply_e, mkPairedTuple_apply_sigma_e hσ e,
      mkPairedTuple_apply_e, mkPairedTuple_apply_sigma_e hσ e,
      ← Finset.coe_union, ← Finset.coe_union]
    exact Finset.disjoint_coe.mpr (hu2 ha_ne)
  have hprod_split (S : Set ℤ) :
      (∏ i : Fin (2 * t), solSetCentered p (χ i) S) =
        ∏ c ∈ R, (solSetCentered p (χ c) S * solSetCentered p (χ (σ c)) S) := by
    let R' : Finset (Fin (2 * t)) := Finset.univ.filter fun i ↦ σ i < i
    have hdj : Disjoint R R' := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at h1 h2; omega
    have hun : R ∪ R' = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, R, R']
      exact lt_or_gt_of_ne (hσp i).2.symm
    rw [← hun, Finset.prod_union hdj, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hi ⊢
        rw [(hσp i).1]; exact hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hj ⊢
        rw [(hσp j).1]; exact hj, (hσp j).1⟩)
      (fun x _ ↦ by rw [(hσp x).1])
  change ∫ S, (∏ i : Fin (2 * t), solSetCentered p (χ i) S) ∂randIntSet n p = _
  simp_rw [hprod_split]
  rw [integral_prod_eq_prod_integral_of_factors_disjoint p R
      (fun c ↦ (solImg (χ c) ∪ solImg (χ (σ c)) : Set ℤ)) hV_disj
      (fun c S ↦ solSetCentered p (χ c) S * solSetCentered p (χ (σ c)) S)
      (fun c _ ↦ (measurable_solSetCentered p _).mul (measurable_solSetCentered p _))
      (fun c _ S ↦ by
        rw [solSetCentered_inter_eq_of_subset p Set.subset_union_left S,
          solSetCentered_inter_eq_of_subset p Set.subset_union_right S])]
  rw [← Finset.prod_coe_sort R]
  refine (Equiv.prod_comp e (fun c ↦ ∫ S, solSetCentered p (χ c.1) S *
    solSetCentered p (χ (σ c.1)) S ∂randIntSet n p)).symm.trans ?_
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  dsimp only [χ, R]
  rw [mkPairedTuple_apply_e, mkPairedTuple_apply_sigma_e hσ e]
  have hmem := mem_goodTupleFinset.mp (hu1 a)
  exact integral_solSetCentered_mul_solSetCentered p
    (solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hmem.1 0)).2.2)
    (solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hmem.1 1)).2.2)

private lemma sum_pairedTupleBySigma_integral_eq {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n t : ℕ)
    (p : unitInterval) {σ : Equiv.Perm (Fin (2 * t))} (hσ : σ ∈ fpfInvolutionFinset (2 * t)) :
    (∑ χ ∈ (pairedTupleFinset A Pset b n (2 * t)).filter
        (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))),
        ∫ S, (∏ i : Fin (2 * t), solSetCentered p (χ i) S) ∂randIntSet n p) =
      disjointPairProdSum (goodTupleFinset A Pset b n 2)
        (fun y ↦ solImg (y 0) ∪ solImg (y 1))
        (fun y ↦ pairCov p (solImg (y 0)) (solImg (y 1))) t := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let e : Fin t ≃ ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i) :=
    ((Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i).orderIsoOfFin (card_fpfLtSet hσ)).toEquiv
  rw [disjointPairProdSum_def]
  refine (Finset.sum_bij (fun u _ ↦ mkPairedTuple σ _ e u) ?_ ?_ ?_ ?_).symm
  · intro u hu
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset] at hu
    exact mkPairedTuple_mem_lhs hσ e hu.1 hu.2
  · intro u₁ _ u₂ _ heq
    ext a b
    fin_cases b
    · have h := congrFun heq (e a).1
      rw [mkPairedTuple_apply_e, mkPairedTuple_apply_e] at h
      exact congrFun h _
    · have h := congrFun heq (σ (e a).1)
      rw [mkPairedTuple_apply_sigma_e hσ e, mkPairedTuple_apply_sigma_e hσ e] at h
      exact congrFun h _
  · intro χ hχ
    rw [Finset.mem_filter, mem_pairedTupleFinset] at hχ
    let u : Fin t → Fin 2 → Fin m → ℤ := fun a b ↦
      if b = 0 then χ (e a).1 else χ (σ (e a).1)
    have hdisj_i (i j : Fin (2 * t)) (h1 : j ≠ i) (h2 : j ≠ σ i) :
        Disjoint (solImg (χ i)) (solImg (χ j)) := by
      by_contra hndj
      exact h2 ((hχ.1.2 i).unique ⟨h1, hndj⟩ ⟨(hσp i).2, hχ.2 i⟩)
    refine ⟨u, ?_, ?_⟩
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]
      refine ⟨fun a ↦ mem_goodTupleFinset.mpr ⟨fun b ↦ ?_, fun b ↦ ?_⟩, ?_⟩
      · fin_cases b <;> simp [u, hχ.1.1]
      · fin_cases b
        · exact ⟨1, by decide, by simpa [u] using hχ.2 (e a).1⟩
        · exact ⟨0, by decide, by
            have := hχ.2 (σ (e a).1)
            rw [(hσp _).1] at this
            simpa [u] using this⟩
      · intro a₁ a₂ hne
        have hea : (e a₁).1 ≠ (e a₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
        have hesa : σ (e a₁).1 ≠ (e a₂).1 := fun h ↦ hne <| e.injective <| Subtype.ext <| by
          have hlt1 := (Finset.mem_filter.mp (e a₁).2).2
          have hlt2 := (Finset.mem_filter.mp (e a₂).2).2
          have h12 : σ (e a₁).1 = (e a₂).1 := h
          have : (e a₁).1 = σ (e a₂).1 := by rw [← h12, (hσp _).1]
          omega
        have hesa' : (e a₁).1 ≠ σ (e a₂).1 := fun h ↦ hesa (by rw [h, (hσp _).1])
        have hssa : σ (e a₁).1 ≠ σ (e a₂).1 := fun h ↦ hea (σ.injective h)
        simp only [u, ↓reduceIte, Finset.disjoint_union_left, Finset.disjoint_union_right]
        exact ⟨⟨hdisj_i _ _ hea.symm hesa.symm,
            hdisj_i _ _ hesa.symm (by rw [(hσp _).1]; exact hea.symm)⟩,
          ⟨hdisj_i _ _ hesa'.symm hssa.symm,
            hdisj_i _ _ hssa.symm (by rw [(hσp _).1]; exact hesa'.symm)⟩⟩
    · ext i
      by_cases hi : i ∈ Finset.univ.filter fun j : Fin (2 * t) ↦ j < σ j
      · obtain ⟨a, ha⟩ := e.surjective ⟨i, hi⟩
        have hceq : i = (e a).1 := congrArg Subtype.val ha.symm
        rw [hceq, mkPairedTuple_apply_e]
        simp [u]
      · have hsi : σ i ∈ Finset.univ.filter fun j : Fin (2 * t) ↦ j < σ j := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσp i).1]
          exact lt_of_le_of_ne (not_lt.mp (by simpa using hi)) (hσp i).2
        obtain ⟨a, ha⟩ := e.surjective ⟨σ i, hsi⟩
        have hceq : i = σ (e a).1 := by
          have := congrArg Subtype.val ha.symm; rw [← this, (hσp i).1]
        rw [hceq, mkPairedTuple_apply_sigma_e hσ e]
        simp [u]
  · intro u hu
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset] at hu
    exact (integral_prod_mkPairedTuple_eq p hσ e hu.1 hu.2).symm

/-- Exact evaluation of the `pairedTupleFinset` (`𝔖'_{2t}`) contribution to the `2t`-th moment:
`#(fpfInvolutionFinset (2 * t)) * disjointPairProdSum (goodTupleFinset A Pset b n 2) ... t`. -/
theorem sum_pairedTupleFinset_integral_eq {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n t : ℕ)
    (p : unitInterval) :
    (∑ χ ∈ pairedTupleFinset A Pset b n (2 * t),
        ∫ S, (∏ i : Fin (2 * t), solSetCentered p (χ i) S) ∂randIntSet n p) =
      (#(fpfInvolutionFinset (2 * t)) : ℝ) *
        disjointPairProdSum (goodTupleFinset A Pset b n 2)
          (fun y ↦ solImg (y 0) ∪ solImg (y 1))
          (fun y ↦ pairCov p (solImg (y 0)) (solImg (y 1))) t := by
  classical
  have hpart : pairedTupleFinset A Pset b n (2 * t) =
      (fpfInvolutionFinset (2 * t)).biUnion fun σ ↦
        (pairedTupleFinset A Pset b n (2 * t)).filter
          (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))) := by
    ext χ
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun hχ ↦ ?_, fun ⟨_, _, hχ, _⟩ ↦ hχ⟩
    obtain ⟨σ, ⟨hσ, hdj⟩, _⟩ := existsUnique_fpfInvolution_of_mem_pairedTupleFinset hχ
    exact ⟨σ, hσ, hχ, hdj⟩
  have hdisj : Set.PairwiseDisjoint (fpfInvolutionFinset (2 * t) : Set (Equiv.Perm (Fin (2 * t))))
      fun σ ↦ (pairedTupleFinset A Pset b n (2 * t)).filter
        (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))) := by
    intro σ₁ h₁ σ₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro χ hc₁ hc₂
    rw [Finset.mem_filter] at hc₁ hc₂
    obtain ⟨σ, _, huniq⟩ := existsUnique_fpfInvolution_of_mem_pairedTupleFinset hc₁.1
    exact hne ((huniq σ₁ ⟨h₁, hc₁.2⟩).trans (huniq σ₂ ⟨h₂, hc₂.2⟩).symm)
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ∑ σ ∈ fpfInvolutionFinset (2 * t),
        ∑ χ ∈ (pairedTupleFinset A Pset b n (2 * t)).filter
            (fun χ ↦ ∀ i, ¬ Disjoint (solImg (χ i)) (solImg (χ (σ i)))),
          ∫ S, (∏ i : Fin (2 * t), solSetCentered p (χ i) S) ∂randIntSet n p
      = ∑ _σ ∈ fpfInvolutionFinset (2 * t),
          disjointPairProdSum (goodTupleFinset A Pset b n 2)
            (fun y ↦ solImg (y 0) ∪ solImg (y 1))
            (fun y ↦ pairCov p (solImg (y 0)) (solImg (y 1))) t :=
        Finset.sum_congr rfl fun σ hσ ↦ sum_pairedTupleBySigma_integral_eq A Pset b n t p hσ
    _ = (#(fpfInvolutionFinset (2 * t)) : ℝ) *
          disjointPairProdSum (goodTupleFinset A Pset b n 2)
            (fun y ↦ solImg (y 0) ∪ solImg (y 1))
            (fun y ↦ pairCov p (solImg (y 0)) (solImg (y 1))) t := by
        rw [Finset.sum_const, nsmul_eq_mul]

end FPFInvolutions

/-! ### 3. Standardized random variables and Gaussian subsequence principle -/

section SubsequenceGaussian

/-- Standardized random variable `X ↦ (X - 𝔼[X]) / √Var[X]`. -/
noncomputable def stdRV {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (ω : Ω) : ℝ :=
  (X ω - ∫ x, X x ∂μ) / Real.sqrt Var[X; μ]

theorem stdRV_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    stdRV X μ ω = (X ω - ∫ x, X x ∂μ) / Real.sqrt Var[X; μ] := rfl

@[fun_prop]
theorem measurable_stdRV {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} (hX : Measurable X)
    (μ : Measure Ω) : Measurable (stdRV X μ) := by
  rw [show stdRV X μ = fun ω ↦ (X ω - ∫ x, X x ∂μ) / Real.sqrt Var[X; μ] from rfl]
  exact (hX.sub measurable_const).div_const _

theorem aemeasurable_stdRV {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEMeasurable X μ) : AEMeasurable (stdRV X μ) μ := by
  rw [show stdRV X μ = fun ω ↦ (X ω - ∫ x, X x ∂μ) / Real.sqrt Var[X; μ] from rfl]
  exact (hX.sub_const _).div_const _

theorem stdRV_congr_ae {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXY : X =ᵐ[μ] Y) : stdRV X μ =ᵐ[μ] stdRV Y μ := by
  have hint : ∫ x, X x ∂μ = ∫ x, Y x ∂μ := integral_congr_ae hXY
  have hvar : Var[X; μ] = Var[Y; μ] := variance_congr hXY
  filter_upwards [hXY] with ω hω
  simp only [stdRV_def, hω, hint, hvar]

theorem tendstoInDistribution_stdRV_congr_ae {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {X Y : (i : ι) → Ω i → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hXY : ∀ i, X i =ᵐ[μ i] Y i)
    (h : TendstoInDistribution (fun i ↦ stdRV (X i) (μ i)) l id μ ν) :
    TendstoInDistribution (fun i ↦ stdRV (Y i) (μ i)) l id μ ν :=
  h.congr (fun i ↦ stdRV_congr_ae (hXY i)) EventuallyEq.rfl

private lemma integrable_exp_abs_gaussianReal :
    Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) (gaussianReal 0 1) := by
  have hdom := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply, one_mul]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos ((-1 : ℝ) * x)]
  · rw [abs_of_nonpos hx, neg_one_mul]; linarith [Real.exp_pos ((1 : ℝ) * x)]

/-- **Method-of-moments criterion (`\label{eq:moment_goal}`):** if `Var[X n; μ n] > 0` eventually,
even central moments satisfy `μ_{2k} / μ_2 ^ k → (2k)! / (2^k k!)`, and odd central moments
satisfy `μ_{2k+1} / (√μ_2) ^ (2k+1) → 0`, then `stdRV (X n) (μ n) →^d 𝒩(0, 1)`. -/
theorem tendstoInDistribution_gaussianReal_of_moment_goal
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hInt : ∀ m : ℕ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ (X n ω - ∫ x, X n x ∂μ n) ^ m) (μ n))
    (hVar : ∀ᶠ n in atTop, 0 < Var[X n; μ n])
    (hEven : ∀ k : ℕ,
      Tendsto (fun n ↦ centralMoment (X n) (2 * k) (μ n) / Var[X n; μ n] ^ k) atTop
        (𝓝 (((2 * k)! : ℝ) / ((2 : ℝ) ^ k * (k ! : ℝ)))))
    (hOdd : ∀ k : ℕ,
      Tendsto (fun n ↦
          centralMoment (X n) (2 * k + 1) (μ n) / (Real.sqrt Var[X n; μ n]) ^ (2 * k + 1))
        atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ stdRV (X n) (μ n)) atTop id μ (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_forall_tendsto_integral_pow
    (fun n ↦ aemeasurable_stdRV (hX n)) ⟨1, zero_lt_one, integrable_exp_abs_gaussianReal⟩
    (fun m ↦ ?_) (fun m ↦ ?_)
  · filter_upwards [hInt m] with n hn
    have hpow : (fun ω ↦ stdRV (X n) (μ n) ω ^ m) =
        fun ω ↦ (1 / (Real.sqrt Var[X n; μ n]) ^ m) * (X n ω - ∫ x, X n x ∂μ n) ^ m := by
      ext ω; simp only [stdRV_def, div_pow, one_div]; ring
    rw [hpow]
    exact hn.const_mul _
  · have hmom_eq (n : ℕ) :
        (∫ ω, stdRV (X n) (μ n) ω ^ m ∂μ n) =
          centralMoment (X n) m (μ n) / (Real.sqrt Var[X n; μ n]) ^ m := by
      have hpow : (fun ω ↦ stdRV (X n) (μ n) ω ^ m) =
          fun ω ↦ ((Real.sqrt Var[X n; μ n]) ^ m)⁻¹ * (X n ω - ∫ x, X n x ∂μ n) ^ m := by
        ext ω; simp only [stdRV_def, div_pow, inv_eq_one_div]; ring
      rw [hpow, integral_const_mul, div_eq_inv_mul]
      rfl
    simp_rw [hmom_eq]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [integral_pow_gaussianReal_zero_one_even k]
      refine (hEven k).congr' ?_
      filter_upwards [hVar] with n hn
      have hsq : (Real.sqrt Var[X n; μ n]) ^ (2 * k) = Var[X n; μ n] ^ k := by
        rw [pow_mul, Real.sq_sqrt hn.le]
      rw [hsq]
    · rw [integral_pow_gaussianReal_zero_one_odd k]
      exact hOdd k

private lemma exists_strictMono_comp_of_tendsto_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ StrictMono (f ∘ θ) := by
  have hstep (k : ℕ) : ∃ m, k < m ∧ f k < f m := by
    obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (f k + 1))
    exact ⟨max A (k + 1), lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _),
      lt_of_lt_of_le (Nat.lt_succ_self (f k)) (hA _ (le_max_left _ _))⟩
  let next (k : ℕ) : ℕ := Classical.choose (hstep k)
  let θ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  have hθ_lt (n : ℕ) : θ n < θ (n + 1) := (Classical.choose_spec (hstep (θ n))).1
  have hf_lt (n : ℕ) : f (θ n) < f (θ (n + 1)) := (Classical.choose_spec (hstep (θ n))).2
  exact ⟨θ, strictMono_nat_of_lt_succ hθ_lt, strictMono_nat_of_lt_succ hf_lt⟩

/-- Subsequence reduction for `randIntSet n (p n)` over `p n ∈ [0, 1]`: if convergence in
distribution to `𝒩(0, 1)` holds along every subsequence on which `(p (ψ k) : ℝ)` tends to
`0 < a < 1`, `a = 1`, or `a = 0`, then it holds for the full sequence. -/
theorem tendstoInDistribution_gaussianReal_of_cases_Icc
    (p : ℕ → unitInterval) (Y : (n : ℕ) → Set ℤ → ℝ)
    (hY : ∀ n, AEMeasurable (Y n) (randIntSet n (p n)))
    (hMid : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 a) →
      TendstoInDistribution (fun k ↦ Y (ψ k)) atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k)))
        (gaussianReal 0 1))
    (hOne : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1) →
      TendstoInDistribution (fun k ↦ Y (ψ k)) atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k)))
        (gaussianReal 0 1))
    (hZero : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0) →
      TendstoInDistribution (fun k ↦ Y (ψ k)) atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k)))
        (gaussianReal 0 1)) :
    TendstoInDistribution Y atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
  refine ⟨hY, aemeasurable_id, Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  have hmem : ∀ k, (p (ns k) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ (p (ns k)).2
  obtain ⟨a, ha, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  obtain ⟨θ, hθ_mono, hcomp_mono⟩ :=
    exists_strictMono_comp_of_tendsto_atTop (hns.comp hψ_mono.tendsto_atTop)
  refine ⟨ψ ∘ θ, ?_⟩
  have hp_lim : Tendsto (fun k ↦ (p ((ns ∘ (ψ ∘ θ)) k) : ℝ)) atTop (𝓝 a) :=
    hψ_lim.comp hθ_mono.tendsto_atTop
  have hdist : TendstoInDistribution (fun k ↦ Y ((ns ∘ (ψ ∘ θ)) k)) atTop id
      (fun k ↦ randIntSet ((ns ∘ (ψ ∘ θ)) k) (p ((ns ∘ (ψ ∘ θ)) k))) (gaussianReal 0 1) := by
    rcases eq_or_lt_of_le ha.1 with rfl | ha0
    · exact hZero (ns ∘ (ψ ∘ θ)) hcomp_mono hp_lim
    · rcases eq_or_lt_of_le ha.2 with rfl | ha1
      · exact hOne (ns ∘ (ψ ∘ θ)) hcomp_mono hp_lim
      · exact hMid (ns ∘ (ψ ∘ θ)) hcomp_mono a ha0 ha1 hp_lim
  exact hdist.tendsto

end SubsequenceGaussian

end Papers.arxiv_2111_03526
