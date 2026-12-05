module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02703.FormalSolution
public import Papers.arxiv_2106_02703.LogSpectrumRates

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Block Poincaré Infrastructure for the Logarithmic Spectrum

Provides the permutation-transfer identities, dyadic block decomposition `B_0, B_1, ..., B_M`
(`M = ⌊log₂ N⌋`), within-block and between-block Dirichlet energy bounds, and 1D discrete weighted
Hardy inequalities used by `Papers.arxiv_2106_02703.RelaxationScaling` to prove the exact
spectral relaxation-time and search-time scaling laws across all three regimes (`a β > 1`,
`a β = 1`, `0 < a β < 1`).

## Main definitions

* `dyadicBlockIdx`, `dyadicBlock`: dyadic block partition of `Fin N` with `B_0 = {0}`,
  `B_m = [2^{m-1}, 2^m)` for `1 ≤ m < M`, and merged tail `B_M = [2^{M-1}, N)`.
* `dyadicBlockWeight`, `dyadicBlockMean`: block Gibbs weight `W_m` and conditional mean `f̄_m`.

## Main results

* `relaxationTime_log_eq_sorted`, `exp_glauber_uniform_unsorted_eq_sorted`: transfer of spectral
  gap, relaxation time, and uniform-start evolution between unsorted `totalEnergies` and
  `sortedLogEnergies`.
* `dirichletForm_eq_sum_lt`, `gibbsProb_sortedLog_excited_bounds`: upper-triangular Dirichlet
  form and two-sided excited Gibbs-weight bounds.
* `dyadic_within_add_between_le_dirichlet`, `gibbsVar_le_dyadic_decomp`, `block_hardy_from_rpow`,
  `hardy_decaying`, `hardy_growing`: complete dyadic Poincaré and weighted Hardy toolkit.
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators Matrix
open Filter Topology

section PermutationTransfer

/-- Equivariance of `glauberRate` under index permutations. -/
theorem glauberRate_comp_equiv {N : ℕ} (ε : Fin N → ℝ) (β v : ℝ) (σ : Equiv.Perm (Fin N))
    (i j : Fin N) :
    glauberRate (ε ∘ σ) β v i j = glauberRate ε β v (σ i) (σ j) := by
  by_cases h : i = j
  · subst h; simp [glauberRate_self]
  · have h' : σ i ≠ σ j := fun heq ↦ h (σ.injective heq)
    have hmat := congrFun (congrFun (glauberMatrix_submatrix_equiv ε β v σ) i) j
    simpa [glauberMatrix_eq_masterMatrix, Matrix.submatrix_apply, masterMatrix_apply_ne, h, h']
      using hmat.symm

/-- Spectral gap and relaxation time of the unsorted logarithmic model equal those of
`sortedLogEnergies`. -/
theorem relaxationTime_log_eq_sorted {N : ℕ} (hN : 2 ≤ N) (a b β v : ℝ) (ℓ : Fin N) :
    let ε_u := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let ε_s := sortedLogEnergies a b ℓ
    let hdb_u := glauberRate_detailedBalance ε_u β v
    let hdb_s := glauberRate_detailedBalance ε_s β v
    secondEigenvalue hdb_u (by simpa using hN) = secondEigenvalue hdb_s (by simpa using hN) ∧
      relaxationTime hdb_u (by simpa using hN) = relaxationTime hdb_s (by simpa using hN) := by
  intro ε_u ε_s hdb_u hdb_s
  let σ := sortedLogPerm ℓ
  have hcomp : ε_s = ε_u ∘ σ := sortedLogEnergies_eq_comp a b ℓ
  have hrate : glauberRate ε_s β v = fun i j ↦ glauberRate ε_u β v (σ i) (σ j) := by
    funext i j; rw [hcomp]; exact glauberRate_comp_equiv ε_u β v σ i j
  have hdb' : SatisfiesDetailedBalance (fun i j ↦ glauberRate ε_u β v (σ i) (σ j))
      (ε_u ∘ σ) β := by
    rw [← hrate, ← hcomp]; exact hdb_s
  have htr := secondEigenvalue_comp_equiv hdb_u σ (by simpa using hN) (by simpa using hN)
  have hse_eq : secondEigenvalue hdb' (by simpa using hN) =
      secondEigenvalue hdb_s (by simpa using hN) := by
    have hsm : symmetrizedMatrix (fun i j ↦ glauberRate ε_u β v (σ i) (σ j)) (ε_u ∘ σ) β =
        symmetrizedMatrix (glauberRate ε_s β v) ε_s β := by
      rw [← hrate, ← hcomp]
    have hÃ1 := symmetrizedMatrix_isHermitian hdb'
    have hÃ2 := symmetrizedMatrix_isHermitian hdb_s
    have hlist : List.ofFn hÃ1.eigenvalues₀ = List.ofFn hÃ2.eigenvalues₀ := by
      rw [← hÃ1.sort_roots_charpoly_eq_eigenvalues₀, ← hÃ2.sort_roots_charpoly_eq_eigenvalues₀,
        hsm]
    have h1 : (List.ofFn hÃ1.eigenvalues₀)[1]'(by simp; omega) =
        (List.ofFn hÃ2.eigenvalues₀)[1]'(by simp; omega) := by
      simp only [hlist]
    rw [secondEigenvalue_eq, secondEigenvalue_eq]
    simpa [List.getElem_ofFn] using h1
  refine ⟨htr.1.symm.trans hse_eq, ?_⟩
  rw [relaxationTime_eq, relaxationTime_eq, htr.1.symm.trans hse_eq]

/-- Uniform-initial-state target probability in the unsorted basis equals sorted ground-state
probability at `0`. -/
theorem exp_glauber_uniform_unsorted_eq_sorted {N : ℕ} (hN : 1 ≤ N)
    (a b β v : ℝ) (ℓ : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    let ε_u := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let ε_s := sortedLogEnergies a b ℓ
    let u : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    (NormedSpace.exp (t • glauberMatrix ε_u β v) *ᵥ u) ℓ =
      (NormedSpace.exp (t • glauberMatrix ε_s β v) *ᵥ u) ⟨0, by omega⟩ := by
  intro ε_u ε_s u
  let σ := sortedLogPerm ℓ
  let A_u := glauberMatrix ε_u β v
  let A_s := glauberMatrix ε_s β v
  let q : ℝ → Fin N → ℝ := fun s k ↦ (NormedSpace.exp (s • A_u) *ᵥ u) (σ k)
  have hcomp : ε_s = ε_u ∘ σ := sortedLogEnergies_eq_comp a b ℓ
  have hsub : A_s = A_u.submatrix σ σ := by
    rw [show A_s = glauberMatrix (ε_u ∘ σ) β v by rw [← hcomp]]
    exact (glauberMatrix_submatrix_equiv ε_u β v σ).symm
  have hq0 : q 0 = u := by
    ext k; simp [q, u, zero_smul, NormedSpace.exp_zero]
  have hq_ode : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt q (masterMatrix (glauberRate ε_s β v) *ᵥ q s) (Set.Ici 0) s := by
    intro s _
    have hcoord : ∀ k : Fin N,
        HasDerivAt (fun r ↦ q r k) ((masterMatrix (glauberRate ε_s β v) *ᵥ q s) k) s := by
      intro k
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun r ↦ NormedSpace.exp (r • A_u) (σ k) j * u j)
            ((NormedSpace.exp (s • A_u) * A_u) (σ k) j * u j) s := fun j _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply A_u s (σ k) j).mul_const (u j)
      have hsum := HasDerivAt.fun_sum hterm
      have hcomm : NormedSpace.exp (s • A_u) * A_u = A_u * NormedSpace.exp (s • A_u) :=
        ((Commute.refl A_u).smul_right s).exp_right.symm
      have hval1 : ∑ j : Fin N, (NormedSpace.exp (s • A_u) * A_u) (σ k) j * u j =
          (A_u *ᵥ (NormedSpace.exp (s • A_u) *ᵥ u)) (σ k) := by
        rw [hcomm]
        exact (congrFun (Matrix.mulVec_mulVec u A_u (NormedSpace.exp (s • A_u))) (σ k)).symm
      have hval2 : (A_u *ᵥ (NormedSpace.exp (s • A_u) *ᵥ u)) (σ k) =
          (masterMatrix (glauberRate ε_s β v) *ᵥ q s) k := by
        rw [← glauberMatrix_eq_masterMatrix]
        change ∑ j : Fin N, A_u (σ k) j * (NormedSpace.exp (s • A_u) *ᵥ u) j =
          ∑ j : Fin N, A_s k j * q s j
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsub, Matrix.submatrix_apply]
      rw [hval1, hval2] at hsum
      exact hsum
    have hfd := hasFDerivAt_pi.mpr fun k ↦ (hcoord k).hasFDerivAt
    have hd : HasDerivAt q (masterMatrix (glauberRate ε_s β v) *ᵥ q s) s := by
      rw [hasDerivAt_iff_hasFDerivAt]
      convert hfd using 1
      ext r; simp
    exact hd.hasDerivWithinAt
  have huniq := (masterMatrix_ode_solution (glauberRate ε_s β v) u).2 q hq_ode t ht
  rw [hq0, ← glauberMatrix_eq_masterMatrix] at huniq
  have hev := congrFun huniq ⟨0, by omega⟩
  simpa [q, σ, sortedLogPerm_zero (by omega : 0 < N)] using hev

end PermutationTransfer

section DyadicBlocks

private lemma exp_rpow_log' {x p : ℝ} (hx : 0 < x) :
    Real.exp (p * Real.log x) = x ^ p := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

/-- For `u < w` in the sorted logarithmic spectrum, the downward Glauber rate satisfies
`v_{u w} ≥ v / (2 (w + 1))`. -/
theorem glauberRate_sortedLog_down_ge {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (ℓ : Fin N)
    {u w : Fin N} (huw : u < w) :
    v / (2 * (w.val + 1 : ℝ)) ≤ glauberRate (sortedLogEnergies a b ℓ) β v u w := by
  let ε := sortedLogEnergies a b ℓ
  have hne : u ≠ w := ne_of_lt huw
  have hrcu := rankCount_sortedLogEnergies hN ha hab ℓ u
  have hrcw := rankCount_sortedLogEnergies hN ha hab ℓ w
  have hmax : max (rankCount ε u : ℝ) (rankCount ε w : ℝ) = (w.val + 1 : ℝ) := by
    rw [hrcu, hrcw]; push_cast
    exact max_eq_right (by have : (u.val : ℝ) ≤ (w.val : ℝ) := by exact_mod_cast le_of_lt huw
                           linarith)
  rw [glauberRate_apply_ne _ _ _ hne, hmax]
  have hεlt : ε u < ε w := sortedLogEnergies_strictMono hN ha hab ℓ huw
  have hexp_lt : Real.exp (-(β * ε w) + β * ε u) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have hden_le : 1 + Real.exp (-(β * ε w) + β * ε u) ≤ 2 := by linarith
  have hinv_ge : (2 : ℝ)⁻¹ ≤ (1 + Real.exp (-(β * ε w) + β * ε u))⁻¹ :=
    inv_anti₀ (by positivity) hden_le
  have hwpos : (0 : ℝ) < (w.val + 1 : ℝ) := by positivity
  calc v / (2 * (w.val + 1 : ℝ))
      = v / (w.val + 1 : ℝ) * (2 : ℝ)⁻¹ := by field_simp [hwpos.ne']
    _ ≤ v / (w.val + 1 : ℝ) * (1 + Real.exp (-(β * ε w) + β * ε u))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_ge (by positivity)

/-- Upper-triangular form of the Dirichlet form for any detailed-balance chain on `Fin N`:
`E(f, f) = ∑ u, ∑ w > u, π_w * v_{u w} * (f w - f u)²`. -/
theorem dirichletForm_eq_sum_lt {N : ℕ} {rate : Fin N → Fin N → ℝ} {ε : Fin N → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance rate ε β) (f : Fin N → ℝ) :
    dirichletForm rate ε β f =
      ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w),
        gibbsProb ε β w * rate u w * (f w - f u) ^ 2 := by
  let g : Fin N → Fin N → ℝ := fun k l ↦ gibbsProb ε β l * rate k l * (f k - f l) ^ 2
  have hsym : ∀ k l : Fin N, g k l = g l k := by
    intro k l
    have h := (satisfiesDetailedBalance_iff.mp hdb) k l
    have hpi : gibbsProb ε β l * rate k l = gibbsProb ε β k * rate l k := by
      rw [gibbsProb_eq_inv_mul_exp, gibbsProb_eq_inv_mul_exp]
      calc (gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε l)) * rate k l
          = (gibbsPartition ε β)⁻¹ * (rate k l * Real.exp (-(β * ε l))) := by ring
        _ = (gibbsPartition ε β)⁻¹ * (rate l k * Real.exp (-(β * ε k))) := by rw [h]
        _ = (gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε k)) * rate l k := by ring
    dsimp only [g]; rw [hpi]; ring
  have hdiag : ∀ k : Fin N, g k k = 0 := fun k ↦ by simp [g]
  have hsplit : ∑ k : Fin N, ∑ l : Fin N, g k l =
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ k < l), g k l) +
        (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l < k), g k l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag k, zero_add]
    have hdisj : Disjoint (Finset.univ.filter fun l : Fin N ↦ k < l)
        (Finset.univ.filter fun l : Fin N ↦ l < k) := by
      rw [Finset.disjoint_filter]
      intro l _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
    have hunion : Finset.univ.erase k =
        (Finset.univ.filter fun l : Fin N ↦ k < l) ∪
          (Finset.univ.filter fun l : Fin N ↦ l < k) := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      constructor
      · intro h; exact lt_or_gt_of_ne h.symm
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    rw [hunion, Finset.sum_union hdisj]
  have hswap : (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l < k), g k l) =
      ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), g u w := by
    calc ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l < k), g k l
        = ∑ k : Fin N, ∑ l : Fin N, if l < k then g k l else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_filter]
      _ = ∑ l : Fin N, ∑ k : Fin N, if l < k then g k l else 0 := Finset.sum_comm
      _ = ∑ l : Fin N, ∑ k : Fin N, if l < k then g l k else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hsym k l]
      _ = ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), g u w := by
            refine Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_filter]
  rw [dirichletForm_eq_half_sum]
  change (1 / 2 : ℝ) * (∑ k : Fin N, ∑ l : Fin N, g k l) = _
  rw [hsplit, hswap]
  have hrew : ∀ u w : Fin N, g u w = gibbsProb ε β w * rate u w * (f w - f u) ^ 2 := fun u w ↦ by
    dsimp only [g]; ring
  simp_rw [hrew]; ring

/-- Lower bound on the Dirichlet form for the sorted logarithmic spectrum:
`E(f, f) ≥ (v / 2) ∑_{u < w} (π_w / (w + 1)) (f w - f u)²`. -/
private lemma dirichletForm_sortedLog_ge {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (ℓ : Fin N) (f : Fin N → ℝ) :
    (v / 2) * ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w),
        (gibbsProb (sortedLogEnergies a b ℓ) β w / (w.val + 1 : ℝ)) * (f w - f u) ^ 2 ≤
      dirichletForm (glauberRate (sortedLogEnergies a b ℓ) β v) (sortedLogEnergies a b ℓ) β f := by
  let ε := sortedLogEnergies a b ℓ
  rw [dirichletForm_eq_sum_lt (glauberRate_detailedBalance ε β v) f, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  have huw : u < w := (Finset.mem_filter.mp hw).2
  have hrate := glauberRate_sortedLog_down_ge hN ha hab hβ hv ℓ huw
  have hpi := gibbsProb_nonneg ε β w
  have hsq : 0 ≤ (f w - f u) ^ 2 := sq_nonneg _
  have hwpos : (0 : ℝ) < (w.val + 1 : ℝ) := by positivity
  calc (v / 2) * ((gibbsProb ε β w / (w.val + 1 : ℝ)) * (f w - f u) ^ 2)
      = gibbsProb ε β w * (v / (2 * (w.val + 1 : ℝ))) * (f w - f u) ^ 2 := by
          field_simp [hwpos.ne']
    _ ≤ gibbsProb ε β w * glauberRate ε β v u w * (f w - f u) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hpi) hsq

/-- Two-sided pointwise Gibbs weight estimate on excited states `k.val ≥ 1` of the sorted
logarithmic spectrum (`γ = a β > 0`):
`Z⁻¹ (k + 1)^{-γ} ≤ π_k ≤ 2^γ Z⁻¹ (k + 1)^{-γ}`. -/
theorem gibbsProb_sortedLog_excited_bounds {N : ℕ} {a : ℝ} (b : ℝ) {β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ℓ k : Fin N) (hk : 1 ≤ k.val) :
    let ε := sortedLogEnergies a b ℓ
    let Z := gibbsPartition ε β
    let γ := a * β
    Z⁻¹ * (k.val + 1 : ℝ) ^ (-γ) ≤ gibbsProb ε β k ∧
      gibbsProb ε β k ≤ (2 : ℝ) ^ γ * Z⁻¹ * (k.val + 1 : ℝ) ^ (-γ) := by
  intro ε Z γ
  have : Nonempty (Fin N) := ⟨ℓ⟩
  have hZpos : 0 < Z := gibbsPartition_pos ε β
  have hγ : 0 < γ := mul_pos ha hβ
  have hk_ne0 : k.val ≠ 0 := by omega
  have harg := sortedLogArg_bounds ℓ k hk
  have harg_pos : (0 : ℝ) < (sortedLogArg ℓ k : ℝ) := by exact_mod_cast harg.1
  have hk1_pos : (0 : ℝ) < (k.val + 1 : ℝ) := by positivity
  have hexp : Real.exp (-(β * ε k)) = (sortedLogArg ℓ k : ℝ) ^ (-γ) := by
    rw [show ε k = a * Real.log (sortedLogArg ℓ k : ℝ) from
      sortedLogEnergies_of_ne_zero a b ℓ k hk_ne0]
    rw [show -(β * (a * Real.log (sortedLogArg ℓ k : ℝ))) =
      (-γ) * Real.log (sortedLogArg ℓ k : ℝ) by dsimp only [γ]; ring]
    exact exp_rpow_log' harg_pos
  have hlo : (k.val + 1 : ℝ) ^ (-γ) ≤ (sortedLogArg ℓ k : ℝ) ^ (-γ) := by
    have hle : (sortedLogArg ℓ k : ℝ) ≤ (k.val + 1 : ℝ) := by exact_mod_cast harg.2.2.1
    exact Real.rpow_le_rpow_of_nonpos harg_pos hle (by linarith)
  have hhi : (sortedLogArg ℓ k : ℝ) ^ (-γ) ≤ (2 : ℝ) ^ γ * (k.val + 1 : ℝ) ^ (-γ) := by
    have hge : (k.val + 1 : ℝ) / 2 ≤ (sortedLogArg ℓ k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk
      have harg_ge : (k.val : ℝ) ≤ (sortedLogArg ℓ k : ℝ) := by exact_mod_cast harg.2.1
      linarith
    calc (sortedLogArg ℓ k : ℝ) ^ (-γ)
        ≤ ((k.val + 1 : ℝ) / 2) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
      _ = (2 : ℝ) ^ γ * (k.val + 1 : ℝ) ^ (-γ) := by
          rw [Real.div_rpow hk1_pos.le (by norm_num : (0 : ℝ) ≤ 2),
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
  rw [gibbsProb_eq_inv_mul_exp, hexp]
  refine ⟨mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hZpos.le), ?_⟩
  calc Z⁻¹ * (sortedLogArg ℓ k : ℝ) ^ (-γ)
      ≤ Z⁻¹ * ((2 : ℝ) ^ γ * (k.val + 1 : ℝ) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hZpos.le)
    _ = (2 : ℝ) ^ γ * Z⁻¹ * (k.val + 1 : ℝ) ^ (-γ) := by ring

/-- Dyadic block index on `Fin N` (`M = Nat.log 2 N ≥ 1`):
block `0` is `{0}`; blocks `1 ≤ m < M` are `[2^{m-1}, 2^m)`; final block `M` merges
`[2^{M-1}, N)`. -/
def dyadicBlockIdx (N : ℕ) (k : Fin N) : ℕ :=
  if k.val = 0 then 0
  else if k.val < 2 ^ (Nat.log 2 N - 1) then Nat.log 2 k.val + 1
  else Nat.log 2 N

/-- The `m`-th dyadic block `B_m ⊆ Fin N`. -/
def dyadicBlock (N : ℕ) (m : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N ↦ dyadicBlockIdx N k = m

/-- Total Gibbs weight `W_m = ∑_{k ∈ B_m} π_k` of dyadic block `B_m`. -/
noncomputable def dyadicBlockWeight {N : ℕ} (a b β : ℝ) (ℓ : Fin N) (m : ℕ) : ℝ :=
  ∑ k ∈ dyadicBlock N m, gibbsProb (sortedLogEnergies a b ℓ) β k

/-- Gibbs-weighted conditional average `f̄_m = W_m⁻¹ ∑_{k ∈ B_m} π_k f(k)` on block `B_m`. -/
noncomputable def dyadicBlockMean {N : ℕ} (a b β : ℝ) (ℓ : Fin N) (f : Fin N → ℝ) (m : ℕ) : ℝ :=
  (dyadicBlockWeight a b β ℓ m)⁻¹ *
    ∑ k ∈ dyadicBlock N m, gibbsProb (sortedLogEnergies a b ℓ) β k * f k

/-- Within-block variance sum `∑_{m=1}^M ∑_{k ∈ B_m} π_k (f k - f̄_m)²`. -/
noncomputable def dyadicWithinVar {N : ℕ} (a b β : ℝ) (ℓ : Fin N) (f : Fin N → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
    ∑ k ∈ dyadicBlock N m,
      gibbsProb (sortedLogEnergies a b ℓ) β k * (f k - dyadicBlockMean a b β ℓ f m) ^ 2

/-- Between-block nearest-neighbor step energy `∑_{m=1}^M W_m (f̄_m - f̄_{m-1})²`. -/
noncomputable def dyadicBetweenEnergy {N : ℕ} (a b β : ℝ) (ℓ : Fin N) (f : Fin N → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
    dyadicBlockWeight a b β ℓ m *
      (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f (m - 1)) ^ 2

/-- Nonnegativity of `dyadicWithinVar`. -/
theorem dyadicWithinVar_nonneg {N : ℕ} (a b β : ℝ) (ℓ : Fin N) (f : Fin N → ℝ) :
    0 ≤ dyadicWithinVar a b β ℓ f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (gibbsProb_nonneg _ β k) (sq_nonneg _)

/-- Nonnegativity of `dyadicBetweenEnergy`. -/
theorem dyadicBetweenEnergy_nonneg {N : ℕ} (a b β : ℝ) (ℓ : Fin N) (f : Fin N → ℝ) :
    0 ≤ dyadicBetweenEnergy a b β ℓ f :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (Finset.sum_nonneg fun k _ ↦ gibbsProb_nonneg _ β k) (sq_nonneg _)

private lemma dyadicBlockIdx_le_log {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    dyadicBlockIdx N k ≤ Nat.log 2 N := by
  have hM : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  unfold dyadicBlockIdx
  split_ifs with h0 hlt
  · omega
  · have hlog : Nat.log 2 k.val < Nat.log 2 N - 1 := Nat.log_lt_of_lt_pow h0 hlt
    omega
  · exact le_rfl

private lemma dyadicBlock_zero {N : ℕ} (hN : 2 ≤ N) :
    dyadicBlock N 0 = {⟨0, by omega⟩} := by
  ext k
  rw [dyadicBlock, Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]
  have hM : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  unfold dyadicBlockIdx
  split_ifs with h0 hlt
  · simp [Fin.ext_iff, h0]
  · simp [Fin.ext_iff, h0]
  · simp [Fin.ext_iff, h0]; omega

private lemma dyadicBlock_mem_bounds {N : ℕ} (hN : 2 ≤ N) {m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ Nat.log 2 N) {k : Fin N} (hk : k ∈ dyadicBlock N m) :
    2 ^ (m - 1) ≤ k.val ∧ k.val < (if m < Nat.log 2 N then 2 ^ m else N) := by
  have hM : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  rw [dyadicBlock, Finset.mem_filter] at hk
  have hidx := hk.2
  unfold dyadicBlockIdx at hidx
  split_ifs at hidx with h0 hlt
  · omega
  · have hlog_lt : Nat.log 2 k.val < Nat.log 2 N - 1 := Nat.log_lt_of_lt_pow h0 hlt
    have hm_lt : m < Nat.log 2 N := by omega
    simp only [hm_lt, ↓reduceIte]
    have hlog_eq : Nat.log 2 k.val = m - 1 := by omega
    have hlo : 2 ^ (m - 1) ≤ k.val := by
      rw [← hlog_eq]; exact Nat.pow_log_le_self 2 h0
    have hhi : k.val < 2 ^ m := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k.val
      rwa [hlog_eq, show (m - 1).succ = m by omega] at this
    exact ⟨hlo, hhi⟩
  · have hm_eq : m = Nat.log 2 N := hidx.symm
    have hnot : ¬ m < Nat.log 2 N := by omega
    simp only [hnot, ↓reduceIte]
    exact ⟨by rw [hm_eq]; omega, k.isLt⟩

private lemma dyadicBlock_iff_pos {N : ℕ} (hN : 2 ≤ N) {m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ Nat.log 2 N) (k : Fin N) :
    k ∈ dyadicBlock N m ↔
      2 ^ (m - 1) ≤ k.val ∧ k.val < (if m < Nat.log 2 N then 2 ^ m else N) := by
  refine ⟨dyadicBlock_mem_bounds hN hm1 hmM, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hM : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have hk_ne0 : k.val ≠ 0 := by
    have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega
  rw [dyadicBlock, Finset.mem_filter]
  refine ⟨Finset.mem_univ k, ?_⟩
  unfold dyadicBlockIdx
  simp only [hk_ne0, ↓reduceIte]
  by_cases hm_lt : m < Nat.log 2 N
  · simp only [hm_lt, ↓reduceIte] at hhi
    have hle_pow : 2 ^ m ≤ 2 ^ (Nat.log 2 N - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt_pow : k.val < 2 ^ (Nat.log 2 N - 1) := lt_of_lt_of_le hhi hle_pow
    simp only [hlt_pow, ↓reduceIte]
    have h1 : m - 1 ≤ Nat.log 2 k.val := Nat.le_log_of_pow_le (by norm_num) hlo
    have h2 : Nat.log 2 k.val < m := Nat.log_lt_of_lt_pow hk_ne0 hhi
    omega
  · have hm_eq : m = Nat.log 2 N := by omega
    rw [hm_eq] at hlo ⊢
    have hnot : ¬ k.val < 2 ^ (Nat.log 2 N - 1) := by omega
    simp only [hnot, ↓reduceIte]

private lemma dyadicBlock_lt_of_lt {N : ℕ} (hN : 2 ≤ N) {m₁ m₂ : ℕ}
    (hm12 : m₁ < m₂) (hm2M : m₂ ≤ Nat.log 2 N) {u w : Fin N}
    (hu : u ∈ dyadicBlock N m₁) (hw : w ∈ dyadicBlock N m₂) :
    u < w := by
  have h2 := dyadicBlock_mem_bounds hN (by omega) hm2M hw
  by_cases hm1 : m₁ = 0
  · subst hm1
    rw [dyadicBlock_zero hN, Finset.mem_singleton] at hu
    subst hu
    have : 1 ≤ 2 ^ (m₂ - 1) := Nat.one_le_two_pow
    exact Fin.mk_lt_mk.mpr (by omega)
  · have h1 := dyadicBlock_mem_bounds hN (by omega) (by omega) hu
    have hm1_lt : m₁ < Nat.log 2 N := by omega
    simp only [hm1_lt, ↓reduceIte] at h1
    have hpow : 2 ^ m₁ ≤ 2 ^ (m₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact show u.val < w.val from lt_of_lt_of_le h1.2 (le_trans hpow h2.1)

private lemma dyadicBlock_card_bounds {N : ℕ} (hN : 2 ≤ N) {m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ Nat.log 2 N) :
    2 ^ (m - 1) ≤ (dyadicBlock N m).card ∧ (dyadicBlock N m).card ≤ 3 * 2 ^ (m - 1) := by
  have hM : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have h2M_le : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  let hi : ℕ := if m < Nat.log 2 N then 2 ^ m else N
  have hhi_le : hi ≤ N := by
    dsimp only [hi]; split_ifs with h
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) (le_of_lt h)) h2M_le
    · exact le_rfl
  have hbij : (dyadicBlock N m).card = (Finset.Ico (2 ^ (m - 1)) hi).card := by
    refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Ico.mpr ((dyadicBlock_iff_pos hN hm1 hmM k).mp hk)
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨⟨j, lt_of_lt_of_le hj.2 hhi_le⟩, ?_, rfl⟩
      exact (dyadicBlock_iff_pos hN hm1 hmM _).mpr hj
  rw [hbij, Nat.card_Ico]
  dsimp only [hi]
  split_ifs with h
  · have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega
  · have hm_eq : m = Nat.log 2 N := by omega
    rw [hm_eq]
    have hpow1 : 2 ^ Nat.log 2 N = 2 * 2 ^ (Nat.log 2 N - 1) := by
      have : Nat.log 2 N = (Nat.log 2 N - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hpow2 : 2 ^ (Nat.log 2 N + 1) = 4 * 2 ^ (Nat.log 2 N - 1) := by
      rw [pow_succ, hpow1]; ring
    omega

private lemma dyadicBlock_elem_bounds {N : ℕ} (hN : 2 ≤ N) {m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ Nat.log 2 N) {k : Fin N} (hk : k ∈ dyadicBlock N m) :
    (2 : ℝ) ^ (m - 1) ≤ (k.val + 1 : ℝ) ∧ (k.val + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
  have hb := dyadicBlock_mem_bounds hN hm1 hmM hk
  have hN_lt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  constructor
  · have h1 : 2 ^ (m - 1) ≤ k.val + 1 := by omega
    exact_mod_cast h1
  · have h2 : k.val + 1 ≤ 2 ^ (m + 1) := by
      split_ifs at hb with h
      · have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have hm_eq : m = Nat.log 2 N := by omega
        rw [hm_eq]; omega
    exact_mod_cast h2

/-- Pointwise Gibbs weight bounds on dyadic block `B_m` (`1 ≤ m ≤ M`):
`2^{-γ} Z⁻¹ (2^m)^{-γ} ≤ π_k ≤ 4^γ Z⁻¹ (2^m)^{-γ}`. -/
private lemma gibbsProb_on_dyadicBlock {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (b : ℝ) {β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ℓ : Fin N) {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ Nat.log 2 N)
    {k : Fin N} (hk : k ∈ dyadicBlock N m) :
    let ε := sortedLogEnergies a b ℓ
    let Z := gibbsPartition ε β
    let γ := a * β
    (2 : ℝ) ^ (-γ) * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ) ≤ gibbsProb ε β k ∧
      gibbsProb ε β k ≤ (4 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ) := by
  intro ε Z γ
  have : Nonempty (Fin N) := ⟨ℓ⟩
  have hZpos : 0 < Z := gibbsPartition_pos ε β
  have hγ : 0 < γ := mul_pos ha hβ
  have hb := dyadicBlock_mem_bounds hN hm1 hmM hk
  have hk1 : 1 ≤ k.val := le_trans Nat.one_le_two_pow hb.1
  have hpi := gibbsProb_sortedLog_excited_bounds b ha hβ ℓ k hk1
  have helem := dyadicBlock_elem_bounds hN hm1 hmM hk
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m1_eq : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m / 2 := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have h2m2_eq : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
  constructor
  · have hlo : ((2 : ℝ) ^ (m + 1)) ^ (-γ) ≤ (k.val + 1 : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) helem.2 (by linarith)
    calc (2 : ℝ) ^ (-γ) * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)
        = Z⁻¹ * ((2 : ℝ) ^ (m + 1)) ^ (-γ) := by
            rw [h2m2_eq, Real.mul_rpow (by norm_num) h2m_pos.le]; ring
      _ ≤ Z⁻¹ * (k.val + 1 : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hZpos.le)
      _ ≤ gibbsProb ε β k := hpi.1
  · have hhi : (k.val + 1 : ℝ) ^ (-γ) ≤ ((2 : ℝ) ^ (m - 1)) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) helem.1 (by linarith)
    have h4 : (4 : ℝ) ^ γ = (2 : ℝ) ^ γ * (2 : ℝ) ^ γ := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    calc gibbsProb ε β k
        ≤ (2 : ℝ) ^ γ * Z⁻¹ * (k.val + 1 : ℝ) ^ (-γ) := hpi.2
      _ ≤ (2 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ (m - 1)) ^ (-γ) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (4 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ) := by
          rw [h2m1_eq, Real.div_rpow h2m_pos.le (by norm_num : (0 : ℝ) ≤ 2),
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, h4]
          ring

/-- Total Gibbs weight of dyadic block `B_m` (`1 ≤ m ≤ M`):
`2^{-(1 + γ)} Z⁻¹ r^m ≤ W_m ≤ (3/2) 4^γ Z⁻¹ r^m` where `r = 2^{1 - γ}`. -/
private lemma dyadicBlockWeight_bounds {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (b : ℝ) {β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ℓ : Fin N) {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ Nat.log 2 N) :
    let ε := sortedLogEnergies a b ℓ
    let Z := gibbsPartition ε β
    let γ := a * β
    let r := (2 : ℝ) ^ (1 - γ)
    (2 : ℝ) ^ (-(1 + γ)) * Z⁻¹ * r ^ m ≤ dyadicBlockWeight a b β ℓ m ∧
      dyadicBlockWeight a b β ℓ m ≤ (3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹ * r ^ m := by
  intro ε Z γ r
  have : Nonempty (Fin N) := ⟨ℓ⟩
  have hZpos : 0 < Z := gibbsPartition_pos ε β
  have hcard := dyadicBlock_card_bounds hN hm1 hmM
  have h2m1 : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m * (2 : ℝ)⁻¹ := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hrm : r ^ m = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-γ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - γ)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (1 - γ) * (m : ℝ) = (m : ℝ) + (-γ) * (m : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
      mul_comm (-γ) (m : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  constructor
  · have hsum_ge : ((dyadicBlock N m).card : ℝ) *
        ((2 : ℝ) ^ (-γ) * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)) ≤ dyadicBlockWeight a b β ℓ m := by
      unfold dyadicBlockWeight
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦ (gibbsProb_on_dyadicBlock hN b ha hβ ℓ hm1 hmM hk).1
    have hcard_ge : (2 : ℝ) ^ (m - 1) ≤ ((dyadicBlock N m).card : ℝ) := by exact_mod_cast hcard.1
    have hpow_neg : (2 : ℝ) ^ (-(1 + γ)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-γ) := by
      rw [show -(1 + γ) = (-1 : ℝ) + (-γ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
    calc (2 : ℝ) ^ (-(1 + γ)) * Z⁻¹ * r ^ m
        = (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (-γ) * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)) := by
            rw [h2m1, hrm, hpow_neg]; ring
      _ ≤ ((dyadicBlock N m).card : ℝ) * ((2 : ℝ) ^ (-γ) * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ ≤ dyadicBlockWeight a b β ℓ m := hsum_ge
  · have hsum_le : dyadicBlockWeight a b β ℓ m ≤ ((dyadicBlock N m).card : ℝ) *
        ((4 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)) := by
      unfold dyadicBlockWeight
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦ (gibbsProb_on_dyadicBlock hN b ha hβ ℓ hm1 hmM hk).2
    have hcard_le : ((dyadicBlock N m).card : ℝ) ≤ 3 * (2 : ℝ) ^ (m - 1) := by
      exact_mod_cast hcard.2
    calc dyadicBlockWeight a b β ℓ m
        ≤ ((dyadicBlock N m).card : ℝ) * ((4 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)) := hsum_le
      _ ≤ 3 * (2 : ℝ) ^ (m - 1) * ((4 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹ * r ^ m := by rw [h2m1, hrm]; ring

/-- Within-block variance identity for any finite subset `B` with positive total weight `W > 0`. -/
private lemma subset_var_eq_sum_lt {N : ℕ} (π f : Fin N → ℝ) (B : Finset (Fin N))
    (hW : 0 < ∑ k ∈ B, π k) :
    let W := ∑ k ∈ B, π k
    let fm := W⁻¹ * ∑ k ∈ B, π k * f k
    ∑ k ∈ B, π k * (f k - fm) ^ 2 =
      W⁻¹ * ∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ u < w), π u * π w * (f w - f u) ^ 2 := by
  intro W fm
  have h1 : ∑ k ∈ B, π k * (f k - fm) ^ 2 =
      (∑ k ∈ B, π k * (f k) ^ 2) - W * fm ^ 2 := by
    have hexp : ∀ k ∈ B, π k * (f k - fm) ^ 2 =
        π k * (f k) ^ 2 - 2 * fm * (π k * f k) + π k * fm ^ 2 := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum : ∑ k ∈ B, π k * f k = W * fm := by
      dsimp only [fm]; rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]
    rw [hsum]; ring
  have h2 : ∑ u ∈ B, ∑ w ∈ B, π u * π w * (f w - f u) ^ 2 =
      2 * W * ((∑ k ∈ B, π k * (f k) ^ 2) - W * fm ^ 2) := by
    have hexp : ∀ u ∈ B, ∀ w ∈ B, π u * π w * (f w - f u) ^ 2 =
        π u * (π w * (f w) ^ 2) + π w * (π u * (f u) ^ 2) - 2 * (π u * f u) * (π w * f w) :=
      fun u _ w _ ↦ by ring
    have hsum_in : ∀ u ∈ B, ∑ w ∈ B, π u * π w * (f w - f u) ^ 2 =
        π u * (∑ w ∈ B, π w * (f w) ^ 2) + W * (π u * (f u) ^ 2) -
          (2 * (W * fm)) * (π u * f u) := by
      intro u hu
      rw [Finset.sum_congr rfl (fun w hw ↦ hexp u hu w hw), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      have hfm : ∑ w ∈ B, π w * f w = W * fm := by
        dsimp only [fm]; rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]
      rw [hfm]; ring
    rw [Finset.sum_congr rfl hsum_in, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hfm : ∑ u ∈ B, π u * f u = W * fm := by
      dsimp only [fm]; rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]
    rw [hfm]; ring
  have h3 : ∑ u ∈ B, ∑ w ∈ B, π u * π w * (f w - f u) ^ 2 =
      2 * ∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ u < w), π u * π w * (f w - f u) ^ 2 := by
    let g : Fin N → Fin N → ℝ := fun u w ↦ π u * π w * (f w - f u) ^ 2
    have hsym : ∀ u w, g u w = g w u := fun u w ↦ by dsimp only [g]; ring
    have hdiag : ∀ u, g u u = 0 := fun u ↦ by simp [g]
    have hsp : ∑ u ∈ B, ∑ w ∈ B, g u w =
        (∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ u < w), g u w) +
          (∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ w < u), g u w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.add_sum_erase _ _ hu, hdiag u, zero_add]
      have hdisj : Disjoint (B.filter fun w ↦ u < w) (B.filter fun w ↦ w < u) := by
        rw [Finset.disjoint_filter]
        intro w _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      have hunion : B.erase u = (B.filter fun w ↦ u < w) ∪ (B.filter fun w ↦ w < u) := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ⟨hne, hw⟩
          rcases lt_or_gt_of_ne hne.symm with h | h
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr ⟨hw, h⟩
        · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
          · exact ⟨ne_of_gt h, hw⟩
          · exact ⟨ne_of_lt h, hw⟩
      rw [hunion, Finset.sum_union hdisj]
    have hsw : (∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ w < u), g u w) =
        ∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ u < w), g u w := by
      calc ∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ w < u), g u w
          = ∑ u ∈ B, ∑ w ∈ B, if w < u then g u w else 0 :=
              Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_filter]
        _ = ∑ w ∈ B, ∑ u ∈ B, if w < u then g u w else 0 := Finset.sum_comm
        _ = ∑ w ∈ B, ∑ u ∈ B, if w < u then g w u else 0 :=
              Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [hsym u w]
        _ = ∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ u < w), g u w :=
              Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_filter]
    change ∑ u ∈ B, ∑ w ∈ B, g u w = _
    rw [hsp, hsw, two_mul]
  rw [h1]
  have heq : 2 * W * ((∑ k ∈ B, π k * (f k) ^ 2) - W * fm ^ 2) =
      2 * ∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ u < w), π u * π w * (f w - f u) ^ 2 :=
    h2.symm.trans h3
  have hcancel : W * ((∑ k ∈ B, π k * (f k) ^ 2) - W * fm ^ 2) =
      ∑ u ∈ B, ∑ w ∈ B.filter (fun w ↦ u < w), π u * π w * (f w - f u) ^ 2 := by linarith
  rw [← hcancel, ← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul]

/-- Orthogonal variance decomposition on a block `B` relative to a base value `c`. -/
private lemma subset_sq_sub_eq_var_add_mean_sq {N : ℕ} (π f : Fin N → ℝ) (B : Finset (Fin N))
    (hW : 0 < ∑ k ∈ B, π k) (c : ℝ) :
    let W := ∑ k ∈ B, π k
    let fm := W⁻¹ * ∑ k ∈ B, π k * f k
    ∑ k ∈ B, π k * (f k - c) ^ 2 =
      (∑ k ∈ B, π k * (f k - fm) ^ 2) + W * (fm - c) ^ 2 := by
  intro W fm
  have hcross : ∑ k ∈ B, π k * (f k - fm) = 0 := by
    have hexp : ∀ k ∈ B, π k * (f k - fm) = π k * f k - π k * fm := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hfm : ∑ k ∈ B, π k * f k = W * fm := by
      dsimp only [fm]; rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]
    rw [hfm, sub_self]
  have hexp : ∀ k ∈ B, π k * (f k - c) ^ 2 =
      π k * (f k - fm) ^ 2 + 2 * (fm - c) * (π k * (f k - fm)) + π k * (fm - c) ^ 2 :=
    fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.sum_mul]

/-- Between-block Cauchy–Schwarz bound: for nonempty blocks `B₁, B₂` with positive weights
`W₁, W₂`, `W₂ (f̄₂ - f̄₁)² ≤ W₁⁻¹ ∑_{u ∈ B₁} ∑_{w ∈ B₂} π_u π_w (f w - f u)²`. -/
private lemma between_blocks_sq_le {N : ℕ} (π f : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k)
    (B₁ B₂ : Finset (Fin N)) (hW₁ : 0 < ∑ u ∈ B₁, π u) (hW₂ : 0 < ∑ w ∈ B₂, π w) :
    let W₁ := ∑ u ∈ B₁, π u
    let W₂ := ∑ w ∈ B₂, π w
    let fm₁ := W₁⁻¹ * ∑ u ∈ B₁, π u * f u
    let fm₂ := W₂⁻¹ * ∑ w ∈ B₂, π w * f w
    W₂ * (fm₂ - fm₁) ^ 2 ≤
      W₁⁻¹ * ∑ u ∈ B₁, ∑ w ∈ B₂, π u * π w * (f w - f u) ^ 2 := by
  intro W₁ W₂ fm₁ fm₂
  have hdiff : W₁ * W₂ * (fm₂ - fm₁) = ∑ u ∈ B₁, ∑ w ∈ B₂, π u * π w * (f w - f u) := by
    have hexp : ∀ u ∈ B₁, ∑ w ∈ B₂, π u * π w * (f w - f u) =
        π u * (W₂ * fm₂) - (π u * f u) * W₂ := by
      intro u _
      have h1 : ∀ w ∈ B₂, π u * π w * (f w - f u) =
          π u * (π w * f w) - (π u * f u) * π w := fun w _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h2 : ∑ w ∈ B₂, π w * f w = W₂ * fm₂ := by
        dsimp only [fm₂]; rw [← mul_assoc, mul_inv_cancel₀ hW₂.ne', one_mul]
      rw [h2]
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have h1 : ∑ u ∈ B₁, π u * f u = W₁ * fm₁ := by
      dsimp only [fm₁]; rw [← mul_assoc, mul_inv_cancel₀ hW₁.ne', one_mul]
    rw [h1]; ring
  have hcs : (∑ p ∈ B₁ ×ˢ B₂, Real.sqrt (π p.1 * π p.2) *
        (Real.sqrt (π p.1 * π p.2) * (f p.2 - f p.1))) ^ 2 ≤
      (∑ p ∈ B₁ ×ˢ B₂, (Real.sqrt (π p.1 * π p.2)) ^ 2) *
        (∑ p ∈ B₁ ×ˢ B₂, (Real.sqrt (π p.1 * π p.2) * (f p.2 - f p.1)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (B₁ ×ˢ B₂) _ _
  have hlhs : ∑ p ∈ B₁ ×ˢ B₂, Real.sqrt (π p.1 * π p.2) *
        (Real.sqrt (π p.1 * π p.2) * (f p.2 - f p.1)) =
      W₁ * W₂ * (fm₂ - fm₁) := by
    rw [Finset.sum_product, hdiff]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hπ u) (hπ w))]
  have hrhs1 : ∑ p ∈ B₁ ×ˢ B₂, (Real.sqrt (π p.1 * π p.2)) ^ 2 = W₁ * W₂ := by
    rw [Finset.sum_product]
    have hsq : ∀ u w, (Real.sqrt (π u * π w)) ^ 2 = π u * π w := fun u w ↦
      Real.sq_sqrt (mul_nonneg (hπ u) (hπ w))
    simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have hrhs2 : ∑ p ∈ B₁ ×ˢ B₂, (Real.sqrt (π p.1 * π p.2) * (f p.2 - f p.1)) ^ 2 =
      ∑ u ∈ B₁, ∑ w ∈ B₂, π u * π w * (f w - f u) ^ 2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hπ u) (hπ w))]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hW_pos : 0 < W₁ * W₂ := mul_pos hW₁ hW₂
  have h1 : W₁ * W₂ * (fm₂ - fm₁) ^ 2 ≤
      ∑ u ∈ B₁, ∑ w ∈ B₂, π u * π w * (f w - f u) ^ 2 := by
    nlinarith [sq_nonneg (fm₂ - fm₁)]
  calc W₂ * (fm₂ - fm₁) ^ 2
      = W₁⁻¹ * (W₁ * W₂ * (fm₂ - fm₁) ^ 2) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hW₁.ne', one_mul]
    _ ≤ W₁⁻¹ * ∑ u ∈ B₁, ∑ w ∈ B₂, π u * π w * (f w - f u) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hW₁.le)

/-- Core dyadic block energy bound: for the sorted logarithmic spectrum (`N ≥ 2`, `0 < a < b`,
`β > 0`, `v > 0`, `γ = a β`), the within-block variances plus nearest-block step energies are
bounded by `(16 * 8^γ / v) * E(f, f)`. -/
theorem dyadic_within_add_between_le_dirichlet {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (ℓ : Fin N) (f : Fin N → ℝ) :
    dyadicWithinVar a b β ℓ f + dyadicBetweenEnergy a b β ℓ f ≤
      (16 * (8 : ℝ) ^ (a * β) / v) *
        dirichletForm (glauberRate (sortedLogEnergies a b ℓ) β v)
          (sortedLogEnergies a b ℓ) β f := by
  let ε := sortedLogEnergies a b ℓ
  let π := gibbsProb ε β
  let M := Nat.log 2 N
  have : Nonempty (Fin N) := ⟨ℓ⟩
  have hM : 1 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  set γ : ℝ := a * β
  have hγ : 0 < γ := mul_pos ha hβ
  have hZpos : 0 < gibbsPartition ε β := gibbsPartition_pos ε β
  have hW_pos : ∀ m ≤ M, 0 < dyadicBlockWeight a b β ℓ m := by
    intro m hm
    unfold dyadicBlockWeight
    by_cases hm0 : m = 0
    · subst hm0
      rw [dyadicBlock_zero hN, Finset.sum_singleton]
      exact gibbsProb_pos ε β _
    · have hcard := (dyadicBlock_card_bounds hN (by omega) hm).1
      have hne : (dyadicBlock N m).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos (m - 1)) hcard)
      exact Finset.sum_pos (fun k _ ↦ gibbsProb_pos ε β k) hne
  have h8 : (8 : ℝ) ^ γ = (4 : ℝ) ^ γ * (2 : ℝ) ^ γ := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have hpow_neg1 : (2 : ℝ) ^ (-(1 + γ)) = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ γ)⁻¹ := by
    rw [show -(1 + γ) = (-1 : ℝ) + (-γ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_neg_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hratio_block : ∀ m, 1 ≤ m → m ≤ M → ∀ u ∈ dyadicBlock N m,
      π u / dyadicBlockWeight a b β ℓ m ≤ 2 * (8 : ℝ) ^ γ / (2 : ℝ) ^ m := by
    intro m hm1 hmM u hu
    have hpu := (gibbsProb_on_dyadicBlock hN b ha hβ ℓ hm1 hmM hu).2
    have hWm := (dyadicBlockWeight_bounds hN b ha hβ ℓ hm1 hmM).1
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hrm : ((2 : ℝ) ^ (1 - γ)) ^ m = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-γ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - γ)) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (1 - γ) * (m : ℝ) = (m : ℝ) + (-γ) * (m : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
        mul_comm (-γ) (m : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hWm' : (2 : ℝ) ^ (-(1 + γ)) * (gibbsPartition ε β)⁻¹ *
        ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-γ)) ≤ dyadicBlockWeight a b β ℓ m := by
      rw [← hrm]; exact hWm
    have hlo_pos : 0 < (2 : ℝ) ^ (-(1 + γ)) * (gibbsPartition ε β)⁻¹ *
        ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-γ)) := by positivity
    calc π u / dyadicBlockWeight a b β ℓ m
        ≤ ((4 : ℝ) ^ γ * (gibbsPartition ε β)⁻¹ * ((2 : ℝ) ^ m) ^ (-γ)) /
            ((2 : ℝ) ^ (-(1 + γ)) * (gibbsPartition ε β)⁻¹ *
              ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-γ))) :=
          div_le_div₀ (by positivity) hpu hlo_pos hWm'
      _ = 2 * (8 : ℝ) ^ γ / (2 : ℝ) ^ m := by
          rw [h8, hpow_neg1]
          have h1 : (gibbsPartition ε β)⁻¹ ≠ 0 := inv_ne_zero hZpos.ne'
          have h2 : ((2 : ℝ) ^ m) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos h2m_pos _).ne'
          have h3 : (2 : ℝ) ^ γ ≠ 0 := (by positivity : (0 : ℝ) < (2 : ℝ) ^ γ).ne'
          field_simp [h1, h2, h3, h2m_pos.ne']
  let edgeVal : Fin N → Fin N → ℝ := fun u w ↦
    (π w / (w.val + 1 : ℝ)) * (f w - f u) ^ 2
  have hwithin : ∀ m ∈ Finset.Icc 1 M,
      ∑ k ∈ dyadicBlock N m, π k * (f k - dyadicBlockMean a b β ℓ f m) ^ 2 ≤
        8 * (8 : ℝ) ^ γ *
          ∑ u ∈ dyadicBlock N m, ∑ w ∈ (dyadicBlock N m).filter (fun w ↦ u < w), edgeVal u w := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hsub_eq := subset_var_eq_sum_lt π f (dyadicBlock N m) (hW_pos m hm.2)
    change ∑ k ∈ dyadicBlock N m, π k * (f k - dyadicBlockMean a b β ℓ f m) ^ 2 =
      (dyadicBlockWeight a b β ℓ m)⁻¹ *
        ∑ u ∈ dyadicBlock N m, ∑ w ∈ (dyadicBlock N m).filter (fun w ↦ u < w),
          π u * π w * (f w - f u) ^ 2 at hsub_eq
    rw [hsub_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hwB : w ∈ dyadicBlock N m := (Finset.mem_filter.mp hw).1
    have hw_le : (w.val + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      have := (dyadicBlock_elem_bounds hN hm.1 hm.2 hwB).2
      simpa [pow_succ, mul_comm] using this
    have hr := hratio_block m hm.1 hm.2 u hu
    have hcoeff : (dyadicBlockWeight a b β ℓ m)⁻¹ * π u ≤ 8 * (8 : ℝ) ^ γ / (w.val + 1 : ℝ) := by
      calc (dyadicBlockWeight a b β ℓ m)⁻¹ * π u
          = π u / dyadicBlockWeight a b β ℓ m := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ 2 * (8 : ℝ) ^ γ / (2 : ℝ) ^ m := hr
        _ = 4 * (8 : ℝ) ^ γ / (2 * (2 : ℝ) ^ m) := by
            field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]; ring
        _ ≤ 4 * (8 : ℝ) ^ γ / (w.val + 1 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hw_le
        _ ≤ 8 * (8 : ℝ) ^ γ / (w.val + 1 : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) < (8 : ℝ) ^ γ by positivity])
              (by positivity)
    calc (dyadicBlockWeight a b β ℓ m)⁻¹ * (π u * π w * (f w - f u) ^ 2)
        = ((dyadicBlockWeight a b β ℓ m)⁻¹ * π u) * (π w * (f w - f u) ^ 2) := by ring
      _ ≤ (8 * (8 : ℝ) ^ γ / (w.val + 1 : ℝ)) * (π w * (f w - f u) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (gibbsProb_nonneg ε β w) (sq_nonneg _))
      _ = 8 * (8 : ℝ) ^ γ * edgeVal u w := by dsimp only [edgeVal]; ring
  have hbetween : ∀ m ∈ Finset.Icc 1 M,
      dyadicBlockWeight a b β ℓ m *
          (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f (m - 1)) ^ 2 ≤
        8 * (8 : ℝ) ^ γ *
          ∑ u ∈ dyadicBlock N (m - 1), ∑ w ∈ dyadicBlock N m, edgeVal u w := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hcs := between_blocks_sq_le π f (fun k ↦ gibbsProb_nonneg ε β k)
      (dyadicBlock N (m - 1)) (dyadicBlock N m) (hW_pos (m - 1) (by omega)) (hW_pos m hm.2)
    change dyadicBlockWeight a b β ℓ m *
        (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f (m - 1)) ^ 2 ≤
      (dyadicBlockWeight a b β ℓ (m - 1))⁻¹ *
        ∑ u ∈ dyadicBlock N (m - 1), ∑ w ∈ dyadicBlock N m, π u * π w * (f w - f u) ^ 2 at hcs
    refine le_trans hcs ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw_le : (w.val + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      have := (dyadicBlock_elem_bounds hN hm.1 hm.2 hw).2
      simpa [pow_succ, mul_comm] using this
    have hcoeff : (dyadicBlockWeight a b β ℓ (m - 1))⁻¹ * π u ≤
        8 * (8 : ℝ) ^ γ / (w.val + 1 : ℝ) := by
      by_cases hm1 : m = 1
      · subst hm1
        have hW0 : dyadicBlockWeight a b β ℓ 0 = π u := by
          unfold dyadicBlockWeight
          rw [dyadicBlock_zero hN] at hu ⊢
          rw [Finset.mem_singleton] at hu
          rw [Finset.sum_singleton, hu]
        have h1 : (dyadicBlockWeight a b β ℓ 0)⁻¹ * π u = 1 := by
          rw [hW0, inv_mul_cancel₀ (gibbsProb_pos ε β u).ne']
        rw [show 1 - 1 = 0 by omega, h1]
        have h8ge : (1 : ℝ) ≤ (8 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ.le
        have hw4 : (w.val + 1 : ℝ) ≤ 4 := by norm_num at hw_le; linarith
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (w.val + 1 : ℝ))]
        linarith
      · have hr := hratio_block (m - 1) (by omega) (by omega) u hu
        have h2m1 : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m / 2 := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        calc (dyadicBlockWeight a b β ℓ (m - 1))⁻¹ * π u
            = π u / dyadicBlockWeight a b β ℓ (m - 1) := by rw [div_eq_mul_inv, mul_comm]
          _ ≤ 2 * (8 : ℝ) ^ γ / (2 : ℝ) ^ (m - 1) := hr
          _ = 8 * (8 : ℝ) ^ γ / (2 * (2 : ℝ) ^ m) := by
              rw [h2m1]; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]; ring
          _ ≤ 8 * (8 : ℝ) ^ γ / (w.val + 1 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hw_le
    calc (dyadicBlockWeight a b β ℓ (m - 1))⁻¹ * (π u * π w * (f w - f u) ^ 2)
        = ((dyadicBlockWeight a b β ℓ (m - 1))⁻¹ * π u) * (π w * (f w - f u) ^ 2) := by ring
      _ ≤ (8 * (8 : ℝ) ^ γ / (w.val + 1 : ℝ)) * (π w * (f w - f u) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (gibbsProb_nonneg ε β w) (sq_nonneg _))
      _ = 8 * (8 : ℝ) ^ γ * edgeVal u w := by dsimp only [edgeVal]; ring
  have hedge_sum :
      (∑ m ∈ Finset.Icc 1 M, ∑ u ∈ dyadicBlock N m,
          ∑ w ∈ (dyadicBlock N m).filter (fun w ↦ u < w), edgeVal u w) +
        (∑ m ∈ Finset.Icc 1 M, ∑ u ∈ dyadicBlock N (m - 1),
          ∑ w ∈ dyadicBlock N m, edgeVal u w) ≤
        ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), edgeVal u w := by
    let allPairs : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
    let pWithin : Finset (Fin N × Fin N) :=
      allPairs.filter fun p ↦ 1 ≤ dyadicBlockIdx N p.1 ∧ dyadicBlockIdx N p.1 = dyadicBlockIdx N p.2
    let pBetween : Finset (Fin N × Fin N) :=
      allPairs.filter fun p ↦ dyadicBlockIdx N p.2 = dyadicBlockIdx N p.1 + 1
    have hdisj : Disjoint pWithin pBetween := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hsub : pWithin ∪ pBetween ⊆ allPairs :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_all : ∑ p ∈ allPairs, edgeVal p.1 p.2 =
        ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), edgeVal u w := by
      rw [show allPairs = (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2) by
        ext ⟨u, w⟩; simp [allPairs]]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_filter]
    have hsum_within : ∑ m ∈ Finset.Icc 1 M, ∑ u ∈ dyadicBlock N m,
          ∑ w ∈ (dyadicBlock N m).filter (fun w ↦ u < w), edgeVal u w =
        ∑ p ∈ pWithin, edgeVal p.1 p.2 := by
      have hfib : ∑ p ∈ pWithin, edgeVal p.1 p.2 =
          ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ pWithin.filter (fun p ↦ dyadicBlockIdx N p.1 = m),
            edgeVal p.1 p.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin N × Fin N ↦ dyadicBlockIdx N p.1)]
        intro p hp
        simp only [pWithin, Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.1, dyadicBlockIdx_le_log hN p.1⟩
      rw [hfib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hset : pWithin.filter (fun p ↦ dyadicBlockIdx N p.1 = m) =
          (dyadicBlock N m ×ˢ dyadicBlock N m).filter (fun p ↦ p.1 < p.2) := by
        ext ⟨u, w⟩
        simp only [pWithin, allPairs, dyadicBlock, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_product, true_and]
        constructor
        · rintro ⟨⟨hlt, _, heq⟩, hm1⟩; exact ⟨⟨hm1, heq.symm.trans hm1⟩, hlt⟩
        · rintro ⟨⟨hu, hw⟩, hlt⟩; exact ⟨⟨hlt, by omega, hu.trans hw.symm⟩, hu⟩
      rw [hset, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_filter]
    have hsum_between : ∑ m ∈ Finset.Icc 1 M, ∑ u ∈ dyadicBlock N (m - 1),
          ∑ w ∈ dyadicBlock N m, edgeVal u w =
        ∑ p ∈ pBetween, edgeVal p.1 p.2 := by
      have hfib : ∑ p ∈ pBetween, edgeVal p.1 p.2 =
          ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ pBetween.filter (fun p ↦ dyadicBlockIdx N p.2 = m),
            edgeVal p.1 p.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin N × Fin N ↦ dyadicBlockIdx N p.2)]
        intro p hp
        simp only [pBetween, Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨by omega, dyadicBlockIdx_le_log hN p.2⟩
      rw [hfib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hset : pBetween.filter (fun p ↦ dyadicBlockIdx N p.2 = m) =
          dyadicBlock N (m - 1) ×ˢ dyadicBlock N m := by
        ext ⟨u, w⟩
        simp only [pBetween, allPairs, dyadicBlock, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_product, true_and]
        constructor
        · rintro ⟨⟨_, hstep⟩, hw⟩; exact ⟨by omega, hw⟩
        · rintro ⟨hu, hw⟩
          have hlt : u < w := dyadicBlock_lt_of_lt hN (m₁ := m - 1) (m₂ := m) (by omega) hm.2
            (by simpa [dyadicBlock] using hu) (by simpa [dyadicBlock] using hw)
          exact ⟨⟨hlt, by omega⟩, hw⟩
      rw [hset, Finset.sum_product]
    rw [hsum_within, hsum_between, ← Finset.sum_union hdisj, ← hsum_all]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
      mul_nonneg (div_nonneg (gibbsProb_nonneg ε β p.2) (by positivity)) (sq_nonneg _)
  have hcomb :
      dyadicWithinVar a b β ℓ f + dyadicBetweenEnergy a b β ℓ f ≤
        8 * (8 : ℝ) ^ γ *
          ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), edgeVal u w := by
    unfold dyadicWithinVar dyadicBetweenEnergy
    calc _ ≤ (∑ m ∈ Finset.Icc 1 M, 8 * (8 : ℝ) ^ γ *
              ∑ u ∈ dyadicBlock N m, ∑ w ∈ (dyadicBlock N m).filter (fun w ↦ u < w),
                edgeVal u w) +
            (∑ m ∈ Finset.Icc 1 M, 8 * (8 : ℝ) ^ γ *
              ∑ u ∈ dyadicBlock N (m - 1), ∑ w ∈ dyadicBlock N m, edgeVal u w) :=
            add_le_add (Finset.sum_le_sum hwithin) (Finset.sum_le_sum hbetween)
      _ = 8 * (8 : ℝ) ^ γ *
            ((∑ m ∈ Finset.Icc 1 M, ∑ u ∈ dyadicBlock N m,
                ∑ w ∈ (dyadicBlock N m).filter (fun w ↦ u < w), edgeVal u w) +
              (∑ m ∈ Finset.Icc 1 M, ∑ u ∈ dyadicBlock N (m - 1),
                ∑ w ∈ dyadicBlock N m, edgeVal u w)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ 8 * (8 : ℝ) ^ γ *
            ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), edgeVal u w :=
            mul_le_mul_of_nonneg_left hedge_sum (by positivity)
  have hdir := dirichletForm_sortedLog_ge hN ha hab hβ hv ℓ f
  have hdir' : ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), edgeVal u w ≤
      (2 / v) * dirichletForm (glauberRate ε β v) ε β f := by
    rw [show (2 / v) * dirichletForm (glauberRate ε β v) ε β f =
      (v / 2)⁻¹ * dirichletForm (glauberRate ε β v) ε β f by field_simp [hv.ne']]
    calc _ = (v / 2)⁻¹ * ((v / 2) * ∑ u : Fin N,
              ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w), edgeVal u w) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (v / 2 : ℝ) ≠ 0), one_mul]
      _ ≤ (v / 2)⁻¹ * dirichletForm (glauberRate ε β v) ε β f :=
            mul_le_mul_of_nonneg_left hdir (by positivity)
  calc _ ≤ 8 * (8 : ℝ) ^ γ * ((2 / v) * dirichletForm (glauberRate ε β v) ε β f) :=
          le_trans hcomb (mul_le_mul_of_nonneg_left hdir' (by positivity))
    _ = (16 * (8 : ℝ) ^ γ / v) * dirichletForm (glauberRate ε β v) ε β f := by ring

/-- Variance decomposition via dyadic blocks anchored at the ground state `0`:
`Var_π(f) ≤ dyadicWithinVar + ∑_{m=1}^M W_m (f̄_m - f̄_0)²`. -/
theorem gibbsVar_le_dyadic_decomp {N : ℕ} (hN : 2 ≤ N) (a b β : ℝ) (ℓ : Fin N) (f : Fin N → ℝ) :
    gibbsVar (sortedLogEnergies a b ℓ) β f ≤
      dyadicWithinVar a b β ℓ f +
        ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
          dyadicBlockWeight a b β ℓ m *
            (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 := by
  let ε := sortedLogEnergies a b ℓ
  let π := gibbsProb ε β
  let M := Nat.log 2 N
  have : Nonempty (Fin N) := ⟨ℓ⟩
  have hM : 1 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have hfm0 : dyadicBlockMean a b β ℓ f 0 = f ⟨0, by omega⟩ := by
    unfold dyadicBlockMean dyadicBlockWeight
    rw [dyadicBlock_zero hN, Finset.sum_singleton, Finset.sum_singleton,
      ← mul_assoc, inv_mul_cancel₀ (gibbsProb_pos ε β _).ne', one_mul]
  have hvar := gibbsVar_le_sum_sq_sub_const ε β f (f ⟨0, by omega⟩)
  have hpart : ∑ k : Fin N, π k * (f k - f ⟨0, by omega⟩) ^ 2 =
      ∑ m ∈ Finset.range (M + 1), ∑ k ∈ dyadicBlock N m, π k * (f k - f ⟨0, by omega⟩) ^ 2 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
      (t := Finset.range (M + 1)) (g := dyadicBlockIdx N)
      (f := fun k : Fin N ↦ π k * (f k - f ⟨0, by omega⟩) ^ 2)
      (fun k _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (dyadicBlockIdx_le_log hN k)))
    simpa [dyadicBlock] using hfib.symm
  have hsplit : ∑ m ∈ Finset.range (M + 1),
        ∑ k ∈ dyadicBlock N m, π k * (f k - f ⟨0, by omega⟩) ^ 2 =
      ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ dyadicBlock N m, π k * (f k - f ⟨0, by omega⟩) ^ 2 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 1)]
    have h0 : ∑ k ∈ dyadicBlock N 0, π k * (f k - f ⟨0, by omega⟩) ^ 2 = 0 := by
      rw [dyadicBlock_zero hN, Finset.sum_singleton]; simp
    have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [h0, zero_add, hIco]
  have hdecomp : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ dyadicBlock N m, π k * (f k - f ⟨0, by omega⟩) ^ 2 =
      dyadicWithinVar a b β ℓ f +
        ∑ m ∈ Finset.Icc 1 M,
          dyadicBlockWeight a b β ℓ m *
            (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 := by
    unfold dyadicWithinVar
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hcard := (dyadicBlock_card_bounds hN hm.1 hm.2).1
    have hne : (dyadicBlock N m).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos (m - 1)) hcard)
    have hWm : 0 < ∑ k ∈ dyadicBlock N m, π k := Finset.sum_pos (fun k _ ↦ gibbsProb_pos ε β k) hne
    rw [hfm0]
    exact subset_sq_sub_eq_var_add_mean_sq π f (dyadicBlock N m) hWm (f ⟨0, by omega⟩)
  linarith

end DyadicBlocks

section DiscreteHardy

/-- Telescoping identity: `g m - g 0 = ∑_{j=1}^m (g j - g (j - 1))`. -/
theorem telescope_Icc (g : ℕ → ℝ) (m : ℕ) :
    g m - g 0 = ∑ j ∈ Finset.Icc 1 m, (g j - g (j - 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ← ih]
    simp

/-- Geometric series bound for `0 < q < 1`: `∑_{j=1}^m q^{-j} ≤ q^{-m} / (1 - q)`. -/
private lemma sum_Icc_neg_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (q ^ j)⁻¹ ≤ (q ^ m)⁻¹ / (1 - q) := by
  have hrew : ∑ j ∈ Finset.Icc 1 m, (q ^ j)⁻¹ = (q ^ m)⁻¹ * ∑ t ∈ Finset.range m, q ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨m - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hpow : q ^ m = q ^ j * q ^ (m - j) := by
        rw [← pow_add, show j + (m - j) = m by omega]
      rw [hpow, mul_inv]
      have hne : q ^ (m - j) ≠ 0 := (pow_pos hq0 _).ne'
      field_simp [hne]
  rw [hrew, geom_sum_eq hq1.ne]
  have hq_le : (q ^ m - 1) / (q - 1) ≤ (1 - q)⁻¹ := by
    have h1 : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [h1, div_eq_mul_inv]
    have hpow_nn : 0 ≤ q ^ m := pow_nonneg hq0.le m
    have : 1 - q ^ m ≤ 1 := by linarith
    simpa [one_mul] using mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (by linarith : 0 ≤ 1 - q))
  calc (q ^ m)⁻¹ * ((q ^ m - 1) / (q - 1))
      ≤ (q ^ m)⁻¹ * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hq_le (by positivity)
    _ = (q ^ m)⁻¹ / (1 - q) := (div_eq_mul_inv _ _).symm

/-- Tail geometric series bound for `0 < q < 1`: `∑_{m=j}^M q^m ≤ q^j / (1 - q)`. -/
private lemma sum_Icc_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {j M : ℕ} (hjM : j ≤ M) :
    ∑ m ∈ Finset.Icc j M, q ^ m ≤ q ^ j / (1 - q) := by
  have hrew : ∑ m ∈ Finset.Icc j M, q ^ m = q ^ j * ∑ t ∈ Finset.range (M - j + 1), q ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨j + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [← pow_add, show j + (m - j) = m by omega]
  rw [hrew, geom_sum_eq hq1.ne]
  have hq_le : (q ^ (M - j + 1) - 1) / (q - 1) ≤ (1 - q)⁻¹ := by
    have h1 : (q ^ (M - j + 1) - 1) / (q - 1) = (1 - q ^ (M - j + 1)) / (1 - q) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [h1, div_eq_mul_inv]
    have : 1 - q ^ (M - j + 1) ≤ 1 := by linarith [pow_nonneg hq0.le (M - j + 1)]
    simpa [one_mul] using mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (by linarith : 0 ≤ 1 - q))
  calc q ^ j * ((q ^ (M - j + 1) - 1) / (q - 1))
      ≤ q ^ j * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hq_le (pow_nonneg hq0.le j)
    _ = q ^ j / (1 - q) := (div_eq_mul_inv _ _).symm

/-- 1D discrete Hardy inequality for decaying geometric weights (`0 < r < 1`):
`∑_{m=1}^M r^m (∑_{j=1}^m d_j)² ≤ (1 - √r)^{-2} ∑_{j=1}^M r^j d_j²`. -/
theorem hardy_decaying {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (M : ℕ) (d : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, r ^ m * (∑ j ∈ Finset.Icc 1 m, d j) ^ 2 ≤
      (1 - Real.sqrt r)⁻¹ ^ 2 * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2 := by
  set q : ℝ := Real.sqrt r
  have hq0 : 0 < q := Real.sqrt_pos.mpr hr0
  have hq1 : q < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0.le
  have hrm : ∀ k : ℕ, r ^ k = q ^ k * q ^ k := fun k ↦ by
    rw [← hq2, ← mul_pow, sq]
  have hstep : ∀ m ∈ Finset.Icc 1 M,
      r ^ m * (∑ j ∈ Finset.Icc 1 m, d j) ^ 2 ≤
        (1 - q)⁻¹ * (q ^ m * ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2) := by
    intro m _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 m)
      (fun j ↦ (Real.sqrt (q ^ j))⁻¹) (fun j ↦ Real.sqrt (q ^ j) * d j)
    have hlhs : ∑ j ∈ Finset.Icc 1 m, (Real.sqrt (q ^ j))⁻¹ * (Real.sqrt (q ^ j) * d j) =
        ∑ j ∈ Finset.Icc 1 m, d j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : Real.sqrt (q ^ j) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hq0 j)).ne'
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hrhs1 : ∑ j ∈ Finset.Icc 1 m, ((Real.sqrt (q ^ j))⁻¹) ^ 2 =
        ∑ j ∈ Finset.Icc 1 m, (q ^ j)⁻¹ := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, Real.sq_sqrt (pow_nonneg hq0.le j)]
    have hrhs2 : ∑ j ∈ Finset.Icc 1 m, (Real.sqrt (q ^ j) * d j) ^ 2 =
        ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (pow_nonneg hq0.le j)]
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hgeom := sum_Icc_neg_pow_le hq0 hq1 m
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hq0.le j) (sq_nonneg _)
    calc r ^ m * (∑ j ∈ Finset.Icc 1 m, d j) ^ 2
        ≤ r ^ m * ((∑ j ∈ Finset.Icc 1 m, (q ^ j)⁻¹) *
            ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (pow_nonneg hr0.le m)
      _ ≤ r ^ m * (((q ^ m)⁻¹ / (1 - q)) * ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hsum_nn) (pow_nonneg hr0.le m)
      _ = (1 - q)⁻¹ * (q ^ m * ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2) := by
          rw [hrm m, div_eq_mul_inv]
          have hne : q ^ m ≠ 0 := (pow_pos hq0 m).ne'
          field_simp [hne]
  have hswap : ∑ m ∈ Finset.Icc 1 M, q ^ m * ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2 =
      ∑ j ∈ Finset.Icc 1 M, q ^ j * (d j) ^ 2 * ∑ m ∈ Finset.Icc j M, q ^ m := by
    calc ∑ m ∈ Finset.Icc 1 M, q ^ m * ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2
        = ∑ m ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M,
            if j ≤ m then q ^ m * (q ^ j * (d j) ^ 2) else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; rw [Finset.mem_Icc] at hm; omega
      _ = ∑ j ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
            if j ≤ m then q ^ m * (q ^ j * (d j) ^ 2) else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 M, q ^ j * (d j) ^ 2 * ∑ m ∈ Finset.Icc j M, q ^ m := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr ?_ (fun _ _ ↦ by ring)
          ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; rw [Finset.mem_Icc] at hj; omega
  have h1q_pos : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ∑ m ∈ Finset.Icc 1 M, r ^ m * (∑ j ∈ Finset.Icc 1 m, d j) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, (1 - q)⁻¹ * (q ^ m * ∑ j ∈ Finset.Icc 1 m, q ^ j * (d j) ^ 2) :=
        Finset.sum_le_sum hstep
    _ = (1 - q)⁻¹ * ∑ j ∈ Finset.Icc 1 M, q ^ j * (d j) ^ 2 * ∑ m ∈ Finset.Icc j M, q ^ m := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ (1 - q)⁻¹ * ∑ j ∈ Finset.Icc 1 M, q ^ j * (d j) ^ 2 * (q ^ j / (1 - q)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) h1q_pos
        rw [Finset.mem_Icc] at hj
        exact mul_le_mul_of_nonneg_left (sum_Icc_pow_le hq0 hq1 hj.2)
          (mul_nonneg (pow_nonneg hq0.le j) (sq_nonneg _))
    _ = (1 - q)⁻¹ ^ 2 * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hrm j, div_eq_mul_inv]; ring

/-- 1D discrete Hardy inequality for growing geometric weights (`r > 1`):
`∑_{m=1}^M r^m (∑_{j=1}^m d_j)² ≤ (r / (r - 1)²) r^M ∑_{j=1}^M r^j d_j²`. -/
theorem hardy_growing {r : ℝ} (hr1 : 1 < r) (M : ℕ) (d : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, r ^ m * (∑ j ∈ Finset.Icc 1 m, d j) ^ 2 ≤
      (r / (r - 1) ^ 2) * r ^ M * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hinv_sum : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (r ^ j)⁻¹ ≤ (r - 1)⁻¹ := by
    intro m
    have hrew : ∑ j ∈ Finset.Icc 1 m, (r ^ j)⁻¹ = r⁻¹ * ∑ t ∈ Finset.range m, (r⁻¹) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro t ht; rw [Finset.mem_range] at ht
        exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [← inv_pow, ← pow_succ', show j - 1 + 1 = j by omega, inv_pow]
    rw [hrew, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hr1))]
    have h1 : ((r⁻¹) ^ m - 1) / (r⁻¹ - 1) = (1 - (r⁻¹) ^ m) / (1 - r⁻¹) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [h1]
    have hden : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)
    have hle : (1 - (r⁻¹) ^ m) / (1 - r⁻¹) ≤ (1 - r⁻¹)⁻¹ := by
      rw [div_eq_mul_inv]
      have : 1 - (r⁻¹) ^ m ≤ 1 := by linarith [pow_nonneg (inv_nonneg.mpr hr0.le) m]
      simpa [one_mul] using mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hden.le)
    calc r⁻¹ * ((1 - (r⁻¹) ^ m) / (1 - r⁻¹))
        ≤ r⁻¹ * (1 - r⁻¹)⁻¹ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr0.le)
      _ = (r - 1)⁻¹ := by
          have hrne : r ≠ 0 := hr0.ne'
          have hsub : r - 1 ≠ 0 := by linarith
          field_simp [hrne, hsub]
  have hsq_le : ∀ m ∈ Finset.Icc 1 M,
      (∑ j ∈ Finset.Icc 1 m, d j) ^ 2 ≤
        (r - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 m)
      (fun j ↦ (Real.sqrt (r ^ j))⁻¹) (fun j ↦ Real.sqrt (r ^ j) * d j)
    have hlhs : ∑ j ∈ Finset.Icc 1 m, (Real.sqrt (r ^ j))⁻¹ * (Real.sqrt (r ^ j) * d j) =
        ∑ j ∈ Finset.Icc 1 m, d j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : Real.sqrt (r ^ j) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hr0 j)).ne'
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hrhs1 : ∑ j ∈ Finset.Icc 1 m, ((Real.sqrt (r ^ j))⁻¹) ^ 2 =
        ∑ j ∈ Finset.Icc 1 m, (r ^ j)⁻¹ := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, Real.sq_sqrt (pow_nonneg hr0.le j)]
    have hrhs2 : ∑ j ∈ Finset.Icc 1 m, (Real.sqrt (r ^ j) * d j) ^ 2 =
        ∑ j ∈ Finset.Icc 1 m, r ^ j * (d j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0.le j)]
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hsub_sum : ∑ j ∈ Finset.Icc 1 m, r ^ j * (d j) ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm.2)
        (fun j _ _ ↦ mul_nonneg (pow_nonneg hr0.le j) (sq_nonneg _))
    exact le_trans hcs (mul_le_mul (hinv_sum m) hsub_sum
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hr0.le j) (sq_nonneg _))
      (inv_nonneg.mpr (by linarith)))
  have hrm_sum : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ (r / (r - 1)) * r ^ M := by
    have hrew : ∑ m ∈ Finset.Icc 1 M, r ^ m = r * ∑ t ∈ Finset.range M, r ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro t ht; rw [Finset.mem_range] at ht
        exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [← pow_succ', show m - 1 + 1 = m by omega]
    rw [hrew, geom_sum_eq (ne_of_gt hr1)]
    have hle : (r ^ M - 1) / (r - 1) ≤ r ^ M / (r - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc r * ((r ^ M - 1) / (r - 1))
        ≤ r * (r ^ M / (r - 1)) := mul_le_mul_of_nonneg_left hle hr0.le
      _ = (r / (r - 1)) * r ^ M := by ring
  have htot_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hr0.le j) (sq_nonneg _)
  have hr1_ne : r - 1 ≠ 0 := by linarith
  calc ∑ m ∈ Finset.Icc 1 M, r ^ m * (∑ j ∈ Finset.Icc 1 m, d j) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, r ^ m * ((r - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2) :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hsq_le m hm) (pow_nonneg hr0.le m)
    _ = (∑ m ∈ Finset.Icc 1 M, r ^ m) * ((r - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2) := by
        rw [← Finset.sum_mul]
    _ ≤ ((r / (r - 1)) * r ^ M) * ((r - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2) :=
        mul_le_mul_of_nonneg_right hrm_sum (mul_nonneg (inv_nonneg.mpr (by linarith)) htot_nn)
    _ = (r / (r - 1) ^ 2) * r ^ M * ∑ j ∈ Finset.Icc 1 M, r ^ j * (d j) ^ 2 := by
        field_simp [hr1_ne]

/-- Convert a weighted Hardy inequality on `r^m` into one on block weights `W_m` via
`2^{-(1+γ)} Z⁻¹ r^m ≤ W_m ≤ (3/2) 4^γ Z⁻¹ r^m` (ratio `3 * 8^γ`). -/
theorem block_hardy_from_rpow {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (b : ℝ) {β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ℓ : Fin N) (f : Fin N → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hstep : ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
        ((2 : ℝ) ^ (1 - a * β)) ^ m *
          (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 ≤
        H * ∑ j ∈ Finset.Icc 1 (Nat.log 2 N),
          ((2 : ℝ) ^ (1 - a * β)) ^ j *
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2) :
    ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
        dyadicBlockWeight a b β ℓ m *
          (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 ≤
      (3 * (8 : ℝ) ^ (a * β) * H) * dyadicBetweenEnergy a b β ℓ f := by
  let ε := sortedLogEnergies a b ℓ
  let M := Nat.log 2 N
  have : Nonempty (Fin N) := ⟨ℓ⟩
  set γ : ℝ := a * β
  set r : ℝ := (2 : ℝ) ^ (1 - γ)
  set Z : ℝ := gibbsPartition ε β
  have hZpos : 0 < Z := gibbsPartition_pos ε β
  have h1 : ∑ m ∈ Finset.Icc 1 M,
      dyadicBlockWeight a b β ℓ m *
        (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 ≤
      ((3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹) *
        ∑ m ∈ Finset.Icc 1 M,
          r ^ m * (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hhi := (dyadicBlockWeight_bounds hN b ha hβ ℓ hm.1 hm.2).2
    calc dyadicBlockWeight a b β ℓ m *
          (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2
        ≤ ((3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹ * r ^ m) *
            (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 :=
          mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
      _ = (3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹ *
            (r ^ m * (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2) := by ring
  have h2 : ∑ j ∈ Finset.Icc 1 M,
      r ^ j * (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2 ≤
      ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ * dyadicBetweenEnergy a b β ℓ f := by
    unfold dyadicBetweenEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hlo := (dyadicBlockWeight_bounds hN b ha hβ ℓ hj.1 hj.2).1
    have hpos : 0 < (2 : ℝ) ^ (-(1 + γ)) * Z⁻¹ := by positivity
    have hrle : r ^ j ≤ ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ * dyadicBlockWeight a b β ℓ j := by
      calc r ^ j = ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ * ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹ * r ^ j) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ * dyadicBlockWeight a b β ℓ j :=
              mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hpos.le)
    calc r ^ j * (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2
        ≤ (((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ * dyadicBlockWeight a b β ℓ j) *
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hrle (sq_nonneg _)
      _ = ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ *
            (dyadicBlockWeight a b β ℓ j *
              (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2) := by ring
  have hratio : (3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ =
      3 * (8 : ℝ) ^ γ := by
    have h8 : (8 : ℝ) ^ γ = (4 : ℝ) ^ γ * (2 : ℝ) ^ γ := by
      rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    have hneg : (2 : ℝ) ^ (-(1 + γ)) = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ γ)⁻¹ := by
      rw [show -(1 + γ) = (-1 : ℝ) + (-γ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_neg_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h8, hneg]
    have h1' : Z⁻¹ ≠ 0 := inv_ne_zero hZpos.ne'
    have h2' : (2 : ℝ) ^ γ ≠ 0 := (by positivity : (0 : ℝ) < (2 : ℝ) ^ γ).ne'
    field_simp [h1', h2']
  calc ∑ m ∈ Finset.Icc 1 M,
        dyadicBlockWeight a b β ℓ m *
          (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2
      ≤ ((3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹) *
          (H * ∑ j ∈ Finset.Icc 1 M,
            r ^ j * (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hstep (by positivity))
    _ ≤ ((3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹) *
          (H * (((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹ * dyadicBetweenEnergy a b β ℓ f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hH) (by positivity)
    _ = ((3 / 2 : ℝ) * (4 : ℝ) ^ γ * Z⁻¹ * ((2 : ℝ) ^ (-(1 + γ)) * Z⁻¹)⁻¹) * H *
          dyadicBetweenEnergy a b β ℓ f := by ring
    _ = (3 * (8 : ℝ) ^ γ * H) * dyadicBetweenEnergy a b β ℓ f := by rw [hratio]

end DiscreteHardy

end Papers.arxiv_2106_02703
