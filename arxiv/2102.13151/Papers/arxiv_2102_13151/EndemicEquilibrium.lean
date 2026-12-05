module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13151.ApproximateClustering

import PaperLib.Analysis.ODE.Compartmental
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Lajmanovich–Yorke Bifurcation and Positive Endemic Equilibrium of NIMFA

This module formalizes the Lajmanovich–Yorke bifurcation of the $N$-Intertwined Mean-Field
Approximation (NIMFA) around $R_0 = \rho(S^{-1} B) = 1$ (Section 1) from Bastian Prasse, Karel
Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks: a geometric approach"*
(`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Perron–Frobenius interface and positivity propagation**: irreducibility of $S^{-1} B$,
   strictly positive right/left Perron eigenvectors for $R_0 = \rho(S^{-1} B)$, and strict
   positivity $v_i(t) > 0$ for $t > 0$ from any $v(0) \in [0, 1]^N \setminus \{0\}$.
2. **Lajmanovich–Yorke bifurcation (`main.tex:79-83`)**: for $R_0 \le 1$, $v = 0$ is the unique
   equilibrium in $[0, 1]^N$ and globally attractive; for $R_0 > 1$, there is a unique positive
   endemic equilibrium $v_\infty \in (0, 1)^N$, unique among nonzero equilibria in $[0, 1]^N$,
   globally attractive on $[0, 1]^N \setminus \{0\}$, with $v_\infty = (1 - \delta_0 / d) u$ when
   $B$ is row-regular with homogeneous $\delta_0$.

## Main declarations

* `Papers.«arxiv-2102.13151».isIrreducible_inv_curingMatrix_mul`,
  `Papers.«arxiv-2102.13151».exists_right_perron_eigenvector_nimfa`,
  `Papers.«arxiv-2102.13151».exists_left_perron_weights_nimfa`,
  `Papers.«arxiv-2102.13151».nimfa_trajectory_pos_of_ne_zero`
* `Papers.«arxiv-2102.13151».nimfa_eq_zero_and_tendsto_zero_of_R0_le_one`,
  `Papers.«arxiv-2102.13151».existsUnique_endemicEquilibrium_and_tendsto_of_R0_gt_one`,
  `Papers.«arxiv-2102.13151».endemicEquilibrium`,
  `Papers.«arxiv-2102.13151».endemicEquilibrium_of_isRegularMatrix`

## Source correspondence

* Section 1 (`main.tex:79-83`): `isIrreducible_inv_curingMatrix_mul`,
  `exists_right_perron_eigenvector_nimfa`, `exists_left_perron_weights_nimfa`,
  `nimfa_trajectory_pos_of_ne_zero`, `nimfa_eq_zero_and_tendsto_zero_of_R0_le_one`,
  `existsUnique_endemicEquilibrium_and_tendsto_of_R0_gt_one`, `endemicEquilibrium`,
  `endemicEquilibrium_mem_Ioo`, `nimfaField_endemicEquilibrium`,
  `endemicEquilibrium_eq_of_isEquilibrium`, `tendsto_nimfa_endemicEquilibrium`,
  `endemicEquilibrium_of_isRegularMatrix`

## Formalization notes

None in the results of this module.
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix Filter
open scoped RealInnerProductSpace Topology NNReal

/-! ### Perron–Frobenius interface for $S^{-1} B$ and $R_0 = \rho(S^{-1} B)$ -/

/-- Entrywise formula $(S^{-1} B)_{ij} = \delta_i^{-1} B_{ij}$ when all $\delta_i \ne 0$. -/
theorem inv_curingMatrix_mul_apply {N : ℕ} {δ : Fin N → ℝ} (hδ : ∀ i, δ i ≠ 0)
    (B : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    ((curingMatrix δ)⁻¹ * B) i j = (δ i)⁻¹ * B i j := by
  rw [inv_curingMatrix hδ, Matrix.diagonal_mul]

/-- If $\delta_i > 0$ and $B$ is irreducible, then $S^{-1} B$ is irreducible. -/
theorem isIrreducible_inv_curingMatrix_mul {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) :
    ((curingMatrix δ)⁻¹ * B).IsIrreducible := by
  have hδ_ne : ∀ i, δ i ≠ 0 := fun i ↦ (hδ i).ne'
  have hnn : ∀ i j, 0 ≤ ((curingMatrix δ)⁻¹ * B) i j := fun i j ↦ by
    rw [inv_curingMatrix_mul_apply hδ_ne]
    exact mul_nonneg (inv_nonneg.mpr (hδ i).le) (hB.nonneg i j)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  have : Nonempty (Fin N) := ⟨i⟩
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun l ↦ (δ l)⁻¹)
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun l _ ↦ inv_pos.mpr (hδ l)
  have hc_le : ∀ l : Fin N, c ≤ (δ l)⁻¹ := fun l ↦ Finset.inf'_le _ (Finset.mem_univ l)
  have hpow : ∀ k : ℕ, ∀ a b : Fin N,
      c ^ k * (B ^ k) a b ≤ (((curingMatrix δ)⁻¹ * B) ^ k) a b := fun k ↦ by
    induction k with
    | zero => intro a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      intro a b
      rw [pow_succ B k, pow_succ ((curingMatrix δ)⁻¹ * B) k, Matrix.mul_apply, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have h2 : c * B l b ≤ ((curingMatrix δ)⁻¹ * B) l b := by
        rw [inv_curingMatrix_mul_apply hδ_ne]
        exact mul_le_mul_of_nonneg_right (hc_le l) (hB.nonneg l b)
      calc c ^ (k + 1) * ((B ^ k) a l * B l b)
        _ = (c ^ k * (B ^ k) a l) * (c * B l b) := by ring
        _ ≤ (((curingMatrix δ)⁻¹ * B) ^ k) a l * ((curingMatrix δ)⁻¹ * B) l b :=
            mul_le_mul (ih a l) h2 (mul_nonneg hc_pos.le (hB.nonneg l b))
              (pow_apply_nonneg hnn k a l)
  obtain ⟨k, hk_pos, hBk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hB.nonneg).mp hB i j
  exact ⟨k, hk_pos, lt_of_lt_of_le (mul_pos (pow_pos hc_pos k) hBk) (hpow k i j)⟩

/-- For $N > 0$, $\delta_i > 0$, and irreducible $B$, $R_0 = \rho(S^{-1} B) > 0$ and there exists
a strictly positive right Perron eigenvector $x$ satisfying $B x = R_0 S x$. -/
theorem exists_right_perron_eigenvector_nimfa {N : ℕ} (hN : 0 < N) {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) :
    0 < nimfaBasicReproductionNumber δ B ∧
      ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧
        B *ᵥ x = nimfaBasicReproductionNumber δ B • (fun i ↦ δ i * x i) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hδ_ne : ∀ i, δ i ≠ 0 := fun i ↦ (hδ i).ne'
  have hM := isIrreducible_inv_curingMatrix_mul hδ hB
  obtain ⟨r, hr, x, hx, hMx⟩ := hM.exists_mulVec_eq_smul
  have hR0 : nimfaBasicReproductionNumber δ B = r := by
    rw [nimfaBasicReproductionNumber_def, ← Matrix.perronRoot_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hM hr.le hx hMx
  refine ⟨hR0 ▸ hr, x, hx, ?_⟩
  rw [hR0]; ext i
  have hi := congrFun hMx i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    inv_curingMatrix_mul_apply hδ_ne, mul_assoc, ← Finset.mul_sum] at hi
  have hmul := congrArg (fun t ↦ δ i * t) hi
  simp only [← mul_assoc, mul_inv_cancel₀ (hδ_ne i), one_mul] at hmul
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [hmul]; ring

/-- For $N > 0$, $\delta_i > 0$, and irreducible $B$, there exists a strictly positive weight
vector $w$ satisfying $B^T w = R_0 S w$. -/
theorem exists_left_perron_weights_nimfa {N : ℕ} (hN : 0 < N) {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) :
    ∃ w : Fin N → ℝ, (∀ i, 0 < w i) ∧
      Bᵀ *ᵥ w = nimfaBasicReproductionNumber δ B • (fun i ↦ δ i * w i) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hδ_ne : ∀ i, δ i ≠ 0 := fun i ↦ (hδ i).ne'
  obtain ⟨_, x, hx, hBx⟩ := exists_right_perron_eigenvector_nimfa hN hδ hB
  obtain ⟨rL, _, l, hl, hMTl⟩ :=
    (isIrreducible_inv_curingMatrix_mul hδ hB).transpose.exists_mulVec_eq_smul
  let w : Fin N → ℝ := fun i ↦ l i / δ i
  have hw_pos : ∀ i, 0 < w i := fun i ↦ div_pos (hl i) (hδ i)
  have hBTw : Bᵀ *ᵥ w = rL • (fun i ↦ δ i * w i) := by
    ext j
    have hj := congrFun hMTl j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      inv_curingMatrix_mul_apply hδ_ne, Pi.smul_apply, smul_eq_mul] at hj ⊢
    have hlhs : ∑ i : Fin N, B i j * w i = ∑ i : Fin N, (δ i)⁻¹ * B i j * l i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; ring
    rw [hlhs, hj]; dsimp only [w]; field_simp [hδ_ne j]
  have hpair : rL * (∑ i : Fin N, w i * δ i * x i) =
      nimfaBasicReproductionNumber δ B * (∑ i : Fin N, w i * δ i * x i) := by
    calc rL * (∑ i : Fin N, w i * δ i * x i)
      _ = ∑ j : Fin N, (Bᵀ *ᵥ w) j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h := congrFun hBTw j; simp only [Pi.smul_apply, smul_eq_mul] at h; rw [h]; ring
      _ = ∑ i : Fin N, w i * (B *ᵥ x) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = nimfaBasicReproductionNumber δ B * (∑ i : Fin N, w i * δ i * x i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h := congrFun hBx i; simp only [Pi.smul_apply, smul_eq_mul] at h; rw [h]; ring
  have hsum_pos : 0 < ∑ i : Fin N, w i * δ i * x i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (mul_pos (hw_pos i) (hδ i)) (hx i)) Finset.univ_nonempty
  exact ⟨w, hw_pos, (mul_right_cancel₀ hsum_pos.ne' hpair) ▸ hBTw⟩

/-- If $R_0 = \rho(S^{-1} B) > 1$, then $N > 0$. -/
theorem pos_of_one_lt_nimfaBasicReproductionNumber {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    0 < N := by
  by_contra hN
  have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
  subst hN0
  have hzero : nimfaBasicReproductionNumber δ B = 0 := by
    rw [nimfaBasicReproductionNumber_def, spectralRadius_eq_of_unital]
    have hsp : spectrum ℂ (((curingMatrix δ)⁻¹ * B).map Complex.ofReal) = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hz ↦
        hz ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    rw [hsp]; simp
  linarith

/-! ### Positivity propagation and coordinatewise bounds along NIMFA trajectories -/

private theorem hasDerivAt_coord {N : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin N)}
    {v' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hv : HasDerivAt v v' t) (i : Fin N) :
    HasDerivAt (fun s ↦ v s i) (v' i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ v) (EuclideanSpace.proj i v') t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hv

private theorem mem_Icc_of_isNimfaSolutionOn_Ici {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (hv : IsNimfaSolutionOn δ B v (Ici a)) (hva : ∀ i, v a i ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Ici a, ∀ i, v t i ∈ Icc (0 : ℝ) 1 := fun t ht i ↦
  mem_Icc_of_isNimfaSolution_Ioo hδ hB (hv.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ hv.hasDerivAt_Ioi hs.1) hva t ⟨ht, le_rfl⟩ i

private theorem nimfa_coord_exp_monotoneOn {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (hv : IsNimfaSolutionOn δ B v (Ici a)) (hva : ∀ i, v a i ∈ Icc (0 : ℝ) 1) (i : Fin N) :
    MonotoneOn (fun t ↦ Real.exp (δ i * t) * v t i) (Ici a) := by
  have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ hB hv hva
  have hcont : ContinuousOn (fun t ↦ Real.exp (δ i * t) * v t i) (Ici a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hv.continuousOn)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) hcont
    (f' := fun t ↦ Real.exp (δ i * t) * (1 - v t i) * ∑ j : Fin N, B i j * v t j) ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (δ i * s)) (Real.exp (δ i * t) * δ i) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (δ i)).exp
    refine (hexp.mul (hasDerivAt_coord (hv.hasDerivAt_Ioi ht) i)).hasDerivWithinAt.congr_deriv ?_
    rw [nimfaField_apply]; ring
  · intro t ht; rw [interior_Ici] at ht
    have hsum : 0 ≤ ∑ j : Fin N, B i j * v t j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hv_mem t ht.le j).1
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [(hv_mem t ht.le i).2])) hsum

private theorem nimfa_coord_pos_of_pos {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j) {v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0)) (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) {i : Fin N} (hpos : 0 < v t₀ i) :
    0 < v t i := by
  have hle := nimfa_coord_exp_monotoneOn hδ hB hv hv0 i ht₀ (ht₀.trans ht) ht
  exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) hle)
    (Real.exp_pos _).le

private theorem nimfa_coord_pos_of_edge {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j) {v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0)) (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ < t₁) {i j : Fin N} (hBij : 0 < B i j)
    (hj : 0 < v t₀ j) : 0 < v t₁ i := by
  have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ hB hv hv0
  refine lt_of_le_of_ne (hv_mem t₁ (ht₀.trans ht.le) i).1 ?_
  intro hzero
  have hv_zero_on : ∀ s ∈ Icc t₀ t₁, v s i = 0 := fun s hs ↦ by
    have hle := nimfa_coord_exp_monotoneOn hδ hB hv hv0 i (ht₀.trans hs.1) (ht₀.trans ht.le) hs.2
    dsimp only at hle; rw [← hzero, mul_zero] at hle
    have hge : 0 ≤ Real.exp (δ i * s) * v s i :=
      mul_nonneg (Real.exp_pos _).le (hv_mem s (ht₀.trans hs.1) i).1
    exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left (Real.exp_pos _).ne'
  let tmid : ℝ := (t₀ + t₁) / 2
  have htmid_oo : tmid ∈ Ioo t₀ t₁ :=
    ⟨by dsimp only [tmid]; linarith, by dsimp only [tmid]; linarith⟩
  have hvi_deriv := hasDerivAt_coord (hv.hasDerivAt_Ioi (lt_of_le_of_lt ht₀ htmid_oo.1)) i
  have hvi_zero : HasDerivAt (fun s ↦ v s i) 0 tmid :=
    (hasDerivAt_const tmid (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds htmid_oo.1 htmid_oo.2)
        fun s hs ↦ hv_zero_on s (Ioo_subset_Icc_self hs))
  have hderiv_eq : nimfaField δ B (v tmid) i = 0 := hvi_deriv.unique hvi_zero
  have hvj_mid := nimfa_coord_pos_of_pos hδ hB hv hv0 ht₀ htmid_oo.1.le hj
  have hsum_pos : 0 < ∑ k : Fin N, B i k * v tmid k :=
    lt_of_lt_of_le (mul_pos hBij hvj_mid) (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (hB i k) (hv_mem tmid (ht₀.trans htmid_oo.1.le) k).1)
      (Finset.mem_univ j))
  rw [nimfaField_apply, hv_zero_on tmid (Ioo_subset_Icc_self htmid_oo)] at hderiv_eq
  linarith

/-- Immediate strict positivity of irreducible NIMFA trajectories: if $\delta_i > 0$, $B$ is
irreducible, and $v(0) \in [0, 1]^N \setminus \{0\}$, then $v_i(t) > 0$ for all $t > 0$ and
every node $i$. -/
theorem nimfa_trajectory_pos_of_ne_zero {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) {v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0)) (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1)
    (hne : v 0 ≠ 0) {t : ℝ} (ht : 0 < t) (i : Fin N) :
    0 < v t i := by
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ (hδ k).le
  have hex : ∃ j : Fin N, 0 < v 0 j := by
    by_contra hall; push Not at hall
    exact hne (by ext j; exact le_antisymm (hall j) (hv0 j).1)
  obtain ⟨j₀, hj₀⟩ := hex
  let _ : Quiver (Fin N) := Matrix.toQuiver B
  obtain ⟨p, _⟩ := hB.connected i j₀
  have hprop : ∀ {a b : Fin N} (q : @Quiver.Path (Fin N) (Matrix.toQuiver B) a b)
      {t₀ t₁ : ℝ}, 0 ≤ t₀ → t₀ < t₁ → 0 < v t₀ b → 0 < v t₁ a := fun q ↦ by
    induction q with
    | nil => exact fun ht₀ ht hb ↦ nimfa_coord_pos_of_pos hδ_nn hB.nonneg hv hv0 ht₀ ht.le hb
    | @cons c d q' e ih =>
      intro t₀ t₁ ht₀ ht hd
      let tmid := (t₀ + t₁) / 2
      have hmid1 : t₀ < tmid := by dsimp only [tmid]; linarith
      have hmid2 : tmid < t₁ := by dsimp only [tmid]; linarith
      exact ih (ht₀.trans hmid1.le) hmid2
        (nimfa_coord_pos_of_edge hδ_nn hB.nonneg hv hv0 ht₀ hmid1 e.down hd)
  exact hprop p le_rfl ht hj₀

/-- Every NIMFA trajectory starting in $[0, 1]^N$ satisfies $v_i(t) < 1$ for all $t > 0$ when
$\delta_i > 0$ and $\beta_{ij} \ge 0$. -/
theorem nimfa_trajectory_lt_one {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : ∀ i j, 0 ≤ B i j) {v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0)) (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (i : Fin N) :
    v t i < 1 := by
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ (hδ k).le
  have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ_nn hB hv hv0
  refine lt_of_le_of_ne (hv_mem t ht.le i).2 ?_
  intro h1
  let Bmax : ℝ := ∑ j : Fin N, B i j
  let g : ℝ → ℝ := fun s ↦ Real.exp ((δ i + Bmax) * s) * (1 - v s i)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.sub ((EuclideanSpace.proj i).continuous.comp_continuousOn
        (hv.continuousOn.mono Icc_subset_Ici_self)))
  have hg_mono : MonotoneOn g (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont
      (f' := fun s ↦ Real.exp ((δ i + Bmax) * s) *
        (δ i + (1 - v s i) * (Bmax - ∑ j : Fin N, B i j * v s j))) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun τ ↦ Real.exp ((δ i + Bmax) * τ))
          (Real.exp ((δ i + Bmax) * s) * (δ i + Bmax)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (δ i + Bmax)).exp
      refine (hexp.mul ((hasDerivAt_coord (hv.hasDerivAt_Ioi hs.1) i).const_sub 1))
        |>.hasDerivWithinAt.congr_deriv ?_
      rw [nimfaField_apply]; ring
    · intro s hs; rw [interior_Icc] at hs
      have hsum_le : ∑ j : Fin N, B i j * v s j ≤ Bmax := Finset.sum_le_sum fun j _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hv_mem s hs.1.le j).2 (hB i j)
      have hterm : 0 ≤ (1 - v s i) * (Bmax - ∑ j : Fin N, B i j * v s j) :=
        mul_nonneg (by linarith [(hv_mem s hs.1.le i).2]) (by linarith)
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hδ i])
  have hvi_one_on : ∀ s ∈ Icc 0 t, v s i = 1 := fun s hs ↦ by
    have hle := hg_mono hs ⟨ht.le, le_rfl⟩ hs.2
    have hgt0 : g t = 0 := by simp [g, h1]
    have hge : 0 ≤ g s := mul_nonneg (Real.exp_pos _).le (by linarith [(hv_mem s hs.1 i).2])
    have hsub0 : 1 - v s i = 0 :=
      (mul_eq_zero.mp (le_antisymm (hle.trans_eq hgt0) hge)).resolve_left (Real.exp_pos _).ne'
    linarith
  let tmid := t / 2
  have htmid_oo : tmid ∈ Ioo 0 t :=
    ⟨by dsimp only [tmid]; linarith, by dsimp only [tmid]; linarith⟩
  have hvi_deriv := hasDerivAt_coord (hv.hasDerivAt_Ioi htmid_oo.1) i
  have hvi_const : HasDerivAt (fun s ↦ v s i) 0 tmid :=
    (hasDerivAt_const tmid (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds htmid_oo.1 htmid_oo.2)
        fun s hs ↦ hvi_one_on s (Ioo_subset_Icc_self hs))
  have hderiv0 : nimfaField δ B (v tmid) i = 0 := hvi_deriv.unique hvi_const
  rw [nimfaField_apply, hvi_one_on tmid (Ioo_subset_Icc_self htmid_oo)] at hderiv0
  linarith [hδ i]

/-! ### Shared convergence, time-shift, and limit-equilibrium helpers -/

private theorem norm_le_sqrt_of_mem_Icc {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) : ‖x‖ ≤ Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc (∑ i : Fin N, x i ^ 2)
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by nlinarith [(hx i).1, (hx i).2]
    _ = N := by simp

private theorem nimfa_shift_solutionOn {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolutionOn δ B v (Ici 0))
    {s : ℝ} (hs : 0 ≤ s) :
    IsNimfaSolutionOn δ B (fun t ↦ v (t + s)) (Ici 0) := by
  rw [isNimfaSolutionOn_iff] at hv ⊢
  intro t (ht : 0 ≤ t)
  exact ((hv (t + s) (add_nonneg ht hs)).scomp t
    ((hasDerivAt_id t).add_const s).hasDerivWithinAt
    (fun _ hτ ↦ add_nonneg hτ hs)).congr_deriv (by simp)

private theorem nimfa_norm_sub_le_of_mem_Icc {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j)
    {v w : ℝ → EuclideanSpace ℝ (Fin N)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0)) (hw : IsNimfaSolutionOn δ B w (Ici 0))
    (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1) (hw0 : ∀ i, w 0 i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let B_CLM := B.toEuclideanLin.toContinuousLinearMap
    let S_CLM := (curingMatrix δ).toEuclideanLin.toContinuousLinearMap
    let L : ℝ := ‖B_CLM‖ + ‖S_CLM‖ + 2 * Real.sqrt N * ‖B_CLM‖
    ‖v t - w t‖ ≤ ‖v 0 - w 0‖ * Real.exp (L * t) := by
  intro B_CLM S_CLM L
  have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ hB hv hv0
  have hw_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ hB hw hw0
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ v s - w s) (f' := fun s ↦ nimfaField δ B (v s) - nimfaField δ B (w s))
    (a := 0) (b := t) (t₀ := 0) (δ := ‖v 0 - w 0‖) (K := L) (ε := 0)
    ⟨le_rfl, ht⟩ ((hv.continuousOn.sub hw.continuousOn).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hv.hasDerivAt_Ioi hs.1).sub (hw.hasDerivAt_Ioi hs.1)) le_rfl
    (fun s hs ↦ by
      rw [add_zero]
      exact norm_nimfaField_sub_le δ B (Real.sqrt_nonneg N)
        (norm_le_sqrt_of_mem_Icc (hv_mem s hs.1.le))
        (norm_le_sqrt_of_mem_Icc (hw_mem s hs.1.le)))
    t ⟨ht, le_rfl⟩
  simpa only [sub_zero, abs_of_nonneg ht, gronwallBound_ε0] using hgron

private theorem isCompact_unitCube (N : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ∈ Icc (0 : ℝ) 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ∈ Icc (0 : ℝ) 1} =
      ODE.boxCube (Fin N) 0 1 := by ext x; simp [ODE.mem_boxCube_iff]
  rw [heq]
  exact Metric.isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin N) 0 1)
    (isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt N, fun _ hx ↦ norm_le_sqrt_of_mem_Icc fun i ↦ (ODE.mem_boxCube_iff.mp hx) i⟩)

private theorem tendsto_coord_of_tendsto {N : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin N)}
    {l : EuclideanSpace ℝ (Fin N)} (h : Tendsto v atTop (𝓝 l)) (i : Fin N) :
    Tendsto (fun t ↦ v t i) atTop (𝓝 (l i)) :=
  (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).continuousAt.tendsto.comp h

private theorem tendsto_of_tendsto_coord {N : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin N)}
    {l : EuclideanSpace ℝ (Fin N)} (h : ∀ i : Fin N, Tendsto (fun t ↦ v t i) atTop (𝓝 (l i))) :
    Tendsto v atTop (𝓝 l) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)

private theorem nimfaField_eq_zero_of_tendsto {N : ℕ} (δ : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) {v : ℝ → EuclideanSpace ℝ (Fin N)}
    {v_lim : EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (htend : Tendsto v atTop (𝓝 v_lim)) :
    nimfaField δ B v_lim = 0 := by
  ext i; rw [PiLp.zero_apply]
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ nimfaField δ B x i) := by
    have hproj (j : Fin N) : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ x j) :=
      (EuclideanSpace.proj j).continuous
    have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ nimfaField δ B x i) =
        fun x ↦ -δ i * x i + (1 - x i) * ∑ j : Fin N, B i j * x j :=
      funext fun x ↦ nimfaField_apply δ B x i
    rw [heq]; fun_prop
  have hseq : ∀ n : ℕ, ∃ c : ℝ, (n : ℝ) < c ∧ c < (n : ℝ) + 1 ∧
      nimfaField δ B (v c) i = v ((n : ℝ) + 1) i - v (n : ℝ) i := fun n ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ v s i)
      (fun s ↦ nimfaField δ B (v s) i) (lt_add_one (n : ℝ))
      ((EuclideanSpace.proj i).continuous.comp_continuousOn
        (hv.continuousOn.mono fun _ hs ↦ (Nat.cast_nonneg n).trans hs.1))
      (fun s hs ↦ hasDerivAt_coord (hv.hasDerivAt_Ioi ((Nat.cast_nonneg n).trans_lt hs.1)) i)
    exact ⟨c, hc.1, hc.2, by simpa using hslope⟩
  choose c hc_gt _ hceq using hseq
  have hlim1 : Tendsto (fun n : ℕ ↦ v ((n : ℝ) + 1) i - v (n : ℝ) i) atTop
      (𝓝 (nimfaField δ B v_lim i)) :=
    ((hf_cont.continuousAt.tendsto.comp htend).comp
      (tendsto_atTop_mono (fun n ↦ (hc_gt n).le) tendsto_natCast_atTop_atTop)).congr hceq
  have hcoord := tendsto_coord_of_tendsto htend i
  have hlim2 : Tendsto (fun n : ℕ ↦ v ((n : ℝ) + 1) i - v (n : ℝ) i) atTop (𝓝 0) := by
    simpa using (hcoord.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)).sub (hcoord.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique hlim1 hlim2

private theorem nimfa_lim_of_monotone {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j) {v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0)) (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ), t ≤ s → ∀ i, v t i ≤ v s i) :
    ∃ v_lim : EuclideanSpace ℝ (Fin N),
      (∀ i, v_lim i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, v 0 i ≤ v_lim i) ∧
      Tendsto v atTop (𝓝 v_lim) ∧ nimfaField δ B v_lim = 0 := by
  have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ hB hv hv0
  let v_lim : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ sSup ((fun t ↦ v t i) '' Ici 0))
  have hcoord : ∀ i : Fin N, Tendsto (fun t ↦ v t i) atTop (𝓝 (v_lim i)) := fun i ↦ by
    have hbdd : BddAbove ((fun t ↦ v t i) '' Ici 0) :=
      ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hv_mem t ht i).2⟩
    have hne : ((fun t ↦ v t i) '' Ici 0).Nonempty := ⟨v 0 i, ⟨0, le_rfl, rfl⟩⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hLT⟩ :=
      exists_lt_of_lt_csSup hne (by linarith : v_lim i - ε < v_lim i)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hle_sup := le_csSup hbdd ⟨t, hT.trans ht, rfl⟩
    have hge_T := hmono T hT t (hT.trans ht) ht i
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_sup)]; linarith
  have htend := tendsto_of_tendsto_coord hcoord
  refine ⟨v_lim, fun i ↦ ⟨ge_of_tendsto (hcoord i) (Eventually.mono (eventually_ge_atTop 0)
      fun t ht ↦ (hv_mem t ht i).1), le_of_tendsto (hcoord i)
      (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ (hv_mem t ht i).2)⟩,
    fun i ↦ ge_of_tendsto (hcoord i)
      (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ hmono 0 le_rfl t ht ht i),
    htend, nimfaField_eq_zero_of_tendsto δ B hv htend⟩

private theorem nimfa_lim_of_antitone {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hB : ∀ i j, 0 ≤ B i j) {v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hv : IsNimfaSolutionOn δ B v (Ici 0)) (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1)
    (hanti : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ), t ≤ s → ∀ i, v s i ≤ v t i) :
    ∃ v_lim : EuclideanSpace ℝ (Fin N),
      (∀ i, v_lim i ∈ Icc (0 : ℝ) 1) ∧ Tendsto v atTop (𝓝 v_lim) ∧ nimfaField δ B v_lim = 0 := by
  have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ hB hv hv0
  let v_lim : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ sInf ((fun t ↦ v t i) '' Ici 0))
  have hcoord : ∀ i : Fin N, Tendsto (fun t ↦ v t i) atTop (𝓝 (v_lim i)) := fun i ↦ by
    have hbdd : BddBelow ((fun t ↦ v t i) '' Ici 0) :=
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hv_mem t ht i).1⟩
    have hne : ((fun t ↦ v t i) '' Ici 0).Nonempty := ⟨v 0 i, ⟨0, le_rfl, rfl⟩⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hLT⟩ :=
      exists_lt_of_csInf_lt hne (by linarith : v_lim i < v_lim i + ε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hge_inf := csInf_le hbdd ⟨t, hT.trans ht, rfl⟩
    have hle_T := hanti T hT t (hT.trans ht) ht i
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_inf)]; linarith
  have htend := tendsto_of_tendsto_coord hcoord
  refine ⟨v_lim, fun i ↦ ⟨ge_of_tendsto (hcoord i) (Eventually.mono (eventually_ge_atTop 0)
      fun t ht ↦ (hv_mem t ht i).1), le_of_tendsto (hcoord i)
      (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ (hv_mem t ht i).2)⟩,
    htend, nimfaField_eq_zero_of_tendsto δ B hv htend⟩

/-! ### Section 1: Lajmanovich–Yorke bifurcation ($R_0 \le 1$ and $R_0 > 1$) -/

private theorem hasDerivAt_lyapunov_nimfa {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {w : Fin N → ℝ} (hw : Bᵀ *ᵥ w = nimfaBasicReproductionNumber δ B • (fun i ↦ δ i * w i))
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hv : HasDerivAt v (nimfaField δ B (v t)) t) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, w i * v s i)
      ((nimfaBasicReproductionNumber δ B - 1) * (∑ i : Fin N, w i * δ i * v t i) -
        ∑ i : Fin N, w i * v t i * (∑ j : Fin N, B i j * v t j)) t := by
  refine (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_coord hv i).const_mul (w i)).congr_deriv ?_
  have hBsum : ∑ i : Fin N, w i * (∑ j : Fin N, B i j * v t j) =
      nimfaBasicReproductionNumber δ B * ∑ i : Fin N, w i * δ i * v t i := by
    calc ∑ i : Fin N, w i * (∑ j : Fin N, B i j * v t j)
      _ = ∑ j : Fin N, (Bᵀ *ᵥ w) j * v t j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = nimfaBasicReproductionNumber δ B * ∑ i : Fin N, w i * δ i * v t i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h := congrFun hw j; simp only [Pi.smul_apply, smul_eq_mul] at h; rw [h]; ring
  have hexpand : ∑ i : Fin N, w i * nimfaField δ B (v t) i =
      -(∑ i : Fin N, w i * δ i * v t i) + (∑ i : Fin N, w i * (∑ j : Fin N, B i j * v t j)) -
        (∑ i : Fin N, w i * v t i * (∑ j : Fin N, B i j * v t j)) := by
    simp only [nimfaField_apply]
    have h1 (i : Fin N) : w i * (-δ i * v t i + (1 - v t i) * ∑ j : Fin N, B i j * v t j) =
        -(w i * δ i * v t i) + w i * (∑ j : Fin N, B i j * v t j) -
          w i * v t i * (∑ j : Fin N, B i j * v t j) := by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hexpand, hBsum]; ring

/-- **Lajmanovich–Yorke theorem (subcritical and threshold regime $R_0 \le 1$)**: if
$\delta_i > 0$, $B$ is irreducible, and $R_0 = \rho(S^{-1} B) \le 1$, then $v = 0$ is the unique
equilibrium of NIMFA in $[0, 1]^N$ and every NIMFA trajectory starting in $[0, 1]^N$ converges to
$0$ as $t \to \infty$. -/
theorem nimfa_eq_zero_and_tendsto_zero_of_R0_le_one {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible)
    (hR0 : nimfaBasicReproductionNumber δ B ≤ 1) :
    (∀ v_eq : EuclideanSpace ℝ (Fin N),
      (∀ i, v_eq i ∈ Icc (0 : ℝ) 1) → nimfaField δ B v_eq = 0 → v_eq = 0) ∧
    (∀ v : ℝ → EuclideanSpace ℝ (Fin N),
      IsNimfaSolutionOn δ B v (Ici 0) → (∀ i, v 0 i ∈ Icc (0 : ℝ) 1) →
        Tendsto v atTop (𝓝 0)) := by
  by_cases hN : N = 0
  · subst hN; refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun v _ _ ↦ ?_⟩
    have hv0 : v = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hv0]; exact tendsto_const_nhds
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  have hδ_nn : ∀ i, 0 ≤ δ i := fun i ↦ (hδ i).le
  obtain ⟨w, hw_pos, hBTw⟩ := exists_left_perron_weights_nimfa hNpos hδ hB
  let Lfun : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ i : Fin N, w i * x i
  have hL_cont : Continuous Lfun := by
    have hproj (i : Fin N) : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) :=
      (EuclideanSpace.proj i).continuous
    change Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, w i * x i); fun_prop
  have hL_anti : ∀ {v : ℝ → EuclideanSpace ℝ (Fin N)},
      IsNimfaSolutionOn δ B v (Ici 0) → (∀ i, v 0 i ∈ Icc (0 : ℝ) 1) →
        AntitoneOn (fun t ↦ Lfun (v t)) (Ici 0) := by
    intro v hv hv0
    have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ_nn hB.nonneg hv hv0
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (hL_cont.comp_continuousOn hv.continuousOn)
      (fun t ht ↦ (hasDerivAt_lyapunov_nimfa hBTw
        (hv.hasDerivAt_Ioi (by simpa [interior_Ici] using ht))).hasDerivWithinAt) ?_
    intro t ht; rw [interior_Ici] at ht
    have h1 : 0 ≤ ∑ i : Fin N, w i * δ i * v t i := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hw_pos i).le (hδ i).le) (hv_mem t ht.le i).1
    have h2 : 0 ≤ ∑ i : Fin N, w i * v t i * (∑ j : Fin N, B i j * v t j) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hw_pos i).le (hv_mem t ht.le i).1)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB.nonneg i j) (hv_mem t ht.le j).1)
    nlinarith
  have hdrop : ∀ {v : ℝ → EuclideanSpace ℝ (Fin N)},
      IsNimfaSolutionOn δ B v (Ici 0) → (∀ i, v 0 i ∈ Icc (0 : ℝ) 1) → v 0 ≠ 0 →
        Lfun (v 1) < Lfun (v 0) := by
    intro v hv hv0 hne
    refine lt_of_le_of_ne (hL_anti hv hv0 le_rfl zero_le_one zero_le_one) fun heq ↦ ?_
    have hconst : ∀ s ∈ Icc (0 : ℝ) 1, Lfun (v s) = Lfun (v 0) := fun s hs ↦
      le_antisymm (hL_anti hv hv0 le_rfl hs.1 hs.1) (heq ▸ hL_anti hv hv0 hs.1 zero_le_one hs.2)
    have hd1 := hasDerivAt_lyapunov_nimfa hBTw (hv.hasDerivAt_Ioi (by norm_num : (0 : ℝ) < 1 / 2))
    have hd2 : HasDerivAt (fun s ↦ Lfun (v s)) 0 (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) (Lfun (v 0))).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)) fun s hs ↦ hconst s (Ioo_subset_Icc_self hs))
    have hderiv0 := hd1.unique hd2
    have hvpos (i : Fin N) : 0 < v (1 / 2) i :=
      nimfa_trajectory_pos_of_ne_zero hδ hB hv hv0 hne (by norm_num) i
    obtain ⟨i₀, j₀, hBij⟩ : ∃ i j : Fin N, 0 < B i j := by
      obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›
      let _ : Quiver (Fin N) := Matrix.toQuiver B
      obtain ⟨p, hp⟩ := hB.connected i₀ i₀
      cases p with | nil => simp at hp | @cons b _ _ e => exact ⟨b, i₀, e.down⟩
    have hsum_pos : 0 < ∑ i : Fin N, w i * v (1 / 2) i * (∑ j : Fin N, B i j * v (1 / 2) j) :=
      lt_of_lt_of_le (mul_pos (mul_pos (hw_pos i₀) (hvpos i₀))
        (lt_of_lt_of_le (mul_pos hBij (hvpos j₀)) (Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hB.nonneg i₀ j) (hvpos j).le) (Finset.mem_univ j₀))))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (mul_nonneg (hw_pos i).le (hvpos i).le)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB.nonneg i j) (hvpos j).le))
          (Finset.mem_univ i₀))
    have hsum1_nn : 0 ≤ ∑ i : Fin N, w i * δ i * v (1 / 2) i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hw_pos i).le (hδ i).le) (hvpos i).le
    nlinarith
  refine ⟨fun v_eq hv_mem hfeq ↦ by
    by_contra hne
    have hsol : IsNimfaSolutionOn δ B (fun _ ↦ v_eq) (Ici 0) := by
      rw [isNimfaSolutionOn_iff]; intro t _; rw [hfeq]
      exact hasDerivWithinAt_const t (Ici 0) v_eq
    exact (lt_irrefl (Lfun v_eq)) (hdrop hsol hv_mem hne), fun v hv hv0 ↦ ?_⟩
  have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ_nn hB.nonneg hv hv0
  let L_inf : ℝ := sInf ((fun t ↦ Lfun (v t)) '' Ici 0)
  have hL_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ Lfun (v t) := fun t ht ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (hv_mem t ht i).1
  have hne_im : ((fun t ↦ Lfun (v t)) '' Ici 0).Nonempty := ⟨Lfun (v 0), ⟨0, le_rfl, rfl⟩⟩
  have hbdd : BddBelow ((fun t ↦ Lfun (v t)) '' Ici 0) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hL_nn t ht⟩
  have hL_ge : ∀ t ∈ Ici (0 : ℝ), L_inf ≤ Lfun (v t) := fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩
  have hL_tendsto : Tendsto (fun t ↦ Lfun (v t)) atTop (𝓝 L_inf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hLT⟩ :=
      exists_lt_of_csInf_lt hne_im (by linarith : L_inf < L_inf + ε)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_ge t (hT.trans ht)))]
    linarith [hL_anti hv hv0 hT (hT.trans ht) ht]
  have hL_inf_zero : L_inf = 0 := by
    refine le_antisymm ?_ (le_csInf hne_im (by rintro _ ⟨t, ht, rfl⟩; exact hL_nn t ht))
    by_contra hpos; push Not at hpos
    let Kset : Set (EuclideanSpace ℝ (Fin N)) :=
      {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ L_inf ≤ Lfun x}
    have hK_compact : IsCompact Kset :=
      (isCompact_unitCube N).inter_right (isClosed_le continuous_const hL_cont)
    let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      @dite _ (∀ i, x i ∈ Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun hx ↦ Lfun ((exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0 hx).choose 1) - Lfun x)
        (fun _ ↦ 0)
    have hΦ_eq : ∀ {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
        {u : ℝ → EuclideanSpace ℝ (Fin N)}, u 0 = x → IsNimfaSolutionOn δ B u (Ici 0) →
          Φ x = Lfun (u 1) - Lfun x := fun {x} hx {u} hu0 husol ↦ by
      dsimp only [Φ]; rw [dite_eq_left hx]
      have hspec := (exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0 hx).choose_spec
      rw [eqOn_of_isNimfaSolutionOn_Ici hspec.2.1 husol (hspec.1.trans hu0.symm)
        (zero_le_one : (1 : ℝ) ∈ Ici 0)]
    have hΦ_cont : ContinuousOn Φ Kset := by
      rw [Metric.continuousOn_iff]; intro x hx ε hε
      let B_CLM := B.toEuclideanLin.toContinuousLinearMap
      let S_CLM := (curingMatrix δ).toEuclideanLin.toContinuousLinearMap
      let Lc : ℝ := ‖B_CLM‖ + ‖S_CLM‖ + 2 * Real.sqrt N * ‖B_CLM‖
      let W : ℝ := ∑ i : Fin N, w i
      have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
      have hL_lip (a b : EuclideanSpace ℝ (Fin N)) : |Lfun a - Lfun b| ≤ W * ‖a - b‖ := by
        calc |Lfun a - Lfun b|
          _ = |∑ i : Fin N, w i * (a i - b i)| := by
              simp only [Lfun, ← Finset.sum_sub_distrib, ← mul_sub]
          _ ≤ ∑ i : Fin N, |w i * (a i - b i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin N, w i * ‖a - b‖ := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_of_pos (hw_pos i)]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) i) (hw_pos i).le
          _ = W * ‖a - b‖ := (Finset.sum_mul _ _ _).symm
      let C : ℝ := W * (Real.exp Lc + 1)
      have hC_pos : 0 < C := mul_pos hW_pos (by positivity)
      refine ⟨ε / C, div_pos hε hC_pos, fun y hy hxy ↦ ?_⟩
      obtain ⟨ux, hux0, hux_sol, _⟩ := exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0 hx.1
      obtain ⟨uy, huy0, huy_sol, _⟩ := exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0 hy.1
      rw [Real.dist_eq, hΦ_eq hy.1 huy0 huy_sol, hΦ_eq hx.1 hux0 hux_sol]
      have hgr : ‖uy 1 - ux 1‖ ≤ ‖y - x‖ * Real.exp Lc := by
        simpa [huy0, hux0, B_CLM, S_CLM, Lc] using
          nimfa_norm_sub_le_of_mem_Icc hδ_nn hB.nonneg huy_sol hux_sol
            (huy0 ▸ hy.1) (hux0 ▸ hx.1) zero_le_one
      have htri : |(Lfun (uy 1) - Lfun y) - (Lfun (ux 1) - Lfun x)| ≤
          |Lfun (uy 1) - Lfun (ux 1)| + |Lfun y - Lfun x| := by
        have : (Lfun (uy 1) - Lfun y) - (Lfun (ux 1) - Lfun x) =
            (Lfun (uy 1) - Lfun (ux 1)) - (Lfun y - Lfun x) := by ring
        rw [this]; exact abs_sub _ _
      have h1 := (hL_lip (uy 1) (ux 1)).trans (mul_le_mul_of_nonneg_left hgr hW_pos.le)
      have hdist_lt : ‖y - x‖ < ε / C := by simpa [dist_eq_norm] using hxy
      calc |(Lfun (uy 1) - Lfun y) - (Lfun (ux 1) - Lfun x)|
        _ ≤ W * (‖y - x‖ * Real.exp Lc) + W * ‖y - x‖ := by linarith [hL_lip y x]
        _ = C * ‖y - x‖ := by dsimp only [C]; ring
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
      hK_compact.exists_isMaxOn ⟨v 0, hv0, hL_ge 0 le_rfl⟩ hΦ_cont
    obtain ⟨ux, hux0, hux_sol, _⟩ := exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0 hx_max_mem.1
    have hx_ne : x_max ≠ 0 := fun h0 ↦ by
      have : Lfun x_max = 0 := by simp [Lfun, h0]
      linarith [hx_max_mem.2]
    have hmax_neg : Φ x_max < 0 := by
      rw [hΦ_eq hx_max_mem.1 hux0 hux_sol, sub_neg]
      simpa [hux0] using hdrop hux_sol (hux0 ▸ hx_max_mem.1) (hux0 ▸ hx_ne)
    obtain ⟨T, hT⟩ :=
      (Metric.tendsto_atTop.mp hL_tendsto) ((-Φ x_max) / 2) (half_pos (neg_pos.mpr hmax_neg))
    let T0 : ℝ := max T 0
    have hT0_nn : 0 ≤ T0 := le_max_right T 0
    have hΦ_vT0 : Φ (v T0) = Lfun (v (1 + T0)) - Lfun (v T0) :=
      hΦ_eq (hv_mem T0 hT0_nn) (by simp) (nimfa_shift_solutionOn hv hT0_nn)
    have hΦ_le : Φ (v T0) ≤ Φ x_max := hx_max ⟨hv_mem T0 hT0_nn, hL_ge T0 hT0_nn⟩
    rw [hΦ_vT0] at hΦ_le
    have hdist_T0 := hT T0 (le_max_left T 0)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_ge T0 hT0_nn))] at hdist_T0
    have hL1 : L_inf ≤ Lfun (v (1 + T0)) := hL_ge (1 + T0) (add_nonneg zero_le_one hT0_nn)
    have hbad : -Φ x_max < -Φ x_max / 2 := by
      calc -Φ x_max ≤ Lfun (v T0) - Lfun (v (1 + T0)) := by linarith [hΦ_le]
        _ ≤ Lfun (v T0) - L_inf := by linarith [hL1]
        _ < -Φ x_max / 2 := hdist_T0
    linarith [hmax_neg, hbad]
  rw [hL_inf_zero] at hL_tendsto
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hw_pos i
  rw [Metric.tendsto_atTop] at hL_tendsto ⊢
  intro ε hε
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  obtain ⟨T, hT⟩ :=
    hL_tendsto (w_min * ε / Real.sqrt N) (div_pos (mul_pos hw_min_pos hε) hsqrt_pos)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := (le_max_right T 0).trans ht
  have hLt := hT t ((le_max_left T 0).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL_nn t ht_nn)] at hLt
  rw [dist_zero_right]
  have hcoord_le (i : Fin N) : v t i ≤ Lfun (v t) / w_min := (le_div_iff₀ hw_min_pos).mpr <| by
    calc v t i * w_min = w_min * v t i := mul_comm _ _
      _ ≤ w i * v t i :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ i)) (hv_mem t ht_nn i).1
      _ ≤ Lfun (v t) :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_pos j).le (hv_mem t ht_nn j).1)
            (Finset.mem_univ i)
  have hnorm_le : ‖v t‖ ≤ Real.sqrt N * (Lfun (v t) / w_min) := by
    rw [← sq_le_sq₀ (norm_nonneg (v t)) (mul_nonneg (Real.sqrt_nonneg N)
      (div_nonneg (hL_nn t ht_nn) hw_min_pos.le)), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      EuclideanSpace.real_norm_sq_eq]
    calc (∑ i : Fin N, v t i ^ 2)
      _ ≤ ∑ _i : Fin N, (Lfun (v t) / w_min) ^ 2 := Finset.sum_le_sum fun i _ ↦
          (sq_le_sq₀ (hv_mem t ht_nn i).1 (div_nonneg (hL_nn t ht_nn) hw_min_pos.le)).mpr
            (hcoord_le i)
      _ = (N : ℝ) * (Lfun (v t) / w_min) ^ 2 := by simp
  calc ‖v t‖
    _ ≤ Real.sqrt N * (Lfun (v t) / w_min) := hnorm_le
    _ < Real.sqrt N * ((w_min * ε / Real.sqrt N) / w_min) := by gcongr
    _ = ε := by field_simp [hw_min_pos.ne', hsqrt_pos.ne']

private theorem mem_Ioo_of_nimfaField_eq_zero {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible)
    {v : EuclideanSpace ℝ (Fin N)} (hv_mem : ∀ i, v i ∈ Icc (0 : ℝ) 1)
    (hv_ne : v ≠ 0) (hfeq : nimfaField δ B v = 0) :
    ∀ i : Fin N, v i ∈ Ioo (0 : ℝ) 1 := by
  have hsol : IsNimfaSolutionOn δ B (fun _ ↦ v) (Ici 0) := by
    rw [isNimfaSolutionOn_iff]
    intro t _; rw [hfeq]; exact hasDerivWithinAt_const t (Ici 0) v
  exact fun i ↦ ⟨nimfa_trajectory_pos_of_ne_zero hδ hB hsol hv_mem hv_ne zero_lt_one i,
    nimfa_trajectory_lt_one hδ hB.nonneg hsol hv_mem zero_lt_one i⟩

private theorem eq_of_nimfaField_eq_zero_of_pos {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible)
    {u w : EuclideanSpace ℝ (Fin N)}
    (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) (hw : ∀ i, w i ∈ Ioo (0 : ℝ) 1)
    (hfu : nimfaField δ B u = 0) (hfw : nimfaField δ B w = 0) :
    u = w := by
  by_cases hN : N = 0
  · subst hN; exact Subsingleton.elim _ _
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
  have hle_of_eq : ∀ {a b : EuclideanSpace ℝ (Fin N)},
      (∀ i, a i ∈ Ioo (0 : ℝ) 1) → (∀ i, b i ∈ Ioo (0 : ℝ) 1) →
      nimfaField δ B a = 0 → nimfaField δ B b = 0 → ∀ i, a i ≤ b i := by
    intro a b ha hb hfa hfb
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ a i / b i)
      Finset.univ_nonempty
    let c : ℝ := a i₀ / b i₀
    have hc_pos : 0 < c := div_pos (ha i₀).1 (hb i₀).1
    have hle_c : ∀ j : Fin N, a j ≤ c * b j := fun j ↦
      (div_le_iff₀ (hb j).1).mp (hi₀_max j (Finset.mem_univ j))
    have hai₀ : a i₀ = c * b i₀ := (div_mul_cancel₀ (a i₀) (hb i₀).1.ne').symm
    have hfa_i₀ : δ i₀ * a i₀ = (1 - a i₀) * ∑ j : Fin N, B i₀ j * a j := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i₀) hfa
      rw [nimfaField_apply, PiLp.zero_apply] at h; linarith
    have hfb_i₀ : δ i₀ * b i₀ = (1 - b i₀) * ∑ j : Fin N, B i₀ j * b j := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i₀) hfb
      rw [nimfaField_apply, PiLp.zero_apply] at h; linarith
    have hsum_b_pos : 0 < ∑ j : Fin N, B i₀ j * b j := by
      have hpos : 0 < δ i₀ * b i₀ := mul_pos (hδ i₀) (hb i₀).1
      have h1 : 0 < 1 - b i₀ := sub_pos.mpr (hb i₀).2
      nlinarith
    have hsum_le : ∑ j : Fin N, B i₀ j * a j ≤ c * ∑ j : Fin N, B i₀ j * b j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
        have h := mul_le_mul_of_nonneg_left (hle_c j) (hB.nonneg i₀ j); linarith
    have hc_le_one : c ≤ 1 := by
      by_contra hc_gt; push Not at hc_gt
      have h1_lt : 1 - a i₀ < 1 - b i₀ := by nlinarith [(hb i₀).1]
      have hstrict : (1 - a i₀) * ∑ j : Fin N, B i₀ j * a j <
          c * ((1 - b i₀) * ∑ j : Fin N, B i₀ j * b j) := by
        calc (1 - a i₀) * ∑ j : Fin N, B i₀ j * a j
          _ ≤ (1 - a i₀) * (c * ∑ j : Fin N, B i₀ j * b j) :=
              mul_le_mul_of_nonneg_left hsum_le (sub_pos.mpr (ha i₀).2).le
          _ < (1 - b i₀) * (c * ∑ j : Fin N, B i₀ j * b j) :=
              mul_lt_mul_of_pos_right h1_lt (mul_pos hc_pos hsum_b_pos)
          _ = c * ((1 - b i₀) * ∑ j : Fin N, B i₀ j * b j) := by ring
      rw [← hfa_i₀, ← hfb_i₀, hai₀] at hstrict; linarith
    intro i; nlinarith [hle_c i, (hb i).1]
  ext i
  exact le_antisymm (hle_of_eq hu hw hfu hfw i) (hle_of_eq hw hu hfw hfu i)

/-- **Lajmanovich–Yorke theorem (supercritical regime $R_0 > 1$)**: if $\delta_i > 0$, $B$ is
irreducible, and $R_0 = \rho(S^{-1} B) > 1$, then there exists a unique strictly positive endemic
equilibrium $v_\infty \in (0, 1)^N$, unique among all nonzero equilibria in $[0, 1]^N$, and every
NIMFA trajectory starting at $v(0) \in [0, 1]^N \setminus \{0\}$ converges to $v_\infty$. -/
theorem existsUnique_endemicEquilibrium_and_tendsto_of_R0_gt_one {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible)
    (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    ∃! v_inf : EuclideanSpace ℝ (Fin N),
      ((∀ i, v_inf i ∈ Ioo (0 : ℝ) 1) ∧ nimfaField δ B v_inf = 0) ∧
      (∀ v_eq : EuclideanSpace ℝ (Fin N),
        (∀ i, v_eq i ∈ Icc (0 : ℝ) 1) → v_eq ≠ 0 → nimfaField δ B v_eq = 0 → v_eq = v_inf) ∧
      (∀ v : ℝ → EuclideanSpace ℝ (Fin N),
        IsNimfaSolutionOn δ B v (Ici 0) → (∀ i, v 0 i ∈ Icc (0 : ℝ) 1) → v 0 ≠ 0 →
          Tendsto v atTop (𝓝 v_inf)) := by
  have hNpos : 0 < N := pos_of_one_lt_nimfaBasicReproductionNumber hR0
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  have hδ_nn : ∀ i, 0 ≤ δ i := fun i ↦ (hδ i).le
  obtain ⟨_, x_pf, hx_pos, hBx⟩ := exists_right_perron_eigenvector_nimfa hNpos hδ hB
  let x_max : ℝ := Finset.univ.sup' Finset.univ_nonempty x_pf
  have hx_max_pos : 0 < x_max :=
    lt_of_lt_of_le (hx_pos (Classical.arbitrary (Fin N))) (Finset.le_sup' x_pf (Finset.mem_univ _))
  have hR0_sub : 0 < 1 - (nimfaBasicReproductionNumber δ B)⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hR0
  let eps0 : ℝ := (1 - (nimfaBasicReproductionNumber δ B)⁻¹) / (2 * x_max)
  have heps0_pos : 0 < eps0 := div_pos hR0_sub (by positivity)
  have hsub_of_le : ∀ {ε : ℝ}, 0 < ε → ε ≤ eps0 →
      let a : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ε * x_pf i)
      (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧ (∀ i, 0 ≤ nimfaField δ B a i) := by
    intro ε hε hε_le
    let a : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ε * x_pf i)
    have ha_le : ∀ i, a i ≤ (1 - (nimfaBasicReproductionNumber δ B)⁻¹) / 2 := fun i ↦ calc
      ε * x_pf i ≤ eps0 * x_max :=
        mul_le_mul hε_le (Finset.le_sup' x_pf (Finset.mem_univ i)) (hx_pos i).le heps0_pos.le
      _ = (1 - (nimfaBasicReproductionNumber δ B)⁻¹) / 2 := by
        dsimp only [eps0]; field_simp [hx_max_pos.ne']
    have ha_lt1 : ∀ i, a i < 1 := fun i ↦ by
      have : 0 < (nimfaBasicReproductionNumber δ B)⁻¹ := inv_pos.mpr (by linarith)
      linarith [ha_le i]
    refine ⟨fun i ↦ ⟨mul_pos hε (hx_pos i), ha_lt1 i⟩, fun i ↦ ?_⟩
    rw [nimfaField_apply]
    have hsum : ∑ j : Fin N, B i j * a j =
        ε * (nimfaBasicReproductionNumber δ B * (δ i * x_pf i)) := by
      have hi := congrFun hBx i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      calc ∑ j : Fin N, B i j * (ε * x_pf j)
        _ = ε * ∑ j : Fin N, B i j * x_pf j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ε * (nimfaBasicReproductionNumber δ B * (δ i * x_pf i)) := by rw [hi]
    rw [hsum]
    have hmul : 1 ≤ (1 - a i) * nimfaBasicReproductionNumber δ B := by
      have h1 : (nimfaBasicReproductionNumber δ B)⁻¹ ≤ 1 - a i := by linarith [ha_le i]
      have h := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ nimfaBasicReproductionNumber δ B)
      rwa [inv_mul_cancel₀ (by linarith : nimfaBasicReproductionNumber δ B ≠ 0)] at h
    have hcmp := mul_le_mul_of_nonneg_right hmul (mul_pos (hδ i) (mul_pos hε (hx_pos i))).le
    rw [one_mul] at hcmp
    change 0 ≤ -δ i * (ε * x_pf i) +
      (1 - a i) * (ε * (nimfaBasicReproductionNumber δ B * (δ i * x_pf i)))
    linarith
  have hsub_mono : ∀ {a : EuclideanSpace ℝ (Fin N)},
      (∀ i, a i ∈ Ioo (0 : ℝ) 1) → (∀ i, 0 ≤ nimfaField δ B a i) →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin N)}, u 0 = a → IsNimfaSolutionOn δ B u (Ici 0) →
        ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ), t ≤ s → ∀ i, u t i ≤ u s i := by
    intro a ha hfa u hu0 husol
    have hge_a : ∀ h ∈ Ici (0 : ℝ), ∀ i, a i ≤ u h i := fun h hh i ↦ by
      let δ_sub : Fin N → ℝ := fun k ↦ (1 - a k) * (∑ j : Fin N, B k j * a j) / a k
      have hδ_le : ∀ k, δ k ≤ δ_sub k := fun k ↦ by
        dsimp only [δ_sub]; rw [le_div_iff₀ (ha k).1]
        have hf := hfa k; rw [nimfaField_apply] at hf; linarith
      have ha_sol : IsNimfaSolutionOn δ_sub B (fun _ ↦ a) (Ici 0) := by
        rw [isNimfaSolutionOn_iff]; intro t _
        have hf0 : nimfaField δ_sub B a = 0 := by
          ext k; rw [nimfaField_apply, PiLp.zero_apply]; dsimp only [δ_sub]
          rw [neg_mul, div_mul_cancel₀ _ (ha k).1.ne']; ring
        rw [hf0]; exact hasDerivWithinAt_const t (Ici 0) a
      exact nimfa_monotone_comparison_Ici hδ_nn hδ_le hB.nonneg (fun _ _ ↦ le_rfl)
        ha_sol husol (fun k ↦ ⟨(ha k).1.le, (ha k).2.le⟩)
        (hu0 ▸ (fun k ↦ ⟨(ha k).1.le, (ha k).2.le⟩)) (hu0 ▸ (fun _ ↦ le_rfl)) h hh i
    intro t ht s hs hts i
    have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ_nn hB.nonneg husol
      (hu0 ▸ (fun k ↦ ⟨(ha k).1.le, (ha k).2.le⟩))
    have hcmp := nimfa_monotone_comparison_Ici hδ_nn (fun _ ↦ le_rfl) hB.nonneg (fun _ _ ↦ le_rfl)
      husol (nimfa_shift_solutionOn husol (sub_nonneg.mpr hts))
      (hu0 ▸ (fun k ↦ ⟨(ha k).1.le, (ha k).2.le⟩))
      (by simpa [zero_add] using hv_mem (s - t) (sub_nonneg.mpr hts))
      (fun k ↦ by simpa [zero_add, hu0] using hge_a (s - t) (sub_nonneg.mpr hts) k) t ht i
    simpa [add_sub_cancel] using hcmp
  obtain ⟨ha0_oo, hfa0_nn⟩ := hsub_of_le heps0_pos le_rfl
  let a0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ eps0 * x_pf i)
  obtain ⟨u0, hu0_init, hu0_sol, _⟩ := exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0
    (fun i ↦ ⟨(ha0_oo i).1.le, (ha0_oo i).2.le⟩ : ∀ i, a0 i ∈ Icc (0 : ℝ) 1)
  obtain ⟨v_inf, hv_inf_Icc, hv_inf_ge, _, hv_inf_eq⟩ :=
    nimfa_lim_of_monotone hδ_nn hB.nonneg hu0_sol
      (hu0_init ▸ (fun i ↦ ⟨(ha0_oo i).1.le, (ha0_oo i).2.le⟩))
      (hsub_mono ha0_oo hfa0_nn hu0_init hu0_sol)
  have hv_inf_ne : v_inf ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›; intro h0
    have hge : a0 i₀ ≤ v_inf i₀ := hu0_init ▸ hv_inf_ge i₀
    rw [h0, PiLp.zero_apply] at hge; linarith [(ha0_oo i₀).1]
  have hv_inf_oo := mem_Ioo_of_nimfaField_eq_zero hδ hB hv_inf_Icc hv_inf_ne hv_inf_eq
  have hv_inf_uniq : ∀ v_eq : EuclideanSpace ℝ (Fin N),
      (∀ i, v_eq i ∈ Icc (0 : ℝ) 1) → v_eq ≠ 0 → nimfaField δ B v_eq = 0 → v_eq = v_inf :=
    fun v_eq hmem hne hfeq ↦ eq_of_nimfaField_eq_zero_of_pos hδ hB
      (mem_Ioo_of_nimfaField_eq_zero hδ hB hmem hne hfeq) hv_inf_oo hfeq hv_inf_eq
  have hones_mem : ∀ i : Fin N, allOnesVec N i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    rw [allOnesVec_apply]; exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨u_top, hu_top0, hu_top_sol, hu_top_mem⟩ :=
    exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0 hones_mem
  have hu_top_anti : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ), t ≤ s →
      ∀ i, u_top s i ≤ u_top t i := fun t ht s hs hts i ↦ by
    have hcmp := nimfa_monotone_comparison_Ici hδ_nn (fun _ ↦ le_rfl) hB.nonneg (fun _ _ ↦ le_rfl)
      (nimfa_shift_solutionOn hu_top_sol (sub_nonneg.mpr hts)) hu_top_sol
      (by simpa [zero_add] using hu_top_mem (s - t) (sub_nonneg.mpr hts)) (hu_top0 ▸ hones_mem)
      (fun k ↦ by
        rw [hu_top0, allOnesVec_apply, zero_add]
        exact (hu_top_mem (s - t) (sub_nonneg.mpr hts) k).2) t ht i
    simpa [add_sub_cancel] using hcmp
  obtain ⟨v_top, hv_top_Icc, hu_top_tend, hv_top_eq⟩ :=
    nimfa_lim_of_antitone hδ_nn hB.nonneg hu_top_sol (hu_top0 ▸ hones_mem) hu_top_anti
  have hv_top_eq_v_inf : v_top = v_inf := by
    have hge_vinf : ∀ t ∈ Ici (0 : ℝ), ∀ i, v_inf i ≤ u_top t i := by
      have hconst_sol : IsNimfaSolutionOn δ B (fun _ ↦ v_inf) (Ici 0) := by
        rw [isNimfaSolutionOn_iff]; intro t _; rw [hv_inf_eq]
        exact hasDerivWithinAt_const t (Ici 0) v_inf
      exact nimfa_monotone_comparison_Ici hδ_nn (fun _ ↦ le_rfl) hB.nonneg (fun _ _ ↦ le_rfl)
        hconst_sol hu_top_sol hv_inf_Icc (hu_top0 ▸ hones_mem)
        (fun i ↦ by rw [hu_top0, allOnesVec_apply]; exact (hv_inf_Icc i).2)
    have hv_top_ne : v_top ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›; intro h0
      have hge : v_inf i₀ ≤ v_top i₀ := ge_of_tendsto (tendsto_coord_of_tendsto hu_top_tend i₀)
        (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ hge_vinf t ht i₀)
      rw [h0, PiLp.zero_apply] at hge; linarith [(hv_inf_oo i₀).1]
    exact hv_inf_uniq v_top hv_top_Icc hv_top_ne hv_top_eq
  rw [hv_top_eq_v_inf] at hu_top_tend
  have htend_all : ∀ v : ℝ → EuclideanSpace ℝ (Fin N),
      IsNimfaSolutionOn δ B v (Ici 0) → (∀ i, v 0 i ∈ Icc (0 : ℝ) 1) → v 0 ≠ 0 →
        Tendsto v atTop (𝓝 v_inf) := by
    intro v hv hv0 hne
    have hv_mem := mem_Icc_of_isNimfaSolutionOn_Ici hδ_nn hB.nonneg hv hv0
    have hv1_pos (i : Fin N) : 0 < v 1 i :=
      nimfa_trajectory_pos_of_ne_zero hδ hB hv hv0 hne zero_lt_one i
    let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v 1 i / x_pf i)
    have hr_min_pos : 0 < r_min :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (hv1_pos i) (hx_pos i)
    let ε : ℝ := min eps0 r_min
    have hε_pos : 0 < ε := lt_min heps0_pos hr_min_pos
    obtain ⟨ha_oo, hfa_nn⟩ := hsub_of_le hε_pos (min_le_left _ _)
    let a : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ε * x_pf i)
    have ha_le_v1 : ∀ i, a i ≤ v 1 i := fun i ↦
      (le_div_iff₀ (hx_pos i)).mp ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
    obtain ⟨u_low, hu_low0, hu_low_sol, _⟩ := exists_nimfa_trajectory_Ici hδ_nn hB.nonneg 0
      (fun i ↦ ⟨(ha_oo i).1.le, (ha_oo i).2.le⟩ : ∀ i, a i ∈ Icc (0 : ℝ) 1)
    obtain ⟨v_low, hv_low_Icc, hv_low_ge, hu_low_tend, hv_low_eq⟩ :=
      nimfa_lim_of_monotone hδ_nn hB.nonneg hu_low_sol
        (hu_low0 ▸ (fun i ↦ ⟨(ha_oo i).1.le, (ha_oo i).2.le⟩))
        (hsub_mono ha_oo hfa_nn hu_low0 hu_low_sol)
    have hv_low_eq_v_inf : v_low = v_inf := by
      obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›
      have hv_low_ne : v_low ≠ 0 := fun h0 ↦ by
        have hge : a i₀ ≤ v_low i₀ := hu_low0 ▸ hv_low_ge i₀
        rw [h0, PiLp.zero_apply] at hge; linarith [(ha_oo i₀).1]
      exact hv_inf_uniq v_low hv_low_Icc hv_low_ne hv_low_eq
    rw [hv_low_eq_v_inf] at hu_low_tend
    have hv_shift := nimfa_shift_solutionOn hv zero_le_one
    have hcmp_low : ∀ τ ∈ Ici (0 : ℝ), ∀ i, u_low τ i ≤ v (τ + 1) i :=
      nimfa_monotone_comparison_Ici hδ_nn (fun _ ↦ le_rfl) hB.nonneg (fun _ _ ↦ le_rfl)
        hu_low_sol hv_shift (hu_low0 ▸ (fun i ↦ ⟨(ha_oo i).1.le, (ha_oo i).2.le⟩))
        (by simpa [zero_add] using hv_mem 1 zero_le_one)
        (fun i ↦ by simpa [zero_add, hu_low0] using ha_le_v1 i)
    have hcmp_top : ∀ τ ∈ Ici (0 : ℝ), ∀ i, v (τ + 1) i ≤ u_top τ i :=
      nimfa_monotone_comparison_Ici hδ_nn (fun _ ↦ le_rfl) hB.nonneg (fun _ _ ↦ le_rfl)
        hv_shift hu_top_sol (by simpa [zero_add] using hv_mem 1 zero_le_one) (hu_top0 ▸ hones_mem)
        (fun i ↦ by rw [hu_top0, allOnesVec_apply, zero_add]; exact (hv_mem 1 zero_le_one i).2)
    have hshift_tend : Tendsto (fun τ ↦ v (τ + 1)) atTop (𝓝 v_inf) := by
      refine tendsto_of_tendsto_coord fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_coord_of_tendsto hu_low_tend i) (tendsto_coord_of_tendsto hu_top_tend i)
        (Eventually.mono (eventually_ge_atTop 0) fun τ hτ ↦ hcmp_low τ hτ i)
        (Eventually.mono (eventually_ge_atTop 0) fun τ hτ ↦ hcmp_top τ hτ i)
    simpa [Function.comp_def] using
      hshift_tend.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  refine ⟨v_inf, ⟨⟨hv_inf_oo, hv_inf_eq⟩, hv_inf_uniq, htend_all⟩, ?_⟩
  rintro w ⟨⟨hw_oo, hw_eq⟩, -, -⟩
  exact eq_of_nimfaField_eq_zero_of_pos hδ hB hw_oo hv_inf_oo hw_eq hv_inf_eq

/-- The canonical strictly positive endemic equilibrium $v_\infty \in (0, 1)^N$ of NIMFA when
$\delta_i > 0$, $B$ is irreducible, and $R_0 > 1$ (defaulting to $0$ outside this regime). -/
noncomputable def endemicEquilibrium {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  @dite _ ((∀ i, 0 < δ i) ∧ B.IsIrreducible ∧ 1 < nimfaBasicReproductionNumber δ B)
    (Classical.propDecidable _)
    (fun h ↦
      (existsUnique_endemicEquilibrium_and_tendsto_of_R0_gt_one h.1 h.2.1 h.2.2).exists.choose)
    (fun _ ↦ 0)

theorem endemicEquilibrium_def {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    endemicEquilibrium δ B =
      @dite _ ((∀ i, 0 < δ i) ∧ B.IsIrreducible ∧ 1 < nimfaBasicReproductionNumber δ B)
        (Classical.propDecidable _)
        (fun h ↦
          (existsUnique_endemicEquilibrium_and_tendsto_of_R0_gt_one
            h.1 h.2.1 h.2.2).exists.choose)
        (fun _ ↦ 0) := by
  rfl

private theorem endemicEquilibrium_spec {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    ((∀ i, endemicEquilibrium δ B i ∈ Ioo (0 : ℝ) 1) ∧
      nimfaField δ B (endemicEquilibrium δ B) = 0) ∧
    (∀ v_eq : EuclideanSpace ℝ (Fin N),
      (∀ i, v_eq i ∈ Icc (0 : ℝ) 1) → v_eq ≠ 0 → nimfaField δ B v_eq = 0 →
        v_eq = endemicEquilibrium δ B) ∧
    (∀ v : ℝ → EuclideanSpace ℝ (Fin N),
      IsNimfaSolutionOn δ B v (Ici 0) → (∀ i, v 0 i ∈ Icc (0 : ℝ) 1) → v 0 ≠ 0 →
        Tendsto v atTop (𝓝 (endemicEquilibrium δ B))) := by
  rw [endemicEquilibrium_def, dite_eq_left ⟨hδ, hB, hR0⟩]
  exact (existsUnique_endemicEquilibrium_and_tendsto_of_R0_gt_one hδ hB hR0).exists.choose_spec

/-- Every coordinate of `endemicEquilibrium δ B` lies in $(0, 1)$ when $R_0 > 1$. -/
theorem endemicEquilibrium_mem_Ioo {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) (hR0 : 1 < nimfaBasicReproductionNumber δ B)
    (i : Fin N) :
    endemicEquilibrium δ B i ∈ Ioo (0 : ℝ) 1 :=
  (endemicEquilibrium_spec hδ hB hR0).1.1 i

/-- `endemicEquilibrium δ B` is nonzero when $R_0 > 1$. -/
theorem endemicEquilibrium_ne_zero {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    endemicEquilibrium δ B ≠ 0 := by
  have hNpos : 0 < N := pos_of_one_lt_nimfaBasicReproductionNumber hR0
  intro h0
  have hpos := (endemicEquilibrium_mem_Ioo hδ hB hR0 ⟨0, hNpos⟩).1
  rw [h0, PiLp.zero_apply] at hpos; exact lt_irrefl 0 hpos

/-- `endemicEquilibrium δ B` is an equilibrium of NIMFA when $R_0 > 1$. -/
theorem nimfaField_endemicEquilibrium {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    nimfaField δ B (endemicEquilibrium δ B) = 0 :=
  (endemicEquilibrium_spec hδ hB hR0).1.2

/-- Every nonzero equilibrium of NIMFA in $[0, 1]^N$ equals `endemicEquilibrium δ B`. -/
theorem endemicEquilibrium_eq_of_isEquilibrium {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible)
    (hR0 : 1 < nimfaBasicReproductionNumber δ B) {v_eq : EuclideanSpace ℝ (Fin N)}
    (hv_mem : ∀ i, v_eq i ∈ Icc (0 : ℝ) 1) (hv_ne : v_eq ≠ 0) (hfeq : nimfaField δ B v_eq = 0) :
    v_eq = endemicEquilibrium δ B :=
  (endemicEquilibrium_spec hδ hB hR0).2.1 v_eq hv_mem hv_ne hfeq

/-- Global attraction to `endemicEquilibrium δ B` from $v(0) \in [0, 1]^N \setminus \{0\}$. -/
theorem tendsto_nimfa_endemicEquilibrium {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible) (hR0 : 1 < nimfaBasicReproductionNumber δ B)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1) (hne : v 0 ≠ 0) :
    Tendsto v atTop (𝓝 (endemicEquilibrium δ B)) :=
  (endemicEquilibrium_spec hδ hB hR0).2.2 v hv hv0 hne

/-- Closed-form endemic equilibrium for a row-regular irreducible $B$ with common row sum $d$ and
homogeneous curing rate $\delta_0 > 0$: $R_0 = d / \delta_0$, $\delta_0 < d$, and
$v_\infty = (1 - \delta_0 / d) u$. -/
theorem endemicEquilibrium_of_isRegularMatrix {N : ℕ} {δ₀ d : ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hδ₀ : 0 < δ₀) (hB : B.IsIrreducible) (hrow : ∀ i : Fin N, ∑ k : Fin N, B i k = d)
    (hR0 : 1 < nimfaBasicReproductionNumber (fun _ ↦ δ₀) B) :
    nimfaBasicReproductionNumber (fun _ ↦ δ₀) B = d / δ₀ ∧
      δ₀ < d ∧
      endemicEquilibrium (fun _ ↦ δ₀) B = (1 - δ₀ / d) • allOnesVec N := by
  have hNpos : 0 < N := pos_of_one_lt_nimfaBasicReproductionNumber hR0
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  have hδ : ∀ _ : Fin N, 0 < δ₀ := fun _ ↦ hδ₀
  have hM := isIrreducible_inv_curingMatrix_mul hδ hB
  have hd_nn : 0 ≤ d := by
    rw [← hrow ⟨0, hNpos⟩]; exact Finset.sum_nonneg fun k _ ↦ hB.nonneg ⟨0, hNpos⟩ k
  have hMeig : ((curingMatrix (fun _ : Fin N ↦ δ₀))⁻¹ * B) *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) =
      (d / δ₀) • (fun _ : Fin N ↦ (1 : ℝ)) := by
    ext i; simp only [Matrix.mulVec, dotProduct, inv_curingMatrix_mul_apply (fun _ ↦ hδ₀.ne'),
      mul_one, ← Finset.mul_sum, hrow i, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hR0_eq : nimfaBasicReproductionNumber (fun _ ↦ δ₀) B = d / δ₀ := by
    rw [nimfaBasicReproductionNumber_def, ← Matrix.perronRoot_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hM (div_nonneg hd_nn hδ₀.le)
      (fun _ ↦ zero_lt_one) hMeig
  have hδ_lt_d : δ₀ < d := by rw [hR0_eq, one_lt_div hδ₀] at hR0; exact hR0
  have hd_pos : 0 < d := hδ₀.trans hδ_lt_d
  let v_cand : EuclideanSpace ℝ (Fin N) := (1 - δ₀ / d) • allOnesVec N
  have h1 : δ₀ / d < 1 := (div_lt_one hd_pos).mpr hδ_lt_d
  have h0 : 0 < δ₀ / d := div_pos hδ₀ hd_pos
  have hv_mem : ∀ i : Fin N, v_cand i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    simp only [v_cand, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one, mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hv_ne : v_cand ≠ 0 := fun hzero ↦ by
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hNpos⟩) hzero
    simp only [v_cand, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      PiLp.zero_apply] at hi
    linarith
  have hfeq : nimfaField (fun _ ↦ δ₀) B v_cand = 0 := by
    ext i; rw [nimfaField_apply, PiLp.zero_apply]
    simp only [v_cand, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one, ← Finset.sum_mul,
      hrow i]
    field_simp [hd_pos.ne']; ring
  exact ⟨hR0_eq, hδ_lt_d,
    (endemicEquilibrium_eq_of_isEquilibrium hδ hB hR0 hv_mem hv_ne hfeq).symm⟩

end Papers.arxiv_2102_13151
