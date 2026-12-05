module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "The Operator
   Norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$", arXiv:2103.14478,
   https://arxiv.org/abs/2103.14478. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14478.MinSemigroupExample
public import Papers.arxiv_2103_14478.OrderAndPointwise

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Lemmas

/-!
# Section 3 Examples of Semigroup Weights

This module formalizes all five examples of semigroup weights in Section 3 (lines 267–274) of
Dedania and Patel (`arXiv:2103.14478`).

## Main declarations

* **Example (1)** (`posRatAddSubsemigroup`, `expNegSqPosRat`, `example1_regularNormedAlgebra`):
  for $\omega(s) = e^{-s^2}$ on $\mathbb{Q}_+^\bullet$, $\|\cdot\|_\omega$ is a regular norm on
  $\ell^1(\mathbb{Q}_+^\bullet, \omega)$ via repaired Corollary 2.7(ii)
  (`\label{20}`).
* **Example (2)** (`expNegSqPNat`, `iterWeight_expNegSqPNat`,
  `hasFProperty_iterWeight_expNegSqPNat`, `opNorm_mul_iterWeight_expNegSqPNat`,
  `iterSeminorm_expNegSqPNat_succ_le`, `not_equivalent_iterSeminorm_expNegSqPNat`,
  `not_regularNormedAlgebra_expNegSqPNat`):
  for $\omega(n) = e^{-n^2}$ on $\mathbb{N}_+$, $\widetilde{\omega}_k(n) = e^{-n^2 - 2kn}$, every
  $\widetilde{\omega}_k$ has the F-property, $\|f\|_{\widetilde{\omega}_k \mathrm{op}} =
  \|f\|_{\widetilde{\omega}_{k+1}}$, the norms $\|\cdot\|_{\widetilde{\omega}_k}$ form a
  strictly non-equivalent descending chain, and $\|\cdot\|_\omega$ is not regular.
* **Example (3)** (`PosRat`, `ratDenWeight`, `ratDenWeight_isSemigroupWeight`,
  `ratDenWeight_add_inv_prime`, `nextWeight_ratDenWeight_eq`, `hasFProperty_ratDenWeight`,
  `example3_regularNormedAlgebra`):
  for $\omega(m/n) = n$ ($\gcd(m, n) = 1$) on $\mathbb{Q}_+^\bullet$, $\omega(m/n + 1/p) = np$ for
  every prime $p > n$, $\widetilde{\omega}_1 = \omega$, and $\|\cdot\|_\omega$ is regular on
  $\ell^1(\mathbb{Q}_+^\bullet, \omega)$.
* **Example (4)** (`example4_constOne_minPNat_regularNormedAlgebra`):
  on $\mathbb{N}_\wedge = (\mathbb{N}_+, \min)$, $\|\cdot\|_1$ is regular via Lemma 2.3.
* **Example (5)** (`LeftZeroPNat`, `LeftZeroPNat.instIsRightCancelMul`,
  `LeftZeroPNat.not_isLeftCancelMul`, `example5_constOne_leftZeroPNat_regularNormedAlgebra`):
  on $\mathbb{N}_l = (\mathbb{N}_+, (m, n) \mapsto m)$, $f * \delta_1 = f$ for all $f$, so
  $\|\cdot\|_1$ is regular on $\ell^1(\mathbb{N}_l)$.

## Source correspondence

* `Latest_Draft_HVD+JGP.tex` (Section 3, lines 267–274):
  * Example `(1)` (line 269): `posRatAddSubsemigroup`, `expNegSqPosRat`,
    `example1_regularNormedAlgebra`.
  * Example `(2)` (line 270): `expNegSqPNat`, `iterWeight_expNegSqPNat`,
    `hasFProperty_iterWeight_expNegSqPNat`, `opNorm_mul_iterWeight_expNegSqPNat`,
    `not_equivalent_iterSeminorm_expNegSqPNat`, `not_regularNormedAlgebra_expNegSqPNat`.
  * Example `(3)` (line 271): `PosRat`, `ratDenWeight`, `ratDenWeight_isSemigroupWeight`,
    `ratDenWeight_add_inv_prime`, `nextWeight_ratDenWeight_eq`, `example3_regularNormedAlgebra`.
  * Example `(4)` (line 272): `example4_constOne_minPNat_regularNormedAlgebra`.
  * Example `(5)` (line 273): `LeftZeroPNat`, `LeftZeroPNat.instIsRightCancelMul`,
    `LeftZeroPNat.not_isLeftCancelMul`, `example5_constOne_leftZeroPNat_regularNormedAlgebra`.

## Formalization Notes

* Line 273 (Example `(5)`): For the left-zero multiplication $m \cdot n = m$ on $\mathbb{N}_l$,
  the paper states "$\mathbb{N}_l$ is not right cancellative." In fact, $m \cdot k = n \cdot k
  \iff m = n$, so $\mathbb{N}_l$ *is* right cancellative (`LeftZeroPNat.instIsRightCancelMul`) and
  fails *left* cancellativity (`LeftZeroPNat.not_isLeftCancelMul`, since $1 \cdot 1 = 1 \cdot 2$
  with $1 \neq 2$). The regularity proof $f * \delta_1 = f$ remains completely valid.
-/

public section

noncomputable section

open Filter Set Topology
open DiscreteConvolution

namespace Papers.arxiv_2103_14478

/-! ### Example (1): $\omega(s) = e^{-s^2}$ on $\mathbb{Q}_+^\bullet$ -/

section Example1

/-- The additive subsemigroup
$\mathbb{Q}_+^\bullet = \{q \in \mathbb{Q} : q > 0\} \subset \mathbb{R}$. -/
@[expose] def posRatAddSubsemigroup : AddSubsemigroup ℝ where
  carrier := {x : ℝ | ∃ q : ℚ, 0 < q ∧ (q : ℝ) = x}
  add_mem' := by
    rintro _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
    exact ⟨q₁ + q₂, add_pos hq₁ hq₂, Rat.cast_add q₁ q₂⟩

/-- Every element of `posRatAddSubsemigroup` is strictly positive. -/
theorem posRatAddSubsemigroup_subset_Ioi :
    (posRatAddSubsemigroup : Set ℝ) ⊆ Set.Ioi 0 := by
  rintro _ ⟨q, hq, rfl⟩
  exact Rat.cast_pos.mpr hq

/-- `posRatAddSubsemigroup` is dense in `(0, ∞)`. -/
theorem posRatAddSubsemigroup_dense :
    Set.Ioi (0 : ℝ) ⊆ closure (posRatAddSubsemigroup : Set ℝ) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a : ℝ := max (x - ε / 2) (x / 2)
  let b : ℝ := x + ε / 2
  have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hx) (le_max_right _ _)
  have h1 : x - ε / 2 < b := by change x - ε / 2 < x + ε / 2; linarith
  have h2 : x / 2 < b := by change x / 2 < x + ε / 2; linarith [show 0 < x from hx]
  have hab : a < b := max_lt h1 h2
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hab
  have hq_pos : 0 < q := Rat.cast_pos.mp (ha_pos.trans hq_gt)
  refine ⟨(q : ℝ), ⟨q, hq_pos, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hq_lo : x - ε / 2 < (q : ℝ) := (le_max_left _ _).trans_lt hq_gt
  have hq_hi : (q : ℝ) < x + ε / 2 := hq_lt
  constructor <;> linarith

private theorem neBot_comap_nhdsWithin_Ioi' {S : AddSubsemigroup ℝ}
    (hS_dense : Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ)) :
    (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro t ht
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at ht
  obtain ⟨u, hu, hu_sub⟩ := ht
  rw [Metric.mem_nhds_iff] at hu
  obtain ⟨ε, hε, hball⟩ := hu
  have hmem_clos : (ε / 2 : ℝ) ∈ closure (S : Set ℝ) := hS_dense (half_pos hε)
  rw [Metric.mem_closure_iff] at hmem_clos
  obtain ⟨y, hyS, hy_dist⟩ := hmem_clos (ε / 2) (half_pos hε)
  rw [Real.dist_eq, abs_lt] at hy_dist
  have hy_pos : (0 : ℝ) < y := by linarith
  have hy_lt : y < ε := by linarith
  refine ⟨⟨y, hyS⟩, hu_sub ⟨?_, hy_pos⟩⟩
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
  exact hy_lt

/-- The weight $\omega(s) = e^{-s^2}$ on `posRatAddSubsemigroup`. -/
@[expose] def expNegSqPosRat (s : posRatAddSubsemigroup) : ℝ :=
  Real.exp (-s.1 ^ 2)

/-- $\omega(s) = e^{-s^2}$ is a semigroup weight on $\mathbb{Q}_+^\bullet$. -/
theorem expNegSqPosRat_isSemigroupWeight :
    IsSemigroupWeight (fun x : Multiplicative posRatAddSubsemigroup ↦ expNegSqPosRat x.toAdd) := by
  refine ⟨fun _ ↦ Real.exp_pos _, fun x y ↦ ?_⟩
  change Real.exp (-(x.toAdd.1 + y.toAdd.1) ^ 2) ≤
    Real.exp (-x.toAdd.1 ^ 2) * Real.exp (-y.toAdd.1 ^ 2)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hx : 0 < x.toAdd.1 := posRatAddSubsemigroup_subset_Ioi x.toAdd.2
  have hy : 0 < y.toAdd.1 := posRatAddSubsemigroup_subset_Ioi y.toAdd.2
  nlinarith [mul_pos hx hy]

/-- Along `t → 0⁺` in $\mathbb{Q}_+^\bullet$, $\omega(s + t)/\omega(t) \to \omega(s)$. -/
theorem tendsto_expNegSqPosRat_ratio (s : posRatAddSubsemigroup) :
    Tendsto (fun t : posRatAddSubsemigroup ↦ expNegSqPosRat (s + t) / expNegSqPosRat t)
      (Filter.comap ((↑) : posRatAddSubsemigroup → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (expNegSqPosRat s)) := by
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (-s.1 ^ 2 - 2 * s.1 * r)) :=
    Real.continuous_exp.comp (by fun_prop)
  have htend_r : Tendsto (fun r : ℝ ↦ Real.exp (-s.1 ^ 2 - 2 * s.1 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 (expNegSqPosRat s)) := by
    have h0 : Real.exp (-s.1 ^ 2 - 2 * s.1 * 0) = expNegSqPosRat s := by
      simp [expNegSqPosRat]
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomp := htend_r.comp
    (Filter.tendsto_comap : Tendsto ((↑) : posRatAddSubsemigroup → ℝ)
      (Filter.comap ((↑) : posRatAddSubsemigroup → ℝ) (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)))
  refine hcomp.congr fun t ↦ ?_
  symm
  dsimp only [Function.comp_def, expNegSqPosRat]
  change Real.exp (-(s.1 + t.1) ^ 2) / Real.exp (-t.1 ^ 2) =
    Real.exp (-s.1 ^ 2 - 2 * s.1 * t.1)
  rw [← Real.exp_sub]
  congr 1
  ring

/-- For $\omega(s) = e^{-s^2}$ on $\mathbb{Q}_+^\bullet$, $\|\cdot\|_\omega$ is a regular norm on
$\ell^1(\mathbb{Q}_+^\bullet, \omega)$. -/
theorem example1_regularNormedAlgebra :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ
        (fun x : Multiplicative posRatAddSubsemigroup ↦ expNegSqPosRat x.toAdd)
        expNegSqPosRat_isSemigroupWeight) := by
  refine regularNormedAlgebra_of_le_liminf
    posRatAddSubsemigroup_dense
    expNegSqPosRat_isSemigroupWeight fun s ↦ ?_
  have _ : (Filter.comap ((↑) : posRatAddSubsemigroup → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    neBot_comap_nhdsWithin_Ioi' posRatAddSubsemigroup_dense
  exact (tendsto_expNegSqPosRat_ratio s).liminf_eq.ge

end Example1

/-! ### Example (2): $\omega(n) = e^{-n^2}$ on $\mathbb{N}_+$ -/

section Example2

/-- The weight $\omega(n) = e^{-n^2}$ on $\mathbb{N}_+$. -/
@[expose] def expNegSqPNat (x : Multiplicative ℕ+) : ℝ :=
  Real.exp (-((x.toAdd : ℕ) : ℝ) ^ 2)

/-- $\omega(n) = e^{-n^2}$ is a semigroup weight on $\mathbb{N}_+$. -/
theorem expNegSqPNat_isSemigroupWeight : IsSemigroupWeight expNegSqPNat := by
  refine ⟨fun _ ↦ Real.exp_pos _, fun x y ↦ ?_⟩
  dsimp only [expNegSqPNat]
  rw [← Real.exp_add, Real.exp_le_exp]
  have hadd : (((x * y).toAdd : ℕ) : ℝ) = ((x.toAdd : ℕ) : ℝ) + ((y.toAdd : ℕ) : ℝ) := by
    simp [Nat.cast_add]
  rw [hadd]
  have hx : 0 ≤ ((x.toAdd : ℕ) : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ ((y.toAdd : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hx hy]

/-- Explicit formula for the $k$-th iterated weight of $\omega(n) = e^{-n^2}$ on $\mathbb{N}_+$:
$\widetilde{\omega}_k(n) = e^{-n^2 - 2kn}$. -/
theorem iterWeight_expNegSqPNat (k : ℕ) (x : Multiplicative ℕ+) :
    iterWeight expNegSqPNat k x =
      Real.exp (-((x.toAdd : ℕ) : ℝ) ^ 2 - 2 * (k : ℝ) * ((x.toAdd : ℕ) : ℝ)) := by
  induction k generalizing x with
  | zero =>
    rw [iterWeight_zero]
    simp [expNegSqPNat]
  | succ k ih =>
    rw [iterWeight_succ, nextWeight_def]
    let n : ℝ := ((x.toAdd : ℕ) : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr x.toAdd.pos
    have hterm : ∀ y : Multiplicative ℕ+,
        iterWeight expNegSqPNat k (x * y) / iterWeight expNegSqPNat k y =
          Real.exp (-n ^ 2 - 2 * ((k + 1 : ℕ) : ℝ) * n -
            2 * n * (((y.toAdd : ℕ) : ℝ) - 1)) := fun y ↦ by
      rw [ih (x * y), ih y, ← Real.exp_sub]
      congr 1
      have hadd : (((x * y).toAdd : ℕ) : ℝ) = n + ((y.toAdd : ℕ) : ℝ) := by
        simp [n, Nat.cast_add]
      rw [hadd]
      push_cast
      ring
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun y ↦ ?_
      rw [hterm y, Real.exp_le_exp]
      have hm1 : 0 ≤ ((y.toAdd : ℕ) : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ ((y.toAdd : ℕ) : ℝ) := Nat.one_le_cast.mpr y.toAdd.pos
        linarith
      have hsub : 0 ≤ 2 * n * (((y.toAdd : ℕ) : ℝ) - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) hn_pos.le) hm1
      linarith
    · have h1 := le_ciSup
        (bddAbove_ratio_of_isSemigroupWeight
          (iterWeight_isSemigroupWeight expNegSqPNat_isSemigroupWeight k) x)
        (Multiplicative.ofAdd (1 : ℕ+))
      refine le_trans ?_ h1
      rw [hterm (Multiplicative.ofAdd (1 : ℕ+))]
      simp [n]

/-- Every iterated weight $\widetilde{\omega}_k$ of $\omega(n) = e^{-n^2}$ on $\mathbb{N}_+$
satisfies the F-property, since $m \mapsto \widetilde{\omega}_k(n+m)/\widetilde{\omega}_k(m)$ is
antitone. -/
theorem hasFProperty_iterWeight_expNegSqPNat (k : ℕ) :
    HasFProperty (iterWeight expNegSqPNat k) := by
  refine hasFProperty_of_antitone_ratio
    (iterWeight_isSemigroupWeight expNegSqPNat_isSemigroupWeight k) fun x y₁ y₂ hy ↦ ?_
  dsimp only
  rw [iterWeight_expNegSqPNat k (x * y₂), iterWeight_expNegSqPNat k y₂,
    iterWeight_expNegSqPNat k (x * y₁), iterWeight_expNegSqPNat k y₁,
    ← Real.exp_sub, ← Real.exp_sub, Real.exp_le_exp]
  have hy_nat : (y₁.toAdd : ℕ) ≤ (y₂.toAdd : ℕ) := hy
  have hy_real : ((y₁.toAdd : ℕ) : ℝ) ≤ ((y₂.toAdd : ℕ) : ℝ) := Nat.cast_le.mpr hy_nat
  have hn_nn : 0 ≤ ((x.toAdd : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (((x * y₁).toAdd : ℕ) : ℝ) = ((x.toAdd : ℕ) : ℝ) + ((y₁.toAdd : ℕ) : ℝ) := by
    simp [Nat.cast_add]
  have h2 : (((x * y₂).toAdd : ℕ) : ℝ) = ((x.toAdd : ℕ) : ℝ) + ((y₂.toAdd : ℕ) : ℝ) := by
    simp [Nat.cast_add]
  rw [h1, h2]
  nlinarith

/-- For $\omega(n) = e^{-n^2}$ on $\mathbb{N}_+$, $\|f\|_{\widetilde{\omega}_k \mathrm{op}} =
\|f\|_{\widetilde{\omega}_{k+1}}$ for all $k \in \mathbb{N}$ and all
$f \in \ell^1(\mathbb{N}_+, \omega)$. -/
theorem opNorm_mul_iterWeight_expNegSqPNat (k : ℕ)
    (f : WeightedSemigroupAlgebra ℂ expNegSqPNat expNegSqPNat_isSemigroupWeight) :
    ‖ContinuousLinearMap.mul ℂ
        (WeightedSemigroupAlgebra ℂ (iterWeight expNegSqPNat k)
          (iterWeight_isSemigroupWeight expNegSqPNat_isSemigroupWeight k))
        (iterIncl expNegSqPNat_isSemigroupWeight k f)‖ =
      iterSeminorm expNegSqPNat_isSemigroupWeight (k + 1) f := by
  have heq := (iterWeight_hasFProperty_iff expNegSqPNat_isSemigroupWeight k).mp
    (hasFProperty_iterWeight_expNegSqPNat k) f
  rw [heq, iterSeminorm_apply]

/-- Monotonicity $\|\cdot\|_{\widetilde{\omega}_{k+1}} \le \|\cdot\|_{\widetilde{\omega}_k}$. -/
theorem iterSeminorm_expNegSqPNat_succ_le (k : ℕ)
    (f : WeightedSemigroupAlgebra ℂ expNegSqPNat expNegSqPNat_isSemigroupWeight) :
    iterSeminorm expNegSqPNat_isSemigroupWeight (k + 1) f ≤
      iterSeminorm expNegSqPNat_isSemigroupWeight k f := by
  rw [iterSeminorm_apply, iterSeminorm_apply]
  calc ‖iterIncl expNegSqPNat_isSemigroupWeight (k + 1) f‖
      = ‖iterStepIncl expNegSqPNat_isSemigroupWeight k
          (iterIncl expNegSqPNat_isSemigroupWeight k f)‖ := by
        rw [iterStepIncl_apply_iterIncl]
    _ ≤ ‖iterIncl expNegSqPNat_isSemigroupWeight k f‖ :=
        norm_iterStepIncl_le expNegSqPNat_isSemigroupWeight k _

/-- Strict non-equivalence $\dots \lnapprox \|\cdot\|_{\widetilde{\omega}_{k+1}} \lnapprox
\|\cdot\|_{\widetilde{\omega}_k} \lnapprox \dots \lnapprox \|\cdot\|_\omega$: no constant $C$
bounds $\|\cdot\|_{\widetilde{\omega}_k}$ by $C \|\cdot\|_{\widetilde{\omega}_{k+1}}$ on
$\ell^1(\mathbb{N}_+, \omega)$. -/
theorem not_equivalent_iterSeminorm_expNegSqPNat (k : ℕ) (C : ℝ) :
    ∃ f : WeightedSemigroupAlgebra ℂ expNegSqPNat expNegSqPNat_isSemigroupWeight,
      C * iterSeminorm expNegSqPNat_isSemigroupWeight (k + 1) f <
        iterSeminorm expNegSqPNat_isSemigroupWeight k f := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let m : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  let x : Multiplicative ℕ+ := Multiplicative.ofAdd m
  let f : WeightedSemigroupAlgebra ℂ expNegSqPNat expNegSqPNat_isSemigroupWeight :=
    WeightedSemigroupAlgebra.single x 1
  refine ⟨f, ?_⟩
  rw [iterSeminorm_single, iterSeminorm_single, norm_one, mul_one, mul_one,
    iterWeight_expNegSqPNat k x, iterWeight_expNegSqPNat (k + 1) x]
  have hm_ge : C < ((x.toAdd : ℕ) : ℝ) := by
    have h1 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self N)
    exact hN.trans h1
  have hC_lt_exp : C < Real.exp (2 * ((x.toAdd : ℕ) : ℝ)) := by
    have hlin := Real.add_one_le_exp (2 * ((x.toAdd : ℕ) : ℝ))
    have hx_nn : 0 ≤ ((x.toAdd : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hsplit : Real.exp (-((x.toAdd : ℕ) : ℝ) ^ 2 - 2 * (k : ℝ) * ((x.toAdd : ℕ) : ℝ)) =
      Real.exp (2 * ((x.toAdd : ℕ) : ℝ)) *
        Real.exp (-((x.toAdd : ℕ) : ℝ) ^ 2 -
          2 * ((k + 1 : ℕ) : ℝ) * ((x.toAdd : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  exact mul_lt_mul_of_pos_right hC_lt_exp (Real.exp_pos _)

/-- The norm $\|\cdot\|_\omega$ for $\omega(n) = e^{-n^2}$ on $\mathbb{N}_+$ is not regular. -/
theorem not_regularNormedAlgebra_expNegSqPNat :
    ¬ RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ expNegSqPNat expNegSqPNat_isSemigroupWeight) := by
  intro hreg
  let x₁ : Multiplicative ℕ+ := Multiplicative.ofAdd 1
  let d₁ : WeightedSemigroupAlgebra ℂ expNegSqPNat expNegSqPNat_isSemigroupWeight :=
    WeightedSemigroupAlgebra.single x₁ 1
  have hop := regularNormedAlgebra_iff_opNorm_mul_eq_norm.mp hreg d₁
  rw [opNorm_mul_single_eq_nextWeight, WeightedSemigroupAlgebra.norm_single, norm_one, mul_one,
    ← iterWeight_one, iterWeight_expNegSqPNat 1 x₁] at hop
  dsimp only [expNegSqPNat] at hop
  have hexp := Real.exp_injective hop
  have hval : ((x₁.toAdd : ℕ) : ℝ) = 1 := by simp [x₁]
  rw [hval] at hexp
  norm_num at hexp

end Example2

/-! ### Example (3): $\omega(m/n) = n$ ($\gcd(m, n) = 1$) on $\mathbb{Q}_+^\bullet$ -/

section Example3

/-- The additive semigroup $\mathbb{Q}_+^\bullet = \{q \in \mathbb{Q} : 0 < q\}$. -/
@[expose] def PosRat : Type :=
  {q : ℚ // 0 < q}

namespace PosRat

/-- Addition on `PosRat` makes it a commutative additive semigroup. -/
instance instAddCommSemigroup : AddCommSemigroup PosRat where
  add a b := ⟨a.1 + b.1, add_pos a.2 b.2⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)

/-- Addition on `PosRat` is right cancellative. -/
instance instIsRightCancelAdd : IsRightCancelAdd PosRat where
  add_right_cancel _ _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val h))

/-- `PosRat` is nonempty (witnessed by `1`). -/
instance instNonempty : Nonempty PosRat :=
  ⟨⟨1, zero_lt_one⟩⟩

end PosRat

/-- The denominator weight $\omega(m/n) = n$ (for $\gcd(m, n) = 1$) on
`Multiplicative PosRat`. -/
@[expose] def ratDenWeight (x : Multiplicative PosRat) : ℝ :=
  (x.toAdd.1.den : ℝ)

/-- $\omega(m/n) = n$ is a semigroup weight on $\mathbb{Q}_+^\bullet$. -/
theorem ratDenWeight_isSemigroupWeight : IsSemigroupWeight ratDenWeight := by
  refine ⟨fun x ↦ Nat.cast_pos.mpr x.toAdd.1.den_pos, fun x y ↦ ?_⟩
  dsimp only [ratDenWeight]
  have hdvd : (x.toAdd.1 + y.toAdd.1).den ∣ x.toAdd.1.den * y.toAdd.1.den :=
    Rat.add_den_dvd x.toAdd.1 y.toAdd.1
  have hpos : 0 < x.toAdd.1.den * y.toAdd.1.den :=
    Nat.mul_pos x.toAdd.1.den_pos y.toAdd.1.den_pos
  exact_mod_cast Nat.le_of_dvd hpos hdvd

private theorem rat_den_eq_of_div_coprime {r : ℚ} {num : ℤ} {den : ℕ}
    (hden : 0 < den) (hr : r = (num : ℚ) / (den : ℚ))
    (hcop : Nat.Coprime num.natAbs den) :
    r.den = den := by
  have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  have hrden_q : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hmul_q : (r.num : ℚ) * (den : ℚ) = (num : ℚ) * (r.den : ℚ) := by
    have h := congrArg (· * (den : ℚ)) hr
    rw [div_mul_cancel₀ _ hden_q, ← Rat.num_div_den r, div_mul_eq_mul_div,
      div_eq_iff hrden_q] at h
    exact h
  have hmul_int : r.num * (den : ℤ) = num * (r.den : ℤ) := by exact_mod_cast hmul_q
  refine Nat.dvd_antisymm ?_ ?_
  · have hdvd_int : (r.den : ℤ) ∣ r.num * (den : ℤ) := ⟨num, by linarith⟩
    have hdvd_nat : r.den ∣ r.num.natAbs * den := by
      have h := Int.ofNat_dvd_left.mp hdvd_int
      simpa [Int.natAbs_mul] using h
    exact r.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  · have hdvd_int : (den : ℤ) ∣ num * (r.den : ℤ) := ⟨r.num, by linarith⟩
    have hdvd_nat : den ∣ num.natAbs * r.den := by
      have h := Int.ofNat_dvd_left.mp hdvd_int
      simpa [Int.natAbs_mul] using h
    exact hcop.symm.dvd_of_dvd_mul_left hdvd_nat

/-- For any $q = m/n \in \mathbb{Q}_+^\bullet$ ($\gcd(m, n) = 1$) and any prime $p > n$,
$(q + 1/p).\mathrm{den} = n \cdot p$ and $\omega(q + 1/p) / \omega(1/p) = n = \omega(q)$. -/
theorem ratDenWeight_add_inv_prime (q : PosRat) {p : ℕ} (hp : Nat.Prime p)
    (hqp : q.1.den < p) :
    let invP : PosRat := ⟨(p : ℚ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hp.pos)⟩
    ratDenWeight (Multiplicative.ofAdd (q + invP)) /
        ratDenWeight (Multiplicative.ofAdd invP) =
      ratDenWeight (Multiplicative.ofAdd q) := by
  intro invP
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hden_ne : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_pos.ne'
  have hinv_den : invP.1.den = p :=
    rat_den_eq_of_div_coprime (num := 1) hp_pos (by simp [invP, one_div]) (by simp)
  let num : ℤ := q.1.num * (p : ℤ) + (q.1.den : ℤ)
  let den : ℕ := q.1.den * p
  have hsum_eq : (q + invP).1 = (num : ℚ) / (den : ℚ) := by
    change q.1 + (p : ℚ)⁻¹ = (num : ℚ) / (den : ℚ)
    rw [← Rat.num_div_den q.1]
    dsimp only [num, den]
    push_cast
    field_simp
  have hnot_dvd_den : ¬ (p ∣ q.1.den) := fun hdvd ↦
    not_lt_of_ge (Nat.le_of_dvd q.1.den_pos hdvd) hqp
  have hcop_p_den : Nat.Coprime p q.1.den := hp.coprime_iff_not_dvd.mpr hnot_dvd_den
  have hcop_num_den : Nat.Coprime num.natAbs q.1.den := by
    refine Nat.coprime_of_dvd fun d hd_prime hd_num hd_den ↦ ?_
    have hd_num_int : (d : ℤ) ∣ num := Int.ofNat_dvd_left.mpr hd_num
    have hd_qden_int : (d : ℤ) ∣ (q.1.den : ℤ) := Int.ofNat_dvd.mpr hd_den
    have hd_qp_int : (d : ℤ) ∣ q.1.num * (p : ℤ) := by
      have hsub := dvd_sub hd_num_int hd_qden_int
      simpa [num] using hsub
    have hd_qp : d ∣ q.1.num.natAbs * p := by
      have h := Int.ofNat_dvd_left.mp hd_qp_int
      simpa [Int.natAbs_mul] using h
    have hcop_qp : Nat.Coprime (q.1.num.natAbs * p) q.1.den :=
      q.1.reduced.mul_left hcop_p_den
    exact hd_prime.not_dvd_one (hcop_qp.gcd_eq_one ▸ Nat.dvd_gcd hd_qp hd_den)
  have hcop_num_p : Nat.Coprime num.natAbs p := by
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hdvd_int : (p : ℤ) ∣ num := Int.ofNat_dvd_left.mpr hdvd
    have hdvd_qp : (p : ℤ) ∣ q.1.num * (p : ℤ) := dvd_mul_left _ _
    have hdvd_qden : (p : ℤ) ∣ (q.1.den : ℤ) := by
      have hsub := dvd_sub hdvd_int hdvd_qp
      simpa [num] using hsub
    exact hnot_dvd_den (Int.ofNat_dvd.mp hdvd_qden)
  have hsum_den : (q + invP).1.den = den :=
    rat_den_eq_of_div_coprime (Nat.mul_pos q.1.den_pos hp_pos) hsum_eq
      (hcop_num_den.mul_right hcop_num_p)
  dsimp only [ratDenWeight]
  simp only [toAdd_ofAdd, hsum_den, hinv_den, den, Nat.cast_mul]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp_pos.ne')

/-- For $\omega(m/n) = n$ on $\mathbb{Q}_+^\bullet$, $\widetilde{\omega}_1 = \omega$. -/
theorem nextWeight_ratDenWeight_eq (x : Multiplicative PosRat) :
    nextWeight ratDenWeight x = ratDenWeight x := by
  refine le_antisymm (nextWeight_le ratDenWeight_isSemigroupWeight x) ?_
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (x.toAdd.1.den + 1)
  have hqp : x.toAdd.1.den < p := Nat.lt_of_succ_le hge
  let invP : PosRat := ⟨(p : ℚ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hp.pos)⟩
  have hrat := ratDenWeight_add_inv_prime x.toAdd hp hqp
  have hle := div_le_nextWeight ratDenWeight_isSemigroupWeight x (Multiplicative.ofAdd invP)
  have hmul : x * Multiplicative.ofAdd invP = Multiplicative.ofAdd (x.toAdd + invP) := rfl
  rw [hmul, hrat] at hle
  exact hle

/-- $\omega(m/n) = n$ on $\mathbb{Q}_+^\bullet$ satisfies the F-property. -/
theorem hasFProperty_ratDenWeight : HasFProperty ratDenWeight := by
  rw [hasFProperty_iff]
  intro u r hr
  let N : ℕ := u.sup fun x : Multiplicative PosRat ↦ x.toAdd.1.den
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (N + 1)
  let invP : PosRat := ⟨(p : ℚ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hp.pos)⟩
  refine ⟨Multiplicative.ofAdd invP, fun x hx ↦ ?_⟩
  have hqp : x.toAdd.1.den < p :=
    Nat.lt_of_le_of_lt (Finset.le_sup (f := fun y : Multiplicative PosRat ↦ y.toAdd.1.den) hx)
      (Nat.lt_of_succ_le hge)
  have hrat := ratDenWeight_add_inv_prime x.toAdd hp hqp
  have hmul : x * Multiplicative.ofAdd invP = Multiplicative.ofAdd (x.toAdd + invP) := rfl
  rw [nextWeight_ratDenWeight_eq, hmul, hrat]
  exact mul_le_of_le_one_left (ratDenWeight_isSemigroupWeight.pos x).le hr.le

/-- For $\omega(m/n) = n$ on $\mathbb{Q}_+^\bullet$, $\|\cdot\|_\omega$ is a regular norm on
$\ell^1(\mathbb{Q}_+^\bullet, \omega)$. -/
theorem example3_regularNormedAlgebra :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ ratDenWeight ratDenWeight_isSemigroupWeight) :=
  regularNormedAlgebra_of_hasFProperty ratDenWeight_isSemigroupWeight
    hasFProperty_ratDenWeight nextWeight_ratDenWeight_eq

end Example3

/-! ### Example (4): $\|\cdot\|_1$ on $\ell^1(\mathbb{N}_\wedge)$ -/

section Example4

/-- On $\mathbb{N}_\wedge = (\mathbb{N}_+, \min)$, the unweighted $\ell^1$-norm $\|\cdot\|_1$ is
regular. -/
theorem example4_constOne_minPNat_regularNormedAlgebra :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ (fun _ : MinPNat ↦ 1) (IsSemigroupWeight.one MinPNat)) := by
  let w₁ : MinPNat → ℝ := fun _ ↦ 1
  have hw₁ : IsSemigroupWeight w₁ := IsSemigroupWeight.one MinPNat
  let A := WeightedSemigroupAlgebra ℂ w₁ hw₁
  rw [regularNormedAlgebra_iff_opNorm_mul_eq_norm]
  refine opNorm_mul_eq_of_denseRange
    (WeightedSemigroupAlgebra.denseRange_ofFinsupp (𝕜 := ℂ) (ω := w₁) (hω := hw₁))
    (normSeminorm ℂ A) (fun _ ↦ le_rfl) fun g ↦ ?_
  let f : A := WeightedSemigroupAlgebra.ofFinsupp g
  let k : ℕ+ := g.support.sup MinPNat.val + 1
  let d : A := WeightedSemigroupAlgebra.single ⟨k⟩ 1
  have hd_norm : ‖d‖ = 1 := by
    dsimp only [d]
    rw [WeightedSemigroupAlgebra.norm_single]
    simp [w₁]
  have hmul_eq : f * d = f := by
    have hsum : f = ∑ m ∈ g.support, (WeightedSemigroupAlgebra.single m (g m) : A) := rfl
    calc f * d
        = (∑ m ∈ g.support, (WeightedSemigroupAlgebra.single m (g m) : A)) * d := by
            rw [← hsum]
      _ = ∑ m ∈ g.support, ((WeightedSemigroupAlgebra.single m (g m) : A) * d) :=
            Finset.sum_mul _ _ _
      _ = ∑ m ∈ g.support, (WeightedSemigroupAlgebra.single m (g m) : A) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            dsimp only [d]
            rw [WeightedSemigroupAlgebra.single_mul_single, mul_one]
            congr 1
            ext
            rw [MinPNat.val_mul]
            have hm_le : m.val ≤ g.support.sup MinPNat.val := Finset.le_sup hm
            have hm_lt : m.val < k := by
              dsimp only [k]
              exact Nat.lt_succ_of_le hm_le
            exact min_eq_left hm_lt.le
      _ = f := hsum.symm
  refine le_antisymm
    ((ContinuousLinearMap.mul ℂ A f).opNorm_le_bound (norm_nonneg f) fun x ↦ norm_mul_le f x) ?_
  have hle := (ContinuousLinearMap.mul ℂ A f).le_opNorm d
  change ‖f * d‖ ≤ ‖ContinuousLinearMap.mul ℂ A f‖ * ‖d‖ at hle
  rwa [hmul_eq, hd_norm, mul_one] at hle

end Example4

/-! ### Example (5): $\|\cdot\|_1$ on $\ell^1(\mathbb{N}_l)$ -/

section Example5

/-- The left-zero semigroup $\mathbb{N}_l = (\mathbb{N}_+, (m, n) \mapsto m)$. -/
@[ext]
structure LeftZeroPNat : Type where
  /-- Underlying positive integer. -/
  val : ℕ+
  deriving DecidableEq

namespace LeftZeroPNat

/-- Left-zero multiplication `(a, b) ↦ a` makes `LeftZeroPNat` a semigroup. -/
instance instSemigroup : Semigroup LeftZeroPNat where
  mul a _ := a
  mul_assoc _ _ _ := rfl

@[simp]
theorem mul_apply (a b : LeftZeroPNat) : a * b = a :=
  rfl

/-- `LeftZeroPNat` is right cancellative: `a * c = b * c` implies `a = b`. -/
instance instIsRightCancelMul : IsRightCancelMul LeftZeroPNat where
  mul_right_cancel _ _ _ h := h

/-- `LeftZeroPNat` is not left cancellative: `⟨1⟩ * ⟨1⟩ = ⟨1⟩ * ⟨2⟩` while `⟨1⟩ ≠ ⟨2⟩`. -/
theorem not_isLeftCancelMul : ¬ IsLeftCancelMul LeftZeroPNat := by
  intro h
  have heq : (⟨1⟩ : LeftZeroPNat) * ⟨1⟩ = ⟨1⟩ * ⟨2⟩ := rfl
  have h12 : (⟨1⟩ : LeftZeroPNat) = ⟨2⟩ := @mul_left_cancel LeftZeroPNat _ h _ _ _ heq
  have hval : (1 : ℕ+) = 2 := congrArg LeftZeroPNat.val h12
  exact absurd (congrArg PNat.val hval) (by decide)

end LeftZeroPNat

/-- On $\mathbb{N}_l = (\mathbb{N}_+, (m, n) \mapsto m)$, $f * \delta_1 = f$ for all
$f \in \ell^1(\mathbb{N}_l)$, so the unweighted $\ell^1$-norm $\|\cdot\|_1$ is regular. -/
theorem example5_constOne_leftZeroPNat_regularNormedAlgebra :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ (fun _ : LeftZeroPNat ↦ 1)
        (IsSemigroupWeight.one LeftZeroPNat)) := by
  let w₁ : LeftZeroPNat → ℝ := fun _ ↦ 1
  have hw₁ : IsSemigroupWeight w₁ := IsSemigroupWeight.one LeftZeroPNat
  let A := WeightedSemigroupAlgebra ℂ w₁ hw₁
  rw [regularNormedAlgebra_iff_opNorm_mul_eq_norm]
  intro f
  let d₁ : A := WeightedSemigroupAlgebra.single ⟨1⟩ 1
  have hd₁_norm : ‖d₁‖ = 1 := by
    dsimp only [d₁]
    rw [WeightedSemigroupAlgebra.norm_single]
    simp [w₁]
  have hmul_eq : f * d₁ = f := by
    have hsum : HasSum (fun m : LeftZeroPNat ↦ (WeightedSemigroupAlgebra.single m (f.ofConv m) : A))
        f :=
      WeightedSemigroupAlgebra.hasSum_single f
    let mulR : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip d₁
    have hmul_sum : HasSum
        (fun m : LeftZeroPNat ↦ (WeightedSemigroupAlgebra.single m (f.ofConv m) : A) * d₁)
        (f * d₁) :=
      hsum.map mulR mulR.continuous
    have hterm :
        (fun m : LeftZeroPNat ↦ (WeightedSemigroupAlgebra.single m (f.ofConv m) : A) * d₁) =
        (fun m : LeftZeroPNat ↦ (WeightedSemigroupAlgebra.single m (f.ofConv m) : A)) := by
      funext m
      dsimp only [d₁]
      rw [WeightedSemigroupAlgebra.single_mul_single, LeftZeroPNat.mul_apply, mul_one]
    rw [hterm] at hmul_sum
    exact hmul_sum.unique hsum
  refine le_antisymm
    ((ContinuousLinearMap.mul ℂ A f).opNorm_le_bound (norm_nonneg f)
      fun x ↦ norm_mul_le f x) ?_
  have hle := (ContinuousLinearMap.mul ℂ A f).le_opNorm d₁
  change ‖f * d₁‖ ≤ ‖ContinuousLinearMap.mul ℂ A f‖ * ‖d₁‖ at hle
  rwa [hmul_eq, hd₁_norm, mul_one] at hle

end Example5

end Papers.arxiv_2103_14478
