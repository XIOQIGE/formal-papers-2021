module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03057.CantorPartition
public import Papers.arxiv_2108_03057.QuantitativeInvariants

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Compactness.Compact

/-!
# Finite-Dimensional Lifting and Dual Right Inverse over the Cantor Set

This module formalizes the first half of Step 1 in the proof of Theorem A (`Thm:B`) of Chen,
Kania, and Ruan (`arXiv:2108.03057`, Section 3, lines 240–310):
1. The canonical linear isometric embedding of
   $Z = (\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1}$ into
   $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$ and the resulting bound
   $\alpha_Z(X) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$.
2. The norm-one operator $T : Z \toL[\mathbb{R}] C(\Delta, \mathbb{R})$ mapping the standard
   basis of $\ell_\infty^{2^n}$ to the dyadic clopen indicators $(g_{n,i})_{i=0}^{2^n-1}$.
3. Claim 1 (`claim1_finiteDim_lift`): lifting any bounded linear operator
   $S : W \toL[\mathbb{R}] C(\Delta, \mathbb{R})$ on a finite-dimensional normed space $W$ through
   $T$ up to arbitrarily small error $\varepsilon > 0$ using an Auerbach basis of $W$.
4. Construction of a weak*-cluster-point operator $S : Z^* \toL[\mathbb{R}] C(\Delta)^*$ with
   $\|S\| \le (1 + \varepsilon)^2$ and $S T^* = I_{C(\Delta)^*}$ via the finite-rank
   conditional-expectation operators $E_n$ on $C(\Delta, \mathbb{R})$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03057.dyadicSumToEll1EllInftySum`: the linear isometric embedding
  $(\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1} \hookrightarrow
  (\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$.
- `Papers.arxiv_2108_03057.alpha_dyadic_le_alpha_ell1`: the inequality
  $\alpha_Z(X) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$.
- `Papers.arxiv_2108_03057.dyadicToCantorOp`: the norm-one operator
  $T : Z \toL[\mathbb{R}] C(\mathrm{cantorSet}, \mathbb{R})$.
- `Papers.arxiv_2108_03057.claim1_finiteDim_lift`: finite-dimensional lifting through
  `dyadicToCantorOp` (Claim 1).
- `Papers.arxiv_2108_03057.exists_dual_rightInverse_dyadicToCantor`: existence of a bounded
  right inverse $S$ to $T^*$ with $\|S\| \le (1 + \varepsilon)^2$.

## Source correspondence

- `main.tex` (Section 3, lines 240–310): isometric embedding of
  $Z$, definition and norm of $T$, Claim 1, and weak*-cluster-point right inverse $S$ of $T^*$.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSetLifting : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-- Local normed group instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instNormedAddCommGroupDyadicSum :
    NormedAddCommGroup DyadicEll1EllInftySum :=
  lp.normedAddCommGroup

/-- Local normed space instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instNormedSpaceDyadicSum :
    NormedSpace ℝ DyadicEll1EllInftySum :=
  lp.instNormedSpace

/-- Local additive group instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instAddCommGroupDyadicSum : AddCommGroup DyadicEll1EllInftySum :=
  instNormedAddCommGroupDyadicSum.toAddCommGroup

/-- Local additive commutative monoid instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instAddCommMonoidDyadicSum : AddCommMonoid DyadicEll1EllInftySum :=
  instNormedAddCommGroupDyadicSum.toAddCommMonoid

/-- Local additive monoid instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instAddMonoidDyadicSum : AddMonoid DyadicEll1EllInftySum :=
  instNormedAddCommGroupDyadicSum.toAddMonoid

/-- Local module instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instModuleDyadicSum : Module ℝ DyadicEll1EllInftySum :=
  instNormedSpaceDyadicSum.toModule

/-- Local scalar multiplication instance on `DyadicEll1EllInftySum`. -/
noncomputable local instance instSMulDyadicSum : SMul ℝ DyadicEll1EllInftySum :=
  instModuleDyadicSum.toSMul

/-- Local seminormed group instance on `StrongDual ℝ DyadicEll1EllInftySum`. -/
noncomputable local instance instSeminormedAddCommGroupDualDyadic :
    SeminormedAddCommGroup (StrongDual ℝ DyadicEll1EllInftySum) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

/-- Local normed space instance on `StrongDual ℝ DyadicEll1EllInftySum`. -/
noncomputable local instance instNormedSpaceDualDyadic :
    NormedSpace ℝ (StrongDual ℝ DyadicEll1EllInftySum) :=
  ContinuousLinearMap.toNormedSpace

/-- Local normed group instance on `Ell1EllInftySum`. -/
noncomputable local instance instNormedAddCommGroupEll1Sum :
    NormedAddCommGroup Ell1EllInftySum :=
  lp.normedAddCommGroup

/-- Local normed space instance on `Ell1EllInftySum`. -/
noncomputable local instance instNormedSpaceEll1Sum :
    NormedSpace ℝ Ell1EllInftySum :=
  lp.instNormedSpace

/-- Local additive group instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddCommGroupEll1Sum : AddCommGroup Ell1EllInftySum :=
  instNormedAddCommGroupEll1Sum.toAddCommGroup

/-- Local additive commutative monoid instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddCommMonoidEll1Sum : AddCommMonoid Ell1EllInftySum :=
  instNormedAddCommGroupEll1Sum.toAddCommMonoid

/-- Local additive monoid instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddMonoidEll1Sum : AddMonoid Ell1EllInftySum :=
  instNormedAddCommGroupEll1Sum.toAddMonoid

/-- Local module instance on `Ell1EllInftySum`. -/
noncomputable local instance instModuleEll1Sum : Module ℝ Ell1EllInftySum :=
  instNormedSpaceEll1Sum.toModule

/-- Local scalar multiplication instance on `Ell1EllInftySum`. -/
noncomputable local instance instSMulEll1Sum : SMul ℝ Ell1EllInftySum :=
  instModuleEll1Sum.toSMul

/-! ### 1. Isometric embedding of $Z = (\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1}$ -/

section DyadicEmbedding

/-- Dimension-cast map between finite $\ell_\infty$ spaces of equal dimension. -/
noncomputable def castLinfty (m k : ℕ) (hmk : m = k)
    (v : lp (fun _ : Fin k ↦ ℝ) ⊤) : lp (fun _ : Fin m ↦ ℝ) ⊤ where
  val := fun i ↦ v ⟨i.1, hmk ▸ i.2⟩
  property := memℓp_infty_iff.mpr (Set.finite_range _).bddAbove

private lemma castLinfty_add (m k : ℕ) (hmk : m = k)
    (u v : lp (fun _ : Fin k ↦ ℝ) ⊤) :
    castLinfty m k hmk (u + v) = castLinfty m k hmk u + castLinfty m k hmk v := by
  ext i
  rfl

private lemma castLinfty_smul (m k : ℕ) (hmk : m = k) (c : ℝ)
    (v : lp (fun _ : Fin k ↦ ℝ) ⊤) :
    castLinfty m k hmk (c • v) = c • castLinfty m k hmk v := by
  ext i
  rfl

private lemma norm_castLinfty (m k : ℕ) (hmk : m = k)
    (v : lp (fun _ : Fin k ↦ ℝ) ⊤) :
    ‖castLinfty m k hmk v‖ = ‖v‖ := by
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (norm_nonneg v) fun i ↦ ?_
    exact lp.norm_apply_le_norm (p := ⊤) (by simp) v ⟨i.1, hmk ▸ i.2⟩
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun j ↦ ?_
    let i : Fin m := ⟨j.1, hmk.symm ▸ j.2⟩
    have hv : castLinfty m k hmk v i = v j := rfl
    rw [← hv]
    exact lp.norm_apply_le_norm (p := ⊤) (by simp) (castLinfty m k hmk v) i

private lemma dyadic_component_congr (z : DyadicEll1EllInftySum) (m k n : ℕ)
    (hkn : k = n) (hmk : m = 2 ^ k) (hmn : m = 2 ^ n) :
    castLinfty m (2 ^ k) hmk (z k) = castLinfty m (2 ^ n) hmn (z n) := by
  subst hkn
  rfl

/-- Index map $n \mapsto 2^n - 1$ embedding $\mathbb{N}$ into $\mathbb{N}$. -/
def dyadicIdx (n : ℕ) : ℕ :=
  2 ^ n - 1

/-- Successor identity `(2 ^ n - 1) + 1 = 2 ^ n`. -/
theorem dyadicIdx_succ (n : ℕ) : dyadicIdx n + 1 = 2 ^ n := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  dsimp [dyadicIdx]
  omega

private lemma dyadicIdx_injective : Function.Injective dyadicIdx := by
  intro a b hab
  have h1 : dyadicIdx a + 1 = dyadicIdx b + 1 := congrArg (· + 1) hab
  rw [dyadicIdx_succ, dyadicIdx_succ] at h1
  exact Nat.pow_right_injective (by omega) h1

/-- Coordinatewise placement of `z : DyadicEll1EllInftySum` into the `m`-th summand
$\ell_\infty^{m+1}$ at indices $m = 2^n - 1$ and $0$ elsewhere. -/
noncomputable def dyadicEmbedRaw (z : DyadicEll1EllInftySum) (m : ℕ) :
    lp (fun _ : Fin (m + 1) ↦ ℝ) ⊤ := by
  classical
  exact if h : ∃ n : ℕ, dyadicIdx n = m then
    castLinfty (m + 1) (2 ^ h.choose)
      (calc m + 1 = dyadicIdx h.choose + 1 := congrArg (· + 1) h.choose_spec.symm
        _ = 2 ^ h.choose := dyadicIdx_succ h.choose)
      (z h.choose)
  else 0

private lemma dyadicEmbedRaw_apply_dyadicIdx (z : DyadicEll1EllInftySum) (n : ℕ) :
    dyadicEmbedRaw z (dyadicIdx n) =
      castLinfty (dyadicIdx n + 1) (2 ^ n) (dyadicIdx_succ n) (z n) := by
  classical
  simp only [dyadicEmbedRaw]
  split_ifs with h
  · exact dyadic_component_congr z (dyadicIdx n + 1) h.choose n
      (dyadicIdx_injective h.choose_spec) _ (dyadicIdx_succ n)
  · exact False.elim (h ⟨n, rfl⟩)

private lemma dyadicEmbedRaw_apply_of_not_range (z : DyadicEll1EllInftySum) {m : ℕ}
    (hm : m ∉ Set.range dyadicIdx) :
    dyadicEmbedRaw z m = 0 := by
  classical
  simp only [Set.mem_range] at hm
  simp only [dyadicEmbedRaw]
  split_ifs
  rfl

/-- $\ell_1$-summability of the component norms of `dyadicEmbedRaw z`. -/
theorem hasSum_norm_dyadicEmbedRaw (z : DyadicEll1EllInftySum) :
    HasSum (fun m : ℕ ↦ ‖dyadicEmbedRaw z m‖ ^ (1 : ℝ≥0∞).toReal)
      (‖z‖ ^ (1 : ℝ≥0∞).toReal) := by
  rw [← dyadicIdx_injective.hasSum_iff]
  · dsimp only [Function.comp_def]
    have hcongr : (fun n : ℕ ↦ ‖dyadicEmbedRaw z (dyadicIdx n)‖ ^ (1 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ ‖z n‖ ^ (1 : ℝ≥0∞).toReal := by
      ext n
      rw [dyadicEmbedRaw_apply_dyadicIdx, norm_castLinfty]
    rw [hcongr]
    exact lp.hasSum_norm (p := 1) (by simp) z
  · intro m hm
    rw [dyadicEmbedRaw_apply_of_not_range z hm, norm_zero, ENNReal.toReal_one,
      Real.zero_rpow one_ne_zero]

/-- The canonical linear isometric embedding
$(\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1} \hookrightarrow
(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$ sending the $n$-th summand $\ell_\infty^{2^n}$
to coordinate $m = 2^n - 1$ (since $(2^n - 1) + 1 = 2^n$) and zero elsewhere. -/
noncomputable def dyadicSumToEll1EllInftySum :
    DyadicEll1EllInftySum →ₗᵢ[ℝ] Ell1EllInftySum where
  toFun z := ⟨dyadicEmbedRaw z, memℓp_gen (hasSum_norm_dyadicEmbedRaw z).summable⟩
  map_add' z₁ z₂ := by
    classical
    ext m i
    change dyadicEmbedRaw (z₁ + z₂) m i =
      dyadicEmbedRaw z₁ m i + dyadicEmbedRaw z₂ m i
    simp only [dyadicEmbedRaw]
    split_ifs with h
    · rw [lp.coeFn_add, Pi.add_apply, castLinfty_add, lp.coeFn_add, Pi.add_apply]
    · simp
  map_smul' c z := by
    classical
    ext m i
    change dyadicEmbedRaw (c • z) m i = c * dyadicEmbedRaw z m i
    simp only [dyadicEmbedRaw]
    split_ifs with h
    · rw [lp.coeFn_smul, Pi.smul_apply, castLinfty_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
    · simp
  norm_map' z := by
    change ‖(⟨dyadicEmbedRaw z, memℓp_gen (hasSum_norm_dyadicEmbedRaw z).summable⟩ :
      Ell1EllInftySum)‖ = ‖z‖
    have h1 := lp.hasSum_norm (p := 1) (by simp)
      (⟨dyadicEmbedRaw z, memℓp_gen (hasSum_norm_dyadicEmbedRaw z).summable⟩ : Ell1EllInftySum)
    have h2 := hasSum_norm_dyadicEmbedRaw z
    have heq : ‖(⟨dyadicEmbedRaw z, memℓp_gen (hasSum_norm_dyadicEmbedRaw z).summable⟩ :
        Ell1EllInftySum)‖ ^ (1 : ℝ≥0∞).toReal = ‖z‖ ^ (1 : ℝ≥0∞).toReal :=
      h1.unique h2
    simpa only [ENNReal.toReal_one, Real.rpow_one] using heq

/-- Value of `dyadicSumToEll1EllInftySum z` at coordinate `2 ^ n - 1`. -/
@[simp]
theorem dyadicSumToEll1EllInftySum_apply_two_pow_sub_one (z : DyadicEll1EllInftySum) (n : ℕ)
    (i : Fin (2 ^ n)) :
    dyadicSumToEll1EllInftySum z (2 ^ n - 1)
        ⟨i.1, by have := dyadicIdx_succ n; dsimp [dyadicIdx] at this; omega⟩ =
      z n i := by
  change dyadicEmbedRaw z (dyadicIdx n) _ = z n i
  rw [dyadicEmbedRaw_apply_dyadicIdx]
  rfl

/-- `dyadicSumToEll1EllInftySum z` vanishes at indices not of the form `2 ^ n - 1`. -/
theorem dyadicSumToEll1EllInftySum_apply_of_not_exists (z : DyadicEll1EllInftySum) {m : ℕ}
    (hm : ∀ n : ℕ, 2 ^ n - 1 ≠ m) :
    dyadicSumToEll1EllInftySum z m = 0 := by
  change dyadicEmbedRaw z m = 0
  apply dyadicEmbedRaw_apply_of_not_range
  rintro ⟨n, hn⟩
  exact hm n hn

/-- Inequality $\alpha_Z(X) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$
induced by the linear isometric embedding `dyadicSumToEll1EllInftySum`. -/
theorem alpha_dyadic_le_alpha_ell1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    alpha DyadicEll1EllInftySum X ≤ alpha Ell1EllInftySum X :=
  alpha_le_of_linearIsometry dyadicSumToEll1EllInftySum

end DyadicEmbedding

/-! ### 2. The canonical norm-one operator $T : Z \toL[\mathbb{R}] C(\Delta, \mathbb{R})$ -/

section DyadicToCantor

private lemma summable_linftyToCantor (z : DyadicEll1EllInftySum) :
    Summable (fun n : ℕ ↦ linftyToCantor n (z n)) := by
  refine Summable.of_norm ?_
  have hz : Summable (fun n : ℕ ↦ ‖z n‖ ^ (1 : ℝ≥0∞).toReal) :=
    (lp.memℓp z).summable (by simp)
  simpa only [ENNReal.toReal_one, Real.rpow_one, (linftyToCantor _).norm_map] using hz

/-- Operator norm bound `‖∑' n, linftyToCantor n (z n)‖ ≤ 1 * ‖z‖`. -/
theorem norm_tsum_linftyToCantor_le (z : DyadicEll1EllInftySum) :
    ‖∑' n : ℕ, linftyToCantor n (z n)‖ ≤ 1 * ‖z‖ := by
  rw [one_mul]
  have hnorm : Summable (fun n : ℕ ↦ ‖linftyToCantor n (z n)‖) := by
    have hz : Summable (fun n : ℕ ↦ ‖z n‖ ^ (1 : ℝ≥0∞).toReal) :=
      (lp.memℓp z).summable (by simp)
    simpa only [ENNReal.toReal_one, Real.rpow_one, (linftyToCantor _).norm_map] using hz
  calc ‖∑' n : ℕ, linftyToCantor n (z n)‖
      ≤ ∑' n : ℕ, ‖linftyToCantor n (z n)‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, ‖z n‖ := by
        simp only [(linftyToCantor _).norm_map]
    _ = ‖z‖ := by
        have hlp := lp.norm_eq_tsum_rpow (p := 1) (by simp) z
        simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using hlp.symm

/-- The canonical norm-one bounded linear operator
$T : (\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1} \toL[\mathbb{R}]
C(\mathrm{cantorSet}, \mathbb{R})$ defined by $T z = \sum_{n=0}^\infty T_n(z_n)$ where
$T_n : \ell_\infty^{2^n} \hookrightarrow C(\mathrm{cantorSet}, \mathbb{R})$ sends the standard
basis to $(g_{n,i})_{i=0}^{2^n-1}$. -/
noncomputable def dyadicToCantorOp :
    DyadicEll1EllInftySum →L[ℝ] C(cantorSet, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∑' n : ℕ, linftyToCantor n (z n)
      map_add' := fun z₁ z₂ ↦ by
        have h1 := summable_linftyToCantor z₁
        have h2 := summable_linftyToCantor z₂
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
        exact h1.tsum_add h2
      map_smul' := fun c z ↦ by
        have h : (fun n : ℕ ↦ linftyToCantor n ((c • z) n)) =
            fun n : ℕ ↦ c • linftyToCantor n (z n) := by
          ext n
          rw [lp.coeFn_smul, Pi.smul_apply, map_smul]
        rw [RingHom.id_apply, h]
        exact (summable_linftyToCantor z).tsum_const_smul c }
    1
    norm_tsum_linftyToCantor_le

/-- Evaluation formula for `dyadicToCantorOp`. -/
theorem dyadicToCantorOp_apply (z : DyadicEll1EllInftySum) :
    dyadicToCantorOp z = ∑' n : ℕ, linftyToCantor n (z n) :=
  rfl

/-- `dyadicToCantorOp` acts on a single summand `lp.single 1 n t` as `linftyToCantor n t`. -/
@[simp]
theorem dyadicToCantorOp_single (n : ℕ) (t : lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤) :
    dyadicToCantorOp (lp.single 1 n t) = linftyToCantor n t := by
  rw [dyadicToCantorOp_apply, tsum_eq_single n]
  · simp
  · intro k hkn
    simp [hkn]

/-- Upper bound `‖dyadicToCantorOp‖ ≤ 1`. -/
theorem norm_dyadicToCantorOp_le : ‖dyadicToCantorOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Exact operator norm `‖dyadicToCantorOp‖ = 1`. -/
theorem norm_dyadicToCantorOp : ‖dyadicToCantorOp‖ = 1 := by
  refine le_antisymm norm_dyadicToCantorOp_le ?_
  let t₀ : lp (fun _ : Fin (2 ^ 0) ↦ ℝ) ⊤ :=
    ⟨fun _ ↦ 1, memℓp_infty_iff.mpr (Set.finite_range _).bddAbove⟩
  have ht₀_norm : ‖t₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
      change ‖(1 : ℝ)‖ ≤ 1
      simp
    · have h1 := lp.norm_apply_le_norm (p := ⊤) (by simp) t₀ ⟨0, by norm_num⟩
      change ‖(1 : ℝ)‖ ≤ ‖t₀‖ at h1
      simpa using h1
  let z₀ : DyadicEll1EllInftySum := lp.single 1 0 t₀
  have hz₀_norm : ‖z₀‖ = 1 := by
    change ‖lp.single (E := fun m ↦ lp (fun _ : Fin (2 ^ m) ↦ ℝ) ⊤) 1 0 t₀‖ = 1
    rw [lp.norm_single (E := fun m ↦ lp (fun _ : Fin (2 ^ m) ↦ ℝ) ⊤)
      (zero_lt_one : (0 : ℝ≥0∞) < 1) 0 t₀, ht₀_norm]
  have hTz₀ : ‖dyadicToCantorOp z₀‖ = 1 := by
    rw [dyadicToCantorOp_single, (linftyToCantor 0).norm_map, ht₀_norm]
  calc (1 : ℝ) = ‖dyadicToCantorOp z₀‖ := hTz₀.symm
    _ ≤ ‖dyadicToCantorOp‖ * ‖z₀‖ := dyadicToCantorOp.le_opNorm z₀
    _ = ‖dyadicToCantorOp‖ := by rw [hz₀_norm, mul_one]

end DyadicToCantor

/-! ### 3. Claim 1: Finite-dimensional lifting through $T$ -/

section ClaimOne

private def parentIdx (m n : ℕ) (hmn : m ≤ n) (j : Fin (2 ^ n)) : Fin (2 ^ m) :=
  ⟨j.1 / 2 ^ (n - m), by
    have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    exact Nat.div_lt_of_lt_mul (hpow ▸ j.2)⟩

private lemma cantorClopen_subset_parentIdx (m n : ℕ) (hmn : m ≤ n) (j : Fin (2 ^ n)) :
    cantorClopen n j ⊆ cantorClopen m (parentIdx m n hmn j) := by
  refine cantorClopen_mono (a := ⟨n, j⟩) (b := ⟨m, parentIdx m n hmn j⟩) ?_
  refine ⟨hmn, Nat.mul_div_le j.1 (2 ^ (n - m)), ?_⟩
  have hpos : 0 < 2 ^ (n - m) := Nat.two_pow_pos _
  have hlt : j.1 < 2 ^ (n - m) * (j.1 / 2 ^ (n - m) + 1) :=
    Nat.lt_mul_div_succ j.1 hpos
  have hprod_pos : 1 ≤ 2 ^ (n - m) * (j.1 / 2 ^ (n - m) + 1) :=
    Nat.mul_pos (Nat.one_le_two_pow) (Nat.succ_pos _)
  dsimp only [parentIdx]
  omega

private lemma sum_cantorIndicator_lift {m n : ℕ} (hmn : m ≤ n) (t : Fin (2 ^ m) → ℝ) :
    (∑ i : Fin (2 ^ m), t i • cantorIndicator m i) =
      ∑ j : Fin (2 ^ n), t (parentIdx m n hmn j) • cantorIndicator n j := by
  ext x
  obtain ⟨j₀, hj₀⟩ := exists_mem_cantorClopen n x
  have hi₀ : x ∈ cantorClopen m (parentIdx m n hmn j₀) :=
    cantorClopen_subset_parentIdx m n hmn j₀ hj₀
  rw [sum_cantorIndicator_apply_of_mem t hi₀,
    sum_cantorIndicator_apply_of_mem (fun j ↦ t (parentIdx m n hmn j)) hj₀]

/-- **Claim 1** (`main.tex`, lines 254–287): for every finite-dimensional normed space `W`, every
bounded linear operator `S : W →L[ℝ] C(cantorSet, ℝ)`, and every `ε > 0`, there exists a bounded
linear lift `S_hat : W →L[ℝ] DyadicEll1EllInftySum` such that `‖S_hat‖ ≤ (1 + ε) * ‖S‖` and
`‖S - dyadicToCantorOp.comp S_hat‖ ≤ ε`. -/
theorem claim1_finiteDim_lift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (S : W →L[ℝ] C(cantorSet, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S_hat : W →L[ℝ] DyadicEll1EllInftySum,
      ‖S_hat‖ ≤ (1 + ε) * ‖S‖ ∧ ‖S - dyadicToCantorOp.comp S_hat‖ ≤ ε := by
  set N := Module.finrank ℝ W
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · have : Subsingleton W := Module.finrank_zero_iff.mp hN0
    have hS0 : S = 0 := by
      ext w
      simp [Subsingleton.elim w 0]
    refine ⟨0, ?_, ?_⟩
    · rw [norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg S)
    · rw [hS0]
      simpa using hε.le
  · rcases eq_or_ne ‖S‖ 0 with hS0 | hSne
    · have hS_eq : S = 0 :=
        (norm_le_zero_iff (E := W →L[ℝ] C(cantorSet, ℝ))).mp hS0.le
      refine ⟨0, ?_, ?_⟩
      · rw [norm_zero, hS0, mul_zero]
      · rw [hS_eq, ContinuousLinearMap.comp_zero, sub_zero, norm_zero]
        exact hε.le
    · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hS_pos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hSne)
      obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := ℝ) (E := W)
      let δ : ℝ := min (ε * ‖S‖ / N) (ε / N)
      have hδ : 0 < δ := lt_min (div_pos (mul_pos hε hS_pos) hN) (div_pos hε hN)
      have hδN_S : δ * N ≤ ε * ‖S‖ := by
        calc δ * N ≤ (ε * ‖S‖ / N) * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN.le
          _ = ε * ‖S‖ := div_mul_cancel₀ _ hN.ne'
      have hδN_ε : δ * N ≤ ε := by
        calc δ * N ≤ (ε / N) * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN.le
          _ = ε := div_mul_cancel₀ _ hN.ne'
      choose n_k t_k ht_k using fun k : Fin N ↦ exists_cantorIndicator_approx (S (b k)) hδ
      let n : ℕ := Finset.univ.sup n_k
      have hn_le : ∀ k : Fin N, n_k k ≤ n := fun k ↦ Finset.le_sup (Finset.mem_univ k)
      let u_k : Fin N → lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤ := fun k ↦
        ⟨fun j ↦ t_k k (parentIdx (n_k k) n (hn_le k) j),
          memℓp_infty_iff.mpr (Set.finite_range _).bddAbove⟩
      have hu_eq : ∀ k : Fin N,
          linftyToCantor n (u_k k) = ∑ i, t_k k i • cantorIndicator (n_k k) i := fun k ↦ by
        rw [linftyToCantor_apply, sum_cantorIndicator_lift (hn_le k) (t_k k)]
      have hu_close : ∀ k : Fin N, ‖S (b k) - linftyToCantor n (u_k k)‖ ≤ δ := fun k ↦ by
        rw [hu_eq k]
        exact (ht_k k).le
      let lsingleN : lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤ →ₗ[ℝ] DyadicEll1EllInftySum :=
        { toFun := lp.single (E := fun m ↦ lp (fun _ : Fin (2 ^ m) ↦ ℝ) ⊤) 1 n
          map_add' := fun a b ↦
            lp.single_add (E := fun m ↦ lp (fun _ : Fin (2 ^ m) ↦ ℝ) ⊤) 1 n a b
          map_smul' := fun c a ↦
            lp.single_smul (E := fun m ↦ lp (fun _ : Fin (2 ^ m) ↦ ℝ) ⊤) 1 n c a }
      let S_hat_lin : W →ₗ[ℝ] DyadicEll1EllInftySum :=
        b.constr ℝ fun k : Fin N ↦ lsingleN (u_k k)
      have hS_hat_apply : ∀ w : W,
          S_hat_lin w = lp.single 1 n (∑ k : Fin N, b.repr w k • u_k k) := by
        intro w
        conv_lhs => rw [← b.sum_repr w]
        rw [map_sum]
        have hterm : ∀ k : Fin N,
            S_hat_lin (b.repr w k • b k) = lsingleN (b.repr w k • u_k k) := by
          intro k
          rw [map_smul, Module.Basis.constr_basis, map_smul]
        simp_rw [hterm]
        rw [← map_sum]
        rfl
      have hTS_hat_apply : ∀ w : W,
          dyadicToCantorOp (S_hat_lin w) = ∑ k : Fin N, b.repr w k • linftyToCantor n (u_k k) := by
        intro w
        rw [hS_hat_apply w, dyadicToCantorOp_single, map_sum]
        simp only [map_smul]
      have hnorm_TS_hat : ∀ w : W, ‖S_hat_lin w‖ = ‖dyadicToCantorOp (S_hat_lin w)‖ := by
        intro w
        rw [hS_hat_apply w, dyadicToCantorOp_single,
          lp.norm_single (E := fun m ↦ lp (fun _ : Fin (2 ^ m) ↦ ℝ) ⊤)
            (zero_lt_one : (0 : ℝ≥0∞) < 1),
          (linftyToCantor n).norm_map]
      have herr_bound : ∀ w : W,
          ‖S w - dyadicToCantorOp (S_hat_lin w)‖ ≤ (δ * N) * ‖w‖ := by
        intro w
        have hSw : S w = ∑ k : Fin N, b.repr w k • S (b k) := by
          conv_lhs => rw [← b.sum_repr w]
          simp only [map_sum, map_smul]
          rfl
        rw [hSw, hTS_hat_apply w, ← Finset.sum_sub_distrib]
        calc ‖∑ k : Fin N, (b.repr w k • S (b k) - b.repr w k • linftyToCantor n (u_k k))‖
            ≤ ∑ k : Fin N, ‖b.repr w k • (S (b k) - linftyToCantor n (u_k k))‖ := by
              simp only [← smul_sub]
              exact norm_sum_le _ _
          _ = ∑ k : Fin N, ‖b.repr w k‖ * ‖S (b k) - linftyToCantor n (u_k k)‖ := by
              simp only [norm_smul]
          _ ≤ ∑ _k : Fin N, ‖w‖ * δ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              exact mul_le_mul (hb.norm_repr_le w k) (hu_close k) (norm_nonneg _) (norm_nonneg w)
          _ = (δ * N) * ‖w‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      let S_hat : W →L[ℝ] DyadicEll1EllInftySum :=
        S_hat_lin.mkContinuous ((1 + ε) * ‖S‖) fun w ↦ by
          rw [hnorm_TS_hat w]
          calc ‖dyadicToCantorOp (S_hat_lin w)‖
              = ‖(dyadicToCantorOp (S_hat_lin w) - S w) + S w‖ := by abel_nf
            _ ≤ ‖dyadicToCantorOp (S_hat_lin w) - S w‖ + ‖S w‖ := norm_add_le _ _
            _ = ‖S w - dyadicToCantorOp (S_hat_lin w)‖ + ‖S w‖ := by rw [norm_sub_rev]
            _ ≤ (δ * N) * ‖w‖ + ‖S‖ * ‖w‖ := add_le_add (herr_bound w) (S.le_opNorm w)
            _ ≤ (ε * ‖S‖) * ‖w‖ + ‖S‖ * ‖w‖ := by gcongr
            _ = (1 + ε) * ‖S‖ * ‖w‖ := by ring
      refine ⟨S_hat, LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w ↦ ?_
      change ‖S w - dyadicToCantorOp (S_hat_lin w)‖ ≤ ε * ‖w‖
      exact (herr_bound w).trans (mul_le_mul_of_nonneg_right hδN_ε (norm_nonneg w))

end ClaimOne

/-! ### 4. Weak*-cluster-point right inverse $S : Z^* \toL[\mathbb{R}] C(\Delta)^*$ -/

section DualRightInverse

/-- Existence of a bounded linear right inverse
$S : Z^* \toL[\mathbb{R}] C(\mathrm{cantorSet}, \mathbb{R})^*$ to $T^*$ with
$\|S\| \le (1 + \varepsilon)^2$ (`main.tex`, lines 289–310). -/
theorem exists_dual_rightInverse_dyadicToCantor {ε : ℝ} (hε : 0 < ε) :
    ∃ S : StrongDual ℝ DyadicEll1EllInftySum →L[ℝ] StrongDual ℝ C(cantorSet, ℝ),
      ‖S‖ ≤ (1 + ε) ^ 2 ∧
      S.comp (ContinuousLinearMap.precomp ℝ dyadicToCantorOp) =
        ContinuousLinearMap.id ℝ (StrongDual ℝ C(cantorSet, ℝ)) := by
  obtain ⟨A, hA_norm, hTA_tendsto⟩ :
      ∃ A : ℕ → C(cantorSet, ℝ) →L[ℝ] DyadicEll1EllInftySum,
        (∀ n : ℕ, ‖A n‖ ≤ 1 + ε) ∧
        (∀ f : C(cantorSet, ℝ),
          Filter.Tendsto (fun n ↦ dyadicToCantorOp (A n f)) Filter.atTop (nhds f)) := by
    have hstep : ∀ n : ℕ, ∃ A_n : C(cantorSet, ℝ) →L[ℝ] DyadicEll1EllInftySum,
        ‖A_n‖ ≤ 1 + ε ∧
        ∀ f : C(cantorSet, ℝ),
          ‖dyadicToCantorOp (A_n f) - f‖ ≤
            (n + 1 : ℝ)⁻¹ * ‖f‖ + ‖cantorApproxOp n f - f‖ := by
      intro n
      have : FiniteDimensional ℝ (LinearMap.range (cantorApproxOp n).toLinearMap) :=
        finiteDimensional_range_cantorApproxOp n
      let ε_n : ℝ := min ε ((n + 1 : ℝ)⁻¹)
      have hε_n : 0 < ε_n := lt_min hε (inv_pos.mpr (Nat.cast_add_one_pos n))
      let inc_n : LinearMap.range (cantorApproxOp n).toLinearMap →L[ℝ] C(cantorSet, ℝ) :=
        (LinearMap.range (cantorApproxOp n).toLinearMap).subtypeL
      obtain ⟨lift, hlift_norm, hlift_err⟩ := claim1_finiteDim_lift inc_n hε_n
      let proj : C(cantorSet, ℝ) →L[ℝ] LinearMap.range (cantorApproxOp n).toLinearMap :=
        (cantorApproxOp n).codRestrict _ fun f ↦ LinearMap.mem_range.mpr ⟨f, rfl⟩
      have hproj_norm : ‖proj‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
        rw [one_mul]
        change ‖cantorApproxOp n f‖ ≤ ‖f‖
        exact ((cantorApproxOp n).le_opNorm f).trans
          (by simpa using mul_le_mul_of_nonneg_right (norm_cantorApproxOp_le n) (norm_nonneg f))
      refine ⟨lift.comp proj, ?_, fun f ↦ ?_⟩
      · calc ‖lift.comp proj‖ ≤ ‖lift‖ * ‖proj‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ((1 + ε_n) * ‖inc_n‖) * 1 :=
              mul_le_mul hlift_norm hproj_norm (norm_nonneg _) (by positivity)
          _ ≤ (1 + ε) * 1 * 1 := by
              gcongr
              · exact min_le_left _ _
              · exact Submodule.norm_subtypeL_le _
          _ = 1 + ε := by ring
      · let D : LinearMap.range (cantorApproxOp n).toLinearMap →L[ℝ] C(cantorSet, ℝ) :=
          inc_n - dyadicToCantorOp.comp lift
        have hsub : dyadicToCantorOp ((lift.comp proj) f) - f =
            -(D (proj f)) + (cantorApproxOp n f - f) := by
          have hproj : (inc_n (proj f) : C(cantorSet, ℝ)) = cantorApproxOp n f := rfl
          rw [← hproj]
          simp only [D, ContinuousLinearMap.comp_apply, sub_apply]
          abel
        have h2 : ‖proj f‖ ≤ ‖f‖ :=
          (proj.le_opNorm f).trans
            (by simpa using mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg f))
        calc ‖dyadicToCantorOp ((lift.comp proj) f) - f‖
            = ‖-(D (proj f)) + (cantorApproxOp n f - f)‖ := by rw [hsub]
          _ ≤ ‖-(D (proj f))‖ + ‖cantorApproxOp n f - f‖ := norm_add_le _ _
          _ = ‖D (proj f)‖ + ‖cantorApproxOp n f - f‖ := by rw [norm_neg]
          _ ≤ ‖D‖ * ‖proj f‖ + ‖cantorApproxOp n f - f‖ :=
              add_le_add_left (D.le_opNorm (proj f)) _
          _ ≤ (n + 1 : ℝ)⁻¹ * ‖f‖ + ‖cantorApproxOp n f - f‖ :=
              add_le_add_left (mul_le_mul (hlift_err.trans (min_le_right _ _)) h2
                (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)) _
    choose A hA_norm hA_err using hstep
    refine ⟨A, hA_norm, fun f ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hA_err n f) ?_
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * ‖f‖) Filter.atTop (nhds (0 * ‖f‖)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const ‖f‖
    have hEn : Filter.Tendsto (fun n : ℕ ↦ ‖cantorApproxOp n f - f‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_cantorApproxOp_apply f)
    simpa using hinv.add hEn
  let K : Set (StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ) :=
    { Φ | ∀ (ψ : StrongDual ℝ DyadicEll1EllInftySum) (f : C(cantorSet, ℝ)),
      Φ ψ f ∈ Set.Icc (-((1 + ε) * ‖ψ‖ * ‖f‖)) ((1 + ε) * ‖ψ‖ * ‖f‖) }
  have hK : IsCompact K :=
    isCompact_pi_infinite fun ψ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  let ΦSeq : ℕ → (StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ) :=
    fun n ψ f ↦ (ContinuousLinearMap.precomp ℝ (A n) ψ) f
  have hΦSeq_mem : ∀ n : ℕ, ΦSeq n ∈ K := by
    intro n ψ f
    have hb : ‖ΦSeq n ψ f‖ ≤ (1 + ε) * ‖ψ‖ * ‖f‖ := by
      simp only [ΦSeq, ContinuousLinearMap.precomp_apply]
      calc ‖ψ (A n f)‖ ≤ ‖ψ‖ * ‖A n f‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * (‖A n‖ * ‖f‖) := mul_le_mul_of_nonneg_left ((A n).le_opNorm f) (norm_nonneg ψ)
        _ ≤ ‖ψ‖ * ((1 + ε) * ‖f‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hA_norm n) (norm_nonneg f)) (norm_nonneg ψ)
        _ = (1 + ε) * ‖ψ‖ * ‖f‖ := by ring
    rw [Real.norm_eq_abs, abs_le] at hb
    exact hb
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_cl⟩ := hK.exists_mapClusterPt (f := Filter.atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hΦSeq_mem))
  have : Filter.NeBot (nhds Φ₀ ⊓ Filter.map ΦSeq Filter.atTop) := hΦ₀_cl
  let U : Ultrafilter (StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ) :=
    Ultrafilter.of (nhds Φ₀ ⊓ Filter.map ΦSeq Filter.atTop)
  have hU_nhds : (U : Filter _) ≤ nhds Φ₀ := (Ultrafilter.of_le _).trans inf_le_left
  have hU_map : (U : Filter _) ≤ Filter.map ΦSeq Filter.atTop :=
    (Ultrafilter.of_le _).trans inf_le_right
  have hev_tendsto : ∀ (ψ : StrongDual ℝ DyadicEll1EllInftySum) (f : C(cantorSet, ℝ)),
      Filter.Tendsto (fun Φ : StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ ↦ Φ ψ f)
        (U : Filter _) (nhds (Φ₀ ψ f)) := fun ψ f ↦
    ((continuous_apply f).comp (continuous_apply ψ)).continuousAt.tendsto.mono_left hU_nhds
  have hΦ₀_bound : ∀ (ψ : StrongDual ℝ DyadicEll1EllInftySum) (f : C(cantorSet, ℝ)),
      ‖Φ₀ ψ f‖ ≤ (1 + ε) * ‖ψ‖ * ‖f‖ := fun ψ f ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact hΦ₀_mem ψ f
  have hΦ₀_add_f : ∀ ψ f₁ f₂, Φ₀ ψ (f₁ + f₂) = Φ₀ ψ f₁ + Φ₀ ψ f₂ := by
    intro ψ f₁ f₂
    have heq : (fun Φ : StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ ↦
          Φ ψ (f₁ + f₂)) =ᶠ[U]
        fun Φ ↦ Φ ψ f₁ + Φ ψ f₂ := by
      refine hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ ?_))
      simp [ΦSeq]
    exact tendsto_nhds_unique (hev_tendsto ψ (f₁ + f₂))
      (((hev_tendsto ψ f₁).add (hev_tendsto ψ f₂)).congr' heq.symm)
  have hΦ₀_smul_f : ∀ ψ (c : ℝ) f, Φ₀ ψ (c • f) = c * Φ₀ ψ f := by
    intro ψ c f
    have heq : (fun Φ : StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ ↦
          Φ ψ (c • f)) =ᶠ[U]
        fun Φ ↦ c * Φ ψ f := by
      refine hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ ?_))
      simp [ΦSeq]
    exact tendsto_nhds_unique (hev_tendsto ψ (c • f))
      (((hev_tendsto ψ f).const_mul c).congr' heq.symm)
  have hΦ₀_add_ψ : ∀ ψ₁ ψ₂ f, Φ₀ (ψ₁ + ψ₂) f = Φ₀ ψ₁ f + Φ₀ ψ₂ f := by
    intro ψ₁ ψ₂ f
    have heq : (fun Φ : StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ ↦
          Φ (ψ₁ + ψ₂) f) =ᶠ[U]
        fun Φ ↦ Φ ψ₁ f + Φ ψ₂ f := by
      refine hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ ?_))
      simp [ΦSeq]
    exact tendsto_nhds_unique (hev_tendsto (ψ₁ + ψ₂) f)
      (((hev_tendsto ψ₁ f).add (hev_tendsto ψ₂ f)).congr' heq.symm)
  have hΦ₀_smul_ψ : ∀ (c : ℝ) ψ f, Φ₀ (c • ψ) f = c * Φ₀ ψ f := by
    intro c ψ f
    have heq : (fun Φ : StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ ↦
          Φ (c • ψ) f) =ᶠ[U]
        fun Φ ↦ c * Φ ψ f := by
      refine hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ ?_))
      simp [ΦSeq]
    exact tendsto_nhds_unique (hev_tendsto (c • ψ) f)
      (((hev_tendsto ψ f).const_mul c).congr' heq.symm)
  let S_raw : StrongDual ℝ DyadicEll1EllInftySum → StrongDual ℝ C(cantorSet, ℝ) := fun ψ ↦
    LinearMap.mkContinuous
      { toFun := Φ₀ ψ
        map_add' := hΦ₀_add_f ψ
        map_smul' := fun c f ↦ by simpa [smul_eq_mul] using hΦ₀_smul_f ψ c f }
      ((1 + ε) * ‖ψ‖)
      (hΦ₀_bound ψ)
  let S : StrongDual ℝ DyadicEll1EllInftySum →L[ℝ] StrongDual ℝ C(cantorSet, ℝ) :=
    LinearMap.mkContinuous
      { toFun := S_raw
        map_add' := fun ψ₁ ψ₂ ↦ by ext f; exact hΦ₀_add_ψ ψ₁ ψ₂ f
        map_smul' := fun c ψ ↦ by ext f; exact hΦ₀_smul_ψ c ψ f }
      (1 + ε)
      fun ψ ↦ LinearMap.mkContinuous_norm_le _ (by positivity) (hΦ₀_bound ψ)
  have hS_norm : ‖S‖ ≤ (1 + ε) ^ 2 := by
    calc ‖S‖ ≤ 1 + ε := LinearMap.mkContinuous_norm_le _ (by linarith) _
      _ = (1 + ε) * 1 := (mul_one _).symm
      _ ≤ (1 + ε) * (1 + ε) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (1 + ε) ^ 2 := (sq (1 + ε)).symm
  refine ⟨S, hS_norm, ?_⟩
  ext μ f
  change Φ₀ (ContinuousLinearMap.precomp ℝ dyadicToCantorOp μ) f = μ f
  have hlim_μ : Filter.Tendsto (fun n : ℕ ↦ μ (dyadicToCantorOp (A n f)))
      Filter.atTop (nhds (μ f)) :=
    (μ.continuous.tendsto f).comp (hTA_tendsto f)
  have hlim_U : Filter.Tendsto
      (fun Φ : StrongDual ℝ DyadicEll1EllInftySum → C(cantorSet, ℝ) → ℝ ↦
        Φ (ContinuousLinearMap.precomp ℝ dyadicToCantorOp μ) f)
      (U : Filter _) (nhds (μ f)) := by
    rw [tendsto_def] at hlim_μ ⊢
    intro s hs
    exact hU_map (Filter.mem_map.mpr (hlim_μ s hs))
  exact tendsto_nhds_unique
    (hev_tendsto (ContinuousLinearMap.precomp ℝ dyadicToCantorOp μ) f) hlim_U

end DualRightInverse

end Papers.arxiv_2108_03057
