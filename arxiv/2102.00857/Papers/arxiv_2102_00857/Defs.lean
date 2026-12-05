module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Core Definitions for Quantifying Properties `(K)` and `(μ^s)`

This module defines the fundamental sequence predicates, Mackey-topology quantities, and
Banach-space invariants studied in Chen, Kania, and Ruan, *Quantifying properties `(K)` and
`(μ^s)`* (`arXiv:2102.00857`):

1. **Subsequences and convex block subsequences**: `Subseq` (`ss`), `ConvexBlockSubseq` (`cbs`),
   weak nullity (`IsWeakNull`), weak* convergence (`IsWeakStarTendsto`, `IsWeakStarNull`), and
   weak* Cauchyness (`IsWeakStarCauchy`).
2. **Cauchyness, Cesàro, and Mackey quantities**: `WeaklyCompactUnitBallFamily` (`ℱ_X`),
   `supEvalOn`, `ca`, `cesaroMean`, `cca`, `caRhoStar` (`ca_{ρ*}`), `alpha` (`α`), `beta` (`β`),
   and `cAlpha` (`cα`).
3. **Space properties and quantitative invariants**: `HasPropertyK`, `HasPropertyMuS`, `K1`, `K2`,
   `K3`, `GQuant` (`G`), `RQuant` (`R`), `muSQuant` (`μ^s`), `bsSetQuant` (`bs(A)`), `bsQuant`
   (`bs(X)`), and `gammaQuant` (`γ_X(A)`).

## Source correspondence

- `main.tex:93-96` (Definition 1.1): `ConvexBlockSubseq`, `HasPropertyK`.
- `main.tex:141` (Definition 1.2): `HasPropertyMuS`.
- `main.tex:155`: `WeaklyCompactUnitBallFamily`, `Subseq`.
- `main.tex:183`: `gammaQuant`.
- `main.tex:190-205`: `ca`, `cesaroMean`, `cca`, `bsSetQuant`.
- `main.tex:213-217`: `caRhoStar`, `alpha`, `beta`.
- `main.tex:252-263` (Definition 3.4): `K1`, `K2`, `K3`.
- `main.tex:375-377` (Definition 4.3): `GQuant`.
- `main.tex:432-434` (Definition 4.6): `RQuant`.
- `main.tex:567-575` (Definition 5.1): `cAlpha`, `muSQuant`.
- `main.tex:596-598` (Definition 5.3): `bsQuant`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

/-! ### Subsequences and Convex Block Subsequences -/

section Subseq

variable {α : Type*}

/-- `Subseq x y` holds when `y` is a subsequence of `x` (`y = x ∘ φ` for some strictly
increasing `φ : ℕ → ℕ`). -/
def Subseq (x y : ℕ → α) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ y = x ∘ φ

/-- Definitional unfolding of `Subseq`. -/
theorem subseq_def (x y : ℕ → α) :
    Subseq x y = ∃ φ : ℕ → ℕ, StrictMono φ ∧ y = x ∘ φ := by rfl

/-- Characterization of `Subseq`. -/
theorem subseq_iff {x y : ℕ → α} :
    Subseq x y ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ y = x ∘ φ := by exact Iff.rfl

/-- Every sequence is a subsequence of itself. -/
theorem Subseq.refl (x : ℕ → α) : Subseq x x :=
  ⟨id, strictMono_id, rfl⟩

/-- Subsequences compose transitively. -/
theorem Subseq.trans {x y z : ℕ → α} (hxy : Subseq x y) (hyz : Subseq y z) : Subseq x z := by
  rcases hxy with ⟨φ, hφ, rfl⟩
  rcases hyz with ⟨ψ, hψ, rfl⟩
  exact ⟨φ ∘ ψ, hφ.comp hψ, rfl⟩

/-- Reindexing by a strictly monotone map yields a subsequence. -/
theorem Subseq.of_strictMono (x : ℕ → α) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Subseq x (x ∘ φ) :=
  ⟨φ, hφ, rfl⟩

/-- Shifted tails `(fun n ↦ x (n + N))` are subsequences of `x`. -/
theorem Subseq.tail (x : ℕ → α) (N : ℕ) : Subseq x (fun n ↦ x (n + N)) :=
  ⟨fun n ↦ n + N, fun _ _ h ↦ Nat.add_lt_add_right h N, rfl⟩

/-- Set membership passes to subsequences. -/
theorem Subseq.forall_mem {x y : ℕ → α} (hxy : Subseq x y) {s : Set α}
    (hx : ∀ n, x n ∈ s) (n : ℕ) : y n ∈ s := by
  rcases hxy with ⟨φ, _, rfl⟩
  exact hx (φ n)

/-- Uniform norm bounds pass to subsequences. -/
theorem Subseq.norm_le {E : Type*} [SeminormedAddCommGroup E] {x y : ℕ → E}
    (hxy : Subseq x y) {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R) (n : ℕ) : ‖y n‖ ≤ R :=
  hxy.forall_mem (s := {v : E | ‖v‖ ≤ R}) hx n

/-- Convergence passes to subsequences. -/
theorem Subseq.tendsto {β : Type*} [TopologicalSpace β] {f : ℕ → β} {g : ℕ → β}
    (hfg : Subseq f g) {l : β} (hf : Tendsto f atTop (𝓝 l)) : Tendsto g atTop (𝓝 l) := by
  rcases hfg with ⟨φ, hφ, rfl⟩
  exact hf.comp hφ.tendsto_atTop

/-- `limsup` of norms on subsequences is bounded above by the parent `limsup`. -/
theorem Subseq.limsup_norm_le {E : Type*} [SeminormedAddCommGroup E] {x y : ℕ → E}
    (hxy : Subseq x y) (hx : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) :
    Filter.limsup (fun n ↦ ‖y n‖) atTop ≤ Filter.limsup (fun n ↦ ‖x n‖) atTop := by
  obtain ⟨M, hM⟩ := hx
  rcases hxy with ⟨φ, hφ, rfl⟩
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine csInf_le_csInf ⟨0, fun b hb ↦ ?_⟩ ⟨M, Eventually.of_forall hM⟩
    (fun a ha ↦ hφ.tendsto_atTop.eventually ha)
  obtain ⟨n, hn⟩ := hb.exists
  exact (norm_nonneg _).trans hn

end Subseq

section ConvexBlockSubseq

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [AddCommMonoid X] [Module 𝕜 X]

/-- `ConvexBlockSubseq 𝕜 x y` holds when `y` is a convex block subsequence of `x`, i.e., there
is a strictly increasing sequence `k : ℕ → ℕ` with `k 0 = 0` and real convex weights `w n`
supported on `Finset.Ico (k n) (k (n + 1))` such that `y n = ∑ i ∈ Ico (k n) (k (n + 1)),
(w n i : 𝕜) • x i`. -/
def ConvexBlockSubseq (x y : ℕ → X) : Prop :=
  ∃ (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ),
    k 0 = 0 ∧ StrictMono k ∧
    (∀ n i, i ∈ Finset.Ico (k n) (k (n + 1)) → 0 ≤ w n i) ∧
    (∀ n, ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i = 1) ∧
    ∀ n, y n = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • x i

/-- Definitional unfolding of `ConvexBlockSubseq`. -/
theorem convexBlockSubseq_def (x y : ℕ → X) :
    ConvexBlockSubseq 𝕜 x y =
      ∃ (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ),
        k 0 = 0 ∧ StrictMono k ∧
        (∀ n i, i ∈ Finset.Ico (k n) (k (n + 1)) → 0 ≤ w n i) ∧
        (∀ n, ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i = 1) ∧
        ∀ n, y n = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • x i := by rfl

/-- Characterization of `ConvexBlockSubseq`. -/
theorem convexBlockSubseq_iff {x y : ℕ → X} :
    ConvexBlockSubseq 𝕜 x y ↔
      ∃ (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ),
        k 0 = 0 ∧ StrictMono k ∧
        (∀ n i, i ∈ Finset.Ico (k n) (k (n + 1)) → 0 ≤ w n i) ∧
        (∀ n, ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i = 1) ∧
        ∀ n, y n = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • x i := by exact Iff.rfl

variable {𝕜}

/-- Every subsequence is a convex block subsequence. -/
theorem Subseq.convexBlockSubseq {x y : ℕ → X} (hxy : Subseq x y) :
    ConvexBlockSubseq 𝕜 x y := by
  rcases hxy with ⟨φ, hφ, rfl⟩
  let k : ℕ → ℕ := Nat.rec 0 (fun n _ ↦ φ n + 1)
  have hk_strict : StrictMono k := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    cases n with
    | zero => simp [k]
    | succ m =>
      change φ m + 1 < φ (m + 1) + 1
      exact Nat.succ_lt_succ (hφ (Nat.lt_succ_self m))
  let w : ℕ → ℕ → ℝ := fun n i ↦ if i = φ n then 1 else 0
  have hmem (n : ℕ) : φ n ∈ Finset.Ico (k n) (k (n + 1)) := by
    rw [Finset.mem_Ico]
    cases n with
    | zero => exact ⟨Nat.zero_le _, Nat.lt_succ_self _⟩
    | succ m =>
      change φ m + 1 ≤ φ (m + 1) ∧ φ (m + 1) < φ (m + 1) + 1
      exact ⟨hφ (Nat.lt_succ_self m), Nat.lt_succ_self _⟩
  refine ⟨k, w, rfl, hk_strict, fun n i _ ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp [w]; split_ifs <;> norm_num
  · simp [w, hmem n]
  · simp [w, hmem n]

/-- Every sequence is a convex block subsequence of itself. -/
theorem ConvexBlockSubseq.refl (x : ℕ → X) : ConvexBlockSubseq 𝕜 x x :=
  (Subseq.refl x).convexBlockSubseq

/-- Transitivity of convex block subsequences. -/
theorem ConvexBlockSubseq.trans {x y z : ℕ → X} (hxy : ConvexBlockSubseq 𝕜 x y)
    (hyz : ConvexBlockSubseq 𝕜 y z) : ConvexBlockSubseq 𝕜 x z := by
  classical
  rcases hxy with ⟨k, w, hk0, hk_strict, hw0, hw1, hy⟩
  rcases hyz with ⟨m, u, hm0, hm_strict, hu0, hu1, hz⟩
  let K : ℕ → ℕ := k ∘ m
  have hK0 : K 0 = 0 := by simp [K, hm0, hk0]
  have hK_strict : StrictMono K := hk_strict.comp hm_strict
  let v : ℕ → ℕ → ℝ := fun n i ↦
    ∑ j ∈ Finset.Ico (m n) (m (n + 1)),
      if i ∈ Finset.Ico (k j) (k (j + 1)) then u n j * w j i else 0
  have hbiUnion (n : ℕ) : (Finset.Ico (m n) (m (n + 1))).biUnion
      (fun j ↦ Finset.Ico (k j) (k (j + 1))) = Finset.Ico (K n) (K (n + 1)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_Ico, K]
    constructor
    · rintro ⟨j, ⟨hjl, hjr⟩, hil, hir⟩
      exact ⟨(hk_strict.monotone hjl).trans hil,
        hir.trans_le (hk_strict.monotone (Nat.succ_le_of_lt hjr))⟩
    · rintro ⟨hil, hir⟩
      have hex : ∃ j, m n ≤ j ∧ j < m (n + 1) ∧ k j ≤ i ∧ i < k (j + 1) := by
        have hlt_mn : m n < m (n + 1) := hm_strict (Nat.lt_succ_self n)
        have : ∀ b, m n ≤ b → k (m n) ≤ i → i < k b →
            ∃ j, m n ≤ j ∧ j < b ∧ k j ≤ i ∧ i < k (j + 1) := by
          intro b hmb hkl hkr
          induction b, hmb using Nat.le_induction with
          | base => exact absurd (hkl.trans_lt hkr) (lt_irrefl _)
          | succ b hmb ih =>
            by_cases hib : i < k b
            · obtain ⟨j, h1, h2, h3, h4⟩ := ih hib
              exact ⟨j, h1, h2.trans (Nat.lt_succ_self b), h3, h4⟩
            · exact ⟨b, hmb, Nat.lt_succ_self b, not_lt.mp hib, hkr⟩
        exact this (m (n + 1)) hlt_mn.le hil hir
      exact hex.imp fun j ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨K, v, hK0, hK_strict, fun n i _ ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · refine Finset.sum_nonneg fun j hj ↦ ?_
    split_ifs with hi
    · exact mul_nonneg (hu0 n j hj) (hw0 j i hi)
    · exact le_rfl
  · simp only [v]
    rw [Finset.sum_comm]
    have hswap (j : ℕ) (hj : j ∈ Finset.Ico (m n) (m (n + 1))) :
        ∑ i ∈ Finset.Ico (K n) (K (n + 1)),
            (if i ∈ Finset.Ico (k j) (k (j + 1)) then u n j * w j i else 0) =
          u n j := by
      have hsub : Finset.Ico (k j) (k (j + 1)) ⊆ Finset.Ico (K n) (K (n + 1)) := by
        rw [← hbiUnion n]
        exact Finset.subset_biUnion_of_mem (fun j ↦ Finset.Ico (k j) (k (j + 1))) hj
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        ← Finset.mul_sum, hw1 j, mul_one]
    rw [Finset.sum_congr rfl hswap, hu1 n]
  · rw [hz n]
    simp_rw [hy]
    calc
      ∑ j ∈ Finset.Ico (m n) (m (n + 1)),
          (u n j : 𝕜) • ∑ i ∈ Finset.Ico (k j) (k (j + 1)), (w j i : 𝕜) • x i
        = ∑ j ∈ Finset.Ico (m n) (m (n + 1)),
            ∑ i ∈ Finset.Ico (k j) (k (j + 1)), ((u n j * w j i : ℝ) : 𝕜) • x i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← RCLike.ofReal_mul]
      _ = ∑ j ∈ Finset.Ico (m n) (m (n + 1)),
            ∑ i ∈ Finset.Ico (K n) (K (n + 1)),
              (if i ∈ Finset.Ico (k j) (k (j + 1)) then
                ((u n j * w j i : ℝ) : 𝕜) • x i else 0) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hsub : Finset.Ico (k j) (k (j + 1)) ⊆ Finset.Ico (K n) (K (n + 1)) := by
            rw [← hbiUnion n]
            exact Finset.subset_biUnion_of_mem (fun j ↦ Finset.Ico (k j) (k (j + 1))) hj
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      _ = ∑ i ∈ Finset.Ico (K n) (K (n + 1)), (v n i : 𝕜) • x i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [v, map_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp

/-- Linear maps preserve convex block subsequences. -/
theorem ConvexBlockSubseq.map_linear {Y : Type*} [AddCommMonoid Y] [Module 𝕜 Y]
    (T : X →ₗ[𝕜] Y) {x y : ℕ → X} (hxy : ConvexBlockSubseq 𝕜 x y) :
    ConvexBlockSubseq 𝕜 (T ∘ x) (T ∘ y) := by
  rcases hxy with ⟨k, w, hk0, hk_strict, hw0, hw1, hy⟩
  refine ⟨k, w, hk0, hk_strict, hw0, hw1, fun n ↦ ?_⟩
  simp [Function.comp_apply, hy n, map_sum, map_smul]

/-- A shifted tail of a convex block subsequence starting at `N` is a convex block subsequence
of the original sequence. -/
theorem ConvexBlockSubseq.tail {x y : ℕ → X} (hxy : ConvexBlockSubseq 𝕜 x y) (N : ℕ) :
    ConvexBlockSubseq 𝕜 x (fun n ↦ y (n + N)) :=
  hxy.trans (Subseq.tail y N).convexBlockSubseq

end ConvexBlockSubseq

section ConvexBlockSubseqNorm

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- Uniform norm bounds pass to convex block subsequences. -/
theorem ConvexBlockSubseq.norm_le [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {x y : ℕ → X} (hxy : ConvexBlockSubseq 𝕜 x y) {R : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ R) (n : ℕ) : ‖y n‖ ≤ R := by
  rcases hxy with ⟨k, w, _, _, hw0, hw1, hy⟩
  rw [hy n]
  calc
    ‖∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • x i‖
      ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), ‖(w n i : 𝕜) • x i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * R := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hw0 n i hi)]
        exact mul_le_mul_of_nonneg_left (hx i) (hw0 n i hi)
    _ = (∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i) * R := (Finset.sum_mul _ _ _).symm
    _ = R := by rw [hw1 n, one_mul]

/-- Subtracting a constant preserves convex block subsequences. -/
theorem ConvexBlockSubseq.sub_const [AddCommGroup X] [Module 𝕜 X]
    {x y : ℕ → X} (hxy : ConvexBlockSubseq 𝕜 x y) (c : X) :
    ConvexBlockSubseq 𝕜 (fun n ↦ x n - c) (fun n ↦ y n - c) := by
  rcases hxy with ⟨k, w, hk0, hk_strict, hw0, hw1, hy⟩
  refine ⟨k, w, hk0, hk_strict, hw0, hw1, fun n ↦ ?_⟩
  calc
    y n - c
      = (∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • x i) -
          (((1 : ℝ) : 𝕜) • c) := by rw [hy n, RCLike.ofReal_one, one_smul]
    _ = (∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • x i) -
          (∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • c) := by
        rw [← Finset.sum_smul, ← map_sum, hw1 n]
    _ = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • (x i - c) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_sub]

/-- Scalar multiplication commutes with convex block subsequences. -/
theorem ConvexBlockSubseq.smul [AddCommGroup X] [Module 𝕜 X]
    {x y : ℕ → X} (hxy : ConvexBlockSubseq 𝕜 x y) (c : 𝕜) :
    ConvexBlockSubseq 𝕜 (fun n ↦ c • x n) (fun n ↦ c • y n) := by
  rcases hxy with ⟨k, w, hk0, hk_strict, hw0, hw1, hy⟩
  refine ⟨k, w, hk0, hk_strict, hw0, hw1, fun n ↦ ?_⟩
  dsimp only
  rw [hy n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ smul_comm c (w n i : 𝕜) (x i)

end ConvexBlockSubseqNorm

/-! ### Weak, Weak*, and Weak*-Cauchy Sequences -/

section WeakConvergenceDefs

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A sequence `x : ℕ → X` is weakly null if `toWeakSpace 𝕜 X (x n) → 0` in `WeakSpace 𝕜 X`. -/
def IsWeakNull (x : ℕ → X) : Prop :=
  Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 0)

/-- Definitional unfolding of `IsWeakNull`. -/
theorem isWeakNull_def (x : ℕ → X) :
    IsWeakNull 𝕜 x = Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 0) := by rfl

/-- Pointwise evaluation criterion for weak nullity. -/
theorem isWeakNull_iff_forall_eval {x : ℕ → X} :
    IsWeakNull 𝕜 x ↔ ∀ f : StrongDual 𝕜 X, Tendsto (fun n ↦ f (x n)) atTop (𝓝 0) := by
  rw [isWeakNull_def, ← map_zero (toWeakSpace 𝕜 X),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  simp only [map_zero]

/-- A sequence `f : ℕ → StrongDual 𝕜 X` converges in the weak* topology `σ(X*, X)` to `g`. -/
def IsWeakStarTendsto (f : ℕ → StrongDual 𝕜 X) (g : StrongDual 𝕜 X) : Prop :=
  Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual g))

/-- Definitional unfolding of `IsWeakStarTendsto`. -/
theorem isWeakStarTendsto_def (f : ℕ → StrongDual 𝕜 X) (g : StrongDual 𝕜 X) :
    IsWeakStarTendsto 𝕜 f g =
      Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual g)) := by
  rfl

/-- Pointwise evaluation criterion for weak* convergence. -/
theorem isWeakStarTendsto_iff_forall_eval {f : ℕ → StrongDual 𝕜 X} {g : StrongDual 𝕜 X} :
    IsWeakStarTendsto 𝕜 f g ↔ ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  rw [isWeakStarTendsto_def, tendsto_iff_forall_eval_tendsto_topDualPairing]
  rfl

/-- A sequence `f : ℕ → StrongDual 𝕜 X` is weak* null if it converges weak* to `0`. -/
def IsWeakStarNull (f : ℕ → StrongDual 𝕜 X) : Prop :=
  IsWeakStarTendsto 𝕜 f 0

/-- Definitional unfolding of `IsWeakStarNull`. -/
theorem isWeakStarNull_def (f : ℕ → StrongDual 𝕜 X) :
    IsWeakStarNull 𝕜 f = IsWeakStarTendsto 𝕜 f 0 := by rfl

/-- Pointwise evaluation criterion for weak* nullity. -/
theorem isWeakStarNull_iff_forall_eval {f : ℕ → StrongDual 𝕜 X} :
    IsWeakStarNull 𝕜 f ↔ ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  rw [isWeakStarNull_def, isWeakStarTendsto_iff_forall_eval]
  simp only [zero_apply]

/-- A sequence `f : ℕ → StrongDual 𝕜 X` is weak* Cauchy if `(f n x)` is Cauchy for every
`x : X`. -/
def IsWeakStarCauchy (f : ℕ → StrongDual 𝕜 X) : Prop :=
  ∀ x : X, CauchySeq (fun n ↦ f n x)

/-- Definitional unfolding of `IsWeakStarCauchy`. -/
theorem isWeakStarCauchy_def (f : ℕ → StrongDual 𝕜 X) :
    IsWeakStarCauchy 𝕜 f = ∀ x : X, CauchySeq (fun n ↦ f n x) := by rfl

/-- Pointwise characterization of `IsWeakStarCauchy`. -/
theorem isWeakStarCauchy_iff {f : ℕ → StrongDual 𝕜 X} :
    IsWeakStarCauchy 𝕜 f ↔ ∀ x : X, CauchySeq (fun n ↦ f n x) := by exact Iff.rfl

end WeakConvergenceDefs

/-! ### Family `ℱ_X`, Sup-Evaluation, `ca`, `cesaroMean`, `cca`, `ca_{ρ*}`, `α`, `β`, `cα` -/

section QuantityDefs

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The family `ℱ_X` of weakly compact subsets of the closed unit ball `B_X`. -/
def WeaklyCompactUnitBallFamily (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Set (Set X) :=
  { K : Set X | K ⊆ Metric.closedBall (0 : X) 1 ∧ IsCompact (toWeakSpace 𝕜 X '' K) }

/-- Definitional unfolding of `WeaklyCompactUnitBallFamily`. -/
theorem weaklyCompactUnitBallFamily_def (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    WeaklyCompactUnitBallFamily 𝕜 X =
      { K : Set X | K ⊆ Metric.closedBall (0 : X) 1 ∧ IsCompact (toWeakSpace 𝕜 X '' K) } := by
  rfl

/-- Membership characterization for `WeaklyCompactUnitBallFamily`. -/
@[simp]
theorem mem_weaklyCompactUnitBallFamily_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {K : Set X} :
    K ∈ WeaklyCompactUnitBallFamily 𝕜 X ↔
      K ⊆ Metric.closedBall (0 : X) 1 ∧ IsCompact (toWeakSpace 𝕜 X '' K) := by
  exact Iff.rfl

/-- Supremum norm evaluation `sup_{x ∈ K} ‖f x‖` of a continuous linear functional `f` on `K`. -/
noncomputable def supEvalOn {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : StrongDual 𝕜 X) (K : Set X) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' K)

/-- Definitional unfolding of `supEvalOn`. -/
theorem supEvalOn_def {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : StrongDual 𝕜 X) (K : Set X) :
    supEvalOn 𝕜 f K = sSup ((fun x ↦ ‖f x‖) '' K) := by rfl

/-- The Cauchyness defect `ca((x_n)) = inf_n sup_{k, l ≥ n} ‖x_k - x_l‖` of a sequence. -/
noncomputable def ca {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) : ℝ :=
  ⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x p.1.1 - x p.2.1‖

/-- Definitional unfolding of `ca`. -/
theorem ca_def {X : Type*} [SeminormedAddCommGroup X] (x : ℕ → X) :
    ca x =
      ⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x p.1.1 - x p.2.1‖ := by rfl

/-- The `n`-th Cesàro average `(1 / (n + 1)) • ∑_{i ≤ n} x_i` of a sequence `x`. -/
noncomputable def cesaroMean {X : Type*} [AddCommMonoid X] [Module 𝕜 X] (x : ℕ → X) (n : ℕ) : X :=
  ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • ∑ i ∈ Finset.range (n + 1), x i

/-- Definitional unfolding of `cesaroMean`. -/
theorem cesaroMean_def {X : Type*} [AddCommMonoid X] [Module 𝕜 X] (x : ℕ → X) :
    cesaroMean 𝕜 x =
      fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • ∑ i ∈ Finset.range (n + 1), x i := by rfl

/-- Evaluation formula for `cesaroMean`. -/
@[simp]
theorem cesaroMean_apply {X : Type*} [AddCommMonoid X] [Module 𝕜 X] (x : ℕ → X) (n : ℕ) :
    cesaroMean 𝕜 x n = ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • ∑ i ∈ Finset.range (n + 1), x i := by rfl

/-- The Cesàro Cauchyness defect `cca(x) = ca(cesaroMean x)` of a sequence. -/
noncomputable def cca {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : ℕ → X) : ℝ :=
  ca (cesaroMean 𝕜 x)

/-- Definitional unfolding of `cca`. -/
theorem cca_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : ℕ → X) :
    cca 𝕜 x = ca (cesaroMean 𝕜 x) := by rfl

/-- The Mackey-Cauchyness defect `ca_{ρ*}((f_n))` of a sequence `f : ℕ → X*`. -/
noncomputable def caRhoStar {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) : ℝ :=
  sSup { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
    r = ⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
      supEvalOn 𝕜 (f p.1.1 - f p.2.1) K }

/-- Definitional unfolding of `caRhoStar`. -/
theorem caRhoStar_def {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) :
    caRhoStar 𝕜 f =
      sSup { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
        r = ⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
          supEvalOn 𝕜 (f p.1.1 - f p.2.1) K } := by rfl

/-- The Mackey-nullity defect `α((f_n)) = sup_{K ∈ ℱ_X} limsup_n sup_{x ∈ K} |⟨f_n, x⟩|`. -/
noncomputable def alpha {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) : ℝ :=
  sSup { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
    r = Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) Filter.atTop }

/-- Definitional unfolding of `alpha`. -/
theorem alpha_def {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) :
    alpha 𝕜 f =
      sSup { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
        r = Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) Filter.atTop } := by rfl

/-- The weak-null pairing defect `β((f_n)) = sup_{(x_n) ⊆ B_X w-null} limsup_n |⟨f_n, x_n⟩|`. -/
noncomputable def beta {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) : ℝ :=
  sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧ IsWeakNull 𝕜 x ∧
    r = Filter.limsup (fun n ↦ ‖f n (x n)‖) Filter.atTop }

/-- Definitional unfolding of `beta`. -/
theorem beta_def {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) :
    beta 𝕜 f =
      sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧ IsWeakNull 𝕜 x ∧
        r = Filter.limsup (fun n ↦ ‖f n (x n)‖) Filter.atTop } := by rfl

/-- The Cesàro Mackey-nullity defect `cα((f_n)) = α((cesaroMean f n)_n)`. -/
noncomputable def cAlpha {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) : ℝ :=
  alpha 𝕜 (cesaroMean 𝕜 f)

/-- Definitional unfolding of `cAlpha`. -/
theorem cAlpha_def {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (f : ℕ → StrongDual 𝕜 X) :
    cAlpha 𝕜 f = alpha 𝕜 (cesaroMean 𝕜 f) := by rfl

end QuantityDefs

/-! ### Properties `(K)` and `(μ^s)` and Quantitative Invariants -/

section Invariants

variable (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A normed space `X` has property `(K)` if every weak* null sequence in `X*` admits a convex
block subsequence `(g_n)` satisfying `⟨g_n, x_n⟩ → 0` for every weakly null sequence `(x_n)`
in `X`. -/
def HasPropertyK : Prop :=
  ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
    ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
      ∀ x : ℕ → X, IsWeakNull 𝕜 x → Tendsto (fun n ↦ g n (x n)) atTop (𝓝 0)

/-- Definitional unfolding of `HasPropertyK`. -/
theorem hasPropertyK_def :
    HasPropertyK 𝕜 X =
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
          ∀ x : ℕ → X, IsWeakNull 𝕜 x → Tendsto (fun n ↦ g n (x n)) atTop (𝓝 0) := by rfl

/-- Characterization of `HasPropertyK`. -/
theorem hasPropertyK_iff :
    HasPropertyK 𝕜 X ↔
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
          ∀ x : ℕ → X, IsWeakNull 𝕜 x → Tendsto (fun n ↦ g n (x n)) atTop (𝓝 0) := by
  exact Iff.rfl

/-- A normed space `X` has property `(μ^s)` if every weak* null sequence in `X*` admits a
subsequence all of whose further subsequences are Cesàro convergent to `0` with respect to the
Mackey topology `μ(X*, X)`. -/
def HasPropertyMuS : Prop :=
  ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
    ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
      ∀ h : ℕ → StrongDual 𝕜 X, Subseq g h → cAlpha 𝕜 h = 0

/-- Definitional unfolding of `HasPropertyMuS`. -/
theorem hasPropertyMuS_def :
    HasPropertyMuS 𝕜 X =
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
          ∀ h : ℕ → StrongDual 𝕜 X, Subseq g h → cAlpha 𝕜 h = 0 := by rfl

/-- Characterization of `HasPropertyMuS`. -/
theorem hasPropertyMuS_iff :
    HasPropertyMuS 𝕜 X ↔
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
          ∀ h : ℕ → StrongDual 𝕜 X, Subseq g h → cAlpha 𝕜 h = 0 := by exact Iff.rfl

/-- Quantification `K₁(X)` via `α` on convex block subsequences of weak* null sequences in
`B_{X*}`. -/
noncomputable def K1 : ℝ :=
  sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
    r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ s = alpha 𝕜 g } }

/-- Definitional unfolding of `K1`. -/
theorem K1_def :
    K1 𝕜 X =
      sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
        r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ s = alpha 𝕜 g } } :=
  by rfl

/-- Quantification `K₂(X)` via `β` on convex block subsequences of weak* null sequences in
`B_{X*}`. -/
noncomputable def K2 : ℝ :=
  sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
    r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ s = beta 𝕜 g } }

/-- Definitional unfolding of `K2`. -/
theorem K2_def :
    K2 𝕜 X =
      sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
        r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ s = beta 𝕜 g } } :=
  by rfl

/-- Quantification `K₃(X)` via `ca_{ρ*}` on convex block subsequences of weak* Cauchy sequences
in `B_{X*}`. -/
noncomputable def K3 : ℝ :=
  sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarCauchy 𝕜 f ∧
    r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ s = caRhoStar 𝕜 g } }

/-- Definitional unfolding of `K3`. -/
theorem K3_def :
    K3 𝕜 X =
      sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarCauchy 𝕜 f ∧
        r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X,
          ConvexBlockSubseq 𝕜 f g ∧ s = caRhoStar 𝕜 g } } := by rfl

/-- Quantification `G(X)` of the Grothendieck property. -/
noncomputable def GQuant : ℝ :=
  sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
    r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X,
      ConvexBlockSubseq 𝕜 f g ∧ s = Filter.limsup (fun n ↦ ‖g n‖) Filter.atTop } }

/-- Definitional unfolding of `GQuant`. -/
theorem GQuant_def :
    GQuant 𝕜 X =
      sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
        r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X,
          ConvexBlockSubseq 𝕜 f g ∧ s = Filter.limsup (fun n ↦ ‖g n‖) Filter.atTop } } := by rfl

/-- Quantification `R(X)` of reflexivity. -/
noncomputable def RQuant : ℝ :=
  sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
    r = sInf { s : ℝ | ∃ z : ℕ → X, ConvexBlockSubseq 𝕜 x z ∧ s = ca z } }

/-- Definitional unfolding of `RQuant`. -/
theorem RQuant_def :
    RQuant 𝕜 X =
      sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
        r = sInf { s : ℝ | ∃ z : ℕ → X, ConvexBlockSubseq 𝕜 x z ∧ s = ca z } } := by rfl

/-- Quantification `μ^s(X)` of property `(μ^s)`. -/
noncomputable def muSQuant : ℝ :=
  sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
    r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
      s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } }

/-- Definitional unfolding of `muSQuant`. -/
theorem muSQuant_def :
    muSQuant 𝕜 X =
      sSup { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
        r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
          s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } } := by
  rfl

/-- The strong Banach–Saks defect `bs(X)` of a normed space `X`. -/
noncomputable def bsQuant : ℝ :=
  sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
    r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
      s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } }

/-- Definitional unfolding of `bsQuant`. -/
theorem bsQuant_def :
    bsQuant 𝕜 X =
      sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
        r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
          s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } } := by rfl

/-- The double-limit measure `γ_X(A)` of weak noncompactness of `A ⊆ X`. -/
noncomputable def gammaQuant (A : Set X) : ℝ :=
  sSup { r : ℝ | ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (a b : 𝕜),
    (∀ n, x n ∈ A) ∧ (∀ m, ‖f m‖ ≤ 1) ∧
    (∃ l : ℕ → 𝕜, (∀ n, Tendsto (fun m ↦ f m (x n)) atTop (𝓝 (l n))) ∧
      Tendsto l atTop (𝓝 a)) ∧
    (∃ k : ℕ → 𝕜, (∀ m, Tendsto (fun n ↦ f m (x n)) atTop (𝓝 (k m))) ∧
      Tendsto k atTop (𝓝 b)) ∧
    r = ‖a - b‖ }

/-- Definitional unfolding of `gammaQuant`. -/
theorem gammaQuant_def (A : Set X) :
    gammaQuant 𝕜 X A =
      sSup { r : ℝ | ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (a b : 𝕜),
        (∀ n, x n ∈ A) ∧ (∀ m, ‖f m‖ ≤ 1) ∧
        (∃ l : ℕ → 𝕜, (∀ n, Tendsto (fun m ↦ f m (x n)) atTop (𝓝 (l n))) ∧
          Tendsto l atTop (𝓝 a)) ∧
        (∃ k : ℕ → 𝕜, (∀ m, Tendsto (fun n ↦ f m (x n)) atTop (𝓝 (k m))) ∧
          Tendsto k atTop (𝓝 b)) ∧
        r = ‖a - b‖ } := by rfl

end Invariants

section BsSetQuant

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The Banach–Saks defect `bs(A)` of a subset `A ⊆ X`. -/
noncomputable def bsSetQuant (A : Set X) : ℝ :=
  sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, x n ∈ A) ∧
    r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧ s = cca 𝕜 y } }

/-- Definitional unfolding of `bsSetQuant`. -/
theorem bsSetQuant_def (A : Set X) :
    bsSetQuant 𝕜 A =
      sSup { r : ℝ | ∃ x : ℕ → X, (∀ n, x n ∈ A) ∧
        r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧ s = cca 𝕜 y } } := by rfl

end BsSetQuant

end Papers.arxiv_2102_00857
