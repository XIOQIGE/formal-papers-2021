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

public import Papers.arxiv_2102_00857.InvariantAPIs
public import PaperLib.Analysis.LocallyConvex.MackeyTopology

import PaperLib.Analysis.LocallyConvex.ConeBipolar
import PaperLib.Analysis.NormedSpace.WeakCompactHull
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.RingOpNorm.UniformBoundedness

/-!
# Preliminaries: Embeddings, Diagonalization, Weak*-Cauchy, and Mackey Topology

Provides:
1. Closed isomorphic embedding predicate `EmbedsIso` and its bounded-below operator
   characterization on Banach spaces.
2. Inductive diagonalization lemmas `exists_diag_subseq` and `exists_diag_convexBlockSubseq`.
3. Weak*-Cauchy convergence via Banach–Steinhaus (`[CompleteSpace X]`).
4. Mackey topology `μ(X*, X)` characterizations for `alpha = 0`, `caRhoStar = 0`, and
   convex weak*/Mackey closure equality.

## Source correspondence

- `main.tex:155`: closed subspace embeddings (`EmbedsIso`).
- `main.tex:188`: Mackey topology convex closure equivalence.
- `main.tex:214-216`: `caRhoStar_eq_zero_iff_tendsto_sub_mackey`,
  `alpha_eq_zero_iff_tendsto_mackey`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators ComplexOrder Pointwise

namespace Papers.arxiv_2102_00857

/-! ### Closed Isomorphic Subspace Embeddings -/

section EmbedsIso

variable (𝕜 E X : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `EmbedsIso 𝕜 E X` holds when `X` contains a closed `𝕜`-linear subspace linearly
homeomorphic to `E`. -/
@[expose] def EmbedsIso : Prop :=
  ∃ M : Submodule 𝕜 X, IsClosed (M : Set X) ∧ Nonempty (M ≃L[𝕜] E)

/-- Definitional unfolding of `EmbedsIso`. -/
theorem embedsIso_def :
    EmbedsIso 𝕜 E X =
      ∃ M : Submodule 𝕜 X, IsClosed (M : Set X) ∧ Nonempty (M ≃L[𝕜] E) := by rfl

/-- Characterization of `EmbedsIso`. -/
theorem embedsIso_iff :
    EmbedsIso 𝕜 E X ↔
      ∃ M : Submodule 𝕜 X, IsClosed (M : Set X) ∧ Nonempty (M ≃L[𝕜] E) := by exact Iff.rfl

variable {𝕜 E X}

/-- Every normed space embeds isomorphically into itself. -/
theorem embedsIso_refl : EmbedsIso 𝕜 X X := by
  refine ⟨⊤, isClosed_univ, ⟨{
    toLinearEquiv := Submodule.topEquiv
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_induced_rng.mpr continuous_id }⟩⟩

end EmbedsIso

section EmbedsIsoProps

variable {𝕜 E Y X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Transitivity of `EmbedsIso` via closed subspaces. -/
theorem embedsIso_trans (hEY : EmbedsIso 𝕜 E Y) (hYX : EmbedsIso 𝕜 Y X) :
    EmbedsIso 𝕜 E X := by
  rcases hEY with ⟨M, hM_closed, ⟨eM⟩⟩
  rcases hYX with ⟨N, hN_closed, ⟨eN⟩⟩
  let M' : Submodule 𝕜 N := M.comap eN.toLinearMap
  let K : Submodule 𝕜 X := M'.map N.subtype
  have hM'_closed : IsClosed (M' : Set N) := hM_closed.preimage eN.continuous
  have hK_eq : (K : Set X) = ((↑) : N → X) '' (M' : Set N) := rfl
  have hK_closed : IsClosed (K : Set X) := by
    rw [hK_eq]
    exact hN_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hM'_closed
  let eKN : K ≃L[𝕜] M' :=
    { toFun := fun x ↦ ⟨⟨x.1, by
        rcases x.2 with ⟨y, _, heq⟩
        rw [← heq]
        exact y.2⟩, by
        rcases x.2 with ⟨y, hy, heq⟩
        have hy' : (⟨x.1, by
          rw [← heq]
          exact y.2⟩ : N) = y := Subtype.ext heq.symm
        rwa [hy']⟩
      invFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := continuous_induced_rng.mpr
        (continuous_induced_rng.mpr continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr
        ((continuous_subtype_val (p := fun z : X ↦ z ∈ N)).comp continuous_subtype_val) }
  let eNM : M' ≃L[𝕜] M :=
    { toFun := fun y ↦ ⟨eN y.1, y.2⟩
      invFun := fun z ↦ ⟨eN.symm z.1, by simp [M', z.2]⟩
      left_inv := fun _ ↦ Subtype.ext (eN.left_inv _)
      right_inv := fun _ ↦ Subtype.ext (eN.right_inv _)
      map_add' := fun _ _ ↦ Subtype.ext (eN.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (eN.map_smul _ _)
      continuous_toFun := continuous_induced_rng.mpr (eN.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr
        (eN.symm.continuous.comp continuous_subtype_val) }
  exact ⟨K, hK_closed, ⟨(eKN.trans eNM).trans eM⟩⟩

/-- A Banach space `E` embeds isomorphically into a normed space `X` iff there is a bounded-below
continuous linear map `T : E →L[𝕜] X`. -/
theorem embedsIso_iff_exists_clm_lower_bound [CompleteSpace E] :
    EmbedsIso 𝕜 E X ↔
      ∃ (T : E →L[𝕜] X) (c : ℝ), 0 < c ∧ ∀ z : E, c * ‖z‖ ≤ ‖T z‖ := by
  constructor
  · rintro ⟨M, _, ⟨e⟩⟩
    refine ⟨M.subtypeL.comp e.symm.toContinuousLinearMap,
      (‖(e : M →L[𝕜] E)‖ + 1)⁻¹, by positivity, fun z ↦ ?_⟩
    have hpos : 0 < ‖(e : M →L[𝕜] E)‖ + 1 := by positivity
    rw [inv_mul_le_iff₀ hpos, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have hz := (e : M →L[𝕜] E).le_opNorm (e.symm z)
    rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at hz
    change ‖z‖ ≤ (‖(e : M →L[𝕜] E)‖ + 1) * ‖e.symm z‖
    exact hz.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro ⟨T, c, hc, hT⟩
    have hanti : AntilipschitzWith ⟨c⁻¹, by positivity⟩ T := by
      refine AddMonoidHomClass.antilipschitz_of_bound T fun z ↦ ?_
      change ‖z‖ ≤ c⁻¹ * ‖T z‖
      exact (le_inv_mul_iff₀ hc).mpr (hT z)
    have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set X) :=
      (hanti.isUniformInducing T.uniformContinuous).isComplete_range.isClosed
    let eLin : LinearMap.range T.toLinearMap ≃ₗ[𝕜] E :=
      (LinearEquiv.ofInjective T.toLinearMap hanti.injective).symm
    have hinv_cont : Continuous eLin := by
      refine AddMonoidHomClass.continuous_of_bound eLin.toAddMonoidHom c⁻¹ fun y ↦ ?_
      rcases y with ⟨_, ⟨z, rfl⟩⟩
      have heq : eLin ⟨T.toLinearMap z, ⟨z, rfl⟩⟩ = z :=
        (LinearEquiv.ofInjective T.toLinearMap hanti.injective).left_inv z
      have hnorm : ‖(⟨T.toLinearMap z, ⟨z, rfl⟩⟩ : LinearMap.range T.toLinearMap)‖ = ‖T z‖ := rfl
      change ‖eLin ⟨T.toLinearMap z, ⟨z, rfl⟩⟩‖ ≤
        c⁻¹ * ‖(⟨T.toLinearMap z, ⟨z, rfl⟩⟩ : LinearMap.range T.toLinearMap)‖
      rw [heq, hnorm]
      exact (le_inv_mul_iff₀ hc).mpr (hT z)
    have hto_cont : Continuous eLin.symm := by
      change Continuous fun z : E ↦ (⟨T z, z, rfl⟩ : LinearMap.range T.toLinearMap)
      exact continuous_induced_rng.mpr T.continuous
    refine ⟨LinearMap.range T.toLinearMap, hclosed, ⟨{
      toLinearEquiv := eLin
      continuous_toFun := hinv_cont
      continuous_invFun := hto_cont }⟩⟩

end EmbedsIsoProps

/-! ### Diagonalization of Subsequences and Convex Block Subsequences -/

section Diagonalization

/-- Diagonalization of a nested chain of subsequences `g (k + 1) ∈ ss(g k)`. -/
theorem exists_diag_subseq {α : Type*} {g : ℕ → ℕ → α} (hg : ∀ k, Subseq (g k) (g (k + 1))) :
    ∃ h : ℕ → α, Subseq (g 0) h ∧ ∀ k, Subseq (g k) (fun n ↦ h (n + k)) := by
  have hg' : ∀ k, ∃ φ : ℕ → ℕ, StrictMono φ ∧ g (k + 1) = g k ∘ φ := fun k ↦
    (subseq_iff.mp (hg k))
  choose φ hφ_mono hφ_eq using hg'
  let T : ℕ → ℕ → ℕ → ℕ := fun k n ↦ Nat.rec id (fun m acc ↦ acc ∘ φ (k + m)) n
  have hT_mono (k n : ℕ) : StrictMono (T k n) := by
    induction n with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hφ_mono (k + m))
  have hT_eq (k n : ℕ) : g k ∘ T k n = g (k + n) := by
    induction n with
    | zero => rfl
    | succ m ih =>
      ext i
      change g k (T k m (φ (k + m) i)) = g (k + (m + 1)) i
      rw [← Function.comp_apply (f := g k), ih, ← Function.comp_apply (f := g (k + m)),
        ← hφ_eq (k + m), add_assoc]
  have hT_add (k n : ℕ) : T 0 (k + n) = T 0 k ∘ T k n := by
    induction n with
    | zero => rfl
    | succ m ih =>
      have h1 : T 0 (k + (m + 1)) = T 0 (k + m) ∘ φ (k + m) := by
        rw [← add_assoc]
        simp [T]
      have h2 : T k (m + 1) = T k m ∘ φ (k + m) := rfl
      rw [h1, h2, ← Function.comp_assoc, ih]
  let ψ : ℕ → ℕ := fun n ↦ T 0 n n
  have hdiag_mono (k : ℕ) : StrictMono (fun n ↦ T k n (k + n)) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change T k n (k + n) < T k n (φ (k + n) (k + n + 1))
    exact (hT_mono k n)
      (Nat.lt_of_le_of_lt ((hφ_mono (k + n)).id_le (k + n)) ((hφ_mono (k + n)) (by omega)))
  have hψ_strict : StrictMono ψ := by simpa [ψ] using hdiag_mono 0
  refine ⟨g 0 ∘ ψ, Subseq.of_strictMono (g 0) hψ_strict, fun k ↦ ?_⟩
  rw [subseq_iff]
  refine ⟨fun n ↦ T k n (k + n), hdiag_mono k, funext fun n ↦ ?_⟩
  have hcomm : n + k = k + n := Nat.add_comm n k
  calc
    g 0 (ψ (n + k)) = g 0 (T 0 (k + n) (k + n)) := by rw [hcomm]
    _ = g 0 (T 0 k (T k n (k + n))) := by rw [hT_add, Function.comp_apply]
    _ = g k (T k n (k + n)) := by
      rw [← Function.comp_apply (f := g 0), hT_eq 0 k, zero_add]

private lemma cbs_trans_witness {𝕜 X : Type*} [RCLike 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    {x y z : ℕ → X} (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (hk0 : k 0 = 0) (hk_strict : StrictMono k)
    (hw0 : ∀ n i, i ∈ Finset.Ico (k n) (k (n + 1)) → 0 ≤ w n i)
    (hw1 : ∀ n, ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i = 1)
    (hy : ∀ n, y n = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • x i)
    (m : ℕ → ℕ) (u : ℕ → ℕ → ℝ) (hm0 : m 0 = 0) (hm_strict : StrictMono m)
    (hu0 : ∀ n i, i ∈ Finset.Ico (m n) (m (n + 1)) → 0 ≤ u n i)
    (hu1 : ∀ n, ∑ i ∈ Finset.Ico (m n) (m (n + 1)), u n i = 1)
    (hz : ∀ n, z n = ∑ i ∈ Finset.Ico (m n) (m (n + 1)), (u n i : 𝕜) • y i) :
    ∃ v : ℕ → ℕ → ℝ,
      (k ∘ m) 0 = 0 ∧ StrictMono (k ∘ m) ∧
      (∀ n i, i ∈ Finset.Ico ((k ∘ m) n) ((k ∘ m) (n + 1)) → 0 ≤ v n i) ∧
      (∀ n, ∑ i ∈ Finset.Ico ((k ∘ m) n) ((k ∘ m) (n + 1)), v n i = 1) ∧
      ∀ n, z n = ∑ i ∈ Finset.Ico ((k ∘ m) n) ((k ∘ m) (n + 1)), (v n i : 𝕜) • x i := by
  classical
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
  refine ⟨v, hK0, hK_strict, fun n i _ ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · refine Finset.sum_nonneg fun j hj ↦ ?_
    split_ifs with hi
    · exact mul_nonneg (hu0 n j hj) (hw0 j i hi)
    · exact le_rfl
  · simp only [v]
    rw [Finset.sum_comm]
    have hswap (j : ℕ) (hj : j ∈ Finset.Ico (m n) (m (n + 1))) :
        ∑ i ∈ Finset.Ico (K n) (K (n + 1)),
            (if i ∈ Finset.Ico (k j) (k (j + 1)) then u n j * w j i else 0) = u n j := by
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

/-- Diagonalization of a nested chain of convex block subsequences
`f (k + 1) ∈ cbs(f k)`. -/
theorem exists_diag_convexBlockSubseq {𝕜 X : Type*} [RCLike 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    {f : ℕ → ℕ → X} (hf : ∀ k, ConvexBlockSubseq 𝕜 (f k) (f (k + 1))) :
    ∃ g : ℕ → X, ConvexBlockSubseq 𝕜 (f 0) g ∧
      ∀ k, ConvexBlockSubseq 𝕜 (f k) (fun n ↦ g (n + k)) := by
  classical
  choose r u hr0 hr_mono hu0 hu1 hstep using fun k ↦ (convexBlockSubseq_iff 𝕜).mp (hf k)
  let g : ℕ → X := fun n ↦ f n n
  suffices hmain : ∀ k, ConvexBlockSubseq 𝕜 (f k) (fun n ↦ g (n + k)) by
    refine ⟨g, ?_, hmain⟩
    simpa only [add_zero] using hmain 0
  intro k
  let CbsWit (n : ℕ) :=
    Σ' (p : ℕ → ℕ) (w : ℕ → ℕ → ℝ),
      p 0 = 0 ∧ StrictMono p ∧
      (∀ j i, i ∈ Finset.Ico (p j) (p (j + 1)) → 0 ≤ w j i) ∧
      (∀ j, ∑ i ∈ Finset.Ico (p j) (p (j + 1)), w j i = 1) ∧
      ∀ j, f (k + n) j = ∑ i ∈ Finset.Ico (p j) (p (j + 1)), (w j i : 𝕜) • f k i
  let wit : ∀ n, CbsWit n := Nat.rec
    ⟨id, fun j i ↦ if i = j then 1 else 0, rfl, strictMono_id,
      fun _ _ _ ↦ by dsimp only; split_ifs <;> norm_num,
      fun j ↦ by simp, fun j ↦ by simp⟩
    fun n prev ↦ by
      rcases prev with ⟨p, w, hp0, hp_mono, hw0, hw1, hpeq⟩
      have hpeq' : ∀ j, f (k + n) j =
          ∑ i ∈ Finset.Ico (p j) (p (j + 1)), (w j i : 𝕜) • f k i := hpeq
      have hstep' : ∀ j, f (k + (n + 1)) j =
          ∑ i ∈ Finset.Ico (r (k + n) j) (r (k + n) (j + 1)),
            (u (k + n) j i : 𝕜) • f (k + n) i := by
        intro j
        rw [← add_assoc]
        exact hstep (k + n) j
      let v := Classical.choose (cbs_trans_witness p w hp0 hp_mono hw0 hw1 hpeq'
        (r (k + n)) (u (k + n)) (hr0 (k + n)) (hr_mono (k + n)) (hu0 (k + n))
        (hu1 (k + n)) hstep')
      have hv := Classical.choose_spec (cbs_trans_witness p w hp0 hp_mono hw0 hw1 hpeq'
        (r (k + n)) (u (k + n)) (hr0 (k + n)) (hr_mono (k + n)) (hu0 (k + n))
        (hu1 (k + n)) hstep')
      exact ⟨p ∘ r (k + n), v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
  let P (n : ℕ) : ℕ → ℕ := (wit n).1
  let W (n : ℕ) : ℕ → ℕ → ℝ := (wit n).2.1
  have hP_step (n : ℕ) : P (n + 1) = P n ∘ r (k + n) := rfl
  have hP_mono (n : ℕ) : StrictMono (P n) := (wit n).2.2.2.1
  have hW0 (n j i : ℕ) (hi : i ∈ Finset.Ico (P n j) (P n (j + 1))) : 0 ≤ W n j i :=
    (wit n).2.2.2.2.1 j i hi
  have hW1 (n j : ℕ) : ∑ i ∈ Finset.Ico (P n j) (P n (j + 1)), W n j i = 1 :=
    (wit n).2.2.2.2.2.1 j
  have hWeq (n j : ℕ) : f (k + n) j =
      ∑ i ∈ Finset.Ico (P n j) (P n (j + 1)), (W n j i : 𝕜) • f k i :=
    (wit n).2.2.2.2.2.2 j
  let a (n : ℕ) : ℕ := P n (k + n)
  let b (n : ℕ) : ℕ := P n (k + n + 1)
  have hab (n : ℕ) : a n < b n := (hP_mono n) (Nat.lt_succ_self (k + n))
  have hba (n : ℕ) : b n ≤ a (n + 1) := by
    change P n (k + n + 1) ≤ P (n + 1) (k + (n + 1))
    rw [hP_step n, Function.comp_apply, ← add_assoc]
    exact (hP_mono n).monotone ((hr_mono (k + n)).id_le (k + n + 1))
  let K : ℕ → ℕ := fun
    | 0 => 0
    | n + 1 => a (n + 1)
  have hK0 : K 0 = 0 := rfl
  have hK_strict : StrictMono K := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    cases n with
    | zero =>
      change 0 < a 1
      have ha0 : a 0 = k := rfl
      exact (Nat.zero_le k).trans_lt (ha0 ▸ (hab 0).trans_le (hba 0))
    | succ m => exact (hab (m + 1)).trans_le (hba (m + 1))
  have hsub (n : ℕ) : Finset.Ico (a n) (b n) ⊆ Finset.Ico (K n) (K (n + 1)) := by
    intro i hi
    rw [Finset.mem_Ico] at hi ⊢
    cases n with
    | zero => exact ⟨Nat.zero_le i, hi.2.trans_le (hba 0)⟩
    | succ m => exact ⟨hi.1, hi.2.trans_le (hba (m + 1))⟩
  let V : ℕ → ℕ → ℝ := fun n i ↦
    if i ∈ Finset.Ico (a n) (b n) then W n (k + n) i else 0
  rw [convexBlockSubseq_iff]
  refine ⟨K, V, hK0, hK_strict, fun n i _ ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp [V]
    split_ifs with hi
    · exact hW0 n (k + n) i hi
    · exact le_rfl
  · simp only [V]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub n)]
    exact hW1 n (k + n)
  · have hg_eq : g (n + k) = f (k + n) (k + n) := by simp [g, Nat.add_comm]
    rw [hg_eq, hWeq n (k + n)]
    simp only [V]
    have hflt : Finset.filter (fun i ↦ i ∈ Finset.Ico (a n) (b n))
        (Finset.Ico (K n) (K (n + 1))) = Finset.Ico (a n) (b n) := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub n)]
    have hite : ∑ i ∈ Finset.Ico (K n) (K (n + 1)),
          ((if i ∈ Finset.Ico (a n) (b n) then W n (k + n) i else 0 : ℝ) : 𝕜) • f k i =
        ∑ i ∈ Finset.Ico (K n) (K (n + 1)),
          if i ∈ Finset.Ico (a n) (b n) then (W n (k + n) i : 𝕜) • f k i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hite, ← Finset.sum_filter (p := fun i ↦ i ∈ Finset.Ico (a n) (b n)), hflt]

end Diagonalization

/-! ### Weak*-Cauchy Convergence via Banach–Steinhaus -/

section WeakStarCauchy

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- In the dual of a Banach space, every weak* Cauchy sequence converges weak* to a unique
functional in `StrongDual 𝕜 X` by the Banach–Steinhaus theorem. -/
theorem isWeakStarCauchy_iff_exists_isWeakStarTendsto {f : ℕ → StrongDual 𝕜 X} :
    IsWeakStarCauchy 𝕜 f ↔ ∃ f₀ : StrongDual 𝕜 X, IsWeakStarTendsto 𝕜 f f₀ := by
  constructor
  · intro hf
    rw [isWeakStarCauchy_iff] at hf
    have hlim (x : X) : ∃ y : 𝕜, Tendsto (fun n ↦ f n x) atTop (𝓝 y) :=
      cauchySeq_tendsto_of_complete (hf x)
    choose l hl using hlim
    let f₀ := ContinuousLinearMap.ofTendstoOfIsCountablyGenerated l f (tendsto_pi_nhds.mpr hl)
    refine ⟨f₀, ?_⟩
    rw [isWeakStarTendsto_iff_forall_eval]
    intro x
    simpa [f₀] using hl x
  · rintro ⟨f₀, hf₀⟩
    exact hf₀.isWeakStarCauchy

/-- A bounded weak* Cauchy sequence in `StrongDual 𝕜 X` converges weak* to a functional with
norm at most the uniform bound `R`. -/
theorem exists_isWeakStarTendsto_norm_le_of_isWeakStarCauchy {f : ℕ → StrongDual 𝕜 X} {R : ℝ}
    (hf_bd : ∀ n, ‖f n‖ ≤ R) (hf_cau : IsWeakStarCauchy 𝕜 f) :
    ∃ f₀ : StrongDual 𝕜 X, ‖f₀‖ ≤ R ∧ IsWeakStarTendsto 𝕜 f f₀ := by
  obtain ⟨f₀, hf₀⟩ := isWeakStarCauchy_iff_exists_isWeakStarTendsto.mp hf_cau
  refine ⟨f₀, ?_, hf₀⟩
  rw [isWeakStarTendsto_iff_forall_eval] at hf₀
  have hR : 0 ≤ R := (norm_nonneg (f 0)).trans (hf_bd 0)
  refine ContinuousLinearMap.opNorm_le_bound f₀ hR fun x ↦ ?_
  exact le_of_tendsto (hf₀ x).norm (Eventually.of_forall fun n ↦
    (f n).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hf_bd n) (norm_nonneg x)))

end WeakStarCauchy

/-! ### Mackey Topology Characterizations -/

section WeaklyCompactBounded

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Any weakly compact subset of a normed space is norm-bounded. -/
theorem isBounded_of_isCompact_toWeakSpace {K : Set X}
    (hK : IsCompact (toWeakSpace 𝕜 X '' K)) : Bornology.IsBounded K :=
  hK.isBounded_toWeakSpace_preimage.subset (Set.subset_preimage_image _ _)

private lemma balanced_closedBall_zero (r : ℝ) : Balanced 𝕜 (Metric.closedBall (0 : X) r) := by
  intro c hc y hy
  rcases Set.mem_smul_set.mp hy with ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [norm_smul]
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  exact (mul_le_mul hc hx (norm_nonneg _) zero_le_one).trans_eq (one_mul r)

private lemma isCompact_toWeakBilin_iff_toWeakSpace {D : Set X} :
    IsCompact (toWeakBilin (topDualPairing 𝕜 X).flip '' D) ↔
      IsCompact (toWeakSpace 𝕜 X '' D) := by
  let e : WeakSpace 𝕜 X → WeakBilin (topDualPairing 𝕜 X).flip :=
    fun x ↦ toWeakBilin (topDualPairing 𝕜 X).flip ((toWeakSpace 𝕜 X).symm x)
  let eInv : WeakBilin (topDualPairing 𝕜 X).flip → WeakSpace 𝕜 X :=
    fun x ↦ toWeakSpace 𝕜 X ((toWeakBilin (topDualPairing 𝕜 X).flip).symm x)
  have he : Continuous e :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦
      WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip f
  have heInv : Continuous eInv :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦
      WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip f
  constructor
  · intro hD
    have himg : eInv '' (toWeakBilin (topDualPairing 𝕜 X).flip '' D) = toWeakSpace 𝕜 X '' D := by
      rw [Set.image_image]
      rfl
    exact himg ▸ hD.image heInv
  · intro hD
    have himg : e '' (toWeakSpace 𝕜 X '' D) = toWeakBilin (topDualPairing 𝕜 X).flip '' D := by
      rw [Set.image_image]
      rfl
    exact himg ▸ hD.image he

private lemma supEvalOn_mono {f : StrongDual 𝕜 X} {K D : Set X} (hKD : K ⊆ D)
    (hD : D ⊆ Metric.closedBall (0 : X) 1) :
    supEvalOn 𝕜 f K ≤ supEvalOn 𝕜 f D := by
  rw [supEvalOn_le_iff _ (hKD.trans hD) (supEvalOn_nonneg f D)]
  intro x hx
  exact norm_apply_le_supEvalOn f hD (hKD hx)

end WeaklyCompactBounded

section MackeyTopologyEquivs

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Module ℝ X] [IsScalarTower ℝ 𝕜 X]

omit [IsScalarTower ℝ 𝕜 X] in
private lemma mackeySeminorm_eq_supEvalOn (D : Set X)
    (hD : (topDualPairing 𝕜 X).IsMackeyDisk D) (f : StrongDual 𝕜 X) :
    (topDualPairing 𝕜 X).mackeySeminorm D hD f = supEvalOn 𝕜 f D := by
  rw [LinearMap.mackeySeminorm_apply, supEvalOn_def]
  rfl

private lemma supEvalOn_pos_smul_set {c : ℝ} (hc : 0 < c) (f : StrongDual 𝕜 X) (D : Set X) :
    supEvalOn 𝕜 f (c • D) = c * supEvalOn 𝕜 f D := by
  simp only [supEvalOn_def]
  have himg : (fun x ↦ ‖f x‖) '' (c • D) = c • ((fun x ↦ ‖f x‖) '' D) := by
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨‖f x‖, ⟨x, hx, rfl⟩, ?_⟩
      rw [f.map_smul_of_tower c x, norm_smul, Real.norm_of_nonneg hc.le]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨c • x, ⟨x, hx, rfl⟩, ?_⟩
      rw [f.map_smul_of_tower c x, norm_smul, Real.norm_of_nonneg hc.le]
  rw [himg, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

private lemma isMackeyDisk_of_weaklyCompactUnitBallFamily [CompleteSpace X] {K : Set X}
    (hK : K ∈ WeaklyCompactUnitBallFamily 𝕜 X) :
    ∃ D : Set X, K ⊆ D ∧ D ⊆ Metric.closedBall (0 : X) 1 ∧
      (topDualPairing 𝕜 X).IsMackeyDisk D := by
  let : NormedSpace ℝ X :=
    { norm_smul_le r x := le_of_eq (by rw [← algebraMap_smul 𝕜 r x, norm_smul, norm_algebraMap']) }
  rw [mem_weaklyCompactUnitBallFamily_iff] at hK
  let K₀ : Set X := insert 0 K
  have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : X) 1 :=
    insert_subset (Metric.mem_closedBall_self zero_le_one) hK.1
  have hK₀_cpt : IsCompact (toWeakSpace 𝕜 X '' K₀) := by
    rw [Set.image_insert_eq]
    exact hK.2.insert _
  let D : Set X := closedAbsConvexHull 𝕜 K₀
  have hD_sub_ball : D ⊆ Metric.closedBall (0 : X) 1 := by
    refine closedAbsConvexHull_min hK₀_sub ⟨balanced_closedBall_zero 1, ?_⟩ isClosed_closedBall
    exact (convex_RCLike_iff_convex_real (K := 𝕜)).mpr (convex_closedBall (0 : X) 1)
  have hD_abs := absConvex_convexClosedHull (𝕜 := 𝕜) (s := K₀)
  have hD_zero : (0 : X) ∈ D := subset_closedAbsConvexHull (mem_insert _ _)
  have hD_cpt : IsCompact (toWeakSpace 𝕜 X '' D) :=
    NormedSpace.isCompact_toWeakSpace_closedAbsConvexHull_of_isCompact hK₀_cpt
  refine ⟨D, (Set.subset_insert 0 K).trans subset_closedAbsConvexHull, hD_sub_ball, ?_⟩
  rw [LinearMap.isMackeyDisk_iff]
  exact ⟨hD_zero, hD_abs.1, (convex_RCLike_iff_convex_real (K := 𝕜)).mp hD_abs.2,
    isCompact_toWeakBilin_iff_toWeakSpace.mpr hD_cpt⟩

private lemma weaklyCompactUnitBallFamily_of_isMackeyDisk {D : Set X}
    (hD : (topDualPairing 𝕜 X).IsMackeyDisk D) :
    ∃ R : ℝ, 0 < R ∧ (R⁻¹ • D) ∈ WeaklyCompactUnitBallFamily 𝕜 X := by
  have hDcpt : IsCompact (toWeakSpace 𝕜 X '' D) :=
    isCompact_toWeakBilin_iff_toWeakSpace.mp hD.isCompact
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (isBounded_of_isCompact_toWeakSpace hDcpt)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  refine ⟨R, hR_pos, ?_⟩
  rw [mem_weaklyCompactUnitBallFamily_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    rw [← algebraMap_smul 𝕜 R⁻¹ x, norm_smul, norm_algebraMap',
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((hR₀ x hx).trans (le_max_left _ _))
      (inv_nonneg.mpr hR_pos.le)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
  · have himg : toWeakSpace 𝕜 X '' (R⁻¹ • D) = R⁻¹ • (toWeakSpace 𝕜 X '' D) := by
      ext y
      simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨toWeakSpace 𝕜 X x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨R⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩
    rw [himg]
    have : ContinuousSMul ℝ (WeakSpace 𝕜 X) := IsScalarTower.continuousSMul 𝕜
    exact hDcpt.image (continuous_const.smul continuous_id)

/-- For a bounded sequence `(f_n)` in the dual of a Banach space, `alpha 𝕜 f = 0` holds iff
`(f_n)` converges to `0` in the Mackey topology `μ(X*, X)`. -/
theorem alpha_eq_zero_iff_tendsto_mackey [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X}
    {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    alpha 𝕜 f = 0 ↔
      Tendsto (fun n ↦ toMackeySpace (topDualPairing 𝕜 X) (f n)) atTop (𝓝 0) := by
  let B := topDualPairing 𝕜 X
  rw [alpha_eq_zero_iff hf, (MackeySpace.withSeminorms B).tendsto_nhds]
  constructor
  · intro h ⟨D, hD⟩ ε hε
    obtain ⟨R, hR_pos, hK⟩ := weaklyCompactUnitBallFamily_of_isMackeyDisk hD
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h (R⁻¹ • D) hK) (ε / R) (div_pos hε hR_pos)
    refine eventually_atTop.mpr ⟨N, fun n hn_ge ↦ ?_⟩
    have hn := hN n hn_ge
    simp only [sub_zero, MackeySpace.seminormFamily_apply, B, toMackeySpace_symm_apply,
      mackeySeminorm_eq_supEvalOn]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supEvalOn_nonneg _ _),
      supEvalOn_pos_smul_set (inv_pos.mpr hR_pos)] at hn
    calc
      supEvalOn 𝕜 (f n) D = R * (R⁻¹ * supEvalOn 𝕜 (f n) D) := by field_simp [hR_pos.ne']
      _ < R * (ε / R) := mul_lt_mul_of_pos_left hn hR_pos
      _ = ε := by field_simp [hR_pos.ne']
  · intro h K hK
    obtain ⟨D, hKD, hD_ball, hD⟩ := isMackeyDisk_of_weaklyCompactUnitBallFamily hK
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ⟨D, hD⟩ ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' := hN n hn
    simp only [sub_zero, MackeySpace.seminormFamily_apply, B, toMackeySpace_symm_apply,
      mackeySeminorm_eq_supEvalOn] at hn'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supEvalOn_nonneg _ _)]
    exact (supEvalOn_mono hKD hD_ball).trans_lt hn'

/-- For a bounded sequence `(f_n)` in the dual of a Banach space, `caRhoStar 𝕜 f = 0` holds iff
`(f_n p.1 - f_n p.2)` converges to `0` in the Mackey topology `μ(X*, X)` along
`atTop ×ˢ atTop`. -/
theorem caRhoStar_eq_zero_iff_tendsto_sub_mackey [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X}
    {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    caRhoStar 𝕜 f = 0 ↔
      Tendsto (fun p : ℕ × ℕ ↦ toMackeySpace (topDualPairing 𝕜 X) (f p.1 - f p.2))
        atTop (𝓝 0) := by
  let B := topDualPairing 𝕜 X
  rw [(MackeySpace.withSeminorms B).tendsto_nhds]
  constructor
  · intro hca ⟨D, hD⟩ ε hε
    obtain ⟨R, hR_pos, hK⟩ := weaklyCompactUnitBallFamily_of_isMackeyDisk hD
    obtain ⟨N, hN⟩ := exists_supEvalOn_sub_lt_of_caRhoStar_lt hf
      (hca.symm ▸ div_pos hε hR_pos) hK
    rw [Filter.eventually_atTop]
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    simp only [sub_zero, MackeySpace.seminormFamily_apply, B, toMackeySpace_symm_apply,
      mackeySeminorm_eq_supEvalOn]
    have hp_lt := hN p.1 p.2 hp.1 hp.2
    rw [supEvalOn_pos_smul_set (inv_pos.mpr hR_pos)] at hp_lt
    calc
      supEvalOn 𝕜 (f p.1 - f p.2) D = R * (R⁻¹ * supEvalOn 𝕜 (f p.1 - f p.2) D) := by
        field_simp [hR_pos.ne']
      _ < R * (ε / R) := mul_lt_mul_of_pos_left hp_lt hR_pos
      _ = ε := by field_simp [hR_pos.ne']
  · intro h
    refine le_antisymm ?_ (caRhoStar_nonneg f)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine caRhoStar_le_of_forall fun K hK ↦ ?_
    obtain ⟨D, hKD, hD_ball, hD⟩ := isMackeyDisk_of_weaklyCompactUnitBallFamily hK
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := Filter.eventually_atTop.mp (h ⟨D, hD⟩ ε hε)
    refine ⟨max N₁ N₂, fun k l hk hl ↦ ?_⟩
    have hkl := hN (k, l) ⟨(le_max_left _ _).trans hk, (le_max_right _ _).trans hl⟩
    simp only [sub_zero, MackeySpace.seminormFamily_apply, B, toMackeySpace_symm_apply,
      mackeySeminorm_eq_supEvalOn] at hkl
    exact (supEvalOn_mono hKD hD_ball).trans hkl.le

private lemma cauchySeq_iff_tendsto_sub_of_uniformSpace {G : Type*} [AddCommGroup G]
    [UniformSpace G] [IsUniformAddGroup G] (g : ℕ → G) :
    CauchySeq g ↔ Tendsto (fun p : ℕ × ℕ ↦ g p.1 - g p.2) atTop (𝓝 0) := by
  have hswap : Filter.Tendsto (Prod.swap : ℕ × ℕ → ℕ × ℕ) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd.prodMk Filter.tendsto_fst
  rw [cauchySeq_iff_tendsto, _root_.uniformity_eq_comap_nhds_zero G, Filter.tendsto_comap_iff]
  exact ⟨fun h ↦ h.comp hswap, fun h ↦ h.comp hswap⟩

/-- In the dual of a Banach space, `caRhoStar 𝕜 f = 0` iff `(f_n)` is Cauchy in the Mackey
topology `μ(X*, X)`. -/
theorem caRhoStar_eq_zero_iff_cauchySeq_mackey [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X}
    {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    caRhoStar 𝕜 f = 0 ↔
      @CauchySeq (MackeySpace (topDualPairing 𝕜 X)) ℕ
        (IsTopologicalAddGroup.rightUniformSpace (MackeySpace (topDualPairing 𝕜 X))) _
        (fun n ↦ toMackeySpace (topDualPairing 𝕜 X) (f n)) := by
  let B := topDualPairing 𝕜 X
  have hcau_iff :
      @CauchySeq (MackeySpace B) ℕ (IsTopologicalAddGroup.rightUniformSpace (MackeySpace B)) _
          (fun n ↦ toMackeySpace B (f n)) ↔
        Tendsto (fun p : ℕ × ℕ ↦ toMackeySpace B (f p.1 - f p.2)) atTop (𝓝 0) := by
    have h0 := @cauchySeq_iff_tendsto_sub_of_uniformSpace (MackeySpace B) _
      (IsTopologicalAddGroup.rightUniformSpace (MackeySpace B)) isUniformAddGroup_of_addCommGroup
      (fun n ↦ toMackeySpace B (f n))
    simpa only [← map_sub] using h0
  exact (caRhoStar_eq_zero_iff_tendsto_sub_mackey hf).trans hcau_iff.symm

/-- For every real-convex subset `C ⊆ StrongDual 𝕜 X`, its weak* closure coincides with its
Mackey closure `μ(X*, X)`. -/
theorem closure_weakStar_eq_closure_mackey_of_convex {C : Set (StrongDual 𝕜 X)}
    (hC : Convex ℝ C) :
    StrongDual.toWeakDual ⁻¹' closure (StrongDual.toWeakDual '' C) =
      toMackeySpace (topDualPairing 𝕜 X) ⁻¹'
        closure (toMackeySpace (topDualPairing 𝕜 X) '' C) := by
  let B := topDualPairing 𝕜 X
  have hcomp : B.IsCompatibleTopology (WeakBilin.instTopologicalSpace B) :=
    LinearMap.isCompatibleTopology_weakBilin B
  have h1 := hcomp.closure_eq_mackeySpace_of_convex hC
  have himg : StrongDual.toWeakDual ⁻¹' closure (StrongDual.toWeakDual '' C) =
      @closure (StrongDual 𝕜 X) (WeakBilin.instTopologicalSpace B) C := by
    ext f
    have himgC : toWeakBilin B '' C = (C : Set (StrongDual 𝕜 X)) := Set.image_id C
    let e : WeakBilin B ≃ₜ WeakDual 𝕜 X :=
      { toFun := fun g ↦ StrongDual.toWeakDual ((toWeakBilin B).symm g)
        invFun := fun g ↦ toWeakBilin B (WeakDual.toStrongDual g)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := WeakBilin.continuous_of_continuous_eval B fun x ↦
          WeakBilin.eval_continuous B x
        continuous_invFun := WeakBilin.continuous_of_continuous_eval B fun x ↦
          WeakDual.eval_continuous x }
    have hEq := e.image_closure (toWeakBilin B '' C)
    have hpre : e '' (toWeakBilin B '' C) = StrongDual.toWeakDual '' C := by
      rw [Set.image_image]; rfl
    rw [hpre] at hEq
    rw [Set.mem_preimage, ← hEq]
    constructor
    · rintro ⟨g, hg, hfg⟩
      have hg' : g ∈ @closure (WeakBilin B) inferInstance C := by rwa [← himgC]
      have hfg' : e g = e (toWeakBilin B f) := hfg
      have hgeq : g = toWeakBilin B f := e.injective hfg'
      rw [hgeq] at hg'
      exact hg'
    · intro hf
      have hf' : toWeakBilin B f ∈ @closure (WeakBilin B) inferInstance (toWeakBilin B '' C) := by
        rw [himgC]; exact hf
      exact ⟨toWeakBilin B f, hf', rfl⟩
  rw [himg, h1]

end MackeyTopologyEquivs

end Papers.arxiv_2102_00857
