module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2109_12562.PlantDefs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Scheduling Action Space Cardinalities and Nonsingular $v$-Step Controllability

Formalizes the finite scheduling action space combinatorics and the nonsingular $v$-step
controllability rank remark of `arXiv:2109.12562v5`:

1. **Full and reduced scheduling action space cardinalities**: exact combinatorial counting of
   `SchedAction N M` and `ReducedSchedAction N M` via support subsets and injective allocations,
   plus numerical verification of the benchmark action counts $229$, $34$, and $1045$.
2. **Nonsingular $v$-step controllability**: definition of `invControllabilityMatrix` and
   `invControllableSpan`, equivalence of $v$-step deadbeat controllability
   $(\mathbf{A} + \mathbf{B}\mathbf{K})^v = \mathbf{0}$ with full span
   `invControllableSpan A B v = ⊤`, full rank `(invControllabilityMatrix A B v).rank = n`, and
   `Matrix.reachableSubmoduleUpTo A B v = ⊤` when $\mathbf{A}$ is invertible, together with
   corollaries for `LinearPlant`.

## Main declarations

- `Papers.«arxiv-2109.12562».card_schedAction`,
  `Papers.«arxiv-2109.12562».card_reducedSchedAction`.
- `Papers.«arxiv-2109.12562».card_schedAction_three_three`,
  `Papers.«arxiv-2109.12562».card_reducedSchedAction_three_three`,
  `Papers.«arxiv-2109.12562».card_reducedSchedAction_six_four`.
- `Papers.«arxiv-2109.12562».invControllabilityMatrix`,
  `Papers.«arxiv-2109.12562».invControllableSpan`,
  `Papers.«arxiv-2109.12562».vStepControllable_iff_invControllableSpan_eq_top`,
  `Papers.«arxiv-2109.12562».vStepControllable_iff_rank_eq`,
  `Papers.«arxiv-2109.12562».LinearPlant.rank_invControllabilityMatrix_eq`,
  `Papers.«arxiv-2109.12562».LinearPlant.reachableSubmoduleUpTo_eq_top`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Introduction notation (line 150): binomial and permutation counts `Nat.choose` and
    `Nat.descFactorial`.
  - Section II-A (lines 172–189, Eqs. (1)–(2)): `invControllabilityMatrix`,
    `invControllableSpan`, `vStepControllable_iff_invControllableSpan_eq_top`,
    `vStepControllable_iff_rank_eq`, `LinearPlant.rank_invControllabilityMatrix_eq`,
    `LinearPlant.reachableSubmoduleUpTo_eq_top`.
  - Section IV-C (line 640; Remark 4, line 663): `card_schedAction`.
  - Section V-B (footnote 3 at line 727; lines 745–747): `card_schedAction_three_three`,
    `card_reducedSchedAction`, `card_reducedSchedAction_three_three`.
  - Section V-C (line 776): `card_reducedSchedAction_six_four`.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2109_12562

/-! ### Scheduling action space cardinalities -/

section ActionCardinality

private abbrev PartialOptionInj (M K : ℕ) : Type :=
  { g : Fin M → Option (Fin K) // ∀ m₁ m₂ x, g m₁ = some x → g m₂ = some x → m₁ = m₂ }

private def schedValEquiv (N : ℕ) :
    { z : ℤ // -(N : ℤ) ≤ z ∧ z ≤ N ∧ z ≠ 0 } ≃ Fin (2 * N) where
  toFun z :=
    if hz : 0 < z.1 then
      ⟨(z.1 - 1).toNat, by
        have hb := z.2
        have hnat : ((z.1 - 1).toNat : ℤ) = z.1 - 1 := Int.toNat_of_nonneg (by omega)
        omega⟩
    else
      ⟨(z.1 + 2 * N).toNat, by
        have hb := z.2
        have hnat : ((z.1 + 2 * N).toNat : ℤ) = z.1 + 2 * N := Int.toNat_of_nonneg (by omega)
        omega⟩
  invFun k :=
    if hk : (k : ℕ) < N then
      ⟨(k : ℤ) + 1, by omega, by omega, by omega⟩
    else
      ⟨(k : ℤ) - 2 * N, by have := k.isLt; omega, by omega, by have := k.isLt; omega⟩
  left_inv z := by
    obtain ⟨z, hz1, hz2, hz0⟩ := z
    ext
    dsimp only
    by_cases hz : 0 < z
    · simp only [hz, ↓reduceDIte]
      have hnat : ((z - 1).toNat : ℤ) = z - 1 := Int.toNat_of_nonneg (by omega)
      have hlt : (z - 1).toNat < N := by omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [hz, ↓reduceDIte]
      have hnat : ((z + 2 * N).toNat : ℤ) = z + 2 * N := Int.toNat_of_nonneg (by omega)
      have hge : ¬ ((z + 2 * N).toNat < N) := by omega
      simp only [hge, ↓reduceDIte]
      omega
  right_inv k := by
    ext
    dsimp only
    by_cases hk : (k : ℕ) < N
    · simp only [hk, ↓reduceDIte]
      have hpos : (0 : ℤ) < (k : ℤ) + 1 := by omega
      simp only [hpos, ↓reduceDIte]
      rw [show (k : ℤ) + 1 - 1 = ((k : ℕ) : ℤ) by omega, Int.toNat_natCast]
    · simp only [hk, ↓reduceDIte]
      have hklt := k.isLt
      have hneg : ¬ ((0 : ℤ) < (k : ℤ) - 2 * N) := by omega
      simp only [hneg, ↓reduceDIte]
      rw [show (k : ℤ) - 2 * N + 2 * N = ((k : ℕ) : ℤ) by omega, Int.toNat_natCast]

private def reducedValEquiv (N : ℕ) : { z : Fin (N + 1) // z ≠ 0 } ≃ Fin N where
  toFun z := ⟨(z.1 : ℕ) - 1, by
    have hz0 : (z.1 : ℕ) ≠ 0 := fun h ↦ z.2 (Fin.ext h)
    have hlt := z.1.isLt
    omega⟩
  invFun k := ⟨⟨(k : ℕ) + 1, by omega⟩, fun h ↦ by
    have := congrArg Fin.val h
    simp at this⟩
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    ext
    have hz0 : (z : ℕ) ≠ 0 := fun h ↦ hz (Fin.ext h)
    dsimp only
    omega
  right_inv k := by
    ext
    dsimp only
    omega

private def schedActionEquivPartial (N M : ℕ) :
    SchedAction N M ≃ PartialOptionInj M (2 * N) where
  toFun a :=
    ⟨fun m ↦ if hm : a.alloc m = 0 then none
        else some (schedValEquiv N ⟨a.alloc m, (a.bounds m).1, (a.bounds m).2, hm⟩),
      fun m₁ m₂ x h₁ h₂ ↦ by
        by_contra hne
        dsimp only at h₁ h₂
        split_ifs at h₁ with h1
        split_ifs at h₂ with h2
        have hsome : some (schedValEquiv N ⟨a.alloc m₁, (a.bounds m₁).1, (a.bounds m₁).2, h1⟩) =
            some (schedValEquiv N ⟨a.alloc m₂, (a.bounds m₂).1, (a.bounds m₂).2, h2⟩) :=
          h₁.trans h₂.symm
        have heq := congrArg Subtype.val ((schedValEquiv N).injective (Option.some.inj hsome))
        exact a.injOn m₁ m₂ hne h1 heq⟩
  invFun g :=
    { alloc := fun m ↦ match g.1 m with
        | none => 0
        | some x => ((schedValEquiv N).symm x).1
      bounds := fun m ↦ by
        rcases Option.eq_none_or_eq_some (g.1 m) with h | ⟨x, h⟩
        · simp only [h]; exact ⟨by omega, by omega⟩
        · simp only [h]; exact ⟨((schedValEquiv N).symm x).2.1, ((schedValEquiv N).symm x).2.2.1⟩
      injOn := fun m₁ m₂ hne h0 heq ↦ by
        cases h₁ : g.1 m₁ with
        | none => exact h0 (by simp [h₁])
        | some x₁ =>
          cases h₂ : g.1 m₂ with
          | none =>
            simp only [h₁, h₂] at heq
            exact ((schedValEquiv N).symm x₁).2.2.2 heq
          | some x₂ =>
            simp only [h₁, h₂] at heq
            have hx : x₁ = x₂ :=
              (schedValEquiv N).symm.injective (Subtype.ext heq)
            exact hne (g.2 m₁ m₂ x₂ (hx ▸ h₁) h₂) }
  left_inv a := by
    ext m
    dsimp only
    split_ifs with h
    · simp [h]
    · simp
  right_inv g := by
    refine Subtype.ext (funext fun m ↦ ?_)
    dsimp only
    rcases Option.eq_none_or_eq_some (g.1 m) with h | ⟨x, h⟩
    · simp [h]
    · simp only [h, ((schedValEquiv N).symm x).2.2.2, ↓reduceDIte, Subtype.coe_eta,
        Equiv.apply_symm_apply]

private def reducedActionEquivPartial (N M : ℕ) :
    ReducedSchedAction N M ≃ PartialOptionInj M N where
  toFun a :=
    ⟨fun m ↦ if hm : a.alloc m = 0 then none else some (reducedValEquiv N ⟨a.alloc m, hm⟩),
      fun m₁ m₂ x h₁ h₂ ↦ by
        by_contra hne
        dsimp only at h₁ h₂
        split_ifs at h₁ with h1
        split_ifs at h₂ with h2
        have hsome : some (reducedValEquiv N ⟨a.alloc m₁, h1⟩) =
            some (reducedValEquiv N ⟨a.alloc m₂, h2⟩) := h₁.trans h₂.symm
        have heq := congrArg Subtype.val ((reducedValEquiv N).injective (Option.some.inj hsome))
        exact a.injOn m₁ m₂ hne h1 heq⟩
  invFun g :=
    { alloc := fun m ↦ match g.1 m with
        | none => 0
        | some x => ((reducedValEquiv N).symm x).1
      injOn := fun m₁ m₂ hne h0 heq ↦ by
        cases h₁ : g.1 m₁ with
        | none => exact h0 (by simp [h₁])
        | some x₁ =>
          cases h₂ : g.1 m₂ with
          | none =>
            simp only [h₁, h₂] at heq
            exact ((reducedValEquiv N).symm x₁).2 heq
          | some x₂ =>
            simp only [h₁, h₂] at heq
            have hx : x₁ = x₂ :=
              (reducedValEquiv N).symm.injective (Subtype.ext heq)
            exact hne (g.2 m₁ m₂ x₂ (hx ▸ h₁) h₂) }
  left_inv a := by
    ext m
    dsimp only
    split_ifs with h
    · simp [h]
    · simp
  right_inv g := by
    refine Subtype.ext (funext fun m ↦ ?_)
    dsimp only
    rcases Option.eq_none_or_eq_some (g.1 m) with h | ⟨x, h⟩
    · simp [h]
    · simp only [h, ((reducedValEquiv N).symm x).2, ↓reduceDIte, Subtype.coe_eta,
        Equiv.apply_symm_apply]

private lemma emb_heq_of_eq {α β : Type*} {S₁ S₂ : Finset α} (hS : S₁ = S₂)
    {f₁ : ↥S₁ ↪ β} {f₂ : ↥S₂ ↪ β}
    (hf : ∀ a (ha₁ : a ∈ S₁) (ha₂ : a ∈ S₂), f₁ ⟨a, ha₁⟩ = f₂ ⟨a, ha₂⟩) :
    HEq f₁ f₂ := by
  subst hS
  exact heq_of_eq (Function.Embedding.ext fun ⟨a, ha⟩ ↦ hf a ha ha)

private def partialOptionInjEquivSigma (M K : ℕ) :
    PartialOptionInj M K ≃ ((S : Finset (Fin M)) × (↥S ↪ Fin K)) where
  toFun g :=
    ⟨Finset.univ.filter fun m ↦ (g.1 m).isSome,
      { toFun := fun m ↦ Option.get (g.1 m.1) (Finset.mem_filter.mp m.2).2
        inj' := fun m₁ m₂ heq ↦ by
          dsimp only at heq
          have h1 := Option.get_mem (Finset.mem_filter.mp m₁.2).2
          have h2 := Option.get_mem (Finset.mem_filter.mp m₂.2).2
          rw [← heq] at h2
          exact Subtype.ext (g.2 m₁.1 m₂.1 _ h1 h2) }⟩
  invFun p :=
    ⟨fun m ↦ if hm : m ∈ p.1 then some (p.2 ⟨m, hm⟩) else none,
      fun m₁ m₂ x h₁ h₂ ↦ by
        dsimp only at h₁ h₂
        split_ifs at h₁ with hm1
        split_ifs at h₂ with hm2
        have hx : p.2 ⟨m₁, hm1⟩ = p.2 ⟨m₂, hm2⟩ :=
          (Option.some.inj h₁).trans (Option.some.inj h₂).symm
        exact congrArg Subtype.val (p.2.injective hx)⟩
  left_inv g := by
    refine Subtype.ext (funext fun m ↦ ?_)
    dsimp only
    split_ifs with hm
    · exact Option.some_get _
    · cases h : g.1 m with
      | none => rfl
      | some x =>
        exfalso
        apply hm
        simp [h]
  right_inv p := by
    rcases p with ⟨S, f⟩
    have hS : (Finset.univ.filter fun m ↦
        (if hm : m ∈ S then some (f ⟨m, hm⟩) else none).isSome) = S := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : m ∈ S <;> simp [hm]
    refine Sigma.ext hS (emb_heq_of_eq hS fun m hm1 hm2 ↦ ?_)
    simp

private lemma card_partialOptionInj (M K : ℕ)
    [Fintype (PartialOptionInj M K)] :
    Fintype.card (PartialOptionInj M K) =
      ∑ m ∈ Finset.range (M + 1), Nat.choose M m * Nat.descFactorial K m := by
  classical
  let _ : Fintype ((S : Finset (Fin M)) × (↥S ↪ Fin K)) := inferInstance
  rw [Fintype.card_congr (partialOptionInjEquivSigma M K), Fintype.card_sigma]
  have hterm : ∀ S : Finset (Fin M),
      Fintype.card (↥S ↪ Fin K) = Nat.descFactorial K S.card := fun S ↦ by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  simp_rw [hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin M)))) (t := Finset.range (M + 1))
    (g := Finset.card) (f := fun S ↦ Nat.descFactorial K S.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Finset (Fin M))).filter (fun S ↦ S.card = m) =
      Finset.powersetCard m Finset.univ := by
    ext S
    simp
  rw [hfilt]
  have hconst : ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin M)),
      Nat.descFactorial K S.card =
      ∑ _S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin M)),
        Nat.descFactorial K m :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of the full scheduling action space `SchedAction N M`:
$|\mathcal{A}| = \sum_{m=0}^{M} \binom{M}{m} \frac{(2N)!}{(2N - m)!}$. -/
theorem card_schedAction (N M : ℕ) :
    Fintype.card (SchedAction N M) =
      ∑ m ∈ Finset.range (M + 1), Nat.choose M m * Nat.descFactorial (2 * N) m := by
  classical
  rw [Fintype.card_congr (schedActionEquivPartial N M)]
  exact card_partialOptionInj M (2 * N)

/-- Exact cardinality of the reduced scheduling action space `ReducedSchedAction N M`:
$|\tilde{\mathcal{A}}| = \sum_{m=0}^{M} \binom{M}{m} \frac{N!}{(N - m)!}$. -/
theorem card_reducedSchedAction (N M : ℕ) :
    Fintype.card (ReducedSchedAction N M) =
      ∑ m ∈ Finset.range (M + 1), Nat.choose M m * Nat.descFactorial N m := by
  classical
  rw [Fintype.card_congr (reducedActionEquivPartial N M)]
  exact card_partialOptionInj M N

/-- Benchmark full scheduling action space cardinality for $N = 3$ plants and $M = 3$ channels. -/
theorem card_schedAction_three_three : Fintype.card (SchedAction 3 3) = 229 := by
  rw [card_schedAction]
  decide

/-- Benchmark reduced scheduling action space cardinality for $N = 3$ plants and $M = 3$
channels. -/
theorem card_reducedSchedAction_three_three : Fintype.card (ReducedSchedAction 3 3) = 34 := by
  rw [card_reducedSchedAction]
  decide

/-- Benchmark reduced scheduling action space cardinality for $N = 6$ plants and $M = 4$
channels. -/
theorem card_reducedSchedAction_six_four : Fintype.card (ReducedSchedAction 6 4) = 1045 := by
  rw [card_reducedSchedAction]
  decide

end ActionCardinality

/-! ### Nonsingular $v$-step controllability rank characterization -/

section NonsingularControllability

/-- The $v$-step inverse controllability matrix
$[\mathbf{A}^{-1}\mathbf{B}, \mathbf{A}^{-2}\mathbf{B}, \dots, \mathbf{A}^{-v}\mathbf{B}]$
with columns indexed by `Fin v × Fin m`. -/
noncomputable def invControllabilityMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) : Matrix (Fin n) (Fin v × Fin m) ℝ :=
  Matrix.of fun i ⟨k, j⟩ ↦ (A⁻¹ ^ ((k : ℕ) + 1) * B) i j

/-- Definitional characterization of `invControllabilityMatrix`. -/
theorem invControllabilityMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) :
    invControllabilityMatrix A B v = Matrix.of fun i ⟨k, j⟩ ↦ (A⁻¹ ^ ((k : ℕ) + 1) * B) i j := by
  unfold invControllabilityMatrix
  rfl

/-- Entrywise evaluation of `invControllabilityMatrix`. -/
@[simp, grind =]
lemma invControllabilityMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) (i : Fin n) (p : Fin v × Fin m) :
    invControllabilityMatrix A B v i p = (A⁻¹ ^ ((p.1 : ℕ) + 1) * B) i p.2 := by
  unfold invControllabilityMatrix
  rfl

/-- The $v$-step inverse controllability subspace
$\sum_{k=1}^{v} \mathrm{im}(\mathbf{A}^{-k} \mathbf{B}) \subseteq \mathbb{R}^n$. -/
noncomputable def invControllableSpan {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  ⨆ k ∈ Finset.Icc 1 v, LinearMap.range ((A⁻¹ ^ k * B).mulVecLin)

/-- Definitional characterization of `invControllableSpan`. -/
theorem invControllableSpan_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) :
    invControllableSpan A B v =
      ⨆ k ∈ Finset.Icc 1 v, LinearMap.range ((A⁻¹ ^ k * B).mulVecLin) := by
  unfold invControllableSpan
  rfl

/-- At horizon $0$, `invControllableSpan` is `⊥`. -/
@[simp, grind =]
lemma invControllableSpan_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    invControllableSpan A B 0 = ⊥ := by
  simp [invControllableSpan_def]

/-- One-step extension identity for `invControllableSpan`. -/
theorem invControllableSpan_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    invControllableSpan A B (k + 1) =
      invControllableSpan A B k ⊔ LinearMap.range ((A⁻¹ ^ (k + 1) * B).mulVecLin) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [invControllableSpan_def, invControllableSpan_def, hIcc, Finset.iSup_insert, sup_comm]

/-- Monotonicity of `invControllableSpan` with respect to the horizon $v$. -/
theorem invControllableSpan_mono {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Monotone (invControllableSpan A B) :=
  fun _ _ hv ↦ biSup_mono (Finset.Icc_subset_Icc_right hv)

/-- The column space of `invControllabilityMatrix A B v` coincides with
`invControllableSpan A B v`. -/
theorem range_invControllabilityMatrix_eq_invControllableSpan {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) :
    LinearMap.range (invControllabilityMatrix A B v).mulVecLin = invControllableSpan A B v := by
  refine le_antisymm ?_ (iSup₂_le fun r hr ↦ ?_)
  · rintro y ⟨u, rfl⟩
    have hsum : invControllabilityMatrix A B v *ᵥ u =
        ∑ k : Fin v, (A⁻¹ ^ ((k : ℕ) + 1) * B) *ᵥ fun j ↦ u (k, j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
        invControllabilityMatrix_apply]
    rw [mulVecLin_apply, hsum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hkmem : (k : ℕ) + 1 ∈ Finset.Icc 1 v :=
      Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
    rw [invControllableSpan_def]
    exact le_biSup (fun j ↦ LinearMap.range ((A⁻¹ ^ j * B).mulVecLin)) hkmem
      ⟨fun j ↦ u (k, j), rfl⟩
  · rintro y ⟨w, rfl⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrv : r ≤ v := (Finset.mem_Icc.mp hr).2
    let k₀ : Fin v := ⟨r - 1, by omega⟩
    refine ⟨fun p ↦ if p.1 = k₀ then w p.2 else 0, ?_⟩
    ext i
    simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      invControllabilityMatrix_apply]
    rw [Finset.sum_eq_single k₀
      (fun k _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [k₀, show r - 1 + 1 = r by omega]

/-- `invControllableSpan A B v = ⊤` holds if and only if `invControllabilityMatrix A B v` has
full row rank $n$. -/
theorem invControllableSpan_eq_top_iff_rank_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) :
    invControllableSpan A B v = ⊤ ↔ (invControllabilityMatrix A B v).rank = n := by
  rw [← range_invControllabilityMatrix_eq_invControllableSpan, Matrix.rank]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fin_fun]
  · intro h
    refine Submodule.eq_top_of_finrank_eq ?_
    rwa [Module.finrank_fin_fun]

private lemma inv_mul_self_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma mul_inv_self_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma pow_mul_inv_pow_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (k : ℕ) :
    A ^ k * A⁻¹ ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      A ^ (k + 1) * A⁻¹ ^ (k + 1) = A ^ k * (A * A⁻¹) * A⁻¹ ^ k := by
        rw [pow_succ, pow_succ']
        simp only [Matrix.mul_assoc]
      _ = A ^ k * A⁻¹ ^ k := by rw [mul_inv_self_of_isUnit hA, Matrix.mul_one]
      _ = 1 := ih

private lemma inv_pow_mul_pow_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (k : ℕ) :
    A⁻¹ ^ k * A ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      A⁻¹ ^ (k + 1) * A ^ (k + 1) = A⁻¹ ^ k * (A⁻¹ * A) * A ^ k := by
        rw [pow_succ, pow_succ']
        simp only [Matrix.mul_assoc]
      _ = A⁻¹ ^ k * A ^ k := by rw [inv_mul_self_of_isUnit hA, Matrix.mul_one]
      _ = 1 := ih

private lemma sub_inv_pow_mul_pow_mem_invControllableSpan {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (k : ℕ) :
    x - (A⁻¹ ^ k * (A + B * K) ^ k) *ᵥ x ∈ invControllableSpan A B k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem_prev : x - (A⁻¹ ^ k * (A + B * K) ^ k) *ᵥ x ∈ invControllableSpan A B (k + 1) :=
      invControllableSpan_mono A B (Nat.le_succ k) ih
    have hstep :
        (A⁻¹ ^ k * (A + B * K) ^ k) *ᵥ x -
          (A⁻¹ ^ (k + 1) * (A + B * K) ^ (k + 1)) *ᵥ x =
          (A⁻¹ ^ (k + 1) * B) *ᵥ (-(K *ᵥ ((A + B * K) ^ k *ᵥ x))) := by
      have hAinv : A⁻¹ ^ (k + 1) * A = A⁻¹ ^ k := by
        rw [pow_succ, Matrix.mul_assoc, inv_mul_self_of_isUnit hA, Matrix.mul_one]
      have hmat :
          A⁻¹ ^ k * (A + B * K) ^ k - A⁻¹ ^ (k + 1) * (A + B * K) ^ (k + 1) =
            -((A⁻¹ ^ (k + 1) * B) * (K * (A + B * K) ^ k)) := by
        calc
          A⁻¹ ^ k * (A + B * K) ^ k - A⁻¹ ^ (k + 1) * (A + B * K) ^ (k + 1) =
              (A⁻¹ ^ (k + 1) * A) * (A + B * K) ^ k -
                (A⁻¹ ^ (k + 1) * (A + B * K)) * (A + B * K) ^ k := by
            rw [hAinv, pow_succ' (A + B * K) k, Matrix.mul_assoc]
          _ = (A⁻¹ ^ (k + 1) * A - A⁻¹ ^ (k + 1) * (A + B * K)) * (A + B * K) ^ k := by
            rw [Matrix.sub_mul]
          _ = -((A⁻¹ ^ (k + 1) * B) * (K * (A + B * K) ^ k)) := by
            rw [Matrix.mul_add, sub_add_eq_sub_sub, sub_self, zero_sub, neg_mul]
            simp only [Matrix.mul_assoc]
      rw [← sub_mulVec, hmat, neg_mulVec]
      simp only [← mulVec_mulVec, mulVec_neg]
    have hmem_step : (A⁻¹ ^ (k + 1) * B) *ᵥ (-(K *ᵥ ((A + B * K) ^ k *ᵥ x))) ∈
        invControllableSpan A B (k + 1) := by
      rw [invControllableSpan_succ]
      exact Submodule.mem_sup_right ⟨-(K *ᵥ ((A + B * K) ^ k *ᵥ x)), rfl⟩
    have hsplit :
        x - (A⁻¹ ^ (k + 1) * (A + B * K) ^ (k + 1)) *ᵥ x =
          (x - (A⁻¹ ^ k * (A + B * K) ^ k) *ᵥ x) +
            ((A⁻¹ ^ k * (A + B * K) ^ k) *ᵥ x -
              (A⁻¹ ^ (k + 1) * (A + B * K) ^ (k + 1)) *ᵥ x) := by
      abel
    rw [hsplit]
    exact add_mem hmem_prev (hstep ▸ hmem_step)

private lemma map_inv_mulVecLin_invControllableSpan {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    Submodule.map A⁻¹.mulVecLin (LinearMap.range B.mulVecLin ⊔ invControllableSpan A B k) =
      invControllableSpan A B (k + 1) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    refine sup_le ?_ ?_
    · rintro y ⟨u, rfl⟩
      change A⁻¹ *ᵥ (B *ᵥ u) ∈ invControllableSpan A B (k + 1)
      rw [mulVec_mulVec, invControllableSpan_def]
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      exact le_biSup (fun j ↦ LinearMap.range ((A⁻¹ ^ j * B).mulVecLin)) h1 ⟨u, by simp⟩
    · rw [invControllableSpan_def]
      refine iSup₂_le fun r hr ↦ ?_
      rintro y ⟨w, rfl⟩
      change A⁻¹ *ᵥ ((A⁻¹ ^ r * B) *ᵥ w) ∈ invControllableSpan A B (k + 1)
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
      have hr' : r + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [invControllableSpan_def]
      exact le_biSup (fun j ↦ LinearMap.range ((A⁻¹ ^ j * B).mulVecLin)) hr' ⟨w, rfl⟩
  · rw [invControllableSpan_def]
    refine iSup₂_le fun r hr ↦ ?_
    rintro y ⟨w, rfl⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk : r ≤ k + 1 := (Finset.mem_Icc.mp hr).2
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · refine ⟨B *ᵥ w, Submodule.mem_sup_left ⟨w, rfl⟩, ?_⟩
      change A⁻¹ *ᵥ (B *ᵥ w) = (A⁻¹ ^ 1 * B) *ᵥ w
      rw [mulVec_mulVec, pow_one]
    · have hr' : r - 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨(A⁻¹ ^ (r - 1) * B) *ᵥ w, Submodule.mem_sup_right ?_, ?_⟩
      · rw [invControllableSpan_def]
        exact le_biSup (fun j ↦ LinearMap.range ((A⁻¹ ^ j * B).mulVecLin)) hr' ⟨w, rfl⟩
      · change A⁻¹ *ᵥ ((A⁻¹ ^ (r - 1) * B) *ᵥ w) = (A⁻¹ ^ r * B) *ᵥ w
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show r - 1 + 1 = r by omega]

private lemma mem_invControllableSpan_succ_iff {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (x : Fin n → ℝ) :
    x ∈ invControllableSpan A B (k + 1) ↔
      A *ᵥ x ∈ LinearMap.range B.mulVecLin ⊔ invControllableSpan A B k := by
  rw [← map_inv_mulVecLin_invControllableSpan A B k]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change A *ᵥ (A⁻¹ *ᵥ y) ∈ _
    rwa [mulVec_mulVec, mul_inv_self_of_isUnit hA, one_mulVec]
  · intro hx
    refine ⟨A *ᵥ x, hx, ?_⟩
    change A⁻¹ *ᵥ (A *ᵥ x) = x
    rw [mulVec_mulVec, inv_mul_self_of_isUnit hA, one_mulVec]

private lemma exists_feedback_along_flag {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (B : Matrix (Fin n) (Fin m) ℝ) :
    ∀ k : ℕ, ∃ K : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      ∀ j < k, ∀ x ∈ invControllableSpan A B (j + 1),
        A *ᵥ x + B *ᵥ K x ∈ invControllableSpan A B j := by
  intro k
  induction k with
  | zero => exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    obtain ⟨K₀, hK₀⟩ := ih
    let V : ℕ → Submodule ℝ (Fin n → ℝ) := invControllableSpan A B
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (V k)
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (V (k + 1))
    let U : Submodule ℝ (Fin n → ℝ) := V (k + 1) ⊓ C
    let Q : Submodule ℝ (Fin n → ℝ) := V k ⊔ W
    have hVk : V k ≤ V (k + 1) := invControllableSpan_mono A B (Nat.le_succ k)
    have hVU : V k ⊔ U = V (k + 1) := by
      refine le_antisymm (sup_le hVk inf_le_left) fun x hx ↦ ?_
      have htop : x ∈ V k ⊔ C := hC.codisjoint.eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp htop
      have hcV : c ∈ V (k + 1) := by
        have hsub : a + c - a ∈ V (k + 1) := sub_mem hx (hVk ha)
        simpa using hsub
      exact Submodule.mem_sup.mpr ⟨a, ha, c, ⟨hcV, hc⟩, rfl⟩
    have hUQ : IsCompl U Q := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        rintro z ⟨hzV, hzC⟩ hzQ
        obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hzQ
        have hwV : w ∈ V (k + 1) := by
          have hsub : a + w - a ∈ V (k + 1) := sub_mem hzV (hVk ha)
          simpa using hsub
        have hw0 : w = 0 := Submodule.disjoint_def.mp hW.disjoint w hwV hw
        have haC : a ∈ C := by simpa [hw0] using hzC
        have ha0 : a = 0 := Submodule.disjoint_def.mp hC.disjoint a ha haC
        simp [ha0, hw0]
      · rw [codisjoint_iff, Submodule.eq_top_iff']
        intro x
        have htop1 : x ∈ V (k + 1) ⊔ W := hW.codisjoint.eq_top ▸ Submodule.mem_top
        obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp htop1
        rw [← hVU] at hy
        obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hy
        refine Submodule.mem_sup.mpr ⟨u, hu, a + w, Submodule.mem_sup.mpr ⟨a, ha, w, hw, rfl⟩, ?_⟩
        abel
    have hUQ' : IsCompl (LinearMap.range U.subtype) Q := by
      simpa [Submodule.range_subtype] using hUQ
    let π : (Fin n → ℝ) →ₗ[ℝ] U :=
      LinearMap.linearProjOfIsCompl Q U.subtype (Submodule.injective_subtype U) hUQ'
    let b : Module.Basis (Fin (Module.finrank ℝ U)) ℝ U := Module.finBasis ℝ U
    have hbasis : ∀ i, ∃ (u : Fin m → ℝ) (y : Fin n → ℝ),
        y ∈ V k ∧ A *ᵥ (b i : Fin n → ℝ) = B *ᵥ u + y := fun i ↦ by
      have hmem : (b i : Fin n → ℝ) ∈ V (k + 1) := (b i).2.1
      rw [mem_invControllableSpan_succ_iff hA] at hmem
      obtain ⟨z, ⟨u, rfl⟩, y, hy, heq⟩ := Submodule.mem_sup.mp hmem
      exact ⟨u, y, hy, heq.symm⟩
    let uFun : Fin (Module.finrank ℝ U) → (Fin m → ℝ) := fun i ↦ Classical.choose (hbasis i)
    let L : U →ₗ[ℝ] (Fin m → ℝ) := b.constr ℝ fun i ↦ -uFun i
    have hLU : ∀ u : U, A *ᵥ (u : Fin n → ℝ) + B *ᵥ L u ∈ V k := by
      let F : U →ₗ[ℝ] (Fin n → ℝ) := A.mulVecLin.comp U.subtype + B.mulVecLin.comp L
      change ∀ u : U, u ∈ (V k).comap F
      have htop : (⊤ : Submodule ℝ U) ≤ (V k).comap F := by
        rw [← b.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change A *ᵥ (b i : Fin n → ℝ) + B *ᵥ L (b i) ∈ V k
        obtain ⟨y, hy, heq⟩ := Classical.choose_spec (hbasis i)
        have hLbi : L (b i) = -uFun i := b.constr_basis ℝ _ i
        rw [hLbi, heq, mulVec_neg]
        have hcancel : B *ᵥ Classical.choose (hbasis i) + y + -(B *ᵥ uFun i) = y := by
          change B *ᵥ uFun i + y + -(B *ᵥ uFun i) = y
          abel
        rwa [hcancel]
      intro u
      exact htop Submodule.mem_top
    let K₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := K₀ - K₀.comp (U.subtype.comp π) + L.comp π
    refine ⟨K₁, fun j hj x hx ↦ ?_⟩
    have hK₁_Vk : ∀ z ∈ V k, K₁ z = K₀ z := fun z hz ↦ by
      have hzQ : z ∈ Q := Submodule.mem_sup_left hz
      have hπz : π z = 0 :=
        LinearMap.linearProjOfIsCompl_apply_right' Q U.subtype (Submodule.injective_subtype U)
          hUQ' z hzQ
      simp [K₁, hπz]
    have hK₁_U : ∀ u : U, K₁ (u : Fin n → ℝ) = L u := fun u ↦ by
      have hπu : π (U.subtype u) = u :=
        LinearMap.linearProjOfIsCompl_apply_left Q U.subtype (Submodule.injective_subtype U)
          hUQ' u
      change K₀ (U.subtype u) - K₀ (U.subtype (π (U.subtype u))) + L (π (U.subtype u)) = L u
      rw [hπu, sub_self, zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · have hxVk : x ∈ V k := invControllableSpan_mono A B (by omega) hx
      rw [hK₁_Vk x hxVk]
      exact hK₀ j hjk x hx
    · change x ∈ V (j + 1) at hx
      rw [← hVU] at hx
      obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
      have ha_step : A *ᵥ a + B *ᵥ K₁ a ∈ V j := by
        rw [hK₁_Vk a ha]
        rcases j with _ | k'
        · have ha0 : a = 0 := by simpa [V] using ha
          simp [ha0, V]
        · exact invControllableSpan_mono A B (Nat.le_succ k') (hK₀ k' (Nat.lt_succ_self k') a ha)
      have hu_step : A *ᵥ u + B *ᵥ K₁ u ∈ V j := by
        have hku := hK₁_U ⟨u, hu⟩
        change K₁ u = L ⟨u, hu⟩ at hku
        rw [hku]
        exact hLU ⟨u, hu⟩
      have hsum : A *ᵥ (a + u) + B *ᵥ K₁ (a + u) =
          (A *ᵥ a + B *ᵥ K₁ a) + (A *ᵥ u + B *ᵥ K₁ u) := by
        simp only [mulVec_add, map_add]
        abel
      rw [hsum]
      exact add_mem ha_step hu_step

/-- Nonsingular $v$-step controllability equivalence: when `A` is invertible, there exists a
feedback matrix `K` with `(A + B * K) ^ v = 0` if and only if `invControllableSpan A B v = ⊤`. -/
theorem vStepControllable_iff_invControllableSpan_eq_top {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) (hA : IsUnit A) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K) ^ v = 0) ↔
      invControllableSpan A B v = ⊤ := by
  constructor
  · rintro ⟨K, hK⟩
    rw [Submodule.eq_top_iff']
    intro x
    have hmem := sub_inv_pow_mul_pow_mem_invControllableSpan hA B K x v
    simpa [hK] using hmem
  · intro htop
    obtain ⟨K_lin, hK_lin⟩ := exists_feedback_along_flag hA B v
    let K : Matrix (Fin m) (Fin n) ℝ := LinearMap.toMatrix' K_lin
    refine ⟨K, ?_⟩
    have hK_mulVec : ∀ x : Fin n → ℝ, K *ᵥ x = K_lin x := fun x ↦ by
      change (Matrix.toLin' (LinearMap.toMatrix' K_lin)) x = K_lin x
      rw [Matrix.toLin'_toMatrix']
    have hpow : ∀ t ≤ v, ∀ x : Fin n → ℝ,
        ((A + B * K) ^ t) *ᵥ x ∈ invControllableSpan A B (v - t) := by
      intro t ht x
      induction t with
      | zero =>
        simp only [pow_zero, one_mulVec, Nat.sub_zero, htop, Submodule.mem_top]
      | succ t ih =>
        have hy : ((A + B * K) ^ t) *ᵥ x ∈ invControllableSpan A B ((v - (t + 1)) + 1) := by
          have hsub : v - t = (v - (t + 1)) + 1 := by omega
          exact hsub ▸ ih (by omega)
        have hstep := hK_lin (v - (t + 1)) (by omega) (((A + B * K) ^ t) *ᵥ x) hy
        rw [pow_succ', ← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, hK_mulVec]
        exact hstep
    ext i j
    have hv := hpow v le_rfl (Pi.single j 1)
    simp only [Nat.sub_self, invControllableSpan_zero, Submodule.mem_bot] at hv
    have hij := congrFun hv i
    simpa [Matrix.mulVec_single] using hij

/-- Nonsingular $v$-step controllability rank remark: when `A` is invertible, there exists a
feedback matrix `K` with `(A + B * K) ^ v = 0` if and only if
`(invControllabilityMatrix A B v).rank = n`. -/
theorem vStepControllable_iff_rank_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) (hA : IsUnit A) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K) ^ v = 0) ↔
      (invControllabilityMatrix A B v).rank = n := by
  rw [vStepControllable_iff_invControllableSpan_eq_top A B v hA,
    invControllableSpan_eq_top_iff_rank_eq]

private lemma map_pow_mulVecLin_invControllableSpan {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) :
    Submodule.map (A ^ v).mulVecLin (invControllableSpan A B v) =
      Matrix.reachableSubmoduleUpTo A B v := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, invControllableSpan_def]
    refine iSup₂_le fun k hk ↦ ?_
    rintro y ⟨w, rfl⟩
    change (A ^ v) *ᵥ ((A⁻¹ ^ k * B) *ᵥ w) ∈ Matrix.reachableSubmoduleUpTo A B v
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkv : k ≤ v := (Finset.mem_Icc.mp hk).2
    have hpow : A ^ v * (A⁻¹ ^ k * B) = A ^ (v - k) * B := by
      nth_rw 1 [← Nat.sub_add_cancel hkv]
      rw [pow_add, Matrix.mul_assoc, ← Matrix.mul_assoc (A ^ k),
        pow_mul_inv_pow_of_isUnit hA k, Matrix.one_mul]
    rw [mulVec_mulVec, hpow]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) w
  · rw [Matrix.reachableSubmoduleUpTo_def]
    refine iSup₂_le fun j hj ↦ ?_
    rintro y ⟨w, rfl⟩
    have hjv : j < v := Finset.mem_range.mp hj
    have hkv : v - j ∈ Finset.Icc 1 v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨(A⁻¹ ^ (v - j) * B) *ᵥ w, ?_, ?_⟩
    · rw [invControllableSpan_def]
      exact le_biSup (fun k ↦ LinearMap.range ((A⁻¹ ^ k * B).mulVecLin)) hkv ⟨w, rfl⟩
    · change (A ^ v) *ᵥ ((A⁻¹ ^ (v - j) * B) *ᵥ w) = (A ^ j * B) *ᵥ w
      have hpow : A ^ v * (A⁻¹ ^ (v - j) * B) = A ^ j * B := by
        nth_rw 1 [show v = j + (v - j) by omega]
        rw [pow_add, Matrix.mul_assoc, ← Matrix.mul_assoc (A ^ (v - j)),
          pow_mul_inv_pow_of_isUnit hA (v - j), Matrix.one_mul]
      rw [mulVec_mulVec, hpow]

/-- When `A` is invertible, `invControllableSpan A B v = ⊤` is equivalent to
`Matrix.reachableSubmoduleUpTo A B v = ⊤`. -/
theorem invControllableSpan_eq_top_iff_reachableSubmoduleUpTo_eq_top {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) (hA : IsUnit A) :
    invControllableSpan A B v = ⊤ ↔ Matrix.reachableSubmoduleUpTo A B v = ⊤ := by
  rw [← map_pow_mulVecLin_invControllableSpan hA B v]
  constructor
  · intro h
    rw [h, Submodule.eq_top_iff']
    intro y
    refine ⟨(A⁻¹ ^ v) *ᵥ y, Submodule.mem_top, ?_⟩
    change (A ^ v) *ᵥ ((A⁻¹ ^ v) *ᵥ y) = y
    rw [mulVec_mulVec, pow_mul_inv_pow_of_isUnit hA v, one_mulVec]
  · intro h
    rw [Submodule.eq_top_iff']
    intro x
    have hx : (A ^ v) *ᵥ x ∈ Submodule.map (A ^ v).mulVecLin (invControllableSpan A B v) :=
      h ▸ Submodule.mem_top
    obtain ⟨s, hs, hxs⟩ := hx
    change (A ^ v) *ᵥ s = (A ^ v) *ᵥ x at hxs
    have heq : s = x := by
      have hmul := congrArg (fun z ↦ (A⁻¹ ^ v) *ᵥ z) hxs
      rw [mulVec_mulVec, mulVec_mulVec, inv_pow_mul_pow_of_isUnit hA v, one_mulVec,
        one_mulVec] at hmul
      exact hmul
    exact heq ▸ hs

/-- When `A` is invertible, $v$-step deadbeat controllability is equivalent to
`Matrix.reachableSubmoduleUpTo A B v = ⊤`. -/
theorem vStepControllable_iff_reachableSubmoduleUpTo_eq_top {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) (hA : IsUnit A) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K) ^ v = 0) ↔
      Matrix.reachableSubmoduleUpTo A B v = ⊤ := by
  rw [vStepControllable_iff_invControllableSpan_eq_top A B v hA,
    invControllableSpan_eq_top_iff_reachableSubmoduleUpTo_eq_top A B v hA]

/-- When `A` is invertible, full rank `(invControllabilityMatrix A B v).rank = n` is equivalent
to `Matrix.reachableSubmoduleUpTo A B v = ⊤`. -/
theorem rank_invControllabilityMatrix_eq_iff_reachableSubmoduleUpTo_eq_top {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (v : ℕ) (hA : IsUnit A) :
    (invControllabilityMatrix A B v).rank = n ↔ Matrix.reachableSubmoduleUpTo A B v = ⊤ := by
  rw [← invControllableSpan_eq_top_iff_rank_eq,
    invControllableSpan_eq_top_iff_reachableSubmoduleUpTo_eq_top A B v hA]

namespace LinearPlant

/-- For a `LinearPlant` with invertible transition matrix `P.A`, the $v_i$-step reachable
submodule `Matrix.reachableSubmoduleUpTo P.A P.B P.v` equals `⊤`. -/
theorem reachableSubmoduleUpTo_eq_top (P : LinearPlant) (hA : IsUnit P.A) :
    Matrix.reachableSubmoduleUpTo P.A P.B P.v = ⊤ :=
  (vStepControllable_iff_reachableSubmoduleUpTo_eq_top P.A P.B P.v hA).mp
    ⟨P.Ktilde, P.hDeadbeat⟩

/-- For a `LinearPlant` with invertible transition matrix `P.A`, the inverse controllability
matrix `invControllabilityMatrix P.A P.B P.v` has full row rank `P.n`. -/
theorem rank_invControllabilityMatrix_eq (P : LinearPlant) (hA : IsUnit P.A) :
    (invControllabilityMatrix P.A P.B P.v).rank = P.n :=
  (vStepControllable_iff_rank_eq P.A P.B P.v hA).mp ⟨P.Ktilde, P.hDeadbeat⟩

/-- For a `LinearPlant` with invertible transition matrix `P.A`, the $v_i$-step reachable
submodule `Matrix.reachableSubmoduleUpTo P.A P.B P.v` has dimension `P.n`. -/
theorem finrank_reachableSubmoduleUpTo_eq (P : LinearPlant) (hA : IsUnit P.A) :
    Module.finrank ℝ (Matrix.reachableSubmoduleUpTo P.A P.B P.v) = P.n := by
  rw [P.reachableSubmoduleUpTo_eq_top hA, finrank_top, Module.finrank_fin_fun]

end LinearPlant

end NonsingularControllability

end Papers.arxiv_2109_12562
