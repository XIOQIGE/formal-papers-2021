module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Simplicial-like Identities
   for The Paths and The Regular Paths on Discrete Sets", arXiv:2107.09868,
   https://arxiv.org/abs/2107.09868. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09868.RegularSimplicial
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Regular Weighted Boundary Operators and Anti-Commutators

Subsection 3.2 of Shiquan Ren, *"Simplicial-like Identities for The Paths and The Regular Paths on
Discrete Sets"*, `arXiv:2107.09868v1`, formalized under standard Lean axioms.

## Main declarations
- `regularPartialSucc_regElemPath`, `regularDiff_regElemPath`,
  `weightedBoundarySucc_mem_irregularSubmodule`, `weightedCoboundary_mem_regularSubmodule`,
  `regularPathInner_regularWeightedCoboundary`, `regularBoundaryAnticommutator_eq_zero`,
  `regularCoboundaryAnticommutator_eq_zero`, `regularDiffAnticommutator_regElemPath_eq_sum`,
  `regularCoboundaryAnticommutator_regElemPath_eq_sum`,
  `regularPartialAnticommutatorSuccSucc_regElemPath_eq_repairedSum`.

## Source correspondence
- `main.tex` (`arXiv:2107.09868v1`): Definitions 3.3–3.5, Lemma 3.2, eqs. (3.4)–(3.5),
  eqs. (3.10)–(3.11), Proposition 3.3, eqs. (3.12)–(3.13), and Remark 6.

## Formalization notes
- Lemma 3.2 eq. (3.4), Proposition 3.3 eq. (3.12), and Remark 6: sign reversal at `main.tex:1451`
  gives nonzero RHS (`counterexample_lemma_3_2_1_eq_a`, `counterexample_prop_3_2_88_eq_aa`),
  whereas both $(\tilde{\partial}^f, \tilde{\partial}^g) = 0$ and $(\tilde{d}^f, \tilde{d}^g) = 0$
  hold on $\mathcal{R}_*(V)$ (`regularPartialAnticommutatorSuccSucc_regElemPath_eq_repairedSum`).
-/

@[expose] public section
namespace Papers.arxiv_2107_09868
open PathComplex

private lemma succAbove_lt {N : ℕ} (i : Fin (N + 1)) {k : Fin N} (h : k.val < i.val) :
    i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k h
private lemma succAbove_ge {N : ℕ} (i : Fin (N + 1)) {k : Fin N} (h : i.val ≤ k.val) :
    i.succAbove k = k.succ := Fin.succAbove_of_le_castSucc i k h
private lemma insertNth_lt {V : Type*} {n : ℕ} (j : Fin (n + 2)) {x : Fin (n + 2)}
    (h : x.val < j.val) (v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j v p x = p ⟨x.val, by omega⟩ := by
  simpa [show j.succAbove ⟨x.val, by omega⟩ = x by rw [succAbove_lt j (by dsimp; omega)]; rfl]
    using Fin.insertNth_apply_succAbove (α := fun _ ↦ V) j v p ⟨x.val, by omega⟩
private lemma insertNth_gt {V : Type*} {n : ℕ} (j : Fin (n + 2)) {x : Fin (n + 2)}
    (h : j.val < x.val) (v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j v p x = p ⟨x.val - 1, by omega⟩ := by
  simpa [show j.succAbove ⟨x.val - 1, by omega⟩ = x by
    rw [succAbove_ge j (by dsimp; omega)]; ext; dsimp; omega]
    using Fin.insertNth_apply_succAbove (α := fun _ ↦ V) j v p ⟨x.val - 1, by omega⟩
private lemma insertNth_castSucc_comm {V : Type*} {n : ℕ} {i j : Fin (n + 2)} (hij : i.val ≤ j.val)
    (u v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc u (Fin.insertNth (α := fun _ ↦ V) j v p) =
      Fin.insertNth (α := fun _ ↦ V) j.succ v (Fin.insertNth (α := fun _ ↦ V) i u p) := by
  rw [Fin.insertNth_insertNth, succAbove_ge i.castSucc hij,
    Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij), Fin.castPred_castSucc]
private lemma comp_insertNth {W V : Type*} {n : ℕ} (g : W → V) (j : Fin (n + 2)) (a : W)
    (q : Fin (n + 1) → W) : g ∘ j.insertNth a q = j.insertNth (g a) (g ∘ q) := by
  ext x; rcases eq_or_ne x j with rfl | h; · simp
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq h; simp
private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
private def adjPairSwap {N : ℕ} (x : Fin (N + 2) × Fin (N + 1)) : Fin (N + 2) × Fin (N + 1) :=
  if h : x.1.val ≤ x.2.val then (x.2.succ, ⟨x.1.val, by omega⟩)
  else (x.2.castSucc, ⟨x.1.val - 1, by omega⟩)
private lemma adjPairSwap_involutive {N : ℕ} : Function.Involutive (adjPairSwap (N := N)) := by
  rintro ⟨a, b⟩; dsimp [adjPairSwap]; split_ifs with h₁ h₂ h₃
  · simp only [Fin.val_succ] at h₂; omega
  · ext <;> simp
  · ext <;> simp; omega
  · simp only [Fin.val_castSucc] at h₃; omega
private lemma sum_prod_adjPair_eq {N : ℕ} {M : Type*} [AddCommMonoid M]
    (F G : Fin (N + 2) → Fin (N + 1) → M)
    (hcancel : ∀ (i : Fin (N + 2)) (k : Fin (N + 1)), i ≠ k.castSucc → i ≠ k.succ →
      F i k + G (adjPairSwap (i, k)).1 (adjPairSwap (i, k)).2 = 0) :
    (∑ k : Fin (N + 1), ∑ i : Fin (N + 2), F i k) + (∑ k : Fin (N + 1), ∑ i : Fin (N + 2), G i k) =
      ∑ k : Fin (N + 1), ((F k.castSucc k + G k.succ k) + (F k.succ k + G k.castSucc k)) := by
  let e := adjPairSwap_involutive.toPerm (adjPairSwap (N := N))
  rw [Finset.sum_comm (f := fun k i ↦ F i k), Finset.sum_comm (f := fun k i ↦ G i k),
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp e (fun y ↦ G y.1 y.2),
    ← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ,
      (F i k + G (e (i, k)).1 (e (i, k)).2) = 0 := Finset.sum_eq_zero fun i hi ↦
    hcancel i k (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  have h₁ : e (k.castSucc, k) = (k.succ, k) := by
    dsimp [e, adjPairSwap]; split_ifs <;> first | rfl | omega
  have h₂ : e (k.succ, k) = (k.castSucc, k) := by
    dsimp [e, adjPairSwap]; split_ifs <;> [omega; (ext <;> simp)]
  dsimp only; rw [hrest, add_zero, h₁, h₂]
private lemma anticommutator_sum_expand {V M₁ M₂ M₃ : Type*} [Fintype V] [AddCommMonoid M₁]
    [Module ℝ M₁] [AddCommMonoid M₂] [Module ℝ M₂] [AddCommMonoid M₃] [Module ℝ M₃] (f g : V → ℝ)
    (A : V → M₂ →ₗ[ℝ] M₃) (B : V → M₁ →ₗ[ℝ] M₂) :
    (∑ v : V, f v • A v).comp (∑ u : V, g u • B u) +
      (∑ u : V, g u • A u).comp (∑ v : V, f v • B v) =
      ∑ v : V, ∑ u : V, (f v * g u) • ((A v).comp (B u) + (A u).comp (B v)) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, smul_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x_1 x_2 ↦ (g x_1 * f x_2) • A x_2 (B x_1 x))]
  simp_rw [mul_comm (g _) (f _)]
/-- Boundary-guarded Kronecker delta $\delta(w, p_k)$ ($0$ outside $[0, n]$). -/
noncomputable def pathVertexDelta {V : Type*} {n : ℕ} (w : V) (p : Fin (n + 1) → V) (k : ℤ) : ℝ :=
  if hk : 0 ≤ k ∧ k < n + 1 then kroneckerDelta w (p ⟨k.toNat, by omega⟩) else 0
/-- Boundary-guarded complementary indicator $\epsilon(w, p_k)$ ($1$ outside $[0, n]$). -/
noncomputable def pathVertexEps {V : Type*} {n : ℕ} (w : V) (p : Fin (n + 1) → V) (k : ℤ) : ℝ :=
  if hk : 0 ≤ k ∧ k < n + 1 then complementDelta w (p ⟨k.toNat, by omega⟩) else 1
/-- Boundary-guarded pair indicator $\epsilon(p_a, p_b)$ ($1$ outside $[0, n]^2$). -/
noncomputable def pathPairEps {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) (a b : ℤ) : ℝ :=
  if h : (0 ≤ a ∧ a < n + 1) ∧ (0 ≤ b ∧ b < n + 1) then
    complementDelta (p ⟨a.toNat, by omega⟩) (p ⟨b.toNat, by omega⟩) else 1
/-- Deletion of the adjacent vertex pair $(q_k, q_{k+1})$ from $q : \mathrm{Fin}(m + 3) \to V$. -/
def deleteAdj {V : Type*} {m : ℕ} (q : Fin (m + 3) → V) (k : Fin (m + 2)) : Fin (m + 1) → V :=
  (q ∘ k.succ.succAbove) ∘ k.succAbove
private lemma comp_castSucc_succAbove_eq_deleteAdj {V : Type*} {m : ℕ} (q : Fin (m + 3) → V)
    (k : Fin (m + 2)) : (q ∘ k.castSucc.succAbove) ∘ k.succAbove = deleteAdj q k := by
  ext t; simp only [deleteAdj, Function.comp_apply]; by_cases htk : t.val < k.val
  · rw [succAbove_lt k htk, succAbove_lt k.castSucc (by dsimp; omega),
      succAbove_lt k.succ (by dsimp; omega)]
  · rw [succAbove_ge k (by omega), succAbove_ge k.castSucc (by dsimp; omega),
      succAbove_ge k.succ (by dsimp; omega)]
private lemma regularWeightedFaceSucc_eq_pathPairEps {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (i : Fin (m + 2)) (p : RegularElementaryPath V (m + 1)) :
    regularWeightedFaceSucc f m i (regElemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * f (p.1 i) * pathPairEps p.1 ((i : ℤ) - 1) ((i : ℤ) + 1)) •
        regularProj V m (elemPath (p.1 ∘ i.succAbove)) := by
  by_cases hi : 0 < i.val ∧ i.val < m + 1
  · rw [regularWeightedFaceSucc_regElemPath_internal f m p i hi.1 hi.2, pathPairEps]
    split_ifs <;> first | omega | (congr 1; rw [show (⟨((i : ℤ) - 1).toNat, by omega⟩ :
      Fin (m + 2)) = ⟨i.val - 1, by omega⟩ by ext; dsimp; omega, show (⟨((i : ℤ) + 1).toNat,
      by omega⟩ : Fin (m + 2)) = ⟨i.val + 1, by omega⟩ by ext; dsimp]; ring)
  · rw [regularWeightedFaceSucc_regElemPath, pathPairEps]; split_ifs <;> first | omega |
      rw [mul_one]
private lemma pathVertexEps_sub_one {V : Type*} {n : ℕ} (w : V) (p : Fin (n + 1) → V)
    (i : Fin (n + 2)) : pathVertexEps w p ((i : ℤ) - 1) =
      if h : 0 < i.val then complementDelta w (p ⟨i.val - 1, by omega⟩) else 1 := by
  rw [pathVertexEps]; split_ifs <;> first | rfl | omega |
    exact congrArg _ (congrArg p (by ext; dsimp; omega))
private lemma pathVertexEps_natCast {V : Type*} {n : ℕ} (w : V) (p : Fin (n + 1) → V)
    (i : Fin (n + 2)) : pathVertexEps w p (i : ℤ) =
      if h : i.val < n + 1 then complementDelta w (p ⟨i.val, h⟩) else 1 := by
  rw [pathVertexEps]; split_ifs <;> first | rfl | omega
private lemma pathVertexEps_mul_eq_ite {V : Type*} [Fintype V] {n : ℕ} (w : V)
    (p : Fin (n + 1) → V) (i : Fin (n + 2)) [Decidable (w ∈ allowedInsertFinset p i)] :
    pathVertexEps w p ((i : ℤ) - 1) * pathVertexEps w p (i : ℤ) =
      if w ∈ allowedInsertFinset p i then 1 else 0 := by
  classical simp only [pathVertexEps_sub_one, pathVertexEps_natCast, mem_allowedInsertFinset_iff,
    complementDelta_apply]
  by_cases h₁ : 0 < i.val <;> by_cases h₂ : i.val < n + 1 <;> simp [h₁, h₂] <;>
    split_ifs <;> norm_num <;> simp_all
private lemma regularWeightedCoface_indicator_eq_eps {V : Type*} [Fintype V] (w : V) (n : ℕ)
    (i : Fin (n + 2)) (p : RegularElementaryPath V n) :
    regularWeightedCoface (vertexIndicator w) n i (regElemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * pathVertexEps w p.1 ((i : ℤ) - 1) * pathVertexEps w p.1 (i : ℤ)) •
        regularProj V (n + 1) (elemPath (i.insertNth w p.1)) := by classical
  rw [mul_assoc, pathVertexEps_mul_eq_ite, regularWeightedCoface_regElemPath]
  simp [vertexIndicator_apply, kroneckerDelta_apply, ite_smul]
/-- Explicit degree-$0$ formula for the reduced partial derivative $\tilde{\partial}/\partial v$. -/
@[grind =] theorem regularPartial_zero_regElemPath {V : Type*} [Fintype V] (v : V)
    (p : RegularElementaryPath V 0) :
    regularPartial v 0 (regElemPath p) = kroneckerDelta v (p.1 0) • emptyPath V := by
  rw [regularPartial_def, regularWeightedBoundary_def, Fin.sum_univ_one,
    regularWeightedFace_zero_regElemPath, vertexIndicator_apply]
/-- Explicit positive-degree basis formula for $\tilde{\partial}/\partial v$. -/
theorem regularPartialSucc_regElemPath {V : Type*} [Fintype V] (v : V) (m : ℕ)
    (p : RegularElementaryPath V (m + 1)) : regularPartialSucc v m (regElemPath p) =
      ∑ i : Fin (m + 2), ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p.1 i) *
        pathPairEps p.1 ((i : ℤ) - 1) ((i : ℤ) + 1)) •
        regularProj V m (elemPath (p.1 ∘ i.succAbove)) := by
  rw [regularPartialSucc_def, regularWeightedBoundarySucc_def, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [regularWeightedFaceSucc_eq_pathPairEps, vertexIndicator_apply]
/-- Explicit basis formula for reduced partial differentiation $\tilde{d}v$. -/
theorem regularDiff_regElemPath {V : Type*} [Fintype V] (v : V) (n : ℕ)
    (p : RegularElementaryPath V n) : regularDiff v n (regElemPath p) =
      ∑ i : Fin (n + 2), ((-1 : ℝ) ^ (i : ℕ) * pathVertexEps v p.1 ((i : ℤ) - 1) *
        pathVertexEps v p.1 (i : ℤ)) • regularProj V (n + 1) (elemPath (i.insertNth v p.1)) := by
  rw [regularDiff_def, regularWeightedCoboundary_def, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ regularWeightedCoface_indicator_eq_eps v n i p
/-- Vertex decomposition $\tilde{\partial}^f = \sum_v f(v) \tilde{\partial}/\partial v$. -/
theorem regularWeightedBoundary_eq_sum_regularPartial {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    regularWeightedBoundary f n = ∑ v : V, f v • regularPartial v n := by
  have hface (i : Fin (n + 1)) : regularWeightedFace f n i =
      ∑ v : V, f v • regularWeightedFace (vertexIndicator v) n i := LinearMap.ext fun x ↦ by
    have hi (v : V) : weightedFace (vertexIndicator v) n i = partialCoord v n i := by
      rw [weightedFace_def]; simp_rw [vertexIndicator_apply, kroneckerDelta_comm v]
      exact sum_kroneckerDelta_smul _ v
    have hw : weightedFace f n i = ∑ v : V, f v • weightedFace (vertexIndicator v) n i := by
      simp_rw [hi, ← weightedFace_def]
    simp [regularWeightedFace_def, hw, LinearMap.sum_apply, map_sum]
  simp only [regularPartial_def, regularWeightedBoundary_def, hface, Finset.smul_sum]
  exact Finset.sum_comm
/-- Positive-degree vertex decomposition of `regularWeightedBoundarySucc`. -/
theorem regularWeightedBoundarySucc_eq_sum_regularPartialSucc {V : Type*} [Fintype V] (f : V → ℝ)
    (m : ℕ) : regularWeightedBoundarySucc f m = ∑ v : V, f v • regularPartialSucc v m := by
  refine LinearMap.ext fun x ↦ ?_
  simpa [regularWeightedBoundary_succ_eq, regularPartial_succ_eq, LinearMap.sum_apply, map_sum,
    regularPathSpaceAtSuccSubOne_symm_self] using congrArg (regularPathSpaceAtSuccSubOne V m).symm
      (DFunLike.congr_fun (regularWeightedBoundary_eq_sum_regularPartial f (m + 1)) x)
/-- Vertex decomposition $\tilde{d}^f = \sum_{v \in V} f(v) \tilde{d}v$ in all degrees $n \ge 0$. -/
theorem regularWeightedCoboundary_eq_sum_regularDiff {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    regularWeightedCoboundary f n = ∑ v : V, f v • regularDiff v n := by
  have hcoface (j : Fin (n + 2)) : regularWeightedCoface f n j =
      ∑ v : V, f v • regularWeightedCoface (vertexIndicator v) n j := LinearMap.ext fun x ↦ by
    have hi (v : V) : weightedCoface (vertexIndicator v) n j = diffCoord v n j := by
      rw [weightedCoface_def]; simp_rw [vertexIndicator_apply, kroneckerDelta_comm v]
      exact sum_kroneckerDelta_smul _ v
    have hw : weightedCoface f n j = ∑ v : V, f v • weightedCoface (vertexIndicator v) n j := by
      simp_rw [hi, ← weightedCoface_def]
    simp [regularWeightedCoface_def, hw, LinearMap.sum_apply, map_sum]
  simp only [regularDiff_def, regularWeightedCoboundary_def, hcoface, Finset.smul_sum]
  exact Finset.sum_comm
/-- Bilinear vertex expansion of `regularBoundaryAnticommutator`. -/
theorem regularBoundaryAnticommutator_eq_sum {V : Type*} [Fintype V] (f g : V → ℝ) (m : ℕ) :
    regularBoundaryAnticommutator f g m =
      ∑ v : V, ∑ u : V, (f v * g u) • regularPartialAnticommutator v u m := by
  rw [regularBoundaryAnticommutator_def]; simp_rw [regularWeightedBoundary_eq_sum_regularPartial,
    regularWeightedBoundarySucc_eq_sum_regularPartialSucc]
  exact anticommutator_sum_expand f g (fun v ↦ regularPartial v m) (fun u ↦ regularPartialSucc u m)
/-- Positive-degree bilinear vertex expansion of `regularBoundaryAnticommutatorSuccSucc`. -/
theorem regularBoundaryAnticommutatorSuccSucc_eq_sum {V : Type*} [Fintype V] (f g : V → ℝ)
    (m : ℕ) : regularBoundaryAnticommutatorSuccSucc f g m =
      ∑ v : V, ∑ u : V, (f v * g u) • regularPartialAnticommutatorSuccSucc v u m := by
  rw [regularBoundaryAnticommutatorSuccSucc_def]
  simp_rw [regularWeightedBoundarySucc_eq_sum_regularPartialSucc]
  exact anticommutator_sum_expand f g (fun v ↦ regularPartialSucc v m)
    (fun u ↦ regularPartialSucc u (m + 1))
/-- Bilinear vertex expansion of `regularCoboundaryAnticommutator`. -/
theorem regularCoboundaryAnticommutator_eq_sum {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ) :
    regularCoboundaryAnticommutator f g n =
      ∑ v : V, ∑ u : V, (f v * g u) • regularDiffAnticommutator v u n := by
  rw [regularCoboundaryAnticommutator_def]; simp_rw [regularWeightedCoboundary_eq_sum_regularDiff]
  exact anticommutator_sum_expand f g (fun v ↦ regularDiff v (n + 1)) (fun u ↦ regularDiff u n)
private lemma weightedFaceSucc_elemPath_local {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (i : Fin (m + 2)) (p : Fin (m + 2) → V) : weightedFaceSucc f m i (elemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * f (p i)) • elemPath (p ∘ i.succAbove) := by
  rw [weightedFaceSucc_def, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, partialCoordSucc_elemPath, smul_smul, ← Finset.sum_smul]
  congr 1; rw [show ∑ v : V, f v * ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) =
    (-1 : ℝ) ^ (i : ℕ) * ∑ v : V, f v * kroneckerDelta v (p i) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, sum_mul_kroneckerDelta]
private lemma weightedCoface_elemPath_local {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (j : Fin (n + 2)) (p : Fin (n + 1) → V) : weightedCoface f n j (elemPath p) =
      ∑ v : V, ((-1 : ℝ) ^ (j : ℕ) * f v) • elemPath (j.insertNth v p) := by
  simp [weightedCoface_def, LinearMap.sum_apply, smul_smul, mul_comm]
/-- The $f$-weighted boundary operator $\partial^f$ preserves the irregular subspace. -/
theorem weightedBoundarySucc_mem_irregularSubmodule {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    {ξ : PathSpace V (m + 1)} (hξ : ξ ∈ irregularSubmodule V (m + 1)) :
    weightedBoundarySucc f m ξ ∈ irregularSubmodule V m := by
  rw [← Finsupp.sum_single ξ, Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun p hp ↦ ?_
  have hirreg : ¬ IsRegularPath p := fun hreg ↦ Finsupp.mem_support_iff.mp hp (hξ p hreg)
  rw [single_eq_smul_elemPath p (ξ p), map_smul]; refine Submodule.smul_mem _ _ ?_
  simp only [isRegularPath_iff, not_forall, not_not] at hirreg; obtain ⟨k, hk⟩ := hirreg; classical
  have hne : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [weightedBoundarySucc_def, LinearMap.sum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), ← add_assoc]
  have hpair : weightedFaceSucc f m k.castSucc (elemPath p) +
      weightedFaceSucc f m k.succ (elemPath p) = 0 := by
    rw [weightedFaceSucc_elemPath_local, weightedFaceSucc_elemPath_local]
    have hcomp : p ∘ k.castSucc.succAbove = p ∘ k.succ.succAbove := by
      ext t; simp only [Function.comp_apply]; rcases lt_trichotomy t.val k.val with hlt | heq | hgt
      · rw [succAbove_lt k.castSucc (by dsimp; omega), succAbove_lt k.succ (by dsimp; omega)]
      · rw [show t = k from Fin.ext heq, succAbove_ge k.castSucc (le_refl _),
          succAbove_lt k.succ (by dsimp; omega)]; exact hk.symm
      · rw [succAbove_ge k.castSucc (by dsimp; omega), succAbove_ge k.succ (by dsimp; omega)]
    rw [hk, hcomp, ← add_smul, Fin.val_succ, Fin.val_castSucc, pow_succ]
    convert zero_smul ℝ (elemPath (p ∘ k.succ.succAbove)) using 2; ring
  rw [hpair, zero_add]; refine Submodule.sum_mem _ fun i hi ↦ ?_
  rcases Finset.mem_erase.mp hi with ⟨hi_succ, hi'⟩
  have hi_cast : i ≠ k.castSucc := (Finset.mem_erase.mp hi').1; rw [weightedFaceSucc_elemPath_local]
  refine Submodule.smul_mem _ _ (elemPath_mem_irregularSubmodule_of_not fun hreg ↦ ?_)
  by_cases hik : k.val < i.val
  · have hne_val : i.val ≠ k.val + 1 := fun h ↦ hi_succ (Fin.ext h)
    have hs := hreg ⟨k.val, by omega⟩
    rw [Function.comp_apply, Function.comp_apply, succAbove_lt i (by dsimp; omega),
      succAbove_lt i (by dsimp; omega), show (⟨k.val, by omega⟩ : Fin m).castSucc.castSucc =
      k.castSucc from Fin.ext rfl, show (⟨k.val, by omega⟩ : Fin m).succ.castSucc = k.succ from
      Fin.ext rfl] at hs; exact hs hk
  · have hne_val : i.val ≠ k.val := fun h ↦ hi_cast (Fin.ext h)
    have hs := hreg ⟨k.val - 1, by omega⟩
    rw [Function.comp_apply, Function.comp_apply, succAbove_ge i (by dsimp; omega),
      succAbove_ge i (by dsimp; omega), show (⟨k.val - 1, by omega⟩ : Fin m).castSucc.succ =
      k.castSucc by ext; dsimp; omega, show (⟨k.val - 1, by omega⟩ : Fin m).succ.succ = k.succ
      by ext; dsimp; omega] at hs; exact hs hk
/-- Positive-degree quotient semi-conjugacy $\tilde{\partial}^f \circ \pi_{m+1} =
\pi_m \circ \partial^f$. -/
theorem regularWeightedBoundarySucc_comp_regularProj {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    (regularWeightedBoundarySucc f m).comp (regularProj V (m + 1)) =
      (regularProj V m).comp (weightedBoundarySucc f m) := by
  refine LinearMap.ext fun ξ ↦ ?_; let y := regularProj V (m + 1) ξ
  have hdef : regularWeightedBoundarySucc f m y =
      regularProj V m (weightedBoundarySucc f m (regularLift V (m + 1) y)) := by
    simp [regularWeightedBoundarySucc_def, weightedBoundarySucc_def, regularWeightedFaceSucc_def,
      LinearMap.sum_apply, map_sum]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hdef, eq_comm, ← sub_eq_zero, ← map_sub,
    ← map_sub, regularProj_eq_zero_iff]
  exact weightedBoundarySucc_mem_irregularSubmodule f m
    (sub_regularLift_regularProj_mem_irregularSubmodule ξ)
/-- Graded quotient semi-conjugacy $\tilde{\partial}^f \circ \pi_n = \pi_{n-1} \circ \partial^f$. -/
theorem regularWeightedBoundary_comp_regularProj {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    (regularWeightedBoundary f n).comp (regularProj V n) =
      (regularProjAt V ((n : ℤ) - 1)).comp (weightedBoundary f n) := by
  rcases n with _ | m
  · refine LinearMap.ext fun ξ ↦ ?_
    have hbot : ξ - regularLift V 0 (regularProj V 0 ξ) = 0 :=
      (Submodule.eq_bot_iff _).mp (irregularSubmodule_zero_eq_bot V) _
        (sub_regularLift_regularProj_mem_irregularSubmodule ξ)
    simp [regularWeightedBoundary_def, weightedBoundary_def, regularWeightedFace_def,
      (sub_eq_zero.mp hbot).symm]
  · refine LinearMap.ext fun ξ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, regularWeightedBoundary_succ_eq,
      weightedBoundary_succ_eq, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, regularProjAt_pathSpaceAtSuccSubOne]
    exact congrArg (regularPathSpaceAtSuccSubOne V m)
      (DFunLike.congr_fun (regularWeightedBoundarySucc_comp_regularProj f m) ξ)
private lemma pathInner_weightedCoboundary_weightedBoundarySucc {V : Type*} [Fintype V]
    (f : V → ℝ) (n : ℕ) (ξ : PathSpace V n) (η : PathSpace V (n + 1)) :
    pathInner V (n + 1) (weightedCoboundary f n ξ) η =
      pathInner V n ξ (weightedBoundarySucc f n η) := by
  have hmap : (pathInner V (n + 1)).comp (weightedCoboundary f n) =
      LinearMap.compl₂ (pathInner V n) (weightedBoundarySucc f n) := by
    refine pathSpace_linearMap_ext fun p ↦ pathSpace_linearMap_ext fun q ↦ ?_; classical
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.compl₂_apply,
      weightedCoboundary_def, weightedBoundarySucc_def, LinearMap.sum_apply,
      weightedCoface_elemPath_local, weightedFaceSucc_elemPath_local, map_sum, map_smul,
      LinearMap.smul_apply, smul_eq_mul, pathInner_elemPath]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.insertNth_eq_iff, ite_and]; rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun hmap ξ) η
/-- The $f$-weighted co-boundary operator $d^f$ preserves the regular subspace. -/
theorem weightedCoboundary_mem_regularSubmodule {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    {ξ : PathSpace V n} (hξ : ξ ∈ regularSubmodule V n) :
    weightedCoboundary f n ξ ∈ regularSubmodule V (n + 1) := by
  rw [mem_regularSubmodule_iff_forall_pathInner_irregular]; intro η hη
  rw [pathInner_symm, pathInner_weightedCoboundary_weightedBoundarySucc, pathInner_symm]
  exact pathInner_eq_zero_of_mem_irregular_of_mem_regular
    (weightedBoundarySucc_mem_irregularSubmodule f n hη) hξ
/-- Lift semi-conjugacy $\sigma_{n+1}(\tilde{d}^f(x)) = d^f(\sigma_n(x))$ on $\mathcal{R}_n(V)$. -/
theorem regularLift_regularWeightedCoboundary {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (x : RegularPathSpace V n) : regularLift V (n + 1) (regularWeightedCoboundary f n x) =
      weightedCoboundary f n (regularLift V n x) := by
  have hdef : regularWeightedCoboundary f n x =
      regularProj V (n + 1) (weightedCoboundary f n (regularLift V n x)) := by
    simp [regularWeightedCoboundary_def, weightedCoboundary_def, regularWeightedCoface_def,
      LinearMap.sum_apply, map_sum]
  rw [hdef]; exact regularLift_regularProj_of_mem_regularSubmodule
    (weightedCoboundary_mem_regularSubmodule f n (regularLift_mem_regularSubmodule x))
/-- Adjointness of `regularWeightedCoboundary` and `regularWeightedBoundarySucc`. -/
theorem regularPathInner_regularWeightedCoboundary {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (x : RegularPathSpace V n) (y : RegularPathSpace V (n + 1)) :
    regularPathInner V (n + 1) (regularWeightedCoboundary f n x) y =
      regularPathInner V n x (regularWeightedBoundarySucc f n y) := by
  simp only [regularWeightedCoboundary_def, regularWeightedBoundarySucc_def, LinearMap.sum_apply,
    map_sum, regularPathInner_regularWeightedCoface]
/-- Adjointness of `regularDiff` and `regularPartialSucc` under `regularPathInner`. -/
theorem regularPathInner_regularDiff {V : Type*} [Fintype V] (v : V) (n : ℕ)
    (x : RegularPathSpace V n) (y : RegularPathSpace V (n + 1)) :
    regularPathInner V (n + 1) (regularDiff v n x) y =
      regularPathInner V n x (regularPartialSucc v n y) :=
  regularPathInner_regularWeightedCoboundary (vertexIndicator v) n x y
private lemma weightedCoface_comp_comm_le {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    {i j : Fin (n + 2)} (hij : i.val ≤ j.val) (ξ : PathSpace V n) :
    weightedCoface f (n + 1) i.castSucc (weightedCoface g n j ξ) +
      weightedCoface g (n + 1) j.succ (weightedCoface f n i ξ) = 0 := by
  have hmap : (weightedCoface f (n + 1) i.castSucc).comp (weightedCoface g n j) +
      (weightedCoface g (n + 1) j.succ).comp (weightedCoface f n i) = 0 := by
    refine pathSpace_linearMap_ext fun p ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
      weightedCoface_elemPath_local, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun u v ↦
      ((-1 : ℝ) ^ (i : ℕ) * f u * ((-1 : ℝ) ^ (j.succ : ℕ) * g v)) •
        elemPath (j.succ.insertNth v (i.insertNth u p))), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← insertNth_castSucc_comm hij u v p, ← add_smul, Fin.val_castSucc, Fin.val_succ, pow_succ]
    convert zero_smul ℝ (elemPath (i.castSucc.insertNth u (j.insertNth v p))) using 2; ring
  exact DFunLike.congr_fun hmap ξ
private lemma weightedCoboundary_anticomm {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    (ξ : PathSpace V n) : weightedCoboundary f (n + 1) (weightedCoboundary g n ξ) +
      weightedCoboundary g (n + 1) (weightedCoboundary f n ξ) = 0 := by
  simp only [weightedCoboundary_def, LinearMap.sum_apply, map_sum]
  rw [sum_prod_adjPair_eq (N := n + 1)
    (fun a b ↦ weightedCoface f (n + 1) a (weightedCoface g n b ξ))
    (fun a b ↦ weightedCoface g (n + 1) a (weightedCoface f n b ξ))]
  · refine Finset.sum_eq_zero fun k _ ↦ (congrArg₂ (· + ·)
      (weightedCoface_comp_comm_le f g n (le_refl k.val) ξ)
      ((add_comm _ _).trans (weightedCoface_comp_comm_le g f n (le_refl k.val) ξ))).trans
      (add_zero 0)
  · intro a b _ _; dsimp [adjPairSwap]; split_ifs with hab
    · exact weightedCoface_comp_comm_le f g n (i := ⟨a.val, by omega⟩) (j := b) hab ξ
    · dsimp only; let a' : Fin (n + 2) := ⟨a.val - 1, by omega⟩
      have ha : a'.succ = a := Fin.ext (by dsimp [a']; omega)
      have hc := weightedCoface_comp_comm_le g f n (i := b) (j := a') (by dsimp [a']; omega) ξ
      rw [ha] at hc; exact (add_comm _ _).trans hc
/-- Exact anti-commutativity $(\tilde{d}^f, \tilde{d}^g) = 0$ on $\mathcal{R}_n(V)$. -/
@[simp] theorem regularCoboundaryAnticommutator_eq_zero {V : Type*} [Fintype V] (f g : V → ℝ)
    (n : ℕ) : regularCoboundaryAnticommutator f g n = 0 := by
  refine LinearMap.ext fun x ↦ regularLift_injective V (n + 2) ?_
  simp only [LinearMap.zero_apply, map_zero, regularCoboundaryAnticommutator_def,
    LinearMap.add_apply, LinearMap.comp_apply, map_add, regularLift_regularWeightedCoboundary]
  exact weightedCoboundary_anticomm f g n (regularLift V n x)
/-- Exact anti-commutativity $(\tilde{d}v, \tilde{d}u) = 0$ on $\mathcal{R}_n(V)$. -/
@[simp] theorem regularDiffAnticommutator_eq_zero {V : Type*} [Fintype V] (v u : V) (n : ℕ) :
    regularDiffAnticommutator v u n = 0 :=
  regularCoboundaryAnticommutator_eq_zero (vertexIndicator v) (vertexIndicator u) n
/-- Exact anti-commutativity $(\tilde{\partial}^f, \tilde{\partial}^g) = 0$ in degrees $\ge 2$. -/
@[simp] theorem regularBoundaryAnticommutatorSuccSucc_eq_zero {V : Type*} [Fintype V]
    (f g : V → ℝ) (m : ℕ) : regularBoundaryAnticommutatorSuccSucc f g m = 0 := by
  suffices h : ∀ (x : RegularPathSpace V (m + 2)) (y : RegularPathSpace V m),
      regularPathInner V m (regularBoundaryAnticommutatorSuccSucc f g m x) y = 0 from
    LinearMap.ext fun x ↦ (regularPathInner_self_eq_zero_iff _).mp (h x _)
  intro x y; have hco := DFunLike.congr_fun (regularCoboundaryAnticommutator_eq_zero g f m) y
  simp only [regularCoboundaryAnticommutator_def, LinearMap.add_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.zero_apply] at hco
  rw [regularBoundaryAnticommutatorSuccSucc_def, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, map_add, LinearMap.add_apply, regularPathInner_symm _ y,
    ← regularPathInner_regularWeightedCoboundary, ← regularPathInner_regularWeightedCoboundary,
    regularPathInner_symm _ y, ← regularPathInner_regularWeightedCoboundary,
    ← regularPathInner_regularWeightedCoboundary, ← LinearMap.add_apply, ← map_add, hco, map_zero,
    LinearMap.zero_apply]
/-- Exact anti-commutativity $(\tilde{\partial}^f, \tilde{\partial}^g) = 0$ for all $m \ge 0$. -/
@[simp] theorem regularBoundaryAnticommutator_eq_zero {V : Type*} [Fintype V] (f g : V → ℝ)
    (m : ℕ) : regularBoundaryAnticommutator f g m = 0 := by
  rcases m with _ | k
  · refine regularPathSpace_linearMap_ext fun p ↦ ?_
    let e : RegularPathSpaceAt V (((0 : ℕ) : ℤ) - 1) := emptyPath V
    have hs (f₁ f₂ : V → ℝ) : regularWeightedBoundary f₁ 0
        (regularWeightedBoundarySucc f₂ 0 (regElemPath p)) =
        (f₂ (p.1 0) * f₁ (p.1 1) - f₂ (p.1 1) * f₁ (p.1 0)) • e := by
      rw [regularWeightedBoundarySucc_def, Fin.sum_univ_two, LinearMap.add_apply,
        regularWeightedFaceSucc_regElemPath, regularWeightedFaceSucc_regElemPath,
        regularProj_elemPath_of_isRegularPath (isRegularPath_zero _),
        regularProj_elemPath_of_isRegularPath (isRegularPath_zero _), map_add, map_smul, map_smul,
        regularWeightedBoundary_def, Fin.sum_univ_one, regularWeightedFace_zero_regElemPath,
        regularWeightedFace_zero_regElemPath]
      change ((-1 : ℝ) ^ (0 : ℕ) * f₂ (p.1 0)) • (f₁ (p.1 1) • e) +
        ((-1 : ℝ) ^ (1 : ℕ) * f₂ (p.1 1)) • (f₁ (p.1 0) • e) = _
      rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
    rw [regularBoundaryAnticommutator_def, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hs f g, hs g f, ← add_smul, LinearMap.zero_apply]
    convert zero_smul ℝ e using 2; ring
  · rw [regularBoundaryAnticommutator_def, regularWeightedBoundary_succ_eq,
      regularWeightedBoundary_succ_eq, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← LinearMap.comp_add, ← regularBoundaryAnticommutatorSuccSucc_def,
      regularBoundaryAnticommutatorSuccSucc_eq_zero, LinearMap.comp_zero]
/-- Anti-commutativity $(\tilde{\partial}/\partial v, \tilde{\partial}/\partial u) = 0$ ($m+2$). -/
@[simp] theorem regularPartialAnticommutatorSuccSucc_eq_zero {V : Type*} [Fintype V] (v u : V)
    (m : ℕ) : regularPartialAnticommutatorSuccSucc v u m = 0 :=
  regularBoundaryAnticommutatorSuccSucc_eq_zero (vertexIndicator v) (vertexIndicator u) m
/-- Anti-commutativity $(\tilde{\partial}/\partial v, \tilde{\partial}/\partial u) = 0$ ($m$). -/
@[simp] theorem regularPartialAnticommutator_eq_zero {V : Type*} [Fintype V] (v u : V) (m : ℕ) :
    regularPartialAnticommutator v u m = 0 :=
  regularBoundaryAnticommutator_eq_zero (vertexIndicator v) (vertexIndicator u) m
private noncomputable def mapRegInj {W V : Type*} {k : ℕ} (ι : W → V) (hι : Function.Injective ι) :
    RegularPathSpace W k →ₗ[ℝ] RegularPathSpace V k :=
  (Finsupp.llift (RegularPathSpace V k) ℝ ℝ (RegularElementaryPath W k)
    fun r ↦ regElemPath ⟨ι ∘ r.1, fun i h ↦ r.2 i (hι h)⟩).comp
      (regularPathSpaceEquiv W k).toLinearMap
private lemma mapRegInj_regularProj {W V : Type*} {k : ℕ} (ι : W → V) (hι : Function.Injective ι)
    (r : Fin (k + 1) → W) :
    mapRegInj ι hι (regularProj W k (elemPath r)) = regularProj V k (elemPath (ι ∘ r)) := by
  by_cases hr : IsRegularPath r
  · rw [regularProj_elemPath_of_isRegularPath hr,
      regularProj_elemPath_of_isRegularPath fun i h ↦ hr i (hι h)]; simp [mapRegInj]
  · rw [regularProj_elemPath_of_not_isRegularPath hr,
      regularProj_elemPath_of_not_isRegularPath fun h ↦ hr fun i hi ↦ h i (congrArg ι hi), map_zero]
private lemma kroneckerDelta_subtype {V : Type*} {P : V → Prop} (a b : Subtype P) :
    kroneckerDelta a b = kroneckerDelta a.1 b.1 := by
  rcases eq_or_ne a b with rfl | h <;> [rw [kroneckerDelta_self, kroneckerDelta_self];
    rw [kroneckerDelta_of_ne h, kroneckerDelta_of_ne fun hv ↦ h (Subtype.ext hv)]]
private lemma complementDelta_subtype {V : Type*} {P : V → Prop} (a b : Subtype P) :
    complementDelta a b = complementDelta a.1 b.1 := by
  rw [complementDelta_def, complementDelta_def, kroneckerDelta_subtype]
/-- Adjacent-insertion sum in $\mathcal{R}_{n+2}(V)$ for $(\tilde{d}v, \tilde{d}u)$ on $p$. -/
noncomputable def regularDiffAnticommutatorSum {V : Type*} {n : ℕ} (u v : V)
    (p : RegularElementaryPath V n) : RegularPathSpace V (n + 2) :=
  ∑ i : Fin (n + 2), (((pathVertexEps u p.1 ((i : ℤ) - 1) - pathVertexEps v p.1 (i : ℤ)) *
        pathVertexEps u p.1 (i : ℤ) * pathVertexEps v p.1 ((i : ℤ) - 1) * complementDelta v u) •
        regularProj V (n + 2) (elemPath (i.castSucc.insertNth v (i.insertNth u p.1))) +
      ((pathVertexEps v p.1 ((i : ℤ) - 1) - pathVertexEps u p.1 (i : ℤ)) *
        pathVertexEps u p.1 ((i : ℤ) - 1) * pathVertexEps v p.1 (i : ℤ) * complementDelta v u) •
        regularProj V (n + 2) (elemPath (i.castSucc.insertNth u (i.insertNth v p.1))))
private lemma coface_adj_eval {V : Type*} [Fintype V] {n : ℕ} (w z : V) (i : Fin (n + 2))
    (p : RegularElementaryPath V n) :
    let C (a : V) := regularWeightedCoface (vertexIndicator a)
    C w (n + 1) i.castSucc (C z n i (regElemPath p)) = (pathVertexEps z p.1 ((i : ℤ) - 1) *
        pathVertexEps z p.1 (i : ℤ) * pathVertexEps w p.1 ((i : ℤ) - 1) * complementDelta w z) •
        regularProj V (n + 2) (elemPath (i.castSucc.insertNth w (i.insertNth z p.1))) ∧
      C w (n + 1) i.succ (C z n i (regElemPath p)) = (-(pathVertexEps z p.1 ((i : ℤ) - 1) *
        pathVertexEps z p.1 (i : ℤ) * pathVertexEps w p.1 (i : ℤ) * complementDelta w z)) •
      regularProj V (n + 2) (elemPath (i.castSucc.insertNth z (i.insertNth w p.1))) := by classical
  have hz := regularWeightedCoface_indicator_eq_eps z n i p
  by_cases hmem : z ∈ allowedInsertFinset p.1 i
  · have hreg : IsRegularPath (i.insertNth z p.1) := (isRegularPath_insertNth_iff p.2 i z).mpr hmem
    let q : RegularElementaryPath V (n + 1) := ⟨i.insertNth z p.1, hreg⟩
    have hmul : pathVertexEps z p.1 ((i : ℤ) - 1) * pathVertexEps z p.1 (i : ℤ) = 1 := by
      rw [pathVertexEps_mul_eq_ite]; simp [hmem]
    have hzq : regularWeightedCoface (vertexIndicator z) n i (regElemPath p) =
        (-1 : ℝ) ^ (i : ℕ) • regElemPath q := by
      rw [hz, mul_assoc, hmul, mul_one, regularProj_elemPath_of_isRegularPath hreg]
    have he₁ : pathVertexEps w q.1 ((i.castSucc : ℤ) - 1) = pathVertexEps w p.1 ((i : ℤ) - 1) := by
      rw [pathVertexEps_sub_one, pathVertexEps_sub_one]; simp only [Fin.val_castSucc]
      split_ifs with h₁ <;> [exact congrArg _ (insertNth_lt i (x := ⟨i.val - 1, _⟩)
        (Nat.sub_lt h₁ zero_lt_one) z p.1); rfl]
    have he₂ : pathVertexEps w q.1 (i.castSucc : ℤ) = complementDelta w z := by
      rw [pathVertexEps_natCast]; simp [i.isLt, q]
    have he₃ : pathVertexEps w q.1 ((i.succ : ℤ) - 1) = complementDelta w z := by
      rw [pathVertexEps_sub_one]; simp [q]
    have he₄ : pathVertexEps w q.1 (i.succ : ℤ) = pathVertexEps w p.1 (i : ℤ) := by
      rw [pathVertexEps_natCast, pathVertexEps_natCast]; split_ifs with h₁ h₂ <;>
        first | rfl | (simp only [Fin.val_succ] at h₁; omega) |
          exact congrArg _ (insertNth_gt i (by dsimp; omega) z p.1)
    refine ⟨?_, ?_⟩
    · rw [hzq, map_smul, regularWeightedCoface_indicator_eq_eps w (n + 1) i.castSucc q, he₁, he₂,
        hmul, one_mul, smul_smul, Fin.val_castSucc, ← mul_assoc, ← mul_assoc,
        neg_one_pow_mul_self, one_mul]
    · rw [hzq, map_smul, regularWeightedCoface_indicator_eq_eps w (n + 1) i.succ q, he₃, he₄, hmul,
        one_mul, smul_smul, ← insertNth_castSucc_comm (le_refl i.val) z w p.1, Fin.val_succ,
        pow_succ]; congr 1
      rw [show (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * -1 * complementDelta w z *
        pathVertexEps w p.1 (i : ℤ)) = -(((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) *
        (pathVertexEps w p.1 (i : ℤ) * complementDelta w z)) by ring, neg_one_pow_mul_self, one_mul]
  · have hmul : pathVertexEps z p.1 ((i : ℤ) - 1) * pathVertexEps z p.1 (i : ℤ) = 0 := by
      rw [pathVertexEps_mul_eq_ite]; simp [hmem]
    simp [show regularWeightedCoface (vertexIndicator z) n i (regElemPath p) = 0 by
      rw [hz, mul_assoc, hmul, mul_zero, zero_smul], hmul]
/-- Adjacent-insertion sum expansion of $(\tilde{d}v, \tilde{d}u)([e_p])$ on a regular $n$-path. -/
theorem regularDiffAnticommutator_regElemPath_eq_sum {V : Type*} [Fintype V] (v u : V) (n : ℕ)
    (p : RegularElementaryPath V n) :
    regularDiffAnticommutator v u n (regElemPath p) = regularDiffAnticommutatorSum u v p := by
  let x := regElemPath p; let C (w : V) := regularWeightedCoface (vertexIndicator w)
  change regularDiff v (n + 1) (regularDiff u n x) + regularDiff u (n + 1) (regularDiff v n x) = _
  simp only [regularDiff_def, regularWeightedCoboundary_def, LinearMap.sum_apply, map_sum]
  rw [sum_prod_adjPair_eq (N := n + 1) (fun j i ↦ C v (n + 1) j (C u n i x))
    (fun j i ↦ C u (n + 1) j (C v n i x)), regularDiffAnticommutatorSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(coface_adj_eval v u i p).1, (coface_adj_eval u v i p).2, (coface_adj_eval v u i p).2,
      (coface_adj_eval u v i p).1, complementDelta_comm u v, ← add_smul, ← add_smul]
    congr 2 <;> ring
  · intro j i hj₁ hj₂; dsimp [adjPairSwap]; split_ifs with hji
    · have hlt : j.val + 1 ≤ i.val := by
        rcases eq_or_lt_of_le hji with heq | hlt <;> [exact absurd (Fin.ext heq) hj₁; omega]
      have hc := DFunLike.congr_fun (regularWeightedCoface_comp_regularWeightedCoface
        (i := ⟨j.val, by omega⟩) (j := i) (vertexIndicator v) (vertexIndicator u) n hlt) x
      simpa [C, LinearMap.coe_comp, Function.comp_apply] using eq_neg_iff_add_eq_zero.mp hc
    · dsimp only; let j' : Fin (n + 2) := ⟨j.val - 1, by omega⟩
      have hj : j'.succ = j := Fin.ext (by dsimp [j']; omega)
      have hlt : i.val + 1 ≤ j'.val := by
        rcases eq_or_lt_of_le (by dsimp [j']; omega : i.val ≤ j'.val) with heq | hgt <;>
          [exact absurd (hj.symm.trans (congrArg Fin.succ (Fin.ext heq.symm))) hj₂; omega]
      have hc := DFunLike.congr_fun (regularWeightedCoface_comp_regularWeightedCoface
        (i := i) (j := j') (vertexIndicator u) (vertexIndicator v) n hlt) x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at hc
      dsimp [C]; rw [hj] at hc; exact (add_comm _ _).trans (eq_neg_iff_add_eq_zero.mp hc)
/-- The adjacent-insertion sum `regularDiffAnticommutatorSum u v p` telescopes to $0$. -/
@[simp] theorem regularDiffAnticommutatorSum_eq_zero {V : Type*} {n : ℕ} (u v : V)
    (p : RegularElementaryPath V n) : regularDiffAnticommutatorSum u v p = 0 := by classical
  let S : Finset V := Finset.univ.image p.1 ∪ {u, v}
  let uS : ↥S := ⟨u, by simp [S]⟩; let vS : ↥S := ⟨v, by simp [S]⟩
  let pS : RegularElementaryPath ↥S n :=
    ⟨fun t ↦ ⟨p.1 t, by simp [S]⟩, fun t h ↦ p.2 t (congrArg Subtype.val h)⟩
  have hzero : regularDiffAnticommutatorSum uS vS pS = 0 := by
    rw [← regularDiffAnticommutator_regElemPath_eq_sum, regularDiffAnticommutator_eq_zero]; rfl
  have heps (w : ↥S) (z : ℤ) : pathVertexEps w pS.1 z = pathVertexEps w.1 p.1 z := by
    rw [pathVertexEps, pathVertexEps]; split_ifs <;> first | rfl | exact complementDelta_subtype _ _
  rw [← show mapRegInj Subtype.val Subtype.val_injective (regularDiffAnticommutatorSum uS vS pS) =
    regularDiffAnticommutatorSum u v p by simp only [regularDiffAnticommutatorSum, map_sum, map_add,
      map_smul, mapRegInj_regularProj, comp_insertNth, heps, complementDelta_subtype]; rfl,
    hzero, map_zero]
/-- Weighted co-boundary anti-commutator $(\tilde{d}^f, \tilde{d}^g)([e_p])$ as a bilinear sum. -/
theorem regularCoboundaryAnticommutator_regElemPath_eq_sum {V : Type*} [Fintype V] (f g : V → ℝ)
    (n : ℕ) (p : RegularElementaryPath V n) :
    regularCoboundaryAnticommutator f g n (regElemPath p) =
      ∑ v : V, ∑ u : V, (f v * g u) • regularDiffAnticommutatorSum u v p := by simp
/-- Skew-symmetric adjacent-deletion sum in $\mathcal{R}_m(V)$ on a regular $(m + 2)$-path $p$. -/
noncomputable def paperPartialAnticommutatorFormula {V : Type*} {m : ℕ} (v u : V)
    (p : RegularElementaryPath V (m + 2)) : RegularPathSpace V m :=
  ∑ i : Fin (m + 3), ((if hi : 0 < i.val then
        ((kroneckerDelta v (p.1 i) * pathVertexDelta u p.1 ((i : ℤ) - 1) -
          kroneckerDelta u (p.1 i) * pathVertexDelta v p.1 ((i : ℤ) - 1)) *
        pathPairEps p.1 ((i : ℤ) - 1) ((i : ℤ) + 1) * pathPairEps p.1 ((i : ℤ) - 2) ((i : ℤ) + 1)) •
        regularProj V m (elemPath (deleteAdj p.1 ⟨i.val - 1, by omega⟩)) else 0) +
      (if hi : i.val < m + 2 then ((kroneckerDelta u (p.1 i) * pathVertexDelta v p.1 ((i : ℤ) + 1) -
          kroneckerDelta v (p.1 i) * pathVertexDelta u p.1 ((i : ℤ) + 1)) *
        pathPairEps p.1 ((i : ℤ) - 1) ((i : ℤ) + 1) * pathPairEps p.1 ((i : ℤ) - 1) ((i : ℤ) + 2)) •
        regularProj V m (elemPath (deleteAdj p.1 ⟨i.val, hi⟩)) else 0))
/-- Bilinear $(f, g)$-weighted sum of `paperPartialAnticommutatorFormula` over $v, u \in V$. -/
noncomputable def paperBoundaryAnticommutatorFormula {V : Type*} [Fintype V] {m : ℕ}
    (f g : V → ℝ) (p : RegularElementaryPath V (m + 2)) : RegularPathSpace V m :=
  ∑ v : V, ∑ u : V, (f v * g u) • paperPartialAnticommutatorFormula v u p
private lemma paperPartialAnticommutatorFormula_fin_three_eval :
    let p : RegularElementaryPath (Fin 3) 2 := ⟨![0, 1, 2], fun k ↦ by fin_cases k <;> decide⟩
    paperPartialAnticommutatorFormula (1 : Fin 3) (0 : Fin 3) p =
      (2 : ℝ) • regElemPath ⟨![2], isRegularPath_zero _⟩ := by
  intro p; have hdel0 : deleteAdj p.1 0 = ![2] := by ext k; fin_cases k; rfl
  rw [paperPartialAnticommutatorFormula, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, lt_irrefl, ↓reduceDIte, zero_lt_one,
    Nat.zero_lt_succ, show (1 : ℕ) < 0 + 2 by decide, zero_add, add_zero, pathVertexDelta,
    pathPairEps, kroneckerDelta_apply, complementDelta_apply]; norm_num [p, hdel0]
  rw [regularProj_elemPath_of_isRegularPath (isRegularPath_zero ![2]), ← two_smul ℝ]
/-- Counterexample on `Fin 3` ($p = [e_{012}]$) refuting `paperPartialAnticommutatorFormula`. -/
theorem counterexample_lemma_3_2_1_eq_a :
    let p : RegularElementaryPath (Fin 3) 2 := ⟨![0, 1, 2], fun k ↦ by fin_cases k <;> decide⟩
    regularPartialAnticommutatorSuccSucc (1 : Fin 3) (0 : Fin 3) 0 (regElemPath p) ≠
      paperPartialAnticommutatorFormula (1 : Fin 3) (0 : Fin 3) p := by
  intro p h; rw [regularPartialAnticommutatorSuccSucc_eq_zero, LinearMap.zero_apply,
    paperPartialAnticommutatorFormula_fin_three_eval] at h
  exact (smul_ne_zero (by norm_num) (regElemPath_ne_zero _)) h.symm
/-- Counterexample on `Fin 3` ($f = \chi_1$) refuting `paperBoundaryAnticommutatorFormula`. -/
theorem counterexample_prop_3_2_88_eq_aa :
    let p : RegularElementaryPath (Fin 3) 2 := ⟨![0, 1, 2], fun k ↦ by fin_cases k <;> decide⟩
    regularBoundaryAnticommutatorSuccSucc (vertexIndicator (1 : Fin 3))
        (vertexIndicator (0 : Fin 3)) 0 (regElemPath p) ≠
      paperBoundaryAnticommutatorFormula (vertexIndicator (1 : Fin 3))
        (vertexIndicator (0 : Fin 3)) p := by
  intro p h; have hsum : paperBoundaryAnticommutatorFormula (vertexIndicator (1 : Fin 3))
      (vertexIndicator (0 : Fin 3)) p = paperPartialAnticommutatorFormula 1 0 p := by
    rw [paperBoundaryAnticommutatorFormula]; simp_rw [vertexIndicator_apply, mul_smul,
      ← Finset.smul_sum, kroneckerDelta_comm (0 : Fin 3), sum_kroneckerDelta_smul,
      kroneckerDelta_comm (1 : Fin 3), sum_kroneckerDelta_smul]
  rw [hsum] at h; exact counterexample_lemma_3_2_1_eq_a h
/-- Repaired adjacent-deletion sum for $(\tilde{\partial}/\partial v,
\tilde{\partial}/\partial u)([e_p])$ on a regular $(m + 2)$-path $p$. -/
noncomputable def repairedPartialAnticommutatorSum {V : Type*} {m : ℕ} (v u : V)
    (p : RegularElementaryPath V (m + 2)) : RegularPathSpace V m :=
  ∑ k : Fin (m + 2), ((kroneckerDelta u (p.1 k.castSucc) * kroneckerDelta v (p.1 k.succ) +
        kroneckerDelta v (p.1 k.castSucc) * kroneckerDelta u (p.1 k.succ)) *
      (pathPairEps p.1 ((k : ℤ) - 1) ((k : ℤ) + 1) - pathPairEps p.1 (k : ℤ) ((k : ℤ) + 2)) *
      pathPairEps p.1 ((k : ℤ) - 1) ((k : ℤ) + 2)) • regularProj V m (elemPath (deleteAdj p.1 k))
private lemma face_adj_step {V : Type*} [Fintype V] {m : ℕ} (w z : V) (k : Fin (m + 2))
    (s : Fin (m + 3)) (h₁ : k.val ≤ s.val) (h₂ : s.val ≤ k.val + 1)
    (p : RegularElementaryPath V (m + 2)) :
    regularWeightedFaceSucc (vertexIndicator w) m k
        (regularWeightedFaceSucc (vertexIndicator z) (m + 1) s (regElemPath p)) =
      ((-1 : ℝ) ^ (k.val + s.val) * kroneckerDelta z (p.1 s) *
        kroneckerDelta w (p.1 (s.succAbove k)) * pathPairEps p.1 ((s : ℤ) - 1) ((s : ℤ) + 1) *
        pathPairEps p.1 ((k : ℤ) - 1) ((k : ℤ) + 2)) •
        regularProj V m (elemPath ((p.1 ∘ s.succAbove) ∘ k.succAbove)) := by
  rw [regularWeightedFaceSucc_eq_pathPairEps, vertexIndicator_apply]
  by_cases hq : IsRegularPath (p.1 ∘ s.succAbove)
  · have hpe : pathPairEps (p.1 ∘ s.succAbove) ((k : ℤ) - 1) ((k : ℤ) + 1) =
        pathPairEps p.1 ((k : ℤ) - 1) ((k : ℤ) + 2) := by
      simp only [pathPairEps, Function.comp_apply]; split_ifs <;> first | rfl | omega |
        (congr 1 <;> [rw [succAbove_lt s (by dsimp; omega)];
          rw [succAbove_ge s (by dsimp; omega)]] <;> rfl)
    rw [regularProj_elemPath_of_isRegularPath hq, map_smul,
      regularWeightedFaceSucc_eq_pathPairEps, vertexIndicator_apply]; dsimp only
    rw [hpe, Function.comp_apply, smul_smul, pow_add]; congr 1; ring
  · have he0 : pathPairEps p.1 ((s : ℤ) - 1) ((s : ℤ) + 1) = 0 := by
      have h0 : 0 < s.val := Nat.pos_of_ne_zero fun hc ↦
        hq ((Fin.ext hc : s = 0) ▸ isRegularPath_succAbove_zero p.2)
      have hm : s.val < m + 2 := lt_of_not_ge fun hc ↦ hq ((Fin.ext (by dsimp [Fin.last]; omega) :
        s = Fin.last (m + 2)) ▸ isRegularPath_succAbove_last p.2)
      have heq : p.1 ⟨s.val - 1, by omega⟩ = p.1 ⟨s.val + 1, by omega⟩ :=
        of_not_not fun hne ↦ hq ((isRegularPath_succAbove_iff p.2 s h0 hm).mpr hne)
      rw [pathPairEps]; split_ifs <;> first | omega | (rw [show (⟨((s : ℤ) - 1).toNat, _⟩ :
        Fin (m + 3)) = ⟨s.val - 1, by omega⟩ by ext; dsimp; omega, show (⟨((s : ℤ) + 1).toNat, _⟩ :
        Fin (m + 3)) = ⟨s.val + 1, by omega⟩ by ext; dsimp, heq, complementDelta_self])
    simp [regularProj_elemPath_of_not_isRegularPath hq, he0]
/-- Sharp repaired boundary anti-commutator sum identity on a regular $(m + 2)$-path. -/
theorem regularPartialAnticommutatorSuccSucc_regElemPath_eq_repairedSum {V : Type*} [Fintype V]
    (v u : V) (m : ℕ) (p : RegularElementaryPath V (m + 2)) :
    regularPartialAnticommutatorSuccSucc v u m (regElemPath p) =
      repairedPartialAnticommutatorSum v u p := by
  let x := regElemPath p; let F (w : V) := regularWeightedFaceSucc (vertexIndicator w)
  change regularPartialSucc v m (regularPartialSucc u (m + 1) x) +
    regularPartialSucc u m (regularPartialSucc v (m + 1) x) = _
  simp only [regularPartialSucc_def, regularWeightedBoundarySucc_def, LinearMap.sum_apply, map_sum]
  (conv_lhs => enter [1]; rw [Finset.sum_comm]); (conv_lhs => enter [2]; rw [Finset.sum_comm])
  rw [sum_prod_adjPair_eq (N := m + 1) (fun i k ↦ F v m k (F u (m + 1) i x))
    (fun i k ↦ F u m k (F v (m + 1) i x)), repairedPartialAnticommutatorSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsh₁ : ((k.succ : ℤ) - 1) = (k : ℤ) := by simp [Fin.val_succ]
    have hsh₂ : ((k.succ : ℤ) + 1) = (k : ℤ) + 2 := by simp [Fin.val_succ]; ring
    rw [face_adj_step v u k k.castSucc (le_refl _) (by dsimp; omega) p,
      face_adj_step u v k k.succ (by dsimp; omega) (le_refl _) p,
      face_adj_step v u k k.succ (by dsimp; omega) (le_refl _) p,
      face_adj_step u v k k.castSucc (le_refl _) (by dsimp; omega) p,
      comp_castSucc_succAbove_eq_deleteAdj, show (p.1 ∘ k.succ.succAbove) ∘ k.succAbove =
        deleteAdj p.1 k from rfl, succAbove_ge k.castSucc (le_refl _),
      succAbove_lt k.succ (by dsimp; omega), hsh₁, hsh₂, Fin.val_castSucc, Fin.val_succ,
      ← add_smul, ← add_smul, ← add_smul]
    congr 1; rw [show (-1 : ℝ) ^ (k.val + k.val) = 1 by rw [pow_add, neg_one_pow_mul_self],
      show (-1 : ℝ) ^ (k.val + (k.val + 1)) = -1 by
        rw [← add_assoc, pow_succ, pow_add, neg_one_pow_mul_self, one_mul]]; ring
  · intro i k hi₁ hi₂; dsimp [adjPairSwap]; split_ifs with hik
    · have hlt : i.val + 2 ≤ k.succ.val := by
        rcases eq_or_lt_of_le hik with h | h <;> [exact absurd (Fin.ext h) hi₁; (dsimp; omega)]
      have hc := DFunLike.congr_fun (regularWeightedFaceSucc_comp_regularWeightedFaceSucc
        (i := i) (j := k.succ) (vertexIndicator u) (vertexIndicator v) m hlt) x
      rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        show (⟨k.succ.val - 1, by omega⟩ : Fin (m + 2)) = k by ext; simp] at hc
      exact (add_comm _ _).trans (eq_neg_iff_add_eq_zero.mp hc)
    · have hlt : k.castSucc.val + 2 ≤ i.val := by
        have hne : i.val ≠ k.val + 1 := fun h ↦ hi₂ (Fin.ext h); dsimp; omega
      have hc := DFunLike.congr_fun (regularWeightedFaceSucc_comp_regularWeightedFaceSucc
        (i := k.castSucc) (j := i) (vertexIndicator v) (vertexIndicator u) m hlt) x
      simpa [F, LinearMap.coe_comp, Function.comp_apply] using eq_neg_iff_add_eq_zero.mp hc
/-- The repaired adjacent-deletion sum vanishes identically in $\mathcal{R}_m(V)$. -/
@[simp] theorem repairedPartialAnticommutatorSum_eq_zero {V : Type*} {m : ℕ}
    (v u : V) (p : RegularElementaryPath V (m + 2)) :
    repairedPartialAnticommutatorSum v u p = 0 := by classical
  let S : Finset V := Finset.univ.image p.1 ∪ {u, v}
  let uS : ↥S := ⟨u, by simp [S]⟩; let vS : ↥S := ⟨v, by simp [S]⟩
  let pS : RegularElementaryPath ↥S (m + 2) :=
    ⟨fun t ↦ ⟨p.1 t, by simp [S]⟩, fun t h ↦ p.2 t (congrArg Subtype.val h)⟩
  have hzero : repairedPartialAnticommutatorSum vS uS pS = 0 := by
    rw [← regularPartialAnticommutatorSuccSucc_regElemPath_eq_repairedSum,
      regularPartialAnticommutatorSuccSucc_eq_zero]; rfl
  have hppe (a b : ℤ) : pathPairEps pS.1 a b = pathPairEps p.1 a b := by
    rw [pathPairEps, pathPairEps]; split_ifs <;> first | rfl | exact complementDelta_subtype _ _
  rw [← show mapRegInj Subtype.val Subtype.val_injective
    (repairedPartialAnticommutatorSum vS uS pS) = repairedPartialAnticommutatorSum v u p by
      simp only [repairedPartialAnticommutatorSum, map_sum, map_smul, mapRegInj_regularProj, hppe,
        kroneckerDelta_subtype]; rfl, hzero, map_zero]
/-- Sharp repaired weighted boundary anti-commutator sum identity on $\mathcal{R}_{m+2}(V)$. -/
theorem regularBoundaryAnticommutatorSuccSucc_regElemPath_eq_repairedSum {V : Type*} [Fintype V]
    (f g : V → ℝ) (m : ℕ) (p : RegularElementaryPath V (m + 2)) :
    regularBoundaryAnticommutatorSuccSucc f g m (regElemPath p) =
      ∑ v : V, ∑ u : V, (f v * g u) • repairedPartialAnticommutatorSum v u p := by simp
private lemma regularWeightedBoundarySucc_fin_three_ne_zero_of {f : Fin 3 → ℝ} (hf : f 0 ≠ 0) :
    regularWeightedBoundarySucc f 0 ≠ 0 := fun h ↦ by
  let p : RegularElementaryPath (Fin 3) 1 := ⟨![0, 1], fun k ↦ by fin_cases k; decide⟩
  let r₁ : RegularElementaryPath (Fin 3) 0 := ⟨![1], isRegularPath_zero _⟩
  have hinner : regularPathInner (Fin 3) 0 (regularWeightedBoundarySucc f 0 (regElemPath p))
      (regElemPath r₁) = f 0 := by
    rw [regularWeightedBoundarySucc_def, Fin.sum_univ_two, LinearMap.add_apply,
      regularWeightedFaceSucc_regElemPath_zero, regularWeightedFaceSucc_regElemPath,
      regularProj_elemPath_of_isRegularPath (isRegularPath_zero _),
      show (⟨p.1 ∘ (0 : Fin 2).succAbove, isRegularPath_succAbove_zero p.2⟩ :
        RegularElementaryPath (Fin 3) 0) = r₁ by ext k; fin_cases k; rfl]
    have h1 : (⟨p.1 ∘ (1 : Fin 2).succAbove, isRegularPath_zero _⟩ :
        RegularElementaryPath (Fin 3) 0) ≠ r₁ := fun heq ↦ by
      simpa [p, r₁] using congrFun (congrArg Subtype.val heq) 0
    rw [map_add, LinearMap.add_apply, map_smul, map_smul]; classical
    simp [regularPathInner_regElemPath, h1, p]
  rw [h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at hinner; exact hf hinner.symm
private lemma regularWeightedCoboundary_fin_three_ne_zero_of {f : Fin 3 → ℝ} (hf : f 2 ≠ 0) :
    regularWeightedCoboundary f 1 ≠ 0 := fun h ↦ by
  let p : RegularElementaryPath (Fin 3) 1 := ⟨![0, 2], fun k ↦ by fin_cases k; decide⟩
  let q : RegularElementaryPath (Fin 3) 2 := ⟨![2, 0, 2], fun k ↦ by fin_cases k <;> decide⟩
  have hinner : regularPathInner (Fin 3) 2 (regularWeightedCoboundary f 1 (regElemPath p))
      (regElemPath q) = f 2 := by
    have hreg2 : IsRegularPath (q.1 ∘ (2 : Fin 3).succAbove) :=
      (show (2 : Fin 3) = Fin.last 2 from rfl) ▸ isRegularPath_succAbove_last q.2
    rw [regularPathInner_regularWeightedCoboundary, regularWeightedBoundarySucc_def,
      Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply,
      regularWeightedFaceSucc_regElemPath_zero, regularWeightedFaceSucc_regElemPath f 1 1,
      regularWeightedFaceSucc_regElemPath f 1 2,
      regularProj_elemPath_of_not_isRegularPath (fun hc ↦ hc 0 rfl),
      regularProj_elemPath_of_isRegularPath hreg2, smul_zero, add_zero,
      show (⟨q.1 ∘ (0 : Fin 3).succAbove, isRegularPath_succAbove_zero q.2⟩ :
        RegularElementaryPath (Fin 3) 1) = p by ext k; fin_cases k <;> rfl]
    have h2 : p ≠ ⟨q.1 ∘ (2 : Fin 3).succAbove, hreg2⟩ := fun heq ↦ by
      simpa [p, q] using congrFun (congrArg Subtype.val heq) 0
    rw [map_add, map_smul, map_smul]; classical simp [regularPathInner_regElemPath, h2, q]
  rw [h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at hinner; exact hf hinner.symm
/-- Non-vacuity on `Fin 3`: `regularPartialSucc (0 : Fin 3) 0` is nonzero. -/
theorem regularPartialSucc_fin_three_ne_zero : regularPartialSucc (0 : Fin 3) 0 ≠ 0 := by
  rw [regularPartialSucc_def]
  exact regularWeightedBoundarySucc_fin_three_ne_zero_of (by simp [vertexIndicator_apply])
/-- Non-vacuity on `Fin 3`: `regularPartial (0 : Fin 3) 1` is nonzero. -/
theorem regularPartial_fin_three_ne_zero : regularPartial (0 : Fin 3) 1 ≠ 0 := fun h ↦
  regularPartialSucc_fin_three_ne_zero <| by
    rw [← regularPathSpaceAtSuccSubOne_symm_comp_regularPartial, h, LinearMap.comp_zero]
/-- Non-vacuity on `Fin 3`: `regularDiff (2 : Fin 3) 1` is nonzero. -/
theorem regularDiff_fin_three_ne_zero : regularDiff (2 : Fin 3) 1 ≠ 0 := by
  rw [regularDiff_def]
  exact regularWeightedCoboundary_fin_three_ne_zero_of (by simp [vertexIndicator_apply])
/-- Non-vacuity on `Fin 3`: `regularWeightedBoundary (fun _ : Fin 3 ↦ 1) 1` is nonzero. -/
theorem regularWeightedBoundary_fin_three_ne_zero :
    regularWeightedBoundary (fun _ : Fin 3 ↦ 1) 1 ≠ 0 := fun h ↦
  regularWeightedBoundarySucc_fin_three_ne_zero_of one_ne_zero <| by
    rw [← regularPathSpaceAtSuccSubOne_symm_comp_regularWeightedBoundary, h, LinearMap.comp_zero]
/-- Non-vacuity on `Fin 3`: `regularWeightedCoboundary (fun _ : Fin 3 ↦ 1) 1` is nonzero. -/
theorem regularWeightedCoboundary_fin_three_ne_zero :
    regularWeightedCoboundary (fun _ : Fin 3 ↦ 1) 1 ≠ 0 :=
  regularWeightedCoboundary_fin_three_ne_zero_of one_ne_zero

end Papers.arxiv_2107_09868
