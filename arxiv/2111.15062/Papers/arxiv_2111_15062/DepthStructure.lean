module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2111_15062.Simplex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Depth Structure of Continuous Multiple Zeta Values

Formalizes Theorem `\label{dep}` in Section 3.2 of `arXiv:2111.15062`
(`main.tex`, v2 lines 144–157, 395–465): depth-filtration
monotonicity ($\mathfrak{D}_{r_1} \mathcal{Z}^{\mathcal{C}} \subseteq
\mathfrak{D}_{r_2} \mathcal{Z}^{\mathcal{C}}$ for $1 \le r_1 \le r_2$), spanning by shifted
$(1, \dots, 1, 2)$ values, finite-dimensionality, and the exponential upper bound
$\dim_{\mathbb{Q}} \mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} \le 2^{r - 1}$. Explicit low-depth
evaluations, the unit-cube integral, and the remarks on exact dimensions and strictness live in
`Papers.arxiv_2111_15062.DepthExamples`.

## Formalization Notes

In the proof of Theorem `\label{dep}` (ii) (`v2`, `line 425`), $F^{(k - 2)}$ is a display slip for
$F^{(k_1 - 2)}$.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set Topology

/-! ### 1. Definitions and Partial-Sum Coordinates -/

section Defs

/-- The depth-$s$ exponent tuple $(1, \dots, 1, 2)$. -/
def unitTwoIndex (s : ℕ) : Fin s → ℕ := fun i ↦ if i.1 + 1 = s then 2 else 1

/-- Definitional characterization of `unitTwoIndex`. -/
lemma unitTwoIndex_def (s : ℕ) : unitTwoIndex s = fun i ↦ if i.1 + 1 = s then 2 else 1 := by rfl

@[simp, grind =]
lemma unitTwoIndex_apply (s : ℕ) (i : Fin s) :
    unitTwoIndex s i = if i.1 + 1 = s then 2 else 1 := by rfl

/-- The shifted value $\zeta^{\mathcal{C}}_{m_1, \dots, m_s}(1, \dots, 1, 2)$. -/
noncomputable def shiftedUnitTwoMZV {s : ℕ} (m : Fin s → ℕ) : ℝ :=
  shiftedContMZVReal m (unitTwoIndex s)

/-- Definitional characterization of `shiftedUnitTwoMZV`. -/
lemma shiftedUnitTwoMZV_def {s : ℕ} (m : Fin s → ℕ) :
    shiftedUnitTwoMZV m = shiftedContMZVReal m (unitTwoIndex s) := by rfl

@[simp]
lemma shiftedUnitTwoMZV_ones (s : ℕ) :
    shiftedUnitTwoMZV (fun _ : Fin s ↦ 1) = contMZVReal (unitTwoIndex s) := by
  rw [shiftedUnitTwoMZV_def, shiftedContMZVReal_ones]

/-- The depth-$r$ $\mathbb{Q}$-subspace $\mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} \subseteq
\mathbb{R}$. -/
noncomputable def depthSpace (r : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ
    {v : ℝ | ∃ k : Fin r → ℕ, (∀ i, i.1 + 1 < r → 1 ≤ k i) ∧ (∀ i, i.1 + 1 = r → 2 ≤ k i) ∧
      v = contMZVReal k}

/-- Definitional characterization of `depthSpace`. -/
lemma depthSpace_def (r : ℕ) :
    depthSpace r = Submodule.span ℚ
      {v : ℝ | ∃ k : Fin r → ℕ, (∀ i, i.1 + 1 < r → 1 ≤ k i) ∧ (∀ i, i.1 + 1 = r → 2 ≤ k i) ∧
        v = contMZVReal k} := by rfl

/-- Every admissible depth-$r$ continuous multiple zeta value lies in `depthSpace r`. -/
lemma contMZVReal_mem_depthSpace {r : ℕ} {k : Fin r → ℕ}
    (h1 : ∀ i, i.1 + 1 < r → 1 ≤ k i) (h2 : ∀ i, i.1 + 1 = r → 2 ≤ k i) :
    contMZVReal k ∈ depthSpace r := Submodule.subset_span ⟨k, h1, h2, rfl⟩

/-- The $\mathbb{Q}$-span of $\zeta^{\mathcal{C}}_{m_1, \dots, m_s}(1, \dots, 1, 2)$ over all
compositions $m_1 + \dots + m_s = r$ ($s \ge 1, m_i \ge 1$). -/
noncomputable def shiftedUnitTwoGenSpace (r : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ
    {v : ℝ | ∃ (s : ℕ) (m : Fin s → ℕ), 1 ≤ s ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = r ∧
      v = shiftedUnitTwoMZV m}

/-- Definitional characterization of `shiftedUnitTwoGenSpace`. -/
lemma shiftedUnitTwoGenSpace_def (r : ℕ) :
    shiftedUnitTwoGenSpace r = Submodule.span ℚ
      {v : ℝ | ∃ (s : ℕ) (m : Fin s → ℕ), 1 ≤ s ∧ (∀ i, 1 ≤ m i) ∧ ∑ i, m i = r ∧
        v = shiftedUnitTwoMZV m} := by rfl

/-- Every shifted $(1, \dots, 1, 2)$ generator with $\sum m_i = r$ lies in
`shiftedUnitTwoGenSpace r`. -/
lemma shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace {s r : ℕ} {m : Fin s → ℕ}
    (hs : 1 ≤ s) (hm : ∀ i, 1 ≤ m i) (hsum : ∑ i, m i = r) :
    shiftedUnitTwoMZV m ∈ shiftedUnitTwoGenSpace r :=
  Submodule.subset_span ⟨s, m, hs, hm, hsum, rfl⟩

end Defs

section PartialSumCoords

/-- Previous coordinate in partial-sum coordinates, taking `0` at index `0`. -/
def prevVal {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.1 then t ⟨i.1 - 1, by omega⟩ else 0

/-- Definitional characterization of `prevVal`. -/
lemma prevVal_def {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    prevVal t i = if h : 0 < i.1 then t ⟨i.1 - 1, by omega⟩ else 0 := by rfl

/-- Partial-sum coordinate domain $\{t \in \mathbb{R}^n : t_{i-1} + m_i \le t_i\}$. -/
def partialSumDomain {n : ℕ} (m : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {t | ∀ i : Fin n, prevVal t i + m i ≤ t i}

/-- Definitional characterization of `partialSumDomain`. -/
lemma partialSumDomain_def {n : ℕ} (m : Fin n → ℝ) :
    partialSumDomain m = {t | ∀ i : Fin n, prevVal t i + m i ≤ t i} := by rfl

/-- Membership characterization of `partialSumDomain`. -/
lemma mem_partialSumDomain_iff {n : ℕ} {m : Fin n → ℝ} {t : Fin n → ℝ} :
    t ∈ partialSumDomain m ↔ ∀ i : Fin n, prevVal t i + m i ≤ t i := by rfl

/-- Separated-variable integrand $\prod_{i=1}^n t_i^{-k_i}$ in partial-sum coordinates. -/
noncomputable def sepIntegrand {n : ℕ} (k : Fin n → ℕ) (t : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ((t i) ^ k i)⁻¹

/-- Definitional characterization of `sepIntegrand`. -/
lemma sepIntegrand_def {n : ℕ} (k : Fin n → ℕ) (t : Fin n → ℝ) :
    sepIntegrand k t = ∏ i : Fin n, ((t i) ^ k i)⁻¹ := by rfl

private lemma sum_update_nat {n : ℕ} (f : Fin n → ℕ) (a : Fin n) (v : ℕ) :
    ∑ i, Function.update f a v i + f a = ∑ i, f i + v := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update f a v) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have h3 : ∑ i ∈ Finset.univ.erase a, Function.update f a v i =
      ∑ i ∈ Finset.univ.erase a, f i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  rw [Function.update_self, h3] at h1; omega

private lemma sepIntegrand_update_add_single {n : ℕ} (k : Fin n → ℕ) (idx : Fin n) (d : ℕ)
    (y : Fin n → ℝ) (δ : ℝ) :
    sepIntegrand (Function.update k idx d) (y + Pi.single idx δ) =
      ((y idx + δ) ^ d)⁻¹ * ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k t)⁻¹ := by
  rw [sepIntegrand, ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
    Function.update_self, Pi.add_apply, Pi.single_eq_same]
  congr 1; exact Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]

private lemma sepIntegrand_update {n : ℕ} (k : Fin n → ℕ) (idx : Fin n) (d : ℕ) (y : Fin n → ℝ) :
    sepIntegrand (Function.update k idx d) y =
      ((y idx) ^ d)⁻¹ * ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k t)⁻¹ := by
  simpa using sepIntegrand_update_add_single k idx d y 0

private lemma sepIntegrand_erase {n : ℕ} (k : Fin n → ℕ) (idx : Fin n) (y : Fin n → ℝ) :
    sepIntegrand k y = ((y idx) ^ k idx)⁻¹ * ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k t)⁻¹ := by
  rw [sepIntegrand, ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]

private lemma admissible_snoc_two {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    (∀ j : Fin (n + 1), j.1 + 1 < n + 1 → 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) k 2 j) ∧
    (∀ j : Fin (n + 1), j.1 + 1 = n + 1 → 2 ≤ Fin.snoc (α := fun _ ↦ ℕ) k 2 j) :=
  ⟨fun j hj ↦ by
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · simpa using hk i
    · simp at hj,
   fun j hj ↦ by
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · simp only [Fin.val_castSucc] at hj; omega
    · simp⟩

/-- Measurability of the partial-sum domain `partialSumDomain m`. -/
lemma measurableSet_partialSumDomain {n : ℕ} (m : Fin n → ℝ) :
    MeasurableSet (partialSumDomain m) := by
  rw [show partialSumDomain m = ⋂ i : Fin n, {t | prevVal t i + m i ≤ t i} by
    ext t; simp [partialSumDomain]]
  refine MeasurableSet.iInter fun i ↦ IsClosed.measurableSet (isClosed_le ?_ (continuous_apply i))
  by_cases h : 0 < i.1
  · rw [show (fun t : Fin n → ℝ ↦ prevVal t i + m i) = fun t ↦ t ⟨i.1 - 1, by omega⟩ + m i from
      funext fun _ ↦ by simp [prevVal, h]]; fun_prop
  · rw [show (fun t : Fin n → ℝ ↦ prevVal t i + m i) = fun _ ↦ m i from
      funext fun _ ↦ by simp [prevVal, h]]; fun_prop

/-- Positivity of coordinates on `partialSumDomain m` when all shifts `m i` are positive. -/
lemma partialSumDomain_pos {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {t : Fin n → ℝ} (ht : t ∈ partialSumDomain m) (i : Fin n) : 0 < t i := by
  induction hi : i.1 generalizing i with
  | zero =>
    have h0 := ht i; simp only [prevVal, hi, lt_self_iff_false, ↓reduceDIte, zero_add] at h0
    exact (hm i).trans_le h0
  | succ k ih =>
    have h1 := ht i; simp only [prevVal, show 0 < i.1 by omega, ↓reduceDIte] at h1
    linarith [hm i, ih ⟨i.1 - 1, by omega⟩ (by change i.1 - 1 = k; omega)]

private def partialSumsEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x j := ∑ i ∈ Finset.Iic j, x i
  invFun t i := t i - prevVal t i
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]
  left_inv x := funext fun i ↦ by
    dsimp only; by_cases h : 0 < i.1
    · simp only [prevVal, h, ↓reduceDIte]
      rw [show Finset.Iic i = insert i (Finset.Iic ⟨i.1 - 1, by omega⟩) by
        ext a; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
        omega, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]; omega), add_sub_cancel_right]
    · rw [show Finset.Iic i = {i} by
        ext a; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
        omega]; simp [prevVal, h]
  right_inv t := funext fun j ↦ by
    dsimp only; induction hj : j.1 generalizing j with
    | zero =>
      rw [show Finset.Iic j = {j} by
        ext a; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
        omega]; simp [prevVal, hj]
    | succ k ih =>
      rw [show Finset.Iic j = insert j (Finset.Iic ⟨k, by omega⟩) by
        ext a; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
        omega, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]; omega), ih ⟨k, by omega⟩ rfl,
        show prevVal t j = t ⟨k, by omega⟩ by
          simp only [prevVal, show 0 < j.1 by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by change j.1 - 1 = k; omega)]; ring

private lemma measurePreserving_partialSumsEquiv (n : ℕ) :
    MeasurePreserving (partialSumsEquiv n) volume volume := by
  have hdet : LinearMap.det (partialSumsEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
    let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (partialSumsEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    have hM : ∀ i j : Fin n, M i j = if j ≤ i then 1 else 0 := fun i j ↦ by
      simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
        partialSumsEquiv, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_pi_single', Finset.mem_Iic]
    rw [Matrix.det_of_isLowerTriangular M fun i j hij ↦ by
      have hij' : i < j := hij; rw [hM i j]; simp [not_le.mpr hij']]
    exact Finset.prod_eq_one fun i _ ↦ by rw [hM i i]; simp
  refine ⟨(partialSumsEquiv n).toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
  simpa [hdet] using Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := (partialSumsEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) (by rw [hdet]; exact one_ne_zero)

/-- Partial-sum coordinate integral representation and integrability of `shiftedContMZVReal`. -/
lemma shiftedContMZVReal_eq_partialSumDomain {n : ℕ} (m k : Fin n → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hk : (fun i ↦ (k i : ℝ)) ∈ cmzvRealConvRegion n) :
    IntegrableOn (sepIntegrand k) (partialSumDomain (fun i ↦ (m i : ℝ))) ∧
    shiftedContMZVReal m k = ∫ t in partialSumDomain (fun i ↦ (m i : ℝ)), sepIntegrand k t := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toEquiv := (partialSumsEquiv n).toEquiv
      measurable_toFun :=
        (partialSumsEquiv n).toLinearMap.continuous_of_finiteDimensional.measurable
      measurable_invFun :=
        (partialSumsEquiv n).symm.toLinearMap.continuous_of_finiteDimensional.measurable }
  have hmp := (measurePreserving_partialSumsEquiv n).symm e
  have hpre : e.symm ⁻¹' shiftedCmzvDomain (fun i ↦ (m i : ℝ)) =
      partialSumDomain (fun i ↦ (m i : ℝ)) := by
    ext t; simp only [mem_preimage, mem_shiftedCmzvDomain_iff, partialSumDomain, mem_ofPred_eq]
    exact forall_congr' fun i ↦ le_sub_iff_add_le'
  have hcomp : cmzvRealIntegrand k ∘ e.symm = sepIntegrand k := funext fun t ↦ by
    change cmzvRealIntegrand k ((partialSumsEquiv n).symm t) = sepIntegrand k t
    rw [cmzvRealIntegrand_apply, sepIntegrand]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have heq := congrFun ((partialSumsEquiv n).apply_symm_apply t) j
    change ∑ i ∈ Finset.Iic j, (partialSumsEquiv n).symm t i = t j at heq; rw [heq]
  refine ⟨by rw [← hcomp, ← hpre, hmp.integrableOn_comp_preimage e.symm.measurableEmbedding]
             exact integrableOn_cmzvRealIntegrand_shifted m k hm hk, ?_⟩
  rw [shiftedContMZVReal_def, ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre]
  exact setIntegral_congr_fun (measurableSet_partialSumDomain _) fun t _ ↦ congrFun hcomp t

private lemma preimage_partialSumDomain_add_single {n : ℕ} (m m' : Fin n → ℝ)
    (idx : Fin n) (δ : ℝ) (hm_idx : m' idx = m idx + δ)
    (hm_next : ∀ i : Fin n, i.1 = idx.1 + 1 → m' i = m i - δ)
    (hm_other : ∀ i : Fin n, i ≠ idx → i.1 ≠ idx.1 + 1 → m' i = m i) :
    (fun y : Fin n → ℝ ↦ y + Pi.single idx δ) ⁻¹' partialSumDomain m' = partialSumDomain m := by
  ext y; simp only [mem_preimage, partialSumDomain, mem_ofPred_eq, Pi.add_apply]
  refine forall_congr' fun i ↦ ?_
  have hpv_ne : ∀ (_ : i.1 ≠ idx.1 + 1), prevVal (y + Pi.single idx δ) i = prevVal y i :=
    fun hnot ↦ by
      unfold prevVal; split_ifs with h
      · simp [Pi.single_eq_of_ne (show (⟨i.1 - 1, by omega⟩ : Fin n) ≠ idx from fun e ↦
          hnot (by have := congrArg Fin.val e; dsimp at this; omega))]
      · rfl
  by_cases hi : i = idx
  · subst hi; rw [hpv_ne (by omega), Pi.single_eq_same, hm_idx]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · by_cases hnext : i.1 = idx.1 + 1
    · have heq : (⟨i.1 - 1, by omega⟩ : Fin n) = idx := Fin.ext (by change i.1 - 1 = idx.1; omega)
      simp only [prevVal, show 0 < i.1 by omega, ↓reduceDIte, heq, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hi, hm_next i hnext]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [hpv_ne hnext, Pi.single_eq_of_ne hi, add_zero, hm_other i hi hnext]

/-- Coordinate translation invariance for integrals on `partialSumDomain`. -/
lemma setIntegral_partialSumDomain_add_single {n : ℕ} (m m' : Fin n → ℝ)
    (idx : Fin n) (δ : ℝ) (hm_idx : m' idx = m idx + δ)
    (hm_next : ∀ i : Fin n, i.1 = idx.1 + 1 → m' i = m i - δ)
    (hm_other : ∀ i : Fin n, i ≠ idx → i.1 ≠ idx.1 + 1 → m' i = m i) (f : (Fin n → ℝ) → ℝ) :
    (∫ y in partialSumDomain m, f (y + Pi.single idx δ)) = ∫ y in partialSumDomain m', f y := by
  let v : Fin n → ℝ := Pi.single idx δ
  have hcomp := (measurePreserving_add_right volume v).setIntegral_preimage_emb
    (Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding f (partialSumDomain m')
  rwa [preimage_partialSumDomain_add_single m m' idx δ hm_idx hm_next hm_other] at hcomp

/-- Coordinate translation preserves integrability on `partialSumDomain`. -/
lemma integrableOn_partialSumDomain_add_single {n : ℕ} (m m' : Fin n → ℝ)
    (idx : Fin n) (δ : ℝ) (hm_idx : m' idx = m idx + δ)
    (hm_next : ∀ i : Fin n, i.1 = idx.1 + 1 → m' i = m i - δ)
    (hm_other : ∀ i : Fin n, i ≠ idx → i.1 ≠ idx.1 + 1 → m' i = m i)
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (partialSumDomain m')) :
    IntegrableOn (fun y ↦ f (y + Pi.single idx δ)) (partialSumDomain m) := by
  let v : Fin n → ℝ := Pi.single idx δ
  rw [← preimage_partialSumDomain_add_single m m' idx δ hm_idx hm_next hm_other]
  exact ((measurePreserving_add_right volume v).integrableOn_comp_preimage
    (Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding).mpr hf

/-- The exponent tuple `unitTwoIndex s` lies in the convergence region `cmzvRealConvRegion s`. -/
lemma unitTwoIndex_admissible (s : ℕ) :
    (fun j ↦ (unitTwoIndex s j : ℝ)) ∈ cmzvRealConvRegion s :=
  admissible_tail_two_mem_cmzvRealConvRegion
    (fun j hj ↦ by simp [hj.ne]) (fun j hj ↦ by simp [hj])

/-- Exact evaluation of a depth-1 shifted continuous multiple zeta value. -/
lemma shiftedContMZVReal_singleton {m k : Fin 1 → ℕ} (hm : 1 ≤ m 0) (hk : 2 ≤ k 0) :
    shiftedContMZVReal m k = ((k 0 : ℝ) - 1)⁻¹ * ((m 0 : ℝ) ^ (k 0 - 1))⁻¹ := by
  rw [shiftedContMZVReal_def]
  let em := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hpre : em.symm ⁻¹' shiftedCmzvDomain (fun j ↦ (m j : ℝ)) = Set.Ici (m 0 : ℝ) := by
    ext u; simp [em, mem_shiftedCmzvDomain_iff]
  rw [← (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm.setIntegral_preimage_emb
    em.symm.measurableEmbedding (cmzvRealIntegrand k) _, hpre]
  have hfun : (fun u : ℝ ↦ cmzvRealIntegrand k (em.symm u)) = fun u : ℝ ↦ ((0 + u) ^ k 0)⁻¹ :=
    funext fun u ↦ by simp [em, cmzvRealIntegrand_apply]
  have hm0 : (0 : ℝ) < 0 + (m 0 : ℝ) := by rw [zero_add]; exact_mod_cast (by omega : 0 < m 0)
  rw [hfun, integral_Ici_add_natCast_pow hk hm0, zero_add]

private lemma setIntegral_peel_coord {n : ℕ} (p : Fin (n + 1)) (D : Set (Fin (n + 1) → ℝ))
    (D' : Set (Fin n → ℝ)) (I : (Fin n → ℝ) → Set ℝ)
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hI : ∀ y ∈ D', MeasurableSet (I y))
    (hmem : ∀ (u : ℝ) (y : Fin n → ℝ),
      Fin.insertNth (α := fun _ ↦ ℝ) p u y ∈ D ↔ y ∈ D' ∧ u ∈ I y)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IntegrableOn f D) :
    IntegrableOn (fun y ↦ ∫ u in I y, f (Fin.insertNth (α := fun _ ↦ ℝ) p u y)) D' ∧
    (∫ x in D, f x) = ∫ y in D', ∫ u in I y, f (Fin.insertNth (α := fun _ ↦ ℝ) p u y) := by
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) p
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) p).symm
  have hsymm : ∀ q : ℝ × (Fin n → ℝ), em.symm q = Fin.insertNth (α := fun _ ↦ ℝ) p q.1 q.2 :=
    fun q ↦ by ext i; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  let S : Set (ℝ × (Fin n → ℝ)) := em.symm ⁻¹' D
  have hS_meas : MeasurableSet S := em.symm.measurable hD
  have hint_S : Integrable (S.indicator (f ∘ em.symm)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hS_meas]
    exact (hmp.integrableOn_comp_preimage em.symm.measurableEmbedding).mpr hf
  have hslice : ∀ y ∈ D', (∫ u : ℝ, S.indicator (f ∘ em.symm) (u, y)) =
      ∫ u in I y, f (Fin.insertNth (α := fun _ ↦ ℝ) p u y) := fun y hy ↦ by
    rw [← integral_indicator (hI y hy)]; congr 1; funext u
    by_cases hu : u ∈ I y
    · have hmemS : (u, y) ∈ S := (hmem u y).mpr ⟨hy, hu⟩
      simp [Set.indicator_of_mem, hmemS, hu, hsymm]
    · have hnotS : (u, y) ∉ S := fun h ↦ hu ((hmem u y).mp h).2
      simp [Set.indicator_of_notMem, hnotS, hu]
  refine ⟨hint_S.integral_prod_right.integrableOn.congr_fun hslice hD', ?_⟩
  rw [← hmp.setIntegral_preimage_emb em.symm.measurableEmbedding f D, ← integral_indicator hS_meas,
    Measure.volume_eq_prod]
  change (∫ z, S.indicator (f ∘ em.symm) z ∂volume.prod volume) = _
  rw [integral_prod_symm _ hint_S, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    simp [show ∀ u : ℝ, S.indicator (f ∘ em.symm) (u, y) = 0 from fun u ↦
      Set.indicator_of_notMem (fun h ↦ hy ((hmem u y).mp h).1) _]]
  exact setIntegral_congr_fun hD' hslice

private lemma integral_Icc_inv_pow {L U : ℝ} {p : ℕ} (hp : 2 ≤ p) (hL : 0 < L) (hLU : L ≤ U) :
    (∫ u in Set.Icc L U, (u ^ p)⁻¹) = ((p : ℝ) - 1)⁻¹ * ((L ^ (p - 1))⁻¹ - (U ^ (p - 1))⁻¹) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hLU]
  let F : ℝ → ℝ := fun u ↦ -(((p : ℝ) - 1)⁻¹ * (u ^ (p - 1))⁻¹)
  have hderiv : ∀ u ∈ Set.uIcc L U, HasDerivAt F ((u ^ p)⁻¹) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hLU] at hu; have hu_pos : 0 < u := hL.trans_le hu.1
    convert (((hasDerivAt_pow (p - 1) u).inv (pow_pos hu_pos _).ne').const_mul
      (((p : ℝ) - 1)⁻¹)).neg using 1
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpne : (p : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
                                      linarith
    have hpow : (u ^ (p - 1)) ^ 2 = u ^ (p - 1 - 1) * u ^ p := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hsub, hpow]; field_simp [hpne, (pow_pos hu_pos _).ne']
  have hcont : ContinuousOn (fun u : ℝ ↦ (u ^ p)⁻¹) (Set.uIcc L U) := by
    rw [Set.uIcc_of_le hLU]
    exact ContinuousOn.inv₀ (continuousOn_id.pow p) fun u hu ↦ (pow_pos (hL.trans_le hu.1) p).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]; ring

/-- Integrates out the final coordinate in partial-sum coordinates. -/
lemma partialSumDomain_peel_last {s' : ℕ} (m k : Fin (s' + 2) → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hk : (fun i ↦ (k i : ℝ)) ∈ cmzvRealConvRegion (s' + 2))
    (hlast : 2 ≤ k (Fin.last (s' + 1))) :
    IntegrableOn (fun y : Fin (s' + 1) → ℝ ↦
      sepIntegrand (fun j ↦ k j.castSucc) y *
        ((y (Fin.last s') + (m (Fin.last (s' + 1)) : ℝ)) ^ (k (Fin.last (s' + 1)) - 1))⁻¹)
      (partialSumDomain (fun i ↦ (m i.castSucc : ℝ))) ∧
    shiftedContMZVReal m k =
      ((k (Fin.last (s' + 1)) : ℝ) - 1)⁻¹ *
        ∫ y in partialSumDomain (fun i ↦ (m i.castSucc : ℝ)),
          sepIntegrand (fun j ↦ k j.castSucc) y *
            ((y (Fin.last s') + (m (Fin.last (s' + 1)) : ℝ)) ^ (k (Fin.last (s' + 1)) - 1))⁻¹ := by
  obtain ⟨hint_t, heq_t⟩ := shiftedContMZVReal_eq_partialSumDomain m k hm hk
  have hins_cast : ∀ (u : ℝ) (y : Fin (s' + 1) → ℝ) (j : Fin (s' + 1)),
      Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (s' + 1)) u y j.castSucc = y j := fun u y j ↦ by
    simpa only [Fin.succAbove_last] using
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last (s' + 1)) u y j
  have hpeel := setIntegral_peel_coord (Fin.last (s' + 1))
    (partialSumDomain (fun i ↦ (m i : ℝ))) (partialSumDomain (fun i ↦ (m i.castSucc : ℝ)))
    (fun y ↦ Set.Ici (y (Fin.last s') + (m (Fin.last (s' + 1)) : ℝ)))
    (measurableSet_partialSumDomain _) (measurableSet_partialSumDomain _)
    (fun _ _ ↦ measurableSet_Ici) (fun u y ↦ by
      simp only [partialSumDomain, mem_ofPred_eq, mem_Ici]; rw [Fin.forall_fin_succ']
      refine and_congr (forall_congr' fun j ↦ ?_) ?_
      · rw [show prevVal (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (s' + 1)) u y) j.castSucc =
            prevVal y j by
          unfold prevVal; by_cases h : 0 < j.1
          · have h1 : 0 < j.castSucc.1 := h; simp only [h1, h, ↓reduceDIte]
            exact hins_cast u y ⟨j.1 - 1, by omega⟩
          · have h1 : ¬0 < j.castSucc.1 := h; simp only [h1, h, ↓reduceDIte], hins_cast]
      · rw [show prevVal (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (s' + 1)) u y)
            (Fin.last (s' + 1)) = y (Fin.last s') by
          simp only [prevVal, Fin.val_last, Nat.succ_pos, ↓reduceDIte]
          exact hins_cast u y (Fin.last s'), Fin.insertNth_apply_same]) hint_t
  have hinner : ∀ y ∈ partialSumDomain (fun i ↦ (m i.castSucc : ℝ)),
      (∫ u in Set.Ici (y (Fin.last s') + (m (Fin.last (s' + 1)) : ℝ)),
        sepIntegrand k (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (s' + 1)) u y)) =
        ((k (Fin.last (s' + 1)) : ℝ) - 1)⁻¹ * (sepIntegrand (fun j ↦ k j.castSucc) y *
          ((y (Fin.last s') + (m (Fin.last (s' + 1)) : ℝ)) ^ (k (Fin.last (s' + 1)) - 1))⁻¹) :=
    fun y hy ↦ by
      have hy_pos : 0 < y (Fin.last s') := partialSumDomain_pos
        (fun i ↦ by have := hm i.castSucc; exact_mod_cast (by omega : 0 < m i.castSucc)) hy _
      have hm_pos : (0 : ℝ) < (m (Fin.last (s' + 1)) : ℝ) := by
        have := hm (Fin.last (s' + 1)); exact_mod_cast (by omega : 0 < m (Fin.last (s' + 1)))
      rw [show (fun u : ℝ ↦
            sepIntegrand k (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (s' + 1)) u y)) =
          fun u ↦ sepIntegrand (fun j ↦ k j.castSucc) y * ((0 + u) ^ k (Fin.last (s' + 1)))⁻¹ from
        funext fun u ↦ by
          rw [sepIntegrand, Fin.prod_univ_castSucc, Fin.insertNth_apply_same, zero_add]
          congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hins_cast],
        integral_const_mul, integral_Ici_add_natCast_pow hlast (by linarith), zero_add]; ring
  have hk_ne : (k (Fin.last (s' + 1)) : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (k (Fin.last (s' + 1)) : ℝ) := by
      exact_mod_cast (by omega : 1 < k (Fin.last (s' + 1)))
    linarith
  refine ⟨IntegrableOn.congr_fun (hpeel.1.const_mul ((k (Fin.last (s' + 1)) : ℝ) - 1))
    (fun y hy ↦ by rw [hinner y hy]; field_simp [hk_ne]) (measurableSet_partialSumDomain _), ?_⟩
  rw [heq_t, hpeel.2, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_partialSumDomain _) hinner

private lemma partialSumDomain_peel_inner {s' : ℕ} (m k : Fin (s' + 3) → ℕ)
    (j : Fin (s' + 1)) (hm : ∀ i, 1 ≤ m i)
    (h1 : ∀ i, i.1 + 1 < s' + 3 → 1 ≤ k i) (h2 : ∀ i, i.1 + 1 = s' + 3 → 2 ≤ k i)
    (hkj : 2 ≤ k j.castSucc.castSucc) :
    let j₀ : Fin (s' + 3) := j.castSucc.castSucc
    let j₁ : Fin (s' + 2) := j.castSucc
    let m_merged : Fin (s' + 2) → ℕ := Function.update (m ∘ j₀.succAbove) j₁ (m j₀ + m j₁.succ)
    let k_red : Fin (s' + 2) → ℕ := k ∘ j₀.succAbove
    shiftedContMZVReal m k =
      ((k j₀ : ℝ) - 1)⁻¹ *
        ∫ y in partialSumDomain (fun i ↦ (m_merged i : ℝ)),
          (((prevVal y j₁ + (m j₀ : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y -
            ((y j₁ - (m j₁.succ : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y) := by
  intro j₀ j₁ m_merged k_red
  obtain ⟨hint_t, heq_t⟩ := shiftedContMZVReal_eq_partialSumDomain m k hm
    (admissible_tail_two_mem_cmzvRealConvRegion h1 h2)
  have hj0_j1 : j₀.succAbove j₁ = j₁.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr le_rfl)
  have hpeel := setIntegral_peel_coord j₀ (partialSumDomain (fun i ↦ (m i : ℝ)))
    (partialSumDomain (fun i ↦ (m_merged i : ℝ)))
    (fun y ↦ Set.Icc (prevVal y j₁ + (m j₀ : ℝ)) (y j₁ - (m j₁.succ : ℝ)))
    (measurableSet_partialSumDomain _) (measurableSet_partialSumDomain _)
    (fun _ _ ↦ measurableSet_Icc) (fun u y ↦ by
      simp only [partialSumDomain, mem_ofPred_eq, mem_Icc]
      have hpv_j0 : prevVal (Fin.insertNth (α := fun _ ↦ ℝ) j₀ u y) j₀ = prevVal y j₁ := by
        unfold prevVal; by_cases hj : 0 < j.1
        · have h1' : 0 < j₀.1 := hj; have h2' : 0 < j₁.1 := hj; simp only [h1', h2', ↓reduceDIte]
          rw [show (⟨j₀.1 - 1, by omega⟩ : Fin (s' + 3)) = j₀.succAbove ⟨j₁.1 - 1, by omega⟩ by
            rw [Fin.succAbove_of_castSucc_lt _ _
              (by rw [Fin.lt_def]; change j.1 - 1 < j.1; omega)]
            exact Fin.ext rfl, Fin.insertNth_apply_succAbove]
        · have h1' : ¬0 < j₀.1 := hj; have h2' : ¬0 < j₁.1 := hj; simp only [h1', h2', ↓reduceDIte]
      have hpv_j1s : prevVal (Fin.insertNth (α := fun _ ↦ ℝ) j₀ u y) j₁.succ = u := by
        simp only [prevVal, Fin.val_succ, Nat.succ_pos, ↓reduceDIte]
        rw [show (⟨j₁.1 + 1 - 1, by omega⟩ : Fin (s' + 3)) = j₀ from Fin.ext (by simp [j₀, j₁]),
          Fin.insertNth_apply_same]
      have hpv_other : ∀ b : Fin (s' + 2), b ≠ j₁ →
          prevVal (Fin.insertNth (α := fun _ ↦ ℝ) j₀ u y) (j₀.succAbove b) = prevVal y b := by
        intro b hb; by_cases hlt : b.castSucc < j₀
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; unfold prevVal; by_cases hb0 : 0 < b.1
          · have h1' : 0 < b.castSucc.1 := hb0; simp only [h1', hb0, ↓reduceDIte]
            rw [show (⟨b.castSucc.1 - 1, by omega⟩ : Fin (s' + 3)) =
                j₀.succAbove ⟨b.1 - 1, by omega⟩ by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by
                rw [Fin.lt_def] at hlt ⊢; change b.1 - 1 < j.1; change b.1 < j.1 at hlt; omega)]
              exact Fin.ext rfl, Fin.insertNth_apply_succAbove]
          · have h1' : ¬0 < b.castSucc.1 := hb0; simp only [h1', hb0, ↓reduceDIte]
        · have hgt : j.1 < b.1 := by
            have := le_of_not_gt hlt; rw [Fin.le_def] at this
            have hne : b.1 ≠ j.1 := fun e ↦ hb (Fin.ext e); change j.1 ≤ b.1 at this; omega
          rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]; unfold prevVal
          simp only [Fin.val_succ, Nat.succ_pos, show 0 < b.1 by omega, ↓reduceDIte]
          rw [show (⟨b.1 + 1 - 1, by omega⟩ : Fin (s' + 3)) =
              j₀.succAbove ⟨b.1 - 1, by omega⟩ by
            rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; change j.1 ≤ b.1 - 1; omega)]
            exact Fin.ext (by simp; omega), Fin.insertNth_apply_succAbove]
      constructor
      · intro hall
        have hj0 := hall j₀; rw [hpv_j0, Fin.insertNth_apply_same] at hj0
        have hj1s := hall j₁.succ
        rw [hpv_j1s, ← hj0_j1, Fin.insertNth_apply_succAbove, hj0_j1] at hj1s
        refine ⟨fun b ↦ ?_, hj0, by linarith⟩
        by_cases hb : b = j₁
        · subst hb; simp only [m_merged, Function.update_self, Nat.cast_add]; linarith
        · have hsb := hall (j₀.succAbove b)
          rw [hpv_other b hb, Fin.insertNth_apply_succAbove] at hsb; simpa [m_merged, hb] using hsb
      · rintro ⟨hy, hlo, hhi⟩ i; by_cases hi : i = j₀
        · subst hi; rw [hpv_j0, Fin.insertNth_apply_same]; exact hlo
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hi; by_cases hb : b = j₁
          · subst hb; rw [hj0_j1, hpv_j1s, ← hj0_j1, Fin.insertNth_apply_succAbove, hj0_j1]
            linarith
          · rw [hpv_other b hb, Fin.insertNth_apply_succAbove]
            simpa [m_merged, hb] using hy b) hint_t
  rw [heq_t, hpeel.2, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_partialSumDomain _) fun y hy ↦ ?_
  have hm_m_pos : ∀ i, (0 : ℝ) < (m_merged i : ℝ) := fun i ↦ by
    by_cases hi : i = j₁
    · subst hi; simp only [m_merged, Function.update_self]
      have := hm j₀; have := hm j₁.succ; exact_mod_cast (by omega : 0 < m j₀ + m j₁.succ)
    · simp only [m_merged, Function.update_of_ne hi, Function.comp_apply]
      have := hm (j₀.succAbove i); exact_mod_cast (by omega : 0 < m (j₀.succAbove i))
  have hpv_nn : 0 ≤ prevVal y j₁ := by
    unfold prevVal; split_ifs with h
    · exact (partialSumDomain_pos hm_m_pos hy _).le
    · exact le_rfl
  have hm0_pos : (0 : ℝ) < (m j₀ : ℝ) := by have := hm j₀; exact_mod_cast (by omega : 0 < m j₀)
  have hLU : prevVal y j₁ + (m j₀ : ℝ) ≤ y j₁ - (m j₁.succ : ℝ) := by
    have h1' := hy j₁; simp only [m_merged, Function.update_self, Nat.cast_add] at h1'; linarith
  rw [show (fun u : ℝ ↦ sepIntegrand k (Fin.insertNth (α := fun _ ↦ ℝ) j₀ u y)) =
      fun u ↦ (u ^ k j₀)⁻¹ * sepIntegrand k_red y from funext fun u ↦ by
    rw [sepIntegrand, Fin.prod_univ_succAbove _ j₀, Fin.insertNth_apply_same]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [k_red],
    integral_mul_const, integral_Icc_inv_pow hkj (by linarith) hLU]; ring

/-- Congruence of `shiftedUnitTwoMZV` along an equality of tuple lengths. -/
lemma shiftedUnitTwoMZV_congr_len {s₁ s₂ : ℕ} (h : s₁ = s₂) {m₁ : Fin s₁ → ℕ}
    {m₂ : Fin s₂ → ℕ} (hm : ∀ i : Fin s₁, m₁ i = m₂ (Fin.cast h i)) :
    shiftedUnitTwoMZV m₁ = shiftedUnitTwoMZV m₂ := by subst h; congr 1; ext i; exact hm i

end PartialSumCoords

/-! ### 2. Depth-Filtration Monotonicity (Theorem `\label{dep}` (i)) -/

section DepthMonotonicity

/-- Depth-stepping identity (Theorem `\label{dep}` (i)):
$\zeta^{\mathcal{C}}(k_1, \dots, k_r)
= \zeta^{\mathcal{C}}(k_1, \dots, k_{r-1}, k_r - 1, 2)
+ \zeta^{\mathcal{C}}(k_1, \dots, k_{r-1}, k_r, 2)$. -/
theorem contMZVReal_depth_step {r : ℕ} (hr : 1 ≤ r) {k : Fin r → ℕ}
    (h1 : ∀ i, i.1 + 1 < r → 1 ≤ k i) (h2 : ∀ i, i.1 + 1 = r → 2 ≤ k i) :
    contMZVReal k =
      contMZVReal (Fin.snoc (fun i ↦ if i.1 + 1 = r then k i - 1 else k i) 2) +
        contMZVReal (Fin.snoc k 2) := by
  cases r with
  | zero => omega
  | succ r' =>
    let k' : Fin (r' + 1) → ℕ := fun i ↦ if i.1 + 1 = r' + 1 then k i - 1 else k i
    have hk'1 : ∀ i, 1 ≤ k' i := fun i ↦ by
      by_cases hi : i.1 + 1 = r' + 1
      · dsimp only [k']; simp only [hi, ↓reduceIte]; have := h2 i hi; omega
      · dsimp only [k']; simp only [hi, ↓reduceIte]; exact h1 i (by omega)
    have hk1 : ∀ i, 1 ≤ k i := fun i ↦ by
      by_cases hi : i.1 + 1 = r' + 1
      · have := h2 i hi; omega
      · exact h1 i (by omega)
    obtain ⟨ha_int, ha_eq⟩ := partialSumDomain_peel_last (fun _ ↦ 1) (Fin.snoc k' 2)
      (fun _ ↦ le_rfl) (admissible_tail_two_mem_cmzvRealConvRegion (admissible_snoc_two hk'1).1
        (admissible_snoc_two hk'1).2) (by simp)
    obtain ⟨hb_int, hb_eq⟩ := partialSumDomain_peel_last (fun _ ↦ 1) (Fin.snoc k 2)
      (fun _ ↦ le_rfl) (admissible_tail_two_mem_cmzvRealConvRegion (admissible_snoc_two hk1).1
        (admissible_snoc_two hk1).2) (by simp)
    simp only [shiftedContMZVReal_ones, Fin.snoc_last, Fin.snoc_castSucc, Nat.cast_ofNat,
      Nat.cast_one, Nat.reduceSub, pow_one, show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, one_mul]
      at ha_int ha_eq hb_int hb_eq
    have hk_eq := (shiftedContMZVReal_eq_partialSumDomain (fun _ ↦ 1) k (fun _ ↦ le_rfl)
      (admissible_tail_two_mem_cmzvRealConvRegion h1 h2)).2
    simp only [shiftedContMZVReal_ones, Nat.cast_one] at hk_eq
    rw [hk_eq, ha_eq, hb_eq, ← integral_add ha_int hb_int]
    refine setIntegral_congr_fun (measurableSet_partialSumDomain _) fun y hy ↦ ?_
    have hA_pos : 0 < y (Fin.last r') :=
      partialSumDomain_pos (fun _ ↦ zero_lt_one) (by simpa using hy) (Fin.last r')
    have hk_last : 2 ≤ k (Fin.last r') := h2 (Fin.last r') (by simp)
    have hk'_upd : k' = Function.update k (Fin.last r') (k (Fin.last r') - 1) := by
      ext i; by_cases hi : i = Fin.last r'
      · subst hi; simp [k']
      · simp [k', hi, show i.1 ≠ r' from fun h ↦ hi (Fin.ext h)]
    rw [sepIntegrand_erase k (Fin.last r'), hk'_upd, sepIntegrand_update,
      show y (Fin.last r') ^ k (Fin.last r') =
        y (Fin.last r') ^ (k (Fin.last r') - 1) * y (Fin.last r') by
        conv_lhs => rw [show k (Fin.last r') = (k (Fin.last r') - 1) + 1 by omega, pow_succ],
      mul_inv]
    field_simp [hA_pos.ne', (by linarith : y (Fin.last r') + 1 ≠ 0),
      (pow_pos hA_pos (k (Fin.last r') - 1)).ne']

/-- One-step monotonicity: $\mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} \subseteq
\mathfrak{D}_{r + 1} \mathcal{Z}^{\mathcal{C}}$ for $r \ge 1$ (Theorem `\label{dep}` (i)). -/
theorem depthSpace_le_succ {r : ℕ} (hr : 1 ≤ r) : depthSpace r ≤ depthSpace (r + 1) := by
  rw [depthSpace_def, Submodule.span_le]; rintro v ⟨k, h1, h2, rfl⟩
  rw [SetLike.mem_coe, contMZVReal_depth_step hr h1 h2]
  have hk'1 : ∀ i : Fin r, 1 ≤ (if i.1 + 1 = r then k i - 1 else k i) := fun i ↦ by
    by_cases hi : i.1 + 1 = r
    · simp only [hi, ↓reduceIte]; have := h2 i hi; omega
    · simp only [hi, ↓reduceIte]; exact h1 i (by omega)
  have hk1 : ∀ i : Fin r, 1 ≤ k i := fun i ↦ by
    by_cases hi : i.1 + 1 = r
    · have := h2 i hi; omega
    · exact h1 i (by omega)
  exact add_mem
    (contMZVReal_mem_depthSpace (admissible_snoc_two hk'1).1 (admissible_snoc_two hk'1).2)
    (contMZVReal_mem_depthSpace (admissible_snoc_two hk1).1 (admissible_snoc_two hk1).2)

/-- General monotonicity: $\mathfrak{D}_{r_1} \mathcal{Z}^{\mathcal{C}} \subseteq
\mathfrak{D}_{r_2} \mathcal{Z}^{\mathcal{C}}$ for $1 \le r_1 \le r_2$
(Theorem `\label{dep}` (i)). -/
theorem depthSpace_mono {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    depthSpace r₁ ≤ depthSpace r₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (depthSpace_le_succ (hr₁.trans hm))

end DepthMonotonicity

/-! ### 3. Spanning by Shifted Unit-Two Values (Theorem `\label{dep}` (ii)) -/

section SpanningReduction

private lemma shiftedUnitTwoGenSpace_le_succ {r : ℕ} (hr : 1 ≤ r) :
    shiftedUnitTwoGenSpace r ≤ shiftedUnitTwoGenSpace (r + 1) := by
  rw [shiftedUnitTwoGenSpace_def, Submodule.span_le]
  rintro v ⟨s, m, _, hm, hsum, rfl⟩; rw [SetLike.mem_coe]
  match s with
  | 0 => omega
  | 1 =>
    have hm0 : m 0 = r := by simpa using hsum
    let m' : Fin 1 → ℕ := fun _ ↦ r + 1
    have hrel : shiftedUnitTwoMZV m = ((((r + 1 : ℕ) : ℚ) / (r : ℚ)) : ℚ) •
        shiftedUnitTwoMZV m' := by
      rw [Rat.smul_def, shiftedUnitTwoMZV_def, shiftedUnitTwoMZV_def,
        shiftedContMZVReal_singleton (hm 0) (by simp),
        shiftedContMZVReal_singleton (by dsimp [m']; omega) (by simp)]
      simp only [unitTwoIndex_apply, Fin.val_zero, zero_add, ite_true, Nat.cast_ofNat,
        Nat.reduceSub, pow_one, hm0, m']
      push_cast; field_simp [(by exact_mod_cast (by omega : r ≠ 0) : (r : ℝ) ≠ 0),
        (by exact_mod_cast (by omega : r + 1 ≠ 0) : ((r + 1 : ℕ) : ℝ) ≠ 0)]
    rw [hrel]
    exact Submodule.smul_mem _ _ (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace le_rfl
      (fun _ ↦ by dsimp [m']; omega) (by simp [m']))
  | s' + 2 =>
    let c : ℕ := m (Fin.last (s' + 1)); have hc : 1 ≤ c := hm (Fin.last (s' + 1))
    let m₁ : Fin (s' + 2) → ℕ := Function.update m (Fin.last (s' + 1)) (c + 1)
    let m₂ : Fin (s' + 2) → ℕ := Fin.snoc (Function.update (fun i : Fin (s' + 1) ↦ m i.castSucc)
      (Fin.last s') (m (Fin.last s').castSucc + c)) 1
    have hm₁_pos : ∀ i, 1 ≤ m₁ i := fun i ↦ by
      by_cases hi : i = Fin.last (s' + 1)
      · subst hi; simp [m₁]
      · simp [m₁, hi, hm i]
    have hm₁_sum : ∑ i, m₁ i = r + 1 := by
      have := sum_update_nat m (Fin.last (s' + 1)) (c + 1); dsimp [m₁, c] at this ⊢; omega
    have hm₂_pos : ∀ i, 1 ≤ m₂ i := fun i ↦ by
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · simp only [m₂, Fin.snoc_castSucc]; by_cases hj : j = Fin.last s'
        · subst hj; simp; have := hm (Fin.last s').castSucc; omega
        · simp [hj, hm j.castSucc]
      · simp only [m₂, Fin.snoc_last]; exact le_rfl
    have hm₂_sum : ∑ i, m₂ i = r + 1 := by
      have h1 := sum_update_nat (fun i : Fin (s' + 1) ↦ m i.castSucc) (Fin.last s')
        (m (Fin.last s').castSucc + c)
      rw [Fin.sum_univ_castSucc] at hsum ⊢; simp only [m₂, Fin.snoc_castSucc, Fin.snoc_last]; omega
    let m' : Fin (s' + 1) → ℝ := fun i ↦ (m i.castSucc : ℝ)
    let k' : Fin (s' + 1) → ℕ := fun i ↦ unitTwoIndex (s' + 2) i.castSucc
    obtain ⟨_, heval0⟩ := partialSumDomain_peel_last m (unitTwoIndex (s' + 2)) hm
      (unitTwoIndex_admissible _) (by simp)
    obtain ⟨h1_int, heval1⟩ := partialSumDomain_peel_last m₁ (unitTwoIndex (s' + 2)) hm₁_pos
      (unitTwoIndex_admissible _) (by simp)
    obtain ⟨h2_int', heval2'⟩ := partialSumDomain_peel_last m₂ (unitTwoIndex (s' + 2)) hm₂_pos
      (unitTwoIndex_admissible _) (by simp)
    have hm1_c : (fun i : Fin (s' + 1) ↦ (m₁ i.castSucc : ℝ)) = m' :=
      funext fun i ↦ by simp [m₁, m', Fin.castSucc_ne_last]
    have h2_val : unitTwoIndex (s' + 2) (Fin.last (s' + 1)) = 2 := by simp
    simp only [h2_val, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, one_mul, hm1_c, m₁, Function.update_self,
      Nat.cast_add, Nat.cast_one] at heval0 h1_int heval1 h2_int' heval2'
    have h2_int := integrableOn_partialSumDomain_add_single m' (fun i ↦ (m₂ i.castSucc : ℝ))
      (Fin.last s') (c : ℝ) (by simp [m₂, m', c]) (fun i hi ↦ by simp at hi; omega)
      (fun i hi _ ↦ by simp [m₂, m', hi]) h2_int'
    have hrel : shiftedUnitTwoMZV m = ((((c + 1 : ℕ) : ℚ) / (c : ℚ)) : ℚ) •
        shiftedUnitTwoMZV m₁ - ((c : ℚ)⁻¹) • shiftedUnitTwoMZV m₂ := by
      rw [Rat.smul_def, Rat.smul_def, shiftedUnitTwoMZV_def, shiftedUnitTwoMZV_def,
        shiftedUnitTwoMZV_def, heval0, heval1, heval2',
        ← setIntegral_partialSumDomain_add_single m' (fun i ↦ (m₂ i.castSucc : ℝ)) (Fin.last s')
          (c : ℝ) (by simp [m₂, m', c]) (fun i hi ↦ by simp at hi; omega)
          (fun i hi _ ↦ by simp [m₂, m', hi]),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (h1_int.const_mul _) (h2_int.const_mul _)]
      refine setIntegral_congr_fun (measurableSet_partialSumDomain m') fun y hy ↦ ?_
      have hA_pos : 0 < y (Fin.last s') := partialSumDomain_pos
        (fun i ↦ by have := hm i.castSucc; exact_mod_cast (by omega : 0 < m i.castSucc)) hy _
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hk'_upd : Function.update k' (Fin.last s') 1 = k' := by
        ext i; by_cases hi : i = Fin.last s'
        · subst hi; simp [k']
        · simp [hi]
      have hsep : ∀ δ : ℝ, sepIntegrand k' (y + Pi.single (Fin.last s') δ) =
          (y (Fin.last s') + δ)⁻¹ *
            ∏ j ∈ Finset.univ.erase (Fin.last s'), ((y j) ^ k' j)⁻¹ := fun δ ↦ by
        have := sepIntegrand_update_add_single k' (Fin.last s') 1 y δ
        rwa [hk'_upd, pow_one] at this
      have hsep0 : sepIntegrand k' y =
          (y (Fin.last s'))⁻¹ * ∏ j ∈ Finset.univ.erase (Fin.last s'), ((y j) ^ k' j)⁻¹ := by
        simpa using hsep 0
      change sepIntegrand k' y * (y (Fin.last s') + (c : ℝ))⁻¹ = _
      rw [hsep0, hsep (c : ℝ)]
      simp only [Pi.add_apply, Pi.single_eq_same, m₂, Fin.snoc_last, Nat.cast_one]
      push_cast; field_simp [hc_pos.ne', hA_pos.ne',
        (by linarith : y (Fin.last s') + (c : ℝ) ≠ 0),
        (by linarith : y (Fin.last s') + ((c : ℝ) + 1) ≠ 0)]; ring
    rw [hrel]
    exact sub_mem
      (Submodule.smul_mem _ _ (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace (by omega)
        hm₁_pos hm₁_sum))
      (Submodule.smul_mem _ _ (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace (by omega)
        hm₂_pos hm₂_sum))

private lemma shiftedUnitTwoGenSpace_mono {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    shiftedUnitTwoGenSpace r₁ ≤ shiftedUnitTwoGenSpace r₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (shiftedUnitTwoGenSpace_le_succ (hr₁.trans hm))

private lemma sepIntegrand_single_pole_mem {n r : ℕ} {m_dom m_s k_base : Fin n → ℕ}
    (idx : Fin n) (d : ℕ) (δ : ℝ) (hm_s : ∀ i, 1 ≤ m_s i)
    (h1 : ∀ i, i.1 + 1 < n → 1 ≤ Function.update k_base idx d i)
    (h2 : ∀ i, i.1 + 1 = n → 2 ≤ Function.update k_base idx d i)
    (h_idx : (m_s idx : ℝ) = (m_dom idx : ℝ) + δ)
    (h_next : ∀ i : Fin n, i.1 = idx.1 + 1 → (m_s i : ℝ) = (m_dom i : ℝ) - δ)
    (h_other : ∀ i : Fin n, i ≠ idx → i.1 ≠ idx.1 + 1 → (m_s i : ℝ) = (m_dom i : ℝ))
    (hmem : shiftedContMZVReal m_s (Function.update k_base idx d) ∈ shiftedUnitTwoGenSpace r) :
    IntegrableOn (fun y : Fin n → ℝ ↦ ((y idx + δ) ^ d)⁻¹ *
        ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k_base t)⁻¹)
      (partialSumDomain (fun i ↦ (m_dom i : ℝ))) ∧
    (∫ y in partialSumDomain (fun i ↦ (m_dom i : ℝ)),
      ((y idx + δ) ^ d)⁻¹ * ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k_base t)⁻¹) ∈
      shiftedUnitTwoGenSpace r := by
  obtain ⟨hint, heq⟩ := shiftedContMZVReal_eq_partialSumDomain m_s
    (Function.update k_base idx d) hm_s (admissible_tail_two_mem_cmzvRealConvRegion h1 h2)
  have hsh := integrableOn_partialSumDomain_add_single (fun i ↦ (m_dom i : ℝ))
    (fun i ↦ (m_s i : ℝ)) idx δ h_idx h_next h_other hint
  have hpt : Set.EqOn (fun y : Fin n → ℝ ↦ ((y idx + δ) ^ d)⁻¹ *
        ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k_base t)⁻¹)
      (fun y ↦ sepIntegrand (Function.update k_base idx d) (y + Pi.single idx δ))
      (partialSumDomain (fun i ↦ (m_dom i : ℝ))) := fun y _ ↦
    (sepIntegrand_update_add_single k_base idx d y δ).symm
  refine ⟨hsh.congr_fun hpt.symm (measurableSet_partialSumDomain _), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_partialSumDomain _) hpt,
    setIntegral_partialSumDomain_add_single _ _ idx δ h_idx h_next h_other, ← heq]
  exact hmem

private lemma two_pole_induction {n : ℕ} {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (idx : Fin n) {c : ℕ} (hc : 1 ≤ c) {δ_a δ_b : ℝ} (hdiff : δ_b - δ_a = (c : ℝ))
    (g : (Fin n → ℝ) → ℝ) (hpos : ∀ y ∈ D, 0 < y idx + δ_a) (M : Submodule ℚ ℝ)
    (inv : ℕ → ℕ → Prop)
    (hstep : ∀ p q, inv p q →
      (IntegrableOn (fun y ↦ (((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ q))⁻¹ * g y) D ∧
        (∫ y in D, (((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ q))⁻¹ * g y) ∈ M) ∨
      (1 ≤ p ∧ 1 ≤ q ∧ inv p (q - 1) ∧ inv (p - 1) q)) :
    ∀ (N p q : ℕ), p + q = N → inv p q →
      IntegrableOn (fun y ↦ (((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ q))⁻¹ * g y) D ∧
      (∫ y in D, (((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ q))⁻¹ * g y) ∈ M := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p q hN hinv
    rcases hstep p q hinv with hbase | ⟨hp1, hq1, hinv1, hinv2⟩
    · exact hbase
    · obtain ⟨h1_int, h1_mem⟩ := ih (p + (q - 1)) (by omega) p (q - 1) rfl hinv1
      obtain ⟨h2_int, h2_mem⟩ := ih ((p - 1) + q) (by omega) (p - 1) q rfl hinv2
      have hpt : Set.EqOn
          (fun y ↦ (((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ q))⁻¹ * g y)
          (fun y ↦ (c : ℝ)⁻¹ *
            ((((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ (q - 1)))⁻¹ * g y -
              (((y idx + δ_a) ^ (p - 1)) * ((y idx + δ_b) ^ q))⁻¹ * g y)) D := fun y hy ↦ by
        have hUa : 0 < y idx + δ_a := hpos y hy
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
        have hUb : y idx + δ_b = (y idx + δ_a) + (c : ℝ) := by linarith
        have hp_eq : (y idx + δ_a) ^ p = (y idx + δ_a) ^ (p - 1) * (y idx + δ_a) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        have hq_eq : (y idx + δ_b) ^ q = (y idx + δ_b) ^ (q - 1) * (y idx + δ_b) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
        dsimp only; rw [hp_eq, hq_eq, hUb]
        field_simp [hc_pos.ne', hUa.ne', (by linarith : y idx + δ_a + (c : ℝ) ≠ 0),
          (pow_pos hUa (p - 1)).ne',
          (pow_pos (by linarith : 0 < y idx + δ_a + (c : ℝ)) (q - 1)).ne']; ring
      refine ⟨IntegrableOn.congr_fun ((h1_int.sub h2_int).const_mul _) hpt.symm hD, ?_⟩
      rw [setIntegral_congr_fun hD hpt, integral_const_mul, integral_sub h1_int h2_int,
        show (c : ℝ)⁻¹ = (((c : ℚ)⁻¹ : ℚ) : ℝ) by push_cast; rfl, ← Rat.smul_def]
      exact Submodule.smul_mem _ _ (sub_mem h1_mem h2_mem)

private lemma sepIntegrand_tail_two_pole {s' r : ℕ} {m k : Fin (s' + 2) → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hsum : ∑ i, m i = r)
    (h1 : ∀ i, i.1 + 1 < s' + 2 → 1 ≤ k i)
    (ih_depth : ∀ (r' : ℕ) (m' k' : Fin (s' + 1) → ℕ), (∀ i, 1 ≤ m' i) → ∑ i, m' i = r' →
      (∀ i, i.1 + 1 < s' + 1 → 1 ≤ k' i) → (∀ i, i.1 + 1 = s' + 1 → 2 ≤ k' i) →
      shiftedContMZVReal m' k' ∈ shiftedUnitTwoGenSpace r')
    (hmain : shiftedContMZVReal m
      (Fin.snoc (Function.update (fun i : Fin (s' + 1) ↦ k i.castSucc) (Fin.last s') 1) 2) ∈
      shiftedUnitTwoGenSpace r)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∫ y in partialSumDomain (fun i : Fin (s' + 1) ↦ (m i.castSucc : ℝ)),
      (((y (Fin.last s')) ^ p) * ((y (Fin.last s') + (m (Fin.last (s' + 1)) : ℝ)) ^ q))⁻¹ *
        ∏ t ∈ Finset.univ.erase (Fin.last s'), ((y t) ^ k t.castSucc)⁻¹) ∈
      shiftedUnitTwoGenSpace r := by
  let m_pref : Fin (s' + 1) → ℕ := fun i ↦ m i.castSucc
  let k_pref : Fin (s' + 1) → ℕ := fun i ↦ k i.castSucc
  let c : ℕ := m (Fin.last (s' + 1)); have hc : 1 ≤ c := hm (Fin.last (s' + 1))
  let m_shift : Fin (s' + 1) → ℕ := Function.update m_pref (Fin.last s') (m_pref (Fin.last s') + c)
  have hm_shift_pos : ∀ i, 1 ≤ m_shift i := fun i ↦ by
    by_cases hi : i = Fin.last s'
    · subst hi; simp [m_shift]; have := hm (Fin.last s').castSucc; omega
    · simp [m_shift, hi, m_pref, hm i.castSucc]
  have hm_shift_sum : ∑ i, m_shift i = r := by
    have := sum_update_nat m_pref (Fin.last s') (m_pref (Fin.last s') + c)
    rw [Fin.sum_univ_castSucc] at hsum; dsimp [m_shift, m_pref, c] at this ⊢; omega
  have hka_adm : ∀ n : ℕ, 2 ≤ n →
      (∀ i : Fin (s' + 1), i.1 + 1 < s' + 1 → 1 ≤ Function.update k_pref (Fin.last s') n i) ∧
      (∀ i : Fin (s' + 1), i.1 + 1 = s' + 1 → 2 ≤ Function.update k_pref (Fin.last s') n i) :=
    fun n hn ↦ ⟨fun i hi ↦ by
        have hne : i ≠ Fin.last s' := fun h ↦ by subst h; simp at hi
        simp [hne, k_pref, h1 i.castSucc (by simp; omega)],
      fun i hi ↦ by have : i = Fin.last s' := Fin.ext (by simp; omega); subst this; simpa using hn⟩
  have hres := two_pole_induction (measurableSet_partialSumDomain (fun i ↦ (m_pref i : ℝ)))
    (Fin.last s') hc (by ring : (c : ℝ) - 0 = (c : ℝ))
    (fun y ↦ ∏ t ∈ Finset.univ.erase (Fin.last s'), ((y t) ^ k_pref t)⁻¹)
    (fun y hy ↦ by
      simpa using partialSumDomain_pos (fun i ↦ by
        have := hm i.castSucc; exact_mod_cast (by omega : 0 < m i.castSucc)) hy (Fin.last s'))
    (shiftedUnitTwoGenSpace r)
    (fun p q ↦ (p = 0 ∧ 2 ≤ q) ∨ (2 ≤ p ∧ q = 0) ∨ (1 ≤ p ∧ 1 ≤ q)) (fun p q hinv ↦ by
      by_cases hp0 : p = 0
      · subst hp0; have hq2 : 2 ≤ q := by omega
        left; simpa only [pow_zero, one_mul] using sepIntegrand_single_pole_mem
          (m_dom := m_pref) (m_s := m_shift) (k_base := k_pref) (Fin.last s') q (c : ℝ)
          hm_shift_pos (hka_adm q hq2).1 (hka_adm q hq2).2 (by simp [m_shift, m_pref])
          (fun i hi ↦ by simp at hi; omega) (fun i hi _ ↦ by simp [m_shift, hi])
          (ih_depth r m_shift _ hm_shift_pos hm_shift_sum (hka_adm q hq2).1 (hka_adm q hq2).2)
      · by_cases hq0 : q = 0
        · subst hq0; have hp2 : 2 ≤ p := by omega
          let r' : ℕ := ∑ i, m_pref i
          have hr'_pos : 1 ≤ r' := (hm (0 : Fin (s' + 1)).castSucc).trans
            (Finset.single_le_sum (f := m_pref) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
          have hr'_le : r' ≤ r := by
            have : r = r' + c := by rw [← hsum, Fin.sum_univ_castSucc]
            omega
          left; simpa only [pow_zero, mul_one] using sepIntegrand_single_pole_mem
            (m_dom := m_pref) (m_s := m_pref) (k_base := k_pref) (Fin.last s') p 0
            (fun t ↦ hm t.castSucc) (hka_adm p hp2).1 (hka_adm p hp2).2 (by simp)
            (fun _ _ ↦ by simp) (fun _ _ _ ↦ rfl)
            (shiftedUnitTwoGenSpace_mono hr'_pos hr'_le (ih_depth r' m_pref _
              (fun t ↦ hm t.castSucc) rfl (hka_adm p hp2).1 (hka_adm p hp2).2))
        · by_cases h11 : p = 1 ∧ q = 1
          · obtain ⟨rfl, rfl⟩ := h11; left
            have hk_upd_1 : ∀ i : Fin (s' + 1), 1 ≤ Function.update k_pref (Fin.last s') 1 i :=
              fun i ↦ by
                by_cases hi : i = Fin.last s'
                · subst hi; simp
                · simp [hi, k_pref, h1 i.castSucc (by simp; omega)]
            obtain ⟨hint, heq⟩ := partialSumDomain_peel_last m
              (Fin.snoc (Function.update k_pref (Fin.last s') 1) 2) hm
              (admissible_tail_two_mem_cmzvRealConvRegion (admissible_snoc_two hk_upd_1).1
                (admissible_snoc_two hk_upd_1).2) (by simp)
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Nat.cast_ofNat, Nat.reduceSub, pow_one,
              show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, one_mul] at hint heq
            have hpt : Set.EqOn (fun y : Fin (s' + 1) → ℝ ↦
                  (((y (Fin.last s') + 0) ^ 1) * ((y (Fin.last s') + (c : ℝ)) ^ 1))⁻¹ *
                    ∏ t ∈ Finset.univ.erase (Fin.last s'), ((y t) ^ k_pref t)⁻¹)
                (fun y ↦ sepIntegrand (Function.update k_pref (Fin.last s') 1) y *
                  (y (Fin.last s') + (c : ℝ))⁻¹)
                (partialSumDomain (fun i ↦ (m_pref i : ℝ))) := fun y _ ↦ by
              simp only [sepIntegrand_update, add_zero, pow_one, mul_inv]; ring
            refine ⟨hint.congr_fun hpt.symm (measurableSet_partialSumDomain _), ?_⟩
            rw [setIntegral_congr_fun (measurableSet_partialSumDomain _) hpt, ← heq]; exact hmain
          · right; omega)
    (p + q) p q rfl (Or.inr (Or.inr ⟨hp, hq⟩))
  simpa only [add_zero] using hres.2

private lemma shiftAdj_two_pole {n r : ℕ} {m_dom k_base : Fin n → ℕ}
    (idx : Fin n) (hidx : idx.1 + 1 < n) (p q c : ℕ) {δ_a δ_b : ℝ}
    (hc : 1 ≤ c) (hdiff : δ_b - δ_a = (c : ℝ)) (hpq : 1 ≤ p + q)
    (hm_dom : ∀ i, 1 ≤ m_dom i) (hsum_dom : ∑ i, m_dom i = r)
    (hk1 : ∀ i, i.1 + 1 < n → 1 ≤ k_base i) (hk2 : ∀ i, i.1 + 1 = n → 2 ≤ k_base i)
    (v₁ v₂ : ℕ) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (hv_sum : v₁ + v₂ = m_dom idx + m_dom ⟨idx.1 + 1, hidx⟩)
    (hshift : (δ_a = 0 ∧ (v₁ : ℝ) = (m_dom idx : ℝ) + δ_b ∧
        (v₂ : ℝ) = (m_dom ⟨idx.1 + 1, hidx⟩ : ℝ) - δ_b) ∨
      (δ_b = 0 ∧ (v₁ : ℝ) = (m_dom idx : ℝ) + δ_a ∧
        (v₂ : ℝ) = (m_dom ⟨idx.1 + 1, hidx⟩ : ℝ) - δ_a))
    (ih_d : ∀ (m' k' : Fin n → ℕ), (∀ i, 1 ≤ m' i) → ∑ i, m' i = r →
      (∀ i, i.1 + 1 < n → 1 ≤ k' i) → (∀ i, i.1 + 1 = n → 2 ≤ k' i) →
      shiftedContMZVReal m' k' ∈ shiftedUnitTwoGenSpace r) :
    IntegrableOn (fun y : Fin n → ℝ ↦ (((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ q))⁻¹ *
        ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k_base t)⁻¹)
      (partialSumDomain (fun i ↦ (m_dom i : ℝ))) ∧
    (∫ y in partialSumDomain (fun i ↦ (m_dom i : ℝ)),
      (((y idx + δ_a) ^ p) * ((y idx + δ_b) ^ q))⁻¹ *
        ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k_base t)⁻¹) ∈ shiftedUnitTwoGenSpace r := by
  let jn : Fin n := ⟨idx.1 + 1, hidx⟩
  have hne : jn ≠ idx := fun e ↦ by have := congrArg Fin.val e; dsimp [jn] at this; omega
  let m_s : Fin n → ℕ := Function.update (Function.update m_dom idx v₁) jn v₂
  have hm_s_pos : ∀ i, 1 ≤ m_s i := fun i ↦ by
    by_cases h1i : i = jn
    · subst h1i; simp [m_s, hv₂]
    · by_cases h2i : i = idx
      · subst h2i; simp [m_s, h1i, hv₁]
      · simp [m_s, h1i, h2i, hm_dom i]
  have hm_s_sum : ∑ i, m_s i = r := by
    have hs1 := sum_update_nat m_dom idx v₁
    have hs2 := sum_update_nat (Function.update m_dom idx v₁) jn v₂
    rw [Function.update_of_ne hne] at hs2; dsimp [m_s, jn] at hs2 ⊢; omega
  have h_other : ∀ i : Fin n, i ≠ idx → i.1 ≠ idx.1 + 1 → (m_s i : ℝ) = (m_dom i : ℝ) :=
    fun i h1i h2i ↦ by
      have : i ≠ jn := fun e ↦ h2i (by subst e; rfl)
      simp [m_s, h1i, this]
  have hk_upd : ∀ d : ℕ, 1 ≤ d →
      (∀ i, i.1 + 1 < n → 1 ≤ Function.update k_base idx d i) ∧
      (∀ i, i.1 + 1 = n → 2 ≤ Function.update k_base idx d i) := fun d hd ↦
    ⟨fun i hi ↦ by
      by_cases h : i = idx
      · subst h; simpa using hd
      · simp [h, hk1 i hi],
     fun i hi ↦ by
      have hne' : i ≠ idx := fun h ↦ by subst h; omega
      simp [hne', hk2 i hi]⟩
  have hdom_mem : ∀ d : ℕ, 1 ≤ d → _ := fun d hd ↦
    sepIntegrand_single_pole_mem (m_dom := m_dom) (m_s := m_dom) (k_base := k_base) idx d 0
      hm_dom (hk_upd d hd).1 (hk_upd d hd).2 (by simp) (fun _ _ ↦ by simp) (fun _ _ _ ↦ rfl)
      (ih_d m_dom _ hm_dom hsum_dom (hk_upd d hd).1 (hk_upd d hd).2)
  have hshift_mem : ∀ (δ : ℝ), (v₁ : ℝ) = (m_dom idx : ℝ) + δ → (v₂ : ℝ) = (m_dom jn : ℝ) - δ →
      ∀ d : ℕ, 1 ≤ d → _ := fun δ hv1 hv2 d hd ↦
    sepIntegrand_single_pole_mem (m_dom := m_dom) (m_s := m_s) (k_base := k_base) idx d δ
      hm_s_pos (hk_upd d hd).1 (hk_upd d hd).2 (by simp [m_s, hne.symm, hv1])
      (fun i hi ↦ by have : i = jn := Fin.ext hi; subst this; simp [m_s, hv2]) h_other
      (ih_d m_s _ hm_s_pos hm_s_sum (hk_upd d hd).1 (hk_upd d hd).2)
  have hpos : ∀ y ∈ partialSumDomain (fun i ↦ (m_dom i : ℝ)), 0 < y idx + δ_a := fun y hy ↦ by
    rcases hshift with ⟨rfl, _, _⟩ | ⟨_, hv1, hv2⟩
    · simpa using partialSumDomain_pos (fun i ↦ by
        have := hm_dom i; exact_mod_cast (by omega : 0 < m_dom i)) hy idx
    · have hya : y + Pi.single idx δ_a ∈ partialSumDomain (fun i ↦ (m_s i : ℝ)) := by
        rwa [← preimage_partialSumDomain_add_single (fun i ↦ (m_dom i : ℝ))
          (fun i ↦ (m_s i : ℝ)) idx δ_a (by simp [m_s, hne.symm, hv1])
          (fun i hi ↦ by have : i = jn := Fin.ext hi; subst this; simp [m_s, hv2, jn])
          h_other] at hy
      simpa using partialSumDomain_pos (fun i ↦ by
        have := hm_s_pos i; exact_mod_cast (by omega : 0 < m_s i)) hya idx
  exact two_pole_induction (measurableSet_partialSumDomain (fun i ↦ (m_dom i : ℝ))) idx hc hdiff
    (fun y ↦ ∏ t ∈ Finset.univ.erase idx, ((y t) ^ k_base t)⁻¹) hpos
    (shiftedUnitTwoGenSpace r) (fun a b ↦ 1 ≤ a + b) (fun a b hab ↦ by
      by_cases ha0 : a = 0
      · subst ha0; left; rcases hshift with ⟨_, hv1, hv2⟩ | ⟨rfl, _, _⟩
        · simpa only [pow_zero, one_mul] using hshift_mem δ_b hv1 hv2 b (by omega)
        · simpa only [pow_zero, one_mul] using hdom_mem b (by omega)
      · by_cases hb0 : b = 0
        · subst hb0; left; rcases hshift with ⟨rfl, _, _⟩ | ⟨_, hv1, hv2⟩
          · simpa only [pow_zero, mul_one] using hdom_mem a (by omega)
          · simpa only [pow_zero, mul_one] using hshift_mem δ_a hv1 hv2 a (by omega)
        · right; omega)
    (p + q) p q rfl hpq

private lemma shiftedContMZVReal_reduce_inner {s' r : ℕ} {m k : Fin (s' + 3) → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hsum : ∑ i, m i = r)
    (h1 : ∀ i, i.1 + 1 < s' + 3 → 1 ≤ k i) (h2 : ∀ i, i.1 + 1 = s' + 3 → 2 ≤ k i)
    (j : Fin (s' + 1)) (hkj : 2 ≤ k j.castSucc.castSucc)
    (ih_depth : ∀ (m' k' : Fin (s' + 2) → ℕ), (∀ i, 1 ≤ m' i) → ∑ i, m' i = r →
      (∀ i, i.1 + 1 < s' + 2 → 1 ≤ k' i) → (∀ i, i.1 + 1 = s' + 2 → 2 ≤ k' i) →
      shiftedContMZVReal m' k' ∈ shiftedUnitTwoGenSpace r) :
    shiftedContMZVReal m k ∈ shiftedUnitTwoGenSpace r := by
  let j₀ : Fin (s' + 3) := j.castSucc.castSucc; let j₁ : Fin (s' + 2) := j.castSucc
  let a : ℕ := m j₀; let b : ℕ := m j₁.succ
  have ha : 1 ≤ a := hm j₀; have hb : 1 ≤ b := hm j₁.succ
  have hj0_j1 : j₀.succAbove j₁ = j₁.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr le_rfl)
  let m_merged : Fin (s' + 2) → ℕ := Function.update (m ∘ j₀.succAbove) j₁ (a + b)
  let k_red : Fin (s' + 2) → ℕ := k ∘ j₀.succAbove
  have hm_m_pos : ∀ i, 1 ≤ m_merged i := fun i ↦ by
    by_cases hi : i = j₁
    · subst hi; simp [m_merged]; omega
    · simp [m_merged, hi, hm]
  have hm_m_sum : ∑ i, m_merged i = r := by
    have h1' := sum_update_nat (m ∘ j₀.succAbove) j₁ (a + b)
    rw [Fin.sum_univ_succAbove _ j₀] at hsum; dsimp [m_merged, a, b] at h1' ⊢
    rw [hj0_j1] at h1'; omega
  have hk_red_1 : ∀ i, i.1 + 1 < s' + 2 → 1 ≤ k_red i := fun i hi ↦ by
    refine h1 (j₀.succAbove i) ?_
    have : (j₀.succAbove i).1 ≤ i.1 + 1 := by
      by_cases h : i.castSucc < j₀
      · rw [Fin.succAbove_of_castSucc_lt _ _ h]; simp
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]; simp
    omega
  have hk_red_2 : ∀ i, i.1 + 1 = s' + 2 → 2 ≤ k_red i := fun i hi ↦ by
    have : i = Fin.last (s' + 1) := Fin.ext (by simp; omega); subst this
    have hs : j₀.succAbove (Fin.last (s' + 1)) = Fin.last (s' + 2) :=
      Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [j₀])
    exact h2 _ (by rw [hs]; simp)
  have hT1 : IntegrableOn (fun y : Fin (s' + 2) → ℝ ↦
        ((prevVal y j₁ + (a : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y)
        (partialSumDomain (fun i ↦ (m_merged i : ℝ))) ∧
      (∫ y in partialSumDomain (fun i ↦ (m_merged i : ℝ)),
        ((prevVal y j₁ + (a : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y) ∈
        shiftedUnitTwoGenSpace r := by
    by_cases hj0 : j.1 = 0
    · obtain ⟨hred_int, hred_eq⟩ := shiftedContMZVReal_eq_partialSumDomain m_merged k_red hm_m_pos
        (admissible_tail_two_mem_cmzvRealConvRegion hk_red_1 hk_red_2)
      have hpt : Set.EqOn (fun y ↦ ((prevVal y j₁ + (a : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y)
          (fun y ↦ ((a : ℝ) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y)
          (partialSumDomain (fun i ↦ (m_merged i : ℝ))) := fun y _ ↦ by simp [prevVal, j₁, hj0]
      refine ⟨IntegrableOn.congr_fun (hred_int.const_mul _) hpt.symm
        (measurableSet_partialSumDomain _), ?_⟩
      rw [setIntegral_congr_fun (measurableSet_partialSumDomain _) hpt, integral_const_mul,
        ← hred_eq, show ((a : ℝ) ^ (k j₀ - 1))⁻¹ = ((((a : ℚ) ^ (k j₀ - 1))⁻¹ : ℚ) : ℝ) by
          push_cast; rfl, ← Rat.smul_def]
      exact Submodule.smul_mem _ _ (ih_depth m_merged k_red hm_m_pos hm_m_sum hk_red_1 hk_red_2)
    · let j_prev : Fin (s' + 2) := ⟨j.1 - 1, by omega⟩
      have hnext_eq : (⟨j_prev.1 + 1, by dsimp [j_prev]; omega⟩ : Fin (s' + 2)) = j₁ :=
        Fin.ext (by dsimp [j_prev, j₁]; omega)
      have hpt : Set.EqOn
          (fun y : Fin (s' + 2) → ℝ ↦ ((prevVal y j₁ + (a : ℝ)) ^ (k j₀ - 1))⁻¹ *
            sepIntegrand k_red y)
          (fun y : Fin (s' + 2) → ℝ ↦
            (((y j_prev + 0) ^ k_red j_prev) * ((y j_prev + (a : ℝ)) ^ (k j₀ - 1)))⁻¹ *
              ∏ t ∈ Finset.univ.erase j_prev, ((y t) ^ k_red t)⁻¹)
          (partialSumDomain (fun i ↦ (m_merged i : ℝ))) := fun y _ ↦ by
        have hpv : prevVal y j₁ = y j_prev := by
          simp only [prevVal, show 0 < j₁.1 by dsimp [j₁]; omega, ↓reduceDIte]; rfl
        dsimp only; rw [hpv, sepIntegrand_erase k_red j_prev, add_zero, mul_inv]; ring
      obtain ⟨h_int, h_mem⟩ := shiftAdj_two_pole (m_dom := m_merged) (k_base := k_red) j_prev
        (by dsimp [j_prev]; omega) (k_red j_prev) (k j₀ - 1) a ha (by ring : (a : ℝ) - 0 = (a : ℝ))
        (by have := hk_red_1 j_prev (by dsimp [j_prev]; omega); omega) hm_m_pos hm_m_sum hk_red_1
        hk_red_2 (m_merged j_prev + a) b (by omega) hb
        (by rw [hnext_eq]; simp [m_merged]; omega)
        (Or.inl ⟨rfl, by push_cast; rfl, by rw [hnext_eq]; simp [m_merged]⟩) ih_depth
      exact ⟨h_int.congr_fun hpt.symm (measurableSet_partialSumDomain _),
        by rw [setIntegral_congr_fun (measurableSet_partialSumDomain _) hpt]; exact h_mem⟩
  have hT2 : IntegrableOn (fun y : Fin (s' + 2) → ℝ ↦
        ((y j₁ - (b : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y)
        (partialSumDomain (fun i ↦ (m_merged i : ℝ))) ∧
      (∫ y in partialSumDomain (fun i ↦ (m_merged i : ℝ)),
        ((y j₁ - (b : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y) ∈
        shiftedUnitTwoGenSpace r := by
    have hpt : Set.EqOn
        (fun y : Fin (s' + 2) → ℝ ↦ ((y j₁ - (b : ℝ)) ^ (k j₀ - 1))⁻¹ * sepIntegrand k_red y)
        (fun y : Fin (s' + 2) → ℝ ↦
          (((y j₁ + -(b : ℝ)) ^ (k j₀ - 1)) * ((y j₁ + 0) ^ k_red j₁))⁻¹ *
            ∏ t ∈ Finset.univ.erase j₁, ((y t) ^ k_red t)⁻¹)
        (partialSumDomain (fun i ↦ (m_merged i : ℝ))) := fun y _ ↦ by
      dsimp only; rw [sepIntegrand_erase k_red j₁, add_zero, ← sub_eq_add_neg, mul_inv]; ring
    obtain ⟨h_int, h_mem⟩ := shiftAdj_two_pole (m_dom := m_merged) (k_base := k_red) j₁
      (by dsimp [j₁]; omega) (k j₀ - 1) (k_red j₁) b hb (by ring : (0 : ℝ) - -(b : ℝ) = (b : ℝ))
      (by have := hk_red_1 j₁ (by dsimp [j₁]; omega); omega) hm_m_pos hm_m_sum hk_red_1 hk_red_2
      a (m_merged ⟨j₁.1 + 1, by dsimp [j₁]; omega⟩ + b) ha (by omega)
      (by simp [m_merged]; omega) (Or.inr ⟨rfl, by simp [m_merged], by push_cast; ring⟩) ih_depth
    exact ⟨h_int.congr_fun hpt.symm (measurableSet_partialSumDomain _),
      by rw [setIntegral_congr_fun (measurableSet_partialSumDomain _) hpt]; exact h_mem⟩
  have hcast : ((k j₀ : ℝ) - 1)⁻¹ = ((((k j₀ - 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by
    rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_sub (by dsimp [j₀]; omega), Nat.cast_one]
  rw [partialSumDomain_peel_inner m k j hm h1 h2 hkj, integral_sub hT1.1 hT2.1, hcast,
    ← Rat.smul_def]
  exact Submodule.smul_mem _ _ (sub_mem hT1.2 hT2.2)

/-- Every admissible shifted continuous multiple zeta value $\zeta^{\mathcal{C}}_m(k)$ with
$\sum m_i = r$ lies in `shiftedUnitTwoGenSpace r` (Theorem `\label{dep}` (ii)). -/
theorem shiftedContMZVReal_mem_shiftedUnitTwoGenSpace {s r : ℕ} {m k : Fin s → ℕ}
    (hs : 1 ≤ s) (hm : ∀ i, 1 ≤ m i) (hsum : ∑ i, m i = r)
    (h1 : ∀ i, i.1 + 1 < s → 1 ≤ k i) (h2 : ∀ i, i.1 + 1 = s → 2 ≤ k i) :
    shiftedContMZVReal m k ∈ shiftedUnitTwoGenSpace r := by
  induction s using Nat.strong_induction_on generalizing r with
  | ind s ih_s =>
    match s with
    | 0 => omega
    | 1 =>
      have hk0 : 2 ≤ k 0 := h2 0 rfl
      have hval : shiftedContMZVReal m k =
          (((k 0 - 1 : ℕ) : ℚ)⁻¹ * ((m 0 : ℚ) ^ (k 0 - 2))⁻¹) • shiftedUnitTwoMZV m := by
        rw [Rat.smul_def, shiftedContMZVReal_singleton (hm 0) hk0,
          shiftedUnitTwoMZV_def, shiftedContMZVReal_singleton (hm 0) (by simp)]
        have hm0_ne : (m 0 : ℝ) ≠ 0 := by exact_mod_cast (by have := hm 0; omega : m 0 ≠ 0)
        have hpow : (m 0 : ℝ) ^ (k 0 - 1) = (m 0 : ℝ) ^ (k 0 - 2) * (m 0 : ℝ) := by
          conv_lhs => rw [show k 0 - 1 = (k 0 - 2) + 1 by omega, pow_succ]
        have hcast : ((k 0 - 1 : ℕ) : ℝ) = (k 0 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hk0_ne : (k 0 : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk0
          linarith
        have h21 : unitTwoIndex 1 0 = 2 := rfl
        simp only [h21, Nat.cast_ofNat, Nat.reduceSub, pow_one, Rat.cast_mul, Rat.cast_inv,
          Rat.cast_natCast, Rat.cast_pow, hcast, hpow]
        norm_num; field_simp [hm0_ne, hk0_ne]
      rw [hval]
      exact Submodule.smul_mem _ _ (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace hs hm hsum)
    | s' + 2 =>
      let k' : Fin (s' + 2) → ℕ :=
        Fin.snoc (Function.update (fun i : Fin (s' + 1) ↦ k i.castSucc) (Fin.last s') 1) 2
      have hmain : shiftedContMZVReal m k' ∈ shiftedUnitTwoGenSpace r := by
        cases s' with
        | zero =>
          rw [show k' = unitTwoIndex 2 by ext i; fin_cases i <;> rfl]
          exact shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace hs hm hsum
        | succ s'' =>
          have hk_upd_1 : ∀ i : Fin (s'' + 2),
              1 ≤ Function.update (fun a : Fin (s'' + 2) ↦ k a.castSucc)
                (Fin.last (s'' + 1)) 1 i := fun i ↦ by
            by_cases hi : i = Fin.last (s'' + 1)
            · subst hi; simp
            · simp [hi, h1 i.castSucc (by simp)]
          by_cases hex : ∃ j : Fin (s'' + 1), 2 ≤ k' j.castSucc.castSucc
          · obtain ⟨j, hj⟩ := hex
            exact shiftedContMZVReal_reduce_inner hm hsum (admissible_snoc_two hk_upd_1).1
              (admissible_snoc_two hk_upd_1).2 j hj
              (fun m' k'' hm' hsum' h1' h2' ↦
                ih_s (s'' + 2) (by omega) (by omega) hm' hsum' h1' h2')
          · push Not at hex
            have hk_eq : k' = unitTwoIndex (s'' + 3) := by
              ext i; rw [unitTwoIndex_apply]
              by_cases hi1 : i.1 + 1 = s'' + 3
              · have : i = Fin.last (s'' + 2) := Fin.ext (by simp; omega); subst this
                simp only [hi1, ↓reduceIte]; exact Fin.snoc_last _ _
              · simp only [hi1, ↓reduceIte]
                by_cases hi2 : i.1 + 1 = s'' + 2
                · have : i = (Fin.last (s'' + 1)).castSucc := Fin.ext (by simp; omega); subst this
                  simp only [k', Fin.snoc_castSucc, Function.update_self]
                · have hlt : i.1 < s'' + 1 := by omega
                  have h2i := hex ⟨i.1, hlt⟩
                  rw [show (⟨i.1, hlt⟩ : Fin (s'' + 1)).castSucc.castSucc = i from Fin.ext rfl]
                    at h2i
                  have h1i := (admissible_snoc_two hk_upd_1).1 i (by omega)
                  change 1 ≤ k' i at h1i; omega
            rw [hk_eq]
            exact shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace hs hm hsum
      have hlast : 2 ≤ k (Fin.last (s' + 1)) := h2 (Fin.last (s' + 1)) (by simp)
      have hprev : 1 ≤ k (Fin.last s').castSucc := h1 (Fin.last s').castSucc (by simp)
      obtain ⟨_, heval⟩ := partialSumDomain_peel_last m k hm
        (admissible_tail_two_mem_cmzvRealConvRegion h1 h2) hlast
      have htp := sepIntegrand_tail_two_pole hm hsum h1
        (fun r' m' k'' hm' hsum' h1' h2' ↦ ih_s (s' + 1) (by omega) (by omega) hm' hsum' h1' h2')
        hmain hprev (by omega : 1 ≤ k (Fin.last (s' + 1)) - 1)
      have hcast : ((k (Fin.last (s' + 1)) : ℝ) - 1)⁻¹ =
          ((((k (Fin.last (s' + 1)) - 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by
        rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one]
      rw [heval, hcast, ← Rat.smul_def]
      refine Submodule.smul_mem _ _ ?_
      convert htp using 1
      refine setIntegral_congr_fun (measurableSet_partialSumDomain _) fun y _ ↦ ?_
      rw [sepIntegrand_erase (fun j : Fin (s' + 1) ↦ k j.castSucc) (Fin.last s'), mul_inv]; ring

/-- Spanning theorem (Theorem `\label{dep}` (ii)):
$\mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} \subseteq \text{shiftedUnitTwoGenSpace } r$. -/
theorem depthSpace_le_shiftedUnitTwoGenSpace (r : ℕ) (hr : 1 ≤ r) :
    depthSpace r ≤ shiftedUnitTwoGenSpace r := by
  rw [depthSpace_def, Submodule.span_le]; rintro v ⟨k, h1, h2, rfl⟩
  rw [SetLike.mem_coe, ← shiftedContMZVReal_ones]
  exact shiftedContMZVReal_mem_shiftedUnitTwoGenSpace hr (fun _ ↦ le_rfl) (by simp) h1 h2

end SpanningReduction

/-! ### 4. Finite-Dimensionality and Dimension Bound (Theorem `\label{dep}` (iii)) -/

section DimensionBound

/-- Characterization of `shiftedUnitTwoGenSpace r` as the span over compositions of `r`. -/
lemma shiftedUnitTwoGenSpace_eq_span_composition {r : ℕ} (hr : 1 ≤ r) :
    shiftedUnitTwoGenSpace r =
      Submodule.span ℚ (Set.range fun c : Composition r ↦ shiftedUnitTwoMZV c.blocksFun) := by
  rw [shiftedUnitTwoGenSpace_def]; congr 1; ext v; constructor
  · rintro ⟨s, m, _, hm, hsum, rfl⟩
    let c : Composition r :=
      { blocks := List.ofFn m
        blocks_pos := fun {i} hi ↦ by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi; exact Nat.succ_le_iff.mp (hm j)
        blocks_sum := by rw [List.sum_ofFn]; exact hsum }
    refine ⟨c, shiftedUnitTwoMZV_congr_len (List.length_ofFn (f := m)) fun i ↦ ?_⟩
    change (List.ofFn m)[i.1]'(by simpa [c] using i.2) = m (Fin.cast _ i)
    rw [List.getElem_ofFn]; rfl
  · rintro ⟨c, rfl⟩
    exact ⟨c.length, c.blocksFun, c.length_pos_of_pos (Nat.succ_le_iff.mp hr),
      fun i ↦ c.one_le_blocksFun i, c.sum_blocksFun, rfl⟩

/-- Finite-dimensionality of `shiftedUnitTwoGenSpace r` over `ℚ` for $r \ge 1$. -/
theorem finiteDimensional_shiftedUnitTwoGenSpace (r : ℕ) (hr : 1 ≤ r) :
    Module.Finite ℚ (shiftedUnitTwoGenSpace r) := by
  rw [shiftedUnitTwoGenSpace_eq_span_composition hr]
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)

/-- Finite-dimensionality of $\mathfrak{D}_r \mathcal{Z}^{\mathcal{C}}$ over `ℚ` for $r \ge 1$. -/
theorem finiteDimensional_depthSpace (r : ℕ) (hr : 1 ≤ r) :
    Module.Finite ℚ (depthSpace r) := by
  have : Module.Finite ℚ (shiftedUnitTwoGenSpace r) :=
    finiteDimensional_shiftedUnitTwoGenSpace r hr
  have hle := depthSpace_le_shiftedUnitTwoGenSpace r hr
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Exponential dimension bound (Theorem `\label{dep}` (iii)):
$\dim_{\mathbb{Q}} \mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} \le 2^{r - 1}$ for every $r \ge 1$. -/
theorem finrank_depthSpace_le {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℚ (depthSpace r) ≤ 2 ^ (r - 1) := by
  have : Module.Finite ℚ (shiftedUnitTwoGenSpace r) :=
    finiteDimensional_shiftedUnitTwoGenSpace r hr
  have hle : Module.finrank ℚ (depthSpace r) ≤ Module.finrank ℚ (shiftedUnitTwoGenSpace r) :=
    Submodule.finrank_mono (depthSpace_le_shiftedUnitTwoGenSpace r hr)
  have hspan : Module.finrank ℚ (shiftedUnitTwoGenSpace r) ≤ Fintype.card (Composition r) := by
    rw [shiftedUnitTwoGenSpace_eq_span_composition hr]
    let f : Composition r → ℝ := fun c ↦ shiftedUnitTwoMZV c.blocksFun
    have hcard : (Set.range f).ncard ≤ Fintype.card (Composition r) := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq (by simp)
    exact (finrank_span_le_ncard (Set.range f) (Set.finite_range f)).trans hcard
  exact hle.trans (hspan.trans_eq (composition_card r))

end DimensionBound

end Papers.arxiv_2111_15062
