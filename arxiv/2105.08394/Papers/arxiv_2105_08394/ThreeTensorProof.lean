module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "The slice rank of a direct
   sum", arXiv:2105.08394 (v2), https://arxiv.org/abs/2105.08394. Original paper copyright (c)
   2021 W. T. Gowers, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08394.Defs
public import Papers.arxiv_2105_08394.ThreeTensorLinAlg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Alternative Proof of the Direct-Sum Slice-Rank Theorem for 3-Tensors

Section 3 (second half) of W. T. Gowers, *The slice rank of a direct sum* (`arXiv:2105.08394v2`),
proving $\sigma(T_1 \oplus T_2) = \sigma(T_1) + \sigma(T_2)$ for 3-tensors by direct induction.

## Main declarations
* `IsThreeTensorBlockDiag`, `NonzeroBlockIdx`, `sliceDual`, `sum_sliceDual_mul`, `pCoeff`,
  `qCoeff`, `gCoeff`, `hCoeff`, `uCoeff`, `vCoeff`.
* `blockRestrict2_b_eq_of_blockDiag`, `blockRestrict2_d_eq_of_blockDiag`,
  `blockRestrict2_f_eq_of_blockDiag`, `pCoeff_add_gCoeff_mem_span`, `qCoeff_add_uCoeff_mem_span`,
  `hCoeff_add_vCoeff_mem_span`, `blockRestrict3_mem_span_extremeCase`,
  `coordSliceRank_blockRestrict3_le_min_of_extremeCase`, `coordSliceRank_add_le_of_extremeCase`.
* `coordSliceRank_blockRestrict3_add_le_of_isThreeTensorDecomp`,
  `coordSliceRank_coordDirectSum_threeTensor_alt`.

## Source correspondence
* `main.tex`, Section 3, lines `399–489`.

## Formalization Notes
None.
-/

public section
open PiTensorProduct
namespace Papers.arxiv_2105_08394
universe u
section BlockDiag
/-- Predicate asserting that `T` vanishes on every off-diagonal block (`¬ (α = β ∧ β = γ)`). -/
def IsThreeTensorBlockDiag {R : Type*} [Zero R] {X Y Z : Fin 2 → Type*}
    (T : (Σ α : Fin 2, X α) → (Σ β : Fin 2, Y β) → (Σ γ : Fin 2, Z γ) → R) : Prop :=
  ∀ α β γ : Fin 2, ¬ (α = β ∧ β = γ) → blockRestrict3 α β γ T = 0
theorem isThreeTensorBlockDiag_def {R : Type*} [Zero R] {X Y Z : Fin 2 → Type*}
    (T : (Σ α : Fin 2, X α) → (Σ β : Fin 2, Y β) → (Σ γ : Fin 2, Z γ) → R) :
    IsThreeTensorBlockDiag T =
      (∀ α β γ : Fin 2, ¬ (α = β ∧ β = γ) → blockRestrict3 α β γ T = 0) := by rfl
@[simp, grind =] theorem isThreeTensorBlockDiag_iff {R : Type*} [Zero R] {X Y Z : Fin 2 → Type*}
    {T : (Σ α : Fin 2, X α) → (Σ β : Fin 2, Y β) → (Σ γ : Fin 2, Z γ) → R} :
    IsThreeTensorBlockDiag T ↔
      ∀ α β γ : Fin 2, ¬ (α = β ∧ β = γ) → blockRestrict3 α β γ T = 0 := by rfl
/-- Pointwise vanishing of a block-diagonal 3-tensor on off-diagonal blocks. -/
theorem IsThreeTensorBlockDiag.apply_eq_zero {R : Type*} [Zero R] {X Y Z : Fin 2 → Type*}
    {T : (Σ α : Fin 2, X α) → (Σ β : Fin 2, Y β) → (Σ γ : Fin 2, Z γ) → R}
    (hT : IsThreeTensorBlockDiag T) {α β γ : Fin 2} (hne : ¬ (α = β ∧ β = γ))
    (x : X α) (y : Y β) (z : Z γ) : T ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ = 0 := by
  simpa using congrFun (congrFun (congrFun (hT α β γ hne) x) y) z
/-- Non-zero block slice index subtype $A^\alpha = \{i \mid a_i^\alpha \ne 0\}$ (`main.tex:401`). -/
abbrev NonzeroBlockIdx {R : Type*} [Zero R] {X : Fin 2 → Type*} {r : ℕ}
    (a : Fin r → (Σ α', X α') → R) (α : Fin 2) := {i : Fin r // blockRestrict1 α (a i) ≠ 0}
end BlockDiag
section DualAndCoeffs
private lemma exists_dual_fun {K U ι : Type*} [Field K] [Fintype U] [DecidableEq ι]
    {u : ι → U → K} (hu : LinearIndependent K u) (i : ι) :
    ∃ g : U → K, ∀ i' : ι, ∑ x : U, g x * u i' x = if i = i' then 1 else 0 := by
  classical
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem
    (hu.notMem_span_image (s := {j : ι | j ≠ i}) (show i ∉ {j : ι | j ≠ i} from fun h ↦ h rfl))
  refine ⟨fun x ↦ (φ (u i))⁻¹ * φ (Pi.single x 1), fun i' ↦ ?_⟩
  have hφ : ∑ x : U, ((φ (u i))⁻¹ * φ (Pi.single x 1)) * u i' x = (φ (u i))⁻¹ * φ (u i') := by
    conv_rhs => rw [show u i' = ∑ x : U, u i' x • (Pi.single x 1 : U → K) by
      ext y; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [map_smul, smul_eq_mul]; ring
  rw [hφ]; by_cases hii' : i = i'
  · subst hii'; simp [inv_mul_cancel₀ hφ_ne]
  · simp [hii', LinearMap.mem_ker.mp
      (hφ_ker (Submodule.subset_span ⟨i', show i' ∈ {j : ι | j ≠ i} from Ne.symm hii', rfl⟩))]
variable {K : Type*} [Field K] {X Y Z : Fin 2 → Type*} {r s t : ℕ}
/-- Coherent dual functional `h_i^{(α)} : X α → K` associated with `blockRestrict1 α (a i.1)`. -/
noncomputable def sliceDual (a : Fin r → (Σ α', X α') → K) (α : Fin 2) [Fintype (X α)]
    (i : NonzeroBlockIdx a α) : X α → K := by
  classical
  exact if h : ∃ g : X α → K, ∀ i' : NonzeroBlockIdx a α,
      ∑ x : X α, g x * blockRestrict1 α (a i'.1) x = if i = i' then 1 else 0
    then h.choose else 0
/-- Biorthogonality $\sum_{x \in X^\alpha} h_i^{(\alpha)}(x) a_{i'}^\alpha(x) = \delta_{i, i'}$. -/
theorem sum_sliceDual_mul {a : Fin r → (Σ α', X α') → K} {α : Fin 2} [Fintype (X α)]
    (hli : LinearIndependent K (fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1)))
    (i i' : NonzeroBlockIdx a α) :
    ∑ x : X α, sliceDual a α i x * blockRestrict1 α (a i'.1) x = if i = i' then 1 else 0 := by
  classical
  have hex := exists_dual_fun hli i
  rw [show sliceDual a α i = hex.choose by simp only [sliceDual, hex, ↓reduceDIte]]
  exact hex.choose_spec i'
section
variable (a : Fin r → (Σ α', X α') → K) (d : Fin s → (Σ α', X α') → (Σ γ', Z γ') → K)
  (α γ : Fin 2) [Fintype (X α)] (i : NonzeroBlockIdx a α) (j : Fin s)
/-- Contracted coefficient $p_{ij}^{(\alpha)\gamma}(z)$ (`main.tex:417`). -/
noncomputable def pCoeff (z : Z γ) : K := -∑ x, sliceDual a α i x * blockRestrict2 α γ (d j) x z
theorem pCoeff_def : pCoeff a d α γ i j =
    fun z ↦ -∑ x, sliceDual a α i x * blockRestrict2 α γ (d j) x z := by rfl
@[simp] theorem pCoeff_apply (z : Z γ) :
    pCoeff a d α γ i j z = -∑ x, sliceDual a α i x * blockRestrict2 α γ (d j) x z := by rfl
end
section
variable (a : Fin r → (Σ α', X α') → K) (f : Fin t → (Σ α', X α') → (Σ β', Y β') → K)
  (α β : Fin 2) [Fintype (X α)] (i : NonzeroBlockIdx a α) (k : Fin t)
/-- Contracted coefficient $q_{ik}^{(\alpha)\beta}(y)$ (`main.tex:419`). -/
noncomputable def qCoeff (y : Y β) : K := -∑ x, sliceDual a α i x * blockRestrict2 α β (f k) x y
theorem qCoeff_def : qCoeff a f α β i k =
    fun y ↦ -∑ x, sliceDual a α i x * blockRestrict2 α β (f k) x y := by rfl
@[simp] theorem qCoeff_apply (y : Y β) :
    qCoeff a f α β i k y = -∑ x, sliceDual a α i x * blockRestrict2 α β (f k) x y := by rfl
end
section
variable (c : Fin s → (Σ β', Y β') → K) (b : Fin r → (Σ β', Y β') → (Σ γ', Z γ') → K)
  (β γ : Fin 2) [Fintype (Y β)] (j : NonzeroBlockIdx c β) (i : Fin r)
/-- Contracted coefficient $g_{ij}^{(\beta)\gamma}(z)$ (`main.tex:420, 425`). -/
noncomputable def gCoeff (z : Z γ) : K := -∑ y, sliceDual c β j y * blockRestrict2 β γ (b i) y z
theorem gCoeff_def : gCoeff c b β γ j i =
    fun z ↦ -∑ y, sliceDual c β j y * blockRestrict2 β γ (b i) y z := by rfl
@[simp] theorem gCoeff_apply (z : Z γ) :
    gCoeff c b β γ j i z = -∑ y, sliceDual c β j y * blockRestrict2 β γ (b i) y z := by rfl
end
section
variable (c : Fin s → (Σ β', Y β') → K) (f : Fin t → (Σ α', X α') → (Σ β', Y β') → K)
  (α β : Fin 2) [Fintype (Y β)] (j : NonzeroBlockIdx c β) (k : Fin t)
/-- Contracted coefficient $h_{jk}^{\alpha(\beta)}(x)$ (`main.tex:420, 425`). -/
noncomputable def hCoeff (x : X α) : K := -∑ y, sliceDual c β j y * blockRestrict2 α β (f k) x y
theorem hCoeff_def : hCoeff c f α β j k =
    fun x ↦ -∑ y, sliceDual c β j y * blockRestrict2 α β (f k) x y := by rfl
@[simp] theorem hCoeff_apply (x : X α) :
    hCoeff c f α β j k x = -∑ y, sliceDual c β j y * blockRestrict2 α β (f k) x y := by rfl
end
section
variable (e : Fin t → (Σ γ', Z γ') → K) (b : Fin r → (Σ β', Y β') → (Σ γ', Z γ') → K)
  (β γ : Fin 2) [Fintype (Z γ)] (i : Fin r) (k : NonzeroBlockIdx e γ)
/-- Contracted coefficient $u_{ik}^{\beta(\gamma)}(y)$ (`main.tex:420, 426`). -/
noncomputable def uCoeff (y : Y β) : K := -∑ z, sliceDual e γ k z * blockRestrict2 β γ (b i) y z
theorem uCoeff_def : uCoeff e b β γ i k =
    fun y ↦ -∑ z, sliceDual e γ k z * blockRestrict2 β γ (b i) y z := by rfl
@[simp] theorem uCoeff_apply (y : Y β) :
    uCoeff e b β γ i k y = -∑ z, sliceDual e γ k z * blockRestrict2 β γ (b i) y z := by rfl
end
section
variable (e : Fin t → (Σ γ', Z γ') → K) (d : Fin s → (Σ α', X α') → (Σ γ', Z γ') → K)
  (α γ : Fin 2) [Fintype (Z γ)] (j : Fin s) (k : NonzeroBlockIdx e γ)
/-- Contracted coefficient $v_{jk}^{\alpha(\gamma)}(x)$ (`main.tex:420, 426`). -/
noncomputable def vCoeff (x : X α) : K := -∑ z, sliceDual e γ k z * blockRestrict2 α γ (d j) x z
theorem vCoeff_def : vCoeff e d α γ j k =
    fun x ↦ -∑ z, sliceDual e γ k z * blockRestrict2 α γ (d j) x z := by rfl
@[simp] theorem vCoeff_apply (x : X α) :
    vCoeff e d α γ j k x = -∑ z, sliceDual e γ k z * blockRestrict2 α γ (d j) x z := by rfl
end
end DualAndCoeffs
section OffDiagonalLowRank
private lemma contract_vanishing_sum3 {K U ι₁ ι₂ ι₃ : Type*} [Field K] [Fintype U]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁] {u : ι₁ → U → K} {h : U → K} {i₀ : ι₁}
    (horth : ∀ i' : ι₁, ∑ x : U, h x * u i' x = if i₀ = i' then 1 else 0)
    (B : ι₁ → K) (C : ι₂ → K) (D : ι₂ → U → K) (E : ι₃ → K) (F : ι₃ → U → K)
    (hzero : ∀ x : U, (∑ i, u i x * B i) + (∑ j, C j * D j x) + (∑ k, E k * F k x) = 0) :
    B i₀ = (∑ j, C j * (-∑ x, h x * D j x)) + (∑ k, (-∑ x, h x * F k x) * E k) := by
  have h0 : ∑ x, h x * ((∑ i, u i x * B i) + (∑ j, C j * D j x) + (∑ k, E k * F k x)) = 0 := by
    simp [hzero]
  have h1 : ∑ x, h x * ∑ i, u i x * B i = B i₀ := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, horth]
    simp
  have h2 : ∑ x, h x * ∑ j, C j * D j x = ∑ j, C j * ∑ x, h x * D j x := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ x, h x * ∑ k, E k * F k x = ∑ k, (∑ x, h x * F k x) * E k := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [mul_add, Finset.sum_add_distrib] at h0; rw [h1, h2, h3] at h0
  simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]; linear_combination h0
private lemma sum2_split {R ι₁ ι₂ : Type*} [CommRing R] [Fintype ι₁] [Fintype ι₂]
    (f g h : ι₁ → ι₂ → R) (heq : ∀ i j, f i j = g i j + h i j) :
    (∑ i, ∑ j, f i j) = (∑ i, ∑ j, g i j) + ∑ i, ∑ j, h i j := by
  simp_rw [heq, Finset.sum_add_distrib]
private lemma sum3_regroup {R ι₁ ι₂ ι₃ : Type*} [CommRing R] [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] (A : ι₁ → R) (C : ι₂ → R) (E : ι₃ → R) (P G : ι₁ → ι₂ → R)
    (Q U : ι₁ → ι₃ → R) (H V : ι₂ → ι₃ → R) :
    (∑ i, A i * ((∑ j, C j * P i j) + (∑ k, Q i k * E k))) +
      (∑ j, C j * ((∑ i, A i * G i j) + (∑ k, H j k * E k))) +
      (∑ k, E k * ((∑ i, A i * U i k) + (∑ j, V j k * C j))) =
    (∑ i, ∑ j, A i * C j * (P i j + G i j)) + (∑ i, ∑ k, A i * (Q i k + U i k) * E k) +
      (∑ j, ∑ k, (H j k + V j k) * C j * E k) := by
  conv_lhs => simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [
    Finset.sum_comm (f := fun j i ↦ C j * (A i * G i j)),
    Finset.sum_comm (f := fun k i ↦ E k * (A i * U i k)),
    Finset.sum_comm (f := fun k j ↦ E k * (V j k * C j))]
  conv_rhs => enter [1, 1]; rw [sum2_split _ (fun i j ↦ A i * (C j * P i j))
    (fun i j ↦ C j * (A i * G i j)) (fun _ _ ↦ by ring)]
  conv_rhs => enter [1, 2]; rw [sum2_split _ (fun i k ↦ A i * (Q i k * E k))
    (fun i k ↦ E k * (A i * U i k)) (fun _ _ ↦ by ring)]
  conv_rhs => enter [2]; rw [sum2_split _ (fun j k ↦ C j * (H j k * E k))
    (fun j k ↦ E k * (V j k * C j)) (fun _ _ ↦ by ring)]
  ring
private lemma sum2_mul_right_mem_span {K U ι₁ ι₂ : Type*} [Field K] [Fintype ι₁] [Fintype ι₂]
    (coeff : ι₁ → ι₂ → K) (g : ι₂ → U → K) :
    (fun u ↦ ∑ i, ∑ j, coeff i j * g j u) ∈ Submodule.span K (Set.range g) := by
  let S := Submodule.span K (Set.range g)
  convert Submodule.sum_mem S (t := Finset.univ) fun i _ ↦ Submodule.sum_mem S (t := Finset.univ)
    fun j _ ↦ Submodule.smul_mem S (coeff i j) (Submodule.subset_span ⟨j, rfl⟩) using 1
  ext u; simp [Finset.sum_apply]
private lemma mem_span_of_eq_neg_add_sum2 {K U ι₁ ι₂ ι₃ : Type*} [Field K] [Fintype ι₁]
    [Fintype ι₂] [Fintype ι₃] (g : ι₃ → U → K) (W : U → K) (c₁ : ι₁ → ι₃ → K) (c₂ : ι₂ → ι₃ → K)
    (hW : ∀ u, W u = -((∑ i, ∑ k, c₁ i k * g k u) + ∑ j, ∑ k, c₂ j k * g k u)) :
    W ∈ Submodule.span K (Set.range g) := by
  convert Submodule.neg_mem _ (Submodule.add_mem _ (sum2_mul_right_mem_span c₁ g)
    (sum2_mul_right_mem_span c₂ g)) using 1; ext u; simp [hW u, Pi.neg_apply, Pi.add_apply]
variable {K : Type*} [Field K] {X Y Z : Fin 2 → Type*}
  {T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K} {r s t : ℕ}
  {a : Fin r → (Σ α, X α) → K} {b : Fin r → (Σ β, Y β) → (Σ γ, Z γ) → K}
  {c : Fin s → (Σ β, Y β) → K} {d : Fin s → (Σ α, X α) → (Σ γ, Z γ) → K}
  {e : Fin t → (Σ γ, Z γ) → K} {f : Fin t → (Σ α, X α) → (Σ β, Y β) → K}
  (hT : IsThreeTensorDecomp T r s t a b c d e f) (hdiag : IsThreeTensorBlockDiag T)
  {α β γ : Fin 2} (hne : ¬ (α = β ∧ β = γ))
include hT hdiag hne
/-- **Lemma `\ref{lowrank}` (first factor, `main.tex:406–421`)**. -/
theorem blockRestrict2_b_eq_of_blockDiag [Fintype (X α)]
    (hli_a : LinearIndependent K (fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1)))
    [DecidablePred fun j : Fin s ↦ blockRestrict1 β (c j) ≠ 0]
    [DecidablePred fun k : Fin t ↦ blockRestrict1 γ (e k) ≠ 0] (i : NonzeroBlockIdx a α) :
    blockRestrict2 β γ (b i.1) = fun y z ↦
      (∑ j : NonzeroBlockIdx c β, blockRestrict1 β (c j.1) y * pCoeff a d α γ i j.1 z) +
      (∑ k : NonzeroBlockIdx e γ, qCoeff a f α β i k.1 y * blockRestrict1 γ (e k.1) z) := by
  let _ := Classical.decPred fun i' : Fin r ↦ blockRestrict1 α (a i') ≠ 0
  ext y z; exact contract_vanishing_sum3 (sum_sliceDual_mul hli_a i)
    (fun i' ↦ blockRestrict2 β γ (b i'.1) y z)
    (fun j : NonzeroBlockIdx c β ↦ blockRestrict1 β (c j.1) y) (fun j x ↦
      blockRestrict2 α γ (d j.1) x z) (fun k : NonzeroBlockIdx e γ ↦ blockRestrict1 γ (e k.1) z)
    (fun k x ↦ blockRestrict2 α β (f k.1) x y) fun x ↦ by
      have hsub := hT.blockRestrict3_eq_subtype α β γ x y z
      rw [blockRestrict3_apply, hdiag.apply_eq_zero hne x y z] at hsub; exact hsub.symm
/-- **Lemma `\ref{lowrank}` (second factor, `main.tex:406–421`)**. -/
theorem blockRestrict2_d_eq_of_blockDiag [Fintype (Y β)]
    (hli_c : LinearIndependent K (fun j : NonzeroBlockIdx c β ↦ blockRestrict1 β (c j.1)))
    [DecidablePred fun i : Fin r ↦ blockRestrict1 α (a i) ≠ 0]
    [DecidablePred fun k : Fin t ↦ blockRestrict1 γ (e k) ≠ 0] (j : NonzeroBlockIdx c β) :
    blockRestrict2 α γ (d j.1) = fun x z ↦
      (∑ i : NonzeroBlockIdx a α, blockRestrict1 α (a i.1) x * gCoeff c b β γ j i.1 z) +
      (∑ k : NonzeroBlockIdx e γ, hCoeff c f α β j k.1 x * blockRestrict1 γ (e k.1) z) := by
  let _ := Classical.decPred fun j' : Fin s ↦ blockRestrict1 β (c j') ≠ 0
  ext x z; exact contract_vanishing_sum3 (sum_sliceDual_mul hli_c j)
    (fun j' ↦ blockRestrict2 α γ (d j'.1) x z)
    (fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1) x) (fun i y ↦
      blockRestrict2 β γ (b i.1) y z) (fun k : NonzeroBlockIdx e γ ↦ blockRestrict1 γ (e k.1) z)
    (fun k y ↦ blockRestrict2 α β (f k.1) x y) fun y ↦ by
      have hsub := hT.blockRestrict3_eq_subtype α β γ x y z
      rw [blockRestrict3_apply, hdiag.apply_eq_zero hne x y z] at hsub; linear_combination -hsub
/-- **Lemma `\ref{lowrank}` (third factor, `main.tex:406–421`)**. -/
theorem blockRestrict2_f_eq_of_blockDiag [Fintype (Z γ)]
    (hli_e : LinearIndependent K (fun k : NonzeroBlockIdx e γ ↦ blockRestrict1 γ (e k.1)))
    [DecidablePred fun i : Fin r ↦ blockRestrict1 α (a i) ≠ 0]
    [DecidablePred fun j : Fin s ↦ blockRestrict1 β (c j) ≠ 0] (k : NonzeroBlockIdx e γ) :
    blockRestrict2 α β (f k.1) = fun x y ↦
      (∑ i : NonzeroBlockIdx a α, blockRestrict1 α (a i.1) x * uCoeff e b β γ i.1 k y) +
      (∑ j : NonzeroBlockIdx c β, vCoeff e d α γ j.1 k x * blockRestrict1 β (c j.1) y) := by
  let _ := Classical.decPred fun k' : Fin t ↦ blockRestrict1 γ (e k') ≠ 0
  ext x y; exact contract_vanishing_sum3 (sum_sliceDual_mul hli_e k)
    (fun k' ↦ blockRestrict2 α β (f k'.1) x y)
    (fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1) x) (fun i z ↦
      blockRestrict2 β γ (b i.1) y z) (fun j : NonzeroBlockIdx c β ↦ blockRestrict1 β (c j.1) y)
    (fun j z ↦ blockRestrict2 α γ (d j.1) x z) fun z ↦ by
      have hsub := hT.blockRestrict3_eq_subtype α β γ x y z
      rw [blockRestrict3_apply, hdiag.apply_eq_zero hne x y z] at hsub; linear_combination -hsub
variable (hli_a : LinearIndependent K (fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1)))
  (hli_c : LinearIndependent K (fun j : NonzeroBlockIdx c β ↦ blockRestrict1 β (c j.1)))
  (hli_e : LinearIndependent K (fun k : NonzeroBlockIdx e γ ↦ blockRestrict1 γ (e k.1)))
include hli_a hli_c hli_e
private lemma offDiag_regrouped_eq_zero [Fintype (X α)] [Fintype (Y β)] [Fintype (Z γ)]
    [DecidablePred fun i : Fin r ↦ blockRestrict1 α (a i) ≠ 0]
    [DecidablePred fun j : Fin s ↦ blockRestrict1 β (c j) ≠ 0]
    [DecidablePred fun k : Fin t ↦ blockRestrict1 γ (e k) ≠ 0] (x : X α) (y : Y β) (z : Z γ) :
    (∑ i : NonzeroBlockIdx a α, ∑ j : NonzeroBlockIdx c β, blockRestrict1 α (a i.1) x *
        blockRestrict1 β (c j.1) y * (pCoeff a d α γ i j.1 z + gCoeff c b β γ j i.1 z)) +
    (∑ i : NonzeroBlockIdx a α, ∑ k : NonzeroBlockIdx e γ, blockRestrict1 α (a i.1) x *
        (qCoeff a f α β i k.1 y + uCoeff e b β γ i.1 k y) * blockRestrict1 γ (e k.1) z) +
    (∑ j : NonzeroBlockIdx c β, ∑ k : NonzeroBlockIdx e γ,
        (hCoeff c f α β j k.1 x + vCoeff e d α γ j.1 k x) *
          blockRestrict1 β (c j.1) y * blockRestrict1 γ (e k.1) z) = 0 := by
  have hsub := hT.blockRestrict3_eq_subtype α β γ x y z
  rw [blockRestrict3_apply, hdiag.apply_eq_zero hne x y z] at hsub
  simp_rw [blockRestrict2_b_eq_of_blockDiag hT hdiag hne hli_a,
    blockRestrict2_d_eq_of_blockDiag hT hdiag hne hli_c,
    blockRestrict2_f_eq_of_blockDiag hT hdiag hne hli_e] at hsub
  rw [← sum3_regroup]; exact hsub.symm
/-- **Off-diagonal span consequence (third coordinate, `main.tex:423–430`)**. -/
theorem pCoeff_add_gCoeff_mem_span [Fintype (X α)] [Fintype (Y β)] [Finite (Z γ)]
    (i : NonzeroBlockIdx a α) (j : NonzeroBlockIdx c β) :
    pCoeff a d α γ i j.1 + gCoeff c b β γ j i.1 ∈ Submodule.span K
      (Set.range fun k : NonzeroBlockIdx e γ ↦ blockRestrict1 γ (e k.1)) := by
  classical
  let _ := Fintype.ofFinite (Z γ); let ge := fun k : NonzeroBlockIdx e γ ↦ blockRestrict1 γ (e k.1)
  refine coord3_mem_submodule_third (Submodule.span K (Set.range ge)) hli_a hli_c
    (w := fun i' j' ↦ pCoeff a d α γ i' j'.1 + gCoeff c b β γ j' i'.1) (fun x y ↦ ?_) i j
  refine mem_span_of_eq_neg_add_sum2 ge _
    (fun (i' : NonzeroBlockIdx a α) k ↦ blockRestrict1 α (a i'.1) x *
      (qCoeff a f α β i' k.1 y + uCoeff e b β γ i'.1 k y))
    (fun (j' : NonzeroBlockIdx c β) k ↦ (hCoeff c f α β j' k.1 x + vCoeff e d α γ j'.1 k x) *
      blockRestrict1 β (c j'.1) y) fun z ↦ ?_
  linear_combination offDiag_regrouped_eq_zero hT hdiag hne hli_a hli_c hli_e x y z
/-- **Off-diagonal span consequence (second coordinate, `main.tex:423–430`)**. -/
theorem qCoeff_add_uCoeff_mem_span [Fintype (X α)] [Finite (Y β)] [Fintype (Z γ)]
    (i : NonzeroBlockIdx a α) (k : NonzeroBlockIdx e γ) :
    qCoeff a f α β i k.1 + uCoeff e b β γ i.1 k ∈ Submodule.span K
      (Set.range fun j : NonzeroBlockIdx c β ↦ blockRestrict1 β (c j.1)) := by
  classical
  let _ := Fintype.ofFinite (Y β); let gc := fun j : NonzeroBlockIdx c β ↦ blockRestrict1 β (c j.1)
  refine coord3_mem_submodule_second (Submodule.span K (Set.range gc)) hli_a hli_e
    (q := fun i' k' ↦ qCoeff a f α β i' k'.1 + uCoeff e b β γ i'.1 k') (fun x z ↦ ?_) i k
  refine mem_span_of_eq_neg_add_sum2 gc _
    (fun (i' : NonzeroBlockIdx a α) j ↦ blockRestrict1 α (a i'.1) x *
      (pCoeff a d α γ i' j.1 z + gCoeff c b β γ j i'.1 z))
    (fun (k' : NonzeroBlockIdx e γ) j ↦ (hCoeff c f α β j k'.1 x + vCoeff e d α γ j.1 k' x) *
      blockRestrict1 γ (e k'.1) z) fun y ↦ ?_
  have hy := offDiag_regrouped_eq_zero hT hdiag hne hli_a hli_c hli_e x y z
  rw [Finset.sum_comm (f := fun (k' : NonzeroBlockIdx e γ) (j : NonzeroBlockIdx c β) ↦ _)]
  simp_rw [mul_right_comm _ _ (gc _ y)]; linear_combination hy
/-- **Off-diagonal span consequence (first coordinate, `main.tex:423–430`)**. -/
theorem hCoeff_add_vCoeff_mem_span [Finite (X α)] [Fintype (Y β)] [Fintype (Z γ)]
    (j : NonzeroBlockIdx c β) (k : NonzeroBlockIdx e γ) :
    hCoeff c f α β j k.1 + vCoeff e d α γ j.1 k ∈ Submodule.span K
      (Set.range fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1)) := by
  classical
  let _ := Fintype.ofFinite (X α); let ga := fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1)
  refine coord3_mem_submodule_first (Submodule.span K (Set.range ga)) hli_c hli_e
    (h := fun j' k' ↦ hCoeff c f α β j' k'.1 + vCoeff e d α γ j'.1 k') (fun y z ↦ ?_) j k
  refine mem_span_of_eq_neg_add_sum2 ga _
    (fun (j' : NonzeroBlockIdx c β) i ↦ blockRestrict1 β (c j'.1) y *
      (pCoeff a d α γ i j'.1 z + gCoeff c b β γ j' i.1 z))
    (fun (k' : NonzeroBlockIdx e γ) i ↦ (qCoeff a f α β i k'.1 y + uCoeff e b β γ i.1 k' y) *
      blockRestrict1 γ (e k'.1) z) fun x ↦ ?_
  have hx := offDiag_regrouped_eq_zero hT hdiag hne hli_a hli_c hli_e x y z
  rw [Finset.sum_comm (f := fun (j' : NonzeroBlockIdx c β) (i : NonzeroBlockIdx a α) ↦ _),
    Finset.sum_comm (f := fun (k' : NonzeroBlockIdx e γ) (i : NonzeroBlockIdx a α) ↦ _)]
  simp_rw [mul_comm _ (ga _ x), ← mul_assoc]; linear_combination hx
end OffDiagonalLowRank
private lemma finite_threeSlotFamily (A B C : Type u) [Finite A] [Finite B] [Finite C]
    (i : Fin 3) : Finite (threeSlotFamily A B C i) := by
  rcases i with ⟨_ | _ | _ | _, hi⟩; { exact ‹Finite A› }; { exact ‹Finite B› }
  { exact ‹Finite C› }; omega
private lemma coordSliceRank_swapXY_le {R : Type*} [CommSemiring R] {A B C : Type u}
    [Finite A] [Finite B] [Finite C] (S : A → B → C → R) :
    coordSliceRank R (threeSlotFamily B A C) (threeTensorEquiv R B A C fun y x z ↦ S x y z) ≤
      coordSliceRank R (threeSlotFamily A B C) (threeTensorEquiv R A B C S) := by
  have _ := finite_threeSlotFamily A B C; have _ := finite_threeSlotFamily B A C
  rw [coordSliceRank_le_iff, hasCoordSliceRankAtMost_threeTensorEquiv_iff]
  obtain ⟨r, s, t, hr, a, b, c, d, e, f, hS⟩ := hasCoordSliceRankAtMost_threeTensorEquiv_iff.mp
    ((coordSliceRank_le_iff (T := threeTensorEquiv R A B C S)).mp le_rfl)
  exact ⟨s, r, t, by omega, c, d, a, b, e, fun k y x ↦ f k x y, fun y x z ↦ by rw [hS]; ring⟩
private lemma coordSliceRank_swapXY {R : Type*} [CommSemiring R] {A B C : Type u}
    [Finite A] [Finite B] [Finite C] (S : A → B → C → R) :
    coordSliceRank R (threeSlotFamily B A C) (threeTensorEquiv R B A C fun y x z ↦ S x y z) =
      coordSliceRank R (threeSlotFamily A B C) (threeTensorEquiv R A B C S) :=
  le_antisymm (coordSliceRank_swapXY_le S) (coordSliceRank_swapXY_le fun y x z ↦ S x y z)
private lemma coordSliceRank_swapXZ_le {R : Type*} [CommSemiring R] {A B C : Type u}
    [Finite A] [Finite B] [Finite C] (S : A → B → C → R) :
    coordSliceRank R (threeSlotFamily C B A) (threeTensorEquiv R C B A fun z y x ↦ S x y z) ≤
      coordSliceRank R (threeSlotFamily A B C) (threeTensorEquiv R A B C S) := by
  have _ := finite_threeSlotFamily A B C; have _ := finite_threeSlotFamily C B A
  rw [coordSliceRank_le_iff, hasCoordSliceRankAtMost_threeTensorEquiv_iff]
  obtain ⟨r, s, t, hr, a, b, c, d, e, f, hS⟩ := hasCoordSliceRankAtMost_threeTensorEquiv_iff.mp
    ((coordSliceRank_le_iff (T := threeTensorEquiv R A B C S)).mp le_rfl)
  exact ⟨t, s, r, by omega, e, fun k y x ↦ f k x y, c, fun j z x ↦ d j x z,
    a, fun i z y ↦ b i y z, fun z y x ↦ by rw [hS]; ring⟩
private lemma coordSliceRank_swapXZ {R : Type*} [CommSemiring R] {A B C : Type u}
    [Finite A] [Finite B] [Finite C] (S : A → B → C → R) :
    coordSliceRank R (threeSlotFamily C B A) (threeTensorEquiv R C B A fun z y x ↦ S x y z) =
      coordSliceRank R (threeSlotFamily A B C) (threeTensorEquiv R A B C S) :=
  le_antisymm (coordSliceRank_swapXZ_le S) (coordSliceRank_swapXZ_le fun z y x ↦ S x y z)
section ExtremeCase
private lemma sum_subtype_univ_of_forall {M : Type*} [AddCommMonoid M] {n : ℕ}
    {P : Fin n → Prop} [DecidablePred P] (hP : ∀ i, P i) (g : {i : Fin n // P i} → M) :
    ∑ i : {i : Fin n // P i}, g i = ∑ i : Fin n, g ⟨i, hP i⟩ :=
  ((Equiv.subtypeUnivEquiv hP).symm.sum_comp g).symm
private lemma span_nonzeroBlockIdx_eq {K : Type*} [Field K] {n : ℕ} {X : Fin 2 → Type u}
    {g : Fin n → (Σ α, X α) → K} {δ : Fin 2} (hne : ∀ i, blockRestrict1 δ (g i) ≠ 0) :
    Submodule.span K (Set.range fun i : NonzeroBlockIdx g δ ↦ blockRestrict1 δ (g i.1)) =
      Submodule.span K (Set.range fun i ↦ blockRestrict1 δ (g i)) := by
  congr 1; ext v; exact ⟨fun ⟨i, h⟩ ↦ ⟨i.1, h⟩, fun ⟨i, h⟩ ↦ ⟨⟨i, hne i⟩, h⟩⟩
private lemma coordSliceRank_le_first_of_triple_sum {K : Type*} [CommRing K] {A B C : Type u}
    [Finite A] [Finite B] [Finite C] {r s t : ℕ} {S : A → B → C → K}
    {μ : Fin r → Fin s → Fin t → K} {u : Fin r → A → K} {v : Fin s → B → K} {w : Fin t → C → K}
    (hS : ∀ x y z, S x y z = ∑ i, ∑ j, ∑ k, μ i j k * u i x * v j y * w k z) :
    coordSliceRank K (threeSlotFamily A B C) (threeTensorEquiv K A B C S) ≤ r := by
  have _ := finite_threeSlotFamily A B C
  rw [coordSliceRank_le_iff, hasCoordSliceRankAtMost_threeTensorEquiv_iff]
  refine ⟨r, 0, 0, by omega, u, fun i y z ↦ ∑ j, ∑ k, μ i j k * v j y * w k z,
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun x y z ↦ ?_⟩
  rw [hS x y z]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
variable {K : Type*} [Field K] {X Y Z : Fin 2 → Type u}
  [∀ α, Finite (X α)] [∀ β, Finite (Y β)] [∀ γ, Finite (Z γ)]
  {T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K} {r s t : ℕ}
  {a : Fin r → (Σ α, X α) → K} {b : Fin r → (Σ β, Y β) → (Σ γ, Z γ) → K}
  {c : Fin s → (Σ β, Y β) → K} {d : Fin s → (Σ α, X α) → (Σ γ, Z γ) → K}
  {e : Fin t → (Σ γ, Z γ) → K} {f : Fin t → (Σ α, X α) → (Σ β, Y β) → K}
  (hT : IsThreeTensorDecomp T r s t a b c d e f) (hdiag : IsThreeTensorBlockDiag T)
  (hli_a : ∀ α, LinearIndependent K (fun i : NonzeroBlockIdx a α ↦ blockRestrict1 α (a i.1)))
  (hli_c : ∀ β, LinearIndependent K (fun j : NonzeroBlockIdx c β ↦ blockRestrict1 β (c j.1)))
  (hli_e : ∀ γ, LinearIndependent K (fun k : NonzeroBlockIdx e γ ↦ blockRestrict1 γ (e k.1)))
  (ha_ne : ∀ α i, blockRestrict1 α (a i) ≠ 0) (hc_ne : ∀ β j, blockRestrict1 β (c j) ≠ 0)
  (he_ne : ∀ γ k, blockRestrict1 γ (e k) ≠ 0)
include hT hdiag hli_a hli_c hli_e ha_ne hc_ne he_ne
private lemma exists_triple_sum_of_extremeCase (δ : Fin 2) :
    ∃ μ : Fin r → Fin s → Fin t → K, ∀ (x : X δ) (y : Y δ) (z : Z δ),
      blockRestrict3 δ δ δ T x y z = ∑ i, ∑ j, ∑ k,
        μ i j k * blockRestrict1 δ (a i) x * blockRestrict1 δ (c j) y *
          blockRestrict1 δ (e k) z := by
  classical
  let _ := fun α ↦ Fintype.ofFinite (X α); let _ := fun β ↦ Fintype.ofFinite (Y β)
  let _ := fun γ ↦ Fintype.ofFinite (Z γ); let δ' : Fin 2 := if δ = 0 then 1 else 0
  have hδ : δ' ≠ δ := by fin_cases δ <;> decide
  choose μ₁ hμ₁ using fun i j ↦ (Submodule.mem_span_range_iff_exists_fun K).mp
    (span_nonzeroBlockIdx_eq (he_ne δ) ▸ pCoeff_add_gCoeff_mem_span hT hdiag (fun h ↦ hδ h.2)
      (hli_a δ') (hli_c δ') (hli_e δ) ⟨i, ha_ne δ' i⟩ ⟨j, hc_ne δ' j⟩)
  choose μ₂ hμ₂ using fun i k ↦ (Submodule.mem_span_range_iff_exists_fun K).mp
    (span_nonzeroBlockIdx_eq (hc_ne δ) ▸ qCoeff_add_uCoeff_mem_span hT hdiag (fun h ↦ hδ h.1)
      (hli_a δ') (hli_c δ) (hli_e δ') ⟨i, ha_ne δ' i⟩ ⟨k, he_ne δ' k⟩)
  choose μ₃ hμ₃ using fun j k ↦ (Submodule.mem_span_range_iff_exists_fun K).mp
    (span_nonzeroBlockIdx_eq (ha_ne δ) ▸ hCoeff_add_vCoeff_mem_span hT hdiag (fun h ↦ hδ h.1.symm)
      (hli_a δ) (hli_c δ') (hli_e δ') ⟨j, hc_ne δ' j⟩ ⟨k, he_ne δ' k⟩)
  refine ⟨fun i j k ↦ μ₁ i j k + μ₂ i k j + μ₃ j k i, fun x y z ↦ ?_⟩
  rw [hT.blockRestrict3_eq δ δ δ x y z]
  have hb (i) := congrFun (congrFun (blockRestrict2_b_eq_of_blockDiag hT hdiag (fun h ↦ hδ h.1)
    (hli_a δ') ⟨i, ha_ne δ' i⟩) y) z
  have hd (j) := congrFun (congrFun (blockRestrict2_d_eq_of_blockDiag hT hdiag (fun h ↦ hδ h.2)
    (hli_c δ') ⟨j, hc_ne δ' j⟩) x) z
  have hf (k) := congrFun (congrFun (blockRestrict2_f_eq_of_blockDiag hT hdiag
    (fun h ↦ hδ h.2.symm) (hli_e δ') ⟨k, he_ne δ' k⟩) x) y
  simp_rw [hb, hd, hf, sum_subtype_univ_of_forall (ha_ne δ), sum_subtype_univ_of_forall (hc_ne δ),
    sum_subtype_univ_of_forall (he_ne δ)]; rw [sum3_regroup]
  have hev1 (i j) := congrFun (hμ₁ i j).symm z; have hev2 (i k) := congrFun (hμ₂ i k).symm y
  have hev3 (j k) := congrFun (hμ₃ j k).symm x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev1 hev2 hev3
  simp_rw [hev1, hev2, hev3, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [1, 2]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  conv_lhs => enter [2]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Span form of Corollary `\ref{extremecase}` (`main.tex:434–450`)**. -/
theorem blockRestrict3_mem_span_extremeCase (δ : Fin 2) :
    blockRestrict3 δ δ δ T ∈ Submodule.span K (Set.range fun p : Fin r × Fin s × Fin t ↦
      fun x y z ↦ blockRestrict1 δ (a p.1) x * blockRestrict1 δ (c p.2.1) y *
        blockRestrict1 δ (e p.2.2) z) := by
  obtain ⟨μ, hμ⟩ := exists_triple_sum_of_extremeCase hT hdiag hli_a hli_c hli_e ha_ne hc_ne he_ne δ
  let S := Submodule.span K (Set.range fun p : Fin r × Fin s × Fin t ↦ fun x y z ↦
    blockRestrict1 δ (a p.1) x * blockRestrict1 δ (c p.2.1) y * blockRestrict1 δ (e p.2.2) z)
  convert Submodule.sum_mem S (t := Finset.univ) fun i _ ↦
    Submodule.sum_mem S (t := Finset.univ) fun j _ ↦ Submodule.sum_mem S (t := Finset.univ)
      fun k _ ↦ Submodule.smul_mem S (μ i j k) (Submodule.subset_span ⟨(i, j, k), rfl⟩) using 1
  ext x y z; rw [hμ x y z]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Corollary `\ref{extremecase}` (`main.tex:434–450`)**: both diagonal blocks have coordinate
slice rank at most $\min\{r, s, t\}$. -/
theorem coordSliceRank_blockRestrict3_le_min_of_extremeCase (δ : Fin 2) :
    coordSliceRank K (threeSlotFamily (X δ) (Y δ) (Z δ))
      (threeTensorEquiv K (X δ) (Y δ) (Z δ) (blockRestrict3 δ δ δ T)) ≤ min r (min s t) := by
  obtain ⟨μ, hμ⟩ := exists_triple_sum_of_extremeCase hT hdiag hli_a hli_c hli_e ha_ne hc_ne he_ne δ
  refine le_min (coordSliceRank_le_first_of_triple_sum hμ) (le_min ?_ ?_)
  · rw [← coordSliceRank_swapXY]
    exact coordSliceRank_le_first_of_triple_sum (μ := fun j i k ↦ μ i j k)
      (u := fun j ↦ blockRestrict1 δ (c j)) (v := fun i ↦ blockRestrict1 δ (a i))
      (w := fun k ↦ blockRestrict1 δ (e k)) fun y x z ↦ by
        rw [hμ x y z, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [← coordSliceRank_swapXZ]
    exact coordSliceRank_le_first_of_triple_sum (μ := fun k j i ↦ μ i j k)
      (u := fun k ↦ blockRestrict1 δ (e k)) (v := fun j ↦ blockRestrict1 δ (c j))
      (w := fun i ↦ blockRestrict1 δ (a i)) fun z y x ↦ by
        rw [hμ x y z, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Sum bound $\sigma(T^{000}) + \sigma(T^{111}) \le r + s + t$ in the extreme full-support case
(`main.tex:466`). -/
theorem coordSliceRank_add_le_of_extremeCase :
    coordSliceRank K (threeSlotFamily (X 0) (Y 0) (Z 0))
        (threeTensorEquiv K (X 0) (Y 0) (Z 0) (blockRestrict3 0 0 0 T)) +
      coordSliceRank K (threeSlotFamily (X 1) (Y 1) (Z 1))
        (threeTensorEquiv K (X 1) (Y 1) (Z 1) (blockRestrict3 1 1 1 T)) ≤ r + s + t :=
  (Nat.add_le_add (coordSliceRank_blockRestrict3_le_min_of_extremeCase hT hdiag hli_a hli_c hli_e
      ha_ne hc_ne he_ne 0) (coordSliceRank_blockRestrict3_le_min_of_extremeCase hT hdiag hli_a
      hli_c hli_e ha_ne hc_ne he_ne 1)).trans (by omega)
end ExtremeCase
section InductiveProjectionProof
private abbrev pairFamily (A₁ A₂ : Type u) (α : Fin 2) : Type u :=
  match α.1 with | 0 => A₁ | _ => A₂
private lemma finite_pairFamily (A₁ A₂ : Type u) [Finite A₁] [Finite A₂] (α : Fin 2) :
    Finite (pairFamily A₁ A₂ α) := by
  rcases α with ⟨_ | _, _⟩; { exact ‹Finite A₁› }; { exact ‹Finite A₂› }
private abbrev flipTwo (X : Fin 2 → Type u) : Fin 2 → Type u := pairFamily (X 1) (X 0)
private def flipSigma {X : Fin 2 → Type u} : (Σ α : Fin 2, flipTwo X α) → (Σ α : Fin 2, X α)
  | ⟨⟨0, _⟩, x⟩ => ⟨1, x⟩ | ⟨⟨1, _⟩, x⟩ => ⟨0, x⟩
private abbrev BlockDiagBound {K : Type*} [Field K] {X Y Z : Fin 2 → Type u}
    (T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K) (N : ℕ) : Prop :=
  coordSliceRank K (threeSlotFamily (X 0) (Y 0) (Z 0))
      (threeTensorEquiv K (X 0) (Y 0) (Z 0) (blockRestrict3 0 0 0 T)) +
    coordSliceRank K (threeSlotFamily (X 1) (Y 1) (Z 1))
      (threeTensorEquiv K (X 1) (Y 1) (Z 1) (blockRestrict3 1 1 1 T)) ≤ N
private lemma step_projection_X {K : Type*} [Field K] {X Y Z : Fin 2 → Type u}
    [∀ α, Finite (X α)] [∀ β, Finite (Y β)] [∀ γ, Finite (Z γ)]
    {T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K} {r s t : ℕ} {a b c d e f}
    (hdiag : IsThreeTensorBlockDiag T) (hT : IsThreeTensorDecomp T r s t a b c d e f)
    (i₀ : Fin r) (ha₁ : blockRestrict1 1 (a i₀) = 0)
    (ih : ∀ {T' : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K} {r' s' t' a' b' c' d' e' f'},
      r' + s' + t' < r + s + t → IsThreeTensorBlockDiag T' →
      IsThreeTensorDecomp T' r' s' t' a' b' c' d' e' f' → BlockDiagBound T' (r' + s' + t')) :
    BlockDiagBound T (r + s + t) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel (Fin.pos i₀)).symm⟩
  by_cases ha₀ : blockRestrict1 0 (a i₀) = 0
  · have hai₀ : ∀ p : Σ α, X α, a i₀ p = 0 := fun ⟨α, x⟩ ↦ by
      fin_cases α; { simpa using congrFun ha₀ x }; { simpa using congrFun ha₁ x }
    have hT' : IsThreeTensorDecomp T r' s t (fun i ↦ a (i₀.succAbove i))
        (fun i ↦ b (i₀.succAbove i)) c d e f := isThreeTensorDecomp_iff.mpr fun p q w ↦ by
      rw [isThreeTensorDecomp_iff.mp hT p q w, Fin.sum_univ_succAbove _ i₀, hai₀ p,
        zero_mul, zero_add]
    exact (ih (by omega) hdiag hT').trans (by omega)
  · have ⟨x₀, hx₀⟩ : ∃ x₀ : X 0, a i₀ ⟨0, x₀⟩ ≠ 0 := by
      by_contra hall; push Not at hall; exact ha₀ (funext fun x ↦ by simp [hall x])
    let P : ((Σ α, X α) → K) →ₗ[K] ((Σ α, X α) → K) :=
      { toFun := fun g p ↦ (a i₀ ⟨0, x₀⟩)⁻¹ * g ⟨0, x₀⟩ * a i₀ p
        map_add' := fun _ _ ↦ by ext p; simp [Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by ext p; simp [Pi.smul_apply, smul_eq_mul]; ring }
    let Q := LinearMap.id - P; have hQa : Q (a i₀) = 0 := by ext p; simp [Q, P, inv_mul_cancel₀ hx₀]
    let PT (p q w) : K := P (fun p' ↦ T p' q w) p; let QT (p q w) : K := Q (fun p' ↦ T p' q w) p
    have hPT_vanish (α β γ : Fin 2) (hnot : ¬ (α = 0 ∧ β = 0 ∧ γ = 0))
        (x : X α) (y : Y β) (z : Z γ) : PT ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ = 0 := by
      by_cases hα : α = 0
      · subst hα; simp [PT, P,
          hdiag.apply_eq_zero (fun ⟨hb, hg⟩ ↦ hnot ⟨rfl, hb.symm, (hb.trans hg).symm⟩) x₀ y z]
      · obtain rfl : α = 1 := Fin.eq_one_of_ne_zero α hα
        simp [PT, P, show a i₀ ⟨1, x⟩ = 0 by simpa using congrFun ha₁ x]
    have hQT_diag : IsThreeTensorBlockDiag QT := fun α β γ hne ↦ by
      ext x y z; rw [blockRestrict3_apply, Pi.zero_apply]
      change T ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ - PT ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩ = 0
      rw [hdiag.apply_eq_zero hne x y z,
        hPT_vanish α β γ (fun ⟨h1, h2, h3⟩ ↦ hne ⟨h1.trans h2.symm, h2.trans h3.symm⟩) x y z,
        sub_zero]
    have hQT_decomp : IsThreeTensorDecomp QT r' s t (fun i ↦ Q (a (i₀.succAbove i)))
        (fun i ↦ b (i₀.succAbove i)) c (fun j p w ↦ Q (fun p' ↦ d j p' w) p)
        e (fun k p q ↦ Q (fun p' ↦ f k p' q) p) := isThreeTensorDecomp_iff.mpr fun p q w ↦ by
      let ev : ((Σ α, X α) → K) →ₗ[K] K := (LinearMap.proj p).comp Q
      have hev := congrArg ev (show (fun p' ↦ T p' q w) = (∑ i, b i q w • a i) +
          (∑ j, c j q • fun p' ↦ d j p' w) + ∑ k, e k w • fun p' ↦ f k p' q by
        ext p'; simp [isThreeTensorDecomp_iff.mp hT p' q w, mul_comm])
      simp only [ev, LinearMap.comp_apply, LinearMap.proj_apply, map_add, map_sum, map_smul,
        smul_eq_mul] at hev
      rw [show QT p q w = _ from hev, Fin.sum_univ_succAbove _ i₀, hQa, Pi.zero_apply,
        mul_zero, zero_add]; simp [mul_comm]
    have hih : BlockDiagBound QT (r' + s + t) := ih (by omega) hQT_diag hQT_decomp
    have _ := finite_threeSlotFamily (X 0) (Y 0) (Z 0)
    have hPT_le : coordSliceRank K (threeSlotFamily (X 0) (Y 0) (Z 0))
        (threeTensorEquiv K (X 0) (Y 0) (Z 0) (blockRestrict3 0 0 0 PT)) ≤ 1 := by
      rw [coordSliceRank_le_iff, hasCoordSliceRankAtMost_threeTensorEquiv_iff]
      exact ⟨1, 0, 0, by omega, fun _ ↦ blockRestrict1 0 (a i₀),
        fun _ y z ↦ (a i₀ ⟨0, x₀⟩)⁻¹ * T ⟨0, x₀⟩ ⟨0, y⟩ ⟨0, z⟩,
        Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun x y z ↦ by simp [PT, P]; ring⟩
    have h0_le : coordSliceRank K (threeSlotFamily (X 0) (Y 0) (Z 0))
        (threeTensorEquiv K (X 0) (Y 0) (Z 0) (blockRestrict3 0 0 0 T)) ≤ 1 + coordSliceRank K
          (threeSlotFamily (X 0) (Y 0) (Z 0))
          (threeTensorEquiv K (X 0) (Y 0) (Z 0) (blockRestrict3 0 0 0 QT)) := by
      rw [show blockRestrict3 0 0 0 T = blockRestrict3 0 0 0 PT + blockRestrict3 0 0 0 QT by
        ext; simp [PT, QT, Q, Pi.add_apply], map_add]
      exact (coordSliceRank_add_le _ _).trans (Nat.add_le_add_right hPT_le _)
    dsimp only [BlockDiagBound] at hih ⊢
    rw [show blockRestrict3 1 1 1 T = blockRestrict3 1 1 1 QT by
      ext x y z; rw [blockRestrict3_apply, blockRestrict3_apply]
      exact (sub_eq_self.mpr (hPT_vanish 1 1 1 (by decide) x y z)).symm]; omega
private lemma step_zero_any_block {K : Type*} [Field K] {X Y Z : Fin 2 → Type u}
    [∀ α, Finite (X α)] [∀ β, Finite (Y β)] [∀ γ, Finite (Z γ)]
    {T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K} {r s t : ℕ} {a b c d e f}
    (hdiag : IsThreeTensorBlockDiag T) (hT : IsThreeTensorDecomp T r s t a b c d e f)
    (α : Fin 2) (i₀ : Fin r) (hzero : blockRestrict1 α (a i₀) = 0)
    (ih : ∀ {U V W : Fin 2 → Type u} [∀ α', Finite (U α')] [∀ β', Finite (V β')]
      [∀ γ', Finite (W γ')] {T' : (Σ α', U α') → (Σ β', V β') → (Σ γ', W γ') → K}
      {r' s' t' a' b' c' d' e' f'}, r' + s' + t' < r + s + t → IsThreeTensorBlockDiag T' →
      IsThreeTensorDecomp T' r' s' t' a' b' c' d' e' f' → BlockDiagBound T' (r' + s' + t')) :
    BlockDiagBound T (r + s + t) := by
  by_cases hα : α = 0
  · subst hα; have _ := finite_pairFamily (X 1) (X 0); have _ := finite_pairFamily (Y 1) (Y 0)
    have _ := finite_pairFamily (Z 1) (Z 0)
    let Tf : (Σ α', flipTwo X α') → (Σ β', flipTwo Y β') → (Σ γ', flipTwo Z γ') → K :=
      fun x y z ↦ T (flipSigma x) (flipSigma y) (flipSigma z)
    have hTf_diag : IsThreeTensorBlockDiag Tf := fun α' β' γ' hne ↦ by
      fin_cases α' <;> fin_cases β' <;> fin_cases γ' <;> first | exact absurd ⟨rfl, rfl⟩ hne |
        (ext x y z; simpa [Tf, flipSigma] using hdiag.apply_eq_zero (by decide) x y z)
    have hTf_dec : IsThreeTensorDecomp Tf r s t
        (fun i x ↦ a i (flipSigma x)) (fun i y z ↦ b i (flipSigma y) (flipSigma z))
        (fun j y ↦ c j (flipSigma y)) (fun j x z ↦ d j (flipSigma x) (flipSigma z))
        (fun k z ↦ e k (flipSigma z)) (fun k x y ↦ f k (flipSigma x) (flipSigma y)) :=
      isThreeTensorDecomp_iff.mpr fun x y z ↦
        isThreeTensorDecomp_iff.mp hT (flipSigma x) (flipSigma y) (flipSigma z)
    have hb1 : blockRestrict1 1 (fun x : Σ α', flipTwo X α' ↦ a i₀ (flipSigma x)) = 0 := by
      ext x; simpa [flipSigma] using congrFun hzero x
    dsimp only [BlockDiagBound]; rw [add_comm,
      ← show blockRestrict3 0 0 0 Tf = blockRestrict3 1 1 1 T by ext; simp [Tf, flipSigma],
      ← show blockRestrict3 1 1 1 Tf = blockRestrict3 0 0 0 T by ext; simp [Tf, flipSigma]]
    exact step_projection_X hTf_diag hTf_dec i₀ hb1 fun hrlt hd' hdec' ↦ ih hrlt hd' hdec'
  · obtain rfl : α = 1 := Fin.eq_one_of_ne_zero α hα
    exact step_projection_X hdiag hT i₀ hzero fun hrlt hd' hdec' ↦ ih hrlt hd' hdec'
/-- **Inductive block-diagonal 3-tensor slice-rank bound (`main.tex:480–488`)**: for any
block-diagonal 3-tensor `T` admitting an `(r, s, t)` decomposition, the coordinate slice ranks of
its diagonal blocks satisfy $\sigma(T^{000}) + \sigma(T^{111}) \le r + s + t$. -/
theorem coordSliceRank_blockRestrict3_add_le_of_isThreeTensorDecomp {K : Type*} [Field K]
    {X Y Z : Fin 2 → Type u} [∀ α, Finite (X α)] [∀ β, Finite (Y β)] [∀ γ, Finite (Z γ)]
    {T : (Σ α, X α) → (Σ β, Y β) → (Σ γ, Z γ) → K} {r s t : ℕ}
    {a : Fin r → (Σ α, X α) → K} {b : Fin r → (Σ β, Y β) → (Σ γ, Z γ) → K}
    {c : Fin s → (Σ β, Y β) → K} {d : Fin s → (Σ α, X α) → (Σ γ, Z γ) → K}
    {e : Fin t → (Σ γ, Z γ) → K} {f : Fin t → (Σ α, X α) → (Σ β, Y β) → K}
    (hdiag : IsThreeTensorBlockDiag T) (hT : IsThreeTensorDecomp T r s t a b c d e f) :
    coordSliceRank K (threeSlotFamily (X 0) (Y 0) (Z 0))
        (threeTensorEquiv K (X 0) (Y 0) (Z 0) (blockRestrict3 0 0 0 T)) +
      coordSliceRank K (threeSlotFamily (X 1) (Y 1) (Z 1))
        (threeTensorEquiv K (X 1) (Y 1) (Z 1) (blockRestrict3 1 1 1 T)) ≤ r + s + t := by
  classical
  change BlockDiagBound T (r + s + t); generalize hN : r + s + t = N
  induction N using Nat.strong_induction_on generalizing X Y Z T r s t a b c d e f with
  | ind N ih =>
    subst hN; obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁, hT₁, hli_a, hli_c, hli_e, -, -, -⟩ :=
      exists_normalForm_threeTensorDecomp hT
    by_cases ha_all : ∀ α i, blockRestrict1 α (a₁ i) ≠ 0
    · by_cases hc_all : ∀ β j, blockRestrict1 β (c₁ j) ≠ 0
      · by_cases he_all : ∀ γ k, blockRestrict1 γ (e₁ k) ≠ 0
        · exact coordSliceRank_add_le_of_extremeCase hT₁ hdiag hli_a hli_c hli_e
            ha_all hc_all he_all
        · push Not at he_all; obtain ⟨γ₀, k₀, hk₀⟩ := he_all
          let T_xz : (Σ γ, Z γ) → (Σ β, Y β) → (Σ α, X α) → K := fun w q p ↦ T p q w
          have hdiag_xz : IsThreeTensorBlockDiag T_xz := fun _ _ _ hne ↦ by
            ext z y x
            simpa [T_xz] using hdiag.apply_eq_zero (fun ⟨h1, h2⟩ ↦ hne ⟨h2.symm, h1.symm⟩) x y z
          have hdec_xz : IsThreeTensorDecomp T_xz t s r e₁ (fun k q p ↦ f₁ k p q)
              c₁ (fun j w p ↦ d₁ j p w) a₁ (fun i w q ↦ b₁ i q w) :=
            isThreeTensorDecomp_iff.mpr fun w q p ↦ by
              dsimp only [T_xz]; rw [isThreeTensorDecomp_iff.mp hT₁ p q w]; ring
          have hr_xz (δ) : (fun z y x ↦ blockRestrict3 δ δ δ T x y z) =
              blockRestrict3 δ δ δ T_xz := by ext; simp [T_xz]
          dsimp only [BlockDiagBound]; rw [← coordSliceRank_swapXZ (blockRestrict3 0 0 0 T),
            ← coordSliceRank_swapXZ (blockRestrict3 1 1 1 T), hr_xz 0, hr_xz 1]
          exact (step_zero_any_block hdiag_xz hdec_xz γ₀ k₀ hk₀
            fun hrlt hd' hdec' ↦ ih _ (by omega) hd' hdec' rfl).trans (by omega)
      · push Not at hc_all; obtain ⟨β₀, j₀, hj₀⟩ := hc_all
        let T_xy : (Σ β, Y β) → (Σ α, X α) → (Σ γ, Z γ) → K := fun q p w ↦ T p q w
        have hdiag_xy : IsThreeTensorBlockDiag T_xy := fun _ _ _ hne ↦ by
          ext y x z
          simpa [T_xy] using hdiag.apply_eq_zero (fun ⟨h1, h2⟩ ↦ hne ⟨h1.symm, h1.trans h2⟩) x y z
        have hdec_xy : IsThreeTensorDecomp T_xy s r t c₁ d₁ a₁ b₁ e₁ (fun k q p ↦ f₁ k p q) :=
          isThreeTensorDecomp_iff.mpr fun q p w ↦ by
            dsimp only [T_xy]; rw [isThreeTensorDecomp_iff.mp hT₁ p q w]; ring
        have hr_xy (δ) : (fun y x z ↦ blockRestrict3 δ δ δ T x y z) =
            blockRestrict3 δ δ δ T_xy := by ext; simp [T_xy]
        dsimp only [BlockDiagBound]; rw [← coordSliceRank_swapXY (blockRestrict3 0 0 0 T),
          ← coordSliceRank_swapXY (blockRestrict3 1 1 1 T), hr_xy 0, hr_xy 1]
        exact (step_zero_any_block hdiag_xy hdec_xy β₀ j₀ hj₀
          fun hrlt hd' hdec' ↦ ih _ (by omega) hd' hdec' rfl).trans (by omega)
    · push Not at ha_all; obtain ⟨α₀, i₀, hi₀⟩ := ha_all
      exact step_zero_any_block hdiag hT₁ α₀ i₀ hi₀ fun hrlt hd' hdec' ↦ ih _ hrlt hd' hdec' rfl
private lemma hasCoordSliceRankAtMost_comp_equiv {R ι : Type*} [CommSemiring R]
    {A B : ι → Type*} (φ : ∀ i, A i ≃ B i) {m : ℕ} {G : (∀ i, B i) → R}
    (hG : HasCoordSliceRankAtMost R B m G) :
    HasCoordSliceRankAtMost R A m (fun p ↦ G fun i ↦ φ i (p i)) := by
  rcases hasCoordSliceRankAtMost_iff.mp hG with ⟨idx, u, v, rfl⟩
  exact hasCoordSliceRankAtMost_iff.mpr
    ⟨idx, fun a x ↦ u a (φ (idx a) x), fun a w ↦ v a (fun j ↦ φ j.1 (w j)), rfl⟩
private def threeSlotSigmaEquivSum (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type u) : ∀ i : Fin 3,
    threeSlotFamily (Σ α, pairFamily X₁ X₂ α) (Σ β, pairFamily Y₁ Y₂ β)
      (Σ γ, pairFamily Z₁ Z₂ γ) i ≃ threeSlotFamily X₁ Y₁ Z₁ i ⊕ threeSlotFamily X₂ Y₂ Z₂ i
  | ⟨0, _⟩ => finTwoSigmaEquivSum _ | ⟨1, _⟩ => finTwoSigmaEquivSum _
  | ⟨2, _⟩ => finTwoSigmaEquivSum _
private def mapThreeTuple {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type u} (p : Σ α, pairFamily X₁ X₂ α)
    (q : Σ β, pairFamily Y₁ Y₂ β) (w : Σ γ, pairFamily Z₁ Z₂ γ) :
    ∀ i : Fin 3, threeSlotFamily X₁ Y₁ Z₁ i ⊕ threeSlotFamily X₂ Y₂ Z₂ i
  | ⟨0, _⟩ => finTwoSigmaEquivSum _ p | ⟨1, _⟩ => finTwoSigmaEquivSum _ q
  | ⟨2, _⟩ => finTwoSigmaEquivSum _ w
/-- **Alternative proof of Theorem `\ref{main}` for 3-tensors (`main.tex:399–488`)**: for any field
`K`, finite coordinate sets `X₁, X₂, Y₁, Y₂, Z₁, Z₂`, and coordinate 3-tensors `T₁` and `T₂`,
`coordSliceRank` is additive on `coordDirectSum T₁ T₂`, proved strictly via Section 3's inductive
direct-sum decomposition analysis. -/
theorem coordSliceRank_coordDirectSum_threeTensor_alt {K : Type*} [Field K]
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type u} [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    [Finite Z₁] [Finite Z₂] (T₁ : (∀ i : Fin 3, threeSlotFamily X₁ Y₁ Z₁ i) → K)
    (T₂ : (∀ i : Fin 3, threeSlotFamily X₂ Y₂ Z₂ i) → K) :
    coordSliceRank K (fun i : Fin 3 ↦ threeSlotFamily X₁ Y₁ Z₁ i ⊕ threeSlotFamily X₂ Y₂ Z₂ i)
        (coordDirectSum T₁ T₂) = coordSliceRank K (threeSlotFamily X₁ Y₁ Z₁) T₁ +
        coordSliceRank K (threeSlotFamily X₂ Y₂ Z₂) T₂ := by
  have _ := finite_threeSlotFamily X₁ Y₁ Z₁; have _ := finite_threeSlotFamily X₂ Y₂ Z₂
  have _ : ∀ i, Finite (threeSlotFamily X₁ Y₁ Z₁ i ⊕ threeSlotFamily X₂ Y₂ Z₂ i) :=
    fun _ ↦ inferInstance
  refine le_antisymm ?_ ?_
  · rw [coordSliceRank_coordDirectSum_eq_sliceRank_tensorDirectSum]
    exact (sliceRank_tensorDirectSum_le _ _).trans (by simp)
  · have _ := finite_pairFamily X₁ X₂; have _ := finite_pairFamily Y₁ Y₂
    have _ := finite_pairFamily Z₁ Z₂
    let X' := pairFamily X₁ X₂; let Y' := pairFamily Y₁ Y₂; let Z' := pairFamily Z₁ Z₂
    let φ := threeSlotSigmaEquivSum X₁ X₂ Y₁ Y₂ Z₁ Z₂
    let E := threeTensorEquiv K (Σ α, X' α) (Σ β, Y' β) (Σ γ, Z' γ)
    let F : (∀ i, threeSlotFamily (Σ α, X' α) (Σ β, Y' β) (Σ γ, Z' γ) i) → K :=
      fun p ↦ coordDirectSum T₁ T₂ fun i ↦ φ i (p i)
    let T := E.symm F
    have hm_pull : HasCoordSliceRankAtMost K _ (coordSliceRank K _ (coordDirectSum T₁ T₂)) (E T) :=
      (E.apply_symm_apply F).symm ▸
        hasCoordSliceRankAtMost_comp_equiv φ (coordSliceRank_le_iff.mp le_rfl)
    obtain ⟨r, s, t, hrst, a, b, c, d, e, f, hT_dec⟩ :=
      hasCoordSliceRankAtMost_threeTensorEquiv_iff.mp hm_pull
    have hT_eval (p : Σ α, X' α) (q : Σ β, Y' β) (w : Σ γ, Z' γ) :
        T p q w = coordDirectSum T₁ T₂ (mapThreeTuple p q w) :=
      (threeTensorEquiv_symm_apply K F p q w).trans (congrArg (coordDirectSum T₁ T₂)
        (funext fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | _ | _ <;> first | rfl | omega))
    have hdiag : IsThreeTensorBlockDiag T := fun α β γ hne ↦ by
      ext x y z; rw [blockRestrict3_apply, Pi.zero_apply, hT_eval ⟨α, x⟩ ⟨β, y⟩ ⟨γ, z⟩]
      fin_cases α <;> fin_cases β <;> fin_cases γ <;> first
        | exact absurd ⟨rfl, rfl⟩ hne
        | exact coordDirectSum_eq_zero_of_mixed T₁ T₂ (i₁ := 0) (i₂ := 1)
            (finTwoSigmaEquivSum_zero x) (finTwoSigmaEquivSum_one y)
        | exact coordDirectSum_eq_zero_of_mixed T₁ T₂ (i₁ := 0) (i₂ := 2)
            (finTwoSigmaEquivSum_zero x) (finTwoSigmaEquivSum_one z)
        | exact coordDirectSum_eq_zero_of_mixed T₁ T₂ (i₁ := 1) (i₂ := 0)
            (finTwoSigmaEquivSum_zero y) (finTwoSigmaEquivSum_one x)
        | exact coordDirectSum_eq_zero_of_mixed T₁ T₂ (i₁ := 2) (i₂ := 0)
            (finTwoSigmaEquivSum_zero z) (finTwoSigmaEquivSum_one x)
    have h000 : threeTensorEquiv K (X' 0) (Y' 0) (Z' 0) (blockRestrict3 0 0 0 T) = T₁ := by
      ext p; rw [threeTensorEquiv_apply]; let x : X' 0 := p 0; let y : Y' 0 := p 1
      let z : Z' 0 := p 2; change blockRestrict3 0 0 0 T x y z = T₁ p
      rw [blockRestrict3_apply, hT_eval ⟨0, x⟩ ⟨0, y⟩ ⟨0, z⟩, show mapThreeTuple ⟨0, x⟩ ⟨0, y⟩
        ⟨0, z⟩ = fun i ↦ Sum.inl (p i) from funext fun ⟨k, hk⟩ ↦ by
          rcases k with _ | _ | _ | _; { exact finTwoSigmaEquivSum_zero x }
          { exact finTwoSigmaEquivSum_zero y }; { exact finTwoSigmaEquivSum_zero z }; omega]
      exact coordDirectSum_inl T₁ T₂ p
    have h111 : threeTensorEquiv K (X' 1) (Y' 1) (Z' 1) (blockRestrict3 1 1 1 T) = T₂ := by
      ext p; rw [threeTensorEquiv_apply]; let x : X' 1 := p 0; let y : Y' 1 := p 1
      let z : Z' 1 := p 2; change blockRestrict3 1 1 1 T x y z = T₂ p
      rw [blockRestrict3_apply, hT_eval ⟨1, x⟩ ⟨1, y⟩ ⟨1, z⟩, show mapThreeTuple ⟨1, x⟩ ⟨1, y⟩
        ⟨1, z⟩ = fun i ↦ Sum.inr (p i) from funext fun ⟨k, hk⟩ ↦ by
          rcases k with _ | _ | _ | _; { exact finTwoSigmaEquivSum_one x }
          { exact finTwoSigmaEquivSum_one y }; { exact finTwoSigmaEquivSum_one z }; omega]
      exact coordDirectSum_inr T₁ T₂ p
    have hbound := coordSliceRank_blockRestrict3_add_le_of_isThreeTensorDecomp hdiag
      (isThreeTensorDecomp_iff.mpr hT_dec)
    rw [h000, h111] at hbound; exact hbound.trans hrst
end InductiveProjectionProof
end Papers.arxiv_2105_08394
end
