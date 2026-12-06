module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11454.RealQuantum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tomographic Properties of Real Quantum Theory

This module establishes the operational properties of `realQuantumGPT` from Section 2
(`main.tex:109-140`) of Ciarán M. Gilligan-Lee, *"Computation in a general physical setting"*
(`arXiv:2108.11454`):

## Main results

* `Papers.arxiv_2108_11454.realQuantumGPT_isCausal`: causality (Definition 1).
* `Papers.arxiv_2108_11454.realQuantumGPT_not_stateTomographicLocal`: failure of state
  tomographic locality (Definition 2).
* `Papers.arxiv_2108_11454.realQuantumGPT_not_transfTomographicLocal`: failure of
  transformation tomographic locality (Definition 3).
* `Papers.arxiv_2108_11454.realQuantumGPT_satisfiesTwoLocalTomography`: Hardy–Wootters
  `2`-local tomography (Definition 4) for arbitrary `N`-rebit composites.
-/

public section

namespace Papers.arxiv_2108_11454

open scoped Matrix Kronecker BigOperators

/-! ### Part 4: Causality, Failure of Tomographic Locality, and `2`-Local Tomography -/

private theorem posSemidef_transpose {α : Type} {M : Matrix α α ℝ} (hM : M.PosSemidef) :
    Mᵀ = M := by
  ext i j
  have h := congrArg (fun A => A i j) hM.1.eq
  simpa [Matrix.conjTranspose_apply] using h

private theorem posSemidef_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {M : Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ} (hM : M.PosSemidef) :
    (h ▸ M).PosSemidef := by
  subst h; exact hM

private theorem one_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    h ▸ (1 : Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ) = 1 := by
  subst h; rfl

private theorem realQuantumMatOfEffVec_nil :
    realQuantumMatOfEffVec (N := 0) (fun _ => 1) = 1 := by
  rw [realQuantumMatOfEffVec_eq_sum]
  ext x y
  simp [Finset.sum_const, Finset.card_univ, card_evenJWord_zero, rebitTensorMat_apply,
    Matrix.one_apply, show x = y from funext fun i => i.elim0]

private theorem realQuantumMatOfStateVec_nil :
    realQuantumMatOfStateVec (N := 0) (fun _ => 1) = 1 := by
  rw [realQuantumMatOfStateVec_eq_sum]
  ext x y
  simp [Finset.sum_const, Finset.card_univ, card_evenJWord_zero, rebitTensorMat_apply,
    Matrix.one_apply, show x = y from funext fun i => i.elim0]

/-- **Causality of real quantum theory (`main.tex:91, 109`)**: for every `N`-rebit composite,
the identity matrix `I` gives the unique deterministic effect. -/
theorem realQuantumGPT_isCausal : realQuantumGPT.IsCausal := by
  intro As
  refine ⟨realQuantumEffVec 1, ?_, ?_⟩
  · refine ⟨fun _ => 1, ⟨fun _ => ⟨Matrix.PosSemidef.one, ?_⟩, ?_⟩, fun _ => rfl⟩
    · rw [sub_self]
      exact Matrix.PosSemidef.zero
    · simp
  · rintro u ⟨Es, ⟨_, hsum⟩, hu⟩
    have h0 : Es 0 = 1 := by simpa using hsum
    have hu0 : u = realQuantumEffVec (Es 0) := hu 0
    rw [hu0, h0]

/-- Equivalence `(Fin 2 → Fin 2) ≃ Fin 2 × Fin 2` for comparing two-rebit matrix models. -/
private def fin2FunEquivPair : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1)
  invFun p i := if i.val = 0 then p.1 else p.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    cases p
    rfl

private theorem bellPhiPlus_posSemidef : bellPhiPlus.PosSemidef := by
  have hidem : bellPhiPlusᴴ * bellPhiPlus = bellPhiPlus := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [bellPhiPlus_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  rw [← hidem]
  exact Matrix.posSemidef_conjTranspose_mul_self bellPhiPlus

private theorem bellPsiMinus_posSemidef : bellPsiMinus.PosSemidef := by
  have hidem : bellPsiMinusᴴ * bellPsiMinus = bellPsiMinus := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [bellPsiMinus_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  rw [← hidem]
  exact Matrix.posSemidef_conjTranspose_mul_self bellPsiMinus

private theorem bellPhiPlus_isRealState :
    IsRealQuantumState (bellPhiPlus.submatrix fin2FunEquivPair fin2FunEquivPair) := by
  refine ⟨bellPhiPlus_posSemidef.submatrix fin2FunEquivPair, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv fin2FunEquivPair _ (fun p => bellPhiPlus p p) (fun _ => rfl)]
  simp only [bellPhiPlus_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

private theorem rebitT1_bell_isRealState :
    IsRealQuantumState ((rebitT1TensorId bellPhiPlus).submatrix
      fin2FunEquivPair fin2FunEquivPair) := by
  rw [rebitT1TensorId_bellPhiPlus]
  refine ⟨(bellPhiPlus_posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      (bellPsiMinus_posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)) |>.submatrix
      fin2FunEquivPair, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv fin2FunEquivPair _ (fun p =>
    ((1 / 2 : ℝ) • bellPhiPlus + (1 / 2 : ℝ) • bellPsiMinus) p p) (fun _ => rfl)]
  simp only [bellPhiPlus_apply, bellPsiMinus_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num

private theorem rebitT2_bell_isRealState :
    IsRealQuantumState ((rebitT2TensorId bellPhiPlus).submatrix
      fin2FunEquivPair fin2FunEquivPair) := by
  rw [rebitT2TensorId_bellPhiPlus]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.kronecker Matrix.PosSemidef.one
  refine ⟨(h1.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).submatrix fin2FunEquivPair, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv fin2FunEquivPair _ (fun p =>
    ((1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) p p)
    (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  norm_num

private theorem fin1FunEquiv_trace_submatrix {A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} :
    (A.submatrix fin2FunEquivPair fin2FunEquivPair *
      B.submatrix fin2FunEquivPair fin2FunEquivPair).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv fin2FunEquivPair _ _ fun x => ?_
  exact Fintype.sum_equiv fin2FunEquivPair _ _ fun y => rfl

/-- **Violation of state tomographic locality in real quantum theory (`main.tex:127-140`)**:
`(T₁ ⊗ I)(|φ⁺⟩⟨φ⁺|)` and `(T₂ ⊗ I)(|φ⁺⟩⟨φ⁺|)` are distinct two-rebit states that yield
identical statistics under every local product measurement. -/
theorem realQuantumGPT_not_stateTomographicLocal :
    ¬ realQuantumGPT.SatisfiesStateTomographicLocality := by
  intro hloc
  let As : List realQuantumGPT.Sys := [(), ()]
  let ρ₁ := (rebitT1TensorId bellPhiPlus).submatrix fin2FunEquivPair fin2FunEquivPair
  let ρ₂ := (rebitT2TensorId bellPhiPlus).submatrix fin2FunEquivPair fin2FunEquivPair
  have hρ₁ : IsRealQuantumState ρ₁ := rebitT1_bell_isRealState
  have hρ₂ : IsRealQuantumState ρ₂ := rebitT2_bell_isRealState
  have hne_mat : ρ₁ ≠ ρ₂ := by
    intro heq
    have hpair : rebitT1TensorId bellPhiPlus = rebitT2TensorId bellPhiPlus := by
      ext p q
      have h := congrArg (fun M => M (fin2FunEquivPair.symm p) (fin2FunEquivPair.symm q)) heq
      simpa [ρ₁, ρ₂] using h
    have hdiff : ((1 / 4 : ℝ) • (skewJ ⊗ₖ skewJ)) (0, 0) (1, 1) = 0 := by
      rw [← rebit_global_diff_eq, hpair, sub_self]
      rfl
    simp [skewJ_apply, Matrix.kroneckerMap_apply] at hdiff
  have heq_vec : realQuantumStateVec ρ₁ = realQuantumStateVec ρ₂ := by
    refine hloc As (realQuantumStateVec ρ₁) (realQuantumStateVec ρ₂)
      ⟨ρ₁, hρ₁, rfl⟩ ⟨ρ₂, hρ₂, rfl⟩ fun ms es hes _ _ r => ?_
    rcases hes ⟨0, by decide⟩ with ⟨E₀, hE₀, hmeas₀⟩
    rcases hes ⟨1, by decide⟩ with ⟨E₁, hE₁, hmeas₁⟩
    let p := finProdFinEquiv.symm r
    let q := finProdFinEquiv.symm p.2
    let eA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b =>
      E₀ p.1 (fun _ => a) (fun _ => b)
    let eB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b =>
      E₁ q.1 (fun _ => a) (fun _ => b)
    have hA_symm : eAᵀ = eA := by
      ext a b
      have h := congrArg (fun M => M (fun _ => a) (fun _ => b))
        (posSemidef_transpose (hE₀.1 p.1).1)
      simpa [eA] using h
    have hB_symm : eBᵀ = eB := by
      ext a b
      have h := congrArg (fun M => M (fun _ => a) (fun _ => b))
        (posSemidef_transpose (hE₁.1 q.1).1)
      simpa [eB] using h
    have hM_eq : realQuantumGPT.localProductMeas As ms es r =
        realQuantumEffVec ((eA ⊗ₖ eB).submatrix fin2FunEquivPair fin2FunEquivPair) := by
      change realQuantumGPT.parEff (As := [()]) (Bs := [()]) (es ⟨0, by decide⟩ p.1)
          (realQuantumGPT.parEff (As := [()]) (Bs := []) (es ⟨1, by decide⟩ q.1) (fun _ => 1)) = _
      have hmeas_one : realQuantumGPT.parEff (As := [()]) (Bs := [])
          (es ⟨1, by decide⟩ q.1) (fun _ => 1) = realQuantumEffVec (E₁ q.1) := by
        rw [hmeas₁]
        refine (realQuantumGPT_parEff (As := [()]) (Bs := []) (realQuantumEffVec (E₁ q.1))
          (fun _ => 1)).trans ?_
        dsimp only
        rw [realQuantumMatOfEffVec_effVec (posSemidef_transpose (hE₁.1 q.1).1)]
        change realQuantumEffVec (rebitMatTensor (E₁ q.1)
            (realQuantumMatOfEffVec (N := 0) (fun _ => 1))) = realQuantumEffVec (E₁ q.1)
        rw [realQuantumMatOfEffVec_nil]
        congr 1
        ext x y
        change E₁ q.1 (fun i => x (Fin.castAdd 0 i)) (fun i => y (Fin.castAdd 0 i)) *
            (if (fun j : Fin 0 => x (Fin.natAdd 1 j)) =
                (fun j : Fin 0 => y (Fin.natAdd 1 j)) then 1 else 0) = E₁ q.1 x y
        rw [ite_eq_left_iff.mpr fun h => (h (funext fun i => i.elim0)).elim, mul_one]
        congr 1
      rw [hmeas_one, hmeas₀]
      refine (realQuantumGPT_parEff (As := [()]) (Bs := [()]) (realQuantumEffVec (E₀ p.1))
        (realQuantumEffVec (E₁ q.1))).trans ?_
      dsimp only
      rw [realQuantumMatOfEffVec_effVec (posSemidef_transpose (hE₀.1 p.1).1),
        realQuantumMatOfEffVec_effVec (posSemidef_transpose (hE₁.1 q.1).1)]
      congr 1
      ext x y
      simp only [rebitMatTensor_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        eA, eB, Matrix.of_apply, fin2FunEquivPair]
      congr 1
      · congr 1 <;> (funext i; fin_cases i; rfl)
      · congr 1 <;> (funext j; fin_cases j; rfl)
    rw [hM_eq]
    have hEF_symm : ((eA ⊗ₖ eB).submatrix fin2FunEquivPair fin2FunEquivPair)ᵀ =
        (eA ⊗ₖ eB).submatrix fin2FunEquivPair fin2FunEquivPair := by
      ext x y
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      have h1 := congrArg (fun M => M (fin2FunEquivPair x).1 (fin2FunEquivPair y).1) hA_symm
      have h2 := congrArg (fun M => M (fin2FunEquivPair x).2 (fin2FunEquivPair y).2) hB_symm
      simp only [Matrix.transpose_apply] at h1 h2
      rw [h1, h2]
    change dotProduct (realQuantumEffVec ((eA ⊗ₖ eB).submatrix fin2FunEquivPair fin2FunEquivPair))
        (realQuantumStateVec ρ₁) =
      dotProduct (realQuantumEffVec ((eA ⊗ₖ eB).submatrix fin2FunEquivPair fin2FunEquivPair))
        (realQuantumStateVec ρ₂)
    rw [dotProduct_realQuantumEffVec_stateVec hEF_symm (posSemidef_transpose hρ₁.1),
      dotProduct_realQuantumEffVec_stateVec hEF_symm (posSemidef_transpose hρ₂.1)]
    rw [fin1FunEquiv_trace_submatrix, fin1FunEquiv_trace_submatrix]
    have hzero := rebit_global_diff_trace_local_eq_zero hA_symm hB_symm
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm (rebitT1TensorId bellPhiPlus),
      Matrix.trace_mul_comm (rebitT2TensorId bellPhiPlus)] at hzero
    linarith
  have := congrArg realQuantumMatOfStateVec heq_vec
  rw [realQuantumMatOfStateVec_stateVec (posSemidef_transpose hρ₁.1),
    realQuantumMatOfStateVec_stateVec (posSemidef_transpose hρ₂.1)] at this
  exact hne_mat this

private theorem rebitT1TensorId_preserves_posSemidef
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hρ : ρ.PosSemidef) :
    (rebitT1TensorId ρ).PosSemidef := by
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := skewJ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hU : skewJᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) = Uᴴ := by
    ext p q
    simp [U, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  change ((1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • (U * ρ * (skewJᵀ ⊗ₖ 1))).PosSemidef
  rw [hU]
  exact (hρ.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
    ((hρ.mul_mul_conjTranspose_same U).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))

private theorem rebitT1TensorId_trace (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    (rebitT1TensorId ρ).trace = ρ.trace := by
  rw [rebitT1TensorId_eq_conj, skewJ_transpose]
  simp [skewJ_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem rebitT2TensorId_preserves_posSemidef
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hρ : ρ.PosSemidef) :
    (rebitT2TensorId ρ).PosSemidef := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    ρ.submatrix (fun i => (0, i)) (fun i => (0, i)) +
    ρ.submatrix (fun i => (1, i)) (fun i => (1, i))
  have hP : P.PosSemidef := (hρ.submatrix _).add (hρ.submatrix _)
  have heq : rebitT2TensorId ρ = (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ P) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;>
      simp [rebitT2TensorId_apply, P, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
  rw [heq]
  exact (Matrix.PosSemidef.one.kronecker hP).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private theorem rebitT2TensorId_trace (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    (rebitT2TensorId ρ).trace = ρ.trace := by
  simp [rebitT2TensorId_apply, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- Matrix representation of a real linear map `Φ` on two-rebit symmetric matrices in
`EvenJWord 2` state coordinates. -/
private noncomputable def twoRebitOpMatrix
    (Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin (Fintype.card (EvenJWord 2))) (Fin (Fintype.card (EvenJWord 2))) ℝ :=
  Matrix.of fun i j =>
    realQuantumStateVec ((Φ ((rebitTensorMat ((evenJEquiv 2).symm j).1).submatrix
      fin2FunEquivPair.symm fin2FunEquivPair.symm)).submatrix
      fin2FunEquivPair fin2FunEquivPair) i

private theorem twoRebitOpMatrix_mulVec
    (Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hadd : ∀ A B, Φ (A + B) = Φ A + Φ B)
    (hsmul : ∀ (c : ℝ) A, Φ (c • A) = c • Φ A)
    (v : Fin (Fintype.card (EvenJWord 2)) → ℝ) :
    (twoRebitOpMatrix Φ).mulVec v =
      realQuantumStateVec ((Φ ((realQuantumMatOfStateVec v).submatrix
        fin2FunEquivPair.symm fin2FunEquivPair.symm)).submatrix
        fin2FunEquivPair fin2FunEquivPair) := by
  have hΦsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      Φ (∑ k ∈ s, f k) = ∑ k ∈ s, Φ (f k) := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : Φ 0 = 0 := by
        have := hsmul 0 0
        simpa using this
      simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  funext i
  simp only [Matrix.mulVec, dotProduct, twoRebitOpMatrix, Matrix.of_apply,
    realQuantumStateVec_apply, realQuantumMatOfStateVec_eq_sum]
  have hsub : (∑ k : Fin (Fintype.card (EvenJWord 2)),
      v k • rebitTensorMat ((evenJEquiv 2).symm k).1).submatrix
        fin2FunEquivPair.symm fin2FunEquivPair.symm =
      ∑ k : Fin (Fintype.card (EvenJWord 2)),
        v k • (rebitTensorMat ((evenJEquiv 2).symm k).1).submatrix
          fin2FunEquivPair.symm fin2FunEquivPair.symm := by
    ext p q
    simp [Matrix.sum_apply]
  rw [hsub, hΦsum]
  simp_rw [hsmul]
  have hsub2 : (∑ k : Fin (Fintype.card (EvenJWord 2)),
      v k • Φ ((rebitTensorMat ((evenJEquiv 2).symm k).1).submatrix
        fin2FunEquivPair.symm fin2FunEquivPair.symm)).submatrix
        fin2FunEquivPair fin2FunEquivPair =
      ∑ k : Fin (Fintype.card (EvenJWord 2)),
        v k • (Φ ((rebitTensorMat ((evenJEquiv 2).symm k).1).submatrix
          fin2FunEquivPair.symm fin2FunEquivPair.symm)).submatrix
          fin2FunEquivPair fin2FunEquivPair := by
    ext x y
    simp [Matrix.sum_apply]
  rw [hsub2, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

private theorem twoRebitOpMatrix_rebitT1_mulVec
    (v : Fin (Fintype.card (EvenJWord 2)) → ℝ) :
    (twoRebitOpMatrix rebitT1TensorId).mulVec v =
      realQuantumStateVec ((rebitT1TensorId ((realQuantumMatOfStateVec v).submatrix
        fin2FunEquivPair.symm fin2FunEquivPair.symm)).submatrix
        fin2FunEquivPair fin2FunEquivPair) :=
  twoRebitOpMatrix_mulVec rebitT1TensorId rebitT1TensorId_add rebitT1TensorId_smul v

private theorem twoRebitOpMatrix_rebitT2_mulVec
    (v : Fin (Fintype.card (EvenJWord 2)) → ℝ) :
    (twoRebitOpMatrix rebitT2TensorId).mulVec v =
      realQuantumStateVec ((rebitT2TensorId ((realQuantumMatOfStateVec v).submatrix
        fin2FunEquivPair.symm fin2FunEquivPair.symm)).submatrix
        fin2FunEquivPair fin2FunEquivPair) :=
  twoRebitOpMatrix_mulVec rebitT2TensorId rebitT2TensorId_add rebitT2TensorId_smul v

private theorem twoRebitOpMatrix_rebitT1_mem_transfs :
    twoRebitOpMatrix rebitT1TensorId ∈ realQuantumGPT.Transfs [(), ()] [(), ()] := by
  rintro v ⟨ρ, hρ, rfl⟩
  rw [twoRebitOpMatrix_rebitT1_mulVec,
    realQuantumMatOfStateVec_stateVec (posSemidef_transpose hρ.1)]
  refine ⟨_, ⟨(rebitT1TensorId_preserves_posSemidef (hρ.1.submatrix _)).submatrix _, ?_⟩, rfl⟩
  have htr : ((rebitT1TensorId (ρ.submatrix fin2FunEquivPair.symm
      fin2FunEquivPair.symm)).submatrix fin2FunEquivPair fin2FunEquivPair).trace =
      (rebitT1TensorId (ρ.submatrix fin2FunEquivPair.symm fin2FunEquivPair.symm)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Fintype.sum_equiv fin2FunEquivPair _ _ fun _ => rfl
  rw [htr, rebitT1TensorId_trace]
  have htr2 : (ρ.submatrix fin2FunEquivPair.symm fin2FunEquivPair.symm).trace = ρ.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Fintype.sum_equiv fin2FunEquivPair.symm _ _ fun _ => rfl
  rw [htr2, hρ.2]

private theorem twoRebitOpMatrix_rebitT2_mem_transfs :
    twoRebitOpMatrix rebitT2TensorId ∈ realQuantumGPT.Transfs [(), ()] [(), ()] := by
  rintro v ⟨ρ, hρ, rfl⟩
  rw [twoRebitOpMatrix_rebitT2_mulVec,
    realQuantumMatOfStateVec_stateVec (posSemidef_transpose hρ.1)]
  refine ⟨_, ⟨(rebitT2TensorId_preserves_posSemidef (hρ.1.submatrix _)).submatrix _, ?_⟩, rfl⟩
  have htr : ((rebitT2TensorId (ρ.submatrix fin2FunEquivPair.symm
      fin2FunEquivPair.symm)).submatrix fin2FunEquivPair fin2FunEquivPair).trace =
      (rebitT2TensorId (ρ.submatrix fin2FunEquivPair.symm fin2FunEquivPair.symm)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Fintype.sum_equiv fin2FunEquivPair _ _ fun _ => rfl
  rw [htr, rebitT2TensorId_trace]
  have htr2 : (ρ.submatrix fin2FunEquivPair.symm fin2FunEquivPair.symm).trace = ρ.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Fintype.sum_equiv fin2FunEquivPair.symm _ _ fun _ => rfl
  rw [htr2, hρ.2]

private theorem twoRebitOpMatrix_rebitT1_ne_rebitT2 :
    twoRebitOpMatrix rebitT1TensorId ≠ twoRebitOpMatrix rebitT2TensorId := by
  intro heq
  let vBell := realQuantumStateVec (bellPhiPlus.submatrix fin2FunEquivPair fin2FunEquivPair)
  have hbell := congrArg (fun M => M.mulVec vBell) heq
  rw [twoRebitOpMatrix_rebitT1_mulVec, twoRebitOpMatrix_rebitT2_mulVec,
    realQuantumMatOfStateVec_stateVec (posSemidef_transpose bellPhiPlus_isRealState.1)] at hbell
  have hsub : (bellPhiPlus.submatrix fin2FunEquivPair fin2FunEquivPair).submatrix
      fin2FunEquivPair.symm fin2FunEquivPair.symm = bellPhiPlus := by
    ext p q; simp
  rw [hsub] at hbell
  have hmat := congrArg realQuantumMatOfStateVec hbell
  rw [realQuantumMatOfStateVec_stateVec (posSemidef_transpose rebitT1_bell_isRealState.1),
    realQuantumMatOfStateVec_stateVec (posSemidef_transpose rebitT2_bell_isRealState.1)] at hmat
  have hpair : rebitT1TensorId bellPhiPlus = rebitT2TensorId bellPhiPlus := by
    ext p q
    have h := congrArg (fun M => M (fin2FunEquivPair.symm p) (fin2FunEquivPair.symm q)) hmat
    simpa using h
  have hdiff : ((1 / 4 : ℝ) • (skewJ ⊗ₖ skewJ)) (0, 0) (1, 1) = 0 := by
    rw [← rebit_global_diff_eq, hpair, sub_self]; rfl
  simp [skewJ_apply, Matrix.kroneckerMap_apply] at hdiff

private theorem parState_two_rebit
    (σ₀ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ) (hσ₀ : IsRealQuantumState σ₀)
    (σ₁ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ) (hσ₁ : IsRealQuantumState σ₁) :
    realQuantumGPT.parState (As := [()]) (Bs := [()]) (realQuantumStateVec σ₀)
        (realQuantumGPT.parState (As := [()]) (Bs := []) (realQuantumStateVec σ₁) (fun _ => 1)) =
      realQuantumStateVec (((Matrix.of fun a b => σ₀ (fun _ => a) (fun _ => b)) ⊗ₖ
        (Matrix.of fun a b => σ₁ (fun _ => a) (fun _ => b))).submatrix
        fin2FunEquivPair fin2FunEquivPair) := by
  have hs1 : realQuantumGPT.parState (As := [()]) (Bs := [])
      (realQuantumStateVec σ₁) (fun _ => 1) = realQuantumStateVec σ₁ := by
    refine (realQuantumGPT_parState (As := [()]) (Bs := []) (realQuantumStateVec σ₁)
      (fun _ => 1)).trans ?_
    dsimp only
    rw [realQuantumMatOfStateVec_stateVec (posSemidef_transpose hσ₁.1)]
    change realQuantumStateVec (rebitMatTensor σ₁
        (realQuantumMatOfStateVec (N := 0) (fun _ => 1))) = realQuantumStateVec σ₁
    rw [realQuantumMatOfStateVec_nil]
    congr 1
    ext x y
    change σ₁ (fun i => x (Fin.castAdd 0 i)) (fun i => y (Fin.castAdd 0 i)) *
        (if (fun j : Fin 0 => x (Fin.natAdd 1 j)) =
            (fun j : Fin 0 => y (Fin.natAdd 1 j)) then 1 else 0) = σ₁ x y
    rw [ite_eq_left_iff.mpr fun h => (h (funext fun i => i.elim0)).elim, mul_one]
    congr 1
  refine (congrArg (realQuantumGPT.parState (As := [()]) (Bs := [()])
    (realQuantumStateVec σ₀)) hs1).trans ?_
  refine (realQuantumGPT_parState (As := [()]) (Bs := [()]) (realQuantumStateVec σ₀)
    (realQuantumStateVec σ₁)).trans ?_
  dsimp only
  rw [realQuantumMatOfStateVec_stateVec (posSemidef_transpose hσ₀.1),
    realQuantumMatOfStateVec_stateVec (posSemidef_transpose hσ₁.1)]
  congr 1
  ext x y
  simp only [rebitMatTensor_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, fin2FunEquivPair]
  congr 1
  · congr 1 <;> (funext i; fin_cases i; rfl)
  · congr 1 <;> (funext j; fin_cases j; rfl)

/-- **Violation of transformation tomographic locality in real quantum theory
(`main.tex:109-140`)**: `T₁ ⊗ I` and `T₂ ⊗ I` are distinct two-rebit transformations that
produce identical outputs on every local product state, hence cannot be distinguished by
local process tomography. -/
theorem realQuantumGPT_not_transfTomographicLocal :
    ¬ realQuantumGPT.SatisfiesTransfTomographicLocality := by
  intro hloc
  apply twoRebitOpMatrix_rebitT1_ne_rebitT2
  refine hloc [(), ()] [(), ()] (twoRebitOpMatrix rebitT1TensorId)
    (twoRebitOpMatrix rebitT2TensorId) twoRebitOpMatrix_rebitT1_mem_transfs
    twoRebitOpMatrix_rebitT2_mem_transfs fun ss ms es hss _ _ _ r => ?_
  rcases hss ⟨0, by decide⟩ with ⟨σ₀, hσ₀, hss₀⟩
  rcases hss ⟨1, by decide⟩ with ⟨σ₁, hσ₁, hss₁⟩
  let sA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b => σ₀ (fun _ => a) (fun _ => b)
  let sB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b => σ₁ (fun _ => a) (fun _ => b)
  have hA_symm : sAᵀ = sA := by
    ext a b
    have h := congrArg (fun M => M (fun _ => a) (fun _ => b)) (posSemidef_transpose hσ₀.1)
    simpa [sA] using h
  have hAB_symm : ((sA ⊗ₖ sB).submatrix fin2FunEquivPair fin2FunEquivPair)ᵀ =
      (sA ⊗ₖ sB).submatrix fin2FunEquivPair fin2FunEquivPair := by
    ext x y
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have h1 := congrArg (fun M => M (fin2FunEquivPair x).1 (fin2FunEquivPair y).1) hA_symm
    have h2 := congrArg (fun M => M (fun _ => (fin2FunEquivPair x).2)
      (fun _ => (fin2FunEquivPair y).2)) (posSemidef_transpose hσ₁.1)
    simp only [Matrix.transpose_apply] at h1 h2
    rw [h1]
    simpa [sB] using congrArg (sA (fin2FunEquivPair x).1 (fin2FunEquivPair y).1 * ·) h2
  have hprod : (realQuantumMatOfStateVec
        (realQuantumStateVec ((sA ⊗ₖ sB).submatrix fin2FunEquivPair fin2FunEquivPair))).submatrix
      fin2FunEquivPair.symm fin2FunEquivPair.symm = sA ⊗ₖ sB := by
    rw [realQuantumMatOfStateVec_stateVec hAB_symm]
    ext p q
    simp
  have hloc_eq : realQuantumGPT.localProductState ([(), ()] : List realQuantumGPT.Sys) ss =
      realQuantumStateVec ((sA ⊗ₖ sB).submatrix fin2FunEquivPair fin2FunEquivPair) := by
    change realQuantumGPT.parState (As := [()]) (Bs := [()]) (ss ⟨0, by decide⟩)
        (realQuantumGPT.parState (As := [()]) (Bs := []) (ss ⟨1, by decide⟩) (fun _ => 1)) = _
    have hstep := congrArg₂ (realQuantumGPT.parState (As := [()]) (Bs := [()])) hss₀
      (congrArg (fun v => realQuantumGPT.parState (As := [()]) (Bs := []) v (fun _ => 1)) hss₁)
    exact hstep.trans (parState_two_rebit σ₀ hσ₀ σ₁ hσ₁)
  rw [hloc_eq]
  congr 1
  change (twoRebitOpMatrix rebitT1TensorId).mulVec
      (realQuantumStateVec ((sA ⊗ₖ sB).submatrix fin2FunEquivPair fin2FunEquivPair)) =
    (twoRebitOpMatrix rebitT2TensorId).mulVec
      (realQuantumStateVec ((sA ⊗ₖ sB).submatrix fin2FunEquivPair fin2FunEquivPair))
  rw [twoRebitOpMatrix_rebitT1_mulVec, twoRebitOpMatrix_rebitT2_mulVec, hprod,
    rebitT1TensorId_eq_rebitT2TensorId_on_prod hA_symm]

/-! #### Hardy–Wootters `2`-local tomography of `realQuantumGPT` (`main.tex:109, 140`) -/

/-- A binary projection measurement `{(1/2)(I + D), (1/2)(I - D)}` built from any real
symmetric involution `D` (`Dᵀ = D`, `D * D = 1`). -/
private noncomputable def involutionMeas {N : ℕ}
    (D : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    Fin 2 → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ
  | ⟨0, _⟩ => (1 / 2 : ℝ) • (1 + D)
  | ⟨1, _⟩ => (1 / 2 : ℝ) • (1 - D)

private theorem involutionMeas_isRealMeas {N : ℕ}
    {D : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hDsymm : Dᵀ = D) (hDsq : D * D = 1) :
    IsRealQuantumMeas (involutionMeas D) := by
  have hpos0 : ((1 / 2 : ℝ) • (1 + D)).PosSemidef := by
    have hE : ((1 / 2 : ℝ) • (1 + D))ᴴ * ((1 / 2 : ℝ) • (1 + D)) = (1 / 2 : ℝ) • (1 + D) := by
      have hH : ((1 / 2 : ℝ) • (1 + D))ᴴ = (1 / 2 : ℝ) • (1 + D) := by
        simp [hDsymm]
      rw [hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        one_mul, one_mul, mul_one, hDsq, smul_smul]
      ext x y
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [← hE]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hpos1 : ((1 / 2 : ℝ) • (1 - D)).PosSemidef := by
    have hE : ((1 / 2 : ℝ) • (1 - D))ᴴ * ((1 / 2 : ℝ) • (1 - D)) = (1 / 2 : ℝ) • (1 - D) := by
      have hH : ((1 / 2 : ℝ) • (1 - D))ᴴ = (1 / 2 : ℝ) • (1 - D) := by
        simp [hDsymm]
      rw [hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        one_mul, one_mul, mul_one, hDsq, smul_smul]
      ext x y
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [← hE]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsum : (1 / 2 : ℝ) • (1 + D) + (1 / 2 : ℝ) • (1 - D) = 1 := by
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  refine ⟨fun r => ?_, ?_⟩
  · fin_cases r
    · refine ⟨hpos0, ?_⟩
      change (1 - (1 / 2 : ℝ) • (1 + D)).PosSemidef
      have h1 : 1 - (1 / 2 : ℝ) • (1 + D) = (1 / 2 : ℝ) • (1 - D) := by
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      rw [h1]; exact hpos1
    · refine ⟨hpos1, ?_⟩
      change (1 - (1 / 2 : ℝ) • (1 - D)).PosSemidef
      have h1 : 1 - (1 / 2 : ℝ) • (1 - D) = (1 / 2 : ℝ) • (1 + D) := by
        ext x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      rw [h1]; exact hpos0
  · simp only [Fin.sum_univ_two, Fin.isValue]
    exact hsum

private theorem involutionMeas_diff {N : ℕ}
    (D : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    involutionMeas D 0 - involutionMeas D 1 = D := by
  ext x y
  simp only [involutionMeas, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem rebitTensorMat_mul {N : ℕ} (v w : Fin N → Fin 4) :
    rebitTensorMat v * rebitTensorMat w =
      Matrix.of fun x y =>
        ∏ i : Fin N, (rebitBasisMat (v i) * rebitBasisMat (w i)) (x i) (y i) := by
  ext x y
  simp only [Matrix.mul_apply, rebitTensorMat_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i b =>
    rebitBasisMat (v i) (x i) b * rebitBasisMat (w i) b (y i)).symm

private theorem rebitTensorMat_sq_evenJ {N : ℕ} (w : Fin N → Fin 4) (hw : Even (countJ w)) :
    rebitTensorMat w * rebitTensorMat w = 1 := by
  rw [rebitTensorMat_mul]
  ext x y
  simp only [Matrix.of_apply, rebitBasisMat_mul_self, Matrix.one_apply]
  have hfac : ∀ i : Fin N,
      (if w i = 3 then (-1 : Matrix (Fin 2) (Fin 2) ℝ) else 1) (x i) (y i) =
      (if w i = 3 then (-1 : ℝ) else 1) * (if x i = y i then 1 else 0) := fun i => by
    by_cases hw3 : w i = 3 <;> by_cases hxy : x i = y i <;>
      simp [hw3, hxy, Matrix.neg_apply, Matrix.one_apply]
  simp_rw [hfac, Finset.prod_mul_distrib]
  have hsign : (∏ i : Fin N, if w i = 3 then (-1 : ℝ) else 1) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    exact hw.neg_one_pow
  rw [hsign, one_mul]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right_iff.mpr fun h => (hxy h).elim]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => (hi h).elim)

/-- Outcome matrix family of a block product of measurements, preserving `IsRealQuantumMeas`. -/
private noncomputable def blockProductMat :
    (blocks : List (List Unit)) → (ms : Fin blocks.length → ℕ) →
    ((i : Fin blocks.length) → Fin (ms i) →
      Matrix (Fin (blocks.get i).length → Fin 2) (Fin (blocks.get i).length → Fin 2) ℝ) →
    Fin (realQuantumGPT.blockProductCard blocks ms) →
      Matrix (Fin blocks.flatten.length → Fin 2) (Fin blocks.flatten.length → Fin 2) ℝ
  | [], _, _, _ => 1
  | B :: Bs, ms, Es, r =>
    let p := finProdFinEquiv.symm r
    (show (B ++ Bs.flatten).length = B.length + Bs.flatten.length from List.length_append) ▸
      rebitMatTensor (Es ⟨0, Nat.zero_lt_succ _⟩ p.1)
        (blockProductMat Bs (fun i => ms i.succ) (fun i => Es i.succ) p.2)

private theorem posSemidef_sum {ι α : Type} (s : Finset ι)
    (f : ι → Matrix α α ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem sum_cast_mat {n₁ n₂ : ℕ} (h : n₁ = n₂) {ι : Type} [Fintype ι]
    (f : ι → Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ) :
    (∑ i, h ▸ f i) = h ▸ ∑ i, f i := by
  subst h; rfl

private theorem sum_smul_cast_mat {n₁ n₂ : ℕ} (h : n₁ = n₂) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (f : ι → Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ) :
    (∑ i, c i • (h ▸ f i)) = h ▸ ∑ i, c i • f i := by
  subst h; rfl

private theorem blockProductMat_isRealMeas :
    ∀ (blocks : List (List Unit)) (ms : Fin blocks.length → ℕ)
      (Es : (i : Fin blocks.length) → Fin (ms i) →
        Matrix (Fin (blocks.get i).length → Fin 2) (Fin (blocks.get i).length → Fin 2) ℝ),
      (∀ i, IsRealQuantumMeas (Es i)) →
      IsRealQuantumMeas (blockProductMat blocks ms Es)
  | [], _, _, _ => by
    refine ⟨fun _ => ⟨Matrix.PosSemidef.one, ?_⟩, ?_⟩
    · dsimp only [blockProductMat]
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    · change ∑ _ : Fin 1, (1 : Matrix (Fin [].flatten.length → Fin 2)
        (Fin [].flatten.length → Fin 2) ℝ) = 1
      simp
  | B :: Bs, ms, Es, hEs => by
    have hhead := hEs ⟨0, Nat.zero_lt_succ _⟩
    have htail := blockProductMat_isRealMeas Bs (fun i => ms i.succ) (fun i => Es i.succ)
      (fun i => hEs i.succ)
    have hpos : ∀ r, (blockProductMat (B :: Bs) ms Es r).PosSemidef := fun r => by
      dsimp only [blockProductMat]
      exact posSemidef_cast List.length_append.symm
        (rebitMatTensor_posSemidef (hhead.1 (finProdFinEquiv.symm r).1).1
          (htail.1 (finProdFinEquiv.symm r).2).1)
    have hsum : ∑ r, blockProductMat (B :: Bs) ms Es r = 1 := by
      have htensor_sum :
          ∑ p : Fin (ms ⟨0, Nat.zero_lt_succ _⟩) ×
              Fin (realQuantumGPT.blockProductCard Bs (fun i => ms i.succ)),
            rebitMatTensor (Es ⟨0, Nat.zero_lt_succ _⟩ p.1)
              (blockProductMat Bs (fun i => ms i.succ) (fun i => Es i.succ) p.2) = 1 := by
        ext x y
        simp only [Matrix.sum_apply, rebitMatTensor_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        have h1 : ∀ f g : Fin ((B :: Bs).get ⟨0, Nat.zero_lt_succ _⟩).length → Fin 2,
            (∑ a : Fin (ms ⟨0, Nat.zero_lt_succ _⟩), Es ⟨0, Nat.zero_lt_succ _⟩ a f g) =
            if f = g then 1 else 0 := fun f g => by
          have := congrArg (fun M => M f g) hhead.2
          rw [Matrix.sum_apply, Matrix.one_apply] at this
          exact this
        have h2 : ∀ f g : Fin Bs.flatten.length → Fin 2,
            (∑ b, blockProductMat Bs (fun i => ms i.succ) (fun i => Es i.succ) b f g) =
            if f = g then 1 else 0 := fun f g => by
          have := congrArg (fun M => M f g) htail.2
          rw [Matrix.sum_apply, Matrix.one_apply] at this
          exact this
        refine (congrArg₂ (· * ·) (h1 _ _) (h2 _ _)).trans ?_
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [ite_eq_right_iff.mpr fun h => (hxy h).elim]
          by_cases hL : (fun i => x (Fin.castAdd Bs.flatten.length i)) =
              (fun i => y (Fin.castAdd Bs.flatten.length i))
          · by_cases hR :
                (fun j => x (Fin.natAdd ((B :: Bs).get ⟨0, Nat.zero_lt_succ _⟩).length j)) =
                (fun j => y (Fin.natAdd ((B :: Bs).get ⟨0, Nat.zero_lt_succ _⟩).length j))
            · exfalso
              apply hxy
              funext k
              have hlen0 : ((B :: Bs).get ⟨0, Nat.zero_lt_succ _⟩).length = B.length := rfl
              by_cases hk : k.val < B.length
              · have := congrFun hL ⟨k.val, hk⟩; simpa [Fin.castAdd] using this
              · have hge : B.length ≤ k.val := Nat.le_of_not_lt hk
                have hklt : k.val < B.length + Bs.flatten.length := k.isLt
                have hlt : k.val - B.length < Bs.flatten.length := by omega
                have := congrFun hR ⟨k.val - B.length, hlt⟩
                have hk' : Fin.natAdd ((B :: Bs).get ⟨0, Nat.zero_lt_succ _⟩).length
                    ⟨k.val - B.length, hlt⟩ = k :=
                  Fin.ext (show B.length + (k.val - B.length) = k.val by omega)
                rw [hk'] at this
                exact this
            · rw [ite_eq_right_iff.mpr fun h => (hR h).elim, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => (hL h).elim, zero_mul]
      have heq_sum : ∑ r, blockProductMat (B :: Bs) ms Es r =
          (show (B ++ Bs.flatten).length = B.length + Bs.flatten.length from List.length_append) ▸
            (∑ p : Fin (ms ⟨0, Nat.zero_lt_succ _⟩) ×
                Fin (realQuantumGPT.blockProductCard Bs (fun i => ms i.succ)),
              rebitMatTensor (Es ⟨0, Nat.zero_lt_succ _⟩ p.1)
                (blockProductMat Bs (fun i => ms i.succ) (fun i => Es i.succ) p.2)) := by
        dsimp only [blockProductMat]
        rw [sum_cast_mat (h := (show (B ++ Bs.flatten).length = B.length + Bs.flatten.length from
          List.length_append).symm)]
        congr 1
        exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
      rw [heq_sum, htensor_sum]
      exact one_cast List.length_append.symm
    refine ⟨fun r => ⟨hpos r, ?_⟩, hsum⟩
    have hcomp : 1 - blockProductMat (B :: Bs) ms Es r =
        ∑ q ∈ Finset.univ.erase r, blockProductMat (B :: Bs) ms Es q := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      abel
    rw [hcomp]
    exact posSemidef_sum _ _ fun q _ => hpos q

private theorem blockProductMeas_eq_effVec :
    ∀ (blocks : List (List Unit)) (ms : Fin blocks.length → ℕ)
      (Es : (i : Fin blocks.length) → Fin (ms i) →
        Matrix (Fin (blocks.get i).length → Fin 2) (Fin (blocks.get i).length → Fin 2) ℝ),
      (∀ i, IsRealQuantumMeas (Es i)) →
      ∀ r, realQuantumGPT.blockProductMeas blocks ms (fun i q => realQuantumEffVec (Es i q)) r =
        realQuantumEffVec (blockProductMat blocks ms Es r)
  | [], _, _, _, r => by
    funext k
    refine (GPT.blockProductMeas_nil realQuantumGPT _ _ r k).trans ?_
    symm
    refine (realQuantumEffVec_apply (blockProductMat [] _ _ r) k).trans ?_
    dsimp only [blockProductMat]
    simp [rebitTensorMat_apply, Matrix.trace, Matrix.diag]
  | B :: Bs, ms, Es, hEs, r => by
    have hih := blockProductMeas_eq_effVec Bs (fun i => ms i.succ) (fun i => Es i.succ)
      (fun i => hEs i.succ) (finProdFinEquiv.symm r).2
    have hbm := blockProductMat_isRealMeas Bs (fun i => ms i.succ) (fun i => Es i.succ)
      (fun i => hEs i.succ)
    refine (GPT.blockProductMeas_cons realQuantumGPT B Bs ms
      (fun i q => realQuantumEffVec (Es i q)) r).trans ?_
    refine (congrArg (realQuantumGPT.parEff (As := B) (Bs := Bs.flatten)
        (realQuantumEffVec (Es ⟨0, Nat.zero_lt_succ _⟩ (finProdFinEquiv.symm r).1))) hih).trans ?_
    refine (realQuantumGPT_parEff (As := B) (Bs := Bs.flatten) _ _).trans ?_
    dsimp only [blockProductMat]
    have hE0_symm : (Es ⟨0, Nat.zero_lt_succ _⟩ (finProdFinEquiv.symm r).1)ᵀ =
        Es ⟨0, Nat.zero_lt_succ _⟩ (finProdFinEquiv.symm r).1 :=
      posSemidef_transpose ((hEs ⟨0, Nat.zero_lt_succ _⟩).1 _).1
    have hbm_symm : (blockProductMat Bs (fun i => ms i.succ) (fun i => Es i.succ)
        (finProdFinEquiv.symm r).2)ᵀ =
        blockProductMat Bs (fun i => ms i.succ) (fun i => Es i.succ)
          (finProdFinEquiv.symm r).2 :=
      posSemidef_transpose (hbm.1 _).1
    have h0 := realQuantumMatOfEffVec_effVec hE0_symm
    have h1 := realQuantumMatOfEffVec_effVec hbm_symm
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
        (M : Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ),
        (Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
          (realQuantumEffVec M) h) = realQuantumEffVec (h ▸ M) := by
      intro n₁ n₂ h M; subst h; rfl
    refine (congrArg (fun M => Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
        (realQuantumEffVec M) List.length_append.symm)
      (congrArg₂ rebitMatTensor h0 h1)).trans ?_
    exact hcast List.length_append.symm _

/-- Parity sign `±1` for an outcome index of a product of binary measurements. -/
private noncomputable def binarySign : (blocks : List (List Unit)) →
    Fin (realQuantumGPT.blockProductCard blocks (fun _ => 2)) → ℝ
  | [], _ => 1
  | _ :: Bs, r =>
    let p := finProdFinEquiv.symm r
    (if p.1 = 0 then (1 : ℝ) else -1) * binarySign Bs p.2

/-- Product of the signed differences `E₀ - E₁` across blocks. -/
private noncomputable def blockDiffTensor :
    (blocks : List (List Unit)) →
    ((i : Fin blocks.length) →
      Matrix (Fin (blocks.get i).length → Fin 2) (Fin (blocks.get i).length → Fin 2) ℝ) →
    Matrix (Fin blocks.flatten.length → Fin 2) (Fin blocks.flatten.length → Fin 2) ℝ
  | [], _ => 1
  | B :: Bs, Ds =>
    (show (B ++ Bs.flatten).length = B.length + Bs.flatten.length from List.length_append) ▸
      rebitMatTensor (Ds ⟨0, Nat.zero_lt_succ _⟩) (blockDiffTensor Bs fun i => Ds i.succ)

private theorem sum_binarySign_smul_blockProductMat :
    ∀ (blocks : List (List Unit))
      (Ds : (i : Fin blocks.length) →
        Matrix (Fin (blocks.get i).length → Fin 2) (Fin (blocks.get i).length → Fin 2) ℝ),
      ∑ r, binarySign blocks r •
        blockProductMat blocks (fun _ => 2) (fun i => involutionMeas (Ds i)) r =
      blockDiffTensor blocks Ds
  | [], _ => by
    change ∑ _ : Fin 1, (1 : ℝ) • (1 : Matrix (Fin [].flatten.length → Fin 2)
      (Fin [].flatten.length → Fin 2) ℝ) = 1
    simp
  | B :: Bs, Ds => by
    have hih := sum_binarySign_smul_blockProductMat Bs (fun i => Ds i.succ)
    dsimp only [blockProductMat, blockDiffTensor]
    rw [sum_smul_cast_mat (h := (show (B ++ Bs.flatten).length = B.length + Bs.flatten.length from
      List.length_append).symm)]
    congr 1
    refine (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p =>
      ((if p.1 = 0 then (1 : ℝ) else -1) * binarySign Bs p.2) •
        rebitMatTensor (involutionMeas (Ds ⟨0, Nat.zero_lt_succ _⟩) p.1)
          (blockProductMat Bs (fun _ => 2) (fun i => involutionMeas (Ds i.succ)) p.2))
      (fun r => by dsimp only [binarySign])).trans ?_
    rw [Fintype.sum_prod_type]
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rebitMatTensor_apply,
      Fin.sum_univ_two, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    have htail_xy : ∀ f g : Fin Bs.flatten.length → Fin 2,
        (∑ b, binarySign Bs b *
          blockProductMat Bs (fun _ => 2) (fun i => involutionMeas (Ds i.succ)) b f g) =
        blockDiffTensor Bs (fun i => Ds i.succ) f g := fun f g => by
      have := congrArg (fun M => M f g) hih
      rw [Matrix.sum_apply] at this
      simpa [smul_eq_mul] using this
    have hdiff_xy : ∀ f g : Fin ((B :: Bs).get ⟨0, Nat.zero_lt_succ _⟩).length → Fin 2,
        involutionMeas (Ds ⟨0, Nat.zero_lt_succ _⟩) 0 f g -
        involutionMeas (Ds ⟨0, Nat.zero_lt_succ _⟩) 1 f g =
        Ds ⟨0, Nat.zero_lt_succ _⟩ f g := fun f g =>
      congrArg (fun M => M f g) (involutionMeas_diff (Ds ⟨0, Nat.zero_lt_succ _⟩))
    have hfac1 : ∀ (a : ℝ) (g : Fin (realQuantumGPT.blockProductCard Bs (fun _ => 2)) → ℝ),
        (∑ b, 1 * binarySign Bs b * (a * g b)) = a * ∑ b, binarySign Bs b * g b := fun a g => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hfac2 : ∀ (a : ℝ) (g : Fin (realQuantumGPT.blockProductCard Bs (fun _ => 2)) → ℝ),
        (∑ b, -1 * binarySign Bs b * (a * g b)) = -(a * ∑ b, binarySign Bs b * g b) := fun a g => by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfac1, hfac2, htail_xy]
    have hcombine : ∀ a b c : ℝ, a * c + -(b * c) = (a - b) * c := fun a b c => by ring
    rw [hcombine, hdiff_xy]
    rfl

private theorem length_take_flatten_add_lt (blocks : List (List Unit))
    (i : Fin blocks.length) (j : Fin (blocks.get i).length) :
    (blocks.take i.val).flatten.length + j.val < blocks.flatten.length := by
  have hsum : (blocks.take i.val).flatten.length + (blocks.get i).length ≤
      blocks.flatten.length := by
    have hsplit : blocks = blocks.take i.val ++ blocks.get i :: blocks.drop (i.val + 1) := by
      calc blocks = blocks.take i.val ++ blocks.drop i.val :=
            (List.take_append_drop i.val blocks).symm
        _ = blocks.take i.val ++ blocks.get i :: blocks.drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons i.isLt]; rfl
    conv_rhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.length_append]
    omega
  omega

private theorem blockDiffTensor_rebitTensorMat :
    ∀ (blocks : List (List Unit)) (w : Fin blocks.flatten.length → Fin 4),
      blockDiffTensor blocks (fun i =>
        rebitTensorMat (fun j : Fin (blocks.get i).length =>
          w ⟨(blocks.take i.val).flatten.length + j.val,
            length_take_flatten_add_lt blocks i j⟩)) =
      rebitTensorMat w
  | [], w => by
    ext x y
    simp [blockDiffTensor, rebitTensorMat_apply, Matrix.one_apply,
      show x = y from funext fun i => i.elim0]
  | B :: Bs, w => by
    let wR : Fin Bs.flatten.length → Fin 4 := fun j =>
      w ⟨B.length + j.val, by rw [List.flatten_cons, List.length_append]; omega⟩
    have hih := blockDiffTensor_rebitTensorMat Bs wR
    dsimp only [blockDiffTensor]
    have hsub_ih : blockDiffTensor Bs (fun i =>
        rebitTensorMat (fun j : Fin ((B :: Bs).get i.succ).length =>
          w ⟨((B :: Bs).take i.succ.val).flatten.length + j.val,
            length_take_flatten_add_lt (B :: Bs) i.succ j⟩)) =
      rebitTensorMat wR := by
      convert hih using 2
      funext i
      congr 1
      funext j
      congr 1
      ext
      simp [Nat.add_assoc]
    rw [hsub_ih]
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
        (M : Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ)
        (x y : Fin n₂ → Fin 2),
        (h ▸ M) x y = M (fun i => x (i.cast h)) (fun i => y (i.cast h)) := by
      intro n₁ n₂ h M x y; subst h; rfl
    ext x y
    rw [hcast (h := List.length_append.symm)]
    simp only [rebitMatTensor_apply, rebitTensorMat_apply]
    symm
    let eIdx : Fin B.length ⊕ Fin Bs.flatten.length ≃ Fin (B :: Bs).flatten.length :=
      finSumFinEquiv.trans (finCongr List.length_append.symm)
    refine (Fintype.prod_equiv eIdx (fun s => rebitBasisMat (w (eIdx s)) (x (eIdx s)) (y (eIdx s)))
      (fun k => rebitBasisMat (w k) (x k) (y k)) (fun _ => rfl)).symm.trans ?_
    rw [Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
      (Finset.prod_congr rfl fun j _ => ?_)
    · have hidx : eIdx (Sum.inl j) =
          ⟨((B :: Bs).take 0).flatten.length + j.val,
            length_take_flatten_add_lt (B :: Bs) ⟨0, Nat.zero_lt_succ _⟩ j⟩ := by
        ext; simp [eIdx, Fin.castAdd]
      have hidx2 : Fin.cast List.length_append.symm (Fin.castAdd Bs.flatten.length j) =
          eIdx (Sum.inl j) := by
        ext; simp [eIdx, Fin.castAdd]
      rw [hidx2, hidx]
    · have hidx : eIdx (Sum.inr j) =
          ⟨B.length + j.val, by rw [List.flatten_cons, List.length_append]; omega⟩ := by
        ext; simp [eIdx, Fin.natAdd]
      have hidx2 : Fin.cast List.length_append.symm (Fin.natAdd B.length j) =
          eIdx (Sum.inr j) := by
        ext; simp [eIdx, Fin.natAdd]
      rw [hidx2]
      dsimp only [wR]
      rw [hidx]

/-- Helper proving `2`-local tomography of `realQuantumGPT` with explicit `As : List Unit`. -/
private theorem realQuantumGPT_twoLocal_aux (As : List Unit)
    (s₁ s₂ : Fin (realQuantumGPT.dim As) → ℝ)
    (hs₁ : s₁ ∈ realQuantumGPT.States As) (hs₂ : s₂ ∈ realQuantumGPT.States As)
    (hstats : ∀ (σ : Equiv.Perm (Fin As.length)) (blocks : List (List Unit))
      (hflat : blocks.flatten = List.ofFn fun i => As.get (σ i)),
      realQuantumGPT.IsNLocalBlocks 2 blocks →
      ∀ (ms : Fin blocks.length → ℕ)
        (es : (i : Fin blocks.length) → Fin (ms i) → Fin (realQuantumGPT.dim (blocks.get i)) → ℝ),
        (∀ i, es i ∈ realQuantumGPT.Measurements (blocks.get i) (ms i)) →
        let M := fun r => realQuantumGPT.permEff σ
          (hflat ▸ realQuantumGPT.blockProductMeas blocks ms es r)
        realQuantumGPT.AllowedCircuit (ClosedCircuit.ofStateMeas As s₁ M) →
        realQuantumGPT.AllowedCircuit (ClosedCircuit.ofStateMeas As s₂ M) →
        ∀ r, dotProduct (M r) s₁ = dotProduct (M r) s₂) :
    s₁ = s₂ := by
  rcases hs₁ with ⟨ρ₁, hρ₁, rfl⟩
  rcases hs₂ with ⟨ρ₂, hρ₂, rfl⟩
  congr 1
  refine symm_matrix_ext_evenJ (posSemidef_transpose hρ₁.1) (posSemidef_transpose hρ₂.1) fun w => ?_
  classical
  let S : Finset (Fin As.length) := Finset.univ.filter fun (i : Fin As.length) => w.1 i = 3
  obtain ⟨m, hm⟩ := w.2
  have hS_eq : S.card = countJ w.1 := by
    rw [countJ_eq_card]
  have hS_card : S.card = 2 * m := by
    omega
  have hSc_card : Sᶜ.card = As.length - 2 * m := by
    have hadd := Finset.card_add_card_compl S
    simp only [Fintype.card_fin] at hadd
    omega
  have hle2m : 2 * m ≤ As.length := by
    rw [← hS_card]
    exact (Finset.card_le_univ S).trans (by simp)
  let eS : Fin (2 * m) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let eSc : Fin (As.length - 2 * m) ≃ (Sᶜ : Finset (Fin As.length)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc_card])).symm
  let eSum : Fin (2 * m) ⊕ Fin (As.length - 2 * m) ≃ Fin As.length :=
    { toFun := Sum.elim (fun a => (eS a).1) (fun b => (eSc b).1)
      invFun := fun i =>
        if hi : i ∈ S then Sum.inl (eS.symm ⟨i, hi⟩)
        else Sum.inr (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩)
      left_inv := fun s => by
        cases s with
        | inl a => simp [(eS a).2]
        | inr b =>
          have hnot : (eSc b).1 ∉ S := Finset.mem_compl.mp (eSc b).2
          simp [hnot]
      right_inv := fun i => by
        by_cases hi : i ∈ S <;> simp [hi] }
  let σ : Equiv.Perm (Fin As.length) :=
    (finCongr (show As.length = 2 * m + (As.length - 2 * m) by omega)).trans
      (finSumFinEquiv.symm.trans eSum)
  have hσ_lt : ∀ i : Fin As.length, i.val < 2 * m → w.1 (σ i) = 3 := by
    intro i hi
    have h1 : finSumFinEquiv.symm (i.cast (show As.length = 2 * m + (As.length - 2 * m) by omega)) =
        Sum.inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective
      ext
      simp [Fin.castAdd]
    change w.1 (eSum (finSumFinEquiv.symm
      (i.cast (show As.length = 2 * m + (As.length - 2 * m) by omega)))) = 3
    rw [h1]
    exact (Finset.mem_filter.mp (eS ⟨i.val, hi⟩).2).2
  have hσ_ge : ∀ i : Fin As.length, 2 * m ≤ i.val → w.1 (σ i) ≠ 3 := by
    intro i hi
    have hlt : i.val - 2 * m < As.length - 2 * m := by omega
    have h1 : finSumFinEquiv.symm (i.cast (show As.length = 2 * m + (As.length - 2 * m) by omega)) =
        Sum.inr ⟨i.val - 2 * m, hlt⟩ := by
      apply finSumFinEquiv.injective
      ext
      simp [Fin.natAdd]
      omega
    change w.1 (eSum (finSumFinEquiv.symm
      (i.cast (show As.length = 2 * m + (As.length - 2 * m) by omega)))) ≠ 3
    rw [h1]
    intro h3
    exact Finset.mem_compl.mp (eSc ⟨i.val - 2 * m, hlt⟩).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
  let blocks : List (List Unit) :=
    List.replicate m [(), ()] ++ List.replicate (As.length - 2 * m) [()]
  have hflat_len : blocks.flatten.length = As.length := by
    simp [blocks]
    omega
  have hflat : blocks.flatten = List.ofFn fun i => As.get (σ i) := by
    refine List.ext_getElem (by simp [hflat_len]) fun _ _ _ => rfl
  have hblocks : realQuantumGPT.IsNLocalBlocks 2 blocks := by
    intro B hB
    rcases List.mem_append.mp hB with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; decide
    · rw [List.eq_of_mem_replicate h2]; decide
  let wPerm : Fin blocks.flatten.length → Fin 4 := fun i => w.1 (σ (i.cast hflat_len))
  let Ds : (i : Fin blocks.length) →
      Matrix (Fin (blocks.get i).length → Fin 2) (Fin (blocks.get i).length → Fin 2) ℝ :=
    fun i =>
      rebitTensorMat (fun j : Fin (blocks.get i).length =>
        wPerm ⟨(blocks.take i.val).flatten.length + j.val,
          length_take_flatten_add_lt blocks i j⟩)
  have hcard_zero : ∀ i : Fin blocks.length, ¬ i.val < m →
      countJ (fun j : Fin (blocks.get i).length =>
        wPerm ⟨(blocks.take i.val).flatten.length + j.val,
          length_take_flatten_add_lt blocks i j⟩) = 0 := fun i hi => by
    have hge : m ≤ i.val := Nat.le_of_not_lt hi
    have htake : (blocks.take i.val).flatten.length = 2 * m + (i.val - m) := by
      have hle : i.val - m ≤ As.length - 2 * m := by
        have := i.isLt; simp [blocks] at this; omega
      have ht : blocks.take i.val = List.replicate m [(), ()] ++
          List.replicate (i.val - m) [()] := by
        change (List.replicate m [(), ()] ++
          List.replicate (As.length - 2 * m) [()]).take i.val = _
        rw [List.take_append, List.length_replicate, List.take_replicate, List.take_replicate,
          Nat.min_eq_right hge, Nat.min_eq_left hle]
      rw [ht]; simp; ring
    have hne3 : ∀ j : Fin (blocks.get i).length,
        wPerm ⟨(blocks.take i.val).flatten.length + j.val,
          length_take_flatten_add_lt blocks i j⟩ ≠ 3 := fun j =>
      hσ_ge _ (by dsimp only [Fin.cast]; omega)
    rw [countJ_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    exact hne3 j
  have hDs_even : ∀ i : Fin blocks.length,
      Even (countJ (fun j : Fin (blocks.get i).length =>
        wPerm ⟨(blocks.take i.val).flatten.length + j.val,
          length_take_flatten_add_lt blocks i j⟩)) := by
    intro i
    by_cases hi : i.val < m
    · have hget : blocks.get i = [(), ()] := by
        simp [blocks, List.getElem_append_left, hi]
      have htake : (blocks.take i.val).flatten.length = 2 * i.val := by
        have ht : blocks.take i.val = List.replicate i.val [(), ()] := by
          have hle_m : i.val ≤ (List.replicate m [(), ()]).length := by simp; omega
          simp [blocks, List.take_append_of_le_length hle_m,
            List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hi)]
        rw [ht]; simp; ring
      have hall3 : ∀ j : Fin (blocks.get i).length,
          wPerm ⟨(blocks.take i.val).flatten.length + j.val,
            length_take_flatten_add_lt blocks i j⟩ = 3 := fun j => by
        have hjlt : j.val < 2 := by
          have hlen_i : (blocks.get i).length = 2 := by rw [hget]; rfl
          rw [← hlen_i]
          exact j.isLt
        exact hσ_lt _ (by dsimp only [Fin.cast]; omega)
      have hcard : countJ (fun j : Fin (blocks.get i).length =>
          wPerm ⟨(blocks.take i.val).flatten.length + j.val,
            length_take_flatten_add_lt blocks i j⟩) = 2 := by
        rw [countJ_eq_card, Finset.filter_true_of_mem (fun j _ => hall3 j),
          Finset.card_univ, Fintype.card_fin, hget]
        rfl
      rw [hcard]
      exact ⟨1, rfl⟩
    · rw [hcard_zero i hi]
      exact ⟨0, rfl⟩
  let Es : (i : Fin blocks.length) → Fin 2 →
      Matrix (Fin (blocks.get i).length → Fin 2) (Fin (blocks.get i).length → Fin 2) ℝ :=
    fun i => involutionMeas (Ds i)
  have hEs_meas : ∀ i, IsRealQuantumMeas (Es i) := fun i =>
    involutionMeas_isRealMeas (rebitTensorMat_symm_of_even (hDs_even i))
      (rebitTensorMat_sq_evenJ _ (hDs_even i))
  let es : (i : Fin blocks.length) → Fin 2 → Fin (realQuantumGPT.dim (blocks.get i)) → ℝ :=
    fun i q => realQuantumEffVec (Es i q)
  have hes_mem : ∀ i, es i ∈ realQuantumGPT.Measurements (blocks.get i) 2 := fun i =>
    ⟨Es i, hEs_meas i, fun _ => rfl⟩
  have hbm := blockProductMat_isRealMeas blocks (fun _ => 2) Es hEs_meas
  have hM_eq : ∀ r,
      realQuantumGPT.permEff σ
        (hflat ▸ realQuantumGPT.blockProductMeas blocks (fun _ => 2) es r) =
      realQuantumEffVec (rebitMatPerm σ
        (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r)) := by
    intro r
    have hbm_eq := blockProductMeas_eq_effVec blocks (fun _ => 2) Es hEs_meas r
    refine (congrArg (fun v => realQuantumGPT.permEff σ (hflat ▸ v)) hbm_eq).trans ?_
    refine (realQuantumGPT_permEff (As := As) σ _).trans ?_
    congr 1
    congr 1
    have hcast2 : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
        (M : Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ) (hM : Mᵀ = M),
        realQuantumMatOfEffVec
          (Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
            (realQuantumEffVec M) h) = h ▸ M := by
      intro n₁ n₂ h M hM; subst h; exact realQuantumMatOfEffVec_effVec hM
    have hmerge :
        Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
          (Eq.rec (motive := fun x _ => Fin (realQuantumGPT.dim x) → ℝ)
            (realQuantumEffVec (blockProductMat blocks (fun _ => 2) Es r)) hflat)
          (show (List.ofFn fun i => As.get (σ i)).length = As.length by simp) =
        Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
          (realQuantumEffVec (blockProductMat blocks (fun _ => 2) Es r)) hflat_len := by
      have aux : ∀ {l₁ l₂ : List Unit} (hl : l₁ = l₂) (hl2 : l₂.length = As.length)
          (v : Fin (Fintype.card (EvenJWord l₁.length)) → ℝ),
          Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
            (Eq.rec (motive := fun l _ => Fin (realQuantumGPT.dim l) → ℝ) v hl) hl2 =
          Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
            v ((congrArg List.length hl).trans hl2) := by
        intro l₁ l₂ hl hl2 v; subst hl; rfl
      exact aux hflat (by simp) _
    exact (congrArg realQuantumMatOfEffVec hmerge).trans
      (hcast2 hflat_len _ (posSemidef_transpose (hbm.1 r).1))
  have hAllow : ∀ ρ : Matrix (Fin As.length → Fin 2) (Fin As.length → Fin 2) ℝ,
      IsRealQuantumState ρ →
      realQuantumGPT.AllowedCircuit (ClosedCircuit.ofStateMeas As (realQuantumStateVec ρ)
        (fun r => realQuantumGPT.permEff σ
          (hflat ▸ realQuantumGPT.blockProductMeas blocks (fun _ => 2) es r))) := by
    intro ρ hρ
    let sρ : Fin (realQuantumGPT.dim As) → ℝ := realQuantumStateVec ρ
    let M_eff : Fin (realQuantumGPT.blockProductCard blocks (fun _ => 2)) →
        Fin (realQuantumGPT.dim As) → ℝ :=
      fun r => realQuantumGPT.permEff σ
        (hflat ▸ realQuantumGPT.blockProductMeas blocks (fun _ => 2) es r)
    have hQpos : ∀ r, (rebitMatPerm σ
        (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r)).PosSemidef := fun r =>
      rebitMatPerm_posSemidef σ (posSemidef_cast hflat_len (hbm.1 r).1)
    have hQsum : ∑ r, rebitMatPerm σ
        (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) = 1 := by
      have h1 : ∑ r, (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) = 1 := by
        rw [sum_cast_mat hflat_len, hbm.2, one_cast hflat_len]
      ext x y
      simp only [Matrix.sum_apply, rebitMatPerm_apply, Matrix.one_apply]
      have h2 := congrArg (fun M => M (x ∘ σ) (y ∘ σ)) h1
      rw [Matrix.sum_apply, Matrix.one_apply] at h2
      rw [h2]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : x ∘ σ ≠ y ∘ σ := fun h => hxy (funext fun i => by
          have := congrFun h (σ.symm i); simpa using this)
        simp [hxy, hne]
    have hprob_eq :
        ∀ z : (ClosedCircuit.ofStateMeas (dim := realQuantumGPT.dim) As sρ M_eff).Outcome,
        ClosedCircuit.prob realQuantumGPT.dim_nil
          (ClosedCircuit.ofStateMeas (dim := realQuantumGPT.dim) As sρ M_eff) z =
        (rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es
          (z ⟨1, Nat.one_lt_two⟩)) * ρ).trace := fun z =>
      (ClosedCircuit.prob_ofStateMeas realQuantumGPT.dim_nil As sρ M_eff z).trans
        ((congrArg (fun v => dotProduct v (realQuantumStateVec ρ))
          (hM_eq (z ⟨1, Nat.one_lt_two⟩))).trans
          (dotProduct_realQuantumEffVec_stateVec (posSemidef_transpose (hQpos _))
            (posSemidef_transpose hρ.1)))
    constructor
    · intro z
      change 0 ≤ ClosedCircuit.prob realQuantumGPT.dim_nil
        (ClosedCircuit.ofStateMeas (dim := realQuantumGPT.dim) As sρ M_eff) z
      rw [hprob_eq z]
      exact (hQpos _).trace_mul_nonneg hρ.1
    · let eOut : (ClosedCircuit.ofStateMeas (dim := realQuantumGPT.dim) As sρ M_eff).Outcome ≃
          Fin (realQuantumGPT.blockProductCard blocks (fun _ => 2)) :=
        { toFun := fun z => z ⟨1, Nat.one_lt_two⟩
          invFun := fun r t =>
            if h0 : t = ⟨0, Nat.zero_lt_two⟩ then
              (h0 ▸ (⟨0, Nat.zero_lt_one⟩ :
                Fin ((ClosedCircuit.ofStateMeas (dim := realQuantumGPT.dim) As
                  sρ M_eff).outcomes ⟨0, Nat.zero_lt_two⟩)))
            else
              ((show t = ⟨1, Nat.one_lt_two⟩ by
                  have hlt : t.val < 2 := t.isLt
                  have hne : t.val ≠ 0 := fun hv => h0 (Fin.ext hv)
                  have h1 : t.val = 1 := by omega
                  exact Fin.ext h1) ▸ r)
          left_inv := fun z => by
            funext t
            fin_cases t
            · exact Fin.ext (by
                have hlt : (z ⟨0, Nat.zero_lt_two⟩).val < 1 := (z ⟨0, Nat.zero_lt_two⟩).isLt
                have h0 : (z ⟨0, Nat.zero_lt_two⟩).val = 0 := by omega
                exact h0.symm)
            · rfl
          right_inv := fun _ => rfl }
      change (∑ z, ClosedCircuit.prob realQuantumGPT.dim_nil
        (ClosedCircuit.ofStateMeas (dim := realQuantumGPT.dim) As sρ M_eff) z) = 1
      rw [Fintype.sum_equiv eOut _ (fun r =>
        (rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) * ρ).trace)
        (fun z => hprob_eq z)]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul]
      exact (congrArg (fun M => (M * ρ).trace) hQsum).trans (by rw [one_mul, hρ.2])
  have heq_r : ∀ r,
      (rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) * ρ₁).trace =
      (rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) * ρ₂).trace := by
    intro r
    have hst := hstats σ blocks hflat hblocks (fun _ => 2) es hes_mem
      (hAllow ρ₁ hρ₁) (hAllow ρ₂ hρ₂) r
    have hsym : (rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r))ᵀ =
        rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) :=
      posSemidef_transpose (rebitMatPerm_posSemidef σ (posSemidef_cast hflat_len (hbm.1 r).1))
    have h1 : dotProduct (realQuantumGPT.permEff σ
        (hflat ▸ realQuantumGPT.blockProductMeas blocks (fun _ => 2) es r))
        (realQuantumStateVec ρ₁) =
        (rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) * ρ₁).trace :=
      (congrArg (fun v => dotProduct v (realQuantumStateVec ρ₁)) (hM_eq r)).trans
        (dotProduct_realQuantumEffVec_stateVec hsym (posSemidef_transpose hρ₁.1))
    have h2 : dotProduct (realQuantumGPT.permEff σ
        (hflat ▸ realQuantumGPT.blockProductMeas blocks (fun _ => 2) es r))
        (realQuantumStateVec ρ₂) =
        (rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r) * ρ₂).trace :=
      (congrArg (fun v => dotProduct v (realQuantumStateVec ρ₂)) (hM_eq r)).trans
        (dotProduct_realQuantumEffVec_stateVec hsym (posSemidef_transpose hρ₂.1))
    exact h1.symm.trans (hst.trans h2)
  have hlin :
      ((∑ r, binarySign blocks r •
          rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r)) * ρ₁).trace =
      ((∑ r, binarySign blocks r •
          rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r)) * ρ₂).trace := by
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]
    exact Finset.sum_congr rfl fun r _ => by rw [heq_r r]
  have htarget :
      (∑ r, binarySign blocks r •
        rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r)) =
      rebitTensorMat w.1 := by
    have hpull :
        (∑ r, binarySign blocks r •
          rebitMatPerm σ (hflat_len ▸ blockProductMat blocks (fun _ => 2) Es r)) =
        rebitMatPerm σ (hflat_len ▸
          ∑ r, binarySign blocks r • blockProductMat blocks (fun _ => 2) Es r) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rebitMatPerm_apply]
      have hcast_sum : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) {ι : Type} [Fintype ι] (c : ι → ℝ)
          (f : ι → Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ) (a b : Fin n₂ → Fin 2),
          (∑ i, c i * (h ▸ f i) a b) = (h ▸ ∑ i, c i • f i) a b := by
        intro n₁ n₂ h ι _ c f a b
        subst h
        simp [Matrix.sum_apply]
      exact hcast_sum hflat_len (binarySign blocks) (blockProductMat blocks (fun _ => 2) Es)
        (x ∘ σ) (y ∘ σ)
    rw [hpull, sum_binarySign_smul_blockProductMat blocks Ds,
      blockDiffTensor_rebitTensorMat blocks wPerm]
    ext x y
    have hcast_apply : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
        (M : Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℝ) (a b : Fin n₂ → Fin 2),
        (h ▸ M) a b = M (fun i => a (i.cast h)) (fun i => b (i.cast h)) := by
      intro n₁ n₂ h M a b; subst h; rfl
    rw [rebitMatPerm_apply, hcast_apply hflat_len]
    simp only [rebitTensorMat_apply, wPerm, Function.comp_apply]
    exact Fintype.prod_equiv ((finCongr hflat_len).trans σ)
      (fun i => rebitBasisMat (w.1 (σ (i.cast hflat_len)))
        (x (σ (i.cast hflat_len))) (y (σ (i.cast hflat_len))))
      (fun j => rebitBasisMat (w.1 j) (x j) (y j))
      (fun _ => rfl)
  rw [htarget] at hlin
  exact hlin

/-- **Hardy–Wootters `2`-local tomography of real quantum theory (`main.tex:109, 140`)**:
Every `N`-rebit state in `realQuantumGPT` is uniquely determined by the statistics of
`2`-local (bi-local) measurements. -/
theorem realQuantumGPT_satisfiesTwoLocalTomography :
    realQuantumGPT.SatisfiesNLocalTomography 2 :=
  fun As => realQuantumGPT_twoLocal_aux As

end Papers.arxiv_2108_11454
