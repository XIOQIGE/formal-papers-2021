module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05174.Defs
public import Papers.arxiv_2102_05174.ParityReduction
public import Papers.arxiv_2102_05174.BlochSphere

import Mathlib.MeasureTheory.Integral.Prod

/-!
# An SQ learner for product states

This module completes Section 5 of Gollakota–Liang (`arXiv:2102.05174`) on top of
`Papers.«arxiv-2102.05174».BlochSphere`:

* Multi-qubit product matrices and product states (`productMatrix`, `productState`), single-qubit
  embeddings (`embedQubitMat`, `embedQubitPOVM`), and reduced density matrices (`reducedMatrix`,
  `reducedState`).
* Single-qubit Haar-random product measurement distribution `D` (`singleQubitHaarPOVM`,
  `uniformFinMeasure`, `singleQubitHaarMeasure`).
* Lemma 5.4 (`lemma:error_product_state`, `sqLoss_productState_eq` and general-state
  `sqLoss_reducedState_eq` covering the remark at `main.tex:403`).
* Exact `3n` statistical queries (`blochCoordQuery`, `measurePConceptExpect_blochCoordQuery`),
  Bloch-ball projection (`blochProject`, `norm_blochProject_sub_le`), repaired Theorem 5.5
  (`productState_sq_learns`: `3n` queries at tolerance `√ε / (2n)` achieve squared loss `≤ ε`, and
  at `√ε / n` achieve `≤ 4ε` via `productState_sq_learns_four_mul`), the public counterexample
  `productState_sq_literal_counterexample` to the literal `√ε / n` statement in `main.tex:508–535`,
  and the simplified `n`-query exact computational-basis learner (`compBasis_sq_learns`,
  `main.tex:537`).
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Complex MeasureTheory Metric Set Finset
open Cslib Cslib.BitString Cslib.Quantum Cslib.MachineLearning
open Cslib.MachineLearning.StatisticalQuery
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace ComplexOrder MatrixOrder

/-! ### Multi-qubit product states, reduced density matrices, and single-qubit measurements -/

/-- Map `Bool` to `Fin 2` (`false ↦ 0` for `|0⟩`, `true ↦ 1` for `|1⟩`). -/
@[expose] def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

/-- Map `Fin 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def fin2ToBool (i : Fin 2) : Bool := decide (i = 1)

theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

theorem boolToFin2_fin2ToBool (i : Fin 2) : boolToFin2 (fin2ToBool i) = i := by
  fin_cases i <;> rfl

/-- Tensor product of `n` single-qubit `2 × 2` matrices on `Fin n → Bool`. -/
def productMatrix {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b => ∏ i : Fin n, A i (boolToFin2 (a i)) (boolToFin2 (b i))

theorem productMatrix_apply {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin n → Bool) :
    productMatrix A a b = ∏ i : Fin n, A i (boolToFin2 (a i)) (boolToFin2 (b i)) := by
  rfl

theorem productMatrix_one (n : ℕ) :
    productMatrix (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext a b
  rw [productMatrix_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    exact Finset.prod_eq_one fun i _ => by simp
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : boolToFin2 (a i) ≠ boolToFin2 (b i) := fun h =>
      hi (by simpa [fin2ToBool_boolToFin2] using congrArg fin2ToBool h)
    simp [hne]

theorem productMatrix_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (productMatrix A)ᴴ = productMatrix (fun i => (A i)ᴴ) := by
  ext a b
  simp only [conjTranspose_apply, productMatrix_apply, star_prod]

theorem productMatrix_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    productMatrix A * productMatrix B = productMatrix (fun i => A i * B i) := by
  ext a b
  simp only [Matrix.mul_apply, productMatrix_apply]
  have hprod : (∑ c : Fin n → Bool,
      (∏ i : Fin n, A i (boolToFin2 (a i)) (boolToFin2 (c i))) *
        (∏ i : Fin n, B i (boolToFin2 (c i)) (boolToFin2 (b i)))) =
      ∏ i : Fin n, ∑ d : Bool,
        A i (boolToFin2 (a i)) (boolToFin2 d) * B i (boolToFin2 d) (boolToFin2 (b i)) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i d =>
      A i (boolToFin2 (a i)) (boolToFin2 d) * B i (boolToFin2 d) (boolToFin2 (b i))).symm
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_two, boolToFin2, add_comm]

theorem productMatrix_trace {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (productMatrix A).trace = ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, productMatrix_apply]
  rw [← Fintype.prod_sum fun i d => A i (boolToFin2 d) (boolToFin2 d)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_two, boolToFin2, add_comm]

theorem productMatrix_posSemidef {n : ℕ} {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (productMatrix A).PosSemidef := by
  let B : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun i => CFC.sqrt (A i)
  have hB : ∀ i, (B i)ᴴ * B i = A i := fun i => by
    have hH : (B i)ᴴ = B i :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))).isHermitian.eq
    rw [hH]
    exact CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg
  have heq : productMatrix A = (productMatrix B)ᴴ * productMatrix B := by
    rw [productMatrix_conjTranspose, productMatrix_mul]
    congr 1; funext i; exact (hB i).symm
  rw [heq]
  exact posSemidef_conjTranspose_mul_self (productMatrix B)

/-- An `n`-qubit product state `⊗_{i=1}^n ρ_i` constructed from single-qubit states `ρ_i`. -/
noncomputable def productState {n : ℕ} (ρ : Fin n → SingleQubitState) : QuantumState n :=
  ⟨productMatrix (fun i => (ρ i).val),
    ⟨productMatrix_posSemidef fun i => (ρ i).prop.posSemidef, by
      rw [productMatrix_trace]
      exact Finset.prod_eq_one fun i _ => (ρ i).prop.trace_eq_one⟩⟩

theorem productState_val {n : ℕ} (ρ : Fin n → SingleQubitState) :
    (productState ρ).val = productMatrix (fun i => (ρ i).val) := by
  rfl

/-- Embed a single-qubit `2 × 2` matrix `M` on qubit `i`: `I^{⊗ i-1} ⊗ M ⊗ I^{⊗ n-i}`. -/
def embedQubitMat (n : ℕ) (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  productMatrix (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M)

theorem embedQubitMat_one (n : ℕ) (i : Fin n) : embedQubitMat n i 1 = 1 := by
  unfold embedQubitMat
  have h : Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i 1 = fun _ => 1 := by
    funext j; by_cases hj : j = i <;> simp [hj]
  rw [h, productMatrix_one]

theorem embedQubitMat_mul (n : ℕ) (i : Fin n) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    embedQubitMat n i M * embedQubitMat n i N = embedQubitMat n i (M * N) := by
  unfold embedQubitMat
  rw [productMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem embedQubitMat_add (n : ℕ) (i : Fin n) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    embedQubitMat n i (M + N) = embedQubitMat n i M + embedQubitMat n i N := by
  ext a b
  simp only [embedQubitMat, productMatrix_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ∏ j ∈ Finset.univ.erase i,
        Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i X j
          (boolToFin2 (a j)) (boolToFin2 (b j)) =
      ∏ j ∈ Finset.univ.erase i,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (boolToFin2 (a j)) (boolToFin2 (b j)) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest (M + N), hrest M, hrest N]
  simp only [Function.update_self, Matrix.add_apply]
  ring

theorem embedQubitMat_posSemidef (n : ℕ) (i : Fin n) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.PosSemidef) : (embedQubitMat n i M).PosSemidef := by
  refine productMatrix_posSemidef fun j => ?_
  by_cases hj : j = i
  · subst hj; simpa using hM
  · simp [hj, Matrix.PosSemidef.one]

theorem embedQubitMat_zero (n : ℕ) (i : Fin n) : embedQubitMat n i 0 = 0 := by
  ext x y
  simp only [embedQubitMat, productMatrix_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem embedQubitMat_conjTranspose (n : ℕ) (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedQubitMat n i M)ᴴ = embedQubitMat n i Mᴴ := by
  unfold embedQubitMat
  rw [productMatrix_conjTranspose]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem embedQubitMat_mul_productMatrix_mul (n : ℕ) (i : Fin n)
    (L R : Matrix (Fin 2) (Fin 2) ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    embedQubitMat n i L * productMatrix A * embedQubitMat n i R =
      productMatrix (Function.update A i (L * A i * R)) := by
  unfold embedQubitMat
  rw [productMatrix_mul, productMatrix_mul]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem trace_embedQubitMat_mul_embedQubitMat_same (n : ℕ) (i : Fin n)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedQubitMat n i M * embedQubitMat n i N).trace = (2 : ℂ) ^ (n - 1) * (M * N).trace := by
  rw [embedQubitMat_mul, embedQubitMat, productMatrix_trace,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hrest : ∏ j ∈ Finset.univ.erase i,
      (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i (M * N) j).trace =
      (2 : ℂ) ^ (n - 1) := by
    have hcongr : ∏ j ∈ Finset.univ.erase i,
        (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i (M * N) j).trace =
        ∏ _j ∈ Finset.univ.erase i, (2 : ℂ) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), trace_one]; simp
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  rw [hrest, mul_comm]

theorem trace_embedQubitMat_mul_embedQubitMat_ne (n : ℕ) {k i : Fin n} (hki : k ≠ i)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedQubitMat n k M * embedQubitMat n i N).trace =
      (2 : ℂ) ^ (n - 2) * M.trace * N.trace := by
  unfold embedQubitMat
  rw [productMatrix_mul, productMatrix_trace]
  let f : Fin n → ℂ := fun j =>
    (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) k M j *
      Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i N j).trace
  change ∏ j : Fin n, f j = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k),
    ← Finset.mul_prod_erase (Finset.univ.erase k) f
      (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)]
  have hfk : f k = M.trace := by simp [f, hki]
  have hfi : f i = N.trace := by simp [f, hki.symm]
  have hrest : ∏ j ∈ (Finset.univ.erase k).erase i, f j = (2 : ℂ) ^ (n - 2) := by
    have hcongr : ∏ j ∈ (Finset.univ.erase k).erase i, f j =
        ∏ _j ∈ (Finset.univ.erase k).erase i, (2 : ℂ) :=
      Finset.prod_congr rfl fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [f, hjk, hji, trace_one]
    rw [hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩),
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]
  rw [hfk, hfi, hrest]; ring

/-- Reduced `2 × 2` matrix `Tr_{-i}(A)` on qubit `i` (partial trace over all qubits `j ≠ i`). -/
def reducedMatrix {n : ℕ} (i : Fin n) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r s =>
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
      A (Function.update x i (fin2ToBool r)) (Function.update x i (fin2ToBool s))

theorem trace_embedQubitMat_mul {n : ℕ} (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (embedQubitMat n i M * A).trace = (M * reducedMatrix i A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, embedQubitMat, productMatrix_apply,
    reducedMatrix, Matrix.of_apply]
  have hprod_entry (a b : Fin n → Bool) :
      (∏ j : Fin n, Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M j
        (boolToFin2 (a j)) (boolToFin2 (b j))) =
      if ∀ j, j ≠ i → a j = b j then M (boolToFin2 (a i)) (boolToFin2 (b i)) else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    by_cases h : ∀ j, j ≠ i → a j = b j
    · rw [ite_eq_left h]
      have h1 : ∏ j ∈ Finset.univ.erase i,
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M j
            (boolToFin2 (a j)) (boolToFin2 (b j)) = 1 :=
        Finset.prod_eq_one fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), h j (Finset.ne_of_mem_erase hj)]
          simp
      rw [h1, mul_one]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hji, hne⟩ := h
      have h0 : ∏ l ∈ Finset.univ.erase i,
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M l
            (boolToFin2 (a l)) (boolToFin2 (b l)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
        rw [Function.update_of_ne hji]
        have hne2 : boolToFin2 (a j) ≠ boolToFin2 (b j) := fun hc =>
          hne (by simpa [fin2ToBool_boolToFin2] using congrArg fin2ToBool hc)
        simp [hne2]
      rw [h0, mul_zero]
  simp_rw [hprod_entry]
  let S := Finset.univ.filter (fun x : Fin n → Bool => x i = false)
  have hsum_a (a : Fin n → Bool) :
      (∑ b : Fin n → Bool,
        (if ∀ j, j ≠ i → a j = b j then M (boolToFin2 (a i)) (boolToFin2 (b i)) else 0) * A b a) =
      ∑ s : Fin 2, M (boolToFin2 (a i)) s *
        A (Function.update a i (fin2ToBool s)) a := by
    have hsplit : (∑ b : Fin n → Bool,
        (if ∀ j, j ≠ i → a j = b j then M (boolToFin2 (a i)) (boolToFin2 (b i)) else 0) * A b a) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => ∀ j, j ≠ i → a j = b j),
          M (boolToFin2 (a i)) (boolToFin2 (b i)) * A b a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [hsplit]
    refine Finset.sum_nbij' (fun b => boolToFin2 (b i))
      (fun s => Function.update a i (fin2ToBool s)) ?_ ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_univ _
    · intro s _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hji => ?_⟩
      rw [Function.update_of_ne hji]
    · intro b hb
      have hcond := (Finset.mem_filter.mp hb).2
      funext j
      by_cases hji : j = i
      · subst hji; simp [fin2ToBool_boolToFin2]
      · rw [Function.update_of_ne hji, hcond j hji]
    · intro s _; simp [boolToFin2_fin2ToBool]
    · intro b hb
      have hcond := (Finset.mem_filter.mp hb).2
      have hb_eq : Function.update a i (fin2ToBool (boolToFin2 (b i))) = b := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [fin2ToBool_boolToFin2]
        · rw [Function.update_of_ne hji, hcond j hji]
      rw [hb_eq]
  simp_rw [hsum_a]
  have hbij : (∑ a : Fin n → Bool, ∑ s : Fin 2,
      M (boolToFin2 (a i)) s * A (Function.update a i (fin2ToBool s)) a) =
      ∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ S,
        ∑ s : Fin 2, M p.1 s *
          A (Function.update p.2 i (fin2ToBool s)) (Function.update p.2 i (fin2ToBool p.1)) := by
    refine Finset.sum_nbij' (fun a => (boolToFin2 (a i), Function.update a i false))
      (fun p => Function.update p.2 i (fin2ToBool p.1)) ?_ ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp⟩⟩
    · intro p _; exact Finset.mem_univ _
    · intro a _
      funext j
      by_cases hji : j = i
      · subst hji; simp [fin2ToBool_boolToFin2]
      · simp [hji]
    · intro p hp
      have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      refine Prod.ext (by simp [boolToFin2_fin2ToBool]) (funext fun j => ?_)
      by_cases hji : j = i
      · subst hji; simp [hp2]
      · simp [hji]
    · intro a _
      refine Finset.sum_congr rfl fun s _ => ?_
      have hupd1 : Function.update (Function.update a i false) i (fin2ToBool s) =
          Function.update a i (fin2ToBool s) := Function.update_idem _ _ _
      have hupd2 : Function.update (Function.update a i false) i (fin2ToBool (boolToFin2 (a i))) =
          a := by
        rw [fin2ToBool_boolToFin2, Function.update_idem, Function.update_eq_self]
      rw [hupd1, hupd2]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]

/-- Reduced single-qubit density matrix `ρ_i = Tr_{-i}(ρ)` of any `n`-qubit quantum state `ρ`. -/
noncomputable def reducedState {n : ℕ} (i : Fin n) (ρ : QuantumState n) : SingleQubitState :=
  ⟨reducedMatrix i ρ.val, by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
      · ext r s
        simp only [conjTranspose_apply, reducedMatrix, Matrix.of_apply, star_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact congrFun (congrFun ρ.prop.posSemidef.isHermitian.eq _) _
      · let S := Finset.univ.filter (fun x : Fin n → Bool => x i = false)
        have hexpand : star v ⬝ᵥ (reducedMatrix i ρ.val).mulVec v =
            ∑ x ∈ S,
              let w : (Fin n → Bool) → ℂ := fun y =>
                if ∀ j, j ≠ i → y j = x j then v (boolToFin2 (y i)) else 0
              star w ⬝ᵥ ρ.val.mulVec w := by
          simp only [dotProduct, mulVec, reducedMatrix, Matrix.of_apply, Pi.star_apply]
          have hrhs (x : Fin n → Bool) (_hx : x ∈ S) :
              (∑ y : Fin n → Bool,
                star (if ∀ j, j ≠ i → y j = x j then v (boolToFin2 (y i)) else 0) *
                  ∑ z : Fin n → Bool, ρ.val y z *
                    (if ∀ j, j ≠ i → z j = x j then v (boolToFin2 (z i)) else 0)) =
              ∑ r : Fin 2, star (v r) *
                ∑ s : Fin 2, ρ.val (Function.update x i (fin2ToBool r))
                  (Function.update x i (fin2ToBool s)) * v s := by
            have hcol (y : Fin n → Bool) :
                (∑ z : Fin n → Bool, ρ.val y z *
                  (if ∀ j, j ≠ i → z j = x j then v (boolToFin2 (z i)) else 0)) =
                ∑ s : Fin 2, ρ.val y (Function.update x i (fin2ToBool s)) * v s := by
              have hf : (∑ z : Fin n → Bool, ρ.val y z *
                  (if ∀ j, j ≠ i → z j = x j then v (boolToFin2 (z i)) else 0)) =
                  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∀ j, j ≠ i → z j = x j),
                    ρ.val y z * v (boolToFin2 (z i)) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
              rw [hf]
              refine Finset.sum_nbij' (fun z => boolToFin2 (z i))
                (fun s => Function.update x i (fin2ToBool s)) ?_ ?_ ?_ ?_ ?_
              · intro z _; exact Finset.mem_univ _
              · intro s _
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hji =>
                  Function.update_of_ne hji _ _⟩
              · intro z hz
                have hc := (Finset.mem_filter.mp hz).2
                funext j
                by_cases hji : j = i
                · subst hji; simp [fin2ToBool_boolToFin2]
                · rw [Function.update_of_ne hji, hc j hji]
              · intro s _; simp [boolToFin2_fin2ToBool]
              · intro z hz
                have hc := (Finset.mem_filter.mp hz).2
                have hz_eq : Function.update x i (fin2ToBool (boolToFin2 (z i))) = z := by
                  funext j
                  by_cases hji : j = i
                  · subst hji; simp [fin2ToBool_boolToFin2]
                  · rw [Function.update_of_ne hji, hc j hji]
                rw [hz_eq]
            simp_rw [hcol]
            have hf : (∑ y : Fin n → Bool,
                star (if ∀ j, j ≠ i → y j = x j then v (boolToFin2 (y i)) else 0) *
                  ∑ s : Fin 2, ρ.val y (Function.update x i (fin2ToBool s)) * v s) =
                ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ∀ j, j ≠ i → y j = x j),
                  star (v (boolToFin2 (y i))) *
                    ∑ s : Fin 2, ρ.val y (Function.update x i (fin2ToBool s)) * v s := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
            rw [hf]
            refine Finset.sum_nbij' (fun y => boolToFin2 (y i))
              (fun r => Function.update x i (fin2ToBool r)) ?_ ?_ ?_ ?_ ?_
            · intro y _; exact Finset.mem_univ _
            · intro r _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hji =>
                Function.update_of_ne hji _ _⟩
            · intro y hy
              have hc := (Finset.mem_filter.mp hy).2
              funext j
              by_cases hji : j = i
              · subst hji; simp [fin2ToBool_boolToFin2]
              · rw [Function.update_of_ne hji, hc j hji]
            · intro r _; simp [boolToFin2_fin2ToBool]
            · intro y hy
              have hc := (Finset.mem_filter.mp hy).2
              have hy_eq : Function.update x i (fin2ToBool (boolToFin2 (y i))) = y := by
                funext j
                by_cases hji : j = i
                · subst hji; simp [fin2ToBool_boolToFin2]
                · rw [Function.update_of_ne hji, hc j hji]
              rw [hy_eq]
          rw [Finset.sum_congr rfl hrhs]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          exact Finset.sum_comm
        rw [hexpand]
        exact Finset.sum_nonneg fun x _ =>
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.prop.posSemidef).2 _
    · have h := trace_embedQubitMat_mul i 1 ρ.val
      rw [embedQubitMat_one, Matrix.one_mul, Matrix.one_mul, ρ.prop.trace_eq_one] at h
      exact h.symm⟩

theorem reducedState_productState {n : ℕ} (i : Fin n) (ρ : Fin n → SingleQubitState) :
    reducedState i (productState ρ) = ρ i := by
  apply Subtype.ext
  ext r s
  simp only [reducedState, reducedMatrix, Matrix.of_apply, productState_val, productMatrix_apply]
  have hterm (x : Fin n → Bool) :
      (∏ j : Fin n, (ρ j).val (boolToFin2 (Function.update x i (fin2ToBool r) j))
        (boolToFin2 (Function.update x i (fin2ToBool s) j))) =
      (ρ i).val r s *
        ∏ j ∈ Finset.univ.erase i, (ρ j).val (boolToFin2 (x j)) (boolToFin2 (x j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, boolToFin2_fin2ToBool]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
      ∏ j ∈ Finset.univ.erase i, (ρ j).val (boolToFin2 (x j)) (boolToFin2 (x j))) = 1 := by
    let e : { j : Fin n // j ≠ i } → Bool → ℂ := fun j d =>
      (ρ j.1).val (boolToFin2 d) (boolToFin2 d)
    have hbij : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
        ∏ j ∈ Finset.univ.erase i, (ρ j).val (boolToFin2 (x j)) (boolToFin2 (x j))) =
        ∑ y : { j : Fin n // j ≠ i } → Bool,
          ∏ j : { j : Fin n // j ≠ i }, e j (y j) := by
      refine Finset.sum_nbij' (fun x j => x j.1)
        (fun y j => if h : j = i then false else y ⟨j, h⟩) ?_ ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro x hx
        have hxi := (Finset.mem_filter.mp hx).2
        funext j
        by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [hji]
      · intro y _; funext ⟨j, hj⟩; simp [hj]
      · intro x _
        exact Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i)
          (fun j => by simp)
          (fun j => (ρ j).val (boolToFin2 (x j)) (boolToFin2 (x j)))
    rw [hbij, ← Fintype.prod_sum e]
    refine Finset.prod_eq_one fun j _ => ?_
    have htr := (ρ j.1).prop.trace_eq_one
    simpa [e, Matrix.trace, Matrix.diag, Fintype.sum_bool, Fin.sum_univ_two, boolToFin2,
      add_comm] using htr
  rw [hsum, mul_one]

/-- Embed a single-qubit two-outcome POVM on qubit `i` of an `n`-qubit system. -/
noncomputable def embedQubitPOVM (n : ℕ) (i : Fin n) (M : POVM Bool (Fin 2)) :
    TwoOutcomePOVM n where
  effect b := embedQubitMat n i (M.effect b)
  posSemidef b := embedQubitMat_posSemidef n i (M.posSemidef b)
  sum_effect := by
    rw [Fintype.sum_bool, ← embedQubitMat_add, ← Fintype.sum_bool, M.sum_effect, embedQubitMat_one]

theorem quantumPConcept_embedQubitPOVM {n : ℕ} (i : Fin n) (M : POVM Bool (Fin 2))
    (ρ : QuantumState n) :
    quantumPConcept ρ.val (embedQubitPOVM n i M) =
      2 * (M.effect false * (reducedState i ρ).val).trace.re - 1 := by
  rw [quantumPConcept_eq]
  change 2 * (embedQubitMat n i (M.effect false) * ρ.val).trace.re - 1 = _
  rw [trace_embedQubitMat_mul]
  rfl

/-- Single-qubit Haar-random projective measurement on qubit `p.1` using unitary `p.2 ∈ U(2)`. -/
noncomputable def singleQubitHaarPOVM (n : ℕ) :
    Fin n × Matrix.unitaryGroup (Fin 2) ℂ → TwoOutcomePOVM n :=
  fun p => embedQubitPOVM n p.1 (unitaryPOVM p.2)

/-- Uniform probability measure on `Fin n` (for `n > 0`). -/
noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ENNReal)⁻¹) • Measure.count

/-- The measurement distribution `D = (1/n) ∑_{i=1}^n I^{⊗ i-1} ⊗ D' ⊗ I^{⊗ n-i}` (`main.tex:401`)
on `Fin n × U(2)`. -/
noncomputable def singleQubitHaarMeasure (n : ℕ) :
    Measure (Fin n × Matrix.unitaryGroup (Fin 2) ℂ) :=
  (uniformFinMeasure n).prod haarUnitary2Prob

theorem isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformFinMeasure n) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure, _root_.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

theorem isProbabilityMeasure_singleQubitHaarMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (singleQubitHaarMeasure n) := by
  have _ := isProbabilityMeasure_uniformFinMeasure hn
  exact Measure.prod.instIsProbabilityMeasure _ _

private theorem integral_uniformFinMeasure {n : ℕ} (f : Fin n → ℝ) :
    ∫ i, f i ∂uniformFinMeasure n = (n : ℝ)⁻¹ * ∑ i : Fin n, f i := by
  rw [uniformFinMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  congr 1
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Measure.real]

private theorem integral_singleQubitHaarMeasure {n : ℕ} (hn : 0 < n)
    {f : Fin n × Matrix.unitaryGroup (Fin 2) ℂ → ℝ}
    (hf : Integrable f (singleQubitHaarMeasure n)) :
    ∫ p, f p ∂singleQubitHaarMeasure n =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∫ U, f (i, U) ∂haarUnitary2Prob := by
  have _ := isProbabilityMeasure_uniformFinMeasure hn
  rw [singleQubitHaarMeasure, MeasureTheory.integral_prod f hf, integral_uniformFinMeasure,
    one_div]

/-! ### Lemma 5.4 (`lemma:error_product_state`) and Remark (`main.tex:403`) -/

theorem quantumPConcept_singleQubitHaarPOVM {n : ℕ} (ρ : QuantumState n)
    (p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ) :
    quantumPConcept ρ.val (singleQubitHaarPOVM n p) =
      ⟪blochVec (reducedState p.1 ρ).val,
        (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  rw [singleQubitHaarPOVM, quantumPConcept_embedQubitPOVM, unitaryPOVM_effect_false]
  have hρ := ofBlochVec_blochVec (reducedState p.1 ρ).prop.posSemidef.isHermitian
    (reducedState p.1 ρ).prop.trace_eq_one
  conv_lhs => rw [unitaryProj_eq_ofBlochVec, ← hρ, trace_ofBlochVec_mul_ofBlochVec, real_inner_comm]
  norm_cast; ring

/-- **General-state version of Lemma 5.4 (Remark, `main.tex:403`)**:
for any two `n`-qubit states `ρ` and `σ` (`n > 0`), the squared loss under `D` depends only on
their single-qubit reduced density matrices `ρ_i, σ_i` and equals
`(4 / (3n)) ∑_i ‖ρ_i - σ_i‖_tr^2`. -/
theorem sqLoss_reducedState_eq {n : ℕ} (hn : 0 < n) (ρ σ : QuantumState n) :
    measureSqLoss (singleQubitHaarMeasure n)
      (fun p => quantumPConcept ρ.val (singleQubitHaarPOVM n p))
      (fun p => quantumPConcept σ.val (singleQubitHaarPOVM n p)) =
      (4 / (3 * (n : ℝ))) *
        ∑ i : Fin n, traceDistance (reducedState i ρ).val (reducedState i σ).val ^ 2 := by
  rw [measureSqLoss_eq_integral]
  have hrew : (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
      (quantumPConcept ρ.val (singleQubitHaarPOVM n p) -
        quantumPConcept σ.val (singleQubitHaarPOVM n p)) ^ 2) =
      fun p => ⟪blochVec (reducedState p.1 ρ).val - blochVec (reducedState p.1 σ).val,
        (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2 := by
    funext p
    rw [quantumPConcept_singleQubitHaarPOVM, quantumPConcept_singleQubitHaarPOVM, inner_sub_left]
  rw [hrew]
  have _ := isProbabilityMeasure_singleQubitHaarMeasure hn
  have hint : Integrable (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
      ⟪blochVec (reducedState p.1 ρ).val - blochVec (reducedState p.1 σ).val,
        (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2)
      (singleQubitHaarMeasure n) := by
    refine Integrable.of_bound ?_ 4 (Filter.Eventually.of_forall fun p => ?_)
    · refine ((Continuous.inner ?_ ?_).pow 2).aestronglyMeasurable
      · exact (continuous_of_discreteTopology (f := fun i : Fin n =>
          blochVec (reducedState i ρ).val - blochVec (reducedState i σ).val)).comp continuous_fst
      · exact continuous_subtype_val.comp (continuous_unitaryBlochVec.comp continuous_snd)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hu : ‖(unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
      have hsub : ‖blochVec (reducedState p.1 ρ).val - blochVec (reducedState p.1 σ).val‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          linarith [norm_blochVec_le_one (reducedState p.1 ρ),
            norm_blochVec_le_one (reducedState p.1 σ)])
      have hin : |⟪blochVec (reducedState p.1 ρ).val - blochVec (reducedState p.1 σ).val,
          (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ| ≤ 2 :=
        (abs_real_inner_le_norm _ _).trans (by simpa [hu] using hsub)
      have hsq : |⟪blochVec (reducedState p.1 ρ).val - blochVec (reducedState p.1 σ).val,
          (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ| ^ 2 ≤ 4 := by
        nlinarith [abs_nonneg ⟪blochVec (reducedState p.1 ρ).val -
          blochVec (reducedState p.1 σ).val,
          (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ]
      rwa [sq_abs] at hsq
  rw [integral_singleQubitHaarMeasure hn hint]
  have hinner (i : Fin n) :
      ∫ U, ⟪blochVec (reducedState i ρ).val - blochVec (reducedState i σ).val,
        (unitaryBlochVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2 ∂haarUnitary2Prob =
      (4 / 3 : ℝ) * traceDistance (reducedState i ρ).val (reducedState i σ).val ^ 2 := by
    let v := blochVec (reducedState i ρ).val - blochVec (reducedState i σ).val
    let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun u => ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2
    have hg_cont : Continuous g := (continuous_const.inner continuous_subtype_val).pow 2
    have hpush : ∫ U, g (unitaryBlochVec U) ∂haarUnitary2Prob =
        ∫ u, g u ∂(haarUnitary2Prob.map unitaryBlochVec) :=
      (MeasureTheory.integral_map continuous_unitaryBlochVec.measurable.aemeasurable
        hg_cont.aestronglyMeasurable).symm
    change ∫ U, g (unitaryBlochVec U) ∂haarUnitary2Prob = _
    rw [hpush, map_unitaryBlochVec_haarUnitary2Prob, integral_sq_inner_uniformSphere,
      traceDistance_singleQubit_eq_half_norm_blochVec]
    dsimp only [v]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  ring

/-- **Lemma 5.4 (`lemma:error_product_state`)**:
for any `n`-qubit product states `ρ = ⊗_i ρ_i` and `σ = ⊗_i σ_i` (`n > 0`),
`E_{E ∼ D}[(f_ρ(E) - f_σ(E))^2] = (4 / (3n)) ∑_i ‖ρ_i - σ_i‖_tr^2`. -/
theorem sqLoss_productState_eq {n : ℕ} (hn : 0 < n) (ρ σ : Fin n → SingleQubitState) :
    measureSqLoss (singleQubitHaarMeasure n)
      (fun p => quantumPConcept (productState ρ).val (singleQubitHaarPOVM n p))
      (fun p => quantumPConcept (productState σ).val (singleQubitHaarPOVM n p)) =
      (4 / (3 * (n : ℝ))) * ∑ i : Fin n, traceDistance (ρ i).val (σ i).val ^ 2 := by
  rw [sqLoss_reducedState_eq hn]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reducedState_productState, reducedState_productState]

/-! ### Theorem 5.5 (`main.tex:508–538`): Product-state SQ learner, counterexample & repair -/

/-- The `3n` statistical queries `φ_{i, j}` from `main.tex:514`:
`φ_{i, j}(E, Y) = sgn((1 / 2^{n-1}) Tr(E · (I^{⊗i-1} ⊗ (I + P_j)/2 ⊗ I^{⊗n-i})) - 1/2) · Y`. -/
noncomputable def blochCoordQuery (n : ℕ) (i : Fin n) (j : Fin 3) :
    Query (Fin n × Matrix.unitaryGroup (Fin 2) ℂ) where
  toFun p b :=
    Real.sign ((1 / (2 : ℝ) ^ (n - 1)) *
      ((singleQubitHaarPOVM n p).effect false *
        embedQubitMat n i (ofBlochVec (WithLp.toLp 2 (Pi.single j 1)))).trace.re - 1 / 2) *
      signVal b
  abs_le_one' p b := by
    rw [abs_mul]
    have h1 := abs_real_sign_le_one ((1 / (2 : ℝ) ^ (n - 1)) *
      ((singleQubitHaarPOVM n p).effect false *
        embedQubitMat n i (ofBlochVec (WithLp.toLp 2 (Pi.single j 1)))).trace.re - 1 / 2)
    have h2 : |signVal b| = 1 := by cases b <;> simp [signVal_false, signVal_true]
    rw [h2, mul_one]
    exact h1

/-- Exact expectation of `blochCoordQuery n i j` (`main.tex:521`):
`E[φ_{i, j}] = (1 / (2n)) Tr(P_j ρ_i) = (1 / (2n)) (blochVec ρ_i)_j`. -/
theorem measurePConceptExpect_blochCoordQuery {n : ℕ} (hn : 0 < n) (i : Fin n) (j : Fin 3)
    (ρ : QuantumState n) :
    measurePConceptExpect (singleQubitHaarMeasure n)
      (fun p => quantumPConcept ρ.val (singleQubitHaarPOVM n p)) (blochCoordQuery n i j) =
      (1 / (2 * (n : ℝ))) * (blochVec (reducedState i ρ).val).ofLp j := by
  rw [measurePConceptExpect_eq_integral]
  let ej : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 (Pi.single j 1), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 (Pi.single j 1) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [bloch_norm_sq_eq_dotProduct]; fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j 1) : EuclideanSpace ℝ (Fin 3))]⟩
  have hcond (p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ) :
      queryCondExpect (blochCoordQuery n i j) p (quantumPConcept ρ.val (singleQubitHaarPOVM n p)) =
      if p.1 = i then
        Real.sign ((unitaryProj p.2 *
            ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) *
          (2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2))
      else 0 := by
    rw [queryCondExpect_eq_weighted]
    have hq_val (b : Bool) : blochCoordQuery n i j p b =
        Real.sign ((1 / (2 : ℝ) ^ (n - 1)) *
          ((singleQubitHaarPOVM n p).effect false *
            embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re - 1 / 2) *
          signVal b := rfl
    have hq_simp : (1 + quantumPConcept ρ.val (singleQubitHaarPOVM n p)) / 2 *
          blochCoordQuery n i j p false +
        (1 - quantumPConcept ρ.val (singleQubitHaarPOVM n p)) / 2 *
          blochCoordQuery n i j p true =
        Real.sign ((1 / (2 : ℝ) ^ (n - 1)) *
          ((singleQubitHaarPOVM n p).effect false *
            embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re - 1 / 2) *
          quantumPConcept ρ.val (singleQubitHaarPOVM n p) := by
      rw [hq_val false, hq_val true, signVal_false, signVal_true]
      ring
    rw [hq_simp]
    by_cases hpi : p.1 = i
    · rw [ite_eq_left hpi]
      have htr : ((singleQubitHaarPOVM n p).effect false *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re =
          (2 : ℝ) ^ (n - 1) *
            (unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re := by
        have h := trace_embedQubitMat_mul_embedQubitMat_same n i (unitaryProj p.2)
          (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))
        rw [singleQubitHaarPOVM]
        change (embedQubitMat n p.1 ((unitaryPOVM p.2).effect false) *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re = _
        rw [unitaryPOVM_effect_false, hpi, h]
        rw [show (2 : ℂ) ^ (n - 1) = (((2 : ℝ) ^ (n - 1) : ℝ) : ℂ) by norm_cast,
          Complex.re_ofReal_mul]
      rw [htr]
      have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hcancel : 1 / (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1) *
          (unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re) =
          (unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re := by
        field_simp [h2ne]
      rw [hcancel]
      congr 1
      rw [singleQubitHaarPOVM, hpi, quantumPConcept_embedQubitPOVM, unitaryPOVM_effect_false]
      ring
    · rw [ite_eq_right hpi]
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        exact hpi (Subsingleton.elim p.1 i)
      have htr : ((singleQubitHaarPOVM n p).effect false *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re =
          (2 : ℝ) ^ (n - 2) := by
        have h := trace_embedQubitMat_mul_embedQubitMat_ne n hpi (unitaryProj p.2)
          (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))
        rw [singleQubitHaarPOVM]
        change (embedQubitMat n p.1 ((unitaryPOVM p.2).effect false) *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re = _
        rw [unitaryPOVM_effect_false, h, unitaryProj_eq_ofBlochVec, trace_ofBlochVec,
          trace_ofBlochVec, mul_one, mul_one]
        norm_cast
      rw [htr]
      have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have h2ne : (2 : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hzero : 1 / (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 2) - 1 / 2 = 0 := by
        rw [hpow]; field_simp [h2ne]; ring
      rw [hzero, Real.sign_zero, zero_mul]
  simp_rw [hcond]
  have _ := isProbabilityMeasure_singleQubitHaarMeasure hn
  have hint : Integrable (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
      if p.1 = i then
        Real.sign ((unitaryProj p.2 *
            ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) *
          (2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2))
      else 0) (singleQubitHaarMeasure n) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · have hmeas : Measurable (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
          if p.1 = i then
            Real.sign ((unitaryProj p.2 *
              ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) *
              (2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2))
          else 0) := by
        refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_
          measurable_const
        have h1 : Measurable (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
            (unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) := by
          have hrew : (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
              (unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) =
              fun p => (1 / 2) * ⟪(ej : EuclideanSpace ℝ (Fin 3)),
                (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
            funext p
            rw [unitaryProj_eq_ofBlochVec, trace_ofBlochVec_mul_ofBlochVec, real_inner_comm]
            norm_cast; ring
          rw [hrew]
          exact (continuous_const.mul (continuous_const.inner
            (continuous_subtype_val.comp
              (continuous_unitaryBlochVec.comp continuous_snd)))).measurable
        have h2 : Measurable (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
            2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2)) := by
          have hrew : (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ =>
              2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2)) =
              fun p => ⟪blochVec (reducedState i ρ).val,
                (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
            funext p
            have hρ := ofBlochVec_blochVec (reducedState i ρ).prop.posSemidef.isHermitian
              (reducedState i ρ).prop.trace_eq_one
            conv_lhs =>
              rw [unitaryProj_eq_ofBlochVec, ← hρ, trace_ofBlochVec_mul_ofBlochVec, real_inner_comm]
            norm_cast; ring
          rw [hrew]
          exact (continuous_const.inner
            (continuous_subtype_val.comp
              (continuous_unitaryBlochVec.comp continuous_snd))).measurable
        exact (measurable_real_sign.comp h1).mul h2
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul]
        have h1 := abs_real_sign_le_one
          ((unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2)
        have h2 : |2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2)| ≤ 1 := by
          have hρ := ofBlochVec_blochVec (reducedState i ρ).prop.posSemidef.isHermitian
            (reducedState i ρ).prop.trace_eq_one
          have heq : 2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2) =
              ⟪blochVec (reducedState i ρ).val,
                (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
            conv_lhs =>
              rw [unitaryProj_eq_ofBlochVec, ← hρ, trace_ofBlochVec_mul_ofBlochVec, real_inner_comm]
            norm_cast; ring
          rw [heq]
          have hu : ‖(unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
          exact (abs_real_inner_le_norm _ _).trans (by
            simpa [hu] using norm_blochVec_le_one (reducedState i ρ))
        nlinarith [abs_nonneg (Real.sign
          ((unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2)),
          abs_nonneg (2 * ((unitaryProj p.2 * (reducedState i ρ).val).trace.re - 1 / 2))]
      · simp
  rw [integral_singleQubitHaarMeasure hn hint]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    have hmul2 : (fun U : Matrix.unitaryGroup (Fin 2) ℂ =>
        Real.sign ((unitaryProj U * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) *
          (2 * ((unitaryProj U * (reducedState i ρ).val).trace.re - 1 / 2))) =
        fun U => 2 * (Real.sign ((unitaryProj U *
          ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re - 1 / 2) *
          ((unitaryProj U * (reducedState i ρ).val).trace.re - 1 / 2)) := by
      funext U; ring
    rw [hmul2, integral_const_mul, haar_random_single_expect]
    have htr : (TauCeti.pauli (ej : EuclideanSpace ℝ (Fin 3)).ofLp *
        (reducedState i ρ).val).trace.re = (blochVec (reducedState i ρ).val).ofLp j := by
      have hρ := ofBlochVec_blochVec (reducedState i ρ).prop.posSemidef.isHermitian
        (reducedState i ρ).prop.trace_eq_one
      conv_lhs =>
        rw [← hρ, trace_pauli_mul_ofBlochVec, Complex.ofReal_re, bloch_inner_eq_dotProduct]
      fin_cases j <;> simp [ej, dotProduct, Fin.sum_univ_three]
    rw [htr]; ring
  · intro k _ hki
    simp [hki]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Radial projection onto the closed unit Bloch ball (`main.tex:534`). -/
noncomputable def blochProject (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v

theorem norm_blochProject_le_one (v : EuclideanSpace ℝ (Fin 3)) : ‖blochProject v‖ ≤ 1 := by
  unfold blochProject
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖v‖ := by linarith [not_le.mp h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Projection onto the unit Bloch ball never increases Euclidean distance to any point in the ball
(`main.tex:534`). -/
theorem norm_blochProject_sub_le (v p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ 1) :
    ‖blochProject v - p‖ ≤ ‖v - p‖ := by
  unfold blochProject
  split_ifs with hv
  · exact le_rfl
  · have hv1 : 1 < ‖v‖ := not_le.mp hv
    have hv_pos : 0 < ‖v‖ := by linarith
    have hinv_le : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le
    have hnorm_proj : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hsq : ‖‖v‖⁻¹ • v - p‖ ^ 2 ≤ ‖v - p‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, hnorm_proj, inner_smul_left]
      simp only [RCLike.conj_to_real]
      have hcs : ⟪v, p⟫_ℝ ≤ ‖v‖ :=
        (real_inner_le_norm v p).trans (by nlinarith [norm_nonneg v])
      have hdiff : ‖v‖ ^ 2 - 2 * ⟪v, p⟫_ℝ + ‖p‖ ^ 2 -
          (1 ^ 2 - 2 * (‖v‖⁻¹ * ⟪v, p⟫_ℝ) + ‖p‖ ^ 2) =
          (‖v‖ ^ 2 - 1) - 2 * (1 - ‖v‖⁻¹) * ⟪v, p⟫_ℝ := by ring
      have hmul : (1 - ‖v‖⁻¹) * ⟪v, p⟫_ℝ ≤ (1 - ‖v‖⁻¹) * ‖v‖ :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
      have hsimp : (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
      nlinarith
    nlinarith [norm_nonneg (‖v‖⁻¹ • v - p), norm_nonneg (v - p)]

/-- Issue a fixed finite family of `k` statistical queries and return the vector of answers. -/
def queryFin {E : Type} : {k : ℕ} → (Fin k → Query E) → SQAlgorithm E (Fin k → ℝ)
  | 0, _ => pure Fin.elim0
  | _ + 1, qs => do
      let a0 ← OracleComp.query (qs 0)
      let rest ← queryFin (fun i => qs i.succ)
      pure (Fin.cons a0 rest)

theorem queryFin_isQueryBounded {E : Type} {k : ℕ} (qs : Fin k → Query E) :
    (queryFin qs).IsQueryBounded k := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ k ih =>
    rw [queryFin]
    exact ((OracleComp.IsCostBounded.query (spec := StatisticalQuery.spec E)
      (cost := fun _ => 1) (qs 0)).bind fun _ =>
        (ih (fun i => qs i.succ)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

theorem mem_supportWith_queryFin {E : Type} {valid : Query E → Set ℝ} {k : ℕ}
    (qs : Fin k → Query E) {ans : Fin k → ℝ}
    (hans : ans ∈ OracleComp.supportWith valid (queryFin qs)) :
    ∀ i : Fin k, ans i ∈ valid (qs i) := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    rw [queryFin, OracleComp.mem_supportWith_bind_iff] at hans
    obtain ⟨a0, ha0, hrest⟩ := hans
    rw [OracleComp.supportWith_query] at ha0
    rw [OracleComp.mem_supportWith_bind_iff] at hrest
    obtain ⟨rest, hrest_mem, hpure⟩ := hrest
    have hEq := OracleComp.eq_of_mem_supportWith_pure hpure
    subst hEq
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha0
    · simpa using ih (fun j => qs j.succ) hrest_mem j

/-- The `3n`-query SQ learner for `n`-qubit product states (and arbitrary states via reduced
density matrices) from Section 5 (`main.tex:508–535`), using Bloch-ball projection
`blochProject`. -/
noncomputable def productStateSQLearner (n : ℕ) :
    SQAlgorithm (Fin n × Matrix.unitaryGroup (Fin 2) ℂ) (QuantumState n) := do
  let ans ← queryFin (fun idx : Fin (n * 3) =>
    let p := finProdFinEquiv.symm idx
    blochCoordQuery n p.1 p.2)
  pure (productState fun i =>
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun j => 2 * (n : ℝ) * ans (finProdFinEquiv (i, j))
    ⟨ofBlochVec (blochProject v),
      (isDensityMatrix_ofBlochVec_iff _).mpr (norm_blochProject_le_one v)⟩)

/-- `productStateSQLearner n` issues exactly `3n` statistical queries. -/
theorem productStateSQLearner_isQueryBounded (n : ℕ) :
    (productStateSQLearner n).IsQueryBounded (3 * n) := by
  unfold productStateSQLearner
  exact ((queryFin_isQueryBounded (fun idx : Fin (n * 3) =>
    let p := finProdFinEquiv.symm idx
    blochCoordQuery n p.1 p.2)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- **General tolerance-to-loss guarantee for `productStateSQLearner`** (valid for ALL `n`-qubit
states, hence both product states and arbitrary states via reduced density matrices):
tolerance `τ` yields squared loss at most `(2 n τ)^2`. -/
theorem productStateSQLearner_sqLoss_le {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    MeasureQuantumSQLearns (singleQubitHaarPOVM n) (productStateSQLearner n)
      (singleQubitHaarMeasure n) Set.univ τ ((2 * (n : ℝ) * τ) ^ 2) := by
  rintro _ ⟨ρ, _, rfl⟩ σ hσ
  unfold productStateSQLearner at hσ
  rw [OracleComp.mem_supportWith_bind_iff] at hσ
  obtain ⟨ans, hans, hpure⟩ := hσ
  have hEq := OracleComp.eq_of_mem_supportWith_pure hpure
  subst hEq
  have hvalid := mem_supportWith_queryFin _ hans
  rw [sqLoss_reducedState_eq hn]
  have hterm (i : Fin n) :
      traceDistance (reducedState i (productState fun k =>
        ⟨ofBlochVec (blochProject (WithLp.toLp 2 fun j =>
          2 * (n : ℝ) * ans (finProdFinEquiv (k, j)))),
          (isDensityMatrix_ofBlochVec_iff _).mpr (norm_blochProject_le_one _)⟩)).val
        (reducedState i ρ).val ^ 2 ≤ (3 / 4 : ℝ) * (2 * (n : ℝ) * τ) ^ 2 := by
    rw [reducedState_productState, traceDistance_singleQubit_eq_half_norm_blochVec]
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun j => 2 * (n : ℝ) * ans (finProdFinEquiv (i, j))
    let r : EuclideanSpace ℝ (Fin 3) := blochVec (reducedState i ρ).val
    change (‖blochVec (ofBlochVec (blochProject v)) - r‖ / 2) ^ 2 ≤ _
    rw [blochVec_ofBlochVec]
    have hproj : ‖blochProject v - r‖ ≤ ‖v - r‖ :=
      norm_blochProject_sub_le v r (norm_blochVec_le_one (reducedState i ρ))
    have hcoord (j : Fin 3) : |v.ofLp j - r.ofLp j| ≤ 2 * (n : ℝ) * τ := by
      have hvj := hvalid (finProdFinEquiv (i, j))
      rw [mem_measurePConceptValid_iff, Equiv.symm_apply_apply] at hvj
      rw [measurePConceptExpect_blochCoordQuery hn i j ρ] at hvj
      have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hrew : v.ofLp j - r.ofLp j =
          (2 * (n : ℝ)) * (ans (finProdFinEquiv (i, j)) - (1 / (2 * (n : ℝ))) * r.ofLp j) := by
        dsimp only [v, r]
        field_simp [h2n_pos.ne']
      rw [hrew, abs_mul, abs_of_pos h2n_pos]
      exact mul_le_mul_of_nonneg_left hvj h2n_pos.le
    have hvsq : ‖v - r‖ ^ 2 ≤ 3 * (2 * (n : ℝ) * τ) ^ 2 := by
      rw [bloch_norm_sq_eq_dotProduct]
      simp only [dotProduct, Fin.sum_univ_three, PiLp.sub_apply]
      have h0 : (v.ofLp 0 - r.ofLp 0) ^ 2 ≤ (2 * (n : ℝ) * τ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
      have h1 : (v.ofLp 1 - r.ofLp 1) ^ 2 ≤ (2 * (n : ℝ) * τ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
      have h2 : (v.ofLp 2 - r.ofLp 2) ^ 2 ≤ (2 * (n : ℝ) * τ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
      nlinarith
    have hprojsq : ‖blochProject v - r‖ ^ 2 ≤ ‖v - r‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hproj 2
    nlinarith
  calc (4 / (3 * (n : ℝ))) *
        ∑ i : Fin n, traceDistance (reducedState i _).val (reducedState i ρ).val ^ 2
      ≤ (4 / (3 * (n : ℝ))) * ∑ _i : Fin n, ((3 / 4 : ℝ) * (2 * (n : ℝ) * τ) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
    _ = (2 * (n : ℝ) * τ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hnR]

/-- **Theorem 5.5 (Sharp repair, `main.tex:508–535`)**:
`productStateSQLearner n` uses `3n` statistical queries of tolerance `τ = √ε / (2n)` and learns
all `n`-qubit product states (and indeed all `n`-qubit states) under the single-qubit Haar-random
measurement distribution `D` up to squared loss `ε`. -/
theorem productState_sq_learns {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    (productStateSQLearner n).IsQueryBounded (3 * n) ∧
      MeasureQuantumSQLearns (singleQubitHaarPOVM n) (productStateSQLearner n)
        (singleQubitHaarMeasure n) (Set.range productState) (Real.sqrt ε / (2 * (n : ℝ))) ε := by
  refine ⟨productStateSQLearner_isQueryBounded n, ?_⟩
  have h := productStateSQLearner_sqLoss_le hn (Real.sqrt ε / (2 * (n : ℝ)))
  have hsq : (2 * (n : ℝ) * (Real.sqrt ε / (2 * (n : ℝ)))) ^ 2 = ε := by
    have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ h2n, Real.sq_sqrt hε]
  rw [hsq] at h
  rintro c ⟨ρ, _, rfl⟩ σ hσ
  exact h _ ⟨ρ, Set.mem_univ _, rfl⟩ σ hσ

/-- **Theorem 5.5 (Loss under the paper's literal tolerance `τ = √ε / n`)**:
at tolerance `τ = √ε / n`, `productStateSQLearner n` achieves squared loss at most `4 ε`. -/
theorem productState_sq_learns_four_mul {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    (productStateSQLearner n).IsQueryBounded (3 * n) ∧
      MeasureQuantumSQLearns (singleQubitHaarPOVM n) (productStateSQLearner n)
        (singleQubitHaarMeasure n) (Set.range productState) (Real.sqrt ε / (n : ℝ)) (4 * ε) := by
  refine ⟨productStateSQLearner_isQueryBounded n, ?_⟩
  have h := productStateSQLearner_sqLoss_le hn (Real.sqrt ε / (n : ℝ))
  have hsq : (2 * (n : ℝ) * (Real.sqrt ε / (n : ℝ))) ^ 2 = 4 * ε := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : 2 * (n : ℝ) * (Real.sqrt ε / (n : ℝ)) = 2 * Real.sqrt ε := by field_simp [hnR]
    rw [h1, mul_pow, Real.sq_sqrt hε]; norm_num
  rw [hsq] at h
  rintro c ⟨ρ, _, rfl⟩ σ hσ
  exact h _ ⟨ρ, Set.mem_univ _, rfl⟩ σ hσ

/-- A statistical query on a measurable space `X` is measurable if `x ↦ φ(x, b)` is measurable for
both Boolean labels `b`. -/
def IsMeasurableQuery {X : Type} [MeasurableSpace X] (φ : Query X) : Prop :=
  ∀ b : Bool, Measurable (fun x => φ.toFun x b)

/-- An SQ algorithm uses only measurable queries if its stateless output depends only on the
oracle's answers to measurable queries. -/
def UsesMeasurableQueries {X H : Type} [MeasurableSpace X] (A : SQAlgorithm X H) : Prop :=
  ∀ answer₁ answer₂ : Query X → ℝ,
    (∀ φ, IsMeasurableQuery φ → answer₁ φ = answer₂ φ) → runSQ A answer₁ = runSQ A answer₂

theorem blochCoordQuery_isMeasurable {n : ℕ} (hn : 0 < n) (i : Fin n) (j : Fin 3) :
    IsMeasurableQuery (blochCoordQuery n i j) := by
  intro b
  let ej : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 (Pi.single j 1), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 (Pi.single j 1) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [bloch_norm_sq_eq_dotProduct]; fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j 1) : EuclideanSpace ℝ (Fin 3))]⟩
  have hfun : (fun p : Fin n × Matrix.unitaryGroup (Fin 2) ℂ => (blochCoordQuery n i j).toFun p b) =
      fun p => (if p.1 = i then
        Real.sign ((1 / 2 : ℝ) * ⟪(ej : EuclideanSpace ℝ (Fin 3)),
          (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) else 0) * signVal b := by
    funext p
    simp only [blochCoordQuery]
    congr 1
    by_cases hpi : p.1 = i
    · rw [ite_eq_left hpi]
      have htr : ((singleQubitHaarPOVM n p).effect false *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re =
          (2 : ℝ) ^ (n - 1) *
            (unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re := by
        have h := trace_embedQubitMat_mul_embedQubitMat_same n i (unitaryProj p.2)
          (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))
        rw [singleQubitHaarPOVM]
        change (embedQubitMat n p.1 ((unitaryPOVM p.2).effect false) *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re = _
        rw [unitaryPOVM_effect_false, hpi, h]
        rw [show (2 : ℂ) ^ (n - 1) = (((2 : ℝ) ^ (n - 1) : ℝ) : ℂ) by norm_cast,
          Complex.re_ofReal_mul]
      change Real.sign (1 / (2 : ℝ) ^ (n - 1) * ((singleQubitHaarPOVM n p).effect false *
        embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re - 1 / 2) = _
      rw [htr]
      have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hcancel : 1 / (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1) *
          (unitaryProj p.2 * ofBlochVec (ej : EuclideanSpace ℝ (Fin 3))).trace.re) - 1 / 2 =
          (1 / 2 : ℝ) * ⟪(ej : EuclideanSpace ℝ (Fin 3)),
            (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
        rw [unitaryProj_eq_ofBlochVec, trace_ofBlochVec_mul_ofBlochVec, real_inner_comm]
        have h1 : 1 / (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1) *
            (((1 + ⟪(ej : EuclideanSpace ℝ (Fin 3)),
              (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) / 2 : ℂ)).re) =
            (1 + ⟪(ej : EuclideanSpace ℝ (Fin 3)),
              (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) / 2 := by
          norm_cast; field_simp [h2ne]
        rw [h1]; ring
      rw [hcancel]
    · rw [ite_eq_right hpi]
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        exact hpi (Subsingleton.elim p.1 i)
      have htr : ((singleQubitHaarPOVM n p).effect false *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re =
          (2 : ℝ) ^ (n - 2) := by
        have h := trace_embedQubitMat_mul_embedQubitMat_ne n hpi (unitaryProj p.2)
          (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))
        rw [singleQubitHaarPOVM]
        change (embedQubitMat n p.1 ((unitaryPOVM p.2).effect false) *
          embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re = _
        rw [unitaryPOVM_effect_false, h, unitaryProj_eq_ofBlochVec, trace_ofBlochVec,
          trace_ofBlochVec, mul_one, mul_one]
        norm_cast
      change Real.sign (1 / (2 : ℝ) ^ (n - 1) * ((singleQubitHaarPOVM n p).effect false *
        embedQubitMat n i (ofBlochVec (ej : EuclideanSpace ℝ (Fin 3)))).trace.re - 1 / 2) = _
      rw [htr]
      have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have h2ne : (2 : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hzero : 1 / (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 2) - 1 / 2 = 0 := by
        rw [hpow]; field_simp [h2ne]; ring
      rw [hzero, Real.sign_zero]
  rw [hfun]
  refine (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_
    measurable_const).mul measurable_const
  exact measurable_real_sign.comp (continuous_const.mul (continuous_const.inner
    (continuous_subtype_val.comp (continuous_unitaryBlochVec.comp continuous_snd)))).measurable

theorem queryFin_usesMeasurableQueries {X : Type} [MeasurableSpace X] {k : ℕ}
    (qs : Fin k → Query X) (hqs : ∀ i, IsMeasurableQuery (qs i)) :
    UsesMeasurableQueries (queryFin qs) := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro a₁ a₂ ha
    have h0 : a₁ (qs 0) = a₂ (qs 0) := ha (qs 0) (hqs 0)
    have hrest : runSQ (queryFin fun i => qs i.succ) a₁ =
        runSQ (queryFin fun i => qs i.succ) a₂ :=
      ih (fun i => qs i.succ) (fun i => hqs i.succ) a₁ a₂ ha
    simp only [queryFin, runSQ_eq] at hrest ⊢
    simp [h0, hrest]

theorem productStateSQLearner_usesMeasurableQueries {n : ℕ} (hn : 0 < n) :
    UsesMeasurableQueries (productStateSQLearner n) := by
  intro a₁ a₂ ha
  have h := queryFin_usesMeasurableQueries
    (fun idx : Fin (n * 3) =>
      let p := finProdFinEquiv.symm idx
      blochCoordQuery n p.1 p.2)
    (fun idx => blochCoordQuery_isMeasurable hn _ _) a₁ a₂ ha
  simp only [runSQ_eq] at h ⊢
  dsimp only [productStateSQLearner]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure]
  rw [h]

private theorem abs_queryCondExpect_le_one {X : Type} (φ : Query X) (x : X) {c : ℝ}
    (hc : |c| ≤ 1) : |queryCondExpect φ x c| ≤ 1 := by
  rw [queryCondExpect_eq_weighted]
  have h1 : 0 ≤ (1 + c) / 2 := by linarith [(abs_le.mp hc).1]
  have h2 : 0 ≤ (1 - c) / 2 := by linarith [(abs_le.mp hc).2]
  calc |(1 + c) / 2 * φ x false + (1 - c) / 2 * φ x true|
      ≤ |(1 + c) / 2 * φ x false| + |(1 - c) / 2 * φ x true| := abs_add_le _ _
    _ = (1 + c) / 2 * |φ x false| + (1 - c) / 2 * |φ x true| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ (1 + c) / 2 * 1 + (1 - c) / 2 * 1 := by
        gcongr
        · exact φ.abs_le_one x false
        · exact φ.abs_le_one x true
    _ = 1 := by ring

/-- **Public counterexample to the literal statement of Theorem 5.5 (`main.tex:508–535`)**:
for `n = 1` and `ε = 1 / 16`, tolerance `τ = √ε / n = 1 / 4` does NOT suffice for ANY measurable-
query SQ algorithm (with any number of queries) to learn 1-qubit product states under `D` to
squared loss `ε = 1 / 16`: the states `ρ_± = (I ± (1/2) Z) / 2` both lie within query expectation
distance `1/4 = τ` of the maximally mixed state `I / 2`, yet any output state incurs squared loss
at least `1 / 12 > 1 / 16` on at least one of them. -/
theorem productState_sq_literal_counterexample :
    ¬ ∃ A : SQAlgorithm (Fin 1 × Matrix.unitaryGroup (Fin 2) ℂ) (QuantumState 1),
        UsesMeasurableQueries A ∧
        MeasureQuantumSQLearnsStateless (singleQubitHaarPOVM 1) A (singleQubitHaarMeasure 1)
          (Set.range productState) (Real.sqrt (1 / 16 : ℝ) / (1 : ℕ)) (1 / 16 : ℝ) := by
  rintro ⟨A, hA_meas, hA⟩
  let rPlus : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)]
  let rMinus : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -(1 / 2 : ℝ)]
  have hrPlus : ‖rPlus‖ ≤ 1 := by
    have hsq : ‖rPlus‖ ^ 2 = 1 / 4 := by
      rw [bloch_norm_sq_eq_dotProduct]; simp [rPlus, dotProduct, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg rPlus]
  have hrMinus : ‖rMinus‖ ≤ 1 := by
    have hsq : ‖rMinus‖ ^ 2 = 1 / 4 := by
      rw [bloch_norm_sq_eq_dotProduct]; simp [rMinus, dotProduct, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg rMinus]
  let ρPlus : QuantumState 1 :=
    productState fun _ => ⟨ofBlochVec rPlus, (isDensityMatrix_ofBlochVec_iff _).mpr hrPlus⟩
  let ρMinus : QuantumState 1 :=
    productState fun _ => ⟨ofBlochVec rMinus, (isDensityMatrix_ofBlochVec_iff _).mpr hrMinus⟩
  let e2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 (Pi.single 2 1), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 (Pi.single 2 1) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [bloch_norm_sq_eq_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single 2 1) : EuclideanSpace ℝ (Fin 3))]⟩
  have htau : Real.sqrt (1 / 16 : ℝ) / (1 : ℕ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hvalid_meas (s : ℝ) (hs : |s| = 1 / 2)
      (r : EuclideanSpace ℝ (Fin 3)) (hr : r = s • (e2 : EuclideanSpace ℝ (Fin 3)))
      (hr1 : ‖r‖ ≤ 1)
      (φ : Query (Fin 1 × Matrix.unitaryGroup (Fin 2) ℂ)) (hφ : IsMeasurableQuery φ) :
      let ρ : QuantumState 1 :=
        productState fun _ => ⟨ofBlochVec r, (isDensityMatrix_ofBlochVec_iff _).mpr hr1⟩
      |measurePConceptExpect (singleQubitHaarMeasure 1) (fun _ => 0) φ -
        measurePConceptExpect (singleQubitHaarMeasure 1)
          (fun p => quantumPConcept ρ.val (singleQubitHaarPOVM 1 p)) φ| ≤ 1 / 4 := by
    intro ρ
    have _ := isProbabilityMeasure_singleQubitHaarMeasure (n := 1) Nat.one_pos
    have hpc (p : Fin 1 × Matrix.unitaryGroup (Fin 2) ℂ) :
        quantumPConcept ρ.val (singleQubitHaarPOVM 1 p) =
        s * ⟪(e2 : EuclideanSpace ℝ (Fin 3)),
          (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
      rw [quantumPConcept_singleQubitHaarPOVM, reducedState_productState, blochVec_ofBlochVec, hr,
        inner_smul_left]
      simp only [RCLike.conj_to_real]
    have hpc_meas : Measurable (fun p : Fin 1 × Matrix.unitaryGroup (Fin 2) ℂ =>
        quantumPConcept ρ.val (singleQubitHaarPOVM 1 p)) := by
      simp_rw [hpc]
      exact (continuous_const.mul (continuous_const.inner
        (continuous_subtype_val.comp (continuous_unitaryBlochVec.comp continuous_snd)))).measurable
    have hint0 : Integrable (fun p => queryCondExpect φ p 0) (singleQubitHaarMeasure 1) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
      · simp_rw [queryCondExpect_eq_weighted]
        exact ((measurable_const.mul (hφ false)).add
          (measurable_const.mul (hφ true))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact abs_queryCondExpect_le_one φ p (by norm_num)
    have hintρ : Integrable (fun p =>
        queryCondExpect φ p (quantumPConcept ρ.val (singleQubitHaarPOVM 1 p)))
        (singleQubitHaarMeasure 1) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
      · simp_rw [queryCondExpect_eq_weighted]
        exact ((((measurable_const.add hpc_meas).div_const 2).mul (hφ false)).add
          (((measurable_const.sub hpc_meas).div_const 2).mul (hφ true))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact abs_queryCondExpect_le_one φ p (abs_quantumPConcept_le_one ρ.prop _)
    have hbound_int : Integrable (fun p : Fin 1 × Matrix.unitaryGroup (Fin 2) ℂ =>
        (1 / 2 : ℝ) * |⟪(e2 : EuclideanSpace ℝ (Fin 3)),
          (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ|) (singleQubitHaarMeasure 1) := by
      refine Integrable.of_bound ?_ (1 / 2) (Filter.Eventually.of_forall fun p => ?_)
      · exact (continuous_const.mul (continuous_abs.comp (continuous_const.inner
          (continuous_subtype_val.comp
            (continuous_unitaryBlochVec.comp continuous_snd))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hu : ‖(unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
        have he2 : ‖(e2 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
        have hcs := abs_real_inner_le_norm (e2 : EuclideanSpace ℝ (Fin 3))
          (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))
        rw [he2, hu, mul_one] at hcs
        linarith
    rw [measurePConceptExpect_eq_integral, measurePConceptExpect_eq_integral,
      ← integral_sub hint0 hintρ]
    calc |∫ p, (queryCondExpect φ p 0 -
            queryCondExpect φ p (quantumPConcept ρ.val (singleQubitHaarPOVM 1 p)))
            ∂singleQubitHaarMeasure 1|
        ≤ ∫ p, |queryCondExpect φ p 0 -
            queryCondExpect φ p (quantumPConcept ρ.val (singleQubitHaarPOVM 1 p))|
            ∂singleQubitHaarMeasure 1 := abs_integral_le_integral_abs
      _ ≤ ∫ p, (1 / 2 : ℝ) * |⟪(e2 : EuclideanSpace ℝ (Fin 3)),
            (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ|
            ∂singleQubitHaarMeasure 1 := by
          refine integral_mono (hint0.sub hintρ).abs hbound_int fun p => ?_
          have hdiff : queryCondExpect φ p 0 -
              queryCondExpect φ p (quantumPConcept ρ.val (singleQubitHaarPOVM 1 p)) =
              -((φ p false - φ p true) / 2) *
                quantumPConcept ρ.val (singleQubitHaarPOVM 1 p) := by
            rw [queryCondExpect_eq, queryCondExpect_eq]; ring
          rw [hdiff, abs_mul, abs_neg, hpc, abs_mul, hs]
          have hq : |(φ p false - φ p true) / 2| ≤ 1 := by
            have h1 := abs_le.mp (φ.abs_le_one p false)
            have h2 := abs_le.mp (φ.abs_le_one p true)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg ⟪(e2 : EuclideanSpace ℝ (Fin 3)),
            (unitaryBlochVec p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ]
      _ = 1 / 4 := by
          rw [integral_singleQubitHaarMeasure Nat.one_pos hbound_int]
          simp only [Nat.cast_one, div_one, one_mul, Fin.sum_univ_one, integral_const_mul]
          let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
            fun u => |⟪(e2 : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ|
          have hg_cont : Continuous g :=
            continuous_abs.comp (continuous_const.inner continuous_subtype_val)
          have hpush : ∫ U, g (unitaryBlochVec U) ∂haarUnitary2Prob =
              ∫ u, g u ∂(haarUnitary2Prob.map unitaryBlochVec) :=
            (MeasureTheory.integral_map continuous_unitaryBlochVec.measurable.aemeasurable
              hg_cont.aestronglyMeasurable).symm
          change (1 / 2 : ℝ) * ∫ U, g (unitaryBlochVec U) ∂haarUnitary2Prob = 1 / 4
          rw [hpush, map_unitaryBlochVec_haarUnitary2Prob, integral_abs_inner_uniformSphere]
          norm_num
  classical
  let ansPlus : Query (Fin 1 × Matrix.unitaryGroup (Fin 2) ℂ) → ℝ := fun φ =>
    if IsMeasurableQuery φ then
      measurePConceptExpect (singleQubitHaarMeasure 1) (fun _ => 0) φ
    else
      measurePConceptExpect (singleQubitHaarMeasure 1)
        (fun p => quantumPConcept ρPlus.val (singleQubitHaarPOVM 1 p)) φ
  let ansMinus : Query (Fin 1 × Matrix.unitaryGroup (Fin 2) ℂ) → ℝ := fun φ =>
    if IsMeasurableQuery φ then
      measurePConceptExpect (singleQubitHaarMeasure 1) (fun _ => 0) φ
    else
      measurePConceptExpect (singleQubitHaarMeasure 1)
        (fun p => quantumPConcept ρMinus.val (singleQubitHaarPOVM 1 p)) φ
  have hplus_eq : rPlus = (1 / 2 : ℝ) • (e2 : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;> simp [rPlus, e2]
  have hminus_eq : rMinus = (-(1 / 2 : ℝ)) • (e2 : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;> simp [rMinus, e2]
  have hvalidPlus : ∀ φ, |ansPlus φ - measurePConceptExpect (singleQubitHaarMeasure 1)
      (fun p => quantumPConcept ρPlus.val (singleQubitHaarPOVM 1 p)) φ| ≤
      Real.sqrt (1 / 16 : ℝ) / (1 : ℕ) := by
    intro φ
    rw [htau]
    dsimp only [ansPlus]
    split_ifs with hφ
    · exact hvalid_meas (1 / 2) (by norm_num) rPlus hplus_eq hrPlus φ hφ
    · norm_num
  have hvalidMinus : ∀ φ, |ansMinus φ - measurePConceptExpect (singleQubitHaarMeasure 1)
      (fun p => quantumPConcept ρMinus.val (singleQubitHaarPOVM 1 p)) φ| ≤
      Real.sqrt (1 / 16 : ℝ) / (1 : ℕ) := by
    intro φ
    rw [htau]
    dsimp only [ansMinus]
    split_ifs with hφ
    · exact hvalid_meas (-(1 / 2)) (by norm_num) rMinus hminus_eq hrMinus φ hφ
    · norm_num
  have hsame : runSQ A ansPlus = runSQ A ansMinus :=
    hA_meas ansPlus ansMinus fun φ hφ => by simp [ansPlus, ansMinus, hφ]
  have hlossPlus := hA _ ⟨ρPlus, ⟨_, rfl⟩, rfl⟩ ansPlus hvalidPlus
  have hlossMinus := hA _ ⟨ρMinus, ⟨_, rfl⟩, rfl⟩ ansMinus hvalidMinus
  rw [← hsame] at hlossMinus
  set σ := runSQ A ansPlus
  rw [sqLoss_reducedState_eq Nat.one_pos] at hlossPlus hlossMinus
  simp only [Nat.cast_one, mul_one, Fin.sum_univ_one] at hlossPlus hlossMinus
  rw [reducedState_productState, traceDistance_singleQubit_eq_half_norm_blochVec,
    blochVec_ofBlochVec] at hlossPlus hlossMinus
  set r := blochVec (reducedState 0 σ).val
  have hcoordPlus : (r.ofLp 2 - 1 / 2) ^ 2 ≤ ‖r - rPlus‖ ^ 2 := by
    rw [bloch_norm_sq_eq_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, PiLp.sub_apply, rPlus, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero]
    nlinarith [sq_nonneg (r.ofLp 0), sq_nonneg (r.ofLp 1)]
  have hcoordMinus : (r.ofLp 2 + 1 / 2) ^ 2 ≤ ‖r - rMinus‖ ^ 2 := by
    rw [bloch_norm_sq_eq_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, PiLp.sub_apply, rMinus, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero,
      sub_neg_eq_add]
    nlinarith [sq_nonneg (r.ofLp 0), sq_nonneg (r.ofLp 1)]
  nlinarith [sq_nonneg (r.ofLp 2)]

/-- Simplified `n`-query SQ learner for computational basis states (`main.tex:537`):
queries `φ_{i, 3}` (`j = 2`, the `Z`-axis) for each qubit `i` and thresholds at `0`. -/
noncomputable def compBasisSQLearner (n : ℕ) :
    SQAlgorithm (Fin n × Matrix.unitaryGroup (Fin 2) ℂ) (QuantumState n) := do
  let ans ← queryFin (fun i : Fin n => blochCoordQuery n i 2)
  pure (basisState fun i => decide (ans i < 0))

theorem basisState_eq_productState {n : ℕ} (y : Fin n → Bool) :
    basisState y = productState (fun i =>
      ⟨ofBlochVec (WithLp.toLp 2 ![0, 0, signVal (y i)]),
        (isDensityMatrix_ofBlochVec_iff _).mpr (by
          have hsq : ‖(WithLp.toLp 2 ![0, 0, signVal (y i)] :
              EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
            rw [bloch_norm_sq_eq_dotProduct]
            cases y i <;> simp [signVal_false, signVal_true, dotProduct, Fin.sum_univ_three]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, signVal (y i)] :
            EuclideanSpace ℝ (Fin 3))])⟩) := by
  apply Subtype.ext
  rw [basisState_val, productState_val]
  ext a b
  rw [pureState_apply, productMatrix_apply]
  have h1 (i : Fin n) :
      ofBlochVec (WithLp.toLp 2 ![0, 0, signVal (y i)]) (boolToFin2 (a i)) (boolToFin2 (b i)) =
      if a i = y i ∧ b i = y i then 1 else 0 := by
    rw [ofBlochVec_eq, TauCeti.pauli_apply]
    cases y i <;> cases a i <;> cases b i <;>
      simp [boolToFin2, signVal_false, signVal_true] <;> norm_num
  simp_rw [h1]
  have heu : (EuclideanSpace.single y (1 : ℂ)).ofLp a *
      star ((EuclideanSpace.single y (1 : ℂ)).ofLp b) =
      if a = y ∧ b = y then 1 else 0 := by
    have he (x : Fin n → Bool) :
        (EuclideanSpace.single y (1 : ℂ)).ofLp x = if x = y then 1 else 0 := by
      change (WithLp.toLp 2 (Pi.single y (1 : ℂ) : (Fin n → Bool) → ℂ)).ofLp x = _
      simp [Pi.single_apply]
    rw [he a, he b]
    by_cases ha : a = y <;> by_cases hb : b = y <;> simp [ha, hb]
  rw [heu]
  by_cases h : a = y ∧ b = y
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun i _ => ite_eq_left ⟨congrFun h.1 i, congrFun h.2 i⟩).symm
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, ¬(a i = y i ∧ b i = y i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- **Computational-basis SQ learner (`main.tex:537`)**:
`compBasisSQLearner n` uses `n` queries of tolerance `τ < 1 / (2n)` and learns every `n`-qubit
computational basis state under `D` with zero squared loss (`ε = 0`). -/
theorem compBasis_sq_learns {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : τ < 1 / (2 * (n : ℝ))) :
    (compBasisSQLearner n).IsQueryBounded n ∧
      MeasureQuantumSQLearns (singleQubitHaarPOVM n) (compBasisSQLearner n)
        (singleQubitHaarMeasure n) (Set.range basisState) τ 0 := by
  refine ⟨?_, ?_⟩
  · unfold compBasisSQLearner
    rw [show n = n + 0 from rfl]
    exact (queryFin_isQueryBounded (fun i : Fin n => blochCoordQuery n i 2)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ σ hσ
    unfold compBasisSQLearner at hσ
    rw [OracleComp.mem_supportWith_bind_iff] at hσ
    obtain ⟨ans, hans, hpure⟩ := hσ
    have hEq := OracleComp.eq_of_mem_supportWith_pure hpure
    subst hEq
    have hvalid := mem_supportWith_queryFin _ hans
    have hy_eq : (fun i : Fin n => decide (ans i < 0)) = y := by
      funext i
      have hi := hvalid i
      rw [mem_measurePConceptValid_iff] at hi
      rw [measurePConceptExpect_blochCoordQuery hn i 2 (basisState y), basisState_eq_productState,
        reducedState_productState, blochVec_ofBlochVec] at hi
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hi
      cases hyi : y i
      · rw [hyi, signVal_false, mul_one] at hi
        have hpos : 0 < ans i := by
          have := (abs_le.mp hi).1
          linarith
        exact decide_eq_false (not_lt.mpr hpos.le)
      · rw [hyi, signVal_true, mul_neg_one] at hi
        have hneg : ans i < 0 := by
          have := (abs_le.mp hi).2
          linarith
        exact decide_eq_true hneg
    rw [hy_eq, measureSqLoss_eq_integral]
    simp

end Papers.arxiv_2102_05174
