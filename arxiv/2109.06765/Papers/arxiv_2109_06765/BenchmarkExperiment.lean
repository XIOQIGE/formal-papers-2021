module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2109_06765.BenchmarkBridge

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Section 4 Concrete Experiment ($N = 5$, $h = 0.1$, $m = 100$)

Formalization of the concrete $N = 5$, $x_0 = [1, \dots, 10]^\top$, $h = 0.1$, $m = 100$ benchmark
experiment and Figure 2 (``, `txz-*.tex` / `hxz-*.tex`) verification from
Section 4 (`lines 798–882`) of Jan Heiland and Benjamin Unger, *Identification of linear
time-invariant systems with Dynamic Mode Decomposition* (`arXiv:2109.06765`,
`HeiU21-ArXiv.tex`).

## Main declarations

- `Papers.arxiv_2109_06765.sec4ExperimentX0`,
  `Papers.arxiv_2109_06765.sec4ExperimentX0_def`,
  `Papers.arxiv_2109_06765.sec4ExperimentX0_inl`,
  `Papers.arxiv_2109_06765.sec4ExperimentX0_inr`: the concrete 10-dimensional initial state
  $x_0 = [1, 2, \dots, 10]^\top$.
- `Papers.arxiv_2109_06765.finrank_sec4ControllabilitySubspace_experiment`: verification that
  $\dim \mathcal{C}(F, x_0) = 5$.
- `Papers.arxiv_2109_06765.sec4_experiment_exact_sampling_witness`: end-to-end verification that
  $\rank(X) = 5$, DMD reproduces the exact continuous-time trajectory on $\mathcal{C}(F, x_0)$ both
  before and after transformation by `sec4Transform 10`, annihilates a nonzero vector
  $w_0 \in \mathcal{C}(F, x_0)^\perp$ under the original DMD matrix, and yields a nonzero action
  `(T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) *ᵥ w₀ ≠ 0` under the transformed DMD matrix.

## Source correspondence

- `HeiU21-ArXiv.tex`, Section 4 (`lines 798–882`, Figure 2 `` and
  `txz-*.tex` / `hxz-*.tex`): `sec4ExperimentX0`, `finrank_sec4ControllabilitySubspace_experiment`,
  `sec4_experiment_exact_sampling_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix

section Experiment

/-- The concrete $N = 5$ initial state $x_0 = [1, 2, \dots, 10]^\top$. -/
def sec4ExperimentX0 : Fin 5 ⊕ Fin 5 → ℝ :=
  Sum.elim (fun i : Fin 5 ↦ (i : ℝ) + 1) (fun j : Fin 5 ↦ (j : ℝ) + 6)

/-- Definitional unfolding of `sec4ExperimentX0`. -/
theorem sec4ExperimentX0_def :
    sec4ExperimentX0 = Sum.elim (fun i : Fin 5 ↦ (i : ℝ) + 1) (fun j : Fin 5 ↦ (j : ℝ) + 6) :=
  rfl

/-- Left-block evaluation of `sec4ExperimentX0`. -/
@[simp, grind =]
theorem sec4ExperimentX0_inl (i : Fin 5) :
    sec4ExperimentX0 (Sum.inl i) = (i : ℝ) + 1 :=
  rfl

/-- Right-block evaluation of `sec4ExperimentX0`. -/
@[simp, grind =]
theorem sec4ExperimentX0_inr (j : Fin 5) :
    sec4ExperimentX0 (Sum.inr j) = (j : ℝ) + 6 :=
  rfl

/-- Verification that `sec4ExperimentX0` generates a 5-dimensional controllability subspace. -/
theorem finrank_sec4ControllabilitySubspace_experiment :
    Module.finrank ℝ (sec4ControllabilitySubspace 5 sec4ExperimentX0) = 5 := by
  refine finrank_sec4ControllabilitySubspace_eq_of_forall_ne_zero 5 sec4ExperimentX0 fun i ↦ ?_
  rcases i with i | j
  · simp only [sec4ExperimentX0_inl]
    positivity
  · simp only [sec4ExperimentX0_inr]
    positivity

private lemma sec4Transform_mulVec {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    (sec4Transform m *ᵥ v) i = v i + if hi : i.1 + 1 < m then v ⟨i.1 + 1, hi⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hterm (j : Fin m) : sec4Transform m i j * v j =
      if i = j ∨ i.1 + 1 = j.1 then v j else 0 := by
    rw [sec4Transform_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hi : i.1 + 1 < m
  · let j₁ : Fin m := ⟨i.1 + 1, hi⟩
    have hij : i ≠ j₁ := fun h ↦ by
      have : i.1 = i.1 + 1 := congrArg Fin.val h
      omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase j₁,
        (if i = j ∨ i.1 + 1 = j.1 then v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have h1 : i ≠ j := hji.symm
      have h2 : i.1 + 1 ≠ j.1 := fun h ↦ hj1 (Fin.ext h.symm)
      simp [h1, h2]
    rw [hrest, add_zero, dite_eq_left hi]
    have hcond1 : i = i ∨ i.1 + 1 = i.1 := Or.inl rfl
    have hcond2 : i = j₁ ∨ i.1 + 1 = j₁.1 := Or.inr rfl
    simp only [↓reduceIte, hcond2]
    rfl
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      have h1 : i ≠ j := hj.symm
      have h2 : i.1 + 1 ≠ j.1 := fun h ↦ hi (h ▸ j.isLt)
      simp [h1, h2]
    · intro h0
      exact (h0 (Finset.mem_univ i)).elim

private lemma sec4_experiment_x0_dot_w0 (k : Fin 101) :
    let x₀ : Fin 10 → ℝ := sec4ExperimentX0 ∘ (sec4Equiv 5).symm
    let h : ℝ := 1 / 10
    let w₀ : Fin 10 → ℝ := (-6 : ℝ) • Pi.single ⟨0, by decide⟩ 1 + Pi.single ⟨5, by decide⟩ 1
    dotProduct (linearFlow (sec4MatrixFin 5) ((k : ℕ) * h) x₀) w₀ = 0 := by
  intro x₀ h w₀
  let i0 : Fin 10 := ⟨0, by decide⟩
  let i5 : Fin 10 := ⟨5, by decide⟩
  have hxk : linearFlow (sec4MatrixFin 5) ((k : ℕ) * h) x₀ =
      (NormedSpace.exp ((((k : ℕ) : ℝ) * h) • sec4Matrix 5) *ᵥ
        sec4ExperimentX0) ∘ (sec4Equiv 5).symm := by
    have hy₀_eq : x₀ ∘ sec4Equiv 5 = sec4ExperimentX0 := by
      ext j; simp [x₀]
    simpa [hy₀_eq] using linearFlow_sec4MatrixFin_eq 5 (((k : ℕ) : ℝ) * h) x₀
  let xk : Fin 10 → ℝ := linearFlow (sec4MatrixFin 5) ((k : ℕ) * h) x₀
  change dotProduct xk w₀ = 0
  have hw₀_eval (j : Fin 10) :
      w₀ j = (if j = i0 then (-6 : ℝ) else 0) + (if j = i5 then 1 else 0) := by
    simp only [w₀, i0, i5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm]
    split_ifs <;> ring
  have hdot : dotProduct xk w₀ = (-6 : ℝ) * xk i0 + xk i5 := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ i5⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i5, xk i * w₀ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi5 : i ≠ i5 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hw₀_eval i, ite_eq_right hi0, ite_eq_right hi5, add_zero, mul_zero]
    rw [hrest, add_zero, hw₀_eval i0, hw₀_eval i5, ite_eq_left rfl,
      ite_eq_right (show i0 ≠ i5 by decide), ite_eq_right (show i5 ≠ i0 by decide),
      ite_eq_left rfl]
    ring
  have he0 : (sec4Equiv 5).symm i0 = Sum.inl 0 := by decide
  have he5 : (sec4Equiv 5).symm i5 = Sum.inr 0 := by decide
  have hdiag : (-((((k : ℕ) : ℝ) * h) / 2)) • sec4Delta 5 =
      Matrix.diagonal fun r : Fin 5 ↦ -((((k : ℕ) : ℝ) * h) / 2) * (r : ℝ) := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  have hval0 : xk i0 = 1 := by
    change linearFlow (sec4MatrixFin 5) ((k : ℕ) * h) x₀ i0 = 1
    rw [hxk, Function.comp_apply, he0, exp_sec4Matrix, Matrix.fromBlocks_mulVec, Sum.elim_inl]
    have harg : (-(((k : ℕ) : ℝ) * h / 2)) = -((((k : ℕ) : ℝ) * h) / 2) := by ring
    rw [Pi.add_apply, Matrix.one_mulVec, harg, hdiag, Matrix.exp_diagonal]
    have hexp_diag : (NormedSpace.exp fun r : Fin 5 ↦ -((((k : ℕ) : ℝ) * h) / 2) * (r : ℝ)) =
        fun r : Fin 5 ↦ Real.exp (-((((k : ℕ) : ℝ) * h) / 2) * (r : ℝ)) := by
      ext r; rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [hexp_diag, Matrix.smul_mulVec, Pi.smul_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Matrix.mulVec_diagonal]
    simp [sec4ExperimentX0_inl]
  have hval5 : xk i5 = 6 := by
    change linearFlow (sec4MatrixFin 5) ((k : ℕ) * h) x₀ i5 = 6
    rw [hxk, Function.comp_apply, he5, exp_sec4Matrix, Matrix.fromBlocks_mulVec, Sum.elim_inr]
    have harg : (-(((k : ℕ) : ℝ) * h / 2)) = -((((k : ℕ) : ℝ) * h) / 2) := by ring
    rw [harg, hdiag, Matrix.exp_diagonal, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, zero_add,
      Matrix.mulVec_diagonal]
    simp [Pi.coe_exp, sec4ExperimentX0_inr]
  rw [hdot, hval0, hval5]
  ring

private lemma sec4_experiment_T_dot_eq_six :
    let x₀ : Fin 10 → ℝ := sec4ExperimentX0 ∘ (sec4Equiv 5).symm
    let T : Matrix (Fin 10) (Fin 10) ℝ := sec4Transform 10
    let w₀ : Fin 10 → ℝ := (-6 : ℝ) • Pi.single ⟨0, by decide⟩ 1 + Pi.single ⟨5, by decide⟩ 1
    dotProduct (T *ᵥ x₀) (T *ᵥ w₀) = 6 := by
  intro x₀ T w₀
  let i0 : Fin 10 := ⟨0, by decide⟩
  let i1 : Fin 10 := ⟨1, by decide⟩
  let i4 : Fin 10 := ⟨4, by decide⟩
  let i5 : Fin 10 := ⟨5, by decide⟩
  let i6 : Fin 10 := ⟨6, by decide⟩
  have hx₀_0 : x₀ i0 = 1 := by
    dsimp only [x₀, Function.comp_apply]
    rw [show (sec4Equiv 5).symm i0 = Sum.inl 0 by decide, sec4ExperimentX0_inl]
    norm_num
  have hx₀_1 : x₀ i1 = 2 := by
    dsimp only [x₀, Function.comp_apply]
    rw [show (sec4Equiv 5).symm i1 = Sum.inl 1 by decide, sec4ExperimentX0_inl]
    norm_num
  have hx₀_4 : x₀ i4 = 5 := by
    dsimp only [x₀, Function.comp_apply]
    rw [show (sec4Equiv 5).symm i4 = Sum.inl 4 by decide, sec4ExperimentX0_inl]
    norm_num
  have hx₀_5 : x₀ i5 = 6 := by
    dsimp only [x₀, Function.comp_apply]
    rw [show (sec4Equiv 5).symm i5 = Sum.inr 0 by decide, sec4ExperimentX0_inr]
    norm_num
  have hx₀_6 : x₀ i6 = 7 := by
    dsimp only [x₀, Function.comp_apply]
    rw [show (sec4Equiv 5).symm i6 = Sum.inr 1 by decide, sec4ExperimentX0_inr]
    norm_num
  have hTx₀_0 : (T *ᵥ x₀) i0 = 3 := by
    dsimp only [T]
    rw [sec4Transform_mulVec, dite_eq_left (by decide : i0.1 + 1 < 10)]
    change x₀ i0 + x₀ i1 = 3
    rw [hx₀_0, hx₀_1]; norm_num
  have hTx₀_4 : (T *ᵥ x₀) i4 = 11 := by
    dsimp only [T]
    rw [sec4Transform_mulVec, dite_eq_left (by decide : i4.1 + 1 < 10)]
    change x₀ i4 + x₀ i5 = 11
    rw [hx₀_4, hx₀_5]; norm_num
  have hTx₀_5 : (T *ᵥ x₀) i5 = 13 := by
    dsimp only [T]
    rw [sec4Transform_mulVec, dite_eq_left (by decide : i5.1 + 1 < 10)]
    change x₀ i5 + x₀ i6 = 13
    rw [hx₀_5, hx₀_6]; norm_num
  have hw₀_eval (j : Fin 10) :
      w₀ j = (if j = i0 then (-6 : ℝ) else 0) + (if j = i5 then 1 else 0) := by
    simp only [w₀, i0, i5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm]
    split_ifs <;> ring
  have hTw₀_apply (i : Fin 10) : (T *ᵥ w₀) i =
      if i = i0 then -6 else if i = i4 ∨ i = i5 then 1 else 0 := by
    dsimp only [T]
    rw [sec4Transform_mulVec]
    by_cases hi : i.1 + 1 < 10
    · rw [dite_eq_left hi, hw₀_eval i, hw₀_eval ⟨i.1 + 1, hi⟩]
      have hne_succ0 : (⟨i.1 + 1, hi⟩ : Fin 10) ≠ i0 := fun h ↦ by
        have := congrArg Fin.val h; simp [i0] at this
      have hsucc5 : ((⟨i.1 + 1, hi⟩ : Fin 10) = i5) ↔ i = i4 := by
        simp only [Fin.ext_iff, i4, i5]
        omega
      simp only [hne_succ0, ↓reduceIte, hsucc5]
      by_cases h1 : i = i0
      · subst h1
        have h14 : i0 ≠ i4 := by decide
        have h15 : i0 ≠ i5 := by decide
        simp [h14, h15]
      · by_cases h4 : i = i4
        · subst h4
          have h45 : i4 ≠ i5 := by decide
          simp [h1, h45]
        · by_cases h5 : i = i5
          · subst h5; simp [h1, h4]
          · simp [h1, h4, h5]
    · rw [dite_eq_right hi, add_zero, hw₀_eval i]
      have hi0 : i ≠ i0 := fun h ↦ hi (by subst h; decide)
      have hi4 : i ≠ i4 := fun h ↦ hi (by subst h; decide)
      have hi5 : i ≠ i5 := fun h ↦ hi (by subst h; decide)
      simp [hi0, hi4, hi5]
  rw [dotProduct,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase (Finset.univ.erase i0) _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ i4⟩),
    ← Finset.add_sum_erase ((Finset.univ.erase i0).erase i4) _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ i5⟩⟩)]
  have hrest :
      ∑ i ∈ ((Finset.univ.erase i0).erase i4).erase i5, (T *ᵥ x₀) i * (T *ᵥ w₀) i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi5 : i ≠ i5 := (Finset.mem_erase.mp hi).1
    have hi4 : i ≠ i4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi0 : i ≠ i0 :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    rw [hTw₀_apply i]
    simp [hi0, hi4, hi5]
  rw [hrest, add_zero, hTx₀_0, hTx₀_4, hTx₀_5, hTw₀_apply i0, hTw₀_apply i4, hTw₀_apply i5]
  norm_num [show i4 ≠ i0 by decide, show i5 ≠ i0 by decide]

private lemma sec4_experiment_T_ne_zero :
    let x₀ : Fin 10 → ℝ := sec4ExperimentX0 ∘ (sec4Equiv 5).symm
    let h : ℝ := 1 / 10
    let x : Fin 101 → Fin 10 → ℝ :=
      fun i ↦ linearFlow (sec4MatrixFin 5) ((i : ℕ) * h) x₀
    let T : Matrix (Fin 10) (Fin 10) ℝ := sec4Transform 10
    let w₀ : Fin 10 → ℝ := (-6 : ℝ) • Pi.single ⟨0, by decide⟩ 1 + Pi.single ⟨5, by decide⟩ 1
    (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) *ᵥ w₀ ≠ 0 := by
  intro x₀ h x T w₀ hzero
  have hx_traj : IsDiscreteTrajectory (NormedSpace.exp (h • sec4MatrixFin 5)) x :=
    isDiscreteTrajectory_linearFlow (sec4MatrixFin 5) h x₀
  have hrange : LinearMap.range (snapshotMatrixX x).mulVecLin = Submodule.span ℝ (Set.range x) :=
    range_snapshotMatrixX_linearFlow_eq_span (sec4MatrixFin 5) h x₀ (by decide)
  have hZ_eq : snapshotMatrixZ (transformedSnapshots T x) =
      T * NormedSpace.exp (h • sec4MatrixFin 5) * snapshotMatrixX x := by
    rw [snapshotMatrixZ_transformedSnapshots, hx_traj.snapshotMatrixZ_eq, Matrix.mul_assoc]
  have hTX_eq : T * snapshotMatrixX x = snapshotMatrixX (transformedSnapshots T x) :=
    (snapshotMatrixX_transformedSnapshots T x).symm
  let M : Matrix (Fin 10) (Fin 100) ℝ := snapshotMatrixX (transformedSnapshots T x)
  have hP_zero : (M * M.pinv) *ᵥ (T *ᵥ w₀) = 0 := by
    have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp (isUnit_sec4Transform 10)
    let A : Matrix (Fin 10) (Fin 10) ℝ := T * NormedSpace.exp (h • sec4MatrixFin 5) * T⁻¹
    have hA_unit : IsUnit A :=
      ((isUnit_sec4Transform 10).mul (isUnit_exp (h • sec4MatrixFin 5))).mul
        (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_sec4Transform 10))
    have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
    have hmul : A *ᵥ ((M * M.pinv) *ᵥ (T *ᵥ w₀)) =
        T *ᵥ ((T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) *ᵥ w₀) := by
      have hmat : A * (M * M.pinv) * T =
          T * (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) := by
        have h1 : A * (M * M.pinv) =
            T * NormedSpace.exp (h • sec4MatrixFin 5) * snapshotMatrixX x * M.pinv := by
          have hMinv : T⁻¹ * (M * M.pinv) = snapshotMatrixX x * M.pinv := by
            dsimp only [M]
            rw [← hTX_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.nonsing_inv_mul hT_det,
              Matrix.one_mul]
          calc A * (M * M.pinv)
              = T * NormedSpace.exp (h • sec4MatrixFin 5) * (T⁻¹ * (M * M.pinv)) := by
                simp only [A, Matrix.mul_assoc]
            _ = T * NormedSpace.exp (h • sec4MatrixFin 5) * (snapshotMatrixX x * M.pinv) := by
                rw [hMinv]
            _ = T * NormedSpace.exp (h • sec4MatrixFin 5) * snapshotMatrixX x * M.pinv := by
                simp only [Matrix.mul_assoc]
        rw [h1]
        have h2 : T * (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) =
            dmdMatrix (transformedSnapshots T x) * T := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, T.mul_nonsing_inv hT_det, Matrix.one_mul]
        rw [h2, dmdMatrix_def, hZ_eq]
      calc A *ᵥ ((M * M.pinv) *ᵥ (T *ᵥ w₀))
          = (A * (M * M.pinv) * T) *ᵥ w₀ := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (T * (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T)) *ᵥ w₀ := by rw [hmat]
        _ = T *ᵥ ((T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) *ᵥ w₀) := by
            rw [Matrix.mulVec_mulVec]
    rw [hzero, Matrix.mulVec_zero] at hmul
    have hmv := congrArg (A⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmv
    exact hmv
  have hx₀_range : T *ᵥ x₀ ∈ LinearMap.range M.mulVecLin := by
    have hx₀_x : x₀ ∈ LinearMap.range (snapshotMatrixX x).mulVecLin := by
      rw [hrange]
      exact Submodule.subset_span ⟨0, by simp [x]⟩
    rcases hx₀_x with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change M *ᵥ u = T *ᵥ x₀
    dsimp only [M]
    rw [← hTX_eq, ← Matrix.mulVec_mulVec]
    exact congrArg (T *ᵥ ·) hu
  rcases hx₀_range with ⟨u, hu⟩
  have hdot_zero : dotProduct (T *ᵥ x₀) (T *ᵥ w₀) = 0 := by
    have hsym : (M * M.pinv)ᵀ = M * M.pinv := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (M.isHermitian_mul_pinv).eq
    have hMMp : (M * M.pinv) *ᵥ (T *ᵥ x₀) = T *ᵥ x₀ := by
      rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, M.mul_pinv_mul_self]
    calc dotProduct (T *ᵥ x₀) (T *ᵥ w₀)
        = dotProduct ((M * M.pinv) *ᵥ (T *ᵥ x₀)) (T *ᵥ w₀) := by rw [hMMp]
      _ = dotProduct (T *ᵥ x₀) ((M * M.pinv)ᵀ *ᵥ (T *ᵥ w₀)) :=
          dotProduct_mulVec_eq_dotProduct_transpose _ _ _
      _ = dotProduct (T *ᵥ x₀) ((M * M.pinv) *ᵥ (T *ᵥ w₀)) := by rw [hsym]
      _ = 0 := by rw [hP_zero, dotProduct_zero]
  have hdot6 : dotProduct (T *ᵥ x₀) (T *ᵥ w₀) = 6 := sec4_experiment_T_dot_eq_six
  linarith

private lemma sec4_conj_pow_on_span {N m : ℕ} (h : ℝ) (hm : 2 * N ≤ m)
    (x₀ : Fin (2 * N) → ℝ) (T : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (hT : IsUnit T) :
    let x : Fin (m + 1) → Fin (2 * N) → ℝ :=
      fun i ↦ linearFlow (sec4MatrixFin N) ((i : ℕ) * h) x₀
    ∀ y₀ ∈ Submodule.span ℝ (Set.range x), ∀ i : ℕ,
      (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) ^ i *ᵥ y₀ =
        linearFlow (sec4MatrixFin N) ((i : ℕ) * h) y₀ := by
  intro x y₀ hy₀ i
  have hinv_img : dmdMatrix x * snapshotMatrixX x =
      T⁻¹ * dmdMatrix (transformedSnapshots T x) * T * snapshotMatrixX x :=
    (dmdMatrix_invariance_on_image x hT).1
  have hrange : LinearMap.range (snapshotMatrixX x).mulVecLin = Submodule.span ℝ (Set.range x) :=
    range_snapshotMatrixX_linearFlow_eq_span (sec4MatrixFin N) h x₀ (by omega)
  have hx_traj : IsDiscreteTrajectory (NormedSpace.exp (h • sec4MatrixFin N)) x :=
    isDiscreteTrajectory_linearFlow (sec4MatrixFin N) h x₀
  have hconj_on_span : ∀ v ∈ Submodule.span ℝ (Set.range x),
      (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) *ᵥ v = dmdMatrix x *ᵥ v := by
    intro v hv
    rw [← hrange] at hv
    rcases hv with ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_img]
  have hinv_span : ∀ v ∈ Submodule.span ℝ (Set.range x),
      linearFlow (sec4MatrixFin N) h v ∈ Submodule.span ℝ (Set.range x) := by
    intro v hv
    have hspan_eq :
        Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) =
          Submodule.span ℝ (Set.range x) := by
      rw [← range_snapshotMatrixX_eq_span, hrange]
    have hA_inv := range_snapshotMatrixX_invariant_of_span_eq hx_traj hspan_eq v (hrange ▸ hv)
    rw [hrange] at hA_inv
    simpa only [linearFlow_def] using hA_inv
  induction i with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    have hk_mem : (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) ^ k *ᵥ y₀ ∈
        Submodule.span ℝ (Set.range x) := by
      rw [ih]
      clear ih
      induction k with
      | zero => simpa using hy₀
      | succ m' ihm =>
        have hm1 : (((m' + 1 : ℕ) : ℝ) * h) = h + ((m' : ℕ) : ℝ) * h := by push_cast; ring
        rw [hm1, linearFlow_add]
        exact hinv_span _ ihm
    have hdmd1 : dmdMatrix x *ᵥ ((T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) ^ k *ᵥ y₀) =
        linearFlow (sec4MatrixFin N) (1 * h)
          ((T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) ^ k *ᵥ y₀) := by
      simpa only [pow_one, Nat.cast_one] using
        ((exactDMD_flow_iff_forall (sec4MatrixFin N) h x₀ (by omega) _).mpr hk_mem 1).symm
    rw [pow_succ', ← Matrix.mulVec_mulVec, hconj_on_span _ hk_mem, hdmd1, ih, ← linearFlow_add]
    congr 1
    push_cast
    ring

private def sec4ExpX0Fin : Fin 10 → ℝ := sec4ExperimentX0 ∘ (sec4Equiv 5).symm

private noncomputable def sec4ExpSnapshots : Fin 101 → Fin 10 → ℝ :=
  fun i ↦ linearFlow (sec4MatrixFin 5) ((i : ℕ) * (1 / 10 : ℝ)) sec4ExpX0Fin

private def sec4ExpW0 : Fin 10 → ℝ :=
  (-6 : ℝ) • Pi.single ⟨0, by decide⟩ 1 + Pi.single ⟨5, by decide⟩ 1

private lemma sec4_experiment_exact_sampling_witness_aux :
    (snapshotMatrixX sec4ExpSnapshots).rank = 5 ∧
      (∀ y₀ ∈ Submodule.span ℝ (Set.range sec4ExpSnapshots),
        ∀ i : ℕ, dmdMatrix sec4ExpSnapshots ^ i *ᵥ y₀ =
            linearFlow (sec4MatrixFin 5) ((i : ℕ) * (1 / 10 : ℝ)) y₀ ∧
          ((sec4Transform 10)⁻¹ *
              dmdMatrix (transformedSnapshots (sec4Transform 10) sec4ExpSnapshots) *
              sec4Transform 10) ^ i *ᵥ y₀ =
            linearFlow (sec4MatrixFin 5) ((i : ℕ) * (1 / 10 : ℝ)) y₀) ∧
      (∀ v ∈ Submodule.span ℝ (Set.range sec4ExpSnapshots), dotProduct v sec4ExpW0 = 0) ∧
      dmdMatrix sec4ExpSnapshots *ᵥ sec4ExpW0 = 0 ∧
      ((sec4Transform 10)⁻¹ *
          dmdMatrix (transformedSnapshots (sec4Transform 10) sec4ExpSnapshots) *
          sec4Transform 10) *ᵥ sec4ExpW0 ≠ 0 := by
  have hy₀_eq : sec4ExpX0Fin ∘ sec4Equiv 5 = sec4ExperimentX0 := by
    ext j; simp [sec4ExpX0Fin]
  have hdim : Module.finrank ℝ
      (sec4ControllabilitySubspace 5 (sec4ExpX0Fin ∘ sec4Equiv 5)) = 5 := by
    rw [hy₀_eq]; exact finrank_sec4ControllabilitySubspace_experiment
  have hrank : (snapshotMatrixX sec4ExpSnapshots).rank = 5 :=
    sec4_exact_sampling_rank_eq (N := 5) (m := 100) (by decide) (by norm_num) (by decide)
      sec4ExpX0Fin hdim
  have hrange : LinearMap.range (snapshotMatrixX sec4ExpSnapshots).mulVecLin =
      Submodule.span ℝ (Set.range sec4ExpSnapshots) :=
    range_snapshotMatrixX_linearFlow_eq_span (n := 10) (m := 100)
      (sec4MatrixFin 5) (1 / 10) sec4ExpX0Fin (by decide)
  have hw₀_orth : ∀ v ∈ Submodule.span ℝ (Set.range sec4ExpSnapshots),
      dotProduct v sec4ExpW0 = 0 := by
    intro v hv
    refine Submodule.span_induction
      (fun u hu ↦ by rcases hu with ⟨k, rfl⟩; exact sec4_experiment_x0_dot_w0 k)
      (by simp) (fun a b _ _ ha hb ↦ by rw [add_dotProduct, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [smul_dotProduct, ha, smul_zero]) hv
  have hdmd_w₀ : dmdMatrix sec4ExpSnapshots *ᵥ sec4ExpW0 = 0 :=
    dmdMatrix_mulVec_eq_zero_of_orthogonal sec4ExpSnapshots
      fun v hv ↦ hw₀_orth v (hrange ▸ hv)
  have hconj : ∀ y₀ ∈ Submodule.span ℝ (Set.range sec4ExpSnapshots), ∀ i : ℕ,
      ((sec4Transform 10)⁻¹ *
          dmdMatrix (transformedSnapshots (sec4Transform 10) sec4ExpSnapshots) *
          sec4Transform 10) ^ i *ᵥ y₀ =
        linearFlow (sec4MatrixFin 5) ((i : ℕ) * (1 / 10 : ℝ)) y₀ :=
    sec4_conj_pow_on_span (N := 5) (m := 100) (1 / 10) (by decide) sec4ExpX0Fin
      (sec4Transform 10) (isUnit_sec4Transform 10)
  refine ⟨hrank, fun y₀ hy₀ i ↦ ?_, hw₀_orth, hdmd_w₀, sec4_experiment_T_ne_zero⟩
  exact ⟨((exactDMD_flow_iff_forall (n := 10) (m := 100)
    (sec4MatrixFin 5) (1 / 10) sec4ExpX0Fin (by decide) y₀).mpr hy₀ i).symm, hconj y₀ hy₀ i⟩

/-- Concrete `N = 5`, `x₀ = [1, …, 10]ᵀ`, `h = 1 / 10`, `m = 100` benchmark verification: the
exact-sampling snapshot matrix has rank `5`, DMD agrees with the exact flow on the 5-dimensional
reachable subspace `C(F, x₀)` both before and after transforming by `T = sec4Transform 10`,
annihilates a nonzero vector `w₀ ∈ C(F, x₀)⊥`, whereas the conjugated transformed DMD matrix
`T⁻¹ * dmdMatrix (transformedSnapshots T x) * T` does not annihilate `w₀`. -/
theorem sec4_experiment_exact_sampling_witness :
    let x₀ : Fin 10 → ℝ := sec4ExperimentX0 ∘ (sec4Equiv 5).symm
    let h : ℝ := 1 / 10
    let x : Fin 101 → Fin 10 → ℝ :=
      fun i ↦ linearFlow (sec4MatrixFin 5) ((i : ℕ) * h) x₀
    let T : Matrix (Fin 10) (Fin 10) ℝ := sec4Transform 10
    let w₀ : Fin 10 → ℝ := (-6 : ℝ) • Pi.single ⟨0, by decide⟩ 1 + Pi.single ⟨5, by decide⟩ 1
    (snapshotMatrixX x).rank = 5 ∧
      (∀ y₀ ∈ Submodule.span ℝ (Set.range x),
        ∀ i : ℕ, dmdMatrix x ^ i *ᵥ y₀ = linearFlow (sec4MatrixFin 5) ((i : ℕ) * h) y₀ ∧
          (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) ^ i *ᵥ y₀ =
            linearFlow (sec4MatrixFin 5) ((i : ℕ) * h) y₀) ∧
      (∀ v ∈ Submodule.span ℝ (Set.range x), dotProduct v w₀ = 0) ∧
      dmdMatrix x *ᵥ w₀ = 0 ∧
      (T⁻¹ * dmdMatrix (transformedSnapshots T x) * T) *ᵥ w₀ ≠ 0 :=
  sec4_experiment_exact_sampling_witness_aux

end Experiment

end Papers.arxiv_2109_06765
