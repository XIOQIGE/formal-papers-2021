module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingna Li, Zhen Li, Alain Zemkoho, "Bilevel
   hyperparameter optimization for support vector classification: theoretical analysis and a
   solution method", arXiv:2110.01697 (v1), https://arxiv.org/abs/2110.01697. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01697.MPECMFCQ

/-!
# Intended-Domain Witnesses and Compiling Errata Counterexamples

Constructs genuine equal-partition 2-fold cross-validation datasets (`T = 2, m₁ = 1, m₂ = 1, n = 2`)
in `EuclideanSpace ℝ (Fin 2)` with nonzero distinct feature vectors and both binary labels `+1` and
`-1`, proving under standard Lean axioms:

1. **Equal-partition 2-fold datasets**: `twoFoldOrthogonalFolds` with orthogonal folds
   `((1, 0), +1)` and `((0, 1), -1)` (`A Bᵀ = 0`, `B Bᵀ = I`), and `twoFoldCoupledFolds` with
   coupled folds `((1, 1), +1)` and `((1, 0), -1)` (`A Bᵀ ≠ 0`, `B Bᵀ = diag(1, 2)`), together with
   exact matrix-action and non-degeneracy lemmas.
2. **Joint intended-domain non-vacuity**: `exists_regular_intended_domain_witness` constructs an
   explicit feasible point `regularWitnessPoint` and nonzero primal-optimal fold weights
   `regularWitnessWeights` on `twoFoldCoupledFolds` at `C = 1 > 0` satisfying jointly MPEC
   feasibility, `0 < varC v`, `idxGH2 = ∅`, MPEC-MFCQ, C-stationarity, bilevel feasibility,
   vanishing constraint violation, the twelve exact regular index-set relations, and the 14-block
   reduced matrix characterization of MPEC-MFCQ; `twoFoldOrthogonalFolds_regular_witness` records a
   regular C-stationary witness on `twoFoldOrthogonalFolds` as well.
3. **Counterexample 1 (`idxGH2 ≠ ∅` at `C = 1 > 0`)**: `erratum_prop5_prop6_idxGH2_nonempty` on
   `twoFoldOrthogonalFolds` at `erratum1Point` (`C = 1 > 0`, nonzero optimal weights `w^0 = (0, -1)`
   and `w^1 = (1, 0)`) refutes `idxGH2 = ∅`, `idxG1 = psi1Pos ∪ psi3`, `psi1 ∪ psi2 ∪ psi3 = univ`,
   and 14-block active-gradient completeness (strictly fewer rows in `Gamma14RowIdx` than in
   `ActiveGradIdx`), while confirming that MPEC-MFCQ still holds.
4. **Counterexample 2 (`C = 0` boundary)**: `erratum_prop3_prop5_at_C_zero` on
   `twoFoldOrthogonalFolds` at `erratum2Point` (`C = 0`, `α = 0`, `ξ = (1, 2)`) refutes the
   unqualified support-vector claim on `lambda5` and the unqualified Part 3–4 index-set identities
   for `idxGH3`, `idxG3`, `idxH3`, and `idxG4`, while confirming that MPEC-MFCQ still holds.

## Source correspondence

Anchored to `Paper03October2021.tex` (`arXiv:2110.01697v1`): Section 2.1 (`CrossValidationFolds`),
Proposition 3(e) (``), Section 3.2 (``–``), Proposition 5
(``), Proposition 6 (``, ``, ``–``),
and Theorem 3 (``). See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped BigOperators Gradient

namespace Papers.arxiv_2110_01697

/-! ### 1. Genuine Equal-Partition 2-Fold Cross-Validation Datasets -/

section TwoFoldDatasets

/-- Two-fold orthogonal labeled sample table: fold `0` holds `((1, 0), +1)` and fold `1` holds
`((0, 1), -1)`. -/
def twoFoldOrthogonalSamples : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0, _ => (WithLp.toLp 2 ![1, 0], 1)
  | 1, _ => (WithLp.toLp 2 ![0, 1], -1)

/-- Equal-partition two-fold cross-validation dataset built from `twoFoldOrthogonalSamples`. -/
def twoFoldOrthogonalFolds : CrossValidationFolds 2 1 1 2 :=
  CrossValidationFolds.ofEqualPartition twoFoldOrthogonalSamples fun t _ ↦ by
    fin_cases t <;> simp [twoFoldOrthogonalSamples]

/-- Two-fold coupled labeled sample table: fold `0` holds `((1, 1), +1)` and fold `1` holds
`((1, 0), -1)`. -/
def twoFoldCoupledSamples : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0, _ => (WithLp.toLp 2 ![1, 1], 1)
  | 1, _ => (WithLp.toLp 2 ![1, 0], -1)

/-- Equal-partition two-fold cross-validation dataset built from `twoFoldCoupledSamples`. -/
def twoFoldCoupledFolds : CrossValidationFolds 2 1 1 2 :=
  CrossValidationFolds.ofEqualPartition twoFoldCoupledSamples fun t _ ↦ by
    fin_cases t <;> simp [twoFoldCoupledSamples]

@[simp, grind =] lemma twoFoldOrthogonalFolds_valSample_zero :
    twoFoldOrthogonalFolds.valSample 0 0 = (WithLp.toLp 2 ![1, 0], 1) := rfl
@[simp, grind =] lemma twoFoldOrthogonalFolds_valSample_one :
    twoFoldOrthogonalFolds.valSample 1 0 = (WithLp.toLp 2 ![0, 1], -1) := rfl
@[simp, grind =] lemma twoFoldOrthogonalFolds_trainSample_zero :
    twoFoldOrthogonalFolds.trainSample 0 0 = (WithLp.toLp 2 ![0, 1], -1) := rfl
@[simp, grind =] lemma twoFoldOrthogonalFolds_trainSample_one :
    twoFoldOrthogonalFolds.trainSample 1 0 = (WithLp.toLp 2 ![1, 0], 1) := rfl

@[simp, grind =] lemma twoFoldCoupledFolds_valSample_zero :
    twoFoldCoupledFolds.valSample 0 0 = (WithLp.toLp 2 ![1, 1], 1) := rfl
@[simp, grind =] lemma twoFoldCoupledFolds_valSample_one :
    twoFoldCoupledFolds.valSample 1 0 = (WithLp.toLp 2 ![1, 0], -1) := rfl
@[simp, grind =] lemma twoFoldCoupledFolds_trainSample_zero :
    twoFoldCoupledFolds.trainSample 0 0 = (WithLp.toLp 2 ![1, 0], -1) := rfl
@[simp, grind =] lemma twoFoldCoupledFolds_trainSample_one :
    twoFoldCoupledFolds.trainSample 1 0 = (WithLp.toLp 2 ![1, 1], 1) := rfl

private lemma euclidean_ne_of_coord_ne {x y : EuclideanSpace ℝ (Fin 2)} (j : Fin 2)
    (h : x.ofLp j ≠ y.ofLp j) : x ≠ y := fun hxy ↦ h (congrArg (fun z ↦ z.ofLp j) hxy)

private lemma mpecMatrixP_part2_entry {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)
    (p : Fin T × Fin m₁) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixP F (Sum.inr (Sum.inl p)) k = match k with
      | Sum.inr (Sum.inl q) => if p = q then -1 else 0
      | _ => 0 := by rcases k with i | q | q | q | q <;> rfl

private lemma mpecMatrixQ_part1_entry {T m₁ m₂ : ℕ} (p : Fin T × Fin m₁)
    (k : MPECColIdx T m₁ m₂) :
    mpecMatrixQ T m₁ m₂ (Sum.inl p) k = match k with
      | Sum.inr (Sum.inl q) => if p = q then 1 else 0
      | _ => 0 := by
  rcases k with i | q | q | q | q
  · rfl
  · change (if (Sum.inl p : MPECConIdx T m₁ m₂) = Sum.inl q then (1 : ℝ) else 0) = _; simp
  · change (if (Sum.inl p : MPECConIdx T m₁ m₂) = Sum.inr (Sum.inl q) then (1 : ℝ) else 0) = 0
    simp
  · change (if (Sum.inl p : MPECConIdx T m₁ m₂) =
      Sum.inr (Sum.inr (Sum.inl q)) then (1 : ℝ) else 0) = 0; simp
  · change (if (Sum.inl p : MPECConIdx T m₁ m₂) =
      Sum.inr (Sum.inr (Sum.inr q)) then (1 : ℝ) else 0) = 0; simp

/-- Non-degeneracy of `twoFoldOrthogonalFolds`: nonzero distinct feature vectors and both binary
labels `+1` and `-1` are present. -/
theorem twoFoldOrthogonalFolds_nondegenerate :
    (twoFoldOrthogonalFolds.valSample 0 0).1 ≠ 0 ∧
      (twoFoldOrthogonalFolds.valSample 1 0).1 ≠ 0 ∧
      (twoFoldOrthogonalFolds.valSample 0 0).1 ≠ (twoFoldOrthogonalFolds.valSample 1 0).1 ∧
      (twoFoldOrthogonalFolds.valSample 0 0).2 = 1 ∧
      (twoFoldOrthogonalFolds.valSample 1 0).2 = -1 :=
  ⟨euclidean_ne_of_coord_ne 0 (by norm_num), euclidean_ne_of_coord_ne 1 (by norm_num),
    euclidean_ne_of_coord_ne 0 (by norm_num), rfl, rfl⟩

/-- Non-degeneracy of `twoFoldCoupledFolds`: nonzero distinct feature vectors and both binary
labels `+1` and `-1` are present. -/
theorem twoFoldCoupledFolds_nondegenerate :
    (twoFoldCoupledFolds.valSample 0 0).1 ≠ 0 ∧
      (twoFoldCoupledFolds.valSample 1 0).1 ≠ 0 ∧
      (twoFoldCoupledFolds.valSample 0 0).1 ≠ (twoFoldCoupledFolds.valSample 1 0).1 ∧
      (twoFoldCoupledFolds.valSample 0 0).2 = 1 ∧
      (twoFoldCoupledFolds.valSample 1 0).2 = -1 :=
  ⟨euclidean_ne_of_coord_ne 0 (by norm_num), euclidean_ne_of_coord_ne 0 (by norm_num),
    euclidean_ne_of_coord_ne 1 (by norm_num), rfl, rfl⟩

/-- Action of `A Bᵀ` on `twoFoldOrthogonalFolds`: every entry vanishes by fold orthogonality. -/
theorem twoFoldOrthogonalFolds_val_train_mulVec (α : Fin 2 × Fin 1 → ℝ) (p : Fin 2 × Fin 1) :
    ((twoFoldOrthogonalFolds.valMatrix * twoFoldOrthogonalFolds.trainMatrixᵀ) *ᵥ α) p = 0 := by
  rcases p with ⟨t, i⟩; fin_cases i
  rw [CrossValidationFolds.valMatrix_mul_trainMatrix_transpose_mulVec]
  fin_cases t <;> simp [CrossValidationFolds.foldValMatrix_def,
    CrossValidationFolds.foldTrainMatrix_def, mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- Action of `B Bᵀ` on `twoFoldOrthogonalFolds`: the Gram matrix is the identity. -/
theorem twoFoldOrthogonalFolds_train_train_mulVec (α : Fin 2 × Fin 1 → ℝ) (p : Fin 2 × Fin 1) :
    ((twoFoldOrthogonalFolds.trainMatrix * twoFoldOrthogonalFolds.trainMatrixᵀ) *ᵥ α) p = α p := by
  rcases p with ⟨t, i⟩; fin_cases i
  rw [CrossValidationFolds.trainMatrix_mul_trainMatrix_transpose_mulVec]
  fin_cases t <;> simp [CrossValidationFolds.foldTrainMatrix_def, mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- Action of `A Bᵀ` on `twoFoldCoupledFolds`: each fold score is `-α_t`. -/
theorem twoFoldCoupledFolds_val_train_mulVec (α : Fin 2 × Fin 1 → ℝ) (p : Fin 2 × Fin 1) :
    ((twoFoldCoupledFolds.valMatrix * twoFoldCoupledFolds.trainMatrixᵀ) *ᵥ α) p = -α p := by
  rcases p with ⟨t, i⟩; fin_cases i
  rw [CrossValidationFolds.valMatrix_mul_trainMatrix_transpose_mulVec]
  fin_cases t <;> simp [CrossValidationFolds.foldValMatrix_def,
    CrossValidationFolds.foldTrainMatrix_def, mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- Action of `B Bᵀ` on `twoFoldCoupledFolds`: fold `0` scales by `1` and fold `1` scales by `2`. -/
theorem twoFoldCoupledFolds_train_train_mulVec (α : Fin 2 × Fin 1 → ℝ) (p : Fin 2 × Fin 1) :
    ((twoFoldCoupledFolds.trainMatrix * twoFoldCoupledFolds.trainMatrixᵀ) *ᵥ α) p =
      if p.1 = 0 then α p else 2 * α p := by
  rcases p with ⟨t, i⟩; fin_cases i
  rw [CrossValidationFolds.trainMatrix_mul_trainMatrix_transpose_mulVec]
  fin_cases t
  · simp [CrossValidationFolds.foldTrainMatrix_def, mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [CrossValidationFolds.foldTrainMatrix_def, mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]; norm_num

/-- The validation-training cross-Gram matrix `A Bᵀ` of `twoFoldCoupledFolds` is nonzero. -/
theorem twoFoldCoupledFolds_val_train_ne_zero :
    twoFoldCoupledFolds.valMatrix * twoFoldCoupledFolds.trainMatrixᵀ ≠ 0 := by
  intro h
  have hv := congrArg (fun M ↦ (M *ᵥ fun _ ↦ (1 : ℝ)) (0, 0)) h
  rw [twoFoldCoupledFolds_val_train_mulVec, zero_mulVec, Pi.zero_apply] at hv; norm_num at hv

end TwoFoldDatasets

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitness

/-- Regular feasible MPEC point on `twoFoldCoupledFolds` with `C = 1`, `ζ = (1, 1)`,
`z = (1, 1/2)`, `α = (1, 1/2)`, and `ξ = (0, 0)`. -/
noncomputable def regularWitnessPoint : MPECVar 2 1 1 :=
  packMPECVar 1 (fun _ ↦ 1) (fun p ↦ if p.1 = 0 then 1 else 1 / 2)
    (fun p ↦ if p.1 = 0 then 1 else 1 / 2) 0

/-- Primal-optimal fold weight vectors `w^0 = (-1, 0)` and `w^1 = (1/2, 1/2)` induced by
`regularWitnessPoint` on `twoFoldCoupledFolds`. -/
noncomputable def regularWitnessWeights : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ WithLp.toLp 2
    ((twoFoldCoupledFolds.foldTrainMatrix t)ᵀ *ᵥ fun j ↦ varAlpha regularWitnessPoint (t, j))

/-- `regularWitnessPoint` is feasible for `svcMPEC twoFoldCoupledFolds`. -/
theorem regularWitnessPoint_isFeasible :
    (svcMPEC twoFoldCoupledFolds).IsFeasible regularWitnessPoint := by
  rw [svcMPEC_isFeasible_iff]
  refine ⟨⟨fun p ↦ ?_, fun p ↦ ?_⟩, ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · rcases p with ⟨t, i⟩; fin_cases i; rw [twoFoldCoupledFolds_val_train_mulVec]
    fin_cases t <;> simp [regularWitnessPoint]
  · rcases p with ⟨t, i⟩; fin_cases i; fin_cases t <;> simp [regularWitnessPoint]
  · rcases p with ⟨t, i⟩; fin_cases i; rw [twoFoldCoupledFolds_train_train_mulVec]
    fin_cases t <;> simp [regularWitnessPoint]
  · rcases p with ⟨t, i⟩; fin_cases i; fin_cases t
    · simp [regularWitnessPoint]
    · simp [regularWitnessPoint]; norm_num

/-- `regularWitnessPoint` has empty upper-bound biactive index set `idxGH2`. -/
theorem regularWitnessPoint_idxGH2_empty :
    idxGH2 twoFoldCoupledFolds regularWitnessPoint = ∅ := by
  ext ⟨t, i⟩; fin_cases i
  simp only [mem_idxGH2_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases t <;> simp [regularWitnessPoint]

/-- `regularWitnessPoint` is Clarke stationary (`IsSVCCStationary`) for
`svcMPEC twoFoldCoupledFolds`. -/
theorem regularWitnessPoint_isCStationary :
    IsSVCCStationary twoFoldCoupledFolds regularWitnessPoint := by
  rw [isSVCCStationary_iff_gradient]
  refine ⟨regularWitnessPoint_isFeasible,
    Sum.elim 0 (Sum.elim (fun _ ↦ (-1 / 2 : ℝ)) (Sum.elim 0 0)), 0, ?_, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  · rw [gradient_svcMPEC_obj]
    simp only [gradient_svcMPEC_compG, gradient_svcMPEC_compH, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, sub_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_add, add_zero, PiLp.ext_iff]
    intro k
    simp only [PiLp.sub_apply, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, mpecObjVec_def, packMPECVar_def, mpecMatrixP_part2_entry]
    rcases k with i | p | p | p | p
    · fin_cases i; simp
    · simp only [Sum.elim_inr, Sum.elim_inl, mul_ite, mul_neg, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    · simp
    · simp
    · simp
  · rintro (p | p | p | p) hi
    · rfl
    · have hH2 := (mem_svcMPEC_indexH_part2_iff twoFoldCoupledFolds).mp hi
      rw [mem_idxH2_iff] at hH2
      simp only [regularWitnessPoint, varZeta_packMPECVar, sub_self, lt_self_iff_false] at hH2
      exact False.elim hH2.2
    · rfl
    · rfl

/-- Both fold weight vectors in `regularWitnessWeights` are nonzero. -/
theorem regularWitnessWeights_ne_zero :
    regularWitnessWeights 0 ≠ 0 ∧ regularWitnessWeights 1 ≠ 0 := by
  refine ⟨euclidean_ne_of_coord_ne 0 ?_, euclidean_ne_of_coord_ne 0 ?_⟩ <;>
    simp [regularWitnessWeights, regularWitnessPoint, CrossValidationFolds.foldTrainMatrix_def,
      labeledDesignMatrix_transpose_mulVec]

/-- Joint intended-domain non-vacuity on `twoFoldCoupledFolds`: there exist a feasible MPEC point
`v` with `0 < varC v`, `idxGH2 = ∅`, MPEC-MFCQ, C-stationarity, vanishing constraint violation,
the exact twelve regular index-set identities, and the reduced-matrix characterization of
MPEC-MFCQ, together with bilevel-feasible nonzero fold weights `w 0 ≠ 0` and `w 1 ≠ 0`. -/
theorem exists_regular_intended_domain_witness :
    ∃ (v : MPECVar 2 1 1) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (svcMPEC twoFoldCoupledFolds).IsFeasible v ∧
      0 < varC v ∧
      idxGH2 twoFoldCoupledFolds v = ∅ ∧
      HasSVCMPECMFCQ twoFoldCoupledFolds v ∧
      IsSVCCStationary twoFoldCoupledFolds v ∧
      IsBilevelFeasible twoFoldCoupledFolds (varC v) w ∧
      w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
      constraintViolation twoFoldCoupledFolds v = 0 ∧
      (idxH1 twoFoldCoupledFolds v =
          psi2 twoFoldCoupledFolds (varZeta v) (varZ v) (varAlpha v) ∧
        idxG1 twoFoldCoupledFolds v =
          psi1Pos twoFoldCoupledFolds (varZeta v) (varZ v) (varAlpha v) ∪
            psi3 twoFoldCoupledFolds (varZeta v) (varZ v) (varAlpha v) ∧
        idxGH1 twoFoldCoupledFolds v =
          psi1Zero twoFoldCoupledFolds (varZeta v) (varZ v) (varAlpha v) ∧
        idxH2 twoFoldCoupledFolds v =
          psi1 twoFoldCoupledFolds (varZeta v) (varZ v) (varAlpha v) ∪
            psi2 twoFoldCoupledFolds (varZeta v) (varZ v) (varAlpha v) ∧
        idxG2 twoFoldCoupledFolds v =
          psi3 twoFoldCoupledFolds (varZeta v) (varZ v) (varAlpha v) ∧
        idxGH2 twoFoldCoupledFolds v = ∅ ∧
        idxH3 twoFoldCoupledFolds v =
          lambda2 twoFoldCoupledFolds (varAlpha v) (varXi v) ∧
        idxG3 twoFoldCoupledFolds v =
          lambda3 twoFoldCoupledFolds (varC v) (varAlpha v) (varXi v) ∪
            lambdaU twoFoldCoupledFolds (varC v) (varAlpha v) (varXi v) ∧
        idxGH3 twoFoldCoupledFolds v =
          lambda1 twoFoldCoupledFolds (varAlpha v) (varXi v) ∧
        idxH4 twoFoldCoupledFolds v =
          lambda1 twoFoldCoupledFolds (varAlpha v) (varXi v) ∪
            lambda2 twoFoldCoupledFolds (varAlpha v) (varXi v) ∪
            lambda3Pos twoFoldCoupledFolds (varC v) (varAlpha v) (varXi v) ∧
        idxG4 twoFoldCoupledFolds v =
          lambdaU twoFoldCoupledFolds (varC v) (varAlpha v) (varXi v) ∧
        idxGH4 twoFoldCoupledFolds v =
          lambda3Eq twoFoldCoupledFolds (varC v) (varAlpha v) (varXi v)) ∧
      (HasSVCMPECMFCQ twoFoldCoupledFolds v ↔
        Complementarity.PositiveLinearIndependent
          (fun r : Gamma14RowIdx twoFoldCoupledFolds v ↦
            WithLp.toLp 2 (gammaMat14 twoFoldCoupledFolds v r))) := by
  have hfeas := regularWitnessPoint_isFeasible
  have hC : 0 < varC regularWitnessPoint := by simp [regularWitnessPoint]
  have hGH2 := regularWitnessPoint_idxGH2_empty
  exact ⟨regularWitnessPoint, regularWitnessWeights, hfeas, hC, hGH2,
    svc_hasMPECMFCQ_of_isFeasible twoFoldCoupledFolds hfeas, regularWitnessPoint_isCStationary,
    (bilevel_of_svcMPEC_isFeasible twoFoldCoupledFolds (by omega) (by omega) hfeas).1,
    regularWitnessWeights_ne_zero.1, regularWitnessWeights_ne_zero.2,
    (constraintViolation_eq_zero_iff twoFoldCoupledFolds regularWitnessPoint).mpr hfeas,
    index_relations_of_regular twoFoldCoupledFolds hfeas hGH2 hC,
    hasSVCMPECMFCQ_iff_gammaMat14_of_idxGH2_empty twoFoldCoupledFolds hfeas hGH2⟩

/-- Regular feasible C-stationary witness on `twoFoldOrthogonalFolds` at `C = 1`, `ζ = 0`, `z = 0`,
`α = (1, 1)`, `ξ = 0`, contrasting with the boundary `idxGH2 ≠ ∅` point below. -/
theorem twoFoldOrthogonalFolds_regular_witness :
    let v : MPECVar 2 1 1 := packMPECVar 1 0 0 (fun _ ↦ 1) 0
    let w : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2
        ((twoFoldOrthogonalFolds.foldTrainMatrix t)ᵀ *ᵥ fun j ↦ varAlpha v (t, j))
    (svcMPEC twoFoldOrthogonalFolds).IsFeasible v ∧ 0 < varC v ∧
      idxGH2 twoFoldOrthogonalFolds v = ∅ ∧ HasSVCMPECMFCQ twoFoldOrthogonalFolds v ∧
      IsSVCCStationary twoFoldOrthogonalFolds v ∧
      IsBilevelFeasible twoFoldOrthogonalFolds (varC v) w ∧ w 0 ≠ 0 ∧ w 1 ≠ 0 := by
  intro v w
  have hfeas : (svcMPEC twoFoldOrthogonalFolds).IsFeasible v := by
    rw [svcMPEC_isFeasible_iff]
    refine ⟨⟨fun p ↦ ?_, fun _ ↦ by simp [v]⟩, ⟨fun p ↦ ?_, fun _ ↦ by simp [v]⟩⟩
    · rw [twoFoldOrthogonalFolds_val_train_mulVec]; simp [v]
    · rw [twoFoldOrthogonalFolds_train_train_mulVec]; simp [v]
  have hcstat : IsSVCCStationary twoFoldOrthogonalFolds v := by
    rw [isSVCCStationary_iff_gradient]
    refine ⟨hfeas, 0, Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (Sum.elim 0 (Sum.elim 0 0)), ?_,
      fun _ _ ↦ rfl, ?_, fun _ _ ↦ by simp⟩
    · rw [gradient_svcMPEC_obj]
      simp only [gradient_svcMPEC_compG, gradient_svcMPEC_compH, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, sub_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        add_zero, PiLp.ext_iff]
      intro k
      simp only [PiLp.sub_apply, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, mpecObjVec_def, packMPECVar_def, mpecMatrixQ_part1_entry]
      rcases k with i | p | p | p | p
      · fin_cases i; simp
      · simp only [Sum.elim_inr, Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        norm_num
      · simp
      · simp
      · simp
    · rintro (p | p | p | p) hi
      · have hG1 := (mem_svcMPEC_indexG_part1_iff twoFoldOrthogonalFolds).mp hi
        rw [mem_idxG1_iff] at hG1; simp [v] at hG1
      · rfl
      · rfl
      · rfl
  exact ⟨hfeas, by simp [v], by ext p; simp [mem_idxGH2_iff, v],
    svc_hasMPECMFCQ_of_isFeasible twoFoldOrthogonalFolds hfeas, hcstat,
    (bilevel_of_svcMPEC_isFeasible twoFoldOrthogonalFolds (by omega) (by omega) hfeas).1,
    euclidean_ne_of_coord_ne 1 (by
      simp [w, v, CrossValidationFolds.foldTrainMatrix_def, labeledDesignMatrix_transpose_mulVec]),
    euclidean_ne_of_coord_ne 0 (by
      simp [w, v, CrossValidationFolds.foldTrainMatrix_def, labeledDesignMatrix_transpose_mulVec])⟩

end IntendedDomainWitness

/-! ### 3. Counterexample 1: Nonempty `idxGH2` at `C = 1 > 0` -/

section Erratum1Counterexample

/-- Feasible MPEC point on `twoFoldOrthogonalFolds` with `C = 1`, `ζ = (1, 0)`, `z = (0, 0)`,
`α = (1, 1)`, and `ξ = (0, 0)`, witnessing `idxGH2 ≠ ∅`. -/
def erratum1Point : MPECVar 2 1 1 :=
  packMPECVar 1 (fun p ↦ if p.1 = 0 then 1 else 0) 0 (fun _ ↦ 1) 0

/-- Primal-optimal fold weight vectors `w^0 = (0, -1)` and `w^1 = (1, 0)` induced by
`erratum1Point` on `twoFoldOrthogonalFolds`. -/
def erratum1Weights : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ WithLp.toLp 2
    ((twoFoldOrthogonalFolds.foldTrainMatrix t)ᵀ *ᵥ fun j ↦ varAlpha erratum1Point (t, j))

/-- `erratum1Point` is feasible for `svcMPEC twoFoldOrthogonalFolds`. -/
theorem erratum1Point_isFeasible :
    (svcMPEC twoFoldOrthogonalFolds).IsFeasible erratum1Point := by
  rw [svcMPEC_isFeasible_iff]
  refine ⟨⟨fun p ↦ ?_, fun p ↦ ?_⟩, ⟨fun p ↦ ?_, fun _ ↦ by simp [erratum1Point]⟩⟩
  · rcases p with ⟨t, i⟩; fin_cases i; rw [twoFoldOrthogonalFolds_val_train_mulVec]
    fin_cases t <;> simp [erratum1Point]
  · rcases p with ⟨t, i⟩; fin_cases i; fin_cases t <;> simp [erratum1Point]
  · rw [twoFoldOrthogonalFolds_train_train_mulVec]; simp [erratum1Point]

/-- Counterexample on `twoFoldOrthogonalFolds` at `C = 1 > 0` with nonzero primal-optimal fold
weights `w^0 = (0, -1)` and `w^1 = (1, 0)`: `erratum1Point` is MPEC-feasible with `0 < varC`,
refutes `idxGH2 = ∅`, `idxG1 = psi1Pos ∪ psi3`, `psi1 ∪ psi2 ∪ psi3 = Set.univ`, and completeness
of the reduced active-gradient matrix (`Gamma14RowIdx` misses the active gradient of `G₂` at
`(0, 0)` and has strictly smaller cardinality than `ActiveGradIdx`), while still satisfying
`HasSVCMPECMFCQ`. -/
theorem erratum_prop5_prop6_idxGH2_nonempty :
    (svcMPEC twoFoldOrthogonalFolds).IsFeasible erratum1Point ∧
      0 < varC erratum1Point ∧ varC erratum1Point = 1 ∧
      IsBilevelFeasible twoFoldOrthogonalFolds 1 erratum1Weights ∧
      erratum1Weights 0 ≠ 0 ∧ erratum1Weights 1 ≠ 0 ∧
      (0, 0) ∈ idxGH2 twoFoldOrthogonalFolds erratum1Point ∧
      idxGH2 twoFoldOrthogonalFolds erratum1Point ≠ ∅ ∧
      (0, 0) ∈ idxG1 twoFoldOrthogonalFolds erratum1Point ∧
      (0, 0) ∉ psi1Pos twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ∪
        psi3 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ∧
      idxG1 twoFoldOrthogonalFolds erratum1Point ≠
        psi1Pos twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
            (varAlpha erratum1Point) ∪
          psi3 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
            (varAlpha erratum1Point) ∧
      psi1 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ∪
        psi2 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ∪
        psi3 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ≠ Set.univ ∧
      (∃ hmem : Sum.inr (Sum.inl ((0 : Fin 2), (0 : Fin 1))) ∈
          (svcMPEC twoFoldOrthogonalFolds).indexG erratum1Point ∪
            (svcMPEC twoFoldOrthogonalFolds).indexGH erratum1Point,
        Sum.inl ⟨Sum.inr (Sum.inl ((0 : Fin 2), (0 : Fin 1))), hmem⟩ ∉
          Set.range (gamma16ToActiveGradIdx twoFoldOrthogonalFolds erratum1Point ∘
            Gamma16RowIdx.of14)) ∧
      Fintype.card (Gamma14RowIdx twoFoldOrthogonalFolds erratum1Point) <
        Fintype.card (Gamma16RowIdx twoFoldOrthogonalFolds erratum1Point) ∧
      (∀ [Fintype (ActiveGradIdx twoFoldOrthogonalFolds erratum1Point)],
        Fintype.card (Gamma14RowIdx twoFoldOrthogonalFolds erratum1Point) <
          Fintype.card (ActiveGradIdx twoFoldOrthogonalFolds erratum1Point)) ∧
      HasSVCMPECMFCQ twoFoldOrthogonalFolds erratum1Point := by
  have hfeas := erratum1Point_isFeasible
  have hbi : IsBilevelFeasible twoFoldOrthogonalFolds 1 erratum1Weights :=
    (bilevel_of_svcMPEC_isFeasible twoFoldOrthogonalFolds (by omega) (by omega) hfeas).1
  have hw0 : erratum1Weights 0 ≠ 0 := euclidean_ne_of_coord_ne 1 (by
    simp [erratum1Weights, erratum1Point, CrossValidationFolds.foldTrainMatrix_def,
      labeledDesignMatrix_transpose_mulVec])
  have hw1 : erratum1Weights 1 ≠ 0 := euclidean_ne_of_coord_ne 0 (by
    simp [erratum1Weights, erratum1Point, CrossValidationFolds.foldTrainMatrix_def,
      labeledDesignMatrix_transpose_mulVec])
  have hGH2_mem : ((0 : Fin 2), (0 : Fin 1)) ∈ idxGH2 twoFoldOrthogonalFolds erratum1Point := by
    simp [mem_idxGH2_iff, erratum1Point]
  have hG1_mem : ((0 : Fin 2), (0 : Fin 1)) ∈ idxG1 twoFoldOrthogonalFolds erratum1Point := by
    simp [mem_idxG1_iff, valResidual_def, twoFoldOrthogonalFolds_val_train_mulVec, erratum1Point]
  have hnot_psi1Pos_psi3 :
      ((0 : Fin 2), (0 : Fin 1)) ∉
        psi1Pos twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
            (varAlpha erratum1Point) ∪
          psi3 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
            (varAlpha erratum1Point) := by
    simp [mem_psi1Pos_iff, mem_psi3_iff, erratum1Point]
  have hpsi_ne_univ :
      psi1 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ∪
        psi2 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ∪
        psi3 twoFoldOrthogonalFolds (varZeta erratum1Point) (varZ erratum1Point)
          (varAlpha erratum1Point) ≠ Set.univ := by
    intro h
    have h0 : ((0 : Fin 2), (0 : Fin 1)) ∈ _ := h.symm ▸ Set.mem_univ _
    simp [mem_psi1_iff, mem_psi2_iff, mem_psi3_iff, erratum1Point] at h0
  have hmem_idx : Sum.inr (Sum.inl ((0 : Fin 2), (0 : Fin 1))) ∈
      (svcMPEC twoFoldOrthogonalFolds).indexG erratum1Point ∪
        (svcMPEC twoFoldOrthogonalFolds).indexGH erratum1Point :=
    Or.inr ((mem_svcMPEC_indexGH_part2_iff twoFoldOrthogonalFolds).mpr hGH2_mem)
  have hinj_of14 : Function.Injective
      (Gamma16RowIdx.of14 (F := twoFoldOrthogonalFolds) (v := erratum1Point)) := by
    intro r₁ r₂ h; cases h; rfl
  have hnot_range16 :
      Gamma16RowIdx.rowE2 (F := twoFoldOrthogonalFolds) (v := erratum1Point)
          ⟨(0, 0), hGH2_mem⟩ ∉
        Set.range (Gamma16RowIdx.of14 (F := twoFoldOrthogonalFolds) (v := erratum1Point)) := by
    rintro ⟨r, hr⟩; cases hr
  have hinj14 : Function.Injective
      (gamma16ToActiveGradIdx twoFoldOrthogonalFolds erratum1Point ∘ Gamma16RowIdx.of14) :=
    (gamma16ToActiveGradEquiv twoFoldOrthogonalFolds erratum1Point).injective.comp hinj_of14
  have hnot_range :
      Sum.inl ⟨Sum.inr (Sum.inl ((0 : Fin 2), (0 : Fin 1))), hmem_idx⟩ ∉
        Set.range (gamma16ToActiveGradIdx twoFoldOrthogonalFolds erratum1Point ∘
          Gamma16RowIdx.of14) := by
    rintro ⟨r, hr⟩
    have heq : gamma16ToActiveGradEquiv twoFoldOrthogonalFolds erratum1Point (.of14 r) =
        gamma16ToActiveGradEquiv twoFoldOrthogonalFolds erratum1Point
          (.rowE2 ⟨(0, 0), hGH2_mem⟩) := hr
    have hcontra := (gamma16ToActiveGradEquiv twoFoldOrthogonalFolds erratum1Point).injective heq
    cases hcontra
  exact ⟨hfeas, by simp [erratum1Point], rfl, hbi, hw0, hw1, hGH2_mem,
    Set.nonempty_iff_ne_empty.mp ⟨(0, 0), hGH2_mem⟩, hG1_mem, hnot_psi1Pos_psi3,
    fun h ↦ hnot_psi1Pos_psi3 (h ▸ hG1_mem), hpsi_ne_univ, ⟨hmem_idx, hnot_range⟩,
    Fintype.card_lt_of_injective_of_notMem _ hinj_of14 hnot_range16,
    Fintype.card_lt_of_injective_of_notMem _ hinj14 hnot_range,
    svc_hasMPECMFCQ_of_isFeasible twoFoldOrthogonalFolds hfeas⟩

end Erratum1Counterexample

/-! ### 4. Counterexample 2: Boundary Regime `C = 0` -/

section Erratum2Counterexample

/-- Feasible MPEC point on `twoFoldOrthogonalFolds` at the boundary `C = 0` with `ζ = 0`, `z = 0`,
`α = 0`, and `ξ = (1, 2)`. -/
def erratum2Point : MPECVar 2 1 1 :=
  packMPECVar 0 0 0 0 (fun p ↦ if p.1 = 0 then 1 else 2)

/-- `erratum2Point` is feasible for `svcMPEC twoFoldOrthogonalFolds`. -/
theorem erratum2Point_isFeasible :
    (svcMPEC twoFoldOrthogonalFolds).IsFeasible erratum2Point := by
  rw [svcMPEC_isFeasible_iff]
  refine ⟨⟨fun p ↦ ?_, fun _ ↦ by simp [erratum2Point]⟩, ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · rw [twoFoldOrthogonalFolds_val_train_mulVec]; simp [erratum2Point]
  · rcases p with ⟨t, i⟩; fin_cases i; rw [twoFoldOrthogonalFolds_train_train_mulVec]
    fin_cases t <;> simp [erratum2Point]
  · rcases p with ⟨t, i⟩; fin_cases i; fin_cases t <;> simp [erratum2Point]

/-- Counterexample on `twoFoldOrthogonalFolds` at the boundary `C = 0`: `erratum2Point` is
MPEC-feasible and satisfies reduced lower-level KKT, places `(0, 0)` in `lambda5` without being a
support vector, and refutes the unqualified lower-level complementarity index-set identities
`idxGH3 = lambda1`, `idxG3 = lambda3 ∪ lambdaU`, `idxH3 = lambda2`, and `idxG4 = lambdaU`, while
still satisfying `HasSVCMPECMFCQ`. -/
theorem erratum_prop3_prop5_at_C_zero :
    (svcMPEC twoFoldOrthogonalFolds).IsFeasible erratum2Point ∧
      IsReducedLowerKKT twoFoldOrthogonalFolds.trainMatrix 0
        (varAlpha erratum2Point) (varXi erratum2Point) ∧
      varC erratum2Point = 0 ∧
      ((0 : Fin 2), (0 : Fin 1)) ∈
        lambda5 twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) ∧
      ¬ IsSupportVector (varAlpha erratum2Point) ((0 : Fin 2), (0 : Fin 1)) ∧
      idxGH3 twoFoldOrthogonalFolds erratum2Point ≠
        lambda1 twoFoldOrthogonalFolds (varAlpha erratum2Point) (varXi erratum2Point) ∧
      idxG3 twoFoldOrthogonalFolds erratum2Point ≠
        lambda3 twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) ∪
          lambdaU twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) ∧
      idxH3 twoFoldOrthogonalFolds erratum2Point ≠
        lambda2 twoFoldOrthogonalFolds (varAlpha erratum2Point) (varXi erratum2Point) ∧
      idxG4 twoFoldOrthogonalFolds erratum2Point ≠
        lambdaU twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) ∧
      HasSVCMPECMFCQ twoFoldOrthogonalFolds erratum2Point := by
  have hfeas := erratum2Point_isFeasible
  have hred : IsReducedLowerKKT twoFoldOrthogonalFolds.trainMatrix 0
      (varAlpha erratum2Point) (varXi erratum2Point) :=
    ((svcMPEC_isFeasible_iff twoFoldOrthogonalFolds erratum2Point).mp hfeas).2
  have hres0 : trainResidual twoFoldOrthogonalFolds
      (varAlpha erratum2Point) (varXi erratum2Point) (0, 0) = 0 := by
    simp [trainResidual_def, twoFoldOrthogonalFolds_train_train_mulVec, erratum2Point]
  have hres1 : trainResidual twoFoldOrthogonalFolds
      (varAlpha erratum2Point) (varXi erratum2Point) (1, 0) = 1 := by
    simp [trainResidual_def, twoFoldOrthogonalFolds_train_train_mulVec, erratum2Point]; norm_num
  have hGH3_ne : idxGH3 twoFoldOrthogonalFolds erratum2Point ≠
      lambda1 twoFoldOrthogonalFolds (varAlpha erratum2Point) (varXi erratum2Point) := by
    intro h
    have h1 : ((0 : Fin 2), (0 : Fin 1)) ∈
        lambda1 twoFoldOrthogonalFolds (varAlpha erratum2Point) (varXi erratum2Point) :=
      h ▸ (by rw [mem_idxGH3_iff, hres0]; simp [erratum2Point])
    simp [mem_lambda1_iff, erratum2Point] at h1
  have hG3_ne : idxG3 twoFoldOrthogonalFolds erratum2Point ≠
      lambda3 twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) ∪
        lambdaU twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) := by
    intro h
    have h1 : ((0 : Fin 2), (0 : Fin 1)) ∈ idxG3 twoFoldOrthogonalFolds erratum2Point :=
      h.symm ▸ Or.inr (by rw [mem_lambdaU_iff, hres0]; simp [erratum2Point])
    simp [mem_idxG3_iff, erratum2Point] at h1
  have hH3_ne : idxH3 twoFoldOrthogonalFolds erratum2Point ≠
      lambda2 twoFoldOrthogonalFolds (varAlpha erratum2Point) (varXi erratum2Point) := by
    intro h
    have h1 : ((1 : Fin 2), (0 : Fin 1)) ∈
        lambda2 twoFoldOrthogonalFolds (varAlpha erratum2Point) (varXi erratum2Point) :=
      h ▸ (by rw [mem_idxH3_iff, hres1]; simp [erratum2Point])
    simp [mem_lambda2_iff, erratum2Point] at h1
  have hG4_ne : idxG4 twoFoldOrthogonalFolds erratum2Point ≠
      lambdaU twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) := by
    intro h
    have h1 : ((1 : Fin 2), (0 : Fin 1)) ∈
        lambdaU twoFoldOrthogonalFolds 0 (varAlpha erratum2Point) (varXi erratum2Point) :=
      h ▸ (by simp [mem_idxG4_iff, erratum2Point])
    simp [mem_lambdaU_iff, hres1] at h1
  exact ⟨hfeas, hred, rfl, by rw [mem_lambda5_iff, hres0]; simp [erratum2Point],
    by simp [isSupportVector_iff, erratum2Point], hGH3_ne, hG3_ne, hH3_ne, hG4_ne,
    svc_hasMPECMFCQ_of_isFeasible twoFoldOrthogonalFolds hfeas⟩

end Erratum2Counterexample

end Papers.arxiv_2110_01697
