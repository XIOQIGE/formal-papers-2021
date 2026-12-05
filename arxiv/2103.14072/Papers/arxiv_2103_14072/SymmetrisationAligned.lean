module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loučka, Petr Vašík, "On
   multi-conditioned conic fitting in Geometric algebra for conics", arXiv:2103.14072,
   https://arxiv.org/abs/2103.14072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14072.Symmetrisation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Fold Symmetrisation, Concrete Counterexamples, and Non-Vacuity

This module formalizes four-fold (central and axial) dataset symmetrisation for GAC conic fitting,
proves exact block-decoupling of `Pcon` and `w`-recovery maps, establishes sharp necessary and
sufficient spectral conditions under which four-fold symmetrised general conic fitting recovers
the axes-aligned origin-centred solution, exhibits an explicit seven-point counterexample refuting
the unrestricted central and four-fold symmetrisation claims, and constructs a six-point joint
intended-domain witness, all under standard Lean axioms.

## Main Definitions

- `fullSymPts`: four-fold centrally and axially symmetrised dataset.
- `symCounterexamplePts`: seven-point dataset refuting unrestricted symmetrisation equivalence.
- `nonVacuityPts`: six-point dataset simultaneously satisfying all positive-definiteness and
  spectral dominance hypotheses.

## Main Theorems

- `gacCost_fullSymPts_split`, `Pcon_fullSymPts`, `generalW_fullSymPts`:
  exact quadratic and block-operator decoupling under four-fold symmetrisation.
- `proposition_solution_aligned_centred_symmetrisation_repaired`,
  `proposition_solution_aligned_centred_symmetrisation_necessity`: sharp spectral equivalence and
  necessity for four-fold symmetrisation.
- `proposition_centred_symmetrisation_counterexample`,
  `proposition_aligned_centred_symmetrisation_counterexample`: concrete disproofs of the
  unrestricted symmetrisation claims.
- `intended_domain_non_vacuous`: joint non-vacuity witness.
-/

namespace Papers.arxiv_2103_14072

open Matrix

public section

noncomputable section

/-! ## Section 1: Local Matrix Helpers -/

private theorem inv_diag_fin2 {d0 d1 : ℝ} (h0 : d0 ≠ 0) (h1 : d1 ≠ 0) :
    (!![d0, 0; 0, d1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![d0⁻¹, 0; 0, d1⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

private theorem posDef_add_posSemidef {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  have h1 := hA.dotProduct_mulVec_pos hx; have h2 := hB.dotProduct_mulVec_nonneg x
  rw [add_mulVec, dotProduct_add]; linarith

private theorem dataBlockP0_diag_pos {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) :
    0 < gacDataMatrix pts 0 0 ∧ 0 < p0Al pts := by
  have h0 := hP0.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ one_ne_zero (congrFun h 0))
  have h1 := hP0.dotProduct_mulVec_pos (x := ![0, 1]) (fun h ↦ one_ne_zero (congrFun h 1))
  exact ⟨by simpa [dotProduct, mulVec, Fin.sum_univ_two, dataBlockP0_apply] using h0,
    by simpa [dotProduct, mulVec, Fin.sum_univ_two, dataBlockP0_apply, p0Al_apply] using h1⟩

private theorem PconAlCentred_diag_eq {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0Al pts).PosDef) :
    PconAlCentred pts 1 1 = PconAlCentred pts 0 0 := by
  have hPc : (dataBlockPcCentred pts).IsSymm := by
    ext i j; simpa [dataBlockPcCentred_apply] using
      congrFun (congrFun (gacDataMatrix_isSymm pts) (centredIdx i)) (centredIdx j)
  have hsym := congrFun (congrFun (schurMatrix_isSymm hP0 (dataBlockP1AlCentred pts) hPc) 0) 1
  rw [Matrix.transpose_apply] at hsym
  rw [PconAlCentred_def, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [craCentredMetricMatrix_apply, Fin.val_zero, Fin.val_one]; linarith [hsym]

private theorem corner_eig_lift {A : Matrix (Fin 2) (Fin 2) ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {c lam : ℝ} {v0 : Fin 2 → ℝ} (heig : A *ᵥ v0 = lam • v0) :
    (!![c * A 0 0, 0, 0, c * A 0 1;
        0, c * M 0 0, c * M 0 1, 0;
        0, c * M 1 0, c * M 1 1, 0;
        c * A 1 0, 0, 0, c * A 1 1] : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ ![v0 0, 0, 0, v0 1] =
      (c * lam) • ![v0 0, 0, 0, v0 1] := by
  have he0 := congrFun heig 0; have he1 := congrFun heig 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at he0 he1
  ext i; fin_cases i <;>
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, cons_val_zero, cons_val_one, cons_val, Pi.smul_apply, smul_eq_mul]
  · linear_combination c * he0
  · ring
  · ring
  · linear_combination c * he1

/-! ## Section 2: Four-Fold Central & Axial Symmetrisation -/

/-- Four-fold centrally and axially symmetrised dataset containing `(±x_i, ±y_i)`. -/
def fullSymPts {N : ℕ} (pts : Fin N → ℝ × ℝ) : Fin ((N + N) + (N + N)) → ℝ × ℝ :=
  Fin.addCases (centralSymPts pts)
    (Fin.addCases (fun i ↦ ((pts i).1, -(pts i).2)) (fun i ↦ (-(pts i).1, (pts i).2)))

/-- Definitional equation for `fullSymPts`. -/
theorem fullSymPts_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    fullSymPts pts =
      Fin.addCases (centralSymPts pts)
        (Fin.addCases (fun i ↦ ((pts i).1, -(pts i).2)) (fun i ↦ (-(pts i).1, (pts i).2))) := by
  rfl

/-- Exact quadratic splitting of the four-fold symmetrised fitting cost into its four orthogonal
`ℤ₂ × ℤ₂` parity sectors. -/
theorem gacCost_fullSymPts_split {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) :
    gacCost (fullSymPts pts) Q =
      4 * gacCost pts (gacAlignedCentredConic (Q 1) ![Q 2, Q 5]) +
        4 * (Q 0) ^ 2 * (∑ i, ((pts i).1 * (pts i).2) ^ 2) +
        4 * (Q 3) ^ 2 * (∑ i, (pts i).1 ^ 2) +
        4 * (Q 4) ^ 2 * (∑ i, (pts i).2 ^ 2) := by
  have hsplit : gacCost (fullSymPts pts) Q =
      ∑ i : Fin N,
        ((gacInner (gacEmbed (pts i)) Q) ^ 2 +
          (gacInner (gacEmbed (-(pts i).1, -(pts i).2)) Q) ^ 2 +
          (gacInner (gacEmbed ((pts i).1, -(pts i).2)) Q) ^ 2 +
          (gacInner (gacEmbed (-(pts i).1, (pts i).2)) Q) ^ 2) := by
    simp only [gacCost_apply, fullSymPts_def, centralSymPts_def, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsplit, gacCost_apply]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpp := conicEval_eq Q (pts i).1 (pts i).2
  have hmm := conicEval_eq Q (-(pts i).1) (-(pts i).2)
  have hpm := conicEval_eq Q (pts i).1 (-(pts i).2)
  have hmp := conicEval_eq Q (-(pts i).1) (pts i).2
  have hal := conicEval_eq (gacAlignedCentredConic (Q 1) ![Q 2, Q 5]) (pts i).1 (pts i).2
  simp only [conicEval_apply, Prod.mk.eta] at hpp hmm hpm hmp hal
  rw [hpp, hmm, hpm, hmp, hal]
  simp only [gacAlignedCentredConic_def, cons_val_zero, cons_val_one, cons_val]; ring

/-- For an axes-aligned origin-centred IPNS conic, four-fold symmetrisation quadruples the cost. -/
theorem gacCost_fullSymPts_of_isAlignedCentred {N : ℕ} (pts : Fin N → ℝ × ℝ) {Q : Fin 8 → ℝ}
    (hQ : IsAlignedCentredIPNSConic Q) :
    gacCost (fullSymPts pts) Q = 4 * gacCost pts Q := by
  rcases (isAlignedCentredIPNSConic_iff Q).mp hQ with ⟨_, h0, h3, h4⟩
  have hsplit := gacCost_fullSymPts_split pts Q
  rw [← eq_gacAlignedCentredConic_of_isAlignedCentred hQ, h0, h3, h4] at hsplit
  simpa using hsplit

/-- Additive decomposition of `gacDataMatrix` under four-fold symmetrisation. -/
theorem gacDataMatrix_fullSymPts {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    gacDataMatrix (fullSymPts pts) =
      gacDataMatrix (centralSymPts pts) +
        (gacDataMatrix (fun i ↦ ((pts i).1, -(pts i).2)) +
          gacDataMatrix (fun i ↦ (-(pts i).1, (pts i).2))) := by
  simp only [gacDataMatrix_def, fullSymPts_def, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right]

/-- Four-fold symmetrisation preserves positive definiteness of `reducedDataMatrix`. -/
theorem reducedDataMatrix_fullSymPts_posDef {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    (reducedDataMatrix (fullSymPts pts)).PosDef := by
  have heq : reducedDataMatrix (fullSymPts pts) =
      reducedDataMatrix (centralSymPts pts) +
        (reducedDataMatrix (fun i ↦ ((pts i).1, -(pts i).2)) +
          reducedDataMatrix (fun i ↦ (-(pts i).1, (pts i).2))) := by
    ext i j; simp [reducedDataMatrix_apply, gacDataMatrix_fullSymPts]
  rw [heq]
  simpa [add_assoc] using posDef_add_posSemidef
    (posDef_add_posSemidef (reducedDataMatrix_centralSymPts_posDef hP)
      (reducedDataMatrix_posSemidef _)) (reducedDataMatrix_posSemidef _)

private theorem gacDataMatrix_fullSymPts_entry {N : ℕ} (pts : Fin N → ℝ × ℝ) (j k : Fin 8) :
    gacDataMatrix (fullSymPts pts) j k =
      ∑ i : Fin N,
        ((gacMetricMatrix *ᵥ gacEmbed (pts i)) j * (gacMetricMatrix *ᵥ gacEmbed (pts i)) k +
          (gacMetricMatrix *ᵥ gacEmbed (-(pts i).1, -(pts i).2)) j *
            (gacMetricMatrix *ᵥ gacEmbed (-(pts i).1, -(pts i).2)) k +
          (gacMetricMatrix *ᵥ gacEmbed ((pts i).1, -(pts i).2)) j *
            (gacMetricMatrix *ᵥ gacEmbed ((pts i).1, -(pts i).2)) k +
          (gacMetricMatrix *ᵥ gacEmbed (-(pts i).1, (pts i).2)) j *
            (gacMetricMatrix *ᵥ gacEmbed (-(pts i).1, (pts i).2)) k) := by
  rw [gacDataMatrix_fullSymPts, gacDataMatrix_centralSymPts]
  simp only [Matrix.add_apply, gacDataMatrix_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private theorem dataBlockP0_fullSymPts {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    dataBlockP0 (fullSymPts pts) = !![4 * gacDataMatrix pts 0 0, 0; 0, 4 * p0Al pts] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dataBlockP0_apply, p0Al_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one] <;>
    rw [gacDataMatrix_fullSymPts_entry]
  all_goals
    first
    | (rw [gacDataMatrix_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_;
       simp [gacMetricMatrix_mulVec_gacEmbed]; ring)
    | (refine Finset.sum_eq_zero fun t _ ↦ ?_; simp [gacMetricMatrix_mulVec_gacEmbed])

private theorem dataBlockP1_fullSymPts_row0 {N : ℕ} (pts : Fin N → ℝ × ℝ) (j : Fin 4) :
    dataBlockP1 (fullSymPts pts) 0 j = 0 := by
  simp only [dataBlockP1_apply]; rw [gacDataMatrix_fullSymPts_entry]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  fin_cases j <;> simp [gacMetricMatrix_mulVec_gacEmbed]

private theorem dataBlockP1_fullSymPts_row1 {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    dataBlockP1 (fullSymPts pts) 1 0 = 4 * gacDataMatrix pts 1 2 ∧
      dataBlockP1 (fullSymPts pts) 1 1 = 0 ∧
      dataBlockP1 (fullSymPts pts) 1 2 = 0 ∧
      dataBlockP1 (fullSymPts pts) 1 3 = 4 * gacDataMatrix pts 1 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dataBlockP1_apply]
    rw [gacDataMatrix_fullSymPts_entry, gacDataMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [gacMetricMatrix_mulVec_gacEmbed]; ring
  · simp only [dataBlockP1_apply]; rw [gacDataMatrix_fullSymPts_entry]
    refine Finset.sum_eq_zero fun t _ ↦ ?_; simp [gacMetricMatrix_mulVec_gacEmbed]
  · simp only [dataBlockP1_apply]; rw [gacDataMatrix_fullSymPts_entry]
    refine Finset.sum_eq_zero fun t _ ↦ ?_; simp [gacMetricMatrix_mulVec_gacEmbed]
  · simp only [dataBlockP1_apply]
    rw [gacDataMatrix_fullSymPts_entry, gacDataMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [gacMetricMatrix_mulVec_gacEmbed]; ring

private theorem dataBlockPc_fullSymPts_entry {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 4) :
    dataBlockPc (fullSymPts pts) i j =
      match i.val, j.val with
      | 0, 0 => 4 * dataBlockPcCentred pts 0 0
      | 0, 3 => 4 * dataBlockPcCentred pts 0 1
      | 3, 0 => 4 * dataBlockPcCentred pts 1 0
      | 3, 3 => 4 * dataBlockPcCentred pts 1 1
      | 1, 1 => 4 * (∑ t, (pts t).1 ^ 2)
      | 2, 2 => 4 * (∑ t, (pts t).2 ^ 2)
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [dataBlockPc_apply, dataBlockPcCentred_apply, centredIdx_zero, centredIdx_one] <;>
    rw [gacDataMatrix_fullSymPts_entry]
  all_goals
    first
    | (rw [gacDataMatrix_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_;
       simp [gacMetricMatrix_mulVec_gacEmbed]; ring)
    | (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_;
       simp [gacMetricMatrix_mulVec_gacEmbed]; ring)
    | (refine Finset.sum_eq_zero fun t _ ↦ ?_; simp [gacMetricMatrix_mulVec_gacEmbed])

private theorem schurMatrix_fullSymPts_entry {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (i j : Fin 4) :
    let Sal := schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
    schurMatrix (dataBlockP0 (fullSymPts pts)) (dataBlockP1 (fullSymPts pts))
        (dataBlockPc (fullSymPts pts)) i j =
      match i.val, j.val with
      | 0, 0 => 4 * Sal 0 0
      | 0, 3 => 4 * Sal 0 1
      | 3, 0 => 4 * Sal 1 0
      | 3, 3 => 4 * Sal 1 1
      | 1, 1 => 4 * (∑ t, (pts t).1 ^ 2)
      | 2, 2 => 4 * (∑ t, (pts t).2 ^ 2)
      | _, _ => 0 := by
  obtain ⟨hp00, hp11⟩ := dataBlockP0_diag_pos hP0
  have hinv : (dataBlockP0 (fullSymPts pts))⁻¹ =
      !![(4 * gacDataMatrix pts 0 0)⁻¹, 0; 0, (4 * p0Al pts)⁻¹] := by
    rw [dataBlockP0_fullSymPts]; exact inv_diag_fin2 (by linarith) (by linarith)
  have hp11_ne : p0Al pts ≠ 0 := ne_of_gt hp11
  have hr1 := dataBlockP1_fullSymPts_row1 pts
  have h3 : (3 : Fin 4).val = 3 := rfl
  fin_cases i <;> fin_cases j <;>
    (simp only [schurMatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
       Fin.sum_univ_two, Fin.sum_univ_one, hinv, dataBlockP0Al_inv_apply,
       dataBlockP1AlCentred_apply, centredIdx_zero, centredIdx_one, dataBlockPc_fullSymPts_entry,
       dataBlockP1_fullSymPts_row0, hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2,
       Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Matrix.of_apply, cons_val_zero, cons_val_one]
     field_simp [hp11_ne]; ring)

/-- Exact `4 × 4` block-decoupled structure of `Pcon (fullSymPts pts)`: the corner `{0, 3}` block
is `4 • PconAlCentred pts`, the middle `{1, 2}` block is strictly diagonal with entries
`4 * ∑ x_i²` and `4 * ∑ y_i²` (so the off-diagonal entry vanishes identically), and all off-block
entries vanish. -/
theorem Pcon_fullSymPts {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) :
    let Pal0 := PconAlCentred pts
    Pcon (fullSymPts pts) =
      !![4 * Pal0 0 0, 0, 0, 4 * Pal0 0 1;
         0, 4 * (∑ i, (pts i).1 ^ 2), 0, 0;
         0, 0, 4 * (∑ i, (pts i).2 ^ 2), 0;
         4 * Pal0 1 0, 0, 0, 4 * Pal0 1 1] ∧
      Pal0 1 1 = Pal0 0 0 := by
  obtain ⟨_, hp11⟩ := dataBlockP0_diag_pos hP0
  refine ⟨?_, PconAlCentred_diag_eq ((dataBlockP0Al_posDef_iff pts).mpr hp11)⟩
  have h3 : (3 : Fin 4).val = 3 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Pcon_def, PconAlCentred_def, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
       craMetricMatrix_apply, craCentredMetricMatrix_apply, schurMatrix_fullSymPts_entry hP0,
       Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Matrix.of_apply, cons_val_zero, cons_val_one, cons_val]
     ring)

/-- Under four-fold symmetrisation, the recovered `w`-vector has zero cross-term coordinate
(`w 0 = 0`) and agrees in its second coordinate with `alignedCentredW pts ![v 0, v 3]`. -/
theorem generalW_fullSymPts {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (v : Fin 4 → ℝ) :
    generalW (fullSymPts pts) v = ![0, alignedCentredW pts ![v 0, v 3]] := by
  obtain ⟨hp00, hp11⟩ := dataBlockP0_diag_pos hP0
  have hinv : (dataBlockP0 (fullSymPts pts))⁻¹ =
      !![(4 * gacDataMatrix pts 0 0)⁻¹, 0; 0, (4 * p0Al pts)⁻¹] := by
    rw [dataBlockP0_fullSymPts]; exact inv_diag_fin2 (by linarith) (by linarith)
  have hp11_ne : p0Al pts ≠ 0 := ne_of_gt hp11
  have hr1 := dataBlockP1_fullSymPts_row1 pts
  ext i
  fin_cases i
  · simp only [generalW_def, hinv, Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_four, Fin.zero_eta, dataBlockP1_fullSymPts_row0, Matrix.of_apply,
      cons_val_zero, cons_val_one]; ring
  · simp only [generalW_def, alignedCentredW_def, hinv, Pi.neg_apply, mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_four, Fin.mk_one, dataBlockP1_fullSymPts_row0,
      hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2, Matrix.of_apply, cons_val_zero, cons_val_one]
    field_simp [hp11_ne]; ring

/-- Exact positive-eigenvalue corner eigenvector of `Pcon (fullSymPts pts)`. -/
theorem Pcon_fullSymPts_corner_eigenvector_pos {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef)
    (hPal : (reducedAlignedCentredDataMatrix pts).PosDef) :
    let Pal0 := PconAlCentred pts
    let a' := Pal0 0 0
    let r' := Pal0 0 1
    let s' := Pal0 1 0
    Pcon (fullSymPts pts) *ᵥ ![-Real.sqrt (r' / s'), 0, 0, 1] =
      (4 * (a' + Real.sqrt (r' * s'))) • ![-Real.sqrt (r' / s'), 0, 0, 1] := by
  obtain ⟨_, hSal⟩ := aligned_centred_blocks_posDef hPal
  have hPal_eq : PconAlCentred pts =
      J2 * schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts) := by
    rw [PconAlCentred_def, craCentredMetricMatrix_eq_J2]
  have heig := J2_mul_eigenvector_pos hSal
  rw [← hPal_eq] at heig
  rw [(Pcon_fullSymPts hP0).1]
  simpa using corner_eig_lift
    (M := !![∑ i, (pts i).1 ^ 2, 0; 0, ∑ i, (pts i).2 ^ 2]) (c := 4) heig

private theorem Pcon_fullSymPts_mulVec_iff {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (μ : ℝ) (v : Fin 4 → ℝ) :
    Pcon (fullSymPts pts) *ᵥ v = μ • v ↔
      PconAlCentred pts *ᵥ ![v 0, v 3] = (μ / 4) • ![v 0, v 3] ∧
        (∑ i, (pts i).1 ^ 2) * v 1 = (μ / 4) * v 1 ∧
        (∑ i, (pts i).2 ^ 2) * v 2 = (μ / 4) * v 2 := by
  rw [(Pcon_fullSymPts hP0).1]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    have h2 := congrFun h 2; have h3 := congrFun h 3
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val, Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3
    refine ⟨?_, by linarith, by linarith⟩
    ext i; fin_cases i <;>
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, cons_val_zero,
        cons_val_one, Pi.smul_apply, smul_eq_mul] <;> linarith
  · rintro ⟨hc, hx, hy⟩
    have hc0 := congrFun hc 0; have hc1 := congrFun hc 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, Pi.smul_apply,
      smul_eq_mul] at hc0 hc1
    ext i; fin_cases i <;>
      simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, cons_val_zero, cons_val_one, cons_val, Pi.smul_apply, smul_eq_mul] <;>
      linarith

/-- Sharp repaired four-fold symmetrisation theorem: when both `∑ x_i²` and `∑ y_i²` strictly
exceed the axes-aligned origin-centred optimum `lamAl0`, `4 * lamAl0` is the unique minimal
non-negative eigenvalue of `Pcon (fullSymPts pts)` and general conic fitting on `fullSymPts pts`
has the exact same global minimizers as axes-aligned origin-centred conic fitting on `pts`. -/
theorem proposition_solution_aligned_centred_symmetrisation_repaired {N : ℕ}
    {pts : Fin N → ℝ × ℝ} (hP : (reducedDataMatrix pts).PosDef)
    (hspec :
      PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0) <
        ∑ i, (pts i).1 ^ 2 ∧
      PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0) <
        ∑ i, (pts i).2 ^ 2) :
    let lamAl0 := PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0)
    IsMinNonnegEigenvalue (Pcon (fullSymPts pts)) (4 * lamAl0) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost (fullSymPts pts) Q ≤ gacCost (fullSymPts pts) Q') ↔
          IsAlignedCentredIPNSConic Q ∧
            ∀ Q' : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q' → gacInner Q' Q' = 1 →
              gacCost pts Q ≤ gacCost pts Q')) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost (fullSymPts pts) Q ≤ gacCost (fullSymPts pts) Q') ↔
          ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
            PconAlCentred pts *ᵥ v0 = lamAl0 • v0 ∧
            Q = gacAlignedCentredConic (alignedCentredW pts v0) v0)) := by
  intro lamAl0
  have hP0 := (general_blocks_posDef hP).1
  have hPal_pd := reducedAlignedCentredDataMatrix_posDef_of_reduced hP
  obtain ⟨_, hSal⟩ := aligned_centred_blocks_posDef hPal_pd
  have hP_full := reducedDataMatrix_fullSymPts_posDef hP
  have hPal_eq : PconAlCentred pts =
      J2 * schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts) := by
    rw [PconAlCentred_def, craCentredMetricMatrix_eq_J2]
  have hlam_pos : 0 < lamAl0 := by
    have h := (J2_mul_entries_of_posDef hSal).2.2.2.2.2.2.2.1; simpa [lamAl0, hPal_eq] using h
  have hmin_full : IsMinNonnegEigenvalue (Pcon (fullSymPts pts)) (4 * lamAl0) := by
    rw [isMinNonnegEigenvalue_iff]
    refine ⟨⟨![-Real.sqrt (PconAlCentred pts 0 1 / PconAlCentred pts 1 0), 0, 0, 1],
      fun h0 ↦ one_ne_zero (congrFun h0 3), Pcon_fullSymPts_corner_eigenvector_pos hP0 hPal_pd⟩,
      by linarith, fun μ v hv hμ_nn heig ↦ ?_⟩
    obtain ⟨hc, hx, hy⟩ := (Pcon_fullSymPts_mulVec_iff hP0 μ v).mp heig
    by_cases hvc : (![v 0, v 3] : Fin 2 → ℝ) ≠ 0
    · rw [hPal_eq] at hc
      have hμ4 := unique_nonneg_eigenvalue_J2_mul_posDef hSal hvc (by linarith) hc
      rw [← hPal_eq] at hμ4; linarith
    · push Not at hvc
      by_cases hv1 : v 1 ≠ 0
      · have hμ4 := mul_right_cancel₀ hv1 hx; linarith [hspec.1]
      · push Not at hv1
        have hv2 : v 2 ≠ 0 := by
          intro h2; apply hv; ext i; fin_cases i
          · exact congrFun hvc 0
          · exact hv1
          · exact h2
          · exact congrFun hvc 1
        have hμ4 := mul_right_cancel₀ hv2 hy; linarith [hspec.2]
  have hchar_full : ∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
      ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
          gacCost (fullSymPts pts) Q ≤ gacCost (fullSymPts pts) Q') ↔
        ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
          PconAlCentred pts *ᵥ v0 = lamAl0 • v0 ∧
          Q = gacAlignedCentredConic (alignedCentredW pts v0) v0) := by
    intro Q hQ hQ1
    rw [general_isGlobalMin_iff hP_full hmin_full hQ hQ1, generalW_fullSymPts hP0,
      Pcon_fullSymPts_mulVec_iff hP0 (4 * lamAl0), show 4 * lamAl0 / 4 = lamAl0 by ring]
    constructor
    · rintro ⟨hw, hc, hx, hy⟩
      have h3 : Q 3 = 0 := (mul_eq_zero.mp (show (∑ i, (pts i).1 ^ 2 - lamAl0) * Q 3 = 0 by
        simp only [cons_val_one, cons_val] at hx; linarith)).resolve_left (by linarith [hspec.1])
      have h4 : Q 4 = 0 := (mul_eq_zero.mp (show (∑ i, (pts i).2 ^ 2 - lamAl0) * Q 4 = 0 by
        simp only [cons_val] at hy; linarith)).resolve_left (by linarith [hspec.2])
      have h0 : Q 0 = 0 := by simpa using congrFun hw 0
      have h1 : Q 1 = alignedCentredW pts ![Q 2, Q 5] := by simpa using congrFun hw 1
      refine ⟨![Q 2, Q 5], by rw [← hQ1]; exact (gacInner_ipns_centred_eq_cra hQ h3 h4).symm,
        by simpa using hc, ?_⟩
      have hQal := eq_gacAlignedCentredConic_of_isAlignedCentred
        ((isAlignedCentredIPNSConic_iff Q).mpr ⟨hQ, h0, h3, h4⟩)
      simpa [h1] using hQal
    · rintro ⟨v0, _, hv0eig, hQform⟩
      have hQ01 : (![Q 0, Q 1] : Fin 2 → ℝ) = ![0, alignedCentredW pts v0] := by
        ext i; fin_cases i <;> simp [hQform, gacAlignedCentredConic_def]
      have hQ25 : (![Q 2, Q 5] : Fin 2 → ℝ) = v0 := by
        ext i; fin_cases i <;> simp [hQform, gacAlignedCentredConic_def]
      have hQ3 : Q 3 = 0 := by simp [hQform, gacAlignedCentredConic_def]
      have hQ4 : Q 4 = 0 := by simp [hQform, gacAlignedCentredConic_def]
      exact ⟨by simp [hQ01, hQ25], by simpa [hQ25] using hv0eig, by simp [hQ3], by simp [hQ4]⟩
  refine ⟨hmin_full, fun Q hQ hQ1 ↦ ?_, hchar_full⟩
  rw [hchar_full Q hQ hQ1]
  constructor
  · rintro ⟨v0, hv01, heig, hQform⟩
    have hal : IsAlignedCentredIPNSConic Q := by
      rw [hQform]; exact isAlignedCentredIPNSConic_gacAlignedCentredConic _ _
    exact ⟨hal, (alignedCentred_isGlobalMin_iff hPal_pd hal hQ1).mpr ⟨v0, hv01, heig, hQform⟩⟩
  · rintro ⟨hal, hopt⟩; exact (alignedCentred_isGlobalMin_iff hPal_pd hal hQ1).mp hopt

/-- Necessity of the spectral dominance conditions for four-fold symmetrisation: if either
`∑ x_i² < lamAl0` or `∑ y_i² < lamAl0`, then no axes-aligned origin-centred conic minimizes
the four-fold symmetrised GAC cost over all unit IPNS conics. -/
theorem proposition_solution_aligned_centred_symmetrisation_necessity {N : ℕ}
    {pts : Fin N → ℝ × ℝ} (hP : (reducedDataMatrix pts).PosDef)
    (hviol :
      (∑ i, (pts i).1 ^ 2) <
        PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0) ∨
      (∑ i, (pts i).2 ^ 2) <
        PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0)) :
    ∀ Q : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q → gacInner Q Q = 1 →
      ¬ (∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
        gacCost (fullSymPts pts) Q ≤ gacCost (fullSymPts pts) Q') := by
  intro Q hQ hQ1 hmin
  have hQ_lb := gacCost_ge_alignedCentred_lam hP hQ hQ1
  have hQ_full := gacCost_fullSymPts_of_isAlignedCentred pts hQ
  rcases hviol with hxlt | hylt
  · let Qx : Fin 8 → ℝ := ![0, 0, 0, 1, 0, 0, 0, 0]
    have hQx_ipns : IsIPNSConic Qx := (isIPNSConic_iff _).mpr ⟨rfl, rfl⟩
    have hQx_inner : gacInner Qx Qx = 1 := by rw [gacInner_eq]; simp [Qx]
    have hQx_cost : gacCost (fullSymPts pts) Qx = 4 * (∑ i, (pts i).1 ^ 2) := by
      rw [gacCost_fullSymPts_split pts Qx]
      have h0 : gacAlignedCentredConic (Qx 1) ![Qx 2, Qx 5] = 0 := by
        ext i; fin_cases i <;> simp [gacAlignedCentredConic_def, Qx]
      have hcost0 : gacCost pts 0 = 0 := by simp [gacCost_apply]
      rw [h0, hcost0]; simp [Qx]
    have hle := hmin Qx hQx_ipns hQx_inner; linarith
  · let Qy : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 0, 0, 0]
    have hQy_ipns : IsIPNSConic Qy := (isIPNSConic_iff _).mpr ⟨rfl, rfl⟩
    have hQy_inner : gacInner Qy Qy = 1 := by rw [gacInner_eq]; simp [Qy]
    have hQy_cost : gacCost (fullSymPts pts) Qy = 4 * (∑ i, (pts i).2 ^ 2) := by
      rw [gacCost_fullSymPts_split pts Qy]
      have h0 : gacAlignedCentredConic (Qy 1) ![Qy 2, Qy 5] = 0 := by
        ext i; fin_cases i <;> simp [gacAlignedCentredConic_def, Qy]
      have hcost0 : gacCost pts 0 = 0 := by simp [gacCost_apply]
      rw [h0, hcost0]; simp [Qy]
    have hle := hmin Qy hQy_ipns hQy_inner; linarith

/-! ## Section 3: Concrete Counterexamples to Unrestricted Symmetrisation -/

/-- Explicit seven-point conic-non-degenerate dataset refuting the unrestricted central and
four-fold symmetrisation claims. -/
def symCounterexamplePts : Fin 7 → ℝ × ℝ :=
  ![(1, 1), (-1, 1), (0, 6), (0, 0), (10, 0), (20, 0), (30, 0)]

/-- Definitional equation for `symCounterexamplePts`. -/
theorem symCounterexamplePts_def :
    symCounterexamplePts =
      ![(1, 1), (-1, 1), (0, 6), (0, 0), (10, 0), (20, 0), (30, 0)] := by rfl

/-- The seven points of `symCounterexamplePts` are pairwise distinct. -/
theorem symCounterexamplePts_injective : Function.Injective symCounterexamplePts := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [symCounterexamplePts_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cons_val_zero, cons_val_one, cons_val, Prod.mk.injEq] at hij ⊢
  all_goals norm_num at hij

/-- The reduced `6 × 6` data matrix of `symCounterexamplePts` is strictly positive definite. -/
theorem reducedDataMatrix_symCounterexamplePts_posDef :
    (reducedDataMatrix symCounterexamplePts).PosDef := by
  refine reducedDataMatrix_posDef_of_zero_conic symCounterexamplePts fun c hc ↦ ?_
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  have h3 := hc 3; have h4 := hc 4; have h5 := hc 5
  simp only [symCounterexamplePts_def, ← conicEval_apply, conicEval_eq, cons_val_zero,
    cons_val_one, cons_val] at h0 h1 h2 h3 h4 h5
  ext i; fin_cases i <;>
    simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

private theorem symCounterexamplePts_dataEntries :
    gacDataMatrix symCounterexamplePts 0 0 = 2 ∧ gacDataMatrix symCounterexamplePts 0 1 = 0 ∧
      gacDataMatrix symCounterexamplePts 1 0 = 0 ∧ gacDataMatrix symCounterexamplePts 0 2 = 0 ∧
      gacDataMatrix symCounterexamplePts 0 5 = 0 ∧ gacDataMatrix symCounterexamplePts 1 1 = 245324 ∧
      gacDataMatrix symCounterexamplePts 1 2 = 244676 ∧
      gacDataMatrix symCounterexamplePts 1 5 = 682 ∧
      gacDataMatrix symCounterexamplePts 2 2 = 245326 ∧
      gacDataMatrix symCounterexamplePts 2 5 = 720 ∧
      gacDataMatrix symCounterexamplePts 5 2 = 720 ∧
      gacDataMatrix symCounterexamplePts 5 5 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [gacDataMatrix_apply, Fin.sum_univ_seven]
     simp only [symCounterexamplePts_def, gacMetricMatrix_mulVec_gacEmbed, cons_val_zero,
       cons_val_one, cons_val]; norm_num)

/-- Closed-form rational entries of `PconCentred symCounterexamplePts`. -/
theorem PconCentred_symCounterexamplePts :
    PconCentred symCounterexamplePts =
      !![-2441062 / 61331, -313036 / 61331;
         -79502662 / 61331, -2441062 / 61331] := by
  obtain ⟨h00, h01, h10, h02, h05, h11, h12, h15, h22, h25, h52, h55⟩ :=
    symCounterexamplePts_dataEntries
  have hP0 : dataBlockP0 symCounterexamplePts = !![2, 0; 0, 245324] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dataBlockP0_apply, h00, h01, h10, h11]
  have hP0inv : (dataBlockP0 symCounterexamplePts)⁻¹ = !![(2 : ℝ)⁻¹, 0; 0, (245324 : ℝ)⁻¹] := by
    rw [hP0]; exact inv_diag_fin2 (by norm_num) (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [PconCentred_def, schurMatrix_def, Matrix.mul_apply, Matrix.sub_apply,
       Matrix.transpose_apply, Fin.sum_univ_two, craCentredMetricMatrix_apply, hP0inv,
       dataBlockP1Centred_apply, dataBlockPcCentred_apply, centredIdx_zero, centredIdx_one,
       Fin.val_zero, Fin.val_one, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, cons_val_zero,
       cons_val_one, h02, h05, h12, h15, h22, h25, h52, h55]
     norm_num)

/-- Closed-form rational entries of `PconAlCentred symCounterexamplePts`. -/
theorem PconAlCentred_symCounterexamplePts :
    PconAlCentred symCounterexamplePts =
      !![-2441062 / 61331, -313036 / 61331;
         -79502662 / 61331, -2441062 / 61331] := by
  obtain ⟨_, _, _, _, _, h11, h12, h15, h22, h25, h52, h55⟩ := symCounterexamplePts_dataEntries
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [PconAlCentred_def, schurMatrix_def, Matrix.mul_apply, Matrix.sub_apply,
       Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, craCentredMetricMatrix_apply,
       dataBlockP0Al_inv_apply, p0Al_apply, dataBlockP1AlCentred_apply, dataBlockPcCentred_apply,
       centredIdx_zero, centredIdx_one, Fin.val_zero, Fin.val_one, Fin.zero_eta, Fin.mk_one,
       Matrix.of_apply, cons_val_zero, cons_val_one, h11, h12, h15, h22, h25, h52, h55]
     norm_num)

private theorem symCounterexamplePts_lam_gt_38 :
    (38 : ℝ) <
      (-2441062 / 61331 : ℝ) + Real.sqrt ((-313036 / 61331 : ℝ) * (-79502662 / 61331 : ℝ)) := by
  have h1 : (38 - (-2441062 / 61331 : ℝ)) ^ 2 <
      (-313036 / 61331 : ℝ) * (-79502662 / 61331 : ℝ) := by norm_num
  have h2 := (Real.lt_sqrt (by norm_num)).mpr h1; linarith

private theorem symCounterexamplePts_sum_y_sq :
    ∑ i : Fin 7, (symCounterexamplePts i).2 ^ 2 = 38 := by
  rw [Fin.sum_univ_seven]
  simp only [symCounterexamplePts_def, cons_val_zero, cons_val_one, cons_val]; norm_num

/-- Concrete disproof of unrestricted central symmetrisation: on the seven-point
conic-non-degenerate dataset `symCounterexamplePts`, the `x`-axis
`Q_line = ![0, 0, 0, 0, 1, 0, 0, 0]` achieves strictly lower centrally symmetrised GAC cost than
every unit origin-centred IPNS conic. -/
theorem proposition_centred_symmetrisation_counterexample :
    ∃ (N : ℕ) (pts : Fin N → ℝ × ℝ),
      Function.Injective pts ∧ (reducedDataMatrix pts).PosDef ∧
      (reducedDataMatrix (centralSymPts pts)).PosDef ∧
      let Q_line : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 0, 0, 0]
      IsIPNSConic Q_line ∧ gacInner Q_line Q_line = 1 ∧
      ∀ Q0 : Fin 8 → ℝ, IsCentredIPNSConic Q0 → gacInner Q0 Q0 = 1 →
        gacCost (centralSymPts pts) Q_line < gacCost (centralSymPts pts) Q0 := by
  refine ⟨7, symCounterexamplePts, symCounterexamplePts_injective,
    reducedDataMatrix_symCounterexamplePts_posDef,
    reducedDataMatrix_centralSymPts_posDef reducedDataMatrix_symCounterexamplePts_posDef, ?_⟩
  let Q_line : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 0, 0, 0]
  have hQl_ipns : IsIPNSConic Q_line := (isIPNSConic_iff _).mpr ⟨rfl, rfl⟩
  have hQl_inner : gacInner Q_line Q_line = 1 := by rw [gacInner_eq]; simp [Q_line]
  refine ⟨hQl_ipns, hQl_inner, fun Q0 hQ0 hQ01 ↦ ?_⟩
  have hQl_cost : gacCost (centralSymPts symCounterexamplePts) Q_line = 76 := by
    rw [gacCost_centralSymPts_split symCounterexamplePts Q_line]
    have h0 : gacCentredConic ![Q_line 0, Q_line 1] ![Q_line 2, Q_line 5] = 0 := by
      ext i; fin_cases i <;> simp [gacCentredConic_def, Q_line]
    have hcost0 : gacCost symCounterexamplePts 0 = 0 := by simp [gacCost_apply]
    rw [h0, hcost0]
    simp only [Q_line, cons_val_zero, cons_val_one, cons_val, dotProduct, mulVec, Fin.sum_univ_two,
      linearMomentMatrix_one_one, symCounterexamplePts_sum_y_sq]; norm_num
  have hlb := gacCost_ge_centred_lam reducedDataMatrix_symCounterexamplePts_posDef hQ0 hQ01
  rw [PconCentred_symCounterexamplePts] at hlb
  simp only [Matrix.of_apply, cons_val_zero, cons_val_one] at hlb
  rw [hQl_cost, gacCost_centralSymPts_of_isCentred symCounterexamplePts hQ0]
  linarith [symCounterexamplePts_lam_gt_38]

/-- Concrete disproof of unrestricted four-fold symmetrisation: on the same seven-point dataset
`symCounterexamplePts`, the `x`-axis `Q_line = ![0, 0, 0, 0, 1, 0, 0, 0]` achieves strictly lower
four-fold symmetrised GAC cost than every unit axes-aligned origin-centred IPNS conic. -/
theorem proposition_aligned_centred_symmetrisation_counterexample :
    ∃ (N : ℕ) (pts : Fin N → ℝ × ℝ),
      Function.Injective pts ∧ (reducedDataMatrix pts).PosDef ∧
      (reducedDataMatrix (fullSymPts pts)).PosDef ∧
      let Q_line : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 0, 0, 0]
      IsIPNSConic Q_line ∧ gacInner Q_line Q_line = 1 ∧
      ∀ Qal0 : Fin 8 → ℝ, IsAlignedCentredIPNSConic Qal0 → gacInner Qal0 Qal0 = 1 →
        gacCost (fullSymPts pts) Q_line < gacCost (fullSymPts pts) Qal0 := by
  refine ⟨7, symCounterexamplePts, symCounterexamplePts_injective,
    reducedDataMatrix_symCounterexamplePts_posDef,
    reducedDataMatrix_fullSymPts_posDef reducedDataMatrix_symCounterexamplePts_posDef, ?_⟩
  let Q_line : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 0, 0, 0]
  have hQl_ipns : IsIPNSConic Q_line := (isIPNSConic_iff _).mpr ⟨rfl, rfl⟩
  have hQl_inner : gacInner Q_line Q_line = 1 := by rw [gacInner_eq]; simp [Q_line]
  refine ⟨hQl_ipns, hQl_inner, fun Qal0 hQal0 hQal01 ↦ ?_⟩
  have hQl_cost : gacCost (fullSymPts symCounterexamplePts) Q_line = 152 := by
    rw [gacCost_fullSymPts_split symCounterexamplePts Q_line]
    have h0 : gacAlignedCentredConic (Q_line 1) ![Q_line 2, Q_line 5] = 0 := by
      ext i; fin_cases i <;> simp [gacAlignedCentredConic_def, Q_line]
    have hcost0 : gacCost symCounterexamplePts 0 = 0 := by simp [gacCost_apply]
    rw [h0, hcost0, symCounterexamplePts_sum_y_sq]; simp [Q_line]; norm_num
  have hlb := gacCost_ge_alignedCentred_lam reducedDataMatrix_symCounterexamplePts_posDef
    hQal0 hQal01
  rw [PconAlCentred_symCounterexamplePts] at hlb
  simp only [Matrix.of_apply, cons_val_zero, cons_val_one] at hlb
  rw [hQl_cost, gacCost_fullSymPts_of_isAlignedCentred symCounterexamplePts hQal0]
  linarith [symCounterexamplePts_lam_gt_38]

/-! ## Section 4: Joint Intended-Domain Non-Vacuity Witness -/

/-- Six-point dataset simultaneously satisfying all positive-definiteness and spectral dominance
hypotheses for general, aligned, origin-centred, aligned origin-centred, and symmetrised GAC conic
fitting. -/
def nonVacuityPts : Fin 6 → ℝ × ℝ :=
  ![(2, 0), (-2, 0), (0, 1), (0, -1), (1, 1), (-1, 2)]

/-- Definitional equation for `nonVacuityPts`. -/
theorem nonVacuityPts_def :
    nonVacuityPts = ![(2, 0), (-2, 0), (0, 1), (0, -1), (1, 1), (-1, 2)] := by rfl

/-- The six points of `nonVacuityPts` are pairwise distinct. -/
theorem nonVacuityPts_injective : Function.Injective nonVacuityPts := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [nonVacuityPts_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cons_val_zero, cons_val_one, cons_val, Prod.mk.injEq] at hij ⊢
  all_goals norm_num at hij

/-- The reduced `6 × 6` data matrix of `nonVacuityPts` is strictly positive definite. -/
theorem reducedDataMatrix_nonVacuityPts_posDef :
    (reducedDataMatrix nonVacuityPts).PosDef := by
  refine reducedDataMatrix_posDef_of_zero_conic nonVacuityPts fun c hc ↦ ?_
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  have h3 := hc 3; have h4 := hc 4; have h5 := hc 5
  simp only [nonVacuityPts_def, ← conicEval_apply, conicEval_eq, cons_val_zero,
    cons_val_one, cons_val] at h0 h1 h2 h3 h4 h5
  ext i
  fin_cases i <;>
    simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith

/-- Joint intended-domain non-vacuity: `nonVacuityPts` is injective, has positive-definite
`reducedDataMatrix`, and satisfies both the central-symmetrisation and four-fold symmetrisation
strict spectral dominance inequalities. -/
theorem intended_domain_non_vacuous :
    Function.Injective nonVacuityPts ∧
      (reducedDataMatrix nonVacuityPts).PosDef ∧
      (∀ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 →
        (PconCentred nonVacuityPts 0 0 +
          Real.sqrt (PconCentred nonVacuityPts 0 1 * PconCentred nonVacuityPts 1 0)) <
          u ⬝ᵥ (linearMomentMatrix nonVacuityPts *ᵥ u)) ∧
      (PconAlCentred nonVacuityPts 0 0 +
        Real.sqrt (PconAlCentred nonVacuityPts 0 1 * PconAlCentred nonVacuityPts 1 0)) <
        ∑ i, (nonVacuityPts i).1 ^ 2 ∧
      (PconAlCentred nonVacuityPts 0 0 +
        Real.sqrt (PconAlCentred nonVacuityPts 0 1 * PconAlCentred nonVacuityPts 1 0)) <
        ∑ i, (nonVacuityPts i).2 ^ 2 := by
  have hP := reducedDataMatrix_nonVacuityPts_posDef
  let k : ℝ := Real.sqrt (2 / 5)
  have hk_sq : k ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  let v_test : Fin 2 → ℝ := ![-(5 / 4) * k, k]
  let Q_test : Fin 8 → ℝ := gacAlignedCentredConic ((3 / 4) * k) v_test
  have hQ_inner : gacInner Q_test Q_test = 1 := by
    rw [gacInner_gacAlignedCentredConic, craCentredMetricMatrix_quadForm]
    simp only [v_test, cons_val_zero, cons_val_one]; nlinarith [hk_sq]
  have hcost_test : gacCost nonVacuityPts Q_test = 17 / 4 := by
    rw [gacCost_apply, Fin.sum_univ_six]
    simp only [nonVacuityPts_def, ← conicEval_apply, conicEval_eq, Q_test,
      gacAlignedCentredConic_def, v_test, cons_val_zero, cons_val_one, cons_val]
    nlinarith [hk_sq]
  have hQ_al : IsAlignedCentredIPNSConic Q_test :=
    isAlignedCentredIPNSConic_gacAlignedCentredConic _ _
  have hQ_cen : IsCentredIPNSConic Q_test := by
    rcases (isAlignedCentredIPNSConic_iff Q_test).mp hQ_al with ⟨h1, _, h3, h4⟩
    exact (isCentredIPNSConic_iff Q_test).mpr ⟨h1, h3, h4⟩
  have hlam0_le : PconCentred nonVacuityPts 0 0 +
      Real.sqrt (PconCentred nonVacuityPts 0 1 * PconCentred nonVacuityPts 1 0) ≤ 17 / 4 := by
    linarith [gacCost_ge_centred_lam hP hQ_cen hQ_inner, hcost_test]
  have hlamAl0_le : PconAlCentred nonVacuityPts 0 0 +
      Real.sqrt (PconAlCentred nonVacuityPts 0 1 * PconAlCentred nonVacuityPts 1 0) ≤ 17 / 4 := by
    linarith [gacCost_ge_alignedCentred_lam hP hQ_al hQ_inner, hcost_test]
  have hsum_x : ∑ i : Fin 6, (nonVacuityPts i).1 ^ 2 = 10 := by
    rw [Fin.sum_univ_six]; simp only [nonVacuityPts_def, cons_val_zero, cons_val_one, cons_val]
    norm_num
  have hsum_y : ∑ i : Fin 6, (nonVacuityPts i).2 ^ 2 = 7 := by
    rw [Fin.sum_univ_six]; simp only [nonVacuityPts_def, cons_val_zero, cons_val_one, cons_val]
    norm_num
  have hsum_xy : ∑ i : Fin 6, (nonVacuityPts i).1 * (nonVacuityPts i).2 = -1 := by
    rw [Fin.sum_univ_six]; simp only [nonVacuityPts_def, cons_val_zero, cons_val_one, cons_val]
    norm_num
  refine ⟨nonVacuityPts_injective, hP, ?_, by linarith, by linarith⟩
  intro u hu
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := hu; simp only [dotProduct, Fin.sum_univ_two] at this; nlinarith
  have hM : u ⬝ᵥ (linearMomentMatrix nonVacuityPts *ᵥ u) =
      10 * u 0 ^ 2 - 2 * u 0 * u 1 + 7 * u 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, linearMomentMatrix_zero_zero,
      linearMomentMatrix_zero_one, linearMomentMatrix_one_zero, linearMomentMatrix_one_one,
      hsum_x, hsum_y, hsum_xy]
    ring
  rw [hM]; nlinarith [sq_nonneg (2 * u 0 - u 1 / 2)]

end

end

end Papers.arxiv_2103_14072
