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

public import Papers.arxiv_2103_14072.Blocks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Symmetrisation and Exact Block-Decoupled Conic Fitting in GAC

This module formalizes shared global-optimality and non-degeneracy lemmas together with the
central dataset symmetrisation operator for GAC conic fitting, proves exact block-decoupling of
the `4 × 4` operator `Pcon` and `w`-recovery map, and establishes sharp necessary and sufficient
spectral conditions under which centrally symmetrised general conic fitting recovers the
origin-centred solution, all under standard Lean axioms.

## Main Definitions

- `centralSymPts`: centrally symmetrised dataset extending `pts` by `(-x_i, -y_i)`.
- `linearMomentMatrix`: `2 × 2` linear second-moment matrix of a planar point set.

## Main Theorems

- `reducedDataMatrix_posDef_of_zero_conic`: positive-definiteness criterion for `reducedDataMatrix`.
- `gacCost_ge_centred_lam`, `gacCost_ge_alignedCentred_lam`: lower bounds on the fitting cost for
  unit origin-centred and axes-aligned origin-centred IPNS conics.
- `general_isGlobalMin_iff`, `centred_isGlobalMin_iff`, `alignedCentred_isGlobalMin_iff`:
  global-minimizer characterizations for general, origin-centred, and axes-aligned origin-centred
  fitting problems.
- `gacCost_centralSymPts_split`, `Pcon_centralSymPts`, `generalW_centralSymPts`:
  exact quadratic and block-operator decoupling under central symmetrisation.
- `proposition_solution_centred_symmetrisation_repaired`,
  `proposition_solution_centred_symmetrisation_necessity`: sharp spectral equivalence and
  necessity for central symmetrisation.
-/

namespace Papers.arxiv_2103_14072

open Matrix

public section

noncomputable section

/-! ## Section 1: Matrix, Quadratic-Form, and Global-Optimality Helpers -/

private theorem inv_smul_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit]

private theorem reducedDataMatrix_quadForm_eq_gacCost {N : ℕ} (pts : Fin N → ℝ × ℝ)
    (c : Fin 6 → ℝ) :
    c ⬝ᵥ (reducedDataMatrix pts *ᵥ c) =
      gacCost pts ![c 0, c 1, c 2, c 3, c 4, c 5, 0, 0] := by
  rw [gacCost_eq_quadForm]
  simp only [dotProduct, mulVec, Fin.sum_univ_six, Fin.sum_univ_eight, reducedDataMatrix_apply,
    cons_val_zero, cons_val_one, cons_val, Fin.isValue]
  have h0 : (⟨(0 : Fin 6).val, by omega⟩ : Fin 8) = 0 := rfl
  have h1 : (⟨(1 : Fin 6).val, by omega⟩ : Fin 8) = 1 := rfl
  have h2 : (⟨(2 : Fin 6).val, by omega⟩ : Fin 8) = 2 := rfl
  have h3 : (⟨(3 : Fin 6).val, by omega⟩ : Fin 8) = 3 := rfl
  have h4 : (⟨(4 : Fin 6).val, by omega⟩ : Fin 8) = 4 := rfl
  have h5 : (⟨(5 : Fin 6).val, by omega⟩ : Fin 8) = 5 := rfl
  simp only [h0, h1, h2, h3, h4, h5]
  ring

private theorem reducedDataMatrix_isHermitian {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (reducedDataMatrix pts).IsHermitian := by
  ext i j
  have h := congrFun (congrFun (gacDataMatrix_isSymm pts) ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  simpa [conjTranspose_apply, star_trivial, reducedDataMatrix_apply] using h

/-- The reduced `6 × 6` data matrix `reducedDataMatrix pts` is positive semidefinite. -/
theorem reducedDataMatrix_posSemidef {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (reducedDataMatrix pts).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (reducedDataMatrix_isHermitian pts)
    fun c ↦ ?_
  simp only [star_trivial]
  rw [reducedDataMatrix_quadForm_eq_gacCost, gacCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Positive definiteness of `reducedDataMatrix pts` follows if no nonzero IPNS conic vanishes
on every point of `pts`. -/
theorem reducedDataMatrix_posDef_of_zero_conic {N : ℕ} (pts : Fin N → ℝ × ℝ)
    (h : ∀ c : Fin 6 → ℝ,
      (∀ i : Fin N, gacInner (gacEmbed (pts i)) ![c 0, c 1, c 2, c 3, c 4, c 5, 0, 0] = 0) →
        c = 0) :
    (reducedDataMatrix pts).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨reducedDataMatrix_isHermitian pts, fun c hc ↦ ?_⟩
  simp only [star_trivial]
  rw [reducedDataMatrix_quadForm_eq_gacCost, gacCost_apply]
  have hnn : 0 ≤ ∑ i : Fin N,
      (gacInner (gacEmbed (pts i)) ![c 0, c 1, c 2, c 3, c 4, c 5, 0, 0]) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn fun hzero ↦ hc (h c fun i ↦ ?_)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero.symm i (Finset.mem_univ i))

private theorem PconCentred_diag_eq {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) :
    PconCentred pts 1 1 = PconCentred pts 0 0 := by
  have hPc : (dataBlockPcCentred pts).IsSymm := by
    ext i j; simpa [dataBlockPcCentred_apply] using
      congrFun (congrFun (gacDataMatrix_isSymm pts) (centredIdx i)) (centredIdx j)
  have hsym := congrFun (congrFun (schurMatrix_isSymm hP0 (dataBlockP1Centred pts) hPc) 0) 1
  rw [Matrix.transpose_apply] at hsym
  rw [PconCentred_def, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [craCentredMetricMatrix_apply, Fin.val_zero, Fin.val_one]; linarith [hsym]

private theorem fin2_unit_of_ne_zero {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1 ∧
      ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ), M *ᵥ u = lam • u →
        (r⁻¹ • u) ⬝ᵥ (M *ᵥ (r⁻¹ • u)) = lam := by
  have hpos : 0 < u ⬝ᵥ u := by
    have hnz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h; apply hu; ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hsum : u ⬝ᵥ u = u 0 ^ 2 + u 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
    rw [hsum]
    rcases hnz with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
    · nlinarith [sq_nonneg (u 0), sq_pos_of_ne_zero h1]
  let r := Real.sqrt (u ⬝ᵥ u)
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt (le_of_lt hpos)
  refine ⟨r, hr, ?_, fun M lam hM ↦ ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; field_simp [hr]; linarith
  · simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hM]
    field_simp [hr]; rw [hsq]; ring

/-- Lower bound on the fitting cost of any unit origin-centred IPNS conic in terms of the
closed-form minimal non-negative eigenvalue of `PconCentred pts`. -/
theorem gacCost_ge_centred_lam {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) {Q : Fin 8 → ℝ}
    (hQ : IsCentredIPNSConic Q) (hQ1 : gacInner Q Q = 1) :
    PconCentred pts 0 0 + Real.sqrt (PconCentred pts 0 1 * PconCentred pts 1 0) ≤
      gacCost pts Q := by
  obtain ⟨hP0, hSc⟩ := centred_blocks_posDef (reducedCentredDataMatrix_posDef_of_reduced hP)
  have hPc_eq : PconCentred pts =
      J2 * schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts) := by
    rw [PconCentred_def, craCentredMetricMatrix_eq_J2]
  have hQeq := eq_gacCentredConic_of_isCentred hQ
  have hv01 : ![Q 2, Q 5] ⬝ᵥ (J2 *ᵥ ![Q 2, Q 5]) = 1 := by
    rw [← craCentredMetricMatrix_eq_J2, ← gacInner_gacCentredConic ![Q 0, Q 1] ![Q 2, Q 5], ← hQeq]
    exact hQ1
  rw [hQeq, gacCost_centred_eq_blockQuadForm]
  have h1 := quadForm_ge_minEigenvalue_fin2 hSc hv01
  have h2 := blockQuadForm_ge_schur hP0 (dataBlockP1Centred pts) (dataBlockPcCentred pts)
    ![Q 0, Q 1] ![Q 2, Q 5]
  rw [← hPc_eq] at h1; linarith

/-- Lower bound on the fitting cost of any unit axes-aligned origin-centred IPNS conic in terms of
the closed-form minimal non-negative eigenvalue of `PconAlCentred pts`. -/
theorem gacCost_ge_alignedCentred_lam {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) {Q : Fin 8 → ℝ}
    (hQ : IsAlignedCentredIPNSConic Q) (hQ1 : gacInner Q Q = 1) :
    PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0) ≤
      gacCost pts Q := by
  obtain ⟨hP0al, hSal⟩ :=
    aligned_centred_blocks_posDef (reducedAlignedCentredDataMatrix_posDef_of_reduced hP)
  have hPal_eq : PconAlCentred pts =
      J2 * schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts) := by
    rw [PconAlCentred_def, craCentredMetricMatrix_eq_J2]
  have hQeq := eq_gacAlignedCentredConic_of_isAlignedCentred hQ
  have hv01 : ![Q 2, Q 5] ⬝ᵥ (J2 *ᵥ ![Q 2, Q 5]) = 1 := by
    rw [← craCentredMetricMatrix_eq_J2, ← gacInner_gacAlignedCentredConic (Q 1) ![Q 2, Q 5], ← hQeq]
    exact hQ1
  rw [hQeq, gacCost_aligned_centred_eq_blockQuadForm]
  have h1 := quadForm_ge_minEigenvalue_fin2 hSal hv01
  have h2 := blockQuadForm_ge_schur hP0al (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
    (fun _ ↦ Q 1) ![Q 2, Q 5]
  rw [← hPal_eq] at h1; linarith

/-- Characterization of global minimizers for general GAC conic fitting via `generalW` and the
minimal non-negative eigenvalue of `Pcon`. -/
theorem general_isGlobalMin_iff {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) {lam : ℝ}
    (hmin : IsMinNonnegEigenvalue (Pcon pts) lam)
    {Q : Fin 8 → ℝ} (hQ : IsIPNSConic Q) (hQ1 : gacInner Q Q = 1) :
    (∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 → gacCost pts Q ≤ gacCost pts Q') ↔
      ![Q 0, Q 1] = generalW pts ![Q 2, Q 3, Q 4, Q 5] ∧
        Pcon pts *ᵥ ![Q 2, Q 3, Q 4, Q 5] = lam • ![Q 2, Q 3, Q 4, Q 5] := by
  obtain ⟨hP0, hS⟩ := general_blocks_posDef hP
  have hQeq := eq_gacGeneralConic_of_isIPNSConic hQ
  have hv1 : ![Q 2, Q 3, Q 4, Q 5] ⬝ᵥ (craMetricMatrix *ᵥ ![Q 2, Q 3, Q 4, Q 5]) = 1 := by
    rw [← gacInner_gacGeneralConic ![Q 0, Q 1], ← hQeq]; exact hQ1
  have hopt :
      (∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 → gacCost pts Q ≤ gacCost pts Q') ↔
        ∀ (w' : Fin 2 → ℝ) (v' : Fin 4 → ℝ), v' ⬝ᵥ (craMetricMatrix *ᵥ v') = 1 →
          blockQuadForm (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)
            ![Q 0, Q 1] ![Q 2, Q 3, Q 4, Q 5] ≤
          blockQuadForm (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts) w' v' := by
    constructor
    · intro h w' v' hv'
      have h' := h (gacGeneralConic w' v') (isIPNSConic_gacGeneralConic w' v')
        (by rw [gacInner_gacGeneralConic]; exact hv')
      rwa [hQeq, gacCost_general_eq_blockQuadForm, gacCost_general_eq_blockQuadForm] at h'
    · intro h Q' hQ' hQ'1
      have hQ'eq := eq_gacGeneralConic_of_isIPNSConic hQ'
      rw [hQeq, hQ'eq, gacCost_general_eq_blockQuadForm, gacCost_general_eq_blockQuadForm]
      exact h ![Q' 0, Q' 1] ![Q' 2, Q' 3, Q' 4, Q' 5]
        (by rw [← gacInner_gacGeneralConic ![Q' 0, Q' 1], ← hQ'eq]; exact hQ'1)
  rw [hopt,
    blockQuadForm_isGlobalMin_iff_of_isMinNonnegEigenvalue hP0 hS craMetricMatrix_isSymm
      craMetricMatrix_mul_self craMetricMatrix_exists_pos (by rwa [← Pcon_def]) hv1,
    ← Pcon_def, ← generalW_def]

/-- Characterization of global minimizers for origin-centred GAC conic fitting via `centredW` and
the minimal non-negative eigenvalue of `PconCentred`. -/
theorem centred_isGlobalMin_iff {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedCentredDataMatrix pts).PosDef)
    {Q : Fin 8 → ℝ} (hQ : IsCentredIPNSConic Q) (hQ1 : gacInner Q Q = 1) :
    let lam0 := PconCentred pts 0 0 + Real.sqrt (PconCentred pts 0 1 * PconCentred pts 1 0)
    (∀ Q' : Fin 8 → ℝ, IsCentredIPNSConic Q' → gacInner Q' Q' = 1 →
        gacCost pts Q ≤ gacCost pts Q') ↔
      ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
        PconCentred pts *ᵥ v0 = lam0 • v0 ∧ Q = gacCentredConic (centredW pts v0) v0 := by
  intro lam0
  obtain ⟨hP0, hSc⟩ := centred_blocks_posDef hP
  have hPc_eq : PconCentred pts =
      J2 * schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts) := by
    rw [PconCentred_def, craCentredMetricMatrix_eq_J2]
  have hmin_c : IsMinNonnegEigenvalue (PconCentred pts) lam0 := by
    have h := isMinNonnegEigenvalue_J2_mul_posDef hSc; rwa [← hPc_eq] at h
  have hQeq := eq_gacCentredConic_of_isCentred hQ
  have hv01 : ![Q 2, Q 5] ⬝ᵥ (craCentredMetricMatrix *ᵥ ![Q 2, Q 5]) = 1 := by
    rw [← gacInner_gacCentredConic ![Q 0, Q 1], ← hQeq]; exact hQ1
  have hopt :
      (∀ Q' : Fin 8 → ℝ, IsCentredIPNSConic Q' → gacInner Q' Q' = 1 →
          gacCost pts Q ≤ gacCost pts Q') ↔
        ∀ (w' : Fin 2 → ℝ) (v0' : Fin 2 → ℝ), v0' ⬝ᵥ (craCentredMetricMatrix *ᵥ v0') = 1 →
          blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
            ![Q 0, Q 1] ![Q 2, Q 5] ≤
          blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
            w' v0' := by
    constructor
    · intro h w' v0' hv0'
      have h' := h (gacCentredConic w' v0') (isCentredIPNSConic_gacCentredConic w' v0')
        (by rw [gacInner_gacCentredConic]; exact hv0')
      rwa [hQeq, gacCost_centred_eq_blockQuadForm, gacCost_centred_eq_blockQuadForm] at h'
    · intro h Q' hQ' hQ'1
      have hQ'eq := eq_gacCentredConic_of_isCentred hQ'
      rw [hQeq, hQ'eq, gacCost_centred_eq_blockQuadForm, gacCost_centred_eq_blockQuadForm]
      exact h ![Q' 0, Q' 1] ![Q' 2, Q' 5]
        (by rw [← gacInner_gacCentredConic ![Q' 0, Q' 1], ← hQ'eq]; exact hQ'1)
  rw [hopt,
    blockQuadForm_isGlobalMin_iff_of_isMinNonnegEigenvalue hP0 hSc craCentredMetricMatrix_isSymm
      craCentredMetricMatrix_mul_self craCentredMetricMatrix_exists_pos
      (by rwa [← PconCentred_def]) hv01,
    ← PconCentred_def, ← centredW_def]
  constructor
  · rintro ⟨hw, heig⟩; exact ⟨![Q 2, Q 5], hv01, heig, hQeq.trans (by rw [hw])⟩
  · rintro ⟨v0', _, heig, hQform⟩
    have hv : (![Q 2, Q 5] : Fin 2 → ℝ) = v0' := by
      ext i; fin_cases i <;> simp [hQform, gacCentredConic_def]
    have hw : (![Q 0, Q 1] : Fin 2 → ℝ) = centredW pts v0' := by
      ext i; fin_cases i <;> simp [hQform, gacCentredConic_def]
    rw [hv]; exact ⟨hw, heig⟩

/-- Characterization of global minimizers for axes-aligned origin-centred GAC conic fitting via
`alignedCentredW` and the minimal non-negative eigenvalue of `PconAlCentred`. -/
theorem alignedCentred_isGlobalMin_iff {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedAlignedCentredDataMatrix pts).PosDef)
    {Q : Fin 8 → ℝ} (hQ : IsAlignedCentredIPNSConic Q) (hQ1 : gacInner Q Q = 1) :
    let lamAl0 := PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0)
    (∀ Q' : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q' → gacInner Q' Q' = 1 →
        gacCost pts Q ≤ gacCost pts Q') ↔
      ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
        PconAlCentred pts *ᵥ v0 = lamAl0 • v0 ∧
        Q = gacAlignedCentredConic (alignedCentredW pts v0) v0 := by
  intro lamAl0
  obtain ⟨hP0al, hSal⟩ := aligned_centred_blocks_posDef hP
  have hPal_eq : PconAlCentred pts =
      J2 * schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts) := by
    rw [PconAlCentred_def, craCentredMetricMatrix_eq_J2]
  have hmin_al : IsMinNonnegEigenvalue (PconAlCentred pts) lamAl0 := by
    have h := isMinNonnegEigenvalue_J2_mul_posDef hSal; rwa [← hPal_eq] at h
  have hQeq := eq_gacAlignedCentredConic_of_isAlignedCentred hQ
  have hv01 : ![Q 2, Q 5] ⬝ᵥ (craCentredMetricMatrix *ᵥ ![Q 2, Q 5]) = 1 := by
    rw [← gacInner_gacAlignedCentredConic (Q 1), ← hQeq]; exact hQ1
  have hopt :
      (∀ Q' : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q' → gacInner Q' Q' = 1 →
          gacCost pts Q ≤ gacCost pts Q') ↔
        ∀ (w' : Fin 1 → ℝ) (v0' : Fin 2 → ℝ), v0' ⬝ᵥ (craCentredMetricMatrix *ᵥ v0') = 1 →
          blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
            (fun _ ↦ Q 1) ![Q 2, Q 5] ≤
          blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
            w' v0' := by
    constructor
    · intro h w' v0' hv0'
      have h' := h (gacAlignedCentredConic (w' 0) v0')
        (isAlignedCentredIPNSConic_gacAlignedCentredConic (w' 0) v0')
        (by rw [gacInner_gacAlignedCentredConic]; exact hv0')
      have hw'eq : (fun _ : Fin 1 ↦ w' 0) = w' := by ext i; fin_cases i; rfl
      rwa [hQeq, gacCost_aligned_centred_eq_blockQuadForm,
        gacCost_aligned_centred_eq_blockQuadForm, hw'eq] at h'
    · intro h Q' hQ' hQ'1
      have hQ'eq := eq_gacAlignedCentredConic_of_isAlignedCentred hQ'
      rw [hQeq, hQ'eq, gacCost_aligned_centred_eq_blockQuadForm,
        gacCost_aligned_centred_eq_blockQuadForm]
      exact h (fun _ ↦ Q' 1) ![Q' 2, Q' 5]
        (by rw [← gacInner_gacAlignedCentredConic (Q' 1), ← hQ'eq]; exact hQ'1)
  rw [hopt,
    blockQuadForm_isGlobalMin_iff_of_isMinNonnegEigenvalue hP0al hSal
      craCentredMetricMatrix_isSymm craCentredMetricMatrix_mul_self
      craCentredMetricMatrix_exists_pos (by rwa [← PconAlCentred_def]) hv01,
    ← PconAlCentred_def, ← alignedCentredW_eq_neg_inv_mulVec]
  constructor
  · rintro ⟨hw, heig⟩
    exact ⟨![Q 2, Q 5], hv01, heig, hQeq.trans (by rw [congrFun hw 0])⟩
  · rintro ⟨v0', _, heig, hQform⟩
    have hv : (![Q 2, Q 5] : Fin 2 → ℝ) = v0' := by
      ext i; fin_cases i <;> simp [hQform, gacAlignedCentredConic_def]
    have hw : Q 1 = alignedCentredW pts v0' := by simp [hQform, gacAlignedCentredConic_def]
    rw [hv]; exact ⟨by ext i; exact hw, heig⟩

/-! ## Section 2: Central Symmetrisation and Exact Block-Decoupled Operators -/

/-- Centrally symmetrised dataset obtained by extending `pts` with its reflections
`(-x_i, -y_i)` through the origin. -/
def centralSymPts {N : ℕ} (pts : Fin N → ℝ × ℝ) : Fin (N + N) → ℝ × ℝ :=
  Fin.addCases pts (fun i ↦ (-(pts i).1, -(pts i).2))

/-- Definitional equation for `centralSymPts`. -/
theorem centralSymPts_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    centralSymPts pts = Fin.addCases pts (fun i ↦ (-(pts i).1, -(pts i).2)) := by rfl

/-- Evaluation of `centralSymPts` on the original points. -/
@[simp]
theorem centralSymPts_castAdd {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin N) :
    centralSymPts pts (Fin.castAdd N i) = pts i :=
  Fin.addCases_left i

/-- Evaluation of `centralSymPts` on the centrally reflected points (`Fin.natAdd`). -/
theorem centralSymPts_natAdd {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin N) :
    centralSymPts pts (Fin.natAdd N i) = (-(pts i).1, -(pts i).2) :=
  Fin.addCases_right i

/-- Evaluation of `centralSymPts` on the centrally reflected points (`Fin.addNat`). -/
@[simp]
theorem centralSymPts_addNat {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin N) :
    centralSymPts pts (i.addNat N) = (-(pts i).1, -(pts i).2) := by
  rw [← Fin.natAdd_eq_addNat]
  exact centralSymPts_natAdd pts i

/-- The `2 × 2` linear second-moment matrix of a planar point set. -/
def linearMomentMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![∑ i, (pts i).1 ^ 2, ∑ i, (pts i).1 * (pts i).2;
     ∑ i, (pts i).1 * (pts i).2, ∑ i, (pts i).2 ^ 2]

/-- Definitional equation for `linearMomentMatrix`. -/
theorem linearMomentMatrix_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    linearMomentMatrix pts =
      !![∑ i, (pts i).1 ^ 2, ∑ i, (pts i).1 * (pts i).2;
         ∑ i, (pts i).1 * (pts i).2, ∑ i, (pts i).2 ^ 2] := by rfl

/-- Top-left entry of `linearMomentMatrix`. -/
@[simp] theorem linearMomentMatrix_zero_zero {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    linearMomentMatrix pts 0 0 = ∑ i, (pts i).1 ^ 2 := by rfl

/-- Top-right entry of `linearMomentMatrix`. -/
@[simp] theorem linearMomentMatrix_zero_one {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    linearMomentMatrix pts 0 1 = ∑ i, (pts i).1 * (pts i).2 := by rfl

/-- Bottom-left entry of `linearMomentMatrix`. -/
@[simp] theorem linearMomentMatrix_one_zero {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    linearMomentMatrix pts 1 0 = ∑ i, (pts i).1 * (pts i).2 := by rfl

/-- Bottom-right entry of `linearMomentMatrix`. -/
@[simp] theorem linearMomentMatrix_one_one {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    linearMomentMatrix pts 1 1 = ∑ i, (pts i).2 ^ 2 := by rfl

/-- `linearMomentMatrix` is symmetric. -/
theorem linearMomentMatrix_isSymm {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (linearMomentMatrix pts).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Quadratic form of `linearMomentMatrix`. -/
theorem linearMomentMatrix_quadForm {N : ℕ} (pts : Fin N → ℝ × ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (linearMomentMatrix pts *ᵥ u) =
      ∑ i : Fin N, (u 0 * (pts i).1 + u 1 * (pts i).2) ^ 2 := by
  calc u ⬝ᵥ (linearMomentMatrix pts *ᵥ u)
      = u 0 ^ 2 * (∑ i, (pts i).1 ^ 2) + 2 * (u 0 * u 1) * (∑ i, (pts i).1 * (pts i).2) +
          u 1 ^ 2 * (∑ i, (pts i).2 ^ 2) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, linearMomentMatrix_zero_zero,
          linearMomentMatrix_zero_one, linearMomentMatrix_one_zero, linearMomentMatrix_one_one]
        ring
    _ = ∑ i : Fin N, (u 0 * (pts i).1 + u 1 * (pts i).2) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Fitting cost on `centralSymPts pts` decomposes as the sum over original and reflected
points. -/
theorem gacCost_centralSymPts {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) :
    gacCost (centralSymPts pts) Q =
      gacCost pts Q + gacCost (fun i ↦ (-(pts i).1, -(pts i).2)) Q := by
  simp only [gacCost_apply, Fin.sum_univ_add, centralSymPts_castAdd, centralSymPts_natAdd]

/-- For an origin-centred IPNS conic, central symmetrisation exactly doubles the fitting cost. -/
theorem gacCost_centralSymPts_of_isCentred {N : ℕ} (pts : Fin N → ℝ × ℝ) {Q : Fin 8 → ℝ}
    (hQ : IsCentredIPNSConic Q) :
    gacCost (centralSymPts pts) Q = 2 * gacCost pts Q := by
  rcases (isCentredIPNSConic_iff Q).mp hQ with ⟨_, h3, h4⟩
  rw [gacCost_centralSymPts, gacCost_apply, gacCost_apply]
  have heq : ∀ i : Fin N,
      gacInner (gacEmbed (-(pts i).1, -(pts i).2)) Q = gacInner (gacEmbed (pts i)) Q := fun i ↦ by
    have h1 := conicEval_eq Q (-(pts i).1) (-(pts i).2)
    have h2 := conicEval_eq Q (pts i).1 (pts i).2
    simp only [conicEval_apply, Prod.mk.eta, h3, h4] at h1 h2; linarith
  have hsum : ∑ i : Fin N, (gacInner (gacEmbed (-(pts i).1, -(pts i).2)) Q) ^ 2 =
      ∑ i : Fin N, (gacInner (gacEmbed (pts i)) Q) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [heq i]
  rw [hsum]; ring

/-- Exact quadratic splitting of the centrally symmetrised fitting cost into its origin-centred
part and its linear-moment part. -/
theorem gacCost_centralSymPts_split {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) :
    gacCost (centralSymPts pts) Q =
      2 * gacCost pts (gacCentredConic ![Q 0, Q 1] ![Q 2, Q 5]) +
        2 * (![Q 3, Q 4] ⬝ᵥ (linearMomentMatrix pts *ᵥ ![Q 3, Q 4])) := by
  rw [gacCost_centralSymPts, gacCost_apply, gacCost_apply, gacCost_apply,
    linearMomentMatrix_quadForm, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := conicEval_eq Q (pts i).1 (pts i).2
  have h2 := conicEval_eq Q (-(pts i).1) (-(pts i).2)
  have h3 := conicEval_eq (gacCentredConic ![Q 0, Q 1] ![Q 2, Q 5]) (pts i).1 (pts i).2
  simp only [conicEval_apply, Prod.mk.eta] at h1 h2 h3
  rw [h1, h2, h3]; simp only [gacCentredConic_def, cons_val_zero, cons_val_one, cons_val]; ring

/-- Additive decomposition of `gacDataMatrix` under central symmetrisation. -/
theorem gacDataMatrix_centralSymPts {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    gacDataMatrix (centralSymPts pts) =
      gacDataMatrix pts + gacDataMatrix (fun i ↦ (-(pts i).1, -(pts i).2)) := by
  simp only [gacDataMatrix_def, Fin.sum_univ_add, centralSymPts_castAdd, centralSymPts_natAdd]

private theorem posDef_add_posSemidef_local {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  have h1 := hA.dotProduct_mulVec_pos hx; have h2 := hB.dotProduct_mulVec_nonneg x
  rw [add_mulVec, dotProduct_add]; linarith

/-- Central symmetrisation preserves positive definiteness of `reducedDataMatrix`. -/
theorem reducedDataMatrix_centralSymPts_posDef {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    (reducedDataMatrix (centralSymPts pts)).PosDef := by
  have heq : reducedDataMatrix (centralSymPts pts) =
      reducedDataMatrix pts + reducedDataMatrix (fun i ↦ (-(pts i).1, -(pts i).2)) := by
    ext i j; simp [reducedDataMatrix_apply, gacDataMatrix_centralSymPts]
  rw [heq]; exact posDef_add_posSemidef_local hP (reducedDataMatrix_posSemidef _)

private theorem gacDataMatrix_centralSymPts_entry {N : ℕ} (pts : Fin N → ℝ × ℝ) (j k : Fin 8) :
    gacDataMatrix (centralSymPts pts) j k =
      ∑ i : Fin N,
        ((gacMetricMatrix *ᵥ gacEmbed (pts i)) j * (gacMetricMatrix *ᵥ gacEmbed (pts i)) k +
          (gacMetricMatrix *ᵥ gacEmbed (-(pts i).1, -(pts i).2)) j *
            (gacMetricMatrix *ᵥ gacEmbed (-(pts i).1, -(pts i).2)) k) := by
  rw [gacDataMatrix_centralSymPts, Matrix.add_apply, gacDataMatrix_apply, gacDataMatrix_apply,
    ← Finset.sum_add_distrib]

private theorem dataBlockP0_centralSymPts {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    dataBlockP0 (centralSymPts pts) = (2 : ℝ) • dataBlockP0 pts := by
  ext i j
  simp only [dataBlockP0_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gacDataMatrix_centralSymPts_entry, gacDataMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [gacMetricMatrix_mulVec_gacEmbed] <;> ring

private theorem dataBlockP1_centralSymPts_col {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin 2) :
    dataBlockP1 (centralSymPts pts) i 0 = 2 * dataBlockP1Centred pts i 0 ∧
      dataBlockP1 (centralSymPts pts) i 1 = 0 ∧
      dataBlockP1 (centralSymPts pts) i 2 = 0 ∧
      dataBlockP1 (centralSymPts pts) i 3 = 2 * dataBlockP1Centred pts i 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dataBlockP1_apply, dataBlockP1Centred_apply, centredIdx_zero]
    rw [gacDataMatrix_centralSymPts_entry, gacDataMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    fin_cases i <;> simp [gacMetricMatrix_mulVec_gacEmbed] <;> ring
  · simp only [dataBlockP1_apply]; rw [gacDataMatrix_centralSymPts_entry]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    fin_cases i <;> simp [gacMetricMatrix_mulVec_gacEmbed]
  · simp only [dataBlockP1_apply]; rw [gacDataMatrix_centralSymPts_entry]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    fin_cases i <;> simp [gacMetricMatrix_mulVec_gacEmbed]
  · simp only [dataBlockP1_apply, dataBlockP1Centred_apply, centredIdx_one]
    rw [gacDataMatrix_centralSymPts_entry, gacDataMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    fin_cases i <;> simp [gacMetricMatrix_mulVec_gacEmbed] <;> ring

private theorem dataBlockPc_centralSymPts_entry {N : ℕ} (pts : Fin N → ℝ × ℝ) (i j : Fin 4) :
    dataBlockPc (centralSymPts pts) i j =
      match i.val, j.val with
      | 0, 0 => 2 * dataBlockPcCentred pts 0 0
      | 0, 3 => 2 * dataBlockPcCentred pts 0 1
      | 3, 0 => 2 * dataBlockPcCentred pts 1 0
      | 3, 3 => 2 * dataBlockPcCentred pts 1 1
      | 1, 1 => 2 * linearMomentMatrix pts 0 0
      | 1, 2 => 2 * linearMomentMatrix pts 0 1
      | 2, 1 => 2 * linearMomentMatrix pts 1 0
      | 2, 2 => 2 * linearMomentMatrix pts 1 1
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [dataBlockPc_apply, dataBlockPcCentred_apply, centredIdx_zero, centredIdx_one,
      linearMomentMatrix_zero_zero, linearMomentMatrix_zero_one, linearMomentMatrix_one_zero,
      linearMomentMatrix_one_one] <;>
    rw [gacDataMatrix_centralSymPts_entry]
  all_goals
    first
    | (rw [gacDataMatrix_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_;
       simp [gacMetricMatrix_mulVec_gacEmbed]; ring)
    | (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_;
       simp [gacMetricMatrix_mulVec_gacEmbed]; ring)
    | (refine Finset.sum_eq_zero fun t _ ↦ ?_; simp [gacMetricMatrix_mulVec_gacEmbed])

private theorem schurMatrix_centralSymPts_entry {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (i j : Fin 4) :
    let Sc := schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
    let M := linearMomentMatrix pts
    schurMatrix (dataBlockP0 (centralSymPts pts)) (dataBlockP1 (centralSymPts pts))
        (dataBlockPc (centralSymPts pts)) i j =
      match i.val, j.val with
      | 0, 0 => 2 * Sc 0 0
      | 0, 3 => 2 * Sc 0 1
      | 3, 0 => 2 * Sc 1 0
      | 3, 3 => 2 * Sc 1 1
      | 1, 1 => 2 * M 0 0
      | 1, 2 => 2 * M 0 1
      | 2, 1 => 2 * M 1 0
      | 2, 2 => 2 * M 1 1
      | _, _ => 0 := by
  have hinv : (dataBlockP0 (centralSymPts pts))⁻¹ = (2 : ℝ)⁻¹ • (dataBlockP0 pts)⁻¹ := by
    rw [dataBlockP0_centralSymPts]; exact inv_smul_of_posDef hP0 (by norm_num)
  have hcol0 := dataBlockP1_centralSymPts_col pts 0
  have hcol1 := dataBlockP1_centralSymPts_col pts 1
  have h3 : (3 : Fin 4).val = 3 := rfl
  fin_cases i <;> fin_cases j <;>
    (simp only [schurMatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
       Fin.sum_univ_two, hinv, Matrix.smul_apply, smul_eq_mul, dataBlockPc_centralSymPts_entry,
       Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       hcol0.1, hcol0.2.1, hcol0.2.2.1, hcol0.2.2.2,
       hcol1.1, hcol1.2.1, hcol1.2.2.1, hcol1.2.2.2]
     ring)

/-- Exact `4 × 4` block-decoupled structure of `Pcon (centralSymPts pts)` into the doubled
origin-centred operator `2 • PconCentred pts` on coordinates `{0, 3}` and `2 • linearMomentMatrix`
on coordinates `{1, 2}`. -/
theorem Pcon_centralSymPts {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) :
    let Pc0 := PconCentred pts
    let M := linearMomentMatrix pts
    Pcon (centralSymPts pts) =
      !![2 * Pc0 0 0, 0, 0, 2 * Pc0 0 1;
         0, 2 * M 0 0, 2 * M 0 1, 0;
         0, 2 * M 1 0, 2 * M 1 1, 0;
         2 * Pc0 1 0, 0, 0, 2 * Pc0 1 1] ∧
      Pc0 1 1 = Pc0 0 0 := by
  refine ⟨?_, PconCentred_diag_eq hP0⟩
  have h3 : (3 : Fin 4).val = 3 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Pcon_def, PconCentred_def, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
       craMetricMatrix_apply, craCentredMetricMatrix_apply, schurMatrix_centralSymPts_entry hP0,
       Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Matrix.of_apply, cons_val_zero, cons_val_one, cons_val]
     ring)

/-- Under central symmetrisation, the recovered `w`-vector depends only on the corner coordinates
`(v 0, v 3)` and agrees identically with `centredW pts ![v 0, v 3]`. -/
theorem generalW_centralSymPts {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (v : Fin 4 → ℝ) :
    generalW (centralSymPts pts) v = centredW pts ![v 0, v 3] := by
  have hinv : (dataBlockP0 (centralSymPts pts))⁻¹ = (2 : ℝ)⁻¹ • (dataBlockP0 pts)⁻¹ := by
    rw [dataBlockP0_centralSymPts]; exact inv_smul_of_posDef hP0 (by norm_num)
  have hP1v : dataBlockP1 (centralSymPts pts) *ᵥ v =
      (2 : ℝ) • (dataBlockP1Centred pts *ᵥ ![v 0, v 3]) := by
    ext i; have hcol := dataBlockP1_centralSymPts_col pts i
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, hcol.1, hcol.2.1, hcol.2.2.1, hcol.2.2.2, cons_val_zero, cons_val_one]; ring
  rw [generalW_def, centredW_def, hinv, hP1v]
  ext i
  simp only [Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]; ring

/-- For a corner vector `![v0 0, 0, 0, v0 1]`, `generalW (centralSymPts pts)` equals
`centredW pts v0`. -/
theorem generalW_centralSymPts_centred {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (v0 : Fin 2 → ℝ) :
    generalW (centralSymPts pts) ![v0 0, 0, 0, v0 1] = centredW pts v0 := by
  rw [generalW_centralSymPts hP0]
  have hv : (![v0 0, v0 1] : Fin 2 → ℝ) = v0 := by ext i; fin_cases i <;> rfl
  simp [hv]

/-- For a purely linear vector `![0, u 0, u 1, 0]`, `generalW (centralSymPts pts)` vanishes. -/
theorem generalW_centralSymPts_linear {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (u : Fin 2 → ℝ) :
    generalW (centralSymPts pts) ![0, u 0, u 1, 0] = 0 := by
  rw [generalW_centralSymPts hP0]
  have h0 : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  simp [centredW_def, h0]

private theorem corner_eig_lift_local {A : Matrix (Fin 2) (Fin 2) ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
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

/-- Exact positive-eigenvalue corner eigenvector of `Pcon (centralSymPts pts)`: since `r, s < 0`,
its first entry carries a minus sign `-√(r / s)`. -/
theorem Pcon_centralSymPts_corner_eigenvector_pos {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedCentredDataMatrix pts).PosDef) :
    let Pc0 := PconCentred pts
    let a := Pc0 0 0
    let r := Pc0 0 1
    let s := Pc0 1 0
    Pcon (centralSymPts pts) *ᵥ ![-Real.sqrt (r / s), 0, 0, 1] =
      (2 * (a + Real.sqrt (r * s))) • ![-Real.sqrt (r / s), 0, 0, 1] := by
  obtain ⟨hP0, hSc⟩ := centred_blocks_posDef hP
  have hPc_eq : PconCentred pts =
      J2 * schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts) := by
    rw [PconCentred_def, craCentredMetricMatrix_eq_J2]
  have heig := J2_mul_eigenvector_pos hSc
  rw [← hPc_eq] at heig
  rw [(Pcon_centralSymPts hP0).1]
  exact corner_eig_lift_local (M := linearMomentMatrix pts) (c := 2) heig

/-- Exact negative-eigenvalue corner eigenvector of `Pcon (centralSymPts pts)`: since `r, s < 0`,
its first entry carries a plus sign `+√(r / s)`. -/
theorem Pcon_centralSymPts_corner_eigenvector_neg {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedCentredDataMatrix pts).PosDef) :
    let Pc0 := PconCentred pts
    let a := Pc0 0 0
    let r := Pc0 0 1
    let s := Pc0 1 0
    Pcon (centralSymPts pts) *ᵥ ![Real.sqrt (r / s), 0, 0, 1] =
      (2 * (a - Real.sqrt (r * s))) • ![Real.sqrt (r / s), 0, 0, 1] := by
  obtain ⟨hP0, hSc⟩ := centred_blocks_posDef hP
  have hPc_eq : PconCentred pts =
      J2 * schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts) := by
    rw [PconCentred_def, craCentredMetricMatrix_eq_J2]
  have heig := J2_mul_eigenvector_neg hSc
  rw [← hPc_eq] at heig
  rw [(Pcon_centralSymPts hP0).1]
  exact corner_eig_lift_local (M := linearMomentMatrix pts) (c := 2) heig

private theorem Pcon_centralSymPts_mulVec_iff {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (μ : ℝ) (v : Fin 4 → ℝ) :
    Pcon (centralSymPts pts) *ᵥ v = μ • v ↔
      PconCentred pts *ᵥ ![v 0, v 3] = (μ / 2) • ![v 0, v 3] ∧
        linearMomentMatrix pts *ᵥ ![v 1, v 2] = (μ / 2) • ![v 1, v 2] := by
  rw [(Pcon_centralSymPts hP0).1]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    have h2 := congrFun h 2; have h3 := congrFun h 3
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val, Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3
    constructor
    · ext i; fin_cases i <;>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, cons_val_zero,
          cons_val_one, Pi.smul_apply, smul_eq_mul] <;> linarith
    · ext i; fin_cases i <;>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, cons_val_zero,
          cons_val_one, Pi.smul_apply, smul_eq_mul] <;> linarith
  · rintro ⟨hc, hl⟩
    have hc0 := congrFun hc 0; have hc1 := congrFun hc 1
    have hl0 := congrFun hl 0; have hl1 := congrFun hl 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, Pi.smul_apply,
      smul_eq_mul] at hc0 hc1 hl0 hl1
    ext i; fin_cases i <;>
      simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, cons_val_zero, cons_val_one, cons_val, Pi.smul_apply, smul_eq_mul] <;>
      linarith

/-- Sharp repaired central-symmetrisation theorem: when the minimal eigenvalue of the linear
second-moment matrix strictly exceeds the centred optimum `lam0`, `2 * lam0` is the unique minimal
non-negative eigenvalue of `Pcon (centralSymPts pts)` and general conic fitting on
`centralSymPts pts` has the exact same global minimizers as origin-centred conic fitting on
`pts`. -/
theorem proposition_solution_centred_symmetrisation_repaired {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef)
    (hspec : ∀ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 →
      PconCentred pts 0 0 + Real.sqrt (PconCentred pts 0 1 * PconCentred pts 1 0) <
        u ⬝ᵥ (linearMomentMatrix pts *ᵥ u)) :
    let lam0 := PconCentred pts 0 0 + Real.sqrt (PconCentred pts 0 1 * PconCentred pts 1 0)
    IsMinNonnegEigenvalue (Pcon (centralSymPts pts)) (2 * lam0) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost (centralSymPts pts) Q ≤ gacCost (centralSymPts pts) Q') ↔
          IsCentredIPNSConic Q ∧
            ∀ Q' : Fin 8 → ℝ, IsCentredIPNSConic Q' → gacInner Q' Q' = 1 →
              gacCost pts Q ≤ gacCost pts Q')) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost (centralSymPts pts) Q ≤ gacCost (centralSymPts pts) Q') ↔
          ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
            PconCentred pts *ᵥ v0 = lam0 • v0 ∧ Q = gacCentredConic (centredW pts v0) v0)) := by
  intro lam0
  have hPc_pd := reducedCentredDataMatrix_posDef_of_reduced hP
  obtain ⟨hP0, hSc⟩ := centred_blocks_posDef hPc_pd
  have hP_sym := reducedDataMatrix_centralSymPts_posDef hP
  have hPc_eq : PconCentred pts =
      J2 * schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts) := by
    rw [PconCentred_def, craCentredMetricMatrix_eq_J2]
  have hlam0_pos : 0 < lam0 := by
    have h := (J2_mul_entries_of_posDef hSc).2.2.2.2.2.2.2.1; simpa [lam0, hPc_eq] using h
  have hmin_sym : IsMinNonnegEigenvalue (Pcon (centralSymPts pts)) (2 * lam0) := by
    rw [isMinNonnegEigenvalue_iff]
    refine ⟨⟨![-Real.sqrt (PconCentred pts 0 1 / PconCentred pts 1 0), 0, 0, 1],
      fun h0 ↦ one_ne_zero (congrFun h0 3), Pcon_centralSymPts_corner_eigenvector_pos hPc_pd⟩,
      by linarith, fun μ v hv hμ_nn heig ↦ ?_⟩
    obtain ⟨hc, hl⟩ := (Pcon_centralSymPts_mulVec_iff hP0 μ v).mp heig
    by_cases hvc : (![v 0, v 3] : Fin 2 → ℝ) ≠ 0
    · rw [hPc_eq] at hc
      have hμ2 := unique_nonneg_eigenvalue_J2_mul_posDef hSc hvc (by linarith) hc
      rw [← hPc_eq] at hμ2; linarith
    · push Not at hvc
      have hvl : (![v 1, v 2] : Fin 2 → ℝ) ≠ 0 := by
        intro h0; apply hv; ext i; fin_cases i
        · exact congrFun hvc 0
        · exact congrFun h0 0
        · exact congrFun h0 1
        · exact congrFun hvc 1
      obtain ⟨r, _, hnorm, hray⟩ := fin2_unit_of_ne_zero hvl
      have hlt := hspec (r⁻¹ • ![v 1, v 2]) hnorm
      rw [hray (linearMomentMatrix pts) (μ / 2) hl] at hlt; linarith
  have hchar_sym : ∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
      ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
          gacCost (centralSymPts pts) Q ≤ gacCost (centralSymPts pts) Q') ↔
        ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
          PconCentred pts *ᵥ v0 = lam0 • v0 ∧ Q = gacCentredConic (centredW pts v0) v0) := by
    intro Q hQ hQ1
    rw [general_isGlobalMin_iff hP_sym hmin_sym hQ hQ1, generalW_centralSymPts hP0,
      Pcon_centralSymPts_mulVec_iff hP0 (2 * lam0), show 2 * lam0 / 2 = lam0 by ring]
    constructor
    · rintro ⟨hw, hc, hl⟩
      have hu0 : (![Q 3, Q 4] : Fin 2 → ℝ) = 0 := by
        by_contra hne
        obtain ⟨r, _, hnorm, hray⟩ := fin2_unit_of_ne_zero hne
        have hlt := hspec (r⁻¹ • ![Q 3, Q 4]) hnorm
        rw [hray (linearMomentMatrix pts) lam0 (by simpa using hl)] at hlt; linarith
      have h3 : Q 3 = 0 := congrFun hu0 0
      have h4 : Q 4 = 0 := congrFun hu0 1
      refine ⟨![Q 2, Q 5], by rw [← hQ1]; exact (gacInner_ipns_centred_eq_cra hQ h3 h4).symm,
        by simpa using hc, ?_⟩
      have hQcen := eq_gacCentredConic_of_isCentred ((isCentredIPNSConic_iff Q).mpr ⟨hQ, h3, h4⟩)
      have hw' : (![Q 0, Q 1] : Fin 2 → ℝ) = centredW pts ![Q 2, Q 5] := by simpa using hw
      exact hQcen.trans (by rw [hw'])
    · rintro ⟨v0, _, hv0eig, hQform⟩
      have hQ01 : (![Q 0, Q 1] : Fin 2 → ℝ) = centredW pts v0 := by
        ext i; fin_cases i <;> simp [hQform, gacCentredConic_def]
      have hQ25 : (![Q 2, Q 5] : Fin 2 → ℝ) = v0 := by
        ext i; fin_cases i <;> simp [hQform, gacCentredConic_def]
      have hQ34 : (![Q 3, Q 4] : Fin 2 → ℝ) = 0 := by
        ext i; fin_cases i <;> simp [hQform, gacCentredConic_def]
      exact ⟨by simp [hQ01, hQ25], by simpa [hQ25] using hv0eig, by simp [hQ34]⟩
  refine ⟨hmin_sym, fun Q hQ hQ1 ↦ ?_, hchar_sym⟩
  rw [hchar_sym Q hQ hQ1]
  constructor
  · rintro ⟨v0, hv01, heig, hQform⟩
    have hcen : IsCentredIPNSConic Q := by rw [hQform]; exact isCentredIPNSConic_gacCentredConic _ _
    exact ⟨hcen, (centred_isGlobalMin_iff hPc_pd hcen hQ1).mpr ⟨v0, hv01, heig, hQform⟩⟩
  · rintro ⟨hcen, hopt⟩; exact (centred_isGlobalMin_iff hPc_pd hcen hQ1).mp hopt

/-- Necessity of the spectral dominance condition for central symmetrisation: if some unit
direction `u` satisfies `uᵀ M_xy u < lam0`, then no origin-centred conic can minimize the
centrally symmetrised GAC cost over all unit IPNS conics. -/
theorem proposition_solution_centred_symmetrisation_necessity {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef)
    (hviol : ∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧
      u ⬝ᵥ (linearMomentMatrix pts *ᵥ u) <
        PconCentred pts 0 0 + Real.sqrt (PconCentred pts 0 1 * PconCentred pts 1 0)) :
    ∀ Q : Fin 8 → ℝ, IsCentredIPNSConic Q → gacInner Q Q = 1 →
      ¬ (∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
        gacCost (centralSymPts pts) Q ≤ gacCost (centralSymPts pts) Q') := by
  obtain ⟨u, hu1, hult⟩ := hviol
  intro Q hQ hQ1 hmin
  let Q_line : Fin 8 → ℝ := ![0, 0, 0, u 0, u 1, 0, 0, 0]
  have hQl_ipns : IsIPNSConic Q_line := (isIPNSConic_iff _).mpr ⟨rfl, rfl⟩
  have hQl_inner : gacInner Q_line Q_line = 1 := by
    rw [gacInner_eq]
    have hu1' : u 0 * u 0 + u 1 * u 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hu1
    simp only [Q_line, cons_val_zero, cons_val_one, cons_val]; linarith
  have hQl_cost : gacCost (centralSymPts pts) Q_line =
      2 * (u ⬝ᵥ (linearMomentMatrix pts *ᵥ u)) := by
    rw [gacCost_centralSymPts_split pts Q_line]
    have h0 : gacCentredConic ![Q_line 0, Q_line 1] ![Q_line 2, Q_line 5] = 0 := by
      ext i; fin_cases i <;> simp [gacCentredConic_def, Q_line]
    have hcost0 : gacCost pts 0 = 0 := by simp [gacCost_apply]
    have hu_eq : (![Q_line 3, Q_line 4] : Fin 2 → ℝ) = u := by ext i; fin_cases i <;> simp [Q_line]
    rw [h0, hcost0, hu_eq, mul_zero, zero_add]
  have hQ_lb := gacCost_ge_centred_lam hP hQ hQ1
  have hQ_sym := gacCost_centralSymPts_of_isCentred pts hQ
  have hle := hmin Q_line hQl_ipns hQl_inner
  linarith

end

end

end Papers.arxiv_2103_14072
