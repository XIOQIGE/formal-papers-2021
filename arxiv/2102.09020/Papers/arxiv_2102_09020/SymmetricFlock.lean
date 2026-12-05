module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lyons, J. J. P. Veerman, "Linear Nearest
   Neighbor Flocks with All Distinct Agents", arXiv:2102.09020,
   https://arxiv.org/abs/2102.09020, DOI: https://doi.org/10.1140/epjb/s10051-021-00163-2.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_09020.AsymptoticInstability
public import Papers.arxiv_2102_09020.MatrixStability

/-!
# Symmetric-Laplacian Flock Specialization, Zero-Acceleration Minor, and Taylor Coefficients

Formalization of the symmetric nearest-neighbor lattice specialization (`ρ = -1 / 2`) in Section 3,
the symmetric zero-acceleration principal minor determinant, and the low-order `φ`-Taylor
coefficients `a_{mk}` at `(φ, ν) = (0, 0)` in Section 4 of R. Lyons and J. J. P. Veerman,
*Linear Nearest Neighbor Flocks with All Distinct Agents* (`arXiv:2102.09020v1`,
`Symm-Lapl-distinct-Gs-Body.tex`).

## Main declarations

- **Symmetric coupling ratio and block Laplacian**: `Papers.arxiv_2102_09020.symmRatio`,
  `Papers.arxiv_2102_09020.symmRatio_def`, `Papers.arxiv_2102_09020.symmRatio_apply`,
  `Papers.arxiv_2102_09020.symmRatio_rowSum`,
  `Papers.arxiv_2102_09020.symmBlockLaplacian`,
  `Papers.arxiv_2102_09020.symmBlockLaplacian_def`,
  `Papers.arxiv_2102_09020.symmBlockLaplacian_apply`,
  `Papers.arxiv_2102_09020.blockLaplacian_eq_symmBlockLaplacian`,
  `Papers.arxiv_2102_09020.isSymm_symmBlockLaplacian`,
  `Papers.arxiv_2102_09020.dotProduct_neg_symmBlockLaplacian_mulVec`,
  `Papers.arxiv_2102_09020.neg_symmBlockLaplacian_posSemidef`,
  `Papers.arxiv_2102_09020.mem_ker_symmBlockLaplacian_iff`,
  `Papers.arxiv_2102_09020.finrank_ker_symmBlockLaplacian`.
- **Symmetric lattice system stability**: `Papers.arxiv_2102_09020.weightDiag_posDef_iff`,
  `Papers.arxiv_2102_09020.flockSystemMatrix_symm_eq_dampedSecondOrderBlock`,
  `Papers.arxiv_2102_09020.symmFlock_stable`,
  `Papers.arxiv_2102_09020.charPolyPhi_symm_eval_zero`,
  `Papers.arxiv_2102_09020.symmFlock_modal_stable`.
- **Symmetric zero-acceleration principal minor**: `Papers.arxiv_2102_09020.symmZeroAccelMinor`,
  `Papers.arxiv_2102_09020.symmZeroAccelMinor_def`,
  `Papers.arxiv_2102_09020.symmZeroAccelMinor_apply`,
  `Papers.arxiv_2102_09020.det_symmZeroAccelMinor`.
- **Symmetric Taylor coefficients (`a_{mk}`)**: `Papers.arxiv_2102_09020.agentAvg`,
  `Papers.arxiv_2102_09020.agentAvg_def`, `Papers.arxiv_2102_09020.agentAvg_const`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_def`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_zero`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_eq_zero_of_odd`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_zero_two`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_one_two_eq_sum_erase`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_one_two`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_two_zero_eq_sum_erase`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_two_zero`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_two_zero_avg`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_three_zero_eq_sum_erase`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_three_zero_offDiag`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_three_zero`.

## Source correspondence

Corresponds to `Symm-Lapl-distinct-Gs-Body.tex`
(`arXiv:2102.09020v1`):
- `\label{symlap!assume_rhox_equal}`, `\label{symlap!assume_rhov_equal}` (lines 581–593):
  `Papers.arxiv_2102_09020.symmRatio`, `Papers.arxiv_2102_09020.symmRatio_rowSum`,
  `Papers.arxiv_2102_09020.symmBlockLaplacian`.
- `\label{symlap!thm_LvLx_stable}` (lines 639–693, lattice specialization):
  `Papers.arxiv_2102_09020.dotProduct_neg_symmBlockLaplacian_mulVec`,
  `Papers.arxiv_2102_09020.neg_symmBlockLaplacian_posSemidef`,
  `Papers.arxiv_2102_09020.mem_ker_symmBlockLaplacian_iff`,
  `Papers.arxiv_2102_09020.finrank_ker_symmBlockLaplacian`,
  `Papers.arxiv_2102_09020.weightDiag_posDef_iff`,
  `Papers.arxiv_2102_09020.flockSystemMatrix_symm_eq_dampedSecondOrderBlock`,
  `Papers.arxiv_2102_09020.symmFlock_stable`,
  `Papers.arxiv_2102_09020.charPolyPhi_symm_eval_zero`,
  `Papers.arxiv_2102_09020.symmFlock_modal_stable`.
- `\label{agentseq!cor_deriv_akm}`,
  `\label{agentseq!cor_eq_a_12}` (lines 805–847):
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_eq_zero_of_odd`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_zero_two`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_one_two_eq_sum_erase`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_one_two`.
- `\label{agentseq!prop_term_a20}`, `\label{agentseq!eqnu3_third}` (lines 851–958):
  `Papers.arxiv_2102_09020.symmZeroAccelMinor`,
  `Papers.arxiv_2102_09020.det_symmZeroAccelMinor`, `Papers.arxiv_2102_09020.agentAvg`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_two_zero_eq_sum_erase`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_two_zero`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_two_zero_avg`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_three_zero_eq_sum_erase`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_three_zero_offDiag`,
  `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor_three_zero`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped ComplexOrder

namespace Papers.arxiv_2102_09020

/-! ### 1. Symmetric Coupling Ratio and Block Laplacian -/

section SymmLaplacian

/-- The symmetric nearest-neighbor coupling ratio `-1 / 2` for all `p` agent types. -/
noncomputable def symmRatio (p : ℕ) : Fin p → ℝ := fun _ ↦ -1 / 2

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmRatio`. -/
theorem symmRatio_def (p : ℕ) : symmRatio p = fun _ ↦ -1 / 2 := by rfl

@[simp, grind =]
theorem symmRatio_apply (p : ℕ) (α : Fin p) : symmRatio p α = -1 / 2 := by rfl

/-- The symmetric coupling ratio satisfies the row-sum zero condition `ρ + 1 + ρ = 0` at every
agent type `α`. -/
theorem symmRatio_rowSum (p : ℕ) : ∀ α : Fin p, symmRatio p α + 1 + symmRatio p α = 0 := by
  intro α
  rw [symmRatio_apply]
  norm_num

/-- The symmetric `pq × pq` nearest-neighbor block Laplacian obtained from `blockLaplacian` at
`ρPos = ρNeg = symmRatio p`. -/
noncomputable def symmBlockLaplacian (p q : ℕ) [NeZero p] [NeZero q] :
    Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ :=
  blockLaplacian q (symmRatio p) (symmRatio p)

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmBlockLaplacian`. -/
theorem symmBlockLaplacian_def (p q : ℕ) [NeZero p] [NeZero q] :
    symmBlockLaplacian p q = blockLaplacian q (symmRatio p) (symmRatio p) := by rfl

@[simp, grind =]
theorem symmBlockLaplacian_apply (p q : ℕ) [NeZero p] [NeZero q] (x y : Fin p × Fin q) :
    symmBlockLaplacian p q x y =
      -(if y = x then 1 else 0) -
        (if y = forwardNeighbor x then -1 / 2 else 0) -
        (if y = backwardNeighbor x then -1 / 2 else 0) := by
  rw [symmBlockLaplacian_def, blockLaplacian_apply, symmRatio_apply]

/-- Any `blockLaplacian` with `ρPos α = -1 / 2` and `ρNeg α = -1 / 2` for all `α` equals
`symmBlockLaplacian`. -/
theorem blockLaplacian_eq_symmBlockLaplacian {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    {ρPos ρNeg : Fin p → ℝ} (h : ∀ α, ρPos α = -1 / 2 ∧ ρNeg α = -1 / 2) :
    blockLaplacian q ρPos ρNeg = symmBlockLaplacian p q := by
  have hpos : ρPos = symmRatio p := funext fun α ↦ (h α).1
  have hneg : ρNeg = symmRatio p := funext fun α ↦ (h α).2
  rw [hpos, hneg, symmBlockLaplacian_def]

/-- `symmBlockLaplacian p q` is symmetric. -/
theorem isSymm_symmBlockLaplacian (p q : ℕ) [NeZero p] [NeZero q] :
    (symmBlockLaplacian p q).IsSymm := by
  rw [symmBlockLaplacian_def]
  exact isSymm_blockLaplacian q fun α ↦ ⟨symmRatio_apply p α, symmRatio_apply p α⟩

/-- Quadratic-form identity for `-symmBlockLaplacian p q`:
`star x ⬝ᵥ ((-symmBlockLaplacian p q) *ᵥ x) = (1 / 2) * ∑ u, (x u - x (forwardNeighbor u)) ^ 2`.
-/
theorem dotProduct_neg_symmBlockLaplacian_mulVec {p q : ℕ} [NeZero p] [NeZero q]
    (x : Fin p × Fin q → ℝ) :
    star x ⬝ᵥ ((-symmBlockLaplacian p q) *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : Fin p × Fin q, (x u - x (forwardNeighbor u)) ^ 2 := by
  let eFwd : Fin p × Fin q ≃ Fin p × Fin q :=
    { toFun := forwardNeighbor
      invFun := backwardNeighbor
      left_inv := backwardNeighbor_forwardNeighbor
      right_inv := forwardNeighbor_backwardNeighbor }
  have hsq : ∑ u : Fin p × Fin q, x (forwardNeighbor u) ^ 2 = ∑ u : Fin p × Fin q, x u ^ 2 :=
    Equiv.sum_comp eFwd fun u ↦ x u ^ 2
  have hbwd :
      ∑ u : Fin p × Fin q, x u * x (backwardNeighbor u) =
        ∑ u : Fin p × Fin q, x u * x (forwardNeighbor u) := by
    calc
      ∑ u : Fin p × Fin q, x u * x (backwardNeighbor u)
          = ∑ u : Fin p × Fin q, x (forwardNeighbor u) * x (backwardNeighbor (forwardNeighbor u)) :=
            (Equiv.sum_comp eFwd fun u ↦ x u * x (backwardNeighbor u)).symm
      _ = ∑ u : Fin p × Fin q, x u * x (forwardNeighbor u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [backwardNeighbor_forwardNeighbor, mul_comm]
  have hmulVec (u : Fin p × Fin q) :
      ((-symmBlockLaplacian p q) *ᵥ x) u =
        x u - (1 / 2 : ℝ) * x (forwardNeighbor u) - (1 / 2 : ℝ) * x (backwardNeighbor u) := by
    rw [Matrix.neg_mulVec, Pi.neg_apply, symmBlockLaplacian_def]
    have hm := blockLaplacian_mulVec q (symmRatio p) (symmRatio p) (RingHom.id ℝ) x u
    have hmap :
        (blockLaplacian q (symmRatio p) (symmRatio p)).map (RingHom.id ℝ) =
          blockLaplacian q (symmRatio p) (symmRatio p) := by
      ext a b; rfl
    rw [hmap] at hm
    rw [hm, RingHom.id_apply, symmRatio_apply]
    ring
  calc
    star x ⬝ᵥ ((-symmBlockLaplacian p q) *ᵥ x)
        = ∑ u : Fin p × Fin q, x u * ((-symmBlockLaplacian p q) *ᵥ x) u := by
          simp [dotProduct]
    _ = ∑ u : Fin p × Fin q,
          (x u ^ 2 - (1 / 2 : ℝ) * (x u * x (forwardNeighbor u)) -
            (1 / 2 : ℝ) * (x u * x (backwardNeighbor u))) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hmulVec u]
          ring
    _ = (∑ u : Fin p × Fin q, x u ^ 2) -
          (1 / 2 : ℝ) * (∑ u : Fin p × Fin q, x u * x (forwardNeighbor u)) -
          (1 / 2 : ℝ) * (∑ u : Fin p × Fin q, x u * x (backwardNeighbor u)) := by
          simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ u : Fin p × Fin q, x u ^ 2) - ∑ u : Fin p × Fin q, x u * x (forwardNeighbor u) := by
          rw [hbwd]; ring
    _ = (1 / 2 : ℝ) * ∑ u : Fin p × Fin q, (x u - x (forwardNeighbor u)) ^ 2 := by
          have hexp :
              ∑ u : Fin p × Fin q, (x u - x (forwardNeighbor u)) ^ 2 =
                2 * (∑ u : Fin p × Fin q, x u ^ 2) -
                  2 * (∑ u : Fin p × Fin q, x u * x (forwardNeighbor u)) := by
            have hterm :
                ∀ u : Fin p × Fin q,
                  (x u - x (forwardNeighbor u)) ^ 2 =
                    x u ^ 2 - 2 * (x u * x (forwardNeighbor u)) + x (forwardNeighbor u) ^ 2 :=
              fun u ↦ by ring
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
            ring
          rw [hexp]
          ring

/-- `-symmBlockLaplacian p q` is positive semidefinite for all `p, q ≥ 1`. -/
theorem neg_symmBlockLaplacian_posSemidef (p q : ℕ) [NeZero p] [NeZero q] :
    (-symmBlockLaplacian p q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact Matrix.isSymm_neg_iff.mpr (isSymm_symmBlockLaplacian p q)
  · rw [dotProduct_neg_symmBlockLaplacian_mulVec]
    positivity

/-- A vector `v : Fin p × Fin q → ℝ` lies in the kernel of `symmBlockLaplacian p q` if and only
if it is constant across all `pq` agents. -/
theorem mem_ker_symmBlockLaplacian_iff {p q : ℕ} [NeZero p] [NeZero q]
    (v : Fin p × Fin q → ℝ) :
    v ∈ LinearMap.ker (symmBlockLaplacian p q).mulVecLin ↔
      ∀ u : Fin p × Fin q, v u = v (0, 0) := by
  constructor
  · intro hv
    have hLv : symmBlockLaplacian p q *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    have hdot : star v ⬝ᵥ ((-symmBlockLaplacian p q) *ᵥ v) = 0 := by
      rw [Matrix.neg_mulVec, hLv, neg_zero, dotProduct_zero]
    rw [dotProduct_neg_symmBlockLaplacian_mulVec] at hdot
    have hsum : ∑ u : Fin p × Fin q, (v u - v (forwardNeighbor u)) ^ 2 = 0 := by linarith
    have hstep : ∀ u : Fin p × Fin q, v u = v (forwardNeighbor u) := by
      intro u
      have hsq : (v u - v (forwardNeighbor u)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg _).mp hsum u (Finset.mem_univ u)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let w : Fin (p * q) → ℝ := fun n ↦ v ((agentIndexEquiv p q).symm n)
    have hw_step : ∀ n : Fin (p * q), w n = w (n + 1) := by
      intro n
      calc
        w n = v ((agentIndexEquiv p q).symm n) := rfl
        _ = v (forwardNeighbor ((agentIndexEquiv p q).symm n)) := hstep _
        _ = v ((agentIndexEquiv p q).symm
              (agentIndexEquiv p q (forwardNeighbor ((agentIndexEquiv p q).symm n)))) := by
              rw [Equiv.symm_apply_apply]
        _ = w (n + 1) := by
              simp only [w, agentIndexEquiv_forwardNeighbor, Equiv.apply_symm_apply]
    have hw_const : ∀ k : ℕ, (hk : k < p * q) → w ⟨k, hk⟩ = w 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk0 : k < p * q := Nat.lt_of_succ_lt hk
        have h1 : (1 : Fin (p * q)).val = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt (by omega)
        have hsucc : (⟨k, hk0⟩ + 1 : Fin (p * q)) = ⟨k + 1, hk⟩ := by
          rw [Fin.ext_iff, Fin.val_add, h1]
          exact Nat.mod_eq_of_lt hk
        rw [← hsucc, ← hw_step ⟨k, hk0⟩, ih hk0]
    have h0 : (agentIndexEquiv p q).symm 0 = (0, 0) := by
      rw [Equiv.symm_apply_eq]
      rw [Fin.ext_iff, agentIndexEquiv_apply]
      simp
    intro u
    calc
      v u = v ((agentIndexEquiv p q).symm (agentIndexEquiv p q u)) := by
            rw [Equiv.symm_apply_apply]
      _ = w (agentIndexEquiv p q u) := rfl
      _ = w ⟨(agentIndexEquiv p q u : ℕ), (agentIndexEquiv p q u).isLt⟩ := rfl
      _ = w 0 := hw_const _ _
      _ = v (0, 0) := by dsimp only [w]; rw [h0]
  · intro hconst
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext u
    rw [symmBlockLaplacian_def]
    have hm := blockLaplacian_mulVec q (symmRatio p) (symmRatio p) (RingHom.id ℝ) v u
    have hmap :
        (blockLaplacian q (symmRatio p) (symmRatio p)).map (RingHom.id ℝ) =
          blockLaplacian q (symmRatio p) (symmRatio p) := by
      ext a b; rfl
    rw [hmap] at hm
    rw [hm, RingHom.id_apply, symmRatio_apply, hconst u, hconst (forwardNeighbor u),
      hconst (backwardNeighbor u)]
    simp only [Pi.zero_apply]
    ring

/-- The kernel of `symmBlockLaplacian p q` is one-dimensional (spanned by the all-ones vector). -/
theorem finrank_ker_symmBlockLaplacian (p q : ℕ) [NeZero p] [NeZero q] :
    Module.finrank ℝ (LinearMap.ker (symmBlockLaplacian p q).mulVecLin) = 1 := by
  let e : LinearMap.ker (symmBlockLaplacian p q).mulVecLin ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.1 (0, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun _ ↦ c, (mem_ker_symmBlockLaplacian_iff _).mpr fun _ ↦ rfl⟩
      left_inv := fun v ↦
        Subtype.ext (funext fun u ↦ ((mem_ker_symmBlockLaplacian_iff v.1).mp v.2 u).symm)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

end SymmLaplacian

/-! ### 2. Section 3 Stability on the Symmetric Lattice System -/

section LatticeStability

/-- For `q ≠ 0`, `weightDiag q gx` is positive definite iff `gx α > 0` for every type `α`. -/
theorem weightDiag_posDef_iff {p : ℕ} (q : ℕ) [NeZero q] (gx : Fin p → ℝ) :
    (weightDiag q gx).PosDef ↔ ∀ α : Fin p, 0 < gx α := by
  rw [weightDiag_def, Matrix.posDef_diagonal_iff]
  exact ⟨fun h α ↦ h (α, 0), fun h x ↦ h x.1⟩

/-- Under proportional velocity damping `gv = α_damp • gx` and symmetric couplings `symmRatio p`,
`flockSystemMatrix` equals `dampedSecondOrderBlock (weightDiag q gx) (symmBlockLaplacian p q)`.
-/
theorem flockSystemMatrix_symm_eq_dampedSecondOrderBlock {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    (gx : Fin p → ℝ) (α_damp : ℝ) :
    flockSystemMatrix q gx (α_damp • gx) (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) =
      dampedSecondOrderBlock (weightDiag q gx) (symmBlockLaplacian p q) α_damp := by
  have hgv : weightDiag q (α_damp • gx) = α_damp • weightDiag q gx := by
    rw [weightDiag_def, weightDiag_def]
    ext ⟨α, k⟩ ⟨β, l⟩
    by_cases h : (α, k) = (β, l) <;> simp [h]
  rw [flockSystemMatrix_def, dampedSecondOrderBlock_def, ← symmBlockLaplacian_def, hgv,
    Matrix.smul_mul]

/-- Stability of the symmetric-Laplacian flock lattice system with positive agent weights `gx` and
proportional damping `gv = α_damp • gx` (`α_damp > 0`): `0` is an eigenvalue of multiplicity `2`,
all eigenvalues lie in the closed left half-plane, and all nonzero eigenvalues have strictly
negative real part. -/
theorem symmFlock_stable {p : ℕ} (q : ℕ) [NeZero p] [NeZero q] {gx : Fin p → ℝ}
    (hgx : ∀ α, 0 < gx α) {α_damp : ℝ} (hα : 0 < α_damp) :
    let A := flockSystemMatrix q gx (α_damp • gx)
      (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p)
    A.charpoly.rootMultiplicity 0 = 2 ∧
      (∀ ν : ℂ, Polynomial.aeval ν A.charpoly = 0 → ν.re ≤ 0) ∧
      (∀ ν : ℂ, Polynomial.aeval ν A.charpoly = 0 → ν ≠ 0 → ν.re < 0) := by
  rw [flockSystemMatrix_symm_eq_dampedSecondOrderBlock]
  exact dampedSecondOrderBlock_stable_of_ker_finrank_one
    ((weightDiag_posDef_iff q gx).mpr hgx) (neg_symmBlockLaplacian_posSemidef p q) hα
    (finrank_ker_symmBlockLaplacian p q)

private lemma det_twistedShift_of_two_le {p : ℕ} (hp : 2 ≤ p) (ε : ℂ) :
    (Matrix.twistedShift p ε).det = (-1 : ℂ) ^ (p - 1) * ε := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨n, rfl⟩
  have hn : 1 ≤ n := by omega
  rw [Matrix.det_succ_row_zero]
  have hsingle :
      (∑ j : Fin (n + 1),
          (-1 : ℂ) ^ (j : ℕ) * Matrix.twistedShift (n + 1) ε 0 j *
            ((Matrix.twistedShift (n + 1) ε).submatrix Fin.succ j.succAbove).det) =
        (-1 : ℂ) ^ (Fin.last n : ℕ) * Matrix.twistedShift (n + 1) ε 0 (Fin.last n) *
          ((Matrix.twistedShift (n + 1) ε).submatrix Fin.succ (Fin.last n).succAbove).det := by
    refine Finset.sum_eq_single (Fin.last n) ?_ ?_
    · intro j _ hj
      have hjv : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext (h.trans (Fin.val_last n).symm))
      have hne1 : ((0 : Fin (n + 1)) : ℕ) ≠ (j : ℕ) + 1 := by simp
      have hne2 : ¬(((0 : Fin (n + 1)) : ℕ) = 0 ∧ (j : ℕ) + 1 = n + 1) :=
        fun h ↦ hjv (Nat.succ.inj h.2)
      have h0 : Matrix.twistedShift (n + 1) ε 0 j = 0 := by
        rw [Matrix.twistedShift_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle]
  have h0last : Matrix.twistedShift (n + 1) ε 0 (Fin.last n) = ε := by
    rw [Matrix.twistedShift_apply]
    have hne1 : ((0 : Fin (n + 1)) : ℕ) ≠ (Fin.last n : ℕ) + 1 := by simp
    have heq2 : ((0 : Fin (n + 1)) : ℕ) = 0 ∧ (Fin.last n : ℕ) + 1 = n + 1 := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h)]
  have hsub :
      (Matrix.twistedShift (n + 1) ε).submatrix Fin.succ (Fin.last n).succAbove = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.twistedShift_apply, Matrix.one_apply]
    simp only [Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, false_and,
      ↓reduceIte, add_left_inj]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  rw [h0last, hsub, Matrix.det_one, mul_one, Fin.val_last, Nat.succ_sub_one]

private lemma det_one_sub_twistedShift_of_two_le {p : ℕ} (hp : 2 ≤ p) (ε : ℂ) :
    (1 - Matrix.twistedShift p ε).det = 1 - ε := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨n, rfl⟩
  have hn : 1 ≤ n := by omega
  rw [Matrix.det_succ_row_zero]
  have h00 : (1 - Matrix.twistedShift (n + 1) ε) 0 0 = 1 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.twistedShift_apply]
    have hne1 : ((0 : Fin (n + 1)) : ℕ) ≠ ((0 : Fin (n + 1)) : ℕ) + 1 := by simp
    have hne2 : ¬(((0 : Fin (n + 1)) : ℕ) = 0 ∧ ((0 : Fin (n + 1)) : ℕ) + 1 = n + 1) := by
      simp; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), sub_zero]
  have h0last : (1 - Matrix.twistedShift (n + 1) ε) 0 (Fin.last n) = -ε := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (Fin.ext_iff.not.mpr (by simp; omega)),
      Matrix.twistedShift_apply]
    have hne1 : ((0 : Fin (n + 1)) : ℕ) ≠ (Fin.last n : ℕ) + 1 := by simp
    have heq2 : ((0 : Fin (n + 1)) : ℕ) = 0 ∧ (Fin.last n : ℕ) + 1 = n + 1 := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h),
      zero_sub]
  have hsum :
      (∑ j : Fin (n + 1),
          (-1 : ℂ) ^ (j : ℕ) * (1 - Matrix.twistedShift (n + 1) ε) 0 j *
            ((1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ j.succAbove).det) =
        (-1 : ℂ) ^ (0 : ℕ) * (1 - Matrix.twistedShift (n + 1) ε) 0 0 *
            ((1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ
              (0 : Fin (n + 1)).succAbove).det +
          (-1 : ℂ) ^ (Fin.last n : ℕ) * (1 - Matrix.twistedShift (n + 1) ε) 0 (Fin.last n) *
            ((1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ
              (Fin.last n).succAbove).det := by
    let s : Finset (Fin (n + 1)) := {0, Fin.last n}
    have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.ext_iff.not.mpr (by simp; omega)
    have hzero : ∀ j ∈ Finset.univ, j ∉ s →
        (-1 : ℂ) ^ (j : ℕ) * (1 - Matrix.twistedShift (n + 1) ε) 0 j *
          ((1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ j.succAbove).det = 0 := by
      intro j _ hj
      have hj0 : j ≠ 0 := fun h ↦ hj (by simp [s, h])
      have hjlast : j ≠ Fin.last n := fun h ↦ hj (by simp [s, h])
      have hjvaln : (j : ℕ) ≠ n := fun h ↦ hjlast (Fin.ext (h.trans (Fin.val_last n).symm))
      have hne1 : ((0 : Fin (n + 1)) : ℕ) ≠ (j : ℕ) + 1 := by simp
      have hne2 : ¬(((0 : Fin (n + 1)) : ℕ) = 0 ∧ (j : ℕ) + 1 = n + 1) :=
        fun h ↦ hjvaln (Nat.succ.inj h.2)
      have hent : (1 - Matrix.twistedShift (n + 1) ε) 0 j = 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply_ne hj0.symm, Matrix.twistedShift_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), sub_zero]
      rw [hent, mul_zero, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ s) hzero, Finset.sum_pair h0ne]
    simp
  have hM0 :
      ((1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det =
        1 := by
    let M0 := (1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ (0 : Fin (n + 1)).succAbove
    have hlow : M0.IsLowerTriangular := by
      intro i j hij
      have hij' : (i : ℕ) < (j : ℕ) := hij
      change (1 - Matrix.twistedShift (n + 1) ε) i.succ ((0 : Fin (n + 1)).succAbove j) = 0
      have hne0 : i.succ ≠ j.succ := (Fin.succ_injective n).ne (Fin.ne_of_lt hij')
      rw [Matrix.sub_apply, Fin.succAbove_zero, Matrix.one_apply_ne hne0,
        Matrix.twistedShift_apply]
      have hne1 : (i.succ : ℕ) ≠ (j.succ : ℕ) + 1 := by simp; omega
      have hne2 : ¬((i.succ : ℕ) = 0 ∧ (j.succ : ℕ) + 1 = n + 1) := by simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne2, sub_zero]
    rw [Matrix.det_of_isLowerTriangular M0 hlow]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change (1 - Matrix.twistedShift (n + 1) ε) i.succ ((0 : Fin (n + 1)).succAbove i) = 1
    rw [Matrix.sub_apply, Fin.succAbove_zero, Matrix.one_apply_eq, Matrix.twistedShift_apply]
    have hne1 : (i.succ : ℕ) ≠ (i.succ : ℕ) + 1 := by simp
    have hne2 : ¬((i.succ : ℕ) = 0 ∧ (i.succ : ℕ) + 1 = n + 1) := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne2, sub_zero]
  have hM1 :
      ((1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ (Fin.last n).succAbove).det =
        (-1 : ℂ) ^ n := by
    let M1 := (1 - Matrix.twistedShift (n + 1) ε).submatrix Fin.succ (Fin.last n).succAbove
    have hup : M1.IsUpperTriangular := by
      intro i j hij
      have hij' : (j : ℕ) < (i : ℕ) := hij
      change (1 - Matrix.twistedShift (n + 1) ε) i.succ ((Fin.last n).succAbove j) = 0
      have hne0 : i.succ ≠ j.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [Matrix.sub_apply, Fin.succAbove_last, Matrix.one_apply_ne hne0,
        Matrix.twistedShift_apply]
      have hne1 : (i.succ : ℕ) ≠ (j.castSucc : ℕ) + 1 := by simp; omega
      have hne2 : ¬((i.succ : ℕ) = 0 ∧ (j.castSucc : ℕ) + 1 = n + 1) := by simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne2, sub_zero]
    rw [Matrix.det_of_isUpperTriangular hup]
    have hdiag : ∀ i : Fin n, M1 i i = -1 := by
      intro i
      change (1 - Matrix.twistedShift (n + 1) ε) i.succ ((Fin.last n).succAbove i) = -1
      have hne0 : i.succ ≠ i.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [Matrix.sub_apply, Fin.succAbove_last, Matrix.one_apply_ne hne0,
        Matrix.twistedShift_apply]
      have heq1 : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := by simp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq1 h, zero_sub]
    simp_rw [hdiag, Finset.prod_const, Finset.card_fin]
  rw [hsum, h00, h0last, hM0, hM1, Fin.val_last]
  simp only [pow_zero, mul_one]
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination -ε * hsq

private lemma twistedShift_transpose_mul_twistedShift_inv {p : ℕ} [NeZero p] (φ : ℝ) :
    (Matrix.twistedShift p (Complex.exp (Complex.I * φ)))ᵀ *
      Matrix.twistedShift p (Complex.exp (-Complex.I * φ)) = 1 := by
  have hp_pos : 0 < p := NeZero.pos p
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi : (i : ℕ) < p := i.isLt
  by_cases hilast : (i : ℕ) + 1 = p
  · rw [Finset.sum_eq_single (0 : Fin p)]
    · rw [Matrix.transpose_apply, Matrix.twistedShift_apply, Matrix.twistedShift_apply]
      have hj0 : i = j ↔ (j : ℕ) + 1 = p := by
        rw [Fin.ext_iff]; have := j.isLt; constructor <;> intro <;> omega
      by_cases hij : i = j
      · subst hij
        simp [hilast, hp_pos.ne'.symm, ← Complex.exp_add]
      · have hjn : (j : ℕ) + 1 ≠ p := fun h ↦ hij (hj0.mpr h)
        simp [hij, hilast, hp_pos.ne'.symm, hjn]
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hki : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
      simp [Matrix.transpose_apply, Matrix.twistedShift_apply, hk0, hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hi1 : (i : ℕ) + 1 < p := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩]
    · rw [Matrix.transpose_apply, Matrix.twistedShift_apply, Matrix.twistedShift_apply]
      have hne : (j : ℕ) + 1 = (i : ℕ) + 1 ↔ i = j := by
        rw [Fin.ext_iff]; constructor <;> intro <;> omega
      by_cases hij : i = j
      · subst hij; simp
      · have hne1 : (i : ℕ) + 1 ≠ (j : ℕ) + 1 := fun h ↦ hij (hne.mp h.symm)
        have hne2 : ¬((i : ℕ) + 1 = 0 ∧ (j : ℕ) + 1 = p) := fun h ↦ by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
        simp [hij]
    · intro k _ hk
      have hki : (k : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hk (Fin.ext h)
      have hk0 : ¬((k : ℕ) = 0 ∧ (i : ℕ) + 1 = p) := fun h ↦ hilast h.2
      have h_zero : Matrix.twistedShift p (Complex.exp (Complex.I * φ)) k ⟨(i : ℕ), hi⟩ = 0 := by
        rw [Matrix.twistedShift_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
      rw [Matrix.transpose_apply, h_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_symmModeLaplacian (p : ℕ) [NeZero p] (φ : ℝ) :
    (1 - (2⁻¹ : ℂ) •
      ((Matrix.twistedShift p (Complex.exp (Complex.I * φ)))ᵀ +
        Matrix.twistedShift p (Complex.exp (-Complex.I * φ)))).det =
      (2⁻¹ : ℂ) ^ (p - 1) * (1 - (Real.cos φ : ℂ)) := by
  let ePos : ℂ := Complex.exp (Complex.I * φ)
  let eNeg : ℂ := Complex.exp (-Complex.I * φ)
  let T : Matrix (Fin p) (Fin p) ℂ := Matrix.twistedShift p ePos
  let Tinv : Matrix (Fin p) (Fin p) ℂ := Matrix.twistedShift p eNeg
  let L : Matrix (Fin p) (Fin p) ℂ := 1 - (2⁻¹ : ℂ) • (Tᵀ + Tinv)
  have hcos : ePos + eNeg = 2 * (Real.cos φ : ℂ) := by
    have h1 : ePos = Complex.cos φ + Complex.sin φ * Complex.I := by
      simpa [ePos, mul_comm] using Complex.exp_mul_I (φ : ℂ)
    have h2 : eNeg = Complex.cos φ - Complex.sin φ * Complex.I := by
      simpa [eNeg, mul_comm, Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg, neg_mul] using
        Complex.exp_mul_I (-(φ : ℂ))
    rw [h1, h2, Complex.ofReal_cos]
    ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos p)) with hp1 | hp2
  · obtain rfl : p = 1 := hp1.symm
    have h00 : L 0 0 = 1 - (Real.cos φ : ℂ) := by
      simp only [L, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul, T, Tinv, Matrix.twistedShift_apply]
      simp only [Fin.val_zero, zero_add, Nat.reduceEqDiff, ↓reduceIte, true_and]
      rw [show (1 : ℂ) - (2⁻¹ : ℂ) * (ePos + eNeg) = 1 - (2⁻¹ : ℂ) * (2 * (Real.cos φ : ℂ)) from
        by rw [hcos]]
      ring
    change L.det = (2⁻¹ : ℂ) ^ (1 - 1) * (1 - (Real.cos φ : ℂ))
    rw [Matrix.det_fin_one, h00]
    simp
  · have hUTinv : Tᵀ * Tinv = 1 := twistedShift_transpose_mul_twistedShift_inv φ
    have hUL : Tᵀ * L = -(2⁻¹ : ℂ) • (Tᵀ - 1) ^ 2 := by
      have hsqT : (Tᵀ - 1) ^ 2 = Tᵀ ^ 2 - (2 : ℂ) • Tᵀ + 1 := by
        rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← sq, two_smul]
        abel
      calc
        Tᵀ * L = Tᵀ * 1 - (2⁻¹ : ℂ) • (Tᵀ * Tᵀ + Tᵀ * Tinv) := by
              simp only [L, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add]
        _ = Tᵀ - (2⁻¹ : ℂ) • (Tᵀ ^ 2 + 1) := by rw [Matrix.mul_one, hUTinv, sq]
        _ = -(2⁻¹ : ℂ) • (Tᵀ - 1) ^ 2 := by
              rw [hsqT]
              ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
                smul_eq_mul]
              ring
    have hdetUL := congrArg Matrix.det hUL
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_pow,
      show (Tᵀ - 1).det = (1 - T).det * (-1 : ℂ) ^ p from by
        rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_transpose, show T - 1 = -(1 - T) by abel, Matrix.det_neg,
          Fintype.card_fin, mul_comm],
      mul_pow, ← pow_mul, mul_comm p 2, pow_mul, neg_one_sq, one_pow, mul_one,
      Matrix.det_transpose, det_twistedShift_of_two_le hp2 ePos,
      det_one_sub_twistedShift_of_two_le hp2 ePos] at hdetUL
    have hTdet_ne : (-1 : ℂ) ^ (p - 1) * ePos ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
    have hsq_ePos : (1 - ePos) ^ 2 = -ePos * (2 - (ePos + eNeg)) := by
      have hemul : ePos * eNeg = 1 := by
        simp only [ePos, eNeg, ← Complex.exp_add]
        ring_nf
        simp
      linear_combination -hemul
    have hpows : (-(2⁻¹ : ℂ)) ^ p = (-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p := by
      rw [← mul_pow, neg_one_mul]
    have hpow_neg1 : (-1 : ℂ) ^ p = -((-1 : ℂ) ^ (p - 1)) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      ring
    have h2p : (2⁻¹ : ℂ) ^ p = (2⁻¹ : ℂ) ^ (p - 1) * (2⁻¹ : ℂ) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    have hLmul : ((-1 : ℂ) ^ (p - 1) * ePos) * L.det =
        ((-1 : ℂ) ^ (p - 1) * ePos) * ((2⁻¹ : ℂ) ^ (p - 1) * (1 - (Real.cos φ : ℂ))) := by
      calc
        ((-1 : ℂ) ^ (p - 1) * ePos) * L.det
            = (-(2⁻¹ : ℂ)) ^ p * (1 - ePos) ^ 2 := hdetUL
        _ = ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p) * (-ePos * (2 - 2 * (Real.cos φ : ℂ))) := by
              rw [hpows, hsq_ePos, hcos]
        _ = ((-1 : ℂ) ^ (p - 1) * ePos) * ((2⁻¹ : ℂ) ^ (p - 1) * (1 - (Real.cos φ : ℂ))) := by
              rw [hpow_neg1, h2p]
              ring
    exact mul_left_cancel₀ hTdet_ne hLmul

/-- Exact evaluation of `charPolyPhi` at `ν = 0` under symmetric nearest-neighbor couplings
`symmRatio p`: `(charPolyPhi gx gv ... φ).eval 0 = 2⁻¹ ^ (p - 1) * (1 - Real.cos φ) * ∏ gx`. -/
theorem charPolyPhi_symm_eval_zero {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (φ : ℝ) :
    (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval 0 =
      (2⁻¹ : ℂ) ^ (p - 1) * (1 - (Real.cos φ : ℂ)) * ∏ α : Fin p, (gx α : ℂ) := by
  let ePos : ℂ := Complex.exp (Complex.I * φ)
  let eNeg : ℂ := Complex.exp (-Complex.I * φ)
  let L : Matrix (Fin p) (Fin p) ℂ :=
    1 - (2⁻¹ : ℂ) • ((Matrix.twistedShift p ePos)ᵀ + Matrix.twistedShift p eNeg)
  have hM :
      reducedPencilMatrix gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ 0 =
        diagonal (fun α ↦ (gx α : ℂ)) * L := by
    ext α β
    rw [reducedPencilMatrix_apply, reducedPencilPoly_def]
    simp only [Matrix.add_apply, diagonal_apply, diagonal_mul, Matrix.transpose_apply,
      Polynomial.eval_add, Polynomial.eval_mul, eval_psiPos, eval_psiNeg,
      symmRatio_apply, mul_zero, zero_add, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, L]
    have hmapPos :
        (Matrix.twistedShift p (Polynomial.C ePos)).map (Polynomial.evalRingHom 0) =
          Matrix.twistedShift p ePos := by
      simpa using Matrix.map_twistedShift (Polynomial.evalRingHom (0 : ℂ)) p (Polynomial.C ePos)
    have hmapNeg :
        (Matrix.twistedShift p (Polynomial.C eNeg)).map (Polynomial.evalRingHom 0) =
          Matrix.twistedShift p eNeg := by
      simpa using Matrix.map_twistedShift (Polynomial.evalRingHom (0 : ℂ)) p (Polynomial.C eNeg)
    have hT1 : (Matrix.twistedShift p (Polynomial.C ePos) β α).eval 0 =
        Matrix.twistedShift p ePos β α := by
      simpa [Matrix.map_apply] using congrFun (congrFun hmapPos β) α
    have hT2 : (Matrix.twistedShift p (Polynomial.C eNeg) α β).eval 0 =
        Matrix.twistedShift p eNeg α β := by
      simpa [Matrix.map_apply] using congrFun (congrFun hmapNeg α) β
    rw [hT1, hT2, Matrix.twistedShift_apply, Matrix.twistedShift_apply]
    by_cases hαβ : α = β <;> simp [hαβ] <;> split_ifs <;> ring
  rw [eval_charPolyPhi, hM, Matrix.det_mul, Matrix.det_diagonal, det_symmModeLaplacian p φ]
  ring

private lemma cos_two_pi_mul_div_ne_one {q : ℕ} [NeZero q] {m : Fin q} (hm : m ≠ 0) :
    Real.cos (2 * Real.pi * m / q) ≠ 1 := by
  intro hcos
  rcases (Real.cos_eq_one_iff _).mp hcos with ⟨k, hk⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hk_eq : (k : ℝ) = (m : ℝ) / q := by
    have : (k : ℝ) * (2 * Real.pi) = ((m : ℝ) / q) * (2 * Real.pi) := by
      rw [hk]
      ring
    exact mul_right_cancel₀ hpi this
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm))
  have hm_lt : (m : ℝ) < q := by exact_mod_cast m.isLt
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hk_pos : (0 : ℝ) < k := by rw [hk_eq]; exact div_pos hm_pos hq_pos
  have hk_lt : (k : ℝ) < 1 := by rw [hk_eq]; exact (div_lt_one hq_pos).mpr hm_lt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- Modal stability corollary: for every DFT mode `m : Fin q`, every root `ν` of `charPolyPhi` at
phase `φ = 2π m / q` satisfies `ν.re ≤ 0` and `ν ≠ 0 → ν.re < 0`; for every nonzero mode
`m ≠ 0`, `0` is not a root and every root has `ν.re < 0`. -/
theorem symmFlock_modal_stable {p q : ℕ} [NeZero p] [NeZero q] {gx : Fin p → ℝ}
    (hgx : ∀ α, 0 < gx α) {α_damp : ℝ} (hα : 0 < α_damp) (m : Fin q) {ν : ℂ}
    (hν : (charPolyPhi gx (α_damp • gx) (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p)
      (2 * Real.pi * m / q)).IsRoot ν) :
    ν.re ≤ 0 ∧ (ν ≠ 0 → ν.re < 0) ∧ (m ≠ 0 → ν.re < 0) := by
  have hsys := symmFlock_stable q hgx hα
  have haeval :
      Polynomial.aeval ν
          (flockSystemMatrix q gx (α_damp • gx)
            (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p)).charpoly =
        0 :=
    (isRoot_charpoly_flockSystemMatrix_iff gx (α_damp • gx) (symmRatio p) (symmRatio p)
      (symmRatio p) (symmRatio p) q ν).mpr ⟨m, hν⟩
  refine ⟨hsys.2.1 ν haeval, fun hne ↦ hsys.2.2 ν haeval hne, fun hm ↦ ?_⟩
  have hne0 : ν ≠ 0 := by
    intro h0
    subst h0
    have heval := hν.eq_zero
    rw [charPolyPhi_symm_eval_zero] at heval
    have h2ne : ((2⁻¹ : ℂ) ^ (p - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcos : (1 - (Real.cos (2 * Real.pi * m / q) : ℂ)) ≠ 0 := by
      intro hc
      have hreal : Real.cos (2 * Real.pi * m / q) = 1 := by
        exact_mod_cast (sub_eq_zero.mp hc).symm
      exact cos_two_pi_mul_div_ne_one hm hreal
    have hprod : (∏ α : Fin p, (gx α : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun α _ ↦ Complex.ofReal_ne_zero.mpr (hgx α).ne'
    exact mul_ne_zero (mul_ne_zero h2ne hcos) hprod heval
  exact hsys.2.2 ν haeval hne0

end LatticeStability

/-! ### 3. Symmetric Zero-Acceleration Principal Minor Determinant -/

section ZeroAccelMinor

/-- The `(p - 1) × (p - 1)` principal minor obtained by deleting row and column `k` from
`reducedPencilPoly ... 0 - diagonal (fun _ ↦ X ^ 2)` in the symmetric coupling regime
`symmRatio p`. -/
noncomputable def symmZeroAccelMinor {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (k : Fin p) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ[X] :=
  let inc : Fin (p - 1) → Fin p := fun i ↦
    Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
      ((k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove i)
  (reducedPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0 -
    diagonal (fun _ ↦ (Polynomial.X ^ 2 : ℂ[X]))).submatrix inc inc

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmZeroAccelMinor`. -/
theorem symmZeroAccelMinor_def {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (k : Fin p) :
    symmZeroAccelMinor gx gv k =
      (reducedPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0 -
        diagonal (fun _ ↦ (Polynomial.X ^ 2 : ℂ[X]))).submatrix
        (fun i : Fin (p - 1) ↦
          Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
            ((k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove i))
        (fun i : Fin (p - 1) ↦
          Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
            ((k.cast
              (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove i)) := by
  rfl

@[simp, grind =]
theorem symmZeroAccelMinor_apply {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (k : Fin p)
    (i j : Fin (p - 1)) :
    symmZeroAccelMinor gx gv k i j =
      reducedPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
          ((k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove i))
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
          ((k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove j)) -
        (if i = j then (Polynomial.X ^ 2 : ℂ[X]) else 0) := by
  rw [symmZeroAccelMinor_def, Matrix.submatrix_apply, Matrix.sub_apply, diagonal_apply]
  congr 1
  have hinj :
      Function.Injective fun x : Fin (p - 1) ↦
        Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
          ((k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove x) :=
    (Fin.cast_injective _).comp Fin.succAbove_right_injective
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hinj.ne hij]

private lemma psiPos_symmRatio {p : ℕ} (gx gv : Fin p → ℝ) (α : Fin p) :
    psiPos gx gv (symmRatio p) (symmRatio p) α =
      -(Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv α) := by
  rw [psiPos_def, psiZero_def, symmRatio_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat, map_mul]
  rw [show (-(1 : ℂ) / 2) = -(2⁻¹ : ℂ) by norm_num, map_neg]
  ring

private lemma psiNeg_symmRatio {p : ℕ} (gx gv : Fin p → ℝ) (α : Fin p) :
    psiNeg gx gv (symmRatio p) (symmRatio p) α =
      -(Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv α) := by
  rw [psiNeg_def, psiZero_def, symmRatio_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat, map_mul]
  rw [show (-(1 : ℂ) / 2) = -(2⁻¹ : ℂ) by norm_num, map_neg]
  ring

private lemma twistedShift_one_apply {p : ℕ} [NeZero p] (α β : Fin p) :
    Matrix.twistedShift p (1 : ℂ[X]) α β = if α = β + 1 then 1 else 0 := by
  have hp := NeZero.pos p
  have hiff : (α : ℕ) = (β : ℕ) + 1 ∨ (α : ℕ) = 0 ∧ (β : ℕ) + 1 = p ↔ α = β + 1 := by
    rw [Fin.ext_iff, Fin.val_add]
    have hα := α.isLt
    have hβ := β.isLt
    rcases eq_or_ne p 1 with rfl | hp1
    · omega
    · have h1val : ((1 : Fin p) : ℕ) = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [h1val]
      by_cases hlt : (β : ℕ) + 1 < p
      · rw [Nat.mod_eq_of_lt hlt]; constructor <;> intro <;> omega
      · have heq : (β : ℕ) + 1 = p := by omega
        rw [heq, Nat.mod_self]; constructor <;> intro <;> omega
  rw [Matrix.twistedShift_apply]
  by_cases h : α = β + 1
  · rcases hiff.mpr h with h1 | ⟨h1, h2⟩
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne),
        ite_eq_left_iff.mpr (fun hne ↦ absurd h1 hne)]
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun heq ↦ by rw [h1] at heq; omega),
        ite_eq_left_iff.mpr (fun hne ↦ absurd ⟨h1, h2⟩ hne)]
  · have hnot := not_or.mp (mt hiff.mp h)
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hnot.1),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq (fun ⟨ha, hb⟩ ↦ hnot.2 ⟨ha, hb⟩)),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]

private lemma reducedPencilPoly_zero_sub_diag_apply {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (α β : Fin p) :
    ((reducedPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0 -
        diagonal (fun _ ↦ (Polynomial.X ^ 2 : ℂ[X]))) : Matrix (Fin p) (Fin p) ℂ[X]) α β =
      (if α = β then psiZero gx gv α else 0) +
        (if β = α + 1 then -(Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv α) else 0) +
        (if α = β + 1 then -(Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv α) else 0) := by
  rw [Matrix.sub_apply, reducedPencilPoly_def]
  simp only [Matrix.add_apply, diagonal_apply, diagonal_mul, Matrix.transpose_apply,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one, twistedShift_one_apply,
    psiPos_symmRatio, psiNeg_symmRatio]
  by_cases h0 : α = β
  · simp [h0]
    ring
  · simp [h0]

private def succAboveSkip {p : ℕ} [NeZero p] (k : Fin p) (i : Fin (p - 1)) : Fin p :=
  Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
    ((k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove i)

private lemma succAboveSkip_ne {p : ℕ} [NeZero p] (k : Fin p) (i : Fin (p - 1)) :
    succAboveSkip k i ≠ k := by
  intro hi
  have hcast_k :
      Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
        (k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm) = k :=
    Fin.cast_cast _ _
  exact Fin.succAbove_ne _ i ((Fin.cast_injective _).eq_iff.mp (hi.trans hcast_k.symm))

private lemma succAboveSkip_val {p : ℕ} [NeZero p] (k : Fin p) (i : Fin (p - 1)) :
    (succAboveSkip k i : ℕ) = if (i : ℕ) < (k : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  simp only [succAboveSkip, Fin.val_cast, Fin.succAbove]
  have hlt_iff :
      i.castSucc < k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm ↔
        (i : ℕ) < (k : ℕ) := by
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_cast]
  by_cases hlt : (i : ℕ) < (k : ℕ)
  · simp only [hlt_iff.mpr hlt, ↓reduceIte, hlt, Fin.val_castSucc]
  · simp only [hlt_iff.not.mpr hlt, ↓reduceIte, hlt, Fin.val_succ]

private def cyclicSkip {p : ℕ} [NeZero p] (k : Fin p) (i : Fin (p - 1)) : Fin p :=
  k + ⟨(i : ℕ) + 1, by
    have hp_pos := NeZero.pos p
    have hi := i.isLt
    omega⟩

private lemma cyclicSkip_eq_add_ofNat {p : ℕ} [NeZero p] (hp : 2 ≤ p) (k : Fin p)
    (i : Fin (p - 1)) :
    cyclicSkip k i = k + Fin.ofNat p ((i : ℕ) + 1) := by
  apply Fin.ext
  dsimp only [cyclicSkip]
  rw [Fin.val_add, Fin.val_add, Fin.val_ofNat]
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < p)]

private lemma cyclicSkip_ne {p : ℕ} [NeZero p] (hp : 2 ≤ p) (k : Fin p) (i : Fin (p - 1)) :
    cyclicSkip k i ≠ k := by
  intro hi
  have h0 : (⟨(i : ℕ) + 1, by omega⟩ : Fin p) = 0 := by simp [cyclicSkip] at hi
  have hval := congrArg Fin.val h0
  simp at hval

private lemma cyclicSkip_inj {p : ℕ} [NeZero p] (k : Fin p) :
    Function.Injective (cyclicSkip k) := by
  intro i j hij
  have h0 : (⟨(i : ℕ) + 1, by
      have hp_pos := NeZero.pos p; have hi := i.isLt; omega⟩ : Fin p) =
      ⟨(j : ℕ) + 1, by have hp_pos := NeZero.pos p; have hj := j.isLt; omega⟩ :=
    add_left_cancel hij
  exact Fin.ext (by have := congrArg Fin.val h0; simp at this; omega)

private lemma cyclicSkip_succ_iff {p : ℕ} [NeZero p] (hp : 2 ≤ p) (k : Fin p)
    (i j : Fin (p - 1)) :
    cyclicSkip k j = cyclicSkip k i + 1 ↔ (i : ℕ) + 1 = (j : ℕ) := by
  have h1val : ((1 : Fin p) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    have h' : (⟨(j : ℕ) + 1, by omega⟩ : Fin p) = ⟨(i : ℕ) + 1, by omega⟩ + 1 :=
      add_left_cancel (a := k) (by simpa [cyclicSkip, add_assoc] using h)
    have hv := congrArg Fin.val h'
    rw [Fin.val_add, h1val] at hv
    dsimp at hv
    by_cases hlt : (i : ℕ) + 1 + 1 < p
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : (i : ℕ) + 1 + 1 = p := by omega
      rw [heq, Nat.mod_self] at hv; omega
  · intro h
    have hlt : (i : ℕ) + 1 + 1 < p := by omega
    have h' : (⟨(j : ℕ) + 1, by omega⟩ : Fin p) = ⟨(i : ℕ) + 1, by omega⟩ + 1 := by
      apply Fin.ext
      rw [Fin.val_add, h1val]
      dsimp
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simpa [cyclicSkip, add_assoc] using congrArg (k + ·) h'

private def cyclicSkipEquiv {p : ℕ} [NeZero p] (hp : 2 ≤ p) (k : Fin p) :
    Fin (p - 1) ≃ {α : Fin p // α ≠ k} :=
  { toFun := fun i ↦ ⟨cyclicSkip k i, cyclicSkip_ne hp k i⟩
    invFun := fun α ↦ ⟨((α.1 - k : Fin p) : ℕ) - 1, by
      have hd : α.1 - k ≠ 0 := fun h ↦ α.2 (sub_eq_zero.mp h)
      have hd_pos : 0 < ((α.1 - k : Fin p) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hd)
      have hd_lt := (α.1 - k : Fin p).isLt
      omega⟩
    left_inv := fun i ↦ by
      apply Fin.ext
      have hsub : cyclicSkip k i - k = ⟨(i : ℕ) + 1, by omega⟩ := by simp [cyclicSkip]
      simp [hsub]
    right_inv := fun α ↦ by
      apply Subtype.ext
      have hd : α.1 - k ≠ 0 := fun h ↦ α.2 (sub_eq_zero.mp h)
      have hd_pos : 0 < ((α.1 - k : Fin p) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hd)
      have hd_lt := (α.1 - k : Fin p).isLt
      have hcast : (⟨(((α.1 - k : Fin p) : ℕ) - 1) + 1, by omega⟩ : Fin p) = α.1 - k := by
        apply Fin.ext; dsimp; omega
      simp only [cyclicSkip, hcast]
      exact add_sub_cancel k α.1 }

private def succAboveSkipEquiv {p : ℕ} [NeZero p] (k : Fin p) :
    Fin (p - 1) ≃ {α : Fin p // α ≠ k} :=
  { toFun := fun i ↦ ⟨succAboveSkip k i, succAboveSkip_ne k i⟩
    invFun := fun α ↦ ⟨if (α.1 : ℕ) < (k : ℕ) then (α.1 : ℕ) else (α.1 : ℕ) - 1, by
      have hα := α.1.isLt
      have hne : (α.1 : ℕ) ≠ (k : ℕ) := fun h ↦ α.2 (Fin.ext h)
      split_ifs <;> omega⟩
    left_inv := fun i ↦ by
      apply Fin.ext
      dsimp only
      rw [succAboveSkip_val k i]
      split_ifs <;> omega
    right_inv := fun α ↦ by
      apply Subtype.ext
      apply Fin.ext
      have hne : (α.1 : ℕ) ≠ (k : ℕ) := fun h ↦ α.2 (Fin.ext h)
      dsimp only
      rw [succAboveSkip_val]
      dsimp only
      split_ifs <;> omega }

private lemma submatrix_symmZeroAccelMinor_eq_tridiagonalContinuant {p : ℕ} [NeZero p]
    (hp : 2 ≤ p) (gx gv : Fin p → ℝ) (k : Fin p) :
    let e : Fin (p - 1) ≃ Fin (p - 1) := (cyclicSkipEquiv hp k).trans (succAboveSkipEquiv k).symm
    let c : ℕ → ℂ[X] := fun i ↦ Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv (k + Fin.ofNat p (i + 1))
    (symmZeroAccelMinor gx gv k).submatrix e e = tridiagonalContinuant ℂ[X] c c (p - 1) := by
  intro e c
  have he_eq : ∀ i : Fin (p - 1), succAboveSkip k (e i) = cyclicSkip k i := fun i ↦ by
    simpa [e, succAboveSkipEquiv, cyclicSkipEquiv] using
      congrArg Subtype.val ((succAboveSkipEquiv k).apply_symm_apply (cyclicSkipEquiv hp k i))
  have hc_eq : ∀ i : Fin (p - 1),
      c i = Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv (cyclicSkip k i) := fun i ↦ by
    dsimp only [c]
    rw [cyclicSkip_eq_add_ofNat hp k i]
  refine Matrix.ext fun i j ↦ ?_
  have hinc_eq : ∀ x : Fin (p - 1),
      Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p)))
        ((k.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos p))).symm).succAbove x) =
        succAboveSkip k x := fun _ ↦ rfl
  rw [Matrix.submatrix_apply, symmZeroAccelMinor_apply, hinc_eq (e i), hinc_eq (e j)]
  have hsub_eq :
      reducedPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0
          (succAboveSkip k (e i)) (succAboveSkip k (e j)) -
        (if e i = e j then (Polynomial.X ^ 2 : ℂ[X]) else 0) =
      ((reducedPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0 -
          diagonal (fun _ ↦ (Polynomial.X ^ 2 : ℂ[X]))) :
        Matrix (Fin p) (Fin p) ℂ[X]) (succAboveSkip k (e i)) (succAboveSkip k (e j)) := by
    rw [Matrix.sub_apply, diagonal_apply]
    by_cases hij : e i = e j
    · rw [hij]; simp
    · have hne : succAboveSkip k (e i) ≠ succAboveSkip k (e j) :=
        ((Fin.cast_injective _).comp Fin.succAbove_right_injective).ne hij
      simp [hij, hne]
  rw [hsub_eq, he_eq i, he_eq j, reducedPencilPoly_zero_sub_diag_apply, tridiagonalContinuant_apply]
  have h0 : (cyclicSkip k i = cyclicSkip k j) ↔ (i : ℕ) = (j : ℕ) :=
    ⟨fun h ↦ congrArg Fin.val (cyclicSkip_inj k h), fun h ↦ by rw [Fin.ext h]⟩
  have h1 : (cyclicSkip k j = cyclicSkip k i + 1) ↔ (i : ℕ) + 1 = (j : ℕ) :=
    cyclicSkip_succ_iff hp k i j
  have h2 : (cyclicSkip k i = cyclicSkip k j + 1) ↔ (i : ℕ) = (j : ℕ) + 1 :=
    (cyclicSkip_succ_iff hp k j i).trans eq_comm
  by_cases hij0 : (i : ℕ) = (j : ℕ)
  · have hij1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    have hij2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h0.mpr hij0) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) hij1),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h2.mp h) hij2),
      ite_eq_left_iff.mpr (fun h ↦ absurd hij0 h), hc_eq i]
    have hC2 : Polynomial.C (2⁻¹ : ℂ) + Polynomial.C (2⁻¹ : ℂ) = 1 := by
      rw [← map_add]; norm_num
    linear_combination -psiZero gx gv (cyclicSkip k i) * hC2
  · by_cases hij1 : (i : ℕ) + 1 = (j : ℕ)
    · have hij2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.mp h) hij0),
        ite_eq_left_iff.mpr (fun h ↦ absurd (h1.mpr hij1) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd (h2.mp h) hij2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij1 h), hc_eq i]
      ring
    · by_cases hij2 : (i : ℕ) = (j : ℕ) + 1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.mp h) hij0),
          ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) hij1),
          ite_eq_left_iff.mpr (fun h ↦ absurd (h2.mpr hij2) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hij2 h),
          show c ((j : ℕ) + 1) = c i from congrArg c hij2.symm, hc_eq i]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.mp h) hij0),
          ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) hij1),
          ite_eq_right_iff.mpr (fun h ↦ absurd (h2.mp h) hij2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij2)]
        ring

/-- Determinant of the `(p - 1) × (p - 1)` symmetric zero-acceleration principal minor
`symmZeroAccelMinor gx gv k`: equals `p * 2⁻¹ ^ (p - 1) * ∏ α ≠ k, psiZero gx gv α`. -/
theorem det_symmZeroAccelMinor {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (k : Fin p) :
    (symmZeroAccelMinor gx gv k).det =
      (p : ℂ[X]) * (Polynomial.C (2⁻¹ : ℂ)) ^ (p - 1) *
        ∏ α ∈ Finset.univ.erase k, psiZero gx gv α := by
  have hp_pos : 0 < p := NeZero.pos p
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_pos) with hp1 | hp2
  · obtain rfl : p = 1 := hp1.symm
    have h_univ : (Finset.univ : Finset (Fin 1)).erase k = ∅ := by
      ext α
      simp [Subsingleton.elim α k]
    rw [@Matrix.det_isEmpty (Fin (1 - 1)) _ _ ℂ[X] _ ⟨fun i ↦ absurd i.isLt (by omega)⟩ _,
      h_univ, Finset.prod_empty, Nat.sub_self, pow_zero]
    simp
  · let e : Fin (p - 1) ≃ Fin (p - 1) := (cyclicSkipEquiv hp2 k).trans (succAboveSkipEquiv k).symm
    let c : ℕ → ℂ[X] := fun i ↦ Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv (k + Fin.ofNat p (i + 1))
    have hc_eq : ∀ i : Fin (p - 1),
        c i = Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv (cyclicSkip k i) := fun i ↦ by
      dsimp only [c]
      rw [cyclicSkip_eq_add_ofNat hp2 k i]
    have hdet_eq :
        (symmZeroAccelMinor gx gv k).det = (tridiagonalContinuant ℂ[X] c c (p - 1)).det := by
      rw [← Matrix.det_submatrix_equiv_self e (symmZeroAccelMinor gx gv k),
        submatrix_symmZeroAccelMinor_eq_tridiagonalContinuant hp2 gx gv k]
    rw [hdet_eq, det_tridiagonalContinuant, Nat.sub_add_cancel (Nat.succ_le_of_lt hp_pos)]
    have hterm : ∀ r ∈ Finset.range p,
        (∏ i ∈ Finset.range r, c i) * ∏ i ∈ Finset.Ico r (p - 1), c i =
          ∏ i ∈ Finset.range (p - 1), c i := fun r hr ↦
      Finset.prod_range_mul_prod_Ico c (Nat.le_pred_of_lt (Finset.mem_range.mp hr))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsplit :
        ∏ i ∈ Finset.range (p - 1), c i =
          (Polynomial.C (2⁻¹ : ℂ)) ^ (p - 1) *
            ∏ i : Fin (p - 1), psiZero gx gv (cyclicSkip k i) := by
      calc
        ∏ i ∈ Finset.range (p - 1), c i
            = ∏ i : Fin (p - 1), c i := (Fin.prod_univ_eq_prod_range c (p - 1)).symm
        _ = ∏ i : Fin (p - 1), Polynomial.C (2⁻¹ : ℂ) * psiZero gx gv (cyclicSkip k i) :=
              Finset.prod_congr rfl fun i _ ↦ hc_eq i
        _ = (∏ _i : Fin (p - 1), Polynomial.C (2⁻¹ : ℂ)) *
              ∏ i : Fin (p - 1), psiZero gx gv (cyclicSkip k i) := Finset.prod_mul_distrib
        _ = (Polynomial.C (2⁻¹ : ℂ)) ^ (p - 1) *
              ∏ i : Fin (p - 1), psiZero gx gv (cyclicSkip k i) := by simp
    rw [hsplit, ← mul_assoc]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ cyclicSkip k i) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i _; exact Finset.mem_erase.mpr ⟨cyclicSkip_ne hp2 k i, Finset.mem_univ _⟩
    · intro i _ j _ hij; exact cyclicSkip_inj k hij
    · intro α hα
      have hne : α ≠ k := (Finset.mem_erase.mp hα).1
      exact ⟨(cyclicSkipEquiv hp2 k).symm ⟨α, hne⟩, Finset.mem_univ _,
        congrArg Subtype.val ((cyclicSkipEquiv hp2 k).apply_symm_apply ⟨α, hne⟩)⟩

end ZeroAccelMinor

/-! ### 4. Symmetric Taylor Coefficients (`a_{mk}`, `a_{02}`, `a_{12}`, `a_{20}`, `a_{30}`) -/

section TaylorCoefficients

/-- Empirical average `(∑ α, f α) / p` across the `p` agent types. -/
noncomputable def agentAvg {p : ℕ} (f : Fin p → ℝ) : ℝ := (∑ α : Fin p, f α) / p

/-- Definitional expansion of `Papers.arxiv_2102_09020.agentAvg`. -/
theorem agentAvg_def {p : ℕ} (f : Fin p → ℝ) :
    agentAvg f = (∑ α : Fin p, f α) / p := by rfl

@[simp]
theorem agentAvg_const {p : ℕ} [NeZero p] (c : ℝ) :
    agentAvg (fun _ : Fin p ↦ c) = c := by
  rw [agentAvg_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (NeZero.ne p))]

/-- The `(m, k)`-th Taylor coefficient `a_{mk}` of `charPolyPhi` at `φ = 0` in the symmetric
coupling regime `symmRatio p`. -/
noncomputable def symmCharPolyCoeffTaylor {p : ℕ} (gx gv : Fin p → ℝ) (m k : ℕ) : ℂ :=
  charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) m k

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmCharPolyCoeffTaylor`. -/
theorem symmCharPolyCoeffTaylor_def {p : ℕ} (gx gv : Fin p → ℝ) (m k : ℕ) :
    symmCharPolyCoeffTaylor gx gv m k =
      charPolyCoeffTaylor gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) m k := by
  rfl

@[simp, grind =]
theorem symmCharPolyCoeffTaylor_zero {p : ℕ} (gx gv : Fin p → ℝ) (m : ℕ) :
    symmCharPolyCoeffTaylor gx gv m 0 =
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0).coeff m := by
  rw [symmCharPolyCoeffTaylor_def, charPolyCoeffTaylor_def]
  simp

private lemma coeff_zero_finset_prod {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) :
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, Polynomial.mul_coeff_zero, ih]

private lemma coeff_one_finset_prod {ι R : Type*} [DecidableEq ι] [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) :
    (∏ i ∈ s, f i).coeff 1 =
      ∑ k ∈ s, (f k).coeff 1 * ∏ j ∈ s.erase k, (f j).coeff 0 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert k s hks ih =>
    have hcoeff1 : ∀ p q : R[X], (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 :=
      fun p q ↦ by
        rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
        simp
    rw [Finset.prod_insert hks, hcoeff1, ih, coeff_zero_finset_prod,
      Finset.sum_insert hks, Finset.erase_insert hks, Finset.mul_sum]
    have hrest :
        (∑ i ∈ s, (f k).coeff 0 * ((f i).coeff 1 * ∏ j ∈ s.erase i, (f j).coeff 0)) =
          ∑ i ∈ s, (f i).coeff 1 * ∏ j ∈ (insert k s).erase i, (f j).coeff 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : k ≠ i := fun h ↦ hks (h.symm ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert fun hmem ↦ hks (Finset.mem_of_mem_erase hmem)]
      ring
    rw [hrest]
    ring

private lemma prod_psiPos_symmRatio {p : ℕ} (gx gv : Fin p → ℝ) :
    (∏ α : Fin p, psiPos gx gv (symmRatio p) (symmRatio p) α) =
      Polynomial.C ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p) * ∏ α : Fin p, psiZero gx gv α := by
  simp_rw [psiPos_symmRatio, show ∀ a : ℂ[X], -(Polynomial.C (2⁻¹ : ℂ) * a) =
      Polynomial.C (-(2⁻¹ : ℂ)) * a from fun a ↦ by rw [map_neg]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [← map_pow, neg_pow (2⁻¹ : ℂ) p]

private lemma prod_psiNeg_symmRatio {p : ℕ} (gx gv : Fin p → ℝ) :
    (∏ α : Fin p, psiNeg gx gv (symmRatio p) (symmRatio p) α) =
      Polynomial.C ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p) * ∏ α : Fin p, psiZero gx gv α := by
  simp_rw [psiNeg_symmRatio, show ∀ a : ℂ[X], -(Polynomial.C (2⁻¹ : ℂ) * a) =
      Polynomial.C (-(2⁻¹ : ℂ)) * a from fun a ↦ by rw [map_neg]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [← map_pow, neg_pow (2⁻¹ : ℂ) p]

/-- Every odd-order `φ`-Taylor coefficient `a_{mk}` (`k` odd) vanishes under symmetric couplings
`symmRatio p`. -/
theorem symmCharPolyCoeffTaylor_eq_zero_of_odd {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (m : ℕ)
    {k : ℕ} (hk : Odd k) : symmCharPolyCoeffTaylor gx gv m k = 0 := by
  obtain ⟨r, rfl⟩ := hk
  have hk1 : 1 ≤ 2 * r + 1 := by omega
  rw [symmCharPolyCoeffTaylor_def, charPolyCoeffTaylor_eq gx gv _ _ _ _ m hk1,
    prod_psiPos_symmRatio, prod_psiNeg_symmRatio]
  have hpow : Complex.I ^ (2 * r + 1) + (-Complex.I) ^ (2 * r + 1) = 0 := by
    rw [pow_succ, pow_succ, pow_mul, pow_mul, Complex.I_sq, neg_sq, Complex.I_sq]
    ring
  linear_combination ((2 * r + 1).factorial : ℂ)⁻¹ * (-1 : ℂ) ^ (p + 1) *
    (Polynomial.C ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p) * ∏ α : Fin p, psiZero gx gv α).coeff m * hpow

private lemma symmCharPolyCoeffTaylor_two_eq {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (m : ℕ) :
    symmCharPolyCoeffTaylor gx gv m 2 =
      (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, psiZero gx gv α).coeff m := by
  rw [symmCharPolyCoeffTaylor_def, charPolyCoeffTaylor_eq gx gv _ _ _ _ m (by decide : 1 ≤ 2),
    prod_psiPos_symmRatio, prod_psiNeg_symmRatio, Polynomial.coeff_C_mul]
  have hsign : (-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ p = -1 := by
    calc
      (-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ p
          = -((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) := by rw [pow_succ]; ring
      _ = -((-1 : ℂ) ^ (2 * p)) := by rw [← pow_add, two_mul]
      _ = -1 := by rw [pow_mul, neg_one_sq, one_pow]
  calc
    ((Nat.factorial 2 : ℂ)⁻¹) *
        ((-1 : ℂ) ^ (p + 1) * Complex.I ^ 2 *
            ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, psiZero gx gv α).coeff m) +
          (-1 : ℂ) ^ (p + 1) * (-Complex.I) ^ 2 *
            ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, psiZero gx gv α).coeff m))
        = (2⁻¹ : ℂ) * ((-2 : ℂ) * ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ p) *
            ((2⁻¹ : ℂ) ^ p * (∏ α : Fin p, psiZero gx gv α).coeff m)) := by
              rw [neg_sq, Complex.I_sq, show (Nat.factorial 2 : ℂ) = 2 by norm_num]
              ring
    _ = (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, psiZero gx gv α).coeff m := by
          rw [hsign]
          ring

/-- Constant-in-`ν` second-order `φ`-Taylor coefficient `a_{02} = 2^{-p} ∏ α, g_x^{(α)}`. -/
theorem symmCharPolyCoeffTaylor_zero_two {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) :
    symmCharPolyCoeffTaylor gx gv 0 2 = (2⁻¹ : ℂ) ^ p * ∏ α : Fin p, (gx α : ℂ) := by
  rw [symmCharPolyCoeffTaylor_two_eq, coeff_zero_finset_prod]
  simp_rw [Polynomial.coeff_zero_eq_eval_zero, eval_psiZero, mul_zero, zero_add]

/-- Linear-in-`ν` second-order `φ`-Taylor coefficient `a_{12}` in division-free erased-product
form. -/
theorem symmCharPolyCoeffTaylor_one_two_eq_sum_erase {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) :
    symmCharPolyCoeffTaylor gx gv 1 2 =
      (2⁻¹ : ℂ) ^ p * ∑ k : Fin p, (gv k : ℂ) * ∏ j ∈ Finset.univ.erase k, (gx j : ℂ) := by
  rw [symmCharPolyCoeffTaylor_two_eq, coeff_one_finset_prod]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (psiZero gx gv k).coeff 1 = (gv k : ℂ) := by
    rw [psiZero_def]; simp
  have h0 : ∀ j : Fin p, (psiZero gx gv j).coeff 0 = (gx j : ℂ) := fun j ↦ by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_psiZero, mul_zero, zero_add]
  simp_rw [h1, h0]

/-- Linear-in-`ν` second-order `φ`-Taylor coefficient
`a_{12} = 2^{-p} (∏ j, g_x^{(j)}) ∑ k, g_v^{(k)} / g_x^{(k)}` when every `g_x^{(α)} ≠ 0`. -/
theorem symmCharPolyCoeffTaylor_one_two {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, gx α ≠ 0) :
    symmCharPolyCoeffTaylor gx gv 1 2 =
      (2⁻¹ : ℂ) ^ p * (∏ j : Fin p, (gx j : ℂ)) * ∑ k : Fin p, (gv k : ℂ) / (gx k : ℂ) := by
  rw [symmCharPolyCoeffTaylor_one_two_eq_sum_erase, mul_assoc ((2⁻¹ : ℂ) ^ p)]
  congr 1
  rw [Finset.mul_sum Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (gx k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgx k)
  have hprod :
      ∏ j : Fin p, (gx j : ℂ) = (gx k : ℂ) * ∏ j ∈ Finset.univ.erase k, (gx j : ℂ) :=
    (Finset.mul_prod_erase Finset.univ (fun j : Fin p ↦ (gx j : ℂ)) (Finset.mem_univ k)).symm
  rw [hprod]
  field_simp [hne]

private lemma det_submatrix_zeroAccelPencilPoly_symm {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (k : Fin p) :
    ((zeroAccelPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0).submatrix
        (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).det =
      (symmZeroAccelMinor gx gv k).det := by
  have hsub :
      symmZeroAccelMinor gx gv k =
        ((zeroAccelPencilPoly gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p)
            0).submatrix (Subtype.val : {α : Fin p // α ≠ k} → Fin p) Subtype.val).submatrix
          (succAboveSkipEquiv k) (succAboveSkipEquiv k) := by
    ext i j
    rw [symmZeroAccelMinor_def, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply, zeroAccelPencilPoly_def]
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self (succAboveSkipEquiv k)]

private lemma coeff_symmZeroAccelMinor_det {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) (k : Fin p)
    (m : ℕ) :
    (symmZeroAccelMinor gx gv k).det.coeff m =
      (p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1) *
        (∏ α ∈ Finset.univ.erase k, psiZero gx gv α).coeff m := by
  rw [det_symmZeroAccelMinor,
    show (p : ℂ[X]) * (Polynomial.C (2⁻¹ : ℂ)) ^ (p - 1) =
      Polynomial.C ((p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1)) by
        rw [← map_natCast Polynomial.C p, ← map_pow, ← map_mul],
    Polynomial.coeff_C_mul]

/-- Quadratic-in-`ν` zero-mode Taylor coefficient `a_{20}` in division-free erased-product form. -/
theorem symmCharPolyCoeffTaylor_two_zero_eq_sum_erase {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) :
    symmCharPolyCoeffTaylor gx gv 2 0 =
      (p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1) * ∑ k : Fin p, ∏ α ∈ Finset.univ.erase k, (gx α : ℂ) := by
  rw [symmCharPolyCoeffTaylor_zero,
    coeff_two_charPolyPhi_zero gx gv _ _ _ _ (symmRatio_rowSum p) (symmRatio_rowSum p),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [det_submatrix_zeroAccelPencilPoly_symm, coeff_symmZeroAccelMinor_det, coeff_zero_finset_prod]
  simp_rw [Polynomial.coeff_zero_eq_eval_zero, eval_psiZero, mul_zero, zero_add]

/-- Quadratic-in-`ν` zero-mode Taylor coefficient
`a_{20} = (p / 2^{p-1}) (∏ α, g_x^{(α)}) ∑ k, 1 / g_x^{(k)}` when every `g_x^{(α)} ≠ 0`. -/
theorem symmCharPolyCoeffTaylor_two_zero {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, gx α ≠ 0) :
    symmCharPolyCoeffTaylor gx gv 2 0 =
      (p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1) * (∏ α : Fin p, (gx α : ℂ)) *
        ∑ k : Fin p, (1 : ℂ) / (gx k : ℂ) := by
  rw [symmCharPolyCoeffTaylor_two_zero_eq_sum_erase,
    mul_assoc ((p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1))]
  congr 1
  rw [Finset.mul_sum Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (gx k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgx k)
  have hprod :
      ∏ α : Fin p, (gx α : ℂ) = (gx k : ℂ) * ∏ α ∈ Finset.univ.erase k, (gx α : ℂ) :=
    (Finset.mul_prod_erase Finset.univ (fun α : Fin p ↦ (gx α : ℂ)) (Finset.mem_univ k)).symm
  rw [hprod]
  field_simp [hne]

/-- Average form of `a_{20}`:
`a_{20} = (p^2 / 2^{p-1}) (∏ α, g_x^{(α)}) Avg(1 / g_x^{(k)})` when every `g_x^{(α)} ≠ 0`. -/
theorem symmCharPolyCoeffTaylor_two_zero_avg {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, gx α ≠ 0) :
    symmCharPolyCoeffTaylor gx gv 2 0 =
      (p : ℂ) ^ 2 * (2⁻¹ : ℂ) ^ (p - 1) * (∏ α : Fin p, (gx α : ℂ)) *
        ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) := by
  rw [symmCharPolyCoeffTaylor_two_zero gx gv hgx, agentAvg_def]
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  push_cast
  field_simp [hpne]

/-- Cubic-in-`ν` zero-mode Taylor coefficient `a_{30}` in division-free erased-product form. -/
theorem symmCharPolyCoeffTaylor_three_zero_eq_sum_erase {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ) :
    symmCharPolyCoeffTaylor gx gv 3 0 =
      (p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1) *
        ∑ k : Fin p, ∑ j ∈ Finset.univ.erase k,
          (gv j : ℂ) * ∏ α ∈ (Finset.univ.erase k).erase j, (gx α : ℂ) := by
  rw [symmCharPolyCoeffTaylor_zero,
    coeff_three_charPolyPhi_zero gx gv _ _ _ _ (symmRatio_rowSum p) (symmRatio_rowSum p),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [det_submatrix_zeroAccelPencilPoly_symm, coeff_symmZeroAccelMinor_det, coeff_one_finset_prod]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (psiZero gx gv j).coeff 1 = (gv j : ℂ) := by
    rw [psiZero_def]; simp
  have h0 : ∀ α : Fin p, (psiZero gx gv α).coeff 0 = (gx α : ℂ) := fun α ↦ by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_psiZero, mul_zero, zero_add]
  simp_rw [h1, h0]

/-- Cubic-in-`ν` zero-mode Taylor coefficient `a_{30}` in off-diagonal sum form when every
`g_x^{(α)} ≠ 0`. -/
theorem symmCharPolyCoeffTaylor_three_zero_offDiag {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, gx α ≠ 0) :
    symmCharPolyCoeffTaylor gx gv 3 0 =
      (2 * (p : ℂ)) * (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, (gx α : ℂ)) *
        ∑ k : Fin p, ∑ j ∈ Finset.univ.erase k, (gv j : ℂ) / ((gx k : ℂ) * (gx j : ℂ)) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hpow : (2⁻¹ : ℂ) ^ p = (2⁻¹ : ℂ) ^ (p - 1) * (2⁻¹ : ℂ) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  have h2p : (2 * (p : ℂ)) * (2⁻¹ : ℂ) ^ p = (p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1) := by
    rw [hpow]
    ring
  rw [symmCharPolyCoeffTaylor_three_zero_eq_sum_erase, h2p,
    mul_assoc ((p : ℂ) * (2⁻¹ : ℂ) ^ (p - 1))]
  congr 1
  rw [Finset.mul_sum Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne_k : (gx k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgx k)
  have hne_j : (gx j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgx j)
  have hprod :
      ∏ α : Fin p, (gx α : ℂ) =
        (gx k : ℂ) * ((gx j : ℂ) * ∏ α ∈ (Finset.univ.erase k).erase j, (gx α : ℂ)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun α : Fin p ↦ (gx α : ℂ)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) (fun α : Fin p ↦ (gx α : ℂ)) hj]
  rw [hprod]
  field_simp [hne_k, hne_j]

/-- Cubic-in-`ν` zero-mode Taylor coefficient
`a_{30} = (2p / 2^p) (∏ α, g_x^{(α)}) (∑ k, 1/g_x^{(k)} ∑ j, g_v^{(j)}/g_x^{(j)} - ...)`
when every `g_x^{(α)} ≠ 0`. -/
theorem symmCharPolyCoeffTaylor_three_zero {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, gx α ≠ 0) :
    symmCharPolyCoeffTaylor gx gv 3 0 =
      (2 * (p : ℂ)) * (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, (gx α : ℂ)) *
        ((∑ k : Fin p, (1 : ℂ) / (gx k : ℂ)) * (∑ j : Fin p, (gv j : ℂ) / (gx j : ℂ)) -
          ∑ k : Fin p, (gv k : ℂ) / ((gx k : ℂ) * (gx k : ℂ))) := by
  rw [symmCharPolyCoeffTaylor_three_zero_offDiag gx gv hgx]
  congr 1
  have hinner (k : Fin p) :
      (∑ j ∈ Finset.univ.erase k, (gv j : ℂ) / ((gx k : ℂ) * (gx j : ℂ))) =
        ((1 : ℂ) / (gx k : ℂ)) * (∑ j : Fin p, (gv j : ℂ) / (gx j : ℂ)) -
          (gv k : ℂ) / ((gx k : ℂ) * (gx k : ℂ)) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul]

end TaylorCoefficients

end Papers.arxiv_2102_09020
