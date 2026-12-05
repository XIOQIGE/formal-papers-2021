module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.PhaseSpaceRegions
public import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Hamiltonian Flow, Energy-Shell Compactness, and Ensemble Continuation

This module establishes global forward and backward existence and uniqueness of integral curves of
the three-degree-of-freedom double proton transfer (DPT) Hamiltonian vector field `vectorField3D`
under standard Lean axioms.

## Main declarations

- `continuous_ham3DVec`, `isClosed_ham3DVec_sublevel`, `isCompact_ham3DVec_sublevel`,
  `isCompact_energyShell_image`: coercivity, closedness, and compactness of energy sublevels and
  energy shells in `Fin 6 → ℝ` for admissible parameters.
- `contDiff_vectorField3DVec`, `ham3DVecFDeriv`, `hasFDerivAt_ham3DVec`,
  `ham3DVecFDeriv_vectorField3DVec`: global `C¹` regularity of `vectorField3DVec` and exact
  orthogonality of `dH` along the Hamiltonian vector field for symmetric masses.
- `existsUnique_globalForward_vectorField3D`: global forward existence and uniqueness on `[0, ∞)`
  via `ODE.existsUnique_globalForward_of_lyapunov_compactSublevel`.
- `existsUnique_global_vectorField3D`: global two-sided existence and uniqueness on `ℝ` via
  momentum-negation time-reversal gluing.
- `existsUnique_trajectory_of_inSaddleEnsemble`, `existsUnique_trajectory_of_poincareSectionPlus`:
  global trajectory specializations for the index-2 saddle ensemble and the Poincaré section
  `Σ_{X_s P_s}^+`.

## Source correspondence

- `manuscript.tex`, Section 2 (`sec:modham`, Eq. `massscaledham3D`),
  Section 3.1 (`subsect:compdetails`), Section 3.3 (`subsect:LD_delaytime`, Eq.
  `eqn:2dsection_3dof`), and Appendix B (`jacobian_vf`, Eq. `eqn:massscaled_vf3dof`).
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

open scoped Topology

/-! ### Coordinate Helpers for `phasePointEquiv` and `vectorField3DVec` -/

private theorem phasePointEquiv_symm_Xs (v : Fin 6 → ℝ) :
    (phasePointEquiv.symm v).Xs = v 0 := by
  rw [← phasePointEquiv_apply_zero, phasePointEquiv.apply_symm_apply]

private theorem phasePointEquiv_symm_Xa (v : Fin 6 → ℝ) :
    (phasePointEquiv.symm v).Xa = v 1 := by
  rw [← phasePointEquiv_apply_one, phasePointEquiv.apply_symm_apply]

private theorem phasePointEquiv_symm_Y (v : Fin 6 → ℝ) :
    (phasePointEquiv.symm v).Y = v 2 := by
  rw [← phasePointEquiv_apply_two, phasePointEquiv.apply_symm_apply]

private theorem phasePointEquiv_symm_Ps (v : Fin 6 → ℝ) :
    (phasePointEquiv.symm v).Ps = v 3 := by
  rw [← phasePointEquiv_apply_three, phasePointEquiv.apply_symm_apply]

private theorem phasePointEquiv_symm_Pa (v : Fin 6 → ℝ) :
    (phasePointEquiv.symm v).Pa = v 4 := by
  rw [← phasePointEquiv_apply_four, phasePointEquiv.apply_symm_apply]

private theorem phasePointEquiv_symm_Py (v : Fin 6 → ℝ) :
    (phasePointEquiv.symm v).Py = v 5 := by
  rw [← phasePointEquiv_apply_five, phasePointEquiv.apply_symm_apply]

private theorem vectorField3DVec_apply_zero (p : DptParameters) (v : Fin 6 → ℝ) :
    vectorField3DVec p v 0 = v 3 + (p.massDiff / p.totalMass) * v 4 := by
  rw [vectorField3DVec_def, phasePointEquiv_apply_zero, vectorField3D_Xs,
    phasePointEquiv_symm_Ps, phasePointEquiv_symm_Pa]

private theorem vectorField3DVec_apply_one (p : DptParameters) (v : Fin 6 → ℝ) :
    vectorField3DVec p v 1 = v 4 + (p.massDiff / p.totalMass) * v 3 := by
  rw [vectorField3DVec_def, phasePointEquiv_apply_one, vectorField3D_Xa,
    phasePointEquiv_symm_Ps, phasePointEquiv_symm_Pa]

private theorem vectorField3DVec_apply_two (p : DptParameters) (v : Fin 6 → ℝ) :
    vectorField3DVec p v 2 = v 5 := by
  rw [vectorField3DVec_def, phasePointEquiv_apply_two, vectorField3D_Y,
    phasePointEquiv_symm_Py]

private theorem vectorField3DVec_apply_three (p : DptParameters) (v : Fin 6 → ℝ) :
    vectorField3DVec p v 3 =
      -4 * (p.alphaBarS * (v 0 ^ 3 - v 0 * p.deltaXs ^ 2) + p.rBar * v 0 * v 1 ^ 2) +
        2 * p.lam * v 0 *
          (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) := by
  rw [vectorField3DVec_def, phasePointEquiv_apply_three, vectorField3D_Ps,
    phasePointEquiv_symm_Xs, phasePointEquiv_symm_Xa, phasePointEquiv_symm_Y]

private theorem vectorField3DVec_apply_four (p : DptParameters) (v : Fin 6 → ℝ) :
    vectorField3DVec p v 4 =
      -4 * (p.alphaBarA * (v 1 ^ 3 - v 1 * p.deltaXa ^ 2) + p.rBar * v 1 * v 0 ^ 2) +
        2 * p.lam' * v 1 *
          (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) := by
  rw [vectorField3DVec_def, phasePointEquiv_apply_four, vectorField3D_Pa,
    phasePointEquiv_symm_Xs, phasePointEquiv_symm_Xa, phasePointEquiv_symm_Y]

private theorem vectorField3DVec_apply_five (p : DptParameters) (v : Fin 6 → ℝ) :
    vectorField3DVec p v 5 =
      -p.ωY ^ 2 * (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) := by
  rw [vectorField3DVec_def, phasePointEquiv_apply_five, vectorField3D_Py,
    phasePointEquiv_symm_Xs, phasePointEquiv_symm_Xa, phasePointEquiv_symm_Y]

/-! ### Coercivity and Compactness of Energy Sublevels -/

private theorem abs_le_sq_add_one (x : ℝ) : |x| ≤ x ^ 2 + 1 := by
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

private def energySublevelRadius (p : DptParameters) (E : ℝ) : ℝ :=
  let mE := max (E - p.energyShift) 0
  let bXs := p.deltaXs ^ 2 + (mE / p.alphaBarS + 1)
  let bXa := p.deltaXa ^ 2 + (mE / p.alphaBarA + 1)
  let bY := (2 * mE / p.ωY ^ 2 + 1) + |p.lam / p.ωY ^ 2| * bXs + |p.lam' / p.ωY ^ 2| * bXa
  let bP := 2 * mE + 1
  max (max (bXs + 1) (bXa + 1)) (max bY bP)

private theorem energySublevelRadius_nonneg (p : DptParameters) (E : ℝ) :
    0 ≤ energySublevelRadius p E := by
  dsimp only [energySublevelRadius]
  have hmE : 0 ≤ max (E - p.energyShift) 0 := le_max_right _ _
  have hbP : 0 ≤ 2 * max (E - p.energyShift) 0 + 1 := by linarith
  exact le_trans hbP (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem norm_le_energySublevelRadius_of_ham3D_le {p : DptParameters} (ha : p.IsAdmissible)
    {E : ℝ} {v : Fin 6 → ℝ} (hv : ham3D p (phasePointEquiv.symm v) ≤ E) :
    ‖v‖ ≤ energySublevelRadius p E := by
  let mE : ℝ := max (E - p.energyShift) 0
  let bXs : ℝ := p.deltaXs ^ 2 + (mE / p.alphaBarS + 1)
  let bXa : ℝ := p.deltaXa ^ 2 + (mE / p.alphaBarA + 1)
  let bY : ℝ :=
    (2 * mE / p.ωY ^ 2 + 1) + |p.lam / p.ωY ^ 2| * bXs + |p.lam' / p.ωY ^ 2| * bXa
  let bP : ℝ := 2 * mE + 1
  have hmE_nonneg : 0 ≤ mE := le_max_right _ _
  have hmE_ge : E - p.energyShift ≤ mE := le_max_left _ _
  have hham :
      v 3 ^ 2 / 2 + v 4 ^ 2 / 2 + v 5 ^ 2 / 2 +
        p.alphaBarS * (v 0 ^ 2 - p.deltaXs ^ 2) ^ 2 +
        p.alphaBarA * (v 1 ^ 2 - p.deltaXa ^ 2) ^ 2 +
        2 * p.rBar * v 0 ^ 2 * v 1 ^ 2 +
        p.ωY ^ 2 * (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) ^ 2 / 2 ≤
          mE := by
    rw [ham3D_def, potential3D_def, potential2D_def, phasePointEquiv_symm_Xs,
      phasePointEquiv_symm_Xa, phasePointEquiv_symm_Y, phasePointEquiv_symm_Ps,
      phasePointEquiv_symm_Pa, phasePointEquiv_symm_Py] at hv
    linarith
  have htPs : 0 ≤ v 3 ^ 2 / 2 := by positivity
  have htPa : 0 ≤ v 4 ^ 2 / 2 := by positivity
  have htPy : 0 ≤ v 5 ^ 2 / 2 := by positivity
  have htXs : 0 ≤ p.alphaBarS * (v 0 ^ 2 - p.deltaXs ^ 2) ^ 2 :=
    mul_nonneg ha.alphaBarS_pos.le (sq_nonneg _)
  have htXa : 0 ≤ p.alphaBarA * (v 1 ^ 2 - p.deltaXa ^ 2) ^ 2 :=
    mul_nonneg ha.alphaBarA_pos.le (sq_nonneg _)
  have htCr : 0 ≤ 2 * p.rBar * v 0 ^ 2 * v 1 ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.rBar_pos.le) (sq_nonneg _))
      (sq_nonneg _)
  have htY :
      0 ≤ p.ωY ^ 2 * (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) ^ 2 / 2 := by
    positivity
  have hxs_sq : (v 0 ^ 2 - p.deltaXs ^ 2) ^ 2 ≤ mE / p.alphaBarS :=
    (le_div_iff₀ ha.alphaBarS_pos).mpr (by linarith)
  have hxa_sq : (v 1 ^ 2 - p.deltaXa ^ 2) ^ 2 ≤ mE / p.alphaBarA :=
    (le_div_iff₀ ha.alphaBarA_pos).mpr (by linarith)
  have hv0_sq : v 0 ^ 2 ≤ bXs := by
    have h1 : |v 0 ^ 2 - p.deltaXs ^ 2| ≤ mE / p.alphaBarS + 1 :=
      (abs_le_sq_add_one _).trans (by linarith)
    linarith [(abs_le.mp h1).2]
  have hv1_sq : v 1 ^ 2 ≤ bXa := by
    have h1 : |v 1 ^ 2 - p.deltaXa ^ 2| ≤ mE / p.alphaBarA + 1 :=
      (abs_le_sq_add_one _).trans (by linarith)
    linarith [(abs_le.mp h1).2]
  have hy_sq :
      (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) ^ 2 ≤
        2 * mE / p.ωY ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos ha.ωY_pos)).mpr (by linarith)
  have hv0 : |v 0| ≤ bXs + 1 := (abs_le_sq_add_one _).trans (by linarith)
  have hv1 : |v 1| ≤ bXa + 1 := (abs_le_sq_add_one _).trans (by linarith)
  have hv2 : |v 2| ≤ bY := by
    have hrem :
        |v 2 - (p.lam / p.ωY ^ 2 * v 0 ^ 2 + p.lam' / p.ωY ^ 2 * v 1 ^ 2)| ≤
          2 * mE / p.ωY ^ 2 + 1 := by
      have hsub :
          v 2 - (p.lam / p.ωY ^ 2 * v 0 ^ 2 + p.lam' / p.ωY ^ 2 * v 1 ^ 2) =
            v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2 := by
        ring
      rw [hsub]
      exact (abs_le_sq_add_one _).trans (by linarith)
    have ht1 : |p.lam / p.ωY ^ 2 * v 0 ^ 2| ≤ |p.lam / p.ωY ^ 2| * bXs := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (v 0))]
      exact mul_le_mul_of_nonneg_left hv0_sq (abs_nonneg _)
    have ht2 : |p.lam' / p.ωY ^ 2 * v 1 ^ 2| ≤ |p.lam' / p.ωY ^ 2| * bXa := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (v 1))]
      exact mul_le_mul_of_nonneg_left hv1_sq (abs_nonneg _)
    have htri1 := abs_sub_abs_le_abs_sub (v 2)
      (p.lam / p.ωY ^ 2 * v 0 ^ 2 + p.lam' / p.ωY ^ 2 * v 1 ^ 2)
    have htri2 := abs_add_le (p.lam / p.ωY ^ 2 * v 0 ^ 2) (p.lam' / p.ωY ^ 2 * v 1 ^ 2)
    dsimp only [bY]
    linarith
  have hv3 : |v 3| ≤ bP := (abs_le_sq_add_one _).trans (by dsimp only [bP]; linarith)
  have hv4 : |v 4| ≤ bP := (abs_le_sq_add_one _).trans (by dsimp only [bP]; linarith)
  have hv5 : |v 5| ≤ bP := (abs_le_sq_add_one _).trans (by dsimp only [bP]; linarith)
  rw [pi_norm_le_iff_of_nonneg (energySublevelRadius_nonneg p E)]
  intro i
  dsimp only [energySublevelRadius]
  change |v i| ≤ _
  fin_cases i
  · exact hv0.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact hv1.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact hv2.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact hv3.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact hv4.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact hv5.trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Global continuity of the 3-DOF Hamiltonian `ham3D` on `Fin 6 → ℝ`. -/
theorem continuous_ham3DVec (p : DptParameters) :
    Continuous (fun v : Fin 6 → ℝ ↦ ham3D p (phasePointEquiv.symm v)) := by
  have heq :
      (fun v : Fin 6 → ℝ ↦ ham3D p (phasePointEquiv.symm v)) =
        fun v ↦
          (v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2) / 2 +
            (p.alphaBarS * (v 0 ^ 2 - p.deltaXs ^ 2) ^ 2 +
              p.alphaBarA * (v 1 ^ 2 - p.deltaXa ^ 2) ^ 2 +
              2 * p.rBar * v 0 ^ 2 * v 1 ^ 2 + p.energyShift +
              p.ωY ^ 2 * (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) ^ 2 /
                2) := by
    ext v
    rw [ham3D_def, potential3D_def, potential2D_def, phasePointEquiv_symm_Xs,
      phasePointEquiv_symm_Xa, phasePointEquiv_symm_Y, phasePointEquiv_symm_Ps,
      phasePointEquiv_symm_Pa, phasePointEquiv_symm_Py]
  rw [heq]
  have hc : ∀ j : Fin 6, Continuous (fun v : Fin 6 → ℝ ↦ v j) := continuous_apply
  fun_prop

/-- Topological closedness of every energy sublevel `{ v | H(v) ≤ E }` in `Fin 6 → ℝ`. -/
theorem isClosed_ham3DVec_sublevel (p : DptParameters) (E : ℝ) :
    IsClosed { v : Fin 6 → ℝ | ham3D p (phasePointEquiv.symm v) ≤ E } :=
  isClosed_le (continuous_ham3DVec p) continuous_const

/-- Compactness of every energy sublevel `{ v | H(v) ≤ E }` in `Fin 6 → ℝ` for admissible
parameters. -/
theorem isCompact_ham3DVec_sublevel {p : DptParameters} (ha : p.IsAdmissible) (E : ℝ) :
    IsCompact { v : Fin 6 → ℝ | ham3D p (phasePointEquiv.symm v) ≤ E } :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_ham3DVec_sublevel p E,
      isBounded_iff_forall_norm_le.mpr
        ⟨energySublevelRadius p E, fun _ hv ↦ norm_le_energySublevelRadius_of_ham3D_le ha hv⟩⟩

/-- Compactness of the constant-energy shell `energyShell p E` mapped to `Fin 6 → ℝ` for
admissible parameters. -/
theorem isCompact_energyShell_image {p : DptParameters} (ha : p.IsAdmissible) (E : ℝ) :
    IsCompact (phasePointEquiv '' energyShell p E) := by
  have himg :
      phasePointEquiv '' energyShell p E =
        { v : Fin 6 → ℝ | ham3D p (phasePointEquiv.symm v) = E } := by
    ext v
    rw [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [mem_energyShell_iff] using hz
    · intro hv
      refine ⟨phasePointEquiv.symm v, ?_, phasePointEquiv.apply_symm_apply v⟩
      simpa [mem_energyShell_iff] using hv
  rw [himg]
  exact (isCompact_ham3DVec_sublevel ha E).of_isClosed_subset
    (isClosed_eq (continuous_ham3DVec p) continuous_const)
    fun _ hv ↦ le_of_eq hv

/-! ### Global `C¹` Smoothness and Lyapunov Condition -/

/-- Global `C¹` smoothness of the 3-DOF Hamiltonian vector field `vectorField3DVec p` on
`Fin 6 → ℝ`. -/
theorem contDiff_vectorField3DVec (p : DptParameters) :
    ContDiff ℝ 1 (vectorField3DVec p) := by
  rw [contDiff_pi]
  intro i
  have hcoord : ∀ j : Fin 6, ContDiff ℝ 1 (fun v : Fin 6 → ℝ ↦ v j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).contDiff
  fin_cases i
  · have h0 :
        (fun v : Fin 6 → ℝ ↦ vectorField3DVec p v 0) =
          fun v ↦ v 3 + (p.massDiff / p.totalMass) * v 4 := by
      ext v; exact vectorField3DVec_apply_zero p v
    change ContDiff ℝ 1 (fun v ↦ vectorField3DVec p v 0)
    rw [h0]
    exact (hcoord 3).add (contDiff_const.mul (hcoord 4))
  · have h1 :
        (fun v : Fin 6 → ℝ ↦ vectorField3DVec p v 1) =
          fun v ↦ v 4 + (p.massDiff / p.totalMass) * v 3 := by
      ext v; exact vectorField3DVec_apply_one p v
    change ContDiff ℝ 1 (fun v ↦ vectorField3DVec p v 1)
    rw [h1]
    exact (hcoord 4).add (contDiff_const.mul (hcoord 3))
  · have h2 : (fun v : Fin 6 → ℝ ↦ vectorField3DVec p v 2) = fun v ↦ v 5 := by
      ext v; exact vectorField3DVec_apply_two p v
    change ContDiff ℝ 1 (fun v ↦ vectorField3DVec p v 2)
    rw [h2]
    exact hcoord 5
  · have h3 :
        (fun v : Fin 6 → ℝ ↦ vectorField3DVec p v 3) =
          fun v ↦
            -4 * (p.alphaBarS * (v 0 ^ 3 - v 0 * p.deltaXs ^ 2) + p.rBar * v 0 * v 1 ^ 2) +
              2 * p.lam * v 0 *
                (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) := by
      ext v; exact vectorField3DVec_apply_three p v
    change ContDiff ℝ 1 (fun v ↦ vectorField3DVec p v 3)
    rw [h3]
    have hA :
        ContDiff ℝ 1 fun v : Fin 6 → ℝ ↦
          p.alphaBarS * (v 0 ^ 3 - v 0 * p.deltaXs ^ 2) + p.rBar * v 0 * v 1 ^ 2 :=
      (contDiff_const.mul (((hcoord 0).pow 3).sub ((hcoord 0).mul contDiff_const))).add
        ((contDiff_const.mul (hcoord 0)).mul ((hcoord 1).pow 2))
    have hB :
        ContDiff ℝ 1 fun v : Fin 6 → ℝ ↦
          v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2 :=
      ((hcoord 2).sub (contDiff_const.mul ((hcoord 0).pow 2))).sub
        (contDiff_const.mul ((hcoord 1).pow 2))
    exact (contDiff_const.mul hA).add ((contDiff_const.mul (hcoord 0)).mul hB)
  · have h4 :
        (fun v : Fin 6 → ℝ ↦ vectorField3DVec p v 4) =
          fun v ↦
            -4 * (p.alphaBarA * (v 1 ^ 3 - v 1 * p.deltaXa ^ 2) + p.rBar * v 1 * v 0 ^ 2) +
              2 * p.lam' * v 1 *
                (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) := by
      ext v; exact vectorField3DVec_apply_four p v
    change ContDiff ℝ 1 (fun v ↦ vectorField3DVec p v 4)
    rw [h4]
    have hA :
        ContDiff ℝ 1 fun v : Fin 6 → ℝ ↦
          p.alphaBarA * (v 1 ^ 3 - v 1 * p.deltaXa ^ 2) + p.rBar * v 1 * v 0 ^ 2 :=
      (contDiff_const.mul (((hcoord 1).pow 3).sub ((hcoord 1).mul contDiff_const))).add
        ((contDiff_const.mul (hcoord 1)).mul ((hcoord 0).pow 2))
    have hB :
        ContDiff ℝ 1 fun v : Fin 6 → ℝ ↦
          v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2 :=
      ((hcoord 2).sub (contDiff_const.mul ((hcoord 0).pow 2))).sub
        (contDiff_const.mul ((hcoord 1).pow 2))
    exact (contDiff_const.mul hA).add ((contDiff_const.mul (hcoord 1)).mul hB)
  · have h5 :
        (fun v : Fin 6 → ℝ ↦ vectorField3DVec p v 5) =
          fun v ↦
            -p.ωY ^ 2 * (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2) := by
      ext v; exact vectorField3DVec_apply_five p v
    change ContDiff ℝ 1 (fun v ↦ vectorField3DVec p v 5)
    rw [h5]
    have hB :
        ContDiff ℝ 1 fun v : Fin 6 → ℝ ↦
          v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2 :=
      ((hcoord 2).sub (contDiff_const.mul ((hcoord 0).pow 2))).sub
        (contDiff_const.mul ((hcoord 1).pow 2))
    exact contDiff_const.mul hB

/-- Continuous linear Fréchet derivative `dH(v)` of `v ↦ ham3D p (phasePointEquiv.symm v)` on
`Fin 6 → ℝ`. -/
def ham3DVecFDeriv (p : DptParameters) (v : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  (-(vectorField3DVec p v 3)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0 +
    (-(vectorField3DVec p v 4)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1 +
    (-(vectorField3DVec p v 5)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2 +
    (v 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3 +
    (v 4) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4 +
    (v 5) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5

theorem ham3DVecFDeriv_def (p : DptParameters) (v : Fin 6 → ℝ) :
    ham3DVecFDeriv p v =
      (-(vectorField3DVec p v 3)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0 +
        (-(vectorField3DVec p v 4)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1 +
        (-(vectorField3DVec p v 5)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2 +
        (v 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3 +
        (v 4) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4 +
        (v 5) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5 := by
  unfold ham3DVecFDeriv; rfl

@[simp]
theorem ham3DVecFDeriv_apply (p : DptParameters) (v h : Fin 6 → ℝ) :
    ham3DVecFDeriv p v h =
      -(vectorField3DVec p v 3 * h 0) - vectorField3DVec p v 4 * h 1 -
        vectorField3DVec p v 5 * h 2 + v 3 * h 3 + v 4 * h 4 + v 5 * h 5 := by
  rw [ham3DVecFDeriv_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Global Fréchet differentiability of `v ↦ ham3D p (phasePointEquiv.symm v)` on `Fin 6 → ℝ`
with derivative `ham3DVecFDeriv p v` whenever `p.ωY ≠ 0`. -/
theorem hasFDerivAt_ham3DVec {p : DptParameters} (hω : p.ωY ≠ 0) (v : Fin 6 → ℝ) :
    HasFDerivAt (fun w : Fin 6 → ℝ ↦ ham3D p (phasePointEquiv.symm w))
      (ham3DVecFDeriv p v) v := by
  have h0 :
      HasFDerivAt (fun w : Fin 6 → ℝ ↦ w 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0).hasFDerivAt
  have h1 :
      HasFDerivAt (fun w : Fin 6 → ℝ ↦ w 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1).hasFDerivAt
  have h2 :
      HasFDerivAt (fun w : Fin 6 → ℝ ↦ w 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2).hasFDerivAt
  have h3 :
      HasFDerivAt (fun w : Fin 6 → ℝ ↦ w 3)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3).hasFDerivAt
  have h4 :
      HasFDerivAt (fun w : Fin 6 → ℝ ↦ w 4)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4).hasFDerivAt
  have h5 :
      HasFDerivAt (fun w : Fin 6 → ℝ ↦ w 5)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5).hasFDerivAt
  have hkin := (((h3.pow 2).add (h4.pow 2)).add (h5.pow 2)).const_mul (1 / 2)
  have hs := (((h0.pow 2).sub_const (p.deltaXs ^ 2)).pow 2).const_mul p.alphaBarS
  have ha := (((h1.pow 2).sub_const (p.deltaXa ^ 2)).pow 2).const_mul p.alphaBarA
  have hcr := ((h0.pow 2).mul (h1.pow 2)).const_mul (2 * p.rBar)
  have hsh : HasFDerivAt (fun _ : Fin 6 → ℝ ↦ p.energyShift) 0 v :=
    hasFDerivAt_const (𝕜 := ℝ) p.energyShift v
  have htr :=
    ((((h2.sub ((h0.pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
      ((h1.pow 2).const_mul (p.lam' / p.ωY ^ 2))).pow 2).const_mul (p.ωY ^ 2)).const_mul (1 / 2)
  have htot := hkin.add ((((hs.add ha).add hcr).add hsh).add htr)
  have hfun :
      (fun w : Fin 6 → ℝ ↦ ham3D p (phasePointEquiv.symm w)) =
        fun w ↦
          (1 / 2) * (w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2) +
            ((p.alphaBarS * (w 0 ^ 2 - p.deltaXs ^ 2) ^ 2 +
              p.alphaBarA * (w 1 ^ 2 - p.deltaXa ^ 2) ^ 2 +
              2 * p.rBar * (w 0 ^ 2 * w 1 ^ 2) + p.energyShift) +
              (1 / 2) *
                (p.ωY ^ 2 *
                  (w 2 - p.lam / p.ωY ^ 2 * w 0 ^ 2 - p.lam' / p.ωY ^ 2 * w 1 ^ 2) ^ 2)) := by
    ext w
    rw [ham3D_def, potential3D_def, potential2D_def, phasePointEquiv_symm_Xs,
      phasePointEquiv_symm_Xa, phasePointEquiv_symm_Y, phasePointEquiv_symm_Ps,
      phasePointEquiv_symm_Pa, phasePointEquiv_symm_Py]
    ring
  rw [hfun]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  rw [ham3DVecFDeriv_apply, vectorField3DVec_apply_three, vectorField3DVec_apply_four,
    vectorField3DVec_apply_five]
  simp only [add_apply, smul_apply, zero_apply, sub_apply, ContinuousLinearMap.proj_apply,
    Pi.sub_apply, smul_eq_mul]
  set a := p.lam / p.ωY ^ 2
  set b := p.lam' / p.ωY ^ 2
  have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have ha_lam : p.lam = p.ωY ^ 2 * a := (mul_div_cancel₀ p.lam hω2).symm
  have hb_lam' : p.lam' = p.ωY ^ 2 * b := (mul_div_cancel₀ p.lam' hω2).symm
  rw [ha_lam, hb_lam']
  ring

/-- Annihilation of `dH` along `vectorField3DVec p` for symmetric proton masses (`m_1 = m_2`). -/
theorem ham3DVecFDeriv_vectorField3DVec {p : DptParameters} (hs : p.IsSymmetricMass)
    (v : Fin 6 → ℝ) :
    ham3DVecFDeriv p v (vectorField3DVec p v) = 0 := by
  rw [ham3DVecFDeriv_apply, vectorField3DVec_apply_zero, vectorField3DVec_apply_one,
    vectorField3DVec_apply_two, hs.massDiff_eq_zero]
  ring

/-! ### Global Forward Existence and Uniqueness -/

/-- Global forward existence, uniqueness, and energy conservation on `[0, ∞)` for any initial
state `z₀ : PhasePoint`, under admissible parameters and symmetric proton masses. -/
theorem existsUnique_globalForward_vectorField3D {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) (z₀ : PhasePoint) :
    ∃ γ : ℝ → PhasePoint,
      γ 0 = z₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s ↦ phasePointEquiv (γ s))
          (phasePointEquiv (vectorField3D p (γ t))) t ∧
          ham3D p (γ t) = ham3D p z₀) ∧
      ∀ δ : ℝ → PhasePoint, δ 0 = z₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ phasePointEquiv (δ s))
            (phasePointEquiv (vectorField3D p (δ t))) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0) := by
  have hK :
      IsCompact
        { w ∈ (Set.univ : Set (Fin 6 → ℝ)) |
          (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) w = (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (phasePointEquiv z₀) ∧
            ham3D p (phasePointEquiv.symm w) ≤
              ham3D p (phasePointEquiv.symm (phasePointEquiv z₀)) } := by
    have heq :
        { w ∈ (Set.univ : Set (Fin 6 → ℝ)) |
          (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) w = (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (phasePointEquiv z₀) ∧
            ham3D p (phasePointEquiv.symm w) ≤
              ham3D p (phasePointEquiv.symm (phasePointEquiv z₀)) } =
          { w : Fin 6 → ℝ | ham3D p (phasePointEquiv.symm w) ≤ ham3D p z₀ } := by
      ext w
      simp [phasePointEquiv.symm_apply_apply]
    rw [heq]
    exact isCompact_ham3DVec_sublevel ha (ham3D p z₀)
  obtain ⟨γVec, hγVec0, hγVec_sol, hγVec_uniq⟩ :=
    ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
      isOpen_univ (contDiff_vectorField3DVec p).contDiffOn
      (fun w _ ↦ hasFDerivAt_ham3DVec ha.ωY_ne_zero w)
      (fun w _ ↦ le_of_eq (ham3DVecFDeriv_vectorField3DVec hs w))
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (fun _ _ ↦ rfl) (Set.mem_univ (phasePointEquiv z₀)) hK
  let γ : ℝ → PhasePoint := fun t ↦ phasePointEquiv.symm (γVec t)
  have hγ0 : γ 0 = z₀ := by
    dsimp only [γ]
    rw [hγVec0, phasePointEquiv.symm_apply_apply]
  have hγ_deriv :
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s ↦ phasePointEquiv (γ s))
          (phasePointEquiv (vectorField3D p (γ t))) t := by
    intro t ht
    have heq_fn : (fun s ↦ phasePointEquiv (γ s)) = γVec := by
      ext s i
      exact congrFun (phasePointEquiv.apply_symm_apply (γVec s)) i
    rw [heq_fn, ← vectorField3DVec_phasePointEquiv, phasePointEquiv.apply_symm_apply]
    exact (hγVec_sol t ht).2.2.2
  have hγ_energy : ∀ t ∈ Set.Ici (0 : ℝ), ham3D p (γ t) = ham3D p z₀ := by
    intro t ht
    rcases eq_or_lt_of_le ht with h0t | h0t
    · rw [← h0t, hγ0]
    · have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun s ↦ ham3D p (γ s))
        (fun s hs_mem ↦ by
          have hd := (hasFDerivAt_ham3DVec ha.ωY_ne_zero (phasePointEquiv (γ s))).comp_hasDerivAt s
            (hγ_deriv s hs_mem.1)
          have hd' :
              HasDerivAt (fun r ↦ ham3D p (γ r))
                (ham3DVecFDeriv p (phasePointEquiv (γ s))
                  (phasePointEquiv (vectorField3D p (γ s)))) s := by
            simpa only [Function.comp_def, phasePointEquiv.symm_apply_apply] using hd
          exact hd'.differentiableAt.differentiableWithinAt)
        (fun s hs_mem ↦ by
          have hd := (hasFDerivAt_ham3DVec ha.ωY_ne_zero (phasePointEquiv (γ s))).comp_hasDerivAt s
            (hγ_deriv s hs_mem.1)
          have hd' : HasDerivAt (fun r ↦ ham3D p (γ r)) 0 s := by
            have hzero := ham3DVecFDeriv_vectorField3DVec hs (phasePointEquiv (γ s))
            rw [vectorField3DVec_phasePointEquiv] at hzero
            simpa only [Function.comp_def, phasePointEquiv.symm_apply_apply, hzero] using hd
          have hf := hd'.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc h0t s hs_mem)
          simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
        ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
      simpa only [hγ0] using hconst
  refine ⟨γ, hγ0, fun t ht ↦ ⟨hγ_deriv t ht, hγ_energy t ht⟩, fun δ hδ0 hδ t ht ↦ ?_⟩
  have hδVec_eq := hγVec_uniq (fun s ↦ phasePointEquiv (δ s)) (by rw [hδ0]) (fun s hs_mem ↦ ?_) ht
  · have hval := congrArg phasePointEquiv.symm hδVec_eq
    simpa only [γ, phasePointEquiv.symm_apply_apply] using hval
  · refine ⟨Set.mem_univ _, ?_⟩
    simpa only [vectorField3DVec_phasePointEquiv] using hδ s hs_mem

/-! ### Time Reversal and Global Two-Sided Flow -/

private def flipMomenta (z : PhasePoint) : PhasePoint :=
  ⟨z.Xs, z.Xa, z.Y, -z.Ps, -z.Pa, -z.Py⟩

private theorem flipMomenta_flipMomenta (z : PhasePoint) :
    flipMomenta (flipMomenta z) = z := by
  ext <;> simp [flipMomenta]

private def flipMomentaLM : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 6 ↦
    if i.val < 3 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i
    else -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i

private theorem phasePointEquiv_flipMomenta (z : PhasePoint) :
    phasePointEquiv (flipMomenta z) = flipMomentaLM (phasePointEquiv z) := by
  ext i
  fin_cases i <;>
    simp [flipMomenta, flipMomentaLM, phasePointEquiv_apply_zero, phasePointEquiv_apply_one,
      phasePointEquiv_apply_two, phasePointEquiv_apply_three, phasePointEquiv_apply_four,
      phasePointEquiv_apply_five]

private theorem flipMomentaLM_vectorField3D (p : DptParameters) (z : PhasePoint) :
    flipMomentaLM (phasePointEquiv (vectorField3D p z)) =
      -phasePointEquiv (vectorField3D p (flipMomenta z)) := by
  ext i
  fin_cases i <;>
    simp [flipMomenta, flipMomentaLM, phasePointEquiv_apply_zero, phasePointEquiv_apply_one,
      phasePointEquiv_apply_two, phasePointEquiv_apply_three, phasePointEquiv_apply_four,
      phasePointEquiv_apply_five] <;>
    ring

private theorem hasDerivAt_flipMomenta_comp_neg {p : DptParameters} {δ : ℝ → PhasePoint} {t : ℝ}
    (hδ :
      HasDerivAt (fun r ↦ phasePointEquiv (δ r))
        (phasePointEquiv (vectorField3D p (δ (-t)))) (-t)) :
    HasDerivAt (fun s ↦ phasePointEquiv (flipMomenta (δ (-s))))
      (phasePointEquiv (vectorField3D p (flipMomenta (δ (-t))))) t := by
  have heq :
      (fun s ↦ phasePointEquiv (flipMomenta (δ (-s)))) =
        fun s ↦ flipMomentaLM (phasePointEquiv (δ (-s))) := by
    ext s i; exact congrFun (phasePointEquiv_flipMomenta (δ (-s))) i
  rw [heq]
  have hcomp :
      HasDerivAt (fun s ↦ phasePointEquiv (δ (-s)))
        ((-1 : ℝ) • phasePointEquiv (vectorField3D p (δ (-t)))) t :=
    hδ.scomp t (hasDerivAt_id t).neg
  have hlm := flipMomentaLM.hasFDerivAt.comp_hasDerivAt t hcomp
  refine hlm.congr_deriv ?_
  rw [neg_one_smul, map_neg, flipMomentaLM_vectorField3D, neg_neg]

/-- Global two-sided existence, uniqueness, and energy-shell invariance on `ℝ` for every initial
state `z₀ : PhasePoint`, under admissible parameters and symmetric proton masses. -/
theorem existsUnique_global_vectorField3D {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) (z₀ : PhasePoint) :
    ∃ γ : ℝ → PhasePoint,
      γ 0 = z₀ ∧
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ phasePointEquiv (γ s))
          (phasePointEquiv (vectorField3D p (γ t))) t) ∧
      (∀ t : ℝ, γ t ∈ energyShell p (ham3D p z₀)) ∧
      ∀ δ : ℝ → PhasePoint, δ 0 = z₀ →
        (∀ t : ℝ,
          HasDerivAt (fun s ↦ phasePointEquiv (δ s))
            (phasePointEquiv (vectorField3D p (δ t))) t) →
        ∀ t : ℝ, δ t = γ t := by
  obtain ⟨γf, hγf0, hγf_sol, hγf_uniq⟩ := existsUnique_globalForward_vectorField3D ha hs z₀
  obtain ⟨γb, hγb0, hγb_sol, hγb_uniq⟩ :=
    existsUnique_globalForward_vectorField3D ha hs (flipMomenta z₀)
  let γ : ℝ → PhasePoint := fun t ↦ if 0 ≤ t then γf t else flipMomenta (γb (-t))
  have hγ0 : γ 0 = z₀ := by
    dsimp only [γ]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), hγf0]
  have hγ_deriv :
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ phasePointEquiv (γ s))
          (phasePointEquiv (vectorField3D p (γ t))) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hback :
          HasDerivAt (fun s ↦ phasePointEquiv (flipMomenta (γb (-s))))
            (phasePointEquiv (vectorField3D p (flipMomenta (γb (-t))))) t :=
        hasDerivAt_flipMomenta_comp_neg (hγb_sol (-t) (show (0 : ℝ) ≤ -t by linarith)).1
      have hev :
          (fun s ↦ phasePointEquiv (γ s)) =ᶠ[𝓝 t]
            fun s ↦ phasePointEquiv (flipMomenta (γb (-s))) := by
        filter_upwards [Iio_mem_nhds ht] with s hs_lt
        dsimp only [γ]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le_of_gt hs_lt) h))]
      have hγt : γ t = flipMomenta (γb (-t)) := by
        dsimp only [γ]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le_of_gt ht) h))]
      rw [hγt]
      exact hback.congr_of_eventuallyEq hev
    · have hright :
          HasDerivWithinAt (fun s ↦ phasePointEquiv (γ s))
            (phasePointEquiv (vectorField3D p z₀)) (Set.Ici 0) 0 := by
        have h0 :
            HasDerivWithinAt (fun s ↦ phasePointEquiv (γf s))
              (phasePointEquiv (vectorField3D p (γf 0))) (Set.Ici 0) 0 :=
          (hγf_sol 0 le_rfl).1.hasDerivWithinAt
        rw [hγf0] at h0
        refine h0.congr (fun s hs_mem ↦ ?_) ?_
        · dsimp only [γ]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Set.mem_Ici.mp hs_mem)))]
        · rw [hγ0, hγf0]
      have hleft :
          HasDerivWithinAt (fun s ↦ phasePointEquiv (γ s))
            (phasePointEquiv (vectorField3D p z₀)) (Set.Iic 0) 0 := by
        have hb0 :
            HasDerivAt (fun s ↦ phasePointEquiv (flipMomenta (γb (-s))))
              (phasePointEquiv (vectorField3D p (flipMomenta (γb (-0))))) 0 :=
          hasDerivAt_flipMomenta_comp_neg (by simpa only [neg_zero] using (hγb_sol 0 le_rfl).1)
        have hb0' :
            HasDerivWithinAt (fun s ↦ phasePointEquiv (flipMomenta (γb (-s))))
              (phasePointEquiv (vectorField3D p z₀)) (Set.Iic 0) 0 := by
          simpa only [neg_zero, hγb0, flipMomenta_flipMomenta] using hb0.hasDerivWithinAt
        refine hb0'.congr (fun s hs_mem ↦ ?_) ?_
        · dsimp only [γ]
          rcases eq_or_lt_of_le (show s ≤ 0 from hs_mem) with rfl | hs_lt
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)),
              hγf0, neg_zero, hγb0, flipMomenta_flipMomenta]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le_of_gt hs_lt) h))]
        · rw [hγ0, neg_zero, hγb0, flipMomenta_flipMomenta]
      rw [hγ0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      exact hleft.union hright
    · have hev : (fun s ↦ phasePointEquiv (γ s)) =ᶠ[𝓝 t] fun s ↦ phasePointEquiv (γf s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs_gt
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (le_of_lt hs_gt)))]
      have hγt : γ t = γf t := by
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (le_of_lt ht)))]
      rw [hγt]
      exact (hγf_sol t (le_of_lt ht)).1.congr_of_eventuallyEq hev
  have hγ_shell : ∀ t : ℝ, γ t ∈ energyShell p (ham3D p z₀) := by
    intro t
    rw [mem_energyShell_iff, ← hγ0]
    exact ham3D_eq_const_of_hasDerivAt hs ha.ωY_ne_zero hγ_deriv t 0
  refine ⟨γ, hγ0, hγ_deriv, hγ_shell, fun δ hδ0 hδ t ↦ ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · have heq := hγf_uniq δ hδ0 (fun s _ ↦ (hδ s).hasDerivWithinAt) ht
    dsimp only [γ]
    rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]
  · let δb : ℝ → PhasePoint := fun u ↦ flipMomenta (δ (-u))
    have hδb0 : δb 0 = flipMomenta z₀ := by
      dsimp only [δb]
      rw [neg_zero, hδ0]
    have hδb_deriv :
        ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun r ↦ phasePointEquiv (δb r))
            (phasePointEquiv (vectorField3D p (δb u))) (Set.Ici 0) u := by
      intro u _
      exact (hasDerivAt_flipMomenta_comp_neg (hδ (-u))).hasDerivWithinAt
    have heq_b := hγb_uniq δb hδb0 hδb_deriv (show 0 ≤ -t by linarith)
    dsimp only [δb] at heq_b
    rw [neg_neg] at heq_b
    have hδt := congrArg flipMomenta heq_b
    rw [flipMomenta_flipMomenta] at hδt
    dsimp only [γ]
    rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le_of_gt ht) h))]

/-! ### Global Trajectories on Paper Initial Ensembles -/

/-- Every phase-space point `z₀` in the initial index-2 saddle ensemble generates a unique global
two-sided trajectory remaining on the constant-energy shell `energyShell p E`. -/
theorem existsUnique_trajectory_of_inSaddleEnsemble {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) {E : ℝ} {z₀ : PhasePoint} (hz₀ : InSaddleEnsemble p E z₀) :
    ∃ γ : ℝ → PhasePoint,
      γ 0 = z₀ ∧
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ phasePointEquiv (γ s))
          (phasePointEquiv (vectorField3D p (γ t))) t) ∧
      (∀ t : ℝ, γ t ∈ energyShell p E) ∧
      ∀ δ : ℝ → PhasePoint, δ 0 = z₀ →
        (∀ t : ℝ,
          HasDerivAt (fun s ↦ phasePointEquiv (δ s))
            (phasePointEquiv (vectorField3D p (δ t))) t) →
        ∀ t : ℝ, δ t = γ t := by
  have hE : ham3D p z₀ = E := (mem_energyShell_iff p E z₀).mp hz₀.mem_energyShell
  simpa only [hE] using existsUnique_global_vectorField3D ha hs z₀

/-- Every point `z₀` on the positive Poincaré section `poincareSectionPlus p E` generates a
unique global two-sided trajectory on `energyShell p E` crossing `X_a = 0` transversely from
`X_a < 0` (`t < 0`) to `X_a > 0` (`t > 0`) near `t = 0`. -/
theorem existsUnique_trajectory_of_poincareSectionPlus {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) {E : ℝ} {z₀ : PhasePoint} (hz₀ : z₀ ∈ poincareSectionPlus p E) :
    ∃ γ : ℝ → PhasePoint,
      γ 0 = z₀ ∧
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ phasePointEquiv (γ s))
          (phasePointEquiv (vectorField3D p (γ t))) t) ∧
      (∀ t : ℝ, γ t ∈ energyShell p E) ∧
      (∀ᶠ t in 𝓝[<] 0, (γ t).Xa < 0) ∧
      (∀ᶠ t in 𝓝[>] 0, 0 < (γ t).Xa) ∧
      ∀ δ : ℝ → PhasePoint, δ 0 = z₀ →
        (∀ t : ℝ,
          HasDerivAt (fun s ↦ phasePointEquiv (δ s))
            (phasePointEquiv (vectorField3D p (δ t))) t) →
        ∀ t : ℝ, δ t = γ t := by
  have hE : ham3D p z₀ = E :=
    (mem_energyShell_iff p E z₀).mp (poincareSectionPlus_subset_energyShell p E hz₀)
  obtain ⟨γ, hγ0, hγ_deriv, hγ_shell, hγ_uniq⟩ := existsUnique_global_vectorField3D ha hs z₀
  have hz₀' : γ 0 ∈ poincareSectionPlus p E := hγ0.symm ▸ hz₀
  obtain ⟨hneg, hpos⟩ := poincareSectionPlus_crossing (hγ_deriv 0) hz₀'
  refine ⟨γ, hγ0, hγ_deriv, ?_, hneg, hpos, hγ_uniq⟩
  simpa only [hE] using hγ_shell

end

end

end Papers.arxiv_2108_02398
