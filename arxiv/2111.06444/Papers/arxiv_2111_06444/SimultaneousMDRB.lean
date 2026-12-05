module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2111_06444.SimultaneousRegion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classical PS-SWIPT MAC: Simultaneous Decoding MDRB, Concavity, and Maximum Departure Region

Maximum Departure Region Boundary (MDRB) characterization, slope and concavity analysis, and
convex-hull time-sharing maximum departure region from Section II-B of Pouria Nezhadmohammad,
Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled Multiple Access Channel:
Effects of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`).

## Source correspondence & errata
* Eq. (9), lines 175–180: `swiptSimulCost_le_iff`.
* Theorem 1, eqs. (10)–(12), lines 182–233: `IsSwiptSimulMDRBBranch1`,
  `IsSwiptSimulMDRBBranch2`, `IsSwiptSimulMDRBBranch3`, `IsSwiptSimulMDRB`,
  `swiptSimul_mdrb_sumRate_pos`, `swiptSimul_mdrb_cost_eq`, `swiptSimul_mdrb_characterization`.
* Remark 2, lines 234–237 (repaired concavity and
  `remark2_convex_composition_not_concave_counterexample` refuting the printed convexity claim on
  $\psi = \mathrm{id}$, $\varphi(R) = \sqrt{R}$): secant and differential slope bounds, branch
  parameterizations, concavity, `swiptSimulRegion`, and `swiptSimulMaxDepartureRegion`.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-- Equivalence between $\varphi(R_1 + R_2) \le P_{\mathrm{EH}}$ and
$R_1 + R_2 \le \varphi^{-1}(P_{\mathrm{EH}})$ for non-decreasing invertible $\varphi$. -/
theorem swiptSimulCost_le_iff {φ φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N ρ R1 R2 : ℝ}
    (hR : 0 ≤ R1 + R2) (hP : 0 ≤ swiptHarvestedPower ψ h1 h2 P1 P2 N ρ)
    (hφ_m : MonotoneOn φ (Set.Ici 0)) (hφInv_nn : ∀ x ≥ 0, 0 ≤ φInv x)
    (hφ_left_inv : ∀ R ≥ 0, φInv (φ R) = R) (hφ_right_inv : ∀ P ≥ 0, φ (φInv P) = P) :
    φ (R1 + R2) ≤ swiptHarvestedPower ψ h1 h2 P1 P2 N ρ ↔
      R1 + R2 ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ := by
  have hφ_s : StrictMonoOn φ (Set.Ici 0) := fun x hx y hy hxy ↦
    lt_of_le_of_ne (hφ_m hx hy hxy.le) fun heq ↦ hxy.ne (by
      have := congrArg φInv heq; rwa [hφ_left_inv x hx, hφ_left_inv y hy] at this)
  rw [swiptSimulCostBound_def, ← hφ_s.le_iff_le (Set.mem_Ici.mpr hR)
    (Set.mem_Ici.mpr (hφInv_nn _ hP)), hφ_right_inv _ hP]

/-- First MDRB branch on $[\rho_1^*, \rho_c^*]$ with $R_2 = R_{2,\max}(\rho)$. -/
def IsSwiptSimulMDRBBranch1 (φInv ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1Star ρcStar ρ R1 R2 : ℝ) : Prop :=
  ρ1Star ≤ ρ ∧ ρ ≤ ρcStar ∧ R2 = swiptSimulRate2Bound h2 P2 N Np ρ ∧
  R1 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ - R2
@[simp, grind =] theorem isSwiptSimulMDRBBranch1_iff (φInv ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1Star ρcStar ρ R1 R2 : ℝ) :
    IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar ρ R1 R2 ↔
      ρ1Star ≤ ρ ∧ ρ ≤ ρcStar ∧ R2 = swiptSimulRate2Bound h2 P2 N Np ρ ∧
      R1 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ - R2 := Iff.rfl
/-- Second MDRB branch on $[\rho_2^*, \rho_c^*]$ with $R_1 = R_{1,\max}(\rho)$. -/
def IsSwiptSimulMDRBBranch2 (φInv ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ2Star ρcStar ρ R1 R2 : ℝ) : Prop :=
  ρ2Star ≤ ρ ∧ ρ ≤ ρcStar ∧ R1 = swiptSimulRate1Bound h1 P1 N Np ρ ∧
  R2 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ - R1
@[simp, grind =] theorem isSwiptSimulMDRBBranch2_iff (φInv ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ2Star ρcStar ρ R1 R2 : ℝ) :
    IsSwiptSimulMDRBBranch2 φInv ψ h1 h2 P1 P2 N Np ρ2Star ρcStar ρ R1 R2 ↔
      ρ2Star ≤ ρ ∧ ρ ≤ ρcStar ∧ R1 = swiptSimulRate1Bound h1 P1 N Np ρ ∧
      R2 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ - R1 := Iff.rfl
/-- Third MDRB branch: $\rho = \rho_c^*$ with sum-rate saturation at $\rho_c^*$. -/
def IsSwiptSimulMDRBBranch3 (h1 h2 P1 P2 N Np ρcStar ρ R1 R2 : ℝ) : Prop :=
  ρ = ρcStar ∧ 0 ≤ R1 ∧ R1 ≤ swiptSimulRate1Bound h1 P1 N Np ρcStar ∧
  0 ≤ R2 ∧ R2 ≤ swiptSimulRate2Bound h2 P2 N Np ρcStar ∧
  R1 + R2 = swiptSimulSumRateBound h1 h2 P1 P2 N Np ρcStar
@[simp, grind =] theorem isSwiptSimulMDRBBranch3_iff (h1 h2 P1 P2 N Np ρcStar ρ R1 R2 : ℝ) :
    IsSwiptSimulMDRBBranch3 h1 h2 P1 P2 N Np ρcStar ρ R1 R2 ↔
      ρ = ρcStar ∧ 0 ≤ R1 ∧ R1 ≤ swiptSimulRate1Bound h1 P1 N Np ρcStar ∧
      0 ≤ R2 ∧ R2 ≤ swiptSimulRate2Bound h2 P2 N Np ρcStar ∧
      R1 + R2 = swiptSimulSumRateBound h1 h2 P1 P2 N Np ρcStar := Iff.rfl
/-- Simultaneous decoding MDRB predicate: achievable and Pareto-undominated in $(R_1, R_2)$. -/
def IsSwiptSimulMDRB (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) : Prop :=
  IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧ ¬ ∃ ρ' R1' R2',
    IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧ R1 < R1' ∧ R2 < R2'
@[simp, grind =] theorem isSwiptSimulMDRB_iff (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) :
    IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ↔
      IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧ ¬ ∃ ρ' R1' R2',
        IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧ R1 < R1' ∧ R2 < R2' :=
  Iff.rfl
private lemma isSwiptSimulMDRB_branch_aux {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρStar ρcStar ρ RA RB : ℝ} {rateA rateB : ℝ → ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hρStar : ρStar ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hlo : ρStar ≤ ρ) (hhi : ρ ≤ ρcStar) (hAnn : 0 ≤ rateA ρ)
    (hA_anti : StrictAntiOn rateA (Set.Icc 0 1))
    (hsa : swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ ≤ rateA ρ + rateB ρ)
    (hEqA : swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρStar = rateA ρStar)
    (hEqc : swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρcStar =
      swiptSimulSumRateBound h1 h2 P1 P2 N Np ρcStar)
    (hRA : RA = rateA ρ) (hRB : RB = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ - RA) :
    (0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ RA ∧ 0 ≤ RB ∧ RA ≤ rateA ρ ∧ RB ≤ rateB ρ ∧
      RA + RB ≤ swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ ∧
      RA + RB ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ) ∧
    ∀ ρ' RA' RB', ρ' ∈ Set.Icc (0 : ℝ) 1 → RA' ≤ rateA ρ' →
      RA' + RB' ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ' → RA < RA' → RB < RB' → False := by
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρStar.1.trans hlo, hhi.trans hρc.2⟩
  have hcost := swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN hφInv_m hψ_m hψ0
  have hc1 := hcost.monotoneOn hρStar hρ hlo; have hrA := hA_anti.antitoneOn hρStar hρ hlo
  have hcc := hcost.monotoneOn hρ hρc hhi
  have hsc := (swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2 hN hNp).antitoneOn
    hρ hρc hhi
  refine ⟨⟨hρ.1, hρ.2, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩, fun ρ' RA' RB' hρ' hA' hC' hltA hltB ↦ ?_⟩
  exact (le_or_gt ρ ρ').elim (fun hle ↦ by linarith [hA_anti.antitoneOn hρ hρ' hle])
    fun hlt ↦ by linarith [hcost hρ' hρ hlt]
/-- Every tuple on MDRB Branch 1 belongs to the simultaneous decoding MDRB. -/
theorem isSwiptSimulMDRB_of_branch1 {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ1Star ρcStar ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hρ1 : ρ1Star ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hG1 : swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np ρ1Star = Np)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np)
    (hB1 : IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar ρ R1 R2) :
    IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  rcases hB1 with ⟨hlo, hhi, hR2, hR1⟩
  rcases isSwiptSimulMDRB_branch_aux hh1 hP1 hP2.le hN hNp hφInv_m hψ_m hψ0 hρ1 hρc hlo hhi
    (swiptSimulRate2Bound_nonneg hP2.le hN hNp (hhi.trans hρc.2))
    (swiptSimulRate2Bound_strictAntiOn_Icc hh2 hP2 hN hNp)
    ((swiptSimulSumRateBound_le_add (h1 := h1) (h2 := h2) hP1.le hP2.le hN hNp
      (hhi.trans hρc.2)).trans_eq (add_comm _ _))
    ((swiptSimulGamma1_eq_Np_iff hP2.le hN hNp hρ1.2).mp hG1)
    ((swiptSimulGammaC_eq_Np_iff hP1.le hP2.le hN hNp hρc.2).mp hGc) hR2 hR1 with ⟨h, hno⟩
  rw [isSwiptSimulMDRB_iff, isSwiptSimulAchievableAt_iff]
  refine ⟨⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, by linarith, by linarith⟩,
    fun ⟨ρ', R1', R2', hA, h1lt, h2lt⟩ ↦ ?_⟩
  rw [isSwiptSimulAchievableAt_iff] at hA
  exact hno ρ' R2' R1' ⟨hA.1, hA.2.1⟩ hA.2.2.2.2.2.1 (by linarith [hA.2.2.2.2.2.2.2]) h2lt h1lt
/-- Every tuple on MDRB Branch 2 belongs to the simultaneous decoding MDRB. -/
theorem isSwiptSimulMDRB_of_branch2 {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ2Star ρcStar ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hρ2 : ρ2Star ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hG2 : swiptSimulGamma2 φInv ψ h1 h2 P1 P2 N Np ρ2Star = Np)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np)
    (hB2 : IsSwiptSimulMDRBBranch2 φInv ψ h1 h2 P1 P2 N Np ρ2Star ρcStar ρ R1 R2) :
    IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  rcases hB2 with ⟨hlo, hhi, hR1, hR2⟩
  rcases isSwiptSimulMDRB_branch_aux hh1 hP1 hP2 hN hNp hφInv_m hψ_m hψ0 hρ2 hρc hlo hhi
    (swiptSimulRate1Bound_nonneg hP1.le hN hNp (hhi.trans hρc.2))
    (swiptSimulRate1Bound_strictAntiOn_Icc hh1 hP1 hN hNp)
    (swiptSimulSumRateBound_le_add (h1 := h1) (h2 := h2) hP1.le hP2 hN hNp (hhi.trans hρc.2))
    ((swiptSimulGamma2_eq_Np_iff hP1.le hN hNp hρ2.2).mp hG2)
    ((swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρc.2).mp hGc) hR1 hR2 with ⟨h, hno⟩
  rw [isSwiptSimulMDRB_iff, isSwiptSimulAchievableAt_iff]
  refine ⟨h, fun ⟨ρ', R1', R2', hA, h1lt, h2lt⟩ ↦ ?_⟩; rw [isSwiptSimulAchievableAt_iff] at hA
  exact hno ρ' R1' R2' ⟨hA.1, hA.2.1⟩ hA.2.2.2.2.1 hA.2.2.2.2.2.2.2 h1lt h2lt
/-- Every tuple on MDRB Branch 3 belongs to the simultaneous decoding MDRB. -/
theorem isSwiptSimulMDRB_of_branch3 {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρcStar ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np)
    (hB3 : IsSwiptSimulMDRBBranch3 h1 h2 P1 P2 N Np ρcStar ρ R1 R2) :
    IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  rcases hB3 with ⟨rfl, hR1_0, hR1_le, hR2_0, hR2_le, hsum_eq⟩
  have hEqc := (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρc.2).mp hGc
  rw [isSwiptSimulMDRB_iff, isSwiptSimulAchievableAt_iff]
  refine ⟨⟨hρc.1, hρc.2, hR1_0, hR2_0, hR1_le, hR2_le, le_of_eq hsum_eq, by linarith⟩,
    fun ⟨ρ', R1', R2', hAch', _, _⟩ ↦ ?_⟩
  rw [isSwiptSimulAchievableAt_iff] at hAch'; rcases le_or_gt ρ ρ' with hle | hlt
  · linarith [hAch'.2.2.2.2.2.2.1, (swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2
      hN hNp).antitoneOn hρc ⟨hAch'.1, hAch'.2.1⟩ hle]
  · linarith [hAch'.2.2.2.2.2.2.2, swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN
      hφInv_m hψ_m hψ0 ⟨hAch'.1, hAch'.2.1⟩ hρc hlt]
private lemma exists_strict_achievable {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ' R1 R2 : ℝ}
    (h0 : 0 ≤ ρ') (hρ1 : ρ' ≤ 1) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2)
    (h6 : R1 < swiptSimulRate1Bound h1 P1 N Np ρ') (h7 : R2 < swiptSimulRate2Bound h2 P2 N Np ρ')
    (h8 : R1 + R2 < swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ')
    (h9 : R1 + R2 < swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ') :
    ∃ R1' R2', IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧ R1 < R1' ∧
      R2 < R2' := by
  set m := min (min (swiptSimulRate1Bound h1 P1 N Np ρ' - R1)
      (swiptSimulRate2Bound h2 P2 N Np ρ' - R2))
    (min ((swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ' - (R1 + R2)) / 2)
      ((swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ' - (R1 + R2)) / 2))
  have hm : 0 < m := lt_min (lt_min (sub_pos.mpr h6) (sub_pos.mpr h7))
    (lt_min (half_pos (sub_pos.mpr h8)) (half_pos (sub_pos.mpr h9)))
  have h1' := (half_le_self hm.le).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2' := (half_le_self hm.le).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3' := (half_le_self hm.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4' := (half_le_self hm.le).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨R1 + m / 2, R2 + m / 2, (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨h0, hρ1, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    by linarith, by linarith⟩
private lemma exists_lt_cwa {Ψ : ℝ → ℝ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (hΨ : ContinuousWithinAt Ψ (Set.Icc 0 1) ρ) (hp : 0 < Ψ ρ) :
    ∃ ρ' ∈ Set.Icc (0 : ℝ) 1, ρ' < ρ ∧ 0 < Ψ ρ' := by
  rcases Metric.continuousWithinAt_iff.mp hΨ (Ψ ρ) hp with ⟨r, hr, hball⟩
  set ε := min (r / 2) (ρ / 2); have hε : 0 < ε := lt_min (half_pos hr) (half_pos h0)
  have hle1 : ε ≤ r / 2 := min_le_left _ _; have hle2 : ε ≤ ρ / 2 := min_le_right _ _
  have hm : ρ - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [h0, hle2], by linarith only [h1, hε]⟩
  have hb := hball hm (by
    rw [Real.dist_eq, show ρ - ε - ρ = -ε by ring, abs_neg, abs_of_pos hε]
    linarith only [hr, hle1])
  rw [Real.dist_eq] at hb
  exact ⟨ρ - ε, hm, sub_lt_self ρ hε, by linarith only [(abs_lt.mp hb).1]⟩
private lemma exists_gt_cwa {Ψ : ℝ → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hΨ : ContinuousWithinAt Ψ (Set.Icc 0 1) ρ) (hp : 0 < Ψ ρ) :
    ∃ ρ' ∈ Set.Icc (0 : ℝ) 1, ρ < ρ' ∧ 0 < Ψ ρ' := by
  rcases Metric.continuousWithinAt_iff.mp hΨ (Ψ ρ) hp with ⟨r, hr, hball⟩
  set ε := min (r / 2) ((1 - ρ) / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (half_pos (sub_pos.mpr h1))
  have hle1 : ε ≤ r / 2 := min_le_left _ _; have hle2 : ε ≤ (1 - ρ) / 2 := min_le_right _ _
  have hm : ρ + ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [h0, hε], by linarith only [h1, hle2]⟩
  have hb := hball hm (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]; linarith only [hr, hle1])
  rw [Real.dist_eq] at hb
  exact ⟨ρ + ε, hm, lt_add_of_pos_right ρ hε, by linarith only [(abs_lt.mp hb).1]⟩
/-- Any MDRB point with $h_1, h_2, P_1, P_2 > 0$ has $R_1 + R_2 > 0$. -/
theorem swiptSimul_mdrb_sumRate_pos {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hMDRB : IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2) : 0 < R1 + R2 := by
  rcases hMDRB with ⟨hAch, hNoBetter⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with ⟨_, _, hR1, hR2, _⟩
  by_contra hnot; have hsum0 : R1 + R2 ≤ 0 := not_lt.mp hnot
  have hR10 : R1 ≤ 0 := by linarith only [hsum0, hR2]
  have hR20 : R2 ≤ 0 := by linarith only [hsum0, hR1]
  have h8 : R1 + R2 < swiptSimulSumRateBound h1 h2 P1 P2 N Np (1 / 2) := hsum0.trans_lt (by
    rw [swiptSimulSumRateBound_def]; exact swiptIdRate_pos (add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos hh1) hP1) (by positivity)) hN hNp (by norm_num))
  have hcost : 0 < swiptSimulCostBound φInv ψ h1 h2 P1 P2 N (1 / 2) := by
    rw [← swiptSimulCostBound_zero_eq_zero hφInv0 hψ0 h1 h2 P1 P2 N]
    exact swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2.le hN hφInv_m hψ_m hψ0
      ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  rcases exists_strict_achievable (by norm_num) (by norm_num) hR1 hR2
    (hR10.trans_lt (swiptSimulRate1Bound_pos hh1 hP1 hN hNp (by norm_num)))
    (hR20.trans_lt (swiptSimulRate2Bound_pos hh2 hP2 hN hNp (by norm_num)))
    h8 (hsum0.trans_lt hcost) with ⟨R1', R2', hAch', hR1', hR2'⟩
  exact hNoBetter ⟨1 / 2, R1', R2', hAch', hR1', hR2'⟩
/-- On the MDRB with $R_1 + R_2 > 0$, the decoding-cost rate constraint holds with equality. -/
theorem swiptSimul_mdrb_cost_eq {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_c : ContinuousOn φInv (Set.Ici 0)) (hψ_c : ContinuousOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x)
    (hpos : 0 < R1 + R2) (hMDRB : IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    R1 + R2 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ := by
  rcases hMDRB with ⟨hAch, hNoBetter⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
    ⟨hρ0, hρ1, hR1, hR2, h6, h7, h8, h9⟩
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (by
    rintro rfl; rw [swiptSimulCostBound_zero_eq_zero hφInv0 hψ0] at h9; linarith)
  by_contra hne
  have hc := ((continuousOn_swiptSimulCostBound_Icc (h1 := h1) (h2 := h2) hP1.le hP2.le hN
    hφInv_c hψ_c hψ_nn).sub (continuousOn_const (c := R1 + R2))) ρ ⟨hρ0, hρ1⟩
  rcases exists_lt_cwa hρ_pos hρ1 hc (sub_pos.mpr (lt_of_le_of_ne h9 hne)) with
    ⟨ρ', hρ', hlt, h9'⟩
  rcases exists_strict_achievable hρ'.1 hρ'.2 hR1 hR2
    (h6.trans_lt (swiptSimulRate1Bound_strictAntiOn_Icc hh1 hP1 hN hNp hρ' ⟨hρ0, hρ1⟩ hlt))
    (h7.trans_lt (swiptSimulRate2Bound_strictAntiOn_Icc hh2 hP2 hN hNp hρ' ⟨hρ0, hρ1⟩ hlt))
    (h8.trans_lt (swiptSimulSumRateBound_strictAntiOn_Icc hh1 hP1 hP2.le hN hNp hρ' ⟨hρ0, hρ1⟩
      hlt)) (sub_pos.mp h9') with ⟨R1', R2', hAch', hR1', hR2'⟩
  exact hNoBetter ⟨ρ', R1', R2', hAch', hR1', hR2'⟩
/-- Bidirectional characterization of the simultaneous decoding MDRB via Branches 1, 2, and 3. -/
theorem swiptSimul_mdrb_characterization {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1Star ρ2Star ρcStar ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_c : ContinuousOn φInv (Set.Ici 0)) (hψ_c : ContinuousOn ψ (Set.Ici 0))
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (hρ1 : ρ1Star ∈ Set.Icc (0 : ℝ) 1)
    (hρ2 : ρ2Star ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hG1 : swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np ρ1Star = Np)
    (hG2 : swiptSimulGamma2 φInv ψ h1 h2 P1 P2 N Np ρ2Star = Np)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np) :
    IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ↔
      IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar ρ R1 R2 ∨
      IsSwiptSimulMDRBBranch2 φInv ψ h1 h2 P1 P2 N Np ρ2Star ρcStar ρ R1 R2 ∨
      IsSwiptSimulMDRBBranch3 h1 h2 P1 P2 N Np ρcStar ρ R1 R2 := by
  have hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x := fun x hx ↦ by
    have h := hψ_m.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx; rwa [hψ0] at h
  refine ⟨fun hMDRB ↦ ?_, ?_⟩
  · have hpos := swiptSimul_mdrb_sumRate_pos hh1 hh2 hP1 hP2 hN hNp hφInv_m hψ_m hφInv0 hψ0 hMDRB
    have hCostEq := swiptSimul_mdrb_cost_eq hh1 hh2 hP1 hP2 hN hNp hφInv_c hψ_c hφInv0 hψ0 hψ_nn
      hpos hMDRB
    rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hMDRB.1 with
      ⟨hρ0, hρ1', hR1, hR2, h6, h7, _, _⟩
    have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0, hρ1'⟩
    have hEq1 := (swiptSimulGamma1_eq_Np_iff hP2.le hN hNp hρ1.2).mp hG1
    have hEq2 := (swiptSimulGamma2_eq_Np_iff hP1.le hN hNp hρ2.2).mp hG2
    have hEqc := (swiptSimulGammaC_eq_Np_iff hP1.le hP2.le hN hNp hρc.2).mp hGc
    have hcost :=
      swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2.le hN hφInv_m hψ_m hψ0
    have hsum := swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2.le hN hNp
    have hρ_le_c : ρ ≤ ρcStar := by
      by_contra hnot; linarith [hcost hρc hρ (not_le.mp hnot), hsum hρc hρ (not_le.mp hnot)]
    rcases eq_or_lt_of_le hρ_le_c with rfl | hρ_lt_c
    · exact Or.inr (Or.inr ⟨rfl, hR1, h6, hR2, h7, by linarith⟩)
    · have h8_lt : R1 + R2 < swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ := by
        linarith [hcost hρ hρc hρ_lt_c, hsum hρ hρc hρ_lt_c]
      rcases eq_or_lt_of_le h7 with h7_eq | h7_lt
      · refine Or.inl ⟨?_, hρ_le_c, h7_eq, by linarith⟩; by_contra hnot
        linarith [hcost hρ hρ1 (not_le.mp hnot),
          swiptSimulRate2Bound_strictAntiOn_Icc hh2 hP2 hN hNp hρ hρ1 (not_le.mp hnot)]
      · rcases eq_or_lt_of_le h6 with h6_eq | h6_lt
        · refine Or.inr (Or.inl ⟨?_, hρ_le_c, h6_eq, by linarith⟩); by_contra hnot
          linarith [hcost hρ hρ2 (not_le.mp hnot),
            swiptSimulRate1Bound_strictAntiOn_Icc hh1 hP1 hN hNp hρ hρ2 (not_le.mp hnot)]
        · exfalso
          have cΨ := ((((continuousOn_swiptSimulRate1Bound_Icc (h1 := h1) hP1.le hN hNp).sub
            (continuousOn_const (c := R1))).inf
            ((continuousOn_swiptSimulRate2Bound_Icc (h2 := h2) hP2.le hN hNp).sub
              (continuousOn_const (c := R2)))).inf
            ((continuousOn_swiptSimulSumRateBound_Icc (h1 := h1) (h2 := h2) hP1.le hP2.le hN
              hNp).sub (continuousOn_const (c := R1 + R2)))) ρ hρ
          rcases exists_gt_cwa hρ0 (hρ_lt_c.trans_le hρc.2) cΨ (lt_min (lt_min (sub_pos.mpr h6_lt)
            (sub_pos.mpr h7_lt)) (sub_pos.mpr h8_lt)) with ⟨ρ', hρ', hlt, hΨ'⟩
          rcases exists_strict_achievable hρ'.1 hρ'.2 hR1 hR2
            (sub_pos.mp (hΨ'.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
            (sub_pos.mp (hΨ'.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
            (sub_pos.mp (hΨ'.trans_le (min_le_right _ _)))
            (by rw [hCostEq]; exact hcost hρ hρ' hlt) with ⟨R1', R2', hAch', hR1', hR2'⟩
          exact hMDRB.2 ⟨ρ', R1', R2', hAch', hR1', hR2'⟩
  · rintro (hB1 | hB2 | hB3)
    · exact isSwiptSimulMDRB_of_branch1 hh1 hh2 hP1 hP2 hN hNp hφInv_m hψ_m hψ0 hρ1 hρc hG1
        hGc hB1
    · exact isSwiptSimulMDRB_of_branch2 hh1 hP1 hP2.le hN hNp hφInv_m hψ_m hψ0 hρ2 hρc hG2 hGc hB2
    · exact isSwiptSimulMDRB_of_branch3 hh1 hP1 hP2.le hN hNp hφInv_m hψ_m hψ0 hρc hGc hB3
private lemma branch_secant_aux {cost rate : ℝ → ℝ} {ρStar ρcStar ρa ρb Ra Rb Rca Rcb : ℝ}
    (hcost : StrictMonoOn cost (Set.Icc 0 1)) (hrate : StrictAntiOn rate (Set.Icc 0 1))
    (hρS : ρStar ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (haS : ρStar ≤ ρa) (hac : ρa ≤ ρcStar) (hRa : Ra = rate ρa) (hRca : Rca = cost ρa - Ra)
    (hbS : ρStar ≤ ρb) (hbc : ρb ≤ ρcStar) (hRb : Rb = rate ρb) (hRcb : Rcb = cost ρb - Rb)
    (hlt : ρa < ρb) :
    Rca + Ra < Rcb + Rb ∧ Rcb + Rb ≤ cost ρcStar ∧ Rb < Ra ∧ (Rca - Rcb) / (Ra - Rb) ≤ -1 := by
  have hρa : ρa ∈ Set.Icc (0 : ℝ) 1 := ⟨hρS.1.trans haS, hac.trans hρc.2⟩
  have hρb : ρb ∈ Set.Icc (0 : ℝ) 1 := ⟨hρS.1.trans hbS, hbc.trans hρc.2⟩
  have hR : Rb < Ra := by rw [hRa, hRb]; exact hrate hρa hρb hlt
  exact ⟨by linarith [hcost hρa hρb hlt], by linarith [hcost.monotoneOn hρb hρc hbc],
    hR, by rw [div_le_iff₀ (sub_pos.mpr hR)]; linarith [hcost hρa hρb hlt]⟩
/-- Secant slope bound $\le -1$ and sum-rate monotonicity along MDRB Branch 1. -/
theorem swiptSimul_branch1_sumRate_le_and_slope_le_neg_one {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1Star ρcStar ρa ρb R1a R2a R1b R2b : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hρ1 : ρ1Star ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hBa : IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar ρa R1a R2a)
    (hBb : IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar ρb R1b R2b)
    (hlt : ρa < ρb) :
    R1a + R2a < R1b + R2b ∧ R1b + R2b ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρcStar ∧
    R2b < R2a ∧ (R1a - R1b) / (R2a - R2b) ≤ -1 :=
  branch_secant_aux
    (swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2.le hN hφInv_m hψ_m hψ0)
    (swiptSimulRate2Bound_strictAntiOn_Icc hh2 hP2 hN hNp) hρ1 hρc hBa.1 hBa.2.1 hBa.2.2.1
    hBa.2.2.2 hBb.1 hBb.2.1 hBb.2.2.1 hBb.2.2.2 hlt
/-- Secant slope bound $\le -1$ and sum-rate monotonicity along MDRB Branch 2. -/
theorem swiptSimul_branch2_sumRate_le_and_slope_le_neg_one {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ2Star ρcStar ρa ρb R1a R2a R1b R2b : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hρ2 : ρ2Star ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hBa : IsSwiptSimulMDRBBranch2 φInv ψ h1 h2 P1 P2 N Np ρ2Star ρcStar ρa R1a R2a)
    (hBb : IsSwiptSimulMDRBBranch2 φInv ψ h1 h2 P1 P2 N Np ρ2Star ρcStar ρb R1b R2b)
    (hlt : ρa < ρb) :
    R1a + R2a < R1b + R2b ∧ R1b + R2b ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρcStar ∧
    R1b < R1a ∧ (R2a - R2b) / (R1a - R1b) ≤ -1 := by
  have h := branch_secant_aux
    (swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN hφInv_m hψ_m hψ0)
    (swiptSimulRate1Bound_strictAntiOn_Icc hh1 hP1 hN hNp) hρ2 hρc hBa.1 hBa.2.1 hBa.2.2.1
    hBa.2.2.2 hBb.1 hBb.2.1 hBb.2.2.1 hBb.2.2.2 hlt
  exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2.1, h.2.2.2⟩
/-- Closed-form inverse of `swiptIdRate S N Np` mapping an ID rate $R$ back to $\rho$. -/
def swiptIdRateInv (S N Np R : ℝ) : ℝ :=
  1 - ((2 : ℝ) ^ (2 * R) - 1) * Np / (S - ((2 : ℝ) ^ (2 * R) - 1) * N)
/-- Definitional expansion of `swiptIdRateInv`. -/
theorem swiptIdRateInv_def (S N Np R : ℝ) : swiptIdRateInv S N Np R =
    1 - ((2 : ℝ) ^ (2 * R) - 1) * Np / (S - ((2 : ℝ) ^ (2 * R) - 1) * N) := by rfl
/-- Left-inverse identity `swiptIdRateInv S N Np (swiptIdRate S N Np ρ) = ρ` for $\rho \le 1$. -/
theorem swiptIdRateInv_swiptIdRate {S N Np ρ : ℝ}
    (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    swiptIdRateInv S N Np (swiptIdRate S N Np ρ) = ρ := by
  rw [swiptIdRateInv_def, swiptIdRate_def]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1; have hd : 0 < (1 - ρ) * N + Np := by positivity
  have hsnr : 0 ≤ (1 - ρ) * S / ((1 - ρ) * N + Np) := div_nonneg (mul_nonneg h1ρ hS.le) hd.le
  rw [rpow_two_mul_macRate (by linarith), add_sub_cancel_left]
  have hden : S - (1 - ρ) * S / ((1 - ρ) * N + Np) * N ≠ 0 := by
    rw [show S - (1 - ρ) * S / ((1 - ρ) * N + Np) * N = S * Np / ((1 - ρ) * N + Np) from by
      field_simp [hd.ne']; ring]; exact (div_pos (mul_pos hS hNp) hd).ne'
  field_simp [hd.ne', hden, hNp.ne']; ring
/-- First user's rate $R_1^*(R_2)$ along MDRB Branch 1 parameterized by $R_2$. -/
def swiptSimulBranch1Rate1 (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np R2 : ℝ) : ℝ :=
  swiptSimulCostBound φInv ψ h1 h2 P1 P2 N (swiptIdRateInv (h2 ^ 2 * P2) N Np R2) - R2
/-- Definitional expansion of `swiptSimulBranch1Rate1`. -/
theorem swiptSimulBranch1Rate1_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np R2 : ℝ) :
    swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np R2 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N
      (swiptIdRateInv (h2 ^ 2 * P2) N Np R2) - R2 := by rfl
/-- Second user's rate $R_2^*(R_1)$ along MDRB Branch 2 parameterized by $R_1$. -/
def swiptSimulBranch2Rate2 (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np R1 : ℝ) : ℝ :=
  swiptSimulCostBound φInv ψ h1 h2 P1 P2 N (swiptIdRateInv (h1 ^ 2 * P1) N Np R1) - R1
/-- Definitional expansion of `swiptSimulBranch2Rate2`. -/
theorem swiptSimulBranch2Rate2_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np R1 : ℝ) :
    swiptSimulBranch2Rate2 φInv ψ h1 h2 P1 P2 N Np R1 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N
      (swiptIdRateInv (h1 ^ 2 * P1) N Np R1) - R1 := by rfl
private lemma swiptIdRateInv_mem_and_eq {S N Np ρlo ρhi R : ℝ}
    (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np) (h0 : 0 ≤ ρlo) (hlo_hi : ρlo ≤ ρhi) (h1 : ρhi ≤ 1)
    (hR : R ∈ Set.Icc (swiptIdRate S N Np ρhi) (swiptIdRate S N Np ρlo)) :
    swiptIdRateInv S N Np R ∈ Set.Icc ρlo ρhi ∧
      swiptIdRate S N Np (swiptIdRateInv S N Np R) = R := by
  have hsub : Set.Icc ρlo ρhi ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨h0.trans hx.1, hx.2.trans h1⟩
  rcases intermediate_value_Icc' hlo_hi ((continuousOn_swiptIdRate_Icc hS.le hN hNp).mono hsub) hR
    with ⟨ρ, hρ, rfl⟩
  exact ⟨by rwa [swiptIdRateInv_swiptIdRate hS hN hNp (hsub hρ).2],
    by rw [swiptIdRateInv_swiptIdRate hS hN hNp (hsub hρ).2]⟩
/-- `swiptSimulBranch1Rate1` traces MDRB Branch 1 over the admissible $R_2$ interval. -/
theorem isSwiptSimulMDRBBranch1_branch1Rate1 {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1Star ρcStar R2 : ℝ} (hh2 : 0 < h2) (hP2 : 0 < P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) (h0 : 0 ≤ ρ1Star) (h1c : ρ1Star ≤ ρcStar) (hc1 : ρcStar ≤ 1)
    (hR2 : R2 ∈ Set.Icc (swiptSimulRate2Bound h2 P2 N Np ρcStar)
      (swiptSimulRate2Bound h2 P2 N Np ρ1Star)) :
    IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar
      (swiptIdRateInv (h2 ^ 2 * P2) N Np R2)
      (swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np R2) R2 := by
  rw [swiptSimulRate2Bound_def, swiptSimulRate2Bound_def] at hR2
  rcases swiptIdRateInv_mem_and_eq (mul_pos (sq_pos_of_pos hh2) hP2) hN hNp h0 h1c hc1 hR2 with
    ⟨hm, heq⟩; exact ⟨hm.1, hm.2, by rw [swiptSimulRate2Bound_def, heq], rfl⟩
/-- `swiptSimulBranch2Rate2` traces MDRB Branch 2 over the admissible $R_1$ interval. -/
theorem isSwiptSimulMDRBBranch2_branch2Rate2 {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ2Star ρcStar R1 : ℝ} (hh1 : 0 < h1) (hP1 : 0 < P1) (hN : 0 ≤ N)
    (hNp : 0 < Np) (h0 : 0 ≤ ρ2Star) (h2c : ρ2Star ≤ ρcStar) (hc1 : ρcStar ≤ 1)
    (hR1 : R1 ∈ Set.Icc (swiptSimulRate1Bound h1 P1 N Np ρcStar)
      (swiptSimulRate1Bound h1 P1 N Np ρ2Star)) :
    IsSwiptSimulMDRBBranch2 φInv ψ h1 h2 P1 P2 N Np ρ2Star ρcStar
      (swiptIdRateInv (h1 ^ 2 * P1) N Np R1) R1
      (swiptSimulBranch2Rate2 φInv ψ h1 h2 P1 P2 N Np R1) := by
  rw [swiptSimulRate1Bound_def, swiptSimulRate1Bound_def] at hR1
  rcases swiptIdRateInv_mem_and_eq (mul_pos (sq_pos_of_pos hh1) hP1) hN hNp h0 h2c hc1 hR1 with
    ⟨hm, heq⟩; exact ⟨hm.1, hm.2, by rw [swiptSimulRate1Bound_def, heq], rfl⟩
private lemma hasDerivAt_swiptIdRateInv {S N Np ρ R : ℝ}
    (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) (hR : R = swiptIdRate S N Np ρ) :
    HasDerivAt (swiptIdRateInv S N Np)
      (-(2 * Real.log 2 * ((1 - ρ) * (S + N) + Np) * ((1 - ρ) * N + Np) / (S * Np))) R := by
  let w : ℝ → ℝ := fun r ↦ (2 : ℝ) ^ (2 * r) - 1
  have hw : HasDerivAt w (2 * Real.log 2 * (2 : ℝ) ^ (2 * R)) R := by
    rw [show w = fun r ↦ Real.exp (Real.log 2 * (2 * r)) - 1 from funext fun r ↦ by
      dsimp [w]; rw [Real.rpow_def_of_pos zero_lt_two]]
    have hexp := (Real.hasDerivAt_exp (Real.log 2 * (2 * R))).comp R
      (by simpa [mul_assoc] using ((hasDerivAt_id R).const_mul 2).const_mul (Real.log 2) :
        HasDerivAt (fun r : ℝ ↦ Real.log 2 * (2 * r)) (Real.log 2 * 2) R)
    change HasDerivAt (fun r ↦ Real.exp (Real.log 2 * (2 * r))) _ R at hexp
    convert hexp.sub_const 1 using 1; rw [← Real.rpow_def_of_pos zero_lt_two (2 * R)]; ring
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1; have hd : 0 < (1 - ρ) * N + Np := by positivity
  have hsnr : 0 ≤ (1 - ρ) * S / ((1 - ρ) * N + Np) := div_nonneg (mul_nonneg h1ρ hS.le) hd.le
  have hrpow : (2 : ℝ) ^ (2 * R) = ((1 - ρ) * (S + N) + Np) / ((1 - ρ) * N + Np) := by
    rw [hR, swiptIdRate_def, rpow_two_mul_macRate (by linarith)]; field_simp [hd.ne']; ring
  have hden_eq : S - w R * N = S * Np / ((1 - ρ) * N + Np) := by
    dsimp [w]; rw [hR, swiptIdRate_def, rpow_two_mul_macRate (by linarith)]
    field_simp [hd.ne']; ring
  have hquot := ((hw.mul_const Np).div ((hw.mul_const N).const_sub S)
    (by rw [hden_eq]; exact (div_pos (mul_pos hS hNp) hd).ne')).const_sub 1
  change HasDerivAt (swiptIdRateInv S N Np) _ R at hquot; convert hquot using 1
  rw [show (2 * Real.log 2 * (2 : ℝ) ^ (2 * R) * Np * (S - w R * N) -
    w R * Np * -(2 * Real.log 2 * (2 : ℝ) ^ (2 * R) * N)) =
    2 * Real.log 2 * (2 : ℝ) ^ (2 * R) * S * Np by ring, hden_eq, hrpow]
  field_simp [hd.ne', hS.ne', hNp.ne']
private lemma hasDerivAt_swiptBranchRate_aux {f φInv ψ : ℝ → ℝ}
    {a S N Np ρ R : ℝ} (ha : 0 ≤ a) (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hφInv_m : MonotoneOn φInv (Set.Ici 0)) (hψ_m : MonotoneOn ψ (Set.Ici 0))
    (hψ0 : 0 ≤ ψ 0) (hψ_diff : DifferentiableAt ℝ ψ (ρ * a))
    (hφInv_diff : DifferentiableAt ℝ φInv (ψ (ρ * a))) (hR : R = swiptIdRate S N Np ρ)
    (hf : f = fun r ↦ φInv (ψ (swiptIdRateInv S N Np r * a)) - r) :
    let dInv := -(2 * Real.log 2 * ((1 - ρ) * (S + N) + Np) * ((1 - ρ) * N + Np) / (S * Np))
    let slope := deriv φInv (ψ (ρ * a)) * deriv ψ (ρ * a) * a * dInv - 1
    HasDerivAt f slope R ∧ slope ≤ -1 ∧ deriv f R ≤ -1 := by
  intro dInv slope; have hcomp_cost := hφInv_diff.hasDerivAt.comp (ρ * a) hψ_diff.hasDerivAt
  have hmono_cost : MonotoneOn (fun x ↦ φInv (ψ x)) (Set.Ici 0) := fun x hx y hy hxy ↦
    hφInv_m (Set.mem_Ici.mpr (hψ0.trans (hψ_m (Set.mem_Ici.mpr le_rfl) hx hx)))
      (Set.mem_Ici.mpr (hψ0.trans (hψ_m (Set.mem_Ici.mpr le_rfl) hy hy))) (hψ_m hx hy hxy)
  have hd_nn : 0 ≤ deriv φInv (ψ (ρ * a)) * deriv ψ (ρ * a) := by
    rw [← hcomp_cost.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 _ (Set.mem_Ici.mpr (mul_nonneg hρ0 ha)))]
    exact hmono_cost.derivWithin_nonneg
  have hdInv_neg : dInv < 0 := by
    dsimp [dInv]; have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1; have := Real.log_pos one_lt_two
    exact neg_lt_zero.mpr (div_pos (by positivity) (mul_pos hS hNp))
  have hcomp_at : HasDerivAt (fun x ↦ φInv (ψ x))
      (deriv φInv (ψ (ρ * a)) * deriv ψ (ρ * a)) (swiptIdRateInv S N Np R * a) := by
    rwa [hR, swiptIdRateInv_swiptIdRate hS hN hNp hρ1]
  have hc := hcomp_at.comp R ((hasDerivAt_swiptIdRateInv hS hN hNp hρ1 hR).mul_const a)
  change HasDerivAt (fun r ↦ φInv (ψ (swiptIdRateInv S N Np r * a))) _ R at hc
  have hsub := hc.sub (hasDerivAt_id R)
  change HasDerivAt (fun r ↦ φInv (ψ (swiptIdRateInv S N Np r * a)) - r) _ R at hsub
  have hd : HasDerivAt f slope R := by rw [hf]; convert hsub using 1; dsimp [slope]; ring
  have hle : slope ≤ -1 := by
    dsimp [slope]; linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd_nn ha) hdInv_neg.le]
  exact ⟨hd, hle, hd.deriv.trans_le hle⟩
/-- Differential slope bound $d R_1^* / d R_2^* \le -1$ along MDRB Branch 1. -/
theorem swiptSimul_branch1_hasDerivAt_and_deriv_le_neg_one {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ R2 : ℝ} (hh2 : 0 < h2) (hP1 : 0 ≤ P1) (hP2 : 0 < P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hφInv_m : MonotoneOn φInv (Set.Ici 0)) (hψ_m : MonotoneOn ψ (Set.Ici 0)) (hψ0 : 0 ≤ ψ 0)
    (hψ_diff : DifferentiableAt ℝ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N))
    (hφInv_diff : DifferentiableAt ℝ φInv (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)))
    (hR2 : R2 = swiptSimulRate2Bound h2 P2 N Np ρ) :
    let a := swiptTotalPower h1 h2 P1 P2 N; let S2 := h2 ^ 2 * P2
    let dInv := -(2 * Real.log 2 * ((1 - ρ) * (S2 + N) + Np) * ((1 - ρ) * N + Np) / (S2 * Np))
    let slope := deriv φInv (ψ (ρ * a)) * deriv ψ (ρ * a) * a * dInv - 1
    HasDerivAt (swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np) slope R2 ∧
    slope ≤ -1 ∧ deriv (swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np) R2 ≤ -1 :=
  hasDerivAt_swiptBranchRate_aux (swiptTotalPower_nonneg hP1 hP2.le hN)
    (mul_pos (sq_pos_of_pos hh2) hP2) hN hNp hρ0 hρ1 hφInv_m hψ_m hψ0 hψ_diff hφInv_diff
    (by rwa [swiptSimulRate2Bound_def] at hR2) (funext fun _ ↦ by
      rw [swiptSimulBranch1Rate1_def, swiptSimulCostBound_def, swiptHarvestedPower_def])
/-- Differential slope bound $d R_2^* / d R_1^* \le -1$ along MDRB Branch 2. -/
theorem swiptSimul_branch2_hasDerivAt_and_deriv_le_neg_one {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ R1 : ℝ} (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hφInv_m : MonotoneOn φInv (Set.Ici 0)) (hψ_m : MonotoneOn ψ (Set.Ici 0)) (hψ0 : 0 ≤ ψ 0)
    (hψ_diff : DifferentiableAt ℝ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N))
    (hφInv_diff : DifferentiableAt ℝ φInv (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)))
    (hR1 : R1 = swiptSimulRate1Bound h1 P1 N Np ρ) :
    let a := swiptTotalPower h1 h2 P1 P2 N; let S1 := h1 ^ 2 * P1
    let dInv := -(2 * Real.log 2 * ((1 - ρ) * (S1 + N) + Np) * ((1 - ρ) * N + Np) / (S1 * Np))
    let slope := deriv φInv (ψ (ρ * a)) * deriv ψ (ρ * a) * a * dInv - 1
    HasDerivAt (swiptSimulBranch2Rate2 φInv ψ h1 h2 P1 P2 N Np) slope R1 ∧
    slope ≤ -1 ∧ deriv (swiptSimulBranch2Rate2 φInv ψ h1 h2 P1 P2 N Np) R1 ≤ -1 :=
  hasDerivAt_swiptBranchRate_aux (swiptTotalPower_nonneg hP1.le hP2 hN)
    (mul_pos (sq_pos_of_pos hh1) hP1) hN hNp hρ0 hρ1 hφInv_m hψ_m hψ0 hψ_diff hφInv_diff
    (by rwa [swiptSimulRate1Bound_def] at hR1) (funext fun _ ↦ by
      rw [swiptSimulBranch2Rate2_def, swiptSimulCostBound_def, swiptHarvestedPower_def])
private lemma concaveOn_swiptBranchRate_of_cost_concave {f φInv ψ : ℝ → ℝ}
    {a S N Np ρlo ρhi : ℝ} (ha : 0 ≤ a) (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np)
    (h0 : 0 ≤ ρlo) (hlo_hi : ρlo ≤ ρhi) (h1 : ρhi ≤ 1)
    (hmono : MonotoneOn (fun x ↦ φInv (ψ x)) (Set.Icc (a * ρlo) (a * ρhi)))
    (hconc : ConcaveOn ℝ (Set.Icc (a * ρlo) (a * ρhi)) (fun x ↦ φInv (ψ x)))
    (hf : f = fun R ↦ φInv (ψ (swiptIdRateInv S N Np R * a)) - R) :
    ConcaveOn ℝ (Set.Icc (swiptIdRate S N Np ρhi) (swiptIdRate S N Np ρlo)) f := by
  rw [hf]; let t := Set.Icc (swiptIdRate S N Np ρhi) (swiptIdRate S N Np ρlo)
  have hm := fun R (hR : R ∈ t) ↦ swiptIdRateInv_mem_and_eq hS hN hNp h0 hlo_hi h1 hR
  have hinv : ConcaveOn ℝ t (swiptIdRateInv S N Np) :=
    ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq ↦ by
      have hxy := convex_Icc _ _ hx hy hp hq hpq
      have hc := (concaveOn_swiptIdRate_Icc hS.le hN hNp).2
        ⟨h0.trans (hm x hx).1.1, (hm x hx).1.2.trans h1⟩
        ⟨h0.trans (hm y hy).1.1, (hm y hy).1.2.trans h1⟩ hp hq hpq
      rw [(hm x hx).2, (hm y hy).2] at hc; by_contra hnot
      exact absurd (swiptIdRate_strictAntiOn_Icc hS hN hNp
        ⟨h0.trans (hm _ hxy).1.1, (hm _ hxy).1.2.trans h1⟩
        ((convex_Icc 0 1) ⟨h0.trans (hm x hx).1.1, (hm x hx).1.2.trans h1⟩
          ⟨h0.trans (hm y hy).1.1, (hm y hy).1.2.trans h1⟩ hp hq hpq) (lt_of_not_ge hnot))
        (not_lt.mpr (by rw [(hm _ hxy).2]; simpa [smul_eq_mul] using hc))⟩
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  have hmem : ∀ R ∈ t, swiptIdRateInv S N Np R * a ∈ Set.Icc (a * ρlo) (a * ρhi) := fun R hR ↦
    ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hm R hR).1.1 ha,
     by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hm R hR).1.2 ha⟩
  have hc := (hconc.2 (hmem x hx) (hmem y hy) hp hq hpq).trans
    (hmono ((convex_Icc _ _) (hmem x hx) (hmem y hy) hp hq hpq)
      (hmem _ (convex_Icc _ _ hx hy hp hq hpq))
      (by simpa [smul_eq_mul, add_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right (hinv.2 hx hy hp hq hpq) ha))
  simp only [smul_eq_mul] at hc ⊢; linarith
/-- Repaired concavity on MDRB Branch 1 under monotone concave $\varphi^{-1} \circ \psi$. -/
theorem swiptSimul_branch1_concaveOn_of_cost_concave {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1Star ρcStar : ℝ} (hh2 : 0 < h2) (hP1 : 0 ≤ P1) (hP2 : 0 < P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (h0 : 0 ≤ ρ1Star) (h1c : ρ1Star ≤ ρcStar) (hc1 : ρcStar ≤ 1)
    (hmono : MonotoneOn (fun x ↦ φInv (ψ x))
      (Set.Icc (swiptTotalPower h1 h2 P1 P2 N * ρ1Star) (swiptTotalPower h1 h2 P1 P2 N * ρcStar)))
    (hconc : ConcaveOn ℝ
      (Set.Icc (swiptTotalPower h1 h2 P1 P2 N * ρ1Star) (swiptTotalPower h1 h2 P1 P2 N * ρcStar))
      (fun x ↦ φInv (ψ x))) :
    ConcaveOn ℝ
      (Set.Icc (swiptSimulRate2Bound h2 P2 N Np ρcStar) (swiptSimulRate2Bound h2 P2 N Np ρ1Star))
      (swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np) := by
  rw [swiptSimulRate2Bound_def, swiptSimulRate2Bound_def]
  exact concaveOn_swiptBranchRate_of_cost_concave (swiptTotalPower_nonneg hP1 hP2.le hN)
    (mul_pos (sq_pos_of_pos hh2) hP2) hN hNp h0 h1c hc1 hmono hconc (funext fun _ ↦ by
      rw [swiptSimulBranch1Rate1_def, swiptSimulCostBound_def, swiptHarvestedPower_def])
/-- Repaired concavity on MDRB Branch 2 under monotone concave $\varphi^{-1} \circ \psi$. -/
theorem swiptSimul_branch2_concaveOn_of_cost_concave {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ2Star ρcStar : ℝ} (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (h0 : 0 ≤ ρ2Star) (h2c : ρ2Star ≤ ρcStar) (hc1 : ρcStar ≤ 1)
    (hmono : MonotoneOn (fun x ↦ φInv (ψ x))
      (Set.Icc (swiptTotalPower h1 h2 P1 P2 N * ρ2Star) (swiptTotalPower h1 h2 P1 P2 N * ρcStar)))
    (hconc : ConcaveOn ℝ
      (Set.Icc (swiptTotalPower h1 h2 P1 P2 N * ρ2Star) (swiptTotalPower h1 h2 P1 P2 N * ρcStar))
      (fun x ↦ φInv (ψ x))) :
    ConcaveOn ℝ
      (Set.Icc (swiptSimulRate1Bound h1 P1 N Np ρcStar) (swiptSimulRate1Bound h1 P1 N Np ρ2Star))
      (swiptSimulBranch2Rate2 φInv ψ h1 h2 P1 P2 N Np) := by
  rw [swiptSimulRate1Bound_def, swiptSimulRate1Bound_def]
  exact concaveOn_swiptBranchRate_of_cost_concave (swiptTotalPower_nonneg hP1.le hP2 hN)
    (mul_pos (sq_pos_of_pos hh1) hP1) hN hNp h0 h2c hc1 hmono hconc (funext fun _ ↦ by
      rw [swiptSimulBranch2Rate2_def, swiptSimulCostBound_def, swiptHarvestedPower_def])
/-- Counterexample refuting the printed convexity sufficient condition: $\varphi^{-1} \circ \psi$
is strictly increasing and convex on $[0, \infty)$, yet midpoint concavity fails on Branch 1. -/
theorem remark2_convex_composition_not_concave_counterexample :
    let h1 : ℝ := 3 / 10; let h2 : ℝ := 1 / 10; let P1 : ℝ := 1; let P2 : ℝ := 1
    let N : ℝ := 1 / 1000; let Np : ℝ := 1; let ψ : ℝ → ℝ := id; let φ : ℝ → ℝ := Real.sqrt
    let φInv : ℝ → ℝ := fun y ↦ y ^ 2; let u : ℝ := 1002 / 1000; let v : ℝ := 1001 / 1000
    let B : ℝ := h2 ^ 2 * P2; let ra : ℝ := 1 - (u ^ 2 - 1) * Np / (B - (u ^ 2 - 1) * N)
    let rm : ℝ := 1 - (u * v - 1) * Np / (B - (u * v - 1) * N)
    let rb : ℝ := 1 - (v ^ 2 - 1) * Np / (B - (v ^ 2 - 1) * N)
    StrictMonoOn (fun x ↦ φInv (ψ x)) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (fun x ↦ φInv (ψ x)) ∧
    (∀ R ≥ 0, φInv (φ R) = R) ∧ (∀ P ≥ 0, φ (φInv P) = P) ∧
    ∃ ρ1Star ∈ Set.Ioo (0 : ℝ) 1, ∃ ρcStar ∈ Set.Ioo (0 : ℝ) 1,
      swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np ρ1Star = Np ∧
      swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np ∧
      ra ∈ Set.Ioo ρ1Star ρcStar ∧ rm ∈ Set.Ioo ρ1Star ρcStar ∧ rb ∈ Set.Ioo ρ1Star ρcStar ∧
      ra < rm ∧ rm < rb ∧
      let R2a := swiptSimulRate2Bound h2 P2 N Np ra; let R2m := swiptSimulRate2Bound h2 P2 N Np rm
      let R2b := swiptSimulRate2Bound h2 P2 N Np rb
      let R1a := swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np R2a
      let R1m := swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np R2m
      let R1b := swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np R2b
      IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar ra R1a R2a ∧
      IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar rm R1m R2m ∧
      IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar rb R1b R2b ∧
      R2m = (R2a + R2b) / 2 ∧ R1m < (R1a + R1b) / 2 ∧
      ¬ ConcaveOn ℝ
        (Set.Icc (swiptSimulRate2Bound h2 P2 N Np ρcStar)
          (swiptSimulRate2Bound h2 P2 N Np ρ1Star))
        (swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np) := by
  intro h1 h2 P1 P2 N Np ψ φ φInv u v B ra rm rb
  let R2f := swiptSimulRate2Bound h2 P2 N Np; let C := swiptSimulCostBound φInv ψ h1 h2 P1 P2 N
  let F := swiptSimulBranch1Rate1 φInv ψ h1 h2 P1 P2 N Np
  have ⟨hh1, hh2⟩ : 0 < h1 ∧ 0 < h2 := by dsimp [h1, h2]; norm_num
  have ⟨hP1, hP2⟩ : 0 < P1 ∧ 0 < P2 := by dsimp [P1, P2]; norm_num
  have ⟨hN, hNp⟩ : 0 ≤ N ∧ 0 < Np := by dsimp [N, Np]; norm_num
  have hφInv_m : StrictMonoOn φInv (Set.Ici 0) := fun x hx _ _ hxy ↦
    sq_lt_sq' (by linarith [Set.mem_Ici.mp hx]) hxy
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ φInv (ψ x)) := ⟨convex_Ici 0, fun x _ y _ a b ha
    hb hab ↦ by dsimp [φInv, ψ, smul_eq_mul]; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  refine ⟨hφInv_m, hconv, fun _ ↦ Real.sq_sqrt, fun _ ↦ Real.sqrt_sq, ?_⟩
  have hψ_m : StrictMonoOn ψ (Set.Ici 0) := strictMono_id.strictMonoOn _
  rcases existsUnique_swiptSimulGamma1_eq_Np (φInv := φInv) (ψ := ψ) hh1 hh2 hP1 hP2 hN hNp
    (continuous_pow 2).continuousOn continuous_id.continuousOn hφInv_m hψ_m (by norm_num) rfl
    with ⟨ρ1Star, hρ1, hG1, _⟩
  rcases existsUnique_swiptSimulGammaC_eq_Np (φInv := φInv) (ψ := ψ) (h2 := h2) hh1 hP1 hP2.le hN
    hNp (continuous_pow 2).continuousOn continuous_id.continuousOn hφInv_m hψ_m (by norm_num) rfl
    with ⟨ρcStar, hρc, hGc, _⟩
  have ⟨h0_ra, hra_rm, hrm_rb, hrb_1⟩ : 0 < ra ∧ ra < rm ∧ rm < rb ∧ rb < 1 := by
    dsimp [ra, rm, rb, u, v, B, h2, P2, N, Np]; norm_num
  have hR2a_eq : R2f ra = Real.logb 2 u := by
    dsimp [R2f]; rw [swiptSimulRate2Bound_def, swiptIdRate_def, macRate_def,
      show 1 + (1 - ra) * (h2 ^ 2 * P2) / ((1 - ra) * N + Np) = u ^ 2 by
        dsimp [ra, u, B, h2, P2, N, Np]; norm_num, Real.logb_pow]; norm_num; ring
  have hR2b_eq : R2f rb = Real.logb 2 v := by
    dsimp [R2f]; rw [swiptSimulRate2Bound_def, swiptIdRate_def, macRate_def,
      show 1 + (1 - rb) * (h2 ^ 2 * P2) / ((1 - rb) * N + Np) = v ^ 2 by
        dsimp [rb, v, B, h2, P2, N, Np]; norm_num, Real.logb_pow]; norm_num; ring
  have hR2mid : R2f rm = (R2f ra + R2f rb) / 2 := by
    rw [hR2a_eq, hR2b_eq]; dsimp [R2f]
    rw [swiptSimulRate2Bound_def, swiptIdRate_def, macRate_def,
      show 1 + (1 - rm) * (h2 ^ 2 * P2) / ((1 - rm) * N + Np) = u * v by
        dsimp [rm, u, v, B, h2, P2, N, Np]; norm_num,
      Real.logb_mul (by dsimp [u]; norm_num) (by dsimp [v]; norm_num)]; ring
  have hcost_m :=
    swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2.le hN hφInv_m hψ_m rfl
  have hanti := swiptSimulRate2Bound_strictAntiOn_Icc hh2 hP2 hN hNp
  have hρ1_lt_ra : ρ1Star < ra := by
    have hEq1 := (swiptSimulGamma1_eq_Np_iff hP2.le hN hNp hρ1.2.le).mp hG1
    have hlu := Real.log_le_sub_one_of_pos (by dsimp [u]; norm_num : (0 : ℝ) < u)
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 / 1000) (by norm_num)
      (lt_trans (by norm_num : (6 / 10 : ℝ) < 0.6931471803) Real.log_two_gt_d9).le
    have hca : 1 / 300 < C ra := by
      dsimp [C]; rw [swiptSimulCostBound_def, swiptHarvestedPower_def, swiptTotalPower_def]
      dsimp [φInv, ψ, ra, u, B, h1, h2, P1, P2, N, Np]; norm_num
    have hl2 : Real.logb 2 u ≤ 1 / 300 := by
      rw [Real.logb]; linarith [div_le_div_of_nonneg_right (by dsimp [u] at hlu; linarith :
        Real.log u ≤ 2 / 1000) (Real.log_pos one_lt_two).le,
        show (2 / 1000 : ℝ) / (6 / 10) = 1 / 300 by norm_num]
    by_contra hnot
    have hc := hcost_m.monotoneOn ⟨h0_ra.le, by linarith⟩ ⟨hρ1.1.le, hρ1.2.le⟩ (not_lt.mp hnot)
    have hr := hanti.antitoneOn ⟨h0_ra.le, by linarith⟩ ⟨hρ1.1.le, hρ1.2.le⟩ (not_lt.mp hnot)
    exact lt_irrefl _
      (((hca.trans_le hc).trans_eq hEq1).trans_le (hr.trans (hR2a_eq.le.trans hl2)))
  have hrb_lt_ρc : rb < ρcStar := by
    have hEqc := (swiptSimulGammaC_eq_Np_iff hP1.le hP2.le hN hNp hρc.2.le).mp hGc
    have hs : 1 + (1 - rb) * (h1 ^ 2 * P1 + h2 ^ 2 * P2) / ((1 - rb) * N + Np) =
        102001 / 100000 := by dsimp [rb, v, B, h1, h2, P1, P2, N, Np]; norm_num
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (102001 / 100000 : ℝ)⁻¹)
    rw [Real.log_inv] at hl
    have h1' := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2001 / 102001)
      (Real.log_pos one_lt_two)
      (lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 7 / 10))
    have h2' := div_le_div_of_nonneg_right
      (by linarith : 2001 / 102001 ≤ Real.log (102001 / 100000)) (Real.log_pos one_lt_two).le
    have hsum_gt : 10005 / 714007 < swiptSimulSumRateBound h1 h2 P1 P2 N Np rb := by
      rw [swiptSimulSumRateBound_def, swiptIdRate_def, macRate_def, Real.logb, hs,
        ← show (1 / 2 : ℝ) * (2001 / 102001 / (7 / 10)) = 10005 / 714007 by norm_num]
      exact mul_lt_mul_of_pos_left (h1'.trans_le h2') (by norm_num)
    have hcb : C rb < 10005 / 714007 := by
      dsimp [C]; rw [swiptSimulCostBound_def, swiptHarvestedPower_def, swiptTotalPower_def]
      dsimp [φInv, ψ, rb, v, B, h1, h2, P1, P2, N, Np]; norm_num
    by_contra hnot
    have hc := hcost_m.monotoneOn ⟨hρc.1.le, hρc.2.le⟩ ⟨by linarith, hrb_1.le⟩ (not_lt.mp hnot)
    have hs' := (swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2.le hN
      hNp).antitoneOn ⟨hρc.1.le, hρc.2.le⟩ ⟨by linarith, hrb_1.le⟩ (not_lt.mp hnot)
    exact lt_irrefl _
      (lt_trans (lt_of_lt_of_le (lt_of_lt_of_eq (lt_of_lt_of_le hsum_gt hs') hEqc.symm) hc) hcb)
  have hinv (r : ℝ) (hr1 : r ≤ 1) : swiptIdRateInv (h2 ^ 2 * P2) N Np (R2f r) = r := by
    dsimp [R2f]; rw [swiptSimulRate2Bound_def]
    exact swiptIdRateInv_swiptIdRate (mul_pos (sq_pos_of_pos hh2) hP2) hN hNp hr1
  have hR1mid : F (R2f rm) < (F (R2f ra) + F (R2f rb)) / 2 := by
    dsimp [F]; rw [swiptSimulBranch1Rate1_def, swiptSimulBranch1Rate1_def,
      swiptSimulBranch1Rate1_def, hinv rm (by linarith), hinv ra (by linarith), hinv rb hrb_1.le,
      hR2mid]
    have hcost_lt : C rm < (C ra + C rb) / 2 := by
      dsimp [C]; simp only [swiptSimulCostBound_def, swiptHarvestedPower_def, swiptTotalPower_def]
      dsimp [φInv, ψ, ra, rm, rb, u, v, B, h1, h2, P1, P2, N, Np]; norm_num
    dsimp [C] at hcost_lt; linarith
  have hpt (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_lo : ρ1Star ≤ r) (hr_hi : r ≤ ρcStar) :
      R2f r ∈ Set.Icc (R2f ρcStar) (R2f ρ1Star) ∧
      IsSwiptSimulMDRBBranch1 φInv ψ h1 h2 P1 P2 N Np ρ1Star ρcStar r (F (R2f r)) (R2f r) := by
    have hm : R2f r ∈ Set.Icc (R2f ρcStar) (R2f ρ1Star) :=
      ⟨(hanti.le_iff_ge ⟨hρc.1.le, hρc.2.le⟩ ⟨hr0, hr1⟩).mpr hr_hi,
       (hanti.le_iff_ge ⟨hr0, hr1⟩ ⟨hρ1.1.le, hρ1.2.le⟩).mpr hr_lo⟩
    have hB := isSwiptSimulMDRBBranch1_branch1Rate1 (φInv := φInv) (ψ := ψ) (h1 := h1) (P1 := P1)
      hh2 hP2 hN hNp hρ1.1.le (hρ1_lt_ra.le.trans (by linarith)) hρc.2.le hm
    change IsSwiptSimulMDRBBranch1 _ _ _ _ _ _ _ _ _ _ (swiptIdRateInv _ N Np (R2f r)) _ _ at hB
    rw [hinv r hr1] at hB; exact ⟨hm, hB⟩
  rcases hpt ra h0_ra.le (by linarith) hρ1_lt_ra.le (by linarith) with ⟨hma, hBa⟩
  rcases hpt rm (by linarith) (by linarith) (by linarith) (by linarith) with ⟨_, hBm⟩
  rcases hpt rb (by linarith) hrb_1.le (by linarith) hrb_lt_ρc.le with ⟨hmb, hBb⟩
  refine ⟨ρ1Star, hρ1, ρcStar, hρc, hG1, hGc, ⟨hρ1_lt_ra, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, hrb_lt_ρc⟩, hra_rm, hrm_rb, hBa, hBm, hBb, hR2mid,
    hR1mid, fun hconc ↦ ?_⟩
  have hle := hconc.2 hma hmb (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hle
  rw [show (1 / 2 : ℝ) * R2f ra + (1 / 2 : ℝ) * R2f rb = R2f rm by linarith] at hle; linarith
/-- Simultaneous decoding achievable rate region of all pairs $(R_1, R_2)$. -/
def swiptSimulRegion (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ ρ, IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ p.1 p.2}
/-- Definitional expansion of `swiptSimulRegion`. -/
theorem swiptSimulRegion_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    swiptSimulRegion φInv ψ h1 h2 P1 P2 N Np =
      {p | ∃ ρ, IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ p.1 p.2} := by rfl
@[simp] theorem mem_swiptSimulRegion_iff (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) (p : ℝ × ℝ) :
    p ∈ swiptSimulRegion φInv ψ h1 h2 P1 P2 N Np ↔
      ∃ ρ, IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ p.1 p.2 := Iff.rfl
/-- Time-sharing simultaneous decoding maximum departure region as the convex hull. -/
def swiptSimulMaxDepartureRegion (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (swiptSimulRegion φInv ψ h1 h2 P1 P2 N Np)
/-- Definitional expansion of `swiptSimulMaxDepartureRegion`. -/
theorem swiptSimulMaxDepartureRegion_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    swiptSimulMaxDepartureRegion φInv ψ h1 h2 P1 P2 N Np =
      convexHull ℝ (swiptSimulRegion φInv ψ h1 h2 P1 P2 N Np) := by rfl
/-- Convexity of the simultaneous decoding maximum departure region. -/
theorem convex_swiptSimulMaxDepartureRegion (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    Convex ℝ (swiptSimulMaxDepartureRegion φInv ψ h1 h2 P1 P2 N Np) := by
  rw [swiptSimulMaxDepartureRegion_def]; exact convex_convexHull ℝ _
/-- Inclusion of `swiptSimulRegion` inside `swiptSimulMaxDepartureRegion`. -/
theorem subset_swiptSimulMaxDepartureRegion (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    swiptSimulRegion φInv ψ h1 h2 P1 P2 N Np ⊆
      swiptSimulMaxDepartureRegion φInv ψ h1 h2 P1 P2 N Np := by
  rw [swiptSimulMaxDepartureRegion_def]; exact subset_convexHull ℝ _
/-- Global sum-rate bound $p_1 + p_2 \le R_{\mathrm{sum}}(\rho_c^*)$ on time-shared pairs. -/
theorem swiptSimulMaxDepartureRegion_sumRate_le {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρcStar : ℝ} {p : ℝ × ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np)
    (hp : p ∈ swiptSimulMaxDepartureRegion φInv ψ h1 h2 P1 P2 N Np) :
    p.1 + p.2 ≤ swiptSimulSumRateBound h1 h2 P1 P2 N Np ρcStar := by
  let S := swiptSimulSumRateBound h1 h2 P1 P2 N Np ρcStar
  have hEqc := (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρc.2).mp hGc
  have hconv_half : Convex ℝ {q : ℝ × ℝ | q.1 + q.2 ≤ S} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      show a * S + b * S = S by rw [← add_mul, hab, one_mul]]
  have hsub : swiptSimulRegion φInv ψ h1 h2 P1 P2 N Np ⊆ {q : ℝ × ℝ | q.1 + q.2 ≤ S} := by
    rintro q ⟨ρ, hAch⟩
    rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
      ⟨hρ0, hρ1, _, _, _, _, hsum, hcost⟩
    change q.1 + q.2 ≤ S; dsimp [S]; rcases le_total ρ ρcStar with hle | hle
    · linarith [(swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN
        hφInv_m hψ_m hψ0).monotoneOn ⟨hρ0, hρ1⟩ hρc hle]
    · linarith [(swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2
        hN hNp).antitoneOn hρc ⟨hρ0, hρ1⟩ hle]
  rw [swiptSimulMaxDepartureRegion_def] at hp; exact convexHull_min hsub hconv_half hp

end Papers.arxiv_2111_06444
