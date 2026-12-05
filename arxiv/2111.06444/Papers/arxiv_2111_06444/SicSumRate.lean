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

public import Papers.arxiv_2111_06444.SicMDRB
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Classical PS-SWIPT MAC under SIC: Sum-Rate Optimization and Time-Sharing

This module formalizes the SIC sum-rate optimization problem, necessary constraint-saturation
conditions, time-sharing and convex-hull sum-rate bounds, branchwise stationary-point
characterization, and finite-candidate maximum/maximizer characterization from Pouria
Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled Multiple
Access Channel: Effects of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`).

## Main declarations

* `Papers.arxiv_2111_06444.IsSicP2Optimal`, `exists_isSicP2Optimal`,
  `sicP2_optimal_constraints_eq`: global sum-rate optimality predicate, compactness existence, and
  active-constraint characterization.
* `Papers.arxiv_2111_06444.sic_time_sharing_sumRate_le_max`,
  `sic_convexHull_sumRate_le_of_forall`: two-point time-sharing and general convex-hull sum-rate
  upper bounds.
* `Papers.arxiv_2111_06444.sicF1`, `sicF2`, `sicF2Printed`,
  `sumRate_eq_sicF1_of_branch1`, `sumRate_eq_sicF2_of_branch2`: branchwise sum-rate objective
  functions.
* `Papers.arxiv_2111_06444.sicP2_optimal_branch_characterization`,
  `sicP2_optimal_branch_hasDerivAt_zero`, `sicP2_optimal_sumRate_eq_max_candidates`: branchwise
  first-order optimality conditions and finite-candidate `MAX`/`ARGMAX` characterization.
* `Papers.arxiv_2111_06444.sicF2Printed_ne_sicF2_example`: concrete witness separating the
  printed and Branch-2 sum-rate objectives inside the active interval $(\rho_2^*, \rho_c^*)$.

## Source correspondence

* Section II-C, Problem $\mathbf{P2}$ and Lemma 2, lines 345–358:
  `IsSicP2Optimal`, `exists_isSicP2Optimal`, `sicP2_optimal_constraints_eq`.
* Appendix A, equation (59), lines 618–643: `sic_time_sharing_sumRate_le_max`,
  `sic_convexHull_sumRate_le_of_forall`.
* Section II-C, Theorem 4 and equations (22)–(23), lines 359–387:
  `sicF1`, `sicF2`, `sicF2Printed`, `sicP2_optimal_branch_characterization`,
  `sicP2_optimal_branch_hasDerivAt_zero`, `sicP2_optimal_sumRate_eq_max_candidates`,
  `sicF2Printed_ne_sicF2_example`.

## Formalization Notes

* In Theorem 4 (`\label{SIC_sumrate_Theorem}`, unnumbered display at line 380), the printed
  formula for $f_2(x)$ writes $\varphi(g_1(1-x))$ inside $\varphi^{-1}(\psi(x a) - \cdots)$,
  whereas substituting equation (21) requires $\varphi(g_2(1-x))$
  (`sicF2` vs `sicF2Printed`, demonstrated at an interior point in
  `sicF2Printed_ne_sicF2_example`).
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### SIC Sum-Rate Optimality and Active-Constraint Necessary Conditions -/

/-- Global optimality predicate for the SIC sum-rate maximization problem. -/
def IsSicP2Optimal (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) : Prop :=
  IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
    ∀ ρ' R1' R2', IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ' R1' R2' → R1' + R2' ≤ R1 + R2

@[simp, grind =]
theorem isSicP2Optimal_iff (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) :
    IsSicP2Optimal φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ↔
      IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        ∀ ρ' R1' R2', IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ' R1' R2' →
          R1' + R2' ≤ R1 + R2 := Iff.rfl

/-- Existence of a global optimal triple $(\tilde{\rho}, \tilde{R}_1, \tilde{R}_2)$ for the
SIC sum-rate problem by compactness of the achievable region. -/
theorem exists_isSicP2Optimal {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφψ0 : φ 0 + φ 0 ≤ ψ 0) :
    ∃ ρ R1 R2, IsSicP2Optimal φ ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  let B : Set (ℝ × ℝ × ℝ) :=
    Set.Icc 0 1 ×ˢ (Set.Icc 0 (sicG2 h1 h2 P1 P2 N Np 1) ×ˢ Set.Icc 0 (sicG1 h2 P2 N Np 1))
  let F : Set (ℝ × ℝ × ℝ) := {x | IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np x.1 x.2.1 x.2.2}
  let pen (x : ℝ × ℝ × ℝ) : ℝ :=
    max (max (x.2.1 - sicG2 h1 h2 P1 P2 N Np (1 - x.1))
             (x.2.2 - sicG1 h2 P2 N Np (1 - x.1)))
        (φ x.2.1 + φ x.2.2 - ψ (x.1 * swiptTotalPower h1 h2 P1 P2 N))
  have hB_compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF_sub_B : F ⊆ B := by
    rintro ⟨ρ, R1, R2⟩ hx
    change IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 at hx
    rw [isSicAchievableAt_iff] at hx
    rcases hx with ⟨hρ0, hρ1, hR1, hR2, h16, h17, _⟩
    exact ⟨⟨hρ0, hρ1⟩,
      ⟨hR1, le_trans h16 ((sicG2_strictMonoOn_Icc hh1 hP1 (le_of_lt hP2) hN hNp).monotoneOn
        ⟨sub_nonneg.mpr hρ1, sub_le_self 1 hρ0⟩ ⟨zero_le_one, le_rfl⟩ (sub_le_self 1 hρ0))⟩,
      ⟨hR2, le_trans h17 ((sicG1_strictMonoOn_Icc hh2 hP2 hN hNp).monotoneOn
        ⟨sub_nonneg.mpr hρ1, sub_le_self 1 hρ0⟩ ⟨zero_le_one, le_rfl⟩ (sub_le_self 1 hρ0))⟩⟩
  have hF_eq : F = B ∩ {x | pen x ≤ 0} := by
    ext ⟨ρ, R1, R2⟩
    refine ⟨fun hx ↦ ⟨hF_sub_B hx, ?_⟩, fun ⟨⟨⟨hρ0, hρ1⟩, ⟨hR1, _⟩, ⟨hR2, _⟩⟩, hpen⟩ ↦ ?_⟩
    · change IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 at hx
      rw [isSicAchievableAt_iff] at hx
      simp only [Set.mem_ofPred_eq, pen, max_le_iff, sub_nonpos]
      exact ⟨⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩, hx.2.2.2.2.2.2⟩
    · simp only [Set.mem_ofPred_eq, pen, max_le_iff, sub_nonpos] at hpen
      change IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2
      rw [isSicAchievableAt_iff]
      exact ⟨hρ0, hρ1, hR1, hR2, hpen.1.1, hpen.1.2, hpen.2⟩
  have c_ρ : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.1) := continuous_fst
  have c_R1 : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := continuous_fst.comp continuous_snd
  have c_R2 : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.2.2) := continuous_snd.comp continuous_snd
  have h1x_B : Set.MapsTo (fun x : ℝ × ℝ × ℝ ↦ 1 - x.1) B (Set.Icc 0 1) := fun _ hx ↦
    ⟨sub_nonneg.mpr hx.1.2, sub_le_self 1 hx.1.1⟩
  have c_g2_B : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ sicG2 h1 h2 P1 P2 N Np (1 - x.1)) B :=
    (continuousOn_sicG2_Icc (le_of_lt hP1) (le_of_lt hP2) hN hNp).comp
      (continuous_const.sub c_ρ).continuousOn h1x_B
  have c_g1_B : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ sicG1 h2 P2 N Np (1 - x.1)) B :=
    (continuousOn_sicG1_Icc (le_of_lt hP2) hN hNp).comp
      (continuous_const.sub c_ρ).continuousOn h1x_B
  have c_φ1_B : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ φ x.2.1) B :=
    hφ_cont.comp c_R1.continuousOn (fun _ hx ↦ Set.mem_Ici.mpr hx.2.1.1)
  have c_φ2_B : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ φ x.2.2) B :=
    hφ_cont.comp c_R2.continuousOn (fun _ hx ↦ Set.mem_Ici.mpr hx.2.2.1)
  have ha_nonneg := swiptTotalPower_nonneg (h1 := h1) (h2 := h2) (le_of_lt hP1) (le_of_lt hP2) hN
  have c_ψ_B : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ ψ (x.1 * swiptTotalPower h1 h2 P1 P2 N)) B :=
    hψ_cont.comp (c_ρ.mul continuous_const).continuousOn
      (fun _ hx ↦ Set.mem_Ici.mpr (mul_nonneg hx.1.1 ha_nonneg))
  have c_pen : ContinuousOn pen B :=
    ((c_R1.continuousOn.sub c_g2_B).sup (c_R2.continuousOn.sub c_g1_B)).sup
      ((c_φ1_B.add c_φ2_B).sub c_ψ_B)
  have hF_compact : IsCompact F := hB_compact.of_isClosed_subset
    (by rw [hF_eq]; exact c_pen.preimage_isClosed_of_isClosed hB_compact.isClosed isClosed_Iic)
    hF_sub_B
  rcases hF_compact.exists_isMaxOn
    ⟨(0, 0, 0), isSicAchievableAt_zero (le_of_lt hP1) (le_of_lt hP2) hN hNp hφψ0⟩
    (c_R1.add c_R2).continuousOn with ⟨⟨ρ, R1, R2⟩, hAch, hMax⟩
  exact ⟨ρ, R1, R2, hAch, fun ρ' R1' R2' hAch' ↦ @hMax (ρ', R1', R2') hAch'⟩

/-- At any sum-rate optimal SIC point, the decoding-cost budget is saturated and at least one of
the two individual rate constraints holds with equality. -/
theorem sicP2_optimal_constraints_eq {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) (hOpt : IsSicP2Optimal φ ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) ∧
      (R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∨ R2 = sicG1 h2 P2 N Np (1 - ρ)) := by
  refine sic_constraints_eq_of_not_strictly_dominated hh1 hh2 hP1 hP2 hN hNp hφ_cont hψ_cont
    hφ_mono hψ_mono hφ0 hψ0 hOpt.1 ?_
  rintro ⟨ρ', R1', R2', hAch', hlt1, hlt2⟩; linarith [hOpt.2 ρ' R1' R2' hAch']

/-! ### Time-Sharing and Convex-Hull Sum-Rate Bounds -/

/-- Time-sharing between two rate pairs preserves the sum-rate bound given by their maximum. -/
theorem sic_time_sharing_sumRate_le_max {R1s R2s R1h R2h t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * R1s + (1 - t) * R1h) + (t * R2s + (1 - t) * R2h) =
        t * (R1s + R2s) + (1 - t) * (R1h + R2h) ∧
      t * (R1s + R2s) + (1 - t) * (R1h + R2h) ≤ max (R1s + R2s) (R1h + R2h) := by
  refine ⟨by ring, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (R1s + R2s) (R1h + R2h)) ht0
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (R1s + R2s) (R1h + R2h)) (sub_nonneg.mpr ht1)
  linarith

/-- Any point in the convex hull of a set $S \subseteq \mathbb{R}^2$ whose points all have sum
rate at most $M$ also has sum rate at most $M$. -/
theorem sic_convexHull_sumRate_le_of_forall {S : Set (ℝ × ℝ)} {M : ℝ}
    (hS : ∀ q ∈ S, q.1 + q.2 ≤ M) {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) :
    p.1 + p.2 ≤ M := by
  rcases mem_convexHull_iff_exists_fintype.mp hp with
    ⟨ι, hfin, w, z, hw0, hw1, hz, rfl⟩
  calc
    (∑ i, w i • z i).1 + (∑ i, w i • z i).2
        = ∑ i, w i * ((z i).1 + (z i).2) := by
            simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              ← Finset.sum_add_distrib, mul_add]
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hS (z i) (hz i)) (hw0 i)
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

/-- If every point of the direct-order and swapped-order SIC MDRBs has sum rate at most $M$,
then every point of the convex-hull maximum departure region has sum rate at most $M$. -/
theorem sicMaxDepartureRegion_sumRate_le_of_forall {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat M : ℝ}
    (hDirect : ∀ ρ R1 R2, IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 → R1 + R2 ≤ M)
    (hSwapped : ∀ ρ R1 R2,
      IsSicSwappedMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2 → R1 + R2 ≤ M)
    {p : ℝ × ℝ}
    (hp : p ∈ sicMaxDepartureRegion φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat) :
    p.1 + p.2 ≤ M := by
  rw [sicMaxDepartureRegion_def] at hp
  refine sic_convexHull_sumRate_le_of_forall ?_ hp
  rintro q (⟨ρ, hq⟩ | ⟨ρ, hq⟩)
  · exact hDirect ρ q.1 q.2 hq
  · exact hSwapped ρ q.1 q.2 hq

/-! ### Branchwise Sum-Rate Objectives and Stationary-Point Characterization -/

/-- Branch-1 sum-rate objective function
$f_1(x) = \varphi^{-1}(\psi(x a) - \varphi(g_1(1-x))) + g_1(1-x)$. -/
def sicF1 (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG1 h2 P2 N Np (1 - x))) +
    sicG1 h2 P2 N Np (1 - x)

/-- Definitional expansion of `sicF1`. -/
theorem sicF1_def (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    sicF1 φInv φ ψ h1 h2 P1 P2 N Np x =
      φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG1 h2 P2 N Np (1 - x))) +
        sicG1 h2 P2 N Np (1 - x) := by rfl

/-- Branch-2 sum-rate objective function
$f_2(x) = \varphi^{-1}(\psi(x a) - \varphi(g_2(1-x))) + g_2(1-x)$. -/
def sicF2 (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG2 h1 h2 P1 P2 N Np (1 - x))) +
    sicG2 h1 h2 P1 P2 N Np (1 - x)

/-- Definitional expansion of `sicF2`. -/
theorem sicF2_def (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    sicF2 φInv φ ψ h1 h2 P1 P2 N Np x =
      φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG2 h1 h2 P1 P2 N Np (1 - x))) +
        sicG2 h1 h2 P1 P2 N Np (1 - x) := by rfl

/-- Printed display variant of $f_2(x)$ using $\varphi(g_1(1-x))$ inside $\varphi^{-1}$. -/
def sicF2Printed (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG1 h2 P2 N Np (1 - x))) +
    sicG2 h1 h2 P1 P2 N Np (1 - x)

/-- Definitional expansion of `sicF2Printed`. -/
theorem sicF2Printed_def (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    sicF2Printed φInv φ ψ h1 h2 P1 P2 N Np x =
      φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG1 h2 P2 N Np (1 - x))) +
        sicG2 h1 h2 P1 P2 N Np (1 - x) := by rfl

/-- On Branch 1 of the MDRB, the sum rate $R_1 + R_2$ equals `sicF1`. -/
theorem sumRate_eq_sicF1_of_branch1 {φInv φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 : ℝ}
    (hB1 : IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2) :
    R1 + R2 = sicF1 φInv φ ψ h1 h2 P1 P2 N Np ρ := by
  rw [isSicMDRBBranch1_iff] at hB1
  rcases hB1 with ⟨_, _, hR2, hR1⟩; rw [sicF1_def, hR1, hR2]

/-- On Branch 2 of the MDRB, the sum rate $R_1 + R_2$ equals `sicF2`. -/
theorem sumRate_eq_sicF2_of_branch2 {φInv φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 : ℝ}
    (hB2 : IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2) :
    R1 + R2 = sicF2 φInv φ ψ h1 h2 P1 P2 N Np ρ := by
  rw [isSicMDRBBranch2_iff] at hB2
  rcases hB2 with ⟨_, _, hR1, hR2⟩; rw [sicF2_def, hR2, hR1, add_comm]

private lemma sic_deriv_eq_zero_or_endpoints {f : ℝ → ℝ} {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hmax : IsMaxOn f (Set.Icc a b) x) :
    x = a ∨ x = b ∨ (x ∈ Set.Ioo a b ∧ deriv f x = 0) := by
  rcases eq_or_lt_of_le ha with rfl | h1
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hb with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, (hmax.isLocalMax (Icc_mem_nhds h1 h2)).deriv_eq_zero⟩)

/-- Branchwise optimization characterization for the SIC sum-rate problem: every optimal point
belongs to Branch 1 or Branch 2 of the MDRB and is either a branch endpoint or a stationary point
where the branch derivative vanishes. -/
theorem sicP2_optimal_branch_characterization {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1_mem : ρ1 ∈ Set.Icc (0 : ℝ) 1) (hρ2_mem : ρ2 ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ_left : ∀ r ≥ 0, φInv (φ r) = r) (hφ_right : ∀ y ≥ 0, φ (φInv y) = y)
    (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : ψ (ρc * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)))
    (hρ1_eq : ψ (ρ1 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - ρ1)))
    (hρ2_eq : ψ (ρ2 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ2)))
    (hOpt : IsSicP2Optimal φ ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    (∀ x ∈ Set.Icc ρ1 ρc, sicF1 φInv φ ψ h1 h2 P1 P2 N Np x ≤ R1 + R2) ∧
    (∀ x ∈ Set.Icc ρ2 ρc, sicF2 φInv φ ψ h1 h2 P1 P2 N Np x ≤ R1 + R2) ∧
    ((IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 ∧
        R1 + R2 = sicF1 φInv φ ψ h1 h2 P1 P2 N Np ρ ∧
        (ρ = ρ1 ∨ ρ = ρc ∨ (ρ ∈ Set.Ioo ρ1 ρc ∧ deriv (sicF1 φInv φ ψ h1 h2 P1 P2 N Np) ρ = 0))) ∨
     (IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 ∧
        R1 + R2 = sicF2 φInv φ ψ h1 h2 P1 P2 N Np ρ ∧
        (ρ = ρ2 ∨ ρ = ρc ∨
          (ρ ∈ Set.Ioo ρ2 ρc ∧ deriv (sicF2 φInv φ ψ h1 h2 P1 P2 N Np) ρ = 0)))) := by
  have hF1_le : ∀ x ∈ Set.Icc ρ1 ρc, sicF1 φInv φ ψ h1 h2 P1 P2 N Np x ≤ R1 + R2 := fun x hx ↦ by
    let r2 := sicG1 h2 P2 N Np (1 - x)
    let r1 := φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ r2)
    have hB1 : IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc x r1 r2 := by
      rw [isSicMDRBBranch1_iff]; exact ⟨hx.1, hx.2, rfl, rfl⟩
    rw [← sumRate_eq_sicF1_of_branch1 hB1]
    exact hOpt.2 x r1 r2 ((isSicMDRBBranch1_iff_achievable_and_eq hh1 hh2 hP1 hP2 hN hNp hρ1_mem
      hρc_mem hφ_mono hψ_mono hφ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ1_eq).mp hB1).1
  have hF2_le : ∀ x ∈ Set.Icc ρ2 ρc, sicF2 φInv φ ψ h1 h2 P1 P2 N Np x ≤ R1 + R2 := fun x hx ↦ by
    let r1 := sicG2 h1 h2 P1 P2 N Np (1 - x)
    let r2 := φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N) - φ r1)
    have hB2 : IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc x r1 r2 := by
      rw [isSicMDRBBranch2_iff]; exact ⟨hx.1, hx.2, rfl, rfl⟩
    rw [← sumRate_eq_sicF2_of_branch2 hB2]
    exact hOpt.2 x r1 r2 ((isSicMDRBBranch2_iff_achievable_and_eq hh1 hh2 hP1 hP2 hN hNp hρ2_mem
      hρc_mem hφ_mono hψ_mono hφ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ2_eq).mp hB2).1
  refine ⟨hF1_le, hF2_le, ?_⟩
  rcases sicP2_optimal_constraints_eq hh1 hh2 hP1 hP2 hN hNp hφ_cont hψ_cont hφ_mono hψ_mono hφ0
    hψ0 hOpt with ⟨h18_eq, h16_eq | h17_eq⟩
  · have hB2 : IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 :=
      (isSicMDRBBranch2_iff_achievable_and_eq hh1 hh2 hP1 hP2 hN hNp hρ2_mem hρc_mem hφ_mono
        hψ_mono hφ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ2_eq).mpr ⟨hOpt.1, h16_eq, h18_eq⟩
    have hB2' := hB2
    rw [isSicMDRBBranch2_iff] at hB2'
    have hsum := sumRate_eq_sicF2_of_branch2 hB2
    exact Or.inr ⟨hB2, hsum, sic_deriv_eq_zero_or_endpoints hB2'.1 hB2'.2.1
      (fun x hx ↦ hsum ▸ hF2_le x hx)⟩
  · have hB1 : IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 :=
      (isSicMDRBBranch1_iff_achievable_and_eq hh1 hh2 hP1 hP2 hN hNp hρ1_mem hρc_mem hφ_mono
        hψ_mono hφ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ1_eq).mpr ⟨hOpt.1, h17_eq, h18_eq⟩
    have hB1' := hB1
    rw [isSicMDRBBranch1_iff] at hB1'
    have hsum := sumRate_eq_sicF1_of_branch1 hB1
    exact Or.inl ⟨hB1, hsum, sic_deriv_eq_zero_or_endpoints hB1'.1 hB1'.2.1
      (fun x hx ↦ hsum ▸ hF1_le x hx)⟩

private lemma differentiableAt_macRate {u : ℝ} (hu : -1 < u) : DifferentiableAt ℝ macRate u := by
  have hfn : macRate = fun t ↦ (1 / 2 : ℝ) * (Real.log (1 + t) / Real.log 2) :=
    funext fun t ↦ by rw [macRate_def, Real.logb]
  rw [hfn]
  have hlog : DifferentiableAt ℝ (fun t ↦ Real.log (1 + t)) u :=
    ((Real.hasDerivAt_log (by linarith : 1 + u ≠ 0)).comp u
      ((hasDerivAt_id u).const_add 1)).differentiableAt
  exact (hlog.div_const _).const_mul _

private lemma differentiableAt_sicG1_one_sub {h P N Np x : ℝ}
    (hP : 0 ≤ P) (hN : 0 ≤ N) (hNp : 0 < Np) (hx : x < 1) :
    DifferentiableAt ℝ (fun t ↦ sicG1 h P N Np (1 - t)) x := by
  have hfn : (fun t ↦ sicG1 h P N Np (1 - t)) =
      fun t ↦ macRate ((1 - t) * (h ^ 2 * P) / ((1 - t) * N + Np)) :=
    funext fun t ↦ sicG1_def h P N Np (1 - t)
  rw [hfn]
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hd : 0 < (1 - x) * N + Np := by positivity
  have hq : 0 ≤ (1 - x) * (h ^ 2 * P) / ((1 - x) * N + Np) := by positivity
  have hinner : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - t) * (h ^ 2 * P) / ((1 - t) * N + Np)) x :=
    (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).mul_const (h ^ 2 * P)).div
      ((((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).mul_const N).add_const Np)
      (ne_of_gt hd)
  exact (differentiableAt_macRate (by linarith)).comp x hinner

private lemma differentiableAt_sicG2_one_sub {h1 h2 P1 P2 N Np x : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hx : x < 1) :
    DifferentiableAt ℝ (fun t ↦ sicG2 h1 h2 P1 P2 N Np (1 - t)) x := by
  have hfn : (fun t ↦ sicG2 h1 h2 P1 P2 N Np (1 - t)) =
      fun t ↦ sicG1 h1 P1 (sicNu h2 P2 N) Np (1 - t) :=
    funext fun t ↦ sicG2_eq_sicG1 h1 h2 P1 P2 N Np (1 - t)
  rw [hfn]
  exact differentiableAt_sicG1_one_sub hP1 (sicNu_nonneg hP2 hN) hNp hx

/-- `HasDerivAt` version of the branchwise optimality characterization: whenever $\psi$,
$\varphi$, and $\varphi^{-1}$ are differentiable at an interior optimal point, the branch
objective satisfies `HasDerivAt ... 0 ρ`. -/
theorem sicP2_optimal_branch_hasDerivAt_zero {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1_mem : ρ1 ∈ Set.Icc (0 : ℝ) 1) (hρ2_mem : ρ2 ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ_left : ∀ r ≥ 0, φInv (φ r) = r) (hφ_right : ∀ y ≥ 0, φ (φInv y) = y)
    (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : ψ (ρc * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)))
    (hρ1_eq : ψ (ρ1 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - ρ1)))
    (hρ2_eq : ψ (ρ2 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ2)))
    (hOpt : IsSicP2Optimal φ ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    (IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 ∧
      R1 + R2 = sicF1 φInv φ ψ h1 h2 P1 P2 N Np ρ ∧
      (ρ = ρ1 ∨ ρ = ρc ∨
        (ρ ∈ Set.Ioo ρ1 ρc ∧
          (DifferentiableAt ℝ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) →
           DifferentiableAt ℝ φ (sicG1 h2 P2 N Np (1 - ρ)) →
           DifferentiableAt ℝ φInv
             (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG1 h2 P2 N Np (1 - ρ))) →
           HasDerivAt (sicF1 φInv φ ψ h1 h2 P1 P2 N Np) 0 ρ)))) ∨
    (IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 ∧
      R1 + R2 = sicF2 φInv φ ψ h1 h2 P1 P2 N Np ρ ∧
      (ρ = ρ2 ∨ ρ = ρc ∨
        (ρ ∈ Set.Ioo ρ2 ρc ∧
          (DifferentiableAt ℝ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) →
           DifferentiableAt ℝ φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ)) →
           DifferentiableAt ℝ φInv
             (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) - φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ))) →
           HasDerivAt (sicF2 φInv φ ψ h1 h2 P1 P2 N Np) 0 ρ)))) := by
  rcases (sicP2_optimal_branch_characterization hh1 hh2 hP1 hP2 hN hNp hρ1_mem hρ2_mem hρc_mem
    hφ_cont hψ_cont hφ_mono hψ_mono hφ0 hψ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ1_eq hρ2_eq
    hOpt).2.2 with ⟨hB1, hsum, hstat⟩ | ⟨hB2, hsum, hstat⟩
  · refine Or.inl ⟨hB1, hsum, ?_⟩
    rcases hstat with rfl | rfl | ⟨hIoo, hderiv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨hIoo, fun hψd hφd hφInvd ↦ ?_⟩)
      have hg1 : DifferentiableAt ℝ (fun t ↦ sicG1 h2 P2 N Np (1 - t)) ρ :=
        differentiableAt_sicG1_one_sub hP2.le hN hNp (lt_of_lt_of_le hIoo.2 hρc_mem.2)
      have hψa : DifferentiableAt ℝ (fun t ↦ ψ (t * swiptTotalPower h1 h2 P1 P2 N)) ρ :=
        hψd.comp ρ (differentiableAt_id.mul_const _)
      have hdiff : DifferentiableAt ℝ (sicF1 φInv φ ψ h1 h2 P1 P2 N Np) ρ := by
        rw [show sicF1 φInv φ ψ h1 h2 P1 P2 N Np =
            fun t ↦ φInv (ψ (t * swiptTotalPower h1 h2 P1 P2 N) -
              φ (sicG1 h2 P2 N Np (1 - t))) + sicG1 h2 P2 N Np (1 - t) from
          funext (sicF1_def φInv φ ψ h1 h2 P1 P2 N Np)]
        exact (hφInvd.comp ρ (hψa.sub (hφd.comp ρ hg1))).add hg1
      have hd := hdiff.hasDerivAt
      rwa [hderiv] at hd
  · refine Or.inr ⟨hB2, hsum, ?_⟩
    rcases hstat with rfl | rfl | ⟨hIoo, hderiv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨hIoo, fun hψd hφd hφInvd ↦ ?_⟩)
      have hg2 : DifferentiableAt ℝ (fun t ↦ sicG2 h1 h2 P1 P2 N Np (1 - t)) ρ :=
        differentiableAt_sicG2_one_sub hP1.le hP2.le hN hNp (lt_of_lt_of_le hIoo.2 hρc_mem.2)
      have hψa : DifferentiableAt ℝ (fun t ↦ ψ (t * swiptTotalPower h1 h2 P1 P2 N)) ρ :=
        hψd.comp ρ (differentiableAt_id.mul_const _)
      have hdiff : DifferentiableAt ℝ (sicF2 φInv φ ψ h1 h2 P1 P2 N Np) ρ := by
        rw [show sicF2 φInv φ ψ h1 h2 P1 P2 N Np =
            fun t ↦ φInv (ψ (t * swiptTotalPower h1 h2 P1 P2 N) -
              φ (sicG2 h1 h2 P1 P2 N Np (1 - t))) + sicG2 h1 h2 P1 P2 N Np (1 - t) from
          funext (sicF2_def φInv φ ψ h1 h2 P1 P2 N Np)]
        exact (hφInvd.comp ρ (hψa.sub (hφd.comp ρ hg2))).add hg2
      have hd := hdiff.hasDerivAt
      rwa [hderiv] at hd

/-- Finite-candidate maximum and maximizer characterization for the SIC sum-rate problem over the
branch endpoints and interior stationary points of `sicF1` and `sicF2`. -/
theorem sicP2_optimal_sumRate_eq_max_candidates {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 : ℝ} {S1 S2 : Finset ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1_mem : ρ1 ∈ Set.Icc (0 : ℝ) 1) (hρ2_mem : ρ2 ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ_left : ∀ r ≥ 0, φInv (φ r) = r) (hφ_right : ∀ y ≥ 0, φ (φInv y) = y)
    (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : ψ (ρc * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)))
    (hρ1_eq : ψ (ρ1 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - ρ1)))
    (hρ2_eq : ψ (ρ2 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ2)))
    (hS1_sub : ∀ x ∈ S1, x ∈ Set.Ioo ρ1 ρc)
    (hS1_crit : ∀ x ∈ Set.Ioo ρ1 ρc, deriv (sicF1 φInv φ ψ h1 h2 P1 P2 N Np) x = 0 → x ∈ S1)
    (hS2_sub : ∀ x ∈ S2, x ∈ Set.Ioo ρ2 ρc)
    (hS2_crit : ∀ x ∈ Set.Ioo ρ2 ρc, deriv (sicF2 φInv φ ψ h1 h2 P1 P2 N Np) x = 0 → x ∈ S2)
    (hOpt : IsSicP2Optimal φ ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    let cand1 : Finset ℝ := {ρ1, ρc} ∪ S1
    let cand2 : Finset ℝ := {ρ2, ρc} ∪ S2
    R1 + R2 =
        max (cand1.sup' ⟨ρ1, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
              (sicF1 φInv φ ψ h1 h2 P1 P2 N Np))
            (cand2.sup' ⟨ρ2, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
              (sicF2 φInv φ ψ h1 h2 P1 P2 N Np)) ∧
      ((ρ ∈ cand1 ∧ sicF1 φInv φ ψ h1 h2 P1 P2 N Np ρ = R1 + R2) ∨
       (ρ ∈ cand2 ∧ sicF2 φInv φ ψ h1 h2 P1 P2 N Np ρ = R1 + R2)) := by
  intro cand1 cand2
  have hc1 : cand1.Nonempty := ⟨ρ1, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  have hc2 : cand2.Nonempty := ⟨ρ2, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  rcases sic_rho_le_of_eq hh1 hh2 hP1 hP2 hN hNp hρ1_mem hρ2_mem hρc_mem hφ_mono hψ_mono hφ0
    hρc_eq hρ1_eq hρ2_eq with ⟨hρ1_le_ρc, hρ2_le_ρc⟩
  rcases sicP2_optimal_branch_characterization hh1 hh2 hP1 hP2 hN hNp hρ1_mem hρ2_mem hρc_mem
    hφ_cont hψ_cont hφ_mono hψ_mono hφ0 hψ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ1_eq hρ2_eq
    hOpt with ⟨hF1_le, hF2_le, hbranch⟩
  have hsup1_le : cand1.sup' hc1 (sicF1 φInv φ ψ h1 h2 P1 P2 N Np) ≤ R1 + R2 := by
    refine Finset.sup'_le _ _ fun x hx ↦ hF1_le x ?_
    rcases Finset.mem_union.mp hx with hx0 | hxS
    · rcases Finset.mem_insert.mp hx0 with rfl | hx1
      · exact ⟨le_rfl, hρ1_le_ρc⟩
      · rw [Finset.mem_singleton.mp hx1]; exact ⟨hρ1_le_ρc, le_rfl⟩
    · exact ⟨(hS1_sub x hxS).1.le, (hS1_sub x hxS).2.le⟩
  have hsup2_le : cand2.sup' hc2 (sicF2 φInv φ ψ h1 h2 P1 P2 N Np) ≤ R1 + R2 := by
    refine Finset.sup'_le _ _ fun x hx ↦ hF2_le x ?_
    rcases Finset.mem_union.mp hx with hx0 | hxS
    · rcases Finset.mem_insert.mp hx0 with rfl | hx1
      · exact ⟨le_rfl, hρ2_le_ρc⟩
      · rw [Finset.mem_singleton.mp hx1]; exact ⟨hρ2_le_ρc, le_rfl⟩
    · exact ⟨(hS2_sub x hxS).1.le, (hS2_sub x hxS).2.le⟩
  have hmax_le := max_le hsup1_le hsup2_le
  rcases hbranch with ⟨_, hsum, hstat⟩ | ⟨_, hsum, hstat⟩
  · have hmem : ρ ∈ cand1 := by
      rcases hstat with rfl | rfl | ⟨hIoo, hderiv⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (hS1_crit ρ hIoo hderiv)
    have hle_sup : sicF1 φInv φ ψ h1 h2 P1 P2 N Np ρ ≤
        cand1.sup' hc1 (sicF1 φInv φ ψ h1 h2 P1 P2 N Np) :=
      Finset.le_sup' (f := sicF1 φInv φ ψ h1 h2 P1 P2 N Np) hmem
    exact ⟨le_antisymm (by rw [hsum]; exact le_trans hle_sup (le_max_left _ _)) hmax_le,
      Or.inl ⟨hmem, hsum.symm⟩⟩
  · have hmem : ρ ∈ cand2 := by
      rcases hstat with rfl | rfl | ⟨hIoo, hderiv⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (hS2_crit ρ hIoo hderiv)
    have hle_sup : sicF2 φInv φ ψ h1 h2 P1 P2 N Np ρ ≤
        cand2.sup' hc2 (sicF2 φInv φ ψ h1 h2 P1 P2 N Np) :=
      Finset.le_sup' (f := sicF2 φInv φ ψ h1 h2 P1 P2 N Np) hmem
    exact ⟨le_antisymm (by rw [hsum]; exact le_trans hle_sup (le_max_right _ _)) hmax_le,
      Or.inr ⟨hmem, hsum.symm⟩⟩

/-- Concrete interior witness separating the printed display formula `sicF2Printed` from the
actual Branch-2 sum-rate function `sicF2`: for $h_1 = 2, h_2 = 1$ ($h_2 < h_1$), $P_1 = P_2 = 1$,
$N = 1/100$, $N_p = 1$, $\varphi(R) = 2^{2R} - 1$ (`expCost 1`), $\psi = \mathrm{id}$
(`linearEH 1`), the evaluation point $x = 1/3$ lies strictly in $(\rho_2^*, \rho_c^*)$ while
`sicF2Printed` and `sicF2` disagree. -/
theorem sicF2Printed_ne_sicF2_example :
    ∃ ρc ρ1 ρ2,
      ρc ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ρ1 < ρc ∧ ρ2 < ρc ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (linearEH 1 (x * swiptTotalPower 2 1 1 1 (1 / 100)) ≤
          expCost 1 (sicG2 2 1 1 1 (1 / 100) 1 (1 - x)) +
            expCost 1 (sicG1 1 1 (1 / 100) 1 (1 - x)) ↔ x ≤ ρc) ∧
        (expCost 1 (sicG2 2 1 1 1 (1 / 100) 1 (1 - x)) ≤
          linearEH 1 (x * swiptTotalPower 2 1 1 1 (1 / 100)) ↔ ρ2 ≤ x)) ∧
      (1 / 3 : ℝ) ∈ Set.Ioo ρ2 ρc ∧
      sicF2Printed (expCostInv 1) (expCost 1) (linearEH 1) 2 1 1 1 (1 / 100) 1 (1 / 3) ≠
        sicF2 (expCostInv 1) (expCost 1) (linearEH 1) 2 1 1 1 (1 / 100) 1 (1 / 3) := by
  rcases sic_rho_thresholds_exist_unique (φ := expCost 1) (ψ := linearEH 1)
    (h1 := 2) (h2 := 1) (P1 := 1) (P2 := 1) (N := 1 / 100) (Np := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (continuous_expCost 1).continuousOn (continuousOn_linearEH_Ici 1)
    ((expCost_strictMono zero_lt_one).strictMonoOn _) (linearEH_strictMonoOn_Ici zero_lt_one)
    (expCost_zero 1) (linearEH_zero 1) with
    ⟨ρc, ρ1, ρ2, hρc_mem, hρ1_mem, hρ2_mem, hρ1_lt, hρ2_lt, hρc_char, _, hρ2_char, _⟩
  have hx_mem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha : swiptTotalPower 2 1 1 1 (1 / 100) = 501 / 100 := by
    rw [swiptTotalPower_def]; norm_num
  have hg1 : sicG1 1 1 (1 / 100) 1 (1 - 1 / 3) = macRate (100 / 151) := by
    rw [sicG1_def]; congr 1; norm_num
  have hg2 : sicG2 2 1 1 1 (1 / 100) 1 (1 - 1 / 3) = macRate (400 / 251) := by
    rw [sicG2_def, sicNu_def]; congr 1; norm_num
  have hφg1 : expCost 1 (sicG1 1 1 (1 / 100) 1 (1 - 1 / 3)) = 100 / 151 := by
    rw [hg1, expCost_macRate (by norm_num)]; norm_num
  have hφg2 : expCost 1 (sicG2 2 1 1 1 (1 / 100) 1 (1 - 1 / 3)) = 400 / 251 := by
    rw [hg2, expCost_macRate (by norm_num)]; norm_num
  have hψ : linearEH 1 ((1 / 3 : ℝ) * swiptTotalPower 2 1 1 1 (1 / 100)) = 167 / 100 := by
    rw [ha, linearEH_def]; norm_num
  have hρ2_lt_x : ρ2 < 1 / 3 := by
    by_contra hle
    have h1 := (hρ2_char (1 / 3) hx_mem).2.1.mpr (not_lt.mp hle)
    rw [hψ, hφg2] at h1; norm_num at h1
  have hx_lt_ρc : 1 / 3 < ρc := by
    by_contra hle
    have h1 := (hρc_char (1 / 3) hx_mem).2.2.mpr (not_lt.mp hle)
    rw [hψ, hφg2, hφg1] at h1; norm_num at h1
  refine ⟨ρc, ρ1, ρ2, hρc_mem, hρ1_mem, hρ2_mem, hρ1_lt, hρ2_lt,
    fun x hx ↦ ⟨(hρc_char x hx).2.1, (hρ2_char x hx).2.2⟩, ⟨hρ2_lt_x, hx_lt_ρc⟩, ?_⟩
  rw [sicF2Printed_def, sicF2_def, hψ, hφg1, hφg2, expCostInv_def, expCostInv_def]
  intro heq
  have h1 : macRate ((167 / 100 - 100 / 151) / 1) = macRate ((167 / 100 - 400 / 251) / 1) := by
    linarith
  have h2 := (macRate_eq_macRate_iff (by norm_num) (by norm_num)).mp h1
  norm_num at h2

end Papers.arxiv_2111_06444
