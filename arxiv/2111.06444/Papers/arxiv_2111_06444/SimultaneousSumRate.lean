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

public import Papers.arxiv_2111_06444.SimultaneousMDRB

/-!
# Classical PS-SWIPT MAC: Simultaneous Decoding Sum-Rate Maximization

This module formalizes the simultaneous decoding sum-rate maximization problem $\mathbf{P1}$, its
active-constraint structure, existence and uniqueness of the optimal power-splitting factor and
optimal sum rate, equivalence with the MDRB threshold $\rho_c^*$, and the closed-form linear
energy-harvesting / exponential decoding-cost solution from Section II-B of Pouria
Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled Multiple
Access Channel: Effects of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`).

## Main declarations

* `Papers.arxiv_2111_06444.IsSwiptP1Optimal`,
  `Papers.arxiv_2111_06444.exists_isSwiptP1Optimal`,
  `Papers.arxiv_2111_06444.isSwiptSimulMDRB_of_isSwiptP1Optimal`,
  `Papers.arxiv_2111_06444.isSwiptSimulMDRBBranch3_of_isSwiptP1Optimal`: global sum-rate
  optimality predicate, existence of an optimal tuple, and membership on MDRB Branch 3.
* `Papers.arxiv_2111_06444.swiptP1_optimal_constraints_eq`,
  `Papers.arxiv_2111_06444.swiptP1_optimal_harvested_power_eq`: active-constraint equalities at
  any sum-rate optimal tuple.
* `Papers.arxiv_2111_06444.swiptP1_optimal_ps_factor_unique`: existence and uniqueness of the
  optimal power-splitting factor $\tilde{\rho} \in (0, 1) \subseteq [0, 1]$ and optimal sum rate
  $\tilde{R}_1 + \tilde{R}_2$.
* `Papers.arxiv_2111_06444.swiptP1_optimal_eq_gammaC_root_and_sumRate_le`: identity
  $\tilde{\rho} = \rho_c^*$ and upper bound $\tilde{R}_1 + \tilde{R}_2 \le \varphi^{-1}(\psi(a))$.
* `Papers.arxiv_2111_06444.swiptLinearOptimalRho`,
  `Papers.arxiv_2111_06444.swiptLinearOptimalRho_solves_P1`,
  `Papers.arxiv_2111_06444.isSwiptP1Optimal_iff_rho_eq_swiptLinearOptimalRho_zero_noise`,
  `Papers.arxiv_2111_06444.isSwiptP1Optimal_zero_noise_iff_branch3`: closed-form optimal
  power-splitting factor under linear EH, exponential decoding cost, and negligible antenna noise.

## Source correspondence

* Section II-B, Problem $\mathbf{P1}$, equations (13)–(14), lines 238–244:
  `IsSwiptP1Optimal`, `exists_isSwiptP1Optimal`, `isSwiptSimulMDRB_of_isSwiptP1Optimal`,
  `isSwiptSimulMDRBBranch3_of_isSwiptP1Optimal`.
* Section II-B, Lemma 1, lines 246–254: `swiptP1_optimal_constraints_eq`,
  `swiptP1_optimal_harvested_power_eq`.
* Section II-B, Theorem 2, equations (15)–(16), lines 256–270:
  `swiptP1_optimal_ps_factor_unique`.
* Section II-B, Remark 3, lines 272–274: `swiptP1_optimal_eq_gammaC_root_and_sumRate_le`.
* Section II-B, Remark 4, lines 276–285:
  `swiptLinearOptimalRho`, `swiptLinearOptimalRho_mem_Ioo`, `swiptLinearOptimalRho_mem_Icc`,
  `swiptLinearOptimalRho_solves_P1`,
  `isSwiptP1Optimal_iff_rho_eq_swiptLinearOptimalRho_zero_noise`,
  `isSwiptP1Optimal_zero_noise_iff_branch3`.

## Formalization Notes

* None in Problem $\mathbf{P1}$, Lemma 1, Theorem 2, Remark 3, or Remark 4 of Section II-B.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Sum-Rate Maximization Problem, MDRB Membership, and Active Constraints -/

/-- Global sum-rate optimality predicate for simultaneous decoding: $(\rho, R_1, R_2)$ is
simultaneously achievable and maximizes $R_1 + R_2$ over all achievable tuples. -/
def IsSwiptP1Optimal (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) : Prop :=
  IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
  ∀ ρ' R1' R2',
    IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ' R1' R2' → R1' + R2' ≤ R1 + R2

@[simp, grind =]
theorem isSwiptP1Optimal_iff (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) :
    IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ↔
      IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
      ∀ ρ' R1' R2',
        IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ' R1' R2' →
        R1' + R2' ≤ R1 + R2 := Iff.rfl

/-- Every sum-rate optimal tuple lies on the simultaneous decoding MDRB. -/
theorem isSwiptSimulMDRB_of_isSwiptP1Optimal {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hOpt : IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  rw [isSwiptSimulMDRB_iff]
  refine ⟨hOpt.1, fun ⟨ρ', R1', R2', hAch', h1lt, h2lt⟩ ↦ ?_⟩
  linarith [hOpt.2 ρ' R1' R2' hAch']

private lemma exists_isSwiptP1Optimal_at_root {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρTilde : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hψ0 : ψ 0 = 0) (hρ_mem : ρTilde ∈ Set.Icc (0 : ℝ) 1)
    (hEq : swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρTilde =
      swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde) :
    ∃ R1Tilde R2Tilde,
      IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρTilde R1Tilde R2Tilde ∧
      R1Tilde + R2Tilde = swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde := by
  let S := swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde
  let B1 := swiptSimulRate1Bound h1 P1 N Np ρTilde
  let B2 := swiptSimulRate2Bound h2 P2 N Np ρTilde
  let R1Tilde := min B1 S
  let R2Tilde := S - R1Tilde
  have hS0 : 0 ≤ S := swiptSimulSumRateBound_nonneg hP1.le hP2 hN hNp hρ_mem.2
  have hB1_0 : 0 ≤ B1 := swiptSimulRate1Bound_nonneg hP1.le hN hNp hρ_mem.2
  have hS_le : S ≤ B1 + B2 := swiptSimulSumRateBound_le_add hP1.le hP2 hN hNp hρ_mem.2
  have hR2_le_B2 : R2Tilde ≤ B2 := by
    dsimp [R2Tilde, R1Tilde]; rcases le_total B1 S with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]
      linarith [swiptSimulRate2Bound_nonneg (h2 := h2) hP2 hN hNp hρ_mem.2]
  have hsum : R1Tilde + R2Tilde = S := add_sub_cancel _ _
  have hAch : IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρTilde R1Tilde R2Tilde :=
    (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hρ_mem.1, hρ_mem.2, le_min hB1_0 hS0, sub_nonneg.mpr (min_le_right _ _),
        min_le_left _ _, hR2_le_B2, le_of_eq hsum, by linarith⟩
  refine ⟨R1Tilde, R2Tilde, ⟨hAch, fun ρ' R1' R2' hAch' ↦ ?_⟩, hsum⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch' with
    ⟨hρ'0, hρ'1, _, _, _, _, h8', h9'⟩
  have hρ'_mem : ρ' ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ'0, hρ'1⟩
  rcases le_total ρ' ρTilde with hle | hle
  · linarith [(swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN
      hφInv_mono hψ_mono hψ0).monotoneOn hρ'_mem hρ_mem hle]
  · linarith [(swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2
      hN hNp).antitoneOn hρ_mem hρ'_mem hle]

/-- Existence of a global sum-rate optimal tuple $(\tilde{\rho}, \tilde{R}_1, \tilde{R}_2)$ for
simultaneous decoding. -/
theorem exists_isSwiptP1Optimal {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) :
    ∃ ρ R1 R2, IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  rcases existsUnique_swiptSimulGammaC_eq_Np hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 with ⟨ρTilde, hρ_Ioo, hGc, _⟩
  have hρ_mem : ρTilde ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_Ioo.1.le, hρ_Ioo.2.le⟩
  have hEq := (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρ_mem.2).mp hGc
  rcases exists_isSwiptP1Optimal_at_root hh1 hP1 hP2 hN hNp hφInv_mono hψ_mono hψ0 hρ_mem hEq
    with ⟨R1, R2, hOpt, _⟩
  exact ⟨ρTilde, R1, R2, hOpt⟩

/-- At any global sum-rate optimal tuple $(\rho, R_1, R_2)$, both the harvested-energy
decoding-cost rate constraint and the information-decoding sum-rate constraint hold with
equality. -/
theorem swiptP1_optimal_constraints_eq {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hOpt : IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    R1 + R2 = swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ ∧
    R1 + R2 = swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ := by
  rcases existsUnique_swiptSimulGammaC_eq_Np hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 with ⟨ρTilde, hρT_Ioo, hGc, _⟩
  have hρT_mem : ρTilde ∈ Set.Icc (0 : ℝ) 1 := ⟨hρT_Ioo.1.le, hρT_Ioo.2.le⟩
  have hEq := (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρT_mem.2).mp hGc
  rcases exists_isSwiptP1Optimal_at_root hh1 hP1 hP2 hN hNp hφInv_mono hψ_mono hψ0 hρT_mem hEq
    with ⟨R1T, R2T, ⟨hAchT, _⟩, hsumT⟩
  rcases hOpt with ⟨hAch, hMax⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
    ⟨hρ0, hρ1, _, _, _, _, h8, h9⟩
  have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0, hρ1⟩
  have hge : swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde ≤ R1 + R2 := by
    rw [← hsumT]; exact hMax ρTilde R1T R2T hAchT
  have hρ_eq : ρ = ρTilde := by
    rcases lt_trichotomy ρ ρTilde with hlt | hEq_ρ | hgt
    · linarith [swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN
        hφInv_mono hψ_mono hψ0 hρ_mem hρT_mem hlt]
    · exact hEq_ρ
    · linarith [swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2 hN hNp
        hρT_mem hρ_mem hgt]
  subst hρ_eq; exact ⟨by linarith, by linarith⟩

/-- Power-domain harvested-energy consumption equality $\varphi(R_1 + R_2) = P_{\mathrm{EH}}$ at
any global sum-rate optimal tuple. -/
theorem swiptP1_optimal_harvested_power_eq {φ φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (hφ_right_inv : ∀ P ≥ 0, φ (φInv P) = P)
    (hOpt : IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    φ (R1 + R2) = swiptHarvestedPower ψ h1 h2 P1 P2 N ρ := by
  rcases swiptP1_optimal_constraints_eq hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hOpt with ⟨hCost, _⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hOpt.1 with ⟨hρ0, _⟩
  have hPin : 0 ≤ ρ * swiptTotalPower h1 h2 P1 P2 N :=
    mul_nonneg hρ0 (swiptTotalPower_nonneg hP1.le hP2 hN)
  have hPeh : 0 ≤ swiptHarvestedPower ψ h1 h2 P1 P2 N ρ := by
    rw [swiptHarvestedPower_def]
    have h := hψ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hPin) hPin
    rwa [hψ0] at h
  rw [hCost, swiptSimulCostBound_def, hφ_right_inv _ hPeh]

/-! ### Unique Optimal Power-Splitting Factor, MDRB Branch 3, and Linear-Exponential Solution -/

/-- Existence and uniqueness of the optimal power-splitting factor $\tilde{\rho} \in (0, 1)
\subseteq [0, 1]$ solving $\varphi(g((1 - \rho)(a - N) / ((1 - \rho) N + N_p))) = \psi(\rho a)$
and uniqueness of the optimal sum rate $\tilde{R}_1 + \tilde{R}_2$. -/
theorem swiptP1_optimal_ps_factor_unique {φ φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ_left_inv : ∀ R ≥ 0, φInv (φ R) = R) (hφ_right_inv : ∀ P ≥ 0, φ (φInv P) = P) :
    ∃ ρTilde ∈ Set.Ioo (0 : ℝ) 1,
      φ (macRate ((1 - ρTilde) * (swiptTotalPower h1 h2 P1 P2 N - N) /
          ((1 - ρTilde) * N + Np))) = ψ (ρTilde * swiptTotalPower h1 h2 P1 P2 N) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        φ (macRate ((1 - y) * (swiptTotalPower h1 h2 P1 P2 N - N) /
            ((1 - y) * N + Np))) = ψ (y * swiptTotalPower h1 h2 P1 P2 N) → y = ρTilde) ∧
      (∃ R1Tilde R2Tilde, IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρTilde R1Tilde R2Tilde) ∧
      (∀ ρ R1 R2, IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 → ρ = ρTilde ∧
        R1 + R2 = macRate ((1 - ρTilde) * (swiptTotalPower h1 h2 P1 P2 N - N) /
          ((1 - ρTilde) * N + Np))) := by
  have hψ_nonneg : ∀ x ≥ 0, 0 ≤ ψ x := fun x hx ↦ by
    have hle := hψ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    rwa [hψ0] at hle
  have ha : 0 ≤ swiptTotalPower h1 h2 P1 P2 N := swiptTotalPower_nonneg hP1.le hP2 hN
  have h_eq14_iff : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      φ (macRate ((1 - y) * (swiptTotalPower h1 h2 P1 P2 N - N) / ((1 - y) * N + Np))) =
        ψ (y * swiptTotalPower h1 h2 P1 P2 N) ↔
      swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np y = Np := by
    intro y hy
    rw [swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hy.2, swiptTotalPower_sub_noise,
      ← swiptIdRate_def, ← swiptSimulSumRateBound_def, swiptSimulCostBound_def,
      swiptHarvestedPower_def]
    have hS0 := swiptSimulSumRateBound_nonneg (h1 := h1) (h2 := h2) hP1.le hP2 hN hNp hy.2
    have hψy : 0 ≤ ψ (y * swiptTotalPower h1 h2 P1 P2 N) := hψ_nonneg _ (mul_nonneg hy.1 ha)
    exact ⟨fun hφ ↦ by have := congrArg φInv hφ; rw [hφ_left_inv _ hS0] at this; exact this.symm,
      fun hInv ↦ by have := congrArg φ hInv; rw [hφ_right_inv _ hψy] at this; exact this.symm⟩
  rcases existsUnique_swiptSimulGammaC_eq_Np hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 with ⟨ρTilde, hρT_Ioo, hGc, hUniq⟩
  have hρT_mem : ρTilde ∈ Set.Icc (0 : ℝ) 1 := ⟨hρT_Ioo.1.le, hρT_Ioo.2.le⟩
  have hEq := (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρT_mem.2).mp hGc
  rcases exists_isSwiptP1Optimal_at_root hh1 hP1 hP2 hN hNp hφInv_mono hψ_mono hψ0 hρT_mem hEq
    with ⟨R1T, R2T, hOptT, _⟩
  refine ⟨ρTilde, hρT_Ioo, (h_eq14_iff ρTilde hρT_mem).mpr hGc,
    fun y hy h14 ↦ hUniq y hy ((h_eq14_iff y hy).mp h14),
    ⟨R1T, R2T, hOptT⟩, fun ρ R1 R2 hOpt ↦ ?_⟩
  rcases swiptP1_optimal_constraints_eq hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hOpt with ⟨hCost, hSum⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hOpt.1 with ⟨hρ0, hρ1, _⟩
  have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0, hρ1⟩
  have hGρ : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρ = Np :=
    (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρ_mem.2).mpr (by linarith)
  have hρ_eq : ρ = ρTilde := hUniq ρ hρ_mem hGρ
  subst hρ_eq
  rw [swiptTotalPower_sub_noise, ← swiptIdRate_def, ← swiptSimulSumRateBound_def]
  exact ⟨rfl, hSum⟩

/-- At any sum-rate optimal tuple $(\rho, R_1, R_2)$, $\Gamma_c(\rho) = N_p$ so $\rho = \rho_c^*$,
and the optimal sum rate satisfies $R_1 + R_2 \le \varphi^{-1}(\psi(a))$. -/
theorem swiptP1_optimal_eq_gammaC_root_and_sumRate_le {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρcStar ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (hρc_mem : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np)
    (hOpt : IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρ = Np ∧ ρ = ρcStar ∧
    R1 + R2 ≤ φInv (ψ (swiptTotalPower h1 h2 P1 P2 N)) := by
  rcases swiptP1_optimal_constraints_eq hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hOpt with ⟨hCost, hSum⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hOpt.1 with ⟨hρ0, hρ1, _⟩
  have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0, hρ1⟩
  have hGρ : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρ = Np :=
    (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρ_mem.2).mpr (by linarith)
  rcases existsUnique_swiptSimulGammaC_eq_Np hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 with ⟨ρStar, _, _, hUniq⟩
  have hρ_eq_c : ρ = ρcStar := (hUniq ρ hρ_mem hGρ).trans (hUniq ρcStar hρc_mem hGc).symm
  have hle_one := (swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN
    hφInv_mono hψ_mono hψ0).monotoneOn hρ_mem ⟨zero_le_one, le_rfl⟩ hρ_mem.2
  simp only [swiptSimulCostBound_def, swiptHarvestedPower_def, one_mul] at hle_one hCost
  exact ⟨hGρ, hρ_eq_c, by linarith⟩

/-- Every sum-rate optimal tuple lies on MDRB Branch 3 at the threshold $\rho_c^*$. -/
theorem isSwiptSimulMDRBBranch3_of_isSwiptP1Optimal {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρcStar ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_cont : ContinuousOn φInv (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφInv_mono : StrictMonoOn φInv (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (hρc_mem : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np)
    (hOpt : IsSwiptP1Optimal φInv ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    IsSwiptSimulMDRBBranch3 h1 h2 P1 P2 N Np ρcStar ρ R1 R2 ∧
    IsSwiptSimulMDRB φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  rcases swiptP1_optimal_eq_gammaC_root_and_sumRate_le hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hρc_mem hGc hOpt with ⟨_, rfl, _⟩
  rcases swiptP1_optimal_constraints_eq hh1 hP1 hP2 hN hNp
    hφInv_cont hψ_cont hφInv_mono hψ_mono hφInv0 hψ0 hOpt with ⟨_, hSum⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hOpt.1 with
    ⟨_, _, hR1_0, hR2_0, hR1_le, hR2_le, _, _⟩
  exact ⟨(isSwiptSimulMDRBBranch3_iff _ _ _ _ _ _ _ _ _ _).mpr
    ⟨rfl, hR1_0, hR1_le, hR2_0, hR2_le, hSum⟩,
    isSwiptSimulMDRB_of_isSwiptP1Optimal hOpt⟩

/-- Closed-form optimal power-splitting factor
$\tilde{\rho} = \beta (a - N) / (\beta (a - N) + \eta a N_p)$ under the linear EH model,
exponential decoding cost, and negligible antenna noise in the information-decoding branch. -/
def swiptLinearOptimalRho (β η a N Np : ℝ) : ℝ := β * (a - N) / (β * (a - N) + η * a * Np)

/-- Definitional expansion of `swiptLinearOptimalRho`. -/
theorem swiptLinearOptimalRho_def (β η a N Np : ℝ) :
    swiptLinearOptimalRho β η a N Np = β * (a - N) / (β * (a - N) + η * a * Np) := by rfl

/-- Strict interior bounds $0 < \tilde{\rho} < 1$ for `swiptLinearOptimalRho` whenever
$\beta, \eta, N_p > 0$ and $0 \le N < a$. -/
theorem swiptLinearOptimalRho_mem_Ioo {β η a N Np : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hN : 0 ≤ N) (hSN : N < a) (hNp : 0 < Np) :
    swiptLinearOptimalRho β η a N Np ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [swiptLinearOptimalRho_def]
  have haN : 0 < a - N := sub_pos.mpr hSN
  have ha : 0 < a := lt_of_le_of_lt hN hSN
  have hnum : 0 < β * (a - N) := mul_pos hβ haN
  have hterm2 : 0 < η * a * Np := mul_pos (mul_pos hη ha) hNp
  exact ⟨div_pos hnum (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Unit-interval membership $\tilde{\rho} \in [0, 1]$ for `swiptLinearOptimalRho`. -/
theorem swiptLinearOptimalRho_mem_Icc {β η a N Np : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hN : 0 ≤ N) (hSN : N < a) (hNp : 0 < Np) :
    swiptLinearOptimalRho β η a N Np ∈ Set.Icc (0 : ℝ) 1 := by
  have h := swiptLinearOptimalRho_mem_Ioo hβ hη hN hSN hNp
  exact ⟨h.1.le, h.2.le⟩

/-- Algebraic characterization of `swiptLinearOptimalRho`: under `linearEH η`, `expCost β`, and
negligible antenna noise in the information-decoding denominator, $\rho \le 1$ solves
$\varphi(g((1 - \rho)(a - N) / N_p)) = \psi(\rho a)$ if and only if
$\rho = \mathrm{swiptLinearOptimalRho}\ \beta\ \eta\ a\ N\ N_p$. -/
theorem swiptLinearOptimalRho_solves_P1 {β η a N Np ρ : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hN : 0 ≤ N) (hSN : N < a) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    expCost β (macRate ((1 - ρ) * (a - N) / Np)) = linearEH η (ρ * a) ↔
      ρ = swiptLinearOptimalRho β η a N Np := by
  have haN : 0 < a - N := sub_pos.mpr hSN
  have ha : 0 < a := lt_of_le_of_lt hN hSN
  have hsnr : 0 ≤ (1 - ρ) * (a - N) / Np :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) haN.le) hNp.le
  rw [expCost_macRate (by linarith), linearEH_def, swiptLinearOptimalRho_def]
  have hdenom : 0 < β * (a - N) + η * a * Np :=
    add_pos (mul_pos hβ haN) (mul_pos (mul_pos hη ha) hNp)
  rw [mul_div_assoc', div_eq_iff hNp.ne', eq_div_iff hdenom.ne']
  constructor <;> intro h <;> linarith

/-- Direct link to `IsSwiptP1Optimal` at $N = 0$: under `linearEH η` and `expCostInv β`, a
power-splitting factor $\rho$ admits a global sum-rate optimal rate pair $(R_1, R_2)$ if and only
if $\rho$ equals `swiptLinearOptimalRho β η (swiptTotalPower h1 h2 P1 P2 0) 0 Np`. -/
theorem isSwiptP1Optimal_iff_rho_eq_swiptLinearOptimalRho_zero_noise
    {β η h1 h2 P1 P2 Np ρ : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hNp : 0 < Np) (hβ : 0 < β) (hη : 0 < η) :
    (∃ R1 R2, IsSwiptP1Optimal (expCostInv β) (linearEH η) h1 h2 P1 P2 0 Np ρ R1 R2) ↔
      ρ = swiptLinearOptimalRho β η (swiptTotalPower h1 h2 P1 P2 0) 0 Np := by
  let a := swiptTotalPower h1 h2 P1 P2 0
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 hP2 le_rfl
  rcases swiptP1_optimal_ps_factor_unique (φ := expCost β) (φInv := expCostInv β)
    (ψ := linearEH η) (h1 := h1) (h2 := h2) (P1 := P1) (P2 := P2) (N := 0) (Np := Np)
    hh1 hP1 hP2 le_rfl hNp (continuousOn_expCostInv_Ici hβ) (continuousOn_linearEH_Ici η)
    (expCostInv_strictMonoOn_Ici hβ) (linearEH_strictMonoOn_Ici hη)
    (expCostInv_zero β) (linearEH_zero η)
    (fun _ _ ↦ expCostInv_expCost hβ) (fun _ hP ↦ expCost_expCostInv hβ hP)
    with ⟨ρTilde, _, h14, hUniq, hEx, hAll⟩
  have hρStar_mem := swiptLinearOptimalRho_mem_Icc hβ hη le_rfl ha hNp
  have hρStar_eq14 :
      expCost β (macRate ((1 - swiptLinearOptimalRho β η a 0 Np) * (a - 0) /
        ((1 - swiptLinearOptimalRho β η a 0 Np) * 0 + Np))) =
      linearEH η (swiptLinearOptimalRho β η a 0 Np * a) := by
    rw [mul_zero, zero_add]
    exact (swiptLinearOptimalRho_solves_P1 hβ hη le_rfl ha hNp hρStar_mem.2).mpr rfl
  have hEq : swiptLinearOptimalRho β η a 0 Np = ρTilde := hUniq _ hρStar_mem hρStar_eq14
  constructor
  · rintro ⟨R1, R2, hOpt⟩
    exact (hAll ρ R1 R2 hOpt).1.trans hEq.symm
  · rintro rfl
    change ∃ R1 R2,
      IsSwiptP1Optimal (expCostInv β) (linearEH η) h1 h2 P1 P2 0 Np
        (swiptLinearOptimalRho β η a 0 Np) R1 R2
    rwa [hEq]

/-- Full optimal-tuple characterization at $N = 0$ under `linearEH η` and `expCostInv β`:
$(\rho, R_1, R_2)$ is sum-rate optimal if and only if it belongs to MDRB Branch 3 at
$\rho_c^* = \mathrm{swiptLinearOptimalRho}\ \beta\ \eta\ a\ 0\ N_p$. -/
theorem isSwiptP1Optimal_zero_noise_iff_branch3
    {β η h1 h2 P1 P2 Np ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hNp : 0 < Np) (hβ : 0 < β) (hη : 0 < η) :
    IsSwiptP1Optimal (expCostInv β) (linearEH η) h1 h2 P1 P2 0 Np ρ R1 R2 ↔
      IsSwiptSimulMDRBBranch3 h1 h2 P1 P2 0 Np
        (swiptLinearOptimalRho β η (swiptTotalPower h1 h2 P1 P2 0) 0 Np) ρ R1 R2 := by
  let a := swiptTotalPower h1 h2 P1 P2 0
  let ρStar := swiptLinearOptimalRho β η a 0 Np
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 hP2 le_rfl
  have hρStar_mem := swiptLinearOptimalRho_mem_Icc hβ hη le_rfl ha hNp
  rcases (isSwiptP1Optimal_iff_rho_eq_swiptLinearOptimalRho_zero_noise (h2 := h2)
    hh1 hP1 hP2 hNp hβ hη).mpr rfl with ⟨R1Opt, R2Opt, hOptStar⟩
  rcases swiptP1_optimal_constraints_eq hh1 hP1 hP2 le_rfl hNp
    (continuousOn_expCostInv_Ici hβ) (continuousOn_linearEH_Ici η)
    (expCostInv_strictMonoOn_Ici hβ) (linearEH_strictMonoOn_Ici hη)
    (expCostInv_zero β) (linearEH_zero η) hOptStar with ⟨hCostStar, hSumStar⟩
  have hGc : swiptSimulGammaC (expCostInv β) (linearEH η) h1 h2 P1 P2 0 Np ρStar = Np :=
    (swiptSimulGammaC_eq_Np_iff hP1.le hP2 le_rfl hNp hρStar_mem.2).mpr
      (hCostStar.symm.trans hSumStar)
  constructor
  · intro hOpt
    exact (isSwiptSimulMDRBBranch3_of_isSwiptP1Optimal hh1 hP1 hP2 le_rfl hNp
      (continuousOn_expCostInv_Ici hβ) (continuousOn_linearEH_Ici η)
      (expCostInv_strictMonoOn_Ici hβ) (linearEH_strictMonoOn_Ici hη)
      (expCostInv_zero β) (linearEH_zero η) hρStar_mem hGc hOpt).1
  · intro hB3
    rcases (isSwiptSimulMDRBBranch3_iff _ _ _ _ _ _ _ _ _ _).mp hB3 with
      ⟨rfl, hR1_0, hR1_le, hR2_0, hR2_le, hSum⟩
    have hAch : IsSwiptSimulAchievableAt (expCostInv β) (linearEH η) h1 h2 P1 P2 0 Np
        ρStar R1 R2 :=
      (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hρStar_mem.1, hρStar_mem.2, hR1_0, hR2_0, hR1_le, hR2_le, le_of_eq hSum, by linarith⟩
    refine ⟨hAch, fun ρ' R1' R2' hAch' ↦ ?_⟩
    have hle := hOptStar.2 ρ' R1' R2' hAch'
    linarith

end Papers.arxiv_2111_06444
