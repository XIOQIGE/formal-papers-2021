module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezzat Elokda, Saverio Bolognani, Ashish R.
   Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic
   Risk", arXiv:2109.03182 (v1), https://arxiv.org/abs/2109.03182, DOI:
   https://doi.org/10.1109/CDC45484.2021.9683739. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03182.Equilibrium

/-!
# Literal Proposition 1 under Compartment-Uniform Maximum Activation Rewards

This module proves Repair 3 of Proposition 1 (`equilibrium.tex:35-58`): when the maximum activation
reward $r^*_{\mathrm{act}}[s, z]$ does not depend on the infection compartment $s$, the value
functions of the transient compartments $\mathtt{U}$, $\mathtt{I}$, and $\mathtt{A}$ differ from
$V[\mathtt{R}, z]$ only by zone-independent constants, and consequently the literal five conditions
of Proposition 1 imply a full stationary equilibrium across all five compartments.
-/

namespace Papers.arxiv_2109_03182

noncomputable section

public section

namespace EpidemicModel

variable {Z aMax : ℕ} (M : EpidemicModel Z aMax)

/-- **Proposition 1 — Repair 3 (Compartment-Uniform Maximum Activation Rewards)**:
When $r^*_{\mathrm{act}}[s, z]$ does not depend on the infection compartment $s$ (for example,
under compartment-independent lockdown penalties), Proposition 1 (`equilibrium.tex:35-58`) holds
literally for all five compartments $s \in \mathcal{S}$. -/
theorem prop1_full_of_uniform_maxActReward [NeZero Z]
    {π : Policy Z aMax} {d : StateDist Z}
    (hP : M.SatisfiesProp1Conditions π d)
    (hα : 0 < M.alpha) (hMig : 0 < M.cMig)
    (hUnif : ∀ s : InfectionState, ∀ z : Fin Z, M.maxActReward s z = M.maxActReward .R z) :
    M.IsStationaryEquilibrium π d := by
  classical
  rw [M.satisfiesProp1Conditions_def] at hP
  have hSR := M.prop1_onSupport_equilibrium hP (Set.mem_univ InfectionState.S)
    (Set.mem_univ InfectionState.R) hα hMig
  obtain ⟨hπ, hd, _, _, _, hMigPol, hStayPol⟩ := M.satisfiesProp1On_iff.mp hP
  have hbar_eq : ∀ s : InfectionState, M.maxZoneActReward s = M.maxZoneActReward .R := fun s => by
    simp only [maxZoneActReward_def]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun z _ => hUnif s z
  have hoptZ_eq : ∀ s : InfectionState, M.optZoneSet s = M.optZoneSet .R := fun s => by
    ext z; simp [hUnif s z, hbar_eq s]
  have hmigZ_eq : ∀ s : InfectionState, M.migZoneSet s = M.migZoneSet .R := fun s => by
    ext z; simp [hUnif s z, hbar_eq s]
  have hVR : ∀ z : Fin Z, M.valueFn π d (.R, z) = M.prop1Value .R z := fun z =>
    M.valueFn_eq_prop1Value_of_SR hP hα hMig (Or.inr rfl) (Set.mem_univ InfectionState.R) z
  have h1a : 1 - M.alpha ≠ 0 := (sub_pos.mpr M.alpha_lt_one).ne'
  have hprop1_eq : ∀ s : InfectionState, ∀ z : Fin Z, M.prop1Value s z = M.prop1Value .R z := by
    intro s z
    by_cases hz : z ∈ M.migZoneSet .R
    · have hz' : z ∈ M.migZoneSet s := by rwa [hmigZ_eq s]
      rw [M.prop1Value_of_mem_migZoneSet hz', M.prop1Value_of_mem_migZoneSet hz, hUnif s z,
        hbar_eq s]
    · have hz' : z ∉ M.migZoneSet s := by rwa [hmigZ_eq s]
      rw [M.prop1Value_of_not_mem_migZoneSet hz', M.prop1Value_of_not_mem_migZoneSet hz, hUnif s z]
  have htrans_sum : ∀ (s : InfectionState) (z : Fin Z) (f : InfectionState → Fin Z → ℝ),
      ∑ x' : State Z, M.transMatrix π d (s, z) x' * f x'.1 x'.2 =
        ∑ u : Action aMax Z, π (s, z) u *
          ∑ s' : InfectionState, M.infectionTransProb π d s z u.1 s' * f s' u.2 := by
    intro s z f
    simp_rw [transMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    simp_rw [mul_assoc, stateTransProb_def, zoneTransProb_def]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp
  have hshift_eq : ∀ (s : InfectionState) (C : ℝ)
      (hbell_shift : ∀ z : Fin Z,
        (M.prop1Value .R z - C) = M.expectedReward π (s, z) +
          M.alpha * ∑ x' : State Z, M.transMatrix π d (s, z) x' *
            (if x'.1 = s then M.prop1Value .R x'.2 - C else M.valueFn π d x')),
      ∀ z : Fin Z, M.valueFn π d (s, z) = M.prop1Value .R z - C := by
    intro s C hstep
    let g : Fin Z → ℝ := fun z => M.valueFn π d (s, z) - (M.prop1Value .R z - C)
    have hg_eq : ∀ z : Fin Z, g z = M.alpha *
        ∑ x' : State Z, M.transMatrix π d (s, z) x' * (if x'.1 = s then g x'.2 else 0) := by
      intro z
      have h1 := M.valueFn_eq_bellman hπ hd (s, z)
      have h2 := hstep z
      have hdiff : g z = M.alpha *
          ∑ x' : State Z, M.transMatrix π d (s, z) x' *
            (M.valueFn π d x' -
              if x'.1 = s then M.prop1Value .R x'.2 - C else M.valueFn π d x') := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        dsimp [g]
        linarith
      rw [hdiff]
      congr 1
      refine Finset.sum_congr rfl fun ⟨s', z'⟩ _ => ?_
      by_cases hx : s' = s
      · subst hx; simp [g]
      · simp [hx]
    obtain ⟨z₀, _, hz₀_max⟩ := Finset.exists_max_image Finset.univ (fun z => |g z|)
      Finset.univ_nonempty
    have hP_stoch := Matrix.mem_rowStochastic.mp (M.transMatrix_mem_rowStochastic hπ hd)
    have hbound : |g z₀| ≤ M.alpha * |g z₀| := by
      have hrow_sum : ∑ x' : State Z, M.transMatrix π d (s, z₀) x' = 1 := by
        have h1 := congr_fun hP_stoch.2 (s, z₀)
        simpa [Matrix.mulVec, dotProduct] using h1
      calc |g z₀|
          = |M.alpha * ∑ x' : State Z, M.transMatrix π d (s, z₀) x' *
              (if x'.1 = s then g x'.2 else 0)| := by rw [hg_eq z₀]
        _ = M.alpha * |∑ x' : State Z, M.transMatrix π d (s, z₀) x' *
              (if x'.1 = s then g x'.2 else 0)| := by rw [abs_mul, abs_of_nonneg M.alpha_nonneg]
        _ ≤ M.alpha * ∑ x' : State Z, |M.transMatrix π d (s, z₀) x' *
              (if x'.1 = s then g x'.2 else 0)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) M.alpha_nonneg
        _ ≤ M.alpha * ∑ x' : State Z, M.transMatrix π d (s, z₀) x' * |g z₀| := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ => ?_) M.alpha_nonneg
              rw [abs_mul, abs_of_nonneg (hP_stoch.1 (s, z₀) x')]
              refine mul_le_mul_of_nonneg_left ?_ (hP_stoch.1 (s, z₀) x')
              by_cases hx : x'.1 = s
              · simp only [hx, ↓reduceIte]
                exact hz₀_max x'.2 (Finset.mem_univ x'.2)
              · simp only [hx, ↓reduceIte, abs_zero]
                exact abs_nonneg _
        _ = M.alpha * ((∑ x' : State Z, M.transMatrix π d (s, z₀) x') * |g z₀|) := by
              rw [← Finset.sum_mul]
        _ = M.alpha * |g z₀| := by rw [hrow_sum, one_mul]
    have hg0 : |g z₀| = 0 := by nlinarith [abs_nonneg (g z₀), M.alpha_lt_one]
    intro z
    have hgz : g z = 0 := abs_eq_zero.mp (le_antisymm ((hz₀_max z (Finset.mem_univ z)).trans hg0.le)
      (abs_nonneg _))
    dsimp [g] at hgz
    linarith
  have hpolicy_prop1 : ∀ (s : InfectionState) (z : Fin Z),
      ∑ u : Action aMax Z, π (s, z) u * M.prop1Value .R u.2 =
        if z ∈ M.migZoneSet .R then M.maxZoneActReward .R / (1 - M.alpha)
        else M.prop1Value .R z := by
    intro s z
    have hsum1 : ∑ u : Action aMax Z, π (s, z) u = 1 :=
      (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (s, z))).2
    by_cases hz : z ∈ M.migZoneSet .R
    · simp only [hz, ↓reduceIte]
      have hz' : z ∈ M.migZoneSet s := by rwa [hmigZ_eq s]
      have hterm : ∀ u : Action aMax Z,
          π (s, z) u * M.prop1Value .R u.2 =
            π (s, z) u * (M.maxZoneActReward .R / (1 - M.alpha)) := by
        intro ⟨a, zTilde⟩
        by_cases hzt : zTilde ∈ M.optZoneSet .R
        · rw [M.prop1Value_of_not_mem_migZoneSet
            (M.not_mem_migZoneSet_of_mem_optZoneSet hα hMig hzt), M.mem_optZoneSet_iff.mp hzt]
        · have hzt' : zTilde ∉ M.optZoneSet s := by rwa [hoptZ_eq s]
          rw [hMigPol s (Set.mem_univ s) z hz' a zTilde hzt']; ring
      simp_rw [hterm, ← Finset.sum_mul, hsum1, one_mul]
    · simp only [hz, ↓reduceIte]
      have hz' : z ∉ M.migZoneSet s := by rwa [hmigZ_eq s]
      have hterm : ∀ u : Action aMax Z,
          π (s, z) u * M.prop1Value .R u.2 = π (s, z) u * M.prop1Value .R z := by
        intro ⟨a, zTilde⟩
        by_cases hzt : zTilde = z
        · rw [hzt]
        · rw [hStayPol s (Set.mem_univ s) z hz' a zTilde hzt]; ring
      simp_rw [hterm, ← Finset.sum_mul, hsum1, one_mul]
  have hbell_R_id : ∀ z : Fin Z,
      M.prop1Value .R z = M.maxActReward .R z + (if z ∈ M.migZoneSet .R then -M.cMig else 0) +
        M.alpha * (if z ∈ M.migZoneSet .R then M.maxZoneActReward .R / (1 - M.alpha)
          else M.prop1Value .R z) := by
    intro z
    by_cases hz : z ∈ M.migZoneSet .R
    · simp only [hz, ↓reduceIte, M.prop1Value_of_mem_migZoneSet hz]; ring
    · simp only [hz, ↓reduceIte, add_zero, M.prop1Value_of_not_mem_migZoneSet hz]
      field_simp [h1a]
      ring
  have hVU : ∀ z : Fin Z, M.valueFn π d (.U, z) = M.prop1Value .R z := by
    have h0 := hshift_eq .U 0 (fun z => by
      rw [htrans_sum .U z (fun s' z' =>
        if s' = .U then M.prop1Value .R z' - 0 else M.valueFn π d (s', z'))]
      rw [M.expectedReward_eq_of_prop1 hP hα hMig (Set.mem_univ InfectionState.U) z]
      have hinner : ∀ u : Action aMax Z,
          ∑ s' : InfectionState, M.infectionTransProb π d .U z u.1 s' *
            (if s' = .U then M.prop1Value .R u.2 - 0 else M.valueFn π d (s', u.2)) =
          M.prop1Value .R u.2 := fun u => by
        rw [sum_infectionState]
        simp [infectionTransProb_def, hVR u.2]
        ring
      simp_rw [hinner, hpolicy_prop1 .U z, hmigZ_eq .U, hUnif .U z, disReward_def]
      simp only [reduceCtorEq, ↓reduceIte, add_zero, sub_zero]
      exact hbell_R_id z)
    intro z
    simpa using h0 z
  let cI : ℝ := M.cDis / (1 - M.alpha * (1 - M.deltaIR))
  have hcI_den : 1 - M.alpha * (1 - M.deltaIR) ≠ 0 := by
    have h1 : M.alpha * (1 - M.deltaIR) < 1 := by
      have : 1 - M.deltaIR ≤ 1 := by linarith [M.deltaIR_pos]
      have : 0 ≤ 1 - M.deltaIR := by linarith [M.deltaIR_le_one]
      nlinarith [M.alpha_nonneg, M.alpha_lt_one]
    linarith
  have hVI : ∀ z : Fin Z, M.valueFn π d (.I, z) = M.prop1Value .R z - cI := by
    refine hshift_eq .I cI fun z => ?_
    rw [htrans_sum .I z (fun s' z' =>
      if s' = .I then M.prop1Value .R z' - cI else M.valueFn π d (s', z'))]
    rw [M.expectedReward_eq_of_prop1 hP hα hMig (Set.mem_univ InfectionState.I) z]
    have hinner : ∀ u : Action aMax Z,
        ∑ s' : InfectionState, M.infectionTransProb π d .I z u.1 s' *
          (if s' = .I then M.prop1Value .R u.2 - cI else M.valueFn π d (s', u.2)) =
        M.prop1Value .R u.2 - (1 - M.deltaIR) * cI := fun u => by
      rw [sum_infectionState]
      simp [infectionTransProb_def, hVR u.2]
      ring
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.I, z))).2, one_mul,
      hpolicy_prop1 .I z, hmigZ_eq .I, hUnif .I z, disReward_def]
    simp only [↓reduceIte]
    have hcI_eq : cI = M.cDis + M.alpha * ((1 - M.deltaIR) * cI) := by
      dsimp [cI]
      field_simp [hcI_den]
      ring
    linarith [hbell_R_id z]
  let cA : ℝ := (M.alpha * M.deltaAI * cI) / (1 - M.alpha * (1 - M.deltaAI - M.deltaAU))
  have hcA_den : 1 - M.alpha * (1 - M.deltaAI - M.deltaAU) ≠ 0 := by
    have h1 : 0 ≤ 1 - M.deltaAI - M.deltaAU := by linarith [M.deltaA_sum_le_one]
    have h2 : 1 - M.deltaAI - M.deltaAU ≤ 1 := by linarith [M.deltaAI_pos, M.deltaAU_nonneg]
    have : M.alpha * (1 - M.deltaAI - M.deltaAU) < 1 := by
      nlinarith [M.alpha_nonneg, M.alpha_lt_one]
    linarith
  have hVA : ∀ z : Fin Z, M.valueFn π d (.A, z) = M.prop1Value .R z - cA := by
    refine hshift_eq .A cA fun z => ?_
    rw [htrans_sum .A z (fun s' z' =>
      if s' = .A then M.prop1Value .R z' - cA else M.valueFn π d (s', z'))]
    rw [M.expectedReward_eq_of_prop1 hP hα hMig (Set.mem_univ InfectionState.A) z]
    have hinner : ∀ u : Action aMax Z,
        ∑ s' : InfectionState, M.infectionTransProb π d .A z u.1 s' *
          (if s' = .A then M.prop1Value .R u.2 - cA else M.valueFn π d (s', u.2)) =
        M.prop1Value .R u.2 - (1 - M.deltaAI - M.deltaAU) * cA - M.deltaAI * cI := fun u => by
      rw [sum_infectionState]
      simp [infectionTransProb_def, hVI u.2, hVU u.2]
      ring
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.A, z))).2, one_mul,
      hpolicy_prop1 .A z, hmigZ_eq .A, hUnif .A z, disReward_def]
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    have hcA_eq : cA = M.alpha * ((1 - M.deltaAI - M.deltaAU) * cA) +
        M.alpha * (M.deltaAI * cI) := by
      dsimp [cA]
      field_simp [hcA_den]
      ring
    linarith [hbell_R_id z]
  refine M.isStationaryEquilibrium_iff.mpr ⟨hπ, hd, ?_, hSR.1⟩
  intro ⟨s, z⟩
  cases s
  · exact hSR.2.1 .S (Or.inl rfl) z
  · rw [M.policy_mem_bestResponse_iff_qFn_le_valueFn hπ hd (.A, z)]
    intro ⟨a, zTilde⟩
    rw [M.qFn_eq_sum_infectionState, hVA z, reward_def, disReward_def]
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    have hsum : ∑ s' : InfectionState,
        M.infectionTransProb π d .A z a s' * M.valueFn π d (s', zTilde) =
        M.prop1Value .R zTilde - (1 - M.deltaAI - M.deltaAU) * cA - M.deltaAI * cI := by
      rw [sum_infectionState]
      simp [infectionTransProb_def, hVA zTilde, hVI zTilde, hVU zTilde]
      ring
    rw [hsum]
    have hq := M.qFn_le_prop1Value hα .A z a zTilde
    rw [hprop1_eq .A z, hprop1_eq .A zTilde] at hq
    have hcA_eq : cA = M.alpha * ((1 - M.deltaAI - M.deltaAU) * cA) +
        M.alpha * (M.deltaAI * cI) := by
      dsimp [cA]; field_simp [hcA_den]; ring
    linarith
  · rw [M.policy_mem_bestResponse_iff_qFn_le_valueFn hπ hd (.I, z)]
    intro ⟨a, zTilde⟩
    rw [M.qFn_eq_sum_infectionState, hVI z, reward_def, disReward_def]
    simp only [↓reduceIte]
    have hsum : ∑ s' : InfectionState,
        M.infectionTransProb π d .I z a s' * M.valueFn π d (s', zTilde) =
        M.prop1Value .R zTilde - (1 - M.deltaIR) * cI := by
      rw [sum_infectionState]
      simp [infectionTransProb_def, hVI zTilde, hVR zTilde]
      ring
    rw [hsum]
    have hq := M.qFn_le_prop1Value hα .I z a zTilde
    rw [hprop1_eq .I z, hprop1_eq .I zTilde] at hq
    have hcI_eq : cI = M.cDis + M.alpha * ((1 - M.deltaIR) * cI) := by
      dsimp [cI]; field_simp [hcI_den]; ring
    linarith
  · exact hSR.2.1 .R (Or.inr rfl) z
  · rw [M.policy_mem_bestResponse_iff_qFn_le_valueFn hπ hd (.U, z)]
    intro ⟨a, zTilde⟩
    rw [M.qFn_eq_sum_infectionState, hVU z, reward_def, disReward_def]
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    have hsum : ∑ s' : InfectionState,
        M.infectionTransProb π d .U z a s' * M.valueFn π d (s', zTilde) =
        M.prop1Value .R zTilde := by
      rw [sum_infectionState]
      simp [infectionTransProb_def, hVU zTilde, hVR zTilde]
      ring
    rw [hsum]
    have hq := M.qFn_le_prop1Value hα .U z a zTilde
    rw [hprop1_eq .U z, hprop1_eq .U zTilde] at hq
    linarith

end EpidemicModel

end

end

end Papers.arxiv_2109_03182
