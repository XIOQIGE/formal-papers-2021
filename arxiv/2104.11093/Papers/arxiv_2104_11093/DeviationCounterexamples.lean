module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lock and Tomas McKelvey,
   "Undiscounted Control Policy Generation for Continuous-Valued Optimal Control by Approximate
   Dynamic Programming", arXiv:2104.11093 (v1), https://arxiv.org/abs/2104.11093. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2104_11093.DeviationHorizon

/-!
# Independence Counterexamples for Asymptotic Deviation Convergence

This module provides two counterexamples demonstrating that neither the uniform on-grid policy
convergence hypothesis `hμ` nor the off-grid closed-loop rollout tracking hypothesis `htrack` can
be omitted from `tendsto_deviations_zero_of_stationary_equilibriumConvergence` (our repaired
formulation of Proposition 13, in Lock and McKelvey,
`arXiv:2104.11093v1`).

## Main declarations

- `exists_counterexample_prop_conv_ucpadp_eps_without_hmu`: a 2D continuous bounded system where
  `X = {0} ⊆ feasibleInitSet`, unique optimal trajectories, stationary optimal policy, and
  equilibrium convergence hold, and `μR k` is finite-horizon optimal on `feasibleInitSet` for every
  `k ≥ 1`, yet `μR` oscillates between `![1]` and `![-1]` at `0` so `policyDeviation = 2` for all
  `k ≥ 2`.
- `exists_counterexample_prop_conv_ucpadp_eps_without_htrack`: a 2D continuous bounded system where
  `X = {![0, 0], ![1, 0]} ⊆ feasibleInitSet`, unique optimal trajectories, stationary optimal
  policy, equilibrium convergence, finite-horizon optimality of `μR k`, and exact on-grid agreement
  `μR k k' x = μStar x` (`x ∈ X`) all hold, yet off-grid action `![1]` at `![1/2, 0]` traps the
  rollout from `![1, 0]` at `![1/2, 1]` so `stateDeviation = 1 / 2` for all `k ≥ 3`.
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

section IndependenceCounterexamples

private noncomputable def sat2 (t : ℝ) : ℝ :=
  min 2 (max (-2) t)

private lemma continuous_sat2 : Continuous sat2 :=
  continuous_const.min (continuous_const.max continuous_id)

private lemma abs_sat2_le_two (t : ℝ) : |sat2 t| ≤ 2 := by
  rw [abs_le]; constructor
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _

private lemma sat2_nonpos_iff {t : ℝ} : sat2 t ≤ 0 ↔ t ≤ 0 := by
  simp only [sat2, min_le_iff, max_le_iff]
  constructor
  · rintro (h | ⟨_, h⟩) <;> linarith
  · intro h; exact Or.inr ⟨by norm_num, h⟩

private noncomputable def noHmuFc (p : Fin 2 → ℝ) (u : Fin 1 → ℝ) : ℝ :=
  (1 - sat2 (|p 1|)) * (4 * sat2 (p 0) * sat2 (u 0) - (sat2 (u 0)) ^ 2 + (1 / 2 : ℝ) * sat2 (p 0))

private noncomputable def noHmuFd (p : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![sat2 (p 1 * p 0 + (1 - p 1) * u 0), sat2 (max (|p 1|) (|u 0|))]

private noncomputable def noHmuG (p : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![sat2 (max (min (|p 0|) (min (|p 0 - 1|) (|p 0 + 1|))) (min (|p 1|) (|p 1 - 1|))),
    sat2 (min (|p 1| + |u 0|)
      (min (|p 1| + min (|u 0 - 1|) (|u 0 + 1|)) (|p 1 - 1| + |u 0|)))]

private noncomputable def noHmuFa (p : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  sat2 (|p 1|)

private noncomputable def noHmuPolicy (r : ℕ) (p : Fin 2 → ℝ) : Fin 1 → ℝ :=
  if p 1 = 0 then
    if p 0 = 0 then ![if Odd r then 1 else -1]
    else if 0 < p 0 then ![-1] else ![1]
  else 0

private noncomputable def noHmuVal (r : ℕ) (p : Fin 2 → ℝ) : ℝ :=
  if r = 0 then 0
  else if p 1 = 0 then
    if p 0 = 0 then -1 else if 0 < p 0 then -(9 / 2 : ℝ) else -(11 / 2 : ℝ)
  else 0

private noncomputable def noHmuMuR (k t : ℕ) (p : Fin 2 → ℝ) : Fin 1 → ℝ :=
  noHmuPolicy (k - t) p

/-- Counterexample showing that uniform policy convergence `hμ` on `X` cannot be dropped from
`tendsto_deviations_zero_of_stationary_equilibriumConvergence`: there exists a 2D continuous
bounded system satisfying `IsContBoundedProblem`, `HasUniqueOptimalTraj`,
`IsStationaryOptimalPolicy`, `HasEquilibriumConvergence`, and `(X : Set _) ⊆ feasibleInitSet` with
finite-horizon optimal policy sequences `μR k` on `feasibleInitSet`, yet
`policyDeviation X fd g μR k 0 = 2` for every `k ≥ 2`. -/
theorem exists_counterexample_prop_conv_ucpadp_eps_without_hmu :
    ∃ (fc : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (g : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (fa : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (μStar : (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (μR : ℕ → ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (X : Finset (Fin 2 → ℝ)),
      X = {0} ∧
      (X : Set (Fin 2 → ℝ)) ⊆ feasibleInitSet fd g fa 0 ∧
      IsContBoundedProblem fc fd g fa ∧
      feasibleInitSet fd g fa 0 = {![0, 0], ![1, 0], ![-1, 0]} ∧
      HasUniqueOptimalTraj fc fd g fa 0 ∧
      IsStationaryOptimalPolicy fc fd g fa 0 μStar ∧
      HasEquilibriumConvergence fc fd g fa 0 0 0 ∧
      (∀ k ≥ 1, IsFiniteHorizonOptimalPolicySeq fc fd g fa 0 k (feasibleInitSet fd g fa 0) (μR k)) ∧
      (∀ k ≥ 2, policyDeviation X fd g μR k 0 = 2) ∧
      ¬ Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0) := by
  let pZero : Fin 2 → ℝ := ![0, 0]
  let pPos : Fin 2 → ℝ := ![1, 0]
  let pNeg : Fin 2 → ℝ := ![-1, 0]
  let pTrapPos : Fin 2 → ℝ := ![1, 1]
  let pTrapNeg : Fin 2 → ℝ := ![-1, 1]
  let pTrapZero : Fin 2 → ℝ := ![0, 1]
  let uZero : Fin 1 → ℝ := ![0]
  let uPos : Fin 1 → ℝ := ![1]
  let uNeg : Fin 1 → ℝ := ![-1]
  let μStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let X : Finset (Fin 2 → ℝ) := {0}
  have hpZero_eq : (0 : Fin 2 → ℝ) = pZero :=
    funext fun j ↦ by fin_cases j <;> simp [pZero]
  have huZero_eq : (0 : Fin 1 → ℝ) = uZero :=
    funext fun j ↦ by fin_cases j; simp [uZero]
  have hcb : IsContBoundedProblem noHmuFc noHmuFd noHmuG noHmuFa := by
    have hp0 : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0 :=
      (continuous_apply 0).comp continuous_fst
    have hp1 : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.1 1 :=
      (continuous_apply 1).comp continuous_fst
    have hu0 : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2 0 :=
      (continuous_apply 0).comp continuous_snd
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨(continuous_const.sub (continuous_sat2.comp hp1.abs)).mul
          ((((continuous_const.mul (continuous_sat2.comp hp0)).mul
            (continuous_sat2.comp hu0)).sub ((continuous_sat2.comp hu0).pow 2)).add
            (continuous_const.mul (continuous_sat2.comp hp0))), ⟨66, fun p u ↦ ?_⟩⟩
      have h1 := abs_sat2_le_two (p 0)
      have h2 := abs_sat2_le_two (u 0)
      have h3 := abs_sat2_le_two (|p 1|)
      rw [Real.norm_eq_abs]; dsimp [noHmuFc]
      have hsq : |(sat2 (u 0)) ^ 2| ≤ 4 := by
        rw [abs_pow]; nlinarith [abs_nonneg (sat2 (u 0))]
      have hmul : |4 * sat2 (p 0) * sat2 (u 0)| ≤ 16 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)]
        nlinarith [abs_nonneg (sat2 (p 0)), abs_nonneg (sat2 (u 0))]
      have hfac1 : |1 - sat2 (|p 1|)| ≤ 3 :=
        (abs_sub _ _).trans (by rw [abs_one]; linarith)
      have hfac2 : |4 * sat2 (p 0) * sat2 (u 0) - (sat2 (u 0)) ^ 2 +
          1 / 2 * sat2 (p 0)| ≤ 22 := by
        calc _ ≤ |4 * sat2 (p 0) * sat2 (u 0) - (sat2 (u 0)) ^ 2| + |1 / 2 * sat2 (p 0)| :=
              abs_add_le _ _
          _ ≤ |4 * sat2 (p 0) * sat2 (u 0)| + |(sat2 (u 0)) ^ 2| +
              (1 / 2) * |sat2 (p 0)| := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
              linarith [abs_sub (4 * sat2 (p 0) * sat2 (u 0)) ((sat2 (u 0)) ^ 2)]
          _ ≤ 22 := by linarith
      rw [abs_mul]
      nlinarith [abs_nonneg (1 - sat2 (|p 1|)),
        abs_nonneg (4 * sat2 (p 0) * sat2 (u 0) - (sat2 (u 0)) ^ 2 + 1 / 2 * sat2 (p 0))]
    · refine ⟨continuous_pi fun j ↦ ?_,
        ⟨2, fun _ _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
          fin_cases j <;> simpa [noHmuFd, Real.norm_eq_abs] using abs_sat2_le_two _⟩⟩
      fin_cases j
      · exact continuous_sat2.comp ((hp1.mul hp0).add ((continuous_const.sub hp1).mul hu0))
      · exact continuous_sat2.comp (hp1.abs.max hu0.abs)
    · refine ⟨continuous_pi fun j ↦ ?_,
        ⟨2, fun _ _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
          fin_cases j <;> simpa [noHmuG, Real.norm_eq_abs] using abs_sat2_le_two _⟩⟩
      fin_cases j
      · exact continuous_sat2.comp ((hp0.abs.min ((hp0.sub continuous_const).abs.min
          (hp0.add continuous_const).abs)).max
          (hp1.abs.min (hp1.sub continuous_const).abs))
      · exact continuous_sat2.comp ((hp1.abs.add hu0.abs).min
          (((hp1.abs.add ((hu0.sub continuous_const).abs.min (hu0.add continuous_const).abs))).min
            ((hp1.sub continuous_const).abs.add hu0.abs)))
    · exact ⟨continuous_sat2.comp hp1.abs,
        ⟨2, fun _ _ ↦ by simpa [noHmuFa, Real.norm_eq_abs] using abs_sat2_le_two _⟩⟩
  have hg_iff : ∀ p u, noHmuG p u ≤ 0 ↔
      ((p = pZero ∨ p = pPos ∨ p = pNeg) ∧ (u = uZero ∨ u = uPos ∨ u = uNeg)) ∨
      ((p = pTrapPos ∨ p = pTrapNeg ∨ p = pTrapZero) ∧ u = uZero) := by
    intro p u; constructor
    · intro hle
      have h0 : max (min (|p 0|) (min (|p 0 - 1|) (|p 0 + 1|))) (min (|p 1|) (|p 1 - 1|)) ≤ 0 :=
        sat2_nonpos_iff.mp (by simpa [noHmuG] using hle 0)
      have h1 : min (|p 1| + |u 0|)
          (min (|p 1| + min (|u 0 - 1|) (|u 0 + 1|)) (|p 1 - 1| + |u 0|)) ≤ 0 :=
        sat2_nonpos_iff.mp (by simpa [noHmuG] using hle 1)
      obtain ⟨hp0_le, _⟩ := max_le_iff.mp h0
      have hp0_cases : p 0 = 0 ∨ p 0 = 1 ∨ p 0 = -1 := by
        rcases min_le_iff.mp hp0_le with ha | hbc
        · exact Or.inl (abs_nonpos_iff.mp ha)
        · rcases min_le_iff.mp hbc with hb | hc
          · exact Or.inr (Or.inl (sub_eq_zero.mp (abs_nonpos_iff.mp hb)))
          · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left (abs_nonpos_iff.mp hc)))
      have mk_bot (h0' : p 0 = 0 ∨ p 0 = 1 ∨ p 0 = -1) (hp1 : p 1 = 0) :
          p = pZero ∨ p = pPos ∨ p = pNeg := by
        rcases h0' with h | h | h
        · exact Or.inl (funext fun j ↦ by fin_cases j <;> simp [pZero, h, hp1])
        · exact Or.inr (Or.inl (funext fun j ↦ by fin_cases j <;> simp [pPos, h, hp1]))
        · exact Or.inr (Or.inr (funext fun j ↦ by fin_cases j <;> simp [pNeg, h, hp1]))
      have mk_top (h0' : p 0 = 0 ∨ p 0 = 1 ∨ p 0 = -1) (hp1 : p 1 = 1) :
          p = pTrapPos ∨ p = pTrapNeg ∨ p = pTrapZero := by
        rcases h0' with h | h | h
        · exact Or.inr (Or.inr (funext fun j ↦ by fin_cases j <;> simp [pTrapZero, h, hp1]))
        · exact Or.inl (funext fun j ↦ by fin_cases j <;> simp [pTrapPos, h, hp1])
        · exact Or.inr (Or.inl (funext fun j ↦ by fin_cases j <;> simp [pTrapNeg, h, hp1]))
      rcases min_le_iff.mp h1 with hu0 | hbc
      · have hp1 : p 1 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (u 0)])
        have hu : u = uZero := funext fun j ↦ by
          fin_cases j; simp only [Fin.zero_eta, uZero, Matrix.cons_val_zero]
          exact abs_nonpos_iff.mp (by linarith [abs_nonneg (p 1)])
        exact Or.inl ⟨mk_bot hp0_cases hp1, Or.inl hu⟩
      · rcases min_le_iff.mp hbc with hu12 | htop
        · have hp1 : p 1 = 0 := abs_nonpos_iff.mp (by
            have : 0 ≤ min (|u 0 - 1|) (|u 0 + 1|) := le_min (abs_nonneg _) (abs_nonneg _)
            linarith)
          have hu12' : min (|u 0 - 1|) (|u 0 + 1|) ≤ 0 := by linarith [abs_nonneg (p 1)]
          have hu_or : u = uPos ∨ u = uNeg := by
            rcases min_le_iff.mp hu12' with hb | hc
            · left; funext j; fin_cases j; simp only [Fin.zero_eta, uPos, Matrix.cons_val_zero]
              exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)
            · right; funext j; fin_cases j; simp only [Fin.zero_eta, uNeg, Matrix.cons_val_zero]
              exact eq_neg_of_add_eq_zero_left (abs_nonpos_iff.mp hc)
          exact Or.inl ⟨mk_bot hp0_cases hp1, Or.inr hu_or⟩
        · have hp1 : p 1 = 1 :=
            sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (u 0)]))
          have hu : u = uZero := funext fun j ↦ by
            fin_cases j; simp only [Fin.zero_eta, uZero, Matrix.cons_val_zero]
            exact abs_nonpos_iff.mp (by linarith [abs_nonneg (p 1 - 1)])
          exact Or.inr ⟨mk_top hp0_cases hp1, hu⟩
    · rintro (⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩) j
      all_goals fin_cases j <;>
        (dsimp only [noHmuG, pZero, pPos, pNeg, pTrapPos, pTrapNeg, pTrapZero, uZero, uPos, uNeg];
         norm_num [sat2])
  have hfd_vals :
      (∀ p, p = pZero ∨ p = pPos ∨ p = pNeg →
        noHmuFd p uZero = pZero ∧ noHmuFd p uPos = pTrapPos ∧ noHmuFd p uNeg = pTrapNeg) ∧
      (∀ p, p = pTrapPos ∨ p = pTrapNeg ∨ p = pTrapZero → noHmuFd p uZero = p) := by
    refine ⟨?_, ?_⟩
    · rintro p (rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_⟩ <;>
        (ext j; fin_cases j <;>
          (dsimp only [noHmuFd, pZero, pPos, pNeg, pTrapPos, pTrapNeg, uZero, uPos, uNeg];
           norm_num [sat2]))
    · rintro p (rfl | rfl | rfl) <;> ext j <;> fin_cases j <;>
        (dsimp only [noHmuFd, pTrapPos, pTrapNeg, pTrapZero, uZero]; norm_num [sat2])
  have hfc_vals :
      noHmuFc pZero uZero = 0 ∧ noHmuFc pZero uPos = -1 ∧ noHmuFc pZero uNeg = -1 ∧
      noHmuFc pPos uZero = 1 / 2 ∧ noHmuFc pPos uPos = 7 / 2 ∧ noHmuFc pPos uNeg = -(9 / 2) ∧
      noHmuFc pNeg uZero = -(1 / 2) ∧ noHmuFc pNeg uPos = -(11 / 2) ∧ noHmuFc pNeg uNeg = 5 / 2 ∧
      (∀ p, p = pTrapPos ∨ p = pTrapNeg ∨ p = pTrapZero → noHmuFc p uZero = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_right 1
    · rintro p (rfl | rfl | rfl) <;>
        (dsimp only [noHmuFc, pTrapPos, pTrapNeg, pTrapZero, uZero]; norm_num [sat2])
    all_goals (dsimp only [noHmuFc, pZero, pPos, pNeg, uZero, uPos, uNeg]; norm_num [sat2])
  have hfa_vals :
      (∀ p, p = pZero ∨ p = pPos ∨ p = pNeg → ∀ u, noHmuFa p u = 0) ∧
      (∀ p, p = pTrapPos ∨ p = pTrapNeg ∨ p = pTrapZero → ∀ u, noHmuFa p u = 1) := by
    refine ⟨?_, ?_⟩
    · rintro p (rfl | rfl | rfl) u
      all_goals (dsimp only [noHmuFa, pZero, pPos, pNeg]; norm_num [sat2])
    · rintro p (rfl | rfl | rfl) u
      all_goals (dsimp only [noHmuFa, pTrapPos, pTrapNeg, pTrapZero]; norm_num [sat2])
  have huniq_inf : ∀ x u, (x, u) ∈ trajSetS noHmuFd noHmuG → HasLongRunAvg noHmuFa x u 0 →
      (x 0 = pZero ∨ x 0 = pPos ∨ x 0 = pNeg) ∧
      (∀ t ≥ 1, x t = pZero) ∧ (∀ t, u t = uZero) ∧ HasLongRunAvg noHmuFc x u 0 := by
    intro x u hS hfa0
    rw [mem_trajSetS_iff, isDynamicsTrajectory_iff] at hS
    obtain ⟨hg_all, hdyn⟩ := hS
    dsimp only at hg_all hdyn
    have hbot : ∀ t, x t = pZero ∨ x t = pPos ∨ x t = pNeg := by
      intro t
      rcases (hg_iff (x t) (u t)).mp (hg_all t) with ⟨hx_bot, _⟩ | ⟨hx_top, _⟩
      · exact hx_bot
      · exfalso
        have htop_all : ∀ j, x (t + j) = pTrapPos ∨ x (t + j) = pTrapNeg ∨
            x (t + j) = pTrapZero := by
          intro j; induction j with
          | zero => simpa using hx_top
          | succ j ih =>
            have hg_j := (hg_iff (x (t + j)) (u (t + j))).mp (hg_all (t + j))
            have hu_j : u (t + j) = uZero := by
              rcases hg_j with ⟨hb, _⟩ | ⟨_, hu⟩
              · exfalso
                rcases ih with h | h | h <;> rcases hb with h' | h' | h' <;>
                  have h1 := congr_fun (h.symm.trans h') 1 <;>
                  norm_num [pZero, pPos, pNeg, pTrapPos, pTrapNeg, pTrapZero] at h1
              · exact hu
            rw [Nat.add_succ, hdyn (t + j), hu_j, hfd_vals.2 _ ih]
            exact ih
        have hlim := hasLongRunAvg_iff.mp hfa0
        have hge : ∀ N ≥ 2 * t + 2, (1 / 2 : ℝ) ≤ finiteAvg noHmuFa x u N := by
          intro N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          rw [finiteAvg_def]
          have hsum : ((N - t : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range N, noHmuFa (x k) (u k) := by
            have hsplit : N = t + (N - t) := by omega
            conv_rhs => rw [hsplit, Finset.sum_range_add]
            have h1 : (0 : ℝ) ≤ ∑ k ∈ Finset.range t, noHmuFa (x k) (u k) :=
              Finset.sum_nonneg fun k _ ↦ by
                rcases (hg_iff (x k) (u k)).mp (hg_all k) with ⟨hb, _⟩ | ⟨ht, _⟩
                · rw [hfa_vals.1 _ hb]
                · rw [hfa_vals.2 _ ht]; norm_num
            have h2 : ∑ j ∈ Finset.range (N - t), noHmuFa (x (t + j)) (u (t + j)) =
                ((N - t : ℕ) : ℝ) := by
              have hterm : ∀ j ∈ Finset.range (N - t), noHmuFa (x (t + j)) (u (t + j)) = 1 :=
                fun j _ ↦ hfa_vals.2 _ (htop_all j) _
              simp [Finset.sum_congr rfl hterm]
            linarith
          have hnum : (N : ℝ) ≤ 2 * ((N - t : ℕ) : ℝ) := by
            exact_mod_cast (show N ≤ 2 * (N - t) by omega)
          calc (1 / 2 : ℝ) = ((N : ℝ) / 2) * (N : ℝ)⁻¹ := by
                field_simp [hNpos.ne']
            _ ≤ ((N - t : ℕ) : ℝ) * (N : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hNpos.le)
            _ = (N : ℝ)⁻¹ * ((N - t : ℕ) : ℝ) := mul_comm _ _
            _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, noHmuFa (x k) (u k) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
          (hlim (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)))
        have hlt := hM (max M (2 * t + 2)) (le_max_left _ _)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlt
        linarith [(abs_lt.mp hlt).2, hge (max M (2 * t + 2)) (le_max_right _ _)]
    have hu_all : ∀ t, u t = uZero := by
      intro t
      rcases (hg_iff (x t) (u t)).mp (hg_all t) with ⟨_, hu_or⟩ | ⟨htop, _⟩
      · rcases hu_or with h0 | hpos | hneg
        · exact h0
        · exfalso
          have hnxt : x (t + 1) = pTrapPos := by
            rw [hdyn t, hpos]; exact (hfd_vals.1 _ (hbot t)).2.1
          rcases hbot (t + 1) with hb | hb | hb <;>
            have h1 := congr_fun (hnxt.symm.trans hb) 1 <;>
            norm_num [pZero, pPos, pNeg, pTrapPos] at h1
        · exfalso
          have hnxt : x (t + 1) = pTrapNeg := by
            rw [hdyn t, hneg]; exact (hfd_vals.1 _ (hbot t)).2.2
          rcases hbot (t + 1) with hb | hb | hb <;>
            have h1 := congr_fun (hnxt.symm.trans hb) 1 <;>
            norm_num [pZero, pPos, pNeg, pTrapNeg] at h1
      · exfalso
        rcases hbot t with hb | hb | hb <;> rcases htop with ht | ht | ht <;>
          have h1 := congr_fun (hb.symm.trans ht) 1 <;>
          norm_num [pZero, pPos, pNeg, pTrapPos, pTrapNeg, pTrapZero] at h1
    have hx_pos : ∀ t ≥ 1, x t = pZero := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [hdyn k, hu_all k]; exact (hfd_vals.1 _ (hbot k)).1
    have hfc0 : HasLongRunAvg noHmuFc x u 0 := by
      refine (hasLongRunAvg_shift_one_iff).mp (hasLongRunAvg_of_tendsto_stage ?_)
      refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [hx_pos (k + 1) (by omega), hu_all (k + 1), hfc_vals.1]
    exact ⟨hbot 0, hx_pos, hu_all, hfc0⟩
  have hF_set : feasibleInitSet noHmuFd noHmuG noHmuFa 0 = {pZero, pPos, pNeg} := by
    ext x₀; simp only [mem_feasibleInitSet_iff, isFeasibleTrajFrom_iff, mem_avgConstraintSet_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, u, rfl, hS, hfa⟩; exact (huniq_inf x u hS hfa).1
    · intro hx₀
      refine ⟨fun t ↦ if t = 0 then x₀ else pZero, fun _ ↦ uZero, rfl, ?_, ?_⟩
      · refine mem_trajSetS_iff.mpr ⟨fun t ↦ (hg_iff _ _).mpr (Or.inl ⟨?_, Or.inl rfl⟩), fun t ↦ ?_⟩
        · dsimp only; split_ifs with ht
          · exact hx₀
          · exact Or.inl rfl
        · dsimp only; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          split_ifs with ht
          · exact (hfd_vals.1 x₀ hx₀).1.symm
          · exact (hfd_vals.1 pZero (Or.inl rfl)).1.symm
      · refine hasLongRunAvg_of_tendsto_stage (tendsto_const_nhds.congr fun t ↦ ?_)
        refine (hfa_vals.1 _ ?_ uZero).symm
        split_ifs with ht
        · exact hx₀
        · exact Or.inl rfl
  have hcl_eq : ∀ p, p = pZero ∨ p = pPos ∨ p = pNeg →
      (∀ t ≥ 1, closedLoopState noHmuFd μStar p t = pZero) ∧
      (∀ t, μStar (closedLoopState noHmuFd μStar p t) = uZero) := by
    intro p hp
    have hcl1 : closedLoopState noHmuFd μStar p 1 = pZero := by
      rw [closedLoopState_succ, closedLoopState_zero, show μStar p = uZero from huZero_eq]
      exact (hfd_vals.1 p hp).1
    have hcl_ge1 : ∀ t ≥ 1, closedLoopState noHmuFd μStar p t = pZero := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      induction k with
      | zero => exact hcl1
      | succ k ih =>
        rw [closedLoopState_succ, ih (by omega), show μStar pZero = uZero from huZero_eq]
        exact (hfd_vals.1 pZero (Or.inl rfl)).1
    exact ⟨hcl_ge1, fun _ ↦ huZero_eq⟩
  have hcl_opt : ∀ x₀ ∈ feasibleInitSet noHmuFd noHmuG noHmuFa 0,
      IsOptimalTrajFrom noHmuFc noHmuFd noHmuG noHmuFa 0 x₀
        (closedLoopState noHmuFd μStar x₀)
        (fun k ↦ μStar (closedLoopState noHmuFd μStar x₀ k)) 0 := by
    intro x₀ hx₀
    have hx₀_cases : x₀ = pZero ∨ x₀ = pPos ∨ x₀ = pNeg := by simpa [hF_set] using hx₀
    obtain ⟨hcl_ge1, hmu_eq⟩ := hcl_eq x₀ hx₀_cases
    have hS : (closedLoopState noHmuFd μStar x₀,
        fun k ↦ μStar (closedLoopState noHmuFd μStar x₀ k)) ∈ trajSetS noHmuFd noHmuG := by
      refine mem_trajSetS_iff.mpr ⟨fun k ↦ (hg_iff _ _).mpr (Or.inl ⟨?_, Or.inl (hmu_eq k)⟩),
        isDynamicsTrajectory_closedLoopState noHmuFd μStar x₀⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hx₀_cases
      · exact Or.inl (hcl_ge1 k hk)
    have hfa : HasLongRunAvg noHmuFa (closedLoopState noHmuFd μStar x₀)
        (fun k ↦ μStar (closedLoopState noHmuFd μStar x₀ k)) 0 := by
      refine hasLongRunAvg_of_tendsto_stage (tendsto_const_nhds.congr fun k ↦ ?_)
      refine (hfa_vals.1 _ ?_ _).symm
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hx₀_cases
      · exact Or.inl (hcl_ge1 k hk)
    have hfc : HasLongRunAvg noHmuFc (closedLoopState noHmuFd μStar x₀)
        (fun k ↦ μStar (closedLoopState noHmuFd μStar x₀ k)) 0 :=
      (huniq_inf _ _ hS hfa).2.2.2
    refine ⟨⟨rfl, hS, hfa⟩, hfc, fun x' u' c' hfeas' hc' ↦ ?_⟩
    exact (hc'.unique (huniq_inf x' u' hfeas'.2.1 hfeas'.2.2).2.2.2).ge
  let D : Set (Fin 2 → ℝ) := {pZero, pPos, pNeg, pTrapPos, pTrapNeg, pTrapZero}
  have hD_inv : ∀ p ∈ D, ∀ u, noHmuG p u ≤ 0 → noHmuFd p u ∈ D := by
    intro p _ u hgu
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (hg_iff p u).mp hgu with ⟨hp, hu⟩ | ⟨hp, rfl⟩
    · rcases hu with rfl | rfl | rfl
      · rw [(hfd_vals.1 p hp).1]; exact Or.inl rfl
      · rw [(hfd_vals.1 p hp).2.1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [(hfd_vals.1 p hp).2.2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [hfd_vals.2 p hp]
      rcases hp with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hbellman : ∀ t, IsBellmanStepOn D D (relaxedStageCost noHmuFc noHmuFa 0)
      noHmuFd noHmuG (noHmuVal t) (noHmuPolicy (t + 1)) (noHmuVal (t + 1)) := by
    intro t p hp
    rw [relaxedStageCost_zero]
    have hval_zero_ge : -1 ≤ noHmuVal t pZero := by
      dsimp only [noHmuVal, pZero]; norm_num; split_ifs <;> norm_num
    have htrap_step : ∀ q, q = pTrapPos ∨ q = pTrapNeg ∨ q = pTrapZero →
        noHmuG q (noHmuPolicy (t + 1) q) ≤ 0 ∧ noHmuFd q (noHmuPolicy (t + 1) q) ∈ D ∧
        noHmuVal (t + 1) q = noHmuFc q (noHmuPolicy (t + 1) q) +
          noHmuVal t (noHmuFd q (noHmuPolicy (t + 1) q)) ∧
        ∀ u, noHmuG q u ≤ 0 → noHmuFd q u ∈ D →
          noHmuVal (t + 1) q ≤ noHmuFc q u + noHmuVal t (noHmuFd q u) := by
      intro q hq
      have hq1 : q 1 = 1 := by
        rcases hq with rfl | rfl | rfl <;> norm_num [pTrapPos, pTrapNeg, pTrapZero]
      have hpol : noHmuPolicy (t + 1) q = uZero := by
        dsimp only [noHmuPolicy]; simp [hq1, huZero_eq]
      have hval1 : noHmuVal (t + 1) q = 0 := by
        dsimp only [noHmuVal]; simp [hq1]
      have hvalt : noHmuVal t q = 0 := by
        dsimp only [noHmuVal]; simp [hq1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpol]; exact (hg_iff q uZero).mpr (Or.inr ⟨hq, rfl⟩)
      · rw [hpol, hfd_vals.2 q hq]; simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hq with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rw [hpol, hfd_vals.2 q hq, hval1, hvalt, hfc_vals.2.2.2.2.2.2.2.2.2 q hq, add_zero]
      · intro u hgu _
        rw [hval1]
        rcases (hg_iff q u).mp hgu with ⟨hb, _⟩ | ⟨_, rfl⟩
        · exfalso; rcases hb with h | h | h <;> have h1 := congr_fun h 1 <;>
            norm_num [pZero, pPos, pNeg, hq1] at h1
        · rw [hfd_vals.2 q hq, hvalt, hfc_vals.2.2.2.2.2.2.2.2.2 q hq, add_zero]
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · have hpol : noHmuPolicy (t + 1) pZero = ![if Odd (t + 1) then 1 else -1] := by
        dsimp only [noHmuPolicy, pZero]; norm_num
      have hval1 : noHmuVal (t + 1) pZero = -1 := by
        dsimp only [noHmuVal, pZero]; norm_num
      have h_cases : (noHmuPolicy (t + 1) pZero = uPos ∧ noHmuFd pZero uPos = pTrapPos) ∨
          (noHmuPolicy (t + 1) pZero = uNeg ∧ noHmuFd pZero uNeg = pTrapNeg) := by
        rw [hpol]; split_ifs with hodd
        · exact Or.inl ⟨rfl, (hfd_vals.1 pZero (Or.inl rfl)).2.1⟩
        · exact Or.inr ⟨rfl, (hfd_vals.1 pZero (Or.inl rfl)).2.2⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases h_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
          exact (hg_iff pZero _).mpr (Or.inl ⟨Or.inl rfl, by simp⟩)
      · rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [D]
      · rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hval1, hfc_vals.2.1]; dsimp only [noHmuVal, pTrapPos]; norm_num
        · rw [h1, h2, hval1, hfc_vals.2.2.1]; dsimp only [noHmuVal, pTrapNeg]; norm_num
      · intro u hgu _
        rw [hval1]
        rcases (hg_iff pZero u).mp hgu with ⟨_, rfl | rfl | rfl⟩ | ⟨htop, _⟩
        · rw [(hfd_vals.1 pZero (Or.inl rfl)).1, hfc_vals.1]; linarith
        · rw [(hfd_vals.1 pZero (Or.inl rfl)).2.1, hfc_vals.2.1]
          dsimp only [noHmuVal, pTrapPos]; norm_num
        · rw [(hfd_vals.1 pZero (Or.inl rfl)).2.2, hfc_vals.2.2.1]
          dsimp only [noHmuVal, pTrapNeg]; norm_num
        · rcases htop with h | h | h <;> have h1 := congr_fun h 1 <;>
            norm_num [pZero, pTrapPos, pTrapNeg, pTrapZero] at h1
    · have hpol : noHmuPolicy (t + 1) pPos = uNeg := by
        dsimp only [noHmuPolicy, pPos, uNeg]; norm_num
      have hval1 : noHmuVal (t + 1) pPos = -(9 / 2 : ℝ) := by
        dsimp only [noHmuVal, pPos]; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpol]; exact (hg_iff pPos uNeg).mpr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)
      · rw [hpol, (hfd_vals.1 pPos (Or.inr (Or.inl rfl))).2.2]; simp [D]
      · rw [hpol, (hfd_vals.1 pPos (Or.inr (Or.inl rfl))).2.2, hval1, hfc_vals.2.2.2.2.2.1]
        dsimp only [noHmuVal, pTrapNeg]; norm_num
      · intro u hgu _
        rw [hval1]
        rcases (hg_iff pPos u).mp hgu with ⟨_, rfl | rfl | rfl⟩ | ⟨htop, _⟩
        · rw [(hfd_vals.1 pPos (Or.inr (Or.inl rfl))).1, hfc_vals.2.2.2.1]; linarith
        · rw [(hfd_vals.1 pPos (Or.inr (Or.inl rfl))).2.1, hfc_vals.2.2.2.2.1]
          dsimp only [noHmuVal, pTrapPos]; norm_num
        · rw [(hfd_vals.1 pPos (Or.inr (Or.inl rfl))).2.2, hfc_vals.2.2.2.2.2.1]
          dsimp only [noHmuVal, pTrapNeg]; norm_num
        · rcases htop with h | h | h <;> have h1 := congr_fun h 1 <;>
            norm_num [pPos, pTrapPos, pTrapNeg, pTrapZero] at h1
    · have hpol : noHmuPolicy (t + 1) pNeg = uPos := by
        dsimp only [noHmuPolicy, pNeg, uPos]; norm_num
      have hval1 : noHmuVal (t + 1) pNeg = -(11 / 2 : ℝ) := by
        dsimp only [noHmuVal, pNeg]; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpol]; exact (hg_iff pNeg uPos).mpr (Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩)
      · rw [hpol, (hfd_vals.1 pNeg (Or.inr (Or.inr rfl))).2.1]; simp [D]
      · rw [hpol, (hfd_vals.1 pNeg (Or.inr (Or.inr rfl))).2.1, hval1, hfc_vals.2.2.2.2.2.2.2.1]
        dsimp only [noHmuVal, pTrapPos]; norm_num
      · intro u hgu _
        rw [hval1]
        rcases (hg_iff pNeg u).mp hgu with ⟨_, rfl | rfl | rfl⟩ | ⟨htop, _⟩
        · rw [(hfd_vals.1 pNeg (Or.inr (Or.inr rfl))).1, hfc_vals.2.2.2.2.2.2.1]; linarith
        · rw [(hfd_vals.1 pNeg (Or.inr (Or.inr rfl))).2.1, hfc_vals.2.2.2.2.2.2.2.1]
          dsimp only [noHmuVal, pTrapPos]; norm_num
        · rw [(hfd_vals.1 pNeg (Or.inr (Or.inr rfl))).2.2, hfc_vals.2.2.2.2.2.2.2.2.1]
          dsimp only [noHmuVal, pTrapNeg]; norm_num
        · rcases htop with h | h | h <;> have h1 := congr_fun h 1 <;>
            norm_num [pNeg, pTrapPos, pTrapNeg, pTrapZero] at h1
    · exact htrap_step pTrapPos (Or.inl rfl)
    · exact htrap_step pTrapNeg (Or.inr (Or.inl rfl))
    · exact htrap_step pTrapZero (Or.inr (Or.inr rfl))
  have hdev2 : ∀ k ≥ 2, policyDeviation X noHmuFd noHmuG noHmuMuR k 0 = 2 := by
    intro k hk
    have hh_pos : 1 ≤ halfHorizonCeil k := by rw [halfHorizonCeil_def]; omega
    have h0_mem : (0 : Fin 2 → ℝ) ∈
        griddedFeasibleSet X noHmuFd noHmuG (noHmuMuR k 0) (halfHorizonCeil k) := by
      rw [mem_griddedFeasibleSet_iff]
      refine ⟨Finset.mem_singleton_self 0, fun k' _ ↦ ?_⟩
      have hpol0 : noHmuMuR k 0 0 = ![if Odd k then 1 else -1] := by
        dsimp only [noHmuMuR, noHmuPolicy]; simp
      have hcl_ge1 : ∀ j ≥ 1, closedLoopState noHmuFd (noHmuMuR k 0) 0 j =
          if Odd k then pTrapPos else pTrapNeg := by
        intro j hj
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        induction r with
        | zero =>
          rw [closedLoopState_succ, closedLoopState_zero, hpol0, hpZero_eq]
          split_ifs with hodd
          · exact (hfd_vals.1 pZero (Or.inl rfl)).2.1
          · exact (hfd_vals.1 pZero (Or.inl rfl)).2.2
        | succ r ih =>
          rw [closedLoopState_succ, ih (by omega)]
          split_ifs with hodd
          · have hpol_t : noHmuMuR k 0 pTrapPos = uZero := by
              dsimp only [noHmuMuR, noHmuPolicy, pTrapPos]; simp [huZero_eq]
            rw [hpol_t]; exact hfd_vals.2 pTrapPos (Or.inl rfl)
          · have hpol_t : noHmuMuR k 0 pTrapNeg = uZero := by
              dsimp only [noHmuMuR, noHmuPolicy, pTrapNeg]; simp [huZero_eq]
            rw [hpol_t]; exact hfd_vals.2 pTrapNeg (Or.inr (Or.inl rfl))
      rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · rw [closedLoopState_zero, hpol0]
        conv_lhs => rw [hpZero_eq]
        split_ifs with hodd
        · exact show noHmuG pZero uPos ≤ (0 : Fin 2 → ℝ) from
            (hg_iff pZero uPos).mpr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)
        · exact show noHmuG pZero uNeg ≤ (0 : Fin 2 → ℝ) from
            (hg_iff pZero uNeg).mpr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)
      · rw [hcl_ge1 k' hk']
        split_ifs with hodd
        · have hpol_t : noHmuMuR k 0 pTrapPos = uZero := by
            dsimp only [noHmuMuR, noHmuPolicy, pTrapPos]; simp [huZero_eq]
          rw [hpol_t]; exact (hg_iff pTrapPos uZero).mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
        · have hpol_t : noHmuMuR k 0 pTrapNeg = uZero := by
            dsimp only [noHmuMuR, noHmuPolicy, pTrapNeg]; simp [huZero_eq]
          rw [hpol_t]; exact (hg_iff pTrapNeg uZero).mpr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩)
    apply le_antisymm
    · refine (policyDeviation_le_iff ⟨0, h0_mem⟩).mpr fun x hx k' _ ↦ ?_
      have hx0 : x = 0 := Finset.mem_singleton.mp (griddedFeasibleSet_subset _ _ _ _ _ hx)
      subst hx0
      dsimp only [noHmuMuR, noHmuPolicy]; simp only [Pi.zero_apply, ↓reduceIte,
        Matrix.cons_val_zero]
      split_ifs <;> norm_num
    · have hle := abs_policy_sub_le_policyDeviation (X := X) (fd := noHmuFd) (g := noHmuG)
        (μR := noHmuMuR) (k := k) (k' := 1) h0_mem hh_pos 0
      have hodd_iff : Odd (k - 1) ↔ ¬ Odd k := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp [Nat.odd_add_one]
      have hval2 : |noHmuMuR k 0 0 0 - noHmuMuR k 1 0 0| = 2 := by
        dsimp only [noHmuMuR, noHmuPolicy]
        simp only [Nat.sub_zero, Pi.zero_apply, ↓reduceIte, Matrix.cons_val_zero, hodd_iff]
        split_ifs <;> norm_num
      linarith
  refine ⟨noHmuFc, noHmuFd, noHmuG, noHmuFa, μStar, noHmuMuR, X, rfl, ?_, hcb, hF_set,
    ?_, ?_, ?_, ?_, hdev2, ?_⟩
  · intro x hx; rw [Finset.mem_coe, Finset.mem_singleton] at hx
    rw [hx, hpZero_eq, hF_set]; exact Or.inl rfl
  · refine hasUniqueOptimalTraj_iff.mpr fun x₀ hx₀ ↦
      ⟨closedLoopState noHmuFd μStar x₀, fun k ↦ μStar (closedLoopState noHmuFd μStar x₀ k), 0,
       hcl_opt x₀ hx₀, fun x' u' _ h' ↦ ?_⟩
    obtain ⟨_, hx'_pos, hu'_all, _⟩ := huniq_inf x' u' h'.1.2.1 h'.1.2.2
    have hx₀_cases : x₀ = pZero ∨ x₀ = pPos ∨ x₀ = pNeg := by simpa [hF_set] using hx₀
    obtain ⟨hcl_ge1, hmu_eq⟩ := hcl_eq x₀ hx₀_cases
    refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact h'.1.1
      · rw [hx'_pos t ht, hcl_ge1 t ht]
    · rw [hu'_all t, hmu_eq t]
  · exact isStationaryOptimalPolicy_iff.mpr fun x₀ hx₀ ↦ ⟨0, hcl_opt x₀ hx₀⟩
  · refine hasEquilibriumConvergence_iff.mpr ⟨fun x₀ ↦ closedLoopState noHmuFd μStar x₀,
      fun x₀ k ↦ μStar (closedLoopState noHmuFd μStar x₀ k), fun _ ↦ 0,
      ⟨pZero, by simp [hF_set]⟩, fun x₀ hx₀ ↦ ?_, ?_⟩
    · have hx₀_cases : x₀ = pZero ∨ x₀ = pPos ∨ x₀ = pNeg := by simpa [hF_set] using hx₀
      obtain ⟨hcl_ge1, hmu_eq⟩ := hcl_eq x₀ hx₀_cases
      refine ⟨hcl_opt x₀ hx₀, ?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with t ht
        rw [hcl_ge1 t ht, hpZero_eq]
      · exact tendsto_const_nhds.congr fun t ↦ huZero_eq.trans (hmu_eq t).symm
    · rw [isLyapunovStableOn_iff_supNorm]
      refine fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ hxδ k ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hxδ
      · have hx₀_cases : x₀ = pZero ∨ x₀ = pPos ∨ x₀ = pNeg := by simpa [hF_set] using hx₀
        rw [(hcl_eq x₀ hx₀_cases).1 k hk, ← hpZero_eq, sub_self, norm_zero]
        exact hε
  · intro k _
    have hver := (bellman_verification_invariant (fc := noHmuFc) (fa := noHmuFa) (lam := 0)
      (fd := noHmuFd) (g := noHmuG) (D := D) (C := noHmuVal) (μ := noHmuPolicy) (N := k)
      hD_inv (fun x _ ↦ rfl) (fun t _ ↦ hbellman t)).2
    intro x₀ hx₀
    have hx₀D : x₀ ∈ D := by
      rw [hF_set] at hx₀; simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₀ ⊢
      rcases hx₀ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    exact hver x₀ hx₀D
  · intro htend
    have htend0 : Filter.Tendsto (fun k ↦ policyDeviation X noHmuFd noHmuG noHmuMuR k 0)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pi_nhds.mp htend) 0
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (htend0 (Metric.ball_mem_nhds 0 zero_lt_one))
    have hlt := hM (max M 2) (le_max_left _ _)
    dsimp only at hlt
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hdev2 (max M 2) (le_max_right _ _)] at hlt
    norm_num at hlt

private noncomputable def noHtrackFc (p : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  sat2 (p 0 * (1 - p 1))

private noncomputable def noHtrackFd (p : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![sat2 (max (p 0 - 1 / 2) 0 + (1 / 2) * p 1 + (1 / 2) * u 0), sat2 (p 1 + u 0)]

private noncomputable def noHtrackG (p : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![sat2 (min (|p 0| + |p 1|)
      (min (|p 0 - 1| + |p 1|) (|p 0 - 1 / 2| + min (|p 1|) (|p 1 - 1|)))),
    sat2 (min (|u 0|) (|p 0 - 1 / 2| + |p 1| + |u 0 - 1|))]

private noncomputable def noHtrackFa (p : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  sat2 (p 1)

private noncomputable def noHtrackMu (p : Fin 2 → ℝ) : Fin 1 → ℝ :=
  if p = ![1 / 2, 0] then ![1] else ![0]

private noncomputable def noHtrackVal (r : ℕ) (p : Fin 2 → ℝ) : ℝ :=
  if r = 0 then 0
  else if p = ![1, 0] then (if r = 1 then 1 else 3 / 2)
  else if p = ![1 / 2, 0] then 1 / 2
  else 0

/-- Counterexample showing that off-grid closed-loop rollout tracking `htrack` cannot be dropped
from `tendsto_deviations_zero_of_stationary_equilibriumConvergence`: there exists a 2D continuous
bounded system with `X = {![0, 0], ![1, 0]} ⊆ feasibleInitSet` satisfying `IsContBoundedProblem`,
`HasUniqueOptimalTraj`, `IsStationaryOptimalPolicy`, `HasEquilibriumConvergence`, finite-horizon
optimality of `μR k` on `feasibleInitSet`, and exact on-grid agreement `μR k k' x = μStar x` for all
`x ∈ X`, yet `stateDeviation X fd g μR k 1 = 1 / 2` for every `k ≥ 3`. -/
theorem exists_counterexample_prop_conv_ucpadp_eps_without_htrack :
    ∃ (fc : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (g : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (fa : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (μStar : (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (μR : ℕ → ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (X : Finset (Fin 2 → ℝ)),
      X = {![0, 0], ![1, 0]} ∧
      (X : Set (Fin 2 → ℝ)) ⊆ feasibleInitSet fd g fa 0 ∧
      IsContBoundedProblem fc fd g fa ∧
      feasibleInitSet fd g fa 0 = {![0, 0], ![1, 0], ![1 / 2, 0]} ∧
      HasUniqueOptimalTraj fc fd g fa 0 ∧
      IsStationaryOptimalPolicy fc fd g fa 0 μStar ∧
      HasEquilibriumConvergence fc fd g fa 0 0 0 ∧
      (∀ k ≥ 1, IsFiniteHorizonOptimalPolicySeq fc fd g fa 0 k (feasibleInitSet fd g fa 0) (μR k)) ∧
      (∀ k k', ∀ x ∈ X, μR k k' x = μStar x) ∧
      (∀ k ≥ 3, stateDeviation X fd g μR k 1 = 1 / 2) ∧
      ¬ Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0) := by
  let q00 : Fin 2 → ℝ := ![0, 0]
  let q10 : Fin 2 → ℝ := ![1, 0]
  let qHalf0 : Fin 2 → ℝ := ![1 / 2, 0]
  let qTrap : Fin 2 → ℝ := ![1 / 2, 1]
  let u0 : Fin 1 → ℝ := ![0]
  let u1 : Fin 1 → ℝ := ![1]
  let μStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let μR : ℕ → ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ noHtrackMu
  let X : Finset (Fin 2 → ℝ) := {q00, q10}
  have hq00_eq : (0 : Fin 2 → ℝ) = q00 :=
    funext fun j ↦ by fin_cases j <;> simp [q00]
  have hu0_eq : (0 : Fin 1 → ℝ) = u0 :=
    funext fun j ↦ by fin_cases j; simp [u0]
  have hcb : IsContBoundedProblem noHtrackFc noHtrackFd noHtrackG noHtrackFa := by
    have hp0 : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0 :=
      (continuous_apply 0).comp continuous_fst
    have hp1 : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.1 1 :=
      (continuous_apply 1).comp continuous_fst
    have hu0 : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2 0 :=
      (continuous_apply 0).comp continuous_snd
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨continuous_sat2.comp (hp0.mul (continuous_const.sub hp1)),
        ⟨2, fun _ _ ↦ by simpa [noHtrackFc, Real.norm_eq_abs] using abs_sat2_le_two _⟩⟩
    · refine ⟨continuous_pi fun j ↦ ?_,
        ⟨2, fun _ _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
          fin_cases j <;> simpa [noHtrackFd, Real.norm_eq_abs] using abs_sat2_le_two _⟩⟩
      fin_cases j
      · exact continuous_sat2.comp ((((hp0.sub continuous_const).max continuous_const).add
          (continuous_const.mul hp1)).add (continuous_const.mul hu0))
      · exact continuous_sat2.comp (hp1.add hu0)
    · refine ⟨continuous_pi fun j ↦ ?_,
        ⟨2, fun _ _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
          fin_cases j <;> simpa [noHtrackG, Real.norm_eq_abs] using abs_sat2_le_two _⟩⟩
      fin_cases j
      · exact continuous_sat2.comp ((hp0.abs.add hp1.abs).min
          (((hp0.sub continuous_const).abs.add hp1.abs).min
            ((hp0.sub continuous_const).abs.add (hp1.abs.min (hp1.sub continuous_const).abs))))
      · exact continuous_sat2.comp (hu0.abs.min
          (((hp0.sub continuous_const).abs.add hp1.abs).add (hu0.sub continuous_const).abs))
    · exact ⟨continuous_sat2.comp hp1,
        ⟨2, fun _ _ ↦ by simpa [noHtrackFa, Real.norm_eq_abs] using abs_sat2_le_two _⟩⟩
  have hg_iff : ∀ p u, noHtrackG p u ≤ 0 ↔
      (p = q00 ∧ u = u0) ∨ (p = q10 ∧ u = u0) ∨
      (p = qHalf0 ∧ (u = u0 ∨ u = u1)) ∨ (p = qTrap ∧ u = u0) := by
    intro p u; constructor
    · intro hle
      have h0 : min (|p 0| + |p 1|)
          (min (|p 0 - 1| + |p 1|) (|p 0 - 1 / 2| + min (|p 1|) (|p 1 - 1|))) ≤ 0 :=
        sat2_nonpos_iff.mp (by simpa [noHtrackG] using hle 0)
      have h1 : min (|u 0|) (|p 0 - 1 / 2| + |p 1| + |u 0 - 1|) ≤ 0 :=
        sat2_nonpos_iff.mp (by simpa [noHtrackG] using hle 1)
      have hp_cases : p = q00 ∨ p = q10 ∨ p = qHalf0 ∨ p = qTrap := by
        rcases min_le_iff.mp h0 with ha | hbc
        · have hp0 : p 0 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 1)])
          have hp1 : p 1 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 0)])
          exact Or.inl (funext fun j ↦ by fin_cases j <;> simp [q00, hp0, hp1])
        · rcases min_le_iff.mp hbc with hb | hc
          · have hp0 : p 0 = 1 :=
              sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (p 1)]))
            have hp1 : p 1 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 0 - 1)])
            exact Or.inr (Or.inl (funext fun j ↦ by fin_cases j <;> simp [q10, hp0, hp1]))
          · have hmin1 : 0 ≤ min (|p 1|) (|p 1 - 1|) := le_min (abs_nonneg _) (abs_nonneg _)
            have hp0 : p 0 = 1 / 2 :=
              sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
            have hmin1' : min (|p 1|) (|p 1 - 1|) ≤ 0 := by linarith [abs_nonneg (p 0 - 1 / 2)]
            rcases min_le_iff.mp hmin1' with hp1_0 | hp1_1
            · have hp1 : p 1 = 0 := abs_nonpos_iff.mp hp1_0
              exact Or.inr (Or.inr (Or.inl
                (funext fun j ↦ by fin_cases j <;> simp [qHalf0, hp0, hp1])))
            · have hp1 : p 1 = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp hp1_1)
              exact Or.inr (Or.inr (Or.inr
                (funext fun j ↦ by fin_cases j <;> simp [qTrap, hp0, hp1])))
      rcases min_le_iff.mp h1 with hu0 | hu1
      · have hu : u = u0 := funext fun j ↦ by
          fin_cases j; simp only [Fin.zero_eta, u0, Matrix.cons_val_zero]
          exact abs_nonpos_iff.mp hu0
        rcases hp_cases with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, hu⟩
        · exact Or.inr (Or.inl ⟨rfl, hu⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hu⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hu⟩))
      · have hp0 : p 0 = 1 / 2 := sub_eq_zero.mp (abs_nonpos_iff.mp (by
          linarith [abs_nonneg (p 1), abs_nonneg (u 0 - 1)]))
        have hp1 : p 1 = 0 := abs_nonpos_iff.mp (by
          linarith [abs_nonneg (p 0 - 1 / 2), abs_nonneg (u 0 - 1)])
        have hu : u = u1 := funext fun j ↦ by
          fin_cases j; simp only [Fin.zero_eta, u1, Matrix.cons_val_zero]
          exact sub_eq_zero.mp (abs_nonpos_iff.mp (by
            linarith [abs_nonneg (p 0 - 1 / 2), abs_nonneg (p 1)]))
        have hp : p = qHalf0 := funext fun j ↦ by fin_cases j <;> simp [qHalf0, hp0, hp1]
        exact Or.inr (Or.inr (Or.inl ⟨hp, Or.inr hu⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) j
      all_goals fin_cases j <;>
        (dsimp only [noHtrackG, q00, q10, qHalf0, qTrap, u0, u1]; norm_num [sat2])
  have hfd_vals :
      noHtrackFd q00 u0 = q00 ∧ noHtrackFd q10 u0 = qHalf0 ∧
      noHtrackFd qHalf0 u0 = q00 ∧ noHtrackFd qHalf0 u1 = qTrap ∧
      noHtrackFd qTrap u0 = qTrap := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals ext j; fin_cases j <;>
      (dsimp only [noHtrackFd, q00, q10, qHalf0, qTrap, u0, u1]; norm_num [sat2])
  have hfc_vals :
      (∀ u, noHtrackFc q00 u = 0) ∧ (∀ u, noHtrackFc q10 u = 1) ∧
      (∀ u, noHtrackFc qHalf0 u = 1 / 2) ∧ (∀ u, noHtrackFc qTrap u = 0) := by
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    all_goals (dsimp only [noHtrackFc, q00, q10, qHalf0, qTrap]; norm_num [sat2])
  have hfa_vals :
      (∀ u, noHtrackFa q00 u = 0) ∧ (∀ u, noHtrackFa q10 u = 0) ∧
      (∀ u, noHtrackFa qHalf0 u = 0) ∧ (∀ u, noHtrackFa qTrap u = 1) := by
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    all_goals (dsimp only [noHtrackFa, q00, q10, qHalf0, qTrap]; norm_num [sat2])
  have huniq_inf : ∀ x u, (x, u) ∈ trajSetS noHtrackFd noHtrackG → HasLongRunAvg noHtrackFa x u 0 →
      (x 0 = q00 ∨ x 0 = q10 ∨ x 0 = qHalf0) ∧
      (∀ t ≥ 2, x t = q00) ∧ (∀ t, u t = u0) ∧ HasLongRunAvg noHtrackFc x u 0 := by
    intro x u hS hfa0
    rw [mem_trajSetS_iff, isDynamicsTrajectory_iff] at hS
    obtain ⟨hg_all, hdyn⟩ := hS
    dsimp only at hg_all hdyn
    have hnot_trap : ∀ t, x t ≠ qTrap := by
      intro t htrap
      have htrap_all : ∀ j, x (t + j) = qTrap := by
        intro j; induction j with
        | zero => simpa using htrap
        | succ j ih =>
          have hu_j : u (t + j) = u0 := by
            rcases (hg_iff (x (t + j)) (u (t + j))).mp (hg_all (t + j)) with
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hu⟩
            · exfalso; have h1 := congr_fun (ih.symm.trans h) 1
              norm_num [q00, qTrap] at h1
            · exfalso; have h1 := congr_fun (ih.symm.trans h) 1
              norm_num [q10, qTrap] at h1
            · exfalso; have h1 := congr_fun (ih.symm.trans h) 1
              norm_num [qHalf0, qTrap] at h1
            · exact hu
          rw [Nat.add_succ, hdyn (t + j), ih, hu_j, hfd_vals.2.2.2.2]
      have hlim := hasLongRunAvg_iff.mp hfa0
      have hge : ∀ N ≥ 2 * t + 2, (1 / 2 : ℝ) ≤ finiteAvg noHtrackFa x u N := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        rw [finiteAvg_def]
        have hsum : ((N - t : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range N, noHtrackFa (x k) (u k) := by
          have hsplit : N = t + (N - t) := by omega
          conv_rhs => rw [hsplit, Finset.sum_range_add]
          have h1 : (0 : ℝ) ≤ ∑ k ∈ Finset.range t, noHtrackFa (x k) (u k) :=
            Finset.sum_nonneg fun k _ ↦ by
              rcases (hg_iff (x k) (u k)).mp (hg_all k) with
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · rw [h, hfa_vals.1]
              · rw [h, hfa_vals.2.1]
              · rw [h, hfa_vals.2.2.1]
              · rw [h, hfa_vals.2.2.2]; norm_num
          have h2 : ∑ j ∈ Finset.range (N - t), noHtrackFa (x (t + j)) (u (t + j)) =
              ((N - t : ℕ) : ℝ) := by
            have hterm : ∀ j ∈ Finset.range (N - t), noHtrackFa (x (t + j)) (u (t + j)) = 1 :=
              fun j _ ↦ by rw [htrap_all j, hfa_vals.2.2.2]
            simp [Finset.sum_congr rfl hterm]
          linarith
        have hnum : (N : ℝ) ≤ 2 * ((N - t : ℕ) : ℝ) := by
          exact_mod_cast (show N ≤ 2 * (N - t) by omega)
        calc (1 / 2 : ℝ) = ((N : ℝ) / 2) * (N : ℝ)⁻¹ := by field_simp [hNpos.ne']
          _ ≤ ((N - t : ℕ) : ℝ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hNpos.le)
          _ = (N : ℝ)⁻¹ * ((N - t : ℕ) : ℝ) := mul_comm _ _
          _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, noHtrackFa (x k) (u k) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (hlim (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)))
      have hlt := hM (max M (2 * t + 2)) (le_max_left _ _)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlt
      linarith [(abs_lt.mp hlt).2, hge (max M (2 * t + 2)) (le_max_right _ _)]
    have hu_all : ∀ t, u t = u0 := by
      intro t
      rcases (hg_iff (x t) (u t)).mp (hg_all t) with
        ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨hx, hu_or⟩ | ⟨hx, _⟩
      · exact hu
      · exact hu
      · rcases hu_or with h0 | h1
        · exact h0
        · exfalso; apply hnot_trap (t + 1)
          rw [hdyn t, hx, h1, hfd_vals.2.2.2.1]
      · exact False.elim (hnot_trap t hx)
    have hx_bot : ∀ t, x t = q00 ∨ x t = q10 ∨ x t = qHalf0 := by
      intro t
      rcases (hg_iff (x t) (u t)).mp (hg_all t) with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hnot_trap t h)
    have hx_ge2 : ∀ t ≥ 2, x t = q00 := by
      have hx_ge2_aux : ∀ k, x (k + 2) = q00 := by
        intro k; induction k with
        | zero =>
          have h1 : x 1 = q00 ∨ x 1 = qHalf0 := by
            rcases hx_bot 0 with h0 | h0 | h0
            · left; rw [hdyn 0, h0, hu_all 0, hfd_vals.1]
            · right; rw [hdyn 0, h0, hu_all 0, hfd_vals.2.1]
            · left; rw [hdyn 0, h0, hu_all 0, hfd_vals.2.2.1]
          rcases h1 with h1 | h1
          · rw [hdyn 1, h1, hu_all 1, hfd_vals.1]
          · rw [hdyn 1, h1, hu_all 1, hfd_vals.2.2.1]
        | succ k ih =>
          rw [Nat.add_succ, hdyn (k + 2), ih, hu_all (k + 2), hfd_vals.1]
      intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_comm]; exact hx_ge2_aux k
    have hfc0 : HasLongRunAvg noHtrackFc x u 0 := by
      refine (hasLongRunAvg_shift_iff 2).mp (hasLongRunAvg_of_tendsto_stage ?_)
      refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [hx_ge2 (k + 2) (by omega), hfc_vals.1]
    exact ⟨hx_bot 0, hx_ge2, hu_all, hfc0⟩
  have hF_set : feasibleInitSet noHtrackFd noHtrackG noHtrackFa 0 = {q00, q10, qHalf0} := by
    ext x₀; simp only [mem_feasibleInitSet_iff, isFeasibleTrajFrom_iff, mem_avgConstraintSet_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, u, rfl, hS, hfa⟩; exact (huniq_inf x u hS hfa).1
    · intro hx₀
      let x : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then x₀ else if t = 1 then noHtrackFd x₀ u0 else q00
      refine ⟨x, fun _ ↦ u0, rfl, ?_, ?_⟩
      · have hx_mem : ∀ t, x t = q00 ∨ x t = q10 ∨ x t = qHalf0 := by
          intro t; dsimp only [x]; split_ifs with ht0 ht1
          · exact hx₀
          · rcases hx₀ with rfl | rfl | rfl
            · rw [hfd_vals.1]; exact Or.inl rfl
            · rw [hfd_vals.2.1]; exact Or.inr (Or.inr rfl)
            · rw [hfd_vals.2.2.1]; exact Or.inl rfl
          · exact Or.inl rfl
        refine mem_trajSetS_iff.mpr ⟨fun t ↦ (hg_iff _ _).mpr ?_, fun t ↦ ?_⟩
        · rcases hx_mem t with h | h | h
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr (Or.inl ⟨h, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inl rfl⟩))
        · rcases Nat.eq_zero_or_pos t with rfl | ht
          · simp [x]
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl | ht2
            · dsimp only [x]
              simp only [Nat.succ_ne_zero, ↓reduceIte, show Nat.succ 0 + 1 ≠ 0 by omega,
                show Nat.succ 0 + 1 ≠ 1 by omega, show (Nat.succ 0 : ℕ) = 1 from rfl]
              rcases hx₀ with rfl | rfl | rfl
              · rw [hfd_vals.1, hfd_vals.1]
              · rw [hfd_vals.2.1, hfd_vals.2.2.1]
              · rw [hfd_vals.2.2.1, hfd_vals.1]
            · dsimp only [x]; simp only [show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega,
                show t ≠ 0 by omega, show t ≠ 1 by omega, ↓reduceIte, hfd_vals.1]
      · refine (hasLongRunAvg_shift_iff 2).mp (hasLongRunAvg_of_tendsto_stage ?_)
        refine tendsto_const_nhds.congr fun k ↦ ?_
        dsimp only [x]; simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
        exact (hfa_vals.1 u0).symm
  have hcl_eq : ∀ p, p = q00 ∨ p = q10 ∨ p = qHalf0 →
      (∀ t ≥ 2, closedLoopState noHtrackFd μStar p t = q00) ∧
      (∀ t, μStar (closedLoopState noHtrackFd μStar p t) = u0) := by
    intro p hp
    have h1 : closedLoopState noHtrackFd μStar p 1 = q00 ∨
        closedLoopState noHtrackFd μStar p 1 = qHalf0 := by
      rw [closedLoopState_succ, closedLoopState_zero, show μStar p = u0 from hu0_eq]
      rcases hp with rfl | rfl | rfl
      · exact Or.inl hfd_vals.1
      · exact Or.inr hfd_vals.2.1
      · exact Or.inl hfd_vals.2.2.1
    have h2 : closedLoopState noHtrackFd μStar p 2 = q00 := by
      change closedLoopState noHtrackFd μStar p (1 + 1) = q00
      rw [closedLoopState_succ,
        show μStar (closedLoopState noHtrackFd μStar p 1) = u0 from hu0_eq]
      rcases h1 with h1 | h1 <;> rw [h1]
      · exact hfd_vals.1
      · exact hfd_vals.2.2.1
    have hge2 : ∀ t ≥ 2, closedLoopState noHtrackFd μStar p t = q00 := by
      have aux : ∀ k, closedLoopState noHtrackFd μStar p (k + 2) = q00 := by
        intro k; induction k with
        | zero => exact h2
        | succ k ih =>
          rw [Nat.add_succ, closedLoopState_succ, ih, show μStar q00 = u0 from hu0_eq, hfd_vals.1]
      intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_comm]; exact aux k
    exact ⟨hge2, fun _ ↦ hu0_eq⟩
  have hcl_opt : ∀ x₀ ∈ feasibleInitSet noHtrackFd noHtrackG noHtrackFa 0,
      IsOptimalTrajFrom noHtrackFc noHtrackFd noHtrackG noHtrackFa 0 x₀
        (closedLoopState noHtrackFd μStar x₀)
        (fun k ↦ μStar (closedLoopState noHtrackFd μStar x₀ k)) 0 := by
    intro x₀ hx₀
    have hx₀_cases : x₀ = q00 ∨ x₀ = q10 ∨ x₀ = qHalf0 := by simpa [hF_set] using hx₀
    obtain ⟨hcl_ge2, hmu_eq⟩ := hcl_eq x₀ hx₀_cases
    have hS : (closedLoopState noHtrackFd μStar x₀,
        fun k ↦ μStar (closedLoopState noHtrackFd μStar x₀ k)) ∈ trajSetS noHtrackFd noHtrackG := by
      refine mem_trajSetS_iff.mpr ⟨fun k ↦ (hg_iff _ _).mpr ?_,
        isDynamicsTrajectory_closedLoopState noHtrackFd μStar x₀⟩
      dsimp only
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rcases hx₀_cases with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, hmu_eq 0⟩
        · exact Or.inr (Or.inl ⟨rfl, hmu_eq 0⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (hmu_eq 0)⟩))
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
        · rw [closedLoopState_succ, closedLoopState_zero, hmu_eq 0]
          rcases hx₀_cases with rfl | rfl | rfl
          · rw [hfd_vals.1]; exact Or.inl ⟨rfl, rfl⟩
          · rw [hfd_vals.2.1]; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
          · rw [hfd_vals.2.2.1]; exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨hcl_ge2 k hk2, hmu_eq k⟩
    have hfa : HasLongRunAvg noHtrackFa (closedLoopState noHtrackFd μStar x₀)
        (fun k ↦ μStar (closedLoopState noHtrackFd μStar x₀ k)) 0 := by
      refine (hasLongRunAvg_shift_iff 2).mp (hasLongRunAvg_of_tendsto_stage ?_)
      refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [hcl_ge2 (k + 2) (by omega), hfa_vals.1]
    have hfc : HasLongRunAvg noHtrackFc (closedLoopState noHtrackFd μStar x₀)
        (fun k ↦ μStar (closedLoopState noHtrackFd μStar x₀ k)) 0 :=
      (huniq_inf _ _ hS hfa).2.2.2
    refine ⟨⟨rfl, hS, hfa⟩, hfc, fun x' u' c' hfeas' hc' ↦ ?_⟩
    exact (hc'.unique (huniq_inf x' u' hfeas'.2.1 hfeas'.2.2).2.2.2).ge
  let D : Set (Fin 2 → ℝ) := {q00, q10, qHalf0, qTrap}
  have hD_inv : ∀ p ∈ D, ∀ u, noHtrackG p u ≤ 0 → noHtrackFd p u ∈ D := by
    intro p _ u hgu
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (hg_iff p u).mp hgu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · rw [hfd_vals.1]; exact Or.inl rfl
    · rw [hfd_vals.2.1]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hfd_vals.2.2.1]; exact Or.inl rfl
    · rw [hfd_vals.2.2.2.1]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hfd_vals.2.2.2.2]; exact Or.inr (Or.inr (Or.inr rfl))
  have hbellman : ∀ t, IsBellmanStepOn D D (relaxedStageCost noHtrackFc noHtrackFa 0)
      noHtrackFd noHtrackG (noHtrackVal t) noHtrackMu (noHtrackVal (t + 1)) := by
    intro t p hp
    rw [relaxedStageCost_zero]
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have hpol : noHtrackMu q00 = u0 := by dsimp only [noHtrackMu, q00]; norm_num [u0]
      have hval1 : noHtrackVal (t + 1) q00 = 0 := by dsimp only [noHtrackVal, q00]; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpol]; exact (hg_iff q00 u0).mpr (Or.inl ⟨rfl, rfl⟩)
      · rw [hpol, hfd_vals.1]; simp [D]
      · rw [hpol, hfd_vals.1, hval1, hfc_vals.1]; dsimp only [noHtrackVal, q00]; norm_num
      · intro u hgu _
        rcases (hg_iff q00 u).mp hgu with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (exfalso; have h0 := congr_fun h 0; norm_num [q00, q10, qHalf0, qTrap] at h0)
        rw [hval1, hfd_vals.1, hfc_vals.1]; dsimp only [noHtrackVal, q00]; norm_num
    · have hpol : noHtrackMu q10 = u0 := by dsimp only [noHtrackMu, q10]; norm_num [u0]
      have hval1 : noHtrackVal (t + 1) q10 = if t + 1 = 1 then 1 else 3 / 2 := by
        dsimp only [noHtrackVal, q10]; norm_num
      have hvalt : noHtrackVal t qHalf0 = if t = 0 then 0 else 1 / 2 := by
        dsimp only [noHtrackVal, qHalf0]; norm_num
      have hsum_eq : 1 + noHtrackVal t qHalf0 = noHtrackVal (t + 1) q10 := by
        rw [hvalt, hval1]
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · norm_num
        · simp [ht.ne']; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpol]; exact (hg_iff q10 u0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [hpol, hfd_vals.2.1]; simp [D]
      · rw [hpol, hfd_vals.2.1, hfc_vals.2.1, hsum_eq]
      · intro u hgu _
        rcases (hg_iff q10 u).mp hgu with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (exfalso; have h0 := congr_fun h 0; norm_num [q00, q10, qHalf0, qTrap] at h0)
        rw [hfd_vals.2.1, hfc_vals.2.1, hsum_eq]
    · have hpol : noHtrackMu qHalf0 = u1 := by dsimp only [noHtrackMu, qHalf0]; norm_num [u1]
      have hval1 : noHtrackVal (t + 1) qHalf0 = 1 / 2 := by
        dsimp only [noHtrackVal, qHalf0]; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpol]; exact (hg_iff qHalf0 u1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
      · rw [hpol, hfd_vals.2.2.2.1]; simp [D]
      · rw [hpol, hfd_vals.2.2.2.1, hval1, hfc_vals.2.2.1]
        dsimp only [noHtrackVal, qTrap]; norm_num
      · intro u hgu _
        rw [hval1]
        rcases (hg_iff qHalf0 u).mp hgu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩
        · exfalso; have h0 := congr_fun h 0; norm_num [q00, qHalf0] at h0
        · exfalso; have h0 := congr_fun h 0; norm_num [q10, qHalf0] at h0
        · rw [hfd_vals.2.2.1, hfc_vals.2.2.1]; dsimp only [noHtrackVal, q00]; norm_num
        · rw [hfd_vals.2.2.2.1, hfc_vals.2.2.1]; dsimp only [noHtrackVal, qTrap]; norm_num
        · exfalso; have h1 := congr_fun h 1; norm_num [qHalf0, qTrap] at h1
    · have hpol : noHtrackMu qTrap = u0 := by dsimp only [noHtrackMu, qTrap]; norm_num [u0]
      have hval1 : noHtrackVal (t + 1) qTrap = 0 := by dsimp only [noHtrackVal, qTrap]; norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpol]; exact (hg_iff qTrap u0).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · rw [hpol, hfd_vals.2.2.2.2]; simp [D]
      · rw [hpol, hfd_vals.2.2.2.2, hval1, hfc_vals.2.2.2]
        dsimp only [noHtrackVal, qTrap]; norm_num
      · intro u hgu _
        rcases (hg_iff qTrap u).mp hgu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        all_goals try (exfalso; have h1 := congr_fun h 1; norm_num [q00, q10, qHalf0, qTrap] at h1)
        rw [hval1, hfd_vals.2.2.2.2, hfc_vals.2.2.2]; dsimp only [noHtrackVal, qTrap]; norm_num
  have hdev3 : ∀ k ≥ 3, stateDeviation X noHtrackFd noHtrackG μR k 1 = 1 / 2 := by
    intro k hk
    have hh2 : 2 ≤ halfHorizonCeil k := by rw [halfHorizonCeil_def]; omega
    have hpol_q00 : noHtrackMu q00 = u0 := by dsimp only [noHtrackMu, q00]; norm_num [u0]
    have hpol_q10 : noHtrackMu q10 = u0 := by dsimp only [noHtrackMu, q10]; norm_num [u0]
    have hpol_qHalf0 : noHtrackMu qHalf0 = u1 := by dsimp only [noHtrackMu, qHalf0]; norm_num [u1]
    have hpol_qTrap : noHtrackMu qTrap = u0 := by dsimp only [noHtrackMu, qTrap]; norm_num [u0]
    have hcl_q00 : ∀ j, closedLoopState noHtrackFd noHtrackMu q00 j = q00 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [closedLoopState_succ, ih, hpol_q00, hfd_vals.1]
    have hcl_q10_1 : closedLoopState noHtrackFd noHtrackMu q10 1 = qHalf0 := by
      rw [closedLoopState_succ, closedLoopState_zero, hpol_q10, hfd_vals.2.1]
    have hcl_q10_2 : closedLoopState noHtrackFd noHtrackMu q10 2 = qTrap := by
      rw [closedLoopState_succ, hcl_q10_1, hpol_qHalf0, hfd_vals.2.2.2.1]
    have hcl_q10_ge2 : ∀ j ≥ 2, closedLoopState noHtrackFd noHtrackMu q10 j = qTrap := by
      have aux : ∀ r, closedLoopState noHtrackFd noHtrackMu q10 (r + 2) = qTrap := by
        intro r; induction r with
        | zero => exact hcl_q10_2
        | succ r ih => rw [Nat.add_succ, closedLoopState_succ, ih, hpol_qTrap, hfd_vals.2.2.2.2]
      intro j hj; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_comm]; exact aux r
    have hF_grid : griddedFeasibleSet X noHtrackFd noHtrackG (μR k 0) (halfHorizonCeil k) =
        {q00, q10} := by
      ext x₀; simp only [X, mem_griddedFeasibleSet_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.1, fun hx₀ ↦ ⟨hx₀, fun k' _ ↦ ?_⟩⟩
      dsimp only [μR]
      rcases hx₀ with rfl | rfl
      · rw [hcl_q00 k', hpol_q00]; exact (hg_iff q00 u0).mpr (Or.inl ⟨rfl, rfl⟩)
      · rcases Nat.eq_zero_or_pos k' with rfl | hk'
        · rw [closedLoopState_zero, hpol_q10]
          exact (hg_iff q10 u0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk') with rfl | hk'2
          · rw [hcl_q10_1, hpol_qHalf0]
            exact (hg_iff qHalf0 u1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
          · rw [hcl_q10_ge2 k' hk'2, hpol_qTrap]
            exact (hg_iff qTrap u0).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have hne_q00_q10 : q00 ≠ q10 := fun h ↦ by
      have h0 := congr_fun h 0; norm_num [q00, q10] at h0
    have hmean1 : meanClosedLoopState
        (griddedFeasibleSet X noHtrackFd noHtrackG (μR k 0) (halfHorizonCeil k))
        noHtrackFd (μR k 0) (halfHorizonCeil k) 1 = 1 / 2 := by
      rw [hF_grid, meanClosedLoopState_apply, Finset.card_pair hne_q00_q10,
        Finset.sum_pair hne_q00_q10]
      dsimp only [μR]
      rw [hcl_q00 _, hcl_q10_ge2 _ hh2]
      norm_num [q00, qTrap]
    have hF_ne :
        (griddedFeasibleSet X noHtrackFd noHtrackG (μR k 0) (halfHorizonCeil k)).Nonempty := by
      rw [hF_grid]; exact ⟨q00, by simp⟩
    rw [stateDeviation_apply_of_nonempty hF_ne 1, hmean1]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x hx; rw [hF_grid] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      dsimp only [μR]
      rcases hx with rfl | rfl
      · rw [hcl_q00 _]; norm_num [q00]
      · rw [hcl_q10_ge2 _ hh2]; norm_num [qTrap]
    · have hq00_mem :
          q00 ∈ griddedFeasibleSet X noHtrackFd noHtrackG (μR k 0) (halfHorizonCeil k) := by
        rw [hF_grid]; simp
      calc (1 / 2 : ℝ) =
          |closedLoopState noHtrackFd (μR k 0) q00 (halfHorizonCeil k) 1 - 1 / 2| := by
            dsimp only [μR]; rw [hcl_q00 _]; norm_num [q00]
        _ ≤ _ := Finset.le_sup' (f := fun x ↦
            |closedLoopState noHtrackFd (μR k 0) x (halfHorizonCeil k) 1 - 1 / 2|) hq00_mem
  refine ⟨noHtrackFc, noHtrackFd, noHtrackG, noHtrackFa, μStar, μR, X, rfl, ?_, hcb, hF_set,
    ?_, ?_, ?_, ?_, ?_, hdev3, ?_⟩
  · intro x hx; simp only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hF_set]; rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · refine hasUniqueOptimalTraj_iff.mpr fun x₀ hx₀ ↦
      ⟨closedLoopState noHtrackFd μStar x₀,
       fun k ↦ μStar (closedLoopState noHtrackFd μStar x₀ k), 0,
       hcl_opt x₀ hx₀, fun x' u' _ h' ↦ ?_⟩
    obtain ⟨_, hx'_ge2, hu'_all, _⟩ := huniq_inf x' u' h'.1.2.1 h'.1.2.2
    have hx₀_cases : x₀ = q00 ∨ x₀ = q10 ∨ x₀ = qHalf0 := by simpa [hF_set] using hx₀
    obtain ⟨hcl_ge2, hmu_eq⟩ := hcl_eq x₀ hx₀_cases
    refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact h'.1.1
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl | ht2
        · have h1 := h'.1.2.1.2 0; dsimp only at h1
          rw [h1, h'.1.1, hu'_all 0, closedLoopState_succ, closedLoopState_zero, hmu_eq 0]
        · rw [hx'_ge2 t ht2, hcl_ge2 t ht2]
    · rw [hu'_all t, hmu_eq t]
  · exact isStationaryOptimalPolicy_iff.mpr fun x₀ hx₀ ↦ ⟨0, hcl_opt x₀ hx₀⟩
  · refine hasEquilibriumConvergence_iff.mpr ⟨fun x₀ ↦ closedLoopState noHtrackFd μStar x₀,
      fun x₀ k ↦ μStar (closedLoopState noHtrackFd μStar x₀ k), fun _ ↦ 0,
      ⟨q00, by simp [hF_set]⟩, fun x₀ hx₀ ↦ ?_, ?_⟩
    · have hx₀_cases : x₀ = q00 ∨ x₀ = q10 ∨ x₀ = qHalf0 := by simpa [hF_set] using hx₀
      obtain ⟨hcl_ge2, hmu_eq⟩ := hcl_eq x₀ hx₀_cases
      refine ⟨hcl_opt x₀ hx₀, ?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with t ht
        rw [hcl_ge2 t ht, hq00_eq]
      · exact tendsto_const_nhds.congr fun t ↦ hu0_eq.trans (hmu_eq t).symm
    · rw [isLyapunovStableOn_iff_supNorm]
      refine fun ε hε ↦ ⟨min ε (1 / 4), lt_min hε (by norm_num), fun x₀ hx₀ hxδ k ↦ ?_⟩
      have hx₀_q00 : x₀ = q00 := by
        have hx₀_cases : x₀ = q00 ∨ x₀ = q10 ∨ x₀ = qHalf0 := by simpa [hF_set] using hx₀
        rcases hx₀_cases with rfl | rfl | rfl
        · rfl
        · rw [pi_norm_lt_iff (lt_min hε (by norm_num))] at hxδ
          have := hxδ 0; norm_num [q10] at this
        · rw [pi_norm_lt_iff (lt_min hε (by norm_num))] at hxδ
          have := hxδ 0; norm_num [qHalf0] at this
      subst hx₀_q00
      have hfix : ∀ j, closedLoopState noHtrackFd μStar q00 j = q00 := fun j ↦ by
        induction j with
        | zero => rfl
        | succ j ih => rw [closedLoopState_succ, ih, show μStar q00 = u0 from hu0_eq, hfd_vals.1]
      rw [hfix k, ← hq00_eq, sub_self, norm_zero]
      exact hε
  · intro k _
    have hver := (bellman_verification_invariant (fc := noHtrackFc) (fa := noHtrackFa) (lam := 0)
      (fd := noHtrackFd) (g := noHtrackG) (D := D) (C := noHtrackVal) (μ := fun _ ↦ noHtrackMu)
      (N := k) hD_inv (fun x _ ↦ rfl) (fun t _ ↦ hbellman t)).2
    intro x₀ hx₀
    have hx₀D : x₀ ∈ D := by
      rw [hF_set] at hx₀; simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₀ ⊢
      rcases hx₀ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    exact hver x₀ hx₀D
  · intro _ _ x hx
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    have hne00 : q00 ≠ ![1 / 2, 0] := fun h ↦ by
      have h0 := congr_fun h 0; norm_num [q00] at h0
    have hne10 : q10 ≠ ![1 / 2, 0] := fun h ↦ by
      have h0 := congr_fun h 0; norm_num [q10] at h0
    rcases hx with rfl | rfl
    · dsimp only [μR, noHtrackMu, μStar]
      simp only [hne00, ↓reduceIte]; exact hu0_eq.symm
    · dsimp only [μR, noHtrackMu, μStar]
      simp only [hne10, ↓reduceIte]; exact hu0_eq.symm
  · intro htend
    have htend1 : Filter.Tendsto (fun k ↦ stateDeviation X noHtrackFd noHtrackG μR k 1)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pi_nhds.mp htend) 1
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (htend1 (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)))
    have hlt := hM (max M 3) (le_max_left _ _)
    dsimp only at hlt
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hdev3 (max M 3) (le_max_right _ _)] at hlt
    norm_num at hlt

end IndependenceCounterexamples

end Papers.arxiv_2104_11093
