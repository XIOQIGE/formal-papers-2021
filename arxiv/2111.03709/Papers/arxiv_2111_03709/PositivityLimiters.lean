module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.DGOperators
public import Papers.arxiv_2111_03709.RusanovPositivity
public import Papers.arxiv_2111_03709.CellAverageLimiter

/-!
# Pointwise Positivity and Oscillation Limiters for HyQMOM (Limiters I, III, IV)

Formalizes Sections 5.2, 5.4, and 5.5 (`limiters.tex:169-236, 465-589`, equations
`(5.17)`–`(5.19)` and `(5.27)`–`(5.34)`) of Johnson, Rossmanith, and Vaughan (`arXiv:2111.03709`),
and re-exports Section 5.3 (Limiter II and its errata disproofs) from `CellAverageLimiter`:

1. **Limiter I (`§5.2`, Prediction positivity-at-points)**:
   `predEval`, `predLimiterTheta`, `predLimiterApply`, `predLimiterApply_avg`,
   `predLimiterApply_eval`, `predLimiterTheta_mem_Icc`, and `isRealizablePrim_predLimiterApply`.
2. **Limiter III (`§5.4`, Correction positivity-at-points)**:
   `corrEval`, `corrScale`, `corrLimiterStage1Rho`, `corrLimiterStage2Press`,
   `corrLimiterStage3Kurt`, `corrLimiterApply`, `corrLimiterApply_cellAvg`, stagewise
   preservation lemmas `corrLimiterStage1Rho_bounds`, `corrLimiterStage2Press_bounds`,
   `corrLimiterStage3Kurt_bounds`, and main theorem `isRealizableCons_corrLimiterApply`.
3. **Limiter IV (`§5.5`, Unphysical oscillation limiter)**:
   `oscLimiterObservables`, `oscLimiterBounds`, `oscLimiterTheta`, `oscLimiterApply`,
   `oscLimiterApply_cellAvg`, `oscLimiterTheta_mem_Icc`, `oscLimiterApply_density_bounds`,
   and `oscLimiterApply_pressure_lower`.
-/

@[expose] public section

open Finset Real
namespace Papers.arxiv_2111_03709

/-! ### 1. Limiter I: Prediction Positivity-at-Points (`§5.2`, `limiters.tex:169-236`) -/

section LimiterI

/-- Evaluate space-time DG polynomial with modal coefficients `W` at `(τ, ξ)`. -/
noncomputable def predEval (M_O : ℕ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (τ ξ : ℝ) : Fin 5 → ℝ :=
  ∑ b : Fin (M_O * (M_O + 1) / 2), dgSpaceTimeBasisFun M_O b τ ξ • W b

lemma predEval_def (M_O : ℕ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ ξ : ℝ) :
    predEval M_O W τ ξ =
      ∑ b : Fin (M_O * (M_O + 1) / 2), dgSpaceTimeBasisFun M_O b τ ξ • W b := rfl

@[simp, grind =] theorem predEval_apply (M_O : ℕ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ ξ : ℝ) (m : Fin 5) :
    predEval M_O W τ ξ m =
      ∑ b : Fin (M_O * (M_O + 1) / 2), dgSpaceTimeBasisFun M_O b τ ξ * W b m := by
  simp [predEval_def, Finset.sum_apply, smul_eq_mul]

/-- Limiter I damping parameter `θ ∈ [0, 1]` enforcing `ρ, p, k ≥ eps` on
`spaceTimePosFinset M_O` (`(5.19)` in `limiters.tex:230`), with zero-denominator guard. -/
noncomputable def predLimiterTheta (M_O : ℕ) (eps : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) : ℝ :=
  if hM : 0 < M_O then
    ({0, 2, 4} : Finset (Fin 5)).inf' (by simp) fun m ↦
      dampingRatio (W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ m)
        ((spaceTimePosFinset M_O).inf' (spaceTimePosFinset_nonempty M_O)
          fun p ↦ predEval M_O W p.1 p.2 m) eps
  else 1

lemma predLimiterTheta_def (M_O : ℕ) (eps : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    predLimiterTheta M_O eps W =
      if hM : 0 < M_O then
        ({0, 2, 4} : Finset (Fin 5)).inf' (by simp) fun m ↦
          dampingRatio (W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ m)
            ((spaceTimePosFinset M_O).inf' (spaceTimePosFinset_nonempty M_O)
              fun p ↦ predEval M_O W p.1 p.2 m) eps
      else 1 := rfl

/-- Apply Limiter I scaling parameter `θ` to predicted modes `b ≠ 0`, preserving mode `0`. -/
noncomputable def predLimiterApply (M_O : ℕ) (θ : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ :=
  fun b ↦ if b.val = 0 then W b else θ • W b

lemma predLimiterApply_def (M_O : ℕ) (θ : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    predLimiterApply M_O θ W = fun b ↦ if b.val = 0 then W b else θ • W b := rfl

@[simp, grind =] theorem predLimiterApply_apply (M_O : ℕ) (θ : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) :
    predLimiterApply M_O θ W b = if b.val = 0 then W b else θ • W b := rfl

/-- Limiter I preserves the `0`-th space-time average mode (`⟨0, ...⟩`). -/
theorem predLimiterApply_avg {M_O : ℕ} (hM : 0 < M_O) (θ : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    predLimiterApply M_O θ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ =
      W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ := by
  simp

/-- Pointwise evaluation of Limiter I equals `(1 - θ) • W ⟨0, ...⟩ + θ • predEval M_O W τ ξ`
(`(5.18)` in `limiters.tex:220`). -/
theorem predLimiterApply_eval {M_O : ℕ} (hM : 0 < M_O) (θ : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (τ ξ : ℝ) (m : Fin 5) :
    predEval M_O (predLimiterApply M_O θ W) τ ξ m =
      (1 - θ) * W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ m +
        θ * predEval M_O W τ ξ m := by
  classical
  let b0 : Fin (M_O * (M_O + 1) / 2) := ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩
  have h1 : predEval M_O (predLimiterApply M_O θ W) τ ξ m =
      W b0 m + ∑ b ∈ Finset.univ.erase b0,
        dgSpaceTimeBasisFun M_O b τ ξ * (θ * W b m) := by
    rw [predEval_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)]
    congr 1
    · rw [dgSpaceTimeBasisFun_zero hM, one_mul, predLimiterApply_apply]; rfl
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hne : b.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h0)
      simp [hne]
  have h2 : predEval M_O W τ ξ m =
      W b0 m + ∑ b ∈ Finset.univ.erase b0, dgSpaceTimeBasisFun M_O b τ ξ * W b m := by
    rw [predEval_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)]
    rw [dgSpaceTimeBasisFun_zero hM, one_mul]
  have h3 : (∑ b ∈ Finset.univ.erase b0, dgSpaceTimeBasisFun M_O b τ ξ * (θ * W b m)) =
      θ * ∑ b ∈ Finset.univ.erase b0, dgSpaceTimeBasisFun M_O b τ ξ * W b m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h3, h2]; ring

/-- `predLimiterTheta M_O eps W` always lies in `[0, 1]`. -/
theorem predLimiterTheta_mem_Icc (M_O : ℕ) (eps : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    predLimiterTheta M_O eps W ∈ Set.Icc 0 1 := by
  rw [predLimiterTheta_def]
  split_ifs with hM
  · refine ⟨?_, ?_⟩
    · rw [Finset.le_inf'_iff]; intro m _
      exact (dampingRatio_mem_Icc _ _ _).1
    · exact (Finset.inf'_le _ (by simp : (0 : Fin 5) ∈ ({0, 2, 4} : Finset (Fin 5)))).trans
        (dampingRatio_mem_Icc _ _ _).2
  · exact ⟨zero_le_one, le_rfl⟩

private lemma predLimiterTheta_le {M_O : ℕ} (hM : 0 < M_O) (eps : ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) {m : Fin 5}
    (hm : m ∈ ({0, 2, 4} : Finset (Fin 5))) :
    predLimiterTheta M_O eps W ≤
      dampingRatio (W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ m)
        ((spaceTimePosFinset M_O).inf' (spaceTimePosFinset_nonempty M_O)
          fun q ↦ predEval M_O W q.1 q.2 m) eps := by
  rw [predLimiterTheta_def, dite_eq_left_of_eq_true (eq_true hM)]
  exact Finset.inf'_le
    (fun j ↦ dampingRatio (W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ j)
      ((spaceTimePosFinset M_O).inf' (spaceTimePosFinset_nonempty M_O)
        fun q ↦ predEval M_O W q.1 q.2 j) eps) hm

private lemma predLimiter_pointwise_bound {M_O : ℕ} (hM : 0 < M_O) {eps : ℝ}
    {W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ} {p : ℝ × ℝ}
    (hp_mem : p ∈ spaceTimePosFinset M_O) {m : Fin 5}
    (hm : m ∈ ({0, 2, 4} : Finset (Fin 5)))
    (havg : eps ≤ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ m) :
    eps ≤ predEval M_O (predLimiterApply M_O (predLimiterTheta M_O eps W) W) p.1 p.2 m := by
  have hθ := predLimiterTheta_mem_Icc M_O eps W
  have hθ_le := predLimiterTheta_le hM eps W hm
  have hmin : (spaceTimePosFinset M_O).inf' (spaceTimePosFinset_nonempty M_O)
      (fun q ↦ predEval M_O W q.1 q.2 m) ≤ predEval M_O W p.1 p.2 m :=
    Finset.inf'_le (fun q : ℝ × ℝ ↦ predEval M_O W q.1 q.2 m) hp_mem
  rw [predLimiterApply_eval hM (predLimiterTheta M_O eps W) W p.1 p.2 m]
  exact @convex_combo_ge_of_le_dampingRatio
    (W ⟨0, Nat.div_pos (Nat.mul_le_mul hM (Nat.succ_le_succ hM)) Nat.two_pos⟩ m)
    ((spaceTimePosFinset M_O).inf' (spaceTimePosFinset_nonempty M_O)
      fun q ↦ predEval M_O W q.1 q.2 m)
    eps (predEval M_O W p.1 p.2 m) (predLimiterTheta M_O eps W)
    havg hmin hθ.1 hθ_le

/-- Main Limiter I theorem: if `0 < eps`, `0 < M_O`, and the space-time cell average `W ⟨0, ...⟩`
satisfies `ρ, p, k ≥ eps`, then after applying `predLimiterApply M_O`,
every `(τ, ξ) ∈ spaceTimePosFinset M_O` satisfies `ρ, p, k ≥ eps` and `IsRealizablePrim`. -/
theorem isRealizablePrim_predLimiterApply {M_O : ℕ} (hM : 0 < M_O) {eps : ℝ} (heps : 0 < eps)
    {W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    (hρ : eps ≤ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ 0)
    (hp : eps ≤ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ 2)
    (hk : eps ≤ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ 4) :
    let W' := predLimiterApply M_O (predLimiterTheta M_O eps W) W
    ∀ p ∈ spaceTimePosFinset M_O,
      eps ≤ predEval M_O W' p.1 p.2 0 ∧
      eps ≤ predEval M_O W' p.1 p.2 2 ∧
      eps ≤ predEval M_O W' p.1 p.2 4 ∧
      IsRealizablePrim (predEval M_O W' p.1 p.2) := by
  intro W' p hp_mem
  have h0 : eps ≤ predEval M_O W' p.1 p.2 0 :=
    predLimiter_pointwise_bound hM hp_mem (by simp) hρ
  have h2 : eps ≤ predEval M_O W' p.1 p.2 2 :=
    predLimiter_pointwise_bound hM hp_mem (by simp) hp
  have h4 : eps ≤ predEval M_O W' p.1 p.2 4 :=
    predLimiter_pointwise_bound hM hp_mem (by simp) hk
  exact ⟨h0, h2, h4, (isRealizablePrim_iff (predEval M_O W' p.1 p.2)).mpr
    ⟨heps.trans_le h0, heps.trans_le h2, heps.trans_le h4⟩⟩

end LimiterI

/-! ### 2. Limiter III: Correction Positivity-at-Points (`§5.4`, `limiters.tex:465-529`) -/

section LimiterIII

/-- Evaluate spatial DG polynomial with modal coefficients `Q : Fin M_O → Fin 5 → ℝ` at `ξ`. -/
noncomputable def corrEval (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (ξ : ℝ) : Fin 5 → ℝ :=
  ∑ ℓ : Fin M_O, dgBasisFun ℓ.val ξ • Q ℓ

lemma corrEval_def (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (ξ : ℝ) :
    corrEval M_O Q ξ = ∑ ℓ : Fin M_O, dgBasisFun ℓ.val ξ • Q ℓ := rfl

@[simp, grind =] theorem corrEval_apply (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ)
    (ξ : ℝ) (m : Fin 5) :
    corrEval M_O Q ξ m = ∑ ℓ : Fin M_O, dgBasisFun ℓ.val ξ * Q ℓ m := by
  simp [corrEval_def, Finset.sum_apply, smul_eq_mul]

/-- Scale higher spatial DG modes `ℓ ≠ 0` by `θ` while preserving the cell average mode `0`. -/
noncomputable def corrScale (M_O : ℕ) (θ : ℝ) (Q : Fin M_O → Fin 5 → ℝ) :
    Fin M_O → Fin 5 → ℝ :=
  fun ℓ ↦ if ℓ.val = 0 then Q ℓ else θ • Q ℓ

lemma corrScale_def (M_O : ℕ) (θ : ℝ) (Q : Fin M_O → Fin 5 → ℝ) :
    corrScale M_O θ Q = fun ℓ ↦ if ℓ.val = 0 then Q ℓ else θ • Q ℓ := rfl

@[simp, grind =] theorem corrScale_apply (M_O : ℕ) (θ : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (ℓ : Fin M_O) :
    corrScale M_O θ Q ℓ = if ℓ.val = 0 then Q ℓ else θ • Q ℓ := rfl

/-- `corrScale` preserves the `0`-th spatial cell average mode `Q 0`. -/
theorem corrScale_cellAvg {M_O : ℕ} [NeZero M_O] (θ : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) : corrScale M_O θ Q 0 = Q 0 := by simp

/-- Pointwise evaluation of `corrScale M_O θ Q` is `(1 - θ) • Q 0 + θ • corrEval M_O Q ξ`
(`(5.27)` in `limiters.tex:471`). -/
theorem corrScale_eval {M_O : ℕ} [NeZero M_O] (θ : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) (ξ : ℝ) :
    corrEval M_O (corrScale M_O θ Q) ξ = (1 - θ) • Q 0 + θ • corrEval M_O Q ξ := by
  classical
  have h1 : corrEval M_O (corrScale M_O θ Q) ξ =
      Q 0 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin M_O),
        dgBasisFun ℓ.val ξ • (θ • Q ℓ) := by
    rw [corrEval_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin M_O))]
    congr 1
    · rw [Fin.val_zero, dgBasisFun_zero, one_smul, corrScale_cellAvg]
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hℓ).1
      simp [hne]
  have h2 : corrEval M_O Q ξ =
      Q 0 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin M_O), dgBasisFun ℓ.val ξ • Q ℓ := by
    rw [corrEval_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin M_O))]
    rw [Fin.val_zero, dgBasisFun_zero, one_smul]
  have h3 : (∑ ℓ ∈ Finset.univ.erase (0 : Fin M_O), dgBasisFun ℓ.val ξ • (θ • Q ℓ)) =
      θ • ∑ ℓ ∈ Finset.univ.erase (0 : Fin M_O), dgBasisFun ℓ.val ξ • Q ℓ := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [h1, h3, h2]
  ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Limiter III Stage 1: damp higher modes to enforce density `ρ ≥ eps` on
`spacePosFinset M_O` (`(5.28)`). -/
noncomputable def corrLimiterStage1Rho (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) : Fin M_O → Fin 5 → ℝ :=
  let ρMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
    fun ξ ↦ densityOfCons (corrEval M_O Q ξ)
  corrScale M_O (dampingRatio (densityOfCons (Q 0)) ρMin eps) Q

lemma corrLimiterStage1Rho_def (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) :
    corrLimiterStage1Rho M_O eps Q =
      let ρMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
        fun ξ ↦ densityOfCons (corrEval M_O Q ξ)
      corrScale M_O (dampingRatio (densityOfCons (Q 0)) ρMin eps) Q := rfl

/-- Limiter III Stage 2: damp higher modes to enforce pressure `p ≥ eps` on
`spacePosFinset M_O` (`(5.29)`). -/
noncomputable def corrLimiterStage2Press (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) : Fin M_O → Fin 5 → ℝ :=
  let pMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
    fun ξ ↦ pressureOfCons (corrEval M_O Q ξ)
  corrScale M_O (dampingRatio (pressureOfCons (Q 0)) pMin eps) Q

lemma corrLimiterStage2Press_def (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) :
    corrLimiterStage2Press M_O eps Q =
      let pMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
        fun ξ ↦ pressureOfCons (corrEval M_O Q ξ)
      corrScale M_O (dampingRatio (pressureOfCons (Q 0)) pMin eps) Q := rfl

/-- Limiter III Stage 3: damp higher modes to enforce modified kurtosis `k ≥ eps` on
`spacePosFinset M_O` (`limiters.tex:514-528`). -/
noncomputable def corrLimiterStage3Kurt (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) : Fin M_O → Fin 5 → ℝ :=
  let kMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
    fun ξ ↦ kurtosisOfCons (corrEval M_O Q ξ)
  corrScale M_O (dampingRatio (kurtosisOfCons (Q 0)) kMin eps) Q

lemma corrLimiterStage3Kurt_def (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) :
    corrLimiterStage3Kurt M_O eps Q =
      let kMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
        fun ξ ↦ kurtosisOfCons (corrEval M_O Q ξ)
      corrScale M_O (dampingRatio (kurtosisOfCons (Q 0)) kMin eps) Q := rfl

/-- Full sequential 3-stage Limiter III (`Stage 3 ∘ Stage 2 ∘ Stage 1`). -/
noncomputable def corrLimiterApply (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) : Fin M_O → Fin 5 → ℝ :=
  corrLimiterStage3Kurt M_O eps
    (corrLimiterStage2Press M_O eps (corrLimiterStage1Rho M_O eps Q))

lemma corrLimiterApply_def (M_O : ℕ) [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) :
    corrLimiterApply M_O eps Q =
      corrLimiterStage3Kurt M_O eps
        (corrLimiterStage2Press M_O eps (corrLimiterStage1Rho M_O eps Q)) := rfl

/-- Limiter III preserves the spatial cell average (`0`-th mode `Q 0`). -/
@[simp] theorem corrLimiterApply_cellAvg {M_O : ℕ} [NeZero M_O] (eps : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) : corrLimiterApply M_O eps Q 0 = Q 0 := by
  simp [corrLimiterApply_def, corrLimiterStage3Kurt_def, corrLimiterStage2Press_def,
    corrLimiterStage1Rho_def]

/-- Stage 1 guarantees `densityOfCons ≥ eps` at every `ξ ∈ spacePosFinset M_O`. -/
theorem corrLimiterStage1Rho_bounds {M_O : ℕ} [NeZero M_O] {eps : ℝ}
    {Q : Fin M_O → Fin 5 → ℝ} (hρ : eps ≤ densityOfCons (Q 0)) :
    ∀ ξ ∈ spacePosFinset M_O,
      eps ≤ densityOfCons (corrEval M_O (corrLimiterStage1Rho M_O eps Q) ξ) := by
  intro ξ hξ
  rw [corrLimiterStage1Rho_def]; dsimp only
  set ρMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
    fun x ↦ densityOfCons (corrEval M_O Q x)
  set θ := dampingRatio (densityOfCons (Q 0)) ρMin eps
  have hθ := dampingRatio_mem_Icc (densityOfCons (Q 0)) ρMin eps
  have hmin : ρMin ≤ densityOfCons (corrEval M_O Q ξ) :=
    Finset.inf'_le (fun x ↦ densityOfCons (corrEval M_O Q x)) hξ
  rw [corrScale_eval]
  have hlin : densityOfCons ((1 - θ) • Q 0 + θ • corrEval M_O Q ξ) =
      (1 - θ) * densityOfCons (Q 0) + θ * densityOfCons (corrEval M_O Q ξ) := by
    simp [densityOfCons_apply]
  rw [hlin]
  exact convex_combo_ge_of_le_dampingRatio hρ hmin hθ.1 le_rfl

/-- Stage 2 preserves Stage 1's `ρ ≥ eps` and enforces `p ≥ eps` by concavity of pressure. -/
theorem corrLimiterStage2Press_bounds {M_O : ℕ} [NeZero M_O] {eps : ℝ} (heps : 0 < eps)
    {Q : Fin M_O → Fin 5 → ℝ}
    (hρ0 : eps ≤ densityOfCons (Q 0)) (hp0 : eps ≤ pressureOfCons (Q 0))
    (hρ_pts : ∀ ξ ∈ spacePosFinset M_O, eps ≤ densityOfCons (corrEval M_O Q ξ)) :
    ∀ ξ ∈ spacePosFinset M_O,
      eps ≤ densityOfCons (corrEval M_O (corrLimiterStage2Press M_O eps Q) ξ) ∧
      eps ≤ pressureOfCons (corrEval M_O (corrLimiterStage2Press M_O eps Q) ξ) := by
  intro ξ hξ
  rw [corrLimiterStage2Press_def]; dsimp only
  set pMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
    fun x ↦ pressureOfCons (corrEval M_O Q x)
  set θ := dampingRatio (pressureOfCons (Q 0)) pMin eps
  obtain ⟨hθ0, hθ1⟩ := dampingRatio_mem_Icc (pressureOfCons (Q 0)) pMin eps
  have hmin : pMin ≤ pressureOfCons (corrEval M_O Q ξ) :=
    Finset.inf'_le (fun x ↦ pressureOfCons (corrEval M_O Q x)) hξ
  rw [corrScale_eval]
  have hρl := concaveOn_densityOfCons.2 (Set.mem_univ (Q 0)) (Set.mem_univ (corrEval M_O Q ξ))
    (sub_nonneg.mpr hθ1) hθ0 (by ring)
  have hρ0' : (0 : ℝ) < Q 0 0 := heps.trans_le hρ0
  have hρξ' : (0 : ℝ) < corrEval M_O Q ξ 0 := heps.trans_le (hρ_pts ξ hξ)
  have hpl := concaveOn_pressureOfCons.2 hρ0' hρξ' (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hρl hpl
  exact ⟨by nlinarith [hρ0, hρ_pts ξ hξ, hθ0, hθ1],
    (convex_combo_ge_of_le_dampingRatio hp0 hmin hθ0 le_rfl).trans hpl⟩

/-- Stage 3 preserves BOTH `ρ ≥ eps` and `p ≥ eps` and enforces `k ≥ eps` by concavity of
pressure and modified kurtosis. -/
theorem corrLimiterStage3Kurt_bounds {M_O : ℕ} [NeZero M_O] {eps : ℝ} (heps : 0 < eps)
    {Q : Fin M_O → Fin 5 → ℝ}
    (hρ0 : eps ≤ densityOfCons (Q 0)) (hp0 : eps ≤ pressureOfCons (Q 0))
    (hk0 : eps ≤ kurtosisOfCons (Q 0))
    (hpts : ∀ ξ ∈ spacePosFinset M_O,
      eps ≤ densityOfCons (corrEval M_O Q ξ) ∧ eps ≤ pressureOfCons (corrEval M_O Q ξ)) :
    ∀ ξ ∈ spacePosFinset M_O,
      eps ≤ densityOfCons (corrEval M_O (corrLimiterStage3Kurt M_O eps Q) ξ) ∧
      eps ≤ pressureOfCons (corrEval M_O (corrLimiterStage3Kurt M_O eps Q) ξ) ∧
      eps ≤ kurtosisOfCons (corrEval M_O (corrLimiterStage3Kurt M_O eps Q) ξ) := by
  intro ξ hξ
  rw [corrLimiterStage3Kurt_def]; dsimp only
  set kMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
    fun x ↦ kurtosisOfCons (corrEval M_O Q x)
  set θ := dampingRatio (kurtosisOfCons (Q 0)) kMin eps
  obtain ⟨hθ0, hθ1⟩ := dampingRatio_mem_Icc (kurtosisOfCons (Q 0)) kMin eps
  have hmin : kMin ≤ kurtosisOfCons (corrEval M_O Q ξ) :=
    Finset.inf'_le (fun x ↦ kurtosisOfCons (corrEval M_O Q x)) hξ
  rw [corrScale_eval]
  have hρl := concaveOn_densityOfCons.2 (Set.mem_univ (Q 0)) (Set.mem_univ (corrEval M_O Q ξ))
    (sub_nonneg.mpr hθ1) hθ0 (by ring)
  have hρ0' : (0 : ℝ) < Q 0 0 := heps.trans_le hρ0
  have hρξ' : (0 : ℝ) < corrEval M_O Q ξ 0 := heps.trans_le (hpts ξ hξ).1
  have hpl := concaveOn_pressureOfCons.2 hρ0' hρξ' (sub_nonneg.mpr hθ1) hθ0 (by ring)
  have hkl := concaveOn_kurtosisOfCons.2 ⟨hρ0', heps.trans_le hp0⟩
    ⟨hρξ', heps.trans_le (hpts ξ hξ).2⟩ (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hρl hpl hkl
  exact ⟨by nlinarith [hρ0, (hpts ξ hξ).1, hθ0, hθ1],
    by nlinarith [hp0, (hpts ξ hξ).2, hθ0, hθ1],
    (convex_combo_ge_of_le_dampingRatio hk0 hmin hθ0 le_rfl).trans hkl⟩

/-- **Main Limiter III positivity theorem**: if `0 < eps` and the cell average `Q 0` satisfies
`ρ, p, k ≥ eps`, then after sequential Stages 1–3 (`corrLimiterApply M_O eps Q`), every
spatial positivity point `ξ ∈ spacePosFinset M_O` satisfies `ρ, p, k ≥ eps` and
`IsRealizableCons`. -/
theorem isRealizableCons_corrLimiterApply {M_O : ℕ} [NeZero M_O] {eps : ℝ} (heps : 0 < eps)
    {Q : Fin M_O → Fin 5 → ℝ}
    (hρ : eps ≤ densityOfCons (Q 0)) (hp : eps ≤ pressureOfCons (Q 0))
    (hk : eps ≤ kurtosisOfCons (Q 0)) :
    let Q' := corrLimiterApply M_O eps Q
    ∀ ξ ∈ spacePosFinset M_O,
      eps ≤ densityOfCons (corrEval M_O Q' ξ) ∧
      eps ≤ pressureOfCons (corrEval M_O Q' ξ) ∧
      eps ≤ kurtosisOfCons (corrEval M_O Q' ξ) ∧
      IsRealizableCons (corrEval M_O Q' ξ) := by
  intro Q' ξ hξ
  set Q₁ := corrLimiterStage1Rho M_O eps Q
  set Q₂ := corrLimiterStage2Press M_O eps Q₁
  have hQ₁0 : Q₁ 0 = Q 0 := by simp [Q₁, corrLimiterStage1Rho_def]
  have hQ₂0 : Q₂ 0 = Q 0 := by simp [Q₂, corrLimiterStage2Press_def, hQ₁0]
  have h1 := corrLimiterStage1Rho_bounds hρ
  have h2 := corrLimiterStage2Press_bounds heps
    (by change eps ≤ densityOfCons (Q₁ 0); rw [hQ₁0]; exact hρ)
    (by change eps ≤ pressureOfCons (Q₁ 0); rw [hQ₁0]; exact hp) h1
  have h3 := corrLimiterStage3Kurt_bounds heps
    (by change eps ≤ densityOfCons (Q₂ 0); rw [hQ₂0]; exact hρ)
    (by change eps ≤ pressureOfCons (Q₂ 0); rw [hQ₂0]; exact hp)
    (by change eps ≤ kurtosisOfCons (Q₂ 0); rw [hQ₂0]; exact hk) h2 ξ hξ
  exact ⟨h3.1, h3.2.1, h3.2.2, (isRealizableCons_iff _).mpr
    ⟨heps.trans_le h3.1, heps.trans_le h3.2.1, heps.trans_le h3.2.2⟩⟩

end LimiterIII

/-! ### 3. Limiter IV: Unphysical Oscillation Limiter (`§5.5`, `limiters.tex:533-587`) -/

section LimiterIV

/-- Five observable variables `{ρ, u, p, h, r}` monitored by Limiter IV (`limiters.tex:539`). -/
noncomputable def oscLimiterObservables (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![densityOfCons q, velocityOfCons q, pressureOfCons q, heatFluxOfCons q, fourthCentralOfCons q]

lemma oscLimiterObservables_def (q : Fin 5 → ℝ) :
    oscLimiterObservables q =
      ![densityOfCons q, velocityOfCons q, pressureOfCons q,
        heatFluxOfCons q, fourthCentralOfCons q] := rfl

@[simp, grind =] theorem oscLimiterObservables_apply (q : Fin 5 → ℝ) (ℓ : Fin 5) :
    oscLimiterObservables q ℓ =
      ![densityOfCons q, velocityOfCons q, pressureOfCons q,
        heatFluxOfCons q, fourthCentralOfCons q] ℓ := rfl

/-- Upper and lower neighborhood bounds `(M, m)` with `A0 * h^(3/2)` relaxation (`(5.31)`). -/
noncomputable def oscLimiterBounds (A0 h : ℝ) (wBar wMaxNb wMinNb : Fin 5 → ℝ) :
    (Fin 5 → ℝ) × (Fin 5 → ℝ) :=
  (fun ℓ ↦ max (wBar ℓ + A0 * h ^ (3 / 2 : ℝ)) (wMaxNb ℓ),
   fun ℓ ↦ min (wBar ℓ - A0 * h ^ (3 / 2 : ℝ)) (wMinNb ℓ))

lemma oscLimiterBounds_def (A0 h : ℝ) (wBar wMaxNb wMinNb : Fin 5 → ℝ) :
    oscLimiterBounds A0 h wBar wMaxNb wMinNb =
      (fun ℓ ↦ max (wBar ℓ + A0 * h ^ (3 / 2 : ℝ)) (wMaxNb ℓ),
       fun ℓ ↦ min (wBar ℓ - A0 * h ^ (3 / 2 : ℝ)) (wMinNb ℓ)) := rfl

/-- Cellwise maximum of observable `ℓ` over `spacePosFinset M_O` (`(5.30)`). -/
noncomputable def oscCellMax (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (ℓ : Fin 5) : ℝ :=
  (spacePosFinset M_O).sup' (spacePosFinset_nonempty M_O)
    fun ξ ↦ oscLimiterObservables (corrEval M_O Q ξ) ℓ

lemma oscCellMax_def (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (ℓ : Fin 5) :
    oscCellMax M_O Q ℓ = (spacePosFinset M_O).sup' (spacePosFinset_nonempty M_O)
      fun ξ ↦ oscLimiterObservables (corrEval M_O Q ξ) ℓ := rfl

/-- Cellwise minimum of observable `ℓ` over `spacePosFinset M_O` (`(5.30)`). -/
noncomputable def oscCellMin (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (ℓ : Fin 5) : ℝ :=
  (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
    fun ξ ↦ oscLimiterObservables (corrEval M_O Q ξ) ℓ

lemma oscCellMin_def (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (ℓ : Fin 5) :
    oscCellMin M_O Q ℓ = (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
      fun ξ ↦ oscLimiterObservables (corrEval M_O Q ξ) ℓ := rfl

/-- Guarded upper oscillation ratio `min 1 ((10/11) * (M - wBar) / (wMax - wBar))` in `[0, 1]`. -/
noncomputable def oscUpperRatio (M wBar wMax : ℝ) : ℝ :=
  if wMax ≤ wBar then 1
  else max 0 (min 1 ((10 / 11 : ℝ) * ((M - wBar) / (wMax - wBar))))

lemma oscUpperRatio_def (M wBar wMax : ℝ) :
    oscUpperRatio M wBar wMax =
      if wMax ≤ wBar then 1
      else max 0 (min 1 ((10 / 11 : ℝ) * ((M - wBar) / (wMax - wBar)))) := rfl

/-- Guarded lower oscillation ratio `min 1 ((10/11) * (m - wBar) / (wMin - wBar))` in `[0, 1]`. -/
noncomputable def oscLowerRatio (m wBar wMin : ℝ) : ℝ :=
  if wBar ≤ wMin then 1
  else max 0 (min 1 ((10 / 11 : ℝ) * ((m - wBar) / (wMin - wBar))))

lemma oscLowerRatio_def (m wBar wMin : ℝ) :
    oscLowerRatio m wBar wMin =
      if wBar ≤ wMin then 1
      else max 0 (min 1 ((10 / 11 : ℝ) * ((m - wBar) / (wMin - wBar)))) := rfl

private lemma oscUpperRatio_mem_Icc (M wBar wMax : ℝ) :
    oscUpperRatio M wBar wMax ∈ Set.Icc 0 1 := by
  dsimp only [oscUpperRatio]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma oscLowerRatio_mem_Icc (m wBar wMin : ℝ) :
    oscLowerRatio m wBar wMin ∈ Set.Icc 0 1 := by
  dsimp only [oscLowerRatio]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma osc_upper_combo_le {M wBar wMax x θ : ℝ}
    (hw : wBar ≤ M) (hx : x ≤ wMax) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ oscUpperRatio M wBar wMax) :
    (1 - θ) * wBar + θ * x ≤ M := by
  have hθ_le_one : θ ≤ 1 := hθ1.trans (oscUpperRatio_mem_Icc M wBar wMax).2
  by_cases hcase : wMax ≤ M
  · have hxM : x ≤ M := hx.trans hcase; nlinarith
  · push Not at hcase
    have hlt : wBar < wMax := hw.trans_lt hcase
    have hden : 0 < wMax - wBar := sub_pos.mpr hlt
    have hnum : 0 ≤ M - wBar := sub_nonneg.mpr hw
    have hrat_le_one : (10 / 11 : ℝ) * ((M - wBar) / (wMax - wBar)) ≤ 1 := by
      have hq : (M - wBar) / (wMax - wBar) ≤ 1 := (div_le_one hden).mpr (by linarith)
      nlinarith
    have hrat_nn : 0 ≤ (10 / 11 : ℝ) * ((M - wBar) / (wMax - wBar)) :=
      mul_nonneg (by norm_num) (div_nonneg hnum hden.le)
    have hrat_eq : oscUpperRatio M wBar wMax =
        (10 / 11 : ℝ) * ((M - wBar) / (wMax - wBar)) := by
      rw [oscUpperRatio, ite_eq_right (not_le.mpr hlt),
        min_eq_right hrat_le_one, max_eq_right hrat_nn]
    rw [hrat_eq] at hθ1
    have hq_nn : 0 ≤ (M - wBar) / (wMax - wBar) := div_nonneg hnum hden.le
    have hθ_div : θ ≤ (M - wBar) / (wMax - wBar) := hθ1.trans (by nlinarith)
    have hmul : θ * (wMax - wBar) ≤ M - wBar := (le_div_iff₀ hden).mp hθ_div
    have hmono : θ * x ≤ θ * wMax := mul_le_mul_of_nonneg_left hx hθ0
    linarith

private lemma osc_lower_combo_ge {m wBar wMin x θ : ℝ}
    (hw : m ≤ wBar) (hx : wMin ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ oscLowerRatio m wBar wMin) :
    m ≤ (1 - θ) * wBar + θ * x := by
  have hθ_le_one : θ ≤ 1 := hθ1.trans (oscLowerRatio_mem_Icc m wBar wMin).2
  by_cases hcase : m ≤ wMin
  · have hxm : m ≤ x := hcase.trans hx; nlinarith
  · push Not at hcase
    have hlt : wMin < wBar := hcase.trans_le hw
    have hden : 0 < wBar - wMin := sub_pos.mpr hlt
    have hnum : 0 ≤ wBar - m := sub_nonneg.mpr hw
    have hneg : (m - wBar) / (wMin - wBar) = (wBar - m) / (wBar - wMin) := by
      rw [show m - wBar = -(wBar - m) by ring, show wMin - wBar = -(wBar - wMin) by ring,
        neg_div_neg_eq]
    have hrat_le_one : (10 / 11 : ℝ) * ((m - wBar) / (wMin - wBar)) ≤ 1 := by
      rw [hneg]
      have hq : (wBar - m) / (wBar - wMin) ≤ 1 := (div_le_one hden).mpr (by linarith)
      nlinarith
    have hrat_nn : 0 ≤ (10 / 11 : ℝ) * ((m - wBar) / (wMin - wBar)) := by
      rw [hneg]; exact mul_nonneg (by norm_num) (div_nonneg hnum hden.le)
    have hrat_eq : oscLowerRatio m wBar wMin =
        (10 / 11 : ℝ) * ((wBar - m) / (wBar - wMin)) := by
      rw [oscLowerRatio, ite_eq_right (not_le.mpr hlt),
        min_eq_right hrat_le_one, max_eq_right hrat_nn, hneg]
    rw [hrat_eq] at hθ1
    have hq_nn : 0 ≤ (wBar - m) / (wBar - wMin) := div_nonneg hnum hden.le
    have hθ_div : θ ≤ (wBar - m) / (wBar - wMin) := hθ1.trans (by nlinarith)
    have hmul : θ * (wBar - wMin) ≤ wBar - m := (le_div_iff₀ hden).mp hθ_div
    have hmono : θ * wMin ≤ θ * x := mul_le_mul_of_nonneg_left hx hθ0
    linarith

/-- Limiter IV damping parameter `θ ∈ [0, 1]` using `μ = 10 / 11` against neighborhood extrema
`(wMaxNb, wMinNb)` (`(5.32)` in `limiters.tex:570`). -/
noncomputable def oscLimiterThetaOfBounds (M_O : ℕ) [NeZero M_O] (A0 h : ℝ)
    (wMaxNb wMinNb : Fin 5 → ℝ) (Q : Fin M_O → Fin 5 → ℝ) : ℝ :=
  let wBar := oscLimiterObservables (Q 0)
  let bounds := oscLimiterBounds A0 h wBar wMaxNb wMinNb
  min 1 (min
    (Finset.univ.inf' Finset.univ_nonempty fun ℓ ↦
      oscUpperRatio (bounds.1 ℓ) (wBar ℓ) (oscCellMax M_O Q ℓ))
    (Finset.univ.inf' Finset.univ_nonempty fun ℓ ↦
      oscLowerRatio (bounds.2 ℓ) (wBar ℓ) (oscCellMin M_O Q ℓ)))

lemma oscLimiterThetaOfBounds_def (M_O : ℕ) [NeZero M_O] (A0 h : ℝ)
    (wMaxNb wMinNb : Fin 5 → ℝ) (Q : Fin M_O → Fin 5 → ℝ) :
    oscLimiterThetaOfBounds M_O A0 h wMaxNb wMinNb Q =
      let wBar := oscLimiterObservables (Q 0)
      let bounds := oscLimiterBounds A0 h wBar wMaxNb wMinNb
      min 1 (min
        (Finset.univ.inf' Finset.univ_nonempty fun ℓ ↦
          oscUpperRatio (bounds.1 ℓ) (wBar ℓ) (oscCellMax M_O Q ℓ))
        (Finset.univ.inf' Finset.univ_nonempty fun ℓ ↦
          oscLowerRatio (bounds.2 ℓ) (wBar ℓ) (oscCellMin M_O Q ℓ))) := rfl

/-- Limiter IV damping parameter `θ ∈ [0, 1]` on the 3-cell neighborhood `{Q_L, Q_C, Q_R}`
(`limiters.tex:552-572`). -/
noncomputable def oscLimiterTheta (M_O : ℕ) [NeZero M_O] (A0 h : ℝ)
    (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ) : ℝ :=
  oscLimiterThetaOfBounds M_O A0 h
    (fun ℓ ↦ max (oscCellMax M_O Q_L ℓ) (max (oscCellMax M_O Q_C ℓ) (oscCellMax M_O Q_R ℓ)))
    (fun ℓ ↦ min (oscCellMin M_O Q_L ℓ) (min (oscCellMin M_O Q_C ℓ) (oscCellMin M_O Q_R ℓ)))
    Q_C

lemma oscLimiterTheta_def (M_O : ℕ) [NeZero M_O] (A0 h : ℝ)
    (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ) :
    oscLimiterTheta M_O A0 h Q_L Q_C Q_R =
      oscLimiterThetaOfBounds M_O A0 h
        (fun ℓ ↦ max (oscCellMax M_O Q_L ℓ)
          (max (oscCellMax M_O Q_C ℓ) (oscCellMax M_O Q_R ℓ)))
        (fun ℓ ↦ min (oscCellMin M_O Q_L ℓ)
          (min (oscCellMin M_O Q_C ℓ) (oscCellMin M_O Q_R ℓ)))
        Q_C := rfl

/-- Apply Limiter IV oscillation damping to cell `Q_C` on neighborhood `(Q_L, Q_C, Q_R)`
(`(5.34)` in `limiters.tex:580`). -/
noncomputable def oscLimiterApply (M_O : ℕ) [NeZero M_O] (A0 h : ℝ)
    (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ) : Fin M_O → Fin 5 → ℝ :=
  corrScale M_O (oscLimiterTheta M_O A0 h Q_L Q_C Q_R) Q_C

lemma oscLimiterApply_def (M_O : ℕ) [NeZero M_O] (A0 h : ℝ)
    (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ) :
    oscLimiterApply M_O A0 h Q_L Q_C Q_R =
      corrScale M_O (oscLimiterTheta M_O A0 h Q_L Q_C Q_R) Q_C := rfl

/-- Limiter IV preserves the spatial cell average (`0`-th mode `Q_C 0`). -/
@[simp] theorem oscLimiterApply_cellAvg {M_O : ℕ} [NeZero M_O] (A0 h : ℝ)
    (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ) :
    oscLimiterApply M_O A0 h Q_L Q_C Q_R 0 = Q_C 0 := by
  simp [oscLimiterApply_def]

/-- `oscLimiterTheta` always lies in `[0, 1]`. -/
theorem oscLimiterTheta_mem_Icc {M_O : ℕ} [NeZero M_O] (A0 h : ℝ)
    (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ) :
    oscLimiterTheta M_O A0 h Q_L Q_C Q_R ∈ Set.Icc 0 1 := by
  rw [oscLimiterTheta_def, oscLimiterThetaOfBounds]
  refine ⟨le_min zero_le_one (le_min ?_ ?_), min_le_left _ _⟩
  · rw [Finset.le_inf'_iff]; intro ℓ _
    exact (oscUpperRatio_mem_Icc _ _ _).1
  · rw [Finset.le_inf'_iff]; intro ℓ _
    exact (oscLowerRatio_mem_Icc _ _ _).1

/-- Limiter IV density bounds: for `0 ≤ A0` and `0 ≤ h`, linear density at every
`ξ ∈ spacePosFinset M_O` stays inside `[m^0, M^0]`. -/
theorem oscLimiterApply_density_bounds {M_O : ℕ} [NeZero M_O] {A0 h : ℝ}
    (hA0 : 0 ≤ A0) (hh : 0 ≤ h) (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ) :
    let wBar := oscLimiterObservables (Q_C 0)
    let wMaxNb := fun ℓ ↦ max (oscCellMax M_O Q_L ℓ)
      (max (oscCellMax M_O Q_C ℓ) (oscCellMax M_O Q_R ℓ))
    let wMinNb := fun ℓ ↦ min (oscCellMin M_O Q_L ℓ)
      (min (oscCellMin M_O Q_C ℓ) (oscCellMin M_O Q_R ℓ))
    let bounds := oscLimiterBounds A0 h wBar wMaxNb wMinNb
    let Q' := oscLimiterApply M_O A0 h Q_L Q_C Q_R
    ∀ ξ ∈ spacePosFinset M_O,
      bounds.2 0 ≤ densityOfCons (corrEval M_O Q' ξ) ∧
      densityOfCons (corrEval M_O Q' ξ) ≤ bounds.1 0 := by
  intro wBar wMaxNb wMinNb bounds Q' ξ hξ
  set θ := oscLimiterTheta M_O A0 h Q_L Q_C Q_R
  have hθ := oscLimiterTheta_mem_Icc A0 h Q_L Q_C Q_R
  have hoff : 0 ≤ A0 * h ^ (3 / 2 : ℝ) := mul_nonneg hA0 (Real.rpow_nonneg hh _)
  have hw_upper : wBar 0 ≤ bounds.1 0 :=
    (by linarith : wBar 0 ≤ wBar 0 + A0 * h ^ (3 / 2 : ℝ)).trans (le_max_left _ _)
  have hw_lower : bounds.2 0 ≤ wBar 0 :=
    (min_le_left _ _).trans (by linarith)
  have hmax : densityOfCons (corrEval M_O Q_C ξ) ≤ oscCellMax M_O Q_C 0 :=
    Finset.le_sup' (f := fun x ↦ oscLimiterObservables (corrEval M_O Q_C x) 0) hξ
  have hmin : oscCellMin M_O Q_C 0 ≤ densityOfCons (corrEval M_O Q_C ξ) :=
    Finset.inf'_le (fun x ↦ oscLimiterObservables (corrEval M_O Q_C x) 0) hξ
  have hθ_up : θ ≤ oscUpperRatio (bounds.1 0) (wBar 0) (oscCellMax M_O Q_C 0) := by
    dsimp only [θ, oscLimiterTheta, oscLimiterThetaOfBounds]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (mem_univ 0)))
  have hθ_lo : θ ≤ oscLowerRatio (bounds.2 0) (wBar 0) (oscCellMin M_O Q_C 0) := by
    dsimp only [θ, oscLimiterTheta, oscLimiterThetaOfBounds]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (mem_univ 0)))
  have hev : densityOfCons (corrEval M_O Q' ξ) =
      (1 - θ) * wBar 0 + θ * densityOfCons (corrEval M_O Q_C ξ) := by
    change densityOfCons (corrEval M_O (corrScale M_O θ Q_C) ξ) = _
    rw [corrScale_eval]
    simp [wBar, densityOfCons_apply, oscLimiterObservables_apply]
  rw [hev]
  exact ⟨osc_lower_combo_ge hw_lower hmin hθ.1 hθ_lo,
    osc_upper_combo_le hw_upper hmax hθ.1 hθ_up⟩

/-- Limiter IV pressure lower bound: by concavity of `pressureOfCons`, when cell average
`Q_C 0` and all `ξ ∈ spacePosFinset M_O` have positive density, the limited pressure stays at
least `min (pressureOfCons (Q_C 0)) p_min`. -/
theorem oscLimiterApply_pressure_lower {M_O : ℕ} [NeZero M_O] (A0 h : ℝ)
    (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ)
    (hρ0 : 0 < densityOfCons (Q_C 0))
    (hρ_pts : ∀ ξ ∈ spacePosFinset M_O, 0 < densityOfCons (corrEval M_O Q_C ξ)) :
    let pMin := (spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
      fun ξ ↦ pressureOfCons (corrEval M_O Q_C ξ)
    let Q' := oscLimiterApply M_O A0 h Q_L Q_C Q_R
    ∀ ξ ∈ spacePosFinset M_O,
      min (pressureOfCons (Q_C 0)) pMin ≤ pressureOfCons (corrEval M_O Q' ξ) := by
  intro pMin Q' ξ hξ
  set θ := oscLimiterTheta M_O A0 h Q_L Q_C Q_R
  obtain ⟨hθ0, hθ1⟩ := oscLimiterTheta_mem_Icc A0 h Q_L Q_C Q_R
  have hmin : pMin ≤ pressureOfCons (corrEval M_O Q_C ξ) :=
    Finset.inf'_le (fun x ↦ pressureOfCons (corrEval M_O Q_C x)) hξ
  change min (pressureOfCons (Q_C 0)) pMin ≤
    pressureOfCons (corrEval M_O (corrScale M_O θ Q_C) ξ)
  rw [corrScale_eval]
  have hρ0' : (0 : ℝ) < Q_C 0 0 := hρ0
  have hρξ' : (0 : ℝ) < corrEval M_O Q_C ξ 0 := hρ_pts ξ hξ
  have hconc := concaveOn_pressureOfCons.2 hρ0' hρξ' (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hconc
  have h1 : min (pressureOfCons (Q_C 0)) pMin ≤ pressureOfCons (Q_C 0) := min_le_left _ _
  have h2 : min (pressureOfCons (Q_C 0)) pMin ≤ pressureOfCons (corrEval M_O Q_C ξ) :=
    (min_le_right _ _).trans hmin
  nlinarith

/-- Nontrivial oscillation-damping witness for Limiter IV: on `M_O = 2`, `A0 = 1 > 0`,
`h = 1 / 100 > 0`, constant realizable neighbor cells `Q_L = Q_R`, and a strictly realizable
linear cell `Q_C` exceeding the `A0 * h^(3/2)` tolerance, `oscLimiterTheta` equals `10 / 11 < 1`
and `oscLimiterApply` strictly modifies `Q_C`. -/
theorem oscLimiter_nonvacuous :
    ∃ (M_O : ℕ) (_ : NeZero M_O) (A0 h : ℝ) (Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ),
      0 < A0 ∧ 0 < h ∧
      (∀ ξ ∈ spacePosFinset M_O, IsRealizableCons (corrEval M_O Q_C ξ)) ∧
      oscLimiterTheta M_O A0 h Q_L Q_C Q_R = 10 / 11 ∧
      oscLimiterTheta M_O A0 h Q_L Q_C Q_R < 1 ∧
      oscLimiterApply M_O A0 h Q_L Q_C Q_R ≠ Q_C := by
  let M_O : ℕ := 2
  have : NeZero M_O := ⟨by decide⟩
  let A0 : ℝ := 1
  let h : ℝ := 1 / 100
  let qBase : Fin 5 → ℝ := ![1, 0, 1, 0, 2]
  let Q_L : Fin 2 → Fin 5 → ℝ := fun ℓ ↦ if ℓ = 0 then qBase else 0
  let Q_C : Fin 2 → Fin 5 → ℝ := fun ℓ ↦ if ℓ = 0 then qBase else ![1 / 10, 0, 0, 0, 0]
  let Q_R : Fin 2 → Fin 5 → ℝ := Q_L
  have hξ_mem : ∀ ξ ∈ spacePosFinset 2, ξ ∈ Set.Icc (-1 : ℝ) 1 := fun ξ hξ ↦ by
    rw [← Finset.mem_coe, coe_spacePosFinset, spacePosPoints_def] at hξ
    rcases hξ with hpair | ⟨a, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair with rfl | rfl
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨(glNode_mem_Ioo 2 a).1.le, (glNode_mem_Ioo 2 a).2.le⟩
  have h1_mem : (1 : ℝ) ∈ spacePosFinset 2 := by
    rw [← Finset.mem_coe, coe_spacePosFinset]; exact one_mem_spacePosPoints 2
  have hm1_mem : (-1 : ℝ) ∈ spacePosFinset 2 := by
    rw [← Finset.mem_coe, coe_spacePosFinset]; exact neg_one_mem_spacePosPoints 2
  have hdg1 : ∀ ξ : ℝ, dgBasisFun 1 ξ = Real.sqrt 3 * ξ := dgBasisFun_one
  have hevC : ∀ ξ : ℝ, corrEval 2 Q_C ξ =
      ![1 + (Real.sqrt 3 / 10) * ξ, 0, 1, 0, 2] := fun ξ ↦ by
    ext m
    rw [corrEval_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, dgBasisFun_zero, hdg1]
    simp only [Q_C, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp [qBase]; ring
  have hevL : ∀ ξ : ℝ, corrEval 2 Q_L ξ = qBase := fun ξ ↦ by
    ext m
    rw [corrEval_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, dgBasisFun_zero, one_mul]
    simp only [Q_L, Fin.isValue, ↓reduceIte, one_ne_zero, Pi.zero_apply, mul_zero, add_zero]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrealC : ∀ ξ ∈ spacePosFinset 2, IsRealizableCons (corrEval 2 Q_C ξ) := fun ξ hξ ↦ by
    obtain ⟨hlo, hhi⟩ := hξ_mem ξ hξ
    rw [hevC ξ, isRealizableCons_iff]
    simp only [densityOfCons_apply, pressureOfCons_apply, kurtosisOfCons_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hρ_gt : 4 / 5 < 1 + Real.sqrt 3 / 10 * ξ := by nlinarith
    have hρ_pos : 0 < 1 + Real.sqrt 3 / 10 * ξ := by linarith
    refine ⟨hρ_pos, by norm_num, ?_⟩
    have hinv : 1 / (1 + Real.sqrt 3 / 10 * ξ) < 5 / 4 := by
      rw [div_lt_div_iff₀ hρ_pos (by norm_num)]; linarith
    have hk_eq : (1 ^ 3 - 2 * 0 * 1 * 0 + (1 + Real.sqrt 3 / 10 * ξ) * 0 ^ 2 +
          0 ^ 2 * 2 - (1 + Real.sqrt 3 / 10 * ξ) * 1 * 2) /
        (0 ^ 2 - (1 + Real.sqrt 3 / 10 * ξ) * 1) =
        2 - 1 / (1 + Real.sqrt 3 / 10 * ξ) := by
      set ρ : ℝ := 1 + Real.sqrt 3 / 10 * ξ
      rw [show (0 ^ 2 - ρ * 1 : ℝ) = -ρ by ring,
        show (1 ^ 3 - 2 * 0 * 1 * 0 + ρ * 0 ^ 2 + 0 ^ 2 * 2 - ρ * 1 * 2 : ℝ) =
          -(2 * ρ - 1) by ring, neg_div_neg_eq, div_eq_iff hρ_pos.ne']
      calc (2 * ρ - 1 : ℝ) = 2 * ρ - (1 / ρ) * ρ := by rw [div_mul_cancel₀ _ hρ_pos.ne']
        _ = (2 - 1 / ρ) * ρ := by ring
    rw [hk_eq]; linarith
  have hobsC : ∀ ξ : ℝ, oscLimiterObservables (corrEval 2 Q_C ξ) =
      ![1 + (Real.sqrt 3 / 10) * ξ, 0, 1, 0, 2] := fun ξ ↦ by
    rw [hevC ξ]
    ext ℓ
    rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp [oscLimiterObservables_apply, densityOfCons_apply, velocityOfCons_apply,
        pressureOfCons_apply, heatFluxOfCons_apply, fourthCentralOfCons_apply]
  have hobsBase : oscLimiterObservables qBase = ![1, 0, 1, 0, 2] := by
    ext ℓ
    rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp [oscLimiterObservables_apply, densityOfCons_apply, velocityOfCons_apply,
        pressureOfCons_apply, heatFluxOfCons_apply, fourthCentralOfCons_apply, qBase]
  have hQ_C0 : Q_C 0 = qBase := rfl
  have hmaxL : ∀ ℓ : Fin 5, oscCellMax 2 Q_L ℓ = (![1, 0, 1, 0, 2] : Fin 5 → ℝ) ℓ := fun ℓ ↦ by
    rw [oscCellMax_def]
    refine le_antisymm (Finset.sup'_le _ _ fun ξ _ ↦ ?_) ?_
    · rw [hevL ξ, hobsBase]
    · have hle := Finset.le_sup' (f := fun ξ ↦ oscLimiterObservables (corrEval 2 Q_L ξ) ℓ) h1_mem
      simpa only [hevL 1, hobsBase] using hle
  have hminL : ∀ ℓ : Fin 5, oscCellMin 2 Q_L ℓ = (![1, 0, 1, 0, 2] : Fin 5 → ℝ) ℓ := fun ℓ ↦ by
    rw [oscCellMin_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun ξ _ ↦ ?_)
    · have hle := Finset.inf'_le (fun ξ ↦ oscLimiterObservables (corrEval 2 Q_L ξ) ℓ) h1_mem
      simpa only [hevL 1, hobsBase] using hle
    · rw [hevL ξ, hobsBase]
  have hmaxC0 : oscCellMax 2 Q_C 0 = 1 + Real.sqrt 3 / 10 := by
    rw [oscCellMax_def]
    refine le_antisymm (Finset.sup'_le _ _ fun ξ hξ ↦ ?_) ?_
    · rw [hobsC ξ]; simp only [Matrix.cons_val_zero]
      nlinarith [(hξ_mem ξ hξ).2, hsqrt3_pos]
    · have hle := Finset.le_sup' (f := fun ξ ↦ oscLimiterObservables (corrEval 2 Q_C ξ) 0) h1_mem
      simp only [hobsC 1, Matrix.cons_val_zero] at hle
      linarith
  have hminC0 : oscCellMin 2 Q_C 0 = 1 - Real.sqrt 3 / 10 := by
    rw [oscCellMin_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun ξ hξ ↦ ?_)
    · have hle := Finset.inf'_le (fun ξ ↦ oscLimiterObservables (corrEval 2 Q_C ξ) 0) hm1_mem
      simp only [hobsC (-1), Matrix.cons_val_zero] at hle
      linarith
    · rw [hobsC ξ]; simp only [Matrix.cons_val_zero]
      nlinarith [(hξ_mem ξ hξ).1, hsqrt3_pos]
  have hconst_obs : ∀ ℓ : Fin 5, ℓ ≠ 0 →
      oscCellMax 2 Q_C ℓ = (![1, 0, 1, 0, 2] : Fin 5 → ℝ) ℓ ∧
      oscCellMin 2 Q_C ℓ = (![1, 0, 1, 0, 2] : Fin 5 → ℝ) ℓ := fun ℓ hℓ ↦ by
    have hpt : ∀ ξ : ℝ, oscLimiterObservables (corrEval 2 Q_C ξ) ℓ =
        (![1, 0, 1, 0, 2] : Fin 5 → ℝ) ℓ := fun ξ ↦ by
      rw [hobsC ξ]
      rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with rfl | rfl | rfl | rfl <;> rfl
    rw [oscCellMax_def, oscCellMin_def]
    refine ⟨le_antisymm (Finset.sup'_le _ _ fun ξ _ ↦ (hpt ξ).le) ?_,
      le_antisymm ?_ (Finset.le_inf' _ _ fun ξ _ ↦ (hpt ξ).ge)⟩
    · simpa only [hpt 1] using
        Finset.le_sup' (f := fun ξ ↦ oscLimiterObservables (corrEval 2 Q_C ξ) ℓ) h1_mem
    · simpa only [hpt 1] using
        Finset.inf'_le (fun ξ ↦ oscLimiterObservables (corrEval 2 Q_C ξ) ℓ) h1_mem
  have hoff_val : A0 * h ^ (3 / 2 : ℝ) = 1 / 1000 := by
    have hsq : (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [show A0 = 1 from rfl, one_mul, show h = 1 / 100 from rfl, hsq,
      ← Real.rpow_natCast (1 / 10 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have htol_lt : (1 / 1000 : ℝ) < Real.sqrt 3 / 10 := by
    have h1 : (1 : ℝ) / 100 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hup0 : oscUpperRatio
      ((oscLimiterBounds A0 h (oscLimiterObservables (Q_C 0))
        (fun ℓ ↦ max (oscCellMax 2 Q_L ℓ) (max (oscCellMax 2 Q_C ℓ) (oscCellMax 2 Q_R ℓ)))
        (fun ℓ ↦ min (oscCellMin 2 Q_L ℓ) (min (oscCellMin 2 Q_C ℓ) (oscCellMin 2 Q_R ℓ)))).1 0)
      (oscLimiterObservables (Q_C 0) 0) (oscCellMax 2 Q_C 0) = 10 / 11 := by
    rw [oscLimiterBounds_def]; dsimp only [Q_R]
    rw [hQ_C0, hobsBase, hmaxL 0, hmaxC0, hoff_val]
    have hM0 : max (1 + 1 / 1000 : ℝ) (max 1 (max (1 + Real.sqrt 3 / 10) 1)) =
        1 + Real.sqrt 3 / 10 := by
      simp only [max_def]; split_ifs <;> linarith
    simp only [Matrix.cons_val_zero] at hM0 ⊢
    rw [hM0, oscUpperRatio_def, ite_eq_right (by linarith)]
    have hdiv : ((1 + Real.sqrt 3 / 10) - 1) / ((1 + Real.sqrt 3 / 10) - 1) = 1 :=
      div_self (by linarith)
    rw [hdiv, mul_one, min_eq_right (by norm_num), max_eq_right (by norm_num)]
  have hlo0 : oscLowerRatio
      ((oscLimiterBounds A0 h (oscLimiterObservables (Q_C 0))
        (fun ℓ ↦ max (oscCellMax 2 Q_L ℓ) (max (oscCellMax 2 Q_C ℓ) (oscCellMax 2 Q_R ℓ)))
        (fun ℓ ↦ min (oscCellMin 2 Q_L ℓ) (min (oscCellMin 2 Q_C ℓ) (oscCellMin 2 Q_R ℓ)))).2 0)
      (oscLimiterObservables (Q_C 0) 0) (oscCellMin 2 Q_C 0) = 10 / 11 := by
    rw [oscLimiterBounds_def]; dsimp only [Q_R]
    rw [hQ_C0, hobsBase, hminL 0, hminC0, hoff_val]
    have hm0 : min (1 - 1 / 1000 : ℝ) (min 1 (min (1 - Real.sqrt 3 / 10) 1)) =
        1 - Real.sqrt 3 / 10 := by
      simp only [min_def]; split_ifs <;> linarith
    simp only [Matrix.cons_val_zero] at hm0 ⊢
    rw [hm0, oscLowerRatio_def, ite_eq_right (by linarith)]
    have hdiv : ((1 - Real.sqrt 3 / 10) - 1) / ((1 - Real.sqrt 3 / 10) - 1) = 1 :=
      div_self (by linarith)
    rw [hdiv, mul_one, min_eq_right (by norm_num), max_eq_right (by norm_num)]
  have hup_other : ∀ ℓ : Fin 5, ℓ ≠ 0 →
      oscUpperRatio
        ((oscLimiterBounds A0 h (oscLimiterObservables (Q_C 0))
          (fun ℓ' ↦ max (oscCellMax 2 Q_L ℓ')
            (max (oscCellMax 2 Q_C ℓ') (oscCellMax 2 Q_R ℓ')))
          (fun ℓ' ↦ min (oscCellMin 2 Q_L ℓ')
            (min (oscCellMin 2 Q_C ℓ') (oscCellMin 2 Q_R ℓ')))).1 ℓ)
        (oscLimiterObservables (Q_C 0) ℓ) (oscCellMax 2 Q_C ℓ) = 1 := fun ℓ hℓ ↦ by
    rw [hQ_C0, hobsBase, (hconst_obs ℓ hℓ).1, oscUpperRatio_def, ite_eq_left_iff]
    intro hlt; exact absurd le_rfl hlt
  have hlo_other : ∀ ℓ : Fin 5, ℓ ≠ 0 →
      oscLowerRatio
        ((oscLimiterBounds A0 h (oscLimiterObservables (Q_C 0))
          (fun ℓ' ↦ max (oscCellMax 2 Q_L ℓ')
            (max (oscCellMax 2 Q_C ℓ') (oscCellMax 2 Q_R ℓ')))
          (fun ℓ' ↦ min (oscCellMin 2 Q_L ℓ')
            (min (oscCellMin 2 Q_C ℓ') (oscCellMin 2 Q_R ℓ')))).2 ℓ)
        (oscLimiterObservables (Q_C 0) ℓ) (oscCellMin 2 Q_C ℓ) = 1 := fun ℓ hℓ ↦ by
    rw [hQ_C0, hobsBase, (hconst_obs ℓ hℓ).2, oscLowerRatio_def, ite_eq_left_iff]
    intro hlt; exact absurd le_rfl hlt
  have htheta : oscLimiterTheta 2 A0 h Q_L Q_C Q_R = 10 / 11 := by
    rw [oscLimiterTheta_def, oscLimiterThetaOfBounds_def]
    have hinf_up : (Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin 5 ↦
        oscUpperRatio
          ((oscLimiterBounds A0 h (oscLimiterObservables (Q_C 0))
            (fun ℓ' ↦ max (oscCellMax 2 Q_L ℓ')
              (max (oscCellMax 2 Q_C ℓ') (oscCellMax 2 Q_R ℓ')))
            (fun ℓ' ↦ min (oscCellMin 2 Q_L ℓ')
              (min (oscCellMin 2 Q_C ℓ') (oscCellMin 2 Q_R ℓ')))).1 ℓ)
          (oscLimiterObservables (Q_C 0) ℓ) (oscCellMax 2 Q_C ℓ)) = 10 / 11 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 5))).trans_eq hup0
      · by_cases hℓ : ℓ = 0
        · subst hℓ; rw [hup0]
        · rw [hup_other ℓ hℓ]; norm_num
    have hinf_lo : (Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin 5 ↦
        oscLowerRatio
          ((oscLimiterBounds A0 h (oscLimiterObservables (Q_C 0))
            (fun ℓ' ↦ max (oscCellMax 2 Q_L ℓ')
              (max (oscCellMax 2 Q_C ℓ') (oscCellMax 2 Q_R ℓ')))
            (fun ℓ' ↦ min (oscCellMin 2 Q_L ℓ')
              (min (oscCellMin 2 Q_C ℓ') (oscCellMin 2 Q_R ℓ')))).2 ℓ)
          (oscLimiterObservables (Q_C 0) ℓ) (oscCellMin 2 Q_C ℓ)) = 10 / 11 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 5))).trans_eq hlo0
      · by_cases hℓ : ℓ = 0
        · subst hℓ; rw [hlo0]
        · rw [hlo_other ℓ hℓ]; norm_num
    dsimp only
    rw [hinf_up, hinf_lo, min_self, min_eq_right (by norm_num)]
  have hne : oscLimiterApply 2 A0 h Q_L Q_C Q_R ≠ Q_C := by
    intro heq
    have h10 := congrFun (congrFun heq 1) 0
    simp only [oscLimiterApply_def, htheta, corrScale_apply, Fin.val_one, one_ne_zero, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, Q_C, Matrix.cons_val_zero] at h10
    norm_num at h10
  exact ⟨2, inferInstance, A0, h, Q_L, Q_C, Q_R, by norm_num, by norm_num, hrealC,
    htheta, by rw [htheta]; norm_num, hne⟩

end LimiterIV

end Papers.arxiv_2111_03709
