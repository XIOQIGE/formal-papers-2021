module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01992.CouplingSeries
public import Papers.arxiv_2108_01992.SpatialSearchComplexity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Analytic Coupling Replacements, General-$\rho$ Speedup, and Intended-Domain Benchmarks

Completes Section 3 (line 294), Section 3.2 (lines 397–421), and Section 4 (line 425) of Hajime
Tanaka, Mohamed Sabri, and Renato Portugal, *Spatial Search on Johnson Graphs by Continuous-Time
Quantum Walk* (`arXiv:2108.01992v1`), under standard Lean axioms:
1. **Analytic series & truncated-polynomial coupling replacements**: spatial search with any
   real-analytic $\tilde{\eta}$ agreeing with $\eta^\circ$ up to degree $k$ (including the
   degree-$\le k$ polynomial `etaCircTruncPoly`), or any real-analytic $\tilde{\gamma}$ agreeing
   with $\gamma^\circ$ up to degree $k + 2$ (including `gammaCircTruncPoly`, the $k = 1$
   complete-graph Grover coupling $1 / |V|$, and Wong's $k = 3$ quartic coupling `wongGamma`).
2. **General-$\rho$ quadratic speedup & optimality of $\rho = 0$**: for every $\rho \in \mathbb{R}$,
   evolving under $\eta^\circ_\rho(\epsilon)$ for time $t_{\mathrm{run},\rho}(\epsilon) =
   \Theta(1 / \epsilon^k)$ yields asymptotic success probability $4 / (\rho^2 + 4) \in (0, 1]$,
   attaining $1$ if and only if $\rho = 0$.
3. **Intended-domain non-vacuity on $J(\mathrm{Fin}\,6, 3)$**: joint verification of vertex count
   $20$, diameter $3$, invariant-subspace dimension $4$, and exact rational couplings
   $\gamma^\circ_3(1 / \sqrt{6}) = 43 / 400$ and $\gamma_{\mathrm{Wong}}(1 / \sqrt{6}) = 19 / 216$.

## Main declarations

- **Analytic & polynomial coupling replacements**:
  `Papers.arxiv_2108_01992.exists_card_le_forall_successProb_of_analytic_eta_agree`,
  `Papers.arxiv_2108_01992.tendsto_successProb_of_analytic_eta_agree`,
  `Papers.arxiv_2108_01992.tendsto_successProb_etaCircTruncPoly_runTimeNat`,
  `Papers.arxiv_2108_01992.tendsto_successProb_etaCircTruncPoly_groverRunTime`,
  `Papers.arxiv_2108_01992.exists_card_le_forall_successProb_of_analytic_gamma_agree`,
  `Papers.arxiv_2108_01992.tendsto_successProb_of_analytic_gamma_agree`,
  `Papers.arxiv_2108_01992.tendsto_successProb_gammaCircTruncPoly_runTimeNat`,
  `Papers.arxiv_2108_01992.tendsto_successProb_gammaCircTruncPoly_groverRunTime`,
  `Papers.arxiv_2108_01992.tendsto_successProb_completeGraph_grover`,
  `Papers.arxiv_2108_01992.tendsto_successProb_wongGamma_runTimeNat`,
  `Papers.arxiv_2108_01992.tendsto_successProb_wongGamma_groverRunTime`.
- **General-$\rho$ quadratic speedup & optimality**:
  `Papers.arxiv_2108_01992.tendsto_redSuccessProb_etaCircRho_runTimeEpsRho`,
  `Papers.arxiv_2108_01992.runTimeNatRho`,
  `Papers.arxiv_2108_01992.tendsto_runTimeNatRho_div_grover`,
  `Papers.arxiv_2108_01992.tendsto_successProb_etaCircRho`.
- **Intended-domain $J(\mathrm{Fin}\,6, 3)$ benchmark**:
  `Papers.arxiv_2108_01992.card_johnsonVertex_fin_six_three`,
  `Papers.arxiv_2108_01992.diam_johnsonGraph_fin_six_three`,
  `Papers.arxiv_2108_01992.finrank_invSubspace_fin_six_three`,
  `Papers.arxiv_2108_01992.gammaCircReal_three_inv_sqrt_six`,
  `Papers.arxiv_2108_01992.wongGamma_inv_sqrt_six`.

## Source correspondence

- `main.tex`, Section 3 (line 294):
  `Papers.arxiv_2108_01992.tendsto_redSuccessProb_etaCircRho_runTimeEpsRho`,
  `Papers.arxiv_2108_01992.tendsto_successProb_etaCircRho`,
  `Papers.arxiv_2108_01992.quadSpeedupPeakProb_eq_one_iff`.
- `main.tex`, Section 3.2 (lines 398–420) and Section 4 (line 425):
  `Papers.arxiv_2108_01992.tendsto_successProb_of_analytic_eta_agree`,
  `Papers.arxiv_2108_01992.tendsto_successProb_etaCircTruncPoly_groverRunTime`,
  `Papers.arxiv_2108_01992.tendsto_successProb_of_analytic_gamma_agree`,
  `Papers.arxiv_2108_01992.tendsto_successProb_gammaCircTruncPoly_groverRunTime`,
  `Papers.arxiv_2108_01992.tendsto_successProb_completeGraph_grover`,
  `Papers.arxiv_2108_01992.tendsto_successProb_wongGamma_groverRunTime`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Asymptotics InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2108_01992

universe u

private lemma tendsto_runTimeNat_div_self_aux (k : ℕ) :
    Tendsto (fun n : ℕ ↦ runTimeNat n k / runTimeNat n k) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
    have hpos : 0 < runTimeNat n k := by
      rw [runTimeNat_def]
      exact div_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _))
        (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)))
    exact (div_self hpos.ne').symm)

/-! ### 1. Section 3.2 Analytic Series and Truncated-Polynomial Coupling Replacements -/

/-- Any real-analytic $\tilde{\eta}$ whose Maclaurin series at $0$ agrees with $\eta^\circ$ up to
degree $k$ achieves asymptotically optimal spatial search uniformly across finite ground sets. -/
theorem exists_card_le_forall_successProb_of_analytic_eta_agree {k : ℕ} (hk : 1 ≤ k)
    {η_tilde : ℝ → ℝ} (h_ana : AnalyticAt ℝ η_tilde 0)
    (h_agree : ∀ m ≤ k, iteratedDeriv m η_tilde 0 = iteratedDeriv m (etaCircReal k) 0)
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ w : JohnsonVertex V k,
        0 < (1 / Real.sqrt (Fintype.card V)) ^ 2 / η_tilde (1 / Real.sqrt (Fintype.card V)) ∧
          |successProb V k ((1 / Real.sqrt (Fintype.card V)) ^ 2 /
            η_tilde (1 / Real.sqrt (Fintype.card V))) w (t_seq (Fintype.card V)) - 1| < δ :=
  exists_card_le_forall_successProb_of_eta hk
    ((forall_iteratedDeriv_zero_eq_iff_isBigO h_ana (analyticAt_etaCircReal hk) k).mp h_agree) ht hδ

/-- Sequence-form spatial search convergence $p_{\mathrm{succ}} \to 1$ for any real-analytic
$\tilde{\eta}$ agreeing with $\eta^\circ$ up to degree $k$. -/
theorem tendsto_successProb_of_analytic_eta_agree {k : ℕ} (hk : 1 ≤ k) {η_tilde : ℝ → ℝ}
    (h_ana : AnalyticAt ℝ η_tilde 0)
    (h_agree : ∀ m ≤ k, iteratedDeriv m η_tilde 0 = iteratedDeriv m (etaCircReal k) 0)
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {V : ℕ → Type u} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k
      ((1 / Real.sqrt (Fintype.card (V m))) ^ 2 / η_tilde (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (t_seq (Fintype.card (V m)))) atTop (𝓝 1) :=
  tendsto_successProb_of_eta hk
    ((forall_iteratedDeriv_zero_eq_iff_isBigO h_ana (analyticAt_etaCircReal hk) k).mp h_agree)
    ht hcard w

/-- Replacing $\eta^\circ$ by its degree-$\le k$ polynomial truncation `etaCircTruncPoly k`
achieves $p_{\mathrm{succ}} \to 1$ at `runTimeNat`. -/
theorem tendsto_successProb_etaCircTruncPoly_runTimeNat {k : ℕ} (hk : 1 ≤ k) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k
      ((1 / Real.sqrt (Fintype.card (V m))) ^ 2 /
        etaCircTruncPoly k (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (runTimeNat (Fintype.card (V m)) k)) atTop (𝓝 1) :=
  tendsto_successProb_of_eta hk (isBigO_etaCircTruncPoly_sub_etaCircReal hk)
    (tendsto_runTimeNat_div_self_aux k) hcard w

/-- Replacing $\eta^\circ$ by its degree-$\le k$ polynomial truncation `etaCircTruncPoly k`
achieves $p_{\mathrm{succ}} \to 1$ at `groverRunTime`. -/
theorem tendsto_successProb_etaCircTruncPoly_groverRunTime {k : ℕ} (hk : 1 ≤ k) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k
      ((1 / Real.sqrt (Fintype.card (V m))) ^ 2 /
        etaCircTruncPoly k (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (groverRunTime (V m) k)) atTop (𝓝 1) := by
  simpa only [groverRunTime_def] using
    tendsto_successProb_of_eta hk (isBigO_etaCircTruncPoly_sub_etaCircReal hk)
      (tendsto_groverRunTimeNat_div_runTimeNat k) hcard w

/-- Any real-analytic $\tilde{\gamma}$ whose Maclaurin series at $0$ agrees with $\gamma^\circ$ up
to degree $k + 2$ achieves asymptotically optimal spatial search uniformly across finite sets. -/
theorem exists_card_le_forall_successProb_of_analytic_gamma_agree {k : ℕ} (hk : 1 ≤ k)
    {γ_tilde : ℝ → ℝ} (h_ana : AnalyticAt ℝ γ_tilde 0)
    (h_agree : ∀ m ≤ k + 2, iteratedDeriv m γ_tilde 0 = iteratedDeriv m (gammaCircReal k) 0)
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ w : JohnsonVertex V k,
        0 < γ_tilde (1 / Real.sqrt (Fintype.card V)) ∧
          |successProb V k (γ_tilde (1 / Real.sqrt (Fintype.card V))) w
            (t_seq (Fintype.card V)) - 1| < δ :=
  exists_card_le_forall_successProb_of_gamma hk ((forall_iteratedDeriv_zero_eq_iff_isBigO h_ana
    (analyticAt_gammaCircReal hk) (k + 2)).mp h_agree) ht hδ

/-- Sequence-form spatial search convergence $p_{\mathrm{succ}} \to 1$ when discarding or altering
any terms of degree $> k + 2$ in a real-analytic coupling $\tilde{\gamma}$. -/
theorem tendsto_successProb_of_analytic_gamma_agree {k : ℕ} (hk : 1 ≤ k) {γ_tilde : ℝ → ℝ}
    (h_ana : AnalyticAt ℝ γ_tilde 0)
    (h_agree : ∀ m ≤ k + 2, iteratedDeriv m γ_tilde 0 = iteratedDeriv m (gammaCircReal k) 0)
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {V : ℕ → Type u} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k (γ_tilde (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (t_seq (Fintype.card (V m)))) atTop (𝓝 1) :=
  tendsto_successProb_of_gamma hk ((forall_iteratedDeriv_zero_eq_iff_isBigO h_ana
    (analyticAt_gammaCircReal hk) (k + 2)).mp h_agree) ht hcard w

/-- Discarding all terms of degree $> k + 2$ from $\gamma^\circ$ via `gammaCircTruncPoly k`
achieves $p_{\mathrm{succ}} \to 1$ at `runTimeNat`. -/
theorem tendsto_successProb_gammaCircTruncPoly_runTimeNat {k : ℕ} (hk : 1 ≤ k) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k
      (gammaCircTruncPoly k (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (runTimeNat (Fintype.card (V m)) k)) atTop (𝓝 1) :=
  tendsto_successProb_of_gamma hk (isBigO_gammaCircTruncPoly_sub_gammaCircReal hk)
    (tendsto_runTimeNat_div_self_aux k) hcard w

/-- Discarding all terms of degree $> k + 2$ from $\gamma^\circ$ via `gammaCircTruncPoly k`
achieves $p_{\mathrm{succ}} \to 1$ at `groverRunTime`. -/
theorem tendsto_successProb_gammaCircTruncPoly_groverRunTime {k : ℕ} (hk : 1 ≤ k) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k
      (gammaCircTruncPoly k (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (groverRunTime (V m) k)) atTop (𝓝 1) := by
  simpa only [groverRunTime_def] using
    tendsto_successProb_of_gamma hk (isBigO_gammaCircTruncPoly_sub_gammaCircReal hk)
      (tendsto_groverRunTimeNat_div_runTimeNat k) hcard w

/-- Continuous-time Grover search on $J(V_m, 1) \simeq_g K_{V_m}$ with coupling $1 / |V_m|$
achieves $p_{\mathrm{succ}} \to 1$ at `groverRunTime`, recovered from `gammaCircTruncPoly 1`. -/
theorem tendsto_successProb_completeGraph_grover {V : ℕ → Type u} [∀ m, Fintype (V m)]
    [∀ m, DecidableEq (V m)] (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop)
    (w : ∀ m, JohnsonVertex (V m) 1) :
    Tendsto (fun m ↦ successProb (V m) 1 (1 / (Fintype.card (V m) : ℝ)) (w m)
      (groverRunTime (V m) 1)) atTop (𝓝 1) := by
  refine (tendsto_successProb_gammaCircTruncPoly_groverRunTime le_rfl hcard w).congr' ?_
  filter_upwards [hcard.eventually (eventually_ge_atTop 1)] with m hm
  congr 2; rw [gammaCircTruncPoly_one_eq_sq, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Wong's quartic coupling `wongGamma` achieves $p_{\mathrm{succ}} \to 1$ on $J(V_m, 3)$ at
`runTimeNat`. -/
theorem tendsto_successProb_wongGamma_runTimeNat {V : ℕ → Type u} [∀ m, Fintype (V m)]
    [∀ m, DecidableEq (V m)] (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop)
    (w : ∀ m, JohnsonVertex (V m) 3) :
    Tendsto (fun m ↦ successProb (V m) 3 (wongGamma (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (runTimeNat (Fintype.card (V m)) 3)) atTop (𝓝 1) := by
  simpa only [gammaCircTruncPoly_three_eq_wongGamma] using
    tendsto_successProb_gammaCircTruncPoly_runTimeNat (by decide : 1 ≤ 3) hcard w

/-- Wong's quartic coupling `wongGamma` achieves $p_{\mathrm{succ}} \to 1$ on $J(V_m, 3)$ at
`groverRunTime`. -/
theorem tendsto_successProb_wongGamma_groverRunTime {V : ℕ → Type u} [∀ m, Fintype (V m)]
    [∀ m, DecidableEq (V m)] (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop)
    (w : ∀ m, JohnsonVertex (V m) 3) :
    Tendsto (fun m ↦ successProb (V m) 3 (wongGamma (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (groverRunTime (V m) 3)) atTop (𝓝 1) := by
  simpa only [gammaCircTruncPoly_three_eq_wongGamma] using
    tendsto_successProb_gammaCircTruncPoly_groverRunTime (by decide : 1 ≤ 3) hcard w

/-! ### 2. General-$\rho$ Quadratic Speedup and Asymptotic Optimality of $\rho = 0$ -/

private lemma exp_mulVec_of_eig_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {v : ι → ℂ} {μ : ℂ} (hAv : A *ᵥ v = μ • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp μ • v := by
  have hpow (m : ℕ) : (A ^ m) *ᵥ v = (μ ^ m) • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, ← pow_succ]
  let L₁ : Matrix ι ι ℂ →L[ℂ] (ι → ℂ) :=
    ({ toFun := fun M ↦ M *ᵥ v
       map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ v
       map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ v } :
      Matrix ι ι ℂ →ₗ[ℂ] (ι → ℂ)).toContinuousLinearMap
  let L₂ : ℂ →L[ℂ] (ι → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL L₁
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).mapL L₂
  have hterm : (fun m : ℕ ↦ L₁ ((m.factorial : ℂ)⁻¹ • A ^ m)) =
      (fun m : ℕ ↦ L₂ ((m.factorial : ℂ)⁻¹ • μ ^ m)) := funext fun m ↦ by
    simp [L₁, L₂, hpow m, smul_smul]
  rw [hterm] at h1; rw [Complex.exp_eq_exp_ℂ]; exact h1.unique h2

private lemma eventually_exp_branch_rho {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t : ℝ,
      NormedSpace.exp
          ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε (etaRealBranch k a ε)) *ᵥ
        (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) =
      Complex.exp
          (Complex.I * (lambdaRealBranch k a ε : ℂ) * (t : ℂ) / (etaRealBranch k a ε : ℂ)) •
        (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [eventually_negEtaRedHamiltonianReal_mulVec_xiRealBranch hk ha,
    (analyticAt_etaRealBranch hk ha).continuousAt.eventually_ne
      (by rw [etaRealBranch_zero]; exact hk_ne)] with
    ε heig hη t
  have hreal : (-etaRealBranch k a ε) •
      (paramRedHamiltonianReal k ε (etaRealBranch k a ε) *ᵥ xiRealBranch k a ε) =
      lambdaRealBranch k a ε • xiRealBranch k a ε := by
    rw [← Matrix.smul_mulVec, neg_smul_paramRedHamiltonianReal k ε hη, heig]
  have h1 : (-(etaRealBranch k a ε : ℂ)) •
      (paramRedHamiltonian k ε (etaRealBranch k a ε) *ᵥ (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ))) =
      (lambdaRealBranch k a ε : ℂ) • (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) := by
    ext ℓ; have hℓ := congrFun hreal ℓ; rw [paramRedHamiltonian_eq_map_ofReal]
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul] at hℓ ⊢
    exact_mod_cast hℓ
  have hηc : (etaRealBranch k a ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have h2 : paramRedHamiltonian k ε (etaRealBranch k a ε) *ᵥ
      (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) =
      (-(lambdaRealBranch k a ε / etaRealBranch k a ε) : ℂ) •
        (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)) := by
    have hinv := congrArg (fun v : Fin (k + 1) → ℂ ↦ (-(etaRealBranch k a ε : ℂ))⁻¹ • v) h1
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hηc), one_smul, smul_smul] at hinv
    rw [hinv]; congr 1; field_simp [hηc]
  refine exp_mulVec_of_eig_aux ?_
  rw [Matrix.smul_mulVec, h2, smul_smul]; congr 1; field_simp [hηc]

/-- Real-analyticity of $\eta^\circ_\rho$ at $0$ for $1 \le k$ and any $\rho \in \mathbb{R}$. -/
theorem analyticAt_etaCircRho {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) : AnalyticAt ℝ (etaCircRho k ρ) 0 :=
  (funext (etaCircRho_def k ρ)) ▸ (analyticAt_etaCircReal hk).add (by fun_prop)

private lemma tendsto_sum_aux {α ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_norm_toLp {k : ℕ} {F : ℝ → Fin (k + 1) → ℂ}
    (hF : ∀ ℓ : Fin (k + 1), ContinuousAt (fun ε ↦ F ε ℓ) 0) :
    ContinuousAt (fun ε : ℝ ↦ ‖WithLp.toLp 2 (F ε)‖) 0 := by
  have hsum : Tendsto (fun ε : ℝ ↦ ∑ ℓ : Fin (k + 1), ‖F ε ℓ‖ ^ 2) (𝓝 0)
      (𝓝 (∑ ℓ : Fin (k + 1), ‖F 0 ℓ‖ ^ 2)) :=
    tendsto_sum_aux Finset.univ fun ℓ _ ↦ ((hF ℓ).norm.pow 2).tendsto
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsum
  rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (F 0)), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt.congr fun ε ↦ by
    rw [Function.comp_apply, ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (F ε)),
      Real.sqrt_sq (norm_nonneg _)]

private lemma continuousAt_xiRealBranchC {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0)
    (ℓ : Fin (k + 1)) : ContinuousAt (fun ε : ℝ ↦ (xiRealBranch k a ε ℓ : ℂ)) 0 :=
  Complex.continuous_ofReal.continuousAt.comp (analyticAt_xiRealBranch hk ha ℓ).continuousAt

private lemma continuousAt_redMarkedState_zero {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin (k + 1)) :
    ContinuousAt (fun ε : ℝ ↦ redMarkedState k ε ℓ) 0 := by
  have hℓ : ℓ.1 ≤ k := Nat.le_of_lt_succ ℓ.2
  have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
  have hdisk := ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).tendsto' 0 0
    (by norm_num)).eventually (gt_mem_nhds (inv_pos.mpr hk'))
  refine ((analyticAt_projWeight_zero hk hℓ).continuousAt.comp_of_eq
    Complex.continuous_ofReal.continuousAt (by simp)).congr (hdisk.mono fun ε hε ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [redMarkedState_apply, ofReal_projWeightReal hk hℓ hε]

private lemma tendsto_exp_rho_sub_mulVec {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) {a : ℝ} (ha : a ≠ 0)
    (hO : (fun ε : ℝ ↦ etaRealBranch k a ε - etaCircRho k ρ ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1))) :
    Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 ((NormedSpace.exp
        ((-Complex.I * (runTimeEpsRho k ρ ε : ℂ)) • paramRedHamiltonian k ε (etaCircRho k ρ ε)) -
      NormedSpace.exp ((-Complex.I * (runTimeEpsRho k ρ ε : ℂ)) •
        paramRedHamiltonian k ε (etaRealBranch k a ε))) *ᵥ
        (fun ℓ ↦ (xiRealBranch k a ε ℓ : ℂ)))‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlt : (k : ℝ) / 2 < k := by linarith
  have hηa : Tendsto (etaRealBranch k a) (𝓝 0) (𝓝 (k : ℝ)) := by
    simpa [etaRealBranch_zero] using (analyticAt_etaRealBranch hk ha).continuousAt.tendsto
  have hηρ : Tendsto (etaCircRho k ρ) (𝓝 0) (𝓝 (k : ℝ)) := by
    have h0 : etaCircRho k ρ 0 = (k : ℝ) := by
      rw [etaCircRho_def, etaCircReal_zero hk, zero_pow (by omega : k ≠ 0), mul_zero, add_zero]
    simpa [h0] using (analyticAt_etaCircRho hk ρ).continuousAt.tendsto
  have hxi_cont := continuousAt_norm_toLp (continuousAt_xiRealBranchC hk ha)
  have hxi_bdd : ∀ᶠ ε : ℝ in 𝓝 0,
      ‖WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦ (xiRealBranch k a ε ℓ : ℂ))‖ ≤
        ‖WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦ (xiRealBranch k a 0 ℓ : ℂ))‖ + 1 :=
    (hxi_cont.tendsto.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hprod : Tendsto (fun ε : ℝ ↦
      |runTimeEpsRho k ρ ε * (etaCircRho k ρ ε - etaRealBranch k a ε)|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((isBigO_runTimeEpsRho k ρ).mul
      ((hO.neg_left).mono nhdsWithin_le_nhds)).trans_tendsto
        ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0)).congr'
          (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
            dsimp only [id]; rw [pow_succ]; field_simp [(pow_pos hε k).ne']))
    simpa only [abs_zero] using (h1.congr fun _ ↦ by ring).abs
  let C : ℝ := ((k : ℝ) + 1) * propagatorLipConst k *
    (‖WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦ (xiRealBranch k a 0 ℓ : ℂ))‖ + 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hprod.const_mul C)
  filter_upwards [((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds,
    (hηρ.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds,
    (hηa.eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds,
    hxi_bdd.filter_mono nhdsWithin_le_nhds] with ε hε1 hρ_ge ha_ge hxi_le
  refine (norm_toLp_exp_paramRedHamiltonian_sub_mulVec_le hk hε1.le hρ_ge.le ha_ge.le
    (runTimeEpsRho k ρ ε) _).trans ?_
  have hR := (propagatorLipConst_pos k).le
  calc ((k : ℝ) + 1) * propagatorLipConst k *
        |runTimeEpsRho k ρ ε * (etaCircRho k ρ ε - etaRealBranch k a ε)| *
        ‖WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦ (xiRealBranch k a ε ℓ : ℂ))‖
      ≤ ((k : ℝ) + 1) * propagatorLipConst k *
        |runTimeEpsRho k ρ ε * (etaCircRho k ρ ε - etaRealBranch k a ε)| *
        (‖WithLp.toLp 2 (fun ℓ : Fin (k + 1) ↦ (xiRealBranch k a 0 ℓ : ℂ))‖ + 1) :=
        mul_le_mul_of_nonneg_left hxi_le (by positivity)
    _ = C * |runTimeEpsRho k ρ ε * (etaCircRho k ρ ε - etaRealBranch k a ε)| := by
        dsimp only [C]; ring

private lemma tendsto_toLp_single_zero_sub_xi_rho {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (Pi.single (0 : Fin (k + 1)) (1 : ℂ) -
      (((Real.sqrt (ρ ^ 2 + 4) : ℂ)⁻¹ • (fun ℓ ↦ (xiRealBranch k (quadBranchPlus ρ) ε ℓ : ℂ))) -
       ((Real.sqrt (ρ ^ 2 + 4) : ℂ)⁻¹ • (fun ℓ ↦ (xiRealBranch k (quadBranchMinus ρ) ε ℓ : ℂ)))))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let aP := quadBranchPlus ρ
  let aM := quadBranchMinus ρ
  let Δa := Real.sqrt (ρ ^ 2 + 4)
  have hΔa_pos : 0 < Δa := Real.sqrt_pos.mpr (by positivity)
  have hΔa_eq : aP - aM = Δa := by
    dsimp only [aP, aM, Δa]; rw [quadBranchPlus_def, quadBranchMinus_def]; ring
  let ξP (ε : ℝ) : Fin (k + 1) → ℂ := fun ℓ ↦ (xiRealBranch k aP ε ℓ : ℂ)
  let ξM (ε : ℝ) : Fin (k + 1) → ℂ := fun ℓ ↦ (xiRealBranch k aM ε ℓ : ℂ)
  let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
  let F (ε : ℝ) : Fin (k + 1) → ℂ := e₀ - ((Δa : ℂ)⁻¹ • ξP ε - (Δa : ℂ)⁻¹ • ξM ε)
  have hF_cont : ContinuousAt (fun ε : ℝ ↦ ‖WithLp.toLp 2 (F ε)‖) 0 :=
    continuousAt_norm_toLp fun ℓ ↦ continuousAt_const.sub
      (((continuousAt_xiRealBranchC hk (quadBranchPlus_ne_zero ρ) ℓ).const_mul _).sub
        ((continuousAt_xiRealBranchC hk (quadBranchMinus_ne_zero ρ) ℓ).const_mul _))
  have hF0 : WithLp.toLp 2 (F 0) = 0 := by
    ext ℓ; dsimp only [F, e₀, ξP, ξM]
    simp only [WithLp.ofLp_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      xiRealBranch_zero, ofReal_perturbBaseVecReal, perturbBaseVec_apply]
    by_cases h0 : ℓ = 0
    · subst h0; simp only [Fin.val_zero, ↓reduceIte, Pi.single_eq_same]
      have hne : (aP : ℂ) - (aM : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, hΔa_eq]; exact Complex.ofReal_ne_zero.mpr hΔa_pos.ne'
      rw [← hΔa_eq]; push_cast; field_simp [hne]; ring
    · simp only [Pi.single_eq_of_ne h0, show (ℓ : ℕ) ≠ 0 from fun h ↦ h0 (Fin.ext h), ↓reduceIte]
      split_ifs <;> ring
  have hlim : Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (F ε)‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖WithLp.toLp 2 (F 0)‖) := hF_cont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [hF0, norm_zero] at hlim

/-- For every $1 \le k$ and $\rho \in \mathbb{R}$, evolving under $\eta^\circ_\rho(\epsilon)$ for
time $t_{\mathrm{run},\rho}(\epsilon) = \Theta(1 / \epsilon^k)$ yields asymptotic success
probability $4 / (\rho^2 + 4) \le 1$ as $\epsilon \to 0^+$, maximized uniquely at $\rho = 0$. -/
theorem tendsto_redSuccessProb_etaCircRho_runTimeEpsRho {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) :
    Tendsto (fun ε : ℝ ↦ redSuccessProb k (etaCircRho k ρ ε) ε (runTimeEpsRho k ρ ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (quadSpeedupPeakProb ρ)) := by
  let aP := quadBranchPlus ρ
  let aM := quadBranchMinus ρ
  let Δa := Real.sqrt (ρ ^ 2 + 4)
  let ξP (ε : ℝ) : Fin (k + 1) → ℂ := fun ℓ ↦ (xiRealBranch k aP ε ℓ : ℂ)
  let ξM (ε : ℝ) : Fin (k + 1) → ℂ := fun ℓ ↦ (xiRealBranch k aM ε ℓ : ℂ)
  have hξM_norm : ContinuousAt (fun ε ↦ ‖WithLp.toLp 2 (ξM ε)‖) 0 :=
    continuousAt_norm_toLp (continuousAt_xiRealBranchC hk (quadBranchMinus_ne_zero ρ))
  let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
  have he₀_lim := tendsto_toLp_single_zero_sub_xi_rho hk ρ
  let Uρ (ε : ℝ) := NormedSpace.exp
    ((-Complex.I * (runTimeEpsRho k ρ ε : ℂ)) • paramRedHamiltonian k ε (etaCircRho k ρ ε))
  let UP (ε : ℝ) := NormedSpace.exp
    ((-Complex.I * (runTimeEpsRho k ρ ε : ℂ)) • paramRedHamiltonian k ε (etaRealBranch k aP ε))
  let UM (ε : ℝ) := NormedSpace.exp
    ((-Complex.I * (runTimeEpsRho k ρ ε : ℂ)) • paramRedHamiltonian k ε (etaRealBranch k aM ε))
  let φP (ε : ℝ) := Complex.exp (Complex.I * (lambdaRealBranch k aP ε : ℂ) *
    (runTimeEpsRho k ρ ε : ℂ) / (etaRealBranch k aP ε : ℂ))
  let φM (ε : ℝ) := Complex.exp (Complex.I * (lambdaRealBranch k aM ε : ℂ) *
    (runTimeEpsRho k ρ ε : ℂ) / (etaRealBranch k aM ε : ℂ))
  have hφP_norm (ε : ℝ) : ‖φP ε‖ = 1 := by
    dsimp only [φP]
    rw [show Complex.I * (lambdaRealBranch k aP ε : ℂ) * (runTimeEpsRho k ρ ε : ℂ) /
      (etaRealBranch k aP ε : ℂ) =
      ((lambdaRealBranch k aP ε * runTimeEpsRho k ρ ε / etaRealBranch k aP ε : ℝ) : ℂ) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hstep1 : Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (Uρ ε *ᵥ e₀ -
      ((Δa : ℂ)⁻¹ • (UP ε *ᵥ ξP ε) - (Δa : ℂ)⁻¹ • (UM ε *ᵥ ξM ε)))‖) (𝓝[>] 0) (𝓝 0) := by
    have hu1 : Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (Uρ ε *ᵥ
        (e₀ - ((Δa : ℂ)⁻¹ • ξP ε - (Δa : ℂ)⁻¹ • ξM ε)))‖) (𝓝[>] 0) (𝓝 0) :=
      he₀_lim.congr fun ε ↦ (norm_toLp_exp_neg_I_smul_mulVec
        (isHermitian_paramRedHamiltonian k ε (etaCircRho k ρ ε)) _ _).symm
    have huP := (tendsto_exp_rho_sub_mulVec hk ρ (quadBranchPlus_ne_zero ρ)
      (isBigO_etaRealBranch_quadBranchPlus_sub_etaCircRho hk ρ)).const_mul ‖(Δa : ℂ)⁻¹‖
    have huM := (tendsto_exp_rho_sub_mulVec hk ρ (quadBranchMinus_ne_zero ρ)
      (isBigO_etaRealBranch_quadBranchMinus_sub_etaCircRho hk ρ)).const_mul ‖(Δa : ℂ)⁻¹‖
    have hsum := (hu1.add huP).add huM
    rw [mul_zero, add_zero, add_zero] at hsum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) hsum
    let v1 : EuclideanSpace ℂ (Fin (k + 1)) :=
      WithLp.toLp 2 (Uρ ε *ᵥ (e₀ - ((Δa : ℂ)⁻¹ • ξP ε - (Δa : ℂ)⁻¹ • ξM ε)))
    let vP : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 ((Uρ ε - UP ε) *ᵥ ξP ε)
    let vM : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 ((Uρ ε - UM ε) *ᵥ ξM ε)
    have hdecomp : WithLp.toLp 2 (Uρ ε *ᵥ e₀ -
        ((Δa : ℂ)⁻¹ • (UP ε *ᵥ ξP ε) - (Δa : ℂ)⁻¹ • (UM ε *ᵥ ξM ε))) =
        v1 + (Δa : ℂ)⁻¹ • vP - (Δa : ℂ)⁻¹ • vM := by
      ext ℓ; dsimp only [v1, vP, vM]
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, WithLp.ofLp_add,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    rw [hdecomp]
    calc ‖v1 + (Δa : ℂ)⁻¹ • vP - (Δa : ℂ)⁻¹ • vM‖
        ≤ ‖v1 + (Δa : ℂ)⁻¹ • vP‖ + ‖(Δa : ℂ)⁻¹ • vM‖ := norm_sub_le _ _
      _ ≤ (‖v1‖ + ‖(Δa : ℂ)⁻¹ • vP‖) + ‖(Δa : ℂ)⁻¹ • vM‖ :=
          add_le_add (norm_add_le v1 ((Δa : ℂ)⁻¹ • vP)) le_rfl
      _ = ‖v1‖ + ‖(Δa : ℂ)⁻¹‖ * ‖vP‖ + ‖(Δa : ℂ)⁻¹‖ * ‖vM‖ := by rw [norm_smul, norm_smul]
  have hphase : Tendsto (fun ε : ℝ ↦ ‖φM ε + φP ε‖) (𝓝[>] 0) (𝓝 0) := by
    let Δθ (ε : ℝ) := (lambdaRealBranch k aP ε / etaRealBranch k aP ε -
      lambdaRealBranch k aM ε / etaRealBranch k aM ε) * runTimeEpsRho k ρ ε
    have hexp : Tendsto (fun ε ↦ Complex.exp (-Complex.I * (Δθ ε : ℂ)) + 1) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Complex.continuous_exp.tendsto _ |>.comp
        ((Complex.continuous_ofReal.tendsto Real.pi |>.comp
          (tendsto_phaseDiffRho_runTimeEpsRho hk ρ)).const_mul (-Complex.I))).add
        (tendsto_const_nhds (x := (1 : ℂ)))
      rwa [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, show (-1 : ℂ)⁻¹ + 1 = 0 by norm_num] at hc
    have hexp_n := hexp.norm
    rw [norm_zero] at hexp_n
    refine hexp_n.congr fun ε ↦ ?_
    have heq : φM ε = φP ε * Complex.exp (-Complex.I * (Δθ ε : ℂ)) := by
      dsimp only [φP, φM, Δθ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [heq, show φP ε * Complex.exp (-Complex.I * (Δθ ε : ℂ)) + φP ε =
      φP ε * (Complex.exp (-Complex.I * (Δθ ε : ℂ)) + 1) by ring, norm_mul, hφP_norm, one_mul]
  let u (ε : ℝ) : EuclideanSpace ℂ (Fin (k + 1)) :=
    (Δa : ℂ)⁻¹ • WithLp.toLp 2 (ξP ε) + (Δa : ℂ)⁻¹ • WithLp.toLp 2 (ξM ε)
  let ψ (ε : ℝ) : EuclideanSpace ℂ (Fin (k + 1)) :=
    WithLp.toLp 2 (redSearchState k (etaCircRho k ρ ε) ε (runTimeEpsRho k ρ ε))
  have hψ_align : Tendsto (fun ε : ℝ ↦ ‖ψ ε - φP ε • u ε‖) (𝓝[>] 0) (𝓝 0) := by
    have hrem := (hphase.const_mul ‖(Δa : ℂ)⁻¹‖).mul
      (hξM_norm.tendsto.mono_left nhdsWithin_le_nhds)
    rw [mul_zero, zero_mul] at hrem
    have hsum2 := hstep1.add hrem
    rw [add_zero] at hsum2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum2
    filter_upwards [(eventually_exp_branch_rho hk (quadBranchPlus_ne_zero ρ)).filter_mono
        nhdsWithin_le_nhds,
      (eventually_exp_branch_rho hk (quadBranchMinus_ne_zero ρ)).filter_mono
        nhdsWithin_le_nhds] with ε hP hM
    have hp' : UP ε *ᵥ ξP ε = φP ε • ξP ε := hP (runTimeEpsRho k ρ ε)
    have hm' : UM ε *ᵥ ξM ε = φM ε • ξM ε := hM (runTimeEpsRho k ρ ε)
    have hid : ψ ε - φP ε • u ε =
        WithLp.toLp 2 (Uρ ε *ᵥ e₀ -
          ((Δa : ℂ)⁻¹ • (UP ε *ᵥ ξP ε) - (Δa : ℂ)⁻¹ • (UM ε *ᵥ ξM ε))) -
        ((Δa : ℂ)⁻¹ * (φM ε + φP ε)) • WithLp.toLp 2 (ξM ε) := by
      ext ℓ
      have hpℓ := congrFun hp' ℓ
      have hmℓ := congrFun hm' ℓ
      simp only [Pi.smul_apply, smul_eq_mul] at hpℓ hmℓ
      change redSearchState k (etaCircRho k ρ ε) ε (runTimeEpsRho k ρ ε) ℓ -
        φP ε * ((Δa : ℂ)⁻¹ * ξP ε ℓ + (Δa : ℂ)⁻¹ * ξM ε ℓ) =
        (Uρ ε *ᵥ e₀) ℓ - ((Δa : ℂ)⁻¹ * (UP ε *ᵥ ξP ε) ℓ - (Δa : ℂ)⁻¹ * (UM ε *ᵥ ξM ε) ℓ) -
          ((Δa : ℂ)⁻¹ * (φM ε + φP ε)) * ξM ε ℓ
      rw [redSearchState_def]
      change (Uρ ε *ᵥ e₀) ℓ - _ = _
      rw [hpℓ, hmℓ]; ring
    rw [hid]; exact (norm_sub_le _ _).trans (by rw [norm_smul, norm_mul, mul_assoc])
  let wVec (ε : ℝ) : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 (redMarkedState k ε)
  have hw_norm : Tendsto (fun ε : ℝ ↦ ‖wVec ε‖) (𝓝[>] 0) (𝓝 ‖wVec 0‖) :=
    (continuousAt_norm_toLp (continuousAt_redMarkedState_zero hk)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hinner_u : Tendsto (fun ε : ℝ ↦ ⟪wVec ε, u ε⟫_ℂ) (𝓝[>] 0) (𝓝 (((2 / Δa : ℝ) : ℂ))) := by
    have hsum : Tendsto (fun ε : ℝ ↦ ∑ ℓ : Fin (k + 1),
        starRingEnd ℂ (redMarkedState k ε ℓ) *
          ((Δa : ℂ)⁻¹ * ξP ε ℓ + (Δa : ℂ)⁻¹ * ξM ε ℓ)) (𝓝 0)
        (𝓝 (∑ ℓ : Fin (k + 1), starRingEnd ℂ (redMarkedState k 0 ℓ) *
          ((Δa : ℂ)⁻¹ * ξP 0 ℓ + (Δa : ℂ)⁻¹ * ξM 0 ℓ))) :=
      tendsto_sum_aux Finset.univ fun ℓ _ ↦
        ((Complex.continuous_conj.continuousAt.comp (continuousAt_redMarkedState_zero hk ℓ)).mul
          (((continuousAt_xiRealBranchC hk (quadBranchPlus_ne_zero ρ) ℓ).const_mul _).add
            ((continuousAt_xiRealBranchC hk (quadBranchMinus_ne_zero ρ) ℓ).const_mul _))).tendsto
    have hval : (∑ ℓ : Fin (k + 1), starRingEnd ℂ (redMarkedState k 0 ℓ) *
        ((Δa : ℂ)⁻¹ * ξP 0 ℓ + (Δa : ℂ)⁻¹ * ξM 0 ℓ)) = ((2 / Δa : ℝ) : ℂ) := by
      have hk0 : k ≠ 0 := by omega
      rw [redMarkedState_zero, Finset.sum_eq_single (Fin.last k)]
      · dsimp only [ξP, ξM]
        simp only [Pi.single_eq_same, map_one, one_mul, xiRealBranch_zero,
          ofReal_perturbBaseVecReal, perturbBaseVec_apply, Fin.val_last, hk0, ↓reduceIte]
        push_cast; ring
      · intro ℓ _ hne; simp [Pi.single_eq_of_ne hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hval] at hsum
    exact (hsum.mono_left nhdsWithin_le_nhds).congr fun ε ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        dsimp only [wVec, u]; simp [RCLike.inner_apply, mul_comm]
  have hdiff : Tendsto (fun ε : ℝ ↦ ⟪wVec ε, (φP ε)⁻¹ • ψ ε⟫_ℂ - ⟪wVec ε, u ε⟫_ℂ)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul0 := hw_norm.mul hψ_align
    rw [mul_zero] at hmul0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) hmul0
    rw [← inner_sub_right, show (φP ε)⁻¹ • ψ ε - u ε = (φP ε)⁻¹ • (ψ ε - φP ε • u ε) by
      rw [smul_sub, inv_smul_smul₀ (Complex.exp_ne_zero _)]]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_smul, norm_inv, hφP_norm, inv_one,
      one_mul])
  have hin : Tendsto (fun ε : ℝ ↦ ⟪wVec ε, (φP ε)⁻¹ • ψ ε⟫_ℂ) (𝓝[>] 0)
      (𝓝 (((2 / Δa : ℝ) : ℂ))) := by
    have h := hdiff.add hinner_u; rw [zero_add] at h
    exact h.congr fun _ ↦ sub_add_cancel _ _
  have hsq : ‖((2 / Δa : ℝ) : ℂ)‖ ^ 2 = quadSpeedupPeakProb ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, quadSpeedupPeakProb_def]
    dsimp only [Δa]; rw [Real.sq_sqrt (by positivity)]; norm_num
  have hin_sq := hin.norm.pow 2
  rw [hsq] at hin_sq
  refine hin_sq.congr fun ε ↦ ?_
  rw [inner_smul_right, norm_mul, norm_inv, hφP_norm, inv_one, one_mul, redSuccessProb_def]

/-- Discrete running time $t_{\mathrm{run},\rho}(n, k) =
\frac{\pi n^{k/2}}{\sqrt{k! (\rho^2 + 4)}}$ for general $\rho \in \mathbb{R}$. -/
def runTimeNatRho (n k : ℕ) (ρ : ℝ) : ℝ :=
  Real.pi * (n : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial * (ρ ^ 2 + 4))
theorem runTimeNatRho_def (n k : ℕ) (ρ : ℝ) :
    runTimeNatRho n k ρ =
      Real.pi * (n : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial * (ρ ^ 2 + 4)) := by rfl

/-- Exact bridge `runTimeNatRho n k ρ = runTimeEpsRho k ρ (1 / Real.sqrt n)` for $0 < n$. -/
theorem runTimeNatRho_eq_runTimeEpsRho {n : ℕ} (hn : 0 < n) (k : ℕ) (ρ : ℝ) :
    runTimeNatRho n k ρ = runTimeEpsRho k ρ (1 / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (Real.sqrt n) ^ k = (n : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n ^ ((1 : ℝ) / 2)),
      ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
  have hc_ne : Real.sqrt (k.factorial * (ρ ^ 2 + 4)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (by positivity))).ne'
  have hpow_ne : (n : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [runTimeNatRho_def, runTimeEpsRho_def, div_pow, one_pow, hpow]; field_simp [hc_ne, hpow_ne]

/-- Quadratic-speedup scaling $t_{\mathrm{run},\rho}(n, k) / \frac{\pi \sqrt{\binom{n}{k}}}{2} \to
\frac{2}{\sqrt{\rho^2 + 4}}$ as $n \to \infty$. -/
theorem tendsto_runTimeNatRho_div_grover (k : ℕ) (ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ runTimeNatRho n k ρ / groverRunTimeNat n k) atTop
      (𝓝 (2 / Real.sqrt (ρ ^ 2 + 4))) := by
  have h1 := (tendsto_runTimeNat_div_grover k).const_mul (2 / Real.sqrt (ρ ^ 2 + 4))
  rw [mul_one] at h1
  refine h1.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only
  rw [runTimeNatRho_def, runTimeNat_def, groverRunTimeNat_def,
    Real.sqrt_mul (Nat.cast_nonneg k.factorial)]
  have hk_ne : Real.sqrt k.factorial ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)).ne'
  have hρ_ne : Real.sqrt (ρ ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ring_nf

/-- Full-graph spatial search under general $\rho \in \mathbb{R}$: evolving $J(V_m, k)$ ($1 \le k$)
for time `runTimeNatRho |V_m| k ρ` achieves asymptotic success probability
`quadSpeedupPeakProb ρ = 4 / (ρ ^ 2 + 4) ≤ 1`, which equals $1$ if and only if $\rho = 0$. -/
theorem tendsto_successProb_etaCircRho {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k
      ((1 / Real.sqrt (Fintype.card (V m))) ^ 2 /
        etaCircRho k ρ (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (runTimeNatRho (Fintype.card (V m)) k ρ)) atTop (𝓝 (quadSpeedupPeakProb ρ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hηρ_cont : ContinuousAt (etaCircRho k ρ) 0 := (analyticAt_etaCircRho hk ρ).continuousAt
  have hηρ0 : etaCircRho k ρ 0 = (k : ℝ) := by
    rw [etaCircRho_def, etaCircReal_zero hk, zero_pow (by omega : k ≠ 0), mul_zero, add_zero]
  have hηρ_ne : ∀ᶠ n : ℕ in atTop, etaCircRho k ρ (1 / Real.sqrt n) ≠ 0 :=
    (tendsto_nhdsWithin_iff.mp tendsto_one_div_sqrt_nhdsWithin_oi).1.eventually
      (hηρ_cont.eventually_ne (hηρ0 ▸ hk_pos.ne'))
  have hseq := ((tendsto_redSuccessProb_etaCircRho_runTimeEpsRho hk ρ).comp
    tendsto_one_div_sqrt_nhdsWithin_oi).comp hcard
  refine hseq.congr' ?_
  filter_upwards [hcard.eventually (eventually_ge_atTop (2 * k)), hcard.eventually hηρ_ne] with
    m h2k hne
  dsimp only [Function.comp_apply]
  have hn_pos : 0 < Fintype.card (V m) := by omega
  rw [successProb_div_eq_redSuccessProb hk h2k hne (w m), ← runTimeNatRho_eq_runTimeEpsRho hn_pos]

/-! ### 3. Intended-Domain Non-Vacuity Benchmark on $J(\mathrm{Fin}\,6, 3)$ -/

/-- The Johnson graph $J(\mathrm{Fin}\,6, 3)$ has $\binom{6}{3} = 20$ vertices. -/
theorem card_johnsonVertex_fin_six_three : Fintype.card (JohnsonVertex (Fin 6) 3) = 20 := by
  rw [card_johnsonVertex, Fintype.card_fin]; decide

/-- The Johnson graph $J(\mathrm{Fin}\,6, 3)$ has diameter $3$. -/
theorem diam_johnsonGraph_fin_six_three : (SimpleGraph.johnsonGraph (Fin 6) 3).diam = 3 :=
  diam_johnsonGraph_of_two_mul_le (by simp)

/-- On $J(\mathrm{Fin}\,6, 3)$, the invariant subspace $\mathcal{H}_{\mathrm{inv}}$ has complex
dimension $4$. -/
theorem finrank_invSubspace_fin_six_three :
    Module.finrank ℂ (invSubspace (finJohnsonVertex (by decide : 3 ≤ 6))) = 4 :=
  finrank_invSubspace (by simp)

/-- Exact optimal coupling $\gamma^\circ_3(1 / \sqrt{6}) = 43 / 400 > 0$ on
$J(\mathrm{Fin}\,6, 3)$. -/
theorem gammaCircReal_three_inv_sqrt_six : gammaCircReal 3 (1 / Real.sqrt 6) = 43 / 400 := by
  have hsq : (1 / Real.sqrt 6) ^ 2 = (1 / 6 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hε : (1 / Real.sqrt 6) ^ 2 < (5 : ℝ)⁻¹ := by rw [hsq]; norm_num
  rw [gammaCircReal_three hε]
  have hp4 : (1 / Real.sqrt 6) ^ 4 = ((1 / Real.sqrt 6) ^ 2) ^ 2 := by ring
  have hp6 : (1 / Real.sqrt 6) ^ 6 = ((1 / Real.sqrt 6) ^ 2) ^ 3 := by ring
  have hp8 : (1 / Real.sqrt 6) ^ 8 = ((1 / Real.sqrt 6) ^ 2) ^ 4 := by ring
  rw [hp4, hp6, hp8, hsq]; norm_num

/-- Exact Wong truncated coupling $\gamma_{\mathrm{Wong}}(1 / \sqrt{6}) = 19 / 216 > 0$ on
$J(\mathrm{Fin}\,6, 3)$. -/
theorem wongGamma_inv_sqrt_six : wongGamma (1 / Real.sqrt 6) = 19 / 216 := by
  have hsq : (1 / Real.sqrt 6) ^ 2 = (1 / 6 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hp4 : (1 / Real.sqrt 6) ^ 4 = ((1 / Real.sqrt 6) ^ 2) ^ 2 := by ring
  rw [wongGamma_def, hp4, hsq]; norm_num

end Papers.arxiv_2108_01992
