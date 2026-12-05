module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation
   in Soma", arXiv:2109.14095 (v1), https://arxiv.org/abs/2109.14095. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14095.Kernels
public import Papers.arxiv_2109_14095.Model
public import Papers.arxiv_2109_14095.TargetSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Invariant Sublevel Decay, Sublevel Bounds, and Source Discrepancy Witnesses

Formalization of the invariant-sublevel ODE comparison lemma, the target-system Lyapunov sublevel
bounds (`\eqref{ineq-l}`--`\eqref{ineq-ldot}`), and explicit formal counterexamples for
discrepancies in Cenk Demir, Shumon Koga, and Miroslav Krstic, *Neuron Growth Control by PDE
Backstepping: Axon Length Regulation by Tubulin Flux Actuation in Soma* (`arXiv:2109.14095v1`,
`final_CDC_draft.tex`).

## Main declarations

- **Invariant Sublevel Comparison**: `exp_decay_of_hasDerivWithinAt_le`,
  `exp_decay_of_sublevel_riccati`.
- **Target-System Sublevel Bounds**: `dotProduct_self_lt_of_lyapunovTotal_lt`,
  `lyapunov_sublevel_bounds`, `lyapunov_sublevel_bounds_of_target`.
- **Errata Witnesses**: `errata_tableOne_k1_lt_threshold`, `errata_tableOne_k1_not_hurwitz`,
  `phiPaperState`, `phiPaper`, `phiPaperDeriv`, `phiPaperSecondDeriv`, `hasDerivAt_phiPaper`,
  `hasDerivAt_phiPaperDeriv`, `errata_matN1Paper_ode_mismatch`,
  `errata_lemma1_d2_formula_counterexample`, `vecB_vecMul_posDef_ne_zero`,
  `errata_lemma1_d2_formula_posDef`, `errata_lemma1_d2_formula_unit_witness`,
  `lambdaMin_one_eq_one`, `errata_lemma2_M1_formula_counterexample`.

## Source correspondence

- Section 3.2 (`\eqref{phiup1}`, `\eqref{phix}`): `phiPaper`, `errata_matN1Paper_ode_mismatch`.
- Section 4.3 (`d_2` bound): `errata_lemma1_d2_formula_counterexample`,
  `errata_lemma1_d2_formula_posDef`.
- Section 4.4 (sublevel bounds and decay): `exp_decay_of_hasDerivWithinAt_le`,
  `exp_decay_of_sublevel_riccati`, `lyapunov_sublevel_bounds`,
  `errata_lemma2_M1_formula_counterexample`.
- Table I (``): `errata_tableOne_k1_lt_threshold`,
  `errata_tableOne_k1_not_hurwitz`.

## Formalization Notes

1. Table I prints `k₁ = -0.1`, violating the Routh–Hurwitz threshold `k₁ > \tilde{a}/\beta`
   (`errata_tableOne_k1_not_hurwitz`).
2. Equation `\eqref{phix}` prints `N₁` with `+\frac{1}{D}(B C^\top + a I)` (`matN1Paper`), whose
   solution fails `\eqref{phiup1}` (`errata_matN1Paper_ode_mismatch`).
3. Section 4.3 writes `d₂ ≤ g D λ_{\min}(Q) / (16 a |B^\top P|^2)` instead of
   `g λ_{\min}(Q) / (16 γ |B^\top P|^2)` (`errata_lemma1_d2_formula_counterexample`).
4. Section 4.4 prints `M₁ = (\lambda_{\min}(P) / d_2) r^2` instead of
   `M₁ = d_2 \lambda_{\min}(P) r^2` (`lyapunov_sublevel_bounds`,
   `errata_lemma2_M1_formula_counterexample`).
-/

public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Invariant Sublevel ODE Comparison -/

private lemma exp_mul_le_initial_of_hasDerivWithinAt_le {V : ℝ → ℝ} {c T : ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 T)) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, ∃ V', HasDerivWithinAt V V' (Set.Ici 0) t ∧ V' ≤ -c * V t) :
    V T ≤ V 0 * Real.exp (-c * T) := by
  let g : ℝ → ℝ := fun t ↦ V t * Real.exp (c * t)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    hV_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_ant : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont (f' := fun t ↦
      if ht : t ∈ Set.Ioo 0 T then (hderiv t ht).choose * Real.exp (c * t) +
        V t * (c * Real.exp (c * t)) else 0) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      split_ifs with hnot
      · obtain ⟨hV', _⟩ := (hderiv t ht).choose_spec
        have hV'_ioo : HasDerivWithinAt V (hderiv t ht).choose (interior (Set.Icc 0 T)) t := by
          rw [interior_Icc]; exact hV'.mono fun _ hx ↦ hx.1.le
        have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (c * τ)) (c * Real.exp (c * t))
            (interior (Set.Icc 0 T)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp.hasDerivWithinAt
        exact hV'_ioo.mul hexp
      · exact absurd ht hnot
    · intro t ht
      rw [interior_Icc] at ht
      split_ifs with hnot
      · obtain ⟨_, hle⟩ := (hderiv t ht).choose_spec
        have hmul : ((hderiv t ht).choose + c * V t) * Real.exp (c * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos (c * t)).le
        linarith
      · exact absurd ht hnot
  have hmul : V T * Real.exp (c * T) ≤ V 0 := by
    simpa [g] using hg_ant ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  calc
    V T = (V T * Real.exp (c * T)) * Real.exp (-c * T) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ V 0 * Real.exp (-c * T) := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-c * T)).le

/-- **Invariant sublevel exponential decay comparison**: if `V` is continuous and nonnegative on
`[0, ∞)` with `V 0 < M`, and whenever `t ≥ 0` and `V t < M` there is a derivative within `[0, ∞)`
satisfying `V' ≤ -c * V t` (`0 ≤ c`), then `V t < M` and `V t ≤ V 0 * exp (-c * t)` for all
`t ≥ 0`. -/
theorem exp_decay_of_hasDerivWithinAt_le {V : ℝ → ℝ} {M c : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici 0)) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hV0 : V 0 < M) (hc : 0 ≤ c)
    (hderiv : ∀ t ≥ 0, V t < M → ∃ V', HasDerivWithinAt V V' (Set.Ici 0) t ∧ V' ≤ -c * V t) :
    ∀ t ≥ 0, V t < M ∧ V t ≤ V 0 * Real.exp (-c * t) := by
  have hlt : ∀ t ≥ 0, V t < M := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_nn, ht₁_ge⟩ := hnot
    let S : Set ℝ := Set.Ici 0 ∩ V ⁻¹' Set.Ici M
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    have hS_closed : IsClosed S :=
      hV_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have htStar_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨t₁, ht₁_nn, ht₁_ge⟩ hS_bdd
    let tStar : ℝ := sInf S
    have htStar_nn : 0 ≤ tStar := htStar_mem.1
    have hbelow : ∀ s ∈ Set.Ioo 0 tStar, V s < M := by
      intro s hs
      have hs_not : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
      by_contra hge
      push Not at hge
      exact hs_not ⟨hs.1.le, hge⟩
    have hle := exp_mul_le_initial_of_hasDerivWithinAt_le (hV_cont.mono fun _ hx ↦ hx.1)
      htStar_nn fun s hs ↦ hderiv s hs.1.le (hbelow s hs)
    have hexp_le : Real.exp (-c * tStar) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [htStar_nn]
    have hVtStar_lt : V tStar < M := by
      calc
        V tStar ≤ V 0 * Real.exp (-c * tStar) := hle
        _ ≤ V 0 * 1 := mul_le_mul_of_nonneg_left hexp_le (hV_nn 0 le_rfl)
        _ = V 0 := mul_one _
        _ < M := hV0
    exact (not_le_of_gt hVtStar_lt) htStar_mem.2
  intro t ht
  exact ⟨hlt t ht, exp_mul_le_initial_of_hasDerivWithinAt_le (hV_cont.mono fun _ hx ↦ hx.1) ht
    fun s hs ↦ hderiv s hs.1.le (hlt s hs.1.le)⟩

/-- Sublevel Riccati-type exponential decay corollary (`V' ≤ -α V + β V √V` on `V < M1`)
for target-system Lyapunov decay. -/
theorem exp_decay_of_sublevel_riccati {V : ℝ → ℝ} {M1 M α β : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici 0)) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hMM1 : M ≤ M1)
    (hM_sq : 2 * β * Real.sqrt M ≤ α) (hV0 : V 0 < M)
    (hderiv : ∀ t ≥ 0, V t < M1 →
      ∃ V', HasDerivWithinAt V V' (Set.Ici 0) t ∧
        V' ≤ -α * V t + β * V t * Real.sqrt (V t)) :
    ∀ t ≥ 0, V t < M ∧ V t ≤ V 0 * Real.exp (-(α / 2) * t) := by
  refine exp_decay_of_hasDerivWithinAt_le hV_cont hV_nn hV0 (by positivity) ?_
  intro t ht hVtM
  obtain ⟨V', hV', hV'_le⟩ := hderiv t ht (lt_of_lt_of_le hVtM hMM1)
  have hβ_le : β * Real.sqrt (V t) ≤ α / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVtM.le) hβ
    linarith
  have hmul : β * Real.sqrt (V t) * V t ≤ (α / 2) * V t :=
    mul_le_mul_of_nonneg_right hβ_le (hV_nn t ht)
  exact ⟨V', hV', by linarith⟩

/-! ### 2. Target-System Lyapunov Sublevel Bounds -/

/-- Upper bound on the ODE state norm squared `X t ⬝ᵥ X t` from a sublevel bound on
`lyapunovTotal`. -/
theorem dotProduct_self_lt_of_lyapunovTotal_lt {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    {γ d1 d2 r : ℝ} (hγ : 0 ≤ γ) (hd1 : 0 ≤ d1) (hd2 : 0 < d2)
    {w wx : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ} {t : ℝ} (hl : 0 ≤ l t)
    (hV : lyapunovTotal γ d1 d2 P w wx X l t < d2 * lambdaMin hP.isHermitian * r ^ 2) :
    X t ⬝ᵥ X t < r ^ 2 := by
  have hcomb : d2 * lambdaMin hP.isHermitian * (X t ⬝ᵥ X t) <
      d2 * lambdaMin hP.isHermitian * r ^ 2 := by
    calc
      d2 * lambdaMin hP.isHermitian * (X t ⬝ᵥ X t)
          = d2 * (lambdaMin hP.isHermitian * (X t ⬝ᵥ X t)) := by ring
      _ ≤ d2 * (X t ⬝ᵥ (P *ᵥ X t)) :=
          mul_le_mul_of_nonneg_left (lambdaMin_mul_dotProduct_le hP.isHermitian (X t)) hd2.le
      _ = d2 * lyapunovV3 P X t := by rw [← lyapunovV3_apply P X t]
      _ ≤ lyapunovTotal γ d1 d2 P w wx X l t :=
          d2_mul_lyapunovV3_le_lyapunovTotal (d2 := d2) hγ hd1 w wx X P l hl
      _ < d2 * lambdaMin hP.isHermitian * r ^ 2 := hV
  exact lt_of_mul_lt_mul_left hcomb (mul_pos hd2 (lambdaMin_pos hP)).le

/-- **Target-system sublevel bounds (`\eqref{ineq-l}`--`\eqref{ineq-ldot}`)**: for physical
parameters `p`, a positive definite matrix `P`, and bounds `p.lS < lbar`, `0 < vbar`, there exists
`M1 > 0` such that `lyapunovTotal γ d1 d2 P w wx X l t < M1` (together with `0 ≤ l t` and
`l t = p.lS + X t 1`) implies `0 < l t`, `l t ≤ lbar`, and `|p.rG * X t 0| ≤ vbar`. Uses the
corrected constant `M1 = d2 * lambdaMin(P) * r^2`. -/
theorem lyapunov_sublevel_bounds {p : AxonParameters} (hp : p.IsPhysical)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) {lbar vbar γ d1 d2 : ℝ}
    (hlbar : p.lS < lbar) (hvbar : 0 < vbar) (hγ : 0 ≤ γ) (hd1 : 0 ≤ d1) (hd2 : 0 < d2) :
    ∃ M1 > 0, ∀ {w wx : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ} {t : ℝ},
      0 ≤ l t → l t = p.lS + X t 1 → lyapunovTotal γ d1 d2 P w wx X l t < M1 →
      0 < l t ∧ l t ≤ lbar ∧ |p.rG * X t 0| ≤ vbar := by
  have hrG : 0 < p.rG := hp.2.2.2.1
  let r : ℝ := min (vbar / p.rG) (min p.lS (lbar - p.lS))
  have hr_pos : 0 < r := lt_min (div_pos hvbar hrG) (lt_min hp.2.2.2.2.2.2 (sub_pos.mpr hlbar))
  refine ⟨d2 * lambdaMin hP.isHermitian * r ^ 2,
    mul_pos (mul_pos hd2 (lambdaMin_pos hP)) (sq_pos_of_pos hr_pos),
    fun {w wx X l t} hl0 hleq hV ↦ ?_⟩
  have hXdot : X t ⬝ᵥ X t < r ^ 2 :=
    dotProduct_self_lt_of_lyapunovTotal_lt hP hγ hd1 hd2 hl0 hV
  have hdot_expand : X t ⬝ᵥ X t = X t 0 ^ 2 + X t 1 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_two, sq]
  have habs : ∀ i : Fin 2, |X t i| < r := fun i ↦ by
    have hsq : X t i ^ 2 < r ^ 2 := by
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (X t 0), sq_nonneg (X t 1)]
    rw [← sq_abs] at hsq
    exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le hsq
  have hX1_lS : |X t 1| < p.lS :=
    lt_of_lt_of_le (habs 1) ((min_le_right _ _).trans (min_le_left _ _))
  have hX1_diff : |X t 1| < lbar - p.lS :=
    lt_of_lt_of_le (habs 1) ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨by linarith [(abs_lt.mp hX1_lS).1], by linarith [(abs_lt.mp hX1_diff).2], ?_⟩
  rw [abs_mul, abs_of_pos hrG]
  calc
    p.rG * |X t 0| ≤ p.rG * (vbar / p.rG) :=
        mul_le_mul_of_nonneg_left ((habs 0).le.trans (min_le_left _ _)) hrG.le
    _ = vbar := mul_div_cancel₀ _ hrG.ne'

/-- Specialization of `lyapunov_sublevel_bounds` along a classical target-system solution. -/
theorem lyapunov_sublevel_bounds_of_target {p : AxonParameters} (hp : p.IsPhysical)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) {K : Fin 2 → ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    {lbar vbar γ d1 d2 : ℝ} (hlbar : p.lS < lbar) (hvbar : 0 < vbar)
    (hγ : 0 ≤ γ) (hd1 : 0 ≤ d1) (hd2 : 0 < d2)
    (hsol : IsTargetSystemSol p K γ w wx wt wxx wxt X l) :
    ∃ M1 > 0, ∀ {t : ℝ}, 0 ≤ t → lyapunovTotal γ d1 d2 P w wx X l t < M1 →
      0 < l t ∧ l t ≤ lbar ∧ |p.rG * X t 0| ≤ vbar := by
  obtain ⟨M1, hM1_pos, hbd⟩ := lyapunov_sublevel_bounds hp hP hlbar hvbar hγ hd1 hd2
  exact ⟨M1, hM1_pos, fun {t} ht hV ↦ hbd (hsol.l_pos ht).le (hsol.l_eq ht) hV⟩

/-! ### 3. Source Discrepancy Counterexamples (`README.md#formalization-notes` Witnesses) -/

/-- Table I prints `k₁ = -0.1`, which lies strictly below the Routh–Hurwitz threshold
`\tilde{a} / \beta`. -/
theorem errata_tableOne_k1_lt_threshold :
    (![-0.1, (1e13 : ℝ)] : Fin 2 → ℝ) 0 < tableOneParams.tildeA / tableOneParams.beta := by
  rw [tableOneParams_def, AxonParameters.tildeA_def, AxonParameters.beta_def]
  norm_num

/-- **Table I gain counterexample**: the feedback gain `K = [-0.1, 10^13]` listed in Table I fails
to make `A + B K^\top` Hurwitz stable for `tableOneParams`. -/
theorem errata_tableOne_k1_not_hurwitz :
    ¬ (closedLoopMatA tableOneParams ![-0.1, (1e13 : ℝ)]).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_closedLoopMatA]
  rintro ⟨htr, _⟩
  rw [tableOneParams_def, AxonParameters.tildeA_def, AxonParameters.beta_def] at htr
  norm_num at htr

/-- Augmented state vector obtained from the literal matrix `matN1Paper` in `\eqref{phix}` on
`unitAxonParams` with `K = ![0, 1]`. -/
noncomputable def phiPaperState (s : ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  phiInit unitAxonParams ![0, 1] ᵥ* NormedSpace.exp (s • matN1Paper unitAxonParams)

/-- Definitional unfolding of `phiPaperState`. -/
theorem phiPaperState_def (s : ℝ) : phiPaperState s =
    phiInit unitAxonParams ![0, 1] ᵥ* NormedSpace.exp (s • matN1Paper unitAxonParams) := (rfl)

/-- Forward gain kernel vector `\phi_{\mathrm{paper}}(s)` produced by the literal matrix
`matN1Paper` in `\eqref{phix}` on `unitAxonParams` with `K = ![0, 1]`. -/
noncomputable def phiPaper (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ phiPaperState s (Sum.inl i)

/-- Definitional unfolding of `phiPaper`. -/
theorem phiPaper_def (s : ℝ) : phiPaper s = fun i ↦ phiPaperState s (Sum.inl i) := (rfl)

/-- Pointwise evaluation of `phiPaper`. -/
@[simp]
theorem phiPaper_apply (s : ℝ) (i : Fin 2) : phiPaper s i = phiPaperState s (Sum.inl i) := (rfl)

/-- First derivative `\phi_{\mathrm{paper}}'(s)` of `phiPaper`. -/
noncomputable def phiPaperDeriv (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ phiPaperState s (Sum.inr i)

/-- Definitional unfolding of `phiPaperDeriv`. -/
theorem phiPaperDeriv_def (s : ℝ) :
    phiPaperDeriv s = fun i ↦ phiPaperState s (Sum.inr i) := (rfl)

/-- Pointwise evaluation of `phiPaperDeriv`. -/
@[simp]
theorem phiPaperDeriv_apply (s : ℝ) (i : Fin 2) :
    phiPaperDeriv s i = phiPaperState s (Sum.inr i) := (rfl)

/-- Second derivative `\phi_{\mathrm{paper}}''(s)` of `phiPaper`. -/
noncomputable def phiPaperSecondDeriv (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ ((phiPaperState s ᵥ* matN1Paper unitAxonParams) (Sum.inr i))

/-- Definitional unfolding of `phiPaperSecondDeriv`. -/
theorem phiPaperSecondDeriv_def (s : ℝ) : phiPaperSecondDeriv s =
    fun i ↦ ((phiPaperState s ᵥ* matN1Paper unitAxonParams) (Sum.inr i)) := (rfl)

/-- Pointwise evaluation of `phiPaperSecondDeriv`. -/
@[simp]
theorem phiPaperSecondDeriv_apply (s : ℝ) (i : Fin 2) :
    phiPaperSecondDeriv s i = (phiPaperState s ᵥ* matN1Paper unitAxonParams) (Sum.inr i) := (rfl)

private lemma continuous_const_vecMul_block (v₀ : Fin 2 ⊕ Fin 2 → ℝ) :
    Continuous fun E : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ v₀ ᵥ* E := by
  refine continuous_pi fun j ↦ ?_
  simp only [Matrix.vecMul, dotProduct]
  fun_prop

private lemma hasDerivAt_exp_smul_paper (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • M)) (NormedSpace.exp (s • M) * M) s := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const M s

private lemma hasDerivAt_phiPaperState (s : ℝ) :
    HasDerivAt phiPaperState (phiPaperState s ᵥ* matN1Paper unitAxonParams) s := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →L[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
    { toFun := fun E ↦ phiInit unitAxonParams ![0, 1] ᵥ* E
      map_add' := fun A B ↦ Matrix.vecMul_add A B (phiInit unitAxonParams ![0, 1])
      map_smul' := fun c A ↦ Matrix.vecMul_smul (phiInit unitAxonParams ![0, 1]) c A
      cont := continuous_const_vecMul_block (phiInit unitAxonParams ![0, 1]) }
  have h := L.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_exp_smul_paper (matN1Paper unitAxonParams) s)
  have hfun : (⇑L ∘ fun r ↦ NormedSpace.exp (r • matN1Paper unitAxonParams)) = phiPaperState := by
    ext r j; rfl
  rw [hfun] at h
  refine h.congr_deriv ?_
  change phiInit unitAxonParams ![0, 1] ᵥ*
      (NormedSpace.exp (s • matN1Paper unitAxonParams) * matN1Paper unitAxonParams) =
    phiPaperState s ᵥ* matN1Paper unitAxonParams
  rw [phiPaperState_def]
  ext j
  simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Global differentiability of `phiPaper` with derivative `phiPaperDeriv`. -/
theorem hasDerivAt_phiPaper (s : ℝ) : HasDerivAt phiPaper (phiPaperDeriv s) s := by
  rw [hasDerivAt_pi]
  intro i
  refine ((hasDerivAt_pi.1 (hasDerivAt_phiPaperState s)) (Sum.inl i)).congr_deriv ?_
  rw [matN1Paper_def, Matrix.vecMul_fromBlocks]; simp

/-- Global differentiability of `phiPaperDeriv` with derivative `phiPaperSecondDeriv`. -/
theorem hasDerivAt_phiPaperDeriv (s : ℝ) :
    HasDerivAt phiPaperDeriv (phiPaperSecondDeriv s) s := by
  rw [hasDerivAt_pi]
  intro i
  exact (hasDerivAt_pi.1 (hasDerivAt_phiPaperState s)) (Sum.inr i)

private lemma phiPaper_ode_residual_zero_apply_zero :
    (unitAxonParams.D • phiPaperSecondDeriv 0 +
        phiPaperDeriv 0 ᵥ*
          (Matrix.vecMulVec unitAxonParams.vecB unitAxonParams.vecC -
            unitAxonParams.a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        phiPaper 0 ᵥ*
          (unitAxonParams.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + unitAxonParams.matA +
            (unitAxonParams.a / unitAxonParams.D) •
              Matrix.vecMulVec unitAxonParams.vecB unitAxonParams.vecC)) 0 = -2 := by
  have hD : unitAxonParams.D = 1 := rfl
  have ha : unitAxonParams.a = 2 := rfl
  have hg : unitAxonParams.g = 1 := rfl
  have hrG : unitAxonParams.rG = 1 := rfl
  have hB0 : unitAxonParams.vecB 0 = -1 := by
    rw [AxonParameters.vecB_zero, AxonParameters.beta_unitAxonParams]
  have hB1 : unitAxonParams.vecB 1 = 0 := AxonParameters.vecB_one _
  have hC0 : unitAxonParams.vecC 0 = 1 := AxonParameters.vecC_zero _
  have hC1 : unitAxonParams.vecC 1 = -1 := by
    rw [AxonParameters.vecC_one, unitAxonParams_def]; norm_num
  have hCB : unitAxonParams.vecC ⬝ᵥ unitAxonParams.vecB = -1 := by
    simp only [dotProduct, Fin.sum_univ_two, hC0, hC1, hB0, hB1]; norm_num
  have hst0 : phiPaperState 0 = phiInit unitAxonParams ![0, 1] := by
    rw [phiPaperState_def, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
  have hp00 : phiPaper 0 0 = 1 := by rw [phiPaper_apply, hst0, phiInit_def, Sum.elim_inl, hC0]
  have hp01 : phiPaper 0 1 = -1 := by rw [phiPaper_apply, hst0, phiInit_def, Sum.elim_inl, hC1]
  have hp10 : phiPaperDeriv 0 0 = 1 := by
    rw [phiPaperDeriv_apply, hst0, phiInit_def, Sum.elim_inr]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hCB, hD, hC0]; norm_num
  have hp11 : phiPaperDeriv 0 1 = 0 := by
    rw [phiPaperDeriv_apply, hst0, phiInit_def, Sum.elim_inr]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hCB, hD, hC1]; norm_num
  have hp20 : phiPaperSecondDeriv 0 0 = -2 := by
    rw [phiPaperSecondDeriv_apply, hst0, phiInit_def, matN1Paper_def,
      Matrix.vecMul_fromBlocks, Sum.elim_inr]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      one_ne_zero, not_false_eq_true, smul_eq_mul, Pi.sub_apply,
      AxonParameters.matA_zero_zero, AxonParameters.matA_one_zero,
      AxonParameters.tildeA_unitAxonParams, hD, ha, hg, hrG, hB0, hB1, hC0, hC1]
    norm_num
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, one_ne_zero, not_false_eq_true, AxonParameters.matA_zero_zero,
    AxonParameters.matA_one_zero, AxonParameters.tildeA_unitAxonParams,
    hD, ha, hg, hrG, hB0, hB1, hC0, hp00, hp01, hp10, hp11, hp20]
  norm_num

/-- **Printed forward-kernel ODE mismatch (`\eqref{phix}` / `matN1Paper`)**: the vector `phiPaper`
generated by `matN1Paper` on `unitAxonParams` with `K = ![0, 1]` does not satisfy the corrected
forward kernel ODE `phiKernel_ode` at `s = 0` (its residual equals `-2 ≠ 0` in entry `0`). -/
theorem errata_matN1Paper_ode_mismatch :
    (∀ s : ℝ, HasDerivAt phiPaper (phiPaperDeriv s) s) ∧
    (∀ s : ℝ, HasDerivAt phiPaperDeriv (phiPaperSecondDeriv s) s) ∧
    (unitAxonParams.D • phiPaperSecondDeriv 0 +
        phiPaperDeriv 0 ᵥ*
          (Matrix.vecMulVec unitAxonParams.vecB unitAxonParams.vecC -
            unitAxonParams.a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        phiPaper 0 ᵥ*
          (unitAxonParams.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + unitAxonParams.matA +
            (unitAxonParams.a / unitAxonParams.D) •
              Matrix.vecMulVec unitAxonParams.vecB unitAxonParams.vecC)) ≠ 0 ∧
    (unitAxonParams.D • phiPaperSecondDeriv 0 +
        phiPaperDeriv 0 ᵥ*
          (Matrix.vecMulVec unitAxonParams.vecB unitAxonParams.vecC -
            unitAxonParams.a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        phiPaper 0 ᵥ*
          (unitAxonParams.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + unitAxonParams.matA +
            (unitAxonParams.a / unitAxonParams.D) •
              Matrix.vecMulVec unitAxonParams.vecB unitAxonParams.vecC)) 0 = -2 := by
  refine ⟨hasDerivAt_phiPaper, hasDerivAt_phiPaperDeriv, fun heq ↦ ?_,
    phiPaper_ode_residual_zero_apply_zero⟩
  have h0 := congr_fun heq 0
  simp only [Pi.zero_apply] at h0
  linarith [phiPaper_ode_residual_zero_apply_zero]

/-- **Coupling weight upper-bound counterexample**: choosing `γ = 2 a / D` (which satisfies
`γ ≥ a / D`) and setting `d₂ = g D λ_min(Q) / (16 a ‖Bᵀ P‖²)` violates the absorption inequality
`d₂ · (4 γ² ‖Bᵀ P‖² / λ_min(Q)) ≤ γ g / 4` whenever `a, D, g > 0`, `Q > 0`, and `Bᵀ P ≠ 0`. -/
theorem errata_lemma1_d2_formula_counterexample
    {p : AxonParameters} (ha : 0 < p.a) (hD : 0 < p.D) (hg : 0 < p.g)
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    (hBP : p.vecB ᵥ* P ≠ 0) {γ : ℝ} (hγ : γ = 2 * p.a / p.D) :
    let d2 := p.g * p.D * lambdaMin hQ.isHermitian /
      (16 * p.a * ((p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P)))
    ¬ (d2 * (4 * γ ^ 2 * ((p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P)) / lambdaMin hQ.isHermitian) ≤
      γ * p.g / 4) := by
  intro d2 hle
  have hQ_pos : 0 < lambdaMin hQ.isHermitian := lambdaMin_pos hQ
  have hBP_pos : 0 < (p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P) := by
    by_contra hle0
    push Not at hle0
    have hsum : (p.vecB ᵥ* P) 0 ^ 2 + (p.vecB ᵥ* P) 1 ^ 2 ≤ 0 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using hle0
    apply hBP
    ext i
    fin_cases i <;> dsimp
    · nlinarith [sq_nonneg ((p.vecB ᵥ* P) 1)]
    · nlinarith [sq_nonneg ((p.vecB ᵥ* P) 0)]
  have hcalc : d2 * (4 * γ ^ 2 * ((p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P)) / lambdaMin hQ.isHermitian) =
      p.g * p.a / p.D := by
    dsimp only [d2]; rw [hγ]; field_simp [ha.ne', hD.ne', hQ_pos.ne', hBP_pos.ne']; ring
  have hrhs : γ * p.g / 4 = p.g * p.a / (2 * p.D) := by
    rw [hγ]; field_simp [hD.ne']; ring
  rw [hcalc, hrhs] at hle
  have hgap : 0 < p.g * p.a / (2 * p.D) := by positivity
  have hdiff : p.g * p.a / p.D - p.g * p.a / (2 * p.D) = p.g * p.a / (2 * p.D) := by
    field_simp [hD.ne']; ring
  linarith

/-- For physical `D, lC > 0` and any positive-definite `2 × 2` matrix `P`, `p.vecB ᵥ* P ≠ 0`. -/
theorem vecB_vecMul_posDef_ne_zero {p : AxonParameters} (hD : 0 < p.D) (hlC : 0 < p.lC)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) : p.vecB ᵥ* P ≠ 0 := by
  intro heq
  have hbeta : 0 < p.beta := p.beta_pos hD hlC
  have hBne : p.vecB ≠ 0 := by
    intro hB0
    have h0 : p.vecB 0 = 0 := by rw [hB0]; rfl
    rw [AxonParameters.vecB_zero] at h0; linarith
  have hsym : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian
  have hmul : P *ᵥ p.vecB = 0 := by
    rw [← hsym, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]; exact heq
  exact hBne (hP.mulVec_injective (by simpa using hmul))

/-- Positive-definite specialization of `errata_lemma1_d2_formula_counterexample` for physical
parameters `p` with `0 < p.a`. -/
theorem errata_lemma1_d2_formula_posDef {p : AxonParameters} (hp : p.IsPhysical) (ha : 0 < p.a)
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    {γ : ℝ} (hγ : γ = 2 * p.a / p.D) :
    let d2 := p.g * p.D * lambdaMin hQ.isHermitian /
      (16 * p.a * ((p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P)))
    ¬ (d2 * (4 * γ ^ 2 * ((p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P)) / lambdaMin hQ.isHermitian) ≤
      γ * p.g / 4) :=
  errata_lemma1_d2_formula_counterexample ha hp.1 hp.2.1 hQ
    (vecB_vecMul_posDef_ne_zero hp.1 hp.2.2.1 hP) hγ

/-- Concrete non-vacuous witness on `unitAxonParams` with the closed-loop Lyapunov solution
`P = lyapunovMatrixP unitAxonParams ![0, 1]` and `Q = 1`. -/
theorem errata_lemma1_d2_formula_unit_witness :
    let p := unitAxonParams
    let P := lyapunovMatrixP p ![0, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let γ : ℝ := 2 * p.a / p.D
    p.IsPhysical ∧ 0 < p.a ∧ P.PosDef ∧ Q.PosDef ∧
      ∃ hQ : Q.PosDef,
        let d2 := p.g * p.D * lambdaMin hQ.isHermitian /
          (16 * p.a * ((p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P)))
        ¬ (d2 * (4 * γ ^ 2 * ((p.vecB ᵥ* P) ⬝ᵥ (p.vecB ᵥ* P)) / lambdaMin hQ.isHermitian) ≤
          γ * p.g / 4) := by
  have hp : unitAxonParams.IsPhysical := unitAxonParams_isPhysical
  have ha : 0 < unitAxonParams.a := by rw [unitAxonParams_def]; norm_num
  have hH : (closedLoopMatA unitAxonParams ![0, 1]).IsHurwitzStable := by
    apply isHurwitzStable_closedLoopMatA hp
    · rw [AxonParameters.tildeA_unitAxonParams, AxonParameters.beta_unitAxonParams]; norm_num
    · norm_num
  have hP := lyapunovMatrixP_posDef hH
  exact ⟨hp, ha, hP, Matrix.PosDef.one, Matrix.PosDef.one,
    errata_lemma1_d2_formula_posDef hp ha hP Matrix.PosDef.one rfl⟩

/-- Smallest eigenvalue of the `2 × 2` identity matrix equals `1`. -/
theorem lambdaMin_one_eq_one :
    lambdaMin (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).isHermitian = 1 := by
  have h1 := (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).isHermitian
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hle : lambdaMin h1 ≤ 1 := by
    have hray := lambdaMin_mul_dotProduct_le h1 ![1, 0]
    have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hmul : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) = 1 := by
      simp [Matrix.one_mulVec, hdot]
    rw [hdot, hmul, mul_one] at hray
    exact hray
  have hge : 1 ≤ lambdaMin h1 := by
    have hdiag_le := Matrix.le_eigenvalues₀_last_diagonal (ι := Fin 2)
      (d := fun _ : Fin 2 ↦ (1 : ℝ)) (c := 1) fun _ ↦ le_rfl
    have heq_eig : (Matrix.isHermitian_diagonal (fun _ : Fin 2 ↦ (1 : ℝ))).eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = lambdaMin h1 := by
      rw [lambdaMin_def]; congr 1
    linarith
  exact le_antisymm hle hge

/-- **Sublevel threshold constant counterexample**: with `P = I`, `d₂ = 1/4`, `r = 1`, and
`X = [1, 0]ᵀ`, the bound `d₂ Xᵀ P X < (λ_min(P) / d₂) r²` holds (`1/4 < 4`), yet `Xᵀ X < r²` fails
(`1 < 1` is false). -/
theorem errata_lemma2_M1_formula_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d2 : ℝ := 1 / 4
    let r : ℝ := 1
    let X : Fin 2 → ℝ := ![1, 0]
    d2 * (X ⬝ᵥ P *ᵥ X) <
        (lambdaMin (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).isHermitian /
          d2) * r ^ 2 ∧
      ¬ (X ⬝ᵥ X < r ^ 2) := by
  dsimp only
  rw [lambdaMin_one_eq_one, Matrix.one_mulVec]
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hdot]
  norm_num

end Papers.arxiv_2109_14095

end
