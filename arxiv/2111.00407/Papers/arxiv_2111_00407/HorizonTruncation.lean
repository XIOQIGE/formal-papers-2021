module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.InfiniteOptimization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Finite-Horizon Constraint Truncation and Threshold Horizon Bounds

Analysis of the baseline zero-residual bound $C_0$, the logarithmic truncation bound $m_0$, exact
finite-horizon constraint truncation (`thm_Jm_star_sol`), the minimal threshold horizon $m^*$
(`cor_m_star`), and the finite-search stopping criterion (`cor_rem_ul_s`,
`nonneg_forall_iff_nonneg_lt_m0Bound`) for M. Khosravi and R. S. Smith,
*Regularized Identification with Internal Positivity Side-Information*, `arXiv:2111.00407v1`,
proved under standard Lean axioms.

## Main declarations

- **Baseline zero-residual value and norm bounds**: `C0Val_nonneg`, `C0Val_le_empiricalLoss_zero`,
  `exists_min_empiricalLoss_zero`, `norm_sq_augSnd_optSolTrunc_le_C0Val`,
  `norm_augSnd_optSolTrunc_le`.
- **Logarithmic bound $m_0$ and tail nonnegativity**: `m0Bound_eq_sInf`, `m0Bound_decay_le`,
  `m0Bound_rpow_sub_nonneg`, `synthesizedImpulse_optSolTrunc_nonneg_of_m0Bound_le`.
- **Exact finite-horizon truncation**: `thm_Jm_star_sol_part_i_of_m0Bound_le`,
  `thm_Jm_star_sol_part_i`, `thm_Jm_star_sol_part_ii`, `thm_Jm_star_sol_part_iii`,
  `thm_Jm_star_sol`, `optSolTrunc_eq_optSolInf_iff_synthesizedImpulse_nonneg`.
- **Threshold horizon $m^*$ and finite stopping test**: `mStar`,
  `optSolTrunc_eq_optSolInf_iff_mStar_le`, `mStar_le_m0Bound`, `cor_m_star`, `cor_rem_ul_s`,
  `nonneg_forall_iff_nonneg_lt_m0Bound`, `isPosiIDStopping_optSolTrunc_iff_upTo`.

## Source correspondence

Anchored to `sec_005_TowardsFiniteDim.tex` (`arXiv:2111.00407v1`,
lines 265--415):
- Theorem `\label{thm:Jm_star_sol}` (`\label{eqn:m_0}`, `\label{eqn:pf_m_finite_03}`,
  `\label{eqn:pf_m_finite_01}`, `\label{eqn:pf_m_finite_02}`): `exists_min_empiricalLoss_zero`,
  `norm_sq_augSnd_optSolTrunc_le_C0Val`, `m0Bound_eq_sInf`, `m0Bound_decay_le`,
  `synthesizedImpulse_optSolTrunc_nonneg_of_m0Bound_le`, `thm_Jm_star_sol_part_i`,
  `thm_Jm_star_sol_part_ii`, `thm_Jm_star_sol_part_iii`, `thm_Jm_star_sol`.
- Corollaries `\label{cor:m_star}` and `\label{rem:ul_s}`: `mStar`,
  `optSolTrunc_eq_optSolInf_iff_mStar_le`, `mStar_le_m0Bound`, `cor_m_star`, `cor_rem_ul_s`,
  `nonneg_forall_iff_nonneg_lt_m0Bound`, `isPosiIDStopping_optSolTrunc_iff_upTo`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators InnerProductSpace

/-! ### 1. Baseline Bound and Logarithmic Horizon $m_0$ -/

/-- Nonnegativity of the baseline zero-residual value `C0Val D ρ a_min`. -/
theorem C0Val_nonneg {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min : ℝ) :
    0 ≤ C0Val D ρ a_min := by
  rw [C0Val_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨a, _, rfl⟩; exact empiricalLoss_nonneg D ρ a 0

/-- Upper bound `C0Val D ρ a_min ≤ empiricalLoss D ρ a 0` for every feasible $a \ge a_{\min}$. -/
theorem C0Val_le_empiricalLoss_zero {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) {a_min a : ℝ}
    (ha : a_min ≤ a) : C0Val D ρ a_min ≤ empiricalLoss D ρ a 0 := by
  rw [C0Val_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨b, _, rfl⟩; exact empiricalLoss_nonneg D ρ b 0

/-- Under `DomPoleExciting D ρ`, the 1D baseline loss $a \mapsto \mathcal{E}_\rho(a, 0)$ attains
its unique minimum on $[a_{\min}, \infty)$ at $a_0 \ge a_{\min}$ with value `C0Val D ρ a_min`. -/
theorem exists_min_empiricalLoss_zero {n_D : ℕ} (D : IdentificationData n_D) {ρ : ℝ} (a_min : ℝ)
    (hDom : DomPoleExciting D ρ) :
    ∃ a_0 : ℝ, a_min ≤ a_0 ∧
      IsMinOn (fun a : ℝ ↦ empiricalLoss D ρ a 0) (Set.Ici a_min) a_0 ∧
      C0Val D ρ a_min = empiricalLoss D ρ a_0 0 := by
  rcases domPoleExciting_iff.mp hDom with ⟨i₀, hi₀⟩
  set b : Fin n_D → ℝ := fun i ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ)
  set A : ℝ := ∑ i : Fin n_D, (b i) ^ 2
  set B : ℝ := ∑ i : Fin n_D, D.y i * b i
  have hA_pos : 0 < A := lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (f := fun i : Fin n_D ↦ (b i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hquad : ∀ a : ℝ, empiricalLoss D ρ a 0 =
      A * a ^ 2 - 2 * B * a + ∑ i : Fin n_D, (D.y i) ^ 2 := fun a ↦ by
    rw [empiricalLoss_zero_eq]
    dsimp [A, B, b]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set a_0 : ℝ := max a_min (B / A)
  have ha_0 : a_min ≤ a_0 := le_max_left _ _
  have hmin : IsMinOn (fun a : ℝ ↦ empiricalLoss D ρ a 0) (Set.Ici a_min) a_0 := by
    rw [isMinOn_iff]
    intro a ha
    change a_min ≤ a at ha
    have hdiff : empiricalLoss D ρ a 0 - empiricalLoss D ρ a_0 0 =
        A * ((a - B / A) ^ 2 - (a_0 - B / A) ^ 2) := by
      rw [hquad a, hquad a_0]; field_simp [hA_pos.ne']; ring
    have hsq_le : (a_0 - B / A) ^ 2 ≤ (a - B / A) ^ 2 := by
      by_cases hBA : B / A ≤ a_min
      · rw [show a_0 = a_min from max_eq_left hBA]; nlinarith
      · rw [show a_0 = B / A from max_eq_right (le_of_not_ge hBA), sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
    linarith [mul_nonneg hA_pos.le (sub_nonneg.mpr hsq_le)]
  refine ⟨a_0, ha_0, hmin, le_antisymm (C0Val_le_empiricalLoss_zero D ρ ha_0) ?_⟩
  rw [C0Val_def]
  refine le_csInf ⟨empiricalLoss D ρ a_0 0, a_0, ha_0, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact isMinOn_iff.mp hmin a ha

/-- Uniform bound $\lambda \|h^{(m)}\|_H^2 \le \mathcal{J}_m(a^{(m)}, h^{(m)}) \le C_0$ across all
constraint horizons $m \in \mathbb{N}$. -/
theorem norm_sq_augSnd_optSolTrunc_le_C0Val {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (m : ℕ) :
    lam * ‖augSnd (optSolTrunc H D ρ a_min lam m)‖ ^ 2 ≤
        regObjective D ρ lam (augFst (optSolTrunc H D ρ a_min lam m))
          (augSnd (optSolTrunc H D ρ a_min lam m)) ∧
      regObjective D ρ lam (augFst (optSolTrunc H D ρ a_min lam m))
          (augSnd (optSolTrunc H D ρ a_min lam m)) ≤ C0Val D ρ a_min := by
  set v_m := optSolTrunc H D ρ a_min lam m
  refine ⟨?_, ?_⟩
  · rw [regObjective_apply]
    linarith [empiricalLoss_nonneg D ρ (augFst v_m) ⇑(augSnd v_m)]
  · rw [C0Val_def]
    refine le_csInf ⟨empiricalLoss D ρ a_min 0, a_min, (le_rfl : a_min ∈ Set.Ici a_min), rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have hle : J_trunc D ρ a_min lam m v_m ≤ J_trunc D ρ a_min lam m (augPair (H := H) a 0) :=
      isMinOn_iff.mp (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m) _ (Set.mem_univ _)
    rw [J_trunc_optSolTrunc_eq_regObjective D hρ ha_min hlam hDom hFin m,
      J_trunc_augPair_zero D lam m hρ ha_min ha, WithTop.coe_le_coe] at hle
    exact hle

/-- Norm bound $\|h^{(m)}\|_H \le \sqrt{C_0 / \lambda}$ for the horizon-$m$ RKHS residual. -/
theorem norm_augSnd_optSolTrunc_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (m : ℕ) :
    ‖augSnd (optSolTrunc H D ρ a_min lam m)‖ ≤ Real.sqrt (C0Val D ρ a_min / lam) := by
  have hb := norm_sq_augSnd_optSolTrunc_le_C0Val (H := H) D hρ ha_min hlam hDom hFin m
  have hsq : ‖augSnd (optSolTrunc H D ρ a_min lam m)‖ ^ 2 ≤ C0Val D ρ a_min / lam :=
    (le_div_iff₀' hlam).mpr (le_trans hb.1 hb.2)
  rw [← Real.sqrt_sq (norm_nonneg (augSnd (optSolTrunc H D ρ a_min lam m)))]
  exact Real.sqrt_le_sqrt hsq

/-- Characterization of `m0Bound` as $\min\{m \in \mathbb{N} \mid m \ge \frac{1}{2}
\frac{\ln(C_0 C) - \ln(a_{\min}^2 \lambda)}{\ln \rho - \ln \rho_{\mathrm{d}}}\}$. -/
theorem m0Bound_eq_sInf (C_0 C a_min lam ρ ρ_d : ℝ) :
    m0Bound C_0 C a_min lam ρ ρ_d =
      sInf {m : ℕ |
        (1 / 2 : ℝ) * ((Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
          (Real.log ρ - Real.log ρ_d)) ≤ (m : ℝ)} := by
  rw [m0Bound_def]
  set q : ℝ := (Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
    (2 * (Real.log ρ - Real.log ρ_d))
  have hq_eq : (1 / 2 : ℝ) * ((Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
      (Real.log ρ - Real.log ρ_d)) = q := by
    dsimp [q]
    rw [one_div_mul_eq_div, div_div, mul_comm _ 2]
  have hset :
      {m : ℕ | (1 / 2 : ℝ) * ((Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
          (Real.log ρ - Real.log ρ_d)) ≤ (m : ℝ)} = {m : ℕ | Nat.ceil q ≤ m} := by
    ext m
    change ((1 / 2 : ℝ) * ((Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
      (Real.log ρ - Real.log ρ_d)) ≤ (m : ℝ)) ↔ Nat.ceil q ≤ m
    rw [hq_eq, Nat.ceil_le]
  rw [hset]
  have hmem : Nat.ceil q ∈ {m : ℕ | Nat.ceil q ≤ m} := Set.mem_ofPred.mpr le_rfl
  exact le_antisymm
    (le_csInf ⟨Nat.ceil q, hmem⟩ fun _ hm ↦ Set.mem_ofPred.mp hm)
    (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hmem)

/-- Key exponential dominance bound $\sqrt{C_0 C / \lambda} \, \rho_{\mathrm{d}}^s \le a_{\min}
\rho^s$ for all $s \ge m_0$, valid uniformly for both $C_0 C = 0$ and $C_0 C > 0$. -/
theorem m0Bound_decay_le {C_0 C a_min lam ρ ρ_d : ℝ} {s : ℕ} (hC0 : 0 ≤ C_0) (hC : 0 ≤ C)
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ)
    (hs : m0Bound C_0 C a_min lam ρ ρ_d ≤ s) :
    Real.sqrt (C_0 * C / lam) * ρ_d ^ s ≤ a_min * ρ ^ s := by
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  rcases eq_or_lt_of_le (mul_nonneg hC0 hC) with hCC_zero | hCC_pos
  · rw [← hCC_zero, zero_div, Real.sqrt_zero, zero_mul]
    exact mul_nonneg ha_min.le (pow_nonneg hρ.le s)
  · have hlog_lt : Real.log ρ_d < Real.log ρ := Real.log_lt_log hρ_d hρd_lt
    have hden : 0 < 2 * (Real.log ρ - Real.log ρ_d) := by linarith
    have hceil : (Real.log (C_0 * C) - Real.log (a_min ^ 2 * lam)) /
        (2 * (Real.log ρ - Real.log ρ_d)) ≤ (s : ℝ) :=
      le_trans (Nat.le_ceil _) (by rw [← m0Bound_def]; exact Nat.cast_le.mpr hs)
    rw [div_le_iff₀ hden] at hceil
    have hlhs_pos : 0 < C_0 * C * ρ_d ^ (2 * s) := mul_pos hCC_pos (pow_pos hρ_d (2 * s))
    have hrhs_pos : 0 < a_min ^ 2 * lam * ρ ^ (2 * s) :=
      mul_pos (mul_pos (sq_pos_of_pos ha_min) hlam) (pow_pos hρ (2 * s))
    have hlog_le :
        Real.log (C_0 * C * ρ_d ^ (2 * s)) ≤ Real.log (a_min ^ 2 * lam * ρ ^ (2 * s)) := by
      rw [Real.log_mul hCC_pos.ne' (pow_pos hρ_d (2 * s)).ne',
        Real.log_mul (mul_pos (sq_pos_of_pos ha_min) hlam).ne' (pow_pos hρ (2 * s)).ne',
        Real.log_pow, Real.log_pow]
      push_cast; linarith
    have hexp_le : C_0 * C * (ρ_d ^ s) ^ 2 ≤ a_min ^ 2 * lam * (ρ ^ s) ^ 2 := by
      simpa only [mul_comm 2 s, pow_mul] using (Real.log_le_log_iff hlhs_pos hrhs_pos).mp hlog_le
    have hsq_le : (Real.sqrt (C_0 * C / lam) * ρ_d ^ s) ^ 2 ≤ (a_min * ρ ^ s) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hCC_pos.le hlam.le), div_mul_eq_mul_div,
        div_le_iff₀ hlam]
      linarith
    have hrhs_nonneg : 0 ≤ a_min * ρ ^ s := mul_nonneg ha_min.le (pow_nonneg hρ.le s)
    by_contra hgt; push Not at hgt; nlinarith

/-- Fractional-exponent form $a_{\min} \rho^s - \lambda^{-1/2} C_0^{1/2} C^{1/2}
\rho_{\mathrm{d}}^s \ge 0$ of `m0Bound_decay_le`. -/
theorem m0Bound_rpow_sub_nonneg {C_0 C a_min lam ρ ρ_d : ℝ} {s : ℕ} (hC0 : 0 ≤ C_0) (hC : 0 ≤ C)
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ)
    (hs : m0Bound C_0 C a_min lam ρ ρ_d ≤ s) :
    0 ≤ a_min * ρ ^ s - lam ^ (-(1 / 2 : ℝ)) * C_0 ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) * ρ_d ^ s := by
  have hdec := m0Bound_decay_le hC0 hC ha_min hlam hρ_d hρd_lt hs
  have hrpow : lam ^ (-(1 / 2 : ℝ)) * C_0 ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) =
      Real.sqrt (C_0 * C / lam) := by
    rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      mul_assoc, ← Real.sqrt_mul hC0, inv_mul_eq_div, ← Real.sqrt_div (mul_nonneg hC0 hC)]
  rw [hrpow]; linarith

/-! ### 2. Exact Constraint Truncation and Minimal Horizon $m^*$ -/

/-- Universal tail nonnegativity: for *every* constraint horizon $m \in \mathbb{N}$ and every index
$s \ge m_0$, the synthesized impulse response $g_s^{(m)} = h_s^{(m)} + a^{(m)} \rho^s$ is
nonnegative. -/
theorem synthesizedImpulse_optSolTrunc_nonneg_of_m0Bound_le {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ}
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (hC : 0 ≤ C) (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ)
    (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) (m : ℕ) {s : ℕ}
    (hs : m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d ≤ s) :
    0 ≤ synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
      ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) s := by
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  set v_m := optSolTrunc H D ρ a_min lam m
  have ha_ge : a_min ≤ augFst v_m :=
    (mem_truncPositivitySet_iff.mp
      (optSolTrunc_mem_truncPositivitySet (H := H) D hρ.le ha_min.le hlam hDom hFin m)).2
  have hnorm_le : ‖augSnd v_m‖ ≤ Real.sqrt (C0Val D ρ a_min / lam) :=
    norm_augSnd_optSolTrunc_le D hρ.le ha_min.le hlam hDom hFin m
  have hK_nonneg : 0 ≤ K s s := by rw [← RKHS.norm_sq_seqKerFun hKH s]; exact sq_nonneg _
  have hK_le : K s s ≤ C * (ρ_d ^ s) ^ 2 := by
    simpa [abs_of_nonneg hK_nonneg, mul_comm 2 s, pow_mul] using hK_dom s
  have hsqrt_K : Real.sqrt (K s s) ≤ Real.sqrt C * ρ_d ^ s := by
    calc
      Real.sqrt (K s s) ≤ Real.sqrt (C * (ρ_d ^ s) ^ 2) := Real.sqrt_le_sqrt hK_le
      _ = Real.sqrt C * ρ_d ^ s := by
        rw [Real.sqrt_mul hC, Real.sqrt_sq (pow_nonneg hρ_d.le s)]
  have habs_h : |augSnd v_m s| ≤ Real.sqrt (C0Val D ρ a_min * C / lam) * ρ_d ^ s := by
    calc
      |augSnd v_m s| ≤ ‖augSnd v_m‖ * Real.sqrt (K s s) :=
        RKHS.abs_apply_le_norm_mul_sqrt hKH (augSnd v_m) s
      _ ≤ Real.sqrt (C0Val D ρ a_min / lam) * (Real.sqrt C * ρ_d ^ s) :=
        mul_le_mul hnorm_le hsqrt_K (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (C0Val D ρ a_min / lam) * Real.sqrt C) * ρ_d ^ s := by ring
      _ = Real.sqrt (C0Val D ρ a_min * C / lam) * ρ_d ^ s := by
        rw [← Real.sqrt_mul (div_nonneg (C0Val_nonneg D ρ a_min) hlam.le), div_mul_eq_mul_div]
  have hdec := m0Bound_decay_le (C0Val_nonneg D ρ a_min) hC ha_min hlam hρ_d hρd_lt hs
  have ha_pow : a_min * ρ ^ s ≤ augFst v_m * ρ ^ s :=
    mul_le_mul_of_nonneg_right ha_ge (pow_nonneg hρ.le s)
  rw [synthesizedImpulse_apply]
  linarith [neg_abs_le (augSnd v_m s)]

/-- Part (ii) of the exact constraint-truncation theorem: $(a^{(m)}, h^{(m)}) = (a^*, h^*)$ if and
only if $\mathcal{J}(a^{(m)}, h^{(m)}) < \infty$. -/
theorem thm_Jm_star_sol_part_ii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (m : ℕ) :
    optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam ↔
      J_inf D ρ a_min lam (optSolTrunc H D ρ a_min lam m) < ⊤ := by
  set v_m := optSolTrunc H D ρ a_min lam m
  set v_star := optSolInf H D ρ a_min lam
  constructor
  · intro heq; rw [heq]; exact J_inf_optSolInf_lt_top D hρ ha_min hlam hDom hFin
  · intro hlt
    have hv_all : v_m ∈ allPositivitySet ρ a_min := by
      by_contra hnot
      rw [J_inf_def, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hlt
      exact lt_irrefl ⊤ hlt
    have hv_trunc : v_m ∈ truncPositivitySet ρ a_min m :=
      optSolTrunc_mem_truncPositivitySet D hρ ha_min hlam hDom hFin m
    have hJ_eq : J_inf D ρ a_min lam v_m = J_trunc D ρ a_min lam m v_m := by
      rw [J_inf_def, J_trunc_def, indicatorWithTop_of_mem hv_all, indicatorWithTop_of_mem hv_trunc]
    have hv_star_le : J_trunc D ρ a_min lam m v_star ≤ J_trunc D ρ a_min lam m v_m := by
      calc
        J_trunc D ρ a_min lam m v_star ≤ J_inf D ρ a_min lam v_star :=
          J_trunc_le_J_inf D ρ a_min lam m v_star
        _ ≤ J_inf D ρ a_min lam v_m :=
          isMinOn_iff.mp (isMinOn_J_inf_optSolInf D hρ ha_min hlam hDom hFin) v_m (Set.mem_univ _)
        _ = J_trunc D ρ a_min lam m v_m := hJ_eq
    have hv_star_min : IsMinOn (J_trunc D ρ a_min lam m) Set.univ v_star := by
      rw [isMinOn_iff]
      exact fun w hw ↦ le_trans hv_star_le
        (isMinOn_iff.mp (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m) w hw)
    exact ((eq_optSolTrunc_iff_isMinOn D hρ ha_min hlam hDom hFin m v_star).mpr hv_star_min).symm

/-- Equivalence between exact truncation $(a^{(m)}, h^{(m)}) = (a^*, h^*)$ and global impulse
nonnegativity $\forall s \in \mathbb{N}, g_s^{(m)} \ge 0$. -/
theorem optSolTrunc_eq_optSolInf_iff_synthesizedImpulse_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (m : ℕ) :
    optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam ↔
      ∀ s : ℕ, 0 ≤ synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
        ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) s := by
  rw [thm_Jm_star_sol_part_ii D hρ ha_min hlam hDom hFin m]
  set v_m := optSolTrunc H D ρ a_min lam m
  have ha_ge : a_min ≤ augFst v_m :=
    (mem_truncPositivitySet_iff.mp
      (optSolTrunc_mem_truncPositivitySet D hρ ha_min hlam hDom hFin m)).2
  constructor
  · intro hlt s
    have hv_all : v_m ∈ allPositivitySet ρ a_min := by
      by_contra hnot
      rw [J_inf_def, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hlt
      exact lt_irrefl ⊤ hlt
    rw [synthesizedImpulse_apply]
    exact (mem_allPositivitySet_iff.mp hv_all).1 s
  · intro hnonneg
    have hv_all : v_m ∈ allPositivitySet ρ a_min := by
      rw [mem_allPositivitySet_iff]
      exact ⟨fun s ↦ by simpa only [synthesizedImpulse_apply] using hnonneg s, ha_ge⟩
    rw [J_inf_def, indicatorWithTop_of_mem hv_all, add_zero]
    exact WithTop.coe_lt_top _

/-- Explicit horizon bound version of Part (i): for every $m \ge m_0$, the horizon-$m$ truncated
optimizer coincides with the infinite-horizon optimizer. -/
theorem thm_Jm_star_sol_part_i_of_m0Bound_le {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ} (ha_min : 0 < a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hC : 0 ≤ C)
    (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ) (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t))
    {m : ℕ} (hm : m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d ≤ m) :
    optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam := by
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  rw [optSolTrunc_eq_optSolInf_iff_synthesizedImpulse_nonneg D hρ.le ha_min.le hlam hDom hFin m]
  intro s
  by_cases hsm : s ≤ m
  · rw [synthesizedImpulse_apply]
    exact (mem_truncPositivitySet_iff.mp
      (optSolTrunc_mem_truncPositivitySet (H := H) D hρ.le ha_min.le hlam hDom hFin m)).1 s hsm
  · push Not at hsm
    exact synthesizedImpulse_optSolTrunc_nonneg_of_m0Bound_le hKH D ha_min hlam hDom hFin hC
      hρ_d hρd_lt hK_dom m (le_trans hm hsm.le)

/-- Part (i) of the exact constraint-truncation theorem: under `KernelDominated K ρ`, there exists
$m \in \mathbb{N}$ such that $(a^{(m)}, h^{(m)}) = (a^*, h^*)$. -/
theorem thm_Jm_star_sol_part_i {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ} (ha_min : 0 < a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u)
    (hKDom : KernelDominated K ρ) :
    ∃ m : ℕ, optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam := by
  rcases kernelDominated_iff.mp hKDom with ⟨C, hC, ρ_d, hρ_d, hρd_lt, hK_dom⟩
  exact ⟨m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d,
    thm_Jm_star_sol_part_i_of_m0Bound_le hKH D ha_min hlam hDom hFin hC hρ_d hρd_lt hK_dom le_rfl⟩

/-- Part (iii) of the exact constraint-truncation theorem: if $(a^{(m)}, h^{(m)}) = (a^*, h^*)$ and
$m \le \bar{m}$, then $(a^{(\bar{m})}, h^{(\bar{m})}) = (a^*, h^*)$. -/
theorem thm_Jm_star_sol_part_iii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) {m m_bar : ℕ}
    (heq : optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam) (hmm : m ≤ m_bar) :
    optSolTrunc H D ρ a_min lam m_bar = optSolInf H D ρ a_min lam := by
  set v_m := optSolTrunc H D ρ a_min lam m
  have hv_all : v_m ∈ allPositivitySet ρ a_min := by
    rw [heq]; exact optSolInf_mem_allPositivitySet D hρ ha_min hlam hDom hFin
  have hv_m := allPositivitySet_subset_truncPositivitySet ρ a_min m hv_all
  have hv_mb := allPositivitySet_subset_truncPositivitySet ρ a_min m_bar hv_all
  have hJ_eq : J_trunc D ρ a_min lam m_bar v_m = J_trunc D ρ a_min lam m v_m := by
    rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hv_mb, indicatorWithTop_of_mem hv_m]
  have hv_min : IsMinOn (J_trunc D ρ a_min lam m_bar) Set.univ v_m := by
    rw [isMinOn_iff]
    intro w hw
    calc
      J_trunc D ρ a_min lam m_bar v_m = J_trunc D ρ a_min lam m v_m := hJ_eq
      _ ≤ J_trunc D ρ a_min lam m w :=
        isMinOn_iff.mp (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m) w hw
      _ ≤ J_trunc D ρ a_min lam m_bar w := J_trunc_mono_horizon D ρ a_min lam hmm w
  exact ((eq_optSolTrunc_iff_isMinOn D hρ ha_min hlam hDom hFin m_bar v_m).mpr hv_min).symm.trans
    heq

/-- Combined exact finite-horizon constraint-truncation theorem (Parts i, ii, and iii). -/
theorem thm_Jm_star_sol {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam : ℝ} (hρ : 0 < ρ) (ha_min : 0 < a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) :
    (KernelDominated K ρ →
        ∃ m : ℕ, augFst (optSolTrunc H D ρ a_min lam m) = augFst (optSolInf H D ρ a_min lam) ∧
          augSnd (optSolTrunc H D ρ a_min lam m) = augSnd (optSolInf H D ρ a_min lam)) ∧
      (∀ m : ℕ, optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam ↔
        J_inf D ρ a_min lam (optSolTrunc H D ρ a_min lam m) < ⊤) ∧
      (∀ m m_bar : ℕ, optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam → m ≤ m_bar →
        augFst (optSolTrunc H D ρ a_min lam m_bar) = augFst (optSolInf H D ρ a_min lam) ∧
          augSnd (optSolTrunc H D ρ a_min lam m_bar) = augSnd (optSolInf H D ρ a_min lam)) := by
  refine ⟨fun hKDom ↦ ?_, fun m ↦ thm_Jm_star_sol_part_ii D hρ.le ha_min.le hlam hDom hFin m,
    fun m m_bar heq hmm ↦ ?_⟩
  · rcases thm_Jm_star_sol_part_i hKH D ha_min hlam hDom hFin hKDom with ⟨m, hm⟩
    exact ⟨m, congrArg augFst hm, congrArg augSnd hm⟩
  · have hmb := thm_Jm_star_sol_part_iii D hρ.le ha_min.le hlam hDom hFin heq hmm
    exact ⟨congrArg augFst hmb, congrArg augSnd hmb⟩

/-- Minimal exact constraint-truncation horizon
$m^* := \min\{m \in \mathbb{N} \mid \mathcal{J}(a^{(m)}, h^{(m)}) < \infty\}$. -/
noncomputable def mStar (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D)
    (ρ a_min lam : ℝ) : ℕ :=
  sInf {m : ℕ | J_inf D ρ a_min lam (optSolTrunc H D ρ a_min lam m) < ⊤}

theorem mStar_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min lam : ℝ) :
    mStar H D ρ a_min lam =
      sInf {m : ℕ | J_inf D ρ a_min lam (optSolTrunc H D ρ a_min lam m) < ⊤} := by rfl

/-- Threshold characterization $(a^{(m)}, h^{(m)}) = (a^*, h^*) \iff m \ge m^*$. -/
theorem optSolTrunc_eq_optSolInf_iff_mStar_le {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ} (ha_min : 0 < a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u)
    (hKDom : KernelDominated K ρ) (m : ℕ) :
    optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam ↔
      mStar H D ρ a_min lam ≤ m := by
  rcases kernelDominated_iff.mp hKDom with ⟨C, hC, ρ_d, hρ_d, hρd_lt, hK_dom⟩
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  set S : Set ℕ := {k : ℕ | J_inf D ρ a_min lam (optSolTrunc H D ρ a_min lam k) < ⊤}
  have hS_ne : S.Nonempty := ⟨m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d,
    (thm_Jm_star_sol_part_ii D hρ.le ha_min.le hlam hDom hFin _).mp
      (thm_Jm_star_sol_part_i_of_m0Bound_le hKH D ha_min hlam hDom hFin hC hρ_d hρd_lt
        hK_dom le_rfl)⟩
  have hmStar_mem : mStar H D ρ a_min lam ∈ S := by rw [mStar_def]; exact Nat.sInf_mem hS_ne
  have hmStar_eq :
      optSolTrunc H D ρ a_min lam (mStar H D ρ a_min lam) = optSolInf H D ρ a_min lam :=
    (thm_Jm_star_sol_part_ii D hρ.le ha_min.le hlam hDom hFin _).mpr hmStar_mem
  constructor
  · intro heq; rw [mStar_def]
    exact Nat.sInf_le ((thm_Jm_star_sol_part_ii D hρ.le ha_min.le hlam hDom hFin m).mp heq)
  · exact thm_Jm_star_sol_part_iii D hρ.le ha_min.le hlam hDom hFin hmStar_eq

/-- Upper bound $m^* \le m_0$ for any witness $(C, \rho_{\mathrm{d}})$ of `KernelDominated K ρ`. -/
theorem mStar_le_m0Bound {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ} (ha_min : 0 < a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hC : 0 ≤ C)
    (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ) (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) :
    mStar H D ρ a_min lam ≤ m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d := by
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  rw [mStar_def]
  exact Nat.sInf_le
    ((thm_Jm_star_sol_part_ii D hρ.le ha_min.le hlam hDom hFin _).mp
      (thm_Jm_star_sol_part_i_of_m0Bound_le hKH D ha_min hlam hDom hFin hC hρ_d hρd_lt
        hK_dom le_rfl))

/-- Complete characterization of the minimal threshold horizon $m^*$ and its upper bound $m_0$. -/
theorem cor_m_star {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ} (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hC : 0 ≤ C) (hρ_d : 0 < ρ_d)
    (hρd_lt : ρ_d < ρ) (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) :
    (∀ m : ℕ, optSolTrunc H D ρ a_min lam m = optSolInf H D ρ a_min lam ↔
        mStar H D ρ a_min lam ≤ m) ∧
      (∀ m < mStar H D ρ a_min lam, ∃ s : ℕ,
        synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
          ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) s < 0) ∧
      mStar H D ρ a_min lam =
        sInf {m : ℕ | J_inf D ρ a_min lam (optSolTrunc H D ρ a_min lam m) < ⊤} ∧
      mStar H D ρ a_min lam ≤ m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d := by
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  have hKDom : KernelDominated K ρ := kernelDominated_iff.mpr ⟨C, hC, ρ_d, hρ_d, hρd_lt, hK_dom⟩
  have hiff := optSolTrunc_eq_optSolInf_iff_mStar_le hKH D ha_min hlam hDom hFin hKDom
  refine ⟨hiff, fun m hm ↦ ?_, mStar_def H D ρ a_min lam,
    mStar_le_m0Bound hKH D ha_min hlam hDom hFin hC hρ_d hρd_lt hK_dom⟩
  have hne : optSolTrunc H D ρ a_min lam m ≠ optSolInf H D ρ a_min lam :=
    (hiff m).not.mpr (not_le_of_gt hm)
  have hnot_all : ¬ ∀ s : ℕ, 0 ≤ synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
      ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) s :=
    (optSolTrunc_eq_optSolInf_iff_synthesizedImpulse_nonneg D hρ.le ha_min.le hlam hDom
      hFin m).not.mp hne
  push Not at hnot_all
  exact hnot_all

/-- Finite-search violation bound: whenever $m < m^*$, there exists a negative synthesized impulse
entry at some index $\underline{s} < m_0$. -/
theorem cor_rem_ul_s {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ} (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hC : 0 ≤ C) (hρ_d : 0 < ρ_d)
    (hρd_lt : ρ_d < ρ) (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) {m : ℕ}
    (hm : m < mStar H D ρ a_min lam) :
    ∃ s < m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d,
      synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
        ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) s < 0 := by
  rcases (cor_m_star hKH D ha_min hlam hDom hFin hC hρ_d hρd_lt hK_dom).2.1 m hm with ⟨s, hs_neg⟩
  refine ⟨s, ?_, hs_neg⟩
  by_contra hs_ge; push Not at hs_ge
  linarith [synthesizedImpulse_optSolTrunc_nonneg_of_m0Bound_le hKH D ha_min hlam hDom hFin hC
    hρ_d hρd_lt hK_dom m hs_ge]

/-- Necessary and sufficient finite-horizon stopping test: $g^{(m)}$ is nonnegative on all of
$\mathbb{N}$ if and only if $g_s^{(m)} \ge 0$ for all $s < m_0$. -/
theorem nonneg_forall_iff_nonneg_lt_m0Bound {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ} (ha_min : 0 < a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hC : 0 ≤ C)
    (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ) (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t))
    (m : ℕ) :
    (∀ s : ℕ, 0 ≤ synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
        ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) s) ↔
      ∀ s < m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d,
        0 ≤ synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
          ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) s := by
  refine ⟨fun hall s _ ↦ hall s, fun hlt s ↦ ?_⟩
  by_cases hs : s < m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d
  · exact hlt s hs
  · push Not at hs
    exact synthesizedImpulse_optSolTrunc_nonneg_of_m0Bound_le hKH D ha_min hlam hDom hFin hC
      hρ_d hρd_lt hK_dom m hs

/-- Equivalence between `IsPosiIDStopping` and `IsPosiIDStoppingUpTo` at the horizon-$m$ truncated
optimizer. -/
theorem isPosiIDStopping_optSolTrunc_iff_upTo {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ} (ha_min : 0 < a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hC : 0 ≤ C)
    (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ) (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t))
    (m : ℕ) :
    IsPosiIDStopping (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
        ⇑(augSnd (optSolTrunc H D ρ a_min lam m))) ↔
      IsPosiIDStoppingUpTo (m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d)
        (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
          ⇑(augSnd (optSolTrunc H D ρ a_min lam m))) := by
  rw [isPosiIDStopping_iff, isPosiIDStoppingUpTo_iff]
  exact nonneg_forall_iff_nonneg_lt_m0Bound hKH D ha_min hlam hDom hFin hC hρ_d hρd_lt hK_dom m

end Papers.arxiv_2111_00407
