module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo, "A mathematical justification for
metronomic chemotherapy in oncology", arXiv:2110.07250 (2021-10-14),
https://arxiv.org/abs/2110.07250. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Distribution.Leibniz
import TauCeti.Analysis.Distribution.Constancy.Line
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Pharmacokinetics and Emax Integral for Metronomic Chemotherapy

This module formalizes the pharmacokinetic (PK) Cauchy problem, its explicit piecewise
exponential representation and Laplace-transform derivation, the $L^\infty(0, T)$ regularity of
the Emax pharmacodynamic (PD) therapy level, the exact closed-form integral of the Emax effect,
and the sharp exponential approximation under the short half-life hypothesis.

## Main declarations

- `Papers.arxiv_2110_07250.emaxEffect`: the Emax pharmacodynamic response
  $k_1 c / (k_2 + c)$.
- `Papers.arxiv_2110_07250.pkPulse`, `Papers.arxiv_2110_07250.pkConcentration`,
  `Papers.arxiv_2110_07250.pkExtTime`: single-dose exponential decay pulse, multi-dose drug
  concentration $c(t)$, and extended dosage times with $t_{N+1} = T$.
- `Papers.arxiv_2110_07250.exactObj`, `Papers.arxiv_2110_07250.approxObj`: the exact Emax
  exponential-product objective $f_1(N, d)$ and its short half-life approximation
  $\hat{f}_1(N, d) = \prod_i (d_i / \tilde{k}_2 + 1)$.
- `Papers.arxiv_2110_07250.pkConcentration_eq_zero_of_forall_lt`,
  `Papers.arxiv_2110_07250.pkConcentration_eq_zero_of_lt`,
  `pkConcentration_eq_sum_of_mem_Ico`: explicit piecewise formula for $c(t)$.
- `Papers.arxiv_2110_07250.lineDerivOp_ofFun_pkPulse`,
  `Papers.arxiv_2110_07250.lineDerivOp_ofFun_pkConcentration`,
  `Papers.arxiv_2110_07250.eq_ofFun_pkConcentration_of_distributional_pkCauchy`,
  `Papers.arxiv_2110_07250.existsUnique_distributional_pkCauchy`: existence and uniqueness of the
  distributional PK Cauchy problem in $\mathcal{D}'(\mathbb{R}, \mathbb{R})$.
- `Papers.arxiv_2110_07250.integral_pkPulse_mul_exp_Ioi`,
  `Papers.arxiv_2110_07250.integral_pkConcentration_mul_exp_Ioi`: Laplace transform identities on
  $(0, \infty)$.
- `Papers.arxiv_2110_07250.memLp_pkConcentration_top`,
  `Papers.arxiv_2110_07250.memLp_emaxEffect_pkConcentration_top`,
  `Papers.arxiv_2110_07250.intervalIntegrable_emaxEffect_pkConcentration`: $L^\infty(0, T)$
  regularity and interval integrability.
- `Papers.arxiv_2110_07250.exactObj_pos`, `Papers.arxiv_2110_07250.exactObj_eq_split_form`,
  `Papers.arxiv_2110_07250.integral_emaxEffect_pkConcentration`: exact Emax integral formula.
- `Papers.arxiv_2110_07250.exactObj_le_approxObj`, `Papers.arxiv_2110_07250.exactObj_lt_approxObj`,
  `Papers.arxiv_2110_07250.approxObj_div_le_exactObj`,
  `Papers.arxiv_2110_07250.tendsto_exactObj_atTop`: upper bound, strict inequality, quantitative
  lower bound, and $\lambda \to \infty$ convergence of $f_1(N, d)$ to $\hat{f}_1(N, d)$.

## Source correspondence

Formalization of Section 1 (`\eqref{fEMAX}`, `\eqref{pCauchy}`), Section 2 (Proposition 1
`\eqref{c(t)}`, Lemma 1 `\label{intrhoEmax}` `\eqref{intrhoEm}`), and Section 2.1 (`\eqref{P1E}`,
`\eqref{MH}`, `\eqref{aproxbiglambda}`, `\eqref{hatP1E}`) of Luis A. Fernández, Cecilia Pola, and
Judith Sáinz-Pardo, *A mathematical justification for metronomic chemotherapy in oncology*,
`arXiv:2110.07250` (2021-10-14).

## Formalization Notes

None.
-/

@[expose] public section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace Papers.arxiv_2110_07250

/-! ### Definitions and Basic Evaluation API -/

section Definitions

/-- The classic Emax pharmacodynamic effect $\rho(c) = k_1 c / (k_2 + c)$. -/
noncomputable def emaxEffect (k₁ k₂ c : ℝ) : ℝ :=
  k₁ * c / (k₂ + c)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.emaxEffect`. -/
theorem emaxEffect_def (k₁ k₂ c : ℝ) :
    emaxEffect k₁ k₂ c = k₁ * c / (k₂ + c) :=
  rfl

@[simp]
theorem emaxEffect_zero_right (k₁ k₂ : ℝ) : emaxEffect k₁ k₂ 0 = 0 := by
  simp [emaxEffect_def]

@[simp]
theorem emaxEffect_zero_left (k₂ c : ℝ) : emaxEffect 0 k₂ c = 0 := by
  simp [emaxEffect_def]

/-- Single-dose exponential pharmacokinetic pulse
$g_{t_0}(t) = \mathbf{1}_{t_0 \le t} e^{-\lambda (t - t_0)}$. -/
noncomputable def pkPulse (lam t₀ t : ℝ) : ℝ :=
  if t₀ ≤ t then Real.exp (-lam * (t - t₀)) else 0

/-- Definitional unfolding of `Papers.arxiv_2110_07250.pkPulse`. -/
theorem pkPulse_def (lam t₀ t : ℝ) :
    pkPulse lam t₀ t = if t₀ ≤ t then Real.exp (-lam * (t - t₀)) else 0 :=
  rfl

@[simp]
theorem pkPulse_self (lam t₀ : ℝ) : pkPulse lam t₀ t₀ = 1 := by
  simp [pkPulse_def]

@[simp]
theorem pkPulse_of_le {lam t₀ t : ℝ} (h : t₀ ≤ t) :
    pkPulse lam t₀ t = Real.exp (-lam * (t - t₀)) := by
  simp [pkPulse_def, h]

@[simp]
theorem pkPulse_of_lt {lam t₀ t : ℝ} (h : t < t₀) : pkPulse lam t₀ t = 0 := by
  simp [pkPulse_def, h.not_ge]

/-- Nonnegativity of the pharmacokinetic pulse `pkPulse`. -/
theorem pkPulse_nonneg (lam t₀ t : ℝ) : 0 ≤ pkPulse lam t₀ t := by
  rw [pkPulse_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Multi-dose drug concentration $c(s) = \sum_{i} \sigma d_i g_{t_i}(s)$. -/
noncomputable def pkConcentration {N : ℕ} (σ lam : ℝ) (t d : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin N, σ * d i * pkPulse lam (t i) s

/-- Definitional unfolding of `Papers.arxiv_2110_07250.pkConcentration`. -/
theorem pkConcentration_def {N : ℕ} (σ lam : ℝ) (t d : Fin N → ℝ) (s : ℝ) :
    pkConcentration σ lam t d s = ∑ i : Fin N, σ * d i * pkPulse lam (t i) s :=
  rfl

@[simp]
theorem pkConcentration_zero_left {N : ℕ} (lam : ℝ) (t d : Fin N → ℝ) (s : ℝ) :
    pkConcentration 0 lam t d s = 0 := by
  simp [pkConcentration_def]

@[simp]
theorem pkConcentration_d_zero {N : ℕ} (σ lam : ℝ) (t : Fin N → ℝ) (s : ℝ) :
    pkConcentration σ lam t 0 s = 0 := by
  simp [pkConcentration_def]

@[simp]
theorem pkConcentration_zero_len (σ lam : ℝ) (t d : Fin 0 → ℝ) (s : ℝ) :
    pkConcentration σ lam t d s = 0 := by
  simp [pkConcentration_def]

/-- Extended dosage times $t_1, \dots, t_N, t_{N+1}$ with $t_{N+1} = T$. -/
def pkExtTime {N : ℕ} (t : Fin N → ℝ) (T : ℝ) (i : Fin (N + 1)) : ℝ :=
  Fin.lastCases T t i

/-- Definitional unfolding of `Papers.arxiv_2110_07250.pkExtTime`. -/
theorem pkExtTime_def {N : ℕ} (t : Fin N → ℝ) (T : ℝ) (i : Fin (N + 1)) :
    pkExtTime t T i = Fin.lastCases T t i :=
  rfl

@[simp]
theorem pkExtTime_castSucc {N : ℕ} (t : Fin N → ℝ) (T : ℝ) (i : Fin N) :
    pkExtTime t T i.castSucc = t i := by
  simp [pkExtTime_def]

@[simp]
theorem pkExtTime_last {N : ℕ} (t : Fin N → ℝ) (T : ℝ) :
    pkExtTime t T (Fin.last N) = T := by
  simp [pkExtTime_def]

/-- Exact objective $f_1(N, d)$ appearing in the exponential of the Emax integral. -/
noncomputable def exactObj {N : ℕ} (lam k₂Tilde : ℝ) (t : Fin N → ℝ) (T : ℝ)
    (d : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N,
    ((∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - t i))) + k₂Tilde)) /
  (∏ i : Fin N,
    ((∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) +
      k₂Tilde))

/-- Definitional unfolding of `Papers.arxiv_2110_07250.exactObj`. -/
theorem exactObj_def {N : ℕ} (lam k₂Tilde : ℝ) (t : Fin N → ℝ) (T : ℝ) (d : Fin N → ℝ) :
    exactObj lam k₂Tilde t T d =
      (∏ i : Fin N,
        ((∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - t i))) + k₂Tilde)) /
      (∏ i : Fin N,
        ((∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) +
          k₂Tilde)) :=
  rfl

@[simp]
theorem exactObj_zero_len (lam k₂Tilde : ℝ) (t : Fin 0 → ℝ) (T : ℝ) (d : Fin 0 → ℝ) :
    exactObj lam k₂Tilde t T d = 1 := by
  simp [exactObj_def]

@[simp]
theorem exactObj_d_zero {N : ℕ} (lam : ℝ) {k₂Tilde : ℝ} (hk : k₂Tilde ≠ 0)
    (t : Fin N → ℝ) (T : ℝ) : exactObj lam k₂Tilde t T 0 = 1 := by
  simp [exactObj_def, div_self (pow_ne_zero N hk)]

/-- Short half-life approximate objective $\hat{f}_1(N, d) = \prod_{i} (d_i / \tilde{k}_2 + 1)$. -/
noncomputable def approxObj {N : ℕ} (k₂Tilde : ℝ) (d : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, (d i / k₂Tilde + 1)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.approxObj`. -/
theorem approxObj_def {N : ℕ} (k₂Tilde : ℝ) (d : Fin N → ℝ) :
    approxObj k₂Tilde d = ∏ i : Fin N, (d i / k₂Tilde + 1) :=
  rfl

@[simp]
theorem approxObj_zero_len (k₂Tilde : ℝ) (d : Fin 0 → ℝ) : approxObj k₂Tilde d = 1 := by
  simp [approxObj_def]

@[simp]
theorem approxObj_d_zero {N : ℕ} (k₂Tilde : ℝ) : approxObj k₂Tilde (0 : Fin N → ℝ) = 1 := by
  simp [approxObj_def]

end Definitions

/-! ### Piecewise Representation of Drug Concentration -/

section Piecewise

/-- Before all dosage times, the drug concentration vanishes identically. -/
theorem pkConcentration_eq_zero_of_forall_lt {N : ℕ} (σ lam : ℝ) (t d : Fin N → ℝ)
    {s : ℝ} (hs : ∀ i : Fin N, s < t i) :
    pkConcentration σ lam t d s = 0 := by
  rw [pkConcentration_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [pkPulse_of_lt (hs i)]

/-- For strictly increasing dosage times with $N > 0$, the concentration vanishes before $t_0$. -/
theorem pkConcentration_eq_zero_of_lt {N : ℕ} (σ lam : ℝ) {t : Fin N → ℝ}
    (ht : StrictMono t) (d : Fin N → ℝ) (hN : 0 < N) {s : ℝ} (hs : s < t ⟨0, hN⟩) :
    pkConcentration σ lam t d s = 0 :=
  pkConcentration_eq_zero_of_forall_lt σ lam t d fun i ↦
    hs.trans_le (ht.monotone (Fin.le_def.mpr (Nat.zero_le i.1)))

/-- Explicit piecewise formula for $c(s)$ on each interval $[t_i, t_{i+1})$. -/
theorem pkConcentration_eq_sum_of_mem_Ico {N : ℕ} (σ lam : ℝ) {t : Fin N → ℝ}
    (ht : StrictMono t) (d : Fin N → ℝ) (T : ℝ) (i : Fin N) {s : ℝ}
    (hs : s ∈ Ico (t i) (pkExtTime t T i.succ)) :
    pkConcentration σ lam t d s =
      σ * Real.exp (-lam * s) * ∑ j : Fin N with j ≤ i, Real.exp (lam * t j) * d j := by
  rw [pkConcentration_def]
  have hterm : ∀ j : Fin N,
      σ * d j * pkPulse lam (t j) s =
        if j ≤ i then σ * Real.exp (-lam * s) * (Real.exp (lam * t j) * d j) else 0 := by
    intro j
    split_ifs with hji
    · have htj : t j ≤ s := (ht.monotone hji).trans hs.1
      rw [pkPulse_of_le htj]
      have hexp : Real.exp (-lam * (s - t j)) = Real.exp (-lam * s) * Real.exp (lam * t j) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    · have hij : i < j := lt_of_not_ge hji
      have hij_succ : i.val + 1 < N := Nat.lt_of_le_of_lt hij j.2
      have hsucc : i.succ = (⟨i.val + 1, hij_succ⟩ : Fin N).castSucc := by
        ext
        simp
      have hsj : s < t j := by
        have hlt : s < pkExtTime t T i.succ := hs.2
        rw [hsucc, pkExtTime_castSucc] at hlt
        exact hlt.trans_le (ht.monotone (Fin.le_def.mpr hij))
      rw [pkPulse_of_lt hsj, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter, Finset.mul_sum]

/-- Nonnegativity of `pkConcentration` when $\sigma \ge 0$ and all doses $d_i \ge 0$. -/
theorem pkConcentration_nonneg {N : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (lam : ℝ) (t : Fin N → ℝ)
    {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    0 ≤ pkConcentration σ lam t d s := by
  rw [pkConcentration_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg hσ (hd i)) (pkPulse_nonneg lam (t i) s)

end Piecewise

/-! ### Distributional Pharmacokinetic Cauchy Problem -/

section DistributionalCauchy

/-- A single pharmacokinetic pulse `pkPulse lam t₀` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_pkPulse (lam t₀ : ℝ) : LocallyIntegrable (pkPulse lam t₀) volume := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-lam * (s - t₀))) := by fun_prop
  have hind : pkPulse lam t₀ = (Ici t₀).indicator (fun s : ℝ ↦ Real.exp (-lam * (s - t₀))) := by
    ext s
    by_cases h : t₀ ≤ s <;> simp [pkPulse_def, h]
  rw [hind]
  exact hcont.locallyIntegrable.indicator measurableSet_Ici

/-- Multi-dose concentration `pkConcentration σ lam t d` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_pkConcentration {N : ℕ} (σ lam : ℝ) (t d : Fin N → ℝ) :
    LocallyIntegrable (pkConcentration σ lam t d) volume := by
  have hfun : pkConcentration σ lam t d =
      fun s ↦ ∑ i : Fin N, ((σ * d i) • pkPulse lam (t i)) s := by
    ext s
    simp [pkConcentration_def, smul_eq_mul]
  rw [hfun]
  exact locallyIntegrable_finsetSum _ fun i _ ↦
    LocallyIntegrable.smul (locallyIntegrable_pkPulse lam (t i)) (σ * d i)

/-- Distributional derivative of a single pharmacokinetic pulse in
$\mathcal{D}'(\mathbb{R}, \mathbb{R})$: $\partial_1 g_{t_0} = -\lambda g_{t_0} + \delta_{t_0}$. -/
theorem lineDerivOp_ofFun_pkPulse (lam t₀ : ℝ) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) (pkPulse lam t₀) volume ⊤) =
      (-lam) • Distribution.ofFun (⊤ : Opens ℝ) (pkPulse lam t₀) volume ⊤ +
        Distribution.delta t₀ := by
  have hloc : LocallyIntegrableOn (pkPulse lam t₀) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_pkPulse lam t₀).locallyIntegrableOn _
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hloc,
    add_apply, smul_apply, Distribution.ofFun_apply hloc, Distribution.delta_apply]
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max t₀ r + 1
  have ht₀R : t₀ ≤ R := le_trans (le_max_left t₀ r) (by linarith)
  have hφR : φ R = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    have hrR : r < R := (le_max_right t₀ r).trans_lt (by linarith)
    linarith [le_abs_self R]
  have hzero_outside : ∀ {ψ : 𝓓((⊤ : Opens ℝ), ℝ)}, tsupport ψ ⊆ tsupport φ →
      ∀ x ∉ Icc t₀ R, (ψ x • pkPulse lam t₀ x) = 0 := by
    intro ψ hψ x hx
    rcases not_and_or.mp hx with hlt | hgt
    · have hxlt : x < t₀ := lt_of_not_ge hlt
      simp [pkPulse_of_lt hxlt]
    · have hxgt : R < x := lt_of_not_ge hgt
      have hx_not_mem : x ∉ tsupport ψ := by
        intro hmem
        have hball := hr (hψ hmem)
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
        have hrR : r < R := (le_max_right t₀ r).trans_lt (by linarith)
        linarith [le_abs_self x]
      simp [image_eq_zero_of_notMem_tsupport hx_not_mem]
  have hL : (∫ x, (∂_{(1 : ℝ)} φ) x • pkPulse lam t₀ x) =
      ∫ x in t₀..R, deriv (φ : ℝ → ℝ) x * Real.exp (-lam * (x - t₀)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (hzero_outside (TestFunction.tsupport_lineDerivOp_subset φ 1)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₀R]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le ht₀R] at hx
    rw [TestFunction.lineDerivOp_one_apply_eq_deriv, smul_eq_mul, pkPulse_of_le hx.1.le]
  have hR_int : (∫ x, φ x • pkPulse lam t₀ x) =
      ∫ x in t₀..R, φ x * Real.exp (-lam * (x - t₀)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero_outside subset_rfl),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₀R]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le ht₀R] at hx
    rw [smul_eq_mul, pkPulse_of_le hx.1.le]
  have hu : ∀ x ∈ uIcc t₀ R, HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x := fun x _ ↦
    (φ.contDiff.differentiable (by simp) x).hasDerivAt
  have hv : ∀ x ∈ uIcc t₀ R,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * (y - t₀)))
        (-lam * Real.exp (-lam * (x - t₀))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ -lam * (y - t₀)) (-lam) x := by
      simpa using ((hasDerivAt_id x).sub_const t₀).const_mul (-lam)
    simpa [mul_comm] using hlin.exp
  have hu' : IntervalIntegrable (deriv (φ : ℝ → ℝ)) volume t₀ R :=
    (φ.contDiff.continuous_deriv (by simp)).intervalIntegrable t₀ R
  have hv' : IntervalIntegrable (fun x ↦ -lam * Real.exp (-lam * (x - t₀))) volume t₀ R :=
    (by fun_prop : Continuous fun x : ℝ ↦ -lam * Real.exp (-lam * (x - t₀))).intervalIntegrable
      t₀ R
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hmul : (∫ x in t₀..R, φ x * (-lam * Real.exp (-lam * (x - t₀)))) =
      (-lam) * ∫ x in t₀..R, φ x * Real.exp (-lam * (x - t₀)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hL, hR_int, smul_eq_mul]
  rw [show (∫ x in t₀..R, deriv (φ : ℝ → ℝ) x * Real.exp (-lam * (x - t₀))) =
      (φ R * Real.exp (-lam * (R - t₀)) - φ t₀ * Real.exp (-lam * (t₀ - t₀))) -
        ∫ x in t₀..R, φ x * (-lam * Real.exp (-lam * (x - t₀))) by
    linarith [hibp]]
  rw [hφR, zero_mul, sub_self, mul_zero, Real.exp_zero, mul_one, hmul]
  ring

/-- The regular distribution associated to `pkConcentration` solves the distributional PK ODE. -/
theorem lineDerivOp_ofFun_pkConcentration {N : ℕ} (σ lam : ℝ) (t d : Fin N → ℝ) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤) =
      (-lam) • Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤ +
        ∑ i : Fin N, (σ * d i) • (Distribution.delta (t i) : 𝓓'((⊤ : Opens ℝ), ℝ)) := by
  have hofFun : Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤ =
      ∑ i : Fin N, (σ * d i) •
        Distribution.ofFun (⊤ : Opens ℝ) (pkPulse lam (t i)) volume ⊤ := by
    ext φ
    have hloc_c : LocallyIntegrableOn (pkConcentration σ lam t d) (⊤ : Opens ℝ) volume :=
      (locallyIntegrable_pkConcentration σ lam t d).locallyIntegrableOn _
    have hloc_p : ∀ i : Fin N, LocallyIntegrableOn (pkPulse lam (t i)) (⊤ : Opens ℝ) volume :=
      fun i ↦ (locallyIntegrable_pkPulse lam (t i)).locallyIntegrableOn _
    rw [Distribution.ofFun_apply hloc_c, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [smul_apply, Distribution.ofFun_apply (hloc_p _), smul_eq_mul]
    have hint : ∀ i : Fin N, Integrable (fun x ↦ φ x * pkPulse lam (t i) x) volume := fun i ↦ by
      simpa [smul_eq_mul] using φ.integrable_smul (hloc_p i)
    have hsum_eq : (fun x ↦ φ x * pkConcentration σ lam t d x) =
        fun x ↦ ∑ i : Fin N, σ * d i * (φ x * pkPulse lam (t i) x) := by
      ext x
      rw [pkConcentration_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum_eq, integral_finsetSum _ fun i _ ↦ (hint i).const_mul (σ * d i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
  rw [hofFun, LineDeriv.lineDerivOp_sum]
  simp_rw [LineDeriv.lineDerivOp_smul, lineDerivOp_ofFun_pkPulse, smul_add,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact smul_comm _ _ _

/-- When all dosage times satisfy $0 \le t_i$, `pkConcentration` vanishes as a distribution on
$(-\infty, 0)$, modeling $c(0^-) = 0$. -/
theorem ofFun_pkConcentration_apply_eq_zero_of_tsupport_subset_Iio {N : ℕ} (σ lam : ℝ)
    {t : Fin N → ℝ} (ht0 : ∀ i : Fin N, 0 ≤ t i) (d : Fin N → ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Iio 0) :
    Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤ φ = 0 := by
  have hloc : LocallyIntegrableOn (pkConcentration σ lam t d) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_pkConcentration σ lam t d).locallyIntegrableOn _
  rw [Distribution.ofFun_apply hloc]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Pi.zero_apply]
  by_cases hx : x < 0
  · rw [pkConcentration_eq_zero_of_forall_lt σ lam t d fun i ↦ hx.trans_le (ht0 i), smul_zero]
  · have hx_not : x ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ hx (hφ hmem)
    rw [image_eq_zero_of_notMem_tsupport hx_not, zero_smul]

private lemma smulLeftCLM_congr {g₁ g₂ : ℝ → ℝ} (h : g₁ = g₂) (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁)
    (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) (w : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    Distribution.smulLeftCLM hg₁ w = Distribution.smulLeftCLM hg₂ w := by
  subst h
  rfl

/-- Uniqueness for the distributional PK Cauchy problem: any distribution vanishing on
$(-\infty, 0)$ and solving the distributional PK ODE equals
`Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤`. -/
theorem eq_ofFun_pkConcentration_of_distributional_pkCauchy {N : ℕ} (σ lam : ℝ)
    {t : Fin N → ℝ} (ht0 : ∀ i : Fin N, 0 ≤ t i) (d : Fin N → ℝ)
    {u : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (hinit : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ Iio 0 → u φ = 0)
    (hode : ∂_{(1 : ℝ)} u = (-lam) • u +
      ∑ i : Fin N, (σ * d i) • (Distribution.delta (t i) : 𝓓'((⊤ : Opens ℝ), ℝ))) :
    u = Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤ := by
  let u₀ : 𝓓'((⊤ : Opens ℝ), ℝ) :=
    Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤
  let w : 𝓓'((⊤ : Opens ℝ), ℝ) := u - u₀
  have hw_init : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ Iio 0 → w φ = 0 := by
    intro φ hφ
    rw [sub_apply, hinit φ hφ,
      ofFun_pkConcentration_apply_eq_zero_of_tsupport_subset_Iio σ lam ht0 d hφ, sub_zero]
  have hw_ode : ∂_{(1 : ℝ)} w = (-lam) • w := by
    have h1 : ∂_{(1 : ℝ)} u - ∂_{(1 : ℝ)} u₀ = (-lam) • (u - u₀) := by
      rw [hode, lineDerivOp_ofFun_pkConcentration, smul_sub]
      abel
    simp only [Distribution.lineDerivOp_eq_lineDerivCLM] at h1 ⊢
    simpa [w, map_sub] using h1
  let g : ℝ → ℝ := fun x ↦ Real.exp (lam * x)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  let T : 𝓓'((⊤ : Opens ℝ), ℝ) := Distribution.smulLeftCLM hg w
  have hg_deriv : Distribution.lineDerivFun (1 : ℝ) g = lam • g := by
    ext x
    rw [Distribution.lineDerivFun_one_eq_deriv, Pi.smul_apply, smul_eq_mul]
    have hd : HasDerivAt g (lam * g x) x := by
      simpa [g, mul_comm] using ((hasDerivAt_id x).const_mul lam).exp
    exact hd.deriv
  have hT_deriv : ∂_{(1 : ℝ)} T = 0 := by
    rw [show T = Distribution.smulLeftCLM hg w from rfl,
      Distribution.lineDerivOp_smulLeftCLM hg w 1]
    have hsmul_deriv : Distribution.smulLeftCLM (hg.lineDerivFun 1) w = lam • T := by
      rw [smulLeftCLM_congr hg_deriv (hg.lineDerivFun 1) (hg.const_smul lam) w,
        Distribution.smulLeftCLM_smul lam hg w]
    rw [hsmul_deriv, hw_ode, map_smul]
    change lam • T + (-lam) • T = 0
    rw [← add_smul, add_neg_cancel, zero_smul]
  obtain ⟨C, hC, -⟩ :=
    Distribution.existsUnique_eq_ofFun_const_of_lineDerivOp_eq_zero T isConnected_univ hT_deriv
  obtain ⟨η, hη_supp, -, hη_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (μ := volume) (n := ⊤) (Ω := (⊤ : Opens ℝ))
      (U := Iio (0 : ℝ)) isOpen_Iio ⟨(-1 : ℝ), mem_Iio.mpr (by norm_num)⟩ (subset_univ _)
  have hC_zero : C = 0 := by
    have hTη_const : T η = C := by
      rw [hC, Distribution.ofFun_apply (locallyIntegrableOn_const C)]
      simp [smul_eq_mul, integral_mul_const, hη_int]
    have hTη_zero : T η = 0 := by
      rw [show T = Distribution.smulLeftCLM hg w from rfl, Distribution.smulLeftCLM_apply]
      exact hw_init _ ((TestFunction.tsupport_smulLeftCLM_subset hg η).trans
        (inter_subset_right.trans hη_supp))
    exact hTη_const.symm.trans hTη_zero
  have hT_zero : T = 0 := by
    rw [hC, hC_zero]
    exact Distribution.ofFun_zero
  let h : ℝ → ℝ := fun x ↦ Real.exp (-lam * x)
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hw_zero : w = 0 := by
    have hprod : h * g = (1 : ℝ → ℝ) := by
      ext x
      simp only [Pi.mul_apply, Pi.one_apply, h, g, ← Real.exp_add]
      simp
    have h1 : Distribution.smulLeftCLM hh T = w := by
      rw [show T = Distribution.smulLeftCLM hg w from rfl,
        Distribution.smulLeftCLM_smulLeftCLM hh hg w,
        smulLeftCLM_congr hprod (hh.mul hg) (contDiff_const (c := (1 : ℝ))) w,
        Distribution.smulLeftCLM_one]
    rw [hT_zero, map_zero] at h1
    exact h1.symm
  exact sub_eq_zero.mp hw_zero

/-- Existence and uniqueness for the distributional pharmacokinetic Cauchy problem
`c'(t) = -lam * c(t) + ∑ i, σ * d_i * δ(t - t_i)` with causal initial condition
`c = 0` on `(-∞, 0)`. -/
theorem existsUnique_distributional_pkCauchy {N : ℕ} (σ lam : ℝ) {t : Fin N → ℝ}
    (ht0 : ∀ i : Fin N, 0 ≤ t i) (d : Fin N → ℝ) :
    ∃! u : 𝓓'((⊤ : Opens ℝ), ℝ),
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ Iio 0 → u φ = 0) ∧
        ∂_{(1 : ℝ)} u = (-lam) • u +
          ∑ i : Fin N, (σ * d i) • (Distribution.delta (t i) : 𝓓'((⊤ : Opens ℝ), ℝ)) := by
  refine ⟨Distribution.ofFun (⊤ : Opens ℝ) (pkConcentration σ lam t d) volume ⊤,
    ⟨fun φ hφ ↦ ofFun_pkConcentration_apply_eq_zero_of_tsupport_subset_Iio σ lam ht0 d hφ,
      lineDerivOp_ofFun_pkConcentration σ lam t d⟩,
    fun u ⟨hinit, hode⟩ ↦
      eq_ofFun_pkConcentration_of_distributional_pkCauchy σ lam ht0 d hinit hode⟩

end DistributionalCauchy

/-! ### Laplace Transform Identities -/

section Laplace

/-- Integrability of `pkPulse lam t₀ t * Real.exp (-s * t)` on `(0, ∞)` for `0 < s + lam`. -/
theorem integrableOn_pkPulse_mul_exp_Ioi {lam t₀ s : ℝ} (hsl : 0 < s + lam) :
    IntegrableOn (fun u : ℝ ↦ pkPulse lam t₀ u * Real.exp (-s * u)) (Ioi 0) := by
  have hint_all : IntegrableOn (fun u : ℝ ↦ Real.exp (lam * t₀) * Real.exp (-(s + lam) * u))
      (Ioi (max 0 t₀)) :=
    (integrableOn_exp_mul_Ioi (a := -(s + lam)) (by linarith) (max 0 t₀)).const_mul _
  have hcongr : IntegrableOn (fun u : ℝ ↦ pkPulse lam t₀ u * Real.exp (-s * u))
      (Ioi (max 0 t₀)) := by
    refine hint_all.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have htu : t₀ ≤ u := (le_max_right 0 t₀).trans (le_of_lt hu)
    rw [pkPulse_of_le htu]
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 (max 0 t₀) ∪ Ioi (max 0 t₀) := fun u hu ↦ by
    rcases le_or_gt u (max 0 t₀) with hle | hgt
    · exact Or.inl ⟨hu, hle⟩
    · exact Or.inr hgt
  refine (IntegrableOn.union ?_ hcongr).mono_set hsplit
  have hbd : ∀ u ∈ Icc 0 (max 0 t₀),
      ‖pkPulse lam t₀ u * Real.exp (-s * u)‖ ≤
        Real.exp (|lam| * max 0 (max 0 t₀ - t₀)) * Real.exp (|s| * max 0 t₀) := by
    intro u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pkPulse_nonneg lam t₀ u),
      abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
    · rw [pkPulse_def]
      split_ifs with htu
      · refine Real.exp_le_exp.mpr ?_
        have h1 : -lam * (u - t₀) ≤ |lam| * (u - t₀) :=
          mul_le_mul_of_nonneg_right (neg_le_abs lam) (sub_nonneg.mpr htu)
        have h2 : |lam| * (u - t₀) ≤ |lam| * max 0 (max 0 t₀ - t₀) :=
          mul_le_mul_of_nonneg_left ((sub_le_sub_right hu.2 t₀).trans (le_max_right _ _))
            (abs_nonneg lam)
        exact h1.trans h2
      · exact (Real.exp_pos _).le
    · calc -s * u ≤ |s| * u := mul_le_mul_of_nonneg_right (neg_le_abs s) hu.1
        _ ≤ |s| * max 0 t₀ := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg s)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ pkPulse lam t₀ u * Real.exp (-s * u))
      (volume.restrict (Ioc 0 (max 0 t₀))) := by
    have hm1 : Measurable (pkPulse lam t₀) := by
      have hind : pkPulse lam t₀ =
          (Ici t₀).indicator (fun u : ℝ ↦ Real.exp (-lam * (u - t₀))) := by
        ext u
        by_cases h : t₀ ≤ u <;> simp [pkPulse_def, h]
      rw [hind]
      exact (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-lam * (u - t₀))).measurable.indicator
        measurableSet_Ici
    exact (hm1.mul (by fun_prop)).aestronglyMeasurable
  exact IntegrableOn.of_bound measure_Ioc_lt_top hmeas _
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hbd u (Ioc_subset_Icc_self hu))

/-- Laplace transform of a single pharmacokinetic pulse:
$\int_0^\infty g_{t_0}(t) e^{-s t}\,dt = e^{-s t_0} / (s + \lambda)$ for $t_0 \ge 0$ and
$s + \lambda > 0$. -/
theorem integral_pkPulse_mul_exp_Ioi {lam t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hsl : 0 < s + lam) :
    ∫ u in Ioi (0 : ℝ), pkPulse lam t₀ u * Real.exp (-s * u) = Real.exp (-s * t₀) / (s + lam) := by
  have hind : (fun u : ℝ ↦ pkPulse lam t₀ u * Real.exp (-s * u)) =ᵐ[volume.restrict (Ioi 0)]
      (Ioi t₀).indicator (fun u : ℝ ↦ Real.exp (lam * t₀) * Real.exp (-(s + lam) * u)) := by
    have hne : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ≠ t₀ := by
      rw [ae_iff]
      have hsub : {u : ℝ | ¬u ≠ t₀} = {t₀} := by ext; simp
      rw [hsub]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton t₀))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with u _ hne_u
    rcases lt_or_gt_of_ne hne_u with hlt | hgt
    · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le), pkPulse_of_lt hlt, zero_mul]
    · rw [Set.indicator_of_mem hgt, pkPulse_of_le hgt.le, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
  rw [integral_congr_ae hind, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right ht₀, integral_const_mul,
    integral_exp_mul_Ioi (a := -(s + lam)) (by linarith) t₀]
  have hsl_ne : s + lam ≠ 0 := hsl.ne'
  have hexp_eq : Real.exp (lam * t₀) * Real.exp (-(s + lam) * t₀) = Real.exp (-s * t₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (lam * t₀) * (-Real.exp (-(s + lam) * t₀) / -(s + lam))
      = (Real.exp (lam * t₀) * Real.exp (-(s + lam) * t₀)) / (s + lam) := by
        field_simp [hsl_ne]
    _ = Real.exp (-s * t₀) / (s + lam) := by rw [hexp_eq]

/-- Laplace transform of the multi-dose concentration:
$\int_0^\infty c(t) e^{-s t}\,dt = \sum_{i} \sigma d_i e^{-s t_i} / (s + \lambda)$ for
$t_i \ge 0$ and $s + \lambda > 0$. -/
theorem integral_pkConcentration_mul_exp_Ioi {N : ℕ} (σ lam : ℝ) {t : Fin N → ℝ}
    (ht : ∀ i, 0 ≤ t i) (d : Fin N → ℝ) {s : ℝ} (hsl : 0 < s + lam) :
    ∫ u in Ioi (0 : ℝ), pkConcentration σ lam t d u * Real.exp (-s * u) =
      ∑ i : Fin N, σ * d i * (Real.exp (-s * t i) / (s + lam)) := by
  have heq : (fun u : ℝ ↦ pkConcentration σ lam t d u * Real.exp (-s * u)) =
      fun u ↦ ∑ i : Fin N, σ * d i * (pkPulse lam (t i) u * Real.exp (-s * u)) := by
    ext u
    simp [pkConcentration_def, Finset.sum_mul, mul_assoc]
  rw [heq, integral_finsetSum _ fun i _ ↦ (integrableOn_pkPulse_mul_exp_Ioi hsl).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_pkPulse_mul_exp_Ioi (ht i) hsl]

end Laplace

/-! ### $L^\infty(0, T)$ Regularity Bridge -/

section Regularity

private lemma norm_emaxEffect_pkConcentration_le {N : ℕ} (k₁ : ℝ) {k₂ σ : ℝ}
    (hk₂ : 0 < k₂) (hσ : 0 ≤ σ) (lam : ℝ) (t : Fin N → ℝ) {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    ‖emaxEffect k₁ k₂ (pkConcentration σ lam t d s)‖ ≤ |k₁| := by
  have hc_nonneg : 0 ≤ pkConcentration σ lam t d s := pkConcentration_nonneg hσ lam t hd s
  have hden_pos : 0 < k₂ + pkConcentration σ lam t d s := by linarith
  have hdiv_nonneg : 0 ≤ pkConcentration σ lam t d s / (k₂ + pkConcentration σ lam t d s) :=
    div_nonneg hc_nonneg hden_pos.le
  have hdiv_le_one : pkConcentration σ lam t d s / (k₂ + pkConcentration σ lam t d s) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  rw [emaxEffect_def, Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_nonneg hdiv_nonneg]
  exact mul_le_of_le_one_right (abs_nonneg k₁) hdiv_le_one

private lemma measurable_pkConcentration {N : ℕ} (σ lam : ℝ) (t d : Fin N → ℝ) :
    Measurable (pkConcentration σ lam t d) := by
  have hfun : pkConcentration σ lam t d =
      fun s ↦ ∑ i : Fin N, σ * d i * pkPulse lam (t i) s := by
    ext s
    simp [pkConcentration_def]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_
  have hind : pkPulse lam (t i) =
      (Ici (t i)).indicator (fun s : ℝ ↦ Real.exp (-lam * (s - t i))) := by
    ext s
    by_cases h : t i ≤ s <;> simp [pkPulse_def, h]
  rw [hind]
  exact (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * (s - t i))).measurable.indicator
    measurableSet_Ici

/-- The drug concentration `pkConcentration σ lam t d` belongs to $L^\infty(0, T)$. -/
theorem memLp_pkConcentration_top {N : ℕ} (σ lam : ℝ) (t d : Fin N → ℝ) (T : ℝ) :
    MeasureTheory.MemLp (pkConcentration σ lam t d) ⊤ (volume.restrict (Ioo 0 T)) := by
  let C : ℝ := ∑ i : Fin N, |σ * d i| * Real.exp (|lam| * max 0 (T - t i))
  refine MeasureTheory.memLp_top_of_bound
    (measurable_pkConcentration σ lam t d).aestronglyMeasurable
    C (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, pkConcentration_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (pkPulse_nonneg lam (t i) s)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [pkPulse_def]
  split_ifs with htis
  · refine Real.exp_le_exp.mpr ?_
    have h1 : -lam * (s - t i) ≤ |lam| * (s - t i) :=
      mul_le_mul_of_nonneg_right (neg_le_abs lam) (sub_nonneg.mpr htis)
    have h2 : |lam| * (s - t i) ≤ |lam| * max 0 (T - t i) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub_right hs.2.le (t i)).trans (le_max_right _ _))
        (abs_nonneg lam)
    exact h1.trans h2
  · exact (Real.exp_pos _).le

/-- The Emax pharmacodynamic response `s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)`
belongs to $L^\infty(0, T)$. -/
theorem memLp_emaxEffect_pkConcentration_top {N : ℕ} (k₁ : ℝ) {k₂ σ : ℝ}
    (hk₂ : 0 < k₂) (hσ : 0 ≤ σ) (lam : ℝ) (t : Fin N → ℝ) {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (T : ℝ) :
    MeasureTheory.MemLp (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)) ⊤
      (volume.restrict (Ioo 0 T)) := by
  have hm : Measurable (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)) := by
    have hm_c := measurable_pkConcentration σ lam t d
    simp_rw [emaxEffect_def]
    exact (measurable_const.mul hm_c).div (measurable_const.add hm_c)
  exact MeasureTheory.memLp_top_of_bound hm.aestronglyMeasurable |k₁|
    (ae_of_all _ fun s ↦ norm_emaxEffect_pkConcentration_le k₁ hk₂ hσ lam t hd s)

/-- Interval integrability of the Emax pharmacodynamic response on any `[a, b]`. -/
theorem intervalIntegrable_emaxEffect_pkConcentration {N : ℕ} (k₁ : ℝ) {k₂ σ : ℝ}
    (hk₂ : 0 < k₂) (hσ : 0 ≤ σ) (lam : ℝ) (t : Fin N → ℝ) {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)) volume a b := by
  have hm : Measurable (fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)) := by
    have hm_c := measurable_pkConcentration σ lam t d
    simp_rw [emaxEffect_def]
    exact (measurable_const.mul hm_c).div (measurable_const.add hm_c)
  exact (intervalIntegrable_const (c := |k₁|)).mono_fun' hm.aestronglyMeasurable
    (ae_of_all _ fun s ↦ norm_emaxEffect_pkConcentration_le k₁ hk₂ hσ lam t hd s)

end Regularity

/-! ### Exact Closed-Form Integral of the Emax Effect -/

section ExactIntegral

/-- Positivity of `exactObj` when $\tilde{k}_2 > 0$ and all doses $d_i \ge 0$. -/
theorem exactObj_pos {N : ℕ} (lam : ℝ) {k₂Tilde : ℝ} (hk₂ : 0 < k₂Tilde) (t : Fin N → ℝ)
    (T : ℝ) {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 < exactObj lam k₂Tilde t T d := by
  rw [exactObj_def]
  refine div_pos (Finset.prod_pos fun i _ ↦ ?_) (Finset.prod_pos fun i _ ↦ ?_)
  · exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (Real.exp_pos _).le) hk₂
  · exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (Real.exp_pos _).le) hk₂

/-- Explicit split form of `exactObj` separating the first factor $(d_0 + \tilde{k}_2)$ and the
diagonal $d_i$ terms from the cumulative exponential sums for $N > 0$. -/
theorem exactObj_eq_split_form {N : ℕ} (hN : 0 < N) (lam k₂Tilde : ℝ) (t : Fin N → ℝ)
    (T : ℝ) (d : Fin N → ℝ) :
    exactObj lam k₂Tilde t T d =
      (d ⟨0, hN⟩ + k₂Tilde) *
        (∏ i : Fin N with i ≠ ⟨0, hN⟩,
          ((∑ j : Fin N with j < i, d j * Real.exp (lam * (t j - t i))) + d i + k₂Tilde)) /
      (∏ i : Fin N,
        ((∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) +
          k₂Tilde)) := by
  rw [exactObj_def]
  congr 1
  let i₀ : Fin N := ⟨0, hN⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  congr 1
  · have hfilt0 : Finset.univ.filter (fun j : Fin N ↦ j ≤ i₀) = {i₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ le_antisymm hj (Fin.le_def.mpr (Nat.zero_le j.1)),
        fun hj ↦ hj ▸ le_rfl⟩
    rw [hfilt0, Finset.sum_singleton, sub_self, mul_zero, Real.exp_zero, mul_one]
  · have herase : Finset.univ.erase i₀ = Finset.univ.filter (fun i : Fin N ↦ i ≠ i₀) := by
      ext i
      simp [and_comm]
    rw [herase]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsplit : Finset.univ.filter (fun j : Fin N ↦ j ≤ i) =
        insert i (Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (eq_or_lt_of_le h).imp id id,
        fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) le_of_lt⟩
    have hnot : i ∉ Finset.univ.filter (fun j : Fin N ↦ j < i) := by simp
    rw [hsplit, Finset.sum_insert hnot, sub_self, mul_zero, Real.exp_zero, mul_one]
    ring

private lemma pkExtTime_castSucc_lt_succ {N : ℕ} {t : Fin N → ℝ} (ht_mono : StrictMono t)
    {T : ℝ} (ht_lt : ∀ i, t i < T) (i : Fin N) :
    t i < pkExtTime t T i.succ := by
  by_cases h : i.val + 1 < N
  · have hsucc : i.succ = (⟨i.val + 1, h⟩ : Fin N).castSucc := by
      ext
      simp
    rw [hsucc, pkExtTime_castSucc]
    exact ht_mono (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  · have hlast : i.succ = Fin.last N := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    rw [hlast, pkExtTime_last]
    exact ht_lt i

private lemma integral_emaxEffect_exp_interval {k₁ k₂ lam A a b : ℝ} (hk₂ : 0 < k₂)
    (hlam : lam ≠ 0) (hA : 0 ≤ A) :
    ∫ s in a..b, emaxEffect k₁ k₂ (A * Real.exp (-lam * s)) =
      (k₁ / lam) * Real.log ((A * Real.exp (-lam * a) + k₂) / (A * Real.exp (-lam * b) + k₂)) := by
  let h : ℝ → ℝ := fun s ↦ k₂ + A * Real.exp (-lam * s)
  have hh_pos : ∀ s : ℝ, 0 < h s := fun s ↦ by
    dsimp [h]
    linarith [mul_nonneg hA (Real.exp_pos (-lam * s)).le]
  let F : ℝ → ℝ := fun s ↦ -(k₁ / lam) * Real.log (h s)
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt F (emaxEffect k₁ k₂ (A * Real.exp (-lam * s))) s := fun s _ ↦ by
    have hh_deriv : HasDerivAt h (A * (-lam * Real.exp (-lam * s))) s := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * y)) (-lam * Real.exp (-lam * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-lam)).exp
      simpa [h] using (hexp.const_mul A).const_add k₂
    have hlog := (hh_deriv.log (hh_pos s).ne').const_mul (-(k₁ / lam))
    convert hlog using 1
    rw [emaxEffect_def]
    dsimp [h]
    field_simp [hlam]
  have hint :
      IntervalIntegrable (fun s ↦ emaxEffect k₁ k₂ (A * Real.exp (-lam * s))) volume a b := by
    have hcont : Continuous (fun s ↦ emaxEffect k₁ k₂ (A * Real.exp (-lam * s))) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun s ↦ (hh_pos s).ne'
    exact hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hcomm_a : h a = A * Real.exp (-lam * a) + k₂ := add_comm _ _
  have hcomm_b : h b = A * Real.exp (-lam * b) + k₂ := add_comm _ _
  calc -(k₁ / lam) * Real.log (h b) - -(k₁ / lam) * Real.log (h a)
      = (k₁ / lam) * (Real.log (h a) - Real.log (h b)) := by ring
    _ = (k₁ / lam) * Real.log (h a / h b) := by
        rw [Real.log_div (hh_pos a).ne' (hh_pos b).ne']
    _ = (k₁ / lam) *
          Real.log ((A * Real.exp (-lam * a) + k₂) / (A * Real.exp (-lam * b) + k₂)) := by
        rw [hcomm_a, hcomm_b]

/-- Closed-form logarithmic formula for the integrated Emax pharmacodynamic effect
$\int_0^T \rho(s)\,ds$ along `pkConcentration σ lam t d`. -/
theorem integral_emaxEffect_pkConcentration {N : ℕ} (k₁ : ℝ) {k₂ σ lam : ℝ}
    {t : Fin N → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_mono : StrictMono t) {T : ℝ}
    (ht_lt : ∀ i, t i < T) (hlam : lam ≠ 0) (hσ : 0 < σ) (hk₂ : 0 < k₂)
    {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∫ s in (0 : ℝ)..T, emaxEffect k₁ k₂ (pkConcentration σ lam t d s) =
      (k₁ / lam) * Real.log (exactObj lam (k₂ / σ) t T d) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pkConcentration_zero_len]
  · let f : ℝ → ℝ := fun s ↦ emaxEffect k₁ k₂ (pkConcentration σ lam t d s)
    have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
      fun a b ↦ intervalIntegrable_emaxEffect_pkConcentration k₁ hk₂ hσ.le lam t hd a b
    let i₀ : Fin N := ⟨0, hN⟩
    have hsplit0 : (∫ s in (0 : ℝ)..T, f s) =
        (∫ s in (0 : ℝ)..t i₀, f s) + ∫ s in t i₀..T, f s :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 (t i₀)) (hint (t i₀) T)).symm
    have hzero_init : (∫ s in (0 : ℝ)..t i₀, f s) = 0 := by
      rw [intervalIntegral.integral_of_le (ht_nonneg i₀), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp [f, pkConcentration_eq_zero_of_lt σ lam ht_mono d hN hs.2]
    let g : ℕ → ℝ := fun k ↦ if hk : k ≤ N then pkExtTime t T ⟨k, Nat.lt_succ_of_le hk⟩ else T
    have hg0 : g 0 = t i₀ := by
      dsimp [g]
      rw [show (0 : Fin (N + 1)) = i₀.castSucc from Fin.ext rfl, pkExtTime_castSucc]
    have hgN : g N = T := by
      dsimp [g]
      split_ifs with hNN
      · rw [show (⟨N, Nat.lt_succ_of_le hNN⟩ : Fin (N + 1)) = Fin.last N from Fin.ext rfl,
          pkExtTime_last]
      · omega
    have hsum_adj : (∫ s in t i₀..T, f s) =
        ∑ k ∈ Finset.range N, ∫ s in g k..g (k + 1), f s := by
      rw [← hg0, ← hgN]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        hint (g k) (g (k + 1))).symm
    have hfin_sum : (∑ k ∈ Finset.range N, ∫ s in g k..g (k + 1), f s) =
        ∑ i : Fin N, ∫ s in t i..pkExtTime t T i.succ, f s := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgk : g i.val = t i := by
        dsimp [g]
        split_ifs with hi1
        · rw [show (⟨i.1, Nat.lt_succ_of_le hi1⟩ : Fin (N + 1)) = i.castSucc from Fin.ext rfl,
            pkExtTime_castSucc]
        · exact absurd i.2.le hi1
      have hgk1 : g (i.val + 1) = pkExtTime t T i.succ := by
        dsimp [g]
        split_ifs with hi2
        · rw [show (⟨i.1 + 1, Nat.lt_succ_of_le hi2⟩ : Fin (N + 1)) = i.succ from Fin.ext rfl]
        · exact absurd i.2 hi2
      rw [hgk, hgk1]
    let num : Fin N → ℝ := fun i ↦
      (∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - t i))) + k₂ / σ
    let den : Fin N → ℝ := fun i ↦
      (∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) + k₂ / σ
    have hnum_pos : ∀ i, 0 < num i := fun i ↦
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (Real.exp_pos _).le) (div_pos hk₂ hσ)
    have hden_pos : ∀ i, 0 < den i := fun i ↦
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (Real.exp_pos _).le) (div_pos hk₂ hσ)
    have hpiece : ∀ i : Fin N,
        (∫ s in t i..pkExtTime t T i.succ, f s) = (k₁ / lam) * Real.log (num i / den i) := by
      intro i
      have hlt : t i < pkExtTime t T i.succ := pkExtTime_castSucc_lt_succ ht_mono ht_lt i
      let S : ℝ := ∑ j : Fin N with j ≤ i, Real.exp (lam * t j) * d j
      have hS_nonneg : 0 ≤ S :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hd j)
      have hA_nonneg : 0 ≤ σ * S := mul_nonneg hσ.le hS_nonneg
      have hcongr : (∫ s in t i..pkExtTime t T i.succ, f s) =
          ∫ s in t i..pkExtTime t T i.succ, emaxEffect k₁ k₂ (σ * S * Real.exp (-lam * s)) := by
        rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp [f]
        rw [pkConcentration_eq_sum_of_mem_Ico σ lam ht_mono d T i ⟨hs.1.le, hs.2⟩]
        congr 1
        ring
      rw [hcongr, integral_emaxEffect_exp_interval hk₂ hlam hA_nonneg]
      congr 2
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hexp_mul : ∀ b : ℝ,
          σ * S * Real.exp (-lam * b) + k₂ =
            σ * ((∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - b))) + k₂ / σ) := by
        intro b
        have hsum_eq : S * Real.exp (-lam * b) =
            ∑ j : Fin N with j ≤ i, d j * Real.exp (lam * (t j - b)) := by
          dsimp [S]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hexp : Real.exp (lam * t j) * Real.exp (-lam * b) = Real.exp (lam * (t j - b)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [mul_right_comm, hexp, mul_comm]
        rw [mul_assoc, hsum_eq, mul_add, mul_div_cancel₀ _ hσ_ne]
      rw [hexp_mul (t i), hexp_mul (pkExtTime t T i.succ)]
      exact mul_div_mul_left _ _ hσ_ne
    rw [hsplit0, hzero_init, zero_add, hsum_adj, hfin_sum]
    simp_rw [hpiece, ← Finset.mul_sum]
    congr 1
    have hlog_sub : (∑ i : Fin N, Real.log (num i / den i)) =
        (∑ i : Fin N, Real.log (num i)) - ∑ i : Fin N, Real.log (den i) := by
      simp_rw [fun i ↦ Real.log_div (hnum_pos i).ne' (hden_pos i).ne', Finset.sum_sub_distrib]
    rw [hlog_sub,
      ← Real.log_prod (fun i _ ↦ (hnum_pos i).ne'),
      ← Real.log_prod (fun i _ ↦ (hden_pos i).ne'),
      ← Real.log_div (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hnum_pos i).ne')
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hden_pos i).ne'),
      exactObj_def]

end ExactIntegral

/-! ### Short Half-Life Approximation and Asymptotic Limit -/

section Approximation

private lemma exactObj_telescoping_eq {M : ℕ} (lam : ℝ) {k₂Tilde : ℝ} (hk₂ : 0 < k₂Tilde)
    (t : Fin (M + 1) → ℝ) (T : ℝ) {d : Fin (M + 1) → ℝ} (hd : ∀ i, 0 ≤ d i) :
    let den : Fin (M + 1) → ℝ := fun i ↦
      (∑ j : Fin (M + 1) with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) +
        k₂Tilde
    exactObj lam k₂Tilde t T d =
      (d 0 / k₂Tilde + 1) *
        (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) *
        (k₂Tilde / den (Fin.last M)) := by
  intro den
  rw [exactObj_def]
  let num : Fin (M + 1) → ℝ := fun i ↦
    (∑ j : Fin (M + 1) with j ≤ i, d j * Real.exp (lam * (t j - t i))) + k₂Tilde
  change (∏ i : Fin (M + 1), num i) / (∏ i : Fin (M + 1), den i) = _
  have hden_pos : ∀ i, 0 < den i := fun i ↦
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (Real.exp_pos _).le) hk₂
  have hnum0 : num 0 = k₂Tilde * (d 0 / k₂Tilde + 1) := by
    dsimp [num]
    have hfilt : Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ 0) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ le_antisymm hj (Fin.zero_le j), fun hj ↦ hj ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton, sub_self, mul_zero, Real.exp_zero, mul_one]
    have hk_ne : k₂Tilde ≠ 0 := hk₂.ne'
    field_simp [hk_ne]
  have hnum_succ : ∀ m : Fin M,
      num m.succ = den m.castSucc * (1 + d m.succ / den m.castSucc) := by
    intro m
    have hfilt : Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ m.succ) =
        insert m.succ (Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ m.castSucc)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnot : m.succ ∉ Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ m.castSucc) := by
      simp [Fin.le_def]
    have hsucc : m.castSucc.succ = m.succ.castSucc := by
      ext
      simp
    have hnum_eq : num m.succ = den m.castSucc + d m.succ := by
      dsimp [num, den]
      rw [hfilt, Finset.sum_insert hnot, sub_self, mul_zero, Real.exp_zero, mul_one]
      have hsum_eq :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ m.castSucc),
            d j * Real.exp (lam * (t j - t m.succ))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ m.castSucc),
            d j * Real.exp (lam * (t j - pkExtTime t T m.castSucc.succ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsucc, pkExtTime_castSucc]
      rw [hsum_eq]
      ring
    rw [hnum_eq]
    have hdm_ne : den m.castSucc ≠ 0 := (hden_pos _).ne'
    field_simp [hdm_ne]
  have hprod_num : (∏ i : Fin (M + 1), num i) =
      k₂Tilde * (d 0 / k₂Tilde + 1) *
        ((∏ m : Fin M, den m.castSucc) * ∏ m : Fin M, (1 + d m.succ / den m.castSucc)) := by
    rw [Fin.prod_univ_succ, hnum0]
    simp_rw [hnum_succ, Finset.prod_mul_distrib]
  have hprod_den : (∏ i : Fin (M + 1), den i) =
      (∏ m : Fin M, den m.castSucc) * den (Fin.last M) :=
    Fin.prod_univ_castSucc den
  rw [hprod_num, hprod_den]
  have hprod_ne : (∏ m : Fin M, den m.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ (hden_pos _).ne'
  have hlast_ne : den (Fin.last M) ≠ 0 := (hden_pos _).ne'
  have hk_ne : k₂Tilde ≠ 0 := hk₂.ne'
  field_simp [hprod_ne, hlast_ne, hk_ne]

/-- The exact objective `exactObj` never exceeds the short half-life approximation `approxObj`
whenever $\tilde{k}_2 > 0$ and $d_i \ge 0$. -/
theorem exactObj_le_approxObj {N : ℕ} (lam : ℝ) {k₂Tilde : ℝ} (hk₂ : 0 < k₂Tilde)
    (t : Fin N → ℝ) (T : ℝ) {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    exactObj lam k₂Tilde t T d ≤ approxObj k₂Tilde d := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [exactObj_zero_len, approxObj_zero_len]
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    let den : Fin (M + 1) → ℝ := fun i ↦
      (∑ j : Fin (M + 1) with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) +
        k₂Tilde
    have hk₂_le : ∀ i, k₂Tilde ≤ den i := fun i ↦ by
      have hsum_nonneg : 0 ≤ ∑ j : Fin (M + 1) with j ≤ i,
          d j * Real.exp (lam * (t j - pkExtTime t T i.succ)) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (Real.exp_pos _).le
      dsimp [den]
      linarith
    have hden_pos : ∀ i, 0 < den i := fun i ↦ hk₂.trans_le (hk₂_le i)
    rw [exactObj_telescoping_eq lam hk₂ t T hd]
    have h0_nonneg : 0 ≤ d 0 / k₂Tilde + 1 := add_nonneg (div_nonneg (hd 0) hk₂.le) zero_le_one
    have hprod_le : (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) ≤
        ∏ m : Fin M, (d m.succ / k₂Tilde + 1) := by
      refine Finset.prod_le_prod₀ (fun m _ ↦ ?_) (fun m _ ↦ ?_)
      · exact add_nonneg zero_le_one (div_nonneg (hd _) (hden_pos _).le)
      · rw [add_comm (d m.succ / k₂Tilde) 1]
        exact add_le_add_right (div_le_div_of_nonneg_left (hd _) hk₂ (hk₂_le _)) 1
    have hlast_le : k₂Tilde / den (Fin.last M) ≤ 1 :=
      (div_le_one (hden_pos _)).mpr (hk₂_le _)
    have hprod_nonneg : 0 ≤ ∏ m : Fin M, (1 + d m.succ / den m.castSucc) :=
      Finset.prod_nonneg fun m _ ↦ add_nonneg zero_le_one (div_nonneg (hd _) (hden_pos _).le)
    calc (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) *
          (k₂Tilde / den (Fin.last M))
        ≤ (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) * 1 :=
          mul_le_mul_of_nonneg_left hlast_le (mul_nonneg h0_nonneg hprod_nonneg)
      _ ≤ (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (d m.succ / k₂Tilde + 1)) * 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le h0_nonneg) zero_le_one
      _ = approxObj k₂Tilde d := by
          rw [mul_one, approxObj_def, Fin.prod_univ_succ]

/-- When $N > 0$, $\tilde{k}_2 > 0$, and all doses $d_i > 0$, the exact objective `exactObj` is
strictly smaller than `approxObj`. -/
theorem exactObj_lt_approxObj {N : ℕ} (hN : 0 < N) (lam : ℝ) {k₂Tilde : ℝ} (hk₂ : 0 < k₂Tilde)
    (t : Fin N → ℝ) (T : ℝ) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    exactObj lam k₂Tilde t T d < approxObj k₂Tilde d := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hd i).le
  let den : Fin (M + 1) → ℝ := fun i ↦
    (∑ j : Fin (M + 1) with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) +
      k₂Tilde
  have hk₂_le : ∀ i, k₂Tilde ≤ den i := fun i ↦ by
    have hsum_nonneg : 0 ≤ ∑ j : Fin (M + 1) with j ≤ i,
        d j * Real.exp (lam * (t j - pkExtTime t T i.succ)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd_nonneg j) (Real.exp_pos _).le
    dsimp [den]
    linarith
  have hden_pos : ∀ i, 0 < den i := fun i ↦ hk₂.trans_le (hk₂_le i)
  have hlast_gt : k₂Tilde < den (Fin.last M) := by
    have hterm :
        d (Fin.last M) * Real.exp (lam * (t (Fin.last M) - pkExtTime t T (Fin.last M).succ)) ≤
          ∑ j : Fin (M + 1) with j ≤ Fin.last M,
            d j * Real.exp (lam * (t j - pkExtTime t T (Fin.last M).succ)) := by
      refine Finset.single_le_sum
        (f := fun j ↦ d j * Real.exp (lam * (t j - pkExtTime t T (Fin.last M).succ)))
        (fun j _ ↦ mul_nonneg (hd_nonneg j) (Real.exp_pos _).le) ?_
      simp
    have hterm_pos : 0 < d (Fin.last M) *
        Real.exp (lam * (t (Fin.last M) - pkExtTime t T (Fin.last M).succ)) :=
      mul_pos (hd _) (Real.exp_pos _)
    have hden_last : den (Fin.last M) =
        (∑ j : Fin (M + 1) with j ≤ Fin.last M,
          d j * Real.exp (lam * (t j - pkExtTime t T (Fin.last M).succ))) + k₂Tilde :=
      rfl
    linarith [hterm, hterm_pos, hden_last]
  have hlast_lt : k₂Tilde / den (Fin.last M) < 1 := (div_lt_one (hden_pos _)).mpr hlast_gt
  have h0_pos : 0 < d 0 / k₂Tilde + 1 := add_pos_of_nonneg_of_pos (div_nonneg (hd_nonneg 0) hk₂.le)
    zero_lt_one
  have hprod_pos : 0 < ∏ m : Fin M, (1 + d m.succ / den m.castSucc) :=
    Finset.prod_pos fun m _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hd_nonneg _)
      (hden_pos _).le)
  have hprod_le : (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) ≤
      ∏ m : Fin M, (d m.succ / k₂Tilde + 1) := by
    refine Finset.prod_le_prod₀ (fun m _ ↦ ?_) (fun m _ ↦ ?_)
    · exact add_nonneg zero_le_one (div_nonneg (hd_nonneg _) (hden_pos _).le)
    · rw [add_comm (d m.succ / k₂Tilde) 1]
      exact add_le_add_right (div_le_div_of_nonneg_left (hd_nonneg _) hk₂ (hk₂_le _)) 1
  rw [exactObj_telescoping_eq lam hk₂ t T hd_nonneg]
  calc (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) *
        (k₂Tilde / den (Fin.last M))
      < (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) * 1 :=
        mul_lt_mul_of_pos_left hlast_lt (mul_pos h0_pos hprod_pos)
    _ ≤ (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (d m.succ / k₂Tilde + 1)) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le h0_pos.le) zero_le_one
    _ = approxObj k₂Tilde d := by
        rw [mul_one, approxObj_def, Fin.prod_univ_succ]

private lemma pkExtTime_succ_sub_le_of_gap {N : ℕ} {t : Fin N → ℝ} {T s : ℝ}
    (hgap : ∀ i : Fin N, s ≤ pkExtTime t T i.succ - t i) {j i : Fin N} (hji : j ≤ i) :
    ((i.1 - j.1 + 1 : ℕ) : ℝ) * s ≤ pkExtTime t T i.succ - t j := by
  have hmain : ∀ b : ℕ, j.1 ≤ b → ∀ (hbN : b < N),
      ((b - j.1 + 1 : ℕ) : ℝ) * s ≤ pkExtTime t T (⟨b, hbN⟩ : Fin N).succ - t j := by
    intro b hjb
    refine Nat.le_induction ?_ ?_ b hjb
    · intro hbN
      have hj_eq : (⟨j.1, hbN⟩ : Fin N) = j := rfl
      simpa [hj_eq] using hgap j
    · intro k _ ih hkN
      have hkN0 : k < N := Nat.lt_of_succ_lt hkN
      have ih' := ih hkN0
      have hsucc : (⟨k, hkN0⟩ : Fin N).succ = (⟨k + 1, hkN⟩ : Fin N).castSucc := by
        ext
        simp
      have hgap_k : s ≤ pkExtTime t T (⟨k + 1, hkN⟩ : Fin N).succ - t ⟨k + 1, hkN⟩ :=
        hgap ⟨k + 1, hkN⟩
      have hsub_eq : pkExtTime t T (⟨k + 1, hkN⟩ : Fin N).succ - t j =
          (pkExtTime t T (⟨k + 1, hkN⟩ : Fin N).succ - t ⟨k + 1, hkN⟩) +
            (pkExtTime t T (⟨k, hkN0⟩ : Fin N).succ - t j) := by
        rw [hsucc, pkExtTime_castSucc]
        ring
      have hcast : ((k + 1 - j.1 + 1 : ℕ) : ℝ) = ((k - j.1 + 1 : ℕ) : ℝ) + 1 := by
        have h1 : k + 1 - j.1 + 1 = k - j.1 + 1 + 1 := by omega
        rw [h1]
        push_cast
        ring
      rw [hsub_eq, hcast]
      linarith
  exact hmain i.1 (Fin.le_def.mp hji) i.2

/-- Quantitative lower bound on `exactObj`: if the minimum spacing between consecutive
administration times (and $T - t_{N-1}$) is at least $s > 0$, then
$$\frac{\hat{f}_1(N, d)}{(1 + \varepsilon)^N} \le f_1(N, d), \qquad
  \varepsilon = \frac{d_{\max} e^{-\lambda s}}{\tilde{k}_2 (1 - e^{-\lambda s})}.$$ -/
theorem approxObj_div_le_exactObj {N : ℕ} {lam k₂Tilde s dMax : ℝ}
    (hlam : 0 < lam) (hk₂ : 0 < k₂Tilde) (hs : 0 < s) (hdMax : 0 ≤ dMax)
    (t : Fin N → ℝ) (T : ℝ) {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i ∧ d i ≤ dMax)
    (hgap : ∀ i : Fin N, s ≤ pkExtTime t T i.succ - t i) :
    approxObj k₂Tilde d /
        (1 + dMax * Real.exp (-lam * s) / (k₂Tilde * (1 - Real.exp (-lam * s)))) ^ N ≤
      exactObj lam k₂Tilde t T d := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [approxObj_zero_len, exactObj_zero_len]
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    let r : ℝ := Real.exp (-lam * s)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    let ε : ℝ := dMax * r / (k₂Tilde * (1 - r))
    have hε_nonneg : 0 ≤ ε := div_nonneg (mul_nonneg hdMax hr_pos.le) (mul_pos hk₂ h1r_pos).le
    have h1ε_pos : 0 < 1 + ε := by linarith
    let den : Fin (M + 1) → ℝ := fun i ↦
      (∑ j : Fin (M + 1) with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) +
        k₂Tilde
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hd i).1
    have hden_pos : ∀ i, 0 < den i := fun i ↦
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd_nonneg j) (Real.exp_pos _).le) hk₂
    have hden_le : ∀ i : Fin (M + 1), den i ≤ k₂Tilde * (1 + ε) := fun i ↦ by
      have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ i),
          d j * Real.exp (lam * (t j - pkExtTime t T i.succ)) ≤ dMax * r ^ (i.1 - j.1 + 1) := by
        intro j hj
        have hji : j ≤ i := (Finset.mem_filter.mp hj).2
        have hsp := pkExtTime_succ_sub_le_of_gap hgap hji
        have hexp_le : Real.exp (lam * (t j - pkExtTime t T i.succ)) ≤ r ^ (i.1 - j.1 + 1) := by
          have harg : lam * (t j - pkExtTime t T i.succ) ≤
              ((i.1 - j.1 + 1 : ℕ) : ℝ) * (-lam * s) := by
            nlinarith
          calc Real.exp (lam * (t j - pkExtTime t T i.succ))
              ≤ Real.exp (((i.1 - j.1 + 1 : ℕ) : ℝ) * (-lam * s)) := Real.exp_le_exp.mpr harg
            _ = r ^ (i.1 - j.1 + 1) := by rw [Real.exp_nat_mul]
        exact mul_le_mul (hd j).2 hexp_le (Real.exp_pos _).le hdMax
      have hsum_bij :
          (∑ j : Fin (M + 1) with j ≤ i, r ^ (i.1 - j.1 + 1)) =
            ∑ m ∈ Finset.range (i.1 + 1), r ^ (m + 1) := by
        refine Finset.sum_bij (fun j _ ↦ i.1 - j.1) ?_ ?_ ?_ ?_
        · intro j hj
          have hji : j.1 ≤ i.1 := Fin.le_def.mp (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 ≤ i.1 := Fin.le_def.mp (Finset.mem_filter.mp hj₁).2
          have h2 : j₂.1 ≤ i.1 := Fin.le_def.mp (Finset.mem_filter.mp hj₂).2
          ext
          omega
        · intro m hm
          have hm' : m ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          refine ⟨⟨i.1 - m, by omega⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Fin.le_def.mpr ?_⟩
            change i.1 - m ≤ i.1
            omega
          · dsimp; omega
        · intro j _
          rfl
      have hgeom : (∑ m ∈ Finset.range (i.1 + 1), r ^ (m + 1)) ≤ r / (1 - r) := by
        have hfac : (∑ m ∈ Finset.range (i.1 + 1), r ^ (m + 1)) =
            r * ∑ m ∈ Finset.range (i.1 + 1), r ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hfac, geom_sum_eq hr_lt_one.ne]
        have hsub_le : (1 - r ^ (i.1 + 1)) / (1 - r) ≤ 1 / (1 - r) := by
          refine div_le_div_of_nonneg_right ?_ h1r_pos.le
          linarith [pow_nonneg hr_pos.le (i.1 + 1)]
        calc r * ((r ^ (i.1 + 1) - 1) / (r - 1))
            = r * ((1 - r ^ (i.1 + 1)) / (1 - r)) := by
              congr 1
              rw [← neg_div_neg_eq, neg_sub, neg_sub]
          _ ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hsub_le hr_pos.le
          _ = r / (1 - r) := by ring
      have hsum_le :
          (∑ j : Fin (M + 1) with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ))) ≤
            dMax * (r / (1 - r)) := by
        calc (∑ j : Fin (M + 1) with j ≤ i, d j * Real.exp (lam * (t j - pkExtTime t T i.succ)))
            ≤ ∑ j : Fin (M + 1) with j ≤ i, dMax * r ^ (i.1 - j.1 + 1) :=
              Finset.sum_le_sum hterm_le
          _ = dMax * ∑ j : Fin (M + 1) with j ≤ i, r ^ (i.1 - j.1 + 1) := by
              rw [Finset.mul_sum]
          _ = dMax * ∑ m ∈ Finset.range (i.1 + 1), r ^ (m + 1) := by rw [hsum_bij]
          _ ≤ dMax * (r / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hdMax
      have hkε : dMax * (r / (1 - r)) + k₂Tilde = k₂Tilde * (1 + ε) := by
        dsimp [ε]
        have hk_ne : k₂Tilde ≠ 0 := hk₂.ne'
        have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
        field_simp [hk_ne, h1r_ne]
        ring
      dsimp [den]
      linarith [hsum_le, hkε]
    rw [exactObj_telescoping_eq lam hk₂ t T hd_nonneg]
    have h0_nonneg : 0 ≤ d 0 / k₂Tilde + 1 :=
      add_nonneg (div_nonneg (hd_nonneg 0) hk₂.le) zero_le_one
    have hmid_le : ∀ m : Fin M,
        (d m.succ / k₂Tilde + 1) / (1 + ε) ≤ 1 + d m.succ / den m.castSucc := fun m ↦ by
      have hk_den : d m.succ / (k₂Tilde * (1 + ε)) ≤ d m.succ / den m.castSucc :=
        div_le_div_of_nonneg_left (hd_nonneg _) (hden_pos _) (hden_le _)
      have hdiv_le : (d m.succ / k₂Tilde + 1) / (1 + ε) ≤ 1 + d m.succ / (k₂Tilde * (1 + ε)) := by
        have hk_ne : k₂Tilde ≠ 0 := hk₂.ne'
        have h1ε_ne : 1 + ε ≠ 0 := h1ε_pos.ne'
        rw [div_le_iff₀ h1ε_pos]
        have hrew : (1 + d m.succ / (k₂Tilde * (1 + ε))) * (1 + ε) =
            d m.succ / k₂Tilde + 1 + ε := by
          field_simp [hk_ne, h1ε_ne]
          ring
        linarith [hrew]
      linarith
    have hprod_le : (∏ m : Fin M, (d m.succ / k₂Tilde + 1) / (1 + ε)) ≤
        ∏ m : Fin M, (1 + d m.succ / den m.castSucc) := by
      refine Finset.prod_le_prod₀ (fun m _ ↦ ?_) (fun m _ ↦ hmid_le m)
      exact div_nonneg (add_nonneg (div_nonneg (hd_nonneg _) hk₂.le) zero_le_one) h1ε_pos.le
    have hlast_le : 1 / (1 + ε) ≤ k₂Tilde / den (Fin.last M) := by
      rw [div_le_div_iff₀ h1ε_pos (hden_pos _), one_mul]
      exact hden_le _
    have hprod_nonneg : 0 ≤ ∏ m : Fin M, (d m.succ / k₂Tilde + 1) / (1 + ε) :=
      Finset.prod_nonneg fun m _ ↦
        div_nonneg (add_nonneg (div_nonneg (hd_nonneg _) hk₂.le) zero_le_one) h1ε_pos.le
    have hprod_den_nonneg : 0 ≤ ∏ m : Fin M, (1 + d m.succ / den m.castSucc) :=
      Finset.prod_nonneg fun m _ ↦ add_nonneg zero_le_one (div_nonneg (hd_nonneg _) (hden_pos _).le)
    have happrox_rew : approxObj k₂Tilde d / (1 + ε) ^ (M + 1) =
        (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (d m.succ / k₂Tilde + 1) / (1 + ε)) *
          (1 / (1 + ε)) := by
      rw [approxObj_def, Fin.prod_univ_succ, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_fin]
      have h1ε_ne : 1 + ε ≠ 0 := h1ε_pos.ne'
      rw [pow_succ']
      field_simp [h1ε_ne]
    change approxObj k₂Tilde d / (1 + ε) ^ (M + 1) ≤ _
    rw [happrox_rew]
    calc (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (d m.succ / k₂Tilde + 1) / (1 + ε)) *
          (1 / (1 + ε))
        ≤ (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) *
            (1 / (1 + ε)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le h0_nonneg)
            (div_nonneg zero_le_one h1ε_pos.le)
      _ ≤ (d 0 / k₂Tilde + 1) * (∏ m : Fin M, (1 + d m.succ / den m.castSucc)) *
            (k₂Tilde / den (Fin.last M)) :=
          mul_le_mul_of_nonneg_left hlast_le (mul_nonneg h0_nonneg hprod_den_nonneg)

/-- As the clearance rate $\lambda \to +\infty$, the exact objective `exactObj` converges to the
short half-life approximation `approxObj`. -/
theorem tendsto_exactObj_atTop {N : ℕ} {t : Fin N → ℝ} (ht_mono : StrictMono t)
    {T : ℝ} (ht_lt : ∀ i, t i < T) {k₂Tilde : ℝ} (hk₂ : 0 < k₂Tilde)
    {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Tendsto (fun lam ↦ exactObj lam k₂Tilde t T d) atTop (nhds (approxObj k₂Tilde d)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [exactObj_zero_len, approxObj_zero_len]
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let s : ℝ := Finset.univ.inf' hne (fun i : Fin N ↦ pkExtTime t T i.succ - t i)
    have hs_pos : 0 < s := (Finset.lt_inf'_iff hne).mpr fun i _ ↦
      sub_pos.mpr (pkExtTime_castSucc_lt_succ ht_mono ht_lt i)
    have hgap : ∀ i : Fin N, s ≤ pkExtTime t T i.succ - t i := fun i ↦
      Finset.inf'_le _ (Finset.mem_univ i)
    let dMax : ℝ := Finset.univ.sup' hne d
    have hdMax_nonneg : 0 ≤ dMax :=
      (hd ⟨0, hN⟩).trans (Finset.le_sup' d (Finset.mem_univ ⟨0, hN⟩))
    have hd_bd : ∀ i, 0 ≤ d i ∧ d i ≤ dMax := fun i ↦
      ⟨hd i, Finset.le_sup' d (Finset.mem_univ i)⟩
    let ε : ℝ → ℝ := fun lam ↦ dMax * Real.exp (-lam * s) / (k₂Tilde * (1 - Real.exp (-lam * s)))
    let L : ℝ → ℝ := fun lam ↦ approxObj k₂Tilde d / (1 + ε lam) ^ N
    have hlin : Tendsto (fun lam : ℝ ↦ -lam * s) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro b
      refine ⟨(-b) / s, fun lam hlam ↦ ?_⟩
      nlinarith [(div_le_iff₀ hs_pos).mp hlam]
    have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-lam * s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hε : Tendsto ε atTop (nhds 0) := by
      have hden : Tendsto (fun lam : ℝ ↦ k₂Tilde * (1 - Real.exp (-lam * s))) atTop
          (nhds (k₂Tilde * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp)
      have hdiv : Tendsto
          (fun lam ↦ dMax * Real.exp (-lam * s) / (k₂Tilde * (1 - Real.exp (-lam * s))))
          atTop (nhds (dMax * 0 / (k₂Tilde * (1 - 0)))) :=
        (tendsto_const_nhds.mul hexp).div hden (by simp [hk₂.ne'])
      simpa [ε] using hdiv
    have hpow : Tendsto (fun lam : ℝ ↦ (1 + ε lam) ^ N) atTop (nhds 1) := by
      have hadd := ((tendsto_const_nhds (x := (1 : ℝ))).add hε).pow N
      simpa using hadd
    have hL : Tendsto L atTop (nhds (approxObj k₂Tilde d)) := by
      simpa only [L, div_eq_mul_inv, inv_one, mul_one] using
        (tendsto_const_nhds (x := approxObj k₂Tilde d)).mul (hpow.inv₀ one_ne_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with lam hlam
      exact approxObj_div_le_exactObj hlam hk₂ hs_pos hdMax_nonneg t T hd_bd hgap
    · exact Eventually.of_forall fun lam ↦ exactObj_le_approxObj lam hk₂ t T hd

end Approximation

end Papers.arxiv_2110_07250
