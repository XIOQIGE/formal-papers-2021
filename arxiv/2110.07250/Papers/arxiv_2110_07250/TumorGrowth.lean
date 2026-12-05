module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo, "A mathematical justification for
metronomic chemotherapy in oncology", arXiv:2110.07250 (2021-10-14),
https://arxiv.org/abs/2110.07250. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tumor Growth ODEs and Equivalence Reformulations for Metronomic Chemotherapy

This module formalizes the tumor growth initial-value problems and optimization equivalence
reformulations from Section 1 and Remark 1(i)–(ii) of Luis A. Fernández, Cecilia Pola, and
Judith Sáinz-Pardo, *A mathematical justification for metronomic chemotherapy in oncology*
(`arXiv:2110.07250`).

Specifically, for a bounded measurable therapy profile $\rho \in L^\infty(0, T)$, positive growth
rate $\xi > 0$, carrying capacity $\theta > 0$, initial tumor volume $L_0 \in (0, \theta)$, and
time horizon $T > 0$, we establish well-posedness in the Sobolev space $W^{1,\infty}(0, T)$ (and
equivalently in the Lipschitz space $C^{0,1}[0, T]$) for:

1. **Gompertz–Norton–Simon model**:
   $L'(t) = \xi L(t) \log(\theta / L(t)) (1 - \rho(t))$, $L(0) = L_0$, with unique solution
   $L(t) = \theta \exp(\log(L_0 / \theta) \exp(-\xi \int_0^t (1 - \rho(s))\,ds))$.
2. **Equivalences for $(P_1)$ and $(P_2)$**: minimizing $L(T)$ is equivalent to maximizing
   $\int_0^T \rho(s)\,ds$, and the palliative threshold $L(T) \le L_*$ is equivalent to
   $\int_0^T \rho(s)\,ds \ge T + T_R$ where $T_R = \xi^{-1} \log(\log(L_* / \theta) /
   \log(L_0 / \theta))$.
3. **Generalized logistic / Richards–Norton–Simon model** ($\gamma > 0$):
   $L'(t) = (\xi / \gamma) L(t) (1 - (L(t) / \theta)^\gamma) (1 - \rho(t))$, $L(0) = L_0$,
   preserving the equivalence between minimizing $L(T)$ and maximizing $\int_0^T \rho(s)\,ds$.
4. **Log-kill model**:
   $L'(t) = \xi L(t) \log(\theta / L(t)) - \rho(t) L(t)$, $L(0) = L_0$, together with a
   concrete witness showing that two bounded therapies on $[0, 2]$ with equal total integral
   $\int_0^2 \rho$ can yield strictly different final tumor sizes $L(2)$.

## Main declarations

- `Papers.arxiv_2110_07250.gompertzRate`, `Papers.arxiv_2110_07250.gompertzNortonSimonSol`,
  `Papers.arxiv_2110_07250.thresholdShift`: Gompertz growth rate, Norton–Simon explicit solution,
  and threshold shift $T_R$.
- `Papers.arxiv_2110_07250.richardsRate`, `Papers.arxiv_2110_07250.richardsNortonSimonSol`:
  Richards growth rate and Norton–Simon explicit solution.
- `Papers.arxiv_2110_07250.logKillSol`: explicit Gompertz log-kill solution.
- `Papers.arxiv_2110_07250.gompertzNortonSimon_w1infty_representative_eq`,
  `Papers.arxiv_2110_07250.existsUnique_w1infty_gompertzNortonSimon`,
  `Papers.arxiv_2110_07250.existsUnique_w1infty_gompertzNortonSimon_lp`,
  `Papers.arxiv_2110_07250.existsUnique_lipschitz_gompertzNortonSimon`: well-posedness in
  $W^{1,\infty}(0, T)$ and $C^{0,1}[0, T]$.
- `Papers.arxiv_2110_07250.gompertzNortonSimonSol_le_iff_integral_ge`,
  `Papers.arxiv_2110_07250.gompertzNortonSimonSol_lt_iff_integral_gt`,
  `Papers.arxiv_2110_07250.gompertzNortonSimonSol_le_threshold_iff`: reformulations for $(P_1)$
  and $(P_2)$.
- `Papers.arxiv_2110_07250.richardsNortonSimon_w1infty_representative_eq`,
  `Papers.arxiv_2110_07250.existsUnique_w1infty_richardsNortonSimon`,
  `Papers.arxiv_2110_07250.richardsNortonSimonSol_le_iff_integral_ge`: Richards well-posedness,
  trajectory identification, and monotonicity equivalence.
- `Papers.arxiv_2110_07250.logKill_w1infty_representative_eq`,
  `Papers.arxiv_2110_07250.existsUnique_w1infty_logKill`,
  `Papers.arxiv_2110_07250.logKillSol_time_dependence_witness`: log-kill well-posedness,
  trajectory identification, and time-order dependence witness.

## Source correspondence

Formalization of Section 1 (Theorem 1 `\label{T1}`, `\eqref{GomperztPC}`, `\eqref{NortonSimonPC}`,
`\eqref{GEG}`, `\eqref{E1}`, `\eqref{tildeP1}`, `\eqref{cota}`, `\eqref{tildeP2}`) and Remark
1(i)–(ii) of Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo, *A mathematical
justification for metronomic chemotherapy in oncology*, `arXiv:2110.07250` (2021-10-14).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2110_07250

/-! ### Definitions and Basic Evaluation API -/

section Definitions

/-- Gompertz untreated tumor growth rate $\Psi(L) = \xi L \log(\theta / L)$. -/
noncomputable def gompertzRate (ξ θ L : ℝ) : ℝ :=
  ξ * L * Real.log (θ / L)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.gompertzRate`. -/
theorem gompertzRate_def (ξ θ L : ℝ) :
    gompertzRate ξ θ L = ξ * L * Real.log (θ / L) :=
  rfl

@[simp]
theorem gompertzRate_zero_left (θ L : ℝ) : gompertzRate 0 θ L = 0 := by simp [gompertzRate_def]

@[simp]
theorem gompertzRate_zero_right (ξ θ : ℝ) : gompertzRate ξ θ 0 = 0 := by simp [gompertzRate_def]

@[simp]
theorem gompertzRate_self (ξ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) : gompertzRate ξ θ θ = 0 := by
  simp [gompertzRate_def, div_self hθ]

/-- Explicit Gompertz–Norton–Simon trajectory. -/
noncomputable def gompertzNortonSimonSol (ξ θ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ * Real.exp (Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s)))

/-- Definitional unfolding of `Papers.arxiv_2110_07250.gompertzNortonSimonSol`. -/
theorem gompertzNortonSimonSol_def (ξ θ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    gompertzNortonSimonSol ξ θ L₀ ρ t =
      θ * Real.exp (Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s))) := rfl

@[simp]
theorem gompertzNortonSimonSol_zero_theta (ξ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    gompertzNortonSimonSol ξ 0 L₀ ρ t = 0 := by simp [gompertzNortonSimonSol_def]

/-- Threshold shift
$T_R = \frac{1}{\xi} \log\left(\frac{\log(L_*/\theta)}{\log(L_0/\theta)}\right)$. -/
noncomputable def thresholdShift (ξ θ L₀ LStar : ℝ) : ℝ :=
  (1 / ξ) * Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ))

/-- Definitional unfolding of `Papers.arxiv_2110_07250.thresholdShift`. -/
theorem thresholdShift_def (ξ θ L₀ LStar : ℝ) :
    thresholdShift ξ θ L₀ LStar =
      (1 / ξ) * Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ)) :=
  rfl

@[simp]
theorem thresholdShift_self (ξ θ L₀ : ℝ) : thresholdShift ξ θ L₀ L₀ = 0 := by
  by_cases h : Real.log (L₀ / θ) = 0
  · simp [thresholdShift_def, h]
  · simp [thresholdShift_def, div_self h]

/-- Richards (generalized logistic) tumor growth rate
$\Psi(L) = \frac{\xi}{\gamma} L \left(1 - (L/\theta)^\gamma\right)$. -/
noncomputable def richardsRate (ξ θ γ L : ℝ) : ℝ :=
  (ξ / γ) * L * (1 - (L / θ) ^ γ)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.richardsRate`. -/
theorem richardsRate_def (ξ θ γ L : ℝ) :
    richardsRate ξ θ γ L = (ξ / γ) * L * (1 - (L / θ) ^ γ) :=
  rfl

@[simp]
theorem richardsRate_zero_left (θ γ L : ℝ) : richardsRate 0 θ γ L = 0 := by
  simp [richardsRate_def]

@[simp]
theorem richardsRate_zero_right (ξ θ γ : ℝ) : richardsRate ξ θ γ 0 = 0 := by
  simp [richardsRate_def]

@[simp]
theorem richardsRate_self (ξ : ℝ) {θ : ℝ} (γ : ℝ) (hθ : θ ≠ 0) :
    richardsRate ξ θ γ θ = 0 := by
  simp [richardsRate_def, div_self hθ, Real.one_rpow]

/-- Explicit Richards–Norton–Simon trajectory. -/
noncomputable def richardsNortonSimonSol (ξ θ γ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ * (1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s))) ^ (-(1 / γ))

/-- Definitional unfolding of `Papers.arxiv_2110_07250.richardsNortonSimonSol`. -/
theorem richardsNortonSimonSol_def (ξ θ γ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    richardsNortonSimonSol ξ θ γ L₀ ρ t =
      θ * (1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s))) ^ (-(1 / γ)) :=
  rfl

@[simp]
theorem richardsNortonSimonSol_zero_theta (ξ γ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    richardsNortonSimonSol ξ 0 γ L₀ ρ t = 0 := by
  simp [richardsNortonSimonSol_def]

/-- Explicit Gompertz log-kill trajectory. -/
noncomputable def logKillSol (ξ θ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ * Real.exp (Real.exp (-ξ * t) * Real.log (L₀ / θ) -
    ∫ s in (0 : ℝ)..t, Real.exp (-ξ * (t - s)) * ρ s)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.logKillSol`. -/
theorem logKillSol_def (ξ θ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    logKillSol ξ θ L₀ ρ t =
      θ * Real.exp (Real.exp (-ξ * t) * Real.log (L₀ / θ) -
        ∫ s in (0 : ℝ)..t, Real.exp (-ξ * (t - s)) * ρ s) :=
  rfl

@[simp]
theorem logKillSol_zero_theta (ξ L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    logKillSol ξ 0 L₀ ρ t = 0 := by
  simp [logKillSol_def]

end Definitions

/-! ### Shared $L^\infty(0, T)$ and Sobolev Uniqueness Helpers -/

section Helpers

private lemma memLp_top_ae_bound {T : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), |f t| ≤ C := by
  have hlt : eLpNormEssSup f (volume.restrict (Ioo 0 T)) < ⊤ := by
    have hmem := hf.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at hmem
  refine ⟨(eLpNormEssSup f (volume.restrict (Ioo 0 T))).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ioo 0 T))] with t ht
  have h1 : ‖f t‖ₑ ≤ ((eLpNormEssSup f (volume.restrict (Ioo 0 T))).toNNReal : ℝ≥0∞) := by
    simpa [ENNReal.coe_toNNReal hlt.ne] using ht
  have h2 : ‖f t‖₊ ≤ (eLpNormEssSup f (volume.restrict (Ioo 0 T))).toNNReal := by
    simpa [← ENNReal.coe_le_coe] using h1
  simpa [Real.norm_eq_abs, ENNReal.coe_toNNReal_eq_toReal] using (NNReal.coe_le_coe.2 h2)

private lemma memLp_top_intervalIntegrable {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable f volume 0 T := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 (hf.integrable le_top)

private lemma memLp_top_intervalIntegrable_sub {T : ℝ} (hT : 0 ≤ T) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable f volume a b :=
  (memLp_top_intervalIntegrable hT hf).mono_set
    (uIcc_subset_Icc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))

private lemma integral_one_sub_eq {T : ℝ} {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 T) :
    ∫ s in (0 : ℝ)..T, (1 - ρ s) = T - ∫ s in (0 : ℝ)..T, ρ s := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const hρ,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma abs_integral_sub_integral_le_of_ae_bound {T C : ℝ} {f : ℝ → ℝ}
    (hf_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 T), |f r| ≤ C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hfs : IntervalIntegrable f volume 0 s) (hft : IntervalIntegrable f volume 0 t) :
    |(∫ r in (0 : ℝ)..t, f r) - ∫ r in (0 : ℝ)..s, f r| ≤ C * |t - s| := by
  rw [intervalIntegral.integral_interval_sub_left hft hfs]
  have huIoc_sub : Ι s t ⊆ Ioo 0 T ∪ {0, T} := fun r hr ↦ by
    have hr' := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr
    rcases hr'.1.eq_or_lt with rfl | hr0
    · exact Or.inr (Or.inl rfl)
    · rcases hr'.2.eq_or_lt with rfl | hrT
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hr0, hrT⟩
  have hae : ∀ᵐ r, r ∈ Ι s t → ‖f r‖ ≤ C := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hf_ae,
      volume.ae_ne 0, volume.ae_ne T] with r hr hr0 hrT hmem
    rcases huIoc_sub hmem with h | rfl | rfl
    · simpa [Real.norm_eq_abs] using hr h
    · exact (hr0 rfl).elim
    · exact (hrT rfl).elim
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hae

private lemma abs_exp_sub_exp_le {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  have hlip : LipschitzOnWith (Real.exp B).toNNReal Real.exp (Iic B) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun z _ ↦ Real.differentiableAt_exp)
      (fun z hz ↦ ?_) (convex_Iic B)
    rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 hz
  simpa [Real.dist_eq, Real.coe_toNNReal _ (Real.exp_pos _).le] using
    hlip.dist_le_mul x hx y hy

private lemma exp_mul_neg_eq_one (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma mul_exp_cancel {a b x : ℝ} (h : a * Real.exp x = b) :
    a = b * Real.exp (-x) := by
  calc a = a * (Real.exp x * Real.exp (-x)) := by rw [exp_mul_neg_eq_one, mul_one]
    _ = (a * Real.exp x) * Real.exp (-x) := by ring
    _ = b * Real.exp (-x) := by rw [h]

private lemma abs_neg_mul_sub_neg_mul (ξ a b : ℝ) : |-ξ * a - -ξ * b| = |ξ| * |a - b| := by
  rw [← mul_sub, abs_mul, abs_neg]

private lemma one_sub_integrable_and_bound {T : ℝ} (hT : 0 ≤ T) {ρ : ℝ → ℝ}
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 T, |∫ s in (0 : ℝ)..t, (1 - ρ s)| ≤ M * T) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |(∫ r in (0 : ℝ)..s, (1 - ρ r)) - ∫ r in (0 : ℝ)..t, (1 - ρ r)| ≤ M * |s - t|) := by
  obtain ⟨C, hC0, hC⟩ := memLp_top_ae_bound hρ
  let M : ℝ := 1 + C
  have hM0 : 0 ≤ M := add_nonneg zero_le_one hC0
  have hM : ∀ᵐ s ∂volume.restrict (Ioo 0 T), |1 - ρ s| ≤ M := by
    filter_upwards [hC] with s hs
    exact (abs_sub 1 (ρ s)).trans (by simp only [abs_one, M]; exact add_le_add_right hs 1)
  have hint_sub : IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 T :=
    intervalIntegrable_const.sub (memLp_top_intervalIntegrable hT hρ)
  have hsub : ∀ u ∈ Icc 0 T, IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 u := fun u hu ↦
    hint_sub.mono_set (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 hT)) (Icc_subset_uIcc hu))
  refine ⟨M, hM0, fun t ht ↦ ?_, fun s hs t ht ↦
    abs_integral_sub_integral_le_of_ae_bound hM ht hs (hsub t ht) (hsub s hs)⟩
  have h0 := abs_integral_sub_integral_le_of_ae_bound hM (left_mem_Icc.2 hT) ht
    IntervalIntegrable.refl (hsub t ht)
  simpa [sub_zero, abs_of_nonneg ht.1] using
    h0.trans (mul_le_mul_of_nonneg_left (by simpa [sub_zero, abs_of_nonneg ht.1] using ht.2) hM0)

private lemma ae_hasDerivAt_primitive_Ioo {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) t := by
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf] with t ht hmem
  exact ht (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hmem) 0 (uIcc_of_le hT.le ▸ left_mem_Icc.2 hT.le)

private lemma ae_hasDerivAt_intervalRepresentativeL_eq {T : ℝ} (hT : 0 < T)
    (L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤) {g : ℝ → ℝ}
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T), TauCeti.W1p.gradient L t = g t) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt
        (fun r ↦ TauCeti.W1p.intervalRepresentativeL hT L (projIcc 0 T hT.le r)) (g t) t := by
  have hderiv := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hT L
  have hode' := (ae_restrict_iff' measurableSet_Ioo).1 hode
  filter_upwards [hderiv, hode'] with t ht hgt hmem
  have hmem' : t ∈ Ι 0 T := uIoc_of_le hT.le ▸ Ioo_subset_Ioc_self hmem
  simpa [hgt hmem] using ht hmem'

private lemma w1p_top_of_lipschitzOn {T : ℝ} (hT : 0 < T) {f f' : ℝ → ℝ} {K : ℝ≥0}
    (hf_lip : LipschitzOnWith K f (Icc 0 T))
    (hf_deriv : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt f (f' t) t)
    (hf'_mem : MemLp f' ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤,
      (∀ t : Icc (0 : ℝ) T, TauCeti.W1p.intervalRepresentativeL hT L t = f t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), TauCeti.W1p.gradient L t = f' t) := by
  let g : ℝ → ℝ := fun t ↦ f (projIcc 0 T hT.le t)
  have hg_lip : LipschitzOnWith K g (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    simpa [g, projIcc_of_mem hT.le hs, projIcc_of_mem hT.le ht] using hf_lip.dist_le_mul s hs t ht
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T := by
    rw [← uIcc_of_le hT.le] at hg_lip
    exact hg_lip.absolutelyContinuousOnInterval
  have hg_deriv : (deriv g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] f' := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hf_deriv] with t ht hmem
    have hnhds : g =ᶠ[𝓝 t] f := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2)
      fun s hs ↦ by simp [g, projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)]
    rw [hnhds.deriv_eq, (ht hmem).deriv]
  have hdg_mem : MemLp (deriv g) ⊤ (volume.restrict (Ioo 0 T)) :=
    hf'_mem.ae_eq hg_deriv.symm
  obtain ⟨L, hL_val, hL_grad⟩ := hg_ac.exists_w1p_value_gradient_ae_eq hdg_mem
  have hcont_sub : Continuous (fun t : Icc (0 : ℝ) T ↦ f t) :=
    continuousOn_iff_continuous_domRestrict.1 hf_lip.continuousOn
  let w : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t : Icc (0 : ℝ) T ↦ f t, hcont_sub⟩
  have hL_rep : TauCeti.W1p.intervalRepresentativeL hT L = w := by
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hT L w).2 ?_
    filter_upwards [hL_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simp only [w, ContinuousMap.coe_mk, g] at ht ⊢
    exact ht
  refine ⟨L, fun t ↦ ?_, hL_grad.trans hg_deriv⟩
  exact congrArg (fun u : C(Icc (0 : ℝ) T, ℝ) ↦ u t) hL_rep

private lemma memLp_top_comp_continuousOn {T : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T)) {K : Set ℝ}
    (hvK : MapsTo v (Icc 0 T) K) {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ K) :
    MemLp (fun t ↦ Φ (v t)) ⊤ (volume.restrict (Ioo 0 T)) :=
  (hΦ.comp hv hvK).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self ⊤

private lemma memLp_top_mul {T : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (hg : MemLp g ⊤ (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ f t * g t) ⊤ (volume.restrict (Ioo 0 T)) := by
  obtain ⟨Cf, _, hCf⟩ := memLp_top_ae_bound hf
  obtain ⟨Cg, _, hCg⟩ := memLp_top_ae_bound hg
  refine memLp_top_of_bound (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Cf * Cg) ?_
  filter_upwards [hCf, hCg] with t htf htg
  simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul htf htg (abs_nonneg _) (by positivity)

private lemma memLp_top_gompertzRate {ξ θ T : ℝ} (hθ : 0 < θ) {sol : ℝ → ℝ}
    (hsol_cont : ContinuousOn sol (Icc 0 T)) (hsol_pos : ∀ t : ℝ, 0 < sol t) :
    MemLp (fun t ↦ gompertzRate ξ θ (sol t)) ⊤ (volume.restrict (Ioo 0 T)) := by
  have hrate_cont : ContinuousOn (gompertzRate ξ θ) (sol '' Icc 0 T) := by
    rintro _ ⟨t, _, rfl⟩
    have hne : sol t ≠ 0 := (hsol_pos t).ne'
    exact ((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_const.div continuousAt_id hne).log
        (div_ne_zero hθ.ne' hne))).continuousWithinAt
  exact memLp_top_comp_continuousOn hsol_cont (mapsTo_image _ _) hrate_cont

private lemma ac_log_div_const {θ t : ℝ} {v : ℝ → ℝ}
    (hvt_ac : AbsolutelyContinuousOnInterval v 0 t)
    (hv_ne0 : ∀ s ∈ uIcc 0 t, v s / θ ≠ 0) :
    AbsolutelyContinuousOnInterval (fun s ↦ Real.log (v s / θ)) 0 t :=
  AbsolutelyContinuousOnInterval.log
    ((hvt_ac.const_mul (1 / θ)).congr (fun s _ ↦ by change (1 / θ) * v s = v s / θ; ring)) hv_ne0

private lemma ac_exp_const_mul {T t ξ : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) {I : ℝ → ℝ}
    (hI_ac : AbsolutelyContinuousOnInterval I 0 T) :
    AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (ξ * I s)) 0 t := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc (Icc_subset_uIcc (left_mem_Icc.2 hT)) (Icc_subset_uIcc ht)
  exact AbsolutelyContinuousOnInterval.comp_of_contDiffAt
    ((hI_ac.mono hsub).const_mul ξ) (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt

private lemma w1infty_representative_eq_of_ac_uniq {T L₀ : ℝ} (hT : 0 < T)
    {sol : ℝ → ℝ} {rhs : ℝ → ℝ → ℝ}
    {L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤}
    (hinit : TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.W1p.gradient L t = rhs t (TauCeti.W1p.value L t))
    (huniq : ∀ {v : ℝ → ℝ}, ContinuousOn v (Icc 0 T) → v 0 = L₀ →
      (∀ t ∈ Ico 0 T, AbsolutelyContinuousOnInterval v 0 t) →
      (∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt v (rhs t (v t)) t) →
      ∀ t ∈ Icc 0 T, v t = sol t) :
    ∀ t : Icc (0 : ℝ) T, TauCeti.W1p.intervalRepresentativeL hT L t = sol t := by
  let v : ℝ → ℝ := fun s ↦ TauCeti.W1p.intervalRepresentativeL hT L (projIcc 0 T hT.le s)
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    ((TauCeti.W1p.intervalRepresentativeL hT L).continuous.comp continuous_projIcc).continuousOn
  have hv0 : v 0 = L₀ := by
    simpa [v, projIcc_of_mem hT.le (left_mem_Icc.2 hT.le)] using hinit
  have hv_ac : AbsolutelyContinuousOnInterval v 0 T :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hT L
  have hv_ac_sub : ∀ s ∈ Ico 0 T, AbsolutelyContinuousOnInterval v 0 s := fun s hs ↦
    hv_ac.mono (uIcc_subset_uIcc (Icc_subset_uIcc (left_mem_Icc.2 hT.le))
      (Icc_subset_uIcc ⟨hs.1, hs.2.le⟩))
  have hode_v : ∀ᵐ s ∂volume.restrict (Ioo 0 T), TauCeti.W1p.gradient L s = rhs s (v s) := by
    filter_upwards [hode, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT L] with s hs hvs
    rw [hs, hvs]
  have heq := huniq hv_cont hv0 hv_ac_sub (ae_hasDerivAt_intervalRepresentativeL_eq hT L hode_v)
  intro t
  simpa [v, projIcc_of_mem hT.le t.property] using heq t.val t.property

private lemma exists_unique_w1p_of_lip_and_ac {T L₀ : ℝ} (hT : 0 < T)
    {sol : ℝ → ℝ} {rhs : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hlip : LipschitzOnWith K sol (Icc 0 T)) (hinit_sol : sol 0 = L₀)
    (hderiv_sol : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt sol (rhs t (sol t)) t)
    (hrhs_mem : MemLp (fun t ↦ rhs t (sol t)) ⊤ (volume.restrict (Ioo 0 T)))
    (huniq : ∀ {v : ℝ → ℝ}, ContinuousOn v (Icc 0 T) → v 0 = L₀ →
      (∀ t ∈ Ico 0 T, AbsolutelyContinuousOnInterval v 0 t) →
      (∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt v (rhs t (v t)) t) →
      ∀ t ∈ Icc 0 T, v t = sol t) :
    ∃! L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤,
      TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        TauCeti.W1p.gradient L t = rhs t (TauCeti.W1p.value L t)) := by
  obtain ⟨L, hL_rep, hL_grad⟩ := w1p_top_of_lipschitzOn hT hlip hderiv_sol hrhs_mem
  have hL_init : TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀ := by
    rw [hL_rep ⟨0, left_mem_Icc.2 hT.le⟩, hinit_sol]
  have hL_val : (TauCeti.W1p.value L : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] sol := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT L,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]
    exact hL_rep ⟨t, Ioo_subset_Icc_self hmem⟩
  have hL_ode : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.W1p.gradient L t = rhs t (TauCeti.W1p.value L t) := by
    filter_upwards [hL_grad, hL_val] with t hgt hvt
    rw [hgt, hvt]
  refine ⟨L, ⟨hL_init, hL_ode⟩, ?_⟩
  rintro L' ⟨hL'_init, hL'_ode⟩
  exact TauCeti.W1p.intervalRepresentativeL_injective hT (ContinuousMap.ext fun t ↦
    (w1infty_representative_eq_of_ac_uniq hT hL'_init hL'_ode huniq t).trans (hL_rep t).symm)

private lemma bootstrap_open_set_eq_Icc {T : ℝ} (hT : 0 < T) (U : Set ℝ) (hU : IsOpen U)
    {v sol : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hsol_cont : ContinuousOn sol (Icc 0 T)) (h0 : v 0 ∈ U)
    (hsol_in : ∀ t ∈ Icc 0 T, sol t ∈ U)
    (hlocal : ∀ t₁ : ℝ, t₁ = sSup {t ∈ Icc (0 : ℝ) T | ∀ s ∈ Icc (0 : ℝ) t, v s ∈ U} →
      0 < t₁ → t₁ ≤ T → ∀ t ∈ Ico 0 t₁,
        (∃ u ∈ {t ∈ Icc (0 : ℝ) T | ∀ s ∈ Icc (0 : ℝ) t, v s ∈ U}, t < u) →
        v t = sol t) :
    ∀ t ∈ Icc 0 T, v t = sol t := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) T | ∀ s ∈ Icc (0 : ℝ) t, v s ∈ U}
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.2 hT.le, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1]; exact h0⟩
  have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
  have ht₁_le : sSup S ≤ T := csSup_le hS_ne fun t ht ↦ ht.1.2
  have hev0 := (hv_cont 0 (left_mem_Icc.2 hT.le)).eventually (hU.mem_nhds h0)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev0
  obtain ⟨δ, hδ, hδ_mem⟩ := hev0
  let t₀ : ℝ := min T (δ / 2)
  have ht₀_pos : 0 < t₀ := lt_min hT (half_pos hδ)
  have ht₀S : t₀ ∈ S := ⟨⟨ht₀_pos.le, min_le_left _ _⟩, fun s hs ↦ hδ_mem
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)),
      ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩⟩
  let t₁ : ℝ := sSup S
  have ht₁_pos : 0 < t₁ := ht₀_pos.trans_le (le_csSup hS_bdd ht₀S)
  have ht₁_Icc : t₁ ∈ Icc 0 T := ⟨ht₁_pos.le, ht₁_le⟩
  have h_eq_lt : ∀ t ∈ Ico 0 t₁, v t = sol t := fun t ht ↦
    hlocal t₁ rfl ht₁_pos ht₁_le t ht (exists_lt_of_lt_csSup hS_ne ht.2)
  have h_eq_t₁ : v t₁ = sol t₁ := by
    have hsub_left : Ioo 0 t₁ ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₁_le⟩
    have hnebot : (𝓝[Ioo 0 t₁] t₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₁_pos.ne]
      exact right_mem_Icc.2 ht₁_pos.le
    exact tendsto_nhds_unique
      (((hv_cont t₁ ht₁_Icc).tendsto.mono_left (nhdsWithin_mono t₁ hsub_left)).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo 0 t₁) ↦ h_eq_lt s ⟨hs.1.le, hs.2⟩))
      ((hsol_cont t₁ ht₁_Icc).tendsto.mono_left (nhdsWithin_mono t₁ hsub_left))
  have ht₁_in : v t₁ ∈ U := h_eq_t₁ ▸ hsol_in t₁ ht₁_Icc
  have ht₁_S : t₁ ∈ S := ⟨ht₁_Icc, fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hst₁
    · exact ht₁_in
    · rw [h_eq_lt s ⟨hs.1, hst₁⟩]; exact hsol_in s ⟨hs.1, hst₁.le.trans ht₁_le⟩⟩
  have ht₁_eq_T : t₁ = T := by
    by_contra hne
    have ht₁_lt_T : t₁ < T := lt_of_le_of_ne ht₁_le hne
    have hev_t₁ := (hv_cont t₁ ht₁_Icc).eventually (hU.mem_nhds ht₁_in)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev_t₁
    obtain ⟨δ', hδ', hδ'_mem⟩ := hev_t₁
    let t₂ : ℝ := min T (t₁ + δ' / 2)
    have ht₁_lt_t₂ : t₁ < t₂ := lt_min ht₁_lt_T (by linarith)
    have ht₂_S : t₂ ∈ S := ⟨⟨ht₁_pos.le.trans ht₁_lt_t₂.le, min_le_left _ _⟩, fun s hs ↦ by
      rcases le_or_gt s t₁ with hst₁ | ht₁s
      · exact ht₁_S.2 s ⟨hs.1, hst₁⟩
      · refine hδ'_mem ⟨?_, ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht₁s)]
        exact (sub_le_sub_right hs.2 t₁).trans_lt (by
          calc t₂ - t₁ ≤ (t₁ + δ' / 2) - t₁ := sub_le_sub_right (min_le_right _ _) t₁
            _ = δ' / 2 := by ring
            _ < δ' := half_lt_self hδ')⟩
    exact absurd (le_csSup hS_bdd ht₂_S) (not_le_of_gt ht₁_lt_t₂)
  intro t ht
  rcases ht.2.eq_or_lt with rfl | htT
  · exact ht₁_eq_T ▸ h_eq_t₁
  · exact h_eq_lt t ⟨ht.1, ht₁_eq_T ▸ htT⟩

private lemma const_of_ae_hasDerivAt_zero_Ioo {T t c₀ : ℝ} {z : ℝ → ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ T)
    (hz_ac : AbsolutelyContinuousOnInterval z 0 t) (hz0 : z 0 = c₀)
    {P₁ P₂ : ℝ → Prop}
    (hP₁ : ∀ᵐ s, s ∈ Ioo 0 T → P₁ s) (hP₂ : ∀ᵐ s, s ∈ Ioo 0 T → P₂ s)
    (hderiv : ∀ s ∈ Ioo 0 t, P₁ s → P₂ s → HasDerivAt z 0 s) :
    z t = c₀ := by
  have hz_deriv : ∀ᵐ s, s ∈ uIcc 0 t → HasDerivAt z 0 s := by
    filter_upwards [hP₁, hP₂, volume.ae_ne 0, volume.ae_ne t] with s hs₁ hs₂ hs0 hst hs
    rw [uIcc_of_le ht0] at hs
    have hs0t : s ∈ Ioo 0 t := ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hst⟩
    have hsT : s ∈ Ioo 0 T := ⟨hs0t.1, hs0t.2.trans_le ht_le⟩
    exact hderiv s hs0t (hs₁ hsT) (hs₂ hsT)
  obtain ⟨C, hC⟩ := hz_ac.const_of_ae_hasDerivAt_zero hz_deriv
  exact ((hC t right_mem_uIcc).trans (hC 0 left_mem_uIcc).symm).trans hz0

private lemma integral_exp_linear_sub (a b : ℝ) :
    ∫ s in a..b, Real.exp (s - 2) = Real.exp (b - 2) - Real.exp (a - 2) := by
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun x ↦ Real.exp (x - 2)) (Real.exp (s - 2)) s :=
    fun s _ ↦ by simpa using ((hasDerivAt_id s).sub_const 2).exp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)

end Helpers

/-! ### Basic Properties of the Gompertz–Norton–Simon Solution -/

section GompertzProperties

/-- At $t = 0$, `gompertzNortonSimonSol` evaluates to $L_0$ whenever $0 < \theta$ and $0 < L_0$. -/
@[simp]
theorem gompertzNortonSimonSol_zero (ξ : ℝ) {θ L₀ : ℝ} (hθ : 0 < θ) (hL₀ : 0 < L₀)
    (ρ : ℝ → ℝ) :
    gompertzNortonSimonSol ξ θ L₀ ρ 0 = L₀ := by
  rw [gompertzNortonSimonSol_def, integral_same, mul_zero, Real.exp_zero, mul_one,
    Real.exp_log (div_pos hL₀ hθ), mul_div_cancel₀ _ hθ.ne']

/-- The Gompertz–Norton–Simon trajectory is strictly positive for $0 < \theta$. -/
theorem gompertzNortonSimonSol_pos (ξ : ℝ) {θ : ℝ} (hθ : 0 < θ) (L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    0 < gompertzNortonSimonSol ξ θ L₀ ρ t := by
  rw [gompertzNortonSimonSol_def]
  exact mul_pos hθ (Real.exp_pos _)

/-- The Gompertz–Norton–Simon trajectory stays strictly below the carrying capacity $\theta$
whenever $0 < L_0 < \theta$. -/
theorem gompertzNortonSimonSol_lt_theta (ξ : ℝ) {θ L₀ : ℝ} (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (ρ : ℝ → ℝ) (t : ℝ) :
    gompertzNortonSimonSol ξ θ L₀ ρ t < θ := by
  have hθ : 0 < θ := hL₀_pos.trans hL₀_lt
  rw [gompertzNortonSimonSol_def]
  have hlog : Real.log (L₀ / θ) < 0 :=
    Real.log_neg (div_pos hL₀_pos hθ) ((div_lt_one hθ).2 hL₀_lt)
  have hexp_lt :
      Real.exp (Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s))) < 1 :=
    Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hlog (Real.exp_pos _))
  simpa using mul_lt_mul_of_pos_left hexp_lt hθ

/-- Continuity of `gompertzNortonSimonSol` on `[0, T]` for $\rho \in L^\infty(0, T)$. -/
theorem continuousOn_gompertzNortonSimonSol (ξ θ L₀ : ℝ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ContinuousOn (gompertzNortonSimonSol ξ θ L₀ ρ) (Icc 0 T) := by
  have hint : IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 T :=
    intervalIntegrable_const.sub (memLp_top_intervalIntegrable hT hρ)
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, (1 - ρ s)) (Icc 0 T) := by
    simpa [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint (uIcc_of_le hT ▸ left_mem_Icc.2 hT)
  have hinner : ContinuousOn
      (fun t ↦ Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s))) (Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hprim))
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hinner)

/-- Lipschitz continuity of `gompertzNortonSimonSol` on `[0, T]` for $\rho \in L^\infty(0, T)$. -/
theorem lipschitzOnWith_gompertzNortonSimonSol {ξ θ L₀ : ℝ} (hθ : 0 < θ) (hL₀_pos : 0 < L₀)
    (hL₀_lt : L₀ < θ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (gompertzNortonSimonSol ξ θ L₀ ρ) (Icc 0 T) := by
  obtain ⟨M, _, hprim_bound, hI_lip_all⟩ := one_sub_integrable_and_bound hT hρ
  let B₁ : ℝ := |ξ| * (M * T)
  let K_real : ℝ := θ * (|Real.log (L₀ / θ)| * (Real.exp B₁ * (|ξ| * M)))
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨⟨K_real, hK_nn⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  let I : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, (1 - ρ r)
  have hI_lip : |I s - I t| ≤ M * |s - t| := hI_lip_all s hs t ht
  have hlog_nonpos : Real.log (L₀ / θ) ≤ 0 :=
    (Real.log_neg (div_pos hL₀_pos hθ) ((div_lt_one hθ).2 hL₀_lt)).le
  have hle_zero : ∀ u : ℝ, Real.log (L₀ / θ) * Real.exp (-ξ * I u) ≤ 0 := fun u ↦
    mul_nonpos_of_nonpos_of_nonneg hlog_nonpos (Real.exp_pos _).le
  have hB₁ : ∀ u ∈ Icc 0 T, -ξ * I u ≤ B₁ := fun u hu ↦
    (le_abs_self (-ξ * I u)).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hprim_bound u hu) (abs_nonneg ξ))
  have h1 := abs_exp_sub_exp_le (hle_zero s) (hle_zero t)
  have h2 := abs_exp_sub_exp_le (hB₁ s hs) (hB₁ t ht)
  rw [Real.dist_eq, Real.dist_eq, gompertzNortonSimonSol_def, gompertzNortonSimonSol_def,
    ← mul_sub, abs_mul, abs_of_pos hθ]
  calc θ * |Real.exp (Real.log (L₀ / θ) * Real.exp (-ξ * I s)) -
          Real.exp (Real.log (L₀ / θ) * Real.exp (-ξ * I t))|
      ≤ θ * (Real.exp 0 * |Real.log (L₀ / θ) * Real.exp (-ξ * I s) -
          Real.log (L₀ / θ) * Real.exp (-ξ * I t)|) := by gcongr
    _ = θ * (|Real.log (L₀ / θ)| * |Real.exp (-ξ * I s) - Real.exp (-ξ * I t)|) := by
        rw [Real.exp_zero, one_mul, ← mul_sub, abs_mul]
    _ ≤ θ * (|Real.log (L₀ / θ)| * (Real.exp B₁ * (|ξ| * (M * |s - t|)))) := by
        gcongr; refine h2.trans ?_; rw [abs_neg_mul_sub_neg_mul]; gcongr
    _ = (⟨K_real, hK_nn⟩ : ℝ≥0) * |s - t| := by dsimp [K_real]; ring

end GompertzProperties

/-! ### Theorem 1: Gompertz–Norton–Simon Well-Posedness in $W^{1,\infty}(0, T)$ and $C^{0,1}[0, T]$
-/

section GompertzWellPosedness

private lemma gompertzNortonSimonSol_ae_hasDerivAt {ξ θ L₀ : ℝ} (hθ : 0 < θ)
    {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (gompertzNortonSimonSol ξ θ L₀ ρ)
        (gompertzRate ξ θ (gompertzNortonSimonSol ξ θ L₀ ρ t) * (1 - ρ t)) t := by
  have hint : IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 T :=
    intervalIntegrable_const.sub (memLp_top_intervalIntegrable hT.le hρ)
  filter_upwards [ae_hasDerivAt_primitive_Ioo hT hint] with t ht hmem
  let e : ℝ → ℝ := fun u ↦ Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..u, (1 - ρ s))
  have he_deriv : HasDerivAt e (e t * (-ξ * (1 - ρ t))) t := by
    convert (((ht hmem).const_mul (-ξ)).exp).const_mul (Real.log (L₀ / θ)) using 1
    dsimp [e]; ring
  have hsol : gompertzNortonSimonSol ξ θ L₀ ρ = fun u ↦ θ * Real.exp (e u) := by
    ext u; simp [gompertzNortonSimonSol_def, e]
  rw [hsol]
  convert (he_deriv.exp).const_mul θ using 1
  have hlog : Real.log (θ / (θ * Real.exp (e t))) = -e t := by
    rw [div_mul_eq_div_div, div_self hθ.ne', one_div, Real.log_inv, Real.log_exp]
  rw [gompertzRate_def, hlog]; ring

private lemma eq_gompertzNortonSimonSol_of_ac_ivp {ξ θ L₀ : ℝ} (hθ : 0 < θ) (hL₀_pos : 0 < L₀)
    (hL₀_lt : L₀ < θ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T)))
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : v 0 = L₀)
    (hv_ac_sub : ∀ t ∈ Ico 0 T, AbsolutelyContinuousOnInterval v 0 t)
    (hv_deriv : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt v (gompertzRate ξ θ (v t) * (1 - ρ t)) t) :
    ∀ t ∈ Icc 0 T, v t = gompertzNortonSimonSol ξ θ L₀ ρ t := by
  have hint : IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 T :=
    intervalIntegrable_const.sub (memLp_top_intervalIntegrable hT.le hρ)
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (1 - ρ s)
  have hI_ac : AbsolutelyContinuousOnInterval I 0 T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT.le])
  have hI_deriv := ae_hasDerivAt_primitive_Ioo hT hint
  refine bootstrap_open_set_eq_Icc hT (Ioo 0 θ) isOpen_Ioo hv_cont
    (continuousOn_gompertzNortonSimonSol ξ θ L₀ hT.le hρ) (hv0 ▸ ⟨hL₀_pos, hL₀_lt⟩)
    (fun t _ ↦ ⟨gompertzNortonSimonSol_pos ξ hθ L₀ ρ t,
      gompertzNortonSimonSol_lt_theta ξ hL₀_pos hL₀_lt ρ t⟩)
    fun t₁ _ _ ht₁_le t ht ⟨u, huS, htu⟩ ↦ ?_
  have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans ht₁_le⟩
  have hv_in : ∀ s ∈ uIcc 0 t, v s ∈ Ioo 0 θ := fun s hs ↦
    huS.2 s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans htu.le⟩
  have hv_ne0 : ∀ s ∈ uIcc 0 t, v s / θ ≠ 0 := fun s hs ↦ div_ne_zero (hv_in s hs).1.ne' hθ.ne'
  have hvt_ac : AbsolutelyContinuousOnInterval v 0 t := hv_ac_sub t ⟨ht.1, ht.2.trans_le ht₁_le⟩
  let y : ℝ → ℝ := fun s ↦ Real.log (v s / θ)
  let E : ℝ → ℝ := fun s ↦ Real.exp (ξ * I s)
  let z : ℝ → ℝ := fun s ↦ y s * E s
  have hy_ac := ac_log_div_const hvt_ac hv_ne0
  have hE_ac := ac_exp_const_mul (ξ := ξ) hT.le ht_Icc hI_ac
  have hzt : z t = Real.log (L₀ / θ) := by
    refine const_of_ae_hasDerivAt_zero_Ioo ht.1 (ht.2.le.trans ht₁_le) (hy_ac.mul hE_ac)
      (by simp [z, y, E, I, hv0]) hv_deriv hI_deriv fun s hs hvs hIs ↦ ?_
    have hs_u : s ∈ uIcc 0 t := uIcc_of_le ht.1 ▸ Ioo_subset_Icc_self hs
    have hvs_in := hv_in s hs_u
    have hy' : HasDerivAt y ((gompertzRate ξ θ (v s) * (1 - ρ s)) / v s) s := by
      convert (hvs.div_const θ).log (hv_ne0 s hs_u) using 1
      field_simp [hθ.ne', hvs_in.1.ne']
    have hE' : HasDerivAt E (ξ * (1 - ρ s) * E s) s := by
      convert (hIs.const_mul ξ).exp using 1; dsimp [E]; ring
    convert hy'.mul hE' using 1
    have hlog_inv : Real.log (v s / θ) = -Real.log (θ / v s) := by rw [← Real.log_inv, inv_div]
    rw [gompertzRate_def]
    change 0 = ξ * v s * Real.log (θ / v s) * (1 - ρ s) / v s * E s +
      Real.log (v s / θ) * (ξ * (1 - ρ s) * E s)
    rw [hlog_inv]; field_simp [hvs_in.1.ne']; ring
  have hyt : y t = Real.log (L₀ / θ) * Real.exp (-ξ * I t) := by
    simpa [neg_mul] using mul_exp_cancel (a := y t) (b := Real.log (L₀ / θ)) (x := ξ * I t) hzt
  have hvt_pos : 0 < v t := (hv_in t right_mem_uIcc).1
  calc
    v t = θ * (v t / θ) := (mul_div_cancel₀ _ hθ.ne').symm
    _ = θ * Real.exp (y t) := by rw [Real.exp_log (div_pos hvt_pos hθ)]
    _ = gompertzNortonSimonSol ξ θ L₀ ρ t := by rw [hyt, gompertzNortonSimonSol_def]

/-- Every $W^{1,\infty}(0, T)$ solution of the Gompertz–Norton–Simon Cauchy problem has continuous
representative equal everywhere on `[0, T]` to `gompertzNortonSimonSol ξ θ L₀ ρ`. -/
theorem gompertzNortonSimon_w1infty_representative_eq {ξ θ L₀ T : ℝ}
    (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T)))
    {L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤}
    (hinit : TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.W1p.gradient L t = gompertzRate ξ θ (TauCeti.W1p.value L t) * (1 - ρ t)) :
    ∀ t : Icc (0 : ℝ) T,
      TauCeti.W1p.intervalRepresentativeL hT L t = gompertzNortonSimonSol ξ θ L₀ ρ t :=
  w1infty_representative_eq_of_ac_uniq (rhs := fun t y ↦ gompertzRate ξ θ y * (1 - ρ t))
    hT hinit hode (eq_gompertzNortonSimonSol_of_ac_ivp hθ hL₀_pos hL₀_lt hT hρ)

/-- Existence and uniqueness in $W^{1,\infty}(0, T)$ of the solution to the Gompertz–Norton–Simon
Cauchy problem for any growth rate $\xi \in \mathbb{R}$, carrying capacity $\theta > 0$, initial
volume $L_0 \in (0, \theta)$, horizon $T > 0$, and therapy profile $\rho \in L^\infty(0, T)$. -/
theorem existsUnique_w1infty_gompertzNortonSimon (ξ : ℝ) {θ L₀ T : ℝ}
    (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃! L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤,
      TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        TauCeti.W1p.gradient L t = gompertzRate ξ θ (TauCeti.W1p.value L t) * (1 - ρ t)) := by
  obtain ⟨K, hlip⟩ := lipschitzOnWith_gompertzNortonSimonSol (ξ := ξ) hθ hL₀_pos hL₀_lt hT.le hρ
  have hderiv := gompertzNortonSimonSol_ae_hasDerivAt (ξ := ξ) (L₀ := L₀) hθ hT hρ
  have hrate_mem := memLp_top_gompertzRate (ξ := ξ) hθ
    (continuousOn_gompertzNortonSimonSol ξ θ L₀ hT.le hρ)
    (fun t ↦ gompertzNortonSimonSol_pos ξ hθ L₀ ρ t)
  have hderiv_mem : MemLp
      (fun t ↦ gompertzRate ξ θ (gompertzNortonSimonSol ξ θ L₀ ρ t) * (1 - ρ t)) ⊤
      (volume.restrict (Ioo 0 T)) :=
    memLp_top_mul hrate_mem ((memLp_top_const (1 : ℝ)).sub hρ)
  exact exists_unique_w1p_of_lip_and_ac (rhs := fun t y ↦ gompertzRate ξ θ y * (1 - ρ t))
    hT hlip (gompertzNortonSimonSol_zero ξ hθ hL₀_pos ρ) hderiv hderiv_mem
    (eq_gompertzNortonSimonSol_of_ac_ivp hθ hL₀_pos hL₀_lt hT hρ)

/-- Existence and uniqueness in $W^{1,\infty}(0, T)$ of the solution to the Gompertz–Norton–Simon
Cauchy problem for $\rho \in L^\infty(0, T)$ given directly as a bundled `Lp` element. -/
theorem existsUnique_w1infty_gompertzNortonSimon_lp (ξ : ℝ) {θ L₀ T : ℝ}
    (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hT : 0 < T)
    (ρ : Lp ℝ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃! L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤,
      TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        TauCeti.W1p.gradient L t = gompertzRate ξ θ (TauCeti.W1p.value L t) * (1 - ρ t)) :=
  existsUnique_w1infty_gompertzNortonSimon ξ hθ hL₀_pos hL₀_lt hT (Lp.memLp ρ)

/-- Existence and uniqueness in $C^{0,1}[0, T]$ of a Lipschitz solution on `[0, T]` to the
Gompertz–Norton–Simon Cauchy problem, agreeing with `gompertzNortonSimonSol ξ θ L₀ ρ` on `[0, T]`.
-/
theorem existsUnique_lipschitz_gompertzNortonSimon {ξ θ L₀ T : ℝ}
    (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    (∃ K : ℝ≥0, LipschitzOnWith K (gompertzNortonSimonSol ξ θ L₀ ρ) (Icc 0 T)) ∧
      gompertzNortonSimonSol ξ θ L₀ ρ 0 = L₀ ∧
      (∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt (gompertzNortonSimonSol ξ θ L₀ ρ)
        (gompertzRate ξ θ (gompertzNortonSimonSol ξ θ L₀ ρ t) * (1 - ρ t)) t) ∧
      (∀ v : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzOnWith K v (Icc 0 T)) → v 0 = L₀ →
        (∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt v (gompertzRate ξ θ (v t) * (1 - ρ t)) t) →
        ∀ t ∈ Icc 0 T, v t = gompertzNortonSimonSol ξ θ L₀ ρ t) := by
  refine ⟨lipschitzOnWith_gompertzNortonSimonSol hθ hL₀_pos hL₀_lt hT.le hρ,
    gompertzNortonSimonSol_zero ξ hθ hL₀_pos ρ,
    gompertzNortonSimonSol_ae_hasDerivAt hθ hT hρ, ?_⟩
  intro v ⟨K, hvlip⟩ hv0 hvderiv t ht
  have hv_ac : ∀ s ∈ Ico 0 T, AbsolutelyContinuousOnInterval v 0 s := fun s hs ↦ by
    have hlip_s : LipschitzOnWith K v (uIcc 0 s) := by
      rw [uIcc_of_le hs.1]
      exact hvlip.mono (Icc_subset_Icc le_rfl hs.2.le)
    exact hlip_s.absolutelyContinuousOnInterval
  exact eq_gompertzNortonSimonSol_of_ac_ivp hθ hL₀_pos hL₀_lt hT hρ hvlip.continuousOn hv0 hv_ac
    hvderiv t ht

end GompertzWellPosedness

/-! ### Equivalences for $(P_1)$ and $(P_2)$ -/

section OptimizationEquivalences

/-- For $L_0 \in (0, \theta)$ and $\xi > 0$, ordering terminal Gompertz–Norton–Simon tumor volumes
$L_1(T) \le L_2(T)$ is equivalent to the reverse ordering $\int_0^T \rho_2 \le \int_0^T \rho_1$ of
cumulative therapy integrals. -/
theorem gompertzNortonSimonSol_le_iff_integral_ge {ξ θ L₀ T : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : IntervalIntegrable ρ₁ volume 0 T)
    (hρ₂ : IntervalIntegrable ρ₂ volume 0 T) :
    gompertzNortonSimonSol ξ θ L₀ ρ₁ T ≤ gompertzNortonSimonSol ξ θ L₀ ρ₂ T ↔
      ∫ s in (0 : ℝ)..T, ρ₂ s ≤ ∫ s in (0 : ℝ)..T, ρ₁ s := by
  have hlog := Real.log_neg (div_pos hL₀_pos hθ) ((div_lt_one hθ).2 hL₀_lt)
  simp only [gompertzNortonSimonSol_def, mul_le_mul_iff_right₀ hθ, Real.exp_le_exp,
    mul_le_mul_left_of_neg hlog, integral_one_sub_eq hρ₁, integral_one_sub_eq hρ₂,
    mul_le_mul_left_of_neg (neg_lt_zero.2 hξ)]
  constructor <;> intro h <;> linarith

/-- Strict terminal comparison equivalence for Gompertz–Norton–Simon trajectories:
$L_1(T) < L_2(T)$ if and only if $\int_0^T \rho_2(s)\,ds < \int_0^T \rho_1(s)\,ds$. -/
theorem gompertzNortonSimonSol_lt_iff_integral_gt {ξ θ L₀ T : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : IntervalIntegrable ρ₁ volume 0 T)
    (hρ₂ : IntervalIntegrable ρ₂ volume 0 T) :
    gompertzNortonSimonSol ξ θ L₀ ρ₁ T < gompertzNortonSimonSol ξ θ L₀ ρ₂ T ↔
      ∫ s in (0 : ℝ)..T, ρ₂ s < ∫ s in (0 : ℝ)..T, ρ₁ s := by
  have hlog := Real.log_neg (div_pos hL₀_pos hθ) ((div_lt_one hθ).2 hL₀_lt)
  simp only [gompertzNortonSimonSol_def, mul_lt_mul_iff_right₀ hθ, Real.exp_lt_exp,
    mul_lt_mul_left_of_neg hlog, integral_one_sub_eq hρ₁, integral_one_sub_eq hρ₂,
    mul_lt_mul_left_of_neg (neg_lt_zero.2 hξ)]
  constructor <;> intro h <;> linarith

/-- The palliative terminal tumor threshold $L(T) \le L_*$ holds if and only if
$\int_0^T \rho(s)\,ds \ge T + T_R$, where $T_R = \xi^{-1} \log(\log(L_* / \theta) /
\log(L_0 / \theta))$. -/
theorem gompertzNortonSimonSol_le_threshold_iff {ξ θ L₀ LStar T : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (hLStar_pos : 0 < LStar) (hLStar_lt : LStar < θ)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 T) :
    gompertzNortonSimonSol ξ θ L₀ ρ T ≤ LStar ↔
      T + thresholdShift ξ θ L₀ LStar ≤ ∫ s in (0 : ℝ)..T, ρ s := by
  have hlog₀ : Real.log (L₀ / θ) < 0 :=
    Real.log_neg (div_pos hL₀_pos hθ) ((div_lt_one hθ).2 hL₀_lt)
  have hlogStar : Real.log (LStar / θ) < 0 :=
    Real.log_neg (div_pos hLStar_pos hθ) ((div_lt_one hθ).2 hLStar_lt)
  have hratio_pos : 0 < Real.log (LStar / θ) / Real.log (L₀ / θ) :=
    div_pos_of_neg_of_neg hlogStar hlog₀
  rw [gompertzNortonSimonSol_def, thresholdShift_def]
  calc
    θ * Real.exp (Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..T, (1 - ρ s))) ≤ LStar
      ↔ Real.exp (Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..T, (1 - ρ s))) ≤
          LStar / θ := by rw [← le_div_iff₀' hθ]
    _ ↔ Real.log (L₀ / θ) * Real.exp (-ξ * ∫ s in (0 : ℝ)..T, (1 - ρ s)) ≤
          Real.log (LStar / θ) := by
          rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos hLStar_pos hθ), Real.log_exp]
    _ ↔ Real.log (LStar / θ) / Real.log (L₀ / θ) ≤
          Real.exp (-ξ * ∫ s in (0 : ℝ)..T, (1 - ρ s)) := by
          rw [div_le_iff_of_neg' hlog₀]
    _ ↔ Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ)) ≤
          -ξ * ∫ s in (0 : ℝ)..T, (1 - ρ s) := by
          rw [← Real.log_le_log_iff hratio_pos (Real.exp_pos _), Real.log_exp]
    _ ↔ (1 / ξ) * Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ)) ≤
          -(∫ s in (0 : ℝ)..T, (1 - ρ s)) := by
          have h1 : (1 / ξ) * Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ)) ≤
              -(∫ s in (0 : ℝ)..T, (1 - ρ s)) ↔
              Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ)) ≤
              ξ * (-(∫ s in (0 : ℝ)..T, (1 - ρ s))) := by
            rw [one_div, inv_mul_le_iff₀ hξ]
          simpa [mul_neg, neg_mul] using h1.symm
    _ ↔ T + (1 / ξ) * Real.log (Real.log (LStar / θ) / Real.log (L₀ / θ)) ≤
          ∫ s in (0 : ℝ)..T, ρ s := by
          rw [integral_one_sub_eq hρ]
          constructor <;> intro h <;> linarith

end OptimizationEquivalences

/-! ### Remark 1(i): Generalized Logistic / Richards–Norton–Simon ODE -/

section RichardsModel

private lemma richards_base_gt_one (ξ : ℝ) {θ γ L₀ : ℝ} (hL₀_pos : 0 < L₀)
    (hL₀_lt : L₀ < θ) (hγ : 0 < γ) (ρ : ℝ → ℝ) (t : ℝ) :
    1 < 1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s)) := by
  have h1 : 1 < θ / L₀ := (one_lt_div hL₀_pos).2 hL₀_lt
  have hpow : 1 < (θ / L₀) ^ γ := Real.one_lt_rpow h1 hγ
  have hterm : 0 < ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s)) :=
    mul_pos (sub_pos.2 hpow) (Real.exp_pos _)
  linarith

private lemma richardsNortonSimonSol_zero (ξ θ : ℝ) {γ L₀ : ℝ} (hγ : γ ≠ 0) (hL₀ : 0 ≤ L₀)
    (hθ : 0 < θ) (ρ : ℝ → ℝ) :
    richardsNortonSimonSol ξ θ γ L₀ ρ 0 = L₀ := by
  rw [richardsNortonSimonSol_def, integral_same, mul_zero, Real.exp_zero, mul_one,
    add_sub_cancel, ← Real.rpow_mul (div_nonneg hθ.le hL₀), mul_neg, mul_one_div_cancel hγ,
    Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hθ.ne']

private lemma richardsNortonSimonSol_pos (ξ : ℝ) {θ γ L₀ : ℝ} (hθ : 0 < θ) (hL₀_pos : 0 < L₀)
    (hL₀_lt : L₀ < θ) (hγ : 0 < γ) (ρ : ℝ → ℝ) (t : ℝ) :
    0 < richardsNortonSimonSol ξ θ γ L₀ ρ t := by
  rw [richardsNortonSimonSol_def]
  exact mul_pos hθ (Real.rpow_pos_of_pos
    (zero_lt_one.trans (richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ t)) _)

private lemma richardsNortonSimonSol_lt_theta (ξ : ℝ) {θ γ L₀ : ℝ} (hθ : 0 < θ)
    (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hγ : 0 < γ) (ρ : ℝ → ℝ) (t : ℝ) :
    richardsNortonSimonSol ξ θ γ L₀ ρ t < θ := by
  rw [richardsNortonSimonSol_def]
  have hbase : 1 < 1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s)) :=
    richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ t
  have hpow : (1 + ((θ / L₀) ^ γ - 1) *
      Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s))) ^ (-(1 / γ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hbase (neg_lt_zero.2 (one_div_pos.2 hγ))
  simpa using mul_lt_mul_of_pos_left hpow hθ

private lemma continuousOn_richardsNortonSimonSol (ξ θ γ L₀ : ℝ) (hL₀_pos : 0 < L₀)
    (hL₀_lt : L₀ < θ) (hγ : 0 < γ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ContinuousOn (richardsNortonSimonSol ξ θ γ L₀ ρ) (Icc 0 T) := by
  have hint : IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 T :=
    intervalIntegrable_const.sub (memLp_top_intervalIntegrable hT hρ)
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, (1 - ρ s)) (Icc 0 T) := by
    simpa [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint (uIcc_of_le hT ▸ left_mem_Icc.2 hT)
  let base : ℝ → ℝ := fun t ↦
    1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s))
  have hbase_cont : ContinuousOn base (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim)))
  have hpow_cont : ContinuousOn (fun t ↦ base t ^ (-(1 / γ))) (Icc 0 T) := fun t ht ↦
    (hbase_cont t ht).rpow_const (Or.inl (zero_lt_one.trans
      (richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ t)).ne')
  exact continuousOn_const.mul hpow_cont

private lemma lipschitzOnWith_richardsNortonSimonSol {ξ θ γ L₀ : ℝ} (hθ : 0 < θ)
    (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hγ : 0 < γ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (richardsNortonSimonSol ξ θ γ L₀ ρ) (Icc 0 T) := by
  obtain ⟨M, _, hprim_bound, hI_lip_all⟩ := one_sub_integrable_and_bound hT hρ
  let B₁ : ℝ := |ξ| * (M * T)
  let p : ℝ := -(1 / γ)
  have hrpow_lip : LipschitzOnWith (|p|).toNNReal (fun x : ℝ ↦ x ^ p) (Ici 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_ (convex_Ici 1)
    · intro x (hx : 1 ≤ x)
      exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith))).differentiableAt
    · intro x (hx : 1 ≤ x)
      have hx_pos : 0 < x := by linarith
      rw [(Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.norm_eq_abs, abs_mul, Real.coe_toNNReal _ (abs_nonneg p)]
      have hle : |x ^ (p - 1)| ≤ 1 := by
        rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx (by dsimp [p]; linarith [one_div_pos.2 hγ])
      exact mul_le_of_le_one_right (abs_nonneg p) hle
  let c : ℝ := (θ / L₀) ^ γ - 1
  have hc_nonneg : 0 ≤ c := sub_nonneg.2 (Real.one_lt_rpow ((one_lt_div hL₀_pos).2 hL₀_lt) hγ).le
  let K_real : ℝ := θ * (|p| * (c * (Real.exp B₁ * (|ξ| * M))))
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨⟨K_real, hK_nn⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  let I : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, (1 - ρ r)
  have hI_lip : |I s - I t| ≤ M * |s - t| := hI_lip_all s hs t ht
  have hB₁ : ∀ u ∈ Icc 0 T, -ξ * I u ≤ B₁ := fun u hu ↦
    (le_abs_self (-ξ * I u)).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hprim_bound u hu) (abs_nonneg ξ))
  have hbase_ge : ∀ u : ℝ, (1 : ℝ) ≤ 1 + c * Real.exp (-ξ * I u) := fun u ↦
    (richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ u).le
  have hrpow := hrpow_lip.dist_le_mul (1 + c * Real.exp (-ξ * I s)) (hbase_ge s)
    (1 + c * Real.exp (-ξ * I t)) (hbase_ge t)
  simp only [Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg p)] at hrpow
  have hexp := abs_exp_sub_exp_le (hB₁ s hs) (hB₁ t ht)
  rw [Real.dist_eq, Real.dist_eq, richardsNortonSimonSol_def, richardsNortonSimonSol_def,
    ← mul_sub, abs_mul, abs_of_pos hθ]
  calc θ * |(1 + c * Real.exp (-ξ * I s)) ^ p - (1 + c * Real.exp (-ξ * I t)) ^ p|
      ≤ θ * (|p| * |(1 + c * Real.exp (-ξ * I s)) - (1 + c * Real.exp (-ξ * I t))|) := by gcongr
    _ = θ * (|p| * (c * |Real.exp (-ξ * I s) - Real.exp (-ξ * I t)|)) := by
        have hsub : (1 + c * Real.exp (-ξ * I s)) - (1 + c * Real.exp (-ξ * I t)) =
            c * (Real.exp (-ξ * I s) - Real.exp (-ξ * I t)) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hc_nonneg]
    _ ≤ θ * (|p| * (c * (Real.exp B₁ * (|ξ| * (M * |s - t|))))) := by
        gcongr; refine hexp.trans ?_; rw [abs_neg_mul_sub_neg_mul]; gcongr
    _ = (⟨K_real, hK_nn⟩ : ℝ≥0) * |s - t| := by dsimp [K_real]; ring

private lemma richardsNortonSimonSol_ae_hasDerivAt {ξ θ γ L₀ : ℝ} (hθ : 0 < θ)
    (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hγ : 0 < γ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (richardsNortonSimonSol ξ θ γ L₀ ρ)
        (richardsRate ξ θ γ (richardsNortonSimonSol ξ θ γ L₀ ρ t) * (1 - ρ t)) t := by
  have hint : IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 T :=
    intervalIntegrable_const.sub (memLp_top_intervalIntegrable hT.le hρ)
  filter_upwards [ae_hasDerivAt_primitive_Ioo hT hint] with t ht hmem
  have hI := ht hmem
  let c : ℝ := (θ / L₀) ^ γ - 1
  let B : ℝ → ℝ := fun u ↦ 1 + c * Real.exp (-ξ * ∫ s in (0 : ℝ)..u, (1 - ρ s))
  have hB_pos : 0 < B t := zero_lt_one.trans (richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ t)
  have hB_deriv : HasDerivAt B (c * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s)) *
      (-ξ * (1 - ρ t))) t := by
    convert (((hI.const_mul (-ξ)).exp).const_mul c).const_add 1 using 1; ring
  have hsol : richardsNortonSimonSol ξ θ γ L₀ ρ = fun u ↦ θ * B u ^ (-(1 / γ)) := by
    ext u; simp [richardsNortonSimonSol_def, B, c]
  rw [hsol]
  convert (HasDerivAt.rpow_const (p := -(1 / γ)) hB_deriv (Or.inl hB_pos.ne')).const_mul θ using 1
  have hpow_neg : B t ^ (-(1 / γ) - 1) = B t ^ (-(1 / γ)) / B t := by
    rw [sub_eq_add_neg, Real.rpow_add hB_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hpow_gamma : ((θ * B t ^ (-(1 / γ))) / θ) ^ γ = (B t)⁻¹ := by
    rw [mul_div_cancel_left₀ _ hθ.ne', ← Real.rpow_mul hB_pos.le, neg_mul,
      one_div_mul_cancel hγ.ne', Real.rpow_neg_one]
  rw [richardsRate_def, hpow_gamma, hpow_neg]
  rw [show c * Real.exp (-ξ * ∫ s in (0 : ℝ)..t, (1 - ρ s)) = B t - 1 by dsimp [B]; ring]
  field_simp [hγ.ne', hB_pos.ne']

private lemma eq_richardsNortonSimonSol_of_ac_ivp {ξ θ γ L₀ : ℝ} (hθ : 0 < θ)
    (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hγ : 0 < γ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T)))
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : v 0 = L₀)
    (hv_ac_sub : ∀ t ∈ Ico 0 T, AbsolutelyContinuousOnInterval v 0 t)
    (hv_deriv : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt v (richardsRate ξ θ γ (v t) * (1 - ρ t)) t) :
    ∀ t ∈ Icc 0 T, v t = richardsNortonSimonSol ξ θ γ L₀ ρ t := by
  have hint : IntervalIntegrable (fun s ↦ 1 - ρ s) volume 0 T :=
    intervalIntegrable_const.sub (memLp_top_intervalIntegrable hT.le hρ)
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (1 - ρ s)
  have hI_ac : AbsolutelyContinuousOnInterval I 0 T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT.le])
  have hI_deriv := ae_hasDerivAt_primitive_Ioo hT hint
  refine bootstrap_open_set_eq_Icc hT (Ioo 0 θ) isOpen_Ioo hv_cont
    (continuousOn_richardsNortonSimonSol ξ θ γ L₀ hL₀_pos hL₀_lt hγ hT.le hρ)
    (hv0 ▸ ⟨hL₀_pos, hL₀_lt⟩)
    (fun t _ ↦ ⟨richardsNortonSimonSol_pos ξ hθ hL₀_pos hL₀_lt hγ ρ t,
      richardsNortonSimonSol_lt_theta ξ hθ hL₀_pos hL₀_lt hγ ρ t⟩)
    fun t₁ _ _ ht₁_le t ht ⟨u, huS, htu⟩ ↦ ?_
  have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans ht₁_le⟩
  have hv_in : ∀ s ∈ uIcc 0 t, v s ∈ Ioo 0 θ := fun s hs ↦
    huS.2 s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans htu.le⟩
  have hv_ne0 : ∀ s ∈ uIcc 0 t, v s ≠ 0 := fun s hs ↦ (hv_in s hs).1.ne'
  have hvt_ac : AbsolutelyContinuousOnInterval v 0 t :=
    hv_ac_sub t ⟨ht.1, ht.2.trans_le ht₁_le⟩
  let φ : ℝ → ℝ := fun x ↦ (θ / x) ^ γ - 1
  let y : ℝ → ℝ := fun s ↦ φ (v s)
  let E : ℝ → ℝ := fun s ↦ Real.exp (ξ * I s)
  let z : ℝ → ℝ := fun s ↦ y s * E s
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t := by
    change AbsolutelyContinuousOnInterval (φ ∘ v) 0 t
    refine hvt_ac.comp_of_contDiffAt fun _ ⟨s, hs, hvs⟩ ↦ ?_
    have hvs' : v s ≠ 0 := hv_ne0 s hs
    have h1 : ContDiffAt ℝ 1 φ (v s) :=
      ((Real.contDiffAt_rpow_const (Or.inl (div_ne_zero hθ.ne' hvs'))).comp (v s)
        (contDiffAt_const.div contDiffAt_id hvs')).sub contDiffAt_const
    exact hvs ▸ h1
  have hE_ac := ac_exp_const_mul (ξ := ξ) hT.le ht_Icc hI_ac
  have hzt : z t = (θ / L₀) ^ γ - 1 := by
    refine const_of_ae_hasDerivAt_zero_Ioo ht.1 (ht.2.le.trans ht₁_le) (hy_ac.mul hE_ac)
      (by simp [z, y, φ, E, I, hv0]) hv_deriv hI_deriv fun s hs hvs hIs ↦ ?_
    have hs_u : s ∈ uIcc 0 t := uIcc_of_le ht.1 ▸ Ioo_subset_Icc_self hs
    have hvs_in := hv_in s hs_u
    have hdiv_deriv : HasDerivAt (fun r ↦ θ / v r)
        (-θ * (richardsRate ξ θ γ (v s) * (1 - ρ s)) / (v s) ^ 2) s := by
      convert (hasDerivAt_const s θ).div hvs hvs_in.1.ne' using 1
      ring
    have hy' : HasDerivAt y (-ξ * (1 - ρ s) * (y s + 1) * (1 - (v s / θ) ^ γ)) s := by
      have hdiv_ne : θ / v s ≠ 0 := div_ne_zero hθ.ne' hvs_in.1.ne'
      have hrpow := HasDerivAt.rpow_const (p := γ) hdiv_deriv (Or.inl hdiv_ne)
      convert hrpow.sub_const (1 : ℝ) using 1
      have hpow_mul : (θ / v s) ^ (γ - 1) = (θ / v s) ^ γ / (θ / v s) := by
        rw [sub_eq_add_neg, Real.rpow_add (div_pos hθ hvs_in.1), Real.rpow_neg_one,
          ← div_eq_mul_inv]
      rw [richardsRate_def, hpow_mul]
      dsimp [y, φ]
      field_simp [hθ.ne', hγ.ne', hvs_in.1.ne']
      ring
    have hE' : HasDerivAt E (ξ * (1 - ρ s) * E s) s := by
      convert (hIs.const_mul ξ).exp using 1
      dsimp [E]
      ring
    convert hy'.mul hE' using 1
    have hinv : (v s / θ) ^ γ = ((θ / v s) ^ γ)⁻¹ := by
      rw [← Real.inv_rpow (div_pos hθ hvs_in.1).le, inv_div]
    change 0 = -ξ * (1 - ρ s) * (y s + 1) * (1 - (v s / θ) ^ γ) * E s +
      y s * (ξ * (1 - ρ s) * E s)
    rw [hinv]
    dsimp [y, φ]
    have hpow_ne : (θ / v s) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (div_pos hθ hvs_in.1) _).ne'
    field_simp [hpow_ne]
    ring
  have hyt : y t = ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * I t) := by
    simpa [neg_mul] using mul_exp_cancel (a := y t) (b := (θ / L₀) ^ γ - 1) (x := ξ * I t) hzt
  have hvt_pos : 0 < v t := (hv_in t right_mem_uIcc).1
  have hpow_eq : (θ / v t) ^ γ = 1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * I t) := by
    dsimp [y, φ] at hyt; linarith
  have hbase_pos := zero_lt_one.trans (richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ t)
  have hrec : θ / v t = (1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * I t)) ^ (1 / γ) := by
    rw [← hpow_eq, ← Real.rpow_mul (div_pos hθ hvt_pos).le, mul_one_div_cancel hγ.ne',
      Real.rpow_one]
  calc v t = θ * (θ / v t)⁻¹ := by field_simp [hθ.ne', hvt_pos.ne']
    _ = θ * ((1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * I t)) ^ (1 / γ))⁻¹ := by rw [hrec]
    _ = θ * (1 + ((θ / L₀) ^ γ - 1) * Real.exp (-ξ * I t)) ^ (-(1 / γ)) := by
        rw [← Real.rpow_neg hbase_pos.le]
    _ = richardsNortonSimonSol ξ θ γ L₀ ρ t := rfl

/-- Every $W^{1,\infty}(0, T)$ solution of the Richards–Norton–Simon Cauchy problem has continuous
representative equal everywhere on `[0, T]` to `richardsNortonSimonSol ξ θ γ L₀ ρ`. -/
theorem richardsNortonSimon_w1infty_representative_eq {ξ θ γ L₀ T : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T)))
    {L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤}
    (hinit : TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.W1p.gradient L t = richardsRate ξ θ γ (TauCeti.W1p.value L t) * (1 - ρ t)) :
    ∀ t : Icc (0 : ℝ) T,
      TauCeti.W1p.intervalRepresentativeL hT L t = richardsNortonSimonSol ξ θ γ L₀ ρ t :=
  w1infty_representative_eq_of_ac_uniq (rhs := fun t y ↦ richardsRate ξ θ γ y * (1 - ρ t))
    hT hinit hode (eq_richardsNortonSimonSol_of_ac_ivp hθ hL₀_pos hL₀_lt hγ hT hρ)

/-- Existence and uniqueness in $W^{1,\infty}(0, T)$ of the solution to the Richards–Norton–Simon
Cauchy problem for any growth rate $\xi \in \mathbb{R}$, exponent $\gamma > 0$, carrying capacity
$\theta > 0$, initial volume $L_0 \in (0, \theta)$, horizon $T > 0$, and therapy profile
$\rho \in L^\infty(0, T)$. -/
theorem existsUnique_w1infty_richardsNortonSimon (ξ : ℝ) {θ γ L₀ T : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    (hT : 0 < T) {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃! L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤,
      TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        TauCeti.W1p.gradient L t = richardsRate ξ θ γ (TauCeti.W1p.value L t) * (1 - ρ t)) := by
  obtain ⟨K, hlip⟩ := lipschitzOnWith_richardsNortonSimonSol (ξ := ξ) hθ hL₀_pos hL₀_lt hγ hT.le hρ
  have hderiv := richardsNortonSimonSol_ae_hasDerivAt (ξ := ξ) hθ hL₀_pos hL₀_lt hγ hT hρ
  have hcont_sol := continuousOn_richardsNortonSimonSol ξ θ γ L₀ hL₀_pos hL₀_lt hγ hT.le hρ
  have hrate_mem : MemLp (fun t ↦ richardsRate ξ θ γ (richardsNortonSimonSol ξ θ γ L₀ ρ t)) ⊤
      (volume.restrict (Ioo 0 T)) := by
    refine memLp_top_comp_continuousOn hcont_sol (mapsTo_image _ _) ?_
    rintro _ ⟨t, _, rfl⟩
    have hdiv_ne : richardsNortonSimonSol ξ θ γ L₀ ρ t / θ ≠ 0 :=
      div_ne_zero (richardsNortonSimonSol_pos ξ hθ hL₀_pos hL₀_lt hγ ρ t).ne' hθ.ne'
    exact ((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub
      ((continuousAt_id.div_const θ).rpow_const (Or.inl hdiv_ne)))).continuousWithinAt
  have hderiv_mem : MemLp
      (fun t ↦ richardsRate ξ θ γ (richardsNortonSimonSol ξ θ γ L₀ ρ t) * (1 - ρ t)) ⊤
      (volume.restrict (Ioo 0 T)) :=
    memLp_top_mul hrate_mem ((memLp_top_const (1 : ℝ)).sub hρ)
  exact exists_unique_w1p_of_lip_and_ac (rhs := fun t y ↦ richardsRate ξ θ γ y * (1 - ρ t))
    hT hlip (richardsNortonSimonSol_zero ξ θ hγ.ne' hL₀_pos.le hθ ρ) hderiv hderiv_mem
    (eq_richardsNortonSimonSol_of_ac_ivp hθ hL₀_pos hL₀_lt hγ hT hρ)

/-- Under the Richards–Norton–Simon ODE with $\xi > 0$ and $\gamma > 0$, ordering terminal tumor
volumes $L_1(T) \le L_2(T)$ is equivalent to the reverse ordering
$\int_0^T \rho_2(s)\,ds \le \int_0^T \rho_1(s)\,ds$. -/
theorem richardsNortonSimonSol_le_iff_integral_ge {ξ θ γ L₀ T : ℝ}
    (hξ : 0 < ξ) (hθ : 0 < θ) (hγ : 0 < γ) (hL₀_pos : 0 < L₀) (hL₀_lt : L₀ < θ)
    {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : IntervalIntegrable ρ₁ volume 0 T)
    (hρ₂ : IntervalIntegrable ρ₂ volume 0 T) :
    richardsNortonSimonSol ξ θ γ L₀ ρ₁ T ≤ richardsNortonSimonSol ξ θ γ L₀ ρ₂ T ↔
      ∫ s in (0 : ℝ)..T, ρ₂ s ≤ ∫ s in (0 : ℝ)..T, ρ₁ s := by
  have hb₁ := zero_lt_one.trans (richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ₁ T)
  have hb₂ := zero_lt_one.trans (richards_base_gt_one ξ hL₀_pos hL₀_lt hγ ρ₂ T)
  have hc := sub_pos.2 (Real.one_lt_rpow ((one_lt_div hL₀_pos).2 hL₀_lt) hγ)
  rw [richardsNortonSimonSol_def, richardsNortonSimonSol_def, mul_le_mul_iff_right₀ hθ,
    Real.rpow_le_rpow_iff_of_neg hb₁ hb₂ (neg_lt_zero.2 (one_div_pos.2 hγ))]
  simp only [add_le_add_iff_left, mul_le_mul_iff_right₀ hc, Real.exp_le_exp,
    integral_one_sub_eq hρ₁, integral_one_sub_eq hρ₂, mul_le_mul_left_of_neg (neg_lt_zero.2 hξ)]
  constructor <;> intro h <;> linarith

end RichardsModel

/-! ### Remark 1(ii): Log-Kill ODE and Non-Equivalence Counterexample -/

section LogKillModel

private lemma logKillSol_pos (ξ : ℝ) {θ : ℝ} (hθ : 0 < θ) (L₀ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    0 < logKillSol ξ θ L₀ ρ t := by
  rw [logKillSol_def]
  exact mul_pos hθ (Real.exp_pos _)

private lemma logKillSol_eq_alt {ξ θ L₀ : ℝ} {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∀ t ∈ Icc 0 T,
      logKillSol ξ θ L₀ ρ t =
        θ * Real.exp (Real.exp (-ξ * t) *
          (Real.log (L₀ / θ) - ∫ s in (0 : ℝ)..t, Real.exp (ξ * s) * ρ s)) := by
  intro t ht
  have hsub : IntervalIntegrable ρ volume 0 t :=
    memLp_top_intervalIntegrable_sub hT (left_mem_Icc.2 hT) ht hρ
  have hmul :
      Real.exp (-ξ * t) * ∫ s in (0 : ℝ)..t, Real.exp (ξ * s) * ρ s =
        ∫ s in (0 : ℝ)..t, Real.exp (-ξ * (t - s)) * ρ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [logKillSol_def, mul_sub, hmul]

private lemma continuousOn_logKillSol (ξ θ L₀ : ℝ) {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ContinuousOn (logKillSol ξ θ L₀ ρ) (Icc 0 T) := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp (ξ * s) * ρ s) volume 0 T :=
    (memLp_top_intervalIntegrable hT hρ).continuousOn_mul (by fun_prop)
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (ξ * s) * ρ s) (Icc 0 T) := by
    simpa [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint (uIcc_of_le hT ▸ left_mem_Icc.2 hT)
  let g : ℝ → ℝ := fun t ↦
    θ * Real.exp (Real.exp (-ξ * t) *
      (Real.log (L₀ / θ) - ∫ s in (0 : ℝ)..t, Real.exp (ξ * s) * ρ s))
  have hg : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
        (continuousOn_const.sub hprim)))
  exact hg.congr (fun t ht ↦ logKillSol_eq_alt hT hρ t ht)

private lemma lipschitzOnWith_logKillSol {ξ θ L₀ : ℝ} (hθ : 0 < θ)
    {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (logKillSol ξ θ L₀ ρ) (Icc 0 T) := by
  obtain ⟨C, hC0, hC⟩ := memLp_top_ae_bound hρ
  let Mexp : ℝ := Real.exp (|ξ| * T)
  have hMexp_pos : 0 < Mexp := Real.exp_pos _
  let M : ℝ := Mexp * C
  have hM0 : 0 ≤ M := mul_nonneg hMexp_pos.le hC0
  have hint : IntervalIntegrable (fun s ↦ Real.exp (ξ * s) * ρ s) volume 0 T :=
    (memLp_top_intervalIntegrable hT hρ).continuousOn_mul (by fun_prop)
  have hf_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T), |Real.exp (ξ * s) * ρ s| ≤ M := by
    filter_upwards [hC, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hexp : Real.exp (ξ * s) ≤ Mexp := Real.exp_le_exp.2 ((le_abs_self (ξ * s)).trans (by
      rw [abs_mul, abs_of_pos hsIoo.1]; exact mul_le_mul_of_nonneg_left hsIoo.2.le (abs_nonneg ξ)))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp hs (abs_nonneg _) hMexp_pos.le
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (ξ * s) * ρ s
  have hI_bound : ∀ t ∈ Icc 0 T, |I t| ≤ M * T := fun t ht ↦ by
    have hsub := hint.mono_set (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 hT))
      (Icc_subset_uIcc ht))
    have h0 := abs_integral_sub_integral_le_of_ae_bound hf_ae (left_mem_Icc.2 hT) ht
      (IntervalIntegrable.refl) hsub
    simpa [I, sub_zero, abs_of_nonneg ht.1] using
      h0.trans (mul_le_mul_of_nonneg_left (by simpa [sub_zero, abs_of_nonneg ht.1] using ht.2)
        hM0)
  let B₁ : ℝ := |ξ| * T
  let B₂ : ℝ := Mexp * (|Real.log (L₀ / θ)| + M * T)
  let K_real : ℝ := θ * (Real.exp B₂ *
    (Real.exp B₁ * |ξ| * (|Real.log (L₀ / θ)| + M * T) + Mexp * M))
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨⟨K_real, hK_nn⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  have hIs := hint.mono_set
    (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 hT)) (Icc_subset_uIcc hs))
  have hIt := hint.mono_set
    (uIcc_subset_Icc (Icc_subset_uIcc (left_mem_Icc.2 hT)) (Icc_subset_uIcc ht))
  have hI_lip : |I s - I t| ≤ M * |s - t| :=
    abs_integral_sub_integral_le_of_ae_bound hf_ae ht hs hIt hIs
  have hB₁ : ∀ u ∈ Icc 0 T, -ξ * u ≤ B₁ := fun u hu ↦ (le_abs_self _).trans (by
    rw [abs_mul, abs_neg, abs_of_nonneg hu.1]; exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg ξ))
  have hexp_bound : ∀ u ∈ Icc 0 T, Real.exp (-ξ * u) ≤ Mexp := fun u hu ↦
    Real.exp_le_exp.2 (hB₁ u hu)
  have hB₂ : ∀ u ∈ Icc 0 T, Real.exp (-ξ * u) * (Real.log (L₀ / θ) - I u) ≤ B₂ := fun u hu ↦
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hexp_bound u hu) ((abs_sub _ _).trans (add_le_add_right (hI_bound u hu) _))
        (abs_nonneg _) hMexp_pos.le)
  have hdiff_bound : |Real.log (L₀ / θ) - I t| ≤ |Real.log (L₀ / θ)| + M * T :=
    (abs_sub _ _).trans (add_le_add_right (hI_bound t ht) _)
  have h1 := abs_exp_sub_exp_le (hB₂ s hs) (hB₂ t ht)
  have h2 := abs_exp_sub_exp_le (hB₁ s hs) (hB₁ t ht)
  rw [Real.dist_eq, Real.dist_eq, logKillSol_eq_alt hT hρ s hs, logKillSol_eq_alt hT hρ t ht,
    ← mul_sub, abs_mul, abs_of_pos hθ]
  let A : ℝ := Real.exp (-ξ * s) * (Real.log (L₀ / θ) - I s) -
    Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t)
  have hA : |A| ≤ (Real.exp B₁ * |ξ| * (|Real.log (L₀ / θ)| + M * T) + Mexp * M) * |s - t| := by
    have hsplit : A = (Real.exp (-ξ * s) - Real.exp (-ξ * t)) * (Real.log (L₀ / θ) - I t) +
        Real.exp (-ξ * s) * (I t - I s) := by dsimp [A]; ring
    calc |A| ≤ |(Real.exp (-ξ * s) - Real.exp (-ξ * t)) * (Real.log (L₀ / θ) - I t)| +
          |Real.exp (-ξ * s) * (I t - I s)| := by rw [hsplit]; exact abs_add_le _ _
      _ = |Real.exp (-ξ * s) - Real.exp (-ξ * t)| * |Real.log (L₀ / θ) - I t| +
          Real.exp (-ξ * s) * |I s - I t| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm (I t) (I s)]
      _ ≤ (Real.exp B₁ * |-ξ * s - -ξ * t|) * (|Real.log (L₀ / θ)| + M * T) +
          Mexp * (M * |s - t|) := by gcongr; exact hexp_bound s hs
      _ = (Real.exp B₁ * |ξ| * (|Real.log (L₀ / θ)| + M * T) + Mexp * M) * |s - t| := by
          rw [abs_neg_mul_sub_neg_mul]; ring
  calc θ * |Real.exp (Real.exp (-ξ * s) * (Real.log (L₀ / θ) - I s)) -
          Real.exp (Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t))|
      ≤ θ * (Real.exp B₂ * |A|) := by gcongr
    _ ≤ θ * (Real.exp B₂ *
        ((Real.exp B₁ * |ξ| * (|Real.log (L₀ / θ)| + M * T) + Mexp * M) * |s - t|)) := by gcongr
    _ = (⟨K_real, hK_nn⟩ : ℝ≥0) * |s - t| := by dsimp [K_real]; ring

private lemma logKillSol_ae_hasDerivAt {ξ θ L₀ : ℝ} (hθ : 0 < θ) {ρ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (logKillSol ξ θ L₀ ρ)
        (gompertzRate ξ θ (logKillSol ξ θ L₀ ρ t) - ρ t * logKillSol ξ θ L₀ ρ t) t := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp (ξ * s) * ρ s) volume 0 T :=
    (memLp_top_intervalIntegrable hT.le hρ).continuousOn_mul (by fun_prop)
  filter_upwards [ae_hasDerivAt_primitive_Ioo hT hint] with t ht hmem
  have hI := ht hmem
  let I : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (ξ * s) * ρ s
  let w : ℝ → ℝ := fun u ↦ Real.exp (-ξ * u) * (Real.log (L₀ / θ) - I u)
  have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (-ξ * u)) (-ξ * Real.exp (-ξ * t)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-ξ * u)) (Real.exp (-ξ * t) * (-ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul (-ξ)).exp
    convert h1 using 1; ring
  have hw_deriv : HasDerivAt w
      ((-ξ * Real.exp (-ξ * t)) * (Real.log (L₀ / θ) - I t) +
        Real.exp (-ξ * t) * -(Real.exp (ξ * t) * ρ t)) t := by
    have hsub : HasDerivAt (fun u ↦ Real.log (L₀ / θ) - I u) (-(Real.exp (ξ * t) * ρ t)) t := by
      have h1 := (hasDerivAt_const t (Real.log (L₀ / θ))).sub hI
      convert h1 using 1
      ring
    exact hexp_deriv.mul hsub
  have hg_deriv : HasDerivAt (fun u ↦ θ * Real.exp (w u))
      (θ * (Real.exp (w t) * ((-ξ * Real.exp (-ξ * t)) * (Real.log (L₀ / θ) - I t) +
        Real.exp (-ξ * t) * -(Real.exp (ξ * t) * ρ t)))) t :=
    (hw_deriv.exp).const_mul θ
  have heq : logKillSol ξ θ L₀ ρ =ᶠ[𝓝 t] fun u ↦ θ * Real.exp (w u) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2) fun u hu ↦
      logKillSol_eq_alt hT.le hρ u (Ioo_subset_Icc_self hu)
  convert hg_deriv.congr_of_eventuallyEq heq using 1
  have hlog : Real.log (θ / logKillSol ξ θ L₀ ρ t) = -w t := by
    rw [logKillSol_eq_alt hT.le hρ t (Ioo_subset_Icc_self hmem),
      div_mul_eq_div_div, div_self hθ.ne', one_div, Real.log_inv, Real.log_exp]
  have hexp_cancel : Real.exp (-ξ * t) * Real.exp (ξ * t) = 1 := by
    simpa [mul_comm, neg_mul] using exp_mul_neg_eq_one (ξ * t)
  rw [gompertzRate_def, hlog, logKillSol_eq_alt hT.le hρ t (Ioo_subset_Icc_self hmem)]
  dsimp [w]
  calc ξ * (θ * Real.exp (Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t))) *
        -(Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t)) -
      ρ t * (θ * Real.exp (Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t)))
      = θ * Real.exp (Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t)) *
        (-ξ * (Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t)) -
          (Real.exp (-ξ * t) * Real.exp (ξ * t)) * ρ t) := by rw [hexp_cancel]; ring
    _ = θ * (Real.exp (Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t)) *
        ((-ξ * Real.exp (-ξ * t)) * (Real.log (L₀ / θ) - I t) +
          Real.exp (-ξ * t) * -(Real.exp (ξ * t) * ρ t))) := by ring

private lemma eq_logKillSol_of_ac_ivp {ξ θ L₀ : ℝ} (hθ : 0 < θ) (hL₀_pos : 0 < L₀)
    {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T)))
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T)) (hv0 : v 0 = L₀)
    (hv_ac_sub : ∀ t ∈ Ico 0 T, AbsolutelyContinuousOnInterval v 0 t)
    (hv_deriv : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt v (gompertzRate ξ θ (v t) - ρ t * v t) t) :
    ∀ t ∈ Icc 0 T, v t = logKillSol ξ θ L₀ ρ t := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp (ξ * s) * ρ s) volume 0 T :=
    (memLp_top_intervalIntegrable hT.le hρ).continuousOn_mul (by fun_prop)
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (ξ * s) * ρ s
  have hI_ac : AbsolutelyContinuousOnInterval I 0 T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT.le])
  refine bootstrap_open_set_eq_Icc hT (Ioi 0) isOpen_Ioi hv_cont
    (continuousOn_logKillSol ξ θ L₀ hT.le hρ) (hv0 ▸ hL₀_pos)
    (fun t _ ↦ logKillSol_pos ξ hθ L₀ ρ t)
    fun t₁ _ _ ht₁_le t ht ⟨u, huS, htu⟩ ↦ ?_
  have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans ht₁_le⟩
  have hv_pos : ∀ s ∈ uIcc 0 t, 0 < v s := fun s hs ↦
    huS.2 s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans htu.le⟩
  have hv_ne0 : ∀ s ∈ uIcc 0 t, v s / θ ≠ 0 := fun s hs ↦ div_ne_zero (hv_pos s hs).ne' hθ.ne'
  let y : ℝ → ℝ := fun s ↦ Real.log (v s / θ)
  let E : ℝ → ℝ := fun s ↦ Real.exp (ξ * s)
  let z : ℝ → ℝ := fun s ↦ y s * E s + I s
  have hdiv_ac := ac_log_div_const (hv_ac_sub t ⟨ht.1, ht.2.trans_le ht₁_le⟩) hv_ne0
  have hE_ac : AbsolutelyContinuousOnInterval E 0 t :=
    (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hI_sub : AbsolutelyContinuousOnInterval I 0 t :=
    hI_ac.mono
      (uIcc_subset_uIcc (Icc_subset_uIcc (left_mem_Icc.2 hT.le)) (Icc_subset_uIcc ht_Icc))
  have hzt : z t = Real.log (L₀ / θ) := by
    refine const_of_ae_hasDerivAt_zero_Ioo ht.1 (ht.2.le.trans ht₁_le)
      ((hdiv_ac.mul hE_ac).add hI_sub) (by simp [z, y, E, I, hv0]) hv_deriv
      (ae_hasDerivAt_primitive_Ioo hT hint) fun s hs hvs hIs ↦ ?_
    have hvs_pos := hv_pos s (uIcc_of_le ht.1 ▸ Ioo_subset_Icc_self hs)
    have hy' : HasDerivAt y ((gompertzRate ξ θ (v s) - ρ s * v s) / v s) s := by
      convert (hvs.div_const θ).log (hv_ne0 s (uIcc_of_le ht.1 ▸ Ioo_subset_Icc_self hs)) using 1
      field_simp [hθ.ne', hvs_pos.ne']
    have hE' : HasDerivAt E (ξ * E s) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (ξ * u)) (Real.exp (ξ * s) * (ξ * 1)) s :=
        ((hasDerivAt_id s).const_mul ξ).exp
      convert h1 using 1; dsimp [E]; ring
    convert (hy'.mul hE').add hIs using 1
    have hlog_inv : Real.log (v s / θ) = -Real.log (θ / v s) := by rw [← Real.log_inv, inv_div]
    rw [gompertzRate_def]
    change 0 = (ξ * v s * Real.log (θ / v s) - ρ s * v s) / v s * E s +
      Real.log (v s / θ) * (ξ * E s) + E s * ρ s
    rw [hlog_inv]; field_simp [hvs_pos.ne']; ring
  have hyt : y t = Real.exp (-ξ * t) * (Real.log (L₀ / θ) - I t) := by
    have hsub : y t * Real.exp (ξ * t) = Real.log (L₀ / θ) - I t := by
      have he : y t * Real.exp (ξ * t) + I t = Real.log (L₀ / θ) := hzt
      linarith
    simpa [neg_mul, mul_comm] using
      mul_exp_cancel (a := y t) (b := Real.log (L₀ / θ) - I t) (x := ξ * t) hsub
  calc
    v t = θ * (v t / θ) := (mul_div_cancel₀ _ hθ.ne').symm
    _ = θ * Real.exp (y t) := by rw [Real.exp_log (div_pos (hv_pos t right_mem_uIcc) hθ)]
    _ = logKillSol ξ θ L₀ ρ t := by rw [hyt, ← logKillSol_eq_alt hT.le hρ t ht_Icc]

/-- Every $W^{1,\infty}(0, T)$ solution of the Gompertz log-kill Cauchy problem has continuous
representative equal everywhere on `[0, T]` to `logKillSol ξ θ L₀ ρ`. -/
theorem logKill_w1infty_representative_eq {ξ θ L₀ T : ℝ}
    (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T)))
    {L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤}
    (hinit : TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.W1p.gradient L t =
        gompertzRate ξ θ (TauCeti.W1p.value L t) - ρ t * TauCeti.W1p.value L t) :
    ∀ t : Icc (0 : ℝ) T,
      TauCeti.W1p.intervalRepresentativeL hT L t = logKillSol ξ θ L₀ ρ t :=
  w1infty_representative_eq_of_ac_uniq (rhs := fun t y ↦ gompertzRate ξ θ y - ρ t * y)
    hT hinit hode (eq_logKillSol_of_ac_ivp hθ hL₀_pos hT hρ)

/-- Existence and uniqueness in $W^{1,\infty}(0, T)$ of the solution to the Gompertz log-kill
Cauchy problem for any growth rate $\xi \in \mathbb{R}$, carrying capacity $\theta > 0$, initial
volume $L_0 > 0$, horizon $T > 0$, and therapy profile $\rho \in L^\infty(0, T)$. -/
theorem existsUnique_w1infty_logKill (ξ : ℝ) {θ L₀ T : ℝ}
    (hθ : 0 < θ) (hL₀_pos : 0 < L₀) (hT : 0 < T)
    {ρ : ℝ → ℝ} (hρ : MemLp ρ ⊤ (volume.restrict (Ioo 0 T))) :
    ∃! L : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤,
      TauCeti.W1p.intervalRepresentativeL hT L ⟨0, left_mem_Icc.2 hT.le⟩ = L₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        TauCeti.W1p.gradient L t =
          gompertzRate ξ θ (TauCeti.W1p.value L t) - ρ t * TauCeti.W1p.value L t) := by
  obtain ⟨K, hlip⟩ := lipschitzOnWith_logKillSol (ξ := ξ) (L₀ := L₀) hθ hT.le hρ
  have hcont_sol := continuousOn_logKillSol ξ θ L₀ hT.le hρ
  have hderiv_mem : MemLp
      (fun t ↦ gompertzRate ξ θ (logKillSol ξ θ L₀ ρ t) - ρ t * logKillSol ξ θ L₀ ρ t) ⊤
      (volume.restrict (Ioo 0 T)) :=
    (memLp_top_gompertzRate (ξ := ξ) hθ hcont_sol (fun t ↦ logKillSol_pos ξ hθ L₀ ρ t)).sub
      (memLp_top_mul hρ (hcont_sol.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self ⊤))
  have hinit_sol : logKillSol ξ θ L₀ ρ 0 = L₀ := by
    rw [logKillSol_def]; simp [Real.exp_log (div_pos hL₀_pos hθ), mul_div_cancel₀ _ hθ.ne']
  exact exists_unique_w1p_of_lip_and_ac (rhs := fun t y ↦ gompertzRate ξ θ y - ρ t * y)
    hT hlip hinit_sol (logKillSol_ae_hasDerivAt hθ hT hρ) hderiv_mem
    (eq_logKillSol_of_ac_ivp hθ hL₀_pos hT hρ)

/-- Two bounded therapy profiles on `[0, 2]` with equal total integral $\int_0^2 \rho_1 = \int_0^2
\rho_2 = 1$ produce strictly different final tumor volumes under the Gompertz log-kill model
(`logKillSol`), showing that terminal volume under log-kill is not determined solely by the total
therapy integral. -/
theorem logKillSol_time_dependence_witness :
    ∃ ρ₁ ρ₂ : ℝ → ℝ,
      MemLp ρ₁ ⊤ (volume.restrict (Ioo (0 : ℝ) 2)) ∧
      MemLp ρ₂ ⊤ (volume.restrict (Ioo (0 : ℝ) 2)) ∧
      (∫ s in (0 : ℝ)..2, ρ₁ s) = (∫ s in (0 : ℝ)..2, ρ₂ s) ∧
      logKillSol 1 1 (1 / 2) ρ₁ 2 ≠ logKillSol 1 1 (1 / 2) ρ₂ 2 := by
  let ρ₁ : ℝ → ℝ := fun s ↦ if s < 1 then 1 else 0
  let ρ₂ : ℝ → ℝ := fun s ↦ if 1 ≤ s then 1 else 0
  have hρ₁_mem : MemLp ρ₁ ⊤ (volume.restrict (Ioo (0 : ℝ) 2)) := memLp_top_of_bound
    (measurable_const.ite measurableSet_Iio measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun s ↦ by dsimp [ρ₁]; split_ifs <;> simp)
  have hρ₂_mem : MemLp ρ₂ ⊤ (volume.restrict (Ioo (0 : ℝ) 2)) := memLp_top_of_bound
    (measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun s ↦ by dsimp [ρ₂]; split_ifs <;> simp)
  have hint₁ := memLp_top_intervalIntegrable (by norm_num) hρ₁_mem
  have hint₂ := memLp_top_intervalIntegrable (by norm_num) hρ₂_mem
  have h01 : uIcc (0 : ℝ) 1 ⊆ uIcc 0 2 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le zero_le_two]; exact Icc_subset_Icc le_rfl (by norm_num)
  have h12 : uIcc (1 : ℝ) 2 ⊆ uIcc 0 2 := by
    rw [uIcc_of_le one_le_two, uIcc_of_le zero_le_two]; exact Icc_subset_Icc (by norm_num) le_rfl
  have hsplit : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 2 →
      (∫ s in (0 : ℝ)..2, f s) = (∫ s in (0 : ℝ)..1, f s) + ∫ s in (1 : ℝ)..2, f s :=
    fun hf ↦ (intervalIntegral.integral_add_adjacent_intervals (hf.mono_set h01)
      (hf.mono_set h12)).symm
  have hmul₁ : ∀ {f : ℝ → ℝ}, Continuous f →
      (∫ s in (0 : ℝ)..2, f s * ρ₁ s) = ∫ s in (0 : ℝ)..1, f s := fun {f} hf ↦ by
    rw [hsplit (hint₁.continuousOn_mul hf.continuousOn),
      show (∫ s in (1 : ℝ)..2, f s * ρ₁ s) = 0 from by
        rw [intervalIntegral.integral_of_le one_le_two]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [ρ₁, hs.1.not_gt], add_zero]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [ρ₁, hs.2]
  have hmul₂ : ∀ {f : ℝ → ℝ}, Continuous f →
      (∫ s in (0 : ℝ)..2, f s * ρ₂ s) = ∫ s in (1 : ℝ)..2, f s := fun {f} hf ↦ by
    rw [hsplit (hint₂.continuousOn_mul hf.continuousOn),
      show (∫ s in (0 : ℝ)..1, f s * ρ₂ s) = 0 from by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [ρ₂, hs.2.not_ge], zero_add]
    rw [intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_of_le one_le_two]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [ρ₂, hs.1.le]
  have hint_sum : (∫ s in (0 : ℝ)..2, ρ₁ s) = (∫ s in (0 : ℝ)..2, ρ₂ s) := by
    have ha : (∫ s in (0 : ℝ)..2, ρ₁ s) = 1 := by
      simpa using (hmul₁ (f := fun _ ↦ (1 : ℝ)) continuous_const).trans (by simp)
    have hb : (∫ s in (0 : ℝ)..2, ρ₂ s) = 1 := by
      simpa using (hmul₂ (f := fun _ ↦ (1 : ℝ)) continuous_const).trans (by simp; norm_num)
    exact ha.trans hb.symm
  refine ⟨ρ₁, ρ₂, hρ₁_mem, hρ₂_mem, hint_sum, ?_⟩
  have hval₁ : (∫ s in (0 : ℝ)..2, Real.exp (-1 * (2 - s)) * ρ₁ s) =
      Real.exp (-1) - Real.exp (-2) := by
    have h := hmul₁ (f := fun s ↦ Real.exp (s - 2)) (by fun_prop)
    simp_rw [show ∀ s : ℝ, -1 * (2 - s) = s - 2 by intro s; ring, h, integral_exp_linear_sub]
    norm_num
  have hval₂ : (∫ s in (0 : ℝ)..2, Real.exp (-1 * (2 - s)) * ρ₂ s) = 1 - Real.exp (-1) := by
    have h := hmul₂ (f := fun s ↦ Real.exp (s - 2)) (by fun_prop)
    simp_rw [show ∀ s : ℝ, -1 * (2 - s) = s - 2 by intro s; ring, h, integral_exp_linear_sub]
    norm_num
  intro heq
  rw [logKillSol_def, logKillSol_def, one_mul, one_mul, hval₁, hval₂] at heq
  have hexp_eq := Real.exp_injective heq
  have hstrict : Real.exp (-1) - Real.exp (-2) < 1 - Real.exp (-1) := by
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have h2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (-1 : ℝ)]
  linarith

end LogKillModel

end Papers.arxiv_2110_07250
