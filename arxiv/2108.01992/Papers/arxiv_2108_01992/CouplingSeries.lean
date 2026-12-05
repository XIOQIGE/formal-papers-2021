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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2108_01992.SpatialSearchCore

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Analyticity of Optimal Couplings, Truncated Coupling Series, and General-$\rho$ Branches

Formalizes the power-series structure of the coupling branches, optimal coupling truncations, and
general-$\rho$ quadratic-speedup branches of Hajime Tanaka, Mohamed Sabri, and Renato Portugal,
*Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk* (`arXiv:2108.01992v1`), under
standard Lean axioms: analyticity of $\eta^\circ, \gamma^\circ$ at $0$, complete-graph closed form
$\gamma^\circ\rvert_{k=1} = \epsilon^2 (1 - \epsilon^2)$, Taylor derivative uniqueness,
independence of degree-$< k$ terms of $\eta(\epsilon)$ from $a \ne 0$, polynomial truncations
`etaCircTruncPoly` and `gammaCircTruncPoly` (including `wongGamma` at $k = 3$), and general-$\rho$
quadratic-speedup branches $a_\pm(\rho)$ with unique peak-probability optimality at $\rho = 0$.

## Main declarations

- `Papers.arxiv_2108_01992.analyticAt_etaCircReal`,
  `Papers.arxiv_2108_01992.analyticAt_gammaCircReal`, `Papers.arxiv_2108_01992.gammaCirc_one`,
  `Papers.arxiv_2108_01992.forall_iteratedDeriv_zero_eq_iff_isBigO`.
- `Papers.arxiv_2108_01992.iteratedDeriv_etaBranch_zero_indep`,
  `Papers.arxiv_2108_01992.iteratedDeriv_etaRealBranch_zero_indep`,
  `Papers.arxiv_2108_01992.etaCircTruncPoly`, `Papers.arxiv_2108_01992.gammaCircTruncPoly`,
  `Papers.arxiv_2108_01992.wongGamma`,
  `Papers.arxiv_2108_01992.gammaCircTruncPoly_three_eq_wongGamma`.
- `Papers.arxiv_2108_01992.etaCircRho`, `Papers.arxiv_2108_01992.runTimeEpsRho`,
  `Papers.arxiv_2108_01992.quadSpeedupPeakProb`,
  `Papers.arxiv_2108_01992.quadSpeedupPeakProb_eq_one_iff`,
  `Papers.arxiv_2108_01992.tendsto_phaseDiffRho_runTimeEpsRho`.

## Source correspondence

- `main.tex`, Section 2.2 (line 283):
  `Papers.arxiv_2108_01992.iteratedDeriv_etaBranch_zero_indep`,
  `Papers.arxiv_2108_01992.iteratedDeriv_etaRealBranch_zero_indep`.
- `main.tex`, Section 3 (line 294):
  `Papers.arxiv_2108_01992.quadSpeedupPeakProb_eq_one_iff`,
  `Papers.arxiv_2108_01992.tendsto_phaseDiffRho_runTimeEpsRho`.
- `main.tex`, Section 3.2 (lines 398–420):
  `Papers.arxiv_2108_01992.etaCircTruncPoly`, `Papers.arxiv_2108_01992.gammaCircTruncPoly`,
  `Papers.arxiv_2108_01992.gammaCircTruncPoly_three_eq_wongGamma`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2108_01992

/-! ### 1. Analyticity of $\eta^\circ, \gamma^\circ$, Complete-Graph Form, and Taylor Series -/

private lemma eventually_ofReal_etaCircReal {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝 0, ((etaCircReal k ε : ℝ) : ℂ) = etaCirc k (ε : ℂ) := by
  have hk_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
  have hdisk : ∀ᶠ ε : ℝ in 𝓝 0, ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ :=
    ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using inv_pos.mpr hk_pos))
  filter_upwards [hdisk] with ε hε
  rw [etaCircReal_def, etaCirc_def, Complex.ofReal_inv, Complex.ofReal_sum]
  congr 1; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Complex.ofReal_div, Complex.ofReal_pow,
    ofReal_projWeightReal hk (Finset.mem_Icc.mp hℓ).2 hε,
    Complex.ofReal_sub, ofReal_rescaledEigReal, ofReal_rescaledEigReal]
private lemma isBigO_real_of_complex {f : ℝ → ℝ} {fc : ℂ → ℂ} {d : ℕ}
    (hO : fc =O[𝓝 0] (fun z : ℂ ↦ z ^ d)) (heq : ∀ᶠ ε : ℝ in 𝓝 0, ((f ε : ℝ) : ℂ) = fc (ε : ℂ)) :
    f =O[𝓝 0] (fun ε : ℝ ↦ ε ^ d) := by
  have hofR : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hO.comp_tendsto hofR)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, heq] with ε hε hfeq
  rwa [← Complex.norm_real, hfeq, ← Complex.norm_real (ε ^ d), Complex.ofReal_pow]

/-- Real analyticity of $\eta^\circ(\epsilon)$ at $\epsilon = 0$ for $1 \le k$. -/
theorem analyticAt_etaCircReal {k : ℕ} (hk : 1 ≤ k) : AnalyticAt ℝ (etaCircReal k) 0 := by
  have hc : AnalyticAt ℝ (fun ε : ℝ ↦ etaCirc k (Complex.ofRealCLM ε)) 0 :=
    ((analyticAt_etaCirc hk).restrictScalars (𝕜 := ℝ)).comp_of_eq
      (Complex.ofRealCLM.analyticAt 0) (by simp)
  refine ((Complex.reCLM.analyticAt _).comp hc).congr ?_
  filter_upwards [eventually_ofReal_etaCircReal hk] with ε hε
  simpa using congrArg Complex.re hε.symm
/-- Complex analyticity of $\gamma^\circ(\epsilon)$ at $\epsilon = 0$ for $1 \le k$. -/
theorem analyticAt_gammaCirc {k : ℕ} (hk : 1 ≤ k) : AnalyticAt ℂ (gammaCirc k) 0 := by
  have heq : gammaCirc k = fun ε : ℂ ↦ ε ^ 2 * (etaCirc k ε)⁻¹ := by
    ext ε; rw [gammaCirc_def, etaCirc_def, inv_inv]
  rw [heq]; exact (analyticAt_id.pow 2).mul
    ((analyticAt_etaCirc hk).inv (by rw [etaCirc_zero hk]; exact Nat.cast_ne_zero.mpr (by omega)))
/-- Real analyticity of $\gamma^\circ(\epsilon)$ at $\epsilon = 0$ for $1 \le k$. -/
theorem analyticAt_gammaCircReal {k : ℕ} (hk : 1 ≤ k) : AnalyticAt ℝ (gammaCircReal k) 0 := by
  have heq : gammaCircReal k = fun ε : ℝ ↦ ε ^ 2 * (etaCircReal k ε)⁻¹ := by
    ext ε; rw [gammaCircReal_def, etaCircReal_def, inv_inv]
  rw [heq]; exact (analyticAt_id.pow 2).mul ((analyticAt_etaCircReal hk).inv
    (by rw [etaCircReal_zero hk]; exact Nat.cast_ne_zero.mpr (by omega)))
/-- Closed form $\gamma^\circ(\epsilon)\rvert_{k=1} = \epsilon^2 (1 - \epsilon^2)$ on
$\|\epsilon\|^2 < 1$ over $\mathbb{C}$. -/
theorem gammaCirc_one {ε : ℂ} (hε : ‖ε‖ ^ 2 < 1) : gammaCirc 1 ε = ε ^ 2 * (1 - ε ^ 2) := by
  have hε' : ‖ε‖ ^ 2 < ((2 * 1 - 1 : ℕ) : ℝ)⁻¹ := by simpa using hε
  rw [gammaCirc_def, Finset.Icc_self, Finset.sum_singleton, projWeight_sq le_rfl le_rfl hε',
    rescaledEig_zero_sub le_rfl, Finset.Icc_self, Finset.prod_singleton]; norm_num
/-- Closed form $\gamma^\circ(\epsilon)\rvert_{k=1} = \epsilon^2 (1 - \epsilon^2)$ on
$\epsilon^2 < 1$ over $\mathbb{R}$. -/
theorem gammaCircReal_one {ε : ℝ} (hε : ε ^ 2 < 1) : gammaCircReal 1 ε = ε ^ 2 * (1 - ε ^ 2) := by
  have hε' : ε ^ 2 < ((2 * 1 - 1 : ℕ) : ℝ)⁻¹ := by simpa using hε
  rw [gammaCircReal_def, Finset.Icc_self, Finset.sum_singleton,
    projWeightReal_sq le_rfl le_rfl hε', rescaledEigReal_zero_sub le_rfl, Finset.Icc_self,
    Finset.prod_singleton]; norm_num
private lemma taylorWithinEval_univ_zero_eq_sum (f : ℝ → ℝ) (d : ℕ) (ε : ℝ) :
    taylorWithinEval f d Set.univ 0 ε =
      ∑ m ∈ Finset.range (d + 1), (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0 * ε ^ m := by
  rw [taylor_within_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]; ring
private lemma exists_polynomial_taylorWithinEval_zero (f : ℝ → ℝ) (d : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
      ∀ ε : ℝ, taylorWithinEval f d Set.univ 0 ε = P.eval ε := by
  refine ⟨∑ m ∈ Finset.range (d + 1),
    Polynomial.monomial m ((m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),
    fun ε ↦ ?_⟩
  rw [taylorWithinEval_univ_zero_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp
private lemma analyticAt_taylorWithinEval_zero (f : ℝ → ℝ) (d : ℕ) (ε₀ : ℝ) :
    AnalyticAt ℝ (taylorWithinEval f d Set.univ 0) ε₀ :=
  (funext (taylorWithinEval_univ_zero_eq_sum f d)) ▸
    Finset.analyticAt_fun_sum _ fun _ _ ↦ by fun_prop

/-- Taylor remainder bound $f(\epsilon) - T_d f(\epsilon) = O(\epsilon^{d+1})$ at $0$. -/
theorem isBigO_sub_taylorWithinEval_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (d : ℕ) :
    (fun ε : ℝ ↦ f ε - taylorWithinEval f d Set.univ 0 ε) =O[𝓝 0] (fun ε ↦ ε ^ (d + 1)) := by
  obtain ⟨F, hF_ana, hF_eq⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (d + 1)
  have hO : (fun ε : ℝ ↦ ε ^ (d + 1) * F ε) =O[𝓝 0] (fun ε ↦ ε ^ (d + 1)) := by
    simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ (d + 1)) (𝓝 0)).mul
      (hF_ana.continuousAt.isBigO_one ℝ)
  refine hO.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hF_eq] with ε hε
  have hsum : (∑ i ∈ Finset.range (d + 1), (ε ^ i / (i.factorial : ℝ)) • iteratedDeriv i f 0) =
      ∑ m ∈ Finset.range (d + 1), (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0 * ε ^ m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [smul_eq_mul, div_eq_mul_inv]; ring
  rw [taylorWithinEval_univ_zero_eq_sum, hε, hsum, smul_eq_mul]; ring
private lemma forall_lt_iteratedDeriv_zero_eq_zero_iff_isBigO {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [CompleteSpace 𝕜] {h : 𝕜 → 𝕜}
    (hh : AnalyticAt 𝕜 h 0) (n : ℕ) :
    (∀ m < n, iteratedDeriv m h 0 = 0) ↔ h =O[𝓝 0] (fun z : 𝕜 ↦ z ^ n) := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh]
  refine ⟨fun hn ↦ ?_, fun hO ↦ ?_⟩
  · obtain ⟨g, hg, hhg⟩ := (natCast_le_analyticOrderAt hh).mp hn
    have hO : (fun z : 𝕜 ↦ z ^ n * g z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ n) := by
      simpa using (Asymptotics.isBigO_refl (fun z : 𝕜 ↦ z ^ n) (𝓝 0)).mul
        (hg.continuousAt.isBigO_one 𝕜)
    refine hO.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hhg] with z hz; simpa [sub_zero, smul_eq_mul] using hz.symm
  · by_contra hlt; push Not at hlt
    have hne_top : analyticOrderAt h 0 ≠ ⊤ := hlt.ne_top
    let m : ℕ := analyticOrderNatAt h 0
    have hm_lt : m < n := by exact_mod_cast (ENat.natCast_toNat hne_top).trans_lt hlt
    obtain ⟨g, hg, hg0, hhg⟩ := (hh.analyticOrderNatAt_eq_iff hne_top).mp rfl
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    have hle_ev : ∀ᶠ z : 𝕜 in 𝓝[≠] 0, ‖g z‖ ≤ C * ‖z‖ ^ (n - m) := by
      filter_upwards [self_mem_nhdsWithin, hhg.filter_mono nhdsWithin_le_nhds,
        hC.filter_mono nhdsWithin_le_nhds] with z hz hhz hCz
      have h1 : ‖h z‖ = ‖g z‖ * ‖z‖ ^ m := by
        rw [hhz, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_comm]
      have h2 : C * ‖z ^ n‖ = (C * ‖z‖ ^ (n - m)) * ‖z‖ ^ m :=
        calc C * ‖z ^ n‖ = C * ‖z‖ ^ (n - m + m) := by rw [norm_pow, Nat.sub_add_cancel hm_lt.le]
          _ = (C * ‖z‖ ^ (n - m)) * ‖z‖ ^ m := by rw [pow_add, mul_assoc]
      rw [h1, h2] at hCz
      exact le_of_mul_le_mul_right hCz (pow_pos (norm_pos_iff.mpr hz) m)
    have hp : Tendsto (fun z : 𝕜 ↦ C * ‖z‖ ^ (n - m)) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow (by omega : n - m ≠ 0)] using
        ((continuous_norm.tendsto (0 : 𝕜)).pow (n - m)).const_mul C
    exact (norm_pos_iff.mpr hg0).not_ge (le_of_tendsto_of_tendsto
      (hg.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
      (hp.mono_left nhdsWithin_le_nhds) hle_ev)
/-- Real-analytic functions at $0$ agree to order $d$ iff $f - g = O(\epsilon^{d+1})$. -/
theorem forall_iteratedDeriv_zero_eq_iff_isBigO {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (d : ℕ) :
    (∀ m ≤ d, iteratedDeriv m f 0 = iteratedDeriv m g 0) ↔
      (fun ε : ℝ ↦ f ε - g ε) =O[𝓝 0] (fun ε ↦ ε ^ (d + 1)) := by
  rw [← forall_lt_iteratedDeriv_zero_eq_zero_iff_isBigO (hf.fun_sub hg) (d + 1)]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, h m (Nat.le_of_lt_succ hm), sub_self]
  · exact sub_eq_zero.mp ((iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt).symm.trans
      (h m (Nat.lt_succ_of_le hm)))
/-- Complex-analytic functions at $0$ with $f - g = O(\epsilon^d)$ agree at orders $m < d$. -/
theorem forall_iteratedDeriv_complex_zero_eq_of_isBigO {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) {d : ℕ}
    (hO : (fun ε : ℂ ↦ f ε - g ε) =O[𝓝 0] (fun ε ↦ ε ^ d)) :
    ∀ m < d, iteratedDeriv m f 0 = iteratedDeriv m g 0 := fun m hm ↦
  sub_eq_zero.mp ((iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt).symm.trans
    (((forall_lt_iteratedDeriv_zero_eq_zero_iff_isBigO (hf.fun_sub hg) d).mpr hO) m hm))

/-! ### 2. Branch $a$-Independence Below Degree $k$ and Truncated Coupling Polynomials -/

/-- Closeness $\eta(\epsilon) - \eta^\circ(\epsilon) = O(\epsilon^k)$ over $\mathbb{C}$. -/
theorem isBigO_etaBranch_sub_etaCirc {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fun ε : ℂ ↦ etaBranch k a ε - etaCirc k ε) =O[𝓝 0] (fun ε ↦ ε ^ k) := by
  have hpow : (fun ε : ℂ ↦ ε ^ (k + 1)) =O[𝓝 0] (fun ε ↦ ε ^ k) := by
    simpa [pow_succ] using (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ k) (𝓝 0)).mul
      ((continuous_id.continuousAt (x := (0 : ℂ))).isBigO_one ℂ)
  have hlead : (fun ε : ℂ ↦
      ((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) * (a⁻¹ - a) * ε ^ k) =O[𝓝 0]
      (fun ε ↦ ε ^ k) := (Asymptotics.isBigO_refl _ _).const_mul_left _
  exact (((isBigO_etaBranch hk ha).trans hpow).add hlead).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ rfl)
/-- Closeness $\eta(\epsilon) - \eta^\circ(\epsilon) = O(\epsilon^k)$ over $\mathbb{R}$. -/
theorem isBigO_etaRealBranch_sub_etaCircReal {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fun ε : ℝ ↦ etaRealBranch k a ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ k) := by
  refine isBigO_real_of_complex
    (isBigO_etaBranch_sub_etaCirc hk (Complex.ofReal_ne_zero.mpr ha)) ?_
  filter_upwards [eventually_ofReal_etaRealBranch hk ha, eventually_ofReal_etaCircReal hk] with
    ε h_eta h_circ; rw [Complex.ofReal_sub, h_eta, h_circ]
/-- Iterated derivatives of `etaBranch k a` at $0$ of order $m < k$ equal those of `etaCirc k`. -/
theorem iteratedDeriv_etaBranch_zero_eq_etaCirc {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0)
    {m : ℕ} (hm : m < k) : iteratedDeriv m (etaBranch k a) 0 = iteratedDeriv m (etaCirc k) 0 :=
  forall_iteratedDeriv_complex_zero_eq_of_isBigO (analyticAt_etaBranch hk ha)
    (analyticAt_etaCirc hk) (isBigO_etaBranch_sub_etaCirc hk ha) m hm
/-- Independence of degree-$< k$ Taylor terms of `etaBranch k a` from $a \ne 0$. -/
theorem iteratedDeriv_etaBranch_zero_indep {k : ℕ} {a₁ a₂ : ℂ} (hk : 1 ≤ k) (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) {m : ℕ} (hm : m < k) :
    iteratedDeriv m (etaBranch k a₁) 0 = iteratedDeriv m (etaBranch k a₂) 0 :=
  (iteratedDeriv_etaBranch_zero_eq_etaCirc hk ha₁ hm).trans
    (iteratedDeriv_etaBranch_zero_eq_etaCirc hk ha₂ hm).symm
/-- Iterated derivatives of `etaRealBranch k a` at $0$ ($m < k$) match `etaCircReal k`. -/
theorem iteratedDeriv_etaRealBranch_zero_eq_etaCircReal {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0)
    {m : ℕ} (hm : m < k) :
    iteratedDeriv m (etaRealBranch k a) 0 = iteratedDeriv m (etaCircReal k) 0 := by
  have hO : (fun ε : ℝ ↦ etaRealBranch k a ε - etaCircReal k ε) =O[𝓝 0]
      (fun ε ↦ ε ^ (k - 1 + 1)) := by
    simpa [Nat.sub_add_cancel hk] using isBigO_etaRealBranch_sub_etaCircReal hk ha
  exact (forall_iteratedDeriv_zero_eq_iff_isBigO (analyticAt_etaRealBranch hk ha)
    (analyticAt_etaCircReal hk) (k - 1)).mpr hO m (by omega)
/-- Independence of degree-$< k$ Taylor terms of `etaRealBranch k a` from $a \ne 0$. -/
theorem iteratedDeriv_etaRealBranch_zero_indep {k : ℕ} {a₁ a₂ : ℝ} (hk : 1 ≤ k) (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) {m : ℕ} (hm : m < k) :
    iteratedDeriv m (etaRealBranch k a₁) 0 = iteratedDeriv m (etaRealBranch k a₂) 0 :=
  (iteratedDeriv_etaRealBranch_zero_eq_etaCircReal hk ha₁ hm).trans
    (iteratedDeriv_etaRealBranch_zero_eq_etaCircReal hk ha₂ hm).symm

/-- Degree-$\le k$ Maclaurin polynomial truncation of $\eta^\circ(\epsilon)$ at $\epsilon = 0$. -/
def etaCircTruncPoly (k : ℕ) (ε : ℝ) : ℝ := taylorWithinEval (etaCircReal k) k Set.univ 0 ε
theorem etaCircTruncPoly_def (k : ℕ) (ε : ℝ) :
    etaCircTruncPoly k ε = taylorWithinEval (etaCircReal k) k Set.univ 0 ε := by rfl
/-- Explicit power-sum expansion of `etaCircTruncPoly`. -/
theorem etaCircTruncPoly_eq_sum (k : ℕ) (ε : ℝ) : etaCircTruncPoly k ε =
    ∑ m ∈ Finset.range (k + 1), (m.factorial : ℝ)⁻¹ * iteratedDeriv m (etaCircReal k) 0 * ε ^ m :=
  (etaCircTruncPoly_def k ε).trans (taylorWithinEval_univ_zero_eq_sum (etaCircReal k) k ε)
/-- `etaCircTruncPoly k` is the evaluation of a real polynomial of degree at most $k$. -/
theorem exists_polynomial_etaCircTruncPoly (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ ε : ℝ, etaCircTruncPoly k ε = P.eval ε := by
  obtain ⟨P, hdeg, hP⟩ := exists_polynomial_taylorWithinEval_zero (etaCircReal k) k
  exact ⟨P, hdeg, fun ε ↦ (etaCircTruncPoly_def k ε).trans (hP ε)⟩
/-- `etaCircTruncPoly k` is real-analytic at every point $\epsilon_0 \in \mathbb{R}$. -/
theorem analyticAt_etaCircTruncPoly (k : ℕ) (ε₀ : ℝ) : AnalyticAt ℝ (etaCircTruncPoly k) ε₀ :=
  (funext (etaCircTruncPoly_def k)) ▸ analyticAt_taylorWithinEval_zero (etaCircReal k) k ε₀
/-- Truncating $\eta^\circ(\epsilon)$ at degree $k$ incurs an $O(\epsilon^{k+1})$ error at $0$. -/
theorem isBigO_etaCircTruncPoly_sub_etaCircReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ etaCircTruncPoly k ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) :=
  (isBigO_sub_taylorWithinEval_zero (analyticAt_etaCircReal hk) k).neg_left.congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [etaCircTruncPoly_def, neg_sub])
    (Eventually.of_forall fun _ ↦ rfl)
/-- Degree-$\le k + 2$ Maclaurin polynomial truncation of $\gamma^\circ(\epsilon)$ at $0$. -/
def gammaCircTruncPoly (k : ℕ) (ε : ℝ) : ℝ :=
  taylorWithinEval (gammaCircReal k) (k + 2) Set.univ 0 ε
theorem gammaCircTruncPoly_def (k : ℕ) (ε : ℝ) :
    gammaCircTruncPoly k ε = taylorWithinEval (gammaCircReal k) (k + 2) Set.univ 0 ε := by rfl
/-- Explicit power-sum expansion of `gammaCircTruncPoly`. -/
theorem gammaCircTruncPoly_eq_sum (k : ℕ) (ε : ℝ) : gammaCircTruncPoly k ε =
    ∑ m ∈ Finset.range (k + 3),
      (m.factorial : ℝ)⁻¹ * iteratedDeriv m (gammaCircReal k) 0 * ε ^ m :=
  (gammaCircTruncPoly_def k ε).trans (taylorWithinEval_univ_zero_eq_sum _ _ ε)
/-- `gammaCircTruncPoly k` is the evaluation of a real polynomial of degree at most $k + 2$. -/
theorem exists_polynomial_gammaCircTruncPoly (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k + 2 ∧ ∀ ε : ℝ, gammaCircTruncPoly k ε = P.eval ε := by
  obtain ⟨P, hdeg, hP⟩ := exists_polynomial_taylorWithinEval_zero (gammaCircReal k) (k + 2)
  exact ⟨P, hdeg, fun ε ↦ (gammaCircTruncPoly_def k ε).trans (hP ε)⟩
/-- `gammaCircTruncPoly k` is real-analytic at every point $\epsilon_0 \in \mathbb{R}$. -/
theorem analyticAt_gammaCircTruncPoly (k : ℕ) (ε₀ : ℝ) : AnalyticAt ℝ (gammaCircTruncPoly k) ε₀ :=
  (funext (gammaCircTruncPoly_def k)) ▸ analyticAt_taylorWithinEval_zero _ _ ε₀
/-- Truncating $\gamma^\circ(\epsilon)$ at degree $k + 2$ incurs an $O(\epsilon^{k+3})$ error. -/
theorem isBigO_gammaCircTruncPoly_sub_gammaCircReal {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ gammaCircTruncPoly k ε - gammaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 3)) :=
  (isBigO_sub_taylorWithinEval_zero (analyticAt_gammaCircReal hk) (k + 2)).neg_left.congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [gammaCircTruncPoly_def, neg_sub])
    (Eventually.of_forall fun _ ↦ rfl)
/-- Wong's quartic coupling $\frac{\epsilon^2}{3} + \frac{7 \epsilon^4}{6}$ for $J(n, 3)$. -/
def wongGamma (ε : ℝ) : ℝ := ε ^ 2 / 3 + 7 * ε ^ 4 / 6
theorem wongGamma_def (ε : ℝ) : wongGamma ε = ε ^ 2 / 3 + 7 * ε ^ 4 / 6 := by rfl
private lemma taylorWithinEval_zero_eq_of_isBigO {f P : ℝ → ℝ} {d : ℕ} (hf : AnalyticAt ℝ f 0)
    (hP : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞) P) (hP_ana : AnalyticAt ℝ P 0)
    (hvanish : ∀ t : ℝ, iteratedDeriv (d + 1) P t = 0)
    (hO : (fun ε : ℝ ↦ f ε - P ε) =O[𝓝 0] (fun ε ↦ ε ^ (d + 1))) (ε : ℝ) :
    taylorWithinEval f d Set.univ 0 ε = P ε := by
  have hderiv := (forall_iteratedDeriv_zero_eq_iff_isBigO hf hP_ana d).mpr hO
  have hcongr : taylorWithinEval f d Set.univ 0 ε = taylorWithinEval P d Set.univ 0 ε := by
    rw [taylorWithinEval_univ_zero_eq_sum, taylorWithinEval_univ_zero_eq_sum]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [hderiv m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := P) (n := d) (M := 0) (x₀ := 0) (x := ε)
    (fun t _ ↦ hP.contDiffAt) (fun t _ ↦ by simp [hvanish t])
  exact hcongr.trans (sub_eq_zero.mp (by simpa using hrem)).symm
/-- At $k = 3$, the degree-$5$ truncation `gammaCircTruncPoly 3` equals `wongGamma`. -/
theorem gammaCircTruncPoly_three_eq_wongGamma (ε : ℝ) : gammaCircTruncPoly 3 ε = wongGamma ε := by
  rw [gammaCircTruncPoly_def]
  have hP_eq : wongGamma = fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 2 + (7 / 6 : ℝ) * x ^ 4 := by
    ext x; rw [wongGamma_def]; ring
  exact taylorWithinEval_zero_eq_of_isBigO (analyticAt_gammaCircReal (by omega))
    (by rw [hP_eq]; fun_prop) (by rw [hP_eq]; fun_prop)
    (fun t ↦ by rw [hP_eq]; simp (disch := fun_prop) [iteratedDeriv_fun_add])
    (by simpa [wongGamma_def] using isBigO_gammaCircReal_three) ε
/-- At $k = 1$, the degree-$3$ truncation `gammaCircTruncPoly 1` equals $\epsilon^2$. -/
theorem gammaCircTruncPoly_one_eq_sq (ε : ℝ) : gammaCircTruncPoly 1 ε = ε ^ 2 := by
  rw [gammaCircTruncPoly_def]
  have hdisk : ∀ᶠ x : ℝ in 𝓝 0, x ^ 2 < 1 :=
    ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).continuousAt (x := 0)).eventually
      (gt_mem_nhds (by norm_num))
  have hO : (fun x : ℝ ↦ gammaCircReal 1 x - x ^ 2) =O[𝓝 0] (fun x ↦ x ^ 4) := by
    refine ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ 4) (𝓝 0)).neg_left).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hdisk] with x hx; rw [gammaCircReal_one hx]; ring
  exact taylorWithinEval_zero_eq_of_isBigO (analyticAt_gammaCircReal le_rfl)
    (by fun_prop) (by fun_prop) (fun _ ↦ by simp) hO ε

/-! ### 3. General-$\rho$ Quadratic-Speedup Branches and Optimality of $\rho = 0$ -/

/-- Reference coupling $\eta^\circ_\rho(\epsilon) = \eta^\circ(\epsilon) +
\sqrt{k!}\,k\rho\epsilon^k$. -/
def etaCircRho (k : ℕ) (ρ ε : ℝ) : ℝ :=
  etaCircReal k ε + Real.sqrt k.factorial * (k : ℝ) * ρ * ε ^ k
theorem etaCircRho_def (k : ℕ) (ρ ε : ℝ) :
    etaCircRho k ρ ε = etaCircReal k ε + Real.sqrt k.factorial * (k : ℝ) * ρ * ε ^ k := by rfl
@[simp] theorem etaCircRho_zero_rho (k : ℕ) (ε : ℝ) : etaCircRho k 0 ε = etaCircReal k ε := by
  simp [etaCircRho_def]
/-- Continuum running time $t_{\mathrm{run},\rho}(\epsilon) =
\frac{\pi}{\sqrt{k! (\rho^2 + 4)}\,\epsilon^k}$. -/
def runTimeEpsRho (k : ℕ) (ρ ε : ℝ) : ℝ :=
  Real.pi / (Real.sqrt (k.factorial * (ρ ^ 2 + 4)) * ε ^ k)
theorem runTimeEpsRho_def (k : ℕ) (ρ ε : ℝ) :
    runTimeEpsRho k ρ ε = Real.pi / (Real.sqrt (k.factorial * (ρ ^ 2 + 4)) * ε ^ k) := by rfl
/-- At $\rho = 0$, `runTimeEpsRho k 0` coincides with `runTimeEps k`. -/
theorem runTimeEpsRho_zero_rho (k : ℕ) : runTimeEpsRho k 0 = runTimeEps k := by
  ext ε; rw [runTimeEpsRho_def, runTimeEps_def, zero_pow two_ne_zero, zero_add,
    Real.sqrt_mul (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; ring
@[simp] theorem runTimeEpsRho_zero_rho_apply (k : ℕ) (ε : ℝ) :
    runTimeEpsRho k 0 ε = runTimeEps k ε := congrFun (runTimeEpsRho_zero_rho k) ε
/-- Upper scaling bound $t_{\mathrm{run},\rho}(\epsilon) = O(1 / \epsilon^k)$ on $(0, \infty)$. -/
theorem isBigO_runTimeEpsRho (k : ℕ) (ρ : ℝ) :
    runTimeEpsRho k ρ =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ 1 / ε ^ k) := by
  refine Asymptotics.IsBigO.of_bound (Real.pi / Real.sqrt (k.factorial * (ρ ^ 2 + 4))) ?_
  filter_upwards with ε
  rw [runTimeEpsRho_def, Real.norm_eq_abs, Real.norm_eq_abs,
    show Real.pi / (Real.sqrt (k.factorial * (ρ ^ 2 + 4)) * ε ^ k) =
      (Real.pi / Real.sqrt (k.factorial * (ρ ^ 2 + 4))) * (1 / ε ^ k) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
/-- Lower scaling bound $1 / \epsilon^k = O(t_{\mathrm{run},\rho}(\epsilon))$ on $(0, \infty)$. -/
theorem isBigO_inv_pow_runTimeEpsRho (k : ℕ) (ρ : ℝ) :
    (fun ε : ℝ ↦ 1 / ε ^ k) =O[𝓝[>] (0 : ℝ)] runTimeEpsRho k ρ := by
  have hc : 0 < Real.sqrt (k.factorial * (ρ ^ 2 + 4)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (by positivity))
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (k.factorial * (ρ ^ 2 + 4)) / Real.pi) ?_
  filter_upwards with ε
  have hid : 1 / ε ^ k = (Real.sqrt (k.factorial * (ρ ^ 2 + 4)) / Real.pi) *
      (Real.pi / (Real.sqrt (k.factorial * (ρ ^ 2 + 4)) * ε ^ k)) := by
    field_simp [Real.pi_ne_zero, hc.ne']
  rw [runTimeEpsRho_def, Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_mul,
    abs_of_pos (div_pos hc Real.pi_pos)]
/-- Asymptotic peak success probability $4 / (\rho^2 + 4)$ for general $\rho \in \mathbb{R}$. -/
def quadSpeedupPeakProb (ρ : ℝ) : ℝ := 4 / (ρ ^ 2 + 4)
theorem quadSpeedupPeakProb_def (ρ : ℝ) : quadSpeedupPeakProb ρ = 4 / (ρ ^ 2 + 4) := by rfl
/-- Strict positivity $0 < 4 / (\rho^2 + 4)$ for all $\rho \in \mathbb{R}$. -/
theorem quadSpeedupPeakProb_pos (ρ : ℝ) : 0 < quadSpeedupPeakProb ρ := by
  rw [quadSpeedupPeakProb_def]; positivity
/-- Upper bound $4 / (\rho^2 + 4) \le 1$ for all $\rho \in \mathbb{R}$. -/
theorem quadSpeedupPeakProb_le_one (ρ : ℝ) : quadSpeedupPeakProb ρ ≤ 1 := by
  rw [quadSpeedupPeakProb_def, div_le_one (by positivity)]; linarith [sq_nonneg ρ]
/-- `quadSpeedupPeakProb ρ` equals $1$ if and only if $\rho = 0$. -/
theorem quadSpeedupPeakProb_eq_one_iff (ρ : ℝ) : quadSpeedupPeakProb ρ = 1 ↔ ρ = 0 := by
  rw [quadSpeedupPeakProb_def, div_eq_one_iff_eq (by positivity)]
  exact ⟨fun h ↦ by nlinarith [sq_nonneg ρ], fun h ↦ by subst h; norm_num⟩
private lemma isBigO_etaRealBranch_sub_etaCircRho_of_inv_sub {k : ℕ} {a ρ : ℝ} (hk : 1 ≤ k)
    (ha : a ≠ 0) (hρ : 1 / a - a = ρ) :
    (fun ε : ℝ ↦ etaRealBranch k a ε - etaCircRho k ρ ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
  refine isBigO_real_of_complex (isBigO_etaBranch hk (Complex.ofReal_ne_zero.mpr ha)) ?_
  filter_upwards [eventually_ofReal_etaRealBranch hk ha, eventually_ofReal_etaCircReal hk] with
    ε h_eta h_circ
  rw [Complex.ofReal_sub, h_eta, etaCircRho_def, ← hρ, one_div]; push_cast; rw [h_circ]
/-- Closeness $\eta_{a_+(\rho)} - \eta^\circ_\rho = O(\epsilon^{k+1})$ as $\epsilon \to 0$. -/
theorem isBigO_etaRealBranch_quadBranchPlus_sub_etaCircRho {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) :
    (fun ε : ℝ ↦ etaRealBranch k (quadBranchPlus ρ) ε - etaCircRho k ρ ε) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) :=
  isBigO_etaRealBranch_sub_etaCircRho_of_inv_sub hk (quadBranchPlus_ne_zero ρ)
    (inv_sub_quadBranchPlus ρ)
/-- Closeness $\eta_{a_-(\rho)} - \eta^\circ_\rho = O(\epsilon^{k+1})$ as $\epsilon \to 0$. -/
theorem isBigO_etaRealBranch_quadBranchMinus_sub_etaCircRho {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) :
    (fun ε : ℝ ↦ etaRealBranch k (quadBranchMinus ρ) ε - etaCircRho k ρ ε) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) :=
  isBigO_etaRealBranch_sub_etaCircRho_of_inv_sub hk (quadBranchMinus_ne_zero ρ)
    (inv_sub_quadBranchMinus ρ)

private lemma isBigO_lambdaRealBranch_div_etaRealBranch_rho {k : ℕ} {a ρ : ℝ} (hk : 1 ≤ k)
    (ha : a ≠ 0) (hρ : 1 / a - a = ρ) :
    (fun ε : ℝ ↦ lambdaRealBranch k a ε / etaRealBranch k a ε -
      (rescaledEigReal k 0 ε / etaCircRho k ρ ε + Real.sqrt k.factorial / a * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam : (fun ε : ℝ ↦ lambdaRealBranch k a ε -
      (rescaledEigReal k 0 ε + Real.sqrt k.factorial * (k : ℝ) / a * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    refine isBigO_real_of_complex (isBigO_lambdaBranch hk (Complex.ofReal_ne_zero.mpr ha)) ?_
    filter_upwards [eventually_ofReal_lambdaRealBranch hk ha] with ε h_lam
    rw [Complex.ofReal_sub, h_lam, Complex.ofReal_add, ofReal_rescaledEigReal]; push_cast; rfl
  have hηa : AnalyticAt ℝ (etaRealBranch k a) 0 := analyticAt_etaRealBranch hk ha
  have hηρ : AnalyticAt ℝ (etaCircRho k ρ) 0 :=
    (funext (etaCircRho_def k ρ)) ▸ (analyticAt_etaCircReal hk).add (by fun_prop)
  have hηa0 : etaRealBranch k a 0 = (k : ℝ) := etaRealBranch_zero k a
  have hηρ0 : etaCircRho k ρ 0 = (k : ℝ) := by
    rw [etaCircRho_def, etaCircReal_zero hk, zero_pow (by omega : k ≠ 0), mul_zero, add_zero]
  have hηa_inv : AnalyticAt ℝ (fun ε ↦ (etaRealBranch k a ε)⁻¹) 0 := hηa.inv (hηa0 ▸ hk_ne)
  have hprod_inv : AnalyticAt ℝ (fun ε ↦ (etaRealBranch k a ε * etaCircRho k ρ ε)⁻¹) 0 :=
    (hηa.mul hηρ).inv (by
      change etaRealBranch k a 0 * etaCircRho k ρ 0 ≠ 0; rw [hηa0, hηρ0]; positivity)
  have ht1 : (fun ε : ℝ ↦ (lambdaRealBranch k a ε - (rescaledEigReal k 0 ε +
      Real.sqrt k.factorial * (k : ℝ) / a * ε ^ k)) * (etaRealBranch k a ε)⁻¹) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by simpa using hlam.mul (hηa_inv.continuousAt.isBigO_one ℝ)
  have hr0 : (rescaledEigReal k 0) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((funext (rescaledEigReal_def k 0) ▸ by fun_prop :
      Continuous (rescaledEigReal k 0)).continuousAt).isBigO_one ℝ
  have ht2 : (fun ε : ℝ ↦ rescaledEigReal k 0 ε * ((etaCircRho k ρ ε - etaRealBranch k a ε) *
      (etaRealBranch k a ε * etaCircRho k ρ ε)⁻¹)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) :=
    (hr0.mul (((isBigO_etaRealBranch_sub_etaCircRho_of_inv_sub hk ha hρ).neg_left).mul
      (hprod_inv.continuousAt.isBigO_one ℝ))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ by simp)
  have ht3 : (fun ε : ℝ ↦ (Real.sqrt k.factorial / a * ε ^ k) *
      ((k : ℝ) * (etaRealBranch k a ε)⁻¹ - 1)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
    have hlin : (fun ε : ℝ ↦ (k : ℝ) * (etaRealBranch k a ε)⁻¹ - 1) =O[𝓝 0] (fun ε ↦ ε) := by
      simpa [hηa0, mul_inv_cancel₀ hk_ne] using
        ((analyticAt_const (v := (k : ℝ))).mul hηa_inv).differentiableAt.isBigO_sub
    simpa [pow_succ] using ((Asymptotics.isBigO_refl _ _).const_mul_left _).mul hlin
  refine ((ht1.add ht2).add ht3).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hηa.continuousAt.eventually_ne (hηa0 ▸ hk_ne),
    hηρ.continuousAt.eventually_ne (hηρ0 ▸ hk_ne)] with ε ha_ne hρ_ne
  field_simp [ha_ne, hρ_ne, ha]; ring

/-- For every $1 \le k$ and $\rho \in \mathbb{R}$, the relative phase between the $a_+(\rho)$ and
$a_-(\rho)$ branches at `runTimeEpsRho k ρ ε` converges to $\pi$ as $\epsilon \to 0^+$. -/
theorem tendsto_phaseDiffRho_runTimeEpsRho {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) :
    Tendsto (fun ε : ℝ ↦
      (lambdaRealBranch k (quadBranchPlus ρ) ε / etaRealBranch k (quadBranchPlus ρ) ε -
        lambdaRealBranch k (quadBranchMinus ρ) ε / etaRealBranch k (quadBranchMinus ρ) ε) *
        runTimeEpsRho k ρ ε) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
  let Δ : ℝ → ℝ := fun ε ↦
    lambdaRealBranch k (quadBranchPlus ρ) ε / etaRealBranch k (quadBranchPlus ρ) ε -
      lambdaRealBranch k (quadBranchMinus ρ) ε / etaRealBranch k (quadBranchMinus ρ) ε
  let c : ℝ := Real.sqrt (k.factorial * (ρ ^ 2 + 4))
  have hplus := isBigO_lambdaRealBranch_div_etaRealBranch_rho hk (quadBranchPlus_ne_zero ρ)
    (inv_sub_quadBranchPlus ρ)
  have hminus := isBigO_lambdaRealBranch_div_etaRealBranch_rho hk (quadBranchMinus_ne_zero ρ)
    (inv_sub_quadBranchMinus ρ)
  have hcoeff : Real.sqrt k.factorial / quadBranchPlus ρ -
      Real.sqrt k.factorial / quadBranchMinus ρ = c := by
    have hinv : 1 / quadBranchPlus ρ - 1 / quadBranchMinus ρ = Real.sqrt (ρ ^ 2 + 4) := by
      have hsub : quadBranchPlus ρ - quadBranchMinus ρ = Real.sqrt (ρ ^ 2 + 4) := by
        rw [quadBranchPlus_def, quadBranchMinus_def]; ring
      linarith [inv_sub_quadBranchPlus ρ, inv_sub_quadBranchMinus ρ, hsub]
    calc Real.sqrt k.factorial / quadBranchPlus ρ - Real.sqrt k.factorial / quadBranchMinus ρ
        = Real.sqrt k.factorial * (1 / quadBranchPlus ρ - 1 / quadBranchMinus ρ) := by ring
      _ = c := by rw [hinv, ← Real.sqrt_mul (Nat.cast_nonneg _) (ρ ^ 2 + 4)]
  have hdiff : (fun ε : ℝ ↦ Δ ε - c * ε ^ k) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) :=
    (hplus.sub hminus).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [Δ]; rw [← hcoeff]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hprod : (fun ε : ℝ ↦ (Δ ε - c * ε ^ k) * runTimeEpsRho k ρ ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε) :=
    ((hdiff.mono nhdsWithin_le_nhds).mul (isBigO_runTimeEpsRho k ρ)).congr'
      (Eventually.of_forall fun _ ↦ rfl) (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hp : ε ^ k ≠ 0 := (pow_pos hε k).ne'; rw [pow_succ]; field_simp [hp])
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun ε : ℝ ↦ Δ ε * runTimeEpsRho k ρ ε - Real.pi) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hprod.trans_tendsto hid).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hc : c ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (by positivity))).ne'
      have hp : ε ^ k ≠ 0 := (pow_pos hε k).ne'
      rw [runTimeEpsRho_def]; field_simp [hc, hp]; dsimp only [c]; ring)
  simpa [Δ] using hzero.add_const Real.pi

end Papers.arxiv_2108_01992
