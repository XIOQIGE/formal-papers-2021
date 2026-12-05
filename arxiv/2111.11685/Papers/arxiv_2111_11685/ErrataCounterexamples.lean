module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Swarup Mondal, "Boundedness and
   Nuclearity of pseudo-differential operators on Homogeneous Trees", arXiv:2111.11685,
   https://arxiv.org/abs/2111.11685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11685.BoundednessWeakType
public import PaperLib.Analysis.OperatorIdeal.LpNuclearKernel
public import PaperLib.Analysis.OperatorIdeal.SchattenFractionalPower

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

/-!
# Counterexamples for Source Discrepancies 1–3 in `arXiv:2111.11685v1`

Constructs explicit, genuine-carrier counterexamples on `regularTreeGraph 3` ($q = 2$),
$\mathbb{R}$, and $\mathrm{Fin}\ 1$ establishing Errata 1–3 documented in
`README.md#formalization-notes`
(Errata 4–8 appear in `Papers.arxiv_2111_11685.ErrataSymbolProducts`):

1. **Plancherel normalizing constant (`main.tex:235`)**: `erratum1_plancherelConstantPaper_fails`.
2. **Omitted exponential weight in `r`-Schatten criterion (`main.tex:321-326`, Corollary 3.3)**:
   `erratum2_cor33_unweighted_integral_diverges`.
3. **Exponent typo $L^{p_1}$ for $L^{p_1'}$ (`main.tex:523`, Theorem 5.1 `\label{11}`)**:
   `erratum3_thm51_lp1_instead_of_dual_fails`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2111_11685

/-! ### Erratum 1: Plancherel Normalizing Constant (`main.tex:235`) -/

/-- Counterexample to the printed Plancherel constant $c_P = q \log q / (4\pi(q + 1))$ at
`main.tex:235`: on the cubic homogeneous tree ($q = 2$), scaling the Helgason inversion integral of
the Dirac mass $\delta_o$ at $o$ by `plancherelConstantPaper 2 / plancherelConstant 2` yields
$1 / 2 \ne 1 = \delta_o(o)$, and `plancherelConstantPaper 2 ≠ plancherelConstant 2`. -/
theorem erratum1_plancherelConstantPaper_fails :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    (∫ p : T.TreeBoundary × ℝ,
      ((plancherelConstantPaper 2 / plancherelConstant 2 : ℝ) : ℂ) *
        (T.helgasonKernel 2 o o p *
          treeHelgasonTransform T 2 o (Finsupp.single o (1 : ℂ)) p.1 p.2)
      ∂(treePhaseMeasure T 2 o)) ≠ (Finsupp.single o (1 : ℂ)) o ∧
      plancherelConstantPaper 2 ≠ plancherelConstant 2 := by
  intro T o
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl (isTree_regularTreeGraph 3)
      (isRegularOfDegree_regularTreeGraph 3) o
  have hratio : plancherelConstantPaper 2 / plancherelConstant 2 = 1 / 2 := by
    have hp : 0 < plancherelConstantPaper 2 := by
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [plancherelConstantPaper_def]; positivity
    rw [plancherelConstant_eq_two_mul_paper 2]
    field_simp [hp.ne']
  refine ⟨?_, ?_⟩
  · have hcongr : (fun p : T.TreeBoundary × ℝ ↦
        ((plancherelConstantPaper 2 / plancherelConstant 2 : ℝ) : ℂ) *
          (T.helgasonKernel 2 o o p *
            treeHelgasonTransform T 2 o (Finsupp.single o (1 : ℂ)) p.1 p.2)) =
        fun _ ↦ (1 / 2 : ℂ) := by
      funext p
      rw [hratio, T.helgasonKernel_def, treeHelgasonTransform_of_finsupp]
      simp [Finsupp.single_apply]
    rw [hcongr, integral_const, probReal_univ, one_smul, Finsupp.single_eq_same]
    norm_num
  · intro heq
    have h2 := plancherelConstant_eq_two_mul_paper 2
    rw [← heq] at h2
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hp : 0 < plancherelConstantPaper 2 := by
      rw [plancherelConstantPaper_def]; positivity
    linarith

/-! ### Erratum 2: Omitted Exponential Weight in Corollary 3.3 (`main.tex:321-326`) -/

private theorem norm_sq_Lp_two_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (U : MeasureTheory.Lp ℂ 2 μ) :
    ‖U‖ ^ 2 = ∫ p, ‖(U : α → ℂ) p‖ ^ 2 ∂μ := by
  have hinner : (⟪U, U⟫_ℂ).re = ‖U‖ ^ 2 := by
    change RCLike.re ⟪U, U⟫_ℂ = ‖U‖ ^ 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) U
  rw [← hinner, MeasureTheory.L2.inner_def]
  have hint : Integrable (fun p : α ↦ ⟪(U : α → ℂ) p, (U : α → ℂ) p⟫_ℂ) μ :=
    L2.integrable_inner U U
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change RCLike.re ⟪(U : α → ℂ) p, (U : α → ℂ) p⟫_ℂ = ‖(U : α → ℂ) p‖ ^ 2
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ((U : α → ℂ) p)

/-- Counterexample to the unweighted $r$-Schatten integral in Corollary 3.3 (`main.tex:323`):
on the cubic homogeneous tree ($q = 2$), let $u = \|w\|_{\ell^2}^{-1} w$ be the unit vector
supported along a geodesic ray $\omega_0$ with $w(o) = 1$ and $w(x_n) = \frac{1}{10(n + 1)}$
($n \ge 1$). The rank-1 orthogonal projection $P = \mathrm{rankOne}\ \mathbb{C}\ u\ u$ is
compact, trace class ($P \in S_1$, $|P|^{1/2} = P$), and represented by the measurable symbol
$\sigma_1(x, \omega, s) = q^{-(\frac{1}{2} - i s) h_\omega(x)} u(x)\, (\mathcal{H} u)(\omega, s)$.
The repaired weighted sum $\sum_{x \in \mathfrak{X}} \int_{\Omega \times \mathbb{R}} q^{h_\omega(x)}
|\sigma_1(x, \omega, s)|^2\, d(\nu_o \otimes \mu)$ converges (to $1$), whereas the printed
unweighted sum $\sum_{x \in \mathfrak{X}} \int_{\Omega \times \mathbb{R}}
|\sigma_1(x, \omega, s)|^2\, d(\nu_o \otimes \mu)$ diverges. -/
theorem erratum2_cor33_unweighted_integral_diverges :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    ∃ (P : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2)
      (σ₁ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ),
      IsCompactOperator P ∧
      P.MemSchatten 1 ∧
      P.modulus ^ (1 / 2 : ℝ) = P ∧
      (∀ x : RegularTreeVertex 3, Measurable (σ₁ x)) ∧
      RepresentsPseudoDiffOp T o 2 σ₁ (P.modulus ^ (1 / 2 : ℝ)) ∧
      (∀ x : RegularTreeVertex 3,
        MemLp (conjugateSymbolKernel T o 2 σ₁ x) 2 (treePhaseMeasure T 2 o)) ∧
      Summable (fun x : RegularTreeVertex 3 ↦
        ∫ p, (2 : ℝ) ^ (T.treeBusemann o p.1 x : ℝ) * ‖σ₁ x p‖ ^ 2
          ∂(treePhaseMeasure T 2 o)) ∧
      ¬ Summable (fun x : RegularTreeVertex 3 ↦
        ∫ p, ‖σ₁ x p‖ ^ 2 ∂(treePhaseMeasure T 2 o)) := by
  classical
  intro T o
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  have hhm : IsProbabilityMeasure (T.harmonicMeasure o) :=
    T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ 2) hTree hReg o
  have hpm : IsProbabilityMeasure (ProbabilityTheory.plancherelMeasure 2) :=
    ProbabilityTheory.isProbabilityMeasure_plancherelMeasure le_rfl
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl hTree hReg o
  have hμ_eq : treePhaseMeasure T 2 o =
      (T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure 2) := by
    rw [treePhaseMeasure_def, treePlancherelMeasure_def]
  obtain ⟨ω₀⟩ := T.nonempty_treeBoundary (by omega : 1 ≤ 2) hTree hReg o
  let ray : ℕ → RegularTreeVertex 3 := fun n ↦ T.rayFrom o ω₀ n
  have hray_inj : Function.Injective ray := by
    intro m n hmn
    have hm := T.dist_rayFrom hTree o ω₀ m
    have hn := T.dist_rayFrom hTree o ω₀ n
    dsimp only [ray] at hmn
    rw [hmn, hn] at hm
    exact hm.symm
  have hray0 : ray 0 = o := T.rayFrom_zero hTree o ω₀
  let coeff : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (10 * ((n : ℝ) + 1))⁻¹
  have hcoeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
    dsimp only [coeff]; split_ifs <;> positivity
  have hcoeff_sum_tail : Summable fun k : ℕ ↦ coeff (k + 1) ^ 2 := by
    have heq : (fun k : ℕ ↦ coeff (k + 1) ^ 2) =
        fun k : ℕ ↦ (1 / 100 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
      funext k
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [coeff, hk, ↓reduceIte]
      have hcast : (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, mul_inv, mul_pow, inv_pow, inv_pow]
      norm_num
    rw [heq]
    refine ((summable_nat_add_iff (f := fun m : ℕ ↦ ((m : ℝ) ^ (2 : ℝ))⁻¹) 2).mpr ?_).mul_left _
    rw [Real.summable_nat_rpow_inv]
    norm_num
  have hcoeff_sum : Summable fun n : ℕ ↦ coeff n ^ 2 :=
    (summable_nat_add_iff 1).mp hcoeff_sum_tail
  have htail_le : ∑' k : ℕ, coeff (k + 1) ^ 2 ≤ 1 / 100 := by
    have htele (N : ℕ) : ∑ k ∈ Finset.range N, coeff (k + 1) ^ 2 ≤ 1 / 100 := by
      have hterm (k : ℕ) : coeff (k + 1) ^ 2 ≤
          (1 / 100 : ℝ) * (((k + 1 : ℝ))⁻¹ - ((k + 2 : ℝ))⁻¹) := by
        have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [coeff, hk, ↓reduceIte]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        have hle_prod : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
        have hdiff_eq : ((k + 1 : ℝ))⁻¹ - ((k + 2 : ℝ))⁻¹ =
            (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
          field_simp [hk1.ne', hk2.ne']; ring
        rw [hstep1, hdiff_eq]
        calc (10 * ((k : ℝ) + 2))⁻¹ ^ 2
            = (1 / 100 : ℝ) * (((k : ℝ) + 2) ^ 2)⁻¹ := by
                rw [mul_inv, mul_pow, inv_pow]; norm_num
          _ ≤ (1 / 100 : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hk1 hk2) hle_prod) (by norm_num)
      have hsum_range :
          ∑ k ∈ Finset.range N, (1 / 100 : ℝ) * (((k + 1 : ℝ))⁻¹ - ((k + 2 : ℝ))⁻¹) =
            (1 / 100 : ℝ) * (1 - ((N + 1 : ℝ))⁻¹) := by
        rw [← Finset.mul_sum]
        congr 1
        have hshift :
            (∑ k ∈ Finset.range N, (((k + 1 : ℝ))⁻¹ - ((k + 2 : ℝ))⁻¹)) =
              ∑ k ∈ Finset.range N, (((k : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + 1)⁻¹) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast; ring
        rw [hshift, Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) N]
        norm_num
      have hsub_le : (1 / 100 : ℝ) * (1 - ((N + 1 : ℝ))⁻¹) ≤ 1 / 100 := by
        have : (0 : ℝ) ≤ ((N + 1 : ℝ))⁻¹ := by positivity
        linarith
      exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans (hsum_range ▸ hsub_le)
    exact le_of_tendsto hcoeff_sum_tail.hasSum.tendsto_sum_nat (Eventually.of_forall htele)
  let wfn : RegularTreeVertex 3 → ℂ := fun x ↦
    if h : x ∈ Set.range ray then (coeff h.choose : ℂ) else 0
  have hwfn_ray (n : ℕ) : wfn (ray n) = (coeff n : ℂ) := by
    have hex : ray n ∈ Set.range ray := ⟨n, rfl⟩
    have hch : hex.choose = n := hray_inj hex.choose_spec
    simp only [wfn, hex, ↓reduceDIte, hch]
  have hwfn_mem2 : Memℓp wfn 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hsum_nat : Summable fun n : ℕ ↦ ‖wfn (ray n)‖ ^ (2 : ℝ) := by
      refine hcoeff_sum.congr fun n ↦ ?_
      rw [hwfn_ray n, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoeff_nonneg n),
        Real.rpow_two]
    refine (hray_inj.summable_iff fun x hx ↦ ?_).mp hsum_nat
    simp only [wfn, hx, ↓reduceDIte, norm_zero]
    norm_num
  let w : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := ⟨wfn, hwfn_mem2⟩
  let e₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := lp.single 2 o 1
  have hw_pos : 0 < ‖w‖ := by
    have h1 : (1 : ℝ) ≤ ‖w‖ := by
      have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) w o
      have hwo : w o = 1 := by
        change wfn o = 1
        rw [← hray0, hwfn_ray 0]
        simp [coeff]
      simpa [hwo] using hle
    linarith
  let c₀ : ℝ := ‖w‖⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hw_pos
  let u : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := (c₀ : ℂ) • w
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u, c₀]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le, inv_mul_cancel₀ hw_pos.ne']
  have hu_real (x : RegularTreeVertex 3) : starRingEnd ℂ (u x) = u x := by
    change starRingEnd ℂ ((c₀ : ℂ) * wfn x) = (c₀ : ℂ) * wfn x
    rw [map_mul, Complex.conj_ofReal]
    dsimp only [wfn]
    split_ifs <;> simp
  let r₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := w - e₀
  have hr₀_norm_sq : ‖r₀‖ ^ 2 ≤ 1 / 100 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hn : ‖r₀‖ ^ 2 = ∑' x : RegularTreeVertex 3, ‖r₀ x‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) r₀
    rw [hn]
    have hsum_r₀ : Summable fun x : RegularTreeVertex 3 ↦ ‖r₀ x‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp r₀)
    have hr₀_apply (x : RegularTreeVertex 3) : r₀ x = wfn x - e₀ x := rfl
    have hzero_off (x : RegularTreeVertex 3) (hx : x ∉ Set.range ray) : ‖r₀ x‖ ^ 2 = 0 := by
      have hxo : x ≠ o := fun heq ↦ hx ⟨0, heq ▸ hray0⟩
      have hwfn0 : wfn x = 0 := by simp only [wfn, hx, ↓reduceDIte]
      have he0 : e₀ x = 0 := by simp [e₀, hxo]
      rw [hr₀_apply, hwfn0, he0, sub_zero, norm_zero, zero_pow two_ne_zero]
    have hsum_nat : Summable fun n : ℕ ↦ ‖r₀ (ray n)‖ ^ 2 :=
      hsum_r₀.comp_injective hray_inj
    have htsum_nat : (∑' x : RegularTreeVertex 3, ‖r₀ x‖ ^ 2) =
        ∑' n : ℕ, ‖r₀ (ray n)‖ ^ 2 :=
      (hray_inj.tsum_eq fun x hx ↦ by
        by_contra hnot
        exact hx (hzero_off x hnot)).symm
    have hshift : (∑' n : ℕ, ‖r₀ (ray n)‖ ^ 2) = ∑' k : ℕ, ‖r₀ (ray (k + 1))‖ ^ 2 := by
      rw [hsum_nat.tsum_eq_zero_add]
      have hz : r₀ (ray 0) = 0 := by
        rw [hr₀_apply, hray0, ← hray0, hwfn_ray 0]
        simp [coeff, e₀, hray0]
      simp [hz]
    have heq_tail : (fun k : ℕ ↦ ‖r₀ (ray (k + 1))‖ ^ 2) = fun k : ℕ ↦ coeff (k + 1) ^ 2 := by
      funext k
      have hne : ray (k + 1) ≠ o := fun heq ↦ Nat.succ_ne_zero k (hray_inj (heq.trans hray0.symm))
      have hr : r₀ (ray (k + 1)) = (coeff (k + 1) : ℂ) := by
        rw [hr₀_apply, hwfn_ray (k + 1)]
        simp [e₀, hne]
      rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoeff_nonneg (k + 1))]
    rw [htsum_nat, hshift, heq_tail]
    exact htail_le
  let r : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := (c₀ : ℂ) • r₀
  have hu_split : u = (c₀ : ℂ) • e₀ + r := by
    dsimp only [u, r, r₀]
    rw [← smul_add, add_sub_cancel]
  have hr_norm_sq : ‖r‖ ^ 2 ≤ c₀ ^ 2 / 100 := by
    dsimp only [r]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le, mul_pow]
    calc c₀ ^ 2 * ‖r₀‖ ^ 2 ≤ c₀ ^ 2 * (1 / 100) :=
          mul_le_mul_of_nonneg_left hr₀_norm_sq (sq_nonneg c₀)
      _ = c₀ ^ 2 / 100 := by ring
  let P : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 :=
    InnerProductSpace.rankOne ℂ u u
  have hP1 : P.MemSchatten 1 := by
    rw [ContinuousLinearMap.memSchatten_iff_mem_finiteSubmodule_schatten le_rfl,
      TauCeti.OperatorIdealFamily.schatten_one]
    exact ContinuousLinearMap.rankOne_mem_traceClass u u
  have hP_compact : IsCompactOperator P := hP1.isCompactOperator
  have hPpos : P.IsPositive := InnerProductSpace.isPositive_rankOne_self u
  have hPsq : P * P = P := InnerProductSpace.isIdempotentElem_rankOne_self hu_norm
  have hrpow : P.modulus ^ (1 / 2 : ℝ) = P := by
    rw [hPpos.modulus_eq]
    have hPnn : (0 : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2) ≤ P :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr hPpos
    have hsqrt : CFC.sqrt P = P :=
      (CFC.sqrt_eq_iff P P hPnn hPnn).mpr hPsq
    rw [← CFC.sqrt_eq_rpow]
    exact hsqrt
  let Φ : MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure 2)) :=
    T.helgasonEquiv le_rfl hTree hReg o u
  have hΦ_norm_sq : ∫ p, ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) = 1 := by
    rw [hμ_eq, ← norm_sq_Lp_two_local Φ]
    have hn : ‖Φ‖ = 1 := by
      dsimp only [Φ]
      rw [T.norm_helgasonEquiv le_rfl hTree hReg o u, hu_norm]
    rw [hn, one_pow]
  have hΦ_sq_int : Integrable (fun p ↦ ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2)
      (treePhaseMeasure T 2 o) := by
    rw [hμ_eq]
    have hint : Integrable (fun p ↦
        ⟪(Φ : T.TreeBoundary × ℝ → ℂ) p, (Φ : T.TreeBoundary × ℝ → ℂ) p⟫_ℂ)
        ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure 2)) :=
      L2.integrable_inner Φ Φ
    simpa [inner_self_eq_norm_sq (𝕜 := ℂ), ← Complex.ofReal_pow, Complex.ofReal_re] using
      ContinuousLinearMap.integrable_comp Complex.reCLM hint
  let σ₁ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun x p ↦
    (T.helgasonKernel 2 o x p)⁻¹ * (u x * (Φ : T.TreeBoundary × ℝ → ℂ) p)
  have hσ₁_meas (x : RegularTreeVertex 3) : Measurable (σ₁ x) :=
    ((T.measurable_helgasonKernel hTree 2 o x).inv).mul
      (measurable_const.mul (Lp.stronglyMeasurable Φ).measurable)
  have hk_ne (x : RegularTreeVertex 3) (p : T.TreeBoundary × ℝ) :
      T.helgasonKernel 2 o x p ≠ 0 := by
    rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hconj_eq (x : RegularTreeVertex 3) (p : T.TreeBoundary × ℝ) :
      conjugateSymbolKernel T o 2 σ₁ x p =
        u x * starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p) := by
    dsimp only [σ₁]
    rw [conjugateSymbolKernel_def, map_mul, map_mul, map_inv₀, star_helgasonKernel_eq T (by omega),
      hu_real x]
    have hck_ne : helgasonConjKernel T 2 o x p ≠ 0 := by
      rw [← star_helgasonKernel_eq T (by omega)]
      exact (map_ne_zero (starRingEnd ℂ)).2 (hk_ne x p)
    calc (helgasonConjKernel T 2 o x p)⁻¹ * (u x * starRingEnd ℂ ((Φ : _ → ℂ) p)) *
          helgasonConjKernel T 2 o x p
        = ((helgasonConjKernel T 2 o x p)⁻¹ * helgasonConjKernel T 2 o x p) *
            (u x * starRingEnd ℂ ((Φ : _ → ℂ) p)) := by ring
      _ = u x * starRingEnd ℂ ((Φ : _ → ℂ) p) := by rw [inv_mul_cancel₀ hck_ne, one_mul]
  have hconj_mem2 (x : RegularTreeVertex 3) :
      MemLp (conjugateSymbolKernel T o 2 σ₁ x) 2 (treePhaseMeasure T 2 o) := by
    have hcongr : conjugateSymbolKernel T o 2 σ₁ x =
        fun p ↦ u x * (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((Φ : T.TreeBoundary × ℝ → ℂ) p) :=
      funext (hconj_eq x)
    rw [hcongr, hμ_eq]
    exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (Lp.memLp Φ)).const_mul (u x)
  have hσ₁_int (x : RegularTreeVertex 3) : Integrable (σ₁ x) (treePhaseMeasure T 2 o) := by
    have hΦ_int : Integrable (fun p ↦ u x * (Φ : T.TreeBoundary × ℝ → ℂ) p)
        (treePhaseMeasure T 2 o) := by
      rw [hμ_eq]
      exact ((Lp.memLp Φ).integrable one_le_two).const_mul (u x)
    refine hΦ_int.bdd_mul (c := (2 : ℝ) ^ ((T.dist o x : ℝ) / 2))
      (T.measurable_helgasonKernel hTree 2 o x).inv.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hq0 : (0 : ℝ) < 2 := by norm_num
    rw [norm_inv, T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num), Complex.norm_exp]
    simp only [Nat.cast_ofNat]
    have hre : (Complex.log (2 : ℂ) *
        ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))).re =
        Real.log 2 * ((T.treeBusemann o p.1 x : ℝ) / 2) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log hq0.le, Complex.re_ofReal_mul]
      congr 1; simp [Complex.mul_re]; ring
    rw [hre, ← Real.rpow_def_of_pos hq0, ← Real.rpow_neg hq0.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hb : -(T.dist o x : ℝ) ≤ (T.treeBusemann o p.1 x : ℝ) := by
      exact_mod_cast (abs_le.mp (T.abs_treeBusemann_le o p.1 x)).1
    linarith
  have hker_eq (x y : RegularTreeVertex 3) : pseudoDiffKernel T o 2 σ₁ x y = u x * u y := by
    rw [pseudoDiffKernel_def]
    have hcongr : (fun p : T.TreeBoundary × ℝ ↦
        T.helgasonKernel 2 o x p * helgasonConjKernel T 2 o y p * σ₁ x p) =
        fun p ↦ u x * (starRingEnd ℂ (T.helgasonKernel 2 o y p) *
          (Φ : T.TreeBoundary × ℝ → ℂ) p) := by
      funext p
      dsimp only [σ₁]
      rw [star_helgasonKernel_eq T (by omega)]
      calc T.helgasonKernel 2 o x p * helgasonConjKernel T 2 o y p *
            ((T.helgasonKernel 2 o x p)⁻¹ * (u x * (Φ : _ → ℂ) p))
          = (T.helgasonKernel 2 o x p * (T.helgasonKernel 2 o x p)⁻¹) *
              (u x * (helgasonConjKernel T 2 o y p * (Φ : _ → ℂ) p)) := by ring
        _ = u x * (helgasonConjKernel T 2 o y p * (Φ : _ → ℂ) p) := by
            rw [mul_inv_cancel₀ (hk_ne x p), one_mul]
    rw [hcongr, integral_const_mul]
    have hinv_Φ :
        (∫ p : T.TreeBoundary × ℝ,
          starRingEnd ℂ (T.helgasonKernel 2 o y p) * (Φ : T.TreeBoundary × ℝ → ℂ) p
            ∂(treePhaseMeasure T 2 o)) = u y := by
      have hsymm := T.helgasonEquiv_symm_apply le_rfl hTree hReg o Φ y
      rw [show (T.helgasonEquiv le_rfl hTree hReg o).symm Φ = u from
        LinearIsometryEquiv.symm_apply_apply _ u] at hsymm
      rw [hμ_eq, ← hsymm]
    rw [hinv_Φ]
  have hrep : RepresentsPseudoDiffOp T o 2 σ₁ (P.modulus ^ (1 / 2 : ℝ)) := by
    rw [hrpow]
    intro f x
    rw [pseudoDiffOp_eq_sum_kernel_of_finsupp T (by omega) hTree o (hσ₁_int x) f]
    have hP_eval : P (finsuppToLp 2 f) x = ∑ y ∈ f.support, (u x * u y) * f y := by
      have hf_sum : finsuppToLp 2 f = ∑ y ∈ f.support, lp.single 2 y (f y) := by
        rw [finsuppToLp_def]
      have hinner : ⟪u, finsuppToLp 2 f⟫_ℂ = ∑ y ∈ f.support, u y * f y := by
        rw [hf_sum, inner_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [lp.inner_single_right, RCLike.inner_apply, hu_real y]
        ring
      simp only [P, InnerProductSpace.rankOne_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hP_eval]
    refine Finset.sum_congr rfl fun y _ ↦ by rw [hker_eq x y]
  have hweighted : Summable (fun x : RegularTreeVertex 3 ↦
      ∫ p, (2 : ℝ) ^ (T.treeBusemann o p.1 x : ℝ) * ‖σ₁ x p‖ ^ 2
        ∂(treePhaseMeasure T 2 o)) := by
    have heq_int (x : RegularTreeVertex 3) :
        (∫ p, (2 : ℝ) ^ (T.treeBusemann o p.1 x : ℝ) * ‖σ₁ x p‖ ^ 2
          ∂(treePhaseMeasure T 2 o)) = ‖u x‖ ^ 2 := by
      have hcongr : (fun p : T.TreeBoundary × ℝ ↦
          (2 : ℝ) ^ (T.treeBusemann o p.1 x : ℝ) * ‖σ₁ x p‖ ^ 2) =
          fun p ↦ ‖u x‖ ^ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 := by
        funext p
        have h1 : ‖conjugateSymbolKernel T o 2 σ₁ x p‖ ^ 2 =
            (2 : ℝ) ^ (T.treeBusemann o p.1 x : ℝ) * ‖σ₁ x p‖ ^ 2 := by
          rw [norm_conjugateSymbolKernel T (by omega) o σ₁ x p, mul_pow, mul_comm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← h1, hconj_eq x p, norm_mul, starRingEnd_apply, norm_star, mul_pow]
      rw [hcongr, integral_const_mul, hΦ_norm_sq, mul_one]
    simp_rw [heq_int]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa [h2, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u)
  refine ⟨P, σ₁, hP_compact, hP1, hrpow, hσ₁_meas, hrep, hconj_mem2, hweighted, ?_⟩
  let E : Set T.TreeBoundary := (T.treeCylinder o (ray 1))ᶜ
  let S : Set (T.TreeBoundary × ℝ) := E ×ˢ Set.univ
  have hS_meas : MeasurableSet S :=
    (T.measurableSet_treeCylinder o (ray 1)).compl.prod MeasurableSet.univ
  have hray1_ne : ray 1 ≠ o := fun heq ↦
    Nat.one_ne_zero (hray_inj (heq.trans hray0.symm))
  have hS_prob : (treePhaseMeasure T 2 o).real S = 2 / 3 := by
    have hcyl : T.harmonicMeasure o (T.treeCylinder o (ray 1)) = (3 : ℝ≥0∞)⁻¹ := by
      rw [T.harmonicMeasure_treeCylinder (by omega : 1 ≤ 2) hTree hReg o hray1_ne,
        T.dist_rayFrom hTree o ω₀ 1]
      norm_num
    have hE_real : (T.harmonicMeasure o).real E = 2 / 3 := by
      have hcyl_ne : T.harmonicMeasure o (T.treeCylinder o (ray 1)) ≠ ⊤ := measure_ne_top _ _
      rw [Measure.real, show E = (T.treeCylinder o (ray 1))ᶜ from rfl,
        measure_compl (T.measurableSet_treeCylinder o (ray 1)) hcyl_ne, hcyl, measure_univ,
        ENNReal.toReal_sub_of_le (by rw [← hcyl]; exact prob_le_one) (by norm_num),
        ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    rw [hμ_eq, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    exact hE_real
  let Ψ : MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure 2)) :=
    T.helgasonEquiv le_rfl hTree hReg o r
  have hΨ_norm_sq : ∫ p, ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) =
      ‖r‖ ^ 2 := by
    rw [hμ_eq, ← norm_sq_Lp_two_local Ψ]
    dsimp only [Ψ]
    rw [T.norm_helgasonEquiv le_rfl hTree hReg o r]
  have hΨ_sq_int : Integrable (fun p ↦ ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2)
      (treePhaseMeasure T 2 o) := by
    rw [hμ_eq]
    have hint : Integrable (fun p ↦
        ⟪(Ψ : T.TreeBoundary × ℝ → ℂ) p, (Ψ : T.TreeBoundary × ℝ → ℂ) p⟫_ℂ)
        ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure 2)) :=
      L2.integrable_inner Ψ Ψ
    simpa [inner_self_eq_norm_sq (𝕜 := ℂ), ← Complex.ofReal_pow, Complex.ofReal_re] using
      ContinuousLinearMap.integrable_comp Complex.reCLM hint
  have hΦ_ae_split : (fun p : T.TreeBoundary × ℝ ↦ (Φ : T.TreeBoundary × ℝ → ℂ) p) =ᵐ[
      treePhaseMeasure T 2 o]
      fun p ↦ (c₀ : ℂ) + (Ψ : T.TreeBoundary × ℝ → ℂ) p := by
    have hΦ_eq : Φ = (c₀ : ℂ) • T.helgasonEquiv le_rfl hTree hReg o e₀ + Ψ := by
      dsimp only [Φ, Ψ]
      rw [hu_split, map_add, map_smul]
    have hae0 := T.helgasonEquiv_apply_ae_of_finsupp le_rfl hTree hReg o (Finsupp.single o 1) e₀
      (fun x ↦ by
        simp only [e₀, lp.single_apply, Pi.single_apply, Finsupp.single_apply]
        by_cases hxo : x = o <;> simp [hxo, eq_comm])
    have hlp_add := Lp.coeFn_add ((c₀ : ℂ) • T.helgasonEquiv le_rfl hTree hReg o e₀) Ψ
    have hlp_smul := Lp.coeFn_smul (c₀ : ℂ) (T.helgasonEquiv le_rfl hTree hReg o e₀)
    rw [hμ_eq]
    filter_upwards [hlp_add, hlp_smul, hae0] with p h1 h2 h3
    rw [hΦ_eq, h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul, T.helgasonTransform_def]
    simp [Finsupp.single_apply]
  have hΦ_set_lb : (97 / 300 : ℝ) * c₀ ^ 2 ≤
      ∫ p in S, ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) := by
    have hpt_ae : ∀ᵐ p ∂(treePhaseMeasure T 2 o),
        c₀ ^ 2 ≤ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 +
          2 * ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 := by
      filter_upwards [hΦ_ae_split] with p hp
      have hc₀_eq : (c₀ : ℂ) = (Φ : T.TreeBoundary × ℝ → ℂ) p - (Ψ : T.TreeBoundary × ℝ → ℂ) p := by
        rw [hp]; ring
      have hn : c₀ = ‖(Φ : T.TreeBoundary × ℝ → ℂ) p - (Ψ : T.TreeBoundary × ℝ → ℂ) p‖ := by
        rw [← hc₀_eq, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le]
      have htri : c₀ ≤ ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ + ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ := by
        rw [hn]; exact norm_sub_le _ _
      have hsq : c₀ ^ 2 ≤ (‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ +
          ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖) ^ 2 :=
        pow_le_pow_left₀ hc₀_pos.le htri 2
      nlinarith [sq_nonneg (‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ - ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖)]
    have hmono : (∫ p in S, c₀ ^ 2 ∂(treePhaseMeasure T 2 o)) ≤
        ∫ p in S, (2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 +
          2 * ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) ∂(treePhaseMeasure T 2 o) :=
      setIntegral_mono_ae_restrict (integrableOn_const (by simp))
        ((hΦ_sq_int.const_mul 2).add (hΨ_sq_int.const_mul 2)).integrableOn
        (ae_restrict_of_ae hpt_ae)
    have hlhs : (∫ p in S, c₀ ^ 2 ∂(treePhaseMeasure T 2 o)) = (2 / 3 : ℝ) * c₀ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, hS_prob]
    have hrhs :
        (∫ p in S, (2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 +
          2 * ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) ∂(treePhaseMeasure T 2 o)) =
          2 * (∫ p in S, ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o)) +
            2 * (∫ p in S, ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o)) := by
      rw [integral_add (hΦ_sq_int.const_mul 2).integrableOn (hΨ_sq_int.const_mul 2).integrableOn,
        integral_const_mul, integral_const_mul]
    have hΨ_set : (∫ p in S, ‖(Ψ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o)) ≤
        c₀ ^ 2 / 100 := by
      refine (setIntegral_le_integral hΨ_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans ?_
      rw [hΨ_norm_sq]
      exact hr_norm_sq
    linarith
  have hbus_S (n : ℕ) (hn : 1 ≤ n) (p : T.TreeBoundary × ℝ) (hp : p ∈ S) :
      T.treeBusemann o p.1 (ray n) = -(n : ℤ) := by
    have hpE : p.1 ∉ T.treeCylinder o (ray 1) := hp.1
    have hconf0 : T.rayConfluence o p.1 (ray n) = 0 := by
      by_contra hne0
      have hge1 : 1 ≤ T.rayConfluence o p.1 (ray n) := Nat.one_le_iff_ne_zero.mpr hne0
      have hanc_p := (T.le_rayConfluence_iff_isAncestor hTree o p.1 (ray n) 1).mp hge1
      have hanc_w : hTree.IsAncestor o (ray 1) (ray n) :=
        (T.isDownray_rayFrom hTree o ω₀).isAncestor_of_le hn
      have heq1 : T.rayFrom o p.1 1 = ray 1 :=
        hTree.eq_of_isAncestor_of_dist_eq hanc_p hanc_w
          (by rw [T.dist_rayFrom hTree, T.dist_rayFrom hTree])
      exact hpE (by rw [mem_treeCylinder_iff, T.dist_rayFrom hTree]; exact heq1)
    rw [T.treeBusemann_def, hconf0, T.dist_rayFrom hTree]
    omega
  have hlower (n : ℕ) (hn : 1 ≤ n) :
      ((97 / 30000 : ℝ) * c₀ ^ 4) * ((((n : ℝ) + 1)⁻¹) ^ 2 * (2 : ℝ) ^ n) ≤
        ∫ p, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) := by
    have hσ_sq_int : Integrable (fun p ↦ ‖σ₁ (ray n) p‖ ^ 2) (treePhaseMeasure T 2 o) := by
      have hle (p : T.TreeBoundary × ℝ) :
          ‖σ₁ (ray n) p‖ ^ 2 ≤
            ((2 : ℝ) ^ n * ‖u (ray n)‖ ^ 2) * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 := by
        have h1 : ‖conjugateSymbolKernel T o 2 σ₁ (ray n) p‖ ^ 2 =
            (2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ) * ‖σ₁ (ray n) p‖ ^ 2 := by
          rw [norm_conjugateSymbolKernel T (by omega) o σ₁ (ray n) p, mul_pow, mul_comm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hb : -(n : ℝ) ≤ (T.treeBusemann o p.1 (ray n) : ℝ) := by
          have habs := abs_le.mp (T.abs_treeBusemann_le o p.1 (ray n))
          have hdist : T.dist o (ray n) = n := T.dist_rayFrom hTree o ω₀ n
          rw [hdist] at habs
          exact_mod_cast habs.1
        have hpow_le : (2 : ℝ) ^ (-(T.treeBusemann o p.1 (ray n) : ℝ)) ≤ (2 : ℝ) ^ n := by
          rw [← Real.rpow_natCast (2 : ℝ) n]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
        have hinv_eq : ‖σ₁ (ray n) p‖ ^ 2 =
            (2 : ℝ) ^ (-(T.treeBusemann o p.1 (ray n) : ℝ)) *
              (‖u (ray n)‖ ^ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) := by
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ) := by positivity
          calc ‖σ₁ (ray n) p‖ ^ 2
              = ((2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ))⁻¹ *
                  ((2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ) * ‖σ₁ (ray n) p‖ ^ 2) := by
                  field_simp [hpos2.ne']
            _ = (2 : ℝ) ^ (-(T.treeBusemann o p.1 (ray n) : ℝ)) *
                  (‖u (ray n)‖ ^ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) := by
                  rw [← Real.rpow_neg (by norm_num), ← h1, hconj_eq (ray n) p, norm_mul,
                    starRingEnd_apply, norm_star, mul_pow]
        rw [hinv_eq]
        calc (2 : ℝ) ^ (-(T.treeBusemann o p.1 (ray n) : ℝ)) *
              (‖u (ray n)‖ ^ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2)
            ≤ (2 : ℝ) ^ n * (‖u (ray n)‖ ^ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = ((2 : ℝ) ^ n * ‖u (ray n)‖ ^ 2) * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 := by ring
      refine Integrable.mono' (hΦ_sq_int.const_mul ((2 : ℝ) ^ n * ‖u (ray n)‖ ^ 2))
        (((hσ₁_meas (ray n)).norm.pow_const 2).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle p
    have hset_le : (∫ p in S, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o)) ≤
        ∫ p, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) :=
      setIntegral_le_integral hσ_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hset_eq : (∫ p in S, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o)) =
        ((2 : ℝ) ^ n * (c₀ ^ 2 * ((10 * ((n : ℝ) + 1))⁻¹) ^ 2)) *
          ∫ p in S, ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) := by
      have hu_n : ‖u (ray n)‖ ^ 2 = c₀ ^ 2 * ((10 * ((n : ℝ) + 1))⁻¹) ^ 2 := by
        have hn0 : n ≠ 0 := by omega
        change ‖(c₀ : ℂ) * wfn (ray n)‖ ^ 2 = _
        rw [hwfn_ray n, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hc₀_pos.le, Real.norm_of_nonneg (hcoeff_nonneg n), mul_pow]
        simp only [coeff, hn0, ↓reduceIte]
      have hcongr_S : Set.EqOn (fun p ↦ ‖σ₁ (ray n) p‖ ^ 2)
          (fun p ↦ ((2 : ℝ) ^ n * (c₀ ^ 2 * ((10 * ((n : ℝ) + 1))⁻¹) ^ 2)) *
            ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) S := by
        intro p hp
        dsimp only
        have h1 : ‖conjugateSymbolKernel T o 2 σ₁ (ray n) p‖ ^ 2 =
            (2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ) * ‖σ₁ (ray n) p‖ ^ 2 := by
          rw [norm_conjugateSymbolKernel T (by omega) o σ₁ (ray n) p, mul_pow, mul_comm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ) := by positivity
        have hinv_eq : ‖σ₁ (ray n) p‖ ^ 2 =
            (2 : ℝ) ^ (-(T.treeBusemann o p.1 (ray n) : ℝ)) *
              (‖u (ray n)‖ ^ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) := by
          calc ‖σ₁ (ray n) p‖ ^ 2
              = ((2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ))⁻¹ *
                  ((2 : ℝ) ^ (T.treeBusemann o p.1 (ray n) : ℝ) * ‖σ₁ (ray n) p‖ ^ 2) := by
                  field_simp [hpos2.ne']
            _ = (2 : ℝ) ^ (-(T.treeBusemann o p.1 (ray n) : ℝ)) *
                  (‖u (ray n)‖ ^ 2 * ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2) := by
                  rw [← Real.rpow_neg (by norm_num), ← h1, hconj_eq (ray n) p, norm_mul,
                    starRingEnd_apply, norm_star, mul_pow]
        rw [hinv_eq, hbus_S n hn p hp, hu_n]
        simp [Real.rpow_natCast]
        ring
      rw [setIntegral_congr_fun hS_meas hcongr_S, integral_const_mul]
    calc ((97 / 30000 : ℝ) * c₀ ^ 4) * ((((n : ℝ) + 1)⁻¹) ^ 2 * (2 : ℝ) ^ n)
        = ((2 : ℝ) ^ n * (c₀ ^ 2 * ((10 * ((n : ℝ) + 1))⁻¹) ^ 2)) * ((97 / 300 : ℝ) * c₀ ^ 2) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ ((2 : ℝ) ^ n * (c₀ ^ 2 * ((10 * ((n : ℝ) + 1))⁻¹) ^ 2)) *
            ∫ p in S, ‖(Φ : T.TreeBoundary × ℝ → ℂ) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) :=
          mul_le_mul_of_nonneg_left hΦ_set_lb (by positivity)
      _ = ∫ p in S, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) := hset_eq.symm
      _ ≤ ∫ p, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) := hset_le
  intro hsum
  have hsum_nat := hsum.comp_injective hray_inj
  have htend := hsum_nat.tendsto_atTop_zero
  have hpow_le_two (m : ℕ) (hm : 6 ≤ m) : ((m : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
      calc (((k + 1 : ℕ) : ℝ) + 1) ^ 2
          = ((k : ℝ) + 2) ^ 2 := by push_cast; ring
        _ ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
        _ ≤ 2 * (2 : ℝ) ^ k := by linarith
        _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
  have hge_one : ∀ n : ℕ, 16 ≤ n →
      (97 / 30000 : ℝ) * c₀ ^ 4 ≤ ∫ p, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) := by
    intro n hn
    have hpow : ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ n := hpow_le_two n (by omega)
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ (((n : ℝ) + 1)⁻¹) ^ 2 * (2 : ℝ) ^ n := by
      rw [inv_pow, inv_mul_eq_div, one_le_div hpos]
      exact hpow
    calc (97 / 30000 : ℝ) * c₀ ^ 4
        = ((97 / 30000 : ℝ) * c₀ ^ 4) * 1 := (mul_one _).symm
      _ ≤ ((97 / 30000 : ℝ) * c₀ ^ 4) * ((((n : ℝ) + 1)⁻¹) ^ 2 * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ∫ p, ‖σ₁ (ray n) p‖ ^ 2 ∂(treePhaseMeasure T 2 o) :=
          hlower n (by omega)
  have hle0 : (97 / 30000 : ℝ) * c₀ ^ 4 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend ((eventually_ge_atTop 16).mono hge_one)
  have hpos_const : (0 : ℝ) < (97 / 30000 : ℝ) * c₀ ^ 4 := by positivity
  linarith

/-! ### Erratum 3: Exponent Typo $L^{p_1}$ for $L^{p_1'}$ in Theorem 5.1 (`main.tex:523`) -/

/-- Counterexample to the $L^{p_1}$ exponent typo in Theorem 5.1 (`\label{11}`, `main.tex:523`):
for $X_1 = \mathbb{R}$ with Lebesgue measure, $X_2 = \mathrm{Fin}\ 1$ with counting measure, and
$p_1 = p_2 = 1$, the rank-1 integration functional $T(f)(0) = \int_{\mathbb{R}} f(y)\, dy$ is a
nuclear operator $L^1(\mathbb{R}) \toL[\mathbb{C}] L^1(\mathrm{Fin}\ 1)$ whose kernel
$K(0, y) = 1$ cannot be represented by any $L^1(\mathbb{R})$ function $g \in L^1(\mathbb{R})$,
nor by any nuclear series $\sum_{n=0}^\infty h_n(0) g_n(y)$ with $g_n \in L^1(\mathbb{R}) \cap
L^\infty(\mathbb{R})$ and $\sum_{n=0}^\infty \|g_n\|_{L^\infty} \|h_n\|_{L^1} < \infty$. -/
theorem erratum3_thm51_lp1_instead_of_dual_fails :
    have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    ∃ (T : MeasureTheory.Lp ℂ 1 (volume : Measure ℝ) →L[ℂ]
        MeasureTheory.Lp ℂ 1 (Measure.count : Measure (Fin 1))),
      T ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        (¬ ∃ (g : MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)),
          ∀ᵐ y ∂(volume : Measure ℝ), (g y : ℂ) = 1) ∧
        ¬ ∃ (g : ℕ → MeasureTheory.Lp ℂ 1 (volume : Measure ℝ))
            (g_inf : ℕ → MeasureTheory.Lp ℂ ∞ (volume : Measure ℝ))
            (h : ℕ → MeasureTheory.Lp ℂ 1 (Measure.count : Measure (Fin 1))),
          (∀ n, (g n : ℝ → ℂ) =ᵐ[volume] (g_inf n : ℝ → ℂ)) ∧
          Summable (fun n ↦ ‖g_inf n‖ * ‖h n‖) ∧
          (∀ᵐ y ∂(volume : Measure ℝ), (∑' n, (h n : Fin 1 → ℂ) 0 * (g n : ℝ → ℂ) y) = 1) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let φ : StrongDual ℂ (MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) :=
    MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ (volume : Measure ℝ)
      ((memLp_top_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ)))
  let e : MeasureTheory.Lp ℂ 1 (Measure.count : Measure (Fin 1)) :=
    (memLp_const (1 : ℂ)).toLp (fun _ : Fin 1 ↦ (1 : ℂ))
  let T := φ.smulRight e
  refine ⟨T, TauCeti.smulRight_mem_nuclearOperators φ e, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hmem : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 1 (volume : Measure ℝ) :=
      (Lp.memLp g).ae_eq hg
    rw [memLp_const_iff one_ne_zero ENNReal.one_ne_top, Real.volume_univ] at hmem
    rcases hmem with h1 | htop
    · exact one_ne_zero h1
    · exact lt_irrefl ∞ htop
  · rintro ⟨g, g_inf, h, hgg, hsum, hK1⟩
    have htail_ex : ∃ N : ℕ, ∑' k : ℕ, ‖g_inf (k + N)‖ * ‖h (k + N)‖ < 1 / 2 := by
      have htend := hsum.hasSum.tendsto_sum_nat
      obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds
        (by linarith : (∑' n : ℕ, ‖g_inf n‖ * ‖h n‖) - 1 / 2 <
          ∑' n : ℕ, ‖g_inf n‖ * ‖h n‖))).exists
      refine ⟨N, ?_⟩
      have hsplit := hsum.sum_add_tsum_nat_add N
      linarith
    obtain ⟨N, htail_lt⟩ := htail_ex
    have hg_inf_bd (n : ℕ) : ∀ᵐ y ∂(volume : Measure ℝ),
        ‖(g_inf n : ℝ → ℂ) y‖ ≤ ‖g_inf n‖ := by
      have hae := ae_le_eLpNormEssSup (f := (g_inf n : ℝ → ℂ)) (μ := (volume : Measure ℝ))
      filter_upwards [hae] with y hy
      have hy' : ‖(g_inf n : ℝ → ℂ) y‖ₑ ≤ ‖g_inf n‖ₑ := by
        simpa only [MeasureTheory.Lp.eNorm_def,
          eLpNorm_exponent_top (Lp.aestronglyMeasurable (g_inf n))] using hy
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
        (by simpa only [← ofReal_norm] using hy')
    have hh_bd (n : ℕ) : ‖(h n : Fin 1 → ℂ) 0‖ ≤ ‖h n‖ := by
      have heq : ‖h n‖ₑ = ∑' x : Fin 1, ‖(h n : Fin 1 → ℂ) x‖ₑ := by
        rw [MeasureTheory.Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm
          (Lp.aestronglyMeasurable (h n)), lintegral_count]
      have h0_le : ‖(h n : Fin 1 → ℂ) 0‖ₑ ≤ ‖h n‖ₑ := by
        rw [heq, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
        exact le_of_eq
          (congrArg (fun x : Fin 1 ↦ ‖(h n : Fin 1 → ℂ) x‖ₑ) (Fin.eq_zero default).symm)
      simpa only [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using h0_le
    have hs_ae_all (M : ℕ) : ∀ᵐ y ∂(volume : Measure ℝ),
        ((∑ n ∈ Finset.range M, (h n : Fin 1 → ℂ) 0 • g n :
            MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) y =
          ∑ n ∈ Finset.range M, (h n : Fin 1 → ℂ) 0 * (g n : ℝ → ℂ) y := by
      induction M with
      | zero => simp
      | @succ k ih =>
        have hadd := Lp.coeFn_add (∑ n ∈ Finset.range k, (h n : Fin 1 → ℂ) 0 • g n)
          ((h k : Fin 1 → ℂ) 0 • g k)
        have hsm := Lp.coeFn_smul ((h k : Fin 1 → ℂ) 0) (g k)
        filter_upwards [hadd, hsm, ih] with y h1 h2 h3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, h1, Pi.add_apply, h2, Pi.smul_apply,
          smul_eq_mul, h3]
    let s : MeasureTheory.Lp ℂ 1 (volume : Measure ℝ) :=
      ∑ n ∈ Finset.range N, (h n : Fin 1 → ℂ) 0 • g n
    have hs_ae : ∀ᵐ y ∂(volume : Measure ℝ),
        (s : ℝ → ℂ) y = ∑ n ∈ Finset.range N, (h n : Fin 1 → ℂ) 0 * (g n : ℝ → ℂ) y :=
      hs_ae_all N
    have hlow_ae : ∀ᵐ y ∂(volume : Measure ℝ), (1 / 2 : ℝ) ≤ ‖(s : ℝ → ℂ) y‖ := by
      filter_upwards [ae_all_iff.2 hgg, ae_all_iff.2 hg_inf_bd, hK1, hs_ae]
        with y hy_eq hy_inf hy_K1 hy_s
      have hy_term (n : ℕ) :
          ‖(h n : Fin 1 → ℂ) 0 * (g n : ℝ → ℂ) y‖ ≤ ‖g_inf n‖ * ‖h n‖ := by
        rw [norm_mul, hy_eq n, mul_comm]
        exact mul_le_mul (hy_inf n) (hh_bd n) (norm_nonneg _) (norm_nonneg _)
      have hy_summ : Summable fun n : ℕ ↦ (h n : Fin 1 → ℂ) 0 * (g n : ℝ → ℂ) y :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hy_term hsum)
      have hsplit := hy_summ.sum_add_tsum_nat_add N
      rw [hy_K1, ← hy_s] at hsplit
      have htail_y :
          ‖∑' k : ℕ, (h (k + N) : Fin 1 → ℂ) 0 * (g (k + N) : ℝ → ℂ) y‖ ≤
            ∑' k : ℕ, ‖g_inf (k + N)‖ * ‖h (k + N)‖ := by
        have hsumm_tail :
            Summable fun k : ℕ ↦ ‖(h (k + N) : Fin 1 → ℂ) 0 * (g (k + N) : ℝ → ℂ) y‖ :=
          (summable_nat_add_iff N).2 hy_summ.norm
        have hsum_tail_bd : Summable fun k : ℕ ↦ ‖g_inf (k + N)‖ * ‖h (k + N)‖ :=
          (summable_nat_add_iff N).2 hsum
        refine (norm_tsum_le_tsum_norm hsumm_tail).trans ?_
        exact hsumm_tail.tsum_le_tsum (fun k ↦ hy_term (k + N)) hsum_tail_bd
      have h1_le : (1 : ℝ) ≤ ‖(s : ℝ → ℂ) y‖ +
          ‖∑' k : ℕ, (h (k + N) : Fin 1 → ℂ) 0 * (g (k + N) : ℝ → ℂ) y‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
          _ = ‖(s : ℝ → ℂ) y + ∑' k : ℕ, (h (k + N) : Fin 1 → ℂ) 0 * (g (k + N) : ℝ → ℂ) y‖ := by
              rw [hsplit]
          _ ≤ ‖(s : ℝ → ℂ) y‖ + ‖∑' k : ℕ, (h (k + N) : Fin 1 → ℂ) 0 * (g (k + N) : ℝ → ℂ) y‖ :=
              norm_add_le _ _
      linarith
    have hmem_const : MemLp (fun _ : ℝ ↦ (1 / 2 : ℝ)) 1 (volume : Measure ℝ) :=
      (Lp.memLp s).mono aestronglyMeasurable_const
        (hlow_ae.mono fun y hy ↦ by
          simpa [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hy)
    rw [memLp_const_iff one_ne_zero ENNReal.one_ne_top, Real.volume_univ] at hmem_const
    rcases hmem_const with hhalf | htop
    · norm_num at hhalf
    · exact lt_irrefl ∞ htop

end Papers.arxiv_2111_11685

end
