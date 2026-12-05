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

public import Papers.arxiv_2111_11685.AdjointsProducts

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Counterexamples for Section 5 Symbol, Adjoint, and Product Errata in `arXiv:2111.11685v1`

Constructs explicit, genuine-carrier counterexamples on `regularTreeGraph 3` ($q = 2$)
establishing Errata 4–7 and the $p > 2$ case of Erratum 8 documented in
`README.md#formalization-notes` (for $1 \le p < 2$ in Erratum 8, see
`Papers/arxiv_2111_11685/ErrataProducts.lean`):

4. **Failure of Helgason-transform nuclear symbol expansion for $1 \le p_1 < 2$
   (`main.tex:564-635`, Theorem 5.2 `\label{133}`)**:
   `erratum4_thm52_p1_lt_two_no_symbol`.
5. **Failure of adjoint symbol expansion for $p_2 > 2$ (`main.tex:720-729`, Theorem 5.5
   `\label{adjoint}`)**: `erratum5_thm55_p2_gt_two_no_adjoint_symbol`.
6. **Tautological RHS in normality criterion (`main.tex:891-894`, Corollary 5.11)**:
   `erratum6_cor511_duplicate_rhs_satisfied_by_nonnormal`.
7. **Divergence of unguarded pointwise adjoint vertex series (`main.tex:790-795`, Theorem 5.7)**:
   `erratum7_thm57_pointwise_series_diverges`.
8. **Failure of product symbol formula for $p > 2$ (`main.tex:836-890`, Theorem 5.9,
   Corollary 5.10)**: `erratum8_thm59_cor510_p_gt_two_no_adjoint_product_symbol`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2111_11685

/-! ### Shared Radial Kernel Obstruction and Inverse-Kernel Integrability -/

private theorem integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun p ↦ ∑ i ∈ s, g i p) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hc : (fun p ↦ ∑ i ∈ insert a t, g i p) = fun p ↦ g a p + ∑ i ∈ t, g i p :=
      funext fun p ↦ Finset.sum_insert ha
    rw [hc]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ p, ∑ i ∈ s, g i p ∂μ = ∑ i ∈ s, ∫ p, g i p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a t))
      (integrable_finset_sum_local t g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem radial_kernel_le_sphericalFun
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 ≤ w n)
    (σ₀ : (regularTreeGraph 3).TreeBoundary × ℝ → ℂ)
    (hσ₀ : Integrable σ₀ (treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3)))
    (hK : ∀ y : RegularTreeVertex 3,
      ∫ p, (regularTreeGraph 3).helgasonKernel 2 (regularTreeRoot 3) (regularTreeRoot 3) p *
        helgasonConjKernel (regularTreeGraph 3) 2 (regularTreeRoot 3) y p * σ₀ p
        ∂(treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3)) =
        ((w ((regularTreeGraph 3).dist (regularTreeRoot 3) y) : ℝ) : ℂ))
    (n : ℕ) :
    w n ≤ ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 2)) *
      ∫ p, ‖σ₀ p‖ ∂(treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3)) := by
  classical
  let T := regularTreeGraph 3
  let o := regularTreeRoot 3
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl hTree hReg o
  let M : ℝ := ∫ p, ‖σ₀ p‖ ∂(treePhaseMeasure T 2 o)
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hsum_eq :
      ((hTree.levelFinset o n).card : ℂ) * ((w n : ℝ) : ℂ) =
        ∫ p, (∑ y ∈ hTree.levelFinset o n, helgasonConjKernel T 2 o y p) * σ₀ p
          ∂(treePhaseMeasure T 2 o) := by
    have h1 : ((hTree.levelFinset o n).card : ℂ) * ((w n : ℝ) : ℂ) =
        ∑ y ∈ hTree.levelFinset o n, ((w (T.dist o y) : ℝ) : ℂ) := by
      rw [Finset.sum_congr rfl fun y hy ↦ by rw [hTree.mem_levelFinset_iff.mp hy],
        Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : ∑ y ∈ hTree.levelFinset o n, ((w (T.dist o y) : ℝ) : ℂ) =
        ∑ y ∈ hTree.levelFinset o n,
          ∫ p, T.helgasonKernel 2 o o p * helgasonConjKernel T 2 o y p * σ₀ p
            ∂(treePhaseMeasure T 2 o) :=
      Finset.sum_congr rfl fun y _ ↦ (hK y).symm
    rw [h2]
    have hint (y : RegularTreeVertex 3) : Integrable (fun p ↦
        T.helgasonKernel 2 o o p * helgasonConjKernel T 2 o y p * σ₀ p)
        (treePhaseMeasure T 2 o) := by
      have ho1 : ∀ p, T.helgasonKernel 2 o o p = 1 := fun p ↦ by simp [T.helgasonKernel_def]
      simp_rw [ho1, one_mul]
      exact hσ₀.bdd_mul (measurable_helgasonConjKernel hTree (by omega) o y).aestronglyMeasurable
        (ae_of_all _ fun p ↦ norm_helgasonConjKernel_le T (by omega) o y p)
    rw [← integral_finset_sum_local (hTree.levelFinset o n) _ fun y _ ↦ hint y]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have ho1 : T.helgasonKernel 2 o o p = 1 := by simp [T.helgasonKernel_def]
    simp_rw [ho1, one_mul, Finset.sum_mul]
  have hrad (p : T.TreeBoundary × ℝ) :
      ∑ y ∈ hTree.levelFinset o n, helgasonConjKernel T 2 o y p =
        ((hTree.levelFinset o n).card : ℂ) * (sphericalFun 2 p.2 n : ℂ) := by
    let ind : RegularTreeVertex 3 → ℂ := fun y ↦ if T.dist o y = n then 1 else 0
    have hrad_sum : Summable ind := by
      refine summable_of_ne_finset_zero (s := hTree.levelFinset o n) fun y hy ↦ ?_
      rw [hTree.mem_levelFinset_iff] at hy
      simp [ind, hy]
    have hhel := T.helgasonTransform_eq_sphericalTransform_of_radial
      (by omega : 2 ≤ 2) hTree hReg o (fun x y hxy ↦ by simp [ind, hxy]) hrad_sum p.2 p.1
    have hlhs : T.helgasonTransform 2 o ind (p.2 : ℂ) p.1 =
        ∑ y ∈ hTree.levelFinset o n, helgasonConjKernel T 2 o y p := by
      rw [T.helgasonTransform_def, tsum_eq_sum (s := hTree.levelFinset o n)]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [hTree.mem_levelFinset_iff] at hy
        simp [ind, hy, helgasonConjKernel_def]
      · intro y hy
        rw [hTree.mem_levelFinset_iff] at hy
        simp [ind, hy]
    have hrhs : T.sphericalTransform 2 o ind p.2 =
        ((hTree.levelFinset o n).card : ℂ) * (sphericalFun 2 p.2 n : ℂ) := by
      rw [T.sphericalTransform_def, tsum_eq_sum (s := hTree.levelFinset o n)]
      · have hterm : ∀ y ∈ hTree.levelFinset o n,
            ind y * (sphericalFun 2 p.2 (T.dist o y) : ℂ) = (sphericalFun 2 p.2 n : ℂ) := by
          intro y hy
          rw [hTree.mem_levelFinset_iff] at hy
          simp [ind, hy]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      · intro y hy
        rw [hTree.mem_levelFinset_iff] at hy
        simp [ind, hy]
    rw [← hlhs, hhel, hrhs]
  have hnorm : ((hTree.levelFinset o n).card : ℝ) * w n =
      ‖∫ p, (∑ y ∈ hTree.levelFinset o n, helgasonConjKernel T 2 o y p) * σ₀ p
          ∂(treePhaseMeasure T 2 o)‖ := by
    have hn : ‖((hTree.levelFinset o n).card : ℂ) * ((w n : ℝ) : ℂ)‖ =
        ((hTree.levelFinset o n).card : ℝ) * w n := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n)]
    rw [← hn, hsum_eq]
  have hsph_bound :
      ((hTree.levelFinset o n).card : ℝ) * w n ≤
        ((hTree.levelFinset o n).card : ℝ) * sphericalFun 2 0 n * M := by
    calc ((hTree.levelFinset o n).card : ℝ) * w n
        = ‖∫ p, (∑ y ∈ hTree.levelFinset o n, helgasonConjKernel T 2 o y p) * σ₀ p
            ∂(treePhaseMeasure T 2 o)‖ := hnorm
      _ ≤ ∫ p, ‖(∑ y ∈ hTree.levelFinset o n, helgasonConjKernel T 2 o y p) * σ₀ p‖
            ∂(treePhaseMeasure T 2 o) := norm_integral_le_integral_norm _
      _ ≤ ∫ p, (((hTree.levelFinset o n).card : ℝ) * sphericalFun 2 0 n) * ‖σ₀ p‖
            ∂(treePhaseMeasure T 2 o) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hσ₀.norm.const_mul _) (Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [hrad p, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_sphericalFun_le (by omega) p.2 n) (Nat.cast_nonneg _))
            (norm_nonneg _)
      _ = ((hTree.levelFinset o n).card : ℝ) * sphericalFun 2 0 n * M := by rw [integral_const_mul]
  have hpos_card : (0 : ℝ) < (hTree.levelFinset o n).card := by
    obtain ⟨ω₀⟩ := T.nonempty_treeBoundary (by omega : 1 ≤ 2) hTree hReg o
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨T.rayFrom o ω₀ n, by
      rw [hTree.mem_levelFinset_iff]; exact T.dist_rayFrom hTree o ω₀ n⟩)
  have hle_sph : w n ≤ sphericalFun 2 0 n * M :=
    le_of_mul_le_mul_left (by nlinarith) hpos_card
  exact hle_sph.trans
    (mul_le_mul_of_nonneg_right (sphericalFun_zero_comparison le_rfl n).1 hM_nonneg)

private theorem tendsto_one_add_mul_two_pow_neg_div (k : ℝ) (hk : 0 < k) (M : ℝ) :
    Tendsto (fun n : ℕ ↦ ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / k)) * M) atTop (𝓝 0) := by
  let base : ℝ := (2 : ℝ) ^ (1 / k)
  have hbase : 1 < base := Real.one_lt_rpow one_lt_two (by positivity)
  have hpoly := tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
  have heq : (fun n : ℕ ↦ ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / k))) =
      fun n : ℕ ↦ ((n : ℝ) ^ 1 / base ^ n) + (1 / base ^ n) := by
    funext n
    have h2 : (2 : ℝ) ^ (-(n : ℝ) / k) = (base ^ n)⁻¹ := by
      simp only [base, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_neg zero_le_two]
      congr 1; ring
    rw [h2, pow_one]; ring
  have hdecay : Tendsto (fun n : ℕ ↦ ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / k))) atTop (𝓝 0) := by
    rw [heq, ← add_zero (0 : ℝ)]
    exact hpoly.add (by simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hbase))
  simpa using hdecay.mul_const M

private theorem integrable_const_mul_inv_helgasonKernel {V : Type*} (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree) (o x : V)
    [IsFiniteMeasure (treePhaseMeasure T q o)] (c : ℂ) :
    Integrable (fun p : T.TreeBoundary × ℝ ↦ c * (T.helgasonKernel q o x p)⁻¹)
      (treePhaseMeasure T q o) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine (integrable_const (‖c‖ * (q : ℝ) ^ ((T.dist o x : ℝ) / 2))).mono'
    ((measurable_const.mul (T.measurable_helgasonKernel hTree q o x).inv).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'),
    Complex.norm_exp]
  have hre : (Complex.log (q : ℂ) *
      ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))).re =
      Real.log q * ((T.treeBusemann o p.1 x : ℝ) / 2) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le, Complex.re_ofReal_mul]
    congr 1; simp [Complex.mul_re]; ring
  rw [hre, ← Real.rpow_def_of_pos hq0, ← Real.rpow_neg hq0.le]
  refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
  have hb : -(T.dist o x : ℝ) ≤ (T.treeBusemann o p.1 x : ℝ) := by
    exact_mod_cast (abs_le.mp (T.abs_treeBusemann_le o p.1 x)).1
  linarith

/-! ### Erratum 4: Failure of Symbol Representation for $p_1 < 2$ (`main.tex:564-635`) -/

private theorem no_integrable_symbol_with_constant_kernel
    (σ₀ : (regularTreeGraph 3).TreeBoundary × ℝ → ℂ)
    (hσ₀ : Integrable σ₀ (treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3))) :
    ¬ ∀ y : RegularTreeVertex 3,
      ∫ p, (regularTreeGraph 3).helgasonKernel 2 (regularTreeRoot 3) (regularTreeRoot 3) p *
        helgasonConjKernel (regularTreeGraph 3) 2 (regularTreeRoot 3) y p * σ₀ p
        ∂(treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3)) = 1 := by
  intro hK
  let M : ℝ := ∫ p, ‖σ₀ p‖ ∂(treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3))
  have hle_one (n : ℕ) : (1 : ℝ) ≤ ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * M :=
    radial_kernel_le_sphericalFun (fun _ ↦ 1) (fun _ ↦ zero_le_one) σ₀ hσ₀
      (fun y ↦ by simpa using hK y) n
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_one_add_mul_two_pow_neg_div 2 zero_lt_two M) (Eventually.of_forall hle_one)
  linarith

/-- Counterexample to Theorem 5.2 (`\label{133}`, `main.tex:564-572`) when $1 \le p_1 < 2$:
on the cubic homogeneous tree ($q = 2$), for $p_1 = p_2 = 1$, the rank-1 operator
$A : \ell^1(V) \toL[\mathbb{C}] \ell^1(V)$ defined by $(Af)(x) = \delta_{x, o} \sum_{y \in V} f(y)$
is nuclear, yet no integrable symbol $\sigma$ represents $A$ (or even satisfies
$K_\sigma(o, y) = 1$ for all $y \in V$). -/
theorem erratum4_thm52_p1_lt_two_no_symbol :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    ∃ (A : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1),
      A ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        (¬ ∃ (σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ),
          Integrable (σ o) (treePhaseMeasure T 2 o) ∧
            ∀ y : RegularTreeVertex 3, pseudoDiffKernel T o 2 σ o y = 1) ∧
        ¬ ∃ (σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ),
          (∀ x : RegularTreeVertex 3, Integrable (σ x) (treePhaseMeasure T 2 o)) ∧
            RepresentsPseudoDiffOp T o 2 σ A := by
  intro T o
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let φ : StrongDual ℂ (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1) :=
    (lp.dualEquiv ℂ (RegularTreeVertex 3) ∞ 1 ENNReal.one_ne_top) ⟨1, one_memℓp_infty⟩
  let A := φ.smulRight (lp.single (E := fun _ : RegularTreeVertex 3 ↦ ℂ) 1 o (1 : ℂ))
  refine ⟨A, TauCeti.smulRight_mem_nuclearOperators φ _, ?_, ?_⟩
  · rintro ⟨σ, hσ, hK⟩
    exact no_integrable_symbol_with_constant_kernel (σ o) hσ hK
  · rintro ⟨σ, hσ, hrep⟩
    refine no_integrable_symbol_with_constant_kernel (σ o) (hσ o) fun y ↦ ?_
    rw [← pseudoDiffKernel_def, ← hrep.apply_single y o]
    simp only [A, φ, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.dualEquiv_apply, lp.single_apply]
    rw [tsum_eq_single y (fun z hz ↦ by simp [hz])]
    simp
    rfl

/-! ### Shared Exponential-Decay Kernel Helper ($2^{-d(o, x)/3}$) -/

private noncomputable def expDecayThird (x : RegularTreeVertex 3) : ℂ :=
  ((2 : ℝ) ^ (-((regularTreeGraph 3).dist (regularTreeRoot 3) x : ℝ) / 3) : ℝ)

private theorem no_integrable_symbol_with_exp_decay_kernel
    (η₀ : (regularTreeGraph 3).TreeBoundary × ℝ → ℂ)
    (hη₀ : Integrable η₀ (treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3))) :
    ¬ ∀ b : RegularTreeVertex 3,
      ∫ p, (regularTreeGraph 3).helgasonKernel 2 (regularTreeRoot 3) (regularTreeRoot 3) p *
        helgasonConjKernel (regularTreeGraph 3) 2 (regularTreeRoot 3) b p * η₀ p
        ∂(treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3)) = expDecayThird b := by
  intro hK
  let M : ℝ := ∫ p, ‖η₀ p‖ ∂(treePhaseMeasure (regularTreeGraph 3) 2 (regularTreeRoot 3))
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hle_one (n : ℕ) : (1 : ℝ) ≤ ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 6)) * M := by
    have hrad := radial_kernel_le_sphericalFun (fun k ↦ (2 : ℝ) ^ (-(k : ℝ) / 3))
      (fun _ ↦ by positivity) η₀ hη₀ (fun b ↦ by simpa [expDecayThird] using hK b) n
    have hmul := mul_le_mul_of_nonneg_left hrad
      (Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) / 3)).le
    have hl : (2 : ℝ) ^ ((n : ℝ) / 3) * (2 : ℝ) ^ (-(n : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; ring_nf; exact Real.rpow_zero 2
    have hr : (2 : ℝ) ^ ((n : ℝ) / 3) * (((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * M) =
        ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 6)) * M := by
      have hpow :
          (2 : ℝ) ^ ((n : ℝ) / 3) * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ (-(n : ℝ) / 6) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      calc (2 : ℝ) ^ ((n : ℝ) / 3) * (((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * M)
          = ((1 + (n : ℝ)) * ((2 : ℝ) ^ ((n : ℝ) / 3) * (2 : ℝ) ^ (-(n : ℝ) / 2))) * M := by ring
        _ = ((1 + (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 6)) * M := by rw [hpow]
    linarith
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_one_add_mul_two_pow_neg_div 6 (by norm_num) M) (Eventually.of_forall hle_one)
  linarith

private theorem memℓp4_expDecayThird : Memℓp expDecayThird 4 := by
  classical
  let T := regularTreeGraph 3
  let o := regularTreeRoot 3
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  let r : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (4 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
  refine summable_of_sum_le (c := ∑' n : ℕ, 3 * r ^ n) (fun _ ↦ by positivity) fun S ↦ ?_
  let N : ℕ := S.sup (T.dist o) + 1
  have hS_sub : S ⊆ (Finset.range N).biUnion (hTree.levelFinset o) := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨T.dist o x,
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup hx) (Nat.lt_succ_self _)),
      hTree.mem_levelFinset_iff.mpr rfl⟩
  have hdisj' : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (hTree.levelFinset o) := by
    intro m _ n _ hmn
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxm hxn
    rw [hTree.mem_levelFinset_iff] at hxm hxn
    exact hmn (hxm.symm.trans hxn)
  calc ∑ x ∈ S, ‖expDecayThird x‖ ^ (4 : ℝ)
      ≤ ∑ x ∈ (Finset.range N).biUnion (hTree.levelFinset o), ‖expDecayThird x‖ ^ (4 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
    _ = ∑ n ∈ Finset.range N, ∑ x ∈ hTree.levelFinset o n, ‖expDecayThird x‖ ^ (4 : ℝ) :=
        Finset.sum_biUnion hdisj'
    _ ≤ ∑ n ∈ Finset.range N, (3 : ℝ) * r ^ n := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hterm : ∀ x ∈ hTree.levelFinset o n,
            ‖expDecayThird x‖ ^ (4 : ℝ) = ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ n := by
          intro x hx
          rw [hTree.mem_levelFinset_iff] at hx
          dsimp only [expDecayThird]
          rw [show (regularTreeGraph 3).dist (regularTreeRoot 3) x = T.dist o x from rfl, hx,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((hTree.levelFinset o n).card : ℝ) ≤ 3 * (2 : ℝ) ^ n := by
          rw [T.card_treeSphere hTree hReg o n]
          cases n with
          | zero => norm_num
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_mul,
              Nat.cast_ofNat, Nat.cast_pow]
            have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
              rw [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
            norm_num; nlinarith [hpow]
        calc ((hTree.levelFinset o n).card : ℝ) * ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ n
            ≤ (3 * (2 : ℝ) ^ n) * ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ n :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 3 * r ^ n := by
              rw [mul_assoc, ← mul_pow]; congr 1
              nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_add zero_lt_two]
              simp only [r]; congr 1; norm_num
    _ ≤ ∑' n : ℕ, 3 * r ^ n :=
        ((summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left 3).sum_le_tsum
          (Finset.range N) fun _ _ ↦ by positivity

private theorem not_memℓp2_expDecayThird : ¬ Memℓp expDecayThird 2 := by
  classical
  let T := regularTreeGraph 3
  let o := regularTreeRoot 3
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  intro hmem2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat] at hmem2
  let M : ℝ := ∑' x : RegularTreeVertex 3, ‖expDecayThird x‖ ^ (2 : ℝ)
  obtain ⟨k, hk_gt⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have hsum_le : ∑ x ∈ hTree.levelFinset o (3 * k + 1), ‖expDecayThird x‖ ^ (2 : ℝ) ≤ M :=
    hmem2.sum_le_tsum (hTree.levelFinset o (3 * k + 1)) fun _ _ ↦ by positivity
  have hterm : ∀ x ∈ hTree.levelFinset o (3 * k + 1),
      ‖expDecayThird x‖ ^ (2 : ℝ) = (2 : ℝ) ^ (-2 * ((3 * k + 1 : ℕ) : ℝ) / 3) := by
    intro x hx
    rw [hTree.mem_levelFinset_iff] at hx
    dsimp only [expDecayThird]
    rw [show (regularTreeGraph 3).dist (regularTreeRoot 3) x = T.dist o x from rfl, hx,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hcard : ((hTree.levelFinset o (3 * k + 1)).card : ℝ) = 3 * (2 : ℝ) ^ (3 * k) := by
    rw [T.card_treeSphere hTree hReg o (3 * k + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    norm_num
  have hval : ∑ x ∈ hTree.levelFinset o (3 * k + 1), ‖expDecayThird x‖ ^ (2 : ℝ) =
      (3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (2 : ℝ) ^ k := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
    have hpow : (2 : ℝ) ^ (3 * k) * (2 : ℝ) ^ (-2 * ((3 * k + 1 : ℕ) : ℝ) / 3) =
        (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) (3 * k), ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring
    linarith
  have hcoeff : (1 : ℝ) ≤ 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have hle2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
        _ ≤ 3 := by norm_num
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact hle2
  have hge_pow :
      (2 : ℝ) ^ k ≤ ∑ x ∈ hTree.levelFinset o (3 * k + 1), ‖expDecayThird x‖ ^ (2 : ℝ) := by
    rw [hval]
    exact le_mul_of_one_le_left (by positivity) hcoeff
  linarith

private theorem represents_smulRight_expDecayThird {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (u₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) p₂)
    (hu₀ : ∀ x : RegularTreeVertex 3, u₀ x = expDecayThird x) :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    let A := (lp.evalCLM ℂ (fun _ : RegularTreeVertex 3 ↦ ℂ) p₁ o).smulRight u₀
    let σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun x p ↦
      expDecayThird x * (T.helgasonKernel 2 o x p)⁻¹
    (∀ x : RegularTreeVertex 3, Integrable (σ x) (treePhaseMeasure T 2 o)) ∧
      RepresentsPseudoDiffOp T o 2 σ A := by
  intro T o A σ
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl hTree hReg o
  refine ⟨fun x ↦ integrable_const_mul_inv_helgasonKernel T (q := 2) (by omega) hTree o x _, ?_⟩
  intro f x
  have hA : A (finsuppToLp p₁ f) x = expDecayThird x * f o := by
    simp only [A, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.evalCLM_apply, finsuppToLp_apply, hu₀ x, mul_comm]
  rw [hA, pseudoDiffOp_def]
  have hne (p : T.TreeBoundary × ℝ) : T.helgasonKernel 2 o x p ≠ 0 := by
    rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hcongr : (fun p : T.TreeBoundary × ℝ ↦
      T.helgasonKernel 2 o x p * σ x p * treeHelgasonTransform T 2 o f p.1 p.2) =
      fun p ↦ expDecayThird x *
        (T.helgasonKernel 2 o o p * treeHelgasonTransform T 2 o f p.1 p.2) := by
    funext p
    have ho1 : T.helgasonKernel 2 o o p = 1 := by simp [T.helgasonKernel_def]
    simp only [σ, ho1, one_mul]
    rw [← mul_assoc (T.helgasonKernel 2 o x p), mul_right_comm (T.helgasonKernel 2 o x p),
      mul_inv_cancel₀ (hne p), one_mul]
  rw [hcongr, integral_const_mul,
    treeHelgasonTransform_inversion_of_finsupp T le_rfl hTree hReg o f o]

/-! ### Erratum 5: Failure of Adjoint Symbol Expansion for $p_2 > 2$ (`main.tex:720-729`) -/

/-- Counterexample to Theorem 5.5 (`\label{adjoint}`, `main.tex:720-729`) when $p_2 > 2$:
on the cubic homogeneous tree ($q = 2$), for $p_1 = 2$ and $p_2 = 4$ ($p_2' = 4/3 < 2$), let
$f_0(x) = 2^{-d(o, x)/3}$ ($f_0 \in \ell^4(V) \setminus \ell^2(V)$). Then the rank-1 operator
$A(u) = u(o) f_0 : \ell^2(V) \toL[\mathbb{C}] \ell^4(V)$ is nuclear and represented by the
integrable symbol $\sigma(x, p) = f_0(x) q^{-(\frac{1}{2} - i s) h_\omega(x)}$, yet $f_0 \notin
\ell^2(V)$, $f_0$ lies outside $\mathcal{H}^{-1}(L^2(\Omega \times \mathbb{R}))$, and the
adjoint $A^* : \ell^{4/3}(V) \toL[\mathbb{C}] \ell^2(V)$ admits no symbol $\sigma^*$ with
$\sigma^*(o, \cdot)$ integrable (refuting the claim for $p_2 > 2$). -/
theorem erratum5_thm55_p2_gt_two_no_adjoint_symbol :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    let p₂' := ENNReal.conjExponent 4
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    have : Fact (1 ≤ p₂') := ⟨ENNReal.HolderConjugate.one_le p₂' 4⟩
    have : p₂'.HolderConjugate 4 := (ENNReal.HolderConjugate.conjExponent (by norm_num)).symm
    ∃ (A : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 4)
      (σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ)
      (f₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 4),
      A ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        (∀ x : RegularTreeVertex 3, Integrable (σ x) (treePhaseMeasure T 2 o)) ∧
        RepresentsPseudoDiffOp T o 2 σ A ∧
        A (lp.single 2 o 1) = f₀ ∧
        ¬ Memℓp (f₀ : RegularTreeVertex 3 → ℂ) 2 ∧
        (¬ ∃ Φ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T 2 o),
          ∀ x : RegularTreeVertex 3,
            (T.helgasonEquiv le_rfl (isTree_regularTreeGraph 3)
              (isRegularOfDegree_regularTreeGraph 3) o).symm Φ x = f₀ x) ∧
        ¬ ∃ σstar : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ,
          Integrable (σstar o) (treePhaseMeasure T 2 o) ∧
            RepresentsPseudoDiffOp T o 2 σstar
              (seqAdjoint (p₁' := 2) (p₂' := p₂') (by norm_num) (by norm_num) A) := by
  classical
  intro T o p₂'
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Fact (1 ≤ p₂') := ⟨ENNReal.HolderConjugate.one_le p₂' 4⟩
  have : p₂'.HolderConjugate 4 := (ENNReal.HolderConjugate.conjExponent (by norm_num)).symm
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  let f₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 4 := ⟨expDecayThird, memℓp4_expDecayThird⟩
  let φ : StrongDual ℂ (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2) :=
    lp.evalCLM ℂ (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 o
  let A := φ.smulRight f₀
  let σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun x p ↦
    expDecayThird x * (T.helgasonKernel 2 o x p)⁻¹
  obtain ⟨hσ_int, hrep⟩ := represents_smulRight_expDecayThird (p₁ := 2) (p₂ := 4) f₀ fun _ ↦ rfl
  refine ⟨A, σ, f₀, TauCeti.smulRight_mem_nuclearOperators φ f₀, hσ_int, hrep, ?_,
    not_memℓp2_expDecayThird, ?_, ?_⟩
  · ext x; simp [A, φ]
  · rintro ⟨Φ, hΦ⟩
    have hmem : Memℓp (f₀ : RegularTreeVertex 3 → ℂ) 2 := by
      rw [show (f₀ : RegularTreeVertex 3 → ℂ) =
          (((T.helgasonEquiv le_rfl hTree hReg o).symm Φ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2) :
            RegularTreeVertex 3 → ℂ) from (funext hΦ).symm]
      exact lp.memℓp _
    exact not_memℓp2_expDecayThird hmem
  · rintro ⟨σstar, hσstar_o, hstar_rep⟩
    refine no_integrable_symbol_with_exp_decay_kernel (σstar o) hσstar_o fun b ↦ ?_
    rw [← pseudoDiffKernel_def, ← hstar_rep.apply_single b o,
      seqAdjoint_apply_coord (p₁' := 2) (p₂' := p₂'),
      tsum_eq_single b (fun z hz ↦ by simp [hz]), lp.single_apply_self, one_mul]
    have hA_single : A (lp.single 2 o 1) b = expDecayThird b := by simp [A, φ, f₀]
    rw [hA_single]
    simp only [expDecayThird, Complex.conj_ofReal]

/-! ### Erratum 6: Duplicate RHS in Normality Criterion (`main.tex:891-894`, Corollary 5.11) -/

/-- Counterexample to Corollary 5.11 as printed at `main.tex:893`: on the cubic homogeneous
tree ($q = 2$), the rank-1 shift $A = \mathrm{rankOne}\ \mathbb{C}\ \delta_{x_1}\ \delta_o$
($x_1 \ne o$) is nuclear (`A ∈ TauCeti.nuclearOperators`), represented by the integrable symbol
$\sigma(x, \omega, s) = \delta_{x, x_1} q^{-(\frac{1}{2} - i s) h_\omega(x_1)}$, and satisfies
the printed duplicate-RHS equation identically for all $(b, \omega, s)$, yet $A$ is not normal
(`¬ IsStarNormal A`). -/
theorem erratum6_cor511_duplicate_rhs_satisfied_by_nonnormal :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    ∃ (A : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2)
      (σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ),
      A ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        (∀ x : RegularTreeVertex 3, Integrable (σ x) (treePhaseMeasure T 2 o)) ∧
        RepresentsPseudoDiffOp T o 2 σ A ∧
        ¬ IsStarNormal A ∧
        ∀ (b : RegularTreeVertex 3) (p : T.TreeBoundary × ℝ),
          (∑' x : RegularTreeVertex 3,
            (2 : ℂ) ^ ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) *
              σ x p * helgasonInverse T o 2 (conjugateSymbolKernel T o 2 σ x) b) =
          (∑' x : RegularTreeVertex 3,
            (2 : ℂ) ^ ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) *
              σ x p * helgasonInverse T o 2 (conjugateSymbolKernel T o 2 σ x) b) := by
  classical
  intro T o
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl hTree hReg o
  obtain ⟨ω₀⟩ := T.nonempty_treeBoundary (by omega : 1 ≤ 2) hTree hReg o
  let x₁ : RegularTreeVertex 3 := T.rayFrom o ω₀ 1
  have hx₁_ne : x₁ ≠ o := by
    intro heq
    have hd := T.dist_rayFrom hTree o ω₀ 1
    change T.dist o x₁ = 1 at hd
    rw [heq, dist_self] at hd
    omega
  let e₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := lp.single 2 o 1
  let e₁ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := lp.single 2 x₁ 1
  let A : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 :=
    InnerProductSpace.rankOne ℂ e₁ e₀
  let σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun x p ↦
    if x = x₁ then (T.helgasonKernel 2 o x₁ p)⁻¹ else 0
  refine ⟨A, σ, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · exact TauCeti.smulRight_mem_nuclearOperators (InnerProductSpace.toDual ℂ _ e₀) e₁
  · intro x
    by_cases hxx₁ : x = x₁
    · subst hxx₁
      simpa [σ] using integrable_const_mul_inv_helgasonKernel T (q := 2) (by omega) hTree o x₁ 1
    · simp only [σ, hxx₁, ↓reduceIte]; exact integrable_zero _ _ _
  · intro f x
    have hA : A (finsuppToLp 2 f) x = (if x = x₁ then (1 : ℂ) else 0) * f o := by
      simp only [A, InnerProductSpace.rankOne_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, e₁, lp.single_apply, Pi.single_apply, e₀, lp.inner_single_left,
        finsuppToLp_apply]
      simp [mul_comm]
    rw [hA, pseudoDiffOp_def]
    by_cases hxx₁ : x = x₁
    · subst hxx₁
      simp only [↓reduceIte, one_mul]
      have hne (p : T.TreeBoundary × ℝ) : T.helgasonKernel 2 o x₁ p ≠ 0 := by
        rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
        exact Complex.exp_ne_zero _
      have hcongr : (fun p : T.TreeBoundary × ℝ ↦
          T.helgasonKernel 2 o x₁ p * σ x₁ p * treeHelgasonTransform T 2 o f p.1 p.2) =
          fun p ↦ T.helgasonKernel 2 o o p * treeHelgasonTransform T 2 o f p.1 p.2 := by
        funext p
        simp only [σ, ↓reduceIte, mul_inv_cancel₀ (hne p), one_mul]
        have ho1 : T.helgasonKernel 2 o o p = 1 := by simp [T.helgasonKernel_def]
        rw [ho1, one_mul]
      rw [hcongr]
      exact treeHelgasonTransform_inversion_of_finsupp T le_rfl hTree hReg o f o
    · simp [σ, hxx₁]
  · intro hnorm
    have heq := (ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hnorm) e₁
    have h1 : ‖A e₁‖ = 0 := by
      have hzero : A e₁ = 0 := by
        simp [A, InnerProductSpace.rankOne_apply, e₀, e₁, lp.inner_single_left, hx₁_ne]
      rw [hzero, norm_zero]
    have h2 : ‖ContinuousLinearMap.adjoint A e₁‖ = 1 := by
      have hadj : ContinuousLinearMap.adjoint A e₁ = e₀ := by
        simp only [A, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
          e₀, e₁, lp.inner_single_left]
        simp
      rw [hadj]
      simp [e₀]
    rw [h1, h2] at heq
    exact zero_ne_one heq

/-! ### Erratum 7: Pointwise Divergence in Theorem 5.7 (`main.tex:790-795`) -/

/-- Counterexample to the unguarded pointwise vertex sum in Theorem 5.7 (`main.tex:793`):
on the cubic homogeneous tree ($q = 2$), let $u_0(x_n) = (n + 1)^{-1}$ along a geodesic ray
$\omega_0$ and $0$ elsewhere ($u_0 \in \ell^2$). The rank-1 nuclear operator
$A u = u(o) u_0$ is represented by the integrable symbol
$\sigma(x, \omega, s) = u_0(x) q^{-(\frac{1}{2} - i s) h_\omega(x)}$, yet at $y = o$ and
$p_1 = (\omega_0, 0)$ the pointwise vertex series on the right-hand side of `main.tex:793`
diverges (terms along $x_{2k}$ have norm $2^k / (2k + 1) \ge 1$ for $k \ge 3$). -/
theorem erratum7_thm57_pointwise_series_diverges :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    ∃ (A : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2)
      (σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ)
      (y : RegularTreeVertex 3) (p₁ : T.TreeBoundary × ℝ),
      A ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        (∀ x : RegularTreeVertex 3, Integrable (σ x) (treePhaseMeasure T 2 o)) ∧
        RepresentsPseudoDiffOp T o 2 σ A ∧
        ¬ Summable fun x : RegularTreeVertex 3 ↦
          T.helgasonKernel 2 o x p₁ *
            ∫ p : T.TreeBoundary × ℝ,
              starRingEnd ℂ (σ x p) * helgasonConjKernel T 2 o x p * T.helgasonKernel 2 o y p
              ∂(treePhaseMeasure T 2 o) := by
  classical
  intro T o
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl hTree hReg o
  obtain ⟨ω₀⟩ := T.nonempty_treeBoundary (by omega : 1 ≤ 2) hTree hReg o
  let ray : ℕ → RegularTreeVertex 3 := fun n ↦ T.rayFrom o ω₀ n
  have hray_inj : Function.Injective ray := fun m n hmn ↦ by
    have hm := T.dist_rayFrom hTree o ω₀ m
    have hn := T.dist_rayFrom hTree o ω₀ n
    dsimp only [ray] at hmn; rw [hmn, hn] at hm; exact hm.symm
  let f₀ : RegularTreeVertex 3 → ℂ := fun x ↦
    if h : x ∈ Set.range ray then (((h.choose : ℝ) + 1)⁻¹ : ℝ) else 0
  have hf₀_ray (n : ℕ) : f₀ (ray n) = (((n : ℝ) + 1)⁻¹ : ℝ) := by
    have hex : ray n ∈ Set.range ray := ⟨n, rfl⟩
    simp only [f₀, hex, ↓reduceDIte, hray_inj hex.choose_spec]
  have hf₀_mem : Memℓp f₀ 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
    have hsum_nat : Summable fun n : ℕ ↦ ‖f₀ (ray n)‖ ^ (2 : ℝ) := by
      have heq : (fun n : ℕ ↦ ‖f₀ (ray n)‖ ^ (2 : ℝ)) =
          fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
        funext n; rw [hf₀_ray n]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
          Real.inv_rpow hn.le]
        push_cast; rfl
      rw [heq, summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) 1,
        Real.summable_nat_rpow_inv]
      norm_num
    exact (hray_inj.summable_iff fun x hx ↦ by
      dsimp only [f₀]; split_ifs; norm_num).mp hsum_nat
  let u₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := ⟨f₀, hf₀_mem⟩
  let A := (lp.evalCLM ℂ (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 o).smulRight u₀
  let σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun x p ↦
    u₀ x * (T.helgasonKernel 2 o x p)⁻¹
  refine ⟨A, σ, o, (ω₀, 0),
    TauCeti.smulRight_mem_nuclearOperators _ u₀,
    fun x ↦ integrable_const_mul_inv_helgasonKernel T (q := 2) (by omega) hTree o x (u₀ x),
    ?_, ?_⟩
  · intro f x
    have hA : A (finsuppToLp 2 f) x = u₀ x * f o := by
      simp only [A, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lp.evalCLM_apply, finsuppToLp_apply, mul_comm]
    rw [hA, pseudoDiffOp_def]
    have hne (p : T.TreeBoundary × ℝ) : T.helgasonKernel 2 o x p ≠ 0 := by
      rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
      exact Complex.exp_ne_zero _
    have hcongr : (fun p : T.TreeBoundary × ℝ ↦
        T.helgasonKernel 2 o x p * σ x p * treeHelgasonTransform T 2 o f p.1 p.2) =
        fun p ↦ u₀ x * (T.helgasonKernel 2 o o p * treeHelgasonTransform T 2 o f p.1 p.2) := by
      funext p
      have ho1 : T.helgasonKernel 2 o o p = 1 := by simp [T.helgasonKernel_def]
      simp only [σ, ho1, one_mul]
      rw [← mul_assoc (T.helgasonKernel 2 o x p), mul_right_comm (T.helgasonKernel 2 o x p),
        mul_inv_cancel₀ (hne p), one_mul]
    rw [hcongr, integral_const_mul,
      treeHelgasonTransform_inversion_of_finsupp T le_rfl hTree hReg o f o]
  · intro hsum
    have hsub : Summable fun k : ℕ ↦
        T.helgasonKernel 2 o (ray (2 * (k + 3))) (ω₀, 0) *
          ∫ p : T.TreeBoundary × ℝ,
            starRingEnd ℂ (σ (ray (2 * (k + 3))) p) *
              helgasonConjKernel T 2 o (ray (2 * (k + 3))) p * T.helgasonKernel 2 o o p
            ∂(treePhaseMeasure T 2 o) :=
      hsum.comp_injective fun k₁ k₂ hk ↦ by have := hray_inj hk; omega
    have hge1 : ∀ k : ℕ, 1 ≤ ‖T.helgasonKernel 2 o (ray (2 * (k + 3))) (ω₀, 0) *
        ∫ p : T.TreeBoundary × ℝ,
          starRingEnd ℂ (σ (ray (2 * (k + 3))) p) *
            helgasonConjKernel T 2 o (ray (2 * (k + 3))) p * T.helgasonKernel 2 o o p
          ∂(treePhaseMeasure T 2 o)‖ := by
      intro k
      let n : ℕ := 2 * (k + 3)
      have hint_eq : (∫ p : T.TreeBoundary × ℝ,
          starRingEnd ℂ (σ (ray n) p) * helgasonConjKernel T 2 o (ray n) p *
            T.helgasonKernel 2 o o p ∂(treePhaseMeasure T 2 o)) = ((n + 1 : ℕ) : ℂ)⁻¹ := by
        have hcongr : (fun p : T.TreeBoundary × ℝ ↦
            starRingEnd ℂ (σ (ray n) p) * helgasonConjKernel T 2 o (ray n) p *
              T.helgasonKernel 2 o o p) = fun _ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ := by
          funext p
          have hne : helgasonConjKernel T 2 o (ray n) p ≠ 0 := by
            rw [helgasonConjKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
            exact Complex.exp_ne_zero _
          have ho1 : T.helgasonKernel 2 o o p = 1 := by simp [T.helgasonKernel_def]
          have hstar : starRingEnd ℂ (T.helgasonKernel 2 o (ray n) p) =
              helgasonConjKernel T 2 o (ray n) p :=
            star_helgasonKernel_eq T (by omega) o (ray n) p
          have hu_ray : (u₀ (ray n) : ℂ) = (((n : ℝ) + 1)⁻¹ : ℝ) := hf₀_ray n
          have hcast : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ)⁻¹ := by
            push_cast; rfl
          simp only [σ, ho1, mul_one, map_mul, map_inv₀, hstar, hu_ray, Complex.conj_ofReal]
          rw [hcast, mul_assoc, inv_mul_cancel₀ hne, mul_one]
        rw [hcongr, integral_const, probReal_univ, one_smul]
      have hker_eq : T.helgasonKernel 2 o (ray n) (ω₀, 0) = (2 : ℂ) ^ (k + 3) := by
        rw [T.helgasonKernel_def, T.treeBusemann_rayFrom hTree o ω₀ n]
        have hexp : (1 / 2 - Complex.I * ((0 : ℝ) : ℂ)) * ((n : ℤ) : ℂ) = ((k + 3 : ℕ) : ℂ) := by
          dsimp only [n]; push_cast; ring
        rw [hexp, Complex.cpow_natCast]; norm_cast
      rw [hint_eq, hker_eq, norm_mul, norm_pow, Complex.norm_ofNat, norm_inv,
        Complex.norm_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
      have h2pow : ∀ m : ℕ, 2 * (m + 3) + 1 ≤ 2 ^ (m + 3) := by
        intro m; induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ']; omega
      exact_mod_cast h2pow k
    have htend : Tendsto (fun k : ℕ ↦ ‖T.helgasonKernel 2 o (ray (2 * (k + 3))) (ω₀, 0) *
        ∫ p : T.TreeBoundary × ℝ,
          starRingEnd ℂ (σ (ray (2 * (k + 3))) p) *
            helgasonConjKernel T 2 o (ray (2 * (k + 3))) p * T.helgasonKernel 2 o o p
          ∂(treePhaseMeasure T 2 o)‖) atTop (𝓝 0) :=
      by simpa only [norm_zero] using hsub.tendsto_atTop_zero.norm
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall hge1)
    linarith

/-! ### Erratum 8: Failure of Product Symbol Formula Outside $p = 2$ (`main.tex:836-890`) -/

/-- Counterexample to Theorem 5.9 (`main.tex:836-841`) and Corollary 5.10 (`main.tex:886-890`)
for $p = 4 > 2$: on the cubic homogeneous tree ($q = 2$), let $f_0(x) = 2^{-d(o, x) / 3}$
($f_0 \in \ell^4(V) \setminus \ell^2(V)$), $A_1 u = u(o) \delta_o$, $B_1 u = u(o) f_0$, and swap
$(A_2, B_2) = (B_1, A_1)$ on $\ell^4(V)$. All four operators are nuclear (hence bounded) and
represented by integrable symbols, with $B_1 \circL A_1 = A_2 \circL B_2 = B_1$, yet no symbol
$\eta^*$ (resp. $\sigma^*$) integrable at $o$ yields a `productSymbol` representing $B_1 \circL
A_1$ (refuting Theorem 5.9) or $A_2 \circL B_2$ (refuting Corollary 5.10). -/
theorem erratum8_thm59_cor510_p_gt_two_no_adjoint_product_symbol :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    ∃ (A₁ B₁ A₂ B₂ :
        lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 4 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 4)
      (σ₁ η₁ σ₂ η₂ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ),
      A₁ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        B₁ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        A₂ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        B₂ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        (∀ x : RegularTreeVertex 3, Integrable (σ₁ x) (treePhaseMeasure T 2 o)) ∧
        (∀ x : RegularTreeVertex 3, Integrable (η₁ x) (treePhaseMeasure T 2 o)) ∧
        (∀ x : RegularTreeVertex 3, Integrable (σ₂ x) (treePhaseMeasure T 2 o)) ∧
        (∀ x : RegularTreeVertex 3, Integrable (η₂ x) (treePhaseMeasure T 2 o)) ∧
        RepresentsPseudoDiffOp T o 2 σ₁ A₁ ∧
        RepresentsPseudoDiffOp T o 2 η₁ B₁ ∧
        RepresentsPseudoDiffOp T o 2 σ₂ A₂ ∧
        RepresentsPseudoDiffOp T o 2 η₂ B₂ ∧
        (¬ ∃ ηstar : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ,
          Integrable (ηstar o) (treePhaseMeasure T 2 o) ∧
            RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 σ₁ ηstar) (B₁ ∘L A₁)) ∧
        (¬ ∃ σstar : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ,
          Integrable (σstar o) (treePhaseMeasure T 2 o) ∧
            RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 η₂ σstar) (A₂ ∘L B₂)) := by
  classical
  intro T o
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl hTree hReg o
  let u₀ : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 4 := ⟨expDecayThird, memℓp4_expDecayThird⟩
  let φ : StrongDual ℂ (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 4) :=
    lp.evalCLM ℂ (fun _ : RegularTreeVertex 3 ↦ ℂ) 4 o
  let A := φ.smulRight (lp.single (E := fun _ : RegularTreeVertex 3 ↦ ℂ) 4 o 1)
  let B := φ.smulRight u₀
  let σ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun x _ ↦ if x = o then 1 else 0
  let η : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun x p ↦
    expDecayThird x * (T.helgasonKernel 2 o x p)⁻¹
  have hσ_int : ∀ x : RegularTreeVertex 3, Integrable (σ x) (treePhaseMeasure T 2 o) := fun x ↦ by
    by_cases hxo : x = o
    · subst hxo; simp only [σ, ↓reduceIte]; exact integrable_const 1
    · simp only [σ, hxo, ↓reduceIte]; exact integrable_zero _ _ _
  have hA_rep : RepresentsPseudoDiffOp T o 2 σ A := fun f x ↦ by
    have hA : A (finsuppToLp 4 f) x = (if x = o then (1 : ℂ) else 0) * f o := by
      simp only [A, φ, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lp.evalCLM_apply, lp.single_apply, Pi.single_apply, finsuppToLp_apply]
      simp [mul_comm]
    rw [hA, pseudoDiffOp_def]
    by_cases hxo : x = o
    · subst hxo
      simp only [↓reduceIte, one_mul, σ]
      have ho1 : ∀ p, T.helgasonKernel 2 o o p = 1 := fun p ↦ by simp [T.helgasonKernel_def]
      simp_rw [ho1, one_mul]
      simpa only [ho1, one_mul] using
        treeHelgasonTransform_inversion_of_finsupp T le_rfl hTree hReg o f o
    · simp [σ, hxo]
  obtain ⟨hη_int, hB_rep⟩ := represents_smulRight_expDecayThird (p₁ := 4) (p₂ := 4) u₀ fun _ ↦ rfl
  have hno : ∀ (ηstar : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ),
      Integrable (ηstar o) (treePhaseMeasure T 2 o) →
      ¬ RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 σ ηstar) (B ∘L A) := by
    intro ηstar hηstar_o hrep
    refine no_integrable_symbol_with_exp_decay_kernel (ηstar o) hηstar_o fun b ↦ ?_
    have hprod_eval :
        (B ∘L A) (finsuppToLp 4 (Finsupp.single o (1 : ℂ))) b = expDecayThird b := by
      simp only [ContinuousLinearMap.comp_apply, A, B, φ, ContinuousLinearMap.smulRight_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.evalCLM_apply, lp.single_apply_self,
        mul_one, finsuppToLp_apply, Finsupp.single_eq_same, one_mul, u₀]
    have hsingle_eval :
        pseudoDiffOp T o 2 (productSymbol T o 2 σ ηstar) (Finsupp.single o (1 : ℂ)) b =
          helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar o) b := by
      rw [pseudoDiffOp_def]
      have hcongr : (fun p : T.TreeBoundary × ℝ ↦
          T.helgasonKernel 2 o b p * productSymbol T o 2 σ ηstar b p *
            treeHelgasonTransform T 2 o (Finsupp.single o (1 : ℂ)) p.1 p.2) =
          fun _ ↦ helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar o) b := by
        funext p
        have hne : T.helgasonKernel 2 o b p ≠ 0 := by
          rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
          exact Complex.exp_ne_zero _
        have ho1 : T.helgasonKernel 2 o o p = 1 := by simp [T.helgasonKernel_def]
        have htr : treeHelgasonTransform T 2 o (Finsupp.single o (1 : ℂ)) p.1 p.2 = 1 := by
          rw [treeHelgasonTransform_of_finsupp]
          simp [Finsupp.single_apply]
        have hsum_x : (∑' x : RegularTreeVertex 3,
            T.helgasonKernel 2 o x p * σ x p *
              helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar x) b) =
            helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar o) b := by
          rw [tsum_eq_single o fun x hxo ↦ by simp [σ, hxo]]
          simp only [σ, ↓reduceIte, ho1, one_mul]
        rw [productSymbol_def, htr, mul_one, hsum_x, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [hcongr, integral_const, probReal_univ, one_smul]
    have hinv_eq :
        helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar o) b = expDecayThird b := by
      rw [← hsingle_eval, ← hrep (Finsupp.single o (1 : ℂ)) b, hprod_eval]
    have hconj := congrArg (starRingEnd ℂ) hinv_eq
    rw [star_helgasonInverse_conjugateSymbolKernel T (q := 2) (by omega) o ηstar o b,
      pseudoDiffKernel_def] at hconj
    simpa only [expDecayThird, Complex.conj_ofReal] using hconj
  exact ⟨A, B, B, A, σ, η, η, σ,
    TauCeti.smulRight_mem_nuclearOperators φ _,
    TauCeti.smulRight_mem_nuclearOperators φ u₀,
    TauCeti.smulRight_mem_nuclearOperators φ u₀,
    TauCeti.smulRight_mem_nuclearOperators φ _,
    hσ_int, hη_int, hη_int, hσ_int, hA_rep, hB_rep, hB_rep, hA_rep,
    fun ⟨ηstar, hηstar, hrep⟩ ↦ hno ηstar hηstar hrep,
    fun ⟨σstar, hσstar, hrep⟩ ↦ hno σstar hσstar hrep⟩

end Papers.arxiv_2111_11685

end
