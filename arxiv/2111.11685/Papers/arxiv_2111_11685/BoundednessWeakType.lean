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

public import Papers.arxiv_2111_11685.Defs
public import PaperLib.Analysis.OperatorIdeal.SchattenFractionalPower
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Boundedness, Schatten Classes, and Weak-Type Estimates on Homogeneous Trees

Formalizes Sections 3 and 4 of Shyam Swarup Mondal, *Boundedness and Nuclearity of
pseudo-differential operators on Homogeneous Trees* (`arXiv:2111.11685v1`, lines 260–496):

* **Hilbert–Schmidt characterization (Theorem 3.1):**
  A pseudo-differential operator $T_\sigma : \ell^2(\mathfrak{X}) \to \ell^2(\mathfrak{X})$
  belongs to the Hilbert–Schmidt class $S_2(\ell^2(\mathfrak{X}))$ if and only if
  $b(x, \omega, s) = \overline{\sigma(x, \omega, s)} q^{(\frac{1}{2} + i s) h_\omega(x)}$ lies
  in $L^2(\mathfrak{X} \times \Omega \times \mathbb{R})$, with
  $\|T_\sigma\|_{S_2}^2 = \sum_{x \in \mathfrak{X}} \int_{\Omega \times \mathbb{R}}
  |b(x, \omega, s)|^2\, d(\nu_o \otimes \mu)$
  (`theorem_hilbertSchmidt_of_symbol_memLp`, `theorem_symbol_memLp_of_hilbertSchmidt`).
* **Schatten-class rescaling (Lemma 3.2):**
  For a compact operator $A$ on a complex Hilbert space and $0 < r, t < \infty$,
  $A \in S_r(\mathcal{H}) \iff |A|^{r/t} \in S_t(\mathcal{H})$ and
  $\|A\|_{S_r}^r = \||A|^{r/t}\|_{S_t}^t$ (`lemma_schatten_modulus_rpow`).
* **$r$-Schatten symbol criterion (Corollary 3.3):**
  For a bounded operator $A$ on $\ell^2(\mathfrak{X})$ and $r > 0$, if $\sigma_1$ represents
  $|A|^{r/2}$, then $A \in S_r(\ell^2(\mathfrak{X}))$ if and only if
  $\sum_{x \in \mathfrak{X}} \int_{\Omega \times \mathbb{R}} q^{h_\omega(x)}
  |\sigma_1(x, \omega, s)|^2\, d(\nu_o \otimes \mu) < \infty$
  (`corollary_schatten_symbol_criterion`).
* **$\ell^2$-boundedness under symbol domination (Theorem 3.4):**
  If $|q^{\frac{1}{2} h_\omega(x)} \sigma(x, \omega, s)| \le C |v(x)|$ a.e. for some
  $v \in \ell^2(\mathfrak{X})$ and $C > 0$, then $T_\sigma$ extends uniquely to a bounded
  operator on $\ell^2(\mathfrak{X})$ with $\|T_\sigma\| \le C \|v\|_{\ell^2(\mathfrak{X})}$
  (`theorem_l2_bounded_of_domination`).
* **Compactness of Hilbert–Schmidt pseudo-differential operators (Corollary 3.5):**
  Under the hypotheses of Theorem 3.1, $T_\sigma$ is compact
  (`corollary_compact_of_symbol_memLp`).
* **Strong-type $(p, p)$ and $(p, r)$ estimates from weak-type $(p, q)$ (Theorems 4.2 and 4.4):**
  Any linear operator of weak type $(p, q)$ on $(\mathfrak{X}, \vartheta)$ with constant $C > 0$
  is bounded $\ell^p(\mathfrak{X}) \to \ell^p(\mathfrak{X})$ for $1 \le q < p < \infty$
  (`theorem_strong_lp_of_weak_type`, `theorem_strong_lp_of_isWeakTypeTree`) and bounded
  $\ell^p(\mathfrak{X}) \to \ell^r(\mathfrak{X})$ for $1 \le q$, $q + 1 < r < \infty$
  (`theorem_strong_lr_of_weak_type`, `theorem_strong_lr_of_isWeakTypeTree`).
* **$\ell^p$-boundedness for $2 < p < \infty$ (Corollary 4.3):**
  If $K_\sigma \in \ell^{q'}(\mathfrak{X} \times \mathfrak{X})$ where $1/p + 1/q' = 1$, then
  $T_\sigma$ extends to a bounded operator on $\ell^p(\mathfrak{X})$
  (`corollary_lp_bounded_of_kernel_memLq`).

## Source correspondence

* Section 3 (`sec3`, lines 283–314): `theorem_hilbertSchmidt_of_symbol_memLp`,
  `theorem_symbol_memLp_of_hilbertSchmidt`.
* Section 3 (`sec3`, lines 317–319): `lemma_schatten_modulus_rpow`.
* Section 3 (`sec3`, lines 321–326): `corollary_schatten_symbol_criterion`.
* Section 3 (`sec3`, lines 333–357): `theorem_l2_bounded_of_domination`.
* Section 3 (`sec3`, lines 369–375): `corollary_compact_of_symbol_memLp`.
* Section 4 (`sec4`, lines 399–424): `theorem_strong_lp_of_weak_type`.
* Section 4 (`sec4`, lines 427–453): `corollary_lp_bounded_of_kernel_memLq`.
* Section 4 (`sec4`, lines 458–496): `theorem_strong_lr_of_weak_type`.

## Formalization Notes

* In Corollary 3.3 (`main.tex:321–326`), the printed criterion omits the exponential weight
  $q^{h_\omega(x)}$ in $|b(x, \omega, s)|^2 = q^{h_\omega(x)} |\sigma_1(x, \omega, s)|^2$ (and
  prints $L^2(G/H)$ for $L^2(\mathfrak{X})$); `corollary_schatten_symbol_criterion` states the
  corrected weighted criterion on $\ell^2(\mathfrak{X})$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2111_11685

/-! ### Section 3: Hilbert–Schmidt and Schatten-Class Characterization -/

private def stdLpTwoBasis (V : Type*) : HilbertBasis V ℂ (lp (fun _ : V ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : V ↦ ℂ) 2))

private theorem stdLpTwoBasis_apply {V : Type*} [DecidableEq V] (x : V) :
    stdLpTwoBasis V x = lp.single 2 x 1 :=
  ((stdLpTwoBasis V).repr_symm_single x).symm

private theorem eq_of_representsPseudoDiffOp {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (o : V) (q : ℕ) (σ : V → T.TreeBoundary × ℝ → ℂ)
    {A B : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : RepresentsPseudoDiffOp T o q σ A) (hB : RepresentsPseudoDiffOp T o q σ B) :
    A = B := by
  let stdB := stdLpTwoBasis V
  have h_on_basis (x₀ : V) : A (stdB x₀) = B (stdB x₀) := by
    ext x
    rw [stdLpTwoBasis_apply, hA.apply_single x₀ x, hB.apply_single x₀ x]
  have h_dense : Dense (Submodule.span ℂ (Set.range stdB) : Set (lp (fun _ : V ↦ ℂ) 2)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr stdB.dense_span
  exact ContinuousLinearMap.ext_on h_dense fun u hu ↦ by
    rcases hu with ⟨x₀, rfl⟩
    exact h_on_basis x₀

private theorem norm_sq_Lp_two_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (U : MeasureTheory.Lp ℂ 2 μ) :
    ‖U‖ ^ 2 = ∫ p, ‖(U : α → ℂ) p‖ ^ 2 ∂μ := by
  have hinner : (⟪U, U⟫_ℂ).re = ‖U‖ ^ 2 := by
    change RCLike.re ⟪U, U⟫_ℂ = ‖U‖ ^ 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) U
  rw [← hinner, MeasureTheory.L2.inner_def]
  have hint : Integrable (fun p : α ↦ ⟪(U : α → ℂ) p, (U : α → ℂ) p⟫_ℂ) μ :=
    L2.integrable_inner U U
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change RCLike.re ⟪(U : α → ℂ) p, (U : α → ℂ) p⟫_ℂ = ‖(U : α → ℂ) p‖ ^ 2
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ((U : α → ℂ) p)

private theorem helgasonEquiv_symm_toLp_star_conjugateSymbolKernel {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ)
    {x : V} (hbx_star : MemLp (fun p ↦ starRingEnd ℂ (conjugateSymbolKernel T o q σ x p)) 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)))
    (x₀ : V) :
    ((T.helgasonEquiv hq hTree hReg o).symm
      (hbx_star.toLp (fun p ↦ starRingEnd ℂ (conjugateSymbolKernel T o q σ x p))) x₀) =
      pseudoDiffKernel T o q σ x x₀ := by
  rw [T.helgasonEquiv_symm_apply hq hTree hReg o]
  have hmeas_eq : treePhaseMeasure T q o =
      (T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q) := by
    rw [treePhaseMeasure_def, treePlancherelMeasure_def]
  rw [pseudoDiffKernel_eq_conj_integral_conjugateSymbolKernel T (by omega) o σ x x₀,
    hmeas_eq, ← integral_conj]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hbx_star.coeFn_toLp] with p hbp
  rw [hbp, map_mul]

private theorem tsum_norm_sq_pseudoDiffKernel_eq_integral {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ)
    {x : V} (hbx : MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o)) :
    Summable (fun x₀ : V ↦ ‖pseudoDiffKernel T o q σ x x₀‖ ^ 2) ∧
      (∑' x₀ : V, ‖pseudoDiffKernel T o q σ x x₀‖ ^ 2) =
        ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o) := by
  have hmeas_eq : treePhaseMeasure T q o =
      (T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q) := by
    rw [treePhaseMeasure_def, treePlancherelMeasure_def]
  have hbx_star : MemLp (fun p ↦ starRingEnd ℂ (conjugateSymbolKernel T o q σ x p)) 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
    have hstar_eq : (fun p ↦ starRingEnd ℂ (conjugateSymbolKernel T o q σ x p)) =
        star (conjugateSymbolKernel T o q σ x) := funext fun _ ↦ starRingEnd_apply _
    rw [hstar_eq, ← hmeas_eq]
    exact hbx.star
  let Bx : MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
    hbx_star.toLp (fun p ↦ starRingEnd ℂ (conjugateSymbolKernel T o q σ x p))
  let c : lp (fun _ : V ↦ ℂ) 2 := (T.helgasonEquiv hq hTree hReg o).symm Bx
  have hcoord (x₀ : V) : pseudoDiffKernel T o q σ x x₀ = c x₀ :=
    (helgasonEquiv_symm_toLp_star_conjugateSymbolKernel T hq hTree hReg o σ hbx_star x₀).symm
  have hsum_c : Summable fun x₀ : V ↦ ‖c x₀‖ ^ 2 := by
    simpa [Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp c)
  have hc_norm_sq : (∑' x₀ : V, ‖c x₀‖ ^ 2) = ‖c‖ ^ 2 := by
    have hn := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
    have hsq := congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) hn
    rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_two] at hsq
    simpa [Real.rpow_two] using hsq.symm
  have hc_Bx : ‖c‖ = ‖Bx‖ := by
    dsimp only [c]
    exact (T.helgasonEquiv hq hTree hReg o).symm.norm_map Bx
  have hBx_norm : ‖Bx‖ ^ 2 =
      ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o) := by
    rw [norm_sq_Lp_two_eq_integral Bx, hmeas_eq]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hbx_star.coeFn_toLp] with p hp
    rw [hp, starRingEnd_apply, norm_star]
  refine ⟨hsum_c.congr fun x₀ ↦ by rw [hcoord x₀], ?_⟩
  simp_rw [hcoord]
  rw [hc_norm_sq, hc_Bx, hBx_norm]

private theorem integrable_symbol_of_memLp_conjugateSymbolKernel {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {σ : V → T.TreeBoundary × ℝ → ℂ} {x : V}
    (hbx : MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o)) :
    Integrable (σ x) (treePhaseMeasure T q o) := by
  have := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  let invK : T.TreeBoundary × ℝ → ℂ := fun p ↦ (T.helgasonKernel q o x p)⁻¹
  have hσ_eq : σ x = fun p ↦ invK p * starRingEnd ℂ (conjugateSymbolKernel T o q σ x p) := by
    funext p
    rw [conjugateSymbolKernel_def, map_mul, starRingEnd_self_apply, star_helgasonConjKernel_eq
      T (by omega) o x p]
    dsimp only [invK]
    have hk_ne : T.helgasonKernel q o x p ≠ 0 := by
      rw [T.helgasonKernel_def]
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hq0.ne'))
    rw [mul_comm (σ x p) (T.helgasonKernel q o x p), ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  have hmeas_invK : Measurable invK := (T.measurable_helgasonKernel hTree q o x).inv
  have hbd_invK : ∀ᵐ p ∂(treePhaseMeasure T q o),
      ‖invK p‖ ≤ (q : ℝ) ^ ((T.dist o x : ℝ) / 2) := by
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [invK]
    rw [norm_inv, T.helgasonKernel_def,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), Complex.norm_exp, ← Real.exp_neg]
    have hre : -(Complex.log (q : ℂ) *
        ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))).re =
        Real.log q * (-(T.treeBusemann o p.1 x : ℝ) / 2) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le, Complex.re_ofReal_mul]
      have h1 : (1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ) =
          (((T.treeBusemann o p.1 x : ℝ) / 2 : ℝ) : ℂ) +
            ((-(p.2 * (T.treeBusemann o p.1 x : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, ← Real.rpow_def_of_pos hq0]
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    have hb : -(T.dist o x : ℝ) ≤ (T.treeBusemann o p.1 x : ℝ) := by
      exact_mod_cast (abs_le.mp (T.abs_treeBusemann_le o p.1 x)).1
    linarith
  have hconj_int : Integrable (fun p ↦ starRingEnd ℂ (conjugateSymbolKernel T o q σ x p))
      (treePhaseMeasure T q o) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hbx.integrable one_le_two)
  rw [hσ_eq]
  exact hconj_int.bdd_mul hmeas_invK.aestronglyMeasurable hbd_invK

private theorem memLp_conjugateSymbolKernel_of_representsPseudoDiffOp {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : RepresentsPseudoDiffOp T o q σ A) (x : V) :
    MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o) := by
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hprob' : IsProbabilityMeasure
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
    simpa [treePhaseMeasure_def, treePlancherelMeasure_def] using hprob
  let w : lp (fun _ : V ↦ ℂ) 2 := A.adjoint (lp.single 2 x 1)
  let Φ : MeasureTheory.Lp ℂ 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
    T.helgasonEquiv hq hTree hReg o (star w)
  have hΦ_inner (y : V) :
      ∫ p : T.TreeBoundary × ℝ,
        starRingEnd ℂ (T.helgasonKernel q o y p) * (Φ : T.TreeBoundary × ℝ → ℂ) p
          ∂(treePhaseMeasure T q o) = pseudoDiffKernel T o q σ x y := by
    have hL2 :
        ⟪T.helgasonKernelLp q o y, Φ⟫_ℂ =
          ∫ p : T.TreeBoundary × ℝ,
            starRingEnd ℂ (T.helgasonKernel q o y p) * (Φ : T.TreeBoundary × ℝ → ℂ) p
              ∂(treePhaseMeasure T q o) := by
      have hk_mem : MemLp (T.helgasonKernel q o y) 2
          ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
        rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def]
        exact MemLp.of_bound (T.measurable_helgasonKernel hTree q o y).aestronglyMeasurable
          ((q : ℝ) ^ ((T.dist o y : ℝ) / 2))
          (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o y))
      have hk_lp : T.helgasonKernelLp q o y = MemLp.toLp (T.helgasonKernel q o y) hk_mem := by
        rw [T.helgasonKernelLp_def]
        split_ifs with h
        · rfl
        · exact absurd hk_mem h
      rw [MeasureTheory.L2.inner_def, treePhaseMeasure_def, treePlancherelMeasure_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hk_lp ▸ hk_mem.coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, mul_comm]
    have hinner : ⟪T.helgasonKernelLp q o y, Φ⟫_ℂ = pseudoDiffKernel T o q σ x y := by
      have hsingle : T.helgasonKernelLp q o y =
          T.helgasonEquiv hq hTree hReg o (lp.single 2 y 1) := by
        simpa using (T.helgasonEquiv_single hq hTree hReg o y 1).symm
      rw [hsingle, T.inner_helgasonEquiv, lp.inner_single_left, RCLike.inner_apply, map_one,
        mul_one]
      have hwy : (star w : lp (fun _ : V ↦ ℂ) 2) y =
          starRingEnd ℂ ⟪lp.single (E := fun _ : V ↦ ℂ) 2 y 1, w⟫_ℂ := by
        rw [lp.star_apply, Complex.star_def, lp.inner_single_left, RCLike.inner_apply, map_one,
          mul_one]
      rw [hwy, show w = A.adjoint (lp.single 2 x 1) from rfl,
        ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right, RCLike.inner_apply,
        one_mul, starRingEnd_self_apply, hA.apply_single y x]
    exact hL2.symm.trans hinner
  have hconj_int : Integrable (conjugateSymbolKernel T o q σ x) (treePhaseMeasure T q o) := by
    have h1 : Integrable (fun p ↦ starRingEnd ℂ (σ x p)) (treePhaseMeasure T q o) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hσ x)
    have heq : conjugateSymbolKernel T o q σ x =
        fun p ↦ helgasonConjKernel T q o x p * starRingEnd ℂ (σ x p) := by
      ext p; rw [conjugateSymbolKernel_def, mul_comm]
    rw [heq]
    exact h1.bdd_mul (measurable_helgasonConjKernel hTree (by omega) o x).aestronglyMeasurable
      (ae_of_all _ (norm_helgasonConjKernel_le T (by omega) o x))
  have hΦ_int : Integrable (fun p : T.TreeBoundary × ℝ ↦
      starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p)) (treePhaseMeasure T q o) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp ((MeasureTheory.Lp.memLp Φ).integrable one_le_two)
  have hdiff_int : Integrable (fun p : T.TreeBoundary × ℝ ↦
      conjugateSymbolKernel T o q σ x p - starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p))
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
    hconj_int.sub hΦ_int
  have horth : ∀ y : V,
      ∫ p : T.TreeBoundary × ℝ,
        (conjugateSymbolKernel T o q σ x p - starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p)) *
          T.helgasonKernel q o y p
        ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) = 0 := by
    intro y
    have hmul1 : Integrable (fun p : T.TreeBoundary × ℝ ↦
        conjugateSymbolKernel T o q σ x p * T.helgasonKernel q o y p)
        (treePhaseMeasure T q o) :=
      (hconj_int.bdd_mul (T.measurable_helgasonKernel hTree q o y).aestronglyMeasurable
        (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o y))).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hmul2 : Integrable (fun p : T.TreeBoundary × ℝ ↦
        starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p) * T.helgasonKernel q o y p)
        (treePhaseMeasure T q o) :=
      (hΦ_int.bdd_mul (T.measurable_helgasonKernel hTree q o y).aestronglyMeasurable
        (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o y))).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    change (∫ p : T.TreeBoundary × ℝ,
        (conjugateSymbolKernel T o q σ x p - starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p)) *
          T.helgasonKernel q o y p ∂(treePhaseMeasure T q o)) = 0
    rw [show (fun p : T.TreeBoundary × ℝ ↦
          (conjugateSymbolKernel T o q σ x p - starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p)) *
            T.helgasonKernel q o y p) =
        fun p ↦ (conjugateSymbolKernel T o q σ x p * T.helgasonKernel q o y p) -
          (starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p) * T.helgasonKernel q o y p)
        from funext fun _ ↦ sub_mul _ _ _,
      integral_sub hmul1 hmul2, sub_eq_zero]
    have hlhs : (∫ p : T.TreeBoundary × ℝ,
        conjugateSymbolKernel T o q σ x p * T.helgasonKernel q o y p ∂(treePhaseMeasure T q o)) =
        starRingEnd ℂ (pseudoDiffKernel T o q σ x y) := by
      have h1 := congrArg (starRingEnd ℂ)
        (pseudoDiffKernel_eq_conj_integral_conjugateSymbolKernel T (by omega : 1 ≤ q) o σ x y)
      rw [starRingEnd_self_apply] at h1
      rw [h1]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; ring)
    have hrhs : (∫ p : T.TreeBoundary × ℝ,
        starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p) * T.helgasonKernel q o y p
          ∂(treePhaseMeasure T q o)) =
        starRingEnd ℂ (pseudoDiffKernel T o q σ x y) := by
      rw [← hΦ_inner y, ← integral_conj]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only; rw [map_mul, starRingEnd_self_apply, mul_comm])
    rw [hlhs, hrhs]
  have hae : (fun p : T.TreeBoundary × ℝ ↦
      conjugateSymbolKernel T o q σ x p - starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p)) =ᵐ[
        treePhaseMeasure T q o] 0 := by
    rw [treePhaseMeasure_def, treePlancherelMeasure_def]
    exact T.eq_zero_ae_of_integral_helgasonKernel_eq_zero hq hTree hReg o hdiff_int horth
  have hmem_conj : MemLp (fun p : T.TreeBoundary × ℝ ↦
      starRingEnd ℂ ((Φ : T.TreeBoundary × ℝ → ℂ) p)) 2 (treePhaseMeasure T q o) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (MeasureTheory.Lp.memLp Φ)
  refine hmem_conj.ae_eq ?_
  filter_upwards [hae] with p hp
  exact (sub_eq_zero.mp hp).symm

/-- **Theorem 3.1 (`\label{HS}`, converse direction):** If $\sigma(x, \cdot)$ is integrable for
every $x \in V$ and $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ represents $T_\sigma$ and lies in
the Hilbert–Schmidt class $S_2(\ell^2(V))$, then $b(x, \cdot) \in L^2(\Omega \times \mathbb{R})$
for every $x \in V$, $x \mapsto \int \|b(x, \omega, s)\|^2\, d(\nu_o \otimes \mu)$ is summable
on $V$, and $\|A\|_{S_2}^2 = \sum_{x \in V} \int_{\Omega \times \mathbb{R}}
\|b(x, \omega, s)\|^2\, d(\nu_o \otimes \mu)$. -/
theorem theorem_symbol_memLp_of_hilbertSchmidt {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ)
    (hσ : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : RepresentsPseudoDiffOp T o q σ A) (hHS : A.MemSchatten 2) :
    (∀ x : V, MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o)) ∧
    (Summable fun x : V ↦
      ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o)) ∧
    A.hilbertSchmidtNorm ^ 2 =
      ∑' x : V, ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o) := by
  have hb : ∀ x : V, MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o) :=
    memLp_conjugateSymbolKernel_of_representsPseudoDiffOp T hq hTree hReg o hσ hA
  let stdB := stdLpTwoBasis V
  have hcol (x₀ : V) : ‖A (stdB x₀)‖ₑ ^ 2 =
      ∑' x : V, ‖pseudoDiffKernel T o q σ x x₀‖ₑ ^ 2 := by
    have hnorm := lp.hasSum_norm (p := 2) (by norm_num) (A (stdB x₀))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← hnorm.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hnorm.summable]
    refine tsum_congr fun x ↦ ?_
    rw [stdLpTwoBasis_apply, hA.apply_single x₀ x, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hrow (x : V) : (∑' x₀ : V, ‖pseudoDiffKernel T o q σ x x₀‖ₑ ^ 2) =
      ENNReal.ofReal (∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o)) := by
    obtain ⟨hsum_x, heq_x⟩ :=
      tsum_norm_sq_pseudoDiffKernel_eq_integral T hq hTree hReg o σ (hb x)
    rw [← heq_x, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_x]
    refine tsum_congr fun x₀ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have henergy : A.hilbertSchmidtEnergy stdB =
      ∑' x : V, ENNReal.ofReal
        (∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o)) := by
    rw [A.hilbertSchmidtEnergy_def stdB]
    simp_rw [hcol]
    rw [tsum_comm]
    exact tsum_congr hrow
  have hsing_sq : Summable fun n : ℕ ↦ (A.singularValue n : ℝ) ^ 2 := by
    simpa [Real.rpow_two] using hHS.summable
  have henergy_ne_top : A.hilbertSchmidtEnergy stdB ≠ ∞ :=
    (A.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq stdB).2 hsing_sq
  let gNN : V → ℝ≥0 := fun x ↦
    ⟨∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o),
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hsum_nn : (∑' x : V, (gNN x : ℝ≥0∞)) ≠ ∞ := by
    have heq : (∑' x : V, (gNN x : ℝ≥0∞)) =
        ∑' x : V, ENNReal.ofReal
          (∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o)) :=
      tsum_congr fun x ↦ (ENNReal.ofReal_eq_coe_nnreal (gNN x).2).symm
    rwa [heq, ← henergy]
  have hsum : Summable fun x : V ↦
      ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o) :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hsum_nn)
  refine ⟨hb, hsum, ?_⟩
  rw [A.sq_hilbertSchmidtNorm stdB, henergy,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  refine tsum_congr fun x ↦ ?_
  exact ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

private theorem theorem_hilbertSchmidt_of_kernel_memLp {V : Type*} [DecidableEq V]
    (K : V → V → ℂ) (hprod : Summable fun z : V × V ↦ ‖K z.1 z.2‖ ^ 2) :
    ∃ A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2,
      (∀ (f : V →₀ ℂ) (x : V), A (finsuppToLp 2 f) x = ∑ y ∈ f.support, K x y * f y) ∧
        A.MemSchatten 2 := by
  let stdB := stdLpTwoBasis V
  have hprod_swap : Summable fun z : V × V ↦ ‖K z.2 z.1‖ ^ 2 :=
    hprod.comp_injective (f := fun z : V × V ↦ ‖K z.1 z.2‖ ^ 2) (i := Prod.swap)
      Prod.swap_injective
  have hcol_mem (x₀ : V) : Memℓp (fun x : V ↦ K x x₀) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hprod_swap.prod_factor x₀
  let col : V → lp (fun _ : V ↦ ℂ) 2 := fun x₀ ↦ ⟨fun x ↦ K x x₀, hcol_mem x₀⟩
  have hcol_norm_sq (x₀ : V) : ‖col x₀‖ ^ 2 = ∑' x : V, ‖K x x₀‖ ^ 2 := by
    have hn := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (col x₀)
    have hsq := congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) hn
    rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hsq
    simpa only [ENNReal.toReal_ofNat, one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0),
      Real.rpow_one, Real.rpow_two] using hsq
  have hcols_mem : Memℓp col 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp_rw [ENNReal.toReal_ofNat, Real.rpow_two, hcol_norm_sq]
    have hswap : Summable fun z : V × V ↦ ‖K z.2 z.1‖ ^ 2 := hprod_swap
    exact ((summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mp hswap).2
  let cols : lp (fun _ : V ↦ lp (fun _ : V ↦ ℂ) 2) 2 := ⟨col, hcols_mem⟩
  let A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 := stdB.columnOperator cols
  have hA_apply (f : V →₀ ℂ) (x : V) :
      A (finsuppToLp 2 f) x = ∑ y ∈ f.support, K x y * f y := by
    have hsum_single : finsuppToLp 2 f = ∑ y ∈ f.support, f y • stdB y := by
      rw [finsuppToLp_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [stdLpTwoBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsum_single, map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      stdB.columnOperator_apply_self cols y]
    exact mul_comm _ _
  have hA_HS : A.MemSchatten 2 := by
    rw [ContinuousLinearMap.memSchatten_iff]
    refine ⟨zero_lt_two, ?_⟩
    have hsing : Summable fun n : ℕ ↦ (A.singularValue n : ℝ) ^ 2 := by
      rw [← A.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq stdB,
        stdB.hilbertSchmidtEnergy_columnOperator cols]
      exact ENNReal.pow_ne_top eNorm_ne_top
    simpa only [Real.rpow_two] using hsing
  exact ⟨A, hA_apply, hA_HS⟩

/-- **Theorem 3.1 (`\label{HS}`, forward direction):** If $b(x, \omega, s) =
\overline{\sigma(x, \omega, s)} q^{(\frac{1}{2} + i s) h_\omega(x)}$ belongs to
$L^2(\mathfrak{X} \times \Omega \times \mathbb{R})$, then there exists a unique bounded linear
operator $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ representing $T_\sigma$, and $A$ is
Hilbert–Schmidt with $\|A\|_{S_2}^2 = \sum_{x \in V} \int_{\Omega \times \mathbb{R}}
\|b(x, \omega, s)\|^2\, d(\nu_o \otimes \mu)$. -/
theorem theorem_hilbertSchmidt_of_symbol_memLp {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ)
    (hb : ∀ x : V, MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o))
    (hsum : Summable fun x : V ↦
      ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o)) :
    ∃! A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2,
      RepresentsPseudoDiffOp T o q σ A ∧ A.MemSchatten 2 ∧
        A.hilbertSchmidtNorm ^ 2 =
          ∑' x : V, ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o) := by
  have hrow (x : V) : Summable (fun x₀ : V ↦ ‖pseudoDiffKernel T o q σ x x₀‖ ^ 2) ∧
      (∑' x₀ : V, ‖pseudoDiffKernel T o q σ x x₀‖ ^ 2) =
        ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o) :=
    tsum_norm_sq_pseudoDiffKernel_eq_integral T hq hTree hReg o σ (hb x)
  have hprod : Summable fun z : V × V ↦ ‖pseudoDiffKernel T o q σ z.1 z.2‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun x ↦ (hrow x).1, ?_⟩
    exact hsum.congr fun x ↦ ((hrow x).2).symm
  obtain ⟨A, hA_apply, hA_HS⟩ :=
    theorem_hilbertSchmidt_of_kernel_memLp (pseudoDiffKernel T o q σ) hprod
  have hσ : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o) := fun x ↦
    integrable_symbol_of_memLp_conjugateSymbolKernel T hq hTree hReg o (hb x)
  have hA_rep : RepresentsPseudoDiffOp T o q σ A := by
    intro f x
    rw [hA_apply f x, pseudoDiffOp_eq_sum_kernel_of_finsupp T (by omega) hTree o (hσ x) f]
  obtain ⟨_, _, hA_norm⟩ :=
    theorem_symbol_memLp_of_hilbertSchmidt T hq hTree hReg o σ hσ hA_rep hA_HS
  exact ⟨A, ⟨hA_rep, hA_HS, hA_norm⟩, fun B ⟨hB_rep, _, _⟩ ↦
    eq_of_representsPseudoDiffOp T o q σ hB_rep hA_rep⟩

/-- **Lemma 3.2:** For a compact linear operator $A : \mathcal{H} \toL[\mathbb{C}]
\mathcal{H}$ on a complex Hilbert space and $0 < r, t < \infty$, $A \in S_r(\mathcal{H})$ if and
only if $|A|^{r/t} \in S_t(\mathcal{H})$, and $\|A\|_{S_r}^r = \||A|^{r/t}\|_{S_t}^t$. -/
theorem lemma_schatten_modulus_rpow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hAc : IsCompactOperator A) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) :
    (A.MemSchatten r ↔ (A.modulus ^ (r / t)).MemSchatten t) ∧
      A.schattenQuasiGauge r ^ r = (A.modulus ^ (r / t)).schattenQuasiGauge t ^ t :=
  ⟨A.memSchatten_iff_memSchatten_modulus_rpow hAc hr ht,
    A.schattenQuasiGauge_rpow_eq_modulus_rpow hAc hr ht⟩

/-- **Corollary 3.3 (repaired with exponential weight $q^{h_\omega(x)}$ on $\ell^2(V)$):**
Let $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ be a bounded linear operator and $r > 0$. If
$\sigma_1$ is an integrable-fiber symbol representing $|A|^{r/2}$, then $A \in S_r(\ell^2(V))$
if and only if $\sum_{x \in V} \int_{\Omega \times \mathbb{R}} q^{h_\omega(x)}
|\sigma_1(x, \omega, s)|^2\, d(\nu_o \otimes \mu) < \infty$. -/
theorem corollary_schatten_symbol_criterion {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    {r : ℝ} (hr : 0 < r) (σ₁ : V → T.TreeBoundary × ℝ → ℂ)
    (hσ₁ : ∀ x : V, Integrable (σ₁ x) (treePhaseMeasure T q o))
    (hA_mod : RepresentsPseudoDiffOp T o q σ₁ (A.modulus ^ (r / 2))) :
    A.MemSchatten r ↔
      Summable fun x : V ↦
        ∫ p, (q : ℝ) ^ (T.treeBusemann o p.1 x : ℝ) * ‖σ₁ x p‖ ^ 2
          ∂(treePhaseMeasure T q o) := by
  have hint_eq (x : V) :
      (∫ p, ‖conjugateSymbolKernel T o q σ₁ x p‖ ^ 2 ∂(treePhaseMeasure T q o)) =
        ∫ p, (q : ℝ) ^ (T.treeBusemann o p.1 x : ℝ) * ‖σ₁ x p‖ ^ 2
          ∂(treePhaseMeasure T q o) := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [norm_conjugateSymbolKernel T (by omega : 1 ≤ q) o σ₁ x p, mul_pow, mul_comm]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  simp_rw [← hint_eq]
  constructor
  · intro hAr
    have hAc : IsCompactOperator A := hAr.isCompactOperator
    have hmod2 : (A.modulus ^ (r / 2)).MemSchatten 2 :=
      (lemma_schatten_modulus_rpow hAc hr zero_lt_two).1.mp hAr
    exact (theorem_symbol_memLp_of_hilbertSchmidt T hq hTree hReg o σ₁ hσ₁ hA_mod hmod2).2.1
  · intro hsum
    have hb : ∀ x : V, MemLp (conjugateSymbolKernel T o q σ₁ x) 2 (treePhaseMeasure T q o) :=
      memLp_conjugateSymbolKernel_of_representsPseudoDiffOp T hq hTree hReg o hσ₁ hA_mod
    obtain ⟨B, ⟨hB_rep, hB_HS, -⟩, -⟩ :=
      theorem_hilbertSchmidt_of_symbol_memLp T hq hTree hReg o σ₁ hb hsum
    have heq : A.modulus ^ (r / 2) = B :=
      eq_of_representsPseudoDiffOp T o q σ₁ hA_mod hB_rep
    have hmod2 : (A.modulus ^ (r / 2)).MemSchatten 2 := heq ▸ hB_HS
    have hAc : IsCompactOperator A :=
      ContinuousLinearMap.isCompactOperator_of_isCompactOperator_modulus_rpow
        (div_pos hr zero_lt_two) hmod2.isCompactOperator
    exact (lemma_schatten_modulus_rpow hAc hr zero_lt_two).1.mpr hmod2

/-! ### Section 3.2: $\ell^2$-Boundedness and Compactness -/

private theorem integral_norm_sq_treeHelgasonTransform_of_finsupp {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : V →₀ ℂ) :
    (∫ p : T.TreeBoundary × ℝ, ‖treeHelgasonTransform T q o f p.1 p.2‖ ^ 2
      ∂(treePhaseMeasure T q o)) = ‖finsuppToLp 2 f‖ ^ 2 := by
  have := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  let fConj : V →₀ ℂ := f.mapRange (starRingEnd ℂ) (map_zero _)
  let U := T.helgasonEquiv hq hTree hReg o (finsuppToLp 2 fConj)
  have hU_ae : ((U : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o]
      fun p ↦ starRingEnd ℂ (treeHelgasonTransform T q o f p.1 p.2)) := by
    have hae := T.helgasonEquiv_apply_ae_of_finsupp hq hTree hReg o fConj
      (finsuppToLp 2 fConj) (finsuppToLp_apply 2 fConj)
    rw [treePhaseMeasure_def, treePlancherelMeasure_def]
    filter_upwards [hae] with p hp
    rw [hp, T.helgasonTransform_def, treeHelgasonTransform_of_finsupp,
      tsum_eq_sum (s := fConj.support) fun y hy ↦ by simp [Finsupp.notMem_support_iff.mp hy],
      map_sum]
    have hsupp : fConj.support = f.support := by
      ext y; simp [fConj]
    rw [hsupp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconj : starRingEnd ℂ ((q : ℂ) ^
        ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ))) =
        (q : ℂ) ^ ((1 / 2 + Complex.I * ((-p.2 : ℝ) : ℂ)) * (T.treeBusemann o p.1 y : ℂ)) := by
      rw [← helgasonConjKernel_def, star_helgasonConjKernel_eq T (by omega) o y p,
        T.helgasonKernel_def]
      congr 2; push_cast; ring
    rw [map_mul, hconj, Complex.ofReal_neg]
    rfl
  have hnorm_U : ‖U‖ ^ 2 = ‖finsuppToLp 2 f‖ ^ 2 := by
    dsimp only [U]
    rw [T.norm_helgasonEquiv hq hTree hReg o]
    have hn1 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (finsuppToLp 2 fConj)
    have hn2 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (finsuppToLp 2 f)
    rw [hn1, hn2]
    congr 2
    refine tsum_congr fun y ↦ ?_
    simp [fConj]
  rw [← hnorm_U, norm_sq_Lp_two_eq_integral U]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hU_ae] with p hp
  rw [hp, starRingEnd_apply, norm_star]

private theorem norm_helgasonKernel_mul_eq {V : Type*} (T : SimpleGraph V) {q : ℕ} (hq : 2 ≤ q)
    (o x : V) (p : T.TreeBoundary × ℝ) (z : ℂ) :
    ‖T.helgasonKernel q o x p * z‖ =
      ‖(q : ℂ) ^ ((1 / 2 : ℂ) * (T.treeBusemann o p.1 x : ℂ)) * z‖ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [norm_mul, norm_mul]
  congr 1
  rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), Complex.norm_exp, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  congr 1
  have h1 : (1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ) =
      (((T.treeBusemann o p.1 x : ℝ) / 2 : ℝ) : ℂ) +
        ((-(p.2 * (T.treeBusemann o p.1 x : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (1 / 2 : ℂ) * (T.treeBusemann o p.1 x : ℂ) =
      (((T.treeBusemann o p.1 x : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2]
  simp [Complex.add_re, Complex.mul_re]

private theorem sq_integral_norm_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℂ} (hg1 : Integrable g μ)
    (hg2 : Integrable (fun p : α ↦ ‖g p‖ ^ 2) μ) :
    (∫ p, ‖g p‖ ∂μ) ^ 2 ≤ ∫ p, ‖g p‖ ^ 2 ∂μ := by
  set m : ℝ := ∫ p, ‖g p‖ ∂μ
  have h_nn : 0 ≤ ∫ p, (‖g p‖ ^ 2 - 2 * m * ‖g p‖ + m ^ 2) ∂μ :=
    MeasureTheory.integral_nonneg fun p ↦ by
      have hsq : ‖g p‖ ^ 2 - 2 * m * ‖g p‖ + m ^ 2 = (‖g p‖ - m) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
  have h_int1 : Integrable (fun p ↦ ‖g p‖ ^ 2 - 2 * m * ‖g p‖) μ :=
    hg2.sub (hg1.norm.const_mul (2 * m))
  have h_eval : (∫ p, (‖g p‖ ^ 2 - 2 * m * ‖g p‖ + m ^ 2) ∂μ) =
      (∫ p, ‖g p‖ ^ 2 ∂μ) - m ^ 2 := by
    rw [MeasureTheory.integral_add h_int1 (integrable_const _),
      MeasureTheory.integral_sub hg2 (hg1.norm.const_mul (2 * m)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ,
      one_smul]
    dsimp only [m]
    ring
  linarith

/-- **Theorem 3.4:** If $v \in \ell^2(V)$ and $C > 0$ satisfy
$\|q^{\frac{1}{2} h_\omega(x)} \sigma(x, \omega, s)\| \le C \|v(x)\|$ for all $x \in V$ and
almost all $(\omega, s) \in \Omega \times \mathbb{R}$, then $T_\sigma$ extends uniquely to a
bounded linear operator $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ with
$\|A\| \le C \|v\|_{\ell^2(V)}$. -/
theorem theorem_l2_bounded_of_domination {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ)
    (hσ_meas : ∀ x : V, Measurable (σ x)) (v : lp (fun _ : V ↦ ℂ) 2) {C : ℝ} (hC : 0 < C)
    (hdom : ∀ x : V, ∀ᵐ p ∂(treePhaseMeasure T q o),
      ‖(q : ℂ) ^ ((1 / 2 : ℂ) * (T.treeBusemann o p.1 x : ℂ)) * σ x p‖ ≤ C * ‖v x‖) :
    ∃! A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2,
      RepresentsPseudoDiffOp T o q σ A ∧ ‖A‖ ≤ C * ‖v‖ := by
  have := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hHf_meas (f : V →₀ ℂ) :
      Measurable (fun p : T.TreeBoundary × ℝ ↦ treeHelgasonTransform T q o f p.1 p.2) := by
    have heq : (fun p : T.TreeBoundary × ℝ ↦ treeHelgasonTransform T q o f p.1 p.2) =
        fun p ↦ ∑ y ∈ f.support, f y * helgasonConjKernel T q o y p :=
      funext fun p ↦ treeHelgasonTransform_of_finsupp T q o f p.1 p.2
    rw [heq]
    exact Finset.measurable_fun_sum _ fun y _ ↦
      measurable_const.mul (measurable_helgasonConjKernel hTree (by omega) o y)
  have hHf_memLp (f : V →₀ ℂ) :
      MemLp (fun p : T.TreeBoundary × ℝ ↦ treeHelgasonTransform T q o f p.1 p.2) 2
        (treePhaseMeasure T q o) := by
    refine MemLp.of_bound (hHf_meas f).aestronglyMeasurable
      (∑ y ∈ f.support, ‖f y‖ * (q : ℝ) ^ ((T.dist o y : ℝ) / 2))
      (Eventually.of_forall fun p ↦ ?_)
    rw [treeHelgasonTransform_of_finsupp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_helgasonConjKernel_le T (by omega) o y p) (norm_nonneg _)
  have hprod_int (f : V →₀ ℂ) (x : V) : Integrable (fun p : T.TreeBoundary × ℝ ↦
      T.helgasonKernel q o x p * σ x p * treeHelgasonTransform T q o f p.1 p.2)
      (treePhaseMeasure T q o) := by
    have hae : ∀ᵐ p ∂(treePhaseMeasure T q o),
        ‖T.helgasonKernel q o x p * σ x p‖ ≤ C * ‖v x‖ := by
      filter_upwards [hdom x] with p hp
      rwa [norm_helgasonKernel_mul_eq T hq o x p (σ x p)]
    exact ((hHf_memLp f).integrable one_le_two).bdd_mul
      ((T.measurable_helgasonKernel hTree q o x).mul (hσ_meas x)).aestronglyMeasurable hae
  have hpt_bound (f : V →₀ ℂ) (x : V) :
      ‖pseudoDiffOp T o q σ f x‖ ^ 2 ≤ (C * ‖v x‖) ^ 2 * ‖finsuppToLp 2 f‖ ^ 2 := by
    have hae : ∀ᵐ p ∂(treePhaseMeasure T q o),
        ‖T.helgasonKernel q o x p * σ x p‖ ≤ C * ‖v x‖ := by
      filter_upwards [hdom x] with p hp
      rwa [norm_helgasonKernel_mul_eq T hq o x p (σ x p)]
    have hsq_int : Integrable (fun p : T.TreeBoundary × ℝ ↦
        ‖treeHelgasonTransform T q o f p.1 p.2‖ ^ 2) (treePhaseMeasure T q o) := by
      simpa [Real.rpow_two] using
        (hHf_memLp f).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have hnorm_le : ‖pseudoDiffOp T o q σ f x‖ ≤
        (C * ‖v x‖) * ∫ p, ‖treeHelgasonTransform T q o f p.1 p.2‖ ∂(treePhaseMeasure T q o) := by
      rw [pseudoDiffOp_def, ← MeasureTheory.integral_const_mul]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_ae (hprod_int f x).norm
          (((hHf_memLp f).integrable one_le_two).norm.const_mul _) ?_)
      filter_upwards [hae] with p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    have hjensen : (∫ p, ‖treeHelgasonTransform T q o f p.1 p.2‖ ∂(treePhaseMeasure T q o)) ^ 2 ≤
        ∫ p, ‖treeHelgasonTransform T q o f p.1 p.2‖ ^ 2 ∂(treePhaseMeasure T q o) :=
      sq_integral_norm_le_integral_sq ((hHf_memLp f).integrable one_le_two) hsq_int
    calc ‖pseudoDiffOp T o q σ f x‖ ^ 2
        ≤ ((C * ‖v x‖) *
            ∫ p, ‖treeHelgasonTransform T q o f p.1 p.2‖ ∂(treePhaseMeasure T q o)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (C * ‖v x‖) ^ 2 *
            (∫ p, ‖treeHelgasonTransform T q o f p.1 p.2‖ ∂(treePhaseMeasure T q o)) ^ 2 := by
          ring
      _ ≤ (C * ‖v x‖) ^ 2 *
            ∫ p, ‖treeHelgasonTransform T q o f p.1 p.2‖ ^ 2 ∂(treePhaseMeasure T q o) :=
          mul_le_mul_of_nonneg_left hjensen (sq_nonneg _)
      _ = (C * ‖v x‖) ^ 2 * ‖finsuppToLp 2 f‖ ^ 2 := by
          rw [integral_norm_sq_treeHelgasonTransform_of_finsupp T hq hTree hReg o f]
  have hv_sum : Summable fun x : V ↦ ‖v x‖ ^ 2 := by
    simpa [Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp v)
  have hv_norm_sq : ∑' x : V, ‖v x‖ ^ 2 = ‖v‖ ^ 2 := by
    have hn := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
    have hsq := congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) hn
    rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hsq
    simpa [Real.rpow_two] using hsq.symm
  have hop_mem (f : V →₀ ℂ) : Memℓp (pseudoDiffOp T o q σ f) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
      (hv_sum.mul_left ((C * ‖finsuppToLp 2 f‖) ^ 2))
    calc ‖pseudoDiffOp T o q σ f x‖ ^ 2
        ≤ (C * ‖v x‖) ^ 2 * ‖finsuppToLp 2 f‖ ^ 2 := hpt_bound f x
      _ = (C * ‖finsuppToLp 2 f‖) ^ 2 * ‖v x‖ ^ 2 := by ring
  let opFinsupp (f : V →₀ ℂ) : lp (fun _ : V ↦ ℂ) 2 := ⟨pseudoDiffOp T o q σ f, hop_mem f⟩
  have hop_norm_le (f : V →₀ ℂ) : ‖opFinsupp f‖ ≤ (C * ‖v‖) * ‖finsuppToLp 2 f‖ := by
    have hsum_op : Summable fun x : V ↦ ‖opFinsupp f x‖ ^ 2 := by
      simpa [Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (hop_mem f)
    have hsum_le : ∑' x : V, ‖opFinsupp f x‖ ^ 2 ≤ (C * ‖v‖ * ‖finsuppToLp 2 f‖) ^ 2 := by
      calc ∑' x : V, ‖opFinsupp f x‖ ^ 2
          ≤ ∑' x : V, ((C * ‖finsuppToLp 2 f‖) ^ 2 * ‖v x‖ ^ 2) :=
            hsum_op.tsum_le_tsum (fun x ↦ (hpt_bound f x).trans_eq (by ring))
              (hv_sum.mul_left _)
        _ = (C * ‖finsuppToLp 2 f‖) ^ 2 * ∑' x : V, ‖v x‖ ^ 2 := tsum_mul_left
        _ = (C * ‖v‖ * ‖finsuppToLp 2 f‖) ^ 2 := by rw [hv_norm_sq]; ring
    have hn := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (opFinsupp f)
    rw [hn]
    calc (∑' x : V, ‖opFinsupp f x‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ ((C * ‖v‖ * ‖finsuppToLp 2 f‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
            (by positivity)
          simpa [Real.rpow_two] using hsum_le
      _ = C * ‖v‖ * ‖finsuppToLp 2 f‖ := by
          simp only [ENNReal.toReal_ofNat]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by norm_num), Real.rpow_one]
  let stdB := stdLpTwoBasis V
  let S : Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) := Submodule.span ℂ (Set.range stdB)
  have hfin_supp : ∀ y ∈ S, {x : V | y x ≠ 0}.Finite := by
    intro y hy
    refine Submodule.span_induction (fun _ ⟨x₀, hx₀⟩ ↦ ?_) (by simp)
      (fun y₁ y₂ _ _ h1 h2 ↦ (h1.union h2).subset fun x hx ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, ne_eq, mem_union, Set.mem_ofPred_eq] at hx ⊢
        by_contra! hboth
        exact hx (by simp [hboth.1, hboth.2]))
      (fun c y₁ _ h1 ↦ h1.subset fun x hx ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff,
          Set.mem_ofPred_eq] at hx ⊢
        exact hx.2) hy
    rw [← hx₀, stdLpTwoBasis_apply]
    refine (Set.finite_singleton x₀).subset fun x hx ↦ ?_
    simp only [lp.single_apply, Pi.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hx
    exact hx
  let fOfMemS (u : S) : V →₀ ℂ := Finsupp.ofSupportFinite u.1 (hfin_supp u.1 u.2)
  have h_finsuppToLp_fOfMemS (u : S) : finsuppToLp 2 (fOfMemS u) = u.1 := by
    ext x; rw [finsuppToLp_apply]; rfl
  have h_mem_S (f : V →₀ ℂ) : finsuppToLp 2 f ∈ S := by
    rw [finsuppToLp_def]
    refine Submodule.sum_mem S fun y _ ↦ ?_
    have heq : lp.single (E := fun _ : V ↦ ℂ) 2 y (f y) = f y • stdB y := by
      rw [stdLpTwoBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [heq]
    exact Submodule.smul_mem S _ (Submodule.subset_span ⟨y, rfl⟩)
  have hfOfMemS_finsuppToLp (f : V →₀ ℂ) :
      fOfMemS ⟨finsuppToLp 2 f, h_mem_S f⟩ = f := by
    ext x; exact finsuppToLp_apply 2 f x
  have h_add_op (f₁ f₂ : V →₀ ℂ) : opFinsupp (f₁ + f₂) = opFinsupp f₁ + opFinsupp f₂ := by
    ext x
    change pseudoDiffOp T o q σ (f₁ + f₂) x =
      pseudoDiffOp T o q σ f₁ x + pseudoDiffOp T o q σ f₂ x
    rw [pseudoDiffOp_def, pseudoDiffOp_def, pseudoDiffOp_def,
      ← MeasureTheory.integral_add (hprod_int f₁ x) (hprod_int f₂ x)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [treeHelgasonTransform_def, T.helgasonTransform_def, treeHelgasonTransform_def,
      T.helgasonTransform_def, treeHelgasonTransform_def, T.helgasonTransform_def]
    have hsum_add : (∑' y : V, (⇑f₁ + ⇑f₂) y *
        (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ))) =
        (∑' y : V, f₁ y *
          (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ))) +
        (∑' y : V, f₂ y *
          (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ))) := by
      have hs1 : Summable fun y : V ↦ f₁ y *
          (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ)) :=
        summable_of_ne_finset_zero (s := f₁.support) fun y hy ↦ by
          simp [Finsupp.notMem_support_iff.mp hy]
      have hs2 : Summable fun y : V ↦ f₂ y *
          (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ)) :=
        summable_of_ne_finset_zero (s := f₂.support) fun y hy ↦ by
          simp [Finsupp.notMem_support_iff.mp hy]
      rw [← hs1.tsum_add hs2]
      refine tsum_congr fun y ↦ ?_
      simp [Pi.add_apply, add_mul]
    rw [hsum_add]
    ring
  have h_smul_op (c : ℂ) (f : V →₀ ℂ) : opFinsupp (c • f) = c • opFinsupp f := by
    ext x
    change pseudoDiffOp T o q σ (c • f) x = c * pseudoDiffOp T o q σ f x
    rw [pseudoDiffOp_def, pseudoDiffOp_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [treeHelgasonTransform_def, T.helgasonTransform_def, treeHelgasonTransform_def,
      T.helgasonTransform_def]
    have hsum_smul : (∑' y : V, (c • ⇑f) y *
        (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ))) =
        c * (∑' y : V, f y *
          (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ))) := by
      have hs : Summable fun y : V ↦ f y *
          (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 y : ℂ)) :=
        summable_of_ne_finset_zero (s := f.support) fun y hy ↦ by
          simp [Finsupp.notMem_support_iff.mp hy]
      rw [← hs.tsum_mul_left]
      refine tsum_congr fun y ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsum_smul]
    ring
  let T₀ : S →ₗ[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
    { toFun := fun u ↦ opFinsupp (fOfMemS u)
      map_add' := fun u₁ u₂ ↦ by
        have hadd : fOfMemS (u₁ + u₂) = fOfMemS u₁ + fOfMemS u₂ := by ext x; rfl
        rw [hadd, h_add_op]
      map_smul' := fun c u ↦ by
        have hsmul : fOfMemS (c • u) = c • fOfMemS u := by ext x; rfl
        rw [hsmul, h_smul_op, RingHom.id_apply] }
  have hT₀_bd (u : S) : ‖T₀ u‖ ≤ (C * ‖v‖) * ‖u‖ := by
    dsimp only [T₀, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖opFinsupp (fOfMemS u)‖
        ≤ (C * ‖v‖) * ‖finsuppToLp 2 (fOfMemS u)‖ := hop_norm_le (fOfMemS u)
      _ = (C * ‖v‖) * ‖u‖ := by rw [h_finsuppToLp_fOfMemS u]; rfl
  let T₀L : S →L[ℂ] lp (fun _ : V ↦ ℂ) 2 := T₀.mkContinuous (C * ‖v‖) hT₀_bd
  have hT₀L_norm : ‖T₀L‖ ≤ C * ‖v‖ := T₀.mkContinuous_norm_le (by positivity) hT₀_bd
  have hS_dense : DenseRange S.subtypeL := by
    intro y
    have hy : y ∈ (S.topologicalClosure : Set (lp (fun _ : V ↦ ℂ) 2)) := by
      change y ∈ S.topologicalClosure
      rw [stdB.dense_span]
      exact Submodule.mem_top
    simpa [Submodule.topologicalClosure_coe, Submodule.coe_subtypeL] using hy
  have hS_ind : IsUniformInducing S.subtypeL :=
    (isometry_iff_dist_eq.mpr fun _ _ ↦ rfl : Isometry S.subtypeL).isUniformInducing
  let A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 := T₀L.extend S.subtypeL
  have hA_rep : RepresentsPseudoDiffOp T o q σ A := by
    intro f x
    have hsub : S.subtypeL ⟨finsuppToLp 2 f, h_mem_S f⟩ = finsuppToLp 2 f := rfl
    rw [← hsub]
    dsimp only [A]
    rw [T₀L.extend_eq hS_dense hS_ind]
    dsimp only [T₀L, T₀]
    rw [LinearMap.mkContinuous_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hfOfMemS_finsuppToLp f]
  have hA_norm : ‖A‖ ≤ C * ‖v‖ := by
    refine A.opNorm_le_bound (by positivity) fun y ↦ ?_
    refine hS_dense.induction_on y
      (isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)) fun u ↦ ?_
    dsimp only [A]
    rw [T₀L.extend_eq hS_dense hS_ind]
    exact (T₀L.le_opNorm u).trans (mul_le_mul_of_nonneg_right hT₀L_norm (norm_nonneg u))
  exact ⟨A, ⟨hA_rep, hA_norm⟩, fun B ⟨hB_rep, _⟩ ↦
    eq_of_representsPseudoDiffOp T o q σ hB_rep hA_rep⟩

/-- **Corollary 3.5:** Under the hypotheses of Theorem 3.1, the pseudo-differential operator
$T_\sigma : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ is a compact operator. -/
theorem corollary_compact_of_symbol_memLp {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ)
    (hb : ∀ x : V, MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o))
    (hsum : Summable fun x : V ↦
      ∫ p, ‖conjugateSymbolKernel T o q σ x p‖ ^ 2 ∂(treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : RepresentsPseudoDiffOp T o q σ A) :
    IsCompactOperator A := by
  obtain ⟨B, ⟨hB_rep, hB_HS, -⟩, -⟩ :=
    theorem_hilbertSchmidt_of_symbol_memLp T hq hTree hReg o σ hb hsum
  rw [eq_of_representsPseudoDiffOp T o q σ hA hB_rep]
  exact hB_HS.isCompactOperator

/-! ### Section 4: Weak-Type $(p, q)$ Estimates and Strong-Type Interpolation -/

private theorem count_eq_zero_of_lt_one {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    {S : Set V} (hS : Measure.count S < 1) : Measure.count S = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Measure.count_ne_zero_iff.mp hne
  have h1 : (1 : ℝ≥0∞) ≤ Measure.count S := by
    calc (1 : ℝ≥0∞) = Measure.count ({x} : Set V) := by simp
      _ ≤ Measure.count S := measure_mono (Set.singleton_subset_iff.mpr hx)
  exact not_lt.mpr h1 hS

private theorem memℓp_of_lintegral_ofReal_le {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞)
    {g : V → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : (∫⁻ x : V, ENNReal.ofReal (‖g x‖ ^ r.toReal) ∂Measure.count) ≤
      ENNReal.ofReal (M ^ r.toReal)) :
    ∃ (hg : Memℓp g r), ‖(⟨g, hg⟩ : lp (fun _ : V ↦ ℂ) r)‖ ≤ M := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  rw [lintegral_count] at hbound
  let uNN : V → ℝ≥0 := fun x ↦ ⟨‖g x‖ ^ r.toReal, Real.rpow_nonneg (norm_nonneg _) _⟩
  have hsum_nn : (∑' x : V, (uNN x : ℝ≥0∞)) ≠ ∞ := by
    have heq : (∑' x : V, (uNN x : ℝ≥0∞)) = ∑' x : V, ENNReal.ofReal (‖g x‖ ^ r.toReal) :=
      tsum_congr fun x ↦ (ENNReal.ofReal_eq_coe_nnreal (uNN x).2).symm
    rw [heq]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hsum : Summable fun x : V ↦ ‖g x‖ ^ r.toReal :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hsum_nn)
  have hg : Memℓp g r := (memℓp_gen_iff hr_pos).2 hsum
  refine ⟨hg, ?_⟩
  have htsum_le : (∑' x : V, ‖g x‖ ^ r.toReal) ≤ M ^ r.toReal := by
    have hofReal : ENNReal.ofReal (∑' x : V, ‖g x‖ ^ r.toReal) ≤ ENNReal.ofReal (M ^ r.toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum]
      exact hbound
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM _)).mp hofReal
  have hn := lp.norm_eq_tsum_rpow hr_pos (⟨g, hg⟩ : lp (fun _ : V ↦ ℂ) r)
  rw [hn]
  calc (∑' x : V, ‖g x‖ ^ r.toReal) ^ (1 / r.toReal)
      ≤ (M ^ r.toReal) ^ (1 / r.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum_le
          (by positivity)
    _ = M := by
        rw [← Real.rpow_mul hM, mul_one_div_cancel hr_pos.ne', Real.rpow_one]

private theorem lp_extension_of_unit_bound {V : Type*} {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (T : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (h_unit : ∀ f : lp (fun _ : V ↦ ℂ) p, ‖f‖ = 1 →
      ∃ (hf : Memℓp (T f) r), ‖(⟨T f, hf⟩ : lp (fun _ : V ↦ ℂ) r)‖ ≤ K) :
    ∃ T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) r,
      (∀ (f : lp (fun _ : V ↦ ℂ) p) (x : V), T' f x = T f x) ∧ ‖T'‖ ≤ K := by
  have h_all (f : lp (fun _ : V ↦ ℂ) p) :
      ∃ (hf : Memℓp (T f) r), ‖(⟨T f, hf⟩ : lp (fun _ : V ↦ ℂ) r)‖ ≤ K * ‖f‖ := by
    by_cases hf0 : f = 0
    · subst hf0
      rw [map_zero]
      refine ⟨zero_memℓp, ?_⟩
      change ‖(0 : lp (fun _ : V ↦ ℂ) r)‖ ≤ K * ‖(0 : lp (fun _ : V ↦ ℂ) p)‖
      simp
    · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let u : lp (fun _ : V ↦ ℂ) p := ((‖f‖ : ℂ))⁻¹ • f
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hfnorm,
          inv_mul_cancel₀ hfnorm.ne']
      obtain ⟨hu_mem, hu_bound⟩ := h_unit u hu1
      have hTf_eq : T f = ((‖f‖ : ℂ)) • T u := by
        dsimp only [u]
        rw [map_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hfnorm.ne'), one_smul]
      have hf_mem : Memℓp (T f) r := by
        rw [hTf_eq]
        exact hu_mem.const_smul _
      refine ⟨hf_mem, ?_⟩
      have hy_eq : (⟨T f, hf_mem⟩ : lp (fun _ : V ↦ ℂ) r) =
          ((‖f‖ : ℂ)) • (⟨T u, hu_mem⟩ : lp (fun _ : V ↦ ℂ) r) := by
        ext x; exact congrFun hTf_eq x
      rw [hy_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hfnorm, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_bound hfnorm.le
  let T_lin : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] lp (fun _ : V ↦ ℂ) r :=
    { toFun := fun f ↦ ⟨T f, (h_all f).1⟩
      map_add' := fun f g ↦ by
        ext x; simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        ext x; simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
  let T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) r :=
    T_lin.mkContinuous K fun f ↦ (h_all f).2
  exact ⟨T', fun f x ↦ rfl, T_lin.mkContinuous_norm_le hK _⟩

/-- **Theorem 4.2:** Let $T : \ell^p(V) \toₗ[\mathbb{C}] (V \to \mathbb{C})$ be a
linear operator of weak type $(p, q)$ with constant $C > 0$, where $1 \le q < p < \infty$. Then
$T$ induces a bounded linear operator $T' : \ell^p(V) \toL[\mathbb{C}] \ell^p(V)$ with
$$\|T'\| \le 2^{\frac{p - q}{p}} C \left(\frac{p}{p - q}\right)^{\frac{1}{p}}.$$ -/
theorem theorem_strong_lp_of_weak_type {V : Type*} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hq1 : 1 ≤ q.toReal) (hqp : q.toReal < p.toReal) (hp_top : p ≠ ∞)
    (T : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ)) {C : ℝ} (hC : 0 < C)
    (hweak : let _ : MeasurableSpace V := ⊤
      ∀ (f : lp (fun _ : V ↦ ℂ) p) (lam : ℝ), 0 < lam →
        Measure.count {x : V | lam < ‖T f x‖} ≤ ENNReal.ofReal ((C * ‖f‖ / lam) ^ q.toReal)) :
    ∃ T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p,
      (∀ (f : lp (fun _ : V ↦ ℂ) p) (x : V), T' f x = T f x) ∧
        ‖T'‖ ≤ 2 ^ ((p.toReal - q.toReal) / p.toReal) * C *
          (p.toReal / (p.toReal - q.toReal)) ^ (1 / p.toReal) := by
  let _ : MeasurableSpace V := ⊤
  let _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq1
  have hdiff_pos : 0 < p.toReal - q.toReal := sub_pos.mpr hqp
  let K : ℝ := 2 ^ ((p.toReal - q.toReal) / p.toReal) * C *
    (p.toReal / (p.toReal - q.toReal)) ^ (1 / p.toReal)
  have hK_pos : 0 < K := by positivity
  have hK_rpow : K ^ p.toReal =
      p.toReal * (C ^ q.toReal * ((2 * C) ^ (p.toReal - q.toReal) / (p.toReal - q.toReal))) := by
    dsimp only [K]
    have hCpow : C ^ q.toReal * C ^ (p.toReal - q.toReal) = C ^ p.toReal := by
      rw [← Real.rpow_add hC, add_sub_cancel]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hp_pos.ne',
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (by norm_num) hC.le, ← hCpow]
    ring
  have h_unit (f : lp (fun _ : V ↦ ℂ) p) (hf1 : ‖f‖ = 1) :
      ∃ (hf : Memℓp (T f) p), ‖(⟨T f, hf⟩ : lp (fun _ : V ↦ ℂ) p)‖ ≤ K := by
    refine memℓp_of_lintegral_ofReal_le hp0 hp_top hK_pos.le ?_
    rw [MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul Measure.count
      (Eventually.of_forall fun _ ↦ norm_nonneg _) Measurable.of_discrete.aemeasurable hp_pos]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (2 * C) ∪ Ioi (2 * C) :=
      (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
    have htail : ∀ lam ∈ Ioi (2 * C),
        Measure.count {x : V | lam < ‖T f x‖} * ENNReal.ofReal (lam ^ (p.toReal - 1)) = 0 := by
      intro lam hlam
      have hlam_gt : 2 * C < lam := mem_Ioi.mp hlam
      have hlam_pos : 0 < lam := by linarith
      have hlt1 : Measure.count {x : V | lam < ‖T f x‖} < 1 := by
        refine (hweak f lam hlam_pos).trans_lt ?_
        rw [hf1, mul_one, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
          (Real.rpow_lt_one (div_nonneg hC.le hlam_pos.le)
            ((div_lt_one hlam_pos).2 (by linarith)) hq_pos)
      rw [count_eq_zero_of_lt_one hlt1, zero_mul]
    rw [hsplit, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_congr_fun measurableSet_Ioi htail,
      lintegral_zero, add_zero, hK_rpow,
      ENNReal.ofReal_mul hp_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hint_mono :
        (∫⁻ lam in Ioc (0 : ℝ) (2 * C),
          Measure.count {x : V | lam < ‖T f x‖} * ENNReal.ofReal (lam ^ (p.toReal - 1))) ≤
        ∫⁻ lam in Ioc (0 : ℝ) (2 * C),
          ENNReal.ofReal (C ^ q.toReal * lam ^ (p.toReal - q.toReal - 1)) := by
      refine setLIntegral_mono' measurableSet_Ioc fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := hlam.1
      have hw := hweak f lam hlam_pos
      rw [hf1, mul_one] at hw
      calc Measure.count {x : V | lam < ‖T f x‖} * ENNReal.ofReal (lam ^ (p.toReal - 1))
          ≤ ENNReal.ofReal ((C / lam) ^ q.toReal) * ENNReal.ofReal (lam ^ (p.toReal - 1)) :=
            mul_le_mul_of_nonneg_right hw zero_le
        _ = ENNReal.ofReal ((C / lam) ^ q.toReal * lam ^ (p.toReal - 1)) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)).symm
        _ = ENNReal.ofReal (C ^ q.toReal * lam ^ (p.toReal - q.toReal - 1)) := by
            congr 1
            rw [Real.div_rpow hC.le hlam_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hlam_pos.le]
            calc C ^ q.toReal * lam ^ (-q.toReal) * lam ^ (p.toReal - 1)
                = C ^ q.toReal * (lam ^ (-q.toReal) * lam ^ (p.toReal - 1)) := by ring
              _ = C ^ q.toReal * lam ^ (-q.toReal + (p.toReal - 1)) := by
                  rw [← Real.rpow_add hlam_pos]
              _ = C ^ q.toReal * lam ^ (p.toReal - q.toReal - 1) := by ring_nf
    refine hint_mono.trans_eq ?_
    have hint_rpow : IntervalIntegrable
        (fun lam : ℝ ↦ C ^ q.toReal * lam ^ (p.toReal - q.toReal - 1)) volume 0 (2 * C) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_rpow.1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
          exact mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hlam.1.le _)),
      ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hdiff_pos.ne']
  exact lp_extension_of_unit_bound T hK_pos.le h_unit

/-- **Theorem 4.2 (`IsWeakTypeTree` form):** Weak-type $(p, q)$ operators on $V$ ($1 \le q < p <
\infty$) extend to bounded operators $\ell^p(V) \toL[\mathbb{C}] \ell^p(V)$. -/
theorem theorem_strong_lp_of_isWeakTypeTree {V : Type*} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hq1 : 1 ≤ q.toReal) (hqp : q.toReal < p.toReal) (hp_top : p ≠ ∞)
    (T : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ)) (hweak : IsWeakTypeTree p q T) :
    ∃ C : ℝ, 0 < C ∧
      ∃ T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p,
        (∀ (f : lp (fun _ : V ↦ ℂ) p) (x : V), T' f x = T f x) ∧
          ‖T'‖ ≤ 2 ^ ((p.toReal - q.toReal) / p.toReal) * C *
            (p.toReal / (p.toReal - q.toReal)) ^ (1 / p.toReal) := by
  obtain ⟨C, hC, hw⟩ := hweak
  exact ⟨C, hC, theorem_strong_lp_of_weak_type hq1 hqp hp_top T hC hw⟩

private theorem corollary_lp_bounded_of_kernel_memLq_kernel {V : Type*} [DecidableEq V]
    {p q' : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞)
    (hpq : 1 / p.toReal + 1 / q'.toReal = 1) (K : V → V → ℂ)
    (hK : Memℓp (fun z : V × V ↦ K z.1 z.2) q') :
    ∃ T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p,
      ∀ (f : V →₀ ℂ) (x : V), T' (finsuppToLp p f) x = ∑ y ∈ f.support, K x y * f y := by
  let _ : MeasurableSpace V := ⊤
  let _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hp_pos : 0 < p.toReal := by linarith
  have hp_inv_lt : 1 / p.toReal < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hp2
  have hq'_inv_gt : 1 / 2 < 1 / q'.toReal := by linarith
  have hq'_inv_lt : 1 / q'.toReal < 1 := by
    have : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
    linarith
  have hq'_pos : 0 < q'.toReal := by
    by_contra! hle
    have : 1 / q'.toReal ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
    linarith
  have hq'_gt1 : 1 < q'.toReal := by
    rw [div_lt_iff₀ hq'_pos] at hq'_inv_lt
    linarith
  have hq'_top : q' ≠ ∞ := by
    intro hinf; subst hinf; simp at hq'_pos
  have hq'_ge1 : 1 ≤ q' := by
    rw [← ENNReal.ofReal_toReal hq'_top, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq'_gt1.le
  have _ : Fact (1 ≤ q') := ⟨hq'_ge1⟩
  have hpq_conj : Real.HolderConjugate p.toReal q'.toReal :=
    ⟨by simpa [one_div] using hpq, by linarith, by linarith⟩
  have hK_prod_sum : Summable fun z : V × V ↦ ‖K z.1 z.2‖ ^ q'.toReal :=
    (memℓp_gen_iff hq'_pos).1 hK
  let K_lp : lp (fun _ : V × V ↦ ℂ) q' := ⟨fun z ↦ K z.1 z.2, hK⟩
  let K_row (x : V) : lp (fun _ : V ↦ ℂ) q' :=
    ⟨fun y ↦ K x y, (memℓp_gen_iff hq'_pos).2 (hK_prod_sum.prod_factor x)⟩
  have hsum_row (x : V) (f : lp (fun _ : V ↦ ℂ) p) :
      Summable fun y : V ↦ K_row x y * f y := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, mul_comm] using lp.summable_mul hpq_conj f (K_row x)
  let T_lin : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun f x ↦ ∑' y : V, K_row x y * f y
      map_add' := fun f g ↦ funext fun x ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (hsum_row x f).tsum_add (hsum_row x g)
      map_smul' := fun c f ↦ funext fun x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← (hsum_row x f).tsum_mul_left]
        refine tsum_congr fun y ↦ by ring }
  have hK_norm_rpow : ∑' z : V × V, ‖K_lp z‖ ^ q'.toReal = ‖K_lp‖ ^ q'.toReal :=
    (lp.norm_rpow_eq_tsum hq'_pos K_lp).symm
  have hK_row_rpow (x : V) : ∑' y : V, ‖K_row x y‖ ^ q'.toReal = ‖K_row x‖ ^ q'.toReal :=
    (lp.norm_rpow_eq_tsum hq'_pos (K_row x)).symm
  have hpt_q' (f : lp (fun _ : V ↦ ℂ) p) (x : V) :
      ‖T_lin f x‖ ^ q'.toReal ≤ (∑' y : V, ‖K_row x y‖ ^ q'.toReal) * ‖f‖ ^ q'.toReal := by
    have hle : ‖T_lin f x‖ ≤ ‖K_row x‖ * ‖f‖ := by
      dsimp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_tsum_le_tsum_norm (hsum_row x f).norm).trans ?_
      have hmul := lp.tsum_mul_le_mul_norm' hpq_conj f (K_row x)
      rw [mul_comm ‖f‖ ‖K_row x‖] at hmul
      refine (le_of_eq ?_).trans hmul
      refine tsum_congr fun y ↦ ?_
      rw [norm_mul, mul_comm]
    calc ‖T_lin f x‖ ^ q'.toReal
        ≤ (‖K_row x‖ * ‖f‖) ^ q'.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hle hq'_pos.le
      _ = ‖K_row x‖ ^ q'.toReal * ‖f‖ ^ q'.toReal :=
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
      _ = (∑' y : V, ‖K_row x y‖ ^ q'.toReal) * ‖f‖ ^ q'.toReal := by
          rw [hK_row_rpow x]
  let C : ℝ := ‖K_lp‖ + 1
  have hC : 0 < C := by positivity
  have hq'_lt2 : q'.toReal < 2 := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1 / 2) hq'_inv_gt
    simpa using this
  have hweak : ∀ (f : lp (fun _ : V ↦ ℂ) p) (lam : ℝ), 0 < lam →
      Measure.count {x : V | lam < ‖T_lin f x‖} ≤ ENNReal.ofReal ((C * ‖f‖ / lam) ^ q'.toReal) := by
    intro f lam hlam
    have hprod_row : Summable fun x : V ↦ ∑' y : V, ‖K_row x y‖ ^ q'.toReal :=
      ((summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _).mp
        hK_prod_sum).2
    have hsum_f : Summable fun x : V ↦ ‖T_lin f x‖ ^ q'.toReal :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (hpt_q' f)
        (hprod_row.mul_right _)
    have hsum_le : ∑' x : V, ‖T_lin f x‖ ^ q'.toReal ≤ (C * ‖f‖) ^ q'.toReal := by
      calc ∑' x : V, ‖T_lin f x‖ ^ q'.toReal
          ≤ ∑' x : V, ((∑' y : V, ‖K_row x y‖ ^ q'.toReal) * ‖f‖ ^ q'.toReal) :=
            hsum_f.tsum_le_tsum (hpt_q' f) (hprod_row.mul_right _)
        _ = (∑' x : V, ∑' y : V, ‖K_row x y‖ ^ q'.toReal) * ‖f‖ ^ q'.toReal := tsum_mul_right
        _ = (‖K_lp‖ * ‖f‖) ^ q'.toReal := by
            have htsum_eq : (∑' x : V, ∑' y : V, ‖K_row x y‖ ^ q'.toReal) =
                ∑' z : V × V, ‖K_lp z‖ ^ q'.toReal :=
              hK_prod_sum.tsum_prod.symm
            rw [htsum_eq, hK_norm_rpow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        _ ≤ (C * ‖f‖) ^ q'.toReal := by
            refine Real.rpow_le_rpow (by positivity) ?_ hq'_pos.le
            exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
    let S : Set V := {x : V | lam < ‖T_lin f x‖}
    have hmarkov : Measure.count S * ENNReal.ofReal (lam ^ q'.toReal) ≤
        ENNReal.ofReal ((C * ‖f‖) ^ q'.toReal) := by
      have h1 : Measure.count S * ENNReal.ofReal (lam ^ q'.toReal) =
          ∫⁻ _ in S, ENNReal.ofReal (lam ^ q'.toReal) ∂Measure.count := by
        rw [setLIntegral_const, mul_comm]
      have h2 : (∫⁻ _ in S, ENNReal.ofReal (lam ^ q'.toReal) ∂Measure.count) ≤
          ∫⁻ x in S, ENNReal.ofReal (‖T_lin f x‖ ^ q'.toReal) ∂Measure.count := by
        refine setLIntegral_mono' MeasurableSet.of_discrete fun x hx ↦ ?_
        have hxlt : lam < ‖T_lin f x‖ := hx
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlam.le hxlt.le hq'_pos.le)
      have h3 : (∫⁻ x in S, ENNReal.ofReal (‖T_lin f x‖ ^ q'.toReal) ∂Measure.count) ≤
          ∫⁻ x : V, ENNReal.ofReal (‖T_lin f x‖ ^ q'.toReal) ∂Measure.count :=
        setLIntegral_le_lintegral _ _
      rw [h1]
      refine (h2.trans h3).trans ?_
      rw [lintegral_count,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_f]
      exact ENNReal.ofReal_le_ofReal hsum_le
    have hlam_ne : ENNReal.ofReal (lam ^ q'.toReal) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlam _)).ne'
    have hlam_top : ENNReal.ofReal (lam ^ q'.toReal) ≠ ∞ := ENNReal.ofReal_ne_top
    calc Measure.count S
        = (Measure.count S * ENNReal.ofReal (lam ^ q'.toReal)) /
            ENNReal.ofReal (lam ^ q'.toReal) :=
          (ENNReal.mul_div_cancel_right hlam_ne hlam_top).symm
      _ ≤ ENNReal.ofReal ((C * ‖f‖) ^ q'.toReal) / ENNReal.ofReal (lam ^ q'.toReal) :=
          ENNReal.div_le_div_right hmarkov _
      _ = ENNReal.ofReal ((C * ‖f‖ / lam) ^ q'.toReal) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hlam _),
            Real.div_rpow (by positivity) hlam.le]
  obtain ⟨T', hT'_eq, -⟩ := theorem_strong_lp_of_weak_type hq'_gt1.le (by linarith) hp_top
    T_lin hC hweak
  refine ⟨T', fun f x ↦ ?_⟩
  rw [hT'_eq (finsuppToLp p f) x]
  dsimp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, K_row]
  rw [tsum_eq_sum (s := f.support) fun y hy ↦ by
    rw [finsuppToLp_apply, Finsupp.notMem_support_iff.mp hy, mul_zero]]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [finsuppToLp_apply]

/-- **Corollary 4.3:** Let $2 < p < \infty$ with $1/p + 1/q' = 1$. If the integral kernel
$K_\sigma$ lies in $\ell^{q'}(V \times V)$ and $\sigma(x, \cdot)$ is integrable for all $x \in V$,
then $T_\sigma$ extends to a bounded linear operator $\ell^p(V) \toL[\mathbb{C}] \ell^p(V)$. -/
theorem corollary_lp_bounded_of_kernel_memLq {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree) (o : V) {p q' : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p.toReal) (hp_top : p ≠ ∞) (hpq : 1 / p.toReal + 1 / q'.toReal = 1)
    (σ : V → T.TreeBoundary × ℝ → ℂ)
    (hK : Memℓp (fun z : V × V ↦ pseudoDiffKernel T o q σ z.1 z.2) q')
    (hσ : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o)) :
    ∃ T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p,
      RepresentsPseudoDiffOp T o q σ T' := by
  obtain ⟨T', hT'⟩ := corollary_lp_bounded_of_kernel_memLq_kernel hp2 hp_top hpq
    (pseudoDiffKernel T o q σ) hK
  refine ⟨T', fun f x ↦ ?_⟩
  rw [hT' f x, pseudoDiffOp_eq_sum_kernel_of_finsupp T hq hTree o (hσ x) f]

/-- **Theorem 4.4:** Let $T : \ell^p(V) \toₗ[\mathbb{C}] (V \to \mathbb{C})$ be a linear
operator of weak type $(p, q)$ with constant $C > 0$, where $1 \le q$ and $q + 1 < r < \infty$.
Then $T$ induces a bounded linear operator $T' : \ell^p(V) \toL[\mathbb{C}] \ell^r(V)$ with
$$\|T'\| \le C^{\frac{q}{r}} \left(\sum_{k=0}^\infty \frac{(k + 2)^q}{(k + 1)^r} +
(2C)^r\right)^{\frac{1}{r}}.$$ -/
theorem theorem_strong_lr_of_weak_type {V : Type*} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hq1 : 1 ≤ q.toReal) (hqr : q.toReal + 1 < r.toReal) (hr_top : r ≠ ∞)
    (T : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ)) {C : ℝ} (hC : 0 < C)
    (hweak : let _ : MeasurableSpace V := ⊤
      ∀ (f : lp (fun _ : V ↦ ℂ) p) (lam : ℝ), 0 < lam →
        Measure.count {x : V | lam < ‖T f x‖} ≤ ENNReal.ofReal ((C * ‖f‖ / lam) ^ q.toReal)) :
    ∃ T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) r,
      (∀ (f : lp (fun _ : V ↦ ℂ) p) (x : V), T' f x = T f x) ∧
        ‖T'‖ ≤ C ^ (q.toReal / r.toReal) *
          ((∑' k : ℕ, ((k + 2 : ℝ) ^ q.toReal) / ((k + 1 : ℝ) ^ r.toReal)) +
            (2 * C) ^ r.toReal) ^ (1 / r.toReal) := by
  let _ : MeasurableSpace V := ⊤
  let _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq1
  have hdiff_gt1 : 1 < r.toReal - q.toReal := by linarith
  let term : ℕ → ℝ := fun k ↦ ((k + 2 : ℝ) ^ q.toReal) / ((k + 1 : ℝ) ^ r.toReal)
  have hterm_nonneg (k : ℕ) : 0 ≤ term k := by
    dsimp only [term]; positivity
  have hterm_sum : Summable term := by
    have hp_sum :
        Summable fun k : ℕ ↦ 2 ^ q.toReal * (((k + 1 : ℕ) : ℝ) ^ (r.toReal - q.toReal))⁻¹ :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow_inv.mpr hdiff_gt1)).mul_left _
    refine Summable.of_nonneg_of_le hterm_nonneg (fun k ↦ ?_) hp_sum
    dsimp only [term]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnum : ((k + 2 : ℝ) ^ q.toReal) ≤ 2 ^ q.toReal * ((k + 1 : ℝ) ^ q.toReal) := by
      rw [← Real.mul_rpow zero_le_two hk1.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hq_pos.le
    calc ((k + 2 : ℝ) ^ q.toReal) / ((k + 1 : ℝ) ^ r.toReal)
        ≤ (2 ^ q.toReal * ((k + 1 : ℝ) ^ q.toReal)) / ((k + 1 : ℝ) ^ r.toReal) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hk1.le _)
      _ = 2 ^ q.toReal * (((k + 1 : ℝ) ^ q.toReal) * ((k + 1 : ℝ) ^ (-r.toReal))) := by
          rw [Real.rpow_neg hk1.le, div_eq_mul_inv]; ring
      _ = 2 ^ q.toReal * ((k + 1 : ℝ) ^ (-(r.toReal - q.toReal))) := by
          rw [← Real.rpow_add hk1]; ring_nf
      _ = 2 ^ q.toReal * (((k + 1 : ℕ) : ℝ) ^ (r.toReal - q.toReal))⁻¹ := by
          rw [Real.rpow_neg hk1.le]; push_cast; rfl
  let K : ℝ :=
    C ^ (q.toReal / r.toReal) * ((∑' k : ℕ, term k) + (2 * C) ^ r.toReal) ^ (1 / r.toReal)
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K]
    have hs_nn : 0 ≤ ∑' k : ℕ, term k := tsum_nonneg hterm_nonneg
    positivity
  have hK_rpow : K ^ r.toReal = C ^ q.toReal * ((∑' k : ℕ, term k) + (2 * C) ^ r.toReal) := by
    dsimp only [K]
    have hs_nn : 0 ≤ ∑' k : ℕ, term k := tsum_nonneg hterm_nonneg
    rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hC.le, div_mul_cancel₀ _ hr_pos.ne',
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have h_unit (f : lp (fun _ : V ↦ ℂ) p) (hf1 : ‖f‖ = 1) :
      ∃ (hf : Memℓp (T f) r), ‖(⟨T f, hf⟩ : lp (fun _ : V ↦ ℂ) r)‖ ≤ K := by
    refine memℓp_of_lintegral_ofReal_le hr0 hr_top hK_nonneg ?_
    have hbd_all (x : V) : ‖T f x‖ ≤ 2 * C := by
      by_contra! hgt
      have hlt1 : Measure.count {y : V | 2 * C < ‖T f y‖} < 1 := by
        refine (hweak f (2 * C) (by positivity)).trans_lt ?_
        rw [hf1, mul_one, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
          (Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).2 (by linarith)) hq_pos)
      have hemp := count_eq_zero_of_lt_one hlt1
      have hmem : x ∈ {y : V | 2 * C < ‖T f y‖} := hgt
      rw [Measure.count_eq_zero_iff.mp hemp] at hmem
      exact hmem
    let Z : Set V := {x : V | T f x = 0}
    let B : Set V := {x : V | 1 < ‖T f x‖ ∧ ‖T f x‖ ≤ 2 * C}
    let A : ℕ → Set V := fun k ↦
      {x : V | (1 : ℝ) / (k + 2 : ℝ) < ‖T f x‖ ∧ ‖T f x‖ ≤ (1 : ℝ) / (k + 1 : ℝ)}
    have hdisj_A : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have h1 : (1 : ℝ) / (i + 2 : ℝ) < (1 : ℝ) / (j + 1 : ℝ) := hxi.1.trans_le hxj.2
      have h2 : (1 : ℝ) / (j + 2 : ℝ) < (1 : ℝ) / (i + 1 : ℝ) := hxj.1.trans_le hxi.2
      rw [one_div_lt_one_div (by positivity) (by positivity)] at h1 h2
      have : i = j := by
        have hi : (j : ℝ) + 1 < (i : ℝ) + 2 := h1
        have hj : (i : ℝ) + 1 < (j : ℝ) + 2 := h2
        have hi' : j + 1 < i + 2 := by exact_mod_cast hi
        have hj' : i + 1 < j + 2 := by exact_mod_cast hj
        omega
      exact hij this
    have huniv : (Set.univ : Set V) = Z ∪ (B ∪ ⋃ k : ℕ, A k) := by
      ext x
      simp only [mem_univ, mem_union, mem_iUnion, true_iff]
      by_cases hx0 : T f x = 0
      · exact Or.inl hx0
      · right
        have hpos : 0 < ‖T f x‖ := norm_pos_iff.mpr hx0
        by_cases hgt1 : 1 < ‖T f x‖
        · exact Or.inl ⟨hgt1, hbd_all x⟩
        · right
          have hle1 : ‖T f x‖ ≤ 1 := not_lt.mp hgt1
          let m := ⌊‖T f x‖⁻¹⌋₊
          have hm1 : 1 ≤ m := Nat.le_floor (by simpa using (one_le_inv₀ hpos).2 hle1)
          refine ⟨m - 1, ?_, ?_⟩
          · have hk2 : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
              rw [Nat.cast_sub hm1]; push_cast; ring
            rw [hk2, div_lt_iff₀ (by positivity)]
            have hlt : ‖T f x‖⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
            calc 1 = ‖T f x‖ * ‖T f x‖⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
              _ < ‖T f x‖ * ((m : ℝ) + 1) := mul_lt_mul_of_pos_left hlt hpos
          · have hk1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              rw [Nat.cast_sub hm1]; push_cast; ring
            rw [hk1, le_div_iff₀ (by positivity)]
            have hle : (m : ℝ) ≤ ‖T f x‖⁻¹ := Nat.floor_le (by positivity)
            calc ‖T f x‖ * (m : ℝ) ≤ ‖T f x‖ * ‖T f x‖⁻¹ := mul_le_mul_of_nonneg_left hle hpos.le
              _ = 1 := mul_inv_cancel₀ hpos.ne'
    have hdisj_ZB : Disjoint Z (B ∪ ⋃ k : ℕ, A k) := by
      rw [Set.disjoint_left]
      rintro x hxZ (hxB | hxU)
      · have h0 : ‖T f x‖ = 0 := norm_eq_zero.mpr hxZ
        linarith [hxB.1]
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
        have h0 : ‖T f x‖ = 0 := norm_eq_zero.mpr hxZ
        have h1 : (1 : ℝ) / (k + 2 : ℝ) < ‖T f x‖ := hxk.1
        linarith [show (0 : ℝ) < 1 / (k + 2 : ℝ) by positivity]
    have hdisj_BU : Disjoint B (⋃ k : ℕ, A k) := by
      rw [Set.disjoint_left]
      intro x hxB hxU
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
      have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ k by positivity]) (by positivity)
      linarith [hxB.1, hxk.2]
    have hZ_int : (∫⁻ x in Z, ENNReal.ofReal (‖T f x‖ ^ r.toReal) ∂Measure.count) = 0 := by
      refine setLIntegral_eq_zero MeasurableSet.of_discrete fun x hx ↦ ?_
      have hx0 : T f x = 0 := hx
      simp [hx0, Real.zero_rpow hr_pos.ne']
    have hB_count : Measure.count B ≤ ENNReal.ofReal (C ^ q.toReal) := by
      have hB_sub : B ⊆ {x : V | 1 < ‖T f x‖} := fun x hx ↦ hx.1
      refine (measure_mono hB_sub).trans ?_
      have hw := hweak f 1 zero_lt_one
      rw [hf1, mul_one, div_one] at hw
      exact hw
    have hB_int : (∫⁻ x in B, ENNReal.ofReal (‖T f x‖ ^ r.toReal) ∂Measure.count) ≤
        ENNReal.ofReal (C ^ q.toReal * (2 * C) ^ r.toReal) := by
      calc (∫⁻ x in B, ENNReal.ofReal (‖T f x‖ ^ r.toReal) ∂Measure.count)
          ≤ ∫⁻ _ in B, ENNReal.ofReal ((2 * C) ^ r.toReal) ∂Measure.count := by
            refine setLIntegral_mono' MeasurableSet.of_discrete fun x hx ↦ ?_
            have hxB : 1 < ‖T f x‖ ∧ ‖T f x‖ ≤ 2 * C := hx
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxB.2 hr_pos.le)
        _ = ENNReal.ofReal ((2 * C) ^ r.toReal) * Measure.count B := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ENNReal.ofReal ((2 * C) ^ r.toReal) * ENNReal.ofReal (C ^ q.toReal) :=
            mul_le_mul_of_nonneg_left hB_count zero_le
        _ = ENNReal.ofReal (C ^ q.toReal * (2 * C) ^ r.toReal) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_comm]
    have hA_count (k : ℕ) : Measure.count (A k) ≤
        ENNReal.ofReal (C ^ q.toReal * (k + 2 : ℝ) ^ q.toReal) := by
      have hA_sub : A k ⊆ {x : V | (1 : ℝ) / (k + 2 : ℝ) < ‖T f x‖} := fun x hx ↦ hx.1
      refine (measure_mono hA_sub).trans ?_
      have hw := hweak f ((1 : ℝ) / (k + 2 : ℝ)) (by positivity)
      rw [hf1, mul_one, div_div_eq_mul_div, div_one, Real.mul_rpow hC.le (by positivity)] at hw
      exact hw
    have hA_int (k : ℕ) : (∫⁻ x in A k, ENNReal.ofReal (‖T f x‖ ^ r.toReal) ∂Measure.count) ≤
        ENNReal.ofReal (C ^ q.toReal * term k) := by
      calc (∫⁻ x in A k, ENNReal.ofReal (‖T f x‖ ^ r.toReal) ∂Measure.count)
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (((1 : ℝ) / (k + 1 : ℝ)) ^ r.toReal) ∂Measure.count := by
            refine setLIntegral_mono' MeasurableSet.of_discrete fun x hx ↦ ?_
            have hxA : (1 : ℝ) / (k + 2 : ℝ) < ‖T f x‖ ∧ ‖T f x‖ ≤ (1 : ℝ) / (k + 1 : ℝ) := hx
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxA.2 hr_pos.le)
        _ = ENNReal.ofReal (((1 : ℝ) / (k + 1 : ℝ)) ^ r.toReal) * Measure.count (A k) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ENNReal.ofReal (((1 : ℝ) / (k + 1 : ℝ)) ^ r.toReal) *
              ENNReal.ofReal (C ^ q.toReal * (k + 2 : ℝ) ^ q.toReal) :=
            mul_le_mul_of_nonneg_left (hA_count k) zero_le
        _ = ENNReal.ofReal (C ^ q.toReal * term k) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
            congr 1
            dsimp only [term]
            rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
            ring
    have hU_int : (∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (‖T f x‖ ^ r.toReal) ∂Measure.count) ≤
        ENNReal.ofReal (C ^ q.toReal * ∑' k : ℕ, term k) := by
      rw [lintegral_iUnion (fun _ ↦ MeasurableSet.of_discrete) hdisj_A]
      calc ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖T f x‖ ^ r.toReal) ∂Measure.count
          ≤ ∑' k : ℕ, ENNReal.ofReal (C ^ q.toReal * term k) :=
            tsum_le_tsum hA_int
        _ = ENNReal.ofReal (∑' k : ℕ, C ^ q.toReal * term k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg hC.le _)
              (hterm_nonneg k)) (hterm_sum.mul_left _)).symm
        _ = ENNReal.ofReal (C ^ q.toReal * ∑' k : ℕ, term k) := by rw [tsum_mul_left]
    rw [← setLIntegral_univ, huniv,
      lintegral_union (MeasurableSet.of_discrete.union
        (MeasurableSet.iUnion fun _ ↦ MeasurableSet.of_discrete)) hdisj_ZB,
      lintegral_union (MeasurableSet.iUnion fun _ ↦ MeasurableSet.of_discrete) hdisj_BU,
      hZ_int, zero_add, hK_rpow, mul_add,
      ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hC.le _) (tsum_nonneg hterm_nonneg))
        (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (by positivity) _)),
      add_comm (ENNReal.ofReal (C ^ q.toReal * ∑' k : ℕ, term k))]
    exact add_le_add hB_int hU_int
  exact lp_extension_of_unit_bound T hK_nonneg h_unit

/-- **Theorem 4.4 (`IsWeakTypeTree` form):** Weak-type $(p, q)$ operators on $V$ ($1 \le q$,
$q + 1 < r < \infty$) extend to bounded operators $\ell^p(V) \toL[\mathbb{C}] \ell^r(V)$. -/
theorem theorem_strong_lr_of_isWeakTypeTree {V : Type*} {p q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] (hq1 : 1 ≤ q.toReal) (hqr : q.toReal + 1 < r.toReal) (hr_top : r ≠ ∞)
    (T : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ)) (hweak : IsWeakTypeTree p q T) :
    ∃ C : ℝ, 0 < C ∧
      ∃ T' : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) r,
        (∀ (f : lp (fun _ : V ↦ ℂ) p) (x : V), T' f x = T f x) ∧
          ‖T'‖ ≤ C ^ (q.toReal / r.toReal) *
            ((∑' k : ℕ, ((k + 2 : ℝ) ^ q.toReal) / ((k + 1 : ℝ) ^ r.toReal)) +
              (2 * C) ^ r.toReal) ^ (1 / r.toReal) := by
  obtain ⟨C, hC, hw⟩ := hweak
  exact ⟨C, hC, theorem_strong_lr_of_weak_type hq1 hqr hr_top T hC hw⟩

end Papers.arxiv_2111_11685

end
