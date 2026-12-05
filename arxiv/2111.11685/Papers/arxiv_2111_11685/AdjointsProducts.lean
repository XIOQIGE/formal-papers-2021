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

public import Papers.arxiv_2111_11685.Nuclearity
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Adjoints and Products of Nuclear Pseudo-Differential Operators on Homogeneous Trees

Formalizes Subsections 5.1 (Adjoints) and 5.2 (Products) of Shyam Swarup Mondal,
*Boundedness and Nuclearity of pseudo-differential operators on Homogeneous Trees*
(`arXiv:2111.11685v1`, lines 716–895):

* **Theorem 5.5**: Banach dual nuclearity (`theorem_nuclear_dualMap_nuclear`)
  for $1 \le p_1, p_2 \le \infty$, and sesquilinear adjoint nuclearity and $L^2(\Omega \times
  \mathbb{R}, \nu_o \otimes \mu)$ symbol expansion (`theorem_nuclear_adjoint_symbol`) for
  $1 \le p_1 < \infty$, $1 \le p_2 \le 2$.
* **Corollary 5.6**: Series self-adjointness criterion on $\ell^2(\mathfrak{X})$
  (`corollary_nuclear_selfAdjoint_iff_series`).
* **Theorem 5.7 & Corollary 5.8**: Integral adjoint symbol formula
  (`theorem_nuclear_adjoint_integral_formula`) and integral self-adjointness criterion
  (`corollary_nuclear_selfAdjoint_iff_integral`).
* **Theorem 5.9, Corollary 5.10 & Corollary 5.11**: Left/right ideal nuclearity
  (`theorem_comp_nuclear_left_nuclear`, `corollary_comp_nuclear_right_nuclear`), product symbol
  formulas (`theorem_product_nuclear_bounded_symbol`, `corollary_product_bounded_nuclear_symbol`),
  and repaired normality criterion (`corollary_nuclear_normal_iff`).

## Source correspondence

* Subsection 5.1 (`lines 716–831`): `helgasonTransformL2`, `helgasonInverse`, `seqAdjoint`,
  `adjointSeriesSymbol`, `theorem_nuclear_dualMap_nuclear`, `theorem_nuclear_adjoint_symbol`,
  `corollary_nuclear_selfAdjoint_iff_series`, `adjointIntegralSymbol`,
  `theorem_nuclear_adjoint_integral_formula`, `corollary_nuclear_selfAdjoint_iff_integral`.
* Subsection 5.2 (`lines 833–895`): `productSymbol`, `theorem_comp_nuclear_left_nuclear`,
  `theorem_product_nuclear_bounded_symbol`, `corollary_comp_nuclear_right_nuclear`,
  `corollary_product_bounded_nuclear_symbol`, `corollary_nuclear_normal_iff`.

## Formalization Notes

* Theorem 5.5 (`main.tex:720–729`): restricts symbol expansion to $1 \le p_1 < \infty$,
  $1 \le p_2 \le 2$; repairs `\|h_k\|` typo for `\|f_k\|` (also in Corollary 5.6, line 782).
* Theorem 5.7 (`main.tex:790–795`): a.e. equality with the unguarded pointwise vertex sum at
  line 793 requires exponential weighted summability $\sum'_x \|A(\delta_y)(x)\| q^{d(o, x)/2}
  < \infty$ (the $L^2$ vertex series converges unconditionally for all bounded operators on
  $\ell^2(\mathfrak{X})$).
* Theorem 5.9 & Corollary 5.10 (`main.tex:836–890`): ideal nuclearity holds for $1 \le p \le \infty$
  while the product symbol formula holds at $p = 2$ (and fails for $p > 2$ and $1 \le p < 2$);
  repairs $T_\tau$ typo for $T_\eta$ at line 887.
* Corollary 5.11 (`main.tex:891–894`): repairs duplicate LHS/RHS typo at line 893 by equating the
  product symbols of $A^\dagger \circL A$ and $A \circL A^\dagger$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2111_11685

/-! ### Sequence Space Embeddings, Conjugation, and $L^2$-Helgason Transform -/

/-- Canonical contractive inclusion $\ell^p(V) \hookrightarrow \ell^2(V)$ for $1 \le p \le 2$. -/
@[expose] def lpToL2 {V : Type*} {p : ℝ≥0∞} (hp2 : p ≤ 2)
    (f : lp (fun _ : V ↦ ℂ) p) : lp (fun _ : V ↦ ℂ) 2 :=
  lp.linearMapOfLE ℂ (fun _ : V ↦ ℂ) hp2 f

theorem lpToL2_apply {V : Type*} {p : ℝ≥0∞} (hp2 : p ≤ 2)
    (f : lp (fun _ : V ↦ ℂ) p) (x : V) : lpToL2 hp2 f x = f x := rfl

theorem norm_lpToL2_le {V : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (f : lp (fun _ : V ↦ ℂ) p) : ‖lpToL2 hp2 f‖ ≤ ‖f‖ :=
  norm_lpOfLeTwo_le hp2 f

private abbrev conjLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Φ : MeasureTheory.Lp ℂ 2 μ) : MeasureTheory.Lp ℂ 2 μ :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (p := 2) (μ := μ)) Φ

private theorem conjLp2_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Φ : MeasureTheory.Lp ℂ 2 μ) :
    ((conjLp2 Φ : MeasureTheory.Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
      fun p ↦ starRingEnd ℂ ((Φ : α → ℂ) p) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp (p := 2) (μ := μ) Φ

private theorem norm_conjLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Φ : MeasureTheory.Lp ℂ 2 μ) : ‖conjLp2 Φ‖ = ‖Φ‖ := by
  have hle (Ψ : MeasureTheory.Lp ℂ 2 μ) : ‖conjLp2 Ψ‖ ≤ ‖Ψ‖ :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).norm_compLp_le (p := 2) (μ := μ) Ψ).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun z ↦ by rw [one_mul]; exact (Complex.norm_conj z).le))
  have h2 : conjLp2 (conjLp2 Φ) = Φ := by
    ext1; filter_upwards [conjLp2_coeFn (conjLp2 Φ), conjLp2_coeFn Φ] with p h1 h2; simp [h1, h2]
  exact le_antisymm (hle Φ) (by simpa [h2] using hle (conjLp2 Φ))

/-- The unitary $L^2$-extended Helgason–Fourier transform
$\mathcal{H} : \ell^2(V) \to L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$, extending
$(\mathcal{H}f)(\omega, s) = \sum_{y \in V} f(y) q^{(\frac{1}{2} + i s) h_\omega(y)}$
from finitely supported functions by Plancherel's theorem. -/
@[expose] def helgasonTransformL2 {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (p := 2) (μ := treePhaseMeasure T q o))
    (T.helgasonEquiv hq hTree hReg o (star f))

theorem helgasonTransformL2_def {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    helgasonTransformL2 T hq hTree hReg o f =
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (p := 2) (μ := treePhaseMeasure T q o))
        (T.helgasonEquiv hq hTree hReg o (star f)) := rfl

theorem norm_helgasonTransformL2 {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖helgasonTransformL2 T hq hTree hReg o f‖ = ‖f‖ := by
  have h1 : ‖helgasonTransformL2 T hq hTree hReg o f‖ =
      ‖T.helgasonEquiv hq hTree hReg o (star f)‖ := by
    rw [helgasonTransformL2_def]; exact norm_conjLp2 (T.helgasonEquiv hq hTree hReg o (star f))
  rw [h1, T.norm_helgasonEquiv, norm_star]

theorem helgasonTransformL2_conj_ae_eq_helgasonEquiv {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    (fun p : T.TreeBoundary × ℝ ↦
      starRingEnd ℂ ((helgasonTransformL2 T hq hTree hReg o (star f) :
        T.TreeBoundary × ℝ → ℂ) p)) =ᵐ[treePhaseMeasure T q o]
      ((T.helgasonEquiv hq hTree hReg o f :
        MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) := by
  have hae : ((helgasonTransformL2 T hq hTree hReg o (star f) :
      MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
        treePhaseMeasure T q o]
      fun p ↦ starRingEnd ℂ ((T.helgasonEquiv hq hTree hReg o f :
        MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) p) := by
    rw [helgasonTransformL2_def, star_star f]
    exact conjLp2_coeFn (T.helgasonEquiv hq hTree hReg o f)
  filter_upwards [hae] with p hp; rw [hp, starRingEnd_self_apply]

theorem helgasonTransformL2_apply_ae_of_finsupp {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : V →₀ ℂ) :
    ((helgasonTransformL2 T hq hTree hReg o (finsuppToLp 2 f) :
        MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
      treePhaseMeasure T q o]
      fun p ↦ treeHelgasonTransform T q o f p.1 p.2 := by
  let fstar : V →₀ ℂ := f.mapRange (starRingEnd ℂ) (map_zero _)
  have hae1 : ((helgasonTransformL2 T hq hTree hReg o (finsuppToLp 2 f) :
      MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
        treePhaseMeasure T q o]
      fun p ↦ starRingEnd ℂ ((T.helgasonEquiv hq hTree hReg o (star (finsuppToLp 2 f)) :
        T.TreeBoundary × ℝ → ℂ) p) := by
    rw [helgasonTransformL2_def]
    exact conjLp2_coeFn (T.helgasonEquiv hq hTree hReg o (star (finsuppToLp 2 f)))
  have hae2 : ((T.helgasonEquiv hq hTree hReg o (star (finsuppToLp 2 f)) :
      MeasureTheory.Lp ℂ 2 ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) :
        T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o]
      fun p ↦ T.helgasonTransform q o fstar (-p.2) p.1 :=
    T.helgasonEquiv_apply_ae_of_finsupp hq hTree hReg o fstar
      (star (finsuppToLp 2 f)) (fun x ↦ by simp [fstar, lp.star_apply])
  filter_upwards [hae1, hae2] with p hp1 hp2
  rw [hp1, hp2, T.helgasonTransform_def, treeHelgasonTransform_def, T.helgasonTransform_def,
    ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
  refine tsum_congr fun y ↦ ?_
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [fstar, Finsupp.mapRange_apply, Complex.conjCLE_apply, map_mul, starRingEnd_self_apply]
  congr 1; rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_conj]
  congr 1
  have hlog : starRingEnd ℂ (Complex.log (q : ℂ)) = Complex.log (q : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q), Complex.conj_ofReal]
  have hint : starRingEnd ℂ ((T.treeBusemann o p.1 y : ℤ) : ℂ) = (T.treeBusemann o p.1 y : ℂ) := by
    rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
  have hre : starRingEnd ℂ (-((p.2 : ℝ) : ℂ)) = (-((p.2 : ℝ) : ℂ)) := by
    rw [map_neg, Complex.conj_ofReal]
  simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I, hre, hlog, hint]; ring

theorem integral_helgasonKernel_mul_helgasonTransformL2 {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    ∫ p, T.helgasonKernel q o x p *
      (helgasonTransformL2 T hq hTree hReg o f : T.TreeBoundary × ℝ → ℂ) p
      ∂(treePhaseMeasure T q o) = f x := by
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hsymm : starRingEnd ℂ (f x) =
      ∫ p, starRingEnd ℂ (T.helgasonKernel q o x p) *
        ((T.helgasonEquiv hq hTree hReg o (star f) :
          MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) p
        ∂(treePhaseMeasure T q o) := by
    have h := T.helgasonEquiv_symm_apply hq hTree hReg o
      (T.helgasonEquiv hq hTree hReg o (star f)) x
    rw [LinearIsometryEquiv.symm_apply_apply, lp.star_apply, ← starRingEnd_apply] at h; exact h
  have hconj := congrArg (starRingEnd ℂ) hsymm
  rw [starRingEnd_self_apply, ← integral_conj] at hconj
  refine (integral_congr_ae ?_).trans hconj.symm
  have hae : ((helgasonTransformL2 T hq hTree hReg o f :
      MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
        treePhaseMeasure T q o]
      fun p ↦ starRingEnd ℂ ((T.helgasonEquiv hq hTree hReg o (star f) :
        T.TreeBoundary × ℝ → ℂ) p) := by
    rw [helgasonTransformL2_def]; exact conjLp2_coeFn (T.helgasonEquiv hq hTree hReg o (star f))
  filter_upwards [hae] with p hp; rw [hp, map_mul, starRingEnd_self_apply]

/-- Inverse Helgason–Fourier integral
$(\mathcal{H}^{-1} F)(x) = \int_{\Omega \times \mathbb{R}} q^{(\frac{1}{2} - i s) h_\omega(x)}
F(\omega, s)\, d(\nu_o \otimes \mu)(\omega, s)$. -/
@[expose] def helgasonInverse {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (F : T.TreeBoundary × ℝ → ℂ) (x : V) : ℂ :=
  ∫ p, T.helgasonKernel q o x p * F p ∂(treePhaseMeasure T q o)

theorem helgasonInverse_def {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (F : T.TreeBoundary × ℝ → ℂ) (x : V) :
    helgasonInverse T o q F x =
      ∫ p, T.helgasonKernel q o x p * F p ∂(treePhaseMeasure T q o) := rfl

theorem star_helgasonInverse_conjugateSymbolKernel {V : Type*} (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ) (x y : V) :
    starRingEnd ℂ (helgasonInverse T o q (conjugateSymbolKernel T o q σ x) y) =
      pseudoDiffKernel T o q σ x y := by
  rw [helgasonInverse_def, ← pseudoDiffKernel_eq_conj_integral_conjugateSymbolKernel T hq o σ x y]

/-! ### Reusable $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ Series Convergence Helpers -/

private theorem countable_of_isRegularOfDegree {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) : Countable V :=
  (T.exists_iso_regularTreeBranchGraph hTree hReg o).elim fun φ _ ↦ φ.symm.injective.countable

private theorem norm_inv_helgasonKernel_le {V : Type*} (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (o x : V) (p : T.TreeBoundary × ℝ) :
    ‖(T.helgasonKernel q o x p)⁻¹‖ ≤ (q : ℝ) ^ ((T.dist o x : ℝ) / 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [norm_inv, T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'),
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

private theorem integrable_inv_helgasonKernel_mul_lp2 {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) {q : ℕ} (hq : 1 ≤ q) (o x : V)
    [IsFiniteMeasure (treePhaseMeasure T q o)]
    (Φ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) :
    Integrable (fun p : T.TreeBoundary × ℝ ↦
      (T.helgasonKernel q o x p)⁻¹ * (Φ : T.TreeBoundary × ℝ → ℂ) p)
      (treePhaseMeasure T q o) :=
  ((Lp.memLp Φ).integrable one_le_two).bdd_mul
    (T.measurable_helgasonKernel hTree q o x).inv.aestronglyMeasurable
    (ae_of_all _ (norm_inv_helgasonKernel_le T hq o x))

private theorem helgasonKernel_ne_zero {V : Type*} (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (o x : V) (p : T.TreeBoundary × ℝ) :
    T.helgasonKernel q o x p ≠ 0 := by
  rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
  exact Complex.exp_ne_zero _

private abbrev kernelLp {V : Type*} (T : SimpleGraph V) (q : ℕ) (o x : V) :
    MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := T.helgasonKernelLp q o x

private theorem helgasonKernelLp_coeFn {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o y : V) :
    ((kernelLp T q o y : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o]
      T.helgasonKernel q o y) := by
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hmem : MemLp (T.helgasonKernel q o y) 2
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
    rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def]
    exact MemLp.of_bound (T.measurable_helgasonKernel hTree q o y).aestronglyMeasurable
      ((q : ℝ) ^ ((T.dist o y : ℝ) / 2)) (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o y))
  have hd : T.helgasonKernelLp q o y = MemLp.toLp (T.helgasonKernel q o y) hmem := by
    rw [T.helgasonKernelLp_def]; split_ifs; rfl
  change ((T.helgasonKernelLp q o y :
      MeasureTheory.Lp ℂ 2 ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q))) :
      T.TreeBoundary × ℝ → ℂ) =ᵐ[(T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)]
    T.helgasonKernel q o y
  rw [hd]; exact hmem.coeFn_toLp

private theorem inner_helgasonKernelLp_eq_integral {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o y : V)
    (Φ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) :
    ⟪kernelLp T q o y, Φ⟫_ℂ =
      ∫ p : T.TreeBoundary × ℝ, helgasonConjKernel T q o y p *
        (Φ : T.TreeBoundary × ℝ → ℂ) p ∂(treePhaseMeasure T q o) := by
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [helgasonKernelLp_coeFn T hq hTree hReg o y] with p hp
  rw [hp, RCLike.inner_apply, mul_comm, star_helgasonKernel_eq T (by omega) o y p]

private theorem inner_helgasonKernelLp_smul_conj_helgasonTransformL2 {V : Type*}
    (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q)
    (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1)) (o y : V)
    (c : ℂ) (f : lp (fun _ : V ↦ ℂ) 2) :
    ⟪kernelLp T q o y, c • conjLp2 (helgasonTransformL2 T hq hTree hReg o f)⟫_ℂ =
      c * starRingEnd ℂ (f y) := by
  rw [inner_helgasonKernelLp_eq_integral T hq hTree hReg o y]
  have hcongr : (∫ p : T.TreeBoundary × ℝ, helgasonConjKernel T q o y p *
        ((c • conjLp2 (helgasonTransformL2 T hq hTree hReg o f) :
          MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) p
      ∂(treePhaseMeasure T q o)) =
      c * starRingEnd ℂ (∫ p : T.TreeBoundary × ℝ, T.helgasonKernel q o y p *
          (helgasonTransformL2 T hq hTree hReg o f : T.TreeBoundary × ℝ → ℂ) p
        ∂(treePhaseMeasure T q o)) := by
    rw [← integral_conj, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (conjLp2 (helgasonTransformL2 T hq hTree hReg o f)),
      conjLp2_coeFn (helgasonTransformL2 T hq hTree hReg o f)] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, map_mul,
      ← star_helgasonKernel_eq T (Nat.one_le_of_lt hq) o y p]; ring
  rw [hcongr, integral_helgasonKernel_mul_helgasonTransformL2 T hq hTree hReg o f y]

private theorem ae_eq_of_integral_helgasonConjKernel_mul_eq_zero {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {F : T.TreeBoundary × ℝ → ℂ} (hF : Integrable F (treePhaseMeasure T q o))
    (horth : ∀ y : V, ∫ p : T.TreeBoundary × ℝ,
      helgasonConjKernel T q o y p * F p ∂(treePhaseMeasure T q o) = 0) :
    F =ᵐ[treePhaseMeasure T q o] 0 := by
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hconj_int : Integrable (fun p : T.TreeBoundary × ℝ ↦ starRingEnd ℂ (F p))
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
    rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hF
  have horth_conj : ∀ y : V, ∫ p : T.TreeBoundary × ℝ,
      starRingEnd ℂ (F p) * T.helgasonKernel q o y p
      ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) = 0 := fun y ↦ by
    have h1 := congrArg (starRingEnd ℂ) (horth y)
    rw [map_zero, ← integral_conj, treePhaseMeasure_def, treePlancherelMeasure_def] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [map_mul, star_helgasonConjKernel_eq T (Nat.one_le_of_lt hq) o y p, mul_comm])
  have hae := T.eq_zero_ae_of_integral_helgasonKernel_eq_zero hq hTree hReg o hconj_int horth_conj
  rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def] at hae
  filter_upwards [hae] with p hp; exact star_eq_zero.mp (by simpa using hp)

private theorem lp2_eq_of_inner_kernelLp_eq {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {Φ Ψ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)}
    (hinner : ∀ y : V, ⟪kernelLp T q o y, Φ⟫_ℂ = ⟪kernelLp T q o y, Ψ⟫_ℂ) : Φ = Ψ := by
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hae : ((Φ - Ψ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) :
      T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o] 0 :=
    ae_eq_of_integral_helgasonConjKernel_mul_eq_zero T hq hTree hReg o
      ((Lp.memLp (Φ - Ψ)).integrable one_le_two) fun y ↦ by
        rw [← inner_helgasonKernelLp_eq_integral T hq hTree hReg o y (Φ - Ψ), inner_sub_right,
          hinner y, sub_self]
  ext1; filter_upwards [hae, Lp.coeFn_sub Φ Ψ] with p hp hsub
  rw [hsub, Pi.sub_apply] at hp; exact sub_eq_zero.mp hp

private theorem lp2_tsum_ae_and_inner {ι V : Type*} [Countable ι] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    (u : ι → MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o))
    (hu : Summable fun i : ι ↦ ‖u i‖) :
    let U : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := ∑' i : ι, u i
    (∀ᵐ p ∂(treePhaseMeasure T q o),
      Summable fun i : ι ↦ (u i : T.TreeBoundary × ℝ → ℂ) p) ∧
    ((U : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o]
      fun p ↦ ∑' i : ι, (u i : T.TreeBoundary × ℝ → ℂ) p) ∧
    (∀ ψ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o),
      ⟪ψ, U⟫_ℂ = ∑' i : ι, ⟪ψ, u i⟫_ℂ) := by
  intro U
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hsum : Summable u := Summable.of_norm hu
  obtain ⟨h1, h2⟩ := ae_summable_and_eq_tsum_of_summable_norm hu hsum.hasSum
  exact ⟨h1, h2, fun ψ ↦
    (hsum.hasSum.map (innerSL ℂ ψ) (ContinuousLinearMap.continuous _)).tsum_eq.symm⟩

private theorem inner_kernelLp_tsum_conj_helgasonTransformL2 {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o y : V)
    (c : ℕ → ℂ) (f : ℕ → lp (fun _ : V ↦ ℂ) 2) (hcf : Summable fun k : ℕ ↦ ‖c k‖ * ‖f k‖) :
    ⟪kernelLp T q o y,
      ∑' k : ℕ, c k • conjLp2 (helgasonTransformL2 T hq hTree hReg o (f k))⟫_ℂ =
      ∑' k : ℕ, c k * starRingEnd ℂ (f k y) := by
  obtain ⟨_, _, hinner⟩ := lp2_tsum_ae_and_inner T hq hTree hReg o
    (fun k : ℕ ↦ c k • conjLp2 (helgasonTransformL2 T hq hTree hReg o (f k)))
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_smul, norm_conjLp2, norm_helgasonTransformL2]) hcf)
  rw [hinner (kernelLp T q o y)]
  exact tsum_congr fun k ↦
    inner_helgasonKernelLp_smul_conj_helgasonTransformL2 T hq hTree hReg o y _ _

private theorem representsPseudoDiffOp_of_single {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree) (o : V) {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {σ : V → T.TreeBoundary × ℝ → ℂ} (hσ : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂}
    (hsingle : ∀ x y : V, A (lp.single p₁ y 1) x = pseudoDiffKernel T o q σ x y) :
    RepresentsPseudoDiffOp T o q σ A := by
  intro u x
  rw [pseudoDiffOp_eq_sum_kernel_of_finsupp T hq hTree o (hσ x) u,
    show finsuppToLp p₁ u = ∑ y ∈ u.support, lp.single p₁ y (u y) from rfl,
    map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hs : lp.single (E := fun _ : V ↦ ℂ) p₁ y (u y) = u y • lp.single p₁ y 1 := by
    ext z; by_cases hz : z = y <;> simp [hz]
  rw [hs, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm (u y), hsingle x y]

private theorem integrable_helgasonKernel_mul_conj_mul {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) {q : ℕ} (hq : 1 ≤ q) (o x y : V)
    {τ : T.TreeBoundary × ℝ → ℂ} (hτ : Integrable τ (treePhaseMeasure T q o)) :
    Integrable (fun p : T.TreeBoundary × ℝ ↦
      T.helgasonKernel q o x p * helgasonConjKernel T q o y p * τ p) (treePhaseMeasure T q o) :=
  hτ.bdd_mul ((T.measurable_helgasonKernel hTree q o x).mul
    (measurable_helgasonConjKernel hTree hq o y)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ (norm_mul ..).trans_le (mul_le_mul (T.norm_helgasonKernel_le hq o x p)
      (norm_helgasonConjKernel_le T hq o y p) (norm_nonneg _) (by positivity)))

private theorem ae_eq_of_pseudoDiffKernel_eq {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ₁ σ₂ : V → T.TreeBoundary × ℝ → ℂ} (y : V)
    (hσ₁ : Integrable (σ₁ y) (treePhaseMeasure T q o))
    (hσ₂ : Integrable (σ₂ y) (treePhaseMeasure T q o))
    (hker : ∀ z : V, pseudoDiffKernel T o q σ₁ y z = pseudoDiffKernel T o q σ₂ y z) :
    σ₁ y =ᵐ[treePhaseMeasure T q o] σ₂ y := by
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hint_diff : Integrable (fun p : T.TreeBoundary × ℝ ↦
      T.helgasonKernel q o y p * (σ₁ y p - σ₂ y p)) (treePhaseMeasure T q o) :=
    (hσ₁.sub hσ₂).bdd_mul (T.measurable_helgasonKernel hTree q o y).aestronglyMeasurable
      (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o y))
  have horth : ∀ z : V, ∫ p : T.TreeBoundary × ℝ,
      helgasonConjKernel T q o z p * (T.helgasonKernel q o y p * (σ₁ y p - σ₂ y p))
      ∂(treePhaseMeasure T q o) = 0 := fun z ↦ by
    rw [show (fun p : T.TreeBoundary × ℝ ↦
          helgasonConjKernel T q o z p * (T.helgasonKernel q o y p * (σ₁ y p - σ₂ y p))) =
        fun p ↦ (T.helgasonKernel q o y p * helgasonConjKernel T q o z p * σ₁ y p) -
          (T.helgasonKernel q o y p * helgasonConjKernel T q o z p * σ₂ y p)
        from funext fun _ ↦ by ring,
      integral_sub (integrable_helgasonKernel_mul_conj_mul hTree (by omega) o y z hσ₁)
        (integrable_helgasonKernel_mul_conj_mul hTree (by omega) o y z hσ₂),
      sub_eq_zero, ← pseudoDiffKernel_def, ← pseudoDiffKernel_def, hker z]
  filter_upwards [ae_eq_of_integral_helgasonConjKernel_mul_eq_zero T hq hTree hReg o
    hint_diff horth] with p hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left
    (helgasonKernel_ne_zero T (by omega) o y p))

private theorem lp2_clm_eq_of_single_eq {V : Type*} [DecidableEq V]
    {A B : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hsingle : ∀ (a b : V), A (lp.single 2 a 1) b = B (lp.single 2 a 1) b) : A = B := by
  ext v b
  have hhasSum_v : HasSum (fun a : V ↦ v a • lp.single (E := fun _ : V ↦ ℂ) 2 a 1) v := by
    simpa only [← lp.single_smul, smul_eq_mul, mul_one] using
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) v
  have h1 := (hhasSum_v.map A (ContinuousLinearMap.continuous _)).map
    (lp.evalCLM ℂ (fun _ : V ↦ ℂ) 2 b) (ContinuousLinearMap.continuous _)
  have h2 := (hhasSum_v.map B (ContinuousLinearMap.continuous _)).map
    (lp.evalCLM ℂ (fun _ : V ↦ ℂ) 2 b) (ContinuousLinearMap.continuous _)
  change HasSum (fun a : V ↦ (A (v a • lp.single (E := fun _ : V ↦ ℂ) 2 a 1)) b) (A v b) at h1
  change HasSum (fun a : V ↦ (B (v a • lp.single (E := fun _ : V ↦ ℂ) 2 a 1)) b) (B v b) at h2
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hsingle] at h1 h2
  exact h1.unique h2

/-! ### Theorem 5.5: Banach Dual and Sesquilinear Adjoint -/

private theorem precomp_mem_nuclearOperators {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {T : E →L[𝕜] F} (hT : T ∈ TauCeti.nuclearOperators 𝕜 E F) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ∈
      TauCeti.nuclearOperators 𝕜 (StrongDual 𝕜 F) (StrongDual 𝕜 E) := by
  obtain ⟨φ, y, hφy, hT_sum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 hT
  let Φ : ℕ → StrongDual 𝕜 (StrongDual 𝕜 F) := fun n ↦ NormedSpace.inclusionInDoubleDualLi 𝕜 (y n)
  have hΦφ : Summable fun n ↦ ‖Φ n‖ * ‖φ n‖ := by
    simpa only [Φ, LinearIsometry.norm_map, mul_comm] using hφy
  refine TauCeti.mem_nuclearOperators_iff_exists_hasSum.2 ⟨Φ, φ, hΦφ, fun ψ ↦ ?_⟩
  have hnorm_sum : Summable fun n ↦ ‖Φ n ψ • φ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right ((Φ n).le_opNorm ψ) (norm_nonneg _)).trans_eq (by ring))
      (hΦφ.mul_left ‖ψ‖)
  let U : StrongDual 𝕜 E := ∑' n, Φ n ψ • φ n
  have hU : HasSum (fun n ↦ Φ n ψ • φ n) U := (Summable.of_norm hnorm_sum).hasSum
  suffices U = ContinuousLinearMap.precomp 𝕜 T ψ by rwa [this] at hU
  ext x
  have hUx := hU.map (ContinuousLinearMap.apply 𝕜 𝕜 x) (ContinuousLinearMap.continuous _)
  have hTx := (hT_sum x).map ψ ψ.continuous
  have hterm (n : ℕ) : (Φ n ψ • φ n) x = ψ (φ n x • y n) := by
    have hJ : Φ n ψ = ψ (y n) := rfl; change (Φ n ψ • φ n) x = ψ (φ n x • y n)
    rw [smul_apply, smul_eq_mul, hJ, map_smul, smul_eq_mul, mul_comm]
  change HasSum (fun n ↦ (Φ n ψ • φ n) x) (U x) at hUx; simp_rw [hterm] at hUx; exact hUx.unique hTx

/-- **Theorem 5.5 (`\label{adjoint}`, Banach dual nuclearity)**: For all
$1 \le p_1, p_2 \le \infty$, if $A : \ell^{p_1}(V) \toL[\mathbb{C}] \ell^{p_2}(V)$ is nuclear,
then its Banach dual $A' : \mathrm{StrongDual}\ \mathbb{C}\ (\ell^{p_2}(V)) \toL[\mathbb{C}]
\mathrm{StrongDual}\ \mathbb{C}\ (\ell^{p_1}(V))$ (`ContinuousLinearMap.precomp ℂ A`) is nuclear. -/
theorem theorem_nuclear_dualMap_nuclear {V : Type*} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂}
    (hA : A ∈ TauCeti.nuclearOperators ℂ _ _) :
    (ContinuousLinearMap.precomp ℂ A :
      StrongDual ℂ (lp (fun _ : V ↦ ℂ) p₂) →L[ℂ] StrongDual ℂ (lp (fun _ : V ↦ ℂ) p₁)) ∈
      TauCeti.nuclearOperators ℂ _ _ :=
  precomp_mem_nuclearOperators hA

/-- The sesquilinear adjoint $A^* : \ell^{p_2'}(V) \toL[\mathbb{C}] \ell^{p_1'}(V)$ of a bounded
linear operator $A : \ell^{p_1}(V) \toL[\mathbb{C}] \ell^{p_2}(V)$ ($1 \le p_1, p_2 < \infty$),
satisfying $\sum'_x (A u)(x)\,\overline{v(x)} = \sum'_x u(x)\,\overline{(A^* v)(x)}$. -/
@[expose] def seqAdjoint {V : Type*} {p₁ p₂ p₁' p₂' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [Fact (1 ≤ p₂')]
    [p₁'.HolderConjugate p₁] [p₂'.HolderConjugate p₂] (hp₁ : p₁ ≠ ∞) (hp₂ : p₂ ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂) :
    lp (fun _ : V ↦ ℂ) p₂' →L[ℂ] lp (fun _ : V ↦ ℂ) p₁' :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ star ((lp.dualEquiv ℂ V p₁' p₁ hp₁).symm
        (ContinuousLinearMap.precomp ℂ A (lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v))))
      map_add' := fun v w ↦ by simp only [star_add, map_add]
      map_smul' := fun c v ↦ by simp only [star_smul, map_smul, RingHom.id_apply, star_star] }
    ‖A‖ (fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star, LinearIsometryEquiv.norm_map]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
        (by rw [ContinuousLinearMap.norm_precomp, LinearIsometryEquiv.norm_map, norm_star]))

theorem seqAdjoint_apply {V : Type*} {p₁ p₂ p₁' p₂' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [Fact (1 ≤ p₂')]
    [p₁'.HolderConjugate p₁] [p₂'.HolderConjugate p₂] (hp₁ : p₁ ≠ ∞) (hp₂ : p₂ ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂) (v : lp (fun _ : V ↦ ℂ) p₂') :
    seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A v =
      star ((lp.dualEquiv ℂ V p₁' p₁ hp₁).symm
        (ContinuousLinearMap.precomp ℂ A (lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v)))) := rfl

theorem seqAdjoint_apply_coord {V : Type*} [DecidableEq V] {p₁ p₂ p₁' p₂' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [Fact (1 ≤ p₂')]
    [p₁'.HolderConjugate p₁] [p₂'.HolderConjugate p₂] (hp₁ : p₁ ≠ ∞) (hp₂ : p₂ ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂)
    (v : lp (fun _ : V ↦ ℂ) p₂') (x : V) :
    seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A v x =
      ∑' y : V, v y * starRingEnd ℂ (A (lp.single p₁ x 1) y) := by
  rw [seqAdjoint_apply, lp.star_apply, lp.dualEquiv_symm_apply]
  change starRingEnd ℂ ((lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v)) (A (lp.single p₁ x 1))) = _
  rw [lp.dualEquiv_apply (p := p₂') (q := p₂) hp₂, ← Complex.conjCLE_apply,
    Complex.conjCLE.map_tsum]
  refine tsum_congr fun y ↦ ?_
  rw [Complex.conjCLE_apply, map_mul, lp.star_apply, starRingEnd_apply, star_star]

theorem tsum_mul_star_seqAdjoint {V : Type*} {p₁ p₂ p₁' p₂' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [Fact (1 ≤ p₂')]
    [p₁'.HolderConjugate p₁] [p₂'.HolderConjugate p₂] (hp₁ : p₁ ≠ ∞) (hp₂ : p₂ ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂)
    (u : lp (fun _ : V ↦ ℂ) p₁) (v : lp (fun _ : V ↦ ℂ) p₂') :
    (∑' x : V, A u x * starRingEnd ℂ (v x)) =
      ∑' x : V, u x * starRingEnd ℂ (seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A v x) := by
  have hlhs : (∑' x : V, A u x * starRingEnd ℂ (v x)) =
      lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v) (A u) := by
    rw [lp.dualEquiv_apply (p := p₂') (q := p₂) hp₂]
    exact tsum_congr fun x ↦ by rw [lp.star_apply, starRingEnd_apply, mul_comm]
  have hrhs : (∑' x : V, u x *
      starRingEnd ℂ (seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A v x)) =
      lp.dualEquiv ℂ V p₁' p₁ hp₁ (star (seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A v)) u := by
    rw [lp.dualEquiv_apply (p := p₁') (q := p₁) hp₁]
    exact tsum_congr fun x ↦ by rw [lp.star_apply, starRingEnd_apply, mul_comm]
  rw [hlhs, hrhs, seqAdjoint_apply, star_star, LinearIsometryEquiv.apply_symm_apply]; rfl

theorem seqAdjoint_eq_adjoint {V : Type*}
    (A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) :
    seqAdjoint (p₁ := 2) (p₂ := 2) (p₁' := 2) (p₂' := 2)
      (by norm_num) (by norm_num) A = ContinuousLinearMap.adjoint A := by
  classical
  ext v x
  have h1 : (ContinuousLinearMap.adjoint A v) x =
      ⟪lp.single (E := fun _ : V ↦ ℂ) 2 x 1, ContinuousLinearMap.adjoint A v⟫_ℂ := by
    rw [lp.inner_single_left]; simp [RCLike.inner_apply]
  have h2 : ⟪A (lp.single (E := fun _ : V ↦ ℂ) 2 x 1), v⟫_ℂ =
      ∑' y : V, v y * starRingEnd ℂ (A (lp.single (E := fun _ : V ↦ ℂ) 2 x 1) y) := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun y ↦ by rw [RCLike.inner_apply]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, h2, seqAdjoint_apply_coord (p₁' := 2) (p₂' := 2)]

theorem seqAdjoint_mem_nuclearOperators {V : Type*} {p₁ p₂ p₁' p₂' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [Fact (1 ≤ p₂')]
    [p₁'.HolderConjugate p₁] [p₂'.HolderConjugate p₂] (hp₁ : p₁ ≠ ∞) (hp₂ : p₂ ≠ ∞)
    {A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂}
    (hA : A ∈ TauCeti.nuclearOperators ℂ _ _) :
    seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A ∈
      TauCeti.nuclearOperators ℂ (lp (fun _ : V ↦ ℂ) p₂') (lp (fun _ : V ↦ ℂ) p₁') := by
  classical
  obtain ⟨φ, y, hφy, hA_sum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 hA
  have hp₂_conj : p₂.HolderConjugate p₂' := ENNReal.holderConjugate_iff.2
    (by rw [add_comm]; exact ENNReal.holderConjugate_iff.1 inferInstance)
  have hmul_le : ∀ _ : V, ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ ((1 : ℝ≥0) : ℝ) := fun _ ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
        rw [ContinuousLinearMap.mul_apply', norm_mul]; simp
  let P : lp (fun _ : V ↦ ℂ) p₂ →L[ℂ] StrongDual ℂ (lp (fun _ : V ↦ ℂ) p₂') :=
    lp.dualPairing p₂ p₂' (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ) hmul_le
  let ψ : ℕ → StrongDual ℂ (lp (fun _ : V ↦ ℂ) p₂') := fun n ↦ P (star (y n))
  let z : ℕ → lp (fun _ : V ↦ ℂ) p₁' := fun n ↦ star ((lp.dualEquiv ℂ V p₁' p₁ hp₁).symm (φ n))
  have hψ_le (n : ℕ) : ‖ψ n‖ ≤ ‖y n‖ := (P.le_opNorm _).trans (by
    simpa [norm_star] using mul_le_mul_of_nonneg_right (lp.norm_dualPairing _ hmul_le)
      (norm_nonneg (y n)))
  have hψz : Summable fun n : ℕ ↦ ‖ψ n‖ * ‖z n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      rw [show ‖z n‖ = ‖φ n‖ by simp [z], mul_comm]
      exact mul_le_mul_of_nonneg_left (hψ_le n) (norm_nonneg _)) hφy
  refine TauCeti.mem_nuclearOperators_iff_exists_hasSum.2 ⟨ψ, z, hψz, fun v ↦ ?_⟩
  have hsum_v : Summable fun n : ℕ ↦ ψ n v • z n :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right ((ψ n).le_opNorm v) (norm_nonneg _)).trans_eq (by ring))
      (hψz.mul_left ‖v‖))
  suffices hEq : (∑' n : ℕ, ψ n v • z n) = seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A v by
    rw [← hEq]; exact hsum_v.hasSum
  ext x
  have hS_conj := (hsum_v.hasSum.map (lp.evalCLM ℂ (fun _ : V ↦ ℂ) p₁' x)
    (ContinuousLinearMap.continuous _)).map (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (ContinuousLinearMap.continuous _)
  have hA_conj := (hA_sum (lp.single p₁ x 1)).map
    (lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v)) (ContinuousLinearMap.continuous _)
  have hterm (n : ℕ) : Complex.conjCLE ((ψ n v • z n) x) =
      (lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v)) (φ n (lp.single p₁ x 1) • y n) := by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.conjCLE_apply, map_mul]
    have hz_x : starRingEnd ℂ (z n x) = φ n (lp.single p₁ x 1) := by
      simp only [z, lp.star_apply, starRingEnd_apply, star_star, lp.dualEquiv_symm_apply]
    have hψ_v : starRingEnd ℂ (ψ n v) = lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v) (y n) := by
      simp only [ψ, P, lp.dualPairing_apply, ContinuousLinearMap.mul_apply',
        ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, lp.dualEquiv_apply]
      exact tsum_congr fun w ↦ by
        simp only [Complex.conjCLE_apply, map_mul, lp.star_apply, starRingEnd_apply, star_star,
          mul_comm]
    rw [hz_x, hψ_v, map_smul, smul_eq_mul, mul_comm]
  have hA_val : (lp.dualEquiv ℂ V p₂' p₂ hp₂ (star v)) (A (lp.single p₁ x 1)) =
      Complex.conjCLE (seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁ hp₂ A v x) := by
    rw [Complex.conjCLE_apply, seqAdjoint_apply_coord (p₁' := p₁') (p₂' := p₂'),
      ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum,
      lp.dualEquiv_apply (p := p₂') (q := p₂) hp₂]
    exact tsum_congr fun w ↦ by
      simp only [Complex.conjCLE_apply, map_mul, starRingEnd_apply, star_star, lp.star_apply]
  change HasSum (fun n ↦ Complex.conjCLE ((ψ n v • z n) x))
    (Complex.conjCLE ((∑' n : ℕ, ψ n v • z n) x)) at hS_conj
  simp_rw [hterm] at hS_conj; rw [hA_val] at hA_conj
  exact Complex.conjCLE.injective (hS_conj.unique hA_conj)

/-- Adjoint symbol series from Theorem 5.5:
$\sigma^*(x, \omega, s) = q^{-(\frac{1}{2} - i s) h_\omega(x)}
\sum'_{k} \overline{(\mathcal{H}_{L^2} f_k)(\omega, s)}\,\overline{g_k(x)}$
for $1 \le p_1 < \infty$ and $1 \le p_2 \le 2$. -/
@[expose] def adjointSeriesSymbol {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {p₂ p₁' : ℝ≥0∞} (hp₂ : p₂ ≤ 2)
    (g : ℕ → lp (fun _ : V ↦ ℂ) p₁') (f : ℕ → lp (fun _ : V ↦ ℂ) p₂)
    (x : V) (p : T.TreeBoundary × ℝ) : ℂ :=
  (T.helgasonKernel q o x p)⁻¹ *
    ∑' k : ℕ,
      starRingEnd ℂ ((helgasonTransformL2 T hq hTree hReg o (lpToL2 hp₂ (f k)) :
        T.TreeBoundary × ℝ → ℂ) p) *
      starRingEnd ℂ (g k x)

/-- **Theorem 5.5 (`\label{adjoint}`, symbol expansion)**: For $1 \le p_1 < \infty$ and
$1 \le p_2 \le 2$ (so $1 < p_1' \le \infty$ and $1 \le p_2 \le 2$), if
$A : \ell^{p_1}(V) \toL[\mathbb{C}] \ell^{p_2}(V)$ is nuclear representing $T_\sigma$ (with
$\sigma(x, \cdot)$ integrable for all $x \in V$), then there exist factor sequences
$g : \mathbb{N} \to \ell^{p_1'}(V)$ and $f : \mathbb{N} \to \ell^{p_2}(V)$ with
$\sum'_k \|g_k\|_{\ell^{p_1'}} \|f_k\|_{\ell^{p_2}} < \infty$ expanding $A$ and its kernel
$K_\sigma(x, y) = \sum'_k f_k(x) g_k(y)$, such that the sesquilinear adjoint
$A^* : \ell^{p_2'}(V) \toL[\mathbb{C}] \ell^{p_1'}(V)$ is nuclear, has adjoint symbol
$\sigma^*(x, \omega, s) = q^{-(\frac{1}{2} - i s) h_\omega(x)}
\sum'_k \overline{(\mathcal{H}f_k)(\omega, s)}\,\overline{g_k(x)}$ with
$L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$-convergent partial sums, satisfies
$K_{\sigma^*}(y, x) = \overline{K_\sigma(x, y)}$, and represents $T_{\sigma^*}$. -/
theorem theorem_nuclear_adjoint_symbol {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {p₁ p₂ p₁' p₂' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [Fact (1 ≤ p₂')]
    [p₁'.HolderConjugate p₁] [p₂'.HolderConjugate p₂]
    (hp₁_top : p₁ ≠ ∞) (hp₂_le : p₂ ≤ 2)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ_int : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂}
    (hA_nuc : A ∈ TauCeti.nuclearOperators ℂ _ _)
    (hA_rep : RepresentsPseudoDiffOp T o q σ A) :
    let Astar := seqAdjoint (p₁' := p₁') (p₂' := p₂') hp₁_top
      (hp₂_le.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne A
    ∃ (g : ℕ → lp (fun _ : V ↦ ℂ) p₁') (f : ℕ → lp (fun _ : V ↦ ℂ) p₂),
      let σstar := adjointSeriesSymbol T hq hTree hReg o hp₂_le g f
      Summable (fun k : ℕ ↦ ‖g k‖ * ‖f k‖) ∧
      (∀ (u : lp (fun _ : V ↦ ℂ) p₁) (x : V),
        A u x = ∑' k : ℕ, (∑' y : V, g k y * u y) * f k x) ∧
      (∀ x y : V, pseudoDiffKernel T o q σ x y = ∑' k : ℕ, f k x * g k y) ∧
      (∀ x y : V,
        pseudoDiffKernel T o q σstar y x = starRingEnd ℂ (pseudoDiffKernel T o q σ x y)) ∧
      (∀ (u : V →₀ ℂ) (v : V →₀ ℂ),
        (∑' x : V, A (finsuppToLp p₁ u) x * starRingEnd ℂ (v x)) =
          ∑' x : V, u x * starRingEnd ℂ (Astar (finsuppToLp p₂' v) x)) ∧
      (Astar ∈ TauCeti.nuclearOperators ℂ (lp (fun _ : V ↦ ℂ) p₂') (lp (fun _ : V ↦ ℂ) p₁')) ∧
      (∀ x : V, Integrable (σstar x) (treePhaseMeasure T q o)) ∧
      (∀ x : V, ∀ᵐ p ∂(treePhaseMeasure T q o),
        Summable fun k : ℕ ↦
          (T.helgasonKernel q o x p)⁻¹ *
            starRingEnd ℂ ((helgasonTransformL2 T hq hTree hReg o (lpToL2 hp₂_le (f k)) :
              T.TreeBoundary × ℝ → ℂ) p) *
            starRingEnd ℂ (g k x)) ∧
      RepresentsPseudoDiffOp T o q σstar Astar := by
  intro Astar
  have hp₂_top : p₂ ≠ ∞ := (hp₂_le.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp₁'_0 : p₁' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁')).ne'
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  obtain ⟨g, f, hgf, hker_fg⟩ :=
    (theorem_nuclear_iff_kernel_expansion (p₁' := p₁') T hTree o (by omega) hσ_int hp₁_top A
      hA_rep).1 hA_nuc
  have hA_ker : ∀ (u : lp (fun _ : V ↦ ℂ) p₁) (x : V),
      A u x = ∑' k : ℕ, (∑' y : V, g k y * u y) * f k x := by
    let φ : ℕ → StrongDual ℂ (lp (fun _ : V ↦ ℂ) p₁) :=
      fun k ↦ lp.dualEquiv ℂ V p₁' p₁ hp₁_top (g k)
    have hφf : Summable fun k ↦ ‖φ k‖ * ‖f k‖ := by
      simpa only [φ, LinearIsometryEquiv.norm_map] using hgf
    have hnorm_sum : Summable fun k ↦ ‖TauCeti.NuclearOperator.smulRight (φ k) (f k)‖ := by
      simpa only [TauCeti.NuclearOperator.norm_smulRight] using hφf
    let S : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂ :=
      (∑' k, TauCeti.NuclearOperator.smulRight (φ k) (f k)).toContinuousLinearMap
    have hU_clm : HasSum (fun k ↦ (φ k).smulRight (f k)) S := by
      have h1 := (Summable.of_norm hnorm_sum).hasSum.map
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
          (TauCeti.nuclearGauge ℂ (lp (fun _ : V ↦ ℂ) p₁) (lp (fun _ : V ↦ ℂ) p₂)))
        (ContinuousLinearMap.continuous _)
      simpa only [Function.comp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
        TauCeti.NuclearOperator.toContinuousLinearMap_smulRight] using h1
    have hS_sum (u : lp (fun _ : V ↦ ℂ) p₁) : HasSum (fun k ↦ φ k u • f k) (S u) :=
      hU_clm.map (ContinuousLinearMap.apply ℂ (lp (fun _ : V ↦ ℂ) p₂) u)
        (ContinuousLinearMap.continuous _)
    have hAS : A = S := by
      refine eq_of_apply_finsuppToLp_eq hp₁_top fun w ↦ ?_
      ext x
      rw [hA_rep w x, pseudoDiffOp_eq_sum_kernel_of_finsupp T (by omega) hTree o (hσ_int x) w]
      have heval := (hS_sum (finsuppToLp p₁ w)).map
        (lp.evalCLM ℂ (fun _ : V ↦ ℂ) p₂ x) (ContinuousLinearMap.continuous _)
      change HasSum (fun k : ℕ ↦ (φ k (finsuppToLp p₁ w) • f k) x)
        (S (finsuppToLp p₁ w) x) at heval
      simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at heval
      rw [← heval.tsum_eq]
      have hterm (k : ℕ) : φ k (finsuppToLp p₁ w) * f k x =
          ∑ y ∈ w.support, (f k x * g k y) * w y := by
        rw [lp.dualEquiv_apply hp₁_top (g k) (finsuppToLp p₁ w),
          tsum_eq_sum (s := w.support) (fun y hy ↦ by
            rw [finsuppToLp_apply, Finsupp.notMem_support_iff.mp hy, mul_zero]),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [finsuppToLp_apply]; ring
      simp_rw [hterm]
      rw [Summable.tsum_finsetSum fun y _ ↦
        (lp.summable_kernel_of_summable_norm_mul hgf x y).mul_right (w y)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [tsum_mul_right, hker_fg x y]
    intro u x
    have hx := (hS_sum u).map (lp.evalCLM ℂ (fun _ : V ↦ ℂ) p₂ x)
      (ContinuousLinearMap.continuous _)
    change HasSum (fun k : ℕ ↦ (φ k u • f k) x) (S u x) at hx
    simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx
    rw [hAS, ← hx.tsum_eq]
    exact tsum_congr fun k ↦ by simp only [φ, lp.dualEquiv_apply (p := p₁') (q := p₁) hp₁_top]
  let σstar := adjointSeriesSymbol T hq hTree hReg o hp₂_le g f
  let termL2 : V → ℕ → MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := fun x k ↦
    starRingEnd ℂ (g k x) • conjLp2 (helgasonTransformL2 T hq hTree hReg o (lpToL2 hp₂_le (f k)))
  have hterm_sum (x : V) : Summable fun k : ℕ ↦ ‖termL2 x k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simp only [termL2, norm_smul, starRingEnd_apply, norm_star, norm_conjLp2,
        norm_helgasonTransformL2]
      exact mul_le_mul (lp.norm_apply_le_norm hp₁'_0 (g k) x) (norm_lpToL2_le hp₂_le (f k))
        (norm_nonneg _) (norm_nonneg _)) hgf
  let sumL2 : V → MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := fun x ↦ ∑' k : ℕ, termL2 x k
  have hterm_ae (x : V) (k : ℕ) :
      ((termL2 x k : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
        treePhaseMeasure T q o]
        fun p ↦ starRingEnd ℂ ((helgasonTransformL2 T hq hTree hReg o (lpToL2 hp₂_le (f k)) :
          T.TreeBoundary × ℝ → ℂ) p) * starRingEnd ℂ (g k x) := by
    filter_upwards [Lp.coeFn_smul (starRingEnd ℂ (g k x))
        (conjLp2 (helgasonTransformL2 T hq hTree hReg o (lpToL2 hp₂_le (f k)))),
      conjLp2_coeFn (helgasonTransformL2 T hq hTree hReg o (lpToL2 hp₂_le (f k)))] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_comm]
  have hae_sumL2_eq (x : V) :
      ((sumL2 x : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
        treePhaseMeasure T q o]
        fun p ↦ ∑' k : ℕ,
          starRingEnd ℂ ((helgasonTransformL2 T hq hTree hReg o (lpToL2 hp₂_le (f k)) :
            T.TreeBoundary × ℝ → ℂ) p) * starRingEnd ℂ (g k x) := by
    obtain ⟨_, h2, _⟩ := lp2_tsum_ae_and_inner T hq hTree hReg o (termL2 x) (hterm_sum x)
    filter_upwards [h2, ae_all_iff.2 (hterm_ae x)] with p hp htk; rw [hp]; exact tsum_congr htk
  have hσstar_int (x : V) : Integrable (σstar x) (treePhaseMeasure T q o) :=
    (integrable_inv_helgasonKernel_mul_lp2 hTree (by omega) o x (sumL2 x)).congr (by
      filter_upwards [hae_sumL2_eq x] with p hp; simp only [σstar, adjointSeriesSymbol, hp])
  have hker_rhs (x y : V) : pseudoDiffKernel T o q σstar x y =
      ∑' k : ℕ, starRingEnd ℂ (g k x) * starRingEnd ℂ (f k y) := by
    rw [pseudoDiffKernel_def]
    have hcongr : (fun p : T.TreeBoundary × ℝ ↦
        T.helgasonKernel q o x p * helgasonConjKernel T q o y p * σstar x p) =ᵐ[
          treePhaseMeasure T q o]
        fun p ↦ helgasonConjKernel T q o y p * (sumL2 x : T.TreeBoundary × ℝ → ℂ) p := by
      filter_upwards [hae_sumL2_eq x] with p hp; simp only [σstar, adjointSeriesSymbol, ← hp]
      rw [mul_assoc (T.helgasonKernel q o x p), mul_comm (helgasonConjKernel T q o y p),
        ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (helgasonKernel_ne_zero T (by omega : 1 ≤ q) o x p), one_mul, mul_comm]
    rw [integral_congr_ae hcongr, ← inner_helgasonKernelLp_eq_integral T hq hTree hReg o y,
      inner_kernelLp_tsum_conj_helgasonTransformL2 T hq hTree hReg o y
        (fun k ↦ starRingEnd ℂ (g k x)) (fun k ↦ lpToL2 hp₂_le (f k))
        ((hterm_sum x).congr fun k ↦ by
          simp only [termL2, norm_smul, starRingEnd_apply, norm_star, norm_conjLp2,
            norm_helgasonTransformL2])]
    exact tsum_congr fun k ↦ by rw [lpToL2_apply]
  refine ⟨g, f, hgf, hA_ker, hker_fg, fun x y ↦ ?_, ?_,
    seqAdjoint_mem_nuclearOperators (p₁' := p₁') (p₂' := p₂') hp₁_top hp₂_top hA_nuc,
    hσstar_int, fun x ↦ ?_,
    representsPseudoDiffOp_of_single T (by omega : 1 ≤ q) hTree o hσstar_int fun x y ↦ ?_⟩
  · rw [hker_rhs y x, hker_fg x y, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
    exact tsum_congr fun k ↦ by simp only [Complex.conjCLE_apply, map_mul, mul_comm]
  · intro u v; simpa only [finsuppToLp_apply] using tsum_mul_star_seqAdjoint
      (p₁' := p₁') (p₂' := p₂') hp₁_top hp₂_top A (finsuppToLp p₁ u) (finsuppToLp p₂' v)
  · obtain ⟨h1, _, _⟩ := lp2_tsum_ae_and_inner T hq hTree hReg o (termL2 x) (hterm_sum x)
    filter_upwards [h1, ae_all_iff.2 (hterm_ae x)] with p hp htk
    simpa only [mul_assoc] using (hp.congr htk).mul_left (T.helgasonKernel q o x p)⁻¹
  · have hker_lhs : Astar (lp.single p₂' y 1) x =
        ∑' k : ℕ, starRingEnd ℂ (g k x) * starRingEnd ℂ (f k y) := by
      rw [seqAdjoint_apply_coord (p₁' := p₁') (p₂' := p₂'),
        tsum_eq_single y (fun z hz ↦ by simp [hz]), lp.single_apply_self, one_mul]
      have hsingle_x := hA_ker (lp.single p₁ x 1) y
      simp_rw [fun k ↦ show (∑' z : V, g k z * lp.single (E := fun _ : V ↦ ℂ) p₁ x 1 z) = g k x
        by rw [tsum_eq_single x (fun z hz ↦ by simp [hz]), lp.single_apply_self, mul_one]]
        at hsingle_x
      rw [hsingle_x, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
      exact tsum_congr fun k ↦ by simp only [Complex.conjCLE_apply, map_mul]
    rw [hker_lhs, hker_rhs]

/-! ### Corollary 5.6: Series Self-Adjointness Criterion on $\ell^2(\mathfrak{X})$ -/

/-- **Corollary 5.6**: For a nuclear operator $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$
representing $T_\sigma$ (with $\sigma(x, \cdot)$ integrable for all $x \in V$),
`IsSelfAdjoint A` holds if and only if there exist sequences $g, f : \mathbb{N} \to \ell^2(V)$
with $\sum'_k \|g_k\| \|f_k\| < \infty$ such that for all $x \in V$,
$q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s) =
\sum'_k f_k(x)\,\overline{(\mathcal{H}\overline{g_k})(\omega, s)}$ in
$L^2(\Omega \times \mathbb{R})$ and
$\sum'_k f_k(x)\,\overline{(\mathcal{H}\overline{g_k})(\omega, s)} =
\sum'_k \overline{(\mathcal{H}f_k)(\omega, s)}\,\overline{g_k(x)}$ in
$L^2(\Omega \times \mathbb{R})$. -/
theorem corollary_nuclear_selfAdjoint_iff_series {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ_int : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA_nuc : A ∈ TauCeti.nuclearOperators ℂ _ _)
    (hA_rep : RepresentsPseudoDiffOp T o q σ A) :
    IsSelfAdjoint A ↔
      ∃ (g f : ℕ → lp (fun _ : V ↦ ℂ) 2),
        Summable (fun k : ℕ ↦ ‖g k‖ * ‖f k‖) ∧
        ∀ x : V,
          let Φx : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) :=
            ∑' k : ℕ, f k x •
              ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (p := 2) (μ := treePhaseMeasure T q o))
                (helgasonTransformL2 T hq hTree hReg o (star (g k)))
          let Ψx : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) :=
            ∑' k : ℕ, starRingEnd ℂ (g k x) •
              ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (p := 2) (μ := treePhaseMeasure T q o))
                (helgasonTransformL2 T hq hTree hReg o (f k))
          ((fun p : T.TreeBoundary × ℝ ↦ T.helgasonKernel q o x p * σ x p) =ᵐ[
            treePhaseMeasure T q o] (Φx : T.TreeBoundary × ℝ → ℂ)) ∧
          Φx = Ψx := by
  have hφ_inner (g f : ℕ → lp (fun _ : V ↦ ℂ) 2) (hgf : Summable fun k : ℕ ↦ ‖g k‖ * ‖f k‖)
      (x y : V) :
      ⟪kernelLp T q o y,
        ∑' k : ℕ, f k x • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k)))⟫_ℂ =
        ∑' k : ℕ, f k x * g k y := by
    have hsum_cf : Summable fun k : ℕ ↦ ‖f k x‖ * ‖star (g k)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        rw [norm_star, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f k) x) (norm_nonneg _)) hgf
    rw [inner_kernelLp_tsum_conj_helgasonTransformL2 T hq hTree hReg o y
      (fun k ↦ f k x) (fun k ↦ star (g k)) hsum_cf]
    exact tsum_congr fun k ↦ by simp only [lp.star_apply, starRingEnd_apply, star_star]
  have hψ_inner (g f : ℕ → lp (fun _ : V ↦ ℂ) 2) (hgf : Summable fun k : ℕ ↦ ‖g k‖ * ‖f k‖)
      (x y : V) :
      ⟪kernelLp T q o y,
        ∑' k : ℕ, starRingEnd ℂ (g k x) • conjLp2 (helgasonTransformL2 T hq hTree hReg o (f k))⟫_ℂ =
        ∑' k : ℕ, starRingEnd ℂ (g k x) * starRingEnd ℂ (f k y) := by
    have hsum_cf : Summable fun k : ℕ ↦ ‖starRingEnd ℂ (g k x)‖ * ‖f k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        rw [starRingEnd_apply, norm_star]
        exact mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (g k) x) (norm_nonneg _)) hgf
    exact inner_kernelLp_tsum_conj_helgasonTransformL2 T hq hTree hReg o y
      (fun k ↦ starRingEnd ℂ (g k x)) f hsum_cf
  constructor
  · intro hsa
    have hadj_eq : ContinuousLinearMap.adjoint A = A := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact isSelfAdjoint_iff.mp hsa
    obtain ⟨K, g, f, hgf, hK_eq, hA_ker⟩ :=
      (lp.mem_nuclearOperators_iff_exists_kernel (p₁ := 2) (p₂ := 2) (p₁' := 2)
        (by norm_num) A).1 hA_nuc
    have hsingle_sum (u v : V) : A (lp.single 2 u 1) v = ∑' k : ℕ, f k v * g k u := by
      rw [(hA_ker (lp.single 2 u 1) v).2, tsum_eq_single u (fun z hz ↦ by simp [hz]),
        lp.single_apply_self, mul_one, hK_eq v u]
    refine ⟨g, f, hgf, fun x ↦ ?_⟩
    dsimp only
    have hae_first : (fun p : T.TreeBoundary × ℝ ↦ T.helgasonKernel q o x p * σ x p) =ᵐ[
        treePhaseMeasure T q o]
        ((∑' k : ℕ, f k x • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k))) :
          MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) :=
      ae_helgasonKernel_mul_eq_of_inner T hq hTree hReg o x (hσ_int x) _ fun y ↦ by
        change pseudoDiffKernel T o q σ x y = ⟪kernelLp T q o y, _⟫_ℂ
        rw [hφ_inner g f hgf x y, ← hsingle_sum y x, hA_rep.apply_single y x]
    refine ⟨hae_first, lp2_eq_of_inner_kernelLp_eq T hq hTree hReg o fun y ↦ ?_⟩
    change ⟪kernelLp T q o y,
        ∑' k : ℕ, f k x • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k)))⟫_ℂ =
      ⟪kernelLp T q o y,
        ∑' k : ℕ, starRingEnd ℂ (g k x) • conjLp2 (helgasonTransformL2 T hq hTree hReg o (f k))⟫_ℂ
    rw [hφ_inner g f hgf x y, hψ_inner g f hgf x y]
    have hadj_xy : A (lp.single 2 y 1) x = starRingEnd ℂ (A (lp.single 2 x 1) y) := by
      have h1 : (ContinuousLinearMap.adjoint A (lp.single (E := fun _ : V ↦ ℂ) 2 y 1)) x =
          A (lp.single 2 y 1) x := by rw [hadj_eq]
      rw [← h1, ← seqAdjoint_eq_adjoint A, seqAdjoint_apply_coord (p₁' := 2) (p₂' := 2),
        tsum_eq_single y (fun z hz ↦ by simp [hz]), lp.single_apply_self, one_mul]
    rw [← hsingle_sum y x, hadj_xy, hsingle_sum x y, ← Complex.conjCLE_apply,
      Complex.conjCLE.map_tsum]
    exact tsum_congr fun k ↦ by rw [Complex.conjCLE_apply, map_mul, mul_comm]
  · rintro ⟨g, f, hgf, hcond⟩
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ← seqAdjoint_eq_adjoint A]
    refine lp2_clm_eq_of_single_eq fun y x ↦ ?_
    obtain ⟨hae_x, heq_x⟩ := hcond x
    obtain ⟨hae_y, _⟩ := hcond y
    have hA_single (u v : V)
        (hae : (fun p : T.TreeBoundary × ℝ ↦ T.helgasonKernel q o v p * σ v p) =ᵐ[
          treePhaseMeasure T q o]
          ((∑' k : ℕ, f k v • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k))) :
            MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ)) :
        A (lp.single 2 u 1) v = ∑' k : ℕ, f k v * g k u := by
      rw [hA_rep.apply_single u v, pseudoDiffKernel_def]
      have hcongr : (fun p : T.TreeBoundary × ℝ ↦
          T.helgasonKernel q o v p * helgasonConjKernel T q o u p * σ v p) =ᵐ[
            treePhaseMeasure T q o]
          fun p ↦ helgasonConjKernel T q o u p *
            ((∑' k : ℕ, f k v • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k))) :
              MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) p := by
        filter_upwards [hae] with p hp; rw [← hp]; ring
      rw [integral_congr_ae hcongr, ← inner_helgasonKernelLp_eq_integral T hq hTree hReg o u,
        hφ_inner g f hgf v u]
    have hseries_eq : (∑' k : ℕ, f k x * g k y) =
        ∑' k : ℕ, starRingEnd ℂ (g k x) * starRingEnd ℂ (f k y) := by
      rw [← hφ_inner g f hgf x y, ← hψ_inner g f hgf x y, heq_x]
    rw [seqAdjoint_apply_coord (p₁' := 2) (p₂' := 2),
      tsum_eq_single y (fun z hz ↦ by simp [hz]), lp.single_apply_self, one_mul,
      hA_single y x hae_x, hA_single x y hae_y, hseries_eq, ← Complex.conjCLE_apply,
      Complex.conjCLE.map_tsum]
    exact tsum_congr fun k ↦ by simp only [Complex.conjCLE_apply, map_mul, mul_comm]

/-! ### Theorem 5.7 & Corollary 5.8: Integral Formula for the Adjoint Symbol -/

/-- Canonical $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ integral adjoint symbol from
Theorem 5.7:
$$\sigma^*(y, \omega_1, s_1) = q^{-(\frac{1}{2} - i s_1) h_{\omega_1}(y)}
\sum'_{x : V} q^{(\frac{1}{2} - i s_1) h_{\omega_1}(x)}
\int_{\Omega \times \mathbb{R}} \overline{\sigma(x, p)}\,
q^{(\frac{1}{2} + i p_2) h_{p_1}(x)}\,q^{(\frac{1}{2} - i p_2) h_{p_1}(y)}\,
d(\nu_o \otimes \mu)(p).$$ -/
@[expose] def adjointIntegralSymbol {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (y : V) (p₁ : T.TreeBoundary × ℝ) : ℂ :=
  (T.helgasonKernel q o y p₁)⁻¹ *
    ((∑' x : V,
      starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • T.helgasonKernelLp q o x :
        MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) p₁

/-- **Theorem 5.7**: For a bounded operator $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$
representing $T_\sigma$, `ContinuousLinearMap.adjoint A` represents $T_{\sigma^*}$ where
$\sigma^* = \mathrm{adjointIntegralSymbol}\ T\ q\ o\ \sigma$; the vertex series converges
unconditionally in $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ for every $y \in V$, and
agrees almost everywhere with the pointwise vertex series whenever
$\sum'_x \|A(\delta_y)(x)\| q^{d(o, x)/2} < \infty$. -/
theorem theorem_nuclear_adjoint_integral_formula {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA_rep : RepresentsPseudoDiffOp T o q σ A) :
    let σstar := adjointIntegralSymbol T q o σ
    (∀ y : V, Summable (fun x : V ↦
      starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • T.helgasonKernelLp q o x)) ∧
    (∀ y : V, Integrable (σstar y) (treePhaseMeasure T q o)) ∧
    RepresentsPseudoDiffOp T o q σstar (ContinuousLinearMap.adjoint A) ∧
    (∀ y : V,
      Summable (fun x : V ↦
        ‖A (lp.single 2 y 1) x‖ * (q : ℝ) ^ ((T.dist o x : ℝ) / 2)) →
      σstar y =ᵐ[treePhaseMeasure T q o]
        fun p₁ : T.TreeBoundary × ℝ ↦ (T.helgasonKernel q o y p₁)⁻¹ *
          ∑' x : V, T.helgasonKernel q o x p₁ *
            ∫ p, starRingEnd ℂ (σ x p) * helgasonConjKernel T q o x p *
              T.helgasonKernel q o y p ∂(treePhaseMeasure T q o)) := by
  intro σstar
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hhasSum_L2 (y : V) :
      HasSum (fun x : V ↦
        starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • T.helgasonKernelLp q o x)
        (T.helgasonEquiv hq hTree hReg o (star (A (lp.single 2 y 1)))) := by
    have hlp : HasSum (fun x : V ↦
        starRingEnd ℂ (A (lp.single 2 y 1) x) • lp.single (E := fun _ : V ↦ ℂ) 2 x 1)
        (star (A (lp.single 2 y 1))) :=
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (star (A (lp.single 2 y 1)))).congr_fun fun x ↦ by
        rw [← lp.single_smul, smul_eq_mul, mul_one, lp.star_apply, starRingEnd_apply]
    refine (hlp.map (T.helgasonEquiv hq hTree hReg o)
      (LinearIsometryEquiv.continuous _)).congr_fun fun x ↦ ?_
    dsimp only [Function.comp_def]
    rw [map_smul, T.helgasonEquiv_single, one_smul, hA_rep.apply_single y x]
  have hσstar_int (y : V) : Integrable (σstar y) (treePhaseMeasure T q o) :=
    integrable_inv_helgasonKernel_mul_lp2 hTree (by omega) o y _
  have : Countable V := countable_of_isRegularOfDegree T hTree hReg o
  refine ⟨fun y ↦ (hhasSum_L2 y).summable, hσstar_int, ?_, ?_⟩
  · refine representsPseudoDiffOp_of_single T (by omega : 1 ≤ q) hTree o hσstar_int fun y z ↦ ?_
    let S : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) :=
      ∑' x : V, starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • kernelLp T q o x
    have hcongr : (fun p : T.TreeBoundary × ℝ ↦
        T.helgasonKernel q o y p * helgasonConjKernel T q o z p * σstar y p) =
        fun p ↦ helgasonConjKernel T q o z p * (S : T.TreeBoundary × ℝ → ℂ) p := funext fun p ↦ by
      simp only [σstar, adjointIntegralSymbol]
      rw [mul_assoc (T.helgasonKernel q o y p), mul_comm (helgasonConjKernel T q o z p),
        ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (helgasonKernel_ne_zero T (by omega : 1 ≤ q) o y p), one_mul, mul_comm]
      rfl
    rw [pseudoDiffKernel_def, hcongr, ← inner_helgasonKernelLp_eq_integral T hq hTree hReg o z S]
    have hinner_eq : ⟪kernelLp T q o z, S⟫_ℂ =
        ⟪T.helgasonEquiv hq hTree hReg o (lp.single 2 z 1),
          T.helgasonEquiv hq hTree hReg o (star (A (lp.single 2 y 1)))⟫_ℂ := by
      change ⟪T.helgasonKernelLp q o z,
        ∑' x : V, starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • T.helgasonKernelLp q o x⟫_ℂ = _
      rw [(hhasSum_L2 y).tsum_eq, show T.helgasonKernelLp q o z =
          T.helgasonEquiv hq hTree hReg o (lp.single 2 z 1) by
        simpa using (T.helgasonEquiv_single hq hTree hReg o z 1).symm]
    rw [hinner_eq, T.inner_helgasonEquiv, lp.inner_single_left, RCLike.inner_apply,
      lp.star_apply, map_one, mul_one, ← starRingEnd_apply]
    have h1 : (ContinuousLinearMap.adjoint A (lp.single (E := fun _ : V ↦ ℂ) 2 z 1)) y =
        ⟪lp.single (E := fun _ : V ↦ ℂ) 2 y 1,
          ContinuousLinearMap.adjoint A (lp.single 2 z 1)⟫_ℂ := by
      rw [lp.inner_single_left]; simp [RCLike.inner_apply]
    rw [h1, ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right, RCLike.inner_apply,
      one_mul]
  · intro y hweighted
    have hconj_int (x : V) :
        (∫ p : T.TreeBoundary × ℝ,
          starRingEnd ℂ (σ x p) * helgasonConjKernel T q o x p * T.helgasonKernel q o y p
          ∂(treePhaseMeasure T q o)) = starRingEnd ℂ (pseudoDiffKernel T o q σ x y) := by
      rw [pseudoDiffKernel_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [map_mul, map_mul, star_helgasonKernel_eq T (by omega) o x p,
        star_helgasonConjKernel_eq T (by omega) o y p]; ring
    simp_rw [hconj_int]
    have hnorm_lp (x : V) : ‖T.helgasonKernelLp q o x‖ = 1 := by
      have hs : T.helgasonKernelLp q o x = T.helgasonEquiv hq hTree hReg o (lp.single 2 x 1) := by
        simpa using (T.helgasonEquiv_single hq hTree hReg o x 1).symm
      rw [hs, T.norm_helgasonEquiv, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    let term : V → MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := fun x ↦
      starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • T.helgasonKernelLp q o x
    have hsum_coeff : Summable fun x : V ↦ ‖term x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ by
        change ‖starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • T.helgasonKernelLp q o x‖ ≤ _
        rw [norm_smul, starRingEnd_apply, norm_star, hA_rep.apply_single y x, hnorm_lp x, mul_one]
        simpa using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) (by positivity))
          (norm_nonneg _)) hweighted
    obtain ⟨_, hae_tsum, _⟩ := lp2_tsum_ae_and_inner T hq hTree hReg o term hsum_coeff
    have hterm_ae (x : V) : ((term x : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) :
        T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o]
          fun p₁ ↦ T.helgasonKernel q o x p₁ * starRingEnd ℂ (pseudoDiffKernel T o q σ x y) := by
      let kx : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := T.helgasonKernelLp q o x
      have hk_ae :
          (kx : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o] T.helgasonKernel q o x :=
        helgasonKernelLp_coeFn T hq hTree hReg o x
      filter_upwards [Lp.coeFn_smul (starRingEnd ℂ (pseudoDiffKernel T o q σ x y)) kx,
        hk_ae] with p₁ h1 h2
      change ((starRingEnd ℂ (pseudoDiffKernel T o q σ x y) • kx :
        MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) p₁ = _
      rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_comm]
    filter_upwards [hae_tsum, ae_all_iff.2 hterm_ae] with p₁ hp₁ htk
    have hcoe : ((∑' x : V, starRingEnd ℂ (pseudoDiffKernel T o q σ x y) •
        T.helgasonKernelLp q o x :
        MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) p₁ =
        ∑' x : V, T.helgasonKernel q o x p₁ * starRingEnd ℂ (pseudoDiffKernel T o q σ x y) :=
      hp₁.trans (tsum_congr htk)
    simp only [σstar, adjointIntegralSymbol]; rw [hcoe]

/-- **Corollary 5.8**: For a bounded operator $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$
representing $T_\sigma$ (with $\sigma(x, \cdot)$ integrable for all $x \in V$),
`IsSelfAdjoint A` holds if and only if $\sigma(y, \cdot) =^{\mathrm{a.e.}}
\mathrm{adjointIntegralSymbol}\ T\ q\ o\ \sigma\ y$ for all $y \in V$. -/
theorem corollary_nuclear_selfAdjoint_iff_integral {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ_int : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA_rep : RepresentsPseudoDiffOp T o q σ A) :
    IsSelfAdjoint A ↔
      ∀ y : V, σ y =ᵐ[treePhaseMeasure T q o] adjointIntegralSymbol T q o σ y := by
  obtain ⟨_, hσstar_int, hadj_rep, _⟩ :=
    theorem_nuclear_adjoint_integral_formula T hq hTree hReg o hA_rep
  constructor
  · intro hsa y
    have hadj_eq : ContinuousLinearMap.adjoint A = A := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact isSelfAdjoint_iff.mp hsa
    refine ae_eq_of_pseudoDiffKernel_eq T hq hTree hReg o y (hσ_int y) (hσstar_int y) fun z ↦ ?_
    rw [← hA_rep.apply_single z y, ← hadj_rep.apply_single z y, hadj_eq]
  · intro hae
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ← seqAdjoint_eq_adjoint A]
    refine lp2_clm_eq_of_single_eq fun z y ↦ ?_
    rw [seqAdjoint_eq_adjoint A, hadj_rep.apply_single z y, hA_rep.apply_single z y,
      pseudoDiffKernel_def, pseudoDiffKernel_def]
    exact integral_congr_ae (by filter_upwards [hae y] with p hp; rw [hp])

/-! ### Theorem 5.9, Corollary 5.10, and Corollary 5.11: Products and Normality -/

/-- Product symbol $\lambda$ for the composition $T_\eta T_\sigma$ on $\ell^2(\mathfrak{X})$
(Theorem 5.9):
$$\lambda(b, \omega, s) = q^{-(\frac{1}{2} - i s) h_\omega(b)}
\sum'_{x : V} q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s)
\left(\mathcal{H}^{-1} \eta'(x, \cdot, \cdot)\right)(b),$$
where $\eta'(x, \omega, s) = q^{(\frac{1}{2} + i s) h_\omega(x)} \overline{\eta^*(x, \omega, s)}$
is `conjugateSymbolKernel T o q ηstar x`. -/
@[expose] def productSymbol {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ ηstar : V → T.TreeBoundary × ℝ → ℂ) (b : V) (p : T.TreeBoundary × ℝ) : ℂ :=
  (T.helgasonKernel q o b p)⁻¹ *
    ∑' x : V, T.helgasonKernel q o x p * σ x p *
      helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b

theorem productSymbol_def {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ ηstar : V → T.TreeBoundary × ℝ → ℂ) (b : V) (p : T.TreeBoundary × ℝ) :
    productSymbol T o q σ ηstar b p =
      (T.helgasonKernel q o b p)⁻¹ *
        ∑' x : V, T.helgasonKernel q o x p * σ x p *
          helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b := rfl

/-- **Theorem 5.9 (left ideal nuclearity)**: For all $1 \le p \le \infty$, if
$A : \ell^p(V) \toL[\mathbb{C}] \ell^p(V)$ is nuclear and
$B : \ell^p(V) \toL[\mathbb{C}] \ell^p(V)$ is bounded, then $B \circL A$ is nuclear. -/
theorem theorem_comp_nuclear_left_nuclear {V : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    {A B : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p}
    (hA : A ∈ TauCeti.nuclearOperators ℂ _ _) :
    B ∘L A ∈ TauCeti.nuclearOperators ℂ _ _ :=
  TauCeti.comp_left_mem_nuclearOperators B hA

/-- **Theorem 5.9 (product symbol formula on $\ell^2(\mathfrak{X})$)**: If
$A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ is nuclear representing $T_\sigma$ (with $\sigma(x,
\cdot)$ integrable for all $x \in V$) and $B : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ is bounded
representing $T_\eta$, then setting $\eta^* = \mathrm{adjointIntegralSymbol}\ T\ q\ o\ \eta$,
$B \circL A$ is nuclear, `productSymbol T o q σ ηstar b` is integrable for all $b \in V$ (with
a.e. absolutely summable vertex series), and $B \circL A$ represents
$T_{\mathrm{productSymbol}\ T\ o\ q\ \sigma\ \eta^*}$. -/
theorem theorem_product_nuclear_bounded_symbol {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ η : V → T.TreeBoundary × ℝ → ℂ}
    (hσ_int : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A B : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA_nuc : A ∈ TauCeti.nuclearOperators ℂ _ _)
    (hA_rep : RepresentsPseudoDiffOp T o q σ A)
    (hB_rep : RepresentsPseudoDiffOp T o q η B) :
    let ηstar := adjointIntegralSymbol T q o η
    let lam := productSymbol T o q σ ηstar
    (B ∘L A ∈ TauCeti.nuclearOperators ℂ _ _) ∧
    (∀ b : V, Integrable (lam b) (treePhaseMeasure T q o)) ∧
    (∀ b : V, ∀ᵐ p ∂(treePhaseMeasure T q o),
      Summable fun x : V ↦
        T.helgasonKernel q o x p * σ x p *
          helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b) ∧
    RepresentsPseudoDiffOp T o q lam (B ∘L A) := by
  intro ηstar lam
  obtain ⟨_, _, hB_adj_rep, _⟩ :=
    theorem_nuclear_adjoint_integral_formula T hq hTree hReg o hB_rep
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have : Countable V := countable_of_isRegularOfDegree T hTree hReg o
  have hB_adj_coord (x b : V) : B (lp.single 2 x 1) b =
      starRingEnd ℂ ((ContinuousLinearMap.adjoint B (lp.single (E := fun _ : V ↦ ℂ) 2 b 1)) x) := by
    rw [← seqAdjoint_eq_adjoint B, seqAdjoint_apply_coord (p₁' := 2) (p₂' := 2),
      tsum_eq_single b (fun z hz ↦ by simp [hz]), lp.single_apply_self, one_mul,
      starRingEnd_self_apply]
  have hinv_eq_B (x b : V) :
      helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b = B (lp.single 2 x 1) b := by
    have h1 := congrArg (starRingEnd ℂ)
      (star_helgasonInverse_conjugateSymbolKernel T (q := q) (by omega) o ηstar x b)
    rw [starRingEnd_self_apply] at h1; rw [h1, ← hB_adj_rep.apply_single b x, ← hB_adj_coord x b]
  obtain ⟨K, g, f, hgf, hK_eq, hA_ker⟩ :=
    (lp.mem_nuclearOperators_iff_exists_kernel (p₁ := 2) (p₂ := 2) (p₁' := 2)
      (by norm_num) A).1 hA_nuc
  let Φx : V → MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := fun x ↦
    ∑' k : ℕ, f k x • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k)))
  have hφ_norm_term (x : V) (k : ℕ) :
      ‖f k x • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k)))‖ ≤
        ‖f k x‖ * ‖g k‖ := by
    rw [norm_smul, norm_conjLp2, norm_helgasonTransformL2, norm_star]
  have hfg_sum_x (x : V) : Summable fun k : ℕ ↦ ‖f k x‖ * ‖g k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f k) x) (norm_nonneg _))
      (hgf.congr fun k ↦ mul_comm _ _)
  have hφ_sum (x : V) :
      Summable fun k : ℕ ↦
        ‖f k x • conjLp2 (helgasonTransformL2 T hq hTree hReg o (star (g k)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hφ_norm_term x) (hfg_sum_x x)
  have hφ_norm_le (x : V) : ‖Φx x‖ ≤ ∑' k : ℕ, ‖f k x‖ * ‖g k‖ :=
    (norm_tsum_le_tsum_norm (hφ_sum x)).trans
      (Summable.tsum_le_tsum (hφ_norm_term x) (hφ_sum x) (hfg_sum_x x))
  have hae_Φx (x : V) :
      (fun p : T.TreeBoundary × ℝ ↦ T.helgasonKernel q o x p * σ x p) =ᵐ[
        treePhaseMeasure T q o] (Φx x : T.TreeBoundary × ℝ → ℂ) := by
    refine ae_helgasonKernel_mul_eq_of_inner T hq hTree hReg o x (hσ_int x) (Φx x)
      fun y ↦ ?_
    change pseudoDiffKernel T o q σ x y = ⟪kernelLp T q o y, Φx x⟫_ℂ
    rw [inner_kernelLp_tsum_conj_helgasonTransformL2 T hq hTree hReg o y (fun k ↦ f k x)
      (fun k ↦ star (g k)) ((hfg_sum_x x).congr fun k ↦ by rw [norm_star])]
    have hsingle_yx : A (lp.single 2 y 1) x = ∑' k : ℕ, f k x * g k y := by
      rw [(hA_ker (lp.single 2 y 1) x).2, tsum_eq_single y (fun z hz ↦ by simp [hz]),
        lp.single_apply_self, mul_one, hK_eq x y]
    rw [← hA_rep.apply_single y x, hsingle_yx]
    exact tsum_congr fun k ↦ by simp only [lp.star_apply, starRingEnd_apply, star_star]
  let vterm : V → V → MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := fun b x ↦
    helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b • Φx x
  have hvterm_norm_sum (b : V) : Summable fun x : V ↦ ‖vterm b x‖ := by
    let w : lp (fun _ : V ↦ ℂ) 2 := ContinuousLinearMap.adjoint B (lp.single 2 b 1)
    let C_term : ℕ → V → ℝ := fun k x ↦ ‖g k‖ * (‖w x‖ * ‖f k x‖)
    have h2conj : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_ofNat]; exact Real.HolderConjugate.two_two
    have hC_sum_k (k : ℕ) : Summable (C_term k) := (lp.summable_mul h2conj w (f k)).mul_left ‖g k‖
    have hC_prod : Summable fun q : ℕ × V ↦ C_term q.1 q.2 :=
      (summable_prod_of_nonneg fun q ↦ by dsimp [C_term]; positivity).2 ⟨hC_sum_k,
        Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [C_term]; positivity)
          (fun k ↦ by
            simp only [C_term, tsum_mul_left]
            exact (mul_le_mul_of_nonneg_left (lp.tsum_mul_le_mul_norm' h2conj w (f k))
              (norm_nonneg _)).trans_eq (by ring)) (hgf.mul_left ‖w‖)⟩
    have hC_outer : Summable fun x : V ↦ ∑' k : ℕ, C_term k x :=
      (((Equiv.sigmaEquivProd V ℕ).hasSum_iff.2 hC_prod.prod_symm.hasSum).sigma fun x ↦
        (hC_prod.prod_symm.prod_factor x).hasSum).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hC_outer
    simp only [vterm, norm_smul, hinv_eq_B x b, hB_adj_coord x b, starRingEnd_apply, norm_star]
    exact (mul_le_mul_of_nonneg_left (hφ_norm_le x) (norm_nonneg _)).trans_eq
      (by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp [C_term]; ring)
  let vsum : V → MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := fun b ↦ ∑' x : V, vterm b x
  have hvterm_ae (b x : V) :
      ((vterm b x : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
        treePhaseMeasure T q o]
        fun p ↦ T.helgasonKernel q o x p * σ x p *
          helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b := by
    filter_upwards [Lp.coeFn_smul
        (helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b) (Φx x),
      hae_Φx x] with p h1 h2
    rw [h1, Pi.smul_apply, ← h2, smul_eq_mul, mul_comm]
  have hae_vsum (b : V) :
      ((vsum b : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
        treePhaseMeasure T q o]
        fun p ↦ ∑' x : V, T.helgasonKernel q o x p * σ x p *
          helgasonInverse T o q (conjugateSymbolKernel T o q ηstar x) b := by
    obtain ⟨_, h2, _⟩ := lp2_tsum_ae_and_inner T hq hTree hReg o (vterm b) (hvterm_norm_sum b)
    filter_upwards [h2, ae_all_iff.2 (hvterm_ae b)] with p hp htx; rw [hp]; exact tsum_congr htx
  have hlam_int (b : V) : Integrable (lam b) (treePhaseMeasure T q o) :=
    (integrable_inv_helgasonKernel_mul_lp2 hTree (by omega) o b (vsum b)).congr (by
      filter_upwards [hae_vsum b] with p hp; simp only [lam, productSymbol, hp])
  refine ⟨TauCeti.comp_left_mem_nuclearOperators B hA_nuc, hlam_int, ?_, ?_⟩
  · intro b
    obtain ⟨h1, _, _⟩ := lp2_tsum_ae_and_inner T hq hTree hReg o (vterm b) (hvterm_norm_sum b)
    filter_upwards [h1, ae_all_iff.2 (hvterm_ae b)] with p hp htx; exact hp.congr htx
  · refine representsPseudoDiffOp_of_single T (by omega : 1 ≤ q) hTree o hlam_int fun b a ↦ ?_
    rw [pseudoDiffKernel_def]
    have hcongr : (fun p : T.TreeBoundary × ℝ ↦
        T.helgasonKernel q o b p * helgasonConjKernel T q o a p * lam b p) =ᵐ[
          treePhaseMeasure T q o]
        fun p ↦ helgasonConjKernel T q o a p * (vsum b : T.TreeBoundary × ℝ → ℂ) p := by
      filter_upwards [hae_vsum b] with p hp
      simp only [lam, productSymbol, ← hp]
      rw [mul_assoc (T.helgasonKernel q o b p), mul_comm (helgasonConjKernel T q o a p),
        ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (helgasonKernel_ne_zero T (by omega : 1 ≤ q) o b p), one_mul, mul_comm]
    rw [integral_congr_ae hcongr, ← inner_helgasonKernelLp_eq_integral T hq hTree hReg o a]
    obtain ⟨_, _, hinner⟩ := lp2_tsum_ae_and_inner T hq hTree hReg o (vterm b) (hvterm_norm_sum b)
    rw [hinner (kernelLp T q o a)]
    have hterm_inner (x : V) :
        ⟪kernelLp T q o a, vterm b x⟫_ℂ = B (lp.single 2 x 1) b * A (lp.single 2 a 1) x := by
      rw [inner_smul_right, hinv_eq_B x b, inner_helgasonKernelLp_eq_integral T hq hTree hReg o a]
      have hcongr_x : (∫ p : T.TreeBoundary × ℝ, helgasonConjKernel T q o a p *
          (Φx x : T.TreeBoundary × ℝ → ℂ) p ∂(treePhaseMeasure T q o)) =
          pseudoDiffKernel T o q σ x a := by
        rw [pseudoDiffKernel_def]; refine integral_congr_ae ?_
        filter_upwards [hae_Φx x] with p hp; rw [← hp]; ring
      rw [hcongr_x, hA_rep.apply_single a x]
    simp_rw [hterm_inner]
    have hhasSum_A : HasSum (fun x : V ↦
        (A (lp.single 2 a 1) x) • lp.single (E := fun _ : V ↦ ℂ) 2 x 1) (A (lp.single 2 a 1)) := by
      simpa only [← lp.single_smul, smul_eq_mul, mul_one] using
        lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (A (lp.single 2 a 1))
    have hmap_B := (hhasSum_A.map B (ContinuousLinearMap.continuous _)).map
      (lp.evalCLM ℂ (fun _ : V ↦ ℂ) 2 b) (ContinuousLinearMap.continuous _)
    change HasSum (fun x : V ↦
        (B ((A (lp.single 2 a 1) x) • lp.single (E := fun _ : V ↦ ℂ) 2 x 1)) b)
      ((B ∘L A) (lp.single 2 a 1) b) at hmap_B
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm (A (lp.single 2 a 1) _)] at hmap_B
    exact hmap_B.tsum_eq.symm

/-- **Corollary 5.10 (right ideal nuclearity)**: For all $1 \le p \le \infty$, if
$A : \ell^p(V) \toL[\mathbb{C}] \ell^p(V)$ is nuclear and
$B : \ell^p(V) \toL[\mathbb{C}] \ell^p(V)$ is bounded, then $A \circL B$ is nuclear. -/
theorem corollary_comp_nuclear_right_nuclear {V : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    {A B : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p}
    (hA : A ∈ TauCeti.nuclearOperators ℂ _ _) :
    A ∘L B ∈ TauCeti.nuclearOperators ℂ _ _ :=
  TauCeti.comp_right_mem_nuclearOperators hA B

/-- **Corollary 5.10 (symmetric product symbol formula on $\ell^2(\mathfrak{X})$)**: If
$B : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ is nuclear representing $T_\eta$ (with $\eta(x, \cdot)$
integrable for all $x \in V$) and $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ is bounded
representing $T_\sigma$, then setting $\sigma^* = \mathrm{adjointIntegralSymbol}\ T\ q\ o\ \sigma$,
$A \circL B$ is nuclear, `productSymbol T o q η sigmastar b` is integrable for all $b \in V$ (with
a.e. absolutely summable vertex series), and $A \circL B$ represents
$T_{\mathrm{productSymbol}\ T\ o\ q\ \eta\ \sigma^*}$. -/
theorem corollary_product_bounded_nuclear_symbol {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ η : V → T.TreeBoundary × ℝ → ℂ}
    (hη_int : ∀ x : V, Integrable (η x) (treePhaseMeasure T q o))
    {A B : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hB_nuc : B ∈ TauCeti.nuclearOperators ℂ _ _)
    (hB_rep : RepresentsPseudoDiffOp T o q η B)
    (hA_rep : RepresentsPseudoDiffOp T o q σ A) :
    let sigmastar := adjointIntegralSymbol T q o σ
    let lam := productSymbol T o q η sigmastar
    (A ∘L B ∈ TauCeti.nuclearOperators ℂ _ _) ∧
    (∀ b : V, Integrable (lam b) (treePhaseMeasure T q o)) ∧
    (∀ b : V, ∀ᵐ p ∂(treePhaseMeasure T q o),
      Summable fun x : V ↦
        T.helgasonKernel q o x p * η x p *
          helgasonInverse T o q (conjugateSymbolKernel T o q sigmastar x) b) ∧
    RepresentsPseudoDiffOp T o q lam (A ∘L B) :=
  theorem_product_nuclear_bounded_symbol T hq hTree hReg o hη_int hB_nuc hB_rep hA_rep

/-- **Corollary 5.11 (repaired normality criterion)**: For a nuclear operator
$A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ representing $T_\sigma$ (with $\sigma(x, \cdot)$
integrable for all $x \in V$), let $\sigma^* = \mathrm{adjointIntegralSymbol}\ T\ q\ o\ \sigma$.
Then `IsStarNormal A` ($A^\dagger \circL A = A \circL A^\dagger$) holds if and only if the
product symbol `productSymbol T o q σ σ` of $A^\dagger \circL A$ agrees almost everywhere with the
product symbol `productSymbol T o q σstar σstar` of $A \circL A^\dagger$ for every $b \in V$. -/
theorem corollary_nuclear_normal_iff {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ_int : ∀ x : V, Integrable (σ x) (treePhaseMeasure T q o))
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA_nuc : A ∈ TauCeti.nuclearOperators ℂ _ _)
    (hA_rep : RepresentsPseudoDiffOp T o q σ A) :
    let σstar := adjointIntegralSymbol T q o σ
    IsStarNormal A ↔
      ∀ b : V,
        productSymbol T o q σ σ b =ᵐ[treePhaseMeasure T q o]
          productSymbol T o q σstar σstar b := by
  intro σstar
  have hA_adj_nuc : ContinuousLinearMap.adjoint A ∈ TauCeti.nuclearOperators ℂ _ _ := by
    rw [← seqAdjoint_eq_adjoint A]
    exact seqAdjoint_mem_nuclearOperators (by norm_num) (by norm_num) hA_nuc
  obtain ⟨_, hσstar_int, hA_adj_rep, _⟩ :=
    theorem_nuclear_adjoint_integral_formula T hq hTree hReg o hA_rep
  obtain ⟨_, _, hA_adj_adj_rep, _⟩ :=
    theorem_nuclear_adjoint_integral_formula T hq hTree hReg o hA_adj_rep
  obtain ⟨_, hlam1_int, _, hrep1⟩ := theorem_product_nuclear_bounded_symbol T hq hTree hReg o
    hσ_int hA_nuc hA_rep hA_adj_rep
  obtain ⟨_, hlam2_int, _, hrep2⟩ := theorem_product_nuclear_bounded_symbol T hq hTree hReg o
    hσstar_int hA_adj_nuc hA_adj_rep hA_rep
  have hprod1_eq :
      productSymbol T o q σ (adjointIntegralSymbol T q o σstar) = productSymbol T o q σ σ := by
    ext b p
    simp only [productSymbol]
    congr 1
    refine tsum_congr fun x ↦ ?_
    congr 1
    have hinv_eq :
        helgasonInverse T o q
            (conjugateSymbolKernel T o q (adjointIntegralSymbol T q o σstar) x) b =
          helgasonInverse T o q (conjugateSymbolKernel T o q σ x) b := by
      have h1 := star_helgasonInverse_conjugateSymbolKernel T (q := q) (by omega) o
        (adjointIntegralSymbol T q o σstar) x b
      have h2 := star_helgasonInverse_conjugateSymbolKernel T (q := q) (by omega) o σ x b
      have hker_eq :
          pseudoDiffKernel T o q (adjointIntegralSymbol T q o σstar) x b =
            pseudoDiffKernel T o q σ x b := by
        rw [← hA_adj_adj_rep.apply_single b x, ContinuousLinearMap.adjoint_adjoint,
          ← hA_rep.apply_single b x]
      rw [hker_eq, ← h2] at h1
      exact (starRingEnd ℂ).injective h1
    rw [hinv_eq]
  rw [hprod1_eq] at hlam1_int hrep1
  rw [show IsStarNormal A ↔
      ContinuousLinearMap.adjoint A ∘L A = A ∘L ContinuousLinearMap.adjoint A by
    rw [isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]]
  constructor
  · intro hcomm b
    refine ae_eq_of_pseudoDiffKernel_eq T hq hTree hReg o b (hlam1_int b) (hlam2_int b) fun a ↦ ?_
    rw [← hrep1.apply_single a b, ← hrep2.apply_single a b, hcomm]
  · intro hae
    refine lp2_clm_eq_of_single_eq fun a b ↦ ?_
    rw [hrep1.apply_single a b, hrep2.apply_single a b,
      pseudoDiffKernel_def, pseudoDiffKernel_def]
    exact integral_congr_ae (by filter_upwards [hae b] with p hp; rw [hp])

end Papers.arxiv_2111_11685

end
