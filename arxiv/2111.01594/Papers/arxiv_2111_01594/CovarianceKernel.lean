module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.MeanField
public import Papers.arxiv_2111_01594.RefinementODE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Centered Pairwise Covariance, Refinement Kernel, and Integral Decomposition

Definition of `centeredPairCov` and `refinementWKernel`, calculus and CTMC expectation helpers,
population-size-independent covariance error constants (`pairCovWKernelRemConst`,
`pairCovCrossKernelRemConst`, `pairCovTaylorRem2Const`, `pairCovErrorConst`), and the exact
four-integral decomposition `centeredPairCov_sub_refinementW_eq` for Appendix C.2 (`draft.tex:
1185–1202`) of Allmeier and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01594.HeterogeneousPopulation.centeredPairCov`: centered two-point
  covariance $\mathbb{E}[(X_{p_1}(t) - \phi_{p_1}(\mathbf{x}, t))
  (X_{p_2}(t) - \phi_{p_2}(\mathbf{x}, t))]$.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.refinementWKernel`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.contDiff_refinementWKernel`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.refinementW_eq_integral_refinementWKernel`:
  integrand kernel for the covariance refinement matrix $W$.
* `Papers.arxiv_2111_01594.pairCovWKernelRemConst`,
  `Papers.arxiv_2111_01594.pairCovCrossKernelRemConst`,
  `Papers.arxiv_2111_01594.pairCovTaylorRem2Const`,
  `Papers.arxiv_2111_01594.pairCovErrorConst`: $n$-independent covariance remainder constants.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.centeredPairCov_sub_refinementW_eq`:
  exact integral decomposition of `centeredPairCov - refinementW`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

/-! ### 1. Coordinate-Calculus, Sum, and Expectation Helpers -/

section Helpers

/-- Continuity of a finite universal sum of continuous real-valued functions. -/
theorem ce_continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a).fun_add ih
  exact h Finset.univ

/-- Double sum bound over `(Fin n × S)^2` when each term is bounded independently of `S`. -/
theorem ce_sum_prod_state_const {n : ℕ} {S : Type*} [Fintype S]
    {f : (Fin n × S) → (Fin n × S) → ℝ} {g : Fin n → Fin n → ℝ}
    (h : ∀ k₁ s₁ k₂ s₂, |f (k₁, s₁) (k₂, s₂)| ≤ g k₁ k₂) :
    |∑ i : Fin n × S, ∑ j : Fin n × S, f i j| ≤
      (Fintype.card S : ℝ) ^ 2 * ∑ k₁ : Fin n, ∑ k₂ : Fin n, g k₁ k₂ := by
  calc |∑ i : Fin n × S, ∑ j : Fin n × S, f i j|
      ≤ ∑ i : Fin n × S, ∑ j : Fin n × S, |f i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k₁ : Fin n, ∑ s₁ : S, ∑ k₂ : Fin n, ∑ s₂ : S, |f (k₁, s₁) (k₂, s₂)| := by
        simp_rw [Fintype.sum_prod_type]
    _ ≤ ∑ k₁ : Fin n, ∑ _s₁ : S, ∑ k₂ : Fin n, ∑ _s₂ : S, g k₁ k₂ :=
        Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun s₁ _ ↦
          Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun s₂ _ ↦ h k₁ s₁ k₂ s₂
    _ = (Fintype.card S : ℝ) ^ 2 * ∑ k₁ : Fin n, ∑ k₂ : Fin n, g k₁ k₂ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Triple sum bound over `(Fin n × S)^3` when each term is bounded independently of `S`. -/
theorem ce_sum_prod3_state_const {n : ℕ} {S : Type*} [Fintype S]
    {f : (Fin n × S) → (Fin n × S) → (Fin n × S) → ℝ}
    {g : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ k₁ s₁ k₂ s₂ k₃ s₃, |f (k₁, s₁) (k₂, s₂) (k₃, s₃)| ≤ g k₁ k₂ k₃) :
    |∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S, f i j u| ≤
      (Fintype.card S : ℝ) ^ 3 * ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n, g k₁ k₂ k₃ := by
  calc |∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S, f i j u|
      ≤ ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S, |f i j u| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))
    _ = ∑ k₁ : Fin n, ∑ s₁ : S, ∑ k₂ : Fin n, ∑ s₂ : S, ∑ k₃ : Fin n, ∑ s₃ : S,
          |f (k₁, s₁) (k₂, s₂) (k₃, s₃)| := by simp_rw [Fintype.sum_prod_type]
    _ ≤ ∑ k₁ : Fin n, ∑ _s₁ : S, ∑ k₂ : Fin n, ∑ _s₂ : S, ∑ k₃ : Fin n, ∑ _s₃ : S,
          g k₁ k₂ k₃ :=
        Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun s₁ _ ↦
          Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun s₂ _ ↦
            Finset.sum_le_sum fun k₃ _ ↦ Finset.sum_le_sum fun s₃ _ ↦ h k₁ s₁ k₂ s₂ k₃ s₃
    _ = (Fintype.card S : ℝ) ^ 3 * ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n, g k₁ k₂ k₃ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- First coordinate partial derivative of a two-factor product of smooth functions. -/
theorem ce_coordPartial_mul2 {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {a b : (Fin n × S → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (fun y ↦ a y * b y) x =
      coordPartial i a x * b x + a x * coordPartial i b x :=
  coordPartial_mul i (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)

/-- Second coordinate partial derivative of a two-factor product of smooth functions. -/
theorem ce_coordPartial2_mul2 {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {a b : (Fin n × S → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i j : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (coordPartial j (fun y ↦ a y * b y)) x =
      coordPartial i (coordPartial j a) x * b x +
      coordPartial j a x * coordPartial i b x +
      coordPartial i a x * coordPartial j b x +
      a x * coordPartial i (coordPartial j b) x := by
  have ha1 : ContDiff ℝ ∞ (coordPartial j a) := ContDiff.coordPartial ha
  have hb1 : ContDiff ℝ ∞ (coordPartial j b) := ContDiff.coordPartial hb
  have hfn : coordPartial j (fun y ↦ a y * b y) =
      fun y ↦ coordPartial j a y * b y + a y * coordPartial j b y :=
    funext fun y ↦ ce_coordPartial_mul2 ha hb j y
  rw [hfn, coordPartial_add i ((ha1.mul hb).differentiable (by simp) x)
      ((ha.mul hb1).differentiable (by simp) x),
    ce_coordPartial_mul2 ha1 hb i x, ce_coordPartial_mul2 ha hb1 i x]
  ring

/-- Third coordinate partial derivative of a two-factor product of smooth functions. -/
theorem ce_coordPartial3_mul2 {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {a b : (Fin n × S → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i j w : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (coordPartial j (coordPartial w (fun y ↦ a y * b y))) x =
      coordPartial i (coordPartial j (coordPartial w a)) x * b x +
      coordPartial j (coordPartial w a) x * coordPartial i b x +
      coordPartial i (coordPartial w a) x * coordPartial j b x +
      coordPartial w a x * coordPartial i (coordPartial j b) x +
      coordPartial i (coordPartial j a) x * coordPartial w b x +
      coordPartial j a x * coordPartial i (coordPartial w b) x +
      coordPartial i a x * coordPartial j (coordPartial w b) x +
      a x * coordPartial i (coordPartial j (coordPartial w b)) x := by
  have ha1 (u) : ContDiff ℝ ∞ (coordPartial u a) := ContDiff.coordPartial ha
  have hb1 (u) : ContDiff ℝ ∞ (coordPartial u b) := ContDiff.coordPartial hb
  have ha2 (u v) : ContDiff ℝ ∞ (coordPartial u (coordPartial v a)) :=
    ContDiff.coordPartial (ha1 v)
  have hb2 (u v) : ContDiff ℝ ∞ (coordPartial u (coordPartial v b)) :=
    ContDiff.coordPartial (hb1 v)
  have hfn : coordPartial j (coordPartial w (fun y ↦ a y * b y)) =
      fun y ↦ (coordPartial j (coordPartial w a) y * b y +
        coordPartial w a y * coordPartial j b y) +
        (coordPartial j a y * coordPartial w b y +
        a y * coordPartial j (coordPartial w b) y) :=
    funext fun y ↦ by rw [ce_coordPartial2_mul2 ha hb j w y]; ring
  have h12 : ContDiff ℝ ∞ (fun y ↦ coordPartial j (coordPartial w a) y * b y +
      coordPartial w a y * coordPartial j b y) :=
    ((ha2 j w).mul hb).add ((ha1 w).mul (hb1 j))
  have h34 : ContDiff ℝ ∞ (fun y ↦ coordPartial j a y * coordPartial w b y +
      a y * coordPartial j (coordPartial w b) y) :=
    ((ha1 j).mul (hb1 w)).add (ha.mul (hb2 j w))
  rw [hfn, coordPartial_add i (h12.differentiable (by simp) x) (h34.differentiable (by simp) x),
    coordPartial_add i (((ha2 j w).mul hb).differentiable (by simp) x)
      (((ha1 w).mul (hb1 j)).differentiable (by simp) x),
    coordPartial_add i (((ha1 j).mul (hb1 w)).differentiable (by simp) x)
      ((ha.mul (hb2 j w)).differentiable (by simp) x),
    ce_coordPartial_mul2 (ha2 j w) hb i x, ce_coordPartial_mul2 (ha1 w) (hb1 j) i x,
    ce_coordPartial_mul2 (ha1 j) (hb1 w) i x, ce_coordPartial_mul2 ha (hb2 j w) i x]
  ring

/-- First coordinate partial derivative of a three-factor product of smooth functions. -/
theorem ce_coordPartial_mul3 {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {a b c : (Fin n × S → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (i : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (fun y ↦ a y * b y * c y) x =
      coordPartial i a x * b x * c x + a x * coordPartial i b x * c x +
        a x * b x * coordPartial i c x := by
  rw [ce_coordPartial_mul2 (ha.mul hb) hc i x, ce_coordPartial_mul2 ha hb i x]; ring

/-- Second coordinate partial derivative of a three-factor product of smooth functions. -/
theorem ce_coordPartial2_mul3 {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {a b c : (Fin n × S → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (i j : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (coordPartial j (fun y ↦ a y * b y * c y)) x =
      (coordPartial i (coordPartial j a) x * b x * c x +
       coordPartial j a x * coordPartial i b x * c x +
       coordPartial j a x * b x * coordPartial i c x) +
      (coordPartial i a x * coordPartial j b x * c x +
       a x * coordPartial i (coordPartial j b) x * c x +
       a x * coordPartial j b x * coordPartial i c x) +
      (coordPartial i a x * b x * coordPartial j c x +
       a x * coordPartial i b x * coordPartial j c x +
       a x * b x * coordPartial i (coordPartial j c) x) := by
  have ha1 := ContDiff.coordPartial (i := j) ha
  have hb1 := ContDiff.coordPartial (i := j) hb
  have hc1 := ContDiff.coordPartial (i := j) hc
  have hfn : coordPartial j (fun y ↦ a y * b y * c y) =
      fun y ↦ coordPartial j a y * b y * c y + a y * coordPartial j b y * c y +
        a y * b y * coordPartial j c y :=
    funext fun y ↦ ce_coordPartial_mul3 ha hb hc j y
  have h12 : ContDiff ℝ ∞ (fun y ↦ coordPartial j a y * b y * c y +
      a y * coordPartial j b y * c y) :=
    ((ha1.mul hb).mul hc).add ((ha.mul hb1).mul hc)
  have h3 : ContDiff ℝ ∞ (fun y ↦ a y * b y * coordPartial j c y) := (ha.mul hb).mul hc1
  rw [hfn, coordPartial_add i (h12.differentiable (by simp) x) (h3.differentiable (by simp) x),
    coordPartial_add i (((ha1.mul hb).mul hc).differentiable (by simp) x)
      (((ha.mul hb1).mul hc).differentiable (by simp) x),
    ce_coordPartial_mul3 ha1 hb hc i x, ce_coordPartial_mul3 ha hb1 hc i x,
    ce_coordPartial_mul3 ha hb hc1 i x]

/-- First-order chain rule for composing a smooth observable with `M.meanFieldFlow`. -/
theorem ce_coordPartial_comp_flow {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin n × S) (x : Fin n × S → ℝ) (t : ℝ) :
    coordPartial i (fun y ↦ g (M.meanFieldFlow y t)) x =
      ∑ u : Fin n × S,
        coordPartial u g (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x :=
  coordPartial_comp i (hg.differentiable (by simp) _)
    fun u ↦ (M.contDiff_meanFieldFlow_apply t u).differentiable (by simp) x

/-- Second-order chain rule for composing a smooth observable with `M.meanFieldFlow`. -/
theorem ce_coordPartial2_comp_flow {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (j i : Fin n × S) (x : Fin n × S → ℝ) (t : ℝ) :
    coordPartial j (coordPartial i (fun y ↦ g (M.meanFieldFlow y t))) x =
      (∑ u : Fin n × S, ∑ v : Fin n × S,
        coordPartial v (coordPartial u g) (M.meanFieldFlow x t) *
          coordPartial i (fun y ↦ M.meanFieldFlow y t u) x *
          coordPartial j (fun y ↦ M.meanFieldFlow y t v) x) +
      ∑ u : Fin n × S,
        coordPartial u g (M.meanFieldFlow x t) *
          coordPartial j (coordPartial i (fun y ↦ M.meanFieldFlow y t u)) x := by
  have hfn : coordPartial i (fun y ↦ g (M.meanFieldFlow y t)) =
      fun y ↦ ∑ u : Fin n × S,
        coordPartial u g (M.meanFieldFlow y t) *
          coordPartial i (fun z ↦ M.meanFieldFlow z t u) y :=
    funext fun y ↦ ce_coordPartial_comp_flow M hg i y t
  have hterm (u : Fin n × S) (y : Fin n × S → ℝ) : DifferentiableAt ℝ
      (fun z ↦ coordPartial u g (M.meanFieldFlow z t) *
        coordPartial i (fun w ↦ M.meanFieldFlow w t u) z) y :=
    (((ContDiff.coordPartial hg).comp (M.contDiff_meanFieldFlow t)).differentiable
      (by simp) y).mul
      ((ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply t u)).differentiable (by simp) y)
  rw [hfn, coordPartial_sum j Finset.univ fun u _ ↦ hterm u x]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcu : ContDiff ℝ ∞ (fun z ↦ coordPartial u g (M.meanFieldFlow z t)) :=
    (ContDiff.coordPartial hg).comp (M.contDiff_meanFieldFlow t)
  have hdu : ContDiff ℝ ∞ (fun z ↦ coordPartial i (fun w ↦ M.meanFieldFlow w t u) z) :=
    ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply t u)
  rw [ce_coordPartial_mul2 hcu hdu j x,
    ce_coordPartial_comp_flow M (ContDiff.coordPartial hg) j x t, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Continuity in time of `M.ctmcExpect cfg₀ r (G r)` for time-dependent continuous `G`. -/
theorem ce_continuous_ctmcExpect_timeDep {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S)
    {G : ℝ → (Fin n → S) → ℝ} (hG : ∀ cfg, Continuous (fun r ↦ G r cfg)) :
    Continuous (fun r ↦ M.ctmcExpect cfg₀ r (G r)) := by
  simp_rw [fun r ↦ M.ctmcExpect_eq_sum_transitionProb cfg₀ r (G r)]
  refine ce_continuous_sum_univ fun cfg ↦ ?_
  have htr : Continuous (fun r ↦ M.transitionProb cfg₀ r cfg) := by
    have heq : (fun r ↦ M.transitionProb cfg₀ r cfg) =
        fun r ↦ M.ctmcExpect cfg₀ r (fun c ↦ if c = cfg then 1 else 0) := by
      ext r; rw [M.ctmcExpect_eq_sum_transitionProb]; simp
    rw [heq]; exact M.continuous_ctmcExpect cfg₀ _
  exact htr.mul (hG cfg)

/-- Linearity of `M.ctmcExpect` over finite sums. -/
theorem ce_ctmcExpect_sum {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    {ι : Type*} (u : Finset ι) (f : ι → (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ a ∈ u, f a cfg) =
      ∑ a ∈ u, M.ctmcExpect cfg₀ t (f a) := by
  simp_rw [M.ctmcExpect_eq_sum_transitionProb, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Nonnegativity of `M.ctmcExpect` for `0 ≤ t` and nonnegative observables. -/
theorem ce_ctmcExpect_nonneg {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    {g : (Fin n → S) → ℝ} (hg : ∀ cfg, 0 ≤ g cfg) : 0 ≤ M.ctmcExpect cfg₀ t g := by
  rw [M.ctmcExpect_eq_sum_transitionProb]
  exact Finset.sum_nonneg fun cfg _ ↦ mul_nonneg (M.transitionProb_nonneg cfg₀ ht cfg) (hg cfg)

/-- Monotonicity of `M.ctmcExpect` for `0 ≤ t`. -/
theorem ce_ctmcExpect_le_ctmcExpect {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    {f g : (Fin n → S) → ℝ} (hfg : ∀ cfg, f cfg ≤ g cfg) :
    M.ctmcExpect cfg₀ t f ≤ M.ctmcExpect cfg₀ t g := by
  rw [M.ctmcExpect_eq_sum_transitionProb, M.ctmcExpect_eq_sum_transitionProb]
  exact Finset.sum_le_sum fun cfg _ ↦
    mul_le_mul_of_nonneg_left (hfg cfg) (M.transitionProb_nonneg cfg₀ ht cfg)

end Helpers

/-! ### 2. Centered Two-Point Covariance and Refinement Kernel -/

namespace HeterogeneousPopulation

section CenteredCovariance

variable {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- Centered two-point covariance
$\mathbb{E}[(X_{p_1}(t) - \phi_{p_1}(\mathbf{x}_0, t))
(X_{p_2}(t) - \phi_{p_2}(\mathbf{x}_0, t))]$ around the mean-field flow (Appendix C.2). -/
def centeredPairCov (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (p₁ p₂ : Fin n × S) : ℝ :=
  M.ctmcExpect cfg₀ t (fun cfg ↦
    (binaryState cfg p₁ - M.meanFieldFlow (binaryState cfg₀) t p₁) *
      (binaryState cfg p₂ - M.meanFieldFlow (binaryState cfg₀) t p₂))

/-- Definitional expansion of `centeredPairCov`. -/
theorem centeredPairCov_def (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (p₁ p₂ : Fin n × S) :
    M.centeredPairCov cfg₀ t p₁ p₂ =
      M.ctmcExpect cfg₀ t (fun cfg ↦
        (binaryState cfg p₁ - M.meanFieldFlow (binaryState cfg₀) t p₁) *
          (binaryState cfg p₂ - M.meanFieldFlow (binaryState cfg₀) t p₂)) := by rfl

/-- Symmetry `centeredPairCov M cfg₀ t p₁ p₂ = centeredPairCov M cfg₀ t p₂ p₁`. -/
theorem centeredPairCov_symm (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (p₁ p₂ : Fin n × S) :
    M.centeredPairCov cfg₀ t p₁ p₂ = M.centeredPairCov cfg₀ t p₂ p₁ := by
  simp_rw [centeredPairCov_def, mul_comm]

/-- Vanishing at $t = 0$: `M.centeredPairCov cfg₀ 0 p₁ p₂ = 0`. -/
@[simp, grind =] theorem centeredPairCov_zero (M : HeterogeneousPopulation n S dMax)
    (cfg₀ : Fin n → S) (p₁ p₂ : Fin n × S) :
    M.centeredPairCov cfg₀ 0 p₁ p₂ = 0 := by
  simp [centeredPairCov_def]

/-- Integrand kernel for the covariance refinement matrix $W$:
$\sum_{i, j} Q_{i, j}(\mathbf{y}) \frac{\partial \phi_{p_1}}{\partial x_i}(\mathbf{y}, u)
\frac{\partial \phi_{p_2}}{\partial x_j}(\mathbf{y}, u)$. -/
def refinementWKernel (M : HeterogeneousPopulation n S dMax) (y : Fin n × S → ℝ) (u : ℝ)
    (p₁ p₂ : Fin n × S) : ℝ :=
  ∑ i : Fin n × S, ∑ j : Fin n × S,
    M.covTensor y i j *
      coordPartial i (fun z ↦ M.meanFieldFlow z u p₁) y *
      coordPartial j (fun z ↦ M.meanFieldFlow z u p₂) y

/-- Definitional expansion of `refinementWKernel`. -/
theorem refinementWKernel_def (M : HeterogeneousPopulation n S dMax) (y : Fin n × S → ℝ) (u : ℝ)
    (p₁ p₂ : Fin n × S) :
    M.refinementWKernel y u p₁ p₂ =
      ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor y i j *
          coordPartial i (fun z ↦ M.meanFieldFlow z u p₁) y *
          coordPartial j (fun z ↦ M.meanFieldFlow z u p₂) y := by rfl

/-- At `u = 0`, `M.refinementWKernel y 0 p₁ p₂` reduces to `M.covTensor y p₁ p₂`. -/
@[simp, grind =] theorem refinementWKernel_zero (M : HeterogeneousPopulation n S dMax)
    (y : Fin n × S → ℝ) (p₁ p₂ : Fin n × S) :
    M.refinementWKernel y 0 p₁ p₂ = M.covTensor y p₁ p₂ := by
  simp only [refinementWKernel_def, M.coordPartial_meanFieldFlow_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Smoothness (`C^∞`) of `y ↦ M.refinementWKernel y u p₁ p₂`. -/
theorem contDiff_refinementWKernel (M : HeterogeneousPopulation n S dMax) (u : ℝ)
    (p₁ p₂ : Fin n × S) : ContDiff ℝ ∞ (fun y ↦ M.refinementWKernel y u p₁ p₂) := by
  rw [funext fun y ↦ M.refinementWKernel_def y u p₁ p₂]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((M.contDiff_covTensor i j).mul
      (ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply u p₁))).mul
      (ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply u p₂))

/-- Integral representation of `M.refinementW x t p₁ p₂` in terms of `M.refinementWKernel`. -/
theorem refinementW_eq_integral_refinementWKernel (M : HeterogeneousPopulation n S dMax)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) {t : ℝ} (ht : 0 ≤ t)
    (p₁ p₂ : Fin n × S) :
    M.refinementW x t p₁ p₂ =
      ∫ τ in (0 : ℝ)..t, M.refinementWKernel (M.meanFieldFlow x τ) (t - τ) p₁ p₂ := by
  simpa [refinementWKernel_def] using M.refinementW_eq_integral hx ht p₁ p₂

/-- Continuity in `τ` of `M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel ...)`. -/
theorem continuous_ctmcExpect_refinementWKernel (M : HeterogeneousPopulation n S dMax)
    (cfg₀ : Fin n → S) (t : ℝ) (p₁ p₂ : Fin n × S) :
    Continuous (fun τ : ℝ ↦
      M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂)) := by
  simp_rw [refinementWKernel_def]
  refine ce_continuous_ctmcExpect_timeDep M cfg₀ fun cfg ↦
    ce_continuous_sum_univ fun i ↦ ce_continuous_sum_univ fun j ↦ ?_
  have hp (k p : Fin n × S) : Continuous (fun τ : ℝ ↦
      coordPartial k (fun z ↦ M.meanFieldFlow z (t - τ) p) (binaryState cfg)) :=
    (ContDiff.coordPartial_fst (Φ := fun y r ↦ M.meanFieldFlow y r p)
      (M.contDiff_meanFieldFlow_apply_uncurry p)).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  exact (continuous_const.mul (hp i p₁)).mul (hp j p₂)

/-- Continuity in `τ` of `M.refinementWKernel (M.meanFieldFlow x₀ τ) (t - τ) p₁ p₂`. -/
theorem continuous_refinementWKernel_flow (M : HeterogeneousPopulation n S dMax)
    (x₀ : Fin n × S → ℝ) (t : ℝ) (p₁ p₂ : Fin n × S) :
    Continuous (fun τ : ℝ ↦ M.refinementWKernel (M.meanFieldFlow x₀ τ) (t - τ) p₁ p₂) := by
  simp_rw [refinementWKernel_def]
  refine ce_continuous_sum_univ fun i ↦ ce_continuous_sum_univ fun j ↦ ?_
  have hfl : Continuous (fun τ : ℝ ↦ M.meanFieldFlow x₀ τ) :=
    M.continuous_meanFieldFlow.comp (continuous_const.prodMk continuous_id)
  have hp (k p : Fin n × S) : Continuous (fun τ : ℝ ↦
      coordPartial k (fun z ↦ M.meanFieldFlow z (t - τ) p) (M.meanFieldFlow x₀ τ)) :=
    (ContDiff.coordPartial_fst (Φ := fun y r ↦ M.meanFieldFlow y r p)
      (M.contDiff_meanFieldFlow_apply_uncurry p)).continuous.comp
      (hfl.prodMk (continuous_const.sub continuous_id))
  exact (((M.contDiff_covTensor i j).continuous.comp hfl).mul (hp i p₁)).mul (hp j p₂)

end CenteredCovariance

end HeterogeneousPopulation

/-! ### 3. Population-Size-Independent Covariance Expansion Constants -/

/-- Population-size-independent error constant for the `refinementWKernel` comparison term. -/
def pairCovWKernelRemConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((cardS : ℝ) ^ 5 *
    (864 * covConstNat cardS dMax rBar 0 * covConstNat cardS dMax rBar 1 *
       phiDerivConst1 cardS dMax rBar t ^ 2 * phiDerivConst2 cardS dMax rBar t +
     272 * covConstNat cardS dMax rBar 0 ^ 2 *
       phiDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t ^ 2) +
  9 * (cardS : ℝ) ^ 6 * covConstNat cardS dMax rBar 0 * phiDerivConst1 cardS dMax rBar t ^ 2 *
    (135 * covConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t ^ 2 +
     1260 * covConstNat cardS dMax rBar 1 *
       phiDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t +
     100 * covConstNat cardS dMax rBar 0 *
       phiDerivConst1 cardS dMax rBar t * phiDerivConst3 cardS dMax rBar t +
     136 * covConstNat cardS dMax rBar 0 * phiDerivConst2 cardS dMax rBar t ^ 2))

/-- Definitional expansion of `pairCovWKernelRemConst`. -/
theorem pairCovWKernelRemConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    pairCovWKernelRemConst cardS dMax rBar t =
      (1 / 2 : ℝ) * ((cardS : ℝ) ^ 5 *
        (864 * covConstNat cardS dMax rBar 0 * covConstNat cardS dMax rBar 1 *
           phiDerivConst1 cardS dMax rBar t ^ 2 * phiDerivConst2 cardS dMax rBar t +
         272 * covConstNat cardS dMax rBar 0 ^ 2 *
           phiDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t ^ 2) +
      9 * (cardS : ℝ) ^ 6 * covConstNat cardS dMax rBar 0 * phiDerivConst1 cardS dMax rBar t ^ 2 *
        (135 * covConstNat cardS dMax rBar 2 * phiDerivConst1 cardS dMax rBar t ^ 2 +
         1260 * covConstNat cardS dMax rBar 1 *
           phiDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t +
         100 * covConstNat cardS dMax rBar 0 *
           phiDerivConst1 cardS dMax rBar t * phiDerivConst3 cardS dMax rBar t +
         136 * covConstNat cardS dMax rBar 0 *
           phiDerivConst2 cardS dMax rBar t ^ 2)) := by rfl

/-- Nonnegativity of `pairCovWKernelRemConst` for `0 ≤ rBar`. -/
theorem pairCovWKernelRemConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ pairCovWKernelRemConst cardS dMax rBar t := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_nonneg cardS dMax hrBar t
  have := phiDerivConst2_nonneg cardS dMax hrBar t
  have := phiDerivConst3_nonneg cardS dMax hrBar t
  rw [pairCovWKernelRemConst_def]; positivity

/-- Monotonicity of `pairCovWKernelRemConst` in `t` for `0 ≤ rBar`. -/
theorem pairCovWKernelRemConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    pairCovWKernelRemConst cardS dMax rBar t₁ ≤ pairCovWKernelRemConst cardS dMax rBar t₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 1
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 2
  have := phiDerivConst1_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_nonneg cardS dMax hrBar t₂
  have := phiDerivConst2_nonneg cardS dMax hrBar t₁
  have := phiDerivConst2_nonneg cardS dMax hrBar t₂
  have := phiDerivConst3_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_mono cardS dMax hrBar ht
  have := phiDerivConst2_mono cardS dMax hrBar ht
  have := phiDerivConst3_mono cardS dMax hrBar ht
  rw [pairCovWKernelRemConst_def, pairCovWKernelRemConst_def]; gcongr

/-- Population-size-independent error constant for the cross `refinementKernel * Δφ` terms. -/
def pairCovCrossKernelRemConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (8 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
    (6 * (cardS : ℝ) ^ 2 * phiDerivConst1 cardS dMax rBar t ^ 2 *
       refinementKernelDerivConst2 cardS dMax rBar t +
     3 * (cardS : ℝ) * refinementKernelDerivConst1 cardS dMax rBar t *
       phiDerivConst2 cardS dMax rBar t +
     refinementKernelConst cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t) +
   54 * (cardS : ℝ) ^ 3 * covConstNat cardS dMax rBar 0 *
     phiDerivConst1 cardS dMax rBar t ^ 2 * refinementKernelDerivConst1 cardS dMax rBar t)

/-- Definitional expansion of `pairCovCrossKernelRemConst`. -/
theorem pairCovCrossKernelRemConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    pairCovCrossKernelRemConst cardS dMax rBar t =
      (1 / 2 : ℝ) * (8 * (cardS : ℝ) ^ 2 * covConstNat cardS dMax rBar 0 *
        (6 * (cardS : ℝ) ^ 2 * phiDerivConst1 cardS dMax rBar t ^ 2 *
           refinementKernelDerivConst2 cardS dMax rBar t +
         3 * (cardS : ℝ) * refinementKernelDerivConst1 cardS dMax rBar t *
           phiDerivConst2 cardS dMax rBar t +
         refinementKernelConst cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t) +
       54 * (cardS : ℝ) ^ 3 * covConstNat cardS dMax rBar 0 *
         phiDerivConst1 cardS dMax rBar t ^ 2 *
         refinementKernelDerivConst1 cardS dMax rBar t) := by rfl

/-- Nonnegativity of `pairCovCrossKernelRemConst` for `0 ≤ rBar`. -/
theorem pairCovCrossKernelRemConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    (t : ℝ) : 0 ≤ pairCovCrossKernelRemConst cardS dMax rBar t := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst1_nonneg cardS dMax hrBar t
  have := phiDerivConst2_nonneg cardS dMax hrBar t
  have := refinementKernelConst_nonneg cardS dMax hrBar t
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar t
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar t
  rw [pairCovCrossKernelRemConst_def]; positivity

/-- Monotonicity of `pairCovCrossKernelRemConst` in `t` for `0 ≤ rBar`. -/
theorem pairCovCrossKernelRemConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    pairCovCrossKernelRemConst cardS dMax rBar t₁ ≤
      pairCovCrossKernelRemConst cardS dMax rBar t₂ := by
  have := covConstNat_nonneg (cardS := cardS) (dMax := dMax) hrBar 0
  have := phiDerivConst1_nonneg cardS dMax hrBar t₁
  have := phiDerivConst2_nonneg cardS dMax hrBar t₁
  have := phiDerivConst2_nonneg cardS dMax hrBar t₂
  have := refinementKernelConst_nonneg cardS dMax hrBar t₁
  have := refinementKernelConst_nonneg cardS dMax hrBar t₂
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar t₁
  have := refinementKernelDerivConst1_nonneg cardS dMax hrBar t₂
  have := refinementKernelDerivConst2_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_mono cardS dMax hrBar ht
  have := phiDerivConst2_mono cardS dMax hrBar ht
  have := refinementKernelConst_mono cardS dMax hrBar ht
  have := refinementKernelDerivConst1_mono cardS dMax hrBar ht
  have := refinementKernelDerivConst2_mono cardS dMax hrBar ht
  rw [pairCovCrossKernelRemConst_def, pairCovCrossKernelRemConst_def]; gcongr

/-- Population-size-independent error constant for the second-order Taylor remainder `R₂` of
the centered two-point observable. -/
def pairCovTaylorRem2Const (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  (cardS : ℝ) ^ 3 * (rBar * (dMax : ℝ) ^ 4 * (cardS : ℝ) ^ (2 * dMax)) *
    (42 * phiDerivConst3 cardS dMax rBar t +
     126 * phiDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t)

/-- Definitional expansion of `pairCovTaylorRem2Const`. -/
theorem pairCovTaylorRem2Const_def (cardS dMax : ℕ) (rBar t : ℝ) :
    pairCovTaylorRem2Const cardS dMax rBar t =
      (cardS : ℝ) ^ 3 * (rBar * (dMax : ℝ) ^ 4 * (cardS : ℝ) ^ (2 * dMax)) *
        (42 * phiDerivConst3 cardS dMax rBar t +
         126 * phiDerivConst1 cardS dMax rBar t * phiDerivConst2 cardS dMax rBar t) := by rfl

/-- Nonnegativity of `pairCovTaylorRem2Const` for `0 ≤ rBar`. -/
theorem pairCovTaylorRem2Const_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ pairCovTaylorRem2Const cardS dMax rBar t := by
  have := phiDerivConst1_nonneg cardS dMax hrBar t
  have := phiDerivConst2_nonneg cardS dMax hrBar t
  have := phiDerivConst3_nonneg cardS dMax hrBar t
  rw [pairCovTaylorRem2Const_def]; positivity

/-- Monotonicity of `pairCovTaylorRem2Const` in `t` for `0 ≤ rBar`. -/
theorem pairCovTaylorRem2Const_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    pairCovTaylorRem2Const cardS dMax rBar t₁ ≤ pairCovTaylorRem2Const cardS dMax rBar t₂ := by
  have := phiDerivConst1_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_nonneg cardS dMax hrBar t₂
  have := phiDerivConst2_nonneg cardS dMax hrBar t₁
  have := phiDerivConst1_mono cardS dMax hrBar ht
  have := phiDerivConst2_mono cardS dMax hrBar ht
  have := phiDerivConst3_mono cardS dMax hrBar ht
  rw [pairCovTaylorRem2Const_def, pairCovTaylorRem2Const_def]; gcongr

/-- Population-size-independent constant bounding
`|M.centeredPairCov cfg₀ t (k₁, s₁) (k₂, s₂) - M.refinementW (binaryState cfg₀) t (k₁, s₁)
(k₂, s₂)|` by `pairCovErrorConst (Fintype.card S) dMax rBar t * (interactionWeight k₁ k₂ / n)`
(Appendix C.2, `draft.tex:1187–1193`). -/
def pairCovErrorConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  max t 0 ^ 2 *
    (pairCovWKernelRemConst cardS dMax rBar t + pairCovCrossKernelRemConst cardS dMax rBar t) +
  max t 0 * pairCovTaylorRem2Const cardS dMax rBar t

/-- Definitional expansion of `pairCovErrorConst`. -/
theorem pairCovErrorConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    pairCovErrorConst cardS dMax rBar t =
      max t 0 ^ 2 *
        (pairCovWKernelRemConst cardS dMax rBar t + pairCovCrossKernelRemConst cardS dMax rBar t) +
      max t 0 * pairCovTaylorRem2Const cardS dMax rBar t := by rfl

/-- Nonnegativity of `pairCovErrorConst` for `0 ≤ rBar`. -/
theorem pairCovErrorConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ pairCovErrorConst cardS dMax rBar t := by
  have := pairCovWKernelRemConst_nonneg cardS dMax hrBar t
  have := pairCovCrossKernelRemConst_nonneg cardS dMax hrBar t
  have := pairCovTaylorRem2Const_nonneg cardS dMax hrBar t
  rw [pairCovErrorConst_def]; positivity

/-- Monotonicity of `pairCovErrorConst` in `t` for `0 ≤ rBar`. -/
theorem pairCovErrorConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    pairCovErrorConst cardS dMax rBar t₁ ≤ pairCovErrorConst cardS dMax rBar t₂ := by
  have := pairCovWKernelRemConst_nonneg cardS dMax hrBar t₁
  have := pairCovCrossKernelRemConst_nonneg cardS dMax hrBar t₁
  have := pairCovTaylorRem2Const_nonneg cardS dMax hrBar t₁
  have := pairCovWKernelRemConst_mono cardS dMax hrBar ht
  have := pairCovCrossKernelRemConst_mono cardS dMax hrBar ht
  have := pairCovTaylorRem2Const_mono cardS dMax hrBar ht
  have := max_le_max_right 0 ht
  rw [pairCovErrorConst_def, pairCovErrorConst_def]; gcongr

/-! ### 4. Four-Integral Decomposition of `centeredPairCov - refinementW` -/

namespace HeterogeneousPopulation

section CenteredCovarianceDecomposition

variable {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- Exact four-integral decomposition of
`M.centeredPairCov cfg₀ t p₁ p₂ - M.refinementW (binaryState cfg₀) t p₁ p₂` into the
`refinementWKernel` comparison integral, two symmetric `refinementKernel * Δφ` cross integrals,
and the second-order Taylor remainder `R₂` integral (Appendix C.2, `draft.tex:1185–1193`). -/
theorem centeredPairCov_sub_refinementW_eq (M : HeterogeneousPopulation n S dMax)
    (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) (p₁ p₂ : Fin n × S) :
    M.centeredPairCov cfg₀ t p₁ p₂ - M.refinementW (binaryState cfg₀) t p₁ p₂ =
      (∫ τ in (0 : ℝ)..t,
        (M.ctmcExpect cfg₀ τ (fun cfg ↦ M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂) -
          M.refinementWKernel (M.meanFieldFlow (binaryState cfg₀) τ) (t - τ) p₁ p₂)) +
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t,
        M.ctmcExpect cfg₀ τ (fun cfg ↦
          M.refinementKernel (binaryState cfg) (t - τ) p₁ *
            (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ -
              M.meanFieldFlow (binaryState cfg₀) t p₂))) +
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t,
        M.ctmcExpect cfg₀ τ (fun cfg ↦
          (M.meanFieldFlow (binaryState cfg) (t - τ) p₁ -
            M.meanFieldFlow (binaryState cfg₀) t p₁) *
            M.refinementKernel (binaryState cfg) (t - τ) p₂)) +
      ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          taylorRemainder2 (fun y ↦
            (M.meanFieldFlow y (t - τ) p₁ - M.meanFieldFlow (binaryState cfg₀) t p₁) *
              (M.meanFieldFlow y (t - τ) p₂ - M.meanFieldFlow (binaryState cfg₀) t p₂))
            (binaryState cfg) (binaryState cfg')) := by
  let x₀ := binaryState cfg₀
  let c₁ := M.meanFieldFlow x₀ t p₁
  let c₂ := M.meanFieldFlow x₀ t p₂
  let hQ : (Fin n × S → ℝ) → ℝ := fun y ↦ (y p₁ - c₁) * (y p₂ - c₂)
  have hhQ : ContDiff ℝ ∞ hQ :=
    ((contDiff_apply ℝ (fun _ ↦ ℝ) p₁).sub contDiff_const).mul
      ((contDiff_apply ℝ (fun _ ↦ ℝ) p₂).sub contDiff_const)
  have hgen := M.ctmcExpect_sub_eq_integral_quad_add_taylorRemainder2 hhQ cfg₀ t
  have hlhs : M.ctmcExpect cfg₀ t (fun cfg ↦ hQ (binaryState cfg)) - hQ (M.meanFieldFlow x₀ t) =
      M.centeredPairCov cfg₀ t p₁ p₂ := by
    have h0 : hQ (M.meanFieldFlow x₀ t) = 0 := by simp [hQ, c₁]
    rw [h0, sub_zero]; rfl
  rw [hlhs] at hgen
  have hquad_pt (τ : ℝ) (cfg : Fin n → S) :
      (1 / 2 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          coordPartial i (coordPartial j (fun y ↦ hQ (M.meanFieldFlow y (t - τ))))
            (binaryState cfg)) =
        M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂ +
        (1 / 2 : ℝ) * (M.refinementKernel (binaryState cfg) (t - τ) p₁ *
          (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ - c₂)) +
        (1 / 2 : ℝ) * ((M.meanFieldFlow (binaryState cfg) (t - τ) p₁ - c₁) *
          M.refinementKernel (binaryState cfg) (t - τ) p₂) := by
    let A : (Fin n × S → ℝ) → ℝ := fun y ↦ M.meanFieldFlow y (t - τ) p₁ - c₁
    let B : (Fin n × S → ℝ) → ℝ := fun y ↦ M.meanFieldFlow y (t - τ) p₂ - c₂
    have hA : ContDiff ℝ ∞ A := (M.contDiff_meanFieldFlow_apply (t - τ) p₁).sub contDiff_const
    have hB : ContDiff ℝ ∞ B := (M.contDiff_meanFieldFlow_apply (t - τ) p₂).sub contDiff_const
    have hA1 (i : Fin n × S) (y : Fin n × S → ℝ) :
        coordPartial i A y = coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₁) y := by
      have hd := (M.contDiff_meanFieldFlow_apply (t - τ) p₁).differentiable (by simp) y
      rw [show A = fun z ↦ M.meanFieldFlow z (t - τ) p₁ - c₁ from rfl,
        coordPartial_sub i hd (differentiableAt_const _), coordPartial_const, sub_zero]
    have hB1 (i : Fin n × S) (y : Fin n × S → ℝ) :
        coordPartial i B y = coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₂) y := by
      have hd := (M.contDiff_meanFieldFlow_apply (t - τ) p₂).differentiable (by simp) y
      rw [show B = fun z ↦ M.meanFieldFlow z (t - τ) p₂ - c₂ from rfl,
        coordPartial_sub i hd (differentiableAt_const _), coordPartial_const, sub_zero]
    have hA2 (i j : Fin n × S) (y : Fin n × S → ℝ) :
        coordPartial i (coordPartial j A) y =
          coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₁)) y := by
      have : coordPartial j A = coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₁) :=
        funext (hA1 j)
      rw [this]
    have hB2 (i j : Fin n × S) (y : Fin n × S → ℝ) :
        coordPartial i (coordPartial j B) y =
          coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂)) y := by
      have : coordPartial j B = coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂) :=
        funext (hB1 j)
      rw [this]
    have hderiv (i j : Fin n × S) :
        coordPartial i (coordPartial j (fun y ↦ hQ (M.meanFieldFlow y (t - τ))))
          (binaryState cfg) =
          coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₁))
            (binaryState cfg) * B (binaryState cfg) +
          coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₁) (binaryState cfg) *
            coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₂) (binaryState cfg) +
          coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₁) (binaryState cfg) *
            coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂) (binaryState cfg) +
          A (binaryState cfg) *
            coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂))
              (binaryState cfg) := by
      change coordPartial i (coordPartial j (fun y ↦ A y * B y)) (binaryState cfg) = _
      rw [ce_coordPartial2_mul2 hA hB i j (binaryState cfg), hA1, hA1, hB1, hB1, hA2, hB2]
    simp_rw [hderiv, mul_add, Finset.sum_add_distrib]
    have hsymm : (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₁) (binaryState cfg) *
            coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₂) (binaryState cfg))) =
        M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂ := by
      rw [Finset.sum_comm, refinementWKernel_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [M.covTensor_symm _ j i]; ring
    have hdiag : (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          (coordPartial i (fun z ↦ M.meanFieldFlow z (t - τ) p₁) (binaryState cfg) *
            coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂) (binaryState cfg))) =
        M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂ := by
      rw [refinementWKernel_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hK1 : (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          (coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₁))
            (binaryState cfg) * B (binaryState cfg))) =
        M.refinementKernel (binaryState cfg) (t - τ) p₁ * B (binaryState cfg) := by
      rw [refinementKernel_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hK2 : (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          (A (binaryState cfg) *
            coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p₂))
              (binaryState cfg))) =
        A (binaryState cfg) * M.refinementKernel (binaryState cfg) (t - τ) p₂ := by
      rw [refinementKernel_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsymm, hdiag, hK1, hK2]; ring
  let Wf : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦
    M.refinementWKernel (binaryState cfg) (t - τ) p₁ p₂
  let U1f : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦
    M.refinementKernel (binaryState cfg) (t - τ) p₁ *
      (M.meanFieldFlow (binaryState cfg) (t - τ) p₂ - c₂)
  let U2f : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦
    (M.meanFieldFlow (binaryState cfg) (t - τ) p₁ - c₁) *
      M.refinementKernel (binaryState cfg) (t - τ) p₂
  have hflow_cont (cfg : Fin n → S) (p : Fin n × S) :
      Continuous (fun τ : ℝ ↦ M.meanFieldFlow (binaryState cfg) (t - τ) p) :=
    (M.contDiff_meanFieldFlow_apply_uncurry p).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hpart2_cont (cfg : Fin n → S) (i j p : Fin n × S) :
      Continuous (fun τ : ℝ ↦
        coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z (t - τ) p))
          (binaryState cfg)) :=
    (ContDiff.iteratedCoordPartial_fst (is := [i, j])
      (Φ := fun y r ↦ M.meanFieldFlow y r p)
      (M.contDiff_meanFieldFlow_apply_uncurry p)).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hWf_cont : Continuous (fun τ ↦ M.ctmcExpect cfg₀ τ (Wf τ)) :=
    M.continuous_ctmcExpect_refinementWKernel cfg₀ t p₁ p₂
  have hU1f_cont : Continuous (fun τ ↦ M.ctmcExpect cfg₀ τ (U1f τ)) :=
    ce_continuous_ctmcExpect_timeDep M cfg₀ fun cfg ↦ by
      simp_rw [U1f, refinementKernel_def]
      exact (ce_continuous_sum_univ fun i ↦ ce_continuous_sum_univ fun j ↦
        continuous_const.mul (hpart2_cont cfg i j p₁)).mul
          ((hflow_cont cfg p₂).sub continuous_const)
  have hU2f_cont : Continuous (fun τ ↦ M.ctmcExpect cfg₀ τ (U2f τ)) :=
    ce_continuous_ctmcExpect_timeDep M cfg₀ fun cfg ↦ by
      simp_rw [U2f, refinementKernel_def]
      exact ((hflow_cont cfg p₁).sub continuous_const).mul
        (ce_continuous_sum_univ fun i ↦ ce_continuous_sum_univ fun j ↦
          continuous_const.mul (hpart2_cont cfg i j p₂))
  have hW_flow_cont :
      Continuous (fun τ ↦ M.refinementWKernel (M.meanFieldFlow x₀ τ) (t - τ) p₁ p₂) :=
    M.continuous_refinementWKernel_flow x₀ t p₁ p₂
  have hsplit : (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ i : Fin n × S, ∑ j : Fin n × S,
          M.covTensor (binaryState cfg) i j *
            coordPartial i (coordPartial j (fun y ↦ hQ (M.meanFieldFlow y (t - τ))))
              (binaryState cfg))) =
      (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (Wf τ)) +
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (U1f τ)) +
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (U2f τ)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (∫ τ in (0 : ℝ)..t, (1 / 2 : ℝ) * M.ctmcExpect cfg₀ τ (fun cfg ↦
          ∑ i : Fin n × S, ∑ j : Fin n × S, M.covTensor (binaryState cfg) i j *
            coordPartial i (coordPartial j (fun y ↦ hQ (M.meanFieldFlow y (t - τ))))
              (binaryState cfg))) =
        ∫ τ in (0 : ℝ)..t, (M.ctmcExpect cfg₀ τ (Wf τ) +
          (1 / 2 : ℝ) * M.ctmcExpect cfg₀ τ (U1f τ) +
          (1 / 2 : ℝ) * M.ctmcExpect cfg₀ τ (U2f τ)) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← M.ctmcExpect_smul]
      have hfn : (1 / 2 : ℝ) • (fun cfg ↦ ∑ i, ∑ j, M.covTensor (binaryState cfg) i j *
            coordPartial i (coordPartial j (fun y ↦ hQ (M.meanFieldFlow y (t - τ))))
              (binaryState cfg)) =
          Wf τ + (1 / 2 : ℝ) • U1f τ + (1 / 2 : ℝ) • U2f τ := by
        ext cfg; exact hquad_pt τ cfg
      rw [hfn, M.ctmcExpect_add, M.ctmcExpect_add, M.ctmcExpect_smul, M.ctmcExpect_smul]
    rw [hcongr, intervalIntegral.integral_add
      ((hWf_cont.fun_add (hU1f_cont.const_mul (1 / 2 : ℝ))).intervalIntegrable 0 t)
      ((hU2f_cont.const_mul (1 / 2 : ℝ)).intervalIntegrable 0 t),
      intervalIntegral.integral_add (hWf_cont.intervalIntegrable 0 t)
        ((hU1f_cont.const_mul (1 / 2 : ℝ)).intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hgen, hsplit, M.refinementW_eq_integral_refinementWKernel
    (binaryState_mem_simplexHull cfg₀) ht p₁ p₂]
  have hsub : (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (Wf τ)) -
      (∫ τ in (0 : ℝ)..t, M.refinementWKernel (M.meanFieldFlow x₀ τ) (t - τ) p₁ p₂) =
      ∫ τ in (0 : ℝ)..t, (M.ctmcExpect cfg₀ τ (Wf τ) -
        M.refinementWKernel (M.meanFieldFlow x₀ τ) (t - τ) p₁ p₂) :=
    (intervalIntegral.integral_sub (hWf_cont.intervalIntegrable 0 t)
      (hW_flow_cont.intervalIntegrable 0 t)).symm
  rw [show ∀ a b c d e : ℝ, a + b + c + d - e = (a - e) + b + c + d from fun _ _ _ _ _ ↦ by ring,
    hsub]

end CenteredCovarianceDecomposition

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
