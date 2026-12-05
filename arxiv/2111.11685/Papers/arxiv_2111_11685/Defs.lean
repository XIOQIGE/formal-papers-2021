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

public import PaperLib.Probability.TreeHeatKernel.HelgasonInversion
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Core Definitions for Pseudo-Differential Operators on Homogeneous Trees

Formalizes the foundational objects from Sections 2–4 of Shyam Swarup Mondal,
*Boundedness and Nuclearity of pseudo-differential operators on Homogeneous Trees*
(`arXiv:2111.11685v1`):

* Spectral period $\tau = \pi / \log q$, Plancherel normalizing constant
  $c_P = q \log q / (2\pi(q + 1))$ (and the printed paper variant $q \log q / (4\pi(q + 1))$),
  and the product phase-space measure $\nu_o \otimes \mu$ on $\Omega \times \mathbb{R}$.
* The Helgason–Fourier transform $\mathcal{H}f(\omega, s)$ and the pseudo-differential operator
  $T_\sigma$ associated to a symbol $\sigma : \mathfrak{X} \times \Omega \times \mathbb{R} \to
  \mathbb{C}$ (Definition 2.1), together with its integral kernel $K_\sigma(x, y)$ and
  conjugate symbol kernel $b(x, \omega, s) = \overline{\sigma(x, \omega, s)}
  q^{(\frac{1}{2} + i s) h_\omega(x)}$.
* Weak type $(p, q)$ linear operators between general measure spaces (Definition 4.1) and on
  the counting measure space $(\mathfrak{X}, \vartheta)$.

## Source correspondence

* Section 2 (`sec2`, lines 193–255): `tau`, `plancherelConstant`, `plancherelConstantPaper`,
  `treePlancherelMeasure`, `treePhaseMeasure`, `treeHelgasonTransform`, `pseudoDiffKernel`,
  `pseudoDiffOp` (Definition 2.1), `conjugateSymbolKernel`, `RepresentsPseudoDiffOp`.
* Section 4 (`sec4`, lines 383–398): `IsWeakType` (Definition 4.1), `IsWeakTypeTree`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2111_11685

/-! ### Sequence Space Embedding of Finitely Supported Functions -/

/-- Embed a finitely supported function `f : V →₀ ℂ` into `lp (fun _ : V ↦ ℂ) p`. -/
@[expose] def finsuppToLp (p : ℝ≥0∞) {V : Type*} [DecidableEq V] (f : V →₀ ℂ) :
    lp (fun _ : V ↦ ℂ) p :=
  ∑ x ∈ f.support, lp.single p x (f x)

theorem finsuppToLp_def (p : ℝ≥0∞) {V : Type*} [DecidableEq V] (f : V →₀ ℂ) :
    finsuppToLp p f = ∑ x ∈ f.support, lp.single p x (f x) := rfl

@[simp]
theorem finsuppToLp_apply (p : ℝ≥0∞) {V : Type*} [DecidableEq V] (f : V →₀ ℂ) (x : V) :
    finsuppToLp p f x = f x := by
  rw [finsuppToLp_def, lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : x ∈ f.support
  · rw [Finset.sum_eq_single x]
    · exact lp.single_apply_self (E := fun _ : V ↦ ℂ) p x (f x)
    · intro y _ hyx
      exact lp.single_apply_ne (E := fun _ : V ↦ ℂ) p y (f y) (Ne.symm hyx)
    · intro hnot
      exact False.elim (hnot hx)
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hx]
    intro y hy
    exact lp.single_apply_ne (E := fun _ : V ↦ ℂ) p y (f y) (fun hxy ↦ hx (hxy ▸ hy))

@[simp]
theorem finsuppToLp_single (p : ℝ≥0∞) {V : Type*} [DecidableEq V] (x : V) (c : ℂ) :
    finsuppToLp p (Finsupp.single x c) = lp.single p x c := by
  ext y
  rw [finsuppToLp_apply, Finsupp.single_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all

@[simp]
theorem finsuppToLp_zero (p : ℝ≥0∞) {V : Type*} [DecidableEq V] :
    finsuppToLp p (0 : V →₀ ℂ) = 0 := by
  ext y; simp

/-! ### Section 2: Spectral Period, Plancherel Measure, and Helgason Transform -/

/-- Spectral period $\tau = \pi / \log q$ for a $(q + 1)$-regular homogeneous tree. -/
@[expose] def tau (q : ℕ) : ℝ := Real.pi / Real.log q

theorem tau_def (q : ℕ) : tau q = Real.pi / Real.log q := rfl

theorem tau_pos {q : ℕ} (hq : 2 ≤ q) : 0 < tau q := by
  rw [tau_def]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact div_pos Real.pi_pos (Real.log_pos hq1)

/-- Normalized Plancherel constant $c_P = q \log q / (2\pi(q + 1))$ making the spectral
Plancherel measure a probability measure on $[0, \pi / \log q]$. -/
@[expose] def plancherelConstant (q : ℕ) : ℝ :=
  (q : ℝ) * Real.log q / (2 * Real.pi * ((q : ℝ) + 1))

theorem plancherelConstant_def (q : ℕ) :
    plancherelConstant q = (q : ℝ) * Real.log q / (2 * Real.pi * ((q : ℝ) + 1)) := rfl

theorem plancherelConstant_pos {q : ℕ} (hq : 2 ≤ q) : 0 < plancherelConstant q := by
  rw [plancherelConstant_def]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog : 0 < Real.log q := Real.log_pos hq1
  positivity

/-- The printed constant $q \log q / (4\pi(q + 1))$ in line 235 of `arXiv:2111.11685v1`
(which differs from `plancherelConstant q` by a factor of $1 / 2$). -/
@[expose] def plancherelConstantPaper (q : ℕ) : ℝ :=
  (q : ℝ) * Real.log q / (4 * Real.pi * ((q : ℝ) + 1))

theorem plancherelConstantPaper_def (q : ℕ) :
    plancherelConstantPaper q = (q : ℝ) * Real.log q / (4 * Real.pi * ((q : ℝ) + 1)) := rfl

theorem plancherelConstant_eq_two_mul_paper (q : ℕ) :
    plancherelConstant q = 2 * plancherelConstantPaper q := by
  rw [plancherelConstant_def, plancherelConstantPaper_def]
  field_simp
  ring

/-- The Plancherel spectral measure $d\mu(s)$ supported on $[0, \tau]$ with density
$c_P |c(s)|^{-2}$. -/
@[expose] def treePlancherelMeasure (q : ℕ) : Measure ℝ := ProbabilityTheory.plancherelMeasure q

theorem treePlancherelMeasure_def (q : ℕ) :
    treePlancherelMeasure q = ProbabilityTheory.plancherelMeasure q := rfl

theorem isProbabilityMeasure_treePlancherelMeasure {q : ℕ} (hq : 2 ≤ q) :
    IsProbabilityMeasure (treePlancherelMeasure q) := by
  rw [treePlancherelMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_plancherelMeasure hq

/-- Product phase-space measure $\nu_o \otimes \mu$ on $\Omega \times \mathbb{R}$. -/
@[expose] def treePhaseMeasure {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V) :
    Measure (T.TreeBoundary × ℝ) :=
  (T.harmonicMeasure o).prod (treePlancherelMeasure q)

theorem treePhaseMeasure_def {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V) :
    treePhaseMeasure T q o = (T.harmonicMeasure o).prod (treePlancherelMeasure q) := rfl

theorem isProbabilityMeasure_treePhaseMeasure {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    IsProbabilityMeasure (treePhaseMeasure T q o) := by
  have := T.isProbabilityMeasure_harmonicMeasure (by omega : 1 ≤ q) hTree hReg o
  have := isProbabilityMeasure_treePlancherelMeasure hq
  rw [treePhaseMeasure_def]
  infer_instance

/-- Fourier–Helgason transform $\mathcal{H}f(\omega, s) = \sum_{y \in \mathfrak{X}} f(y)
q^{(\frac{1}{2} + i s) h_\omega(y)}$. -/
@[expose] def treeHelgasonTransform {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V)
    (f : V → ℂ) (ω : T.TreeBoundary) (s : ℝ) : ℂ :=
  T.helgasonTransform q o f (s : ℂ) ω

theorem treeHelgasonTransform_def {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V)
    (f : V → ℂ) (ω : T.TreeBoundary) (s : ℝ) :
    treeHelgasonTransform T q o f ω s = T.helgasonTransform q o f (s : ℂ) ω := rfl

@[simp]
theorem treeHelgasonTransform_zero {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V)
    (ω : T.TreeBoundary) (s : ℝ) :
    treeHelgasonTransform T q o 0 ω s = 0 := by
  rw [treeHelgasonTransform_def, T.helgasonTransform_zero]

@[simp]
theorem treeHelgasonTransform_single {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (q : ℕ) (o x : V) (c : ℂ) (ω : T.TreeBoundary) (s : ℝ) :
    treeHelgasonTransform T q o (Pi.single x c) ω s =
      c * (q : ℂ) ^ ((1 / 2 + Complex.I * (s : ℂ)) * (T.treeBusemann o ω x : ℂ)) := by
  rw [treeHelgasonTransform_def, T.helgasonTransform_single]

theorem treeHelgasonTransform_of_finsupp {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V)
    (f : V →₀ ℂ) (ω : T.TreeBoundary) (s : ℝ) :
    treeHelgasonTransform T q o f ω s =
      ∑ y ∈ f.support, f y *
        (q : ℂ) ^ ((1 / 2 + Complex.I * (s : ℂ)) * (T.treeBusemann o ω y : ℂ)) := by
  rw [treeHelgasonTransform_def, T.helgasonTransform_def]
  refine tsum_eq_sum fun y hy ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hy, zero_mul]

theorem treeHelgasonTransform_inversion_of_finsupp {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : V →₀ ℂ) (x : V) :
    f x = ∫ p : T.TreeBoundary × ℝ,
      T.helgasonKernel q o x p * treeHelgasonTransform T q o f p.1 p.2
        ∂(treePhaseMeasure T q o) := by
  rw [treePhaseMeasure_def, treePlancherelMeasure_def]
  exact T.helgasonTransform_inversion_of_finsupp hq hTree hReg o f x

/-! ### Helgason Kernels and Pseudo-Differential Operators (Definition 2.1) -/

/-- The conjugate Helgason kernel $q^{(\frac{1}{2} + i s) h_\omega(x)}$. -/
@[expose] def helgasonConjKernel {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V) (x : V)
    (p : T.TreeBoundary × ℝ) : ℂ :=
  (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))

theorem helgasonConjKernel_def {V : Type*} (T : SimpleGraph V) (q : ℕ) (o : V) (x : V)
    (p : T.TreeBoundary × ℝ) :
    helgasonConjKernel T q o x p =
      (q : ℂ) ^ ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) := rfl

theorem star_helgasonKernel_eq {V : Type*} (T : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (o x : V) (p : T.TreeBoundary × ℝ) :
    starRingEnd ℂ (T.helgasonKernel q o x p) = helgasonConjKernel T q o x p := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [T.helgasonKernel_def, helgasonConjKernel_def,
    Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_conj]
  congr 1
  have hlog : starRingEnd ℂ (Complex.log (q : ℂ)) = Complex.log (q : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q), Complex.conj_ofReal]
  have hint : starRingEnd ℂ ((T.treeBusemann o p.1 x : ℤ) : ℂ) =
      (T.treeBusemann o p.1 x : ℂ) := by
    rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, hlog, hint]
  ring

theorem star_helgasonConjKernel_eq {V : Type*} (T : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (o x : V) (p : T.TreeBoundary × ℝ) :
    starRingEnd ℂ (helgasonConjKernel T q o x p) = T.helgasonKernel q o x p := by
  rw [← star_helgasonKernel_eq T hq o x p, starRingEnd_self_apply]

theorem measurable_helgasonConjKernel {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (o x : V) :
    Measurable (helgasonConjKernel T q o x) := by
  have heq : helgasonConjKernel T q o x =
      fun p ↦ starRingEnd ℂ (T.helgasonKernel q o x p) :=
    funext fun p ↦ (star_helgasonKernel_eq T hq o x p).symm
  rw [heq]
  exact continuous_star.measurable.comp (T.measurable_helgasonKernel hTree q o x)

theorem norm_helgasonConjKernel_le {V : Type*} (T : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (o x : V) (p : T.TreeBoundary × ℝ) :
    ‖helgasonConjKernel T q o x p‖ ≤ (q : ℝ) ^ ((T.dist o x : ℝ) / 2) := by
  rw [← star_helgasonKernel_eq T hq o x p, Complex.norm_conj]
  exact T.norm_helgasonKernel_le hq o x p

/-- Integral kernel of a pseudo-differential operator with symbol $\sigma$:
$$K_\sigma(x, y) = \int_\Omega \int_0^\tau q^{(\frac{1}{2} - i s) h_\omega(x)}
q^{(\frac{1}{2} + i s) h_\omega(y)} \sigma(x, \omega, s)\, d\nu(\omega)\, d\mu(s).$$ -/
@[expose] def pseudoDiffKernel {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x y : V) : ℂ :=
  ∫ p, T.helgasonKernel q o x p * helgasonConjKernel T q o y p * σ x p
    ∂(treePhaseMeasure T q o)

theorem pseudoDiffKernel_def {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x y : V) :
    pseudoDiffKernel T o q σ x y =
      ∫ p, T.helgasonKernel q o x p * helgasonConjKernel T q o y p * σ x p
        ∂(treePhaseMeasure T q o) := rfl

/-- Pseudo-differential operator $T_\sigma$ on $\mathfrak{X}$ corresponding to symbol $\sigma$
(Definition 2.1):
$$(T_\sigma f)(x) = \int_\Omega \int_0^\tau q^{(\frac{1}{2} - i s) h_\omega(x)}
\sigma(x, \omega, s) \mathcal{H}f(\omega, s)\, d\nu(\omega)\, d\mu(s).$$ -/
@[expose] def pseudoDiffOp {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ p, T.helgasonKernel q o x p * σ x p * treeHelgasonTransform T q o f p.1 p.2
    ∂(treePhaseMeasure T q o)

theorem pseudoDiffOp_def {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (f : V → ℂ) (x : V) :
    pseudoDiffOp T o q σ f x =
      ∫ p, T.helgasonKernel q o x p * σ x p * treeHelgasonTransform T q o f p.1 p.2
        ∂(treePhaseMeasure T q o) := rfl

@[simp]
theorem pseudoDiffOp_zero {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x : V) :
    pseudoDiffOp T o q σ 0 x = 0 := by
  simp [pseudoDiffOp_def]

@[simp]
theorem pseudoDiffOp_single {V : Type*} [DecidableEq V] (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x₀ : V) (c : ℂ) (x : V) :
    pseudoDiffOp T o q σ (Pi.single x₀ c) x =
      c * pseudoDiffKernel T o q σ x x₀ := by
  rw [pseudoDiffOp_def, pseudoDiffKernel_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [treeHelgasonTransform_single, helgasonConjKernel_def]
  ring

private theorem integrable_finset_sum_helper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun p ↦ ∑ i ∈ s, g i p) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun p ↦ ∑ i ∈ insert a s, g i p) = fun p ↦ g a p + ∑ i ∈ s, g i p := by
      funext p; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_helper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ p, ∑ i ∈ s, g i p ∂μ = ∑ i ∈ s, ∫ p, g i p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_helper s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

theorem pseudoDiffOp_eq_sum_kernel_of_finsupp {V : Type*} (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree) (o : V) {σ : V → T.TreeBoundary × ℝ → ℂ} {x : V}
    (hσ : Integrable (σ x) (treePhaseMeasure T q o)) (f : V →₀ ℂ) :
    pseudoDiffOp T o q σ f x = ∑ y ∈ f.support, pseudoDiffKernel T o q σ x y * f y := by
  rw [pseudoDiffOp_def]
  have hint (y : V) : Integrable (fun p : T.TreeBoundary × ℝ ↦
      (T.helgasonKernel q o x p * helgasonConjKernel T q o y p * σ x p) * f y)
      (treePhaseMeasure T q o) := by
    have hmeas : Measurable (fun p : T.TreeBoundary × ℝ ↦
        T.helgasonKernel q o x p * helgasonConjKernel T q o y p) :=
      (T.measurable_helgasonKernel hTree q o x).mul
        (measurable_helgasonConjKernel hTree hq o y)
    have hbd : ∀ᵐ p ∂(treePhaseMeasure T q o),
        ‖T.helgasonKernel q o x p * helgasonConjKernel T q o y p‖ ≤
          (q : ℝ) ^ ((T.dist o x : ℝ) / 2) * (q : ℝ) ^ ((T.dist o y : ℝ) / 2) :=
      ae_of_all _ fun p ↦ by
        rw [norm_mul]
        exact mul_le_mul (T.norm_helgasonKernel_le hq o x p)
          (norm_helgasonConjKernel_le T hq o y p) (norm_nonneg _) (by positivity)
    exact (hσ.bdd_mul hmeas.aestronglyMeasurable hbd).mul_const (f y)
  have hcongr : (fun p : T.TreeBoundary × ℝ ↦
      T.helgasonKernel q o x p * σ x p * treeHelgasonTransform T q o f p.1 p.2) =
      fun p ↦ ∑ y ∈ f.support,
        (T.helgasonKernel q o x p * helgasonConjKernel T q o y p * σ x p) * f y := by
    funext p
    rw [treeHelgasonTransform_of_finsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [helgasonConjKernel_def]
    ring
  rw [hcongr, integral_finset_sum_helper f.support _ fun y _ ↦ hint y]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_mul_const, pseudoDiffKernel_def]

/-- Conjugate symbol kernel $b(x, \omega, s) = \overline{\sigma(x, \omega, s)}
q^{(\frac{1}{2} + i s) h_\omega(x)}$ appearing in Theorem 3.1 and Section 5. -/
@[expose] def conjugateSymbolKernel {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x : V) (p : T.TreeBoundary × ℝ) : ℂ :=
  starRingEnd ℂ (σ x p) * helgasonConjKernel T q o x p

theorem conjugateSymbolKernel_def {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x : V) (p : T.TreeBoundary × ℝ) :
    conjugateSymbolKernel T o q σ x p =
      starRingEnd ℂ (σ x p) * helgasonConjKernel T q o x p := rfl

theorem norm_conjugateSymbolKernel {V : Type*} (T : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ) (x : V) (p : T.TreeBoundary × ℝ) :
    ‖conjugateSymbolKernel T o q σ x p‖ =
      ‖σ x p‖ * (q : ℝ) ^ ((T.treeBusemann o p.1 x : ℝ) / 2) := by
  rw [conjugateSymbolKernel_def, norm_mul, starRingEnd_apply, norm_star,
    ← star_helgasonKernel_eq T hq o x p, Complex.norm_conj, T.helgasonKernel_def]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), Complex.norm_exp,
    Real.rpow_def_of_pos hq0]
  congr 2
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le, Complex.re_ofReal_mul]
  congr 1
  have h1 : (1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ) =
      (((T.treeBusemann o p.1 x : ℝ) / 2 : ℝ) : ℂ) +
        ((-(p.2 * (T.treeBusemann o p.1 x : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Key duality identity from Theorems 3.1, 5.2, 5.5, and 5.9:
$$(T_\sigma \delta_{x_0})(x) = K_\sigma(x, x_0) = \overline{\int_{\Omega \times \mathbb{R}}
q^{(\frac{1}{2} - i s) h_\omega(x_0)} b(x, \omega, s)\, d(\nu_o \otimes \mu)}.$$ -/
theorem pseudoDiffKernel_eq_conj_integral_conjugateSymbolKernel {V : Type*} (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (o : V) (σ : V → T.TreeBoundary × ℝ → ℂ) (x x₀ : V) :
    pseudoDiffKernel T o q σ x x₀ =
      starRingEnd ℂ (∫ p : T.TreeBoundary × ℝ,
        T.helgasonKernel q o x₀ p * conjugateSymbolKernel T o q σ x p
          ∂(treePhaseMeasure T q o)) := by
  rw [pseudoDiffKernel_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [conjugateSymbolKernel_def, map_mul, map_mul, star_helgasonKernel_eq T hq o x₀ p,
    star_helgasonConjKernel_eq T hq o x p, starRingEnd_self_apply]
  ring

/-- A bounded linear operator `A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂` represents
the pseudo-differential operator `T_σ` when `A f x = pseudoDiffOp T o q σ f x` for all finitely
supported functions `f : V →₀ ℂ` and vertices `x : V`. -/
@[expose] def RepresentsPseudoDiffOp {V : Type*} [DecidableEq V] (T : SimpleGraph V) (o : V)
    (q : ℕ) (σ : V → T.TreeBoundary × ℝ → ℂ) {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂) : Prop :=
  ∀ (f : V →₀ ℂ) (x : V), A (finsuppToLp p₁ f) x = pseudoDiffOp T o q σ f x

theorem representsPseudoDiffOp_def {V : Type*} [DecidableEq V] (T : SimpleGraph V) (o : V)
    (q : ℕ) (σ : V → T.TreeBoundary × ℝ → ℂ) {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂) :
    RepresentsPseudoDiffOp T o q σ A ↔
      ∀ (f : V →₀ ℂ) (x : V), A (finsuppToLp p₁ f) x = pseudoDiffOp T o q σ f x := Iff.rfl

@[simp]
theorem RepresentsPseudoDiffOp.apply_single {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {o : V} {q : ℕ} {σ : V → T.TreeBoundary × ℝ → ℂ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂}
    (hA : RepresentsPseudoDiffOp T o q σ A) (x₀ x : V) :
    A (lp.single p₁ x₀ 1) x = pseudoDiffKernel T o q σ x x₀ := by
  have h := hA (Finsupp.single x₀ 1) x
  rw [finsuppToLp_single, Finsupp.single_eq_pi_single, pseudoDiffOp_single, one_mul] at h
  exact h

/-! ### Section 4: Weak Type $(p, q)$ Operators (Definition 4.1) -/

/-- Definition 4.1: A linear operator $T$ from $L^p(X, \mu)$ into measurable
functions $Y \to \mathbb{C}$ is of weak type $(p, q)$ ($1 \le q < \infty$) if there exists
$C > 0$ such that for all $f \in L^p(X, \mu)$ and $\lambda > 0$,
$$\nu(\{y \in Y : |Tf(y)| > \lambda\}) \le \left(C \frac{\|f\|_{L^p(X)}}{\lambda}\right)^q.$$ -/
@[expose] def IsWeakType {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (p q : ℝ≥0∞)
    (T : MeasureTheory.Lp ℂ p μ →ₗ[ℂ] (β → ℂ)) : Prop :=
  (∀ f : MeasureTheory.Lp ℂ p μ, Measurable (T f)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (f : MeasureTheory.Lp ℂ p μ) (lam : ℝ), 0 < lam →
      ν {y : β | lam < ‖T f y‖} ≤ ENNReal.ofReal ((C * ‖f‖ / lam) ^ q.toReal)

theorem isWeakType_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (p q : ℝ≥0∞)
    (T : MeasureTheory.Lp ℂ p μ →ₗ[ℂ] (β → ℂ)) :
    IsWeakType μ ν p q T ↔
      (∀ f : MeasureTheory.Lp ℂ p μ, Measurable (T f)) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (f : MeasureTheory.Lp ℂ p μ) (lam : ℝ), 0 < lam →
          ν {y : β | lam < ‖T f y‖} ≤ ENNReal.ofReal ((C * ‖f‖ / lam) ^ q.toReal) :=
  Iff.rfl

/-- Weak type $(p, q)$ condition on the discrete counting measure space $(\mathfrak{X}, \vartheta)$
(Section 4, equation `\eqref{1001}`). -/
@[expose] def IsWeakTypeTree {V : Type*} (p q : ℝ≥0∞)
    (T : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ)) : Prop :=
  let _ : MeasurableSpace V := ⊤
  ∃ C : ℝ, 0 < C ∧ ∀ (f : lp (fun _ : V ↦ ℂ) p) (lam : ℝ), 0 < lam →
    Measure.count {x : V | lam < ‖T f x‖} ≤ ENNReal.ofReal ((C * ‖f‖ / lam) ^ q.toReal)

theorem isWeakTypeTree_def {V : Type*} (p q : ℝ≥0∞)
    (T : lp (fun _ : V ↦ ℂ) p →ₗ[ℂ] (V → ℂ)) :
    IsWeakTypeTree p q T ↔
      let _ : MeasurableSpace V := ⊤
      ∃ C : ℝ, 0 < C ∧ ∀ (f : lp (fun _ : V ↦ ℂ) p) (lam : ℝ), 0 < lam →
        Measure.count {x : V | lam < ‖T f x‖} ≤ ENNReal.ofReal ((C * ‖f‖ / lam) ^ q.toReal) :=
  Iff.rfl

end Papers.arxiv_2111_11685

end
