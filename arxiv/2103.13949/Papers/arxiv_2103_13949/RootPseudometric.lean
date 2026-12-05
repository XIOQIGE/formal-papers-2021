module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leili Rafiee Sevyeri, Robert M. Corless,
   "Approximate GCD in Lagrange bases", arXiv:2103.13949, https://arxiv.org/abs/2103.13949.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.FinRange
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Lattice.Nat

/-!
# Root Pseudometric and Pseudogcd Definitions

This module formalizes Section 2 (``) of Leili Rafiee Sevyeri and
Robert M. Corless, *"Approximate GCD in Lagrange bases"* (`arXiv:2103.13949`), in Lean with
standard axioms.

We connect Kelley's axioms for metrics and pseudometrics to Mathlib's `PseudoMetricSpace` and
`MetricSpace`, introduce `DegreeNPoly R n` for univariate polynomials of exact degree `n`
(avoiding `natDegree 0 = 0`), formalize root tuples and the coordinate action of $S_n$ on
$\mathbb{C}^n$, construct the root-pseudometric $\mathbf{d}_n$ (``) with its
$\ell_p$ specialization and optimal permutation set $\mathrm{Rep}_{\mathbf{d}_n}$, prove failure
of distinguishability, prove a counterexample showing that coordinate-permutation invariance of
$\rho$ is required for symmetry of $\mathbf{d}_n$, and formalize the pseudogcd set and
approximate greatest common divisor $\mathrm{agcd}_\rho^\sigma(P, Q)$.

## Main declarations

- `Papers.arxiv_2103_13949.IsKelleyPseudometric`, `Papers.arxiv_2103_13949.IsKelleyMetric`,
  `Papers.arxiv_2103_13949.kelley_pseudometric_laws`,
  `Papers.arxiv_2103_13949.kelley_metric_iff_distinguishable`: Kelley's pseudometric and metric
  axioms and their equivalence with `PseudoMetricSpace` and `MetricSpace`.
- `Papers.arxiv_2103_13949.DegreeNPoly`: univariate polynomials of exact degree `n`, with
  `DegreeNPoly.constMul`, `DegreeNPoly.toComplex`, and `DegreeNPoly.ofProdLinear`.
- `Papers.arxiv_2103_13949.permAct`, `Papers.arxiv_2103_13949.IsComplexRootTuple`,
  `Papers.arxiv_2103_13949.IsRealPolyRootTuple`, `Papers.arxiv_2103_13949.complexRootTuple`,
  `Papers.arxiv_2103_13949.realPolyRootTuple`: coordinate permutation action and root tuples.
- `Papers.arxiv_2103_13949.metricDist`, `Papers.arxiv_2103_13949.IsPermInvariantMetric`,
  `Papers.arxiv_2103_13949.piLpComplexMetric`: explicit distance on $\mathbb{C}^n$,
  coordinate-permutation invariance, and the induced $\ell_p$ metric ($1 \le p$).
- `Papers.arxiv_2103_13949.tupleRootDist`, `Papers.arxiv_2103_13949.complexRootPseudometric`,
  `Papers.arxiv_2103_13949.rootPseudometric`, `Papers.arxiv_2103_13949.optimalPermSet`:
  the root-pseudometric $\mathbf{d}_n$, independence of root ordering under permutation-invariant
  $\rho$, `PseudoMetricSpace` structures, optimal permutations $\mathrm{Rep}_{\mathbf{d}_n}$, and
  non-distinguishability.
- `Papers.arxiv_2103_13949.weightedL1MetricFin2`,
  `Papers.arxiv_2103_13949.not_exists_symm_rootTuple_weightedL1MetricFin2`: counterexample on
  monic squarefree real quadratics without coordinate-permutation invariance of $\rho$.
- `Papers.arxiv_2103_13949.complexPseudoGcdSet`, `Papers.arxiv_2103_13949.realPseudoGcdSet`,
  `Papers.arxiv_2103_13949.IsApproxGcdComplex`, `Papers.arxiv_2103_13949.IsApproxGcdReal`:
  pseudogcd sets and approximate greatest common divisors.

## Source correspondence

- Section 2 (``), Definition of metric and pseudometric (lines 732–744):
  `IsKelleyPseudometric`, `IsKelleyMetric`, `kelley_pseudometric_laws`,
  `kelley_metric_iff_distinguishable`.
- Section 2, Equation (2.1) (``, lines 787–826): `DegreeNPoly`, `permAct`,
  `IsComplexRootTuple`, `IsPermInvariantMetric`, `tupleRootDist`, `complexRootPseudometric`,
  `rootPseudometric`, `optimalPermSet`, `rootPseudometric_constMul_left`,
  `exists_ne_and_rootPseudometric_eq_zero`.
- Section 2, Equation (2.2) and approximate GCD definition (lines 827–835):
  `complexPseudoGcdSet`, `realPseudoGcdSet`, `IsApproxGcdComplex`, `IsApproxGcdReal`,
  `exists_max_natDegree_complexPseudoGcdSet`, `exists_max_natDegree_realPseudoGcdSet`.

## Formalization Notes

- In Equation (2.1) (``, lines 787–823), $\rho$ is stated to be an arbitrary
  metric on $\mathbb{C}^n$, and the proof of symmetry and the triangle inequality implicitly uses
  $\rho(\tau(R_f), R_g) = \rho(R_f, \tau^{-1}(R_g))$ and
  $\rho(\lambda(R_f), R_g) = \rho(\gamma(\lambda(R_f)), \gamma(R_g))$. These identities require
  $\rho$ to be invariant under simultaneous coordinate permutations (`IsPermInvariantMetric`); for
  $\rho(u, v) = |u_1 - v_1| + 10|u_2 - v_2|$ on $\mathbb{C}^2$,
  `not_exists_symm_rootTuple_weightedL1MetricFin2` proves that no root-tuple assignment on monic
  squarefree real quadratics makes Equation (2.1) symmetric.
- In Equation (2.2) (lines 830–834), $\mathbf{d}_{\deg(P)}(P - \tilde{P})$ and
  $\mathbf{d}_{\deg(Q)}(Q - \tilde{Q})$ denote $\mathbf{d}_n(P, \tilde{P})$ and
  $\mathbf{d}_m(Q, \tilde{Q})$ (matching line 615), with $\deg(\tilde{P}) = \deg(P)$,
  $\deg(\tilde{Q}) = \deg(Q)$, canonical monic $\gcd(\tilde{P}, \tilde{Q})$, and Pareto-minimality
  of $(\mathbf{d}_n(P, \tilde{P}), \mathbf{d}_m(Q, \tilde{Q}))$ among maximum-degree witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2103_13949

open Polynomial
open scoped ENNReal

/-! ### Kelley pseudometric and metric axioms -/

/-- Kelley's axioms for a pseudometric on `X`: non-negativity, symmetry, the triangle inequality
`d x z ≤ d x y + d y z`, and `x = y → d x y = 0`. -/
def IsKelleyPseudometric {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ d x y) ∧ (∀ x y : X, d x y = d y x) ∧
    (∀ x y z : X, d x z ≤ d x y + d y z) ∧ (∀ x y : X, x = y → d x y = 0)

theorem isKelleyPseudometric_def {X : Type*} (d : X → X → ℝ) :
    IsKelleyPseudometric d =
      ((∀ x y : X, 0 ≤ d x y) ∧ (∀ x y : X, d x y = d y x) ∧
        (∀ x y z : X, d x z ≤ d x y + d y z) ∧ (∀ x y : X, x = y → d x y = 0)) := rfl

@[simp, grind =]
theorem isKelleyPseudometric_iff {X : Type*} (d : X → X → ℝ) :
    IsKelleyPseudometric d ↔
      (∀ x y : X, 0 ≤ d x y) ∧ (∀ x y : X, d x y = d y x) ∧
        (∀ x y z : X, d x z ≤ d x y + d y z) ∧ (∀ x y : X, x = y → d x y = 0) := Iff.rfl

/-- Kelley's axioms for a metric on `X`: a Kelley pseudometric satisfying distinguishability
`d x y = 0 → x = y`. -/
def IsKelleyMetric {X : Type*} (d : X → X → ℝ) : Prop :=
  IsKelleyPseudometric d ∧ ∀ x y : X, d x y = 0 → x = y

theorem isKelleyMetric_def {X : Type*} (d : X → X → ℝ) :
    IsKelleyMetric d = (IsKelleyPseudometric d ∧ ∀ x y : X, d x y = 0 → x = y) := rfl

@[simp, grind =]
theorem isKelleyMetric_iff {X : Type*} (d : X → X → ℝ) :
    IsKelleyMetric d ↔ IsKelleyPseudometric d ∧ ∀ x y : X, d x y = 0 → x = y := Iff.rfl

/-- The distance function of any `PseudoMetricSpace` satisfies Kelley's four pseudometric laws. -/
theorem kelley_pseudometric_laws (X : Type*) [PseudoMetricSpace X] :
    IsKelleyPseudometric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, dist_comm, dist_triangle, fun _ _ hxy ↦ hxy ▸ dist_self _⟩

/-- A function `d : X → X → ℝ` satisfies Kelley's pseudometric axioms if and only if it is the
distance function of a `PseudoMetricSpace` structure on `X`. -/
theorem kelley_pseudometric_iff {X : Type*} (d : X → X → ℝ) :
    IsKelleyPseudometric d ↔ ∃ m : PseudoMetricSpace X, @Dist.dist X m.toDist = d := by
  constructor
  · rintro ⟨_, hcomm, htri, hself⟩
    exact ⟨{ dist := d
             dist_self := fun x ↦ hself x x rfl
             dist_comm := hcomm
             dist_triangle := htri
             edist := fun x y ↦ ENNReal.ofReal (d x y)
             edist_dist := fun _ _ ↦ rfl }, rfl⟩
  · rintro ⟨m, rfl⟩
    let _ : PseudoMetricSpace X := m
    exact kelley_pseudometric_laws X

/-- A function `d : X → X → ℝ` satisfies Kelley's metric axioms if and only if it is the distance
function of a `MetricSpace` structure on `X` (a pseudometric satisfying `d x y = 0 → x = y`). -/
theorem kelley_metric_iff_distinguishable {X : Type*} (d : X → X → ℝ) :
    IsKelleyMetric d ↔ ∃ m : MetricSpace X, @Dist.dist X m.toDist = d := by
  constructor
  · rintro ⟨⟨_, hcomm, htri, hself⟩, hdist⟩
    let pms : PseudoMetricSpace X :=
      { dist := d
        dist_self := fun x ↦ hself x x rfl
        dist_comm := hcomm
        dist_triangle := htri
        edist := fun x y ↦ ENNReal.ofReal (d x y)
        edist_dist := fun _ _ ↦ rfl }
    exact ⟨{ pms with eq_of_dist_eq_zero := hdist _ _ }, rfl⟩
  · rintro ⟨m, rfl⟩
    let _ : MetricSpace X := m
    exact ⟨kelley_pseudometric_laws X, fun _ _ ↦ eq_of_dist_eq_zero⟩

/-! ### Univariate polynomials of exact degree `n` -/

/-- Univariate polynomials over `R` of exact `WithBot ℕ`-valued degree `n`. Requiring
`f.degree = (n : WithBot ℕ)` excludes `0 : R[X]` for all `n : ℕ`. -/
def DegreeNPoly (R : Type*) [Semiring R] (n : ℕ) : Type _ :=
  {f : R[X] // f.degree = (n : WithBot ℕ)}

theorem DegreeNPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    DegreeNPoly R n = {f : R[X] // f.degree = (n : WithBot ℕ)} := rfl

/-- Extensionality for `DegreeNPoly R n`. -/
@[ext]
theorem DegreeNPoly.ext {R : Type*} [Semiring R] {n : ℕ} {f g : DegreeNPoly R n}
    (h : f.1 = g.1) : f = g := Subtype.ext h

/-- Every element of `DegreeNPoly R n` is nonzero in `R[X]`. -/
theorem DegreeNPoly.coe_ne_zero {R : Type*} [Semiring R] {n : ℕ} (f : DegreeNPoly R n) :
    f.1 ≠ 0 := by
  intro h0
  have hdeg := f.2
  rw [h0, degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

@[simp, grind =]
theorem DegreeNPoly.degree_coe {R : Type*} [Semiring R] {n : ℕ} (f : DegreeNPoly R n) :
    f.1.degree = (n : WithBot ℕ) := f.2

@[simp, grind =]
theorem DegreeNPoly.natDegree_coe {R : Type*} [Semiring R] {n : ℕ} (f : DegreeNPoly R n) :
    f.1.natDegree = n := natDegree_eq_of_degree_eq_some f.2

/-- Multiplication of an exact-degree-`n` polynomial over a field by a nonzero scalar `c`. -/
noncomputable def DegreeNPoly.constMul {F : Type*} [Field F] {n : ℕ} (c : F) (hc : c ≠ 0)
    (f : DegreeNPoly F n) : DegreeNPoly F n :=
  ⟨C c * f.1, by rw [degree_C_mul hc, f.2]⟩

theorem DegreeNPoly.constMul_def {F : Type*} [Field F] {n : ℕ} (c : F) (hc : c ≠ 0)
    (f : DegreeNPoly F n) : (DegreeNPoly.constMul c hc f).1 = C c * f.1 := rfl

@[simp, grind =]
theorem DegreeNPoly.coe_constMul {F : Type*} [Field F] {n : ℕ} (c : F) (hc : c ≠ 0)
    (f : DegreeNPoly F n) : (DegreeNPoly.constMul c hc f).1 = C c * f.1 := rfl

/-- Extension of scalars of an exact-degree-`n` real polynomial to `ℂ[X]`. -/
noncomputable def DegreeNPoly.toComplex {n : ℕ} (f : DegreeNPoly ℝ n) : DegreeNPoly ℂ n :=
  ⟨f.1.map (algebraMap ℝ ℂ), by rw [degree_map, f.2]⟩

theorem DegreeNPoly.toComplex_def {n : ℕ} (f : DegreeNPoly ℝ n) :
    f.toComplex.1 = f.1.map (algebraMap ℝ ℂ) := rfl

@[simp, grind =]
theorem DegreeNPoly.coe_toComplex {n : ℕ} (f : DegreeNPoly ℝ n) :
    f.toComplex.1 = f.1.map (algebraMap ℝ ℂ) := rfl

/-- The monic exact-degree-`n` polynomial `∏ i : Fin n, (X - C (z i))` over a field `F`. -/
noncomputable def DegreeNPoly.ofProdLinear {F : Type*} [Field F] {n : ℕ} (z : Fin n → F) :
    DegreeNPoly F n :=
  ⟨∏ i : Fin n, (X - C (z i)), by
    rw [degree_prod, Finset.sum_congr rfl fun i _ ↦ degree_X_sub_C (z i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_one]⟩

theorem DegreeNPoly.ofProdLinear_def {F : Type*} [Field F] {n : ℕ} (z : Fin n → F) :
    (DegreeNPoly.ofProdLinear z).1 = ∏ i : Fin n, (X - C (z i)) := rfl

@[simp, grind =]
theorem DegreeNPoly.coe_ofProdLinear {F : Type*} [Field F] {n : ℕ} (z : Fin n → F) :
    (DegreeNPoly.ofProdLinear z).1 = ∏ i : Fin n, (X - C (z i)) := rfl

/-- Every polynomial constructed via `DegreeNPoly.ofProdLinear` is monic. -/
theorem DegreeNPoly.monic_ofProdLinear {F : Type*} [Field F] {n : ℕ} (z : Fin n → F) :
    (DegreeNPoly.ofProdLinear z).1.Monic :=
  monic_prod_of_monic Finset.univ (fun i ↦ X - C (z i)) fun i _ ↦ monic_X_sub_C (z i)

/-- Every complex polynomial of exact degree `n` has `n` complex roots counted with
multiplicity. -/
@[simp, grind =]
theorem DegreeNPoly.card_roots_complex {n : ℕ} (f : DegreeNPoly ℂ n) :
    f.1.roots.card = n := by
  rw [← (IsAlgClosed.splits f.1).natDegree_eq_card_roots, f.natDegree_coe]

/-- Every real polynomial of exact degree `n` has `n` complex roots counted with multiplicity. -/
@[simp, grind =]
theorem DegreeNPoly.card_roots_real {n : ℕ} (f : DegreeNPoly ℝ n) :
    (f.1.map (algebraMap ℝ ℂ)).roots.card = n :=
  DegreeNPoly.card_roots_complex f.toComplex

/-! ### Coordinate permutation action and root tuples -/

/-- Coordinate action of `τ : Equiv.Perm (Fin n)` on `u : Fin n → ℂ`, sending `i` to `u (τ i)`. -/
def permAct {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Fin n → ℂ) : Fin n → ℂ := fun i ↦ u (τ i)

theorem permAct_def {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Fin n → ℂ) :
    permAct τ u = fun i ↦ u (τ i) := rfl

@[simp, grind =]
theorem permAct_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Fin n → ℂ) (i : Fin n) :
    permAct τ u i = u (τ i) := rfl

@[simp, grind =]
theorem permAct_one {n : ℕ} (u : Fin n → ℂ) : permAct (1 : Equiv.Perm (Fin n)) u = u := rfl

/-- Acting by `σ * τ` permutes first by `σ` and then by `τ`. -/
theorem permAct_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u : Fin n → ℂ) :
    permAct (σ * τ) u = permAct τ (permAct σ u) := rfl

/-- Evaluating `permAct τ⁻¹ u` at `τ i` recovers `u i`. -/
theorem permAct_inv_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Fin n → ℂ) (i : Fin n) :
    permAct τ⁻¹ u (τ i) = u i := by simp

@[simp, grind =]
theorem permAct_inv_permAct {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Fin n → ℂ) :
    permAct τ⁻¹ (permAct τ u) = u := by ext i; simp

@[simp, grind =]
theorem permAct_permAct_inv {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Fin n → ℂ) :
    permAct τ (permAct τ⁻¹ u) = u := by ext i; simp

/-- Predicate asserting that `R_f : Fin n → ℂ` enumerates the complex root multiset of `f : ℂ[X]`
with multiplicities. -/
def IsComplexRootTuple {n : ℕ} (f : ℂ[X]) (R_f : Fin n → ℂ) : Prop :=
  (List.ofFn R_f : Multiset ℂ) = f.roots

theorem isComplexRootTuple_def {n : ℕ} (f : ℂ[X]) (R_f : Fin n → ℂ) :
    IsComplexRootTuple f R_f = ((List.ofFn R_f : Multiset ℂ) = f.roots) := rfl

@[simp, grind =]
theorem isComplexRootTuple_iff {n : ℕ} (f : ℂ[X]) (R_f : Fin n → ℂ) :
    IsComplexRootTuple f R_f ↔ (List.ofFn R_f : Multiset ℂ) = f.roots := Iff.rfl

/-- Predicate asserting that `R_f : Fin n → ℂ` enumerates the complex roots (with multiplicities)
of the complexification of `f : ℝ[X]`. -/
def IsRealPolyRootTuple {n : ℕ} (f : ℝ[X]) (R_f : Fin n → ℂ) : Prop :=
  IsComplexRootTuple (f.map (algebraMap ℝ ℂ)) R_f

theorem isRealPolyRootTuple_def {n : ℕ} (f : ℝ[X]) (R_f : Fin n → ℂ) :
    IsRealPolyRootTuple f R_f = IsComplexRootTuple (f.map (algebraMap ℝ ℂ)) R_f := rfl

@[simp, grind =]
theorem isRealPolyRootTuple_iff {n : ℕ} (f : ℝ[X]) (R_f : Fin n → ℂ) :
    IsRealPolyRootTuple f R_f ↔ (List.ofFn R_f : Multiset ℂ) = (f.map (algebraMap ℝ ℂ)).roots :=
  Iff.rfl

/-- Permuting the coordinates of a root tuple of `f` yields another root tuple of `f`. -/
theorem isComplexRootTuple_permAct {n : ℕ} {f : ℂ[X]} {R_f : Fin n → ℂ}
    (τ : Equiv.Perm (Fin n)) (hR : IsComplexRootTuple f R_f) :
    IsComplexRootTuple f (permAct τ R_f) := by
  rw [isComplexRootTuple_iff] at hR ⊢
  exact (Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm τ R_f)).trans hR

/-- Coordinate permutation invariance equivalence for `IsComplexRootTuple`. -/
@[grind =]
theorem isComplexRootTuple_permAct_iff {n : ℕ} {f : ℂ[X]} {R_f : Fin n → ℂ}
    (τ : Equiv.Perm (Fin n)) :
    IsComplexRootTuple f (permAct τ R_f) ↔ IsComplexRootTuple f R_f :=
  ⟨fun h ↦ by simpa using isComplexRootTuple_permAct τ⁻¹ h, isComplexRootTuple_permAct τ⟩

/-- Every complex polynomial of exact degree `n` admits a complex root `n`-tuple. -/
theorem exists_isComplexRootTuple {n : ℕ} (f : DegreeNPoly ℂ n) :
    ∃ R_f : Fin n → ℂ, IsComplexRootTuple f.1 R_f := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep f.1.roots
  have hlen : l.length = n := by
    have hcard : (l : Multiset ℂ).card = f.1.roots.card := congrArg Multiset.card hl
    simpa [DegreeNPoly.card_roots_complex f] using hcard
  refine ⟨fun i ↦ l[i.1]'(by omega), ?_⟩
  rw [isComplexRootTuple_iff]
  have hofFn : List.ofFn (fun i : Fin n ↦ l[i.1]'(by omega)) = l :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
  rw [hofFn]
  exact hl

/-- Chosen complex root `n`-tuple of a complex polynomial `f` of exact degree `n`. -/
noncomputable def complexRootTuple {n : ℕ} (f : DegreeNPoly ℂ n) : Fin n → ℂ :=
  (exists_isComplexRootTuple f).choose

/-- `complexRootTuple f` is a valid complex root tuple of `f.1`. -/
theorem complexRootTuple_spec {n : ℕ} (f : DegreeNPoly ℂ n) :
    IsComplexRootTuple f.1 (complexRootTuple f) :=
  (exists_isComplexRootTuple f).choose_spec

/-- Chosen complex root `n`-tuple of a real polynomial `f` of exact degree `n`. -/
noncomputable def realPolyRootTuple {n : ℕ} (f : DegreeNPoly ℝ n) : Fin n → ℂ :=
  complexRootTuple f.toComplex

theorem realPolyRootTuple_def {n : ℕ} (f : DegreeNPoly ℝ n) :
    realPolyRootTuple f = complexRootTuple f.toComplex := rfl

/-- `realPolyRootTuple f` is a valid root tuple of `f.1`. -/
theorem realPolyRootTuple_spec {n : ℕ} (f : DegreeNPoly ℝ n) :
    IsRealPolyRootTuple f.1 (realPolyRootTuple f) :=
  complexRootTuple_spec f.toComplex

/-- Multiplying a complex polynomial by a nonzero scalar preserves its root tuples. -/
theorem isComplexRootTuple_constMul {n : ℕ} {f : ℂ[X]} {R_f : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hR : IsComplexRootTuple f R_f) : IsComplexRootTuple (C c * f) R_f := by
  rwa [isComplexRootTuple_iff, roots_C_mul f hc]

/-- A tuple `z : Fin n → ℂ` is a complex root tuple of `∏ i : Fin n, (X - C (z i))`. -/
theorem isComplexRootTuple_prod_X_sub_C {n : ℕ} (z : Fin n → ℂ) :
    IsComplexRootTuple (∏ i : Fin n, (X - C (z i))) z := by
  rw [isComplexRootTuple_iff]
  have hne : (∏ i : Fin n, (X - C (z i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (z i)
  rw [roots_prod (fun i : Fin n ↦ X - C (z i)) Finset.univ hne]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map]

private lemma exists_perm_of_ofFn_perm :
    ∀ {n : ℕ} {R₁ R₂ : Fin n → ℂ},
      List.Perm (List.ofFn R₁) (List.ofFn R₂) → ∃ τ : Equiv.Perm (Fin n), R₂ = permAct τ R₁
  | 0, _, _, _ => ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | n + 1, R₁, R₂, hperm => by
      classical
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp (hperm.symm.subset (List.mem_ofFn.mpr ⟨0, rfl⟩))
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
      have hσ0 : permAct σ R₁ 0 = R₂ 0 := by simp [permAct, σ, hk]
      have hperm' : List.Perm (List.ofFn (permAct σ R₁)) (List.ofFn R₂) :=
        (Equiv.Perm.ofFn_comp_perm σ R₁).trans hperm
      rw [List.ofFn_succ, List.ofFn_succ, hσ0, List.perm_cons] at hperm'
      obtain ⟨τ', hτ'⟩ := exists_perm_of_ofFn_perm hperm'
      let liftPerm : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.cases 0 (fun i ↦ (τ' i).succ)
          invFun := Fin.cases 0 (fun i ↦ (τ'.symm i).succ)
          left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
          right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
      refine ⟨σ * liftPerm, funext (Fin.cases ?_ fun j ↦ ?_)⟩
      · exact hσ0.symm
      · simpa [permAct_mul, liftPerm, Function.comp_def] using congrFun hτ' j

/-- Any two complex root tuples of the same polynomial differ by a coordinate permutation. -/
theorem exists_perm_of_isComplexRootTuple {n : ℕ} {f : ℂ[X]} {R₁ R₂ : Fin n → ℂ}
    (h₁ : IsComplexRootTuple f R₁) (h₂ : IsComplexRootTuple f R₂) :
    ∃ τ : Equiv.Perm (Fin n), R₂ = permAct τ R₁ :=
  exists_perm_of_ofFn_perm (Multiset.coe_eq_coe.mp (h₁.trans h₂.symm))

/-! ### Permutation-invariant metrics on `ℂ^n` and the `ℓ_p` specialization -/

/-- Distance between `u, v : Fin n → ℂ` under an explicit `ρ : MetricSpace (Fin n → ℂ)`, avoiding
typeclass diamonds with the default `Pi` supremum metric. -/
def metricDist {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (u v : Fin n → ℂ) : ℝ :=
  @Dist.dist (Fin n → ℂ) ρ.toDist u v

theorem metricDist_def {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (u v : Fin n → ℂ) :
    metricDist ρ u v = @Dist.dist (Fin n → ℂ) ρ.toDist u v := rfl

@[simp, grind =]
theorem metricDist_self {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (u : Fin n → ℂ) :
    metricDist ρ u u = 0 := @dist_self (Fin n → ℂ) ρ.toPseudoMetricSpace u

/-- Symmetry of `metricDist ρ`. -/
theorem metricDist_comm {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (u v : Fin n → ℂ) :
    metricDist ρ u v = metricDist ρ v u := @dist_comm (Fin n → ℂ) ρ.toPseudoMetricSpace u v

/-- Non-negativity of `metricDist ρ`. -/
theorem metricDist_nonneg {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (u v : Fin n → ℂ) :
    0 ≤ metricDist ρ u v := @dist_nonneg (Fin n → ℂ) ρ.toPseudoMetricSpace u v

/-- Triangle inequality for `metricDist ρ`. -/
theorem metricDist_triangle {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (u v w : Fin n → ℂ) :
    metricDist ρ u w ≤ metricDist ρ u v + metricDist ρ v w :=
  @dist_triangle (Fin n → ℂ) ρ.toPseudoMetricSpace u v w

/-- Distinguishability for `metricDist ρ`. -/
theorem eq_of_metricDist_eq_zero {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) {u v : Fin n → ℂ}
    (h : metricDist ρ u v = 0) : u = v := @eq_of_dist_eq_zero (Fin n → ℂ) ρ u v h

@[simp, grind =]
theorem metricDist_eq_zero_iff {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) {u v : Fin n → ℂ} :
    metricDist ρ u v = 0 ↔ u = v := @dist_eq_zero (Fin n → ℂ) ρ u v

/-- Coordinate-permutation invariance of a metric `ρ` on `Fin n → ℂ`. -/
def IsPermInvariantMetric {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ),
    metricDist ρ (permAct σ u) (permAct σ v) = metricDist ρ u v

theorem isPermInvariantMetric_def {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) :
    IsPermInvariantMetric ρ =
      ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ),
        metricDist ρ (permAct σ u) (permAct σ v) = metricDist ρ u v := rfl

@[simp, grind =]
theorem isPermInvariantMetric_iff {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) :
    IsPermInvariantMetric ρ ↔
      ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ),
        metricDist ρ (permAct σ u) (permAct σ v) = metricDist ρ u v := Iff.rfl

/-- Canonical `ℓ_p` metric on `Fin n → ℂ` for `1 ≤ p ≤ ∞`, induced from `PiLp p`. -/
@[instance_reducible]
noncomputable def piLpComplexMetric (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MetricSpace (Fin n → ℂ) :=
  MetricSpace.induced (WithLp.toLp p : (Fin n → ℂ) → PiLp p (fun _ : Fin n ↦ ℂ))
    (WithLp.toLp_injective p) inferInstance

@[simp]
theorem metricDist_piLpComplexMetric {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u v : Fin n → ℂ) :
    metricDist (piLpComplexMetric n p) u v = dist (WithLp.toLp p u) (WithLp.toLp p v) := rfl

/-- Every `ℓ_p` metric on `Fin n → ℂ` (`1 ≤ p ≤ ∞`) is coordinate-permutation invariant. -/
theorem isPermInvariantMetric_piLpComplexMetric (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsPermInvariantMetric (piLpComplexMetric n p) := by
  intro σ u v
  simp only [metricDist_piLpComplexMetric]
  let iso := LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ σ.symm
  have hu : iso (WithLp.toLp p u) = WithLp.toLp p (permAct σ u) := by ext i; simp [iso, permAct]
  have hv : iso (WithLp.toLp p v) = WithLp.toLp p (permAct σ v) := by ext i; simp [iso, permAct]
  rw [← hu, ← hv, iso.dist_map]

/-- For `p = 1`, `piLpComplexMetric n 1` evaluates to `∑ i, ‖u i - v i‖`. -/
theorem metricDist_piLpComplexMetric_one {n : ℕ} (u v : Fin n → ℂ) :
    metricDist (piLpComplexMetric n 1) u v = ∑ i : Fin n, ‖u i - v i‖ := by
  rw [metricDist_piLpComplexMetric, PiLp.dist_eq_of_L1]
  simp [dist_eq_norm]

/-- If `‖u i - v i‖ ≤ B` for every `i` with `0 ≤ B` and `0 < n`, then the `1 / n`-normalized `ℓ_p`
distance `(1 / n) * ρ_p(u, v)` is at most `B` for every `1 ≤ p ≤ ∞`. -/
theorem one_div_mul_piLpComplexMetric_le_of_norm_le {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {u v : Fin n → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin n, ‖u i - v i‖ ≤ B) :
    (1 / (n : ℝ)) * metricDist (piLpComplexMetric n p) u v ≤ B := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [metricDist_piLpComplexMetric]
  rcases p.dichotomy with rfl | hp1
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsup : dist (WithLp.toLp ∞ u) (WithLp.toLp ∞ v) ≤ B := by
      rw [PiLp.dist_eq_iSup]
      exact ciSup_le fun i ↦ by simpa [dist_eq_norm] using h i
    have hdiv_le_one : 1 / (n : ℝ) ≤ 1 := by rw [div_le_iff₀ hn_pos, one_mul]; exact hn_one
    calc
      (1 / (n : ℝ)) * dist (WithLp.toLp ∞ u) (WithLp.toLp ∞ v) ≤ (1 / (n : ℝ)) * B :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hdiv_le_one hB
      _ = B := one_mul B
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.dist_eq_sum hp_pos]
    have hsum : (∑ i : Fin n, dist (u i) (v i) ^ p.toReal) ≤ (n : ℝ) * B ^ p.toReal := by
      calc
        (∑ i : Fin n, dist (u i) (v i) ^ p.toReal) ≤ ∑ _i : Fin n, B ^ p.toReal :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [dist_eq_norm]; exact Real.rpow_le_rpow (norm_nonneg _) (h i) hp_pos.le
        _ = (n : ℝ) * B ^ p.toReal := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_nn : 0 ≤ ∑ i : Fin n, dist (u i) (v i) ^ p.toReal :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg dist_nonneg _
    have hrpow : (∑ i : Fin n, dist (u i) (v i) ^ p.toReal) ^ (1 / p.toReal) ≤ (n : ℝ) * B := by
      calc
        (∑ i : Fin n, dist (u i) (v i) ^ p.toReal) ^ (1 / p.toReal)
            ≤ ((n : ℝ) * B ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow hsum_nn hsum (by positivity)
        _ = (n : ℝ) ^ (1 / p.toReal) * (B ^ p.toReal) ^ (1 / p.toReal) :=
          Real.mul_rpow hn_pos.le (Real.rpow_nonneg hB _)
        _ = (n : ℝ) ^ (1 / p.toReal) * B := by rw [one_div, Real.rpow_rpow_inv hB hp_pos.ne']
        _ ≤ (n : ℝ) ^ (1 : ℝ) * B := by
          have hexp : 1 / p.toReal ≤ 1 := by rw [div_le_iff₀ hp_pos, one_mul]; exact hp1
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn_one hexp) hB
        _ = (n : ℝ) * B := by rw [Real.rpow_one]
    calc
      (1 / (n : ℝ)) * (∑ i : Fin n, dist (u i) (v i) ^ p.toReal) ^ (1 / p.toReal)
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * B) := mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = B := by field_simp

/-! ### Tuple root distance, root-pseudometric `d_n`, and optimal permutations -/

/-- Minimum normalized distance `(1 / n) * min_{τ ∈ S_n} ρ(τ(R_f), R_g)` between two `n`-tuples. -/
noncomputable def tupleRootDist {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (R_f R_g : Fin n → ℂ) : ℝ :=
  (1 / (n : ℝ)) *
    Finset.univ.inf' Finset.univ_nonempty fun τ : Equiv.Perm (Fin n) ↦
      metricDist ρ (permAct τ R_f) R_g

theorem tupleRootDist_def {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (R_f R_g : Fin n → ℂ) :
    tupleRootDist ρ R_f R_g =
      (1 / (n : ℝ)) *
        Finset.univ.inf' Finset.univ_nonempty fun τ : Equiv.Perm (Fin n) ↦
          metricDist ρ (permAct τ R_f) R_g := rfl

/-- `tupleRootDist` is always non-negative. -/
theorem tupleRootDist_nonneg {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (R_f R_g : Fin n → ℂ) :
    0 ≤ tupleRootDist ρ R_f R_g :=
  mul_nonneg (by positivity)
    (Finset.le_inf' Finset.univ_nonempty _ fun τ _ ↦ metricDist_nonneg ρ (permAct τ R_f) R_g)

/-- Upper bound `tupleRootDist ρ R_f R_g ≤ (1 / n) * ρ(τ(R_f), R_g)` for any permutation `τ`. -/
theorem tupleRootDist_le_of_perm {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (R_f R_g : Fin n → ℂ) (τ : Equiv.Perm (Fin n)) :
    tupleRootDist ρ R_f R_g ≤ (1 / (n : ℝ)) * metricDist ρ (permAct τ R_f) R_g :=
  mul_le_mul_of_nonneg_left
    (Finset.inf'_le (fun σ : Equiv.Perm (Fin n) ↦ metricDist ρ (permAct σ R_f) R_g)
      (Finset.mem_univ τ))
    (by positivity)

/-- Existence of a permutation `τ` attaining `tupleRootDist ρ R_f R_g`. -/
theorem exists_perm_tupleRootDist_eq {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (R_f R_g : Fin n → ℂ) :
    ∃ τ : Equiv.Perm (Fin n),
      tupleRootDist ρ R_f R_g = (1 / (n : ℝ)) * metricDist ρ (permAct τ R_f) R_g := by
  obtain ⟨τ, _, hτ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦
      metricDist ρ (permAct σ R_f) R_g
  exact ⟨τ, by rw [tupleRootDist_def, hτ]⟩

@[simp, grind =]
theorem tupleRootDist_self {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (R_f : Fin n → ℂ) :
    tupleRootDist ρ R_f R_f = 0 :=
  le_antisymm (by simpa using tupleRootDist_le_of_perm ρ R_f R_f 1) (tupleRootDist_nonneg ρ R_f R_f)

/-- Left permutation invariance of `tupleRootDist` (holds for any metric `ρ`). -/
theorem tupleRootDist_permAct_left {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (σ : Equiv.Perm (Fin n)) (R_f R_g : Fin n → ℂ) :
    tupleRootDist ρ (permAct σ R_f) R_g = tupleRootDist ρ R_f R_g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq ρ R_f R_g
    rw [hτ]
    have hmul : permAct (σ⁻¹ * τ) (permAct σ R_f) = permAct τ R_f := by
      rw [permAct_mul, permAct_inv_permAct]
    simpa [hmul] using tupleRootDist_le_of_perm ρ (permAct σ R_f) R_g (σ⁻¹ * τ)
  · obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq ρ (permAct σ R_f) R_g
    rw [hτ, ← permAct_mul]
    exact tupleRootDist_le_of_perm ρ R_f R_g (σ * τ)

/-- Right permutation invariance of `tupleRootDist` under `IsPermInvariantMetric ρ`. -/
theorem tupleRootDist_permAct_right {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (σ : Equiv.Perm (Fin n)) (R_f R_g : Fin n → ℂ) :
    tupleRootDist ρ R_f (permAct σ R_g) = tupleRootDist ρ R_f R_g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq ρ R_f R_g
    rw [hτ, ← hρ σ (permAct τ R_f) R_g, ← permAct_mul]
    exact tupleRootDist_le_of_perm ρ R_f (permAct σ R_g) (τ * σ)
  · obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq ρ R_f (permAct σ R_g)
    rw [hτ]
    have hinv :
        metricDist ρ (permAct τ R_f) (permAct σ R_g) =
          metricDist ρ (permAct (τ * σ⁻¹) R_f) R_g := by
      rw [permAct_mul, ← hρ σ⁻¹ (permAct τ R_f) (permAct σ R_g), permAct_inv_permAct]
    rw [hinv]
    exact tupleRootDist_le_of_perm ρ R_f R_g (τ * σ⁻¹)

/-- Symmetry of `tupleRootDist` under `IsPermInvariantMetric ρ`. -/
theorem tupleRootDist_comm {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (R_f R_g : Fin n → ℂ) :
    tupleRootDist ρ R_f R_g = tupleRootDist ρ R_g R_f := by
  have hle : ∀ u v : Fin n → ℂ, tupleRootDist ρ u v ≤ tupleRootDist ρ v u := fun u v ↦ by
    obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq ρ v u
    rw [hτ, ← hρ τ⁻¹ (permAct τ v) u, permAct_inv_permAct, metricDist_comm]
    exact tupleRootDist_le_of_perm ρ u v τ⁻¹
  exact le_antisymm (hle R_f R_g) (hle R_g R_f)

/-- Triangle inequality for `tupleRootDist` under `IsPermInvariantMetric ρ`. -/
theorem tupleRootDist_triangle {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (R_f R_g R_h : Fin n → ℂ) :
    tupleRootDist ρ R_f R_h ≤ tupleRootDist ρ R_f R_g + tupleRootDist ρ R_g R_h := by
  obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq ρ R_f R_g
  obtain ⟨γ, hγ⟩ := exists_perm_tupleRootDist_eq ρ R_g R_h
  calc
    tupleRootDist ρ R_f R_h ≤ (1 / (n : ℝ)) * metricDist ρ (permAct (τ * γ) R_f) R_h :=
      tupleRootDist_le_of_perm ρ R_f R_h (τ * γ)
    _ = (1 / (n : ℝ)) * metricDist ρ (permAct γ (permAct τ R_f)) R_h := by rw [permAct_mul]
    _ ≤ (1 / (n : ℝ)) *
          (metricDist ρ (permAct γ (permAct τ R_f)) (permAct γ R_g) +
            metricDist ρ (permAct γ R_g) R_h) :=
      mul_le_mul_of_nonneg_left
        (metricDist_triangle ρ (permAct γ (permAct τ R_f)) (permAct γ R_g) R_h) (by positivity)
    _ = tupleRootDist ρ R_f R_g + tupleRootDist ρ R_g R_h := by
      rw [hρ γ (permAct τ R_f) R_g, mul_add, ← hτ, ← hγ]

/-- Root-pseudometric `d_n(f, g)` on `DegreeNPoly ℂ n`. -/
noncomputable def complexRootPseudometric {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (f g : DegreeNPoly ℂ n) : ℝ :=
  tupleRootDist ρ (complexRootTuple f) (complexRootTuple g)

theorem complexRootPseudometric_def {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (f g : DegreeNPoly ℂ n) :
    complexRootPseudometric ρ f g = tupleRootDist ρ (complexRootTuple f) (complexRootTuple g) := rfl

/-- Root-pseudometric `d_n(f, g)` on `DegreeNPoly ℝ n` via complexification. -/
noncomputable def rootPseudometric {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (f g : DegreeNPoly ℝ n) : ℝ :=
  complexRootPseudometric ρ f.toComplex g.toComplex

theorem rootPseudometric_def {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (f g : DegreeNPoly ℝ n) :
    rootPseudometric ρ f g = complexRootPseudometric ρ f.toComplex g.toComplex := rfl

/-- Independence of root-tuple ordering for `complexRootPseudometric` under
`IsPermInvariantMetric ρ`. -/
theorem complexRootPseudometric_eq_tupleRootDist_of_isComplexRootTuple {n : ℕ}
    {ρ : MetricSpace (Fin n → ℂ)} (hρ : IsPermInvariantMetric ρ) {f g : DegreeNPoly ℂ n}
    {R_f R_g : Fin n → ℂ} (hf : IsComplexRootTuple f.1 R_f) (hg : IsComplexRootTuple g.1 R_g) :
    complexRootPseudometric ρ f g = tupleRootDist ρ R_f R_g := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_isComplexRootTuple (complexRootTuple_spec f) hf
  obtain ⟨τ, hτ⟩ := exists_perm_of_isComplexRootTuple (complexRootTuple_spec g) hg
  rw [complexRootPseudometric_def, ← tupleRootDist_permAct_left ρ σ, ← hσ,
    ← tupleRootDist_permAct_right hρ τ, ← hτ]

/-- Independence of root-tuple ordering for `rootPseudometric` under `IsPermInvariantMetric ρ`. -/
theorem rootPseudometric_eq_tupleRootDist_of_isRealPolyRootTuple {n : ℕ}
    {ρ : MetricSpace (Fin n → ℂ)} (hρ : IsPermInvariantMetric ρ) {f g : DegreeNPoly ℝ n}
    {R_f R_g : Fin n → ℂ} (hf : IsRealPolyRootTuple f.1 R_f) (hg : IsRealPolyRootTuple g.1 R_g) :
    rootPseudometric ρ f g = tupleRootDist ρ R_f R_g :=
  complexRootPseudometric_eq_tupleRootDist_of_isComplexRootTuple hρ hf hg

/-- Upper bound on `complexRootPseudometric ρ f g` from any root tuples `R_f`, `R_g` and `τ`. -/
theorem complexRootPseudometric_le_of_isComplexRootTuple {n : ℕ}
    {ρ : MetricSpace (Fin n → ℂ)} (hρ : IsPermInvariantMetric ρ) {f g : DegreeNPoly ℂ n}
    {R_f R_g : Fin n → ℂ} (hf : IsComplexRootTuple f.1 R_f) (hg : IsComplexRootTuple g.1 R_g)
    (τ : Equiv.Perm (Fin n)) :
    complexRootPseudometric ρ f g ≤ (1 / (n : ℝ)) * metricDist ρ (permAct τ R_f) R_g := by
  rw [complexRootPseudometric_eq_tupleRootDist_of_isComplexRootTuple hρ hf hg]
  exact tupleRootDist_le_of_perm ρ R_f R_g τ

@[simp, grind =]
theorem complexRootPseudometric_self {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (f : DegreeNPoly ℂ n) : complexRootPseudometric ρ f f = 0 :=
  tupleRootDist_self ρ (complexRootTuple f)

/-- Non-negativity of `complexRootPseudometric`. -/
theorem complexRootPseudometric_nonneg {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (f g : DegreeNPoly ℂ n) : 0 ≤ complexRootPseudometric ρ f g :=
  tupleRootDist_nonneg ρ (complexRootTuple f) (complexRootTuple g)

/-- Symmetry of `complexRootPseudometric` under `IsPermInvariantMetric ρ`. -/
theorem complexRootPseudometric_comm {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (f g : DegreeNPoly ℂ n) :
    complexRootPseudometric ρ f g = complexRootPseudometric ρ g f :=
  tupleRootDist_comm hρ (complexRootTuple f) (complexRootTuple g)

/-- Triangle inequality for `complexRootPseudometric` under `IsPermInvariantMetric ρ`. -/
theorem complexRootPseudometric_triangle {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (f g h : DegreeNPoly ℂ n) :
    complexRootPseudometric ρ f h ≤
      complexRootPseudometric ρ f g + complexRootPseudometric ρ g h :=
  tupleRootDist_triangle hρ (complexRootTuple f) (complexRootTuple g) (complexRootTuple h)

@[simp, grind =]
theorem rootPseudometric_self {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (f : DegreeNPoly ℝ n) :
    rootPseudometric ρ f f = 0 := complexRootPseudometric_self ρ f.toComplex

/-- Non-negativity of `rootPseudometric`. -/
theorem rootPseudometric_nonneg {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (f g : DegreeNPoly ℝ n) :
    0 ≤ rootPseudometric ρ f g := complexRootPseudometric_nonneg ρ f.toComplex g.toComplex

/-- Symmetry of `rootPseudometric` under `IsPermInvariantMetric ρ`. -/
theorem rootPseudometric_comm {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (f g : DegreeNPoly ℝ n) :
    rootPseudometric ρ f g = rootPseudometric ρ g f :=
  complexRootPseudometric_comm hρ f.toComplex g.toComplex

/-- Triangle inequality for `rootPseudometric` under `IsPermInvariantMetric ρ`. -/
theorem rootPseudometric_triangle {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (f g h : DegreeNPoly ℝ n) :
    rootPseudometric ρ f h ≤ rootPseudometric ρ f g + rootPseudometric ρ g h :=
  complexRootPseudometric_triangle hρ f.toComplex g.toComplex h.toComplex

/-- `PseudoMetricSpace` structure on `DegreeNPoly ℂ n` induced by `complexRootPseudometric ρ`. -/
@[instance_reducible]
noncomputable def complexRootPseudoMetricSpace {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (hρ : IsPermInvariantMetric ρ) : PseudoMetricSpace (DegreeNPoly ℂ n) where
  dist := complexRootPseudometric ρ
  dist_self := complexRootPseudometric_self ρ
  dist_comm := complexRootPseudometric_comm hρ
  dist_triangle := complexRootPseudometric_triangle hρ
  edist f g := ENNReal.ofReal (complexRootPseudometric ρ f g)
  edist_dist _ _ := rfl

/-- `PseudoMetricSpace` structure on `DegreeNPoly ℝ n` induced by `rootPseudometric ρ`. -/
@[instance_reducible]
noncomputable def rootPseudoMetricSpace {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (hρ : IsPermInvariantMetric ρ) : PseudoMetricSpace (DegreeNPoly ℝ n) where
  dist := rootPseudometric ρ
  dist_self := rootPseudometric_self ρ
  dist_comm := rootPseudometric_comm hρ
  dist_triangle := rootPseudometric_triangle hρ
  edist f g := ENNReal.ofReal (rootPseudometric ρ f g)
  edist_dist _ _ := rfl

/-- Set of optimal permutations `τ ∈ S_n` achieving `tupleRootDist ρ R_f R_g`. -/
def tupleOptimalPermSet {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (R_f R_g : Fin n → ℂ) :
    Set (Equiv.Perm (Fin n)) :=
  {τ | tupleRootDist ρ R_f R_g = (1 / (n : ℝ)) * metricDist ρ (permAct τ R_f) R_g}

theorem tupleOptimalPermSet_def {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (R_f R_g : Fin n → ℂ) :
    tupleOptimalPermSet ρ R_f R_g =
      {τ | tupleRootDist ρ R_f R_g = (1 / (n : ℝ)) * metricDist ρ (permAct τ R_f) R_g} := rfl

@[simp, grind =]
theorem mem_tupleOptimalPermSet_iff {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (R_f R_g : Fin n → ℂ)
    (τ : Equiv.Perm (Fin n)) :
    τ ∈ tupleOptimalPermSet ρ R_f R_g ↔
      tupleRootDist ρ R_f R_g = (1 / (n : ℝ)) * metricDist ρ (permAct τ R_f) R_g := Iff.rfl

/-- Set $\mathrm{Rep}_{\mathbf{d}_n}(f, g)$ of optimal permutations achieving
`rootPseudometric ρ f g` with respect to `realPolyRootTuple f` and `realPolyRootTuple g`. -/
noncomputable def optimalPermSet {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (f g : DegreeNPoly ℝ n) :
    Set (Equiv.Perm (Fin n)) :=
  tupleOptimalPermSet ρ (realPolyRootTuple f) (realPolyRootTuple g)

theorem optimalPermSet_def {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (f g : DegreeNPoly ℝ n) :
    optimalPermSet ρ f g = tupleOptimalPermSet ρ (realPolyRootTuple f) (realPolyRootTuple g) := rfl

@[simp, grind =]
theorem mem_optimalPermSet_iff {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (f g : DegreeNPoly ℝ n)
    (τ : Equiv.Perm (Fin n)) :
    τ ∈ optimalPermSet ρ f g ↔
      rootPseudometric ρ f g =
        (1 / (n : ℝ)) * metricDist ρ (permAct τ (realPolyRootTuple f)) (realPolyRootTuple g) :=
  Iff.rfl

/-- $\mathrm{Rep}_{\mathbf{d}_n}(f, g)$ is always nonempty. -/
theorem optimalPermSet_nonempty {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (f g : DegreeNPoly ℝ n) :
    (optimalPermSet ρ f g).Nonempty :=
  exists_perm_tupleRootDist_eq ρ (realPolyRootTuple f) (realPolyRootTuple g)

/-- The identity permutation belongs to $\mathrm{Rep}_{\mathbf{d}_n}(f, f)$. -/
theorem one_mem_optimalPermSet_self {n : ℕ} (ρ : MetricSpace (Fin n → ℂ)) (f : DegreeNPoly ℝ n) :
    (1 : Equiv.Perm (Fin n)) ∈ optimalPermSet ρ f f := by simp

/-- Under `IsPermInvariantMetric ρ`, `τ⁻¹ ∈ optimalPermSet ρ g f ↔ τ ∈ optimalPermSet ρ f g`. -/
theorem inv_mem_optimalPermSet_iff {n : ℕ} {ρ : MetricSpace (Fin n → ℂ)}
    (hρ : IsPermInvariantMetric ρ) (f g : DegreeNPoly ℝ n) (τ : Equiv.Perm (Fin n)) :
    τ⁻¹ ∈ optimalPermSet ρ g f ↔ τ ∈ optimalPermSet ρ f g := by
  rw [mem_optimalPermSet_iff, mem_optimalPermSet_iff, rootPseudometric_comm hρ g f,
    ← hρ τ (permAct τ⁻¹ (realPolyRootTuple g)) (realPolyRootTuple f),
    permAct_permAct_inv, metricDist_comm]

/-- Scaling a complex exact-degree-`n` polynomial by `c ≠ 0` gives zero `complexRootPseudometric`
distance from `f`. -/
theorem complexRootPseudometric_constMul_left {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    {c : ℂ} (hc : c ≠ 0) (f : DegreeNPoly ℂ n) :
    complexRootPseudometric ρ (DegreeNPoly.constMul c hc f) f = 0 := by
  have hcf : IsComplexRootTuple f.1 (complexRootTuple (DegreeNPoly.constMul c hc f)) := by
    have hspec := complexRootTuple_spec (DegreeNPoly.constMul c hc f)
    rwa [isComplexRootTuple_iff, DegreeNPoly.coe_constMul, roots_C_mul f.1 hc] at hspec
  obtain ⟨σ, hσ⟩ := exists_perm_of_isComplexRootTuple (complexRootTuple_spec f) hcf
  rw [complexRootPseudometric_def, hσ, tupleRootDist_permAct_left, tupleRootDist_self]

/-- Scaling a real exact-degree-`n` polynomial by `c ≠ 0` gives zero `rootPseudometric` distance
from `f`. -/
theorem rootPseudometric_constMul_left {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    {c : ℝ} (hc : c ≠ 0) (f : DegreeNPoly ℝ n) :
    rootPseudometric ρ (DegreeNPoly.constMul c hc f) f = 0 := by
  have hc' : algebraMap ℝ ℂ c ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective).mpr hc
  have hto :
      (DegreeNPoly.constMul c hc f).toComplex =
        DegreeNPoly.constMul (algebraMap ℝ ℂ c) hc' f.toComplex := by
    apply DegreeNPoly.ext
    simp [Polynomial.map_mul]
  rw [rootPseudometric_def, hto]
  exact complexRootPseudometric_constMul_left ρ hc' f.toComplex

/-- Failure of distinguishability for `rootPseudometric`: for every `f : DegreeNPoly ℝ n`,
`constMul 2 two_ne_zero f ≠ f` while `rootPseudometric ρ (constMul 2 two_ne_zero f) f = 0`. -/
theorem exists_ne_and_rootPseudometric_eq_zero {n : ℕ} (ρ : MetricSpace (Fin n → ℂ))
    (f : DegreeNPoly ℝ n) :
    ∃ g : DegreeNPoly ℝ n, g ≠ f ∧ rootPseudometric ρ g f = 0 := by
  refine ⟨DegreeNPoly.constMul 2 two_ne_zero f, ?_, rootPseudometric_constMul_left ρ two_ne_zero f⟩
  intro heq
  have hval : C (2 : ℝ) * f.1 = f.1 := congrArg Subtype.val heq
  have hsub : (C (2 : ℝ) - 1) * f.1 = 0 := by
    rw [sub_mul, one_mul, hval, sub_self]
  have hc1 : C (2 : ℝ) - 1 ≠ 0 := by rw [← C_1, ← map_sub]; exact C_ne_zero.mpr (by norm_num)
  exact f.coe_ne_zero ((mul_eq_zero.mp hsub).resolve_left hc1)

/-! ### Counterexample without coordinate-permutation invariance -/

/-- Weighted `ℓ_1` metric on `Fin 2 → ℂ` with distance `‖u 0 - v 0‖ + 10 * ‖u 1 - v 1‖`. -/
@[instance_reducible]
noncomputable def weightedL1MetricFin2 : MetricSpace (Fin 2 → ℂ) :=
  MetricSpace.induced
    (fun u : Fin 2 → ℂ ↦
      (WithLp.toLp 1 (Fin.cases (u 0) (fun _ ↦ (10 : ℂ) * u 1)) : PiLp 1 (fun _ : Fin 2 ↦ ℂ)))
    (fun u v huv ↦ by
      have hfun := congrArg WithLp.ofLp huv
      ext i
      fin_cases i
      · exact congrFun hfun 0
      · exact mul_left_cancel₀ (by norm_num)
          (congrFun hfun 1 : (10 : ℂ) * u 1 = (10 : ℂ) * v 1))
    inferInstance

@[simp, grind =]
theorem metricDist_weightedL1MetricFin2 (u v : Fin 2 → ℂ) :
    metricDist weightedL1MetricFin2 u v = ‖u 0 - v 0‖ + 10 * ‖u 1 - v 1‖ := by
  have hdist :
      metricDist weightedL1MetricFin2 u v =
        dist
          (WithLp.toLp 1 (Fin.cases (u 0) (fun _ ↦ (10 : ℂ) * u 1)) :
            PiLp 1 (fun _ : Fin 2 ↦ ℂ))
          (WithLp.toLp 1 (Fin.cases (v 0) (fun _ ↦ (10 : ℂ) * v 1))) := rfl
  rw [hdist, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1]
  simp only [Fin.cases_zero, Fin.cases_succ, dist_eq_norm, ← mul_sub, norm_mul]
  norm_num

/-- First monic squarefree real quadratic `f₁(x) = x(x - 1)` for the symmetry counterexample. -/
noncomputable def erratumQuad1 : DegreeNPoly ℝ 2 := DegreeNPoly.ofProdLinear ![0, 1]

/-- Second monic squarefree real quadratic `f₂(x) = (x - 2)(x - 10)` for the symmetry
counterexample. -/
noncomputable def erratumQuad2 : DegreeNPoly ℝ 2 := DegreeNPoly.ofProdLinear ![2, 10]

/-- Third monic squarefree real quadratic `f₃(x) = (x - 20)(x - 100)` for the symmetry
counterexample. -/
noncomputable def erratumQuad3 : DegreeNPoly ℝ 2 := DegreeNPoly.ofProdLinear ![20, 100]

private lemma monic_and_squarefree_ofProdLinear_fin2 {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    (DegreeNPoly.ofProdLinear ![a, b]).1.Monic ∧
      Squarefree (DegreeNPoly.ofProdLinear ![a, b]).1 := by
  refine ⟨DegreeNPoly.monic_ofProdLinear ![a, b], ?_⟩
  have hprod : (DegreeNPoly.ofProdLinear ![a, b]).1 = (X - C a) * (X - C b) := by
    rw [DegreeNPoly.coe_ofProdLinear, Fin.prod_univ_two]
    simp
  rw [hprod]
  exact (Separable.mul (separable_X_sub_C (x := a)) (separable_X_sub_C (x := b))
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit)).squarefree

/-- `erratumQuad1`, `erratumQuad2`, and `erratumQuad3` are monic and squarefree in `ℝ[X]`. -/
theorem erratumQuad_monic_and_squarefree :
    (erratumQuad1.1.Monic ∧ Squarefree erratumQuad1.1) ∧
      (erratumQuad2.1.Monic ∧ Squarefree erratumQuad2.1) ∧
      (erratumQuad3.1.Monic ∧ Squarefree erratumQuad3.1) :=
  ⟨monic_and_squarefree_ofProdLinear_fin2 (by norm_num : (0 : ℝ) ≠ 1),
    monic_and_squarefree_ofProdLinear_fin2 (by norm_num : (2 : ℝ) ≠ 10),
    monic_and_squarefree_ofProdLinear_fin2 (by norm_num : (20 : ℝ) ≠ 100)⟩

private lemma perm_fin2_eq_one_or_swap (τ : Equiv.Perm (Fin 2)) :
    τ = 1 ∨ τ = Equiv.swap 0 1 := by
  rcases Fin.exists_fin_two.mp ⟨τ 0, rfl⟩ with h0 | h0
  · left
    have h1 : τ 1 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨τ 1, rfl⟩ with h1 | h1
      · exact False.elim (by have := τ.injective (h0.trans h1.symm); norm_num at this)
      · exact h1
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
  · right
    have h1 : τ 1 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨τ 1, rfl⟩ with h1 | h1
      · exact h1
      · exact False.elim (by have := τ.injective (h0.trans h1.symm); norm_num at this)
    ext i
    fin_cases i <;> simp [h0, h1]

private lemma tupleRootDist_fin2_eq (ρ : MetricSpace (Fin 2 → ℂ)) (u v : Fin 2 → ℂ) :
    tupleRootDist ρ u v =
      (1 / 2 : ℝ) * min (metricDist ρ u v) (metricDist ρ (permAct (Equiv.swap 0 1) u) v) := by
  rw [tupleRootDist_def]
  congr 1
  refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' Finset.univ_nonempty _ fun τ _ ↦ ?_)
  · have h1 := Finset.inf'_le (fun τ : Equiv.Perm (Fin 2) ↦ metricDist ρ (permAct τ u) v)
      (Finset.mem_univ 1)
    simpa only [permAct_one] using h1
  · exact Finset.inf'_le (fun τ : Equiv.Perm (Fin 2) ↦ metricDist ρ (permAct τ u) v)
      (Finset.mem_univ (Equiv.swap 0 1))
  · rcases perm_fin2_eq_one_or_swap τ with rfl | rfl
    · simp
    · exact min_le_right _ _

private lemma rootTuple_fin2_cases {a b : ℝ} {u : Fin 2 → ℂ}
    (hu : IsRealPolyRootTuple (DegreeNPoly.ofProdLinear ![a, b]).1 u) :
    (u 0 = (a : ℂ) ∧ u 1 = (b : ℂ)) ∨ (u 0 = (b : ℂ) ∧ u 1 = (a : ℂ)) := by
  have hcanon :
      IsComplexRootTuple ((DegreeNPoly.ofProdLinear ![a, b]).1.map (algebraMap ℝ ℂ))
        ![(a : ℂ), (b : ℂ)] := by
    have hmap :
        ((DegreeNPoly.ofProdLinear ![a, b]).1.map (algebraMap ℝ ℂ)) =
          ∏ i : Fin 2, (X - C (![(a : ℂ), (b : ℂ)] i)) := by
      rw [DegreeNPoly.coe_ofProdLinear, Polynomial.map_prod]
      simp [Fin.prod_univ_two]
    rw [hmap]
    exact isComplexRootTuple_prod_X_sub_C ![(a : ℂ), (b : ℂ)]
  obtain ⟨τ, rfl⟩ := exists_perm_of_isComplexRootTuple hcanon hu
  rcases perm_fin2_eq_one_or_swap τ with rfl | rfl
  · left; simp
  · right; simp

private lemma norm_sub_ofReal (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Counterexample showing the necessity of coordinate-permutation invariance of `ρ`: for
`weightedL1MetricFin2` on `ℂ^2`, there is **no** root-tuple assignment
`R : DegreeNPoly ℝ 2 → (Fin 2 → ℂ)` satisfying `∀ f, IsRealPolyRootTuple f.1 (R f)` for which
`fun f g ↦ tupleRootDist weightedL1MetricFin2 (R f) (R g)` is symmetric on `DegreeNPoly ℝ 2`. -/
theorem not_exists_symm_rootTuple_weightedL1MetricFin2 :
    ¬ ∃ R : DegreeNPoly ℝ 2 → (Fin 2 → ℂ),
        (∀ f : DegreeNPoly ℝ 2, IsRealPolyRootTuple f.1 (R f)) ∧
        ∀ f g : DegreeNPoly ℝ 2,
          tupleRootDist weightedL1MetricFin2 (R f) (R g) =
            tupleRootDist weightedL1MetricFin2 (R g) (R f) := by
  rintro ⟨R, hR, hsymm⟩
  have h1 := rootTuple_fin2_cases (hR erratumQuad1)
  have h2 := rootTuple_fin2_cases (hR erratumQuad2)
  have h3 := rootTuple_fin2_cases (hR erratumQuad3)
  have hsymm12 := hsymm erratumQuad1 erratumQuad2
  have hsymm23 := hsymm erratumQuad2 erratumQuad3
  simp only [tupleRootDist_fin2_eq, metricDist_weightedL1MetricFin2, permAct_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at hsymm12 hsymm23
  rcases h1 with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;>
    rcases h2 with ⟨h20, h21⟩ | ⟨h20, h21⟩
  · rw [h10, h11, h20, h21] at hsymm12
    repeat rw [norm_sub_ofReal] at hsymm12
    norm_num [min_def] at hsymm12
  · rcases h3 with ⟨h30, h31⟩ | ⟨h30, h31⟩
    · rw [h20, h21, h30, h31] at hsymm23
      repeat rw [norm_sub_ofReal] at hsymm23
      norm_num [min_def] at hsymm23
    · rw [h20, h21, h30, h31] at hsymm23
      repeat rw [norm_sub_ofReal] at hsymm23
      norm_num [min_def] at hsymm23
  · rw [h10, h11, h20, h21] at hsymm12
    repeat rw [norm_sub_ofReal] at hsymm12
    norm_num [min_def] at hsymm12
  · rw [h10, h11, h20, h21] at hsymm12
    repeat rw [norm_sub_ofReal] at hsymm12
    norm_num [min_def] at hsymm12

/-! ### Pseudogcd sets and approximate greatest common divisors -/

/-- Canonical monic greatest common divisor `normalize (EuclideanDomain.gcd p q)` over a field. -/
noncomputable def monicGcd {F : Type*} [Field F] (p q : F[X]) : F[X] :=
  let _ : DecidableEq F := Classical.decEq F
  let _ : DecidableEq F[X] := Classical.decEq F[X]
  normalize (EuclideanDomain.gcd p q)

theorem monicGcd_def {F : Type*} [Field F] [DecidableEq F] (p q : F[X]) :
    monicGcd p q = normalize (EuclideanDomain.gcd p q) := by
  unfold monicGcd
  congr!

@[simp, grind =]
theorem monicGcd_eq_normalize_gcd {F : Type*} [Field F] [DecidableEq F] (p q : F[X]) :
    monicGcd p q = normalize (EuclideanDomain.gcd p q) := monicGcd_def p q

/-- Whenever `p ≠ 0`, `monicGcd p q` is monic. -/
theorem monic_monicGcd_of_ne_zero_left {F : Type*} [Field F] {p q : F[X]} (hp : p ≠ 0) :
    (monicGcd p q).Monic := by
  classical
  rw [monicGcd_eq_normalize_gcd]
  exact monic_normalize fun h0 ↦ hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1

/-- `monicGcd p q` divides `p`. -/
theorem monicGcd_dvd_left {F : Type*} [Field F] (p q : F[X]) : monicGcd p q ∣ p := by
  classical
  rw [monicGcd_eq_normalize_gcd, normalize_dvd_iff]
  exact EuclideanDomain.gcd_dvd_left p q

/-- `monicGcd p q` divides `q`. -/
theorem monicGcd_dvd_right {F : Type*} [Field F] (p q : F[X]) : monicGcd p q ∣ q := by
  classical
  rw [monicGcd_eq_normalize_gcd, normalize_dvd_iff]
  exact EuclideanDomain.gcd_dvd_right p q

/-- Every common divisor of `p` and `q` divides `monicGcd p q`. -/
theorem dvd_monicGcd {F : Type*} [Field F] {d p q : F[X]} (hp : d ∣ p) (hq : d ∣ q) :
    d ∣ monicGcd p q := by
  classical
  rw [monicGcd_eq_normalize_gcd, dvd_normalize_iff]
  exact EuclideanDomain.dvd_gcd hp hq

/-- Extension of scalars over fields commutes with `monicGcd` whenever `p ≠ 0`. -/
theorem map_monicGcd {F K : Type*} [Field F] [Field K] (φ : F →+* K) {p q : F[X]}
    (hp : p ≠ 0) : (monicGcd p q).map φ = monicGcd (p.map φ) (q.map φ) := by
  classical
  have hm₁ : ((monicGcd p q).map φ).Monic := (monic_monicGcd_of_ne_zero_left hp).map φ
  have hm₂ : (monicGcd (p.map φ) (q.map φ)).Monic :=
    monic_monicGcd_of_ne_zero_left (Polynomial.map_ne_zero hp)
  have hd₁ : (monicGcd p q).map φ ∣ monicGcd (p.map φ) (q.map φ) :=
    dvd_monicGcd (Polynomial.map_dvd φ (monicGcd_dvd_left p q))
      (Polynomial.map_dvd φ (monicGcd_dvd_right p q))
  have hd₂ : monicGcd (p.map φ) (q.map φ) ∣ (monicGcd p q).map φ := by
    have hgcd : EuclideanDomain.gcd (p.map φ) (q.map φ) = (EuclideanDomain.gcd p q).map φ :=
      gcd_map φ
    have hd : monicGcd (p.map φ) (q.map φ) ∣ (EuclideanDomain.gcd p q).map φ := by
      rw [← hgcd]
      exact EuclideanDomain.dvd_gcd (monicGcd_dvd_left _ _) (monicGcd_dvd_right _ _)
    have hnorm : EuclideanDomain.gcd p q ∣ monicGcd p q := by
      rw [monicGcd_eq_normalize_gcd]
      exact dvd_normalize_iff.mpr dvd_rfl
    exact hd.trans (Polynomial.map_dvd φ hnorm)
  exact eq_of_monic_of_associated hm₁ hm₂ (associated_of_dvd_dvd hd₁ hd₂)

/-- Pseudogcd set of tolerance `σ` for complex polynomials `P` of degree `n` and `Q` of degree `m`,
consisting of canonical monic greatest common divisors `monicGcd pTilde.1 qTilde.1` over complex
perturbations `(pTilde, qTilde)` within root-pseudometric tolerance `σ`. -/
def complexPseudoGcdSet {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) (σ : ℝ) :
    Set ℂ[X] :=
  {g | ∃ (pTilde : DegreeNPoly ℂ n) (qTilde : DegreeNPoly ℂ m),
    complexRootPseudometric ρP P pTilde ≤ σ ∧
      complexRootPseudometric ρQ Q qTilde ≤ σ ∧ g = monicGcd pTilde.1 qTilde.1}

theorem complexPseudoGcdSet_def {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) (σ : ℝ) :
    complexPseudoGcdSet ρP ρQ P Q σ =
      {g | ∃ (pTilde : DegreeNPoly ℂ n) (qTilde : DegreeNPoly ℂ m),
        complexRootPseudometric ρP P pTilde ≤ σ ∧
          complexRootPseudometric ρQ Q qTilde ≤ σ ∧ g = monicGcd pTilde.1 qTilde.1} := rfl

@[simp, grind =]
theorem mem_complexPseudoGcdSet_iff {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) (σ : ℝ)
    (g : ℂ[X]) :
    g ∈ complexPseudoGcdSet ρP ρQ P Q σ ↔
      ∃ (pTilde : DegreeNPoly ℂ n) (qTilde : DegreeNPoly ℂ m),
        complexRootPseudometric ρP P pTilde ≤ σ ∧
          complexRootPseudometric ρQ Q qTilde ≤ σ ∧ g = monicGcd pTilde.1 qTilde.1 := Iff.rfl

/-- Pseudogcd set of tolerance `σ` for real polynomials `P` of degree `n` and `Q` of degree `m`,
consisting of canonical monic greatest common divisors `monicGcd pTilde.1 qTilde.1` in `ℝ[X]` over
real perturbations `(pTilde, qTilde)` within root-pseudometric tolerance `σ`. -/
def realPseudoGcdSet {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) (σ : ℝ) :
    Set ℝ[X] :=
  {g | ∃ (pTilde : DegreeNPoly ℝ n) (qTilde : DegreeNPoly ℝ m),
    rootPseudometric ρP P pTilde ≤ σ ∧
      rootPseudometric ρQ Q qTilde ≤ σ ∧ g = monicGcd pTilde.1 qTilde.1}

theorem realPseudoGcdSet_def {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) (σ : ℝ) :
    realPseudoGcdSet ρP ρQ P Q σ =
      {g | ∃ (pTilde : DegreeNPoly ℝ n) (qTilde : DegreeNPoly ℝ m),
        rootPseudometric ρP P pTilde ≤ σ ∧
          rootPseudometric ρQ Q qTilde ≤ σ ∧ g = monicGcd pTilde.1 qTilde.1} := rfl

@[simp, grind =]
theorem mem_realPseudoGcdSet_iff {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) (σ : ℝ)
    (g : ℝ[X]) :
    g ∈ realPseudoGcdSet ρP ρQ P Q σ ↔
      ∃ (pTilde : DegreeNPoly ℝ n) (qTilde : DegreeNPoly ℝ m),
        rootPseudometric ρP P pTilde ≤ σ ∧
          rootPseudometric ρQ Q qTilde ≤ σ ∧ g = monicGcd pTilde.1 qTilde.1 := Iff.rfl

/-- Complexifying an element of `realPseudoGcdSet` lands in `complexPseudoGcdSet` for
`(P.toComplex, Q.toComplex)`. -/
theorem map_mem_complexPseudoGcdSet_of_mem_realPseudoGcdSet {n m : ℕ}
    (ρP : MetricSpace (Fin n → ℂ)) (ρQ : MetricSpace (Fin m → ℂ))
    {P : DegreeNPoly ℝ n} {Q : DegreeNPoly ℝ m} {σ : ℝ} {g : ℝ[X]}
    (hg : g ∈ realPseudoGcdSet ρP ρQ P Q σ) :
    g.map (algebraMap ℝ ℂ) ∈ complexPseudoGcdSet ρP ρQ P.toComplex Q.toComplex σ := by
  obtain ⟨pTilde, qTilde, hP, hQ, rfl⟩ := hg
  exact ⟨pTilde.toComplex, qTilde.toComplex, hP, hQ,
    map_monicGcd (algebraMap ℝ ℂ) pTilde.coe_ne_zero⟩

/-- Approximate greatest common divisor predicate $\mathrm{agcd}_\rho^\sigma(P, Q)$ over `ℂ`: `G`
belongs to `complexPseudoGcdSet`, attains maximum `natDegree` over `complexPseudoGcdSet`, and
admits a witnessing pair `(pTilde, qTilde)` that is Pareto-minimal in
`(d_n(P, pTilde), d_m(Q, qTilde))` among maximum-degree realizations. -/
def IsApproxGcdComplex {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) (σ : ℝ)
    (G : ℂ[X]) : Prop :=
  G ∈ complexPseudoGcdSet ρP ρQ P Q σ ∧
    (∀ g ∈ complexPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree) ∧
    ∃ (pTilde : DegreeNPoly ℂ n) (qTilde : DegreeNPoly ℂ m),
      complexRootPseudometric ρP P pTilde ≤ σ ∧ complexRootPseudometric ρQ Q qTilde ≤ σ ∧
        G = monicGcd pTilde.1 qTilde.1 ∧
        ∀ (P' : DegreeNPoly ℂ n) (Q' : DegreeNPoly ℂ m),
          complexRootPseudometric ρP P P' ≤ σ → complexRootPseudometric ρQ Q Q' ≤ σ →
          G.natDegree ≤ (monicGcd P'.1 Q'.1).natDegree →
          complexRootPseudometric ρP P P' ≤ complexRootPseudometric ρP P pTilde →
          complexRootPseudometric ρQ Q Q' ≤ complexRootPseudometric ρQ Q qTilde →
          complexRootPseudometric ρP P P' = complexRootPseudometric ρP P pTilde ∧
            complexRootPseudometric ρQ Q Q' = complexRootPseudometric ρQ Q qTilde

theorem isApproxGcdComplex_def {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) (σ : ℝ)
    (G : ℂ[X]) :
    IsApproxGcdComplex ρP ρQ P Q σ G =
      (G ∈ complexPseudoGcdSet ρP ρQ P Q σ ∧
        (∀ g ∈ complexPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree) ∧
        ∃ (pTilde : DegreeNPoly ℂ n) (qTilde : DegreeNPoly ℂ m),
          complexRootPseudometric ρP P pTilde ≤ σ ∧ complexRootPseudometric ρQ Q qTilde ≤ σ ∧
            G = monicGcd pTilde.1 qTilde.1 ∧
            ∀ (P' : DegreeNPoly ℂ n) (Q' : DegreeNPoly ℂ m),
              complexRootPseudometric ρP P P' ≤ σ → complexRootPseudometric ρQ Q Q' ≤ σ →
              G.natDegree ≤ (monicGcd P'.1 Q'.1).natDegree →
              complexRootPseudometric ρP P P' ≤ complexRootPseudometric ρP P pTilde →
              complexRootPseudometric ρQ Q Q' ≤ complexRootPseudometric ρQ Q qTilde →
              complexRootPseudometric ρP P P' = complexRootPseudometric ρP P pTilde ∧
                complexRootPseudometric ρQ Q Q' = complexRootPseudometric ρQ Q qTilde) := rfl

@[simp, grind =]
theorem isApproxGcdComplex_iff {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) (σ : ℝ)
    (G : ℂ[X]) :
    IsApproxGcdComplex ρP ρQ P Q σ G ↔
      G ∈ complexPseudoGcdSet ρP ρQ P Q σ ∧
        (∀ g ∈ complexPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree) ∧
        ∃ (pTilde : DegreeNPoly ℂ n) (qTilde : DegreeNPoly ℂ m),
          complexRootPseudometric ρP P pTilde ≤ σ ∧ complexRootPseudometric ρQ Q qTilde ≤ σ ∧
            G = monicGcd pTilde.1 qTilde.1 ∧
            ∀ (P' : DegreeNPoly ℂ n) (Q' : DegreeNPoly ℂ m),
              complexRootPseudometric ρP P P' ≤ σ → complexRootPseudometric ρQ Q Q' ≤ σ →
              G.natDegree ≤ (monicGcd P'.1 Q'.1).natDegree →
              complexRootPseudometric ρP P P' ≤ complexRootPseudometric ρP P pTilde →
              complexRootPseudometric ρQ Q Q' ≤ complexRootPseudometric ρQ Q qTilde →
              complexRootPseudometric ρP P P' = complexRootPseudometric ρP P pTilde ∧
                complexRootPseudometric ρQ Q Q' = complexRootPseudometric ρQ Q qTilde := Iff.rfl

/-- Approximate greatest common divisor predicate $\mathrm{agcd}_\rho^\sigma(P, Q)$ over `ℝ`: `G`
belongs to `realPseudoGcdSet`, attains maximum `natDegree` over `realPseudoGcdSet`, and admits a
witnessing real pair `(pTilde, qTilde)` that is Pareto-minimal in
`(d_n(P, pTilde), d_m(Q, qTilde))` among maximum-degree real realizations. -/
def IsApproxGcdReal {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) (σ : ℝ)
    (G : ℝ[X]) : Prop :=
  G ∈ realPseudoGcdSet ρP ρQ P Q σ ∧
    (∀ g ∈ realPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree) ∧
    ∃ (pTilde : DegreeNPoly ℝ n) (qTilde : DegreeNPoly ℝ m),
      rootPseudometric ρP P pTilde ≤ σ ∧ rootPseudometric ρQ Q qTilde ≤ σ ∧
        G = monicGcd pTilde.1 qTilde.1 ∧
        ∀ (P' : DegreeNPoly ℝ n) (Q' : DegreeNPoly ℝ m),
          rootPseudometric ρP P P' ≤ σ → rootPseudometric ρQ Q Q' ≤ σ →
          G.natDegree ≤ (monicGcd P'.1 Q'.1).natDegree →
          rootPseudometric ρP P P' ≤ rootPseudometric ρP P pTilde →
          rootPseudometric ρQ Q Q' ≤ rootPseudometric ρQ Q qTilde →
          rootPseudometric ρP P P' = rootPseudometric ρP P pTilde ∧
            rootPseudometric ρQ Q Q' = rootPseudometric ρQ Q qTilde

theorem isApproxGcdReal_def {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) (σ : ℝ)
    (G : ℝ[X]) :
    IsApproxGcdReal ρP ρQ P Q σ G =
      (G ∈ realPseudoGcdSet ρP ρQ P Q σ ∧
        (∀ g ∈ realPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree) ∧
        ∃ (pTilde : DegreeNPoly ℝ n) (qTilde : DegreeNPoly ℝ m),
          rootPseudometric ρP P pTilde ≤ σ ∧ rootPseudometric ρQ Q qTilde ≤ σ ∧
            G = monicGcd pTilde.1 qTilde.1 ∧
            ∀ (P' : DegreeNPoly ℝ n) (Q' : DegreeNPoly ℝ m),
              rootPseudometric ρP P P' ≤ σ → rootPseudometric ρQ Q Q' ≤ σ →
              G.natDegree ≤ (monicGcd P'.1 Q'.1).natDegree →
              rootPseudometric ρP P P' ≤ rootPseudometric ρP P pTilde →
              rootPseudometric ρQ Q Q' ≤ rootPseudometric ρQ Q qTilde →
              rootPseudometric ρP P P' = rootPseudometric ρP P pTilde ∧
                rootPseudometric ρQ Q Q' = rootPseudometric ρQ Q qTilde) := rfl

@[simp, grind =]
theorem isApproxGcdReal_iff {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) (σ : ℝ)
    (G : ℝ[X]) :
    IsApproxGcdReal ρP ρQ P Q σ G ↔
      G ∈ realPseudoGcdSet ρP ρQ P Q σ ∧
        (∀ g ∈ realPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree) ∧
        ∃ (pTilde : DegreeNPoly ℝ n) (qTilde : DegreeNPoly ℝ m),
          rootPseudometric ρP P pTilde ≤ σ ∧ rootPseudometric ρQ Q qTilde ≤ σ ∧
            G = monicGcd pTilde.1 qTilde.1 ∧
            ∀ (P' : DegreeNPoly ℝ n) (Q' : DegreeNPoly ℝ m),
              rootPseudometric ρP P P' ≤ σ → rootPseudometric ρQ Q Q' ≤ σ →
              G.natDegree ≤ (monicGcd P'.1 Q'.1).natDegree →
              rootPseudometric ρP P P' ≤ rootPseudometric ρP P pTilde →
              rootPseudometric ρQ Q Q' ≤ rootPseudometric ρQ Q qTilde →
              rootPseudometric ρP P P' = rootPseudometric ρP P pTilde ∧
                rootPseudometric ρQ Q Q' = rootPseudometric ρQ Q qTilde := Iff.rfl

/-- For `0 ≤ σ`, `complexPseudoGcdSet` is nonempty, witnessed by `(P, Q)`. -/
theorem complexPseudoGcdSet_nonempty {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) {σ : ℝ}
    (hσ : 0 ≤ σ) : (complexPseudoGcdSet ρP ρQ P Q σ).Nonempty :=
  ⟨monicGcd P.1 Q.1, P, Q, by simpa using hσ, by simpa using hσ, rfl⟩

/-- For `0 ≤ σ`, `realPseudoGcdSet` is nonempty, witnessed by `(P, Q)`. -/
theorem realPseudoGcdSet_nonempty {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) {σ : ℝ}
    (hσ : 0 ≤ σ) : (realPseudoGcdSet ρP ρQ P Q σ).Nonempty :=
  ⟨monicGcd P.1 Q.1, P, Q, by simpa using hσ, by simpa using hσ, rfl⟩

/-- Every element of `complexPseudoGcdSet` is monic. -/
theorem monic_of_mem_complexPseudoGcdSet {n m : ℕ} {ρP : MetricSpace (Fin n → ℂ)}
    {ρQ : MetricSpace (Fin m → ℂ)} {P : DegreeNPoly ℂ n} {Q : DegreeNPoly ℂ m} {σ : ℝ}
    {g : ℂ[X]} (hg : g ∈ complexPseudoGcdSet ρP ρQ P Q σ) : g.Monic := by
  obtain ⟨pTilde, _, _, _, rfl⟩ := hg
  exact monic_monicGcd_of_ne_zero_left pTilde.coe_ne_zero

/-- Every element of `realPseudoGcdSet` is monic. -/
theorem monic_of_mem_realPseudoGcdSet {n m : ℕ} {ρP : MetricSpace (Fin n → ℂ)}
    {ρQ : MetricSpace (Fin m → ℂ)} {P : DegreeNPoly ℝ n} {Q : DegreeNPoly ℝ m} {σ : ℝ}
    {g : ℝ[X]} (hg : g ∈ realPseudoGcdSet ρP ρQ P Q σ) : g.Monic := by
  obtain ⟨pTilde, _, _, _, rfl⟩ := hg
  exact monic_monicGcd_of_ne_zero_left pTilde.coe_ne_zero

/-- Every element of `complexPseudoGcdSet ρP ρQ P Q σ` has `natDegree ≤ min n m`. -/
theorem natDegree_le_min_of_mem_complexPseudoGcdSet {n m : ℕ} {ρP : MetricSpace (Fin n → ℂ)}
    {ρQ : MetricSpace (Fin m → ℂ)} {P : DegreeNPoly ℂ n} {Q : DegreeNPoly ℂ m} {σ : ℝ}
    {g : ℂ[X]} (hg : g ∈ complexPseudoGcdSet ρP ρQ P Q σ) : g.natDegree ≤ min n m := by
  obtain ⟨pTilde, qTilde, _, _, rfl⟩ := hg
  exact le_min
    ((natDegree_le_of_dvd (monicGcd_dvd_left pTilde.1 qTilde.1)
      pTilde.coe_ne_zero).trans_eq pTilde.natDegree_coe)
    ((natDegree_le_of_dvd (monicGcd_dvd_right pTilde.1 qTilde.1)
      qTilde.coe_ne_zero).trans_eq qTilde.natDegree_coe)

/-- Every element of `realPseudoGcdSet ρP ρQ P Q σ` has `natDegree ≤ min n m`. -/
theorem natDegree_le_min_of_mem_realPseudoGcdSet {n m : ℕ} {ρP : MetricSpace (Fin n → ℂ)}
    {ρQ : MetricSpace (Fin m → ℂ)} {P : DegreeNPoly ℝ n} {Q : DegreeNPoly ℝ m} {σ : ℝ}
    {g : ℝ[X]} (hg : g ∈ realPseudoGcdSet ρP ρQ P Q σ) : g.natDegree ≤ min n m := by
  simpa using natDegree_le_min_of_mem_complexPseudoGcdSet
    (map_mem_complexPseudoGcdSet_of_mem_realPseudoGcdSet ρP ρQ hg)

/-- For `0 ≤ σ`, `complexPseudoGcdSet` admits an element attaining the maximum `natDegree`. -/
theorem exists_max_natDegree_complexPseudoGcdSet {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℂ n) (Q : DegreeNPoly ℂ m) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    ∃ G ∈ complexPseudoGcdSet ρP ρQ P Q σ,
      ∀ g ∈ complexPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree := by
  let S : Set ℕ := Polynomial.natDegree '' complexPseudoGcdSet ρP ρQ P Q σ
  have hbdd : BddAbove S := ⟨min n m, by rintro _ ⟨g, hg, rfl⟩; exact
    natDegree_le_min_of_mem_complexPseudoGcdSet hg⟩
  obtain ⟨G, hG, hdeg⟩ :=
    Nat.sSup_mem ((complexPseudoGcdSet_nonempty ρP ρQ P Q hσ).image _) hbdd
  exact ⟨G, hG, fun g hg ↦ hdeg ▸ le_csSup hbdd ⟨g, hg, rfl⟩⟩

/-- For `0 ≤ σ`, `realPseudoGcdSet` admits an element attaining the maximum `natDegree`. -/
theorem exists_max_natDegree_realPseudoGcdSet {n m : ℕ} (ρP : MetricSpace (Fin n → ℂ))
    (ρQ : MetricSpace (Fin m → ℂ)) (P : DegreeNPoly ℝ n) (Q : DegreeNPoly ℝ m) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    ∃ G ∈ realPseudoGcdSet ρP ρQ P Q σ,
      ∀ g ∈ realPseudoGcdSet ρP ρQ P Q σ, g.natDegree ≤ G.natDegree := by
  let S : Set ℕ := Polynomial.natDegree '' realPseudoGcdSet ρP ρQ P Q σ
  have hbdd : BddAbove S := ⟨min n m, by rintro _ ⟨g, hg, rfl⟩; exact
    natDegree_le_min_of_mem_realPseudoGcdSet hg⟩
  obtain ⟨G, hG, hdeg⟩ :=
    Nat.sSup_mem ((realPseudoGcdSet_nonempty ρP ρQ P Q hσ).image _) hbdd
  exact ⟨G, hG, fun g hg ↦ hdeg ▸ le_csSup hbdd ⟨g, hg, rfl⟩⟩

private lemma monicGcd_ofProdLinear_common {F : Type*} [Field F] (a b c : F) (hbc : b ≠ c) :
    monicGcd (DegreeNPoly.ofProdLinear ![a, b]).1 (DegreeNPoly.ofProdLinear ![a, c]).1 =
      X - C a := by
  have hp : (DegreeNPoly.ofProdLinear ![a, b]).1 = (X - C a) * (X - C b) := by
    simp [DegreeNPoly.coe_ofProdLinear, Fin.prod_univ_two]
  have hq : (DegreeNPoly.ofProdLinear ![a, c]).1 = (X - C a) * (X - C c) := by
    simp [DegreeNPoly.coe_ofProdLinear, Fin.prod_univ_two]
  obtain ⟨u, v, huv⟩ := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hbc).isUnit
  have hcomb : u * (DegreeNPoly.ofProdLinear ![a, b]).1 +
      v * (DegreeNPoly.ofProdLinear ![a, c]).1 = X - C a := by
    rw [hp, hq]; linear_combination (X - C a) * huv
  refine eq_of_monic_of_associated (monic_monicGcd_of_ne_zero_left (DegreeNPoly.coe_ne_zero _))
    (monic_X_sub_C a) (associated_of_dvd_dvd ?_ (dvd_monicGcd ⟨X - C b, hp⟩ ⟨X - C c, hq⟩))
  rw [← hcomb]
  exact dvd_add (dvd_mul_of_dvd_right (monicGcd_dvd_left _ _) u)
    (dvd_mul_of_dvd_right (monicGcd_dvd_right _ _) v)

private lemma complexRootPseudometric_ofProdLinear_fin2_L1 (a b c d : ℝ) :
    complexRootPseudometric (piLpComplexMetric 2 1)
      (DegreeNPoly.ofProdLinear ![(a : ℂ), (b : ℂ)])
      (DegreeNPoly.ofProdLinear ![(c : ℂ), (d : ℂ)]) =
      (1 / 2 : ℝ) * min (|a - c| + |b - d|) (|b - c| + |a - d|) := by
  rw [complexRootPseudometric_eq_tupleRootDist_of_isComplexRootTuple
    (isPermInvariantMetric_piLpComplexMetric 2 1)
    (isComplexRootTuple_prod_X_sub_C ![(a : ℂ), (b : ℂ)])
    (isComplexRootTuple_prod_X_sub_C ![(c : ℂ), (d : ℂ)]), tupleRootDist_fin2_eq]
  simp only [metricDist_piLpComplexMetric_one, Fin.sum_univ_two, permAct_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_sub_ofReal]

private lemma ofProdLinear_toComplex_fin2 (a b : ℝ) :
    (DegreeNPoly.ofProdLinear ![a, b]).toComplex =
      DegreeNPoly.ofProdLinear ![(a : ℂ), (b : ℂ)] :=
  DegreeNPoly.ext (by simp [DegreeNPoly.coe_toComplex, DegreeNPoly.coe_ofProdLinear,
    Fin.prod_univ_two])

private lemma complexRootPseudometric_witness_deg_le_one {P' Q' : DegreeNPoly ℂ 2}
    (hP' : complexRootPseudometric (piLpComplexMetric 2 1)
      (DegreeNPoly.ofProdLinear ![((0 : ℝ) : ℂ), ((10 : ℝ) : ℂ)]) P' ≤ 1 / 2)
    (hQ' : complexRootPseudometric (piLpComplexMetric 2 1)
      (DegreeNPoly.ofProdLinear ![((1 : ℝ) : ℂ), ((20 : ℝ) : ℂ)]) Q' ≤ 1 / 2) :
    (monicGcd P'.1 Q'.1).natDegree ≤ 1 := by
  by_contra hlt; push Not at hlt
  have hdeg : (monicGcd P'.1 Q'.1).natDegree = 2 := le_antisymm
    ((natDegree_le_of_dvd (monicGcd_dvd_left P'.1 Q'.1) P'.coe_ne_zero).trans_eq P'.natDegree_coe)
    hlt
  have hroots : ∀ f : DegreeNPoly ℂ 2, monicGcd P'.1 Q'.1 ∣ f.1 →
      f.1.roots = (monicGcd P'.1 Q'.1).roots := fun f ⟨r, hr⟩ ↦ by
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ f.coe_ne_zero)
    have hg0 : monicGcd P'.1 Q'.1 ≠ 0 := (monic_monicGcd_of_ne_zero_left P'.coe_ne_zero).ne_zero
    have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero <| by
      have := congrArg Polynomial.natDegree hr
      rw [f.natDegree_coe, natDegree_mul hg0 hr0, hdeg] at this; omega
    have hc0 : r.coeff 0 ≠ 0 := fun hc ↦ hr0 (by rw [hrC, hc, map_zero])
    rw [hr, hrC, mul_comm, roots_C_mul _ hc0]
  have hPQ'_roots : P'.1.roots = Q'.1.roots :=
    (hroots P' (monicGcd_dvd_left _ _)).trans (hroots Q' (monicGcd_dvd_right _ _)).symm
  have hinv := isPermInvariantMetric_piLpComplexMetric 2 1
  have hdist0 : complexRootPseudometric (piLpComplexMetric 2 1) P' Q' = 0 := by
    have hQ't : IsComplexRootTuple Q'.1 (complexRootTuple P') := by
      rw [isComplexRootTuple_iff, ← hPQ'_roots]; exact complexRootTuple_spec P'
    rw [complexRootPseudometric_eq_tupleRootDist_of_isComplexRootTuple hinv
      (complexRootTuple_spec P') hQ't, tupleRootDist_self]
  let P₀ := DegreeNPoly.ofProdLinear ![((0 : ℝ) : ℂ), ((10 : ℝ) : ℂ)]
  let Q₀ := DegreeNPoly.ofProdLinear ![((1 : ℝ) : ℂ), ((20 : ℝ) : ℂ)]
  have hPQ : complexRootPseudometric (piLpComplexMetric 2 1) P₀ Q₀ = 11 / 2 := by
    rw [complexRootPseudometric_ofProdLinear_fin2_L1]; norm_num [min_def]
  have htri₁ := complexRootPseudometric_triangle hinv P₀ P' Q₀
  have htri₂ := complexRootPseudometric_triangle hinv P' Q' Q₀
  rw [complexRootPseudometric_comm hinv Q'] at htri₂; linarith

private lemma complexRootPseudometric_witness_sum_ge {P' Q' : DegreeNPoly ℂ 2}
    (hdeg : 1 ≤ (monicGcd P'.1 Q'.1).natDegree) :
    (1 / 2 : ℝ) ≤
      complexRootPseudometric (piLpComplexMetric 2 1)
        (DegreeNPoly.ofProdLinear ![((0 : ℝ) : ℂ), ((10 : ℝ) : ℂ)]) P' +
      complexRootPseudometric (piLpComplexMetric 2 1)
        (DegreeNPoly.ofProdLinear ![((1 : ℝ) : ℂ), ((20 : ℝ) : ℂ)]) Q' := by
  have hg_deg : (monicGcd P'.1 Q'.1).degree ≠ 0 := by
    rw [degree_eq_natDegree (monic_monicGcd_of_ne_zero_left P'.coe_ne_zero).ne_zero]
    exact_mod_cast Nat.ne_of_gt hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (monicGcd P'.1 Q'.1) hg_deg
  have hz_mem : ∀ f : DegreeNPoly ℂ 2, monicGcd P'.1 Q'.1 ∣ f.1 →
      ∃ i : Fin 2, complexRootTuple f i = z := fun f ⟨r, hr⟩ ↦ by
    have hzf : f.1.IsRoot z := by rw [IsRoot, hr, eval_mul, hz.eq_zero, zero_mul]
    have hmem : z ∈ (List.ofFn (complexRootTuple f) : Multiset ℂ) := by
      rw [complexRootTuple_spec f]; exact (mem_roots f.coe_ne_zero).mpr hzf
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  obtain ⟨i, hi⟩ := hz_mem P' (monicGcd_dvd_left P'.1 Q'.1)
  obtain ⟨j, hj⟩ := hz_mem Q' (monicGcd_dvd_right P'.1 Q'.1)
  have hbound : ∀ (u : Fin 2 → ℂ) (f : DegreeNPoly ℂ 2) (idx : Fin 2),
      ∃ k : Fin 2, ‖u k - complexRootTuple f idx‖ ≤
        2 * complexRootPseudometric (piLpComplexMetric 2 1) (DegreeNPoly.ofProdLinear u) f :=
    fun u f idx ↦ by
      rw [complexRootPseudometric_eq_tupleRootDist_of_isComplexRootTuple
        (isPermInvariantMetric_piLpComplexMetric 2 1)
        (isComplexRootTuple_prod_X_sub_C u) (complexRootTuple_spec f)]
      obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq (piLpComplexMetric 2 1) u (complexRootTuple f)
      refine ⟨τ idx, ?_⟩
      rw [hτ, metricDist_piLpComplexMetric_one]
      have hle : ‖permAct τ u idx - complexRootTuple f idx‖ ≤
          ∑ l : Fin 2, ‖permAct τ u l - complexRootTuple f l‖ :=
        Finset.single_le_sum (f := fun l : Fin 2 ↦ ‖permAct τ u l - complexRootTuple f l‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ idx)
      simpa only [permAct_apply] using (by linarith :
        ‖permAct τ u idx - complexRootTuple f idx‖ ≤
          2 * ((1 / (2 : ℕ) : ℝ) * ∑ l : Fin 2, ‖permAct τ u l - complexRootTuple f l‖))
  let uP : Fin 2 → ℂ := ![((0 : ℝ) : ℂ), ((10 : ℝ) : ℂ)]
  let uQ : Fin 2 → ℂ := ![((1 : ℝ) : ℂ), ((20 : ℝ) : ℂ)]
  obtain ⟨k₁, hk₁⟩ := hbound uP P' i
  obtain ⟨k₂, hk₂⟩ := hbound uQ Q' j
  rw [hi] at hk₁; rw [hj] at hk₂
  have hsep : (1 : ℝ) ≤ ‖uP k₁ - uQ k₂‖ := by
    fin_cases k₁ <;> fin_cases k₂ <;> (dsimp [uP, uQ]; norm_num)
  have htri : ‖uP k₁ - uQ k₂‖ ≤ ‖uP k₁ - z‖ + ‖uQ k₂ - z‖ := by
    simpa only [norm_sub_rev z] using norm_sub_le_norm_sub_add_norm_sub (uP k₁) z (uQ k₂)
  linarith

/-- Non-degenerate witness of `IsApproxGcdComplex`: for `P = X(X - 10)`, `Q = (X - 1)(X - 20)`,
and tolerance `σ = 1 / 2` under `piLpComplexMetric 2 1`, the monic linear polynomial
`G = X - C (1 / 2)` satisfies `IsApproxGcdComplex`, with `G.natDegree = 1` and strictly positive
minimal perturbation distances. -/
theorem exists_isApproxGcdComplex_witness :
    ∃ (P Q : DegreeNPoly ℂ 2) (G : ℂ[X]),
      P.1.Monic ∧ Squarefree P.1 ∧ Q.1.Monic ∧ Squarefree Q.1 ∧
      G.Monic ∧ G.natDegree = 1 ∧
      IsApproxGcdComplex (piLpComplexMetric 2 1) (piLpComplexMetric 2 1) P Q (1 / 2) G := by
  let P := DegreeNPoly.ofProdLinear ![((0 : ℝ) : ℂ), ((10 : ℝ) : ℂ)]
  let Q := DegreeNPoly.ofProdLinear ![((1 : ℝ) : ℂ), ((20 : ℝ) : ℂ)]
  let pTilde := DegreeNPoly.ofProdLinear ![((1 / 2 : ℝ) : ℂ), ((10 : ℝ) : ℂ)]
  let qTilde := DegreeNPoly.ofProdLinear ![((1 / 2 : ℝ) : ℂ), ((20 : ℝ) : ℂ)]
  let G : ℂ[X] := X - C ((1 / 2 : ℝ) : ℂ)
  have hPms := monic_and_squarefree_ofProdLinear_fin2 (by norm_num : ((0 : ℝ) : ℂ) ≠ ((10 : ℝ) : ℂ))
  have hQms := monic_and_squarefree_ofProdLinear_fin2 (by norm_num : ((1 : ℝ) : ℂ) ≠ ((20 : ℝ) : ℂ))
  have hgcd : monicGcd pTilde.1 qTilde.1 = G := monicGcd_ofProdLinear_common _ _ _ (by norm_num)
  have hdP : complexRootPseudometric (piLpComplexMetric 2 1) P pTilde = 1 / 4 := by
    rw [complexRootPseudometric_ofProdLinear_fin2_L1]; norm_num [min_def]
  have hdQ : complexRootPseudometric (piLpComplexMetric 2 1) Q qTilde = 1 / 4 := by
    rw [complexRootPseudometric_ofProdLinear_fin2_L1]; norm_num [min_def]
  have hGdeg : G.natDegree = 1 := natDegree_X_sub_C _
  refine ⟨P, Q, G, hPms.1, hPms.2, hQms.1, hQms.2, monic_X_sub_C _, hGdeg,
    ⟨pTilde, qTilde, by linarith, by linarith, hgcd.symm⟩, ?_,
    pTilde, qTilde, by linarith, by linarith, hgcd.symm, fun P' Q' _ _ hdeg hleP hleQ ↦ ?_⟩
  · rintro g ⟨P', Q', hP', hQ', rfl⟩
    exact hGdeg ▸ complexRootPseudometric_witness_deg_le_one hP' hQ'
  · have hsum := complexRootPseudometric_witness_sum_ge (hGdeg ▸ hdeg)
    exact ⟨by linarith, by linarith⟩

/-- Non-degenerate witness of `IsApproxGcdReal`: for `P = X(X - 10)`, `Q = (X - 1)(X - 20)`,
and tolerance `σ = 1 / 2` under `piLpComplexMetric 2 1`, the monic linear real polynomial
`G = X - C (1 / 2)` satisfies `IsApproxGcdReal`, with `G.natDegree = 1` and strictly positive
minimal perturbation distances. -/
theorem exists_isApproxGcdReal_witness :
    ∃ (P Q : DegreeNPoly ℝ 2) (G : ℝ[X]),
      P.1.Monic ∧ Squarefree P.1 ∧ Q.1.Monic ∧ Squarefree Q.1 ∧
      G.Monic ∧ G.natDegree = 1 ∧
      IsApproxGcdReal (piLpComplexMetric 2 1) (piLpComplexMetric 2 1) P Q (1 / 2) G := by
  let P := DegreeNPoly.ofProdLinear ![(0 : ℝ), 10]
  let Q := DegreeNPoly.ofProdLinear ![(1 : ℝ), 20]
  let pTilde := DegreeNPoly.ofProdLinear ![(1 / 2 : ℝ), 10]
  let qTilde := DegreeNPoly.ofProdLinear ![(1 / 2 : ℝ), 20]
  let G : ℝ[X] := X - C (1 / 2 : ℝ)
  have hPms := monic_and_squarefree_ofProdLinear_fin2 (by norm_num : (0 : ℝ) ≠ 10)
  have hQms := monic_and_squarefree_ofProdLinear_fin2 (by norm_num : (1 : ℝ) ≠ 20)
  have hgcd : monicGcd pTilde.1 qTilde.1 = G := monicGcd_ofProdLinear_common _ _ _ (by norm_num)
  have hdP : rootPseudometric (piLpComplexMetric 2 1) P pTilde = 1 / 4 := by
    rw [rootPseudometric_def, ofProdLinear_toComplex_fin2, ofProdLinear_toComplex_fin2,
      complexRootPseudometric_ofProdLinear_fin2_L1]; norm_num [min_def]
  have hdQ : rootPseudometric (piLpComplexMetric 2 1) Q qTilde = 1 / 4 := by
    rw [rootPseudometric_def, ofProdLinear_toComplex_fin2, ofProdLinear_toComplex_fin2,
      complexRootPseudometric_ofProdLinear_fin2_L1]; norm_num [min_def]
  have hGdeg : G.natDegree = 1 := natDegree_X_sub_C _
  have hnd : ∀ (P' Q' : DegreeNPoly ℝ 2),
      (monicGcd P'.1 Q'.1).natDegree = (monicGcd P'.toComplex.1 Q'.toComplex.1).natDegree :=
    fun P' Q' ↦ by
      rw [DegreeNPoly.coe_toComplex, DegreeNPoly.coe_toComplex,
        ← map_monicGcd (algebraMap ℝ ℂ) P'.coe_ne_zero,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  refine ⟨P, Q, G, hPms.1, hPms.2, hQms.1, hQms.2, monic_X_sub_C _, hGdeg,
    ⟨pTilde, qTilde, by linarith, by linarith, hgcd.symm⟩, ?_,
    pTilde, qTilde, by linarith, by linarith, hgcd.symm, fun P' Q' _ _ hdeg hleP hleQ ↦ ?_⟩
  · rintro g ⟨P', Q', hP', hQ', rfl⟩
    rw [rootPseudometric_def, ofProdLinear_toComplex_fin2] at hP' hQ'
    rw [hGdeg, hnd P' Q']
    exact complexRootPseudometric_witness_deg_le_one hP' hQ'
  · have hsum := complexRootPseudometric_witness_sum_ge (by rwa [← hnd P' Q', ← hGdeg])
    rw [← ofProdLinear_toComplex_fin2, ← ofProdLinear_toComplex_fin2] at hsum
    exact ⟨by linarith [rootPseudometric_def (piLpComplexMetric 2 1) P P',
      rootPseudometric_def (piLpComplexMetric 2 1) Q Q'],
      by linarith [rootPseudometric_def (piLpComplexMetric 2 1) P P',
        rootPseudometric_def (piLpComplexMetric 2 1) Q Q']⟩

end Papers.arxiv_2103_13949
