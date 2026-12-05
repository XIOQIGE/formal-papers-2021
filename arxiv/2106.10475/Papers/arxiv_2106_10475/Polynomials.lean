module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2106_10475.Bowl
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Data.Finsupp.Weight
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Caloric Polynomials and the Algebraic Paraboloid Heat Equation

This module formalizes the caloric height of multi-indices in $\mathbb{R}^{N+1}$, the
finite-dimensional vector spaces $\mathcal{P}_m$ of polynomials of caloric degree at most $m$,
the algebraic heat operator $H = \Delta_x - \partial_t$ on multivariate polynomials, and the two
key polynomial results of Section 1 of `arXiv:2106.10475v1`: unique solvability of
$H(w q) = -H p$ (Theorem 1.1) and unique solvability of the global caloric polynomial Dirichlet
problem on the paraboloid boundary $\partial P$ (Corollary 1.2).

## Main declarations

* `Papers.arxiv_2106_10475.polyEvalSpaceTime`: evaluation of a multivariate polynomial in
  `MvPolynomial (Fin N ⊕ Unit) ℝ` at a space-time point $z = (x, t) \in \mathbb{R}^N \times
  \mathbb{R}$, together with smoothness (`contDiff_polyEvalSpaceTime`) and uniqueness from
  vanishing on $P$ (`eq_zero_of_eqOn_zero_caloricParaboloidRegion`).
* `Papers.arxiv_2106_10475.caloricHeight`,
  `Papers.arxiv_2106_10475.caloricPolySubmodule`,
  `Papers.arxiv_2106_10475.caloricDeg`: multi-index caloric height
  $|\alpha|_c = \alpha_1 + \dots + \alpha_N + 2\alpha_{N+1}$, the finite-dimensional space
  $\mathcal{P}_m$ of polynomials of caloric degree $\le m$, and the caloric degree.
* `Papers.arxiv_2106_10475.paraboloidMvPoly`, `Papers.arxiv_2106_10475.polyHeatOp`:
  the paraboloid polynomial $w(x, t) = t - |x|^2$ and the algebraic heat operator $H$ on
  multivariate polynomials, with `polyEvalSpaceTime_polyHeatOp` and degree bound
  `polyHeatOp_mem_caloricPolySubmodule`.
* `Papers.arxiv_2106_10475.existsUnique_poly_heatOp_paraboloidPoly_mul`: Theorem 1.1
  (`main`), existence and uniqueness of a polynomial $q$ satisfying $H(w q) = -H p$.
* `Papers.arxiv_2106_10475.existsUnique_poly_caloric_eqOn_paraboloidBoundary`,
  `Papers.arxiv_2106_10475.caloricPolyHarmonicExtension`: Corollary 1.2 (`corollario`),
  existence and uniqueness of a caloric polynomial $u_p$ agreeing with $p$ on $\partial P$.

## Source correspondence

* Section 1 (`dirichlet.tex`, lines 111–116): multi-index caloric height $|\alpha|_c$,
  polynomial spaces $\mathcal{P}_m$, and caloric degree $\le m$ / $= m$.
* Section 1 (`dirichlet.tex`, Theorem `\ref{main}` / `\eqref{maineq}`, lines 120–131):
  unique polynomial solution $q$ of $H(w q) = -H p$ via injectivity of $q \mapsto H(w q)$ on
  $\mathcal{P}_m$ and the caloric uniqueness principle on $P$.
* Section 1 (`dirichlet.tex`, Corollary `\ref{corollario}` / `\eqref{unotre}`, lines 136–146):
  unique caloric polynomial $u_p = w q + p$ with $u_p = p$ on $\partial P$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian Metric MvPolynomial Set Topology
open scoped ContDiff

/-! ### 1. Polynomial Evaluation on Euclidean Space-Time -/

/-- Evaluation of a polynomial `p : MvPolynomial (Fin N ⊕ Unit) ℝ` at a space-time point
$z = (x, t) \in \mathbb{R}^N \times \mathbb{R}$, sending `Sum.inl i` to $x_i$ and `Sum.inr ()`
to $t$. -/
def polyEvalSpaceTime {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) : ℝ :=
  MvPolynomial.eval (Sum.elim (fun i ↦ z.1 i) (fun _ ↦ z.2)) p

/-- Function-level unfolding of `polyEvalSpaceTime`. -/
theorem polyEvalSpaceTime_def {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    polyEvalSpaceTime p =
      fun z ↦ MvPolynomial.eval (Sum.elim (fun i ↦ z.1 i) (fun _ ↦ z.2)) p := by
  ext z; rw [polyEvalSpaceTime]

@[simp, grind =]
theorem polyEvalSpaceTime_apply {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) :
    polyEvalSpaceTime p z =
      MvPolynomial.eval (Sum.elim (fun i ↦ z.1 i) (fun _ ↦ z.2)) p := by
  rw [polyEvalSpaceTime]

theorem polyEvalSpaceTime_zero {N : ℕ} (z : SpaceTime N) :
    polyEvalSpaceTime (0 : MvPolynomial (Fin N ⊕ Unit) ℝ) z = 0 := by
  simp

theorem polyEvalSpaceTime_one {N : ℕ} (z : SpaceTime N) :
    polyEvalSpaceTime (1 : MvPolynomial (Fin N ⊕ Unit) ℝ) z = 1 := by
  simp

theorem polyEvalSpaceTime_C {N : ℕ} (c : ℝ) (z : SpaceTime N) :
    polyEvalSpaceTime (MvPolynomial.C c) z = c := by
  simp

theorem polyEvalSpaceTime_X_inl {N : ℕ} (i : Fin N) (z : SpaceTime N) :
    polyEvalSpaceTime (MvPolynomial.X (Sum.inl i)) z = z.1 i := by
  simp

theorem polyEvalSpaceTime_X_inr {N : ℕ} (z : SpaceTime N) :
    polyEvalSpaceTime (MvPolynomial.X (Sum.inr ())) z = z.2 := by
  simp

theorem polyEvalSpaceTime_add {N : ℕ} (p q : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) :
    polyEvalSpaceTime (p + q) z = polyEvalSpaceTime p z + polyEvalSpaceTime q z := by
  simp

theorem polyEvalSpaceTime_sub {N : ℕ} (p q : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) :
    polyEvalSpaceTime (p - q) z = polyEvalSpaceTime p z - polyEvalSpaceTime q z := by
  simp

theorem polyEvalSpaceTime_neg {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) :
    polyEvalSpaceTime (-p) z = -polyEvalSpaceTime p z := by
  simp

theorem polyEvalSpaceTime_mul {N : ℕ} (p q : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) :
    polyEvalSpaceTime (p * q) z = polyEvalSpaceTime p z * polyEvalSpaceTime q z := by
  simp

theorem polyEvalSpaceTime_smul {N : ℕ} (c : ℝ) (p : MvPolynomial (Fin N ⊕ Unit) ℝ)
    (z : SpaceTime N) :
    polyEvalSpaceTime (c • p) z = c * polyEvalSpaceTime p z := by
  simp

theorem polyEvalSpaceTime_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) :
    polyEvalSpaceTime (∑ i ∈ s, f i) z = ∑ i ∈ s, polyEvalSpaceTime (f i) z := by
  simp

/-- Every polynomial function `polyEvalSpaceTime p` on $\mathbb{R}^N \times \mathbb{R}$ is smooth
of class $C^\infty$. -/
theorem contDiff_polyEvalSpaceTime {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (polyEvalSpaceTime p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : polyEvalSpaceTime (MvPolynomial.C a) = fun _ : SpaceTime N ↦ a := by
      ext z; simp
    rw [hfun]
    exact contDiff_const
  | add p q hp hq =>
    have hfun : polyEvalSpaceTime (p + q) =
        fun z ↦ polyEvalSpaceTime p z + polyEvalSpaceTime q z := by
      ext z; simp
    rw [hfun]
    exact hp.add hq
  | mul_X p s hp =>
    have hfun : polyEvalSpaceTime (p * MvPolynomial.X s) =
        fun z ↦ polyEvalSpaceTime p z * polyEvalSpaceTime (MvPolynomial.X s) z := by
      ext z; simp
    rw [hfun]
    refine hp.mul ?_
    rcases s with i | ⟨⟩
    · have hcoord : polyEvalSpaceTime (MvPolynomial.X (Sum.inl i)) =
          fun z : SpaceTime N ↦ EuclideanSpace.proj (𝕜 := ℝ) i z.1 := by
        ext z; simp
      rw [hcoord]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
    · have hcoord : polyEvalSpaceTime (MvPolynomial.X (Sum.inr ())) =
          fun z : SpaceTime N ↦ z.2 := by
        ext z; simp
      rw [hcoord]
      exact contDiff_snd

/-- Every polynomial function `polyEvalSpaceTime p` is continuous on $\mathbb{R}^N \times
\mathbb{R}$. -/
theorem continuous_polyEvalSpaceTime {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    Continuous (polyEvalSpaceTime p) :=
  (contDiff_polyEvalSpaceTime p).continuous

private def spaceTimeCoordHomeomorph (N : ℕ) : SpaceTime N ≃ₜ (Fin N ⊕ Unit → ℝ) where
  toFun z := Sum.elim (fun i ↦ z.1 i) (fun _ ↦ z.2)
  invFun v := ((WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ v (Sum.inl i)), v (Sum.inr ()))
  left_inv z := by
    ext i <;> rfl
  right_inv v := by
    ext s
    rcases s with i | ⟨⟩ <;> rfl
  continuous_toFun := by
    refine continuous_pi fun s ↦ ?_
    rcases s with i | ⟨⟩
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ (continuous_apply (Sum.inr ()))
    exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_apply (Sum.inl i))

/-- **Polynomial identity principle on the paraboloid region $P$.** Any polynomial vanishing on
the open paraboloid region $P = \{(x, t) : |x|^2 < t\}$ is identically zero. -/
theorem eq_zero_of_eqOn_zero_caloricParaboloidRegion {N : ℕ}
    {p : MvPolynomial (Fin N ⊕ Unit) ℝ}
    (hp : ∀ z ∈ caloricParaboloidRegion N, polyEvalSpaceTime p z = 0) :
    p = 0 := by
  let e := spaceTimeCoordHomeomorph N
  have hΩ : IsOpen (e '' caloricParaboloidRegion N) :=
    e.isOpenMap _ (isOpen_caloricParaboloidRegion N)
  have hne : (e '' caloricParaboloidRegion N).Nonempty :=
    (nonempty_caloricParaboloidRegion N).image e
  refine MvPolynomial.eq_zero_of_eval_eq_zero_on_nonempty_open hΩ hne ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hp z hz

/-- Evaluation on Euclidean space-time is injective on `MvPolynomial (Fin N ⊕ Unit) ℝ`. -/
theorem polyEvalSpaceTime_injective {N : ℕ} :
    Function.Injective (@polyEvalSpaceTime N) := by
  intro p q hpq
  suffices hsub : p - q = 0 from sub_eq_zero.mp hsub
  refine eq_zero_of_eqOn_zero_caloricParaboloidRegion fun z _ ↦ ?_
  rw [polyEvalSpaceTime_sub, congrFun hpq z, sub_self]

/-! ### 2. Multi-Index Caloric Height and Caloric Polynomial Spaces $\mathcal{P}_m$ -/

/-- The caloric height $|\alpha|_c = \alpha_1 + \dots + \alpha_N + 2\alpha_{N+1}$ of a
multi-index $\alpha \in \mathbb{N}^{N+1}$. -/
def caloricHeight {N : ℕ} (α : (Fin N ⊕ Unit) →₀ ℕ) : ℕ :=
  (∑ i : Fin N, α (Sum.inl i)) + 2 * α (Sum.inr ())

/-- Unfolding of `caloricHeight`. -/
theorem caloricHeight_def {N : ℕ} (α : (Fin N ⊕ Unit) →₀ ℕ) :
    caloricHeight α = (∑ i : Fin N, α (Sum.inl i)) + 2 * α (Sum.inr ()) := by
  rw [caloricHeight]

@[simp, grind =]
theorem caloricHeight_apply {N : ℕ} (α : (Fin N ⊕ Unit) →₀ ℕ) :
    caloricHeight α = (∑ i : Fin N, α (Sum.inl i)) + 2 * α (Sum.inr ()) := by
  rw [caloricHeight]

private def caloricWeight (N : ℕ) : Fin N ⊕ Unit → ℕ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)

private theorem caloricHeight_eq_weight {N : ℕ} (α : (Fin N ⊕ Unit) →₀ ℕ) :
    caloricHeight α = Finsupp.weight (caloricWeight N) α := by
  rw [caloricHeight_def, Finsupp.weight_eq_sum, Fintype.sum_sum_type,
    Finset.univ_unique (α := Unit), Finset.sum_singleton]
  simp only [caloricWeight, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_one]
  ring

theorem caloricHeight_zero {N : ℕ} :
    caloricHeight (0 : (Fin N ⊕ Unit) →₀ ℕ) = 0 := by
  simp

theorem caloricHeight_add {N : ℕ} (α β : (Fin N ⊕ Unit) →₀ ℕ) :
    caloricHeight (α + β) = caloricHeight α + caloricHeight β := by
  simp only [caloricHeight_eq_weight, map_add]

theorem caloricHeight_single_inl {N : ℕ} (i : Fin N) (k : ℕ) :
    caloricHeight (Finsupp.single (Sum.inl i) k) = k := by
  rw [caloricHeight_eq_weight, Finsupp.weight_single]
  simp [caloricWeight]

theorem caloricHeight_single_inr {N : ℕ} (k : ℕ) :
    caloricHeight (Finsupp.single (Sum.inr () : Fin N ⊕ Unit) k) = 2 * k := by
  rw [caloricHeight_eq_weight, Finsupp.weight_single]
  simp [caloricWeight, mul_comm]

theorem caloricHeight_sub_single_inl {N : ℕ} {α : (Fin N ⊕ Unit) →₀ ℕ} {i : Fin N}
    (hi : 1 ≤ α (Sum.inl i)) :
    caloricHeight (α - Finsupp.single (Sum.inl i) 1) + 1 = caloricHeight α := by
  have h := Finsupp.weight_sub_single_add (w := caloricWeight N) (f := α) (i := Sum.inl i)
    (Nat.one_le_iff_ne_zero.mp hi)
  rw [caloricHeight_eq_weight, caloricHeight_eq_weight]
  simpa only [caloricWeight, Sum.elim_inl] using h

theorem caloricHeight_sub_single_inr {N : ℕ} {α : (Fin N ⊕ Unit) →₀ ℕ}
    (ht : 1 ≤ α (Sum.inr ())) :
    caloricHeight (α - Finsupp.single (Sum.inr ()) 1) + 2 = caloricHeight α := by
  have h := Finsupp.weight_sub_single_add (w := caloricWeight N) (f := α) (i := Sum.inr ())
    (Nat.one_le_iff_ne_zero.mp ht)
  rw [caloricHeight_eq_weight, caloricHeight_eq_weight]
  simpa only [caloricWeight, Sum.elim_inr] using h

/-- There are only finitely many multi-indices $\alpha \in \mathbb{N}^{N+1}$ of caloric height
at most $m$. -/
theorem finite_caloricHeight_le (N m : ℕ) :
    {α : (Fin N ⊕ Unit) →₀ ℕ | caloricHeight α ≤ m}.Finite := by
  have hw : ∀ s : Fin N ⊕ Unit, caloricWeight N s ≠ 0 := by
    rintro (_ | _) <;> simp [caloricWeight]
  simpa only [caloricHeight_eq_weight] using Finsupp.finite_of_nat_weight_le (caloricWeight N) hw m

/-- The $\mathbb{R}$-linear subspace $\mathcal{P}_m$ of polynomials in $\mathbb{R}^{N+1}$ of
caloric degree at most $m$. -/
def caloricPolySubmodule (N m : ℕ) : Submodule ℝ (MvPolynomial (Fin N ⊕ Unit) ℝ) :=
  MvPolynomial.restrictSupport ℝ {α : (Fin N ⊕ Unit) →₀ ℕ | caloricHeight α ≤ m}

/-- Unfolding of `caloricPolySubmodule`. -/
theorem caloricPolySubmodule_def (N m : ℕ) :
    caloricPolySubmodule N m =
      MvPolynomial.restrictSupport ℝ {α : (Fin N ⊕ Unit) →₀ ℕ | caloricHeight α ≤ m} := by
  rw [caloricPolySubmodule]

@[simp, grind =]
theorem mem_caloricPolySubmodule_iff {N m : ℕ} {p : MvPolynomial (Fin N ⊕ Unit) ℝ} :
    p ∈ caloricPolySubmodule N m ↔ ∀ α ∈ p.support, caloricHeight α ≤ m := by
  rw [caloricPolySubmodule_def, MvPolynomial.mem_restrictSupport_iff]
  rfl

/-- Monotonicity of $\mathcal{P}_m$ in the caloric degree bound $m$. -/
theorem caloricPolySubmodule_mono (N : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    caloricPolySubmodule N m ≤ caloricPolySubmodule N n :=
  MvPolynomial.restrictSupport_mono (R := ℝ) fun _ hα ↦ le_trans hα hmn

/-- $\mathcal{P}_m$ is spanned by the monomials $z^\alpha$ with $|\alpha|_c \le m$. -/
theorem caloricPolySubmodule_eq_span (N m : ℕ) :
    caloricPolySubmodule N m =
      Submodule.span ℝ ((fun α ↦ MvPolynomial.monomial α (1 : ℝ)) ''
        {α : (Fin N ⊕ Unit) →₀ ℕ | caloricHeight α ≤ m}) := by
  rw [caloricPolySubmodule_def, MvPolynomial.restrictSupport_eq_span]

/-- Every monomial $c z^\alpha$ with $|\alpha|_c \le m$ lies in $\mathcal{P}_m$. -/
theorem monomial_mem_caloricPolySubmodule {N m : ℕ} {α : (Fin N ⊕ Unit) →₀ ℕ} (c : ℝ)
    (hα : caloricHeight α ≤ m) :
    MvPolynomial.monomial α c ∈ caloricPolySubmodule N m := by
  rw [caloricPolySubmodule_def, MvPolynomial.monomial_mem_restrictSupport]
  exact Or.inl hα

/-- Multiplication of polynomials adds caloric degree bounds: $\mathcal{P}_{m_1} \cdot
\mathcal{P}_{m_2} \subseteq \mathcal{P}_{m_1 + m_2}$. -/
theorem mul_mem_caloricPolySubmodule {N m₁ m₂ : ℕ} {p q : MvPolynomial (Fin N ⊕ Unit) ℝ}
    (hp : p ∈ caloricPolySubmodule N m₁) (hq : q ∈ caloricPolySubmodule N m₂) :
    p * q ∈ caloricPolySubmodule N (m₁ + m₂) := by
  classical
  rw [mem_caloricPolySubmodule_iff] at hp hq ⊢
  intro γ hγ
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hγ)
  rw [caloricHeight_add]
  exact Nat.add_le_add (hp α hα) (hq β hβ)

/-- Each polynomial space $\mathcal{P}_m$ is finite-dimensional over $\mathbb{R}$. -/
instance finiteDimensional_caloricPolySubmodule (N m : ℕ) :
    FiniteDimensional ℝ (caloricPolySubmodule N m) := by
  have : Finite {α : (Fin N ⊕ Unit) →₀ ℕ | caloricHeight α ≤ m} :=
    (finite_caloricHeight_le N m).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℝ _)

/-- The caloric degree $\max_{\alpha \in \mathrm{supp}(p)} |\alpha|_c$ of a polynomial $p$ (with
value $0$ for the zero polynomial). -/
def caloricDeg {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) : ℕ :=
  p.support.sup caloricHeight

/-- Unfolding of `caloricDeg`. -/
theorem caloricDeg_def {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    caloricDeg p = p.support.sup caloricHeight := by
  rw [caloricDeg]

@[simp]
theorem caloricDeg_zero {N : ℕ} :
    caloricDeg (0 : MvPolynomial (Fin N ⊕ Unit) ℝ) = 0 := by
  simp [caloricDeg_def]

theorem caloricHeight_le_caloricDeg {N : ℕ} {p : MvPolynomial (Fin N ⊕ Unit) ℝ}
    {α : (Fin N ⊕ Unit) →₀ ℕ} (hα : α ∈ p.support) :
    caloricHeight α ≤ caloricDeg p :=
  Finset.le_sup hα

theorem mem_caloricPolySubmodule_iff_caloricDeg_le {N m : ℕ}
    {p : MvPolynomial (Fin N ⊕ Unit) ℝ} :
    p ∈ caloricPolySubmodule N m ↔ caloricDeg p ≤ m := by
  rw [mem_caloricPolySubmodule_iff, caloricDeg_def, Finset.sup_le_iff]

theorem mem_caloricPolySubmodule_caloricDeg {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    p ∈ caloricPolySubmodule N (caloricDeg p) :=
  mem_caloricPolySubmodule_iff_caloricDeg_le.mpr le_rfl

/-- Predicate expressing that $p$ has caloric degree $\le m$, i.e. $p \in \mathcal{P}_m$. -/
def HasCaloricDegLe {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (m : ℕ) : Prop :=
  p ∈ caloricPolySubmodule N m

@[simp, grind =]
theorem hasCaloricDegLe_iff {N m : ℕ} {p : MvPolynomial (Fin N ⊕ Unit) ℝ} :
    HasCaloricDegLe p m ↔ caloricDeg p ≤ m :=
  mem_caloricPolySubmodule_iff_caloricDeg_le

/-- Predicate expressing that $p$ has caloric degree equal to $m$: the homogeneous component of
caloric height $m$ is nonzero (`dirichlet.tex`, line 116). -/
def HasCaloricDegEq {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (m : ℕ) : Prop :=
  (∑ α ∈ p.support.filter (fun α ↦ caloricHeight α = m),
    MvPolynomial.monomial α (p.coeff α)) ≠ 0

theorem hasCaloricDegEq_iff {N m : ℕ} {p : MvPolynomial (Fin N ⊕ Unit) ℝ} :
    HasCaloricDegEq p m ↔ ∃ α ∈ p.support, caloricHeight α = m := by
  rw [HasCaloricDegEq]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    have hemp : p.support.filter (fun α ↦ caloricHeight α = m) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hno
    rw [hemp, Finset.sum_empty] at hne
    exact hne rfl
  · rintro ⟨α, hα, hht⟩ heq
    have hcoeff : (∑ β ∈ p.support.filter (fun β ↦ caloricHeight β = m),
        MvPolynomial.monomial β (p.coeff β)).coeff α = 0 := by
      rw [heq]
      rfl
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α] at hcoeff
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hα hcoeff
    · intro β _ hβα
      simp [MvPolynomial.coeff_monomial, hβα]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hα, hht⟩)

theorem caloricDeg_eq_of_hasCaloricDegLe_of_hasCaloricDegEq {N m : ℕ}
    {p : MvPolynomial (Fin N ⊕ Unit) ℝ} (hle : HasCaloricDegLe p m) (heq : HasCaloricDegEq p m) :
    caloricDeg p = m := by
  obtain ⟨α, hα, rfl⟩ := hasCaloricDegEq_iff.mp heq
  exact le_antisymm (hasCaloricDegLe_iff.mp hle) (caloricHeight_le_caloricDeg hα)

/-! ### 3. Paraboloid Polynomial and Algebraic Heat Operator -/

/-- The paraboloid polynomial $w(x, t) = t - \sum_{i=1}^N x_i^2$ as an element of
`MvPolynomial (Fin N ⊕ Unit) ℝ`. -/
def paraboloidMvPoly (N : ℕ) : MvPolynomial (Fin N ⊕ Unit) ℝ :=
  MvPolynomial.X (Sum.inr ()) - ∑ i : Fin N, MvPolynomial.X (Sum.inl i) ^ 2

/-- Unfolding of `paraboloidMvPoly`. -/
theorem paraboloidMvPoly_def (N : ℕ) :
    paraboloidMvPoly N =
      MvPolynomial.X (Sum.inr ()) - ∑ i : Fin N, MvPolynomial.X (Sum.inl i) ^ 2 := by
  rw [paraboloidMvPoly]

/-- Pointwise evaluation of `paraboloidMvPoly N` agrees with `caloricParaboloidPoly N`. -/
theorem polyEvalSpaceTime_paraboloidMvPoly (N : ℕ) (z : SpaceTime N) :
    polyEvalSpaceTime (paraboloidMvPoly N) z = caloricParaboloidPoly N z := by
  rw [paraboloidMvPoly_def, polyEvalSpaceTime_apply, map_sub, map_sum, MvPolynomial.eval_X,
    Sum.elim_inr, caloricParaboloidPoly_apply, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The paraboloid polynomial $w(x, t) = t - |x|^2$ has caloric degree at most $2$, i.e.
$w \in \mathcal{P}_2$. -/
theorem paraboloidMvPoly_mem_caloricPolySubmodule (N : ℕ) :
    paraboloidMvPoly N ∈ caloricPolySubmodule N 2 := by
  rw [paraboloidMvPoly_def]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun i _ ↦ ?_)
  · change MvPolynomial.monomial (Finsupp.single (Sum.inr () : Fin N ⊕ Unit) 1) (1 : ℝ) ∈ _
    exact monomial_mem_caloricPolySubmodule 1 (by simp)
  · change MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) (1 : ℝ) ^ 2 ∈ _
    rw [sq, MvPolynomial.monomial_mul_monomial]
    exact monomial_mem_caloricPolySubmodule (1 * 1)
      (by rw [caloricHeight_add, caloricHeight_single_inl])

/-- The algebraic heat operator $H p = \sum_{i=1}^N \partial_{x_i}^2 p - \partial_t p$ on
`MvPolynomial (Fin N ⊕ Unit) ℝ`. -/
def polyHeatOp {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) : MvPolynomial (Fin N ⊕ Unit) ℝ :=
  (∑ i : Fin N, MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) p)) -
    MvPolynomial.pderiv (Sum.inr ()) p

/-- Unfolding of `polyHeatOp`. -/
theorem polyHeatOp_def {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    polyHeatOp p =
      (∑ i : Fin N, MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) p)) -
        MvPolynomial.pderiv (Sum.inr ()) p := by
  rw [polyHeatOp]

@[simp]
theorem polyHeatOp_zero {N : ℕ} :
    polyHeatOp (0 : MvPolynomial (Fin N ⊕ Unit) ℝ) = 0 := by
  simp [polyHeatOp_def]

@[simp]
theorem polyHeatOp_add {N : ℕ} (p q : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    polyHeatOp (p + q) = polyHeatOp p + polyHeatOp q := by
  simp only [polyHeatOp_def, map_add, Finset.sum_add_distrib]
  abel

@[simp]
theorem polyHeatOp_sub {N : ℕ} (p q : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    polyHeatOp (p - q) = polyHeatOp p - polyHeatOp q := by
  simp only [polyHeatOp_def, map_sub, Finset.sum_sub_distrib]
  abel

@[simp]
theorem polyHeatOp_neg {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    polyHeatOp (-p) = -polyHeatOp p := by
  simp only [polyHeatOp_def, map_neg, Finset.sum_neg_distrib]
  abel

@[simp]
theorem polyHeatOp_smul {N : ℕ} (c : ℝ) (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    polyHeatOp (c • p) = c • polyHeatOp p := by
  simp only [polyHeatOp_def, Derivation.map_smul, Finset.smul_sum, smul_sub]

/-- The algebraic heat operator as an $\mathbb{R}$-linear endomorphism of
`MvPolynomial (Fin N ⊕ Unit) ℝ`. -/
def polyHeatOpLinearMap (N : ℕ) :
    MvPolynomial (Fin N ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin N ⊕ Unit) ℝ where
  toFun := polyHeatOp
  map_add' := polyHeatOp_add
  map_smul' := polyHeatOp_smul

private theorem hasDerivAt_polyEvalSpaceTime_spatial {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) (i : Fin N) :
    HasDerivAt
      (fun s : ℝ ↦ polyEvalSpaceTime p (z.1 + EuclideanSpace.single i s, z.2))
      (polyEvalSpaceTime (MvPolynomial.pderiv (Sum.inl i) p) z) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    simp only [polyEvalSpaceTime_add, map_add]
    exact hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt
        (fun s : ℝ ↦ polyEvalSpaceTime (MvPolynomial.X j) (z.1 + EuclideanSpace.single i s, z.2))
        (polyEvalSpaceTime (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X j)) z) 0 := by
      rcases j with k | ⟨⟩
      · by_cases hki : k = i
        · subst hki
          have hfn : (fun s : ℝ ↦ polyEvalSpaceTime (MvPolynomial.X (Sum.inl k))
              (z.1 + EuclideanSpace.single k s, z.2)) = fun s ↦ z.1 k + s := by
            ext s; simp [EuclideanSpace.single]
          rw [hfn, MvPolynomial.pderiv_X_self, polyEvalSpaceTime_one]
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.1 k)
        · have hfn : (fun s : ℝ ↦ polyEvalSpaceTime (MvPolynomial.X (Sum.inl k))
              (z.1 + EuclideanSpace.single i s, z.2)) = fun _ ↦ z.1 k := by
            ext s; simp [EuclideanSpace.single, hki]
          rw [hfn, MvPolynomial.pderiv_X_of_ne (Sum.inl_injective.ne hki), polyEvalSpaceTime_zero]
          exact hasDerivAt_const (0 : ℝ) (z.1 k)
      · have hfn : (fun s : ℝ ↦ polyEvalSpaceTime (MvPolynomial.X (Sum.inr ()))
            (z.1 + EuclideanSpace.single i s, z.2)) = fun _ ↦ z.2 := by
          ext s; simp
        rw [hfn, MvPolynomial.pderiv_X_of_ne Sum.inr_ne_inl, polyEvalSpaceTime_zero]
        exact hasDerivAt_const (0 : ℝ) z.2
    have hmul := hp.fun_mul hj
    have hz0 : z.1 + EuclideanSpace.single i 0 = z.1 := by
      ext k; simp [EuclideanSpace.single]
    rw [hz0, Prod.mk.eta] at hmul
    simp only [polyEvalSpaceTime_mul, MvPolynomial.pderiv_mul, polyEvalSpaceTime_add]
    exact hmul

private theorem hasDerivAt_polyEvalSpaceTime_temporal {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (z : SpaceTime N) :
    HasDerivAt
      (fun s : ℝ ↦ polyEvalSpaceTime p (z.1, z.2 + s))
      (polyEvalSpaceTime (MvPolynomial.pderiv (Sum.inr ()) p) z) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    simp only [polyEvalSpaceTime_add, map_add]
    exact hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt
        (fun s : ℝ ↦ polyEvalSpaceTime (MvPolynomial.X j) (z.1, z.2 + s))
        (polyEvalSpaceTime (MvPolynomial.pderiv (Sum.inr ()) (MvPolynomial.X j)) z) 0 := by
      rcases j with k | ⟨⟩
      · have hfn : (fun s : ℝ ↦ polyEvalSpaceTime (MvPolynomial.X (Sum.inl k))
            (z.1, z.2 + s)) = fun _ ↦ z.1 k := by
          ext s; simp
        rw [hfn, MvPolynomial.pderiv_X_of_ne Sum.inl_ne_inr, polyEvalSpaceTime_zero]
        exact hasDerivAt_const (0 : ℝ) (z.1 k)
      · have hfn : (fun s : ℝ ↦ polyEvalSpaceTime (MvPolynomial.X (Sum.inr ()))
            (z.1, z.2 + s)) = fun s ↦ z.2 + s := by
          ext s; simp
        rw [hfn, MvPolynomial.pderiv_X_self, polyEvalSpaceTime_one]
        simpa using (hasDerivAt_id (0 : ℝ)).const_add z.2
    have hmul := hp.fun_mul hj
    rw [add_zero, Prod.mk.eta] at hmul
    simp only [polyEvalSpaceTime_mul, MvPolynomial.pderiv_mul, polyEvalSpaceTime_add]
    exact hmul

private theorem spatialSlice_fderiv_basis {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) (i : Fin N) :
    fderiv ℝ (fun y ↦ polyEvalSpaceTime p (y, t)) x
        (EuclideanSpace.basisFun (Fin N) ℝ i) =
      polyEvalSpaceTime (MvPolynomial.pderiv (Sum.inl i) p) (x, t) := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ polyEvalSpaceTime p (y, t)) x :=
    ((contDiff_polyEvalSpaceTime p).differentiable (by simp)).differentiableAt.comp x
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hx0 : x + (0 : ℝ) • EuclideanSpace.basisFun (Fin N) ℝ i = x := by simp
  rw [← hx0] at hdiff
  have hray : HasDerivAt
      (fun s : ℝ ↦ x + s • EuclideanSpace.basisFun (Fin N) ℝ i)
      (EuclideanSpace.basisFun (Fin N) ℝ i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin N) ℝ i)).const_add x
  have hline : HasDerivAt
      (fun s : ℝ ↦ polyEvalSpaceTime p (x + s • EuclideanSpace.basisFun (Fin N) ℝ i, t))
      (fderiv ℝ (fun y ↦ polyEvalSpaceTime p (y, t)) (x + (0 : ℝ) •
        EuclideanSpace.basisFun (Fin N) ℝ i)
        (EuclideanSpace.basisFun (Fin N) ℝ i)) 0 := by
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hray
  rw [hx0] at hline
  have hsingle : ∀ s : ℝ,
      s • EuclideanSpace.basisFun (Fin N) ℝ i = EuclideanSpace.single i s := fun s ↦ by
    ext j
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  simp_rw [hsingle] at hline
  exact hline.unique (hasDerivAt_polyEvalSpaceTime_spatial p (x, t) i)

/-- Pointwise evaluation of `polyHeatOp p` agrees with the analytic heat operator
`heatOp (polyEvalSpaceTime p)`. -/
theorem polyEvalSpaceTime_polyHeatOp {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ)
    (z : SpaceTime N) :
    polyEvalSpaceTime (polyHeatOp p) z = heatOp (polyEvalSpaceTime p) z := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hlap : Laplacian.laplacian (fun x ↦ polyEvalSpaceTime p (x, z.2)) z.1 =
      ∑ i : Fin N, polyEvalSpaceTime
        (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) p)) z := by
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ fun x ↦ polyEvalSpaceTime p (x, z.2)) z.1 := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ polyEvalSpaceTime p (x, z.2)) :=
        (contDiff_polyEvalSpaceTime p).comp (contDiff_id.prodMk contDiff_const)
      exact (hcd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z.1
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfn : (fun x ↦ fderiv ℝ (fun y ↦ polyEvalSpaceTime p (y, z.2)) x (b i)) =
        fun x ↦ polyEvalSpaceTime (MvPolynomial.pderiv (Sum.inl i) p) (x, z.2) := by
      ext x; exact spatialSlice_fderiv_basis p x z.2 i
    rw [hfn]
    exact spatialSlice_fderiv_basis (MvPolynomial.pderiv (Sum.inl i) p) z.1 z.2 i
  have hdt : deriv (fun t ↦ polyEvalSpaceTime p (z.1, t)) z.2 =
      polyEvalSpaceTime (MvPolynomial.pderiv (Sum.inr ()) p) z := by
    have hshift := deriv_comp_const_add (f := fun t ↦ polyEvalSpaceTime p (z.1, t)) z.2 0
    rw [add_zero] at hshift
    rw [← hshift, (hasDerivAt_polyEvalSpaceTime_temporal p z).deriv]
  rw [polyHeatOp_def, polyEvalSpaceTime_sub, polyEvalSpaceTime_sum, heatOp_def, hlap, hdt]

private theorem pderiv_inl_twice_monomial_mem {N m : ℕ} {α : (Fin N ⊕ Unit) →₀ ℕ}
    (hα : caloricHeight α ≤ m) (c : ℝ) (i : Fin N) :
    MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.monomial α c)) ∈
      caloricPolySubmodule N (m - 2) := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  by_cases h0 : α (Sum.inl i) = 0
  · simp [h0]
  · have h1 : 1 ≤ α (Sum.inl i) := Nat.one_le_iff_ne_zero.mpr h0
    let β := α - Finsupp.single (Sum.inl i) 1
    by_cases hβ0 : β (Sum.inl i) = 0
    · simp [β, hβ0]
    · have hβ1 : 1 ≤ β (Sum.inl i) := Nat.one_le_iff_ne_zero.mpr hβ0
      refine monomial_mem_caloricPolySubmodule _ ?_
      have hh1 := caloricHeight_sub_single_inl (α := β) hβ1
      dsimp only [β] at hh1
      have hh2 := caloricHeight_sub_single_inl (α := α) h1
      omega

private theorem pderiv_inr_monomial_mem {N m : ℕ} {α : (Fin N ⊕ Unit) →₀ ℕ}
    (hα : caloricHeight α ≤ m) (c : ℝ) :
    MvPolynomial.pderiv (Sum.inr ()) (MvPolynomial.monomial α c) ∈
      caloricPolySubmodule N (m - 2) := by
  rw [MvPolynomial.pderiv_monomial]
  by_cases h0 : α (Sum.inr ()) = 0
  · simp [h0]
  · have h1 : 1 ≤ α (Sum.inr ()) := Nat.one_le_iff_ne_zero.mpr h0
    refine monomial_mem_caloricPolySubmodule _ ?_
    have hh := caloricHeight_sub_single_inr (α := α) h1
    omega

/-- The algebraic heat operator lowers caloric degree bounds by $2$: $H(\mathcal{P}_m) \subseteq
\mathcal{P}_{m - 2}$. -/
theorem polyHeatOp_mem_caloricPolySubmodule {N m : ℕ} {p : MvPolynomial (Fin N ⊕ Unit) ℝ}
    (hp : p ∈ caloricPolySubmodule N m) :
    polyHeatOp p ∈ caloricPolySubmodule N (m - 2) := by
  rw [mem_caloricPolySubmodule_iff] at hp
  change polyHeatOpLinearMap N p ∈ caloricPolySubmodule N (m - 2)
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  change polyHeatOp (MvPolynomial.monomial α (p.coeff α)) ∈ caloricPolySubmodule N (m - 2)
  rw [polyHeatOp_def]
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun i _ ↦ pderiv_inl_twice_monomial_mem (hp α hα) (p.coeff α) i)
    (pderiv_inr_monomial_mem (hp α hα) (p.coeff α))

/-- Multiplying by $w(x, t) = t - |x|^2$ and applying $H$ maps $\mathcal{P}_m$ into itself:
$q \in \mathcal{P}_m \implies H(w q) \in \mathcal{P}_m$ (`dirichlet.tex`, line 122). -/
theorem polyHeatOp_paraboloidMvPoly_mul_mem {N m : ℕ} {q : MvPolynomial (Fin N ⊕ Unit) ℝ}
    (hq : q ∈ caloricPolySubmodule N m) :
    polyHeatOp (paraboloidMvPoly N * q) ∈ caloricPolySubmodule N m := by
  have hmul : paraboloidMvPoly N * q ∈ caloricPolySubmodule N (2 + m) :=
    mul_mem_caloricPolySubmodule (paraboloidMvPoly_mem_caloricPolySubmodule N) hq
  simpa only [Nat.add_sub_cancel_left] using polyHeatOp_mem_caloricPolySubmodule hmul

/-! ### 4. Key Theorem (Theorem 1.1) and Polynomial Dirichlet Problem (Corollary 1.2) -/

/-- The $\mathbb{R}$-linear endomorphism $T : \mathcal{P}_m \to \mathcal{P}_m$, $T(q) = H(w q)$,
appearing in the proof of Theorem 1.1 (`dirichlet.tex`, line 123). -/
def paraboloidHeatEndo (N m : ℕ) :
    caloricPolySubmodule N m →ₗ[ℝ] caloricPolySubmodule N m where
  toFun q := ⟨polyHeatOp (paraboloidMvPoly N * q.1), polyHeatOp_paraboloidMvPoly_mul_mem q.2⟩
  map_add' q₁ q₂ := by
    ext; simp [mul_add]
  map_smul' c q := by
    ext; simp

/-- Injectivity of $T : \mathcal{P}_m \to \mathcal{P}_m$, $T(q) = H(w q)$, via the caloric
uniqueness principle on the paraboloid region $P$ (`dirichlet.tex`, lines 124–131). -/
theorem injective_paraboloidHeatEndo (N m : ℕ) :
    Function.Injective (paraboloidHeatEndo N m) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hH0 : polyHeatOp (paraboloidMvPoly N * q.1) = 0 := congrArg Subtype.val hq
  let u : SpaceTime N → ℝ := polyEvalSpaceTime (paraboloidMvPoly N * q.1)
  have hu_cal_univ : IsCaloricOn u Set.univ := by
    refine isCaloricOn_iff.mpr ⟨(contDiff_polyEvalSpaceTime _).contDiffOn, fun z _ ↦ ?_⟩
    simp only [u, ← polyEvalSpaceTime_polyHeatOp, hH0, polyEvalSpaceTime_zero]
  have hu_bdry : Set.EqOn u 0 (caloricParaboloidBoundary N) := by
    intro z hz
    simp only [u, polyEvalSpaceTime_mul, polyEvalSpaceTime_paraboloidMvPoly,
      caloricParaboloidPoly_eq_zero_of_mem_boundary hz, zero_mul, Pi.zero_apply]
  have hu_region : Set.EqOn u 0 (caloricParaboloidRegion N) :=
    eqOn_zero_caloricParaboloidRegion_of_isCaloricOn
      (continuous_polyEvalSpaceTime _).continuousOn
      (hu_cal_univ.mono (Set.subset_univ _)) hu_bdry
  have hq_region : ∀ z ∈ caloricParaboloidRegion N, polyEvalSpaceTime q.1 z = 0 := by
    intro z hz
    have hmul0 : caloricParaboloidPoly N z * polyEvalSpaceTime q.1 z = 0 := by
      simpa only [u, polyEvalSpaceTime_mul, polyEvalSpaceTime_paraboloidMvPoly, Pi.zero_apply]
        using hu_region hz
    exact (mul_eq_zero.mp hmul0).resolve_left (caloricParaboloidPoly_pos_of_mem_region hz).ne'
  exact Subtype.ext (eq_zero_of_eqOn_zero_caloricParaboloidRegion hq_region)

/-- Bijectivity of $T : \mathcal{P}_m \to \mathcal{P}_m$ by finite-dimensionality of
$\mathcal{P}_m$. -/
theorem bijective_paraboloidHeatEndo (N m : ℕ) :
    Function.Bijective (paraboloidHeatEndo N m) :=
  ⟨injective_paraboloidHeatEndo N m,
    LinearMap.injective_iff_surjective.mp (injective_paraboloidHeatEndo N m)⟩

/-- **Theorem 1.1 (`main` / `\eqref{maineq}`).** For every polynomial $p$ in $\mathbb{R}^{N+1}$,
there exists a unique polynomial $q$ in $\mathbb{R}^{N+1}$ such that $H(w q) = -H p$, where
$w(x, t) = t - |x|^2$. -/
theorem existsUnique_poly_heatOp_paraboloidPoly_mul {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    ∃! q : MvPolynomial (Fin N ⊕ Unit) ℝ,
      polyHeatOp (paraboloidMvPoly N * q) = -polyHeatOp p := by
  let m : ℕ := caloricDeg (-polyHeatOp p)
  obtain ⟨⟨q₀, _⟩, hq₀⟩ :=
    (bijective_paraboloidHeatEndo N m).2 ⟨-polyHeatOp p, mem_caloricPolySubmodule_caloricDeg _⟩
  have hq₀' : polyHeatOp (paraboloidMvPoly N * q₀) = -polyHeatOp p := congrArg Subtype.val hq₀
  refine ⟨q₀, hq₀', fun q hq ↦ ?_⟩
  let m' : ℕ := max (caloricDeg q) (caloricDeg q₀)
  have hqm' : q ∈ caloricPolySubmodule N m' :=
    caloricPolySubmodule_mono N (le_max_left _ _) (mem_caloricPolySubmodule_caloricDeg q)
  have hq₀m' : q₀ ∈ caloricPolySubmodule N m' :=
    caloricPolySubmodule_mono N (le_max_right _ _) (mem_caloricPolySubmodule_caloricDeg q₀)
  have heq : paraboloidHeatEndo N m' ⟨q, hqm'⟩ = paraboloidHeatEndo N m' ⟨q₀, hq₀m'⟩ := by
    apply Subtype.ext
    change polyHeatOp (paraboloidMvPoly N * q) = polyHeatOp (paraboloidMvPoly N * q₀)
    rw [hq, hq₀']
  exact congrArg Subtype.val (injective_paraboloidHeatEndo N m' heq)

/-- Pointwise analytic form of Theorem 1.1: for every polynomial $p$, there exists a unique
polynomial $q$ such that $H(w \cdot q)(z) = -H p(z)$ for all $z \in \mathbb{R}^N \times
\mathbb{R}$. -/
theorem existsUnique_poly_heatOp_paraboloidPoly_mul_pointwise {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    ∃! q : MvPolynomial (Fin N ⊕ Unit) ℝ,
      ∀ z : SpaceTime N,
        heatOp (fun w ↦ caloricParaboloidPoly N w * polyEvalSpaceTime q w) z =
          -heatOp (polyEvalSpaceTime p) z := by
  obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_poly_heatOp_paraboloidPoly_mul p
  have hiff : ∀ q : MvPolynomial (Fin N ⊕ Unit) ℝ,
      (∀ z : SpaceTime N,
        heatOp (fun w ↦ caloricParaboloidPoly N w * polyEvalSpaceTime q w) z =
          -heatOp (polyEvalSpaceTime p) z) ↔
        polyHeatOp (paraboloidMvPoly N * q) = -polyHeatOp p := by
    intro q
    have hfun : (fun w : SpaceTime N ↦ caloricParaboloidPoly N w * polyEvalSpaceTime q w) =
        polyEvalSpaceTime (paraboloidMvPoly N * q) := by
      ext w
      rw [polyEvalSpaceTime_mul, polyEvalSpaceTime_paraboloidMvPoly]
    rw [hfun]
    constructor
    · intro hz
      refine polyEvalSpaceTime_injective ?_
      ext z
      rw [polyEvalSpaceTime_polyHeatOp, polyEvalSpaceTime_neg, polyEvalSpaceTime_polyHeatOp, hz z]
    · intro hpoly z
      rw [← polyEvalSpaceTime_polyHeatOp, hpoly, polyEvalSpaceTime_neg,
        polyEvalSpaceTime_polyHeatOp]
  refine ⟨q₀, (hiff q₀).mpr hq₀, fun q hq ↦ huniq q ((hiff q).mp hq)⟩

/-- **Corollary 1.2 (`corollario` / `\eqref{unotre}`).** For every polynomial $p$ in
$\mathbb{R}^{N+1}$, there exists a unique polynomial $u_p$ in $\mathbb{R}^{N+1}$ such that
$H u_p = 0$ in $\mathbb{R}^{N+1}$ and $u_p = p$ on $\partial P = \{t = |x|^2\}$. -/
theorem existsUnique_poly_caloric_eqOn_paraboloidBoundary {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    ∃! u : MvPolynomial (Fin N ⊕ Unit) ℝ,
      IsCaloricOn (polyEvalSpaceTime u) Set.univ ∧
        Set.EqOn (polyEvalSpaceTime u) (polyEvalSpaceTime p) (caloricParaboloidBoundary N) := by
  obtain ⟨q, hq, _⟩ := existsUnique_poly_heatOp_paraboloidPoly_mul p
  let u₀ : MvPolynomial (Fin N ⊕ Unit) ℝ := paraboloidMvPoly N * q + p
  have hu₀_cal : IsCaloricOn (polyEvalSpaceTime u₀) Set.univ := by
    refine isCaloricOn_iff.mpr ⟨(contDiff_polyEvalSpaceTime u₀).contDiffOn, fun z _ ↦ ?_⟩
    have hH : polyHeatOp u₀ = 0 := by
      simp only [u₀, polyHeatOp_add, hq, neg_add_cancel]
    rw [← polyEvalSpaceTime_polyHeatOp, hH, polyEvalSpaceTime_zero]
  have hu₀_bdry :
      Set.EqOn (polyEvalSpaceTime u₀) (polyEvalSpaceTime p) (caloricParaboloidBoundary N) := by
    intro z hz
    simp only [u₀, polyEvalSpaceTime_add, polyEvalSpaceTime_mul,
      polyEvalSpaceTime_paraboloidMvPoly, caloricParaboloidPoly_eq_zero_of_mem_boundary hz,
      zero_mul, zero_add]
  refine ⟨u₀, ⟨hu₀_cal, hu₀_bdry⟩, ?_⟩
  rintro v ⟨hv_cal, hv_bdry⟩
  have hdiff_cal : IsCaloricOn (polyEvalSpaceTime (v - u₀)) (caloricParaboloidRegion N) := by
    have hsub_fn : polyEvalSpaceTime (v - u₀) =
        polyEvalSpaceTime v - polyEvalSpaceTime u₀ := by
      ext z; simp
    rw [hsub_fn]
    exact (hv_cal.sub hu₀_cal isOpen_univ).mono (Set.subset_univ _)
  have hdiff_bdry : Set.EqOn (polyEvalSpaceTime (v - u₀)) 0 (caloricParaboloidBoundary N) := by
    intro z hz
    simp only [polyEvalSpaceTime_sub, hv_bdry hz, hu₀_bdry hz, Pi.zero_apply, sub_self]
  have hdiff_reg : Set.EqOn (polyEvalSpaceTime (v - u₀)) 0 (caloricParaboloidRegion N) :=
    eqOn_zero_caloricParaboloidRegion_of_isCaloricOn
      (continuous_polyEvalSpaceTime _).continuousOn hdiff_cal hdiff_bdry
  exact sub_eq_zero.mp (eq_zero_of_eqOn_zero_caloricParaboloidRegion fun z hz ↦ hdiff_reg hz)

/-- The unique caloric polynomial $u_p$ in $\mathbb{R}^{N+1}$ agreeing with a given polynomial $p$
on the paraboloid boundary $\partial P$ (Corollary 1.2). -/
def caloricPolyHarmonicExtension {N : ℕ} (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    MvPolynomial (Fin N ⊕ Unit) ℝ :=
  Classical.choose (existsUnique_poly_caloric_eqOn_paraboloidBoundary p)

/-- The caloric polynomial extension $u_p$ is globally caloric on $\mathbb{R}^N \times
\mathbb{R}$. -/
theorem isCaloricOn_caloricPolyHarmonicExtension {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    IsCaloricOn (polyEvalSpaceTime (caloricPolyHarmonicExtension p)) Set.univ :=
  (Classical.choose_spec (existsUnique_poly_caloric_eqOn_paraboloidBoundary p)).1.1

/-- The caloric polynomial extension $u_p$ agrees with $p$ on the paraboloid boundary
$\partial P$. -/
theorem eqOn_caloricPolyHarmonicExtension_paraboloidBoundary {N : ℕ}
    (p : MvPolynomial (Fin N ⊕ Unit) ℝ) :
    Set.EqOn (polyEvalSpaceTime (caloricPolyHarmonicExtension p)) (polyEvalSpaceTime p)
      (caloricParaboloidBoundary N) :=
  (Classical.choose_spec (existsUnique_poly_caloric_eqOn_paraboloidBoundary p)).1.2

/-- Uniqueness characterization of `caloricPolyHarmonicExtension p`: any globally caloric
polynomial agreeing with $p$ on $\partial P$ equals $u_p$. -/
theorem caloricPolyHarmonicExtension_unique {N : ℕ}
    {p v : MvPolynomial (Fin N ⊕ Unit) ℝ}
    (hv_cal : IsCaloricOn (polyEvalSpaceTime v) Set.univ)
    (hv_bdry : Set.EqOn (polyEvalSpaceTime v) (polyEvalSpaceTime p)
      (caloricParaboloidBoundary N)) :
    v = caloricPolyHarmonicExtension p :=
  (Classical.choose_spec (existsUnique_poly_caloric_eqOn_paraboloidBoundary p)).2 v
    ⟨hv_cal, hv_bdry⟩

end Papers.arxiv_2106_10475

end
