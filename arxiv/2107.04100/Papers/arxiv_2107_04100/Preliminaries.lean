module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.BooleanHypercube
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevExterior
import PaperLib.Optimization.Qubo.Basic
import PaperLib.Optimization.SumOfSquares.HypercubeExactness
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Preliminaries: Hypercube Sum-of-Squares Programs, SQFs, Min Knapsack, and Set Cover

Foundational definitions and structural lemmas for constrained polynomial optimization and
sum-of-squares (SoS) hierarchies on the Boolean hypercube `{0, 1}^σ`:

1. **Semialgebraic feasible sets, CPOP duality, and SoS rank**: `hypercubeFeasibleSet`,
   `nonnegCone`, optimal value `cpopOptVal` with finite attainment and cone-supremum duality
   `cpopOptVal_eq_sSup_nonnegCone`, degree-`d` SoS value `sosOptVal` and weak duality
   `sosOptVal_le_cpopOptVal`, exactness predicate `IsExactSoS`, degree-`|σ|` completeness
   `isExactSoS_card_of_totalDegree_le_two`, and minimum exact hierarchy degree `sosRank`.
2. **Symmetric polynomials on `{0, 1}^σ` and exterior Chebyshev growth**: `IsHypercubeSymmetric`,
   equivalence with coordinate-permutation invariance on `{0, 1}^σ`
   (`isHypercubeSymmetric_iff_perm_invariant`) via univariate Lagrange interpolation on
   `{0, …, |σ|}`, and quantitative exterior bounds `chebyshev_sq_bounds_neg_one_sub_div` on
   `T_d(-1 - c / n)^2`.
3. **Symmetric quadratic functions (SQFs) and closer-roots reduction**: `sqfUniPoly`, `sqfPoly`,
   the interval root-shrinking reduction `isHypercubeIdealSOS_roots_in_interval_of_sqfPoly`, and
   degree-`1` Boolean hypercube certificates `isHypercubeIdealSOS_sqfPoly_one` and
   `isHypercubeIdealSOS_roots_in_zero_one`.
4. **Min Knapsack (MK) and Set Cover (SC) problem formulations**: constraint families
   `mkConstraintPoly` / `mkConstraints` and `scConstraintPoly` / `scConstraints` (formulated
   without `[DecidableEq σ]` in public signatures), feasibility, exact CPOP optimal values `1` and
   `2`, exactness characterizations `isExactSoS_mk_iff` and `isExactSoS_sc_iff`, degree-`|σ|` rank
   upper bounds, `|σ| = 1` infeasibility of Set Cover, and nontrivial `Fin 2` witnesses.

## Main declarations

- **CPOP & SoS hierarchy**: `Papers.arxiv_2107_04100.hypercubeFeasibleSet`,
  `Papers.arxiv_2107_04100.nonnegCone`,
  `Papers.arxiv_2107_04100.cpopOptVal`,
  `Papers.arxiv_2107_04100.exists_mem_hypercubeFeasibleSet_eval_eq_cpopOptVal`,
  `Papers.arxiv_2107_04100.cpopOptVal_eq_sSup_nonnegCone`, `Papers.arxiv_2107_04100.sosOptVal`,
  `Papers.arxiv_2107_04100.sosOptVal_le_cpopOptVal`, `Papers.arxiv_2107_04100.IsExactSoS`,
  `Papers.arxiv_2107_04100.isExactSoS_card_of_totalDegree_le_two`,
  `Papers.arxiv_2107_04100.sosRank`,
  `Papers.arxiv_2107_04100.sosRank_le_card_of_totalDegree_le_two`.
- **Symmetric Boolean polynomials & Chebyshev bounds**:
  `Papers.arxiv_2107_04100.IsHypercubeSymmetric`,
  `Papers.arxiv_2107_04100.isHypercubeSymmetric_iff_perm_invariant`,
  `Papers.arxiv_2107_04100.isHypercubeSymmetric_of_forall_rename_eq`,
  `Papers.arxiv_2107_04100.chebyshev_sq_bounds_neg_one_sub_div`.
- **SQFs & closer-roots reduction**: `Papers.arxiv_2107_04100.sqfUniPoly`,
  `Papers.arxiv_2107_04100.sqfPoly`,
  `Papers.arxiv_2107_04100.isHypercubeIdealSOS_roots_in_interval_of_sqfPoly`,
  `Papers.arxiv_2107_04100.isHypercubeIdealSOS_sqfPoly_one`,
  `Papers.arxiv_2107_04100.isHypercubeIdealSOS_roots_in_zero_one`.
- **Min Knapsack & Set Cover**: `Papers.arxiv_2107_04100.mkConstraintPoly`,
  `Papers.arxiv_2107_04100.mkConstraints`,
  `Papers.arxiv_2107_04100.cpopOptVal_mkConstraints`,
  `Papers.arxiv_2107_04100.isExactSoS_mk_iff`,
  `Papers.arxiv_2107_04100.sosRank_mk_le_card`, `Papers.arxiv_2107_04100.scConstraintPoly`,
  `Papers.arxiv_2107_04100.scConstraints`,
  `Papers.arxiv_2107_04100.cpopOptVal_scConstraints`,
  `Papers.arxiv_2107_04100.isExactSoS_sc_iff`,
  `Papers.arxiv_2107_04100.sosRank_sc_le_card`,
  `Papers.arxiv_2107_04100.hypercubeFeasibleSet_scConstraints_eq_empty`.
- **Nontrivial `Fin 2` witnesses**:
  `Papers.arxiv_2107_04100.isHypercubeSymmetric_X_zero_add_X_one_fin_two`,
  `Papers.arxiv_2107_04100.not_isHypercubeSymmetric_X_zero_fin_two`,
  `Papers.arxiv_2107_04100.sosRank_empty_sqfPoly_one_fin_two`,
  `Papers.arxiv_2107_04100.sosRank_scConstraints_fin_two`.

## Source correspondence

Corresponds to `arxiv.tex`:
- ``, `\eqref{eq:intro_POP}`, `\eqref{eq:intro_SoS_d_CPOP}`:
  `hypercubeFeasibleSet`, `nonnegCone`, `cpopOptVal`, `cpopOptVal_eq_sSup_nonnegCone`,
  `sosOptVal`, `IsExactSoS`, `isExactSoS_card_of_totalDegree_le_two`, `sosRank`.
- ``, ``:
  `IsHypercubeSymmetric`, `isHypercubeSymmetric_aeval_hammingWeightPoly`,
  `isHypercubeSymmetric_iff_perm_invariant`.
- ``: `chebyshev_sq_bounds_neg_one_sub_div` (with explicit
  positivity guard `1 ≤ n` for division by `n`).
- `\eqref{eq:SQF}`, ``:
  `sqfUniPoly`, `sqfPoly`, `isHypercubeIdealSOS_roots_in_interval_of_sqfPoly`,
  `isHypercubeIdealSOS_sqfPoly_one`, `isHypercubeIdealSOS_roots_in_zero_one`.
- `\eqref{eq:MK_def}` and the Set Cover formulation in Section 1 / Section 5:
  `mkConstraintPoly`, `mkConstraints`, `scConstraintPoly`, `scConstraints`, and their optimal
  values and SoS exactness equivalences.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares PaperLib
open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### 1. Semialgebraic Feasible Set, CPOP Duality, and Sum-of-Squares Hierarchy -/

section FeasibleAndCone

variable {σ : Type*}

/-- The Boolean hypercube semialgebraic feasible set cut out by a finite family `G` of polynomial
inequalities: binary points `x ∈ {0, 1}^σ` satisfying `g(x) ≥ 0` for all `g ∈ G`. -/
def hypercubeFeasibleSet (G : Finset (MvPolynomial σ ℝ)) : Set (σ → ℝ) :=
  {x | UnitCommitment.IsBinaryVec x ∧ ∀ g ∈ G, 0 ≤ eval x g}

lemma hypercubeFeasibleSet_def (G : Finset (MvPolynomial σ ℝ)) :
    hypercubeFeasibleSet G = {x | UnitCommitment.IsBinaryVec x ∧ ∀ g ∈ G, 0 ≤ eval x g} :=
  rfl

@[simp, grind =]
lemma mem_hypercubeFeasibleSet_iff {G : Finset (MvPolynomial σ ℝ)} {x : σ → ℝ} :
    x ∈ hypercubeFeasibleSet G ↔ UnitCommitment.IsBinaryVec x ∧ ∀ g ∈ G, 0 ≤ eval x g :=
  Iff.rfl

@[simp]
lemma hypercubeFeasibleSet_empty :
    hypercubeFeasibleSet (∅ : Finset (MvPolynomial σ ℝ)) = {x | UnitCommitment.IsBinaryVec x} := by
  ext x; simp

/-- Enlarging the constraint family shrinks the Boolean hypercube feasible set. -/
theorem hypercubeFeasibleSet_antitone {G₁ G₂ : Finset (MvPolynomial σ ℝ)} (hG : G₁ ⊆ G₂) :
    hypercubeFeasibleSet G₂ ⊆ hypercubeFeasibleSet G₁ :=
  fun _ hx ↦ ⟨hx.1, fun g hg ↦ hx.2 g (hG hg)⟩

/-- Over real coordinates, `x : σ → ℝ` is binary if and only if both `x_i^2 - x_i ≥ 0` and
`-(x_i^2 - x_i) ≥ 0` hold for every coordinate `i : σ`. -/
theorem isBinaryVec_iff_forall_eval_boolean_nonneg {x : σ → ℝ} :
    UnitCommitment.IsBinaryVec x ↔
      ∀ i : σ, 0 ≤ eval x (X i ^ 2 - X i) ∧ 0 ≤ eval x (-(X i ^ 2 - X i)) := by
  rw [UnitCommitment.isBinaryVec_iff]
  refine ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩
  · have hsq : x i ^ 2 = x i := by
      rcases hx i with h0 | h1 <;> simp [*]
    simp [hsq]
  · obtain ⟨h1, h2⟩ := hx i
    simp only [map_neg, map_sub, map_pow, eval_X, Left.nonneg_neg_iff] at h1 h2
    have hmul : x i * (x i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')

/-- Semialgebraic characterization of `hypercubeFeasibleSet G` via the two-sided Boolean quadratic
inequalities `±(X_i^2 - X_i) ≥ 0` together with `g ≥ 0` for `g ∈ G`. -/
theorem mem_hypercubeFeasibleSet_iff_boolean_ineq {G : Finset (MvPolynomial σ ℝ)} {x : σ → ℝ} :
    x ∈ hypercubeFeasibleSet G ↔
      (∀ i : σ, 0 ≤ eval x (X i ^ 2 - X i) ∧ 0 ≤ eval x (-(X i ^ 2 - X i))) ∧
        ∀ g ∈ G, 0 ≤ eval x g := by
  rw [mem_hypercubeFeasibleSet_iff, isBinaryVec_iff_forall_eval_boolean_nonneg]

/-- The cone of multivariate polynomials nonnegative on `hypercubeFeasibleSet G`. -/
def nonnegCone (G : Finset (MvPolynomial σ ℝ)) : Set (MvPolynomial σ ℝ) :=
  {f | ∀ x ∈ hypercubeFeasibleSet G, 0 ≤ eval x f}

lemma nonnegCone_def (G : Finset (MvPolynomial σ ℝ)) :
    nonnegCone G = {f | ∀ x ∈ hypercubeFeasibleSet G, 0 ≤ eval x f} :=
  rfl

@[simp, grind =]
lemma mem_nonnegCone_iff {G : Finset (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ} :
    f ∈ nonnegCone G ↔ ∀ x ∈ hypercubeFeasibleSet G, 0 ≤ eval x f :=
  Iff.rfl

/-- `nonnegCone G` is a convex cone in `MvPolynomial σ ℝ`. -/
theorem convex_nonnegCone (G : Finset (MvPolynomial σ ℝ)) : Convex ℝ (nonnegCone G) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb _ x hx
  rw [map_add, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, eval_C, eval_C]
  exact add_nonneg (mul_nonneg ha (hf₁ x hx)) (mul_nonneg hb (hf₂ x hx))

/-- The primal optimal value `inf_{x ∈ hypercubeFeasibleSet G} f(x)` of the constrained polynomial
optimization problem over `hypercubeFeasibleSet G`. -/
noncomputable def cpopOptVal (G : Finset (MvPolynomial σ ℝ)) (f : MvPolynomial σ ℝ) : ℝ :=
  sInf ((fun x ↦ eval x f) '' hypercubeFeasibleSet G)

lemma cpopOptVal_def (G : Finset (MvPolynomial σ ℝ)) (f : MvPolynomial σ ℝ) :
    cpopOptVal G f = sInf ((fun x ↦ eval x f) '' hypercubeFeasibleSet G) :=
  rfl

@[simp, grind =]
lemma cpopOptVal_zero (G : Finset (MvPolynomial σ ℝ)) :
    cpopOptVal G (0 : MvPolynomial σ ℝ) = 0 := by
  rw [cpopOptVal_def]
  rcases (hypercubeFeasibleSet G).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have himg : ((fun x : σ → ℝ ↦ eval x (0 : MvPolynomial σ ℝ)) '' hypercubeFeasibleSet G) =
        {0} := by
      ext y
      simp only [map_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, hy.symm⟩⟩
    rw [himg, csInf_singleton]

end FeasibleAndCone

section FiniteFeasibleCPOP

variable {σ : Type*} [Finite σ]

/-- Over a finite variable index type `σ`, `hypercubeFeasibleSet G` is finite. -/
theorem finite_hypercubeFeasibleSet (G : Finset (MvPolynomial σ ℝ)) :
    (hypercubeFeasibleSet G).Finite :=
  UnitCommitment.finite_isBinaryVec.subset fun _ hx ↦ hx.1

/-- Every feasible point `x ∈ hypercubeFeasibleSet G` has objective value at least
`cpopOptVal G f`. -/
theorem cpopOptVal_le_eval {G : Finset (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ} {x : σ → ℝ}
    (hx : x ∈ hypercubeFeasibleSet G) : cpopOptVal G f ≤ eval x f :=
  csInf_le ((finite_hypercubeFeasibleSet G).image _).bddBelow (Set.mem_image_of_mem _ hx)

/-- When `hypercubeFeasibleSet G` is nonempty, the optimal value `cpopOptVal G f` is attained at
some feasible binary vector `x ∈ hypercubeFeasibleSet G`. -/
theorem exists_mem_hypercubeFeasibleSet_eval_eq_cpopOptVal {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) (f : MvPolynomial σ ℝ) :
    ∃ x ∈ hypercubeFeasibleSet G, eval x f = cpopOptVal G f := by
  have hmem : cpopOptVal G f ∈ (fun x ↦ eval x f) '' hypercubeFeasibleSet G :=
    ((finite_hypercubeFeasibleSet G).image _).isCompact.sInf_mem (hfeas.image _)
  exact Set.mem_image _ _ _ |>.mp hmem

/-- When `hypercubeFeasibleSet G` is nonempty, `r ≤ cpopOptVal G f` holds if and only if
`r ≤ eval x f` for every `x ∈ hypercubeFeasibleSet G`. -/
theorem le_cpopOptVal_iff {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) {f : MvPolynomial σ ℝ} {r : ℝ} :
    r ≤ cpopOptVal G f ↔ ∀ x ∈ hypercubeFeasibleSet G, r ≤ eval x f := by
  refine ⟨fun hr x hx ↦ hr.trans (cpopOptVal_le_eval hx), fun hr ↦ ?_⟩
  exact le_csInf (hfeas.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hr x hx)

/-- When `hypercubeFeasibleSet G` is nonempty, `r ≤ cpopOptVal G f` is equivalent to
`f - C r ∈ nonnegCone G`. -/
theorem le_cpopOptVal_iff_mem_nonnegCone {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) {f : MvPolynomial σ ℝ} {r : ℝ} :
    r ≤ cpopOptVal G f ↔ f - C r ∈ nonnegCone G := by
  rw [le_cpopOptVal_iff hfeas, mem_nonnegCone_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [map_sub, eval_C, sub_nonneg]

/-- Exact cone-duality reformulation of CPOP: when `hypercubeFeasibleSet G` is nonempty,
`cpopOptVal G f` equals `sup {r : ℝ | f - C r ∈ nonnegCone G}`. -/
theorem cpopOptVal_eq_sSup_nonnegCone {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) (f : MvPolynomial σ ℝ) :
    cpopOptVal G f = sSup {r : ℝ | f - C r ∈ nonnegCone G} := by
  have hmem : cpopOptVal G f ∈ {r : ℝ | f - C r ∈ nonnegCone G} :=
    (le_cpopOptVal_iff_mem_nonnegCone hfeas).mp le_rfl
  have hbdd : BddAbove {r : ℝ | f - C r ∈ nonnegCone G} :=
    ⟨cpopOptVal G f, fun r hr ↦ (le_cpopOptVal_iff_mem_nonnegCone hfeas).mpr hr⟩
  exact le_antisymm (le_csSup hbdd hmem)
    (csSup_le ⟨cpopOptVal G f, hmem⟩ fun r hr ↦ (le_cpopOptVal_iff_mem_nonnegCone hfeas).mpr hr)

end FiniteFeasibleCPOP

section FiniteHypercubeSoS

variable {σ : Type*} [Fintype σ]

/-- Soundness of constrained Boolean hypercube SoS certificates: every polynomial in
`IsConstrainedHypercubeSOS G d` belongs to `nonnegCone G`. -/
theorem isConstrainedHypercubeSOS_mem_nonnegCone {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsConstrainedHypercubeSOS G d f) : f ∈ nonnegCone G :=
  fun _ hx ↦ hf.eval_nonneg hx.1 hx.2

/-- Optimal value `sup {r : ℝ | IsConstrainedHypercubeSOS G d (f - C r)}` of the degree-`d`
constrained Boolean hypercube SoS relaxation. -/
noncomputable def sosOptVal (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) : ℝ :=
  sSup {r : ℝ | IsConstrainedHypercubeSOS G d (f - C r)}

lemma sosOptVal_def (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) :
    sosOptVal G d f = sSup {r : ℝ | IsConstrainedHypercubeSOS G d (f - C r)} :=
  rfl

/-- Every degree-`d` SoS lower-bound certificate `IsConstrainedHypercubeSOS G d (f - C r)` over a
nonempty feasible set satisfies `r ≤ sosOptVal G d f` and `r ≤ cpopOptVal G f`. -/
theorem le_sosOptVal_of_isConstrainedHypercubeSOS {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) {d : ℕ} {f : MvPolynomial σ ℝ} {r : ℝ}
    (hr : IsConstrainedHypercubeSOS G d (f - C r)) : r ≤ sosOptVal G d f := by
  refine le_csSup ⟨cpopOptVal G f, fun s hs ↦ ?_⟩ hr
  exact (le_cpopOptVal_iff_mem_nonnegCone hfeas).mpr (isConstrainedHypercubeSOS_mem_nonnegCone hs)

/-- Weak duality between the degree-`d` SoS program and CPOP: whenever `hypercubeFeasibleSet G` is
nonempty and the degree-`d` SoS program is feasible, `sosOptVal G d f ≤ cpopOptVal G f`. -/
theorem sosOptVal_le_cpopOptVal {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) {d : ℕ} {f : MvPolynomial σ ℝ}
    (hsos : ∃ r : ℝ, IsConstrainedHypercubeSOS G d (f - C r)) :
    sosOptVal G d f ≤ cpopOptVal G f :=
  csSup_le hsos fun _ hr ↦
    (le_cpopOptVal_iff_mem_nonnegCone hfeas).mpr (isConstrainedHypercubeSOS_mem_nonnegCone hr)

/-- Exactness of the degree-`d` SoS hierarchy for minimizing `f` over `hypercubeFeasibleSet G`,
certifying `f - C (cpopOptVal G f)` in `IsConstrainedHypercubeSOS G d`. -/
def IsExactSoS (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) : Prop :=
  IsConstrainedHypercubeSOS G d (f - C (cpopOptVal G f))

lemma isExactSoS_def (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) :
    IsExactSoS G d f = IsConstrainedHypercubeSOS G d (f - C (cpopOptVal G f)) :=
  rfl

@[simp, grind =]
lemma isExactSoS_iff {G : Finset (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsExactSoS G d f ↔ IsConstrainedHypercubeSOS G d (f - C (cpopOptVal G f)) :=
  Iff.rfl

/-- Exactness of the SoS hierarchy is monotone in the hierarchy degree `d`. -/
theorem IsExactSoS.mono {G : Finset (MvPolynomial σ ℝ)} {d₁ d₂ : ℕ} {f : MvPolynomial σ ℝ}
    (hd : d₁ ≤ d₂) (hf : IsExactSoS G d₁ f) : IsExactSoS G d₂ f :=
  (isExactSoS_iff.mp hf).mono Finset.Subset.rfl hd

/-- When `hypercubeFeasibleSet G` is nonempty, `IsExactSoS G d f` implies strong duality
`sosOptVal G d f = cpopOptVal G f`. -/
theorem IsExactSoS.sosOptVal_eq_cpopOptVal {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsExactSoS G d f) (hfeas : (hypercubeFeasibleSet G).Nonempty) :
    sosOptVal G d f = cpopOptVal G f :=
  le_antisymm (sosOptVal_le_cpopOptVal hfeas ⟨cpopOptVal G f, hf⟩)
    (le_sosOptVal_of_isConstrainedHypercubeSOS hfeas hf)

/-- Degree-`|σ|` exactness of the constrained Boolean hypercube SoS hierarchy: when
`hypercubeFeasibleSet G` is nonempty, every `g ∈ G` has total degree at most `2`, and `f` has
total degree at most `2 * (|σ| + 1)`, the degree-`|σ|` SoS program is exact for `f`. -/
theorem isExactSoS_card_of_totalDegree_le_two {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) (hG : ∀ g ∈ G, g.totalDegree ≤ 2)
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * (Fintype.card σ + 1)) :
    IsExactSoS G (Fintype.card σ) f := by
  rw [isExactSoS_iff]
  have hcone : f - C (cpopOptVal G f) ∈ nonnegCone G :=
    (le_cpopOptVal_iff_mem_nonnegCone hfeas).mp le_rfl
  have hdeg : (f - C (cpopOptVal G f)).totalDegree ≤
      2 * constrainedHalfDeg G (Fintype.card σ) := by
    rw [constrainedHalfDeg_eq_add_one_of_totalDegree_le_two hG (Fintype.card σ)]
    exact (totalDegree_sub _ _).trans (max_le hf (by simp))
  exact isConstrainedHypercubeSOS_of_eval_nonneg_of_totalDegree_le_two le_rfl hG hdeg
    fun x hx hxG ↦ hcone x ⟨hx, hxG⟩

/-- The *SoS rank* `inf {d : ℕ | IsExactSoS G d f}` of minimizing `f` over
`hypercubeFeasibleSet G`, i.e. the smallest degree `d` at which `IsExactSoS G d f` holds. -/
noncomputable def sosRank (G : Finset (MvPolynomial σ ℝ)) (f : MvPolynomial σ ℝ) : ℕ :=
  sInf {d : ℕ | IsExactSoS G d f}

lemma sosRank_def (G : Finset (MvPolynomial σ ℝ)) (f : MvPolynomial σ ℝ) :
    sosRank G f = sInf {d : ℕ | IsExactSoS G d f} :=
  rfl

/-- Any exact degree `d` upper-bounds `sosRank G f`. -/
theorem sosRank_le_of_isExactSoS {G : Finset (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hd : IsExactSoS G d f) : sosRank G f ≤ d :=
  Nat.sInf_le hd

/-- Whenever `f` admits an exact SoS certificate at some degree, `IsExactSoS` holds at degree
`sosRank G f`. -/
theorem isExactSoS_sosRank {G : Finset (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ}
    (h : ∃ d : ℕ, IsExactSoS G d f) : IsExactSoS G (sosRank G f) f :=
  Nat.sInf_mem (show {d : ℕ | IsExactSoS G d f}.Nonempty from h)

/-- When `hypercubeFeasibleSet G` is nonempty, all constraints in `G` have total degree at most `2`,
and `f` has total degree at most `2 * (|σ| + 1)`, the SoS rank is at most `|σ|`. -/
theorem sosRank_le_card_of_totalDegree_le_two {G : Finset (MvPolynomial σ ℝ)}
    (hfeas : (hypercubeFeasibleSet G).Nonempty) (hG : ∀ g ∈ G, g.totalDegree ≤ 2)
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * (Fintype.card σ + 1)) :
    sosRank G f ≤ Fintype.card σ :=
  sosRank_le_of_isExactSoS (isExactSoS_card_of_totalDegree_le_two hfeas hG hf)

end FiniteHypercubeSoS

/-! ### 2. Symmetric Polynomials on `{0, 1}^σ` and Exterior Chebyshev Bounds -/

section SymmetricAndChebyshev

variable {σ : Type*} [Fintype σ]

/-- A multivariate polynomial `f : MvPolynomial σ ℝ` is *symmetric on the Boolean hypercube*
`{0, 1}^σ` if there exists a univariate polynomial `p : ℝ[X]` such that
`f(x) = p(∑ i, x_i)` for every binary vector `x ∈ {0, 1}^σ`. -/
def IsHypercubeSymmetric (f : MvPolynomial σ ℝ) : Prop :=
  ∃ p : ℝ[X], ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x → eval x f = p.eval (∑ i : σ, x i)

lemma isHypercubeSymmetric_def (f : MvPolynomial σ ℝ) :
    IsHypercubeSymmetric f =
      (∃ p : ℝ[X], ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x → eval x f = p.eval (∑ i : σ, x i)) :=
  rfl

@[simp, grind =]
lemma isHypercubeSymmetric_iff {f : MvPolynomial σ ℝ} :
    IsHypercubeSymmetric f ↔
      ∃ p : ℝ[X], ∀ x : σ → ℝ, UnitCommitment.IsBinaryVec x → eval x f = p.eval (∑ i : σ, x i) :=
  Iff.rfl

/-- Every univariate polynomial composed with `hammingWeightPoly σ` is symmetric on `{0, 1}^σ`. -/
theorem isHypercubeSymmetric_aeval_hammingWeightPoly (p : ℝ[X]) :
    IsHypercubeSymmetric (Polynomial.aeval (hammingWeightPoly σ) p) :=
  ⟨p, fun x _ ↦ eval_aeval_hammingWeightPoly p x⟩

private noncomputable def canonicalWeightVec (k : ℕ) : σ → ℝ :=
  fun i ↦ if (Fintype.equivFin σ i).1 < k then 1 else 0

private lemma isBinaryVec_canonicalWeightVec (k : ℕ) :
    UnitCommitment.IsBinaryVec (canonicalWeightVec (σ := σ) k) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
    dsimp [canonicalWeightVec]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma sum_canonicalWeightVec {k : ℕ} (hk : k ≤ Fintype.card σ) :
    ∑ i : σ, canonicalWeightVec (σ := σ) k i = (k : ℝ) := by
  have heq : ∑ i : σ, canonicalWeightVec (σ := σ) k i =
      ∑ j : Fin (Fintype.card σ), if j.1 < k then (1 : ℝ) else 0 :=
    Equiv.sum_comp (Fintype.equivFin σ) fun j : Fin (Fintype.card σ) ↦
      if j.1 < k then (1 : ℝ) else 0
  rw [heq, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun j : Fin (Fintype.card σ) ↦ j.1 < k)).card = k := by
    refine (Finset.card_bij (fun (j : Fin (Fintype.card σ)) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans (Finset.card_range k)
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, hmk.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
  rw [hcard]

private noncomputable def natLagrangeBasis (n k : ℕ) : ℝ[X] :=
  ∏ m ∈ (Finset.range (n + 1)).erase k,
    Polynomial.C (((k : ℝ) - (m : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (m : ℝ))

private lemma eval_natLagrangeBasis {n k j : ℕ} (hj : j ∈ Finset.range (n + 1)) :
    (natLagrangeBasis n k).eval (j : ℝ) = if j = k then 1 else 0 := by
  rw [natLagrangeBasis, Polynomial.eval_prod]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmk : (j : ℝ) - (m : ℝ) ≠ 0 := by
      have hne : m ≠ j := (Finset.mem_erase.mp hm).1
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm)
    simp [Polynomial.eval_mul, Polynomial.eval_sub, inv_mul_cancel₀ hmk]
  · simp only [hjk, ↓reduceIte]
    have hmem : j ∈ (Finset.range (n + 1)).erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
    exact Finset.prod_eq_zero hmem (by simp)

/-- A polynomial `f : MvPolynomial σ ℝ` is symmetric on `{0, 1}^σ` if and only if its evaluations
on `{0, 1}^σ` are invariant under all coordinate permutations `π : Equiv.Perm σ`. -/
theorem isHypercubeSymmetric_iff_perm_invariant {f : MvPolynomial σ ℝ} :
    IsHypercubeSymmetric f ↔
      ∀ (π : Equiv.Perm σ) (x : σ → ℝ),
        UnitCommitment.IsBinaryVec x → eval (x ∘ π) f = eval x f := by
  constructor
  · rintro ⟨p, hp⟩ π x hx
    have hxπ : UnitCommitment.IsBinaryVec (x ∘ π) :=
      (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ (UnitCommitment.isBinaryVec_iff x).mp hx (π i)
    rw [hp (x ∘ π) hxπ, hp x hx]
    exact congrArg p.eval (Equiv.sum_comp π x)
  · intro hinv
    classical
    let n : ℕ := Fintype.card σ
    let p : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (eval (canonicalWeightVec (σ := σ) k) f) * natLagrangeBasis n k
    refine ⟨p, fun x hx ↦ ?_⟩
    let j : ℕ := (Finset.univ.filter (fun i : σ ↦ x i = 1)).card
    have hj_le : j ≤ n := Finset.card_filter_le _ _ |>.trans (by simp [n])
    have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
    have hsum_x : ∑ i : σ, x i = (j : ℝ) := by
      have hite : ∑ i : σ, x i = ∑ i : σ, if x i = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1 <;> simp [*]
      rw [hite, Finset.sum_boole]
    have hp_eval : p.eval (j : ℝ) = eval (canonicalWeightVec (σ := σ) j) f := by
      dsimp only [p]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      calc
        ∑ k ∈ Finset.range (n + 1),
            (Polynomial.evalRingHom (j : ℝ))
              (Polynomial.C (eval (canonicalWeightVec (σ := σ) k) f) * natLagrangeBasis n k)
            = ∑ k ∈ Finset.range (n + 1),
                if k = j then eval (canonicalWeightVec (σ := σ) j) f else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                eval_natLagrangeBasis hj_mem]
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [hkj, Ne.symm hkj]
        _ = eval (canonicalWeightVec (σ := σ) j) f := by simp [hj_mem]
    obtain ⟨π, hπ⟩ := exists_perm_of_isBinaryVec_of_sum_eq hx (isBinaryVec_canonicalWeightVec j)
      (hsum_x.trans (sum_canonicalWeightVec hj_le).symm)
    rw [hsum_x, hp_eval, show canonicalWeightVec (σ := σ) j = x ∘ π from funext hπ, hinv π x hx]

/-- Every `Equiv.Perm σ`-invariant multivariate polynomial is symmetric on `{0, 1}^σ`. -/
theorem isHypercubeSymmetric_of_forall_rename_eq {f : MvPolynomial σ ℝ}
    (hf : ∀ π : Equiv.Perm σ, MvPolynomial.rename π f = f) :
    IsHypercubeSymmetric f :=
  isHypercubeSymmetric_iff_perm_invariant.mpr fun π x _ ↦ by
    rw [← eval_rename (⇑π) x f, hf π]

/-- Quantitative exterior growth bounds on `T_d(-1 - c / n)^2` for `1 ≤ n`:
1. On `[0, n]`, `(1 / 4) * (-1 - √(2c / n))^(2d) ≤ T_d(-1 - c / n)^2 ≤ (-1 - 2√(2c / n))^(2d)`.
2. For each `c ≥ 0`, there exists `N ≥ 1` such that for all `m ≥ N` and all `k : ℕ`,
   `T_k(-1 - c / m)^2 ≤ (-1 - √((2c + 1) / m))^(2k)`.
3. For all `c ≥ n`, `T_d(-1 - c / n)^2 ≤ (-1 - 3c / n)^(2d)`. -/
theorem chebyshev_sq_bounds_neg_one_sub_div {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (∀ c ∈ Set.Icc (0 : ℝ) n,
      (1 / 4 : ℝ) * (-1 - Real.sqrt (2 * c / n)) ^ (2 * d) ≤
        (Polynomial.Chebyshev.T ℝ d).eval (-1 - c / n) ^ 2 ∧
      (Polynomial.Chebyshev.T ℝ d).eval (-1 - c / n) ^ 2 ≤
        (-1 - 2 * Real.sqrt (2 * c / n)) ^ (2 * d)) ∧
    (∀ c : ℝ, 0 ≤ c → ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ k : ℕ,
      (Polynomial.Chebyshev.T ℝ k).eval (-1 - c / m) ^ 2 ≤
        (-1 - Real.sqrt ((2 * c + 1) / m)) ^ (2 * k)) ∧
    (∀ c : ℝ, (n : ℝ) ≤ c →
      (Polynomial.Chebyshev.T ℝ d).eval (-1 - c / n) ^ 2 ≤
        (-1 - 3 * c / n) ^ (2 * d)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun c hc ↦ ⟨Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_ge hc.1 hn_pos,
      Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le hc.1 hc.2 hn_pos⟩,
    fun c hc ↦ ?_,
    fun c hnc ↦ Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le_of_le hn_pos hnc⟩
  refine ⟨max 1 (Nat.ceil (16 * c ^ 2 * (2 * c + 1))), le_max_left _ _, fun m hm k ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hceil : 16 * c ^ 2 * (2 * c + 1) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  exact Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le_tight hc hm_pos hceil

end SymmetricAndChebyshev

/-! ### 3. Symmetric Quadratic Functions (SQFs) and Closer-Roots Reduction -/

section SQF

/-- The univariate quadratic `(X - k) * (X - (k - 1))` with roots at `k - 1` and `k`. -/
noncomputable def sqfUniPoly (k : ℝ) : ℝ[X] :=
  (Polynomial.X - Polynomial.C k) * (Polynomial.X - Polynomial.C (k - 1))

lemma sqfUniPoly_def (k : ℝ) :
    sqfUniPoly k = (Polynomial.X - Polynomial.C k) * (Polynomial.X - Polynomial.C (k - 1)) :=
  rfl

@[simp, grind =]
lemma eval_sqfUniPoly (k y : ℝ) : (sqfUniPoly k).eval y = (y - k) * (y - (k - 1)) := by
  simp [sqfUniPoly_def]

/-- `sqfUniPoly k` has degree `2` for every `k : ℝ`. -/
theorem natDegree_sqfUniPoly (k : ℝ) : (sqfUniPoly k).natDegree = 2 := by
  rw [sqfUniPoly_def,
    Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero k) (Polynomial.X_sub_C_ne_zero (k - 1)),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

/-- The multivariate Symmetric Quadratic Function `q_k(x) = (|x| - k)(|x| - (k - 1))` on
`MvPolynomial σ ℝ`, obtained by substituting `hammingWeightPoly σ` into `sqfUniPoly k`. -/
noncomputable def sqfPoly (σ : Type*) [Fintype σ] (k : ℝ) : MvPolynomial σ ℝ :=
  Polynomial.aeval (hammingWeightPoly σ) (sqfUniPoly k)

lemma sqfPoly_def (σ : Type*) [Fintype σ] (k : ℝ) :
    sqfPoly σ k = Polynomial.aeval (hammingWeightPoly σ) (sqfUniPoly k) :=
  rfl

@[simp, grind =]
lemma eval_sqfPoly {σ : Type*} [Fintype σ] (k : ℝ) (x : σ → ℝ) :
    eval x (sqfPoly σ k) = ((∑ i : σ, x i) - k) * ((∑ i : σ, x i) - (k - 1)) := by
  rw [sqfPoly_def, eval_aeval_hammingWeightPoly, eval_sqfUniPoly]

/-- Explicit factored expansion of `sqfPoly σ k` in terms of `hammingWeightPoly σ`. -/
theorem sqfPoly_eq_mul (σ : Type*) [Fintype σ] (k : ℝ) :
    sqfPoly σ k = (hammingWeightPoly σ - C k) * (hammingWeightPoly σ - C (k - 1)) := by
  simp [sqfPoly_def, sqfUniPoly_def, algebraMap_eq]

/-- `sqfPoly σ k` has total degree at most `2`. -/
theorem totalDegree_sqfPoly_le (σ : Type*) [Fintype σ] (k : ℝ) :
    (sqfPoly σ k).totalDegree ≤ 2 :=
  (totalDegree_aeval_hammingWeightPoly_le (sqfUniPoly k)).trans_eq (natDegree_sqfUniPoly k)

/-- `sqfPoly` is invariant under variable bijections `e : σ ≃ τ`. -/
theorem rename_sqfPoly {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (k : ℝ) :
    MvPolynomial.rename e (sqfPoly σ k) = sqfPoly τ k :=
  rename_aeval_hammingWeightPoly e (sqfUniPoly k)

/-- `sqfPoly σ k` is symmetric on `{0, 1}^σ`. -/
theorem isHypercubeSymmetric_sqfPoly (σ : Type*) [Fintype σ] (k : ℝ) :
    IsHypercubeSymmetric (sqfPoly σ k) :=
  isHypercubeSymmetric_aeval_hammingWeightPoly (sqfUniPoly k)

/-- **Closer-roots reduction for SQFs**: if `sqfPoly σ k` belongs to `IsHypercubeIdealSOS d`, then
for any roots `a, b ∈ [k - 1, k]`, the symmetric quadratic `(|x| - a)(|x| - b)` also belongs to
`IsHypercubeIdealSOS d`. -/
theorem isHypercubeIdealSOS_roots_in_interval_of_sqfPoly {σ : Type*} [Fintype σ] {k a b : ℝ}
    (ha₁ : k - 1 ≤ a) (ha₂ : a ≤ k) (hb₁ : k - 1 ≤ b) (hb₂ : b ≤ k) {d : ℕ}
    (hk : IsHypercubeIdealSOS d (sqfPoly σ k)) :
    IsHypercubeIdealSOS d
      (Polynomial.aeval (hammingWeightPoly σ)
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))) := by
  let w : MvPolynomial σ ℝ := hammingWeightPoly σ
  have hid : Polynomial.aeval w
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) =
      ((k - a) * (k - b)) • (w - C (k - 1)) ^ 2 +
        ((a - (k - 1)) * (b - (k - 1))) • (w - C k) ^ 2 +
        ((k - a) * (b - (k - 1)) + (k - b) * (a - (k - 1))) • sqfPoly σ k := by
    rw [sqfPoly_eq_mul]
    simp only [w, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
      smul_eq_C_mul, map_add, map_one]
    ring
  have hlin_deg : ∀ c : ℝ, (w - C c).totalDegree ≤ d + 1 := fun c ↦
    (totalDegree_sub _ _).trans
      (max_le ((totalDegree_hammingWeightPoly_le σ).trans (Nat.le_add_left 1 d)) (by simp))
  have hs₁ : IsHypercubeIdealSOS d (((k - a) * (k - b)) • (w - C (k - 1)) ^ 2) :=
    (isHypercubeIdealSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_sq (hlin_deg (k - 1)))).smul
      (mul_nonneg (sub_nonneg.mpr ha₂) (sub_nonneg.mpr hb₂))
  have hs₂ : IsHypercubeIdealSOS d (((a - (k - 1)) * (b - (k - 1))) • (w - C k) ^ 2) :=
    (isHypercubeIdealSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_sq (hlin_deg k))).smul
      (mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb₁))
  have hs₃ : IsHypercubeIdealSOS d
      (((k - a) * (b - (k - 1)) + (k - b) * (a - (k - 1))) • sqfPoly σ k) :=
    hk.smul (add_nonneg (mul_nonneg (sub_nonneg.mpr ha₂) (sub_nonneg.mpr hb₁))
      (mul_nonneg (sub_nonneg.mpr hb₂) (sub_nonneg.mpr ha₁)))
  rw [hid]
  exact (hs₁.add hs₂).add hs₃

/-- The unit-interval SQF `sqfPoly σ 1 = (|x| - 1) * |x|` admits a degree-`1` certificate in
`IsHypercubeIdealSOS 1`. -/
theorem isHypercubeIdealSOS_sqfPoly_one (σ : Type*) [Fintype σ] :
    IsHypercubeIdealSOS 1 (sqfPoly σ 1) := by
  have hff := isHypercubeIdealSOS_fallingFactorial_hammingWeight σ 2
  have heq : ∏ i ∈ Finset.range 2, (Polynomial.X - Polynomial.C (i : ℝ)) = sqfUniPoly 1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, sqfUniPoly_def]
    simp only [Nat.cast_zero, Nat.cast_one, sub_self]
    ring
  simpa only [Nat.add_sub_cancel, heq, sqfPoly_def] using hff

/-- Any symmetric quadratic `(|x| - a)(|x| - b)` with roots `a, b ∈ [0, 1]` admits a degree-`1`
certificate in `IsHypercubeIdealSOS 1`. -/
theorem isHypercubeIdealSOS_roots_in_zero_one {σ : Type*} [Fintype σ] {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsHypercubeIdealSOS 1
      (Polynomial.aeval (hammingWeightPoly σ)
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))) :=
  isHypercubeIdealSOS_roots_in_interval_of_sqfPoly (by linarith [ha.1]) ha.2 (by linarith [hb.1])
    hb.2 (isHypercubeIdealSOS_sqfPoly_one σ)

end SQF

/-! ### 4. Min Knapsack (MK) and Set Cover (SC) Problem Formulations -/

section MinKnapsack

/-- The Min Knapsack linear constraint polynomial `(∑ i : σ, X i) - 1 / P`. -/
noncomputable def mkConstraintPoly (σ : Type*) [Fintype σ] (P : ℝ) : MvPolynomial σ ℝ :=
  hammingWeightPoly σ - C (1 / P)

lemma mkConstraintPoly_def (σ : Type*) [Fintype σ] (P : ℝ) :
    mkConstraintPoly σ P = hammingWeightPoly σ - C (1 / P) :=
  rfl

@[simp, grind =]
lemma eval_mkConstraintPoly {σ : Type*} [Fintype σ] (P : ℝ) (x : σ → ℝ) :
    eval x (mkConstraintPoly σ P) = (∑ i : σ, x i) - 1 / P := by
  simp [mkConstraintPoly_def]

/-- `mkConstraintPoly σ P` has total degree at most `1`. -/
theorem totalDegree_mkConstraintPoly_le (σ : Type*) [Fintype σ] (P : ℝ) :
    (mkConstraintPoly σ P).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_hammingWeightPoly_le σ) (by simp))

/-- `mkConstraintPoly` is invariant under variable bijections `e : σ ≃ τ`. -/
theorem rename_mkConstraintPoly {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (P : ℝ) :
    MvPolynomial.rename e (mkConstraintPoly σ P) = mkConstraintPoly τ P := by
  simp [mkConstraintPoly_def, rename_hammingWeightPoly]

/-- The singleton constraint set `{mkConstraintPoly σ P}` of the Min Knapsack instance. -/
noncomputable def mkConstraints (σ : Type*) [Fintype σ] (P : ℝ) : Finset (MvPolynomial σ ℝ) :=
  {mkConstraintPoly σ P}

lemma mkConstraints_def (σ : Type*) [Fintype σ] (P : ℝ) :
    mkConstraints σ P = {mkConstraintPoly σ P} :=
  rfl

@[simp, grind =]
lemma mem_mkConstraints_iff {σ : Type*} [Fintype σ] {P : ℝ} {g : MvPolynomial σ ℝ} :
    g ∈ mkConstraints σ P ↔ g = mkConstraintPoly σ P :=
  Finset.mem_singleton

/-- `mkConstraints σ P` is closed under all coordinate permutations `π : Equiv.Perm σ`. -/
theorem perm_invariant_mkConstraints (σ : Type*) [Fintype σ] (P : ℝ) (π : Equiv.Perm σ)
    {g : MvPolynomial σ ℝ} (hg : g ∈ mkConstraints σ P) :
    MvPolynomial.rename π g ∈ mkConstraints σ P := by
  rw [mem_mkConstraints_iff] at hg ⊢
  rw [hg, rename_mkConstraintPoly]

/-- Over a nonempty finite index type `σ` with `1 < P`, the Min Knapsack feasible set is
nonempty. -/
theorem nonempty_hypercubeFeasibleSet_mkConstraints {σ : Type*} [Fintype σ] [Nonempty σ] {P : ℝ}
    (hP : 1 < P) : (hypercubeFeasibleSet (mkConstraints σ P)).Nonempty := by
  have h1 : 1 ≤ Fintype.card σ := Fintype.card_pos
  refine ⟨canonicalWeightVec (σ := σ) 1, isBinaryVec_canonicalWeightVec 1, fun g hg ↦ ?_⟩
  rw [mem_mkConstraints_iff.mp hg, eval_mkConstraintPoly, sum_canonicalWeightVec h1, Nat.cast_one]
  have hdiv : 1 / P < 1 := (div_lt_one (zero_lt_one.trans hP)).mpr hP
  linarith

/-- Over a nonempty finite index type `σ` with `1 < P`, the CPOP optimal value of Min Knapsack is
`1`. -/
theorem cpopOptVal_mkConstraints {σ : Type*} [Fintype σ] [Nonempty σ] {P : ℝ} (hP : 1 < P) :
    cpopOptVal (mkConstraints σ P) (hammingWeightPoly σ) = 1 := by
  have hfeas := nonempty_hypercubeFeasibleSet_mkConstraints (σ := σ) hP
  refine le_antisymm ?_ ((le_cpopOptVal_iff hfeas).mpr fun x hx ↦ ?_)
  · have h1 : 1 ≤ Fintype.card σ := Fintype.card_pos
    have hmem : canonicalWeightVec (σ := σ) 1 ∈ hypercubeFeasibleSet (mkConstraints σ P) := by
      refine ⟨isBinaryVec_canonicalWeightVec 1, fun g hg ↦ ?_⟩
      rw [mem_mkConstraints_iff.mp hg, eval_mkConstraintPoly, sum_canonicalWeightVec h1,
        Nat.cast_one]
      have hdiv : 1 / P < 1 := (div_lt_one (zero_lt_one.trans hP)).mpr hP
      linarith
    simpa [sum_canonicalWeightVec h1] using cpopOptVal_le_eval (f := hammingWeightPoly σ) hmem
  · rw [eval_hammingWeightPoly]
    have hcon := hx.2 (mkConstraintPoly σ P) (mem_mkConstraints_iff.mpr rfl)
    rw [eval_mkConstraintPoly] at hcon
    have hpos : 0 < ∑ i : σ, x i := by
      have : 0 < 1 / P := div_pos zero_lt_one (zero_lt_one.trans hP)
      linarith
    have hex : ∃ i₀ : σ, x i₀ = 1 := by
      by_contra hall
      push Not at hall
      have h0 : ∀ i : σ, x i = 0 := fun i ↦
        ((UnitCommitment.isBinaryVec_iff x).mp hx.1 i).resolve_right (hall i)
      simp [h0] at hpos
    obtain ⟨i₀, hi₀⟩ := hex
    calc
      (1 : ℝ) = x i₀ := hi₀.symm
      _ ≤ ∑ i : σ, x i :=
        Finset.single_le_sum (fun i _ ↦ hx.1.nonneg i) (Finset.mem_univ i₀)

/-- Over a nonempty finite index type `σ` with `1 < P`, `IsExactSoS` for Min Knapsack at degree `d`
is equivalent to certifying `hammingWeightPoly σ - 1` in
`IsConstrainedHypercubeSOS (mkConstraints σ P) d`. -/
theorem isExactSoS_mk_iff {σ : Type*} [Fintype σ] [Nonempty σ] {P : ℝ} (hP : 1 < P) (d : ℕ) :
    IsExactSoS (mkConstraints σ P) d (hammingWeightPoly σ) ↔
      IsConstrainedHypercubeSOS (mkConstraints σ P) d (hammingWeightPoly σ - 1) := by
  rw [isExactSoS_iff, cpopOptVal_mkConstraints hP, map_one]

/-- Over a nonempty finite index type `σ` with `1 < P`, the SoS rank of Min Knapsack is at most
`|σ|`. -/
theorem sosRank_mk_le_card {σ : Type*} [Fintype σ] [Nonempty σ] {P : ℝ} (hP : 1 < P) :
    sosRank (mkConstraints σ P) (hammingWeightPoly σ) ≤ Fintype.card σ :=
  sosRank_le_card_of_totalDegree_le_two (nonempty_hypercubeFeasibleSet_mkConstraints hP)
    (fun g hg ↦ by
      rw [mem_mkConstraints_iff.mp hg]
      exact (totalDegree_mkConstraintPoly_le σ P).trans (by omega))
    ((totalDegree_hammingWeightPoly_le σ).trans (by omega))

end MinKnapsack

section SetCover

/-- The `j`-th Set Cover linear constraint polynomial `(∑ i : σ, X i) - X j - 1`. -/
noncomputable def scConstraintPoly (σ : Type*) [Fintype σ] (j : σ) : MvPolynomial σ ℝ :=
  hammingWeightPoly σ - X j - 1

lemma scConstraintPoly_def (σ : Type*) [Fintype σ] (j : σ) :
    scConstraintPoly σ j = hammingWeightPoly σ - X j - 1 :=
  rfl

@[simp, grind =]
lemma eval_scConstraintPoly {σ : Type*} [Fintype σ] (j : σ) (x : σ → ℝ) :
    eval x (scConstraintPoly σ j) = (∑ i : σ, x i) - x j - 1 := by
  simp [scConstraintPoly_def]

/-- Under `[DecidableEq σ]`, evaluating `scConstraintPoly σ j` at `x` equals
`(∑ i ∈ Finset.univ.erase j, x i) - 1`. -/
theorem eval_scConstraintPoly_eq_sum_erase {σ : Type*} [Fintype σ] [DecidableEq σ] (j : σ)
    (x : σ → ℝ) :
    eval x (scConstraintPoly σ j) = (∑ i ∈ Finset.univ.erase j, x i) - 1 := by
  rw [eval_scConstraintPoly]
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
  linarith

/-- `scConstraintPoly σ j` has total degree at most `1`. -/
theorem totalDegree_scConstraintPoly_le (σ : Type*) [Fintype σ] (j : σ) :
    (scConstraintPoly σ j).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans
    (max_le (totalDegree_hammingWeightPoly_le σ) (by simp [totalDegree_X]))) (by simp))

/-- Variable bijection covariance of `scConstraintPoly`. -/
theorem rename_scConstraintPoly {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (j : σ) :
    MvPolynomial.rename e (scConstraintPoly σ j) = scConstraintPoly τ (e j) := by
  simp [scConstraintPoly_def, rename_hammingWeightPoly]

/-- `scConstraintPoly σ : σ → MvPolynomial σ ℝ` is injective. -/
theorem scConstraintPoly_injective (σ : Type*) [Fintype σ] :
    Function.Injective (scConstraintPoly σ) := by
  classical
  intro j₁ j₂ h
  have hev := congrArg (eval (fun i : σ ↦ if i = j₁ then (1 : ℝ) else 0)) h
  simp only [eval_scConstraintPoly] at hev
  by_cases hj : j₂ = j₁
  · exact hj.symm
  · simp [hj] at hev

/-- The finite family `{scConstraintPoly σ j | j : σ}` of Set Cover linear constraints, defined
without requiring `[DecidableEq σ]` in its signature. -/
noncomputable def scConstraints (σ : Type*) [Fintype σ] : Finset (MvPolynomial σ ℝ) :=
  @Finset.image _ _ (Classical.decEq _) (scConstraintPoly σ) Finset.univ

lemma scConstraints_def (σ : Type*) [Fintype σ] :
    scConstraints σ = @Finset.image _ _ (Classical.decEq _) (scConstraintPoly σ) Finset.univ :=
  rfl

@[simp, grind =]
lemma mem_scConstraints_iff {σ : Type*} [Fintype σ] {g : MvPolynomial σ ℝ} :
    g ∈ scConstraints σ ↔ ∃ j : σ, scConstraintPoly σ j = g := by
  let _ : DecidableEq (MvPolynomial σ ℝ) := Classical.decEq _
  change g ∈ Finset.univ.image (scConstraintPoly σ) ↔ _
  simp

/-- Summing a function `F` over `scConstraints σ` equals summing `F (scConstraintPoly σ j)` over
`j : σ`. -/
theorem sum_scConstraints {σ α : Type*} [Fintype σ] [AddCommMonoid α]
    (F : MvPolynomial σ ℝ → α) :
    ∑ g ∈ scConstraints σ, F g = ∑ j : σ, F (scConstraintPoly σ j) := by
  let _ : DecidableEq (MvPolynomial σ ℝ) := Classical.decEq _
  change ∑ g ∈ Finset.univ.image (scConstraintPoly σ), F g = _
  exact Finset.sum_image fun _ _ _ _ h ↦ scConstraintPoly_injective σ h

/-- `scConstraints σ` is closed under all coordinate permutations `π : Equiv.Perm σ`. -/
theorem perm_invariant_scConstraints (σ : Type*) [Fintype σ] (π : Equiv.Perm σ)
    {g : MvPolynomial σ ℝ} (hg : g ∈ scConstraints σ) :
    MvPolynomial.rename π g ∈ scConstraints σ := by
  obtain ⟨j, rfl⟩ := mem_scConstraints_iff.mp hg
  exact mem_scConstraints_iff.mpr ⟨π j, (rename_scConstraintPoly π j).symm⟩

/-- When `2 ≤ |σ|`, the Set Cover feasible set is nonempty. -/
theorem nonempty_hypercubeFeasibleSet_scConstraints {σ : Type*} [Fintype σ]
    (hcard : 2 ≤ Fintype.card σ) : (hypercubeFeasibleSet (scConstraints σ)).Nonempty := by
  refine ⟨1, UnitCommitment.isBinaryVec_one, fun g hg ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_scConstraints_iff.mp hg
  rw [eval_scConstraintPoly]
  have hn : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- When `2 ≤ |σ|`, the CPOP optimal value of Set Cover is `2`. -/
theorem cpopOptVal_scConstraints {σ : Type*} [Fintype σ] (hcard : 2 ≤ Fintype.card σ) :
    cpopOptVal (scConstraints σ) (hammingWeightPoly σ) = 2 := by
  have hfeas := nonempty_hypercubeFeasibleSet_scConstraints hcard
  refine le_antisymm ?_ ((le_cpopOptVal_iff hfeas).mpr fun x hx ↦ ?_)
  · have hmem : canonicalWeightVec (σ := σ) 2 ∈ hypercubeFeasibleSet (scConstraints σ) := by
      refine ⟨isBinaryVec_canonicalWeightVec 2, fun g hg ↦ ?_⟩
      obtain ⟨j, rfl⟩ := mem_scConstraints_iff.mp hg
      rw [eval_scConstraintPoly, sum_canonicalWeightVec hcard, Nat.cast_ofNat]
      linarith [(isBinaryVec_canonicalWeightVec (σ := σ) 2).le_one j]
    simpa [sum_canonicalWeightVec hcard] using cpopOptVal_le_eval (f := hammingWeightPoly σ) hmem
  · rw [eval_hammingWeightPoly]
    classical
    let k : ℕ := (Finset.univ.filter (fun i : σ ↦ x i = 1)).card
    have hsum_k : ∑ i : σ, x i = (k : ℝ) := by
      have hite : ∑ i : σ, x i = ∑ i : σ, if x i = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rcases (UnitCommitment.isBinaryVec_iff x).mp hx.1 i with h0 | h1 <;> simp [*]
      rw [hite, Finset.sum_boole]
    rw [hsum_k]
    by_contra hlt
    have hk_lt : k < 2 := by
      have hlt' : (k : ℝ) < 2 := not_le.mp hlt
      exact_mod_cast hlt'
    rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
    · have hne : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨j₀⟩ := hne
      have hx0 : x j₀ = 0 := by
        have hemp : Finset.univ.filter (fun i : σ ↦ x i = 1) = ∅ := Finset.card_eq_zero.mp hk0
        have hnot : j₀ ∉ Finset.univ.filter (fun i : σ ↦ x i = 1) := by simp [hemp]
        exact ((UnitCommitment.isBinaryVec_iff x).mp hx.1 j₀).resolve_right (by simpa using hnot)
      have hcon := hx.2 (scConstraintPoly σ j₀) (mem_scConstraints_iff.mpr ⟨j₀, rfl⟩)
      rw [eval_scConstraintPoly, hsum_k, hk0, hx0] at hcon
      norm_num at hcon
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < k)
      have hxj₀ : x j₀ = 1 := (Finset.mem_filter.mp hj₀).2
      have hcon := hx.2 (scConstraintPoly σ j₀) (mem_scConstraints_iff.mpr ⟨j₀, rfl⟩)
      rw [eval_scConstraintPoly, hsum_k, hk1, hxj₀] at hcon
      norm_num at hcon

/-- When `2 ≤ |σ|`, `IsExactSoS` for Set Cover at degree `d` is equivalent to certifying
`hammingWeightPoly σ - 2` in `IsConstrainedHypercubeSOS (scConstraints σ) d`. -/
theorem isExactSoS_sc_iff {σ : Type*} [Fintype σ] (hcard : 2 ≤ Fintype.card σ) (d : ℕ) :
    IsExactSoS (scConstraints σ) d (hammingWeightPoly σ) ↔
      IsConstrainedHypercubeSOS (scConstraints σ) d (hammingWeightPoly σ - 2) := by
  rw [isExactSoS_iff, cpopOptVal_scConstraints hcard, map_ofNat]

/-- When `2 ≤ |σ|`, the SoS rank of Set Cover is at most `|σ|`. -/
theorem sosRank_sc_le_card {σ : Type*} [Fintype σ] (hcard : 2 ≤ Fintype.card σ) :
    sosRank (scConstraints σ) (hammingWeightPoly σ) ≤ Fintype.card σ :=
  sosRank_le_card_of_totalDegree_le_two (nonempty_hypercubeFeasibleSet_scConstraints hcard)
    (fun g hg ↦ by
      obtain ⟨j, rfl⟩ := mem_scConstraints_iff.mp hg
      exact (totalDegree_scConstraintPoly_le σ j).trans (by omega))
    ((totalDegree_hammingWeightPoly_le σ).trans (by omega))

/-- When `|σ| = 1`, the Set Cover feasible set is empty because `∑_{i ≠ j} x_i = 0 < 1`. -/
theorem hypercubeFeasibleSet_scConstraints_eq_empty {σ : Type*} [Fintype σ]
    (hcard : Fintype.card σ = 1) : hypercubeFeasibleSet (scConstraints σ) = ∅ := by
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hcard
  ext x
  simp only [mem_hypercubeFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hcon
  have hsub : Finset.univ = ({j₀} : Finset σ) := by
    ext i; simp [hj₀ i]
  have h0 := hcon (scConstraintPoly σ j₀) (mem_scConstraints_iff.mpr ⟨j₀, rfl⟩)
  rw [eval_scConstraintPoly, hsub, Finset.sum_singleton] at h0
  linarith

end SetCover

/-! ### 5. Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Positive `Fin 2` witness: `X 0 + X 1` is symmetric on `{0, 1}^(Fin 2)`. -/
theorem isHypercubeSymmetric_X_zero_add_X_one_fin_two :
    IsHypercubeSymmetric (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ) := by
  have heq : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℝ) =
      Polynomial.aeval (hammingWeightPoly (Fin 2)) (Polynomial.X : ℝ[X]) := by
    simp [hammingWeightPoly_def, Fin.sum_univ_two]
  rw [heq]
  exact isHypercubeSymmetric_aeval_hammingWeightPoly (Polynomial.X : ℝ[X])

/-- Negative `Fin 2` witness: `X 0` is not symmetric on `{0, 1}^(Fin 2)`. -/
theorem not_isHypercubeSymmetric_X_zero_fin_two :
    ¬ IsHypercubeSymmetric (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) := by
  rintro ⟨p, hp⟩
  have hb₁ : UnitCommitment.IsBinaryVec (![(1 : ℝ), 0]) := (UnitCommitment.isBinaryVec_iff _).mpr
    fun i ↦ by fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hb₂ : UnitCommitment.IsBinaryVec (![(0 : ℝ), 1]) := (UnitCommitment.isBinaryVec_iff _).mpr
    fun i ↦ by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h₁ := hp ![(1 : ℝ), 0] hb₁
  have h₂ := hp ![(0 : ℝ), 1] hb₂
  simp only [eval_X, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one, add_zero,
    zero_add] at h₁ h₂
  linarith

/-- Exact `Fin 2` SoS rank computation:
`sosRank (scConstraints (Fin 2)) (hammingWeightPoly (Fin 2)) = 0`. -/
theorem sosRank_scConstraints_fin_two :
    sosRank (scConstraints (Fin 2)) (hammingWeightPoly (Fin 2)) = 0 := by
  refine Nat.eq_zero_of_le_zero (sosRank_le_of_isExactSoS ?_)
  rw [isExactSoS_sc_iff (by decide : 2 ≤ Fintype.card (Fin 2)) 0]
  have heq : hammingWeightPoly (Fin 2) - 2 =
      scConstraintPoly (Fin 2) 0 + scConstraintPoly (Fin 2) 1 := by
    simp only [scConstraintPoly_def, hammingWeightPoly_def, Fin.sum_univ_two]
    ring
  rw [heq]
  exact (isConstrainedHypercubeSOS_of_mem 0 (mem_scConstraints_iff.mpr ⟨0, rfl⟩)).add
    (isConstrainedHypercubeSOS_of_mem 0 (mem_scConstraints_iff.mpr ⟨1, rfl⟩))

/-- Exact `Fin 2` SoS rank computation: `sqfPoly (Fin 2) 1 = |x|(|x| - 1)` has unconstrained
SoS rank `sosRank ∅ (sqfPoly (Fin 2) 1) = 1`. -/
theorem sosRank_empty_sqfPoly_one_fin_two :
    sosRank (∅ : Finset (MvPolynomial (Fin 2) ℝ)) (sqfPoly (Fin 2) 1) = 1 := by
  have hfeas : (hypercubeFeasibleSet (∅ : Finset (MvPolynomial (Fin 2) ℝ))).Nonempty :=
    ⟨0, UnitCommitment.isBinaryVec_zero, fun _ hg ↦ False.elim (by simp at hg)⟩
  have hopt : cpopOptVal (∅ : Finset (MvPolynomial (Fin 2) ℝ)) (sqfPoly (Fin 2) 1) = 0 := by
    refine le_antisymm ?_ ((le_cpopOptVal_iff hfeas).mpr fun x hx ↦
      (isHypercubeIdealSOS_sqfPoly_one (Fin 2)).eval_nonneg hx.1)
    have hmem : (0 : Fin 2 → ℝ) ∈ hypercubeFeasibleSet (∅ : Finset (MvPolynomial (Fin 2) ℝ)) :=
      ⟨UnitCommitment.isBinaryVec_zero, fun _ hg ↦ False.elim (by simp at hg)⟩
    have hle := cpopOptVal_le_eval (f := sqfPoly (Fin 2) 1) hmem
    rw [eval_sqfPoly] at hle
    simpa using hle
  have hex1 : IsExactSoS (∅ : Finset (MvPolynomial (Fin 2) ℝ)) 1 (sqfPoly (Fin 2) 1) := by
    rw [isExactSoS_iff, hopt, map_zero, sub_zero,
      ← isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty]
    exact isHypercubeIdealSOS_sqfPoly_one (Fin 2)
  have hnot0 : ¬ IsExactSoS (∅ : Finset (MvPolynomial (Fin 2) ℝ)) 0 (sqfPoly (Fin 2) 1) := by
    rw [isExactSoS_iff, hopt, map_zero, sub_zero,
      ← isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty, isHypercubeIdealSOS_iff]
    rintro ⟨s₀, r, hs₀, hr, heq⟩
    have hrC : ∀ i : Fin 2, r i = C ((r i).coeff 0) := fun i ↦
      totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by simpa using hr i))
    rw [Fin.sum_univ_two, hrC 0, hrC 1] at heq
    have hev₁ := congrArg (eval ![(0 : ℝ), 1 / 2]) heq
    have hev₂ := congrArg (eval ![(1 : ℝ), -1]) heq
    have hs₁ := hs₀.eval_nonneg ![(0 : ℝ), 1 / 2]
    have hs₂ := hs₀.eval_nonneg ![(1 : ℝ), -1]
    simp only [eval_sqfPoly, Fin.sum_univ_two, map_add, map_mul, map_sub, map_pow, eval_X,
      eval_C, Matrix.cons_val_zero, Matrix.cons_val_one] at hev₁ hev₂
    linarith
  have hle1 : sosRank (∅ : Finset (MvPolynomial (Fin 2) ℝ)) (sqfPoly (Fin 2) 1) ≤ 1 :=
    sosRank_le_of_isExactSoS hex1
  have hne0 : sosRank (∅ : Finset (MvPolynomial (Fin 2) ℝ)) (sqfPoly (Fin 2) 1) ≠ 0 := fun h0 ↦
    hnot0 (h0 ▸ isExactSoS_sosRank ⟨1, hex1⟩)
  omega

end Witnesses

end Papers.arxiv_2107_04100
