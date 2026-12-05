module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demi Allen, Baowei Wang, "A note on
   weighted simultaneous Diophantine approximation on manifolds", arXiv:2103.06822
   (arXiv:2103.06822v1), https://arxiv.org/abs/2103.06822, DOI:
   https://doi.org/10.5802/jtnb.1263. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2103_06822.WeightedApproximation

import Papers.arxiv_2103_06822.DirichletManifolds

/-!
# Resonant $\limsup$ Sets and Taylor Containment on Monge Manifolds

This module formalizes under standard Lean axioms the resonant $\limsup$ constructions, full
Lebesgue measure statements, orthogonal projection dimension invariance, and Taylor manifold
containment estimates preparing the Mass Transference Principle for rectangles in Demi Allen and
Baowei Wang, *A note on weighted simultaneous Diophantine approximation on manifolds*
(`arXiv:2103.06822v1`).

Given an open domain $U \subseteq \mathbb{R}^d$ ($d \ge 1$), a $C^2$ map $f : U \to \mathbb{R}^m$
defining the Monge manifold $\mathcal{M} = \{(x, f(x)) : x \in U\} \subseteq \mathbb{R}^{d+m}$, and
weight exponents $\tau \in \mathbb{R}_{>0}^{d+m}$, we establish:

1. **Distance to the nearest integer**:
   - `Papers.«arxiv-2103.06822».intDist`, measuring $\|y\| = |y - \mathrm{round}(y)|$, and its
     characterization `Papers.«arxiv-2103.06822».intDist_lt_iff_exists_int` via integer
     approximants.
2. **Resonant rational denominators, coordinate boxes, and $\limsup$ sets**:
   - The resonant denominator set `Papers.«arxiv-2103.06822».manifoldResonantSet`
     ($\mathcal{N}(f, \tau)$), coordinate boxes `Papers.«arxiv-2103.06822».resonantBox`
     ($B_{(p, q)}(c)$), general resonant $\limsup$ sets
     `Papers.«arxiv-2103.06822».manifoldResonantApproxSet` (together with Borel measurability
     `Papers.«arxiv-2103.06822».measurableSet_manifoldResonantApproxSet`), and the base and lifted
     $\limsup$ sets `Papers.«arxiv-2103.06822».manifoldBaseLimsup` ($W$) and
     `Papers.«arxiv-2103.06822».manifoldLiftedLimsup` ($W'$).
3. **Full Lebesgue measure from weighted Dirichlet approximation**:
   - Membership of every $x \in U \setminus \mathbb{Q}^d$ in the resonant $\limsup$ set at scale
     $c = 4^{m/d}$ (`Papers.«arxiv-2103.06822».irrational_mem_manifoldResonantApproxSet`), null
     measure of the complement in $U$
     (`Papers.«arxiv-2103.06822».volume_sdiff_manifoldResonantApproxSet_eq_zero`), and full
     Lebesgue measure $\lambda_d(\limsup B_{(p,q)}(4^{m/d})) = \lambda_d(U)$
     (`Papers.«arxiv-2103.06822».volume_manifoldResonantApproxSet_eq`).
4. **Orthogonal projection and Hausdorff dimension preservation**:
   - Exact projection recovery $\pi_d(W') = W$
     (`Papers.«arxiv-2103.06822».image_mongeProj_manifoldLiftedLimsup`) and Hausdorff dimension
     equality $\dim_{\mathrm{H}} W = \dim_{\mathrm{H}} W'$
     (`Papers.«arxiv-2103.06822».dimH_manifoldBaseLimsup_eq_dimH_manifoldLiftedLimsup`).
5. **Manifold containment via second-order Taylor expansion**:
   - Both the global bounded-derivative inclusion $W' \subseteq W_{d+m}(\tau) \cap \mathcal{M}$
     (`Papers.«arxiv-2103.06822».manifoldLiftedLimsup_subset_inter_of_deriv_bounds`) and the
     localized compact-convex inclusion producing $c' > 0$ with
     $\{(x, f(x)) : x \in I \cap W\} \subseteq W_{d+m}(\tau) \cap \mathcal{M}$ for any compact
     convex $I \subseteq U$
     (`Papers.«arxiv-2103.06822».exists_pos_image_inter_manifoldBaseLimsup_subset`).

## Main declarations

- `Papers.«arxiv-2103.06822».intDist`, `Papers.«arxiv-2103.06822».intDist_nonneg`,
  `Papers.«arxiv-2103.06822».intDist_lt_iff_exists_int`
- `Papers.«arxiv-2103.06822».manifoldResonantSet`, `Papers.«arxiv-2103.06822».resonantBox`,
  `Papers.«arxiv-2103.06822».manifoldResonantApproxSet`,
  `Papers.«arxiv-2103.06822».manifoldResonantApproxSet_eq_setOf_infinite_resonantBox`,
  `Papers.«arxiv-2103.06822».measurableSet_manifoldResonantApproxSet`,
  `Papers.«arxiv-2103.06822».manifoldBaseLimsup`,
  `Papers.«arxiv-2103.06822».manifoldLiftedLimsup`
- `Papers.«arxiv-2103.06822».irrational_mem_manifoldResonantApproxSet`,
  `Papers.«arxiv-2103.06822».volume_sdiff_manifoldResonantApproxSet_eq_zero`,
  `Papers.«arxiv-2103.06822».volume_manifoldResonantApproxSet_eq`
- `Papers.«arxiv-2103.06822».image_mongeProj_manifoldLiftedLimsup`,
  `Papers.«arxiv-2103.06822».dimH_manifoldBaseLimsup_eq_dimH_manifoldLiftedLimsup`
- `Papers.«arxiv-2103.06822».manifoldLiftedLimsup_subset_inter_of_deriv_bounds`,
  `Papers.«arxiv-2103.06822».exists_pos_image_inter_manifoldBaseLimsup_subset`

## Source correspondence

- `main.tex` (`arXiv:2103.06822v1`), Subsection 3.2
  `\label{preparations section}` (lines 422--478) and Subsection 3.3
  `\label{proof completion section}` (lines 480--495):
  - Resonant set $\mathcal{N}(f, \tau)$, boxes $B_{(p, q)}(c)$, and $\limsup$ sets $W_{\mathbf{a}}$,
    $W_{\mathbf{a}}(\mathbf{t})$, $W$ (`\label{2}`), and $W'$:
    `Papers.«arxiv-2103.06822».intDist`, `Papers.«arxiv-2103.06822».manifoldResonantSet`,
    `Papers.«arxiv-2103.06822».resonantBox`,
    `Papers.«arxiv-2103.06822».manifoldResonantApproxSet`,
    `Papers.«arxiv-2103.06822».manifoldBaseLimsup`,
    `Papers.«arxiv-2103.06822».manifoldLiftedLimsup`.
  - Full Lebesgue measure $\lambda_d(\limsup_{(p, q) \in \mathcal{N}(f, \tau)} B_{(p, q)}(4^{m/d}))
    = \lambda_d(\mathcal{U})$ (lines 429--438, 484--486):
    `Papers.«arxiv-2103.06822».irrational_mem_manifoldResonantApproxSet`,
    `Papers.«arxiv-2103.06822».volume_sdiff_manifoldResonantApproxSet_eq_zero`,
    `Papers.«arxiv-2103.06822».volume_manifoldResonantApproxSet_eq`.
  - Orthogonal projection $\pi_d(W') = W$ and $\dim_{\mathrm{H}} W = \dim_{\mathrm{H}} W'$
    (lines 450--458):
    `Papers.«arxiv-2103.06822».image_mongeProj_manifoldLiftedLimsup`,
    `Papers.«arxiv-2103.06822».dimH_manifoldBaseLimsup_eq_dimH_manifoldLiftedLimsup`.
  - Taylor containment `\label{manifold containment}` ($W' \subseteq W_n(\tau) \cap \mathcal{M}$,
    lines 443--448, 460--478, and compact cube reduction on lines 482--494):
    `Papers.«arxiv-2103.06822».manifoldLiftedLimsup_subset_inter_of_deriv_bounds`,
    `Papers.«arxiv-2103.06822».exists_pos_image_inter_manifoldBaseLimsup_subset`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Distance to the Nearest Integer -/

section IntDist

/-- Distance `‖y‖ = |y - round y|` from a real number `y` to the nearest integer. -/
noncomputable def intDist (y : ℝ) : ℝ :=
  |y - (round y : ℝ)|

/-- Explicit formula for `intDist` via `round`. -/
theorem intDist_def (y : ℝ) : intDist y = |y - (round y : ℝ)| :=
  rfl

/-- `intDist y` is nonnegative for every real number `y`. -/
@[simp, grind .]
theorem intDist_nonneg (y : ℝ) : 0 ≤ intDist y :=
  abs_nonneg _

/-- The distance `intDist y` to the nearest integer is strictly less than `ε` if and only if there
exists an integer `p : ℤ` within distance `ε` of `y`. -/
theorem intDist_lt_iff_exists_int {y ε : ℝ} :
    intDist y < ε ↔ ∃ p : ℤ, |y - (p : ℝ)| < ε := by
  rw [intDist_def]
  exact ⟨fun h ↦ ⟨round y, h⟩, fun ⟨p, hp⟩ ↦ (round_le y p).trans_lt hp⟩

end IntDist

/-! ### Resonant Denominator Set, Coordinate Boxes, and $\limsup$ Sets -/

section ResonantSets

/-- The resonant set `N(f, τ)` of pairs `(p, q) ∈ ℤ^d × ℕ` with `1 ≤ q`, `(p₁/q, ..., p_d/q) ∈ U`,
and `intDist (q * f_j(p/q)) < 1 / (2 * q ^ τ_{d+j})` for every `j : Fin m`. -/
noncomputable def manifoldResonantSet {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (τ : Fin (d + m) → ℝ) :
    Set ((Fin d → ℤ) × ℕ) :=
  {pq | 1 ≤ pq.2 ∧
    WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ)) ∈ U ∧
    ∀ j : Fin m,
      intDist ((pq.2 : ℝ) *
        f (WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))) j) <
        1 / (2 * (pq.2 : ℝ) ^ τ (Fin.natAdd d j))}

/-- Explicit set-builder formula for `manifoldResonantSet`. -/
theorem manifoldResonantSet_def {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (τ : Fin (d + m) → ℝ) :
    manifoldResonantSet U f τ =
      {pq | 1 ≤ pq.2 ∧
        WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ)) ∈ U ∧
        ∀ j : Fin m,
          intDist ((pq.2 : ℝ) *
            f (WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))) j) <
            1 / (2 * (pq.2 : ℝ) ^ τ (Fin.natAdd d j))} :=
  rfl

/-- Membership characterization for `manifoldResonantSet U f τ`. -/
@[simp, grind =]
theorem mem_manifoldResonantSet_iff {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {τ : Fin (d + m) → ℝ}
    {pq : (Fin d → ℤ) × ℕ} :
    pq ∈ manifoldResonantSet U f τ ↔
      1 ≤ pq.2 ∧
      WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ)) ∈ U ∧
      ∀ j : Fin m,
        intDist ((pq.2 : ℝ) *
          f (WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))) j) <
          1 / (2 * (pq.2 : ℝ) ^ τ (Fin.natAdd d j)) :=
  Iff.rfl

/-- The open coordinate rectangle `B_{(p, q)}(c)` inside `U ⊆ ℝ^d` with side radii `c / q ^ (a i)`
centered at `(p₁ / q, ..., p_d / q)`. -/
def resonantBox {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (a : Fin d → ℝ)
    (p : Fin d → ℤ) (q : ℕ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ U | ∀ i : Fin d, |x i - (p i : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ (a i)}

/-- Explicit set-builder formula for `resonantBox`. -/
theorem resonantBox_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (a : Fin d → ℝ)
    (p : Fin d → ℤ) (q : ℕ) (c : ℝ) :
    resonantBox U a p q c =
      {x ∈ U | ∀ i : Fin d, |x i - (p i : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ (a i)} :=
  rfl

/-- Membership characterization for `resonantBox U a p q c`. -/
@[simp, grind =]
theorem mem_resonantBox_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {a : Fin d → ℝ}
    {p : Fin d → ℤ} {q : ℕ} {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ resonantBox U a p q c ↔
      x ∈ U ∧ ∀ i : Fin d, |x i - (p i : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ (a i) :=
  Iff.rfl

/-- The resonant `limsup` set of points `x ∈ U` approximated within `c / q ^ (a i)` in each
coordinate `i` by infinitely many pairs `(p, q) ∈ N`. -/
def manifoldResonantApproxSet {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (N : Set ((Fin d → ℤ) × ℕ)) (a : Fin d → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ U | {pq : (Fin d → ℤ) × ℕ |
    pq ∈ N ∧ ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)}.Infinite}

/-- Explicit set-builder formula for `manifoldResonantApproxSet`. -/
theorem manifoldResonantApproxSet_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (N : Set ((Fin d → ℤ) × ℕ)) (a : Fin d → ℝ) (c : ℝ) :
    manifoldResonantApproxSet U N a c =
      {x ∈ U | {pq : (Fin d → ℤ) × ℕ |
        pq ∈ N ∧
          ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)}.Infinite} :=
  rfl

/-- Membership characterization for `manifoldResonantApproxSet U N a c`. -/
@[simp, grind =]
theorem mem_manifoldResonantApproxSet_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {N : Set ((Fin d → ℤ) × ℕ)} {a : Fin d → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ manifoldResonantApproxSet U N a c ↔
      x ∈ U ∧ {pq : (Fin d → ℤ) × ℕ |
        pq ∈ N ∧
          ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)}.Infinite :=
  Iff.rfl

/-- `manifoldResonantApproxSet U N a c` coincides with the set of points lying in
`resonantBox U a pq.1 pq.2 c` for infinitely many `pq ∈ N`. -/
theorem manifoldResonantApproxSet_eq_setOf_infinite_resonantBox {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) (N : Set ((Fin d → ℤ) × ℕ))
    (a : Fin d → ℝ) (c : ℝ) :
    manifoldResonantApproxSet U N a c =
      {x | {pq : (Fin d → ℤ) × ℕ | pq ∈ N ∧ x ∈ resonantBox U a pq.1 pq.2 c}.Infinite} := by
  ext x
  rw [mem_manifoldResonantApproxSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxU, hinf⟩
    refine hinf.mono ?_
    rintro pq ⟨hpqN, hpq⟩
    exact ⟨hpqN, mem_resonantBox_iff.mpr ⟨hxU, hpq⟩⟩
  · intro hinf
    obtain ⟨pq₀, -, hpq₀⟩ := hinf.nonempty
    refine ⟨(mem_resonantBox_iff.mp hpq₀).1, hinf.mono ?_⟩
    rintro pq ⟨hpqN, hpq⟩
    exact ⟨hpqN, (mem_resonantBox_iff.mp hpq).2⟩

private lemma infinite_iff_forall_finset_exists_notMem {α : Type*} {S : Set α} :
    S.Infinite ↔ ∀ F : Finset α, ∃ a, a ∉ F ∧ a ∈ S := by
  classical
  constructor
  · intro hS F
    by_contra! hsub
    refine hS (F.finite_toSet.subset fun a ha ↦ Finset.mem_coe.mpr ?_)
    by_contra haF
    exact hsub a haF ha
  · intro hall hfin
    obtain ⟨a, haF, haS⟩ := hall hfin.toFinset
    exact haF (hfin.mem_toFinset.mpr haS)

/-- Whenever `U ⊆ ℝ^d` is measurable, `manifoldResonantApproxSet U N a c` is a measurable set. -/
theorem measurableSet_manifoldResonantApproxSet {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    (N : Set ((Fin d → ℤ) × ℕ)) (a : Fin d → ℝ) (c : ℝ) :
    MeasurableSet (manifoldResonantApproxSet U N a c) := by
  let B : (Fin d → ℤ) × ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun pq ↦
    {x | pq ∈ N ∧ ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)}
  have hB_meas : ∀ pq, MeasurableSet (B pq) := fun pq ↦ by
    have hbox_open : IsOpen {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)} := by
      have heq : {x : EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)} =
          ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
            |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)} := by
        ext x
        simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
      exact continuous_abs.comp ((EuclideanSpace.proj i).continuous.sub continuous_const)
    have hB_eq : B pq = {x | pq ∈ N} ∩ {x |
        ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)} := rfl
    rw [hB_eq]
    exact (MeasurableSet.const (pq ∈ N)).inter hbox_open.measurableSet
  have heq : manifoldResonantApproxSet U N a c =
      U ∩ ⋂ F : Finset ((Fin d → ℤ) × ℕ),
        ⋃ pq ∈ ({pq : (Fin d → ℤ) × ℕ | pq ∉ F} : Set ((Fin d → ℤ) × ℕ)), B pq := by
    ext x
    rw [mem_manifoldResonantApproxSet_iff, infinite_iff_forall_finset_exists_notMem]
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, exists_prop, Set.mem_ofPred_eq, B]
  rw [heq]
  refine hU.inter (MeasurableSet.iInter fun F ↦ ?_)
  exact MeasurableSet.biUnion (Set.to_countable _) fun pq _ ↦ hB_meas pq

/-- The base `limsup` set `W ⊆ U` with coordinate exponents `i ↦ τ_i + 1` and numerator scale `c'`
over the resonant set `manifoldResonantSet U f τ`. -/
noncomputable def manifoldBaseLimsup {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (τ : Fin (d + m) → ℝ)
    (c' : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  manifoldResonantApproxSet U (manifoldResonantSet U f τ)
    (fun i ↦ τ (Fin.castAdd m i) + 1) c'

/-- Explicit unfolding of `manifoldBaseLimsup` in terms of `manifoldResonantApproxSet`. -/
theorem manifoldBaseLimsup_def {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (τ : Fin (d + m) → ℝ)
    (c' : ℝ) :
    manifoldBaseLimsup U f τ c' =
      manifoldResonantApproxSet U (manifoldResonantSet U f τ)
        (fun i ↦ τ (Fin.castAdd m i) + 1) c' :=
  rfl

/-- Membership characterization for `manifoldBaseLimsup U f τ c'`. -/
theorem mem_manifoldBaseLimsup_iff {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {τ : Fin (d + m) → ℝ}
    {c' : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ manifoldBaseLimsup U f τ c' ↔
      x ∈ U ∧ {pq : (Fin d → ℤ) × ℕ |
        pq ∈ manifoldResonantSet U f τ ∧
          ∀ i : Fin d,
            |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| <
              c' / (pq.2 : ℝ) ^ (τ (Fin.castAdd m i) + 1)}.Infinite :=
  Iff.rfl

/-- The lifted `limsup` set `W' = {(x, f(x)) : x ∈ manifoldBaseLimsup U f τ c'} ⊆ ℝ^{d + m}` on
the Monge manifold `mongeManifold U f`. -/
noncomputable def manifoldLiftedLimsup {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (τ : Fin (d + m) → ℝ)
    (c' : ℝ) : Set (EuclideanSpace ℝ (Fin (d + m))) :=
  (fun x ↦ mongeEmbed x (f x)) '' manifoldBaseLimsup U f τ c'

/-- Explicit image definition of `manifoldLiftedLimsup`. -/
theorem manifoldLiftedLimsup_def {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (τ : Fin (d + m) → ℝ)
    (c' : ℝ) :
    manifoldLiftedLimsup U f τ c' =
      (fun x ↦ mongeEmbed x (f x)) '' manifoldBaseLimsup U f τ c' :=
  rfl

/-- Membership characterization for `manifoldLiftedLimsup U f τ c'`. -/
@[simp, grind =]
theorem mem_manifoldLiftedLimsup_iff {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {τ : Fin (d + m) → ℝ}
    {c' : ℝ} {z : EuclideanSpace ℝ (Fin (d + m))} :
    z ∈ manifoldLiftedLimsup U f τ c' ↔
      ∃ x ∈ manifoldBaseLimsup U f τ c', mongeEmbed x (f x) = z :=
  Iff.rfl

end ResonantSets

/-! ### Full Lebesgue Measure of the Resonant $\limsup$ Set -/

section FullMeasure

private lemma mul_abs_sub_div_lt_iff {y : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {t : ℝ} :
    |y - (p : ℝ) / (q : ℝ)| < 1 / (2 * (q : ℝ) ^ (t + 1)) ↔
      |(q : ℝ) * y - (p : ℝ)| < 1 / (2 * (q : ℝ) ^ t) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqt_pos : (0 : ℝ) < (q : ℝ) ^ t := Real.rpow_pos_of_pos hq_pos t
  have lhs_eq : |y - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * y - (p : ℝ)| / (q : ℝ) := by
    have hsub : y - (p : ℝ) / (q : ℝ) = ((q : ℝ) * y - (p : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [hsub, abs_div, abs_of_pos hq_pos]
  have rhs_eq : 1 / (2 * (q : ℝ) ^ (t + 1)) = (1 / (2 * (q : ℝ) ^ t)) / (q : ℝ) := by
    rw [Real.rpow_add hq_pos, Real.rpow_one]
    field_simp [hq_pos.ne', hqt_pos.ne']
  rw [lhs_eq, rhs_eq, div_lt_div_iff_of_pos_right hq_pos]

/-- Let `U ⊆ ℝ^d` (`1 ≤ d`) be open and `f : ℝ^d → ℝ^m` be $C^2$ on `U`. Suppose `τ > 0` satisfies
`∑ j, τ_{d+j} < 1` and `a > 1` satisfies `(∑ i, (a_i - 1)) + ∑ j, τ_{d+j} = 1`. Then every
irrational point `x ∈ U \ ℚ^d` belongs to
`manifoldResonantApproxSet U (manifoldResonantSet U f τ) a (4 ^ (m / d))`. -/
theorem irrational_mem_manifoldResonantApproxSet {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_sum : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    {a : Fin d → ℝ} (ha : ∀ i, 1 < a i)
    (ha_cond : (∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hx_irr : ¬ ∃ r : Fin d → ℚ, ∀ i : Fin d, x i = (r i : ℝ)) :
    x ∈ manifoldResonantApproxSet U (manifoldResonantSet U f τ) a
      ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ))) := by
  have hS_inf := infinite_dirichlet_manifold_approx hd hU hf hτ_pos hτ_sum ha ha_cond hx hx_irr
  let S : Set ((Fin (d + m) → ℤ) × ℕ) :=
    {pq |
      1 ≤ pq.2 ∧
      WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ)) ∈ U ∧
      (∀ j : Fin m,
        |f (WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ))) j -
            (pq.1 (Fin.natAdd d j) : ℝ) / (pq.2 : ℝ)| <
          1 / (2 * (pq.2 : ℝ) ^ (τ (Fin.natAdd d j) + 1))) ∧
      (∀ i : Fin d,
        |x i - (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ)| <
          (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (pq.2 : ℝ) ^ (a i))}
  change S.Infinite at hS_inf
  let proj : (Fin (d + m) → ℤ) × ℕ → (Fin d → ℤ) × ℕ :=
    fun pq ↦ (fun i ↦ pq.1 (Fin.castAdd m i), pq.2)
  have hinj : Set.InjOn proj S := by
    rintro ⟨p₁, q₁⟩ hpq₁ ⟨p₂, q₂⟩ hpq₂ heq
    have hq_eq : q₁ = q₂ := congr_arg Prod.snd heq
    subst hq_eq
    have hp_cast : ∀ i : Fin d, p₁ (Fin.castAdd m i) = p₂ (Fin.castAdd m i) := fun i ↦
      congr_fun (congr_arg Prod.fst heq) i
    ext k
    · refine Fin.addCases hp_cast (fun j ↦ ?_) k
      have hy_eq :
          WithLp.toLp 2 (fun i : Fin d ↦ (p₁ (Fin.castAdd m i) : ℝ) / (q₁ : ℝ)) =
            WithLp.toLp 2 (fun i : Fin d ↦ (p₂ (Fin.castAdd m i) : ℝ) / (q₁ : ℝ)) := by
        ext i
        simp [hp_cast i]
      let y := WithLp.toLp 2 (fun i : Fin d ↦ (p₁ (Fin.castAdd m i) : ℝ) / (q₁ : ℝ))
      have h₁ : |(q₁ : ℝ) * f y j - (p₁ (Fin.natAdd d j) : ℝ)| <
          1 / (2 * (q₁ : ℝ) ^ τ (Fin.natAdd d j)) :=
        (mul_abs_sub_div_lt_iff hpq₁.1).mp (hpq₁.2.2.1 j)
      have h₂ : |(q₁ : ℝ) * f y j - (p₂ (Fin.natAdd d j) : ℝ)| <
          1 / (2 * (q₁ : ℝ) ^ τ (Fin.natAdd d j)) := by
        have hj₂ := hpq₂.2.2.1 j
        rw [← hy_eq] at hj₂
        exact (mul_abs_sub_div_lt_iff hpq₁.1).mp hj₂
      have hq1_r : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hpq₁.1
      have hrpow_ge_one : (1 : ℝ) ≤ (q₁ : ℝ) ^ τ (Fin.natAdd d j) :=
        Real.one_le_rpow hq1_r (hτ_pos (Fin.natAdd d j)).le
      have hbound_le_half : 1 / (2 * (q₁ : ℝ) ^ τ (Fin.natAdd d j)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hdiff_lt_one : |(p₁ (Fin.natAdd d j) : ℝ) - (p₂ (Fin.natAdd d j) : ℝ)| < 1 := by
        calc |(p₁ (Fin.natAdd d j) : ℝ) - (p₂ (Fin.natAdd d j) : ℝ)|
            = |((q₁ : ℝ) * f y j - (p₂ (Fin.natAdd d j) : ℝ)) -
                ((q₁ : ℝ) * f y j - (p₁ (Fin.natAdd d j) : ℝ))| := by ring_nf
          _ ≤ |(q₁ : ℝ) * f y j - (p₂ (Fin.natAdd d j) : ℝ)| +
                |(q₁ : ℝ) * f y j - (p₁ (Fin.natAdd d j) : ℝ)| := abs_sub _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add (h₂.trans_le hbound_le_half) (h₁.trans_le hbound_le_half)
          _ = 1 := by norm_num
      have hint : |p₁ (Fin.natAdd d j) - p₂ (Fin.natAdd d j)| < 1 := by
        exact_mod_cast hdiff_lt_one
      exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hint)
    · rfl
  rw [mem_manifoldResonantApproxSet_iff]
  refine ⟨hx, (hS_inf.image hinj).mono ?_⟩
  rintro _ ⟨⟨p, q⟩, ⟨hq1, hyU, hdir2, hdir3⟩, rfl⟩
  refine ⟨mem_manifoldResonantSet_iff.mpr ⟨hq1, hyU, fun j ↦ ?_⟩, hdir3⟩
  exact intDist_lt_iff_exists_int.mpr
    ⟨p (Fin.natAdd d j), (mul_abs_sub_div_lt_iff hq1).mp (hdir2 j)⟩

/-- Under the weighted Dirichlet hypotheses on an open set `U ⊆ ℝ^d` (`1 ≤ d`), the complement
`U \ manifoldResonantApproxSet U (manifoldResonantSet U f τ) a (4 ^ (m / d))` has Lebesgue
measure zero. -/
theorem volume_sdiff_manifoldResonantApproxSet_eq_zero {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_sum : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    {a : Fin d → ℝ} (ha : ∀ i, 1 < a i)
    (ha_cond : (∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1) :
    MeasureTheory.volume
      (U \ manifoldResonantApproxSet U (manifoldResonantSet U f τ) a
        ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ)))) = 0 := by
  let ratEmbed : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) :=
    fun r ↦ WithLp.toLp 2 (fun i ↦ (r i : ℝ))
  have hsub :
      U \ manifoldResonantApproxSet U (manifoldResonantSet U f τ) a
          ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ))) ⊆
        Set.range ratEmbed := by
    rintro x ⟨hxU, hx_not⟩
    by_contra hx_not_range
    have hx_irr : ¬ ∃ r : Fin d → ℚ, ∀ i : Fin d, x i = (r i : ℝ) := by
      rintro ⟨r, hr⟩
      apply hx_not_range
      refine ⟨r, ?_⟩
      ext i
      exact (hr i).symm
    exact hx_not
      (irrational_mem_manifoldResonantApproxSet hd hU hf hτ_pos hτ_sum ha ha_cond hxU hx_irr)
  have hcnt :
      (U \ manifoldResonantApproxSet U (manifoldResonantSet U f τ) a
        ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ)))).Countable :=
    (Set.countable_range ratEmbed).mono hsub
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h⟩
  exact hcnt.measure_zero MeasureTheory.volume

/-- Under the weighted Dirichlet hypotheses on an open set `U ⊆ ℝ^d` (`1 ≤ d`), the resonant
`limsup` set `manifoldResonantApproxSet U (manifoldResonantSet U f τ) a (4 ^ (m / d))` has full
Lebesgue measure equal to `volume U`. -/
theorem volume_manifoldResonantApproxSet_eq {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_sum : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    {a : Fin d → ℝ} (ha : ∀ i, 1 < a i)
    (ha_cond : (∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1) :
    MeasureTheory.volume
      (manifoldResonantApproxSet U (manifoldResonantSet U f τ) a
        ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ)))) = MeasureTheory.volume U := by
  let W := manifoldResonantApproxSet U (manifoldResonantSet U f τ) a
    ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ)))
  refine le_antisymm (measure_mono fun _ hx ↦ (mem_manifoldResonantApproxSet_iff.mp hx).1) ?_
  have hcov : U ⊆ W ∪ (U \ W) := fun x hx ↦ by
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr ⟨hx, hxW⟩
  calc MeasureTheory.volume U
      ≤ MeasureTheory.volume (W ∪ (U \ W)) := measure_mono hcov
    _ ≤ MeasureTheory.volume W + MeasureTheory.volume (U \ W) := measure_union_le W (U \ W)
    _ = MeasureTheory.volume W := by
      rw [volume_sdiff_manifoldResonantApproxSet_eq_zero hd hU hf hτ_pos hτ_sum ha ha_cond,
        add_zero]

end FullMeasure

/-! ### Orthogonal Projection and Hausdorff Dimension Invariance -/

section ProjectionDimension

/-- Orthogonal projection onto the first `d` coordinates maps `manifoldLiftedLimsup U f τ c'`
onto `manifoldBaseLimsup U f τ c'`. -/
@[simp, grind =]
theorem image_mongeProj_manifoldLiftedLimsup {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (τ : Fin (d + m) → ℝ)
    (c' : ℝ) :
    mongeProj d m '' manifoldLiftedLimsup U f τ c' = manifoldBaseLimsup U f τ c' := by
  rw [manifoldLiftedLimsup_def, ← Set.image_comp]
  ext x
  simp

/-- For a $C^2$ map `f : ℝ^d → ℝ^m` on an open set `U ⊆ ℝ^d`, the base `limsup` set
`manifoldBaseLimsup U f τ c'` and its lifted graph `manifoldLiftedLimsup U f τ c'` have equal
Hausdorff dimension. -/
theorem dimH_manifoldBaseLimsup_eq_dimH_manifoldLiftedLimsup {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    (τ : Fin (d + m) → ℝ) (c' : ℝ) :
    dimH (manifoldBaseLimsup U f τ c') = dimH (manifoldLiftedLimsup U f τ c') := by
  rw [manifoldLiftedLimsup_def]
  exact (dimH_image_mongeEmbed_of_contDiffOn hU hf
    (fun _ hx ↦ (mem_manifoldBaseLimsup_iff.mp hx).1)).symm

end ProjectionDimension

/-! ### Manifold Containment via Second-Order Taylor Expansion -/

section TaylorContainment

private lemma abs_fderiv_coord_le_mul_sum_abs {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {x w : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : ‖fderiv ℝ f x‖ ≤ D)
    (j : Fin m) :
    |(fderiv ℝ f x w) j| ≤ D * ∑ i : Fin d, |w i| := by
  have hw_eq : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hcoord : (fderiv ℝ f x w) j =
      ∑ i : Fin d, w i * (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) j := by
    change EuclideanSpace.proj j (fderiv ℝ f x w) = _
    conv_lhs => rw [hw_eq]
    rw [map_sum, map_sum]
    simp
  rw [hcoord, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm D |w i|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (w i))
  have hsingle_norm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simp
  calc |(fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) j|
      ≤ ‖fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ j
    _ ≤ ‖fderiv ℝ f x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f x‖ := by rw [hsingle_norm, mul_one]
    _ ≤ D := hD

private lemma finite_resonant_lt_den {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ) (ha_nn : ∀ i, 0 ≤ a i)
    {c' : ℝ} (hc'_pos : 0 < c') (Q₁ : ℕ) :
    {pq : (Fin d → ℤ) × ℕ |
      1 ≤ pq.2 ∧ pq.2 < Q₁ ∧
      ∀ i : Fin d, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c' / (pq.2 : ℝ) ^ (a i + 1)}.Finite := by
  let box : ℕ → Set (Fin d → ℤ) := fun q ↦
    Set.pi Set.univ fun i : Fin d ↦
      Set.Icc ⌊(q : ℝ) * x i - c'⌋ ⌈(q : ℝ) * x i + c'⌉
  have hbox_fin : ∀ q : ℕ, (box q).Finite := fun q ↦
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine ((Set.finite_Iio Q₁).biUnion fun q _ ↦
    (hbox_fin q).prod (Set.finite_singleton q)).subset ?_
  rintro ⟨p, q⟩ ⟨hq1, hq_lt, hpq⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
  refine Set.mem_biUnion hq_lt ⟨fun i _ ↦ ?_, rfl⟩
  have hi := hpq i
  have hsub : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
    field_simp [hq_pos.ne']
  rw [hsub, abs_div, abs_of_pos hq_pos] at hi
  have hmul : |(q : ℝ) * x i - (p i : ℝ)| < (c' / (q : ℝ) ^ (a i + 1)) * (q : ℝ) :=
    (div_lt_iff₀ hq_pos).mp hi
  have hrhs_le : (c' / (q : ℝ) ^ (a i + 1)) * (q : ℝ) ≤ c' := by
    have hq_le_pow : (q : ℝ) ≤ (q : ℝ) ^ (a i + 1) := by
      conv_lhs => rw [← Real.rpow_one (q : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hq1_r (by linarith [ha_nn i])
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hq_pos _)).mpr
      (mul_le_mul_of_nonneg_left hq_le_pow hc'_pos.le)
  have habs := abs_lt.mp (hmul.trans_le hrhs_le)
  have hlo : (q : ℝ) * x i - c' ≤ (p i : ℝ) := by linarith
  have hhi : (p i : ℝ) ≤ (q : ℝ) * x i + c' := by linarith
  exact ⟨(Int.floor_mono hlo).trans_eq (Int.floor_intCast (p i)),
    (Int.ceil_intCast (p i)).symm.trans_le (Int.ceil_mono hhi)⟩

private lemma mul_abs_taylor_rem_lt_quarter_rpow {d m : ℕ} (hd : 1 ≤ d)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K ⊆ U)
    (hK_conv : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C)
    {c' τ_d : ℝ} (hc'_pos : 0 < c') (hτ_d_pos : 0 < τ_d)
    {a : Fin d → ℝ} (hτ_d_le : ∀ i : Fin d, τ_d ≤ a i)
    {x : EuclideanSpace ℝ (Fin d)} (hxK : x ∈ K)
    {p : Fin d → ℤ} {q : ℕ} (hq1 : 1 ≤ q)
    (hyK : WithLp.toLp 2 (fun i : Fin d ↦ (p i : ℝ) / (q : ℝ)) ∈ K)
    (hpq_box : ∀ i : Fin d, |x i - (p i : ℝ) / (q : ℝ)| < c' / (q : ℝ) ^ (a i + 1))
    (hq_large : ⌈(2 * (C + 1) * (d : ℝ) * c' ^ 2) ^ (1 / (1 + τ_d))⌉₊ + 1 ≤ q)
    (j : Fin m) :
    |(q : ℝ) *
      (f (WithLp.toLp 2 (fun i : Fin d ↦ (p i : ℝ) / (q : ℝ))) j - f x j -
        (fderiv ℝ f x (WithLp.toLp 2 (fun i : Fin d ↦ (p i : ℝ) / (q : ℝ)) - x)) j)| <
      (1 / 4) * (q : ℝ) ^ (-τ_d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hC₁_pos : 0 < C + 1 := by linarith
  have hexp_pos : 0 < 1 + τ_d := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ (p i : ℝ) / (q : ℝ))
  rw [abs_mul, abs_of_pos hq_pos]
  have hrem := abs_sub_fderiv_coord_le_of_contDiffOn_two hU hKU hK_conv hf hC_nn hC hxK hyK j
  have hnorm_sq : ‖y - x‖ ^ 2 ≤ (d : ℝ) * (c' / (q : ℝ) ^ (τ_d + 1)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, ((y - x) i) ^ 2
        = ∑ i : Fin d, |(y - x) i| ^ 2 := by simp [sq_abs]
      _ ≤ ∑ _i : Fin d, (c' / (q : ℝ) ^ (τ_d + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
          rw [abs_abs, abs_of_nonneg (div_nonneg hc'_pos.le (Real.rpow_nonneg hq_pos.le _))]
          have hyi : |(y - x) i| = |x i - (p i : ℝ) / (q : ℝ)| := abs_sub_comm _ _
          rw [hyi]
          exact (hpq_box i).le.trans (div_le_div_of_nonneg_left hc'_pos.le
            (Real.rpow_pos_of_pos hq_pos _)
            (Real.rpow_le_rpow_of_exponent_le hq1_r (by linarith [hτ_d_le i])))
      _ = (d : ℝ) * (c' / (q : ℝ) ^ (τ_d + 1)) ^ 2 := by simp
  let B₁ : ℝ := (2 * (C + 1) * (d : ℝ) * c' ^ 2) ^ (1 / (1 + τ_d))
  have hB₁_lt_q : B₁ < (q : ℝ) := by
    calc B₁
        ≤ (⌈B₁⌉₊ : ℝ) := Nat.le_ceil B₁
      _ < ((⌈B₁⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self ⌈B₁⌉₊
      _ ≤ (q : ℝ) := Nat.cast_le.mpr hq_large
  have hpow_gt : 2 * (C + 1) * (d : ℝ) * c' ^ 2 < (q : ℝ) ^ (1 + τ_d) := by
    have hlt := Real.rpow_lt_rpow (by positivity) hB₁_lt_q hexp_pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne',
      Real.rpow_one] at hlt
  have hquad_lt_quarter : (C / 2 * (d : ℝ) * c' ^ 2) / (q : ℝ) ^ (1 + τ_d) < 1 / 4 := by
    have hq_exp_pos : 0 < (q : ℝ) ^ (1 + τ_d) := Real.rpow_pos_of_pos hq_pos _
    rw [div_lt_iff₀ hq_exp_pos]
    have hle : C / 2 * (d : ℝ) * c' ^ 2 ≤ (C + 1) / 2 * (d : ℝ) * c' ^ 2 := by
      have : 0 ≤ (d : ℝ) * c' ^ 2 := by positivity
      nlinarith
    linarith
  have hpow_d_pos : 0 < (q : ℝ) ^ (-τ_d) := Real.rpow_pos_of_pos hq_pos _
  have hexp_alg : (q : ℝ) * ((c' / (q : ℝ) ^ (τ_d + 1)) ^ 2) =
      (c' ^ 2 / (q : ℝ) ^ (1 + τ_d)) * (q : ℝ) ^ (-τ_d) := by
    have hp1 : (q : ℝ) ^ (τ_d + 1) = (q : ℝ) ^ τ_d * (q : ℝ) := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    have hp2 : (q : ℝ) ^ (1 + τ_d) = (q : ℝ) * (q : ℝ) ^ τ_d := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    rw [hp1, hp2, Real.rpow_neg hq_pos.le]
    have hqt_pos : 0 < (q : ℝ) ^ τ_d := Real.rpow_pos_of_pos hq_pos _
    field_simp [hq_pos.ne', hqt_pos.ne']
  calc (q : ℝ) * |f y j - f x j - (fderiv ℝ f x (y - x)) j|
      ≤ (q : ℝ) * (C / 2 * ((d : ℝ) * (c' / (q : ℝ) ^ (τ_d + 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (hrem.trans (mul_le_mul_of_nonneg_left hnorm_sq (by positivity))) hq_pos.le
    _ = (C / 2 * (d : ℝ)) * ((q : ℝ) * ((c' / (q : ℝ) ^ (τ_d + 1)) ^ 2)) := by ring
    _ = ((C / 2 * (d : ℝ) * c' ^ 2) / (q : ℝ) ^ (1 + τ_d)) * (q : ℝ) ^ (-τ_d) := by
        rw [hexp_alg]
        ring
    _ < (1 / 4) * (q : ℝ) ^ (-τ_d) := mul_lt_mul_of_pos_right hquad_lt_quarter hpow_d_pos

private lemma mongeEmbed_mem_inter_of_convex_bounds {d m : ℕ} (hd : 1 ≤ d)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K ⊆ U)
    (hK_conv : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_dom : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i))
    {C D : ℝ} (hC_nn : 0 ≤ C) (hD_nn : 0 ≤ D)
    (hD : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ D)
    (hC : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C)
    {c' : ℝ} (hc'_pos : 0 < c') (hc'_le_one : c' ≤ 1)
    (hc'_small : D * c' * (d : ℝ) < 1 / 4)
    {x : EuclideanSpace ℝ (Fin d)} (hxK : x ∈ K)
    (hxW : x ∈ manifoldBaseLimsup U f τ c')
    (q₀ : ℕ)
    (hq₀K : ∀ pq : (Fin d → ℤ) × ℕ,
      pq ∈ manifoldResonantSet U f τ → q₀ ≤ pq.2 →
      (∀ i : Fin d,
        |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c' / (pq.2 : ℝ) ^ (τ (Fin.castAdd m i) + 1)) →
      WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ)) ∈ K) :
    mongeEmbed x (f x) ∈ weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f := by
  refine ⟨?_, mem_mongeManifold_iff.mpr ⟨x, hKU hxK, rfl⟩⟩
  rw [mem_weightedPowerApproxSet_iff]
  obtain ⟨_, hR_inf⟩ := mem_manifoldBaseLimsup_iff.mp hxW
  let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let τ_d : ℝ := τ (Fin.castAdd m i_last)
  have hτ_d_pos : 0 < τ_d := hτ_pos (Fin.castAdd m i_last)
  have hτ_d_le : ∀ i : Fin d, τ_d ≤ τ (Fin.castAdd m i) := fun i ↦
    hτ_anti (show i ≤ i_last from Nat.le_sub_one_of_lt i.isLt)
  let B₁ : ℝ := (2 * (C + 1) * (d : ℝ) * c' ^ 2) ^ (1 / (1 + τ_d))
  let Q₁ : ℕ := max q₀ (⌈B₁⌉₊ + 1)
  let R : Set ((Fin d → ℤ) × ℕ) :=
    {pq | pq ∈ manifoldResonantSet U f τ ∧
      ∀ i : Fin d,
        |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c' / (pq.2 : ℝ) ^ (τ (Fin.castAdd m i) + 1)}
  change R.Infinite at hR_inf
  have hR_low_fin : {pq ∈ R | pq.2 < Q₁}.Finite := by
    refine (finite_resonant_lt_den x (fun i ↦ τ (Fin.castAdd m i))
      (fun i ↦ (hτ_pos (Fin.castAdd m i)).le) hc'_pos Q₁).subset ?_
    rintro pq ⟨⟨hpqN, hpq_box⟩, hpq_lt⟩
    exact ⟨(mem_manifoldResonantSet_iff.mp hpqN).1, hpq_lt, hpq_box⟩
  have hR'_inf : (R \ {pq ∈ R | pq.2 < Q₁}).Infinite := hR_inf.sdiff hR_low_fin
  let liftPQ : (Fin d → ℤ) × ℕ → (Fin (d + m) → ℤ) × ℕ := fun pq ↦
    (Fin.addCases pq.1 (fun j ↦ round ((pq.2 : ℝ) *
      f (WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))) j)), pq.2)
  have hlift_inj : Function.Injective liftPQ := by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
    have hq : q₁ = q₂ := congr_arg Prod.snd heq
    subst hq
    refine Prod.ext ?_ rfl
    ext i
    simpa [liftPQ] using congr_fun (congr_arg Prod.fst heq) (Fin.castAdd m i)
  refine (hR'_inf.image hlift_inj.injOn).mono ?_
  rintro _ ⟨⟨p, q⟩, ⟨⟨hpqN, hpq_box⟩, hpq_not_lt⟩, rfl⟩
  have hq_ge_Q₁ : Q₁ ≤ q := by
    by_contra hlt
    exact hpq_not_lt ⟨⟨hpqN, hpq_box⟩, Nat.lt_of_not_le hlt⟩
  obtain ⟨hq1, _, hpq_res⟩ := mem_manifoldResonantSet_iff.mp hpqN
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ (p i : ℝ) / (q : ℝ))
  have hyK : y ∈ K := hq₀K (p, q) hpqN ((le_max_left _ _).trans hq_ge_Q₁) hpq_box
  have hcoord_mul : ∀ i : Fin d,
      |(q : ℝ) * x i - (p i : ℝ)| < c' * (q : ℝ) ^ (-τ (Fin.castAdd m i)) := by
    intro i
    have hi := hpq_box i
    have hsub : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [hsub, abs_div, abs_of_pos hq_pos] at hi
    refine ((div_lt_iff₀ hq_pos).mp hi).trans_eq ?_
    have hpow : (q : ℝ) ^ (τ (Fin.castAdd m i) + 1) =
        (q : ℝ) ^ τ (Fin.castAdd m i) * (q : ℝ) := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    rw [hpow, Real.rpow_neg hq_pos.le]
    have hqt_pos : 0 < (q : ℝ) ^ τ (Fin.castAdd m i) := Real.rpow_pos_of_pos hq_pos _
    field_simp [hq_pos.ne', hqt_pos.ne']
  refine ⟨hq1, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
  · simp only [liftPQ, mongeEmbed_castAdd, Fin.addCases_left]
    have hpow_pos : 0 < (q : ℝ) ^ (-τ (Fin.castAdd m i)) := Real.rpow_pos_of_pos hq_pos _
    exact (hcoord_mul i).trans_le (mul_le_of_le_one_left hpow_pos.le hc'_le_one)
  · simp only [liftPQ, mongeEmbed_natAdd, Fin.addCases_right]
    let pj : ℤ := round ((q : ℝ) * f y j)
    have hterm1 : |(q : ℝ) * f y j - (pj : ℝ)| < (1 / 2) * (q : ℝ) ^ (-τ (Fin.natAdd d j)) := by
      have hj := hpq_res j
      rw [intDist_def] at hj
      refine hj.trans_eq ?_
      rw [Real.rpow_neg hq_pos.le]
      ring
    have hterm2 : |(q : ℝ) * (fderiv ℝ f x (y - x)) j| < (1 / 4) * (q : ℝ) ^ (-τ_d) := by
      rw [abs_mul, abs_of_pos hq_pos]
      have hdf := abs_fderiv_coord_le_mul_sum_abs (hD x hxK) (w := y - x) j
      have hsum_le : (q : ℝ) * ∑ i : Fin d, |(y - x) i| ≤
          (d : ℝ) * (c' * (q : ℝ) ^ (-τ_d)) := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin d, (q : ℝ) * |(y - x) i|
            ≤ ∑ _i : Fin d, c' * (q : ℝ) ^ (-τ_d) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hyx : (q : ℝ) * |(y - x) i| = |(q : ℝ) * x i - (p i : ℝ)| := by
                have hyi : (y - x) i = (p i : ℝ) / (q : ℝ) - x i := rfl
                have hmul : (q : ℝ) * ((y - x) i) = (p i : ℝ) - (q : ℝ) * x i := by
                  rw [hyi]
                  field_simp [hq_pos.ne']
                calc (q : ℝ) * |(y - x) i|
                    = |(q : ℝ)| * |(y - x) i| := by rw [abs_of_pos hq_pos]
                  _ = |(q : ℝ) * ((y - x) i)| := (abs_mul _ _).symm
                  _ = |(q : ℝ) * x i - (p i : ℝ)| := by rw [hmul, abs_sub_comm]
              rw [hyx]
              exact (hcoord_mul i).le.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hq1_r (neg_le_neg (hτ_d_le i))) hc'_pos.le)
          _ = (d : ℝ) * (c' * (q : ℝ) ^ (-τ_d)) := by simp
      have hpow_d_pos : 0 < (q : ℝ) ^ (-τ_d) := Real.rpow_pos_of_pos hq_pos _
      calc (q : ℝ) * |(fderiv ℝ f x (y - x)) j|
          ≤ (q : ℝ) * (D * ∑ i : Fin d, |(y - x) i|) :=
            mul_le_mul_of_nonneg_left hdf hq_pos.le
        _ = D * ((q : ℝ) * ∑ i : Fin d, |(y - x) i|) := by ring
        _ ≤ D * ((d : ℝ) * (c' * (q : ℝ) ^ (-τ_d))) :=
            mul_le_mul_of_nonneg_left hsum_le hD_nn
        _ = (D * c' * (d : ℝ)) * (q : ℝ) ^ (-τ_d) := by ring
        _ < (1 / 4) * (q : ℝ) ^ (-τ_d) := mul_lt_mul_of_pos_right hc'_small hpow_d_pos
    have hterm3 : |(q : ℝ) * (f y j - f x j - (fderiv ℝ f x (y - x)) j)| <
        (1 / 4) * (q : ℝ) ^ (-τ_d) :=
      mul_abs_taylor_rem_lt_quarter_rpow hd hU hKU hK_conv hf hC_nn hC hc'_pos hτ_d_pos
        hτ_d_le hxK hq1 hyK hpq_box ((le_max_right _ _).trans hq_ge_Q₁) j
    have halg : (q : ℝ) * f x j - (pj : ℝ) =
        ((q : ℝ) * f y j - (pj : ℝ)) -
          (q : ℝ) * (fderiv ℝ f x (y - x)) j -
          (q : ℝ) * (f y j - f x j - (fderiv ℝ f x (y - x)) j) := by
      ring
    have hpow_dom : (q : ℝ) ^ (-τ_d) ≤ (q : ℝ) ^ (-τ (Fin.natAdd d j)) :=
      Real.rpow_le_rpow_of_exponent_le hq1_r (neg_le_neg (hτ_dom i_last j))
    have htri₁ := abs_sub
      (((q : ℝ) * f y j - (pj : ℝ)) - (q : ℝ) * (fderiv ℝ f x (y - x)) j)
      ((q : ℝ) * (f y j - f x j - (fderiv ℝ f x (y - x)) j))
    have htri₂ := abs_sub ((q : ℝ) * f y j - (pj : ℝ))
      ((q : ℝ) * (fderiv ℝ f x (y - x)) j)
    rw [halg]
    linarith

/-- **Manifold containment via Taylor's theorem (global bounded-derivative form).** Let `U ⊆ ℝ^d`
(`1 ≤ d`) be open and convex, and let `f : ℝ^d → ℝ^m` be $C^2$ on `U` with uniform bounds
`‖fderiv ℝ f z‖ ≤ D` and `‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C` on `U` (`C, D ≥ 0`). Suppose `τ > 0` is
antitone on the first `d` coordinates and satisfies `τ_{d+j} ≤ τ_i` for all `i : Fin d` and
`j : Fin m`. Then for every `c' ∈ (0, 1]` satisfying `D * c' * d < 1 / 4`,
`manifoldLiftedLimsup U f τ c' ⊆ weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f`. -/
theorem manifoldLiftedLimsup_subset_inter_of_deriv_bounds {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_dom : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i))
    {C D : ℝ} (hC_nn : 0 ≤ C) (hD_nn : 0 ≤ D)
    (hD : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ D)
    (hC : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C)
    {c' : ℝ} (hc'_pos : 0 < c') (hc'_le_one : c' ≤ 1)
    (hc'_small : D * c' * (d : ℝ) < 1 / 4) :
    manifoldLiftedLimsup U f τ c' ⊆
      weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f := by
  rintro _ ⟨x, hxW, rfl⟩
  exact mongeEmbed_mem_inter_of_convex_bounds hd hU Subset.rfl hU_conv hf hτ_pos hτ_anti hτ_dom
    hC_nn hD_nn hD hC hc'_pos hc'_le_one hc'_small (mem_manifoldBaseLimsup_iff.mp hxW).1 hxW 1
    (fun _ hpqN _ _ ↦ (mem_manifoldResonantSet_iff.mp hpqN).2.1)

/-- **Manifold containment via Taylor's theorem (local compact-convex form).** Let `U ⊆ ℝ^d`
(`1 ≤ d`) be open, let `f : ℝ^d → ℝ^m` be $C^2$ on `U`, and let `I ⊆ U` be compact and convex.
Suppose `τ > 0` is antitone on the first `d` coordinates and satisfies `τ_{d+j} ≤ τ_i` for all
`i : Fin d` and `j : Fin m`. Then there exists `c' > 0` such that
`(fun x ↦ mongeEmbed x (f x)) '' (I ∩ manifoldBaseLimsup U f τ c') ⊆
  weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f`. -/
theorem exists_pos_image_inter_manifoldBaseLimsup_subset {d m : ℕ} (hd : 1 ≤ d)
    {U I : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    (hI_cpt : IsCompact I) (hI_conv : Convex ℝ I) (hIU : I ⊆ U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_dom : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i)) :
    ∃ c' > 0,
      (fun x ↦ mongeEmbed x (f x)) '' (I ∩ manifoldBaseLimsup U f τ c') ⊆
        weightedPowerApproxSet (d + m) τ ∩ mongeManifold U f := by
  obtain ⟨δ, hδ_pos, C, hC_nn, D, hD_nn, hKU, _, hK_conv, hD, hC⟩ :=
    exists_cthickening_contDiffOn_two_bounds hU hI_cpt hI_conv hIU hf
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  let c' : ℝ := 1 / (8 * (D + 1) * (d : ℝ))
  have hc'_pos : 0 < c' := div_pos zero_lt_one (by positivity)
  have hc'_le_one : c' ≤ 1 := by
    have hden_ge : (1 : ℝ) ≤ 8 * (D + 1) * (d : ℝ) := by nlinarith
    exact div_le_one_of_le₀ hden_ge (by positivity)
  have hc'_small : D * c' * (d : ℝ) < 1 / 4 := by
    have hD1_pos : 0 < D + 1 := by linarith
    have heq : D * c' * (d : ℝ) = D / (8 * (D + 1)) := by
      dsimp only [c']
      field_simp [hD1_pos.ne', hd_pos.ne']
    rw [heq, div_lt_iff₀ (by positivity)]
    linarith
  let q₀ : ℕ := ⌈(d : ℝ) * c' / δ⌉₊ + 1
  refine ⟨c', hc'_pos, ?_⟩
  rintro _ ⟨x, ⟨hxI, hxW⟩, rfl⟩
  have hxK : x ∈ Metric.cthickening δ I := Metric.self_subset_cthickening I hxI
  refine mongeEmbed_mem_inter_of_convex_bounds hd hU hKU hK_conv hf hτ_pos hτ_anti hτ_dom
    hC_nn hD_nn hD hC hc'_pos hc'_le_one hc'_small hxK hxW q₀ ?_
  intro pq hpqN hq₀_le hpq_box
  have hq1 : 1 ≤ pq.2 := (mem_manifoldResonantSet_iff.mp hpqN).1
  have hq_pos : (0 : ℝ) < (pq.2 : ℝ) := Nat.cast_pos.mpr hq1
  have hq1_r : (1 : ℝ) ≤ (pq.2 : ℝ) := Nat.one_le_cast.mpr hq1
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
  have hdist_le : dist y x ≤ (d : ℝ) * c' / (pq.2 : ℝ) := by
    rw [dist_eq_norm]
    have hsq : ‖y - x‖ ^ 2 ≤ ((d : ℝ) * c' / (pq.2 : ℝ)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, ((y - x) i) ^ 2
          = ∑ i : Fin d, |(y - x) i| ^ 2 := by simp [sq_abs]
        _ ≤ ∑ _i : Fin d, (c' / (pq.2 : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
            rw [abs_abs, abs_of_nonneg (div_nonneg hc'_pos.le hq_pos.le)]
            have hyi : |(y - x) i| = |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| := abs_sub_comm _ _
            rw [hyi]
            have hpow_ge : (pq.2 : ℝ) ≤ (pq.2 : ℝ) ^ (τ (Fin.castAdd m i) + 1) := by
              conv_lhs => rw [← Real.rpow_one (pq.2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hq1_r
                (by linarith [hτ_pos (Fin.castAdd m i)])
            exact (hpq_box i).le.trans
              (div_le_div_of_nonneg_left hc'_pos.le hq_pos hpow_ge)
        _ = (d : ℝ) * (c' / (pq.2 : ℝ)) ^ 2 := by simp
        _ ≤ (d : ℝ) ^ 2 * (c' / (pq.2 : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = ((d : ℝ) * c' / (pq.2 : ℝ)) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hlt_δ : (d : ℝ) * c' / (pq.2 : ℝ) < δ := by
    have hgt : (d : ℝ) * c' / δ < (pq.2 : ℝ) := by
      calc (d : ℝ) * c' / δ
          ≤ (⌈(d : ℝ) * c' / δ⌉₊ : ℝ) := Nat.le_ceil _
        _ < (q₀ : ℝ) := by exact_mod_cast Nat.lt_succ_self ⌈(d : ℝ) * c' / δ⌉₊
        _ ≤ (pq.2 : ℝ) := Nat.cast_le.mpr hq₀_le
    exact (div_lt_iff₀ hq_pos).mpr ((div_lt_iff₀ hδ_pos).mp hgt |>.trans_eq (mul_comm _ _))
  exact Metric.closedBall_subset_cthickening hxI δ
    (Metric.mem_closedBall.mpr (hdist_le.trans hlt_δ.le))

end TaylorContainment

end Papers.arxiv_2103_06822
