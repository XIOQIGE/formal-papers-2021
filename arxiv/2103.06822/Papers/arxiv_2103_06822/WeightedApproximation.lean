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

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Weighted Simultaneous Diophantine Approximation Sets and Monge Manifolds

This module develops under standard Lean axioms the geometric, Diophantine, and algebraic
foundations for weighted simultaneous Diophantine approximation on Monge-parameterized manifolds
in $\mathbb{R}^{d + m}$, following Demi Allen and Baowei Wang, *A note on weighted simultaneous
Diophantine approximation on manifolds* (`arXiv:2103.06822v1`).

Specifically, we formalize:

1. **Monge coordinate embeddings, orthogonal projections, and graphs**:
   - The orthogonal coordinate block embedding `Papers.«arxiv-2103.06822».mongeEmbed` identifying
     $\mathbb{R}^d \times \mathbb{R}^m$ with $\mathbb{R}^{d + m}$, its squared-norm Pythagoras
     identity, and coordinate distance monotonicity;
   - The $1$-Lipschitz continuous linear projection `Papers.«arxiv-2103.06822».mongeProj` onto the
     first $d$ coordinates;
   - Monge-parameterized manifolds `Papers.«arxiv-2103.06822».mongeManifold` and Hausdorff
     dimension preservation of graph embeddings `x ↦ mongeEmbed x (f x)` under Lipschitz and $C^2$
     regularity, giving $\dim_{\mathrm{H}} \mathcal{M} = d$ on nonempty open domains
     $U \subseteq \mathbb{R}^d$.
2. **Simultaneous and weighted simultaneously approximable sets**:
   - Simultaneously $\psi$-well approximable sets `Papers.«arxiv-2103.06822».wellApproxSet`,
     coordinate-weighted simultaneously $\Psi$-approximable sets
     `Papers.«arxiv-2103.06822».weightedApproxSet`, and power-law weighted sets
     `Papers.«arxiv-2103.06822».weightedPowerApproxSet`;
   - Equivalence with supremum-norm approximation for $n \ge 1$, equivalence between infinitely
     many pairs $(p, q) \in \mathbb{Z}^n \times \mathbb{N}_{\ge 1}$ and infinitely many
     denominators $q$ (`Filter.Frequently` along `Filter.atTop`), and monotonicity/antitonicity in
     the error profiles and weight exponents.
3. **Manifold Hausdorff dimension lower-bound candidates**:
   - The candidate expressions `Papers.«arxiv-2103.06822».manifoldApproxCandidate` and their
     minimum `Papers.«arxiv-2103.06822».manifoldApproxDimBound`, together with the exact algebraic
     difference from $d$ and the comparison dichotomy at $\sum_k \tau_k = 1$.

## Main declarations

- `Papers.«arxiv-2103.06822».mongeEmbed`, `Papers.«arxiv-2103.06822».mongeEmbed_inj`,
  `Papers.«arxiv-2103.06822».norm_mongeEmbed_sq`,
  `Papers.«arxiv-2103.06822».dist_left_le_dist_mongeEmbed`
- `Papers.«arxiv-2103.06822».mongeProj`, `Papers.«arxiv-2103.06822».mongeProj_mongeEmbed`,
  `Papers.«arxiv-2103.06822».lipschitzWith_one_mongeProj`
- `Papers.«arxiv-2103.06822».mongeManifold`,
  `Papers.«arxiv-2103.06822».dimH_image_mongeEmbed_of_lipschitzOnWith`,
  `Papers.«arxiv-2103.06822».dimH_image_mongeEmbed_of_contDiffOn`,
  `Papers.«arxiv-2103.06822».dimH_mongeManifold_eq`
- `Papers.«arxiv-2103.06822».wellApproxSet`, `Papers.«arxiv-2103.06822».weightedApproxSet`,
  `Papers.«arxiv-2103.06822».weightedPowerApproxSet`,
  `Papers.«arxiv-2103.06822».wellApproxSet_eq_weightedApproxSet`,
  `Papers.«arxiv-2103.06822».mem_wellApproxSet_iff_sup'_lt`,
  `Papers.«arxiv-2103.06822».mem_weightedApproxSet_iff_frequently`,
  `Papers.«arxiv-2103.06822».weightedApproxSet_mono`,
  `Papers.«arxiv-2103.06822».weightedPowerApproxSet_anti`,
  `Papers.«arxiv-2103.06822».rationalRectApproxSet`,
  `Papers.«arxiv-2103.06822».rationalRectShrunkSet`
- `Papers.«arxiv-2103.06822».manifoldApproxCandidate`,
  `Papers.«arxiv-2103.06822».manifoldApproxDimBound`,
  `Papers.«arxiv-2103.06822».manifoldApproxDimBound_le_apply`,
  `Papers.«arxiv-2103.06822».le_manifoldApproxDimBound_iff`,
  `Papers.«arxiv-2103.06822».lt_manifoldApproxDimBound_iff`,
  `Papers.«arxiv-2103.06822».manifoldApproxCandidate_sub_dim`,
  `Papers.«arxiv-2103.06822».manifoldApproxCandidate_zero_eq`,
  `Papers.«arxiv-2103.06822».manifoldApproxDimBound_le_dim_of_one_le_sum`,
  `Papers.«arxiv-2103.06822».dim_lt_manifoldApproxDimBound_of_sum_lt_one`

## Source correspondence

- `main.tex` (`arXiv:2103.06822v1`), Section 1 (lines 220–244),
  Section 2 (lines 274–278), and Subsection 3.3 `\label{proof completion section}` (lines 480–625):
  - Simultaneous and weighted approximable sets $W_n(\psi)$, $W_n(\Psi)$, $W_n(\tau)$:
    `Papers.«arxiv-2103.06822».wellApproxSet`, `Papers.«arxiv-2103.06822».weightedApproxSet`,
    `Papers.«arxiv-2103.06822».weightedPowerApproxSet`.
  - Rational rectangle $\limsup$ sets $W_{\mathbf{a}}^c$ and $W_{\mathbf{a}}^{c'}(\mathbf{t})$:
    `Papers.«arxiv-2103.06822».rationalRectApproxSet`,
    `Papers.«arxiv-2103.06822».rationalRectShrunkSet`.
  - Equation `\label{4}` (Monge parameterization $\mathcal{M} = \{(x, f(x)) : x \in \mathcal{U}\}$
    and bi-Lipschitz projection invariance of Hausdorff dimension):
    `Papers.«arxiv-2103.06822».mongeEmbed`, `Papers.«arxiv-2103.06822».mongeProj`,
    `Papers.«arxiv-2103.06822».mongeManifold`,
    `Papers.«arxiv-2103.06822».dimH_image_mongeEmbed_of_lipschitzOnWith`,
    `Papers.«arxiv-2103.06822».dimH_image_mongeEmbed_of_contDiffOn`,
    `Papers.«arxiv-2103.06822».dimH_mongeManifold_eq`.
  - Candidate Hausdorff dimension lower bound in `\label{Conjecture W}` and Subcase (i) algebra in
    `\label{subcase 1}`: `Papers.«arxiv-2103.06822».manifoldApproxCandidate`,
    `Papers.«arxiv-2103.06822».manifoldApproxDimBound`,
    `Papers.«arxiv-2103.06822».manifoldApproxCandidate_sub_dim`,
    `Papers.«arxiv-2103.06822».manifoldApproxDimBound_le_dim_of_one_le_sum`,
    `Papers.«arxiv-2103.06822».dim_lt_manifoldApproxDimBound_of_sum_lt_one`.

## Formalization notes

For $1 \le d$, positive weights $\tau_k > 0$ nonincreasing on the first $d$ coordinates, and
$\sum_{k=1}^{d+m} \tau_k < 1$,
`Papers.«arxiv-2103.06822».dim_lt_manifoldApproxDimBound_of_sum_lt_one`
shows that the candidate minimum in `\label{Conjecture W}` strictly exceeds $d$, whereas
`Papers.«arxiv-2103.06822».dimH_mongeManifold_eq` shows $\dim_{\mathrm{H}} \mathcal{M} = d$; by
contrast, `Papers.«arxiv-2103.06822».manifoldApproxDimBound_le_dim_of_one_le_sum` confirms that
the candidate minimum is at most $d$ whenever $\sum_{k=1}^{d+m} \tau_k \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

/-! ### Monge Coordinate Embedding, Orthogonal Projection, and Manifolds -/

section MongeGeometry

/-- Orthogonal block coordinate embedding `(x, y) ↦ (x₁, ..., x_d, y₁, ..., y_m)` from
`EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin m)` into `EuclideanSpace ℝ (Fin (d + m))`. -/
noncomputable def mongeEmbed {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (d + m)) :=
  WithLp.toLp 2 (Fin.addCases (fun i ↦ x i) (fun j ↦ y j))

/-- Explicit `WithLp.toLp` and `Fin.addCases` formula for `mongeEmbed`. -/
theorem mongeEmbed_def {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    mongeEmbed x y = WithLp.toLp 2 (Fin.addCases (fun i ↦ x i) (fun j ↦ y j)) :=
  rfl

/-- Evaluating `mongeEmbed x y` on a left block index `Fin.castAdd m i` recovers `x i`. -/
@[simp, grind =]
theorem mongeEmbed_castAdd {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    mongeEmbed x y (Fin.castAdd m i) = x i := by
  simp [mongeEmbed_def]

/-- Evaluating `mongeEmbed x y` on a right block index `Fin.natAdd d j` recovers `y j`. -/
@[simp, grind =]
theorem mongeEmbed_natAdd {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    mongeEmbed x y (Fin.natAdd d j) = y j := by
  simp [mongeEmbed_def]

/-- Two embedded block vectors `mongeEmbed x₁ y₁` and `mongeEmbed x₂ y₂` are equal if and only if
both coordinate blocks agree. -/
@[simp, grind =]
theorem mongeEmbed_inj {d m : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} :
    mongeEmbed x₁ y₁ = mongeEmbed x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin (d + m)) ↦ z (Fin.castAdd m i)) h
    · ext j
      simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin (d + m)) ↦ z (Fin.natAdd d j)) h
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma mongeEmbed_add {d m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    mongeEmbed (x₁ + x₂) (y₁ + y₂) = mongeEmbed x₁ y₁ + mongeEmbed x₂ y₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma mongeEmbed_sub {d m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    mongeEmbed (x₁ - x₂) (y₁ - y₂) = mongeEmbed x₁ y₁ - mongeEmbed x₂ y₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma mongeEmbed_smul {d m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    mongeEmbed (c • x) (c • y) = c • mongeEmbed x y := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- The squared Euclidean norm of `mongeEmbed x y` decomposes as `‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_mongeEmbed_sq {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖mongeEmbed x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
  simp

/-- Embedding `(x, y)` into `ℝ^{d + m}` does not decrease the Euclidean distance between first
components. -/
theorem dist_left_le_dist_mongeEmbed {d m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    dist x₁ x₂ ≤ dist (mongeEmbed x₁ y₁) (mongeEmbed x₂ y₂) := by
  rw [dist_eq_norm, dist_eq_norm, ← mongeEmbed_sub]
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ ‖mongeEmbed (x₁ - x₂) (y₁ - y₂)‖ ^ 2 := by
    rw [norm_mongeEmbed_sq]
    linarith [sq_nonneg ‖y₁ - y₂‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuous linear orthogonal projection from `EuclideanSpace ℝ (Fin (d + m))` onto the first
`d` coordinates `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mongeProj (d m : ℕ) :
    EuclideanSpace ℝ (Fin (d + m)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ z (Fin.castAdd m i))
      map_add' := fun z₁ z₂ ↦ by ext i; simp
      map_smul' := fun c z ↦ by ext i; simp }
    1
    (fun z ↦ by
      rw [one_mul]
      have hsq :
          ‖(WithLp.toLp 2 (fun i : Fin d ↦ z (Fin.castAdd m i)) :
              EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
        dsimp only
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖z (Fin.natAdd d j)‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

/-- Explicit formula for `mongeProj d m` applied to a vector `z`. -/
theorem mongeProj_def (d m : ℕ) (z : EuclideanSpace ℝ (Fin (d + m))) :
    mongeProj d m z = WithLp.toLp 2 (fun i : Fin d ↦ z (Fin.castAdd m i)) :=
  rfl

/-- Coordinatewise evaluation of `mongeProj d m z` at `i : Fin d`. -/
@[simp, grind =]
theorem mongeProj_apply {d m : ℕ} (z : EuclideanSpace ℝ (Fin (d + m))) (i : Fin d) :
    mongeProj d m z i = z (Fin.castAdd m i) :=
  rfl

/-- `mongeProj d m` is a left inverse to `mongeEmbed · y` for every `y`. -/
@[simp, grind =]
theorem mongeProj_mongeEmbed {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    mongeProj d m (mongeEmbed x y) = x := by
  ext i
  simp

/-- The coordinate projection `mongeProj d m` is `1`-Lipschitz. -/
theorem lipschitzWith_one_mongeProj (d m : ℕ) :
    LipschitzWith 1 (mongeProj d m) := by
  refine (mongeProj d m).lipschitzWith.weaken ?_
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The Monge-parameterized manifold `{(x, f(x)) : x ∈ U} ⊆ ℝ^{d + m}` over a subset `U ⊆ ℝ^d`
defined as the graph image of `f : ℝ^d → ℝ^m` under `mongeEmbed`. -/
noncomputable def mongeManifold {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin (d + m))) :=
  (fun x ↦ mongeEmbed x (f x)) '' U

/-- Explicit set-image definition of `mongeManifold`. -/
theorem mongeManifold_def {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    mongeManifold U f = (fun x ↦ mongeEmbed x (f x)) '' U :=
  rfl

/-- Membership characterization for `mongeManifold U f`. -/
@[simp, grind =]
theorem mem_mongeManifold_iff {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin (d + m))} :
    z ∈ mongeManifold U f ↔ ∃ x ∈ U, mongeEmbed x (f x) = z :=
  Iff.rfl

private noncomputable def mongeInl (d m : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + m)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mongeEmbed x 0
      map_add' := fun x₁ x₂ ↦ by simpa using mongeEmbed_add x₁ x₂ 0 0
      map_smul' := fun c x ↦ by simpa using mongeEmbed_smul c x 0 }
    1
    (fun x ↦ by
      rw [one_mul]
      have hsq : ‖mongeEmbed x (0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 = ‖x‖ ^ 2 := by
        simp [norm_mongeEmbed_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)

private noncomputable def mongeInr (d m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (d + m)) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ mongeEmbed 0 y
      map_add' := fun y₁ y₂ ↦ by simpa using mongeEmbed_add 0 0 y₁ y₂
      map_smul' := fun c y ↦ by simpa using mongeEmbed_smul c 0 y }
    1
    (fun y ↦ by
      rw [one_mul]
      have hsq : ‖mongeEmbed (0 : EuclideanSpace ℝ (Fin d)) y‖ ^ 2 = ‖y‖ ^ 2 := by
        simp [norm_mongeEmbed_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)

private lemma mongeInl_add_mongeInr {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    mongeInl d m x + mongeInr d m y = mongeEmbed x y := by
  simpa [mongeInl, mongeInr] using (mongeEmbed_add x 0 0 y).symm

private lemma dimH_le_dimH_image_mongeEmbed {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    dimH S ≤ dimH ((fun x ↦ mongeEmbed x (f x)) '' S) := by
  have himg : mongeProj d m '' ((fun x ↦ mongeEmbed x (f x)) '' S) = S := by
    ext x
    simp
  simpa only [himg] using
    (lipschitzWith_one_mongeProj d m).dimH_image_le
      ((fun x ↦ mongeEmbed x (f x)) '' S)

/-- If `f : ℝ^d → ℝ^m` is Lipschitz on `S ⊆ ℝ^d`, then the Monge graph map
`x ↦ mongeEmbed x (f x)` preserves the Hausdorff dimension of `S`. -/
theorem dimH_image_mongeEmbed_of_lipschitzOnWith {d m : ℕ} {K : ℝ≥0}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hf : LipschitzOnWith K f S) :
    dimH ((fun x ↦ mongeEmbed x (f x)) '' S) = dimH S := by
  refine le_antisymm ?_ (dimH_le_dimH_image_mongeEmbed S f)
  have hlip_inl : LipschitzWith 1 (mongeInl d m) :=
    (mongeInl d m).lipschitzWith.weaken (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hlip_inr : LipschitzWith 1 (mongeInr d m) :=
    (mongeInr d m).lipschitzWith.weaken (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hlip : LipschitzOnWith (1 + 1 * K) (fun x ↦ mongeEmbed x (f x)) S := by
    simpa only [Function.comp_apply, mongeInl_add_mongeInr] using
      hlip_inl.lipschitzOnWith.add (hlip_inr.comp_lipschitzOnWith hf)
  exact hlip.dimH_image_le

/-- If `f : ℝ^d → ℝ^m` is $C^2$ on an open set `U ⊆ ℝ^d`, then for every subset `S ⊆ U` the Monge
graph map `x ↦ mongeEmbed x (f x)` preserves the Hausdorff dimension of `S`. -/
theorem dimH_image_mongeEmbed_of_contDiffOn {d m : ℕ}
    {U S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hSU : S ⊆ U) :
    dimH ((fun x ↦ mongeEmbed x (f x)) '' S) = dimH S := by
  refine le_antisymm ?_ (dimH_le_dimH_image_mongeEmbed S f)
  have hdiff : DifferentiableOn ℝ (fun x ↦ mongeEmbed x (f x)) S := by
    intro x hx
    have hf_at : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by decide)
    have hg_at : DifferentiableAt ℝ (fun z ↦ mongeInl d m z + mongeInr d m (f z)) x :=
      (mongeInl d m).differentiableAt.add ((mongeInr d m).differentiableAt.comp x hf_at)
    simpa only [mongeInl_add_mongeInr] using hg_at.differentiableWithinAt
  exact hdiff.dimH_image_le

/-- The Hausdorff dimension of a $C^2$ Monge manifold `mongeManifold U f` over a nonempty open set
`U ⊆ ℝ^d` equals `d`. -/
theorem dimH_mongeManifold_eq {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hU_ne : U.Nonempty) (hf : ContDiffOn ℝ 2 f U) :
    dimH (mongeManifold U f) = (d : ℝ≥0∞) := by
  rw [mongeManifold_def, dimH_image_mongeEmbed_of_contDiffOn hU hf Subset.rfl]
  obtain ⟨x, hx⟩ := hU_ne
  rw [Real.dimH_of_mem_nhds (hU.mem_nhds hx), finrank_euclideanSpace_fin]

end MongeGeometry

/-! ### Simultaneous and Weighted Simultaneously Approximable Sets -/

section ApproximableSets

/-- The set `W_n(ψ)` of simultaneously `ψ`-well approximable points in `ℝ^n`: points `x` admitting
infinitely many pairs `(p, q) ∈ ℤ^n × ℕ` with `1 ≤ q` and `|q x_i - p_i| < ψ(q)` for all `i`. -/
def wellApproxSet (n : ℕ) (ψ : ℕ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | {pq : (Fin n → ℤ) × ℕ |
    1 ≤ pq.2 ∧ ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < ψ pq.2}.Infinite}

/-- The set `W_n(Ψ)` of weighted simultaneously `Ψ`-approximable points in `ℝ^n`: points `x`
admitting infinitely many pairs `(p, q) ∈ ℤ^n × ℕ` with `1 ≤ q` and `|q x_i - p_i| < Ψ(q, i)`
for all `i`. -/
def weightedApproxSet (n : ℕ) (Ψ : ℕ → Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | {pq : (Fin n → ℤ) × ℕ |
    1 ≤ pq.2 ∧ ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < Ψ pq.2 i}.Infinite}

/-- The power-weighted simultaneously approximable set
`W_n(τ) = W_n(q ↦ (q^{-τ₁}, ..., q^{-τ_n}))` in `ℝ^n` associated with weights `τ : Fin n → ℝ`. -/
noncomputable def weightedPowerApproxSet (n : ℕ) (τ : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  weightedApproxSet n (fun q i ↦ (q : ℝ) ^ (-τ i))

/-- Explicit set-builder formula for `wellApproxSet`. -/
theorem wellApproxSet_def (n : ℕ) (ψ : ℕ → ℝ) :
    wellApproxSet n ψ = {x | {pq : (Fin n → ℤ) × ℕ |
      1 ≤ pq.2 ∧ ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < ψ pq.2}.Infinite} :=
  rfl

/-- Explicit set-builder formula for `weightedApproxSet`. -/
theorem weightedApproxSet_def (n : ℕ) (Ψ : ℕ → Fin n → ℝ) :
    weightedApproxSet n Ψ = {x | {pq : (Fin n → ℤ) × ℕ |
      1 ≤ pq.2 ∧ ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < Ψ pq.2 i}.Infinite} :=
  rfl

/-- Explicit definition of `weightedPowerApproxSet` in terms of `weightedApproxSet`. -/
theorem weightedPowerApproxSet_def (n : ℕ) (τ : Fin n → ℝ) :
    weightedPowerApproxSet n τ = weightedApproxSet n (fun q i ↦ (q : ℝ) ^ (-τ i)) :=
  rfl

/-- Membership characterization for `wellApproxSet n ψ`. -/
@[simp, grind =]
theorem mem_wellApproxSet_iff {n : ℕ} {ψ : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ wellApproxSet n ψ ↔
      {pq : (Fin n → ℤ) × ℕ |
        1 ≤ pq.2 ∧ ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < ψ pq.2}.Infinite :=
  Iff.rfl

/-- Membership characterization for `weightedApproxSet n Ψ`. -/
@[simp, grind =]
theorem mem_weightedApproxSet_iff {n : ℕ} {Ψ : ℕ → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ weightedApproxSet n Ψ ↔
      {pq : (Fin n → ℤ) × ℕ |
        1 ≤ pq.2 ∧ ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < Ψ pq.2 i}.Infinite :=
  Iff.rfl

/-- Membership characterization for `weightedPowerApproxSet n τ`. -/
@[simp, grind =]
theorem mem_weightedPowerApproxSet_iff {n : ℕ} {τ : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ weightedPowerApproxSet n τ ↔
      {pq : (Fin n → ℤ) × ℕ | 1 ≤ pq.2 ∧
        ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < (pq.2 : ℝ) ^ (-τ i)}.Infinite :=
  Iff.rfl

/-- Classical simultaneous `ψ`-approximation coincides with weighted simultaneous approximation
with constant coordinate profile `q ↦ (ψ(q), ..., ψ(q))`. -/
theorem wellApproxSet_eq_weightedApproxSet (n : ℕ) (ψ : ℕ → ℝ) :
    wellApproxSet n ψ = weightedApproxSet n (fun q _ ↦ ψ q) :=
  rfl

/-- For `1 ≤ n`, membership in `wellApproxSet n ψ` is equivalent to infinitely many pairs
`(p, q) ∈ ℤ^n × ℕ` with `1 ≤ q` satisfying `max_{i} |q x_i - p_i| < ψ(q)`. -/
theorem mem_wellApproxSet_iff_sup'_lt {n : ℕ} (hn : 1 ≤ n) {ψ : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ wellApproxSet n ψ ↔
      {pq : (Fin n → ℤ) × ℕ | 1 ≤ pq.2 ∧
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
          (fun i : Fin n ↦ |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)|) < ψ pq.2}.Infinite := by
  simp only [mem_wellApproxSet_iff, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]

/-- Membership in `weightedApproxSet n Ψ` is equivalent to the existence of infinitely many
denominators `q ∈ ℕ` (`∃ᶠ q in Filter.atTop`) with `1 ≤ q` admitting an integer numerator vector
`p : Fin n → ℤ` satisfying `|q x_i - p_i| < Ψ(q, i)` for every coordinate `i`. -/
theorem mem_weightedApproxSet_iff_frequently {n : ℕ} {Ψ : ℕ → Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ weightedApproxSet n Ψ ↔
      ∃ᶠ q : ℕ in Filter.atTop,
        1 ≤ q ∧ ∃ p : Fin n → ℤ, ∀ i : Fin n, |(q : ℝ) * x i - (p i : ℝ)| < Ψ q i := by
  rw [mem_weightedApproxSet_iff, Nat.frequently_atTop_iff_infinite]
  let S : Set ((Fin n → ℤ) × ℕ) :=
    {pq | 1 ≤ pq.2 ∧ ∀ i : Fin n, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| < Ψ pq.2 i}
  let Qset : Set ℕ :=
    {q | 1 ≤ q ∧ ∃ p : Fin n → ℤ, ∀ i : Fin n, |(q : ℝ) * x i - (p i : ℝ)| < Ψ q i}
  change S.Infinite ↔ Qset.Infinite
  constructor
  · intro hS hQfin
    apply hS
    let box : ℕ → Set (Fin n → ℤ) := fun q ↦
      Set.pi Set.univ fun i : Fin n ↦
        Set.Icc ⌊(q : ℝ) * x i - Ψ q i⌋ ⌈(q : ℝ) * x i + Ψ q i⌉
    have hbox_fin : ∀ q : ℕ, (box q).Finite := fun q ↦
      Set.Finite.pi fun i ↦ Set.finite_Icc _ _
    have hsub : S ⊆ ⋃ q ∈ Qset, box q ×ˢ ({q} : Set ℕ) := by
      rintro ⟨p, q⟩ ⟨hq1, hpq⟩
      have hq_mem : q ∈ Qset := ⟨hq1, p, hpq⟩
      refine Set.mem_biUnion hq_mem ⟨fun i _ ↦ ?_, rfl⟩
      have habs := abs_lt.mp (hpq i)
      have hlo : (q : ℝ) * x i - Ψ q i ≤ (p i : ℝ) := by linarith
      have hhi : (p i : ℝ) ≤ (q : ℝ) * x i + Ψ q i := by linarith
      exact ⟨(Int.floor_mono hlo).trans_eq (Int.floor_intCast (p i)),
        (Int.ceil_intCast (p i)).symm.trans_le (Int.ceil_mono hhi)⟩
    exact (hQfin.biUnion fun q _ ↦ (hbox_fin q).prod (Set.finite_singleton q)).subset hsub
  · intro hQ hSfin
    apply hQ
    have himg : Prod.snd '' S = Qset := by
      ext q
      constructor
      · rintro ⟨⟨p, _⟩, ⟨hq1, hpq⟩, rfl⟩
        exact ⟨hq1, p, hpq⟩
      · rintro ⟨hq1, p, hpq⟩
        exact ⟨(p, q), ⟨hq1, hpq⟩, rfl⟩
    rw [← himg]
    exact hSfin.image Prod.snd

/-- Coordinatewise monotonicity of `weightedApproxSet`: if `Ψ₁ q i ≤ Ψ₂ q i` for all `1 ≤ q` and
`i`, then `weightedApproxSet n Ψ₁ ⊆ weightedApproxSet n Ψ₂`. -/
theorem weightedApproxSet_mono {n : ℕ} {Ψ₁ Ψ₂ : ℕ → Fin n → ℝ}
    (hΨ : ∀ q, 1 ≤ q → ∀ i, Ψ₁ q i ≤ Ψ₂ q i) :
    weightedApproxSet n Ψ₁ ⊆ weightedApproxSet n Ψ₂ := by
  intro x hx
  rw [mem_weightedApproxSet_iff] at hx ⊢
  refine hx.mono ?_
  rintro ⟨p, q⟩ ⟨hq, hpq⟩
  exact ⟨hq, fun i ↦ (hpq i).trans_le (hΨ q hq i)⟩

/-- Increasing the weight exponents `τ₁ ≤ τ₂` shrinks the power-weighted approximable set
`weightedPowerApproxSet n τ₂ ⊆ weightedPowerApproxSet n τ₁`. -/
theorem weightedPowerApproxSet_anti {n : ℕ} {τ₁ τ₂ : Fin n → ℝ}
    (hτ : ∀ i, τ₁ i ≤ τ₂ i) :
    weightedPowerApproxSet n τ₂ ⊆ weightedPowerApproxSet n τ₁ := by
  rw [weightedPowerApproxSet_def, weightedPowerApproxSet_def]
  refine weightedApproxSet_mono fun q hq i ↦ ?_
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  exact Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (hτ i))

/-- The rational rectangle $\limsup$ set $W_{\mathbf{a}}^c \subseteq \mathcal{U}$ of points
$x \in \mathcal{U} \subseteq \mathbb{R}^n$ satisfying $|x_i - p_i / q| < c / q^{a_i}$ for all
$i : \mathrm{Fin}\, n$ for infinitely many pairs $(p, q) \in \mathbb{Z}^n \times \mathbb{N}$ with
$1 \le q$. -/
def rationalRectApproxSet {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ)
    (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ U |
    {pq : (Fin n → ℤ) × ℕ |
      1 ≤ pq.2 ∧ ∀ i : Fin n, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)}.Infinite}

/-- Explicit set-builder formula for `rationalRectApproxSet`. -/
theorem rationalRectApproxSet_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ)
    (c : ℝ) :
    rationalRectApproxSet U a c =
      {x ∈ U |
        {pq : (Fin n → ℤ) × ℕ |
          1 ≤ pq.2 ∧
            ∀ i : Fin n, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)}.Infinite} :=
  rfl

/-- Membership characterization for `rationalRectApproxSet U a c`. -/
@[simp, grind =]
theorem mem_rationalRectApproxSet_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin n → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rationalRectApproxSet U a c ↔
      x ∈ U ∧
      {pq : (Fin n → ℤ) × ℕ |
        1 ≤ pq.2 ∧
          ∀ i : Fin n, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c / (pq.2 : ℝ) ^ (a i)}.Infinite :=
  Iff.rfl

/-- The shrunk rational rectangle $\limsup$ set $W_{\mathbf{a}}^{c'}(\mathbf{t}) \subseteq
\mathcal{U}$ of points $x \in \mathcal{U} \subseteq \mathbb{R}^n$ satisfying
$|x_i - p_i / q| < c' / q^{a_i + t_i}$ for all $i : \mathrm{Fin}\, n$ for infinitely many pairs
$(p, q) \in \mathbb{Z}^n \times \mathbb{N}$ with $1 \le q$. -/
def rationalRectShrunkSet {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (a t : Fin n → ℝ)
    (c' : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  rationalRectApproxSet U (fun i ↦ a i + t i) c'

/-- Explicit formula for `rationalRectShrunkSet` in terms of `rationalRectApproxSet`. -/
theorem rationalRectShrunkSet_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (a t : Fin n → ℝ)
    (c' : ℝ) :
    rationalRectShrunkSet U a t c' = rationalRectApproxSet U (fun i ↦ a i + t i) c' :=
  rfl

/-- Membership characterization for `rationalRectShrunkSet U a t c'`. -/
@[simp, grind =]
theorem mem_rationalRectShrunkSet_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {a t : Fin n → ℝ} {c' : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rationalRectShrunkSet U a t c' ↔
      x ∈ U ∧
      {pq : (Fin n → ℤ) × ℕ |
        1 ≤ pq.2 ∧
          ∀ i : Fin n,
            |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < c' / (pq.2 : ℝ) ^ (a i + t i)}.Infinite :=
  Iff.rfl

end ApproximableSets

/-! ### Manifold Dimension Lower-Bound Candidates and Algebraic Dichotomy -/

section DimensionBound

/-- The `i`-th candidate dimension expression
`((d + m) + 1 + ∑_{k ≥ i} (τ_i - τ_k)) / (τ_i + 1) - m` for `W_{d + m}(τ) ∩ M`. -/
noncomputable def manifoldApproxCandidate (d m : ℕ) (τ : Fin (d + m) → ℝ) (i : Fin d) : ℝ :=
  ((d + m : ℝ) + 1 +
    ∑ k : Fin (d + m), if i.val ≤ k.val then τ (Fin.castAdd m i) - τ k else 0) /
      (τ (Fin.castAdd m i) + 1) - (m : ℝ)

/-- Minimum over `i : Fin d` of `manifoldApproxCandidate d m τ i` (equal to `0` when `d = 0`). -/
noncomputable def manifoldApproxDimBound (d m : ℕ) (τ : Fin (d + m) → ℝ) : ℝ :=
  if hd : d = 0 then 0
  else
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    Finset.univ.inf' Finset.univ_nonempty (manifoldApproxCandidate d m τ)

/-- Explicit formula for `manifoldApproxCandidate`. -/
theorem manifoldApproxCandidate_def (d m : ℕ) (τ : Fin (d + m) → ℝ) (i : Fin d) :
    manifoldApproxCandidate d m τ i =
      ((d + m : ℝ) + 1 +
        ∑ k : Fin (d + m), if i.val ≤ k.val then τ (Fin.castAdd m i) - τ k else 0) /
          (τ (Fin.castAdd m i) + 1) - (m : ℝ) :=
  rfl

/-- Explicit formula for `manifoldApproxDimBound`. -/
theorem manifoldApproxDimBound_def (d m : ℕ) (τ : Fin (d + m) → ℝ) :
    manifoldApproxDimBound d m τ =
      if hd : d = 0 then 0
      else
        let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
        Finset.univ.inf' Finset.univ_nonempty (manifoldApproxCandidate d m τ) :=
  rfl

/-- At manifold dimension `d = 0`, `manifoldApproxDimBound 0 m τ` evaluates to `0`. -/
@[simp, grind =]
theorem manifoldApproxDimBound_zero (m : ℕ) (τ : Fin (0 + m) → ℝ) :
    manifoldApproxDimBound 0 m τ = 0 := by
  simp [manifoldApproxDimBound_def]

/-- Every candidate `manifoldApproxCandidate d m τ i` bounds `manifoldApproxDimBound d m τ` from
above. -/
theorem manifoldApproxDimBound_le_apply (d m : ℕ) (τ : Fin (d + m) → ℝ) (i : Fin d) :
    manifoldApproxDimBound d m τ ≤ manifoldApproxCandidate d m τ i := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact i.elim0
  simp only [manifoldApproxDimBound_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- For `1 ≤ d`, a real bound `c` is at most `manifoldApproxDimBound d m τ` if and only if it is at
most `manifoldApproxCandidate d m τ i` for every `i : Fin d`. -/
theorem le_manifoldApproxDimBound_iff {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ} {c : ℝ} :
    c ≤ manifoldApproxDimBound d m τ ↔ ∀ i : Fin d, c ≤ manifoldApproxCandidate d m τ i := by
  have hd0 : d ≠ 0 := by omega
  simp [manifoldApproxDimBound_def, hd0]

/-- For `1 ≤ d`, a real bound `c` is strictly less than `manifoldApproxDimBound d m τ` if and only
if it is strictly less than `manifoldApproxCandidate d m τ i` for every `i : Fin d`. -/
theorem lt_manifoldApproxDimBound_iff {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ} {c : ℝ} :
    c < manifoldApproxDimBound d m τ ↔ ∀ i : Fin d, c < manifoldApproxCandidate d m τ i := by
  have hd0 : d ≠ 0 := by omega
  simp [manifoldApproxDimBound_def, hd0]

private lemma card_filter_val_lt {N r : ℕ} (hr : r ≤ N) :
    (Finset.univ.filter (fun k : Fin N ↦ k.val < r)).card = r := by
  have hmap :
      Finset.map (Fin.castLEEmb hr) (Finset.univ : Finset (Fin r)) =
        Finset.univ.filter (fun k : Fin N ↦ k.val < r) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Finset.mem_filter]
    exact ⟨by rintro ⟨j, rfl⟩; exact j.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, by ext; rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_fin]

private lemma sum_ite_val_lt_const {N r : ℕ} (hr : r ≤ N) (c : ℝ) :
    (∑ k : Fin N, if k.val < r then c else 0) = (r : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_val_lt hr, nsmul_eq_mul]

private lemma sum_ite_val_ge_const {N r : ℕ} (hr : r ≤ N) (c : ℝ) :
    (∑ k : Fin N, if r ≤ k.val then c else 0) = ((N : ℝ) - (r : ℝ)) * c := by
  have hsum :
      (∑ k : Fin N, if k.val < r then c else 0) +
          (∑ k : Fin N, if r ≤ k.val then c else 0) = (N : ℝ) * c := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _ : Fin N, c
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val < r
      · have hnot : ¬ r ≤ k.val := not_le.mpr hk
        simp [hk, hnot]
      · have hle : r ≤ k.val := not_lt.mp hk
        simp [hk, hle]
    · simp [nsmul_eq_mul]
  rw [sum_ite_val_lt_const hr c] at hsum
  linarith

/-- Exact algebraic expression for the difference `manifoldApproxCandidate d m τ i - d` when
`τ (Fin.castAdd m i) + 1 ≠ 0`. -/
theorem manifoldApproxCandidate_sub_dim {d m : ℕ} {τ : Fin (d + m) → ℝ} (i : Fin d)
    (hτ : τ (Fin.castAdd m i) + 1 ≠ 0) :
    manifoldApproxCandidate d m τ i - (d : ℝ) =
      (1 - (i.val : ℝ) * τ (Fin.castAdd m i) -
        ∑ k : Fin (d + m), if i.val ≤ k.val then τ k else 0) /
          (τ (Fin.castAdd m i) + 1) := by
  have hi : i.val ≤ d + m := i.isLt.le.trans (Nat.le_add_right d m)
  have hsplit :
      (∑ k : Fin (d + m), if i.val ≤ k.val then τ (Fin.castAdd m i) - τ k else 0) =
        (((d + m : ℕ) : ℝ) - (i.val : ℝ)) * τ (Fin.castAdd m i) -
          ∑ k : Fin (d + m), if i.val ≤ k.val then τ k else 0 := by
    have hcongr :
        (∑ k : Fin (d + m), if i.val ≤ k.val then τ (Fin.castAdd m i) - τ k else 0) =
          ∑ k : Fin (d + m),
            ((if i.val ≤ k.val then τ (Fin.castAdd m i) else 0) -
              (if i.val ≤ k.val then τ k else 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hcongr, Finset.sum_sub_distrib, sum_ite_val_ge_const hi]
  rw [manifoldApproxCandidate_def, hsplit]
  push_cast at *
  field_simp [hτ]
  ring

/-- Formula for the `0`-th candidate `manifoldApproxCandidate d m τ ⟨0, hd⟩` when `1 ≤ d` and
`τ (Fin.castAdd m ⟨0, hd⟩) + 1 ≠ 0`. -/
theorem manifoldApproxCandidate_zero_eq {d m : ℕ} {τ : Fin (d + m) → ℝ} (hd : 1 ≤ d)
    (hτ : τ (Fin.castAdd m ⟨0, hd⟩) + 1 ≠ 0) :
    manifoldApproxCandidate d m τ ⟨0, hd⟩ =
      (d : ℝ) + (1 - ∑ k : Fin (d + m), τ k) / (τ (Fin.castAdd m ⟨0, hd⟩) + 1) := by
  have hsub := manifoldApproxCandidate_sub_dim (⟨0, hd⟩ : Fin d) hτ
  simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.zero_le, ↓reduceIte] at hsub
  linarith

/-- When `1 ≤ d`, `0 < τ₀ + 1`, and `1 ≤ ∑ k, τ k`, the candidate minimum
`manifoldApproxDimBound d m τ` does not exceed the manifold dimension `d`. -/
theorem manifoldApproxDimBound_le_dim_of_one_le_sum {d m : ℕ} {τ : Fin (d + m) → ℝ}
    (hd : 1 ≤ d) (hτ : 0 < τ (Fin.castAdd m ⟨0, hd⟩) + 1)
    (hsum : 1 ≤ ∑ k : Fin (d + m), τ k) :
    manifoldApproxDimBound d m τ ≤ (d : ℝ) := by
  have hle := manifoldApproxDimBound_le_apply d m τ ⟨0, hd⟩
  rw [manifoldApproxCandidate_zero_eq hd hτ.ne'] at hle
  have hdiv : (1 - ∑ k : Fin (d + m), τ k) / (τ (Fin.castAdd m ⟨0, hd⟩) + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
  linarith

/-- When `1 ≤ d`, all weights `τ k` are positive, `τ` is nonincreasing on the first `d`
coordinates, and `∑ k, τ k < 1`, the candidate minimum `manifoldApproxDimBound d m τ` strictly
exceeds the manifold dimension `d`. -/
theorem dim_lt_manifoldApproxDimBound_of_sum_lt_one {d m : ℕ} {τ : Fin (d + m) → ℝ}
    (hd : 1 ≤ d) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hsum : ∑ k : Fin (d + m), τ k < 1) :
    (d : ℝ) < manifoldApproxDimBound d m τ := by
  have hd0 : d ≠ 0 := by omega
  simp only [manifoldApproxDimBound_def, hd0, ↓reduceDIte]
  rw [Finset.lt_inf'_iff]
  intro i _
  have hden_pos : 0 < τ (Fin.castAdd m i) + 1 := by linarith [hτ_pos (Fin.castAdd m i)]
  have hi_le : i.val ≤ d + m := i.isLt.le.trans (Nat.le_add_right d m)
  have hpart_le :
      (i.val : ℝ) * τ (Fin.castAdd m i) +
          (∑ k : Fin (d + m), if i.val ≤ k.val then τ k else 0) ≤
        ∑ k : Fin (d + m), τ k := by
    rw [← sum_ite_val_lt_const (N := d + m) hi_le (τ (Fin.castAdd m i)), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k.val < i.val
    · have hnot : ¬ i.val ≤ k.val := not_le.mpr hk
      simp only [hk, hnot, ↓reduceIte, add_zero]
      let j : Fin d := ⟨k.val, hk.trans i.isLt⟩
      have hji : j ≤ i := hk.le
      have hjk : Fin.castAdd m j = k := by ext; rfl
      simpa only [hjk] using hτ_anti hji
    · have hle_ik : i.val ≤ k.val := not_lt.mp hk
      simp only [hk, hle_ik, ↓reduceIte, zero_add, le_rfl]
  have hpos_diff : 0 < manifoldApproxCandidate d m τ i - (d : ℝ) := by
    rw [manifoldApproxCandidate_sub_dim i hden_pos.ne']
    exact div_pos (by linarith) hden_pos
  linarith

end DimensionBound

end Papers.arxiv_2103_06822
