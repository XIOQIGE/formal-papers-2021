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

public import Papers.arxiv_2106_10475.Caloric
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Paraboloid Region, Caloric Bowls, and the Caloric Maximum Principle

This module formalizes the parabolic domain geometry (the upward paraboloid $P$, caloric bowls
$B(z_0, r)$, normal boundaries $\partial_n B(z_0, r)$, top disks $\mathrm{top}(B)$, upper-open
bowls $\hat{B}$, and the Euclidean topological basis $\mathscr{B}$) together with the classical
caloric maximum, minimum, and uniqueness principles (`arXiv:2106.10475v1`, Sections 1–2 and
Appendix B).

## Main declarations

* `Papers.arxiv_2106_10475.caloricParaboloidRegion`,
  `Papers.arxiv_2106_10475.caloricParaboloidBoundary`: the upward paraboloid
  $P = \{(x, t) : |x|^2 < t\}$ and its boundary $\partial P = \{t = |x|^2\}$.
* `Papers.arxiv_2106_10475.caloricBowl`, `Papers.arxiv_2106_10475.caloricNormalBoundary`,
  `Papers.arxiv_2106_10475.caloricBowlTop`, `Papers.arxiv_2106_10475.caloricBowlHat`:
  caloric bowls $B(z_0, r)$, normal boundaries $\partial_n B(z_0, r)$, top disks $\mathrm{top}(B)$,
  and $\hat{B} = \overline{B} \setminus \partial_n B = B \cup \mathrm{top}(B)$.
* `Papers.arxiv_2106_10475.caloricBowlBasis`,
  `Papers.arxiv_2106_10475.isTopologicalBasis_caloricBowlBasis`: the family $\mathscr{B}$ of
  caloric bowls forms a topological basis of $\mathbb{R}^{N+1}$.
* `Papers.arxiv_2106_10475.le_on_caloricBowl_of_heatOp_nonneg`,
  `Papers.arxiv_2106_10475.ge_on_caloricBowl_of_heatOp_nonpos`,
  `Papers.arxiv_2106_10475.abs_le_on_closure_caloricBowl_of_isCaloricOn`,
  `Papers.arxiv_2106_10475.eqOn_zero_caloricParaboloidRegion_of_isCaloricOn`: classical caloric
  maximum, minimum, and uniqueness principles on caloric bowls and on $P$.

## Source correspondence

* Section 1 (`dirichlet.tex`, lines 126–146): paraboloid $P$
  and $\partial P$, and vanishing on $P$ from vanishing on $\partial P$.
* Section 2 (`dirichlet.tex`, lines 150–194): caloric bowls $B(z_0, r)$, normal boundary
  $\partial_n B(z_0, r)$, translation identity $B(z_0, r) = z_0 + B(0, r)$, Euclidean topological
  basis $\mathscr{B}$, and maximum-principle bounds on $B \cup \partial_n B$ and $\overline{B}$.
* Appendix B (`dirichlet.tex`, lines 380–393): $\hat{B} = \overline{B} \setminus \partial_n B$,
  $\mathrm{top}(B) = \partial B \setminus \partial_n B$, $\hat{B} = B \cup \mathrm{top}(B)$, and
  $\hat{B} \subseteq 2B$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Paraboloid Region $P$ and Boundary $\partial P$ -/

/-- The open upward paraboloid region $P = \{(x, t) \in \mathbb{R}^N \times \mathbb{R} :
|x|^2 < t\}$. -/
def caloricParaboloidRegion (N : ℕ) : Set (SpaceTime N) :=
  {z | ‖z.1‖ ^ 2 < z.2}

/-- Set-level unfolding of `caloricParaboloidRegion`. -/
theorem caloricParaboloidRegion_def (N : ℕ) :
    caloricParaboloidRegion N = {z | ‖z.1‖ ^ 2 < z.2} := by
  rw [caloricParaboloidRegion]

@[simp, grind =]
theorem mem_caloricParaboloidRegion_iff {N : ℕ} {z : SpaceTime N} :
    z ∈ caloricParaboloidRegion N ↔ ‖z.1‖ ^ 2 < z.2 := by
  rw [caloricParaboloidRegion, mem_ofPred_eq]

/-- The paraboloid region $P$ is open in $\mathbb{R}^N \times \mathbb{R}$. -/
theorem isOpen_caloricParaboloidRegion (N : ℕ) : IsOpen (caloricParaboloidRegion N) := by
  rw [caloricParaboloidRegion_def]
  exact isOpen_lt (continuous_fst.norm.pow 2) continuous_snd

/-- The paraboloid region $P$ is nonempty in every spatial dimension $N \ge 0$. -/
theorem nonempty_caloricParaboloidRegion (N : ℕ) : (caloricParaboloidRegion N).Nonempty :=
  ⟨(0, 1), by simp⟩

/-- The paraboloid polynomial $w(x, t) = t - |x|^2$ is strictly positive on $P$. -/
theorem caloricParaboloidPoly_pos_of_mem_region {N : ℕ} {z : SpaceTime N}
    (hz : z ∈ caloricParaboloidRegion N) : 0 < caloricParaboloidPoly N z := by
  rw [caloricParaboloidPoly_apply]
  exact sub_pos.mpr (mem_caloricParaboloidRegion_iff.mp hz)

/-- The paraboloid boundary $\partial P = \{(x, t) \in \mathbb{R}^N \times \mathbb{R} :
t = |x|^2\}$. -/
def caloricParaboloidBoundary (N : ℕ) : Set (SpaceTime N) :=
  {z | z.2 = ‖z.1‖ ^ 2}

/-- Set-level unfolding of `caloricParaboloidBoundary`. -/
theorem caloricParaboloidBoundary_def (N : ℕ) :
    caloricParaboloidBoundary N = {z | z.2 = ‖z.1‖ ^ 2} := by
  rw [caloricParaboloidBoundary]

@[simp, grind =]
theorem mem_caloricParaboloidBoundary_iff {N : ℕ} {z : SpaceTime N} :
    z ∈ caloricParaboloidBoundary N ↔ z.2 = ‖z.1‖ ^ 2 := by
  rw [caloricParaboloidBoundary, mem_ofPred_eq]

/-- The paraboloid boundary $\partial P$ is closed in $\mathbb{R}^N \times \mathbb{R}$. -/
theorem isClosed_caloricParaboloidBoundary (N : ℕ) : IsClosed (caloricParaboloidBoundary N) := by
  rw [caloricParaboloidBoundary_def]
  exact isClosed_eq continuous_snd (continuous_fst.norm.pow 2)

/-- The paraboloid polynomial $w(x, t) = t - |x|^2$ vanishes identically on $\partial P$. -/
theorem caloricParaboloidPoly_eq_zero_of_mem_boundary {N : ℕ} {z : SpaceTime N}
    (hz : z ∈ caloricParaboloidBoundary N) : caloricParaboloidPoly N z = 0 := by
  rw [caloricParaboloidPoly_apply]
  exact sub_eq_zero.mpr (mem_caloricParaboloidBoundary_iff.mp hz)

/-- The closure of the paraboloid region $P$ is $\{(x, t) : |x|^2 \le t\}$. -/
theorem closure_caloricParaboloidRegion_eq (N : ℕ) :
    closure (caloricParaboloidRegion N) = {z | ‖z.1‖ ^ 2 ≤ z.2} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hz ↦ (mem_caloricParaboloidRegion_iff.mp hz).le)
      (isClosed_le (continuous_fst.norm.pow 2) continuous_snd)
  · intro z hz
    rw [mem_ofPred_eq] at hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(z.1, z.2 + ε / 2), ?_, ?_⟩
    · simp only [mem_caloricParaboloidRegion_iff]; linarith
    · simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      have : |z.2 - (z.2 + ε / 2)| = ε / 2 := by
        rw [show z.2 - (z.2 + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      rw [this, max_eq_right (half_pos hε).le]; linarith

/-- The topological frontier of $P$ equals the paraboloid $\partial P = \{t = |x|^2\}$. -/
theorem frontier_caloricParaboloidRegion_eq (N : ℕ) :
    frontier (caloricParaboloidRegion N) = caloricParaboloidBoundary N := by
  rw [frontier, closure_caloricParaboloidRegion_eq,
    (isOpen_caloricParaboloidRegion N).interior_eq]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_caloricParaboloidRegion_iff,
    mem_caloricParaboloidBoundary_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-! ### 2. Caloric Bowls $B(z_0, r)$, Normal Boundaries, and Topological Basis $\mathscr{B}$ -/

/-- The caloric bowl $B(z_0, r) = \{(x, t) : |x - x_0|^2 < t - t_0 < r^2\}$ of bottom
$z_0 = (x_0, t_0)$ and opening $r$. -/
def caloricBowl {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : Set (SpaceTime N) :=
  {z | ‖z.1 - z₀.1‖ ^ 2 < z.2 - z₀.2 ∧ z.2 - z₀.2 < r ^ 2}

/-- Set-level unfolding of `caloricBowl`. -/
theorem caloricBowl_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricBowl z₀ r = {z | ‖z.1 - z₀.1‖ ^ 2 < z.2 - z₀.2 ∧ z.2 - z₀.2 < r ^ 2} := by
  rw [caloricBowl]

@[simp, grind =]
theorem mem_caloricBowl_iff {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z ∈ caloricBowl z₀ r ↔ ‖z.1 - z₀.1‖ ^ 2 < z.2 - z₀.2 ∧ z.2 - z₀.2 < r ^ 2 := by
  rw [caloricBowl, mem_ofPred_eq]

/-- Every caloric bowl $B(z_0, r)$ is open in $\mathbb{R}^N \times \mathbb{R}$. -/
theorem isOpen_caloricBowl {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : IsOpen (caloricBowl z₀ r) := by
  rw [caloricBowl_def]
  exact (isOpen_lt ((continuous_fst.sub continuous_const).norm.pow 2)
    (continuous_snd.sub continuous_const)).inter
    (isOpen_lt (continuous_snd.sub continuous_const) continuous_const)

private theorem norm_le_of_sq_sub_le {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ}
    (hx : ‖z.1 - z₀.1‖ ^ 2 ≤ r ^ 2) (ht0 : 0 ≤ z.2 - z₀.2) (htr : z.2 - z₀.2 ≤ r ^ 2) :
    ‖z‖ ≤ ‖z₀‖ + |r| + r ^ 2 := by
  have h1 : ‖z.1 - z₀.1‖ ≤ |r| := by
    nlinarith [norm_nonneg (z.1 - z₀.1), abs_nonneg r, sq_abs r, hx]
  have h2 : |z.2 - z₀.2| ≤ r ^ 2 := by rw [abs_of_nonneg ht0]; exact htr
  have hsub : ‖z - z₀‖ ≤ |r| + r ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (h1.trans (le_add_of_nonneg_right (sq_nonneg r)))
      (h2.trans (le_add_of_nonneg_left (abs_nonneg r)))
  calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
    _ ≤ ‖z₀‖ + |r| + r ^ 2 := by linarith

/-- Every caloric bowl $B(z_0, r)$ is metrically bounded. -/
theorem isBounded_caloricBowl {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    Bornology.IsBounded (caloricBowl z₀ r) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖z₀‖ + |r| + r ^ 2, fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := mem_caloricBowl_iff.mp hz
  exact norm_le_of_sq_sub_le (h1.trans h2).le (sq_nonneg _ |>.trans h1.le) h2.le

/-- A caloric bowl $B(z_0, r)$ with positive opening $r > 0$ is nonempty. -/
theorem nonempty_caloricBowl {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    (caloricBowl z₀ r).Nonempty := by
  refine ⟨(z₀.1, z₀.2 + r ^ 2 / 2), ?_⟩
  simp only [mem_caloricBowl_iff, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_sub_cancel_left]
  exact ⟨by positivity, by nlinarith⟩

/-- For $r > 0$, the closure of $B(z_0, r)$ is the closed bowl
$\{(x, t) : |x - x_0|^2 \le t - t_0 \le r^2\}$. -/
theorem closure_caloricBowl_eq {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    closure (caloricBowl z₀ r) =
      {z | ‖z.1 - z₀.1‖ ^ 2 ≤ z.2 - z₀.2 ∧ z.2 - z₀.2 ≤ r ^ 2} := by
  apply Subset.antisymm
  · exact closure_minimal
      (fun _ hz ↦ ⟨(mem_caloricBowl_iff.mp hz).1.le, (mem_caloricBowl_iff.mp hz).2.le⟩)
      ((isClosed_le ((continuous_fst.sub continuous_const).norm.pow 2)
        (continuous_snd.sub continuous_const)).inter
        (isClosed_le (continuous_snd.sub continuous_const) continuous_const))
  · intro z hz
    rw [mem_ofPred_eq] at hz
    let c : SpaceTime N := (z₀.1, z₀.2 + r ^ 2 / 2)
    let γ : ℝ → SpaceTime N := fun θ ↦ (1 - θ) • z + θ • c
    have hγ_cont : ContinuousAt γ 0 :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousAt
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hγ_cont ε hε
    let θ := min (1 / 2) (δ / 2)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ)
    have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hθ_ltδ : dist θ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    refine ⟨γ θ, ?_, by simpa [γ, dist_comm] using hball hθ_ltδ⟩
    have h1x : (γ θ).1 - z₀.1 = (1 - θ) • (z.1 - z₀.1) := by
      simp only [γ, c, Prod.fst_add, Prod.smul_fst]; module
    have h1t : (γ θ).2 - z₀.2 = (1 - θ) * (z.2 - z₀.2) + θ * (r ^ 2 / 2) := by
      simp only [γ, c, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    simp only [mem_caloricBowl_iff, h1x, h1t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt1
    refine ⟨?_, by nlinarith [hz.2, sq_pos_of_pos hr]⟩
    calc (1 - θ) ^ 2 * ‖z.1 - z₀.1‖ ^ 2
        ≤ (1 - θ) * ‖z.1 - z₀.1‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ ≤ (1 - θ) * (z.2 - z₀.2) := mul_le_mul_of_nonneg_left hz.1 h1mθ.le
      _ < (1 - θ) * (z.2 - z₀.2) + θ * (r ^ 2 / 2) := by nlinarith [sq_pos_of_pos hr]

/-- The closure of any caloric bowl $B(z_0, r)$ is compact. -/
theorem isCompact_closure_caloricBowl {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    IsCompact (closure (caloricBowl z₀ r)) :=
  (isBounded_caloricBowl z₀ r).isCompact_closure

/-- Monotonicity of caloric bowls in the opening $r \ge 0$. -/
theorem caloricBowl_mono {N : ℕ} (z₀ : SpaceTime N) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hle : r₁ ≤ r₂) : caloricBowl z₀ r₁ ⊆ caloricBowl z₀ r₂ := fun z hz ↦ by
  rw [mem_caloricBowl_iff] at hz ⊢
  exact ⟨hz.1, hz.2.trans_le (pow_le_pow_left₀ hr₁ hle 2)⟩

/-- Translation characterization of $B(z_0, r)$ via subtraction of the bottom vertex $z_0$. -/
theorem mem_caloricBowl_iff_sub {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z ∈ caloricBowl z₀ r ↔ z - z₀ ∈ caloricBowl 0 r := by simp

/-- Every caloric bowl is the left translate of the origin-centered bowl:
$B(z_0, r) = z_0 + B(0, r)$. -/
theorem caloricBowl_eq_image_add {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricBowl z₀ r = (fun z ↦ z₀ + z) '' caloricBowl 0 r := by
  ext z
  refine ⟨fun hz ↦ ⟨z - z₀, mem_caloricBowl_iff_sub.mp hz, add_sub_cancel z₀ z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  rwa [mem_caloricBowl_iff_sub, add_sub_cancel_left]

/-- Every origin-centered caloric bowl $B(0, r)$ lies inside the paraboloid region $P$. -/
theorem caloricBowl_zero_subset_paraboloidRegion {N : ℕ} (r : ℝ) :
    caloricBowl (0 : SpaceTime N) r ⊆ caloricParaboloidRegion N := fun z hz ↦ by
  rw [mem_caloricBowl_iff] at hz; simpa using hz.1

/-- The normal (or caloric) boundary $\partial_n B(z_0, r) = \{(x, t) : |x - x_0|^2 = t - t_0,\;
0 \le t - t_0 \le r^2\}$ of the caloric bowl $B(z_0, r)$. -/
def caloricNormalBoundary {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : Set (SpaceTime N) :=
  {z | ‖z.1 - z₀.1‖ ^ 2 = z.2 - z₀.2 ∧ 0 ≤ z.2 - z₀.2 ∧ z.2 - z₀.2 ≤ r ^ 2}

/-- Set-level unfolding of `caloricNormalBoundary`. -/
theorem caloricNormalBoundary_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricNormalBoundary z₀ r =
      {z | ‖z.1 - z₀.1‖ ^ 2 = z.2 - z₀.2 ∧ 0 ≤ z.2 - z₀.2 ∧ z.2 - z₀.2 ≤ r ^ 2} := by
  rw [caloricNormalBoundary]

@[simp, grind =]
theorem mem_caloricNormalBoundary_iff {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z ∈ caloricNormalBoundary z₀ r ↔
      ‖z.1 - z₀.1‖ ^ 2 = z.2 - z₀.2 ∧ 0 ≤ z.2 - z₀.2 ∧ z.2 - z₀.2 ≤ r ^ 2 := by
  rw [caloricNormalBoundary, mem_ofPred_eq]

/-- The normal boundary $\partial_n B(z_0, r)$ is closed in $\mathbb{R}^N \times \mathbb{R}$. -/
theorem isClosed_caloricNormalBoundary {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    IsClosed (caloricNormalBoundary z₀ r) := by
  rw [caloricNormalBoundary_def]
  exact (isClosed_eq ((continuous_fst.sub continuous_const).norm.pow 2)
    (continuous_snd.sub continuous_const)).inter
    ((isClosed_le continuous_const (continuous_snd.sub continuous_const)).inter
      (isClosed_le (continuous_snd.sub continuous_const) continuous_const))

/-- The normal boundary $\partial_n B(z_0, r)$ is metrically bounded. -/
theorem isBounded_caloricNormalBoundary {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    Bornology.IsBounded (caloricNormalBoundary z₀ r) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖z₀‖ + |r| + r ^ 2, fun z hz ↦ ?_⟩
  obtain ⟨heq, h0, hr2⟩ := mem_caloricNormalBoundary_iff.mp hz
  exact norm_le_of_sq_sub_le (heq ▸ hr2) h0 hr2

/-- The normal boundary $\partial_n B(z_0, r)$ is compact. -/
theorem isCompact_caloricNormalBoundary {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    IsCompact (caloricNormalBoundary z₀ r) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_caloricNormalBoundary z₀ r)
    (isBounded_caloricNormalBoundary z₀ r)

/-- The bottom vertex $z_0$ belongs to $\partial_n B(z_0, r)$ for $r \ge 0$. -/
theorem mem_caloricNormalBoundary_self {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 ≤ r) :
    z₀ ∈ caloricNormalBoundary z₀ r := by simp [mul_nonneg hr hr, pow_two]

/-- Nonemptiness of the normal boundary $\partial_n B(z_0, r)$ for $r \ge 0$. -/
theorem nonempty_caloricNormalBoundary {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 ≤ r) :
    (caloricNormalBoundary z₀ r).Nonempty := ⟨z₀, mem_caloricNormalBoundary_self z₀ hr⟩

/-- For $r > 0$, $\partial_n B(z_0, r)$ is contained in $\overline{B(z_0, r)}$. -/
theorem caloricNormalBoundary_subset_closure {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    caloricNormalBoundary z₀ r ⊆ closure (caloricBowl z₀ r) := by
  rw [closure_caloricBowl_eq z₀ hr]
  exact fun _ hz ↦ ⟨(mem_caloricNormalBoundary_iff.mp hz).1.le,
    (mem_caloricNormalBoundary_iff.mp hz).2.2⟩

/-- A caloric bowl $B(z_0, r)$ and its normal boundary $\partial_n B(z_0, r)$ are disjoint. -/
theorem disjoint_caloricBowl_caloricNormalBoundary {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    Disjoint (caloricBowl z₀ r) (caloricNormalBoundary z₀ r) :=
  Set.disjoint_left.mpr fun _ hzB hzN ↦
    (mem_caloricBowl_iff.mp hzB).1.ne (mem_caloricNormalBoundary_iff.mp hzN).1

/-- For $r > 0$, $\partial_n B(z_0, r)$ is contained in the frontier $\partial B(z_0, r)$. -/
theorem caloricNormalBoundary_subset_frontier {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    caloricNormalBoundary z₀ r ⊆ frontier (caloricBowl z₀ r) := by
  rw [frontier, (isOpen_caloricBowl z₀ r).interior_eq]
  exact fun z hz ↦ ⟨caloricNormalBoundary_subset_closure z₀ hr hz,
    Set.disjoint_right.mp (disjoint_caloricBowl_caloricNormalBoundary z₀ r) hz⟩

/-- Monotonicity of normal boundaries $\partial_n B(z_0, r)$ in $0 \le r_1 \le r_2$. -/
theorem caloricNormalBoundary_mono {N : ℕ} (z₀ : SpaceTime N) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hle : r₁ ≤ r₂) : caloricNormalBoundary z₀ r₁ ⊆ caloricNormalBoundary z₀ r₂ := fun z hz ↦ by
  rw [mem_caloricNormalBoundary_iff] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.trans (pow_le_pow_left₀ hr₁ hle 2)⟩

/-- Translation characterization of $\partial_n B(z_0, r)$ via subtraction of $z_0$. -/
theorem mem_caloricNormalBoundary_iff_sub {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z ∈ caloricNormalBoundary z₀ r ↔ z - z₀ ∈ caloricNormalBoundary 0 r := by simp

/-- Left-translation identity $\partial_n B(z_0, r) = z_0 + \partial_n B(0, r)$. -/
theorem caloricNormalBoundary_eq_image_add {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricNormalBoundary z₀ r = (fun z ↦ z₀ + z) '' caloricNormalBoundary 0 r := by
  ext z
  refine ⟨fun hz ↦ ⟨z - z₀, mem_caloricNormalBoundary_iff_sub.mp hz, add_sub_cancel z₀ z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  rwa [mem_caloricNormalBoundary_iff_sub, add_sub_cancel_left]

/-- Every origin-centered normal boundary $\partial_n B(0, r)$ lies inside $\partial P$. -/
theorem caloricNormalBoundary_zero_subset_paraboloidBoundary {N : ℕ} (r : ℝ) :
    caloricNormalBoundary (0 : SpaceTime N) r ⊆ caloricParaboloidBoundary N := fun z hz ↦ by
  rw [mem_caloricNormalBoundary_iff] at hz; simpa [eq_comm] using hz.1

/-- The top portion $\mathrm{top}(B) = \partial B \setminus \partial_n B$ of a caloric bowl. -/
def caloricBowlTop {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : Set (SpaceTime N) :=
  frontier (caloricBowl z₀ r) \ caloricNormalBoundary z₀ r

/-- Set-level unfolding of `caloricBowlTop`. -/
theorem caloricBowlTop_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricBowlTop z₀ r = frontier (caloricBowl z₀ r) \ caloricNormalBoundary z₀ r := by
  rw [caloricBowlTop]

/-- The upper-open bowl $\hat{B} = \overline{B} \setminus \partial_n B$. -/
def caloricBowlHat {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : Set (SpaceTime N) :=
  closure (caloricBowl z₀ r) \ caloricNormalBoundary z₀ r

/-- Set-level unfolding of `caloricBowlHat`. -/
theorem caloricBowlHat_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricBowlHat z₀ r = closure (caloricBowl z₀ r) \ caloricNormalBoundary z₀ r := by
  rw [caloricBowlHat]

/-- Equivalent decomposition $\hat{B} = B \cup \mathrm{top}(B)$ of a caloric bowl. -/
theorem caloricBowlHat_eq_union_top {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricBowlHat z₀ r = caloricBowl z₀ r ∪ caloricBowlTop z₀ r := by
  have hcl : closure (caloricBowl z₀ r) = caloricBowl z₀ r ∪ frontier (caloricBowl z₀ r) := by
    rw [frontier, (isOpen_caloricBowl z₀ r).interior_eq]
    ext w
    exact ⟨fun hw ↦ by by_cases h : w ∈ caloricBowl z₀ r <;> [exact Or.inl h; exact Or.inr ⟨hw, h⟩],
      fun hw ↦ hw.elim (fun h ↦ subset_closure h) And.left⟩
  rw [caloricBowlHat_def, caloricBowlTop_def, hcl, union_sdiff_distrib,
    (disjoint_caloricBowl_caloricNormalBoundary z₀ r).sdiff_eq_left]

/-- Every caloric bowl $B(z_0, r)$ is contained in $\hat{B}(z_0, r)$. -/
theorem caloricBowl_subset_caloricBowlHat {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricBowl z₀ r ⊆ caloricBowlHat z₀ r := by
  rw [caloricBowlHat_eq_union_top]; exact subset_union_left

/-- For $r > 0$, $z \in \hat{B}(z_0, r) \iff |x - x_0|^2 < t - t_0 \le r^2$. -/
theorem mem_caloricBowlHat_iff {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} (hr : 0 < r) :
    z ∈ caloricBowlHat z₀ r ↔ ‖z.1 - z₀.1‖ ^ 2 < z.2 - z₀.2 ∧ z.2 - z₀.2 ≤ r ^ 2 := by
  rw [caloricBowlHat_def, Set.mem_sdiff, closure_caloricBowl_eq z₀ hr, mem_ofPred_eq,
    mem_caloricNormalBoundary_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨lt_of_le_of_ne h1 fun heq ↦ hnot ⟨heq, ?_, h2⟩, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, fun ⟨heq, _, _⟩ ↦ h1.ne heq⟩⟩
  rw [← heq]; exact sq_nonneg _

/-- For $r > 0$, $z \in \mathrm{top}(B(z_0, r)) \iff |x - x_0|^2 < r^2 \land t - t_0 = r^2$. -/
theorem mem_caloricBowlTop_iff {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} (hr : 0 < r) :
    z ∈ caloricBowlTop z₀ r ↔ ‖z.1 - z₀.1‖ ^ 2 < r ^ 2 ∧ z.2 - z₀.2 = r ^ 2 := by
  have heq : caloricBowlTop z₀ r = caloricBowlHat z₀ r \ caloricBowl z₀ r := by
    rw [caloricBowlTop_def, caloricBowlHat_def, frontier, (isOpen_caloricBowl z₀ r).interior_eq]
    ext w; simp only [Set.mem_sdiff]; tauto
  rw [heq, Set.mem_sdiff, mem_caloricBowlHat_iff hr, mem_caloricBowl_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h2.symm ▸ h1, h2.le⟩, fun ⟨_, hlt⟩ ↦ hlt.ne h2⟩⟩
  have ht : z.2 - z₀.2 = r ^ 2 := le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1, hlt⟩)
  exact ⟨ht ▸ h1, ht⟩

/-- For $r > 0$, $\overline{B(z_0, r)} = \hat{B}(z_0, r) \cup \partial_n B(z_0, r)$. -/
theorem closure_caloricBowl_eq_hat_union_normalBoundary {N : ℕ} (z₀ : SpaceTime N) {r : ℝ}
    (hr : 0 < r) :
    closure (caloricBowl z₀ r) = caloricBowlHat z₀ r ∪ caloricNormalBoundary z₀ r := by
  rw [caloricBowlHat_def]
  exact (sdiff_union_of_subset (caloricNormalBoundary_subset_closure z₀ hr)).symm

/-- For $r > 0$, $\partial B(z_0, r) = \partial_n B(z_0, r) \cup \mathrm{top}(B(z_0, r))$. -/
theorem frontier_caloricBowl_eq_normalBoundary_union_top {N : ℕ} (z₀ : SpaceTime N) {r : ℝ}
    (hr : 0 < r) :
    frontier (caloricBowl z₀ r) = caloricNormalBoundary z₀ r ∪ caloricBowlTop z₀ r := by
  rw [union_comm, caloricBowlTop_def,
    sdiff_union_of_subset (caloricNormalBoundary_subset_frontier z₀ hr)]

/-- For $r > 0$, $\hat{B}(z_0, r)$ is contained in the doubled bowl $B(z_0, 2 r)$. -/
theorem caloricBowlHat_subset_caloricBowl_two {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    caloricBowlHat z₀ r ⊆ caloricBowl z₀ (2 * r) := fun z hz ↦ by
  rw [mem_caloricBowlHat_iff hr] at hz
  exact mem_caloricBowl_iff.mpr ⟨hz.1, by nlinarith [hz.2, sq_pos_of_pos hr]⟩

/-- The collection $\mathscr{B} = \{B(z_0, r) : z_0 \in \mathbb{R}^N \times \mathbb{R},\; r > 0\}$
of all caloric bowls of positive opening. -/
def caloricBowlBasis (N : ℕ) : Set (Set (SpaceTime N)) :=
  {B | ∃ (z₀ : SpaceTime N) (r : ℝ), 0 < r ∧ B = caloricBowl z₀ r}

/-- Set-level unfolding of `caloricBowlBasis`. -/
theorem caloricBowlBasis_def (N : ℕ) :
    caloricBowlBasis N = {B | ∃ (z₀ : SpaceTime N) (r : ℝ), 0 < r ∧ B = caloricBowl z₀ r} := by
  rw [caloricBowlBasis]

@[simp, grind =]
theorem mem_caloricBowlBasis_iff {N : ℕ} {B : Set (SpaceTime N)} :
    B ∈ caloricBowlBasis N ↔ ∃ (z₀ : SpaceTime N) (r : ℝ), 0 < r ∧ B = caloricBowl z₀ r := by
  rw [caloricBowlBasis, mem_ofPred_eq]

/-- The family $\mathscr{B}$ of caloric bowls is a topological basis for the Euclidean topology on
$\mathbb{R}^N \times \mathbb{R}$. -/
theorem isTopologicalBasis_caloricBowlBasis (N : ℕ) :
    TopologicalSpace.IsTopologicalBasis (caloricBowlBasis N) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro B hB
    obtain ⟨z₀, r, _, rfl⟩ := mem_caloricBowlBasis_iff.mp hB
    exact isOpen_caloricBowl z₀ r
  · intro z U hzU hU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    let r : ℝ := min 1 (δ / 2)
    have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hδ)
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hr_ltδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    let z₀ : SpaceTime N := (z.1, z.2 - r ^ 2 / 2)
    refine ⟨caloricBowl z₀ r, mem_caloricBowlBasis_iff.mpr ⟨z₀, r, hr_pos, rfl⟩, ?_, ?_⟩
    · simp only [z₀, mem_caloricBowl_iff, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_sub_cancel]
      exact ⟨by positivity, by nlinarith [sq_pos_of_pos hr_pos]⟩
    · intro w hw
      apply hball
      rw [mem_ball, Prod.dist_eq]
      simp only [z₀, mem_caloricBowl_iff] at hw
      have hwx : dist w.1 z.1 < δ := by
        rw [dist_eq_norm]
        exact (by nlinarith [norm_nonneg (w.1 - z.1), hw.1, hw.2] : ‖w.1 - z.1‖ < r).trans hr_ltδ
      have hwt : dist w.2 z.2 < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr2_le : r ^ 2 ≤ r := by nlinarith
        constructor <;> nlinarith [sq_nonneg ‖w.1 - z.1‖, hw.1, hw.2, hr2_le, hr_ltδ]
      exact max_lt hwx hwt

/-! ### 3. Classical Caloric Maximum and Minimum Principles -/

/-- **Classical caloric maximum principle on a caloric bowl.** If $r > 0$, $u$ is continuous on
$B(z_0, r) \cup \partial_n B(z_0, r)$, of class $C^2$ on $B(z_0, r)$, satisfies $H u \ge 0$ in
$B(z_0, r)$, and $u \le m$ on $\partial_n B(z_0, r)$, then $u \le m$ on all of
$B(z_0, r) \cup \partial_n B(z_0, r)$. -/
theorem le_on_caloricBowl_of_heatOp_nonneg {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ}
    {u : SpaceTime N → ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r))
    (hcd : ContDiffOn ℝ 2 u (caloricBowl z₀ r))
    (hsub : ∀ z ∈ caloricBowl z₀ r, 0 ≤ heatOp u z)
    (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, u z ≤ m) :
    ∀ z ∈ caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r, u z ≤ m := by
  rintro zstar (hzstar | hzstar)
  swap
  · exact hbdry zstar hzstar
  rw [mem_caloricBowl_iff] at hzstar
  set τ : ℝ := zstar.2 - z₀.2
  have hτ_pos : 0 < τ := lt_of_le_of_lt (sq_nonneg _) hzstar.1
  have hτ_lt : τ < r ^ 2 := hzstar.2
  let K : Set (SpaceTime N) := {z | ‖z.1 - z₀.1‖ ^ 2 ≤ z.2 - z₀.2 ∧ z.2 - z₀.2 ≤ τ}
  have hK_closed : IsClosed K :=
    (isClosed_le ((continuous_fst.sub continuous_const).norm.pow 2)
      (continuous_snd.sub continuous_const)).inter
      (isClosed_le (continuous_snd.sub continuous_const) continuous_const)
  have hK_sub : K ⊆ caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r := by
    intro z ⟨h1, h2⟩
    rcases h1.lt_or_eq with hlt | heq
    · exact Or.inl (mem_caloricBowl_iff.mpr ⟨hlt, h2.trans_lt hτ_lt⟩)
    · exact Or.inr (mem_caloricNormalBoundary_iff.mpr ⟨heq, heq ▸ sq_nonneg _, h2.trans hτ_lt.le⟩)
  have hK_sub_cl : K ⊆ closure (caloricBowl z₀ r) := by
    rw [closure_caloricBowl_eq z₀ hr]
    exact fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hτ_lt.le⟩
  have hK_compact : IsCompact K :=
    (isCompact_closure_caloricBowl z₀ r).of_isClosed_subset hK_closed hK_sub_cl
  have hzstar_K : zstar ∈ K := ⟨hzstar.1.le, le_rfl⟩
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (2 * τ)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hετ : ε * τ = δ / 2 := by simp only [ε]; field_simp [hτ_pos.ne']
  let w : SpaceTime N → ℝ := fun z ↦ u z - ε * (z.2 - z₀.2)
  have hw_cont : ContinuousOn w K :=
    (hcont.mono hK_sub).sub
      (continuousOn_const.mul (continuousOn_snd.sub continuousOn_const))
  obtain ⟨z₁, hz₁K, hz₁max⟩ := hK_compact.exists_isMaxOn ⟨zstar, hzstar_K⟩ hw_cont
  have hw_le : ∀ z ∈ K, w z ≤ w z₁ := fun z hz ↦ isMaxOn_iff.mp hz₁max z hz
  rcases hz₁K.1.eq_or_lt with heq | hlt
  · have hz₁_bdry : z₁ ∈ caloricNormalBoundary z₀ r :=
      mem_caloricNormalBoundary_iff.mpr ⟨heq, heq ▸ sq_nonneg _, hz₁K.2.trans hτ_lt.le⟩
    have h0 : 0 ≤ z₁.2 - z₀.2 := heq ▸ sq_nonneg _
    have h1 : u zstar - ε * τ ≤ u z₁ - ε * (z₁.2 - z₀.2) := hw_le zstar hzstar_K
    nlinarith [hbdry z₁ hz₁_bdry]
  · exfalso
    have hz₁_bowl : z₁ ∈ caloricBowl z₀ r := mem_caloricBowl_iff.mpr ⟨hlt, hz₁K.2.trans_lt hτ_lt⟩
    have hu_z₁ : ContDiffAt ℝ 2 u z₁ :=
      hcd.contDiffAt ((isOpen_caloricBowl z₀ r).mem_nhds hz₁_bowl)
    have hloc_x : IsLocalMax (fun x ↦ u (x, z₁.2)) z₁.1 := by
      have hopen_x : IsOpen {x : EuclideanSpace ℝ (Fin N) | ‖x - z₀.1‖ ^ 2 < z₁.2 - z₀.2} :=
        isOpen_lt ((continuous_id.sub continuous_const).norm.pow 2) continuous_const
      refine Filter.eventually_of_mem (hopen_x.mem_nhds hlt) fun x hx ↦ ?_
      have hwx : u (x, z₁.2) - ε * (z₁.2 - z₀.2) ≤ u z₁ - ε * (z₁.2 - z₀.2) :=
        hw_le (x, z₁.2) ⟨hx.le, hz₁K.2⟩
      linarith
    have hlap_le : Δ (fun x ↦ u (x, z₁.2)) z₁.1 ≤ 0 :=
      TauCeti.laplacian_nonpos_of_isLocalMax
        (hu_z₁.comp z₁.1 (contDiffAt_id.prodMk contDiffAt_const)) hloc_x
    have hloc_t : IsLocalMaxOn (fun t ↦ u (z₁.1, t) - ε * (t - z₀.2)) (Iic z₁.2) z₁.2 := by
      have ht_lt : z₀.2 + ‖z₁.1 - z₀.1‖ ^ 2 < z₁.2 := by linarith
      refine Filter.mem_of_superset (Icc_mem_nhdsLE ht_lt) fun t ht ↦ ?_
      exact hw_le (z₁.1, t) ⟨by linarith [ht.1], by linarith [ht.2, hz₁K.2]⟩
    have hut_diff : DifferentiableAt ℝ (fun t ↦ u (z₁.1, t)) z₁.2 :=
      ((hu_z₁.comp z₁.2 (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)
    have hwt_deriv : HasDerivAt (fun t ↦ u (z₁.1, t) - ε * (t - z₀.2))
        (deriv (fun t ↦ u (z₁.1, t)) z₁.2 - ε) z₁.2 := by
      simpa using hut_diff.hasDerivAt.fun_sub
        (((hasDerivAt_id z₁.2).sub_const z₀.2).const_mul ε)
    have hder_ge : 0 ≤ deriv (fun t ↦ u (z₁.1, t)) z₁.2 - ε :=
      hloc_t.hasDerivWithinAt_Iic_nonneg hwt_deriv.hasDerivWithinAt
    have hheat_ge := hsub z₁ hz₁_bowl
    rw [heatOp_def] at hheat_ge
    linarith

/-- **Caloric maximum principle on the closed bowl $\overline{B(z_0, r)}$.** If $r > 0$, $u$ is
continuous on $\overline{B(z_0, r)}$, of class $C^2$ on $B(z_0, r)$, satisfies $H u \ge 0$ in
$B(z_0, r)$, and $u \le m$ on $\partial_n B(z_0, r)$, then $u \le m$ on $\overline{B(z_0, r)}$. -/
theorem le_on_closure_caloricBowl_of_heatOp_nonneg {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ}
    {u : SpaceTime N → ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (closure (caloricBowl z₀ r)))
    (hcd : ContDiffOn ℝ 2 u (caloricBowl z₀ r))
    (hsub : ∀ z ∈ caloricBowl z₀ r, 0 ≤ heatOp u z)
    (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, u z ≤ m) :
    ∀ z ∈ closure (caloricBowl z₀ r), u z ≤ m := by
  have hsub_union : caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r ⊆ closure (caloricBowl z₀ r) :=
    union_subset subset_closure (caloricNormalBoundary_subset_closure z₀ hr)
  have hbowl : ∀ z ∈ caloricBowl z₀ r, u z ≤ m := fun z hz ↦
    le_on_caloricBowl_of_heatOp_nonneg hr (hcont.mono hsub_union) hcd hsub hbdry z (Or.inl hz)
  exact le_on_closure hbowl hcont continuousOn_const

/-- **Classical caloric minimum principle on a caloric bowl.** If $r > 0$, $u$ is continuous on
$B(z_0, r) \cup \partial_n B(z_0, r)$, of class $C^2$ on $B(z_0, r)$, satisfies $H u \le 0$ in
$B(z_0, r)$, and $m \le u$ on $\partial_n B(z_0, r)$, then $m \le u$ on all of
$B(z_0, r) \cup \partial_n B(z_0, r)$. -/
theorem ge_on_caloricBowl_of_heatOp_nonpos {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ}
    {u : SpaceTime N → ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r))
    (hcd : ContDiffOn ℝ 2 u (caloricBowl z₀ r))
    (hsuper : ∀ z ∈ caloricBowl z₀ r, heatOp u z ≤ 0)
    (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, m ≤ u z) :
    ∀ z ∈ caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r, m ≤ u z := by
  intro z hz
  have h := le_on_caloricBowl_of_heatOp_nonneg (u := -u) (m := -m) hr hcont.neg hcd.neg
    (fun w hw ↦ by rw [heatOp_neg]; linarith [hsuper w hw])
    (fun w hw ↦ neg_le_neg (hbdry w hw)) z hz
  simp only [Pi.neg_apply] at h; linarith

/-- **Caloric minimum principle on the closed bowl $\overline{B(z_0, r)}$.** If $r > 0$, $u$ is
continuous on $\overline{B(z_0, r)}$, of class $C^2$ on $B(z_0, r)$, satisfies $H u \le 0$ in
$B(z_0, r)$, and $m \le u$ on $\partial_n B(z_0, r)$, then $m \le u$ on $\overline{B(z_0, r)}$. -/
theorem ge_on_closure_caloricBowl_of_heatOp_nonpos {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ}
    {u : SpaceTime N → ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (closure (caloricBowl z₀ r)))
    (hcd : ContDiffOn ℝ 2 u (caloricBowl z₀ r))
    (hsuper : ∀ z ∈ caloricBowl z₀ r, heatOp u z ≤ 0)
    (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, m ≤ u z) :
    ∀ z ∈ closure (caloricBowl z₀ r), m ≤ u z := by
  intro z hz
  have h := le_on_closure_caloricBowl_of_heatOp_nonneg (u := -u) (m := -m) hr hcont.neg hcd.neg
    (fun w hw ↦ by rw [heatOp_neg]; linarith [hsuper w hw])
    (fun w hw ↦ neg_le_neg (hbdry w hw)) z hz
  simp only [Pi.neg_apply] at h; linarith

/-- Modulus maximum principle on $B(z_0, r) \cup \partial_n B(z_0, r)$ for a caloric function. -/
theorem abs_le_on_caloricBowl_of_isCaloricOn {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ}
    {u : SpaceTime N → ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r))
    (hcal : IsCaloricOn u (caloricBowl z₀ r))
    (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, |u z| ≤ m) :
    ∀ z ∈ caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r, |u z| ≤ m := fun z hz ↦
  abs_le.mpr
    ⟨ge_on_caloricBowl_of_heatOp_nonpos hr hcont hcal.contDiffOn_two
        (fun _ hw ↦ (hcal.heatOp_eq_zero hw).le) (fun w hw ↦ (abs_le.mp (hbdry w hw)).1) z hz,
      le_on_caloricBowl_of_heatOp_nonneg hr hcont hcal.contDiffOn_two
        (fun _ hw ↦ (hcal.heatOp_eq_zero hw).ge) (fun w hw ↦ (abs_le.mp (hbdry w hw)).2) z hz⟩

/-- Modulus maximum principle on $\overline{B(z_0, r)}$ for a caloric function:
$\sup_{\overline{B}} |u| \le m$ whenever $\sup_{\partial_n B} |u| \le m$. -/
theorem abs_le_on_closure_caloricBowl_of_isCaloricOn {N : ℕ} {z₀ : SpaceTime N} {r m : ℝ}
    {u : SpaceTime N → ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (closure (caloricBowl z₀ r)))
    (hcal : IsCaloricOn u (caloricBowl z₀ r))
    (hbdry : ∀ z ∈ caloricNormalBoundary z₀ r, |u z| ≤ m) :
    ∀ z ∈ closure (caloricBowl z₀ r), |u z| ≤ m := fun z hz ↦
  abs_le.mpr
    ⟨ge_on_closure_caloricBowl_of_heatOp_nonpos hr hcont hcal.contDiffOn_two
        (fun _ hw ↦ (hcal.heatOp_eq_zero hw).le) (fun w hw ↦ (abs_le.mp (hbdry w hw)).1) z hz,
      le_on_closure_caloricBowl_of_heatOp_nonneg hr hcont hcal.contDiffOn_two
        (fun _ hw ↦ (hcal.heatOp_eq_zero hw).ge) (fun w hw ↦ (abs_le.mp (hbdry w hw)).2) z hz⟩

/-- Uniqueness for the caloric boundary value problem on $B(z_0, r) \cup \partial_n B(z_0, r)$:
two caloric functions on $B(z_0, r)$, continuous up to $B(z_0, r) \cup \partial_n B(z_0, r)$ and
agreeing on $\partial_n B(z_0, r)$, agree on $B(z_0, r) \cup \partial_n B(z_0, r)$. -/
theorem eqOn_caloricBowl_of_isCaloricOn_eqOn_normalBoundary {N : ℕ} {z₀ : SpaceTime N} {r : ℝ}
    {u v : SpaceTime N → ℝ} (hr : 0 < r)
    (hu_cont : ContinuousOn u (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r))
    (hv_cont : ContinuousOn v (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r))
    (hu_cal : IsCaloricOn u (caloricBowl z₀ r))
    (hv_cal : IsCaloricOn v (caloricBowl z₀ r))
    (hbdry : Set.EqOn u v (caloricNormalBoundary z₀ r)) :
    Set.EqOn u v (caloricBowl z₀ r ∪ caloricNormalBoundary z₀ r) := by
  intro z hz
  have habs := abs_le_on_caloricBowl_of_isCaloricOn (u := u - v) (m := 0) hr
    (hu_cont.sub hv_cont) (hu_cal.sub hv_cal (isOpen_caloricBowl z₀ r))
    (fun w hw ↦ by simp [hbdry hw]) z hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

/-- **Uniqueness of caloric functions on the paraboloid region $P$.** If $u$ is continuous on
$P \cup \partial P$, caloric on $P$, and vanishes on $\partial P$, then $u = 0$ on $P$. -/
theorem eqOn_zero_caloricParaboloidRegion_of_isCaloricOn {N : ℕ} {u : SpaceTime N → ℝ}
    (hcont : ContinuousOn u (caloricParaboloidRegion N ∪ caloricParaboloidBoundary N))
    (hcal : IsCaloricOn u (caloricParaboloidRegion N))
    (hbdry : Set.EqOn u 0 (caloricParaboloidBoundary N)) :
    Set.EqOn u 0 (caloricParaboloidRegion N) := by
  intro z hz
  rw [mem_caloricParaboloidRegion_iff] at hz
  have hz_pos : 0 < z.2 := lt_of_le_of_lt (sq_nonneg _) hz
  let R : ℝ := z.2 + 1
  have hR_pos : 0 < R := by linarith
  have hz_bowl : z ∈ caloricBowl (0 : SpaceTime N) R := by
    simp only [R, mem_caloricBowl_iff, Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact ⟨hz, by nlinarith⟩
  have hsub_union : caloricBowl (0 : SpaceTime N) R ∪ caloricNormalBoundary 0 R ⊆
      caloricParaboloidRegion N ∪ caloricParaboloidBoundary N :=
    union_subset_union (caloricBowl_zero_subset_paraboloidRegion R)
      (caloricNormalBoundary_zero_subset_paraboloidBoundary R)
  have habs := abs_le_on_caloricBowl_of_isCaloricOn (z₀ := (0 : SpaceTime N)) (r := R) (m := 0)
    hR_pos (hcont.mono hsub_union) (hcal.mono (caloricBowl_zero_subset_paraboloidRegion R))
    (fun w hw ↦ by
      have hw0 : u w = 0 := hbdry (caloricNormalBoundary_zero_subset_paraboloidBoundary R hw)
      simp [hw0])
    z (Or.inl hz_bowl)
  exact abs_nonpos_iff.mp habs

/-- Two functions continuous on $P \cup \partial P$, caloric on $P$, and agreeing on $\partial P$
agree on $P$. -/
theorem eqOn_caloricParaboloidRegion_of_isCaloricOn_eqOn_boundary {N : ℕ}
    {u v : SpaceTime N → ℝ}
    (hu_cont : ContinuousOn u (caloricParaboloidRegion N ∪ caloricParaboloidBoundary N))
    (hv_cont : ContinuousOn v (caloricParaboloidRegion N ∪ caloricParaboloidBoundary N))
    (hu_cal : IsCaloricOn u (caloricParaboloidRegion N))
    (hv_cal : IsCaloricOn v (caloricParaboloidRegion N))
    (hbdry : Set.EqOn u v (caloricParaboloidBoundary N)) :
    Set.EqOn u v (caloricParaboloidRegion N) := by
  intro z hz
  have h0 := eqOn_zero_caloricParaboloidRegion_of_isCaloricOn (u := u - v)
    (hu_cont.sub hv_cont) (hu_cal.sub hv_cal (isOpen_caloricParaboloidRegion N))
    (fun w hw ↦ sub_eq_zero.mpr (hbdry hw)) hz
  exact sub_eq_zero.mp h0

end Papers.arxiv_2106_10475

end
