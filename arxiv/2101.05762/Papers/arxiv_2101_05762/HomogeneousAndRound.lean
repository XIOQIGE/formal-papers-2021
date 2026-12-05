module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Ji, Alexey A. Tuzhilin,
   "Gromov-Hausdorff Distance Between Segment and Circle", arXiv:2101.05762 (v1),
   https://arxiv.org/abs/2101.05762. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Correspondence
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Homogeneous and Round Metric Spaces

This module formalizes Section 3 (*Homogeneous and round metric spaces*) of Yibo Ji and Alexey A.
Tuzhilin, *"Gromov–Hausdorff Distance Between Segment and Circle"* (`arXiv:2101.05762v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): $(b, n)$-homogeneous spaces,
round spaces, normed-space spheres, and Gromov–Hausdorff separation lower bounds.

## Main declarations

- `Papers.arxiv_2101_05762.IsSeparatedHomogeneous`,
  `Papers.arxiv_2101_05762.isSeparatedHomogeneous_isometryEquiv_iff`,
  `Papers.arxiv_2101_05762.isSeparatedHomogeneous_two_iff`,
  `Papers.arxiv_2101_05762.ofReal_sub_le_two_mul_correspondenceEGHDist_of_isSeparatedHomogeneous`,
  `Papers.arxiv_2101_05762.sub_le_two_mul_ghDist_of_isSeparatedHomogeneous`.
- `Papers.arxiv_2101_05762.IsRoundSpace`,
  `Papers.arxiv_2101_05762.isRoundSpace_iff_of_boundedSpace`,
  `Papers.arxiv_2101_05762.isRoundSpace_isometryEquiv_iff`,
  `Papers.arxiv_2101_05762.isRoundSpace_sphere`,
  `Papers.arxiv_2101_05762.not_isSeparatedHomogeneous_sphere_of_gt`,
  `Papers.arxiv_2101_05762.ediam_sub_le_two_mul_correspondenceEGHDist_of_isRoundSpace`,
  `Papers.arxiv_2101_05762.ofReal_two_mul_sub_le_two_mul_correspondenceEGHDist_sphere`,
  `Papers.arxiv_2101_05762.diam_sub_le_two_mul_ghDist_of_isRoundSpace`,
  `Papers.arxiv_2101_05762.two_mul_sub_le_two_mul_ghDist_sphere`.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- Section 3, $(b, n)$-homogeneity (line 341): `IsSeparatedHomogeneous`,
  `isSeparatedHomogeneous_def`, `isSeparatedHomogeneous_iff`, `IsSeparatedHomogeneous.anti`,
  `isSeparatedHomogeneous_isometryEquiv_iff`, `ofReal_le_ediam_of_isSeparatedHomogeneous`,
  `isSeparatedHomogeneous_two_iff`.
- `` (lines 343–349):
  `ofReal_sub_le_two_mul_correspondenceEGHDist_of_isSeparatedHomogeneous`,
  `sub_le_two_mul_ghDist_of_isSeparatedHomogeneous`.
- Section 3, round spaces & spheres (lines 351–355): `IsRoundSpace`, `isRoundSpace_def`,
  `isRoundSpace_iff`, `isRoundSpace_iff_of_boundedSpace`, `isRoundSpace_isometryEquiv_iff`,
  `nonempty_sphere_of_nontrivial`, `instNonemptySphere`, `ediam_sphere_of_nontrivial`,
  `diam_sphere_of_nontrivial`, `isRoundSpace_sphere`, `not_isSeparatedHomogeneous_sphere_of_gt`.
- `` & sphere GH example (lines 357–370):
  `ediam_sub_le_two_mul_correspondenceEGHDist_of_isRoundSpace`,
  `diam_sub_le_two_mul_ghDist_of_isRoundSpace`,
  `ofReal_two_mul_sub_le_two_mul_correspondenceEGHDist_sphere`,
  `two_mul_sub_le_two_mul_ghDist_sphere`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_05762

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Section 3.1: $(b, n)$-Homogeneous Metric Spaces and Separation Lower Bounds -/

section Homogeneous

/-- A pseudometric space $X$ is *$(b, n)$-homogeneous* if every point $x \in X$ belongs to a
$b$-separated finite subset $S \subseteq X$ of cardinality $n$. -/
def IsSeparatedHomogeneous (b : ℝ) (n : ℕ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x : X, ∃ S : Finset X, S.card = n ∧ x ∈ S ∧ Metric.IsSeparatedBy b (S : Set X)

/-- Definitional unfolding of `Papers.arxiv_2101_05762.IsSeparatedHomogeneous`. -/
lemma isSeparatedHomogeneous_def (b : ℝ) (n : ℕ) (X : Type*) [PseudoMetricSpace X] :
    IsSeparatedHomogeneous b n X =
      (∀ x : X, ∃ S : Finset X, S.card = n ∧ x ∈ S ∧ Metric.IsSeparatedBy b (S : Set X)) := rfl

/-- Logical characterization of `Papers.arxiv_2101_05762.IsSeparatedHomogeneous`. -/
@[simp, grind =]
lemma isSeparatedHomogeneous_iff {b : ℝ} {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    IsSeparatedHomogeneous b n X ↔
      ∀ x : X, ∃ S : Finset X, S.card = n ∧ x ∈ S ∧ Metric.IsSeparatedBy b (S : Set X) := Iff.rfl

/-- Anti-monotonicity of `Papers.arxiv_2101_05762.IsSeparatedHomogeneous` in the separation
threshold $b$. -/
theorem IsSeparatedHomogeneous.anti {X : Type*} [PseudoMetricSpace X] {b₁ b₂ : ℝ} {n : ℕ}
    (h : IsSeparatedHomogeneous b₂ n X) (hb : b₁ ≤ b₂) :
    IsSeparatedHomogeneous b₁ n X := fun x ↦
  let ⟨S, hcard, hxS, hsep⟩ := h x
  ⟨S, hcard, hxS, hsep.anti hb⟩

private lemma isSeparatedHomogeneous_of_isometryEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {b : ℝ} {n : ℕ}
    (hX : IsSeparatedHomogeneous b n X) :
    IsSeparatedHomogeneous b n Y := fun y ↦ by
  obtain ⟨S, hcard, hxS, hsep⟩ := hX (e.symm y)
  refine ⟨S.map e.toEquiv.toEmbedding, by rw [Finset.card_map, hcard], ?_, ?_⟩
  · rw [Finset.mem_map]
    exact ⟨e.symm y, hxS, e.apply_symm_apply y⟩
  · rw [Finset.coe_map, Metric.isSeparatedBy_iff]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg e h)
    change b ≤ dist (e x₁) (e x₂)
    rw [e.dist_eq]
    exact Metric.isSeparatedBy_iff.mp hsep x₁ hx₁ x₂ hx₂ hxne

/-- Isometric pseudometric spaces simultaneously satisfy or fail $(b, n)$-homogeneity. -/
theorem isSeparatedHomogeneous_isometryEquiv_iff {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {b : ℝ} {n : ℕ} :
    IsSeparatedHomogeneous b n X ↔ IsSeparatedHomogeneous b n Y :=
  ⟨isSeparatedHomogeneous_of_isometryEquiv e, isSeparatedHomogeneous_of_isometryEquiv e.symm⟩

/-- Any nonempty $(b, n)$-homogeneous pseudometric space with $n \ge 2$ has extended diameter at
least `ENNReal.ofReal b`. -/
theorem ofReal_le_ediam_of_isSeparatedHomogeneous {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {b : ℝ} {n : ℕ} (hn : 2 ≤ n) (hX : IsSeparatedHomogeneous b n X) :
    ENNReal.ofReal b ≤ Metric.ediam (Set.univ : Set X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨S, hcard, hx₀, hsep⟩ := hX x₀
  obtain ⟨y, hyS, hyx₀⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x₀
  calc
    ENNReal.ofReal b ≤ ENNReal.ofReal (dist x₀ y) :=
      ENNReal.ofReal_le_ofReal (Metric.isSeparatedBy_iff.mp hsep x₀ hx₀ y hyS hyx₀.symm)
    _ = edist x₀ y := (edist_dist x₀ y).symm
    _ ≤ Metric.ediam (Set.univ : Set X) := Metric.edist_le_ediam_of_mem trivial trivial

/-- Two-point characterization of $(b, 2)$-homogeneity for $b > 0$: $X$ is $(b, 2)$-homogeneous if
and only if every point $x \in X$ admits a point $y \in X$ at distance at least $b$. -/
theorem isSeparatedHomogeneous_two_iff {X : Type*} [PseudoMetricSpace X] {b : ℝ} (hb : 0 < b) :
    IsSeparatedHomogeneous b 2 X ↔ ∀ x : X, ∃ y : X, b ≤ dist x y := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨S, hcard, hxS, hsep⟩ := h x
    obtain ⟨y, hyS, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
    exact ⟨y, Metric.isSeparatedBy_iff.mp hsep x hxS y hyS hyx.symm⟩
  · classical
    obtain ⟨y, hxy⟩ := h x
    have hne : x ≠ y := by rintro rfl; simp only [dist_self] at hxy; linarith
    refine ⟨{x, y}, Finset.card_pair hne, Finset.mem_insert_self x {y}, ?_⟩
    rw [Finset.coe_pair, Metric.isSeparatedBy_iff]
    rintro u (rfl | rfl) v (rfl | rfl) huv
    · exact (huv rfl).elim
    · exact hxy
    · rwa [dist_comm]
    · exact (huv rfl).elim

/-- If $X$ is $(b, n)$-homogeneous and $Y$ is not $(a, n)$-homogeneous for $0 < a < b$, then
`ENNReal.ofReal (b - a) ≤ 2 * Metric.correspondenceEGHDist X Y`. -/
theorem ofReal_sub_le_two_mul_correspondenceEGHDist_of_isSeparatedHomogeneous
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {a b : ℝ} {n : ℕ} (ha : 0 < a)
    (hab : a < b) (hX : IsSeparatedHomogeneous b n X) (hY : ¬ IsSeparatedHomogeneous a n Y) :
    ENNReal.ofReal (b - a) ≤ 2 * Metric.correspondenceEGHDist X Y := by
  rw [Metric.correspondenceEGHDist_def, mul_comm,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf₂ fun R hR ↦ ?_
  by_contra hlt
  push Not at hlt
  have hfin : Metric.edistortion R ≠ ⊤ := hlt.ne_top
  have hdis : Metric.distortion R < b - a :=
    (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mp (Metric.ofReal_distortion hfin ▸ hlt)
  rw [isSeparatedHomogeneous_iff] at hY; push Not at hY
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨x₀, hx₀y₀⟩ := hR.exists_left y₀
  obtain ⟨S, hScard, hx₀S, hSsep⟩ := hX x₀
  classical
  let g : X → Y := fun x ↦ if x = x₀ then y₀ else (hR.exists_right x).choose
  have hg_x₀ : g x₀ = y₀ := by simp only [g, ↓reduceIte]
  have hg_mem : ∀ x : X, (x, g x) ∈ R := fun x ↦ by
    by_cases hx : x = x₀
    · subst hx; simpa only [g, ↓reduceIte] using hx₀y₀
    · simpa only [g, hx, ↓reduceIte] using (hR.exists_right x).choose_spec
  have hg_sep : ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → a < dist (g x₁) (g x₂) := fun x₁ hx₁ x₂ hx₂ hne ↦ by
    have hb_le : b ≤ dist x₁ x₂ := Metric.isSeparatedBy_iff.mp hSsep x₁ hx₁ x₂ hx₂ hne
    have habs := Metric.abs_dist_sub_le_distortion hfin (hg_mem x₁) (hg_mem x₂)
    change |dist x₁ x₂ - dist (g x₁) (g x₂)| ≤ Metric.distortion R at habs
    linarith [le_abs_self (dist x₁ x₂ - dist (g x₁) (g x₂))]
  have hg_inj : Set.InjOn g (S : Set X) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    by_contra hne
    have hgt := hg_sep x₁ hx₁ x₂ hx₂ hne; rw [heq, dist_self] at hgt; linarith
  let T : Finset Y := S.image g
  have hTsep : Metric.IsSeparatedBy a (T : Set Y) := by
    rw [Finset.coe_image, Metric.isSeparatedBy_iff]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    exact (hg_sep x₁ hx₁ x₂ hx₂ (fun h ↦ hne (congrArg g h))).le
  exact hy₀ T (by rw [Finset.card_image_of_injOn hg_inj, hScard])
    (hg_x₀ ▸ Finset.mem_image_of_mem g hx₀S) hTsep

/-- Compact Gromov–Hausdorff separation lower bound: if $X$ is $(b, n)$-homogeneous and $Y$ is not
$(a, n)$-homogeneous for $0 < a < b$, then $b - a \le 2\,\mathrm{d}_{\mathrm{GH}}(X, Y)$. -/
theorem sub_le_two_mul_ghDist_of_isSeparatedHomogeneous
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {a b : ℝ} {n : ℕ} (ha : 0 < a) (hab : a < b)
    (hX : IsSeparatedHomogeneous b n X) (hY : ¬ IsSeparatedHomogeneous a n Y) :
    b - a ≤ 2 * GromovHausdorff.ghDist X Y := by
  have hgh : 0 ≤ GromovHausdorff.ghDist X Y := dist_nonneg
  have hed := ofReal_sub_le_two_mul_correspondenceEGHDist_of_isSeparatedHomogeneous
    ha hab hX hY
  rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed

end Homogeneous

/-! ### Section 3.2: Round Metric Spaces and Normed-Space Spheres -/

section RoundSpaces

/-- A pseudometric space $X$ is *round* if it is $(b, 2)$-homogeneous for every $b > 0$ strictly
smaller than its extended diameter $\mathrm{ediam}(X)$. -/
def IsRoundSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ b : ℝ, 0 < b → ENNReal.ofReal b < Metric.ediam (Set.univ : Set X) →
    IsSeparatedHomogeneous b 2 X

/-- Definitional unfolding of `Papers.arxiv_2101_05762.IsRoundSpace`. -/
lemma isRoundSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsRoundSpace X = (∀ b : ℝ, 0 < b → ENNReal.ofReal b < Metric.ediam (Set.univ : Set X) →
      IsSeparatedHomogeneous b 2 X) := rfl

/-- Logical characterization of `Papers.arxiv_2101_05762.IsRoundSpace`. -/
@[simp, grind =]
lemma isRoundSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsRoundSpace X ↔ ∀ b : ℝ, 0 < b → ENNReal.ofReal b < Metric.ediam (Set.univ : Set X) →
      IsSeparatedHomogeneous b 2 X := Iff.rfl

/-- On a bounded pseudometric space $X$, roundness is equivalent to $(b, 2)$-homogeneity for every
real $b$ satisfying $0 < b < \mathrm{diam}(X)$. -/
theorem isRoundSpace_iff_of_boundedSpace {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    IsRoundSpace X ↔
      ∀ b : ℝ, 0 < b → b < Metric.diam (Set.univ : Set X) → IsSeparatedHomogeneous b 2 X := by
  have hfin : Metric.ediam (Set.univ : Set X) ≠ ⊤ := BoundedSpace.bounded_univ.ediam_ne_top
  rw [isRoundSpace_iff]
  refine forall_congr' fun b ↦ imp_congr_right fun hb ↦ imp_congr_left ?_
  rw [← ENNReal.ofReal_toReal hfin, ← Metric.diam]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le).mp,
    fun hlt ↦ (ENNReal.ofReal_lt_ofReal_iff (hb.trans hlt)).mpr hlt⟩

private lemma isRoundSpace_of_isometryEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (hX : IsRoundSpace X) :
    IsRoundSpace Y := by
  rw [isRoundSpace_iff] at hX ⊢
  intro b hb hdiam
  have heq : Metric.ediam (Set.univ : Set Y) = Metric.ediam (Set.univ : Set X) := by
    rw [← e.surjective.range_eq, ← Set.image_univ, e.ediam_image]
  exact (isSeparatedHomogeneous_isometryEquiv_iff e).mp (hX b hb (heq ▸ hdiam))

/-- Roundness of pseudometric spaces is invariant under isometric equivalence. -/
theorem isRoundSpace_isometryEquiv_iff {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    IsRoundSpace X ↔ IsRoundSpace Y :=
  ⟨isRoundSpace_of_isometryEquiv e, isRoundSpace_of_isometryEquiv e.symm⟩

section NormedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- In a nontrivial real normed space $E$, every sphere of positive radius $r > 0$ is nonempty. -/
theorem nonempty_sphere_of_nontrivial (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Nonempty (Metric.sphere x₀ r) :=
  (NormedSpace.sphere_nonempty.mpr hr.le).to_subtype

/-- Scoped `Nonempty` instance for spheres of positive radius `[Fact (0 < r)]` in a nontrivial real
normed space. -/
scoped instance instNonemptySphere (x₀ : E) (r : ℝ) [Fact (0 < r)] :
    Nonempty (Metric.sphere x₀ r) :=
  nonempty_sphere_of_nontrivial x₀ Fact.out

/-- In a nontrivial real normed space $E$, the extended intrinsic diameter of the sphere
`Metric.sphere x₀ r` ($r > 0$) equals `ENNReal.ofReal (2 * r)`. -/
theorem ediam_sphere_of_nontrivial (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Metric.ediam (Set.univ : Set (Metric.sphere x₀ r)) = ENNReal.ofReal (2 * r) := by
  have hi : Isometry ((↑) : Metric.sphere x₀ r → E) := Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [← hi.ediam_image, Subtype.coe_image_univ,
    ← ENNReal.ofReal_toReal Metric.isBounded_sphere.ediam_ne_top, ← Metric.diam,
    Metric.diam_sphere_eq x₀ hr.le]

/-- In a nontrivial real normed space $E$, the real diameter of the sphere `Metric.sphere x₀ r`
($r > 0$) equals $2r$. -/
theorem diam_sphere_of_nontrivial (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Metric.diam (Set.univ : Set (Metric.sphere x₀ r)) = 2 * r := by
  rw [Metric.diam, ediam_sphere_of_nontrivial x₀ hr, ENNReal.toReal_ofReal (by positivity)]

/-- Every sphere of positive radius $r > 0$ in a nontrivial real normed space is a round metric
space. -/
theorem isRoundSpace_sphere (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IsRoundSpace (Metric.sphere x₀ r) := by
  rw [isRoundSpace_iff]
  intro b hb hbdiam
  rw [ediam_sphere_of_nontrivial x₀ hr] at hbdiam
  have hbr : b < 2 * r := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hbdiam
  rw [isSeparatedHomogeneous_two_iff hb]
  intro x
  have hx : ‖(x : E) - x₀‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm] using x.2
  let y : E := (2 : ℝ) • x₀ - (x : E)
  have hy : y ∈ Metric.sphere x₀ r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have heq : y - x₀ = -((x : E) - x₀) := by dsimp only [y]; rw [two_smul]; abel
    rw [heq, norm_neg, hx]
  refine ⟨⟨y, hy⟩, ?_⟩
  have hxy : dist x (⟨y, hy⟩ : Metric.sphere x₀ r) = 2 * r := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have heq : (x : E) - y = (2 : ℝ) • ((x : E) - x₀) := by
      dsimp only [y]; rw [two_smul, two_smul]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg zero_le_two, hx]
  linarith

/-- A sphere of positive radius $r > 0$ in a nontrivial real normed space is not
$(a, 2)$-homogeneous for any $a > 2r$. -/
theorem not_isSeparatedHomogeneous_sphere_of_gt (x₀ : E) {r a : ℝ} (hr : 0 < r)
    (ha : 2 * r < a) :
    ¬ IsSeparatedHomogeneous a 2 (Metric.sphere x₀ r) := by
  intro h
  have : Nonempty (Metric.sphere x₀ r) := nonempty_sphere_of_nontrivial x₀ hr
  have hed := ofReal_le_ediam_of_isSeparatedHomogeneous (le_refl 2) h
  rw [ediam_sphere_of_nontrivial x₀ hr] at hed
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed]

end NormedSphere

private lemma ofReal_le_of_forall_lt {M : ℝ≥0∞} {d : ℝ}
    (hd : ∀ x : ℝ, x < d → ENNReal.ofReal x ≤ M) : ENNReal.ofReal d ≤ M := by
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  · rw [← ENNReal.ofReal_toReal hM]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    have hmid : ENNReal.ofReal ((M.toReal + d) / 2) ≤ ENNReal.ofReal M.toReal := by
      rw [ENNReal.ofReal_toReal hM]
      exact hd ((M.toReal + d) / 2) (by linarith)
    linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmid]

/-- If $X$ is a round pseudometric space, $0 < a$ with
`ENNReal.ofReal a < Metric.ediam (Set.univ : Set X)`, and $Y$ is not $(a, 2)$-homogeneous, then
$\mathrm{ediam}(X) - \mathrm{ENNReal.ofReal}(a) \le
2\,\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
theorem ediam_sub_le_two_mul_correspondenceEGHDist_of_isRoundSpace
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {a : ℝ}
    (hX : IsRoundSpace X) (ha : 0 < a) (had : ENNReal.ofReal a < Metric.ediam (Set.univ : Set X))
    (hY : ¬ IsSeparatedHomogeneous a 2 Y) :
    Metric.ediam (Set.univ : Set X) - ENNReal.ofReal a ≤ 2 * Metric.correspondenceEGHDist X Y := by
  by_cases hd : Metric.ediam (Set.univ : Set X) = ⊤
  · by_cases hgh_top : 2 * Metric.correspondenceEGHDist X Y = ⊤
    · rw [hgh_top]; exact le_top
    · exfalso
      set M : ℝ := (2 * Metric.correspondenceEGHDist X Y).toReal
      let b : ℝ := a + M + 1
      have hab : a < b := by
        dsimp only [b]
        linarith [ENNReal.toReal_nonneg (a := 2 * Metric.correspondenceEGHDist X Y)]
      have hle := ofReal_sub_le_two_mul_correspondenceEGHDist_of_isSeparatedHomogeneous
        ha hab (hX b (ha.trans hab) (hd ▸ ENNReal.ofReal_lt_top)) hY
      rw [← ENNReal.ofReal_toReal hgh_top] at hle
      have hreal : b - a ≤ M := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
      dsimp only [b] at hreal
      linarith
  · set D : ℝ := (Metric.ediam (Set.univ : Set X)).toReal
    have hD_eq : Metric.ediam (Set.univ : Set X) = ENNReal.ofReal D :=
      (ENNReal.ofReal_toReal hd).symm
    rw [hD_eq] at had ⊢
    have haD : a < D := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).mp had
    rw [← ENNReal.ofReal_sub D ha.le]
    refine ofReal_le_of_forall_lt fun x hx ↦ ?_
    by_cases hx0 : x ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hx0]; exact bot_le
    · push Not at hx0
      have hb_ediam : ENNReal.ofReal (a + x) < Metric.ediam (Set.univ : Set X) :=
        hD_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (ha.trans haD)).mpr (by linarith)
      simpa only [add_sub_cancel_left] using
        ofReal_sub_le_two_mul_correspondenceEGHDist_of_isSeparatedHomogeneous ha
          (lt_add_of_pos_right a hx0) (hX (a + x) (by positivity) hb_ediam) hY

/-- For spheres `Metric.sphere x₀ b` and `Metric.sphere y₀ a` ($b, a > 0$) in nontrivial real
normed spaces $E$ and $F$, their extended correspondence Gromov–Hausdorff distance satisfies
$\mathrm{ENNReal.ofReal}(2b - 2a) \le
2\,\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(S_b(x_0), S_a(y_0))$. -/
theorem ofReal_two_mul_sub_le_two_mul_correspondenceEGHDist_sphere
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    (x₀ : E) (y₀ : F) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ENNReal.ofReal (2 * b - 2 * a) ≤
      2 * Metric.correspondenceEGHDist (Metric.sphere x₀ b) (Metric.sphere y₀ a) := by
  refine ofReal_le_of_forall_lt fun x hx ↦ ?_
  by_cases hx0 : x ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hx0]; exact bot_le
  · push Not at hx0
    let c : ℝ := 2 * b - x
    have hca : 2 * a < c := by dsimp only [c]; linarith
    have hcb : c < 2 * b := by dsimp only [c]; linarith
    have hc_pos : 0 < c := by linarith
    have hc_ediam : ENNReal.ofReal c < Metric.ediam (Set.univ : Set (Metric.sphere x₀ b)) :=
      ediam_sphere_of_nontrivial x₀ hb ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hcb
    have hed := ediam_sub_le_two_mul_correspondenceEGHDist_of_isRoundSpace
      (isRoundSpace_sphere x₀ hb) hc_pos hc_ediam
      (not_isSeparatedHomogeneous_sphere_of_gt y₀ ha hca)
    rw [ediam_sphere_of_nontrivial x₀ hb, ← ENNReal.ofReal_sub (2 * b) hc_pos.le] at hed
    simpa only [c, sub_sub_cancel] using hed

/-- Compact Gromov–Hausdorff lower bound for round spaces: if $X$ is a nonempty compact round
metric space, $0 < a < \mathrm{diam}(X)$, and $Y$ is a nonempty compact metric space that is not
$(a, 2)$-homogeneous, then $\mathrm{diam}(X) - a \le 2\,\mathrm{d}_{\mathrm{GH}}(X, Y)$. -/
theorem diam_sub_le_two_mul_ghDist_of_isRoundSpace
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {a : ℝ}
    (hX : IsRoundSpace X) (ha : 0 < a) (had : a < Metric.diam (Set.univ : Set X))
    (hY : ¬ IsSeparatedHomogeneous a 2 Y) :
    Metric.diam (Set.univ : Set X) - a ≤ 2 * GromovHausdorff.ghDist X Y := by
  have hgh : 0 ≤ GromovHausdorff.ghDist X Y := dist_nonneg
  have hfin : Metric.ediam (Set.univ : Set X) ≠ ⊤ := isCompact_univ.isBounded.ediam_ne_top
  have hdiam_eq : Metric.ediam (Set.univ : Set X) =
      ENNReal.ofReal (Metric.diam (Set.univ : Set X)) :=
    (ENNReal.ofReal_toReal hfin).symm
  have had_ediam : ENNReal.ofReal a < Metric.ediam (Set.univ : Set X) :=
    hdiam_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (ha.trans had)).mpr had
  have hed := ediam_sub_le_two_mul_correspondenceEGHDist_of_isRoundSpace hX ha had_ediam hY
  rw [hdiam_eq, ← ENNReal.ofReal_sub _ ha.le,
    GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed

/-- For spheres `Metric.sphere x₀ b` and `Metric.sphere y₀ a` of positive radii `0 < b` and
`0 < a` in nontrivial finite-dimensional real normed spaces $E$ and $F$, their Gromov–Hausdorff
distance satisfies $2b - 2a \le 2\,\mathrm{d}_{\mathrm{GH}}(S_b(x_0), S_a(y_0))$. -/
theorem two_mul_sub_le_two_mul_ghDist_sphere
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] [FiniteDimensional ℝ F]
    (x₀ : E) (y₀ : F) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    let _hne_b : Nonempty (Metric.sphere x₀ b) := nonempty_sphere_of_nontrivial x₀ hb
    let _hne_a : Nonempty (Metric.sphere y₀ a) := nonempty_sphere_of_nontrivial y₀ ha
    2 * b - 2 * a ≤ 2 * GromovHausdorff.ghDist (Metric.sphere x₀ b) (Metric.sphere y₀ a) := by
  intro _ _
  have hgh : 0 ≤ GromovHausdorff.ghDist (Metric.sphere x₀ b) (Metric.sphere y₀ a) := dist_nonneg
  have hed := ofReal_two_mul_sub_le_two_mul_correspondenceEGHDist_sphere x₀ y₀ hb ha
  rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed

end RoundSpaces

end Papers.arxiv_2101_05762
