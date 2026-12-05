module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ol'ga Sipacheva, "The Covering Dimension of
   the Sorgenfrey Plane", arXiv:2110.08867, https://arxiv.org/abs/2110.08867. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.Dimension.CozeroCoveringDimension

import PaperLib.SetTheory.Descriptive.BernsteinPartition
import Mathlib.Topology.Baire.CompleteMetrizable
import Papers.arxiv_2110_08867.SorgenfreyProperties

/-!
# Infinite Covering Dimension of the Niemytzki Plane

This module formalizes Sipacheva's remark that the same Bernstein-partition and Baire-category
argument proves $\dim N = \infty$ for the Niemytzki (Moore) tangent-disk plane $N$:

1. **The Niemytzki plane carrier and tangent-disk topology**:
   `NiemytzkiPlane` models the closed upper half-plane $\mathbb{R} \times [0, \infty)$ equipped
   with the tangent-disk topology: Euclidean neighborhoods at points with $y > 0$ and tangent
   disks $\{(x, 0)\} \cup \{(u, v) : (u - x)^2 + (v - r)^2 < r^2\}$ at boundary points
   $(x, 0)$. We establish continuity of the coordinate projection `toProd`, `T2Space`, and
   closedness of every subset of the boundary line $L = \{(x, 0) : x \in \mathbb{R}\}$.
2. **Bernstein cover and shrinking exhaustion**:
   for $n \in \mathbb{N}$ and a partition $B : \mathrm{Fin}\,(n + 2) \to \mathrm{Set}\,\mathbb{R}$
   into pairwise disjoint Bernstein sets, define the $(n + 3)$-element open cover
   $\mathscr{U} = \{U_0, U_1, \dots, U_{n+2}\}$ with $U_0 = \{(x, y) : y > 0\}$ and
   $U_{i+1} = \bigcup_{x \in B_i} D(x, 1)$. Any open shrinking $\mathscr{V}$ covering $N$ has
   trace $V_{i+1} \cap L = \{(x, 0) : x \in B_i\}$ and monotone exhaustions
   $B_i(k) = \{x \in B_i : D(x, \frac{1}{k+1}) \subseteq V_{i+1}\}$ covering $B_i$.
3. **Infinite covering dimension**:
   applying `exists_nested_intervals_dense_inter`, locate $k$ and an interval $(a, b)$ on which
   each $B_i(k) \cap (a, b)$ is dense; the chord point $(\frac{a + b}{2}, \frac{1}{k+1})$ belongs
   to every $V_{j+1}$, forcing $\mathrm{ord}\,\mathscr{V} \ge n + 1$ and $\dim N = \infty$.

## Main declarations

- `Papers.arxiv_2110_08867.NiemytzkiPlane`,
  `Papers.arxiv_2110_08867.NiemytzkiPlane.boundaryPt`,
  `Papers.arxiv_2110_08867.NiemytzkiPlane.euclidBall`,
  `Papers.arxiv_2110_08867.NiemytzkiPlane.tangentDisk`:
  underlying carrier, boundary points, Euclidean balls, and tangent disks.
- `Papers.arxiv_2110_08867.NiemytzkiPlane.instTopologicalSpace`,
  `Papers.arxiv_2110_08867.NiemytzkiPlane.continuous_toProd`,
  `Papers.arxiv_2110_08867.NiemytzkiPlane.instT2Space`,
  `Papers.arxiv_2110_08867.NiemytzkiPlane.isOpen_tangentDisk`:
  the Niemytzki topology, Hausdorffness, and openness of tangent disks.
- `Papers.arxiv_2110_08867.niemytzkiCover`,
  `Papers.arxiv_2110_08867.niemytzkiDiskRadiusSet`,
  `Papers.arxiv_2110_08867.not_coverOrder_le_of_open_shrinking_niemytzkiCover`,
  `Papers.arxiv_2110_08867.coveringDim_niemytzkiPlane`:
  faithful Bernstein-Baire proof that $\dim N = \infty$.

## Source correspondence

- Paper: `main.tex` (`arXiv:2110.08867`, lines 234–236).
- `main.tex:234–236` (`Remark*`): `NiemytzkiPlane`, `niemytzkiCover`,
  `not_coverOrder_le_of_open_shrinking_niemytzkiCover`, `not_coveringDim_le_niemytzkiPlane`,
  `coveringDim_niemytzkiPlane`.

## Formalization notes

The remark summarizes the adaptation of the main proof to the Niemytzki plane, for which we use
the same corrected $(n + 2)$-Bernstein partition and monotone exhaustion direction.
-/

public section

namespace Papers.arxiv_2110_08867

open Descriptive Function Set TopologicalSpace Topology

section NiemytzkiSpace

/-- A point of the closed upper half-plane $\mathbb{R} \times [0, \infty)$ supporting the
Niemytzki (Moore) tangent-disk topology. -/
@[ext]
structure NiemytzkiPlane where
  /-- Horizontal coordinate in `ℝ`. -/
  x : ℝ
  /-- Vertical coordinate in `[0, ∞)`. -/
  y : ℝ
  /-- Nonnegativity of the vertical coordinate. -/
  nonneg : 0 ≤ y

namespace NiemytzkiPlane

/-- Embed `NiemytzkiPlane` into `ℝ × ℝ`. -/
@[expose] def toProd (p : NiemytzkiPlane) : ℝ × ℝ :=
  (p.x, p.y)

/-- Definitional formula for `NiemytzkiPlane.toProd`. -/
theorem toProd_def (p : NiemytzkiPlane) : p.toProd = (p.x, p.y) :=
  rfl

/-- `NiemytzkiPlane.toProd` is injective. -/
theorem toProd_injective : Function.Injective toProd := by
  intro p q h
  exact NiemytzkiPlane.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The boundary point `(x, 0)` on the horizontal axis. -/
@[expose] def boundaryPt (x : ℝ) : NiemytzkiPlane :=
  ⟨x, 0, le_rfl⟩

/-- Horizontal coordinate of `boundaryPt x`. -/
@[simp, grind =]
theorem boundaryPt_x (x : ℝ) : (boundaryPt x).x = x :=
  rfl

/-- Vertical coordinate of `boundaryPt x`. -/
@[simp, grind =]
theorem boundaryPt_y (x : ℝ) : (boundaryPt x).y = 0 :=
  rfl

/-- `boundaryPt` is injective. -/
theorem boundaryPt_injective : Function.Injective boundaryPt :=
  fun _ _ h ↦ congrArg NiemytzkiPlane.x h

/-- Equality characterization for `boundaryPt`. -/
@[simp, grind =]
theorem boundaryPt_inj {x₁ x₂ : ℝ} : boundaryPt x₁ = boundaryPt x₂ ↔ x₁ = x₂ :=
  boundaryPt_injective.eq_iff

instance instInhabited : Inhabited NiemytzkiPlane :=
  ⟨boundaryPt 0⟩

instance instNontrivial : Nontrivial NiemytzkiPlane :=
  ⟨⟨boundaryPt 0, boundaryPt 1, by simp⟩⟩

/-- The Euclidean open disk of radius `r` centered at `p` intersected with `NiemytzkiPlane`. -/
@[expose] def euclidBall (p : NiemytzkiPlane) (r : ℝ) : Set NiemytzkiPlane :=
  {q | (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 < r ^ 2}

/-- Membership characterization for `euclidBall`. -/
@[simp, grind =]
theorem mem_euclidBall_iff {p q : NiemytzkiPlane} {r : ℝ} :
    q ∈ euclidBall p r ↔ (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 < r ^ 2 :=
  Iff.rfl

/-- The tangent disk of radius `r` at boundary point `(x, 0)`: the union of `{(x, 0)}` and the
open Euclidean disk of radius `r` centered at `(x, r)`. -/
@[expose] def tangentDisk (x r : ℝ) : Set NiemytzkiPlane :=
  {p | p = boundaryPt x ∨ (0 < r ∧ (p.x - x) ^ 2 + (p.y - r) ^ 2 < r ^ 2)}

/-- Membership characterization for `tangentDisk`. -/
@[simp, grind =]
theorem mem_tangentDisk_iff {x r : ℝ} {p : NiemytzkiPlane} :
    p ∈ tangentDisk x r ↔ p = boundaryPt x ∨ (0 < r ∧ (p.x - x) ^ 2 + (p.y - r) ^ 2 < r ^ 2) :=
  Iff.rfl

/-- The center `boundaryPt x` belongs to `tangentDisk x r` for all `r : ℝ`. -/
theorem boundaryPt_mem_tangentDisk (x r : ℝ) : boundaryPt x ∈ tangentDisk x r :=
  Or.inl rfl

/-- Any point of `tangentDisk x r` different from `boundaryPt x` satisfies `0 < p.y`, `0 < r`,
and `(p.x - x) ^ 2 + (p.y - r) ^ 2 < r ^ 2`. -/
theorem pos_y_of_mem_tangentDisk_ne {x r : ℝ} {p : NiemytzkiPlane}
    (hp : p ∈ tangentDisk x r) (hne : p ≠ boundaryPt x) :
    0 < p.y ∧ 0 < r ∧ (p.x - x) ^ 2 + (p.y - r) ^ 2 < r ^ 2 := by
  rcases hp with rfl | ⟨hr, hball⟩
  · exact absurd rfl hne
  · have hy : 0 < p.y := by
      by_contra hle
      have hy0 : p.y = 0 := le_antisymm (not_lt.mp hle) p.nonneg
      rw [hy0] at hball
      nlinarith [sq_nonneg (p.x - x)]
    exact ⟨hy, hr, hball⟩

/-- Tangent disks at a boundary point are nested by radius: if `r₁ ≤ r₂`, then
`tangentDisk x r₁ ⊆ tangentDisk x r₂`. -/
theorem tangentDisk_mono {x r₁ r₂ : ℝ} (hrr : r₁ ≤ r₂) :
    tangentDisk x r₁ ⊆ tangentDisk x r₂ := by
  intro p hp
  rcases hp with rfl | ⟨hr₁, hball⟩
  · exact boundaryPt_mem_tangentDisk x r₂
  · refine Or.inr ⟨hr₁.trans_le hrr, ?_⟩
    have hy : 0 < p.y := (pos_y_of_mem_tangentDisk_ne (Or.inr ⟨hr₁, hball⟩) (by
      intro heq
      rw [heq] at hball
      simp only [boundaryPt_x, boundaryPt_y] at hball
      nlinarith [sq_nonneg (0 : ℝ)])).1
    nlinarith

/-- Euclidean balls centered at `p` are nested by radius for `0 ≤ r₁ ≤ r₂`. -/
theorem euclidBall_mono {p : NiemytzkiPlane} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    euclidBall p r₁ ⊆ euclidBall p r₂ := by
  intro q hq
  rw [mem_euclidBall_iff] at hq ⊢
  nlinarith

/-- Openness predicate defining the Niemytzki tangent-disk topology on `NiemytzkiPlane`. -/
@[expose] def IsOpenNiemytzki (U : Set NiemytzkiPlane) : Prop :=
  ∀ p ∈ U, (0 < p.y → ∃ r > 0, euclidBall p r ⊆ U) ∧
    (p.y = 0 → ∃ r > 0, tangentDisk p.x r ⊆ U)

/-- The Niemytzki tangent-disk topology on `NiemytzkiPlane`. -/
@[instance_reducible]
def instTopologicalSpace : TopologicalSpace NiemytzkiPlane where
  IsOpen := IsOpenNiemytzki
  isOpen_univ _ _ := ⟨fun _ ↦ ⟨1, one_pos, subset_univ _⟩, fun _ ↦ ⟨1, one_pos, subset_univ _⟩⟩
  isOpen_inter U V hU hV p hp := by
    refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
    · obtain ⟨r₁, hr₁, hsub₁⟩ := (hU p hp.1).1 hy
      obtain ⟨r₂, hr₂, hsub₂⟩ := (hV p hp.2).1 hy
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      refine ⟨r, hr, fun q hq ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
      · exact euclidBall_mono hr.le (min_le_left _ _) hq
      · exact euclidBall_mono hr.le (min_le_right _ _) hq
    · obtain ⟨r₁, hr₁, hsub₁⟩ := (hU p hp.1).2 hy0
      obtain ⟨r₂, hr₂, hsub₂⟩ := (hV p hp.2).2 hy0
      let r := min r₁ r₂
      refine ⟨r, lt_min hr₁ hr₂, fun q hq ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
      · exact tangentDisk_mono (min_le_left _ _) hq
      · exact tangentDisk_mono (min_le_right _ _) hq
  isOpen_sUnion S hS p hp := by
    obtain ⟨U, hUS, hpU⟩ := mem_sUnion.mp hp
    refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := (hS U hUS p hpU).1 hy
      exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩
    · obtain ⟨r, hr, hsub⟩ := (hS U hUS p hpU).2 hy0
      exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩

attribute [instance] instTopologicalSpace

/-- Characterization of open sets in `NiemytzkiPlane`. -/
theorem isOpen_iff_niemytzki {U : Set NiemytzkiPlane} :
    IsOpen U ↔ ∀ p ∈ U, (0 < p.y → ∃ r > 0, euclidBall p r ⊆ U) ∧
      (p.y = 0 → ∃ r > 0, tangentDisk p.x r ⊆ U) :=
  Iff.rfl

/-- The coordinate map `toProd : NiemytzkiPlane → ℝ × ℝ` is continuous. -/
theorem continuous_toProd : Continuous toProd := by
  rw [continuous_def]
  intro W hWo
  rw [isOpen_iff_niemytzki]
  intro p hp
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hWo p.toProd hp
  refine ⟨fun _ ↦ ⟨s, hs, fun q hq ↦ hball ?_⟩, fun hy0 ↦ ⟨s / 2, half_pos hs, fun q hq ↦ hball ?_⟩⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    rw [mem_euclidBall_iff] at hq
    have hx : |q.x - p.x| < s := by
      have hsq : |q.x - p.x| ^ 2 < s ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (q.y - p.y)]
      nlinarith [abs_nonneg (q.x - p.x)]
    have hy : |q.y - p.y| < s := by
      have hsq : |q.y - p.y| ^ 2 < s ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (q.x - p.x)]
      nlinarith [abs_nonneg (q.y - p.y)]
    exact ⟨by simpa [toProd, Real.dist_eq] using hx, by simpa [toProd, Real.dist_eq] using hy⟩
  · rcases hq with rfl | ⟨_, hdisk⟩
    · simpa [toProd, boundaryPt, hy0] using (Metric.mem_ball_self (x := p.toProd) hs)
    · have hxy_bound : (q.x - p.x) ^ 2 + q.y ^ 2 < s * q.y := by nlinarith
      have hqy_pos : 0 < q.y := by
        by_contra hle
        nlinarith [sq_nonneg (q.x - p.x), sq_nonneg q.y]
      have hqy_lt : q.y < s := by nlinarith [sq_nonneg (q.x - p.x)]
      have hqx_lt : |q.x - p.x| < s := by
        have hsq : |q.x - p.x| ^ 2 < s ^ 2 := by
          rw [sq_abs]
          nlinarith [sq_nonneg q.y]
        nlinarith [abs_nonneg (q.x - p.x)]
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [toProd, Real.dist_eq] using hqx_lt, ?_⟩
      simpa [Real.dist_eq, toProd, hy0, abs_of_pos hqy_pos] using hqy_lt

instance instT2Space : T2Space NiemytzkiPlane :=
  T2Space.of_injective_continuous toProd_injective continuous_toProd

/-- Every tangent disk `tangentDisk x r` with `0 < r` is open in `NiemytzkiPlane`. -/
theorem isOpen_tangentDisk {x r : ℝ} (hr : 0 < r) : IsOpen (tangentDisk x r) := by
  let D : Set (ℝ × ℝ) := {z | (z.1 - x) ^ 2 + (z.2 - r) ^ 2 < r ^ 2}
  have hDo : IsOpen D := isOpen_lt
    (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2))
    continuous_const
  have hpre_open : IsOpen (toProd ⁻¹' D) := hDo.preimage continuous_toProd
  rw [isOpen_iff_niemytzki]
  intro p hp
  refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
  · have hpne : p ≠ boundaryPt x := fun heq ↦ by
      rw [heq, boundaryPt_y] at hy
      exact lt_irrefl 0 hy
    obtain ⟨-, -, hball⟩ := pos_y_of_mem_tangentDisk_ne hp hpne
    obtain ⟨s, hs, hsub⟩ := (isOpen_iff_niemytzki.mp hpre_open p hball).1 hy
    exact ⟨s, hs, fun q hq ↦ Or.inr ⟨hr, hsub hq⟩⟩
  · have hpx : p.x = x := by
      rcases hp with rfl | ⟨_, hball⟩
      · rfl
      · rw [hy0] at hball
        exfalso
        nlinarith [sq_nonneg (p.x - x)]
    have heq : p = boundaryPt x := NiemytzkiPlane.ext hpx hy0
    subst heq
    exact ⟨r, hr, Subset.rfl⟩

/-- The open upper half-plane `{p : NiemytzkiPlane | 0 < p.y}`. -/
@[expose] def upperHalf : Set NiemytzkiPlane :=
  {p | 0 < p.y}

/-- The open upper half-plane is open in `NiemytzkiPlane`. -/
theorem isOpen_upperHalf : IsOpen upperHalf :=
  (isOpen_lt continuous_const continuous_snd).preimage continuous_toProd

/-- The boundary line `L = {p : NiemytzkiPlane | p.y = 0}`. -/
@[expose] def boundaryLine : Set NiemytzkiPlane :=
  {p | p.y = 0}

/-- Characterization of membership in `boundaryLine`. -/
@[simp, grind =]
theorem mem_boundaryLine_iff {p : NiemytzkiPlane} : p ∈ boundaryLine ↔ p.y = 0 :=
  Iff.rfl

/-- Every point of `boundaryLine` is of the form `boundaryPt x`. -/
theorem mem_boundaryLine_iff_exists {p : NiemytzkiPlane} :
    p ∈ boundaryLine ↔ ∃ x : ℝ, p = boundaryPt x := by
  refine ⟨fun h ↦ ⟨p.x, NiemytzkiPlane.ext rfl h⟩, ?_⟩
  rintro ⟨x, rfl⟩
  rfl

/-- Every subset of `boundaryLine` is closed in `NiemytzkiPlane` (so `boundaryLine` is closed and
discrete). -/
theorem isClosed_subset_boundaryLine {A : Set NiemytzkiPlane} (hA : A ⊆ boundaryLine) :
    IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_niemytzki]
  intro p hpA
  refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
  · have hsub : upperHalf ⊆ Aᶜ := fun q hq hqA ↦
      ne_of_gt hq (hA hqA)
    obtain ⟨r, hr, hball⟩ := (isOpen_iff_niemytzki.mp isOpen_upperHalf p hy).1 hy
    exact ⟨r, hr, hball.trans hsub⟩
  · refine ⟨1, one_pos, fun q hq hqA ↦ ?_⟩
    have hqy : q.y = 0 := hA hqA
    have hq_eq : q = boundaryPt p.x := by
      rcases hq with rfl | ⟨_, hdisk⟩
      · rfl
      · rw [hqy] at hdisk
        exfalso
        nlinarith [sq_nonneg (q.x - p.x)]
    have hp_eq : p = boundaryPt p.x := NiemytzkiPlane.ext rfl hy0
    exact hpA (hp_eq ▸ hq_eq ▸ hqA)

/-- Every open neighborhood of `boundaryPt x` contains `tangentDisk x r` for some `r > 0`. -/
theorem exists_tangentDisk_subset_of_mem_open {U : Set NiemytzkiPlane} (hUo : IsOpen U)
    {x : ℝ} (hx : boundaryPt x ∈ U) :
    ∃ r > 0, tangentDisk x r ⊆ U :=
  (isOpen_iff_niemytzki.mp hUo (boundaryPt x) hx).2 rfl

end NiemytzkiPlane

end NiemytzkiSpace

section NiemytzkiDimension

open NiemytzkiPlane

/-- The $(n + 3)$-element Bernstein open cover $\mathscr{U} = \{U_0, U_1, \dots, U_{n+2}\}$ of
`NiemytzkiPlane` associated to $B : \mathrm{Fin}\,(n + 2) \to \mathrm{Set}\,\mathbb{R}$:
$U_0 = \{p : 0 < p.y\}$ and $U_{i+1} = \bigcup_{x \in B_i} D(x, 1)$. -/
@[expose] noncomputable def niemytzkiCover {n : ℕ} (B : Fin (n + 2) → Set ℝ) :
    Fin (n + 3) → Set NiemytzkiPlane :=
  Fin.cases upperHalf fun i ↦ ⋃ x ∈ B i, tangentDisk x 1

/-- Evaluation of `niemytzkiCover` at index `0`. -/
@[simp, grind =]
theorem niemytzkiCover_zero {n : ℕ} (B : Fin (n + 2) → Set ℝ) :
    niemytzkiCover B 0 = upperHalf :=
  rfl

/-- Evaluation of `niemytzkiCover` at successor index `i.succ`. -/
@[simp, grind =]
theorem niemytzkiCover_succ {n : ℕ} (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 2)) :
    niemytzkiCover B i.succ = ⋃ x ∈ B i, tangentDisk x 1 :=
  rfl

/-- Each member of `niemytzkiCover B` is open in `NiemytzkiPlane`. -/
theorem isOpen_niemytzkiCover {n : ℕ} (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 3)) :
    IsOpen (niemytzkiCover B i) := by
  induction i using Fin.cases with
  | zero =>
    rw [niemytzkiCover_zero]
    exact isOpen_upperHalf
  | succ j =>
    rw [niemytzkiCover_succ]
    exact isOpen_biUnion fun x _ ↦ isOpen_tangentDisk one_pos

/-- If `B` covers `ℝ`, then `niemytzkiCover B` covers `NiemytzkiPlane`. -/
theorem iUnion_niemytzkiCover {n : ℕ} {B : Fin (n + 2) → Set ℝ}
    (hB_cov : (⋃ i, B i) = Set.univ) :
    (⋃ i, niemytzkiCover B i) = Set.univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  rcases lt_or_eq_of_le p.nonneg with hy | hy0
  · exact mem_iUnion.mpr ⟨0, hy⟩
  · have hp_mem : p.x ∈ ⋃ i, B i := hB_cov ▸ mem_univ p.x
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp_mem
    refine mem_iUnion.mpr ⟨j.succ, ?_⟩
    rw [niemytzkiCover_succ]
    refine mem_biUnion hj ?_
    have heq : p = boundaryPt p.x := NiemytzkiPlane.ext rfl hy0.symm
    rw [heq]
    exact boundaryPt_mem_tangentDisk p.x 1

/-- Trace of `niemytzkiCover B i.succ` on `boundaryLine`. -/
theorem niemytzkiCover_succ_inter_boundaryLine {n : ℕ} (B : Fin (n + 2) → Set ℝ)
    (i : Fin (n + 2)) :
    niemytzkiCover B i.succ ∩ boundaryLine = boundaryPt '' B i := by
  ext p
  simp only [mem_inter_iff, mem_boundaryLine_iff, niemytzkiCover_succ, mem_iUnion,
    exists_prop, mem_image]
  constructor
  · rintro ⟨⟨x, hxB, hdisk⟩, hp0⟩
    rcases hdisk with rfl | ⟨_, hball⟩
    · exact ⟨x, hxB, rfl⟩
    · rw [hp0] at hball
      exfalso
      nlinarith [sq_nonneg (p.x - x)]
  · rintro ⟨x, hxB, rfl⟩
    exact ⟨⟨x, hxB, boundaryPt_mem_tangentDisk x 1⟩, rfl⟩

/-- In any covering shrinking `V` of `niemytzkiCover B` for pairwise disjoint `B`, each
`V i.succ` has exact boundary trace `boundaryPt '' B i`. -/
theorem niemytzkiShrinking_succ_inter_boundaryLine {n : ℕ} {B : Fin (n + 2) → Set ℝ}
    (hB_disj : Pairwise (Disjoint on B))
    {V : Fin (n + 3) → Set NiemytzkiPlane}
    (hVU : ∀ i, V i ⊆ niemytzkiCover B i) (hV_cov : (⋃ i, V i) = Set.univ)
    (i : Fin (n + 2)) :
    V i.succ ∩ boundaryLine = boundaryPt '' B i := by
  refine Subset.antisymm ?_ ?_
  · rw [← niemytzkiCover_succ_inter_boundaryLine B i]
    exact Set.inter_subset_inter_left boundaryLine (hVU i.succ)
  · rintro _ ⟨x, hxB, rfl⟩
    refine ⟨?_, rfl⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ (boundaryPt x))
    induction m using Fin.cases with
    | zero =>
      have hm0 : boundaryPt x ∈ upperHalf := hVU 0 hm
      change (0 : ℝ) < 0 at hm0
      exact absurd hm0 (lt_irrefl 0)
    | succ j =>
      have hmj : boundaryPt x ∈ niemytzkiCover B j.succ ∩ boundaryLine :=
        ⟨hVU j.succ hm, rfl⟩
      rw [niemytzkiCover_succ_inter_boundaryLine B j] at hmj
      obtain ⟨y, hyB, hy_eq⟩ := hmj
      have hxy : x = y := boundaryPt_inj.mp hy_eq.symm
      rcases eq_or_ne j i with rfl | hne
      · exact hm
      · exact False.elim (Set.disjoint_left.mp (hB_disj hne) (hxy ▸ hyB) hxB)

/-- The exhaustion subset `B_i(k)` of `x ∈ B_i` whose tangent disk of radius `1 / (k + 1)` at
`(x, 0)` lies inside `V_{i+1}`. -/
@[expose] def niemytzkiDiskRadiusSet {n : ℕ} (V : Fin (n + 3) → Set NiemytzkiPlane)
    (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 2)) (k : ℕ) : Set ℝ :=
  {x ∈ B i | tangentDisk x (1 / ((k : ℝ) + 1)) ⊆ V i.succ}

/-- Membership characterization for `niemytzkiDiskRadiusSet`. -/
@[simp, grind =]
theorem mem_niemytzkiDiskRadiusSet_iff {n : ℕ} {V : Fin (n + 3) → Set NiemytzkiPlane}
    {B : Fin (n + 2) → Set ℝ} {i : Fin (n + 2)} {k : ℕ} {x : ℝ} :
    x ∈ niemytzkiDiskRadiusSet V B i k ↔
      x ∈ B i ∧ tangentDisk x (1 / ((k : ℝ) + 1)) ⊆ V i.succ :=
  Iff.rfl

/-- `niemytzkiDiskRadiusSet V B i` is monotone increasing in `k`. -/
theorem niemytzkiDiskRadiusSet_mono {n : ℕ} (V : Fin (n + 3) → Set NiemytzkiPlane)
    (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 2)) ⦃m k : ℕ⦄ (hmk : m ≤ k) :
    niemytzkiDiskRadiusSet V B i m ⊆ niemytzkiDiskRadiusSet V B i k := by
  intro x hx
  rw [mem_niemytzkiDiskRadiusSet_iff] at hx ⊢
  refine ⟨hx.1, Subset.trans (tangentDisk_mono ?_) hx.2⟩
  have hden : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
  exact one_div_le_one_div_of_le (by positivity) hden

/-- For an open shrinking `V` covering `NiemytzkiPlane` of `niemytzkiCover B` (with `B`
pairwise disjoint), each `B i` is exhausted by `⋃ k, niemytzkiDiskRadiusSet V B i k`. -/
theorem subset_iUnion_niemytzkiDiskRadiusSet {n : ℕ} {B : Fin (n + 2) → Set ℝ}
    (hB_disj : Pairwise (Disjoint on B))
    {V : Fin (n + 3) → Set NiemytzkiPlane}
    (hVo : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ niemytzkiCover B i)
    (hV_cov : (⋃ i, V i) = Set.univ) (i : Fin (n + 2)) :
    B i ⊆ ⋃ k : ℕ, niemytzkiDiskRadiusSet V B i k := by
  intro x hxB
  have hxV : boundaryPt x ∈ V i.succ := by
    have hmem : boundaryPt x ∈ boundaryPt '' B i := ⟨x, hxB, rfl⟩
    rw [← niemytzkiShrinking_succ_inter_boundaryLine hB_disj hVU hV_cov i] at hmem
    exact hmem.1
  obtain ⟨r, hr, hdisk⟩ := exists_tangentDisk_subset_of_mem_open (hVo i.succ) hxV
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  exact mem_iUnion.mpr ⟨k, hxB, (tangentDisk_mono hk.le).trans hdisk⟩

/-- Every open shrinking `V` covering `NiemytzkiPlane` of `niemytzkiCover B` (for a pairwise
disjoint family of Bernstein sets `B`) contains a point lying in `⋂ j : Fin (n + 2), V j.succ`,
and therefore fails `HasCoverOrderLE V n`. -/
theorem not_hasCoverOrderLE_of_open_shrinking_niemytzkiCover {n : ℕ}
    {B : Fin (n + 2) → Set ℝ} (hB : ∀ i, IsBernsteinSet (B i))
    (hB_disj : Pairwise (Disjoint on B))
    {V : Fin (n + 3) → Set NiemytzkiPlane}
    (hVo : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ niemytzkiCover B i)
    (hV_cov : (⋃ i, V i) = Set.univ) :
    ¬ HasCoverOrderLE V n := by
  let C : Fin (n + 2) → ℕ → Set ℝ := niemytzkiDiskRadiusSet V B
  obtain ⟨k, a, b, hab, hcl⟩ :=
    exists_common_interval_dense_inter (n + 1) B hB C
      (fun i ⦃p q⦄ hpq ↦ niemytzkiDiskRadiusSet_mono V B i hpq)
      (fun i ↦ subset_iUnion_niemytzkiDiskRadiusSet hB_disj hVo hVU hV_cov i)
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  let mid : ℝ := (a + b) / 2
  let δ : ℝ := min ((b - a) / 2) r
  have hδ : 0 < δ := lt_min (by linarith) hr_pos
  have hmid_mem : mid ∈ Set.Icc a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let pt : NiemytzkiPlane := ⟨mid, r, hr_pos.le⟩
  have hpt_succ : ∀ j : Fin (n + 2), pt ∈ V j.succ := by
    intro j
    have hmid_cl : mid ∈ closure (C j k ∩ Set.Ioo a b) := by
      rw [hcl j]
      exact hmid_mem
    obtain ⟨xj, hxj_open, hxj_mem⟩ :=
      mem_closure_iff.mp hmid_cl (Set.Ioo (mid - δ) (mid + δ)) isOpen_Ioo
        ⟨by linarith, by linarith⟩
    have hdiff : |mid - xj| < r := by
      rw [abs_sub_lt_iff]
      have hδ1 : δ ≤ r := min_le_right _ _
      constructor <;> linarith [hxj_open.1, hxj_open.2]
    refine hxj_mem.1.2 (Or.inr ⟨hr_pos, ?_⟩)
    dsimp only [pt]
    rw [← sq_abs (mid - xj)]
    have hsq : |mid - xj| ^ 2 < r ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (mid - xj)]) hdiff
    dsimp only [r] at hsq
    nlinarith [sq_nonneg (mid - xj)]
  intro hord
  let S : Finset (Fin (n + 3)) := Finset.univ.image Fin.succ
  have hScard : n + 1 < S.card := by
    rw [Finset.card_image_of_injective _ (Fin.succ_injective (n := n + 2)), Finset.card_fin]
    omega
  have hempty : (⋂ j ∈ S, V j) = ∅ := hord S hScard
  have hpt_inter : pt ∈ ⋂ j ∈ S, V j := by
    rw [mem_iInter₂]
    rintro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    exact hpt_succ j
  rw [hempty] at hpt_inter
  exact hpt_inter

/-- Every open shrinking `V` of `niemytzkiCover B` fails `coverOrder V ≤ n`. -/
theorem not_coverOrder_le_of_open_shrinking_niemytzkiCover {n : ℕ}
    {B : Fin (n + 2) → Set ℝ} (hB : ∀ i, IsBernsteinSet (B i))
    (hB_disj : Pairwise (Disjoint on B))
    {V : Fin (n + 3) → Set NiemytzkiPlane}
    (hVo : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ niemytzkiCover B i)
    (hV_cov : (⋃ i, V i) = Set.univ) :
    ¬ coverOrder V ≤ (n : WithBot ℕ∞) := by
  rw [coverOrder_le_iff]
  exact not_hasCoverOrderLE_of_open_shrinking_niemytzkiCover hB hB_disj hVo hVU hV_cov

/-- The covering dimension of `NiemytzkiPlane` is not bounded above by any natural number `n`. -/
theorem not_coveringDim_le_niemytzkiPlane (n : ℕ) :
    ¬ coveringDim NiemytzkiPlane ≤ n := by
  intro hle
  obtain ⟨B, hB_disj, hB_cov, hB⟩ := exists_fin_succ_partition_isBernsteinSet_real n
  obtain ⟨V, hVo, hVU, hV_cov, hV_ord⟩ :=
    coveringDim_le_iff_forall_isOpen_cover_exists_shrinking.mp hle (n + 3)
      (niemytzkiCover B) (isOpen_niemytzkiCover B) (iUnion_niemytzkiCover hB_cov)
  exact not_coverOrder_le_of_open_shrinking_niemytzkiCover hB hB_disj hVo hVU hV_cov hV_ord

/-- **Remark**: By the same Bernstein-partition and Baire-category argument, the Čech covering
dimension of the Niemytzki plane is infinite ($\dim N = \infty$). -/
theorem coveringDim_niemytzkiPlane : coveringDim NiemytzkiPlane = ⊤ := by
  rw [coveringDim_eq_top_iff, hasFiniteCoveringDim_iff]
  rintro ⟨n, hn⟩
  exact not_coveringDim_le_niemytzkiPlane n (coveringDim_le_iff.mpr hn)

end NiemytzkiDimension

end Papers.arxiv_2110_08867
