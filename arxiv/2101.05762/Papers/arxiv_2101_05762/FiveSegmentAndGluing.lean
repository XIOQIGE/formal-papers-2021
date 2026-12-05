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

public import Papers.arxiv_2101_05762.PlanarDistortion
public import Papers.arxiv_2101_05762.ShortAndTripleWrap

import Papers.arxiv_2101_05762.HyperspaceAndGH

/-!
# Five-Segment Planar Correspondence and Long-Segment Semicircle Gluing

This module formalizes Sections 6.4–6.6 (lines 729–827) of Yibo Ji and Alexey A. Tuzhilin,
*Gromov–Hausdorff Distance Between Segment and Circle* (`arXiv:2101.05762v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Five-segment planar correspondence (``)**: planar union
   $P_\lambda \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$ of five line segments with
   distortion $\lambda - \pi$, yielding
   $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) = \frac{\lambda - \pi}{2}$ for
   $\frac{5\pi}{3} \le \lambda \le 2\pi$.
2. **Truncated five-segment upper bound (lines 793–803)**: subgraph
   $R'_\lambda \subseteq P_{5\pi/3}$ establishing
   $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \le \frac{\pi}{3}$ for
   $\pi \le \lambda \le \frac{5\pi}{3}$ and, combined with the triple-wrap construction, across
   $\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$.
3. **Long-segment semicircle gluing (``)**: metric gluing of
   $[-\lambda/2, \lambda/2]$ and `AddCircle (2 * Real.pi)` along the isometric semicircle
   $[-\pi/2, \pi/2]$, proving
   $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) = \frac{\lambda - \pi}{2}$ for $\lambda \ge 2\pi$
   and hence for all $\lambda \ge \frac{5\pi}{3}$.

## Main declarations

- `Papers.arxiv_2101_05762.segCircleVertexA`,
  `Papers.arxiv_2101_05762.segCircleVertexB`,
  `Papers.arxiv_2101_05762.segCircleVertexC`,
  `Papers.arxiv_2101_05762.segCircleVertexD`,
  `Papers.arxiv_2101_05762.fiveSegPlanarSet`,
  `Papers.arxiv_2101_05762.fiveSegPlanarSet_subset_distortionDomain`,
  `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_eq_of_le_two_pi`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_of_le_two_pi`.
- `Papers.arxiv_2101_05762.truncatedFiveSegPlanarSet`,
  `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_le_pi_div_three_of_pi_le`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_le_pi_div_three_of_pi_le`,
  `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_le_pi_div_three`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_le_pi_div_three`.
- `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_eq_of_two_pi_le`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_of_two_pi_le`,
  `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_eq_of_five_pi_div_three_le`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_of_five_pi_div_three_le`.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- `` (lines 729–778): `fiveSegPlanarSet`,
  `fiveSegPlanarSet_subset_distortionDomain`, `ghDist_Icc_sphere1_eq_of_le_two_pi`,
  `toReal_correspondenceEGHDist_Icc_sphere1_eq_of_le_two_pi`.
- Middle-plateau subgraph upper bound (lines 793–803): `truncatedFiveSegPlanarSet`,
  `ghDist_Icc_sphere1_le_pi_div_three_of_pi_le`, `ghDist_Icc_sphere1_le_pi_div_three`.
- `` (lines 805–826): `ghDist_Icc_sphere1_eq_of_two_pi_le`,
  `ghDist_Icc_sphere1_eq_of_five_pi_div_three_le`.

## Formalization Notes

Minor proof-prose typographical notes (not affecting any theorem statement):
1. In `` (line 774 of `JiTuzhilin.tex`), the display writes
   $|BB'| = \sqrt{2}\pi < \sqrt{2}\pi - \frac{\lambda - \pi}{\sqrt{2}}$ with a right-hand sign typo;
   the rose-strip bound at $(B, B')$ is $|2\pi - 2\pi| = 0 \le \lambda - \pi$.
2. In `` (line 814), the prose writes $Y = \{e^{it} : 0 < t < 2\}$ for the
   unit circle $\{e^{it} : 0 \le t \le 2\pi\}$.
-/

public section

namespace Papers.arxiv_2101_05762

open GromovHausdorff Metric Set
open scoped ENNReal NNReal Topology Papers.arxiv_2101_05762

/-! ### Five-Segment Planar Correspondence ($\frac{5\pi}{3} \le \lambda \le 2\pi$) -/

section FiveSegmentPlanar

/-- Planar vertex $A(\lambda) = (\frac{\lambda - \pi}{2}, \pi)$ of the five-segment
correspondence. -/
noncomputable def segCircleVertexA (l : ℝ) : ℝ × ℝ := ((l - Real.pi) / 2, Real.pi)

/-- Equational unfolding of `segCircleVertexA`. -/
theorem segCircleVertexA_def (l : ℝ) :
    segCircleVertexA l = ((l - Real.pi) / 2, Real.pi) := by rfl

/-- First coordinate of `segCircleVertexA`. -/
@[simp, grind =]
theorem segCircleVertexA_fst (l : ℝ) : (segCircleVertexA l).1 = (l - Real.pi) / 2 := by rfl

/-- Second coordinate of `segCircleVertexA`. -/
@[simp, grind =]
theorem segCircleVertexA_snd (l : ℝ) : (segCircleVertexA l).2 = Real.pi := by rfl

/-- Planar vertex $B = (\frac{\pi}{2}, \frac{\pi}{2})$ of the five-segment correspondence. -/
noncomputable def segCircleVertexB : ℝ × ℝ := (Real.pi / 2, Real.pi / 2)

/-- Equational unfolding of `segCircleVertexB`. -/
theorem segCircleVertexB_def : segCircleVertexB = (Real.pi / 2, Real.pi / 2) := by rfl

/-- First coordinate of `segCircleVertexB`. -/
@[simp, grind =]
theorem segCircleVertexB_fst : segCircleVertexB.1 = Real.pi / 2 := by rfl

/-- Second coordinate of `segCircleVertexB`. -/
@[simp, grind =]
theorem segCircleVertexB_snd : segCircleVertexB.2 = Real.pi / 2 := by rfl

/-- Planar vertex $C(\lambda) = (\frac{\lambda + \pi}{4}, \frac{\lambda + \pi}{4})$ of the
five-segment correspondence. -/
noncomputable def segCircleVertexC (l : ℝ) : ℝ × ℝ := ((l + Real.pi) / 4, (l + Real.pi) / 4)

/-- Equational unfolding of `segCircleVertexC`. -/
theorem segCircleVertexC_def (l : ℝ) :
    segCircleVertexC l = ((l + Real.pi) / 4, (l + Real.pi) / 4) := by rfl

/-- First coordinate of `segCircleVertexC`. -/
@[simp, grind =]
theorem segCircleVertexC_fst (l : ℝ) : (segCircleVertexC l).1 = (l + Real.pi) / 4 := by rfl

/-- Second coordinate of `segCircleVertexC`. -/
@[simp, grind =]
theorem segCircleVertexC_snd (l : ℝ) : (segCircleVertexC l).2 = (l + Real.pi) / 4 := by rfl

/-- Planar vertex $D(\lambda) = (\frac{\lambda}{2}, \frac{\pi}{2})$ of the five-segment
correspondence. -/
noncomputable def segCircleVertexD (l : ℝ) : ℝ × ℝ := (l / 2, Real.pi / 2)

/-- Equational unfolding of `segCircleVertexD`. -/
theorem segCircleVertexD_def (l : ℝ) : segCircleVertexD l = (l / 2, Real.pi / 2) := by rfl

/-- First coordinate of `segCircleVertexD`. -/
@[simp, grind =]
theorem segCircleVertexD_fst (l : ℝ) : (segCircleVertexD l).1 = l / 2 := by rfl

/-- Second coordinate of `segCircleVertexD`. -/
@[simp, grind =]
theorem segCircleVertexD_snd (l : ℝ) : (segCircleVertexD l).2 = Real.pi / 2 := by rfl

/-- Five-segment planar set $P_\lambda \subseteq \mathbb{R}^2$ formed by $[-C, C]$, $[C, D]$,
$[-C, -D]$, $[A, B]$, and $[-A, -B]$. -/
noncomputable def fiveSegPlanarSet (l : ℝ) : Set (ℝ × ℝ) :=
  segment ℝ (-segCircleVertexC l) (segCircleVertexC l) ∪
    segment ℝ (segCircleVertexC l) (segCircleVertexD l) ∪
    segment ℝ (-segCircleVertexC l) (-segCircleVertexD l) ∪
    segment ℝ (segCircleVertexA l) segCircleVertexB ∪
    segment ℝ (-segCircleVertexA l) (-segCircleVertexB)

/-- Equational unfolding of `fiveSegPlanarSet`. -/
theorem fiveSegPlanarSet_def (l : ℝ) :
    fiveSegPlanarSet l =
      segment ℝ (-segCircleVertexC l) (segCircleVertexC l) ∪
        segment ℝ (segCircleVertexC l) (segCircleVertexD l) ∪
        segment ℝ (-segCircleVertexC l) (-segCircleVertexD l) ∪
        segment ℝ (segCircleVertexA l) segCircleVertexB ∪
        segment ℝ (-segCircleVertexA l) (-segCircleVertexB) := by rfl

private lemma segment_subset_Icc_prod {x₁ x₂ y₁ y₂ : ℝ} {u v : ℝ × ℝ}
    (hu : u ∈ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)
    (hv : v ∈ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) :
    segment ℝ u v ⊆ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  exact ⟨⟨by nlinarith [hu.1.1, hv.1.1], by nlinarith [hu.1.2, hv.1.2]⟩,
    ⟨by nlinarith [hu.2.1, hv.2.1], by nlinarith [hu.2.2, hv.2.2]⟩⟩

private lemma neg_mem_symm_rect {l : ℝ} {u : ℝ × ℝ}
    (hu : u ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) :
    -u ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi := by
  simp only [Set.mem_prod, Set.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hu ⊢
  exact ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩,
    ⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩⟩

/-- For $\pi \le \lambda \le 2\pi$, the five-segment set $P_\lambda$ lies inside the rectangle
$[-\lambda/2, \lambda/2] \times [-\pi, \pi]$. -/
theorem fiveSegPlanarSet_subset_rect {l : ℝ} (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 2 * Real.pi) :
    fiveSegPlanarSet l ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi := by
  have hA : segCircleVertexA l ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi := by
    dsimp only [segCircleVertexA, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], le_rfl⟩⟩
  have hB : segCircleVertexB ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi := by
    dsimp only [segCircleVertexB, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hC : segCircleVertexC l ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi := by
    dsimp only [segCircleVertexC, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hD : segCircleVertexD l ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi := by
    dsimp only [segCircleVertexD, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith [Real.pi_pos], le_rfl⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  rw [fiveSegPlanarSet_def]
  exact Set.union_subset
    (Set.union_subset
      (Set.union_subset
        (Set.union_subset (segment_subset_Icc_prod (neg_mem_symm_rect hC) hC)
          (segment_subset_Icc_prod hC hD))
        (segment_subset_Icc_prod (neg_mem_symm_rect hC) (neg_mem_symm_rect hD)))
      (segment_subset_Icc_prod hA hB))
    (segment_subset_Icc_prod (neg_mem_symm_rect hA) (neg_mem_symm_rect hB))

private lemma exists_snd_mem_segment (u v : ℝ × ℝ) (t : ℝ)
    (huv : u.1 < v.1) (ht₁ : u.1 ≤ t) (ht₂ : t ≤ v.1) :
    ∃ φ, (t, φ) ∈ segment ℝ u v := by
  have hpos : 0 < v.1 - u.1 := sub_pos.mpr huv
  let θ : ℝ := (t - u.1) / (v.1 - u.1)
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht₁) hpos.le
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right ht₂ u.1))
  let p : ℝ × ℝ := (1 - θ) • u + θ • v
  have hp_mem : p ∈ segment ℝ u v := ⟨1 - θ, θ, hθ₁, hθ₀, sub_add_cancel 1 θ, rfl⟩
  have hp_fst : p.1 = t := by
    dsimp only [p, θ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [hpos.ne']; ring
  exact ⟨p.2, hp_fst ▸ hp_mem⟩

private lemma exists_fst_mem_segment (u v : ℝ × ℝ) (φ : ℝ)
    (huv : u.2 < v.2) (hφ₁ : u.2 ≤ φ) (hφ₂ : φ ≤ v.2) :
    ∃ t, (t, φ) ∈ segment ℝ u v := by
  have hpos : 0 < v.2 - u.2 := sub_pos.mpr huv
  let θ : ℝ := (φ - u.2) / (v.2 - u.2)
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hφ₁) hpos.le
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right hφ₂ u.2))
  let p : ℝ × ℝ := (1 - θ) • u + θ • v
  have hp_mem : p ∈ segment ℝ u v := ⟨1 - θ, θ, hθ₁, hθ₀, sub_add_cancel 1 θ, rfl⟩
  have hp_snd : p.2 = φ := by
    dsimp only [p, θ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [hpos.ne']; ring
  exact ⟨p.1, hp_snd ▸ hp_mem⟩

private lemma exists_snd_mem_fiveSegPlanarSet {l : ℝ} (hl₁ : Real.pi < l)
    {t : ℝ} (ht : t ∈ Set.Icc (-l / 2) (l / 2)) :
    ∃ φ, (t, φ) ∈ fiveSegPlanarSet l := by
  rw [fiveSegPlanarSet_def]
  rcases le_total t (-(l + Real.pi) / 4) with h1 | h1
  · obtain ⟨φ, hφ⟩ := exists_snd_mem_segment (-segCircleVertexD l) (-segCircleVertexC l) t
      (by dsimp only [segCircleVertexD, segCircleVertexC, Prod.fst_neg]; linarith)
      (by dsimp only [segCircleVertexD, Prod.fst_neg]; linarith [ht.1])
      (by dsimp only [segCircleVertexC, Prod.fst_neg]; linarith)
    rw [segment_symm] at hφ
    exact ⟨φ, Or.inl (Or.inl (Or.inr hφ))⟩
  · rcases le_total t ((l + Real.pi) / 4) with h2 | h2
    · obtain ⟨φ, hφ⟩ := exists_snd_mem_segment (-segCircleVertexC l) (segCircleVertexC l) t
        (by dsimp only [segCircleVertexC, Prod.fst_neg]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexC, Prod.fst_neg]; linarith)
        (by dsimp only [segCircleVertexC]; linarith)
      exact ⟨φ, Or.inl (Or.inl (Or.inl (Or.inl hφ)))⟩
    · obtain ⟨φ, hφ⟩ := exists_snd_mem_segment (segCircleVertexC l) (segCircleVertexD l) t
        (by dsimp only [segCircleVertexC, segCircleVertexD]; linarith)
        (by dsimp only [segCircleVertexC]; linarith)
        (by dsimp only [segCircleVertexD]; linarith [ht.2])
      exact ⟨φ, Or.inl (Or.inl (Or.inl (Or.inr hφ)))⟩

private lemma exists_fst_mem_fiveSegPlanarSet {l : ℝ} (hl₁ : Real.pi ≤ l)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ t, (t, φ) ∈ fiveSegPlanarSet l := by
  rw [fiveSegPlanarSet_def]
  rcases le_total φ (-Real.pi / 2) with h1 | h1
  · obtain ⟨t, ht⟩ := exists_fst_mem_segment (-segCircleVertexA l) (-segCircleVertexB) φ
      (by dsimp only [segCircleVertexA, segCircleVertexB, Prod.snd_neg]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexA, Prod.snd_neg]; linarith [hφ.1])
      (by dsimp only [segCircleVertexB, Prod.snd_neg]; linarith)
    exact ⟨t, Or.inr ht⟩
  · rcases le_total φ (Real.pi / 2) with h2 | h2
    · obtain ⟨t, ht⟩ := exists_fst_mem_segment (-segCircleVertexC l) (segCircleVertexC l) φ
        (by dsimp only [segCircleVertexC, Prod.snd_neg]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexC, Prod.snd_neg]; linarith)
        (by dsimp only [segCircleVertexC]; linarith)
      exact ⟨t, Or.inl (Or.inl (Or.inl (Or.inl ht)))⟩
    · obtain ⟨t, ht⟩ := exists_fst_mem_segment segCircleVertexB (segCircleVertexA l) φ
        (by dsimp only [segCircleVertexB, segCircleVertexA]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexB]; linarith)
        (by dsimp only [segCircleVertexA]; linarith [hφ.2])
      rw [segment_symm] at ht
      exact ⟨t, Or.inl (Or.inr ht)⟩

/-- For $\pi < \lambda \le 2\pi$, `rectToSegCircleRel l (fiveSegPlanarSet l)` is a metric
correspondence between $[-\lambda/2, \lambda/2]$ and `AddCircle (2 * Real.pi)`. -/
theorem isCorrespondence_rectToSegCircleRel_fiveSegPlanarSet {l : ℝ}
    (hl₁ : Real.pi < l) (hl₂ : l ≤ 2 * Real.pi) :
    Metric.IsCorrespondence (rectToSegCircleRel l (fiveSegPlanarSet l)) :=
  isCorrespondence_rectToSegCircleRel (fiveSegPlanarSet_subset_rect hl₁.le hl₂)
    (fun _ ht ↦ exists_snd_mem_fiveSegPlanarSet hl₁ ht)
    (fun _ hφ ↦ exists_fst_mem_fiveSegPlanarSet hl₁.le hφ)

private lemma segment_linear_mem_Icc {c₁ c₂ α β : ℝ} {u v p : ℝ × ℝ}
    (hp : p ∈ segment ℝ u v)
    (hu₁ : α ≤ c₁ * u.1 + c₂ * u.2) (hu₂ : c₁ * u.1 + c₂ * u.2 ≤ β)
    (hv₁ : α ≤ c₁ * v.1 + c₂ * v.2) (hv₂ : c₁ * v.1 + c₂ * v.2 ≤ β) :
    c₁ * p.1 + c₂ * p.2 ∈ Set.Icc α β := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Set.mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma neg_mem_segment_neg {u v p : ℝ × ℝ} (hp : p ∈ segment ℝ (-u) (-v)) :
    -p ∈ segment ℝ u v := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  refine ⟨a, b, ha, hb, hab, ?_⟩
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
    Prod.snd_neg, smul_eq_mul] <;> ring

private lemma neg_mem_fiveSegPlanarSet {l : ℝ} {p : ℝ × ℝ} (hp : p ∈ fiveSegPlanarSet l) :
    -p ∈ fiveSegPlanarSet l := by
  rw [fiveSegPlanarSet_def] at hp ⊢
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · have h := neg_mem_segment_neg (u := segCircleVertexC l) (v := -segCircleVertexC l) (p := p)
      (by rwa [neg_neg])
    exact Or.inl (Or.inl (Or.inl (Or.inl (by rwa [segment_symm]))))
  · have h := neg_mem_segment_neg (u := -segCircleVertexC l) (v := -segCircleVertexD l) (p := p)
      (by rwa [neg_neg, neg_neg])
    exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (neg_mem_segment_neg hp))))
  · have h := neg_mem_segment_neg (u := -segCircleVertexA l) (v := -segCircleVertexB) (p := p)
      (by rwa [neg_neg, neg_neg])
    exact Or.inr h
  · exact Or.inl (Or.inr (neg_mem_segment_neg hp))

private lemma fiveSegPlanarSet_abs_add_le {l : ℝ} (hl₁ : Real.pi ≤ l) {p : ℝ × ℝ}
    (hp : p ∈ fiveSegPlanarSet l) :
    |p.1 + p.2| ≤ (l + Real.pi) / 2 := by
  have hlin : 1 * p.1 + 1 * p.2 ∈ Set.Icc (-(l + Real.pi) / 2) ((l + Real.pi) / 2) := by
    rw [fiveSegPlanarSet_def] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · exact segment_linear_mem_Icc hp
        (by dsimp only [segCircleVertexC, Prod.fst_neg, Prod.snd_neg]; linarith)
        (by dsimp only [segCircleVertexC, Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexC]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexC]; linarith)
    · exact segment_linear_mem_Icc hp
        (by dsimp only [segCircleVertexC]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexC]; linarith)
        (by dsimp only [segCircleVertexD]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexD]; linarith)
    · exact segment_linear_mem_Icc hp
        (by dsimp only [segCircleVertexC, Prod.fst_neg, Prod.snd_neg]; linarith)
        (by dsimp only [segCircleVertexC, Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexD, Prod.fst_neg, Prod.snd_neg]; linarith)
        (by dsimp only [segCircleVertexD, Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos])
    · exact segment_linear_mem_Icc hp
        (by dsimp only [segCircleVertexA]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexA]; linarith)
        (by dsimp only [segCircleVertexB]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexB]; linarith)
    · exact segment_linear_mem_Icc hp
        (by dsimp only [segCircleVertexA, Prod.fst_neg, Prod.snd_neg]; linarith)
        (by dsimp only [segCircleVertexA, Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexB, Prod.fst_neg, Prod.snd_neg]; linarith)
        (by dsimp only [segCircleVertexB, Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos])
  exact abs_le.mpr ⟨by linarith [hlin.1], by linarith [hlin.2]⟩

private lemma mem_distortionDomain_AB_CD {l : ℝ} (hl₁ : 5 * Real.pi / 3 ≤ l)
    (hl₂ : l ≤ 2 * Real.pi) {p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ (segCircleVertexA l) segCircleVertexB)
    (hp : p ∈ segment ℝ (segCircleVertexC l) (segCircleVertexD l)) :
    p ∈ distortionDomain (l - Real.pi) p₀ := by
  have hp₀_sum : 1 * p₀.1 + 1 * p₀.2 ∈ Set.Icc Real.pi ((l + Real.pi) / 2) :=
    segment_linear_mem_Icc hp₀
      (by dsimp only [segCircleVertexA]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexA]; linarith)
      (by dsimp only [segCircleVertexB]; linarith)
      (by dsimp only [segCircleVertexB]; linarith [Real.pi_pos])
  have hp_sum : 1 * p.1 + 1 * p.2 ∈ Set.Icc ((l + Real.pi) / 2) ((l + Real.pi) / 2) :=
    segment_linear_mem_Icc hp
      (by dsimp only [segCircleVertexC]; linarith) (by dsimp only [segCircleVertexC]; linarith)
      (by dsimp only [segCircleVertexD]; linarith) (by dsimp only [segCircleVertexD]; linarith)
  have hp₀_diff : 1 * p₀.1 + (-1) * p₀.2 ∈ Set.Icc ((l - 3 * Real.pi) / 2) 0 :=
    segment_linear_mem_Icc hp₀
      (by dsimp only [segCircleVertexA]; linarith)
      (by dsimp only [segCircleVertexA]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexB]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexB]; linarith)
  have hp_diff : 1 * p.1 + (-1) * p.2 ∈ Set.Icc 0 ((l - Real.pi) / 2) :=
    segment_linear_mem_Icc hp
      (by dsimp only [segCircleVertexC]; linarith)
      (by dsimp only [segCircleVertexC]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexD]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexD]; linarith)
  refine mem_distortionDomain_of_cross_neg ?_ ?_
  · exact abs_le.mpr ⟨by linarith [hp₀_sum.2, hp_sum.1, Real.pi_pos],
      by linarith [hp₀_sum.1, hp_sum.2, Real.pi_pos]⟩
  · exact abs_le.mpr ⟨by linarith [hp₀_diff.2, hp_diff.1, Real.pi_pos],
      by linarith [hp₀_diff.1, hp_diff.2, Real.pi_pos]⟩

private lemma mem_distortionDomain_AB_negAB {l : ℝ} (hl₁ : 5 * Real.pi / 3 ≤ l)
    (hl₂ : l ≤ 2 * Real.pi) {p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ (segCircleVertexA l) segCircleVertexB)
    (hp : p ∈ segment ℝ (-segCircleVertexA l) (-segCircleVertexB)) :
    p ∈ distortionDomain (l - Real.pi) p₀ := by
  dsimp only [segCircleVertexA, segCircleVertexB] at hp₀ hp
  refine mem_distortionDomain_of_mem_segment_rose_lower hp₀ hp
    (by dsimp only [Prod.fst_neg]; linarith [Real.pi_pos])
    (by dsimp only [Prod.snd_neg]; linarith [Real.pi_pos])
    (abs_le.mpr ⟨by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos],
      by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos]⟩)
    (by dsimp only [Prod.fst_neg]; linarith [Real.pi_pos])
    (by dsimp only [Prod.snd_neg]; linarith [Real.pi_pos])
    (abs_le.mpr ⟨by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos],
      by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos]⟩)
    (by dsimp only [Prod.fst_neg]; linarith [Real.pi_pos])
    (by dsimp only [Prod.snd_neg]; linarith [Real.pi_pos])
    (abs_le.mpr ⟨by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos],
      by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos]⟩)
    (by dsimp only [Prod.fst_neg]; linarith [Real.pi_pos])
    (by dsimp only [Prod.snd_neg]; linarith)
    (abs_le.mpr ⟨by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos],
      by dsimp only [Prod.fst_neg, Prod.snd_neg]; linarith [Real.pi_pos]⟩)

/-- For $\frac{5\pi}{3} \le \lambda \le 2\pi$ and every $p_0 \in P_\lambda$, the planar set
$P_\lambda$ is contained in `distortionDomain (l - Real.pi) p₀`. -/
theorem fiveSegPlanarSet_subset_distortionDomain {l : ℝ}
    (hl₁ : 5 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 2 * Real.pi) :
    ∀ p₀ ∈ fiveSegPlanarSet l, fiveSegPlanarSet l ⊆ distortionDomain (l - Real.pi) p₀ := by
  have hpi_le : Real.pi ≤ l := by linarith [Real.pi_pos]
  have hadd : ∀ q₀ ∈ fiveSegPlanarSet l, ∀ q ∈ fiveSegPlanarSet l,
      |(q.1 - q₀.1) + (q.2 - q₀.2)| ≤ 2 * Real.pi + (l - Real.pi) := fun q₀ hq₀ q hq ↦ by
    have hs₀ := abs_le.mp (fiveSegPlanarSet_abs_add_le hpi_le hq₀)
    have hs := abs_le.mp (fiveSegPlanarSet_abs_add_le hpi_le hq)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_CC : ∀ q ∈ segment ℝ (-segCircleVertexC l) (segCircleVertexC l), q.1 - q.2 = 0 := by
    intro q hq
    have h := segment_linear_mem_Icc (c₁ := 1) (c₂ := -1) (α := 0) (β := 0) hq
      (by dsimp only [segCircleVertexC, Prod.fst_neg, Prod.snd_neg]; linarith)
      (by dsimp only [segCircleVertexC, Prod.fst_neg, Prod.snd_neg]; linarith)
      (by dsimp only [segCircleVertexC]; linarith) (by dsimp only [segCircleVertexC]; linarith)
    linarith [h.1, h.2]
  have hdiff_CD : ∀ q ∈ segment ℝ (segCircleVertexC l) (segCircleVertexD l),
      q.1 - q.2 ∈ Set.Icc 0 ((l - Real.pi) / 2) := fun q hq ↦ by
    have h := segment_linear_mem_Icc (c₁ := 1) (c₂ := -1) (α := 0) (β := (l - Real.pi) / 2) hq
      (by dsimp only [segCircleVertexC]; linarith)
      (by dsimp only [segCircleVertexC]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexD]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexD]; linarith)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdiff_negCD : ∀ q ∈ segment ℝ (-segCircleVertexC l) (-segCircleVertexD l),
      q.1 - q.2 ∈ Set.Icc (-(l - Real.pi) / 2) 0 := fun q hq ↦ by
    have h := hdiff_CD (-q) (neg_mem_segment_neg hq)
    simp only [Prod.fst_neg, Prod.snd_neg, Set.mem_Icc] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hdiff_AB : ∀ q ∈ segment ℝ (segCircleVertexA l) segCircleVertexB,
      q.1 - q.2 ∈ Set.Icc (-(l - Real.pi)) 0 := fun q hq ↦ by
    have h := segment_linear_mem_Icc (c₁ := 1) (c₂ := -1) (α := -(l - Real.pi)) (β := 0) hq
      (by dsimp only [segCircleVertexA]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexA]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexB]; linarith [Real.pi_pos])
      (by dsimp only [segCircleVertexB]; linarith)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hAB_all : ∀ q₀ ∈ segment ℝ (segCircleVertexA l) segCircleVertexB,
      ∀ q ∈ fiveSegPlanarSet l, q ∈ distortionDomain (l - Real.pi) q₀ := by
    intro q₀ hq₀ q hq
    have hq₀_full : q₀ ∈ fiveSegPlanarSet l := by
      rw [fiveSegPlanarSet_def]; exact Or.inl (Or.inr hq₀)
    have hd₀ := hdiff_AB q₀ hq₀
    rw [fiveSegPlanarSet_def] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · refine mem_distortionDomain_of_cross_pos
        (abs_le.mpr ⟨by linarith [hd₀.2, hdiff_CC q hq], by linarith [hd₀.1, hdiff_CC q hq]⟩)
        (hadd q₀ hq₀_full q ?_)
      rw [fiveSegPlanarSet_def]; exact Or.inl (Or.inl (Or.inl (Or.inl hq)))
    · exact mem_distortionDomain_AB_CD hl₁ hl₂ hq₀ hq
    · exact mem_distortionDomain_of_cross_pos
        (abs_le.mpr ⟨by linarith [hd₀.2, (hdiff_negCD q hq).1, Real.pi_pos],
          by linarith [hd₀.1, (hdiff_negCD q hq).2]⟩)
        (hadd q₀ hq₀_full q (by rw [fiveSegPlanarSet_def]; exact Or.inl (Or.inl (Or.inr hq))))
    · exact mem_distortionDomain_of_cross_pos
        (abs_le.mpr ⟨by linarith [hd₀.2, (hdiff_AB q hq).1],
          by linarith [hd₀.1, (hdiff_AB q hq).2]⟩)
        (hadd q₀ hq₀_full q (by rw [fiveSegPlanarSet_def]; exact Or.inl (Or.inr hq)))
    · exact mem_distortionDomain_AB_negAB hl₁ hl₂ hq₀ hq
  have hnegAB_all : ∀ q₀ ∈ segment ℝ (-segCircleVertexA l) (-segCircleVertexB),
      ∀ q ∈ fiveSegPlanarSet l, q ∈ distortionDomain (l - Real.pi) q₀ := fun q₀ hq₀ q hq ↦ by
    rw [← neg_mem_distortionDomain_neg_iff]
    exact hAB_all (-q₀) (neg_mem_segment_neg hq₀) (-q) (neg_mem_fiveSegPlanarSet hq)
  intro p₀ hp₀ p hp
  have hp₀_copy := hp₀
  have hp_copy := hp
  rw [fiveSegPlanarSet_def] at hp₀_copy hp_copy
  rcases hp₀_copy with (hp₀_mid | hp₀_AB) | hp₀_negAB
  · rcases hp_copy with (hp_mid | hp_AB) | hp_negAB
    · have hmid : ∀ {q}, q ∈ segment ℝ (-segCircleVertexC l) (segCircleVertexC l) ∪
          segment ℝ (segCircleVertexC l) (segCircleVertexD l) ∪
          segment ℝ (-segCircleVertexC l) (-segCircleVertexD l) →
          q.1 - q.2 ∈ Set.Icc (-(l - Real.pi) / 2) ((l - Real.pi) / 2) := by
        rintro q ((hq | hq) | hq)
        · exact ⟨by linarith [hdiff_CC q hq, Real.pi_pos],
            by linarith [hdiff_CC q hq, Real.pi_pos]⟩
        · exact ⟨by linarith [(hdiff_CD q hq).1, Real.pi_pos], (hdiff_CD q hq).2⟩
        · exact ⟨(hdiff_negCD q hq).1, by linarith [(hdiff_negCD q hq).2, Real.pi_pos]⟩
      have hd₀ := hmid hp₀_mid
      have hd := hmid hp_mid
      exact mem_distortionDomain_of_cross_pos
        (abs_le.mpr ⟨by linarith [hd₀.2, hd.1], by linarith [hd₀.1, hd.2]⟩)
        (hadd p₀ hp₀ p hp)
    · rw [mem_distortionDomain_comm]
      exact hAB_all p hp_AB p₀ hp₀
    · rw [mem_distortionDomain_comm]
      exact hnegAB_all p hp_negAB p₀ hp₀
  · exact hAB_all p₀ hp₀_AB p hp
  · exact hnegAB_all p₀ hp₀_negAB p hp

/-- For $\frac{5\pi}{3} \le \lambda \le 2\pi$, the correspondence induced by `fiveSegPlanarSet l`
has real distortion at most $\lambda - \pi$. -/
theorem distortion_rectToSegCircleRel_fiveSegPlanarSet_le {l : ℝ}
    (hl₁ : 5 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 2 * Real.pi) :
    Metric.distortion (rectToSegCircleRel l (fiveSegPlanarSet l)) ≤ l - Real.pi :=
  (distortion_rectToSegCircleRel_le_iff_of_nonneg
    (fiveSegPlanarSet_subset_rect (by linarith [Real.pi_pos]) hl₂)
    (by linarith [Real.pi_pos])).mpr
    (fiveSegPlanarSet_subset_distortionDomain hl₁ hl₂)

/-- Diameter-difference Gromov–Hausdorff lower bound
$\frac{\lambda - \pi}{2} \le \mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi))$ for
$\lambda \ge \pi$. -/
theorem half_sub_pi_le_ghDist_Icc_addCircle {l : ℝ} [Fact (0 ≤ l)] (hl : Real.pi ≤ l) :
    (l - Real.pi) / 2 ≤ ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) := by
  have h := half_abs_diam_sub_le_ghDist (X := Set.Icc (0 : ℝ) l) (Y := AddCircle (2 * Real.pi))
  rw [diam_Icc_zero (by linarith [Real.pi_pos]), diam_addCircle_two_pi,
    abs_of_nonneg (sub_nonneg.mpr hl)] at h
  exact h

/-- Diameter-difference Gromov–Hausdorff lower bound
$\frac{\lambda - \pi}{2} \le \mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1)$ for $\lambda \ge \pi$. -/
theorem half_sub_pi_le_ghDist_Icc_sphere1 {l : ℝ} [Fact (0 ≤ l)] (hl : Real.pi ≤ l) :
    (l - Real.pi) / 2 ≤
      ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact half_sub_pi_le_ghDist_Icc_addCircle hl

/-- For $\frac{5\pi}{3} \le \lambda \le 2\pi$, $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) =
\frac{\lambda - \pi}{2}$. -/
theorem ghDist_Icc_sphere1_eq_of_le_two_pi {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 5 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 2 * Real.pi) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      (l - Real.pi) / 2 :=
  le_antisymm
    (ghDist_Icc_sphere1_le_of_distortionDomain
      (fiveSegPlanarSet_subset_rect (by linarith [Real.pi_pos]) hl₂)
      (isCorrespondence_rectToSegCircleRel_fiveSegPlanarSet (by linarith [Real.pi_pos]) hl₂)
      (fiveSegPlanarSet_subset_distortionDomain hl₁ hl₂))
    (half_sub_pi_le_ghDist_Icc_sphere1 (by linarith [Real.pi_pos]))

/-- For $\frac{5\pi}{3} \le \lambda \le 2\pi$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) = \frac{\lambda - \pi}{2}$. -/
theorem ghDist_Icc_addCircle_eq_of_le_two_pi {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 5 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 2 * Real.pi) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) = (l - Real.pi) / 2 := by
  rw [← ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_sphere1_eq_of_le_two_pi hl₁ hl₂

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and `AddCircle (2 * Real.pi)`
when $\frac{5\pi}{3} \le \lambda \le 2\pi$. -/
theorem toReal_correspondenceEGHDist_Icc_addCircle_eq_of_le_two_pi
    {l : ℝ} (hl₁ : 5 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 2 * Real.pi) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal =
      (l - Real.pi) / 2 := by
  have : Fact (0 ≤ l) := ⟨by linarith [Real.pi_pos]⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_addCircle_eq_of_le_two_pi hl₁ hl₂

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and $S^1$ when
$\frac{5\pi}{3} \le \lambda \le 2\pi$. -/
theorem toReal_correspondenceEGHDist_Icc_sphere1_eq_of_le_two_pi
    {l : ℝ} (hl₁ : 5 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 2 * Real.pi) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal =
      (l - Real.pi) / 2 := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact toReal_correspondenceEGHDist_Icc_addCircle_eq_of_le_two_pi hl₁ hl₂

end FiveSegmentPlanar

/-! ### Truncated Subgraph Upper Bound ($\pi \le \lambda \le \frac{5\pi}{3}$) -/

section TruncatedSubgraph

/-- Truncated five-segment planar correspondence
$R'_\lambda = P_{5\pi/3} \cap ([-\lambda/2, \lambda/2] \times [-\pi, \pi])$. -/
noncomputable def truncatedFiveSegPlanarSet (l : ℝ) : Set (ℝ × ℝ) :=
  fiveSegPlanarSet (5 * Real.pi / 3) ∩
    (Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi)

/-- Equational unfolding of `truncatedFiveSegPlanarSet`. -/
theorem truncatedFiveSegPlanarSet_def (l : ℝ) :
    truncatedFiveSegPlanarSet l =
      fiveSegPlanarSet (5 * Real.pi / 3) ∩
        (Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) := by rfl

/-- Membership characterization for `truncatedFiveSegPlanarSet`. -/
@[simp, grind =]
theorem mem_truncatedFiveSegPlanarSet_iff {l : ℝ} {p : ℝ × ℝ} :
    p ∈ truncatedFiveSegPlanarSet l ↔
      p ∈ fiveSegPlanarSet (5 * Real.pi / 3) ∧
        p ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi := Iff.rfl

/-- For $\pi \le \lambda \le \frac{5\pi}{3}$, `rectToSegCircleRel l (truncatedFiveSegPlanarSet l)`
is a metric correspondence between $[-\lambda/2, \lambda/2]$ and `AddCircle (2 * Real.pi)`. -/
theorem isCorrespondence_rectToSegCircleRel_truncatedFiveSegPlanarSet
    {l : ℝ} (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    Metric.IsCorrespondence (rectToSegCircleRel l (truncatedFiveSegPlanarSet l)) := by
  have hsub5 : fiveSegPlanarSet (5 * Real.pi / 3) ⊆
      Set.Icc (-(5 * Real.pi / 3) / 2) ((5 * Real.pi / 3) / 2) ×ˢ Set.Icc (-Real.pi) Real.pi :=
    fiveSegPlanarSet_subset_rect (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine isCorrespondence_rectToSegCircleRel Set.inter_subset_right (fun t ht ↦ ?_) (fun φ hφ ↦ ?_)
  · have ht5 : t ∈ Set.Icc (-(5 * Real.pi / 3) / 2) ((5 * Real.pi / 3) / 2) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨φ, hφ5⟩ := exists_snd_mem_fiveSegPlanarSet (by linarith [Real.pi_pos]) ht5
    exact ⟨φ, hφ5, ht, (hsub5 hφ5).2⟩
  · rcases le_total φ (-Real.pi / 2) with h1 | h1
    · obtain ⟨t, ht⟩ := exists_fst_mem_segment
        (-segCircleVertexA (5 * Real.pi / 3)) (-segCircleVertexB) φ
        (by dsimp only [segCircleVertexA, segCircleVertexB, Prod.snd_neg]; linarith [Real.pi_pos])
        (by dsimp only [segCircleVertexA, Prod.snd_neg]; linarith [hφ.1])
        (by dsimp only [segCircleVertexB, Prod.snd_neg]; linarith)
      have ht_bounds : 1 * t + 0 * φ ∈ Set.Icc (-Real.pi / 2) (-Real.pi / 3) :=
        segment_linear_mem_Icc (p := (t, φ)) ht
          (by dsimp only [segCircleVertexA, Prod.fst_neg]; linarith [Real.pi_pos])
          (by dsimp only [segCircleVertexA, Prod.fst_neg]; linarith [Real.pi_pos])
          (by dsimp only [segCircleVertexB, Prod.fst_neg]; linarith [Real.pi_pos])
          (by dsimp only [segCircleVertexB, Prod.fst_neg]; linarith [Real.pi_pos])
      refine ⟨t, ?_, ⟨by linarith [ht_bounds.1], by linarith [ht_bounds.2, Real.pi_pos]⟩, hφ⟩
      rw [fiveSegPlanarSet_def]; exact Or.inr ht
    · rcases le_total φ (Real.pi / 2) with h2 | h2
      · let θ : ℝ := (φ + 2 * Real.pi / 3) / (4 * Real.pi / 3)
        have hθ₀ : 0 ≤ θ := div_nonneg (by linarith [Real.pi_pos]) (by positivity)
        have hθ₁ : 0 ≤ 1 - θ :=
          sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Real.pi_pos]))
        have hdiag : (φ, φ) ∈ segment ℝ (-segCircleVertexC (5 * Real.pi / 3))
            (segCircleVertexC (5 * Real.pi / 3)) := by
          refine ⟨1 - θ, θ, hθ₁, hθ₀, sub_add_cancel 1 θ, ?_⟩
          ext <;> dsimp only [θ, segCircleVertexC, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;>
            field_simp [Real.pi_pos.ne'] <;> ring
        refine ⟨φ, ?_, ⟨by linarith, by linarith⟩, hφ⟩
        rw [fiveSegPlanarSet_def]; exact Or.inl (Or.inl (Or.inl (Or.inl hdiag)))
      · obtain ⟨t, ht⟩ := exists_fst_mem_segment
          segCircleVertexB (segCircleVertexA (5 * Real.pi / 3)) φ
          (by dsimp only [segCircleVertexB, segCircleVertexA]; linarith [Real.pi_pos])
          (by dsimp only [segCircleVertexB]; linarith)
          (by dsimp only [segCircleVertexA]; linarith [hφ.2])
        rw [segment_symm] at ht
        have ht_bounds : 1 * t + 0 * φ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2) :=
          segment_linear_mem_Icc (p := (t, φ)) ht
            (by dsimp only [segCircleVertexA]; linarith [Real.pi_pos])
            (by dsimp only [segCircleVertexA]; linarith [Real.pi_pos])
            (by dsimp only [segCircleVertexB]; linarith [Real.pi_pos])
            (by dsimp only [segCircleVertexB]; linarith [Real.pi_pos])
        refine ⟨t, ?_, ⟨by linarith [ht_bounds.1, Real.pi_pos], by linarith [ht_bounds.2]⟩, hφ⟩
        rw [fiveSegPlanarSet_def]; exact Or.inl (Or.inr ht)

private lemma truncatedFiveSegPlanarSet_subset_distortionDomain (l : ℝ) :
    ∀ p₀ ∈ truncatedFiveSegPlanarSet l,
      truncatedFiveSegPlanarSet l ⊆ distortionDomain (2 * Real.pi / 3) p₀ := by
  have h5 := fiveSegPlanarSet_subset_distortionDomain (l := 5 * Real.pi / 3) le_rfl
    (by linarith [Real.pi_pos])
  rw [show 5 * Real.pi / 3 - Real.pi = 2 * Real.pi / 3 by ring] at h5
  exact distortionDomain_subgraph_mono Set.inter_subset_left h5

/-- The correspondence induced by `truncatedFiveSegPlanarSet l` has real distortion at most
$\frac{2\pi}{3}$. -/
theorem distortion_rectToSegCircleRel_truncatedFiveSegPlanarSet_le {l : ℝ} :
    Metric.distortion (rectToSegCircleRel l (truncatedFiveSegPlanarSet l)) ≤
      2 * Real.pi / 3 :=
  (distortion_rectToSegCircleRel_le_iff_of_nonneg Set.inter_subset_right (by positivity)).mpr
    (truncatedFiveSegPlanarSet_subset_distortionDomain l)

/-- For $\pi \le \lambda \le \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \le \frac{\pi}{3}$. -/
theorem ghDist_Icc_sphere1_le_pi_div_three_of_pi_le {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≤
      Real.pi / 3 := by
  linarith [ghDist_Icc_sphere1_le_of_distortionDomain Set.inter_subset_right
    (isCorrespondence_rectToSegCircleRel_truncatedFiveSegPlanarSet hl₁ hl₂)
    (truncatedFiveSegPlanarSet_subset_distortionDomain l)]

/-- For $\pi \le \lambda \le \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) \le \frac{\pi}{3}$. -/
theorem ghDist_Icc_addCircle_le_pi_div_three_of_pi_le {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) ≤ Real.pi / 3 := by
  rw [← ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_sphere1_le_pi_div_three_of_pi_le hl₁ hl₂

/-- Real correspondence Gromov–Hausdorff upper bound $\le \frac{\pi}{3}$ for $[0, \lambda]$ and
`AddCircle (2 * Real.pi)` when $\pi \le \lambda \le \frac{5\pi}{3}$. -/
theorem toReal_correspondenceEGHDist_Icc_addCircle_le_pi_div_three_of_pi_le
    {l : ℝ} (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal ≤
      Real.pi / 3 := by
  have : Fact (0 ≤ l) := ⟨by linarith [Real.pi_pos]⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_addCircle_le_pi_div_three_of_pi_le hl₁ hl₂

/-- Real correspondence Gromov–Hausdorff upper bound $\le \frac{\pi}{3}$ for $[0, \lambda]$ and
$S^1$ when $\pi \le \lambda \le \frac{5\pi}{3}$. -/
theorem toReal_correspondenceEGHDist_Icc_sphere1_le_pi_div_three_of_pi_le
    {l : ℝ} (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal ≤
      Real.pi / 3 := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact toReal_correspondenceEGHDist_Icc_addCircle_le_pi_div_three_of_pi_le hl₁ hl₂

/-- Combined middle-plateau Gromov–Hausdorff upper bound: for all
$\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) \le \frac{\pi}{3}$. -/
theorem ghDist_Icc_addCircle_le_pi_div_three {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) ≤ Real.pi / 3 := by
  rcases le_total l Real.pi with hle | hge
  · exact ghDist_Icc_addCircle_le_pi_div_three_of_le_seven_pi_div_six hl₁
      (by linarith [Real.pi_pos])
  · exact ghDist_Icc_addCircle_le_pi_div_three_of_pi_le hge hl₂

/-- Combined middle-plateau Gromov–Hausdorff upper bound: for all
$\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \le \frac{\pi}{3}$. -/
theorem ghDist_Icc_sphere1_le_pi_div_three {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≤
      Real.pi / 3 := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_addCircle_le_pi_div_three hl₁ hl₂

/-- Combined middle-plateau real correspondence Gromov–Hausdorff upper bound $\le \frac{\pi}{3}$ for
$[0, \lambda]$ and `AddCircle (2 * Real.pi)` when $\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$.
-/
theorem toReal_correspondenceEGHDist_Icc_addCircle_le_pi_div_three
    {l : ℝ} (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal ≤
      Real.pi / 3 := by
  have : Fact (0 ≤ l) := ⟨by linarith [Real.pi_pos]⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_addCircle_le_pi_div_three hl₁ hl₂

/-- Combined middle-plateau real correspondence Gromov–Hausdorff upper bound $\le \frac{\pi}{3}$ for
$[0, \lambda]$ and $S^1$ when $\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$. -/
theorem toReal_correspondenceEGHDist_Icc_sphere1_le_pi_div_three
    {l : ℝ} (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal ≤
      Real.pi / 3 := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact toReal_correspondenceEGHDist_Icc_addCircle_le_pi_div_three hl₁ hl₂

end TruncatedSubgraph

/-! ### Semicircle Gluing ($\lambda \ge 2\pi$ and $\lambda \ge \frac{5\pi}{3}$) -/

section SemicircleGluing

private lemma abs_sub_clamp_half_pi_le {x r : ℝ} (hr : 0 ≤ r)
    (hx₁ : -(Real.pi / 2 + r) ≤ x) (hx₂ : x ≤ Real.pi / 2 + r) :
    |x - max (-Real.pi / 2) (min (Real.pi / 2) x)| ≤ r := by
  rcases le_total (Real.pi / 2) x with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith [Real.pi_pos]), abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h1]
    rcases le_total (-Real.pi / 2) x with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero]
      exact hr
    · rw [max_eq_left h2, abs_le]
      exact ⟨by linarith, by linarith⟩

private lemma ghDist_symmIcc_addCircle_le_of_two_pi_le {l : ℝ} [Fact (0 ≤ l)]
    (hl : 2 * Real.pi ≤ l) :
    ghDist (Set.Icc (-l / 2) (l / 2)) (AddCircle (2 * Real.pi)) ≤ (l - Real.pi) / 2 := by
  let _ : Nonempty (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    ⟨⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  let Φ : Set.Icc (-Real.pi / 2) (Real.pi / 2) → Set.Icc (-l / 2) (l / 2) :=
    fun j ↦ ⟨j.1, by linarith [j.2.1, Real.pi_pos], by linarith [j.2.2, Real.pi_pos]⟩
  let Ψ : Set.Icc (-Real.pi / 2) (Real.pi / 2) → AddCircle (2 * Real.pi) :=
    fun j ↦ (j.1 : AddCircle (2 * Real.pi))
  have hΦ : Isometry Φ := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hΨ : Isometry Ψ := Isometry.of_dist_eq fun j₁ j₂ ↦ by
    have habs : |j₁.1 - j₂.1| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [j₁.2.1, j₂.2.2], by linarith [j₁.2.2, j₂.2.1]⟩
    dsimp only [Ψ]
    rw [dist_addCircle_coe_eq_min_of_abs_sub_le_two_pi (by linarith [Real.pi_pos]),
      min_eq_left (by linarith), Subtype.dist_eq, Real.dist_eq]
  have hL : Isometry (Metric.toGlueL hΦ hΨ) := Metric.toGlueL_isometry hΦ hΨ
  have hR : Isometry (Metric.toGlueR hΦ hΨ) := Metric.toGlueR_isometry hΦ hΨ
  have hcomm : ∀ j : Set.Icc (-Real.pi / 2) (Real.pi / 2),
      Metric.toGlueL hΦ hΨ (Φ j) = Metric.toGlueR hΦ hΨ (Ψ j) :=
    fun j ↦ congrFun (Metric.toGlue_commute hΦ hΨ) j
  refine (ghDist_le_hausdorffDist hL hR).trans
    (Metric.hausdorffDist_le_of_mem_dist (by linarith [Real.pi_pos]) ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    let c : ℝ := max (-Real.pi / 2) (min (Real.pi / 2) t.1)
    have hc : c ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
      ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
    refine ⟨Metric.toGlueR hΦ hΨ (Ψ ⟨c, hc⟩), Set.mem_range_self _, ?_⟩
    rw [← hcomm ⟨c, hc⟩, hL.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact abs_sub_clamp_half_pi_le (by linarith [Real.pi_pos])
      (by linarith [t.2.1]) (by linarith [t.2.2])
  · rintro _ ⟨u, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_coe_mem_Icc_neg_pi_pi u
    let c : ℝ := max (-Real.pi / 2) (min (Real.pi / 2) φ)
    have hc : c ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
      ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
    refine ⟨Metric.toGlueL hΦ hΨ (Φ ⟨c, hc⟩), Set.mem_range_self _, ?_⟩
    rw [hcomm ⟨c, hc⟩, hR.dist_eq]
    dsimp only [Ψ]
    have habs : |φ - c| ≤ Real.pi / 2 :=
      abs_sub_clamp_half_pi_le (by positivity) (by linarith [hφ.1]) (by linarith [hφ.2])
    rw [dist_addCircle_coe_eq_min_of_abs_sub_le_two_pi (by linarith [Real.pi_pos]),
      min_eq_left (by linarith [Real.pi_pos])]
    linarith

/-- For $\lambda \ge 2\pi$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) = \frac{\lambda - \pi}{2}$. -/
theorem ghDist_Icc_addCircle_eq_of_two_pi_le {l : ℝ} [Fact (0 ≤ l)] (hl : 2 * Real.pi ≤ l) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) = (l - Real.pi) / 2 := by
  refine le_antisymm ?_ (half_sub_pi_le_ghDist_Icc_addCircle (by linarith [Real.pi_pos]))
  rw [← ghDist_symmIcc_left]
  exact ghDist_symmIcc_addCircle_le_of_two_pi_le hl

/-- For $\lambda \ge 2\pi$, $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) =
\frac{\lambda - \pi}{2}$. -/
theorem ghDist_Icc_sphere1_eq_of_two_pi_le {l : ℝ} [Fact (0 ≤ l)] (hl : 2 * Real.pi ≤ l) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      (l - Real.pi) / 2 := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_addCircle_eq_of_two_pi_le hl

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and `AddCircle (2 * Real.pi)`
when $\lambda \ge 2\pi$. -/
theorem toReal_correspondenceEGHDist_Icc_addCircle_eq_of_two_pi_le {l : ℝ} (hl : 2 * Real.pi ≤ l) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal =
      (l - Real.pi) / 2 := by
  have : Fact (0 ≤ l) := ⟨by linarith [Real.pi_pos]⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_addCircle_eq_of_two_pi_le hl

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and $S^1$ when
$\lambda \ge 2\pi$. -/
theorem toReal_correspondenceEGHDist_Icc_sphere1_eq_of_two_pi_le {l : ℝ} (hl : 2 * Real.pi ≤ l) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal =
      (l - Real.pi) / 2 := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact toReal_correspondenceEGHDist_Icc_addCircle_eq_of_two_pi_le hl

/-- For all $\lambda \ge \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) = \frac{\lambda - \pi}{2}$. -/
theorem ghDist_Icc_addCircle_eq_of_five_pi_div_three_le {l : ℝ} [Fact (0 ≤ l)]
    (hl : 5 * Real.pi / 3 ≤ l) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) = (l - Real.pi) / 2 := by
  rcases le_total l (2 * Real.pi) with hle | hge
  · exact ghDist_Icc_addCircle_eq_of_le_two_pi hl hle
  · exact ghDist_Icc_addCircle_eq_of_two_pi_le hge

/-- For all $\lambda \ge \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) = \frac{\lambda - \pi}{2}$. -/
theorem ghDist_Icc_sphere1_eq_of_five_pi_div_three_le {l : ℝ} [Fact (0 ≤ l)]
    (hl : 5 * Real.pi / 3 ≤ l) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      (l - Real.pi) / 2 := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_addCircle_eq_of_five_pi_div_three_le hl

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and `AddCircle (2 * Real.pi)`
for all $\lambda \ge \frac{5\pi}{3}$. -/
theorem toReal_correspondenceEGHDist_Icc_addCircle_eq_of_five_pi_div_three_le
    {l : ℝ} (hl : 5 * Real.pi / 3 ≤ l) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal =
      (l - Real.pi) / 2 := by
  have : Fact (0 ≤ l) := ⟨by linarith [Real.pi_pos]⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_addCircle_eq_of_five_pi_div_three_le hl

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and $S^1$ for all
$\lambda \ge \frac{5\pi}{3}$. -/
theorem toReal_correspondenceEGHDist_Icc_sphere1_eq_of_five_pi_div_three_le
    {l : ℝ} (hl : 5 * Real.pi / 3 ≤ l) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal =
      (l - Real.pi) / 2 := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact toReal_correspondenceEGHDist_Icc_addCircle_eq_of_five_pi_div_three_le hl

end SemicircleGluing

end Papers.arxiv_2101_05762

end
