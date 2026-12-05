module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03642.KullbackLeibler

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Infimal-Convolution Poisson-Gaussian Data Fidelity: Exactness and Lower Semicontinuity

This module establishes the variational regularity of the mixed Poisson-Gaussian
infimal-convolution data fidelity `infConvFidelity` under standard Lean axioms:

* Exactness of the infimal convolution via the Hilbert-space proximal map `infConvMinimizer`
  (`existsUnique_infConvMinimizer`), together with properness, convexity, and lower
  semicontinuity of `f ↦ infConvFidelity Ω g f` on `L²(Ω)`
  (`isProper_convex_lowerSemicontinuous_infConvFidelity_right`).
* Joint convexity of `(g, f) ↦ infConvFidelity Ω g f` on `L¹(Ω) × L²(Ω)`
  (`infConvFidelity_smul_add_smul_le`, `convex_epigraph_infConvFidelity`,
  `convex_epigraph_infConvFidelity_right`, `convex_epigraph_infConvFidelity_left`).
* Joint lower semicontinuity of `(g, f) ↦ infConvFidelity Ω g f` on `L¹(Ω) × L²(Ω)` via Mazur's
  minimal-norm convex-combination theorem (`lowerSemicontinuous_infConvFidelity`) and
  first-argument lower semicontinuity on `L¹(Ω)` (`lowerSemicontinuous_infConvFidelity_left` and
  `lowerSemicontinuous_infConvFidelity_left_of_mem_l2ProbSimplex`).

## Main declarations

* `Papers.arxiv_2108_03642.infConvMinimizer`: unique minimizer `v*(g, f)` of the mixed
  Poisson-Gaussian infimal convolution, with `infConvFidelity_ne_top`,
  `infConvMinimizer_mem_l2ProbSimplex`, `infConvMinimizer_mem_lpNonnegCone`,
  `infConvFidelity_eq_at_infConvMinimizer`, and `eq_infConvMinimizer_iff`.
* `Papers.arxiv_2108_03642.existsUnique_infConvMinimizer`,
  `Papers.arxiv_2108_03642.isProper_infConvFidelity_right`,
  `Papers.arxiv_2108_03642.lowerSemicontinuous_infConvFidelity_right`,
  `Papers.arxiv_2108_03642.isProper_convex_lowerSemicontinuous_infConvFidelity_right`:
  exactness and variational regularity of `infConvFidelity` in its measurement argument.
* `Papers.arxiv_2108_03642.infConvFidelity_smul_add_smul_le`,
  `Papers.arxiv_2108_03642.convex_epigraph_infConvFidelity`,
  `Papers.arxiv_2108_03642.convex_epigraph_infConvFidelity_right`,
  `Papers.arxiv_2108_03642.convex_epigraph_infConvFidelity_left`: joint and marginal convexity
  of `infConvFidelity`.
* `Papers.arxiv_2108_03642.lowerSemicontinuous_infConvFidelity`,
  `Papers.arxiv_2108_03642.lowerSemicontinuous_infConvFidelity_left`,
  `Papers.arxiv_2108_03642.lowerSemicontinuous_infConvFidelity_left_of_mem_l2ProbSimplex`:
  joint and first-argument lower semicontinuity of `infConvFidelity`.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.1 (``): ``, Proposition 1
  (``), and Proposition 2 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Exactness of the Infimal Convolution and Variational Regularity in `f` -/

/-- Unique minimizer `v*(g, f)` of the mixed Poisson-Gaussian infimal convolution, defined as the
Hilbert proximal map of `v ↦ klDivergence Ω v g` at parameter `1`. -/
noncomputable def infConvMinimizer (Ω : Opens Space3) (g : LpSpace Ω 1)
    (f : LpSpace Ω 2) : LpSpace Ω 2 :=
  TauCeti.proximalMap (fun v ↦ klDivergence Ω v g) 1 f

theorem infConvMinimizer_def (Ω : Opens Space3) (g : LpSpace Ω 1) :
    infConvMinimizer Ω g = TauCeti.proximalMap (fun v ↦ klDivergence Ω v g) 1 := by rfl

@[simp] theorem infConvMinimizer_apply (Ω : Opens Space3) (g : LpSpace Ω 1) (f : LpSpace Ω 2) :
    infConvMinimizer Ω g f = TauCeti.proximalMap (fun v ↦ klDivergence Ω v g) 1 f := by rfl

/-- When `volume (Ω : Set Space3) < ∞` and `g ∈ l1ProbSimplex Ω`, `infConvFidelity Ω g f` is
finite (never `⊤`) for every `f : LpSpace Ω 2`. -/
theorem infConvFidelity_ne_top {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω) (f : LpSpace Ω 2) :
    infConvFidelity Ω g f ≠ ⊤ := by
  rw [infConvFidelity_eq_moreauYosida]
  exact TauCeti.moreauYosida_ne_top_of_isProper (isProper_klDivergence_left hfin hg) zero_lt_one f

/-- The infimal-convolution minimizer `infConvMinimizer Ω g f` belongs to `l2ProbSimplex Ω`
whenever `volume (Ω : Set Space3) < ∞` and `g ∈ l1ProbSimplex Ω`. -/
theorem infConvMinimizer_mem_l2ProbSimplex {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω)
    (f : LpSpace Ω 2) :
    infConvMinimizer Ω g f ∈ l2ProbSimplex Ω := by
  have hne := TauCeti.apply_proximalMap_ne_top (isProper_klDivergence_left hfin hg)
    (convex_epigraph_klDivergence_left Ω g) (lowerSemicontinuous_klDivergence_left hfin g)
    zero_lt_one f
  by_contra hnot
  exact hne (klDivergence_eq_top_of_not_mem fun h ↦ hnot h.1)

/-- The infimal-convolution minimizer `infConvMinimizer Ω g f` belongs to the nonnegative cone
`lpNonnegCone Ω 2` whenever `volume (Ω : Set Space3) < ∞` and `g ∈ l1ProbSimplex Ω`. -/
theorem infConvMinimizer_mem_lpNonnegCone {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω)
    (f : LpSpace Ω 2) :
    infConvMinimizer Ω g f ∈ lpNonnegCone Ω 2 :=
  (mem_l2ProbSimplex_iff.mp (infConvMinimizer_mem_l2ProbSimplex hfin hg f)).1

/-- Attainment of `infConvFidelity Ω g f` at `infConvMinimizer Ω g f`. -/
theorem infConvFidelity_eq_at_infConvMinimizer {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω)
    (f : LpSpace Ω 2) :
    infConvFidelity Ω g f =
      ((‖f - infConvMinimizer Ω g f‖ ^ 2 / 2 : ℝ) : EReal) +
        klDivergence Ω (infConvMinimizer Ω g f) g := by
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent (isProper_klDivergence_left hfin hg)
    (convex_epigraph_klDivergence_left Ω g) (lowerSemicontinuous_klDivergence_left hfin g)
    zero_lt_one f
  rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida] at hmem
  rw [infConvFidelity_eq_moreauYosida, ← hmem.2, infConvMinimizer_apply,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, add_comm]
  simp

/-- Characterization of `infConvMinimizer Ω g f` as the unique element of `lpNonnegCone Ω 2`
attaining the infimal convolution value. -/
theorem eq_infConvMinimizer_iff {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω) {f v : LpSpace Ω 2} :
    v = infConvMinimizer Ω g f ↔
      v ∈ lpNonnegCone Ω 2 ∧
        infConvFidelity Ω g f = ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g := by
  refine ⟨fun hv ↦ ?_, fun ⟨_, heq⟩ ↦ ?_⟩
  · subst hv
    exact ⟨infConvMinimizer_mem_lpNonnegCone hfin hg f,
      infConvFidelity_eq_at_infConvMinimizer hfin hg f⟩
  · rw [infConvMinimizer_apply,
      TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_klDivergence_left hfin hg)
        (convex_epigraph_klDivergence_left Ω g) (lowerSemicontinuous_klDivergence_left hfin g)
        zero_lt_one,
      TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida]
    refine ⟨edist_ne_top f v, ?_⟩
    rw [← infConvFidelity_eq_moreauYosida, heq,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, add_comm]
    simp

/-- Exactness of the infimal convolution: for any finite-volume open domain `Ω`,
`g ∈ l1ProbSimplex Ω`, and `f : LpSpace Ω 2`, there exists a unique `v ∈ lpNonnegCone Ω 2`
attaining `infConvFidelity Ω g f`. -/
theorem existsUnique_infConvMinimizer {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω) (f : LpSpace Ω 2) :
    ∃! v : LpSpace Ω 2, v ∈ lpNonnegCone Ω 2 ∧
      infConvFidelity Ω g f = ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g :=
  ⟨infConvMinimizer Ω g f, (eq_infConvMinimizer_iff hfin hg).mp rfl,
    fun _ hv ↦ (eq_infConvMinimizer_iff hfin hg).mpr hv⟩

/-- Joint convexity inequality for `infConvFidelity` under positive convex weights `a + b = 1`. -/
theorem infConvFidelity_smul_add_smul_le {Ω : Opens Space3} {g₁ g₂ : LpSpace Ω 1}
    {f₁ f₂ : LpSpace Ω 2} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    infConvFidelity Ω (a • g₁ + b • g₂) (a • f₁ + b • f₂) ≤
      (a : EReal) * infConvFidelity Ω g₁ f₁ + (b : EReal) * infConvFidelity Ω g₂ f₂ := by
  have hex_lt : ∀ {g : LpSpace Ω 1} {f : LpSpace Ω 2} {B : EReal},
      infConvFidelity Ω g f < B →
      ∃ v ∈ lpNonnegCone Ω 2,
        ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g < B := by
    intro g f B hlt
    rw [infConvFidelity_apply] at hlt
    by_contra hno
    push Not at hno
    exact not_le_of_gt hlt (le_iInf₂ hno)
  by_cases h1 : infConvFidelity Ω g₁ f₁ = ⊤
  · rw [h1, EReal.coe_mul_top_of_pos ha,
      EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (mul_nonneg (EReal.coe_nonneg.mpr hb.le) (infConvFidelity_nonneg Ω g₂ f₂))))]
    exact le_top
  by_cases h2 : infConvFidelity Ω g₂ f₂ = ⊤
  · rw [h2, EReal.coe_mul_top_of_pos hb,
      EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (mul_nonneg (EReal.coe_nonneg.mpr ha.le) (infConvFidelity_nonneg Ω g₁ f₁))))]
    exact le_top
  lift infConvFidelity Ω g₁ f₁ to ℝ using ⟨h1, infConvFidelity_ne_bot Ω g₁ f₁⟩ with r₁ hr₁
  lift infConvFidelity Ω g₂ f₂ to ℝ using ⟨h2, infConvFidelity_ne_bot Ω g₂ f₂⟩ with r₂ hr₂
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  by_contra hlt_neg
  push Not at hlt_neg
  by_cases htop : infConvFidelity Ω (a • g₁ + b • g₂) (a • f₁ + b • f₂) = ⊤
  · obtain ⟨v₁, hv₁, hobj₁⟩ := hex_lt (B := ((r₁ + 1 : ℝ) : EReal)) (by
      rw [← hr₁]; exact EReal.coe_lt_coe_iff.mpr (lt_add_one r₁))
    obtain ⟨v₂, hv₂, hobj₂⟩ := hex_lt (B := ((r₂ + 1 : ℝ) : EReal)) (by
      rw [← hr₂]; exact EReal.coe_lt_coe_iff.mpr (lt_add_one r₂))
    have hv_mem : a • v₁ + b • v₂ ∈ lpNonnegCone Ω 2 :=
      convex_lpNonnegCone Ω 2 hv₁ hv₂ ha.le hb.le hab
    have hkl1_top : klDivergence Ω v₁ g₁ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at hobj₁; exact not_top_lt hobj₁
    have hkl2_top : klDivergence Ω v₂ g₂ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at hobj₂; exact not_top_lt hobj₂
    lift klDivergence Ω v₁ g₁ to ℝ using ⟨hkl1_top, klDivergence_ne_bot Ω v₁ g₁⟩ with k₁ hk₁
    lift klDivergence Ω v₂ g₂ to ℝ using ⟨hkl2_top, klDivergence_ne_bot Ω v₂ g₂⟩ with k₂ hk₂
    have hfin_val : infConvFidelity Ω (a • g₁ + b • g₂) (a • f₁ + b • f₂) ≤
        ((‖(a • f₁ + b • f₂) - (a • v₁ + b • v₂)‖ ^ 2 / 2 : ℝ) : EReal) +
          ((a * k₁ + b * k₂ : ℝ) : EReal) := by
      rw [infConvFidelity_apply]
      refine le_trans (biInf_le _ hv_mem) (add_le_add le_rfl ?_)
      have hkl := klDivergence_smul_add_smul_le (v₁ := v₁) (v₂ := v₂) (g₁ := g₁) (g₂ := g₂)
        ha hb hab
      rw [← hk₁, ← hk₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hkl
      exact hkl
    rw [htop, ← EReal.coe_add] at hfin_val
    exact EReal.coe_ne_top _ (top_le_iff.mp hfin_val)
  · lift infConvFidelity Ω (a • g₁ + b • g₂) (a • f₁ + b • f₂) to ℝ using
      ⟨htop, infConvFidelity_ne_bot _ _ _⟩ with r hr
    rw [EReal.coe_lt_coe_iff] at hlt_neg
    let ε := (r - (a * r₁ + b * r₂)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨v₁, hv₁, hobj₁⟩ := hex_lt (B := ((r₁ + ε : ℝ) : EReal)) (by
      rw [← hr₁]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨v₂, hv₂, hobj₂⟩ := hex_lt (B := ((r₂ + ε : ℝ) : EReal)) (by
      rw [← hr₂]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    have hv_mem : a • v₁ + b • v₂ ∈ lpNonnegCone Ω 2 :=
      convex_lpNonnegCone Ω 2 hv₁ hv₂ ha.le hb.le hab
    have hsub : (a • f₁ + b • f₂) - (a • v₁ + b • v₂) = a • (f₁ - v₁) + b • (f₂ - v₂) := by
      rw [smul_sub, smul_sub]; abel
    have hnorm : ((‖(a • f₁ + b • f₂) - (a • v₁ + b • v₂)‖ ^ 2 / 2 : ℝ) : EReal) ≤
        ((a * (‖f₁ - v₁‖ ^ 2 / 2) + b * (‖f₂ - v₂‖ ^ 2 / 2) : ℝ) : EReal) := by
      rw [hsub]
      have h1_epi : (f₁ - v₁, ‖f₁ - v₁‖ ^ 2 / 2) ∈
          {p : LpSpace Ω 2 × ℝ | ((‖p.1‖ ^ 2 / 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
        simp
      have h2_epi : (f₂ - v₂, ‖f₂ - v₂‖ ^ 2 / 2) ∈
          {p : LpSpace Ω 2 × ℝ | ((‖p.1‖ ^ 2 / 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
        simp
      exact TauCeti.convex_epigraph_half_norm_sq h1_epi h2_epi ha.le hb.le hab
    have hkl1_top : klDivergence Ω v₁ g₁ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at hobj₁; exact not_top_lt hobj₁
    have hkl2_top : klDivergence Ω v₂ g₂ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at hobj₂; exact not_top_lt hobj₂
    lift klDivergence Ω v₁ g₁ to ℝ using ⟨hkl1_top, klDivergence_ne_bot Ω v₁ g₁⟩ with k₁ hk₁
    lift klDivergence Ω v₂ g₂ to ℝ using ⟨hkl2_top, klDivergence_ne_bot Ω v₂ g₂⟩ with k₂ hk₂
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hobj₁ hobj₂
    have hkl := klDivergence_smul_add_smul_le (v₁ := v₁) (v₂ := v₂) (g₁ := g₁) (g₂ := g₂)
      ha hb hab
    rw [← hk₁, ← hk₂] at hkl
    have hle : (r : EReal) ≤
        ((a * (‖f₁ - v₁‖ ^ 2 / 2 + k₁) + b * (‖f₂ - v₂‖ ^ 2 / 2 + k₂) : ℝ) : EReal) := by
      rw [hr, infConvFidelity_apply]
      refine le_trans (biInf_le _ hv_mem) ?_
      calc ((‖(a • f₁ + b • f₂) - (a • v₁ + b • v₂)‖ ^ 2 / 2 : ℝ) : EReal) +
            klDivergence Ω (a • v₁ + b • v₂) (a • g₁ + b • g₂)
          ≤ ((a * (‖f₁ - v₁‖ ^ 2 / 2) + b * (‖f₂ - v₂‖ ^ 2 / 2) : ℝ) : EReal) +
              ((a : EReal) * (k₁ : EReal) + (b : EReal) * (k₂ : EReal)) :=
            add_le_add hnorm hkl
        _ = ((a * (‖f₁ - v₁‖ ^ 2 / 2 + k₁) + b * (‖f₂ - v₂‖ ^ 2 / 2 + k₂) : ℝ) : EReal) := by
            rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
            congr 1; ring
    rw [EReal.coe_le_coe_iff] at hle
    have hlt_a := mul_lt_mul_of_pos_left hobj₁ ha
    have hlt_b := mul_lt_mul_of_pos_left hobj₂ hb
    have hsum : a * (r₁ + ε) + b * (r₂ + ε) = a * r₁ + b * r₂ + ε := by
      calc a * (r₁ + ε) + b * (r₂ + ε) = a * r₁ + b * r₂ + (a + b) * ε := by ring
        _ = a * r₁ + b * r₂ + ε := by rw [hab, one_mul]
    have htot : r < a * r₁ + b * r₂ + ε := by linarith
    dsimp [ε] at htot
    linarith

/-- Joint convexity of `(g, f) ↦ infConvFidelity Ω g f` on `LpSpace Ω 1 × LpSpace Ω 2`. -/
theorem convex_epigraph_infConvFidelity (Ω : Opens Space3) :
    Convex ℝ {p : (LpSpace Ω 1 × LpSpace Ω 2) × ℝ |
      infConvFidelity Ω p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨g₁, f₁⟩, r₁⟩ hr₁ ⟨⟨g₂, f₂⟩, r₂⟩ hr₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hr₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hr₁
  calc infConvFidelity Ω (a • g₁ + b • g₂) (a • f₁ + b • f₂)
      ≤ (a : EReal) * infConvFidelity Ω g₁ f₁ + (b : EReal) * infConvFidelity Ω g₂ f₂ :=
        infConvFidelity_smul_add_smul_le ha_pos hb_pos hab
    _ ≤ (a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hr₁ (EReal.coe_nonneg.mpr ha))
          (mul_le_mul_of_nonneg_left hr₂ (EReal.coe_nonneg.mpr hb))
    _ = ((a * r₁ + b * r₂ : ℝ) : EReal) := by rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_add]

/-- Convexity of `f ↦ infConvFidelity Ω g f` on `LpSpace Ω 2`. -/
theorem convex_epigraph_infConvFidelity_right (Ω : Opens Space3) (g : LpSpace Ω 1) :
    Convex ℝ {p : LpSpace Ω 2 × ℝ | infConvFidelity Ω g p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨f₁, r₁⟩ hr₁ ⟨f₂, r₂⟩ hr₂ a b ha hb hab
  have h := convex_epigraph_infConvFidelity Ω (x := ((g, f₁), r₁)) hr₁ (y := ((g, f₂), r₂)) hr₂
    ha hb hab
  simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] using h

/-- Convexity of `g ↦ infConvFidelity Ω g f` on `LpSpace Ω 1`. -/
theorem convex_epigraph_infConvFidelity_left (Ω : Opens Space3) (f : LpSpace Ω 2) :
    Convex ℝ {p : LpSpace Ω 1 × ℝ | infConvFidelity Ω p.1 f ≤ (p.2 : EReal)} := by
  rintro ⟨g₁, r₁⟩ hr₁ ⟨g₂, r₂⟩ hr₂ a b ha hb hab
  have h := convex_epigraph_infConvFidelity Ω (x := ((g₁, f), r₁)) hr₁ (y := ((g₂, f), r₂)) hr₂
    ha hb hab
  simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] using h

/-- Properness of `f ↦ infConvFidelity Ω g f` when `volume (Ω : Set Space3) < ∞` and
`g ∈ l1ProbSimplex Ω`. -/
theorem isProper_infConvFidelity_right {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω) :
    TauCeti.IsProper (infConvFidelity Ω g) := by
  rw [TauCeti.isProper_iff]
  exact ⟨fun f ↦ infConvFidelity_ne_bot Ω g f, 0, infConvFidelity_ne_top hfin hg 0⟩

/-- Lower semicontinuity of `f ↦ infConvFidelity Ω g f` on `LpSpace Ω 2` when
`volume (Ω : Set Space3) < ∞`. -/
theorem lowerSemicontinuous_infConvFidelity_right {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) (g : LpSpace Ω 1) :
    LowerSemicontinuous (infConvFidelity Ω g) := by
  by_cases hg : g ∈ l1ProbSimplex Ω
  · have hdiff := TauCeti.differentiable_moreauEnvelope (isProper_klDivergence_left hfin hg)
      (convex_epigraph_klDivergence_left Ω g) (lowerSemicontinuous_klDivergence_left hfin g)
      zero_lt_one
    have heq : infConvFidelity Ω g = fun f ↦
        ((TauCeti.moreauEnvelope (fun v ↦ klDivergence Ω v g) 1 f : ℝ) : EReal) := by
      ext f
      rw [infConvFidelity_eq_moreauYosida,
        TauCeti.coe_moreauEnvelope_eq_moreauYosida (isProper_klDivergence_left hfin hg)
          (convex_epigraph_klDivergence_left Ω g) (lowerSemicontinuous_klDivergence_left hfin g)
          zero_lt_one f]
    rw [heq]
    exact (continuous_coe_real_ereal.comp hdiff.continuous).lowerSemicontinuous
  · have htop : infConvFidelity Ω g = fun _ ↦ ⊤ := by
      ext f; rw [infConvFidelity_apply]
      refine iInf₂_eq_top.mpr fun v _ ↦ ?_
      rw [klDivergence_eq_top_of_not_mem (fun h ↦ hg h.2), EReal.coe_add_top]
    rw [htop]; exact lowerSemicontinuous_const

/-- For any finite-volume open domain `Ω` and `g ∈ l1ProbSimplex Ω`, the functional
`f ↦ infConvFidelity Ω g f` on `LpSpace Ω 2` is proper, convex, and lower semicontinuous. -/
theorem isProper_convex_lowerSemicontinuous_infConvFidelity_right {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω) :
    TauCeti.IsProper (infConvFidelity Ω g) ∧
      Convex ℝ {p : LpSpace Ω 2 × ℝ | infConvFidelity Ω g p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (infConvFidelity Ω g) :=
  ⟨isProper_infConvFidelity_right hfin hg,
    convex_epigraph_infConvFidelity_right Ω g,
    lowerSemicontinuous_infConvFidelity_right hfin g⟩

/-! ### Lower Semicontinuity of `g ↦ infConvFidelity Ω g f` on `L¹(Ω)` -/

/-- Mazur minimal-norm convex-combination lemma in a real Hilbert space: every norm-bounded
sequence admits tail convex combinations converging strongly in `H`. -/
private lemma exists_convex_comb_tendsto_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v_seq : ℕ → H} {B : ℝ}
    (hbdd : ∀ n, ‖v_seq n‖ ≤ B) :
    ∃ (v : H) (t : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ),
      (∀ k, ∀ n ∈ t k, k ≤ n) ∧
      (∀ k, ∀ n ∈ t k, 0 ≤ c k n) ∧
      (∀ k, ∑ n ∈ t k, c k n = 1) ∧
      Tendsto (fun k ↦ ∑ n ∈ t k, c k n • v_seq n) atTop (𝓝 v) := by
  let S : ℕ → Set H := fun k ↦ v_seq '' Ici k
  let C : ℕ → Set H := fun k ↦ closure (convexHull ℝ (S k))
  have hC_ne : ∀ k, (C k).Nonempty := fun k ↦
    ⟨v_seq k, subset_closure (subset_convexHull ℝ (S k) ⟨k, mem_Ici.mpr le_rfl, rfl⟩)⟩
  have hC_closed : ∀ k, IsClosed (C k) := fun _ ↦ isClosed_closure
  have hC_conv : ∀ k, Convex ℝ (C k) := fun k ↦ (convex_convexHull ℝ (S k)).closure
  have hC_anti : Antitone C := fun j k hjk ↦
    closure_mono (convexHull_mono (image_mono (Ici_subset_Ici.mpr hjk)))
  have hC_bdd : ∀ k, ∀ x ∈ C k, ‖x‖ ≤ B := by
    intro k
    have hball : IsClosed (Metric.closedBall (0 : H) B) := Metric.isClosed_closedBall
    have hball_conv : Convex ℝ (Metric.closedBall (0 : H) B) := convex_closedBall (0 : H) B
    have hsub : C k ⊆ Metric.closedBall (0 : H) B := by
      refine closure_minimal (convexHull_min ?_ hball_conv) hball
      rintro _ ⟨n, _, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hbdd n
    intro x hx; simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
  have hex_w : ∀ k, ∃ w ∈ C k, ‖w‖ = ⨅ z : C k, ‖(z : H)‖ := by
    intro k
    obtain ⟨w, hw, heq⟩ := exists_norm_eq_iInf_of_complete_convex (hC_ne k)
      (hC_closed k).isComplete (hC_conv k) (0 : H)
    refine ⟨w, hw, ?_⟩
    simpa only [zero_sub, norm_neg] using heq
  choose w hw_mem hw_norm using hex_w
  have hbdd_below : ∀ k, BddBelow (range fun z : C k ↦ ‖(z : H)‖) := fun _ ↦
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  let d : ℕ → ℝ := fun k ↦ ‖w k‖ ^ 2
  have hd_mono : Monotone d := by
    intro k j hkj
    have hwj_k : w j ∈ C k := hC_anti hkj (hw_mem j)
    have hle : ‖w k‖ ≤ ‖w j‖ := by
      rw [hw_norm k]
      exact ciInf_le (hbdd_below k) ⟨w j, hwj_k⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hd_bdd : BddAbove (range d) := by
    refine ⟨B ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hC_bdd k (w k) (hw_mem k)) 2
  let d_lim : ℝ := ⨆ k, d k
  have hd_lim : Tendsto d atTop (𝓝 d_lim) := tendsto_atTop_ciSup hd_mono hd_bdd
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε8 : 0 < ε ^ 2 / 8 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd_lim (ε ^ 2 / 8) hε8
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmid_mem : (2⁻¹ : ℝ) • (w m + w n) ∈ C (min m n) := by
      have hwm : w m ∈ C (min m n) := hC_anti (min_le_left m n) (hw_mem m)
      have hwn : w n ∈ C (min m n) := hC_anti (min_le_right m n) (hw_mem n)
      simpa only [smul_add] using
        (hC_conv (min m n)) hwm hwn (by positivity) (by positivity) (by norm_num)
    have hmid_norm : ‖w (min m n)‖ ≤ ‖(2⁻¹ : ℝ) • (w m + w n)‖ := by
      rw [hw_norm (min m n)]
      exact ciInf_le (hbdd_below (min m n)) ⟨_, hmid_mem⟩
    have hmid_sq : 4 * d (min m n) ≤ ‖w m + w n‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmid_norm 2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hsq
      dsimp [d]; linarith
    have hpar := parallelogram_law_with_norm ℝ (w m) (w n)
    have hsub_sq : ‖w m - w n‖ ^ 2 ≤ 2 * d m + 2 * d n - 4 * d (min m n) := by
      dsimp [d] at *; linarith
    have hdm := abs_lt.mp (by simpa [Real.dist_eq] using hN m hm)
    have hdn := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
    have hdmin := abs_lt.mp (by simpa [Real.dist_eq] using hN (min m n) (le_min hm hn))
    have hlt_sq : ‖w m - w n‖ ^ 2 < ε ^ 2 := by linarith
    rw [dist_eq_norm]
    exact (abs_lt_of_sq_lt_sq' hlt_sq hε.le).2
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hex_comb : ∀ k : ℕ, ∃ (t : Finset ℕ) (c : ℕ → ℝ),
      (∀ n ∈ t, k ≤ n) ∧ (∀ n ∈ t, 0 ≤ c n) ∧ (∑ n ∈ t, c n = 1) ∧
      ‖(∑ n ∈ t, c n • v_seq n) - w k‖ < 1 / (k + 1 : ℝ) := by
    intro k
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    obtain ⟨u, hu_conv, hu_dist⟩ := Metric.mem_closure_iff.mp (hw_mem k) (1 / (k + 1 : ℝ)) hpos
    rw [convexHull_eq] at hu_conv
    obtain ⟨ι, s, wt, z, hwt0, hwt1, hzS, rfl⟩ := hu_conv
    have hex_idx : ∀ i : ι, ∃ n : ℕ, (i ∈ s → k ≤ n ∧ v_seq n = z i) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨n, hkn, hzn⟩ := hzS i hi
        exact ⟨n, fun _ ↦ ⟨hkn, hzn⟩⟩
      · exact ⟨k, fun h ↦ (hi h).elim⟩
    choose idx hidx using hex_idx
    classical
    let t : Finset ℕ := s.image idx
    let c : ℕ → ℝ := fun n ↦ ∑ i ∈ s with idx i = n, wt i
    refine ⟨t, c, ?_, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact (hidx i hi).1
    · intro n _
      exact Finset.sum_nonneg fun i hi ↦ hwt0 i (Finset.mem_filter.mp hi).1
    · dsimp [t, c]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ hi ↦ Finset.mem_image_of_mem idx hi), hwt1]
    · have hsum_eq : ∑ n ∈ t, c n • v_seq n = s.centerMass wt z := by
        rw [s.centerMass_eq_of_sum_1 z hwt1]
        calc ∑ n ∈ t, c n • v_seq n
            = ∑ n ∈ t, ∑ i ∈ s with idx i = n, wt i • z i := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              dsimp [c]
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              obtain ⟨his, rfl⟩ := Finset.mem_filter.mp hi
              rw [(hidx i his).2]
          _ = ∑ i ∈ s, wt i • z i :=
              Finset.sum_fiberwise_of_maps_to (fun _ hi ↦ Finset.mem_image_of_mem idx hi) _
      rw [hsum_eq, ← dist_eq_norm, dist_comm]
      exact hu_dist
  choose t c ht_ge hc_nn hc_sum hc_dist using hex_comb
  refine ⟨v, t, c, ht_ge, hc_nn, hc_sum, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hv_lim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
  have h1k : 1 / (k + 1 : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hlt : 2 / ε < (k : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hk₂)
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  calc dist (∑ n ∈ t k, c k n • v_seq n) v
      ≤ dist (∑ n ∈ t k, c k n • v_seq n) (w k) + dist (w k) v := dist_triangle _ _ _
    _ < 1 / (k + 1 : ℝ) + ε / 2 := add_lt_add (by rw [dist_eq_norm]; exact hc_dist k) (hN₁ k hk₁)
    _ < ε / 2 + ε / 2 := add_lt_add_left h1k _
    _ = ε := add_halves ε

/-- Convexity of the finite-sum epigraph for `(g, f, v) ↦ ‖f - v‖² / 2 + klDivergence Ω v g`. -/
private lemma half_norm_sq_add_klDivergence_sum_le {Ω : Opens Space3} {ι : Type*}
    {s : Finset ι} {c : ι → ℝ} {g : ι → LpSpace Ω 1} {f v : ι → LpSpace Ω 2} {r : ℝ}
    (hc_nn : ∀ i ∈ s, 0 ≤ c i) (hc_sum : ∑ i ∈ s, c i = 1)
    (hle : ∀ i ∈ s,
      ((‖f i - v i‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω (v i) (g i) ≤ (r : EReal)) :
    ((‖(∑ i ∈ s, c i • f i) - ∑ i ∈ s, c i • v i‖ ^ 2 / 2 : ℝ) : EReal) +
        klDivergence Ω (∑ i ∈ s, c i • v i) (∑ i ∈ s, c i • g i) ≤ (r : EReal) := by
  let E_set : Set (((LpSpace Ω 2 × LpSpace Ω 2) × LpSpace Ω 1) × ℝ) :=
    {p | ((‖p.1.1.1 - p.1.1.2‖ ^ 2 / 2 : ℝ) : EReal) +
      klDivergence Ω p.1.1.2 p.1.2 ≤ (p.2 : EReal)}
  have hconv : Convex ℝ E_set := by
    rintro ⟨⟨⟨f₁, v₁⟩, g₁⟩, r₁⟩ hr₁ ⟨⟨⟨f₂, v₂⟩, g₂⟩, r₂⟩ hr₂ a b ha hb hab
    simp only [E_set, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hr₂
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hr₁
    have hsub : (a • f₁ + b • f₂) - (a • v₁ + b • v₂) = a • (f₁ - v₁) + b • (f₂ - v₂) := by
      rw [smul_sub, smul_sub]; abel
    have hnorm : ((‖(a • f₁ + b • f₂) - (a • v₁ + b • v₂)‖ ^ 2 / 2 : ℝ) : EReal) ≤
        ((a * (‖f₁ - v₁‖ ^ 2 / 2) + b * (‖f₂ - v₂‖ ^ 2 / 2) : ℝ) : EReal) := by
      rw [hsub]
      exact TauCeti.convex_epigraph_half_norm_sq (by simp : (f₁ - v₁, ‖f₁ - v₁‖ ^ 2 / 2) ∈ _)
        (by simp : (f₂ - v₂, ‖f₂ - v₂‖ ^ 2 / 2) ∈ _) ha hb hab
    have hkl := klDivergence_smul_add_smul_le (v₁ := v₁) (v₂ := v₂) (g₁ := g₁) (g₂ := g₂)
      ha_pos hb_pos hab
    have hkl1_top : klDivergence Ω v₁ g₁ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at hr₁; exact EReal.coe_ne_top r₁ (top_le_iff.mp hr₁)
    have hkl2_top : klDivergence Ω v₂ g₂ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at hr₂; exact EReal.coe_ne_top r₂ (top_le_iff.mp hr₂)
    lift klDivergence Ω v₁ g₁ to ℝ using ⟨hkl1_top, klDivergence_ne_bot Ω v₁ g₁⟩ with k₁ hk₁
    lift klDivergence Ω v₂ g₂ to ℝ using ⟨hkl2_top, klDivergence_ne_bot Ω v₂ g₂⟩ with k₂ hk₂
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hr₁ hr₂
    calc ((‖(a • f₁ + b • f₂) - (a • v₁ + b • v₂)‖ ^ 2 / 2 : ℝ) : EReal) +
          klDivergence Ω (a • v₁ + b • v₂) (a • g₁ + b • g₂)
        ≤ ((a * (‖f₁ - v₁‖ ^ 2 / 2) + b * (‖f₂ - v₂‖ ^ 2 / 2) : ℝ) : EReal) +
            ((a : EReal) * (k₁ : EReal) + (b : EReal) * (k₂ : EReal)) := add_le_add hnorm hkl
      _ = ((a * (‖f₁ - v₁‖ ^ 2 / 2 + k₁) + b * (‖f₂ - v₂‖ ^ 2 / 2 + k₂) : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
          congr 1; ring
      _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]; nlinarith
  have hmem_sum := hconv.sum_mem hc_nn hc_sum (z := fun i ↦ (((f i, v i), g i), r))
    fun i hi ↦ hle i hi
  have hsum_eq : (∑ i ∈ s, c i • (((f i, v i), g i), r)) =
      (((∑ i ∈ s, c i • f i, ∑ i ∈ s, c i • v i), ∑ i ∈ s, c i • g i), r) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← Finset.sum_mul, hc_sum]
  rw [hsum_eq] at hmem_sum
  exact hmem_sum

/-- Tail convex combinations of a strongly convergent normed-space sequence converge to the same
limit. -/
private lemma tendsto_sum_smul_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x_seq : ℕ → E} {x : E} {t : ℕ → Finset ℕ} {c : ℕ → ℕ → ℝ}
    (hx_lim : Tendsto x_seq atTop (𝓝 x))
    (ht_ge : ∀ k, ∀ n ∈ t k, k ≤ n)
    (hc_nn : ∀ k, ∀ n ∈ t k, 0 ≤ c k n)
    (hc_sum : ∀ k, ∑ n ∈ t k, c k n = 1) :
    Tendsto (fun k ↦ ∑ n ∈ t k, c k n • x_seq n) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hx_eq : x = ∑ n ∈ t k, c k n • x := by
    rw [← Finset.sum_smul, hc_sum k, one_smul]
  conv_lhs => rw [hx_eq]
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ t k, (c k n • x_seq n - c k n • x)‖
      ≤ ∑ n ∈ t k, ‖c k n • (x_seq n - x)‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ ↦ by rw [← smul_sub])
    _ = ∑ n ∈ t k, c k n * ‖x_seq n - x‖ := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hc_nn k n hn)]
    _ ≤ ∑ n ∈ t k, c k n * (ε / 2) := by
        refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (hc_nn k n hn)
        rw [← dist_eq_norm]
        exact (hN n (le_trans hk (ht_ge k n hn))).le
    _ = ε / 2 := by rw [← Finset.sum_mul, hc_sum k, one_mul]
    _ < ε := half_lt_self hε

/-- Joint lower semicontinuity of `(g, f) ↦ infConvFidelity Ω g f` on
`LpSpace Ω 1 × LpSpace Ω 2` for any finite-volume open domain `Ω`. -/
theorem lowerSemicontinuous_infConvFidelity {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) :
    LowerSemicontinuous (fun p : LpSpace Ω 1 × LpSpace Ω 2 ↦ infConvFidelity Ω p.1 p.2) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    have hemp :
        (fun p : LpSpace Ω 1 × LpSpace Ω 2 ↦ infConvFidelity Ω p.1 p.2) ⁻¹' Iic ⊥ = ∅ := by
      ext p; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact infConvFidelity_ne_bot Ω p.1 p.2
    rw [hemp]; exact isClosed_empty
  | top =>
    have huniv :
        (fun p : LpSpace Ω 1 × LpSpace Ω 2 ↦ infConvFidelity Ω p.1 p.2) ⁻¹' Iic ⊤ = univ :=
      ext fun _ ↦ by simp
    rw [huniv]; exact isClosed_univ
  | coe r =>
    refine IsSeqClosed.isClosed fun seq p hmem hlim ↦ ?_
    simp only [mem_preimage, mem_Iic] at hmem ⊢
    have hg_lim : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto _).comp hlim
    have hf_lim : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto _).comp hlim
    have hg_mem : ∀ n, (seq n).1 ∈ l1ProbSimplex Ω := by
      intro n; by_contra hnot
      have htop : infConvFidelity Ω (seq n).1 (seq n).2 = ⊤ := by
        rw [infConvFidelity_apply]
        refine iInf₂_eq_top.mpr fun v _ ↦ ?_
        rw [klDivergence_eq_top_of_not_mem (fun h ↦ hnot h.2), EReal.coe_add_top]
      have := hmem n; rw [htop] at this; exact EReal.coe_ne_top r (top_le_iff.mp this)
    let v_seq : ℕ → LpSpace Ω 2 := fun n ↦ infConvMinimizer Ω (seq n).1 (seq n).2
    have hv_att : ∀ n, ((‖(seq n).2 - v_seq n‖ ^ 2 / 2 : ℝ) : EReal) +
        klDivergence Ω (v_seq n) (seq n).1 ≤ (r : EReal) := by
      intro n
      rw [← infConvFidelity_eq_at_infConvMinimizer hfin (hg_mem n) (seq n).2]
      exact hmem n
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hf_lim 1 zero_lt_one
    let Bf : ℝ := max (‖p.2‖ + 1)
      ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
        fun n ↦ ‖(seq n).2‖)
    have hfn_bdd : ∀ n, ‖(seq n).2‖ ≤ Bf := by
      intro n
      by_cases hn : N₀ ≤ n
      · have hd := hN₀ n hn
        rw [dist_eq_norm] at hd
        have h1 : ‖(seq n).2‖ ≤ ‖p.2‖ + 1 := by
          linarith [norm_sub_norm_le (seq n).2 p.2]
        exact le_trans h1 (le_max_left _ _)
      · push Not at hn
        exact le_trans (Finset.le_sup' (fun m ↦ ‖(seq m).2‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))) (le_max_right _ _)
    have hv_bdd : ∀ n, ‖v_seq n‖ ≤ Bf + Real.sqrt (2 * r) := by
      intro n
      have h1 : ((‖(seq n).2 - v_seq n‖ ^ 2 / 2 : ℝ) : EReal) ≤ (r : EReal) :=
        le_trans (le_add_of_nonneg_right (klDivergence_nonneg _ _ _)) (hv_att n)
      rw [EReal.coe_le_coe_iff] at h1
      have hsub_le : ‖(seq n).2 - v_seq n‖ ≤ Real.sqrt (2 * r) :=
        Real.le_sqrt_of_sq_le (by linarith)
      calc ‖v_seq n‖ = ‖(seq n).2 - ((seq n).2 - v_seq n)‖ := by abel_nf
        _ ≤ ‖(seq n).2‖ + ‖(seq n).2 - v_seq n‖ := norm_sub_le _ _
        _ ≤ Bf + Real.sqrt (2 * r) := add_le_add (hfn_bdd n) hsub_le
    obtain ⟨v, t, c, ht_ge, hc_nn, hc_sum, hv_comb_lim⟩ :=
      exists_convex_comb_tendsto_of_norm_le hv_bdd
    let v_comb : ℕ → LpSpace Ω 2 := fun k ↦ ∑ n ∈ t k, c k n • v_seq n
    let g_comb : ℕ → LpSpace Ω 1 := fun k ↦ ∑ n ∈ t k, c k n • (seq n).1
    let f_comb : ℕ → LpSpace Ω 2 := fun k ↦ ∑ n ∈ t k, c k n • (seq n).2
    have hg_comb_lim : Tendsto g_comb atTop (𝓝 p.1) :=
      tendsto_sum_smul_of_tendsto hg_lim ht_ge hc_nn hc_sum
    have hf_comb_lim : Tendsto f_comb atTop (𝓝 p.2) :=
      tendsto_sum_smul_of_tendsto hf_lim ht_ge hc_nn hc_sum
    have hv_cone : v ∈ lpNonnegCone Ω 2 := by
      refine (isClosed_lpNonnegCone Ω 2).mem_of_tendsto hv_comb_lim
        (Filter.Eventually.of_forall fun k ↦ ?_)
      exact (convex_lpNonnegCone Ω 2).sum_mem (hc_nn k) (hc_sum k) fun n _ ↦
        infConvMinimizer_mem_lpNonnegCone hfin (hg_mem n) (seq n).2
    have hcomb_le : ∀ k, ((‖f_comb k - v_comb k‖ ^ 2 / 2 : ℝ) : EReal) +
        klDivergence Ω (v_comb k) (g_comb k) ≤ (r : EReal) := fun k ↦
      half_norm_sq_add_klDivergence_sum_le (hc_nn k) (hc_sum k) fun n _ ↦ hv_att n
    have hnorm_lim : Tendsto (fun k ↦ ‖f_comb k - v_comb k‖ ^ 2 / 2) atTop
        (𝓝 (‖p.2 - v‖ ^ 2 / 2)) :=
      (((hf_comb_lim.sub hv_comb_lim).norm.pow 2).div_const 2)
    have hkl_le : klDivergence Ω v p.1 ≤ ((r - ‖p.2 - v‖ ^ 2 / 2 : ℝ) : EReal) := by
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      rcases eq_top_or_lt_top b with rfl | hb_top
      · exact le_top
      have hb_bot : b ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe _) hb)
      lift b to ℝ using ⟨ne_of_lt hb_top, hb_bot⟩
      rw [EReal.coe_lt_coe_iff] at hb
      let δ := b - (r - ‖p.2 - v‖ ^ 2 / 2)
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hnorm_lim δ hδ
      have htail : ∀ m, klDivergence Ω (v_comb (m + K₀)) (g_comb (m + K₀)) ≤ (b : EReal) := by
        intro m
        have hk := hcomb_le (m + K₀)
        have hd := abs_lt.mp (by simpa [Real.dist_eq] using hK₀ (m + K₀) (Nat.le_add_left K₀ m))
        have hkl_m_top : klDivergence Ω (v_comb (m + K₀)) (g_comb (m + K₀)) ≠ ⊤ := by
          intro ht; rw [ht, EReal.coe_add_top] at hk; exact EReal.coe_ne_top r (top_le_iff.mp hk)
        lift klDivergence Ω (v_comb (m + K₀)) (g_comb (m + K₀)) to ℝ using
          ⟨hkl_m_top, klDivergence_ne_bot _ _ _⟩ with km
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hk
        rw [EReal.coe_le_coe_iff]
        dsimp [δ] at hd; linarith
      exact klDivergence_le_of_tendsto hfin
        (hv_comb_lim.comp (tendsto_add_atTop_nat K₀))
        (hg_comb_lim.comp (tendsto_add_atTop_nat K₀)) htail
    rw [infConvFidelity_apply]
    refine le_trans (biInf_le _ hv_cone) ?_
    calc ((‖p.2 - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v p.1
        ≤ ((‖p.2 - v‖ ^ 2 / 2 : ℝ) : EReal) + ((r - ‖p.2 - v‖ ^ 2 / 2 : ℝ) : EReal) :=
          add_le_add le_rfl hkl_le
      _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring

/-- For any finite-volume open domain `Ω` and any `f : LpSpace Ω 2`, the functional
`g ↦ infConvFidelity Ω g f` on `LpSpace Ω 1` is lower semicontinuous. -/
theorem lowerSemicontinuous_infConvFidelity_left {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) (f : LpSpace Ω 2) :
    LowerSemicontinuous (fun g : LpSpace Ω 1 ↦ infConvFidelity Ω g f) :=
  (lowerSemicontinuous_infConvFidelity hfin).comp (continuous_id.prodMk continuous_const)

/-- For any finite-volume open domain `Ω` and `f ∈ l2ProbSimplex Ω`, the functional
`g ↦ infConvFidelity Ω g f` on `LpSpace Ω 1` is lower semicontinuous. -/
theorem lowerSemicontinuous_infConvFidelity_left_of_mem_l2ProbSimplex {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {f : LpSpace Ω 2} (_hf : f ∈ l2ProbSimplex Ω) :
    LowerSemicontinuous (fun g : LpSpace Ω 1 ↦ infConvFidelity Ω g f) :=
  lowerSemicontinuous_infConvFidelity_left hfin f

end Papers.arxiv_2108_03642
