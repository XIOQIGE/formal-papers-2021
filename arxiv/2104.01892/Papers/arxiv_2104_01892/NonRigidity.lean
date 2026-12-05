module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Chen, Robert Connelly, Anthony Nixon,
   Louis Theran, "Universal rigidity on the line, point order", arXiv:2104.01892,
   https://arxiv.org/abs/2104.01892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_01892.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Universally Flexible Realizations of the Triangular Prism and Chain Family

Formalization of the flexible / non-globally-rigid-in-$\mathbb{R}^2$ (and hence non-universally
rigid) generic real-line realizations of the triangular prism `triangularPrism` ($T$) and the
infinite chain family `prismChainGraph k` ($G_k$) from Sections 1 and 4 (``) of
Bryan Chen, Robert Connelly, Anthony Nixon, and Louis Theran, *Universal rigidity on the line,
point order* (`arXiv:2104.01892v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_01892.prismFlexOrigin`: base alternating prism coordinates
  `![0, 7 / 10, 2, 27 / 10, 4, 53 / 10]` on `Fin 6`.
* `Papers.arxiv_2104_01892.not_isGloballyRigid_planar_prism_of_ball`: any real-line prism
  configuration in `Metric.ball (lineConfig prismFlexOrigin) (1 / 100)` admits an equivalent,
  non-congruent realization in $\mathbb{R}^2$ (hence fails global rigidity in $\mathbb{R}^2$ and
  universal rigidity).
* `Papers.arxiv_2104_01892.exists_isGenericConfig_not_isUniversallyRigid_prism`: existence of a
  $\mathbb{Q}$-generic configuration `p : Fin 6 → EuclideanSpace ℝ (Fin 1)` satisfying
  `HasAlternatingPrismOrder p` (and matching `prismFlexOrigin`'s line order) that is neither
  globally rigid in $\mathbb{R}^2$ nor universally rigid.
* `Papers.arxiv_2104_01892.not_isGloballyRigid_planar_prismChainGraph_of_ball` and
  `Papers.arxiv_2104_01892.exists_isGenericConfig_not_isUniversallyRigid_prismChainGraph`:
  extension of the flexible realization across all steps $k \in \mathbb{N}$ of `prismChainGraph k`
  preserving `HasChainOrder`.

## Source correspondence

Corresponds to Section 4 (``, "Universally flexible example", Figure 3) and the
infinite-family remark in Section 1 (``) of
`icms.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Topology

namespace Papers.arxiv_2104_01892

open EuclideanGeometry

/-! ### Explicit Planar Flex Family for the Triangular Prism -/

section PrismFlex

/-- Base coordinates $(0, 7/10, 2, 27/10, 4, 53/10)$ for the flexible alternating prism
family in $\mathbb{R}^1$. -/
noncomputable def prismFlexOrigin : Fin 6 → ℝ :=
  ![0, 7 / 10, 2, 27 / 10, 4, 53 / 10]

/-- Definitional unfolding of `prismFlexOrigin`. -/
theorem prismFlexOrigin_def : prismFlexOrigin = ![0, 7 / 10, 2, 27 / 10, 4, 53 / 10] := rfl

private lemma prismFlexOrigin_strictMono : StrictMono prismFlexOrigin := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k <;> simp [prismFlexOrigin] <;> norm_num

/-- `lineConfig prismFlexOrigin` satisfies `HasAlternatingPrismOrder`. -/
theorem hasAlternatingPrismOrder_prismFlexOrigin :
    HasAlternatingPrismOrder (lineConfig prismFlexOrigin) :=
  prismFlexOrigin_strictMono

private noncomputable def prismFlexFourBarQ1 (x : Fin 6 → ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let r₁ := x 1 - x 0
  !₂[x 0 + r₁ * c, r₁ * Real.sqrt (1 - c ^ 2)]

private noncomputable def prismFlexFourBarQ5 (x : Fin 6 → ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let q₁ := prismFlexFourBarQ1 x c
  let q₄ : EuclideanSpace ℝ (Fin 2) := !₂[x 4, 0]
  let v := q₄ - q₁
  let d := ‖v‖
  let L := x 5 - x 1
  let r₅ := x 5 - x 4
  let u := (d ^ 2 + L ^ 2 - r₅ ^ 2) / (2 * d)
  let h := Real.sqrt (L ^ 2 - u ^ 2)
  let e := (1 / d) • v
  let ep : EuclideanSpace ℝ (Fin 2) := !₂[-e 1, e 0]
  q₁ + u • e - h • ep

private noncomputable def prismFlexPlanar (x : Fin 6 → ℝ) (c : ℝ) :
    Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[x 0, 0]
  | 1 => prismFlexFourBarQ1 x c
  | 2 => !₂[x 2, 0]
  | 3 =>
      let lam := (x 3 - x 1) / (x 5 - x 1)
      (1 - lam) • prismFlexFourBarQ1 x c + lam • prismFlexFourBarQ5 x c
  | 4 => !₂[x 4, 0]
  | 5 => prismFlexFourBarQ5 x c

private lemma prism_ball_bounds {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) :
    (0 < x 1 - x 0 ∧ x 1 - x 0 < x 2 - x 0) ∧
    (0 < x 2 - x 1 ∧ x 2 - x 1 < x 3 - x 1) ∧
    (x 3 < x 4 ∧ x 4 < x 5) ∧
    (68 / 100 < x 1 - x 0 ∧ x 1 - x 0 < 72 / 100) ∧
    (198 / 100 < x 2 - x 0 ∧ x 2 - x 0 < 202 / 100) ∧
    (268 / 100 < x 3 - x 0 ∧ x 3 - x 0 < 272 / 100) ∧
    (398 / 100 < x 4 - x 0 ∧ x 4 - x 0 < 402 / 100) ∧
    (458 / 100 < x 5 - x 1 ∧ x 5 - x 1 < 462 / 100) ∧
    (128 / 100 < x 5 - x 4 ∧ x 5 - x 4 < 132 / 100) ∧
    (198 / 100 < x 3 - x 1 ∧ x 3 - x 1 < 202 / 100) ∧
    (68 / 100 < x 3 - x 2 ∧ x 3 - x 2 < 72 / 100) := by
  have h0 := abs_lt.mp (hx 0)
  have h1 := abs_lt.mp (hx 1)
  have h2 := abs_lt.mp (hx 2)
  have h3 := abs_lt.mp (hx 3)
  have h4 := abs_lt.mp (hx 4)
  have h5 := abs_lt.mp (hx 5)
  change -(1 / 100) < x 0 - 0 ∧ x 0 - 0 < 1 / 100 at h0
  change -(1 / 100) < x 1 - 7 / 10 ∧ x 1 - 7 / 10 < 1 / 100 at h1
  change -(1 / 100) < x 2 - 2 ∧ x 2 - 2 < 1 / 100 at h2
  change -(1 / 100) < x 3 - 27 / 10 ∧ x 3 - 27 / 10 < 1 / 100 at h3
  change -(1 / 100) < x 4 - 4 ∧ x 4 - 4 < 1 / 100 at h4
  change -(1 / 100) < x 5 - 53 / 10 ∧ x 5 - 53 / 10 < 1 / 100 at h5
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma prismFlex_norm_q4_q1_sq {x : Fin 6 → ℝ} {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖ ^ 2 =
      (x 4 - x 0) ^ 2 + (x 1 - x 0) ^ 2 - 2 * (x 4 - x 0) * (x 1 - x 0) * c := by
  have hc1 : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc.1, hc.2]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [prismFlexFourBarQ1, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, zero_sub, even_two, Even.neg_pow, mul_pow, Real.sq_sqrt hc1]
  ring

private lemma prismFlex_d_bounds {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    let d := ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖
    16 < d ^ 2 ∧ d ^ 2 < 23 ∧ 4 < d ∧ d < 48 / 10 ∧
    (x 5 - x 1 - (x 5 - x 4)) ^ 2 < d ^ 2 ∧ d ^ 2 < (x 5 - x 1 + (x 5 - x 4)) ^ 2 ∧
    0 ≤ (x 5 - x 1) ^ 2 -
      ((d ^ 2 + (x 5 - x 1) ^ 2 - (x 5 - x 4) ^ 2) / (2 * d)) ^ 2 := by
  obtain ⟨_, _, _, hr1, _, _, hd04, hL, hr5, _, _⟩ := prism_ball_bounds hx
  set d := ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖
  have hdsq := prismFlex_norm_q4_q1_sq (x := x) hc
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hab : 0 < (x 4 - x 0) * (x 1 - x 0) :=
    mul_pos (by linarith [hd04.1]) (by linarith [hr1.1])
  have hnonpos : 0 ≤ -2 * (x 4 - x 0) * (x 1 - x 0) * c := by
    nlinarith only [hab, hc.2]
  have hd_lo : 16 < d ^ 2 := by nlinarith only [hdsq, hd04.1, hr1.1, hnonpos]
  have hle : -2 * (x 4 - x 0) * (x 1 - x 0) * c ≤ 2 * (x 4 - x 0) * (x 1 - x 0) := by
    nlinarith only [hab, hc.1]
  have hd_hi : d ^ 2 < 23 := by nlinarith only [hdsq, hd04.1, hd04.2, hr1.1, hr1.2, hle]
  have hd4 : 4 < d := by nlinarith only [hd_lo, hd_nn]
  have hd48 : d < 48 / 10 := by nlinarith only [hd_hi, hd_nn]
  have hdiff_lo : 326 / 100 < x 5 - x 1 - (x 5 - x 4) := by linarith [hL.1, hr5.2]
  have hdiff_hi : x 5 - x 1 - (x 5 - x 4) < 334 / 100 := by linarith [hL.2, hr5.1]
  have hlo_sq : (x 5 - x 1 - (x 5 - x 4)) ^ 2 < d ^ 2 := by
    nlinarith only [hd_lo, hdiff_lo, hdiff_hi]
  have hsum_lo : 586 / 100 < x 5 - x 1 + (x 5 - x 4) := by linarith [hL.1, hr5.1]
  have hhi_sq : d ^ 2 < (x 5 - x 1 + (x 5 - x 4)) ^ 2 := by
    nlinarith only [hd_hi, hsum_lo]
  have hlo : (x 5 - x 1) - (x 5 - x 4) < d := by
    nlinarith only [hlo_sq, hd4, hdiff_lo]
  have hhi : d < (x 5 - x 1) + (x 5 - x 4) := by
    nlinarith only [hhi_sq, hd4, hsum_lo]
  let L := x 5 - x 1
  let r₅ := x 5 - x 4
  have hd_ne : d ≠ 0 := by linarith
  have hfac : L ^ 2 - ((d ^ 2 + L ^ 2 - r₅ ^ 2) / (2 * d)) ^ 2 =
      ((d - (L - r₅)) * (d + (L - r₅)) * ((L + r₅) - d) * ((L + r₅) + d)) / (4 * d ^ 2) := by
    field_simp [hd_ne]; ring
  have hnn : 0 ≤ L ^ 2 - ((d ^ 2 + L ^ 2 - r₅ ^ 2) / (2 * d)) ^ 2 := by
    rw [hfac]
    have h1 : 0 ≤ d - (L - r₅) := sub_nonneg.mpr hlo.le
    have h2 : 0 ≤ (L + r₅) - d := sub_nonneg.mpr hhi.le
    have h3 : 0 ≤ d + (L - r₅) := by linarith
    have h4 : 0 ≤ (L + r₅) + d := by linarith
    positivity
  exact ⟨hd_lo, hd_hi, hd4, hd48, hlo_sq, hhi_sq, hnn⟩

private lemma prismFlex_edge_01 (x : Fin 6 → ℝ) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    ‖prismFlexPlanar x c 0 - prismFlexPlanar x c 1‖ = ‖lineConfig x 0 - lineConfig x 1‖ := by
  have hc1 : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc.1, hc.2]
  rw [norm_lineConfig_sub, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [prismFlexPlanar, prismFlexFourBarQ1, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, zero_sub, even_two, Even.neg_pow, mul_pow,
    Real.sq_sqrt hc1]
  ring

private lemma prismFlex_unitBasis_sq {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[x 4, 0] - prismFlexFourBarQ1 x c
    let d := ‖v‖
    let e : EuclideanSpace ℝ (Fin 2) := (1 / d) • v
    0 < d ∧ d ≠ 0 ∧ v = d • e ∧ e 0 ^ 2 + e 1 ^ 2 = 1 := by
  obtain ⟨_, _, hd4, _, _, _, _⟩ := prismFlex_d_bounds hx hc
  set v : EuclideanSpace ℝ (Fin 2) := !₂[x 4, 0] - prismFlexFourBarQ1 x c
  set d := ‖v‖
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set e : EuclideanSpace ℝ (Fin 2) := (1 / d) • v
  have hv_eq : v = d • e := by
    dsimp [e]; rw [smul_smul, mul_one_div_cancel hd_ne, one_smul]
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have hnorm : ‖e‖ ^ 2 = 1 := by
      dsimp [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos), one_div,
        inv_mul_cancel₀ hd_ne, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs] using hnorm
  exact ⟨hd_pos, hd_ne, hv_eq, he_sq⟩

private lemma prismFlex_edge_15 {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    ‖prismFlexPlanar x c 1 - prismFlexPlanar x c 5‖ = ‖lineConfig x 1 - lineConfig x 5‖ := by
  obtain ⟨_, _, _, _, _, _, hnn⟩ := prismFlex_d_bounds hx hc
  obtain ⟨_, _, _, he_sq⟩ := prismFlex_unitBasis_sq hx hc
  set q₁ := prismFlexFourBarQ1 x c
  set d := ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - q₁‖
  set L := x 5 - x 1
  set r₅ := x 5 - x 4
  set u := (d ^ 2 + L ^ 2 - r₅ ^ 2) / (2 * d)
  set h := Real.sqrt (L ^ 2 - u ^ 2)
  set e : EuclideanSpace ℝ (Fin 2) := (1 / d) • (!₂[x 4, 0] - q₁)
  set ep : EuclideanSpace ℝ (Fin 2) := !₂[-e 1, e 0]
  have h15_sq : ‖prismFlexFourBarQ1 x c - prismFlexFourBarQ5 x c‖ ^ 2 = L ^ 2 := by
    have hdiff : prismFlexFourBarQ1 x c - prismFlexFourBarQ5 x c = -(u • e - h • ep) := by
      change q₁ - (q₁ + u • e - h • ep) = -(u • e - h • ep)
      abel
    rw [hdiff, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, ep, Real.norm_eq_abs, sq_abs]
    rw [show (u * e 0 - h * -e 1) ^ 2 + (u * e 1 - h * e 0) ^ 2 =
        (u ^ 2 + h ^ 2) * (e 0 ^ 2 + e 1 ^ 2) by ring, he_sq, mul_one,
      show h ^ 2 = L ^ 2 - u ^ 2 from Real.sq_sqrt hnn]
    ring
  rw [norm_lineConfig_sub, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
    show (x 1 - x 5) ^ 2 = L ^ 2 by dsimp [L]; ring]
  exact h15_sq

private lemma prismFlex_edge_45 {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    ‖prismFlexPlanar x c 4 - prismFlexPlanar x c 5‖ = ‖lineConfig x 4 - lineConfig x 5‖ := by
  obtain ⟨_, _, _, _, _, _, hnn⟩ := prismFlex_d_bounds hx hc
  obtain ⟨_, hd_ne, hv_eq, he_sq⟩ := prismFlex_unitBasis_sq hx hc
  set q₁ := prismFlexFourBarQ1 x c
  set d := ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - q₁‖
  set L := x 5 - x 1
  set r₅ := x 5 - x 4
  set u := (d ^ 2 + L ^ 2 - r₅ ^ 2) / (2 * d)
  set h := Real.sqrt (L ^ 2 - u ^ 2)
  set e : EuclideanSpace ℝ (Fin 2) := (1 / d) • (!₂[x 4, 0] - q₁)
  set ep : EuclideanSpace ℝ (Fin 2) := !₂[-e 1, e 0]
  have h45_sq :
      ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ5 x c‖ ^ 2 = r₅ ^ 2 := by
    have hdiff : (!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ5 x c =
        (d - u) • e + h • ep := by
      change !₂[x 4, 0] - (q₁ + u • e - h • ep) = (d - u) • e + h • ep
      rw [show !₂[x 4, 0] - (q₁ + u • e - h • ep) =
        (!₂[x 4, 0] - q₁) - u • e + h • ep by abel, hv_eq, sub_smul]
    rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, ep, Real.norm_eq_abs, sq_abs]
    rw [show ((d - u) * e 0 + h * -e 1) ^ 2 + ((d - u) * e 1 + h * e 0) ^ 2 =
        ((d - u) ^ 2 + h ^ 2) * (e 0 ^ 2 + e 1 ^ 2) by ring, he_sq, mul_one,
      show h ^ 2 = L ^ 2 - u ^ 2 from Real.sq_sqrt hnn]
    dsimp [u]
    field_simp [hd_ne]
    ring
  rw [norm_lineConfig_sub, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
    show (x 4 - x 5) ^ 2 = r₅ ^ 2 by dsimp [r₅]; ring]
  exact h45_sq

private lemma prismFlex_edge_3_endpoints {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    ‖prismFlexPlanar x c 1 - prismFlexPlanar x c 3‖ = ‖lineConfig x 1 - lineConfig x 3‖ ∧
    ‖prismFlexPlanar x c 3 - prismFlexPlanar x c 5‖ = ‖lineConfig x 3 - lineConfig x 5‖ := by
  obtain ⟨_, _, _, _, _, _, _, hL, _, h13_b, _⟩ := prism_ball_bounds hx
  have h15 := prismFlex_edge_15 hx hc
  rw [norm_lineConfig_sub, abs_of_neg (by linarith)] at h15
  have hL_pos : 0 < x 5 - x 1 := by linarith
  have h13_pos : 0 < x 3 - x 1 := by linarith
  have h35_pos : 0 < x 5 - x 3 := by linarith
  set lam := (x 3 - x 1) / (x 5 - x 1)
  have hlam0 : 0 ≤ lam := div_nonneg h13_pos.le hL_pos.le
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hL_pos).mpr (by linarith))
  have hd13 : prismFlexPlanar x c 1 - prismFlexPlanar x c 3 =
      lam • (prismFlexPlanar x c 1 - prismFlexPlanar x c 5) := by
    simp only [prismFlexPlanar]
    ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hd35 : prismFlexPlanar x c 3 - prismFlexPlanar x c 5 =
      (1 - lam) • (prismFlexPlanar x c 1 - prismFlexPlanar x c 5) := by
    simp only [prismFlexPlanar]
    ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hd13, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0, h15,
      norm_lineConfig_sub, abs_of_neg (by linarith)]
    dsimp [lam]; field_simp [hL_pos.ne']; ring
  · rw [hd35, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1lam, h15,
      norm_lineConfig_sub, abs_of_neg (by linarith)]
    dsimp [lam]; field_simp [hL_pos.ne']; ring

private lemma prismFlex_base_edges {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    ∀ ⦃i j : Fin 6⦄, triangularPrism.Adj i j → ¬ (i = 2 ∧ j = 3) → ¬ (i = 3 ∧ j = 2) →
      ‖lineConfig x i - lineConfig x j‖ = ‖prismFlexPlanar x c i - prismFlexPlanar x c j‖ := by
  have h01_e := prismFlex_edge_01 x hc
  have h15_e := prismFlex_edge_15 hx hc
  have h45_e := prismFlex_edge_45 hx hc
  obtain ⟨h13_e, h35_e⟩ := prismFlex_edge_3_endpoints hx hc
  have hflat : ∀ i j : Fin 6, (i = 0 ∨ i = 2 ∨ i = 4) → (j = 0 ∨ j = 2 ∨ j = 4) →
      ‖prismFlexPlanar x c i - prismFlexPlanar x c j‖ = ‖lineConfig x i - lineConfig x j‖ := by
    intro i j hi hj
    rw [norm_lineConfig_sub, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [prismFlexPlanar]
  intro i j hij h23 h32
  fin_cases i <;> fin_cases j <;>
    first
    | (exfalso; revert hij; decide)
    | exact (hflat _ _ (by decide) (by decide)).symm
    | exact h01_e.symm
    | (rw [norm_sub_rev (lineConfig x _) _, norm_sub_rev (prismFlexPlanar x c _) _]
       exact h01_e.symm)
    | exact h13_e.symm
    | (rw [norm_sub_rev (lineConfig x _) _, norm_sub_rev (prismFlexPlanar x c _) _]
       exact h13_e.symm)
    | exact h15_e.symm
    | (rw [norm_sub_rev (lineConfig x _) _, norm_sub_rev (prismFlexPlanar x c _) _]
       exact h15_e.symm)
    | exact h35_e.symm
    | (rw [norm_sub_rev (lineConfig x _) _, norm_sub_rev (prismFlexPlanar x c _) _]
       exact h35_e.symm)
    | exact h45_e.symm
    | (rw [norm_sub_rev (lineConfig x _) _, norm_sub_rev (prismFlexPlanar x c _) _]
       exact h45_e.symm)
    | exact (h23 ⟨rfl, rfl⟩).elim
    | exact (h32 ⟨rfl, rfl⟩).elim

private lemma continuousOn_prismFlexPlanar_3 {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) :
    ContinuousOn (fun c : ℝ ↦ prismFlexPlanar x c 3) (Set.Icc (-1 : ℝ) 0) := by
  have hd_pos : ∀ c ∈ Set.Icc (-1 : ℝ) 0,
      0 < ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖ := fun c hc ↦ by
    linarith [(prismFlex_d_bounds hx hc).2.2.1]
  have hcont_q1 : ContinuousOn (fun c : ℝ ↦ prismFlexFourBarQ1 x c) (Set.Icc (-1 : ℝ) 0) := by
    refine Continuous.continuousOn ?_
    refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦ ?_
    fin_cases k
    · exact continuous_const.add (continuous_const.mul continuous_id)
    · exact continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
  have hcont_v : ContinuousOn (fun c : ℝ ↦
      (!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c) (Set.Icc (-1 : ℝ) 0) :=
    continuousOn_const.sub hcont_q1
  have hcont_d : ContinuousOn (fun c : ℝ ↦
      ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖) (Set.Icc (-1 : ℝ) 0) :=
    continuous_norm.comp_continuousOn hcont_v
  have hcont_u : ContinuousOn (fun c : ℝ ↦
      (‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖ ^ 2 +
        (x 5 - x 1) ^ 2 - (x 5 - x 4) ^ 2) /
        (2 * ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖))
      (Set.Icc (-1 : ℝ) 0) :=
    (((hcont_d.pow 2).add continuousOn_const).sub continuousOn_const).div
      (continuousOn_const.mul hcont_d) (fun c hc ↦ mul_ne_zero two_ne_zero (hd_pos c hc).ne')
  have hcont_h : ContinuousOn (fun c : ℝ ↦ Real.sqrt ((x 5 - x 1) ^ 2 -
      ((‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖ ^ 2 +
        (x 5 - x 1) ^ 2 - (x 5 - x 4) ^ 2) /
        (2 * ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖)) ^ 2))
      (Set.Icc (-1 : ℝ) 0) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (hcont_u.pow 2))
  have hcont_e : ContinuousOn (fun c : ℝ ↦
      (1 / ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖) •
        ((!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c))
      (Set.Icc (-1 : ℝ) 0) :=
    (continuousOn_const.div hcont_d (fun c hc ↦ (hd_pos c hc).ne')).smul hcont_v
  have hcont_e0 : ContinuousOn (fun c : ℝ ↦
      ((1 / ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖) •
        ((!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c)) 0)
      (Set.Icc (-1 : ℝ) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hcont_e
  have hcont_e1 : ContinuousOn (fun c : ℝ ↦
      ((1 / ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖) •
        ((!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c)) 1)
      (Set.Icc (-1 : ℝ) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hcont_e
  have hcont_ep : ContinuousOn (fun c : ℝ ↦
      (!₂[-((1 / ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖) •
          ((!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c)) 1,
        ((1 / ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖) •
          ((!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c)) 0] :
        EuclideanSpace ℝ (Fin 2))) (Set.Icc (-1 : ℝ) 0) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn <| continuousOn_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hcont_e1.neg
    · exact hcont_e0
  have hcont_q5 : ContinuousOn (fun c : ℝ ↦ prismFlexFourBarQ5 x c) (Set.Icc (-1 : ℝ) 0) :=
    (hcont_q1.add (hcont_u.smul hcont_e)).sub (hcont_h.smul hcont_ep)
  dsimp only [prismFlexPlanar]
  exact ((continuousOn_const (c := 1 - (x 3 - x 1) / (x 5 - x 1))).smul hcont_q1).add
    ((continuousOn_const (c := (x 3 - x 1) / (x 5 - x 1))).smul hcont_q5)

private lemma prismFlex_edge23_zero_lt {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) :
    ‖prismFlexPlanar x 0 3 - prismFlexPlanar x 0 2‖ < x 3 - x 2 := by
  obtain ⟨_, _, _, hr1, hx2, _, hd04, hL, hr5, h13_b, hx32⟩ := prism_ball_bounds hx
  have h0_val : prismFlexOrigin 0 = 0 := by simp [prismFlexOrigin]
  have hx0_lo : -(1 / 100 : ℝ) < x 0 := by
    have h := (abs_lt.mp (hx 0)).1
    linarith [h, h0_val]
  have hx0_hi : x 0 < 1 / 100 := by
    have h := (abs_lt.mp (hx 0)).2
    linarith [h, h0_val]
  have hx2_lo : 199 / 100 < x 2 := (abs_lt.mp (hx 2)).1 |> fun h ↦ by
    change -(1 / 100) < x 2 - 2 at h; linarith
  have hx2_hi : x 2 < 201 / 100 := (abs_lt.mp (hx 2)).2 |> fun h ↦ by
    change x 2 - 2 < 1 / 100 at h; linarith
  have hc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  obtain ⟨hd_lo, hd_hi, hd4, _, _, _, hnn⟩ := prismFlex_d_bounds hx hc
  set q₁ := prismFlexFourBarQ1 x 0
  set v : EuclideanSpace ℝ (Fin 2) := !₂[x 4, 0] - q₁
  set d := ‖v‖
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set L := x 5 - x 1
  set r₅ := x 5 - x 4
  set u := (d ^ 2 + L ^ 2 - r₅ ^ 2) / (2 * d)
  set h := Real.sqrt (L ^ 2 - u ^ 2)
  set lam := (x 3 - x 1) / L
  have hq1_0 : q₁ 0 = x 0 := by simp [q₁, prismFlexFourBarQ1]
  have hq1_1 : q₁ 1 = x 1 - x 0 := by simp [q₁, prismFlexFourBarQ1]
  have hv_0 : v 0 = x 4 - x 0 := by simp [v, hq1_0]
  have hv_1 : v 1 = -(x 1 - x 0) := by simp [v, hq1_1]
  have hd_sq_eq : d ^ 2 = (x 4 - x 0) ^ 2 + (x 1 - x 0) ^ 2 := by
    simpa [d, v, q₁] using prismFlex_norm_q4_q1_sq (x := x) hc
  have hd_lo' : 163 / 10 < d ^ 2 := by nlinarith only [hd_sq_eq, hd04.1, hr1.1]
  have hd_hi' : d ^ 2 < 167 / 10 := by nlinarith only [hd_sq_eq, hd04.1, hd04.2, hr1.1, hr1.2]
  have hLr5_lo : 192 / 10 < L ^ 2 - r₅ ^ 2 := by nlinarith only [hL.1, hr5.1, hr5.2]
  have hLr5_hi : L ^ 2 - r₅ ^ 2 < 1975 / 100 := by nlinarith only [hL.1, hL.2, hr5.1]
  have hud_lo : 107 / 100 < u / d := by
    have hud_eq : u / d = 1 / 2 + (L ^ 2 - r₅ ^ 2) / (2 * d ^ 2) := by
      dsimp [u]; field_simp [hd_ne]; ring
    rw [hud_eq]
    have hdiv : 57 / 100 < (L ^ 2 - r₅ ^ 2) / (2 * d ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hLr5_lo, hd_hi']
    linarith
  have hud_hi : u / d < 111 / 100 := by
    have hud_eq : u / d = 1 / 2 + (L ^ 2 - r₅ ^ 2) / (2 * d ^ 2) := by
      dsimp [u]; field_simp [hd_ne]; ring
    rw [hud_eq]
    have hdiv : (L ^ 2 - r₅ ^ 2) / (2 * d ^ 2) < 61 / 100 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hLr5_hi, hd_lo']
    linarith
  have hhd_sq_lo : 1 / 100 < (h / d) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hnn, sub_div, show u ^ 2 / d ^ 2 = (u / d) ^ 2 by ring]
    have hLd : 125 / 100 < L ^ 2 / d ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hL.1, hd_hi']
    nlinarith only [hLd, hud_lo, hud_hi]
  have hhd_sq_hi : (h / d) ^ 2 < 17 / 100 := by
    rw [div_pow, Real.sq_sqrt hnn, sub_div, show u ^ 2 / d ^ 2 = (u / d) ^ 2 by ring]
    have hLd : L ^ 2 / d ^ 2 < 131 / 100 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hL.1, hL.2, hd_lo']
    nlinarith only [hLd, hud_lo, hud_hi]
  have hhd_pos : 0 ≤ h / d := div_nonneg (Real.sqrt_nonneg _) hd_pos.le
  have hhd_lo : 1 / 10 < h / d := by nlinarith only [hhd_sq_lo, hhd_pos]
  have hhd_hi : h / d < 42 / 100 := by nlinarith only [hhd_sq_hi, hhd_pos]
  have hlam_lo : 428 / 1000 < lam := by
    dsimp [lam]; rw [lt_div_iff₀ (by linarith [hL.1])]; nlinarith only [h13_b.1, hL.2]
  have hlam_hi : lam < 442 / 1000 := by
    dsimp [lam]; rw [div_lt_iff₀ (by linarith [hL.1])]; nlinarith only [h13_b.2, hL.1]
  have hx3_eq : (prismFlexPlanar x 0 3) 0 - (prismFlexPlanar x 0 2) 0 =
      (x 0 - x 2) + lam * ((u / d) * (x 4 - x 0) - (h / d) * (x 1 - x 0)) := by
    simp only [prismFlexPlanar, prismFlexFourBarQ5, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (1 - lam) * q₁ 0 + lam * (q₁ 0 + u * ((1 / d) * v 0) -
        h * -((1 / d) * v 1)) - x 2 = _
    rw [hq1_0, hv_0, hv_1]
    ring
  have hy3_eq : (prismFlexPlanar x 0 3) 1 - (prismFlexPlanar x 0 2) 1 =
      (x 1 - x 0) + lam * (-(u / d) * (x 1 - x 0) - (h / d) * (x 4 - x 0)) := by
    simp only [prismFlexPlanar, prismFlexFourBarQ5, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (1 - lam) * q₁ 1 + lam * (q₁ 1 + u * ((1 / d) * v 1) -
        h * ((1 / d) * v 0)) - 0 = _
    rw [hq1_1, hv_0, hv_1]
    ring
  have hlam_pos : 0 < lam := by linarith [hlam_lo]
  have hx3_abs : |((prismFlexPlanar x 0 3) 0 - (prismFlexPlanar x 0 2) 0)| < 38 / 100 := by
    rw [hx3_eq]
    have hprod_lo : 395 / 100 < (u / d) * (x 4 - x 0) - (h / d) * (x 1 - x 0) := by
      nlinarith only [hud_lo, hd04.1, hhd_hi, hhd_pos, hr1.2, hr1.1]
    have hprod_hi : (u / d) * (x 4 - x 0) - (h / d) * (x 1 - x 0) < 440 / 100 := by
      nlinarith only [hud_lo, hud_hi, hd04.1, hd04.2, hhd_lo, hr1.1]
    rw [abs_lt]
    constructor
    · nlinarith only [hx0_lo, hx2_hi, hlam_lo, hprod_lo]
    · nlinarith only [hx0_hi, hx2_lo, hlam_lo, hlam_hi, hprod_lo, hprod_hi]
  have hy3_abs : |((prismFlexPlanar x 0 3) 1 - (prismFlexPlanar x 0 2) 1)| < 45 / 100 := by
    rw [hy3_eq]
    have hprod_lo : -250 / 100 < -(u / d) * (x 1 - x 0) - (h / d) * (x 4 - x 0) := by
      nlinarith only [hud_lo, hud_hi, hr1.2, hr1.1, hhd_hi, hhd_pos, hd04.2, hd04.1]
    have hprod_hi : -(u / d) * (x 1 - x 0) - (h / d) * (x 4 - x 0) < -110 / 100 := by
      nlinarith only [hud_lo, hr1.1, hhd_lo, hd04.1]
    rw [abs_lt]
    constructor
    · nlinarith only [hr1.1, hlam_hi, hlam_pos, hprod_lo]
    · nlinarith only [hr1.2, hlam_lo, hprod_hi]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith [hx32.1]), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, PiLp.sub_apply]
  have hsqx : |((prismFlexPlanar x 0 3) 0 - (prismFlexPlanar x 0 2) 0)| ^ 2 < (38 / 100) ^ 2 := by
    nlinarith only [hx3_abs, abs_nonneg ((prismFlexPlanar x 0 3) 0 - (prismFlexPlanar x 0 2) 0)]
  have hsqy : |((prismFlexPlanar x 0 3) 1 - (prismFlexPlanar x 0 2) 1)| ^ 2 < (45 / 100) ^ 2 := by
    nlinarith only [hy3_abs, abs_nonneg ((prismFlexPlanar x 0 3) 1 - (prismFlexPlanar x 0 2) 1)]
  nlinarith only [hsqx, hsqy, hx32.1]

private lemma prismFlex_edge23_neg1_gt {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) :
    x 3 - x 2 < ‖prismFlexPlanar x (-1) 3 - prismFlexPlanar x (-1) 2‖ := by
  obtain ⟨_, _, _, hr1, _, _, hd04, hL, hr5, h13_b, hx32⟩ := prism_ball_bounds hx
  have h0_val : prismFlexOrigin 0 = 0 := by simp [prismFlexOrigin]
  have hx0_hi : x 0 < 1 / 100 := by
    have h := (abs_lt.mp (hx 0)).2
    linarith [h, h0_val]
  have hx2_lo : 199 / 100 < x 2 := (abs_lt.mp (hx 2)).1 |> fun h ↦ by
    change -(1 / 100) < x 2 - 2 at h; linarith
  have hc : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
  set q₁ := prismFlexFourBarQ1 x (-1)
  set v : EuclideanSpace ℝ (Fin 2) := !₂[x 4, 0] - q₁
  set d := ‖v‖
  set L := x 5 - x 1
  set r₅ := x 5 - x 4
  set u := (d ^ 2 + L ^ 2 - r₅ ^ 2) / (2 * d)
  set h := Real.sqrt (L ^ 2 - u ^ 2)
  set lam := (x 3 - x 1) / L
  have hq1_0 : q₁ 0 = x 0 - (x 1 - x 0) := by simp [q₁, prismFlexFourBarQ1]; ring
  have hq1_1 : q₁ 1 = 0 := by simp [q₁, prismFlexFourBarQ1]
  have hv_0 : v 0 = (x 4 - x 0) + (x 1 - x 0) := by simp [v, hq1_0]; ring
  have hv_1 : v 1 = 0 := by simp [v, hq1_1]
  have hd_eq : d = (x 4 - x 0) + (x 1 - x 0) := by
    have hsq : d ^ 2 = ((x 4 - x 0) + (x 1 - x 0)) ^ 2 := by
      rw [prismFlex_norm_q4_q1_sq (x := x) hc]
      ring
    nlinarith only [hsq, norm_nonneg v, hd04.1, hr1.1]
  have hd_lo : 466 / 100 < d := by linarith
  have hd_hi : d < 474 / 100 := by linarith
  have hd_ne : d ≠ 0 := by linarith
  have hu_pos : 0 < u := by
    dsimp [u]
    refine div_pos ?_ (by linarith)
    nlinarith only [hd_lo, hL.1, hr5.1, hr5.2]
  have hu_hi : u < 449 / 100 := by
    have hu_eq : u = d / 2 + (L ^ 2 - r₅ ^ 2) / (2 * d) := by
      dsimp [u]; field_simp [hd_ne]; ring
    have hdiv : (L ^ 2 - r₅ ^ 2) / (2 * d) < 212 / 100 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith only [hd_lo, hL.1, hL.2, hr5.1]
    linarith
  have hh_lo : 9 / 10 < h := by
    have hh_sq : (9 / 10 : ℝ) ^ 2 < L ^ 2 - u ^ 2 := by
      nlinarith only [hL.1, hu_pos, hu_hi]
    exact (Real.lt_sqrt (by positivity)).mpr hh_sq
  have hlam_lo : 428 / 1000 < lam := by
    dsimp [lam]; rw [lt_div_iff₀ (by linarith [hL.1])]; nlinarith only [h13_b.1, hL.2]
  have hlam_pos : 0 < lam := by linarith
  have hlam_hi : lam < 442 / 1000 := by
    dsimp [lam]; rw [div_lt_iff₀ (by linarith [hL.1])]; nlinarith only [h13_b.2, hL.1]
  have hx3_eq : (prismFlexPlanar x (-1) 3) 0 - (prismFlexPlanar x (-1) 2) 0 =
      (x 0 - (x 1 - x 0) - x 2) + lam * u := by
    simp only [prismFlexPlanar, prismFlexFourBarQ5, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (1 - lam) * q₁ 0 + lam * (q₁ 0 + u * ((1 / d) * v 0) -
        h * -((1 / d) * v 1)) - x 2 = _
    rw [hq1_0, hv_0, hv_1, hd_eq]
    have hne : (x 4 - x 0) + (x 1 - x 0) ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hy3_eq : (prismFlexPlanar x (-1) 3) 1 - (prismFlexPlanar x (-1) 2) 1 = -(lam * h) := by
    simp only [prismFlexPlanar, prismFlexFourBarQ5, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (1 - lam) * q₁ 1 + lam * (q₁ 1 + u * ((1 / d) * v 1) -
        h * ((1 / d) * v 0)) - 0 = _
    rw [hq1_1, hv_0, hv_1, hd_eq]
    have hne : (x 4 - x 0) + (x 1 - x 0) ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hx_lt : (prismFlexPlanar x (-1) 3) 0 - (prismFlexPlanar x (-1) 2) 0 < -(66 / 100) := by
    rw [hx3_eq]
    nlinarith only [hx0_hi, hr1.1, hx2_lo, hlam_pos, hlam_hi, hu_pos, hu_hi]
  have hy_lt : (prismFlexPlanar x (-1) 3) 1 - (prismFlexPlanar x (-1) 2) 1 < -(38 / 100) := by
    rw [hy3_eq]
    nlinarith only [hlam_lo, hh_lo]
  rw [← sq_lt_sq₀ (by linarith [hx32.1]) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, PiLp.sub_apply]
  have hsqx : (66 / 100 : ℝ) ^ 2 <
      |((prismFlexPlanar x (-1) 3) 0 - (prismFlexPlanar x (-1) 2) 0)| ^ 2 := by
    have hneg : 66 / 100 < -((prismFlexPlanar x (-1) 3) 0 - (prismFlexPlanar x (-1) 2) 0) := by
      linarith
    have habs : 66 / 100 < |((prismFlexPlanar x (-1) 3) 0 - (prismFlexPlanar x (-1) 2) 0)| :=
      lt_of_lt_of_le hneg (neg_le_abs _)
    nlinarith only [habs]
  have hsqy : (38 / 100 : ℝ) ^ 2 <
      |((prismFlexPlanar x (-1) 3) 1 - (prismFlexPlanar x (-1) 2) 1)| ^ 2 := by
    have hneg : 38 / 100 < -((prismFlexPlanar x (-1) 3) 1 - (prismFlexPlanar x (-1) 2) 1) := by
      linarith
    have habs : 38 / 100 < |((prismFlexPlanar x (-1) 3) 1 - (prismFlexPlanar x (-1) 2) 1)| :=
      lt_of_lt_of_le hneg (neg_le_abs _)
    nlinarith only [habs]
  nlinarith only [hsqx, hsqy, hx32.1, hx32.2]

private lemma prismFlex_not_congruent {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 0) :
    ¬ AreFrameworkCongruent (lineConfig x) (prismFlexPlanar x c) := by
  intro hcong
  have h14 := congrArg (· ^ 2) (hcong 1 4)
  have hl : ‖lineConfig x 1 - lineConfig x 4‖ ^ 2 = (x 4 - x 1) ^ 2 := by
    rw [norm_lineConfig_sub, sq_abs]; ring
  have hr : ‖prismFlexPlanar x c 1 - prismFlexPlanar x c 4‖ ^ 2 =
      ‖(!₂[x 4, 0] : EuclideanSpace ℝ (Fin 2)) - prismFlexFourBarQ1 x c‖ ^ 2 := by
    rw [norm_sub_rev (prismFlexPlanar x c 1) (prismFlexPlanar x c 4)]
    rfl
  rw [hl, hr] at h14
  obtain ⟨_, _, _, hr1, _, _, hd04, _, _, _, _⟩ := prism_ball_bounds hx
  obtain ⟨hd_lo, _, _, _, _, _, _⟩ := prismFlex_d_bounds hx hc
  have h41_lo : 326 / 100 < x 4 - x 1 := by linarith [hd04.1, hr1.2]
  have h41_hi : x 4 - x 1 < 334 / 100 := by linarith [hd04.2, hr1.1]
  have hx41 : (x 4 - x 1) ^ 2 < 12 := by nlinarith only [h41_lo, h41_hi]
  linarith

/-- Every configuration `lineConfig x` with `x` in the open ball of radius `1 / 100` around
`prismFlexOrigin` admits an equivalent, non-congruent realization in $\mathbb{R}^2$, and is
therefore neither globally rigid in $\mathbb{R}^2$ nor universally rigid. -/
theorem exists_planar_flex_prism_of_ball {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) :
    ∃ q : Fin 6 → EuclideanSpace ℝ (Fin 2),
      AreFrameworkEquivalent triangularPrism (lineConfig x) q ∧
      ¬ AreFrameworkCongruent (lineConfig x) q := by
  let f : ℝ → ℝ := fun c ↦ ‖prismFlexPlanar x c 3 - prismFlexPlanar x c 2‖
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 0) :=
    continuous_norm.comp_continuousOn ((continuousOn_prismFlexPlanar_3 hx).sub continuousOn_const)
  have hf_neg1 : x 3 - x 2 < f (-1) := prismFlex_edge23_neg1_gt hx
  have hf_zero : f 0 < x 3 - x 2 := prismFlex_edge23_zero_lt hx
  have hivt := intermediate_value_Icc' (a := (-1 : ℝ)) (b := 0) (by norm_num) hf_cont
  have hmem : x 3 - x 2 ∈ Set.Icc (f 0) (f (-1)) := ⟨hf_zero.le, hf_neg1.le⟩
  obtain ⟨c, hc, hc_eq⟩ := hivt hmem
  refine ⟨prismFlexPlanar x c, ?_, prismFlex_not_congruent hx hc⟩
  intro i j hij
  by_cases h23 : i = 2 ∧ j = 3
  · rcases h23 with ⟨rfl, rfl⟩
    obtain ⟨_, ⟨h21, h13⟩, _, _, _, _, _, _, _, _, _⟩ := prism_ball_bounds hx
    rw [norm_lineConfig_sub, abs_of_neg (by linarith), neg_sub, norm_sub_rev]
    exact hc_eq.symm
  · by_cases h32 : i = 3 ∧ j = 2
    · rcases h32 with ⟨rfl, rfl⟩
      obtain ⟨_, ⟨h21, h13⟩, _, _, _, _, _, _, _, _, _⟩ := prism_ball_bounds hx
      rw [norm_lineConfig_sub, abs_of_pos (by linarith)]
      exact hc_eq.symm
    · exact prismFlex_base_edges hx hc hij h23 h32

/-- Every configuration `lineConfig x` with `x` in the open ball of radius `1 / 100` around
`prismFlexOrigin` fails global rigidity in $\mathbb{R}^2$ (under embedding on the first coordinate
axis) and fails universal rigidity. -/
theorem not_isGloballyRigid_planar_prism_of_ball {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismFlexOrigin i| < 1 / 100) :
    ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) triangularPrism (lineConfig x) ∧
    ¬ IsGloballyRigid triangularPrism (fun i : Fin 6 ↦ (!₂[x i, 0] : EuclideanSpace ℝ (Fin 2))) ∧
    ¬ IsUniversallyRigid triangularPrism (lineConfig x) := by
  obtain ⟨q, heq, hnot⟩ := exists_planar_flex_prism_of_ball hx
  have h2norm : ∀ u v : Fin 6,
      ‖(!₂[x u, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[x v, 0]‖ =
        ‖lineConfig x u - lineConfig x v‖ := fun u v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [lineConfig_apply, sq_abs]
  have hnot_glob_in : ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) triangularPrism
      (lineConfig x) := fun hg ↦ hnot (hg q heq)
  have hnot_glob : ¬ IsGloballyRigid triangularPrism
      (fun i : Fin 6 ↦ (!₂[x i, 0] : EuclideanSpace ℝ (Fin 2))) := fun hg ↦
    hnot fun u v ↦ (h2norm u v).symm.trans (hg q (fun a b hab ↦ (h2norm a b).trans (heq hab)) u v)
  have hnot_ur : ¬ IsUniversallyRigid triangularPrism (lineConfig x) := fun hur ↦
    hnot_glob_in (hur 2)
  exact ⟨hnot_glob_in, hnot_glob, hnot_ur⟩

/-- Existence of a $\mathbb{Q}$-generic real-line realization of `triangularPrism` with
`HasAlternatingPrismOrder` (matching `prismFlexOrigin`'s line order) that is neither globally
rigid in $\mathbb{R}^2$ nor universally rigid. -/
theorem exists_isGenericConfig_not_isUniversallyRigid_prism :
    ∃ p : Fin 6 → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p ∧
      HasAlternatingPrismOrder p ∧
      SameLineOrder p (lineConfig prismFlexOrigin) ∧
      ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) triangularPrism p ∧
      ¬ IsUniversallyRigid triangularPrism p := by
  let p₀ := lineConfig prismFlexOrigin
  obtain ⟨p, hp_ball, hp_gen⟩ :=
    exists_isGenericConfig_mem_ball p₀ (by norm_num : (0 : ℝ) < 1 / 100)
  have hx : ∀ i : Fin 6, |p i 0 - prismFlexOrigin i| < 1 / 100 := fun i ↦ by
    have hi : dist (p i) (p₀ i) < 1 / 100 := (dist_pi_lt_iff (by norm_num)).mp hp_ball i
    rw [dist_eq_norm] at hi
    have hnorm : |p i 0 - prismFlexOrigin i| = ‖p i - p₀ i‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [p₀, lineConfig_apply, sq_abs]
    linarith
  have hp_eq : p = lineConfig (fun i ↦ p i 0) := by
    ext i k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rfl
  obtain ⟨⟨h01, h12⟩, ⟨h21, h13⟩, ⟨h34, h45⟩, _, _, _, _, _, _, _, _⟩ := prism_ball_bounds hx
  have hmono : HasAlternatingPrismOrder p := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl
    · change p 0 0 < p 1 0; linarith
    · change p 1 0 < p 2 0; linarith
    · change p 2 0 < p 3 0; linarith
    · change p 3 0 < p 4 0; linarith
    · change p 4 0 < p 5 0; linarith
  have hord : SameLineOrder p p₀ := SameLineOrder.of_strictMono hmono prismFlexOrigin_strictMono
  obtain ⟨hnot_glob, _, hnot_ur⟩ := not_isGloballyRigid_planar_prism_of_ball hx
  rw [← hp_eq] at hnot_glob hnot_ur
  exact ⟨p, hp_gen, hmono, hord, hnot_glob, hnot_ur⟩

end PrismFlex

/-! ### Infinite Chain Extension of the Flexible Example -/

section ChainFlex

private noncomputable def extendPlanarChainAux (x : ℕ → ℝ) (q₀ : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => q₀ 0
  | 1 => q₀ 1
  | 2 => q₀ 2
  | 3 => q₀ 3
  | 4 => q₀ 4
  | 5 => q₀ 5
  | n + 6 =>
      let q4 := extendPlanarChainAux x q₀ (n + 4)
      let q5 := extendPlanarChainAux x q₀ (n + 5)
      let lam := (x (n + 6) - x (n + 4)) / (x (n + 5) - x (n + 4))
      (1 - lam) • q4 + lam • q5

private lemma extendPlanarChainAux_lt6 (x : ℕ → ℝ) (q₀ : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (i : Fin 6) : extendPlanarChainAux x q₀ i.val = q₀ i := by
  fin_cases i <;> rfl

private lemma extendPlanarChain_step_norms {x : ℕ → ℝ} {q₀ : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ m : ℕ, x m < x (m + 1)) (h45 : ‖q₀ 4 - q₀ 5‖ = |x 4 - x 5|) (m : ℕ) :
    ‖extendPlanarChainAux x q₀ (m + 4) - extendPlanarChainAux x q₀ (m + 5)‖ =
        |x (m + 4) - x (m + 5)| ∧
    ‖extendPlanarChainAux x q₀ (m + 6) - extendPlanarChainAux x q₀ (m + 4)‖ =
        |x (m + 6) - x (m + 4)| ∧
    ‖extendPlanarChainAux x q₀ (m + 6) - extendPlanarChainAux x q₀ (m + 5)‖ =
        |x (m + 6) - x (m + 5)| := by
  induction m with
  | zero =>
    have h45_0 : ‖extendPlanarChainAux x q₀ 4 - extendPlanarChainAux x q₀ 5‖ = |x 4 - x 5| := h45
    have h45_pos : 0 < x 5 - x 4 := sub_pos.mpr (hx 4)
    have h56_pos : 0 < x 6 - x 5 := sub_pos.mpr (hx 5)
    have h46_pos : 0 < x 6 - x 4 := by linarith
    set lam := (x 6 - x 4) / (x 5 - x 4)
    have hlam_pos : 0 ≤ lam := div_nonneg h46_pos.le h45_pos.le
    have hlam1_pos : 0 ≤ lam - 1 := sub_nonneg.mpr ((one_le_div h45_pos).mpr (by linarith))
    have hd64 : extendPlanarChainAux x q₀ 6 - extendPlanarChainAux x q₀ 4 =
        lam • (extendPlanarChainAux x q₀ 5 - extendPlanarChainAux x q₀ 4) := by
      simp only [extendPlanarChainAux]
      ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hd65 : extendPlanarChainAux x q₀ 6 - extendPlanarChainAux x q₀ 5 =
        (lam - 1) • (extendPlanarChainAux x q₀ 5 - extendPlanarChainAux x q₀ 4) := by
      simp only [extendPlanarChainAux]
      ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h54 : ‖extendPlanarChainAux x q₀ 5 - extendPlanarChainAux x q₀ 4‖ = x 5 - x 4 := by
      rw [norm_sub_rev, h45_0, abs_of_neg (by linarith), neg_sub]
    refine ⟨h45_0, ?_, ?_⟩
    · rw [hd64, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_pos, h54, abs_of_pos h46_pos]
      dsimp [lam]; field_simp [h45_pos.ne']
    · rw [hd65, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam1_pos, h54, abs_of_pos h56_pos]
      dsimp [lam]; field_simp [h45_pos.ne']; ring
  | succ m ih =>
    have hbase : ‖extendPlanarChainAux x q₀ (m + 1 + 4) -
        extendPlanarChainAux x q₀ (m + 1 + 5)‖ = |x (m + 1 + 4) - x (m + 1 + 5)| := by
      rw [norm_sub_rev (extendPlanarChainAux x q₀ (m + 1 + 4)) _, abs_sub_comm (x (m + 1 + 4)) _]
      simpa [Nat.add_assoc] using ih.2.2
    have h45_pos : 0 < x (m + 1 + 5) - x (m + 1 + 4) := by
      simpa [Nat.add_assoc] using sub_pos.mpr (hx (m + 5))
    have h56_pos : 0 < x (m + 1 + 6) - x (m + 1 + 5) := by
      simpa [Nat.add_assoc] using sub_pos.mpr (hx (m + 6))
    have h46_pos : 0 < x (m + 1 + 6) - x (m + 1 + 4) := by linarith
    set lam := (x (m + 1 + 6) - x (m + 1 + 4)) / (x (m + 1 + 5) - x (m + 1 + 4))
    have hlam_pos : 0 ≤ lam := div_nonneg h46_pos.le h45_pos.le
    have hlam1_pos : 0 ≤ lam - 1 := sub_nonneg.mpr ((one_le_div h45_pos).mpr (by linarith))
    have hd64 : extendPlanarChainAux x q₀ (m + 1 + 6) - extendPlanarChainAux x q₀ (m + 1 + 4) =
        lam • (extendPlanarChainAux x q₀ (m + 1 + 5) - extendPlanarChainAux x q₀ (m + 1 + 4)) := by
      simp only [extendPlanarChainAux]
      ext k
      simp only [Nat.add_assoc, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hd65 : extendPlanarChainAux x q₀ (m + 1 + 6) - extendPlanarChainAux x q₀ (m + 1 + 5) =
        (lam - 1) •
          (extendPlanarChainAux x q₀ (m + 1 + 5) - extendPlanarChainAux x q₀ (m + 1 + 4)) := by
      simp only [extendPlanarChainAux]
      ext k
      simp only [Nat.add_assoc, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h54 : ‖extendPlanarChainAux x q₀ (m + 1 + 5) -
        extendPlanarChainAux x q₀ (m + 1 + 4)‖ = x (m + 1 + 5) - x (m + 1 + 4) := by
      rw [norm_sub_rev, hbase, abs_of_neg (by linarith), neg_sub]
    refine ⟨hbase, ?_, ?_⟩
    · rw [hd64, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_pos, h54, abs_of_pos h46_pos]
      dsimp [lam]; field_simp [h45_pos.ne']
    · rw [hd65, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam1_pos, h54, abs_of_pos h56_pos]
      dsimp [lam]; field_simp [h45_pos.ne']; ring

/-- Any chain-ordered line configuration `lineConfig x` on `prismChainGraph k` whose base prism
restriction `x ∘ Fin.castAdd k` lies in the `1 / 100`-ball around `prismFlexOrigin` admits an
equivalent, non-congruent realization in $\mathbb{R}^2$, and thus fails global rigidity in
$\mathbb{R}^2$ and universal rigidity. -/
theorem not_isGloballyRigid_planar_prismChainGraph_of_ball {k : ℕ} {x : Fin (6 + k) → ℝ}
    (hx_ball : ∀ i : Fin 6, |x (Fin.castAdd k i) - prismFlexOrigin i| < 1 / 100)
    (hx_mono : StrictMono x) :
    ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) (prismChainGraph k) (lineConfig x) ∧
    ¬ IsUniversallyRigid (prismChainGraph k) (lineConfig x) := by
  obtain ⟨q₀, heq₀, hnot₀⟩ := exists_planar_flex_prism_of_ball hx_ball
  let xNat : ℕ → ℝ := fun n ↦
    if hn : n < 6 + k then x ⟨n, hn⟩ else x ⟨5 + k, by omega⟩ + (n - (5 + k) : ℝ)
  have hxNat_val : ∀ (n : ℕ) (hn : n < 6 + k), xNat n = x ⟨n, hn⟩ := fun n hn ↦ by
    simp [xNat, hn]
  have hxNat_mono : ∀ m : ℕ, xNat m < xNat (m + 1) := fun m ↦ by
    by_cases hm1 : m + 1 < 6 + k
    · have hm : m < 6 + k := by omega
      rw [hxNat_val m hm, hxNat_val (m + 1) hm1]
      exact hx_mono (by simp [Fin.lt_def])
    · by_cases hm : m < 6 + k
      · have hm_eq : m = 5 + k := by omega
        subst hm_eq
        rw [hxNat_val (5 + k) hm]
        have hnot_lt : ¬ ((5 + k) + 1 < 6 + k) := by omega
        simp only [xNat, hnot_lt, ↓reduceDIte]
        push_cast
        linarith
      · have hnot1 : ¬ (m + 1 < 6 + k) := hm1
        simp only [xNat, hm, hnot1, ↓reduceDIte]
        push_cast
        linarith
  have h45_base : ‖q₀ 4 - q₀ 5‖ = |xNat 4 - xNat 5| := by
    have hadj45 : triangularPrism.Adj 4 5 := by decide
    have hlen := (heq₀ hadj45).symm
    rw [norm_lineConfig_sub] at hlen
    rw [hxNat_val 4 (by omega), hxNat_val 5 (by omega)]
    exact hlen
  let q : Fin (6 + k) → EuclideanSpace ℝ (Fin 2) := fun u ↦ extendPlanarChainAux xNat q₀ u.val
  have hstep := fun m ↦ extendPlanarChain_step_norms hxNat_mono h45_base m
  have heq_le : ∀ {u v : Fin (6 + k)}, (prismChainGraph k).Adj u v → u.val ≤ v.val →
      ‖lineConfig x u - lineConfig x v‖ = ‖q u - q v‖ := by
    intro u v huv hle
    rw [prismChainGraph_adj_iff] at huv
    rcases huv with ⟨hu, hv, hadj⟩ | ⟨hmax, hmin⟩
    · have h0 := heq₀ hadj
      rw [norm_lineConfig_sub] at h0
      rw [norm_lineConfig_sub]
      have hu_eq : extendPlanarChainAux xNat q₀ u.val = q₀ ⟨u.val, hu⟩ := by
        simpa using extendPlanarChainAux_lt6 xNat q₀ ⟨u.val, hu⟩
      have hv_eq : extendPlanarChainAux xNat q₀ v.val = q₀ ⟨v.val, hv⟩ := by
        simpa using extendPlanarChainAux_lt6 xNat q₀ ⟨v.val, hv⟩
      change |x u - x v| = ‖extendPlanarChainAux xNat q₀ u.val - extendPlanarChainAux xNat q₀ v.val‖
      rw [hu_eq, hv_eq]
      exact h0
    · have hmax_eq : max u.val v.val = v.val := max_eq_right hle
      have hmin_eq : min u.val v.val = u.val := min_eq_left hle
      rw [hmax_eq] at hmax hmin
      rw [hmin_eq] at hmin
      obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, v.val = m + 6 := ⟨v.val - 6, by omega⟩
      rcases hmin with hu_eq | hu_eq
      · have hu_m : u.val = m + 4 := by omega
        have hlen := (hstep m).2.1
        rw [← hm_eq, ← hu_m, hxNat_val v.val v.isLt, hxNat_val u.val u.isLt] at hlen
        have hfin_u : (⟨u.val, u.isLt⟩ : Fin (6 + k)) = u := Fin.ext rfl
        have hfin_v : (⟨v.val, v.isLt⟩ : Fin (6 + k)) = v := Fin.ext rfl
        rw [hfin_u, hfin_v, ← norm_lineConfig_sub] at hlen
        simpa [q, norm_sub_rev] using hlen.symm
      · have hu_m : u.val = m + 5 := by omega
        have hlen := (hstep m).2.2
        rw [← hm_eq, ← hu_m, hxNat_val v.val v.isLt, hxNat_val u.val u.isLt] at hlen
        have hfin_u : (⟨u.val, u.isLt⟩ : Fin (6 + k)) = u := Fin.ext rfl
        have hfin_v : (⟨v.val, v.isLt⟩ : Fin (6 + k)) = v := Fin.ext rfl
        rw [hfin_u, hfin_v, ← norm_lineConfig_sub] at hlen
        simpa [q, norm_sub_rev] using hlen.symm
  have heq : AreFrameworkEquivalent (prismChainGraph k) (lineConfig x) q := by
    intro u v huv
    rcases le_total u.val v.val with hle | hle
    · exact heq_le huv hle
    · rw [norm_sub_rev (lineConfig x u) (lineConfig x v), norm_sub_rev (q u) (q v)]
      exact heq_le huv.symm hle
  have hnot : ¬ AreFrameworkCongruent (lineConfig x) q := by
    intro hcong
    apply hnot₀
    intro i j
    have hij := hcong (Fin.castAdd k i) (Fin.castAdd k j)
    rw [norm_lineConfig_sub] at hij ⊢
    simpa [q, extendPlanarChainAux_lt6, Fin.val_castAdd] using hij
  have hnot_glob : ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) (prismChainGraph k)
      (lineConfig x) := fun hg ↦ hnot (hg q heq)
  exact ⟨hnot_glob, fun hur ↦ hnot_glob (hur 2)⟩

/-- For every $k \in \mathbb{N}$, there exists a $\mathbb{Q}$-generic configuration
`p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1)` satisfying `HasChainOrder p` such that
`(prismChainGraph k, p)` fails global rigidity in $\mathbb{R}^2$ and universal rigidity. -/
theorem exists_isGenericConfig_not_isUniversallyRigid_prismChainGraph (k : ℕ) :
    ∃ p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p ∧
      HasChainOrder p ∧
      ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) (prismChainGraph k) p ∧
      ¬ IsUniversallyRigid (prismChainGraph k) p := by
  let x₀ : Fin (6 + k) → ℝ := fun u ↦
    if hu : u.val < 6 then prismFlexOrigin ⟨u.val, hu⟩ else (u.val : ℝ)
  let p₀ := lineConfig x₀
  obtain ⟨p, hp_ball, hp_gen⟩ :=
    exists_isGenericConfig_mem_ball p₀ (by norm_num : (0 : ℝ) < 1 / 100)
  have hdist : ∀ u : Fin (6 + k), |p u 0 - x₀ u| < 1 / 100 := fun u ↦ by
    have hu : dist (p u) (p₀ u) < 1 / 100 := (dist_pi_lt_iff (by norm_num)).mp hp_ball u
    rw [dist_eq_norm] at hu
    have hnorm : |p u 0 - x₀ u| = ‖p u - p₀ u‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [p₀, lineConfig_apply, sq_abs]
    linarith
  have hx_ball : ∀ i : Fin 6, |p (Fin.castAdd k i) 0 - prismFlexOrigin i| < 1 / 100 := fun i ↦ by
    have hxi : x₀ (Fin.castAdd k i) = prismFlexOrigin i := by
      simp [x₀, i.isLt]
    simpa [hxi] using hdist (Fin.castAdd k i)
  have hx_step : ∀ m : ℕ, (hm : m + 1 < 6 + k) →
      p ⟨m, by omega⟩ 0 < p ⟨m + 1, hm⟩ 0 := fun m hm ↦ by
    have hgap : (4 / 10 : ℝ) ≤ x₀ ⟨m + 1, hm⟩ - x₀ ⟨m, by omega⟩ := by
      by_cases hm5 : m + 1 < 6
      · simp only [x₀, hm5, ↓reduceDIte, show m < 6 by omega]
        have hm_lt5 : m < 5 := by omega
        interval_cases m <;> simp [prismFlexOrigin] <;> norm_num
      · by_cases hm0 : m < 6
        · have hm_eq : m = 5 := by omega
          subst hm_eq
          simp only [x₀, show (5 : ℕ) < 6 by omega, show ¬ ((5 + 1 : ℕ) < 6) by omega,
            ↓reduceDIte, prismFlexOrigin]
          norm_num
        · simp only [x₀, hm5, hm0, ↓reduceDIte]
          push_cast
          norm_num
    have hdm := abs_lt.mp (hdist ⟨m, by omega⟩)
    have hdm1 := abs_lt.mp (hdist ⟨m + 1, hm⟩)
    linarith
  have hmono : HasChainOrder p := by
    rw [hasChainOrder_iff]
    intro a b hab
    have hdiff : ∀ d : ℕ, ∀ i j : Fin (6 + k), j.val = i.val + (d + 1) → p i 0 < p j 0 := by
      intro d
      induction d with
      | zero =>
        intro i j hij
        have hij' : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij
        rw [hij']
        exact hx_step i.val (by omega)
      | succ d ih =>
        intro i j hij
        let mid : Fin (6 + k) := ⟨i.val + (d + 1), by omega⟩
        have h1 : p i 0 < p mid 0 := ih i mid rfl
        have hmid : mid.val = i.val + (d + 1) := rfl
        have h2 : p mid 0 < p j 0 := by
          have hj' : j = ⟨mid.val + 1, by omega⟩ := Fin.ext (by omega)
          rw [hj']
          exact hx_step mid.val (by omega)
        exact lt_trans h1 h2
    exact hdiff (b.val - a.val - 1) a b (by change a.val < b.val at hab; omega)
  have hp_eq : p = lineConfig (fun u ↦ p u 0) := by
    ext u r
    obtain rfl : r = 0 := Subsingleton.elim r 0
    rfl
  obtain ⟨hnot_glob, hnot_ur⟩ := not_isGloballyRigid_planar_prismChainGraph_of_ball hx_ball hmono
  rw [← hp_eq] at hnot_glob hnot_ur
  exact ⟨p, hp_gen, hmono, hnot_glob, hnot_ur⟩

end ChainFlex

end Papers.arxiv_2104_01892
