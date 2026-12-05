/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04599.Applications

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minimax Spherical Designs: $S^2$ Latitude–Longitude Partition and Analytical Surface Integrals

Formalizes Example 1 (`QMC design for on the unit sphere $S^2$`, `journal_submission.tex:1172-1206`)
from Section 4.2 of `arXiv:2102.04599` under standard Lean axioms:

1. **Equal-Height / Equal-Longitude Partition on $S^2$ (`UnitSphere 3`)**:
   - Cylindrical-coordinate grid cells `latLonCell m a b` and flattened $m^2$-cell family
     `latLonGridPartition m : Fin (m * m) → Set (UnitSphere 3)` partitioning the $z$-coordinate
     `x 2 ∈ [-1, 1]` and longitude `θ ∈ [0, 2π]` into $m$ equal subintervals each.
   - Exact area-regularity `isAreaRegularSpherePartition_latLonGridPartition` for every $m \ge 1$,
     proved via Archimedes' hat-box pushforward (`MvPolynomial.map_inner_toSphere_fin_three`) and
     discrete $z$-axis rotational invariance.
2. **Sharp Chordal Diameter Analysis and Asymptotic Minimaxity**:
   - Exact polar-cap chordal lower bound `two_div_sqrt_le_euclidDiam_polar_cell`
     ($2 / \sqrt{m} \le \mathrm{diam}(R_{0,0})$ for all $m \ge 1$), refuting the literal
     diameter claim $4\pi n^{-1/2} = 4\pi / m$ for all $m \ge 40$
     (`four_pi_div_lt_euclidDiam_latLonGridPartition`).
   - True uniform diameter upper bound `euclidDiam_latLonGridPartition_le`
     ($\mathrm{diam}(R_k) \le (4 + 2\pi) / \sqrt{m} = (4 + 2\pi) (m^2)^{-1/4}$ for all
     $m \ge 1$) and resulting deterministic + probabilistic asymptotic minimaxity as $m \to \infty$
     (`tendsto_latLonGridPartition_asymptotic_minimax`).
3. **Analytical Surface Integrals on $S^2$ (`volume.toSphere`, surface area $4\pi$)**:
   - $f_1(x) = x_0^2$: `integral_toSphere_sq_firstCoord` proves
     $\int_{S^2} x_0^2\,d\sigma = 4\pi / 3$ and `integral_toSphere_sq_firstCoord_ne` refutes the
     typographical extra factor of $\pi$ ($4\pi^2 / 3$) in line 1191.
   - $f_2(x) = \|x - (1, 1, 1)\|^{-1}$: `integral_toSphere_inv_norm_sub_ones` proves
     $\int_{S^2} \|x - (1, 1, 1)\|^{-1}\,d\sigma = 4\pi / \sqrt{3}$ and
     `integral_toSphere_inv_norm_sub_ones_ne` refutes $4\pi^2 / \sqrt{3}$ in line 1192.
   - $f_3(x) = \exp(x_0 - x_1)$: `integral_toSphere_exp_sub` proves
     $\int_{S^2} \exp(x_0 - x_1)\,d\sigma = 2^{3/2} \pi \sinh(\sqrt{2})$, matching line 1193.

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`):
- Section 4.2, Example 1 (lines 1172–1187): `latLonCell`, `latLonGridPartition`,
  `isAreaRegularSpherePartition_latLonGridPartition`, `two_div_sqrt_le_euclidDiam_polar_cell`,
  `four_pi_div_lt_euclidDiam_latLonGridPartition`, `euclidDiam_latLonGridPartition_le`,
  `tendsto_latLonGridPartition_asymptotic_minimax`.
- Section 4.2, Example 1 analytical test integrals (lines 1189–1194): `onesVec3`,
  `integral_toSphere_sq_firstCoord`, `integral_toSphere_sq_firstCoord_ne`,
  `integral_toSphere_inv_norm_sub_ones`, `integral_toSphere_inv_norm_sub_ones_ne`,
  `integral_toSphere_exp_sub`.

## Formalization notes

1. Example 1 (line 1173) writes that partitioning both the $z$-axis and longitudes evenly gives
   cells of diameter $< 4\pi n^{-1/2}$; for $n = m^2$, the polar cap band $z \in [-1, -1 + 2/m]$
   has chordal diameter $\ge 2 / \sqrt{m} = 2 n^{-1/4}$, which exceeds $4\pi / m$ for $m \ge 40$
   (`four_pi_div_lt_euclidDiam_latLonGridPartition`), while still satisfying
   $O(m^{-1/2}) = O(n^{-1/4}) \to 0$ and hence yielding an asymptotically minimax design
   (`tendsto_latLonGridPartition_asymptotic_minimax`).
2. Example 1 (lines 1191–1192) prints an extraneous factor of $\pi$ in the first two surface
   integrals on $S^2$ ($4\pi^2 / 3$ and $4\pi^2 / \sqrt{3}$ instead of $4\pi / 3$ and
   $4\pi / \sqrt{3}$), while the third integral $2^{3/2} \pi \sinh(\sqrt{2})$ (line 1193) uses the
   standard unnormalized surface measure of total area $4\pi$ and holds verbatim. See
   `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MvPolynomial Topology

namespace Papers.arxiv_2102_04599

/-! ### 1. Equal-Height / Equal-Longitude Grid Partition of $S^2$ (`UnitSphere 3`) -/

private def cylMap (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
    Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]

private lemma continuous_cylMap : Continuous cylMap := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

private lemma cylMap_mem_sphere {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    cylMap (z, θ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [cylMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs]
  have hz_nn : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hsq : (Real.sqrt (1 - z ^ 2) * Real.cos θ) ^ 2 +
      (Real.sqrt (1 - z ^ 2) * Real.sin θ) ^ 2 + z ^ 2 = 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hz_nn]
    linear_combination (1 - z ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_one]

/-- Cell $(a, b)$ (`a, b : Fin m`) of the equal-$z$ / equal-longitude grid on `UnitSphere 3`
($S^2 \subset \mathbb{R}^3$), consisting of points parameterized by cylindrical height
$z \in [-1 + 2a/m, -1 + 2(a+1)/m]$ and longitude $\theta \in [2\pi b/m, 2\pi(b+1)/m]$. -/
def latLonCell (m : ℕ) (a b : Fin m) : Set (UnitSphere 3) :=
  { x : UnitSphere 3 |
    ∃ z ∈ Set.Icc (-1 + 2 * (a : ℝ) / (m : ℝ)) (-1 + 2 * ((a : ℝ) + 1) / (m : ℝ)),
    ∃ θ ∈ Set.Icc (2 * Real.pi * (b : ℝ) / (m : ℝ)) (2 * Real.pi * ((b : ℝ) + 1) / (m : ℝ)),
      x.1 = WithLp.toLp 2 ![Real.sqrt (1 - z ^ 2) * Real.cos θ,
        Real.sqrt (1 - z ^ 2) * Real.sin θ, z] }

/-- Definitional unfolding of `latLonCell`. -/
theorem latLonCell_def (m : ℕ) (a b : Fin m) :
    latLonCell m a b =
      { x : UnitSphere 3 |
        ∃ z ∈ Set.Icc (-1 + 2 * (a : ℝ) / (m : ℝ)) (-1 + 2 * ((a : ℝ) + 1) / (m : ℝ)),
        ∃ θ ∈ Set.Icc (2 * Real.pi * (b : ℝ) / (m : ℝ)) (2 * Real.pi * ((b : ℝ) + 1) / (m : ℝ)),
          x.1 = WithLp.toLp 2 ![Real.sqrt (1 - z ^ 2) * Real.cos θ,
            Real.sqrt (1 - z ^ 2) * Real.sin θ, z] } :=
  (rfl)

/-- Flattened $m^2$-cell equal-area latitude–longitude partition of `UnitSphere 3` ($S^2$),
indexed by `Fin (m * m)` via `finProdFinEquiv`. -/
def latLonGridPartition (m : ℕ) (k : Fin (m * m)) : Set (UnitSphere 3) :=
  let ab := finProdFinEquiv.symm k
  latLonCell m ab.1 ab.2

/-- Definitional unfolding of `latLonGridPartition`. -/
theorem latLonGridPartition_def (m : ℕ) (k : Fin (m * m)) :
    latLonGridPartition m k =
      latLonCell m (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  (rfl)

private lemma lat_endpoints {m : ℕ} (a : Fin m) :
    -1 ≤ -1 + 2 * (a : ℝ) / (m : ℝ) ∧
      -1 + 2 * (a : ℝ) / (m : ℝ) < -1 + 2 * ((a : ℝ) + 1) / (m : ℝ) ∧
      -1 + 2 * ((a : ℝ) + 1) / (m : ℝ) ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.one_le_of_lt a.2)
  have ha1 : (a : ℝ) + 1 ≤ m := by exact_mod_cast a.2
  refine ⟨by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * a) hm_pos.le], ?_, ?_⟩
  · linarith [div_lt_div_of_pos_right (by linarith : 2 * (a : ℝ) < 2 * ((a : ℝ) + 1)) hm_pos]
  · have hdiv : 2 * ((a : ℝ) + 1) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
    linarith

private lemma lon_endpoints {m : ℕ} (b : Fin m) :
    0 ≤ 2 * Real.pi * (b : ℝ) / (m : ℝ) ∧
      2 * Real.pi * (b : ℝ) / (m : ℝ) < 2 * Real.pi * ((b : ℝ) + 1) / (m : ℝ) ∧
      2 * Real.pi * ((b : ℝ) + 1) / (m : ℝ) ≤ 2 * Real.pi := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.one_le_of_lt b.2)
  have hb1 : (b : ℝ) + 1 ≤ m := by exact_mod_cast b.2
  refine ⟨by positivity, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hm_pos
  · rw [div_le_iff₀ hm_pos]
    nlinarith [Real.pi_pos]

/-- Every cell `latLonCell m a b` is closed in `UnitSphere 3`. -/
theorem isClosed_latLonCell (m : ℕ) (a b : Fin m) : IsClosed (latLonCell m a b) := by
  let K : Set (ℝ × ℝ) :=
    Set.Icc (-1 + 2 * (a : ℝ) / (m : ℝ)) (-1 + 2 * ((a : ℝ) + 1) / (m : ℝ)) ×ˢ
      Set.Icc (2 * Real.pi * (b : ℝ) / (m : ℝ)) (2 * Real.pi * ((b : ℝ) + 1) / (m : ℝ))
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hpre : latLonCell m a b = Subtype.val ⁻¹' (cylMap '' K) := by
    ext x
    simp only [latLonCell_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Prod.exists, K,
      Set.mem_prod, cylMap]
    exact ⟨fun ⟨z, hz, θ, hθ, hx⟩ ↦ ⟨z, θ, ⟨hz, hθ⟩, hx.symm⟩,
      fun ⟨z, θ, ⟨hz, hθ⟩, hx⟩ ↦ ⟨z, hz, θ, hθ, hx.symm⟩⟩
  rw [hpre]
  exact (hK_comp.image continuous_cylMap).isClosed.preimage continuous_subtype_val

private lemma exists_cyl_angle_of_unitSphere (x : UnitSphere 3) :
    x.1 2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), x.1 = cylMap (x.1 2, θ) := by
  have hnorm : ‖x.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  set z := x.1 2
  have hz_mem : z ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  refine ⟨hz_mem, ?_⟩
  set r := Real.sqrt (1 - z ^ 2)
  have hr_sq : r ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
    dsimp only [r]
    rw [Real.sq_sqrt (by nlinarith [hz_mem.1, hz_mem.2])]
    linarith
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z ^ 2)) with hr0 | hr_pos
  · have hx0 : x.1 0 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), hr0.symm]
    have hx1 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), hr0.symm]
    refine ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, ?_⟩
    ext i; fin_cases i <;> simp [cylMap, ← hr0, hx0, hx1, z]
  · have hr_ne : r ≠ 0 := hr_pos.ne'
    have hunit : (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_ne)]
    have hc_mem : x.1 0 / r ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (x.1 1 / r)]
    set α := Real.arccos (x.1 0 / r)
    have hα_mem : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcos : Real.cos α = x.1 0 / r := Real.cos_arccos hc_mem.1 hc_mem.2
    have hsin_sq : Real.sin α ^ 2 = (x.1 1 / r) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      rw [hcos] at hsc
      linarith
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc hα_mem
    by_cases hx1 : 0 ≤ x.1 1
    · have h1_div : 0 ≤ x.1 1 / r := div_nonneg hx1 hr_pos.le
      have hsin : Real.sin α = x.1 1 / r := by nlinarith
      refine ⟨α, ⟨hα_mem.1, by linarith [hα_mem.2, Real.pi_pos]⟩, ?_⟩
      ext i; fin_cases i
      · simp [cylMap, r, z, hcos, mul_div_cancel₀ _ hr_pos.ne']
      · simp [cylMap, r, z, hsin, mul_div_cancel₀ _ hr_pos.ne']
      · rfl
    · push Not at hx1
      have h1_div : x.1 1 / r < 0 := div_neg_of_neg_of_pos hx1 hr_pos
      have hsin : Real.sin α = -(x.1 1 / r) := by nlinarith
      refine ⟨2 * Real.pi - α, ⟨by linarith [hα_mem.2, Real.pi_pos], by linarith [hα_mem.1]⟩, ?_⟩
      ext i; fin_cases i
      · dsimp [cylMap]
        rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg,
          hcos, mul_div_cancel₀ _ hr_pos.ne']
      · dsimp [cylMap]
        rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg,
          hsin, neg_neg, mul_div_cancel₀ _ hr_pos.ne']
      · rfl

private lemma exists_fin_subinterval {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) L) :
    ∃ k : Fin m, t ∈ Set.Icc (L * (k : ℝ) / (m : ℝ)) (L * ((k : ℝ) + 1) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases ht_end : t = L
  · refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · rw [ht_end, div_le_iff₀ hm_pos]
      have hle : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      nlinarith
    · have hcast : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast Nat.sub_add_cancel hm
      rw [ht_end, hcast, mul_div_cancel_right₀ L hm_pos.ne']
  · have ht_lt : t < L := lt_of_le_of_ne ht.2 ht_end
    set q : ℕ := ⌊t * (m : ℝ) / L⌋₊
    have hq_lt : q < m := by
      rw [Nat.floor_lt (div_nonneg (mul_nonneg ht.1 hm_pos.le) hL.le), div_lt_iff₀ hL]
      nlinarith
    refine ⟨⟨q, hq_lt⟩, ?_, ?_⟩
    · have hfl := Nat.floor_le (div_nonneg (mul_nonneg ht.1 hm_pos.le) hL.le)
      rw [le_div_iff₀ hL] at hfl
      rw [div_le_iff₀ hm_pos]
      linarith
    · have hfl := (Nat.lt_floor_add_one (t * (m : ℝ) / L)).le
      rw [div_le_iff₀ hL] at hfl
      rw [le_div_iff₀ hm_pos]
      linarith

private def latBand (m : ℕ) (a : Fin m) : Set (UnitSphere 3) :=
  { x : UnitSphere 3 |
    x.1 2 ∈ Set.Icc (-1 + 2 * (a : ℝ) / (m : ℝ)) (-1 + 2 * ((a : ℝ) + 1) / (m : ℝ)) }

private lemma iUnion_lon_latLonCell_eq_latBand {m : ℕ} (a : Fin m) :
    (⋃ b : Fin m, latLonCell m a b) = latBand m a := by
  have hm : 1 ≤ m := Nat.one_le_of_lt a.2
  ext x
  simp only [Set.mem_iUnion, latLonCell_def, latBand, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, z, hz, θ, _, hx⟩
    have hz_eq : x.1 2 = z := by rw [hx]; rfl
    rwa [hz_eq]
  · intro hx_band
    obtain ⟨_, θ, hθ, hx_cyl⟩ := exists_cyl_angle_of_unitSphere x
    obtain ⟨b, hb⟩ := exists_fin_subinterval hm Real.two_pi_pos hθ
    exact ⟨b, x.1 2, hx_band, θ, hb, hx_cyl⟩

private lemma iUnion_latLonGridPartition_eq_univ {m : ℕ} (hm : 1 ≤ m) :
    (⋃ k : Fin (m * m), latLonGridPartition m k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨hz, _⟩ := exists_cyl_angle_of_unitSphere x
  have ht : x.1 2 + 1 ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨a, ha⟩ := exists_fin_subinterval hm two_pos ht
  have hx_band : x ∈ latBand m a := by
    change x.1 2 ∈ Set.Icc _ _
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  rw [← iUnion_lon_latLonCell_eq_latBand a] at hx_band
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx_band
  refine ⟨finProdFinEquiv (a, b), ?_⟩
  simpa [latLonGridPartition_def] using hb

private def rotZ3LIE (φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2
    ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1, v 2]
  invFun v := WithLp.toLp 2
    ![Real.cos φ * v 0 + Real.sin φ * v 1, -Real.sin φ * v 0 + Real.cos φ * v 1, v 2]
  left_inv v := by
    ext i; fin_cases i <;> dsimp
    · linear_combination (v 0) * Real.cos_sq_add_sin_sq φ
    · linear_combination (v 1) * Real.cos_sq_add_sin_sq φ
  right_inv v := by
    ext i; fin_cases i <;> dsimp
    · linear_combination (v 0) * Real.cos_sq_add_sin_sq φ
    · linear_combination (v 1) * Real.cos_sq_add_sin_sq φ
  map_add' u v := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> dsimp [RingHom.id_apply] <;> ring
  norm_map' v := by
    change ‖WithLp.toLp 2 ![Real.cos φ * v 0 - Real.sin φ * v 1,
      Real.sin φ * v 0 + Real.cos φ * v 1, v 2]‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    congr 1
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq φ

private lemma rotZ3LIE_cylMap (φ z θ : ℝ) :
    rotZ3LIE φ (cylMap (z, θ)) = cylMap (z, θ + φ) := by
  ext i; fin_cases i <;> dsimp [rotZ3LIE, cylMap]
  · rw [Real.cos_add]; ring
  · rw [Real.sin_add]; ring

private lemma measure_hyperplane_zero (u : UnitSphere 3) (c : ℝ) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      { x : UnitSphere 3 | ⟪u.1, x.1⟫_ℝ = c } = 0 := by
  let f : UnitSphere 3 → ℝ := fun x ↦ ⟪u.1, x.1⟫_ℝ
  have hf_meas : Measurable f := (continuous_const.inner continuous_subtype_val).measurable
  have htoSphere : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (f ⁻¹' ({c} : Set ℝ)) = 0 := by
    rw [← Measure.map_apply hf_meas (measurableSet_singleton c),
      MvPolynomial.map_inner_toSphere_fin_three u, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton c)]
    have hsub : ({c} ∩ Set.Icc (-1 : ℝ) 1) ⊆ ({c} : Set ℝ) := Set.inter_subset_left
    have h0 : volume ({c} ∩ Set.Icc (-1 : ℝ) 1) = 0 :=
      measure_mono_null hsub Real.volume_singleton
    rw [h0, mul_zero]
  rw [MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
    smul_apply, smul_eq_mul] at htoSphere
  have h4pi : ENNReal.ofReal (4 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact (mul_eq_zero.mp htoSphere).resolve_left h4pi

private lemma measureReal_latBand {m : ℕ} (a : Fin m) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real (latBand m a) = (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.one_le_of_lt a.2)
  let e₂ : UnitSphere 3 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let I : Set ℝ :=
    Set.Icc (-1 + 2 * (a : ℝ) / (m : ℝ)) (-1 + 2 * ((a : ℝ) + 1) / (m : ℝ))
  obtain ⟨ha_lo, ha_lt, ha_hi⟩ := lat_endpoints a
  have hI_sub : I ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc ha_lo ha_hi
  have hf_pre : latBand m a = (fun x : UnitSphere 3 ↦ ⟪e₂.1, x.1⟫_ℝ) ⁻¹' I := by
    ext x
    simp [latBand, I, e₂, EuclideanSpace.inner_single_left]
  have hf_meas : Measurable (fun x : UnitSphere 3 ↦ ⟪e₂.1, x.1⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have htoSphere : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (latBand m a) =
      ENNReal.ofReal (4 * Real.pi * (m : ℝ)⁻¹) := by
    rw [hf_pre, ← Measure.map_apply hf_meas measurableSet_Icc,
      MvPolynomial.map_inner_toSphere_fin_three e₂, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left hI_sub,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hdiff : (-1 + 2 * ((a : ℝ) + 1) / (m : ℝ)) - (-1 + 2 * (a : ℝ) / (m : ℝ)) =
        2 / (m : ℝ) := by ring
    rw [hdiff]
    ring
  rw [MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
    smul_apply, smul_eq_mul,
    show ENNReal.ofReal (4 * Real.pi * (m : ℝ)⁻¹) =
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal ((m : ℝ)⁻¹) from
      ENNReal.ofReal_mul (by positivity)] at htoSphere
  have h4pi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (4 * Real.pi) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have heq : uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (latBand m a) =
      ENNReal.ofReal ((m : ℝ)⁻¹) :=
    (ENNReal.mul_right_inj h4pi_pos.ne' ENNReal.ofReal_ne_top).mp htoSphere
  rw [Measure.real, heq, ENNReal.toReal_ofReal (by positivity)]

private lemma inter_latLonCell_lon_null {m : ℕ} (a : Fin m) {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (latLonCell m a b₁ ∩ latLonCell m a b₂) = 0 := by
  let meridian (φ : ℝ) : Set (UnitSphere 3) :=
    { x : UnitSphere 3 |
      ⟪(⟨WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0], mem_sphere_zero_iff_norm.mpr <| by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero]
        rw [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]⟩ : UnitSphere 3).1, x.1⟫_ℝ = 0 }
  have hmer_null (φ : ℝ) :
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (meridian φ) = 0 :=
    measure_hyperplane_zero _ 0
  let φ_lo := 2 * Real.pi * (b₁ : ℝ) / (m : ℝ)
  let φ_hi := 2 * Real.pi * ((b₁ : ℝ) + 1) / (m : ℝ)
  have hsub : latLonCell m a b₁ ∩ latLonCell m a b₂ ⊆ meridian φ_lo ∪ meridian φ_hi := by
    rintro x ⟨⟨z₁, hz₁, θ₁, hθ₁, hx₁⟩, ⟨z₂, _, θ₂, hθ₂, hx₂⟩⟩
    have hz_eq : z₁ = z₂ := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (hx₁.symm.trans hx₂)
      simpa using h2
    subst hz_eq
    set r := Real.sqrt (1 - z₁ ^ 2)
    have hmer_of_eq (φ : ℝ) (hθ_eq : θ₁ = φ ∨ r = 0) : x ∈ meridian φ := by
      change ⟪WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0], x.1⟫_ℝ = 0
      rw [hx₁, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        RCLike.inner_apply, conj_trivial]
      rcases hθ_eq with rfl | hr0
      · dsimp [r]; ring
      · rw [hr0]; ring
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z₁ ^ 2)) with hr0 | hr_pos
    · exact Or.inl (hmer_of_eq φ_lo (Or.inr hr0.symm))
    · by_cases h_lo : θ₁ = φ_lo
      · exact Or.inl (hmer_of_eq φ_lo (Or.inl h_lo))
      · by_cases h_hi : θ₁ = φ_hi
        · exact Or.inr (hmer_of_eq φ_hi (Or.inl h_hi))
        · exfalso
          have hθ₁_gt : φ_lo < θ₁ := lt_of_le_of_ne hθ₁.1 (Ne.symm h_lo)
          have hθ₁_lt : θ₁ < φ_hi := lt_of_le_of_ne hθ₁.2 h_hi
          obtain ⟨hb₁_0, _, hb₁_2pi⟩ := lon_endpoints b₁
          obtain ⟨hb₂_0, _, hb₂_2pi⟩ := lon_endpoints b₂
          have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
            have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hx₁.symm.trans hx₂)
            simp only [Matrix.cons_val_zero] at h0
            exact mul_left_cancel₀ hr_pos.ne' h0
          have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
            have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (hx₁.symm.trans hx₂)
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
            exact mul_left_cancel₀ hr_pos.ne' h1
          have hcos_diff : Real.cos (θ₁ - θ₂) = 1 := by
            rw [Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq]
            exact Real.cos_sq_add_sin_sq θ₂
          have hsin_half : Real.sin ((θ₁ - θ₂) / 2) = 0 := by
            have h2 := Real.cos_two_mul ((θ₁ - θ₂) / 2)
            have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
            rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring, hcos_diff] at h2
            nlinarith [sq_nonneg (Real.sin ((θ₁ - θ₂) / 2))]
          have hhalf_lt : |(θ₁ - θ₂) / 2| < Real.pi := by
            rw [abs_lt]
            constructor <;> linarith [hθ₂.1, hθ₂.2]
          have hθ_same : θ₁ = θ₂ := by
            rcases lt_trichotomy ((θ₁ - θ₂) / 2) 0 with hneg | hz0 | hpos
            · have hp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (abs_lt.mp hhalf_lt |>.1
                |> fun h ↦ by linarith)
              rw [Real.sin_neg] at hp
              linarith
            · linarith
            · have hp := Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hhalf_lt).2
              linarith
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.one_le_of_lt a.2)
          rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
          · have hb_le : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast hlt
            have hsep : φ_hi ≤ 2 * Real.pi * (b₂ : ℝ) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
            linarith [hθ₂.1]
          · exact hb rfl
          · have hb_le : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast hgt
            have hsep : 2 * Real.pi * ((b₂ : ℝ) + 1) / (m : ℝ) ≤ φ_lo :=
              div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
            linarith [hθ₂.2]
  exact measure_mono_null hsub (measure_union_null (hmer_null φ_lo) (hmer_null φ_hi))

private lemma measureReal_latLonCell {m : ℕ} (a b : Fin m) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real (latLonCell m a b) =
      ((m * m : ℕ) : ℝ)⁻¹ := by
  have hm : 1 ≤ m := Nat.one_le_of_lt a.2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  let b₀ : Fin m := ⟨0, hm⟩
  have hrot_eq : ∀ d : Fin m, μ.real (latLonCell m a d) = μ.real (latLonCell m a b₀) := by
    intro d
    let φ := 2 * Real.pi * (d : ℝ) / (m : ℝ)
    let rotS : UnitSphere 3 → UnitSphere 3 := fun x ↦
      ⟨rotZ3LIE φ x.1, mem_sphere_zero_iff_norm.mpr <| by
        rw [LinearIsometryEquiv.norm_map]; exact norm_eq_of_mem_sphere x⟩
    have hbij : Function.Bijective rotS :=
      ⟨fun x y hxy ↦ Subtype.ext ((rotZ3LIE φ).injective (congrArg Subtype.val hxy)),
        fun y ↦ ⟨⟨(rotZ3LIE φ).symm y.1, mem_sphere_zero_iff_norm.mpr <| by
          rw [LinearIsometryEquiv.norm_map]; exact norm_eq_of_mem_sphere y⟩,
          Subtype.ext ((rotZ3LIE φ).apply_symm_apply y.1)⟩⟩
    have himg : rotS '' latLonCell m a b₀ = latLonCell m a d := by
      ext y
      simp only [Set.mem_image, latLonCell_def, Set.mem_ofPred_eq, b₀, Nat.cast_zero, mul_zero,
        zero_div, zero_add]
      constructor
      · rintro ⟨x, ⟨z, hz, θ, hθ, hx⟩, rfl⟩
        refine ⟨z, hz, θ + φ, ⟨by linarith [hθ.1], ?_⟩, ?_⟩
        · have hup : 2 * Real.pi * 1 / (m : ℝ) + φ = 2 * Real.pi * ((d : ℝ) + 1) / (m : ℝ) := by
            dsimp [φ]; ring
          linarith [hθ.2]
        · change rotZ3LIE φ x.1 = cylMap (z, θ + φ)
          rw [hx]; exact rotZ3LIE_cylMap φ z θ
      · rintro ⟨z, hz, θ, hθ, hy⟩
        have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨(lat_endpoints a).1.trans hz.1, hz.2.trans (lat_endpoints a).2.2⟩
        let x : UnitSphere 3 := ⟨cylMap (z, θ - φ), cylMap_mem_sphere hz_Icc (θ - φ)⟩
        refine ⟨x, ⟨z, hz, θ - φ, ⟨by linarith [hθ.1], ?_⟩, rfl⟩, ?_⟩
        · have hup : 2 * Real.pi * ((d : ℝ) + 1) / (m : ℝ) - φ =
              2 * Real.pi * 1 / (m : ℝ) := by dsimp [φ]; ring
          linarith [hθ.2]
        · apply Subtype.ext
          change rotZ3LIE φ (cylMap (z, θ - φ)) = y.1
          rw [rotZ3LIE_cylMap, sub_add_cancel, hy]
          rfl
    have hpre : rotS ⁻¹' latLonCell m a d = latLonCell m a b₀ := by
      rw [← himg, hbij.injective.preimage_image]
    have hmap : μ.map rotS = μ := (rotZ3LIE φ).map_uniformSphereMeasure
    have hm_eq : μ (latLonCell m a d) = μ (latLonCell m a b₀) := by
      calc μ (latLonCell m a d)
          = (μ.map rotS) (latLonCell m a d) := by rw [hmap]
        _ = μ (rotS ⁻¹' latLonCell m a d) :=
            Measure.map_apply
              (((rotZ3LIE φ).continuous.comp continuous_subtype_val).subtype_mk _).measurable
              (isClosed_latLonCell m a d).measurableSet
        _ = μ (latLonCell m a b₀) := by rw [hpre]
    simp [Measure.real, hm_eq]
  have hsum_band : ∀ s : Finset (Fin m),
      μ.real (⋃ d ∈ s, latLonCell m a d) = ∑ d ∈ s, μ.real (latLonCell m a d) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert d s hd ih =>
      have hae : AEDisjoint μ (latLonCell m a d) (⋃ c ∈ s, latLonCell m a c) := by
        change μ (latLonCell m a d ∩ ⋃ c ∈ s, latLonCell m a c) = 0
        have hsub : (latLonCell m a d ∩ ⋃ c ∈ s, latLonCell m a c) ⊆
            ⋃ c ∈ (s : Set (Fin m)), (latLonCell m a d ∩ latLonCell m a c) := by
          intro x ⟨hxd, hxs⟩
          simp only [Set.mem_iUnion, Finset.mem_coe] at hxs ⊢
          obtain ⟨c, hcs, hxc⟩ := hxs
          exact ⟨c, hcs, hxd, hxc⟩
        exact measure_mono_null hsub ((measure_biUnion_null_iff s.countable_toSet).mpr
          fun c hc ↦ inter_latLonCell_lon_null a (fun h ↦ hd (h ▸ hc)))
      have hmeas_s : MeasurableSet (⋃ c ∈ s, latLonCell m a c) :=
        MeasurableSet.biUnion s.countable_toSet fun c _ ↦
          (isClosed_latLonCell m a c).measurableSet
      have hunion_ins : (⋃ c ∈ insert d s, latLonCell m a c) =
          latLonCell m a d ∪ ⋃ c ∈ s, latLonCell m a c := by ext x; simp
      rw [hunion_ins, Measure.real,
        measure_union₀ hmeas_s.nullMeasurableSet hae,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← Measure.real, ← Measure.real, ih, Finset.sum_insert hd]
  have huniv_band : (⋃ d ∈ (Finset.univ : Finset (Fin m)), latLonCell m a d) = latBand m a := by
    simpa using iUnion_lon_latLonCell_eq_latBand a
  have hband_tot := hsum_band Finset.univ
  rw [huniv_band, measureReal_latBand a] at hband_tot
  have hconst : (∑ d : Fin m, μ.real (latLonCell m a d)) =
      (m : ℝ) * μ.real (latLonCell m a b₀) := by
    rw [Finset.sum_congr rfl fun d _ ↦ hrot_eq d, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hband_tot
  rw [hrot_eq b, Nat.cast_mul]
  calc μ.real (latLonCell m a b₀)
      = (m : ℝ)⁻¹ * ((m : ℝ) * μ.real (latLonCell m a b₀)) := by
        field_simp [hm_pos.ne']
    _ = (m : ℝ)⁻¹ * (m : ℝ)⁻¹ := by rw [← hband_tot]
    _ = ((m : ℝ) * (m : ℝ))⁻¹ := (mul_inv (m : ℝ) (m : ℝ)).symm

/-- **Example 1 Area-Regularity Theorem (`journal_submission.tex:1173`)**: for every positive
integer `1 ≤ m`, `latLonGridPartition m` is an area-regular $m^2$-cell partition of
`UnitSphere 3` ($S^2$). -/
theorem isAreaRegularSpherePartition_latLonGridPartition {m : ℕ} (hm : 1 ≤ m) :
    IsAreaRegularSpherePartition 3 (m * m) (latLonGridPartition m) := by
  have hm2 : 1 ≤ m * m := Nat.mul_le_mul hm hm
  have hQ : Quadrature.IsAreaRegularPartition 2 (m * m) (latLonGridPartition m) :=
    Quadrature.isAreaRegularPartition_of_closed_cover_measureReal hm2
      (fun k ↦ isClosed_latLonCell m _ _)
      (iUnion_latLonGridPartition_eq_univ hm)
      (fun k ↦ by
        rw [Quadrature.sphereProbMeasure_def, latLonGridPartition_def]
        exact measureReal_latLonCell _ _)
  simpa [isAreaRegularSpherePartition_iff, Quadrature.isAreaRegularPartition_iff,
    Quadrature.sphereProbMeasure_def] using hQ

/-! ### 2. Sharp Chordal Diameter Analysis and Asymptotic Minimaxity on $S^2$ -/

/-- **Polar-Cap Chordal Diameter Lower Bound (`Erratum #7a`)**: for every `1 ≤ m`, the South-pole
cell `latLonCell m ⟨0, hm⟩ ⟨0, hm⟩` has Euclidean chordal diameter at least $2 / \sqrt{m}$. -/
theorem two_div_sqrt_le_euclidDiam_polar_cell {m : ℕ} (hm : 1 ≤ m) :
    2 / Real.sqrt m ≤ euclidDiam (latLonCell m ⟨0, hm⟩ ⟨0, hm⟩) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let z_hi : ℝ := -1 + 2 / (m : ℝ)
  have hz_hi_Icc : z_hi ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [z_hi]
    have hdiv : 2 / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr (by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
    exact ⟨by linarith [div_nonneg zero_le_two hm_pos.le], by linarith⟩
  let p_south : UnitSphere 3 := ⟨cylMap (-1, 0), cylMap_mem_sphere ⟨le_rfl, by norm_num⟩ 0⟩
  let p_rim : UnitSphere 3 := ⟨cylMap (z_hi, 0), cylMap_mem_sphere hz_hi_Icc 0⟩
  have hs_mem : p_south ∈ latLonCell m ⟨0, hm⟩ ⟨0, hm⟩ := by
    refine ⟨-1, ?_, 0, ⟨by simp, by positivity⟩, rfl⟩
    simp [div_nonneg zero_le_two hm_pos.le]
  have hr_mem : p_rim ∈ latLonCell m ⟨0, hm⟩ ⟨0, hm⟩ := by
    refine ⟨z_hi, ?_, 0, ⟨by simp, by positivity⟩, rfl⟩
    simp [z_hi, div_nonneg zero_le_two hm_pos.le]
  have hdist_sq : ‖p_rim.1 - p_south.1‖ ^ 2 = 4 / (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [p_rim, p_south, cylMap, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      sub_zero, Real.norm_eq_abs, sq_abs]
    have h0 : 1 - (-1 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, Real.sqrt_zero, sub_zero, zero_pow two_ne_zero, add_zero,
      Real.sq_sqrt (by nlinarith [hz_hi_Icc.1, hz_hi_Icc.2])]
    dsimp [z_hi]
    ring
  have hdist : ‖p_rim.1 - p_south.1‖ = 2 / Real.sqrt m := by
    have h := congrArg Real.sqrt hdist_sq
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num), hs4] at h
    exact h
  exact hdist ▸ norm_sub_le_euclidDiam hr_mem hs_mem

/-- **Refutation of the Literal $4\pi n^{-1/2}$ Diameter Claim in Example 1**
(`journal_submission.tex:1173`): for every `40 ≤ m` ($n = m^2 \ge 1600$), the grid partition
`latLonGridPartition m` has a cell whose Euclidean diameter strictly exceeds
$4\pi (m^2)^{-1/2} = 4\pi / m$. -/
theorem four_pi_div_lt_euclidDiam_latLonGridPartition {m : ℕ} (hm : 40 ≤ m) :
    ∃ k : Fin (m * m),
      4 * Real.pi * ((m * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) <
        euclidDiam (latLonGridPartition m k) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let k₀ : Fin (m * m) := finProdFinEquiv (⟨0, hm1⟩, ⟨0, hm1⟩)
  refine ⟨k₀, ?_⟩
  have hk₀_cell : latLonGridPartition m k₀ = latLonCell m ⟨0, hm1⟩ ⟨0, hm1⟩ := by
    simp [latLonGridPartition_def, k₀]
  rw [hk₀_cell]
  have hrpow : ((m * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = (m : ℝ)⁻¹ := by
    rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]
    norm_num
    exact Real.rpow_neg_one (m : ℝ)
  rw [hrpow]
  have h2pi_sq : (2 * Real.pi) ^ 2 < (m : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hm40 : (40 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have h2pi_lt : 2 * Real.pi < Real.sqrt m := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h2pi_sq
  have hlt : 4 * Real.pi * (m : ℝ)⁻¹ < 2 / Real.sqrt m := by
    have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    rw [show 4 * Real.pi * (m : ℝ)⁻¹ = 4 * Real.pi / (Real.sqrt m * Real.sqrt m) by
      rw [Real.mul_self_sqrt hm_pos.le]; ring]
    rw [div_lt_div_iff₀ (mul_pos hsq_pos hsq_pos) hsq_pos]
    nlinarith
  exact hlt.trans_le (two_div_sqrt_le_euclidDiam_polar_cell hm1)

private lemma sqrt_sub_sq_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have hle : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have hprod : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hle : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
    have hprod : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- **True Uniform Diameter Bound on `latLonGridPartition m`**: for every `1 ≤ m` and every cell
`k : Fin (m * m)`, `euclidDiam (latLonGridPartition m k) ≤ (4 + 2 * π) / √m`
(`= (4 + 2 * π) * (m * m) ^ (-1 / 4)`). -/
theorem euclidDiam_latLonGridPartition_le {m : ℕ} (hm : 1 ≤ m) (k : Fin (m * m)) :
    euclidDiam (latLonGridPartition m k) ≤ (4 + 2 * Real.pi) / Real.sqrt m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  rw [latLonGridPartition_def]
  set a := (finProdFinEquiv.symm k).1
  set b := (finProdFinEquiv.symm k).2
  refine euclidDiam_le_of_forall_le (by positivity) ?_
  rintro x ⟨z₁, hz₁, θ₁, hθ₁, hx⟩ y ⟨z₂, hz₂, θ₂, hθ₂, hy⟩
  obtain ⟨ha_lo, _, ha_hi⟩ := lat_endpoints a
  have hz₁_Icc : z₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha_lo.trans hz₁.1, hz₁.2.trans ha_hi⟩
  have hz₂_Icc : z₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha_lo.trans hz₂.1, hz₂.2.trans ha_hi⟩
  let w : EuclideanSpace ℝ (Fin 3) := cylMap (z₂, θ₁)
  have hlat_diff : |z₁ - z₂| ≤ 2 / (m : ℝ) := by
    rw [abs_le]
    have hlen : (-1 + 2 * ((a : ℝ) + 1) / (m : ℝ)) - (-1 + 2 * (a : ℝ) / (m : ℝ)) =
        2 / (m : ℝ) := by ring
    constructor <;> linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
  have hlon_diff : |θ₁ - θ₂| ≤ 2 * Real.pi / (m : ℝ) := by
    rw [abs_le]
    have hlen : (2 * Real.pi * ((b : ℝ) + 1) / (m : ℝ)) - (2 * Real.pi * (b : ℝ) / (m : ℝ)) =
        2 * Real.pi / (m : ℝ) := by ring
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hlat_step : ‖x.1 - w‖ ≤ 4 / Real.sqrt m := by
    have hsq : ‖x.1 - w‖ ^ 2 ≤ (4 / Real.sqrt m) ^ 2 := by
      rw [hx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [w, cylMap, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have htrig : (Real.sqrt (1 - z₁ ^ 2) * Real.cos θ₁ -
            Real.sqrt (1 - z₂ ^ 2) * Real.cos θ₁) ^ 2 +
          (Real.sqrt (1 - z₁ ^ 2) * Real.sin θ₁ -
            Real.sqrt (1 - z₂ ^ 2) * Real.sin θ₁) ^ 2 =
          (Real.sqrt (1 - z₁ ^ 2) - Real.sqrt (1 - z₂ ^ 2)) ^ 2 := by
        linear_combination (Real.sqrt (1 - z₁ ^ 2) - Real.sqrt (1 - z₂ ^ 2)) ^ 2 *
          Real.cos_sq_add_sin_sq θ₁
      rw [htrig, div_pow, Real.sq_sqrt hm_pos.le]
      have hr_diff : (Real.sqrt (1 - z₁ ^ 2) - Real.sqrt (1 - z₂ ^ 2)) ^ 2 ≤ 4 / (m : ℝ) := by
        have h1 := sqrt_sub_sq_le_abs_sub
          (by nlinarith [hz₁_Icc.1, hz₁_Icc.2] : 0 ≤ 1 - z₁ ^ 2)
          (by nlinarith [hz₂_Icc.1, hz₂_Icc.2] : 0 ≤ 1 - z₂ ^ 2)
        have hfac : |(1 - z₁ ^ 2) - (1 - z₂ ^ 2)| = |z₁ + z₂| * |z₁ - z₂| := by
          rw [show (1 - z₁ ^ 2) - (1 - z₂ ^ 2) = -((z₁ + z₂) * (z₁ - z₂)) by ring,
            abs_neg, abs_mul]
        have hsum2 : |z₁ + z₂| ≤ 2 := abs_le.mpr ⟨by linarith [hz₁_Icc.1, hz₂_Icc.1],
          by linarith [hz₁_Icc.2, hz₂_Icc.2]⟩
        calc (Real.sqrt (1 - z₁ ^ 2) - Real.sqrt (1 - z₂ ^ 2)) ^ 2
            ≤ |z₁ + z₂| * |z₁ - z₂| := h1.trans_eq hfac
          _ ≤ 2 * (2 / (m : ℝ)) := mul_le_mul hsum2 hlat_diff (abs_nonneg _) zero_le_two
          _ = 4 / (m : ℝ) := by ring
      have hz_sq : (z₁ - z₂) ^ 2 ≤ 4 / (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hdiv_le2 : 2 / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
        rw [← sq_abs]
        calc |z₁ - z₂| ^ 2 ≤ (2 / (m : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hlat_diff 2
          _ ≤ 2 * (2 / (m : ℝ)) := by nlinarith [div_nonneg zero_le_two hm_pos.le]
          _ = 4 / (m : ℝ) := by ring
      have h16 : (4 : ℝ) ^ 2 / (m : ℝ) = 4 * (4 / (m : ℝ)) := by ring
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hm_pos.le, h16]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hlon_step : ‖w - y.1‖ ≤ (2 * Real.pi) / Real.sqrt m := by
    have hsq : ‖w - y.1‖ ^ 2 ≤ (2 * Real.pi / (m : ℝ)) ^ 2 := by
      rw [hy, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [w, cylMap, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, sub_self, Real.norm_eq_abs, sq_abs,
        zero_pow two_ne_zero, add_zero]
      have htrig : (Real.sqrt (1 - z₂ ^ 2) * Real.cos θ₁ -
            Real.sqrt (1 - z₂ ^ 2) * Real.cos θ₂) ^ 2 +
          (Real.sqrt (1 - z₂ ^ 2) * Real.sin θ₁ -
            Real.sqrt (1 - z₂ ^ 2) * Real.sin θ₂) ^ 2 =
          (1 - z₂ ^ 2) * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 +
            (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by
        calc (Real.sqrt (1 - z₂ ^ 2) * Real.cos θ₁ -
                Real.sqrt (1 - z₂ ^ 2) * Real.cos θ₂) ^ 2 +
              (Real.sqrt (1 - z₂ ^ 2) * Real.sin θ₁ -
                Real.sqrt (1 - z₂ ^ 2) * Real.sin θ₂) ^ 2
            = Real.sqrt (1 - z₂ ^ 2) ^ 2 * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 +
                (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by ring
          _ = (1 - z₂ ^ 2) * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 +
                (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by
              rw [Real.sq_sqrt (by nlinarith [hz₂_Icc.1, hz₂_Icc.2])]
      have hchord : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤
          (θ₁ - θ₂) ^ 2 := by
        have hid : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
            4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
          have hc := Real.cos_sub θ₁ θ₂
          have hcos_half : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
            have h2 := Real.cos_two_mul ((θ₁ - θ₂) / 2)
            have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
            rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at h2
            linarith
          calc (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2
              = (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) + (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) -
                  2 * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by ring
            _ = 1 + 1 - 2 * Real.cos (θ₁ - θ₂) := by
                rw [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂, ← hc]
            _ = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by rw [hcos_half]; ring
        have hsin_le : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
          rw [← sq_abs (Real.sin ((θ₁ - θ₂) / 2)), ← sq_abs ((θ₁ - θ₂) / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        linarith
      have hr1 : 1 - z₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg z₂]
      have hθ_sq : (θ₁ - θ₂) ^ 2 ≤ (2 * Real.pi / (m : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlon_diff 2
      rw [htrig]
      calc (1 - z₂ ^ 2) * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2)
          ≤ 1 * (θ₁ - θ₂) ^ 2 :=
            mul_le_mul hr1 hchord (by positivity) zero_le_one
        _ ≤ (2 * Real.pi / (m : ℝ)) ^ 2 := by linarith
    have hnorm_m : ‖w - y.1‖ ≤ 2 * Real.pi / (m : ℝ) :=
      (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt_le_m : Real.sqrt m ≤ (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [Real.sq_sqrt hm_pos.le, hsq_pos]
    exact hnorm_m.trans (div_le_div_of_nonneg_left (by positivity) hsq_pos hsqrt_le_m)
  calc ‖x.1 - y.1‖
      = ‖(x.1 - w) + (w - y.1)‖ := by congr 1; abel
    _ ≤ ‖x.1 - w‖ + ‖w - y.1‖ := norm_add_le _ _
    _ ≤ 4 / Real.sqrt m + (2 * Real.pi) / Real.sqrt m := add_le_add hlat_step hlon_step
    _ = (4 + 2 * Real.pi) / Real.sqrt m := by ring

/-- **Example 1 Asymptotic Minimax Design Theorem on $S^2$** (`journal_submission.tex:1174`): as
$m \to \infty$, both deterministic cellwise selections `u m k ∈ latLonGridPartition m k` and
jittered random selections `sphereJitteredMeasure 3 (m * m) (latLonGridPartition m)` are
asymptotically minimax spherical designs of $S^2$. -/
theorem tendsto_latLonGridPartition_asymptotic_minimax
    {u : (m : ℕ) → Fin (m * m) → UnitSphere 3}
    (hu : ∀ m, 1 ≤ m → ∀ k : Fin (m * m), u m k ∈ latLonGridPartition m k) :
    Tendsto (fun m ↦ maxEnergy (u m) / minimalEnergy (m * m) 3) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ ∫ v, (maxEnergy v / minimalEnergy (m * m) 3)
        ∂(sphereJitteredMeasure 3 (m * m) (latLonGridPartition m))) atTop (𝓝 1) := by
  have hm2_atTop : Tendsto (fun m : ℕ ↦ m * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_self m) tendsto_id
  have hmin : Tendsto (fun m : ℕ ↦ minimalEnergy (m * m) 3 / ((m * m : ℕ) : ℝ))
      atTop (𝓝 (gammaRatio 3)) :=
    (tendsto_minimalEnergy_div_atTop (by decide : 1 ≤ 3)).comp hm2_atTop
  have hupper : Tendsto (fun m : ℕ ↦ gammaRatio 3 + (4 + 2 * Real.pi) / Real.sqrt m)
      atTop (𝓝 (gammaRatio 3)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (4 + 2 * Real.pi) / Real.sqrt m) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun m : ℕ ↦ Real.sqrt m) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hsq_top
    simpa using tendsto_const_nhds.add h0
  have hmax_div : Tendsto (fun m : ℕ ↦ maxEnergy (u m) / ((m * m : ℕ) : ℝ))
      atTop (𝓝 (gammaRatio 3)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hupper
      (eventually_atTop.mpr ⟨1, fun m hm ↦
        div_le_div_of_nonneg_right (minimalEnergy_le_maxEnergy (u m)) (Nat.cast_nonneg _)⟩)
      (eventually_atTop.mpr ⟨1, fun m hm ↦
        maxEnergy_div_le_of_isAreaRegularSpherePartition (by decide : 1 ≤ 3)
          (Nat.mul_le_mul hm hm) (isAreaRegularSpherePartition_latLonGridPartition hm) (hu m hm)
          (euclidDiam_latLonGridPartition_le hm)⟩)
  have hdet : Tendsto (fun m ↦ maxEnergy (u m) / minimalEnergy (m * m) 3) atTop (𝓝 1) := by
    have hdiv := hmax_div.div hmin (gammaRatio_pos (by decide : 1 ≤ 3)).ne'
    rw [div_self (gammaRatio_pos (by decide : 1 ≤ 3)).ne'] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    dsimp only [Pi.div_apply]
    have hm2_ne : ((m * m : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_le_mul hm hm)).ne'
    field_simp [hm2_ne]
  have hexp_div : Tendsto
      (fun m : ℕ ↦ ∫ v, (maxEnergy v / ((m * m : ℕ) : ℝ))
        ∂(sphereJitteredMeasure 3 (m * m) (latLonGridPartition m)))
      atTop (𝓝 (gammaRatio 3)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hupper
      (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
      (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    · let μJ := sphereJitteredMeasure 3 (m * m) (latLonGridPartition m)
      have hprob := isProbabilityMeasure_sphereJitteredMeasure
        (isAreaRegularSpherePartition_latLonGridPartition hm)
      have hc : minimalEnergy (m * m) 3 / ((m * m : ℕ) : ℝ) =
          ∫ _ : Fin (m * m) → UnitSphere 3,
            (minimalEnergy (m * m) 3 / ((m * m : ℕ) : ℝ)) ∂μJ := by
        rw [integral_const, Measure.real, hprob.measure_univ, ENNReal.toReal_one, one_smul]
      rw [hc]
      exact integral_mono (integrable_const _)
        ((continuous_maxEnergy.div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun v ↦ div_le_div_of_nonneg_right (minimalEnergy_le_maxEnergy v) (Nat.cast_nonneg _)
    · let μJ := sphereJitteredMeasure 3 (m * m) (latLonGridPartition m)
      have hR_m := isAreaRegularSpherePartition_latLonGridPartition hm
      have hprob := isProbabilityMeasure_sphereJitteredMeasure hR_m
      have hc : gammaRatio 3 + (4 + 2 * Real.pi) / Real.sqrt m =
          ∫ _ : Fin (m * m) → UnitSphere 3,
            (gammaRatio 3 + (4 + 2 * Real.pi) / Real.sqrt m) ∂μJ := by
        rw [integral_const, Measure.real, hprob.measure_univ, ENNReal.toReal_one, one_smul]
      rw [hc]
      refine integral_mono_ae
        ((continuous_maxEnergy.div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (integrable_const _) ?_
      filter_upwards [ae_mem_cell_sphereJitteredMeasure hR_m] with v hv
      exact maxEnergy_div_le_of_isAreaRegularSpherePartition (by decide : 1 ≤ 3)
        (Nat.mul_le_mul hm hm) hR_m hv (euclidDiam_latLonGridPartition_le hm)
  have hexp : Tendsto (fun m ↦ ∫ v, (maxEnergy v / minimalEnergy (m * m) 3)
      ∂(sphereJitteredMeasure 3 (m * m) (latLonGridPartition m))) atTop (𝓝 1) := by
    have hdiv := hexp_div.div hmin (gammaRatio_pos (by decide : 1 ≤ 3)).ne'
    rw [div_self (gammaRatio_pos (by decide : 1 ≤ 3)).ne'] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    dsimp only [Pi.div_apply]
    have hm2 : 1 ≤ m * m := Nat.mul_le_mul hm hm
    have hm2_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := Nat.cast_pos.mpr hm2
    have hmin_pos : 0 < minimalEnergy (m * m) 3 :=
      lt_of_lt_of_le (mul_pos hm2_pos (gammaRatio_pos (by decide : 1 ≤ 3)))
        (gammaRatio_mul_le_minimalEnergy (by decide : 1 ≤ 3))
    have hrew : (fun v : Fin (m * m) → UnitSphere 3 ↦ maxEnergy v / minimalEnergy (m * m) 3) =
        fun v ↦ ((minimalEnergy (m * m) 3 / ((m * m : ℕ) : ℝ))⁻¹) *
          (maxEnergy v / ((m * m : ℕ) : ℝ)) := by
      funext v
      field_simp [hm2_pos.ne', hmin_pos.ne']
    rw [hrew, integral_const_mul]
    field_simp [(div_pos hmin_pos hm2_pos).ne']
  exact ⟨hdet, hexp⟩

/-! ### 3. Analytical Surface Integrals of $f_1, f_2, f_3$ on $S^2$ (`volume.toSphere`) -/

/-- All-ones vector $(1, 1, 1) \in \mathbb{R}^3$ appearing in $f_2(x) = \|x - (1, 1, 1)\|^{-1}$
(`journal_submission.tex:1189`). -/
def onesVec3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 1, 1]

/-- Definitional unfolding of `onesVec3`. -/
theorem onesVec3_def : onesVec3 = WithLp.toLp 2 ![1, 1, 1] :=
  (rfl)

/-- **Analytical Surface Integral of $f_1(x) = x_0^2$ on $S^2$** (`Erratum #7b`, repaired line
1191): with respect to unnormalized polar surface area `volume.toSphere` (total area $4\pi$),
$\int_{S^2} x_0^2\,d\sigma(x) = 4\pi / 3$. -/
theorem integral_toSphere_sq_firstCoord :
    ∫ x : UnitSphere 3, (x.1 0) ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi / 3 := by
  let e₀ : UnitSphere 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hfun : (fun x : UnitSphere 3 ↦ (x.1 0) ^ 2) =
      fun x : UnitSphere 3 ↦ (fun t : ℝ ↦ t ^ 2) ⟪e₀.1, x.1⟫_ℝ := by
    funext x
    simp [e₀, EuclideanSpace.inner_single_left]
  rw [hfun, MvPolynomial.integral_toSphere_comp_inner_fin_three e₀
    ((continuous_pow 2).intervalIntegrable _ _)]
  have hftc : ∫ t in (-1 : ℝ)..1, t ^ 2 = 2 / 3 := by
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := fun t _ ↦ by
      simpa using (hasDerivAt_pow 3 t).div_const 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 2).intervalIntegrable _ _)]
    norm_num
  rw [hftc]
  ring

/-- Refutation of the typographical extra factor of $\pi$ in `journal_submission.tex` line 1191:
$\int_{S^2} x_0^2\,d\sigma(x) \ne 4\pi^2 / 3$. -/
theorem integral_toSphere_sq_firstCoord_ne :
    ∫ x : UnitSphere 3, (x.1 0) ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≠
      4 * Real.pi ^ 2 / 3 := by
  rw [integral_toSphere_sq_firstCoord]
  intro heq
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  nlinarith [Real.pi_pos]

/-- **Analytical Surface Integral of $f_2(x) = \|x - (1, 1, 1)\|^{-1}$ on $S^2$** (`Erratum #7b`,
repaired line 1192): $\int_{S^2} \|x - (1, 1, 1)\|^{-1}\,d\sigma(x) = 4\pi / \sqrt{3}$. -/
theorem integral_toSphere_inv_norm_sub_ones :
    ∫ x : UnitSphere 3, ‖x.1 - onesVec3‖⁻¹
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi / Real.sqrt 3 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hones_norm_sq : ‖onesVec3‖ ^ 2 = 3 := by
    rw [onesVec3_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  let u₁ : UnitSphere 3 := ⟨(Real.sqrt 3)⁻¹ • onesVec3, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs3_pos)]
    have hn : ‖onesVec3‖ = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg onesVec3), hones_norm_sq]
    rw [hn, inv_mul_cancel₀ hs3_pos.ne']⟩
  have hfun : (fun x : UnitSphere 3 ↦ ‖x.1 - onesVec3‖⁻¹) =
      fun x : UnitSphere 3 ↦
        (fun t : ℝ ↦ (Real.sqrt (4 - 2 * Real.sqrt 3 * t))⁻¹) ⟪u₁.1, x.1⟫_ℝ := by
    funext x
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg (x.1 - onesVec3))]
    congr 1
    have hin : ⟪onesVec3, x.1⟫_ℝ = Real.sqrt 3 * ⟪u₁.1, x.1⟫_ℝ := by
      dsimp [u₁]
      rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hs3_pos.ne', one_mul]
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, hones_norm_sq, real_inner_comm onesVec3 x.1,
      hin]
    ring
  have hpos_on : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, 0 < 4 - 2 * Real.sqrt 3 * t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hs3_lt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [ht.1, ht.2]
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (4 - 2 * Real.sqrt 3 * t))⁻¹)
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.sqrt).inv₀
      (Real.sqrt_pos.mpr (hpos_on t ht)).ne'
  rw [hfun, MvPolynomial.integral_toSphere_comp_inner_fin_three u₁ hint_f]
  let F : ℝ → ℝ := fun t ↦ -(Real.sqrt 3)⁻¹ * Real.sqrt (4 - 2 * Real.sqrt 3 * t)
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((Real.sqrt (4 - 2 * Real.sqrt 3 * t))⁻¹) t := by
    intro t ht
    have hp := hpos_on t ht
    have hd_in : HasDerivAt (fun s : ℝ ↦ 4 - 2 * Real.sqrt 3 * s) (-2 * Real.sqrt 3) t :=
      (((hasDerivAt_id' t).const_mul (2 * Real.sqrt 3)).const_sub 4).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (4 - 2 * Real.sqrt 3 * s))
        ((-2 * Real.sqrt 3) / (2 * Real.sqrt (4 - 2 * Real.sqrt 3 * t))) t :=
      hd_in.sqrt hp.ne'
    have hd_F := hd_sq.const_mul (-(Real.sqrt 3)⁻¹)
    refine hd_F.congr_deriv ?_
    have hsq_ne : Real.sqrt (4 - 2 * Real.sqrt 3 * t) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [hs3_pos.ne', hsq_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f]
  have hs3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_at_1 : Real.sqrt (4 - 2 * Real.sqrt 3 * 1) = Real.sqrt 3 - 1 := by
    have hsq : 4 - 2 * Real.sqrt 3 * 1 = (Real.sqrt 3 - 1) ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq, Real.sqrt_sq (by linarith)]
  have h_at_neg1 : Real.sqrt (4 - 2 * Real.sqrt 3 * (-1)) = Real.sqrt 3 + 1 := by
    have hsq : 4 - 2 * Real.sqrt 3 * (-1) = (Real.sqrt 3 + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq, Real.sqrt_sq (by linarith)]
  dsimp only [F]
  rw [h_at_1, h_at_neg1]
  field_simp [hs3_pos.ne']
  ring

/-- Refutation of the typographical extra factor of $\pi$ in `journal_submission.tex` line 1192:
$\int_{S^2} \|x - (1, 1, 1)\|^{-1}\,d\sigma(x) \ne 4\pi^2 / \sqrt{3}$. -/
theorem integral_toSphere_inv_norm_sub_ones_ne :
    ∫ x : UnitSphere 3, ‖x.1 - onesVec3‖⁻¹
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≠
      4 * Real.pi ^ 2 / Real.sqrt 3 := by
  rw [integral_toSphere_inv_norm_sub_ones]
  intro heq
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul := congrArg (· * Real.sqrt 3) heq
  simp only [div_mul_cancel₀ _ hs3_pos.ne'] at hmul
  nlinarith [Real.pi_gt_three, Real.pi_pos]

/-- **Analytical Surface Integral of $f_3(x) = \exp(x_0 - x_1)$ on $S^2$**
(`journal_submission.tex:1193`):
$\int_{S^2} \exp(x_0 - x_1)\,d\sigma(x) = 2^{3/2} \pi \sinh(\sqrt{2})$. -/
theorem integral_toSphere_exp_sub :
    ∫ x : UnitSphere 3, Real.exp (x.1 0 - x.1 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.pi * Real.sinh (Real.sqrt 2) := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let u₂ : UnitSphere 3 := ⟨WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0],
    mem_sphere_zero_iff_norm.mpr <| by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero]
      have hsq : ((Real.sqrt 2)⁻¹) ^ 2 + (-(Real.sqrt 2)⁻¹) ^ 2 = 1 := by
        rw [neg_sq, inv_pow, Real.sq_sqrt zero_le_two]
        norm_num
      rw [hsq, Real.sqrt_one]⟩
  have hfun : (fun x : UnitSphere 3 ↦ Real.exp (x.1 0 - x.1 1)) =
      fun x : UnitSphere 3 ↦ (fun t : ℝ ↦ Real.exp (Real.sqrt 2 * t)) ⟪u₂.1, x.1⟫_ℝ := by
    funext x
    congr 1
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    field_simp [hs2_pos.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (Real.sqrt 2 * t)) volume (-1) 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [hfun, MvPolynomial.integral_toSphere_comp_inner_fin_three u₂ hint]
  let F : ℝ → ℝ := fun t ↦ (Real.sqrt 2)⁻¹ * Real.exp (Real.sqrt 2 * t)
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (Real.exp (Real.sqrt 2 * t)) t := by
    intro t _
    have hd := (((hasDerivAt_id' t).const_mul (Real.sqrt 2)).exp).const_mul (Real.sqrt 2)⁻¹
    refine hd.congr_deriv ?_
    field_simp [hs2_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.sinh_eq]
  have hpow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hs2_pos.ne']
  rw [hs2_sq]

end Papers.arxiv_2102_04599
