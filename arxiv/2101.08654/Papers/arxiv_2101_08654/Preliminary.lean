module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, Péter Maga, "Generic power
   series on subsets of the unit disk", arXiv:2101.08654, https://arxiv.org/abs/2101.08654.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08654.Defs

import PaperLib.Topology.Instances.AddCircle
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Preliminary Statements for Generic Power Series

Preliminary coefficient-transformation lemmas, Minkowski sum density, and density / $1$-net
lemmas for $\{0, 1\}_N[\zeta]$ on the unit circle for arXiv:2101.08654 (*Generic power series
on subsets of the unit disk*, Section 2).

## Main declarations

* `Papers.arxiv_2101_08654.coeffMul`, `Papers.arxiv_2101_08654.coeffAdd`,
  `Papers.arxiv_2101_08654.coeffMulHomeomorph`,
  `Papers.arxiv_2101_08654.coeffAddHomeomorph`: scaling and translation of coefficient sequences
  and the induced homeomorphisms on sequence spaces.
* `Papers.arxiv_2101_08654.translate_mult`,
  `Papers.arxiv_2101_08654.translate_add_shrink`,
  `Papers.arxiv_2101_08654.genericity_effect_mul`,
  `Papers.arxiv_2101_08654.genericity_effect_add`: preservation of dense images and residual
  properties under coefficient scaling and translation.
* `Papers.arxiv_2101_08654.altZeroOneSeq`,
  `Papers.arxiv_2101_08654.remark_ref_comment`: explicit counterexample showing that shrinking
  open sets avoiding `1` are needed for additive coefficient translation.
* `Papers.arxiv_2101_08654.setSum`, `Papers.arxiv_2101_08654.dense_set_sum`: density of the
  union of finite Minkowski sums of dense subsets of the unit circle.
* `Papers.arxiv_2101_08654.circle_group_ae_Z_density`,
  `Papers.arxiv_2101_08654.circle_group_Z_approx_density_comp`: density of
  `zeroOneFinSums N ζ` outside $\{\pm 1, \pm i, \pm \omega, \pm \omega^2\}$ and the $1$-net
  property for all $\zeta \in S \setminus \{1, -1\}$.

## Source correspondence

* `main.tex` (Section 2, lines 125--238):
  * `lemma:translate_Lambda` (`lemma:translate_mult`, `lemma:translate_add_shrink`,
    `lemma:genericity_effect`): `translate_mult`, `translate_add_shrink`,
    `genericity_effect_mul`, `genericity_effect_add` (`lemma:translate_add_evade` is formalized in
    `Papers/arxiv_2101_08654/HalfPlaneGeometry.lean`).
  * `remark:ref_comment`: `altZeroOneSeq`, `remark_ref_comment`.
  * `lemma:dense_set_sum`: `setSum`, `dense_set_sum`.
  * `lemma:circle_group_ae_Z_density`: `circle_group_ae_Z_density`.
  * `lemma:circle_group_Z_approx_density_comp`: `circle_group_Z_approx_density_comp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Coefficient scaling, translation, and homeomorphisms -/

section CoefficientTransforms

/-- Scale a coefficient sequence `a : ℕ → Λ` by `c : ℂ`, yielding `ℕ → ((c * ·) '' Λ)`. -/
def coeffMul {Λ : Set ℂ} (c : ℂ) (a : ℕ → Λ) : ℕ → ((c * ·) '' Λ) :=
  fun n ↦ ⟨c * (a n : ℂ), (a n : ℂ), (a n).2, rfl⟩

lemma coeffMul_def {Λ : Set ℂ} (c : ℂ) (a : ℕ → Λ) :
    coeffMul c a = fun n ↦ ⟨c * (a n : ℂ), (a n : ℂ), (a n).2, rfl⟩ := by rfl

@[simp, grind =]
lemma coeffMul_apply {Λ : Set ℂ} (c : ℂ) (a : ℕ → Λ) (n : ℕ) :
    ((coeffMul c a n : ((c * ·) '' Λ)) : ℂ) = c * (a n : ℂ) := by rfl

/-- Translate a coefficient sequence `a : ℕ → Λ` by `c : ℂ`, yielding `ℕ → ((· + c) '' Λ)`. -/
def coeffAdd {Λ : Set ℂ} (c : ℂ) (a : ℕ → Λ) : ℕ → ((· + c) '' Λ) :=
  fun n ↦ ⟨(a n : ℂ) + c, (a n : ℂ), (a n).2, rfl⟩

lemma coeffAdd_def {Λ : Set ℂ} (c : ℂ) (a : ℕ → Λ) :
    coeffAdd c a = fun n ↦ ⟨(a n : ℂ) + c, (a n : ℂ), (a n).2, rfl⟩ := by rfl

@[simp, grind =]
lemma coeffAdd_apply {Λ : Set ℂ} (c : ℂ) (a : ℕ → Λ) (n : ℕ) :
    ((coeffAdd c a n : ((· + c) '' Λ)) : ℂ) = (a n : ℂ) + c := by rfl

/-- Scaling a bounded set `Λ ⊆ ℂ` by `c : ℂ` preserves boundedness. -/
theorem isBounded_image_mul {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (c : ℂ) :
    Bornology.IsBounded ((c * ·) '' Λ) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_isBounded hΛ
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨‖c‖ * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg c)

/-- Translating a bounded set `Λ ⊆ ℂ` by `c : ℂ` preserves boundedness. -/
theorem isBounded_image_add {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (c : ℂ) :
    Bornology.IsBounded ((· + c) '' Λ) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_isBounded hΛ
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨M + ‖c‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le x c).trans (add_le_add_left (hM x hx) ‖c‖)

private noncomputable def mulHomeomorphℂ {c : ℂ} (hc : c ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := c * z
  invFun z := c⁻¹ * z
  left_inv z := by simp [hc]
  right_inv z := by simp [hc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Scaling a `Set ℂ` by a nonzero `c : ℂ` induces a homeomorphism between the subtypes. -/
noncomputable def subtypeMulHomeomorph (Λ : Set ℂ) {c : ℂ} (hc : c ≠ 0) :
    Λ ≃ₜ ((c * ·) '' Λ) where
  toFun x := ⟨c * (x : ℂ), (x : ℂ), x.2, rfl⟩
  invFun y := ⟨c⁻¹ * (y : ℂ), by
    obtain ⟨x, hx, hy⟩ := y.2
    rw [← hy, inv_mul_cancel_left₀ hc]
    exact hx⟩
  left_inv x := Subtype.ext (by simp [hc])
  right_inv y := Subtype.ext (by simp [hc])
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Translating a `Set ℂ` by `c : ℂ` induces a homeomorphism between the subtypes. -/
noncomputable def subtypeAddHomeomorph (Λ : Set ℂ) (c : ℂ) :
    Λ ≃ₜ ((· + c) '' Λ) where
  toFun x := ⟨(x : ℂ) + c, (x : ℂ), x.2, rfl⟩
  invFun y := ⟨(y : ℂ) - c, by
    obtain ⟨x, hx, hy⟩ := y.2
    rw [← hy, add_sub_cancel_right]
    exact hx⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

/-- Product homeomorphism `(ℕ → Λ) ≃ₜ (ℕ → ((c * ·) '' Λ))` given by `coeffMul c`. -/
noncomputable def coeffMulHomeomorph (Λ : Set ℂ) {c : ℂ} (hc : c ≠ 0) :
    (ℕ → Λ) ≃ₜ (ℕ → ((c * ·) '' Λ)) :=
  Homeomorph.piCongrRight fun _ ↦ subtypeMulHomeomorph Λ hc

@[simp, grind =]
lemma coeffMulHomeomorph_apply (Λ : Set ℂ) {c : ℂ} (hc : c ≠ 0) (a : ℕ → Λ) :
    coeffMulHomeomorph Λ hc a = coeffMul c a := by rfl

/-- Product homeomorphism `(ℕ → Λ) ≃ₜ (ℕ → ((· + c) '' Λ))` given by `coeffAdd c`. -/
noncomputable def coeffAddHomeomorph (Λ : Set ℂ) (c : ℂ) :
    (ℕ → Λ) ≃ₜ (ℕ → ((· + c) '' Λ)) :=
  Homeomorph.piCongrRight fun _ ↦ subtypeAddHomeomorph Λ c

@[simp, grind =]
lemma coeffAddHomeomorph_apply (Λ : Set ℂ) (c : ℂ) (a : ℕ → Λ) :
    coeffAddHomeomorph Λ c a = coeffAdd c a := by rfl

/-- Scaling coefficients by a nonzero `c : ℂ` preserves the `BaireSpace` property on `ℕ → Λ`. -/
theorem baireSpace_pi_image_mul {Λ : Set ℂ} [BaireSpace (ℕ → Λ)] {c : ℂ} (hc : c ≠ 0) :
    BaireSpace (ℕ → ((c * ·) '' Λ)) :=
  (coeffMulHomeomorph Λ hc).isOpenQuotientMap.baireSpace

/-- Translating coefficients by `c : ℂ` preserves the `BaireSpace` property on `ℕ → Λ`. -/
theorem baireSpace_pi_image_add {Λ : Set ℂ} [BaireSpace (ℕ → Λ)] (c : ℂ) :
    BaireSpace (ℕ → ((· + c) '' Λ)) :=
  (coeffAddHomeomorph Λ c).isOpenQuotientMap.baireSpace

/-- Scaling all coefficients by `c : ℂ` scales `powerSeriesEval a z` by `c`. -/
theorem powerSeriesEval_coeffMul {Λ : Set ℂ} (c : ℂ) (a : ℕ → Λ) (z : ℂ) :
    powerSeriesEval (coeffMul c a) z = c * powerSeriesEval a z := by
  simp only [powerSeriesEval_def, coeffMul_apply, mul_assoc]
  exact tsum_mul_left

/-- Translating bounded coefficients by `c : ℂ` shifts `powerSeriesEval a z` by `c / (1 - z)`
for every `z ∈ unitDisk`. -/
theorem powerSeriesEval_coeffAdd {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (c : ℂ)
    (a : ℕ → Λ) {z : ℂ} (hz : z ∈ unitDisk) :
    powerSeriesEval (coeffAdd c a) z = powerSeriesEval a z + c / (1 - z) := by
  have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have hs₁ : Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n := summable_powerSeriesEval hΛ a hz
  have hs₂ : Summable fun n : ℕ ↦ c * z ^ n :=
    (summable_geometric_of_norm_lt_one hz1).mul_left c
  rw [powerSeriesEval_def]
  have heq : (fun n : ℕ ↦ ((coeffAdd c a n : ((· + c) '' Λ)) : ℂ) * z ^ n) =
      fun n : ℕ ↦ (a n : ℂ) * z ^ n + c * z ^ n := by
    funext n
    rw [coeffAdd_apply, add_mul]
  rw [heq, hs₁.tsum_add hs₂, ← powerSeriesEval_def, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hz1, div_eq_mul_inv]

end CoefficientTransforms

/-! ### Translation and scaling lemmas for dense images and genericity -/

section TranslateLemmas

/-- Scaling coefficients by a nonzero complex scalar preserves density of the image of a subset
`U ⊆ ℂ` (in particular any open `U ⊆ unitDisk`). -/
theorem translate_mult {Λ : Set ℂ} {U : Set ℂ}
    {a : ℕ → Λ} (hdense : Dense (powerSeriesEval a '' U)) {c : ℂ} (hc : c ≠ 0) :
    Dense (powerSeriesEval (coeffMul c a) '' U) := by
  let e := mulHomeomorphℂ hc
  have himg : powerSeriesEval (coeffMul c a) '' U = e '' (powerSeriesEval a '' U) := by
    ext w
    simp only [mem_image, e, mulHomeomorphℂ, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨powerSeriesEval a z, ⟨z, hz, rfl⟩, (powerSeriesEval_coeffMul c a z).symm⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, powerSeriesEval_coeffMul c a z⟩
  rw [himg]
  exact e.surjective.denseRange.dense_image e.continuous hdense

/-- Translating bounded coefficients by `c : ℂ` preserves density along any shrinking sequence
of subsets of `unitDisk` whose diameters tend to `0` and none of which accumulates to `1`. -/
theorem translate_add_shrink {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) {U : ℕ → Set ℂ}
    (hU_sub : ∀ k, U k ⊆ unitDisk)
    (hU_dec : ∀ k, U (k + 1) ⊆ U k)
    (hdiam : Tendsto (fun k ↦ Metric.diam (U k)) atTop (𝓝 0))
    (h1 : ∀ k, 1 ∉ closure (U k)) {a : ℕ → Λ}
    (hdense : ∀ k, Dense (powerSeriesEval a '' U k)) (c : ℂ) :
    ∀ k, Dense (powerSeriesEval (coeffAdd c a) '' U k) := by
  have hdec : ∀ {k j : ℕ}, k ≤ j → U j ⊆ U k := by
    intro k j hkj
    induction hkj with
    | refl => exact Subset.rfl
    | step _ ih => exact (hU_dec _).trans ih
  have hunit_sub : unitDisk ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (mem_unitDisk_iff.mp hz).le
  intro k
  let g : ℂ → ℂ := fun z ↦ c / (1 - z)
  have hcomp : IsCompact (closure (U k)) := by
    have hsub_cl : closure (U k) ⊆ Metric.closedBall (0 : ℂ) 1 :=
      closure_minimal ((hU_sub k).trans hunit_sub) Metric.isClosed_closedBall
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hsub_cl
  have hcont : ContinuousOn g (closure (U k)) := by
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun z hz hsub ↦ ?_
    have hz1 : z = 1 := (sub_eq_zero.mp hsub).symm
    exact h1 k (hz1 ▸ hz)
  have hunif : UniformContinuousOn g (closure (U k)) :=
    hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hdiam.eventually (gt_mem_nhds hδpos))
  let j : ℕ := max k N₁
  have hj_diam : Metric.diam (U j) < δ := hN₁ j (le_max_right k N₁)
  have hUj_sub : U j ⊆ U k := hdec (le_max_left k N₁)
  rcases (U j).eq_empty_or_nonempty with h_empty | ⟨z₀, hz₀⟩
  · have hdense_j := hdense j
    rw [h_empty, image_empty] at hdense_j
    exfalso
    exact hdense_j.nonempty.ne_empty rfl
  · have hz₀_cl : z₀ ∈ closure (U k) := subset_closure (hUj_sub hz₀)
    have hdense_j := Metric.dense_iff.mp (hdense j)
    obtain ⟨y, hy_dist, z, hz_mem, rfl⟩ := hdense_j (w - g z₀) (ε / 2) (half_pos hε)
    have hz_cl : z ∈ closure (U k) := subset_closure (hUj_sub hz_mem)
    have hzz₀_dist : dist z z₀ < δ := by
      have hbd : IsBounded (U j) :=
        (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ((hU_sub j).trans hunit_sub)
      exact (Metric.dist_le_diam_of_mem hbd hz_mem hz₀).trans_lt hj_diam
    have hg_dist : dist (g z) (g z₀) < ε / 2 := hδ z hz_cl z₀ hz₀_cl hzz₀_dist
    refine ⟨powerSeriesEval (coeffAdd c a) z, ?_, z, hUj_sub hz_mem, rfl⟩
    have heval : powerSeriesEval (coeffAdd c a) z = powerSeriesEval a z + g z :=
      powerSeriesEval_coeffAdd hΛ c a (hU_sub j hz_mem)
    rw [heval, Metric.mem_ball, dist_eq_norm]
    have hsplit : powerSeriesEval a z + g z - w =
        (powerSeriesEval a z - (w - g z₀)) + (g z - g z₀) := by ring
    rw [hsplit]
    have hy_norm : ‖powerSeriesEval a z - (w - g z₀)‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy_dist
    have hg_norm : ‖g z - g z₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hg_dist
    calc
      ‖(powerSeriesEval a z - (w - g z₀)) + (g z - g z₀)‖
        ≤ ‖powerSeriesEval a z - (w - g z₀)‖ + ‖g z - g z₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy_norm hg_norm
      _ = ε := add_halves ε

/-- Transfer of generic (residual) properties from `ℕ → Λ` to `ℕ → ((c * ·) '' Λ)` when
`c ≠ 0`. -/
theorem genericity_effect_mul {Λ : Set ℂ} {c : ℂ} (hc : c ≠ 0)
    {P : (ℕ → Λ) → Prop} {Q : (ℕ → ((c * ·) '' Λ)) → Prop}
    (himp : ∀ a : ℕ → Λ, P a → Q (coeffMul c a))
    (hres : ∀ᶠ a in residual (ℕ → Λ), P a) :
    ∀ᶠ b in residual (ℕ → ((c * ·) '' Λ)), Q b := by
  let e := coeffMulHomeomorph Λ hc
  have hmap : (residual (ℕ → Λ)).map e = residual (ℕ → ((c * ·) '' Λ)) := e.residual_map_eq
  rw [← hmap, Filter.eventually_map]
  exact hres.mono fun a ha ↦ himp a ha

/-- Transfer of generic (residual) properties from `ℕ → Λ` to `ℕ → ((· + c) '' Λ)`. -/
theorem genericity_effect_add {Λ : Set ℂ} (c : ℂ)
    {P : (ℕ → Λ) → Prop} {Q : (ℕ → ((· + c) '' Λ)) → Prop}
    (himp : ∀ a : ℕ → Λ, P a → Q (coeffAdd c a))
    (hres : ∀ᶠ a in residual (ℕ → Λ), P a) :
    ∀ᶠ b in residual (ℕ → ((· + c) '' Λ)), Q b := by
  let e := coeffAddHomeomorph Λ c
  have hmap : (residual (ℕ → Λ)).map e = residual (ℕ → ((· + c) '' Λ)) := e.residual_map_eq
  rw [← hmap, Filter.eventually_map]
  exact hres.mono fun a ha ↦ himp a ha

/-- Equivalence of residuality under `coeffMul c` for `c ≠ 0`. -/
theorem eventually_residual_coeffMul_iff {Λ : Set ℂ} {c : ℂ} (hc : c ≠ 0)
    {Q : (ℕ → ((c * ·) '' Λ)) → Prop} :
    (∀ᶠ b in residual (ℕ → ((c * ·) '' Λ)), Q b) ↔
      (∀ᶠ a in residual (ℕ → Λ), Q (coeffMul c a)) := by
  let e := coeffMulHomeomorph Λ hc
  rw [← e.residual_map_eq, Filter.eventually_map]
  rfl

/-- Equivalence of residuality under `coeffAdd c`. -/
theorem eventually_residual_coeffAdd_iff {Λ : Set ℂ} (c : ℂ)
    {Q : (ℕ → ((· + c) '' Λ)) → Prop} :
    (∀ᶠ b in residual (ℕ → ((· + c) '' Λ)), Q b) ↔
      (∀ᶠ a in residual (ℕ → Λ), Q (coeffAdd c a)) := by
  let e := coeffAddHomeomorph Λ c
  rw [← e.residual_map_eq, Filter.eventually_map]
  rfl

end TranslateLemmas

/-! ### Counterexample for additive translation without shrinking away from `1` -/

section RemarkCounterexample

/-- The alternating `0, 1` sequence `(0, 1, 0, 1, ...)` valued in `({0, 1} : Set ℂ)`. -/
def altZeroOneSeq : ℕ → ({0, 1} : Set ℂ) :=
  fun n ↦ ⟨if Even n then (0 : ℂ) else (1 : ℂ), by
    split_ifs <;> simp⟩

lemma altZeroOneSeq_def :
    altZeroOneSeq = fun n ↦ ⟨if Even n then (0 : ℂ) else (1 : ℂ), by split_ifs <;> simp⟩ := by
  rfl

@[simp, grind =]
lemma altZeroOneSeq_even (k : ℕ) : (altZeroOneSeq (2 * k) : ℂ) = 0 := by
  simp [altZeroOneSeq]

@[simp, grind =]
lemma altZeroOneSeq_odd (k : ℕ) : (altZeroOneSeq (2 * k + 1) : ℂ) = 1 := by
  simp [altZeroOneSeq]

private lemma isBounded_zeroOne : Bornology.IsBounded ({0, 1} : Set ℂ) :=
  ((Set.finite_singleton (1 : ℂ)).insert 0).isBounded

/-- Closed form `z / (1 - z ^ 2)` of the alternating `{0, 1}` power series on `unitDisk`. -/
theorem powerSeriesEval_altZeroOneSeq {z : ℂ} (hz : z ∈ unitDisk) :
    powerSeriesEval altZeroOneSeq z = z / (1 - z ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have hs : Summable fun n : ℕ ↦ (altZeroOneSeq n : ℂ) * z ^ n :=
    summable_powerSeriesEval isBounded_zeroOne altZeroOneSeq hz
  have hs1 : Summable fun n : ℕ ↦ (altZeroOneSeq (n + 1) : ℂ) * z ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hs
  have h1 : powerSeriesEval altZeroOneSeq z =
      (altZeroOneSeq 0 : ℂ) * z ^ 0 + (altZeroOneSeq 1 : ℂ) * z ^ 1 +
        ∑' n : ℕ, (altZeroOneSeq (n + 2) : ℂ) * z ^ (n + 2) := by
    rw [powerSeriesEval_def, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    ring_nf
  have h2 : (∑' n : ℕ, (altZeroOneSeq (n + 2) : ℂ) * z ^ (n + 2)) =
      z ^ 2 * powerSeriesEval altZeroOneSeq z := by
    have heq : (fun n : ℕ ↦ (altZeroOneSeq (n + 2) : ℂ) * z ^ (n + 2)) =
        fun n : ℕ ↦ z ^ 2 * ((altZeroOneSeq n : ℂ) * z ^ n) := by
      funext n
      have hcoeff : (altZeroOneSeq (n + 2) : ℂ) = (altZeroOneSeq n : ℂ) := by
        simp [altZeroOneSeq, Nat.even_add]
      rw [hcoeff, pow_add]
      ring
    rw [heq, tsum_mul_left, powerSeriesEval_def]
  have ha0 : (altZeroOneSeq 0 : ℂ) = 0 := by simp [altZeroOneSeq]
  have ha1 : (altZeroOneSeq 1 : ℂ) = 1 := by simp [altZeroOneSeq]
  rw [ha0, ha1, zero_mul, zero_add, one_mul, pow_one, h2] at h1
  have h1z2 : 1 - z ^ 2 ≠ 0 := by
    intro h
    have hsq : z ^ 2 = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖z‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_one]
    nlinarith [norm_nonneg z]
  rw [eq_div_iff h1z2]
  linear_combination h1

/-- Closed form `-(1 / (2 * (1 + z)))` of the shifted alternating series on `unitDisk`. -/
theorem powerSeriesEval_coeffAdd_altZeroOneSeq {z : ℂ} (hz : z ∈ unitDisk) :
    powerSeriesEval (coeffAdd (-1 / 2 : ℂ) altZeroOneSeq) z = -(1 / (2 * (1 + z))) := by
  have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have h1z : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    subst this
    simp at hz1
  have h1pz : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := eq_neg_of_add_eq_zero_right h
    subst this
    simp at hz1
  rw [powerSeriesEval_coeffAdd isBounded_zeroOne (-1 / 2 : ℂ) altZeroOneSeq hz,
    powerSeriesEval_altZeroOneSeq hz]
  have h1z2 : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [h1z2]
  field_simp [h1z, h1pz]
  ring

private lemma exists_unitDisk_or_circle_root (α : ℂ) (hα : α ≠ 0) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ z ≠ -1 ∧ z / (1 - z ^ 2) = α := by
  obtain ⟨Δ, hΔ_sq⟩ := IsAlgClosed.isSquare (1 + 4 * α ^ 2)
  have hΔ : Δ ^ 2 = 1 + 4 * α ^ 2 := by rw [sq, ← hΔ_sq]
  let z₁ : ℂ := (-1 + Δ) / (2 * α)
  let z₂ : ℂ := (-1 - Δ) / (2 * α)
  have hprod : z₁ * z₂ = -1 := by
    have h2α : (2 : ℂ) * α ≠ 0 := mul_ne_zero two_ne_zero hα
    have hnum : (-1 + Δ) * (-1 - Δ) = -(4 * α ^ 2) := by linear_combination -hΔ
    calc
      z₁ * z₂ = ((-1 + Δ) * (-1 - Δ)) / (4 * α ^ 2) := by
          dsimp [z₁, z₂]
          field_simp [h2α]
          ring
      _ = -(4 * α ^ 2) / (4 * α ^ 2) := by rw [hnum]
      _ = -1 := by
          have h4α : (4 : ℂ) * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
          rw [neg_div, div_self h4α]
  have hnorm_prod : ‖z₁‖ * ‖z₂‖ = 1 := by
    rw [← norm_mul, hprod, norm_neg, norm_one]
  have hz_le : ‖z₁‖ ≤ 1 ∨ ‖z₂‖ ≤ 1 := by
    by_contra h
    push Not at h
    have hgt : 1 < ‖z₁‖ * ‖z₂‖ := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
    linarith
  have hsolve : ∀ z, (z = z₁ ∨ z = z₂) → z ≠ 1 ∧ z ≠ -1 ∧ z / (1 - z ^ 2) = α := by
    intro z hz
    have hquad : α * z ^ 2 + z - α = 0 := by
      have h2α : (2 : ℂ) * α ≠ 0 := mul_ne_zero two_ne_zero hα
      rcases hz with rfl | rfl
      · dsimp [z₁]
        have hsum : (2 * α) ^ 2 * (α * ((-1 + Δ) / (2 * α)) ^ 2 + (-1 + Δ) / (2 * α) - α) =
            α * (Δ ^ 2 - (1 + 4 * α ^ 2)) := by
          field_simp [h2α]
          ring
        rw [hΔ, sub_self, mul_zero, mul_eq_zero] at hsum
        exact hsum.resolve_left (pow_ne_zero 2 h2α)
      · dsimp [z₂]
        have hsum : (2 * α) ^ 2 * (α * ((-1 - Δ) / (2 * α)) ^ 2 + (-1 - Δ) / (2 * α) - α) =
            α * (Δ ^ 2 - (1 + 4 * α ^ 2)) := by
          field_simp [h2α]
          ring
        rw [hΔ, sub_self, mul_zero, mul_eq_zero] at hsum
        exact hsum.resolve_left (pow_ne_zero 2 h2α)
    have hne1 : z ≠ 1 := by
      intro h
      rw [h] at hquad
      norm_num at hquad
    have hne_neg1 : z ≠ -1 := by
      intro h
      rw [h] at hquad
      have : (-1 : ℂ) = 0 := by linear_combination hquad
      norm_num at this
    have h1z2 : 1 - z ^ 2 ≠ 0 := by
      rw [show (1 - z ^ 2 : ℂ) = (1 - z) * (1 + z) by ring]
      refine mul_ne_zero (sub_ne_zero.mpr hne1.symm) ?_
      intro h
      exact hne_neg1 (eq_neg_of_add_eq_zero_right h)
    refine ⟨hne1, hne_neg1, ?_⟩
    rw [div_eq_iff h1z2]
    linear_combination hquad
  rcases hz_le with h1 | h2
  · obtain ⟨hn1, hnn1, heq⟩ := hsolve z₁ (Or.inl rfl)
    exact ⟨z₁, h1, hn1, hnn1, heq⟩
  · obtain ⟨hn1, hnn1, heq⟩ := hsolve z₂ (Or.inr rfl)
    exact ⟨z₂, h2, hn1, hnn1, heq⟩

/-- For `Λ = {0, 1}` and the alternating sequence `altZeroOneSeq`, the image of `unitDisk` under
`powerSeriesEval altZeroOneSeq` is dense in `ℂ`, whereas the image under
`powerSeriesEval (coeffAdd (-1 / 2) altZeroOneSeq)` is not dense in `ℂ`. -/
theorem remark_ref_comment :
    Dense (powerSeriesEval altZeroOneSeq '' unitDisk) ∧
      ¬ Dense (powerSeriesEval (coeffAdd (-1 / 2 : ℂ) altZeroOneSeq) '' unitDisk) := by
  constructor
  · rw [Metric.dense_iff]
    intro w ε hε
    have hw_ne : ∃ α : ℂ, α ≠ 0 ∧ dist α w < ε := by
      by_cases hw : w = 0
      · refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
        · exact_mod_cast (half_pos hε).ne'
        · rw [hw, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
          linarith
      · exact ⟨w, hw, by simp [hε]⟩
    obtain ⟨α, hα, hαw⟩ := hw_ne
    obtain ⟨z₀, hz₀_norm, hz₀_ne1, hz₀_neneg1, hz₀_eq⟩ := exists_unitDisk_or_circle_root α hα
    let g : ℂ → ℂ := fun z ↦ z / (1 - z ^ 2)
    have hcont : ContinuousAt g z₀ := by
      refine continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 2)) ?_
      rw [show (1 - z₀ ^ 2 : ℂ) = (1 - z₀) * (1 + z₀) by ring]
      refine mul_ne_zero (sub_ne_zero.mpr hz₀_ne1.symm) ?_
      intro h
      exact hz₀_neneg1 (eq_neg_of_add_eq_zero_right h)
    have hε2 : 0 < ε - dist α w := sub_pos.mpr hαw
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε - dist α w) hε2
    have hscale : ∃ z ∈ unitDisk, dist z z₀ < δ := by
      by_cases hz0 : z₀ = 0
      · exact ⟨0, by simp, by simpa [hz0] using hδpos⟩
      · have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0
        let t : ℝ := max 0 (1 - δ / (2 * ‖z₀‖))
        have ht0 : 0 ≤ t := le_max_left _ _
        have ht1 : t < 1 := by
          rw [max_lt_iff]
          exact ⟨zero_lt_one, by linarith [div_pos hδpos (mul_pos two_pos hz₀_pos)]⟩
        refine ⟨(t : ℂ) * z₀, ?_, ?_⟩
        · rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
          calc
            t * ‖z₀‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hz₀_norm ht0
            _ < 1 := by linarith
        · rw [dist_eq_norm, show (t : ℂ) * z₀ - z₀ = ((t - 1 : ℝ) : ℂ) * z₀ by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          have h1mt : 1 - t ≤ δ / (2 * ‖z₀‖) := by
            have : 1 - δ / (2 * ‖z₀‖) ≤ t := le_max_right _ _
            linarith
          calc
            -(t - 1) * ‖z₀‖ = (1 - t) * ‖z₀‖ := by ring
            _ ≤ (δ / (2 * ‖z₀‖)) * ‖z₀‖ := mul_le_mul_of_nonneg_right h1mt hz₀_pos.le
            _ = δ / 2 := by field_simp [hz₀_pos.ne']
            _ < δ := half_lt_self hδpos
    obtain ⟨z, hz_disk, hz_dist⟩ := hscale
    refine ⟨powerSeriesEval altZeroOneSeq z, ?_, z, hz_disk, rfl⟩
    rw [powerSeriesEval_altZeroOneSeq hz_disk]
    have hdg : dist (g z) α < ε - dist α w := by simpa [g, hz₀_eq] using hδ hz_dist
    exact (dist_triangle (g z) α w).trans_lt (by linarith)
  · intro hdense
    obtain ⟨_, hz_ball, z, hz_disk, rfl⟩ :=
      Metric.dense_iff.mp hdense (0 : ℂ) (1 / 4 : ℝ) (by norm_num)
    rw [powerSeriesEval_coeffAdd_altZeroOneSeq hz_disk, Metric.mem_ball, dist_zero_right, norm_neg,
      norm_div, norm_one, norm_mul, Complex.norm_two] at hz_ball
    have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz_disk
    have h1pz_lt : ‖1 + z‖ < 2 := by
      calc
        ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 1 + ‖z‖ := by simp
        _ < 2 := by linarith
    have h1pz_pos : 0 < 2 * ‖1 + z‖ := by
      have hne : 1 + z ≠ 0 := by
        intro h
        have : z = -1 := eq_neg_of_add_eq_zero_right h
        subst this
        simp at hz1
      exact mul_pos two_pos (norm_pos_iff.mpr hne)
    have hlt : (1 : ℝ) / 4 < 1 / (2 * ‖1 + z‖) := by
      rw [one_div_lt_one_div (by norm_num) h1pz_pos]
      linarith
    linarith

end RemarkCounterexample

/-! ### Minkowski sums of dense subsets of the unit circle -/

section MinkowskiSum

/-- Pointwise Minkowski sum of `H 0, H 1, ..., H (k - 1)` in `ℂ`. -/
def setSum (H : ℕ → Set ℂ) (k : ℕ) : Set ℂ :=
  {z : ℂ | ∃ h : Fin k → ℂ, (∀ i : Fin k, h i ∈ H i.1) ∧ z = ∑ i : Fin k, h i}

lemma setSum_def (H : ℕ → Set ℂ) (k : ℕ) :
    setSum H k = {z : ℂ | ∃ h : Fin k → ℂ, (∀ i : Fin k, h i ∈ H i.1) ∧ z = ∑ i : Fin k, h i} := by
  rfl

@[simp, grind =]
lemma mem_setSum_iff {H : ℕ → Set ℂ} {k : ℕ} {z : ℂ} :
    z ∈ setSum H k ↔ ∃ h : Fin k → ℂ, (∀ i : Fin k, h i ∈ H i.1) ∧ z = ∑ i : Fin k, h i :=
  Iff.rfl

private lemma exists_unitCircle_add_eq_of_norm_le_two {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ∃ u ∈ unitCircle, ∃ v ∈ unitCircle, u + v = w := by
  by_cases hw0 : w = 0
  · refine ⟨1, by simp, -1, by simp, by simp [hw0]⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let r : ℝ := ‖w‖ / 2
    have h1mr2 : 0 ≤ 1 - r ^ 2 := by
      have hr : r ≤ 1 := by dsimp [r]; linarith
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      nlinarith
    let t : ℝ := Real.sqrt (1 - r ^ 2)
    let e : ℂ := w / (‖w‖ : ℂ)
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
    let a : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
    let b : ℂ := (r : ℂ) - (t : ℂ) * Complex.I
    have ha_norm : ‖a‖ = 1 := by
      have ha_sq : ‖a‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [a, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, zero_add, Complex.mul_im]
        nlinarith [Real.mul_self_sqrt h1mr2]
      nlinarith [norm_nonneg a]
    have hb_norm : ‖b‖ = 1 := by
      have hb_sq : ‖b‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [b, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
          Complex.sub_im, zero_sub, Complex.mul_im]
        nlinarith [Real.mul_self_sqrt h1mr2]
      nlinarith [norm_nonneg b]
    refine ⟨e * a, ?_, e * b, ?_, ?_⟩
    · rw [mem_unitCircle_iff, norm_mul, he_norm, ha_norm, mul_one]
    · rw [mem_unitCircle_iff, norm_mul, he_norm, hb_norm, mul_one]
    · have hab : a + b = (2 : ℂ) * (r : ℂ) := by dsimp [a, b]; ring
      have h2r : (2 : ℂ) * (r : ℂ) = (‖w‖ : ℂ) := by dsimp [r]; push_cast; ring
      calc
        e * a + e * b = e * (a + b) := by ring
        _ = (w / (‖w‖ : ℂ)) * (‖w‖ : ℂ) := by rw [hab, h2r]
        _ = w := div_mul_cancel₀ w (by exact_mod_cast hw_pos.ne')

private lemma exists_closedBall_add_unitCircle {r : ℝ} (hr : 1 ≤ r) {w : ℂ}
    (hw : ‖w‖ ≤ r + 1) :
    ∃ x : ℂ, ‖x‖ ≤ r ∧ ∃ y ∈ unitCircle, x + y = w := by
  by_cases hw0 : w = 0
  · refine ⟨-1, by simpa using hr, 1, by simp, by simp [hw0]⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let y : ℂ := w / (‖w‖ : ℂ)
    have hy_norm : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
    let x : ℂ := w - y
    have hx_eq : x = ((‖w‖ - 1 : ℝ) : ℂ) * y := by
      dsimp [x, y]
      have hw_ne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw_pos.ne'
      push_cast
      field_simp [hw_ne]
    have hx_norm : ‖x‖ ≤ r := by
      rw [hx_eq, norm_mul, hy_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    exact ⟨x, hx_norm, y, mem_unitCircle_iff.mpr hy_norm, sub_add_cancel w y⟩

private lemma exists_fin_unitCircle_sum_eq (k : ℕ) {w : ℂ} (hw : ‖w‖ ≤ (k : ℝ) + 2) :
    ∃ ζ : Fin (k + 2) → ℂ, (∀ i, ζ i ∈ unitCircle) ∧ ∑ i, ζ i = w := by
  induction k generalizing w with
  | zero =>
    obtain ⟨u, hu, v, hv, huv⟩ := exists_unitCircle_add_eq_of_norm_le_two (by simpa using hw)
    refine ⟨![u, v], fun i ↦ by fin_cases i <;> assumption, ?_⟩
    simpa [Fin.sum_univ_two] using huv
  | succ k ih =>
    have hr : (1 : ℝ) ≤ (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hw' : ‖w‖ ≤ ((k : ℝ) + 2) + 1 := by push_cast at hw ⊢; linarith
    obtain ⟨x, hx_norm, y, hy, hxy⟩ := exists_closedBall_add_unitCircle hr hw'
    obtain ⟨ζ, hζ, hx_sum⟩ := ih hx_norm
    refine ⟨Fin.snoc ζ y, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using hy
      · simpa [Fin.snoc_castSucc] using hζ j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hx_sum, hxy]

/-- If `(H j)_{j ∈ ℕ}` is a sequence of dense subsets of `unitCircle`, then `⋃ k ≥ 1, setSum H k`
is dense in `ℂ`. -/
theorem dense_set_sum {H : ℕ → Set ℂ}
    (hH : ∀ j : ℕ, H j ⊆ unitCircle ∧ unitCircle ⊆ closure (H j)) :
    Dense (⋃ k ≥ 1, setSum H k) := by
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge ‖w‖
  have hw_bd : ‖w‖ ≤ (k : ℝ) + 2 := by linarith
  obtain ⟨ζ, hζ, hζ_sum⟩ := exists_fin_unitCircle_sum_eq k hw_bd
  have hpos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have hεk : 0 < ε / ((k + 2 : ℕ) : ℝ) := div_pos hε hpos
  have hpick : ∀ i : Fin (k + 2), ∃ z ∈ H i.1, dist z (ζ i) < ε / ((k + 2 : ℕ) : ℝ) := by
    intro i
    have hcl : ζ i ∈ closure (H i.1) := (hH i.1).2 (hζ i)
    obtain ⟨z, hzH, hzd⟩ := Metric.mem_closure_iff.mp hcl (ε / ((k + 2 : ℕ) : ℝ)) hεk
    exact ⟨z, hzH, by simpa [dist_comm] using hzd⟩
  choose h hhH hhdist using hpick
  refine ⟨∑ i : Fin (k + 2), h i, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← hζ_sum, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i : Fin (k + 2), (h i - ζ i)‖
        ≤ ∑ i : Fin (k + 2), ‖h i - ζ i‖ := norm_sum_le _ _
      _ < ∑ _i : Fin (k + 2), (ε / ((k + 2 : ℕ) : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          simpa [dist_eq_norm] using hhdist i
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hpos.ne']
  · exact mem_iUnion₂.mpr ⟨k + 2, by omega, ⟨h, hhH, rfl⟩⟩

end MinkowskiSum

/-! ### Density and `1`-net properties of `{0, 1}_N[\zeta]` -/

section CircleGroupDensity

private lemma dense_powers_from_of_addOrderOf_eq_zero {ζ : ℂ}
    {α : AddCircle (1 : ℝ)}
    (hα : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero α : ℂ) = ζ)
    (hord : addOrderOf α = 0) (M : ℕ) :
    unitCircle ⊆ closure {z : ℂ | ∃ n : ℕ, M ≤ n ∧ z = ζ ^ n} := by
  have hdense_add : Dense (range fun k : ℕ ↦ M • α + k • α) :=
    AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hord (M • α)
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hdense_circ : Dense (e '' range fun k : ℕ ↦ M • α + k • α) :=
    e.surjective.denseRange.dense_image e.continuous hdense_add
  intro w hw
  have hw_norm : ‖w‖ = 1 := mem_unitCircle_iff.mp hw
  let w' : Circle := ⟨w, by
    change w ∈ Metric.sphere (0 : ℂ) 1
    simpa [Metric.mem_sphere, dist_zero_right] using hw_norm⟩
  have hw'_cl : w' ∈ closure (e '' range fun k : ℕ ↦ M • α + k • α) := hdense_circ w'
  rw [Metric.mem_closure_iff] at hw'_cl ⊢
  intro δ hδ
  obtain ⟨y, hy_img, hy_dist⟩ := hw'_cl δ hδ
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hy_img
  have hpow : (e (M • α + k • α) : ℂ) = ζ ^ (M + k) := by
    rw [AddCircle.homeomorphCircle_apply, ← add_nsmul, AddCircle.toCircle_nsmul]
    simp only [Circle.coe_pow]
    congr 1
    simpa [e, AddCircle.homeomorphCircle_apply] using hα
  refine ⟨ζ ^ (M + k), ⟨M + k, Nat.le_add_right M k, rfl⟩, ?_⟩
  rw [← hpow]
  exact hy_dist

private lemma exists_distinct_powers_approx {ζ : ℂ} (hζ : ζ ∈ unitCircle)
    {α : AddCircle (1 : ℝ)}
    (hα : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero α : ℂ) = ζ)
    (hord : addOrderOf α = 0) (N : ℕ) (k : ℕ) (n : Fin k → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Fin k → ℕ, StrictMono m ∧ (∀ i, N ≤ m i) ∧
      ∀ i, ‖ζ ^ (m i) - ζ ^ (n i)‖ < ε := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨m₀, hm₀_mono, hm₀_ge, hm₀_dist⟩ := ih (fun i ↦ n i.castSucc)
    let M : ℕ := match k with
      | 0 => N
      | k' + 1 => max N (m₀ ⟨k', Nat.lt_succ_self k'⟩ + 1)
    have hcl := dense_powers_from_of_addOrderOf_eq_zero hα hord M
    have hpow_mem : ζ ^ n (Fin.last k) ∈ unitCircle := by
      rw [mem_unitCircle_iff, norm_pow, mem_unitCircle_iff.mp hζ, one_pow]
    obtain ⟨_, ⟨mk, hmk_ge, rfl⟩, hmk_dist⟩ :=
      Metric.mem_closure_iff.mp (hcl hpow_mem) ε hε
    refine ⟨Fin.snoc m₀ mk, ?_, ?_, ?_⟩
    · intro a b hab
      refine Fin.lastCases ?_ (fun a' ha ↦ ?_) a hab
      · intro hlt
        exact absurd hlt (Fin.le_last b).not_gt
      · refine Fin.lastCases ?_ (fun b' hab' ↦ ?_) b ha
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          cases k with
          | zero => exact Fin.elim0 a'
          | succ k' =>
            have hle : m₀ a' ≤ m₀ ⟨k', Nat.lt_succ_self k'⟩ :=
              hm₀_mono.monotone (Nat.le_of_lt_succ a'.2)
            have hlt : m₀ a' < max N (m₀ ⟨k', Nat.lt_succ_self k'⟩ + 1) :=
              lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
            exact hlt.trans_le hmk_ge
        · simp only [Fin.snoc_castSucc]
          exact hm₀_mono (Fin.castSucc_lt_castSucc_iff.mp hab')
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last]
        cases k with
        | zero => exact hmk_ge
        | succ k' => exact (le_max_left _ _).trans hmk_ge
      · simp only [Fin.snoc_castSucc]
        exact hm₀_ge i'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa [Fin.snoc_last, dist_eq_norm, norm_sub_rev] using hmk_dist
      · simpa [Fin.snoc_castSucc] using hm₀_dist i'

private lemma eChar_one_div_three_pow_three : eChar (1 / 3 : ℂ) ^ 3 = 1 := by
  rw [eChar_def, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Real.pi * Complex.I * (1 / 3 : ℂ)) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma eChar_two_div_three_pow_three : eChar (2 / 3 : ℂ) ^ 3 = 1 := by
  rw [eChar_def, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Real.pi * Complex.I * (2 / 3 : ℂ)) =
      (2 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eChar_half : eChar (1 / 2 : ℂ) = -1 := by
  rw [eChar_def, show (2 : ℂ) * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

private lemma eChar_quarter : eChar (1 / 4 : ℂ) = Complex.I := by
  rw [eChar_def, show (2 : ℂ) * Real.pi * Complex.I * (1 / 4) = (Real.pi / 2 : ℂ) * Complex.I by
    ring, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private lemma eChar_rat_eq_one_cases {r : ℚ} (hr : r.den ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    eChar (r : ℂ) ∈
      ({1, -1, Complex.I, -Complex.I, eChar (1 / 3), -eChar (1 / 3),
        eChar (2 / 3), -eChar (2 / 3)} : Set ℂ) := by
  have heq_fract : eChar (r : ℂ) = eChar ((Int.fract r : ℚ) : ℂ) := by
    have hsplit : (r : ℂ) = ((⌊r⌋ : ℤ) : ℂ) + ((Int.fract r : ℚ) : ℂ) := by
      exact_mod_cast (Int.floor_add_fract r).symm
    rw [hsplit, eChar_add, eChar_int, one_mul]
  rw [heq_fract]
  set f : ℚ := Int.fract r
  have hf_num_nonneg : 0 ≤ f.num := Rat.num_nonneg.mpr (Int.fract_nonneg r)
  have hf_num_lt : f.num < f.den := by
    have h : f < 1 := Int.fract_lt_one r
    rw [← Rat.num_div_den f, div_lt_one (by exact_mod_cast f.den_pos)] at h
    exact_mod_cast h
  have hden_mem : f.den ∈ ({1, 2, 3, 4, 6} : Set ℕ) := Rat.den_intFract r ▸ hr
  have hf_eq : f = (f.num : ℚ) / (f.den : ℚ) := (Rat.num_div_den f).symm
  have hneg_half : eChar (-(1 / 2 : ℂ)) = -1 := by
    have h1 := eChar_add (1 / 2 : ℂ) (-(1 / 2 : ℂ))
    rw [add_neg_cancel, eChar_zero, eChar_half] at h1
    exact mul_left_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0) (by linear_combination -h1)
  have h_e12 : eChar ((1 / 2 : ℚ) : ℂ) = -1 := by push_cast; exact eChar_half
  have h_e14 : eChar ((1 / 4 : ℚ) : ℂ) = Complex.I := by push_cast; exact eChar_quarter
  have h_e34 : eChar ((3 / 4 : ℚ) : ℂ) = -Complex.I := by
    have hsplit : ((3 / 4 : ℚ) : ℂ) = (1 / 2 : ℂ) + (1 / 4 : ℂ) := by push_cast; ring
    rw [hsplit, eChar_add, eChar_half, eChar_quarter]; ring
  have h_e16 : eChar ((1 / 6 : ℚ) : ℂ) = -eChar (2 / 3) := by
    have hsplit : ((1 / 6 : ℚ) : ℂ) = (2 / 3 : ℂ) + (-(1 / 2 : ℂ)) := by push_cast; ring
    rw [hsplit, eChar_add, hneg_half, mul_neg_one]
  have h_e56 : eChar ((5 / 6 : ℚ) : ℂ) = -eChar (1 / 3) := by
    have hsplit : ((5 / 6 : ℚ) : ℂ) = (1 / 3 : ℂ) + (1 / 2 : ℂ) := by push_cast; ring
    rw [hsplit, eChar_add, eChar_half, mul_neg_one]
  rcases hden_mem with h | h | h | h | h
  · have hn : f.num = 0 := by omega
    rw [show f = 0 by rw [hf_eq, hn]; norm_num]; simp
  · have h2 : f.den = 2 := h
    have hn : f.num = 0 ∨ f.num = 1 := by omega
    rcases hn with hn | hn
    · rw [show f = 0 by rw [hf_eq, hn]; norm_num]; simp
    · rw [show f = 1 / 2 by rw [hf_eq, hn, h2]; norm_num, h_e12]; simp
  · have h3 : f.den = 3 := h
    have hn : f.num = 0 ∨ f.num = 1 ∨ f.num = 2 := by omega
    rcases hn with hn | hn | hn
    · rw [show f = 0 by rw [hf_eq, hn]; norm_num]; simp
    · rw [show f = 1 / 3 by rw [hf_eq, hn, h3]; norm_num]; simp
    · rw [show f = 2 / 3 by rw [hf_eq, hn, h3]; norm_num]; simp
  · have h4 : f.den = 4 := h
    have hn : f.num = 0 ∨ f.num = 1 ∨ f.num = 2 ∨ f.num = 3 := by omega
    rcases hn with hn | hn | hn | hn
    · rw [show f = 0 by rw [hf_eq, hn]; norm_num]; simp
    · rw [show f = 1 / 4 by rw [hf_eq, hn, h4]; norm_num, h_e14]; simp
    · rw [show f = 1 / 2 by rw [hf_eq, hn, h4]; norm_num, h_e12]; simp
    · rw [show f = 3 / 4 by rw [hf_eq, hn, h4]; norm_num, h_e34]; simp
  · have h6 : f.den = 6 := by simpa using h
    have hn : f.num = 0 ∨ f.num = 1 ∨ f.num = 2 ∨ f.num = 3 ∨ f.num = 4 ∨ f.num = 5 := by omega
    rcases hn with hn | hn | hn | hn | hn | hn
    · rw [show f = 0 by rw [hf_eq, hn]; norm_num]; simp
    · rw [show f = 1 / 6 by rw [hf_eq, hn, h6]; norm_num, h_e16]; simp
    · rw [show f = 1 / 3 by rw [hf_eq, hn, h6]; norm_num]; simp
    · rw [show f = 1 / 2 by rw [hf_eq, hn, h6]; norm_num, h_e12]; simp
    · rw [show f = 2 / 3 by rw [hf_eq, hn, h6]; norm_num]; simp
    · rw [show f = 5 / 6 by rw [hf_eq, hn, h6]; norm_num, h_e56]; simp

private lemma three_lt_den_two_mul_of_not_mem {r : ℚ}
    (hr : r.den ∉ ({1, 2, 3, 4, 6} : Set ℕ)) : 3 < (2 * r).den := by
  by_contra hle
  push Not at hle
  let q : ℚ := 2 * r
  have hq : q.den ≤ 3 := hle
  have hdiv : r.den ∣ 2 * q.den := by
    have hmul : ((2 * q.den : ℕ) : ℚ) * r = (q.num : ℚ) := by
      have : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      push_cast; dsimp [q] at this ⊢; linarith
    have hrat : r = Rat.divInt q.num ((2 * q.den : ℕ) : ℤ) := by
      rw [Rat.divInt_eq_div]
      have hne : ((2 * q.den : ℕ) : ℚ) ≠ 0 := by positivity
      exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact_mod_cast hmul)
    have h1 : ((Rat.divInt q.num (2 * (q.den : ℤ))).den : ℤ) ∣ 2 * (q.den : ℤ) :=
      Rat.den_dvd q.num (2 * q.den)
    have hrat' : r = Rat.divInt q.num (2 * (q.den : ℤ)) := by simpa using hrat
    rw [← hrat'] at h1
    exact_mod_cast h1
  have hq_pos : 0 < q.den := q.den_pos
  have hcases : q.den = 1 ∨ q.den = 2 ∨ q.den = 3 := by omega
  rcases hcases with hq1 | hq2 | hq3
  · rw [hq1, mul_one] at hdiv
    have hle2 : r.den ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have hpos : 0 < r.den := r.den_pos
    have : r.den = 1 ∨ r.den = 2 := by omega
    rcases this with hd | hd <;> apply hr <;> simp [hd]
  · rw [hq2] at hdiv
    have hle4 : r.den ≤ 4 := Nat.le_of_dvd (by decide) hdiv
    have hpos : 0 < r.den := r.den_pos
    have hne3 : r.den ≠ 3 := by intro h3; rw [h3] at hdiv; norm_num at hdiv
    have : r.den = 1 ∨ r.den = 2 ∨ r.den = 4 := by omega
    rcases this with hd | hd | hd <;> apply hr <;> simp [hd]
  · rw [hq3] at hdiv
    have hle6 : r.den ≤ 6 := Nat.le_of_dvd (by decide) hdiv
    have hpos : 0 < r.den := r.den_pos
    have hne4 : r.den ≠ 4 := by intro h4; rw [h4] at hdiv; norm_num at hdiv
    have hne5 : r.den ≠ 5 := by intro h5; rw [h5] at hdiv; norm_num at hdiv
    have : r.den = 1 ∨ r.den = 2 ∨ r.den = 3 ∨ r.den = 6 := by omega
    rcases this with hd | hd | hd | hd <;> apply hr <;> simp [hd]

private lemma sum_Ico_one_pow_eq_neg_one {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hζ1 : ζ ≠ 1)
    (hζm : ζ ^ m = 1) : (∑ j ∈ Finset.Ico 1 m, ζ ^ j) = -1 := by
  have hgeom : (∑ j ∈ Finset.range m, ζ ^ j) = 0 := by
    have h := mul_geom_sum ζ m
    rw [hζm, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ1)
  have hsplit : (∑ j ∈ Finset.range m, ζ ^ j) = ζ ^ 0 + ∑ j ∈ Finset.Ico 1 m, ζ ^ j := by
    rw [Finset.range_eq_Ico, ← Finset.sum_eq_sum_Ico_succ_bot hm]
  rw [pow_zero] at hsplit
  linear_combination hgeom - hsplit

private lemma realize_int_add_int_pow_of_root {ζ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hζ1 : ζ ≠ 1) (hζm : ζ ^ m = 1) (N : ℕ) (a₀ a₁ : ℤ) :
    ((a₀ : ℂ) + (a₁ : ℂ) * ζ) ∈ zeroOneFinSums N ζ := by
  have hm1 : 1 ≤ m := by omega
  have hneg1 : (∑ j ∈ Finset.Ico 1 m, ζ ^ j) = -1 := sum_Ico_one_pow_eq_neg_one hm1 hζ1 hζm
  have hnegζ : (∑ j ∈ Finset.Ico 2 (m + 1), ζ ^ j) = -ζ := by
    have hshift : Finset.Ico 2 (m + 1) = (Finset.Ico 1 m).image (· + 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; omega
    rw [hshift, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    have hcongr : ∀ t ∈ Finset.Ico 1 m, ζ ^ (t + 1) = ζ * ζ ^ t := fun t _ ↦ pow_succ' ζ t
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hneg1, mul_neg_one]
  let block : ℕ → Finset ℕ := fun k ↦
    if k < N + a₀.natAbs then
      if 0 ≤ a₀ then {2 * m * k} else Finset.Ico (2 * m * k + 1) (2 * m * k + m)
    else
      if 0 ≤ a₁ then {2 * m * k + 1} else Finset.Ico (2 * m * k + 2) (2 * m * k + m + 1)
  let s : Finset ℕ := (Finset.Ico N (N + a₀.natAbs + a₁.natAbs)).biUnion block
  rw [mem_zeroOneFinSums_iff]
  refine ⟨s, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_biUnion] at hj
    obtain ⟨k, hk, hjk⟩ := hj
    rw [Finset.mem_Ico] at hk
    dsimp [block] at hjk
    split_ifs at hjk
    · rw [Finset.mem_singleton] at hjk; nlinarith [hk.1]
    · rw [Finset.mem_Ico] at hjk; nlinarith [hk.1, hjk.1]
    · rw [Finset.mem_singleton] at hjk; nlinarith [hk.1]
    · rw [Finset.mem_Ico] at hjk; nlinarith [hk.1, hjk.1]
  · have hdisj :
        (Finset.Ico N (N + a₀.natAbs + a₁.natAbs : ℕ) : Set ℕ).PairwiseDisjoint block := by
      intro k₁ _ k₂ _ hne
      change Disjoint (block k₁) (block k₂)
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      have hsub : ∀ k j, j ∈ block k → 2 * m * k ≤ j ∧ j < 2 * m * (k + 1) := by
        intro k j hj
        dsimp [block] at hj
        split_ifs at hj
        · rw [Finset.mem_singleton] at hj; subst hj; exact ⟨le_rfl, by nlinarith⟩
        · rw [Finset.mem_Ico] at hj; exact ⟨by omega, by nlinarith⟩
        · rw [Finset.mem_singleton] at hj; subst hj; exact ⟨by omega, by nlinarith⟩
        · rw [Finset.mem_Ico] at hj; exact ⟨by omega, by nlinarith⟩
      obtain ⟨h1l, h1r⟩ := hsub k₁ j hj₁
      obtain ⟨h2l, h2r⟩ := hsub k₂ j hj₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : 2 * m * (k₁ + 1) ≤ 2 * m * k₂ := Nat.mul_le_mul_left (2 * m) hlt; omega
      · have : 2 * m * (k₂ + 1) ≤ 2 * m * k₁ := Nat.mul_le_mul_left (2 * m) hlt; omega
    rw [Finset.sum_biUnion hdisj]
    have hsplit_ico : Finset.Ico N (N + a₀.natAbs + a₁.natAbs) =
        Finset.Ico N (N + a₀.natAbs) ∪
          Finset.Ico (N + a₀.natAbs) (N + a₀.natAbs + a₁.natAbs) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_ico : Disjoint (Finset.Ico N (N + a₀.natAbs))
        (Finset.Ico (N + a₀.natAbs) (N + a₀.natAbs + a₁.natAbs)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Ico] at hk1 hk2; omega
    rw [hsplit_ico, Finset.sum_union hdisj_ico]
    have hpow_2mk : ∀ k : ℕ, ζ ^ (2 * m * k) = 1 := fun k ↦ by
      rw [show 2 * m * k = m * (2 * k) by ring, pow_mul, hζm, one_pow]
    have hsum0 : (∑ k ∈ Finset.Ico N (N + a₀.natAbs), ∑ j ∈ block k, ζ ^ j) = (a₀ : ℂ) := by
      by_cases ha : 0 ≤ a₀
      · have hterm : ∀ k ∈ Finset.Ico N (N + a₀.natAbs), (∑ j ∈ block k, ζ ^ j) = 1 := by
          intro k hk; rw [Finset.mem_Ico] at hk; dsimp [block]
          rw [ite_eq_left hk.2, ite_eq_left ha, Finset.sum_singleton, hpow_2mk]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
          show N + a₀.natAbs - N = a₀.natAbs by omega, nsmul_eq_mul, mul_one]
        have ha_eq : ((a₀.natAbs : ℤ) : ℂ) = (a₀ : ℂ) := by
          exact_mod_cast Int.natAbs_of_nonneg ha
        simpa using ha_eq
      · have hterm : ∀ k ∈ Finset.Ico N (N + a₀.natAbs), (∑ j ∈ block k, ζ ^ j) = -1 := by
          intro k hk; rw [Finset.mem_Ico] at hk; dsimp [block]
          rw [ite_eq_left hk.2, ite_eq_right ha]
          have hshift : Finset.Ico (2 * m * k + 1) (2 * m * k + m) =
              (Finset.Ico 1 m).image (2 * m * k + ·) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_image]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨j - 2 * m * k, ⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; omega
          rw [hshift, Finset.sum_image (fun x _ y _ h ↦ by omega)]
          have hcongr : ∀ t ∈ Finset.Ico 1 m, ζ ^ (2 * m * k + t) = ζ ^ t := fun t _ ↦ by
            rw [pow_add, hpow_2mk, one_mul]
          rw [Finset.sum_congr rfl hcongr, hneg1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
          show N + a₀.natAbs - N = a₀.natAbs by omega, nsmul_eq_mul, mul_neg_one]
        have ha_eq : -(a₀.natAbs : ℤ) = a₀ := by omega
        exact_mod_cast ha_eq
    have hsum1 : (∑ k ∈ Finset.Ico (N + a₀.natAbs) (N + a₀.natAbs + a₁.natAbs),
        ∑ j ∈ block k, ζ ^ j) = (a₁ : ℂ) * ζ := by
      by_cases ha : 0 ≤ a₁
      · have hterm : ∀ k ∈ Finset.Ico (N + a₀.natAbs) (N + a₀.natAbs + a₁.natAbs),
            (∑ j ∈ block k, ζ ^ j) = ζ := by
          intro k hk; rw [Finset.mem_Ico] at hk; dsimp [block]
          rw [ite_eq_right (by omega : ¬k < N + a₀.natAbs), ite_eq_left ha, Finset.sum_singleton,
            pow_add, hpow_2mk, one_mul, pow_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
          show N + a₀.natAbs + a₁.natAbs - (N + a₀.natAbs) = a₁.natAbs by omega, nsmul_eq_mul]
        congr 1
        have ha_eq : ((a₁.natAbs : ℤ) : ℂ) = (a₁ : ℂ) := by
          exact_mod_cast Int.natAbs_of_nonneg ha
        simpa using ha_eq
      · have hterm : ∀ k ∈ Finset.Ico (N + a₀.natAbs) (N + a₀.natAbs + a₁.natAbs),
            (∑ j ∈ block k, ζ ^ j) = -ζ := by
          intro k hk; rw [Finset.mem_Ico] at hk; dsimp [block]
          rw [ite_eq_right (by omega : ¬k < N + a₀.natAbs), ite_eq_right ha]
          have hshift : Finset.Ico (2 * m * k + 2) (2 * m * k + m + 1) =
              (Finset.Ico 2 (m + 1)).image (2 * m * k + ·) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_image]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨j - 2 * m * k, ⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; omega
          rw [hshift, Finset.sum_image (fun x _ y _ h ↦ by omega)]
          have hcongr : ∀ t ∈ Finset.Ico 2 (m + 1), ζ ^ (2 * m * k + t) = ζ ^ t := fun t _ ↦ by
            rw [pow_add, hpow_2mk, one_mul]
          rw [Finset.sum_congr rfl hcongr, hnegζ]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
          show N + a₀.natAbs + a₁.natAbs - (N + a₀.natAbs) = a₁.natAbs by omega, nsmul_eq_mul,
          mul_neg]
        have ha_eq : -(a₁.natAbs : ℤ) = a₁ := by omega
        have ha_c : -((a₁.natAbs : ℂ)) = (a₁ : ℂ) := by exact_mod_cast ha_eq
        calc
          -((a₁.natAbs : ℂ) * ζ) = (-((a₁.natAbs : ℂ))) * ζ := by ring
          _ = (a₁ : ℂ) * ζ := by rw [ha_c]
    rw [hsum0, hsum1]

private lemma realize_int_plus_nat_cos_in_zeroOneFinSums {ζ : ℂ} {m : ℕ} (hm : 3 ≤ m)
    (hζ1 : ζ ≠ 1) (hζm : ζ ^ m = 1) (N : ℕ) (a : ℤ) (b : ℕ) :
    ((a : ℂ) + (b : ℂ) * (ζ + ζ ^ (m - 1))) ∈ zeroOneFinSums N ζ := by
  have h1 := realize_int_add_int_pow_of_root (by omega : 2 ≤ m) hζ1 hζm N a (b : ℤ)
  rw [mem_zeroOneFinSums_iff] at h1
  obtain ⟨S₁, hS₁_ge, hS₁_eq⟩ := h1
  let M : ℕ := max N (S₁.sup id + 1)
  have hdisj : Disjoint S₁ ((Finset.Ico M (M + b)).image (fun k ↦ k * m + (m - 1))) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_image] at hj2
    obtain ⟨k, hk, rfl⟩ := hj2
    rw [Finset.mem_Ico] at hk
    have hj_le : k * m + (m - 1) ≤ S₁.sup id := Finset.le_sup (f := id) hj1
    have hsup_lt : S₁.sup id < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right N _)
    have hk_le : M ≤ k * m + (m - 1) := le_trans hk.1 (by nlinarith)
    omega
  let S₂ : Finset ℕ := (Finset.Ico M (M + b)).image (fun k ↦ k * m + (m - 1))
  rw [mem_zeroOneFinSums_iff]
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_union] at hj
    rcases hj with hj1 | hj2
    · exact hS₁_ge j hj1
    · rw [Finset.mem_image] at hj2
      obtain ⟨k, hk, rfl⟩ := hj2
      rw [Finset.mem_Ico] at hk
      exact (le_max_left N _).trans (hk.1.trans (by nlinarith))
  · have hinj : Function.Injective (fun k ↦ k * m + (m - 1)) := fun x y h ↦ by
      have : x * m = y * m := by nlinarith
      exact mul_right_cancel₀ (by omega : m ≠ 0) this
    have hsum2 : (∑ j ∈ S₂, ζ ^ j) = (b : ℂ) * ζ ^ (m - 1) := by
      dsimp [S₂]
      rw [Finset.sum_image fun x _ y _ h ↦ hinj h]
      have hterm : ∀ k ∈ Finset.Ico M (M + b), ζ ^ (k * m + (m - 1)) = ζ ^ (m - 1) := by
        intro k _
        rw [pow_add, mul_comm k m, pow_mul, hζm, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        show M + b - M = b by omega, nsmul_eq_mul]
    rw [Finset.sum_union hdisj, ← hS₁_eq, hsum2]
    push_cast
    ring

private lemma dense_real_zeroOneFinSums_of_root {ζ : ℂ} {m : ℕ} (hm : 3 ≤ m)
    (hζ1 : ζ ≠ 1) (hζm : ζ ^ m = 1) {c : ℝ} (hc_irr : Irrational c)
    (hc_eq : (c : ℂ) = ζ + ζ ^ (m - 1)) (N : ℕ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ zeroOneFinSums N ζ, ‖s - (x : ℂ)‖ < ε := by
  have hord : addOrderOf (c : AddCircle (1 : ℝ)) = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hc_irr
  have hdense := AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hord
    (0 : AddCircle (1 : ℝ))
  have hcl : (x : AddCircle (1 : ℝ)) ∈
      closure (range fun b : ℕ ↦ (0 : AddCircle (1 : ℝ)) + b • (c : AddCircle (1 : ℝ))) :=
    hdense _
  have hmem : ∃ b : ℕ, ∃ a : ℤ, |(a : ℝ) + (b : ℝ) * c - x| < ε := by
    have hball : (x : AddCircle (1 : ℝ)) ∈
        closure (range fun b : ℕ ↦ ((b * c : ℝ) : AddCircle (1 : ℝ))) := by
      simpa [zero_add, nsmul_eq_mul, AddCircle.coe_nsmul] using hcl
    rw [Metric.mem_closure_iff] at hball
    obtain ⟨_, ⟨b, rfl⟩, hdist⟩ := hball ε hε
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, inv_one, one_mul, mul_one]
      at hdist
    refine ⟨b, round (x - (b : ℝ) * c), ?_⟩
    have heq : (round (x - (b : ℝ) * c) : ℝ) + (b : ℝ) * c - x =
        -((x - (b : ℝ) * c) - round (x - (b : ℝ) * c)) := by ring
    rwa [heq, abs_neg]
  obtain ⟨b, a, hab⟩ := hmem
  refine ⟨(a : ℂ) + (b : ℂ) * (ζ + ζ ^ (m - 1)),
    realize_int_plus_nat_cos_in_zeroOneFinSums hm hζ1 hζm N a b, ?_⟩
  rw [← hc_eq]
  have hsub : ((a : ℂ) + (b : ℂ) * (c : ℂ)) - (x : ℂ) =
      (((a : ℝ) + (b : ℝ) * c - x : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  exact hab

/-- For `ζ ∈ unitCircle` outside `{±1, ±i, ±ω, ±ω²}` (with `ω = eChar (1/3)`) and any `N : ℕ`,
`zeroOneFinSums N ζ` is dense in `ℂ`. -/
theorem circle_group_ae_Z_density {ζ : ℂ} (hζ : ζ ∈ unitCircle)
    (hζ_exc : ζ ∉ ({1, -1, Complex.I, -Complex.I, eChar (1 / 3), -eChar (1 / 3),
      eChar (2 / 3), -eChar (2 / 3)} : Set ℂ))
    (N : ℕ) : Dense (zeroOneFinSums N ζ) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ
  have hζ1 : ζ ≠ 1 := fun h ↦ hζ_exc (by simp [h])
  have hζneg1 : ζ ≠ -1 := fun h ↦ hζ_exc (by simp [h])
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let u : Circle := ⟨ζ, by
    change ζ ∈ Metric.sphere (0 : ℂ) 1
    simpa [Metric.mem_sphere, dist_zero_right] using hζ_norm⟩
  let α : AddCircle (1 : ℝ) := e.symm u
  have hα : (e α : ℂ) = ζ := by
    have he : e α = u := e.apply_symm_apply u
    rw [he]
  by_cases hord : addOrderOf α = 0
  · rw [Metric.dense_iff]
    intro w ε hε
    let H : ℕ → Set ℂ := fun _ ↦ {z : ℂ | ∃ n : ℕ, N ≤ n ∧ z = ζ ^ n}
    have hH : ∀ j : ℕ, H j ⊆ unitCircle ∧ unitCircle ⊆ closure (H j) := by
      intro j
      refine ⟨?_, dense_powers_from_of_addOrderOf_eq_zero hα hord N⟩
      rintro _ ⟨n, _, rfl⟩
      rw [mem_unitCircle_iff, norm_pow, hζ_norm, one_pow]
    have hds := Metric.dense_iff.mp (dense_set_sum hH) w (ε / 2) (half_pos hε)
    obtain ⟨z₀, hz₀_dist, hz₀_mem⟩ := hds
    rw [mem_iUnion₂] at hz₀_mem
    obtain ⟨k, hk_ge, hfn, hfn_mem, rfl⟩ := hz₀_mem
    have hn_pick : ∀ i : Fin k, ∃ n : ℕ, N ≤ n ∧ hfn i = ζ ^ n := fun i ↦ hfn_mem i
    choose n hn_ge hn_eq using hn_pick
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    obtain ⟨m, hm_mono, hm_ge, hm_dist⟩ :=
      exists_distinct_powers_approx hζ hα hord N k n (div_pos (half_pos hε) hk_pos)
    let s : Finset ℕ := Finset.univ.image m
    refine ⟨∑ j ∈ s, ζ ^ j, ?_, ?_⟩
    · have hsum_s : (∑ j ∈ s, ζ ^ j) = ∑ i : Fin k, ζ ^ m i :=
        Finset.sum_image fun i₁ _ i₂ _ h ↦ hm_mono.injective h
      have hsum_n : (∑ i : Fin k, hfn i) = ∑ i : Fin k, ζ ^ n i :=
        Finset.sum_congr rfl fun i _ ↦ hn_eq i
      rw [Metric.mem_ball, dist_eq_norm, hsum_s]
      have htri : ‖(∑ i : Fin k, ζ ^ m i) - w‖ ≤
          ‖∑ i : Fin k, (ζ ^ m i - ζ ^ n i)‖ + ‖(∑ i : Fin k, hfn i) - w‖ := by
        rw [hsum_n]
        have hsplit : (∑ i : Fin k, ζ ^ m i) - w =
            (∑ i : Fin k, (ζ ^ m i - ζ ^ n i)) + ((∑ i : Fin k, ζ ^ n i) - w) := by
          rw [Finset.sum_sub_distrib]
          ring
        rw [hsplit]
        exact norm_add_le _ _
      have h1 : ‖∑ i : Fin k, (ζ ^ m i - ζ ^ n i)‖ < ε / 2 := by
        calc
          ‖∑ i : Fin k, (ζ ^ m i - ζ ^ n i)‖
            ≤ ∑ i : Fin k, ‖ζ ^ m i - ζ ^ n i‖ := norm_sum_le _ _
          _ < ∑ _i : Fin k, (ε / 2 / (k : ℝ)) := by
              have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
                rw [Finset.univ_nonempty_iff]
                exact ⟨⟨0, by omega⟩⟩
              exact Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hm_dist i
          _ = ε / 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hk_pos.ne']
      have h2 : ‖(∑ i : Fin k, hfn i) - w‖ < ε / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz₀_dist
      linarith
    · rw [mem_zeroOneFinSums_iff]
      refine ⟨s, ?_, rfl⟩
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨i, _, rfl⟩ := hj
      exact hm_ge i
  · set m : ℕ := addOrderOf α
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hord
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective α
    have hm_coe : ((m : ℝ) * x : AddCircle (1 : ℝ)) = 0 := by
      have hmα : m • α = 0 := addOrderOf_nsmul_eq_zero α
      rw [← hx, ← AddCircle.coe_nsmul, nsmul_eq_mul] at hmα
      exact hmα
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hm_coe
    rw [zsmul_eq_mul, mul_one] at hk
    let r : ℚ := (k : ℚ) / (m : ℚ)
    have hr_real : (r : ℝ) = x := by
      dsimp [r]
      push_cast
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      exact (div_eq_iff hm0).mpr (by rw [mul_comm]; exact hk)
    have hζ_eChar : ζ = eChar (r : ℂ) := by
      rw [← hα, ← hx, ← hr_real, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, eChar_def]
      congr 1
      push_cast
      ring
    have hr_den : r.den ∉ ({1, 2, 3, 4, 6} : Set ℕ) := by
      intro hmem
      apply hζ_exc
      rw [hζ_eChar]
      exact eChar_rat_eq_one_cases hmem
    have hq_den : 3 < (2 * r).den := three_lt_den_two_mul_of_not_mem hr_den
    have hcos_irr : Irrational (Real.cos (((2 * r : ℚ) : ℝ) * Real.pi)) :=
      irrational_cos_rat_mul_pi hq_den
    let c : ℝ := 2 * Real.cos (((2 * r : ℚ) : ℝ) * Real.pi)
    have hc_irr : Irrational c := by
      simpa [c] using hcos_irr.ratCast_mul (by norm_num : (2 : ℚ) ≠ 0)
    have hζm : ζ ^ m = 1 := by
      have hu : u ^ m = 1 := by
        have h1 : e (m • α) = (e α) ^ m := by
          simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_nsmul]
        have h2 : m • α = 0 := addOrderOf_nsmul_eq_zero α
        rw [h2, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero,
          e.apply_symm_apply u] at h1
        exact h1.symm
      have h3 := congrArg (fun x : Circle ↦ (x : ℂ)) hu
      rw [Circle.coe_pow, Circle.coe_one] at h3
      exact h3
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt3
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with hm1 | hm2
      · rw [hm1, pow_one] at hζm
        exact hζ1 hζm
      · rw [hm2] at hζm
        have hfac : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζm
        rcases mul_eq_zero.mp hfac with hs1 | hs2
        · exact hζ1 (sub_eq_zero.mp hs1)
        · exact hζneg1 (eq_neg_of_add_eq_zero_left hs2)
    have hc_eq : (c : ℂ) = ζ + ζ ^ (m - 1) := by
      have hinv : ζ ^ (m - 1) = ζ⁻¹ := by
        have hne0 : ζ ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hζ_norm
          norm_num at hζ_norm
        apply mul_left_cancel₀ hne0
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m), hζm, mul_inv_cancel₀ hne0]
      have hconj : ζ⁻¹ = starRingEnd ℂ ζ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ_norm, one_pow, inv_one,
          Complex.ofReal_one, mul_one]
      have hre : ζ.re = Real.cos (((2 * r : ℚ) : ℝ) * Real.pi) := by
        rw [hζ_eChar, eChar_def]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
            ((((2 * r : ℚ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      rw [hinv, hconj, Complex.add_conj, hre]
    have hζ_im : ζ.im ≠ 0 := by
      intro him
      have hsq : ζ.re ^ 2 = 1 := by
        have hnsq : Complex.normSq ζ = 1 := by
          rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
        rw [Complex.normSq_apply, him, mul_zero, add_zero] at hnsq
        nlinarith
      have hre : ζ.re = 1 ∨ ζ.re = -1 := by
        have : (ζ.re - 1) * (ζ.re + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp this with h1 | h2
        · left; linarith
        · right; linarith
      rcases hre with hr1 | hr2
      · exact hζ1 (Complex.ext hr1 (by simp [him]))
      · exact hζneg1 (Complex.ext hr2 (by simp [him]))
    rw [Metric.dense_iff]
    intro w ε hε
    let v : ℝ := w.im / ζ.im
    let u₀ : ℝ := w.re - v * ζ.re
    have hw_decomp : w = (u₀ : ℂ) + (v : ℂ) * ζ := by
      apply Complex.ext
      · simp [u₀, v]
      · simp [u₀, v, div_mul_cancel₀ _ hζ_im]
    obtain ⟨s₁, hs₁_mem, hs₁_dist⟩ :=
      dense_real_zeroOneFinSums_of_root hm_ge3 hζ1 hζm hc_irr hc_eq N u₀ (half_pos hε)
    rw [mem_zeroOneFinSums_iff] at hs₁_mem
    obtain ⟨S₁, hS₁_ge, rfl⟩ := hs₁_mem
    let M : ℕ := max N (S₁.sup id + 1)
    obtain ⟨s₂, hs₂_mem, hs₂_dist⟩ :=
      dense_real_zeroOneFinSums_of_root hm_ge3 hζ1 hζm hc_irr hc_eq M v (half_pos hε)
    rw [mem_zeroOneFinSums_iff] at hs₂_mem
    obtain ⟨S₂, hS₂_ge, rfl⟩ := hs₂_mem
    let S₂' : Finset ℕ := S₂.image (· + 1)
    have hdisj : Disjoint S₁ S₂' := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_image] at hj2
      obtain ⟨t, ht, rfl⟩ := hj2
      have hj_le : t + 1 ≤ S₁.sup id := Finset.le_sup (f := id) hj1
      have ht_ge : M ≤ t := hS₂_ge t ht
      have hsup_lt : S₁.sup id < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right N _)
      omega
    refine ⟨∑ j ∈ S₁ ∪ S₂', ζ ^ j, ?_, ?_⟩
    · have hsum_union : (∑ j ∈ S₁ ∪ S₂', ζ ^ j) =
          (∑ j ∈ S₁, ζ ^ j) + ζ * (∑ j ∈ S₂, ζ ^ j) := by
        rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ by omega)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ']
      rw [Metric.mem_ball, dist_eq_norm, hsum_union, hw_decomp]
      have hsplit : (∑ j ∈ S₁, ζ ^ j) + ζ * (∑ j ∈ S₂, ζ ^ j) - ((u₀ : ℂ) + (v : ℂ) * ζ) =
          ((∑ j ∈ S₁, ζ ^ j) - (u₀ : ℂ)) + ζ * ((∑ j ∈ S₂, ζ ^ j) - (v : ℂ)) := by
        ring
      rw [hsplit]
      calc
        ‖((∑ j ∈ S₁, ζ ^ j) - (u₀ : ℂ)) + ζ * ((∑ j ∈ S₂, ζ ^ j) - (v : ℂ))‖
          ≤ ‖(∑ j ∈ S₁, ζ ^ j) - (u₀ : ℂ)‖ + ‖ζ * ((∑ j ∈ S₂, ζ ^ j) - (v : ℂ))‖ :=
              norm_add_le _ _
        _ = ‖(∑ j ∈ S₁, ζ ^ j) - (u₀ : ℂ)‖ + ‖(∑ j ∈ S₂, ζ ^ j) - (v : ℂ)‖ := by
              rw [norm_mul, hζ_norm, one_mul]
        _ < ε / 2 + ε / 2 := add_lt_add hs₁_dist hs₂_dist
        _ = ε := add_halves ε
    · rw [mem_zeroOneFinSums_iff]
      refine ⟨S₁ ∪ S₂', ?_, rfl⟩
      intro j hj
      rw [Finset.mem_union] at hj
      rcases hj with hj1 | hj2
      · exact hS₁_ge j hj1
      · rw [Finset.mem_image] at hj2
        obtain ⟨t, ht, rfl⟩ := hj2
        have ht_ge : M ≤ t := hS₂_ge t ht
        exact (le_max_left N _).trans (ht_ge.trans (Nat.le_succ t))

private lemma isEpsNet_one_of_pow_twelve_eq_one {ζ : ℂ} (hζ : ζ ∈ unitCircle)
    (hζ1 : ζ ≠ 1) (hζ_im : ζ.im ≠ 0) (hζ12 : ζ ^ 12 = 1) (N : ℕ) :
    IsEpsNet (zeroOneFinSums N ζ) Set.univ 1 := by
  have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ
  rw [isEpsNet_iff]
  intro w _
  let a₁ : ℤ := round (w.im / ζ.im)
  let w' : ℂ := w - (a₁ : ℂ) * ζ
  let a₀ : ℤ := round w'.re
  refine ⟨(a₀ : ℂ) + (a₁ : ℂ) * ζ,
    realize_int_add_int_pow_of_root (by decide : 2 ≤ 12) hζ1 hζ12 N a₀ a₁, ?_⟩
  let d : ℂ := ((a₀ : ℂ) + (a₁ : ℂ) * ζ) - w
  change ‖d‖ < 1
  have hd_eq : d = -(w' - (a₀ : ℂ)) := by dsimp [d, w']; ring
  have hd_re : |d.re| ≤ 1 / 2 := by
    rw [hd_eq, Complex.neg_re, abs_neg, Complex.sub_re, Complex.intCast_re]
    exact abs_sub_round w'.re
  have hd_im : |d.im| ≤ 1 / 2 := by
    have him_eq : d.im = -((ζ.im) * (w.im / ζ.im - (a₁ : ℝ))) := by
      dsimp [d, w']
      simp [mul_sub, mul_div_cancel₀ _ hζ_im]
      ring
    rw [him_eq, abs_neg, abs_mul]
    have hζ_im_le : |ζ.im| ≤ 1 := by
      simpa [hζ_norm] using Complex.abs_im_le_norm ζ
    calc
      |ζ.im| * |w.im / ζ.im - (a₁ : ℝ)| ≤ 1 * (1 / 2) :=
          mul_le_mul hζ_im_le (abs_sub_round (w.im / ζ.im)) (abs_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  have hd_sq : ‖d‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre2 : d.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hd_re]
    have him2 : d.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hd_im]
    nlinarith
  nlinarith [norm_nonneg d]

private lemma eChar_one_div_three_im_ne_zero : (eChar (1 / 3 : ℂ)).im ≠ 0 := by
  rw [eChar_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (1 / 3 : ℂ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

private lemma eChar_two_div_three_im_ne_zero : (eChar (2 / 3 : ℂ)).im ≠ 0 := by
  rw [eChar_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (2 / 3 : ℂ) =
      ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]
  have hsin : Real.sin (4 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.sin_two_pi_sub]
  rw [hsin, neg_ne_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

private lemma pow_twelve_of_pow_three {z : ℂ} (hz : z ^ 3 = 1) : z ^ 12 = 1 := by
  rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul, hz, one_pow]

private lemma pow_twelve_neg_of_pow_three {z : ℂ} (hz : z ^ 3 = 1) : (-z) ^ 12 = 1 := by
  rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, neg_sq, ← pow_mul]
  exact pow_twelve_of_pow_three hz

/-- For every `ζ ∈ unitCircle` with `ζ ≠ 1` and `ζ ≠ -1`, and any `N : ℕ`, `zeroOneFinSums N ζ`
is a `1`-net of `ℂ`. -/
theorem circle_group_Z_approx_density_comp {ζ : ℂ} (hζ : ζ ∈ unitCircle)
    (hζ1 : ζ ≠ 1) (hζneg1 : ζ ≠ -1) (N : ℕ) :
    IsEpsNet (zeroOneFinSums N ζ) Set.univ 1 := by
  by_cases h_exc : ζ ∈ ({1, -1, Complex.I, -Complex.I, eChar (1 / 3), -eChar (1 / 3),
      eChar (2 / 3), -eChar (2 / 3)} : Set ℂ)
  · rcases h_exc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hlast
    · exact absurd rfl hζ1
    · exact absurd rfl hζneg1
    · exact isEpsNet_one_of_pow_twelve_eq_one hζ hζ1 (by simp) (by
        rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul, Complex.I_pow_four, one_pow]) N
    · exact isEpsNet_one_of_pow_twelve_eq_one hζ hζ1 (by simp) (by
        rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul, neg_pow,
          show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, Complex.I_pow_four, one_pow]) N
    · exact isEpsNet_one_of_pow_twelve_eq_one hζ hζ1 eChar_one_div_three_im_ne_zero
        (pow_twelve_of_pow_three eChar_one_div_three_pow_three) N
    · exact isEpsNet_one_of_pow_twelve_eq_one hζ hζ1
        (by simpa [Complex.neg_im] using eChar_one_div_three_im_ne_zero)
        (pow_twelve_neg_of_pow_three eChar_one_div_three_pow_three) N
    · exact isEpsNet_one_of_pow_twelve_eq_one hζ hζ1 eChar_two_div_three_im_ne_zero
        (pow_twelve_of_pow_three eChar_two_div_three_pow_three) N
    · rw [Set.mem_singleton_iff] at hlast; subst hlast
      exact isEpsNet_one_of_pow_twelve_eq_one hζ hζ1
        (by simpa [Complex.neg_im] using eChar_two_div_three_im_ne_zero)
        (pow_twelve_neg_of_pow_three eChar_two_div_three_pow_three) N
  · exact dense_iff_forall_isEpsNet.mp (circle_group_ae_Z_density hζ h_exc N) 1 zero_lt_one

end CircleGroupDensity

end Papers.arxiv_2101_08654
