module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterSlots

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed Circumscribed Calibration Polygon for Subsection 3.2

Constructs, for any cyclic vertex-status sequence `s : Fin n → VertexStatus` (`5 ≤ n`) and any
positively oriented orthonormal basis `b` of a 2D real inner product space `(E, o)`, the explicit
perturbed circumscribed `n`-gon `calPoly b hn s` together with the inscribed unit regular `m`-gon
`calInner b s` (`m = (calSlotSet s).card ≥ 3`) and calibration unit vectors `calUnit b hn s`, and
proves:

* `calPoly_isStrictlyPosConvex`: `calPoly b hn s` is strictly positively convex.
* `calInner_isInscribedIn`: `calInner b s` is inscribed in `calPoly b hn s`.
* `cyclicSeq_calPoly_calInner`: `cyclicSeq (calPoly b hn s) (calInner b s) = s`.
* Normal-difference identities (`calQ_next_sub_calQ`, `calW_prev_sub_calW`, `calW_prev_sub_calT`,
  `calT_sub_calW`) and exact inner-product formulas (`inner_calVert_q`, `inner_calVert_q_next`,
  `inner_calVert_prev_q`, `calVert_t_pos_bounds`) used by `PerimeterCombinatorics`.

## Source correspondence

* `arxiv_re_revised.tex`, Subsection 3.2
  (``, lines 349–387): explicit algebraic construction supporting
  Theorem 4 (``).

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

section CalibrationPolygon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit radial vector `q_r` of the regular `m`-gon at slot `r`. -/
noncomputable def calQ (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) : E :=
  calRegVec b (calAngle m r)

/-- Unit tangent vector `t_r` of the regular `m`-gon at slot `r`. -/
noncomputable def calT (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) : E :=
  calRegVec b (calAngle m r + Real.pi / 2)

/-- Unit outward normal `n_r` to chord `q_r q_{r+1}`. -/
noncomputable def calN (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) : E :=
  calRegVec b (calAngle m r + calDelta m)

/-- Unit direction vector `w_r` along chord `q_r → q_{r+1}`. -/
noncomputable def calW (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) : E :=
  calRegVec b (calAngle m r + calDelta m + Real.pi / 2)

/-- Definitional unfolding of `calQ`. -/
theorem calQ_def (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) :
    calQ b m r = calRegVec b (calAngle m r) := by rfl

/-- Definitional unfolding of `calT`. -/
theorem calT_def (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) :
    calT b m r = calRegVec b (calAngle m r + Real.pi / 2) := by rfl

/-- Definitional unfolding of `calN`. -/
theorem calN_def (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) :
    calN b m r = calRegVec b (calAngle m r + calDelta m) := by rfl

/-- Definitional unfolding of `calW`. -/
theorem calW_def (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) :
    calW b m r = calRegVec b (calAngle m r + calDelta m + Real.pi / 2) := by rfl

private noncomputable def calVert0 (b : OrthonormalBasis (Fin 2) ℝ E) (m : ℕ) (r : Fin m) : E :=
  (1 / Real.cos (calDelta m)) • calN b m r

/-- Perturbed circumscribed vertex `v_r(ε)` between slots `r` and `finRotate m r`. -/
noncomputable def calVert (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ}
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) : E :=
  let m := (calSlotSet s).card
  (Real.sin (2 * calDelta m))⁻¹ •
    ((1 + calSlotSign s (finRotate m r) * calEps m) • calT b m r -
      (1 + calSlotSign s r * calEps m) • calT b m (finRotate m r))

/-- Definitional unfolding of `calVert`. -/
theorem calVert_def (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ}
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    calVert b s r =
      let m := (calSlotSet s).card
      (Real.sin (2 * calDelta m))⁻¹ •
        ((1 + calSlotSign s (finRotate m r) * calEps m) • calT b m r -
          (1 + calSlotSign s r * calEps m) • calT b m (finRotate m r)) := by rfl

/-- Inscribed unit regular `m`-gon realizing `s` (`m = (calSlotSet s).card`). -/
noncomputable def calInner (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ}
    (s : Fin n → VertexStatus) : Polygon E (calSlotSet s).card :=
  regularOfBasis b (calSlotSet s).card 0 1 0

/-- Definitional unfolding of `calInner`. -/
theorem calInner_def (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (s : Fin n → VertexStatus) :
    calInner b s = regularOfBasis b (calSlotSet s).card 0 1 0 := by rfl

/-- Vertices of `calInner b s` coincide with `calQ`. -/
theorem calInner_apply (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (s : Fin n → VertexStatus)
    (r : Fin (calSlotSet s).card) : calInner b s r = calQ b (calSlotSet s).card r := by
  simp [calInner_def, regularOfBasis_apply, calQ_def, calRegVec_def, calAngle_def]

/-- Perturbed circumscribed `n`-gon `C` whose minimum-perimeter inscribed polygon is
`calInner b s`. -/
noncomputable def calPoly (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) : Polygon E n :=
  ⟨fun j ↦ if s j = .used then calQ b (calSlotSet s).card (calSlotIdx hn s j)
    else calVert b s (calSlotIdx hn s ((finRotate n).symm j))⟩

/-- Definitional unfolding of `calPoly`. -/
theorem calPoly_def (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) :
    calPoly b hn s =
      ⟨fun j ↦ if s j = .used then calQ b (calSlotSet s).card (calSlotIdx hn s j)
        else calVert b s (calSlotIdx hn s ((finRotate n).symm j))⟩ := by rfl

/-- Value of `calPoly` at a `.used` vertex. -/
theorem calPoly_apply_used (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} {j : Fin n} (hj : s j = .used) :
    calPoly b hn s j = calQ b (calSlotSet s).card (calSlotIdx hn s j) := by
  change (if s j = .used then _ else _) = _; simp only [hj, ↓reduceIte]

/-- Value of `calPoly` at an `.unused` vertex. -/
theorem calPoly_apply_unused (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} {j : Fin n} (hj : s j = .unused) :
    calPoly b hn s j = calVert b s (calSlotIdx hn s ((finRotate n).symm j)) := by
  change (if s j = .used then _ else _) = _; simp only [hj, reduceCtorEq, ↓reduceIte]

/-- Calibration unit direction vector `u_l` paired with the `l`-th step around `calEdgeSet s`. -/
noncomputable def calUnit (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (l : Fin (calEdgeSet s).card) : E :=
  if calIsLeftU1 s ((calEdgeSet s).orderEmbOfFin rfl l) then
    calT b (calSlotSet s).card (calEdgeSlot hn s l)
  else calW b (calSlotSet s).card (calEdgeSlot hn s l)

/-- Definitional unfolding of `calUnit`. -/
theorem calUnit_def (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (l : Fin (calEdgeSet s).card) :
    calUnit b hn s l =
      if calIsLeftU1 s ((calEdgeSet s).orderEmbOfFin rfl l) then
        calT b (calSlotSet s).card (calEdgeSlot hn s l)
      else calW b (calSlotSet s).card (calEdgeSlot hn s l) := by rfl

/-- Every calibration vector `calUnit b hn s l` has unit norm. -/
theorem norm_calUnit (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (l : Fin (calEdgeSet s).card) : ‖calUnit b hn s l‖ = 1 := by
  rw [calUnit_def]; split_ifs <;> simp [calT_def, calW_def, norm_calRegVec]

/-- Chord vector `q_{r+1} - q_r = (2 sin δ) • w_r`. -/
theorem calQ_next_sub_calQ (b : OrthonormalBasis (Fin 2) ℝ E) {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    calQ b m (finRotate m r) - calQ b m r = (2 * Real.sin (calDelta m)) • calW b m r := by
  rw [calQ_def, calQ_def, calW_def,
    show calAngle m (finRotate m r) = calAngle m (finRotate m r) + 0 by ring,
    calRegVec_next b hm r 0, add_zero,
    show calAngle m r + 2 * calDelta m = (calAngle m r + calDelta m) + calDelta m by ring]
  nth_rw 2 [show calAngle m r = (calAngle m r + calDelta m) - calDelta m by ring]
  exact calRegVec_add_sub_sub b (calAngle m r + calDelta m) (calDelta m)

/-- Normal difference identity `w_{r-1} - w_r = (2 sin δ) • q_r`. -/
theorem calW_prev_sub_calW (b : OrthonormalBasis (Fin 2) ℝ E) {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    calW b m ((finRotate m).symm r) - calW b m r = (2 * Real.sin (calDelta m)) • calQ b m r := by
  rw [calW_def, calW_def, calQ_def, add_assoc, calRegVec_prev b hm r (calDelta m + Real.pi / 2)]
  have h1 : calAngle m r - 2 * calDelta m + (calDelta m + Real.pi / 2) =
      (calAngle m r + Real.pi / 2) - calDelta m := by ring
  have h2 : calAngle m r + calDelta m + Real.pi / 2 =
      (calAngle m r + Real.pi / 2) + calDelta m := by ring
  rw [h1, h2, ← neg_sub, calRegVec_add_sub_sub, add_assoc, add_halves, calRegVec_add_pi,
    smul_neg, neg_neg]

/-- Normal difference identity `w_{r-1} - t_r = sin δ • q_r - (1 - cos δ) • t_r`. -/
theorem calW_prev_sub_calT (b : OrthonormalBasis (Fin 2) ℝ E) {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    calW b m ((finRotate m).symm r) - calT b m r =
      Real.sin (calDelta m) • calQ b m r - (1 - Real.cos (calDelta m)) • calT b m r := by
  rw [calW_def, calT_def, calQ_def, add_assoc, calRegVec_prev b hm r (calDelta m + Real.pi / 2),
    show calAngle m r - 2 * calDelta m + (calDelta m + Real.pi / 2) =
      (calAngle m r + Real.pi / 2) - calDelta m by ring,
    calRegVec_sub, add_assoc, add_halves, calRegVec_add_pi, smul_neg, sub_neg_eq_add]
  module

/-- Normal difference identity `t_r - w_r = sin δ • q_r + (1 - cos δ) • t_r`. -/
theorem calT_sub_calW (b : OrthonormalBasis (Fin 2) ℝ E) {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    calT b m r - calW b m r =
      Real.sin (calDelta m) • calQ b m r + (1 - Real.cos (calDelta m)) • calT b m r := by
  have h1 := calW_prev_sub_calW b hm r
  have h2 := calW_prev_sub_calT b hm r
  have hsum : calT b m r - calW b m r =
      (calW b m ((finRotate m).symm r) - calW b m r) -
        (calW b m ((finRotate m).symm r) - calT b m r) := by abel
  rw [hsum, h1, h2]; module

/-- Exact inner product `⟪v_r(ε), q_r⟫ = 1 + σ(r) ε`. -/
theorem inner_calVert_q (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    ⟪calVert b s r, calQ b (calSlotSet s).card r⟫ =
      1 + calSlotSign s r * calEps (calSlotSet s).card := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  have hsin2 : 0 < Real.sin (2 * calDelta (calSlotSet s).card) :=
    (calDelta_bounds hm).2.2.2.2.2.2.1
  rw [calVert_def, calQ_def]; dsimp only; rw [calT_def, calT_def]
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    calRegVec_next b hm r (Real.pi / 2), inner_calRegVec, inner_calRegVec]
  have h1 : Real.cos (calAngle (calSlotSet s).card r -
      (calAngle (calSlotSet s).card r + Real.pi / 2)) = 0 := by
    rw [show calAngle (calSlotSet s).card r -
      (calAngle (calSlotSet s).card r + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
  have h2 : Real.cos (calAngle (calSlotSet s).card r -
      (calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + Real.pi / 2)) =
      -Real.sin (2 * calDelta (calSlotSet s).card) := by
    rw [show calAngle (calSlotSet s).card r -
      (calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + Real.pi / 2) =
      -(2 * calDelta (calSlotSet s).card + Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_add_pi_div_two]
  rw [h1, h2]; field_simp [hsin2.ne']; ring

/-- Exact inner product `⟪v_r(ε), q_{r+1}⟫ = 1 + σ(r+1) ε`. -/
theorem inner_calVert_q_next (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    ⟪calVert b s r, calQ b (calSlotSet s).card (finRotate _ r)⟫ =
      1 + calSlotSign s (finRotate _ r) * calEps (calSlotSet s).card := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  have hsin2 : 0 < Real.sin (2 * calDelta (calSlotSet s).card) :=
    (calDelta_bounds hm).2.2.2.2.2.2.1
  rw [calVert_def, calQ_def]; dsimp only; rw [calT_def, calT_def]
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    calRegVec_next b hm r (Real.pi / 2),
    show calAngle (calSlotSet s).card (finRotate _ r) =
      calAngle (calSlotSet s).card (finRotate _ r) + 0 by ring,
    calRegVec_next b hm r 0, inner_calRegVec, inner_calRegVec]
  have h1 : Real.cos (calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + 0 -
      (calAngle (calSlotSet s).card r + Real.pi / 2)) =
      Real.sin (2 * calDelta (calSlotSet s).card) := by
    rw [show calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + 0 -
      (calAngle (calSlotSet s).card r + Real.pi / 2) =
      2 * calDelta (calSlotSet s).card - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 : Real.cos (calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + 0 -
      (calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + Real.pi / 2)) = 0 := by
    rw [show calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + 0 -
      (calAngle (calSlotSet s).card r + 2 * calDelta (calSlotSet s).card + Real.pi / 2) =
      -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  rw [h1, h2]; field_simp [hsin2.ne']; ring

/-- Exact inner product `⟪v_{r-1}(ε), q_r⟫ = 1 + σ(r) ε`. -/
theorem inner_calVert_prev_q (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    ⟪calVert b s ((finRotate _).symm r), calQ b (calSlotSet s).card r⟫ =
      1 + calSlotSign s r * calEps (calSlotSet s).card := by
  simpa only [(finRotate _).apply_symm_apply] using
    inner_calVert_q_next b hn s ((finRotate _).symm r)

private lemma calVert0_eq_sub_calT (b : OrthonormalBasis (Fin 2) ℝ E) {m : ℕ} (hm : 3 ≤ m)
    (r : Fin m) :
    calVert0 b m r =
      (Real.sin (2 * calDelta m))⁻¹ • (calT b m r - calT b m (finRotate m r)) := by
  obtain ⟨_, _, hsin0, _, hcos_ge, _, _, _, _, _⟩ := calDelta_bounds hm
  have hcos0 : Real.cos (calDelta m) ≠ 0 := by linarith
  have hsub : calT b m r - calT b m (finRotate m r) = (2 * Real.sin (calDelta m)) • calN b m r := by
    rw [calT_def, calT_def, calN_def, calRegVec_next b hm r (Real.pi / 2)]
    have h1 : calAngle m r + Real.pi / 2 = (calAngle m r + calDelta m + Real.pi / 2) - calDelta m :=
      by ring
    have h2 : calAngle m r + 2 * calDelta m + Real.pi / 2 =
        (calAngle m r + calDelta m + Real.pi / 2) + calDelta m := by ring
    rw [h1, h2, ← neg_sub, calRegVec_add_sub_sub, add_assoc, add_halves, calRegVec_add_pi,
      smul_neg, neg_neg]
  rw [hsub, smul_smul, calVert0]
  congr 1; rw [Real.sin_two_mul]; field_simp [hsin0.ne', hcos0]

private lemma norm_calVert_sub_calVert0 (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    ‖calVert b s r - calVert0 b (calSlotSet s).card r‖ ≤
      Real.sin (calDelta (calSlotSet s).card) ^ 2 / 8 := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  have hsin2 : 0 < Real.sin (2 * calDelta (calSlotSet s).card) :=
    (calDelta_bounds hm).2.2.2.2.2.2.1
  obtain ⟨hε0, hη, -⟩ := calEps_bounds hm
  have hdiff : calVert b s r - calVert0 b (calSlotSet s).card r =
      (calEps (calSlotSet s).card / Real.sin (2 * calDelta (calSlotSet s).card)) •
        (calSlotSign s (finRotate _ r) • calT b (calSlotSet s).card r -
          calSlotSign s r • calT b (calSlotSet s).card (finRotate _ r)) := by
    rw [calVert0_eq_sub_calT b hm r, calVert_def]; dsimp only
    rw [div_eq_mul_inv]; module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε0 hsin2)]
  have htri : ‖calSlotSign s (finRotate _ r) • calT b (calSlotSet s).card r -
      calSlotSign s r • calT b (calSlotSet s).card (finRotate _ r)‖ ≤ 2 := by
    calc _ ≤ ‖calSlotSign s (finRotate _ r) • calT b (calSlotSet s).card r‖ +
            ‖calSlotSign s r • calT b (calSlotSet s).card (finRotate _ r)‖ := norm_sub_le _ _
      _ = |calSlotSign s (finRotate _ r)| * 1 + |calSlotSign s r| * 1 := by
          simp only [norm_smul, Real.norm_eq_abs, calT_def, norm_calRegVec]
      _ ≤ 1 * 1 + 1 * 1 := by
          linarith [abs_calSlotSign_le_one s (finRotate _ r), abs_calSlotSign_le_one s r]
      _ = 2 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg hε0.le hsin2.le)
  have h2eq : calEps (calSlotSet s).card / Real.sin (2 * calDelta (calSlotSet s).card) * 2 =
      2 * calEps (calSlotSet s).card / Real.sin (2 * calDelta (calSlotSet s).card) := by ring
  linarith [hη, h2eq]

/-- Positive tangential coordinate lower bounds for `calVert b s r` and `calVert b s (r - 1)`. -/
theorem calVert_t_pos_bounds (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    Real.sin (calDelta (calSlotSet s).card) / 2 ≤ ⟪calVert b s r, calT b (calSlotSet s).card r⟫ ∧
    Real.sin (calDelta (calSlotSet s).card) / 2 ≤
      -⟪calVert b s ((finRotate _).symm r), calT b (calSlotSet s).card r⟫ := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  obtain ⟨_, _, hsin0, hsin1, _, _, _, _, htan_ge, _⟩ := calDelta_bounds hm
  have h0r : ⟪calVert0 b (calSlotSet s).card r, calT b (calSlotSet s).card r⟫ =
      Real.tan (calDelta (calSlotSet s).card) := by
    rw [calVert0, calN_def, calT_def, real_inner_smul_left, inner_calRegVec,
      show calAngle _ r + Real.pi / 2 - (calAngle _ r + calDelta _) = Real.pi / 2 - calDelta _ by
        ring, Real.cos_pi_div_two_sub, Real.tan_eq_sin_div_cos]; ring
  have h0p : -⟪calVert0 b (calSlotSet s).card ((finRotate _).symm r),
      calT b (calSlotSet s).card r⟫ = Real.tan (calDelta (calSlotSet s).card) := by
    rw [calVert0, calN_def, calT_def, calRegVec_prev b hm r (calDelta _), real_inner_smul_left,
      inner_calRegVec,
      show calAngle _ r + Real.pi / 2 - (calAngle _ r - 2 * calDelta _ + calDelta _) =
        calDelta _ + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.tan_eq_sin_div_cos]; ring
  have h1 : |⟪calVert b s r - calVert0 b (calSlotSet s).card r,
      calT b (calSlotSet s).card r⟫| ≤ Real.sin (calDelta (calSlotSet s).card) ^ 2 / 8 := by
    calc _ ≤ ‖calVert b s r - calVert0 b (calSlotSet s).card r‖ *
            ‖calT b (calSlotSet s).card r‖ := abs_real_inner_le_norm _ _
      _ = ‖calVert b s r - calVert0 b (calSlotSet s).card r‖ := by
          rw [calT_def, norm_calRegVec, mul_one]
      _ ≤ _ := norm_calVert_sub_calVert0 b hn s r
  have h2 : |⟪calVert b s ((finRotate _).symm r) -
      calVert0 b (calSlotSet s).card ((finRotate _).symm r),
      calT b (calSlotSet s).card r⟫| ≤ Real.sin (calDelta (calSlotSet s).card) ^ 2 / 8 := by
    calc _ ≤ ‖calVert b s ((finRotate _).symm r) -
            calVert0 b (calSlotSet s).card ((finRotate _).symm r)‖ *
            ‖calT b (calSlotSet s).card r‖ := abs_real_inner_le_norm _ _
      _ = ‖calVert b s ((finRotate _).symm r) -
            calVert0 b (calSlotSet s).card ((finRotate _).symm r)‖ := by
          rw [calT_def, norm_calRegVec, mul_one]
      _ ≤ _ := norm_calVert_sub_calVert0 b hn s ((finRotate _).symm r)
  rw [inner_sub_left, h0r, abs_le] at h1
  rw [inner_sub_left, abs_le] at h2
  have hsq :
      Real.sin (calDelta (calSlotSet s).card) ^ 2 ≤ Real.sin (calDelta (calSlotSet s).card) := by
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma norm_calVert_gt_one (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) : 1 < ‖calVert b s r‖ := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  obtain ⟨_, _, hsin0, hsin1, hcos_ge, _, _, _, _, h1mcos⟩ := calDelta_bounds hm
  obtain ⟨hε0, -, hε_le⟩ := calEps_bounds hm
  have hsum : calQ b (calSlotSet s).card (finRotate _ r) + calQ b (calSlotSet s).card r =
      (2 * Real.cos (calDelta (calSlotSet s).card)) • calN b (calSlotSet s).card r := by
    rw [calQ_def, calQ_def, calN_def,
      show calAngle _ (finRotate _ r) = calAngle _ (finRotate _ r) + 0 by ring,
      calRegVec_next b hm r 0, add_zero,
      show calAngle _ r + 2 * calDelta _ = (calAngle _ r + calDelta _) + calDelta _ by ring]
    nth_rw 2 [show calAngle _ r = (calAngle _ r + calDelta _) - calDelta _ by ring]
    exact calRegVec_add_add_sub b (calAngle _ r + calDelta _) (calDelta _)
  have hcs : ⟪calVert b s r, calN b (calSlotSet s).card r⟫ ≤ ‖calVert b s r‖ := by
    calc _ ≤ ‖calVert b s r‖ * ‖calN b (calSlotSet s).card r‖ := real_inner_le_norm _ _
      _ = ‖calVert b s r‖ := by rw [calN_def, norm_calRegVec, mul_one]
  have hin : 2 * Real.cos (calDelta (calSlotSet s).card) *
      ⟪calVert b s r, calN b (calSlotSet s).card r⟫ =
      2 + (calSlotSign s r + calSlotSign s (finRotate _ r)) * calEps (calSlotSet s).card := by
    have := congrArg (⟪calVert b s r, ·⟫) hsum
    rw [inner_add_right, inner_calVert_q_next b hn s r, inner_calVert_q b hn s r,
      real_inner_smul_right] at this
    linarith
  have hs1 := (abs_le.mp (abs_calSlotSign_le_one s r)).1
  have hs2 := (abs_le.mp (abs_calSlotSign_le_one s (finRotate _ r))).1
  have hε_lt : calEps (calSlotSet s).card < 1 - Real.cos (calDelta (calSlotSet s).card) := by
    have hsq : Real.sin (calDelta (calSlotSet s).card) ^ 3 ≤
        Real.sin (calDelta (calSlotSet s).card) ^ 2 := by nlinarith
    linarith
  nlinarith

private lemma norm_calPoly_le_three (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (k : Fin n) : ‖calPoly b hn s k‖ ≤ 3 := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  obtain ⟨_, _, _, hsin1, hcos_ge, _, _, _, _, _⟩ := calDelta_bounds hm
  cases hk : s k
  · rw [calPoly_apply_used b hn hk, calQ_def, norm_calRegVec]; norm_num
  · rw [calPoly_apply_unused b hn hk]
    set r := calSlotIdx hn s ((finRotate n).symm k)
    have h0 : ‖calVert0 b (calSlotSet s).card r‖ ≤ 2 := by
      rw [calVert0, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith)),
        calN_def, norm_calRegVec, mul_one, div_le_iff₀ (by linarith)]; linarith
    have h1 := norm_calVert_sub_calVert0 b hn s r
    have htri : ‖calVert b s r‖ ≤
        ‖calVert b s r - calVert0 b (calSlotSet s).card r‖ +
          ‖calVert0 b (calSlotSet s).card r‖ := by
      simpa using norm_add_le (calVert b s r - calVert0 b (calSlotSet s).card r)
        (calVert0 b (calSlotSet s).card r)
    nlinarith

private lemma abs_slotSign_mul_eps_inner_le (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) (k : Fin n) :
    |calSlotSign s r * calEps (calSlotSet s).card *
        ⟪calPoly b hn s k, calT b (calSlotSet s).card r⟫| ≤
      3 * (Real.sin (calDelta (calSlotSet s).card) ^ 3 / 8) := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  obtain ⟨hε0, -, hε_le⟩ := calEps_bounds hm
  have hbt : |⟪calPoly b hn s k, calT b (calSlotSet s).card r⟫| ≤ 3 := by
    calc _ ≤ ‖calPoly b hn s k‖ * ‖calT b (calSlotSet s).card r‖ := abs_real_inner_le_norm _ _
      _ = ‖calPoly b hn s k‖ := by rw [calT_def, norm_calRegVec, mul_one]
      _ ≤ 3 := norm_calPoly_le_three b hn s k
  rw [abs_mul, abs_mul, abs_of_pos hε0]
  have h1 : |calSlotSign s r| * calEps (calSlotSet s).card ≤
      1 * (Real.sin (calDelta (calSlotSet s).card) ^ 3 / 8) :=
    mul_le_mul (abs_calSlotSign_le_one s r) hε_le hε0.le zero_le_one
  have hsin0 : 0 < Real.sin (calDelta (calSlotSet s).card) := (calDelta_bounds hm).2.2.1
  have h2 := mul_le_mul h1 hbt (abs_nonneg _) (by positivity)
  linarith

private lemma inner_calPoly_q_margin (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) (k : Fin n)
    (hk1 : ¬(s k = .used ∧ calSlotIdx hn s k = r))
    (hk2 : ¬(s k = .unused ∧ calSlotIdx hn s ((finRotate n).symm k) = r))
    (hk3 : ¬(s k = .unused ∧ calSlotIdx hn s ((finRotate n).symm k) = (finRotate _).symm r)) :
    2 * Real.sin (calDelta (calSlotSet s).card) ^ 2 ≤
      1 - ⟪calPoly b hn s k, calQ b (calSlotSet s).card r⟫ := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  obtain ⟨_, _, _, _, hcos_ge, _, _, _, _, _⟩ := calDelta_bounds hm
  cases hk : s k
  · rw [calPoly_apply_used b hn hk, calQ_def, calQ_def, inner_calRegVec]
    have hle := cos_two_mul_le_of_ne_cal hm (fun h ↦ hk1 ⟨hk, h⟩)
    rw [← Real.cos_neg, neg_sub] at hle
    have hcos2 : 1 - Real.cos (2 * calDelta (calSlotSet s).card) =
        2 * Real.sin (calDelta (calSlotSet s).card) ^ 2 := by
      rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (calDelta (calSlotSet s).card)]
    linarith
  · rw [calPoly_apply_unused b hn hk]
    set t := calSlotIdx hn s ((finRotate n).symm k)
    have hcos0 : 0 < Real.cos (calDelta (calSlotSet s).card) := by linarith
    have h0 : 1 - ⟪calVert0 b (calSlotSet s).card t, calQ b (calSlotSet s).card r⟫ ≥
        4 * Real.sin (calDelta (calSlotSet s).card) ^ 2 := by
      rw [calVert0, calN_def, calQ_def, real_inner_smul_left, inner_calRegVec,
        show Real.cos (calAngle _ r - (calAngle _ t + calDelta _)) =
          Real.cos (calAngle _ t + calDelta _ - calAngle _ r) by rw [← Real.cos_neg, neg_sub]]
      have hle := cos_add_delta_le_of_ne_cal hm (fun h ↦ hk2 ⟨hk, h⟩) (fun h ↦ hk3 ⟨hk, h⟩)
      have h3 : Real.cos (calDelta (calSlotSet s).card) -
            Real.cos (3 * calDelta (calSlotSet s).card) =
          4 * Real.cos (calDelta (calSlotSet s).card) *
            Real.sin (calDelta (calSlotSet s).card) ^ 2 := by
        rw [Real.cos_three_mul]; have := Real.sin_sq_add_cos_sq (calDelta (calSlotSet s).card)
        nlinarith
      have hdiv : 1 - 1 / Real.cos (calDelta (calSlotSet s).card) *
            Real.cos (3 * calDelta (calSlotSet s).card) =
          4 * Real.sin (calDelta (calSlotSet s).card) ^ 2 := by
        field_simp [hcos0.ne']; linarith
      have := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hcos0.le)
      linarith
    have hpert : ⟪calVert b s t - calVert0 b (calSlotSet s).card t,
        calQ b (calSlotSet s).card r⟫ ≤ Real.sin (calDelta (calSlotSet s).card) ^ 2 / 8 := by
      calc _ ≤ ‖calVert b s t - calVert0 b (calSlotSet s).card t‖ *
              ‖calQ b (calSlotSet s).card r‖ := real_inner_le_norm _ _
        _ = ‖calVert b s t - calVert0 b (calSlotSet s).card t‖ := by
            rw [calQ_def, norm_calRegVec, mul_one]
        _ ≤ _ := norm_calVert_sub_calVert0 b hn s t
    rw [inner_sub_left] at hpert
    nlinarith [sq_nonneg (Real.sin (calDelta (calSlotSet s).card))]

private lemma inner_calPoly_n_margin (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) (k : Fin n)
    (hk1 : ¬(s k = .used ∧ calSlotIdx hn s k = r))
    (hk2 : ¬(s k = .used ∧ calSlotIdx hn s k = finRotate _ r))
    (hk3 : ¬(s k = .unused ∧ calSlotIdx hn s ((finRotate n).symm k) = r)) :
    0 < Real.cos (calDelta (calSlotSet s).card) -
      ⟪calPoly b hn s k, calN b (calSlotSet s).card r⟫ := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  obtain ⟨_, _, hsin0, _, hcos_ge, hcos_lt, _, _, _, _⟩ := calDelta_bounds hm
  have hcos0 : 0 < Real.cos (calDelta (calSlotSet s).card) := by linarith
  cases hk : s k
  · rw [calPoly_apply_used b hn hk, calQ_def, calN_def, inner_calRegVec]
    have hle := cos_add_delta_le_of_ne_cal hm (fun h ↦ hk1 ⟨hk, h.symm⟩)
      (fun h ↦ hk2 ⟨hk, ((finRotate _).eq_symm_apply.mp h).symm⟩)
    have h3 : Real.cos (calDelta (calSlotSet s).card) -
          Real.cos (3 * calDelta (calSlotSet s).card) =
        4 * Real.cos (calDelta (calSlotSet s).card) *
          Real.sin (calDelta (calSlotSet s).card) ^ 2 := by
      rw [Real.cos_three_mul]; have := Real.sin_sq_add_cos_sq (calDelta (calSlotSet s).card)
      nlinarith
    nlinarith [sq_pos_of_pos hsin0]
  · rw [calPoly_apply_unused b hn hk]
    set t := calSlotIdx hn s ((finRotate n).symm k)
    have h0 : Real.sin (calDelta (calSlotSet s).card) ^ 2 ≤
        Real.cos (calDelta (calSlotSet s).card) -
          ⟪calVert0 b (calSlotSet s).card t, calN b (calSlotSet s).card r⟫ := by
      rw [calVert0, calN_def, calN_def, real_inner_smul_left, inner_calRegVec,
        show calAngle _ r + calDelta _ - (calAngle _ t + calDelta _) =
          -(calAngle _ t - calAngle _ r) by ring, Real.cos_neg]
      have hle := cos_two_mul_le_of_ne_cal hm (fun h ↦ hk3 ⟨hk, h⟩)
      have hgap : Real.cos (calDelta (calSlotSet s).card) -
            1 / Real.cos (calDelta (calSlotSet s).card) *
              Real.cos (2 * calDelta (calSlotSet s).card) =
          Real.sin (calDelta (calSlotSet s).card) ^ 2 /
            Real.cos (calDelta (calSlotSet s).card) := by
        rw [Real.cos_two_mul]; have := Real.sin_sq_add_cos_sq (calDelta (calSlotSet s).card)
        field_simp [hcos0.ne']; nlinarith
      have hge : Real.sin (calDelta (calSlotSet s).card) ^ 2 ≤
          Real.sin (calDelta (calSlotSet s).card) ^ 2 /
            Real.cos (calDelta (calSlotSet s).card) := by
        rw [le_div_iff₀ hcos0]; nlinarith [sq_nonneg (Real.sin (calDelta (calSlotSet s).card))]
      have := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hcos0.le)
      linarith
    have hpert : ⟪calVert b s t - calVert0 b (calSlotSet s).card t,
        calN b (calSlotSet s).card r⟫ ≤ Real.sin (calDelta (calSlotSet s).card) ^ 2 / 8 := by
      calc _ ≤ ‖calVert b s t - calVert0 b (calSlotSet s).card t‖ *
              ‖calN b (calSlotSet s).card r‖ := real_inner_le_norm _ _
        _ = ‖calVert b s t - calVert0 b (calSlotSet s).card t‖ := by
            rw [calN_def, norm_calRegVec, mul_one]
        _ ≤ _ := norm_calVert_sub_calVert0 b hn s t
    rw [inner_sub_left] at hpert; nlinarith [sq_pos_of_pos hsin0]

/-- The perturbed outer polygon `calPoly b hn s` is strictly positively convex. -/
theorem calPoly_isStrictlyPosConvex [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {b : OrthonormalBasis (Fin 2) ℝ E} (hb : b.toBasis.orientation = o)
    {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus} :
    (calPoly b hn s).IsStrictlyPosConvex o := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  obtain ⟨_, _, hsin0, _, _, _, _, _, _, _⟩ := calDelta_bounds hm
  obtain ⟨hε0, -, -⟩ := calEps_bounds hm
  refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  have h_area_frame : ∀ (r : Fin (calSlotSet s).card) (a c : E),
      o.areaForm a c = ⟪a, calQ b _ r⟫ * ⟪c, calT b _ r⟫ - ⟪a, calT b _ r⟫ * ⟪c, calQ b _ r⟫ := by
    intro r a c
    nth_rw 1 [calRegVec_decomp b (calAngle _ r) a]
    change o.areaForm (⟪a, calQ b _ r⟫ • calQ b _ r + ⟪a, calT b _ r⟫ • calT b _ r) c = _
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, calQ_def, calT_def,
      areaForm_calRegVec_right hb, areaForm_calRegVec_perp_right hb,
      real_inner_comm c, real_inner_comm c]; ring
  have h_qt0 : ∀ r : Fin (calSlotSet s).card, ⟪calQ b _ r, calT b _ r⟫ = 0 := fun r ↦ by
    rw [calQ_def, calT_def, inner_calRegVec,
      show calAngle _ r + Real.pi / 2 - calAngle _ r = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h_qq1 : ∀ r : Fin (calSlotSet s).card, ⟪calQ b _ r, calQ b _ r⟫ = 1 := fun r ↦ by
    rw [calQ_def, inner_calRegVec, sub_self, Real.cos_zero]
  cases hi0 : s i <;> cases hi1 : s (finRotate n i)
  · -- Edge (U, U): q_r → q_{r+1}
    rw [calPoly_apply_used b hn hi0, calPoly_apply_used b hn hi1]
    set r := calSlotIdx hn s i
    have hri : (calSlotSet s).orderEmbOfFin rfl r = i :=
      calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s i).mpr (Or.inl hi0))
    have hrotS := calSlotEmb_finRotate_of_next_used hn s r (by rw [hri]; exact hi1)
    rw [hri] at hrotS
    have hr1 : calSlotIdx hn s (finRotate n i) = finRotate _ r := by
      rw [← hrotS, calSlotIdx_calSlotEmb]
    rw [hr1, calQ_next_sub_calQ b hm r, map_smul, LinearMap.smul_apply, smul_eq_mul, calW_def,
      areaForm_calRegVec_perp_right hb, inner_sub_right,
      real_inner_comm (calPoly b hn s k) (calRegVec b _),
      show ⟪calRegVec b (calAngle _ r + calDelta _), calQ b _ r⟫ =
        Real.cos (calDelta (calSlotSet s).card) by
        rw [calQ_def, inner_calRegVec,
          show calAngle _ r - (calAngle _ r + calDelta _) = -calDelta _ by ring, Real.cos_neg]]
    have hgap := inner_calPoly_n_margin b hn s r k
      (fun ⟨hku, hidx⟩ ↦ hki (by
        rw [← hri, ← hidx, calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s k).mpr (Or.inl hku))]))
      (fun ⟨hku, hidx⟩ ↦ hkr (by
        rw [← hrotS, ← hidx,
          calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s k).mpr (Or.inl hku))]))
      (fun ⟨hkn, hidx⟩ ↦ by
        have hke : (finRotate n).symm k = i := by
          rw [← hri, ← hidx, calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hkn)]
        have hkf : k = finRotate n i := (finRotate n).symm_apply_eq.mp hke
        rw [hkf, hi1] at hkn; cases hkn)
    rw [calN_def] at hgap; nlinarith
  · -- Edge (U, N): q_r → v_r
    rw [calPoly_apply_used b hn hi0, calPoly_apply_unused b hn hi1, (finRotate n).symm_apply_apply]
    set r := calSlotIdx hn s i
    have hri : (calSlotSet s).orderEmbOfFin rfl r = i :=
      calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s i).mpr (Or.inl hi0))
    rw [h_area_frame r, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_calVert_q b hn s r, h_qq1 r, h_qt0 r, sub_zero, sub_zero]
    have hα := calVert_t_pos_bounds b hn s r
    by_cases hprev : s k = .unused ∧ calSlotIdx hn s ((finRotate n).symm k) = (finRotate _).symm r
    · have hk_eq : (finRotate n).symm k = (calSlotSet s).orderEmbOfFin rfl ((finRotate _).symm r) :=
        by rw [← hprev.2, calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hprev.1)]
      have hp_un : s ((finRotate n).symm i) = .unused := by
        by_contra hne
        have hmem_p : (finRotate n).symm i ∈ calSlotSet s :=
          (mem_calSlotSet_iff s _).mpr (Or.inl (VertexStatus.ne_unused_iff.mp hne))
        have hrot_p := calSlotEmb_finRotate_of_next_used hn s
          (calSlotIdx hn s ((finRotate n).symm i))
          (by rw [calSlotEmb_calSlotIdx hn s hmem_p, (finRotate n).apply_symm_apply]; exact hi0)
        rw [calSlotEmb_calSlotIdx hn s hmem_p, (finRotate n).apply_symm_apply] at hrot_p
        have hrp : calSlotIdx hn s ((finRotate n).symm i) = (finRotate _).symm r :=
          (finRotate _).eq_symm_apply.mpr
            (((calSlotSet s).orderEmbOfFin rfl).injective (hrot_p.trans hri.symm))
        rw [← hrp, calSlotEmb_calSlotIdx hn s hmem_p] at hk_eq
        have hki' : k = i := (finRotate n).symm.injective hk_eq
        rw [hki', hi0] at hprev; cases hprev.1
      have hsign : calSlotSign s r = -1 := by
        rw [calSlotSign_def]; dsimp only
        simp only [hri, hi0, hi1, hp_un, reduceCtorEq, and_self, ↓reduceIte]
      rw [calPoly_apply_unused b hn hprev.1, hprev.2, inner_calVert_prev_q b hn s r, hsign]
      nlinarith
    · have hgap := inner_calPoly_q_margin b hn s r k
        (fun ⟨hku, hidx⟩ ↦ hki (by
          rw [← hri, ← hidx,
            calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s k).mpr (Or.inl hku))]))
        (fun ⟨hkn, hidx⟩ ↦ hkr (by
          have hke : (finRotate n).symm k = i := by
            rw [← hri, ← hidx, calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hkn)]
          exact (finRotate n).symm_apply_eq.mp hke))
        hprev
      have hbound := (abs_le.mp (abs_slotSign_mul_eps_inner_le b hn s r k)).1
      nlinarith [sq_pos_of_pos hsin0]
  · -- Edge (N, U): v_{r-1} → q_r
    have hp := (calSlotIdx_prev_of_unused hn s hi0).2 hi1
    rw [calPoly_apply_unused b hn hi0, calPoly_apply_used b hn hi1, hp]
    set r := calSlotIdx hn s (finRotate n i)
    have hri : (calSlotSet s).orderEmbOfFin rfl r = finRotate n i :=
      calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s _).mpr (Or.inl hi1))
    rw [show calPoly b hn s k - calVert b s ((finRotate _).symm r) =
        (calPoly b hn s k - calQ b _ r) +
          (calQ b _ r - calVert b s ((finRotate _).symm r)) by abel,
      map_add, o.areaForm_apply_self, add_zero, h_area_frame r,
      inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_calVert_prev_q b hn s r, h_qq1 r, h_qt0 r, zero_sub, sub_zero]
    have hα := calVert_t_pos_bounds b hn s r
    by_cases hnext : s k = .unused ∧ calSlotIdx hn s ((finRotate n).symm k) = r
    · have hk_eq : (finRotate n).symm k = finRotate n i := by
        rw [← hri, ← hnext.2, calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hnext.1)]
      have hkf : k = finRotate n (finRotate n i) := (finRotate n).symm_apply_eq.mp hk_eq
      have hsign : calSlotSign s r = -1 := by
        rw [calSlotSign_def]; dsimp only
        rw [hri, (finRotate n).symm_apply_apply, ← hkf]
        simp only [hi0, hi1, hnext.1, reduceCtorEq, and_self, ↓reduceIte]
      rw [calPoly_apply_unused b hn hnext.1, hnext.2, inner_calVert_q b hn s r, hsign]
      nlinarith
    · have hgap := inner_calPoly_q_margin b hn s r k
        (fun ⟨hku, hidx⟩ ↦ hkr (by
          rw [← hri, ← hidx,
            calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s k).mpr (Or.inl hku))]))
        hnext
        (fun ⟨hkn, hidx⟩ ↦ hki (by
          have hke : (finRotate n).symm k = (finRotate n).symm i := by
            rw [← calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hi0),
              ← calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hkn), hidx, hp]
          exact (finRotate n).symm.injective hke))
      have hbound := (abs_le.mp (abs_slotSign_mul_eps_inner_le b hn s r k)).2
      nlinarith [sq_pos_of_pos hsin0]
  · -- Edge (N, N): v_{r-1} → v_r, σ r = 0
    have hp := (calSlotIdx_prev_of_unused hn s hi0).1 hi1
    rw [calPoly_apply_unused b hn hi0, calPoly_apply_unused b hn hi1, hp,
      (finRotate n).symm_apply_apply]
    set r := calSlotIdx hn s i
    have hri : (calSlotSet s).orderEmbOfFin rfl r = i :=
      calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s i).mpr (Or.inr hi1))
    have hsign : calSlotSign s r = 0 := by
      rw [calSlotSign_def]; dsimp only; simp only [hri, hi0, ↓reduceIte]
    rw [h_area_frame r, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_calVert_q b hn s r, inner_calVert_prev_q b hn s r, hsign,
      zero_mul, add_zero, sub_self, zero_mul, zero_sub]
    have hα := calVert_t_pos_bounds b hn s r
    have hgap := inner_calPoly_q_margin b hn s r k
      (fun ⟨hku, hidx⟩ ↦ by
        have hke : k = i := by
          rw [← hri, ← hidx, calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s k).mpr (Or.inl hku))]
        rw [hke, hi0] at hku; cases hku)
      (fun ⟨hkn, hidx⟩ ↦ hkr (by
        have hke : (finRotate n).symm k = i := by
          rw [← hri, ← hidx, calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hkn)]
        exact (finRotate n).symm_apply_eq.mp hke))
      (fun ⟨hkn, hidx⟩ ↦ hki (by
        have hke : (finRotate n).symm k = (finRotate n).symm i := by
          rw [← calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hi0),
            ← calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hkn), hidx, hp]
        exact (finRotate n).symm.injective hke))
    nlinarith [sq_pos_of_pos hsin0]

private lemma calInner_mem_openEdge_of_unused (b : OrthonormalBasis (Fin 2) ℝ E)
    {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) {i : Fin n}
    (hi0 : s i = .unused) (hi1 : s (finRotate n i) = .unused) :
    calInner b s (calSlotIdx hn s i) ∈ openEdgeSet (calPoly b hn s) i := by
  set r := calSlotIdx hn s i
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  have hsin0 : 0 < Real.sin (calDelta (calSlotSet s).card) := (calDelta_bounds hm).2.2.1
  have hri : (calSlotSet s).orderEmbOfFin rfl r = i :=
    calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s i).mpr (Or.inr hi1))
  have hp := (calSlotIdx_prev_of_unused hn s hi0).1 hi1
  have hsign : calSlotSign s r = 0 := by
    rw [calSlotSign_def]; dsimp only; simp only [hri, hi0, ↓reduceIte]
  set α1 := -⟪calVert b s ((finRotate _).symm r), calT b (calSlotSet s).card r⟫
  set α2 := ⟪calVert b s r, calT b (calSlotSet s).card r⟫
  have hα := calVert_t_pos_bounds b hn s r
  have hα1 : 0 < α1 := by linarith [hα.2]
  have hα2 : 0 < α2 := by linarith [hα.1]
  have hv_p : calVert b s ((finRotate _).symm r) =
      calQ b (calSlotSet s).card r - α1 • calT b (calSlotSet s).card r := by
    nth_rw 1 [calRegVec_decomp b (calAngle _ r) (calVert b s ((finRotate _).symm r))]
    change ⟪calVert b s ((finRotate _).symm r), calQ b _ r⟫ • calQ b _ r +
        ⟪calVert b s ((finRotate _).symm r), calT b _ r⟫ • calT b _ r = _
    rw [inner_calVert_prev_q b hn s r, hsign]
    have : ⟪calVert b s ((finRotate _).symm r), calT b _ r⟫ = -α1 := by dsimp only [α1]; ring
    rw [this]; module
  have hv_r : calVert b s r =
      calQ b (calSlotSet s).card r + α2 • calT b (calSlotSet s).card r := by
    nth_rw 1 [calRegVec_decomp b (calAngle _ r) (calVert b s r)]
    change ⟪calVert b s r, calQ b _ r⟫ • calQ b _ r +
        ⟪calVert b s r, calT b _ r⟫ • calT b _ r = _
    rw [inner_calVert_q b hn s r, hsign]; dsimp only [α2]; module
  rw [mem_openEdgeSet_iff_mem_edgePath]
  refine ⟨α1 / (α1 + α2), ⟨div_pos hα1 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
    ?_⟩
  change AffineMap.lineMap (calPoly b hn s i) (calPoly b hn s (finRotate n i)) (α1 / (α1 + α2)) = _
  rw [calPoly_apply_unused b hn hi0, calPoly_apply_unused b hn hi1, hp,
    (finRotate n).symm_apply_apply, hv_p, hv_r, calInner_apply, AffineMap.lineMap_apply_module]
  have hden : α1 + α2 ≠ 0 := by linarith
  have h1 : (1 - α1 / (α1 + α2)) + α1 / (α1 + α2) = 1 := by ring
  have h2 : -(1 - α1 / (α1 + α2)) * α1 + (α1 / (α1 + α2)) * α2 = 0 := by field_simp [hden]; ring
  calc (1 - α1 / (α1 + α2)) • (calQ b _ r - α1 • calT b _ r) +
        (α1 / (α1 + α2)) • (calQ b _ r + α2 • calT b _ r)
      = ((1 - α1 / (α1 + α2)) + α1 / (α1 + α2)) • calQ b _ r +
        (-(1 - α1 / (α1 + α2)) * α1 + (α1 / (α1 + α2)) * α2) • calT b _ r := by module
    _ = (1 : ℝ) • calQ b _ r + (0 : ℝ) • calT b _ r := by rw [h1, h2]
    _ = calQ b _ r := by simp

/-- The unit regular `m`-gon `calInner b s` is inscribed in `calPoly b hn s`. -/
theorem calInner_isInscribedIn [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {b : OrthonormalBasis (Fin 2) ℝ E} (hb : b.toBasis.orientation = o)
    {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) :
    IsInscribedIn o (calInner b s) (calPoly b hn s) := by
  have hm : 3 ≤ (calSlotSet s).card := three_le_card_calSlotSet hn s
  refine ⟨isStrictlyPosConvex_regularOfBasis hb hm 0 zero_lt_one 0, ?_, ?_⟩
  · rw [hull_def]
    refine convexHull_min ?_ ((calPoly b hn s).convex_hull ℝ)
    rintro _ ⟨r, rfl⟩
    set i := (calSlotSet s).orderEmbOfFin rfl r
    have hi : i ∈ calSlotSet s := Finset.orderEmbOfFin_mem (calSlotSet s) rfl r
    rw [mem_calSlotSet_iff] at hi
    cases hsi : s i
    · have hCi : calPoly b hn s i = calInner b s r := by
        rw [calPoly_apply_used b hn hsi, calInner_apply, calSlotIdx_calSlotEmb]
      exact hCi ▸ (calPoly b hn s).apply_mem_hull ℝ i
    · have hsi1 : s (finRotate n i) = .unused := hi.resolve_left (by simp [hsi])
      have hopen := calInner_mem_openEdge_of_unused b hn s hsi hsi1
      rw [calSlotIdx_calSlotEmb] at hopen
      exact (calPoly b hn s).edgeSet_subset_hull ℝ i (openEdgeSet_subset_edgeSet _ i hopen)
  · intro i
    cases hi0 : s i
    · refine ⟨calSlotIdx hn s i, ?_⟩
      have hCi : calPoly b hn s i = calInner b s (calSlotIdx hn s i) := by
        rw [calPoly_apply_used b hn hi0, calInner_apply]
      exact hCi ▸ (calPoly b hn s).apply_mem_edgeSet_self ℝ i
    · cases hi1 : s (finRotate n i)
      · refine ⟨calSlotIdx hn s (finRotate n i), ?_⟩
        have hCi1 : calPoly b hn s (finRotate n i) =
            calInner b s (calSlotIdx hn s (finRotate n i)) := by
          rw [calPoly_apply_used b hn hi1, calInner_apply]
        exact hCi1 ▸ (calPoly b hn s).apply_finRotate_mem_edgeSet ℝ i
      · exact ⟨calSlotIdx hn s i,
          openEdgeSet_subset_edgeSet _ i (calInner_mem_openEdge_of_unused b hn s hi0 hi1)⟩

/-- The cyclic vertex-status sequence of `calInner b s` inside `calPoly b hn s` is `s`. -/
theorem cyclicSeq_calPoly_calInner (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) : cyclicSeq (calPoly b hn s) (calInner b s) = s := by
  ext j; cases hj : s j
  · rw [cyclicSeq_apply_eq_used_iff]
    refine ⟨calSlotIdx hn s j, ?_⟩
    rw [calPoly_apply_used b hn hj, calInner_apply]
  · rw [cyclicSeq_apply_eq_unused_iff]
    rintro ⟨r, hr⟩
    rw [calInner_apply, calPoly_apply_unused b hn hj] at hr
    have h1 : ‖calQ b (calSlotSet s).card r‖ = 1 := norm_calRegVec b _
    have hgt := norm_calVert_gt_one b hn s (calSlotIdx hn s ((finRotate n).symm j))
    rw [← hr, h1] at hgt; linarith

end CalibrationPolygon

end Papers.arxiv_2101_03061
