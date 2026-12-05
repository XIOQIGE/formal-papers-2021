module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Yu. Uteshev and Elizaveta A. Semenova,
   "Length of a Full Steiner Tree as a Function of Terminal Coordinates", arXiv:2102.03303 (v1),
   https://arxiv.org/abs/2102.03303 (2021). Original paper copyright (c) 2021 Alexei Yu. Uteshev
   and Elizaveta A. Semenova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_03303.SteinerLengthTheorem

/-!
# Concrete Full Steiner Tree Examples and Source Discrepancies (`arXiv:2102.03303v1`)

This module constructs and verifies the four concrete full Steiner tree examples in Sections 2–4
and Section 6.1 of Uteshev and Semenova (`arXiv:2102.03303v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), establishing joint intended-domain non-vacuity of
`IsFullSteinerTree` and `steinerTreeLength_eq_norm_sum` on `3`, `4`, `5`, and `6` terminals together
with formal counterexamples for the printed errata in Example `ExSt6`:

1. **Example `Ex0` (`\label{Ex0}`, lines 169–176 & Section 6.1, lines 830–834)**:
   `P₁ = (4, 4)`, `P₂ = (2, 1)`, `P₃ = (7, 1)` satisfies the counterclockwise orientation and
   `< 2π / 3` angle hypotheses of `steinerPointPlanar_spec`, forms a `3`-terminal
   `IsFullSteinerTree` on `Fin 3 ⊕ Fin 1` with `steinerTreeLength = √(28 + 15√3)` in
   `(7.347159, 7.347161)`, and places `steinerPointComplex` in
   `(4.108003, 4.108005) + I * (2.416636, 2.416638)`.
2. **Example `Ex1` (`\label{Ex1}`, lines 213–223 & Corollary `Cor2` rotation, lines 328–330)**:
   `P₁ = (2, 6)`, `P₂ = (1, 1)`, `P₃ = (9, 2)`, `P₄ = (6, 7)` with exact Steiner points `S₁, S₂`
   forms a `4`-terminal `IsFullSteinerTree` on `Fin 4 ⊕ Fin 2`, verifies exact edge lengths and
   `terminalRoot = (1, υ₄, υ₃, υ₁)`, evaluates `steinerTreeLength = √(115 + 62√3)` in
   `(14.912650, 14.912652)` via `steinerTreeLength_eq_norm_sum`, and proves that the rotation
   `w₀ = cos φ + I sin φ` with `φ = π + arcsin(√(8676625 - 1188486√3) / 3386)` turns the complex
   Steiner sum into the positive real tree length.
3. **Example `ExSt5` (`\label{ExSt5}`, lines 351–368)**:
   `P₁ = (3, 9)`, `P₂ = (1, 6)`, `P₃ = (6, 3)`, `P₄ = (10, 7)`, `P₅ = (8, 10)` with exact Steiner
   points `S₁, S₂, S₃` forms a `5`-terminal `IsFullSteinerTree` on `Fin 5 ⊕ Fin 3` with
   `terminalRoot = (1, υ₄, υ₃, υ₂, 1)` and `steinerTreeLength = √(152 + 86√3)` in
   `(17.348093, 17.348095)`.
4. **Example `ExSt6` (`\label{ExSt6}`, lines 390–402) and source discrepancies**:
   `P₁ = (2, -2√3)`, `P₂ = (8, 0)`, `P₃ = (4, 4√3)`, `P₄ = (-8/√3, 8)`, `P₅ = (-10, 0)`,
   `P₆ = (-2, -2√3)` with corrected `S₃ = (-2, 2√3)` forms a `6`-terminal `IsFullSteinerTree` on
   `Fin 6 ⊕ Fin 4` with `terminalRoot = (1, υ₄, υ₃, υ₂, υ₁, υ₅)` and
   `steinerTreeLength = 30 + 16 / √3` in `(39.237603, 39.237605)`, while witnessing both the
   line 398 radical typo `30 + 15 / √3 < 39` and the line 401 coordinate typo
   `S₃ = (2, -2√3) = P₁`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry SimpleGraph

namespace Papers.arxiv_2102_03303

/-! ### Internal Arithmetic, Complex-Ray, and Caterpillar Tree Helpers -/

private lemma sqrt_three_bounds :
    (32592 : ℝ) / 18817 < Real.sqrt 3 ∧ Real.sqrt 3 < (18817 : ℝ) / 10864 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32592 / 18817)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18817 / 10864)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_three_pows :
    (Real.sqrt 3 : ℝ) ^ 2 = 3 ∧
      (Real.sqrt 3 : ℝ) ^ 3 = (Real.sqrt 3 : ℝ) * 3 ∧
      (Real.sqrt 3 : ℝ) ^ 4 = 9 := by
  have hs2 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨hs2, ?_, ?_⟩
  · calc (Real.sqrt 3 : ℝ) ^ 3 = (Real.sqrt 3 : ℝ) * (Real.sqrt 3 : ℝ) ^ 2 := by ring
      _ = (Real.sqrt 3 : ℝ) * 3 := by rw [hs2]
  · calc (Real.sqrt 3 : ℝ) ^ 4 = ((Real.sqrt 3 : ℝ) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hs2]; norm_num

private lemma angle_lt_two_pi_div_three_of_inner_pos {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hinner : 0 < ⟪u, v⟫) :
    InnerProductGeometry.angle u v < 2 * Real.pi / 3 := by
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle u v) := by
    rw [InnerProductGeometry.cos_angle]
    exact div_pos hinner (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))
  have hang_lt : InnerProductGeometry.angle u v < Real.pi / 2 := by
    by_contra hge
    have hle := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hge)
      (by linarith [InnerProductGeometry.angle_le_pi u v, Real.pi_pos])
    linarith
  linarith [Real.pi_pos]

private lemma complex_ray_dist_and_dir {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    {u v : V} {r : ℝ} {k : Fin 6} {L : ℂ} (hr : 0 < r) (hL : L ≠ 0)
    (hsub : planarToComplex (pos v) - planarToComplex (pos u) = (r : ℂ) * sixthRoot k * L) :
    pos v ≠ pos u ∧ dist (pos u) (pos v) = r * ‖L‖ ∧
      planarToComplex (edgeUnitDir pos u v) = sixthRoot k * (L / (‖L‖ : ℂ)) := by
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hdist : dist (pos u) (pos v) = r * ‖L‖ := by
    rw [_root_.dist_comm, ← dist_planarToComplex, dist_eq_norm, hsub, norm_mul, norm_mul,
      Complex.norm_of_nonneg hr.le, norm_sixthRoot, mul_one]
  have hpq : pos v ≠ pos u := fun h ↦ by
    rw [h, _root_.dist_self] at hdist; linarith [mul_pos hr hL_pos]
  refine ⟨hpq, hdist, ?_⟩
  rw [edgeUnitDir_apply, map_smul, Complex.real_smul, map_sub, hsub, hdist]
  push_cast
  field_simp [hr.ne', hL_pos.ne']

private lemma sixthRoot_sub_re_eq_neg_half {k₁ k₂ : Fin 6} (hk : k₁ ≠ k₂)
    (hk2 : k₁ - k₂ = 2 ∨ k₁ - k₂ = 4) : (sixthRoot (k₁ - k₂)).re = -(1 / 2 : ℝ) := by
  have _ := hk
  rcases hk2 with h | h <;> rw [h]
  · rw [sixthRoot_two]; simp; norm_num
  · rw [sixthRoot_four]; simp; norm_num

private lemma steiner_angle_of_complex_rays {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    {u s v : V} {r₁ r₂ : ℝ} {k₁ k₂ : Fin 6} {L : ℂ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hL : L ≠ 0)
    (hk : k₁ ≠ k₂) (hk2 : k₁ - k₂ = 2 ∨ k₁ - k₂ = 4)
    (hu : planarToComplex (pos u) - planarToComplex (pos s) = (r₁ : ℂ) * sixthRoot k₁ * L)
    (hv : planarToComplex (pos v) - planarToComplex (pos s) = (r₂ : ℂ) * sixthRoot k₂ * L) :
    ∠ (pos u) (pos s) (pos v) = 2 * Real.pi / 3 := by
  obtain ⟨hus, _, hdir₁⟩ := complex_ray_dist_and_dir hr₁ hL hu
  obtain ⟨hvs, _, hdir₂⟩ := complex_ray_dist_and_dir hr₂ hL hv
  rw [← angle_edgeUnitDir hus.symm hvs.symm]
  have hnu : ‖edgeUnitDir pos s u‖ = 1 := norm_edgeUnitDir hus.symm
  have hnv : ‖edgeUnitDir pos s v‖ = 1 := norm_edgeUnitDir hvs.symm
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hunit_L : (L / (‖L‖ : ℂ)) * starRingEnd ℂ (L / (‖L‖ : ℂ)) = 1 := by
    rw [Complex.mul_conj', norm_div, Complex.norm_of_nonneg hL_pos.le, div_self hL_pos.ne',
      Complex.ofReal_one, one_pow]
  have hprod : planarToComplex (edgeUnitDir pos s u) *
      starRingEnd ℂ (planarToComplex (edgeUnitDir pos s v)) = sixthRoot (k₁ - k₂) := by
    rw [hdir₁, hdir₂, map_mul, sixthRoot_sub_mod]
    linear_combination (sixthRoot k₁ * starRingEnd ℂ (sixthRoot k₂)) * hunit_L
  have hinner : ⟪edgeUnitDir pos s u, edgeUnitDir pos s v⟫ = -(1 / 2 : ℝ) := by
    rw [inner_eq_re_mul_conj_planarToComplex, hprod, sixthRoot_sub_re_eq_neg_half hk hk2]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [InnerProductGeometry.angle, hinner, hnu, hnv, mul_one, div_one, ← hcos,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma isFullSteinerTree_of_vertex_rays {n m : ℕ}
    {T : SimpleGraph (Fin n ⊕ Fin m)} {pos : (Fin n ⊕ Fin m) → EuclideanSpace ℝ (Fin 2)}
    (htree : T.IsTree)
    (hterm : ∀ j : Fin n, (T.neighborSet (Sum.inl j)).ncard = 1)
    (hstein : ∀ s : Fin m, (T.neighborSet (Sum.inr s)).ncard = 3)
    {L : ℂ} (hL : L ≠ 0) (r : Fin m → (Fin n ⊕ Fin m) → ℝ)
    (k : Fin m → (Fin n ⊕ Fin m) → Fin 6)
    (hray : ∀ (s : Fin m) (v : Fin n ⊕ Fin m), T.Adj (Sum.inr s) v →
      0 < r s v ∧
        planarToComplex (pos v) - planarToComplex (pos (Sum.inr s)) =
          (r s v : ℂ) * sixthRoot (k s v) * L)
    (hk_diff : ∀ (s : Fin m) (u v : Fin n ⊕ Fin m),
      T.Adj (Sum.inr s) u → T.Adj (Sum.inr s) v → u ≠ v →
        k s u ≠ k s v ∧ (k s u - k s v = 2 ∨ k s u - k s v = 4))
    (hno_inl_adj : ∀ i j : Fin n, ¬ T.Adj (Sum.inl i) (Sum.inl j)) :
    IsFullSteinerTree T pos := by
  rw [isFullSteinerTree_iff]
  refine ⟨htree, hterm, hstein, ?_, ?_⟩
  · intro u v huv
    rcases u with i | s
    · rcases v with j | s
      · exact (hno_inl_adj i j huv).elim
      · obtain ⟨hr, hsub⟩ := hray s (Sum.inl i) huv.symm
        exact (complex_ray_dist_and_dir hr hL hsub).1
    · obtain ⟨hr, hsub⟩ := hray s v huv
      exact (complex_ray_dist_and_dir hr hL hsub).1.symm
  · intro s u v hu hv huv
    obtain ⟨hru, hsubu⟩ := hray s u hu
    obtain ⟨hrv, hsubv⟩ := hray s v hv
    obtain ⟨hk1, hk2⟩ := hk_diff s u v hu hv huv
    exact steiner_angle_of_complex_rays hru hrv hL hk1 hk2 hsubu hsubv

private lemma terminalRoot_of_complex_rays {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) {j₀ j : Fin n} {s₀ s : ι}
    (hadj₀ : T.Adj (Sum.inl j₀) (Sum.inr s₀)) (hadj : T.Adj (Sum.inl j) (Sum.inr s))
    {r₀ r : ℝ} {k₀ k m : Fin 6} {L : ℂ} (hr₀ : 0 < r₀) (hr : 0 < r) (hL : L ≠ 0)
    (hm : k₀ - k = m)
    (h₀ : planarToComplex (pos (Sum.inl j₀)) - planarToComplex (pos (Sum.inr s₀)) =
      (r₀ : ℂ) * sixthRoot k₀ * L)
    (hj : planarToComplex (pos (Sum.inl j)) - planarToComplex (pos (Sum.inr s)) =
      (r : ℂ) * sixthRoot k * L) :
    terminalRoot T pos j₀ j = sixthRoot m := by
  subst hm
  have hdir₀ : terminalDir T pos j₀ = edgeUnitDir pos (Sum.inr s₀) (Sum.inl j₀) := by
    rw [terminalDir_apply, terminalNeighbor_eq_of_adj hT hadj₀]
  have hdir : terminalDir T pos j = edgeUnitDir pos (Sum.inr s) (Sum.inl j) := by
    rw [terminalDir_apply, terminalNeighbor_eq_of_adj hT hadj]
  obtain ⟨_, _, hc₀⟩ := complex_ray_dist_and_dir hr₀ hL h₀
  obtain ⟨_, _, hc⟩ := complex_ray_dist_and_dir hr hL hj
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hunit_L : (L / (‖L‖ : ℂ)) * starRingEnd ℂ (L / (‖L‖ : ℂ)) = 1 := by
    rw [Complex.mul_conj', norm_div, Complex.norm_of_nonneg hL_pos.le, div_self hL_pos.ne',
      Complex.ofReal_one, one_pow]
  rw [terminalRoot_eq_mul_conj hT j₀ j, hdir₀, hdir, hc₀, hc, map_mul, sixthRoot_sub_mod]
  linear_combination (sixthRoot k₀ * starRingEnd ℂ (sixthRoot k)) * hunit_L

/-! ### Section 1: Example `Ex0` (`n = 3`) and Section 6.1 Steiner Point Verification -/

/-- First terminal `P₁ = (4, 4)` of Example `Ex0` (`\label{Ex0}`, line 171). -/
noncomputable def ex0P1 : EuclideanSpace ℝ (Fin 2) := planarCoord 4 4

/-- Second terminal `P₂ = (2, 1)` of Example `Ex0` (`\label{Ex0}`, line 171). -/
noncomputable def ex0P2 : EuclideanSpace ℝ (Fin 2) := planarCoord 2 1

/-- Third terminal `P₃ = (7, 1)` of Example `Ex0` (`\label{Ex0}`, line 171). -/
noncomputable def ex0P3 : EuclideanSpace ℝ (Fin 2) := planarCoord 7 1

/-- Three-terminal star graph on `Fin 3 ⊕ Fin 1` joining all terminals to Steiner vertex `0`. -/
def ex0Graph : SimpleGraph (Fin 3 ⊕ Fin 1) where
  Adj u v := match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun v h ↦ by cases v <;> exact h⟩

private instance instDecidableEx0Adj : DecidableRel ex0Graph.Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [ex0Graph] <;> infer_instance

/-- Planar vertex positions of Example `Ex0`, placing the unique Steiner vertex at
`steinerPointPlanar ex0P1 ex0P2 ex0P3`. -/
noncomputable def ex0Pos : (Fin 3 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 2)
  | Sum.inl 0 => ex0P1
  | Sum.inl 1 => ex0P2
  | Sum.inl 2 => ex0P3
  | Sum.inr 0 => steinerPointPlanar ex0P1 ex0P2 ex0P3

/-- Explicit coordinate unfolding of `ex0Pos`. -/
theorem ex0Pos_def :
    ex0Pos (Sum.inl 0) = ex0P1 ∧ ex0Pos (Sum.inl 1) = ex0P2 ∧
      ex0Pos (Sum.inl 2) = ex0P3 ∧ ex0Pos (Sum.inr 0) = steinerPointPlanar ex0P1 ex0P2 ex0P3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The terminals `P₁ = (4, 4)`, `P₂ = (2, 1)`, `P₃ = (7, 1)` of Example `Ex0` are positively
(counterclockwise) oriented and have all three interior angles strictly less than `2π / 3`. -/
theorem ex0_triangle_hypotheses :
    0 < (starRingEnd ℂ (planarToComplex ex0P2 - planarToComplex ex0P1) *
        (planarToComplex ex0P3 - planarToComplex ex0P1)).im ∧
      ∠ ex0P2 ex0P1 ex0P3 < 2 * Real.pi / 3 ∧
      ∠ ex0P1 ex0P2 ex0P3 < 2 * Real.pi / 3 ∧
      ∠ ex0P1 ex0P3 ex0P2 < 2 * Real.pi / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ex0P1, ex0P2, ex0P3]; norm_num
  · refine angle_lt_two_pi_div_three_of_inner_pos ?_ ?_ ?_
    · intro h; have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp [ex0P1, ex0P2] at h0; norm_num at h0
    · intro h; have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp [ex0P1, ex0P3] at h0; norm_num at h0
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ex0P1, ex0P2, ex0P3]; norm_num
  · refine angle_lt_two_pi_div_three_of_inner_pos ?_ ?_ ?_
    · intro h; have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp [ex0P1, ex0P2] at h0; norm_num at h0
    · intro h; have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp [ex0P2, ex0P3] at h0; norm_num at h0
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ex0P1, ex0P2, ex0P3]; norm_num
  · refine angle_lt_two_pi_div_three_of_inner_pos ?_ ?_ ?_
    · intro h; have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp [ex0P1, ex0P3] at h0; norm_num at h0
    · intro h; have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp [ex0P2, ex0P3] at h0; norm_num at h0
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ex0P1, ex0P2, ex0P3]; norm_num

/-- Example `Ex0` (`ex0Graph`, `ex0Pos`) is a genuine `3`-terminal planar full Steiner tree,
establishing intended-domain non-vacuity of `steinerPointPlanar_spec` and `IsFullSteinerTree`
for `n = 3`. -/
theorem isFullSteinerTree_ex0 : IsFullSteinerTree ex0Graph ex0Pos := by
  let _ : DecidableRel ex0Graph.Adj := instDecidableEx0Adj
  obtain ⟨horient, hang1, hang2, hang3⟩ := ex0_triangle_hypotheses
  obtain ⟨⟨hne1, hne2, hne3⟩, _, ⟨hs12, hs23, hs31⟩, _, _⟩ :=
    steinerPointPlanar_spec horient hang1 hang2 hang3
  have hconn : ex0Graph.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inr 0, fun v ↦ ?_⟩
    rcases v with j | s
    · fin_cases j <;> exact Adj.reachable (by decide)
    · fin_cases s; exact Reachable.refl _
  have hcard : Nat.card ex0Graph.edgeSet + 1 = Nat.card (Fin 3 ⊕ Fin 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  rw [isFullSteinerTree_iff]
  refine ⟨isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [ex0Graph.ncard_neighborSet, ← ex0Graph.card_neighborFinset_eq_degree]
    fin_cases j <;> decide
  · intro s
    rw [ex0Graph.ncard_neighborSet, ← ex0Graph.card_neighborFinset_eq_degree]
    fin_cases s; decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp [ex0Graph] at huv <;> dsimp [ex0Pos]
    · exact hne1.symm
    · exact hne2.symm
    · exact hne3.symm
    · exact hne1
    · exact hne2
    · exact hne3
  · intro s u v hu hv huv
    fin_cases s; fin_cases u <;> fin_cases v <;> simp [ex0Graph] at hu hv huv <;> dsimp [ex0Pos]
    · exact hs12
    · rw [EuclideanGeometry.angle_comm]; exact hs31
    · rw [EuclideanGeometry.angle_comm]; exact hs12
    · exact hs23
    · exact hs31
    · rw [EuclideanGeometry.angle_comm]; exact hs23

/-- Complete evaluation of Example `Ex0` (`\label{Ex0}`, lines 169–176) and Section 6.1
(lines 830–834): `steinerTreeLength ex0Graph ex0Pos = √(28 + 15√3) ∈ (7.347159, 7.347161)` and
`steinerPointComplex` lies in `(4.108003, 4.108005) + I * (2.416636, 2.416638)`. -/
theorem ex0_length_and_steinerPoint_bounds :
    steinerTreeLength ex0Graph ex0Pos = Real.sqrt (28 + 15 * Real.sqrt 3) ∧
      (7.347159 : ℝ) < steinerTreeLength ex0Graph ex0Pos ∧
      steinerTreeLength ex0Graph ex0Pos < (7.347161 : ℝ) ∧
      (4.108003 : ℝ) <
        (steinerPointComplex (planarToComplex ex0P1) (planarToComplex ex0P2)
          (planarToComplex ex0P3)).re ∧
      (steinerPointComplex (planarToComplex ex0P1) (planarToComplex ex0P2)
          (planarToComplex ex0P3)).re < (4.108005 : ℝ) ∧
      (2.416636 : ℝ) <
        (steinerPointComplex (planarToComplex ex0P1) (planarToComplex ex0P2)
          (planarToComplex ex0P3)).im ∧
      (steinerPointComplex (planarToComplex ex0P1) (planarToComplex ex0P2)
          (planarToComplex ex0P3)).im < (2.416638 : ℝ) := by
  obtain ⟨horient, hang1, hang2, hang3⟩ := ex0_triangle_hypotheses
  have hspec := (steinerPointPlanar_spec horient hang1 hang2 hang3).2.2.2.1.2
  have hz1 : planarToComplex ex0P1 = 4 + 4 * Complex.I := by simp [ex0P1]; ring
  have hz2 : planarToComplex ex0P2 = 2 + Complex.I := by simp [ex0P2]
  have hz3 : planarToComplex ex0P3 = 7 + Complex.I := by simp [ex0P3]
  have hlen : steinerTreeLength ex0Graph ex0Pos = Real.sqrt (28 + 15 * Real.sqrt 3) := by
    rw [steinerTreeLength_three_eq isFullSteinerTree_ex0 0]
    dsimp [ex0Pos]
    rw [_root_.dist_comm _ ex0P1, _root_.dist_comm _ ex0P2, _root_.dist_comm _ ex0P3, hspec,
      hz1, hz2, hz3]
    exact length_example_three_terminals
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  have hlen_lo : (7.347159 : ℝ) < Real.sqrt (28 + 15 * Real.sqrt 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.347159)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hlen_hi : Real.sqrt (28 + 15 * Real.sqrt 3) < (7.347161 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.347161)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsp : steinerPointComplex (planarToComplex ex0P1) (planarToComplex ex0P2)
        (planarToComplex ex0P3) =
      ((731 + 95 * Real.sqrt 3 : ℝ) / 218 : ℝ) +
        Complex.I * (((293 + 135 * Real.sqrt 3 : ℝ) / 218 : ℝ) : ℂ) := by
    rw [hz1, hz2, hz3]; exact steinerPointComplex_example_three_terminals.2
  refine ⟨hlen, hlen ▸ hlen_lo, hlen ▸ hlen_hi, ?_, ?_, ?_, ?_⟩
  · rw [hsp]; simp; linarith
  · rw [hsp]; simp; linarith
  · rw [hsp]; simp; linarith
  · rw [hsp]; simp; linarith

/-! ### Section 2: Example `Ex1` (`n = 4`) and Corollary `Cor2` Positivizing Rotation -/

/-- Terminals `P₁, P₂, P₃, P₄` and exact Steiner points `S₁, S₂` of Example `Ex1`
(`\label{Ex1}`, lines 215 and 221–222), indexed over `Fin 4 ⊕ Fin 2`. -/
noncomputable def ex1Pos : (Fin 4 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2)
  | Sum.inl 0 => planarCoord 2 6
  | Sum.inl 1 => planarCoord 1 1
  | Sum.inl 2 => planarCoord 9 2
  | Sum.inl 3 => planarCoord 6 7
  | Sum.inr 0 => planarCoord (5587 / 3386 + 1743 / 3386 * Real.sqrt 3)
      (11183 / 3386 + 12107 / 10158 * Real.sqrt 3)
  | Sum.inr 1 => planarCoord (25479 / 3386 - 3711 / 3386 * Real.sqrt 3)
      (16193 / 3386 + 2267 / 3386 * Real.sqrt 3)

/-- Explicit coordinate table for `ex1Pos`. -/
theorem ex1Pos_def :
    ex1Pos (Sum.inl 0) = planarCoord 2 6 ∧
      ex1Pos (Sum.inl 1) = planarCoord 1 1 ∧
      ex1Pos (Sum.inl 2) = planarCoord 9 2 ∧
      ex1Pos (Sum.inl 3) = planarCoord 6 7 ∧
      ex1Pos (Sum.inr 0) = planarCoord (5587 / 3386 + 1743 / 3386 * Real.sqrt 3)
        (11183 / 3386 + 12107 / 10158 * Real.sqrt 3) ∧
      ex1Pos (Sum.inr 1) = planarCoord (25479 / 3386 - 3711 / 3386 * Real.sqrt 3)
        (16193 / 3386 + 2267 / 3386 * Real.sqrt 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def ex1ComplexVec : ℂ :=
  ((-9 / 2 - 3 * Real.sqrt 3 : ℝ) : ℂ) + Complex.I * ((7 + 5 * Real.sqrt 3 / 2 : ℝ) : ℂ)

private lemma ex1ComplexVec_norm : ‖ex1ComplexVec‖ = Real.sqrt (115 + 62 * Real.sqrt 3) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [ex1ComplexVec, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Complex.sq_norm,
    Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  simp; nlinarith [hs3_sq]

private lemma ex1ComplexVec_ne_zero : ex1ComplexVec ≠ 0 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact norm_ne_zero_iff.mp (by rw [ex1ComplexVec_norm]; positivity)

private noncomputable def ex1RayLen : Fin 2 → (Fin 4 ⊕ Fin 2) → ℝ
  | 0, Sum.inl 0 => 1557 / 1693 - 2533 / 5079 * Real.sqrt 3
  | 0, Sum.inl 1 => 1101 / 5079 + 275 / 5079 * Real.sqrt 3
  | 0, Sum.inr 1 => -7737 / 5079 + 5084 / 5079 * Real.sqrt 3
  | 1, Sum.inr 0 => -7737 / 5079 + 5084 / 5079 * Real.sqrt 3
  | 1, Sum.inl 2 => 809 / 1693 - 127 / 1693 * Real.sqrt 3
  | 1, Sum.inl 3 => 1539 / 1693 - 815 / 1693 * Real.sqrt 3
  | _, _ => 0

private def ex1RayIdx : Fin 2 → (Fin 4 ⊕ Fin 2) → Fin 6
  | 0, Sum.inl 0 => 0
  | 0, Sum.inl 1 => 2
  | 0, Sum.inr 1 => 4
  | 1, Sum.inr 0 => 1
  | 1, Sum.inl 2 => 3
  | 1, Sum.inl 3 => 5
  | _, _ => 0

private lemma ex1RayLen_pos :
    0 < ex1RayLen 0 (Sum.inl 0) ∧ 0 < ex1RayLen 0 (Sum.inl 1) ∧
      0 < ex1RayLen 0 (Sum.inr 1) ∧ 0 < ex1RayLen 1 (Sum.inr 0) ∧
      0 < ex1RayLen 1 (Sum.inl 2) ∧ 0 < ex1RayLen 1 (Sum.inl 3) := by
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  exact ⟨by change (0 : ℝ) < 1557 / 1693 - 2533 / 5079 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < 1101 / 5079 + 275 / 5079 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -7737 / 5079 + 5084 / 5079 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -7737 / 5079 + 5084 / 5079 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < 809 / 1693 - 127 / 1693 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < 1539 / 1693 - 815 / 1693 * Real.sqrt 3; linarith⟩

private lemma ex1_edge_rays :
    planarToComplex (ex1Pos (Sum.inl 0)) - planarToComplex (ex1Pos (Sum.inr 0)) =
      (ex1RayLen 0 (Sum.inl 0) : ℂ) * sixthRoot 0 * ex1ComplexVec ∧
    planarToComplex (ex1Pos (Sum.inl 1)) - planarToComplex (ex1Pos (Sum.inr 0)) =
      (ex1RayLen 0 (Sum.inl 1) : ℂ) * sixthRoot 2 * ex1ComplexVec ∧
    planarToComplex (ex1Pos (Sum.inr 1)) - planarToComplex (ex1Pos (Sum.inr 0)) =
      (ex1RayLen 0 (Sum.inr 1) : ℂ) * sixthRoot 4 * ex1ComplexVec ∧
    planarToComplex (ex1Pos (Sum.inr 0)) - planarToComplex (ex1Pos (Sum.inr 1)) =
      (ex1RayLen 1 (Sum.inr 0) : ℂ) * sixthRoot 1 * ex1ComplexVec ∧
    planarToComplex (ex1Pos (Sum.inl 2)) - planarToComplex (ex1Pos (Sum.inr 1)) =
      (ex1RayLen 1 (Sum.inl 2) : ℂ) * sixthRoot 3 * ex1ComplexVec ∧
    planarToComplex (ex1Pos (Sum.inl 3)) - planarToComplex (ex1Pos (Sum.inr 1)) =
      (ex1RayLen 1 (Sum.inl 3) : ℂ) * sixthRoot 5 * ex1ComplexVec := by
  obtain ⟨hs2, hs3, hs4⟩ := sqrt_three_pows
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change planarToComplex (planarCoord 2 6) -
        planarToComplex (planarCoord (5587 / 3386 + 1743 / 3386 * Real.sqrt 3)
          (11183 / 3386 + 12107 / 10158 * Real.sqrt 3)) =
      ((1557 / 1693 - 2533 / 5079 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 0 * ex1ComplexVec
    rw [sixthRoot_zero, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 1 1) -
        planarToComplex (planarCoord (5587 / 3386 + 1743 / 3386 * Real.sqrt 3)
          (11183 / 3386 + 12107 / 10158 * Real.sqrt 3)) =
      ((1101 / 5079 + 275 / 5079 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 2 * ex1ComplexVec
    rw [sixthRoot_two, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (25479 / 3386 - 3711 / 3386 * Real.sqrt 3)
        (16193 / 3386 + 2267 / 3386 * Real.sqrt 3)) -
        planarToComplex (planarCoord (5587 / 3386 + 1743 / 3386 * Real.sqrt 3)
          (11183 / 3386 + 12107 / 10158 * Real.sqrt 3)) =
      ((-7737 / 5079 + 5084 / 5079 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 4 * ex1ComplexVec
    rw [sixthRoot_four, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (5587 / 3386 + 1743 / 3386 * Real.sqrt 3)
        (11183 / 3386 + 12107 / 10158 * Real.sqrt 3)) -
        planarToComplex (planarCoord (25479 / 3386 - 3711 / 3386 * Real.sqrt 3)
          (16193 / 3386 + 2267 / 3386 * Real.sqrt 3)) =
      ((-7737 / 5079 + 5084 / 5079 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 1 * ex1ComplexVec
    rw [sixthRoot_one, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 9 2) -
        planarToComplex (planarCoord (25479 / 3386 - 3711 / 3386 * Real.sqrt 3)
          (16193 / 3386 + 2267 / 3386 * Real.sqrt 3)) =
      ((809 / 1693 - 127 / 1693 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 3 * ex1ComplexVec
    rw [sixthRoot_three, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 6 7) -
        planarToComplex (planarCoord (25479 / 3386 - 3711 / 3386 * Real.sqrt 3)
          (16193 / 3386 + 2267 / 3386 * Real.sqrt 3)) =
      ((1539 / 1693 - 815 / 1693 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 5 * ex1ComplexVec
    rw [sixthRoot_five, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]

/-- Example `Ex1` (`symmetricFourSteinerGraph`, `ex1Pos`) is a genuine `4`-terminal planar full
Steiner tree with exact `2π / 3` angles at both Steiner vertices `S₁` and `S₂`. -/
theorem isFullSteinerTree_ex1 : IsFullSteinerTree symmetricFourSteinerGraph ex1Pos := by
  have hsym := isFullSteinerTree_symmetricFourSteiner
  obtain ⟨hp0, hp1, hp01, hp10, hp2, hp3⟩ := ex1RayLen_pos
  obtain ⟨hr0, hr1, hr01, hr10, hr2, hr3⟩ := ex1_edge_rays
  refine isFullSteinerTree_of_vertex_rays hsym.isTree hsym.terminal_deg hsym.steiner_deg
    ex1ComplexVec_ne_zero ex1RayLen ex1RayIdx ?_ ?_ ?_
  · intro s v hadj
    rw [symmetricFourSteinerGraph_adj_iff] at hadj
    fin_cases s <;> fin_cases v <;> simp at hadj
    · exact ⟨hp0, hr0⟩
    · exact ⟨hp1, hr1⟩
    · exact ⟨hp01, hr01⟩
    · exact ⟨hp2, hr2⟩
    · exact ⟨hp3, hr3⟩
    · exact ⟨hp10, hr10⟩
  · intro s u v hu hv huv
    rw [symmetricFourSteinerGraph_adj_iff] at hu hv
    fin_cases s <;> fin_cases u <;> fin_cases v <;> simp at hu hv huv <;> decide
  · intro i j hadj
    rw [symmetricFourSteinerGraph_adj_iff] at hadj; simp at hadj

/-- Exact Euclidean lengths of all five edges of Example `Ex1` (`\label{Ex1}`, lines 213–223). -/
theorem ex1_edge_lengths :
    let L := Real.sqrt (115 + 62 * Real.sqrt 3)
    dist (ex1Pos (Sum.inr 0)) (ex1Pos (Sum.inl 0)) =
        (1557 / 1693 - 2533 / 5079 * Real.sqrt 3) * L ∧
      dist (ex1Pos (Sum.inr 0)) (ex1Pos (Sum.inl 1)) =
        (1101 / 5079 + 275 / 5079 * Real.sqrt 3) * L ∧
      dist (ex1Pos (Sum.inr 0)) (ex1Pos (Sum.inr 1)) =
        (-7737 / 5079 + 5084 / 5079 * Real.sqrt 3) * L ∧
      dist (ex1Pos (Sum.inr 1)) (ex1Pos (Sum.inl 2)) =
        (809 / 1693 - 127 / 1693 * Real.sqrt 3) * L ∧
      dist (ex1Pos (Sum.inr 1)) (ex1Pos (Sum.inl 3)) =
        (1539 / 1693 - 815 / 1693 * Real.sqrt 3) * L := by
  intro L
  obtain ⟨hp0, hp1, hp01, _, hp2, hp3⟩ := ex1RayLen_pos
  obtain ⟨hr0, hr1, hr01, _, hr2, hr3⟩ := ex1_edge_rays
  have hL := ex1ComplexVec_ne_zero
  have hnorm : ‖ex1ComplexVec‖ = L := ex1ComplexVec_norm
  exact ⟨hnorm ▸ (complex_ray_dist_and_dir hp0 hL hr0).2.1,
    hnorm ▸ (complex_ray_dist_and_dir hp1 hL hr1).2.1,
    hnorm ▸ (complex_ray_dist_and_dir hp01 hL hr01).2.1,
    hnorm ▸ (complex_ray_dist_and_dir hp2 hL hr2).2.1,
    hnorm ▸ (complex_ray_dist_and_dir hp3 hL hr3).2.1⟩

/-- Relative $6$th-root assignment `(1, υ₄, υ₃, υ₁)` and total Euclidean tree length
`√(115 + 62√3) ∈ (14.912650, 14.912652)` of Example `Ex1` via `steinerTreeLength_eq_norm_sum`. -/
theorem ex1_terminalRoots_and_length :
    terminalRoot symmetricFourSteinerGraph ex1Pos 0 0 = sixthRoot 0 ∧
      terminalRoot symmetricFourSteinerGraph ex1Pos 0 1 = sixthRoot 4 ∧
      terminalRoot symmetricFourSteinerGraph ex1Pos 0 2 = sixthRoot 3 ∧
      terminalRoot symmetricFourSteinerGraph ex1Pos 0 3 = sixthRoot 1 ∧
      steinerTreeLength symmetricFourSteinerGraph ex1Pos = Real.sqrt (115 + 62 * Real.sqrt 3) ∧
      (14.912650 : ℝ) < steinerTreeLength symmetricFourSteinerGraph ex1Pos ∧
      steinerTreeLength symmetricFourSteinerGraph ex1Pos < (14.912652 : ℝ) := by
  have hT := isFullSteinerTree_ex1
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  obtain ⟨hp0, hp1, _, _, hp2, hp3⟩ := ex1RayLen_pos
  obtain ⟨hr0, hr1, _, _, hr2, hr3⟩ := ex1_edge_rays
  have hL := ex1ComplexVec_ne_zero
  have hadj0 : symmetricFourSteinerGraph.Adj (Sum.inl 0) (Sum.inr 0) := by
    rw [symmetricFourSteinerGraph_adj_iff]; left; exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hadj1 : symmetricFourSteinerGraph.Adj (Sum.inl 1) (Sum.inr 0) := by
    rw [symmetricFourSteinerGraph_adj_iff]; left
    exact ⟨1, 0, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hadj2 : symmetricFourSteinerGraph.Adj (Sum.inl 2) (Sum.inr 1) := by
    rw [symmetricFourSteinerGraph_adj_iff]; left
    exact ⟨2, 1, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hadj3 : symmetricFourSteinerGraph.Adj (Sum.inl 3) (Sum.inr 1) := by
    rw [symmetricFourSteinerGraph_adj_iff]; left
    exact ⟨3, 1, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have ht0 : terminalRoot symmetricFourSteinerGraph ex1Pos 0 0 = sixthRoot 0 := by simp
  have ht1 : terminalRoot symmetricFourSteinerGraph ex1Pos 0 1 = sixthRoot 4 :=
    terminalRoot_of_complex_rays hT hadj0 hadj1 hp0 hp1 hL (by decide) hr0 hr1
  have ht2 : terminalRoot symmetricFourSteinerGraph ex1Pos 0 2 = sixthRoot 3 :=
    terminalRoot_of_complex_rays hT hadj0 hadj2 hp0 hp2 hL (by decide) hr0 hr2
  have ht3 : terminalRoot symmetricFourSteinerGraph ex1Pos 0 3 = sixthRoot 1 :=
    terminalRoot_of_complex_rays hT hadj0 hadj3 hp0 hp3 hL (by decide) hr0 hr3
  have hz0 : ex1Pos (Sum.inl 0) = planarCoord 2 6 := rfl
  have hz1 : ex1Pos (Sum.inl 1) = planarCoord 1 1 := rfl
  have hz2 : ex1Pos (Sum.inl 2) = planarCoord 9 2 := rfl
  have hz3 : ex1Pos (Sum.inl 3) = planarCoord 6 7 := rfl
  have hsum : ∑ j : Fin 4,
      planarToComplex (ex1Pos (Sum.inl j)) * terminalRoot symmetricFourSteinerGraph ex1Pos 0 j =
        ex1ComplexVec := by
    let f : Fin 4 → ℂ := fun j ↦
      planarToComplex (ex1Pos (Sum.inl j)) * terminalRoot symmetricFourSteinerGraph ex1Pos 0 j
    change ∑ j : Fin 4, f j = ex1ComplexVec
    rw [Fin.sum_univ_four]
    dsimp [f]
    rw [ht0, ht1, ht2, ht3, hz0, hz1, hz2, hz3, sixthRoot_zero, sixthRoot_four, sixthRoot_three,
      sixthRoot_one, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring
  have hlen : steinerTreeLength symmetricFourSteinerGraph ex1Pos =
      Real.sqrt (115 + 62 * Real.sqrt 3) := by
    rw [steinerTreeLength_eq_norm_sum hT (by decide) 0, hsum, ex1ComplexVec_norm]
  have hlo : (14.912650 : ℝ) < Real.sqrt (115 + 62 * Real.sqrt 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14.912650)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hhi : Real.sqrt (115 + 62 * Real.sqrt 3) < (14.912652 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14.912652)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact ⟨ht0, ht1, ht2, ht3, hlen, hlen ▸ hlo, hlen ▸ hhi⟩

/-- Rotation angle `φ = π + arcsin(√(8676625 - 1188486√3) / 3386)` from Section 3, lines 328–330
for Example `Ex1`. -/
noncomputable def ex1RotationAngle : ℝ :=
  Real.pi + Real.arcsin (Real.sqrt (8676625 - 1188486 * Real.sqrt 3) / 3386)

/-- Unit complex rotation `w₀ = cos φ + I * sin φ` from Section 3, line 329 for Example `Ex1`. -/
noncomputable def ex1Rotation : ℂ :=
  Real.cos ex1RotationAngle + Complex.I * Real.sin ex1RotationAngle

/-- Explicit verification of the "good" rotation `w₀` for Example `Ex1` (lines 328–330):
`‖ex1Rotation‖ = 1` and rotating the terminals by `ex1Rotation` makes the complex Steiner sum equal
to the positive real tree length `√(115 + 62√3)` with zero imaginary part and strictly positive
real part. -/
theorem ex1_rotation_steinerComplexSum_pos_real :
    ‖ex1Rotation‖ = 1 ∧
      ∑ j : Fin 4, (ex1Rotation * planarToComplex (ex1Pos (Sum.inl j))) *
          terminalRoot symmetricFourSteinerGraph ex1Pos 0 j =
        (steinerTreeLength symmetricFourSteinerGraph ex1Pos : ℂ) ∧
      (∑ j : Fin 4, (ex1Rotation * planarToComplex (ex1Pos (Sum.inl j))) *
          terminalRoot symmetricFourSteinerGraph ex1Pos 0 j).im = 0 ∧
      0 < (∑ j : Fin 4, (ex1Rotation * planarToComplex (ex1Pos (Sum.inl j))) *
          terminalRoot symmetricFourSteinerGraph ex1Pos 0 j).re := by
  obtain ⟨ht0, ht1, ht2, ht3, hlen, _, _⟩ := ex1_terminalRoots_and_length
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set s : ℝ := Real.sqrt (8676625 - 1188486 * Real.sqrt 3) / 3386
  have hrad_pos : (0 : ℝ) < 8676625 - 1188486 * Real.sqrt 3 := by linarith
  have hs_nonneg : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hs_le_one : s ≤ 1 := by
    dsimp [s]
    rw [div_le_one (by norm_num : (0 : ℝ) < 3386), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3386)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hw_sin : Real.sin ex1RotationAngle = -s := by
    rw [ex1RotationAngle, add_comm Real.pi, Real.sin_add_pi,
      Real.sin_arcsin (by linarith) hs_le_one]
  have hw_cos : Real.cos ex1RotationAngle = -Real.sqrt (1 - s ^ 2) := by
    rw [ex1RotationAngle, add_comm Real.pi, Real.cos_add_pi, Real.cos_arcsin]
  have hw_norm : ‖ex1Rotation‖ = 1 := by
    rw [ex1Rotation, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, one_pow]
    linarith [Real.sin_sq_add_cos_sq ex1RotationAngle]
  set L : ℝ := Real.sqrt (115 + 62 * Real.sqrt 3)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hL_sq : L ^ 2 = 115 + 62 * Real.sqrt 3 := Real.sq_sqrt (by linarith)
  have hs_eq : s = (7 + 5 * Real.sqrt 3 / 2) / L := by
    have hrhs_nonneg : 0 ≤ (7 + 5 * Real.sqrt 3 / 2) / L :=
      div_nonneg (by linarith) hL_pos.le
    rw [← sq_eq_sq₀ hs_nonneg hrhs_nonneg]
    dsimp [s]
    rw [div_pow, div_pow, Real.sq_sqrt hrad_pos.le, hL_sq]
    field_simp [hL_pos.ne']
    nlinarith [hs3_sq]
  have hcos_eq : Real.sqrt (1 - s ^ 2) = (9 / 2 + 3 * Real.sqrt 3) / L := by
    have hrhs_nonneg : 0 ≤ (9 / 2 + 3 * Real.sqrt 3) / L :=
      div_nonneg (by linarith) hL_pos.le
    have h1_sub : 0 ≤ 1 - s ^ 2 := by nlinarith [hs_nonneg, hs_le_one]
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) hrhs_nonneg, Real.sq_sqrt h1_sub, hs_eq, div_pow, div_pow,
      hL_sq]
    field_simp [hL_pos.ne']
    nlinarith [hs3_sq]
  have hc_vec : starRingEnd ℂ ex1ComplexVec =
      ((-9 / 2 - 3 * Real.sqrt 3 : ℝ) : ℂ) - Complex.I * ((7 + 5 * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [ex1ComplexVec, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hw0_eq : ex1Rotation = starRingEnd ℂ ex1ComplexVec / (L : ℂ) := by
    rw [ex1Rotation, hw_cos, hw_sin, hcos_eq, hs_eq, hc_vec]
    apply Complex.ext <;> simp <;> ring
  have hz0 : ex1Pos (Sum.inl 0) = planarCoord 2 6 := rfl
  have hz1 : ex1Pos (Sum.inl 1) = planarCoord 1 1 := rfl
  have hz2 : ex1Pos (Sum.inl 2) = planarCoord 9 2 := rfl
  have hz3 : ex1Pos (Sum.inl 3) = planarCoord 6 7 := rfl
  have hsum : ∑ j : Fin 4,
      planarToComplex (ex1Pos (Sum.inl j)) * terminalRoot symmetricFourSteinerGraph ex1Pos 0 j =
        ex1ComplexVec := by
    let f : Fin 4 → ℂ := fun j ↦
      planarToComplex (ex1Pos (Sum.inl j)) * terminalRoot symmetricFourSteinerGraph ex1Pos 0 j
    change ∑ j : Fin 4, f j = ex1ComplexVec
    rw [Fin.sum_univ_four]
    dsimp [f]
    rw [ht0, ht1, ht2, ht3, hz0, hz1, hz2, hz3, sixthRoot_zero, sixthRoot_four, sixthRoot_three,
      sixthRoot_one, ex1ComplexVec]
    apply Complex.ext <;> simp <;> ring
  have hrot_sum : ∑ j : Fin 4, (ex1Rotation * planarToComplex (ex1Pos (Sum.inl j))) *
        terminalRoot symmetricFourSteinerGraph ex1Pos 0 j =
      (steinerTreeLength symmetricFourSteinerGraph ex1Pos : ℂ) := by
    have hfac : ∑ j : Fin 4, (ex1Rotation * planarToComplex (ex1Pos (Sum.inl j))) *
          terminalRoot symmetricFourSteinerGraph ex1Pos 0 j =
        ex1Rotation * ∑ j : Fin 4, planarToComplex (ex1Pos (Sum.inl j)) *
          terminalRoot symmetricFourSteinerGraph ex1Pos 0 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hfac, hsum, hw0_eq, hlen, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _) _,
      Complex.mul_conj', ex1ComplexVec_norm, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hL_pos.ne')]
  exact ⟨hw_norm, hrot_sum, by rw [hrot_sum, Complex.ofReal_im],
    by rw [hrot_sum, Complex.ofReal_re, hlen]; exact hL_pos⟩

/-! ### Section 3: Example `ExSt5` (`n = 5`, lines 351–368) -/

private def exSt5Adj : (Fin 5 ⊕ Fin 3) → (Fin 5 ⊕ Fin 3) → Prop
  | Sum.inl j, Sum.inr s =>
      (j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 0) ∨ (j = 2 ∧ s = 1) ∨ (j = 3 ∧ s = 2) ∨ (j = 4 ∧ s = 2)
  | Sum.inr s, Sum.inl j =>
      (j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 0) ∨ (j = 2 ∧ s = 1) ∨ (j = 3 ∧ s = 2) ∨ (j = 4 ∧ s = 2)
  | Sum.inr s₁, Sum.inr s₂ => (s₁ = 0 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 0) ∨
      (s₁ = 1 ∧ s₂ = 2) ∨ (s₁ = 2 ∧ s₂ = 1)
  | Sum.inl _, Sum.inl _ => False

private instance instDecidableExSt5Adj : DecidableRel exSt5Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [exSt5Adj] <;> infer_instance

/-- Five-terminal Steiner caterpillar topology on `Fin 5 ⊕ Fin 3` for Example `ExSt5`
(`\label{ExSt5}`, Figure 4(a)): `S₁` joins `P₁, P₂, S₂`, `S₂` joins `S₁, P₃, S₃`, and `S₃` joins
`S₂, P₄, P₅`. -/
def exSt5Graph : SimpleGraph (Fin 5 ⊕ Fin 3) where
  Adj := exSt5Adj
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> exact absurd h (by decide)⟩

/-- Terminals `P₁, …, P₅` and exact Steiner points `S₁, S₂, S₃` of Example `ExSt5`
(`\label{ExSt5}`, lines 352 and 364). -/
noncomputable def exSt5Pos : (Fin 5 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 2)
  | Sum.inl 0 => planarCoord 3 9
  | Sum.inl 1 => planarCoord 1 6
  | Sum.inl 2 => planarCoord 6 3
  | Sum.inl 3 => planarCoord 10 7
  | Sum.inl 4 => planarCoord 8 10
  | Sum.inr 0 => planarCoord (602 / 229 + 391 / 1374 * Real.sqrt 3)
      (2847 / 458 + 493 / 687 * Real.sqrt 3)
  | Sum.inr 1 => planarCoord (1430 / 229 - 395 / 1374 * Real.sqrt 3)
      (2901 / 458 - 50 / 687 * Real.sqrt 3)
  | Sum.inr 2 => planarCoord (1755 / 229 + 200 / 687 * Real.sqrt 3)
      (1598 / 229 + 355 / 687 * Real.sqrt 3)

/-- Explicit coordinate table for `exSt5Pos`. -/
theorem exSt5Pos_def :
    exSt5Pos (Sum.inl 0) = planarCoord 3 9 ∧
      exSt5Pos (Sum.inl 1) = planarCoord 1 6 ∧
      exSt5Pos (Sum.inl 2) = planarCoord 6 3 ∧
      exSt5Pos (Sum.inl 3) = planarCoord 10 7 ∧
      exSt5Pos (Sum.inl 4) = planarCoord 8 10 ∧
      exSt5Pos (Sum.inr 0) = planarCoord (602 / 229 + 391 / 1374 * Real.sqrt 3)
        (2847 / 458 + 493 / 687 * Real.sqrt 3) ∧
      exSt5Pos (Sum.inr 1) = planarCoord (1430 / 229 - 395 / 1374 * Real.sqrt 3)
        (2901 / 458 - 50 / 687 * Real.sqrt 3) ∧
      exSt5Pos (Sum.inr 2) = planarCoord (1755 / 229 + 200 / 687 * Real.sqrt 3)
        (1598 / 229 + 355 / 687 * Real.sqrt 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def exSt5ComplexVec : ℂ :=
  ((-(1 + Real.sqrt 3) / 2 : ℝ) : ℂ) + Complex.I * (((19 + 9 * Real.sqrt 3) / 2 : ℝ) : ℂ)

private lemma exSt5ComplexVec_norm : ‖exSt5ComplexVec‖ = Real.sqrt (152 + 86 * Real.sqrt 3) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [exSt5ComplexVec, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Complex.sq_norm,
    Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  simp; nlinarith [hs3_sq]

private lemma exSt5ComplexVec_ne_zero : exSt5ComplexVec ≠ 0 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact norm_ne_zero_iff.mp (by rw [exSt5ComplexVec_norm]; positivity)

private noncomputable def exSt5RayLen : Fin 3 → (Fin 5 ⊕ Fin 3) → ℝ
  | 0, Sum.inl 0 => 561 / 458 - 901 / 1374 * Real.sqrt 3
  | 0, Sum.inl 1 => -501 / 1374 + 407 / 1374 * Real.sqrt 3
  | 0, Sum.inr 1 => -597 / 458 + 389 / 458 * Real.sqrt 3
  | 1, Sum.inr 0 => -597 / 458 + 389 / 458 * Real.sqrt 3
  | 1, Sum.inl 2 => 507 / 458 - 731 / 1374 * Real.sqrt 3
  | 1, Sum.inr 2 => -35 / 458 + 65 / 458 * Real.sqrt 3
  | 2, Sum.inr 1 => -35 / 458 + 65 / 458 * Real.sqrt 3
  | 2, Sum.inl 3 => -1095 / 1374 + 725 / 1374 * Real.sqrt 3
  | 2, Sum.inl 4 => 277 / 229 - 431 / 687 * Real.sqrt 3
  | _, _ => 0

private def exSt5RayIdx : Fin 3 → (Fin 5 ⊕ Fin 3) → Fin 6
  | 0, Sum.inl 0 => 0
  | 0, Sum.inl 1 => 2
  | 0, Sum.inr 1 => 4
  | 1, Sum.inr 0 => 1
  | 1, Sum.inl 2 => 3
  | 1, Sum.inr 2 => 5
  | 2, Sum.inr 1 => 2
  | 2, Sum.inl 3 => 4
  | 2, Sum.inl 4 => 0
  | _, _ => 0

private lemma exSt5RayLen_pos :
    0 < exSt5RayLen 0 (Sum.inl 0) ∧ 0 < exSt5RayLen 0 (Sum.inl 1) ∧
      0 < exSt5RayLen 0 (Sum.inr 1) ∧ 0 < exSt5RayLen 1 (Sum.inr 0) ∧
      0 < exSt5RayLen 1 (Sum.inl 2) ∧ 0 < exSt5RayLen 1 (Sum.inr 2) ∧
      0 < exSt5RayLen 2 (Sum.inr 1) ∧ 0 < exSt5RayLen 2 (Sum.inl 3) ∧
      0 < exSt5RayLen 2 (Sum.inl 4) := by
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  exact ⟨by change (0 : ℝ) < 561 / 458 - 901 / 1374 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -501 / 1374 + 407 / 1374 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -597 / 458 + 389 / 458 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -597 / 458 + 389 / 458 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < 507 / 458 - 731 / 1374 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -35 / 458 + 65 / 458 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -35 / 458 + 65 / 458 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < -1095 / 1374 + 725 / 1374 * Real.sqrt 3; linarith,
    by change (0 : ℝ) < 277 / 229 - 431 / 687 * Real.sqrt 3; linarith⟩

private lemma exSt5_edge_rays :
    planarToComplex (exSt5Pos (Sum.inl 0)) - planarToComplex (exSt5Pos (Sum.inr 0)) =
      (exSt5RayLen 0 (Sum.inl 0) : ℂ) * sixthRoot 0 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inl 1)) - planarToComplex (exSt5Pos (Sum.inr 0)) =
      (exSt5RayLen 0 (Sum.inl 1) : ℂ) * sixthRoot 2 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inr 1)) - planarToComplex (exSt5Pos (Sum.inr 0)) =
      (exSt5RayLen 0 (Sum.inr 1) : ℂ) * sixthRoot 4 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inr 0)) - planarToComplex (exSt5Pos (Sum.inr 1)) =
      (exSt5RayLen 1 (Sum.inr 0) : ℂ) * sixthRoot 1 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inl 2)) - planarToComplex (exSt5Pos (Sum.inr 1)) =
      (exSt5RayLen 1 (Sum.inl 2) : ℂ) * sixthRoot 3 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inr 2)) - planarToComplex (exSt5Pos (Sum.inr 1)) =
      (exSt5RayLen 1 (Sum.inr 2) : ℂ) * sixthRoot 5 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inr 1)) - planarToComplex (exSt5Pos (Sum.inr 2)) =
      (exSt5RayLen 2 (Sum.inr 1) : ℂ) * sixthRoot 2 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inl 3)) - planarToComplex (exSt5Pos (Sum.inr 2)) =
      (exSt5RayLen 2 (Sum.inl 3) : ℂ) * sixthRoot 4 * exSt5ComplexVec ∧
    planarToComplex (exSt5Pos (Sum.inl 4)) - planarToComplex (exSt5Pos (Sum.inr 2)) =
      (exSt5RayLen 2 (Sum.inl 4) : ℂ) * sixthRoot 0 * exSt5ComplexVec := by
  obtain ⟨hs2, hs3, hs4⟩ := sqrt_three_pows
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change planarToComplex (planarCoord 3 9) -
        planarToComplex (planarCoord (602 / 229 + 391 / 1374 * Real.sqrt 3)
          (2847 / 458 + 493 / 687 * Real.sqrt 3)) =
      ((561 / 458 - 901 / 1374 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 0 * exSt5ComplexVec
    rw [sixthRoot_zero, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 1 6) -
        planarToComplex (planarCoord (602 / 229 + 391 / 1374 * Real.sqrt 3)
          (2847 / 458 + 493 / 687 * Real.sqrt 3)) =
      ((-501 / 1374 + 407 / 1374 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 2 * exSt5ComplexVec
    rw [sixthRoot_two, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (1430 / 229 - 395 / 1374 * Real.sqrt 3)
        (2901 / 458 - 50 / 687 * Real.sqrt 3)) -
        planarToComplex (planarCoord (602 / 229 + 391 / 1374 * Real.sqrt 3)
          (2847 / 458 + 493 / 687 * Real.sqrt 3)) =
      ((-597 / 458 + 389 / 458 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 4 * exSt5ComplexVec
    rw [sixthRoot_four, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (602 / 229 + 391 / 1374 * Real.sqrt 3)
        (2847 / 458 + 493 / 687 * Real.sqrt 3)) -
        planarToComplex (planarCoord (1430 / 229 - 395 / 1374 * Real.sqrt 3)
          (2901 / 458 - 50 / 687 * Real.sqrt 3)) =
      ((-597 / 458 + 389 / 458 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 1 * exSt5ComplexVec
    rw [sixthRoot_one, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 6 3) -
        planarToComplex (planarCoord (1430 / 229 - 395 / 1374 * Real.sqrt 3)
          (2901 / 458 - 50 / 687 * Real.sqrt 3)) =
      ((507 / 458 - 731 / 1374 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 3 * exSt5ComplexVec
    rw [sixthRoot_three, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (1755 / 229 + 200 / 687 * Real.sqrt 3)
        (1598 / 229 + 355 / 687 * Real.sqrt 3)) -
        planarToComplex (planarCoord (1430 / 229 - 395 / 1374 * Real.sqrt 3)
          (2901 / 458 - 50 / 687 * Real.sqrt 3)) =
      ((-35 / 458 + 65 / 458 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 5 * exSt5ComplexVec
    rw [sixthRoot_five, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (1430 / 229 - 395 / 1374 * Real.sqrt 3)
        (2901 / 458 - 50 / 687 * Real.sqrt 3)) -
        planarToComplex (planarCoord (1755 / 229 + 200 / 687 * Real.sqrt 3)
          (1598 / 229 + 355 / 687 * Real.sqrt 3)) =
      ((-35 / 458 + 65 / 458 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 2 * exSt5ComplexVec
    rw [sixthRoot_two, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 10 7) -
        planarToComplex (planarCoord (1755 / 229 + 200 / 687 * Real.sqrt 3)
          (1598 / 229 + 355 / 687 * Real.sqrt 3)) =
      ((-1095 / 1374 + 725 / 1374 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 4 * exSt5ComplexVec
    rw [sixthRoot_four, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 8 10) -
        planarToComplex (planarCoord (1755 / 229 + 200 / 687 * Real.sqrt 3)
          (1598 / 229 + 355 / 687 * Real.sqrt 3)) =
      ((277 / 229 - 431 / 687 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 0 * exSt5ComplexVec
    rw [sixthRoot_zero, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring_nf <;> linarith [hs2, hs3, hs4]

/-- Example `ExSt5` (`exSt5Graph`, `exSt5Pos`) is a genuine `5`-terminal planar full Steiner tree
with exact `2π / 3` angles at all three Steiner vertices `S₁, S₂, S₃`. -/
theorem isFullSteinerTree_exSt5 : IsFullSteinerTree exSt5Graph exSt5Pos := by
  let _ : DecidableRel exSt5Graph.Adj := instDecidableExSt5Adj
  obtain ⟨hp0, hp1, hp01, hp10, hp2, hp12, hp21, hp3, hp4⟩ := exSt5RayLen_pos
  obtain ⟨hr0, hr1, hr01, hr10, hr2, hr12, hr21, hr3, hr4⟩ := exSt5_edge_rays
  have h01 : exSt5Graph.Adj (Sum.inr 0) (Sum.inr 1) := by decide
  have h12 : exSt5Graph.Adj (Sum.inr 1) (Sum.inr 2) := by decide
  have hconn : exSt5Graph.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inr 0, fun v ↦ ?_⟩
    rcases v with j | s
    · fin_cases j
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact h01.reachable.trans (Adj.reachable (by decide))
      · exact (h01.reachable.trans h12.reachable).trans (Adj.reachable (by decide))
      · exact (h01.reachable.trans h12.reachable).trans (Adj.reachable (by decide))
    · fin_cases s
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
  have hcard : Nat.card exSt5Graph.edgeSet + 1 = Nat.card (Fin 5 ⊕ Fin 3) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  have hterm : ∀ j : Fin 5, (exSt5Graph.neighborSet (Sum.inl j)).ncard = 1 := fun j ↦ by
    rw [exSt5Graph.ncard_neighborSet, ← exSt5Graph.card_neighborFinset_eq_degree]
    fin_cases j <;> decide
  have hstein : ∀ s : Fin 3, (exSt5Graph.neighborSet (Sum.inr s)).ncard = 3 := fun s ↦ by
    rw [exSt5Graph.ncard_neighborSet, ← exSt5Graph.card_neighborFinset_eq_degree]
    fin_cases s <;> decide
  refine isFullSteinerTree_of_vertex_rays (isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩)
    hterm hstein exSt5ComplexVec_ne_zero exSt5RayLen exSt5RayIdx ?_ ?_ ?_
  · intro s v hadj
    fin_cases s <;> fin_cases v <;> try (exfalso; revert hadj; decide)
    · exact ⟨hp0, hr0⟩
    · exact ⟨hp1, hr1⟩
    · exact ⟨hp01, hr01⟩
    · exact ⟨hp2, hr2⟩
    · exact ⟨hp10, hr10⟩
    · exact ⟨hp12, hr12⟩
    · exact ⟨hp3, hr3⟩
    · exact ⟨hp4, hr4⟩
    · exact ⟨hp21, hr21⟩
  · intro s u v hu hv huv
    fin_cases s <;> fin_cases u <;> fin_cases v <;> revert hu hv huv <;> decide
  · intro i j hadj; exact hadj

/-- Relative $6$th-root assignment `(1, υ₄, υ₃, υ₂, 1)` and total Euclidean tree length
`√(152 + 86√3) ∈ (17.348093, 17.348095)` of Example `ExSt5` (`\label{ExSt5}`, lines 355–358). -/
theorem exSt5_terminalRoots_and_length :
    terminalRoot exSt5Graph exSt5Pos 0 0 = sixthRoot 0 ∧
      terminalRoot exSt5Graph exSt5Pos 0 1 = sixthRoot 4 ∧
      terminalRoot exSt5Graph exSt5Pos 0 2 = sixthRoot 3 ∧
      terminalRoot exSt5Graph exSt5Pos 0 3 = sixthRoot 2 ∧
      terminalRoot exSt5Graph exSt5Pos 0 4 = sixthRoot 0 ∧
      steinerTreeLength exSt5Graph exSt5Pos = Real.sqrt (152 + 86 * Real.sqrt 3) ∧
      (17.348093 : ℝ) < steinerTreeLength exSt5Graph exSt5Pos ∧
      steinerTreeLength exSt5Graph exSt5Pos < (17.348095 : ℝ) := by
  let _ : DecidableRel exSt5Graph.Adj := instDecidableExSt5Adj
  have hT := isFullSteinerTree_exSt5
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  obtain ⟨hp0, hp1, _, _, hp2, _, _, hp3, hp4⟩ := exSt5RayLen_pos
  obtain ⟨hr0, hr1, _, _, hr2, _, _, hr3, hr4⟩ := exSt5_edge_rays
  have hL := exSt5ComplexVec_ne_zero
  have ht0 : terminalRoot exSt5Graph exSt5Pos 0 0 = sixthRoot 0 := by simp
  have ht1 : terminalRoot exSt5Graph exSt5Pos 0 1 = sixthRoot 4 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0 hp1 hL (by decide) hr0 hr1
  have ht2 : terminalRoot exSt5Graph exSt5Pos 0 2 = sixthRoot 3 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0 hp2 hL (by decide) hr0 hr2
  have ht3 : terminalRoot exSt5Graph exSt5Pos 0 3 = sixthRoot 2 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0 hp3 hL (by decide) hr0 hr3
  have ht4 : terminalRoot exSt5Graph exSt5Pos 0 4 = sixthRoot 0 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0 hp4 hL (by decide) hr0 hr4
  have hz0 : exSt5Pos (Sum.inl 0) = planarCoord 3 9 := rfl
  have hz1 : exSt5Pos (Sum.inl 1) = planarCoord 1 6 := rfl
  have hz2 : exSt5Pos (Sum.inl 2) = planarCoord 6 3 := rfl
  have hz3 : exSt5Pos (Sum.inl 3) = planarCoord 10 7 := rfl
  have hz4 : exSt5Pos (Sum.inl 4) = planarCoord 8 10 := rfl
  have hsum : ∑ j : Fin 5,
      planarToComplex (exSt5Pos (Sum.inl j)) * terminalRoot exSt5Graph exSt5Pos 0 j =
        exSt5ComplexVec := by
    let f : Fin 5 → ℂ := fun j ↦
      planarToComplex (exSt5Pos (Sum.inl j)) * terminalRoot exSt5Graph exSt5Pos 0 j
    change ∑ j : Fin 5, f j = exSt5ComplexVec
    rw [Fin.sum_univ_five]
    dsimp [f]
    rw [ht0, ht1, ht2, ht3, ht4, hz0, hz1, hz2, hz3, hz4, sixthRoot_zero, sixthRoot_four,
      sixthRoot_three, sixthRoot_two, exSt5ComplexVec]
    apply Complex.ext <;> simp <;> ring
  have hlen : steinerTreeLength exSt5Graph exSt5Pos = Real.sqrt (152 + 86 * Real.sqrt 3) := by
    rw [steinerTreeLength_eq_norm_sum hT (by decide) 0, hsum, exSt5ComplexVec_norm]
  have hlo : (17.348093 : ℝ) < Real.sqrt (152 + 86 * Real.sqrt 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17.348093)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hhi : Real.sqrt (152 + 86 * Real.sqrt 3) < (17.348095 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17.348095)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact ⟨ht0, ht1, ht2, ht3, ht4, hlen, hlen ▸ hlo, hlen ▸ hhi⟩

/-! ### Section 4: Example `ExSt6` (`n = 6`, lines 390–402) and Source Discrepancies -/

private def exSt6Adj : (Fin 6 ⊕ Fin 4) → (Fin 6 ⊕ Fin 4) → Prop
  | Sum.inl j, Sum.inr s =>
      (j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 0) ∨ (j = 2 ∧ s = 1) ∨
        (j = 3 ∧ s = 2) ∨ (j = 4 ∧ s = 3) ∨ (j = 5 ∧ s = 3)
  | Sum.inr s, Sum.inl j =>
      (j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 0) ∨ (j = 2 ∧ s = 1) ∨
        (j = 3 ∧ s = 2) ∨ (j = 4 ∧ s = 3) ∨ (j = 5 ∧ s = 3)
  | Sum.inr s₁, Sum.inr s₂ =>
      (s₁ = 0 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 0) ∨ (s₁ = 1 ∧ s₂ = 2) ∨
        (s₁ = 2 ∧ s₂ = 1) ∨ (s₁ = 2 ∧ s₂ = 3) ∨ (s₁ = 3 ∧ s₂ = 2)
  | Sum.inl _, Sum.inl _ => False

private instance instDecidableExSt6Adj : DecidableRel exSt6Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [exSt6Adj] <;> infer_instance

/-- Six-terminal Steiner caterpillar topology on `Fin 6 ⊕ Fin 4` for Example `ExSt6`
(`\label{ExSt6}`, Figure 5(a)): `S₁` joins `P₁, P₂, S₂`, `S₂` joins `S₁, P₃, S₃`, `S₃` joins
`S₂, P₄, S₄`, and `S₄` joins `S₃, P₅, P₆`. -/
def exSt6Graph : SimpleGraph (Fin 6 ⊕ Fin 4) where
  Adj := exSt6Adj
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> exact absurd h (by decide)⟩

/-- Terminals `P₁, …, P₆` and true Steiner points `S₁ = (4, 0)`, `S₂ = (2, 2√3)`,
`S₃ = (-2, 2√3)`, `S₄ = (-4, 0)` of Example `ExSt6` (`\label{ExSt6}`, lines 391 and 401). -/
noncomputable def exSt6Pos : (Fin 6 ⊕ Fin 4) → EuclideanSpace ℝ (Fin 2)
  | Sum.inl 0 => planarCoord 2 (-2 * Real.sqrt 3)
  | Sum.inl 1 => planarCoord 8 0
  | Sum.inl 2 => planarCoord 4 (4 * Real.sqrt 3)
  | Sum.inl 3 => planarCoord (-8 / Real.sqrt 3) 8
  | Sum.inl 4 => planarCoord (-10) 0
  | Sum.inl 5 => planarCoord (-2) (-2 * Real.sqrt 3)
  | Sum.inr 0 => planarCoord 4 0
  | Sum.inr 1 => planarCoord 2 (2 * Real.sqrt 3)
  | Sum.inr 2 => planarCoord (-2) (2 * Real.sqrt 3)
  | Sum.inr 3 => planarCoord (-4) 0

/-- Explicit coordinate table for `exSt6Pos`. -/
theorem exSt6Pos_def :
    exSt6Pos (Sum.inl 0) = planarCoord 2 (-2 * Real.sqrt 3) ∧
      exSt6Pos (Sum.inl 1) = planarCoord 8 0 ∧
      exSt6Pos (Sum.inl 2) = planarCoord 4 (4 * Real.sqrt 3) ∧
      exSt6Pos (Sum.inl 3) = planarCoord (-8 / Real.sqrt 3) 8 ∧
      exSt6Pos (Sum.inl 4) = planarCoord (-10) 0 ∧
      exSt6Pos (Sum.inl 5) = planarCoord (-2) (-2 * Real.sqrt 3) ∧
      exSt6Pos (Sum.inr 0) = planarCoord 4 0 ∧
      exSt6Pos (Sum.inr 1) = planarCoord 2 (2 * Real.sqrt 3) ∧
      exSt6Pos (Sum.inr 2) = planarCoord (-2) (2 * Real.sqrt 3) ∧
      exSt6Pos (Sum.inr 3) = planarCoord (-4) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Printed vertex position assignment for Example `ExSt6` (`arXiv:2102.03303v1`, line 401), where
`S₃` is misprinted as `(2, -2√3)` instead of `(-2, 2√3)`. -/
noncomputable def exSt6PrintedPos : (Fin 6 ⊕ Fin 4) → EuclideanSpace ℝ (Fin 2)
  | Sum.inr 2 => planarCoord 2 (-2 * Real.sqrt 3)
  | v => exSt6Pos v

private noncomputable def exSt6ComplexVec : ℂ :=
  ((-15 - 8 / Real.sqrt 3 : ℝ) : ℂ) - Complex.I * ((8 + 15 * Real.sqrt 3 : ℝ) : ℂ)

private lemma exSt6ComplexVec_norm : ‖exSt6ComplexVec‖ = 30 + 16 / Real.sqrt 3 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [exSt6ComplexVec, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm,
    Complex.normSq_apply]
  simp
  field_simp [hs3_pos.ne']
  nlinarith [hs3_sq]

private lemma exSt6ComplexVec_ne_zero : exSt6ComplexVec ≠ 0 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact norm_ne_zero_iff.mp (by rw [exSt6ComplexVec_norm]; positivity)

private noncomputable def exSt6RayLen : Fin 4 → (Fin 6 ⊕ Fin 4) → ℝ
  | 2, Sum.inl 3 => -154 / 611 + 136 / 611 * Real.sqrt 3
  | 3, Sum.inl 4 => 135 / 611 - 24 / 611 * Real.sqrt 3
  | _, _ => 90 / 611 - 16 / 611 * Real.sqrt 3

private def exSt6RayIdx : Fin 4 → (Fin 6 ⊕ Fin 4) → Fin 6
  | 0, Sum.inl 0 => 0
  | 0, Sum.inl 1 => 2
  | 0, Sum.inr 1 => 4
  | 1, Sum.inr 0 => 1
  | 1, Sum.inl 2 => 3
  | 1, Sum.inr 2 => 5
  | 2, Sum.inr 1 => 2
  | 2, Sum.inl 3 => 4
  | 2, Sum.inr 3 => 0
  | 3, Sum.inr 2 => 3
  | 3, Sum.inl 4 => 5
  | 3, Sum.inl 5 => 1
  | _, _ => 0

private lemma exSt6RayLen_pos_all (s : Fin 4) (v : Fin 6 ⊕ Fin 4) : 0 < exSt6RayLen s v := by
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  fin_cases s <;> fin_cases v
  all_goals
    first
    | (change (0 : ℝ) < -154 / 611 + 136 / 611 * Real.sqrt 3; linarith)
    | (change (0 : ℝ) < 135 / 611 - 24 / 611 * Real.sqrt 3; linarith)
    | (change (0 : ℝ) < 90 / 611 - 16 / 611 * Real.sqrt 3; linarith)

private lemma exSt6_edge_rays :
    planarToComplex (exSt6Pos (Sum.inl 0)) - planarToComplex (exSt6Pos (Sum.inr 0)) =
      (exSt6RayLen 0 (Sum.inl 0) : ℂ) * sixthRoot 0 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inl 1)) - planarToComplex (exSt6Pos (Sum.inr 0)) =
      (exSt6RayLen 0 (Sum.inl 1) : ℂ) * sixthRoot 2 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inr 1)) - planarToComplex (exSt6Pos (Sum.inr 0)) =
      (exSt6RayLen 0 (Sum.inr 1) : ℂ) * sixthRoot 4 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inr 0)) - planarToComplex (exSt6Pos (Sum.inr 1)) =
      (exSt6RayLen 1 (Sum.inr 0) : ℂ) * sixthRoot 1 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inl 2)) - planarToComplex (exSt6Pos (Sum.inr 1)) =
      (exSt6RayLen 1 (Sum.inl 2) : ℂ) * sixthRoot 3 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inr 2)) - planarToComplex (exSt6Pos (Sum.inr 1)) =
      (exSt6RayLen 1 (Sum.inr 2) : ℂ) * sixthRoot 5 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inr 1)) - planarToComplex (exSt6Pos (Sum.inr 2)) =
      (exSt6RayLen 2 (Sum.inr 1) : ℂ) * sixthRoot 2 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inl 3)) - planarToComplex (exSt6Pos (Sum.inr 2)) =
      (exSt6RayLen 2 (Sum.inl 3) : ℂ) * sixthRoot 4 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inr 3)) - planarToComplex (exSt6Pos (Sum.inr 2)) =
      (exSt6RayLen 2 (Sum.inr 3) : ℂ) * sixthRoot 0 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inr 2)) - planarToComplex (exSt6Pos (Sum.inr 3)) =
      (exSt6RayLen 3 (Sum.inr 2) : ℂ) * sixthRoot 3 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inl 4)) - planarToComplex (exSt6Pos (Sum.inr 3)) =
      (exSt6RayLen 3 (Sum.inl 4) : ℂ) * sixthRoot 5 * exSt6ComplexVec ∧
    planarToComplex (exSt6Pos (Sum.inl 5)) - planarToComplex (exSt6Pos (Sum.inr 3)) =
      (exSt6RayLen 3 (Sum.inl 5) : ℂ) * sixthRoot 1 * exSt6ComplexVec := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hs2, hs3, hs4⟩ := sqrt_three_pows
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change planarToComplex (planarCoord 2 (-2 * Real.sqrt 3)) - planarToComplex (planarCoord 4 0) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 0 * exSt6ComplexVec
    rw [sixthRoot_zero, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 8 0) - planarToComplex (planarCoord 4 0) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 2 * exSt6ComplexVec
    rw [sixthRoot_two, exSt6ComplexVec]
    apply Complex.ext
    · simp; field_simp [hs3_pos.ne']; ring_nf; linarith [hs2, hs3, hs4]
    · simp; field_simp [hs3_pos.ne']; ring_nf
  · change planarToComplex (planarCoord 2 (2 * Real.sqrt 3)) - planarToComplex (planarCoord 4 0) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 4 * exSt6ComplexVec
    rw [sixthRoot_four, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 4 0) - planarToComplex (planarCoord 2 (2 * Real.sqrt 3)) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 1 * exSt6ComplexVec
    rw [sixthRoot_one, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord 4 (4 * Real.sqrt 3)) -
        planarToComplex (planarCoord 2 (2 * Real.sqrt 3)) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 3 * exSt6ComplexVec
    rw [sixthRoot_three, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (-2) (2 * Real.sqrt 3)) -
        planarToComplex (planarCoord 2 (2 * Real.sqrt 3)) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 5 * exSt6ComplexVec
    rw [sixthRoot_five, exSt6ComplexVec]
    apply Complex.ext
    · simp; field_simp [hs3_pos.ne']; ring_nf; linarith [hs2, hs3, hs4]
    · simp; field_simp [hs3_pos.ne']; ring_nf
  · change planarToComplex (planarCoord 2 (2 * Real.sqrt 3)) -
        planarToComplex (planarCoord (-2) (2 * Real.sqrt 3)) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 2 * exSt6ComplexVec
    rw [sixthRoot_two, exSt6ComplexVec]
    apply Complex.ext
    · simp; field_simp [hs3_pos.ne']; ring_nf; linarith [hs2, hs3, hs4]
    · simp; field_simp [hs3_pos.ne']; ring_nf
  · change planarToComplex (planarCoord (-8 / Real.sqrt 3) 8) -
        planarToComplex (planarCoord (-2) (2 * Real.sqrt 3)) =
      ((-154 / 611 + 136 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 4 * exSt6ComplexVec
    rw [sixthRoot_four, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (-4) 0) -
        planarToComplex (planarCoord (-2) (2 * Real.sqrt 3)) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 0 * exSt6ComplexVec
    rw [sixthRoot_zero, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (-2) (2 * Real.sqrt 3)) -
        planarToComplex (planarCoord (-4) 0) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 3 * exSt6ComplexVec
    rw [sixthRoot_three, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]
  · change planarToComplex (planarCoord (-10) 0) - planarToComplex (planarCoord (-4) 0) =
      ((135 / 611 - 24 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 5 * exSt6ComplexVec
    rw [sixthRoot_five, exSt6ComplexVec]
    apply Complex.ext
    · simp; field_simp [hs3_pos.ne']; ring_nf; linarith [hs2, hs3, hs4]
    · simp; field_simp [hs3_pos.ne']; ring_nf
  · change planarToComplex (planarCoord (-2) (-2 * Real.sqrt 3)) -
        planarToComplex (planarCoord (-4) 0) =
      ((90 / 611 - 16 / 611 * Real.sqrt 3 : ℝ) : ℂ) * sixthRoot 1 * exSt6ComplexVec
    rw [sixthRoot_one, exSt6ComplexVec]
    apply Complex.ext <;> simp <;> field_simp [hs3_pos.ne'] <;> ring_nf <;> linarith [hs2, hs3, hs4]

/-- Example `ExSt6` (`exSt6Graph`, `exSt6Pos`) with `S₃ = (-2, 2√3)` is a genuine `6`-terminal
planar full Steiner tree with exact `2π / 3` angles at all four Steiner vertices `S₁, …, S₄`. -/
theorem isFullSteinerTree_exSt6 : IsFullSteinerTree exSt6Graph exSt6Pos := by
  let _ : DecidableRel exSt6Graph.Adj := instDecidableExSt6Adj
  obtain ⟨hr0, hr1, hr01, hr10, hr2, hr12, hr21, hr3, hr23, hr32, hr4, hr5⟩ := exSt6_edge_rays
  have h01 : exSt6Graph.Adj (Sum.inr 0) (Sum.inr 1) := by decide
  have h12 : exSt6Graph.Adj (Sum.inr 1) (Sum.inr 2) := by decide
  have h23 : exSt6Graph.Adj (Sum.inr 2) (Sum.inr 3) := by decide
  have hconn : exSt6Graph.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inr 0, fun v ↦ ?_⟩
    rcases v with j | s
    · fin_cases j
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact h01.reachable.trans (Adj.reachable (by decide))
      · exact (h01.reachable.trans h12.reachable).trans (Adj.reachable (by decide))
      · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans
          (Adj.reachable (by decide))
      · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans
          (Adj.reachable (by decide))
    · fin_cases s
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  have hcard : Nat.card exSt6Graph.edgeSet + 1 = Nat.card (Fin 6 ⊕ Fin 4) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  have hterm : ∀ j : Fin 6, (exSt6Graph.neighborSet (Sum.inl j)).ncard = 1 := fun j ↦ by
    rw [exSt6Graph.ncard_neighborSet, ← exSt6Graph.card_neighborFinset_eq_degree]
    fin_cases j <;> decide
  have hstein : ∀ s : Fin 4, (exSt6Graph.neighborSet (Sum.inr s)).ncard = 3 := fun s ↦ by
    rw [exSt6Graph.ncard_neighborSet, ← exSt6Graph.card_neighborFinset_eq_degree]
    fin_cases s <;> decide
  refine isFullSteinerTree_of_vertex_rays (isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩)
    hterm hstein exSt6ComplexVec_ne_zero exSt6RayLen exSt6RayIdx ?_ ?_ ?_
  · intro s v hadj
    refine ⟨exSt6RayLen_pos_all s v, ?_⟩
    fin_cases s <;> fin_cases v <;> try (exfalso; revert hadj; decide)
    · exact hr0
    · exact hr1
    · exact hr01
    · exact hr2
    · exact hr10
    · exact hr12
    · exact hr3
    · exact hr21
    · exact hr23
    · exact hr4
    · exact hr5
    · exact hr32
  · intro s u v hu hv huv
    fin_cases s <;> fin_cases u <;> fin_cases v <;> revert hu hv huv <;> decide
  · intro i j hadj; exact hadj

/-- Relative $6$th-root assignment `(1, υ₄, υ₃, υ₂, υ₁, υ₅)` and exact Euclidean tree length
`30 + 16 / √3 ∈ (39.237603, 39.237605)` of Example `ExSt6` (`\label{ExSt6}`, lines 395–398). -/
theorem exSt6_terminalRoots_and_length :
    terminalRoot exSt6Graph exSt6Pos 0 0 = sixthRoot 0 ∧
      terminalRoot exSt6Graph exSt6Pos 0 1 = sixthRoot 4 ∧
      terminalRoot exSt6Graph exSt6Pos 0 2 = sixthRoot 3 ∧
      terminalRoot exSt6Graph exSt6Pos 0 3 = sixthRoot 2 ∧
      terminalRoot exSt6Graph exSt6Pos 0 4 = sixthRoot 1 ∧
      terminalRoot exSt6Graph exSt6Pos 0 5 = sixthRoot 5 ∧
      steinerTreeLength exSt6Graph exSt6Pos = 30 + 16 / Real.sqrt 3 ∧
      (39.237603 : ℝ) < steinerTreeLength exSt6Graph exSt6Pos ∧
      steinerTreeLength exSt6Graph exSt6Pos < (39.237605 : ℝ) := by
  let _ : DecidableRel exSt6Graph.Adj := instDecidableExSt6Adj
  have hT := isFullSteinerTree_exSt6
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hs2, hs3, hs4⟩ := sqrt_three_pows
  obtain ⟨hr0, hr1, _, _, hr2, _, _, hr3, _, _, hr4, hr5⟩ := exSt6_edge_rays
  have hp0 := exSt6RayLen_pos_all 0 (Sum.inl 0)
  have hL := exSt6ComplexVec_ne_zero
  have ht0 : terminalRoot exSt6Graph exSt6Pos 0 0 = sixthRoot 0 := by simp
  have ht1 : terminalRoot exSt6Graph exSt6Pos 0 1 = sixthRoot 4 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0
      (exSt6RayLen_pos_all 0 (Sum.inl 1)) hL (by decide) hr0 hr1
  have ht2 : terminalRoot exSt6Graph exSt6Pos 0 2 = sixthRoot 3 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0
      (exSt6RayLen_pos_all 1 (Sum.inl 2)) hL (by decide) hr0 hr2
  have ht3 : terminalRoot exSt6Graph exSt6Pos 0 3 = sixthRoot 2 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0
      (exSt6RayLen_pos_all 2 (Sum.inl 3)) hL (by decide) hr0 hr3
  have ht4 : terminalRoot exSt6Graph exSt6Pos 0 4 = sixthRoot 1 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0
      (exSt6RayLen_pos_all 3 (Sum.inl 4)) hL (by decide) hr0 hr4
  have ht5 : terminalRoot exSt6Graph exSt6Pos 0 5 = sixthRoot 5 :=
    terminalRoot_of_complex_rays hT (by decide) (by decide) hp0
      (exSt6RayLen_pos_all 3 (Sum.inl 5)) hL (by decide) hr0 hr5
  have hz0 : exSt6Pos (Sum.inl 0) = planarCoord 2 (-2 * Real.sqrt 3) := rfl
  have hz1 : exSt6Pos (Sum.inl 1) = planarCoord 8 0 := rfl
  have hz2 : exSt6Pos (Sum.inl 2) = planarCoord 4 (4 * Real.sqrt 3) := rfl
  have hz3 : exSt6Pos (Sum.inl 3) = planarCoord (-8 / Real.sqrt 3) 8 := rfl
  have hz4 : exSt6Pos (Sum.inl 4) = planarCoord (-10) 0 := rfl
  have hz5 : exSt6Pos (Sum.inl 5) = planarCoord (-2) (-2 * Real.sqrt 3) := rfl
  have hsum : ∑ j : Fin 6,
      planarToComplex (exSt6Pos (Sum.inl j)) * terminalRoot exSt6Graph exSt6Pos 0 j =
        exSt6ComplexVec := by
    let f : Fin 6 → ℂ := fun j ↦
      planarToComplex (exSt6Pos (Sum.inl j)) * terminalRoot exSt6Graph exSt6Pos 0 j
    change ∑ j : Fin 6, f j = exSt6ComplexVec
    rw [Fin.sum_univ_six]
    dsimp [f]
    rw [ht0, ht1, ht2, ht3, ht4, ht5, hz0, hz1, hz2, hz3, hz4, hz5, sixthRoot_zero, sixthRoot_four,
      sixthRoot_three, sixthRoot_two, sixthRoot_one, sixthRoot_five, exSt6ComplexVec]
    apply Complex.ext
    · simp; field_simp [hs3_pos.ne']; ring_nf; linarith [hs2, hs3, hs4]
    · simp; field_simp [hs3_pos.ne']; ring_nf
  have hlen : steinerTreeLength exSt6Graph exSt6Pos = 30 + 16 / Real.sqrt 3 := by
    rw [steinerTreeLength_eq_norm_sum hT (by decide) 0, hsum, exSt6ComplexVec_norm]
  have hlo : (39.237603 : ℝ) < 30 + 16 / Real.sqrt 3 := by
    have hdiv : (9.237603 : ℝ) < 16 / Real.sqrt 3 := by
      rw [lt_div_iff₀ hs3_pos]; linarith
    linarith
  have hhi : 30 + 16 / Real.sqrt 3 < (39.237605 : ℝ) := by
    have hdiv : 16 / Real.sqrt 3 < (9.237605 : ℝ) := by
      rw [div_lt_iff₀ hs3_pos]; linarith
    linarith
  exact ⟨ht0, ht1, ht2, ht3, ht4, ht5, hlen, hlen ▸ hlo, hlen ▸ hhi⟩

/-- **Erratum 1 for Example `ExSt6`** (`arXiv:2102.03303v1`, line 398): the true length
`30 + 16 / √3` (`≈ 39.237604`) differs from the printed radical `30 + 15 / √3`, which is strictly
less than `39`. -/
theorem exSt6_erratum_printed_length :
    steinerTreeLength exSt6Graph exSt6Pos ≠ 30 + 15 / Real.sqrt 3 ∧
      30 + 16 / Real.sqrt 3 ≠ 30 + 15 / Real.sqrt 3 ∧
      30 + 15 / Real.sqrt 3 < 39 := by
  obtain ⟨_, _, _, _, _, _, hlen, hlo, _⟩ := exSt6_terminalRoots_and_length
  obtain ⟨h3_lo, _⟩ := sqrt_three_bounds
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt39 : 30 + 15 / Real.sqrt 3 < 39 := by
    have hdiv : 15 / Real.sqrt 3 < 9 := by rw [div_lt_iff₀ hs3_pos]; linarith
    linarith
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith [hlen], hlt39⟩

/-- **Erratum 2 for Example `ExSt6`** (`arXiv:2102.03303v1`, line 401): replacing `S₃ = (-2, 2√3)`
by the printed `(2, -2√3)` makes `S₃` coincide with terminal `P₁`, violating vertex distinctness
and invalidating the `120°` full Steiner tree property on `exSt6Graph`. -/
theorem exSt6_erratum_printed_S3 :
    exSt6PrintedPos (Sum.inr 2) = exSt6PrintedPos (Sum.inl 0) ∧
      ¬ Function.Injective exSt6PrintedPos ∧
      ¬ IsFullSteinerTree exSt6Graph exSt6PrintedPos := by
  have heq : exSt6PrintedPos (Sum.inr 2) = exSt6PrintedPos (Sum.inl 0) := rfl
  have hnot_inj : ¬ Function.Injective exSt6PrintedPos := fun hinj ↦ by
    cases hinj heq
  refine ⟨heq, hnot_inj, fun hT ↦ ?_⟩
  let _ : DecidableRel exSt6Graph.Adj := instDecidableExSt6Adj
  have hadj21 : exSt6Graph.Adj (Sum.inr 2) (Sum.inr 1) := by decide
  have hadj23 : exSt6Graph.Adj (Sum.inr 2) (Sum.inr 3) := by decide
  have hang := hT.steiner_angle 2 hadj21 hadj23 (by decide)
  have hp1 : exSt6PrintedPos (Sum.inr 1) = planarCoord 2 (2 * Real.sqrt 3) := rfl
  have hp2 : exSt6PrintedPos (Sum.inr 2) = planarCoord 2 (-2 * Real.sqrt 3) := rfl
  have hp3 : exSt6PrintedPos (Sum.inr 3) = planarCoord (-4) 0 := rfl
  have hu_ne : exSt6PrintedPos (Sum.inr 1) - exSt6PrintedPos (Sum.inr 2) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0
    rw [hp1, hp2] at h1; simp at h1
  have hv_ne : exSt6PrintedPos (Sum.inr 3) - exSt6PrintedPos (Sum.inr 2) ≠ 0 := by
    intro h0
    have h0' := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    rw [hp3, hp2] at h0'; simp at h0'; norm_num at h0'
  have hinner_pos : 0 < ⟪exSt6PrintedPos (Sum.inr 1) - exSt6PrintedPos (Sum.inr 2),
      exSt6PrintedPos (Sum.inr 3) - exSt6PrintedPos (Sum.inr 2)⟫ := by
    rw [hp1, hp2, hp3, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hlt := angle_lt_two_pi_div_three_of_inner_pos hu_ne hv_ne hinner_pos
  change ∠ (exSt6PrintedPos (Sum.inr 1)) (exSt6PrintedPos (Sum.inr 2))
    (exSt6PrintedPos (Sum.inr 3)) < 2 * Real.pi / 3 at hlt
  linarith

end Papers.arxiv_2102_03303
