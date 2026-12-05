module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterStructure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Slot Combinatorics and Regular-$m$-gon Trigonometric Frame for Subsection 3.2

Provides the cyclic slot indexing, calibration-edge combinatorics, and regular-$m$-gon
orthonormal-frame trigonometric bounds underlying the Cauchy-Schwarz normal calibration proof of
Theorem 4 (``) in `Papers.arxiv_2101_03061.PerimeterCombinatorics`.

## Main declarations

* `calInvEmb`, `orderEmbOfFin_calInvEmb`, `calInvEmb_orderEmbOfFin`: inverse indexing for
  order embeddings of subsets of `Fin n`.
* `calRegVec`, `calDelta`, `calAngle`, `calEps`, `calDelta_bounds`, `calEps_bounds`,
  `cos_two_mul_le_of_ne_cal`, `cos_add_delta_le_of_ne_cal`: unit-circle frame and explicit
  trigonometric margins for `3 ≤ m`.
* `calSlotSet`, `three_le_card_calSlotSet`, `calSlotIdx`, `calSlotSign`: slot set of cardinality
  `m ≥ 3` and perturbation sign `σ : Fin m → {-1, 0, 1}` for any `s : Fin n → VertexStatus`
  (`5 ≤ n`).
* `calEdgeSet`, `three_le_card_calEdgeSet`, `calEdgeIdx`, `calEdgeSlotOf`, `calEdgeSlot`,
  `calOutEdge`, `calIsLeftU1`, `calIsRightU1`: calibration edges (all sides except `UU` sides),
  bijective outgoing-edge assignment, and cyclic slot transition lemmas.

## Source correspondence

* `arxiv_re_revised.tex`, Subsection 3.2
  (``, lines 349–387): combinatorial slot decomposition and geometric
  frame supporting Theorem 4 (``).

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Cyclic Rotation and Order-Embedding Helpers -/

section CyclicOrder

/-- Value of `finRotate n x` modulo `n`. -/
theorem finRotate_val_eq_cal {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last k from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

/-- Value of `(finRotate n).symm x`. -/
theorem finRotate_symm_val_eq_cal {n : ℕ} [NeZero n] (x : Fin n) :
    ((finRotate n).symm x).val = if x.val = 0 then n - 1 else x.val - 1 := by
  have h := congrArg Fin.val ((finRotate n).apply_symm_apply x)
  rw [finRotate_val_eq_cal] at h
  have hlt := ((finRotate n).symm x).isLt
  split_ifs with hx0
  · rw [hx0] at h
    by_cases h1 : ((finRotate n).symm x).val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · omega
  · by_cases h1 : ((finRotate n).symm x).val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · rw [show ((finRotate n).symm x).val + 1 = n by omega, Nat.mod_self] at h; omega

/-- Value of `(finRotate n)^[t] i` modulo `n`. -/
theorem val_iterate_finRotate_cal {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRotate_val_eq_cal, ih, Nat.mod_add_mod, add_assoc]

/-- Left inverse to `A.orderEmbOfFin hcard` on `x ∈ A`. -/
noncomputable def calInvEmb {n m : ℕ} (hm : 0 < m) (A : Finset (Fin n)) (hcard : A.card = m)
    (x : Fin n) : Fin m := by
  classical
  exact if hx : x ∈ A then
    ((Finset.range_orderEmbOfFin A hcard ▸ (Finset.mem_coe.mpr hx)) :
      x ∈ Set.range (A.orderEmbOfFin hcard)).choose
  else ⟨0, hm⟩

/-- Definitional unfolding of `calInvEmb`. -/
theorem calInvEmb_def {n m : ℕ} (hm : 0 < m) (A : Finset (Fin n)) (hcard : A.card = m)
    (x : Fin n) :
    calInvEmb hm A hcard x = by
      classical
      exact if hx : x ∈ A then
        ((Finset.range_orderEmbOfFin A hcard ▸ (Finset.mem_coe.mpr hx)) :
          x ∈ Set.range (A.orderEmbOfFin hcard)).choose
      else ⟨0, hm⟩ := by
  rfl

/-- Right-inverse property of `calInvEmb` on `x ∈ A`. -/
theorem orderEmbOfFin_calInvEmb {n m : ℕ} (hm : 0 < m) (A : Finset (Fin n)) (hcard : A.card = m)
    {x : Fin n} (hx : x ∈ A) : A.orderEmbOfFin hcard (calInvEmb hm A hcard x) = x := by
  classical
  simp only [calInvEmb_def, hx, ↓reduceDIte]
  exact ((Finset.range_orderEmbOfFin A hcard ▸ (Finset.mem_coe.mpr hx)) :
    x ∈ Set.range (A.orderEmbOfFin hcard)).choose_spec

/-- Left-inverse property of `calInvEmb` on `Fin m`. -/
theorem calInvEmb_orderEmbOfFin {n m : ℕ} (hm : 0 < m) (A : Finset (Fin n)) (hcard : A.card = m)
    (r : Fin m) : calInvEmb hm A hcard (A.orderEmbOfFin hcard r) = r :=
  (A.orderEmbOfFin hcard).injective
    (orderEmbOfFin_calInvEmb hm A hcard (Finset.orderEmbOfFin_mem A hcard r))

private lemma orderEmb_finRotate_of_mem {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (A : Finset (Fin n))
    (hcard : A.card = m) (r : Fin m)
    (hmem : finRotate n (A.orderEmbOfFin hcard r) ∈ A) :
    A.orderEmbOfFin hcard (finRotate m r) = finRotate n (A.orderEmbOfFin hcard r) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  set e := A.orderEmbOfFin hcard
  set r' := calInvEmb (by omega) A hcard (finRotate n (e r))
  have hr' : e r' = finRotate n (e r) := orderEmbOfFin_calInvEmb (by omega) A hcard hmem
  rw [← hr']; congr 1
  by_cases hlt : (e r).val + 1 < n
  · have hstep : (e r').val = (e r).val + 1 := by
      rw [hr', finRotate_val_eq_cal, Nat.mod_eq_of_lt hlt]
    have hlt_r : r < r' := e.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
    have hno : ∀ k : Fin m, ¬(r < k ∧ k < r') := fun k ⟨hk1, hk2⟩ ↦ by
      have h1 := Fin.lt_def.mp (e.strictMono hk1)
      have h2 := Fin.lt_def.mp (e.strictMono hk2); omega
    have hval : r'.val = r.val + 1 := by
      by_contra hne
      have h1 := Fin.lt_def.mp hlt_r
      have hk : r.val + 1 < m := by have := r'.isLt; omega
      exact hno ⟨r.val + 1, hk⟩ ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    exact Fin.ext (by rw [finRotate_val_eq_cal, ← hval, Nat.mod_eq_of_lt r'.isLt])
  · have hlast : (e r).val = n - 1 := by have := (e r).isLt; omega
    have hzero : (e r').val = 0 := by
      rw [hr', finRotate_val_eq_cal, show (e r).val + 1 = n by omega, Nat.mod_self]
    have hr_last : r.val = m - 1 := by
      by_contra hne
      have hlt' : r < ⟨m - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; have := r.isLt; omega)
      have h1 := Fin.lt_def.mp (e.strictMono hlt'); have := (e ⟨m - 1, by omega⟩).isLt; omega
    have hr'_zero : r'.val = 0 := by
      by_contra hne
      have hlt' : (⟨0, by omega⟩ : Fin m) < r' := Fin.lt_def.mpr (by dsimp; omega)
      have h1 := Fin.lt_def.mp (e.strictMono hlt'); omega
    exact Fin.ext (by rw [finRotate_val_eq_cal, hr_last, Nat.sub_add_cancel (by omega),
      Nat.mod_self, hr'_zero])

private lemma orderEmb_finRotate_of_notMem_mem {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (A : Finset (Fin n)) (hcard : A.card = m) (r : Fin m)
    (hnot : finRotate n (A.orderEmbOfFin hcard r) ∉ A)
    (hmem : finRotate n (finRotate n (A.orderEmbOfFin hcard r)) ∈ A) :
    A.orderEmbOfFin hcard (finRotate m r) =
      finRotate n (finRotate n (A.orderEmbOfFin hcard r)) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  set e := A.orderEmbOfFin hcard
  set r' := calInvEmb (by omega) A hcard (finRotate n (finRotate n (e r)))
  have hr' : e r' = finRotate n (finRotate n (e r)) :=
    orderEmbOfFin_calInvEmb (by omega) A hcard hmem
  rw [← hr']; congr 1
  have hmem_e : ∀ k : Fin m, e k ∈ A := fun k ↦ Finset.orderEmbOfFin_mem A hcard k
  by_cases hlt : (e r).val + 2 < n
  · have h1lt : (e r).val + 1 < n := by omega
    have hstep : (e r').val = (e r).val + 2 := by
      rw [hr', finRotate_val_eq_cal, finRotate_val_eq_cal,
        Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt]
    have hlt_r : r < r' := e.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
    have hno : ∀ k : Fin m, ¬(r < k ∧ k < r') := fun k ⟨hk1, hk2⟩ ↦ by
      have h1 := Fin.lt_def.mp (e.strictMono hk1)
      have h2 := Fin.lt_def.mp (e.strictMono hk2)
      have heq : e k = finRotate n (e r) := Fin.ext (by
        rw [finRotate_val_eq_cal, Nat.mod_eq_of_lt h1lt]; omega)
      exact hnot (heq ▸ hmem_e k)
    have hval : r'.val = r.val + 1 := by
      by_contra hne
      have h1 := Fin.lt_def.mp hlt_r
      have hk : r.val + 1 < m := by have := r'.isLt; omega
      exact hno ⟨r.val + 1, hk⟩ ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    exact Fin.ext (by rw [finRotate_val_eq_cal, ← hval, Nat.mod_eq_of_lt r'.isLt])
  · have hrlast : r.val = m - 1 := by
      by_contra hne
      have hlt' : r < ⟨m - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; have := r.isLt; omega)
      have h1 := Fin.lt_def.mp (e.strictMono hlt')
      have h2 := (e ⟨m - 1, by omega⟩).isLt
      have h1lt : (e r).val + 1 < n := by omega
      have hne1 : e ⟨m - 1, by omega⟩ = finRotate n (e r) := Fin.ext (by
        rw [finRotate_val_eq_cal, Nat.mod_eq_of_lt h1lt]; omega)
      exact hnot (hne1 ▸ hmem_e ⟨m - 1, by omega⟩)
    have hr'_zero : r'.val = 0 := by
      by_contra hne
      have hlt' : (⟨0, by omega⟩ : Fin m) < r' := Fin.lt_def.mpr (by dsimp; omega)
      have h1 := Fin.lt_def.mp (e.strictMono hlt')
      by_cases hlast : (e r).val + 1 = n
      · have hval' : (e r').val = 1 := by
          rw [hr', finRotate_val_eq_cal, finRotate_val_eq_cal, hlast, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega)]
        have h0eq : e ⟨0, by omega⟩ = finRotate n (e r) := Fin.ext (by
          rw [finRotate_val_eq_cal, hlast, Nat.mod_self]; omega)
        exact hnot (h0eq ▸ hmem_e ⟨0, by omega⟩)
      · have h1lt : (e r).val + 1 < n := by have := (e r).isLt; omega
        have hval' : (e r').val = 0 := by
          rw [hr', finRotate_val_eq_cal, finRotate_val_eq_cal,
            Nat.mod_eq_of_lt h1lt, show (e r).val + 1 + 1 = n by omega, Nat.mod_self]
        omega
    exact Fin.ext (by rw [finRotate_val_eq_cal, hrlast, Nat.sub_add_cancel (by omega),
      Nat.mod_self, hr'_zero])

end CyclicOrder

/-! ### Section 2: Unit-Circle Frame and Regular-$m$-gon Trigonometric Margins -/

section TrigFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit vector at angle `θ` in the orthonormal frame `(b 0, b 1)`. -/
noncomputable def calRegVec (b : OrthonormalBasis (Fin 2) ℝ E) (θ : ℝ) : E :=
  Real.cos θ • b 0 + Real.sin θ • b 1

/-- Definitional unfolding of `calRegVec`. -/
theorem calRegVec_def (b : OrthonormalBasis (Fin 2) ℝ E) (θ : ℝ) :
    calRegVec b θ = Real.cos θ • b 0 + Real.sin θ • b 1 := by rfl

/-- Half central angle `π / m` of a regular `m`-gon. -/
noncomputable def calDelta (m : ℕ) : ℝ := Real.pi / m

/-- Definitional unfolding of `calDelta`. -/
theorem calDelta_def (m : ℕ) : calDelta m = Real.pi / m := by rfl

/-- Central angle `2π r / m` of vertex `r` of a regular `m`-gon. -/
noncomputable def calAngle (m : ℕ) (r : Fin m) : ℝ := 2 * Real.pi * (r.val : ℝ) / m

/-- Definitional unfolding of `calAngle`. -/
theorem calAngle_def (m : ℕ) (r : Fin m) : calAngle m r = 2 * Real.pi * (r.val : ℝ) / m := by rfl

/-- Explicit perturbation parameter `sin²(π/m) sin(2π/m) / 16` for the calibration polygon. -/
noncomputable def calEps (m : ℕ) : ℝ := Real.sin (calDelta m) ^ 2 * Real.sin (2 * calDelta m) / 16

/-- Definitional unfolding of `calEps`. -/
theorem calEps_def (m : ℕ) :
    calEps m = Real.sin (calDelta m) ^ 2 * Real.sin (2 * calDelta m) / 16 := by rfl

/-- Inner product of two unit vectors `calRegVec b α` and `calRegVec b β`. -/
theorem inner_calRegVec (b : OrthonormalBasis (Fin 2) ℝ E) (α β : ℝ) :
    ⟪calRegVec b α, calRegVec b β⟫ = Real.cos (β - α) := by
  rw [calRegVec_def, calRegVec_def]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1,
    b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
    b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
  rw [Real.cos_sub]; ring

/-- Every `calRegVec b θ` has unit norm. -/
theorem norm_calRegVec (b : OrthonormalBasis (Fin 2) ℝ E) (θ : ℝ) : ‖calRegVec b θ‖ = 1 := by
  have hsq : ‖calRegVec b θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_calRegVec, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (calRegVec b θ)]

private lemma calRegVec_add_int_two_pi (b : OrthonormalBasis (Fin 2) ℝ E) (θ : ℝ) (z : ℤ) :
    calRegVec b (θ + z * (2 * Real.pi)) = calRegVec b θ := by
  simp only [calRegVec_def, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Half-turn negation for `calRegVec`. -/
theorem calRegVec_add_pi (b : OrthonormalBasis (Fin 2) ℝ E) (θ : ℝ) :
    calRegVec b (θ + Real.pi) = -calRegVec b θ := by
  simp only [calRegVec_def, Real.cos_add_pi, Real.sin_add_pi, neg_smul]; abel

/-- Angle-addition formula for `calRegVec`. -/
theorem calRegVec_add (b : OrthonormalBasis (Fin 2) ℝ E) (α β : ℝ) :
    calRegVec b (α + β) =
      Real.cos β • calRegVec b α + Real.sin β • calRegVec b (α + Real.pi / 2) := by
  rw [calRegVec_def, calRegVec_def, calRegVec_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_add, Real.sin_add]; module

/-- Angle-subtraction formula for `calRegVec`. -/
theorem calRegVec_sub (b : OrthonormalBasis (Fin 2) ℝ E) (α β : ℝ) :
    calRegVec b (α - β) =
      Real.cos β • calRegVec b α - Real.sin β • calRegVec b (α + Real.pi / 2) := by
  rw [sub_eq_add_neg, calRegVec_add, Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg]

/-- Sum-to-product identity for `calRegVec`. -/
theorem calRegVec_add_add_sub (b : OrthonormalBasis (Fin 2) ℝ E) (α β : ℝ) :
    calRegVec b (α + β) + calRegVec b (α - β) = (2 * Real.cos β) • calRegVec b α := by
  rw [calRegVec_add, calRegVec_sub]; module

/-- Difference-to-product identity for `calRegVec`. -/
theorem calRegVec_add_sub_sub (b : OrthonormalBasis (Fin 2) ℝ E) (α β : ℝ) :
    calRegVec b (α + β) - calRegVec b (α - β) =
      (2 * Real.sin β) • calRegVec b (α + Real.pi / 2) := by
  rw [calRegVec_add, calRegVec_sub]; module

/-- Orthonormal frame decomposition of `x : E` along `(calRegVec b θ, calRegVec b (θ + π/2))`. -/
theorem calRegVec_decomp (b : OrthonormalBasis (Fin 2) ℝ E) (θ : ℝ) (x : E) :
    x = ⟪x, calRegVec b θ⟫ • calRegVec b θ +
      ⟪x, calRegVec b (θ + Real.pi / 2)⟫ • calRegVec b (θ + Real.pi / 2) := by
  have hx : x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 := by
    simpa [Fin.sum_univ_two] using (b.sum_repr' x).symm
  have h0 : ⟪x, calRegVec b θ⟫ = Real.cos θ * ⟪b 0, x⟫ + Real.sin θ * ⟪b 1, x⟫ := by
    conv_lhs => rw [hx]
    rw [calRegVec_def]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1,
      b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
      b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]; ring
  have h1 : ⟪x, calRegVec b (θ + Real.pi / 2)⟫ =
      -Real.sin θ * ⟪b 0, x⟫ + Real.cos θ * ⟪b 1, x⟫ := by
    conv_lhs => rw [hx]
    rw [calRegVec_def]
    simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1,
      b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
      b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]; ring
  rw [h0, h1, calRegVec_def, calRegVec_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hc : (Real.cos θ * ⟪b 0, x⟫ + Real.sin θ * ⟪b 1, x⟫) * Real.cos θ +
      (-Real.sin θ * ⟪b 0, x⟫ + Real.cos θ * ⟪b 1, x⟫) * (-Real.sin θ) = ⟪b 0, x⟫ := by
    calc _ = ⟪b 0, x⟫ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = ⟪b 0, x⟫ := by rw [Real.cos_sq_add_sin_sq]; ring
  have hs : (Real.cos θ * ⟪b 0, x⟫ + Real.sin θ * ⟪b 1, x⟫) * Real.sin θ +
      (-Real.sin θ * ⟪b 0, x⟫ + Real.cos θ * ⟪b 1, x⟫) * Real.cos θ = ⟪b 1, x⟫ := by
    calc _ = ⟪b 1, x⟫ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = ⟪b 1, x⟫ := by rw [Real.cos_sq_add_sin_sq]; ring
  calc x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 := hx
    _ = ((Real.cos θ * ⟪b 0, x⟫ + Real.sin θ * ⟪b 1, x⟫) * Real.cos θ +
          (-Real.sin θ * ⟪b 0, x⟫ + Real.cos θ * ⟪b 1, x⟫) * (-Real.sin θ)) • b 0 +
        ((Real.cos θ * ⟪b 0, x⟫ + Real.sin θ * ⟪b 1, x⟫) * Real.sin θ +
          (-Real.sin θ * ⟪b 0, x⟫ + Real.cos θ * ⟪b 1, x⟫) * Real.cos θ) • b 1 := by rw [hc, hs]
    _ = _ := by module

private lemma areaForm_basis_zero_one [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {b : OrthonormalBasis (Fin 2) ℝ E} (hb : b.toBasis.orientation = o) :
    o.areaForm (b 0) (b 1) = 1 := by
  rw [o.areaForm_to_volumeForm, o.volumeForm_robust b hb,
    show (![b 0, b 1] : Fin 2 → E) = b.toBasis from by ext i; fin_cases i <;> simp,
    b.toBasis.det_self]

/-- Oriented area form against `calRegVec b θ` equals inner product with `calRegVec b (θ + π/2)`. -/
theorem areaForm_calRegVec_right [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {b : OrthonormalBasis (Fin 2) ℝ E} (hb : b.toBasis.orientation = o) (θ : ℝ) (x : E) :
    o.areaForm (calRegVec b θ) x = ⟪calRegVec b (θ + Real.pi / 2), x⟫ := by
  have hx : x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 := by
    simpa [Fin.sum_univ_two] using (b.sum_repr' x).symm
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [calRegVec_def, calRegVec_def]
  simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    o.areaForm_apply_self, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1,
    b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
    b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
  rw [o.areaForm_swap (b 1) (b 0), areaForm_basis_zero_one hb]; ring

/-- Oriented area form against `calRegVec b (θ + π/2)` equals `-⟪calRegVec b θ, x⟫`. -/
theorem areaForm_calRegVec_perp_right [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)}
    {b : OrthonormalBasis (Fin 2) ℝ E} (hb : b.toBasis.orientation = o) (θ : ℝ) (x : E) :
    o.areaForm (calRegVec b (θ + Real.pi / 2)) x = -⟪calRegVec b θ, x⟫ := by
  rw [areaForm_calRegVec_right hb, add_assoc, add_halves, calRegVec_add_pi, inner_neg_left]

private lemma calAngle_finRotate {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    ∃ z : ℤ, calAngle m (finRotate m r) = calAngle m r + 2 * calDelta m + z * (2 * Real.pi) := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [calAngle_def, calDelta_def]
  by_cases hlt : r.val + 1 < m
  · refine ⟨0, ?_⟩
    rw [finRotate_val_eq_cal, Nat.mod_eq_of_lt hlt]; push_cast; field_simp [hm0]; ring
  · refine ⟨-1, ?_⟩
    have hrm : r.val + 1 = m := by have := r.isLt; omega
    have hrm' : (r.val : ℝ) + 1 = m := by exact_mod_cast hrm
    rw [finRotate_val_eq_cal, hrm, Nat.mod_self]; push_cast
    field_simp [hm0]; linarith [Real.pi_pos]

/-- Shifting `calRegVec` by one forward step on `Fin m` adds `2 * calDelta m`. -/
theorem calRegVec_next (b : OrthonormalBasis (Fin 2) ℝ E) {m : ℕ} (hm : 3 ≤ m)
    (r : Fin m) (φ : ℝ) :
    calRegVec b (calAngle m (finRotate m r) + φ) =
      calRegVec b (calAngle m r + 2 * calDelta m + φ) := by
  obtain ⟨z, hz⟩ := calAngle_finRotate hm r
  rw [hz, show calAngle m r + 2 * calDelta m + z * (2 * Real.pi) + φ =
    (calAngle m r + 2 * calDelta m + φ) + z * (2 * Real.pi) by ring, calRegVec_add_int_two_pi]

/-- Shifting `calRegVec` by one backward step on `Fin m` subtracts `2 * calDelta m`. -/
theorem calRegVec_prev (b : OrthonormalBasis (Fin 2) ℝ E) {m : ℕ} (hm : 3 ≤ m)
    (r : Fin m) (φ : ℝ) :
    calRegVec b (calAngle m ((finRotate m).symm r) + φ) =
      calRegVec b (calAngle m r - 2 * calDelta m + φ) := by
  obtain ⟨z, hz⟩ := calAngle_finRotate hm ((finRotate m).symm r)
  rw [(finRotate m).apply_symm_apply] at hz
  have h1 : calAngle m ((finRotate m).symm r) + φ =
      (calAngle m r - 2 * calDelta m + φ) + ((-z : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linarith
  rw [h1, calRegVec_add_int_two_pi]

/-- Basic trigonometric bounds for `calDelta m = π / m` when `3 ≤ m`. -/
theorem calDelta_bounds {m : ℕ} (hm : 3 ≤ m) :
    0 < calDelta m ∧ calDelta m ≤ Real.pi / 3 ∧
    0 < Real.sin (calDelta m) ∧ Real.sin (calDelta m) < 1 ∧
    (1 / 2 : ℝ) ≤ Real.cos (calDelta m) ∧ Real.cos (calDelta m) < 1 ∧
    0 < Real.sin (2 * calDelta m) ∧ Real.sin (2 * calDelta m) ≤ 2 * Real.sin (calDelta m) ∧
    Real.sin (calDelta m) ≤ Real.tan (calDelta m) ∧
    Real.sin (calDelta m) ^ 2 / 2 ≤ 1 - Real.cos (calDelta m) := by
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hpi := Real.pi_pos
  have hδ0 : 0 < calDelta m := div_pos hpi hm_pos
  have hδ3 : calDelta m ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) hm_real
  have hsin_pos : 0 < Real.sin (calDelta m) := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (calDelta m) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, by linarith⟩ ⟨by linarith, by linarith⟩ hδ3
  have hcos_lt : Real.cos (calDelta m) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨hδ0.le, by linarith⟩ hδ0
  have hsin_lt : Real.sin (calDelta m) < 1 := by
    have hsq := Real.sin_sq_add_cos_sq (calDelta m)
    nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < Real.cos (calDelta m))]
  have hsin2 := Real.sin_two_mul (calDelta m)
  have hsin2_pos : 0 < Real.sin (2 * calDelta m) := by rw [hsin2]; positivity
  have hsin2_le : Real.sin (2 * calDelta m) ≤ 2 * Real.sin (calDelta m) := by rw [hsin2]; nlinarith
  have htan_ge : Real.sin (calDelta m) ≤ Real.tan (calDelta m) := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (by linarith : 0 < Real.cos (calDelta m))]; nlinarith
  have h1mcos : Real.sin (calDelta m) ^ 2 / 2 ≤ 1 - Real.cos (calDelta m) := by
    have hsq := Real.sin_sq_add_cos_sq (calDelta m); nlinarith
  exact ⟨hδ0, hδ3, hsin_pos, hsin_lt, hcos_ge, hcos_lt, hsin2_pos, hsin2_le, htan_ge, h1mcos⟩

/-- Bounds on the perturbation scale `calEps m` for `3 ≤ m`. -/
theorem calEps_bounds {m : ℕ} (hm : 3 ≤ m) :
    0 < calEps m ∧
    2 * calEps m / Real.sin (2 * calDelta m) = Real.sin (calDelta m) ^ 2 / 8 ∧
    calEps m ≤ Real.sin (calDelta m) ^ 3 / 8 := by
  obtain ⟨_, _, hsin0, _, _, _, hsin20, hsin2_le, _, _⟩ := calDelta_bounds hm
  refine ⟨by rw [calEps_def]; positivity, ?_, ?_⟩
  · rw [calEps_def]; field_simp [hsin20.ne']; ring
  · rw [calEps_def]
    have h1 : Real.sin (calDelta m) ^ 2 * Real.sin (2 * calDelta m) ≤
        Real.sin (calDelta m) ^ 2 * (2 * Real.sin (calDelta m)) :=
      mul_le_mul_of_nonneg_left hsin2_le (sq_nonneg _)
    linarith

private lemma cos_nat_mul_calDelta_le {m k c : ℕ} (hm : 3 ≤ m) (hc : c ≤ m)
    (hk1 : c ≤ k) (hk2 : k + c ≤ 2 * m) :
    Real.cos ((k : ℝ) * calDelta m) ≤ Real.cos ((c : ℝ) * calDelta m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hδ0 : 0 < calDelta m := (calDelta_bounds hm).1
  have hc_le_pi : (c : ℝ) * calDelta m ≤ Real.pi := by
    rw [calDelta_def, show (c : ℝ) * (Real.pi / m) = (c : ℝ) / m * Real.pi by ring]
    have : (c : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hc)
    nlinarith [Real.pi_pos]
  by_cases hle : k ≤ m
  · have hk_le_pi : (k : ℝ) * calDelta m ≤ Real.pi := by
      rw [calDelta_def, show (k : ℝ) * (Real.pi / m) = (k : ℝ) / m * Real.pi by ring]
      have : (k : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hle)
      nlinarith [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hc_le_pi⟩ ⟨by positivity, hk_le_pi⟩
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) hδ0.le)
  · have heq : Real.cos ((k : ℝ) * calDelta m) = Real.cos (((2 * m - k : ℕ) : ℝ) * calDelta m) := by
      rw [show ((2 * m - k : ℕ) : ℝ) * calDelta m = 2 * Real.pi - (k : ℝ) * calDelta m by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, calDelta_def]; push_cast
            field_simp [hm0], Real.cos_two_pi_sub]
    rw [heq]
    have h2 : 2 * m - k ≤ m := by omega
    have h1 : c ≤ 2 * m - k := by omega
    have hk_le_pi : ((2 * m - k : ℕ) : ℝ) * calDelta m ≤ Real.pi := by
      rw [calDelta_def,
        show ((2 * m - k : ℕ) : ℝ) * (Real.pi / m) = ((2 * m - k : ℕ) : ℝ) / m * Real.pi by ring]
      have : ((2 * m - k : ℕ) : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast h2)
      nlinarith [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hc_le_pi⟩ ⟨by positivity, hk_le_pi⟩
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hδ0.le)

private lemma calAngle_sub_eq_mod {m : ℕ} (hm : 3 ≤ m) (r s : Fin m) :
    ∃ z : ℤ, calAngle m s - calAngle m r =
      ((2 * ((s.val + m - r.val) % m) : ℕ) : ℝ) * calDelta m + z * (2 * Real.pi) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := s.isLt; have hr := r.isLt
  by_cases hle : r.val ≤ s.val
  · have hd : (s.val + m - r.val) % m = s.val - r.val := by
      rw [show s.val + m - r.val = (s.val - r.val) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨0, ?_⟩
    rw [hd, Nat.cast_mul, Nat.cast_sub hle, calAngle_def, calAngle_def, calDelta_def]
    push_cast; field_simp [hm0]; ring
  · have hd : (s.val + m - r.val) % m = s.val + m - r.val := Nat.mod_eq_of_lt (by omega)
    refine ⟨-1, ?_⟩
    rw [hd, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add,
      calAngle_def, calAngle_def, calDelta_def]
    push_cast; field_simp [hm0]; ring

/-- Cosine separation bound for distinct vertices of a regular `m`-gon (`3 ≤ m`). -/
theorem cos_two_mul_le_of_ne_cal {m : ℕ} (hm : 3 ≤ m) {r s : Fin m} (hsr : s ≠ r) :
    Real.cos (calAngle m s - calAngle m r) ≤ Real.cos (2 * calDelta m) := by
  obtain ⟨z, hz⟩ := calAngle_sub_eq_mod hm r s
  rw [hz, Real.cos_add_int_mul_two_pi]
  set d := (s.val + m - r.val) % m
  have hd_lt : d < m := Nat.mod_lt _ (by omega)
  have hd_pos : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    apply hsr; apply Fin.ext
    have hs := s.isLt; have hr := r.isLt
    by_cases hle : r.val ≤ s.val
    · dsimp only [d] at hd0
      rw [show s.val + m - r.val = (s.val - r.val) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0; omega
    · dsimp only [d] at hd0; rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
  simpa using cos_nat_mul_calDelta_le hm (c := 2) (k := 2 * d) (by omega) (by omega) (by omega)

/-- Cosine separation bound between non-adjacent circumscribed vertices and regular vertices. -/
theorem cos_add_delta_le_of_ne_cal {m : ℕ} (hm : 3 ≤ m) {r s : Fin m}
    (hsr : s ≠ r) (hsr' : s ≠ (finRotate m).symm r) :
    Real.cos (calAngle m s + calDelta m - calAngle m r) ≤ Real.cos (3 * calDelta m) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z, hz⟩ := calAngle_sub_eq_mod hm r s
  set d := (s.val + m - r.val) % m
  have h1 : calAngle m s + calDelta m - calAngle m r =
      (((2 * d + 1 : ℕ) : ℝ) * calDelta m) + z * (2 * Real.pi) := by
    push_cast at hz ⊢; linarith
  rw [h1, Real.cos_add_int_mul_two_pi]
  have hs := s.isLt; have hr := r.isLt
  have hd_lt : d < m := Nat.mod_lt _ (by omega)
  have hd_pos : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    apply hsr; apply Fin.ext
    by_cases hle : r.val ≤ s.val
    · dsimp only [d] at hd0
      rw [show s.val + m - r.val = (s.val - r.val) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0; omega
    · dsimp only [d] at hd0; rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
  have hd_le : d ≤ m - 2 := by
    by_contra hbig; have hdm : d = m - 1 := by omega
    apply hsr'; apply Fin.ext; rw [finRotate_symm_val_eq_cal]
    by_cases hle : r.val ≤ s.val
    · dsimp only [d] at hdm
      rw [show s.val + m - r.val = (s.val - r.val) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdm
      split_ifs <;> omega
    · dsimp only [d] at hdm; rw [Nat.mod_eq_of_lt (by omega)] at hdm; split_ifs <;> omega
  simpa using cos_nat_mul_calDelta_le hm (c := 3) (k := 2 * d + 1) hm (by omega) (by omega)

end TrigFrame

/-! ### Section 3: Slot and Calibration-Edge Combinatorics -/

section SlotCombinatorics

/-- Set of slot indices in `Fin n`: every `.used` vertex and every `.unused` vertex followed by
another `.unused` vertex. -/
def calSlotSet {n : ℕ} (s : Fin n → VertexStatus) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ s i = .used ∨ s (finRotate n i) = .unused)

/-- Definitional unfolding of `calSlotSet`. -/
theorem calSlotSet_def {n : ℕ} (s : Fin n → VertexStatus) :
    calSlotSet s = Finset.univ.filter (fun i ↦ s i = .used ∨ s (finRotate n i) = .unused) := by
  rfl

/-- Membership characterization for `calSlotSet`. -/
theorem mem_calSlotSet_iff {n : ℕ} (s : Fin n → VertexStatus) (i : Fin n) :
    i ∈ calSlotSet s ↔ s i = .used ∨ s (finRotate n i) = .unused := by
  simp [calSlotSet_def]

/-- For `5 ≤ n`, every cyclic sequence has at least `3` slots. -/
theorem three_le_card_calSlotSet {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) :
    3 ≤ (calSlotSet s).card := by
  have hsub : (calSlotSet s)ᶜ.image (finRotate n) ⊆ calSlotSet s := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_compl, mem_calSlotSet_iff] at hi; push Not at hi
    rw [mem_calSlotSet_iff, VertexStatus.ne_unused_iff.mp hi.2]; left; rfl
  have hle : (calSlotSet s)ᶜ.card ≤ (calSlotSet s).card := by
    rw [← Finset.card_image_of_injective _ (finRotate n).injective]
    exact Finset.card_le_card hsub
  have htot : (calSlotSet s).card + (calSlotSet s)ᶜ.card = n := by
    simp [Fintype.card_fin]
  omega

/-- Slot index of `i ∈ calSlotSet s` in `Fin (calSlotSet s).card`. -/
noncomputable def calSlotIdx {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) (i : Fin n) :
    Fin (calSlotSet s).card :=
  calInvEmb (by have := three_le_card_calSlotSet hn s; omega) (calSlotSet s) rfl i

/-- Definitional unfolding of `calSlotIdx`. -/
theorem calSlotIdx_def {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) (i : Fin n) :
    calSlotIdx hn s i =
      calInvEmb (by have := three_le_card_calSlotSet hn s; omega) (calSlotSet s) rfl i := by rfl

/-- Right-inverse property of `calSlotIdx` on `calSlotSet s`. -/
theorem calSlotEmb_calSlotIdx {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) {i : Fin n}
    (hi : i ∈ calSlotSet s) :
    (calSlotSet s).orderEmbOfFin rfl (calSlotIdx hn s i) = i :=
  orderEmbOfFin_calInvEmb _ (calSlotSet s) rfl hi

/-- Left-inverse property of `calSlotIdx` on `Fin (calSlotSet s).card`. -/
theorem calSlotIdx_calSlotEmb {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus)
    (r : Fin (calSlotSet s).card) :
    calSlotIdx hn s ((calSlotSet s).orderEmbOfFin rfl r) = r :=
  calInvEmb_orderEmbOfFin _ (calSlotSet s) rfl r

/-- If `s j = .unused`, then `(finRotate n).symm j` belongs to `calSlotSet s`. -/
theorem symm_mem_calSlotSet_of_unused {n : ℕ} (s : Fin n → VertexStatus) {j : Fin n}
    (hj : s j = .unused) : (finRotate n).symm j ∈ calSlotSet s := by
  rw [mem_calSlotSet_iff, (finRotate n).apply_symm_apply]; exact Or.inr hj

/-- If the cyclic successor of slot `r` is `.used`, it equals slot `finRotate _ r`. -/
theorem calSlotEmb_finRotate_of_next_used {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus)
    (r : Fin (calSlotSet s).card)
    (h : s (finRotate n ((calSlotSet s).orderEmbOfFin rfl r)) = .used) :
    (calSlotSet s).orderEmbOfFin rfl (finRotate _ r) =
      finRotate n ((calSlotSet s).orderEmbOfFin rfl r) :=
  orderEmb_finRotate_of_mem (by omega) (by have := three_le_card_calSlotSet hn s; omega)
    (calSlotSet s) rfl r ((mem_calSlotSet_iff s _).mpr (Or.inl h))

private lemma calSlotEmb_finRotate_of_next2_unused {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card)
    (h2 : s (finRotate n (finRotate n ((calSlotSet s).orderEmbOfFin rfl r))) = .unused) :
    (calSlotSet s).orderEmbOfFin rfl (finRotate _ r) =
      finRotate n ((calSlotSet s).orderEmbOfFin rfl r) :=
  orderEmb_finRotate_of_mem (by omega) (by have := three_le_card_calSlotSet hn s; omega)
    (calSlotSet s) rfl r ((mem_calSlotSet_iff s _).mpr (Or.inr h2))

private lemma calSlotEmb_finRotate_of_next_unused_next2_used {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card)
    (h1 : s (finRotate n ((calSlotSet s).orderEmbOfFin rfl r)) = .unused)
    (h2 : s (finRotate n (finRotate n ((calSlotSet s).orderEmbOfFin rfl r))) = .used) :
    (calSlotSet s).orderEmbOfFin rfl (finRotate _ r) =
      finRotate n (finRotate n ((calSlotSet s).orderEmbOfFin rfl r)) :=
  orderEmb_finRotate_of_notMem_mem (by omega) (by have := three_le_card_calSlotSet hn s; omega)
    (calSlotSet s) rfl r
    (by rw [mem_calSlotSet_iff, h1, h2]; decide)
    ((mem_calSlotSet_iff s _).mpr (Or.inl h2))

/-- Relation between `calSlotIdx` of `(finRotate n).symm j` and of `j` or `finRotate n j` when
`s j = .unused`. -/
theorem calSlotIdx_prev_of_unused {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) {j : Fin n}
    (hj0 : s j = .unused) :
    (s (finRotate n j) = .unused →
      calSlotIdx hn s ((finRotate n).symm j) = (finRotate _).symm (calSlotIdx hn s j)) ∧
    (s (finRotate n j) = .used →
      calSlotIdx hn s ((finRotate n).symm j) =
        (finRotate _).symm (calSlotIdx hn s (finRotate n j))) := by
  set eS := (calSlotSet s).orderEmbOfFin rfl
  set r0 := calSlotIdx hn s ((finRotate n).symm j)
  have hr0 : eS r0 = (finRotate n).symm j :=
    calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hj0)
  have hfr0 : finRotate n (eS r0) = j := by rw [hr0, (finRotate n).apply_symm_apply]
  refine ⟨fun hj1 ↦ ?_, fun hj1 ↦ ?_⟩
  · have hrot := calSlotEmb_finRotate_of_next2_unused hn s r0 (by rw [hfr0]; exact hj1)
    rw [hfr0] at hrot
    have := congrArg (calSlotIdx hn s) hrot; rw [calSlotIdx_calSlotEmb] at this
    exact (finRotate _).eq_symm_apply.mpr this
  · have hrot := calSlotEmb_finRotate_of_next_unused_next2_used hn s r0
      (by rw [hfr0]; exact hj0) (by rw [hfr0]; exact hj1)
    rw [hfr0] at hrot
    have := congrArg (calSlotIdx hn s) hrot; rw [calSlotIdx_calSlotEmb] at this
    exact (finRotate _).eq_symm_apply.mpr this

/-- Perturbation sign `σ r ∈ {-1, 0, 1}` assigned to slot `r`: `0` for `O`, `-1` for isolated
`U1`, and `+1` for adjacent `UL`/`UR`. -/
def calSlotSign {n : ℕ} (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) : ℝ :=
  let i := (calSlotSet s).orderEmbOfFin rfl r
  if s i = .unused then 0
  else if s ((finRotate n).symm i) = .unused ∧ s (finRotate n i) = .unused then -1
  else 1

/-- Definitional unfolding of `calSlotSign`. -/
theorem calSlotSign_def {n : ℕ} (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    calSlotSign s r =
      let i := (calSlotSet s).orderEmbOfFin rfl r
      if s i = .unused then 0
      else if s ((finRotate n).symm i) = .unused ∧ s (finRotate n i) = .unused then -1
      else 1 := by rfl

/-- Every `calSlotSign s r` has absolute value at most `1`. -/
theorem abs_calSlotSign_le_one {n : ℕ} (s : Fin n → VertexStatus)
    (r : Fin (calSlotSet s).card) : |calSlotSign s r| ≤ 1 := by
  rw [calSlotSign_def]; dsimp only; split_ifs <;> norm_num

/-- Set of calibration edges of `C`: all sides except `UU` sides connecting adjacent `.used`
vertices. -/
def calEdgeSet {n : ℕ} (s : Fin n → VertexStatus) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ ¬(s j = .used ∧ s (finRotate n j) = .used))

/-- Definitional unfolding of `calEdgeSet`. -/
theorem calEdgeSet_def {n : ℕ} (s : Fin n → VertexStatus) :
    calEdgeSet s = Finset.univ.filter (fun j ↦ ¬(s j = .used ∧ s (finRotate n j) = .used)) := by
  rfl

/-- Membership characterization for `calEdgeSet`. -/
theorem mem_calEdgeSet_iff {n : ℕ} (s : Fin n → VertexStatus) (j : Fin n) :
    j ∈ calEdgeSet s ↔ ¬(s j = .used ∧ s (finRotate n j) = .used) := by
  simp [calEdgeSet_def]

/-- Predicate holding when edge `j` is the incoming edge of an isolated `U1` vertex (`N U N`). -/
abbrev calIsLeftU1 {n : ℕ} (s : Fin n → VertexStatus) (j : Fin n) : Prop :=
  s j = .unused ∧ s (finRotate n j) = .used ∧ s (finRotate n (finRotate n j)) = .unused

/-- Predicate holding when edge `j` is the outgoing edge of an isolated `U1` vertex (`N U N`). -/
abbrev calIsRightU1 {n : ℕ} (s : Fin n → VertexStatus) (j : Fin n) : Prop :=
  s ((finRotate n).symm j) = .unused ∧ s j = .used ∧ s (finRotate n j) = .unused

/-- Canonical non-`calIsLeftU1` calibration edge associated to slot `r`. -/
def calOutEdge {n : ℕ} (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) : Fin n :=
  let i := (calSlotSet s).orderEmbOfFin rfl r
  if s i = .used ∧ s (finRotate n i) = .used then (finRotate n).symm i else i

/-- Definitional unfolding of `calOutEdge`. -/
theorem calOutEdge_def {n : ℕ} (s : Fin n → VertexStatus) (r : Fin (calSlotSet s).card) :
    calOutEdge s r =
      let i := (calSlotSet s).orderEmbOfFin rfl r
      if s i = .used ∧ s (finRotate n i) = .used then (finRotate n).symm i else i := by rfl

/-- Every `calOutEdge s r` lies in `calEdgeSet s`. -/
theorem calOutEdge_mem_calEdgeSet {n : ℕ} {s : Fin n → VertexStatus} (hU : NoThreeConsecUsed s)
    (r : Fin (calSlotSet s).card) : calOutEdge s r ∈ calEdgeSet s := by
  rw [calOutEdge_def]; dsimp only; set i := (calSlotSet s).orderEmbOfFin rfl r
  by_cases h : s i = .used ∧ s (finRotate n i) = .used
  · simp only [h, and_self, ↓reduceIte, mem_calEdgeSet_iff]; rintro ⟨hp, -⟩
    exact (noThreeConsecUsed_iff.mp hU) ((finRotate n).symm i) ⟨hp,
      by rw [(finRotate n).apply_symm_apply]; exact h.1,
      by rw [(finRotate n).apply_symm_apply]; exact h.2⟩
  · simp only [h, ↓reduceIte]; exact (mem_calEdgeSet_iff s i).mpr h

/-- No `calOutEdge s r` satisfies `calIsLeftU1`. -/
theorem not_calIsLeftU1_calOutEdge {n : ℕ} (s : Fin n → VertexStatus)
    (r : Fin (calSlotSet s).card) : ¬calIsLeftU1 s (calOutEdge s r) := by
  rw [calOutEdge_def]; dsimp only; set i := (calSlotSet s).orderEmbOfFin rfl r
  have hi : i ∈ calSlotSet s := Finset.orderEmbOfFin_mem (calSlotSet s) rfl r
  rw [mem_calSlotSet_iff] at hi
  by_cases h : s i = .used ∧ s (finRotate n i) = .used
  · simp only [h, and_self, ↓reduceIte]; rintro ⟨-, -, h2⟩
    rw [(finRotate n).apply_symm_apply, h.2] at h2; cases h2
  · simp only [h, ↓reduceIte]; rintro ⟨h0, h1, -⟩
    rcases hi with hu | hn'
    · rw [h0] at hu; cases hu
    · rw [h1] at hn'; cases hn'

/-- Slot index associated to a calibration edge `j ∈ calEdgeSet s`. -/
noncomputable def calEdgeSlotOf {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) (j : Fin n) :
    Fin (calSlotSet s).card :=
  if s j = .unused ∧ s (finRotate n j) = .used then calSlotIdx hn s (finRotate n j)
  else calSlotIdx hn s j

/-- Definitional unfolding of `calEdgeSlotOf`. -/
theorem calEdgeSlotOf_def {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) (j : Fin n) :
    calEdgeSlotOf hn s j =
      if s j = .unused ∧ s (finRotate n j) = .used then calSlotIdx hn s (finRotate n j)
      else calSlotIdx hn s j := by rfl

/-- `calEdgeSlotOf` is left inverse to `calOutEdge`. -/
theorem calEdgeSlotOf_calOutEdge {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (r : Fin (calSlotSet s).card) :
    calEdgeSlotOf hn s (calOutEdge s r) = r := by
  rw [calOutEdge_def, calEdgeSlotOf_def]; dsimp only
  set i := (calSlotSet s).orderEmbOfFin rfl r
  have hi : i ∈ calSlotSet s := Finset.orderEmbOfFin_mem (calSlotSet s) rfl r
  rw [mem_calSlotSet_iff] at hi
  by_cases h : s i = .used ∧ s (finRotate n i) = .used
  · simp only [h, and_self, ↓reduceIte]
    have hp : s ((finRotate n).symm i) = .unused := by
      by_contra hne
      exact (noThreeConsecUsed_iff.mp hU) ((finRotate n).symm i)
        ⟨VertexStatus.ne_unused_iff.mp hne,
          by rw [(finRotate n).apply_symm_apply]; exact h.1,
          by rw [(finRotate n).apply_symm_apply]; exact h.2⟩
    simp only [(finRotate n).apply_symm_apply, hp, h.1, and_self, ↓reduceIte]
    exact calSlotIdx_calSlotEmb hn s r
  · simp only [h, ↓reduceIte]
    have hnc : ¬(s i = .unused ∧ s (finRotate n i) = .used) := by
      rintro ⟨h0, h1⟩; rcases hi with hu | hn'
      · rw [h0] at hu; cases hu
      · rw [h1] at hn'; cases hn'
    simp only [hnc, ↓reduceIte]; exact calSlotIdx_calSlotEmb hn s r

/-- `calOutEdge` is left inverse to `calEdgeSlotOf` on non-`calIsLeftU1` edges in `calEdgeSet s`. -/
theorem calOutEdge_calEdgeSlotOf {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    {j : Fin n} (hj : j ∈ calEdgeSet s) (hnlu : ¬calIsLeftU1 s j) :
    calOutEdge s (calEdgeSlotOf hn s j) = j := by
  rw [mem_calEdgeSet_iff] at hj
  rw [calEdgeSlotOf_def, calOutEdge_def]; dsimp only
  by_cases h1 : s j = .unused ∧ s (finRotate n j) = .used
  · simp only [h1.1, h1.2, and_self, ↓reduceIte]
    have hmem : finRotate n j ∈ calSlotSet s := (mem_calSlotSet_iff s _).mpr (Or.inl h1.2)
    rw [calSlotEmb_calSlotIdx hn s hmem]
    have h2 : s (finRotate n (finRotate n j)) = .used := by
      by_contra hne; exact hnlu ⟨h1.1, h1.2, VertexStatus.ne_used_iff.mp hne⟩
    simp only [h1.2, h2, and_self, ↓reduceIte, (finRotate n).symm_apply_apply]
  · simp only [h1, ↓reduceIte]
    have hmem : j ∈ calSlotSet s := by
      rw [mem_calSlotSet_iff]; cases h0 : s j
      · exact Or.inl rfl
      · right; by_contra hne; exact h1 ⟨h0, VertexStatus.ne_unused_iff.mp hne⟩
    rw [calSlotEmb_calSlotIdx hn s hmem]; simp only [hj, ↓reduceIte]

/-- For `5 ≤ n` and `NoThreeConsecUsed s`, `calEdgeSet s` has at least `3` elements. -/
theorem three_le_card_calEdgeSet {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) : 3 ≤ (calEdgeSet s).card := by
  have hinj : Function.Injective (calOutEdge s) := fun r₁ r₂ h ↦ by
    have := congrArg (calEdgeSlotOf hn s) h
    rwa [calEdgeSlotOf_calOutEdge hn hU, calEdgeSlotOf_calOutEdge hn hU] at this
  have hsub : Finset.univ.image (calOutEdge s) ⊆ calEdgeSet s := by
    intro j hj; obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
    exact calOutEdge_mem_calEdgeSet hU r
  have hle : (calSlotSet s).card ≤ (calEdgeSet s).card := by
    calc (calSlotSet s).card = (Finset.univ : Finset (Fin (calSlotSet s).card)).card :=
          (Fintype.card_fin _).symm
      _ = (Finset.univ.image (calOutEdge s)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (calEdgeSet s).card := Finset.card_le_card hsub
  exact (three_le_card_calSlotSet hn s).trans hle

/-- Index of `j ∈ calEdgeSet s` in `Fin (calEdgeSet s).card`. -/
noncomputable def calEdgeIdx {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (j : Fin n) : Fin (calEdgeSet s).card :=
  calInvEmb (by have := three_le_card_calEdgeSet hn hU; omega) (calEdgeSet s) rfl j

/-- Definitional unfolding of `calEdgeIdx`. -/
theorem calEdgeIdx_def {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (j : Fin n) :
    calEdgeIdx hn hU j =
      calInvEmb (by have := three_le_card_calEdgeSet hn hU; omega) (calEdgeSet s) rfl j := by rfl

/-- Slot assigned to the `l`-th calibration edge. -/
noncomputable def calEdgeSlot {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus)
    (l : Fin (calEdgeSet s).card) : Fin (calSlotSet s).card :=
  calEdgeSlotOf hn s ((calEdgeSet s).orderEmbOfFin rfl l)

/-- Definitional unfolding of `calEdgeSlot`. -/
theorem calEdgeSlot_def {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus)
    (l : Fin (calEdgeSet s).card) :
    calEdgeSlot hn s l = calEdgeSlotOf hn s ((calEdgeSet s).orderEmbOfFin rfl l) := by rfl

/-- When the `l`-th calibration edge is `calIsLeftU1`, advancing `l` stays in the same slot. -/
theorem calEdgeSlot_finRotate_of_isLeftU1 {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (l : Fin (calEdgeSet s).card)
    (hlu : calIsLeftU1 s ((calEdgeSet s).orderEmbOfFin rfl l)) :
    (calEdgeSet s).orderEmbOfFin rfl (finRotate _ l) =
      finRotate n ((calEdgeSet s).orderEmbOfFin rfl l) ∧
    calEdgeSlot hn s (finRotate _ l) = calEdgeSlot hn s l := by
  rw [calEdgeSlot_def, calEdgeSlot_def]
  set j := (calEdgeSet s).orderEmbOfFin rfl l
  have hnext_mem : finRotate n j ∈ calEdgeSet s := by
    rw [mem_calEdgeSet_iff]; rintro ⟨-, h2⟩; rw [hlu.2.2] at h2; cases h2
  have hrot := orderEmb_finRotate_of_mem (by omega)
    (by have := three_le_card_calEdgeSet hn hU; omega) (calEdgeSet s) rfl l hnext_mem
  refine ⟨hrot, ?_⟩
  rw [hrot]; change calEdgeSlotOf hn s (finRotate n j) = calEdgeSlotOf hn s j
  rw [calEdgeSlotOf_def, calEdgeSlotOf_def]
  simp only [hlu.1, hlu.2.1, reduceCtorEq, false_and, and_self, ↓reduceIte]

/-- When the `l`-th calibration edge is not `calIsLeftU1`, advancing `l` advances the slot by 1. -/
theorem calEdgeSlot_finRotate_of_not_isLeftU1 {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (l : Fin (calEdgeSet s).card)
    (hnlu : ¬calIsLeftU1 s ((calEdgeSet s).orderEmbOfFin rfl l)) :
    calEdgeSlot hn s (finRotate _ l) = finRotate _ (calEdgeSlot hn s l) := by
  rw [calEdgeSlot_def, calEdgeSlot_def]
  set eC := (calEdgeSet s).orderEmbOfFin rfl
  set eS := (calSlotSet s).orderEmbOfFin rfl
  set j := eC l
  have hj : j ∈ calEdgeSet s := Finset.orderEmbOfFin_mem (calEdgeSet s) rfl l
  rw [mem_calEdgeSet_iff] at hj
  have hL : 2 ≤ (calEdgeSet s).card := by have := three_le_card_calEdgeSet hn hU; omega
  have hStep : ∀ j' : Fin n, s j' = .unused → j' ∈ calEdgeSet s ∧
      calEdgeSlotOf hn s j' = finRotate _ (calSlotIdx hn s ((finRotate n).symm j')) := by
    intro j' hj'
    refine ⟨(mem_calEdgeSet_iff s j').mpr (fun ⟨hu, _⟩ ↦ by rw [hj'] at hu; cases hu), ?_⟩
    set r0 := calSlotIdx hn s ((finRotate n).symm j')
    have hr0 : eS r0 = (finRotate n).symm j' :=
      calSlotEmb_calSlotIdx hn s (symm_mem_calSlotSet_of_unused s hj')
    have hfr0 : finRotate n (eS r0) = j' := by rw [hr0, (finRotate n).apply_symm_apply]
    rw [calEdgeSlotOf_def]
    cases hnxt : s (finRotate n j')
    · simp only [hj', and_self, ↓reduceIte]
      have hrot := calSlotEmb_finRotate_of_next_unused_next2_used hn s r0
        (by rw [hfr0]; exact hj') (by rw [hfr0]; exact hnxt)
      rw [hfr0] at hrot; rw [← hrot, calSlotIdx_calSlotEmb]
    · simp only [hj', reduceCtorEq, and_false, ↓reduceIte]
      have hrot := calSlotEmb_finRotate_of_next2_unused hn s r0 (by rw [hfr0]; exact hnxt)
      rw [hfr0] at hrot; rw [← hrot, calSlotIdx_calSlotEmb]
  cases hj0 : s j
  · have hj1 : s (finRotate n j) = .unused := by
      by_contra hne; exact hj ⟨hj0, VertexStatus.ne_unused_iff.mp hne⟩
    obtain ⟨hmem1, hslot1⟩ := hStep (finRotate n j) hj1
    have hrot := orderEmb_finRotate_of_mem (by omega) hL (calEdgeSet s) rfl l hmem1
    rw [hrot, hslot1, (finRotate n).symm_apply_apply, calEdgeSlotOf_def]
    simp only [hj0, reduceCtorEq, false_and, ↓reduceIte]
  · cases hj1 : s (finRotate n j)
    · have hj2 : s (finRotate n (finRotate n j)) = .used := by
        by_contra hne; exact hnlu ⟨hj0, hj1, VertexStatus.ne_used_iff.mp hne⟩
      have hj3 : s (finRotate n (finRotate n (finRotate n j))) = .unused := by
        by_contra hne
        exact (noThreeConsecUsed_iff.mp hU) (finRotate n j)
          ⟨hj1, hj2, VertexStatus.ne_unused_iff.mp hne⟩
      have hnot1 : finRotate n j ∉ calEdgeSet s := by
        rw [mem_calEdgeSet_iff]; exact not_not.mpr ⟨hj1, hj2⟩
      have hmem2 : finRotate n (finRotate n j) ∈ calEdgeSet s :=
        (mem_calEdgeSet_iff s _).mpr fun ⟨_, h3⟩ ↦ by rw [hj3] at h3; cases h3
      have hrot := orderEmb_finRotate_of_notMem_mem (by omega) hL (calEdgeSet s) rfl l hnot1 hmem2
      rw [hrot]
      change calEdgeSlotOf hn s (finRotate n (finRotate n j)) = finRotate _ (calEdgeSlotOf hn s j)
      rw [calEdgeSlotOf_def, calEdgeSlotOf_def]
      simp only [hj0, hj1, hj2, reduceCtorEq, false_and, and_self, ↓reduceIte]
      have hmemS : finRotate n j ∈ calSlotSet s := (mem_calSlotSet_iff s _).mpr (Or.inl hj1)
      have hrotS := calSlotEmb_finRotate_of_next_used hn s (calSlotIdx hn s (finRotate n j))
        (by rw [calSlotEmb_calSlotIdx hn s hmemS]; exact hj2)
      rw [calSlotEmb_calSlotIdx hn s hmemS] at hrotS
      rw [← hrotS, calSlotIdx_calSlotEmb]
    · obtain ⟨hmem1, hslot1⟩ := hStep (finRotate n j) hj1
      have hrot := orderEmb_finRotate_of_mem (by omega) hL (calEdgeSet s) rfl l hmem1
      rw [hrot, hslot1, (finRotate n).symm_apply_apply, calEdgeSlotOf_def]
      simp only [hj1, reduceCtorEq, and_false, ↓reduceIte]

/-- The predecessor of calibration edge `l` is `calIsLeftU1` iff `l` itself is `calIsRightU1`. -/
theorem calIsLeftU1_symm_iff_isRightU1 {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (l : Fin (calEdgeSet s).card) :
    calIsLeftU1 s ((calEdgeSet s).orderEmbOfFin rfl ((finRotate _).symm l)) ↔
      calIsRightU1 s ((calEdgeSet s).orderEmbOfFin rfl l) := by
  set eC := (calEdgeSet s).orderEmbOfFin rfl
  constructor
  · intro hlu
    obtain ⟨hrot, -⟩ := calEdgeSlot_finRotate_of_isLeftU1 hn hU ((finRotate _).symm l) hlu
    rw [(finRotate _).apply_symm_apply] at hrot
    refine ⟨?_, ?_, ?_⟩
    · rw [hrot, (finRotate n).symm_apply_apply]; exact hlu.1
    · rw [hrot]; exact hlu.2.1
    · rw [hrot]; exact hlu.2.2
  · intro hru
    set j0 := (finRotate n).symm (eC l)
    have hj0_mem : j0 ∈ calEdgeSet s :=
      (mem_calEdgeSet_iff s j0).mpr fun ⟨hu, _⟩ ↦ by rw [hru.1] at hu; cases hu
    set l0 := calEdgeIdx hn hU j0
    have hl0 : eC l0 = j0 := orderEmbOfFin_calInvEmb _ (calEdgeSet s) rfl hj0_mem
    have hrot := orderEmb_finRotate_of_mem (by omega)
      (by have := three_le_card_calEdgeSet hn hU; omega) (calEdgeSet s) rfl l0
      (by rw [hl0, (finRotate n).apply_symm_apply]; exact Finset.orderEmbOfFin_mem _ rfl l)
    rw [hl0, (finRotate n).apply_symm_apply] at hrot
    have hl0_eq : (finRotate _).symm l = l0 :=
      (finRotate _).symm_apply_eq.mpr (eC.injective hrot).symm
    rw [hl0_eq, hl0]
    exact ⟨hru.1, by rw [(finRotate n).apply_symm_apply]; exact hru.2.1,
      by rw [(finRotate n).apply_symm_apply]; exact hru.2.2⟩

end SlotCombinatorics

end Papers.arxiv_2101_03061
