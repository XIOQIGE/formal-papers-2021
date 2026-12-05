module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.WilliamsWilliamsBMM

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Core: Fischer–Meyer Block Transitive Closure & Word-RAM Matrix Helpers

Provides the pure mathematical foundation and modular Word-RAM matrix subroutines for
Theorem 5.8 (`bmmUpperBoundEvalTheorem`):
1. `blockTC_eq_reflTransGen`: Fischer–Meyer (1971) / Munro (1971) block-recursive identity for
   the reflexive-transitive closure `R^*` of any reflexive `2h × 2h` Boolean relation `R`.
2. `tc_recurrence_bound`: closed-form `O((2^k)^ω)` solution to `T(k+1) ≤ 2 T(k) + C (2^k)^ω`
   valid for ALL `ω ≥ 2` (including `ω = 2`).
3. Word-RAM matrix subroutines (`extractQuadProg`, `writeQuadProg`, `orMatProg`, `callBMMProg`)
   and their exact specifications.
-/

namespace Papers.arxiv_2101_01945
public section

/-! ### 1. Fischer–Meyer Block Transitive Closure Algebra -/
/-- Boolean matrix multiplication on `Fin h`. -/
@[expose] def boolMatMul {h : ℕ} (X Y : Fin h → Fin h → Bool) (i j : Fin h) : Bool :=
  decide (∃ k : Fin h, X i k = true ∧ Y k j = true)
theorem boolMatMul_eq_true {h : ℕ} (X Y : Fin h → Fin h → Bool) (i j : Fin h) :
    boolMatMul X Y i j = true ↔ ∃ k : Fin h, X i k = true ∧ Y k j = true := by
  simp [boolMatMul]
/-- Pointwise Boolean matrix disjunction on `Fin h`. -/
@[expose] def boolMatOr {h : ℕ} (X Y : Fin h → Fin h → Bool) (i j : Fin h) : Bool :=
  X i j || Y i j
theorem boolMatOr_eq {h : ℕ} (X Y : Fin h → Fin h → Bool) (i j : Fin h) :
    boolMatOr X Y i j = (X i j || Y i j) := rfl
theorem boolMatOr_eq_true {h : ℕ} (X Y : Fin h → Fin h → Bool) (i j : Fin h) :
    boolMatOr X Y i j = true ↔ X i j = true ∨ Y i j = true := by
  simp [boolMatOr]
/-- Reflexive-transitive closure of a Boolean matrix `R : Fin m → Fin m → Bool`. -/
@[expose] noncomputable def boolMatTC {m : ℕ} (R : Fin m → Fin m → Bool) (i j : Fin m) : Bool :=
  @decide (Relation.ReflTransGen (fun x y ↦ R x y = true) i j) (Classical.dec _)
theorem boolMatTC_eq_true {m : ℕ} (R : Fin m → Fin m → Bool) (i j : Fin m) :
    boolMatTC R i j = true ↔ Relation.ReflTransGen (fun x y ↦ R x y = true) i j := by
  classical simp [boolMatTC]
/-- Extract the top-left `h × h` quadrant from a `2h × 2h` Boolean matrix. -/
@[expose] def quadA {h : ℕ} (R : Fin (2 * h) → Fin (2 * h) → Bool) (i j : Fin h) : Bool :=
  R ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
/-- Extract the top-right `h × h` quadrant from a `2h × 2h` Boolean matrix. -/
@[expose] def quadB {h : ℕ} (R : Fin (2 * h) → Fin (2 * h) → Bool) (i j : Fin h) : Bool :=
  R ⟨i.val, by omega⟩ ⟨h + j.val, by omega⟩
/-- Extract the bottom-left `h × h` quadrant from a `2h × 2h` Boolean matrix. -/
@[expose] def quadC {h : ℕ} (R : Fin (2 * h) → Fin (2 * h) → Bool) (i j : Fin h) : Bool :=
  R ⟨h + i.val, by omega⟩ ⟨j.val, by omega⟩
/-- Extract the bottom-right `h × h` quadrant from a `2h × 2h` Boolean matrix. -/
@[expose] def quadD {h : ℕ} (R : Fin (2 * h) → Fin (2 * h) → Bool) (i j : Fin h) : Bool :=
  R ⟨h + i.val, by omega⟩ ⟨h + j.val, by omega⟩
theorem quadD_eq {h : ℕ} (R : Fin (2 * h) → Fin (2 * h) → Bool) (i j : Fin h) :
    quadD R i j = R ⟨h + i.val, by omega⟩ ⟨h + j.val, by omega⟩ := rfl
/-- Assemble four `h × h` quadrants into a `2h × 2h` matrix. -/
@[expose] def assembleQuad {h : ℕ} (E P3 P5 F : Fin h → Fin h → Bool)
    (x y : Fin (2 * h)) : Bool :=
  if hx : x.val < h then
    if hy : y.val < h then E ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else P3 ⟨x.val, hx⟩ ⟨y.val - h, by omega⟩
  else
    if hy : y.val < h then P5 ⟨x.val - h, by omega⟩ ⟨y.val, hy⟩
    else F ⟨x.val - h, by omega⟩ ⟨y.val - h, by omega⟩
theorem assembleQuad_eq {h : ℕ} (E P3 P5 F : Fin h → Fin h → Bool) (x y : Fin (2 * h)) :
    assembleQuad E P3 P5 F x y =
      if hx : x.val < h then
          if hy : y.val < h then E ⟨x.val, hx⟩ ⟨y.val, hy⟩
          else P3 ⟨x.val, hx⟩ ⟨y.val - h, by omega⟩
        else
          if hy : y.val < h then P5 ⟨x.val - h, by omega⟩ ⟨y.val, hy⟩
          else F ⟨x.val - h, by omega⟩ ⟨y.val - h, by omega⟩ := rfl
/-- **Fischer–Meyer (1971) / Munro (1971) block transitive closure identity**:
For any reflexive `2h × 2h` Boolean matrix `R = [[A, B], [C, D]]`,
`R^* = [[E, E B D^*], [D^* C E, D^* ∨ D^* C E B D^*]]` where `E = (A ∨ B D^* C)^*`. -/
theorem blockTC_eq_reflTransGen {h : ℕ} (R : Fin (2 * h) → Fin (2 * h) → Bool) :
    let A := quadA R
    let B := quadB R
    let C := quadC R
    let D := quadD R
    let Dstar := boolMatTC D
    let P1 := boolMatMul B Dstar
    let P2 := boolMatMul P1 C
    let S := boolMatOr A P2
    let E := boolMatTC S
    let P3 := boolMatMul E P1
    let P4 := boolMatMul Dstar C
    let P5 := boolMatMul P4 E
    let P6 := boolMatMul P5 P1
    let F := boolMatOr Dstar P6
    ∀ x y : Fin (2 * h), assembleQuad E P3 P5 F x y = boolMatTC R x y := by
  intro A B C D Dstar P1 P2 S E P3 P4 P5 P6 F
  let relR : Fin (2 * h) → Fin (2 * h) → Prop := fun x y ↦ R x y = true
  let relD : Fin h → Fin h → Prop := fun i j ↦ D i j = true
  let relS : Fin h → Fin h → Prop := fun i j ↦ S i j = true
  let inL : Fin h → Fin (2 * h) := fun i ↦ ⟨i.val, by omega⟩
  let inR : Fin h → Fin (2 * h) := fun i ↦ ⟨h + i.val, by omega⟩
  -- Lifting `D^*` into `R^*`
  have hD_lift : ∀ i j : Fin h, Relation.ReflTransGen relD i j →
      Relation.ReflTransGen relR (inR i) (inR j) := by
    intro i j hij
    induction hij with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep
  -- Lifting `S^* = E` into `R^*`
  have hE_lift : ∀ i j : Fin h, Relation.ReflTransGen relS i j →
      Relation.ReflTransGen relR (inL i) (inL j) := by
    intro i j hij
    induction hij with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases (boolMatOr_eq_true A P2 _ _).mp hstep with hA | hP2
      · exact ih.tail hA
      · rcases (boolMatMul_eq_true P1 C _ _).mp hP2 with ⟨w₂, hP1, hC⟩
        rcases (boolMatMul_eq_true B Dstar _ _).mp hP1 with ⟨w₁, hB, hDs⟩
        have h1 : Relation.ReflTransGen relR (inL _) (inR w₁) := ih.tail hB
        have h2 : Relation.ReflTransGen relR (inR w₁) (inR w₂) :=
          hD_lift w₁ w₂ ((boolMatTC_eq_true D w₁ w₂).mp hDs)
        exact (h1.trans h2).tail hC
  -- Soundness: `assembleQuad E P3 P5 F x y = true → R^* x y`
  have hsound : ∀ x y : Fin (2 * h),
      assembleQuad E P3 P5 F x y = true → Relation.ReflTransGen relR x y := by
    intro x y hxy
    unfold assembleQuad at hxy
    by_cases hx : x.val < h <;> by_cases hy : y.val < h <;>
      simp only [hx, hy, ↓reduceDIte] at hxy
    · exact hE_lift ⟨x.val, hx⟩ ⟨y.val, hy⟩ ((boolMatTC_eq_true S _ _).mp hxy)
    · rcases (boolMatMul_eq_true E P1 _ _).mp hxy with ⟨u, hEu, hP1⟩
      rcases (boolMatMul_eq_true B Dstar _ _).mp hP1 with ⟨w, hBw, hDs⟩
      have h1 := hE_lift ⟨x.val, hx⟩ u ((boolMatTC_eq_true S _ _).mp hEu)
      have h2 := hD_lift w ⟨y.val - h, by omega⟩ ((boolMatTC_eq_true D _ _).mp hDs)
      have hy_eq : inR ⟨y.val - h, by omega⟩ = y := Fin.ext (by dsimp [inR]; omega)
      rw [← hy_eq]; exact (h1.tail hBw).trans h2
    · rcases (boolMatMul_eq_true P4 E _ _).mp hxy with ⟨u, hP4, hEu⟩
      rcases (boolMatMul_eq_true Dstar C _ _).mp hP4 with ⟨w, hDs, hCu⟩
      have h1 := hD_lift ⟨x.val - h, by omega⟩ w ((boolMatTC_eq_true D _ _).mp hDs)
      have h2 := hE_lift u ⟨y.val, hy⟩ ((boolMatTC_eq_true S _ _).mp hEu)
      have hx_eq : inR ⟨x.val - h, by omega⟩ = x := Fin.ext (by dsimp [inR]; omega)
      rw [← hx_eq]; exact (h1.tail hCu).trans h2
    · have hx_eq : inR ⟨x.val - h, by omega⟩ = x := Fin.ext (by dsimp [inR]; omega)
      have hy_eq : inR ⟨y.val - h, by omega⟩ = y := Fin.ext (by dsimp [inR]; omega)
      rw [← hx_eq, ← hy_eq]
      rcases (boolMatOr_eq_true Dstar P6 _ _).mp hxy with hDs | hP6
      · exact hD_lift _ _ ((boolMatTC_eq_true D _ _).mp hDs)
      · rcases (boolMatMul_eq_true P5 P1 _ _).mp hP6 with ⟨u₂, hP5, hP1⟩
        rcases (boolMatMul_eq_true P4 E _ _).mp hP5 with ⟨u₁, hP4, hE12⟩
        rcases (boolMatMul_eq_true Dstar C _ _).mp hP4 with ⟨w₁, hD1, hC1⟩
        rcases (boolMatMul_eq_true B Dstar _ _).mp hP1 with ⟨w₂, hB2, hD2⟩
        have p1 := hD_lift _ w₁ ((boolMatTC_eq_true D _ _).mp hD1)
        have p2 := hE_lift u₁ u₂ ((boolMatTC_eq_true S _ _).mp hE12)
        have p3 := hD_lift w₂ _ ((boolMatTC_eq_true D _ _).mp hD2)
        exact (((p1.tail hC1).trans p2).tail hB2).trans p3
  -- Completeness: `R^* x y → assembleQuad E P3 P5 F x y = true`
  -- Prove `assembleQuad` is reflexive and closed under appending a single `R`-step on the right.
  have hQ_refl : ∀ x : Fin (2 * h), assembleQuad E P3 P5 F x x = true := by
    intro x
    unfold assembleQuad
    split_ifs with hx
    · exact (boolMatTC_eq_true S _ _).mpr .refl
    · exact (boolMatOr_eq_true Dstar P6 _ _).mpr (Or.inl ((boolMatTC_eq_true D _ _).mpr .refl))
  have hQ_step : ∀ x y z : Fin (2 * h),
      assembleQuad E P3 P5 F x y = true → R y z = true → assembleQuad E P3 P5 F x z = true := by
    intro x y z hxy hyz
    unfold assembleQuad at hxy ⊢
    by_cases hx : x.val < h <;> by_cases hy : y.val < h <;> by_cases hz : z.val < h
    · -- L -> L -> L: `E * A ⊆ E`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      have hExy := (boolMatTC_eq_true S _ _).mp hxy
      have hSyz : relS ⟨y.val, hy⟩ ⟨z.val, hz⟩ :=
        (boolMatOr_eq_true A P2 _ _).mpr (Or.inl hyz)
      exact (boolMatTC_eq_true S _ _).mpr (hExy.tail hSyz)
    · -- L -> L -> R: `E * B ⊆ E * B * D^* = P3`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      refine (boolMatMul_eq_true E P1 _ _).mpr ⟨⟨y.val, hy⟩, hxy, ?_⟩
      refine (boolMatMul_eq_true B Dstar _ _).mpr ⟨⟨z.val - h, by omega⟩, ?_,
        (boolMatTC_eq_true D _ _).mpr .refl⟩
      have hzeq : (⟨h + (z.val - h), by omega⟩ : Fin (2 * h)) = z := Fin.ext (by dsimp only; omega)
      simpa [B, quadB, hzeq] using hyz
    · -- L -> R -> L: `P3 * C = E * B * D^* * C ⊆ E * S ⊆ E`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      rcases (boolMatMul_eq_true E P1 _ _).mp hxy with ⟨u, hEu, hP1⟩
      have hP2 : P2 u ⟨z.val, hz⟩ = true := by
        refine (boolMatMul_eq_true P1 C _ _).mpr ⟨⟨y.val - h, by omega⟩, hP1, ?_⟩
        have hyeq : (⟨h + (y.val - h), by omega⟩ : Fin (2 * h)) = y :=
          Fin.ext (by dsimp only; omega)
        simpa [C, quadC, hyeq] using hyz
      have hS : relS u ⟨z.val, hz⟩ := (boolMatOr_eq_true A P2 _ _).mpr (Or.inr hP2)
      exact (boolMatTC_eq_true S _ _).mpr (((boolMatTC_eq_true S _ _).mp hEu).tail hS)
    · -- L -> R -> R: `P3 * D = E * B * D^* * D ⊆ E * B * D^* = P3`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      rcases (boolMatMul_eq_true E P1 _ _).mp hxy with ⟨u, hEu, hP1⟩
      rcases (boolMatMul_eq_true B Dstar _ _).mp hP1 with ⟨w, hBw, hDs⟩
      refine (boolMatMul_eq_true E P1 _ _).mpr ⟨u, hEu, ?_⟩
      refine (boolMatMul_eq_true B Dstar _ _).mpr ⟨w, hBw, ?_⟩
      have hDyz : relD ⟨y.val - h, by omega⟩ ⟨z.val - h, by omega⟩ := by
        have hyeq : (⟨h + (y.val - h), by omega⟩ : Fin (2 * h)) = y :=
          Fin.ext (by dsimp only; omega)
        have hzeq : (⟨h + (z.val - h), by omega⟩ : Fin (2 * h)) = z :=
          Fin.ext (by dsimp only; omega)
        simpa [relD, D, quadD, hyeq, hzeq] using hyz
      exact (boolMatTC_eq_true D _ _).mpr (((boolMatTC_eq_true D _ _).mp hDs).tail hDyz)
    · -- R -> L -> L: `P5 * A = D^* * C * E * A ⊆ D^* * C * E = P5`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      rcases (boolMatMul_eq_true P4 E _ _).mp hxy with ⟨u, hP4, hEu⟩
      have hSyz : relS ⟨y.val, hy⟩ ⟨z.val, hz⟩ :=
        (boolMatOr_eq_true A P2 _ _).mpr (Or.inl hyz)
      exact (boolMatMul_eq_true P4 E _ _).mpr ⟨u, hP4,
        (boolMatTC_eq_true S _ _).mpr (((boolMatTC_eq_true S _ _).mp hEu).tail hSyz)⟩
    · -- R -> L -> R: `P5 * B ⊆ P5 * B * D^* = P6 ⊆ F`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      refine (boolMatOr_eq_true Dstar P6 _ _).mpr (Or.inr ?_)
      refine (boolMatMul_eq_true P5 P1 _ _).mpr ⟨⟨y.val, hy⟩, hxy, ?_⟩
      refine (boolMatMul_eq_true B Dstar _ _).mpr ⟨⟨z.val - h, by omega⟩, ?_,
        (boolMatTC_eq_true D _ _).mpr .refl⟩
      have hzeq : (⟨h + (z.val - h), by omega⟩ : Fin (2 * h)) = z := Fin.ext (by dsimp only; omega)
      simpa [B, quadB, hzeq] using hyz
    · -- R -> R -> L: `F * C = (D^* ∨ D^* C E B D^*) * C ⊆ D^* C ∨ D^* C E S ⊆ D^* C E = P5`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      have hCyz : C ⟨y.val - h, by omega⟩ ⟨z.val, hz⟩ = true := by
        have hyeq : (⟨h + (y.val - h), by omega⟩ : Fin (2 * h)) = y :=
          Fin.ext (by dsimp only; omega)
        simpa [C, quadC, hyeq] using hyz
      rcases (boolMatOr_eq_true Dstar P6 _ _).mp hxy with hDs | hP6
      · exact (boolMatMul_eq_true P4 E _ _).mpr ⟨⟨z.val, hz⟩,
          (boolMatMul_eq_true Dstar C _ _).mpr ⟨⟨y.val - h, by omega⟩, hDs, hCyz⟩,
          (boolMatTC_eq_true S _ _).mpr .refl⟩
      · rcases (boolMatMul_eq_true P5 P1 _ _).mp hP6 with ⟨u₂, hP5, hP1⟩
        rcases (boolMatMul_eq_true P4 E _ _).mp hP5 with ⟨u₁, hP4, hE12⟩
        have hP2 : P2 u₂ ⟨z.val, hz⟩ = true :=
          (boolMatMul_eq_true P1 C _ _).mpr ⟨⟨y.val - h, by omega⟩, hP1, hCyz⟩
        have hS : relS u₂ ⟨z.val, hz⟩ := (boolMatOr_eq_true A P2 _ _).mpr (Or.inr hP2)
        exact (boolMatMul_eq_true P4 E _ _).mpr ⟨u₁, hP4,
          (boolMatTC_eq_true S _ _).mpr (((boolMatTC_eq_true S _ _).mp hE12).tail hS)⟩
    · -- R -> R -> R: `F * D = (D^* ∨ D^* C E B D^*) * D ⊆ D^* ∨ D^* C E B D^* = F`
      simp only [hx, hy, hz, ↓reduceDIte] at hxy ⊢
      have hDyz : relD ⟨y.val - h, by omega⟩ ⟨z.val - h, by omega⟩ := by
        have hyeq : (⟨h + (y.val - h), by omega⟩ : Fin (2 * h)) = y :=
          Fin.ext (by dsimp only; omega)
        have hzeq : (⟨h + (z.val - h), by omega⟩ : Fin (2 * h)) = z :=
          Fin.ext (by dsimp only; omega)
        simpa [relD, D, quadD, hyeq, hzeq] using hyz
      rcases (boolMatOr_eq_true Dstar P6 _ _).mp hxy with hDs | hP6
      · exact (boolMatOr_eq_true Dstar P6 _ _).mpr (Or.inl
          ((boolMatTC_eq_true D _ _).mpr (((boolMatTC_eq_true D _ _).mp hDs).tail hDyz)))
      · rcases (boolMatMul_eq_true P5 P1 _ _).mp hP6 with ⟨u, hP5, hP1⟩
        rcases (boolMatMul_eq_true B Dstar _ _).mp hP1 with ⟨w, hBw, hDs⟩
        refine (boolMatOr_eq_true Dstar P6 _ _).mpr (Or.inr ?_)
        refine (boolMatMul_eq_true P5 P1 _ _).mpr ⟨u, hP5, ?_⟩
        exact (boolMatMul_eq_true B Dstar _ _).mpr ⟨w, hBw,
          (boolMatTC_eq_true D _ _).mpr (((boolMatTC_eq_true D _ _).mp hDs).tail hDyz)⟩
  have hcomp : ∀ x y : Fin (2 * h),
      Relation.ReflTransGen relR x y → assembleQuad E P3 P5 F x y = true := by
    intro x y hxy
    induction hxy with
    | refl => exact hQ_refl x
    | tail _ hstep ih => exact hQ_step x _ _ ih hstep
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [boolMatTC_eq_true]
  exact ⟨hsound x y, hcomp x y⟩
/-- Base case: for any reflexive `1 × 1` matrix `R`, `boolMatTC R 0 0 = true`. -/
theorem boolMatTC_one (R : Fin 1 → Fin 1 → Bool) :
    ∀ x y : Fin 1, boolMatTC R x y = true := fun x y ↦ by
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  exact (boolMatTC_eq_true R x x).mpr .refl

/-! ### 2. Recurrence Bound for `ω ≥ 2` -/
/-- Closed-form solution to the Fischer–Meyer recursion:
if `f 0 ≤ C0` and `f (d + 1) ≤ 2 * f d + C1 * (2 ^ d : ℝ) ^ ω` with `ω ≥ 2`, then
`f d ≤ (C0 + C1) * (2 ^ d : ℝ) ^ ω` for all `d`. -/
theorem tc_recurrence_bound (ω C0 C1 : ℝ) (hω : 2 ≤ ω) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (f : ℕ → ℝ) (h0 : f 0 ≤ C0)
    (hstep : ∀ d, f (d + 1) ≤ 2 * f d + C1 * ((2 ^ d : ℕ) : ℝ) ^ ω) :
    ∀ d : ℕ, f d ≤ (C0 + C1) * ((2 ^ d : ℕ) : ℝ) ^ ω := by
  intro d
  induction d with
  | zero =>
    simp only [pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
    linarith
  | succ d ih =>
    have hpow_pos : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) ^ ω := by positivity
    have h2ω : (4 : ℝ) ≤ (2 : ℝ) ^ ω := by
      have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h22]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hω
    have hsplit : ((2 ^ (d + 1) : ℕ) : ℝ) ^ ω = (2 : ℝ) ^ ω * ((2 ^ d : ℕ) : ℝ) ^ ω := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    have h1 := hstep d
    have h2 : 2 * f d + C1 * ((2 ^ d : ℕ) : ℝ) ^ ω ≤
        (2 * (C0 + C1) + C1) * ((2 ^ d : ℕ) : ℝ) ^ ω := by
      have := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h3 : (2 * (C0 + C1) + C1) * ((2 ^ d : ℕ) : ℝ) ^ ω ≤
        (C0 + C1) * ((2 : ℝ) ^ ω * ((2 ^ d : ℕ) : ℝ) ^ ω) := by
      have hcoef : 2 * (C0 + C1) + C1 ≤ (C0 + C1) * (2 : ℝ) ^ ω := by nlinarith
      calc (2 * (C0 + C1) + C1) * ((2 ^ d : ℕ) : ℝ) ^ ω
          ≤ ((C0 + C1) * (2 : ℝ) ^ ω) * ((2 ^ d : ℕ) : ℝ) ^ ω :=
            mul_le_mul_of_nonneg_right hcoef hpow_pos
        _ = (C0 + C1) * ((2 : ℝ) ^ ω * ((2 ^ d : ℕ) : ℝ) ^ ω) := by ring
    rw [hsplit]
    linarith

/-! ### 3. Cantor-Pair Bank Address Expressions -/
/-- Exact evaluation of `Nat.pair x b` when `b ≤ x`: `x * x + x + b`. -/
theorem nat_pair_eq_of_ge {x b : ℕ} (h : b ≤ x) : Nat.pair x b = x * x + x + b := by
  rw [Nat.pair]
  have hnot : ¬ (x < b) := by omega
  simp [hnot]
/-- Exact evaluation of `Nat.pair x 0 = x * x + x`. -/
theorem nat_pair_zero (x : ℕ) : Nat.pair x 0 = x * x + x :=
  nat_pair_eq_of_ge (Nat.zero_le x)
/-- `RAMExpr` computing `Nat.pair (regs rBase + slot) 0`. -/
@[expose] def matBankExpr (rBase slot : ℕ) : RAMExpr :=
  let s : RAMExpr := .binOp .add (.reg rBase) (.lit slot)
  .binOp .add (.binOp .mul s s) s
theorem matBankExpr_eq (rBase slot : ℕ) :
    matBankExpr rBase slot =
      (let s : RAMExpr := .binOp .add (.reg rBase) (.lit slot);
       .binOp .add (.binOp .mul s s) s) := rfl

theorem matBankExpr_eval (rBase slot : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (matBankExpr rBase slot).eval inp regs = Nat.pair (regs rBase + slot) 0 := by
  simp [matBankExpr, nat_pair_zero]

/-- `RAMExpr` computing `Nat.pair (regs rSlice) b0` (valid whenever `b0 ≤ regs rSlice`). -/
@[expose] def outPairExpr (rSlice b0 : ℕ) : RAMExpr :=
  .binOp .add (.binOp .add (.binOp .mul (.reg rSlice) (.reg rSlice)) (.reg rSlice)) (.lit b0)

theorem outPairExpr_eval (rSlice b0 : ℕ) (inp : RAMInput) (regs : ℕ → ℕ)
    (hle : b0 ≤ regs rSlice) :
    (outPairExpr rSlice b0).eval inp regs = Nat.pair (regs rSlice) b0 := by
  simp [outPairExpr, nat_pair_eq_of_ge hle]

/-! ### 4. Word-RAM Matrix Subroutines -/

/-- Copy quadrant `(rRowOff, rColOff)` of size `h × h` from an `m × m` matrix in bank `rSrcB`
into `h × h` bank `rDstB`. Uses scratch registers `rI, rJ, rVal`. -/
@[expose] def extractQuadProg (rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal : ℕ) : RAMProg :=
  .forRange rI (.reg rH)
    (.forRange rJ (.reg rH)
      (RAMProg.seqList
        [ .load rVal (.reg rSrcB)
            (.binOp .add
              (.binOp .mul (.binOp .add (.reg rRowOff) (.reg rI)) (.reg rM))
              (.binOp .add (.reg rColOff) (.reg rJ)))
        , .store (.reg rDstB)
            (.binOp .add (.binOp .mul (.reg rI) (.reg rH)) (.reg rJ))
            (.reg rVal)
        ]))

theorem extractQuadProg_spec (rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal : ℕ)
    (hdisj : [rSrcB, rDstB, rM, rH, rRowOff, rColOff, rI, rJ, rVal].Nodup)
    (inp : RAMInput) (st : RAMState)
    (srcB dstB m h rOff cOff : ℕ)
    (hsrc : st.regs rSrcB = srcB) (hdst : st.regs rDstB = dstB)
    (hm : st.regs rM = m) (hh : st.regs rH = h)
    (hro : st.regs rRowOff = rOff) (hco : st.regs rColOff = cOff)
    (hneB : srcB ≠ dstB)
    (hrm : rOff + h ≤ m) (hcm : cOff + h ≤ m)
    (hval_le : ∀ a < m * m, st.mem srcB a ≤ 1) :
    let (st', steps, maxW) :=
      (extractQuadProg rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal).exec inp st
    (∀ r, r ≠ rI → r ≠ rJ → r ≠ rVal → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ dstB → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a, h * h ≤ a → st'.mem dstB a = st.mem dstB a) ∧
    (∀ i < h, ∀ j < h, st'.mem dstB (i * h + j) = st.mem srcB ((rOff + i) * m + (cOff + j))) ∧
    steps ≤ 16 * h * h + 4 * h + 2 ∧
    maxW ≤ max (max srcB dstB) (max (m * m + 1) (max m (max h 2))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hdisj
  rcases hdisj with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  set B := max (max srcB dstB) (max (m * m + 1) (max m (max h 2)))
  let inner : RAMProg := RAMProg.seqList
    [ .load rVal (.reg rSrcB)
        (.binOp .add
          (.binOp .mul (.binOp .add (.reg rRowOff) (.reg rI)) (.reg rM))
          (.binOp .add (.reg rColOff) (.reg rJ)))
    , .store (.reg rDstB)
        (.binOp .add (.binOp .mul (.reg rI) (.reg rH)) (.reg rJ))
        (.reg rVal)
    ]
  let outer : RAMProg := .forRange rJ (.reg rH) inner
  let OutInv (iLim : ℕ) (s : RAMState) : Prop :=
    (∀ r, r ≠ rI → r ≠ rJ → r ≠ rVal → s.regs r = st.regs r) ∧
    (∀ b, b ≠ dstB → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ a, h * h ≤ a → s.mem dstB a = st.mem dstB a) ∧
    (∀ i < iLim, ∀ j < h, s.mem dstB (i * h + j) = st.mem srcB ((rOff + i) * m + (cOff + j)))
  have hOut := RAMProg.execFor_inv rI (outer.exec inp) h OutInv (fun _ ↦ 15 * h + 2) B
    (fun i hi s0 hs0 ↦ by
      rcases hs0 with ⟨hreg0, hoth0, hge0, hdone0⟩
      let InInv (jLim : ℕ) (s : RAMState) : Prop :=
        s.regs rI = i ∧
        (∀ r, r ≠ rI → r ≠ rJ → r ≠ rVal → s.regs r = st.regs r) ∧
        (∀ b, b ≠ dstB → ∀ a, s.mem b a = st.mem b a) ∧
        (∀ a, h * h ≤ a → s.mem dstB a = st.mem dstB a) ∧
        (∀ i' < i, ∀ j < h, s.mem dstB (i' * h + j) = st.mem srcB ((rOff + i') * m + (cOff + j))) ∧
        (∀ j < jLim, s.mem dstB (i * h + j) = st.mem srcB ((rOff + i) * m + (cOff + j)))
      have hIn := RAMProg.execFor_inv rJ (inner.exec inp) h InInv (fun _ ↦ 14) B
        (fun j hj s1 hs1 ↦ by
          rcases hs1 with ⟨hrI1, hreg1, hoth1, hge1, hprev1, hcur1⟩
          have hrSrc : s1.regs rSrcB = srcB :=
            (hreg1 rSrcB h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2).trans hsrc
          have hrDst : s1.regs rDstB = dstB :=
            (hreg1 rDstB h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2).trans hdst
          have hrM : s1.regs rM = m :=
            (hreg1 rM h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2).trans hm
          have hrH : s1.regs rH = h :=
            (hreg1 rH h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2).trans hh
          have hrRO : s1.regs rRowOff = rOff :=
            (hreg1 rRowOff h5.2.1 h5.2.2.1 h5.2.2.2).trans hro
          have hrCO : s1.regs rColOff = cOff :=
            (hreg1 rColOff h6.1 h6.2.1 h6.2.2).trans hco
          have hsrcIdx : (rOff + i) * m + (cOff + j) < m * m := by
            calc (rOff + i) * m + (cOff + j) < (rOff + i) * m + m := by omega
              _ = (rOff + i + 1) * m := by ring
              _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
          have hdstIdx : i * h + j < h * h := by
            calc i * h + j < i * h + h := by omega
              _ = (i + 1) * h := by ring
              _ ≤ h * h := Nat.mul_le_mul_right h hi
          have hh_le_m : h ≤ m := by omega
          have hhh_le_mm : h * h ≤ m * m := Nat.mul_le_mul hh_le_m hh_le_m
          have hval1 : st.mem srcB ((rOff + i) * m + (cOff + j)) ≤ 1 := hval_le _ hsrcIdx
          have hmul1 : (rOff + i) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          have hmul2 : i * h ≤ h * h := Nat.mul_le_mul_right h hi.le
          dsimp [-ne_eq, inner, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ h1.2.2.2.2.2.2.1,
            RAMState.setReg_regs_ne _ h5.2.2.1,
            RAMState.setReg_regs_ne _ h7.1,
            RAMState.setReg_regs_ne _ h3.2.2.2.2.1,
            RAMState.setReg_regs_ne _ h6.2.1,
            RAMState.setReg_regs_ne _ h2.2.2.2.2.2.1,
            RAMState.setReg_regs_ne _ h2.2.2.2.2.2.2,
            RAMState.setReg_regs_ne _ h7.2,
            RAMState.setReg_regs_ne _ h4.2.2.2.1,
            RAMState.setReg_regs_ne _ h4.2.2.2.2,
            RAMState.setReg_regs_ne _ h8,
            hrSrc, hrDst, hrM, hrH, hrRO, hrCO, hrI1, hoth1 srcB hneB]
          refine ⟨⟨by simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ h7.2,
              RAMState.setReg_regs_ne _ h7.1, hrI1],
            fun r hr1 hr2 hr3 ↦ by
              simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ hr3,
                RAMState.setReg_regs_ne _ hr2, hreg1 r hr1 hr2 hr3],
            fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth1 b hb a],
            fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ i * h + j by omega, hge1 a ha],
            fun i' hi' j' hj' ↦ by
              have hne : i' * h + j' ≠ i * h + j := by
                have : i' * h + j' < i * h := by
                  calc i' * h + j' < i' * h + h := by omega
                    _ = (i' + 1) * h := by ring
                    _ ≤ i * h := Nat.mul_le_mul_right h hi'
                omega
              simp [RAMState.setMem_eq, hne, hprev1 i' hi' j' hj'],
            fun j' hj' ↦ by
              by_cases hjj : j' = j
              · subst hjj; simp [RAMState.setMem_eq]
              · simp [RAMState.setMem_eq, hjj, hcur1 j' (by omega)]⟩,
            by omega, by repeat first | apply max_le | omega⟩)
        (s0.setReg rI i)
        ⟨by simp,
         fun r hr1 hr2 hr3 ↦ by rw [RAMState.setReg_regs_ne _ hr1]; exact hreg0 r hr1 hr2 hr3,
         hoth0, hge0, hdone0, fun _ hj ↦ by omega⟩
      rcases hpIn : RAMProg.execFor rJ (inner.exec inp) h 0 (s0.setReg rI i) with ⟨st1, s1, m1⟩
      rw [hpIn] at hIn; dsimp only at hIn
      rcases hIn with ⟨⟨_, hreg1, hoth1, hge1, hprev1, hcur1⟩, hs1, hm1⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs1
      have hrH0 : (s0.setReg rI i).regs rH = h := by
        rw [RAMState.setReg_regs_ne _ h4.2.2.1]
        exact (hreg0 rH h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2).trans hh
      dsimp [-ne_eq, outer, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hrH0, hpIn]; dsimp only
      refine ⟨⟨hreg1, hoth1, hge1, fun i' hi' j hj ↦ ?_⟩, by omega,
        max_le (by omega) (hm1.trans (max_le (by omega) le_rfl))⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · exact hprev1 i' hlt j hj
      · subst heq; exact hcur1 j hj)
    st ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ hi ↦ by omega⟩
  rcases hpO : RAMProg.execFor rI (outer.exec inp) h 0 st with ⟨stF, sO, mO⟩
  rw [hpO] at hOut; dsimp only at hOut
  rcases hOut with ⟨⟨hregF, hothF, hgeF, hdoneF⟩, hsO, hmO⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsO
  have hex : (extractQuadProg rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal).exec inp st =
      (stF, 1 + 0 + sO, max h mO) := by
    change (RAMProg.forRange rI (.reg rH) outer).exec inp st = _
    rw [RAMProg.exec_forRange]
    dsimp [-ne_eq]
    rw [hh, hpO]
  rw [hex]; dsimp only
  refine ⟨hregF, hothF, hgeF, hdoneF, ?_, max_le (by omega) (hmO.trans (max_le (by omega) le_rfl))⟩
  have h1 : h * (15 * h + 2) = 15 * h * h + 2 * h := by ring
  nlinarith

/-- Write an `h × h` matrix from bank `rSrcB` into quadrant `(rRowOff, rColOff)` of the `m × m`
matrix in bank `rDstB`. Uses scratch registers `rI, rJ, rVal`. -/
@[expose] def writeQuadProg (rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal : ℕ) : RAMProg :=
  .forRange rI (.reg rH)
    (.forRange rJ (.reg rH)
      (RAMProg.seqList
        [ .load rVal (.reg rSrcB)
            (.binOp .add (.binOp .mul (.reg rI) (.reg rH)) (.reg rJ))
        , .store (.reg rDstB)
            (.binOp .add
              (.binOp .mul (.binOp .add (.reg rRowOff) (.reg rI)) (.reg rM))
              (.binOp .add (.reg rColOff) (.reg rJ)))
            (.reg rVal)
        ]))

theorem writeQuadProg_spec (rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal : ℕ)
    (hdisj : [rSrcB, rDstB, rM, rH, rRowOff, rColOff, rI, rJ, rVal].Nodup)
    (inp : RAMInput) (st : RAMState) (srcB dstB m h rOff cOff : ℕ)
    (hsrc : st.regs rSrcB = srcB) (hdst : st.regs rDstB = dstB)
    (hm : st.regs rM = m) (hh : st.regs rH = h)
    (hro : st.regs rRowOff = rOff) (hco : st.regs rColOff = cOff)
    (hneB : srcB ≠ dstB) (hrm : rOff + h ≤ m) (hcm : cOff + h ≤ m)
    (hval_le : ∀ a < h * h, st.mem srcB a ≤ 1) :
    let (st', steps, maxW) :=
      (writeQuadProg rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal).exec inp st
    (∀ r, r ≠ rI → r ≠ rJ → r ≠ rVal → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ dstB → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ i < h, ∀ j < h, st'.mem dstB ((rOff + i) * m + (cOff + j)) = st.mem srcB (i * h + j)) ∧
    (∀ a, (∀ i < h, ∀ j < h, a ≠ (rOff + i) * m + (cOff + j)) →
      st'.mem dstB a = st.mem dstB a) ∧
    steps ≤ 16 * h * h + 4 * h + 2 ∧
    maxW ≤ max (max srcB dstB) (max (m * m + 1) (max m (max h 2))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hdisj
  rcases hdisj with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  set B := max (max srcB dstB) (max (m * m + 1) (max m (max h 2)))
  let inner : RAMProg := RAMProg.seqList
    [ .load rVal (.reg rSrcB)
        (.binOp .add (.binOp .mul (.reg rI) (.reg rH)) (.reg rJ))
    , .store (.reg rDstB)
        (.binOp .add
          (.binOp .mul (.binOp .add (.reg rRowOff) (.reg rI)) (.reg rM))
          (.binOp .add (.reg rColOff) (.reg rJ)))
        (.reg rVal)
    ]
  let outer : RAMProg := .forRange rJ (.reg rH) inner
  let OutInv (iLim : ℕ) (s : RAMState) : Prop :=
    (∀ r, r ≠ rI → r ≠ rJ → r ≠ rVal → s.regs r = st.regs r) ∧
    (∀ b, b ≠ dstB → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ i < iLim, ∀ j < h, s.mem dstB ((rOff + i) * m + (cOff + j)) = st.mem srcB (i * h + j)) ∧
    (∀ a, (∀ i < iLim, ∀ j < h, a ≠ (rOff + i) * m + (cOff + j)) →
      s.mem dstB a = st.mem dstB a)
  have hcell_inj : ∀ i₁ j₁ i₂ j₂, j₁ < h → j₂ < h →
      (rOff + i₁) * m + (cOff + j₁) = (rOff + i₂) * m + (cOff + j₂) → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ hj₁ hj₂ heq
    have hmpos : 0 < m := by omega
    have hc1 : cOff + j₁ < m := by omega
    have hc2 : cOff + j₂ < m := by omega
    have hd1 : ((rOff + i₁) * m + (cOff + j₁)) / m = rOff + i₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt hc1, Nat.zero_add]
    have hd2 : ((rOff + i₂) * m + (cOff + j₂)) / m = rOff + i₂ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt hc2, Nat.zero_add]
    have hdiv : rOff + i₁ = rOff + i₂ := by rw [← hd1, ← hd2, heq]
    have hi : i₁ = i₂ := by omega
    subst hi
    omega
  have hOut := RAMProg.execFor_inv rI (outer.exec inp) h OutInv (fun _ ↦ 15 * h + 2) B
    (fun i hi s0 hs0 ↦ by
      rcases hs0 with ⟨hreg0, hoth0, hdone0, hkeep0⟩
      let InInv (jLim : ℕ) (s : RAMState) : Prop :=
        s.regs rI = i ∧
        (∀ r, r ≠ rI → r ≠ rJ → r ≠ rVal → s.regs r = st.regs r) ∧
        (∀ b, b ≠ dstB → ∀ a, s.mem b a = st.mem b a) ∧
        (∀ i' < i, ∀ j < h,
          s.mem dstB ((rOff + i') * m + (cOff + j)) = st.mem srcB (i' * h + j)) ∧
        (∀ j < jLim, s.mem dstB ((rOff + i) * m + (cOff + j)) = st.mem srcB (i * h + j)) ∧
        (∀ a, (∀ i' < i, ∀ j < h, a ≠ (rOff + i') * m + (cOff + j)) →
          (∀ j < jLim, a ≠ (rOff + i) * m + (cOff + j)) → s.mem dstB a = st.mem dstB a)
      have hIn := RAMProg.execFor_inv rJ (inner.exec inp) h InInv (fun _ ↦ 14) B
        (fun j hj s1 hs1 ↦ by
          rcases hs1 with ⟨hrI1, hreg1, hoth1, hprev1, hcur1, hkeep1⟩
          have hrSrc : s1.regs rSrcB = srcB :=
            (hreg1 rSrcB h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2).trans hsrc
          have hrDst : s1.regs rDstB = dstB :=
            (hreg1 rDstB h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2).trans hdst
          have hrM : s1.regs rM = m :=
            (hreg1 rM h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2).trans hm
          have hrH : s1.regs rH = h :=
            (hreg1 rH h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2).trans hh
          have hrRO : s1.regs rRowOff = rOff :=
            (hreg1 rRowOff h5.2.1 h5.2.2.1 h5.2.2.2).trans hro
          have hrCO : s1.regs rColOff = cOff :=
            (hreg1 rColOff h6.1 h6.2.1 h6.2.2).trans hco
          have hdstIdx : (rOff + i) * m + (cOff + j) < m * m := by
            calc (rOff + i) * m + (cOff + j) < (rOff + i) * m + m := by omega
              _ = (rOff + i + 1) * m := by ring
              _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
          have hsrcIdx : i * h + j < h * h := by
            calc i * h + j < i * h + h := by omega
              _ = (i + 1) * h := by ring
              _ ≤ h * h := Nat.mul_le_mul_right h hi
          have hh_le_m : h ≤ m := by omega
          have hhh_le_mm : h * h ≤ m * m := Nat.mul_le_mul hh_le_m hh_le_m
          have hval1 : st.mem srcB (i * h + j) ≤ 1 := hval_le _ hsrcIdx
          have hmul1 : (rOff + i) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          have hmul2 : i * h ≤ h * h := Nat.mul_le_mul_right h hi.le
          dsimp [-ne_eq, inner, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ h1.2.2.2.2.2.2.1,
            RAMState.setReg_regs_ne _ h5.2.2.1,
            RAMState.setReg_regs_ne _ h5.2.2.2,
            RAMState.setReg_regs_ne _ h7.1,
            RAMState.setReg_regs_ne _ h3.2.2.2.2.1,
            RAMState.setReg_regs_ne _ h3.2.2.2.2.2,
            RAMState.setReg_regs_ne _ h6.2.1,
            RAMState.setReg_regs_ne _ h6.2.2,
            RAMState.setReg_regs_ne _ h2.2.2.2.2.2.1,
            RAMState.setReg_regs_ne _ h2.2.2.2.2.2.2,
            RAMState.setReg_regs_ne _ h7.2,
            RAMState.setReg_regs_ne _ h4.2.2.2.1,
            RAMState.setReg_regs_ne _ h8,
            hrSrc, hrDst, hrM, hrH, hrRO, hrCO, hrI1, hoth1 srcB hneB]
          refine ⟨⟨by simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ h7.2,
              RAMState.setReg_regs_ne _ h7.1, hrI1],
            fun r hr1 hr2 hr3 ↦ by
              simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ hr3,
                RAMState.setReg_regs_ne _ hr2, hreg1 r hr1 hr2 hr3],
            fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth1 b hb a],
            fun i' hi' j' hj' ↦ by
              have hne : (rOff + i') * m + (cOff + j') ≠ (rOff + i) * m + (cOff + j) := fun heq ↦ by
                have := hcell_inj i' j' i j hj' hj heq; omega
              simp [RAMState.setMem_eq, hne, hprev1 i' hi' j' hj'],
            fun j' hj' ↦ by
              by_cases hjj : j' = j
              · subst hjj; simp [RAMState.setMem_eq]
              · simp [RAMState.setMem_eq, hjj, hcur1 j' (by omega)],
            fun a hpa hca ↦ by
              have hne : a ≠ (rOff + i) * m + (cOff + j) := hca j (by omega)
              simp [RAMState.setMem_eq, hne, hkeep1 a hpa (fun j' hj' ↦ hca j' (by omega))]⟩,
            by omega, by repeat first | apply max_le | omega⟩)
        (s0.setReg rI i)
        ⟨by simp,
         fun r hr1 hr2 hr3 ↦ by rw [RAMState.setReg_regs_ne _ hr1]; exact hreg0 r hr1 hr2 hr3,
         hoth0, hdone0, fun _ hj ↦ by omega, fun a hpa _ ↦ hkeep0 a hpa⟩
      rcases hpIn : RAMProg.execFor rJ (inner.exec inp) h 0 (s0.setReg rI i) with ⟨st1, s1, m1⟩
      rw [hpIn] at hIn; dsimp only at hIn
      rcases hIn with ⟨⟨_, hreg1, hoth1, hprev1, hcur1, hkeep1⟩, hs1, hm1⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs1
      have hrH0 : (s0.setReg rI i).regs rH = h := by
        rw [RAMState.setReg_regs_ne _ h4.2.2.1]
        exact (hreg0 rH h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2).trans hh
      dsimp [-ne_eq, outer, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hrH0, hpIn]; dsimp only
      refine ⟨⟨hreg1, hoth1, fun i' hi' j hj ↦ ?_, fun a ha ↦ ?_⟩, by omega,
        max_le (by omega) (hm1.trans (max_le (by omega) le_rfl))⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · exact hprev1 i' hlt j hj
        · subst heq; exact hcur1 j hj
      · exact hkeep1 a (fun i' hi' j hj ↦ ha i' (by omega) j hj) (fun j hj ↦ ha i (by omega) j hj))
    st ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ hi ↦ by omega, fun _ _ ↦ rfl⟩
  rcases hpO : RAMProg.execFor rI (outer.exec inp) h 0 st with ⟨stF, sO, mO⟩
  rw [hpO] at hOut; dsimp only at hOut
  rcases hOut with ⟨⟨hregF, hothF, hdoneF, hkeepF⟩, hsO, hmO⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsO
  have hex : (writeQuadProg rSrcB rDstB rM rH rRowOff rColOff rI rJ rVal).exec inp st =
      (stF, 1 + 0 + sO, max h mO) := by
    change (RAMProg.forRange rI (.reg rH) outer).exec inp st = _
    rw [RAMProg.exec_forRange]
    dsimp [-ne_eq]
    rw [hh, hpO]
  rw [hex]; dsimp only
  refine ⟨hregF, hothF, hdoneF, hkeepF, ?_,
    max_le (by omega) (hmO.trans (max_le (by omega) le_rfl))⟩
  have h1 : h * (15 * h + 2) = 15 * h * h + 2 * h := by ring
  nlinarith

/-- Pointwise Boolean matrix OR of length `hh` from banks `rA, rB` into bank `rDst`. -/
@[expose] def orMatProg (rA rB rDst rHH rIdx rV1 rV2 : ℕ) : RAMProg :=
  .forRange rIdx (.reg rHH)
    (RAMProg.seqList
      [ .load rV1 (.reg rA) (.reg rIdx)
      , .load rV2 (.reg rB) (.reg rIdx)
      , .store (.reg rDst) (.reg rIdx)
          (.binOp .lt (.lit 0) (.binOp .add (.reg rV1) (.reg rV2)))
      ])

theorem orMatProg_spec (rA rB rDst rHH rIdx rV1 rV2 : ℕ)
    (hdisj : [rA, rB, rDst, rHH, rIdx, rV1, rV2].Nodup)
    (inp : RAMInput) (st : RAMState) (bA bB bDst hh : ℕ)
    (hA : st.regs rA = bA) (hB : st.regs rB = bB)
    (hDst : st.regs rDst = bDst) (hHH : st.regs rHH = hh)
    (hneA : bA ≠ bDst) (hneB : bB ≠ bDst)
    (hvalA : ∀ a < hh, st.mem bA a ≤ 1) (hvalB : ∀ a < hh, st.mem bB a ≤ 1) :
    let (st', steps, maxW) := (orMatProg rA rB rDst rHH rIdx rV1 rV2).exec inp st
    (∀ r, r ≠ rIdx → r ≠ rV1 → r ≠ rV2 → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ bDst → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a, hh ≤ a → st'.mem bDst a = st.mem bDst a) ∧
    (∀ a < hh, st'.mem bDst a = if st.mem bA a ≠ 0 ∨ st.mem bB a ≠ 0 then 1 else 0) ∧
    steps ≤ 12 * hh + 2 ∧
    maxW ≤ max (max bA (max bB bDst)) (max hh 2) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hdisj
  rcases hdisj with ⟨h1, h2, h3, h4, h5, h6⟩
  set B := max (max bA (max bB bDst)) (max hh 2)
  let body : RAMProg := RAMProg.seqList
    [ .load rV1 (.reg rA) (.reg rIdx)
    , .load rV2 (.reg rB) (.reg rIdx)
    , .store (.reg rDst) (.reg rIdx)
        (.binOp .lt (.lit 0) (.binOp .add (.reg rV1) (.reg rV2)))
    ]
  let Inv (k : ℕ) (s : RAMState) : Prop :=
    (∀ r, r ≠ rIdx → r ≠ rV1 → r ≠ rV2 → s.regs r = st.regs r) ∧
    (∀ b, b ≠ bDst → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ a, hh ≤ a → s.mem bDst a = st.mem bDst a) ∧
    (∀ a < k, s.mem bDst a = if st.mem bA a ≠ 0 ∨ st.mem bB a ≠ 0 then 1 else 0)
  have hLoop := RAMProg.execFor_inv rIdx (body.exec inp) hh Inv (fun _ ↦ 11) B
    (fun k hk s hs ↦ by
      rcases hs with ⟨hreg, hoth, hge, hdone⟩
      have hrA : s.regs rA = bA := (hreg rA h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2).trans hA
      have hrB : s.regs rB = bB := (hreg rB h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2).trans hB
      have hrDst : s.regs rDst = bDst := (hreg rDst h3.2.1 h3.2.2.1 h3.2.2.2).trans hDst
      have hvA := hvalA k hk
      have hvB := hvalB k hk
      dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ h1.2.2.2.1,
        RAMState.setReg_regs_ne _ h2.2.2.1,
        RAMState.setReg_regs_ne _ h2.2.2.2.1,
        RAMState.setReg_regs_ne _ h3.2.1,
        RAMState.setReg_regs_ne _ h3.2.2.1,
        RAMState.setReg_regs_ne _ h3.2.2.2,
        RAMState.setReg_regs_ne _ h5.1,
        RAMState.setReg_regs_ne _ h5.2,
        RAMState.setReg_regs_ne _ h6,
        hrA, hrB, hrDst, hoth bA hneA, hoth bB hneB]
      have hcond : (if 0 < st.mem bA k + st.mem bB k then 1 else 0) =
          if st.mem bA k ≠ 0 ∨ st.mem bB k ≠ 0 then 1 else 0 := by
        split_ifs <;> omega
      refine ⟨⟨fun r hr1 hr2 hr3 ↦ by
          simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ hr3,
            RAMState.setReg_regs_ne _ hr2, RAMState.setReg_regs_ne _ hr1, hreg r hr1 hr2 hr3],
        fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a],
        fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ k by omega, hge a ha],
        fun a ha ↦ by
          by_cases hak : a = k
          · subst hak; simp only [RAMState.setMem_eq, and_self, ↓reduceIte, hcond]
          · simp [RAMState.setMem_eq, hak, hdone a (by omega)]⟩,
        by omega, by split_ifs <;> repeat first | apply max_le | omega⟩)
    st ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ by omega⟩
  rcases hpL : RAMProg.execFor rIdx (body.exec inp) hh 0 st with ⟨stF, sL, mL⟩
  rw [hpL] at hLoop; dsimp only at hLoop
  rcases hLoop with ⟨⟨hregF, hothF, hgeF, hdoneF⟩, hsL, hmL⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsL
  dsimp only [orMatProg, RAMProg.exec_forRange, RAMExpr.eval_reg, RAMExpr.ops_reg,
    RAMExpr.maxVal_reg]
  rw [hHH, hpL]; dsimp only
  exact ⟨hregF, hothF, hgeF, hdoneF, by omega,
    max_le (by omega) (hmL.trans (max_le (by omega) le_rfl))⟩

/-! ### 5. Black-Box Embedded BMM Call Subroutine (`callBMMProg`) -/

/-- Length-register map for embedded `BMM` calls: `b=0 ↦ r20 (1)`, `b=1 ↦ r21 (h²)`,
`b=2 ↦ r22 (h²)`, `b≥3 ↦ r23 (0)`. -/
@[expose] def bmmLenReg (b : ℕ) : ℕ :=
  if b = 0 then 20 else if b = 1 then 21 else if b = 2 then 22 else 23

/-- Input-bank register map for embedded `BMM` calls: `b=0 ↦ r24 (bank 13)`,
`b=1 ↦ r25 (bank 20)`, `b=2 ↦ r26 (bank 21)`, `b≥3 ↦ r27 (bank 22, zero)`. -/
@[expose] def bmmInBankReg (b : ℕ) : ℕ :=
  if b = 0 then 24 else if b = 1 then 25 else if b = 2 then 26 else 27

/-- Copy `hh` cells from bank `rSrc` into bank `rDst`, normalizing each cell to `{0, 1}`. -/
@[expose] def normCopyProg (rSrc rDst rHH rIdx rVal : ℕ) : RAMProg :=
  .forRange rIdx (.reg rHH)
    (RAMProg.seqList
      [ .load rVal (.reg rSrc) (.reg rIdx)
      , .store (.reg rDst) (.reg rIdx) (.binOp .lt (.lit 0) (.reg rVal))
      ])

theorem normCopyProg_spec (rSrc rDst rHH rIdx rVal : ℕ)
    (hdisj : rSrc ≠ rIdx ∧ rSrc ≠ rVal ∧ rDst ≠ rIdx ∧ rDst ≠ rVal ∧ rIdx ≠ rVal)
    (inp : RAMInput) (st : RAMState) (bSrc bDst hh Mval : ℕ)
    (hSrc : st.regs rSrc = bSrc) (hDst : st.regs rDst = bDst) (hHH : st.regs rHH = hh)
    (hne : bSrc ≠ bDst) (hval : ∀ a < hh, st.mem bSrc a ≤ Mval) :
    let (st', steps, maxW) := (normCopyProg rSrc rDst rHH rIdx rVal).exec inp st
    (∀ r, r ≠ rIdx → r ≠ rVal → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ bDst → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a, hh ≤ a → st'.mem bDst a = st.mem bDst a) ∧
    (∀ a < hh, st'.mem bDst a = if st.mem bSrc a ≠ 0 then 1 else 0) ∧
    steps ≤ 9 * hh + 2 ∧
    maxW ≤ max (max bSrc bDst) (max hh (max Mval 2)) := by
  rcases hdisj with ⟨hsI, hsV, hdI, hdV, hIV⟩
  set B := max (max bSrc bDst) (max hh (max Mval 2))
  let body : RAMProg := RAMProg.seqList
    [ .load rVal (.reg rSrc) (.reg rIdx)
    , .store (.reg rDst) (.reg rIdx) (.binOp .lt (.lit 0) (.reg rVal))
    ]
  let Inv (k : ℕ) (s : RAMState) : Prop :=
    (∀ r, r ≠ rIdx → r ≠ rVal → s.regs r = st.regs r) ∧
    (∀ b, b ≠ bDst → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ a, hh ≤ a → s.mem bDst a = st.mem bDst a) ∧
    (∀ a < k, s.mem bDst a = if st.mem bSrc a ≠ 0 then 1 else 0)
  have hLoop := RAMProg.execFor_inv rIdx (body.exec inp) hh Inv (fun _ ↦ 8) B
    (fun k hk s hs ↦ by
      rcases hs with ⟨hreg, hoth, hge, hdone⟩
      have hrSrc : s.regs rSrc = bSrc := (hreg rSrc hsI hsV).trans hSrc
      have hrDst : s.regs rDst = bDst := (hreg rDst hdI hdV).trans hDst
      have hv := hval k hk
      dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ hsI,
        RAMState.setReg_regs_ne _ hdI,
        RAMState.setReg_regs_ne _ hdV,
        RAMState.setReg_regs_ne _ hIV,
        hrSrc, hrDst, hoth bSrc hne]
      have hcond : (if 0 < st.mem bSrc k then 1 else 0) =
          if st.mem bSrc k ≠ 0 then 1 else 0 := by split_ifs <;> omega
      refine ⟨⟨fun r hr1 hr2 ↦ by
          simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ hr2,
            RAMState.setReg_regs_ne _ hr1, hreg r hr1 hr2],
        fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a],
        fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ k by omega, hge a ha],
        fun a ha ↦ by
          by_cases hak : a = k
          · subst hak; simp [RAMState.setMem_eq, hcond]
          · simp [RAMState.setMem_eq, hak, hdone a (by omega)]⟩,
        by omega, by split_ifs <;> repeat first | apply max_le | omega⟩)
    st ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ by omega⟩
  rcases hpL : RAMProg.execFor rIdx (body.exec inp) hh 0 st with ⟨stF, sL, mL⟩
  rw [hpL] at hLoop; dsimp only at hLoop
  rcases hLoop with ⟨⟨hregF, hothF, hgeF, hdoneF⟩, hsL, hmL⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsL
  dsimp only [normCopyProg, RAMProg.exec_forRange, RAMExpr.eval_reg, RAMExpr.ops_reg,
    RAMExpr.maxVal_reg]
  rw [hHH, hpL]; dsimp only
  exact ⟨hregF, hothF, hgeF, hdoneF, by omega,
    max_le (by omega) (hmL.trans (max_le (by omega) le_rfl))⟩

/-- Zero `hh` cells of constant bank `bDst`. -/
@[expose] def zeroBankProg (bDst rHH rIdx : ℕ) : RAMProg :=
  .forRange rIdx (.reg rHH) (.store (.lit bDst) (.reg rIdx) (.lit 0))

theorem zeroBankProg_spec (bDst rHH rIdx : ℕ)
    (inp : RAMInput) (st : RAMState) (hh : ℕ) (hHH : st.regs rHH = hh) :
    let (st', steps, maxW) := (zeroBankProg bDst rHH rIdx).exec inp st
    (∀ r, r ≠ rIdx → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ bDst → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a < hh, st'.mem bDst a = 0) ∧
    (∀ a, hh ≤ a → st'.mem bDst a = st.mem bDst a) ∧
    steps ≤ 5 * hh + 2 ∧
    maxW ≤ max bDst (max hh 2) := by
  set B := max bDst (max hh 2)
  let body : RAMProg := .store (.lit bDst) (.reg rIdx) (.lit 0)
  let Inv (k : ℕ) (s : RAMState) : Prop :=
    (∀ r, r ≠ rIdx → s.regs r = st.regs r) ∧
    (∀ b, b ≠ bDst → ∀ a, s.mem b a = st.mem b a) ∧
    (∀ a < k, s.mem bDst a = 0) ∧
    (∀ a, hh ≤ a → s.mem bDst a = st.mem bDst a)
  have hLoop := RAMProg.execFor_inv rIdx (body.exec inp) hh Inv (fun _ ↦ 4) B
    (fun k hk s hs ↦ by
      rcases hs with ⟨hreg, hoth, hz, hge⟩
      dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self]
      refine ⟨⟨fun r hr ↦ by simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ hr, hreg r hr],
        fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a],
        fun a ha ↦ by
          by_cases hak : a = k
          · subst hak; simp [RAMState.setMem_eq]
          · simp [RAMState.setMem_eq, hak, hz a (by omega)],
        fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ k by omega, hge a ha]⟩,
        by omega, by repeat first | apply max_le | omega⟩)
    st ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
  rcases hpL : RAMProg.execFor rIdx (body.exec inp) hh 0 st with ⟨stF, sL, mL⟩
  rw [hpL] at hLoop; dsimp only at hLoop
  rcases hLoop with ⟨⟨hregF, hothF, hzF, hgeF⟩, hsL, hmL⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsL
  have hex : (zeroBankProg bDst rHH rIdx).exec inp st = (stF, 1 + 0 + sL, max hh mL) := by
    change (RAMProg.forRange rIdx (.reg rHH) body).exec inp st = _
    rw [RAMProg.exec_forRange]
    dsimp [-ne_eq]
    rw [hHH, hpL]
  rw [hex]; dsimp only
  exact ⟨hregF, hothF, hzF, hgeF, by omega,
    max_le (by omega) (hmL.trans (max_le (by omega) le_rfl))⟩

/-- Invoke black-box `BMM` machine `M` on two `h × h` Boolean matrices stored in banks `rSrcA` and
`rSrcB` (with `rH = h`, `rHH = h * h`, `rBase = B0 + 16 * id`), writing the `0/1` Boolean product
into bank `rDst`, using fresh slice `rBase + slot` and temporary banks `13, 20, 21`.
Uses metadata/scratch registers `20..31` and embedded registers `≥ 40`, preserving all registers
`< 20` and restoring banks `20, 21` to all-zero. -/
@[expose] def callBMMProg (M : WordRAM) (rH rHH rSrcA rSrcB rDst rBase slot : ℕ) : RAMProg :=
  RAMProg.seqList
    [ .assign 20 (.lit 1)
    , .assign 21 (.reg rHH)
    , .assign 22 (.reg rHH)
    , .assign 23 (.lit 0)
    , .assign 24 (.lit 13)
    , .assign 25 (.lit 20)
    , .assign 26 (.lit 21)
    , .assign 27 (.lit 22)
    , .assign 28 (.binOp .add (.reg rBase) (.lit slot))
    , .store (.lit 13) (.lit 0) (.reg rH)
    , normCopyProg rSrcA 25 rHH 29 30
    , normCopyProg rSrcB 26 rHH 29 30
    , RAMProg.resetRegs 40 M.prog.regBound
    , M.prog.embedSub 40 (.reg 28) bmmLenReg (fun b ↦ .reg (bmmInBankReg b))
    , .assign 31 (outPairExpr 28 (M.outBank 0))
    , normCopyProg 31 rDst rHH 29 30
    , zeroBankProg 20 rHH 29
    , zeroBankProg 21 rHH 29
    ]

private theorem outPairExpr_maxVal_le (r k : ℕ) (inp : RAMInput) (regs : ℕ → ℕ)
    (hk : k ≤ regs r) :
    (outPairExpr r k).maxVal inp regs ≤ Nat.pair (regs r) k := by
  calc (outPairExpr r k).maxVal inp regs
      ≤ regs r * regs r + regs r + k := by
        dsimp [-ne_eq, outPairExpr]
        have hsq : regs r ≤ regs r * regs r := Nat.le_mul_self (regs r)
        repeat first | apply max_le | omega
    _ = Nat.pair (regs r) k := (nat_pair_eq_of_ge hk).symm

private theorem callBMMProg_peel_prefix (rH rHH rBase slot : ℕ)
    (hrH : rH < 20) (hrHH : rHH < 20) (hrBase : rBase < 20)
    (tail : RAMProg) (inp : RAMInput) (st : RAMState) (h base : ℕ)
    (hH : st.regs rH = h) (hHH : st.regs rHH = h * h) (hBase : st.regs rBase = base) :
    ∃ (st1 : RAMState) (m0 : ℕ),
      (RAMProg.seq (.assign 20 (.lit 1)) (RAMProg.seq (.assign 21 (.reg rHH))
        (RAMProg.seq (.assign 22 (.reg rHH)) (RAMProg.seq (.assign 23 (.lit 0))
        (RAMProg.seq (.assign 24 (.lit 13)) (RAMProg.seq (.assign 25 (.lit 20))
        (RAMProg.seq (.assign 26 (.lit 21)) (RAMProg.seq (.assign 27 (.lit 22))
        (RAMProg.seq (.assign 28 (.binOp .add (.reg rBase) (.lit slot)))
        (RAMProg.seq (.store (.lit 13) (.lit 0) (.reg rH)) tail)))))))))).exec inp st =
        (let (stF, sT, mT) := tail.exec inp st1; (stF, 11 + sT, max m0 mT)) ∧
      (∀ r < 20, st1.regs r = st.regs r) ∧
      st1.regs 20 = 1 ∧ st1.regs 21 = h * h ∧ st1.regs 22 = h * h ∧ st1.regs 23 = 0 ∧
      st1.regs 24 = 13 ∧ st1.regs 25 = 20 ∧ st1.regs 26 = 21 ∧ st1.regs 27 = 22 ∧
      st1.regs 28 = base + slot ∧
      st1.mem 13 0 = h ∧
      (∀ a, a ≠ 0 → st1.mem 13 a = st.mem 13 a) ∧
      (∀ b, b ≠ 13 → ∀ a, st1.mem b a = st.mem b a) ∧
      m0 ≤ max (h * h) (max (base + slot) (max base (max slot (max h 25)))) := by
  let st1 := RAMState.setMem
    (RAMState.setReg (RAMState.setReg (RAMState.setReg (RAMState.setReg (RAMState.setReg
      ((((st.setReg 20 1).setReg 21 (h * h)).setReg 22 (h * h)).setReg 23 0)
      24 13) 25 20) 26 21) 27 22) 28 (base + slot)) 13 0 h
  let m0 := max 1 (max (h * h) (max (h * h) (max 0 (max 13 (max 20 (max 21 (max 22
    (max (max (base + slot) (max base slot)) (max 13 (max 0 h))))))))))
  refine ⟨st1, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [
      RAMState.setReg_regs_ne _ (by omega : rHH ≠ 20),
      RAMState.setReg_regs_ne _ (by omega : rHH ≠ 21),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 20),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 21),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 22),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 23),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 24),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 25),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 26),
      RAMState.setReg_regs_ne _ (by omega : rBase ≠ 27),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 20),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 21),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 22),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 23),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 24),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 25),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 26),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 27),
      RAMState.setReg_regs_ne _ (by omega : rH ≠ 28),
      hHH, hBase, hH]
    rcases tail.exec inp st1 with ⟨stF, sT, mT⟩
    simp only [Prod.mk.injEq]
    exact ⟨trivial, by omega, by dsimp only [m0]; simp only [max_assoc]⟩
  · intro r hr
    simp [st1, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by omega : r ≠ 28),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 27),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 26),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 25),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 24),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 23),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 22),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 21),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 20)]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_regs]
  · simp [st1, RAMState.setMem_eq]
  · intro a ha; simp [st1, RAMState.setMem_eq, ha]
  · intro b hb a; simp [st1, RAMState.setMem_eq, hb]
  · set R := max (h * h) (max (base + slot) (max base (max slot (max h 25))))
    have h1 : h * h ≤ R := le_max_left _ _
    have h2 : base + slot ≤ R := le_max_of_le_right (le_max_left _ _)
    have h3 : base ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have h4 : slot ≤ R :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have h5 : h ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
    have h6 : 25 ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))
    dsimp only [m0]
    repeat' first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 |
      apply max_le | exact (by omega : _ ≤ 25).trans h6

private theorem encodeBMM_bankLen_one (I : BMMInst) :
    (encodeBMM I).bankLen 1 = I.n * I.n := by
  simp [encodeBMM_eq]

private theorem callBMMProg_output_bit (M : WordRAM) (I : BMMInst)
    (stM : RAMState) (sM mM : ℕ)
    (hpM : M.prog.exec (encodeBMM I) .init = (stM, sM, mM))
    (hM_len : (M.evalRaw (encodeBMM I)).bankLen 0 = I.n * I.n)
    (hM_prod : ∀ i j : Fin I.n,
      (M.evalRaw (encodeBMM I)).read 0 (i.val * I.n + j.val) ≠ 0 ↔
        ∃ k : Fin I.n, I.A i k = true ∧ I.B k j = true)
    (i j : Fin I.n) :
    (if stM.mem (M.outBank 0) (i.val * I.n + j.val) = 0 then 0 else 1) =
      if boolMatMul I.A I.B i j then 1 else 0 := by
  have hij : i.val * I.n + j.val < I.n * I.n := by
    calc i.val * I.n + j.val < i.val * I.n + I.n := by omega
      _ = (i.val + 1) * I.n := by ring
      _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n i.isLt
  have hprod_ij := hM_prod i j
  rw [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM] at hprod_ij hM_len
  simp only [RAMInput.bankLen_eq] at hM_len
  have h0lt : 0 < M.outBanks := by
    by_contra h0
    have hlen0 : (if 0 < M.outBanks then stM.regs (M.outLenReg 0) else 0) = 0 := by simp [h0]
    rw [hlen0] at hM_len
    have : 0 < I.n * I.n := Nat.zero_lt_of_lt hij
    omega
  have hr_eq : ((RAMInput.mk M.outBanks (fun b ↦ stM.regs (M.outLenReg b))
      (fun b a ↦ stM.mem (M.outBank b) a)).read 0 (i.val * I.n + j.val)) =
      stM.mem (M.outBank 0) (i.val * I.n + j.val) := by
    simp only [RAMInput.read_eq, h0lt, true_and]
    have hlen_eq : stM.regs (M.outLenReg 0) = I.n * I.n := by simpa [h0lt] using hM_len
    simp [hlen_eq, hij]
  rw [hr_eq] at hprod_ij
  have hiff : stM.mem (M.outBank 0) (i.val * I.n + j.val) ≠ 0 ↔ boolMatMul I.A I.B i j = true := by
    rw [hprod_ij, boolMatMul_eq_true]
  cases hbm : boolMatMul I.A I.B i j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : stM.mem (M.outBank 0) (i.val * I.n + j.val) = 0 := by
      by_contra hne; exact absurd (hiff.mp hne) (by simp [hbm])
    simp [h0]
  · simp only [↓reduceIte]
    have hne : stM.mem (M.outBank 0) (i.val * I.n + j.val) ≠ 0 := hiff.mpr hbm
    simp [hne]

private theorem callBMMProg_phases14 (M : WordRAM)
    (rH rHH rSrcA rSrcB rBase slot : ℕ)
    (hr_lt : rH < 20 ∧ rHH < 20 ∧ rSrcA < 20 ∧ rSrcB < 20 ∧ rBase < 20)
    (tail : RAMProg) (inp : RAMInput) (st : RAMState)
    (h : ℕ) (A B : Fin h → Fin h → Bool) (bSrcA bSrcB base : ℕ)
    (hH : st.regs rH = h) (hHH : st.regs rHH = h * h)
    (hSrcA : st.regs rSrcA = bSrcA) (hSrcB : st.regs rSrcB = bSrcB)
    (hBase : st.regs rBase = base) (hbase_ge : 26 ≤ base)
    (hA_mem : ∀ i j : Fin h, st.mem bSrcA (i.val * h + j.val) = if A i j then 1 else 0)
    (hB_mem : ∀ i j : Fin h, st.mem bSrcB (i.val * h + j.val) = if B i j then 1 else 0)
    (hsrcA_ge : 100 ≤ bSrcA) (hsrcB_ge : 100 ≤ bSrcB)
    (hslice_zero : ∀ b a, st.mem (Nat.pair (base + slot) b) a = 0)
    (hb13_zero : ∀ a, 1 ≤ a → st.mem 13 a = 0)
    (hb20_zero : ∀ a, st.mem 20 a = 0)
    (hb21_zero : ∀ a, st.mem 21 a = 0)
    (hb22_zero : ∀ a, st.mem 22 a = 0) :
    let I : BMMInst := { n := h, A := A, B := B }
    let sl := base + slot
    ∃ (st4 : RAMState) (s14 m14 : ℕ),
      (RAMProg.seq (.assign 20 (.lit 1)) (RAMProg.seq (.assign 21 (.reg rHH))
        (RAMProg.seq (.assign 22 (.reg rHH)) (RAMProg.seq (.assign 23 (.lit 0))
        (RAMProg.seq (.assign 24 (.lit 13)) (RAMProg.seq (.assign 25 (.lit 20))
        (RAMProg.seq (.assign 26 (.lit 21)) (RAMProg.seq (.assign 27 (.lit 22))
        (RAMProg.seq (.assign 28 (.binOp .add (.reg rBase) (.lit slot)))
        (RAMProg.seq (.store (.lit 13) (.lit 0) (.reg rH))
        (RAMProg.seq (normCopyProg rSrcA 25 rHH 29 30)
        (RAMProg.seq (normCopyProg rSrcB 26 rHH 29 30)
        (RAMProg.seq (RAMProg.resetRegs 40 M.prog.regBound) tail))))))))))))).exec inp st =
        (let (stF, sT, mT) := tail.exec inp st4; (stF, s14 + sT, max m14 mT)) ∧
      (∀ r < 20, st4.regs r = st.regs r) ∧
      st4.regs 28 = sl ∧
      (∀ r < M.prog.regBound, st4.regs (40 + r) = 0) ∧
      (∀ b a, st4.mem (Nat.pair (st4.regs 28) b) a = 0) ∧
      (∀ b, st4.regs (bmmLenReg b) = (encodeBMM I).bankLen b) ∧
      (∀ b a, st4.mem (st4.regs (bmmInBankReg b)) a = (encodeBMM I).read b a) ∧
      (∀ b b', st4.regs (bmmInBankReg b) ≠ Nat.pair (st4.regs 28) b') ∧
      (∀ b, st4.regs (bmmInBankReg b) ≤ st4.regs 28 + (encodeBMM I).baseBound) ∧
      (∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 → ∀ a, st4.mem b a = st.mem b a) ∧
      (∀ a, 1 ≤ a → st4.mem 13 a = 0) ∧
      (∀ a, h * h ≤ a → st4.mem 20 a = 0) ∧
      (∀ a, h * h ≤ a → st4.mem 21 a = 0) ∧
      s14 ≤ 18 * (h * h) + M.prog.regBound + 15 ∧
      m14 ≤ max (max bSrcA bSrcB) (max (h * h) (max sl (max base (max slot (max h 25))))) := by
  intro I sl
  obtain ⟨hrH, hrHH, hrA, hrB, hrBase⟩ := hr_lt
  have hsl_sq : 100 < sl * sl := by
    have h26 : 26 ≤ sl := by omega
    nlinarith
  have hpair_ge : ∀ b', 100 < Nat.pair sl b' := fun b' ↦ by
    have := nat_pair_ge_sq_left sl b'; omega
  set tail1 := RAMProg.seq (normCopyProg rSrcA 25 rHH 29 30)
    (RAMProg.seq (normCopyProg rSrcB 26 rHH 29 30)
      (RAMProg.seq (RAMProg.resetRegs 40 M.prog.regBound) tail))
  obtain ⟨st1, m0, hpeel, hst1_lt, h1_20, h1_21, h1_22, h1_23, h1_24, h1_25, h1_26, h1_27, h1_28,
    h1_m13_0, h1_m13_ne, hst1_mem_ne13, hm0_le⟩ :=
    callBMMProg_peel_prefix rH rHH rBase slot hrH hrHH hrBase tail1 inp st h base hH hHH hBase
  have hA_val1 : ∀ a < h * h, st1.mem bSrcA a ≤ 1 := fun a ha ↦ by
    rw [hst1_mem_ne13 bSrcA (by omega)]
    have hh_pos : 0 < h := by
      rcases eq_or_ne h 0 with rfl | hne; · simp at ha
      · exact Nat.pos_of_ne_zero hne
    let i : Fin h := ⟨a / h, Nat.div_lt_of_lt_mul ha⟩
    let j : Fin h := ⟨a % h, Nat.mod_lt a hh_pos⟩
    have ha_eq : i.val * h + j.val = a := by
      dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod a h
    rw [← ha_eq, hA_mem i j]; split_ifs <;> omega
  have hB_val1 : ∀ a < h * h, st.mem bSrcB a ≤ 1 := fun a ha ↦ by
    have hh_pos : 0 < h := by
      rcases eq_or_ne h 0 with rfl | hne; · simp at ha
      · exact Nat.pos_of_ne_zero hne
    let i : Fin h := ⟨a / h, Nat.div_lt_of_lt_mul ha⟩
    let j : Fin h := ⟨a % h, Nat.mod_lt a hh_pos⟩
    have ha_eq : i.val * h + j.val = a := by
      dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod a h
    rw [← ha_eq, hB_mem i j]; split_ifs <;> omega
  have hC1 := normCopyProg_spec rSrcA 25 rHH 29 30
    ⟨by omega, by omega, by omega, by omega, by omega⟩ inp st1 bSrcA 20 (h * h) 1
    ((hst1_lt rSrcA hrA).trans hSrcA) h1_25 ((hst1_lt rHH hrHH).trans hHH) (by omega) hA_val1
  rcases hpC1 : (normCopyProg rSrcA 25 rHH 29 30).exec inp st1 with ⟨st2, sC1, mC1⟩
  rw [hpC1] at hC1; dsimp only at hC1
  rcases hC1 with ⟨h2_reg, h2_oth, h2_ge, h2_val, hsC1, hmC1⟩
  have hC2 := normCopyProg_spec rSrcB 26 rHH 29 30
    ⟨by omega, by omega, by omega, by omega, by omega⟩ inp st2 bSrcB 21 (h * h) 1
    ((h2_reg rSrcB (by omega) (by omega)).trans ((hst1_lt rSrcB hrB).trans hSrcB))
    ((h2_reg 26 (by omega) (by omega)).trans h1_26)
    ((h2_reg rHH (by omega) (by omega)).trans ((hst1_lt rHH hrHH).trans hHH))
    (by omega)
    (fun a ha ↦ by rw [h2_oth bSrcB (by omega), hst1_mem_ne13 bSrcB (by omega)]; exact hB_val1 a ha)
  rcases hpC2 : (normCopyProg rSrcB 26 rHH 29 30).exec inp st2 with ⟨st3, sC2, mC2⟩
  rw [hpC2] at hC2; dsimp only at hC2
  rcases hC2 with ⟨h3_reg, h3_oth, h3_ge, h3_val, hsC2, hmC2⟩
  have hRes := RAMProg.resetRegs_spec 40 M.prog.regBound inp st3
  rcases hpRes : (RAMProg.resetRegs 40 M.prog.regBound).exec inp st3 with ⟨st4, sR, mR⟩
  rw [hpRes] at hRes; dsimp only at hRes
  rcases hRes with ⟨h4_zero, h4_othR, h4_mem, hsR, hmR⟩
  have h4_reg29 : ∀ r < 29, st4.regs r = st1.regs r := fun r hr ↦
    (h4_othR r (Or.inl (by omega))).trans
      ((h3_reg r (by omega) (by omega)).trans (h2_reg r (by omega) (by omega)))
  have h4_r28 : st4.regs 28 = sl := (h4_reg29 28 (by omega)).trans h1_28
  have h4_len : ∀ b, st4.regs (bmmLenReg b) = (encodeBMM I).bankLen b := by
    intro b; unfold bmmLenReg
    split_ifs with h0 h1 h2
    · subst h0; rw [h4_reg29 20 (by omega), h1_20]; simp [encodeBMM_eq]
    · subst h1; rw [h4_reg29 21 (by omega), h1_21]; simp [encodeBMM_eq, I]
    · subst h2; rw [h4_reg29 22 (by omega), h1_22]; simp [encodeBMM_eq, I]
    · rw [h4_reg29 23 (by omega), h1_23]
      simp [encodeBMM_eq, RAMInput.bankLen_eq, show ¬ (b < 3) by omega]
  have h4_inBank : ∀ b, st4.regs (bmmInBankReg b) =
      if b = 0 then 13 else if b = 1 then 20 else if b = 2 then 21 else 22 := by
    intro b; unfold bmmInBankReg
    split_ifs
    · exact (h4_reg29 24 (by omega)).trans h1_24
    · exact (h4_reg29 25 (by omega)).trans h1_25
    · exact (h4_reg29 26 (by omega)).trans h1_26
    · exact (h4_reg29 27 (by omega)).trans h1_27
  have h4_inData : ∀ b a, st4.mem (st4.regs (bmmInBankReg b)) a = (encodeBMM I).read b a := by
    intro b a; rw [h4_inBank b, h4_mem]
    split_ifs with h0 h1 h2
    · subst h0; rw [h3_oth 13 (by omega), h2_oth 13 (by omega)]
      by_cases ha0 : a = 0
      · subst ha0; rw [h1_m13_0]; simp [encodeBMM_eq, I]
      · rw [h1_m13_ne a ha0, hb13_zero a (by omega)]; simp [encodeBMM_eq, RAMInput.read_eq, ha0]
    · subst h1; rw [h3_oth 20 (by omega)]
      by_cases ha : a < h * h
      · rw [h2_val a ha, hst1_mem_ne13 bSrcA (by omega)]
        have hh_pos : 0 < h := by
          rcases eq_or_ne h 0 with rfl | hne; · simp at ha
          · exact Nat.pos_of_ne_zero hne
        let i : Fin h := ⟨a / h, Nat.div_lt_of_lt_mul ha⟩
        let j : Fin h := ⟨a % h, Nat.mod_lt a hh_pos⟩
        have ha_eq : i.val * h + j.val = a := by
          dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod a h
        rw [← ha_eq, hA_mem i j, encodeBMM_read_A I i j]; cases hAi : A i j <;> simp [I, hAi]
      · rw [h2_ge a (by omega), hst1_mem_ne13 20 (by omega), hb20_zero a]
        simp [encodeBMM_eq, RAMInput.read_eq, I, show ¬ (a < h * h) by omega]
    · subst h2
      by_cases ha : a < h * h
      · rw [h3_val a ha, h2_oth bSrcB (by omega), hst1_mem_ne13 bSrcB (by omega)]
        have hh_pos : 0 < h := by
          rcases eq_or_ne h 0 with rfl | hne; · simp at ha
          · exact Nat.pos_of_ne_zero hne
        let i : Fin h := ⟨a / h, Nat.div_lt_of_lt_mul ha⟩
        let j : Fin h := ⟨a % h, Nat.mod_lt a hh_pos⟩
        have ha_eq : i.val * h + j.val = a := by
          dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod a h
        rw [← ha_eq, hB_mem i j, encodeBMM_read_B I i j]; cases hBi : B i j <;> simp [I, hBi]
      · rw [h3_ge a (by omega), h2_oth 21 (by omega), hst1_mem_ne13 21 (by omega), hb21_zero a]
        simp [encodeBMM_eq, RAMInput.read_eq, I, show ¬ (a < h * h) by omega]
    · rw [h3_oth 22 (by omega), h2_oth 22 (by omega), hst1_mem_ne13 22 (by omega), hb22_zero a]
      simp [encodeBMM_eq, RAMInput.read_eq, show ¬ (b < 3) by omega]
  refine ⟨st4, 11 + sC1 + sC2 + sR, max m0 (max mC1 (max mC2 mR)),
    ?_, fun r hr ↦ (h4_reg29 r (by omega)).trans (hst1_lt r hr), h4_r28, h4_zero,
    fun b a ↦ by
      rw [h4_r28, h4_mem, h3_oth _ (by have := hpair_ge b; omega),
        h2_oth _ (by have := hpair_ge b; omega), hst1_mem_ne13 _ (by have := hpair_ge b; omega)]
      exact hslice_zero b a,
    h4_len, h4_inData,
    fun b b' ↦ by rw [h4_inBank b, h4_r28]; have := hpair_ge b'; split_ifs <;> omega,
    fun b ↦ by rw [h4_inBank b, h4_r28]; split_ifs <;> omega,
    fun b hb13 hb20 hb21 a ↦ by
      rw [h4_mem, h3_oth b hb21, h2_oth b hb20, hst1_mem_ne13 b hb13],
    fun a ha ↦ by
      rw [h4_mem, h3_oth 13 (by omega), h2_oth 13 (by omega), h1_m13_ne a (by omega)]
      exact hb13_zero a ha,
    fun a ha ↦ by
      rw [h4_mem, h3_oth 20 (by omega), h2_ge a ha, hst1_mem_ne13 20 (by omega)]
      exact hb20_zero a,
    fun a ha ↦ by
      rw [h4_mem, h3_ge a ha, h2_oth 21 (by omega), hst1_mem_ne13 21 (by omega)]
      exact hb21_zero a,
    by omega, ?_⟩
  · rw [hpeel]; dsimp [-ne_eq, tail1, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    rw [hpC1, hpC2, hpRes]; dsimp only
    rcases tail.exec inp st4 with ⟨stF, sT, mT⟩
    simp only [Prod.mk.injEq]
    exact ⟨trivial, by omega, by simp only [max_assoc]⟩
  · set R := max (max bSrcA bSrcB) (max (h * h) (max sl (max base (max slot (max h 25)))))
    have hA : bSrcA ≤ R := le_max_of_le_left (le_max_left _ _)
    have hB : bSrcB ≤ R := le_max_of_le_left (le_max_right _ _)
    have hR : max (h * h) (max sl (max base (max slot (max h 25)))) ≤ R := le_max_right _ _
    have hhh : h * h ≤ R := (le_max_left _ _).trans hR
    have h25 : 25 ≤ R :=
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_right _ _))))).trans hR
    refine max_le (hm0_le.trans hR) (max_le ?_ (max_le ?_ ?_))
    · exact hmC1.trans (max_le (max_le hA ((by omega : 20 ≤ 25).trans h25))
        (max_le hhh (max_le ((by omega : 1 ≤ 25).trans h25) ((by omega : 2 ≤ 25).trans h25))))
    · exact hmC2.trans (max_le (max_le hB ((by omega : 21 ≤ 25).trans h25))
        (max_le hhh (max_le ((by omega : 1 ≤ 25).trans h25) ((by omega : 2 ≤ 25).trans h25))))
    · exact hmR ▸ Nat.zero_le R

-- `callBMMProg_spec` chains setup, two copies, embedded BMM execution, output copy, and cleanup.
theorem callBMMProg_spec (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (rH rHH rSrcA rSrcB rDst rBase slot : ℕ)
    (hr_lt : rH < 20 ∧ rHH < 20 ∧ rSrcA < 20 ∧ rSrcB < 20 ∧ rDst < 20 ∧ rBase < 20)
    (inp : RAMInput) (st : RAMState)
    (h : ℕ) (A B : Fin h → Fin h → Bool)
    (bSrcA bSrcB bDst base : ℕ)
    (hH : st.regs rH = h) (hHH : st.regs rHH = h * h)
    (hSrcA : st.regs rSrcA = bSrcA) (hSrcB : st.regs rSrcB = bSrcB)
    (hDst : st.regs rDst = bDst) (hBase : st.regs rBase = base)
    (hbase_ge : max 26 (M.outBank 0 + 1) ≤ base)
    (hA_mem : ∀ i j : Fin h, st.mem bSrcA (i.val * h + j.val) = if A i j then 1 else 0)
    (hB_mem : ∀ i j : Fin h, st.mem bSrcB (i.val * h + j.val) = if B i j then 1 else 0)
    (hsrcA_ge : 100 ≤ bSrcA) (hsrcB_ge : 100 ≤ bSrcB) (hdst_ge : 100 ≤ bDst)
    (hdst_ne_slice : ∀ b', bDst ≠ Nat.pair (base + slot) b')
    (hslice_zero : ∀ b a, st.mem (Nat.pair (base + slot) b) a = 0)
    (hb13_zero : ∀ a, 1 ≤ a → st.mem 13 a = 0)
    (hb20_zero : ∀ a, st.mem 20 a = 0)
    (hb21_zero : ∀ a, st.mem 21 a = 0)
    (hb22_zero : ∀ a, st.mem 22 a = 0) :
    let I : BMMInst := { n := h, A := A, B := B }
    let sl := base + slot
    let (st', steps, maxW) := (callBMMProg M rH rHH rSrcA rSrcB rDst rBase slot).exec inp st
    (∀ r < 20, st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 → b ≠ bDst →
      (∀ b', b ≠ Nat.pair sl b') → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ a, 1 ≤ a → st'.mem 13 a = 0) ∧
    (∀ a, st'.mem 20 a = 0) ∧
    (∀ a, st'.mem 21 a = 0) ∧
    (∀ a, h * h ≤ a → st'.mem bDst a = st.mem bDst a) ∧
    (∀ i j : Fin h, st'.mem bDst (i.val * h + j.val) = if boolMatMul A B i j then 1 else 0) ∧
    M.time (encodeBMM I) ≤ steps + 1 ∧
    steps ≤ 3 * M.time (encodeBMM I) + 37 * (h * h) + M.prog.regBound + 35 ∧
    maxW ≤ max (max bSrcA (max bSrcB bDst))
      (max (Nat.pair sl (M.outBank 0) + 1)
        ((max (max sl (M.maxWord (encodeBMM I))) ((encodeBMM I).baseBound + 1) + 2) ^ 2)) := by
  intro I sl
  rcases hM I with ⟨hM_wb, hM_len, hM_prod⟩
  obtain ⟨hrH, hrHH, hrA, hrB, hrDst, hrBase⟩ := hr_lt
  set slB := Nat.pair sl (M.outBank 0)
  have hsl_ge : max 26 (M.outBank 0 + 1) ≤ sl := hbase_ge.trans (Nat.le_add_right base slot)
  have h26_sl : 26 ≤ sl := (le_max_left _ _).trans hsl_ge
  have hsl_ge_o : M.outBank 0 ≤ sl := (Nat.le_succ _).trans ((le_max_right _ _).trans hsl_ge)
  have hsl_sq : 100 < sl * sl :=
    Nat.lt_of_lt_of_le (by decide : 100 < 26 * 26) (Nat.mul_le_mul h26_sl h26_sl)
  have hpair_ge : ∀ b', 100 < Nat.pair sl b' := fun b' ↦
    hsl_sq.trans_le (nat_pair_ge_sq_left sl b')
  set tail57 : RAMProg :=
    RAMProg.seq (M.prog.embedSub 40 (.reg 28) bmmLenReg (fun b ↦ .reg (bmmInBankReg b)))
    (RAMProg.seq (.assign 31 (outPairExpr 28 (M.outBank 0)))
    (RAMProg.seq (normCopyProg 31 rDst rHH 29 30)
    (RAMProg.seq (zeroBankProg 20 rHH 29) (zeroBankProg 21 rHH 29))))
  obtain ⟨st4, s14, m14, h14_exec, h4_lt20, h4_r28, h4_zero, h4_mem_sl, h4_len, h4_inData,
    h4_disj, h4_bd, h4_othM, h4_m13, h4_m20, h4_m21, hs14, hm14⟩ :=
    callBMMProg_phases14 M rH rHH rSrcA rSrcB rBase slot ⟨hrH, hrHH, hrA, hrB, hrBase⟩
      tail57 inp st h A B bSrcA bSrcB base hH hHH hSrcA hSrcB hBase
      ((le_max_left _ _).trans hbase_ge) hA_mem hB_mem hsrcA_ge hsrcB_ge
      hslice_zero hb13_zero hb20_zero hb21_zero hb22_zero
  -- Phase 5: embedded BMM call
  have hEmb := RAMProg.exec_embedSub_reset M.prog 40 28 (by decide) bmmLenReg
    (fun b ↦ by unfold bmmLenReg; split_ifs <;> decide) bmmInBankReg
    (fun b ↦ by unfold bmmInBankReg; split_ifs <;> decide)
    (encodeBMM I) inp st4 h4_zero h4_mem_sl h4_len h4_inData h4_disj h4_bd
  rcases hpM : M.prog.exec (encodeBMM I) .init with ⟨stM, sM, mM⟩
  rcases hpE : (M.prog.embedSub 40 (.reg 28) bmmLenReg
      (fun b ↦ .reg (bmmInBankReg b))).exec inp st4 with ⟨st5, sE, mE⟩
  dsimp only at hEmb
  rw [hpM, hpE, h4_r28] at hEmb; dsimp only at hEmb
  rcases hEmb with ⟨_, h5_lt40, h5_mem_sl, h5_othM, hsM_le_sE, hsE_le, hmE_le⟩
  -- Phase 6: compute output pair bank `slB` in reg 31 and normCopy into `bDst`
  set st6 := st5.setReg 31 slB
  have h5_r28 : st5.regs 28 = sl := (h5_lt40 28 (by decide)).trans h4_r28
  have h6_mem_slB : ∀ a < h * h, st6.mem slB a ≤ mM := fun a _ ↦ by
    have h1 : st6.mem slB a = stM.mem (M.outBank 0) a := h5_mem_sl (M.outBank 0) a
    rw [h1]
    have hle := WordRAM.mem_le_maxWord M (encodeBMM I) (M.outBank 0) a
    simpa [WordRAM.runInit_eq, WordRAM.maxWord_eq, hpM] using hle
  have hrDst29 : rDst ≠ 29 := Nat.ne_of_lt (hrDst.trans (by decide))
  have hrDst30 : rDst ≠ 30 := Nat.ne_of_lt (hrDst.trans (by decide))
  have hrDst31 : rDst ≠ 31 := Nat.ne_of_lt (hrDst.trans (by decide))
  have hrHH29 : rHH ≠ 29 := Nat.ne_of_lt (hrHH.trans (by decide))
  have hrHH30 : rHH ≠ 30 := Nat.ne_of_lt (hrHH.trans (by decide))
  have hrHH31 : rHH ≠ 31 := Nat.ne_of_lt (hrHH.trans (by decide))
  have hC3 := normCopyProg_spec 31 rDst rHH 29 30
    ⟨by decide, by decide, hrDst29, hrDst30, by decide⟩ inp st6 slB bDst (h * h) mM
    (by simp [st6])
    (by rw [RAMState.setReg_regs_ne _ hrDst31, h5_lt40 rDst (hrDst.trans (by decide)),
      h4_lt20 rDst hrDst, hDst])
    (by rw [RAMState.setReg_regs_ne _ hrHH31, h5_lt40 rHH (hrHH.trans (by decide)),
      h4_lt20 rHH hrHH, hHH])
    (Ne.symm (hdst_ne_slice (M.outBank 0))) h6_mem_slB
  rcases hpC3 : (normCopyProg 31 rDst rHH 29 30).exec inp st6 with ⟨st7, sC3, mC3⟩
  rw [hpC3] at hC3; dsimp only at hC3
  rcases hC3 with ⟨h7_reg, h7_oth, h7_ge, h7_val, hsC3, hmC3⟩
  -- Phase 7: zero bank 20 and bank 21
  have h7_rHH : st7.regs rHH = h * h := by
    rw [h7_reg rHH hrHH29 hrHH30, RAMState.setReg_regs_ne _ hrHH31,
      h5_lt40 rHH (hrHH.trans (by decide)), h4_lt20 rHH hrHH, hHH]
  have hZ1 := zeroBankProg_spec 20 rHH 29 inp st7 (h * h) h7_rHH
  rcases hpZ1 : (zeroBankProg 20 rHH 29).exec inp st7 with ⟨st8, sZ1, mZ1⟩
  rw [hpZ1] at hZ1; dsimp only at hZ1
  rcases hZ1 with ⟨h8_reg, h8_oth, h8_z, h8_ge, hsZ1, hmZ1⟩
  have hZ2 := zeroBankProg_spec 21 rHH 29 inp st8 (h * h)
    ((h8_reg rHH hrHH29).trans h7_rHH)
  rcases hpZ2 : (zeroBankProg 21 rHH 29).exec inp st8 with ⟨st9, sZ2, mZ2⟩
  rw [hpZ2] at hZ2; dsimp only at hZ2
  rcases hZ2 with ⟨h9_reg, h9_oth, h9_z, h9_ge, hsZ2, hmZ2⟩
  -- Assemble full execution
  have hpair_eval : (outPairExpr 28 (M.outBank 0)).eval inp st5.regs = slB := by
    rw [outPairExpr_eval 28 (M.outBank 0) inp st5.regs (by rw [h5_r28]; exact hsl_ge_o), h5_r28]
  have hpair_max : (outPairExpr 28 (M.outBank 0)).maxVal inp st5.regs ≤ slB := by
    have h1 := outPairExpr_maxVal_le 28 (M.outBank 0) inp st5.regs (by rw [h5_r28]; exact hsl_ge_o)
    rwa [h5_r28] at h1
  have htail57 : tail57.exec inp st4 =
      (st9, sE + (4 + (sC3 + (sZ1 + sZ2))),
        max mE (max ((outPairExpr 28 (M.outBank 0)).maxVal inp st5.regs)
          (max mC3 (max mZ1 mZ2)))) := by
    dsimp [-ne_eq, tail57, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hpE]; dsimp only
    rw [hpair_eval, show st5.setReg 31 slB = st6 from rfl, hpC3, hpZ1, hpZ2]
    rfl
  have hprog : callBMMProg M rH rHH rSrcA rSrcB rDst rBase slot =
      RAMProg.seq (.assign 20 (.lit 1)) (RAMProg.seq (.assign 21 (.reg rHH))
      (RAMProg.seq (.assign 22 (.reg rHH)) (RAMProg.seq (.assign 23 (.lit 0))
      (RAMProg.seq (.assign 24 (.lit 13)) (RAMProg.seq (.assign 25 (.lit 20))
      (RAMProg.seq (.assign 26 (.lit 21)) (RAMProg.seq (.assign 27 (.lit 22))
      (RAMProg.seq (.assign 28 (.binOp .add (.reg rBase) (.lit slot)))
      (RAMProg.seq (.store (.lit 13) (.lit 0) (.reg rH))
      (RAMProg.seq (normCopyProg rSrcA 25 rHH 29 30)
      (RAMProg.seq (normCopyProg rSrcB 26 rHH 29 30)
      (RAMProg.seq (RAMProg.resetRegs 40 M.prog.regBound) tail57)))))))))))) := rfl
  have hrun : (callBMMProg M rH rHH rSrcA rSrcB rDst rBase slot).exec inp st =
      (st9, s14 + (sE + (4 + (sC3 + (sZ1 + sZ2)))),
        max m14 (max mE (max ((outPairExpr 28 (M.outBank 0)).maxVal inp st5.regs)
          (max mC3 (max mZ1 mZ2))))) := by
    rw [hprog, h14_exec, htail57]
  rw [hrun]; dsimp only
  have hMtime : M.time (encodeBMM I) = 1 + sM := by rw [WordRAM.time_eq, WordRAM.runInit_eq, hpM]
  have hMmax : M.maxWord (encodeBMM I) = mM := by rw [WordRAM.maxWord_eq, WordRAM.runInit_eq, hpM]
  have hbase_hh : h * h ≤ (encodeBMM I).baseBound := by
    change I.n * I.n ≤ (encodeBMM I).baseBound
    rw [← encodeBMM_bankLen_one I]; exact (encodeBMM I).bankLen_le_baseBound 1
  have hbase_h : h ≤ (encodeBMM I).baseBound := by
    change I.n ≤ (encodeBMM I).baseBound
    rw [← encodeBMM_read_0 I]; exact (encodeBMM I).read_le_baseBound 0 0
  set X := max (max sl mM) ((encodeBMM I).baseBound + 1) + 2
  have hX_sq : X ≤ X ^ 2 := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) X
  have hhh_X : h * h ≤ X := hbase_hh.trans ((Nat.le_succ _).trans
    ((le_max_right _ _).trans (Nat.le_add_right _ 2)))
  have hsl_X : sl ≤ X := (le_max_left sl mM).trans
    ((le_max_left _ _).trans (Nat.le_add_right _ 2))
  have hmM_X : mM ≤ X := (le_max_right sl mM).trans
    ((le_max_left _ _).trans (Nat.le_add_right _ 2))
  have h25_X : 25 ≤ X := (Nat.le_trans (by decide : 25 ≤ 26) h26_sl).trans hsl_X
  have hh_X : h ≤ X := hbase_h.trans ((Nat.le_succ _).trans
    ((le_max_right _ _).trans (Nat.le_add_right _ 2)))
  have hstep_lo : M.time (encodeBMM I) ≤ s14 + (sE + (4 + (sC3 + (sZ1 + sZ2)))) + 1 := by
    rw [hMtime]
    calc 1 + sM = sM + 1 := Nat.add_comm 1 sM
      _ ≤ sE + 1 := Nat.add_le_add_right hsM_le_sE 1
      _ ≤ sE + (4 + (sC3 + (sZ1 + sZ2))) + 1 := Nat.add_le_add_right (Nat.le_add_right _ _) 1
      _ ≤ s14 + (sE + (4 + (sC3 + (sZ1 + sZ2)))) + 1 :=
        Nat.add_le_add_right (Nat.le_add_left _ _) 1
  have hstep_hi : s14 + (sE + (4 + (sC3 + (sZ1 + sZ2)))) ≤
      3 * M.time (encodeBMM I) + 37 * (h * h) + M.prog.regBound + 35 := by
    rw [hMtime]
    clear hM_wb hM_len hM_prod hmE_le hm14 hmC3 hmZ1 hmZ2 hbase_ge hsl_ge hX_sq hhh_X hsl_X hmM_X
      h25_X hh_X hpair_max hA_mem hB_mem hslice_zero hb13_zero hb20_zero hb21_zero hb22_zero
      h4_mem_sl h4_inData h5_mem_sl h5_othM h6_mem_slB h14_exec htail57 hprog hrun
    omega
  have hdst13 : bDst ≠ 13 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hdst_ge)
  have hdst20 : bDst ≠ 20 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hdst_ge)
  have hdst21 : bDst ≠ 21 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hdst_ge)
  refine ⟨fun r hr ↦ ?_, fun b hb13 hb20 hb21 hbdst hbsl a ↦ ?_,
    fun a ha ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ha ↦ ?_, fun i j ↦ ?_,
    hstep_lo, hstep_hi, ?_⟩
  · rw [h9_reg r (Nat.ne_of_lt (hr.trans (by decide))),
      h8_reg r (Nat.ne_of_lt (hr.trans (by decide))),
      h7_reg r (Nat.ne_of_lt (hr.trans (by decide))) (Nat.ne_of_lt (hr.trans (by decide))),
      RAMState.setReg_regs_ne _ (Nat.ne_of_lt (hr.trans (by decide))),
      h5_lt40 r (hr.trans (by decide)), h4_lt20 r hr]
  · rw [h9_oth b hb21, h8_oth b hb20, h7_oth b hbdst,
      show st6.mem b a = st5.mem b a from rfl, h5_othM b a hbsl, h4_othM b hb13 hb20 hb21]
  · rw [h9_oth 13 (by decide), h8_oth 13 (by decide), h7_oth 13 hdst13.symm,
      show st6.mem 13 a = st5.mem 13 a from rfl,
      h5_othM 13 a (fun b' ↦ Nat.ne_of_lt ((by decide : 13 < 100).trans (hpair_ge b'))),
      h4_m13 a ha]
  · by_cases ha : a < h * h
    · rw [h9_oth 20 (by decide)]; exact h8_z a ha
    · rw [h9_oth 20 (by decide), h8_ge a (Nat.not_lt.mp ha), h7_oth 20 hdst20.symm,
        show st6.mem 20 a = st5.mem 20 a from rfl,
        h5_othM 20 a (fun b' ↦ Nat.ne_of_lt ((by decide : 20 < 100).trans (hpair_ge b'))),
        h4_m20 a (Nat.not_lt.mp ha)]
  · by_cases ha : a < h * h
    · exact h9_z a ha
    · rw [h9_ge a (Nat.not_lt.mp ha), h8_oth 21 (by decide), h7_oth 21 hdst21.symm,
        show st6.mem 21 a = st5.mem 21 a from rfl,
        h5_othM 21 a (fun b' ↦ Nat.ne_of_lt ((by decide : 21 < 100).trans (hpair_ge b'))),
        h4_m21 a (Nat.not_lt.mp ha)]
  · rw [h9_oth bDst hdst21, h8_oth bDst hdst20, h7_ge a ha,
      show st6.mem bDst a = st5.mem bDst a from rfl, h5_othM bDst a hdst_ne_slice,
      h4_othM bDst hdst13 hdst20 hdst21]
  · have hij : i.val * h + j.val < h * h := by
      calc i.val * h + j.val < i.val * h + h := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * h := by ring
        _ ≤ h * h := Nat.mul_le_mul_right h i.isLt
    rw [h9_oth bDst hdst21, h8_oth bDst hdst20, h7_val _ hij,
      show st6.mem slB (i.val * h + j.val) = stM.mem (M.outBank 0) (i.val * h + j.val) from
        h5_mem_sl (M.outBank 0) _]
    have hbit := callBMMProg_output_bit M I stM sM mM hpM hM_len hM_prod i j
    by_cases hz : stM.mem (M.outBank 0) (i.val * h + j.val) = 0
    · simp only [ne_eq, hz, not_true_eq_false, ↓reduceIte]; simpa [I, hz] using hbit
    · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]; simpa [I, hz] using hbit
  · rw [hMmax]
    set B := max (max bSrcA (max bSrcB bDst)) (max (slB + 1) (X ^ 2))
    have hA_B : bSrcA ≤ B := le_max_of_le_left (le_max_left _ _)
    have hB_B : bSrcB ≤ B := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    have hD_B : bDst ≤ B := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    have hS_B : slB + 1 ≤ B := le_max_of_le_right (le_max_left _ _)
    have hX2_B : X ^ 2 ≤ B := le_max_of_le_right (le_max_right _ _)
    have hX_B : X ≤ B := hX_sq.trans hX2_B
    have hm14_le : m14 ≤ B := hm14.trans (max_le (max_le hA_B hB_B)
      (max_le (hhh_X.trans hX_B) (max_le (hsl_X.trans hX_B)
        (max_le ((Nat.le_add_right base slot).trans (hsl_X.trans hX_B))
          (max_le ((Nat.le_add_left slot base).trans (hsl_X.trans hX_B))
            (max_le (hh_X.trans hX_B) (h25_X.trans hX_B)))))))
    have hmC3_le : mC3 ≤ B := hmC3.trans (max_le (max_le ((Nat.le_succ _).trans hS_B) hD_B)
      (max_le (hhh_X.trans hX_B) (max_le (hmM_X.trans hX_B)
        ((by decide : 2 ≤ 25).trans (h25_X.trans hX_B)))))
    have hmZ1_le : mZ1 ≤ B := hmZ1.trans (max_le ((by decide : 20 ≤ 25).trans (h25_X.trans hX_B))
      (max_le (hhh_X.trans hX_B) ((by decide : 2 ≤ 25).trans (h25_X.trans hX_B))))
    have hmZ2_le : mZ2 ≤ B := hmZ2.trans (max_le ((by decide : 21 ≤ 25).trans (h25_X.trans hX_B))
      (max_le (hhh_X.trans hX_B) ((by decide : 2 ≤ 25).trans (h25_X.trans hX_B))))
    exact max_le hm14_le (max_le (hmE_le.trans hX2_B)
      (max_le (hpair_max.trans ((Nat.le_succ _).trans hS_B))
        (max_le hmC3_le (max_le hmZ1_le hmZ2_le))))
end
end Papers.arxiv_2101_01945
