module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Matthew Maat, "A better
   lower bound for Lower-Left Anchored Rectangle Packing", arXiv:2102.05747,
   https://arxiv.org/abs/2102.05747. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05747.LowerBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Family `S_{n,ε}` and Greedy vs. Competing Packings

This module formalizes the Section 4 definitions and recursive `(4n + 1)`-point family `S_{n,ε}`
of `arXiv:2102.05747` (`main.tex:707-816`):

- Scoring-function symmetry (`IsSymmetricOnU`), coordinate strict monotonicity (`IsStrictMonoXOnU`,
  `IsStrictMonoYOnU`), point dominance (`dominates`), and the worst-case approximation ratio
  (`worstCaseApproxRatio`) of `GreedyPacking` over `≻_g`.
- The recursive `(4n + 1)`-point family `S_{n,ε}` (`approxPointSet`, `approxOrder`), proof that
  `approxOrder n ε` is the unique `g`-compatible ordering of `S_{n,ε}` for any symmetric
  coordinate-monotone scoring function `g`, exact total-area formula for every `GreedyPacking`
  solution (`greedyPacking_approxOrder_totalArea`), and an explicit competing LLARP whose area
  approaches `1` (`exists_altPacking_totalArea`).

## Main definitions

- `IsSymmetricOnU`, `IsStrictMonoXOnU`, `IsStrictMonoYOnU`, `dominates`, `worstCaseApproxRatio`.
- `approxPointSet`, `approxOrder`.

## Main results

- `sumCoord_symmetric_strictMono`, `dominates_imp_lt`.
- `isCompatibleOrder_approxOrder`, `compatibleOrder_eq_approxOrder`.
- `greedyPacking_approxOrder_totalArea`, `exists_altPacking_totalArea`.
-/

namespace Papers.arxiv_2102_05747

open Set

public section

/-! ### Section 4 Definitions (`main.tex:721-728`) -/

/-- A scoring function `g : ℝ × ℝ → ℝ` is symmetric on `U` if `g(x, y) = g(y, x)` for all
`(x, y) ∈ U` (`main.tex:722-723`). -/
def IsSymmetricOnU (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ unitSquare → g (x, y) = g (y, x)

/-- A scoring function `g : ℝ × ℝ → ℝ` is strictly increasing in `x` on `U`
(`main.tex:723-724`). -/
def IsStrictMonoXOnU (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ x x' y : ℝ, (x, y) ∈ unitSquare → (x', y) ∈ unitSquare → x' < x → g (x', y) < g (x, y)

/-- A scoring function `g : ℝ × ℝ → ℝ` is strictly increasing in `y` on `U`
(`main.tex:723-725`). -/
def IsStrictMonoYOnU (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y y' : ℝ, (x, y) ∈ unitSquare → (x, y') ∈ unitSquare → y' < y → g (x, y') < g (x, y)

/-- Point `p` dominates `q` if `p.1 ≥ q.1`, `p.2 ≥ q.2`, and at least one inequality is strict
(`main.tex:727-728`). -/
def dominates (p q : ℝ × ℝ) : Prop :=
  q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ (q.1 < p.1 ∨ q.2 < p.2)

/-- Worst-case approximation ratio of `GreedyPacking` with orderings from `≻_g`, defined as the
infimum of `R.totalArea / optArea S` over all instances `(S, order, R)` (`main.tex:712-715`). -/
noncomputable def worstCaseApproxRatio (g : ℝ × ℝ → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsCompatibleOrder g S order)
    (R : LLARP S), IsGreedyPacking S order hord.isPointOrder R ∧ r = R.totalArea / optArea S }

/-- Every `GreedyPacking` instance `(S, order, R)` along a `g`-compatible order gives an upper
bound on `worstCaseApproxRatio g`. -/
theorem worstCaseApproxRatio_le {g : ℝ × ℝ → ℝ} (S : PointSet) (order : List (ℝ × ℝ))
    (hord : IsCompatibleOrder g S order) (R : LLARP S)
    (hG : IsGreedyPacking S order hord.isPointOrder R) :
    worstCaseApproxRatio g ≤ R.totalArea / optArea S := by
  refine csInf_le ⟨0, ?_⟩ ⟨S, order, hord, R, hG, rfl⟩
  rintro r ⟨S', _, _, R', _, rfl⟩
  exact div_nonneg R'.totalArea_nonneg (optArea_pos S').le

/-- If every `GreedyPacking` instance `(S, order, R)` along a `g`-compatible order has ratio at
least `c`, and at least one instance exists, then `c ≤ worstCaseApproxRatio g`. -/
theorem le_worstCaseApproxRatio {g : ℝ × ℝ → ℝ} {c : ℝ}
    (hne : ∃ (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsCompatibleOrder g S order)
      (R : LLARP S), IsGreedyPacking S order hord.isPointOrder R)
    (h : ∀ (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsCompatibleOrder g S order)
      (R : LLARP S), IsGreedyPacking S order hord.isPointOrder R → c ≤ R.totalArea / optArea S) :
    c ≤ worstCaseApproxRatio g := by
  refine le_csInf ?_ ?_
  · rcases hne with ⟨S, order, hord, R, hG⟩
    exact ⟨R.totalArea / optArea S, S, order, hord, R, hG, rfl⟩
  · rintro r ⟨S, order, hord, R, hG, rfl⟩
    exact h S order hord R hG

/-- The coordinate-sum scoring function `g(x, y) = x + y` is symmetric and strictly increasing in
both `x` and `y` on `U` (`main.tex:729-730`). -/
theorem sumCoord_symmetric_strictMono :
    IsSymmetricOnU sumCoord ∧ IsStrictMonoXOnU sumCoord ∧ IsStrictMonoYOnU sumCoord := by
  refine ⟨fun x y _ ↦ ?_, fun x x' y _ _ h ↦ ?_, fun x y y' _ _ h ↦ ?_⟩
  · simp [sumCoord_eq_add, add_comm]
  · simp [sumCoord_eq_add]; linarith
  · simp [sumCoord_eq_add]; linarith

/-- If `g` is strictly increasing in `x` and `y` on `U` and `p` dominates `q`, then `g q < g p`. -/
theorem dominates_imp_lt {g : ℝ × ℝ → ℝ}
    (hx : IsStrictMonoXOnU g) (hy : IsStrictMonoYOnU g)
    {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (hdom : dominates p q) :
    g q < g p := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  have hpU := mem_unitSquare_iff.mp hp
  have hqU := mem_unitSquare_iff.mp hq
  have hmid : (px, qy) ∈ unitSquare := mem_unitSquare_iff.mpr ⟨hpU.1, hqU.2⟩
  rcases hdom with ⟨hxle, hyle, hstrict⟩
  rcases hstrict with hxlt | hylt
  · have h1 : g (qx, qy) < g (px, qy) := hx px qx qy hmid hq hxlt
    rcases eq_or_lt_of_le hyle with rfl | hlt
    · exact h1
    · exact lt_trans h1 (hy px py qy hp hmid hlt)
  · have h2 : g (px, qy) < g (px, py) := hy px py qy hp hmid hylt
    rcases eq_or_lt_of_le hxle with rfl | hlt
    · exact h2
    · exact lt_trans (hx px qx qy hmid hq hlt) h2

/-! ### Recursive Family `S_{n,ε}` and Unique Compatible Order -/

private def scale (ε : ℝ) (k : ℕ) : ℝ := (1 - 2 * ε) ^ k
private def corner (ε : ℝ) (k : ℕ) : ℝ := 1 - scale ε k

private def ptO (ε : ℝ) (k : ℕ) : ℝ × ℝ := (corner ε k, corner ε k)
private def ptW (ε : ℝ) (k : ℕ) : ℝ × ℝ := (corner ε (k + 1), corner ε k + ε * scale ε k)
private def ptQ (ε : ℝ) (k : ℕ) : ℝ × ℝ := (corner ε k + ε * scale ε k, corner ε k)
private def ptP (ε : ℝ) (k : ℕ) : ℝ × ℝ :=
  (corner ε k, corner ε k + (ε - ε ^ 3) * scale ε k)

private theorem eps_cube_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < ε ^ 3 := by positivity

private theorem eps_sub_cube_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) : 0 < ε - ε ^ 3 := by
  have h : ε ^ 3 = ε * ε ^ 2 := by ring
  nlinarith

private theorem scale_pos {ε : ℝ} (hε1 : ε < 1 / 4) (k : ℕ) : 0 < scale ε k := by
  unfold scale
  have h : 0 < 1 - 2 * ε := by linarith
  positivity

private theorem scale_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) :
    scale ε k ≤ 1 := by
  unfold scale
  exact pow_le_one₀ (by linarith) (by linarith)

private theorem scale_succ (ε : ℝ) (k : ℕ) :
    scale ε (k + 1) = (1 - 2 * ε) * scale ε k := by
  simp [scale, pow_succ, mul_comm]

private theorem corner_succ (ε : ℝ) (k : ℕ) :
    corner ε (k + 1) = corner ε k + 2 * ε * scale ε k := by
  unfold corner
  rw [scale_succ]
  ring

private theorem corner_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) :
    0 ≤ corner ε k := by
  unfold corner; linarith [scale_le_one hε0 hε1 k]

private theorem corner_lt_one {ε : ℝ} (hε1 : ε < 1 / 4) (k : ℕ) : corner ε k < 1 := by
  unfold corner; linarith [scale_pos hε1 k]

private theorem corner_strictMono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    StrictMono (corner ε) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [corner_succ]
  have hs := scale_pos hε1 k
  nlinarith

private theorem ptO_mem_U {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) :
    ptO ε k ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  have h0 := corner_nonneg hε0 hε1 k
  have h1 := (corner_lt_one hε1 k).le
  exact ⟨⟨h0, h1⟩, ⟨h0, h1⟩⟩

private theorem ptW_mem_U {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) :
    ptW ε k ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  simp only [ptW]
  have h0 := corner_nonneg hε0 hε1 k
  have h0' := corner_nonneg hε0 hε1 (k + 1)
  have h1' := (corner_lt_one hε1 (k + 1)).le
  have hs := scale_pos hε1 k
  have hc := corner_succ ε k
  exact ⟨⟨h0', h1'⟩, ⟨by nlinarith, by nlinarith⟩⟩

private theorem ptQ_mem_U {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) :
    ptQ ε k ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  simp only [ptQ]
  have h0 := corner_nonneg hε0 hε1 k
  have h1 := (corner_lt_one hε1 (k + 1)).le
  have hs := scale_pos hε1 k
  have hc := corner_succ ε k
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨h0, by nlinarith⟩⟩

private theorem ptP_mem_U {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) :
    ptP ε k ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  simp only [ptP]
  have h0 := corner_nonneg hε0 hε1 k
  have h1 := (corner_lt_one hε1 (k + 1)).le
  have hs := scale_pos hε1 k
  have hc := corner_succ ε k
  have he3 := eps_sub_cube_pos hε0 hε1
  have hc3 := eps_cube_pos hε0
  exact ⟨⟨h0, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Descending processing list of the `4n + 1` points of `S_{n,ε}` (`main.tex:756-816`). -/
def approxOrder (n : ℕ) (ε : ℝ) : List (ℝ × ℝ) :=
  match n with
  | 0 => [ptO ε 0]
  | k + 1 => ptO ε (k + 1) :: ptW ε k :: ptQ ε k :: ptP ε k :: approxOrder k ε

/-- The `(4n + 1)`-point configuration `S_{n,ε}` from Theorem 4.1 (`main.tex:756-816`). -/
noncomputable def approxPointSet (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) : PointSet where
  points := by classical exact (approxOrder n ε).toFinset
  subset_unitSquare := by
    classical
    intro p hp
    rw [List.mem_toFinset] at hp
    induction n with
    | zero =>
        simp only [approxOrder, List.mem_singleton] at hp
        rw [hp]; exact ptO_mem_U hε0 hε1 0
    | succ k ih =>
        simp only [approxOrder, List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | hmem
        · exact ptO_mem_U hε0 hε1 (k + 1)
        · exact ptW_mem_U hε0 hε1 k
        · exact ptQ_mem_U hε0 hε1 k
        · exact ptP_mem_U hε0 hε1 k
        · exact ih hmem
  origin_mem := by
    classical
    rw [List.mem_toFinset]
    have h0 : ptO ε 0 = (0, 0) := by simp [ptO, corner, scale]
    rw [← h0]
    induction n with
    | zero => simp [approxOrder]
    | succ k ih => simp [approxOrder, ih]

/-- Length of `approxOrder n ε` is `4 * n + 1`. -/
theorem approxOrder_length (n : ℕ) (ε : ℝ) : (approxOrder n ε).length = 4 * n + 1 := by
  induction n with
  | zero => simp [approxOrder]
  | succ k ih => simp [approxOrder, ih]; omega

private theorem approxOrder_mem_le_corner {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ (n : ℕ) {p : ℝ × ℝ}, p ∈ approxOrder n ε →
      p.1 ≤ corner ε n ∧ p.2 ≤ corner ε n := by
  intro n
  induction n with
  | zero =>
      intro p hp
      simp only [approxOrder, List.mem_singleton] at hp
      rw [hp]; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
      intro p hp
      have hs := scale_pos hε1 k
      have hc := corner_succ ε k
      have hc3 := eps_cube_pos hε0
      have hmono : corner ε k ≤ corner ε (k + 1) :=
        (corner_strictMono hε0 hε1 (Nat.lt_succ_self k)).le
      simp only [approxOrder, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | hmem
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, by simp [ptW]; nlinarith⟩
      · exact ⟨by simp [ptQ]; nlinarith, hmono⟩
      · exact ⟨hmono, by simp [ptP]; nlinarith⟩
      · have ⟨h1, h2⟩ := ih hmem
        exact ⟨le_trans h1 hmono, le_trans h2 hmono⟩

private theorem approxOrder_mem_bounds (ε : ℝ) :
    ∀ (n : ℕ) {p : ℝ × ℝ}, p ∈ approxOrder n ε →
      (p.1 = corner ε n ∧ p.2 = corner ε n) ∨
      ∃ k < n, p = ptW ε k ∨ p = ptQ ε k ∨ p = ptP ε k ∨ p = ptO ε k := by
  intro n
  induction n with
  | zero =>
      intro p hp
      simp only [approxOrder, List.mem_singleton] at hp
      left; rw [hp]; exact ⟨rfl, rfl⟩
  | succ k ih =>
      intro p hp
      simp only [approxOrder, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | hmem
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩
      · right; exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inl rfl)⟩
      · right; exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inl rfl))⟩
      · rcases ih hmem with ⟨h1, h2⟩ | ⟨j, hjk, hj⟩
        · right; exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))⟩
        · right; exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩

/-- `approxOrder n ε` is strictly decreasing under any symmetric strictly increasing `g`. -/
private theorem approxOrder_pairwise_lt {g : ℝ × ℝ → ℝ}
    (hsym : IsSymmetricOnU g) (hx : IsStrictMonoXOnU g) (hy : IsStrictMonoYOnU g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ n : ℕ, (approxOrder n ε).Pairwise (fun p q ↦ g q < g p) ∧
      ∀ q ∈ approxOrder n ε, g q ≤ g (ptO ε n) := by
  intro n
  induction n with
  | zero =>
      refine ⟨by simp [approxOrder], fun q hq ↦ ?_⟩
      simp only [approxOrder, List.mem_singleton] at hq
      rw [hq]
  | succ k ih =>
      have hs := scale_pos hε1 k
      have hc := corner_succ ε k
      have he3 := eps_sub_cube_pos hε0 hε1
      have hc3 := eps_cube_pos hε0
      have hO1U := ptO_mem_U hε0 hε1 (k + 1)
      have hWU := ptW_mem_U hε0 hε1 k
      have hQU := ptQ_mem_U hε0 hε1 k
      have hPU := ptP_mem_U hε0 hε1 k
      have hO0U := ptO_mem_U hε0 hε1 k
      have h1 : g (ptW ε k) < g (ptO ε (k + 1)) :=
        dominates_imp_lt hx hy hO1U hWU ⟨le_rfl, by simp [ptO, ptW]; nlinarith,
          Or.inr (by simp [ptO, ptW]; nlinarith)⟩
      have h2 : g (ptQ ε k) < g (ptW ε k) :=
        dominates_imp_lt hx hy hWU hQU
          ⟨by simp [ptW, ptQ]; nlinarith, by simp [ptW, ptQ]; nlinarith,
            Or.inl (by simp [ptW, ptQ]; nlinarith)⟩
      have h3 : g (ptP ε k) < g (ptQ ε k) := by
        have hsymP : g (ptP ε k) = g (corner ε k + (ε - ε ^ 3) * scale ε k, corner ε k) :=
          hsym _ _ hPU
        have hP'U : (corner ε k + (ε - ε ^ 3) * scale ε k, corner ε k) ∈ unitSquare := by
          have h := mem_unitSquare_iff.mp hPU
          exact mem_unitSquare_iff.mpr ⟨h.2, h.1⟩
        rw [hsymP]
        exact hx _ _ _ hQU hP'U (by nlinarith)
      have h4 : g (ptO ε k) < g (ptP ε k) :=
        dominates_imp_lt hx hy hPU hO0U ⟨le_rfl, by simp [ptP, ptO]; nlinarith,
          Or.inr (by simp [ptP, ptO]; nlinarith)⟩
      constructor
      · simp only [approxOrder, List.pairwise_cons, List.mem_cons]
        refine ⟨?_, ?_, ?_, ?_, ih.1⟩
        · rintro q (rfl | rfl | rfl | hmem)
          · exact h1
          · exact lt_trans h2 h1
          · exact lt_trans h3 (lt_trans h2 h1)
          · exact lt_of_le_of_lt (ih.2 q hmem) (lt_trans h4 (lt_trans h3 (lt_trans h2 h1)))
        · rintro q (rfl | rfl | hmem)
          · exact h2
          · exact lt_trans h3 h2
          · exact lt_of_le_of_lt (ih.2 q hmem) (lt_trans h4 (lt_trans h3 h2))
        · rintro q (rfl | hmem)
          · exact h3
          · exact lt_of_le_of_lt (ih.2 q hmem) (lt_trans h4 h3)
        · intro q hmem
          exact lt_of_le_of_lt (ih.2 q hmem) h4
      · intro q hq
        simp only [approxOrder, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | rfl | hmem
        · exact le_rfl
        · exact h1.le
        · exact (lt_trans h2 h1).le
        · exact (lt_trans h3 (lt_trans h2 h1)).le
        · exact (lt_of_le_of_lt (ih.2 q hmem) (lt_trans h4 (lt_trans h3 (lt_trans h2 h1)))).le

/-- `approxOrder n ε` is a valid `g`-compatible processing order for `approxPointSet n ε`. -/
theorem isCompatibleOrder_approxOrder {g : ℝ × ℝ → ℝ}
    (hsym : IsSymmetricOnU g) (hx : IsStrictMonoXOnU g) (hy : IsStrictMonoYOnU g)
    (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    IsCompatibleOrder g (approxPointSet n ε hε0 hε1) (approxOrder n ε) := by
  classical
  have hpw := (approxOrder_pairwise_lt hsym hx hy hε0 hε1 n).1
  rw [isCompatibleOrder_iff, isPointOrder_iff]
  refine ⟨⟨?_, fun p ↦ ?_⟩, hpw.imp fun h ↦ h.le⟩
  · exact List.Pairwise.imp (R := fun p q ↦ g q < g p) (S := fun p q ↦ p ≠ q)
      (fun h heq ↦ lt_irrefl _ (heq ▸ h)) hpw
  · simp [approxPointSet]

/-- Uniqueness of compatible order: because `g` has no ties on `S_{n,ε}`, EVERY `g`-compatible
ordering of `approxPointSet n ε` coincides with `approxOrder n ε`. -/
theorem compatibleOrder_eq_approxOrder {g : ℝ × ℝ → ℝ}
    (hsym : IsSymmetricOnU g) (hx : IsStrictMonoXOnU g) (hy : IsStrictMonoYOnU g)
    (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {order : List (ℝ × ℝ)} (hord : IsCompatibleOrder g (approxPointSet n ε hε0 hε1) order) :
    order = approxOrder n ε := by
  have href := isCompatibleOrder_approxOrder hsym hx hy n hε0 hε1
  have hpw := (approxOrder_pairwise_lt hsym hx hy hε0 hε1 n).1
  have hlen : order.length = (approxOrder n ε).length := by
    rw [hord.isPointOrder.length_eq_card, href.isPointOrder.length_eq_card]
  have hget : ∀ i : ℕ, (hi : i < order.length) →
      order[i] = (approxOrder n ε)[i]'(hlen ▸ hi) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
        intro hi
        have hi' : i < (approxOrder n ε).length := hlen ▸ hi
        have hmem_ref : order[i] ∈ approxOrder n ε :=
          (href.isPointOrder.mem_iff _).mpr (hord.isPointOrder.getElem_mem hi)
        obtain ⟨k, hk, hget_k⟩ := List.getElem_of_mem hmem_ref
        have hmem_ord : (approxOrder n ε)[i]'hi' ∈ order :=
          (hord.isPointOrder.mem_iff _).mpr (href.isPointOrder.getElem_mem hi')
        obtain ⟨m, hm, hget_m⟩ := List.getElem_of_mem hmem_ord
        have hik : i ≤ k := by
          by_contra hlt; push Not at hlt
          have hprev : order[k]'(hlen.symm ▸ hk) = (approxOrder n ε)[k] := ih k hlt _
          have heq_idx := (List.Nodup.getElem_inj_iff hord.isPointOrder.nodup).mp
            (hprev.trans hget_k)
          omega
        have him : i ≤ m := by
          by_contra hlt; push Not at hlt
          have hprev : order[m] = (approxOrder n ε)[m]'(hlen ▸ hm) := ih m hlt hm
          have heq_idx := (List.Nodup.getElem_inj_iff href.isPointOrder.nodup).mp
            (hprev.symm.trans hget_m)
          omega
        rcases eq_or_lt_of_le hik with rfl | hlt_k
        · exact hget_k.symm
        · have hm_gt : i < m := by
            rcases eq_or_lt_of_le him with rfl | hlt_m
            · have := (List.Nodup.getElem_inj_iff href.isPointOrder.nodup).mp
                (hget_m.symm.trans hget_k.symm)
              omega
            · exact hlt_m
          have hle_g : g (order[m]) ≤ g (order[i]) := hord.le_of_lt_index hi hm hm_gt
          have hlt_g : g ((approxOrder n ε)[k]) < g ((approxOrder n ε)[i]'hi') :=
            (List.pairwise_iff_getElem.mp hpw) i k hi' hk hlt_k
          rw [hget_m, ← hget_k] at hle_g
          linarith
  exact List.ext_getElem hlen fun i hi _ ↦ hget i hi

/-! ### Exact `GreedyPacking` Characterization and Competing Packing on `S_{n,ε}` -/

private theorem rect_lt_of_area_pos {r : AnchoredRect} (h : 0 < r.area) :
    r.x0 < r.x1 ∧ r.y0 < r.y1 := by
  constructor
  · by_contra hle; push Not at hle
    have : r.area = 0 := by simp [AnchoredRect.area_eq_mul, le_antisymm r.hx hle]
    linarith
  · by_contra hle; push Not at hle
    have : r.area = 0 := by simp [AnchoredRect.area_eq_mul, le_antisymm r.hy hle]
    linarith

private theorem openInterior_disjoint_imp_le {r1 r2 : AnchoredRect}
    (hdisj : Disjoint r1.openInterior r2.openInterior)
    (hx : r1.x0 < r2.x1) (hy : r1.y0 < r2.y1)
    (hr1x : r1.x0 < r1.x1) (hr1y : r1.y0 < r1.y1)
    (hr2x : r2.x0 < r2.x1) (hr2y : r2.y0 < r2.y1) :
    r1.x1 ≤ r2.x0 ∨ r1.y1 ≤ r2.y0 := by
  by_contra h
  push Not at h
  have hxlo : max r1.x0 r2.x0 < min r1.x1 r2.x1 :=
    max_lt (lt_min hr1x hx) (lt_min h.1 hr2x)
  have hylo : max r1.y0 r2.y0 < min r1.y1 r2.y1 :=
    max_lt (lt_min hr1y hy) (lt_min h.2 hr2y)
  obtain ⟨x, hx1, hx2⟩ := exists_between hxlo
  obtain ⟨y, hy1, hy2⟩ := exists_between hylo
  have h1 : (x, y) ∈ r1.openInterior :=
    ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx1, lt_of_lt_of_le hx2 (min_le_left _ _)⟩,
     ⟨lt_of_le_of_lt (le_max_left _ _) hy1, lt_of_lt_of_le hy2 (min_le_left _ _)⟩⟩
  have h2 : (x, y) ∈ r2.openInterior :=
    ⟨⟨lt_of_le_of_lt (le_max_right _ _) hx1, lt_of_lt_of_le hx2 (min_le_right _ _)⟩,
     ⟨lt_of_le_of_lt (le_max_right _ _) hy1, lt_of_lt_of_le hy2 (min_le_right _ _)⟩⟩
  exact Set.disjoint_left.mp hdisj h1 h2

private theorem anchoredRect_eq_of_le_of_area_ge {r r0 : AnchoredRect}
    (hx0 : r.x0 = r0.x0) (hy0 : r.y0 = r0.y0)
    (hx1 : r.x1 ≤ r0.x1) (hy1 : r.y1 ≤ r0.y1)
    (hw : r0.x0 < r0.x1) (hh : r0.y0 < r0.y1) (ha : r0.area ≤ r.area) :
    r = r0 := by
  rw [AnchoredRect.area_eq_mul, AnchoredRect.area_eq_mul] at ha
  have hx_eq : r.x1 = r0.x1 := by
    by_contra hne
    have hlt : r.x1 < r0.x1 := lt_of_le_of_ne hx1 hne
    nlinarith [r.hx, r.hy]
  have hy_eq : r.y1 = r0.y1 := by
    by_contra hne
    have hlt : r.y1 < r0.y1 := lt_of_le_of_ne hy1 hne
    nlinarith [r.hx, r.hy]
  ext <;> assumption

private def rectTop (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (n : ℕ) : AnchoredRect where
  x0 := corner ε n; y0 := corner ε n; x1 := 1; y1 := 1
  hx0 := corner_nonneg hε0 hε1 n; hy0 := corner_nonneg hε0 hε1 n
  hx := (corner_lt_one hε1 n).le; hy := (corner_lt_one hε1 n).le
  hx1 := le_rfl; hy1 := le_rfl

private def rectW (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) : AnchoredRect where
  x0 := corner ε (k + 1); y0 := corner ε k + ε * scale ε k; x1 := 1; y1 := corner ε (k + 1)
  hx0 := corner_nonneg hε0 hε1 (k + 1)
  hy0 := by have := corner_nonneg hε0 hε1 k; have := scale_pos hε1 k; nlinarith
  hx := (corner_lt_one hε1 (k + 1)).le
  hy := by rw [corner_succ]; have := scale_pos hε1 k; nlinarith
  hx1 := le_rfl; hy1 := (corner_lt_one hε1 (k + 1)).le

private def rectQ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) : AnchoredRect where
  x0 := corner ε k + ε * scale ε k; y0 := corner ε k; x1 := corner ε (k + 1); y1 := 1
  hx0 := by have := corner_nonneg hε0 hε1 k; have := scale_pos hε1 k; nlinarith
  hy0 := corner_nonneg hε0 hε1 k
  hx := by rw [corner_succ]; have := scale_pos hε1 k; nlinarith
  hy := (corner_lt_one hε1 k).le; hx1 := (corner_lt_one hε1 (k + 1)).le; hy1 := le_rfl

private def rectP (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) : AnchoredRect where
  x0 := corner ε k; y0 := corner ε k + (ε - ε ^ 3) * scale ε k
  x1 := corner ε k + ε * scale ε k; y1 := 1
  hx0 := corner_nonneg hε0 hε1 k
  hy0 := by
    have := corner_nonneg hε0 hε1 k; have := scale_pos hε1 k; have := eps_sub_cube_pos hε0 hε1
    nlinarith
  hx := by have := scale_pos hε1 k; nlinarith
  hy := by
    have := corner_lt_one hε1 (k + 1); have := scale_pos hε1 k; have := corner_succ ε k
    have := eps_cube_pos hε0; nlinarith
  hx1 := by
    have := corner_lt_one hε1 (k + 1); have := scale_pos hε1 k; have := corner_succ ε k
    nlinarith
  hy1 := le_rfl

private def rectO (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) : AnchoredRect where
  x0 := corner ε k; y0 := corner ε k
  x1 := corner ε k + ε * scale ε k; y1 := corner ε k + (ε - ε ^ 3) * scale ε k
  hx0 := corner_nonneg hε0 hε1 k; hy0 := corner_nonneg hε0 hε1 k
  hx := by have := scale_pos hε1 k; nlinarith
  hy := by have := scale_pos hε1 k; have := eps_sub_cube_pos hε0 hε1; nlinarith
  hx1 := by
    have := corner_lt_one hε1 (k + 1); have := scale_pos hε1 k; have := corner_succ ε k; nlinarith
  hy1 := by
    have := corner_lt_one hε1 (k + 1); have := scale_pos hε1 k; have := corner_succ ε k
    have := eps_cube_pos hε0; nlinarith

private def altRectQ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) : AnchoredRect where
  x0 := corner ε k + ε * scale ε k; y0 := corner ε k
  x1 := 1; y1 := corner ε k + (ε - ε ^ 3) * scale ε k
  hx0 := by have := corner_nonneg hε0 hε1 k; have := scale_pos hε1 k; nlinarith
  hy0 := corner_nonneg hε0 hε1 k
  hx := by
    have := corner_lt_one hε1 (k + 1); have := scale_pos hε1 k; have := corner_succ ε k; nlinarith
  hy := by have := scale_pos hε1 k; have := eps_sub_cube_pos hε0 hε1; nlinarith
  hx1 := le_rfl
  hy1 := by
    have := corner_lt_one hε1 (k + 1); have := scale_pos hε1 k; have := corner_succ ε k
    have := eps_cube_pos hε0; nlinarith

private def altRectP (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) : AnchoredRect where
  x0 := corner ε k; y0 := corner ε k + (ε - ε ^ 3) * scale ε k
  x1 := corner ε (k + 1); y1 := 1
  hx0 := corner_nonneg hε0 hε1 k
  hy0 := by
    have := corner_nonneg hε0 hε1 k; have := scale_pos hε1 k; have := eps_sub_cube_pos hε0 hε1
    nlinarith
  hx := (corner_strictMono hε0 hε1 (Nat.lt_succ_self k)).le
  hy := by
    have := corner_lt_one hε1 (k + 1); have := scale_pos hε1 k; have := corner_succ ε k
    have := eps_cube_pos hε0; nlinarith
  hx1 := (corner_lt_one hε1 (k + 1)).le; hy1 := le_rfl

private theorem approxOrder_getElem_zero (n : ℕ) (ε : ℝ) :
    (approxOrder n ε)[0]'(by rw [approxOrder_length]; omega) = ptO ε n := by
  cases n <;> rfl

private theorem approxOrder_getElem_layer (ε : ℝ) :
    ∀ (n m : ℕ) (hm : m < n),
      (approxOrder n ε)[4 * m + 1]'(by rw [approxOrder_length]; omega) = ptW ε (n - 1 - m) ∧
      (approxOrder n ε)[4 * m + 2]'(by rw [approxOrder_length]; omega) = ptQ ε (n - 1 - m) ∧
      (approxOrder n ε)[4 * m + 3]'(by rw [approxOrder_length]; omega) = ptP ε (n - 1 - m) ∧
      (approxOrder n ε)[4 * m + 4]'(by rw [approxOrder_length]; omega) = ptO ε (n - 1 - m) := by
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ k ih =>
      intro m hm
      cases m with
      | zero =>
          simp [approxOrder, approxOrder_getElem_zero]
      | succ m' =>
          have hm' : m' < k := by omega
          have h := ih m' hm'
          have hsub : k + 1 - 1 - (m' + 1) = k - 1 - m' := by omega
          rw [hsub]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [approxOrder, Nat.mul_succ, Nat.add_assoc] using h.1
          · simpa [approxOrder, Nat.mul_succ, Nat.add_assoc] using h.2.1
          · simpa [approxOrder, Nat.mul_succ, Nat.add_assoc] using h.2.2.1
          · simpa [approxOrder, Nat.mul_succ, Nat.add_assoc] using h.2.2.2

/-- Disjointness of any point of `approxOrder n ε` from the open interiors of the layer-`k`
rectangles (`rectW`, `rectQ`, `rectP`, `rectO`, `altRectQ`, `altRectP`). -/
private theorem approxOrder_not_mem_layer_rects {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (n k : ℕ) (hk : k < n) {q : ℝ × ℝ} (hq : q ∈ approxOrder n ε) :
    q ∉ (rectW ε hε0 hε1 k).openInterior ∧
    q ∉ (rectQ ε hε0 hε1 k).openInterior ∧
    q ∉ (rectP ε hε0 hε1 k).openInterior ∧
    q ∉ (rectO ε hε0 hε1 k).openInterior ∧
    q ∉ (altRectQ ε hε0 hε1 k).openInterior ∧
    q ∉ (altRectP ε hε0 hε1 k).openInterior := by
  have hs := scale_pos hε1 k
  have hc := corner_succ ε k
  have he3 := eps_sub_cube_pos hε0 hε1
  have hc3 := eps_cube_pos hε0
  have hmono := corner_strictMono hε0 hε1
  have hge_ck1 : ∀ {p : ℝ × ℝ}, corner ε (k + 1) ≤ p.1 → corner ε (k + 1) ≤ p.2 →
      p ∉ (rectW ε hε0 hε1 k).openInterior ∧ p ∉ (rectQ ε hε0 hε1 k).openInterior ∧
      p ∉ (rectP ε hε0 hε1 k).openInterior ∧ p ∉ (rectO ε hε0 hε1 k).openInterior ∧
      p ∉ (altRectQ ε hε0 hε1 k).openInterior ∧ p ∉ (altRectP ε hε0 hε1 k).openInterior := by
    intro p hx hy
    simp only [AnchoredRect.mem_openInterior_iff, rectW, rectQ, rectP, rectO, altRectQ, altRectP]
    exact ⟨fun h ↦ by linarith [h.2.2], fun h ↦ by linarith [h.1.2],
      fun h ↦ by nlinarith [h.1.2], fun h ↦ by nlinarith [h.1.2],
      fun h ↦ by nlinarith [h.2.2], fun h ↦ by linarith [h.1.2]⟩
  rcases approxOrder_mem_bounds ε n hq with ⟨h1, h2⟩ | ⟨j, hjn, hj⟩
  · exact hge_ck1 (h1 ▸ hmono.monotone hk) (h2 ▸ hmono.monotone hk)
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hle : corner ε (j + 1) ≤ corner ε k := hmono.monotone hjk
      have hsj := scale_pos hε1 j
      have hcj := corner_succ ε j
      have hle_j : corner ε j ≤ corner ε k := (hmono hjk).le
      simp only [AnchoredRect.mem_openInterior_iff, rectW, rectQ, rectP, rectO, altRectQ, altRectP]
      rcases hj with rfl | rfl | rfl | rfl
      · simp only [ptW]
        exact ⟨fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1]⟩
      · simp only [ptQ]
        exact ⟨fun h ↦ by nlinarith [h.2.1], fun h ↦ by nlinarith [h.2.1],
          fun h ↦ by nlinarith [h.2.1], fun h ↦ by nlinarith [h.2.1],
          fun h ↦ by nlinarith [h.2.1], fun h ↦ by nlinarith [h.2.1]⟩
      · simp only [ptP]
        exact ⟨fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1]⟩
      · simp only [ptO]
        exact ⟨fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1]⟩
    · simp only [AnchoredRect.mem_openInterior_iff, rectW, rectQ, rectP, rectO, altRectQ, altRectP]
      rcases hj with rfl | rfl | rfl | rfl
      · simp only [ptW]
        exact ⟨fun h ↦ by linarith [h.1.1], fun h ↦ by linarith [h.1.2],
          fun h ↦ by nlinarith [h.1.2], fun h ↦ by nlinarith [h.1.2],
          fun h ↦ by nlinarith [h.2.2], fun h ↦ by linarith [h.1.2]⟩
      · simp only [ptQ]
        exact ⟨fun h ↦ by nlinarith [h.1.1], fun h ↦ by linarith [h.2.1],
          fun h ↦ by linarith [h.1.2], fun h ↦ by linarith [h.1.2],
          fun h ↦ by linarith [h.2.1], fun h ↦ by nlinarith [h.2.1]⟩
      · simp only [ptP]
        exact ⟨fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by linarith [h.1.1], fun h ↦ by linarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by linarith [h.1.1]⟩
      · simp only [ptO]
        exact ⟨fun h ↦ by nlinarith [h.1.1], fun h ↦ by nlinarith [h.1.1],
          fun h ↦ by linarith [h.1.1], fun h ↦ by linarith [h.1.1],
          fun h ↦ by nlinarith [h.1.1], fun h ↦ by linarith [h.1.1]⟩
    · have hle : corner ε (k + 1) ≤ corner ε j := hmono.monotone hkj
      have hsj := scale_pos hε1 j
      have hcj := corner_succ ε j
      rcases hj with rfl | rfl | rfl | rfl
      · exact hge_ck1 (by simp [ptW]; nlinarith) (by simp [ptW]; nlinarith)
      · exact hge_ck1 (by simp [ptQ]; nlinarith) (by simp [ptQ]; linarith)
      · exact hge_ck1 (by simp [ptP]; linarith) (by simp [ptP]; nlinarith)
      · exact hge_ck1 (by simp [ptO]; linarith) (by simp [ptO]; linarith)

/-- Layer step 1: `ptW ε k` must be assigned `rectW ε k`. -/
private theorem greedy_step_W {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hm : m < n) {hord : IsPointOrder (approxPointSet n ε hε0 hε1) (approxOrder n ε)}
    {R : LLARP (approxPointSet n ε hε0 hε1)}
    (hG : IsGreedyPacking (approxPointSet n ε hε0 hε1) (approxOrder n ε) hord R)
    (hprev_ge : ∀ (j : Fin (approxOrder n ε).length), j.1 < 4 * m + 1 →
      corner ε (n - 1 - m + 1) ≤ (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).x0 ∧
      corner ε (n - 1 - m + 1) ≤ (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).y0)
    (hblock : ∃ rB : AnchoredRect,
      rB ∈ prevRects (approxOrder n ε) hord R (4 * m + 1) ∧
      rB.x0 = corner ε (n - 1 - m + 1) ∧ rB.y0 = corner ε (n - 1 - m + 1) ∧
      rB.x0 < rB.x1 ∧ rB.y0 < rB.y1) :
    let idxW : Fin (approxOrder n ε).length := ⟨4 * m + 1, by rw [approxOrder_length]; omega⟩
    R.rect ⟨(approxOrder n ε)[idxW.1], hord.getElem_mem idxW.2⟩ =
      rectW ε hε0 hε1 (n - 1 - m) := by
  set k := n - 1 - m
  have hk : k < n := by omega
  have hs := scale_pos hε1 k; have hc := corner_succ ε k
  have hgetW := (approxOrder_getElem_layer ε n m hm).1
  let idxW : Fin (approxOrder n ε).length := ⟨4 * m + 1, by rw [approxOrder_length]; omega⟩
  have hstep := (isGreedyStep_iff _ _ _ _).mp (hG.step idxW)
  have hcur := (isFeasibleAt_iff _ _ _ _).mp hstep.1
  set rW := R.rect ⟨(approxOrder n ε)[idxW.1], hord.getElem_mem idxW.2⟩
  have hanc : rW.x0 = corner ε (k + 1) ∧ rW.y0 = corner ε k + ε * scale ε k := by
    have ha := hcur.1; rw [show (approxOrder n ε)[idxW.1] = ptW ε k from hgetW] at ha
    exact ⟨ha.x0_eq, ha.y0_eq⟩
  have hfeas : IsFeasibleAt (approxPointSet n ε hε0 hε1)
      (prevRects (approxOrder n ε) hord R idxW.1) (approxOrder n ε)[idxW.1]
      (rectW ε hε0 hε1 k) := by
    rw [isFeasibleAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (approxOrder n ε)[idxW.1] = ptW ε k from hgetW, AnchoredRect.isAnchoredAt_iff]
      exact ⟨rfl, rfl⟩
    · intro q hq hqin
      rw [AnchoredRect.interior_toSet] at hqin
      exact (approxOrder_not_mem_layer_rects hε0 hε1 n k hk ((hord.mem_iff q).mpr hq)).1 hqin
    · intro r' hr'; rw [mem_prevRects_iff] at hr'; rcases hr' with ⟨j, hj, rfl⟩
      have hge := hprev_ge j hj
      rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet, Set.disjoint_left]
      intro z hz1 hz2
      simp only [AnchoredRect.mem_openInterior_iff, rectW] at hz1 hz2
      linarith [hz1.2.2, hz2.2.1, hge.2]
  have harea_ge := hstep.2 (rectW ε hε0 hε1 k) hfeas
  have hW_pos : 0 < (rectW ε hε0 hε1 k).area := by
    simp only [AnchoredRect.area_eq_mul, rectW]
    exact mul_pos (by linarith [corner_lt_one hε1 (k + 1)]) (by nlinarith)
  have ⟨hx1_gt, hy1_gt⟩ := rect_lt_of_area_pos (lt_of_lt_of_le hW_pos harea_ge)
  obtain ⟨rB, hrB_mem, hrBx0, hrBy0, hrBx_lt, hrBy_lt⟩ := hblock
  have hdisjB := hcur.2.2 rB hrB_mem
  rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet] at hdisjB
  have hor := openInterior_disjoint_imp_le hdisjB (by linarith) (by nlinarith)
    hx1_gt hy1_gt hrBx_lt hrBy_lt
  have hy1_le : rW.y1 ≤ corner ε (k + 1) := by rcases hor with hbad | hok <;> linarith
  exact anchoredRect_eq_of_le_of_area_ge hanc.1 hanc.2 rW.hx1 hy1_le
    (corner_lt_one hε1 (k + 1)) (by simp only [rectW]; nlinarith) harea_ge

/-- Layer step 2: `ptQ ε k` must be assigned `rectQ ε k`. -/
private theorem greedy_step_Q {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hm : m < n) {hord : IsPointOrder (approxPointSet n ε hε0 hε1) (approxOrder n ε)}
    {R : LLARP (approxPointSet n ε hε0 hε1)}
    (hG : IsGreedyPacking (approxPointSet n ε hε0 hε1) (approxOrder n ε) hord R)
    (hprev_ge : ∀ (j : Fin (approxOrder n ε).length), j.1 < 4 * m + 1 →
      corner ε (n - 1 - m + 1) ≤ (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).x0)
    (hW : R.rect ⟨(approxOrder n ε)[4 * m + 1]'(by rw [approxOrder_length]; omega),
      hord.getElem_mem (by rw [approxOrder_length]; omega)⟩ = rectW ε hε0 hε1 (n - 1 - m)) :
    let idxQ : Fin (approxOrder n ε).length := ⟨4 * m + 2, by rw [approxOrder_length]; omega⟩
    R.rect ⟨(approxOrder n ε)[idxQ.1], hord.getElem_mem idxQ.2⟩ =
      rectQ ε hε0 hε1 (n - 1 - m) := by
  set k := n - 1 - m
  have hk : k < n := by omega
  have hs := scale_pos hε1 k; have hc := corner_succ ε k
  have hgetL := approxOrder_getElem_layer ε n m hm
  let idxW : Fin (approxOrder n ε).length := ⟨4 * m + 1, by rw [approxOrder_length]; omega⟩
  let idxQ : Fin (approxOrder n ε).length := ⟨4 * m + 2, by rw [approxOrder_length]; omega⟩
  have hstep := (isGreedyStep_iff _ _ _ _).mp (hG.step idxQ)
  have hcur := (isFeasibleAt_iff _ _ _ _).mp hstep.1
  set rQ := R.rect ⟨(approxOrder n ε)[idxQ.1], hord.getElem_mem idxQ.2⟩
  have hanc : rQ.x0 = corner ε k + ε * scale ε k ∧ rQ.y0 = corner ε k := by
    have ha := hcur.1; rw [show (approxOrder n ε)[idxQ.1] = ptQ ε k from hgetL.2.1] at ha
    exact ⟨ha.x0_eq, ha.y0_eq⟩
  have hfeas : IsFeasibleAt (approxPointSet n ε hε0 hε1)
      (prevRects (approxOrder n ε) hord R idxQ.1) (approxOrder n ε)[idxQ.1]
      (rectQ ε hε0 hε1 k) := by
    rw [isFeasibleAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (approxOrder n ε)[idxQ.1] = ptQ ε k from hgetL.2.1, AnchoredRect.isAnchoredAt_iff]
      exact ⟨rfl, rfl⟩
    · intro q hq hqin
      rw [AnchoredRect.interior_toSet] at hqin
      exact (approxOrder_not_mem_layer_rects hε0 hε1 n k hk ((hord.mem_iff q).mpr hq)).2.1 hqin
    · intro r' hr'; rw [mem_prevRects_iff] at hr'; rcases hr' with ⟨j, hj, rfl⟩
      have hj_lt : j.1 < 4 * m + 2 := hj
      have hjx : corner ε (k + 1) ≤
          (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).x0 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hlt | heq
        · exact hprev_ge j hlt
        · have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
              rectW ε hε0 hε1 k := by
            convert hW using 2; exact Subtype.ext (by simp [heq])
          rw [hreq]; exact le_rfl
      rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet, Set.disjoint_left]
      intro z hz1 hz2
      simp only [AnchoredRect.mem_openInterior_iff, rectQ] at hz1 hz2
      linarith [hz1.1.2, hz2.1.1, hjx]
  have harea_ge := hstep.2 (rectQ ε hε0 hε1 k) hfeas
  have hQ_area : (rectQ ε hε0 hε1 k).area = ε * scale ε k ^ 2 := by
    simp only [AnchoredRect.area_eq_mul, rectQ, corner, scale_succ]; ring
  have hW_not_in : ptW ε k ∉ rQ.openInterior := by
    have h := hcur.2.1 (ptW ε k) (hgetL.1 ▸ hord.getElem_mem idxW.2)
    rwa [AnchoredRect.interior_toSet] at h
  have hx1_le : rQ.x1 ≤ corner ε (k + 1) := by
    by_contra hgt; push Not at hgt
    have hy1_le : rQ.y1 ≤ corner ε k + ε * scale ε k := by
      by_contra hygt; push Not at hygt
      exact hW_not_in ⟨⟨by simp [ptW]; nlinarith, hgt⟩, ⟨by simp [ptW]; nlinarith, hygt⟩⟩
    have h1 : rQ.x1 - rQ.x0 ≤ (1 - ε) * scale ε k := by
      have := rQ.hx1; unfold corner at hanc; linarith
    have h2 : rQ.y1 - rQ.y0 ≤ ε * scale ε k := by linarith
    have hmul : rQ.area ≤ (1 - ε) * scale ε k * (ε * scale ε k) := by
      rw [AnchoredRect.area_eq_mul]; nlinarith [rQ.hx, rQ.hy]
    have hstrict : (1 - ε) * scale ε k * (ε * scale ε k) < ε * scale ε k ^ 2 := by
      have : 0 < ε ^ 2 * scale ε k ^ 2 := by positivity
      nlinarith
    linarith
  exact anchoredRect_eq_of_le_of_area_ge hanc.1 hanc.2 hx1_le rQ.hy1
    (by simp only [rectQ]; nlinarith) (corner_lt_one hε1 k) harea_ge

/-- Layer step 3: `ptP ε k` must be assigned `rectP ε k`. -/
private theorem greedy_step_P {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hm : m < n) {hord : IsPointOrder (approxPointSet n ε hε0 hε1) (approxOrder n ε)}
    {R : LLARP (approxPointSet n ε hε0 hε1)}
    (hG : IsGreedyPacking (approxPointSet n ε hε0 hε1) (approxOrder n ε) hord R)
    (hprev_ge : ∀ (j : Fin (approxOrder n ε).length), j.1 < 4 * m + 1 →
      corner ε (n - 1 - m + 1) ≤ (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).x0)
    (hW : R.rect ⟨(approxOrder n ε)[4 * m + 1]'(by rw [approxOrder_length]; omega),
      hord.getElem_mem (by rw [approxOrder_length]; omega)⟩ = rectW ε hε0 hε1 (n - 1 - m))
    (hQ : R.rect ⟨(approxOrder n ε)[4 * m + 2]'(by rw [approxOrder_length]; omega),
      hord.getElem_mem (by rw [approxOrder_length]; omega)⟩ = rectQ ε hε0 hε1 (n - 1 - m)) :
    let idxP : Fin (approxOrder n ε).length := ⟨4 * m + 3, by rw [approxOrder_length]; omega⟩
    R.rect ⟨(approxOrder n ε)[idxP.1], hord.getElem_mem idxP.2⟩ =
      rectP ε hε0 hε1 (n - 1 - m) := by
  set k := n - 1 - m
  have hk : k < n := by omega
  have hs := scale_pos hε1 k; have hc := corner_succ ε k
  have he3 := eps_sub_cube_pos hε0 hε1; have hc3 := eps_cube_pos hε0
  have hgetP := (approxOrder_getElem_layer ε n m hm).2.2.1
  let idxQ : Fin (approxOrder n ε).length := ⟨4 * m + 2, by rw [approxOrder_length]; omega⟩
  let idxP : Fin (approxOrder n ε).length := ⟨4 * m + 3, by rw [approxOrder_length]; omega⟩
  have hstep := (isGreedyStep_iff _ _ _ _).mp (hG.step idxP)
  have hcur := (isFeasibleAt_iff _ _ _ _).mp hstep.1
  set rP := R.rect ⟨(approxOrder n ε)[idxP.1], hord.getElem_mem idxP.2⟩
  have hanc : rP.x0 = corner ε k ∧ rP.y0 = corner ε k + (ε - ε ^ 3) * scale ε k := by
    have ha := hcur.1; rw [show (approxOrder n ε)[idxP.1] = ptP ε k from hgetP] at ha
    exact ⟨ha.x0_eq, ha.y0_eq⟩
  have hfeas : IsFeasibleAt (approxPointSet n ε hε0 hε1)
      (prevRects (approxOrder n ε) hord R idxP.1) (approxOrder n ε)[idxP.1]
      (rectP ε hε0 hε1 k) := by
    rw [isFeasibleAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (approxOrder n ε)[idxP.1] = ptP ε k from hgetP, AnchoredRect.isAnchoredAt_iff]
      exact ⟨rfl, rfl⟩
    · intro q hq hqin
      rw [AnchoredRect.interior_toSet] at hqin
      exact (approxOrder_not_mem_layer_rects hε0 hε1 n k hk ((hord.mem_iff q).mpr hq)).2.2.1 hqin
    · intro r' hr'; rw [mem_prevRects_iff] at hr'; rcases hr' with ⟨j, hj, rfl⟩
      have hj_lt : j.1 < 4 * m + 3 := hj
      have hjx : corner ε k + ε * scale ε k ≤
          (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).x0 := by
        by_cases hlt1 : j.1 < 4 * m + 1
        · have := hprev_ge j hlt1; nlinarith
        · by_cases heq1 : j.1 = 4 * m + 1
          · have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                rectW ε hε0 hε1 k := by convert hW using 2; exact Subtype.ext (by simp [heq1])
            rw [hreq]; simp only [rectW]; nlinarith
          · have heq2 : j.1 = 4 * m + 2 := by omega
            have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                rectQ ε hε0 hε1 k := by convert hQ using 2; exact Subtype.ext (by simp [heq2])
            rw [hreq]; exact le_rfl
      rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet, Set.disjoint_left]
      intro z hz1 hz2
      simp only [AnchoredRect.mem_openInterior_iff, rectP] at hz1 hz2
      linarith [hz1.1.2, hz2.1.1, hjx]
  have harea_ge := hstep.2 (rectP ε hε0 hε1 k) hfeas
  have hP_pos : 0 < (rectP ε hε0 hε1 k).area := by
    simp only [AnchoredRect.area_eq_mul, rectP]
    exact mul_pos (by nlinarith) (by have := corner_lt_one hε1 (k + 1); nlinarith)
  have ⟨hx1_gt, hy1_gt⟩ := rect_lt_of_area_pos (lt_of_lt_of_le hP_pos harea_ge)
  have hQ_mem : rectQ ε hε0 hε1 k ∈ prevRects (approxOrder n ε) hord R idxP.1 :=
    (mem_prevRects_iff hord R idxP.1 _).mpr ⟨idxQ, by simp [idxQ, idxP], hQ⟩
  have hdisjQ := hcur.2.2 _ hQ_mem
  rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet] at hdisjQ
  have hor := openInterior_disjoint_imp_le hdisjQ (by simp only [rectQ]; nlinarith)
    (by simp only [rectQ]; have := corner_lt_one hε1 (k + 1); nlinarith) hx1_gt hy1_gt
    (by simp only [rectQ]; nlinarith) (by simp only [rectQ]; exact corner_lt_one hε1 k)
  have hx1_le : rP.x1 ≤ corner ε k + ε * scale ε k := by
    rcases hor with hok | hbad
    · exact hok
    · simp only [rectQ] at hbad; nlinarith
  exact anchoredRect_eq_of_le_of_area_ge hanc.1 hanc.2 hx1_le rP.hy1
    (by simp only [rectP]; nlinarith)
    (by simp only [rectP]; have := corner_lt_one hε1 (k + 1); nlinarith) harea_ge

/-- Layer step 4: `ptO ε k` must be assigned `rectO ε k`. -/
private theorem greedy_step_O {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hm : m < n) {hord : IsPointOrder (approxPointSet n ε hε0 hε1) (approxOrder n ε)}
    {R : LLARP (approxPointSet n ε hε0 hε1)}
    (hG : IsGreedyPacking (approxPointSet n ε hε0 hε1) (approxOrder n ε) hord R)
    (hprev_ge : ∀ (j : Fin (approxOrder n ε).length), j.1 < 4 * m + 1 →
      corner ε (n - 1 - m + 1) ≤ (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).x0)
    (hW : R.rect ⟨(approxOrder n ε)[4 * m + 1]'(by rw [approxOrder_length]; omega),
      hord.getElem_mem (by rw [approxOrder_length]; omega)⟩ = rectW ε hε0 hε1 (n - 1 - m))
    (hQ : R.rect ⟨(approxOrder n ε)[4 * m + 2]'(by rw [approxOrder_length]; omega),
      hord.getElem_mem (by rw [approxOrder_length]; omega)⟩ = rectQ ε hε0 hε1 (n - 1 - m))
    (hP : R.rect ⟨(approxOrder n ε)[4 * m + 3]'(by rw [approxOrder_length]; omega),
      hord.getElem_mem (by rw [approxOrder_length]; omega)⟩ = rectP ε hε0 hε1 (n - 1 - m)) :
    let idxO : Fin (approxOrder n ε).length := ⟨4 * m + 4, by rw [approxOrder_length]; omega⟩
    R.rect ⟨(approxOrder n ε)[idxO.1], hord.getElem_mem idxO.2⟩ =
      rectO ε hε0 hε1 (n - 1 - m) := by
  set k := n - 1 - m
  have hk : k < n := by omega
  have hs := scale_pos hε1 k; have hc := corner_succ ε k
  have he3 := eps_sub_cube_pos hε0 hε1; have hc3 := eps_cube_pos hε0
  have hgetO := (approxOrder_getElem_layer ε n m hm).2.2.2
  let idxQ : Fin (approxOrder n ε).length := ⟨4 * m + 2, by rw [approxOrder_length]; omega⟩
  let idxP : Fin (approxOrder n ε).length := ⟨4 * m + 3, by rw [approxOrder_length]; omega⟩
  let idxO : Fin (approxOrder n ε).length := ⟨4 * m + 4, by rw [approxOrder_length]; omega⟩
  have hstep := (isGreedyStep_iff _ _ _ _).mp (hG.step idxO)
  have hcur := (isFeasibleAt_iff _ _ _ _).mp hstep.1
  set rO := R.rect ⟨(approxOrder n ε)[idxO.1], hord.getElem_mem idxO.2⟩
  have hanc : rO.x0 = corner ε k ∧ rO.y0 = corner ε k := by
    have ha := hcur.1; rw [show (approxOrder n ε)[idxO.1] = ptO ε k from hgetO] at ha
    exact ⟨ha.x0_eq, ha.y0_eq⟩
  have hfeas : IsFeasibleAt (approxPointSet n ε hε0 hε1)
      (prevRects (approxOrder n ε) hord R idxO.1) (approxOrder n ε)[idxO.1]
      (rectO ε hε0 hε1 k) := by
    rw [isFeasibleAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (approxOrder n ε)[idxO.1] = ptO ε k from hgetO, AnchoredRect.isAnchoredAt_iff]
      exact ⟨rfl, rfl⟩
    · intro q hq hqin
      rw [AnchoredRect.interior_toSet] at hqin
      exact (approxOrder_not_mem_layer_rects hε0 hε1 n k hk ((hord.mem_iff q).mpr hq)).2.2.2.1 hqin
    · intro r' hr'; rw [mem_prevRects_iff] at hr'; rcases hr' with ⟨j, hj, rfl⟩
      have hj_lt : j.1 < 4 * m + 4 := hj
      rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet, Set.disjoint_left]
      intro z hz1 hz2
      simp only [AnchoredRect.mem_openInterior_iff, rectO] at hz1 hz2
      by_cases hlt1 : j.1 < 4 * m + 1
      · have := hprev_ge j hlt1; nlinarith [hz1.1.2, hz2.1.1]
      · by_cases heq1 : j.1 = 4 * m + 1
        · have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
              rectW ε hε0 hε1 k := by convert hW using 2; exact Subtype.ext (by simp [heq1])
          rw [hreq] at hz2; simp only [rectW] at hz2; nlinarith [hz1.1.2, hz2.1.1]
        · by_cases heq2 : j.1 = 4 * m + 2
          · have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                rectQ ε hε0 hε1 k := by convert hQ using 2; exact Subtype.ext (by simp [heq2])
            rw [hreq] at hz2; simp only [rectQ] at hz2; linarith [hz1.1.2, hz2.1.1]
          · have heq3 : j.1 = 4 * m + 3 := by omega
            have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                rectP ε hε0 hε1 k := by convert hP using 2; exact Subtype.ext (by simp [heq3])
            rw [hreq] at hz2; simp only [rectP] at hz2; linarith [hz1.2.2, hz2.2.1]
  have harea_ge := hstep.2 (rectO ε hε0 hε1 k) hfeas
  have hO_pos : 0 < (rectO ε hε0 hε1 k).area := by
    simp only [AnchoredRect.area_eq_mul, rectO]; exact mul_pos (by nlinarith) (by nlinarith)
  have ⟨hx1_gt, hy1_gt⟩ := rect_lt_of_area_pos (lt_of_lt_of_le hO_pos harea_ge)
  have hQ_mem : rectQ ε hε0 hε1 k ∈ prevRects (approxOrder n ε) hord R idxO.1 :=
    (mem_prevRects_iff hord R idxO.1 _).mpr ⟨idxQ, by simp [idxQ, idxO], hQ⟩
  have hP_mem : rectP ε hε0 hε1 k ∈ prevRects (approxOrder n ε) hord R idxO.1 :=
    (mem_prevRects_iff hord R idxO.1 _).mpr ⟨idxP, by simp [idxP, idxO], hP⟩
  have hdisjQ := hcur.2.2 _ hQ_mem
  have hdisjP := hcur.2.2 _ hP_mem
  rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet] at hdisjQ hdisjP
  have horQ := openInterior_disjoint_imp_le hdisjQ (by simp only [rectQ]; nlinarith)
    (by simp only [rectQ]; linarith [corner_lt_one hε1 k]) hx1_gt hy1_gt
    (by simp only [rectQ]; nlinarith) (by simp only [rectQ]; exact corner_lt_one hε1 k)
  have horP := openInterior_disjoint_imp_le hdisjP (by simp only [rectP]; nlinarith)
    (by simp only [rectP]; linarith [corner_lt_one hε1 k]) hx1_gt hy1_gt
    (by simp only [rectP]; nlinarith)
    (by simp only [rectP]; have := corner_lt_one hε1 (k + 1); nlinarith)
  have hx1_le : rO.x1 ≤ corner ε k + ε * scale ε k := by
    rcases horQ with hok | hbad
    · exact hok
    · simp only [rectQ] at hbad; linarith
  have hy1_le : rO.y1 ≤ corner ε k + (ε - ε ^ 3) * scale ε k := by
    rcases horP with hbad | hok
    · simp only [rectP] at hbad; linarith
    · exact hok
  exact anchoredRect_eq_of_le_of_area_ge hanc.1 hanc.2 hx1_le hy1_le
    (by simp only [rectO]; nlinarith) (by simp only [rectO]; nlinarith) harea_ge

/-- Exact greedy rectangle characterization on `(approxPointSet n ε, approxOrder n ε)`. -/
private theorem greedyPacking_approxOrder_spec {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {hord : IsPointOrder (approxPointSet n ε hε0 hε1) (approxOrder n ε)}
    {R : LLARP (approxPointSet n ε hε0 hε1)}
    (hG : IsGreedyPacking (approxPointSet n ε hε0 hε1) (approxOrder n ε) hord R) :
    R.rect ⟨ptO ε n, by
      rw [← hord.mem_iff, ← approxOrder_getElem_zero n ε]
      exact List.getElem_mem (by rw [approxOrder_length]; omega)⟩ = rectTop ε hε0 hε1 n ∧
    ∀ (m : ℕ) (hm : m < n),
      let k := n - 1 - m
      let idxW : Fin (approxOrder n ε).length := ⟨4 * m + 1, by rw [approxOrder_length]; omega⟩
      let idxQ : Fin (approxOrder n ε).length := ⟨4 * m + 2, by rw [approxOrder_length]; omega⟩
      let idxP : Fin (approxOrder n ε).length := ⟨4 * m + 3, by rw [approxOrder_length]; omega⟩
      let idxO : Fin (approxOrder n ε).length := ⟨4 * m + 4, by rw [approxOrder_length]; omega⟩
      R.rect ⟨(approxOrder n ε)[idxW.1], hord.getElem_mem idxW.2⟩ = rectW ε hε0 hε1 k ∧
      R.rect ⟨(approxOrder n ε)[idxQ.1], hord.getElem_mem idxQ.2⟩ = rectQ ε hε0 hε1 k ∧
      R.rect ⟨(approxOrder n ε)[idxP.1], hord.getElem_mem idxP.2⟩ = rectP ε hε0 hε1 k ∧
      R.rect ⟨(approxOrder n ε)[idxO.1], hord.getElem_mem idxO.2⟩ = rectO ε hε0 hε1 k := by
  have hlen := approxOrder_length n ε
  have hmono := corner_strictMono hε0 hε1
  have he3 := eps_sub_cube_pos hε0 hε1
  have h0_rect : R.rect ⟨(approxOrder n ε)[0]'(by omega), hord.getElem_mem (by omega)⟩ =
      rectTop ε hε0 hε1 n := by
    have hstep0 := (isGreedyStep_iff _ _ _ _).mp (hG.step ⟨0, by omega⟩)
    have hcur0 := (isFeasibleAt_iff _ _ _ _).mp hstep0.1
    set r0 := R.rect ⟨(approxOrder n ε)[0]'(by omega), hord.getElem_mem (by omega)⟩
    have hanc0 : r0.x0 = corner ε n ∧ r0.y0 = corner ε n := by
      have ha := hcur0.1; rw [approxOrder_getElem_zero] at ha; exact ⟨ha.x0_eq, ha.y0_eq⟩
    have hfeas_top : IsFeasibleAt (approxPointSet n ε hε0 hε1)
        (prevRects (approxOrder n ε) hord R 0) ((approxOrder n ε)[0]'(by omega))
        (rectTop ε hε0 hε1 n) := by
      rw [isFeasibleAt_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [approxOrder_getElem_zero, AnchoredRect.isAnchoredAt_iff]; exact ⟨rfl, rfl⟩
      · intro q hq hqin
        rw [AnchoredRect.interior_toSet] at hqin
        have hle := approxOrder_mem_le_corner hε0 hε1 n ((hord.mem_iff q).mpr hq)
        simp only [AnchoredRect.mem_openInterior_iff, rectTop] at hqin
        linarith [hqin.1.1]
      · intro r' hr'; rw [mem_prevRects_iff] at hr'; rcases hr' with ⟨j, hj, _⟩; omega
    exact anchoredRect_eq_of_le_of_area_ge hanc0.1 hanc0.2 r0.hx1 r0.hy1
      (corner_lt_one hε1 n) (corner_lt_one hε1 n) (hstep0.2 (rectTop ε hε0 hε1 n) hfeas_top)
  suffices hM : ∀ (M : ℕ) (hMn : M ≤ n) (m : ℕ) (hm : m < M),
      let k := n - 1 - m
      let idxW : Fin (approxOrder n ε).length := ⟨4 * m + 1, by omega⟩
      let idxQ : Fin (approxOrder n ε).length := ⟨4 * m + 2, by omega⟩
      let idxP : Fin (approxOrder n ε).length := ⟨4 * m + 3, by omega⟩
      let idxO : Fin (approxOrder n ε).length := ⟨4 * m + 4, by omega⟩
      R.rect ⟨(approxOrder n ε)[idxW.1], hord.getElem_mem idxW.2⟩ = rectW ε hε0 hε1 k ∧
      R.rect ⟨(approxOrder n ε)[idxQ.1], hord.getElem_mem idxQ.2⟩ = rectQ ε hε0 hε1 k ∧
      R.rect ⟨(approxOrder n ε)[idxP.1], hord.getElem_mem idxP.2⟩ = rectP ε hε0 hε1 k ∧
      R.rect ⟨(approxOrder n ε)[idxO.1], hord.getElem_mem idxO.2⟩ = rectO ε hε0 hε1 k by
    refine ⟨?_, hM n le_rfl⟩
    convert h0_rect using 2; exact Subtype.ext (approxOrder_getElem_zero n ε).symm
  intro M
  induction M with
  | zero => intro _ m hm; omega
  | succ m ih =>
      intro hm_le m' hm'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | heq
      · exact ih (Nat.le_of_succ_le hm_le) m' hlt
      · subst heq
        have ih' := ih (Nat.le_of_succ_le hm_le)
        set k := n - 1 - m'
        have hk : k < n := by omega
        have hprev_ge : ∀ (j : Fin (approxOrder n ε).length), j.1 < 4 * m' + 1 →
            corner ε (k + 1) ≤ (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).x0 ∧
            corner ε (k + 1) ≤ (R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩).y0 := by
          intro j hj
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                rectTop ε hε0 hε1 n := by
              convert h0_rect using 2; exact Subtype.ext (by simp [hj0])
            rw [hreq]; exact ⟨hmono.monotone hk, hmono.monotone hk⟩
          · set qm := (j.1 - 1) / 4; set rem := (j.1 - 1) % 4
            have hqm : qm < m' := by omega
            have hlayer := ih' qm hqm
            set k' := n - 1 - qm
            have hc_le : corner ε (k + 1) ≤ corner ε k' := hmono.monotone (by omega)
            have hs' := scale_pos hε1 k'; have hc' := corner_succ ε k'
            have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
            rcases hrem with hr | hr | hr | hr
            · have hj_eq : j.1 = 4 * qm + 1 := by omega
              have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                  rectW ε hε0 hε1 k' := by
                convert hlayer.1 using 2; exact Subtype.ext (by simp [hj_eq])
              rw [hreq]; simp only [rectW]; exact ⟨by nlinarith, by nlinarith⟩
            · have hj_eq : j.1 = 4 * qm + 2 := by omega
              have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                  rectQ ε hε0 hε1 k' := by
                convert hlayer.2.1 using 2; exact Subtype.ext (by simp [hj_eq])
              rw [hreq]; simp only [rectQ]; exact ⟨by nlinarith, hc_le⟩
            · have hj_eq : j.1 = 4 * qm + 3 := by omega
              have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                  rectP ε hε0 hε1 k' := by
                convert hlayer.2.2.1 using 2; exact Subtype.ext (by simp [hj_eq])
              rw [hreq]; simp only [rectP]; exact ⟨hc_le, by nlinarith⟩
            · have hj_eq : j.1 = 4 * qm + 4 := by omega
              have hreq : R.rect ⟨(approxOrder n ε)[j.1], hord.getElem_mem j.2⟩ =
                  rectO ε hε0 hε1 k' := by
                convert hlayer.2.2.2 using 2; exact Subtype.ext (by simp [hj_eq])
              rw [hreq]; simp only [rectO]; exact ⟨hc_le, hc_le⟩
        have hblock : ∃ rB : AnchoredRect,
            rB ∈ prevRects (approxOrder n ε) hord R (4 * m' + 1) ∧
            rB.x0 = corner ε (k + 1) ∧ rB.y0 = corner ε (k + 1) ∧
            rB.x0 < rB.x1 ∧ rB.y0 < rB.y1 := by
          rcases Nat.eq_zero_or_pos m' with hm0 | hmpos
          · have hk1 : k + 1 = n := by omega
            refine ⟨rectTop ε hε0 hε1 n, (mem_prevRects_iff hord R (4 * m' + 1) _).mpr
              ⟨⟨0, by omega⟩, show 0 < 4 * m' + 1 by omega, h0_rect⟩, ?_, ?_, ?_, ?_⟩
            · simp [rectTop, hk1]
            · simp [rectTop, hk1]
            · simp [rectTop, corner_lt_one hε1 n]
            · simp [rectTop, corner_lt_one hε1 n]
          · set mPrev := m' - 1
            have hmPrev : mPrev < m' := by omega
            have hkPrev : n - 1 - mPrev = k + 1 := by omega
            have hOprev := (ih' mPrev hmPrev).2.2.2
            refine ⟨rectO ε hε0 hε1 (k + 1), (mem_prevRects_iff hord R (4 * m' + 1) _).mpr
              ⟨⟨4 * mPrev + 4, by omega⟩, show 4 * mPrev + 4 < 4 * m' + 1 by omega,
                hkPrev ▸ hOprev⟩, rfl, rfl, ?_, ?_⟩
            · simp only [rectO]; have := scale_pos hε1 (k + 1); nlinarith
            · simp only [rectO]; have := scale_pos hε1 (k + 1); nlinarith
        have hW := greedy_step_W hε0 hε1 hm_le hG hprev_ge hblock
        have hQ := greedy_step_Q hε0 hε1 hm_le hG (fun j hj ↦ (hprev_ge j hj).1) hW
        have hP := greedy_step_P hε0 hε1 hm_le hG (fun j hj ↦ (hprev_ge j hj).1) hW hQ
        have hO := greedy_step_O hε0 hε1 hm_le hG (fun j hj ↦ (hprev_ge j hj).1) hW hQ hP
        exact ⟨hW, hQ, hP, hO⟩

private theorem sum_scale_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (n : ℕ) :
    (∑ m : Fin n, ε * scale ε (n - 1 - m.1) ^ 2) =
      (1 - scale ε n ^ 2) / (4 - 4 * ε) := by
  have hden : 4 - 4 * ε ≠ 0 := by linarith
  have h1e : 1 - ε ≠ 0 := by linarith
  have hfwd : ∀ N : ℕ, (∑ k ∈ Finset.range N, ε * scale ε k ^ 2) =
      (1 - scale ε N ^ 2) / (4 - 4 * ε) := by
    intro N
    induction N with
    | zero => simp [scale]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, scale_succ]
        field_simp
        ring
  rw [← hfwd n]
  refine Finset.sum_bij (fun m _ ↦ n - 1 - m.1)
    (fun m _ ↦ Finset.mem_range.mpr (by omega))
    (fun a _ b _ h ↦ Fin.ext (by have := a.2; have := b.2; omega))
    (fun k hk ↦ ⟨⟨n - 1 - k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _,
      by dsimp; have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_four_blocks {n : ℕ} (f : Fin (4 * n + 1) → ℝ) :
    (∑ i : Fin (4 * n + 1), f i) =
      f ⟨0, by omega⟩ +
      ∑ m : Fin n,
        (f ⟨4 * m.1 + 1, by omega⟩ + f ⟨4 * m.1 + 2, by omega⟩ +
         f ⟨4 * m.1 + 3, by omega⟩ + f ⟨4 * m.1 + 4, by omega⟩) := by
  induction n with
  | zero =>
      have huniv : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.one_pos⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton]
      simp
  | succ k ih =>
      have hpeel : ∀ (N : ℕ) (g : Fin (N + 4) → ℝ),
          (∑ i : Fin (N + 4), g i) =
            (∑ i : Fin N, g ⟨i.1, by omega⟩) +
            (g ⟨N, by omega⟩ + g ⟨N + 1, by omega⟩ +
             g ⟨N + 2, by omega⟩ + g ⟨N + 3, by omega⟩) := by
        intro N g
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
          Fin.sum_univ_castSucc]
        have hcongr : (∑ i : Fin N, g i.castSucc.castSucc.castSucc.castSucc) =
            ∑ i : Fin N, g ⟨i.1, by omega⟩ := Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hcongr]
        change _ + g ⟨N, _⟩ + g ⟨N + 1, _⟩ + g ⟨N + 2, _⟩ + g ⟨N + 3, _⟩ = _
        ring
      have h4k : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
      let g : Fin ((4 * k + 1) + 4) → ℝ := fun i ↦ f ⟨i.1, by omega⟩
      have hfg : (∑ i : Fin (4 * (k + 1) + 1), f i) = ∑ i : Fin ((4 * k + 1) + 4), g i :=
        Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfg, hpeel (4 * k + 1) g, ih (fun i ↦ g ⟨i.1, by omega⟩), Fin.sum_univ_castSucc]
      have hlast : (Fin.last k).1 = k := rfl
      dsimp only [g]
      have hsum_eq : (∑ m : Fin k,
            (f ⟨4 * m.1 + 1, by omega⟩ + f ⟨4 * m.1 + 2, by omega⟩ +
             f ⟨4 * m.1 + 3, by omega⟩ + f ⟨4 * m.1 + 4, by omega⟩)) =
          ∑ m : Fin k,
            (f ⟨4 * m.castSucc.1 + 1, by omega⟩ + f ⟨4 * m.castSucc.1 + 2, by omega⟩ +
             f ⟨4 * m.castSucc.1 + 3, by omega⟩ + f ⟨4 * m.castSucc.1 + 4, by omega⟩) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hsum_eq]
      simp only [hlast]
      have h2 : (⟨4 * k + 1 + 1, by omega⟩ : Fin (4 * (k + 1) + 1)) = ⟨4 * k + 2, by omega⟩ :=
        Fin.ext rfl
      have h3 : (⟨4 * k + 1 + 2, by omega⟩ : Fin (4 * (k + 1) + 1)) = ⟨4 * k + 3, by omega⟩ :=
        Fin.ext rfl
      have h4 : (⟨4 * k + 1 + 3, by omega⟩ : Fin (4 * (k + 1) + 1)) = ⟨4 * k + 4, by omega⟩ :=
        Fin.ext rfl
      rw [h2, h3, h4]
      ring

/-- Exact total area of every `GreedyPacking` on `approxOrder n ε` (`main.tex:802-805`). -/
theorem greedyPacking_approxOrder_totalArea {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {hord : IsPointOrder (approxPointSet n ε hε0 hε1) (approxOrder n ε)}
    {R : LLARP (approxPointSet n ε hε0 hε1)}
    (hG : IsGreedyPacking (approxPointSet n ε hε0 hε1) (approxOrder n ε) hord R) :
    R.totalArea =
      ((1 - 2 * ε) ^ n) ^ 2 + ((3 - 2 * ε) / (4 - 4 * ε)) * (1 - ((1 - 2 * ε) ^ n) ^ 2) := by
  change R.totalArea =
    scale ε n ^ 2 + ((3 - 2 * ε) / (4 - 4 * ε)) * (1 - scale ε n ^ 2)
  have hspec := greedyPacking_approxOrder_spec hε0 hε1 hG
  have hlen := approxOrder_length n ε
  rw [R.totalArea_eq_sum]
  have hreindex : (∑ p : (approxPointSet n ε hε0 hε1).points, (R.rect p).area) =
      ∑ i : Fin (4 * n + 1),
        (R.rect ⟨(approxOrder n ε)[i.1]'(by omega), hord.getElem_mem (by omega)⟩).area := by
    refine Finset.sum_bij
      (fun p _ ↦
        let h := List.getElem_of_mem ((hord.mem_iff p.1).mpr p.2)
        ⟨h.choose, by have := h.choose_spec.1; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext (by
        have ha := (List.getElem_of_mem ((hord.mem_iff a.1).mpr a.2)).choose_spec
        have hb := (List.getElem_of_mem ((hord.mem_iff b.1).mpr b.2)).choose_spec
        have hidx : (List.getElem_of_mem ((hord.mem_iff a.1).mpr a.2)).choose =
            (List.getElem_of_mem ((hord.mem_iff b.1).mpr b.2)).choose := congrArg Fin.val h
        rw [← ha.2, ← hb.2]; simp [hidx]))
      (fun i _ ↦ by
        let p : (approxPointSet n ε hε0 hε1).points :=
          ⟨(approxOrder n ε)[i.1]'(by omega), hord.getElem_mem (by omega)⟩
        refine ⟨p, Finset.mem_univ _, Fin.ext ?_⟩
        have hp := (List.getElem_of_mem ((hord.mem_iff p.1).mpr p.2)).choose_spec
        exact (List.Nodup.getElem_inj_iff hord.nodup).mp hp.2)
      (fun p _ ↦ by
        have hp := (List.getElem_of_mem ((hord.mem_iff p.1).mpr p.2)).choose_spec
        have heq_p : (⟨(approxOrder n ε)[(List.getElem_of_mem ((hord.mem_iff p.1).mpr p.2)).choose]'
            (by have := hp.1; omega), hord.getElem_mem (by have := hp.1; omega)⟩ :
            (approxPointSet n ε hε0 hε1).points) = p := Subtype.ext hp.2
        rw [heq_p])
  rw [hreindex, sum_four_blocks]
  have h0_area : (R.rect ⟨(approxOrder n ε)[0]'(by omega), hord.getElem_mem (by omega)⟩).area =
      scale ε n ^ 2 := by
    have hreq : R.rect ⟨(approxOrder n ε)[0]'(by omega), hord.getElem_mem (by omega)⟩ =
        rectTop ε hε0 hε1 n := by
      convert hspec.1 using 2; exact Subtype.ext (approxOrder_getElem_zero n ε)
    rw [hreq]; simp [AnchoredRect.area_eq_mul, rectTop, corner]; ring
  have hlayer_area : ∀ m : Fin n,
      (R.rect ⟨(approxOrder n ε)[4 * m.1 + 1]'(by omega), hord.getElem_mem (by omega)⟩).area +
      (R.rect ⟨(approxOrder n ε)[4 * m.1 + 2]'(by omega), hord.getElem_mem (by omega)⟩).area +
      (R.rect ⟨(approxOrder n ε)[4 * m.1 + 3]'(by omega), hord.getElem_mem (by omega)⟩).area +
      (R.rect ⟨(approxOrder n ε)[4 * m.1 + 4]'(by omega), hord.getElem_mem (by omega)⟩).area =
      (3 - 2 * ε) * (ε * scale ε (n - 1 - m.1) ^ 2) := fun m ↦ by
    have hml := hspec.2 m.1 m.2
    rw [hml.1, hml.2.1, hml.2.2.1, hml.2.2.2]
    simp only [AnchoredRect.area_eq_mul, rectW, rectQ, rectP, rectO, corner, scale_succ]
    ring
  rw [h0_area, Finset.sum_congr rfl fun m _ ↦ hlayer_area m, ← Finset.mul_sum,
    sum_scale_sq hε0 hε1 n]
  ring

private def altLayerRect (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) : ℕ → AnchoredRect
  | 0 => rectW ε hε0 hε1 k
  | 1 => altRectQ ε hε0 hε1 k
  | 2 => altRectP ε hε0 hε1 k
  | _ => rectO ε hε0 hε1 k

private def altAt (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (i : ℕ) : AnchoredRect :=
  match i with
  | 0 => rectTop ε hε0 hε1 n
  | j + 1 => altLayerRect ε hε0 hε1 (n - 1 - j / 4) (j % 4)

/-- Existence of the competing LLARP `altPacking` (`main.tex:805-808`) covering area
`((1 - 2ε)^n)^2 + ((4 - 4ε - ε^2 + 2ε^3) / (4 - 4ε)) * (1 - ((1 - 2ε)^n)^2)`. -/
theorem exists_altPacking_totalArea {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ R_alt : LLARP (approxPointSet n ε hε0 hε1),
      R_alt.totalArea =
        ((1 - 2 * ε) ^ n) ^ 2 +
          ((4 - 4 * ε - ε ^ 2 + 2 * ε ^ 3) / (4 - 4 * ε)) *
            (1 - ((1 - 2 * ε) ^ n) ^ 2) := by
  change ∃ R_alt : LLARP (approxPointSet n ε hε0 hε1),
    R_alt.totalArea =
      scale ε n ^ 2 +
        ((4 - 4 * ε - ε ^ 2 + 2 * ε ^ 3) / (4 - 4 * ε)) * (1 - scale ε n ^ 2)
  classical
  have hord : IsPointOrder (approxPointSet n ε hε0 hε1) (approxOrder n ε) :=
    (isCompatibleOrder_approxOrder sumCoord_symmetric_strictMono.1
      sumCoord_symmetric_strictMono.2.1 sumCoord_symmetric_strictMono.2.2 n hε0 hε1).isPointOrder
  have hlen := approxOrder_length n ε
  have hmono := corner_strictMono hε0 hε1
  have he3 := eps_sub_cube_pos hε0 hε1
  have hc3 := eps_cube_pos hε0
  have halt_anc : ∀ (i : Fin (approxOrder n ε).length),
      (altAt n ε hε0 hε1 i.1).IsAnchoredAt (approxOrder n ε)[i.1] := fun ⟨v, hv⟩ ↦ by
    cases v with
    | zero =>
        rw [approxOrder_getElem_zero, AnchoredRect.isAnchoredAt_iff]; exact ⟨rfl, rfl⟩
    | succ j =>
        set m := j / 4; set rem := j % 4
        have hm : m < n := by omega
        have hgetL := approxOrder_getElem_layer ε n m hm
        have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
        rcases hrem with hr | hr | hr | hr
        · have hj_eq : j + 1 = 4 * m + 1 := by omega
          have hpt : (approxOrder n ε)[j + 1] = ptW ε (n - 1 - m) := by
            convert hgetL.1 using 1; simp [hj_eq]
          rw [hpt, AnchoredRect.isAnchoredAt_iff]
          simp [altAt, altLayerRect, hr, m, rem, rectW, ptW]
        · have hj_eq : j + 1 = 4 * m + 2 := by omega
          have hpt : (approxOrder n ε)[j + 1] = ptQ ε (n - 1 - m) := by
            convert hgetL.2.1 using 1; simp [hj_eq]
          rw [hpt, AnchoredRect.isAnchoredAt_iff]
          simp [altAt, altLayerRect, hr, m, rem, altRectQ, ptQ]
        · have hj_eq : j + 1 = 4 * m + 3 := by omega
          have hpt : (approxOrder n ε)[j + 1] = ptP ε (n - 1 - m) := by
            convert hgetL.2.2.1 using 1; simp [hj_eq]
          rw [hpt, AnchoredRect.isAnchoredAt_iff]
          simp [altAt, altLayerRect, hr, m, rem, altRectP, ptP]
        · have hj_eq : j + 1 = 4 * m + 4 := by omega
          have hpt : (approxOrder n ε)[j + 1] = ptO ε (n - 1 - m) := by
            convert hgetL.2.2.2 using 1; simp [hj_eq]
          rw [hpt, AnchoredRect.isAnchoredAt_iff]
          simp [altAt, altLayerRect, hr, m, rem, rectO, ptO]
  have halt_disj : ∀ (i j : Fin (approxOrder n ε).length), i.1 < j.1 →
      Disjoint (altAt n ε hε0 hε1 i.1).openInterior (altAt n ε hε0 hε1 j.1).openInterior := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hlow : ∀ (t : ℕ), t < 4 * n →
        z ∈ (altAt n ε hε0 hε1 (t + 1)).openInterior →
        z.1 < corner ε (n - 1 - t / 4 + 1) ∨ z.2 < corner ε (n - 1 - t / 4 + 1) := by
      intro t _ hzt
      set k := n - 1 - t / 4; set rem := t % 4
      have hs := scale_pos hε1 k; have hc := corner_succ ε k
      have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
      change z ∈ (altLayerRect ε hε0 hε1 k rem).openInterior at hzt
      rcases hrem with hr | hr | hr | hr <;> rw [hr] at hzt
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, rectW] at hzt
        exact Or.inr hzt.2.2
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, altRectQ] at hzt
        exact Or.inr (by nlinarith [hzt.2.2])
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, altRectP] at hzt
        exact Or.inl hzt.1.2
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, rectO] at hzt
        exact Or.inl (by nlinarith [hzt.1.2])
    have hhi : ∀ (t : ℕ), t < 4 * n →
        z ∈ (altAt n ε hε0 hε1 (t + 1)).openInterior →
        corner ε (n - 1 - t / 4) < z.1 ∧ corner ε (n - 1 - t / 4) < z.2 := by
      intro t _ hzt
      set k := n - 1 - t / 4; set rem := t % 4
      have hs := scale_pos hε1 k; have hc := corner_succ ε k
      have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
      change z ∈ (altLayerRect ε hε0 hε1 k rem).openInterior at hzt
      rcases hrem with hr | hr | hr | hr <;> rw [hr] at hzt
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, rectW] at hzt
        exact ⟨by nlinarith [hzt.1.1], by nlinarith [hzt.2.1]⟩
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, altRectQ] at hzt
        exact ⟨by nlinarith [hzt.1.1], hzt.2.1⟩
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, altRectP] at hzt
        exact ⟨hzt.1.1, by nlinarith [hzt.2.1]⟩
      · simp only [altLayerRect, AnchoredRect.mem_openInterior_iff, rectO] at hzt
        exact ⟨hzt.1.1, hzt.2.1⟩
    cases hi : i.1 with
    | zero =>
        cases hj : j.1 with
        | zero => omega
        | succ tj =>
            rw [hi] at hzi; rw [hj] at hzj
            simp only [altAt, AnchoredRect.mem_openInterior_iff, rectTop] at hzi
            have h2 := hlow tj (by omega) hzj
            have hle : corner ε (n - 1 - tj / 4 + 1) ≤ corner ε n := hmono.monotone (by omega)
            rcases h2 with h2x | h2y <;> linarith [hzi.1.1, hzi.2.1]
    | succ ti =>
        cases hj : j.1 with
        | zero => omega
        | succ tj =>
            rw [hi] at hzi; rw [hj] at hzj
            have hle_m : ti / 4 ≤ tj / 4 := by omega
            rcases eq_or_lt_of_le hle_m with hmeq | hmlt
            · set k := n - 1 - ti / 4
              have hs := scale_pos hε1 k; have hc := corner_succ ε k
              set ri := ti % 4; set rj := tj % 4
              have hrij : ri < rj := by omega
              have hzi' : z ∈ (altLayerRect ε hε0 hε1 k ri).openInterior := hzi
              have hzj' : z ∈ (altLayerRect ε hε0 hε1 k rj).openInterior := by
                simpa [altAt, k, hmeq] using hzj
              have hcases : (ri = 0 ∧ rj = 1) ∨ (ri = 0 ∧ rj = 2) ∨ (ri = 0 ∧ rj = 3) ∨
                  (ri = 1 ∧ rj = 2) ∨ (ri = 1 ∧ rj = 3) ∨ (ri = 2 ∧ rj = 3) := by omega
              rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1] at hzi'; rw [h2] at hzj'
                simp only [altLayerRect, AnchoredRect.mem_openInterior_iff,
                  rectW, altRectQ] at hzi' hzj'
                nlinarith [hzi'.2.1, hzj'.2.2]
              · rw [h1] at hzi'; rw [h2] at hzj'
                simp only [altLayerRect, AnchoredRect.mem_openInterior_iff,
                  rectW, altRectP] at hzi' hzj'
                linarith [hzi'.1.1, hzj'.1.2]
              · rw [h1] at hzi'; rw [h2] at hzj'
                simp only [altLayerRect, AnchoredRect.mem_openInterior_iff,
                  rectW, rectO] at hzi' hzj'
                nlinarith [hzi'.1.1, hzj'.1.2]
              · rw [h1] at hzi'; rw [h2] at hzj'
                simp only [altLayerRect, AnchoredRect.mem_openInterior_iff,
                  altRectQ, altRectP] at hzi' hzj'
                linarith [hzi'.2.2, hzj'.2.1]
              · rw [h1] at hzi'; rw [h2] at hzj'
                simp only [altLayerRect, AnchoredRect.mem_openInterior_iff,
                  altRectQ, rectO] at hzi' hzj'
                linarith [hzi'.1.1, hzj'.1.2]
              · rw [h1] at hzi'; rw [h2] at hzj'
                simp only [altLayerRect, AnchoredRect.mem_openInterior_iff,
                  altRectP, rectO] at hzi' hzj'
                linarith [hzi'.2.1, hzj'.2.2]
            · have h1 := hhi ti (by omega) hzi
              have h2 := hlow tj (by omega) hzj
              have hle : corner ε (n - 1 - tj / 4 + 1) ≤ corner ε (n - 1 - ti / 4) :=
                hmono.monotone (by omega)
              rcases h2 with h2x | h2y <;> linarith
  have halt_no_pt : ∀ (i : Fin (approxOrder n ε).length)
      (q : (approxPointSet n ε hε0 hε1).points), q.1 ∉ (altAt n ε hε0 hε1 i.1).openInterior := by
    intro i q
    have hq_mem : q.1 ∈ approxOrder n ε := (hord.mem_iff q.1).mpr q.2
    cases hi : i.1 with
    | zero =>
        simp only [altAt, AnchoredRect.mem_openInterior_iff, rectTop]
        intro hqin
        have hle := approxOrder_mem_le_corner hε0 hε1 n hq_mem
        linarith [hqin.1.1]
    | succ t =>
        set k := n - 1 - t / 4; set rem := t % 4
        have hk : k < n := by omega
        have hnot := approxOrder_not_mem_layer_rects hε0 hε1 n k hk hq_mem
        have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
        change q.1 ∉ (altLayerRect ε hε0 hε1 k rem).openInterior
        rcases hrem with hr | hr | hr | hr <;> rw [hr]
        · exact hnot.1
        · exact hnot.2.2.2.2.1
        · exact hnot.2.2.2.2.2
        · exact hnot.2.2.2.1
  let idxOf (p : (approxPointSet n ε hε0 hε1).points) : Fin (approxOrder n ε).length :=
    let h := List.getElem_of_mem ((hord.mem_iff p.1).mpr p.2)
    ⟨h.choose, h.choose_spec.1⟩
  have hidxOf_spec (p : (approxPointSet n ε hε0 hε1).points) :
      (approxOrder n ε)[(idxOf p).1] = p.1 :=
    (List.getElem_of_mem ((hord.mem_iff p.1).mpr p.2)).choose_spec.2
  let R_alt : LLARP (approxPointSet n ε hε0 hε1) :=
    { rect := fun p ↦ altAt n ε hε0 hε1 (idxOf p).1
      anchored := fun p ↦ hidxOf_spec p ▸ halt_anc (idxOf p)
      pairwise_interior_disjoint := fun p q hpq ↦ by
        rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet]
        have hne : idxOf p ≠ idxOf q := fun h ↦ by
          apply hpq; apply Subtype.ext; rw [← hidxOf_spec p, ← hidxOf_spec q, h]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact halt_disj (idxOf p) (idxOf q) hlt
        · exact (halt_disj (idxOf q) (idxOf p) hgt).symm
      point_not_mem_interior := fun p q ↦ by
        rw [AnchoredRect.interior_toSet]; exact halt_no_pt (idxOf p) q }
  refine ⟨R_alt, ?_⟩
  rw [R_alt.totalArea_eq_sum]
  have hreindex : (∑ p : (approxPointSet n ε hε0 hε1).points, (R_alt.rect p).area) =
      ∑ i : Fin (4 * n + 1), (altAt n ε hε0 hε1 i.1).area := by
    refine Finset.sum_bij (fun p _ ↦ ⟨(idxOf p).1, by have := (idxOf p).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext (by
        have hval : (idxOf a).1 = (idxOf b).1 :=
          congrArg (fun x : Fin (4 * n + 1) ↦ x.1) h
        rw [← hidxOf_spec a, ← hidxOf_spec b]; simp [hval]))
      (fun i _ ↦ by
        let p : (approxPointSet n ε hε0 hε1).points :=
          ⟨(approxOrder n ε)[i.1]'(by omega), hord.getElem_mem (by omega)⟩
        refine ⟨p, Finset.mem_univ _, Fin.ext ?_⟩
        exact (List.Nodup.getElem_inj_iff hord.nodup).mp (hidxOf_spec p))
      (fun p _ ↦ rfl)
  rw [hreindex, sum_four_blocks]
  have h0_area : (altAt n ε hε0 hε1 0).area = scale ε n ^ 2 := by
    simp [altAt, AnchoredRect.area_eq_mul, rectTop, corner]; ring
  have hlayer_area : ∀ m : Fin n,
      (altAt n ε hε0 hε1 (4 * m.1 + 1)).area + (altAt n ε hε0 hε1 (4 * m.1 + 2)).area +
      (altAt n ε hε0 hε1 (4 * m.1 + 3)).area + (altAt n ε hε0 hε1 (4 * m.1 + 4)).area =
      (4 - 4 * ε - ε ^ 2 + 2 * ε ^ 3) * (ε * scale ε (n - 1 - m.1) ^ 2) := fun m ↦ by
    have h1 : altAt n ε hε0 hε1 (4 * m.1 + 1) = rectW ε hε0 hε1 (n - 1 - m.1) := by
      have hd : (4 * m.1) / 4 = m.1 := by omega
      have hr : (4 * m.1) % 4 = 0 := by omega
      simp [altAt, hd, hr, altLayerRect]
    have h2 : altAt n ε hε0 hε1 (4 * m.1 + 2) = altRectQ ε hε0 hε1 (n - 1 - m.1) := by
      have hd : (4 * m.1 + 1) / 4 = m.1 := by omega
      have hr : (4 * m.1 + 1) % 4 = 1 := by omega
      simp [altAt, hd, hr, altLayerRect]
    have h3 : altAt n ε hε0 hε1 (4 * m.1 + 3) = altRectP ε hε0 hε1 (n - 1 - m.1) := by
      have hd : (4 * m.1 + 2) / 4 = m.1 := by omega
      have hr : (4 * m.1 + 2) % 4 = 2 := by omega
      simp [altAt, hd, hr, altLayerRect]
    have h4 : altAt n ε hε0 hε1 (4 * m.1 + 4) = rectO ε hε0 hε1 (n - 1 - m.1) := by
      have hd : (4 * m.1 + 3) / 4 = m.1 := by omega
      have hr : (4 * m.1 + 3) % 4 = 3 := by omega
      simp [altAt, hd, hr, altLayerRect]
    rw [h1, h2, h3, h4]
    simp only [AnchoredRect.area_eq_mul, rectW, altRectQ, altRectP, rectO, corner, scale_succ]
    ring
  rw [h0_area, Finset.sum_congr rfl fun m _ ↦ hlayer_area m, ← Finset.mul_sum,
    sum_scale_sq hε0 hε1 n]
  ring


end

end Papers.arxiv_2102_05747
