module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Shchepin, Evgeny Mychka, "On lower
   estimations of square-linear ratio for plane Peano curves", arXiv:2103.02478,
   https://arxiv.org/abs/2103.02478. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The Sierpiński–Knopp Space-Filling Curve and Closed Unit-Square Loop with $\mathrm{SLR} \le 4$

This module constructs, under standard Lean axioms, the classical Sierpiński–Knopp right
isosceles triangle space-filling curve together with its closed $1$-periodic unit-square Peano loop,
and proves that both curves satisfy the sharp global square-linear ratio bound
$\|f(s) - f(t)\|^2 \le 4 |s - t|$ for all $s, t \in \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2103.02478».sierpinskiKnoppTriangle`: continuous space-filling curve
  $\mathbb{R} \to \mathbb{R}^2$ (clamped outside $[0, 1]$) mapping $[0, 1]$ surjectively onto the
  right isosceles triangle $\mathrm{conv}\{(0, 0), (1, 1), (2, 0)\}$ of unit area.
* `Papers.«arxiv-2103.02478».continuous_sierpinskiKnoppTriangle`,
  `Papers.«arxiv-2103.02478».image_sierpinskiKnoppTriangle_Icc`,
  `Papers.«arxiv-2103.02478».norm_sierpinskiKnoppTriangle_sub_sq_le`: continuity, surjectivity onto
  $\mathrm{conv}\{(0, 0), (1, 1), (2, 0)\}$, and sharp global square-linear ratio bound $4$.
* `Papers.«arxiv-2103.02478».sierpinskiKnoppSquareLoop`: continuous $1$-periodic closed Peano loop
  $\mathbb{R} \to \mathbb{R}^2$ mapping every unit interval $[t_0, t_0 + 1]$ surjectively onto the
  unit square $[0, 1]^2$ with global square-linear ratio $4$.
* `Papers.«arxiv-2103.02478».continuous_sierpinskiKnoppSquareLoop`,
  `Papers.«arxiv-2103.02478».periodic_sierpinskiKnoppSquareLoop`,
  `Papers.«arxiv-2103.02478».image_sierpinskiKnoppSquareLoop_Icc`,
  `Papers.«arxiv-2103.02478».norm_sierpinskiKnoppSquareLoop_sub_sq_le`: continuity, $1$-periodicity,
  surjectivity onto $[0, 1]^2$, and global square-linear ratio bound $4$.
* `Papers.«arxiv-2103.02478».sierpinskiKnoppShiftedLoop`: the $15/16$-shifted closed unit-square
  Peano curve starting and ending at $(1/2, 0)$ on $[0, 1]$, visiting the four corners of $[0, 1]^2$
  uniquely at $1/16 < 5/16 < 9/16 < 13/16$ with square-linear ratio $4$.

## Source correspondence

* Introductory upper bound $\kappa \le 4$ (`\eqref{sq-lin1}`, citing `[Sch2020]`):
  `norm_sierpinskiKnoppSquareLoop_sub_sq_le`, `image_sierpinskiKnoppSquareLoop_Icc`.
* Sharpness of the unclosed-curve hypothesis in `\label{circulate}` and of the opposite-sides
  endpoint hypothesis in `\label{dif-side}`:
  `sierpinskiKnoppSquareLoop_eq_zero_zero_iff`, `sierpinskiKnoppShiftedLoop` and its corner
  preimage characterizations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_02478

/-! ### Coordinate and norm helpers on $\mathbb{R}^2$ -/

private lemma ext_coords {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma vec2_sub_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂] = !₂[x₁ - x₂, y₁ - y₂] := by
  apply ext_coords <;> rfl

private lemma norm_sq_eq_coords (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sub_sq_eq_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [norm_sq_eq_coords]
  rfl

private lemma norm_vec2_sub_vec2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [norm_sub_sq_eq_coords]
  rfl

private lemma norm_sub_vec2_sq (p : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ‖p - !₂[x, y]‖ ^ 2 = (p 0 - x) ^ 2 + (p 1 - y) ^ 2 := by
  rw [norm_sub_sq_eq_coords]
  rfl

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma continuous_vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma le_of_forall_pow_two_add {a b C : ℝ} (h : ∀ n : ℕ, a ≤ b + C * (1 / 2 : ℝ) ^ n) :
    a ≤ b := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ b + C * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds (b + C * 0)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C)
  rw [mul_zero, add_zero] at htend
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend h

/-! ### The right isosceles triangle and self-similarity contractions -/

private def triSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 1 ≤ 2 - p 0}

private lemma vec2_mem_triSet_iff (x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ triSet ↔ 0 ≤ y ∧ y ≤ x ∧ y ≤ 2 - x :=
  Iff.rfl

private lemma isClosed_triSet : IsClosed triSet := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1} :=
    isClosed_le continuous_const (continuous_coord 1)
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ p 0} :=
    isClosed_le (continuous_coord 1) (continuous_coord 0)
  have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ 2 - p 0} :=
    isClosed_le (continuous_coord 1) (continuous_const.sub (continuous_coord 0))
  exact h1.inter (h2.inter h3)

private lemma convex_triSet : Convex ℝ triSet := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  have hc0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := rfl
  have hc1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hc1] <;> try rw [hc0]
  · nlinarith
  · nlinarith
  · nlinarith

private lemma triSet_eq_convexHull :
    triSet = convexHull ℝ ({!₂[0, 0], !₂[1, 1], !₂[2, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  apply Set.Subset.antisymm
  · intro p hp
    rcases hp with ⟨hp1, hp2, hp3⟩
    rw [mem_convexHull_iff]
    intro s hs hconv
    have h00 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ s := hs (by simp)
    have h11 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ s := hs (by simp)
    have h20 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ s := hs (by simp)
    let a : ℝ := (2 - p 0 - p 1) / 2
    let b : ℝ := p 1
    let c : ℝ := (p 0 - p 1) / 2
    have ha : 0 ≤ a := by change 0 ≤ (2 - p 0 - p 1) / 2; linarith
    have hb : 0 ≤ b := hp1
    have hc : 0 ≤ c := by change 0 ≤ (p 0 - p 1) / 2; linarith
    have habc : a + (b + c) = 1 := by
      change (2 - p 0 - p 1) / 2 + (p 1 + (p 0 - p 1) / 2) = 1
      ring
    by_cases hbc : b + c = 0
    · have hbc' : p 1 + (p 0 - p 1) / 2 = 0 := hbc
      have hp0 : p = !₂[0, 0] := by
        apply ext_coords
        · change p 0 = 0; linarith
        · change p 1 = 0; linarith
      exact hp0 ▸ h00
    · have hbc_pos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
      let q : EuclideanSpace ℝ (Fin 2) :=
        (b / (b + c)) • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) +
          (c / (b + c)) • (!₂[2, 0] : EuclideanSpace ℝ (Fin 2))
      have hq : q ∈ s := hconv h11 h20 (div_nonneg hb hbc_pos.le)
        (div_nonneg hc hbc_pos.le) (by field_simp)
      have hp_eq : a • (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) + (b + c) • q = p := by
        apply ext_coords
        · change a * 0 + (b + c) * (b / (b + c) * 1 + c / (b + c) * 2) = p 0
          have hne : b + c ≠ 0 := hbc
          field_simp
          dsimp only [a, b, c]
          ring
        · change a * 0 + (b + c) * (b / (b + c) * 1 + c / (b + c) * 0) = p 1
          have hne : b + c ≠ 0 := hbc
          field_simp
          ring
      rw [← hp_eq]
      exact hconv h00 hq ha hbc_pos.le habc
  · refine convexHull_min ?_ convex_triSet
    intro p hp
    rcases hp with rfl | rfl | rfl <;> rw [vec2_mem_triSet_iff] <;> norm_num

private lemma norm_sub_sq_le_four_of_mem_triSet {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ triSet) (hq : q ∈ triSet) : ‖p - q‖ ^ 2 ≤ 4 := by
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  rw [norm_sub_sq_eq_coords]
  rcases le_total (p 0) (q 0) with hle | hle
  · have hdiff : q 0 - p 0 ≤ 2 - (p 1 + q 1) := by linarith
    have hnonneg : 0 ≤ q 0 - p 0 := by linarith
    have hp1_le : p 1 ≤ 1 := by linarith
    have hq1_le : q 1 ≤ 1 := by linarith
    nlinarith [sq_nonneg (q 0 - p 0)]
  · have hdiff : p 0 - q 0 ≤ 2 - (p 1 + q 1) := by linarith
    have hnonneg : 0 ≤ p 0 - q 0 := by linarith
    have hp1_le : p 1 ≤ 1 := by linarith
    have hq1_le : q 1 ≤ 1 := by linarith
    nlinarith [sq_nonneg (p 0 - q 0)]

private lemma norm_sub_le_two_of_mem_triSet {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ triSet) (hq : q ∈ triSet) : ‖p - q‖ ≤ 2 := by
  have hsq : ‖p - q‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    linarith [norm_sub_sq_le_four_of_mem_triSet hp hq]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private noncomputable def skLeftMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p 0 + p 1) / 2, (p 0 - p 1) / 2]

private noncomputable def skRightMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 + (p 0 - p 1) / 2, 1 - (p 0 + p 1) / 2]

private lemma skLeftMap_vec2 (x y : ℝ) :
    skLeftMap !₂[x, y] = !₂[(x + y) / 2, (x - y) / 2] := rfl

private lemma skRightMap_vec2 (x y : ℝ) :
    skRightMap !₂[x, y] = !₂[1 + (x - y) / 2, 1 - (x + y) / 2] := rfl

private lemma continuous_skLeftMap : Continuous skLeftMap :=
  continuous_vec2
    (((continuous_coord 0).add (continuous_coord 1)).div_const 2)
    (((continuous_coord 0).sub (continuous_coord 1)).div_const 2)

private lemma continuous_skRightMap : Continuous skRightMap :=
  continuous_vec2
    (continuous_const.add (((continuous_coord 0).sub (continuous_coord 1)).div_const 2))
    (continuous_const.sub (((continuous_coord 0).add (continuous_coord 1)).div_const 2))

private lemma skLeftMap_zero_zero : skLeftMap !₂[0, 0] = !₂[0, 0] := by
  rw [skLeftMap_vec2]; norm_num

private lemma skLeftMap_one_one : skLeftMap !₂[1, 1] = !₂[1, 0] := by
  rw [skLeftMap_vec2]; norm_num

private lemma skLeftMap_two_zero : skLeftMap !₂[2, 0] = !₂[1, 1] := by
  rw [skLeftMap_vec2]; norm_num

private lemma skRightMap_zero_zero : skRightMap !₂[0, 0] = !₂[1, 1] := by
  rw [skRightMap_vec2]; norm_num

private lemma skRightMap_one_one : skRightMap !₂[1, 1] = !₂[1, 0] := by
  rw [skRightMap_vec2]; norm_num

private lemma skRightMap_two_zero : skRightMap !₂[2, 0] = !₂[2, 0] := by
  rw [skRightMap_vec2]; norm_num

private lemma norm_skLeftMap_sub_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖skLeftMap p - skLeftMap q‖ ^ 2 = ‖p - q‖ ^ 2 / 2 := by
  rw [skLeftMap, skLeftMap, norm_vec2_sub_vec2_sq, norm_sub_sq_eq_coords]
  ring

private lemma norm_skRightMap_sub_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖skRightMap p - skRightMap q‖ ^ 2 = ‖p - q‖ ^ 2 / 2 := by
  rw [skRightMap, skRightMap, norm_vec2_sub_vec2_sq, norm_sub_sq_eq_coords]
  ring

private lemma norm_skLeftMap_sub_le (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖skLeftMap p - skLeftMap q‖ ≤ 3 / 4 * ‖p - q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [norm_skLeftMap_sub_sq]
  nlinarith [sq_nonneg ‖p - q‖]

private lemma norm_skRightMap_sub_le (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖skRightMap p - skRightMap q‖ ≤ 3 / 4 * ‖p - q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [norm_skRightMap_sub_sq]
  nlinarith [sq_nonneg ‖p - q‖]

private lemma skLeftMap_mem_triSet {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ triSet) :
    skLeftMap p ∈ triSet := by
  rcases hp with ⟨hp1, hp2, hp3⟩
  rw [skLeftMap, vec2_mem_triSet_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma skRightMap_mem_triSet {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ triSet) :
    skRightMap p ∈ triSet := by
  rcases hp with ⟨hp1, hp2, hp3⟩
  rw [skRightMap, vec2_mem_triSet_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma mem_triSet_decomp {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ triSet) :
    (∃ p ∈ triSet, skLeftMap p = q) ∨ (∃ p ∈ triSet, skRightMap p = q) := by
  rcases hq with ⟨hq1, hq2, hq3⟩
  rcases le_total (q 0) 1 with hle | hge
  · left
    refine ⟨!₂[q 0 + q 1, q 0 - q 1], ?_, ?_⟩
    · rw [vec2_mem_triSet_iff]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [skLeftMap_vec2]
      apply ext_coords
      · change ((q 0 + q 1) + (q 0 - q 1)) / 2 = q 0; ring
      · change ((q 0 + q 1) - (q 0 - q 1)) / 2 = q 1; ring
  · right
    refine ⟨!₂[q 0 - q 1, 2 - q 0 - q 1], ?_, ?_⟩
    · rw [vec2_mem_triSet_iff]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [skRightMap_vec2]
      apply ext_coords
      · change 1 + ((q 0 - q 1) - (2 - q 0 - q 1)) / 2 = q 0; ring
      · change 1 - ((q 0 - q 1) + (2 - q 0 - q 1)) / 2 = q 1; ring

/-! ### Finite polygonal approximations and uniform limit -/

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_of_nonpos {t : ℝ} (ht : t ≤ 0) : clampUnit t = 0 := by
  simp [clampUnit, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

private lemma clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnit t = 1 := by
  simp [clampUnit, min_eq_left ht]

private lemma clampUnit_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_min_one_sub_le (s t : ℝ) : |min 1 s - min 1 t| ≤ |s - t| := by
  rcases le_total 1 s with hs | hs <;> rcases le_total 1 t with ht | ht
  · rw [min_eq_left hs, min_eq_left ht, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left hs, min_eq_right ht, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hs, min_eq_left ht, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hs, min_eq_right ht]

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_clampUnit_sub_le (s t : ℝ) : |clampUnit s - clampUnit t| ≤ |s - t| :=
  (abs_max_zero_sub_le _ _).trans (abs_min_one_sub_le s t)

private noncomputable def skStep (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 2 then skLeftMap (f (2 * t)) else skRightMap (f (2 * t - 1))

private noncomputable def skApprox : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => !₂[2 * clampUnit t, 0]
  | n + 1, t => skStep (skApprox n) t

private lemma skApprox_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : skApprox n t = !₂[0, 0] := by
  induction n generalizing t with
  | zero => simp [skApprox, clampUnit_of_nonpos ht]
  | succ n ih =>
    simp only [skApprox, skStep]
    split_ifs with h
    · rw [ih (by linarith), skLeftMap_zero_zero]
    · linarith

private lemma skApprox_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : skApprox n t = !₂[2, 0] := by
  induction n generalizing t with
  | zero => simp [skApprox, clampUnit_of_one_le ht]
  | succ n ih =>
    simp only [skApprox, skStep]
    split_ifs with h
    · linarith
    · rw [ih (by linarith), skRightMap_two_zero]

private lemma continuous_skApprox (n : ℕ) : Continuous (skApprox n) := by
  induction n with
  | zero =>
    exact continuous_vec2 (continuous_const.mul continuous_clampUnit) continuous_const
  | succ n ih =>
    refine Continuous.if_le
      (continuous_skLeftMap.comp (ih.comp (continuous_const.mul continuous_id)))
      (continuous_skRightMap.comp
        (ih.comp ((continuous_const.mul continuous_id).sub continuous_const)))
      continuous_id continuous_const ?_
    intro t ht
    subst ht
    have h1 : skApprox n (2 * (1 / 2 : ℝ)) = !₂[2, 0] := skApprox_of_one_le n (by norm_num)
    have h0 : skApprox n (2 * (1 / 2 : ℝ) - 1) = !₂[0, 0] := skApprox_of_nonpos n (by norm_num)
    rw [h1, h0, skLeftMap_two_zero, skRightMap_zero_zero]

private lemma skApprox_mem_triSet (n : ℕ) (t : ℝ) : skApprox n t ∈ triSet := by
  induction n generalizing t with
  | zero =>
    rcases clampUnit_mem_Icc t with ⟨h0, h1⟩
    rw [skApprox, vec2_mem_triSet_iff]
    exact ⟨le_rfl, by linarith, by linarith⟩
  | succ n ih =>
    simp only [skApprox, skStep]
    split_ifs
    · exact skLeftMap_mem_triSet (ih (2 * t))
    · exact skRightMap_mem_triSet (ih (2 * t - 1))

private lemma norm_skStep_sub_le {f g : ℝ → EuclideanSpace ℝ (Fin 2)} {B : ℝ}
    (h : ∀ s, ‖f s - g s‖ ≤ B) (t : ℝ) : ‖skStep f t - skStep g t‖ ≤ 3 / 4 * B := by
  simp only [skStep]
  split_ifs
  · exact (norm_skLeftMap_sub_le _ _).trans (mul_le_mul_of_nonneg_left (h _) (by norm_num))
  · exact (norm_skRightMap_sub_le _ _).trans (mul_le_mul_of_nonneg_left (h _) (by norm_num))

private lemma norm_skApprox_succ_sub_le (n : ℕ) (t : ℝ) :
    ‖skApprox (n + 1) t - skApprox n t‖ ≤ 2 * (3 / 4 : ℝ) ^ n := by
  induction n generalizing t with
  | zero =>
    simpa using norm_sub_le_two_of_mem_triSet (skApprox_mem_triSet 1 t) (skApprox_mem_triSet 0 t)
  | succ n ih =>
    calc
      ‖skApprox (n + 2) t - skApprox (n + 1) t‖
        = ‖skStep (skApprox (n + 1)) t - skStep (skApprox n) t‖ := rfl
      _ ≤ 3 / 4 * (2 * (3 / 4 : ℝ) ^ n) := norm_skStep_sub_le ih t
      _ = 2 * (3 / 4 : ℝ) ^ (n + 1) := by ring

private lemma cauchySeq_skApprox (t : ℝ) : CauchySeq (fun n ↦ skApprox n t) := by
  refine cauchySeq_of_le_geometric (3 / 4 : ℝ) 2 (by norm_num) fun n ↦ ?_
  rw [dist_comm, dist_eq_norm]
  exact norm_skApprox_succ_sub_le n t

/-- The Sierpiński–Knopp space-filling curve $\mathbb{R} \to \mathbb{R}^2$, clamped at $0$ and $1$,
mapping $[0, 1]$ onto the right isosceles triangle $\mathrm{conv}\{(0, 0), (1, 1), (2, 0)\}$ of unit
area. -/
noncomputable def sierpinskiKnoppTriangle (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Filter.atTop.limUnder (fun n ↦ skApprox n t)

private lemma tendsto_skApprox (t : ℝ) :
    Filter.Tendsto (fun n ↦ skApprox n t) Filter.atTop (nhds (sierpinskiKnoppTriangle t)) :=
  (cauchySeq_skApprox t).tendsto_limUnder

private lemma norm_skApprox_sub_add_le (n k : ℕ) (t : ℝ) :
    ‖skApprox n t - skApprox (k + n) t‖ ≤ 8 * (3 / 4 : ℝ) ^ n - 8 * (3 / 4 : ℝ) ^ (k + n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k + 1 + n = (k + n) + 1 := by omega
    rw [hk]
    have htri : ‖skApprox n t - skApprox (k + n + 1) t‖ ≤
        ‖skApprox n t - skApprox (k + n) t‖ + ‖skApprox (k + n + 1) t - skApprox (k + n) t‖ := by
      have heq : skApprox n t - skApprox (k + n + 1) t =
          (skApprox n t - skApprox (k + n) t) - (skApprox (k + n + 1) t - skApprox (k + n) t) := by
        abel
      rw [heq]
      exact norm_sub_le _ _
    have hstep := norm_skApprox_succ_sub_le (k + n) t
    have hpow : (3 / 4 : ℝ) ^ (k + n + 1) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (k + n) := by
      rw [pow_succ, mul_comm]
    linarith

private lemma norm_skApprox_sub_triangle_le (n : ℕ) (t : ℝ) :
    ‖skApprox n t - sierpinskiKnoppTriangle t‖ ≤ 8 * (3 / 4 : ℝ) ^ n := by
  have htend : Filter.Tendsto (fun k ↦ ‖skApprox n t - skApprox (k + n) t‖) Filter.atTop
      (nhds ‖skApprox n t - sierpinskiKnoppTriangle t‖) :=
    (tendsto_const_nhds.sub ((Filter.tendsto_add_atTop_iff_nat n).mpr (tendsto_skApprox t))).norm
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
  have hpow_nonneg : 0 ≤ 8 * (3 / 4 : ℝ) ^ (k + n) := by positivity
  linarith [norm_skApprox_sub_add_le n k t]

private lemma tendstoUniformly_skApprox :
    TendstoUniformly skApprox sierpinskiKnoppTriangle Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 8 * (3 / 4 : ℝ) ^ n) Filter.atTop (nhds (8 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 8
  rw [mul_zero] at h0
  filter_upwards [(tendsto_order.mp h0).2 ε hε] with n hn t
  rw [dist_comm, dist_eq_norm]
  exact (norm_skApprox_sub_triangle_le n t).trans_lt hn

/-- The Sierpiński–Knopp triangle curve is continuous on $\mathbb{R}$. -/
theorem continuous_sierpinskiKnoppTriangle : Continuous sierpinskiKnoppTriangle :=
  tendstoUniformly_skApprox.continuous (Filter.Eventually.of_forall continuous_skApprox).frequently

/-- For $t \le 0$, `sierpinskiKnoppTriangle t = (0, 0)`. -/
theorem sierpinskiKnoppTriangle_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    sierpinskiKnoppTriangle t = !₂[0, 0] := by
  have h : (fun n ↦ skApprox n t) = fun _ ↦ (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) :=
    funext fun n ↦ skApprox_of_nonpos n ht
  exact tendsto_nhds_unique (tendsto_skApprox t) (h ▸ tendsto_const_nhds)

/-- For $1 \le t$, `sierpinskiKnoppTriangle t = (2, 0)`. -/
theorem sierpinskiKnoppTriangle_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    sierpinskiKnoppTriangle t = !₂[2, 0] := by
  have h : (fun n ↦ skApprox n t) = fun _ ↦ (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) :=
    funext fun n ↦ skApprox_of_one_le n ht
  exact tendsto_nhds_unique (tendsto_skApprox t) (h ▸ tendsto_const_nhds)

@[simp]
theorem sierpinskiKnoppTriangle_zero : sierpinskiKnoppTriangle 0 = !₂[0, 0] :=
  sierpinskiKnoppTriangle_of_nonpos le_rfl

@[simp]
theorem sierpinskiKnoppTriangle_one : sierpinskiKnoppTriangle 1 = !₂[2, 0] :=
  sierpinskiKnoppTriangle_of_one_le le_rfl

private lemma sierpinskiKnoppTriangle_left {t : ℝ} (ht : t ≤ 1 / 2) :
    sierpinskiKnoppTriangle t = skLeftMap (sierpinskiKnoppTriangle (2 * t)) := by
  have h1 : Filter.Tendsto (fun n ↦ skApprox (n + 1) t) Filter.atTop
      (nhds (sierpinskiKnoppTriangle t)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_skApprox t)
  have h2 : Filter.Tendsto (fun n ↦ skApprox (n + 1) t) Filter.atTop
      (nhds (skLeftMap (sierpinskiKnoppTriangle (2 * t)))) := by
    have heq : (fun n ↦ skApprox (n + 1) t) = fun n ↦ skLeftMap (skApprox n (2 * t)) := by
      funext n
      simp only [skApprox, skStep]
      split_ifs with h
      · rfl
      · linarith
    rw [heq]
    exact (continuous_skLeftMap.tendsto _).comp (tendsto_skApprox (2 * t))
  exact tendsto_nhds_unique h1 h2

@[simp]
theorem sierpinskiKnoppTriangle_half : sierpinskiKnoppTriangle 2⁻¹ = !₂[1, 1] := by
  rw [sierpinskiKnoppTriangle_left (by norm_num)]
  norm_num [sierpinskiKnoppTriangle_one, skLeftMap_two_zero]

private lemma sierpinskiKnoppTriangle_right {t : ℝ} (ht : 1 / 2 ≤ t) :
    sierpinskiKnoppTriangle t = skRightMap (sierpinskiKnoppTriangle (2 * t - 1)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [skRightMap_zero_zero]
  · have h1 : Filter.Tendsto (fun n ↦ skApprox (n + 1) t) Filter.atTop
        (nhds (sierpinskiKnoppTriangle t)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_skApprox t)
    have h2 : Filter.Tendsto (fun n ↦ skApprox (n + 1) t) Filter.atTop
        (nhds (skRightMap (sierpinskiKnoppTriangle (2 * t - 1)))) := by
      have heq : (fun n ↦ skApprox (n + 1) t) = fun n ↦ skRightMap (skApprox n (2 * t - 1)) := by
        funext n
        simp only [skApprox, skStep]
        split_ifs with h
        · linarith
        · rfl
      rw [heq]
      exact (continuous_skRightMap.tendsto _).comp (tendsto_skApprox (2 * t - 1))
    exact tendsto_nhds_unique h1 h2

private lemma sierpinskiKnoppTriangle_clampUnit (t : ℝ) :
    sierpinskiKnoppTriangle (clampUnit t) = sierpinskiKnoppTriangle t := by
  rcases le_total t 0 with ht0 | ht0
  · rw [clampUnit_of_nonpos ht0, sierpinskiKnoppTriangle_zero,
      sierpinskiKnoppTriangle_of_nonpos ht0]
  · rcases le_total 1 t with ht1 | ht1
    · rw [clampUnit_of_one_le ht1, sierpinskiKnoppTriangle_one,
        sierpinskiKnoppTriangle_of_one_le ht1]
    · rw [clampUnit_of_mem_Icc ⟨ht0, ht1⟩]

private lemma sierpinskiKnoppTriangle_mem_triSet (t : ℝ) :
    sierpinskiKnoppTriangle t ∈ triSet :=
  isClosed_triSet.mem_of_tendsto (tendsto_skApprox t)
    (Filter.Eventually.of_forall fun n ↦ skApprox_mem_triSet n t)

/-! ### Surjectivity onto $\mathrm{conv}\{(0, 0), (1, 1), (2, 0)\}$ -/

private lemma exists_image_sierpinskiKnoppTriangle_approx :
    ∀ (n : ℕ) {q : EuclideanSpace ℝ (Fin 2)}, q ∈ triSet →
      ∃ r ∈ sierpinskiKnoppTriangle '' Set.Icc (0 : ℝ) 1, ‖q - r‖ ≤ 2 * (3 / 4 : ℝ) ^ n
  | 0, q, hq =>
    ⟨!₂[0, 0], ⟨0, ⟨le_rfl, zero_le_one⟩, sierpinskiKnoppTriangle_zero⟩, by
      simpa using norm_sub_le_two_of_mem_triSet hq (sierpinskiKnoppTriangle_zero ▸
        sierpinskiKnoppTriangle_mem_triSet 0)⟩
  | n + 1, q, hq => by
    rcases mem_triSet_decomp hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rcases exists_image_sierpinskiKnoppTriangle_approx n hp with ⟨r', ⟨u, hu, rfl⟩, hr'⟩
      refine ⟨skLeftMap (sierpinskiKnoppTriangle u), ⟨u / 2, ⟨by linarith [hu.1],
        by linarith [hu.2]⟩, ?_⟩, ?_⟩
      · have hu2 : u / 2 ≤ 1 / 2 := by linarith [hu.2]
        rw [sierpinskiKnoppTriangle_left hu2]
        ring_nf
      · calc
          ‖skLeftMap p - skLeftMap (sierpinskiKnoppTriangle u)‖
            ≤ 3 / 4 * ‖p - sierpinskiKnoppTriangle u‖ := norm_skLeftMap_sub_le _ _
          _ ≤ 3 / 4 * (2 * (3 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hr' (by norm_num)
          _ = 2 * (3 / 4 : ℝ) ^ (n + 1) := by ring
    · rcases exists_image_sierpinskiKnoppTriangle_approx n hp with ⟨r', ⟨u, hu, rfl⟩, hr'⟩
      refine ⟨skRightMap (sierpinskiKnoppTriangle u), ⟨(u + 1) / 2, ⟨by linarith [hu.1],
        by linarith [hu.2]⟩, ?_⟩, ?_⟩
      · have hu2 : 1 / 2 ≤ (u + 1) / 2 := by linarith [hu.1]
        rw [sierpinskiKnoppTriangle_right hu2]
        ring_nf
      · calc
          ‖skRightMap p - skRightMap (sierpinskiKnoppTriangle u)‖
            ≤ 3 / 4 * ‖p - sierpinskiKnoppTriangle u‖ := norm_skRightMap_sub_le _ _
          _ ≤ 3 / 4 * (2 * (3 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hr' (by norm_num)
          _ = 2 * (3 / 4 : ℝ) ^ (n + 1) := by ring

/-- The Sierpiński–Knopp triangle curve maps $[0, 1]$ surjectively onto the right isosceles triangle
$\mathrm{conv}\{(0, 0), (1, 1), (2, 0)\}$. -/
theorem image_sierpinskiKnoppTriangle_Icc :
    sierpinskiKnoppTriangle '' Set.Icc 0 1 =
      convexHull ℝ ({!₂[0, 0], !₂[1, 1], !₂[2, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← triSet_eq_convexHull]
  apply Set.Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    exact sierpinskiKnoppTriangle_mem_triSet t
  · intro q hq
    have hclosed : IsClosed (sierpinskiKnoppTriangle '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image continuous_sierpinskiKnoppTriangle).isClosed
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 2 * (3 / 4 : ℝ) ^ n) Filter.atTop (nhds (2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
    rw [mul_zero] at h0
    rcases ((tendsto_order.mp h0).2 ε hε).exists with ⟨n, hn⟩
    rcases exists_image_sierpinskiKnoppTriangle_approx n hq with ⟨r, hr, hdist⟩
    exact ⟨r, hr, (dist_eq_norm q r).symm ▸ hdist.trans_lt hn⟩

/-! ### Sharp square-linear ratio bound $\le 4$ on `sierpinskiKnoppTriangle` -/

private lemma norm_sierpinskiKnoppTriangle_endpoints_approx :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖sierpinskiKnoppTriangle t - !₂[0, 0]‖ ^ 2 ≤ 4 * t + 4 * (1 / 2 : ℝ) ^ n ∧
      ‖sierpinskiKnoppTriangle t - !₂[2, 0]‖ ^ 2 ≤ 4 * (1 - t) + 4 * (1 / 2 : ℝ) ^ n
  | 0, t, ht => by
    have hmem := sierpinskiKnoppTriangle_mem_triSet t
    have h0 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ triSet :=
      sierpinskiKnoppTriangle_zero ▸ sierpinskiKnoppTriangle_mem_triSet 0
    have h2 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ triSet :=
      sierpinskiKnoppTriangle_one ▸ sierpinskiKnoppTriangle_mem_triSet 1
    have hb0 := norm_sub_sq_le_four_of_mem_triSet hmem h0
    have hb2 := norm_sub_sq_le_four_of_mem_triSet hmem h2
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  | n + 1, t, ht => by
    rcases le_total t (1 / 2) with hle | hge
    · have h2t : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      rcases norm_sierpinskiKnoppTriangle_endpoints_approx n h2t with ⟨ih0, ih2⟩
      have hleft := sierpinskiKnoppTriangle_left hle
      constructor
      · rw [hleft, ← skLeftMap_zero_zero, norm_skLeftMap_sub_sq]
        have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
        linarith
      · have h11 : ‖sierpinskiKnoppTriangle t - !₂[1, 1]‖ ^ 2 ≤
            2 - 4 * t + 4 * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [hleft, ← skLeftMap_two_zero, norm_skLeftMap_sub_sq]
          have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
          linarith
        rcases sierpinskiKnoppTriangle_mem_triSet t with ⟨_, hyx, _⟩
        rw [norm_sub_vec2_sq] at h11 ⊢
        nlinarith
    · have h2t : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rcases norm_sierpinskiKnoppTriangle_endpoints_approx n h2t with ⟨ih0, ih2⟩
      have hright := sierpinskiKnoppTriangle_right hge
      constructor
      · have h11 : ‖sierpinskiKnoppTriangle t - !₂[1, 1]‖ ^ 2 ≤
            4 * t - 2 + 4 * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [hright, ← skRightMap_zero_zero, norm_skRightMap_sub_sq]
          have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
          linarith
        rcases sierpinskiKnoppTriangle_mem_triSet t with ⟨_, _, hsum⟩
        rw [norm_sub_vec2_sq] at h11 ⊢
        nlinarith
      · rw [hright, ← skRightMap_two_zero, norm_skRightMap_sub_sq]
        have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
        linarith

private lemma norm_sierpinskiKnoppTriangle_sub_zero_zero_sq_le {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖sierpinskiKnoppTriangle t - !₂[0, 0]‖ ^ 2 ≤ 4 * t :=
  le_of_forall_pow_two_add fun n ↦ (norm_sierpinskiKnoppTriangle_endpoints_approx n ht).1

private lemma norm_sierpinskiKnoppTriangle_sub_two_zero_sq_le {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖sierpinskiKnoppTriangle t - !₂[2, 0]‖ ^ 2 ≤ 4 * (1 - t) :=
  le_of_forall_pow_two_add fun n ↦ (norm_sierpinskiKnoppTriangle_endpoints_approx n ht).2

private lemma quarter_Q0_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    ∃ u y : ℝ, 0 ≤ y ∧ y ≤ u ∧ u ≤ 1 ∧
      sierpinskiKnoppTriangle s = !₂[1 - u, y] ∧ u ^ 2 + y ^ 2 ≤ 1 - 4 * s := by
  have h1 : s ≤ 1 / 2 := by linarith
  have h2 : 2 * s ≤ 1 / 2 := by linarith
  have h4 : 4 * s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let w := sierpinskiKnoppTriangle (4 * s)
  have hw_eq : sierpinskiKnoppTriangle (2 * (2 * s)) = w :=
    congrArg sierpinskiKnoppTriangle (by ring)
  rcases (show w ∈ triSet from sierpinskiKnoppTriangle_mem_triSet (4 * s)) with ⟨hw1, hw2, hw3⟩
  have hform : sierpinskiKnoppTriangle s = !₂[1 - (1 - w 0 / 2), w 1 / 2] := by
    rw [sierpinskiKnoppTriangle_left h1, sierpinskiKnoppTriangle_left h2, hw_eq]
    apply ext_coords
    · change ((w 0 + w 1) / 2 + (w 0 - w 1) / 2) / 2 = 1 - (1 - w 0 / 2); ring
    · change ((w 0 + w 1) / 2 - (w 0 - w 1) / 2) / 2 = w 1 / 2; ring
  have hend : ‖w - !₂[2, 0]‖ ^ 2 ≤ 4 * (1 - 4 * s) :=
    norm_sierpinskiKnoppTriangle_sub_two_zero_sq_le h4
  rw [norm_sub_vec2_sq] at hend
  exact ⟨1 - w 0 / 2, w 1 / 2, by linarith, by linarith, by linarith, hform, by nlinarith⟩

private lemma quarter_Q1_bounds {s : ℝ} (hs0 : 1 / 4 ≤ s) (hs1 : s ≤ 1 / 2) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      sierpinskiKnoppTriangle s = !₂[1 - a, 1 - b] ∧ a ^ 2 + b ^ 2 ≤ 2 - 4 * s := by
  have h2 : 1 / 2 ≤ 2 * s := by linarith
  have h4 : 4 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let w := sierpinskiKnoppTriangle (4 * s - 1)
  have hw_eq : sierpinskiKnoppTriangle (2 * (2 * s) - 1) = w :=
    congrArg sierpinskiKnoppTriangle (by ring)
  rcases (show w ∈ triSet from sierpinskiKnoppTriangle_mem_triSet (4 * s - 1)) with ⟨hw1, hw2, hw3⟩
  have hform : sierpinskiKnoppTriangle s = !₂[1 - w 1 / 2, 1 - (1 - w 0 / 2)] := by
    rw [sierpinskiKnoppTriangle_left hs1, sierpinskiKnoppTriangle_right h2, hw_eq]
    apply ext_coords
    · change ((1 + (w 0 - w 1) / 2) + (1 - (w 0 + w 1) / 2)) / 2 = 1 - w 1 / 2; ring
    · change ((1 + (w 0 - w 1) / 2) - (1 - (w 0 + w 1) / 2)) / 2 = 1 - (1 - w 0 / 2); ring
  have hend : ‖w - !₂[2, 0]‖ ^ 2 ≤ 4 * (1 - (4 * s - 1)) :=
    norm_sierpinskiKnoppTriangle_sub_two_zero_sq_le h4
  rw [norm_sub_vec2_sq] at hend
  exact ⟨w 1 / 2, 1 - w 0 / 2, by linarith, by linarith, by linarith, hform, by nlinarith⟩

private lemma quarter_Q2_bounds {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 3 / 4) :
    ∃ c d : ℝ, 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧
      sierpinskiKnoppTriangle t = !₂[1 + c, 1 - d] ∧ c ^ 2 + d ^ 2 ≤ 4 * t - 2 := by
  have h2 : 2 * t - 1 ≤ 1 / 2 := by linarith
  have h4 : 4 * t - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let w := sierpinskiKnoppTriangle (4 * t - 2)
  have hw_eq : sierpinskiKnoppTriangle (2 * (2 * t - 1)) = w :=
    congrArg sierpinskiKnoppTriangle (by ring)
  rcases (show w ∈ triSet from sierpinskiKnoppTriangle_mem_triSet (4 * t - 2)) with ⟨hw1, hw2, hw3⟩
  have hform : sierpinskiKnoppTriangle t = !₂[1 + w 1 / 2, 1 - w 0 / 2] := by
    rw [sierpinskiKnoppTriangle_right ht0, sierpinskiKnoppTriangle_left h2, hw_eq]
    apply ext_coords
    · change 1 + ((w 0 + w 1) / 2 - (w 0 - w 1) / 2) / 2 = 1 + w 1 / 2; ring
    · change 1 - ((w 0 + w 1) / 2 + (w 0 - w 1) / 2) / 2 = 1 - w 0 / 2; ring
  have hend : ‖w - !₂[0, 0]‖ ^ 2 ≤ 4 * (4 * t - 2) :=
    norm_sierpinskiKnoppTriangle_sub_zero_zero_sq_le h4
  rw [norm_sub_vec2_sq] at hend
  exact ⟨w 1 / 2, w 0 / 2, by linarith, by linarith, by linarith, hform, by nlinarith⟩

private lemma quarter_Q3_bounds {t : ℝ} (ht0 : 3 / 4 ≤ t) (ht1 : t ≤ 1) :
    ∃ c y : ℝ, 0 ≤ y ∧ y ≤ c ∧ c ≤ 1 ∧
      sierpinskiKnoppTriangle t = !₂[1 + c, y] ∧ c ^ 2 + y ^ 2 ≤ 4 * t - 3 := by
  have h1 : 1 / 2 ≤ t := by linarith
  have h2 : 1 / 2 ≤ 2 * t - 1 := by linarith
  have h4 : 4 * t - 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let w := sierpinskiKnoppTriangle (4 * t - 3)
  have hw_eq : sierpinskiKnoppTriangle (2 * (2 * t - 1) - 1) = w :=
    congrArg sierpinskiKnoppTriangle (by ring)
  rcases (show w ∈ triSet from sierpinskiKnoppTriangle_mem_triSet (4 * t - 3)) with ⟨hw1, hw2, hw3⟩
  have hform : sierpinskiKnoppTriangle t = !₂[1 + w 0 / 2, w 1 / 2] := by
    rw [sierpinskiKnoppTriangle_right h1, sierpinskiKnoppTriangle_right h2, hw_eq]
    apply ext_coords
    · change 1 + ((1 + (w 0 - w 1) / 2) - (1 - (w 0 + w 1) / 2)) / 2 = 1 + w 0 / 2; ring
    · change 1 - ((1 + (w 0 - w 1) / 2) + (1 - (w 0 + w 1) / 2)) / 2 = w 1 / 2; ring
  have hend : ‖w - !₂[0, 0]‖ ^ 2 ≤ 4 * (4 * t - 3) :=
    norm_sierpinskiKnoppTriangle_sub_zero_zero_sq_le h4
  rw [norm_sub_vec2_sq] at hend
  exact ⟨w 0 / 2, w 1 / 2, by linarith, by linarith, by linarith, hform, by nlinarith⟩

private lemma norm_sierpinskiKnoppTriangle_cross_half {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    ‖sierpinskiKnoppTriangle s - sierpinskiKnoppTriangle t‖ ^ 2 ≤ 4 * (t - s) := by
  rcases le_total s (1 / 4) with hsQ | hsQ <;> rcases le_total t (3 / 4) with htQ | htQ
  · rcases quarter_Q0_bounds hs0 hsQ with ⟨u₁, y₁, hy₁, hyu₁, hu₁, hps, hsq₁⟩
    rcases quarter_Q2_bounds ht0 htQ with ⟨c₂, d₂, hc₂, hcd₂, hd₂, hpt, hsq₂⟩
    rw [hps, hpt, norm_vec2_sub_vec2_sq]
    have hprod : u₁ * c₂ ≤ d₂ := by nlinarith
    have hy1d : 0 ≤ y₁ * (1 - d₂) := mul_nonneg hy₁ (by linarith)
    nlinarith
  · rcases quarter_Q0_bounds hs0 hsQ with ⟨u₁, y₁, hy₁, hyu₁, hu₁, hps, hsq₁⟩
    rcases quarter_Q3_bounds htQ ht1 with ⟨c₂, y₂, hy₂, hyc₂, hc₂, hpt, hsq₂⟩
    rw [hps, hpt, norm_vec2_sub_vec2_sq]
    have hprod : u₁ * c₂ ≤ 1 := by nlinarith
    have hyy : 0 ≤ y₁ * y₂ := mul_nonneg hy₁ hy₂
    nlinarith
  · rcases quarter_Q1_bounds hsQ hs1 with ⟨a₁, b₁, ha₁, hab₁, hb₁, hps, hsq₁⟩
    rcases quarter_Q2_bounds ht0 htQ with ⟨c₂, d₂, hc₂, hcd₂, hd₂, hpt, hsq₂⟩
    rw [hps, hpt, norm_vec2_sub_vec2_sq]
    have hprod : a₁ * c₂ ≤ b₁ * d₂ := mul_le_mul hab₁ hcd₂ hc₂ (ha₁.trans hab₁)
    nlinarith
  · rcases quarter_Q1_bounds hsQ hs1 with ⟨a₁, b₁, ha₁, hab₁, hb₁, hps, hsq₁⟩
    rcases quarter_Q3_bounds htQ ht1 with ⟨c₂, y₂, hy₂, hyc₂, hc₂, hpt, hsq₂⟩
    rw [hps, hpt, norm_vec2_sub_vec2_sq]
    have hprod : a₁ * c₂ ≤ b₁ := by nlinarith
    have hyb : 0 ≤ y₂ * (1 - b₁) := mul_nonneg hy₂ (by linarith)
    nlinarith

private lemma norm_sierpinskiKnoppTriangle_sub_sq_approx :
    ∀ (n : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 →
      ‖sierpinskiKnoppTriangle s - sierpinskiKnoppTriangle t‖ ^ 2 ≤
        4 * (t - s) + 4 * (1 / 2 : ℝ) ^ n
  | 0, s, t, hs, hst, ht => by
    have hb := norm_sub_sq_le_four_of_mem_triSet (sierpinskiKnoppTriangle_mem_triSet s)
      (sierpinskiKnoppTriangle_mem_triSet t)
    linarith
  | n + 1, s, t, hs, hst, ht => by
    by_cases ht2 : t ≤ 1 / 2
    · have hs2 : s ≤ 1 / 2 := hst.trans ht2
      have ih := norm_sierpinskiKnoppTriangle_sub_sq_approx n
        (show 0 ≤ 2 * s by linarith) (show 2 * s ≤ 2 * t by linarith) (by linarith)
      rw [sierpinskiKnoppTriangle_left hs2, sierpinskiKnoppTriangle_left ht2, norm_skLeftMap_sub_sq]
      have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
      linarith
    · by_cases hs2 : 1 / 2 ≤ s
      · have ht2' : 1 / 2 ≤ t := hs2.trans hst
        have ih := norm_sierpinskiKnoppTriangle_sub_sq_approx n
          (show 0 ≤ 2 * s - 1 by linarith) (show 2 * s - 1 ≤ 2 * t - 1 by linarith) (by linarith)
        rw [sierpinskiKnoppTriangle_right hs2, sierpinskiKnoppTriangle_right ht2',
          norm_skRightMap_sub_sq]
        have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
        linarith
      · have hs_le : s ≤ 1 / 2 := le_of_not_ge hs2
        have ht_ge : 1 / 2 ≤ t := le_of_not_ge ht2
        have hcross := norm_sierpinskiKnoppTriangle_cross_half hs hs_le ht_ge ht
        have hpow_nonneg : 0 ≤ 4 * (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith

/-- The Sierpiński–Knopp triangle curve satisfies the global square-linear ratio bound
$\|S(s) - S(t)\|^2 \le 4 |s - t|$ for all $s, t \in \mathbb{R}$. -/
theorem norm_sierpinskiKnoppTriangle_sub_sq_le (s t : ℝ) :
    ‖sierpinskiKnoppTriangle s - sierpinskiKnoppTriangle t‖ ^ 2 ≤ 4 * |s - t| := by
  have hIcc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, u ≤ v →
      ‖sierpinskiKnoppTriangle u - sierpinskiKnoppTriangle v‖ ^ 2 ≤ 4 * (v - u) :=
    fun u hu v hv huv ↦ le_of_forall_pow_two_add fun n ↦
      norm_sierpinskiKnoppTriangle_sub_sq_approx n hu.1 huv hv.2
  rw [← sierpinskiKnoppTriangle_clampUnit s, ← sierpinskiKnoppTriangle_clampUnit t]
  have hs := clampUnit_mem_Icc s
  have ht := clampUnit_mem_Icc t
  have hclamp := abs_clampUnit_sub_le s t
  rcases le_total (clampUnit s) (clampUnit t) with hle | hle
  · calc
      ‖sierpinskiKnoppTriangle (clampUnit s) - sierpinskiKnoppTriangle (clampUnit t)‖ ^ 2
        ≤ 4 * (clampUnit t - clampUnit s) := hIcc _ hs _ ht hle
      _ = 4 * |clampUnit s - clampUnit t| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      _ ≤ 4 * |s - t| := by linarith
  · calc
      ‖sierpinskiKnoppTriangle (clampUnit s) - sierpinskiKnoppTriangle (clampUnit t)‖ ^ 2
        = ‖sierpinskiKnoppTriangle (clampUnit t) - sierpinskiKnoppTriangle (clampUnit s)‖ ^ 2 := by
        rw [norm_sub_rev]
      _ ≤ 4 * (clampUnit s - clampUnit t) := hIcc _ ht _ hs hle
      _ = 4 * |clampUnit s - clampUnit t| := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      _ ≤ 4 * |s - t| := by linarith

/-- The square-linear ratio bound $4$ is attained on $[0, 1]$ between $t = 0$ and $t = 1 / 2$ (as
well as between $t = 0$ and $t = 1$). -/
theorem norm_sierpinskiKnoppTriangle_half_sub_zero_sq :
    ‖sierpinskiKnoppTriangle (1 / 2) - sierpinskiKnoppTriangle 0‖ ^ 2 = 4 * |(1 / 2 : ℝ) - 0| := by
  rw [one_div, sierpinskiKnoppTriangle_half, sierpinskiKnoppTriangle_zero, norm_vec2_sub_vec2_sq]
  norm_num

/-- On $[0, 1]$, $(0, 0)$ is visited by `sierpinskiKnoppTriangle` uniquely at $t = 0$. -/
theorem sierpinskiKnoppTriangle_eq_zero_zero_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppTriangle t = !₂[0, 0] ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sierpinskiKnoppTriangle_zero⟩
  have hb := norm_sierpinskiKnoppTriangle_sub_two_zero_sq_le ht
  rw [h, norm_vec2_sub_vec2_sq] at hb
  linarith [ht.1]

/-- On $[0, 1]$, $(1, 1)$ is visited by `sierpinskiKnoppTriangle` uniquely at $t = 1 / 2$. -/
theorem sierpinskiKnoppTriangle_eq_one_one_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppTriangle t = !₂[1, 1] ↔ t = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hb0 := norm_sierpinskiKnoppTriangle_sub_zero_zero_sq_le ht
  have hb2 := norm_sierpinskiKnoppTriangle_sub_two_zero_sq_le ht
  rw [h, norm_vec2_sub_vec2_sq] at hb0 hb2
  linarith

/-- On $[0, 1]$, $(2, 0)$ is visited by `sierpinskiKnoppTriangle` uniquely at $t = 1$. -/
theorem sierpinskiKnoppTriangle_eq_two_zero_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppTriangle t = !₂[2, 0] ↔ t = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sierpinskiKnoppTriangle_one⟩
  have hb := norm_sierpinskiKnoppTriangle_sub_zero_zero_sq_le ht
  rw [h, norm_vec2_sub_vec2_sq] at hb
  linarith [ht.2]

/-! ### The $1$-periodic closed Sierpiński–Knopp unit-square Peano loop -/

private noncomputable def sqUpperMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p 0 - p 1) / 2, (p 0 + p 1) / 2]

private noncomputable def sqLowerMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - (p 0 - p 1) / 2, 1 - (p 0 + p 1) / 2]

private lemma sqUpperMap_vec2 (x y : ℝ) :
    sqUpperMap !₂[x, y] = !₂[(x - y) / 2, (x + y) / 2] := rfl

private lemma sqLowerMap_vec2 (x y : ℝ) :
    sqLowerMap !₂[x, y] = !₂[1 - (x - y) / 2, 1 - (x + y) / 2] := rfl

private lemma sqLowerMap_eq_sub (p : EuclideanSpace ℝ (Fin 2)) :
    sqLowerMap p = !₂[1, 1] - sqUpperMap p := by
  rw [sqLowerMap, sqUpperMap, vec2_sub_vec2]

private lemma continuous_sqUpperMap : Continuous sqUpperMap :=
  continuous_vec2
    (((continuous_coord 0).sub (continuous_coord 1)).div_const 2)
    (((continuous_coord 0).add (continuous_coord 1)).div_const 2)

private lemma continuous_sqLowerMap : Continuous sqLowerMap :=
  continuous_vec2
    (continuous_const.sub (((continuous_coord 0).sub (continuous_coord 1)).div_const 2))
    (continuous_const.sub (((continuous_coord 0).add (continuous_coord 1)).div_const 2))

private lemma norm_sqUpperMap_sub_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖sqUpperMap p - sqUpperMap q‖ ^ 2 = ‖p - q‖ ^ 2 / 2 := by
  rw [sqUpperMap, sqUpperMap, norm_vec2_sub_vec2_sq, norm_sub_sq_eq_coords]
  ring

private lemma norm_sqLowerMap_sub_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖sqLowerMap p - sqLowerMap q‖ ^ 2 = ‖p - q‖ ^ 2 / 2 := by
  rw [sqLowerMap, sqLowerMap, norm_vec2_sub_vec2_sq, norm_sub_sq_eq_coords]
  ring

private noncomputable def loopFund (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 2 then sqUpperMap (sierpinskiKnoppTriangle (2 * t))
  else sqLowerMap (sierpinskiKnoppTriangle (2 * t - 1))

private lemma loopFund_zero : loopFund 0 = !₂[0, 0] := by
  norm_num [loopFund, sqUpperMap_vec2]

private lemma loopFund_one : loopFund 1 = !₂[0, 0] := by
  norm_num [loopFund, sqLowerMap_vec2]

private lemma continuous_loopFund : Continuous loopFund := by
  refine Continuous.if_le
    (continuous_sqUpperMap.comp
      (continuous_sierpinskiKnoppTriangle.comp (continuous_const.mul continuous_id)))
    (continuous_sqLowerMap.comp (continuous_sierpinskiKnoppTriangle.comp
      ((continuous_const.mul continuous_id).sub continuous_const)))
    continuous_id continuous_const ?_
  intro t ht
  subst ht
  norm_num [sqUpperMap_vec2, sqLowerMap_vec2]

/-- The $1$-periodic closed Sierpiński–Knopp unit-square Peano loop $\mathbb{R} \to \mathbb{R}^2$,
glueing two half-square copies of `sierpinskiKnoppTriangle` along the diagonal $(0, 0)$–$(1, 1)$. -/
noncomputable def sierpinskiKnoppSquareLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  loopFund (Int.fract t)

/-- The Sierpiński–Knopp unit-square loop is continuous on $\mathbb{R}$. -/
theorem continuous_sierpinskiKnoppSquareLoop : Continuous sierpinskiKnoppSquareLoop :=
  continuous_loopFund.continuousOn.comp_fract'' (loopFund_zero.trans loopFund_one.symm)

/-- The Sierpiński–Knopp unit-square loop is $1$-periodic. -/
theorem periodic_sierpinskiKnoppSquareLoop : Function.Periodic sierpinskiKnoppSquareLoop 1 := by
  intro t
  simp [sierpinskiKnoppSquareLoop, Int.fract_add_one]

/-- Shifting the argument of `sierpinskiKnoppSquareLoop` by $1$ leaves the value unchanged. -/
theorem sierpinskiKnoppSquareLoop_add_one (t : ℝ) :
    sierpinskiKnoppSquareLoop (t + 1) = sierpinskiKnoppSquareLoop t :=
  periodic_sierpinskiKnoppSquareLoop t

/-- Shifting the argument of `sierpinskiKnoppSquareLoop` by an integer leaves the value
unchanged. -/
theorem sierpinskiKnoppSquareLoop_add_int (t : ℝ) (k : ℤ) :
    sierpinskiKnoppSquareLoop (t + k) = sierpinskiKnoppSquareLoop t := by
  simpa [mul_one] using periodic_sierpinskiKnoppSquareLoop.int_mul k t

private lemma sierpinskiKnoppSquareLoop_eq_loopFund {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppSquareLoop t = loopFund t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [sierpinskiKnoppSquareLoop, loopFund_zero, loopFund_one]
  · simp [sierpinskiKnoppSquareLoop, Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]

private lemma sierpinskiKnoppSquareLoop_of_mem_first_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    sierpinskiKnoppSquareLoop t = sqUpperMap (sierpinskiKnoppTriangle (2 * t)) := by
  rw [sierpinskiKnoppSquareLoop_eq_loopFund ⟨ht0, ht1.trans (by norm_num)⟩]
  simp only [loopFund]
  split_ifs with h
  · rfl
  · linarith

private lemma sierpinskiKnoppSquareLoop_of_mem_second_half {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    sierpinskiKnoppSquareLoop t = sqLowerMap (sierpinskiKnoppTriangle (2 * t - 1)) := by
  rw [sierpinskiKnoppSquareLoop_eq_loopFund ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht0, ht1⟩]
  rcases eq_or_lt_of_le ht0 with rfl | hlt
  · norm_num [loopFund, sqUpperMap_vec2, sqLowerMap_vec2]
  · simp only [loopFund]
    split_ifs with h
    · linarith
    · rfl

private lemma sierpinskiKnoppSquareLoop_add_half_of_mem_first_half {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    sierpinskiKnoppSquareLoop (u + 1 / 2) = !₂[1, 1] - sierpinskiKnoppSquareLoop u := by
  rw [sierpinskiKnoppSquareLoop_of_mem_second_half (by linarith) (by linarith),
    sierpinskiKnoppSquareLoop_of_mem_first_half hu0 hu1]
  have heq : 2 * (u + 1 / 2) - 1 = 2 * u := by ring
  rw [heq, sqLowerMap_eq_sub]

/-- Half-period central symmetry of `sierpinskiKnoppSquareLoop` with respect to the center
$(1/2, 1/2)$ of the unit square. -/
theorem sierpinskiKnoppSquareLoop_add_half (t : ℝ) :
    sierpinskiKnoppSquareLoop (t + 1 / 2) = !₂[1, 1] - sierpinskiKnoppSquareLoop t := by
  set u := Int.fract t with hu_def
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u < 1 := Int.fract_lt_one t
  have htu : t = u + ⌊t⌋ := (Int.fract_add_floor t).symm
  have hlhs : sierpinskiKnoppSquareLoop (t + 1 / 2) = sierpinskiKnoppSquareLoop (u + 1 / 2) := by
    have heq : t + 1 / 2 = (u + 1 / 2) + ⌊t⌋ := by linarith
    rw [heq, sierpinskiKnoppSquareLoop_add_int]
  have hrhs : sierpinskiKnoppSquareLoop t = sierpinskiKnoppSquareLoop u := by
    rw [htu, sierpinskiKnoppSquareLoop_add_int]
  rw [hlhs, hrhs]
  rcases le_total u (1 / 2) with hle | hge
  · exact sierpinskiKnoppSquareLoop_add_half_of_mem_first_half hu0 hle
  · set v := u - 1 / 2 with hv_def
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 / 2 := by linarith
    have huv : u + 1 / 2 = v + 1 := by linarith
    have huv' : u = v + 1 / 2 := by linarith
    rw [huv, sierpinskiKnoppSquareLoop_add_one, huv',
      sierpinskiKnoppSquareLoop_add_half_of_mem_first_half hv0 hv1, sub_sub_cancel]

private lemma norm_sierpinskiKnoppSquareLoop_add_half_eq (s t : ℝ) :
    ‖sierpinskiKnoppSquareLoop (s + 1 / 2) - sierpinskiKnoppSquareLoop (t + 1 / 2)‖ =
      ‖sierpinskiKnoppSquareLoop s - sierpinskiKnoppSquareLoop t‖ := by
  rw [sierpinskiKnoppSquareLoop_add_half, sierpinskiKnoppSquareLoop_add_half,
    sub_sub_sub_cancel_left, norm_sub_rev]

private lemma norm_sierpinskiKnoppSquareLoop_shift_half_nat (n : ℕ) (s t : ℝ) :
    ‖sierpinskiKnoppSquareLoop (s + (n : ℝ) / 2) - sierpinskiKnoppSquareLoop (t + (n : ℝ) / 2)‖ =
      ‖sierpinskiKnoppSquareLoop s - sierpinskiKnoppSquareLoop t‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hs : s + ((k + 1 : ℕ) : ℝ) / 2 = (s + (k : ℝ) / 2) + 1 / 2 := by push_cast; ring
    have ht : t + ((k + 1 : ℕ) : ℝ) / 2 = (t + (k : ℝ) / 2) + 1 / 2 := by push_cast; ring
    rw [hs, ht, norm_sierpinskiKnoppSquareLoop_add_half_eq, ih]

private lemma norm_sierpinskiKnoppSquareLoop_shift_half_mul (m : ℤ) (s t : ℝ) :
    ‖sierpinskiKnoppSquareLoop (s + (m : ℝ) / 2) - sierpinskiKnoppSquareLoop (t + (m : ℝ) / 2)‖ =
      ‖sierpinskiKnoppSquareLoop s - sierpinskiKnoppSquareLoop t‖ := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · push_cast
    exact norm_sierpinskiKnoppSquareLoop_shift_half_nat n s t
  · have h := norm_sierpinskiKnoppSquareLoop_shift_half_nat n
      (s + ((-(n : ℤ) : ℤ) : ℝ) / 2) (t + ((-(n : ℤ) : ℤ) : ℝ) / 2)
    have hs : s + ((-(n : ℤ) : ℤ) : ℝ) / 2 + (n : ℝ) / 2 = s := by push_cast; ring
    have ht : t + ((-(n : ℤ) : ℤ) : ℝ) / 2 + (n : ℝ) / 2 = t := by push_cast; ring
    rw [hs, ht] at h
    exact h.symm

@[simp]
theorem sierpinskiKnoppSquareLoop_zero : sierpinskiKnoppSquareLoop 0 = !₂[0, 0] := by
  rw [sierpinskiKnoppSquareLoop_eq_loopFund ⟨le_rfl, zero_le_one⟩, loopFund_zero]

@[simp]
theorem sierpinskiKnoppSquareLoop_quarter : sierpinskiKnoppSquareLoop 4⁻¹ = !₂[0, 1] := by
  rw [sierpinskiKnoppSquareLoop_of_mem_first_half (by norm_num) (by norm_num)]
  have h24 : (2 : ℝ) * 4⁻¹ = 2⁻¹ := by norm_num
  rw [h24, sierpinskiKnoppTriangle_half, sqUpperMap_vec2]
  norm_num

@[simp]
theorem sierpinskiKnoppSquareLoop_half : sierpinskiKnoppSquareLoop 2⁻¹ = !₂[1, 1] := by
  have h := sierpinskiKnoppSquareLoop_add_half 0
  rw [zero_add, sierpinskiKnoppSquareLoop_zero, vec2_sub_vec2] at h
  norm_num at h
  rwa [one_div] at h

@[simp]
theorem sierpinskiKnoppSquareLoop_three_quarters :
    sierpinskiKnoppSquareLoop (3 / 4) = !₂[1, 0] := by
  have h := sierpinskiKnoppSquareLoop_add_half 4⁻¹
  have h34 : (4⁻¹ : ℝ) + 1 / 2 = 3 / 4 := by norm_num
  rw [h34, sierpinskiKnoppSquareLoop_quarter, vec2_sub_vec2] at h
  norm_num at h
  exact h

@[simp]
theorem sierpinskiKnoppSquareLoop_one : sierpinskiKnoppSquareLoop 1 = !₂[0, 0] := by
  simpa using sierpinskiKnoppSquareLoop_add_one 0

@[simp]
theorem sierpinskiKnoppSquareLoop_fifteen_sixteenths :
    sierpinskiKnoppSquareLoop (15 / 16) = !₂[1 / 2, 0] := by
  rw [sierpinskiKnoppSquareLoop_of_mem_second_half (by norm_num) (by norm_num)]
  have h1 : (2 : ℝ) * (15 / 16) - 1 = 7 / 8 := by norm_num
  rw [h1, sierpinskiKnoppTriangle_right (by norm_num)]
  have h2 : (2 : ℝ) * (7 / 8) - 1 = 3 / 4 := by norm_num
  rw [h2, sierpinskiKnoppTriangle_right (by norm_num)]
  have h3 : (2 : ℝ) * (3 / 4) - 1 = 2⁻¹ := by norm_num
  rw [h3, sierpinskiKnoppTriangle_half, skRightMap_one_one, skRightMap_vec2, sqLowerMap_vec2]
  norm_num

/-- Every point of `sierpinskiKnoppSquareLoop` lies in the unit square $[0, 1]^2$. -/
theorem sierpinskiKnoppSquareLoop_mem_unitSquare (t : ℝ) :
    (sierpinskiKnoppSquareLoop t) 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      (sierpinskiKnoppSquareLoop t) 1 ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [sierpinskiKnoppSquareLoop, loopFund]
  split_ifs with h
  · let w := sierpinskiKnoppTriangle (2 * Int.fract t)
    rcases (show w ∈ triSet from sierpinskiKnoppTriangle_mem_triSet (2 * Int.fract t)) with
      ⟨hw1, hw2, hw3⟩
    change (w 0 - w 1) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧ (w 0 + w 1) / 2 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · let w := sierpinskiKnoppTriangle (2 * Int.fract t - 1)
    rcases (show w ∈ triSet from sierpinskiKnoppTriangle_mem_triSet (2 * Int.fract t - 1)) with
      ⟨hw1, hw2, hw3⟩
    change 1 - (w 0 - w 1) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - (w 0 + w 1) / 2 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The closed Sierpiński–Knopp loop maps $[0, 1]$ surjectively onto $[0, 1]^2$. -/
theorem image_sierpinskiKnoppSquareLoop_Icc :
    sierpinskiKnoppSquareLoop '' Set.Icc 0 1 =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    exact sierpinskiKnoppSquareLoop_mem_unitSquare t
  · intro q ⟨⟨hq00, hq01⟩, ⟨hq10, hq11⟩⟩
    have hupper : ∀ r : EuclideanSpace ℝ (Fin 2), 0 ≤ r 0 → r 0 ≤ r 1 → r 1 ≤ 1 →
        ∃ u ∈ Set.Icc (0 : ℝ) (1 / 2), sierpinskiKnoppSquareLoop u = r := by
      intro r hr0 hr01 hr1
      have hmem : (!₂[r 0 + r 1, r 1 - r 0] : EuclideanSpace ℝ (Fin 2)) ∈
          sierpinskiKnoppTriangle '' Set.Icc 0 1 := by
        rw [image_sierpinskiKnoppTriangle_Icc, ← triSet_eq_convexHull, vec2_mem_triSet_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
      rcases hmem with ⟨v, ⟨hv0, hv1⟩, hv⟩
      refine ⟨v / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [sierpinskiKnoppSquareLoop_of_mem_first_half (by linarith) (by linarith)]
      have heq : 2 * (v / 2) = v := by ring
      rw [heq, hv, sqUpperMap_vec2]
      apply ext_coords
      · change ((r 0 + r 1) - (r 1 - r 0)) / 2 = r 0; ring
      · change ((r 0 + r 1) + (r 1 - r 0)) / 2 = r 1; ring
    rcases le_total (q 0) (q 1) with hle | hge
    · rcases hupper q hq00 hle hq11 with ⟨u, ⟨hu0, hu1⟩, hu⟩
      exact ⟨u, ⟨hu0, hu1.trans (by norm_num)⟩, hu⟩
    · rcases hupper (!₂[1 - q 0, 1 - q 1]) (by change 0 ≤ 1 - q 0; linarith)
        (by change 1 - q 0 ≤ 1 - q 1; linarith)
        (by change 1 - q 1 ≤ 1; linarith) with ⟨u, ⟨hu0, hu1⟩, hu⟩
      refine ⟨u + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [sierpinskiKnoppSquareLoop_add_half, hu, vec2_sub_vec2]
      apply ext_coords
      · change 1 - (1 - q 0) = q 0; ring
      · change 1 - (1 - q 1) = q 1; ring

/-- On every unit interval $[t_0, t_0 + 1]$, `sierpinskiKnoppSquareLoop` maps surjectively onto
$[0, 1]^2$. -/
theorem image_sierpinskiKnoppSquareLoop_Icc_add_one (t₀ : ℝ) :
    sierpinskiKnoppSquareLoop '' Set.Icc t₀ (t₀ + 1) =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    exact sierpinskiKnoppSquareLoop_mem_unitSquare t
  · intro q hq
    rw [← image_sierpinskiKnoppSquareLoop_Icc] at hq
    rcases hq with ⟨u, -, rfl⟩
    refine ⟨t₀ + Int.fract (u - t₀), ⟨by linarith [Int.fract_nonneg (u - t₀)],
      by linarith [Int.fract_lt_one (u - t₀)]⟩, ?_⟩
    have heq : t₀ + Int.fract (u - t₀) = u + (-⌊u - t₀⌋ : ℤ) := by
      push_cast
      linarith [Int.fract_add_floor (u - t₀)]
    rw [heq, sierpinskiKnoppSquareLoop_add_int]

/-! ### Global square-linear ratio bound $\le 4$ on `sierpinskiKnoppSquareLoop` -/

private lemma norm_sierpinskiKnoppSquareLoop_cross_half {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    ‖sierpinskiKnoppSquareLoop s - sierpinskiKnoppSquareLoop t‖ ^ 2 ≤ 4 * (t - s) := by
  rcases sierpinskiKnoppSquareLoop_mem_unitSquare s with ⟨⟨hsx0, hsx1⟩, ⟨hsy0, hsy1⟩⟩
  rcases sierpinskiKnoppSquareLoop_mem_unitSquare t with ⟨⟨htx0, htx1⟩, ⟨hty0, hty1⟩⟩
  have hQ1 : (1 - (sierpinskiKnoppSquareLoop s) 0) ^ 2 +
      (1 - (sierpinskiKnoppSquareLoop s) 1) ^ 2 ≤ 2 - 4 * s := by
    have hnorm : ‖sierpinskiKnoppSquareLoop s - !₂[1, 1]‖ ^ 2 ≤ 2 - 4 * s := by
      have h11 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) = sqUpperMap !₂[2, 0] := by
        rw [sqUpperMap_vec2]; norm_num
      rw [sierpinskiKnoppSquareLoop_of_mem_first_half hs0 hs1, h11, norm_sqUpperMap_sub_sq]
      have hb := norm_sierpinskiKnoppTriangle_sub_two_zero_sq_le
        (t := 2 * s) ⟨by linarith, by linarith⟩
      linarith
    rw [norm_sub_vec2_sq] at hnorm
    nlinarith
  have hQ2 : (1 - (sierpinskiKnoppSquareLoop t) 0) ^ 2 +
      (1 - (sierpinskiKnoppSquareLoop t) 1) ^ 2 ≤ 4 * t - 2 := by
    have hnorm : ‖sierpinskiKnoppSquareLoop t - !₂[1, 1]‖ ^ 2 ≤ 4 * t - 2 := by
      have h11 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) = sqLowerMap !₂[0, 0] := by
        rw [sqLowerMap_vec2]; norm_num
      rw [sierpinskiKnoppSquareLoop_of_mem_second_half ht0 ht1, h11, norm_sqLowerMap_sub_sq]
      have hb := norm_sierpinskiKnoppTriangle_sub_zero_zero_sq_le
        (t := 2 * t - 1) ⟨by linarith, by linarith⟩
      linarith
    rw [norm_sub_vec2_sq] at hnorm
    nlinarith
  have hQ0_imp : s ≤ 1 / 4 → ((sierpinskiKnoppSquareLoop s) 0) ^ 2 +
      (1 - (sierpinskiKnoppSquareLoop s) 1) ^ 2 ≤ 1 - 4 * s := fun hsQ ↦ by
    have hnorm : ‖sierpinskiKnoppSquareLoop s - !₂[0, 1]‖ ^ 2 ≤ 1 - 4 * s := by
      have h01 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = sqUpperMap (skLeftMap !₂[2, 0]) := by
        rw [skLeftMap_two_zero, sqUpperMap_vec2]; norm_num
      rw [sierpinskiKnoppSquareLoop_of_mem_first_half hs0 hs1,
        sierpinskiKnoppTriangle_left (by linarith : 2 * s ≤ 1 / 2), h01,
        norm_sqUpperMap_sub_sq, norm_skLeftMap_sub_sq, (by ring : 2 * (2 * s) = 4 * s)]
      have hb := norm_sierpinskiKnoppTriangle_sub_two_zero_sq_le
        (t := 4 * s) ⟨by linarith, by linarith⟩
      linarith
    rw [norm_sub_vec2_sq] at hnorm
    nlinarith
  have hQ3_imp : 3 / 4 ≤ t → (1 - (sierpinskiKnoppSquareLoop t) 0) ^ 2 +
      ((sierpinskiKnoppSquareLoop t) 1) ^ 2 ≤ 4 * t - 3 := fun htQ ↦ by
    have hnorm : ‖sierpinskiKnoppSquareLoop t - !₂[1, 0]‖ ^ 2 ≤ 4 * t - 3 := by
      have h10 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = sqLowerMap (skRightMap !₂[0, 0]) := by
        rw [skRightMap_zero_zero, sqLowerMap_vec2]; norm_num
      rw [sierpinskiKnoppSquareLoop_of_mem_second_half ht0 ht1,
        sierpinskiKnoppTriangle_right (by linarith : 1 / 2 ≤ 2 * t - 1), h10,
        norm_sqLowerMap_sub_sq, norm_skRightMap_sub_sq, (by ring : 2 * (2 * t - 1) - 1 = 4 * t - 3)]
      have hb := norm_sierpinskiKnoppTriangle_sub_zero_zero_sq_le
        (t := 4 * t - 3) ⟨by linarith, by linarith⟩
      linarith
    rw [norm_sub_vec2_sq] at hnorm
    nlinarith
  rw [norm_sub_sq_eq_coords]
  rcases le_total s (1 / 4) with hsQ | hsQ <;> rcases le_total t (3 / 4) with htQ | htQ
  · have hQ0 := hQ0_imp hsQ
    have hp1 : 0 ≤ (1 - (sierpinskiKnoppSquareLoop t) 0) *
        (1 - (sierpinskiKnoppSquareLoop s) 0) := mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ (1 - (sierpinskiKnoppSquareLoop s) 1) *
        (1 - (sierpinskiKnoppSquareLoop t) 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hQ0 := hQ0_imp hsQ
    have hQ3 := hQ3_imp htQ
    have hp1 : 0 ≤ (1 - (sierpinskiKnoppSquareLoop t) 0) *
        (1 - (sierpinskiKnoppSquareLoop s) 0) := mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ (sierpinskiKnoppSquareLoop t) 1 * (sierpinskiKnoppSquareLoop s) 1 :=
      mul_nonneg hty0 hsy0
    nlinarith
  · have hp1 : 0 ≤ (1 - (sierpinskiKnoppSquareLoop s) 0) *
        (1 - (sierpinskiKnoppSquareLoop t) 0) := mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ (1 - (sierpinskiKnoppSquareLoop s) 1) *
        (1 - (sierpinskiKnoppSquareLoop t) 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hQ3 := hQ3_imp htQ
    have hp1 : 0 ≤ (1 - (sierpinskiKnoppSquareLoop s) 0) *
        (1 - (sierpinskiKnoppSquareLoop t) 0) := mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ (sierpinskiKnoppSquareLoop t) 1 * (sierpinskiKnoppSquareLoop s) 1 :=
      mul_nonneg hty0 hsy0
    nlinarith

private lemma norm_sierpinskiKnoppSquareLoop_sub_sq_le_of_le {s t : ℝ} (hst : s ≤ t) :
    ‖sierpinskiKnoppSquareLoop s - sierpinskiKnoppSquareLoop t‖ ^ 2 ≤ 4 * (t - s) := by
  rcases le_total (1 / 2) (t - s) with hfar | hnear
  · rcases sierpinskiKnoppSquareLoop_mem_unitSquare s with ⟨⟨hsx0, hsx1⟩, ⟨hsy0, hsy1⟩⟩
    rcases sierpinskiKnoppSquareLoop_mem_unitSquare t with ⟨⟨htx0, htx1⟩, ⟨hty0, hty1⟩⟩
    rw [norm_sub_sq_eq_coords]
    have hx : ((sierpinskiKnoppSquareLoop s) 0 - (sierpinskiKnoppSquareLoop t) 0) ^ 2 ≤ 1 := by
      nlinarith
    have hy : ((sierpinskiKnoppSquareLoop s) 1 - (sierpinskiKnoppSquareLoop t) 1) ^ 2 ≤ 1 := by
      nlinarith
    linarith
  · set m : ℤ := ⌊2 * s⌋ with hm_def
    set s' : ℝ := s - (m : ℝ) / 2 with hs'_def
    set t' : ℝ := t - (m : ℝ) / 2 with ht'_def
    have hm_le : (m : ℝ) ≤ 2 * s := Int.floor_le (2 * s)
    have hm_lt : 2 * s < (m : ℝ) + 1 := Int.lt_floor_add_one (2 * s)
    have hs'0 : 0 ≤ s' := by linarith
    have hs'1 : s' ≤ 1 / 2 := by linarith
    have hst' : s' ≤ t' := by linarith
    have ht'1 : t' ≤ 1 := by linarith
    have hshift : ‖sierpinskiKnoppSquareLoop s - sierpinskiKnoppSquareLoop t‖ =
        ‖sierpinskiKnoppSquareLoop s' - sierpinskiKnoppSquareLoop t'‖ := by
      have hs_eq : s = s' + (m : ℝ) / 2 := by linarith
      have ht_eq : t = t' + (m : ℝ) / 2 := by linarith
      conv_lhs => rw [hs_eq, ht_eq]
      exact norm_sierpinskiKnoppSquareLoop_shift_half_mul m s' t'
    rw [hshift]
    have hdiff : t' - s' = t - s := by linarith
    rcases le_total t' (1 / 2) with ht'2 | ht'2
    · rw [sierpinskiKnoppSquareLoop_of_mem_first_half hs'0 hs'1,
        sierpinskiKnoppSquareLoop_of_mem_first_half (hs'0.trans hst') ht'2,
        norm_sqUpperMap_sub_sq]
      have hb := norm_sierpinskiKnoppTriangle_sub_sq_le (2 * s') (2 * t')
      have habs : |2 * s' - 2 * t'| = 2 * (t - s) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      rw [habs] at hb
      linarith
    · exact hdiff ▸ norm_sierpinskiKnoppSquareLoop_cross_half hs'0 hs'1 ht'2 ht'1

/-- The closed Sierpiński–Knopp unit-square Peano loop satisfies the global square-linear ratio
bound $\|L(s) - L(t)\|^2 \le 4 |s - t|$ for all $s, t \in \mathbb{R}$. -/
theorem norm_sierpinskiKnoppSquareLoop_sub_sq_le (s t : ℝ) :
    ‖sierpinskiKnoppSquareLoop s - sierpinskiKnoppSquareLoop t‖ ^ 2 ≤ 4 * |s - t| := by
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact norm_sierpinskiKnoppSquareLoop_sub_sq_le_of_le hst
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact norm_sierpinskiKnoppSquareLoop_sub_sq_le_of_le hts

/-- The square-linear ratio bound $4$ is attained on `sierpinskiKnoppSquareLoop` between $t = 0$ and
$t = 1 / 2$. -/
theorem norm_sierpinskiKnoppSquareLoop_half_sub_zero_sq :
    ‖sierpinskiKnoppSquareLoop (1 / 2) - sierpinskiKnoppSquareLoop 0‖ ^ 2 =
      4 * |(1 / 2 : ℝ) - 0| := by
  rw [one_div, sierpinskiKnoppSquareLoop_half, sierpinskiKnoppSquareLoop_zero,
    norm_vec2_sub_vec2_sq]
  norm_num

/-! ### Unique corner preimage characterizations and the $15/16$-shifted closed loop -/

/-- On $[0, 1]$, `sierpinskiKnoppSquareLoop` visits $(0, 0)$ precisely at the endpoints $0$ and
$1$. -/
theorem sierpinskiKnoppSquareLoop_eq_zero_zero_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppSquareLoop t = !₂[0, 0] ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hb := norm_sierpinskiKnoppSquareLoop_sub_sq_le t (1 / 2)
  rw [h, (show sierpinskiKnoppSquareLoop (1 / 2) = !₂[1, 1] by simp), norm_vec2_sub_vec2_sq] at hb
  rcases le_total t (1 / 2) with hle | hge
  · left
    rw [abs_of_nonpos (by linarith)] at hb
    linarith [ht.1]
  · right
    rw [abs_of_nonneg (by linarith)] at hb
    linarith [ht.2]

/-- On $[0, 1]$, `sierpinskiKnoppSquareLoop` visits $(0, 1)$ uniquely at $t = 1 / 4$. -/
theorem sierpinskiKnoppSquareLoop_eq_zero_one_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppSquareLoop t = !₂[0, 1] ↔ t = 1 / 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hb0 := norm_sierpinskiKnoppSquareLoop_sub_sq_le t 0
  have hb3 := norm_sierpinskiKnoppSquareLoop_sub_sq_le t (3 / 4)
  rw [sub_zero, abs_of_nonneg ht.1, h, sierpinskiKnoppSquareLoop_zero, norm_vec2_sub_vec2_sq] at hb0
  rw [h, sierpinskiKnoppSquareLoop_three_quarters, norm_vec2_sub_vec2_sq] at hb3
  rcases le_total t (3 / 4) with hle | hge
  · rw [abs_of_nonpos (by linarith)] at hb3
    linarith
  · rw [abs_of_nonneg (by linarith)] at hb3
    linarith [ht.2]

/-- On $[0, 1]$, `sierpinskiKnoppSquareLoop` visits $(1, 1)$ uniquely at $t = 1 / 2$. -/
theorem sierpinskiKnoppSquareLoop_eq_one_one_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppSquareLoop t = !₂[1, 1] ↔ t = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hb0 := norm_sierpinskiKnoppSquareLoop_sub_sq_le t 0
  have hb1 := norm_sierpinskiKnoppSquareLoop_sub_sq_le 1 t
  rw [sub_zero, abs_of_nonneg ht.1, h, sierpinskiKnoppSquareLoop_zero, norm_vec2_sub_vec2_sq] at hb0
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2), h, sierpinskiKnoppSquareLoop_one,
    norm_vec2_sub_vec2_sq] at hb1
  linarith

/-- On $[0, 1]$, `sierpinskiKnoppSquareLoop` visits $(1, 0)$ uniquely at $t = 3 / 4$. -/
theorem sierpinskiKnoppSquareLoop_eq_one_zero_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppSquareLoop t = !₂[1, 0] ↔ t = 3 / 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sierpinskiKnoppSquareLoop_three_quarters⟩
  have hb1 := norm_sierpinskiKnoppSquareLoop_sub_sq_le 1 t
  have hb4 := norm_sierpinskiKnoppSquareLoop_sub_sq_le t (1 / 4)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2), h, sierpinskiKnoppSquareLoop_one,
    norm_vec2_sub_vec2_sq] at hb1
  rw [h, (show sierpinskiKnoppSquareLoop (1 / 4) = !₂[0, 1] by simp), norm_vec2_sub_vec2_sq] at hb4
  rcases le_total t (1 / 4) with hle | hge
  · rw [abs_of_nonpos (by linarith)] at hb4
    linarith [ht.1]
  · rw [abs_of_nonneg (by linarith)] at hb4
    linarith

/-- The $15/16$-shifted closed Sierpiński–Knopp unit-square Peano curve, starting and ending at the
midpoint $(1/2, 0)$ of side $AD$ on $[0, 1]$ and traversing the four vertices in the strict order
$1/16 < 5/16 < 9/16 < 13/16$ with square-linear ratio $4$. -/
noncomputable def sierpinskiKnoppShiftedLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sierpinskiKnoppSquareLoop (t + 15 / 16)

/-- Pointwise unfolding formula for `sierpinskiKnoppShiftedLoop`. -/
theorem sierpinskiKnoppShiftedLoop_def (t : ℝ) :
    sierpinskiKnoppShiftedLoop t = sierpinskiKnoppSquareLoop (t + 15 / 16) := by
  rfl

@[simp, grind =]
theorem sierpinskiKnoppShiftedLoop_apply (t : ℝ) :
    sierpinskiKnoppShiftedLoop t = sierpinskiKnoppSquareLoop (t + 15 / 16) := by
  rfl

/-- `sierpinskiKnoppShiftedLoop` is continuous on $\mathbb{R}$. -/
theorem continuous_sierpinskiKnoppShiftedLoop : Continuous sierpinskiKnoppShiftedLoop :=
  continuous_sierpinskiKnoppSquareLoop.comp (continuous_id.add continuous_const)

/-- `sierpinskiKnoppShiftedLoop` is $1$-periodic. -/
theorem periodic_sierpinskiKnoppShiftedLoop : Function.Periodic sierpinskiKnoppShiftedLoop 1 := by
  intro t
  simp only [sierpinskiKnoppShiftedLoop_apply]
  have heq : t + 1 + 15 / 16 = (t + 15 / 16) + 1 := by ring
  rw [heq, sierpinskiKnoppSquareLoop_add_one]

/-- `sierpinskiKnoppShiftedLoop` maps $[0, 1]$ surjectively onto $[0, 1]^2$. -/
theorem image_sierpinskiKnoppShiftedLoop_Icc :
    sierpinskiKnoppShiftedLoop '' Set.Icc 0 1 =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} := by
  have heq : sierpinskiKnoppShiftedLoop '' Set.Icc 0 1 =
      sierpinskiKnoppSquareLoop '' Set.Icc (15 / 16 : ℝ) (15 / 16 + 1) := by
    ext p
    simp only [Set.mem_image, sierpinskiKnoppShiftedLoop_apply]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨t + 15 / 16, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨u - 15 / 16, ⟨by linarith, by linarith⟩, ?_⟩
      ring_nf
  rw [heq, image_sierpinskiKnoppSquareLoop_Icc_add_one]

/-- `sierpinskiKnoppShiftedLoop` satisfies the global square-linear ratio bound $4$ on
$\mathbb{R}$. -/
theorem norm_sierpinskiKnoppShiftedLoop_sub_sq_le (s t : ℝ) :
    ‖sierpinskiKnoppShiftedLoop s - sierpinskiKnoppShiftedLoop t‖ ^ 2 ≤ 4 * |s - t| := by
  simp only [sierpinskiKnoppShiftedLoop_apply]
  have heq : |(s + 15 / 16) - (t + 15 / 16)| = |s - t| := by ring_nf
  exact heq ▸ norm_sierpinskiKnoppSquareLoop_sub_sq_le (s + 15 / 16) (t + 15 / 16)

/-- `sierpinskiKnoppShiftedLoop` starts at $(1/2, 0)$ at $t = 0$. -/
theorem sierpinskiKnoppShiftedLoop_zero : sierpinskiKnoppShiftedLoop 0 = !₂[1 / 2, 0] := by
  simp

/-- `sierpinskiKnoppShiftedLoop` returns to $(1/2, 0)$ at $t = 1$. -/
theorem sierpinskiKnoppShiftedLoop_one : sierpinskiKnoppShiftedLoop 1 = !₂[1 / 2, 0] := by
  simpa using (periodic_sierpinskiKnoppShiftedLoop 0).trans sierpinskiKnoppShiftedLoop_zero

private lemma sierpinskiKnoppShiftedLoop_eq_iff_of_unique {p : EuclideanSpace ℝ (Fin 2)}
    {u₀ t₁ : ℝ} (hu₀_pos : 0 < u₀) (hu₀ : u₀ < 15 / 16) (ht₁ : u₀ + 1 / 16 = t₁)
    (huniq : ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → (sierpinskiKnoppSquareLoop u = p ↔ u = u₀))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppShiftedLoop t = p ↔ t = t₁ := by
  simp only [sierpinskiKnoppShiftedLoop_apply]
  rcases le_total t (1 / 16) with hle | hge
  · rw [huniq ⟨by linarith [ht.1], by linarith⟩]
    constructor <;> intro h <;> linarith [ht.1]
  · have hshift : sierpinskiKnoppSquareLoop (t + 15 / 16) =
        sierpinskiKnoppSquareLoop (t - 1 / 16) := by
      have heq : t + 15 / 16 = (t - 1 / 16) + 1 := by ring
      rw [heq, sierpinskiKnoppSquareLoop_add_one]
    rw [hshift, huniq ⟨by linarith, by linarith [ht.2]⟩]
    constructor <;> intro h <;> linarith

/-- On $[0, 1]$, `sierpinskiKnoppShiftedLoop` visits $(0, 0)$ uniquely at $t = 1 / 16$. -/
theorem sierpinskiKnoppShiftedLoop_eq_zero_zero_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppShiftedLoop t = !₂[0, 0] ↔ t = 1 / 16 := by
  simp only [sierpinskiKnoppShiftedLoop_apply]
  rcases le_total t (1 / 16) with hle | hge
  · rw [sierpinskiKnoppSquareLoop_eq_zero_zero_iff ⟨by linarith [ht.1], by linarith⟩]
    constructor
    · rintro (h | h) <;> linarith [ht.1]
    · intro h; right; linarith
  · have hshift : sierpinskiKnoppSquareLoop (t + 15 / 16) =
        sierpinskiKnoppSquareLoop (t - 1 / 16) := by
      have heq : t + 15 / 16 = (t - 1 / 16) + 1 := by ring
      rw [heq, sierpinskiKnoppSquareLoop_add_one]
    rw [hshift, sierpinskiKnoppSquareLoop_eq_zero_zero_iff ⟨by linarith, by linarith [ht.2]⟩]
    constructor
    · rintro (h | h) <;> linarith [ht.2]
    · intro h; left; linarith

/-- On $[0, 1]$, `sierpinskiKnoppShiftedLoop` visits $(0, 1)$ uniquely at $t = 5 / 16$. -/
theorem sierpinskiKnoppShiftedLoop_eq_zero_one_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppShiftedLoop t = !₂[0, 1] ↔ t = 5 / 16 :=
  sierpinskiKnoppShiftedLoop_eq_iff_of_unique (by norm_num) (by norm_num) (by norm_num)
    sierpinskiKnoppSquareLoop_eq_zero_one_iff ht

/-- On $[0, 1]$, `sierpinskiKnoppShiftedLoop` visits $(1, 1)$ uniquely at $t = 9 / 16$. -/
theorem sierpinskiKnoppShiftedLoop_eq_one_one_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppShiftedLoop t = !₂[1, 1] ↔ t = 9 / 16 :=
  sierpinskiKnoppShiftedLoop_eq_iff_of_unique (by norm_num) (by norm_num) (by norm_num)
    sierpinskiKnoppSquareLoop_eq_one_one_iff ht

/-- On $[0, 1]$, `sierpinskiKnoppShiftedLoop` visits $(1, 0)$ uniquely at $t = 13 / 16$. -/
theorem sierpinskiKnoppShiftedLoop_eq_one_zero_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sierpinskiKnoppShiftedLoop t = !₂[1, 0] ↔ t = 13 / 16 :=
  sierpinskiKnoppShiftedLoop_eq_iff_of_unique (by norm_num) (by norm_num) (by norm_num)
    sierpinskiKnoppSquareLoop_eq_one_zero_iff ht

end Papers.arxiv_2103_02478
