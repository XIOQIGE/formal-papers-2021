module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Chaira, Samih Lazaiz, "Best proximity
   points in ultrametric spaces", arXiv:2104.06748, https://arxiv.org/abs/2104.06748. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2104_06748.Examples

/-!
# Sequence Ultrametric Examples: Prefix-Product Mappings on Sequence Spaces

This module formalizes Example 2.5 (`main.tex`, lines 347–388) and Example 2.7 (`main.tex`,
lines 406–415) of Karim Chaira and Samih Lazaiz, *Best proximity points in ultrametric spaces*
(`arXiv:2104.06748v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06748.ReciprocalShiftSeq`, `Papers.arxiv_2104_06748.ReciprocalSeq`, and
  `Papers.arxiv_2104_06748.OneBasedReciprocalSeq`: infinite sequences `ℕ → α` endowed with the
  shifted reciprocal first-difference ultrametric $d(x, y) = 0$ if $x = y$ and
  $d(x, y) = 1 / (1 + (\mathrm{PiNat.firstDiff}(x, y) + s))$ if $x \ne y$ ($s = 0$ for 0-indexed
  sequences; $s = 1$ for 1-indexed sequences $x = (x_1, x_2, \ldots)$), together with
  `MetricSpace`, `IsUltrametricDist`, and `TauCeti.SphericallyCompleteSpace` instances.
- `Papers.arxiv_2104_06748.example22Map`, `Papers.arxiv_2104_06748.constNatSeq`,
  `Papers.arxiv_2104_06748.example22Ball`, `Papers.arxiv_2104_06748.example22FixedSeq`,
  `Papers.arxiv_2104_06748.example2_2Map_ne_of_firstDiff_eq_one_and_zero_at_zero`,
  `Papers.arxiv_2104_06748.dist_constNatSeq_example2_2Map_zero_one`,
  `Papers.arxiv_2104_06748.exists_fixedPt_mem_closedBall_example2_2Map`, and
  `Papers.arxiv_2104_06748.example2_2_summary`: nonexpansiveness of the 0-indexed prefix-product
  mapping $T$, boundary counterexamples for two intermediate sub-claims, invariance and
  diameter/distance formulas for $X_n = B(\overline{n}, 1/2)$, fixed points in every ball
  $B(x, d(x, Tx))$, and explicit fixed points in every $X_n$.
- `Papers.arxiv_2104_06748.example24Map`, `Papers.arxiv_2104_06748.example24AStar`,
  `Papers.arxiv_2104_06748.example24BStar`, `Papers.arxiv_2104_06748.example24SetA`,
  `Papers.arxiv_2104_06748.example24SetB`, `Papers.arxiv_2104_06748.example24ZeroTailSeq`,
  `Papers.arxiv_2104_06748.not_isMinimalInvariantBall_example2_4_nat`,
  `Papers.arxiv_2104_06748.example2_4_nat_setup_and_not_isMinimalInvariantBall`,
  `Papers.arxiv_2104_06748.example2_4_pnat_shift_summary`, and
  `Papers.arxiv_2104_06748.example2_4_pnat_summary`: formalization of the prefix-product mapping
  $(Tx)(n) = \prod_{i=1}^n x_i$ on sequences of nonnegative integers ($\mathbb{N}$, exhibiting the
  fixed point $z_0 = (1, 2, 0, 0, \ldots) \in B$) and on sequences of positive integers
  ($\mathbb{N}_+$, where $B = B(b^*, d(b^*, Tb^*))$ is a minimal $T$-invariant ball).

## Source correspondence

- Example 2.5 (`main.tex`, lines 345–388):
  `Papers.arxiv_2104_06748.ReciprocalSeq`,
  `Papers.arxiv_2104_06748.example22Map`,
  `Papers.arxiv_2104_06748.example2_2Map_eq_of_exists_zero_lt_firstDiff`,
  `Papers.arxiv_2104_06748.example2_2Map_ne_of_firstDiff_eq_one_and_zero_at_zero`,
  `Papers.arxiv_2104_06748.dist_example2_2Map_eq_of_forall_ne_zero`,
  `Papers.arxiv_2104_06748.isNonexpansive_example2_2Map`,
  `Papers.arxiv_2104_06748.constNatSeq`,
  `Papers.arxiv_2104_06748.example22Ball`,
  `Papers.arxiv_2104_06748.mapsTo_example2_2Ball`,
  `Papers.arxiv_2104_06748.dist_constNatSeq_example2_2Map`,
  `Papers.arxiv_2104_06748.dist_constNatSeq_example2_2Map_zero_one`,
  `Papers.arxiv_2104_06748.setInfDist_example2_2Ball`,
  `Papers.arxiv_2104_06748.diam_example2_2Ball`,
  `Papers.arxiv_2104_06748.example22FixedSeq`,
  `Papers.arxiv_2104_06748.isFixedPt_example2_2`,
  `Papers.arxiv_2104_06748.exists_fixedPt_mem_closedBall_example2_2Map`,
  `Papers.arxiv_2104_06748.example2_2_summary`.
- Example 2.7 (`main.tex`, lines 406–415):
  `Papers.arxiv_2104_06748.OneBasedReciprocalSeq`,
  `Papers.arxiv_2104_06748.example24Map`,
  `Papers.arxiv_2104_06748.isNonexpansive_example2_4Map`,
  `Papers.arxiv_2104_06748.example24AStar`,
  `Papers.arxiv_2104_06748.example24BStar`,
  `Papers.arxiv_2104_06748.example24SetA`,
  `Papers.arxiv_2104_06748.example24SetB`,
  `Papers.arxiv_2104_06748.isFixedPt_example2_4AStar`,
  `Papers.arxiv_2104_06748.dist_example2_4BStar_nat`,
  `Papers.arxiv_2104_06748.example24ZeroTailSeq`,
  `Papers.arxiv_2104_06748.not_isMinimalInvariantBall_example2_4_nat`,
  `Papers.arxiv_2104_06748.example2_4_nat_setup_and_not_isMinimalInvariantBall`,
  `Papers.arxiv_2104_06748.dist_example2_4BStar_pnat`,
  `Papers.arxiv_2104_06748.diam_example2_4SetB_pnat`,
  `Papers.arxiv_2104_06748.setInfDist_example2_4_pnat`,
  `Papers.arxiv_2104_06748.example2_4_pnat_shift_summary`,
  `Papers.arxiv_2104_06748.example2_4_pnat_summary`.

## Formalization Notes

1. In Example 2.5 (`main.tex`, lines 359 and 373, `arXiv:2104.06748v1`), two intermediate
   sub-claims omit small boundary conditions (neither affects nonexpansiveness or the main
   conclusions of the example):
   - In the first bullet (`main.tex`, line 359), $n < k(x, y)$ with $x_n = 0$ implies $Tx = Ty$
     when $k(x, y) \ge 2$ (`example2_2Map_eq_of_exists_zero_lt_firstDiff`), whereas for
     $k(x, y) = 1$, $x = (0, 1, 0, \ldots)$ and $y = (0, 2, 0, \ldots)$ satisfy $x_0 = y_0 = 0$
     with $d(Tx, Ty) = 1/2 = d(x, y) \ne 0$
     (`example2_2Map_ne_of_firstDiff_eq_one_and_zero_at_zero`).
   - On `main.tex`, line 373, $d(\overline{n}, T\overline{n}) = 1/3$ holds for $n > 1$
     (`dist_constNatSeq_example2_2Map`), whereas for $n \in \{0, 1\}$, $\overline{n}$ is a fixed
     point of $T$ with $d(\overline{n}, T\overline{n}) = 0$
     (`dist_constNatSeq_example2_2Map_zero_one`).
2. In Example 2.7 (`main.tex`, lines 406–415, `arXiv:2104.06748v1`), $M$ is stated to be the set of
   infinite sequences of nonnegative integers with $(Tx)(n) = \prod_{i=1}^n x_i$,
   $a^* = (1, 1, \ldots)$, $b^* = (1, 2, 2, \ldots)$, $A = \{a^*\}$, and $B = B(b^*, d(b^*, Tb^*))$,
   and it is claimed that for every $z = (1, 2, z_3, z_4, \ldots) \in B$ one has
   $Tz = (1, 2, 2z_3, \ldots)$ and hence $d(z, Tz) = 1/4$, making $B$ a minimal $T$-invariant ball.
   When $0$ is permitted as a sequence entry, the sequence $z_0 = (1, 2, 0, 0, \ldots) \in B$ has
   $2z_3 = 0 = z_3$ and is a fixed point of $T$ (`not_isMinimalInvariantBall_example2_4_nat` and
   `example2_4_nat_setup_and_not_isMinimalInvariantBall`). Restricting $M$ to sequences of positive
   integers ($\mathbb{N}_+$, so $z_3 \ge 1$ and $2z_3 \ne z_3$) restores $d(z, Tz) = d(b^*, Tb^*)$
   for all $z \in B$ (`example2_4_pnat_shift_summary` and `example2_4_pnat_summary`). See
   `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2104_06748

open Bornology Finset Function Metric NormedSpace Set TauCeti

noncomputable section

/-! ### Reciprocal first-difference ultrametric on sequence spaces -/

/-- Infinite sequences `ℕ → α` endowed with the shifted reciprocal first-difference ultrametric
$d(x, y) = 0$ if $x = y$ and $d(x, y) = 1 / (1 + (\mathrm{firstDiff}(x, y) + s))$ if $x \ne y$. -/
@[ext]
structure ReciprocalShiftSeq (s : ℕ) (α : Type*) where
  /-- The underlying infinite sequence `ℕ → α`. -/
  val : ℕ → α

/-- 0-indexed sequence space with $k(x, y) = \inf\{n \in \mathbb{N} : x_n \ne y_n\}$ and
$d(x, y) = 1 / (1 + k(x, y))$ for $x \ne y$. -/
abbrev ReciprocalSeq (α : Type*) : Type _ :=
  ReciprocalShiftSeq 0 α

/-- 1-indexed sequence space where sequences are indexed $x = (x_1, x_2, \ldots)$ with
$k_1(x, y) = \inf\{n \ge 1 : x_n \ne y_n\} = \mathrm{firstDiff}(x, y) + 1$ and
$d(x, y) = 1 / (1 + k_1(x, y))$ for $x \ne y$. -/
abbrev OneBasedReciprocalSeq (α : Type*) : Type _ :=
  ReciprocalShiftSeq 1 α

namespace ReciprocalShiftSeq

variable {s : ℕ} {α : Type*}

/-- Classical `DecidableEq` instance on `ReciprocalShiftSeq s α`. -/
instance instDecidableEq (s : ℕ) (α : Type*) : DecidableEq (ReciprocalShiftSeq s α) :=
  fun _ _ ↦ Classical.propDecidable _

/-- The shifted first-difference index $k_s(x, y) = \mathrm{PiNat.firstDiff}(x, y) + s$. -/
def firstDiffShift (x y : ReciprocalShiftSeq s α) : ℕ :=
  PiNat.firstDiff x.val y.val + s

/-- Symmetry of `firstDiffShift`. -/
theorem firstDiffShift_comm (x y : ReciprocalShiftSeq s α) :
    firstDiffShift x y = firstDiffShift y x := by
  simp [firstDiffShift, PiNat.firstDiff_comm]

/-- Ultrametric inequality for `firstDiffShift`. -/
theorem min_firstDiffShift_le (x y z : ReciprocalShiftSeq s α) (hxz : x ≠ z) :
    min (firstDiffShift x y) (firstDiffShift y z) ≤ firstDiffShift x z := by
  have hval : x.val ≠ z.val := fun h ↦ hxz (ReciprocalShiftSeq.ext h)
  have hmin := PiNat.min_firstDiff_le x.val y.val z.val hval
  dsimp [firstDiffShift]
  omega

/-- The reciprocal first-difference distance $d(x, y) = 0$ if $x = y$ and
$1 / (1 + k_s(x, y))$ if $x \ne y$. -/
def distAux (x y : ReciprocalShiftSeq s α) : ℝ :=
  if x = y then 0 else 1 / ((firstDiffShift x y : ℝ) + 1)

/-- `Dist` instance on `ReciprocalShiftSeq s α` given by `distAux`. -/
instance instDist : Dist (ReciprocalShiftSeq s α) where
  dist := distAux

/-- Unfolding lemma for `dist` on `ReciprocalShiftSeq s α`. -/
@[simp]
theorem dist_eq (x y : ReciprocalShiftSeq s α) :
    dist x y = if x = y then 0 else 1 / ((firstDiffShift x y : ℝ) + 1) := by
  rfl

/-- Distance formula for distinct sequences $x \ne y$. -/
theorem dist_eq_of_ne {x y : ReciprocalShiftSeq s α} (hxy : x ≠ y) :
    dist x y = 1 / ((firstDiffShift x y : ℝ) + 1) := by
  simp [hxy]

/-- The denominator $(k_s(x, y) : \mathbb{R}) + 1$ is strictly positive. -/
theorem firstDiffShift_add_one_pos (x y : ReciprocalShiftSeq s α) :
    0 < (firstDiffShift x y : ℝ) + 1 := by
  positivity

/-- Every distance in `ReciprocalShiftSeq s α` is nonnegative. -/
theorem dist_nonneg' (x y : ReciprocalShiftSeq s α) : 0 ≤ dist x y := by
  rw [dist_eq]
  split_ifs
  · exact le_rfl
  · positivity

/-- Every distance in `ReciprocalShiftSeq s α` is at most $1$. -/
theorem dist_le_one (x y : ReciprocalShiftSeq s α) : dist x y ≤ 1 := by
  rw [dist_eq]
  split_ifs
  · norm_num
  · refine div_le_one_of_le₀ ?_ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (firstDiffShift x y)]

/-- Strong triangle inequality on `ReciprocalShiftSeq s α`. -/
theorem dist_triangle_max (x y z : ReciprocalShiftSeq s α) :
    dist x z ≤ max (dist x y) (dist y z) := by
  by_cases hxz : x = z
  · subst hxz
    simp only [dist_eq, ↓reduceIte]
    exact le_max_of_le_left (dist_nonneg' x y)
  · by_cases hxy : x = y
    · subst hxy
      exact le_max_right _ _
    · by_cases hyz : y = z
      · subst hyz
        exact le_max_left _ _
      · have hmin := min_firstDiffShift_le x y z hxz
        simp only [dist_eq, hxz, hxy, hyz, ↓reduceIte]
        rcases min_cases (firstDiffShift x y) (firstDiffShift y z) with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hle : ((firstDiffShift x y : ℝ) + 1) ≤ (firstDiffShift x z : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (h1 ▸ hmin) 1
          exact le_max_of_le_left (one_div_le_one_div_of_le (firstDiffShift_add_one_pos x y) hle)
        · have hle : ((firstDiffShift y z : ℝ) + 1) ≤ (firstDiffShift x z : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (h1 ▸ hmin) 1
          exact le_max_of_le_right (one_div_le_one_div_of_le (firstDiffShift_add_one_pos y z) hle)

/-- `MetricSpace` instance on `ReciprocalShiftSeq s α`. -/
instance instMetricSpace : MetricSpace (ReciprocalShiftSeq s α) where
  dist_self x := by simp
  dist_comm x y := by
    simp only [dist_eq, firstDiffShift_comm x y]
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp [hxy, Ne.symm hxy]
  dist_triangle x y z :=
    (dist_triangle_max x y z).trans
      (max_le_add_of_nonneg (dist_nonneg' x y) (dist_nonneg' y z))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    rw [dist_eq_of_ne hne] at h
    have hpos : 0 < 1 / ((firstDiffShift x y : ℝ) + 1) := by positivity
    exact hpos.ne' h

/-- `IsUltrametricDist` instance on `ReciprocalShiftSeq s α`. -/
instance instIsUltrametricDist : IsUltrametricDist (ReciprocalShiftSeq s α) where
  dist_triangle_max := dist_triangle_max

/-- Two sequences have distance at most $1 / ((k + s) + 1)$ if and only if they agree on all
indices $i < k$. -/
theorem dist_le_one_div_iff {x y : ReciprocalShiftSeq s α} {k : ℕ} :
    dist x y ≤ 1 / (((k + s : ℕ) : ℝ) + 1) ↔ ∀ i < k, x.val i = y.val i := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ ?_⟩
    rw [dist_self]
    positivity
  · have hval : x.val ≠ y.val := fun h ↦ hxy (ReciprocalShiftSeq.ext h)
    rw [dist_eq_of_ne hxy, one_div_le_one_div (firstDiffShift_add_one_pos x y) (by positivity)]
    have hcast : (((k + s : ℕ) : ℝ) + 1 ≤ (firstDiffShift x y : ℝ) + 1) ↔
        k ≤ PiNat.firstDiff x.val y.val := by
      dsimp [firstDiffShift]
      exact_mod_cast Nat.add_le_add_iff_right.trans Nat.add_le_add_iff_right
    rw [hcast, ← PiNat.mem_cylinder_iff_le_firstDiff hval k, PiNat.mem_cylinder_iff]

/-- If $\mathrm{dist}(x, y) < 1 / ((i + s) + 1)$, then $x$ and $y$ agree at index $i$. -/
theorem apply_eq_of_dist_lt {x y : ReciprocalShiftSeq s α} {i : ℕ}
    (h : dist x y < 1 / (((i + s : ℕ) : ℝ) + 1)) : x.val i = y.val i := by
  by_cases hxy : x = y
  · rw [hxy]
  · rw [dist_eq_of_ne hxy, one_div_lt_one_div (firstDiffShift_add_one_pos x y) (by positivity)] at h
    have hi : i < PiNat.firstDiff x.val y.val := by
      dsimp [firstDiffShift] at h
      have hnat : i + s + 1 < PiNat.firstDiff x.val y.val + s + 1 := by exact_mod_cast h
      omega
    exact PiNat.apply_eq_of_lt_firstDiff hi

/-- If two sequences agree on the first $k$ coordinates and disagree at coordinate $k$, then their
distance is exactly $1 / ((k + s) + 1)$. -/
theorem dist_eq_one_div_of_forall_eq_of_ne {x y : ReciprocalShiftSeq s α} {k : ℕ}
    (heq : ∀ i < k, x.val i = y.val i) (hne : x.val k ≠ y.val k) :
    dist x y = 1 / (((k + s : ℕ) : ℝ) + 1) := by
  have hxy : x ≠ y := fun h ↦ hne (congrFun (congrArg ReciprocalShiftSeq.val h) k)
  have hval : x.val ≠ y.val := fun h ↦ hxy (ReciprocalShiftSeq.ext h)
  have hle : k ≤ PiNat.firstDiff x.val y.val :=
    (PiNat.mem_cylinder_iff_le_firstDiff hval k).mp (PiNat.mem_cylinder_iff.mpr heq)
  have hnot_lt : ¬ PiNat.firstDiff x.val y.val > k := fun hlt ↦
    hne (PiNat.apply_eq_of_lt_firstDiff hlt)
  have hfirst : PiNat.firstDiff x.val y.val = k := by omega
  rw [dist_eq_of_ne hxy]
  simp [firstDiffShift, hfirst]

/-- Every subset of `ReciprocalShiftSeq s α` is bounded (all distances are at most $1$). -/
theorem isBounded_set (S : Set (ReciprocalShiftSeq s α)) : IsBounded S :=
  isBounded_iff.mpr ⟨1, fun x _ y _ ↦ dist_le_one x y⟩

/-- For any shift $s \in \mathbb{N}$ and any type $\alpha$, the sequence ultrametric space
`ReciprocalShiftSeq s α` is spherically complete. -/
instance instSphericallyCompleteSpace : SphericallyCompleteSpace (ReciprocalShiftSeq s α) where
  nonempty_iInter_closedBall {c r} hr hballs := by
    classical
    have hcm : ∀ {n m : ℕ}, n ≤ m → dist (c m) (c n) ≤ r n := fun hnm ↦
      mem_closedBall.mp (hballs hnm (mem_closedBall_self (hr _)))
    let x : ReciprocalShiftSeq s α :=
      ⟨fun i ↦
        if h : ∃ n : ℕ, r n < 1 / (((i + s : ℕ) : ℝ) + 1) then
          (c (Nat.find h)).val i
        else
          (c 0).val i⟩
    refine ⟨x, mem_iInter.mpr fun n ↦ mem_closedBall.mpr ?_⟩
    by_cases hxn : x = c n
    · rw [hxn, dist_self]; exact hr n
    · let i : ℕ := PiNat.firstDiff x.val (c n).val
      have hval : x.val ≠ (c n).val := fun h ↦ hxn (ReciprocalShiftSeq.ext h)
      have hne_i : x.val i ≠ (c n).val i := PiNat.apply_firstDiff_ne hval
      have hdist_xn : dist x (c n) = 1 / (((i + s : ℕ) : ℝ) + 1) := by
        rw [dist_eq_of_ne hxn]; rfl
      rw [hdist_xn]
      by_contra! hlt
      have hex : ∃ m : ℕ, r m < 1 / (((i + s : ℕ) : ℝ) + 1) := ⟨n, hlt⟩
      have hxi : x.val i = (c (Nat.find hex)).val i := by dsimp [x]; split_ifs; rfl
      let N : ℕ := Nat.find hex
      have hrN : r N < 1 / (((i + s : ℕ) : ℝ) + 1) := Nat.find_spec hex
      let M : ℕ := max n N
      have hMn : (c M).val i = (c n).val i :=
        apply_eq_of_dist_lt ((hcm (le_max_left n N)).trans_lt hlt)
      have hMN : (c M).val i = (c N).val i :=
        apply_eq_of_dist_lt ((hcm (le_max_right n N)).trans_lt hrN)
      exact hne_i (hxi.trans (hMN.symm.trans hMn))

end ReciprocalShiftSeq

/-! ### Prefix-product mapping on 0-indexed sequences (Example 2.5, `main.tex`, L347–388) -/

section Example2_2

/-- The prefix-product mapping $T : M \to M$ on $M = \mathrm{ReciprocalSeq}\ \mathbb{N}$ defined by
$(Tx)(0) = x_0$, $(Tx)(1) = x_1$, and $(Tx)(n) = \prod_{i=0}^n x_i$ for all $n \ge 2$. -/
def example22Map (x : ReciprocalSeq ℕ) : ReciprocalSeq ℕ :=
  ⟨fun n ↦ if n < 2 then x.val n else ∏ i ∈ range (n + 1), x.val i⟩

/-- Coordinate formula for `example22Map` at $n = 0$. -/
@[simp]
theorem example2_2Map_apply_zero (x : ReciprocalSeq ℕ) :
    (example22Map x).val 0 = x.val 0 := by rfl

/-- Coordinate formula for `example22Map` at $n = 1$. -/
@[simp]
theorem example2_2Map_apply_one (x : ReciprocalSeq ℕ) :
    (example22Map x).val 1 = x.val 1 := by rfl

/-- Coordinate formula for `example22Map` for $n \ge 2$. -/
theorem example2_2Map_apply_of_two_le (x : ReciprocalSeq ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (example22Map x).val n = ∏ i ∈ range (n + 1), x.val i := by
  dsimp [example22Map]
  rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hn (not_le_of_gt hlt)]

/-- If $k(x, y) \ge 2$ and there exists $n < k(x, y)$ with $x_n = 0$, then
$Tx = Ty$ and $d(Tx, Ty) = 0$. -/
theorem example2_2Map_eq_of_exists_zero_lt_firstDiff {x y : ReciprocalSeq ℕ}
    (hk : 2 ≤ PiNat.firstDiff x.val y.val)
    (hzero : ∃ n < PiNat.firstDiff x.val y.val, x.val n = 0) :
    example22Map x = example22Map y ∧ dist (example22Map x) (example22Map y) = 0 := by
  obtain ⟨n₀, hn₀_lt, hxn₀⟩ := hzero
  have hyn₀ : y.val n₀ = 0 := (PiNat.apply_eq_of_lt_firstDiff hn₀_lt).symm.trans hxn₀
  have hEq : example22Map x = example22Map y := by
    ext m
    by_cases hm : m < PiNat.firstDiff x.val y.val
    · dsimp [example22Map]
      split_ifs
      · exact PiNat.apply_eq_of_lt_firstDiff hm
      · refine prod_congr rfl fun i hi ↦ ?_
        exact PiNat.apply_eq_of_lt_firstDiff
          (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hm)
    · have hm2 : 2 ≤ m := hk.trans (not_lt.mp hm)
      have hn₀_mem : n₀ ∈ range (m + 1) := mem_range.mpr (lt_of_lt_of_le hn₀_lt (by omega))
      rw [example2_2Map_apply_of_two_le x hm2, example2_2Map_apply_of_two_le y hm2,
        prod_eq_zero hn₀_mem hxn₀, prod_eq_zero hn₀_mem hyn₀]
  exact ⟨hEq, by simp [hEq]⟩

/-- Counterexample showing why $k(x, y) \ge 2$ is required in
`example2_2Map_eq_of_exists_zero_lt_firstDiff`: for $x = (0, 1, 0, \ldots)$ and
$y = (0, 2, 0, \ldots)$ one has $k(x, y) = 1$, $0 < k(x, y)$, and $x_0 = y_0 = 0$, yet
$(Tx)(1) = 1 \ne 2 = (Ty)(1)$, so $Tx \ne Ty$ and $d(Tx, Ty) = 1/2 = d(x, y)$. -/
theorem example2_2Map_ne_of_firstDiff_eq_one_and_zero_at_zero :
    ∃ x y : ReciprocalSeq ℕ,
      PiNat.firstDiff x.val y.val = 1 ∧
      (∃ n < PiNat.firstDiff x.val y.val, x.val n = 0) ∧
      example22Map x ≠ example22Map y ∧
      dist (example22Map x) (example22Map y) = 1 / 2 := by
  let x : ReciprocalSeq ℕ := ⟨fun i ↦ if i = 1 then 1 else 0⟩
  let y : ReciprocalSeq ℕ := ⟨fun i ↦ if i = 1 then 2 else 0⟩
  have heq : ∀ i < 1, x.val i = y.val i := by
    intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl
  have hne1 : x.val 1 ≠ y.val 1 := by decide
  have hxy : x.val ≠ y.val := fun h ↦ hne1 (congrFun h 1)
  have hk_ge : 1 ≤ PiNat.firstDiff x.val y.val :=
    (PiNat.mem_cylinder_iff_le_firstDiff hxy 1).mp (PiNat.mem_cylinder_iff.mpr heq)
  have hk_not_gt : ¬ 1 < PiNat.firstDiff x.val y.val := fun hlt ↦
    hne1 (PiNat.apply_eq_of_lt_firstDiff hlt)
  have hk : PiNat.firstDiff x.val y.val = 1 := by omega
  have hTeq : ∀ i < 1, (example22Map x).val i = (example22Map y).val i := by
    intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl
  have hTne1 : (example22Map x).val 1 ≠ (example22Map y).val 1 := by decide
  refine ⟨x, y, hk, ⟨0, by omega, rfl⟩,
    fun h ↦ hTne1 (congrFun (congrArg ReciprocalShiftSeq.val h) 1), ?_⟩
  rw [ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne hTeq hTne1]
  norm_num

/-- If $x \ne y$ and $x_n \ne 0$ for all $n < k(x, y)$, then
$d(Tx, Ty) = 1 / (1 + k(x, y)) = d(x, y)$. -/
theorem dist_example2_2Map_eq_of_forall_ne_zero {x y : ReciprocalSeq ℕ} (hxy : x ≠ y)
    (hnez : ∀ n < PiNat.firstDiff x.val y.val, x.val n ≠ 0) :
    dist (example22Map x) (example22Map y) = dist x y := by
  let k : ℕ := PiNat.firstDiff x.val y.val
  have hval : x.val ≠ y.val := fun h ↦ hxy (ReciprocalShiftSeq.ext h)
  have hxk_ne : x.val k ≠ y.val k := PiNat.apply_firstDiff_ne hval
  have heq : ∀ i < k, (example22Map x).val i = (example22Map y).val i := by
    intro i hi
    dsimp [example22Map]
    split_ifs
    · exact PiNat.apply_eq_of_lt_firstDiff hi
    · refine prod_congr rfl fun j hj ↦ ?_
      exact PiNat.apply_eq_of_lt_firstDiff
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hi)
  have hne_k : (example22Map x).val k ≠ (example22Map y).val k := by
    dsimp [example22Map]
    split_ifs
    · exact hxk_ne
    · rw [prod_range_succ, prod_range_succ]
      have hprod_eq : (∏ i ∈ range k, x.val i) = ∏ i ∈ range k, y.val i :=
        prod_congr rfl fun i hi ↦ PiNat.apply_eq_of_lt_firstDiff (mem_range.mp hi)
      have hprod_ne : (∏ i ∈ range k, x.val i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦ hnez i (mem_range.mp hi)
      rw [← hprod_eq]
      exact fun hmul ↦ hxk_ne (mul_left_cancel₀ hprod_ne hmul)
  rw [ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne_k,
    ReciprocalShiftSeq.dist_eq_of_ne hxy]
  rfl

/-- The prefix-product mapping `example22Map` is nonexpansive on `ReciprocalSeq ℕ`. -/
theorem isNonexpansive_example2_2Map : IsNonexpansive example22Map := by
  rw [isNonexpansive_iff]
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  · let k : ℕ := PiNat.firstDiff x.val y.val
    have hdist_xy : dist x y = 1 / (((k + 0 : ℕ) : ℝ) + 1) := by
      rw [ReciprocalShiftSeq.dist_eq_of_ne hxy]; rfl
    rw [hdist_xy, ReciprocalShiftSeq.dist_le_one_div_iff]
    intro i hi
    dsimp [example22Map]
    split_ifs
    · exact PiNat.apply_eq_of_lt_firstDiff hi
    · refine prod_congr rfl fun j hj ↦ ?_
      exact PiNat.apply_eq_of_lt_firstDiff
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hi)

/-- The constant sequence $\overline{n} := (n, n, \ldots)$ in `ReciprocalSeq ℕ`. -/
def constNatSeq (n : ℕ) : ReciprocalSeq ℕ :=
  ⟨fun _ ↦ n⟩

/-- The closed ball $X_n = B(\overline{n}, 1/2) \subseteq \mathrm{ReciprocalSeq}\ \mathbb{N}$. -/
def example22Ball (n : ℕ) : Set (ReciprocalSeq ℕ) :=
  closedBall (constNatSeq n) (1 / 2)

/-- Characterization of membership in $X_n = B(\overline{n}, 1/2)$: $x \in X_n$ if and only if
$x_0 = n$. -/
@[simp]
theorem mem_example2_2Ball_iff {n : ℕ} {x : ReciprocalSeq ℕ} :
    x ∈ example22Ball n ↔ x.val 0 = n := by
  rw [example22Ball, mem_closedBall]
  have hhalf : (1 / 2 : ℝ) = 1 / (((1 + 0 : ℕ) : ℝ) + 1) := by norm_num
  rw [hhalf, ReciprocalShiftSeq.dist_le_one_div_iff]
  refine ⟨fun h ↦ h 0 Nat.zero_lt_one, fun h i hi ↦ ?_⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact h

/-- For every $n \in \mathbb{N}$, `example22Map` maps $X_n = B(\overline{n}, 1/2)$ into itself. -/
theorem mapsTo_example2_2Ball (n : ℕ) :
    MapsTo example22Map (example22Ball n) (example22Ball n) := by
  intro x hx
  rw [mem_example2_2Ball_iff] at hx ⊢
  exact hx

/-- For $n > 1$, $d(\overline{n}, T\overline{n}) = 1/3$. -/
theorem dist_constNatSeq_example2_2Map {n : ℕ} (hn : 1 < n) :
    dist (constNatSeq n) (example22Map (constNatSeq n)) = 1 / 3 := by
  have heq : ∀ i < 2, (constNatSeq n).val i = (example22Map (constNatSeq n)).val i := by
    intro i hi
    dsimp [example22Map, constNatSeq]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
  have hne : (constNatSeq n).val 2 ≠ (example22Map (constNatSeq n)).val 2 := by
    rw [example2_2Map_apply_of_two_le (constNatSeq n) le_rfl]
    dsimp [constNatSeq]
    rw [prod_const, card_range]
    intro h
    have hlt : n ^ 1 < n ^ 3 := Nat.pow_lt_pow_right hn (by decide)
    rw [pow_one] at hlt
    exact hlt.ne h
  rw [ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne]
  norm_num

/-- Counterexample showing why $n > 1$ is required in `dist_constNatSeq_example2_2Map`: for
$n \in \{0, 1\}$, $\overline{n}$ is a fixed point of `example22Map`, so
$d(\overline{n}, T\overline{n}) = 0 \ne 1/3$. -/
theorem dist_constNatSeq_example2_2Map_zero_one :
    dist (constNatSeq 0) (example22Map (constNatSeq 0)) = 0 ∧
      dist (constNatSeq 1) (example22Map (constNatSeq 1)) = 0 ∧
      dist (constNatSeq 0) (example22Map (constNatSeq 0)) ≠ 1 / 3 ∧
      dist (constNatSeq 1) (example22Map (constNatSeq 1)) ≠ 1 / 3 := by
  have h0 : IsFixedPt example22Map (constNatSeq 0) := by
    ext m
    dsimp [example22Map, constNatSeq]
    split_ifs
    · rfl
    · exact prod_eq_zero (i := 0) (mem_range.mpr (Nat.succ_pos m)) rfl
  have h1 : IsFixedPt example22Map (constNatSeq 1) := by
    ext m
    dsimp [example22Map, constNatSeq]
    split_ifs
    · rfl
    · exact prod_const_one
  have hd0 : dist (constNatSeq 0) (example22Map (constNatSeq 0)) = 0 := by simp [h0.eq]
  have hd1 : dist (constNatSeq 1) (example22Map (constNatSeq 1)) = 0 := by simp [h1.eq]
  refine ⟨hd0, hd1, ?_, ?_⟩ <;> norm_num [hd0, hd1]

/-- For $n \ne m$, $\mathrm{dist}(X_n, X_m) = d(\overline{n}, \overline{m}) = 1$. -/
theorem setInfDist_example2_2Ball {n m : ℕ} (hnm : n ≠ m) :
    setInfDist (example22Ball n) (example22Ball m) = 1 ∧
      dist (constNatSeq n) (constNatSeq m) = 1 := by
  have hdist : ∀ x ∈ example22Ball n, ∀ y ∈ example22Ball m, dist x y = 1 := by
    intro x hx y hy
    rw [mem_example2_2Ball_iff] at hx hy
    have heq : ∀ i < 0, x.val i = y.val i := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
    have hne0 : x.val 0 ≠ y.val 0 := by rw [hx, hy]; exact hnm
    rw [ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne0]
    norm_num
  have hcn : constNatSeq n ∈ example22Ball n := mem_example2_2Ball_iff.mpr rfl
  have hcm : constNatSeq m ∈ example22Ball m := mem_example2_2Ball_iff.mpr rfl
  refine ⟨le_antisymm ?_ ?_, hdist _ hcn _ hcm⟩
  · exact (setInfDist_le_dist hcn hcm).trans_eq (hdist _ hcn _ hcm)
  · rw [le_setInfDist_iff ⟨constNatSeq n, hcn⟩ ⟨constNatSeq m, hcm⟩]
    intro x hx y hy
    rw [hdist x hx y hy]

/-- For every $n \in \mathbb{N}$, the diameter of $X_n = B(\overline{n}, 1/2)$ is
$\delta(X_n) = 1/2$. -/
theorem diam_example2_2Ball (n : ℕ) : diam (example22Ball n) = 1 / 2 := by
  have hbdd : IsBounded (example22Ball n) := isBounded_closedBall
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [mem_example2_2Ball_iff] at hx hy
    have hhalf : (1 / 2 : ℝ) = 1 / (((1 + 0 : ℕ) : ℝ) + 1) := by norm_num
    rw [hhalf, ReciprocalShiftSeq.dist_le_one_div_iff]
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [hx, hy]
  · let y : ReciprocalSeq ℕ := ⟨fun i ↦ if i = 0 then n else n + 1⟩
    have hcn : constNatSeq n ∈ example22Ball n := mem_example2_2Ball_iff.mpr rfl
    have hy : y ∈ example22Ball n := mem_example2_2Ball_iff.mpr rfl
    have heq : ∀ i < 1, (constNatSeq n).val i = y.val i := by
      intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl
    have hne1 : (constNatSeq n).val 1 ≠ y.val 1 := by dsimp [constNatSeq, y]; omega
    have hdist : dist (constNatSeq n) y = 1 / 2 := by
      rw [ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne1]; norm_num
    rw [← hdist]
    exact dist_le_diam_of_mem hbdd hcn hy

/-- The explicit fixed-point sequence $(n, n, 0, 0, \ldots) \in X_n$ for `example22Map`. -/
def example22FixedSeq (n : ℕ) : ReciprocalSeq ℕ :=
  ⟨fun i ↦ if i < 2 then n else 0⟩

/-- In `ReciprocalSeq ℕ`:
1. $\overline{0} \in X_0$ and $\overline{1} \in X_1$ are fixed points of `example22Map`;
2. for every $n \in \mathbb{N}$ (in particular for $n > 1$), $(n, n, 0, 0, \ldots) \in X_n$ is a
   fixed point of `example22Map`. -/
theorem isFixedPt_example2_2 (n : ℕ) :
    constNatSeq 0 ∈ example22Ball 0 ∧
      IsFixedPt example22Map (constNatSeq 0) ∧
      constNatSeq 1 ∈ example22Ball 1 ∧
      IsFixedPt example22Map (constNatSeq 1) ∧
      example22FixedSeq n ∈ example22Ball n ∧
      IsFixedPt example22Map (example22FixedSeq n) := by
  refine ⟨mem_example2_2Ball_iff.mpr rfl, ?_, mem_example2_2Ball_iff.mpr rfl, ?_,
    mem_example2_2Ball_iff.mpr rfl, ?_⟩
  · ext m
    dsimp [example22Map, constNatSeq]
    split_ifs
    · rfl
    · exact prod_eq_zero (i := 0) (mem_range.mpr (Nat.succ_pos m)) rfl
  · ext m
    dsimp [example22Map, constNatSeq]
    split_ifs
    · rfl
    · exact prod_const_one
  · ext m
    dsimp [example22Map, example22FixedSeq]
    split_ifs
    · rfl
    · exact prod_eq_zero (i := 2) (mem_range.mpr (by omega)) rfl

/-- For every $x \in \mathrm{ReciprocalSeq}\ \mathbb{N}$, the closed ball $B(x, d(x, Tx))$ contains
a fixed point of `example22Map` (specifically, $x$ itself if $Tx = x$, or the sequence agreeing
with $x$ on indices $i < k(x, Tx)$ and $0$ thereafter). -/
theorem exists_fixedPt_mem_closedBall_example2_2Map (x : ReciprocalSeq ℕ) :
    ∃ z ∈ closedBall x (dist x (example22Map x)), IsFixedPt example22Map z := by
  by_cases hfix : example22Map x = x
  · exact ⟨x, mem_closedBall_self dist_nonneg, hfix⟩
  · have hne : x ≠ example22Map x := Ne.symm hfix
    let k : ℕ := PiNat.firstDiff x.val (example22Map x).val
    have hk2 : 2 ≤ k := by
      have hval : x.val ≠ (example22Map x).val := fun h ↦ hne (ReciprocalShiftSeq.ext h)
      have hne_k : x.val k ≠ (example22Map x).val k := PiNat.apply_firstDiff_ne hval
      by_contra! hlt
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with h0 | h1
      · rw [h0] at hne_k; exact hne_k rfl
      · rw [h1] at hne_k; exact hne_k rfl
    let z : ReciprocalSeq ℕ := ⟨fun i ↦ if i < k then x.val i else 0⟩
    refine ⟨z, ?_, ?_⟩
    · rw [mem_closedBall, dist_comm, ReciprocalShiftSeq.dist_eq_of_ne hne]
      change dist x z ≤ 1 / (((k + 0 : ℕ) : ℝ) + 1)
      rw [ReciprocalShiftSeq.dist_le_one_div_iff]
      intro i hi
      dsimp [z]
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot).symm
    · ext m
      by_cases hm : m < k
      · have hx_eq : x.val m = (example22Map x).val m := PiNat.apply_eq_of_lt_firstDiff hm
        have hzm : z.val m = x.val m := by
          dsimp [z]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot
        rw [hzm, hx_eq]
        dsimp [example22Map]
        split_ifs
        · exact hzm
        · refine prod_congr rfl fun j hj ↦ ?_
          have hjm : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hm
          dsimp [z]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hjm hnot
      · have hm2 : 2 ≤ m := hk2.trans (not_lt.mp hm)
        rw [example2_2Map_apply_of_two_le z hm2]
        have hzm : z.val m = 0 := by
          dsimp [z]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hm
        rw [hzm]
        have hk_mem : k ∈ range (m + 1) := mem_range.mpr (by omega)
        have hzk : z.val k = 0 := by
          dsimp [z]; exact ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl k hlt).elim
        exact prod_eq_zero hk_mem hzk

/-- For any $n \ne m$, $(X_n, X_m)$ is a spherically complete pair in `ReciprocalSeq ℕ`,
`example22Map` is nonexpansive and noncyclic on $(X_n, X_m)$, $\mathrm{dist}(X_n, X_m) = 1$,
$\delta(X_n) = \delta(X_m) = 1/2 \le \mathrm{dist}(X_n, X_m)$, and `example22Map` has an explicit
pair of fixed points in $X_n \times X_m$ at distance $\mathrm{dist}(X_n, X_m) = 1$. -/
theorem example2_2_summary {n m : ℕ} (hnm : n ≠ m) :
    IsNonexpansive example22Map ∧
      IsSphericallyCompletePair (example22Ball n) (example22Ball m) ∧
      IsNoncyclicMap (example22Ball n) (example22Ball m) example22Map ∧
      setInfDist (example22Ball n) (example22Ball m) = 1 ∧
      diam (example22Ball n) = 1 / 2 ∧
      diam (example22Ball m) = 1 / 2 ∧
      diam (example22Ball m) ≤ setInfDist (example22Ball n) (example22Ball m) ∧
      Question2Statement (example22Ball n) (example22Ball m) example22Map := by
  have hsc_n : SphericallyCompleteSpace (example22Ball n) :=
    sphericallyCompleteSpace_closedBall (constNatSeq n) (by norm_num)
  have hsc_m : SphericallyCompleteSpace (example22Ball m) :=
    sphericallyCompleteSpace_closedBall (constNatSeq m) (by norm_num)
  have hpair_sc : IsSphericallyCompletePair (example22Ball n) (example22Ball m) :=
    isSphericallyCompletePair_iff.mpr
      ⟨⟨constNatSeq n, mem_example2_2Ball_iff.mpr rfl⟩,
        ⟨constNatSeq m, mem_example2_2Ball_iff.mpr rfl⟩, hsc_n, hsc_m⟩
  have hinf := (setInfDist_example2_2Ball hnm).1
  have hdn := diam_example2_2Ball n
  have hdm := diam_example2_2Ball m
  refine ⟨isNonexpansive_example2_2Map, hpair_sc,
    isNoncyclicMap_iff.mpr ⟨mapsTo_example2_2Ball n, mapsTo_example2_2Ball m⟩,
    hinf, hdn, hdm, by linarith, ?_⟩
  rw [question2Statement_iff]
  refine ⟨example22FixedSeq n, (isFixedPt_example2_2 n).2.2.2.2.1,
    example22FixedSeq m, (isFixedPt_example2_2 m).2.2.2.2.1,
    (isFixedPt_example2_2 n).2.2.2.2.2, (isFixedPt_example2_2 m).2.2.2.2.2, ?_⟩
  have heq : ∀ i < 0, (example22FixedSeq n).val i = (example22FixedSeq m).val i :=
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  have hne0 : (example22FixedSeq n).val 0 ≠ (example22FixedSeq m).val 0 := hnm
  rw [ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne0, hinf]
  norm_num

end Example2_2

/-! ### Prefix-product map on nonnegative vs. positive sequences (Example 2.7, `main.tex`, L406) -/

section Example2_4

variable {s : ℕ}

/-- The full prefix-product mapping $T : M \to M$ on `ReciprocalShiftSeq s α` given by
$(Tx)(n) = \prod_{i=1}^n x_i$ for all $n \ge 1$ (written in 0-based coordinates as
$\prod_{i=0}^m x_{i+1}$). -/
def example24Map {α : Type*} [CommMonoid α] (x : ReciprocalShiftSeq s α) :
    ReciprocalShiftSeq s α :=
  ⟨fun m ↦ ∏ i ∈ range (m + 1), x.val i⟩

/-- Coordinate formula for `example24Map`. -/
@[simp]
theorem example2_4Map_apply {α : Type*} [CommMonoid α] (x : ReciprocalShiftSeq s α) (m : ℕ) :
    (example24Map x).val m = ∏ i ∈ range (m + 1), x.val i := by rfl

/-- The prefix-product mapping `example24Map` is nonexpansive on `ReciprocalShiftSeq s α` for any
shift $s \in \mathbb{N}$ and commutative monoid $\alpha$. -/
theorem isNonexpansive_example2_4Map {α : Type*} [CommMonoid α] :
    IsNonexpansive (example24Map (s := s) (α := α)) := by
  rw [isNonexpansive_iff]
  intro x y
  by_cases hxy : x = y
  · rw [hxy, dist_self, dist_self]
  · let k : ℕ := PiNat.firstDiff x.val y.val
    have hdist_xy : dist x y = 1 / (((k + s : ℕ) : ℝ) + 1) := by
      rw [ReciprocalShiftSeq.dist_eq_of_ne hxy]; rfl
    rw [hdist_xy, ReciprocalShiftSeq.dist_le_one_div_iff]
    intro i hi
    rw [example2_4Map_apply, example2_4Map_apply]
    refine prod_congr rfl fun j hj ↦ ?_
    exact PiNat.apply_eq_of_lt_firstDiff
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hi)

/-- The constant sequence $a^* = (1, 1, 1, \ldots)$ in `ReciprocalShiftSeq s α`. -/
def example24AStar {α : Type*} [CommMonoid α] : ReciprocalShiftSeq s α :=
  ⟨fun _ ↦ 1⟩

/-- The sequence $b^* = (1, 2, 2, 2, \ldots)$ in `ReciprocalShiftSeq s α`. -/
def example24BStar {α : Type*} [CommMonoid α] [Add α] : ReciprocalShiftSeq s α :=
  ⟨fun i ↦ if i = 0 then 1 else 1 + 1⟩

/-- The singleton set $A = \{a^*\} \subseteq \mathrm{ReciprocalShiftSeq}\ s\ \alpha$. -/
def example24SetA {α : Type*} [CommMonoid α] : Set (ReciprocalShiftSeq s α) :=
  {example24AStar}

/-- Definitional equality for `example24SetA`. -/
theorem example2_4SetA_def {α : Type*} [CommMonoid α] :
    example24SetA (s := s) (α := α) = {example24AStar} := by rfl

/-- The closed ball $B = B(b^*, d(b^*, Tb^*)) \subseteq \mathrm{ReciprocalShiftSeq}\ s\ \alpha$. -/
def example24SetB {α : Type*} [CommMonoid α] [Add α] : Set (ReciprocalShiftSeq s α) :=
  closedBall (example24BStar (s := s) (α := α))
    (dist (example24BStar (s := s) (α := α))
      (example24Map (example24BStar (s := s) (α := α))))

/-- Definitional equality for `example24SetB`. -/
theorem example2_4SetB_def {α : Type*} [CommMonoid α] [Add α] :
    example24SetB (s := s) (α := α) =
      closedBall (example24BStar (s := s) (α := α))
        (dist (example24BStar (s := s) (α := α))
          (example24Map (example24BStar (s := s) (α := α)))) := by rfl

/-- The constant sequence $a^* = (1, 1, \ldots)$ is a fixed point of `example24Map`. -/
theorem isFixedPt_example2_4AStar {α : Type*} [CommMonoid α] :
    IsFixedPt (example24Map (s := s) (α := α)) example24AStar := by
  ext m
  simp [example24Map, example24AStar]

/-! #### Part 1: Literal nonnegative-integer carrier ($\mathbb{N}$) and counterexample -/

/-- On $\mathbb{N}$ with shift $s$, $d(b^*, Tb^*) = 1 / ((2 + s) + 1)$ (equal to $1/3$ for $s = 0$
and $1/4$ for $s = 1$). -/
theorem dist_example2_4BStar_nat :
    dist (example24BStar (s := s) (α := ℕ)) (example24Map example24BStar) =
      1 / (((2 + s : ℕ) : ℝ) + 1) := by
  have heq : ∀ i < 2,
      (example24BStar (s := s) (α := ℕ)).val i =
        (example24Map (example24BStar (s := s) (α := ℕ))).val i := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl <;> simp [example24Map, example24BStar, prod_range_succ]
  have hne :
      (example24BStar (s := s) (α := ℕ)).val 2 ≠
        (example24Map (example24BStar (s := s) (α := ℕ))).val 2 := by
    simp [example24Map, example24BStar, prod_range_succ]
  exact ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne

/-- Membership in $B = B(b^*, d(b^*, Tb^*))$ on $\mathbb{N}$: $z \in B$ iff $z_1 = 1$ and
$z_2 = 2$. -/
@[simp]
theorem mem_example2_4SetB_nat_iff {z : ReciprocalShiftSeq s ℕ} :
    z ∈ example24SetB (s := s) (α := ℕ) ↔ z.val 0 = 1 ∧ z.val 1 = 2 := by
  rw [example2_4SetB_def, dist_example2_4BStar_nat, mem_closedBall,
    ReciprocalShiftSeq.dist_le_one_div_iff]
  refine ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ i hi ↦ ?_⟩
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl
  · exact h0
  · exact h1

/-- On $\mathbb{N}$, the diameter of $B = B(b^*, d(b^*, Tb^*))$ is $\delta(B) = 1 / ((2 + s) + 1)$
(equal to $1/4$ for $s = 1$). -/
theorem diam_example2_4SetB_nat :
    diam (example24SetB (s := s) (α := ℕ)) = 1 / (((2 + s : ℕ) : ℝ) + 1) := by
  have hbdd : IsBounded (example24SetB (s := s) (α := ℕ)) := by
    rw [example2_4SetB_def]; exact isBounded_closedBall
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [mem_example2_4SetB_nat_iff] at hx hy
    rw [ReciprocalShiftSeq.dist_le_one_div_iff]
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rw [hx.1, hy.1]
    · rw [hx.2, hy.2]
  · have hb : example24BStar (s := s) (α := ℕ) ∈ example24SetB (s := s) (α := ℕ) :=
      mem_example2_4SetB_nat_iff.mpr ⟨rfl, rfl⟩
    have hTb :
        example24Map (example24BStar (s := s) (α := ℕ)) ∈ example24SetB (s := s) (α := ℕ) :=
      mem_example2_4SetB_nat_iff.mpr
        ⟨by simp [example24Map, example24BStar],
          by simp [example24Map, example24BStar, prod_range_succ]⟩
    rw [← dist_example2_4BStar_nat (s := s)]
    exact dist_le_diam_of_mem hbdd hb hTb

/-- On $\mathbb{N}$, the distance between $A = \{a^*\}$ and $B = B(b^*, d(b^*, Tb^*))$ is
$\mathrm{dist}(A, B) = 1 / ((1 + s) + 1)$ (equal to $1/3$ for $s = 1$). -/
theorem setInfDist_example2_4_nat :
    setInfDist (example24SetA (s := s) (α := ℕ)) (example24SetB (s := s) (α := ℕ)) =
      1 / (((1 + s : ℕ) : ℝ) + 1) := by
  have hdist : ∀ b ∈ example24SetB (s := s) (α := ℕ),
      dist (example24AStar (s := s) (α := ℕ)) b = 1 / (((1 + s : ℕ) : ℝ) + 1) := by
    intro b hb
    rw [mem_example2_4SetB_nat_iff] at hb
    have heq : ∀ i < 1, (example24AStar (s := s) (α := ℕ)).val i = b.val i := by
      intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hb.1.symm
    have hne1 : (example24AStar (s := s) (α := ℕ)).val 1 ≠ b.val 1 := by
      rw [hb.2]; simp [example24AStar]
    exact ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne1
  have ha : example24AStar (s := s) (α := ℕ) ∈ example24SetA (s := s) (α := ℕ) := by
    rw [example2_4SetA_def]; exact mem_singleton _
  have hb₀ : example24BStar (s := s) (α := ℕ) ∈ example24SetB (s := s) (α := ℕ) :=
    mem_example2_4SetB_nat_iff.mpr ⟨rfl, rfl⟩
  refine le_antisymm ((setInfDist_le_dist ha hb₀).trans_eq (hdist _ hb₀)) ?_
  rw [le_setInfDist_iff ⟨_, ha⟩ ⟨_, hb₀⟩]
  intro a ha' b hb'
  rw [example2_4SetA_def, mem_singleton_iff] at ha'
  rw [ha', hdist b hb']

/-- Counterexample sequence $z_0 = (1, 2, 0, 0, \ldots) \in B$ when $M$ consists of sequences of
nonnegative integers ($\mathbb{N}$). -/
def example24ZeroTailSeq : ReciprocalShiftSeq s ℕ :=
  ⟨fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0⟩

/-- On sequences of nonnegative integers ($\mathbb{N}$) for any indexing shift $s \in \mathbb{N}$
(both 0-based $s = 0$ on `ReciprocalSeq ℕ` and 1-based $s = 1$ on `OneBasedReciprocalSeq ℕ`), the
sequence $z_0 = (1, 2, 0, 0, \ldots)$ belongs to $B = B(b^*, d(b^*, Tb^*))$ and is a fixed point of
$T$ (so $d(z_0, Tz_0) = 0 \ne d(b^*, Tb^*)$), showing that $B$ is not a minimal $T$-invariant ball
when $0$ is permitted as a sequence entry. -/
theorem not_isMinimalInvariantBall_example2_4_nat :
    example24ZeroTailSeq (s := s) ∈ example24SetB (s := s) (α := ℕ) ∧
      IsFixedPt (example24Map (s := s) (α := ℕ)) (example24ZeroTailSeq (s := s)) ∧
      dist (example24ZeroTailSeq (s := s))
          (example24Map (example24ZeroTailSeq (s := s))) = 0 ∧
      ¬ IsMinimalInvariantBall (example24Map (s := s) (α := ℕ)) example24BStar
          (dist (example24BStar (s := s) (α := ℕ)) (example24Map example24BStar)) := by
  have hmem : example24ZeroTailSeq (s := s) ∈ example24SetB (s := s) (α := ℕ) :=
    mem_example2_4SetB_nat_iff.mpr ⟨rfl, rfl⟩
  have hfix : IsFixedPt (example24Map (s := s) (α := ℕ)) (example24ZeroTailSeq (s := s)) := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm0
    · rfl
    · rcases eq_or_ne m 1 with rfl | hm1
      · simp [example24Map, example24ZeroTailSeq, prod_range_succ]
      · dsimp [example24Map, example24ZeroTailSeq]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
        exact prod_eq_zero (i := 2) (mem_range.mpr (by omega)) rfl
  have hdist0 :
      dist (example24ZeroTailSeq (s := s))
        (example24Map (example24ZeroTailSeq (s := s))) = 0 := by simp [hfix.eq]
  refine ⟨hmem, hfix, hdist0, ?_⟩
  rw [isMinimalInvariantBall_iff]
  rintro ⟨_, _, hmin⟩
  have hmem_ball :
      example24ZeroTailSeq (s := s) ∈
        closedBall (example24BStar (s := s) (α := ℕ))
          (dist (example24BStar (s := s) (α := ℕ)) (example24Map example24BStar)) := by
    rwa [← example2_4SetB_def]
  have hpos : 0 < 1 / (((2 + s : ℕ) : ℝ) + 1) := by positivity
  have heq := (hmin _ hmem_ball).trans (dist_example2_4BStar_nat (s := s))
  linarith

/-- On sequences of nonnegative integers ($\mathbb{N}$), the pair $(A, B)$ and prefix-product map
$T$ satisfy all the standing hypotheses (`IsSphericallyCompletePair`, `IsBounded`,
$\delta(B) \le \mathrm{dist}(A, B)$, `IsNonexpansive`, `IsNoncyclicMap`, and $Ta^* = a^*$), yet
$B = B(b^*, d(b^*, Tb^*))$ is not a minimal $T$-invariant ball because $z_0 = (1, 2, 0, 0, \ldots)$
is a fixed point of $T$ inside $B$. -/
theorem example2_4_nat_setup_and_not_isMinimalInvariantBall :
    IsSphericallyCompletePair (example24SetA (s := s) (α := ℕ))
        (example24SetB (s := s) (α := ℕ)) ∧
      IsBounded (example24SetB (s := s) (α := ℕ)) ∧
      diam (example24SetB (s := s) (α := ℕ)) ≤
        setInfDist (example24SetA (s := s) (α := ℕ)) (example24SetB (s := s) (α := ℕ)) ∧
      IsNonexpansive (example24Map (s := s) (α := ℕ)) ∧
      IsNoncyclicMap (example24SetA (s := s) (α := ℕ)) (example24SetB (s := s) (α := ℕ))
        (example24Map (s := s) (α := ℕ)) ∧
      IsFixedPt (example24Map (s := s) (α := ℕ)) (example24AStar (s := s) (α := ℕ)) ∧
      ¬ IsMinimalInvariantBall (example24Map (s := s) (α := ℕ))
          (example24BStar (s := s) (α := ℕ))
          (dist (example24BStar (s := s) (α := ℕ)) (example24Map example24BStar)) := by
  have hA_sc : SphericallyCompleteSpace (example24SetA (s := s) (α := ℕ)) := by
    rw [example2_4SetA_def]; exact sphericallyCompleteSpace_singleton _
  have hB_sc : SphericallyCompleteSpace (example24SetB (s := s) (α := ℕ)) := by
    rw [example2_4SetB_def]; exact sphericallyCompleteSpace_closedBall _ dist_nonneg
  have ha : example24AStar (s := s) (α := ℕ) ∈ example24SetA (s := s) (α := ℕ) := by
    rw [example2_4SetA_def]; exact mem_singleton _
  have hb₀ : example24BStar (s := s) (α := ℕ) ∈ example24SetB (s := s) (α := ℕ) :=
    mem_example2_4SetB_nat_iff.mpr ⟨rfl, rfl⟩
  have hAB : IsSphericallyCompletePair (example24SetA (s := s) (α := ℕ))
      (example24SetB (s := s) (α := ℕ)) :=
    isSphericallyCompletePair_iff.mpr ⟨⟨_, ha⟩, ⟨_, hb₀⟩, hA_sc, hB_sc⟩
  have hmapsA : MapsTo (example24Map (s := s) (α := ℕ)) (example24SetA (s := s) (α := ℕ))
      (example24SetA (s := s) (α := ℕ)) := by
    intro x hx
    rw [example2_4SetA_def, mem_singleton_iff] at hx ⊢
    rw [hx, isFixedPt_example2_4AStar.eq]
  have hmapsB : MapsTo (example24Map (s := s) (α := ℕ)) (example24SetB (s := s) (α := ℕ))
      (example24SetB (s := s) (α := ℕ)) := by
    rw [example2_4SetB_def]
    exact isNonexpansive_example2_4Map.mapsTo_closedBall_dist_self _
  have hle : (1 : ℝ) / (((2 + s : ℕ) : ℝ) + 1) ≤ 1 / (((1 + s : ℕ) : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right (by decide : 1 ≤ 2) s) 1
  refine ⟨hAB, ReciprocalShiftSeq.isBounded_set _, ?_, isNonexpansive_example2_4Map,
    isNoncyclicMap_iff.mpr ⟨hmapsA, hmapsB⟩, isFixedPt_example2_4AStar,
    (not_isMinimalInvariantBall_example2_4_nat (s := s)).2.2.2⟩
  rw [diam_example2_4SetB_nat, setInfDist_example2_4_nat]
  exact hle

/-! #### Part 2: Positive-integer sequence carrier ($\mathbb{N}_+$) and repaired minimal ball -/

/-- On sequences of positive integers ($\mathbb{N}_+$) with shift $s$,
$d(b^*, Tb^*) = 1 / ((2 + s) + 1)$ (equal to $1/4$ for $s = 1$). -/
theorem dist_example2_4BStar_pnat :
    dist (example24BStar (s := s) (α := ℕ+)) (example24Map example24BStar) =
      1 / (((2 + s : ℕ) : ℝ) + 1) := by
  have heq : ∀ i < 2,
      (example24BStar (s := s) (α := ℕ+)).val i =
        (example24Map (example24BStar (s := s) (α := ℕ+))).val i := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl <;>
      simp [example24Map, example24BStar, prod_range_succ]
  have hne :
      (example24BStar (s := s) (α := ℕ+)).val 2 ≠
        (example24Map (example24BStar (s := s) (α := ℕ+))).val 2 := by
    simp only [example24Map, example24BStar, prod_range_succ, prod_range_zero, one_mul,
      ↓reduceIte, OfNat.ofNat_ne_zero]
    decide
  exact ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne

/-- Membership in $B = B(b^*, d(b^*, Tb^*))$ on $\mathbb{N}_+$: $z \in B$ iff $z_1 = 1$ and
$z_2 = 2$. -/
@[simp]
theorem mem_example2_4SetB_pnat_iff {z : ReciprocalShiftSeq s ℕ+} :
    z ∈ example24SetB (s := s) (α := ℕ+) ↔ z.val 0 = 1 ∧ z.val 1 = 2 := by
  rw [example2_4SetB_def, dist_example2_4BStar_pnat, mem_closedBall,
    ReciprocalShiftSeq.dist_le_one_div_iff]
  refine ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ i hi ↦ ?_⟩
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl
  · exact h0
  · exact h1

/-- On $\mathbb{N}_+$, the diameter of $B = B(b^*, d(b^*, Tb^*))$ is
$\delta(B) = 1 / ((2 + s) + 1)$ (equal to $1/4$ for $s = 1$). -/
theorem diam_example2_4SetB_pnat :
    diam (example24SetB (s := s) (α := ℕ+)) = 1 / (((2 + s : ℕ) : ℝ) + 1) := by
  have hbdd : IsBounded (example24SetB (s := s) (α := ℕ+)) := by
    rw [example2_4SetB_def]; exact isBounded_closedBall
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [mem_example2_4SetB_pnat_iff] at hx hy
    rw [ReciprocalShiftSeq.dist_le_one_div_iff]
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rw [hx.1, hy.1]
    · rw [hx.2, hy.2]
  · have hb : example24BStar (s := s) (α := ℕ+) ∈ example24SetB (s := s) (α := ℕ+) :=
      mem_example2_4SetB_pnat_iff.mpr ⟨rfl, rfl⟩
    have hTb :
        example24Map (example24BStar (s := s) (α := ℕ+)) ∈
          example24SetB (s := s) (α := ℕ+) :=
      mem_example2_4SetB_pnat_iff.mpr
        ⟨by simp [example24Map, example24BStar],
          by simp only [example24Map, example24BStar, prod_range_succ, prod_range_zero]; decide⟩
    rw [← dist_example2_4BStar_pnat (s := s)]
    exact dist_le_diam_of_mem hbdd hb hTb

/-- On $\mathbb{N}_+$, the distance between $A = \{a^*\}$ and $B = B(b^*, d(b^*, Tb^*))$ is
$\mathrm{dist}(A, B) = 1 / ((1 + s) + 1)$ (equal to $1/3$ for $s = 1$). -/
theorem setInfDist_example2_4_pnat :
    setInfDist (example24SetA (s := s) (α := ℕ+)) (example24SetB (s := s) (α := ℕ+)) =
      1 / (((1 + s : ℕ) : ℝ) + 1) := by
  have hdist : ∀ b ∈ example24SetB (s := s) (α := ℕ+),
      dist (example24AStar (s := s) (α := ℕ+)) b = 1 / (((1 + s : ℕ) : ℝ) + 1) := by
    intro b hb
    rw [mem_example2_4SetB_pnat_iff] at hb
    have heq : ∀ i < 1, (example24AStar (s := s) (α := ℕ+)).val i = b.val i := by
      intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hb.1.symm
    have hne1 : (example24AStar (s := s) (α := ℕ+)).val 1 ≠ b.val 1 := by
      rw [hb.2]; simp only [example24AStar]; decide
    exact ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne1
  have ha : example24AStar (s := s) (α := ℕ+) ∈ example24SetA (s := s) (α := ℕ+) := by
    rw [example2_4SetA_def]; exact mem_singleton _
  have hb₀ : example24BStar (s := s) (α := ℕ+) ∈ example24SetB (s := s) (α := ℕ+) :=
    mem_example2_4SetB_pnat_iff.mpr ⟨rfl, rfl⟩
  refine le_antisymm ((setInfDist_le_dist ha hb₀).trans_eq (hdist _ hb₀)) ?_
  rw [le_setInfDist_iff ⟨_, ha⟩ ⟨_, hb₀⟩]
  intro a ha' b hb'
  rw [example2_4SetA_def, mem_singleton_iff] at ha'
  rw [ha', hdist b hb']

/-- On sequences of positive integers ($\mathbb{N}_+$) for any indexing shift $s \in \mathbb{N}$:
$(A, B)$ is a spherically complete pair with
$\delta(B) = 1 / ((2 + s) + 1) \le 1 / ((1 + s) + 1) = \mathrm{dist}(A, B)$, $T$ is nonexpansive
and noncyclic on $(A, B)$, $a^*$ is a fixed point of $T$, and $B = B(b^*, d(b^*, Tb^*))$ is a
minimal $T$-invariant ball with $d(z, Tz) = d(b^*, Tb^*)$ for every $z \in B$. -/
theorem example2_4_pnat_shift_summary :
    IsSphericallyCompletePair (example24SetA (s := s) (α := ℕ+))
        (example24SetB (s := s) (α := ℕ+)) ∧
      diam (example24SetB (s := s) (α := ℕ+)) = 1 / (((2 + s : ℕ) : ℝ) + 1) ∧
      setInfDist (example24SetA (s := s) (α := ℕ+)) (example24SetB (s := s) (α := ℕ+)) =
        1 / (((1 + s : ℕ) : ℝ) + 1) ∧
      diam (example24SetB (s := s) (α := ℕ+)) ≤
        setInfDist (example24SetA (s := s) (α := ℕ+)) (example24SetB (s := s) (α := ℕ+)) ∧
      IsNonexpansive (example24Map (s := s) (α := ℕ+)) ∧
      IsNoncyclicMap (example24SetA (s := s) (α := ℕ+)) (example24SetB (s := s) (α := ℕ+))
        (example24Map (s := s) (α := ℕ+)) ∧
      IsFixedPt (example24Map (s := s) (α := ℕ+)) (example24AStar (s := s) (α := ℕ+)) ∧
      IsMinimalInvariantBall (example24Map (s := s) (α := ℕ+))
        (example24BStar (s := s) (α := ℕ+))
        (dist (example24BStar (s := s) (α := ℕ+)) (example24Map example24BStar)) := by
  have hA_sc : SphericallyCompleteSpace (example24SetA (s := s) (α := ℕ+)) := by
    rw [example2_4SetA_def]; exact sphericallyCompleteSpace_singleton _
  have hB_sc : SphericallyCompleteSpace (example24SetB (s := s) (α := ℕ+)) := by
    rw [example2_4SetB_def]; exact sphericallyCompleteSpace_closedBall _ dist_nonneg
  have ha : example24AStar (s := s) (α := ℕ+) ∈ example24SetA (s := s) (α := ℕ+) := by
    rw [example2_4SetA_def]; exact mem_singleton _
  have hb₀ : example24BStar (s := s) (α := ℕ+) ∈ example24SetB (s := s) (α := ℕ+) :=
    mem_example2_4SetB_pnat_iff.mpr ⟨rfl, rfl⟩
  have hAB : IsSphericallyCompletePair (example24SetA (s := s) (α := ℕ+))
      (example24SetB (s := s) (α := ℕ+)) :=
    isSphericallyCompletePair_iff.mpr ⟨⟨_, ha⟩, ⟨_, hb₀⟩, hA_sc, hB_sc⟩
  have hmapsA : MapsTo (example24Map (s := s) (α := ℕ+)) (example24SetA (s := s) (α := ℕ+))
      (example24SetA (s := s) (α := ℕ+)) := by
    intro x hx
    rw [example2_4SetA_def, mem_singleton_iff] at hx ⊢
    rw [hx, isFixedPt_example2_4AStar.eq]
  have hmapsB_ball :
      MapsTo (example24Map (s := s) (α := ℕ+))
        (closedBall (example24BStar (s := s) (α := ℕ+))
          (dist (example24BStar (s := s) (α := ℕ+)) (example24Map example24BStar)))
        (closedBall (example24BStar (s := s) (α := ℕ+))
          (dist (example24BStar (s := s) (α := ℕ+)) (example24Map example24BStar))) :=
    isNonexpansive_example2_4Map.mapsTo_closedBall_dist_self _
  have hmapsB : MapsTo (example24Map (s := s) (α := ℕ+)) (example24SetB (s := s) (α := ℕ+))
      (example24SetB (s := s) (α := ℕ+)) := by rwa [example2_4SetB_def]
  have hdistB :
      ∀ z ∈ closedBall (example24BStar (s := s) (α := ℕ+))
          (dist (example24BStar (s := s) (α := ℕ+)) (example24Map example24BStar)),
        dist z (example24Map z) =
          dist (example24BStar (s := s) (α := ℕ+)) (example24Map example24BStar) := by
    intro z hz
    rw [← example2_4SetB_def] at hz
    rw [dist_example2_4BStar_pnat]
    obtain ⟨hz0, hz1⟩ := mem_example2_4SetB_pnat_iff.mp hz
    have heq : ∀ i < 2, z.val i = (example24Map z).val i := by
      intro i hi
      have hi_cases : i = 0 ∨ i = 1 := by omega
      rcases hi_cases with rfl | rfl
      · simp [example24Map]
      · simp [example24Map, prod_range_succ, hz0, hz1]
    have hne2 : z.val 2 ≠ (example24Map z).val 2 := by
      intro h
      have hval : (z.val 2 : ℕ) = ((example24Map z).val 2 : ℕ) := congrArg PNat.val h
      have hprod : ((example24Map z).val 2 : ℕ) = 2 * (z.val 2 : ℕ) := by
        simp [example24Map, prod_range_succ, hz0, hz1]
      have hpos : 0 < (z.val 2 : ℕ) := (z.val 2).pos
      omega
    exact ReciprocalShiftSeq.dist_eq_one_div_of_forall_eq_of_ne heq hne2
  have hle : (1 : ℝ) / (((2 + s : ℕ) : ℝ) + 1) ≤ 1 / (((1 + s : ℕ) : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right (by decide : 1 ≤ 2) s) 1
  refine ⟨hAB, diam_example2_4SetB_pnat, setInfDist_example2_4_pnat, ?_,
    isNonexpansive_example2_4Map, isNoncyclicMap_iff.mpr ⟨hmapsA, hmapsB⟩,
    isFixedPt_example2_4AStar,
    isMinimalInvariantBall_iff.mpr ⟨dist_nonneg, hmapsB_ball, hdistB⟩⟩
  rw [diam_example2_4SetB_pnat, setInfDist_example2_4_pnat]
  exact hle

/-- Specialization of `example2_4_pnat_shift_summary` to $s = 1$ (`OneBasedReciprocalSeq ℕ+`),
with $\delta(B) = 1/4$ and $\mathrm{dist}(A, B) = 1/3$. -/
theorem example2_4_pnat_summary :
    IsSphericallyCompletePair (example24SetA (s := 1) (α := ℕ+))
        (example24SetB (s := 1) (α := ℕ+)) ∧
      diam (example24SetB (s := 1) (α := ℕ+)) = 1 / 4 ∧
      setInfDist (example24SetA (s := 1) (α := ℕ+)) (example24SetB (s := 1) (α := ℕ+)) =
        1 / 3 ∧
      diam (example24SetB (s := 1) (α := ℕ+)) ≤
        setInfDist (example24SetA (s := 1) (α := ℕ+)) (example24SetB (s := 1) (α := ℕ+)) ∧
      IsNonexpansive (example24Map (s := 1) (α := ℕ+)) ∧
      IsNoncyclicMap (example24SetA (s := 1) (α := ℕ+)) (example24SetB (s := 1) (α := ℕ+))
        (example24Map (s := 1) (α := ℕ+)) ∧
      IsFixedPt (example24Map (s := 1) (α := ℕ+)) (example24AStar (s := 1) (α := ℕ+)) ∧
      IsMinimalInvariantBall (example24Map (s := 1) (α := ℕ+))
        (example24BStar (s := 1) (α := ℕ+))
        (dist (example24BStar (s := 1) (α := ℕ+)) (example24Map example24BStar)) := by
  simpa only [Nat.reduceAdd, Nat.cast_ofNat,
    (by norm_num : (1 : ℝ) / (3 + 1) = 1 / 4),
    (by norm_num : (1 : ℝ) / (2 + 1) = 1 / 3)] using
    (example2_4_pnat_shift_summary (s := 1))

end Example2_4

end

-- `Papers.arxiv_2104_06748` contains underscores in the paper namespace segment, which triggers
-- Mathlib's `defsWithUnderscore` linter in `runLinter` binaries without paper-namespace exemption.
attribute [nolint defsWithUnderscore]
  ReciprocalShiftSeq.val ReciprocalSeq OneBasedReciprocalSeq
  ReciprocalShiftSeq.instDecidableEq ReciprocalShiftSeq.firstDiffShift
  ReciprocalShiftSeq.distAux ReciprocalShiftSeq.instDist ReciprocalShiftSeq.instMetricSpace
  example22Map constNatSeq example22Ball example22FixedSeq
  example24Map example24AStar example24BStar example24SetA example24SetB example24ZeroTailSeq

end Papers.arxiv_2104_06748
