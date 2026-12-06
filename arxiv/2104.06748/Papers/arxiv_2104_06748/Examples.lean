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

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Papers.arxiv_2104_06748.MainResults

/-!
# Concrete Ultrametric Examples: Positive Integers, $3$-Adic Integers, and Four-Point Space

This module formalizes Example 2.1, Example 2.6, and Example 3.2 from Karim Chaira
and Samih Lazaiz, *Best proximity points in ultrametric spaces* (`arXiv:2104.06748v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06748.sphericallyCompleteSpace_closedBall` and
  `Papers.arxiv_2104_06748.sphericallyCompleteSpace_of_finite`: spherical completeness of closed
  balls in a spherically complete ultrametric space and of arbitrary finite pseudometric spaces.
- `Papers.arxiv_2104_06748.ReciprocalPosNat`, `Papers.arxiv_2104_06748.evenPosNatSet`,
  `Papers.arxiv_2104_06748.oddPosNatSet`, and `Papers.arxiv_2104_06748.example2_1_summary`:
  the positive integers $\mathbb{N}_0$ with the reciprocal ultrametric
  $d(n, m) = \max\{1/n, 1/m\}$ ($n \ne m$), where $A = 2\mathbb{N}_0$ and $B = 2\mathbb{N}_0 + 1$
  form a proximinal pair with $\mathrm{dist}(A, B) = 0 < \min\{\delta(B), \delta(A)\}$ and
  $A_0 = B_0 = \varnothing$.
- `Papers.arxiv_2104_06748.padicThreeBallZero`, `Papers.arxiv_2104_06748.padicThreeBallOne`,
  `Papers.arxiv_2104_06748.padicThreeShift`, and `Papers.arxiv_2104_06748.example2_3_summary`:
  in the ring of $3$-adic integers $\mathbb{Z}_3$ (`ℤ_[3]`), the closed balls
  $A = B(0, 3^{-p})$ and $B = B(1, 3^{-p})$ ($p \ge 1$) are disjoint, form a spherically complete
  pair with $\delta(B) = 3^{-p}$ and $\mathrm{dist}(A, B) = 1$, and form a minimal $T$-invariant
  pair for the fixed-point-free noncyclic isometry $Tx = x + 3^p$.
- `Papers.arxiv_2104_06748.FourPointSpace`, `Papers.arxiv_2104_06748.fourPointSetA`,
  `Papers.arxiv_2104_06748.fourPointSetB`, and `Papers.arxiv_2104_06748.example3_1_summary`:
  the four-point spherically complete ultrametric space $M = \{a, b, c, d\}$ where $A = \{a, c\}$
  and $B = \{b, d\}$ form a spherically complete pair with
  $\delta(B) = 1 > 1/2 = \mathrm{dist}(A, B)$, $A_0 = \{a, c\}$, and $\mathrm{dist}(A, B) \ne 0$.

## Source correspondence

- Example 2.1 (`main.tex`, lines 225–239):
  `Papers.arxiv_2104_06748.ReciprocalPosNat`,
  `Papers.arxiv_2104_06748.evenPosNatSet`,
  `Papers.arxiv_2104_06748.oddPosNatSet`,
  `Papers.arxiv_2104_06748.isProximinal_evenPosNatSet`,
  `Papers.arxiv_2104_06748.isProximinal_oddPosNatSet`,
  `Papers.arxiv_2104_06748.isProximinalPair_even_odd`,
  `Papers.arxiv_2104_06748.setInfDist_even_odd`,
  `Papers.arxiv_2104_06748.diam_oddPosNatSet`,
  `Papers.arxiv_2104_06748.diam_evenPosNatSet`,
  `Papers.arxiv_2104_06748.example2_1_summary`.
- Example 2.6 (`main.tex`, lines 392–402):
  `Papers.arxiv_2104_06748.padicThreeBallZero`,
  `Papers.arxiv_2104_06748.padicThreeBallOne`,
  `Papers.arxiv_2104_06748.padicThreeShift`,
  `Papers.arxiv_2104_06748.padicThreeBallZero_inter_padicThreeBallOne_eq_empty`,
  `Papers.arxiv_2104_06748.setInfDist_padicThreeBalls`,
  `Papers.arxiv_2104_06748.diam_padicThreeBallOne`,
  `Papers.arxiv_2104_06748.isSphericallyCompletePair_padicThreeBalls`,
  `Papers.arxiv_2104_06748.example2_3_summary`.
- Example 3.2 (`main.tex`, lines 481–483; Kirk & Shahzad 2012):
  `Papers.arxiv_2104_06748.FourPointSpace`,
  `Papers.arxiv_2104_06748.fourPointSetA`,
  `Papers.arxiv_2104_06748.fourPointSetB`,
  `Papers.arxiv_2104_06748.isSphericallyCompletePair_fourPointSets`,
  `Papers.arxiv_2104_06748.diam_fourPointSetB`,
  `Papers.arxiv_2104_06748.setInfDist_fourPointSets`,
  `Papers.arxiv_2104_06748.example3_1_summary`.

## Formalization Notes

- `sphericallyCompleteSpace_closedBall` includes `hR : 0 ≤ R` so the closed ball is nonempty.
- Example 2.6 (`main.tex`, lines 392–402) assumes `hp : 0 < p` ("a fixed larger natural number")
  because at `p = 0` one has `3⁻⁰ = 1` and `B(0, 1) = B(1, 1) = ℤ_[3]`, so the two balls are not
  disjoint.
-/

public section

namespace Papers.arxiv_2104_06748

open Bornology Function Metric NormedSpace Set TauCeti

noncomputable section

/-! ### General spherical completeness helpers for closed balls and finite spaces -/

/-- Every closed ball $B(a, R)$ of nonnegative radius $R \ge 0$ in a spherically complete
ultrametric space $M$ is spherically complete. -/
theorem sphericallyCompleteSpace_closedBall {M : Type*} [PseudoMetricSpace M]
    [IsUltrametricDist M] [SphericallyCompleteSpace M] (a : M) {R : ℝ} (hR : 0 ≤ R) :
    SphericallyCompleteSpace (closedBall a R) := by
  refine ⟨fun {c r} hr hballs ↦ ?_⟩
  let rM : ℕ → ℝ := fun n ↦ min R (r n)
  have hrM₀ : ∀ n : ℕ, 0 ≤ rM n := fun n ↦ le_min hR (hr n)
  have hmem_iff : ∀ (n : ℕ) (x : M),
      (∃ hxB : x ∈ closedBall a R,
        (⟨x, hxB⟩ : closedBall a R) ∈ closedBall (c n) (r n)) ↔
        x ∈ closedBall (c n : M) (rM n) := by
    intro n x
    have hball_eq : closedBall a R = closedBall (c n : M) R :=
      IsUltrametricDist.closedBall_eq_of_mem (c n).2
    simp only [mem_closedBall, Subtype.dist_eq, rM, le_min_iff]
    constructor
    · rintro ⟨hxB, hxr⟩
      have hx_in : x ∈ closedBall (c n : M) R := hball_eq ▸ hxB
      exact ⟨mem_closedBall.mp hx_in, hxr⟩
    · rintro ⟨hxR, hxr⟩
      have hxB : x ∈ closedBall a R := by
        rw [hball_eq, mem_closedBall]
        exact hxR
      exact ⟨hxB, hxr⟩
  have hballsM : Antitone (fun n : ℕ ↦ closedBall (c n : M) (rM n)) := by
    intro m n hmn x hx
    obtain ⟨hxB, hxn⟩ := (hmem_iff n x).mpr hx
    exact (hmem_iff m x).mp ⟨hxB, hballs hmn hxn⟩
  obtain ⟨x, hx⟩ := SphericallyCompleteSpace.nonempty_iInter_closedBall hrM₀ hballsM
  obtain ⟨hxB, _⟩ := (hmem_iff 0 x).mpr (mem_iInter.mp hx 0)
  refine ⟨⟨x, hxB⟩, mem_iInter.mpr fun n ↦ ?_⟩
  obtain ⟨_, hxn⟩ := (hmem_iff n x).mpr (mem_iInter.mp hx n)
  exact hxn

/-- Every finite pseudometric space is spherically complete. -/
theorem sphericallyCompleteSpace_of_finite (α : Type*) [PseudoMetricSpace α] [Finite α] :
    SphericallyCompleteSpace α where
  nonempty_iInter_closedBall {c r} hr hballs := by
    obtain ⟨x, hx⟩ := Finite.exists_infinite_fiber c
    refine ⟨x, mem_iInter.mpr fun m ↦ ?_⟩
    obtain ⟨n, hnx, hmn⟩ := (Set.infinite_coe_iff.mp hx).exists_gt m
    have hcn : c n = x := by simpa using hnx
    have hmem : x ∈ closedBall (c n) (r n) := by
      rw [← hcn]
      exact mem_closedBall_self (hr n)
    exact hballs hmn.le hmem

/-! ### Positive integers with reciprocal ultrametric (`main.tex`, lines 225–239) -/

section Example2_1

/-- The set $\mathbb{N}_0$ of positive integers endowed with the reciprocal ultrametric
$d(n, m) = 0$ if $n = m$ and $\max\{1/n, 1/m\}$ otherwise. -/
structure ReciprocalPosNat where
  /-- Underlying positive integer $n \in \mathbb{N}_+$. -/
  val : ℕ+
  deriving DecidableEq

/-- Explicit reciprocal distance formula on `ReciprocalPosNat`: $0$ if $n = m$ and
$\max\{1/n, 1/m\}$ otherwise. -/
def reciprocalPosNatDist (n m : ReciprocalPosNat) : ℝ :=
  if n = m then 0 else max (1 / ((n.val : ℕ) : ℝ)) (1 / ((m.val : ℕ) : ℝ))

/-- `Dist` instance on `ReciprocalPosNat` given by `reciprocalPosNatDist`. -/
instance instDistReciprocalPosNat : Dist ReciprocalPosNat where
  dist := reciprocalPosNatDist

/-- Unfolding lemma for `dist` on `ReciprocalPosNat`. -/
@[simp]
theorem ReciprocalPosNat.dist_eq (n m : ReciprocalPosNat) :
    dist n m = if n = m then 0 else max (1 / ((n.val : ℕ) : ℝ)) (1 / ((m.val : ℕ) : ℝ)) := by
  rfl

/-- For any $n \in \mathbb{N}_0$, the reciprocal $1 / n$ is strictly positive. -/
theorem ReciprocalPosNat.one_div_pos (n : ReciprocalPosNat) :
    0 < 1 / ((n.val : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < ((n.val : ℕ) : ℝ) := Nat.cast_pos.mpr n.val.pos
  positivity

/-- For any $n \in \mathbb{N}_0$, the reciprocal $1 / n$ is at most $1$. -/
theorem ReciprocalPosNat.one_div_le_one (n : ReciprocalPosNat) :
    1 / ((n.val : ℕ) : ℝ) ≤ 1 := by
  have hn : (1 : ℝ) ≤ ((n.val : ℕ) : ℝ) := Nat.one_le_cast.mpr n.val.pos
  exact div_le_one_of_le₀ hn (by positivity)

/-- Strong triangle inequality on `ReciprocalPosNat`. -/
theorem ReciprocalPosNat.dist_triangle_max (x y z : ReciprocalPosNat) :
    dist x z ≤ max (dist x y) (dist y z) := by
  by_cases hxz : x = z
  · subst hxz
    simp only [dist_eq, ↓reduceIte]
    have h1 : 0 ≤ dist x y := by
      rw [dist_eq]
      split_ifs
      · exact le_rfl
      · exact le_max_of_le_left (one_div_pos x).le
    exact le_max_of_le_left h1
  · by_cases hxy : x = y
    · subst hxy
      exact le_max_right _ _
    · by_cases hyz : y = z
      · subst hyz
        exact le_max_left _ _
      · simp only [dist_eq, hxz, hxy, hyz, ↓reduceIte]
        refine max_le ?_ ?_
        · exact le_max_of_le_left (le_max_left _ _)
        · exact le_max_of_le_right (le_max_right _ _)

/-- `MetricSpace` instance on `ReciprocalPosNat`. -/
instance instMetricSpaceReciprocalPosNat : MetricSpace ReciprocalPosNat where
  dist_self x := by simp
  dist_comm x y := by
    simp only [ReciprocalPosNat.dist_eq]
    by_cases hxy : x = y
    · subst hxy
      rfl
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte, max_comm]
  dist_triangle x y z :=
    (ReciprocalPosNat.dist_triangle_max x y z).trans
      (max_le_add_of_nonneg
        (by
          rw [ReciprocalPosNat.dist_eq]
          split_ifs
          · exact le_rfl
          · exact le_max_of_le_left (ReciprocalPosNat.one_div_pos x).le)
        (by
          rw [ReciprocalPosNat.dist_eq]
          split_ifs
          · exact le_rfl
          · exact le_max_of_le_left (ReciprocalPosNat.one_div_pos y).le))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp only [ReciprocalPosNat.dist_eq, hne, ↓reduceIte] at h
    have hpos : 0 < max (1 / ((x.val : ℕ) : ℝ)) (1 / ((y.val : ℕ) : ℝ)) :=
      lt_max_of_lt_left (ReciprocalPosNat.one_div_pos x)
    exact hpos.ne' h

/-- `IsUltrametricDist` instance on `ReciprocalPosNat`. -/
instance instIsUltrametricDistReciprocalPosNat : IsUltrametricDist ReciprocalPosNat where
  dist_triangle_max := ReciprocalPosNat.dist_triangle_max

/-- The set $A = 2\mathbb{N}_0 = \{2, 4, \ldots\}$ of even positive integers in
`ReciprocalPosNat`. -/
def evenPosNatSet : Set ReciprocalPosNat :=
  {x | Even (x.val : ℕ)}

/-- The set $B = 2\mathbb{N}_0 + 1 = \{1, 3, \ldots\}$ of odd positive integers in
`ReciprocalPosNat`. -/
def oddPosNatSet : Set ReciprocalPosNat :=
  {x | Odd (x.val : ℕ)}

/-- Membership characterization for `evenPosNatSet`. -/
@[simp]
theorem mem_evenPosNatSet_iff {x : ReciprocalPosNat} :
    x ∈ evenPosNatSet ↔ Even (x.val : ℕ) :=
  Iff.rfl

/-- Membership characterization for `oddPosNatSet`. -/
@[simp]
theorem mem_oddPosNatSet_iff {x : ReciprocalPosNat} :
    x ∈ oddPosNatSet ↔ Odd (x.val : ℕ) :=
  Iff.rfl

/-- The set $A = 2\mathbb{N}_0$ of even positive integers is nonempty. -/
theorem evenPosNatSet_nonempty : evenPosNatSet.Nonempty :=
  ⟨⟨⟨2, by decide⟩⟩, ⟨1, rfl⟩⟩

/-- The set $B = 2\mathbb{N}_0 + 1$ of odd positive integers is nonempty. -/
theorem oddPosNatSet_nonempty : oddPosNatSet.Nonempty :=
  ⟨⟨⟨1, by decide⟩⟩, ⟨0, rfl⟩⟩

/-- Every subset of `ReciprocalPosNat` is bounded (all distances are at most $1$). -/
theorem isBounded_reciprocalPosNat (S : Set ReciprocalPosNat) : IsBounded S := by
  refine isBounded_iff.mpr ⟨1, fun x _ y _ ↦ ?_⟩
  rw [ReciprocalPosNat.dist_eq]
  split_ifs
  · norm_num
  · exact max_le (ReciprocalPosNat.one_div_le_one x) (ReciprocalPosNat.one_div_le_one y)

/-- The set $A = 2\mathbb{N}_0$ of even positive integers is proximinal in `ReciprocalPosNat`. -/
theorem isProximinal_evenPosNatSet : IsProximinal evenPosNatSet := by
  rw [isProximinal_def]
  intro x
  by_cases hx : x ∈ evenPosNatSet
  · exact ⟨x, self_mem_metricProjSet hx⟩
  · let a₀ : ReciprocalPosNat := ⟨⟨2 * (x.val : ℕ), Nat.mul_pos (by decide) x.val.pos⟩⟩
    have ha₀ : a₀ ∈ evenPosNatSet := ⟨(x.val : ℕ), by dsimp [a₀]; ring⟩
    have hne : x ≠ a₀ := fun h ↦ hx (h ▸ ha₀)
    have hle_val : ((x.val : ℕ) : ℝ) ≤ ((a₀.val : ℕ) : ℝ) := by
      dsimp [a₀]
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((x.val : ℕ) : ℝ) := Nat.cast_pos.mpr x.val.pos
    have hdiv_le : 1 / ((a₀.val : ℕ) : ℝ) ≤ 1 / ((x.val : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpos hle_val
    have hdist_a₀ : dist x a₀ = 1 / ((x.val : ℕ) : ℝ) := by
      simp only [ReciprocalPosNat.dist_eq, hne, ↓reduceIte, max_eq_left hdiv_le]
    refine ⟨a₀, (mem_metricProjSet_iff_forall_dist_le evenPosNatSet_nonempty).mpr ⟨ha₀, ?_⟩⟩
    intro z hz
    have hxz : x ≠ z := fun h ↦ hx (h ▸ hz)
    simp only [hdist_a₀, ReciprocalPosNat.dist_eq, hxz, ↓reduceIte, le_max_iff, le_rfl, true_or]

/-- The set $B = 2\mathbb{N}_0 + 1$ of odd positive integers is proximinal in
`ReciprocalPosNat`. -/
theorem isProximinal_oddPosNatSet : IsProximinal oddPosNatSet := by
  rw [isProximinal_def]
  intro x
  by_cases hx : x ∈ oddPosNatSet
  · exact ⟨x, self_mem_metricProjSet hx⟩
  · let b₀ : ReciprocalPosNat := ⟨⟨2 * (x.val : ℕ) + 1, Nat.succ_pos _⟩⟩
    have hb₀ : b₀ ∈ oddPosNatSet := ⟨(x.val : ℕ), rfl⟩
    have hne : x ≠ b₀ := fun h ↦ hx (h ▸ hb₀)
    have hle_val : ((x.val : ℕ) : ℝ) ≤ ((b₀.val : ℕ) : ℝ) := by
      dsimp [b₀]
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((x.val : ℕ) : ℝ) := Nat.cast_pos.mpr x.val.pos
    have hdiv_le : 1 / ((b₀.val : ℕ) : ℝ) ≤ 1 / ((x.val : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpos hle_val
    have hdist_b₀ : dist x b₀ = 1 / ((x.val : ℕ) : ℝ) := by
      simp only [ReciprocalPosNat.dist_eq, hne, ↓reduceIte, max_eq_left hdiv_le]
    refine ⟨b₀, (mem_metricProjSet_iff_forall_dist_le oddPosNatSet_nonempty).mpr ⟨hb₀, ?_⟩⟩
    intro z hz
    have hxz : x ≠ z := fun h ↦ hx (h ▸ hz)
    simp only [hdist_b₀, ReciprocalPosNat.dist_eq, hxz, ↓reduceIte, le_max_iff, le_rfl, true_or]

/-- The pair $(A, B) = (2\mathbb{N}_0, 2\mathbb{N}_0 + 1)$ is a proximinal pair in
`ReciprocalPosNat`. -/
theorem isProximinalPair_even_odd : IsProximinalPair evenPosNatSet oddPosNatSet :=
  isProximinalPair_iff.mpr
    ⟨evenPosNatSet_nonempty, oddPosNatSet_nonempty,
      isProximinal_evenPosNatSet, isProximinal_oddPosNatSet⟩

/-- In `ReciprocalPosNat`, the infimal distance between $A = 2\mathbb{N}_0$ and
$B = 2\mathbb{N}_0 + 1$ is $\mathrm{dist}(A, B) = 0$. -/
theorem setInfDist_even_odd : setInfDist evenPosNatSet oddPosNatSet = 0 := by
  refine le_antisymm ?_ (setInfDist_nonneg evenPosNatSet oddPosNatSet)
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  let a : ReciprocalPosNat := ⟨⟨2 * (n + 1), by omega⟩⟩
  let b : ReciprocalPosNat := ⟨⟨2 * (n + 1) + 1, by omega⟩⟩
  have ha : a ∈ evenPosNatSet := ⟨n + 1, by dsimp [a]; ring⟩
  have hb : b ∈ oddPosNatSet := ⟨n + 1, rfl⟩
  have hab_ne : a ≠ b := by
    intro h
    have : (a.val : ℕ) = (b.val : ℕ) := congrArg (fun z ↦ (z.val : ℕ)) h
    dsimp [a, b] at this
    omega
  have hdiv_le : 1 / ((b.val : ℕ) : ℝ) ≤ 1 / ((a.val : ℕ) : ℝ) := by
    refine one_div_le_one_div_of_le (by dsimp [a]; positivity) ?_
    dsimp [a, b]
    push_cast
    linarith
  have hdist : dist a b = 1 / ((2 * (n + 1) : ℕ) : ℝ) := by
    simp only [ReciprocalPosNat.dist_eq, hab_ne, ↓reduceIte, max_eq_left hdiv_le]
    rfl
  have hle_n : 1 / ((2 * (n + 1) : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    linarith
  have hlt : dist a b < setInfDist evenPosNatSet oddPosNatSet :=
    (hdist.trans_le hle_n).trans_lt hn
  exact hlt.not_ge (setInfDist_le_dist ha hb)

/-- In `ReciprocalPosNat`, the diameter of $B = 2\mathbb{N}_0 + 1$ is $\delta(B) = 1$. -/
theorem diam_oddPosNatSet : diam oddPosNatSet = 1 := by
  have hbdd : IsBounded oddPosNatSet := isBounded_reciprocalPosNat oddPosNatSet
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ ?_
    rw [ReciprocalPosNat.dist_eq]
    split_ifs
    · norm_num
    · exact max_le (ReciprocalPosNat.one_div_le_one x) (ReciprocalPosNat.one_div_le_one y)
  · let b₁ : ReciprocalPosNat := ⟨⟨1, by decide⟩⟩
    let b₃ : ReciprocalPosNat := ⟨⟨3, by decide⟩⟩
    have hb₁ : b₁ ∈ oddPosNatSet := ⟨0, rfl⟩
    have hb₃ : b₃ ∈ oddPosNatSet := ⟨1, rfl⟩
    have hne : b₁ ≠ b₃ := by decide
    have hval1 : ((b₁.val : ℕ) : ℝ) = 1 := by norm_num [b₁]
    have hval3 : ((b₃.val : ℕ) : ℝ) = 3 := by norm_num [b₃]
    have hdist : dist b₁ b₃ = 1 := by
      simp only [ReciprocalPosNat.dist_eq, hne, ↓reduceIte, hval1, hval3]
      norm_num
    rw [← hdist]
    exact dist_le_diam_of_mem hbdd hb₁ hb₃

/-- In `ReciprocalPosNat`, the diameter of $A = 2\mathbb{N}_0$ is $\delta(A) = 1/2$. -/
theorem diam_evenPosNatSet : diam evenPosNatSet = 1 / 2 := by
  have hle_half : ∀ x ∈ evenPosNatSet, 1 / ((x.val : ℕ) : ℝ) ≤ 1 / 2 := by
    rintro x ⟨k, hk⟩
    have hx_pos : 0 < (x.val : ℕ) := x.val.pos
    have hx_ge : 2 ≤ (x.val : ℕ) := by omega
    have hx_ge_real : (2 : ℝ) ≤ ((x.val : ℕ) : ℝ) := by exact_mod_cast hx_ge
    exact one_div_le_one_div_of_le (by norm_num) hx_ge_real
  have hbdd : IsBounded evenPosNatSet := isBounded_reciprocalPosNat evenPosNatSet
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [ReciprocalPosNat.dist_eq]
    split_ifs
    · norm_num
    · exact max_le (hle_half x hx) (hle_half y hy)
  · let a₂ : ReciprocalPosNat := ⟨⟨2, by decide⟩⟩
    let a₄ : ReciprocalPosNat := ⟨⟨4, by decide⟩⟩
    have ha₂ : a₂ ∈ evenPosNatSet := ⟨1, rfl⟩
    have ha₄ : a₄ ∈ evenPosNatSet := ⟨2, rfl⟩
    have hne : a₂ ≠ a₄ := by decide
    have hval2 : ((a₂.val : ℕ) : ℝ) = 2 := by norm_num [a₂]
    have hval4 : ((a₄.val : ℕ) : ℝ) = 4 := by norm_num [a₄]
    have hdist : dist a₂ a₄ = 1 / 2 := by
      simp only [ReciprocalPosNat.dist_eq, hne, ↓reduceIte, hval2, hval4]
      norm_num
    rw [← hdist]
    exact dist_le_diam_of_mem hbdd ha₂ ha₄

/-- For the even and odd subsets $(A, B) = (2\mathbb{N}_0, 2\mathbb{N}_0 + 1)$ of
`ReciprocalPosNat`, $(A, B)$ is a proximinal pair with $\mathrm{dist}(A, B) = 0$,
$\delta(B) = 1$, $\delta(A) = 1/2$, $\mathrm{dist}(A, B) < \min\{\delta(B), \delta(A)\}$, and
$A_0 = B_0 = \varnothing$. -/
theorem example2_1_summary :
    IsProximinalPair evenPosNatSet oddPosNatSet ∧
      setInfDist evenPosNatSet oddPosNatSet = 0 ∧
      diam oddPosNatSet = 1 ∧
      diam evenPosNatSet = 1 / 2 ∧
      setInfDist evenPosNatSet oddPosNatSet < min (diam oddPosNatSet) (diam evenPosNatSet) ∧
      proximalSubset evenPosNatSet oddPosNatSet = ∅ ∧
      proximalSubset oddPosNatSet evenPosNatSet = ∅ := by
  refine ⟨isProximinalPair_even_odd, setInfDist_even_odd, diam_oddPosNatSet, diam_evenPosNatSet, ?_,
    ?_, ?_⟩
  · rw [setInfDist_even_odd, diam_oddPosNatSet, diam_evenPosNatSet]
    norm_num
  · ext a
    simp only [mem_proximalSubset_iff, setInfDist_even_odd, mem_empty_iff_false, iff_false,
      not_and, not_exists]
    rintro ha b hb hdist
    have hne : a ≠ b := by
      rintro rfl
      obtain ⟨k, hk⟩ := ha
      obtain ⟨m, hm⟩ := hb
      omega
    have hpos : 0 < dist a b := dist_pos.mpr hne
    exact hpos.ne' hdist
  · ext b
    simp only [mem_proximalSubset_symm_iff, setInfDist_even_odd, mem_empty_iff_false, iff_false,
      not_and, not_exists]
    rintro hb a ha hdist
    have hne : a ≠ b := by
      rintro rfl
      obtain ⟨k, hk⟩ := ha
      obtain ⟨m, hm⟩ := hb
      omega
    have hpos : 0 < dist a b := dist_pos.mpr hne
    exact hpos.ne' hdist

end Example2_1

/-! ### $3$-adic integers $\mathbb{Z}_3$ (`main.tex`, lines 392–402) -/

section Example2_3

/-- Primality witness for $p = 3$, enabling the $3$-adic integer ring `ℤ_[3]`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The closed ball $A = B(0, 3^{-p}) \subseteq \mathbb{Z}_3$. -/
def padicThreeBallZero (p : ℕ) : Set ℤ_[3] :=
  closedBall (0 : ℤ_[3]) ((3 : ℝ)⁻¹ ^ p)

/-- The closed ball $B = B(1, 3^{-p}) \subseteq \mathbb{Z}_3$. -/
def padicThreeBallOne (p : ℕ) : Set ℤ_[3] :=
  closedBall (1 : ℤ_[3]) ((3 : ℝ)⁻¹ ^ p)

/-- The translation mapping $Tx = x + 3^p$ on $\mathbb{Z}_3$. -/
def padicThreeShift (p : ℕ) (x : ℤ_[3]) : ℤ_[3] :=
  x + (3 : ℤ_[3]) ^ p

/-- The $3$-adic norm of $3^p \in \mathbb{Z}_3$ is $3^{-p}$. -/
theorem norm_padicThree_pow (p : ℕ) : ‖((3 : ℤ_[3]) ^ p)‖ = (3 : ℝ)⁻¹ ^ p := by
  have h3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 3))
  rw [norm_pow, h3]

/-- For $p \ge 1$, $3^{-p} < 1$. -/
theorem padicThree_inv_pow_lt_one {p : ℕ} (hp : 0 < p) : (3 : ℝ)⁻¹ ^ p < 1 :=
  pow_lt_one₀ (by positivity) (by norm_num) hp.ne'

/-- For $p \ge 1$, the balls $A = B(0, 3^{-p})$ and $B = B(1, 3^{-p})$ in $\mathbb{Z}_3$ are
disjoint: $A \cap B = \varnothing$. -/
theorem padicThreeBallZero_inter_padicThreeBallOne_eq_empty {p : ℕ} (hp : 0 < p) :
    padicThreeBallZero p ∩ padicThreeBallOne p = ∅ := by
  ext x
  simp only [mem_inter_iff, padicThreeBallZero, padicThreeBallOne, mem_closedBall,
    mem_empty_iff_false, iff_false, not_and]
  intro hx0 hx1
  have h1 : (1 : ℝ) ≤ max (dist (0 : ℤ_[3]) x) (dist x 1) := by
    have hd01 : dist (0 : ℤ_[3]) 1 = 1 := by simp [dist_eq_norm]
    rw [← hd01]
    exact dist_triangle_max (0 : ℤ_[3]) x 1
  have hmax : max (dist (0 : ℤ_[3]) x) (dist x 1) ≤ (3 : ℝ)⁻¹ ^ p := by
    rw [dist_comm (0 : ℤ_[3]) x]
    exact max_le hx0 hx1
  have hlt : (3 : ℝ)⁻¹ ^ p < 1 := padicThree_inv_pow_lt_one hp
  linarith

/-- For $p \ge 1$, every $a \in A = B(0, 3^{-p})$ and $b \in B = B(1, 3^{-p})$ in $\mathbb{Z}_3$
have distance $d(a, b) = 1$. -/
theorem dist_eq_one_of_mem_padicThreeBalls {p : ℕ} (hp : 0 < p) {a b : ℤ_[3]}
    (ha : a ∈ padicThreeBallZero p) (hb : b ∈ padicThreeBallOne p) :
    dist a b = 1 := by
  have hdisj : Disjoint (padicThreeBallZero p) (padicThreeBallOne p) :=
    disjoint_iff_inter_eq_empty.mpr (padicThreeBallZero_inter_padicThreeBallOne_eq_empty hp)
  have h0 : (0 : ℤ_[3]) ∈ padicThreeBallZero p := mem_closedBall_self (by positivity)
  have h1 : (1 : ℤ_[3]) ∈ padicThreeBallOne p := mem_closedBall_self (by positivity)
  rw [dist_eq_of_disjoint_closedBall hdisj ha h0 hb h1]
  simp [dist_eq_norm]

/-- For $p \ge 1$, the distance between $A = B(0, 3^{-p})$ and $B = B(1, 3^{-p})$ in
$\mathbb{Z}_3$ is $\mathrm{dist}(A, B) = 1$. -/
theorem setInfDist_padicThreeBalls {p : ℕ} (hp : 0 < p) :
    setInfDist (padicThreeBallZero p) (padicThreeBallOne p) = 1 := by
  have hA : (padicThreeBallZero p).Nonempty :=
    ⟨0, mem_closedBall_self (by positivity)⟩
  have hB : (padicThreeBallOne p).Nonempty :=
    ⟨1, mem_closedBall_self (by positivity)⟩
  refine le_antisymm ?_ ?_
  · have h0 : (0 : ℤ_[3]) ∈ padicThreeBallZero p := mem_closedBall_self (by positivity)
    have h1 : (1 : ℤ_[3]) ∈ padicThreeBallOne p := mem_closedBall_self (by positivity)
    calc
      setInfDist (padicThreeBallZero p) (padicThreeBallOne p) ≤ dist (0 : ℤ_[3]) 1 :=
        setInfDist_le_dist h0 h1
      _ = 1 := by simp [dist_eq_norm]
  · rw [le_setInfDist_iff hA hB]
    intro a ha b hb
    rw [dist_eq_one_of_mem_padicThreeBalls hp ha hb]

/-- The diameter of $B = B(1, 3^{-p}) \subseteq \mathbb{Z}_3$ is $\delta(B) = 3^{-p}$. -/
theorem diam_padicThreeBallOne (p : ℕ) :
    diam (padicThreeBallOne p) = (3 : ℝ)⁻¹ ^ p := by
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [padicThreeBallOne, mem_closedBall] at hx hy
    calc
      dist x y ≤ max (dist x 1) (dist 1 y) := dist_triangle_max x 1 y
      _ ≤ (3 : ℝ)⁻¹ ^ p := max_le hx (by simpa only [dist_comm] using hy)
  · have h1 : (1 : ℤ_[3]) ∈ padicThreeBallOne p := mem_closedBall_self (by positivity)
    have h2 : (1 : ℤ_[3]) + (3 : ℤ_[3]) ^ p ∈ padicThreeBallOne p := by
      rw [padicThreeBallOne, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_padicThree_pow]
    have hdist : dist (1 : ℤ_[3]) (1 + (3 : ℤ_[3]) ^ p) = (3 : ℝ)⁻¹ ^ p := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_padicThree_pow]
    rw [← hdist]
    exact dist_le_diam_of_mem isBounded_closedBall h1 h2

/-- The pair $(A, B) = (B(0, 3^{-p}), B(1, 3^{-p}))$ is a spherically complete pair in
$\mathbb{Z}_3$. -/
theorem isSphericallyCompletePair_padicThreeBalls (p : ℕ) :
    IsSphericallyCompletePair (padicThreeBallZero p) (padicThreeBallOne p) :=
  isSphericallyCompletePair_iff.mpr
    ⟨⟨0, mem_closedBall_self (by positivity)⟩,
      ⟨1, mem_closedBall_self (by positivity)⟩,
      sphericallyCompleteSpace_closedBall (0 : ℤ_[3]) (by positivity),
      sphericallyCompleteSpace_closedBall (1 : ℤ_[3]) (by positivity)⟩

/-- On $\mathbb{Z}_3$ for $p \ge 1$, the balls $A = B(0, 3^{-p})$ and $B = B(1, 3^{-p})$ are
disjoint and form a spherically complete pair with $\delta(B) = 3^{-p}$ and
$\mathrm{dist}(A, B) = 1$, and the translation $Tx = x + 3^p$ is a fixed-point-free noncyclic
isometry with $|z - Tz|_3 = 3^{-p}$ for every $z \in \mathbb{Z}_3$, making $A$ and $B$ minimal
$T$-invariant balls. -/
theorem example2_3_summary {p : ℕ} (hp : 0 < p) :
    padicThreeBallZero p ∩ padicThreeBallOne p = ∅ ∧
      IsSphericallyCompletePair (padicThreeBallZero p) (padicThreeBallOne p) ∧
      diam (padicThreeBallOne p) = (3 : ℝ)⁻¹ ^ p ∧
      setInfDist (padicThreeBallZero p) (padicThreeBallOne p) = 1 ∧
      Isometry (padicThreeShift p) ∧
      IsNoncyclicMap (padicThreeBallZero p) (padicThreeBallOne p) (padicThreeShift p) ∧
      (∀ z : ℤ_[3], dist z (padicThreeShift p z) = (3 : ℝ)⁻¹ ^ p) ∧
      (∀ z : ℤ_[3], ¬ IsFixedPt (padicThreeShift p) z) ∧
      IsMinimalInvariantBall (padicThreeShift p) 0 ((3 : ℝ)⁻¹ ^ p) ∧
      IsMinimalInvariantBall (padicThreeShift p) 1 ((3 : ℝ)⁻¹ ^ p) := by
  have hdist : ∀ z : ℤ_[3], dist z (padicThreeShift p z) = (3 : ℝ)⁻¹ ^ p := by
    intro z
    rw [padicThreeShift, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_padicThree_pow]
  have hiso : Isometry (padicThreeShift p) :=
    Isometry.of_dist_eq fun x y ↦ by
      simp only [padicThreeShift, dist_eq_norm, add_sub_add_right_eq_sub]
  have hmaps0 : MapsTo (padicThreeShift p) (padicThreeBallZero p) (padicThreeBallZero p) := by
    intro x hx
    rw [padicThreeBallZero, mem_closedBall] at hx ⊢
    calc
      dist (padicThreeShift p x) 0 ≤ max (dist (padicThreeShift p x) x) (dist x 0) :=
        dist_triangle_max (padicThreeShift p x) x 0
      _ ≤ (3 : ℝ)⁻¹ ^ p := by
        rw [dist_comm (padicThreeShift p x) x, hdist x]
        exact max_le le_rfl hx
  have hmaps1 : MapsTo (padicThreeShift p) (padicThreeBallOne p) (padicThreeBallOne p) := by
    intro x hx
    rw [padicThreeBallOne, mem_closedBall] at hx ⊢
    calc
      dist (padicThreeShift p x) 1 ≤ max (dist (padicThreeShift p x) x) (dist x 1) :=
        dist_triangle_max (padicThreeShift p x) x 1
      _ ≤ (3 : ℝ)⁻¹ ^ p := by
        rw [dist_comm (padicThreeShift p x) x, hdist x]
        exact max_le le_rfl hx
  refine ⟨padicThreeBallZero_inter_padicThreeBallOne_eq_empty hp,
    isSphericallyCompletePair_padicThreeBalls p,
    diam_padicThreeBallOne p,
    setInfDist_padicThreeBalls hp,
    hiso,
    isNoncyclicMap_iff.mpr ⟨hmaps0, hmaps1⟩,
    hdist,
    fun z hz ↦ ?_,
    isMinimalInvariantBall_iff.mpr ⟨by positivity, hmaps0, fun z _ ↦ hdist z⟩,
    isMinimalInvariantBall_iff.mpr ⟨by positivity, hmaps1, fun z _ ↦ hdist z⟩⟩
  have hpos : 0 < (3 : ℝ)⁻¹ ^ p := by positivity
  have h0 : dist z (padicThreeShift p z) = 0 := by simp [hz.eq]
  linarith [hdist z]

end Example2_3

/-! ### Four-point ultrametric space (Example 3.2, `main.tex`, lines 481–483) -/

section Example3_1

/-- The four-point carrier $M = \{a, b, c, d\}$. -/
inductive FourPointSpace
  /-- First point $a \in M$. -/
  | a
  /-- Second point $b \in M$. -/
  | b
  /-- Third point $c \in M$. -/
  | c
  /-- Fourth point $d \in M$. -/
  | d
  deriving DecidableEq

/-- `Fintype` instance on `FourPointSpace`. -/
instance instFintypeFourPointSpace : Fintype FourPointSpace where
  elems := {.a, .b, .c, .d}
  complete x := by cases x <;> decide

/-- The ultrametric distance on $M = \{a, b, c, d\}$ with $d(a, b) = d(c, d) = 1/2$ and
$d(a, c) = d(a, d) = d(b, c) = d(b, d) = 1$. -/
def fourPointDist : FourPointSpace → FourPointSpace → ℝ
  | .a, .a | .b, .b | .c, .c | .d, .d => 0
  | .a, .b | .b, .a | .c, .d | .d, .c => 1 / 2
  | .a, .c | .a, .d | .b, .c | .b, .d | .c, .a | .c, .b | .d, .a | .d, .b => 1

/-- `Dist` instance on `FourPointSpace` given by `fourPointDist`. -/
instance instDistFourPointSpace : Dist FourPointSpace where
  dist := fourPointDist

/-- Strong triangle inequality on `FourPointSpace`. -/
theorem FourPointSpace.dist_triangle_max (x y z : FourPointSpace) :
    dist x z ≤ max (dist x y) (dist y z) := by
  cases x <;> cases y <;> cases z <;>
    change fourPointDist _ _ ≤ max (fourPointDist _ _) (fourPointDist _ _) <;>
    dsimp [fourPointDist] <;> norm_num

/-- `MetricSpace` instance on `FourPointSpace`. -/
instance instMetricSpaceFourPointSpace : MetricSpace FourPointSpace where
  dist_self x := by cases x <;> rfl
  dist_comm x y := by cases x <;> cases y <;> rfl
  dist_triangle x y z := by
    cases x <;> cases y <;> cases z <;>
      change fourPointDist _ _ ≤ fourPointDist _ _ + fourPointDist _ _ <;>
      dsimp [fourPointDist] <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    cases x <;> cases y <;>
      first | rfl | (change fourPointDist _ _ = 0 at h; dsimp [fourPointDist] at h; norm_num at h)

/-- `IsUltrametricDist` instance on `FourPointSpace`. -/
instance instIsUltrametricDistFourPointSpace : IsUltrametricDist FourPointSpace where
  dist_triangle_max := FourPointSpace.dist_triangle_max

/-- `SphericallyCompleteSpace` instance on `FourPointSpace`. -/
instance instSphericallyCompleteSpaceFourPointSpace :
    SphericallyCompleteSpace FourPointSpace :=
  sphericallyCompleteSpace_of_finite FourPointSpace

/-- Every subset of `FourPointSpace` is spherically complete (since `FourPointSpace` is finite). -/
instance instSphericallyCompleteSpaceFourPointSubtype (S : Set FourPointSpace) :
    SphericallyCompleteSpace S :=
  sphericallyCompleteSpace_of_finite S

/-- The subset $A = \{a, c\} \subseteq M$. -/
def fourPointSetA : Set FourPointSpace := {.a, .c}

/-- The subset $B = \{b, d\} \subseteq M$. -/
def fourPointSetB : Set FourPointSpace := {.b, .d}

/-- The pair $(A, B) = (\{a, c\}, \{b, d\})$ in `FourPointSpace` is a spherically complete pair. -/
theorem isSphericallyCompletePair_fourPointSets :
    IsSphericallyCompletePair fourPointSetA fourPointSetB :=
  isSphericallyCompletePair_iff.mpr
    ⟨⟨.a, by simp [fourPointSetA]⟩, ⟨.b, by simp [fourPointSetB]⟩, inferInstance, inferInstance⟩

/-- In `FourPointSpace`, the diameter of $B = \{b, d\}$ is $\delta(B) = 1$. -/
theorem diam_fourPointSetB : diam fourPointSetB = 1 := by
  have hbdd : IsBounded fourPointSetB := Set.Finite.isBounded (toFinite fourPointSetB)
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      change fourPointDist _ _ ≤ 1 <;> dsimp [fourPointDist] <;> norm_num
  · have hb : FourPointSpace.b ∈ fourPointSetB := by simp [fourPointSetB]
    have hd : FourPointSpace.d ∈ fourPointSetB := by simp [fourPointSetB]
    have hdist : dist FourPointSpace.b FourPointSpace.d = 1 := rfl
    rw [← hdist]
    exact dist_le_diam_of_mem hbdd hb hd

/-- In `FourPointSpace`, the distance between $A = \{a, c\}$ and $B = \{b, d\}$ is
$\mathrm{dist}(A, B) = 1/2$. -/
theorem setInfDist_fourPointSets : setInfDist fourPointSetA fourPointSetB = 1 / 2 := by
  have hA : fourPointSetA.Nonempty := ⟨.a, by simp [fourPointSetA]⟩
  have hB : fourPointSetB.Nonempty := ⟨.b, by simp [fourPointSetB]⟩
  refine le_antisymm ?_ ?_
  · have ha : FourPointSpace.a ∈ fourPointSetA := by simp [fourPointSetA]
    have hb : FourPointSpace.b ∈ fourPointSetB := by simp [fourPointSetB]
    have hdist : dist FourPointSpace.a FourPointSpace.b = 1 / 2 := rfl
    rw [← hdist]
    exact setInfDist_le_dist ha hb
  · rw [le_setInfDist_iff hA hB]
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      change (1 / 2 : ℝ) ≤ fourPointDist _ _ <;> dsimp [fourPointDist] <;> norm_num

/-- In `FourPointSpace`, $(A, B) = (\{a, c\}, \{b, d\})$ is a spherically complete pair with
$\delta(B) = 1 > 1/2 = \mathrm{dist}(A, B)$, $A_0 = \{a, c\}$, and $\mathrm{dist}(A, B) \ne 0$. -/
theorem example3_1_summary :
    IsSphericallyCompletePair fourPointSetA fourPointSetB ∧
      diam fourPointSetB = 1 ∧
      setInfDist fourPointSetA fourPointSetB = 1 / 2 ∧
      setInfDist fourPointSetA fourPointSetB < diam fourPointSetB ∧
      proximalSubset fourPointSetA fourPointSetB = fourPointSetA ∧
      setInfDist fourPointSetA fourPointSetB ≠ 0 := by
  refine ⟨isSphericallyCompletePair_fourPointSets, diam_fourPointSetB, setInfDist_fourPointSets, ?_,
    ?_, ?_⟩
  · rw [setInfDist_fourPointSets, diam_fourPointSetB]
    norm_num
  · refine Subset.antisymm (proximalSubset_subset fourPointSetA fourPointSetB) fun x hx ↦ ?_
    rw [mem_proximalSubset_iff, setInfDist_fourPointSets]
    refine ⟨hx, ?_⟩
    rcases hx with rfl | rfl
    · exact ⟨.b, by simp [fourPointSetB], rfl⟩
    · exact ⟨.d, by simp [fourPointSetB], rfl⟩
  · rw [setInfDist_fourPointSets]
    norm_num

end Example3_1

section NonVacuity

private example :
    let T : ℤ_[3] → ℤ_[3] := fun x ↦ (3 : ℤ_[3]) * x
    let A : Set ℤ_[3] := padicThreeBallZero 1
    let B : Set ℤ_[3] := {(0 : ℤ_[3])}
    Question2Statement A B T ∧
      (∃! aStar : ℤ_[3], aStar ∈ A ∧ IsFixedPt T aStar ∧ IsBestApproximation A 0 aStar) := by
  intro T A B
  have hT_sc : IsStrictlyContractive T := by
    rw [isStrictlyContractive_iff]
    intro x y hxy
    have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    have hmul : dist (T x) (T y) = (3 : ℝ)⁻¹ * dist x y := by
      dsimp [T]
      rw [dist_eq_norm, ← mul_sub, norm_mul,
        show ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ by simpa using (PadicInt.norm_p (p := 3)), dist_eq_norm]
    rw [hmul]
    linarith
  have hTA : MapsTo T A A := by
    intro x hx
    dsimp [A] at hx ⊢
    rw [padicThreeBallZero, mem_closedBall, dist_zero_right] at hx ⊢
    dsimp [T]
    rw [norm_mul, show ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ by simpa using (PadicInt.norm_p (p := 3))]
    have hle : ‖x‖ ≤ 1 := hx.trans (by norm_num)
    simpa [pow_one] using mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 3⁻¹)
  have hTB : MapsTo T B B := by
    intro x hx
    rw [mem_singleton_iff] at hx ⊢
    simp [T, hx]
  have hAB : IsSphericallyCompletePair A B :=
    isSphericallyCompletePair_iff.mpr
      ⟨⟨0, mem_closedBall_self (by positivity)⟩, singleton_nonempty 0,
        sphericallyCompleteSpace_closedBall (0 : ℤ_[3]) (by positivity),
        sphericallyCompleteSpace_singleton 0⟩
  have hdiam : diam B ≤ setInfDist A B := by
    rw [show B = {(0 : ℤ_[3])} from rfl, diam_singleton]
    exact setInfDist_nonneg A B
  refine ⟨exists_bestProximityPair_fixedPt_of_isStrictlyContractive hAB isBounded_singleton hdiam
      (isNoncyclicMap_iff.mpr ⟨hTA, hTB⟩)
      (isStrictlyContractiveOn_iff.mpr fun _ _ _ _ hne ↦ isStrictlyContractive_iff.mp hT_sc hne),
    existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive
      ⟨0, mem_closedBall_self (by positivity)⟩ (by simp [T])
      (isStrictlyContractiveOn_iff.mpr fun _ _ _ _ hne ↦ isStrictlyContractive_iff.mp hT_sc hne)
      hTA⟩

end NonVacuity

end

-- `Papers.arxiv_2104_06748` contains underscores in the paper namespace segment, which triggers
-- Mathlib's `defsWithUnderscore` linter in `runLinter` binaries without paper-namespace exemption.
attribute [nolint defsWithUnderscore]
  ReciprocalPosNat.val instDecidableEqReciprocalPosNat instDecidableEqReciprocalPosNat.decEq
  reciprocalPosNatDist instDistReciprocalPosNat instMetricSpaceReciprocalPosNat
  evenPosNatSet oddPosNatSet
  padicThreeBallZero padicThreeBallOne padicThreeShift
  instDecidableEqFourPointSpace instFintypeFourPointSpace
  fourPointDist instDistFourPointSpace instMetricSpaceFourPointSpace
  fourPointSetA fourPointSetB

end Papers.arxiv_2104_06748
