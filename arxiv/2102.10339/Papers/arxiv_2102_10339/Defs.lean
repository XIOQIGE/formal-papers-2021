module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "The Hilbert cube
   contains a minimal subshift of full mean dimension", arXiv:2102.10339,
   https://arxiv.org/abs/2102.10339. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.Widim
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Shifts, Compatible Metric, and Interval Subdivisions on the Hilbert Cube

This module formalizes the two-sided shift preliminaries (Section 2), the compatible product metric
on $[0, 1]^\mathbb{Z}$ together with its finite-window approximation and `IsCompatibleMetric`
instance (Section 3.1), the parameter schedule $(\eta(s, k), \eta(s))$ (Step $-\infty$), and closed
subintervals of $[0, 1]$ with equal $2^k$-subdivisions from Lei Jin and Yixiao Qiao,
*The Hilbert cube contains a minimal subshift of full mean dimension*.

## Main declarations

- `Papers.«arxiv-2102.10339».hilbertCubeShift`,
  `Papers.«arxiv-2102.10339».hilbertCubeShiftFin`,
  `Papers.«arxiv-2102.10339».hilbertCubeShiftNat`,
  `Papers.«arxiv-2102.10339».hilbertCubeBlockHomeomorph`,
  `Papers.«arxiv-2102.10339».hilbertCubeBlockHomeomorph_conj`,
  `Papers.«arxiv-2102.10339».isTopologicalConjugacy_hilbertCubeBlockHomeomorph`: two-sided full
  shifts on $[0, 1]^\mathbb{Z}$, $([0, 1]^D)^\mathbb{Z}$, and $([0, 1]^\mathbb{N})^\mathbb{Z}$ via
  `Dynamics.twoSidedShift`, and the $D$-block grouping conjugacy.
- `Papers.«arxiv-2102.10339».hilbertCubeDist`,
  `Papers.«arxiv-2102.10339».hasSum_one_div_two_pow_natAbs`,
  `Papers.«arxiv-2102.10339».summable_one_div_two_pow_natAbs`,
  `Papers.«arxiv-2102.10339».not_exists_window_hilbertCubeDist_lt_div_two`,
  `Papers.«arxiv-2102.10339».exists_window_hilbertCubeDist_lt`,
  `Papers.«arxiv-2102.10339».isOpen_iff_hilbertCubeDist`,
  `Papers.«arxiv-2102.10339».isCompatibleMetric_hilbertCubeDist`: compatible product metric
  $d(x, x') = \sum_{n \in \mathbb{Z}} |x_n - x'_n| / 2^{|n|}$ on `ℤ → unitInterval`.
- `Papers.«arxiv-2102.10339».EtaSchedule`,
  `Papers.«arxiv-2102.10339».defaultEtaSchedule`: Step $-\infty$ parameter schedule and explicit
  rational witness.
- `Papers.«arxiv-2102.10339».ClosedSubinterval`,
  `Papers.«arxiv-2102.10339».ClosedSubinterval.unit`,
  `Papers.«arxiv-2102.10339».ClosedSubinterval.subdivide`,
  `Papers.«arxiv-2102.10339».ClosedSubinterval.iUnion_subdivide_carrier`: closed subintervals of
  $[0, 1]$ and their equal $2^k$-subdivisions.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`Terminologies`, line 86): `hilbertCubeShift`, `hilbertCubeShiftFin`,
  `hilbertCubeShiftNat`, `hilbertCubeBlockHomeomorph`, `hilbertCubeBlockHomeomorph_conj`,
  `isTopologicalConjugacy_hilbertCubeBlockHomeomorph`.
- Section 3.1 (`Construction of (X, σ)`, lines 106–135): `hilbertCubeDist`,
  `isCompatibleMetric_hilbertCubeDist`, `EtaSchedule`, `defaultEtaSchedule`, `ClosedSubinterval`,
  `ClosedSubinterval.unit`, `ClosedSubinterval.subdivide`,
  `ClosedSubinterval.iUnion_subdivide_carrier`.

## Formalization notes

In `main.tex` (Section 3.2, line 160), an inline proof step states
that for $\epsilon > 0$ one may choose $L > 0$ so that $|x'_n - x''_n| < \epsilon / 2$ for all
$-L \le n \le L$ implies $d(x', x'') < \epsilon$. Because
$\sum_{n \in \mathbb{Z}} 2^{-|n|} = 3 > 2$, at $\epsilon = 1$ the constant sequences $x' \equiv 0$
and $x'' \equiv 2/5$ satisfy $|x'_n - x''_n| = 2/5 < 1/2$ while $d(x', x'') = 6/5 > 1$
(`not_exists_window_hilbertCubeDist_lt_div_two`). Replacing $\epsilon / 2$ by $\epsilon / 4$ in
that internal step (`exists_window_hilbertCubeDist_lt`) and choosing $1 / 2^N < \epsilon / 4$ on
line 162 leaves all theorem statements in the paper unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2102_10339

open Filter Set Topology

/-! ### Section 2: Two-sided Hilbert cube shifts and $D$-block grouping conjugacy -/

section Shifts

/-- Agreement between integer powers of `Dynamics.twoSidedShift A` and
`SymbolicDynamics.FullShift.shift`. -/
theorem twoSidedShift_zpow_eq_shift {A : Type*} [TopologicalSpace A] (m : ℤ) (x : ℤ → A) :
    (Dynamics.twoSidedShift A ^ m) x = SymbolicDynamics.FullShift.shift m x := by
  ext n; simp [SymbolicDynamics.FullShift.shift_apply, add_comm]

/-- Two-sided left-shift homeomorphism $\sigma$ on the Hilbert cube $[0, 1]^\mathbb{Z}$. -/
def hilbertCubeShift : (ℤ → unitInterval) ≃ₜ (ℤ → unitInterval) :=
  Dynamics.twoSidedShift unitInterval

/-- Definitional unfolding of `hilbertCubeShift` as `Dynamics.twoSidedShift unitInterval`. -/
theorem hilbertCubeShift_def : hilbertCubeShift = Dynamics.twoSidedShift unitInterval := rfl

@[simp, grind =] theorem hilbertCubeShift_apply (x : ℤ → unitInterval) (n : ℤ) :
    hilbertCubeShift x n = x (n + 1) := rfl

@[simp, grind =] theorem hilbertCubeShift_symm_apply (x : ℤ → unitInterval) (n : ℤ) :
    hilbertCubeShift.symm x n = x (n - 1) := rfl

@[simp, grind =] theorem hilbertCubeShift_zpow_apply (m : ℤ) (x : ℤ → unitInterval) (n : ℤ) :
    ((hilbertCubeShift ^ m) x) n = x (n + m) :=
  Dynamics.twoSidedShift_zpow_apply m x n

@[simp, grind =] theorem hilbertCubeShift_iterate_apply (k : ℕ) (x : ℤ → unitInterval) (n : ℤ) :
    (⇑hilbertCubeShift)^[k] x n = x (n + (k : ℤ)) :=
  Dynamics.twoSidedShift_iterate_apply k x n

/-- Agreement between integer powers of `hilbertCubeShift` and `SymbolicDynamics.FullShift.shift`.
-/
theorem hilbertCubeShift_zpow_eq_shift (m : ℤ) (x : ℤ → unitInterval) :
    (hilbertCubeShift ^ m) x = SymbolicDynamics.FullShift.shift m x :=
  twoSidedShift_zpow_eq_shift m x

/-- Two-sided left-shift homeomorphism $\sigma$ on $([0, 1]^D)^\mathbb{Z}$ modeled as
`ℤ → Fin D → unitInterval`. -/
def hilbertCubeShiftFin (D : ℕ) : (ℤ → Fin D → unitInterval) ≃ₜ (ℤ → Fin D → unitInterval) :=
  Dynamics.twoSidedShift (Fin D → unitInterval)

/-- Definitional unfolding of `hilbertCubeShiftFin`. -/
theorem hilbertCubeShiftFin_def (D : ℕ) :
    hilbertCubeShiftFin D = Dynamics.twoSidedShift (Fin D → unitInterval) := rfl

@[simp, grind =] theorem hilbertCubeShiftFin_apply {D : ℕ} (y : ℤ → Fin D → unitInterval) (m : ℤ) :
    hilbertCubeShiftFin D y m = y (m + 1) := rfl

@[simp, grind =] theorem hilbertCubeShiftFin_symm_apply {D : ℕ} (y : ℤ → Fin D → unitInterval)
    (m : ℤ) : (hilbertCubeShiftFin D).symm y m = y (m - 1) := rfl

@[simp, grind =] theorem hilbertCubeShiftFin_zpow_apply {D : ℕ} (k : ℤ)
    (y : ℤ → Fin D → unitInterval) (m : ℤ) :
    ((hilbertCubeShiftFin D ^ k) y) m = y (m + k) :=
  Dynamics.twoSidedShift_zpow_apply k y m

@[simp, grind =] theorem hilbertCubeShiftFin_iterate_apply {D : ℕ} (k : ℕ)
    (y : ℤ → Fin D → unitInterval) (m : ℤ) :
    (⇑(hilbertCubeShiftFin D))^[k] y m = y (m + (k : ℤ)) :=
  Dynamics.twoSidedShift_iterate_apply k y m

/-- Agreement between integer powers of `hilbertCubeShiftFin D` and
`SymbolicDynamics.FullShift.shift`. -/
theorem hilbertCubeShiftFin_zpow_eq_shift {D : ℕ} (k : ℤ) (y : ℤ → Fin D → unitInterval) :
    (hilbertCubeShiftFin D ^ k) y = SymbolicDynamics.FullShift.shift k y :=
  twoSidedShift_zpow_eq_shift k y

/-- Two-sided left-shift homeomorphism $\sigma$ on $(([0, 1]^\mathbb{N})^\mathbb{Z})$ modeled as
`ℤ → ℕ → unitInterval`. -/
def hilbertCubeShiftNat : (ℤ → ℕ → unitInterval) ≃ₜ (ℤ → ℕ → unitInterval) :=
  Dynamics.twoSidedShift (ℕ → unitInterval)

/-- Definitional unfolding of `hilbertCubeShiftNat`. -/
theorem hilbertCubeShiftNat_def :
    hilbertCubeShiftNat = Dynamics.twoSidedShift (ℕ → unitInterval) := rfl

@[simp, grind =] theorem hilbertCubeShiftNat_apply (y : ℤ → ℕ → unitInterval) (m : ℤ) :
    hilbertCubeShiftNat y m = y (m + 1) := rfl

@[simp, grind =] theorem hilbertCubeShiftNat_symm_apply (y : ℤ → ℕ → unitInterval) (m : ℤ) :
    hilbertCubeShiftNat.symm y m = y (m - 1) := rfl

@[simp, grind =] theorem hilbertCubeShiftNat_zpow_apply (k : ℤ) (y : ℤ → ℕ → unitInterval) (m : ℤ) :
    ((hilbertCubeShiftNat ^ k) y) m = y (m + k) :=
  Dynamics.twoSidedShift_zpow_apply k y m

@[simp, grind =] theorem hilbertCubeShiftNat_iterate_apply (k : ℕ) (y : ℤ → ℕ → unitInterval)
    (m : ℤ) : (⇑hilbertCubeShiftNat)^[k] y m = y (m + (k : ℤ)) :=
  Dynamics.twoSidedShift_iterate_apply k y m

/-- Agreement between integer powers of `hilbertCubeShiftNat` and
`SymbolicDynamics.FullShift.shift`. -/
theorem hilbertCubeShiftNat_zpow_eq_shift (k : ℤ) (y : ℤ → ℕ → unitInterval) :
    (hilbertCubeShiftNat ^ k) y = SymbolicDynamics.FullShift.shift k y :=
  twoSidedShift_zpow_eq_shift k y

/-- Euclidean remainder bound `(n % D).toNat < D` for positive `D`. -/
lemma emod_toNat_lt_of_pos {D : ℕ} (hD : 0 < D) (n : ℤ) : (n % (D : ℤ)).toNat < D := by
  have hD' : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  have h0 := Int.emod_nonneg n hD'.ne'
  have hlt := Int.emod_lt_of_pos n hD'
  omega

/-- The $D$-block grouping homeomorphism $[0, 1]^\mathbb{Z} \simeq_t ([0, 1]^D)^\mathbb{Z}$
sending $x$ to $m \mapsto (c \mapsto x_{D m + c})$. -/
def hilbertCubeBlockHomeomorph {D : ℕ} (hD : 0 < D) :
    (ℤ → unitInterval) ≃ₜ (ℤ → Fin D → unitInterval) where
  toFun x m c := x ((D : ℤ) * m + (c : ℤ))
  invFun y n := y (n / (D : ℤ)) ⟨(n % (D : ℤ)).toNat, emod_toNat_lt_of_pos hD n⟩
  left_inv x := by
    ext n; dsimp
    have hD' : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n hD'.ne'), Int.mul_ediv_add_emod]
  right_inv y := by
    ext m c; dsimp
    have hD_ne : (D : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hc0 : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c.val
    have hcD : (c : ℤ) < (D : ℤ) := Nat.cast_lt.mpr c.isLt
    have hdiv : ((D : ℤ) * m + (c : ℤ)) / (D : ℤ) = m := by
      rw [add_comm, Int.add_mul_ediv_left _ _ hD_ne, Int.ediv_eq_zero_of_lt hc0 hcD, zero_add]
    have hmod : ((D : ℤ) * m + (c : ℤ)) % (D : ℤ) = (c : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc0 hcD]
    have hfin : (⟨(((D : ℤ) * m + (c : ℤ)) % (D : ℤ)).toNat,
        emod_toNat_lt_of_pos hD ((D : ℤ) * m + (c : ℤ))⟩ : Fin D) = c := by ext; simp [hmod]
    rw [hdiv, hfin]
  continuous_toFun :=
    continuous_pi fun m ↦ continuous_pi fun c ↦ continuous_apply ((D : ℤ) * m + (c : ℤ))
  continuous_invFun :=
    continuous_pi fun n ↦
      (continuous_apply (⟨(n % (D : ℤ)).toNat, emod_toNat_lt_of_pos hD n⟩ : Fin D)).comp
        (continuous_apply (n / (D : ℤ)))

@[simp, grind =] theorem hilbertCubeBlockHomeomorph_apply {D : ℕ} (hD : 0 < D)
    (x : ℤ → unitInterval) (m : ℤ) (c : Fin D) :
    hilbertCubeBlockHomeomorph hD x m c = x ((D : ℤ) * m + (c : ℤ)) := rfl

@[simp, grind =] theorem hilbertCubeBlockHomeomorph_symm_apply {D : ℕ} (hD : 0 < D)
    (y : ℤ → Fin D → unitInterval) (n : ℤ) :
    (hilbertCubeBlockHomeomorph hD).symm y n =
      y (n / (D : ℤ)) ⟨(n % (D : ℤ)).toNat, emod_toNat_lt_of_pos hD n⟩ := rfl

/-- The $D$-block grouping homeomorphism intertwines $\sigma^D$ on $[0, 1]^\mathbb{Z}$ with the
unit shift $\sigma$ on $([0, 1]^D)^\mathbb{Z}$. -/
theorem hilbertCubeBlockHomeomorph_conj {D : ℕ} (hD : 0 < D) (x : ℤ → unitInterval) :
    hilbertCubeBlockHomeomorph hD ((hilbertCubeShift ^ (D : ℤ)) x) =
      hilbertCubeShiftFin D (hilbertCubeBlockHomeomorph hD x) := by
  ext m c
  simp only [hilbertCubeBlockHomeomorph_apply, hilbertCubeShift_zpow_apply,
    hilbertCubeShiftFin_apply]
  exact congrArg (fun k ↦ (x k : ℝ)) (by ring)

/-- Bundled `Homeomorph.IsTopologicalConjugacy` statement for `hilbertCubeBlockHomeomorph`. -/
theorem isTopologicalConjugacy_hilbertCubeBlockHomeomorph {D : ℕ} (hD : 0 < D) :
    (hilbertCubeBlockHomeomorph hD).IsTopologicalConjugacy
      ⇑(hilbertCubeShift ^ (D : ℤ)) ⇑(hilbertCubeShiftFin D) :=
  hilbertCubeBlockHomeomorph_conj hD

end Shifts

noncomputable section

/-! ### Section 3.1: Compatible metric $d$ on $[0, 1]^\mathbb{Z}$ -/

section Metric

/-- Compatible metric $d(x, x') = \sum_{n \in \mathbb{Z}} |x_n - x'_n| / 2^{|n|}$ on
$[0, 1]^\mathbb{Z}$. -/
def hilbertCubeDist (x x' : ℤ → unitInterval) : ℝ :=
  ∑' n : ℤ, |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs

/-- Definitional formula for `hilbertCubeDist`. -/
theorem hilbertCubeDist_def (x x' : ℤ → unitInterval) :
    hilbertCubeDist x x' = ∑' n : ℤ, |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs := rfl

private lemma abs_coe_sub_coe_le_one (u v : unitInterval) : |(u : ℝ) - (v : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩

/-- Exact two-sided geometric sum $\sum_{n \in \mathbb{Z}} 2^{-|n|} = 3$. -/
theorem hasSum_one_div_two_pow_natAbs :
    HasSum (fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs) 3 := by
  have hnat : HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (k : ℤ).natAbs) 2 := by
    simpa [one_div_pow] using hasSum_geometric_two
  have hneg : HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-(k : ℤ)).natAbs) 2 := by
    simpa [one_div_pow] using hasSum_geometric_two
  have h0 : (2 : ℝ) + 2 - (1 : ℝ) / (2 : ℝ) ^ (0 : ℤ).natAbs = 3 := by norm_num
  exact h0 ▸ HasSum.of_nat_of_neg hnat hneg

/-- Summability of $\sum_{n \in \mathbb{Z}} 2^{-|n|}$. -/
theorem summable_one_div_two_pow_natAbs : Summable fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs :=
  hasSum_one_div_two_pow_natAbs.summable

private lemma sum_Icc_one_div_two_pow_natAbs (L : ℕ) :
    (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) / (2 : ℝ) ^ n.natAbs) = 3 - 2 / (2 : ℝ) ^ L := by
  induction L with
  | zero => simp; norm_num
  | succ L ih =>
    have hsplit : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert (-((L + 1 : ℕ) : ℤ)) (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) (L : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, pow_succ]; ring

/-- Every coordinate-difference series defining `hilbertCubeDist x x'` is summable. -/
theorem summable_hilbertCubeDist_term (x x' : ℤ → unitInterval) :
    Summable fun n : ℤ ↦ |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ div_le_div_of_nonneg_right (abs_coe_sub_coe_le_one (x n) (x' n)) (by positivity))
    summable_one_div_two_pow_natAbs

/-- `hilbertCubeDist` is nonnegative. -/
theorem hilbertCubeDist_nonneg (x x' : ℤ → unitInterval) : 0 ≤ hilbertCubeDist x x' :=
  tsum_nonneg fun _ ↦ by positivity

/-- Distance from any configuration to itself is zero. -/
@[simp, grind =] theorem hilbertCubeDist_self (x : ℤ → unitInterval) : hilbertCubeDist x x = 0 := by
  simp [hilbertCubeDist_def]

/-- `hilbertCubeDist` is symmetric. -/
theorem hilbertCubeDist_comm (x x' : ℤ → unitInterval) :
    hilbertCubeDist x x' = hilbertCubeDist x' x := by simp only [hilbertCubeDist_def, abs_sub_comm]

/-- `hilbertCubeDist` satisfies the triangle inequality. -/
theorem hilbertCubeDist_triangle (x y z : ℤ → unitInterval) :
    hilbertCubeDist x z ≤ hilbertCubeDist x y + hilbertCubeDist y z := by
  rw [hilbertCubeDist_def, hilbertCubeDist_def, hilbertCubeDist_def,
    ← (summable_hilbertCubeDist_term x y).tsum_add (summable_hilbertCubeDist_term y z)]
  refine (summable_hilbertCubeDist_term x z).tsum_le_tsum (fun n ↦ ?_)
    ((summable_hilbertCubeDist_term x y).add (summable_hilbertCubeDist_term y z))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub_le (x n : ℝ) (y n : ℝ) (z n : ℝ)) (by positivity)

/-- Weighted coordinate lower bound $|x_n - x'_n| / 2^{|n|} \le d(x, x')$ for all
$n \in \mathbb{Z}$. -/
theorem div_le_hilbertCubeDist (x x' : ℤ → unitInterval) (n : ℤ) :
    |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs ≤ hilbertCubeDist x x' :=
  (summable_hilbertCubeDist_term x x').le_tsum n fun _ _ ↦ by positivity

/-- Zero-coordinate lower bound $|x_0 - x'_0| \le d(x, x')$. -/
theorem abs_zero_sub_le_hilbertCubeDist (x x' : ℤ → unitInterval) :
    |(x 0 : ℝ) - (x' 0 : ℝ)| ≤ hilbertCubeDist x x' := by simpa using div_le_hilbertCubeDist x x' 0

/-- Vanishing of `hilbertCubeDist` implies equality of configurations. -/
theorem eq_of_hilbertCubeDist_eq_zero {x x' : ℤ → unitInterval}
    (h : hilbertCubeDist x x' = 0) : x = x' := by
  ext n
  have hle : |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs ≤ 0 :=
    h ▸ div_le_hilbertCubeDist x x' n
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.natAbs := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [div_mul_cancel₀ _ hpos.ne', zero_mul] at hmul
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hmul)

private lemma hilbertCubeDist_le_sum_Icc_add_tail (x x' : ℤ → unitInterval) (L : ℕ) :
    hilbertCubeDist x x' ≤
      (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs) + 2 / (2 : ℝ) ^ L := by
  let S := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let g : ℤ → ℝ := fun n ↦ |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs
  let w : ℤ → ℝ := fun n ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs
  let f : ℤ → ℝ := fun n ↦ if n ∈ S then g n - w n else 0
  have hf₀ : HasSum f (∑ n ∈ S, f n) := hasSum_sum_of_ne_finset_zero fun n hn ↦ ite_eq_right hn
  have hsum_f : (∑ n ∈ S, f n) = ∑ n ∈ S, (g n - w n) :=
    Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn
  have hwf : HasSum (fun n ↦ w n + f n) (3 + ∑ n ∈ S, (g n - w n)) :=
    hasSum_one_div_two_pow_natAbs.add (hsum_f ▸ hf₀)
  have hle : hilbertCubeDist x x' ≤ 3 + ∑ n ∈ S, (g n - w n) := by
    rw [hilbertCubeDist_def, ← hwf.tsum_eq]
    refine (summable_hilbertCubeDist_term x x').tsum_le_tsum (fun n ↦ ?_) hwf.summable
    by_cases hn : n ∈ S
    · have hfn : f n = g n - w n := ite_eq_left hn
      change g n ≤ w n + f n; linarith
    · have hfn : f n = 0 := ite_eq_right hn
      change g n ≤ w n + f n; rw [hfn, add_zero]
      exact div_le_div_of_nonneg_right (abs_coe_sub_coe_le_one (x n) (x' n)) (by positivity)
  have hsum_eq : 3 + (∑ n ∈ S, (g n - w n)) = (∑ n ∈ S, g n) + 2 / (2 : ℝ) ^ L := by
    rw [Finset.sum_sub_distrib, sum_Icc_one_div_two_pow_natAbs L]; ring
  linarith

/-- Disproof of the unadjusted $\epsilon / 2$ window threshold from line 160 of `main.tex`: at
$\epsilon = 1$, no window $L$ guarantees $d(x, x') < 1$ from $|x_n - x'_n| < 1/2$ on $[-L, L]$,
since $d(0, 2/5) = 6/5 > 1$. -/
theorem not_exists_window_hilbertCubeDist_lt_div_two :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ ∀ x x' : ℤ → unitInterval,
      (∀ n : ℤ, -(L : ℤ) ≤ n → n ≤ (L : ℤ) → |(x n : ℝ) - (x' n : ℝ)| < ε / 2) →
        hilbertCubeDist x x' < ε := by
  intro H; obtain ⟨L, -, hL⟩ := H 1 zero_lt_one
  let x : ℤ → unitInterval := fun _ ↦ ⟨0, by norm_num⟩
  let x' : ℤ → unitInterval := fun _ ↦ ⟨2 / 5, by norm_num⟩
  have hlt := hL x x' fun _ _ _ ↦ by simp [x, x']; norm_num
  have hcongr : (fun n : ℤ ↦ |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs) =
      fun n : ℤ ↦ (2 / 5 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n.natAbs) := by
    ext n; simp only [x, x']; norm_num; ring
  have hsum := hcongr ▸ hasSum_one_div_two_pow_natAbs.mul_left (2 / 5 : ℝ)
  linarith [show hilbertCubeDist x x' = 6 / 5 by rw [hilbertCubeDist_def, hsum.tsum_eq]; norm_num]

/-- Repaired finite-window approximation for `hilbertCubeDist`: for every $\epsilon > 0$, there
exists $L > 0$ such that $|x_n - x'_n| < \epsilon / 4$ for all $-L \le n \le L$ implies
$d(x, x') < \epsilon$. -/
theorem exists_window_hilbertCubeDist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ x x' : ℤ → unitInterval,
      (∀ n : ℤ, -(L : ℤ) ≤ n → n ≤ (L : ℤ) → |(x n : ℝ) - (x' n : ℝ)| < ε / 4) →
        hilbertCubeDist x x' < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  refine ⟨K + 1, Nat.succ_pos K, fun x x' hwin ↦ ?_⟩
  let L := K + 1
  have hpow : (8 / ε : ℝ) < (2 : ℝ) ^ L := by
    linarith [show (K : ℝ) < (L : ℝ) by exact_mod_cast Nat.lt_succ_self K,
      show (L : ℝ) < (2 : ℝ) ^ L by exact_mod_cast Nat.lt_two_pow_self]
  have htail : 2 / (2 : ℝ) ^ L < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hpow hε
    rw [div_mul_cancel₀ 8 hε.ne'] at hmul; linarith
  have hsum_win : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      |(x n : ℝ) - (x' n : ℝ)| / (2 : ℝ) ^ n.natAbs) ≤ (ε / 4) * (3 - 2 / (2 : ℝ) ^ L) := by
    rw [← sum_Icc_one_div_two_pow_natAbs L, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (hwin n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).le (by positivity)
  have hpos_pow : 0 < 2 / (2 : ℝ) ^ L := by positivity
  nlinarith [hilbertCubeDist_le_sum_Icc_add_tail x x' L]

/-- Compatibility of `hilbertCubeDist` with the Tychonoff product topology on `ℤ → unitInterval`.
-/
theorem isOpen_iff_hilbertCubeDist (s : Set (ℤ → unitInterval)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, hilbertCubeDist y x < r → y ∈ s := by
  rw [isOpen_pi_iff]; constructor
  · intro hs x hx; obtain ⟨I, u, hu, hpi⟩ := hs x hx
    choose δ hδ_pos hδ_sub using fun i (hi : i ∈ I) ↦
      Metric.isOpen_iff.mp (hu i hi).1 (x i) (hu i hi).2
    by_cases hI : I.Nonempty
    · let r := I.inf' hI fun i ↦ (if hi : i ∈ I then δ i hi else 1) / (2 : ℝ) ^ i.natAbs
      have hr_pos : 0 < r := (Finset.lt_inf'_iff _).mpr fun i hi ↦ by
        simp only [hi, ↓reduceDIte]; exact div_pos (hδ_pos i hi) (by positivity)
      refine ⟨r, hr_pos, fun y hy ↦ hpi fun i hi ↦ ?_⟩
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have hle_r : r ≤ δ i hi' / (2 : ℝ) ^ i.natAbs := by
        simpa [hi'] using Finset.inf'_le
          (f := fun j ↦ (if hj : j ∈ I then δ j hj else 1) / (2 : ℝ) ^ j.natAbs) hi'
      have hdiv_lt := (div_le_hilbertCubeDist y x i).trans_lt (hy.trans_le hle_r)
      exact hδ_sub i hi' (Metric.mem_ball.mpr
        ((div_lt_div_iff_of_pos_right (by positivity)).mp hdiv_lt))
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      exact ⟨1, zero_lt_one, fun y _ ↦ hpi (by simp [hI])⟩
  · intro hs x hx; obtain ⟨r, hr_pos, hr⟩ := hs x hx
    obtain ⟨L, -, hL⟩ := exists_window_hilbertCubeDist_lt hr_pos
    exact ⟨Finset.Icc (-(L : ℤ)) (L : ℤ), fun i ↦ Metric.ball (x i) (r / 4),
      fun _ _ ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩, fun y hy ↦
        hr y (hL y x fun n hn₁ hn₂ ↦
          Metric.mem_ball.mp (hy n (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn₁, hn₂⟩))))⟩

/-- `hilbertCubeDist` is a topology-compatible metric (`TopologicalSpace.IsCompatibleMetric`) on
`ℤ → unitInterval`. -/
theorem isCompatibleMetric_hilbertCubeDist :
    TopologicalSpace.IsCompatibleMetric hilbertCubeDist where
  nonneg := hilbertCubeDist_nonneg
  dist_self := hilbertCubeDist_self
  dist_comm := hilbertCubeDist_comm
  dist_triangle := hilbertCubeDist_triangle
  eq_of_dist_eq_zero := eq_of_hilbertCubeDist_eq_zero
  isOpen_iff := isOpen_iff_hilbertCubeDist

end Metric

/-! ### Step $-\infty$: Parameter schedule $\eta(s, k)$ and $\eta(s)$ -/

section Schedule

/-- A parameter schedule $(\eta_2, \eta_1)$ encoding the four Step $-\infty$ conditions on
$\eta(s, k)$ (`η₂ s k`) and $\eta(s)$ (`η₁ s`). -/
structure EtaSchedule where
  /-- Two-parameter upper density threshold $\eta(s, k)$ defined for $s < k$. -/
  η₂ : ℕ → ℕ → ℝ
  /-- One-parameter asymptotic lower bound $\eta(s)$. -/
  η₁ : ℕ → ℝ
  /-- Positivity and strict upper bound $0 < \eta(s, k) < 1$ for $s < k$. -/
  η₂_mem_Ioo : ∀ ⦃s k : ℕ⦄, s < k → 0 < η₂ s k ∧ η₂ s k < 1
  /-- Positivity and strict upper bound $0 < \eta(s) < 1$ for all $s \in \mathbb{N}$. -/
  η₁_mem_Ioo : ∀ s : ℕ, 0 < η₁ s ∧ η₁ s < 1
  /-- Strict decrease $\eta(s, k + 1) < \eta(s, k)$ in $k$ for $s < k$. -/
  η₂_strictAnti : ∀ ⦃s k : ℕ⦄, s < k → η₂ s (k + 1) < η₂ s k
  /-- Uniform lower bound $\eta(s) < \eta(s, k)$ for all $s < k$. -/
  η₁_lt_η₂ : ∀ ⦃s k : ℕ⦄, s < k → η₁ s < η₂ s k
  /-- Convergence $\eta(s) \to 1$ as $s \to +\infty$. -/
  tendsto_η₁ : Tendsto η₁ atTop (𝓝 1)

/-- Positivity $0 < \eta(s, k)$ for $s < k$. -/
theorem EtaSchedule.η₂_pos (sched : EtaSchedule) {s k : ℕ} (hsk : s < k) : 0 < sched.η₂ s k :=
  (sched.η₂_mem_Ioo hsk).1

/-- Upper bound $\eta(s, k) < 1$ for $s < k$. -/
theorem EtaSchedule.η₂_lt_one (sched : EtaSchedule) {s k : ℕ} (hsk : s < k) : sched.η₂ s k < 1 :=
  (sched.η₂_mem_Ioo hsk).2

/-- Positivity $0 < \eta(s)$. -/
theorem EtaSchedule.η₁_pos (sched : EtaSchedule) (s : ℕ) : 0 < sched.η₁ s :=
  (sched.η₁_mem_Ioo s).1

/-- Upper bound $\eta(s) < 1$. -/
theorem EtaSchedule.η₁_lt_one (sched : EtaSchedule) (s : ℕ) : sched.η₁ s < 1 :=
  (sched.η₁_mem_Ioo s).2

/-- Canonical explicit witness for Step $-\infty$: $\eta_1(s) = 1 - \frac{1}{s+2}$ and
$\eta_2(s, k) = 1 - \frac{1}{s+2} + \frac{1}{2(s+2)(k+1)}$. -/
def defaultEtaSchedule : EtaSchedule where
  η₂ s k := 1 - 1 / ((s : ℝ) + 2) + 1 / (2 * ((s : ℝ) + 2) * ((k : ℝ) + 1))
  η₁ s := 1 - 1 / ((s : ℝ) + 2)
  η₂_mem_Ioo := fun {s k} _ ↦ by
    have hdiv_le : 1 / ((s : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    have hpert_pos : 0 < 1 / (2 * ((s : ℝ) + 2) * ((k : ℝ) + 1)) := by positivity
    have hpert_lt : 1 / (2 * ((s : ℝ) + 2) * ((k : ℝ) + 1)) < 1 / ((s : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by linarith, by linarith⟩
  η₁_mem_Ioo s := by
    have hdiv_pos : 0 < 1 / ((s : ℝ) + 2) := by positivity
    have hdiv_le : 1 / ((s : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    exact ⟨by linarith, by linarith⟩
  η₂_strictAnti := fun {s k} _ ↦ by
    have hlt : 2 * ((s : ℝ) + 2) * ((k : ℝ) + 1) <
        2 * ((s : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) s]
    linarith [one_div_lt_one_div_of_lt (by positivity) hlt]
  η₁_lt_η₂ := fun {s k} _ ↦ by
    have hpert_pos : 0 < 1 / (2 * ((s : ℝ) + 2) * ((k : ℝ) + 1)) := by positivity
    linarith
  tendsto_η₁ := by
    have hzero : Tendsto (fun s : ℕ ↦ 1 / ((s : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun s ↦ by dsimp; push_cast; ring_nf
    simpa using tendsto_const_nhds.sub hzero

@[simp, grind =] theorem defaultEtaSchedule_η₂ (s k : ℕ) :
    defaultEtaSchedule.η₂ s k =
      1 - 1 / ((s : ℝ) + 2) + 1 / (2 * ((s : ℝ) + 2) * ((k : ℝ) + 1)) := rfl

@[simp, grind =] theorem defaultEtaSchedule_η₁ (s : ℕ) :
    defaultEtaSchedule.η₁ s = 1 - 1 / ((s : ℝ) + 2) := rfl

end Schedule

/-! ### Closed subintervals of $[0, 1]$ and $2^k$-subdivisions -/

section Subintervals

/-- A closed subinterval $[a, b] \subseteq [0, 1]$ with $0 \le a \le b \le 1$. -/
@[ext] structure ClosedSubinterval where
  /-- Left endpoint $a \in [0, 1]$. -/
  lo : ℝ
  /-- Right endpoint $b \in [0, 1]$. -/
  hi : ℝ
  /-- Nonnegativity $0 \le a$. -/
  zero_le_lo : 0 ≤ lo
  /-- Ordering $a \le b$. -/
  lo_le_hi : lo ≤ hi
  /-- Upper bound $b \le 1$. -/
  hi_le_one : hi ≤ 1

/-- Decidable equality on `ClosedSubinterval` induced by its real endpoints. -/
instance instDecidableEqClosedSubinterval : DecidableEq ClosedSubinterval :=
  fun I J ↦ decidable_of_iff (I.lo = J.lo ∧ I.hi = J.hi) ClosedSubinterval.ext_iff.symm

namespace ClosedSubinterval

/-- Length $|I| = b - a$ of a closed subinterval $I = [a, b]$. -/
def len (I : ClosedSubinterval) : ℝ := I.hi - I.lo

/-- Definitional formula for `ClosedSubinterval.len`. -/
theorem len_def (I : ClosedSubinterval) : I.len = I.hi - I.lo := rfl

/-- The length of a closed subinterval is nonnegative. -/
theorem len_nonneg (I : ClosedSubinterval) : 0 ≤ I.len := sub_nonneg.mpr I.lo_le_hi

/-- The length of a closed subinterval of $[0, 1]$ is at most $1$. -/
theorem len_le_one (I : ClosedSubinterval) : I.len ≤ 1 := by
  rw [len_def]; linarith [I.zero_le_lo, I.hi_le_one]

/-- Identity $a + |I| = b$. -/
@[simp] theorem lo_add_len (I : ClosedSubinterval) : I.lo + I.len = I.hi := add_sub_cancel I.lo I.hi

/-- Underlying subset $\{u \in [0, 1] \mid a \le u \le b\}$ of `unitInterval`. -/
def carrier (I : ClosedSubinterval) : Set unitInterval :=
  {u : unitInterval | I.lo ≤ (u : ℝ) ∧ (u : ℝ) ≤ I.hi}

/-- Definitional formula for `ClosedSubinterval.carrier`. -/
theorem carrier_def (I : ClosedSubinterval) :
    I.carrier = {u : unitInterval | I.lo ≤ (u : ℝ) ∧ (u : ℝ) ≤ I.hi} := rfl

@[simp, grind =] theorem mem_carrier_iff {I : ClosedSubinterval} {u : unitInterval} :
    u ∈ I.carrier ↔ I.lo ≤ (u : ℝ) ∧ (u : ℝ) ≤ I.hi := Iff.rfl

/-- Left endpoint of $I$ viewed as an element of `unitInterval`. -/
def leftEndpoint (I : ClosedSubinterval) : unitInterval :=
  ⟨I.lo, I.zero_le_lo, I.lo_le_hi.trans I.hi_le_one⟩

/-- The left endpoint of $I$ belongs to `I.carrier`. -/
theorem leftEndpoint_mem (I : ClosedSubinterval) : I.leftEndpoint ∈ I.carrier :=
  ⟨le_rfl, I.lo_le_hi⟩

/-- Every closed subinterval has nonempty carrier in `unitInterval`. -/
theorem nonempty (I : ClosedSubinterval) : I.carrier.Nonempty :=
  ⟨I.leftEndpoint, I.leftEndpoint_mem⟩

/-- The carrier of any `ClosedSubinterval` is closed in `unitInterval`. -/
theorem isClosed (I : ClosedSubinterval) : IsClosed I.carrier :=
  isClosed_Icc.preimage continuous_subtype_val

/-- Any two points in a closed subinterval $I$ are at distance at most $|I|$. -/
theorem dist_le_len {I : ClosedSubinterval} {u v : unitInterval}
    (hu : u ∈ I.carrier) (hv : v ∈ I.carrier) : |(u : ℝ) - (v : ℝ)| ≤ I.len := by
  rw [len_def, abs_le]; exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

/-- The full unit interval $[0, 1]$ as a `ClosedSubinterval`. -/
def unit : ClosedSubinterval := ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

@[simp] theorem unit_lo : unit.lo = 0 := rfl
@[simp] theorem unit_hi : unit.hi = 1 := rfl
@[simp] theorem unit_len : unit.len = 1 := sub_zero 1
@[simp] theorem unit_carrier : unit.carrier = Set.univ := by ext u; simp [u.2.1, u.2.2]

/-- Lower bound $I.\mathrm{lo} \le (I.\mathrm{subdivide}\ k\ i).\mathrm{lo}$. -/
lemma subdivide_lo_ge (I : ClosedSubinterval) (k : ℕ) (i : Fin (2 ^ k)) :
    I.lo ≤ I.lo + (i.val : ℝ) * I.len / (2 : ℝ) ^ k := by
  have hnonneg : 0 ≤ (i.val : ℝ) * I.len / (2 : ℝ) ^ k :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) I.len_nonneg) (by positivity)
  linarith

/-- Upper bound $(I.\mathrm{subdivide}\ k\ i).\mathrm{hi} \le I.\mathrm{hi}$. -/
lemma subdivide_hi_le (I : ClosedSubinterval) (k : ℕ) (i : Fin (2 ^ k)) :
    I.lo + ((i.val : ℝ) + 1) * I.len / (2 : ℝ) ^ k ≤ I.hi := by
  have hi_le : (i.val : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv_le : ((i.val : ℝ) + 1) * I.len / (2 : ℝ) ^ k ≤ I.len := by
    rw [div_le_iff₀ hpow, mul_comm I.len]
    exact mul_le_mul_of_nonneg_right hi_le I.len_nonneg
  linarith [I.lo_add_len]

/-- The $i$-th subinterval ($i \in \mathrm{Fin}(2^k)$) in the equal $2^k$-subdivision of $I$. -/
def subdivide (I : ClosedSubinterval) (k : ℕ) (i : Fin (2 ^ k)) : ClosedSubinterval where
  lo := I.lo + (i.val : ℝ) * I.len / (2 : ℝ) ^ k
  hi := I.lo + ((i.val : ℝ) + 1) * I.len / (2 : ℝ) ^ k
  zero_le_lo := I.zero_le_lo.trans (I.subdivide_lo_ge k i)
  lo_le_hi := add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) I.len_nonneg)
      (by positivity)) I.lo
  hi_le_one := (I.subdivide_hi_le k i).trans I.hi_le_one

@[simp, grind =] theorem subdivide_lo (I : ClosedSubinterval) (k : ℕ) (i : Fin (2 ^ k)) :
    (I.subdivide k i).lo = I.lo + (i.val : ℝ) * I.len / (2 : ℝ) ^ k := rfl

@[simp, grind =] theorem subdivide_hi (I : ClosedSubinterval) (k : ℕ) (i : Fin (2 ^ k)) :
    (I.subdivide k i).hi = I.lo + ((i.val : ℝ) + 1) * I.len / (2 : ℝ) ^ k := rfl

@[simp, grind =] theorem subdivide_len (I : ClosedSubinterval) (k : ℕ) (i : Fin (2 ^ k)) :
    (I.subdivide k i).len = I.len / (2 : ℝ) ^ k := by
  rw [len_def, subdivide_hi, subdivide_lo]; ring

/-- Each subdivided piece `(I.subdivide k i).carrier` is contained in `I.carrier`. -/
theorem subdivide_carrier_subset (I : ClosedSubinterval) (k : ℕ) (i : Fin (2 ^ k)) :
    (I.subdivide k i).carrier ⊆ I.carrier := fun _ hu ↦
  ⟨(I.subdivide_lo_ge k i).trans hu.1, hu.2.trans (I.subdivide_hi_le k i)⟩

/-- The equal $2^k$-subdivision covers $I$: $\bigcup_{i < 2^k} I_{i}^{(k)} = I$. -/
theorem iUnion_subdivide_carrier (I : ClosedSubinterval) (k : ℕ) :
    (⋃ i : Fin (2 ^ k), (I.subdivide k i).carrier) = I.carrier := by
  refine Subset.antisymm (iUnion_subset (I.subdivide_carrier_subset k)) fun u hu ↦ ?_
  rw [mem_iUnion]; rw [mem_carrier_iff] at hu
  have hpow_nat : 0 < 2 ^ k := pow_pos zero_lt_two k
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  by_cases hlen : I.len = 0
  · refine ⟨⟨0, hpow_nat⟩, ?_⟩
    rw [mem_carrier_iff, subdivide_lo, subdivide_hi, hlen]
    have hlo_hi : I.lo = I.hi := by linarith [I.len_def]
    simp only [mul_zero, zero_div, add_zero]; exact ⟨hu.1, hlo_hi ▸ hu.2⟩
  · have hlen_pos : 0 < I.len := lt_of_le_of_ne I.len_nonneg (Ne.symm hlen)
    by_cases htop : (u : ℝ) = I.hi
    · refine ⟨⟨2 ^ k - 1, Nat.sub_lt hpow_nat zero_lt_one⟩, ?_⟩
      have hcast : (((2 ^ k - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sub_add_cancel hpow_nat
      rw [mem_carrier_iff, subdivide_lo, subdivide_hi, hcast, htop]
      have hhi_eq : I.lo + (2 : ℝ) ^ k * I.len / (2 : ℝ) ^ k = I.hi := by
        rw [mul_div_cancel_left₀ _ hpow.ne', I.lo_add_len]
      have hle_hi := (I.subdivide k ⟨2 ^ k - 1, Nat.sub_lt hpow_nat zero_lt_one⟩).lo_le_hi
      simp only [subdivide_lo, subdivide_hi, hcast, hhi_eq] at hle_hi
      exact ⟨hle_hi, hhi_eq.symm.le⟩
    · have hu_lt : (u : ℝ) < I.hi := lt_of_le_of_ne hu.2 htop
      let t : ℝ := ((u : ℝ) - I.lo) / I.len * (2 : ℝ) ^ k
      have ht_nonneg : 0 ≤ t := by
        have hsub : 0 ≤ (u : ℝ) - I.lo := sub_nonneg.mpr hu.1; positivity
      have ht_lt : t < ((2 ^ k : ℕ) : ℝ) := by
        have hdiv_lt : ((u : ℝ) - I.lo) / I.len < 1 := by
          rw [div_lt_one hlen_pos, I.len_def]; linarith
        push_cast; nlinarith
      let m := ⌊t⌋₊
      refine ⟨⟨m, (Nat.floor_lt ht_nonneg).mpr ht_lt⟩, ?_⟩
      rw [mem_carrier_iff, subdivide_lo, subdivide_hi]; dsimp only
      have hscale : 0 < I.len / (2 : ℝ) ^ k := div_pos hlen_pos hpow
      have h_ident : I.lo + t * (I.len / (2 : ℝ) ^ k) = (u : ℝ) := by
        dsimp [t]; field_simp [hlen_pos.ne', hpow.ne']; ring
      have h1 : (m : ℝ) * I.len / (2 : ℝ) ^ k ≤ t * (I.len / (2 : ℝ) ^ k) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (Nat.floor_le ht_nonneg) hscale.le
      have h2 : t * (I.len / (2 : ℝ) ^ k) ≤ ((m : ℝ) + 1) * I.len / (2 : ℝ) ^ k := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le hscale.le
      exact ⟨by linarith, by linarith⟩

end ClosedSubinterval

end Subintervals

end

end Papers.arxiv_2102_10339
