module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Projections onto the Weighted Probability Simplex and Unit-Trace PSD Cone

This module formalizes the Euclidean projection onto the weighted probability simplex $\Omega_1$
and the spectral Frobenius projection onto the unit-trace positive semidefinite cone $\Omega_2$
under standard Lean axioms.

## Main declarations

* **Weighted probability simplex $\Omega_1$ and projection**: `omega1`, `convex_omega1`,
  `isClosed_omega1`, `isCompact_omega1`, `nonempty_omega1`, `l2SqDist`,
  `existsUnique_projOmega1`, `projOmega1`, `projOmega1_mem`, `projOmega1_le`,
  `projOmega1_eq_iff`, `projOmega1_eq_iff_variational`.
* **KKT optimality characterization**: `kkt_max_iff_kkt_system`,
  `projOmega1_eq_iff_exists_max`, `projOmega1_eq_iff_kkt`.
* **Repaired sorting-and-scan algorithm and counterexample**: `repairedThresholdV`,
  `thresholdCand`, `thresholdCand_repairedThresholdV_eq_projOmega1`,
  `existsUnique_repairedThresholdV_interval`, `existsUnique_repairedThresholdV_projOmega1`,
  `paperAppendixBV`, `erratum_appendixB_v_counterexample`.
* **Unit-trace PSD cone $\Omega_2$ and spectral Frobenius projection**: `omega2`,
  `convex_omega2`, `isClosed_omega2`, `isCompact_omega2`, `nonempty_omega2`,
  `projOmega2`, `projOmega2_mem`, `projOmega2_unique_min`, `projOmega2_norm_le`,
  `projOmega2_norm_eq_iff`, `existsUnique_projOmega2`, `projOmega2_witness_fin_two`.

## Source correspondence

Corresponds to `arXiv:2109.00779v1`:

* Appendix B (Eqs. (59)–(62)):
  - Eq. (59): `omega1`, `l2SqDist`, `existsUnique_projOmega1`, `projOmega1`.
  - Eq. (60): `kkt_max_iff_kkt_system`, `projOmega1_eq_iff_exists_max`,
    `projOmega1_eq_iff_kkt`.
  - Eq. (61) and repaired Eq. (62): `repairedThresholdV`, `thresholdCand`,
    `thresholdCand_repairedThresholdV_eq_projOmega1`, `existsUnique_repairedThresholdV_interval`,
    `existsUnique_repairedThresholdV_projOmega1`.
  - Printed Eq. (62): `paperAppendixBV` and `erratum_appendixB_v_counterexample`.
* Appendix E (Eqs. (70)–(72)):
  - `omega2`, `projOmega2`, `projOmega2_mem`, `projOmega2_unique_min`, `existsUnique_projOmega2`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2109_00779

/-! ### 1. Weighted Probability Simplex and Euclidean Projection -/

section Omega1

/-- The weighted probability simplex
$\Omega_1(\bm{s}) = \{\bm{x} \in \mathbb{R}^K \mid \bm{x} \ge 0,\; \bm{s}^T \bm{x} = 1\}$. -/
def omega1 {K : ℕ} (s : Fin K → ℝ) : Set (Fin K → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ ∑ k, s k * x k = 1}

/-- Definitional expansion of `omega1`. -/
theorem omega1_def {K : ℕ} (s : Fin K → ℝ) :
    omega1 s = {x | (∀ k, 0 ≤ x k) ∧ ∑ k, s k * x k = 1} := rfl

/-- Membership criterion for the weighted probability simplex `omega1 s`. -/
@[simp, grind =]
theorem mem_omega1_iff {K : ℕ} {s x : Fin K → ℝ} :
    x ∈ omega1 s ↔ (∀ k, 0 ≤ x k) ∧ ∑ k, s k * x k = 1 := Iff.rfl

/-- The weighted probability simplex `omega1 s` is convex in `Fin K → ℝ`. -/
theorem convex_omega1 {K : ℕ} (s : Fin K → ℝ) : Convex ℝ (omega1 s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  calc ∑ k : Fin K, s k * (a • x + b • y) k
      = ∑ k : Fin K, (a * (s k * x k) + b * (s k * y k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
    _ = a * (∑ k : Fin K, s k * x k) + b * (∑ k : Fin K, s k * y k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by rw [hx.2, hy.2]; linarith

/-- The weighted probability simplex `omega1 s` is closed in `Fin K → ℝ`. -/
theorem isClosed_omega1 {K : ℕ} (s : Fin K → ℝ) : IsClosed (omega1 s) := by
  have heq : omega1 s =
      (⋂ k : Fin K, {x : Fin K → ℝ | 0 ≤ x k}) ∩
        {x : Fin K → ℝ | ∑ k : Fin K, s k * x k = 1} := by
    ext x
    simp [mem_omega1_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
    (isClosed_eq (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (continuous_apply k)) continuous_const)

/-- When all weights are strictly positive, `omega1 s` is compact in `Fin K → ℝ`. -/
theorem isCompact_omega1 {K : ℕ} {s : Fin K → ℝ} (hs : ∀ k, 0 < s k) :
    IsCompact (omega1 s) := by
  let box : Set (Fin K → ℝ) := Set.univ.pi fun k ↦ Set.Icc (0 : ℝ) (1 / s k)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_omega1 s) fun x hx k _ ↦ ⟨hx.1 k, ?_⟩
  have hle : s k * x k ≤ ∑ i : Fin K, s i * x i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hs i).le (hx.1 i)) (Finset.mem_univ k)
  rw [hx.2] at hle
  exact (le_div_iff₀' (hs k)).mpr hle

/-- When `0 < K` and all weights are strictly positive, `omega1 s` is nonempty. -/
theorem nonempty_omega1 {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k) :
    (omega1 s).Nonempty := by
  let k0 : Fin K := ⟨0, hK⟩
  let x : Fin K → ℝ := fun k ↦ if k = k0 then (s k0)⁻¹ else 0
  refine ⟨x, fun k ↦ ?_, ?_⟩
  · dsimp [x]
    split_ifs
    · exact inv_nonneg.mpr (hs k0).le
    · exact le_rfl
  · simp [x, Finset.sum_ite_eq', Finset.mem_univ, (hs k0).ne']

/-- Half the squared Euclidean distance $\frac{1}{2} \|\bm{d} - \bm{x}\|_2^2$ on $\mathbb{R}^K$. -/
def l2SqDist {K : ℕ} (d x : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, (d k - x k) ^ 2

/-- Definitional expansion of `l2SqDist`. -/
theorem l2SqDist_def {K : ℕ} (d x : Fin K → ℝ) :
    l2SqDist d x = (1 / 2 : ℝ) * ∑ k, (d k - x k) ^ 2 := rfl

/-- `l2SqDist` is always nonnegative. -/
theorem l2SqDist_nonneg {K : ℕ} (d x : Fin K → ℝ) : 0 ≤ l2SqDist d x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `l2SqDist` vanishes on identical vectors. -/
@[simp]
theorem l2SqDist_self {K : ℕ} (d : Fin K → ℝ) : l2SqDist d d = 0 := by
  simp [l2SqDist]

/-- `l2SqDist` is symmetric. -/
theorem l2SqDist_symm {K : ℕ} (d x : Fin K → ℝ) : l2SqDist d x = l2SqDist x d := by
  simp [l2SqDist, sub_sq_comm]

private theorem l2SqDist_add_expansion {K : ℕ} (d x y : Fin K → ℝ) :
    l2SqDist d y = l2SqDist d x + l2SqDist x y - ∑ k, (d k - x k) * (y k - x k) := by
  simp only [l2SqDist]
  have hterm (k : Fin K) :
      (d k - y k) ^ 2 = (d k - x k) ^ 2 + (x k - y k) ^ 2 - 2 * ((d k - x k) * (y k - x k)) := by
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem l2SqDist_convex_combo_expansion {K : ℕ} (d x y : Fin K → ℝ) (t : ℝ) :
    l2SqDist d ((1 - t) • x + t • y) =
      l2SqDist d x - t * ∑ k, (d k - x k) * (y k - x k) + t ^ 2 * l2SqDist x y := by
  simp only [l2SqDist, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (k : Fin K) :
      (d k - ((1 - t) * x k + t * y k)) ^ 2 =
        (d k - x k) ^ 2 - 2 * t * ((d k - x k) * (y k - x k)) + t ^ 2 * (x k - y k) ^ 2 := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Existence and uniqueness of the Euclidean projection onto `omega1 s` when `0 < K` and all
weights `s k` are strictly positive. -/
theorem existsUnique_projOmega1 {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (d : Fin K → ℝ) :
    ∃! x : Fin K → ℝ, x ∈ omega1 s ∧ ∀ y ∈ omega1 s, l2SqDist d x ≤ l2SqDist d y := by
  have hcont : Continuous fun x : Fin K → ℝ ↦ l2SqDist d x :=
    continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (continuous_const.sub (continuous_apply k)).pow 2)
  obtain ⟨x, hxmem, hxmin⟩ :=
    (isCompact_omega1 hs).exists_isMinOn (nonempty_omega1 hK hs) hcont.continuousOn
  refine ⟨x, ⟨hxmem, fun y hy ↦ hxmin hy⟩, fun y ⟨hymem, hymin⟩ ↦ ?_⟩
  let m : Fin K → ℝ := (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y
  have hm_mem : m ∈ omega1 s :=
    convex_omega1 s hxmem hymem (by norm_num) (by norm_num) (by norm_num)
  have hmx : l2SqDist d x ≤ l2SqDist d m := hxmin hm_mem
  have hmy : l2SqDist d y ≤ l2SqDist d m := hymin m hm_mem
  have hexp : l2SqDist d m =
      (1 / 2 : ℝ) * l2SqDist d x + (1 / 2 : ℝ) * l2SqDist d y - (1 / 4 : ℝ) * l2SqDist x y := by
    simp only [m, l2SqDist]
    have hterm (k : Fin K) :
        (d k - ((1 - (1 / 2 : ℝ)) * x k + (1 / 2 : ℝ) * y k)) ^ 2 =
          (1 / 2 : ℝ) * (d k - x k) ^ 2 + (1 / 2 : ℝ) * (d k - y k) ^ 2 -
            (1 / 4 : ℝ) * (x k - y k) ^ 2 := by ring
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hle0 : l2SqDist x y ≤ 0 := by linarith
  have hzero : l2SqDist x y = 0 := le_antisymm hle0 (l2SqDist_nonneg x y)
  simp only [l2SqDist, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hzero
  have hterm0 : ∀ k ∈ (Finset.univ : Finset (Fin K)), (x k - y k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero
  ext k
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hterm0 k (Finset.mem_univ k)))).symm

/-- The unique Euclidean projection of $\bm{d} \in \mathbb{R}^K$ onto the weighted probability
simplex $\Omega_1(\bm{s})$ (with fallback `0` when $K = 0$ or some weight is nonpositive). -/
def projOmega1 {K : ℕ} (s d : Fin K → ℝ) : Fin K → ℝ := by
  classical
  exact if h : 0 < K ∧ ∀ k, 0 < s k then (existsUnique_projOmega1 h.1 h.2 d).choose else 0

/-- Under `0 < K` and `∀ k, 0 < s k`, `projOmega1 s d` equals the unique minimizer from
`existsUnique_projOmega1`. -/
theorem projOmega1_def {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (d : Fin K → ℝ) :
    projOmega1 s d = (existsUnique_projOmega1 hK hs d).choose := by
  unfold projOmega1
  split_ifs with h
  · rfl
  · exact absurd ⟨hK, hs⟩ h

/-- The Euclidean projection `projOmega1 s d` belongs to `omega1 s`. -/
theorem projOmega1_mem {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (d : Fin K → ℝ) :
    projOmega1 s d ∈ omega1 s := by
  rw [projOmega1_def hK hs d]
  exact (existsUnique_projOmega1 hK hs d).choose_spec.1.1

/-- `projOmega1 s d` minimizes `l2SqDist d` over `omega1 s`. -/
theorem projOmega1_le {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (d : Fin K → ℝ) {y : Fin K → ℝ} (hy : y ∈ omega1 s) :
    l2SqDist d (projOmega1 s d) ≤ l2SqDist d y := by
  rw [projOmega1_def hK hs d]
  exact (existsUnique_projOmega1 hK hs d).choose_spec.1.2 y hy

/-- Uniqueness characterization of `projOmega1 s d`: a vector `x` equals `projOmega1 s d` if and
only if `x ∈ omega1 s` and `x` minimizes `l2SqDist d` over `omega1 s`. -/
theorem projOmega1_eq_iff {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (d x : Fin K → ℝ) :
    projOmega1 s d = x ↔ x ∈ omega1 s ∧ ∀ y ∈ omega1 s, l2SqDist d x ≤ l2SqDist d y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    exact ⟨projOmega1_mem hK hs d, fun y hy ↦ projOmega1_le hK hs d hy⟩
  · rw [projOmega1_def hK hs d]
    exact ((existsUnique_projOmega1 hK hs d).choose_spec.2 x h).symm

/-- If `x ∈ omega1 s`, then `projOmega1 s x = x`. -/
theorem projOmega1_eq_self_of_mem {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    {x : Fin K → ℝ} (hx : x ∈ omega1 s) :
    projOmega1 s x = x :=
  (projOmega1_eq_iff hK hs x x).mpr ⟨hx, fun y _ ↦ by rw [l2SqDist_self]; exact l2SqDist_nonneg _ y⟩

/-- Variational inequality characterization of `projOmega1`: a vector `x` equals `projOmega1 s d`
if and only if `x ∈ omega1 s` and $\sum_k (d_k - x_k)(y_k - x_k) \le 0$ for all
$\bm{y} \in \Omega_1(\bm{s})$. -/
theorem projOmega1_eq_iff_variational {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (d x : Fin K → ℝ) :
    projOmega1 s d = x ↔
      x ∈ omega1 s ∧ ∀ y ∈ omega1 s, ∑ k, (d k - x k) * (y k - x k) ≤ 0 := by
  rw [projOmega1_eq_iff hK hs d x]
  refine and_congr_right fun hx ↦ ⟨fun hmin y hy ↦ ?_, fun hvar y hy ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    set C : ℝ := ∑ k, (d k - x k) * (y k - x k)
    set D : ℝ := l2SqDist x y
    have hD : 0 ≤ D := l2SqDist_nonneg x y
    set t : ℝ := min 1 (C / (2 * (D + 1)))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hgt (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_leC : t ≤ C / (2 * (D + 1)) := min_le_right _ _
    have hm_mem : (1 - t) • x + t • y ∈ omega1 s :=
      convex_omega1 s hx hy (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hle := hmin _ hm_mem
    rw [l2SqDist_convex_combo_expansion] at hle
    have htC_le : t * C ≤ t ^ 2 * D := by linarith
    have hC_le : C ≤ t * D := by
      have : t * C ≤ t * (t * D) := by linarith [sq t]
      exact le_of_mul_le_mul_left this ht_pos
    have hmul : t * D ≤ (C / (2 * (D + 1))) * D := mul_le_mul_of_nonneg_right ht_leC hD
    have hhalf : (C / (2 * (D + 1))) * D ≤ C / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    linarith
  · have hsum := hvar y hy
    have hD := l2SqDist_nonneg x y
    linarith [l2SqDist_add_expansion d x y]

end Omega1

/-! ### 2. KKT Characterization of Projection onto Omega_1 -/

section KKT

/-- Equivalence between the threshold-clipping KKT form and the explicit multiplier KKT system for
the weighted probability simplex projection. -/
theorem kkt_max_iff_kkt_system {K : ℕ} (s d x : Fin K → ℝ) :
    (x ∈ omega1 s ∧ ∃ v : ℝ, ∀ k, x k = max (d k - v * s k) 0) ↔
      ∃ (θ : Fin K → ℝ) (v : ℝ),
        (∀ k, 0 ≤ θ k ∧ x k = d k + θ k - v * s k ∧ θ k * x k = 0 ∧ 0 ≤ x k) ∧
          ∑ k, s k * x k = 1 := by
  refine ⟨fun ⟨hx, v, hv⟩ ↦ ?_, fun ⟨θ, v, hθ, hsum⟩ ↦ ?_⟩
  · refine ⟨fun k ↦ max (v * s k - d k) 0, v, fun k ↦ ?_, hx.2⟩
    refine ⟨le_max_right _ _, ?_, ?_, hx.1 k⟩
    · dsimp only
      rw [hv k]
      rcases le_total 0 (d k - v * s k) with hk | hk
      · rw [max_eq_left hk, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right hk, max_eq_left (by linarith)]
        ring
    · dsimp only
      rw [hv k]
      rcases le_total 0 (d k - v * s k) with hk | hk
      · rw [max_eq_right (by linarith), zero_mul]
      · rw [max_eq_right hk, mul_zero]
  · refine ⟨⟨fun k ↦ (hθ k).2.2.2, hsum⟩, v, fun k ↦ ?_⟩
    obtain ⟨hθ_nn, hxeq, hcomp, hx_nn⟩ := hθ k
    rcases mul_eq_zero.mp hcomp with hθ0 | hx0
    · have hxk : x k = d k - v * s k := by linarith
      rw [hxk, eq_comm]
      exact max_eq_left (hxk ▸ hx_nn)
    · rw [hx0, eq_comm]
      exact max_eq_right (by linarith)

private theorem kkt_ratio_bound_of_variational {K : ℕ} {s d x : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (hx : x ∈ omega1 s)
    (hvar : ∀ y ∈ omega1 s, ∑ k, (d k - x k) * (y k - x k) ≤ 0)
    {a b : Fin K} (ha : 0 < x a) :
    (d b - x b) / s b ≤ (d a - x a) / s a := by
  by_cases hba : b = a
  · subst hba; exact le_rfl
  · set ε : ℝ := s a * x a
    have hε : 0 < ε := mul_pos (hs a) ha
    let y : Fin K → ℝ := fun k ↦ if k = a then 0 else if k = b then x b + ε / s b else x k
    have hy_mem : y ∈ omega1 s := by
      refine ⟨fun k ↦ ?_, ?_⟩
      · dsimp [y]
        split_ifs
        · exact le_rfl
        · exact add_nonneg (hx.1 b) (div_nonneg hε.le (hs b).le)
        · exact hx.1 k
      · have hterm (k : Fin K) :
            s k * y k = s k * x k + (if k = b then ε else 0) - (if k = a then ε else 0) := by
          by_cases hka : k = a
          · subst hka; simp [y, Ne.symm hba, ε]
          · by_cases hkb : k = b
            · subst hkb
              simp only [y, hka, ↓reduceIte]
              rw [mul_add, mul_div_cancel₀ _ (hs k).ne']
              ring
            · simp [y, hka, hkb]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq', hx.2]
    have hle := hvar y hy_mem
    have hdiff_term (k : Fin K) :
        (d k - x k) * (y k - x k) =
          (if k = b then (d b - x b) * (ε / s b) else 0) -
            (if k = a then (d a - x a) * x a else 0) := by
      by_cases hka : k = a
      · subst hka; simp [y, Ne.symm hba]
      · by_cases hkb : k = b
        · subst hkb; simp [y, hka]
        · simp [y, hka, hkb]
    have hsum_eq :
        ∑ k, (d k - x k) * (y k - x k) = (d b - x b) * (ε / s b) - (d a - x a) * x a := by
      simp_rw [hdiff_term, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']
    rw [hsum_eq] at hle
    have hmul : (d b - x b) * (s a * x a / s b) ≤ (d a - x a) * x a := by
      simpa [ε] using sub_nonpos.mp hle
    have hmul2 : (d b - x b) / s b * s a * x a ≤ (d a - x a) * x a := by
      linarith [show (d b - x b) * (s a * x a / s b) = (d b - x b) / s b * s a * x a by ring]
    have hcancel : (d b - x b) / s b * s a ≤ d a - x a :=
      le_of_mul_le_mul_right hmul2 ha
    exact (le_div_iff₀ (hs a)).mpr hcancel

/-- Threshold-clipping KKT characterization of `projOmega1`: when `0 < K` and `∀ k, 0 < s k`,
`x = projOmega1 s d` holds if and only if `x ∈ omega1 s` and there exists `v : ℝ` such that
`x k = max (d k - v * s k) 0` for all `k`. -/
theorem projOmega1_eq_iff_exists_max {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (d x : Fin K → ℝ) :
    x = projOmega1 s d ↔ x ∈ omega1 s ∧ ∃ v : ℝ, ∀ k, x k = max (d k - v * s k) 0 := by
  rw [eq_comm, projOmega1_eq_iff_variational hK hs d x]
  refine ⟨fun ⟨hx, hvar⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, v, hv⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · have hex : ∃ k0 : Fin K, 0 < x k0 := by
      by_contra hno
      push Not at hno
      have h0 : ∀ k, x k = 0 := fun k ↦ le_antisymm (hno k) (hx.1 k)
      have hsum : ∑ k : Fin K, s k * x k = 0 := by simp [h0]
      linarith [hx.2]
    obtain ⟨k0, hk0⟩ := hex
    refine ⟨(d k0 - x k0) / s k0, fun k ↦ ?_⟩
    set v : ℝ := (d k0 - x k0) / s k0
    rcases (hx.1 k).lt_or_eq with hpos | hzero
    · have h1 : (d k - x k) / s k ≤ v := kkt_ratio_bound_of_variational hs hx hvar hk0
      have h2 : v ≤ (d k - x k) / s k := kkt_ratio_bound_of_variational hs hx hvar hpos
      have heq : (d k - x k) / s k = v := le_antisymm h1 h2
      have hdv : d k - v * s k = x k := by
        have := (div_eq_iff (hs k).ne').mp heq
        linarith
      rw [hdv, max_eq_left hpos.le]
    · have hle : (d k - x k) / s k ≤ v := kkt_ratio_bound_of_variational hs hx hvar hk0
      rw [← hzero, sub_zero] at hle
      have hdv : d k - v * s k ≤ 0 := by
        have := (div_le_iff₀ (hs k)).mp hle
        linarith
      rw [← hzero, max_eq_right hdv]
  · have hterm (k : Fin K) : (d k - x k) * (y k - x k) ≤ v * s k * (y k - x k) := by
      rw [hv k]
      rcases le_total 0 (d k - v * s k) with hk | hk
      · rw [max_eq_left hk]
        have : d k - (d k - v * s k) = v * s k := by ring
        rw [this]
      · rw [max_eq_right hk, sub_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (by linarith) (hy.1 k)
    calc ∑ k, (d k - x k) * (y k - x k)
        ≤ ∑ k, v * s k * (y k - x k) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = v * (∑ k, s k * y k - ∑ k, s k * x k) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      _ = 0 := by rw [hy.2, hx.2, sub_self, mul_zero]

/-- Explicit dual-multiplier KKT characterization of `projOmega1`. -/
theorem projOmega1_eq_iff_kkt {K : ℕ} (hK : 0 < K) {s : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (d x : Fin K → ℝ) :
    x = projOmega1 s d ↔
      ∃ (θ : Fin K → ℝ) (v : ℝ),
        (∀ k, 0 ≤ θ k ∧ x k = d k + θ k - v * s k ∧ θ k * x k = 0 ∧ 0 ≤ x k) ∧
          ∑ k, s k * x k = 1 := by
  rw [projOmega1_eq_iff_exists_max hK hs d x, kkt_max_iff_kkt_system]

end KKT

/-! ### 3. Repaired Sorting-and-Scan Algorithm and Erratum #1 Counterexample -/

section SortingScan

/-- Repaired tail-threshold multiplier at cutoff index `j : Fin K` for weighted simplex projection:
$v_{\mathrm{rep}}(j) = (\sum_{k \ge j} s_k d_k - 1) / (\sum_{k \ge j} s_k^2)$. -/
def repairedThresholdV {K : ℕ} (s d : Fin K → ℝ) (j : Fin K) : ℝ :=
  ((∑ k : Fin K, if j ≤ k then s k * d k else 0) - 1) /
    (∑ k : Fin K, if j ≤ k then s k ^ 2 else 0)

/-- Definitional expansion of `repairedThresholdV`. -/
theorem repairedThresholdV_def {K : ℕ} (s d : Fin K → ℝ) (j : Fin K) :
    repairedThresholdV s d j =
      ((∑ k : Fin K, if j ≤ k then s k * d k else 0) - 1) /
        (∑ k : Fin K, if j ≤ k then s k ^ 2 else 0) := rfl

/-- Candidate primal vector constructed from threshold `v` and cutoff index `j`:
`0` for `k < j` and `d k - v * s k` for `j ≤ k`. -/
def thresholdCand {K : ℕ} (s d : Fin K → ℝ) (v : ℝ) (j k : Fin K) : ℝ :=
  if k < j then 0 else d k - v * s k

/-- Definitional expansion of `thresholdCand`. -/
theorem thresholdCand_def {K : ℕ} (s d : Fin K → ℝ) (v : ℝ) (j : Fin K) :
    thresholdCand s d v j = fun k ↦ if k < j then 0 else d k - v * s k := rfl

/-- Pointwise evaluation of `thresholdCand`. -/
@[simp, grind =]
theorem thresholdCand_apply {K : ℕ} (s d : Fin K → ℝ) (v : ℝ) (j k : Fin K) :
    thresholdCand s d v j k = if k < j then 0 else d k - v * s k := rfl

private theorem sum_tail_sq_pos {K : ℕ} {s : Fin K → ℝ} (hs : ∀ k, 0 < s k) (j : Fin K) :
    0 < ∑ k : Fin K, if j ≤ k then s k ^ 2 else 0 := by
  have hle : s j ^ 2 ≤ ∑ k : Fin K, if j ≤ k then s k ^ 2 else 0 := by
    have := Finset.single_le_sum (f := fun k : Fin K ↦ if j ≤ k then s k ^ 2 else 0)
      (fun k _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
    simpa using this
  exact lt_of_lt_of_le (sq_pos_of_pos (hs j)) hle

private theorem sum_weighted_thresholdCand {K : ℕ} (s d : Fin K → ℝ) (v : ℝ) (j : Fin K) :
    ∑ k : Fin K, s k * thresholdCand s d v j k =
      (∑ k : Fin K, if j ≤ k then s k * d k else 0) -
        v * (∑ k : Fin K, if j ≤ k then s k ^ 2 else 0) := by
  have hterm (k : Fin K) :
      s k * thresholdCand s d v j k =
        (if j ≤ k then s k * d k else 0) - v * (if j ≤ k then s k ^ 2 else 0) := by
    by_cases hkj : k < j
    · have hle : ¬ j ≤ k := not_le_of_gt hkj
      simp [thresholdCand_apply, hkj, hle]
    · have hle : j ≤ k := le_of_not_gt hkj
      simp [thresholdCand_apply, hkj, hle]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- When `d k / s k` is nondecreasing in `k` and `j` satisfies the interval condition
$d_{j-1}/s_{j-1} \le v_{\mathrm{rep}}(j) < d_j/s_j$ (omitting the lower bound when $j = 0$),
`thresholdCand s d (repairedThresholdV s d j) j` equals `projOmega1 s d`. -/
theorem thresholdCand_repairedThresholdV_eq_projOmega1 {K : ℕ} (hK : 0 < K) {s d : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (hsort : ∀ i j : Fin K, i ≤ j → d i / s i ≤ d j / s j)
    {j : Fin K}
    (hj_lo : (hj0 : 0 < (j : ℕ)) →
      d ⟨(j : ℕ) - 1, by omega⟩ / s ⟨(j : ℕ) - 1, by omega⟩ ≤ repairedThresholdV s d j)
    (hj_hi : repairedThresholdV s d j < d j / s j) :
    thresholdCand s d (repairedThresholdV s d j) j = projOmega1 s d := by
  set v : ℝ := repairedThresholdV s d j
  set x : Fin K → ℝ := thresholdCand s d v j
  have hmax : ∀ k, x k = max (d k - v * s k) 0 := by
    intro k
    simp only [x, thresholdCand_apply]
    split_ifs with hkj
    · have hj0 : 0 < (j : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hkj
      have hk_le : k ≤ ⟨(j : ℕ) - 1, by omega⟩ := by
        change (k : ℕ) ≤ (j : ℕ) - 1
        exact Nat.le_sub_one_of_lt hkj
      have hrat : d k / s k ≤ v := (hsort k _ hk_le).trans (hj_lo hj0)
      have hdv : d k - v * s k ≤ 0 := by
        have := (div_le_iff₀ (hs k)).mp hrat
        linarith
      exact (max_eq_right hdv).symm
    · have hjk : j ≤ k := le_of_not_gt hkj
      have hrat : v < d k / s k := lt_of_lt_of_le hj_hi (hsort j k hjk)
      have hdv : 0 ≤ d k - v * s k := by
        have := (lt_div_iff₀ (hs k)).mp hrat
        linarith
      exact (max_eq_left hdv).symm
  have hx_mem : x ∈ omega1 s := by
    refine ⟨fun k ↦ by rw [hmax k]; exact le_max_right _ _, ?_⟩
    rw [show x = thresholdCand s d v j from rfl, sum_weighted_thresholdCand]
    have hden : 0 < ∑ k : Fin K, if j ≤ k then s k ^ 2 else 0 := sum_tail_sq_pos hs j
    have hv_eq : v * (∑ k : Fin K, if j ≤ k then s k ^ 2 else 0) =
        (∑ k : Fin K, if j ≤ k then s k * d k else 0) - 1 := by
      dsimp [v, repairedThresholdV]
      exact div_mul_cancel₀ _ hden.ne'
    linarith
  exact (projOmega1_eq_iff_exists_max hK hs d x).mpr ⟨hx_mem, v, hmax⟩

/-- Existence and uniqueness of the cutoff index `j : Fin K` satisfying the repaired interval
condition for sorted ratios `d k / s k`. -/
theorem existsUnique_repairedThresholdV_interval {K : ℕ} (hK : 0 < K) {s d : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (hsort : ∀ i j : Fin K, i ≤ j → d i / s i ≤ d j / s j) :
    ∃! j : Fin K,
      ((hj0 : 0 < (j : ℕ)) →
        d ⟨(j : ℕ) - 1, by omega⟩ / s ⟨(j : ℕ) - 1, by omega⟩ ≤ repairedThresholdV s d j) ∧
        repairedThresholdV s d j < d j / s j := by
  classical
  set x : Fin K → ℝ := projOmega1 s d
  obtain ⟨hx_mem, v, hv⟩ := (projOmega1_eq_iff_exists_max hK hs d x).mp rfl
  let S : Finset (Fin K) := Finset.univ.filter fun k ↦ v < d k / s k
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ k, x k = 0 := fun k ↦ by
      have hk : k ∉ S := by rw [hne]; exact Finset.notMem_empty k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hdv : d k - v * s k ≤ 0 := by
        have := (div_le_iff₀ (hs k)).mp hk
        linarith
      rw [hv k, max_eq_right hdv]
    have hsum : ∑ k : Fin K, s k * x k = 0 := by simp [h0]
    linarith [hx_mem.2]
  let j : Fin K := S.min' hS
  have hj_mem : j ∈ S := S.min'_mem hS
  have hv_lt_j : v < d j / s j := (Finset.mem_filter.mp hj_mem).2
  have hlo : ∀ (hj0 : 0 < (j : ℕ)),
      d ⟨(j : ℕ) - 1, by omega⟩ / s ⟨(j : ℕ) - 1, by omega⟩ ≤ v := by
    intro hj0
    let jp : Fin K := ⟨(j : ℕ) - 1, by omega⟩
    have hjp_lt : jp < j := by
      change (j : ℕ) - 1 < (j : ℕ)
      omega
    have hjp_not : jp ∉ S := fun hm ↦ not_lt_of_ge (S.min'_le jp hm) hjp_lt
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hjp_not
  have hx_eq_cand : x = thresholdCand s d v j := by
    ext k
    rw [hv k, thresholdCand_apply]
    split_ifs with hkj
    · have hk_not : k ∉ S := fun hm ↦ not_lt_of_ge (S.min'_le k hm) hkj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
      have hdv : d k - v * s k ≤ 0 := by
        have := (div_le_iff₀ (hs k)).mp hk_not
        linarith
      exact max_eq_right hdv
    · have hjk : j ≤ k := le_of_not_gt hkj
      have hrat : v < d k / s k := lt_of_lt_of_le hv_lt_j (hsort j k hjk)
      have hdv : 0 ≤ d k - v * s k := by
        have := (lt_div_iff₀ (hs k)).mp hrat
        linarith
      exact max_eq_left hdv
  have hv_eq : v = repairedThresholdV s d j := by
    have hsum1 : ∑ k : Fin K, s k * x k = 1 := hx_mem.2
    rw [hx_eq_cand, sum_weighted_thresholdCand] at hsum1
    have hden : 0 < ∑ k : Fin K, if j ≤ k then s k ^ 2 else 0 := sum_tail_sq_pos hs j
    rw [repairedThresholdV_def, eq_div_iff hden.ne']
    linarith
  refine ⟨j, ⟨fun hj0 ↦ hv_eq ▸ hlo hj0, hv_eq ▸ hv_lt_j⟩, fun j' ⟨hj'_lo, hj'_hi⟩ ↦ ?_⟩
  have hcand1 : thresholdCand s d (repairedThresholdV s d j) j = projOmega1 s d :=
    thresholdCand_repairedThresholdV_eq_projOmega1 hK hs hsort
      (fun hj0 ↦ hv_eq ▸ hlo hj0) (hv_eq ▸ hv_lt_j)
  have hcand2 : thresholdCand s d (repairedThresholdV s d j') j' = projOmega1 s d :=
    thresholdCand_repairedThresholdV_eq_projOmega1 hK hs hsort hj'_lo hj'_hi
  have hsame : thresholdCand s d (repairedThresholdV s d j) j =
      thresholdCand s d (repairedThresholdV s d j') j' := hcand1.trans hcand2.symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hpos : 0 < thresholdCand s d (repairedThresholdV s d j') j' j' := by
      simp only [thresholdCand_apply, lt_irrefl, ↓reduceIte]
      have := (lt_div_iff₀ (hs j')).mp hj'_hi
      linarith
    have h0 : thresholdCand s d (repairedThresholdV s d j) j j' = 0 := by
      simp only [thresholdCand_apply, hlt, ↓reduceIte]
    have hval := congrFun hsame j'
    linarith
  · have hpos : 0 < thresholdCand s d (repairedThresholdV s d j) j j := by
      simp only [thresholdCand_apply, lt_irrefl, ↓reduceIte]
      have := (lt_div_iff₀ (hs j)).mp (hv_eq ▸ hv_lt_j)
      linarith
    have h0 : thresholdCand s d (repairedThresholdV s d j') j' j = 0 := by
      simp only [thresholdCand_apply, hlt, ↓reduceIte]
    have hval := congrFun hsame j
    linarith

/-- Combined existence and uniqueness of the cutoff index `j : Fin K` satisfying the repaired
interval condition and recovering `projOmega1 s d`. -/
theorem existsUnique_repairedThresholdV_projOmega1 {K : ℕ} (hK : 0 < K) {s d : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (hsort : ∀ i j : Fin K, i ≤ j → d i / s i ≤ d j / s j) :
    ∃! j : Fin K,
      (((hj0 : 0 < (j : ℕ)) →
        d ⟨(j : ℕ) - 1, by omega⟩ / s ⟨(j : ℕ) - 1, by omega⟩ ≤ repairedThresholdV s d j) ∧
        repairedThresholdV s d j < d j / s j) ∧
        thresholdCand s d (repairedThresholdV s d j) j = projOmega1 s d := by
  obtain ⟨j, hj, huniq⟩ := existsUnique_repairedThresholdV_interval hK hs hsort
  refine ⟨j, ⟨hj, thresholdCand_repairedThresholdV_eq_projOmega1 hK hs hsort hj.1 hj.2⟩,
    fun j' ⟨hj', _⟩ ↦ huniq j' hj'⟩

/-- Unweighted tail-threshold formula
$(\sum_{k \ge j} d_k - 1) / (\sum_{k \ge j} s_k)$, omitting the weight factors $s_k$ from both
numerator and denominator, used to witness the mismatch with `repairedThresholdV`. -/
def paperAppendixBV {K : ℕ} (s d : Fin K → ℝ) (j : Fin K) : ℝ :=
  ((∑ k : Fin K, if j ≤ k then d k else 0) - 1) /
    (∑ k : Fin K, if j ≤ k then s k else 0)

/-- Definitional expansion of `paperAppendixBV`. -/
theorem paperAppendixBV_def {K : ℕ} (s d : Fin K → ℝ) (j : Fin K) :
    paperAppendixBV s d j =
      ((∑ k : Fin K, if j ≤ k then d k else 0) - 1) /
        (∑ k : Fin K, if j ≤ k then s k else 0) := rfl

/-- Counterexample for the printed threshold formula `paperAppendixBV` on a concrete
$M = K = 2$ MIMO system $\bm{H} = I_2$, $\bm{R}_o = 3 I_2 \succ 0$ (yielding $s_k = 2$),
$\bm{d} = [1, 2]^T$:
* at $j = 0$, `paperAppendixBV s d 0 = 1 / 2`, failing `< d 0 / s 0 = 1 / 2`;
* at $j = 1$, `paperAppendixBV s d 1 = 1 / 2` satisfies the search interval
  `d 0 / s 0 ≤ v < d 1 / s 1`, yet `thresholdCand s d (1 / 2) 1 = ![0, 1]` has weighted sum `2 ≠ 1`
  and lies outside `omega1 s`;
* `repairedThresholdV s d 1 = 3 / 4` yields `![0, 1 / 2] = projOmega1 s d ∈ omega1 s`. -/
theorem erratum_appendixB_v_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 1
    let R_o : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let s : Fin 2 → ℝ := fun k ↦ Real.sqrt (((H * R_o * Hᴴ) k k).re + 1)
    let d : Fin 2 → ℝ := ![1, 2]
    R_o.PosDef ∧
      (∀ k : Fin 2, s k = 2) ∧
      (∀ i j : Fin 2, i ≤ j → d i / s i ≤ d j / s j) ∧
      paperAppendixBV s d 0 = 1 / 2 ∧
      ¬ (paperAppendixBV s d 0 < d 0 / s 0) ∧
      paperAppendixBV s d 1 = 1 / 2 ∧
      d 0 / s 0 ≤ paperAppendixBV s d 1 ∧
      paperAppendixBV s d 1 < d 1 / s 1 ∧
      ∑ k : Fin 2, s k * thresholdCand s d (paperAppendixBV s d 1) 1 k = 2 ∧
      thresholdCand s d (paperAppendixBV s d 1) 1 ∉ omega1 s ∧
      repairedThresholdV s d 1 = 3 / 4 ∧
      thresholdCand s d (repairedThresholdV s d 1) 1 = ![0, 1 / 2] ∧
      thresholdCand s d (repairedThresholdV s d 1) 1 = projOmega1 s d ∧
      projOmega1 s d ∈ omega1 s := by
  intro H R_o s d
  have hRo : R_o.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)
  have hs : ∀ k : Fin 2, s k = 2 := by
    intro k
    have hmat : H * R_o * Hᴴ = R_o := by simp [H]
    have hdiag : (R_o k k).re = 3 := by simp [R_o]
    simp only [s, hmat, hdiag]
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsort : ∀ i j : Fin 2, i ≤ j → d i / s i ≤ d j / s j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hv0 : paperAppendixBV s d 0 = 1 / 2 := by
    simp [paperAppendixBV, Fin.sum_univ_two, d, hs]
  have hnot0 : ¬ (paperAppendixBV s d 0 < d 0 / s 0) := by
    rw [hv0, hs 0]
    simp [d]
  have hv1 : paperAppendixBV s d 1 = 1 / 2 := by
    simp [paperAppendixBV, Fin.sum_univ_two, d, hs]
    norm_num
  have hlo1 : d 0 / s 0 ≤ paperAppendixBV s d 1 := by
    rw [hv1, hs 0]
    simp [d]
  have hhi1 : paperAppendixBV s d 1 < d 1 / s 1 := by
    rw [hv1, hs 1]
    simp [d]
    norm_num
  have hsum_bad : ∑ k : Fin 2, s k * thresholdCand s d (paperAppendixBV s d 1) 1 k = 2 := by
    rw [hv1]
    simp [Fin.sum_univ_two, thresholdCand_apply, d, hs]
    norm_num
  have hnot_mem : thresholdCand s d (paperAppendixBV s d 1) 1 ∉ omega1 s := by
    intro hmem
    linarith [hmem.2, hsum_bad]
  have hrep1 : repairedThresholdV s d 1 = 3 / 4 := by
    simp [repairedThresholdV, Fin.sum_univ_two, d, hs]
    norm_num
  have hcand_rep : thresholdCand s d (repairedThresholdV s d 1) 1 = ![0, 1 / 2] := by
    ext k
    fin_cases k <;> simp [thresholdCand_apply, hrep1, d, hs]; norm_num
  have hs_pos : ∀ k : Fin 2, 0 < s k := fun k ↦ by rw [hs k]; norm_num
  have hrep_lo : ∀ (hj0 : 0 < ((1 : Fin 2) : ℕ)),
      d ⟨((1 : Fin 2) : ℕ) - 1, by omega⟩ / s ⟨((1 : Fin 2) : ℕ) - 1, by omega⟩ ≤
        repairedThresholdV s d 1 := by
    intro _
    have hidx : (⟨((1 : Fin 2) : ℕ) - 1, by omega⟩ : Fin 2) = 0 := rfl
    rw [hidx, hrep1, hs 0]
    simp [d]
    norm_num
  have hrep_hi : repairedThresholdV s d 1 < d 1 / s 1 := by
    rw [hrep1, hs 1]
    simp [d]
    norm_num
  have hproj : thresholdCand s d (repairedThresholdV s d 1) 1 = projOmega1 s d :=
    thresholdCand_repairedThresholdV_eq_projOmega1 (by decide) hs_pos hsort hrep_lo hrep_hi
  have hmem : projOmega1 s d ∈ omega1 s := projOmega1_mem (by decide) hs_pos d
  exact ⟨hRo, hs, hsort, hv0, hnot0, hv1, hlo1, hhi1, hsum_bad, hnot_mem, hrep1, hcand_rep,
    hproj, hmem⟩

end SortingScan

/-! ### 4. Unit-Trace PSD Cone and Spectral Frobenius Projection -/

section Omega2

open scoped Matrix.Norms.Frobenius

/-- The unit-trace positive semidefinite cone
$\Omega_2(r) = \{\bm{Y} \in \mathbb{C}^{r \times r} \mid \bm{Y} \succeq 0,\;
\mathrm{tr}(\bm{Y}) = 1\}$. -/
def omega2 (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℂ) :=
  {Y | Y.PosSemidef ∧ Y.trace = 1}

/-- Definitional expansion of `omega2`. -/
theorem omega2_def (r : ℕ) :
    omega2 r = {Y | Y.PosSemidef ∧ Y.trace = 1} := rfl

/-- Membership criterion for `omega2 r`. -/
@[simp, grind =]
theorem mem_omega2_iff {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℂ} :
    Y ∈ omega2 r ↔ Y.PosSemidef ∧ Y.trace = 1 := Iff.rfl

/-- The unit-trace PSD cone `omega2 r` is convex over `ℝ`. -/
theorem convex_omega2 (r : ℕ) : Convex ℝ (omega2 r) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2]
  simp only [Complex.real_smul, mul_one]
  exact_mod_cast hab

/-- The unit-trace PSD cone `omega2 r` is closed in `Matrix (Fin r) (Fin r) ℂ`. -/
theorem isClosed_omega2 (r : ℕ) : IsClosed (omega2 r) := by
  have hpos : IsClosed {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosSemidef} := by
    have heq : {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosSemidef} =
        {Y : Matrix (Fin r) (Fin r) ℂ | Yᴴ = Y} ∩
          ⋂ v : Fin r → ℂ, {Y : Matrix (Fin r) (Fin r) ℂ |
            0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re ∧ 0 = (star v ⬝ᵥ (Y *ᵥ v)).im} := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.nonneg_iff]
    rw [heq]
    refine IsClosed.inter (isClosed_eq continuous_star continuous_id)
      (isClosed_iInter fun v ↦ ?_)
    have hentry (i j : Fin r) : Continuous (fun Y : Matrix (Fin r) (Fin r) ℂ ↦ Y i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have hfun : (fun Y : Matrix (Fin r) (Fin r) ℂ ↦ star v ⬝ᵥ (Y *ᵥ v)) =
        fun Y ↦ ∑ i, star v i * ∑ j, Y i j * v j := rfl
    have hcont : Continuous fun Y : Matrix (Fin r) (Fin r) ℂ ↦ star v ⬝ᵥ (Y *ᵥ v) := by
      rw [hfun]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ (hentry i j).mul continuous_const)
    exact IsClosed.inter (isClosed_le continuous_const (Complex.continuous_re.comp hcont))
      (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))
  have htr : IsClosed {Y : Matrix (Fin r) (Fin r) ℂ | Y.trace = 1} :=
    isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const
  exact hpos.inter htr

/-- The unit-trace PSD cone `omega2 r` is compact in `Matrix (Fin r) (Fin r) ℂ`. -/
theorem isCompact_omega2 (r : ℕ) : IsCompact (omega2 r) := by
  let box : Set (Matrix (Fin r) (Fin r) ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset (isClosed_omega2 r) fun Y hY i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine hY.1.norm_le_of_norm_apply_self_le (fun k ↦ ?_) i j
  have hk_nn : 0 ≤ (Y k k).re ∧ 0 = (Y k k).im := by
    simpa [Complex.nonneg_iff] using hY.1.diag_nonneg (i := k)
  have hsum : ∑ m : Fin r, (Y m m).re = 1 := by
    have := congrArg Complex.re hY.2
    simpa [Matrix.trace] using this
  have hle : (Y k k).re ≤ 1 := by
    have hsingle : (Y k k).re ≤ ∑ m : Fin r, (Y m m).re :=
      Finset.single_le_sum (fun m _ ↦ (Complex.nonneg_iff.mp (hY.1.diag_nonneg (i := m))).1)
        (Finset.mem_univ k)
    linarith
  have hreal : Y k k = ((Y k k).re : ℂ) := Complex.ext rfl hk_nn.2.symm
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk_nn.1]
  exact hle

/-- When `0 < r`, `omega2 r` is nonempty. -/
theorem nonempty_omega2 {r : ℕ} (hr : 0 < r) : (omega2 r).Nonempty := by
  let i0 : Fin r := ⟨0, hr⟩
  let E : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ if i = i0 then (1 : ℂ) else 0
  refine ⟨E, Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_, ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
  · simp [E, Matrix.trace_diagonal, Finset.sum_ite_eq', Finset.mem_univ]

/-- The spectral Frobenius projection of a Hermitian matrix $\bm{Y} \in \mathbb{C}^{r \times r}$
onto $\Omega_2(r)$, defined by $\bm{V} \mathrm{diag}(\mathcal{P}_{\Omega_1(\mathbf{1})}(\bm{y}))
\bm{V}^H$ where $\bm{Y} = \bm{V} \mathrm{diag}(\bm{y}) \bm{V}^H$ is the spectral decomposition of
$\bm{Y}$. -/
def projOmega2 {r : ℕ} (hr : 0 < r) (Y : Matrix (Fin r) (Fin r) ℂ) (hY : Y.IsHermitian) :
    Matrix (Fin r) (Fin r) ℂ :=
  (hY.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) *
    Matrix.diagonal (fun i ↦
      ((existsUnique_projOmega1 hr (fun _ ↦ one_pos) hY.eigenvalues).choose i : ℂ)) *
    (hY.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ

/-- Definitional expansion of `projOmega2` in terms of `projOmega1`. -/
theorem projOmega2_def {r : ℕ} (hr : 0 < r) (Y : Matrix (Fin r) (Fin r) ℂ)
    (hY : Y.IsHermitian) :
    projOmega2 hr Y hY =
      (hY.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ (projOmega1 (fun _ ↦ 1) hY.eigenvalues i : ℂ)) *
        (hY.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
  simp [projOmega2, projOmega1_def hr (fun _ ↦ one_pos)]

/-- The spectral projection `projOmega2 hr Y hY` belongs to `omega2 r`. -/
theorem projOmega2_mem {r : ℕ} (hr : 0 < r) (Y : Matrix (Fin r) (Fin r) ℂ)
    (hY : Y.IsHermitian) :
    projOmega2 hr Y hY ∈ omega2 r := by
  rw [projOmega2_def]
  let x : Fin r → ℝ := projOmega1 (fun _ ↦ 1) hY.eigenvalues
  have hx : x ∈ omega1 (fun _ ↦ 1) := projOmega1_mem hr (fun _ ↦ one_pos) hY.eigenvalues
  let V : Matrix (Fin r) (Fin r) ℂ := hY.eigenvectorUnitary
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (x i : ℂ)
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    Complex.nonneg_iff.mpr ⟨hx.1 i, rfl⟩
  have hV_star : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hY.eigenvectorUnitary
  refine ⟨hD.mul_mul_conjTranspose_same V, ?_⟩
  change (V * D * Vᴴ).trace = 1
  rw [Matrix.trace_mul_cycle, hV_star, Matrix.one_mul, Matrix.trace_diagonal]
  have hsum : ∑ i : Fin r, x i = 1 := by simpa using hx.2
  calc ∑ i : Fin r, (x i : ℂ)
      = ((∑ i : Fin r, x i : ℝ) : ℂ) := by push_cast; rfl
    _ = 1 := by rw [hsum]; norm_num

private theorem norm_sq_sub_diagonal_eq {r : ℕ} (y : Fin r → ℝ) {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.PosSemidef) :
    ‖Matrix.diagonal (fun i ↦ (y i : ℂ)) - M‖ ^ 2 =
      2 * l2SqDist y (fun i ↦ (M i i).re) +
        ∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else Complex.normSq (M i j) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hterm (i j : Fin r) :
      Complex.normSq ((Matrix.diagonal (fun k ↦ (y k : ℂ)) - M) i j) =
        (if i = j then (y i - (M i i).re) ^ 2 else 0) +
          (if i = j then 0 else Complex.normSq (M i j)) := by
    by_cases hij : i = j
    · subst hij
      have him : (M i i).im = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).2.symm
      have hreal : M i i = ((M i i).re : ℂ) := Complex.ext rfl him
      simp only [↓reduceIte, add_zero, Matrix.sub_apply, Matrix.diagonal_apply_eq]
      conv_lhs => rw [hreal]
      rw [← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
    · simp only [hij, ↓reduceIte, zero_add, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
        zero_sub, Complex.normSq_neg]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [l2SqDist, Finset.mul_sum]

/-- Global optimality and uniqueness of `projOmega2 hr Y hY`: for every `X ∈ omega2 r`,
`‖Y - projOmega2 hr Y hY‖ ≤ ‖Y - X‖`, with equality if and only if `X = projOmega2 hr Y hY`. -/
theorem projOmega2_unique_min {r : ℕ} (hr : 0 < r) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY : Y.IsHermitian) {X : Matrix (Fin r) (Fin r) ℂ} (hX : X ∈ omega2 r) :
    ‖Y - projOmega2 hr Y hY‖ ≤ ‖Y - X‖ ∧
      (‖Y - X‖ = ‖Y - projOmega2 hr Y hY‖ ↔ X = projOmega2 hr Y hY) := by
  let V : Matrix (Fin r) (Fin r) ℂ := hY.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup (Fin r) ℂ := hY.eigenvectorUnitary.2
  have hV_star : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hV_mul_star : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hY.eigenvectorUnitary
  let y : Fin r → ℝ := hY.eigenvalues
  let x : Fin r → ℝ := projOmega1 (fun _ ↦ 1) y
  let Sy : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (y i : ℂ)
  let Sx : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (x i : ℂ)
  have hY_spec : Y = V * Sy * Vᴴ := by
    simpa [V, Sy, y, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hY.spectral_theorem
  have hP_spec : projOmega2 hr Y hY = V * Sx * Vᴴ := projOmega2_def hr Y hY
  let M : Matrix (Fin r) (Fin r) ℂ := Vᴴ * X * V
  have hM_psd : M.PosSemidef := hX.1.conjTranspose_mul_mul_same V
  have hM_tr : M.trace = 1 := by
    dsimp [M]
    rw [Matrix.trace_mul_cycle, hV_mul_star, Matrix.one_mul, hX.2]
  have hconj_X : Vᴴ * (Y - X) * V = Sy - M := by
    calc Vᴴ * (Y - X) * V
        = Vᴴ * Y * V - Vᴴ * X * V := by noncomm_ring
      _ = Vᴴ * (V * Sy * Vᴴ) * V - M := by rw [hY_spec]
      _ = (Vᴴ * V) * Sy * (Vᴴ * V) - M := by noncomm_ring
      _ = Sy - M := by rw [hV_star, Matrix.one_mul, Matrix.mul_one]
  have hconj_P : Vᴴ * (Y - projOmega2 hr Y hY) * V = Sy - Sx := by
    calc Vᴴ * (Y - projOmega2 hr Y hY) * V
        = Vᴴ * Y * V - Vᴴ * projOmega2 hr Y hY * V := by noncomm_ring
      _ = Vᴴ * (V * Sy * Vᴴ) * V - Vᴴ * (V * Sx * Vᴴ) * V := by
            rw [hP_spec]
            conv_lhs => rw [hY_spec]
      _ = (Vᴴ * V) * Sy * (Vᴴ * V) - (Vᴴ * V) * Sx * (Vᴴ * V) := by noncomm_ring
      _ = Sy - Sx := by simp only [hV_star, Matrix.one_mul, Matrix.mul_one]
  have hnorm_X : ‖Y - X‖ ^ 2 = ‖Sy - M‖ ^ 2 := by
    rw [← Matrix.frobenius_norm_sq_conj_unitary V (Y - X) hV, hconj_X]
  have hnorm_P : ‖Y - projOmega2 hr Y hY‖ ^ 2 = ‖Sy - Sx‖ ^ 2 := by
    rw [← Matrix.frobenius_norm_sq_conj_unitary V (Y - projOmega2 hr Y hY) hV, hconj_P]
  let m : Fin r → ℝ := fun i ↦ (M i i).re
  have hm_mem : m ∈ omega1 (fun _ ↦ 1) := by
    refine ⟨fun i ↦ (Complex.nonneg_iff.mp (hM_psd.diag_nonneg (i := i))).1, ?_⟩
    have := congrArg Complex.re hM_tr
    simpa [m, Matrix.trace] using this
  have hnorm_Sx : ‖Sy - Sx‖ ^ 2 = 2 * l2SqDist y x := by
    have hdiag_diff : Sy - Sx = Matrix.diagonal fun i ↦ ((y i - x i : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Sy, Sx]
      · simp [Sy, Sx, hij]
    rw [hdiag_diff, Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hterm (i j : Fin r) :
        Complex.normSq ((Matrix.diagonal fun k ↦ ((y k - x k : ℝ) : ℂ)) i j) =
          if i = j then (y i - x i) ^ 2 else 0 := by
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
        rw [Complex.normSq_ofReal, sq]
      · simp [hij]
    simp_rw [hterm]
    simp [l2SqDist, Finset.mul_sum]
  have hnorm_M := norm_sq_sub_diagonal_eq y hM_psd
  have hdist_le : l2SqDist y x ≤ l2SqDist y m :=
    projOmega1_le hr (fun _ ↦ one_pos) y hm_mem
  have hoff_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else Complex.normSq (M i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact le_rfl
      · exact Complex.normSq_nonneg _
  have hsq_le : ‖Y - projOmega2 hr Y hY‖ ^ 2 ≤ ‖Y - X‖ ^ 2 := by
    rw [hnorm_P, hnorm_X, hnorm_Sx, hnorm_M]
    linarith
  have hle : ‖Y - projOmega2 hr Y hY‖ ≤ ‖Y - X‖ :=
    le_of_sq_le_sq hsq_le (norm_nonneg _)
  refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hsq_eq : ‖Sy - M‖ ^ 2 = ‖Sy - Sx‖ ^ 2 := by
    rw [← hnorm_X, ← hnorm_P, heq]
  rw [hnorm_M, hnorm_Sx] at hsq_eq
  have hm_dist_eq : l2SqDist y m = l2SqDist y x := by linarith
  have hm_eq_x : m = x := by
    symm
    refine (projOmega1_eq_iff hr (fun _ ↦ one_pos) y m).mpr ⟨hm_mem, fun z hz ↦ ?_⟩
    rw [hm_dist_eq]
    exact projOmega1_le hr (fun _ ↦ one_pos) y hz
  have hterm_nn (i j : Fin r) :
      0 ≤ (if i = j then (0 : ℝ) else Complex.normSq (M i j)) := by
    split_ifs
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  have hoff_zero :
      (∑ i : Fin r, ∑ j : Fin r, if i = j then 0 else Complex.normSq (M i j)) = 0 := by
    linarith
  have hoff_i : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (∑ j : Fin r, if i = j then 0 else Complex.normSq (M i j)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nn i j).mp hoff_zero
  have hoff_ij : ∀ i j : Fin r, i ≠ j → M i j = 0 := by
    intro i j hij
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k).mp
      (hoff_i i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simp only [hij, ↓reduceIte] at hj
    exact Complex.normSq_eq_zero.mp hj
  have hM_eq : M = Sx := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have him : (M i i).im = 0 := (Complex.nonneg_iff.mp (hM_psd.diag_nonneg (i := i))).2.symm
      have hre : (M i i).re = x i := congrFun hm_eq_x i
      simp only [Sx, Matrix.diagonal_apply_eq]
      exact Complex.ext hre him
    · simp [Sx, hij, hoff_ij i j hij]
  calc X = 1 * X * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (V * Vᴴ) * X * (V * Vᴴ) := by rw [hV_mul_star]
    _ = V * (Vᴴ * X * V) * Vᴴ := by noncomm_ring
    _ = V * M * Vᴴ := rfl
    _ = V * Sx * Vᴴ := by rw [hM_eq]
    _ = projOmega2 hr Y hY := hP_spec.symm

/-- Frobenius distance optimality of `projOmega2 hr Y hY` over `omega2 r`. -/
theorem projOmega2_norm_le {r : ℕ} (hr : 0 < r) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY : Y.IsHermitian) {X : Matrix (Fin r) (Fin r) ℂ} (hX : X ∈ omega2 r) :
    ‖Y - projOmega2 hr Y hY‖ ≤ ‖Y - X‖ :=
  (projOmega2_unique_min hr hY hX).1

/-- Frobenius distance uniqueness characterization of `projOmega2 hr Y hY` on `omega2 r`. -/
theorem projOmega2_norm_eq_iff {r : ℕ} (hr : 0 < r) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY : Y.IsHermitian) {X : Matrix (Fin r) (Fin r) ℂ} (hX : X ∈ omega2 r) :
    ‖Y - X‖ = ‖Y - projOmega2 hr Y hY‖ ↔ X = projOmega2 hr Y hY :=
  (projOmega2_unique_min hr hY hX).2

/-- Existence and uniqueness of the Frobenius projection onto `omega2 r` for any Hermitian matrix
when `0 < r`. -/
theorem existsUnique_projOmega2 {r : ℕ} (hr : 0 < r) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY : Y.IsHermitian) :
    ∃! X : Matrix (Fin r) (Fin r) ℂ, X ∈ omega2 r ∧ ∀ Z ∈ omega2 r, ‖Y - X‖ ≤ ‖Y - Z‖ :=
  ⟨projOmega2 hr Y hY, ⟨projOmega2_mem hr Y hY, fun _ hZ ↦ (projOmega2_unique_min hr hY hZ).1⟩,
    fun X ⟨hX, hmin⟩ ↦ by
      have hle1 := (projOmega2_unique_min hr hY hX).1
      have hle2 := hmin _ (projOmega2_mem hr Y hY)
      exact (projOmega2_unique_min hr hY hX).2.mp (le_antisymm hle2 hle1)⟩

/-- Concrete `Fin 2` non-vacuity witness for `projOmega2`: for the indefinite diagonal Hermitian
matrix `diag(3, -1)`, `projOmega2` evaluates to `diag(1, 0)`. -/
theorem projOmega2_witness_fin_two :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3, -1]
    have hY : Y.IsHermitian := by
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
      fin_cases i <;> simp
    projOmega2 (by decide) Y hY = Matrix.diagonal ![1, 0] := by
  intro Y hY
  symm
  have hX_mem : Matrix.diagonal ![(1 : ℂ), 0] ∈ omega2 2 := by
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  have hmin : ∀ Z ∈ omega2 2, ‖Y - Matrix.diagonal ![(1 : ℂ), 0]‖ ≤ ‖Y - Z‖ := by
    intro Z hZ
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    let a : ℝ := (Z 0 0).re
    have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hZ.1.diag_nonneg (i := 0))).1
    have hb0 : 0 ≤ (Z 1 1).re := (Complex.nonneg_iff.mp (hZ.1.diag_nonneg (i := 1))).1
    have hsum : a + (Z 1 1).re = 1 := by
      have := congrArg Complex.re hZ.2
      simpa [a, Matrix.trace, Fin.sum_univ_two] using this
    have ha1 : a ≤ 1 := by linarith
    have him0 : (Z 0 0).im = 0 := (Complex.nonneg_iff.mp (hZ.1.diag_nonneg (i := 0))).2.symm
    have him1 : (Z 1 1).im = 0 := (Complex.nonneg_iff.mp (hZ.1.diag_nonneg (i := 1))).2.symm
    have h00 : Z 0 0 = (a : ℂ) := Complex.ext rfl him0
    have h11 : Z 1 1 = ((1 - a : ℝ) : ℂ) := Complex.ext (by dsimp [a]; linarith) him1
    have hLHS : ‖Y - Matrix.diagonal ![(1 : ℂ), 0]‖ ^ 2 = 5 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
      simp [Y, Fin.sum_univ_two]
      norm_num
    have hRHS : ‖Y - Z‖ ^ 2 ≥ (3 - a) ^ 2 + (-1 - (1 - a)) ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.sub_apply, Y]
      have hd0 : Complex.normSq ((Matrix.diagonal ![(3 : ℂ), -1] 0 0) - Z 0 0) = (3 - a) ^ 2 := by
        simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
        rw [h00, show (3 : ℂ) - (a : ℂ) = ((3 - a : ℝ) : ℂ) by push_cast; ring,
          Complex.normSq_ofReal, sq]
      have hd1 : Complex.normSq ((Matrix.diagonal ![(3 : ℂ), -1] 1 1) - Z 1 1) =
          (-1 - (1 - a)) ^ 2 := by
        simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h11, show (-1 : ℂ) - ((1 - a : ℝ) : ℂ) = ((-1 - (1 - a) : ℝ) : ℂ) by push_cast; ring,
          Complex.normSq_ofReal, sq]
      rw [hd0, hd1]
      linarith [Complex.normSq_nonneg ((Matrix.diagonal ![(3 : ℂ), -1] 0 1) - Z 0 1),
        Complex.normSq_nonneg ((Matrix.diagonal ![(3 : ℂ), -1] 1 0) - Z 1 0)]
    rw [hLHS]
    nlinarith
  have heq : ‖Y - Matrix.diagonal ![(1 : ℂ), 0]‖ = ‖Y - projOmega2 (by decide) Y hY‖ :=
    le_antisymm (hmin _ (projOmega2_mem (by decide) Y hY))
      (projOmega2_unique_min (by decide) hY hX_mem).1
  exact (projOmega2_unique_min (by decide) hY hX_mem).2.mp heq

end Omega2

end Papers.arxiv_2109_00779
