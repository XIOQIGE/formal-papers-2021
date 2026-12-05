/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02254.UpperBound
public import Papers.arxiv_2103_02254.LowerBound

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.SpecialFunctions.Integrability.PosLog

/-!
# Section 7.1 — Finite-Order Lattice Pole-Series Examples

Formalization of Section 7.1 (`Theorem 7.1` / `\label{prop ex1}`, `Claim 7.2` /
`\label{c220210218}`, `Claim 7.3` / `\label{c120210218}`, and `Claim 7.4`) of Volker Mayer and
Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of class $\mathcal{B}$
meromorphic functions* (`arXiv:2103.02254`, `main.tex`), built on
`Papers.«arxiv-2103.02254».UpperBound` and `Papers.«arxiv-2103.02254».LowerBound`.

## Main declarations

* `Papers.«arxiv-2103.02254».latticePole`, `Papers.«arxiv-2103.02254».latticeIndexSet`,
  `Papers.«arxiv-2103.02254».latticePoleSeries`, `Papers.«arxiv-2103.02254».latticeGoodSet`
* `Papers.«arxiv-2103.02254».exists_lattice_threshold`,
  `Papers.«arxiv-2103.02254».exists_lattice_threshold_exp`
* `Papers.«arxiv-2103.02254».claim7_2`, `Papers.«arxiv-2103.02254».claim7_3`,
  `Papers.«arxiv-2103.02254».claim7_4`
* `Papers.«arxiv-2103.02254».nevanlinnaOrder_latticePoleSeries`
* `Papers.«arxiv-2103.02254».lattice_maxPoleMultiplicityLimsup`,
  `Papers.«arxiv-2103.02254».lattice_poleSeriesSummable_iff`
* `Papers.«arxiv-2103.02254».poleSeriesCriticalExponent_lattice_case1`,
  `Papers.«arxiv-2103.02254».poleSeriesCriticalExponent_lattice_case2`,
  `Papers.«arxiv-2103.02254».not_poleSeriesSummable_lattice_case1`,
  `Papers.«arxiv-2103.02254».not_poleSeriesSummable_lattice_case2`
* `Papers.«arxiv-2103.02254».theorem7_1`, `Papers.«arxiv-2103.02254».theorem7_1_case1`,
  `Papers.«arxiv-2103.02254».theorem7_1_case2`,
  `Papers.«arxiv-2103.02254».exists_finiteOrder_dimH_zero`

## Source correspondence

Corresponds to `main.tex` Section 7.1 (lines 1429–1567):
* `\label{37}`: `exists_lattice_threshold`, `exists_lattice_threshold_exp`.
* `\label{c220210218}` (`Claim 7.2`): `claim7_2`.
* `\label{c120210218}` (`Claim 7.3`): `claim7_3`.
* Unlabelled `Claim 7.4`: `claim7_4`.
* `\label{prop ex1}` (`Theorem 7.1`): `nevanlinnaOrder_latticePoleSeries`,
  `poleSeriesCriticalExponent_lattice_case1`, `poleSeriesCriticalExponent_lattice_case2`,
  `theorem7_1`, `theorem7_1_case1`, `theorem7_1_case2`, `exists_finiteOrder_dimH_zero`.
* Unlabelled `Remark 7.5` (`main.tex:1562–1567`, divergence at $\delta$):
  `not_poleSeriesSummable_lattice_case1`, `not_poleSeriesSummable_lattice_case2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric OnePoint Real Set Topology ValueDistribution
open scoped ENNReal NNReal Topology

/-! ### Section 1: Lattice Poles, Index Set, Series, and Good Set -/

section LatticeBasics

/-- Lattice pole $a_{j,k} := j + i k \in \mathbb{C}$ for $(j, k) \in \mathbb{Z}^2$. -/
def latticePole (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- Definitional formula for `latticePole`. -/
theorem latticePole_def (p : ℤ × ℤ) : latticePole p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by rfl

/-- Real part of `latticePole p`. -/
@[simp] theorem latticePole_re (p : ℤ × ℤ) : (latticePole p).re = (p.1 : ℝ) := by simp [latticePole]

/-- Imaginary part of `latticePole p`. -/
@[simp] theorem latticePole_im (p : ℤ × ℤ) : (latticePole p).im = (p.2 : ℝ) := by simp [latticePole]

/-- `latticePole` is injective on `ℤ × ℤ`. -/
theorem latticePole_injective : Function.Injective latticePole := fun p q h ↦
  Prod.ext (by exact_mod_cast (by simpa using congrArg Complex.re h : (p.1 : ℝ) = q.1))
    (by exact_mod_cast (by simpa using congrArg Complex.im h : (p.2 : ℝ) = q.2))

/-- Squared Euclidean norm of `latticePole p`. -/
theorem norm_latticePole_sq (p : ℤ × ℤ) : ‖latticePole p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [latticePole, sq]

/-- Distinct lattice poles are at Euclidean distance at least `1`. -/
theorem norm_latticePole_sub_ge_one {p q : ℤ × ℤ} (h : p ≠ q) :
    1 ≤ ‖latticePole p - latticePole q‖ := by
  have hsq : ‖latticePole p - latticePole q‖ ^ 2 =
      ((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [latticePole, sq]
  have hsq_ne : ∀ z : ℤ, z ≠ 0 → (1 : ℝ) ≤ (z : ℝ) ^ 2 := fun z hz ↦ by
    have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    nlinarith [sq_abs (z : ℝ)]
  have hge1 : (1 : ℝ) ≤ ((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2 - q.2 : ℤ) : ℝ) ^ 2 := by
    by_cases h1 : p.1 = q.1
    · linarith [hsq_ne _ (sub_ne_zero.mpr fun h2 ↦ h (Prod.ext h1 h2)),
        sq_nonneg ((p.1 - q.1 : ℤ) : ℝ)]
    · linarith [hsq_ne _ (sub_ne_zero.mpr h1), sq_nonneg ((p.2 - q.2 : ℤ) : ℝ)]
  nlinarith [norm_nonneg (latticePole p - latticePole q)]

/-- Truncated lattice index set
$\mathbb{Z}_N^2 := \{(j, k) \in \mathbb{Z}^2 \mid |j|, |k| \ge N\}$. -/
def latticeIndexSet (N : ℕ) : Set (ℤ × ℤ) := {p : ℤ × ℤ | (N : ℤ) ≤ |p.1| ∧ (N : ℤ) ≤ |p.2|}

/-- Definitional formula for `latticeIndexSet`. -/
theorem latticeIndexSet_def (N : ℕ) :
    latticeIndexSet N = {p : ℤ × ℤ | (N : ℤ) ≤ |p.1| ∧ (N : ℤ) ≤ |p.2|} := by rfl

/-- Membership characterization for `latticeIndexSet`. -/
@[simp, grind =]
theorem mem_latticeIndexSet_iff {N : ℕ} {p : ℤ × ℤ} :
    p ∈ latticeIndexSet N ↔ (N : ℤ) ≤ |p.1| ∧ (N : ℤ) ≤ |p.2| := by rfl

/-- `latticeIndexSet N` is infinite for every `N : ℕ`. -/
theorem latticeIndexSet_infinite (N : ℕ) : (latticeIndexSet N).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n : ℤ) + N, (n : ℤ) + N))
    (fun m n h ↦ by have h1 : (m : ℤ) + N = (n : ℤ) + N := congrArg Prod.fst h; omega)
    (fun n ↦ by
      simp only [mem_latticeIndexSet_iff]
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + N)]
      omega)

/-- Every `p ∈ latticeIndexSet N` satisfies `√2 * N ≤ ‖latticePole p‖`. -/
theorem sqrt_two_mul_le_norm_latticePole {N : ℕ} {p : ℤ × ℤ} (hp : p ∈ latticeIndexSet N) :
    Real.sqrt 2 * (N : ℝ) ≤ ‖latticePole p‖ := by
  have h1 : (N : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast hp.1
  have h2 : (N : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast hp.2
  have hsq : (Real.sqrt 2 * (N : ℝ)) ^ 2 ≤ ‖latticePole p‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_latticePole_sq]
    nlinarith [sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)]
  nlinarith [Real.sqrt_nonneg 2, norm_nonneg (latticePole p)]

/-- Every `p ∈ latticeIndexSet N` with `N ≥ 1` has `1 < ‖latticePole p‖`. -/
theorem one_lt_norm_latticePole {N : ℕ} (hN : 1 ≤ N) {p : ℤ × ℤ} (hp : p ∈ latticeIndexSet N) :
    1 < ‖latticePole p‖ :=
  (by rw [Real.lt_sqrt zero_le_one]; norm_num : (1 : ℝ) < Real.sqrt 2).trans_le
    ((le_mul_of_one_le_right (Real.sqrt_nonneg 2) (Nat.one_le_cast.mpr hN)).trans
      (sqrt_two_mul_le_norm_latticePole hp))

/-- Every `p ∈ latticeIndexSet N` with `N ≥ 1` gives a nonzero pole `latticePole p ≠ 0`. -/
theorem latticePole_ne_zero {N : ℕ} (hN : 1 ≤ N) {p : ℤ × ℤ} (hp : p ∈ latticeIndexSet N) :
    latticePole p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (one_lt_norm_latticePole hN hp))

/-- Finite-order lattice pole series
$f(z) := \sum_{(j,k) \in \mathbb{Z}_N^2} (b_{j,k} / (z - a_{j,k}))^M$ of Section 7.1. -/
noncomputable def latticePoleSeries (N M : ℕ) (b : ℤ × ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑' p : latticeIndexSet N, ((b p.1 : ℂ) / (z - latticePole p.1)) ^ M

/-- Definitional formula for `latticePoleSeries`. -/
theorem latticePoleSeries_def (N M : ℕ) (b : ℤ × ℤ → ℝ) (z : ℂ) :
    latticePoleSeries N M b z =
      ∑' p : latticeIndexSet N, ((b p.1 : ℂ) / (z - latticePole p.1)) ^ M := by rfl

/-- Good region $\mathcal{U} := \bigcap_{(j,k) \in \mathbb{Z}_N^2} \mathbb{D}(a_{j,k}, b_{j,k})^c$
outside all pole disks. -/
noncomputable def latticeGoodSet (N : ℕ) (b : ℤ × ℤ → ℝ) : Set ℂ :=
  ⋂ p ∈ latticeIndexSet N, (Metric.ball (latticePole p) (b p))ᶜ

/-- Definitional formula for `latticeGoodSet`. -/
theorem latticeGoodSet_def (N : ℕ) (b : ℤ × ℤ → ℝ) :
    latticeGoodSet N b = ⋂ p ∈ latticeIndexSet N, (Metric.ball (latticePole p) (b p))ᶜ := by rfl

/-- Membership characterization for `latticeGoodSet`. -/
@[simp, grind =]
theorem mem_latticeGoodSet_iff {N : ℕ} {b : ℤ × ℤ → ℝ} {z : ℂ} :
    z ∈ latticeGoodSet N b ↔ ∀ p ∈ latticeIndexSet N, b p ≤ ‖z - latticePole p‖ := by
  simp [latticeGoodSet, Metric.mem_ball, dist_eq_norm]

end LatticeBasics

/-! ### Section 2: Lattice `p`-Series Convergence, Divergence, and Threshold Existence -/

section LatticeSeries

private def latticeShell (p : ℤ × ℤ) : ℕ := max p.1.natAbs p.2.natAbs

private def latticeBox (K : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)

private lemma mem_latticeBox_of_shell_le {p : ℤ × ℤ} {K : ℕ} (h : latticeShell p ≤ K) :
    p ∈ latticeBox K := by
  have h1 : -(K : ℤ) ≤ p.1 ∧ p.1 ≤ (K : ℤ) := by
    have := (le_max_left p.1.natAbs p.2.natAbs).trans h; omega
  have h2 : -(K : ℤ) ≤ p.2 ∧ p.2 ≤ (K : ℤ) := by
    have := (le_max_right p.1.natAbs p.2.natAbs).trans h; omega
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_Icc.mpr h2⟩

private lemma card_latticeBox (K : ℕ) : (latticeBox K).card = (2 * K + 1) ^ 2 := by
  have hI : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
  rw [latticeBox, Finset.card_product, hI, sq]

private lemma latticeShell_le_norm (p : ℤ × ℤ) : (latticeShell p : ℝ) ≤ ‖latticePole p‖ := by
  have hsq : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z ↦ by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hm : (latticeShell p : ℝ) ^ 2 ≤ ‖latticePole p‖ ^ 2 := by
    rw [norm_latticePole_sq, ← hsq p.1, ← hsq p.2]; dsimp [latticeShell]
    rcases le_total p.1.natAbs p.2.natAbs with hle | hle
    · rw [max_eq_right hle]; linarith [sq_nonneg (p.1.natAbs : ℝ)]
    · rw [max_eq_left hle]; linarith [sq_nonneg (p.2.natAbs : ℝ)]
  nlinarith [norm_nonneg (latticePole p)]

private lemma latticeShell_ge_of_mem {N : ℕ} {p : ℤ × ℤ} (hp : p ∈ latticeIndexSet N) :
    N ≤ latticeShell p := by
  have h1 : (N : ℤ) ≤ (p.1.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact hp.1
  exact (by omega : N ≤ p.1.natAbs).trans (le_max_left _ _)

private lemma card_filter_latticeShell_le {N : ℕ} (u : Finset (latticeIndexSet N)) (n : ℕ)
    (hn : 1 ≤ n) : (u.filter (fun p ↦ latticeShell p.1 = n)).card ≤ 12 * n := by
  let I : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let B : Finset (ℤ × ℤ) := ({(n : ℤ), -(n : ℤ)} ×ˢ I) ∪ (I ×ˢ {(n : ℤ), -(n : ℤ)})
  have hsub : (u.filter (fun p ↦ latticeShell p.1 = n)).image Subtype.val ⊆ B := by
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hsh : max p.1.1.natAbs p.1.2.natAbs = n := (Finset.mem_filter.mp hp).2
    have h1 : p.1.1.natAbs ≤ n := hsh ▸ le_max_left _ _
    have h2 : p.1.2.natAbs ≤ n := hsh ▸ le_max_right _ _
    rcases max_choice p.1.1.natAbs p.1.2.natAbs with hm | hm
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega,
          Finset.mem_Icc.mpr (by omega)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (by omega),
          by simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩)
  have hI : I.card = 2 * n + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have hpair : ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hu := Finset.card_union_le ({(n : ℤ), -(n : ℤ)} ×ˢ I) (I ×ˢ {(n : ℤ), -(n : ℤ)})
  rw [Finset.card_product, Finset.card_product, hI] at hu
  calc (u.filter (fun p ↦ latticeShell p.1 = n)).card
      = ((u.filter (fun p ↦ latticeShell p.1 = n)).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.coe_injective).symm
    _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ 12 * n := by nlinarith

private lemma lattice_rpow_sum_le_tail {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 2 < s) :
    Summable (fun p : latticeIndexSet N ↦ ‖latticePole p.1‖ ^ (-s)) ∧
      ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-s) ≤
        ∑' k : ℕ, 12 * ((k + N : ℕ) : ℝ) ^ (-(s - 1)) := by
  have hbase : Summable (fun n : ℕ ↦ 12 * (n : ℝ) ^ (-(s - 1))) :=
    ((Real.summable_nat_rpow_inv (p := s - 1)).mpr (by linarith)).mul_left 12 |>.congr fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have htail := (summable_nat_add_iff N).mpr hbase
  have hfin_le : ∀ u : Finset (latticeIndexSet N), ∑ p ∈ u, ‖latticePole p.1‖ ^ (-s) ≤
      ∑' k : ℕ, 12 * ((k + N : ℕ) : ℝ) ^ (-(s - 1)) := fun u ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (t := u.image (fun p ↦ latticeShell p.1 - N))
      (fun _ hp ↦ Finset.mem_image_of_mem _ hp)]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (htail.sum_le_tsum _ fun _ _ ↦ by positivity)
    have hkn : 1 ≤ k + N := by omega
    have hkn_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.mpr hkn
    have hfilt : u.filter (fun p ↦ latticeShell p.1 - N = k) =
        u.filter (fun p ↦ latticeShell p.1 = k + N) := by
      ext p; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      have := latticeShell_ge_of_mem p.2; omega
    rw [hfilt]
    calc ∑ p ∈ u.filter (fun p ↦ latticeShell p.1 = k + N), ‖latticePole p.1‖ ^ (-s)
        ≤ ∑ _ ∈ u.filter (fun p ↦ latticeShell p.1 = k + N), ((k + N : ℕ) : ℝ) ^ (-s) :=
          Finset.sum_le_sum fun p hp ↦ Real.rpow_le_rpow_of_nonpos hkn_pos
            ((Finset.mem_filter.mp hp).2 ▸ latticeShell_le_norm p.1) (by linarith)
      _ = ((u.filter (fun p ↦ latticeShell p.1 = k + N)).card : ℝ) * ((k + N : ℕ) : ℝ) ^ (-s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * ((k + N : ℕ) : ℝ)) * ((k + N : ℕ) : ℝ) ^ (-s) := by
          gcongr; exact_mod_cast card_filter_latticeShell_le u (k + N) hkn
      _ = 12 * ((k + N : ℕ) : ℝ) ^ (-(s - 1)) := by
          rw [mul_assoc, show ((k + N : ℕ) : ℝ) * ((k + N : ℕ) : ℝ) ^ (-s) =
            ((k + N : ℕ) : ℝ) ^ (1 : ℝ) * ((k + N : ℕ) : ℝ) ^ (-s) by rw [Real.rpow_one],
            ← Real.rpow_add hkn_pos]; congr 2; ring
  have hsum := summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

/-- For `N ≥ 1` and `s > 2`, `∑_{p ∈ ℤ_N^2} ‖latticePole p‖ ^ (-s)` converges. -/
theorem summable_norm_latticePole_rpow_neg {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 2 < s) :
    Summable (fun p : latticeIndexSet N ↦ ‖latticePole p.1‖ ^ (-s)) :=
  (lattice_rpow_sum_le_tail hN hs).1

/-- For `N ≥ 1` and `s ≤ 2`, `∑_{p ∈ ℤ_N^2} ‖latticePole p‖ ^ (-s)` diverges. -/
theorem not_summable_norm_latticePole_rpow_neg {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≤ 2) :
    ¬ Summable (fun p : latticeIndexSet N ↦ ‖latticePole p.1‖ ^ (-s)) := by
  intro hsum
  have hsum2 : Summable (fun p : latticeIndexSet N ↦ ‖latticePole p.1‖ ^ (-2 : ℝ)) :=
    hsum.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun p ↦
      Real.rpow_le_rpow_of_exponent_le (one_lt_norm_latticePole hN p.2).le (by linarith)
  let idx : (Σ _ : ℕ, ℕ) → latticeIndexSet N := fun x ↦
    ⟨(((x.2 + N : ℕ) : ℤ), ((x.1 + 2 * N : ℕ) : ℤ)), by
      simp only [mem_latticeIndexSet_iff]
      rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
      omega⟩
  have hidx_inj : Function.Injective idx := fun x y h ↦ by
    have h1 : (((x.2 + N : ℕ) : ℤ)) = ((y.2 + N : ℕ) : ℤ) :=
      congrArg (fun p : latticeIndexSet N ↦ p.1.1) h
    have h2 : (((x.1 + 2 * N : ℕ) : ℤ)) = ((y.1 + 2 * N : ℕ) : ℤ) :=
      congrArg (fun p : latticeIndexSet N ↦ p.1.2) h
    exact Sigma.ext (by omega) (heq_of_eq (by omega))
  have hharm_le : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((k + 2 * N : ℕ) : ℝ)⁻¹ ≤
      4 * ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-2 : ℝ) := fun m ↦ by
    let F : Finset (Σ _ : ℕ, ℕ) := (Finset.range m).sigma fun k ↦ Finset.range (k + N + 1)
    have hstep : (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, ((k + 2 * N : ℕ) : ℝ)⁻¹ ≤
        ∑ x ∈ F, ‖latticePole (idx x).1‖ ^ (-2 : ℝ) := by
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_pos : (0 : ℝ) < ((k + 2 * N : ℕ) : ℝ) := by positivity
      have hlow : (1 / 4 : ℝ) * ((k + 2 * N : ℕ) : ℝ)⁻¹ ≤
          ((k + N + 1 : ℕ) : ℝ) * (2 * ((k + 2 * N : ℕ) : ℝ) ^ 2)⁻¹ := by
        have : ((k + 2 * N : ℕ) : ℝ) ≤ 2 * ((k + N + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [inv_eq_one_div, inv_eq_one_div]; field_simp [hk_pos.ne']; nlinarith
      have hsum_c : ((k + N + 1 : ℕ) : ℝ) * (2 * ((k + 2 * N : ℕ) : ℝ) ^ 2)⁻¹ =
          ∑ _ ∈ Finset.range (k + N + 1), (2 * ((k + 2 * N : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (hlow.trans_eq hsum_c).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hsq_le : ‖latticePole (idx ⟨k, j⟩).1‖ ^ 2 ≤ 2 * ((k + 2 * N : ℕ) : ℝ) ^ 2 := by
        rw [norm_latticePole_sq]
        have hj_le : (j : ℝ) ≤ (k : ℝ) + N := by
          exact_mod_cast (show j ≤ k + N by rw [Finset.mem_range] at hj; omega)
        dsimp [idx]; push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) N]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast]
      exact inv_anti₀
        (sq_pos_of_pos (zero_lt_one.trans (one_lt_norm_latticePole hN (idx _).2))) hsq_le
    have hF_le : ∑ x ∈ F, ‖latticePole (idx x).1‖ ^ (-2 : ℝ) ≤
        ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-2 : ℝ) := by
      rw [← Finset.sum_image (f := fun p : latticeIndexSet N ↦ ‖latticePole p.1‖ ^ (-2 : ℝ))
        (fun _ _ _ _ h ↦ hidx_inj h)]
      exact hsum2.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    linarith
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (2 * N)).mp
    (summable_of_sum_range_le (fun _ ↦ by positivity) hharm_le))

/-- Existence of a lattice cutoff `N ≥ 1` satisfying `\label{37}`:
$\sum_{(j,k) \in \mathbb{Z}_N^2} |a_{j,k}|^{-\alpha M} \le 2^{-(M+1)}$. -/
theorem exists_lattice_threshold {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α) :
    ∃ N : ℕ, 1 ≤ N ∧
      Summable (fun p : latticeIndexSet N ↦ ‖latticePole p.1‖ ^ (-(α * (M : ℝ)))) ∧
      ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1) := by
  have hs : 2 < α * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mp hα
  let g : ℕ → ℝ := fun n ↦ 12 * (n : ℝ) ^ (-(α * (M : ℝ) - 1))
  have hbase : Summable g :=
    ((Real.summable_nat_rpow_inv (p := α * (M : ℝ) - 1)).mpr (by linarith)).mul_left 12
      |>.congr fun n ↦ by dsimp [g]; rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have h0 : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, g n) - ∑ n ∈ Finset.range N, g n) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, g n)).sub
      hbase.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, g (k + N)) atTop (𝓝 0) :=
    h0.congr fun N ↦ by linarith [hbase.sum_add_tsum_nat_add N]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (ge_mem_nhds (by positivity :
    (0 : ℝ) < (2 : ℝ)⁻¹ ^ (M + 1))))
  have htail := lattice_rpow_sum_le_tail (le_max_left 1 N₀) hs
  exact ⟨max 1 N₀, le_max_left _ _, htail.1, htail.2.trans (hN₀ _ (le_max_right _ _))⟩

/-- Existence of a lattice cutoff `N ≥ 1` satisfying both `\label{37}` and
`Real.exp (-‖latticePole p‖) ≤ ‖latticePole p‖ ^ (-α)` on `latticeIndexSet N`. -/
theorem exists_lattice_threshold_exp {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ p ∈ latticeIndexSet N,
        0 < Real.exp (-‖latticePole p‖) ∧ Real.exp (-‖latticePole p‖) ≤ ‖latticePole p‖ ^ (-α)) ∧
      ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1) := by
  have hs : 2 < α * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mp hα
  obtain ⟨N₁, hN₁, hsum1, hle1⟩ := exists_lattice_threshold hM hα
  let k : ℕ := ⌈α⌉₊ + 1
  let N : ℕ := max N₁ k.factorial
  have hN1 : 1 ≤ N := hN₁.trans (le_max_left _ _)
  have hsub : latticeIndexSet N ⊆ latticeIndexSet N₁ := fun p hp ↦
    ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans hp.1,
     (Int.ofNat_le.mpr (le_max_left _ _)).trans hp.2⟩
  refine ⟨N, hN1, fun p hp ↦ ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · set x := ‖latticePole p‖
    have hx1 : 1 < x := one_lt_norm_latticePole hN1 hp
    have hx_fact : (k.factorial : ℝ) ≤ x := by
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
      have hNx : (N : ℝ) ≤ x := (by nlinarith : (N : ℝ) ≤ Real.sqrt 2 * N).trans
        (sqrt_two_mul_le_norm_latticePole hp)
      exact (Nat.cast_le.mpr (le_max_right N₁ k.factorial)).trans hNx
    have hrpow : x ^ α ≤ x ^ (⌈α⌉₊ : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil α)
    have hpow : x ^ (⌈α⌉₊ : ℕ) ≤ Real.exp x := by
      have hmul : x ^ (⌈α⌉₊ : ℕ) * (k.factorial : ℝ) ≤ x ^ k := by
        rw [show x ^ k = x ^ (⌈α⌉₊ : ℕ) * x by dsimp [k]; rw [pow_succ]]
        exact mul_le_mul_of_nonneg_left hx_fact (by positivity)
      exact ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr hmul).trans
        (Real.pow_div_factorial_le_exp x (zero_le_one.trans hx1.le) k)
    rw [Real.exp_neg, Real.rpow_neg (zero_le_one.trans hx1.le)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) α) (hrpow.trans hpow)
  · refine ((summable_norm_latticePole_rpow_neg hN1 hs).tsum_le_of_sum_le fun u ↦ ?_).trans hle1
    rw [← Finset.sum_image (f := fun p : latticeIndexSet N₁ ↦ ‖latticePole p.1‖ ^ (-(α * (M : ℝ))))
      (g := Set.inclusion hsub) (fun _ _ _ _ h ↦ Set.inclusion_injective hsub h)]
    exact hsum1.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

end LatticeSeries

/-! ### Section 3: Meromorphicity, Poles, Multiplicity, Scale, and Derivative -/

section LatticeAnalytic

private noncomputable def latTerm (M : ℕ) (b : ℤ × ℤ → ℝ) (p : ℤ × ℤ) (z : ℂ) : ℂ :=
  ((b p : ℂ) / (z - latticePole p)) ^ M

private noncomputable def latDerivTerm (M : ℕ) (b : ℤ × ℤ → ℝ) (p : ℤ × ℤ) (z : ℂ) : ℂ :=
  -((M : ℂ) * (b p : ℂ) ^ M / (z - latticePole p) ^ (M + 1))

private lemma tsum_split_single {ι : Type*} [DecidableEq ι] {f : ι → ℂ} (i₀ : ι)
    (hrest : Summable (fun i ↦ if i = i₀ then (0 : ℂ) else f i)) :
    (∑' i, f i) = f i₀ + ∑' i, (if i = i₀ then 0 else f i) := by
  have h1 : (fun i ↦ (if i = i₀ then f i₀ else 0) + (if i = i₀ then 0 else f i)) = f := by
    ext i; split_ifs with h <;> [rw [h, add_zero]; rw [zero_add]]
  have h0 : Summable (fun i ↦ if i = i₀ then f i₀ else 0) :=
    summable_of_ne_finset_zero (s := {i₀}) fun i hi ↦ by simp [Finset.notMem_singleton.mp hi]
  conv_lhs => rw [← h1]
  rw [h0.tsum_add hrest, tsum_ite_eq]

private lemma hasDerivAt_latTerm {M : ℕ} (hM : 1 ≤ M) (b : ℤ × ℤ → ℝ) (p : ℤ × ℤ) {z : ℂ}
    (hz : z ≠ latticePole p) : HasDerivAt (latTerm M b p) (latDerivTerm M b p z) z := by
  have hne : z - latticePole p ≠ 0 := sub_ne_zero.mpr hz
  have h1 : HasDerivAt (fun w : ℂ ↦ (b p : ℂ) / (w - latticePole p))
      (-(b p : ℂ) / (z - latticePole p) ^ 2) z := by
    simpa [div_eq_mul_inv, neg_mul] using
      (((hasDerivAt_id z).sub_const (latticePole p)).inv hne).const_mul (b p : ℂ)
  refine (h1.pow M).congr_deriv ?_
  cases M with
  | zero => omega
  | succ m =>
    dsimp [latDerivTerm]; rw [div_pow, pow_succ, pow_succ]
    field_simp [hne]; ring

private lemma lattice_b_pow_le {N M : ℕ} {α : ℝ} {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    {p : ℤ × ℤ} (hp : p ∈ latticeIndexSet N) : b p ^ M ≤ ‖latticePole p‖ ^ (-(α * (M : ℝ))) :=
  calc b p ^ M ≤ (‖latticePole p‖ ^ (-α)) ^ M := pow_le_pow_left₀ (hb p hp).1.le (hb p hp).2 M
    _ = (‖latticePole p‖ ^ (-α)) ^ (M : ℝ) := (Real.rpow_natCast _ M).symm
    _ = ‖latticePole p‖ ^ (-(α * (M : ℝ))) := by rw [← Real.rpow_mul (norm_nonneg _), neg_mul]

private lemma lattice_b_lt_half {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1))
    {p : ℤ × ℤ} (hp : p ∈ latticeIndexSet N) : b p < 1 / 2 := by
  have hs : 2 < α * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mp hα
  have hpow : b p ^ M < (1 / 2 : ℝ) ^ M := by
    have h1 := (lattice_b_pow_le hb hp).trans
      (((summable_norm_latticePole_rpow_neg hN hs).le_tsum ⟨p, hp⟩
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans h37)
    have hlt : (2 : ℝ)⁻¹ ^ (M + 1) < (2 : ℝ)⁻¹ ^ M := by
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) M]
    rw [one_div]; exact h1.trans_lt hlt
  by_contra hge
  exact hpow.not_ge (pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) M)

private lemma lattice_dist_other_ge_half {p q : ℤ × ℤ} (hpq : q ≠ p) {z : ℂ}
    (hzp : ‖z - latticePole p‖ ≤ 1 / 2) : (1 / 2 : ℝ) ≤ ‖z - latticePole q‖ := by
  have htri : ‖latticePole q - latticePole p‖ ≤ ‖z - latticePole q‖ + ‖z - latticePole p‖ := by
    simpa [sub_sub_sub_cancel_left, add_comm] using
      norm_sub_le (z - latticePole p) (z - latticePole q)
  linarith [norm_latticePole_sub_ge_one hpq]

private lemma lattice_ball_disjoint {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1)) :
    (latticeIndexSet N).PairwiseDisjoint fun p ↦ Metric.ball (latticePole p) (b p) := by
  intro p hp q hq hpq
  change Disjoint _ _; rw [Set.disjoint_left]; intro z hzp hzq
  have h1 := (mem_ball_iff_norm.mp hzp).trans (lattice_b_lt_half hN hM hα hb h37 hp)
  have h2 := (mem_ball_iff_norm.mp hzq).trans (lattice_b_lt_half hN hM hα hb h37 hq)
  linarith [lattice_dist_other_ge_half (Ne.symm hpq) h1.le]

private lemma lattice_local_split {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α)) (z₀ : ℂ) :
    ∃ S : Finset (latticeIndexSet N),
      (∀ p : latticeIndexSet N, p ∉ S → 2 * (‖z₀‖ + 1) ≤ ‖latticePole p.1‖) ∧
      AnalyticOnNhd ℂ (fun w ↦ ∑' p : latticeIndexSet N, if p ∈ S then 0 else latTerm M b p.1 w)
        (Metric.ball z₀ 1) ∧
      (∀ w ∈ Metric.ball z₀ 1,
        latticePoleSeries N M b w = (∑ p ∈ S, latTerm M b p.1 w) +
          ∑' p : latticeIndexSet N, (if p ∈ S then 0 else latTerm M b p.1 w) ∧
        HasDerivAt (fun u ↦ ∑' p : latticeIndexSet N, if p ∈ S then 0 else latTerm M b p.1 u)
          (∑' p : latticeIndexSet N, if p ∈ S then 0 else latDerivTerm M b p.1 w) w ∧
        Summable (fun p : latticeIndexSet N ↦ if p ∈ S then 0 else latDerivTerm M b p.1 w)) := by
  classical
  have hs : 2 < α * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mp hα
  have hsum_maj := summable_norm_latticePole_rpow_neg hN hs
  let R : ℕ := ⌈2 * (‖z₀‖ + 1)⌉₊
  have hfin : {p : latticeIndexSet N | ‖latticePole p.1‖ < 2 * (‖z₀‖ + 1)}.Finite :=
    ((latticeBox R).finite_toSet.preimage Subtype.coe_injective.injOn).subset fun p hp ↦
      Finset.mem_coe.mpr <| mem_latticeBox_of_shell_le <| Nat.le_of_lt <| by
        exact_mod_cast (latticeShell_le_norm p.1).trans_lt (hp.trans_le (Nat.le_ceil _))
  let S : Finset (latticeIndexSet N) := hfin.toFinset
  have hS_out : ∀ p : latticeIndexSet N, p ∉ S → 2 * (‖z₀‖ + 1) ≤ ‖latticePole p.1‖ := fun p hp ↦
    le_of_not_gt (by simpa [S] using hp)
  have hdist_ge1 : ∀ p ∉ S, ∀ w ∈ Metric.ball z₀ 1, 1 ≤ ‖w - latticePole p.1‖ := fun p hp w hw ↦ by
    have h1 : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
    have htri := norm_sub_norm_le (latticePole p.1) w; rw [norm_sub_rev] at htri
    linarith [mem_ball_iff_norm.mp hw, hS_out p hp, norm_nonneg z₀]
  let g : latticeIndexSet N → ℂ → ℂ := fun p w ↦ if p ∈ S then 0 else latTerm M b p.1 w
  let g' : latticeIndexSet N → ℂ → ℂ := fun p w ↦ if p ∈ S then 0 else latDerivTerm M b p.1 w
  have hu_sum := hsum_maj.mul_left (M : ℝ)
  have hg_norm : ∀ p w, w ∈ Metric.ball z₀ 1 → ‖g p w‖ ≤ ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) := by
    intro p w hw; dsimp [g]; split_ifs with hp
    · rw [norm_zero]; exact Real.rpow_nonneg (norm_nonneg _) _
    · have hbp := (hb p.1 p.2).1.le
      rw [latTerm, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hbp]
      exact (pow_le_pow_left₀ (div_nonneg hbp (norm_nonneg _))
        (div_le_self hbp (hdist_ge1 p hp w hw)) M).trans (lattice_b_pow_le hb p.2)
  have hg'_norm : ∀ p w, w ∈ Metric.ball z₀ 1 →
      ‖g' p w‖ ≤ (M : ℝ) * ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) := by
    intro p w hw; dsimp [g']; split_ifs with hp
    · rw [norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hbp := (hb p.1 p.2).1.le
      rw [latDerivTerm, norm_neg, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hbp]
      exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbp M))
        (one_le_pow₀ (hdist_ge1 p hp w hw))).trans
          (mul_le_mul_of_nonneg_left (lattice_b_pow_le hb p.2) (Nat.cast_nonneg _))
  have hderiv : ∀ w ∈ Metric.ball z₀ 1,
      HasDerivAt (fun u ↦ ∑' p, g p u) (∑' p, g' p w) w := fun w hw ↦
    hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball (convex_ball z₀ 1).isPreconnected
      (fun p y hy ↦ by
        dsimp [g, g']; split_ifs with hp
        · exact hasDerivAt_const y (0 : ℂ)
        · exact hasDerivAt_latTerm hM b p.1 (sub_ne_zero.mp <| norm_pos_iff.mp <|
            zero_lt_one.trans_le (hdist_ge1 p hp y hy)))
      (fun p y hy ↦ hg'_norm p y hy) (mem_ball_self zero_lt_one)
      (Summable.of_norm_bounded hsum_maj (fun p ↦ hg_norm p z₀ (mem_ball_self zero_lt_one))) hw
  refine ⟨S, hS_out, DifferentiableOn.analyticOnNhd
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt) isOpen_ball,
    fun w hw ↦ ⟨?_, hderiv w hw, Summable.of_norm_bounded hu_sum (fun p ↦ hg'_norm p w hw)⟩⟩
  have hsum_g := Summable.of_norm_bounded hsum_maj (fun p ↦ hg_norm p w hw)
  have hsum_fin : Summable (fun p : latticeIndexSet N ↦ if p ∈ S then latTerm M b p.1 w else 0) :=
    summable_of_ne_finset_zero (s := S) fun p hp ↦ by simp [hp]
  have hadd : (fun p : latticeIndexSet N ↦ (if p ∈ S then latTerm M b p.1 w else 0) + g p w) =
      fun p ↦ latTerm M b p.1 w := by ext p; by_cases hp : p ∈ S <;> simp [g, hp]
  change (∑' p : latticeIndexSet N, latTerm M b p.1 w) = _
  conv_lhs => rw [← hadd]
  rw [hsum_fin.tsum_add hsum_g]; congr 1
  rw [tsum_eq_sum (s := S) fun p hp ↦ by simp [hp]]
  exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]

/-- Core analytic characterization of `latticePoleSeries N M b`: meromorphic on `ℂ`, exact poles
at `latticePole '' latticeIndexSet N` all of multiplicity `M` and pole scale `b p`, and analytic
with term-by-term derivative outside the poles. -/
theorem latticePoleSeries_analytic_props {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α)) :
    MeromorphicOn (latticePoleSeries N M b) Set.univ ∧
    (∀ p ∈ latticeIndexSet N,
      latticePole p ∈ meromorphicPoles (latticePoleSeries N M b) ∧
      poleMultiplicity (latticePoleSeries N M b) (latticePole p) = M ∧
      poleScale (latticePoleSeries N M b) (latticePole p) = b p) ∧
    (∀ z : ℂ, (∀ p ∈ latticeIndexSet N, z ≠ latticePole p) →
      AnalyticAt ℂ (latticePoleSeries N M b) z ∧
      poleMultiplicity (latticePoleSeries N M b) z = 0 ∧
      HasDerivAt (latticePoleSeries N M b)
        (∑' p : latticeIndexSet N,
          -((M : ℂ) * (b p.1 : ℂ) ^ M / (z - latticePole p.1) ^ (M + 1))) z) := by
  classical
  have hmer : MeromorphicOn (latticePoleSeries N M b) Set.univ := fun z₀ _ ↦ by
    obtain ⟨S, _, htail_an, hsplit⟩ := lattice_local_split hN hM hα hb z₀
    have heq : latticePoleSeries N M b =ᶠ[𝓝 z₀] fun w ↦ (∑ p ∈ S, latTerm M b p.1 w) +
        ∑' p : latticeIndexSet N, (if p ∈ S then 0 else latTerm M b p.1 w) := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with w hw; exact (hsplit w hw).1
    have hfin : MeromorphicAt (fun w ↦ ∑ p ∈ S, latTerm M b p.1 w) z₀ :=
      MeromorphicAt.fun_sum fun p _ ↦
        ((MeromorphicAt.const _ z₀).fun_div ((MeromorphicAt.id z₀).fun_sub (.const _ z₀))).pow M
    exact (hfin.add (htail_an z₀ (mem_ball_self zero_lt_one)).meromorphicAt).congr
      (nhdsWithin_le_nhds heq.symm)
  refine ⟨hmer, ?_, ?_⟩
  · intro p hp
    set a := latticePole p
    obtain ⟨S, hS_out, htail_an, hsplit⟩ := lattice_local_split hN hM hα hb a
    have hpS : (⟨p, hp⟩ : latticeIndexSet N) ∈ S := by
      by_contra hnot; linarith [hS_out ⟨p, hp⟩ hnot, norm_nonneg a]
    let rest : ℂ → ℂ := fun w ↦ (∑ q ∈ S.erase ⟨p, hp⟩, latTerm M b q.1 w) +
      ∑' q : latticeIndexSet N, (if q ∈ S then 0 else latTerm M b q.1 w)
    have hrest_an : AnalyticAt ℂ rest a := AnalyticAt.add
      (Finset.analyticAt_fun_sum (S.erase ⟨p, hp⟩) fun q hq ↦
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
          (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hq).1
            (Subtype.ext (latticePole_injective h.symm)))).pow M)
      (htail_an a (mem_ball_self zero_lt_one))
    have heq_a : latticePoleSeries N M b =ᶠ[𝓝 a] fun w ↦ ((b p : ℂ) / (w - a)) ^ M + rest w := by
      filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with w hw
      rw [(hsplit w hw).1, ← Finset.add_sum_erase _ _ hpS]; dsimp [rest, latTerm, a]; ring
    have hb_ne : ((b p : ℂ) ^ M) ≠ 0 :=
      pow_ne_zero M (Complex.ofReal_ne_zero.mpr (hb p hp).1.ne')
    have hord : meromorphicOrderAt (latticePoleSeries N M b) a = ((-(M : ℤ) : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hmer a (mem_univ a))]
      refine ⟨fun w ↦ (b p : ℂ) ^ M + (w - a) ^ M * rest w,
        analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow M).mul hrest_an),
        by simp [zero_pow (by omega : M ≠ 0), hb_ne], ?_⟩
      filter_upwards [nhdsWithin_le_nhds heq_a, self_mem_nhdsWithin] with w hw hne
      have hw_ne : w - a ≠ 0 := sub_ne_zero.mpr hne
      rw [hw]; simp only [zpow_neg, zpow_natCast, smul_eq_mul, div_pow]; field_simp [hw_ne]
    have hmM : poleMultiplicity (latticePoleSeries N M b) a = M := by
      rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hmer (mem_univ a), hord]; simp
    have htrail_lim : Tendsto (fun w : ℂ ↦ (w - a) ^ M * latticePoleSeries N M b w)
        (𝓝[≠] a) (𝓝 ((b p : ℂ) ^ M)) := by
      have hcont : ContinuousAt (fun w : ℂ ↦ (b p : ℂ) ^ M + (w - a) ^ M * rest w) a :=
        continuousAt_const.add
          (((continuousAt_id.sub continuousAt_const).pow M).mul hrest_an.continuousAt)
      have h1 : Tendsto (fun w : ℂ ↦ (b p : ℂ) ^ M + (w - a) ^ M * rest w)
          (𝓝[≠] a) (𝓝 ((b p : ℂ) ^ M)) := by
        simpa [zero_pow (by omega : M ≠ 0)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds heq_a, self_mem_nhdsWithin] with w hw hne
      have hw_ne : w - a ≠ 0 := sub_ne_zero.mpr hne
      rw [hw, div_pow]; field_simp [hw_ne]
    have htrail : meromorphicTrailingCoeffAt (latticePoleSeries N M b) a = (b p : ℂ) ^ M := by
      have h2 := (hmer a (mem_univ a)).tendsto_nhds_meromorphicTrailingCoeffAt
      rw [hord, WithTop.untop₀_coe, neg_neg, zpow_natCast] at h2
      exact tendsto_nhds_unique
        (h2.congr fun w ↦ by rw [smul_eq_mul, Pi.mul_apply, Pi.pow_apply]) htrail_lim
    have ha_pole : a ∈ meromorphicPoles (latticePoleSeries N M b) :=
      mem_meromorphicPoles_iff.mpr (by rw [hmM]; omega)
    have hps : poleScale (latticePoleSeries N M b) a = b p := by
      have hpow := poleScale_pow_poleMultiplicity ha_pole
      rw [hmM, htrail, Complex.norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hb p hp).1.le] at hpow
      exact (pow_left_inj₀ (poleScale_nonneg _ _) (hb p hp).1.le (by omega)).mp hpow
    exact ⟨ha_pole, hmM, hps⟩
  · intro z₀ hz₀
    obtain ⟨S, _, htail_an, hsplit⟩ := lattice_local_split hN hM hα hb z₀
    have heq : latticePoleSeries N M b =ᶠ[𝓝 z₀] fun w ↦ (∑ p ∈ S, latTerm M b p.1 w) +
        ∑' p : latticeIndexSet N, (if p ∈ S then 0 else latTerm M b p.1 w) := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with w hw; exact (hsplit w hw).1
    have han : AnalyticAt ℂ (latticePoleSeries N M b) z₀ :=
      ((Finset.analyticAt_fun_sum S fun p _ ↦ (analyticAt_const.div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (hz₀ p.1 p.2))).pow M).add
        (htail_an z₀ (mem_ball_self zero_lt_one))).congr heq.symm
    have hsp0 := hsplit z₀ (mem_ball_self zero_lt_one)
    have hd := (HasDerivAt.fun_sum (u := S)
      fun p _ ↦ hasDerivAt_latTerm hM b p.1 (hz₀ p.1 p.2)).add hsp0.2.1
    have hsum_fin : Summable (fun p : latticeIndexSet N ↦
        if p ∈ S then latDerivTerm M b p.1 z₀ else 0) :=
      summable_of_ne_finset_zero (s := S) fun p hp ↦ by simp [hp]
    have hadd : (fun p : latticeIndexSet N ↦ (if p ∈ S then latDerivTerm M b p.1 z₀ else 0) +
        (if p ∈ S then 0 else latDerivTerm M b p.1 z₀)) = fun p ↦ latDerivTerm M b p.1 z₀ := by
      ext p; split_ifs <;> simp
    have htsum_eq : (∑ p ∈ S, latDerivTerm M b p.1 z₀) +
        ∑' p : latticeIndexSet N, (if p ∈ S then 0 else latDerivTerm M b p.1 z₀) =
        ∑' p : latticeIndexSet N, latDerivTerm M b p.1 z₀ := by
      conv_rhs => rw [← hadd]
      rw [hsum_fin.tsum_add hsp0.2.2]; congr 1
      rw [tsum_eq_sum (s := S) fun p hp ↦ by simp [hp]]
      exact (Finset.sum_congr rfl fun p hp ↦ by simp [hp]).symm
    rw [htsum_eq] at hd
    exact ⟨han, poleMultiplicity_eq_zero_of_analyticAt han, hd.congr_of_eventuallyEq heq⟩

/-- Exact pole set of `latticePoleSeries N M b`. -/
theorem meromorphicPoles_latticePoleSeries {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α)) :
    meromorphicPoles (latticePoleSeries N M b) = latticePole '' latticeIndexSet N := by
  have h := latticePoleSeries_analytic_props hN hM hα hb
  ext z; constructor
  · intro hz; by_contra hnot
    exact (mem_meromorphicPoles_iff.mp hz).ne'
      (h.2.2 z fun p hp heq ↦ hnot ⟨p, hp, heq.symm⟩).2.1
  · rintro ⟨p, hp, rfl⟩; exact (h.2.1 p hp).1

/-- `latticePoleSeries N M b` is transcendental. -/
theorem isTranscendental_latticePoleSeries {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α)) :
    ValueDistribution.IsTranscendental (latticePoleSeries N M b) :=
  isTranscendental_of_infinite_meromorphicPoles
    (fun z ↦ (latticePoleSeries_analytic_props hN hM hα hb).1 z (mem_univ z))
    (meromorphicPoles_latticePoleSeries hN hM hα hb ▸
      (latticeIndexSet_infinite N).image latticePole_injective.injOn)

end LatticeAnalytic

/-! ### Section 4: Claims 7.2, 7.3, and 7.4 (Critical Points, Bound on `U`, Class `B`) -/

section LatticeClaims

private lemma lattice_sub_single_norm_le_half {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1))
    {p : ℤ × ℤ} (hp : p ∈ latticeIndexSet N) {z : ℂ} (hzp : ‖z - latticePole p‖ ≤ 1 / 2) :
    ‖latticePoleSeries N M b z - latTerm M b p z‖ ≤ 1 / 2 := by
  classical
  have hs : 2 < α * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mp hα
  have hmaj := (summable_norm_latticePole_rpow_neg hN hs).mul_left ((2 : ℝ) ^ M)
  let rest : latticeIndexSet N → ℂ := fun q ↦ if q = ⟨p, hp⟩ then 0 else latTerm M b q.1 z
  have hrest_norm : ∀ q : latticeIndexSet N,
      ‖rest q‖ ≤ (2 : ℝ) ^ M * ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) := fun q ↦ by
    dsimp [rest]; split_ifs with hq
    · rw [norm_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hge := lattice_dist_other_ge_half (fun h ↦ hq (Subtype.ext h)) hzp
      have hbq := (hb q.1 q.2).1.le
      rw [latTerm, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hbq]
      calc (b q.1 / ‖z - latticePole q.1‖) ^ M
          ≤ (b q.1 / (1 / 2)) ^ M := pow_le_pow_left₀ (div_nonneg hbq (norm_nonneg _))
            (div_le_div_of_nonneg_left hbq (by norm_num) hge) M
        _ = (2 : ℝ) ^ M * b q.1 ^ M := by rw [div_eq_mul_inv, inv_div, div_one, mul_pow]; ring
        _ ≤ (2 : ℝ) ^ M * ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (lattice_b_pow_le hb q.2) (by positivity)
  have hrest_sum := Summable.of_norm_bounded hmaj hrest_norm
  have hsplit := tsum_split_single
    (f := fun q : latticeIndexSet N ↦ latTerm M b q.1 z) ⟨p, hp⟩ hrest_sum
  change ‖(∑' q : latticeIndexSet N, latTerm M b q.1 z) - latTerm M b p z‖ ≤ 1 / 2
  rw [hsplit, add_sub_cancel_left]
  calc ‖∑' q : latticeIndexSet N, rest q‖
      ≤ ∑' q : latticeIndexSet N, ‖rest q‖ := norm_tsum_le_tsum_norm hrest_sum.norm
    _ ≤ (2 : ℝ) ^ M * ∑' q : latticeIndexSet N, ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) := by
        rw [← tsum_mul_left]; exact hrest_sum.norm.tsum_le_tsum hrest_norm hmaj
    _ ≤ (2 : ℝ) ^ M * (2 : ℝ)⁻¹ ^ (M + 1) := mul_le_mul_of_nonneg_left h37 (by positivity)
    _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num

/-- **Claim 7.2 (`main.tex:1470–1492`, `\label{c220210218}`).** Every critical point of
`latticePoleSeries N M b` lies in `latticeGoodSet N b`. -/
theorem claim7_2 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1)) :
    meromorphicCriticalPoints (latticePoleSeries N M b) ⊆ latticeGoodSet N b := by
  classical
  have han := latticePoleSeries_analytic_props hN hM hα hb
  have hs : 2 < α * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mp hα
  have hmaj := (summable_norm_latticePole_rpow_neg hN hs).mul_left ((M : ℝ) * (2 : ℝ) ^ (M + 1))
  intro z hz
  rcases (mem_meromorphicCriticalPoints_iff.mp hz) with ⟨_, hz0, hzd⟩
  have hz_np : ∀ p ∈ latticeIndexSet N, z ≠ latticePole p := fun p hp heq ↦ by
    rw [heq, (han.2.1 p hp).2.1] at hz0; omega
  have hmev : meroEval (latticePoleSeries N M b) =ᶠ[𝓝 z] latticePoleSeries N M b := by
    filter_upwards [(han.2.2 z hz_np).1.eventually_analyticAt] with w hw
    exact meroEval_eq_of_analyticAt han.1 hw
  have hderiv0 : deriv (latticePoleSeries N M b) z = 0 := by rwa [← hmev.deriv_eq]
  rw [mem_latticeGoodSet_iff]; intro p hp; by_contra hlt; push Not at hlt
  have hbp_lt := lattice_b_lt_half hN hM hα hb h37 hp
  let rest : latticeIndexSet N → ℂ := fun q ↦ if q = ⟨p, hp⟩ then 0 else latDerivTerm M b q.1 z
  have hrest_norm : ∀ q : latticeIndexSet N,
      ‖rest q‖ ≤ (M : ℝ) * (2 : ℝ) ^ (M + 1) * ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) := fun q ↦ by
    dsimp [rest]; split_ifs with hq
    · rw [norm_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hge := lattice_dist_other_ge_half (fun h ↦ hq (Subtype.ext h)) (hlt.le.trans hbp_lt.le)
      have hbq := (hb q.1 q.2).1.le
      rw [latDerivTerm, norm_neg, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hbq]
      have hpow_ge : (2 : ℝ)⁻¹ ^ (M + 1) ≤ ‖z - latticePole q.1‖ ^ (M + 1) := by
        simpa [one_div] using pow_le_pow_left₀ (by norm_num) hge (M + 1)
      calc (M : ℝ) * b q.1 ^ M / ‖z - latticePole q.1‖ ^ (M + 1)
          ≤ (M : ℝ) * b q.1 ^ M / (2 : ℝ)⁻¹ ^ (M + 1) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbq M))
              (by positivity) hpow_ge
        _ = (M : ℝ) * (2 : ℝ) ^ (M + 1) * b q.1 ^ M := by rw [inv_pow, div_inv_eq_mul]; ring
        _ ≤ (M : ℝ) * (2 : ℝ) ^ (M + 1) * ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (lattice_b_pow_le hb q.2) (by positivity)
  have hrest_sum := Summable.of_norm_bounded hmaj hrest_norm
  have hsplit_d : deriv (latticePoleSeries N M b) z =
      latDerivTerm M b p z + ∑' q : latticeIndexSet N, rest q :=
    (han.2.2 z hz_np).2.2.deriv.trans (tsum_split_single
      (f := fun q : latticeIndexSet N ↦ latDerivTerm M b q.1 z) ⟨p, hp⟩ hrest_sum)
  have hrest_le : ‖∑' q : latticeIndexSet N, rest q‖ ≤ (M : ℝ) :=
    calc ‖∑' q : latticeIndexSet N, rest q‖
        ≤ ∑' q : latticeIndexSet N, ‖rest q‖ := norm_tsum_le_tsum_norm hrest_sum.norm
      _ ≤ (M : ℝ) * (2 : ℝ) ^ (M + 1) *
            ∑' q : latticeIndexSet N, ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) := by
          rw [← tsum_mul_left]; exact hrest_sum.norm.tsum_le_tsum hrest_norm hmaj
      _ ≤ (M : ℝ) * (2 : ℝ) ^ (M + 1) * (2 : ℝ)⁻¹ ^ (M + 1) :=
          mul_le_mul_of_nonneg_left h37 (by positivity)
      _ = (M : ℝ) := by rw [mul_assoc, ← mul_pow]; norm_num
  have hmain_gt : (M : ℝ) < ‖latDerivTerm M b p z‖ := by
    have hbp_pos := (hb p hp).1
    have hdist_pos : 0 < ‖z - latticePole p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_np p hp))
    have hα_pos : 0 < α := (div_pos two_pos (Nat.cast_pos.mpr hM)).trans hα
    have h1_lt_inv : 1 < (b p)⁻¹ :=
      (Real.one_lt_rpow (one_lt_norm_latticePole hN hp) hα_pos).trans_le
        (by rw [← inv_inv (‖latticePole p‖ ^ α), ← Real.rpow_neg (norm_nonneg _)]
            exact inv_anti₀ hbp_pos (hb p hp).2)
    rw [latDerivTerm, norm_neg, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hbp_pos.le]
    calc (M : ℝ) < (M : ℝ) * (b p)⁻¹ := by
          simpa using mul_lt_mul_of_pos_left h1_lt_inv (Nat.cast_pos.mpr hM)
      _ = (M : ℝ) * b p ^ M / b p ^ (M + 1) := by rw [pow_succ]; field_simp [hbp_pos.ne']
      _ < (M : ℝ) * b p ^ M / ‖z - latticePole p‖ ^ (M + 1) :=
          div_lt_div_of_pos_left (mul_pos (Nat.cast_pos.mpr hM) (pow_pos hbp_pos M))
            (pow_pos hdist_pos _) (pow_lt_pow_left₀ hlt hdist_pos.le (by omega))
  rw [hsplit_d] at hderiv0
  have := congrArg norm (eq_neg_of_add_eq_zero_left hderiv0); rw [norm_neg] at this; linarith

private lemma latticePoleSeries_norm_le_two_of_mem_good {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1))
    {z : ℂ} (hz : z ∈ latticeGoodSet N b) : ‖latticePoleSeries N M b z‖ ≤ 2 := by
  by_cases hnear : ∃ p ∈ latticeIndexSet N, ‖z - latticePole p‖ ≤ 1 / 2
  · obtain ⟨p, hp, hzp⟩ := hnear
    have hsub := lattice_sub_single_norm_le_half hN hM hα hb h37 hp hzp
    have hbp := (hb p hp).1.le
    have hmain : ‖latTerm M b p z‖ ≤ 1 := by
      rw [latTerm, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hbp]
      exact pow_le_one₀ (div_nonneg hbp (norm_nonneg _))
        (div_le_one_of_le₀ (mem_latticeGoodSet_iff.mp hz p hp) (norm_nonneg _))
    have htri : ‖latticePoleSeries N M b z‖ ≤
        ‖latTerm M b p z‖ + ‖latticePoleSeries N M b z - latTerm M b p z‖ := by
      simpa [add_sub_cancel] using
        norm_add_le (latTerm M b p z) (latticePoleSeries N M b z - latTerm M b p z)
    linarith
  · push Not at hnear
    have hs : 2 < α * (M : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hM)).mp hα
    have hmaj := (summable_norm_latticePole_rpow_neg hN hs).mul_left ((2 : ℝ) ^ M)
    have hterm : ∀ q : latticeIndexSet N,
        ‖latTerm M b q.1 z‖ ≤ (2 : ℝ) ^ M * ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) := fun q ↦ by
      have hbq := (hb q.1 q.2).1.le
      rw [latTerm, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hbq]
      calc (b q.1 / ‖z - latticePole q.1‖) ^ M
          ≤ (b q.1 / (1 / 2)) ^ M := pow_le_pow_left₀ (div_nonneg hbq (norm_nonneg _))
            (div_le_div_of_nonneg_left hbq (by norm_num) (hnear q.1 q.2).le) M
        _ = (2 : ℝ) ^ M * b q.1 ^ M := by rw [div_eq_mul_inv, inv_div, div_one, mul_pow]; ring
        _ ≤ (2 : ℝ) ^ M * ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (lattice_b_pow_le hb q.2) (by positivity)
    have hsum := Summable.of_norm_bounded hmaj hterm
    calc ‖latticePoleSeries N M b z‖
        ≤ ∑' q : latticeIndexSet N, ‖latTerm M b q.1 z‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ (2 : ℝ) ^ M * ∑' q : latticeIndexSet N, ‖latticePole q.1‖ ^ (-(α * (M : ℝ))) := by
          rw [← tsum_mul_left]; exact hsum.norm.tsum_le_tsum hterm hmaj
      _ ≤ (2 : ℝ) ^ M * (2 : ℝ)⁻¹ ^ (M + 1) := mul_le_mul_of_nonneg_left h37 (by positivity)
      _ ≤ 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num

/-- **Claim 7.3 (`main.tex:1495–1515`, `\label{c120210218}`).** Every point `z ∈ latticeGoodSet N b`
satisfies `‖meroEval (latticePoleSeries N M b) z‖ ≤ 2`. -/
theorem claim7_3 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1))
    {z : ℂ} (hz : z ∈ latticeGoodSet N b) : ‖meroEval (latticePoleSeries N M b) z‖ ≤ 2 := by
  have han := latticePoleSeries_analytic_props hN hM hα hb
  have hz_np : ∀ p ∈ latticeIndexSet N, z ≠ latticePole p := fun p hp heq ↦ by
    have hle := mem_latticeGoodSet_iff.mp hz p hp
    rw [heq, sub_self, norm_zero] at hle; exact (hb p hp).1.not_ge hle
  rw [meroEval_eq_of_analyticAt han.1 (han.2.2 z hz_np).1]
  exact latticePoleSeries_norm_le_two_of_mem_good hN hM hα hb h37 hz

/-- Any continuous curve `γ : ℝ → ℂ` escaping to `∞` visits the complement of any family of
pairwise disjoint open balls at arbitrarily large times. -/
theorem exists_mem_compl_iUnion_ball_of_tendsto_cobounded {ι : Type*} {S : Set ι}
    {a : ι → ℂ} {r : ι → ℝ} (hdisj : S.PairwiseDisjoint fun i ↦ Metric.ball (a i) (r i))
    {γ : ℝ → ℂ} (hγc : Continuous γ) (hγ_inf : Tendsto γ atTop (Bornology.cobounded ℂ)) (T : ℝ) :
    ∃ t ≥ T, γ t ∈ ⋂ i ∈ S, (Metric.ball (a i) (r i))ᶜ := by
  by_contra hall; push Not at hall
  have hcov : ∀ t ≥ T, ∃ i ∈ S, γ t ∈ Metric.ball (a i) (r i) := fun t ht ↦ by
    simpa [mem_iInter, mem_compl_iff] using hall t ht
  obtain ⟨i₀, hi₀S, hγT⟩ := hcov T le_rfl
  let V₁ : Set ℂ := Metric.ball (a i₀) (r i₀)
  let V₂ : Set ℂ := ⋃ i ∈ S \ {i₀}, Metric.ball (a i) (r i)
  have hV_disj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    simp only [V₂, mem_iUnion, Set.mem_sdiff, mem_singleton_iff] at hz₂
    obtain ⟨i, ⟨hiS, hi_ne⟩, hzi⟩ := hz₂
    exact Set.disjoint_left.mp (hdisj hi₀S hiS (Ne.symm hi_ne)) hz₁ hzi
  have him_sub : γ '' Set.Ici T ⊆ V₁ ∪ V₂ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hiS, hti⟩ := hcov t ht
    by_cases hi : i = i₀
    · subst hi; exact Or.inl hti
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, ⟨hiS, hi⟩, hti⟩)
  have hsub₁ : γ '' Set.Ici T ⊆ V₁ := by
    have hconn := (isPreconnected_Ici (a := T)).image γ hγc.continuousOn
    have hne₁ : (γ '' Set.Ici T ∩ V₁).Nonempty :=
      ⟨γ T, mem_image_of_mem γ (Set.mem_Ici.mpr le_rfl), hγT⟩
    have hempty₂ : γ '' Set.Ici T ∩ V₂ = ∅ := by
      by_contra hne₂
      obtain ⟨z, _, hz₁, hz₂⟩ := hconn V₁ V₂ isOpen_ball (isOpen_biUnion fun _ _ ↦ isOpen_ball)
        him_sub hne₁ (Set.nonempty_iff_ne_empty.mpr hne₂)
      exact Set.disjoint_left.mp hV_disj hz₁ hz₂
    intro z hz
    rcases him_sub hz with h1 | h2
    · exact h1
    · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hempty₂ z ⟨hz, h2⟩
  obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp
    ((tendsto_norm_atTop_iff_cobounded.mpr hγ_inf).eventually (eventually_gt_atTop (‖a i₀‖ + r i₀)))
  have hlt := mem_ball_iff_norm.mp (hsub₁ (mem_image_of_mem γ (le_max_left T T')))
  have hgt := hT' (max T T') (le_max_right T T')
  have htri : ‖γ (max T T')‖ ≤ ‖γ (max T T') - a i₀‖ + ‖a i₀‖ := by
    simpa using norm_add_le (γ (max T T') - a i₀) (a i₀)
  linarith

/-- **Claim 7.4 (`main.tex:1517–1530`).** The finite singular values of `latticePoleSeries N M b`
lie in `Metric.closedBall 0 2`, so `latticePoleSeries N M b` belongs to class $\mathcal{B}$ and
`∞` is not an asymptotic value. -/
theorem claim7_4 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1)) :
    finiteSingularValues (latticePoleSeries N M b) ⊆ Metric.closedBall 0 2 ∧
    InClassB (latticePoleSeries N M b) ∧
    ¬ IsMeromorphicAsymptoticValue (latticePoleSeries N M b) (∞ : OnePoint ℂ) := by
  let f := latticePoleSeries N M b
  have han := latticePoleSeries_analytic_props hN hM hα hb
  have hdisj := lattice_ball_disjoint hN hM hα hb h37
  have hsing : finiteSingularValues f ⊆ Metric.closedBall 0 2 := by
    intro w hw
    rw [finiteSingularValues_def, mem_union, mem_meromorphicCriticalValues_iff] at hw
    rw [mem_closedBall_zero_iff]
    rcases hw with ⟨c, hc, rfl⟩ | hw_av
    · exact claim7_3 hN hM hα hb h37 (claim7_2 hN hM hα hb h37 hc)
    · obtain ⟨γ, hγc, hγ_inf, _, hγw⟩ :=
        (mem_finiteAsymptoticValues_iff_exists_pole_free_curve han.1).mp hw_av
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hγw (Metric.ball_mem_nhds w hε))
      obtain ⟨t, htT, htU⟩ := exists_mem_compl_iUnion_ball_of_tendsto_cobounded hdisj hγc hγ_inf T
      have hdist : ‖w - meroEval f (γ t)‖ < ε := by
        simpa [dist_eq_norm, norm_sub_rev] using hT t htT
      have htri : ‖w‖ ≤ ‖w - meroEval f (γ t)‖ + ‖meroEval f (γ t)‖ := by
        simpa using norm_add_le (w - meroEval f (γ t)) (meroEval f (γ t))
      linarith [claim7_3 hN hM hα hb h37 htU]
  refine ⟨hsing, inClassB_iff.mpr ⟨han.1, isBounded_closedBall.subset hsing⟩, ?_⟩
  rw [isMeromorphicAsymptoticValue_iff]
  rintro ⟨_, γ, hγc, hγ_inf, hγ_lim⟩
  have hopen : IsOpen (((↑) '' Metric.closedBall (0 : ℂ) 2 : Set (OnePoint ℂ))ᶜ) :=
    ((isCompact_closedBall (0 : ℂ) 2).image OnePoint.continuous_coe).isClosed.isOpen_compl
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hγ_lim (hopen.mem_nhds OnePoint.infty_notMem_image_coe))
  obtain ⟨t, htT, htU⟩ := exists_mem_compl_iUnion_ball_of_tendsto_cobounded hdisj hγc hγ_inf T
  have ht_np : ∀ p ∈ latticeIndexSet N, γ t ≠ latticePole p := fun p hp heq ↦ by
    have hle := mem_latticeGoodSet_iff.mp htU p hp
    rw [heq, sub_self, norm_zero] at hle; exact (hb p hp).1.not_ge hle
  apply hT t htT; dsimp only
  rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt (han.2.2 (γ t) ht_np).1.continuousAt]
  exact ⟨f (γ t), mem_closedBall_zero_iff.mpr
    (latticePoleSeries_norm_le_two_of_mem_good hN hM hα hb h37 htU), rfl⟩

end LatticeClaims

/-! ### Section 5: Nevanlinna Order Two and Theorem 7.1 -/

section LatticeOrderAndTheorem71

private lemma posLog_eq_log_of_one_le {x : ℝ} (hx : 1 ≤ x) : log⁺ x = Real.log x :=
  posLog_eq_log (hx.trans (le_abs_self x))

private lemma circleAverage_posLog_inv_sub_le {q : ℤ × ℤ} {r : ℝ} (hr : 2 ≤ r)
    (hq : ‖latticePole q‖ ≤ 4 * r) :
    circleAverage (fun z : ℂ ↦ log⁺ ‖z - latticePole q‖⁻¹) 0 r ≤ Real.log 5 := by
  have hr_pos : 0 < r := by linarith
  have hmer : MeromorphicOn (fun z : ℂ ↦ z - latticePole q) (Metric.sphere 0 |r|) :=
    fun z _ ↦ (MeromorphicAt.id z).fun_sub (MeromorphicAt.const _ z)
  rw [hmer.circleAverage_posLog_inv_norm]
  have hupper : circleAverage (fun z : ℂ ↦ log⁺ ‖z - latticePole q‖) 0 r ≤
      Real.log 5 + Real.log r := by
    have hlog5r : log⁺ (5 * r) = Real.log 5 + Real.log r := by
      rw [posLog_eq_log_of_one_le (by linarith), Real.log_mul (by norm_num) hr_pos.ne']
    rw [← hlog5r]
    refine circleAverage_mono_on_of_le_circle hmer.circleIntegrable_posLog_norm fun z hz ↦ ?_
    have hzr : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
    exact posLog_le_posLog (by linarith [norm_nonneg (z - latticePole q)])
      ((norm_sub_le z (latticePole q)).trans (by linarith))
  have hlower : Real.log r ≤ circleAverage (fun z : ℂ ↦ Real.log ‖z - latticePole q‖) 0 r := by
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr_pos.ne']
    linarith [posLog_nonneg (x := r⁻¹ * ‖(0 : ℂ) - latticePole q‖)]
  linarith

private lemma proximity_latticePoleSeries_le {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1))
    {r : ℝ} (hr : 2 ≤ r) :
    proximity (latticePoleSeries N M b) ⊤ r ≤ Real.log 2 + 25 * (M : ℝ) * Real.log 5 * r ^ 2 := by
  let f := latticePoleSeries N M b
  have han := latticePoleSeries_analytic_props hN hM hα hb
  have hr_pos : 0 < r := by linarith
  let K : ℕ := ⌈r + 1⌉₊
  let Sr : Finset (ℤ × ℤ) := latticeBox K
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
      log⁺ ‖f z‖ ≤ Real.log 2 + (M : ℝ) * ∑ q ∈ Sr, log⁺ ‖z - latticePole q‖⁻¹ := by
    intro z hz
    have hzr : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
    have hsum_nn : 0 ≤ (M : ℝ) * ∑ q ∈ Sr, log⁺ ‖z - latticePole q‖⁻¹ :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ posLog_nonneg)
    by_cases hU : z ∈ latticeGoodSet N b
    · have hlog2 : log⁺ ‖f z‖ ≤ Real.log 2 := by
        rw [← posLog_eq_log_of_one_le one_le_two]
        exact posLog_le_posLog (by linarith [norm_nonneg (f z)])
          (latticePoleSeries_norm_le_two_of_mem_good hN hM hα hb h37 hU)
      linarith
    · rw [mem_latticeGoodSet_iff] at hU; push Not at hU
      obtain ⟨p, hp, hzp_lt⟩ := hU
      have hbp_lt := lattice_b_lt_half hN hM hα hb h37 hp
      have hp_Sr : p ∈ Sr := by
        have htri : ‖latticePole p‖ ≤ ‖z‖ + ‖z - latticePole p‖ := by
          simpa [sub_sub_cancel] using norm_sub_le z (z - latticePole p)
        exact mem_latticeBox_of_shell_le (Nat.le_of_lt (by
          exact_mod_cast (latticeShell_le_norm p).trans_lt
            ((by linarith : ‖latticePole p‖ < r + 1).trans_le (Nat.le_ceil _))))
      have hsub := lattice_sub_single_norm_le_half hN hM hα hb h37 hp (hzp_lt.le.trans hbp_lt.le)
      have htri_f : ‖f z‖ ≤ ‖latTerm M b p z‖ + 1 / 2 := by
        have h1 : ‖f z‖ ≤ ‖latTerm M b p z‖ + ‖f z - latTerm M b p z‖ := by
          simpa [add_sub_cancel] using norm_add_le (latTerm M b p z) (f z - latTerm M b p z)
        linarith
      by_cases hzp : z = latticePole p
      · subst hzp
        have hf_le : ‖f (latticePole p)‖ ≤ 2 := by
          rw [latTerm, sub_self, div_zero, zero_pow (by omega : M ≠ 0), norm_zero] at htri_f
          linarith
        have hlog2 : log⁺ ‖f (latticePole p)‖ ≤ Real.log 2 := by
          rw [← posLog_eq_log_of_one_le one_le_two]
          exact posLog_le_posLog (by linarith [norm_nonneg (f (latticePole p))]) hf_le
        linarith
      · have hdist_pos : 0 < ‖z - latticePole p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
        have hinv_gt1 : 1 < ‖z - latticePole p‖⁻¹ :=
          (one_lt_inv₀ hdist_pos).mpr (hzp_lt.trans (by linarith))
        have hpow_ge1 : (1 : ℝ) ≤ ‖z - latticePole p‖⁻¹ ^ M := one_le_pow₀ hinv_gt1.le
        have hbp := (hb p hp).1.le
        have hmain_le : ‖latTerm M b p z‖ ≤ ‖z - latticePole p‖⁻¹ ^ M := by
          rw [latTerm, norm_pow, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hbp, div_eq_mul_inv]
          exact pow_le_pow_left₀ (mul_nonneg hbp (inv_nonneg.mpr hdist_pos.le))
            (mul_le_of_le_one_left (inv_nonneg.mpr hdist_pos.le) (by linarith)) M
        have hlog_le : log⁺ ‖f z‖ ≤ Real.log 2 + (M : ℝ) * log⁺ ‖z - latticePole p‖⁻¹ :=
          calc log⁺ ‖f z‖ ≤ log⁺ (2 * ‖z - latticePole p‖⁻¹ ^ M) :=
                posLog_le_posLog (by linarith [norm_nonneg (f z)]) (by linarith)
            _ = Real.log (2 * ‖z - latticePole p‖⁻¹ ^ M) := posLog_eq_log_of_one_le (by linarith)
            _ = Real.log 2 + (M : ℝ) * Real.log ‖z - latticePole p‖⁻¹ := by
                rw [Real.log_mul two_ne_zero (pow_ne_zero M (inv_ne_zero hdist_pos.ne')),
                  Real.log_pow]
            _ = Real.log 2 + (M : ℝ) * log⁺ ‖z - latticePole p‖⁻¹ := by
                rw [posLog_eq_log_of_one_le hinv_gt1.le]
        have hsingle := Finset.single_le_sum (f := fun q ↦ log⁺ ‖z - latticePole q‖⁻¹)
          (fun _ _ ↦ posLog_nonneg) hp_Sr
        nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hint_f : CircleIntegrable (fun z ↦ log⁺ ‖f z‖) 0 r :=
    MeromorphicOn.circleIntegrable_posLog_norm (fun z _ ↦ han.1 z (mem_univ z))
  have hint_q : ∀ q ∈ Sr, CircleIntegrable (fun z ↦ log⁺ ‖z - latticePole q‖⁻¹) 0 r := fun q _ ↦
    MeromorphicOn.circleIntegrable_posLog_inv_norm
      (fun z _ ↦ (MeromorphicAt.id z).fun_sub (MeromorphicAt.const _ z))
  have hint_sum : CircleIntegrable (fun z ↦ ∑ q ∈ Sr, log⁺ ‖z - latticePole q‖⁻¹) 0 r :=
    CircleIntegrable.fun_sum Sr hint_q
  have hint_smul : CircleIntegrable
      ((M : ℝ) • fun z ↦ ∑ q ∈ Sr, log⁺ ‖z - latticePole q‖⁻¹) 0 r := hint_sum.smul (M : ℝ)
  have hK_le : (K : ℝ) ≤ r + 2 := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hq_norm : ∀ q ∈ Sr, ‖latticePole q‖ ≤ 4 * r := fun q hq ↦ by
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    rw [Finset.mem_Icc] at h1 h2
    have hK : |(K : ℝ)| = (K : ℝ) := abs_of_nonneg (Nat.cast_nonneg K)
    have h1a : (q.1 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := sq_le_sq.mpr (by
      rw [hK]; exact abs_le.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩)
    have h2a : (q.2 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := sq_le_sq.mpr (by
      rw [hK]; exact abs_le.mpr ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩)
    have hsq : ‖latticePole q‖ ^ 2 ≤ (4 * r) ^ 2 := by rw [norm_latticePole_sq]; nlinarith
    nlinarith [norm_nonneg (latticePole q)]
  have hSr_card : (Sr.card : ℝ) ≤ 25 * r ^ 2 := by
    rw [show Sr.card = (2 * K + 1) ^ 2 from card_latticeBox K]; push_cast; nlinarith
  rw [proximity_top]
  calc circleAverage (fun z ↦ log⁺ ‖f z‖) 0 r
      ≤ circleAverage (fun z ↦ Real.log 2 + (M : ℝ) * ∑ q ∈ Sr, log⁺ ‖z - latticePole q‖⁻¹) 0 r :=
        circleAverage_mono hint_f ((circleIntegrable_const _ _ _).add hint_smul) hpt
    _ = Real.log 2 +
          (M : ℝ) * ∑ q ∈ Sr, circleAverage (fun z ↦ log⁺ ‖z - latticePole q‖⁻¹) 0 r := by
        change circleAverage
          ((fun _ ↦ Real.log 2) + (M : ℝ) • fun z ↦ ∑ q ∈ Sr, log⁺ ‖z - latticePole q‖⁻¹) 0 r = _
        rw [circleAverage_add (circleIntegrable_const _ _ _) hint_smul, circleAverage_const,
          Real.circleAverage_smul, smul_eq_mul, Real.circleAverage_fun_sum hint_q]
    _ ≤ Real.log 2 + (M : ℝ) * ∑ _ ∈ Sr, Real.log 5 := by
        gcongr with q hq; exact circleAverage_posLog_inv_sub_le hr (hq_norm q hq)
    _ ≤ Real.log 2 + 25 * (M : ℝ) * Real.log 5 * r ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right hSr_card (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))
        nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

private lemma logCounting_latticePoleSeries_le {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    {r : ℝ} (hr : 1 ≤ r) :
    logCounting (latticePoleSeries N M b) ⊤ r ≤
      logCounting (latticePoleSeries N M b) ⊤ 1 + 9 * (M : ℝ) * r ^ 2 * Real.log r := by
  classical
  let f := latticePoleSeries N M b
  have han := latticePoleSeries_analytic_props hN hM hα hb
  let K : ℕ := ⌊r⌋₊
  let Sbox : Finset ℂ := (latticeBox K).image latticePole
  have hsub : {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) r ∧ (poleMultiplicity f z : ℝ) ≠ 0} ⊆
      (Sbox.filter (· ∈ Metric.closedBall (0 : ℂ) r) : Set ℂ) := by
    intro z ⟨hzr, hpm⟩
    have hz_pole : z ∈ meromorphicPoles f :=
      mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero (by exact_mod_cast hpm))
    rw [meromorphicPoles_latticePoleSeries hN hM hα hb] at hz_pole
    obtain ⟨p, _, rfl⟩ := hz_pole
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
      (mem_latticeBox_of_shell_le (Nat.le_floor ((latticeShell_le_norm p).trans
        (mem_closedBall_zero_iff.mp hzr)))), hzr⟩)
  have hcount : unintegratedCounting f r ≤ 9 * (M : ℝ) * r ^ 2 := by
    rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ hsub
      (fun _ hz ↦ (Finset.mem_filter.mp hz).2)]
    have hK_le : (K : ℝ) ≤ r := Nat.floor_le (by linarith)
    have hcard : ((Sbox.filter (· ∈ Metric.closedBall (0 : ℂ) r)).card : ℝ) ≤ 9 * r ^ 2 := by
      have h1 : (Sbox.filter (· ∈ Metric.closedBall (0 : ℂ) r)).card ≤ (2 * K + 1) ^ 2 :=
        ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans_eq (card_latticeBox K)
      have hcast : ((Sbox.filter (· ∈ Metric.closedBall (0 : ℂ) r)).card : ℝ) ≤
          (2 * (K : ℝ) + 1) ^ 2 := by exact_mod_cast h1
      nlinarith
    calc ∑ z ∈ Sbox.filter (· ∈ Metric.closedBall (0 : ℂ) r), (poleMultiplicity f z : ℝ)
        ≤ ∑ _ ∈ Sbox.filter (· ∈ Metric.closedBall (0 : ℂ) r), (M : ℝ) :=
          Finset.sum_le_sum fun z _ ↦ by
            by_cases hp : z ∈ meromorphicPoles f
            · rw [meromorphicPoles_latticePoleSeries hN hM hα hb] at hp
              obtain ⟨p, hp', rfl⟩ := hp; rw [(han.2.1 p hp').2.1]
            · have h0 : poleMultiplicity f z = 0 := by
                by_contra hne; exact hp (mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero hne))
              rw [h0, Nat.cast_zero]; exact Nat.cast_nonneg M
      _ = ((Sbox.filter (· ∈ Metric.closedBall (0 : ℂ) r)).card : ℝ) * (M : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (M : ℝ) * r ^ 2 := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hsub_le := logCounting_sub_le_unintegratedCounting_mul_log_div f one_pos hr
  rw [div_one] at hsub_le
  linarith [mul_le_mul_of_nonneg_right hcount (Real.log_nonneg hr)]

/-- The finite-order lattice pole series `latticePoleSeries N M b` has Nevanlinna order `2`. -/
theorem nevanlinnaOrder_latticePoleSeries {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1)) :
    ValueDistribution.nevanlinnaOrder (latticePoleSeries N M b) = 2 := by
  let f := latticePoleSeries N M b
  have hpoles := meromorphicPoles_latticePoleSeries hN hM hα hb
  have hlow : (2 : ℝ≥0∞) ≤ ValueDistribution.nevanlinnaOrder f := by
    have hnsum : ¬ Summable fun a : ↥(meromorphicPoles f \ {0}) ↦ ‖(a : ℂ)‖ ^ (-2 : ℝ) := by
      intro hsum
      apply not_summable_norm_latticePole_rpow_neg hN le_rfl
      let emb : latticeIndexSet N → ↥(meromorphicPoles f \ {0}) := fun p ↦
        ⟨latticePole p.1, hpoles.symm ▸ ⟨p.1, p.2, rfl⟩, latticePole_ne_zero hN p.2⟩
      have hemb_inj : Function.Injective emb := fun p q h ↦
        Subtype.ext (latticePole_injective (congrArg Subtype.val h))
      exact (hsum.comp_injective hemb_inj).congr fun _ ↦ rfl
    exact (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).trans_le
      (le_nevanlinnaOrder_of_not_summable_norm_rpow_neg hnsum)
  have hup : ValueDistribution.nevanlinnaOrder f ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ValueDistribution.nevanlinnaOrder_le_ofReal_iff zero_le_two, ValueDistribution.hasOrderLE_iff]
    intro σ hσ
    have hε : 0 < σ - 2 := sub_pos.mpr hσ
    let C : ℝ := |Real.log 2 + logCounting f ⊤ 1| + 25 * (M : ℝ) * Real.log 5 +
      9 * (M : ℝ) * (σ - 2)⁻¹
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩⟩
    have hr1 : 1 ≤ r := by linarith
    have hr_pos : 0 < r := by linarith
    have hlog_le : Real.log r ≤ (σ - 2)⁻¹ * r ^ (σ - 2) := by
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr_pos (σ - 2))
      rw [Real.log_rpow hr_pos] at h2; exact (le_inv_mul_iff₀ hε).mpr (by linarith)
    have hr2_log : r ^ 2 * Real.log r ≤ (σ - 2)⁻¹ * r ^ σ :=
      calc r ^ 2 * Real.log r ≤ r ^ 2 * ((σ - 2)⁻¹ * r ^ (σ - 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (σ - 2)⁻¹ * (r ^ (2 : ℝ) * r ^ (σ - 2)) := by rw [Real.rpow_two]; ring
        _ = (σ - 2)⁻¹ * r ^ σ := by rw [← Real.rpow_add hr_pos]; congr 2; ring
    have hr2_le : r ^ 2 ≤ r ^ σ := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hr1 hσ.le
    have hconst : Real.log 2 + logCounting f ⊤ 1 ≤ |Real.log 2 + logCounting f ⊤ 1| * r ^ σ :=
      (le_abs_self _).trans
        (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hr1 (by linarith)))
    have hT_le : characteristic f ⊤ r ≤ C * r ^ σ := by
      have hprox := proximity_latticePoleSeries_le hN hM hα hb h37 hr
      have hcount := logCounting_latticePoleSeries_le hN hM hα hb hr1
      have hchar : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
      have h1 : 25 * (M : ℝ) * Real.log 5 * r ^ 2 ≤ 25 * (M : ℝ) * Real.log 5 * r ^ σ :=
        mul_le_mul_of_nonneg_left hr2_le (by positivity)
      have h2 : 9 * (M : ℝ) * r ^ 2 * Real.log r ≤ 9 * (M : ℝ) * (σ - 2)⁻¹ * r ^ σ := by
        nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      dsimp [C]; linarith
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le σ)]
    exact hT_le
  exact le_antisymm hup hlow

/-- **Theorem 7.1 (General properties, `main.tex:1447–1456`, `\label{prop ex1}`).** Under the
standing assumptions of Section 7.1, `latticePoleSeries N M b` is a transcendental meromorphic
function in class $\mathcal{B}$ of Nevanlinna order `2` with `∞` not an asymptotic value, poles
precisely `latticePole '' latticeIndexSet N`, all of multiplicity `M` and pole scale `b p`, and
`dimH (meromorphicEscapingSet f) = ENNReal.ofReal (poleSeriesCriticalExponent f)`. -/
theorem theorem7_1 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1)) :
    let f := latticePoleSeries N M b
    MeromorphicOn f Set.univ ∧ ValueDistribution.IsTranscendental f ∧ InClassB f ∧
    ValueDistribution.nevanlinnaOrder f = 2 ∧
    ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
    meromorphicPoles f = latticePole '' latticeIndexSet N ∧
    (∀ p ∈ latticeIndexSet N, poleMultiplicity f (latticePole p) = M ∧
      poleScale f (latticePole p) = b p) ∧
    dimH (meromorphicEscapingSet f) = ENNReal.ofReal (poleSeriesCriticalExponent f) := by
  let f := latticePoleSeries N M b
  have han := latticePoleSeries_analytic_props hN hM hα hb
  have hc4 := claim7_4 hN hM hα hb h37
  have hpoles := meromorphicPoles_latticePoleSeries hN hM hα hb
  have htr := isTranscendental_latticePoleSeries hN hM hα hb
  have hmult_le : ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ M := fun a ha ↦ by
    rw [hpoles] at ha; obtain ⟨p, hp, rfl⟩ := ha; exact (han.2.1 p hp).2.1.le
  obtain ⟨L, _, hIL, hLδ⟩ := proposition3_4_uniform hc4.2.1 hc4.2.2 hmult_le
  have hlow := le_dimH_meromorphicEscapingSet_of_inClassB htr hc4.2.1 hc4.2.2
    (finite_gt_of_forall_poleMultiplicity_le hmult_le)
  exact ⟨han.1, htr, hc4.2.1, nevanlinnaOrder_latticePoleSeries hN hM hα hb h37, hc4.2.2, hpoles,
    fun p hp ↦ ⟨(han.2.1 p hp).2.1, (han.2.1 p hp).2.2⟩, le_antisymm (hIL.trans hLδ) hlow⟩

/-- Maximal asymptotic pole multiplicity for the lattice series `latticePoleSeries N M b` is `M`.
-/
theorem lattice_maxPoleMultiplicityLimsup {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α)) :
    maxPoleMultiplicityLimsup (latticePoleSeries N M b) = M := by
  let f := latticePoleSeries N M b
  have han := latticePoleSeries_analytic_props hN hM hα hb
  have hpoles := meromorphicPoles_latticePoleSeries hN hM hα hb
  have hinf : (meromorphicPoles f).Infinite :=
    hpoles ▸ (latticeIndexSet_infinite N).image latticePole_injective.injOn
  have hfin : {a ∈ meromorphicPoles f | M < poleMultiplicity f a}.Finite :=
    finite_gt_of_forall_poleMultiplicity_le fun a ha ↦ by
      rw [hpoles] at ha; obtain ⟨p, hp, rfl⟩ := ha; exact (han.2.1 p hp).2.1.le
  obtain ⟨a, ha_pole, ha_eq⟩ := (infinite_eq_maxPoleMultiplicityLimsup hinf hfin).nonempty
  rw [hpoles] at ha_pole; obtain ⟨p, hp, rfl⟩ := ha_pole
  exact ha_eq.symm.trans (han.2.1 p hp).2.1

/-- Equivalence between `poleSeriesSummable` on `meromorphicPoles (latticePoleSeries N M b)` at
exponent `t` and summability over the lattice index set `latticeIndexSet N`. -/
theorem lattice_poleSeriesSummable_iff {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α)) (t : ℝ) :
    poleSeriesSummable (latticePoleSeries N M b) (meromorphicPoles (latticePoleSeries N M b)) M t ↔
      Summable (fun p : latticeIndexSet N ↦
        (b p.1 / ‖latticePole p.1‖ ^ (1 + 1 / (M : ℝ))) ^ t) := by
  have han := latticePoleSeries_analytic_props hN hM hα hb
  have hpoles := meromorphicPoles_latticePoleSeries hN hM hα hb
  let f_map : latticeIndexSet N → ↥(meromorphicPoles (latticePoleSeries N M b) \ {0}) := fun p ↦
    ⟨latticePole p.1, hpoles.symm ▸ ⟨p.1, p.2, rfl⟩, latticePole_ne_zero hN p.2⟩
  let e : latticeIndexSet N ≃ ↥(meromorphicPoles (latticePoleSeries N M b) \ {0}) :=
    Equiv.ofBijective f_map
      ⟨fun p q h ↦ Subtype.ext (latticePole_injective (congrArg Subtype.val h)),
       fun ⟨z, hz, _⟩ ↦ by rw [hpoles] at hz; obtain ⟨p, hp, rfl⟩ := hz; exact ⟨⟨p, hp⟩, rfl⟩⟩
  rw [poleSeriesSummable_iff, ← e.summable_iff]
  refine summable_congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  have he : (e p : ℂ) = latticePole p.1 := rfl
  rw [he, (han.2.1 p.1 p.2).2.2]

private lemma lattice_case1_coeff_bounds {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    {b : ℤ × ℤ → ℝ} (hb_eq : ∀ p ∈ latticeIndexSet N, b p = ‖latticePole p‖ ^ (-α)) :
    ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α) := fun p hp ↦ by
  rw [hb_eq p hp]
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_norm_latticePole hN hp)) _, le_rfl⟩

/-- Exact critical exponent `poleSeriesCriticalExponent (latticePoleSeries N M b)` in Case (1). -/
theorem poleSeriesCriticalExponent_lattice_case1 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb_eq : ∀ p ∈ latticeIndexSet N, b p = ‖latticePole p‖ ^ (-α)) :
    poleSeriesCriticalExponent (latticePoleSeries N M b) = 2 / (α + 1 + 1 / (M : ℝ)) := by
  have hb := lattice_case1_coeff_bounds hN hb_eq
  have hα_pos : 0 < α := (div_pos two_pos (Nat.cast_pos.mpr hM)).trans hα
  set c : ℝ := α + 1 + 1 / (M : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  rw [poleSeriesCriticalExponent_def, lattice_maxPoleMultiplicityLimsup hN hM hα hb,
    poleSeriesCriticalExponentOn_def]
  have hset : {t : ℝ | poleSeriesSummable (latticePoleSeries N M b)
      (meromorphicPoles (latticePoleSeries N M b)) M t} = Set.Ioi (2 / c) := by
    ext t
    rw [Set.mem_ofPred_eq, lattice_poleSeriesSummable_iff hN hM hα hb t, Set.mem_Ioi]
    have hcongr : (fun p : latticeIndexSet N ↦
        (b p.1 / ‖latticePole p.1‖ ^ (1 + 1 / (M : ℝ))) ^ t) =
        fun p : latticeIndexSet N ↦ ‖latticePole p.1‖ ^ (-(c * t)) := by
      ext p; have hpos := zero_lt_one.trans (one_lt_norm_latticePole hN p.2)
      rw [hb_eq p.1 p.2, ← Real.rpow_sub hpos, ← Real.rpow_mul hpos.le]; congr 1; dsimp [c]; ring
    rw [hcongr]
    exact ⟨fun hsum ↦ by
      by_contra hle
      exact not_summable_norm_latticePole_rpow_neg hN
        (by linarith [(le_div_iff₀ hc_pos).mp (not_lt.mp hle)]) hsum,
      fun hgt ↦ summable_norm_latticePole_rpow_neg hN (by linarith [(div_lt_iff₀ hc_pos).mp hgt])⟩
  rw [hset, csInf_Ioi]

/-- **Theorem 7.1, Case (1) (`main.tex:1450–1453, 1538–1546`).** When `b p = ‖latticePole p‖ ^ (-α)`
for all `p ∈ latticeIndexSet N`, the escaping set has exact Hausdorff dimension
`ENNReal.ofReal (2 / (α + 1 + 1 / M))`, with `2 / (α + 1 + 1 / M) ∈ (0, 2 / (1 + 3 / M))`. -/
theorem theorem7_1_case1 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb_eq : ∀ p ∈ latticeIndexSet N, b p = ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1)) :
    dimH (meromorphicEscapingSet (latticePoleSeries N M b)) =
      ENNReal.ofReal (2 / (α + 1 + 1 / (M : ℝ))) ∧
    0 < 2 / (α + 1 + 1 / (M : ℝ)) ∧
    2 / (α + 1 + 1 / (M : ℝ)) < 2 / (1 + 3 / (M : ℝ)) := by
  have hb := lattice_case1_coeff_bounds hN hb_eq
  have hα_pos : 0 < α := (div_pos two_pos (Nat.cast_pos.mpr hM)).trans hα
  set c : ℝ := α + 1 + 1 / (M : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hdim := (theorem7_1 hN hM hα hb h37).2.2.2.2.2.2.2
  have hcrit := poleSeriesCriticalExponent_lattice_case1 hN hM hα hb_eq
  refine ⟨hdim.trans (by rw [hcrit]), div_pos two_pos hc_pos,
    div_lt_div_of_pos_left two_pos (by positivity) ?_⟩
  have : 3 / (M : ℝ) = 2 / (M : ℝ) + 1 / (M : ℝ) := by ring
  dsimp [c]; linarith

/-- Exact critical exponent `poleSeriesCriticalExponent (latticePoleSeries N M b) = 0` in
Case (2). -/
theorem poleSeriesCriticalExponent_lattice_case2 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb_eq : ∀ p ∈ latticeIndexSet N, b p = Real.exp (-‖latticePole p‖))
    (hb_le : ∀ p ∈ latticeIndexSet N, b p ≤ ‖latticePole p‖ ^ (-α)) :
    poleSeriesCriticalExponent (latticePoleSeries N M b) = 0 := by
  have hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α) := fun p hp ↦
    ⟨hb_eq p hp ▸ Real.exp_pos _, hb_le p hp⟩
  rw [poleSeriesCriticalExponent_def, lattice_maxPoleMultiplicityLimsup hN hM hα hb,
    poleSeriesCriticalExponentOn_def]
  have hset : {t : ℝ | poleSeriesSummable (latticePoleSeries N M b)
      (meromorphicPoles (latticePoleSeries N M b)) M t} = Set.Ioi 0 := by
    ext t
    rw [Set.mem_ofPred_eq, lattice_poleSeriesSummable_iff hN hM hα hb t, Set.mem_Ioi]
    constructor
    · intro hsum; by_contra hle; push Not at hle
      have : Infinite (latticeIndexSet N) := (latticeIndexSet_infinite N).to_subtype
      have hge1 : ∀ p : latticeIndexSet N,
          1 ≤ (b p.1 / ‖latticePole p.1‖ ^ (1 + 1 / (M : ℝ))) ^ t := fun p ↦ by
        have hx1 := one_lt_norm_latticePole hN p.2
        have hden : 1 ≤ ‖latticePole p.1‖ ^ (1 + 1 / (M : ℝ)) :=
          Real.one_le_rpow hx1.le (by positivity)
        have hnum : b p.1 ≤ 1 := by
          rw [hb_eq p.1 p.2]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _))
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
          (div_pos (hb p.1 p.2).1 (zero_lt_one.trans_le hden))
          (div_le_one_of_le₀ (hnum.trans hden) (by linarith)) hle
      linarith [ge_of_tendsto hsum.tendsto_cofinite_zero (Filter.Eventually.of_forall hge1)]
    · intro ht
      have hsum3 := (summable_norm_latticePole_rpow_neg hN (by norm_num : (2 : ℝ) < 3)).mul_left
        (6 / t ^ 3)
      refine hsum3.of_nonneg_of_le
        (fun p ↦ Real.rpow_nonneg (div_nonneg (hb p.1 p.2).1.le
          (Real.rpow_nonneg (norm_nonneg _) _)) _) fun p ↦ ?_
      set x := ‖latticePole p.1‖
      have hx1 := one_lt_norm_latticePole hN p.2
      have hden : (1 : ℝ) ≤ x ^ (1 + 1 / (M : ℝ)) := Real.one_le_rpow hx1.le (by positivity)
      have hstep1 : (b p.1 / x ^ (1 + 1 / (M : ℝ))) ^ t ≤ Real.exp (-(t * x)) := by
        rw [hb_eq p.1 p.2]
        exact (Real.rpow_le_rpow (by positivity) (div_le_self (Real.exp_pos _).le hden)
          ht.le).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
      have hexp_ge : (t * x) ^ 3 / 6 ≤ Real.exp (t * x) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (t * x) (by positivity) 3
      refine hstep1.trans ?_
      rw [Real.exp_neg, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (zero_le_one.trans hx1.le), Real.rpow_natCast]
      exact (inv_anti₀ (by positivity) hexp_ge).trans_eq
        (by rw [inv_div, mul_pow, div_eq_mul_inv, mul_inv]; ring)
  rw [hset, csInf_Ioi]

/-- **Theorem 7.1, Case (2) (`main.tex:1454, 1551–1559`).** When `b p = Real.exp (-‖latticePole p‖)`
satisfies the standing bound `b p ≤ ‖latticePole p‖ ^ (-α)` on `latticeIndexSet N`, the escaping
set has Hausdorff dimension `0`. -/
theorem theorem7_1_case2 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb_eq : ∀ p ∈ latticeIndexSet N, b p = Real.exp (-‖latticePole p‖))
    (hb_le : ∀ p ∈ latticeIndexSet N, b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤ (2 : ℝ)⁻¹ ^ (M + 1)) :
    dimH (meromorphicEscapingSet (latticePoleSeries N M b)) = 0 := by
  have hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α) := fun p hp ↦
    ⟨hb_eq p hp ▸ Real.exp_pos _, hb_le p hp⟩
  have hdim := (theorem7_1 hN hM hα hb h37).2.2.2.2.2.2.2
  rw [hdim, poleSeriesCriticalExponent_lattice_case2 hN hM hα hb_eq hb_le, ENNReal.ofReal_zero]

/-- In Case (1) of Theorem 7.1, the pole series diverges at its critical exponent
`2 / (α + 1 + 1 / M)`. -/
theorem not_poleSeriesSummable_lattice_case1 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb_eq : ∀ p ∈ latticeIndexSet N, b p = ‖latticePole p‖ ^ (-α)) :
    ¬ poleSeriesSummable (latticePoleSeries N M b) (meromorphicPoles (latticePoleSeries N M b))
      (maxPoleMultiplicityLimsup (latticePoleSeries N M b))
      (poleSeriesCriticalExponent (latticePoleSeries N M b)) := by
  have hb := lattice_case1_coeff_bounds hN hb_eq
  have hα_pos : 0 < α := (div_pos two_pos (Nat.cast_pos.mpr hM)).trans hα
  have hc_pos : 0 < α + 1 + 1 / (M : ℝ) := by positivity
  rw [poleSeriesCriticalExponent_lattice_case1 hN hM hα hb_eq,
    lattice_maxPoleMultiplicityLimsup hN hM hα hb,
    lattice_poleSeriesSummable_iff hN hM hα hb]
  intro hsum
  refine not_summable_norm_latticePole_rpow_neg hN le_rfl (hsum.congr fun p ↦ ?_)
  have hpos := zero_lt_one.trans (one_lt_norm_latticePole hN p.2)
  rw [hb_eq p.1 p.2, ← Real.rpow_sub hpos, ← Real.rpow_mul hpos.le]
  congr 1; field_simp [hc_pos.ne']; ring

/-- In Case (2) of Theorem 7.1, the pole series diverges at its critical exponent `0`. -/
theorem not_poleSeriesSummable_lattice_case2 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ}
    (hα : 2 / (M : ℝ) < α) {b : ℤ × ℤ → ℝ}
    (hb_eq : ∀ p ∈ latticeIndexSet N, b p = Real.exp (-‖latticePole p‖))
    (hb_le : ∀ p ∈ latticeIndexSet N, b p ≤ ‖latticePole p‖ ^ (-α)) :
    ¬ poleSeriesSummable (latticePoleSeries N M b) (meromorphicPoles (latticePoleSeries N M b))
      (maxPoleMultiplicityLimsup (latticePoleSeries N M b))
      (poleSeriesCriticalExponent (latticePoleSeries N M b)) := by
  have hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α) := fun p hp ↦
    ⟨hb_eq p hp ▸ Real.exp_pos _, hb_le p hp⟩
  have hpoles := meromorphicPoles_latticePoleSeries hN hM hα hb
  have hinf : (meromorphicPoles (latticePoleSeries N M b)).Infinite :=
    hpoles ▸ (latticeIndexSet_infinite N).image latticePole_injective.injOn
  rw [poleSeriesCriticalExponent_lattice_case2 hN hM hα hb_eq hb_le]
  exact not_poleSeriesSummable_zero_of_infinite _ hinf _

/-- Existential corollary of Theorem 7.1, Case (2): for every `M ≥ 1`, there exists a
transcendental meromorphic function `f ∈ B` of Nevanlinna order `2` with `∞ ∉ AV(f)`, all poles of
multiplicity `M`, and `dimH (meromorphicEscapingSet f) = 0`. -/
theorem exists_finiteOrder_dimH_zero {M : ℕ} (hM : 1 ≤ M) :
    ∃ f : ℂ → ℂ, ValueDistribution.IsTranscendental f ∧ InClassB f ∧
      ValueDistribution.nevanlinnaOrder f = 2 ∧
      ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      (∀ a ∈ meromorphicPoles f, poleMultiplicity f a = M) ∧
      dimH (meromorphicEscapingSet f) = 0 := by
  have hα : 2 / (M : ℝ) < 3 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM)]
    linarith [Nat.one_le_cast (α := ℝ).mpr hM]
  obtain ⟨N, hN, hb, h37⟩ := exists_lattice_threshold_exp hM hα
  let f := latticePoleSeries N M (fun p ↦ Real.exp (-‖latticePole p‖))
  have h1 := theorem7_1 hN hM hα hb h37
  have h2 := theorem7_1_case2 hN hM hα (fun _ _ ↦ rfl) (fun p hp ↦ (hb p hp).2) h37
  refine ⟨f, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, fun a ha ↦ ?_, h2⟩
  rw [h1.2.2.2.2.2.1] at ha; obtain ⟨p, hp, rfl⟩ := ha; exact (h1.2.2.2.2.2.2.1 p hp).1

end LatticeOrderAndTheorem71

end Papers.arxiv_2103_02254
