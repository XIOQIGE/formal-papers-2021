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

public import PaperLib.Dynamics.Meromorphic.OrderBounds
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Setup and Pole-Tract Estimates for Class $\mathcal{B}$ Meromorphic Escaping Sets

Paper-level definitions and local pole-tract estimates for Mayer–Urbański (*The exact value of
Hausdorff dimension of escaping sets of class $\mathcal{B}$ meromorphic functions*,
`main.tex`, Sections 1–3.1 and 6), built directly on
`PaperLib.Dynamics.Meromorphic.OrderBounds`:

1. **Exterior disks, pole-tract unions, and orbit-restricted escaping sets**:
   `exteriorDisk` ($\mathbb{D}_R^*$), `poleTractUnion`
   ($\mathcal{U}(S, R) = \bigcup_{a \in S} U_f(a, R)$), and `escapingThroughPoles`
   ($\mathcal{I}(f, \mathcal{U}_{M, R})$), together with the threshold-invariance identity
   `escapingThroughPoles_eq_of_le` ($\mathcal{I}(f, \mathcal{U}_{M, R}) =
   \mathcal{I}(f, \mathcal{U}_{M, R_0})$ for $R \ge R_0$).
2. **Critical-exponent bridges (`Definition 1.2`)**: uniform multiplicity wrappers and
   monotonicity `poleSeriesCriticalExponentLE_mono` in the truncation level $M$.
3. **Uniformization and distortion (`Lemmas 3.1–3.3`, Equations `(3.5)–(3.13)`)**:
   - Rotation-normalized conformal uniformization `exists_poleTract_conformal_map`
     achieving $\Psi_a'(a) = b^{-1}$ for any $m$-th root $b$ of the trailing coefficient.
   - Koebe disk inclusions, Euclidean diameter bounds `diam_poleTract_le` /
     `ediam_poleTract_le`, the $4R \to 2R \to R$ exterior-disk containment lemma
     `poleTract_subset_exteriorDisk_of_not_disjoint`, and bad-pole avoidance threshold
     `exists_radius_avoiding_bad_poles`.
   - Inverse-branch derivative bound `norm_deriv_inverse_branch_on_poleTract_le`
     (`Equation (3.13)`) and self-paired pole contraction
     `poleScale_div_norm_rpow_le_self_contraction`.
4. **Invariant core and pullback `dimH` preservation**:
   `poleTractEscapingCore` ($\mathcal{E}^0(f, S, R, r)$) and pullback invariance of
   Hausdorff dimension along `meroEval f` (`dimH_preimage_meroEval_le`,
   `dimH_preimage_iterate_meroEval_le`).

## Main declarations

* `exteriorDisk`, `poleTractUnion`, `escapingThroughPoles`
* `poleTract_inter_meroExteriorPreimage_eq`, `escapingThroughPoles_eq_of_le`
* `poleSeriesCriticalExponentLE_mono`
* `exists_poleTract_conformal_map`, `poleTract_koebe_inclusions`,
  `diam_poleTract_le`, `ediam_poleTract_le`,
  `poleTract_subset_exteriorDisk_of_not_disjoint`,
  `exists_radius_avoiding_bad_poles`,
  `norm_deriv_inverse_branch_on_poleTract_le`,
  `poleScale_div_norm_rpow_le_self_contraction`
* `poleTractEscapingCore`, `hasInfiniteMeromorphicOrbit_iterate`,
  `meroEval_eq_of_analyticAt`,
  `dimH_preimage_meroEval_le`, `dimH_preimage_iterate_meroEval_le`

## Source correspondence

Corresponds to `main.tex`:
* `\label{5}`, `\label{6}`, `\label{critical expo}`, `(1.1)–(1.4)`:
  `Dynamics.meromorphicEscapingSet`, `Dynamics.meromorphicEventuallyLargeSet`,
  `Dynamics.poleSeriesCriticalExponent`, `Dynamics.poleSeriesCriticalExponentLE`.
* Section 2, `(2.1)` (`\D_R^*`): `exteriorDisk`.
* Section 3.1, `\label{14}` (`Lemma 3.1`): `exists_poleTract_conformal_map`.
* Section 3.1, `\label{15}` (`Lemma 3.2`), `(3.6)–(3.10)`:
  `poleTract_koebe_inclusions`, `diam_poleTract_le`,
  `poleTract_subset_exteriorDisk_of_not_disjoint`.
* Section 3.1, `\label{18}` (`Lemma 3.3`), `\label{21}` (`(3.13)`):
  `Dynamics.norm_deriv_meroEval_bounds_on_poleTract`,
  `norm_deriv_inverse_branch_on_poleTract_le`.
* Section 6 (`\cU_{M, R}`, `\esc(f, \cU_{M, R})`):
  `poleTractUnion`, `escapingThroughPoles`,
  `escapingThroughPoles_eq_of_le`.

## Formalization notes

None in this module; the off-diagonal uniform contraction claim of Remark 3.5 (`\label{33}`) is
analyzed and refuted with a compiling counterexample in `Remark35Erratum.lean`.
-/

public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal NNReal

/-! ### Section 1: Exterior Disks, Pole-Tract Unions, and Orbit-Restricted Escaping Sets -/

section RegionsAndOrbits

/-- Exterior open disk $\mathbb{D}_R^* := \{z \in \mathbb{C} \mid R < \|z\|\}$. -/
def exteriorDisk (R : ℝ) : Set ℂ :=
  {z : ℂ | R < ‖z‖}

/-- Definitional formula for `exteriorDisk`. -/
theorem exteriorDisk_def (R : ℝ) : exteriorDisk R = {z : ℂ | R < ‖z‖} := by rfl

/-- Membership characterization for `exteriorDisk`. -/
@[simp, grind =]
theorem mem_exteriorDisk_iff {R : ℝ} {z : ℂ} : z ∈ exteriorDisk R ↔ R < ‖z‖ := by rfl

/-- `exteriorDisk R` is open in `ℂ`. -/
theorem isOpen_exteriorDisk (R : ℝ) : IsOpen (exteriorDisk R) :=
  isOpen_lt continuous_const continuous_norm

/-- `exteriorDisk` is antitone in `R`. -/
theorem antitone_exteriorDisk : Antitone exteriorDisk := fun _ _ hR _ hz ↦
  hR.trans_lt (mem_exteriorDisk_iff.mp hz)

/-- Positive witness for `exteriorDisk`: `2 ∈ exteriorDisk 1`. -/
theorem two_mem_exteriorDisk_one : (2 : ℂ) ∈ exteriorDisk 1 := by
  rw [mem_exteriorDisk_iff, Complex.norm_ofNat]
  norm_num

/-- Negative witness for `exteriorDisk`: `0 ∉ exteriorDisk 1`. -/
theorem zero_notMem_exteriorDisk_one : (0 : ℂ) ∉ exteriorDisk 1 := by
  rw [mem_exteriorDisk_iff, norm_zero]
  norm_num

/-- Union of pole tracts $\mathcal{U}(S, R) := \bigcup_{a \in S} U_f(a, R)$ over a set of poles
$S \subseteq \mathbb{C}$ at threshold $R \in \mathbb{R}$. -/
noncomputable def poleTractUnion (f : ℂ → ℂ) (S : Set ℂ) (R : ℝ) : Set ℂ :=
  ⋃ a ∈ S, poleTract f a R

/-- Definitional formula for `poleTractUnion`. -/
theorem poleTractUnion_def (f : ℂ → ℂ) (S : Set ℂ) (R : ℝ) :
    poleTractUnion f S R = ⋃ a ∈ S, poleTract f a R := by rfl

/-- Membership characterization for `poleTractUnion`. -/
@[simp, grind =]
theorem mem_poleTractUnion_iff {f : ℂ → ℂ} {S : Set ℂ} {R : ℝ} {z : ℂ} :
    z ∈ poleTractUnion f S R ↔ ∃ a ∈ S, z ∈ poleTract f a R := by
  simp only [poleTractUnion_def, mem_iUnion, exists_prop]

/-- For `f` meromorphic on `ℂ`, `poleTractUnion f S R` is open in `ℂ`. -/
theorem isOpen_poleTractUnion {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (S : Set ℂ) (R : ℝ) :
    IsOpen (poleTractUnion f S R) := by
  rw [poleTractUnion_def]
  exact isOpen_biUnion fun a _ ↦ isOpen_poleTract hf a R

/-- `poleTractUnion f S R` is antitone in `R`. -/
theorem antitone_poleTractUnion (f : ℂ → ℂ) (S : Set ℂ) : Antitone (poleTractUnion f S) :=
  fun _ _ hR _ hz ↦ by
  rcases mem_poleTractUnion_iff.mp hz with ⟨a, ha, hza⟩
  exact mem_poleTractUnion_iff.mpr ⟨a, ha, antitone_poleTract f a hR hza⟩

/-- `poleTractUnion f S R` is monotone in `S`. -/
theorem poleTractUnion_mono_set {f : ℂ → ℂ} {S₁ S₂ : Set ℂ} (hS : S₁ ⊆ S₂) (R : ℝ) :
    poleTractUnion f S₁ R ⊆ poleTractUnion f S₂ R := fun _ hz ↦ by
  rcases mem_poleTractUnion_iff.mp hz with ⟨a, ha, hza⟩
  exact mem_poleTractUnion_iff.mpr ⟨a, hS ha, hza⟩

/-- `poleTractUnion f S R` is contained in `meroExteriorPreimage f R`. -/
theorem poleTractUnion_subset_meroExteriorPreimage (f : ℂ → ℂ) (S : Set ℂ) (R : ℝ) :
    poleTractUnion f S R ⊆ meroExteriorPreimage f R := fun _ hz ↦ by
  rcases mem_poleTractUnion_iff.mp hz with ⟨a, _, hza⟩
  exact poleTract_subset_meroExteriorPreimage f a R hza

/-- `poleTractUnion f ∅ R = ∅`. -/
@[simp]
theorem poleTractUnion_empty (f : ℂ → ℂ) (R : ℝ) : poleTractUnion f ∅ R = ∅ := by
  ext z; simp

/-- Positive witness for `poleTractUnion`:
`1 ∈ poleTractUnion (fun z ↦ (z - 1)⁻¹) {1} 1`. -/
theorem one_mem_poleTractUnion_inv_sub_one :
    (1 : ℂ) ∈ poleTractUnion (fun z : ℂ ↦ (z - 1)⁻¹) {1} 1 :=
  mem_poleTractUnion_iff.mpr ⟨1, mem_singleton 1, one_mem_poleTract_inv_sub_one⟩

/-- Negative witness for `poleTractUnion`:
`3 ∉ poleTractUnion (fun z ↦ (z - 1)⁻¹) {1} 1`. -/
theorem three_notMem_poleTractUnion_inv_sub_one :
    (3 : ℂ) ∉ poleTractUnion (fun z : ℂ ↦ (z - 1)⁻¹) {1} 1 := by
  rw [mem_poleTractUnion_iff]
  rintro ⟨a, ha, h3⟩
  rw [mem_singleton_iff.mp ha] at h3
  exact three_notMem_poleTract_inv_sub_one h3

/-- For `f ∈ B`, `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), any pole
`a ∈ meromorphicPoles f`, and `R ≥ R₀`, intersecting `poleTract f a R₀` with
`meroExteriorPreimage f R` yields `poleTract f a R`. -/
theorem poleTract_inter_meroExteriorPreimage_eq {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    poleTract f a R₀ ∩ meroExteriorPreimage f R = poleTract f a R := by
  refine Subset.antisymm ?_
    (subset_inter (antitone_poleTract f a hR) (poleTract_subset_meroExteriorPreimage f a R))
  intro z ⟨hz0, hzW⟩
  rcases eq_or_ne z a with rfl | hza
  · exact self_mem_poleTract ha R
  · obtain ⟨Ψ, Φ, _, _, _, hright, _, hΦ_0, _, _, hbij, hspec⟩ :=
      exists_poleTract_biholomorphism hfB hR₀ hS ha
    obtain ⟨hz_np, hz_eq⟩ := hspec z hz0 hza
    have hR_pos : 0 < R := hR₀.trans_le hR
    have hgt : R < ‖meroEval f z‖ := by
      rcases mem_meroExteriorPreimage_iff.mp hzW with hp | hgt
      · omega
      · exact hgt
    set m := poleMultiplicity f a
    have hm_pos : 0 < m := mem_meromorphicPoles_iff.mp ha
    have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hΨ_ne : Ψ z ≠ 0 := by
      intro h0
      have h1 := hright hz0
      rw [h0, hΦ_0] at h1
      exact hza h1.symm
    have hnorm_pos : 0 < ‖Ψ z‖ := norm_pos_iff.mpr hΨ_ne
    have hinv_gt : R < (‖Ψ z‖ ^ m)⁻¹ := by
      simpa [hz_eq, norm_inv, norm_pow] using hgt
    have hpow_lt : ‖Ψ z‖ ^ m < R⁻¹ :=
      (lt_inv_comm₀ hR_pos (pow_pos hnorm_pos m)).mp hinv_gt
    have hrpow_lt : ‖Ψ z‖ < R ^ (-1 / (m : ℝ)) := by
      have h1 : ‖Ψ z‖ ^ m < (R ^ (-1 / (m : ℝ))) ^ m := by
        rw [← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hR_pos.le]
        have hexp : (-1 / (m : ℝ)) * (m : ℝ) = -1 := by field_simp [hm_real.ne']
        rwa [hexp, Real.rpow_neg_one]
      by_contra hge
      exact h1.not_ge (pow_le_pow_left₀ (by positivity) (not_lt.mp hge) m)
    have hΦ_in : Φ (Ψ z) ∈ poleTract f a R :=
      (hbij R hR).2.mapsTo (mem_ball_zero_iff.mpr hrpow_lt)
    rwa [hright hz0] at hΦ_in

/-- For `f ∈ B`, `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), any
`S ⊆ meromorphicPoles f`, and `R ≥ R₀`,
`poleTractUnion f S R₀ ∩ meroExteriorPreimage f R = poleTractUnion f S R`. -/
theorem poleTractUnion_inter_meroExteriorPreimage_eq {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {S : Set ℂ}
    (hS : S ⊆ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    poleTractUnion f S R₀ ∩ meroExteriorPreimage f R = poleTractUnion f S R := by
  ext z
  simp only [mem_inter_iff, mem_poleTractUnion_iff]
  refine ⟨fun ⟨⟨a, ha, hza⟩, hzW⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, hza⟩ ↦
    ⟨⟨a, ha, antitone_poleTract f a hR hza⟩, poleTract_subset_meroExteriorPreimage f a R hza⟩⟩
  rw [← poleTract_inter_meroExteriorPreimage_eq hfB hR₀ hS_cl (hS ha) hR]
  exact ⟨hza, hzW⟩

/-- For `f ∈ B`, `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), any
`S ⊆ meromorphicPoles f`, and any `R ≥ R₀`, `meromorphicOrbitInSet f (poleTractUnion f S R)`
equals `meromorphicOrbitInSet f (poleTractUnion f S R₀)`. -/
theorem meromorphicOrbitInSet_poleTractUnion_eq {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {S : Set ℂ}
    (hS : S ⊆ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    meromorphicOrbitInSet f (poleTractUnion f S R) =
      meromorphicOrbitInSet f (poleTractUnion f S R₀) := by
  refine Subset.antisymm (meromorphicOrbitInSet_mono ?_) fun z hz ↦ ?_
  · intro w hw
    rcases mem_poleTractUnion_iff.mp hw with ⟨a, ha, hwa⟩
    exact mem_poleTractUnion_iff.mpr ⟨a, ha, antitone_poleTract f a hR hwa⟩
  · rcases mem_meromorphicOrbitInSet_iff.mp hz with ⟨hesc, N, hN1, hN⟩
    have htend := (mem_meromorphicEscapingSet_iff.mp hesc).2
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend (Filter.Ioi_mem_atTop R))
    let N₂ := max N N₁
    refine mem_meromorphicOrbitInSet_iff.mpr ⟨hesc, N₂, hN1.trans (le_max_left N N₁), ?_⟩
    intro n hn
    have hU₀ := hN n ((le_max_left N N₁).trans hn)
    have hW : (meroEval f)^[n] z ∈ meroExteriorPreimage f R := by
      rw [mem_meroExteriorPreimage_iff]
      right
      simpa only [Function.iterate_succ_apply'] using
        Set.mem_Ioi.mp (hN₁ (n + 1) (((le_max_right N N₁).trans hn).trans (Nat.le_succ n)))
    rw [← poleTractUnion_inter_meroExteriorPreimage_eq hfB hR₀ hS_cl hS hR]
    exact ⟨hU₀, hW⟩

/-- Escaping points whose forward orbits eventually stay in the bounded-multiplicity pole-tract
union $\mathcal{U}_{M, R} = \bigcup_{a \in \mathcal{P}_{\le M}(f)} U_f(a, R)$. -/
noncomputable def escapingThroughPoles (f : ℂ → ℂ) (M : ℕ) (R : ℝ) : Set ℂ :=
  meromorphicOrbitInSet f (poleTractUnion f (meromorphicPolesLE f M) R)

/-- Definitional formula for `escapingThroughPoles`. -/
theorem escapingThroughPoles_def (f : ℂ → ℂ) (M : ℕ) (R : ℝ) :
    escapingThroughPoles f M R =
      meromorphicOrbitInSet f (poleTractUnion f (meromorphicPolesLE f M) R) := by rfl

/-- Membership characterization for `escapingThroughPoles`. -/
@[simp, grind =]
theorem mem_escapingThroughPoles_iff {f : ℂ → ℂ} {M : ℕ} {R : ℝ} {z : ℂ} :
    z ∈ escapingThroughPoles f M R ↔
      z ∈ meromorphicEscapingSet f ∧
        ∃ N ≥ 1, ∀ n ≥ N, (meroEval f)^[n] z ∈ poleTractUnion f (meromorphicPolesLE f M) R := by
  rw [escapingThroughPoles_def, mem_meromorphicOrbitInSet_iff]

/-- Every point of `escapingThroughPoles f M R` belongs to `meromorphicEscapingSet f`. -/
theorem escapingThroughPoles_subset_escapingSet (f : ℂ → ℂ) (M : ℕ) (R : ℝ) :
    escapingThroughPoles f M R ⊆ meromorphicEscapingSet f :=
  meromorphicOrbitInSet_subset_escapingSet f _

/-- `escapingThroughPoles f M R` is monotone in the multiplicity bound `M`. -/
theorem escapingThroughPoles_mono_level {f : ℂ → ℂ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (R : ℝ) :
    escapingThroughPoles f M₁ R ⊆ escapingThroughPoles f M₂ R :=
  meromorphicOrbitInSet_mono (poleTractUnion_mono_set (meromorphicPolesLE_mono hM) R)

/-- For `f ∈ B`, `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), and `R ≥ R₀`,
`escapingThroughPoles f M R = escapingThroughPoles f M R₀`. -/
theorem escapingThroughPoles_eq_of_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) (M : ℕ) {R : ℝ} (hR : R₀ ≤ R) :
    escapingThroughPoles f M R = escapingThroughPoles f M R₀ :=
  meromorphicOrbitInSet_poleTractUnion_eq hfB hR₀ hS (meromorphicPolesLE_subset f M) hR

/-- If `meromorphicPolesLE f M` is finite, then `escapingThroughPoles f M R = ∅` for every
`f ∈ B` and `R ≥ R₀`. -/
theorem escapingThroughPoles_eq_empty_of_finite {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {M : ℕ}
    (hfin : (meromorphicPolesLE f M).Finite) {R : ℝ} (hR : R₀ ≤ R) :
    escapingThroughPoles f M R = ∅ := by
  have hbdd : Bornology.IsBounded (poleTractUnion f (meromorphicPolesLE f M) R) := by
    rw [poleTractUnion_def]
    exact (Bornology.isBounded_biUnion hfin).mpr fun a ha ↦
      isBounded_poleTract hfB hR₀ hS (meromorphicPolesLE_subset f M ha) hR
  obtain ⟨B, hB⟩ := hbdd.subset_ball (0 : ℂ)
  ext z
  simp only [mem_escapingThroughPoles_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hesc N _ hN
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((mem_meromorphicEscapingSet_iff.mp hesc).2 (Filter.Ici_mem_atTop B))
  let k := max N n
  have hmem := hB (hN k (le_max_left N n))
  rw [mem_ball_zero_iff] at hmem
  exact hmem.not_ge (hn k (le_max_right N n))

/-- Negative witness for `escapingThroughPoles`: for `z ↦ (z - 1)⁻¹`,
`0 ∉ escapingThroughPoles (fun z ↦ (z - 1)⁻¹) 1 1`. -/
theorem zero_notMem_escapingThroughPoles_inv_sub_one :
    (0 : ℂ) ∉ escapingThroughPoles (fun z : ℂ ↦ (z - 1)⁻¹) 1 1 := by
  have hsub : closure (finiteSingularValues (fun z : ℂ ↦ (z - 1)⁻¹)) ⊆ Metric.ball (0 : ℂ) 1 := by
    simp [finiteSingularValues_inv_sub_one]
  have hfin : (meromorphicPolesLE (fun z : ℂ ↦ (z - 1)⁻¹) 1).Finite :=
    (Set.finite_singleton (1 : ℂ)).subset fun z hz ↦ by
      have hp := mem_meromorphicPoles_iff.mpr (mem_meromorphicPolesLE_iff.mp hz).1
      simpa using hp
  rw [escapingThroughPoles_eq_empty_of_finite inClassB_inv_sub_one one_pos hsub hfin le_rfl]
  exact Set.notMem_empty 0

/-- Negative witness for `escapingThroughPoles`: for `Complex.exp`,
`escapingThroughPoles Complex.exp 1 1 = ∅`. -/
theorem escapingThroughPoles_exp_eq_empty :
    escapingThroughPoles Complex.exp 1 1 = ∅ := by
  have hsub : closure (finiteSingularValues Complex.exp) ⊆ Metric.ball (0 : ℂ) 1 := by
    simp [finiteSingularValues_exp]
  have hfin : (meromorphicPolesLE Complex.exp 1).Finite := by
    have hempty : meromorphicPolesLE Complex.exp 1 = ∅ := by
      ext z
      simp only [mem_meromorphicPolesLE_iff, mem_empty_iff_false, iff_false, not_and]
      intro hp _
      have hz : z ∈ meromorphicPoles Complex.exp := mem_meromorphicPoles_iff.mpr hp
      rw [Complex.differentiable_exp.meromorphicPoles_eq_empty] at hz
      exact hz
    rw [hempty]
    exact finite_empty
  exact escapingThroughPoles_eq_empty_of_finite inClassB_exp one_pos hsub hfin le_rfl

end RegionsAndOrbits

/-! ### Section 2: Critical-Exponent Bridges and Truncation Monotonicity -/

section CriticalExponentBridges

/-- A uniform multiplicity bound `∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B` implies
cofinite boundedness `{a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite`. -/
theorem finite_gt_of_forall_poleMultiplicity_le {f : ℂ → ℂ} {B : ℕ}
    (hB : ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B) :
    {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite := by
  refine finite_empty.subset fun a ⟨ha, hgt⟩ ↦ ?_
  exact absurd (hB a ha) (not_le.mpr hgt)

/-- Under a uniform pole-multiplicity bound, `0 ≤ poleSeriesCriticalExponent f ≤ 2` whenever
`f ∈ B` and `meromorphicPoles f` is infinite. -/
theorem poleSeriesCriticalExponent_mem_Icc_of_uniform_bound {f : ℂ → ℂ} (hfB : InClassB f)
    (hinf : (meromorphicPoles f).Infinite) {B : ℕ}
    (hB : ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B) :
    0 ≤ poleSeriesCriticalExponent f ∧ poleSeriesCriticalExponent f ≤ 2 :=
  poleSeriesCriticalExponent_mem_Icc hfB hinf (finite_gt_of_forall_poleMultiplicity_le hB)

/-- For `f ∈ B` and `M₁ ≤ M₂`, `poleMultiplicityLimsupLE f M₁ ≤ poleMultiplicityLimsupLE f M₂`
whenever `meromorphicPolesLE f M₁` is infinite. -/
theorem poleMultiplicityLimsupLE_mono {f : ℂ → ℂ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (hinf₁ : (meromorphicPolesLE f M₁).Infinite) :
    poleMultiplicityLimsupLE f M₁ ≤ poleMultiplicityLimsupLE f M₂ := by
  have hinf₂ : (meromorphicPolesLE f M₂).Infinite := hinf₁.mono (meromorphicPolesLE_mono hM)
  have hspec₁ := poleMultiplicityLimsupLE_spec hinf₁
  have hspec₂ := poleMultiplicityLimsupLE_spec hinf₂
  by_contra hlt
  have hgt : poleMultiplicityLimsupLE f M₂ < poleMultiplicityLimsupLE f M₁ := not_le.mp hlt
  have hinf_eq := hspec₁.2.2.2
  have hfin_gt := hspec₂.2.2.1
  exact hinf_eq (hfin_gt.subset fun a ⟨ha₁, heq⟩ ↦
    ⟨meromorphicPolesLE_mono hM ha₁, heq ▸ hgt⟩)

/-- For `f ∈ B` and `M₁ ≤ M₂` with `(meromorphicPolesLE f M₁).Infinite`, the truncated critical
exponent is monotone: `poleSeriesCriticalExponentLE f M₁ ≤ poleSeriesCriticalExponentLE f M₂`. -/
theorem poleSeriesCriticalExponentLE_mono {f : ℂ → ℂ} (hfB : InClassB f) {M₁ M₂ : ℕ}
    (hM : M₁ ≤ M₂) (hinf₁ : (meromorphicPolesLE f M₁).Infinite) :
    poleSeriesCriticalExponentLE f M₁ ≤ poleSeriesCriticalExponentLE f M₂ := by
  have hinf₂ : (meromorphicPolesLE f M₂).Infinite := hinf₁.mono (meromorphicPolesLE_mono hM)
  have hμ_le : poleMultiplicityLimsupLE f M₁ ≤ poleMultiplicityLimsupLE f M₂ :=
    poleMultiplicityLimsupLE_mono hM hinf₁
  have hμ₁_pos : 0 < poleMultiplicityLimsupLE f M₁ := (poleMultiplicityLimsupLE_spec hinf₁).1
  have hμ₂_pos : 0 < poleMultiplicityLimsupLE f M₂ := (poleMultiplicityLimsupLE_spec hinf₂).1
  set μ₁ := poleMultiplicityLimsupLE f M₁
  set μ₂ := poleMultiplicityLimsupLE f M₂
  have hsum_mono : ∀ {t : ℝ}, 0 < t →
      poleSeriesSummable f (meromorphicPolesLE f M₂) μ₂ t →
      poleSeriesSummable f (meromorphicPolesLE f M₁) μ₁ t := by
    intro t ht hsum₂
    have hsum₁_μ₂ : poleSeriesSummable f (meromorphicPolesLE f M₁) μ₂ t :=
      poleSeriesSummable_mono_set hsum₂ (meromorphicPolesLE_mono hM)
    rw [poleSeriesSummable_iff] at hsum₁_μ₂ ⊢
    let P₀ : Set ℂ := meromorphicPolesLE f M₁ \ {0}
    let P_far : Set ℂ := {a ∈ P₀ | 1 ≤ ‖a‖}
    let g₁ : ℂ → ℝ := fun a ↦ (poleScale f a / ‖a‖ ^ (1 + 1 / (μ₁ : ℝ))) ^ t
    let g₂ : ℂ → ℝ := fun a ↦ (poleScale f a / ‖a‖ ^ (1 + 1 / (μ₂ : ℝ))) ^ t
    have hfar_sum₂ : Summable (fun a : ↥P_far ↦ g₂ a) :=
      (hsum₁_μ₂.comp_injective (Set.inclusion_injective (sep_subset _ _))).congr fun _ ↦ rfl
    have hfar_sum₁ : Summable (fun a : ↥P_far ↦ g₁ a) := by
      refine Summable.of_nonneg_of_le
        (fun a ↦ Real.rpow_nonneg
          (div_nonneg (poleScale_nonneg f a) (Real.rpow_nonneg (norm_nonneg _) _)) _)
        (fun a ↦ ?_) hfar_sum₂
      have ha_ge1 : 1 ≤ ‖(a : ℂ)‖ := a.2.2
      have ha_pos : 0 < ‖(a : ℂ)‖ := zero_lt_one.trans_le ha_ge1
      have hexp : 1 + 1 / (μ₂ : ℝ) ≤ 1 + 1 / (μ₁ : ℝ) := by
        gcongr
      have hden_le : ‖(a : ℂ)‖ ^ (1 + 1 / (μ₂ : ℝ)) ≤ ‖(a : ℂ)‖ ^ (1 + 1 / (μ₁ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha_ge1 hexp
      have hden_pos : 0 < ‖(a : ℂ)‖ ^ (1 + 1 / (μ₂ : ℝ)) := Real.rpow_pos_of_pos ha_pos _
      have hbase_le : poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ₁ : ℝ)) ≤
          poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ₂ : ℝ)) :=
        div_le_div_of_nonneg_left (poleScale_nonneg f _) hden_pos hden_le
      exact Real.rpow_le_rpow
        (div_nonneg (poleScale_nonneg f _) (Real.rpow_nonneg ha_pos.le _)) hbase_le ht.le
    have hfin_near : (P₀ \ P_far).Finite := by
      refine (finite_meromorphicPoles_inter_closedBall f 1).subset fun a ⟨haP₀, hnot⟩ ↦
        ⟨meromorphicPolesLE_subset f M₁ haP₀.1, mem_closedBall_zero_iff.mpr ?_⟩
      by_contra hgt
      exact hnot ⟨haP₀, le_of_lt (not_le.mp hgt)⟩
    have hfar_ind := (summable_subtype_iff_indicator (s := P_far) (f := g₁)).mp hfar_sum₁
    have hP₀_ind : Summable (P₀.indicator g₁) := by
      refine hfar_ind.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine hfin_near.subset fun a ha_neq ↦ ?_
      by_cases ha_P₀ : a ∈ P₀
      · refine ⟨ha_P₀, fun ha_far ↦ ha_neq ?_⟩
        simp [Set.indicator_of_mem ha_P₀, Set.indicator_of_mem ha_far]
      · exfalso; apply ha_neq
        have ha_not_far : a ∉ P_far := fun h ↦ ha_P₀ h.1
        simp [Set.indicator_of_notMem ha_P₀, Set.indicator_of_notMem ha_not_far]
    exact (summable_subtype_iff_indicator.mpr hP₀_ind).congr fun _ ↦ rfl
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [poleSeriesCriticalExponentLE_def, poleSeriesCriticalExponentOn_def]
  have hbdd₁ : BddBelow {t : ℝ | poleSeriesSummable f (meromorphicPolesLE f M₁) μ₁ t} := by
    refine ⟨0, fun t ht ↦ ?_⟩
    by_contra hlt
    exact hfB.not_poleSeriesSummable_of_nonpos (meromorphicPolesLE_subset f M₁) hinf₁ hμ₁_pos
      (le_of_lt (not_le.mp hlt)) ht
  have ht_gt : poleSeriesCriticalExponentLE f M₂ < poleSeriesCriticalExponentLE f M₂ + ε :=
    lt_add_of_pos_right _ hε
  have ht_pos : 0 < poleSeriesCriticalExponentLE f M₂ + ε :=
    (poleSeriesCriticalExponentLE_mem_Icc hfB hinf₂).1.trans_lt ht_gt
  have hsum₂ : poleSeriesSummable f (meromorphicPolesLE f M₂) μ₂
      (poleSeriesCriticalExponentLE f M₂ + ε) :=
    poleSeriesSummable_of_gt_criticalExponentOn hfB (meromorphicPolesLE_subset f M₂) hinf₂
      hμ₂_pos (by rwa [← poleSeriesCriticalExponentLE_def])
  exact csInf_le hbdd₁ (hsum_mono ht_pos hsum₂)

end CriticalExponentBridges

/-! ### Section 3: Paper Lemmas 3.1–3.3 and Local Pole-Tract Geometry -/

section PaperLemmas31To33

private lemma deriv_poleTract_biholomorphism_pow {f : ℂ → ℂ} (hfB : InClassB f)
    {a : ℂ} (ha : a ∈ meromorphicPoles f) {R₀ : ℝ} {Ψ₀ : ℂ → ℂ}
    (hΨ₀_an : AnalyticOnNhd ℂ Ψ₀ (poleTract f a R₀)) (hΨ₀_a : Ψ₀ a = 0)
    (hspec₀ : ∀ z ∈ poleTract f a R₀, z ≠ a →
      poleMultiplicity f z = 0 ∧ meroEval f z = (Ψ₀ z ^ poleMultiplicity f a)⁻¹) :
    deriv Ψ₀ a ^ poleMultiplicity f a = (meromorphicTrailingCoeffAt f a)⁻¹ := by
  let m := poleMultiplicity f a
  have hm_pos : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hU₀_open : IsOpen (poleTract f a R₀) := isOpen_poleTract hfB.meromorphicOn a R₀
  have ha_U₀ : a ∈ poleTract f a R₀ := self_mem_poleTract ha R₀
  have hlim_ratio : Tendsto (fun z : ℂ ↦ ((z - a) ^ m * meroEval f z)⁻¹) (𝓝[≠] a)
      (𝓝 (meromorphicTrailingCoeffAt f a)⁻¹) := by
    have hm_ord : -(meromorphicOrderAt f a).untop₀ = (m : ℤ) := by
      have hneg : meromorphicOrderAt f a < 0 := by
        rw [← not_le]
        intro hle
        have h0 : poleMultiplicity f a = 0 := by
          rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hfB.meromorphicOn (mem_univ a)]
          rcases eq_or_ne (meromorphicOrderAt f a) ⊤ with htop | hntop
          · simp [htop]
          · lift meromorphicOrderAt f a to ℤ using hntop with k hk
            simp only [WithTop.untop₀_coe, WithTop.coe_nonneg] at hle ⊢
            omega
        omega
      have hm_def : poleMultiplicity f a = (-(meromorphicOrderAt f a).untop₀).toNat := by
        rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hfB.meromorphicOn (mem_univ a)]
      lift meromorphicOrderAt f a to ℤ using hneg.ne_top with k hk
      rw [WithTop.coe_lt_zero] at hneg
      simp only [WithTop.untop₀_coe] at hm_def ⊢
      have hm_int : (m : ℤ) = (-k).toNat := congrArg Nat.cast hm_def
      rw [Int.toNat_of_nonneg (by omega)] at hm_int
      linarith
    have ht := (hfB.meromorphicOn a (mem_univ a)).tendsto_nhds_meromorphicTrailingCoeffAt
    rw [hm_ord] at ht
    have htrail_ne : meromorphicTrailingCoeffAt f a ≠ 0 := fun h0 ↦ by
      have hps : poleScale f a ^ m = 0 := by rw [poleScale_pow_poleMultiplicity ha, h0, norm_zero]
      exact (pow_pos (poleScale_pos hfB.meromorphicOn ha) m).ne' hps
    have ht_eval : Tendsto (fun z : ℂ ↦ (z - a) ^ m * meroEval f z) (𝓝[≠] a)
        (𝓝 (meromorphicTrailingCoeffAt f a)) := by
      refine ht.congr' ?_
      filter_upwards [hfB.meromorphicOn.meroEval_eventuallyEq_nhdsNE a] with z hz
      simp [zpow_natCast, smul_eq_mul, hz]
    exact ht_eval.inv₀ htrail_ne
  have hlim_deriv : Tendsto (fun z : ℂ ↦ ((z - a) ^ m * meroEval f z)⁻¹) (𝓝[≠] a)
      (𝓝 (deriv Ψ₀ a ^ m)) := by
    have hd_slope : Tendsto (fun z : ℂ ↦ (z - a)⁻¹ * (Ψ₀ z - Ψ₀ a)) (𝓝[≠] a)
        (𝓝 (deriv Ψ₀ a)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hΨ₀_an a ha_U₀).differentiableAt.hasDerivAt).congr
        fun z ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hpow_lim : Tendsto (fun z : ℂ ↦ ((z - a)⁻¹ * (Ψ₀ z - Ψ₀ a)) ^ m) (𝓝[≠] a)
        (𝓝 (deriv Ψ₀ a ^ m)) :=
      hd_slope.pow m
    refine hpow_lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hU₀_open.mem_nhds ha_U₀), self_mem_nhdsWithin] with
      z hzU hzne
    rw [(hspec₀ z hzU hzne).2, hΨ₀_a, sub_zero, mul_inv, inv_inv, mul_pow, inv_pow]
  exact tendsto_nhds_unique hlim_deriv hlim_ratio

private lemma bijOn_unit_mul_ball_and_tract {U : Set ℂ} {r : ℝ} {u : ℂ}
    (hu_norm : ‖u‖ = 1) {Ψ₀ Φ₀ : ℂ → ℂ}
    (hbijΨ₀ : BijOn Ψ₀ U (Metric.ball 0 r)) (hbijΦ₀ : BijOn Φ₀ (Metric.ball 0 r) U) :
    BijOn (fun z ↦ u * Ψ₀ z) U (Metric.ball 0 r) ∧
      BijOn (fun w ↦ Φ₀ (u⁻¹ * w)) (Metric.ball 0 r) U := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  have hu_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) r → u⁻¹ * w ∈ Metric.ball (0 : ℂ) r := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
    exact mem_ball_zero_iff.mp hw
  refine ⟨⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩,
    ⟨fun w hw ↦ hbijΦ₀.mapsTo (hu_mem hw), fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
    exact mem_ball_zero_iff.mp (hbijΨ₀.mapsTo hz)
  · exact hbijΨ₀.injOn hz₁ hz₂ (mul_left_cancel₀ hu_ne heq)
  · obtain ⟨z, hz, hzeq⟩ := hbijΨ₀.surjOn (hu_mem hw)
    exact ⟨z, hz, by dsimp only; rw [hzeq, mul_inv_cancel_left₀ hu_ne]⟩
  · exact mul_left_cancel₀ (inv_ne_zero hu_ne) (hbijΦ₀.injOn (hu_mem hw₁) (hu_mem hw₂) heq)
  · obtain ⟨w, hw, hweq⟩ := hbijΦ₀.surjOn hz
    refine ⟨u * w, ?_, by dsimp only; rw [inv_mul_cancel_left₀ hu_ne, hweq]⟩
    rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
    exact mem_ball_zero_iff.mp hw

/-- **Mayer–Urbański Lemma 3.1 (`\label{14}`), exact derivative form.** Given `f ∈ B`,
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), a pole `a ∈ meromorphicPoles f`
of multiplicity `m = poleMultiplicity f a`, and any `b : ℂ` with
`b ^ m = meromorphicTrailingCoeffAt f a`, there exist mutually inverse biholomorphisms `Ψ` and
`Φ` between `poleTract f a R₀` and `Metric.ball 0 (R₀ ^ (-1 / m))` sending `poleTract f a R` onto
`Metric.ball 0 (R ^ (-1 / m))` for all `R ≥ R₀`, with `Ψ a = 0`, `Φ 0 = a`, `deriv Ψ a = b⁻¹`,
`deriv Φ 0 = b`, and `meroEval f z = (Ψ z ^ m)⁻¹` on `poleTract f a R₀ \ {a}`. -/
theorem exists_poleTract_conformal_map {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {b : ℂ}
    (hb : b ^ poleMultiplicity f a = meromorphicTrailingCoeffAt f a) :
    let m := poleMultiplicity f a
    ∃ (Ψ Φ : ℂ → ℂ),
      AnalyticOnNhd ℂ Ψ (poleTract f a R₀) ∧
      AnalyticOnNhd ℂ Φ (Metric.ball 0 (R₀ ^ (-1 / (m : ℝ)))) ∧
      LeftInvOn Ψ Φ (Metric.ball 0 (R₀ ^ (-1 / (m : ℝ)))) ∧
      RightInvOn Ψ Φ (poleTract f a R₀) ∧
      Ψ a = 0 ∧ Φ 0 = a ∧
      deriv Ψ a = b⁻¹ ∧ deriv Φ 0 = b ∧
      (∀ R ≥ R₀,
        BijOn Ψ (poleTract f a R) (Metric.ball 0 (R ^ (-1 / (m : ℝ)))) ∧
        BijOn Φ (Metric.ball 0 (R ^ (-1 / (m : ℝ)))) (poleTract f a R)) ∧
      (∀ z ∈ poleTract f a R₀, z ≠ a →
        poleMultiplicity f z = 0 ∧ meroEval f z = (Ψ z ^ m)⁻¹) := by
  intro m
  have hm_pos : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hm_ne : m ≠ 0 := hm_pos.ne'
  obtain ⟨Ψ₀, Φ₀, hΨ₀_an, hΦ₀_an, hleft₀, hright₀, hΨ₀_a, hΦ₀_0, hΨ₀_norm, _, hbij₀, hspec₀⟩ :=
    exists_poleTract_biholomorphism hfB hR₀ hS ha
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hpow0 : meromorphicTrailingCoeffAt f a = 0 := by rw [← hb, h0, zero_pow hm_ne]
    have hps_pow : poleScale f a ^ m = ‖meromorphicTrailingCoeffAt f a‖ :=
      poleScale_pow_poleMultiplicity ha
    rw [hpow0, norm_zero] at hps_pow
    exact (pow_pos (poleScale_pos hfB.meromorphicOn ha) m).ne' hps_pow
  have hd_ne : deriv Ψ₀ a ≠ 0 := by
    rw [← norm_ne_zero_iff, hΨ₀_norm]
    exact inv_ne_zero (poleScale_pos hfB.meromorphicOn ha).ne'
  have ha_U₀ : a ∈ poleTract f a R₀ := self_mem_poleTract ha R₀
  have hd_pow_eq := deriv_poleTract_biholomorphism_pow hfB ha hΨ₀_an hΨ₀_a hspec₀
  let u : ℂ := b⁻¹ / deriv Ψ₀ a
  have hu_pow : u ^ m = 1 := by
    dsimp [u]
    rw [div_pow, inv_pow, hb, hd_pow_eq, div_self (inv_ne_zero (by
      rw [← hb]; exact pow_ne_zero m hb_ne))]
  have hu_norm : ‖u‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one hm_ne).mp
      (by rw [one_pow, ← norm_pow, hu_pow, norm_one])
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  let Ψ : ℂ → ℂ := fun z ↦ u * Ψ₀ z
  let Φ : ℂ → ℂ := fun w ↦ Φ₀ (u⁻¹ * w)
  have hΨ_an : AnalyticOnNhd ℂ Ψ (poleTract f a R₀) := fun z hz ↦
    analyticAt_const.mul (hΨ₀_an z hz)
  have huw_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) (R₀ ^ (-1 / (m : ℝ))) →
      u⁻¹ * w ∈ Metric.ball (0 : ℂ) (R₀ ^ (-1 / (m : ℝ))) := fun hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
    exact mem_ball_zero_iff.mp hw
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball 0 (R₀ ^ (-1 / (m : ℝ)))) := fun w hw ↦
    (hΦ₀_an _ (huw_mem hw)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  have hleft : LeftInvOn Ψ Φ (Metric.ball 0 (R₀ ^ (-1 / (m : ℝ)))) := fun w hw ↦ by
    dsimp [Ψ, Φ]; rw [hleft₀ (huw_mem hw), mul_inv_cancel_left₀ hu_ne]
  have hright : RightInvOn Ψ Φ (poleTract f a R₀) := fun z hz ↦ by
    dsimp [Ψ, Φ]; rw [inv_mul_cancel_left₀ hu_ne, hright₀ hz]
  have hΨ_a : Ψ a = 0 := by simp [Ψ, hΨ₀_a]
  have hΦ_0 : Φ 0 = a := by simp [Φ, hΦ₀_0]
  have hΨ_deriv : deriv Ψ a = b⁻¹ := by
    have hd := ((hΨ₀_an a ha_U₀).differentiableAt.hasDerivAt.const_mul u).deriv
    change deriv Ψ a = u * deriv Ψ₀ a at hd
    rw [hd]; exact div_mul_cancel₀ _ hd_ne
  have hΦ_deriv : deriv Φ 0 = b := by
    have h0_mem : (0 : ℂ) ∈ Metric.ball 0 (R₀ ^ (-1 / (m : ℝ))) :=
      mem_ball_self (Real.rpow_pos_of_pos hR₀ _)
    have hd_comp : HasDerivAt (fun w ↦ Ψ (Φ w)) (deriv Ψ (Φ 0) * deriv Φ 0) 0 :=
      (hΨ_an (Φ 0) (hΦ_0 ▸ ha_U₀)).differentiableAt.hasDerivAt.comp 0
        (hΦ_an 0 h0_mem).differentiableAt.hasDerivAt
    have hev_id : (fun w ↦ Ψ (Φ w)) =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun w hw ↦ hleft hw
    have hprod_one : deriv Ψ a * deriv Φ 0 = 1 := by
      rw [← hΦ_0]; exact (hd_comp.congr_of_eventuallyEq hev_id.symm).unique (hasDerivAt_id 0)
    rw [hΨ_deriv] at hprod_one
    simpa [← mul_assoc, mul_inv_cancel₀ hb_ne] using congrArg (b * ·) hprod_one
  refine ⟨Ψ, Φ, hΨ_an, hΦ_an, hleft, hright, hΨ_a, hΦ_0, hΨ_deriv, hΦ_deriv,
    fun R hR ↦ bijOn_unit_mul_ball_and_tract hu_norm (hbij₀ R hR).1 (hbij₀ R hR).2,
    fun z hz hza ↦ ?_⟩
  obtain ⟨hnp, hmeq⟩ := hspec₀ z hz hza
  exact ⟨hnp, hmeq.trans (by dsimp [Ψ]; rw [mul_pow, hu_pow, one_mul])⟩

/-- **Mayer–Urbański Lemma 3.2 (`\label{15}`), Equations `(3.6)`**: Koebe inner and outer
disk inclusions for pole tracts at level `R ≥ 2 ^ m * R₀`. -/
theorem poleTract_koebe_inclusions {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : (2 : ℝ) ^ poleMultiplicity f a * R₀ ≤ R) :
    Metric.ball a (1 / 4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) ⊆
        poleTract f a R ∧
      poleTract f a R ⊆
        Metric.ball a (4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ poleMultiplicity f a := one_le_pow₀ (by norm_num)
  have hR₀_le : R₀ ≤ R := (by nlinarith : R₀ ≤ (2 : ℝ) ^ poleMultiplicity f a * R₀).trans hR
  exact ⟨ball_subset_poleTract hfB hR₀ hS ha hR₀_le, poleTract_subset_ball hfB hR₀ hS ha hR⟩

/-- **Euclidean diameter bound on pole tracts.** For `f ∈ B`, `closure (finiteSingularValues f) ⊆
Metric.ball 0 R₀` (`R₀ > 0`), `a ∈ meromorphicPoles f`, and `R ≥ 2 ^ poleMultiplicity f a * R₀`,
`Metric.diam (poleTract f a R) ≤ 8 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a`. -/
theorem diam_poleTract_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : (2 : ℝ) ^ poleMultiplicity f a * R₀ ≤ R) :
    Metric.diam (poleTract f a R) ≤
      8 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a := by
  have hR_pos : 0 < R :=
    lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) _) hR₀) hR
  let rad : ℝ := 4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a
  have hrad_nonneg : 0 ≤ rad :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hR_pos.le _)) (poleScale_nonneg f a)
  have hsub := poleTract_subset_ball hfB hR₀ hS ha hR
  calc Metric.diam (poleTract f a R)
      ≤ Metric.diam (Metric.ball a rad) := Metric.diam_mono hsub isBounded_ball
    _ ≤ 2 * rad := Metric.diam_ball hrad_nonneg
    _ = 8 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a := by dsimp [rad]; ring

/-- Extended diameter bound on pole tracts when `1 ≤ R` and `poleMultiplicity f a ≤ μ`:
`Metric.ediam (poleTract f a R) ≤ ENNReal.ofReal (8 * R ^ (-1 / (μ : ℝ)) * poleScale f a)`. -/
theorem ediam_poleTract_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ} {a : ℂ}
    (ha : a ∈ meromorphicPolesLE f μ) {R : ℝ} (hR₁ : 1 ≤ R)
    (hR : (2 : ℝ) ^ poleMultiplicity f a * R₀ ≤ R) :
    Metric.ediam (poleTract f a R) ≤
      ENNReal.ofReal (8 * R ^ (-1 / (μ : ℝ)) * poleScale f a) := by
  obtain ⟨hm_pos, hm_le⟩ := mem_meromorphicPolesLE_iff.mp ha
  have ha_pole : a ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hm_pos
  have hdiam : Metric.diam (poleTract f a R) ≤
      8 * R ^ (-1 / (μ : ℝ)) * poleScale f a := by
    have h1 := diam_poleTract_le hfB hR₀ hS ha_pole hR
    have hexp : -1 / (poleMultiplicity f a : ℝ) ≤ -1 / (μ : ℝ) := by
      have hm_r : 0 < (poleMultiplicity f a : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_le_r : (poleMultiplicity f a : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr hm_le
      have hdiv : 1 / (μ : ℝ) ≤ 1 / (poleMultiplicity f a : ℝ) :=
        one_div_le_one_div_of_le hm_r hm_le_r
      simp only [neg_div]
      linarith
    have hrpow : R ^ (-1 / (poleMultiplicity f a : ℝ)) ≤ R ^ (-1 / (μ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hR₁ hexp
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by norm_num))
      (poleScale_nonneg f a))
  have hsub := poleTract_subset_ball hfB hR₀ hS ha_pole hR
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  exact (Metric.dist_le_diam_of_mem (isBounded_ball.subset hsub) hx hy).trans hdiam

/-- **`4R → 2R → R` pole-tract containment (`main.tex`, Section 3.2).** If `f ∈ B`,
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), `1 ≤ μ`,
`R' ≥ (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀`, `R ≥ R'`, `a ∈ meromorphicPolesLE f μ`,
`a ≠ 0`, and `poleTract f a R` intersects `exteriorDisk (4 * R)`, then `2 * R < ‖a‖` and
`poleTract f a R' ⊆ exteriorDisk R` (hence also `poleTract f a R ⊆ exteriorDisk R`). -/
theorem poleTract_subset_exteriorDisk_of_not_disjoint {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ}
    (hμ : 1 ≤ μ) {R' R : ℝ} (hR' : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R')
    (hR'R : R' ≤ R) {a : ℂ} (ha : a ∈ meromorphicPolesLE f μ) (ha0 : a ≠ 0)
    (hne : (poleTract f a R ∩ exteriorDisk (4 * R)).Nonempty) :
    2 * R < ‖a‖ ∧ poleTract f a R' ⊆ exteriorDisk R := by
  obtain ⟨z, hz_tract, hz_ext⟩ := hne
  have hz_tract' : z ∈ poleTract f a R' := antitone_poleTract f a hR'R hz_tract
  obtain ⟨h1_lt_κ, hκ_le_2, hbounds⟩ := norm_mem_poleTract_bounds hfB hR₀ hS hμ hR'
  obtain ⟨_, hlow, hhigh⟩ := hbounds a ha ha0 z hz_tract'
  have hκ_pos : 0 < (1 - 16 * (zeroAvoidanceThreshold f R₀ / R') ^ (1 / (μ : ℝ)))⁻¹ :=
    zero_lt_one.trans h1_lt_κ
  have hz_gt : 4 * R < ‖z‖ := mem_exteriorDisk_iff.mp hz_ext
  have hz_le_2a : ‖z‖ ≤ 2 * ‖a‖ :=
    hhigh.trans (mul_le_mul_of_nonneg_right hκ_le_2 (norm_nonneg a))
  have h2R_lt_a : 2 * R < ‖a‖ := by linarith
  refine ⟨h2R_lt_a, fun w hw ↦ ?_⟩
  obtain ⟨_, hw_low, _⟩ := hbounds a ha ha0 w hw
  have hhalf_le : 1 / 2 * ‖a‖ ≤ ‖w‖ := by
    have hinv_le : (2 : ℝ)⁻¹ ≤ (1 - 16 * (zeroAvoidanceThreshold f R₀ / R') ^ (1 / (μ : ℝ)))⁻¹⁻¹ :=
      inv_anti₀ hκ_pos hκ_le_2
    simpa using (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg a)).trans hw_low
  rw [mem_exteriorDisk_iff]
  linarith

/-- **Finite-bad-pole avoidance threshold.** Given `f ∈ B`,
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), `S ⊆ meromorphicPoles f`,
and `μ : ℕ` with `{a ∈ S | μ < poleMultiplicity f a}.Finite`, there exists `R_bad ≥ R₀` such that
whenever `R ≥ R_bad`, `a ∈ S`, `z ∈ poleTract f a R`, and `R_bad ≤ ‖z‖`, one automatically has
`a ∈ meromorphicPolesLE f μ` and `a ≠ 0`. -/
theorem exists_radius_avoiding_bad_poles {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {S : Set ℂ}
    (hS : S ⊆ meromorphicPoles f) {μ : ℕ} (hfin : {a ∈ S | μ < poleMultiplicity f a}.Finite) :
    ∃ R_bad : ℝ, R₀ ≤ R_bad ∧
      ∀ {R : ℝ}, R_bad ≤ R → ∀ {a z : ℂ}, a ∈ S → z ∈ poleTract f a R → R_bad ≤ ‖z‖ →
        a ∈ meromorphicPolesLE f μ ∧ a ≠ 0 := by
  let E_bad : Set ℂ := {a ∈ S | μ < poleMultiplicity f a} ∪ (S ∩ {0})
  have hE_fin : E_bad.Finite := hfin.union ((finite_singleton 0).subset inter_subset_right)
  have hE_bdd : Bornology.IsBounded (⋃ a ∈ E_bad, poleTract f a R₀) :=
    (Bornology.isBounded_biUnion hE_fin).mpr fun a ha ↦ by
      have ha_pole : a ∈ meromorphicPoles f := by
        rcases ha with ⟨haS, _⟩ | ⟨haS, _⟩
        · exact hS haS
        · exact hS haS
      exact isBounded_poleTract hfB hR₀ hS_cl ha_pole le_rfl
  obtain ⟨r, hr⟩ := hE_bdd.subset_ball (0 : ℂ)
  let R_bad : ℝ := max R₀ r
  refine ⟨R_bad, le_max_left R₀ r, fun {R} hR {a z} haS hz hz_norm ↦ ?_⟩
  have hR₀_le_R : R₀ ≤ R := (le_max_left R₀ r).trans hR
  have hz₀ : z ∈ poleTract f a R₀ := antitone_poleTract f a hR₀_le_R hz
  have ha_not_bad : a ∉ E_bad := fun ha_bad ↦ by
    have hz_ball : z ∈ Metric.ball (0 : ℂ) r := hr (mem_iUnion₂.mpr ⟨a, ha_bad, hz₀⟩)
    rw [mem_ball_zero_iff] at hz_ball
    exact (hz_ball.trans_le (le_max_right R₀ r)).not_ge hz_norm
  refine ⟨mem_meromorphicPolesLE_iff.mpr ⟨mem_meromorphicPoles_iff.mp (hS haS), ?_⟩, ?_⟩
  · by_contra hgt
    exact ha_not_bad (Or.inl ⟨haS, not_le.mp hgt⟩)
  · intro ha0
    exact ha_not_bad (Or.inr ⟨haS, ha0⟩)

/-- **Mayer–Urbański Equation `(3.13)` (`\label{21}`): inverse-branch derivative distortion on
pole tracts.** Let `f ∈ B`, `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`),
`1 ≤ μ`, `R ≥ (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀`, `a_j, a_k ∈ meromorphicPolesLE f μ`
with `a_k ≠ 0` and `2 ≤ ‖a_k‖` (for instance `2 * R < ‖a_k‖` when `1 ≤ R`). If `g : ℂ → ℂ` is
analytic on `poleTract f a_k R` with `MapsTo g (poleTract f a_k R) (poleTract f a_j R)` and
`∀ w ∈ poleTract f a_k R, meroEval f (g w) = w`, and `poleTract f a_k R ⊆ exteriorDisk R`,
then for every `w ∈ poleTract f a_k R`,
`‖deriv g w‖ ≤ 48 * poleScale f a_j / ‖a_k‖ ^ (1 + 1 / (μ : ℝ))`. -/
theorem norm_deriv_inverse_branch_on_poleTract_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ}
    (hμ : 1 ≤ μ) {R : ℝ}
    (hR : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R) {a_j a_k : ℂ}
    (haj : a_j ∈ meromorphicPolesLE f μ) (hak : a_k ∈ meromorphicPolesLE f μ) (hak0 : a_k ≠ 0)
    (hak_ge2 : 2 ≤ ‖a_k‖) (hUk_ext : poleTract f a_k R ⊆ exteriorDisk R) {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g (poleTract f a_k R))
    (hg_maps : MapsTo g (poleTract f a_k R) (poleTract f a_j R))
    (hg_inv : ∀ w ∈ poleTract f a_k R, meroEval f (g w) = w) {w : ℂ}
    (hw : w ∈ poleTract f a_k R) :
    ‖deriv g w‖ ≤ 48 * poleScale f a_j / ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) := by
  obtain ⟨hmj_pos, hmj_le⟩ := mem_meromorphicPolesLE_iff.mp haj
  have haj_pole : a_j ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hmj_pos
  set mj := poleMultiplicity f a_j
  have hRz_le : R₀ ≤ zeroAvoidanceThreshold f R₀ := le_zeroAvoidanceThreshold f R₀
  have h2mj_le : (2 : ℝ) ^ mj * R₀ ≤ R := by
    have hpow : (2 : ℝ) ^ mj ≤ (32 : ℝ) ^ μ :=
      (pow_le_pow_right₀ (by norm_num) hmj_le).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) μ)
    calc (2 : ℝ) ^ mj * R₀ ≤ (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ :=
          mul_le_mul hpow hRz_le hR₀.le (by positivity)
      _ ≤ R := hR
  have hUk_open : IsOpen (poleTract f a_k R) := isOpen_poleTract hfB.meromorphicOn a_k R
  have hUk_sub : poleTract f a_k R ⊆ {w : ℂ | R < ‖w‖} := hUk_ext
  have hderiv := (norm_deriv_inverse_branch_bounds hfB hR₀ hS haj_pole h2mj_le hUk_open hUk_sub
    hg_an hg_maps hg_inv hw).2
  obtain ⟨h1_lt_κ, hκ_le_2, hbounds⟩ := norm_mem_poleTract_bounds hfB hR₀ hS hμ hR
  obtain ⟨_, hlow, _⟩ := hbounds a_k hak hak0 w hw
  have hκ_pos : 0 < (1 - 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / (μ : ℝ)))⁻¹ :=
    zero_lt_one.trans h1_lt_κ
  have hhalf_le_w : 1 / 2 * ‖a_k‖ ≤ ‖w‖ := by
    have hinv_le : (2 : ℝ)⁻¹ ≤ (1 - 16 * (zeroAvoidanceThreshold f R₀ / R) ^ (1 / (μ : ℝ)))⁻¹⁻¹ :=
      inv_anti₀ hκ_pos hκ_le_2
    simpa using (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg a_k)).trans hlow
  have h1_le_half : 1 ≤ 1 / 2 * ‖a_k‖ := by linarith
  have h1_le_w : 1 ≤ ‖w‖ := h1_le_half.trans hhalf_le_w
  have hexp_le : 1 + 1 / (μ : ℝ) ≤ 1 + 1 / (mj : ℝ) := by
    have hmj_r : 0 < (mj : ℝ) := Nat.cast_pos.mpr hmj_pos
    have hmj_le_r : (mj : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr hmj_le
    linarith [one_div_le_one_div_of_le hmj_r hmj_le_r]
  have hw_pow_ge1 : (1 / 2 * ‖a_k‖) ^ (1 + 1 / (μ : ℝ)) ≤ ‖w‖ ^ (1 + 1 / (mj : ℝ)) :=
    (Real.rpow_le_rpow_of_exponent_le h1_le_half hexp_le).trans
      (Real.rpow_le_rpow (by positivity) hhalf_le_w (by positivity))
  have hexp_le2 : 1 + 1 / (μ : ℝ) ≤ 2 := by
    have hμ_r : (1 : ℝ) ≤ (μ : ℝ) := Nat.one_le_cast.mpr hμ
    have hdiv : 1 / (μ : ℝ) ≤ 1 := div_le_one_of_le₀ hμ_r (by positivity)
    linarith
  have h2_pow_le4 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + 1 / (μ : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hexp_le2
    norm_num at h
    simpa only [one_div] using h
  have ha_pos : 0 < ‖a_k‖ := by linarith
  have hw_pow_ge : 1 / 4 * ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) ≤ ‖w‖ ^ (1 + 1 / (mj : ℝ)) := by
    have hprod : (1 / 2 * ‖a_k‖) ^ (1 + 1 / (μ : ℝ)) =
        (1 / 2 : ℝ) ^ (1 + 1 / (μ : ℝ)) * ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) :=
      Real.mul_rpow (by norm_num) ha_pos.le
    calc 1 / 4 * ‖a_k‖ ^ (1 + 1 / (μ : ℝ))
        ≤ (1 / 2 : ℝ) ^ (1 + 1 / (μ : ℝ)) * ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_pow_le4 (Real.rpow_nonneg ha_pos.le _)
      _ = (1 / 2 * ‖a_k‖) ^ (1 + 1 / (μ : ℝ)) := hprod.symm
      _ ≤ ‖w‖ ^ (1 + 1 / (mj : ℝ)) := hw_pow_ge1
  have hmj_ge1 : (1 : ℝ) ≤ (mj : ℝ) := Nat.one_le_cast.mpr hmj_pos
  have hden_pos : 0 < 1 / 4 * ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) := by positivity
  have hden_le : 1 / 4 * ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) ≤ (mj : ℝ) * ‖w‖ ^ (1 + 1 / (mj : ℝ)) :=
    hw_pow_ge.trans (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg w) _) hmj_ge1)
  have hps_nonneg : 0 ≤ poleScale f a_j := poleScale_nonneg f a_j
  calc ‖deriv g w‖
      ≤ 12 * poleScale f a_j / ((mj : ℝ) * ‖w‖ ^ (1 + 1 / (mj : ℝ))) := hderiv
    _ ≤ 12 * poleScale f a_j / (1 / 4 * ‖a_k‖ ^ (1 + 1 / (μ : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ = 48 * poleScale f a_j / ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) := by ring

/-- **Self-paired pole contraction bound.** For `f ∈ B`,
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), `a ∈ meromorphicPolesLE f μ`,
`a ≠ 0`, `1 ≤ R`, and `R < ‖a‖`, `poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))` is bounded by
`4 * max 1 (zeroAvoidanceThreshold f R₀) / R ^ (1 / (μ : ℝ))`.
This is the true self-paired contraction behind Lemma 5.3 (`\label{30}`) and the upper-bound
cover diameter shrinkage. -/
theorem poleScale_div_norm_rpow_le_self_contraction {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ}
    (hμ : 1 ≤ μ) {a : ℂ} (ha : a ∈ meromorphicPolesLE f μ) (ha0 : a ≠ 0) {R : ℝ}
    (hR₁ : 1 ≤ R) (hRa : R < ‖a‖) :
    poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ)) ≤
      4 * max 1 (zeroAvoidanceThreshold f R₀) / R ^ (1 / (μ : ℝ)) := by
  obtain ⟨hm_pos, _⟩ := mem_meromorphicPolesLE_iff.mp ha
  have ha_pole : a ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hm_pos
  have hscale := poleScale_le_four_mul_norm hfB hR₀ hS ha_pole ha0
  set Rz := zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := zeroAvoidanceThreshold_pos f hR₀
  have h1_le_m : (1 : ℝ) ≤ (poleMultiplicity f a : ℝ) := Nat.one_le_cast.mpr hm_pos
  have hRz_pow_le : Rz ^ (1 / (poleMultiplicity f a : ℝ)) ≤ max 1 Rz := by
    by_cases h1 : Rz ≤ 1
    · exact (Real.rpow_le_one hRz_pos.le h1 (by positivity)).trans (le_max_left 1 Rz)
    · have h1lt : 1 ≤ Rz := le_of_not_ge h1
      have hexp : 1 / (poleMultiplicity f a : ℝ) ≤ 1 :=
        div_le_one_of_le₀ h1_le_m (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le h1lt hexp).trans
        ((Real.rpow_one Rz).symm ▸ le_max_right 1 Rz)
  have ha_pos : 0 < ‖a‖ := (zero_lt_one.trans_le hR₁).trans hRa
  have hscale' : poleScale f a ≤ 4 * max 1 Rz * ‖a‖ :=
    hscale.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRz_pow_le (by norm_num))
      ha_pos.le)
  have hμ_pos : 0 < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hden_split : ‖a‖ ^ (1 + 1 / (μ : ℝ)) = ‖a‖ * ‖a‖ ^ (1 / (μ : ℝ)) := by
    rw [Real.rpow_add ha_pos, Real.rpow_one]
  have hrpow_ge : R ^ (1 / (μ : ℝ)) ≤ ‖a‖ ^ (1 / (μ : ℝ)) :=
    Real.rpow_le_rpow (zero_le_one.trans hR₁) hRa.le (by positivity)
  have hden_pos : 0 < ‖a‖ ^ (1 + 1 / (μ : ℝ)) := Real.rpow_pos_of_pos ha_pos _
  have hR_pow_pos : 0 < R ^ (1 / (μ : ℝ)) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR₁) _
  calc poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))
      ≤ (4 * max 1 Rz * ‖a‖) / (‖a‖ * ‖a‖ ^ (1 / (μ : ℝ))) := by
        rw [hden_split]
        exact div_le_div_of_nonneg_right hscale'
          (mul_nonneg ha_pos.le (Real.rpow_nonneg ha_pos.le _))
    _ = 4 * max 1 Rz / ‖a‖ ^ (1 / (μ : ℝ)) := by
        field_simp [ha_pos.ne']
    _ ≤ 4 * max 1 Rz / R ^ (1 / (μ : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hR_pow_pos hrpow_ge

end PaperLemmas31To33

/-! ### Section 4: Invariant Core, Pullback Preservation, and Norm Helpers -/

section CoreAndPullback

/-- Invariant escaping core $\mathcal{E}^0(f, S, R, r)$: points with infinite meromorphic orbit
whose entire forward orbit stays in `poleTractUnion f S R` and exterior disk `exteriorDisk r`. -/
def poleTractEscapingCore (f : ℂ → ℂ) (S : Set ℂ) (R r : ℝ) : Set ℂ :=
  {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
    ∀ n : ℕ, (meroEval f)^[n] z ∈ poleTractUnion f S R ∧ r < ‖(meroEval f)^[n] z‖}

/-- Definitional formula for `poleTractEscapingCore`. -/
theorem poleTractEscapingCore_def (f : ℂ → ℂ) (S : Set ℂ) (R r : ℝ) :
    poleTractEscapingCore f S R r =
      {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
        ∀ n : ℕ, (meroEval f)^[n] z ∈ poleTractUnion f S R ∧ r < ‖(meroEval f)^[n] z‖} := by
  rfl

/-- Membership characterization for `poleTractEscapingCore`. -/
@[simp, grind =]
theorem mem_poleTractEscapingCore_iff {f : ℂ → ℂ} {S : Set ℂ} {R r : ℝ} {z : ℂ} :
    z ∈ poleTractEscapingCore f S R r ↔
      HasInfiniteMeromorphicOrbit f z ∧
        ∀ n : ℕ, (meroEval f)^[n] z ∈ poleTractUnion f S R ∧ r < ‖(meroEval f)^[n] z‖ := by
  rfl

/-- Negative witness for `poleTractEscapingCore`: `0 ∉ poleTractEscapingCore f S R 1`. -/
theorem zero_notMem_poleTractEscapingCore (f : ℂ → ℂ) (S : Set ℂ) (R : ℝ) :
    (0 : ℂ) ∉ poleTractEscapingCore f S R 1 := by
  intro h
  have h0 := ((mem_poleTractEscapingCore_iff.mp h).2 0).2
  norm_num at h0

/-- On `ℂ`, if `f` is meromorphic everywhere and analytic at `z`, then `meroEval f z = f z`. -/
theorem meroEval_eq_of_analyticAt {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {z : ℂ}
    (hz : AnalyticAt ℂ f z) : meroEval f z = f z := by
  have h0 : poleMultiplicity f z = 0 := poleMultiplicity_eq_zero_of_analyticAt hz
  exact tendsto_nhds_unique
    ((analyticAt_meroEval h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hf.meroEval_eventuallyEq_nhdsNE z).symm)

/-- Negative witness for `poleTractEscapingCore`: for `z ↦ (z - 1)⁻¹`,
`2 ∉ poleTractEscapingCore (fun z ↦ (z - 1)⁻¹) {1} 1 1`. -/
theorem two_notMem_poleTractEscapingCore_inv_sub_one :
    (2 : ℂ) ∉ poleTractEscapingCore (fun z : ℂ ↦ (z - 1)⁻¹) {1} 1 1 := by
  intro h
  have h1 := ((mem_poleTractEscapingCore_iff.mp h).2 1).2
  have hm : MeromorphicOn (fun z : ℂ ↦ (z - 1)⁻¹) Set.univ := fun z _ ↦
    (analyticAt_id.sub analyticAt_const).meromorphicAt.inv
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) 2 :=
    (analyticAt_id.sub analyticAt_const).inv (by norm_num)
  have hev : meroEval (fun z : ℂ ↦ (z - 1)⁻¹) 2 = 1 := by
    rw [meroEval_eq_of_analyticAt hm hana]; norm_num
  simp only [Function.iterate_one, hev, norm_one, lt_self_iff_false] at h1

/-- Forward iterates preserve `HasInfiniteMeromorphicOrbit`: if `z` has an infinite meromorphic
forward orbit under `f`, then so does `(meroEval f)^[k] z` for every `k : ℕ`. -/
theorem hasInfiniteMeromorphicOrbit_iterate {f : ℂ → ℂ} {z : ℂ}
    (hz : HasInfiniteMeromorphicOrbit f z) (k : ℕ) :
    HasInfiniteMeromorphicOrbit f ((meroEval f)^[k] z) :=
  hasInfiniteMeromorphicOrbit_iff.mpr fun n ↦ by
    rw [← Function.iterate_add_apply]
    exact hasInfiniteMeromorphicOrbit_iff.mp hz (n + k)

private lemma not_eqOn_const_meroEval_compl_poles {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    {a : ℂ} (ha : a ∈ meromorphicPoles f) :
    ¬ ∃ c : ℂ, EqOn (meroEval f) (fun _ ↦ c) (meromorphicPoles f)ᶜ := by
  rintro ⟨c, hc⟩
  have hm_pos : 0 < poleMultiplicity f a := mem_meromorphicPoles_iff.mp ha
  have hps_pos : 0 < poleScale f a := poleScale_pos hf ha
  have ha_mev : a ∈ meromorphicPoles (meroEval f) := by
    simpa [mem_meromorphicPoles_iff, poleMultiplicity_meroEval hf] using ha
  have ht_ps : Tendsto (fun z : ℂ ↦ ‖(z - a) ^ poleMultiplicity f a * meroEval f z‖ ^
      (1 / (poleMultiplicity f a : ℝ))) (𝓝[≠] a) (𝓝 (poleScale f a)) := by
    simpa [poleMultiplicity_meroEval hf, poleScale_meroEval hf] using
      tendsto_norm_sub_pow_mul_rpow_poleScale hf.meromorphicOn_meroEval ha_mev
  have hdisj : ∀ᶠ z in 𝓝[≠] a, z ∈ (meromorphicPoles f)ᶜ := by
    have hfin := finite_meromorphicPoles_inter_closedBall f (‖a‖ + 1)
    have hclosed : IsClosed ((meromorphicPoles f ∩ Metric.closedBall 0 (‖a‖ + 1)) \ {a}) :=
      (hfin.subset Set.sdiff_subset).isClosed
    have ha_not : a ∉ (meromorphicPoles f ∩ Metric.closedBall 0 (‖a‖ + 1)) \ {a} := by simp
    filter_upwards [nhdsWithin_le_nhds (hclosed.isOpen_compl.mem_nhds ha_not),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds a zero_lt_one), self_mem_nhdsWithin] with
      z hz_out hz_ball hz_ne hz_pole
    apply hz_out
    refine ⟨⟨hz_pole, mem_closedBall_zero_iff.mpr ?_⟩, hz_ne⟩
    have hdist : ‖z - a‖ < 1 := mem_ball_iff_norm.mp hz_ball
    calc ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
      _ ≤ ‖a‖ + 1 := by linarith
  have hlim_zero : Tendsto (fun z : ℂ ↦ ‖(z - a) ^ poleMultiplicity f a * meroEval f z‖ ^
      (1 / (poleMultiplicity f a : ℝ))) (𝓝[≠] a) (𝓝 0) := by
    have hpow_lim : Tendsto (fun z : ℂ ↦ ‖(z - a) ^ poleMultiplicity f a * c‖ ^
        (1 / (poleMultiplicity f a : ℝ))) (𝓝[≠] a) (𝓝 0) := by
      have hsub : Tendsto (fun z : ℂ ↦ ‖z - a‖) (𝓝[≠] a) (𝓝 0) := by
        simpa [sub_self, norm_zero] using
          (((continuous_id.sub (continuous_const (y := a))).norm.tendsto a).mono_left
            nhdsWithin_le_nhds)
      have hbase : Tendsto (fun z : ℂ ↦ ‖(z - a) ^ poleMultiplicity f a * c‖) (𝓝[≠] a) (𝓝 0) := by
        have h1 : Tendsto (fun z : ℂ ↦ ‖z - a‖ ^ poleMultiplicity f a * ‖c‖) (𝓝[≠] a) (𝓝 0) := by
          simpa [hm_pos.ne'] using (hsub.pow (poleMultiplicity f a)).mul_const ‖c‖
        simpa [norm_mul, norm_pow] using h1
      have hrpow_pos : (0 : ℝ) < 1 / (poleMultiplicity f a : ℝ) := by positivity
      have h0 : (0 : ℝ) ^ (1 / (poleMultiplicity f a : ℝ)) = 0 := Real.zero_rpow hrpow_pos.ne'
      exact h0 ▸ (Real.continuousAt_rpow_const _ _ (Or.inr hrpow_pos.le)).tendsto.comp hbase
    refine hpow_lim.congr' ?_
    filter_upwards [hdisj] with z hz
    rw [hc hz]
  exact hps_pos.ne' (tendsto_nhds_unique ht_ps hlim_zero)

/-- One-step pullback along `meroEval f` does not increase Hausdorff dimension when
`meromorphicPoles f` is nonempty. -/
theorem dimH_preimage_meroEval_le {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (hpoles : (meromorphicPoles f).Nonempty) (E : Set ℂ) :
    dimH {z : ℂ | poleMultiplicity f z = 0 ∧ meroEval f z ∈ E} ≤ dimH E := by
  obtain ⟨a, ha⟩ := hpoles
  let Ω : Set ℂ := (meromorphicPoles f)ᶜ
  have hΩ_open : IsOpen Ω := (isClosed_meromorphicPoles hf).isOpen_compl
  have hΩ_pre : IsPreconnected Ω :=
    (Set.Countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (countable_meromorphicPoles f)).isPreconnected
  have hΩ_an : AnalyticOnNhd ℂ (meroEval f) Ω := fun z hz ↦ by
    have h0 : poleMultiplicity f z = 0 := by
      by_contra hne
      exact hz (mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero hne))
    exact analyticAt_meroEval h0
  have hnc := not_eqOn_const_meroEval_compl_poles hf ha
  let C : Set ℂ := {z ∈ Ω | deriv (meroEval f) z = 0}
  have hC_iso : ∀ z ∈ C, ∃ t ∈ 𝓝 z, t ∩ C ⊆ {z} := fun z hz ↦ by
    have hev := hΩ_an.eventually_deriv_ne_zero_of_not_eqOn_const hΩ_pre hnc hz.1
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨t, ht_nhds, ht⟩ := hev.exists_mem
    exact ⟨t, ht_nhds, fun w ⟨hwt, hwC⟩ ↦ by by_contra hne; exact ht w hwt hne hwC.2⟩
  have hC_cnt : C.Countable := by
    choose! t ht_nhds ht_sub using hC_iso
    obtain ⟨S, hSC, hScnt, hCcov⟩ :=
      TopologicalSpace.countable_cover_nhdsWithin (fun z hz ↦ nhdsWithin_le_nhds (ht_nhds z hz))
    refine hScnt.mono fun z hz ↦ ?_
    obtain ⟨s, hsS, hzs⟩ := mem_iUnion₂.mp (hCcov hz)
    rwa [mem_singleton_iff.mp (ht_sub s (hSC hsS) ⟨hzs, hz⟩)]
  have hreg_dim : ∀ z ∈ Ω \ C, ∃ U ∈ 𝓝[Ω \ C] z,
      dimH {w ∈ U | meroEval f w ∈ E} ≤ dimH E := fun z ⟨hzΩ, hzC⟩ ↦ by
    have hfz : AnalyticAt ℂ (meroEval f) z := hΩ_an z hzΩ
    have hdz : deriv (meroEval f) z ≠ 0 := fun h0 ↦ hzC ⟨hzΩ, h0⟩
    obtain ⟨U₀, hU₀_mem, hU₀_inj⟩ :=
      (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hfz).mpr hdz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Filter.inter_mem hU₀_mem (hΩ_open.mem_nhds hzΩ))
    let U : Set ℂ := Metric.ball z r
    have hU_inj : InjOn (meroEval f) U := hU₀_inj.mono (fun w hw ↦ (hr_sub hw).1)
    have hU_diff : DifferentiableOn ℂ (meroEval f) U :=
      fun w hw ↦ (hΩ_an w (hr_sub hw).2).differentiableAt.differentiableWithinAt
    let inv := Function.invFunOn (meroEval f) U
    have hinv_diff : DifferentiableOn ℂ inv (meroEval f '' U) := hU_diff.invFunOn isOpen_ball hU_inj
    have himg_sub : {w ∈ U | meroEval f w ∈ E} ⊆ inv '' (E ∩ meroEval f '' U) :=
      fun w ⟨hwU, hwE⟩ ↦
        ⟨meroEval f w, ⟨hwE, mem_image_of_mem _ hwU⟩, hU_inj.leftInvOn_invFunOn hwU⟩
    refine ⟨U, nhdsWithin_le_nhds (ball_mem_nhds z hr_pos), ?_⟩
    calc dimH {w ∈ U | meroEval f w ∈ E}
        ≤ dimH (inv '' (E ∩ meroEval f '' U)) := dimH_mono himg_sub
      _ ≤ dimH (E ∩ meroEval f '' U) := (hinv_diff.mono inter_subset_right).dimH_image_le
      _ ≤ dimH E := dimH_mono inter_subset_left
  choose! U hU_nhds hU_dim using hreg_dim
  obtain ⟨S, hS_sub, hS_cnt, hS_cov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU_nhds
  have hcov : {z : ℂ | poleMultiplicity f z = 0 ∧ meroEval f z ∈ E} ⊆
      C ∪ ⋃ z ∈ S, {w ∈ U z | meroEval f w ∈ E} := fun z ⟨hz0, hzE⟩ ↦ by
    have hzΩ : z ∈ Ω := fun hp ↦ by have hpos := mem_meromorphicPoles_iff.mp hp; omega
    by_cases hzC : z ∈ C
    · exact Or.inl hzC
    · obtain ⟨s, hsS, hzs⟩ := mem_iUnion₂.mp (hS_cov ⟨hzΩ, hzC⟩)
      exact Or.inr (mem_iUnion₂.mpr ⟨s, hsS, hzs, hzE⟩)
  calc dimH {z : ℂ | poleMultiplicity f z = 0 ∧ meroEval f z ∈ E}
      ≤ dimH (C ∪ ⋃ z ∈ S, {w ∈ U z | meroEval f w ∈ E}) := dimH_mono hcov
    _ = max (dimH C) (⨆ z ∈ S, dimH {w ∈ U z | meroEval f w ∈ E}) := by
        rw [dimH_union, dimH_bUnion hS_cnt]
    _ ≤ max 0 (dimH E) :=
        max_le_max (hC_cnt.dimH_zero.le) (iSup₂_le fun z hz ↦ hU_dim z (hS_sub hz))
    _ = dimH E := max_eq_right (zero_le : 0 ≤ dimH E)

/-- Iterated pullback along `(meroEval f)^[k]` does not increase Hausdorff dimension when
`meromorphicPoles f` is nonempty. -/
theorem dimH_preimage_iterate_meroEval_le {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (hpoles : (meromorphicPoles f).Nonempty) (E : Set ℂ) (k : ℕ) :
    dimH {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧ (meroEval f)^[k] z ∈ E} ≤ dimH E := by
  induction k generalizing E with
  | zero => exact dimH_mono fun z hz ↦ by simpa using hz.2
  | succ k ih =>
    let E_k : Set ℂ := {w : ℂ | HasInfiniteMeromorphicOrbit f w ∧ (meroEval f)^[k] w ∈ E}
    have hsub : {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧ (meroEval f)^[k + 1] z ∈ E} ⊆
        {z : ℂ | poleMultiplicity f z = 0 ∧ meroEval f z ∈ E_k} := fun z ⟨horb, hin⟩ ↦ by
      have hstep := hasInfiniteMeromorphicOrbit_step_iff.mp horb
      exact ⟨hstep.1, hstep.2, by simpa only [Function.iterate_succ_apply] using hin⟩
    exact (dimH_mono hsub).trans ((dimH_preimage_meroEval_le hf hpoles E_k).trans (ih E))

/-- Uniform linear pole-scale bound
`poleScale f a ≤ 4 * max 1 (zeroAvoidanceThreshold f R₀) * ‖a‖`. -/
theorem poleScale_le_four_max_mul_norm {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) (ha0 : a ≠ 0) :
    poleScale f a ≤ 4 * max 1 (zeroAvoidanceThreshold f R₀) * ‖a‖ := by
  set Rz := zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := zeroAvoidanceThreshold_pos f hR₀
  have hm_pos : 0 < poleMultiplicity f a := mem_meromorphicPoles_iff.mp ha
  have hRz_pow_le : Rz ^ (1 / (poleMultiplicity f a : ℝ)) ≤ max 1 Rz := by
    by_cases h1 : Rz ≤ 1
    · exact (Real.rpow_le_one hRz_pos.le h1 (by positivity)).trans (le_max_left 1 Rz)
    · have hexp : 1 / (poleMultiplicity f a : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (Nat.one_le_cast.mpr hm_pos) (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hexp).trans
        ((Real.rpow_one Rz).symm ▸ le_max_right 1 Rz)
  exact (poleScale_le_four_mul_norm hfB hR₀ hS ha ha0).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRz_pow_le (by norm_num))
      (norm_nonneg a))

/-- Half-norm lower bound for points inside a pole tract `poleTract f a R'`. -/
theorem half_norm_le_of_mem_poleTract {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ}
    (hμ : 1 ≤ μ) {R' : ℝ} (hR' : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R') {a w : ℂ}
    (ha : a ∈ meromorphicPolesLE f μ) (ha0 : a ≠ 0) (hw : w ∈ poleTract f a R') :
    1 / 2 * ‖a‖ ≤ ‖w‖ := by
  obtain ⟨h1_lt_κ, hκ_le_2, hbounds⟩ := norm_mem_poleTract_bounds hfB hR₀ hS hμ hR'
  obtain ⟨_, hlow, _⟩ := hbounds a ha ha0 w hw
  have hκ_pos : 0 < (1 - 16 * (zeroAvoidanceThreshold f R₀ / R') ^ (1 / (μ : ℝ)))⁻¹ :=
    zero_lt_one.trans h1_lt_κ
  have hinv_le : (2 : ℝ)⁻¹ ≤
      (1 - 16 * (zeroAvoidanceThreshold f R₀ / R') ^ (1 / (μ : ℝ)))⁻¹⁻¹ :=
    inv_anti₀ hκ_pos hκ_le_2
  simpa using (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg a)).trans hlow

end CoreAndPullback

end Papers.arxiv_2103_02254
