module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07188.LorentzZygmund

import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
import PaperLib.MeasureTheory.Function.LorentzMultiplierDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Dyadic Shells, Best Approximation, and Dyadic Dirichlet Packets

This file formalizes dyadic frequency shells, dyadic Fourier blocks, step hyperbolic crosses,
best trigonometric approximation in anisotropic Lorentz–Zygmund spaces, and the exact asymptotic
order of dyadic Dirichlet and shell packets on `UnitAddTorus (Fin m)` under standard Lean axioms.

## Main declarations

* Dyadic shells, blocks, step hyperbolic crosses, and best trigonometric approximation:
  `dyadicShell1D`, `dyadicShell`, `uniqueShellIndex`, `dyadicBlock`, `stepHyperbolicCross`,
  `IsTrigPolySupportedIn`, `eBestTrigApprox`, `bestTrigApprox`, `bestTrigApproxLp`,
  `mem_dyadicShell_iff_eq_uniqueShellIndex`, `disjoint_dyadicShell_stepHyperbolicCross`,
  `mFourierCoeff_dyadicBlock`, `eBestTrigApprox_le_self`.
* Dyadic Dirichlet and shell packets and their exact Lorentz–Zygmund asymptotic order:
  `eLZProfileNorm1D_min_rpow_le`, `dirichletPacket1D`, `shellPacket1D`, `shellPacket`,
  `shellPacket_eq_prod`, `mFourierCoeff_shellPacket`, `dyadicBlock_shellPacket`,
  `norm_dirichletPacket1D_coe_le`, `norm_shellPacket1D_coe_le`,
  `decreasingRearrangement_shellPacket1D_le`, `lzNorm1D_dirichletPacket1D_asymp`,
  `lzNorm1D_shellPacket1D_asymp`, `anisotropicLZNorm_shellPacket_eq_prod`,
  `anisotropicLZNorm_shellPacket_asymp`.

## Source correspondence

Corresponds to the dyadic block, stepped hyperbolic cross, and best approximation definitions
in the Introduction (lines 170–190) and relation `(69)` and the dyadic packet estimates in
Section 2 (lines 1151–1209) of G. Akishev, `arXiv:2106.07188v2`
(`main.tex`).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2106_07188

/-! ### Part A: Dyadic Shells, Blocks, Step Hyperbolic Cross, and Best Approximation -/

section DyadicShellsAndBlocks

/-- Univariate dyadic frequency shell `{k ∈ ℤ | 2^(s - 1) ≤ |k| < 2^s}` (`∅` at `s = 0`). -/
@[expose] def dyadicShell1D (s : ℕ) : Finset ℤ :=
  (Finset.Icc (-((2 : ℤ) ^ s)) ((2 : ℤ) ^ s)).filter fun k : ℤ ↦
    (2 : ℝ) ^ ((s : ℤ) - 1) ≤ |(k : ℝ)| ∧ |(k : ℝ)| < (2 : ℝ) ^ (s : ℤ)

/-- Definitional unfolding of `dyadicShell1D`. -/
theorem dyadicShell1D_def (s : ℕ) :
    dyadicShell1D s = (Finset.Icc (-((2 : ℤ) ^ s)) ((2 : ℤ) ^ s)).filter fun k : ℤ ↦
      (2 : ℝ) ^ ((s : ℤ) - 1) ≤ |(k : ℝ)| ∧ |(k : ℝ)| < (2 : ℝ) ^ (s : ℤ) := rfl

/-- Membership characterization for `dyadicShell1D`. -/
@[simp, grind =] theorem mem_dyadicShell1D {s : ℕ} {k : ℤ} :
    k ∈ dyadicShell1D s ↔
      (2 : ℝ) ^ ((s : ℤ) - 1) ≤ |(k : ℝ)| ∧ |(k : ℝ)| < (2 : ℝ) ^ (s : ℤ) := by
  rw [dyadicShell1D_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have habs := abs_lt.1 (show |(k : ℝ)| < (((2 : ℤ) ^ s : ℤ) : ℝ) by simpa [zpow_natCast] using h.2)
  exact ⟨by exact_mod_cast habs.1.le, by exact_mod_cast habs.2.le⟩

/-- At level `s = 0`, the univariate dyadic shell is empty. -/
@[simp] theorem dyadicShell1D_zero : dyadicShell1D 0 = ∅ := by
  ext k; simp only [mem_dyadicShell1D, Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2⟩; norm_num at h1 h2
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num at h1
  · linarith [show (1 : ℝ) ≤ |(k : ℝ)| by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk]

/-- Positive-level membership characterization for `dyadicShell1D` in terms of `Int.natAbs`. -/
theorem mem_dyadicShell1D_of_pos {s : ℕ} (hs : 1 ≤ s) {k : ℤ} :
    k ∈ dyadicShell1D s ↔ 2 ^ (s - 1) ≤ k.natAbs ∧ k.natAbs < 2 ^ s := by
  rw [mem_dyadicShell1D, show ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) by omega, zpow_natCast,
    zpow_natCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

private lemma dyadicShell1D_eq_disjUnion {s : ℕ} (hs : 1 ≤ s) :
    ∃ hdisj : Disjoint (Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s))
        ((Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s)).map ⟨Neg.neg, neg_injective⟩),
      dyadicShell1D s = (Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s)).disjUnion
        ((Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s)).map ⟨Neg.neg, neg_injective⟩) hdisj := by
  have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ (s - 1) := one_le_pow₀ (by norm_num)
  have hdisj : Disjoint (Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s))
      ((Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s)).map ⟨Neg.neg, neg_injective⟩) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rcases Finset.mem_map.1 hk2 with ⟨m, hm, rfl⟩
    rw [Finset.mem_Ico] at hk1 hm; dsimp at hk1; omega
  refine ⟨hdisj, ?_⟩
  ext k; rw [Finset.mem_disjUnion, Finset.mem_Ico, Finset.mem_map, mem_dyadicShell1D_of_pos hs]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt 0 k with hk0 | hk0
    · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
      exact Or.inl ⟨by simpa [habs] using (Int.ofNat_le.2 h1),
        by simpa [habs] using (Int.ofNat_lt.2 h2)⟩
    · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0.le
      exact Or.inr ⟨-k, Finset.mem_Ico.2 ⟨by simpa [habs] using (Int.ofNat_le.2 h1),
        by simpa [habs] using (Int.ofNat_lt.2 h2)⟩, neg_neg k⟩
  · rintro (⟨h1, h2⟩ | ⟨m, hm, rfl⟩)
    · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by linarith)
      exact ⟨Int.ofNat_le.1 (by simpa [habs] using h1), Int.ofNat_lt.1 (by simpa [habs] using h2)⟩
    · rw [Finset.mem_Ico] at hm; dsimp only [Function.Embedding.coeFn_mk]; rw [Int.natAbs_neg]
      have habs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by linarith)
      exact ⟨Int.ofNat_le.1 (by simpa [habs] using hm.1),
        Int.ofNat_lt.1 (by simpa [habs] using hm.2)⟩

private lemma card_Ico_two_pow {s : ℕ} (hs : 1 ≤ s) :
    (Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s)).card = 2 ^ (s - 1) := by
  rw [Int.card_Ico, show (2 : ℤ) ^ s - (2 : ℤ) ^ (s - 1) = ((2 ^ (s - 1) : ℕ) : ℤ) by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    push_cast; ring, Int.toNat_natCast]

/-- Exact cardinality `2^s` of `dyadicShell1D s` for `1 ≤ s`. -/
theorem card_dyadicShell1D {s : ℕ} (hs : 1 ≤ s) : (dyadicShell1D s).card = 2 ^ s := by
  obtain ⟨_, heq⟩ := dyadicShell1D_eq_disjUnion hs
  rw [heq, Finset.card_disjUnion, Finset.card_map, card_Ico_two_pow hs, ← two_mul, ← pow_succ',
    Nat.sub_add_cancel hs]

/-- Distinct univariate dyadic shells are disjoint. -/
theorem disjoint_dyadicShell1D {s₁ s₂ : ℕ} (h : s₁ ≠ s₂) :
    Disjoint (dyadicShell1D s₁) (dyadicShell1D s₂) := by
  rw [Finset.disjoint_left]; intro k hk1 hk2; rw [mem_dyadicShell1D] at hk1 hk2
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · linarith [hk1.2, hk2.1, zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega :
      (s₁ : ℤ) ≤ (s₂ : ℤ) - 1)]
  · linarith [hk2.2, hk1.1, zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega :
      (s₂ : ℤ) ≤ (s₁ : ℤ) - 1)]

/-- Pairwise disjointness of univariate dyadic shells across `ℕ`. -/
theorem pairwiseDisjoint_dyadicShell1D : (Set.univ : Set ℕ).PairwiseDisjoint dyadicShell1D :=
  fun _ _ _ _ h ↦ disjoint_dyadicShell1D h

/-- Multivariate dyadic frequency shell `ρ(s̄) = ∏_{j=1}^m ρ(s_j)` in `ℤ^m`. -/
@[expose] def dyadicShell {m : ℕ} (s : Fin m → ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun j ↦ dyadicShell1D (s j)

/-- Definitional unfolding of `dyadicShell`. -/
theorem dyadicShell_def {m : ℕ} (s : Fin m → ℕ) :
    dyadicShell s = Fintype.piFinset fun j ↦ dyadicShell1D (s j) := rfl

/-- Coordinatewise membership characterization for `dyadicShell`. -/
@[simp, grind =] theorem mem_dyadicShell {m : ℕ} {s : Fin m → ℕ} {k : Fin m → ℤ} :
    k ∈ dyadicShell s ↔ ∀ j, k j ∈ dyadicShell1D (s j) := by
  rw [dyadicShell_def, Fintype.mem_piFinset]

/-- Exact cardinality `∏_j 2^(s_j)` of `dyadicShell s` when `∀ j, 1 ≤ s j`. -/
theorem card_dyadicShell {m : ℕ} {s : Fin m → ℕ} (hs : ∀ j, 1 ≤ s j) :
    (dyadicShell s).card = ∏ j, 2 ^ (s j) := by
  rw [dyadicShell_def, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ ↦ card_dyadicShell1D (hs j)

/-- `dyadicShell s` is empty whenever at least one coordinate of `s` vanishes. -/
theorem dyadicShell_eq_empty_of_exists_zero {m : ℕ} {s : Fin m → ℕ} (hs : ∃ j, s j = 0) :
    dyadicShell s = ∅ := by
  rcases hs with ⟨j, hj⟩
  ext k; simp only [mem_dyadicShell, Finset.notMem_empty, iff_false, not_forall]
  exact ⟨j, by simp [hj]⟩

/-- Every element of `dyadicShell s` forces `1 ≤ s j` and `k j ≠ 0` in all coordinates. -/
theorem one_le_and_ne_zero_of_mem_dyadicShell {m : ℕ} {s : Fin m → ℕ} {k : Fin m → ℤ}
    (hk : k ∈ dyadicShell s) (j : Fin m) : 1 ≤ s j ∧ k j ≠ 0 := by
  have hkj := (mem_dyadicShell.1 hk) j
  have hsj : 1 ≤ s j := by
    by_contra h0; have hs0 : s j = 0 := by omega
    simp [hs0] at hkj
  have hpos : 1 ≤ (k j).natAbs :=
    (one_le_pow₀ (by norm_num)).trans (((mem_dyadicShell1D_of_pos hsj).1 hkj).1)
  exact ⟨hsj, Int.natAbs_ne_zero.1 (by omega)⟩

/-- Distinct multivariate dyadic shells are disjoint. -/
theorem disjoint_dyadicShell {m : ℕ} {s₁ s₂ : Fin m → ℕ} (h : s₁ ≠ s₂) :
    Disjoint (dyadicShell s₁) (dyadicShell s₂) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact Finset.disjoint_left.2 fun k hk1 hk2 ↦
    Finset.disjoint_left.1 (disjoint_dyadicShell1D hj)
      (mem_dyadicShell.1 hk1 j) (mem_dyadicShell.1 hk2 j)

/-- Pairwise disjointness of multivariate dyadic shells across `Fin m → ℕ`. -/
theorem pairwiseDisjoint_dyadicShell {m : ℕ} :
    (Set.univ : Set (Fin m → ℕ)).PairwiseDisjoint (dyadicShell (m := m)) :=
  fun _ _ _ _ h ↦ disjoint_dyadicShell h

/-- Unique dyadic shell index `s_j = ⌊log₂ |k_j|⌋ + 1` of a frequency vector `k : Fin m → ℤ`. -/
@[expose] def uniqueShellIndex {m : ℕ} (k : Fin m → ℤ) : Fin m → ℕ :=
  fun j ↦ Nat.log 2 (k j).natAbs + 1

/-- Definitional unfolding of `uniqueShellIndex`. -/
theorem uniqueShellIndex_def {m : ℕ} (k : Fin m → ℤ) :
    uniqueShellIndex k = fun j ↦ Nat.log 2 (k j).natAbs + 1 := rfl

/-- Every coordinate of `uniqueShellIndex k` is at least `1`. -/
theorem one_le_uniqueShellIndex {m : ℕ} (k : Fin m → ℤ) (j : Fin m) :
    1 ≤ uniqueShellIndex k j := Nat.succ_le_succ (Nat.zero_le _)

/-- Every `k ∈ (ℤ \ {0})^m` belongs to `dyadicShell (uniqueShellIndex k)`. -/
theorem mem_dyadicShell_uniqueShellIndex {m : ℕ} {k : Fin m → ℤ} (hk : ∀ j, k j ≠ 0) :
    k ∈ dyadicShell (uniqueShellIndex k) :=
  mem_dyadicShell.2 fun j ↦ (mem_dyadicShell1D_of_pos (one_le_uniqueShellIndex k j)).2
    ⟨Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.2 (hk j)),
      Nat.lt_pow_succ_log_self (by norm_num) _⟩

/-- Exact partition of `(ℤ \ {0})^m` by `dyadicShell`: for `∀ j, k j ≠ 0`, `k ∈ dyadicShell s`
holds if and only if `s = uniqueShellIndex k`. -/
theorem mem_dyadicShell_iff_eq_uniqueShellIndex {m : ℕ} {k : Fin m → ℤ} (hk : ∀ j, k j ≠ 0)
    {s : Fin m → ℕ} : k ∈ dyadicShell s ↔ s = uniqueShellIndex k :=
  ⟨fun hks ↦ by
    by_contra hne
    exact Finset.disjoint_left.1 (disjoint_dyadicShell hne) hks
      (mem_dyadicShell_uniqueShellIndex hk),
   fun h ↦ h ▸ mem_dyadicShell_uniqueShellIndex hk⟩

/-- Dyadic Fourier block `δ_{s̄}(f, x) = ∑_{k ∈ ρ(s̄)} f̂(k) e(⟨k, x⟩)` on
`UnitAddTorus (Fin m)`. -/
@[expose] def dyadicBlock {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (s : Fin m → ℕ)
    (x : UnitAddTorus (Fin m)) : ℂ :=
  ∑ k ∈ dyadicShell s, UnitAddTorus.mFourierCoeff f k • UnitAddTorus.mFourier k x

/-- Definitional unfolding of `dyadicBlock`. -/
theorem dyadicBlock_def {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (s : Fin m → ℕ)
    (x : UnitAddTorus (Fin m)) :
    dyadicBlock f s x =
      ∑ k ∈ dyadicShell s, UnitAddTorus.mFourierCoeff f k • UnitAddTorus.mFourier k x := rfl

/-- `dyadicBlock f s` vanishes identically when some coordinate of `s` is zero. -/
theorem dyadicBlock_eq_zero_of_exists_zero {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    {s : Fin m → ℕ} (hs : ∃ j, s j = 0) : dyadicBlock f s = 0 := by
  ext x; simp [dyadicBlock_def, dyadicShell_eq_empty_of_exists_zero hs]

/-- Continuity of `dyadicBlock f s` on `UnitAddTorus (Fin m)`. -/
@[fun_prop] theorem continuous_dyadicBlock {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (s : Fin m → ℕ) : Continuous (dyadicBlock f s) := by unfold dyadicBlock; fun_prop

/-- Stepped hyperbolic cross `Q_t^{γ̄} = ⋃_{⟨s̄, γ̄⟩ < t} ρ(s̄)` in `ℤ^m`. -/
@[expose] def stepHyperbolicCross {m : ℕ} (γ : Fin m → ℝ) (t : ℝ) : Set (Fin m → ℤ) :=
  ⋃ (s : Fin m → ℕ) (_ : (∑ j : Fin m, (s j : ℝ) * γ j) < t), (dyadicShell s : Set (Fin m → ℤ))

/-- Definitional unfolding of `stepHyperbolicCross`. -/
theorem stepHyperbolicCross_def {m : ℕ} (γ : Fin m → ℝ) (t : ℝ) :
    stepHyperbolicCross γ t =
      ⋃ (s : Fin m → ℕ) (_ : (∑ j : Fin m, (s j : ℝ) * γ j) < t),
        (dyadicShell s : Set (Fin m → ℤ)) := rfl

/-- Membership characterization for `stepHyperbolicCross`. -/
@[simp, grind =] theorem mem_stepHyperbolicCross {m : ℕ} {γ : Fin m → ℝ} {t : ℝ}
    {k : Fin m → ℤ} :
    k ∈ stepHyperbolicCross γ t ↔
      ∃ s : Fin m → ℕ, (∑ j : Fin m, (s j : ℝ) * γ j) < t ∧ k ∈ dyadicShell s := by
  simp [stepHyperbolicCross_def]

/-- Inclusion `(dyadicShell s : Set _) ⊆ stepHyperbolicCross γ t` when `⟨s̄, γ̄⟩ < t`. -/
theorem subset_stepHyperbolicCross_of_lt {m : ℕ} {γ : Fin m → ℝ} {t : ℝ} {s : Fin m → ℕ}
    (hs : (∑ j : Fin m, (s j : ℝ) * γ j) < t) :
    (dyadicShell s : Set (Fin m → ℤ)) ⊆ stepHyperbolicCross γ t :=
  fun _ hk ↦ mem_stepHyperbolicCross.2 ⟨s, hs, hk⟩

/-- Disjointness of `dyadicShell s` from `stepHyperbolicCross γ t` whenever `t ≤ ⟨s̄, γ̄⟩`. -/
theorem disjoint_dyadicShell_stepHyperbolicCross {m : ℕ} {γ : Fin m → ℝ} {t : ℝ}
    {s : Fin m → ℕ} (hs : t ≤ ∑ j : Fin m, (s j : ℝ) * γ j) :
    Disjoint (dyadicShell s : Set (Fin m → ℤ)) (stepHyperbolicCross γ t) := by
  rw [Set.disjoint_left]; intro k hks hkt
  obtain ⟨s', hs't, hks'⟩ := mem_stepHyperbolicCross.1 hkt
  have hne : s ≠ s' := fun heq ↦ not_lt_of_ge hs (heq ▸ hs't)
  exact Finset.disjoint_left.1 (disjoint_dyadicShell hne) hks hks'

/-- Predicate asserting that `P : UnitAddTorus (Fin m) → ℂ` is a trigonometric polynomial whose
frequencies lie in `Λ ⊆ ℤ^m`. -/
@[expose] def IsTrigPolySupportedIn {m : ℕ} (Λ : Set (Fin m → ℤ))
    (P : UnitAddTorus (Fin m) → ℂ) : Prop :=
  ∃ (F : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℂ),
    (↑F : Set (Fin m → ℤ)) ⊆ Λ ∧ ∀ x, P x = ∑ k ∈ F, c k • UnitAddTorus.mFourier k x

/-- Definitional unfolding of `IsTrigPolySupportedIn`. -/
theorem isTrigPolySupportedIn_def {m : ℕ} (Λ : Set (Fin m → ℤ))
    (P : UnitAddTorus (Fin m) → ℂ) :
    IsTrigPolySupportedIn Λ P ↔
      ∃ (F : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℂ),
        (↑F : Set (Fin m → ℤ)) ⊆ Λ ∧ ∀ x, P x = ∑ k ∈ F, c k • UnitAddTorus.mFourier k x :=
  Iff.rfl

/-- Monotonicity of `IsTrigPolySupportedIn` in the frequency support set `Λ`. -/
theorem IsTrigPolySupportedIn.mono {m : ℕ} {Λ₁ Λ₂ : Set (Fin m → ℤ)} (h : Λ₁ ⊆ Λ₂)
    {P : UnitAddTorus (Fin m) → ℂ} (hP : IsTrigPolySupportedIn Λ₁ P) :
    IsTrigPolySupportedIn Λ₂ P :=
  let ⟨F, c, hF, hP⟩ := hP; ⟨F, c, hF.trans h, hP⟩

/-- The zero function is a trigonometric polynomial supported in any frequency set `Λ`. -/
theorem IsTrigPolySupportedIn.zero {m : ℕ} (Λ : Set (Fin m → ℤ)) :
    IsTrigPolySupportedIn Λ (0 : UnitAddTorus (Fin m) → ℂ) :=
  ⟨∅, 0, by simp, fun _ ↦ by simp⟩

/-- Closure of `IsTrigPolySupportedIn Λ` under pointwise addition. -/
theorem IsTrigPolySupportedIn.add {m : ℕ} {Λ : Set (Fin m → ℤ)}
    {P₁ P₂ : UnitAddTorus (Fin m) → ℂ} (h₁ : IsTrigPolySupportedIn Λ P₁)
    (h₂ : IsTrigPolySupportedIn Λ P₂) : IsTrigPolySupportedIn Λ (P₁ + P₂) := by
  classical
  rcases h₁ with ⟨F₁, c₁, hF₁, hP₁⟩; rcases h₂ with ⟨F₂, c₂, hF₂, hP₂⟩
  refine ⟨F₁ ∪ F₂, fun k ↦ (if k ∈ F₁ then c₁ k else 0) + (if k ∈ F₂ then c₂ k else 0),
    by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂, fun x ↦ ?_⟩
  simp only [Pi.add_apply, hP₁ x, hP₂ x, add_smul, Finset.sum_add_distrib]; congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun _ hk ↦ by simp [hk]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun _ hk ↦ by simp [hk]

/-- Closure of `IsTrigPolySupportedIn Λ` under scalar multiplication. -/
theorem IsTrigPolySupportedIn.smul {m : ℕ} {Λ : Set (Fin m → ℤ)} (a : ℂ)
    {P : UnitAddTorus (Fin m) → ℂ} (hP : IsTrigPolySupportedIn Λ P) :
    IsTrigPolySupportedIn Λ (a • P) := by
  rcases hP with ⟨F, c, hF, hP⟩
  exact ⟨F, fun k ↦ a * c k, hF, fun x ↦ by
    simp only [Pi.smul_apply, hP x, smul_eq_mul, Finset.mul_sum]; ring_nf⟩

/-- Closure of `IsTrigPolySupportedIn Λ` under negation. -/
theorem IsTrigPolySupportedIn.neg {m : ℕ} {Λ : Set (Fin m → ℤ)}
    {P : UnitAddTorus (Fin m) → ℂ} (hP : IsTrigPolySupportedIn Λ P) :
    IsTrigPolySupportedIn Λ (-P) := by simpa using hP.smul (-1 : ℂ)

/-- Closure of `IsTrigPolySupportedIn Λ` under subtraction. -/
theorem IsTrigPolySupportedIn.sub {m : ℕ} {Λ : Set (Fin m → ℤ)}
    {P₁ P₂ : UnitAddTorus (Fin m) → ℂ} (h₁ : IsTrigPolySupportedIn Λ P₁)
    (h₂ : IsTrigPolySupportedIn Λ P₂) : IsTrigPolySupportedIn Λ (P₁ - P₂) :=
  sub_eq_add_neg P₁ P₂ ▸ h₁.add h₂.neg

/-- Closure of `IsTrigPolySupportedIn Λ` under finite sums. -/
theorem IsTrigPolySupportedIn.finset_sum {m : ℕ} {ι : Type*} {Λ : Set (Fin m → ℤ)}
    (S : Finset ι) {P : ι → UnitAddTorus (Fin m) → ℂ}
    (hP : ∀ i ∈ S, IsTrigPolySupportedIn Λ (P i)) :
    IsTrigPolySupportedIn Λ (fun x ↦ ∑ i ∈ S, P i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact IsTrigPolySupportedIn.zero Λ
  | insert a T haT ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a T, P i x) = P a + fun x ↦ ∑ i ∈ T, P i x from
        funext fun _ ↦ Finset.sum_insert haT]
      exact (hP a (Finset.mem_insert_self a T)).add
        (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

/-- Every trigonometric polynomial supported in `Λ` is continuous on `UnitAddTorus (Fin m)`. -/
theorem IsTrigPolySupportedIn.continuous {m : ℕ} {Λ : Set (Fin m → ℤ)}
    {P : UnitAddTorus (Fin m) → ℂ} (hP : IsTrigPolySupportedIn Λ P) : Continuous P := by
  rcases hP with ⟨_, _, _, hP⟩; rw [funext hP]; fun_prop

/-- Every trigonometric polynomial supported in `Λ` is integrable on `UnitAddTorus (Fin m)`. -/
theorem IsTrigPolySupportedIn.integrable {m : ℕ} {Λ : Set (Fin m → ℤ)}
    {P : UnitAddTorus (Fin m) → ℂ} (hP : IsTrigPolySupportedIn Λ P) : Integrable P volume :=
  hP.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma mFourierCoeff_finset_sum_smul_mFourier {m : ℕ} (F : Finset (Fin m → ℤ))
    (c : (Fin m → ℤ) → ℂ) (k : Fin m → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ ∑ n ∈ F, c n • UnitAddTorus.mFourier n x) k =
      if k ∈ F then c k else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  | insert n T hnT ih =>
      have hfn : (fun x ↦ ∑ l ∈ insert n T, c l • UnitAddTorus.mFourier l x) =
          c n • ⇑(UnitAddTorus.mFourier n) +
            fun x ↦ ∑ l ∈ T, c l • UnitAddTorus.mFourier l x :=
        funext fun _ ↦ Finset.sum_insert hnT
      rw [hfn, UnitAddTorus.mFourierCoeff_add
          ((by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)),
        UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, ih,
        Pi.single_apply]
      by_cases hkn : k = n
      · subst hkn; simp [hnT]
      · simp [hkn]

/-- Vanishing of Fourier coefficients outside `Λ` for polynomials supported in `Λ`. -/
theorem IsTrigPolySupportedIn.mFourierCoeff_eq_zero_of_not_mem {m : ℕ} {Λ : Set (Fin m → ℤ)}
    {P : UnitAddTorus (Fin m) → ℂ} (hP : IsTrigPolySupportedIn Λ P) {k : Fin m → ℤ}
    (hk : k ∉ Λ) : UnitAddTorus.mFourierCoeff P k = 0 := by
  rcases hP with ⟨F, c, hF, hP⟩
  rw [funext hP, mFourierCoeff_finset_sum_smul_mFourier]
  exact ite_eq_right_iff.2 fun hkF ↦ absurd (hF hkF) hk

/-- Exact Fourier coefficients of `dyadicBlock f s`. -/
theorem mFourierCoeff_dyadicBlock {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (s : Fin m → ℕ)
    (k : Fin m → ℤ) :
    UnitAddTorus.mFourierCoeff (dyadicBlock f s) k =
      if k ∈ dyadicShell s then UnitAddTorus.mFourierCoeff f k else 0 :=
  mFourierCoeff_finset_sum_smul_mFourier (dyadicShell s) (UnitAddTorus.mFourierCoeff f) k

/-- Every dyadic block `dyadicBlock f s` is supported in `dyadicShell s`. -/
theorem isTrigPolySupportedIn_dyadicBlock {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (s : Fin m → ℕ) : IsTrigPolySupportedIn (dyadicShell s : Set (Fin m → ℤ)) (dyadicBlock f s) :=
  ⟨dyadicShell s, UnitAddTorus.mFourierCoeff f, Subset.rfl, fun _ ↦ rfl⟩

/-- If `P` is supported in `Λ` disjoint from `dyadicShell s`, then `dyadicBlock P s = 0`. -/
theorem dyadicBlock_eq_zero_of_isTrigPolySupportedIn_disjoint {m : ℕ} {Λ : Set (Fin m → ℤ)}
    {P : UnitAddTorus (Fin m) → ℂ} (hP : IsTrigPolySupportedIn Λ P) {s : Fin m → ℕ}
    (hdisj : Disjoint (dyadicShell s : Set (Fin m → ℤ)) Λ) : dyadicBlock P s = 0 := by
  ext x; exact Finset.sum_eq_zero fun k hk ↦ by
    rw [hP.mFourierCoeff_eq_zero_of_not_mem (Set.disjoint_left.1 hdisj hk), zero_smul]

/-- Subtracting any trigonometric polynomial `P` supported in `stepHyperbolicCross γ t` leaves
`dyadicBlock f s` unchanged whenever `t ≤ ⟨s̄, γ̄⟩` and `f` is integrable. -/
theorem dyadicBlock_sub_eq_of_isTrigPolySupportedIn_stepHyperbolicCross {m : ℕ}
    {f P : UnitAddTorus (Fin m) → ℂ} (hf : Integrable f volume) {γ : Fin m → ℝ} {t : ℝ}
    (hP : IsTrigPolySupportedIn (stepHyperbolicCross γ t) P) {s : Fin m → ℕ}
    (hs : t ≤ ∑ j : Fin m, (s j : ℝ) * γ j) :
    dyadicBlock (f - P) s = dyadicBlock f s := by
  have hdisj := disjoint_dyadicShell_stepHyperbolicCross hs
  ext x; dsimp [dyadicBlock]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkP := hP.mFourierCoeff_eq_zero_of_not_mem (Set.disjoint_left.1 hdisj hk)
  rw [sub_eq_add_neg, UnitAddTorus.mFourierCoeff_add hf hP.integrable.neg,
    show (-P : UnitAddTorus (Fin m) → ℂ) = (-1 : ℂ) • P by ext; simp,
    UnitAddTorus.mFourierCoeff_smul, hkP, smul_zero, add_zero]

/-- Extended best trigonometric approximation `E_n^{(γ̄)}(f)_{q̄, β̄, τ̄}` in the anisotropic
Lorentz–Zygmund metric by polynomials with frequencies in `stepHyperbolicCross γ n`. -/
@[expose] def eBestTrigApprox {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) (f : UnitAddTorus (Fin m) → ℂ)
    (q β τ : Fin m → ℝ) : ℝ≥0∞ :=
  ⨅ (P : UnitAddTorus (Fin m) → ℂ) (_ : IsTrigPolySupportedIn (stepHyperbolicCross γ n) P),
    eAnisotropicLZNorm (f - P) q β τ

/-- Definitional unfolding of `eBestTrigApprox`. -/
theorem eBestTrigApprox_def {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) (f : UnitAddTorus (Fin m) → ℂ)
    (q β τ : Fin m → ℝ) :
    eBestTrigApprox γ n f q β τ =
      ⨅ (P : UnitAddTorus (Fin m) → ℂ) (_ : IsTrigPolySupportedIn (stepHyperbolicCross γ n) P),
        eAnisotropicLZNorm (f - P) q β τ := rfl

/-- Real-valued best trigonometric approximation `E_n^{(γ̄)}(f)_{q̄, β̄, τ̄}`. -/
@[expose] def bestTrigApprox {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) (f : UnitAddTorus (Fin m) → ℂ)
    (q β τ : Fin m → ℝ) : ℝ := (eBestTrigApprox γ n f q β τ).toReal

/-- Definitional unfolding of `bestTrigApprox`. -/
theorem bestTrigApprox_def {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) (f : UnitAddTorus (Fin m) → ℂ)
    (q β τ : Fin m → ℝ) :
    bestTrigApprox γ n f q β τ = (eBestTrigApprox γ n f q β τ).toReal := rfl

/-- Best trigonometric approximation `E_n^{(γ̄)}(f)_{p̄}` in the mixed Lebesgue specialization
(`β̄ = 0`, `τ̄ = p̄`). -/
@[expose] def bestTrigApproxLp {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) (f : UnitAddTorus (Fin m) → ℂ)
    (p : Fin m → ℝ) : ℝ := bestTrigApprox γ n f p 0 p

/-- Definitional unfolding of `bestTrigApproxLp`. -/
theorem bestTrigApproxLp_def {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) (f : UnitAddTorus (Fin m) → ℂ)
    (p : Fin m → ℝ) : bestTrigApproxLp γ n f p = bestTrigApprox γ n f p 0 p := rfl

/-- Upper bound on `eBestTrigApprox` from any admissible approximating polynomial `P`. -/
theorem eBestTrigApprox_le_of_isTrigPolySupportedIn {m : ℕ} {γ : Fin m → ℝ} {n : ℕ}
    (f : UnitAddTorus (Fin m) → ℂ) {P : UnitAddTorus (Fin m) → ℂ}
    (hP : IsTrigPolySupportedIn (stepHyperbolicCross γ n) P) (q β τ : Fin m → ℝ) :
    eBestTrigApprox γ n f q β τ ≤ eAnisotropicLZNorm (f - P) q β τ := iInf₂_le P hP

/-- Choosing `P = 0` bounds `eBestTrigApprox γ n f q β τ` by `eAnisotropicLZNorm f q β τ`. -/
theorem eBestTrigApprox_le_self {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) (f : UnitAddTorus (Fin m) → ℂ)
    (q β τ : Fin m → ℝ) :
    eBestTrigApprox γ n f q β τ ≤ eAnisotropicLZNorm f q β τ := by
  simpa using eBestTrigApprox_le_of_isTrigPolySupportedIn f
    (IsTrigPolySupportedIn.zero (stepHyperbolicCross γ n)) q β τ

/-- Real-valued bound `bestTrigApprox γ n f q β τ ≤ anisotropicLZNorm f q β τ` when finite. -/
theorem bestTrigApprox_le_self {m : ℕ} (γ : Fin m → ℝ) (n : ℕ) {f : UnitAddTorus (Fin m) → ℂ}
    {q β τ : Fin m → ℝ} (hf : eAnisotropicLZNorm f q β τ ≠ ∞) :
    bestTrigApprox γ n f q β τ ≤ anisotropicLZNorm f q β τ :=
  ENNReal.toReal_mono hf (eBestTrigApprox_le_self γ n f q β τ)

end DyadicShellsAndBlocks

/-! ### Part B: Unified 1D Profile Estimate and Exact Asymptotic Order of Packets -/

section PacketsAndAsymptotics

private lemma one_add_abs_logb_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    1 + |Real.logb 2 t| = 1 - Real.logb 2 t := by
  rw [abs_of_nonpos (Real.logb_nonpos one_lt_two ht.1.le ht.2), sub_eq_add_neg]

private lemma lintegral_Ioc_two_neg_lzWeight1D_le {q τ : ℝ} (hq : 0 < q) (hτ : 0 < τ) (β : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-(s : ℝ))), ENNReal.ofReal (lzWeight1D q β τ t) ≤
        ENNReal.ofReal (C₁ * ((2 : ℝ) ^ (-(s : ℝ) * (τ / q)) * ((s : ℝ) + 1) ^ (β * τ))) := by
  set I : ℝ≥0∞ := ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (lzWeight1D q (max β 0) τ u)
  have hI_lt : I < ∞ := by
    have hlt := eLZNorm1D_const_one_lt_top hq hτ (max β 0)
    rw [eLZNorm1D_def, eLZProfileNorm1D_def] at hlt
    have hint_lt : (∫⁻ t in Ioc (0 : ℝ) 1,
        (volume : Measure UnitAddCircle).decreasingRearrangement
          (‖(fun _ : UnitAddCircle ↦ (1 : ℂ)) ·‖ₑ) t ^ τ *
          ENNReal.ofReal (lzWeight1D q (max β 0) τ t)) < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hτ)] at hlt; exact lt_irrefl _ hlt
    refine lt_of_le_of_lt ?_ hint_lt
    dsimp [I]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
    have hrearr : (1 : ℝ≥0∞) ≤ (volume : Measure UnitAddCircle).decreasingRearrangement
        (‖(fun _ : UnitAddCircle ↦ (1 : ℂ)) ·‖ₑ) u := by
      refine le_of_forall_lt fun c hc ↦ ?_
      rw [Measure.lt_decreasingRearrangement_iff]
      have hset : {y : UnitAddCircle | c < ‖(1 : ℂ)‖ₑ} = Set.univ := by ext y; simp [hc]
      rw [hset, measure_univ]; exact ENNReal.ofReal_lt_one.2 hu.2
    simpa using mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hrearr hτ.le) zero_le
  refine ⟨I.toReal + 1, by positivity, fun s ↦ ?_⟩
  let a : ℝ := (2 : ℝ) ^ (-(s : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have ha_le : a ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg _))
  have hlog_a : 1 + |Real.logb 2 a| = (s : ℝ) + 1 := by
    rw [one_add_abs_logb_Ioc ⟨ha_pos, ha_le⟩, Real.logb_rpow two_pos one_lt_two.ne']; ring
  let H : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ (β * τ))
  have hcomp := TauCeti.setLIntegral_comp_mul_left_mul_rpow H ha_pos measurableSet_Ioc
    (S := Ioc (0 : ℝ) a) (T := Ioc (0 : ℝ) 1)
    (fun u ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_pos ha_pos h1, (mul_le_mul_of_nonneg_left h2 ha_pos.le).trans_eq
        (mul_one a)⟩, fun ⟨h1, h2⟩ ↦ ⟨pos_of_mul_pos_right h1 ha_pos.le,
        le_of_mul_le_mul_left (h2.trans_eq (mul_one a).symm) ha_pos⟩⟩)
    (fun _ hu ↦ hu.1.le) (τ / q - 1)
  have hstep : ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (lzWeight1D q β τ t) =
      ENNReal.ofReal (a ^ (τ / q)) *
        ∫⁻ u in Ioc (0 : ℝ) 1, H (a * u) * ENNReal.ofReal (u ^ (τ / q - 1)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc
        (g := fun t ↦ H t * ENNReal.ofReal (t ^ (τ / q - 1))) fun t _ ↦ by
          dsimp only [H]; rw [lzWeight1D_def, ← ENNReal.ofReal_mul (by positivity)],
      hcomp, ← mul_assoc, show ENNReal.ofReal (a ^ (-((τ / q - 1) + 1))) =
        ENNReal.ofReal (a ^ (-(τ / q))) by congr 1; ring_nf,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _), ← Real.rpow_add ha_pos, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [hstep]
  have hint_le : ∫⁻ u in Ioc (0 : ℝ) 1, H (a * u) * ENNReal.ofReal (u ^ (τ / q - 1)) ≤
      ENNReal.ofReal (((s : ℝ) + 1) ^ (β * τ)) * ENNReal.ofReal (I.toReal + 1) := by
    have hI_le : I ≤ ENNReal.ofReal (I.toReal + 1) :=
      (ENNReal.ofReal_toReal hI_lt.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hI_le zero_le)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
    have hau : a * u ∈ Ioc (0 : ℝ) 1 :=
      ⟨mul_pos ha_pos hu.1, (mul_le_of_le_one_right ha_pos.le hu.2).trans ha_le⟩
    have hlog : (1 + |Real.logb 2 (a * u)|) ^ (β * τ) ≤
        ((s : ℝ) + 1) ^ (β * τ) * (1 + |Real.logb 2 u|) ^ (max β 0 * τ) := by
      rw [← hlog_a]
      by_cases hβ : 0 ≤ β
      · rw [max_eq_left hβ, ← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (mul_nonneg hβ hτ.le)
        rw [one_add_abs_logb_Ioc hau, one_add_abs_logb_Ioc ⟨ha_pos, ha_le⟩,
          one_add_abs_logb_Ioc hu, Real.logb_mul ha_pos.ne' hu.1.ne']
        nlinarith [Real.logb_nonpos one_lt_two ha_pos.le ha_le,
          Real.logb_nonpos one_lt_two hu.1.le hu.2]
      · rw [max_eq_right (le_of_not_ge hβ), zero_mul, Real.rpow_zero, mul_one]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hβ) hτ.le)
        rw [one_add_abs_logb_Ioc hau, one_add_abs_logb_Ioc ⟨ha_pos, ha_le⟩,
          Real.logb_mul ha_pos.ne' hu.1.ne']
        linarith [Real.logb_nonpos one_lt_two hu.1.le hu.2]
    dsimp only [H]
    rw [lzWeight1D_def, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hlog
      (Real.rpow_nonneg hu.1.le _)).trans_eq (mul_assoc _ _ _))
  refine (mul_le_mul_of_nonneg_left hint_le zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _)]
  congr 1; dsimp [a]; rw [← Real.rpow_mul two_pos.le]; ring

/-- Unified 1D Lorentz–Zygmund profile bound for `min (2^(s * θ), t^(-θ))` uniformly over all
`θ ∈ [1 / q + δ, 1]` and `s : ℕ`. -/
theorem eLZProfileNorm1D_min_rpow_le {q τ δ : ℝ} (hq : 0 < q) (hτ : 0 < τ) (hδ : 0 < δ)
    (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ : ℝ}, 1 / q + δ ≤ θ → θ ≤ 1 → ∀ s : ℕ,
      eLZProfileNorm1D q β τ
        (fun t ↦ ENNReal.ofReal (min ((2 : ℝ) ^ ((s : ℝ) * θ)) (t ^ (-θ)))) ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ ((s : ℝ) * (θ - 1 / q)) * ((s : ℝ) + 1) ^ β)) := by
  obtain ⟨C₁, hC₁, hhead⟩ := lintegral_Ioc_two_neg_lzWeight1D_le hq hτ β
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := |β * τ| + 1
  have hR_pos : 0 < R := by positivity
  let η : ℝ := τ * δ * Real.log 2 / (2 * R)
  have hη : 0 < η := by positivity
  let M₀ : ℝ := (2 ^ τ) * max 1 ((2 : ℝ) ^ (β * τ)) * max 1 ((2 : ℝ) ^ (1 - τ / q))
  have hM₀ : 0 < M₀ := by positivity
  let M₁ : ℝ := (1 + η⁻¹) ^ |β * τ|
  have hM₁ : 0 < M₁ := by positivity
  let r₀ : ℝ := (2 : ℝ) ^ (-(τ * δ / 2))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos two_pos _
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [mul_pos hτ hδ])
  have hsub_r₀ : 0 < 1 - r₀ := sub_pos.2 hr₀_lt
  let C_tot : ℝ := C₁ + M₀ * M₁ * (1 - r₀)⁻¹
  have hC_tot : 0 < C_tot := by positivity
  refine ⟨C_tot ^ (1 / τ), Real.rpow_pos_of_pos hC_tot _, fun {θ} hθ_low hθ_upp s ↦ ?_⟩
  have hθ_sub : δ ≤ θ - 1 / q := by linarith
  have hθ_pos : 0 < θ := by linarith [one_div_pos.2 hq]
  let a : ℝ := (2 : ℝ) ^ (-(s : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have ha_le : a ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg _))
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (min ((2 : ℝ) ^ ((s : ℝ) * θ)) (t ^ (-θ)))
  let F : ℝ → ℝ≥0∞ := fun t ↦ g t ^ τ * ENNReal.ofReal (lzWeight1D q β τ t)
  let S : ℝ := (2 : ℝ) ^ ((s : ℝ) * τ * (θ - 1 / q)) * ((s : ℝ) + 1) ^ (β * τ)
  have hS_pos : 0 < S := by positivity
  have hsplit : ∫⁻ t in Ioc (0 : ℝ) 1, F t ≤
      (∫⁻ t in Ioc (0 : ℝ) a, F t) + ∫⁻ t in Ioc a 1, F t := by
    rw [← Ioc_union_Ioc_eq_Ioc ha_pos.le ha_le]; exact lintegral_union_le F (Ioc 0 a) (Ioc a 1)
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) a, F t ≤ ENNReal.ofReal (C₁ * S) := by
    have h1 : ∫⁻ t in Ioc (0 : ℝ) a, F t ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * θ * τ)) *
          ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (lzWeight1D q β τ t) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      have hnn : 0 ≤ min ((2 : ℝ) ^ ((s : ℝ) * θ)) (t ^ (-θ)) :=
        le_min (by positivity) (Real.rpow_nonneg ht.1.le _)
      dsimp [F, g]; rw [ENNReal.ofReal_rpow_of_nonneg hnn hτ.le]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        ((Real.rpow_le_rpow hnn (min_le_left _ _) hτ.le).trans_eq
          (by rw [← Real.rpow_mul two_pos.le]))) zero_le
    refine h1.trans ((mul_le_mul_of_nonneg_left (hhead s) zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [S]
    calc (2 : ℝ) ^ ((s : ℝ) * θ * τ) *
          (C₁ * ((2 : ℝ) ^ (-(s : ℝ) * (τ / q)) * ((s : ℝ) + 1) ^ (β * τ)))
        = C₁ * (((2 : ℝ) ^ ((s : ℝ) * θ * τ) * (2 : ℝ) ^ (-(s : ℝ) * (τ / q))) *
            ((s : ℝ) + 1) ^ (β * τ)) := by ring
      _ = _ := by rw [← Real.rpow_add two_pos]; congr 3; ring
  have hdyad : ∀ n : ℕ, ∫⁻ t in Ioc ((2 : ℝ) ^ (-(n : ℝ))) 1, F t ≤
      ∑ k ∈ Finset.range n,
        ∫⁻ t in Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))), F t := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        have hle1 : (2 : ℝ) ^ (-(((n : ℝ) + 1))) ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have hle2 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg _))
        rw [Nat.cast_add, Nat.cast_one, ← Ioc_union_Ioc_eq_Ioc hle1 hle2, Finset.sum_range_succ]
        exact (lintegral_union_le F _ _).trans ((add_comm _ _).trans_le (add_le_add_left ih _))
  have hshell : ∀ k ∈ Finset.range s,
      ∫⁻ t in Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))), F t ≤
        ENNReal.ofReal (M₀ * M₁ * r₀ ^ (s - k) * S) := by
    intro k hk
    have hks : k < s := Finset.mem_range.1 hk
    let Ik := Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ)))
    have hpt : ∀ t ∈ Ik, F t ≤ ENNReal.ofReal (M₀ *
        ((2 : ℝ) ^ ((k : ℝ) * θ * τ + (-(k : ℝ) * (τ / q - 1)))) * ((k : ℝ) + 1) ^ (β * τ)) := by
      intro t ht
      have ht_pos : 0 < t := (Real.rpow_pos_of_pos two_pos _).trans ht.1
      have ht_le1 : t ≤ 1 := ht.2.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.2 (Nat.cast_nonneg _)))
      have hg_le : min ((2 : ℝ) ^ ((s : ℝ) * θ)) (t ^ (-θ)) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) * θ) := by
        refine (min_le_right _ _).trans ?_
        have h1 : t ^ (-θ) ≤ ((2 : ℝ) ^ (-((k : ℝ) + 1))) ^ (-θ) := by
          rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ht.1.le hθ_pos.le)
        refine h1.trans ?_
        rw [← Real.rpow_mul two_pos.le, show -((k : ℝ) + 1) * (-θ) = θ + (k : ℝ) * θ by ring,
          Real.rpow_add two_pos]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le one_le_two hθ_upp).trans_eq (Real.rpow_one 2))
          (by positivity)
      have hlog_bounds : (k : ℝ) + 1 ≤ 1 + |Real.logb 2 t| ∧
          1 + |Real.logb 2 t| ≤ 2 * ((k : ℝ) + 1) := by
        rw [one_add_abs_logb_Ioc ⟨ht_pos, ht_le1⟩]
        have hl1 := Real.logb_le_logb_of_le one_lt_two ht_pos ht.2
        have hl2 := Real.logb_le_logb_of_le one_lt_two (by positivity) ht.1.le
        rw [Real.logb_rpow two_pos one_lt_two.ne'] at hl1 hl2
        exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ k by positivity]⟩
      have hlog_pow : (1 + |Real.logb 2 t|) ^ (β * τ) ≤
          max 1 ((2 : ℝ) ^ (β * τ)) * ((k : ℝ) + 1) ^ (β * τ) := by
        rcases le_or_gt 0 (β * τ) with hβτ | hβτ
        · exact (Real.rpow_le_rpow (by positivity) hlog_bounds.2 hβτ).trans
            ((Real.mul_rpow two_pos.le (by positivity)).trans_le
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        · refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlog_bounds.1 hβτ.le).trans ?_
          simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (β * τ)))
            (Real.rpow_nonneg (by positivity) (β * τ))
      have ht_pow : t ^ (τ / q - 1) ≤
          max 1 ((2 : ℝ) ^ (1 - τ / q)) * (2 : ℝ) ^ (-(k : ℝ) * (τ / q - 1)) := by
        rcases le_or_gt 0 (τ / q - 1) with hτq | hτq
        · exact (Real.rpow_le_rpow ht_pos.le ht.2 hτq).trans
            (by rw [← Real.rpow_mul two_pos.le]
                simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (1 - τ / q)))
                  (Real.rpow_nonneg two_pos.le _))
        · refine (Real.rpow_le_rpow_of_nonpos (by positivity) ht.1.le hτq.le).trans ?_
          rw [← Real.rpow_mul two_pos.le,
            show -((k : ℝ) + 1) * (τ / q - 1) = (1 - τ / q) + -(k : ℝ) * (τ / q - 1) by ring,
            Real.rpow_add two_pos]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hnn : 0 ≤ min ((2 : ℝ) ^ ((s : ℝ) * θ)) (t ^ (-θ)) :=
        le_min (by positivity) (Real.rpow_nonneg ht_pos.le _)
      dsimp only [F, g]
      rw [lzWeight1D_def, ENNReal.ofReal_rpow_of_nonneg hnn hτ.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hg_rpow : min ((2 : ℝ) ^ ((s : ℝ) * θ)) (t ^ (-θ)) ^ τ ≤
          (2 ^ τ) * (2 : ℝ) ^ ((k : ℝ) * θ * τ) :=
        (Real.rpow_le_rpow hnn hg_le hτ.le).trans_eq
          (by rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul two_pos.le])
      refine (mul_le_mul hg_rpow (mul_le_mul hlog_pow ht_pow (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
      rw [Real.rpow_add two_pos]; dsimp [M₀]; ring
    have hint_Ik : ∫⁻ t in Ik, F t ≤
        ENNReal.ofReal (M₀ * (2 : ℝ) ^ ((k : ℝ) * τ * (θ - 1 / q)) * ((k : ℝ) + 1) ^ (β * τ)) := by
      refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
      rw [setLIntegral_const, Real.volume_Ioc]
      refine (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      calc M₀ * (2 : ℝ) ^ ((k : ℝ) * θ * τ + -(k : ℝ) * (τ / q - 1)) *
            ((k : ℝ) + 1) ^ (β * τ) * (2 : ℝ) ^ (-(k : ℝ))
          = M₀ * ((2 : ℝ) ^ ((k : ℝ) * θ * τ + -(k : ℝ) * (τ / q - 1)) *
              (2 : ℝ) ^ (-(k : ℝ))) * ((k : ℝ) + 1) ^ (β * τ) := by ring
        _ = _ := by rw [← Real.rpow_add two_pos]; congr 3; ring
    refine hint_Ik.trans (ENNReal.ofReal_le_ofReal ?_)
    let m : ℕ := s - k
    have hm_eq : (k : ℝ) - (s : ℝ) = -(m : ℝ) := by
      have : s = k + m := (Nat.add_sub_of_le hks.le).symm
      rw [this, Nat.cast_add]; ring
    have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hratio_log : (((k : ℝ) + 1) / ((s : ℝ) + 1)) ^ (β * τ) ≤ ((m : ℝ) + 1) ^ |β * τ| := by
      rcases le_or_gt 0 (β * τ) with hβτ | hβτ
      · exact (Real.rpow_le_rpow (by positivity)
          ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ hks.le)) hβτ).trans
          ((Real.one_rpow _).trans_le (Real.one_le_rpow hm1_ge (abs_nonneg _)))
      · have hinv : ((s : ℝ) + 1) / ((k : ℝ) + 1) ≤ (m : ℝ) + 1 := by
          rw [div_le_iff₀ (by positivity), show (s : ℝ) = (k : ℝ) + (m : ℝ) by linarith [hm_eq]]
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
        have hpos_neg : 0 ≤ -(β * τ) := neg_nonneg.2 hβτ.le
        rw [abs_of_neg hβτ]
        conv_lhs =>
          rw [show β * τ = -(-(β * τ)) by ring, Real.rpow_neg (by positivity),
            ← Real.inv_rpow (by positivity), inv_div]
        exact Real.rpow_le_rpow (by positivity) hinv hpos_neg
    have hm_pow : ((m : ℝ) + 1) ^ |β * τ| ≤ M₁ * (2 : ℝ) ^ ((m : ℝ) * (τ * δ / 2)) := by
      have hlin : (m : ℝ) + 1 ≤ (1 + η⁻¹) * (η * (m : ℝ) + 1) := by
        nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) m), inv_nonneg.2 hη.le,
          mul_inv_cancel₀ hη.ne']
      have hexp : (m : ℝ) + 1 ≤ (1 + η⁻¹) * Real.exp (η * (m : ℝ)) :=
        hlin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
      have he_le : η * (m : ℝ) * |β * τ| ≤ (m : ℝ) * (τ * δ / 2) * Real.log 2 := by
        have h1 : η * (m : ℝ) * |β * τ| ≤ η * (m : ℝ) * R :=
          mul_le_mul_of_nonneg_left (by dsimp [R]; linarith) (by positivity)
        refine h1.trans_eq ?_
        dsimp [η]; field_simp [hR_pos.ne']
      calc ((m : ℝ) + 1) ^ |β * τ|
          ≤ ((1 + η⁻¹) * Real.exp (η * (m : ℝ))) ^ |β * τ| :=
            Real.rpow_le_rpow (by positivity) hexp (abs_nonneg _)
        _ = M₁ * Real.exp (η * (m : ℝ) * |β * τ|) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
        _ ≤ M₁ * Real.exp ((m : ℝ) * (τ * δ / 2) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he_le) hM₁.le
        _ = M₁ * (2 : ℝ) ^ ((m : ℝ) * (τ * δ / 2)) := by
            rw [Real.rpow_def_of_pos two_pos]; ring_nf
    have hexp_k : (2 : ℝ) ^ ((k : ℝ) * τ * (θ - 1 / q)) ≤
        (2 : ℝ) ^ (-(m : ℝ) * τ * δ) * (2 : ℝ) ^ ((s : ℝ) * τ * (θ - 1 / q)) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hk_sub : (k : ℝ) * τ * (θ - 1 / q) - (s : ℝ) * τ * (θ - 1 / q) =
          -(m : ℝ) * τ * (θ - 1 / q) := by linear_combination τ * (θ - 1 / q) * hm_eq
      linarith [mul_le_mul_of_nonneg_left hθ_sub (by positivity : (0 : ℝ) ≤ (m : ℝ) * τ)]
    have hlog_k : ((k : ℝ) + 1) ^ (β * τ) ≤
        M₁ * (2 : ℝ) ^ ((m : ℝ) * (τ * δ / 2)) * ((s : ℝ) + 1) ^ (β * τ) := by
      rw [show ((k : ℝ) + 1) ^ (β * τ) =
          (((k : ℝ) + 1) / ((s : ℝ) + 1)) ^ (β * τ) * ((s : ℝ) + 1) ^ (β * τ) by
        rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_cancel₀ _ (by positivity)]]
      exact mul_le_mul_of_nonneg_right (hratio_log.trans hm_pow) (by positivity)
    have hr₀_pow : (2 : ℝ) ^ (-(m : ℝ) * τ * δ) * (2 : ℝ) ^ ((m : ℝ) * (τ * δ / 2)) = r₀ ^ m := by
      rw [← Real.rpow_add two_pos, show -(m : ℝ) * τ * δ + (m : ℝ) * (τ * δ / 2) =
        (-(τ * δ / 2)) * (m : ℝ) by ring, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    calc M₀ * (2 : ℝ) ^ ((k : ℝ) * τ * (θ - 1 / q)) * ((k : ℝ) + 1) ^ (β * τ)
        = M₀ * ((2 : ℝ) ^ ((k : ℝ) * τ * (θ - 1 / q)) * ((k : ℝ) + 1) ^ (β * τ)) := mul_assoc _ _ _
      _ ≤ M₀ * (((2 : ℝ) ^ (-(m : ℝ) * τ * δ) * (2 : ℝ) ^ ((s : ℝ) * τ * (θ - 1 / q))) *
            (M₁ * (2 : ℝ) ^ ((m : ℝ) * (τ * δ / 2)) * ((s : ℝ) + 1) ^ (β * τ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp_k hlog_k (by positivity) (by positivity))
            hM₀.le
      _ = M₀ * M₁ * ((2 : ℝ) ^ (-(m : ℝ) * τ * δ) * (2 : ℝ) ^ ((m : ℝ) * (τ * δ / 2))) * S := by
          dsimp [S]; ring
      _ = M₀ * M₁ * r₀ ^ m * S := by rw [hr₀_pow]
  have hgeom : ∑ k ∈ Finset.range s, r₀ ^ (s - k) ≤ (1 - r₀)⁻¹ := by
    have hinj : ∀ k₁ ∈ Finset.range s, ∀ k₂ ∈ Finset.range s, s - k₁ = s - k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ _; have := Finset.mem_range.1 hk₁; have := Finset.mem_range.1 hk₂; omega
    have hsum_le : ∑ k ∈ Finset.range s, r₀ ^ (s - k) ≤ ∑ m ∈ Finset.range (s + 1), r₀ ^ m := by
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ by
          rcases Finset.mem_image.1 hm with ⟨k, _, rfl⟩
          exact Finset.mem_range.2 (by omega))
        fun _ _ _ ↦ pow_nonneg hr₀_pos.le _
    refine hsum_le.trans ?_
    rw [inv_eq_one_div, le_div_iff₀ hsub_r₀, geom_sum_mul_neg]
    linarith [pow_nonneg hr₀_pos.le (s + 1)]
  have hpart2 : ∫⁻ t in Ioc a 1, F t ≤ ENNReal.ofReal (M₀ * M₁ * (1 - r₀)⁻¹ * S) := by
    refine (hdyad s).trans ((Finset.sum_le_sum hshell).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (∑ k ∈ Finset.range s, M₀ * M₁ * r₀ ^ (s - k) * S) =
        M₀ * M₁ * (∑ k ∈ Finset.range s, r₀ ^ (s - k)) * S by
      rw [← Finset.sum_mul, ← Finset.mul_sum]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity)) hS_pos.le
  have htot : ∫⁻ t in Ioc (0 : ℝ) 1, F t ≤ ENNReal.ofReal (C_tot * S) :=
    hsplit.trans ((add_le_add hpart1 hpart2).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp [C_tot]; ring))
  rw [eLZProfileNorm1D_def]
  refine (ENNReal.rpow_le_rpow htot (one_div_nonneg.2 hτ.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hτ.le)]
  congr 1; dsimp [S]
  rw [Real.mul_rpow hC_tot.le hS_pos.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by positivity),
    show (s : ℝ) * τ * (θ - 1 / q) * (1 / τ) = (s : ℝ) * (θ - 1 / q) by field_simp,
    show β * τ * (1 / τ) = β by field_simp]

/-- Univariate dyadic Dirichlet packet `∑_{k = 2^(s - 1)}^{2^s - 1} e(k x)` on `UnitAddCircle`
(`0` at `s = 0`). -/
@[expose] def dirichletPacket1D (s : ℕ) (x : UnitAddCircle) : ℂ :=
  if s = 0 then 0 else ∑ k ∈ Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s), fourier k x

/-- Definitional unfolding of `dirichletPacket1D`. -/
theorem dirichletPacket1D_def (s : ℕ) (x : UnitAddCircle) :
    dirichletPacket1D s x =
      if s = 0 then 0 else ∑ k ∈ Finset.Ico ((2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s), fourier k x := rfl

/-- At `s = 0`, `dirichletPacket1D 0 = 0`. -/
@[simp] theorem dirichletPacket1D_zero (x : UnitAddCircle) : dirichletPacket1D 0 x = 0 := rfl

/-- Continuity of `dirichletPacket1D s`. -/
@[fun_prop] theorem continuous_dirichletPacket1D (s : ℕ) : Continuous (dirichletPacket1D s) := by
  unfold dirichletPacket1D; split_ifs <;> fun_prop

/-- Univariate dyadic shell packet `∑_{k ∈ ρ(s)} e(k x)` on `UnitAddCircle`. -/
@[expose] def shellPacket1D (s : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ k ∈ dyadicShell1D s, fourier k x

/-- Definitional unfolding of `shellPacket1D`. -/
theorem shellPacket1D_def (s : ℕ) (x : UnitAddCircle) :
    shellPacket1D s x = ∑ k ∈ dyadicShell1D s, fourier k x := rfl

/-- At `s = 0`, `shellPacket1D 0 = 0`. -/
@[simp] theorem shellPacket1D_zero (x : UnitAddCircle) : shellPacket1D 0 x = 0 := by
  simp [shellPacket1D_def]

/-- Continuity of `shellPacket1D s`. -/
@[fun_prop] theorem continuous_shellPacket1D (s : ℕ) : Continuous (shellPacket1D s) := by
  unfold shellPacket1D; fun_prop

/-- Multivariate dyadic shell packet `∑_{k ∈ ρ(s̄)} e(⟨k, x⟩)` on `UnitAddTorus (Fin m)`. -/
@[expose] def shellPacket {m : ℕ} (s : Fin m → ℕ) (x : UnitAddTorus (Fin m)) : ℂ :=
  ∑ k ∈ dyadicShell s, UnitAddTorus.mFourier k x

/-- Definitional unfolding of `shellPacket`. -/
theorem shellPacket_def {m : ℕ} (s : Fin m → ℕ) (x : UnitAddTorus (Fin m)) :
    shellPacket s x = ∑ k ∈ dyadicShell s, UnitAddTorus.mFourier k x := rfl

/-- Continuity of `shellPacket s`. -/
@[fun_prop] theorem continuous_shellPacket {m : ℕ} (s : Fin m → ℕ) : Continuous (shellPacket s) :=
  by unfold shellPacket; fun_prop

/-- Decomposition `shellPacket1D s x = dirichletPacket1D s x + conj (dirichletPacket1D s x)`. -/
theorem shellPacket1D_eq_add_conj (s : ℕ) (x : UnitAddCircle) :
    shellPacket1D s x = dirichletPacket1D s x + conj (dirichletPacket1D s x) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · obtain ⟨_, heq⟩ := dyadicShell1D_eq_disjUnion (Nat.one_le_iff_ne_zero.2 hs0)
    rw [shellPacket1D_def, heq, Finset.sum_disjUnion, Finset.sum_map, dirichletPacket1D_def,
      ite_eq_right_iff.2 (fun h ↦ absurd h hs0), map_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ fourier_neg

/-- Real-part identity `shellPacket1D s x = (2 * (dirichletPacket1D s x).re : ℂ)`. -/
theorem shellPacket1D_eq_two_mul_re (s : ℕ) (x : UnitAddCircle) :
    shellPacket1D s x = ((2 * (dirichletPacket1D s x).re : ℝ) : ℂ) := by
  rw [shellPacket1D_eq_add_conj, Complex.add_conj]

/-- Tensor-product factorization `shellPacket s x = ∏_j shellPacket1D (s j) (x j)`. -/
theorem shellPacket_eq_prod {m : ℕ} (s : Fin m → ℕ) (x : UnitAddTorus (Fin m)) :
    shellPacket s x = ∏ j : Fin m, shellPacket1D (s j) (x j) := by
  simp only [shellPacket_def, shellPacket1D_def, dyadicShell_def, Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Exact Fourier coefficients of `shellPacket s`. -/
theorem mFourierCoeff_shellPacket {m : ℕ} (s : Fin m → ℕ) (k : Fin m → ℤ) :
    UnitAddTorus.mFourierCoeff (shellPacket s) k = if k ∈ dyadicShell s then 1 else 0 := by
  rw [show shellPacket s = fun x ↦ ∑ n ∈ dyadicShell s, (1 : ℂ) • UnitAddTorus.mFourier n x by
    ext x; simp [shellPacket_def], mFourierCoeff_finset_sum_smul_mFourier]

/-- Reproducing/orthogonality identity for `dyadicBlock` on `shellPacket s`. -/
theorem dyadicBlock_shellPacket {m : ℕ} (s s' : Fin m → ℕ) :
    dyadicBlock (shellPacket s) s' = if s' = s then shellPacket s else 0 := by
  split_ifs with h
  · subst h; ext x; simp only [dyadicBlock_def, shellPacket_def, mFourierCoeff_shellPacket]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  · ext x; simp only [dyadicBlock_def, mFourierCoeff_shellPacket, Pi.zero_apply]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [ite_eq_right_iff.2 fun hks ↦
        absurd hks (Finset.disjoint_left.1 (disjoint_dyadicShell h) hk), zero_smul]

/-- Trivial uniform bound `‖dirichletPacket1D s x‖ ≤ 2^(s - 1)` for `1 ≤ s`. -/
theorem norm_dirichletPacket1D_le_pow {s : ℕ} (hs : 1 ≤ s) (x : UnitAddCircle) :
    ‖dirichletPacket1D s x‖ ≤ (2 : ℝ) ^ (s - 1) := by
  rw [dirichletPacket1D_def, ite_eq_right_iff.2 (by omega)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun k _ ↦ (by simp [fourier_apply] : ‖fourier k x‖ = 1),
    Finset.sum_const, nsmul_eq_mul, mul_one, card_Ico_two_pow hs]
  norm_cast

/-- Trivial uniform bound `‖shellPacket1D s x‖ ≤ 2^s` for `1 ≤ s`. -/
theorem norm_shellPacket1D_le_pow {s : ℕ} (hs : 1 ≤ s) (x : UnitAddCircle) :
    ‖shellPacket1D s x‖ ≤ (2 : ℝ) ^ s := by
  rw [shellPacket1D_eq_add_conj]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj]
  have h := norm_dirichletPacket1D_le_pow hs x
  conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  linarith

private lemma fourier_one_sub_one_mul_sum_Ico (a : ℤ) (n : ℕ) (x : UnitAddCircle) :
    (fourier 1 x - 1) * ∑ k ∈ Finset.Ico a (a + n), fourier k x =
      fourier (a + n) x - fourier a x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hadd : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
      have hico : Finset.Ico a ((a + (n : ℤ)) + 1) =
          insert (a + (n : ℤ)) (Finset.Ico a (a + (n : ℤ))) := by
        ext k; simp
      rw [hadd, hico, Finset.sum_insert (by simp), mul_add, ih, sub_one_mul]
      conv_rhs => rw [fourier_add]
      ring

private lemma four_mul_abs_le_norm_fourier_one_sub_one {u : ℝ} (hu : |u| ≤ 1 / 2) :
    4 * |u| ≤ ‖fourier 1 (u : UnitAddCircle) - 1‖ := by
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  rw [show 2 * π * Complex.I * (1 : ℤ) * (u : ℂ) = Complex.I * ((2 * π * u : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, show (2 * π * u) / 2 = π * u by ring]
  have hjordan := Real.mul_abs_le_abs_sin
    (show |π * u| ≤ π / 2 by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hjordan
  conv_rhs => rw [abs_mul, abs_of_pos two_pos]
  linarith

/-- Pointwise kernel upper bound `‖dirichletPacket1D s u‖ ≤ min (2^(s - 1)) |u|⁻¹` on
`Ioc (-1 / 2) (1 / 2) \ {0}` for `1 ≤ s`. -/
theorem norm_dirichletPacket1D_coe_le {s : ℕ} (hs : 1 ≤ s) {u : ℝ}
    (hu : u ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) (hu0 : u ≠ 0) :
    ‖dirichletPacket1D s (u : UnitAddCircle)‖ ≤ min ((2 : ℝ) ^ (s - 1)) (|u|⁻¹) := by
  refine le_min (norm_dirichletPacket1D_le_pow hs (u : UnitAddCircle)) ?_
  have habs_pos : 0 < |u| := abs_pos.2 hu0
  have habs_le : |u| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
  have htel : (fourier 1 (u : UnitAddCircle) - 1) * dirichletPacket1D s (u : UnitAddCircle) =
      fourier ((2 : ℤ) ^ s) (u : UnitAddCircle) -
        fourier ((2 : ℤ) ^ (s - 1)) (u : UnitAddCircle) := by
    rw [dirichletPacket1D_def, ite_eq_right_iff.2 (by omega)]
    have heq : (2 : ℤ) ^ s = (2 : ℤ) ^ (s - 1) + (2 ^ (s - 1) : ℕ) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      push_cast; ring
    conv_lhs => rw [heq]
    exact (fourier_one_sub_one_mul_sum_Ico ((2 : ℤ) ^ (s - 1)) (2 ^ (s - 1))
      (u : UnitAddCircle)).trans (by rw [← heq])
  have hprod : 4 * |u| * ‖dirichletPacket1D s (u : UnitAddCircle)‖ ≤ 2 :=
    calc 4 * |u| * ‖dirichletPacket1D s (u : UnitAddCircle)‖
        ≤ ‖fourier 1 (u : UnitAddCircle) - 1‖ * ‖dirichletPacket1D s (u : UnitAddCircle)‖ :=
          mul_le_mul_of_nonneg_right (four_mul_abs_le_norm_fourier_one_sub_one habs_le)
            (norm_nonneg _)
      _ = ‖fourier ((2 : ℤ) ^ s) (u : UnitAddCircle) -
            fourier ((2 : ℤ) ^ (s - 1)) (u : UnitAddCircle)‖ := by rw [← norm_mul, htel]
      _ ≤ ‖fourier ((2 : ℤ) ^ s) (u : UnitAddCircle)‖ +
            ‖fourier ((2 : ℤ) ^ (s - 1)) (u : UnitAddCircle)‖ := norm_sub_le _ _
      _ = 2 := by simp only [fourier_apply, Circle.norm_coe]; norm_num
  rw [inv_eq_one_div, le_div_iff₀ habs_pos]
  linarith [mul_nonneg (norm_nonneg (dirichletPacket1D s (u : UnitAddCircle))) habs_pos.le]

/-- Pointwise kernel upper bound `‖shellPacket1D s u‖ ≤ 2 * min (2^(s - 1)) |u|⁻¹` on
`Ioc (-1 / 2) (1 / 2) \ {0}` for `1 ≤ s`. -/
theorem norm_shellPacket1D_coe_le {s : ℕ} (hs : 1 ≤ s) {u : ℝ}
    (hu : u ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) (hu0 : u ≠ 0) :
    ‖shellPacket1D s (u : UnitAddCircle)‖ ≤ 2 * min ((2 : ℝ) ^ (s - 1)) (|u|⁻¹) := by
  rw [shellPacket1D_eq_add_conj]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj, ← two_mul]
  exact mul_le_mul_of_nonneg_left (norm_dirichletPacket1D_coe_le hs hu hu0) zero_le_two

private lemma le_re_fourier_coe_of_abs_le {k : ℤ} {s : ℕ} (hk : |(k : ℝ)| < (2 : ℝ) ^ s)
    {u : ℝ} (hu : |u| ≤ (8 * (2 : ℝ) ^ s)⁻¹) :
    1 / 2 ≤ (fourier k (u : UnitAddCircle)).re := by
  rw [fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
  rw [show 2 * π * Complex.I * (k : ℂ) * (u : ℂ) = ((2 * π * (k : ℝ) * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_re]
  let θ : ℝ := 2 * π * (k : ℝ) * u
  have hθ : |θ| ≤ π / 3 := by
    have h1 : |θ| ≤ 2 * π * (2 : ℝ) ^ s * (8 * (2 : ℝ) ^ s)⁻¹ := by
      dsimp [θ]; rw [abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hk.le (by positivity)) hu (abs_nonneg _)
        (by positivity)
    have h2 : 2 * π * (2 : ℝ) ^ s * (8 * (2 : ℝ) ^ s)⁻¹ = π / 4 := by
      have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
      field_simp; ring
    linarith [Real.pi_pos]
  rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ

private lemma le_re_dirichletPacket1D_coe {s : ℕ} (hs : 1 ≤ s) {u : ℝ}
    (hu : |u| ≤ (8 * (2 : ℝ) ^ s)⁻¹) :
    (2 : ℝ) ^ ((s : ℤ) - 2) ≤ (dirichletPacket1D s (u : UnitAddCircle)).re := by
  rw [dirichletPacket1D_def, ite_eq_right_iff.2 (by omega), Complex.re_sum]
  refine le_trans ?_ (Finset.sum_le_sum (f := fun _ ↦ (1 / 2 : ℝ)) fun k hk ↦ ?_)
  · rw [Finset.sum_const, nsmul_eq_mul, card_Ico_two_pow hs,
      show ((s : ℤ) - 2) = (((s - 1 : ℕ) : ℤ) - 1) by omega, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_one]; push_cast; ring_nf; rfl
  · rw [Finset.mem_Ico] at hk
    have hk0 : (0 : ℤ) ≤ k := (pow_nonneg (by norm_num) _).trans hk.1
    exact le_re_fourier_coe_of_abs_le
      (by rw [abs_of_nonneg (by exact_mod_cast hk0)]; exact_mod_cast hk.2) hu

/-- Pointwise lower bound `(2 : ℝ)^(s - 2) ≤ ‖dirichletPacket1D s u‖` near `0` for `1 ≤ s`. -/
theorem le_norm_dirichletPacket1D_coe {s : ℕ} (hs : 1 ≤ s) {u : ℝ}
    (hu : |u| ≤ (8 * (2 : ℝ) ^ s)⁻¹) :
    (2 : ℝ) ^ ((s : ℤ) - 2) ≤ ‖dirichletPacket1D s (u : UnitAddCircle)‖ :=
  (le_re_dirichletPacket1D_coe hs hu).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Pointwise lower bound `(2 : ℝ)^(s - 1) ≤ ‖shellPacket1D s u‖` near `0` for `1 ≤ s`. -/
theorem le_norm_shellPacket1D_coe {s : ℕ} (hs : 1 ≤ s) {u : ℝ}
    (hu : |u| ≤ (8 * (2 : ℝ) ^ s)⁻¹) :
    (2 : ℝ) ^ (s - 1) ≤ ‖shellPacket1D s (u : UnitAddCircle)‖ := by
  have hre := le_re_dirichletPacket1D_coe hs hu
  rw [shellPacket1D_eq_two_mul_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) ((s : ℤ) - 2)])]
  have heq : (2 : ℝ) ^ (s - 1) = 2 * (2 : ℝ) ^ ((s : ℤ) - 2) := by
    rw [show ((s : ℤ) - 2) = ((s - 1 : ℕ) : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_one]; ring
  linarith

private lemma decreasingRearrangement_circle_le_of_coe_le {f : UnitAddCircle → ℂ}
    (hf : Continuous f) {A B : ℝ} (hA : 0 < A) (hB : ∀ x, ‖f x‖ ≤ B)
    (hAu : ∀ u ∈ Ioc (-1 / 2 : ℝ) (1 / 2), u ≠ 0 → ‖f (u : UnitAddCircle)‖ ≤ A * |u|⁻¹)
    {t : ℝ} (ht : 0 < t) :
    (volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal (min B (2 * A * t⁻¹)) := by
  rw [min_def]; split_ifs with hle
  · refine ((volume : Measure UnitAddCircle).decreasingRearrangement_le_essSup _ t).trans ?_
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB x)
  · rw [Measure.decreasingRearrangement_le_iff]
    let c : ℝ := 2 * A * t⁻¹
    have hmeas_S : MeasurableSet {x : UnitAddCircle | ENNReal.ofReal c < ‖f x‖ₑ} :=
      (isOpen_lt continuous_const hf.eNorm).measurableSet
    have hmp := UnitAddCircle.measurePreserving_mk (-1 / 2 : ℝ)
    rw [← hmp.measure_preimage hmeas_S.nullMeasurableSet,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      Measure.restrict_apply (hmeas_S.preimage AddCircle.measurable_mk')]
    refine (measure_mono (t := Ioo (-(t / 2)) (t / 2)) ?_).trans_eq
      (by rw [Real.volume_Ioo, show t / 2 - -(t / 2) = t by ring])
    rintro u ⟨hu1, hu2⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · exact ⟨by linarith, by linarith⟩
    · simp only [mem_preimage, mem_ofPred_eq, ← ofReal_norm] at hu1
      have hbd := ((ENNReal.ofReal_lt_ofReal_iff
        (norm_pos_iff.2 fun hz ↦ by simp [hz] at hu1)).1 hu1).trans_le (hAu u hu2 hu0)
      have habs_pos : 0 < |u| := abs_pos.2 hu0
      have hmul := mul_lt_mul_of_pos_right hbd (mul_pos ht habs_pos)
      have h1 : 2 * A * |u| < A * t :=
        calc 2 * A * |u| = c * (t * |u|) := by dsimp [c]; field_simp
          _ < A * |u|⁻¹ * (t * |u|) := hmul
          _ = A * t := by field_simp
      exact abs_lt.1 (by nlinarith)

/-- Decreasing rearrangement upper bound for `dirichletPacket1D s` (`1 ≤ s`, `0 < t`). -/
theorem decreasingRearrangement_dirichletPacket1D_le {s : ℕ} (hs : 1 ≤ s) {t : ℝ} (ht : 0 < t) :
    (volume : Measure UnitAddCircle).decreasingRearrangement (‖dirichletPacket1D s ·‖ₑ) t ≤
      ENNReal.ofReal (2 * min ((2 : ℝ) ^ s) (t⁻¹)) := by
  refine (decreasingRearrangement_circle_le_of_coe_le (continuous_dirichletPacket1D s) one_pos
    (norm_dirichletPacket1D_le_pow hs) (fun u hu hu0 ↦ by
      simpa using (norm_dirichletPacket1D_coe_le hs hu hu0).trans (min_le_right _ _)) ht).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_min_of_nonneg _ _ zero_le_two, mul_one]
  exact min_le_min (by linarith [pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega :
    s - 1 ≤ s), pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) s]) le_rfl

/-- Decreasing rearrangement upper bound `(shellPacket1D s)^*(t) ≤ 4 min(2^s, t⁻¹)` for `1 ≤ s`
and `0 < t`. -/
theorem decreasingRearrangement_shellPacket1D_le {s : ℕ} (hs : 1 ≤ s) {t : ℝ} (ht : 0 < t) :
    (volume : Measure UnitAddCircle).decreasingRearrangement (‖shellPacket1D s ·‖ₑ) t ≤
      ENNReal.ofReal (4 * min ((2 : ℝ) ^ s) (t⁻¹)) := by
  refine (decreasingRearrangement_circle_le_of_coe_le (continuous_shellPacket1D s) two_pos
    (norm_shellPacket1D_le_pow hs) (fun u hu hu0 ↦
      (norm_shellPacket1D_coe_le hs hu hu0).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)) ht).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_min_of_nonneg _ _ (by norm_num), show (2 : ℝ) * 2 = 4 by norm_num]
  exact min_le_min (by linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) s]) le_rfl

private lemma eLZNorm1D_ge_of_small_interval_lower {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) (α : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {s : ℕ} {f : UnitAddCircle → ℂ}, 1 ≤ s → Continuous f →
      (∀ u : ℝ, |u| ≤ (8 * (2 : ℝ) ^ s)⁻¹ → (2 : ℝ) ^ ((s : ℤ) - 2) ≤ ‖f (u : UnitAddCircle)‖) →
      ENNReal.ofReal (c₀ * ((2 : ℝ) ^ ((s : ℝ) * (1 - 1 / p)) * ((s : ℝ) + 1) ^ α)) ≤
        eLZNorm1D f p α τ := by
  let C_log : ℝ := min 1 ((5 : ℝ) ^ (α * τ))
  let C_pow : ℝ := min ((8 : ℝ) ^ (-(τ / p - 1))) ((16 : ℝ) ^ (-(τ / p - 1)))
  let K : ℝ := (1 / 8) ^ τ * C_log * C_pow * (1 / 16)
  have hK : 0 < K := by positivity
  refine ⟨K ^ (1 / τ), Real.rpow_pos_of_pos hK _, fun {s f} hs hf hlow ↦ ?_⟩
  let δ : ℝ := (8 * (2 : ℝ) ^ s)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]; rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := s)]
  let b : ℝ := (2 : ℝ) ^ ((s : ℤ) - 2)
  have hb_pos : 0 < b := by positivity
  have hmeas_vol : ENNReal.ofReal (2 * δ) ≤
      (volume : Measure UnitAddCircle) {x | ENNReal.ofReal (b / 2) < ‖f x‖ₑ} := by
    have hmeas_S : MeasurableSet {x : UnitAddCircle | ENNReal.ofReal (b / 2) < ‖f x‖ₑ} :=
      (isOpen_lt continuous_const hf.eNorm).measurableSet
    have hmp := UnitAddCircle.measurePreserving_mk (-1 / 2 : ℝ)
    rw [← hmp.measure_preimage hmeas_S.nullMeasurableSet,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      Measure.restrict_apply (hmeas_S.preimage AddCircle.measurable_mk')]
    refine le_trans (by rw [Real.volume_Ioc, show δ - -δ = 2 * δ by ring])
      (measure_mono (s := Ioc (-δ) δ) fun u hu ↦ ⟨?_, by linarith [hu.1], by linarith [hu.2]⟩)
    simp only [mem_preimage, mem_ofPred_eq, ← ofReal_norm]
    have hlu := hlow u (abs_le.2 ⟨hu.1.le, hu.2⟩)
    exact (ENNReal.ofReal_lt_ofReal_iff (hb_pos.trans_le hlu)).2 (by linarith)
  have hrearr_ge : ∀ t ∈ Ioc (δ / 2) δ, ENNReal.ofReal (b / 2) ≤
      (volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ) t := fun t ht ↦
    le_of_forall_lt fun c hc ↦ (Measure.lt_decreasingRearrangement_iff volume).2
      (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith [ht.2])).trans_le
        (hmeas_vol.trans (measure_mono fun _ hx ↦ hc.trans hx)))
  have hIoc_sub : Ioc (δ / 2) δ ⊆ Ioc (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let T_s : ℝ := (2 : ℝ) ^ ((s : ℝ) * τ * (1 - 1 / p)) * ((s : ℝ) + 1) ^ (α * τ)
  have hTs_pos : 0 < T_s := by positivity
  have hint_ge : ENNReal.ofReal (K * T_s) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1,
        (volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ) t ^ τ *
          ENNReal.ofReal (lzWeight1D p α τ t) := by
    refine le_trans ?_ (lintegral_mono_set hIoc_sub)
    have hpt : ∀ t ∈ Ioc (δ / 2) δ,
        ENNReal.ofReal ((b / 2) ^ τ *
          (C_log * ((s : ℝ) + 1) ^ (α * τ)) * (C_pow * ((2 : ℝ) ^ (-(s : ℝ))) ^ (τ / p - 1))) ≤
          (volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ) t ^ τ *
            ENNReal.ofReal (lzWeight1D p α τ t) := by
      intro t ht
      have ht_ioc := hIoc_sub ht
      have hlog_bd : (s : ℝ) + 1 ≤ 1 + |Real.logb 2 t| ∧
          1 + |Real.logb 2 t| ≤ 5 * ((s : ℝ) + 1) := by
        rw [one_add_abs_logb_Ioc ht_ioc]
        have hl1 := Real.logb_le_logb_of_le one_lt_two ht_ioc.1 ht.2
        have hl2 := Real.logb_le_logb_of_le one_lt_two (by positivity) ht.1.le
        have hδ_eq : δ = (2 : ℝ) ^ (-((s : ℝ) + 3)) := by
          dsimp [δ]; rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_add two_pos, ← Real.rpow_neg two_pos.le]; ring_nf
        have hδ2_eq : δ / 2 = (2 : ℝ) ^ (-((s : ℝ) + 4)) := by
          rw [hδ_eq, div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
            ← Real.rpow_add two_pos]; ring_nf
        rw [hδ_eq, Real.logb_rpow two_pos one_lt_two.ne'] at hl1
        rw [hδ2_eq, Real.logb_rpow two_pos one_lt_two.ne'] at hl2
        exact ⟨by linarith, by linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs]⟩
      have hlog_p : C_log * ((s : ℝ) + 1) ^ (α * τ) ≤ (1 + |Real.logb 2 t|) ^ (α * τ) := by
        rcases le_or_gt 0 (α * τ) with hατ | hατ
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
            (by simpa using Real.rpow_le_rpow (by positivity) hlog_bd.1 hατ)
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
            ((Real.mul_rpow (by norm_num) (by positivity)).symm.trans_le
              (Real.rpow_le_rpow_of_nonpos (by positivity) hlog_bd.2 hατ.le))
      have ht_p : C_pow * ((2 : ℝ) ^ (-(s : ℝ))) ^ (τ / p - 1) ≤ t ^ (τ / p - 1) := by
        have ht_u : t ≤ 8⁻¹ * (2 : ℝ) ^ (-(s : ℝ)) := ht.2.trans_eq
          (by dsimp [δ]; rw [mul_inv, ← Real.rpow_natCast, Real.rpow_neg two_pos.le])
        have ht_l : 16⁻¹ * (2 : ℝ) ^ (-(s : ℝ)) ≤ t := (le_trans (by
          dsimp [δ]; rw [mul_inv, ← Real.rpow_natCast, Real.rpow_neg two_pos.le]; linarith) ht.1.le)
        rcases le_or_gt 0 (τ / p - 1) with hτp | hτp
        · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
            ← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) ht_l hτp
        · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
            ← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos ht_ioc.1 ht_u hτp.le
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_pos (half_pos hb_pos), lzWeight1D_def]
      exact mul_le_mul (ENNReal.rpow_le_rpow (hrearr_ge t ht) hτ.le)
        (ENNReal.ofReal_le_ofReal (mul_le_mul hlog_p ht_p (by positivity) (by positivity)))
        zero_le zero_le
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
    rw [setLIntegral_const, Real.volume_Ioc, show δ - δ / 2 = δ / 2 by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hb_eq : b / 2 = (1 / 8 : ℝ) * (2 : ℝ) ^ (s : ℝ) := by
      dsimp [b]; rw [← Real.rpow_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Real.rpow_sub two_pos]; norm_num; ring
    have hδ_eq : δ / 2 = (1 / 16 : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) := by
      dsimp [δ]; rw [mul_inv, ← Real.rpow_natCast, Real.rpow_neg two_pos.le]; ring
    rw [hb_eq, hδ_eq, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le]; dsimp [K, T_s]
    calc (1 / 8 : ℝ) ^ τ * C_log * C_pow * (1 / 16) *
          ((2 : ℝ) ^ ((s : ℝ) * τ * (1 - 1 / p)) * ((s : ℝ) + 1) ^ (α * τ))
        = (1 / 8 : ℝ) ^ τ * C_log * C_pow * (1 / 16) *
            ((2 : ℝ) ^ ((s : ℝ) * τ + (-(s : ℝ) * (τ / p - 1) + -(s : ℝ))) *
              ((s : ℝ) + 1) ^ (α * τ)) := by congr 3; ring
      _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
  rw [eLZNorm1D_def, eLZProfileNorm1D_def]
  refine le_trans ?_ (ENNReal.rpow_le_rpow hint_ge (one_div_nonneg.2 hτ.le))
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le hTs_pos.le) (one_div_nonneg.2 hτ.le),
    Real.mul_rpow hK.le hTs_pos.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); congr 1; dsimp [T_s]
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul (by positivity),
    show (s : ℝ) * τ * (1 - 1 / p) * (1 / τ) = (s : ℝ) * (1 - 1 / p) by field_simp,
    show α * τ * (1 / τ) = α by field_simp]

/-- Exact asymptotic order of `dirichletPacket1D s` in `L_{p, α, τ}(𝕋)` for `1 < p`, `1 < τ`. -/
theorem lzNorm1D_dirichletPacket1D_asymp {p τ : ℝ} (hp : 1 < p) (hτ : 1 < τ) (α : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s : ℕ, 1 ≤ s →
      c₁ * ((2 : ℝ) ^ ((s : ℝ) * (1 - 1 / p)) * ((s : ℝ) + 1) ^ α) ≤
        lzNorm1D (dirichletPacket1D s) p α τ ∧
      lzNorm1D (dirichletPacket1D s) p α τ ≤
        c₂ * ((2 : ℝ) ^ ((s : ℝ) * (1 - 1 / p)) * ((s : ℝ) + 1) ^ α) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  obtain ⟨c₁, hc₁, hlow⟩ := eLZNorm1D_ge_of_small_interval_lower hp0 hτ0 α
  obtain ⟨C₂, hC₂, hupp⟩ :=
    eLZProfileNorm1D_min_rpow_le hp0 hτ0 (sub_pos.2 ((div_lt_one hp0).2 hp)) α
  refine ⟨c₁, hc₁, 2 * C₂, by positivity, fun s hs ↦ ?_⟩
  have he_low := hlow hs (continuous_dirichletPacket1D s) fun _ hu ↦
    le_norm_dirichletPacket1D_coe hs hu
  have he_upp : eLZNorm1D (dirichletPacket1D s) p α τ ≤
      ENNReal.ofReal ((2 * C₂) * ((2 : ℝ) ^ ((s : ℝ) * (1 - 1 / p)) * ((s : ℝ) + 1) ^ α)) := by
    rw [eLZNorm1D_def]
    have hm := eLZProfileNorm1D_mono (p := p) (α := α) hτ0.le
      (g₁ := (volume : Measure UnitAddCircle).decreasingRearrangement (‖dirichletPacket1D s ·‖ₑ))
      (g₂ := fun t ↦ ENNReal.ofReal (2 : ℝ) *
        ENNReal.ofReal (min ((2 : ℝ) ^ ((s : ℝ) * 1)) (t ^ (-1 : ℝ))))
      fun t ht ↦ by
        rw [← ENNReal.ofReal_mul zero_le_two, mul_one, Real.rpow_natCast, Real.rpow_neg_one]
        exact decreasingRearrangement_dirichletPacket1D_le hs ht.1
    rw [eLZProfileNorm1D_const_mul_ne_top hτ0 ENNReal.ofReal_ne_top] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left (hupp (θ := 1) (by linarith) le_rfl s)
      zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul zero_le_two, mul_assoc]
  have hne_top : eLZNorm1D (dirichletPacket1D s) p α τ ≠ ∞ :=
    (lt_of_le_of_lt he_upp ENNReal.ofReal_lt_top).ne
  rw [lzNorm1D_def]
  exact ⟨by have := ENNReal.toReal_mono hne_top he_low
            rwa [ENNReal.toReal_ofReal (by positivity)] at this,
         by have := ENNReal.toReal_mono ENNReal.ofReal_ne_top he_upp
            rwa [ENNReal.toReal_ofReal (by positivity)] at this⟩

/-- Exact asymptotic order of `shellPacket1D s` in `L_{p, α, τ}(𝕋)` for `1 < p`, `1 < τ`. -/
theorem lzNorm1D_shellPacket1D_asymp {p τ : ℝ} (hp : 1 < p) (hτ : 1 < τ) (α : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s : ℕ, 1 ≤ s →
      c₁ * ((2 : ℝ) ^ ((s : ℝ) * (1 - 1 / p)) * ((s : ℝ) + 1) ^ α) ≤
        lzNorm1D (shellPacket1D s) p α τ ∧
      lzNorm1D (shellPacket1D s) p α τ ≤
        c₂ * ((2 : ℝ) ^ ((s : ℝ) * (1 - 1 / p)) * ((s : ℝ) + 1) ^ α) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  obtain ⟨c₁, hc₁, hlow⟩ := eLZNorm1D_ge_of_small_interval_lower hp0 hτ0 α
  obtain ⟨C₂, hC₂, hupp⟩ :=
    eLZProfileNorm1D_min_rpow_le hp0 hτ0 (sub_pos.2 ((div_lt_one hp0).2 hp)) α
  refine ⟨c₁, hc₁, 4 * C₂, by positivity, fun s hs ↦ ?_⟩
  have he_low := hlow hs (continuous_shellPacket1D s) fun _ hu ↦
    (show (2 : ℝ) ^ ((s : ℤ) - 2) ≤ (2 : ℝ) ^ (s - 1) by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)).trans
      (le_norm_shellPacket1D_coe hs hu)
  have he_upp : eLZNorm1D (shellPacket1D s) p α τ ≤
      ENNReal.ofReal ((4 * C₂) * ((2 : ℝ) ^ ((s : ℝ) * (1 - 1 / p)) * ((s : ℝ) + 1) ^ α)) := by
    rw [eLZNorm1D_def]
    have hm := eLZProfileNorm1D_mono (p := p) (α := α) hτ0.le
      (g₁ := (volume : Measure UnitAddCircle).decreasingRearrangement (‖shellPacket1D s ·‖ₑ))
      (g₂ := fun t ↦ ENNReal.ofReal (4 : ℝ) *
        ENNReal.ofReal (min ((2 : ℝ) ^ ((s : ℝ) * 1)) (t ^ (-1 : ℝ))))
      fun t ht ↦ by
        rw [← ENNReal.ofReal_mul (by norm_num), mul_one, Real.rpow_natCast, Real.rpow_neg_one]
        exact decreasingRearrangement_shellPacket1D_le hs ht.1
    rw [eLZProfileNorm1D_const_mul_ne_top hτ0 ENNReal.ofReal_ne_top] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left (hupp (θ := 1) (by linarith) le_rfl s)
      zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have hne_top : eLZNorm1D (shellPacket1D s) p α τ ≠ ∞ :=
    (lt_of_le_of_lt he_upp ENNReal.ofReal_lt_top).ne
  rw [lzNorm1D_def]
  exact ⟨by have := ENNReal.toReal_mono hne_top he_low
            rwa [ENNReal.toReal_ofReal (by positivity)] at this,
         by have := ENNReal.toReal_mono ENNReal.ofReal_ne_top he_upp
            rwa [ENNReal.toReal_ofReal (by positivity)] at this⟩

/-- Product factorization of `eAnisotropicLZNorm (shellPacket s)` for `∀ j, 0 < τ j`. -/
theorem eAnisotropicLZNorm_shellPacket_eq_prod {m : ℕ} (s : Fin m → ℕ)
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    eAnisotropicLZNorm (shellPacket s) p α τ =
      ∏ j : Fin m, eLZNorm1D (shellPacket1D (s j)) (p j) (α j) (τ j) := by
  rw [funext (shellPacket_eq_prod s)]
  exact eAnisotropicLZNorm_prod (fun j ↦ shellPacket1D (s j)) hτ

/-- Product factorization of `anisotropicLZNorm (shellPacket s)` for `∀ j, 0 < τ j`. -/
theorem anisotropicLZNorm_shellPacket_eq_prod {m : ℕ} (s : Fin m → ℕ)
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    anisotropicLZNorm (shellPacket s) p α τ =
      ∏ j : Fin m, lzNorm1D (shellPacket1D (s j)) (p j) (α j) (τ j) := by
  rw [anisotropicLZNorm_def, eAnisotropicLZNorm_shellPacket_eq_prod s hτ, ENNReal.toReal_prod]
  rfl

/-- Exact multivariate asymptotic order of `shellPacket s` in `L*_{p̄, ᾱ, τ̄}(𝕋^m)` for
`1 < p_j, τ_j < ∞` and `∀ j, 1 ≤ s j`. -/
theorem anisotropicLZNorm_shellPacket_asymp {m : ℕ} {p τ : Fin m → ℝ}
    (hp : ∀ j, 1 < p j) (hτ : ∀ j, 1 < τ j) (α : Fin m → ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s : Fin m → ℕ, (∀ j, 1 ≤ s j) →
      c₁ * (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / p j)) * ((s j : ℝ) + 1) ^ α j) ≤
        anisotropicLZNorm (shellPacket s) p α τ ∧
      anisotropicLZNorm (shellPacket s) p α τ ≤
        c₂ * (∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 - 1 / p j)) * ((s j : ℝ) + 1) ^ α j) := by
  choose c₁ hc₁ c₂ hc₂ hbd using fun j : Fin m ↦ lzNorm1D_shellPacket1D_asymp (hp j) (hτ j) (α j)
  refine ⟨∏ j : Fin m, c₁ j, Finset.prod_pos fun j _ ↦ hc₁ j,
    ∏ j : Fin m, c₂ j, Finset.prod_pos fun j _ ↦ hc₂ j, fun s hs ↦ ?_⟩
  rw [anisotropicLZNorm_shellPacket_eq_prod s fun j ↦ zero_lt_one.trans (hτ j),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun j _ ↦ by have := hc₁ j; positivity)
      (fun j _ ↦ (hbd j (s j) (hs j)).1),
    Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun j _ ↦ (hbd j (s j) (hs j)).2)⟩

end PacketsAndAsymptotics

end Papers.arxiv_2106_07188
