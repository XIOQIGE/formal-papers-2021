/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Armstrong-Goodall, R. S. MacKay,
   "Dobrushin and Steif metrics are equal", arXiv:2104.08365, https://arxiv.org/abs/2104.08365.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Directed Kantorovich Semi-Metrics, `c`-Transforms, and Dual Reduction

This module formalizes the Appendix of J. Armstrong-Goodall and R. S. MacKay,
*Dobrushin and Steif metrics are equal* (`arXiv:2104.08365`,
`main.tex`, lines 123–173). For a real-valued cost function
`c : X × X → ℝ` satisfying the directed triangle
inequality `c (x, z) ≤ c (x, y) + c (y, z)` and vanishing diagonal `c (x, x) = 0` (requiring
neither symmetry nor non-negativity), we develop `c`-convexity, `1`-Lipschitzness with respect to
`c`, the extended-real `c`-transform, their three-way equivalence and double-transform idempotence,
and the reduction of the two-potential Kantorovich dual supremum to single-potential differences
`g = -f`.

All infima and suprema on potentially unbounded sets are formulated via `IsLUB`, `IsGLB`, and
`EReal` lattice operations (or guarded by explicit `Nonempty` and `BddAbove` / `BddBelow` proofs)
to avoid Mathlib's junk `0` defaults on `ℝ`.

## Main declarations

* `Papers.«arxiv-2104.08365».IsSemiMetricCost`: directed semi-metric predicate on `c : X × X → ℝ`,
  requiring `∀ x y z, c (x, z) ≤ c (x, y) + c (y, z)` and `∀ x, c (x, x) = 0`, together with
  closure under sums (`IsSemiMetricCost.add`), nonnegative scaling
  (`IsSemiMetricCost.const_mul`), pseudometric distances (`isSemiMetricCost_dist`), and signed
  asymmetric potential differences (`isSemiMetricCost_sub`).
* `Papers.«arxiv-2104.08365».IsCostConvex`: `c`-convexity of `ψ : X → ℝ`, defined via genuine
  `IsLUB` existence `∃ ζ : X → ℝ, ∀ x, IsLUB (Set.range fun y ↦ ζ y - c (x, y)) (ψ x)`.
* `Papers.«arxiv-2104.08365».IsCostOneLipschitz`: `1`-Lipschitzness with respect to `c`,
  `∀ x x', ψ x - ψ x' ≤ c (x', x)`.
* `Papers.«arxiv-2104.08365».costTransformEReal` and `Papers.«arxiv-2104.08365».costTransform`: the
  extended-real `c`-transform `x ↦ ⨅ y, (φ y + c (y, x))` on `X → EReal` and on coerced `X → ℝ`
  potentials.
* `Papers.«arxiv-2104.08365».isCostConvex_tfae`: equivalence of `IsCostConvex c ψ`,
  `IsCostOneLipschitz c ψ`, and `∀ x, costTransform c ψ x = (ψ x : EReal)` for any semi-metric
  `c`.
* `Papers.«arxiv-2104.08365».costTransformEReal_idem` and
  `Papers.«arxiv-2104.08365».isCostConvex_iff_forall_double_costTransform_eq`: idempotence
  `φ^{cc} = φ^c` of the `c`-transform for any semi-metric `c` and equivalence of
  `IsCostConvex c ψ` with `ψ^{cc} = ψ`.
* `Papers.«arxiv-2104.08365».exists_forall_sub_le_of_forall_add_le`: unconditional pointwise
  regularization of a dual-feasible pair `(f, g)` on a nonempty type `X` into a single potential
  `fTilde` with `f ≤ fTilde`, `g ≤ -fTilde`, and `fTilde x - fTilde y ≤ c (x, y)`.
* `Papers.«arxiv-2104.08365».dualPairValues`, `Papers.«arxiv-2104.08365».dualSingleValues`,
  `Papers.«arxiv-2104.08365».dualMeasurablePairValues`, and
  `Papers.«arxiv-2104.08365».dualMeasurableSingleValues`: dual objective value sets for integrable
  (and Borel-measurable integrable) potential pairs `(f, g)` versus single potentials `(f, -f)`.
* `Papers.«arxiv-2104.08365».sSup_dualPairValues_eq_sSup_dualSingleValues` and
  `Papers.«arxiv-2104.08365».sSup_dualPairValues_eq_sSup_dualSingleValues_of_continuous`: equality
  of the two-potential and single-potential Kantorovich dual suprema (and their Borel-measurable
  variants) for bounded-above semi-metrics with upper-semicontinuous target sections.

## Source correspondence

* `main.tex`, line 128 (semi-metric definition):
  `IsSemiMetricCost`, `IsSemiMetricCost.neg_swap_le`,
  `IsSemiMetricCost.bddBelow_range_of_bddAbove_range`.
* `main.tex`, lines 129–131 (`c`-convexity, `1`-Lipschitzness, and
  `c`-transform): `IsCostConvex`, `isCostConvex_iff_ereal_iSup`, `IsCostOneLipschitz`,
  `IsCostOneLipschitz.neg_le_sub`, `costTransformEReal`, `costTransform`,
  `forall_costTransform_eq_coe_iff_isGLB`.
* `main.tex`, lines 134–151 (Proposition 1):
  `isCostConvex_tfae`, `isCostConvex_iff_isCostOneLipschitz`,
  `isCostOneLipschitz_iff_forall_costTransform_eq`, `isCostConvex_iff_forall_costTransform_eq`.
* `main.tex`, line 158 (double-transform characterization citing
  Villani, *Optimal Transport*, Proposition 5.8):
  `costTransformEReal_idem`, `isCostConvex_iff_forall_double_costTransform_eq`.
* `main.tex`, lines 162–169 (Proposition 2):
  `exists_forall_sub_le_of_forall_add_le`, `sSup_dualPairValues_eq_sSup_dualSingleValues`,
  `sSup_dualPairValues_eq_sSup_dualSingleValues_of_continuous`,
  `sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues`,
  `sSup_dualPairValues_eq_sSup_dualMeasurablePairValues`.

## Formalization notes

* **Proposition 2 (`main.tex`, line 162)** states for arbitrary
  Borel probability measures `μ, ν` and an arbitrary semi-metric `c` on `X` that the supremum of
  `μ(f) + ν(g)` over pairs `f, g : X → ℝ` satisfying `f(x) + g(y) ≤ c(x, y)` equals the supremum
  over `g = -f`, arguing in lines 164–168 that replacing `g` by `(-f)^c` and `f` by `(-g)^c`
  preserves admissibility and does not decrease the integrals. On infinite spaces without
  boundedness above and upper semicontinuity / measurability hypotheses on `c`:
  1. When `c` is unbounded above, `dualPairValues c μ ν` can be unbounded above (or fail to admit
     integrable single-potential dominators when one marginal has heavier tails than the other),
     causing real `sSup` junk-value collapse or failure of `L¹(μ) ∩ L¹(ν)` integrability.
  2. When sections `y ↦ c(x, y)` are not Borel measurable / upper semicontinuous, the pointwise
     infimum `h(y) = inf_x (c(x, y) - f(x))` need not be Borel measurable or integrable, even when
     `f` and `g` are constant.
  Compiling counterexamples (under standard Lean axioms) refuting the unguarded statement are
  formalized in `Papers/arxiv-2104.08365/Counterexamples.lean` and documented in
  `README.md#formalization-notes`. Here we separate the unconditional pointwise domination
  theorem (`exists_forall_sub_le_of_forall_add_le`) from the sharp repaired measure-theoretic
  supremum equality under `BddAbove (Set.range c)` and
  `∀ x, UpperSemicontinuous fun y ↦ c (x, y)` (satisfied automatically in the paper's intended
  setting `c_e = ∑_s e_s d_s` on bounded-diameter Polish product spaces, where `c_e` is bounded
  and continuous).
-/

public section

namespace Papers.arxiv_2104_08365

/-! ### Directed Kantorovich semi-metrics -/

section SemiMetric

variable {X : Type*}

/-- A real-valued cost `c : X × X → ℝ` is a directed Kantorovich semi-metric if it satisfies the
directed triangle inequality `c (x, z) ≤ c (x, y) + c (y, z)` for all `x, y, z : X` and vanishes on
the diagonal `c (x, x) = 0`. Neither symmetry nor non-negativity is required. -/
def IsSemiMetricCost (c : X × X → ℝ) : Prop :=
  (∀ x y z, c (x, z) ≤ c (x, y) + c (y, z)) ∧ ∀ x, c (x, x) = 0

/-- Definitional unfolding of `IsSemiMetricCost`. -/
theorem isSemiMetricCost_def (c : X × X → ℝ) :
    IsSemiMetricCost c = ((∀ x y z, c (x, z) ≤ c (x, y) + c (y, z)) ∧ ∀ x, c (x, x) = 0) := by
  rfl

@[simp, grind =]
theorem isSemiMetricCost_iff {c : X × X → ℝ} :
    IsSemiMetricCost c ↔ (∀ x y z, c (x, z) ≤ c (x, y) + c (y, z)) ∧ ∀ x, c (x, x) = 0 :=
  Iff.rfl

/-- Directed triangle inequality `c (x, z) ≤ c (x, y) + c (y, z)` for a semi-metric cost. -/
theorem IsSemiMetricCost.triangle {c : X × X → ℝ} (hc : IsSemiMetricCost c) (x y z : X) :
    c (x, z) ≤ c (x, y) + c (y, z) :=
  hc.1 x y z

/-- Diagonal vanishing `c (x, x) = 0` for a semi-metric cost. -/
theorem IsSemiMetricCost.self_eq_zero {c : X × X → ℝ} (hc : IsSemiMetricCost c) (x : X) :
    c (x, x) = 0 :=
  hc.2 x

/-- For any semi-metric cost `c`, `0 = c (x, x) ≤ c (x, y) + c (y, x)` yields the lower bound
`-c (y, x) ≤ c (x, y)`. -/
theorem IsSemiMetricCost.neg_swap_le {c : X × X → ℝ} (hc : IsSemiMetricCost c) (x y : X) :
    -c (y, x) ≤ c (x, y) := by
  have h := hc.triangle x y x
  rw [hc.self_eq_zero] at h
  linarith

/-- Any semi-metric cost whose range is bounded above automatically has range bounded below: if
`c ≤ M` everywhere, then `-M ≤ -c (y, x) ≤ c (x, y)` everywhere. -/
theorem IsSemiMetricCost.bddBelow_range_of_bddAbove_range {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c)) :
    BddBelow (Set.range c) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨-M, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hyx : c (y, x) ≤ M := hM ⟨(y, x), rfl⟩
  linarith [hc.neg_swap_le x y]

/-- Pointwise sum of two directed semi-metric costs is a directed semi-metric cost. -/
theorem IsSemiMetricCost.add {c₁ c₂ : X × X → ℝ} (hc₁ : IsSemiMetricCost c₁)
    (hc₂ : IsSemiMetricCost c₂) :
    IsSemiMetricCost (fun p ↦ c₁ p + c₂ p) :=
  ⟨fun x y z ↦ by linarith [hc₁.triangle x y z, hc₂.triangle x y z],
    fun x ↦ by simp [hc₁.self_eq_zero x, hc₂.self_eq_zero x]⟩

/-- Nonnegative scalar multiple of a directed semi-metric cost is a directed semi-metric cost. -/
theorem IsSemiMetricCost.const_mul {c : X × X → ℝ} (hc : IsSemiMetricCost c) {a : ℝ}
    (ha : 0 ≤ a) :
    IsSemiMetricCost (fun p ↦ a * c p) :=
  ⟨fun x y z ↦ by
      calc
        a * c (x, z) ≤ a * (c (x, y) + c (y, z)) :=
          mul_le_mul_of_nonneg_left (hc.triangle x y z) ha
        _ = a * c (x, y) + a * c (y, z) := mul_add a _ _,
    fun x ↦ by simp [hc.self_eq_zero x]⟩

/-- For any function `u : X → ℝ`, the directed potential difference `(x, y) ↦ u y - u x` is a
directed semi-metric cost (generally asymmetric and taking negative values whenever `u` is
nonconstant). -/
theorem isSemiMetricCost_sub (u : X → ℝ) :
    IsSemiMetricCost (fun p : X × X ↦ u p.2 - u p.1) :=
  ⟨fun x y z ↦ by linarith, fun x ↦ sub_self (u x)⟩

/-- The distance function `(x, y) ↦ dist x y` on any pseudometric space is a semi-metric cost. -/
theorem isSemiMetricCost_dist [PseudoMetricSpace X] :
    IsSemiMetricCost (fun p : X × X ↦ dist p.1 p.2) :=
  ⟨dist_triangle, dist_self⟩

end SemiMetric

/-! ### `c`-convexity, `1`-Lipschitzness, and `c`-transforms -/

section CostTransform

variable {X : Type*}

private lemma isLUB_range_iff_ereal_iSup_eq [Nonempty X] (f : X → ℝ) (r : ℝ) :
    IsLUB (Set.range f) r ↔ (⨆ y : X, (f y : EReal)) = (r : EReal) := by
  constructor
  · intro hlub
    refine le_antisymm (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hlub.1 ⟨y, rfl⟩)) ?_
    obtain ⟨x₀⟩ := ‹Nonempty X›
    set s : EReal := ⨆ y : X, (f y : EReal)
    have hs_bot : s ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot (f x₀)) (le_iSup (fun y : X ↦ (f y : EReal)) x₀)
    have hs_top : s ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top r)
        (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hlub.1 ⟨y, rfl⟩))
    lift s to ℝ using ⟨hs_top, hs_bot⟩ with b hb
    refine EReal.coe_le_coe_iff.mpr (hlub.2 ?_)
    rintro _ ⟨y, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hb ▸ le_iSup (fun z : X ↦ (f z : EReal)) y)
  · intro hs
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hs ▸ le_iSup (fun z : X ↦ (f z : EReal)) y)
    · intro b hb
      refine EReal.coe_le_coe_iff.mp ?_
      rw [← hs]
      exact iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hb ⟨y, rfl⟩)

private lemma isGLB_range_iff_ereal_iInf_eq [Nonempty X] (f : X → ℝ) (r : ℝ) :
    IsGLB (Set.range f) r ↔ (⨅ y : X, (f y : EReal)) = (r : EReal) := by
  constructor
  · intro hglb
    refine le_antisymm ?_ (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (hglb.1 ⟨y, rfl⟩))
    obtain ⟨x₀⟩ := ‹Nonempty X›
    set s : EReal := ⨅ y : X, (f y : EReal)
    have hs_top : s ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top (f x₀)) (iInf_le (fun y : X ↦ (f y : EReal)) x₀)
    have hs_bot : s ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot r)
        (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (hglb.1 ⟨y, rfl⟩))
    lift s to ℝ using ⟨hs_top, hs_bot⟩ with b hb
    refine EReal.coe_le_coe_iff.mpr (hglb.2 ?_)
    rintro _ ⟨y, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hb ▸ iInf_le (fun z : X ↦ (f z : EReal)) y)
  · intro hs
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hs ▸ iInf_le (fun z : X ↦ (f z : EReal)) y)
    · intro b hb
      refine EReal.coe_le_coe_iff.mp ?_
      rw [← hs]
      exact le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (hb ⟨y, rfl⟩)

/-- A real-valued function `ψ : X → ℝ` is `c`-convex if there exists `ζ : X → ℝ` such that `ψ x` is
the genuine least upper bound of `{ζ y - c (x, y) | y : X}` for every `x : X`. -/
def IsCostConvex (c : X × X → ℝ) (ψ : X → ℝ) : Prop :=
  ∃ ζ : X → ℝ, ∀ x : X, IsLUB (Set.range fun y ↦ ζ y - c (x, y)) (ψ x)

/-- Definitional unfolding of `IsCostConvex`. -/
theorem isCostConvex_def (c : X × X → ℝ) (ψ : X → ℝ) :
    IsCostConvex c ψ = (∃ ζ : X → ℝ, ∀ x : X, IsLUB (Set.range fun y ↦ ζ y - c (x, y)) (ψ x)) := by
  rfl

@[simp, grind =]
theorem isCostConvex_iff {c : X × X → ℝ} {ψ : X → ℝ} :
    IsCostConvex c ψ ↔ ∃ ζ : X → ℝ, ∀ x : X, IsLUB (Set.range fun y ↦ ζ y - c (x, y)) (ψ x) :=
  Iff.rfl

/-- Characterization of `IsCostConvex c ψ` via extended-real suprema
`(⨆ y, ((ζ y - c (x, y) : ℝ) : EReal)) = (ψ x : EReal)`, valid unconditionally (including when `X`
is empty). -/
theorem isCostConvex_iff_ereal_iSup {c : X × X → ℝ} {ψ : X → ℝ} :
    IsCostConvex c ψ ↔
      ∃ ζ : X → ℝ, ∀ x : X, (⨆ y : X, ((ζ y - c (x, y) : ℝ) : EReal)) = (ψ x : EReal) :=
  exists_congr fun ζ ↦ forall_congr' fun x ↦ by
    have : Nonempty X := ⟨x⟩
    exact isLUB_range_iff_ereal_iSup_eq (fun y ↦ ζ y - c (x, y)) (ψ x)

/-- A function `ψ : X → ℝ` is `1`-Lipschitz with respect to `c : X × X → ℝ` if
`ψ x - ψ x' ≤ c (x', x)` for all `x, x' : X`. -/
def IsCostOneLipschitz (c : X × X → ℝ) (ψ : X → ℝ) : Prop :=
  ∀ x x' : X, ψ x - ψ x' ≤ c (x', x)

/-- Definitional unfolding of `IsCostOneLipschitz`. -/
theorem isCostOneLipschitz_def (c : X × X → ℝ) (ψ : X → ℝ) :
    IsCostOneLipschitz c ψ = (∀ x x' : X, ψ x - ψ x' ≤ c (x', x)) := by
  rfl

@[simp, grind =]
theorem isCostOneLipschitz_iff {c : X × X → ℝ} {ψ : X → ℝ} :
    IsCostOneLipschitz c ψ ↔ ∀ x x' : X, ψ x - ψ x' ≤ c (x', x) :=
  Iff.rfl

/-- Upper difference bound `ψ x - ψ x' ≤ c (x', x)` for a `c`-`1`-Lipschitz function. -/
theorem IsCostOneLipschitz.sub_le {c : X × X → ℝ} {ψ : X → ℝ}
    (hψ : IsCostOneLipschitz c ψ) (x x' : X) :
    ψ x - ψ x' ≤ c (x', x) :=
  hψ x x'

/-- Reversing the roles of `x` and `x'` in `IsCostOneLipschitz c ψ` yields the lower difference
bound `-c (x, x') ≤ ψ x - ψ x'`. -/
theorem IsCostOneLipschitz.neg_le_sub {c : X × X → ℝ} {ψ : X → ℝ}
    (hψ : IsCostOneLipschitz c ψ) (x x' : X) :
    -c (x, x') ≤ ψ x - ψ x' := by
  linarith [hψ.sub_le x' x]

/-- A negated potential `-f` is `1`-Lipschitz with respect to `c` if and only if
`f x - f y ≤ c (x, y)` for all `x, y : X`. -/
@[grind =]
theorem isCostOneLipschitz_neg_iff {c : X × X → ℝ} {f : X → ℝ} :
    IsCostOneLipschitz c (-f) ↔ ∀ x y : X, f x - f y ≤ c (x, y) := by
  simp only [isCostOneLipschitz_iff, Pi.neg_apply, neg_sub_neg]
  exact ⟨fun h x y ↦ h y x, fun h x x' ↦ h x' x⟩

/-- The extended-real `c`-transform `φ^c (x) = ⨅ y, (φ y + c (y, x))` of an extended-real function
`φ : X → EReal`. -/
noncomputable def costTransformEReal (c : X × X → ℝ) (φ : X → EReal) (x : X) : EReal :=
  ⨅ y : X, (φ y + (c (y, x) : EReal))

/-- The extended-real `c`-transform `ψ^c (x) = ⨅ y, (ψ y + c (y, x))` of a real-valued function
`ψ : X → ℝ`, valued in `EReal` so unbounded infima evaluate to `⊥` rather than junk `0`. -/
noncomputable def costTransform (c : X × X → ℝ) (ψ : X → ℝ) (x : X) : EReal :=
  costTransformEReal c (fun y ↦ (ψ y : EReal)) x

/-- Definitional unfolding of `costTransformEReal`. -/
theorem costTransformEReal_def (c : X × X → ℝ) (φ : X → EReal) :
    costTransformEReal c φ = fun x ↦ ⨅ y : X, (φ y + (c (y, x) : EReal)) := by
  rfl

/-- Definitional unfolding of `costTransform`. -/
theorem costTransform_def (c : X × X → ℝ) (ψ : X → ℝ) :
    costTransform c ψ = fun x ↦ costTransformEReal c (fun y ↦ (ψ y : EReal)) x := by
  rfl

@[simp, grind =]
theorem costTransformEReal_apply (c : X × X → ℝ) (φ : X → EReal) (x : X) :
    costTransformEReal c φ x = ⨅ y : X, (φ y + (c (y, x) : EReal)) := by
  rfl

@[simp, grind =]
theorem costTransform_apply (c : X × X → ℝ) (ψ : X → ℝ) (x : X) :
    costTransform c ψ x = ⨅ y : X, ((ψ y : EReal) + (c (y, x) : EReal)) := by
  rfl

/-- Fixed-point equality `∀ x, costTransform c ψ x = (ψ x : EReal)` holds if and only if `ψ x` is
the genuine greatest lower bound of `{ψ y + c (y, x) | y : X}` for every `x : X`. -/
theorem forall_costTransform_eq_coe_iff_isGLB {c : X × X → ℝ} {ψ : X → ℝ} :
    (∀ x, costTransform c ψ x = (ψ x : EReal)) ↔
      ∀ x, IsGLB (Set.range fun y ↦ ψ y + c (y, x)) (ψ x) :=
  forall_congr' fun x ↦ by
    have : Nonempty X := ⟨x⟩
    simpa only [costTransform_apply, ← EReal.coe_add] using
      (isGLB_range_iff_ereal_iInf_eq (fun y ↦ ψ y + c (y, x)) (ψ x)).symm

/-! ### Equivalences for `c`-convexity and double-transform idempotence -/

/-- For a semi-metric cost `c`, `ψ : X → ℝ` is `c`-convex if and only if `ψ` is `1`-Lipschitz with
respect to `c`. -/
theorem isCostConvex_iff_isCostOneLipschitz {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (ψ : X → ℝ) : IsCostConvex c ψ ↔ IsCostOneLipschitz c ψ := by
  constructor
  · rintro ⟨ζ, hζ⟩ x x'
    have hle : ψ x ≤ ψ x' + c (x', x) := by
      refine (hζ x).2 ?_
      rintro _ ⟨y, rfl⟩
      have hy : ζ y - c (x', y) ≤ ψ x' := (hζ x').1 ⟨y, rfl⟩
      linarith [hc.triangle x' x y]
    linarith
  · intro hlip
    refine ⟨ψ, fun x ↦ ⟨?_, ?_⟩⟩
    · rintro _ ⟨y, rfl⟩
      linarith [hlip.sub_le y x]
    · intro b hb
      have hx : ψ x - c (x, x) ≤ b := hb ⟨x, rfl⟩
      rw [hc.self_eq_zero x, sub_zero] at hx
      exact hx

/-- For a semi-metric cost `c`, `ψ : X → ℝ` is `1`-Lipschitz with respect to `c` if and only if it
is fixed by its `c`-transform (`ψ^c = ψ`). -/
theorem isCostOneLipschitz_iff_forall_costTransform_eq {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (ψ : X → ℝ) : IsCostOneLipschitz c ψ ↔ ∀ x, costTransform c ψ x = (ψ x : EReal) := by
  rw [forall_costTransform_eq_coe_iff_isGLB]
  constructor
  · intro hlip x
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      linarith [hlip.sub_le x y]
    · intro b hb
      have hx : b ≤ ψ x + c (x, x) := hb ⟨x, rfl⟩
      rw [hc.self_eq_zero x, add_zero] at hx
      exact hx
  · intro hglb x x'
    have hle : ψ x - c (x', x) ≤ ψ x' := by
      refine (hglb x').2 ?_
      rintro _ ⟨y, rfl⟩
      have hy : ψ x ≤ ψ y + c (y, x) := (hglb x).1 ⟨y, rfl⟩
      linarith [hc.triangle y x' x]
    linarith

/-- For a semi-metric cost `c`, `ψ : X → ℝ` is `c`-convex if and only if it is fixed by its
`c`-transform (`ψ^c = ψ`). -/
theorem isCostConvex_iff_forall_costTransform_eq {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (ψ : X → ℝ) : IsCostConvex c ψ ↔ ∀ x, costTransform c ψ x = (ψ x : EReal) :=
  (isCostConvex_iff_isCostOneLipschitz hc ψ).trans
    (isCostOneLipschitz_iff_forall_costTransform_eq hc ψ)

/-- For a semi-metric cost `c` on `X` and `ψ : X → ℝ`, the following are equivalent:
1. `ψ` is `c`-convex (`IsCostConvex c ψ`);
2. `ψ` is `1`-Lipschitz with respect to `c` (`IsCostOneLipschitz c ψ`);
3. `ψ` equals its `c`-transform (`∀ x, costTransform c ψ x = (ψ x : EReal)`). -/
theorem isCostConvex_tfae {c : X × X → ℝ} (hc : IsSemiMetricCost c) (ψ : X → ℝ) :
    List.TFAE [IsCostConvex c ψ, IsCostOneLipschitz c ψ,
      ∀ x, costTransform c ψ x = (ψ x : EReal)] := by
  tfae_have 1 ↔ 2 := isCostConvex_iff_isCostOneLipschitz hc ψ
  tfae_have 2 ↔ 3 := isCostOneLipschitz_iff_forall_costTransform_eq hc ψ
  tfae_finish

/-- For a semi-metric cost `c`, the extended-real `c`-transform `costTransformEReal c` is
idempotent on arbitrary extended-real functions `φ : X → EReal` (allowing `⊥` and `⊤` values). -/
theorem costTransformEReal_idem {c : X × X → ℝ} (hc : IsSemiMetricCost c) (φ : X → EReal) :
    costTransformEReal c (costTransformEReal c φ) = costTransformEReal c φ := by
  ext x
  simp only [costTransformEReal_apply]
  refine le_antisymm ?_ ?_
  · refine (iInf_le (fun y ↦ (⨅ z, (φ z + (c (z, y) : EReal))) + (c (y, x) : EReal)) x).trans ?_
    rw [hc.self_eq_zero x, EReal.coe_zero, add_zero]
  · refine le_iInf fun y ↦ ?_
    rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    refine le_iInf fun z ↦ ?_
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      add_assoc, ← EReal.coe_add]
    exact (iInf_le (fun w ↦ φ w + (c (w, x) : EReal)) z).trans
      (add_le_add_right (EReal.coe_le_coe_iff.mpr (hc.triangle z y x)) (φ z))

/-- For a semi-metric cost `c`, `ψ : X → ℝ` is `c`-convex if and only if its double `c`-transform
equals `ψ` (`∀ x, costTransformEReal c (costTransform c ψ) x = (ψ x : EReal)`). -/
theorem isCostConvex_iff_forall_double_costTransform_eq {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (ψ : X → ℝ) :
    IsCostConvex c ψ ↔ ∀ x, costTransformEReal c (costTransform c ψ) x = (ψ x : EReal) := by
  rw [costTransform_def, costTransformEReal_idem hc]
  exact isCostConvex_iff_forall_costTransform_eq hc ψ

end CostTransform

/-! ### Pointwise potential domination and Kantorovich dual reduction -/

section PointwiseDomination

/-- On a nonempty type `X` equipped with a semi-metric cost `c`, every dual-feasible pair
`f, g : X → ℝ` satisfying `∀ x y, f x + g y ≤ c (x, y)` is dominated by the single real potential
`fTilde x = -⨅ z, (c (z, x) - f z)`, which satisfies `f ≤ fTilde`, `g ≤ -fTilde`, and
`∀ x y, fTilde x - fTilde y ≤ c (x, y)` (equivalently `IsCostOneLipschitz c (-fTilde)`). -/
theorem exists_forall_sub_le_of_forall_add_le {X : Type*} [Nonempty X] {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) {f g : X → ℝ} (hfg : ∀ x y, f x + g y ≤ c (x, y)) :
    ∃ fTilde : X → ℝ,
      (∀ x, f x ≤ fTilde x) ∧ (∀ y, g y ≤ -fTilde y) ∧ ∀ x y, fTilde x - fTilde y ≤ c (x, y) := by
  have hbdd : ∀ u : X, BddBelow (Set.range fun z ↦ c (z, u) - f z) := fun u ↦
    ⟨g u, by rintro _ ⟨z, rfl⟩; linarith [hfg z u]⟩
  let h : X → ℝ := fun u ↦ ⨅ z : X, (c (z, u) - f z)
  refine ⟨fun u ↦ -h u, fun x ↦ ?_, fun y ↦ ?_, fun x y ↦ ?_⟩
  · have hx : h x ≤ c (x, x) - f x := ciInf_le (hbdd x) x
    rw [hc.self_eq_zero x, zero_sub] at hx
    linarith
  · rw [neg_neg]
    exact le_ciInf fun z ↦ by linarith [hfg z y]
  · have hle : h y - c (x, y) ≤ h x :=
      le_ciInf fun z ↦ by
        have hzy : h y ≤ c (z, y) - f z := ciInf_le (hbdd y) z
        linarith [hc.triangle z x y]
    linarith

end PointwiseDomination

section DualValues

variable {X : Type*} [MeasurableSpace X]

/-- Objective values `∫ f dμ + ∫ g dν` achieved by integrable dual-feasible function pairs
`f, g : X → ℝ` satisfying `∀ x y, f x + g y ≤ c (x, y)` everywhere. -/
def dualPairValues (c : X × X → ℝ) (μ ν : MeasureTheory.ProbabilityMeasure X) : Set ℝ :=
  {r : ℝ | ∃ f g : X → ℝ, MeasureTheory.Integrable f μ.toMeasure ∧
    MeasureTheory.Integrable g ν.toMeasure ∧ (∀ x y, f x + g y ≤ c (x, y)) ∧
    (∫ x, f x ∂μ.toMeasure + ∫ y, g y ∂ν.toMeasure) = r}

/-- Definitional unfolding of `dualPairValues`. -/
theorem dualPairValues_def (c : X × X → ℝ) (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualPairValues c μ ν =
      {r : ℝ | ∃ f g : X → ℝ, MeasureTheory.Integrable f μ.toMeasure ∧
        MeasureTheory.Integrable g ν.toMeasure ∧ (∀ x y, f x + g y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure + ∫ y, g y ∂ν.toMeasure) = r} := by
  rfl

@[simp, grind =]
theorem mem_dualPairValues_iff {c : X × X → ℝ} {μ ν : MeasureTheory.ProbabilityMeasure X}
    {r : ℝ} :
    r ∈ dualPairValues c μ ν ↔
      ∃ f g : X → ℝ, MeasureTheory.Integrable f μ.toMeasure ∧
        MeasureTheory.Integrable g ν.toMeasure ∧ (∀ x y, f x + g y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure + ∫ y, g y ∂ν.toMeasure) = r :=
  Iff.rfl

/-- Objective values `∫ f dμ - ∫ f dν` achieved by single potentials `f : X → ℝ` integrable with
respect to both `μ` and `ν` and satisfying `∀ x y, f x - f y ≤ c (x, y)` everywhere. -/
def dualSingleValues (c : X × X → ℝ) (μ ν : MeasureTheory.ProbabilityMeasure X) : Set ℝ :=
  {r : ℝ | ∃ f : X → ℝ, MeasureTheory.Integrable f μ.toMeasure ∧
    MeasureTheory.Integrable f ν.toMeasure ∧ (∀ x y, f x - f y ≤ c (x, y)) ∧
    (∫ x, f x ∂μ.toMeasure - ∫ y, f y ∂ν.toMeasure) = r}

/-- Definitional unfolding of `dualSingleValues`. -/
theorem dualSingleValues_def (c : X × X → ℝ) (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualSingleValues c μ ν =
      {r : ℝ | ∃ f : X → ℝ, MeasureTheory.Integrable f μ.toMeasure ∧
        MeasureTheory.Integrable f ν.toMeasure ∧ (∀ x y, f x - f y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure - ∫ y, f y ∂ν.toMeasure) = r} := by
  rfl

@[simp, grind =]
theorem mem_dualSingleValues_iff {c : X × X → ℝ} {μ ν : MeasureTheory.ProbabilityMeasure X}
    {r : ℝ} :
    r ∈ dualSingleValues c μ ν ↔
      ∃ f : X → ℝ, MeasureTheory.Integrable f μ.toMeasure ∧
        MeasureTheory.Integrable f ν.toMeasure ∧ (∀ x y, f x - f y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure - ∫ y, f y ∂ν.toMeasure) = r :=
  Iff.rfl

/-- Objective values `∫ f dμ + ∫ g dν` achieved by Borel-measurable integrable dual-feasible
function pairs `f, g : X → ℝ` satisfying `∀ x y, f x + g y ≤ c (x, y)` everywhere. -/
def dualMeasurablePairValues (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) : Set ℝ :=
  {r : ℝ | ∃ f g : X → ℝ, Measurable f ∧ Measurable g ∧
    MeasureTheory.Integrable f μ.toMeasure ∧ MeasureTheory.Integrable g ν.toMeasure ∧
    (∀ x y, f x + g y ≤ c (x, y)) ∧
    (∫ x, f x ∂μ.toMeasure + ∫ y, g y ∂ν.toMeasure) = r}

/-- Definitional unfolding of `dualMeasurablePairValues`. -/
theorem dualMeasurablePairValues_def (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualMeasurablePairValues c μ ν =
      {r : ℝ | ∃ f g : X → ℝ, Measurable f ∧ Measurable g ∧
        MeasureTheory.Integrable f μ.toMeasure ∧ MeasureTheory.Integrable g ν.toMeasure ∧
        (∀ x y, f x + g y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure + ∫ y, g y ∂ν.toMeasure) = r} := by
  rfl

@[simp, grind =]
theorem mem_dualMeasurablePairValues_iff {c : X × X → ℝ}
    {μ ν : MeasureTheory.ProbabilityMeasure X} {r : ℝ} :
    r ∈ dualMeasurablePairValues c μ ν ↔
      ∃ f g : X → ℝ, Measurable f ∧ Measurable g ∧
        MeasureTheory.Integrable f μ.toMeasure ∧ MeasureTheory.Integrable g ν.toMeasure ∧
        (∀ x y, f x + g y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure + ∫ y, g y ∂ν.toMeasure) = r :=
  Iff.rfl

/-- Objective values `∫ f dμ - ∫ f dν` achieved by Borel-measurable single potentials `f : X → ℝ`
integrable with respect to both `μ` and `ν` and satisfying `∀ x y, f x - f y ≤ c (x, y)`. -/
def dualMeasurableSingleValues (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) : Set ℝ :=
  {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ MeasureTheory.Integrable f μ.toMeasure ∧
    MeasureTheory.Integrable f ν.toMeasure ∧ (∀ x y, f x - f y ≤ c (x, y)) ∧
    (∫ x, f x ∂μ.toMeasure - ∫ y, f y ∂ν.toMeasure) = r}

/-- Definitional unfolding of `dualMeasurableSingleValues`. -/
theorem dualMeasurableSingleValues_def (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualMeasurableSingleValues c μ ν =
      {r : ℝ | ∃ f : X → ℝ, Measurable f ∧ MeasureTheory.Integrable f μ.toMeasure ∧
        MeasureTheory.Integrable f ν.toMeasure ∧ (∀ x y, f x - f y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure - ∫ y, f y ∂ν.toMeasure) = r} := by
  rfl

@[simp, grind =]
theorem mem_dualMeasurableSingleValues_iff {c : X × X → ℝ}
    {μ ν : MeasureTheory.ProbabilityMeasure X} {r : ℝ} :
    r ∈ dualMeasurableSingleValues c μ ν ↔
      ∃ f : X → ℝ, Measurable f ∧ MeasureTheory.Integrable f μ.toMeasure ∧
        MeasureTheory.Integrable f ν.toMeasure ∧ (∀ x y, f x - f y ≤ c (x, y)) ∧
        (∫ x, f x ∂μ.toMeasure - ∫ y, f y ∂ν.toMeasure) = r :=
  Iff.rfl

/-- Every single-potential dual value arises from the dual pair `(f, -f)`. -/
theorem dualSingleValues_subset_dualPairValues (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualSingleValues c μ ν ⊆ dualPairValues c μ ν := by
  rintro _ ⟨f, hfμ, hfν, hfc, rfl⟩
  refine ⟨f, -f, hfμ, hfν.neg, fun x y ↦ by simpa [sub_eq_add_neg] using hfc x y, ?_⟩
  simp [MeasureTheory.integral_neg, sub_eq_add_neg]

/-- Every Borel-measurable dual pair value belongs to `dualPairValues`. -/
theorem dualMeasurablePairValues_subset_dualPairValues (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualMeasurablePairValues c μ ν ⊆ dualPairValues c μ ν := by
  rintro _ ⟨f, g, -, -, hfμ, hgν, hfg, rfl⟩
  exact ⟨f, g, hfμ, hgν, hfg, rfl⟩

/-- Every Borel-measurable single-potential dual value belongs to `dualSingleValues`. -/
theorem dualMeasurableSingleValues_subset_dualSingleValues (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualMeasurableSingleValues c μ ν ⊆ dualSingleValues c μ ν := by
  rintro _ ⟨f, -, hfμ, hfν, hfc, rfl⟩
  exact ⟨f, hfμ, hfν, hfc, rfl⟩

/-- Every Borel-measurable single-potential dual value arises from the measurable pair `(f, -f)`. -/
theorem dualMeasurableSingleValues_subset_dualMeasurablePairValues (c : X × X → ℝ)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    dualMeasurableSingleValues c μ ν ⊆ dualMeasurablePairValues c μ ν := by
  rintro _ ⟨f, hf, hfμ, hfν, hfc, rfl⟩
  refine ⟨f, -f, hf, hf.neg, hfμ, hfν.neg, fun x y ↦ by simpa [sub_eq_add_neg] using hfc x y, ?_⟩
  simp [MeasureTheory.integral_neg, sub_eq_add_neg]

/-- When `c` is bounded above, `dualPairValues c μ ν` is bounded above. -/
theorem bddAbove_dualPairValues {c : X × X → ℝ} (hbdd : BddAbove (Set.range c))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    BddAbove (dualPairValues c μ ν) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨f, g, hfμ, hgν, hfg, rfl⟩
  have hgy : ∀ y : X, (∫ x, f x ∂μ.toMeasure) ≤ M - g y := fun y ↦ by
    have hle : ∀ x : X, f x ≤ M - g y := fun x ↦ by
      have hcxy : c (x, y) ≤ M := hM ⟨(x, y), rfl⟩
      linarith [hfg x y]
    calc
      ∫ x, f x ∂μ.toMeasure ≤ ∫ _, M - g y ∂μ.toMeasure :=
        MeasureTheory.integral_mono hfμ (MeasureTheory.integrable_const _) hle
      _ = M - g y := by simp
  have hg_le : ∀ y : X, g y ≤ M - ∫ x, f x ∂μ.toMeasure := fun y ↦ by linarith [hgy y]
  have hint_g : ∫ y, g y ∂ν.toMeasure ≤ M - ∫ x, f x ∂μ.toMeasure := by
    calc
      ∫ y, g y ∂ν.toMeasure ≤ ∫ _, M - ∫ x, f x ∂μ.toMeasure ∂ν.toMeasure :=
        MeasureTheory.integral_mono hgν (MeasureTheory.integrable_const _) hg_le
      _ = M - ∫ x, f x ∂μ.toMeasure := by simp
  linarith

/-- When `c` is bounded above, `dualSingleValues c μ ν` is bounded above. -/
theorem bddAbove_dualSingleValues {c : X × X → ℝ} (hbdd : BddAbove (Set.range c))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    BddAbove (dualSingleValues c μ ν) :=
  (bddAbove_dualPairValues hbdd μ ν).mono (dualSingleValues_subset_dualPairValues c μ ν)

/-- When `c` is bounded above, `dualMeasurablePairValues c μ ν` is bounded above. -/
theorem bddAbove_dualMeasurablePairValues {c : X × X → ℝ} (hbdd : BddAbove (Set.range c))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    BddAbove (dualMeasurablePairValues c μ ν) :=
  (bddAbove_dualPairValues hbdd μ ν).mono (dualMeasurablePairValues_subset_dualPairValues c μ ν)

/-- When `c` is bounded above, `dualMeasurableSingleValues c μ ν` is bounded above. -/
theorem bddAbove_dualMeasurableSingleValues {c : X × X → ℝ} (hbdd : BddAbove (Set.range c))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    BddAbove (dualMeasurableSingleValues c μ ν) :=
  (bddAbove_dualPairValues hbdd μ ν).mono
    ((dualMeasurableSingleValues_subset_dualSingleValues c μ ν).trans
      (dualSingleValues_subset_dualPairValues c μ ν))

/-- For any bounded-above semi-metric `c`, `dualMeasurablePairValues c μ ν` is nonempty (witnessed
by constant potentials `(0, -M)` where `c ≤ M`). -/
theorem dualMeasurablePairValues_nonempty {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (hbdd : BddAbove (Set.range c)) (μ ν : MeasureTheory.ProbabilityMeasure X) :
    (dualMeasurablePairValues c μ ν).Nonempty := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨_, 0, fun _ ↦ -M, measurable_const, measurable_const,
    MeasureTheory.integrable_zero _ _ _, MeasureTheory.integrable_const _, fun x y ↦ ?_, rfl⟩
  have hyx : c (y, x) ≤ M := hM ⟨(y, x), rfl⟩
  simp only [Pi.zero_apply, zero_add]
  linarith [hc.neg_swap_le x y]

/-- For any bounded-above semi-metric `c`, `dualPairValues c μ ν` is nonempty. -/
theorem dualPairValues_nonempty {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (hbdd : BddAbove (Set.range c)) (μ ν : MeasureTheory.ProbabilityMeasure X) :
    (dualPairValues c μ ν).Nonempty :=
  (dualMeasurablePairValues_nonempty hc hbdd μ ν).mono
    (dualMeasurablePairValues_subset_dualPairValues c μ ν)

end DualValues

section RepairedProposition2

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For a bounded-above semi-metric `c` whose target sections `y ↦ c (x, y)` are upper
semicontinuous, every value in `dualPairValues c μ ν` is bounded above by a value in
`dualMeasurableSingleValues c μ ν`. -/
theorem exists_mem_dualMeasurableSingleValues_ge_of_mem_dualPairValues {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c))
    (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    {μ ν : MeasureTheory.ProbabilityMeasure X} {r : ℝ} (hr : r ∈ dualPairValues c μ ν) :
    ∃ r' ∈ dualMeasurableSingleValues c μ ν, r ≤ r' := by
  obtain ⟨f, g, hfμ, hgν, hfg, rfl⟩ := hr
  have : Nonempty X := MeasureTheory.nonempty_of_isProbabilityMeasure μ.toMeasure
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_z : ∀ y : X, BddBelow (Set.range fun z ↦ c (z, y) - f z) := fun y ↦
    ⟨g y, by rintro _ ⟨z, rfl⟩; linarith [hfg z y]⟩
  let h : X → ℝ := fun y ↦ ⨅ z : X, (c (z, y) - f z)
  let fTilde : X → ℝ := fun y ↦ -h y
  have hf_le : ∀ x : X, f x ≤ fTilde x := fun x ↦ by
    have hx : h x ≤ c (x, x) - f x := ciInf_le (hbdd_z x) x
    rw [hc.self_eq_zero x, zero_sub] at hx
    dsimp only [fTilde]
    linarith
  have hg_le : ∀ y : X, g y ≤ -fTilde y := fun y ↦ by
    dsimp only [fTilde]
    rw [neg_neg]
    exact le_ciInf fun z ↦ by linarith [hfg z y]
  have hsub_le : ∀ x y : X, fTilde x - fTilde y ≤ c (x, y) := fun x y ↦ by
    have hle : h y - c (x, y) ≤ h x :=
      le_ciInf fun z ↦ by
        have hzy : h y ≤ c (z, y) - f z := ciInf_le (hbdd_z y) z
        linarith [hc.triangle z x y]
    dsimp only [fTilde]
    linarith
  have hh_usc : UpperSemicontinuous h := by
    intro y b hb
    obtain ⟨z, hz⟩ := (ciInf_lt_iff (hbdd_z y)).mp hb
    have hz' : c (z, y) < b + f z := sub_lt_iff_lt_add.mp hz
    filter_upwards [husc z y (b + f z) hz'] with y' hy'
    exact (ciInf_le (hbdd_z y') z).trans_lt (sub_lt_iff_lt_add.mpr hy')
  have hfTilde_meas : Measurable fTilde := hh_usc.measurable.neg
  have hfTilde_Icc : ∀ y : X, fTilde y ∈ Set.Icc (f x₀ - M) (M - g x₀) := fun y ↦ by
    have h_upper : h y ≤ M - f x₀ := by
      have hy : h y ≤ c (x₀, y) - f x₀ := ciInf_le (hbdd_z y) x₀
      have hcxy : c (x₀, y) ≤ M := hM ⟨(x₀, y), rfl⟩
      linarith
    have h_lower : g x₀ - M ≤ h y := by
      have hx₀ : g x₀ ≤ h x₀ := by simpa only [fTilde, neg_neg] using hg_le x₀
      have hstep : fTilde y - fTilde x₀ ≤ c (y, x₀) := hsub_le y x₀
      have hcyx : c (y, x₀) ≤ M := hM ⟨(y, x₀), rfl⟩
      dsimp only [fTilde] at hstep
      linarith
    dsimp only [fTilde]
    exact ⟨by linarith, by linarith⟩
  have hfTilde_μ : MeasureTheory.Integrable fTilde μ.toMeasure :=
    MeasureTheory.Integrable.of_mem_Icc (f x₀ - M) (M - g x₀) hfTilde_meas.aemeasurable
      (Filter.Eventually.of_forall hfTilde_Icc)
  have hfTilde_ν : MeasureTheory.Integrable fTilde ν.toMeasure :=
    MeasureTheory.Integrable.of_mem_Icc (f x₀ - M) (M - g x₀) hfTilde_meas.aemeasurable
      (Filter.Eventually.of_forall hfTilde_Icc)
  refine ⟨∫ x, fTilde x ∂μ.toMeasure - ∫ y, fTilde y ∂ν.toMeasure,
    ⟨fTilde, hfTilde_meas, hfTilde_μ, hfTilde_ν, hsub_le, rfl⟩, ?_⟩
  have hint_f : ∫ x, f x ∂μ.toMeasure ≤ ∫ x, fTilde x ∂μ.toMeasure :=
    MeasureTheory.integral_mono hfμ hfTilde_μ hf_le
  have hint_g : ∫ y, g y ∂ν.toMeasure ≤ -∫ y, fTilde y ∂ν.toMeasure := by
    calc
      ∫ y, g y ∂ν.toMeasure ≤ ∫ y, -fTilde y ∂ν.toMeasure :=
        MeasureTheory.integral_mono hgν hfTilde_ν.neg hg_le
      _ = -∫ y, fTilde y ∂ν.toMeasure := MeasureTheory.integral_neg fTilde
  linarith

/-- For a bounded-above semi-metric `c` with upper-semicontinuous target sections,
`dualMeasurableSingleValues c μ ν` is nonempty. -/
theorem dualMeasurableSingleValues_nonempty {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (hbdd : BddAbove (Set.range c)) (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    (dualMeasurableSingleValues c μ ν).Nonempty := by
  obtain ⟨r, hr⟩ := dualPairValues_nonempty hc hbdd μ ν
  obtain ⟨r', hr', -⟩ :=
    exists_mem_dualMeasurableSingleValues_ge_of_mem_dualPairValues hc hbdd husc hr
  exact ⟨r', hr'⟩

/-- For a bounded-above semi-metric `c` with upper-semicontinuous target sections,
`dualSingleValues c μ ν` is nonempty. -/
theorem dualSingleValues_nonempty {c : X × X → ℝ} (hc : IsSemiMetricCost c)
    (hbdd : BddAbove (Set.range c)) (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    (dualSingleValues c μ ν).Nonempty :=
  (dualMeasurableSingleValues_nonempty hc hbdd husc μ ν).mono
    (dualMeasurableSingleValues_subset_dualSingleValues c μ ν)

/-- For a bounded-above semi-metric `c` with upper-semicontinuous target sections, the supremum of
`∫ f dμ + ∫ g dν` over integrable pairs `f + g ≤ c` equals the supremum of `∫ f dμ - ∫ f dν` over
Borel-measurable single potentials `f x - f y ≤ c (x, y)`. -/
theorem sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c))
    (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    sSup (dualPairValues c μ ν) = sSup (dualMeasurableSingleValues c μ ν) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (dualPairValues_nonempty hc hbdd μ ν) fun r hr ↦ ?_
    obtain ⟨r', hr', hle⟩ :=
      exists_mem_dualMeasurableSingleValues_ge_of_mem_dualPairValues hc hbdd husc hr
    exact hle.trans (le_csSup (bddAbove_dualMeasurableSingleValues hbdd μ ν) hr')
  · exact csSup_le_csSup (bddAbove_dualPairValues hbdd μ ν)
      (dualMeasurableSingleValues_nonempty hc hbdd husc μ ν)
      ((dualMeasurableSingleValues_subset_dualSingleValues c μ ν).trans
        (dualSingleValues_subset_dualPairValues c μ ν))

/-- For a bounded-above semi-metric `c` with upper-semicontinuous target sections, the supremum of
`∫ f dμ + ∫ g dν` over integrable pairs `f + g ≤ c` equals the supremum of `∫ f dμ - ∫ f dν` over
integrable single potentials `f x - f y ≤ c (x, y)` (`g = -f`). -/
theorem sSup_dualPairValues_eq_sSup_dualSingleValues {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c))
    (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    sSup (dualPairValues c μ ν) = sSup (dualSingleValues c μ ν) := by
  refine le_antisymm ?_
    (csSup_le_csSup (bddAbove_dualPairValues hbdd μ ν)
      (dualSingleValues_nonempty hc hbdd husc μ ν)
      (dualSingleValues_subset_dualPairValues c μ ν))
  rw [sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues hc hbdd husc μ ν]
  exact csSup_le_csSup (bddAbove_dualSingleValues hbdd μ ν)
    (dualMeasurableSingleValues_nonempty hc hbdd husc μ ν)
    (dualMeasurableSingleValues_subset_dualSingleValues c μ ν)

/-- For a bounded-above semi-metric `c` with upper-semicontinuous target sections, restricting
dual-feasible integrable pairs `(f, g)` to Borel-measurable functions leaves the supremum
unchanged. -/
theorem sSup_dualPairValues_eq_sSup_dualMeasurablePairValues {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c))
    (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    sSup (dualPairValues c μ ν) = sSup (dualMeasurablePairValues c μ ν) := by
  refine le_antisymm ?_
    (csSup_le_csSup (bddAbove_dualPairValues hbdd μ ν)
      (dualMeasurablePairValues_nonempty hc hbdd μ ν)
      (dualMeasurablePairValues_subset_dualPairValues c μ ν))
  rw [sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues hc hbdd husc μ ν]
  exact csSup_le_csSup (bddAbove_dualMeasurablePairValues hbdd μ ν)
    (dualMeasurableSingleValues_nonempty hc hbdd husc μ ν)
    (dualMeasurableSingleValues_subset_dualMeasurablePairValues c μ ν)

/-- For a bounded-above semi-metric `c` with upper-semicontinuous target sections, restricting
single-potential dual functions `f` to Borel-measurable functions leaves the supremum unchanged. -/
theorem sSup_dualSingleValues_eq_sSup_dualMeasurableSingleValues {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c))
    (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    sSup (dualSingleValues c μ ν) = sSup (dualMeasurableSingleValues c μ ν) := by
  rw [← sSup_dualPairValues_eq_sSup_dualSingleValues hc hbdd husc μ ν,
    sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues hc hbdd husc μ ν]

/-- For a bounded-above semi-metric `c` with upper-semicontinuous target sections, the supremum over
Borel-measurable integrable pairs `f + g ≤ c` equals the supremum over Borel-measurable integrable
single potentials `f x - f y ≤ c (x, y)`. -/
theorem sSup_dualMeasurablePairValues_eq_sSup_dualMeasurableSingleValues {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c))
    (husc : ∀ x, UpperSemicontinuous fun y ↦ c (x, y))
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    sSup (dualMeasurablePairValues c μ ν) = sSup (dualMeasurableSingleValues c μ ν) := by
  rw [← sSup_dualPairValues_eq_sSup_dualMeasurablePairValues hc hbdd husc μ ν,
    sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues hc hbdd husc μ ν]

/-- Specialization of `sSup_dualPairValues_eq_sSup_dualSingleValues` to a continuous bounded-above
semi-metric `c : X × X → ℝ`. -/
theorem sSup_dualPairValues_eq_sSup_dualSingleValues_of_continuous {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c)) (hcont : Continuous c)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    sSup (dualPairValues c μ ν) = sSup (dualSingleValues c μ ν) :=
  sSup_dualPairValues_eq_sSup_dualSingleValues hc hbdd
    (fun x ↦ (hcont.comp ((continuous_const (y := x)).prodMk continuous_id)).upperSemicontinuous)
    μ ν

/-- Specialization of `sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues` to a continuous
bounded-above semi-metric `c : X × X → ℝ`. -/
theorem sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues_of_continuous {c : X × X → ℝ}
    (hc : IsSemiMetricCost c) (hbdd : BddAbove (Set.range c)) (hcont : Continuous c)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    sSup (dualPairValues c μ ν) = sSup (dualMeasurableSingleValues c μ ν) :=
  sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues hc hbdd
    (fun x ↦ (hcont.comp ((continuous_const (y := x)).prodMk continuous_id)).upperSemicontinuous)
    μ ν

end RepairedProposition2

end Papers.arxiv_2104_08365
