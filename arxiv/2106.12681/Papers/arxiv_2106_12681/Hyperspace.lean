module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan S. Fox, "Geodesic bicombings on some
   hyperspaces", arXiv:2106.12681v2, https://arxiv.org/abs/2106.12681. Original paper copyright
   (c) 2021-2022 Logan S. Fox, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.ConicalBicombing.Basic
public import PaperLib.Topology.FixedPoint.Nadler
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Convex.Topology

/-!
# Geodesic Bicombings, $\sigma$-Convex Hulls, and Hausdorff Hyperspaces

This module formalizes the foundational definitions and Hausdorff-metric hyperspace results from
Sections 1 and 2 of Logan S. Fox, *Geodesic bicombings on some hyperspaces* (`arXiv:2106.12681v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_12681.unitComb`: convex combination `(1 - t) * r + t * s` in `unitInterval`.
- `Papers.arxiv_2106_12681.GeodesicBicombing`: geodesic bicombings
  $\sigma : X \times X \times [0, 1] \to X$ on a metric space $X$, with predicates `IsConical`,
  `IsConvexBicombing`, `IsConsistent`, and `IsReversible`, characterization
  `nonempty_geodesicBicombing_iff_isGeodesicSpace`, joint continuity of conical bicombings, and
  conversion to `Metric.ConicalBicombing`.
- `Papers.arxiv_2106_12681.normedBicombing`, `Papers.arxiv_2106_12681.convexSubsetBicombing`:
  linear bicombings $\sigma(x, y, t) = (1 - t)x + ty$ on real normed spaces and convex subsets.
- `Papers.arxiv_2106_12681.GeodesicBicombing.IsConvexSet`,
  `Papers.arxiv_2106_12681.GeodesicBicombing.convexHull`,
  `Papers.arxiv_2106_12681.GeodesicBicombing.closedConvexHull`: $\sigma$-convex sets and hulls.
- `Papers.arxiv_2106_12681.ConvexClosedBoundeds`,
  `Papers.arxiv_2106_12681.ConvexNonemptyCompacts`: Hausdorff metric hyperspaces $CB(X)$ and
  $CK(X)$ of nonempty $\sigma$-convex closed-bounded and compact subsets.
- `Papers.arxiv_2106_12681.GeodesicBicombing.IsConical.isConvexSet_cthickening`,
  `Papers.arxiv_2106_12681.hausdorffEDist_closedConvexHull_le`,
  `Papers.arxiv_2106_12681.hausdorffDist_closedConvexHull_le`,
  `Papers.arxiv_2106_12681.lipschitzWith_one_closedConvexHullMap`,
  `Papers.arxiv_2106_12681.hausdorffEDist_eq_iInf_cthickening`,
  `Papers.arxiv_2106_12681.sInf_cthickening_eq_max_sSup_infDist`: $\sigma$-convexity of closed
  $\varepsilon$-thickenings, nonexpansiveness of $\overline{\mathrm{co}}$, and equivalence of the
  neighborhood-infimum and minimax Hausdorff distance formulas.

## Source correspondence

- Section 1 (`BicombingHyperspace.tex`, lines 116–135): Definition 1.1 (`\label{defn: bicombing}`),
  Definition 4.1 (`IsReversible`, line 397), line 130 implications, and Equation (1)
  (`\label{eq: normed bicombing}`, lines 131–134).
- Section 2 (`\label{sec: hyperspaces}`, lines 151–231): Definition 2.1 ($\sigma$-convex sets and
  hulls), hyperspaces $CB(X)$ and $CK(X)$, Lemma 2.2 (`\label{lem: convex distance inequality}`:
  `GeodesicBicombing.IsConical.isConvexSet_cthickening`, `iSup_infEDist_closedConvexHull_eq`,
  `sSup_infDist_closedConvexHull_eq`, `hausdorffEDist_closedConvexHull_le`,
  `hausdorffDist_closedConvexHull_le`), Remark (`closedConvexHullMap`,
  `lipschitzWith_one_closedConvexHullMap`), and Lemma 2.3 (`iInf_cthickening_eq_iSup_infEDist`,
  `hausdorffEDist_eq_iInf_cthickening`, `hausdorffEDist_eq_iInf_cthickening'`,
  `hausdorffDist_eq_max_sSup_infDist`, `hausdorffDist_eq_sInf_cthickening`,
  `dist_closedBoundeds_eq_sInf_cthickening`, `sInf_cthickening_eq_max_sSup_infDist`).

## Formalization notes

None.
-/

public section
noncomputable section

open Bornology Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_12681

/-! ### Unit-Interval Convex Combination Helper -/

/-- Affine convex combination $(1 - t) r + t s$ in the unit interval $[0, 1]$. -/
def unitComb (r s t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (s : ℝ),
    ⟨add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) r.2.1) (mul_nonneg t.2.1 s.2.1),
      by nlinarith [r.2.1, r.2.2, s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩

theorem unitComb_def (r s t : unitInterval) :
    unitComb r s t =
      ⟨(1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (s : ℝ),
        ⟨add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) r.2.1) (mul_nonneg t.2.1 s.2.1),
          by nlinarith [r.2.1, r.2.2, s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩ := by rfl

@[simp, norm_cast, grind =] theorem coe_unitComb (r s t : unitInterval) :
    ((unitComb r s t : unitInterval) : ℝ) = (1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (s : ℝ) := by rfl

@[simp, grind =] theorem unitComb_zero_right (r s : unitInterval) : unitComb r s 0 = r := by
  ext; simp

@[simp, grind =] theorem unitComb_one_right (r s : unitInterval) : unitComb r s 1 = s := by
  ext; simp

@[simp, grind =] theorem unitComb_self (r t : unitInterval) : unitComb r r t = r := by
  ext; simp; ring

@[simp, grind =] theorem unitComb_zero_one (t : unitInterval) : unitComb 0 1 t = t := by
  ext; simp

theorem unitComb_zero_left (s t : unitInterval) : unitComb 0 s t = t * s := by ext; simp

theorem unitComb_one_left (s t : unitInterval) :
    unitComb 1 s t = unitInterval.symm (t * unitInterval.symm s) := by ext; simp; ring

theorem unitComb_symm (r s t : unitInterval) :
    unitComb r s (unitInterval.symm t) = unitComb s r t := by ext; simp; ring

/-! ### Geodesic Bicombings and Basic Properties -/

/-- A *geodesic bicombing* on a metric space $X$ assigns to each pair $(x, y)$ a linearly
reparametrized geodesic $\sigma(x, y, \cdot) : [0, 1] \to X$ from $x$ to $y$. -/
structure GeodesicBicombing (X : Type*) [MetricSpace X] where
  /-- Underlying bicombing map $(x, y, t) \mapsto \sigma(x, y, t)$. -/
  toFun : X → X → unitInterval → X
  /-- Initial endpoint condition $\sigma(x, y, 0) = x$. -/
  apply_zero' : ∀ x y : X, toFun x y 0 = x
  /-- Terminal endpoint condition $\sigma(x, y, 1) = y$. -/
  apply_one' : ∀ x y : X, toFun x y 1 = y
  /-- Constant-speed geodesic condition
  $d(\sigma(x, y, s), \sigma(x, y, t)) = |t - s|\, d(x, y)$. -/
  dist_apply_eq' : ∀ (x y : X) (s t : unitInterval),
    dist (toFun x y s) (toFun x y t) = |(t : ℝ) - (s : ℝ)| * dist x y

namespace GeodesicBicombing

section Basic

variable {X : Type*} [MetricSpace X]

instance instDFunLike :
    DFunLike (GeodesicBicombing X) X (fun _ ↦ X → unitInterval → X) where
  coe := GeodesicBicombing.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {σ₁ σ₂ : GeodesicBicombing X} (h : ∀ x y t, σ₁ x y t = σ₂ x y t) : σ₁ = σ₂ :=
  DFunLike.ext _ _ fun x ↦ funext₂ (h x)

@[simp] theorem coe_mk (f : X → X → unitInterval → X) (h0 h1 hd) :
    ((⟨f, h0, h1, hd⟩ : GeodesicBicombing X) : X → X → unitInterval → X) = f := by rfl

@[simp, grind =] theorem apply_zero (σ : GeodesicBicombing X) (x y : X) : σ x y 0 = x :=
  σ.apply_zero' x y

@[simp, grind =] theorem apply_one (σ : GeodesicBicombing X) (x y : X) : σ x y 1 = y :=
  σ.apply_one' x y

theorem dist_apply_eq (σ : GeodesicBicombing X) (x y : X) (s t : unitInterval) :
    dist (σ x y s) (σ x y t) = |(t : ℝ) - (s : ℝ)| * dist x y :=
  σ.dist_apply_eq' x y s t

theorem dist_left_apply (σ : GeodesicBicombing X) (x y : X) (t : unitInterval) :
    dist x (σ x y t) = (t : ℝ) * dist x y := by
  simpa [abs_of_nonneg t.2.1] using σ.dist_apply_eq x y 0 t

theorem dist_apply_left (σ : GeodesicBicombing X) (x y : X) (t : unitInterval) :
    dist (σ x y t) x = (t : ℝ) * dist x y := by rw [dist_comm, σ.dist_left_apply]

theorem dist_apply_right (σ : GeodesicBicombing X) (x y : X) (t : unitInterval) :
    dist (σ x y t) y = (1 - (t : ℝ)) * dist x y := by
  simpa [abs_of_nonneg (unitInterval.one_sub_nonneg t)] using σ.dist_apply_eq x y t 1

theorem dist_right_apply (σ : GeodesicBicombing X) (x y : X) (t : unitInterval) :
    dist y (σ x y t) = (1 - (t : ℝ)) * dist x y := by rw [dist_comm, σ.dist_apply_right]

@[simp, grind =] theorem apply_self (σ : GeodesicBicombing X) (x : X) (t : unitInterval) :
    σ x x t = x :=
  dist_eq_zero.1 <| by rw [σ.dist_apply_left, dist_self, mul_zero]

theorem lipschitzWith_apply (σ : GeodesicBicombing X) (x y : X) :
    LipschitzWith (nndist x y) (σ x y) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [σ.dist_apply_eq, coe_nndist, mul_comm, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]

@[continuity, fun_prop] theorem continuous_apply (σ : GeodesicBicombing X) (x y : X) :
    Continuous (σ x y) := (σ.lipschitzWith_apply x y).continuous

/-- Construct a `GeodesicBicombing` from endpoint conditions and the upper distance bound
$d(f(x, y, s), f(x, y, t)) \le |t - s|\, d(x, y)$ via the triangle inequality. -/
def ofDistLe (f : X → X → unitInterval → X) (h0 : ∀ x y : X, f x y 0 = x)
    (h1 : ∀ x y : X, f x y 1 = y)
    (hdist : ∀ (x y : X) (s t : unitInterval),
      dist (f x y s) (f x y t) ≤ |(t : ℝ) - (s : ℝ)| * dist x y) :
    GeodesicBicombing X where
  toFun := f
  apply_zero' := h0
  apply_one' := h1
  dist_apply_eq' x y s t := by
    have hleft : ∀ u : unitInterval, dist x (f x y u) = (u : ℝ) * dist x y := fun u ↦ by
      have hu0 : dist x (f x y u) ≤ (u : ℝ) * dist x y := by
        simpa [h0 x y, abs_of_nonneg u.2.1] using hdist x y 0 u
      have hu1 : dist (f x y u) y ≤ (1 - (u : ℝ)) * dist x y := by
        simpa [h1 x y, abs_of_nonneg (unitInterval.one_sub_nonneg u)] using hdist x y u 1
      linarith [dist_triangle x (f x y u) y]
    wlog hst : (s : ℝ) ≤ (t : ℝ) generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
    have hup : dist (f x y s) (f x y t) ≤ ((t : ℝ) - (s : ℝ)) * dist x y := by
      simpa [abs_of_nonneg (sub_nonneg.2 hst)] using hdist x y s t
    have htri := dist_triangle x (f x y s) (f x y t)
    rw [hleft t, hleft s] at htri
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    linarith

@[simp] theorem coe_ofDistLe (f : X → X → unitInterval → X) (h0 h1 hdist) :
    ((ofDistLe f h0 h1 hdist : GeodesicBicombing X) : X → X → unitInterval → X) = f := by rfl

theorem ofDistLe_apply (f : X → X → unitInterval → X) (h0 h1 hdist) (x y : X) (t : unitInterval) :
    ofDistLe f h0 h1 hdist x y t = f x y t := by rfl

/-- Variant of `GeodesicBicombing.ofDistLe` checking the upper bound only for $s < t$. -/
def ofDistLeOfLt (f : X → X → unitInterval → X) (h0 : ∀ x y : X, f x y 0 = x)
    (h1 : ∀ x y : X, f x y 1 = y)
    (hdist : ∀ (x y : X) (s t : unitInterval), (s : ℝ) < (t : ℝ) →
      dist (f x y s) (f x y t) ≤ ((t : ℝ) - (s : ℝ)) * dist x y) :
    GeodesicBicombing X :=
  ofDistLe f h0 h1 fun x y s t ↦ by
    rcases lt_trichotomy (s : ℝ) (t : ℝ) with hlt | heq | hgt
    · rw [abs_of_nonneg (sub_nonneg.2 hlt.le)]; exact hdist x y s t hlt
    · obtain rfl : s = t := Subtype.ext heq; simp
    · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hgt.le)]; exact hdist x y t s hgt

@[simp] theorem coe_ofDistLeOfLt (f : X → X → unitInterval → X) (h0 h1 hdist) :
    ((ofDistLeOfLt f h0 h1 hdist : GeodesicBicombing X) : X → X → unitInterval → X) = f := by rfl

theorem ofDistLeOfLt_apply (f : X → X → unitInterval → X) (h0 h1 hdist) (x y : X)
    (t : unitInterval) : ofDistLeOfLt f h0 h1 hdist x y t = f x y t := by rfl

/-- Extending $\sigma(x, y, \cdot)$ via `Set.projIcc 0 1` gives a `TauCeti.IsGeodesicSegment`. -/
theorem isGeodesicSegment (σ : GeodesicBicombing X) (x y : X) :
    TauCeti.IsGeodesicSegment (fun t ↦ σ x y (Set.projIcc 0 1 zero_le_one t)) x y where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    rw [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht,
      σ.dist_apply_eq, abs_sub_comm]

/-- Any metric space admitting a geodesic bicombing is a geodesic metric space. -/
theorem toIsGeodesicSpace (σ : GeodesicBicombing X) : TauCeti.IsGeodesicSpace X where
  exists_isGeodesicSegment x y := ⟨_, σ.isGeodesicSegment x y⟩

end Basic

/-- Noncomputably select a `GeodesicBicombing` on any `TauCeti.IsGeodesicSpace`. -/
def ofIsGeodesicSpace (X : Type*) [MetricSpace X] [TauCeti.IsGeodesicSpace X] :
    GeodesicBicombing X where
  toFun x y t := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose t
  apply_zero' x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.source
  apply_one' x y := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.target
  dist_apply_eq' x y s t := by
    rw [(TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.dist_eq _ s.2 _ t.2,
      abs_sub_comm]

end GeodesicBicombing

/-- A metric space admits a geodesic bicombing if and only if it is a geodesic space. -/
theorem nonempty_geodesicBicombing_iff_isGeodesicSpace (X : Type*) [MetricSpace X] :
    Nonempty (GeodesicBicombing X) ↔ TauCeti.IsGeodesicSpace X :=
  ⟨fun ⟨σ⟩ ↦ σ.toIsGeodesicSpace, fun _ ↦ ⟨GeodesicBicombing.ofIsGeodesicSpace X⟩⟩

/-! ### Conical, Convex, Consistent, and Reversible Bicombings -/

namespace GeodesicBicombing

section Properties

variable {X : Type*} [MetricSpace X]

/-- A geodesic bicombing $\sigma$ is *conical* if
$d(\sigma(a, b, t), \sigma(c, d, t)) \le (1 - t)\, d(a, c) + t\, d(b, d)$ for all $t \in [0, 1]$. -/
def IsConical (σ : GeodesicBicombing X) : Prop :=
  ∀ (a b c d : X) (t : unitInterval),
    dist (σ a b t) (σ c d t) ≤ (1 - (t : ℝ)) * dist a c + (t : ℝ) * dist b d

theorem isConical_def (σ : GeodesicBicombing X) :
    σ.IsConical = ∀ (a b c d : X) (t : unitInterval),
      dist (σ a b t) (σ c d t) ≤ (1 - (t : ℝ)) * dist a c + (t : ℝ) * dist b d := by rfl

@[grind =] theorem isConical_iff {σ : GeodesicBicombing X} :
    σ.IsConical ↔ ∀ (a b c d : X) (t : unitInterval),
      dist (σ a b t) (σ c d t) ≤ (1 - (t : ℝ)) * dist a c + (t : ℝ) * dist b d := by rfl

/-- A geodesic bicombing $\sigma$ is *convex* if $t \mapsto d(\sigma(a, b, t), \sigma(c, d, t))$
is convex on $[0, 1]$ for all $a, b, c, d \in X$. -/
def IsConvexBicombing (σ : GeodesicBicombing X) : Prop :=
  ∀ a b c d : X, ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
    (fun t ↦ dist (σ a b (Set.projIcc 0 1 zero_le_one t))
      (σ c d (Set.projIcc 0 1 zero_le_one t)))

theorem isConvexBicombing_def (σ : GeodesicBicombing X) :
    σ.IsConvexBicombing = ∀ a b c d : X, ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ dist (σ a b (Set.projIcc 0 1 zero_le_one t))
        (σ c d (Set.projIcc 0 1 zero_le_one t))) := by rfl

/-- Characterization of `IsConvexBicombing` directly on `unitInterval` via `unitComb`. -/
theorem isConvexBicombing_iff_unitComb {σ : GeodesicBicombing X} :
    σ.IsConvexBicombing ↔
      ∀ (a b c d : X) (r s t : unitInterval),
        dist (σ a b (unitComb r s t)) (σ c d (unitComb r s t)) ≤
          (1 - (t : ℝ)) * dist (σ a b r) (σ c d r) +
            (t : ℝ) * dist (σ a b s) (σ c d s) := by
  constructor
  · intro h a b c d r s t
    have hconv := (h a b c d).2 r.2 s.2 (unitInterval.one_sub_nonneg t) t.2.1
      (sub_add_cancel 1 (t : ℝ))
    dsimp only at hconv
    have hcomb : (1 - (t : ℝ)) • (r : ℝ) + (t : ℝ) • (s : ℝ) = (unitComb r s t : ℝ) := by
      simp [smul_eq_mul]
    rw [hcomb, Set.projIcc_val, Set.projIcc_val, Set.projIcc_val] at hconv
    simpa only [smul_eq_mul] using hconv
  · intro h a b c d
    refine ⟨convex_Icc 0 1, fun x hx y hy u v hu hv huv ↦ ?_⟩
    dsimp only
    let r : unitInterval := ⟨x, hx⟩
    let s : unitInterval := ⟨y, hy⟩
    let t : unitInterval := ⟨v, hv, by linarith⟩
    have hu_eq : u = 1 - (t : ℝ) := by change u = 1 - v; linarith
    have huxvy : Set.projIcc 0 1 zero_le_one (u • x + v • y) = unitComb r s t := by
      rw [Set.projIcc_of_mem zero_le_one ((convex_Icc 0 1) hx hy hu hv huv)]
      ext
      simp [r, s, t, hu_eq, smul_eq_mul]
    rw [huxvy, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one hy, hu_eq]
    simpa only [smul_eq_mul] using h a b c d r s t

/-- A geodesic bicombing $\sigma$ is *consistent* if
$\sigma(\sigma(x, y, r), \sigma(x, y, s), t) = \sigma(x, y, (1 - t)r + ts)$ whenever $r < s$. -/
def IsConsistent (σ : GeodesicBicombing X) : Prop :=
  ∀ (x y : X) (r s t : unitInterval), (r : ℝ) < (s : ℝ) →
    σ (σ x y r) (σ x y s) t = σ x y (unitComb r s t)

theorem isConsistent_def (σ : GeodesicBicombing X) :
    σ.IsConsistent = ∀ (x y : X) (r s t : unitInterval), (r : ℝ) < (s : ℝ) →
      σ (σ x y r) (σ x y s) t = σ x y (unitComb r s t) := by rfl

@[grind =] theorem isConsistent_iff {σ : GeodesicBicombing X} :
    σ.IsConsistent ↔ ∀ (x y : X) (r s t : unitInterval), (r : ℝ) < (s : ℝ) →
      σ (σ x y r) (σ x y s) t = σ x y (unitComb r s t) := by rfl

/-- Consistency for $r < s$ is equivalent to consistency for $r \le s$. -/
theorem isConsistent_iff_le {σ : GeodesicBicombing X} :
    σ.IsConsistent ↔ ∀ (x y : X) (r s t : unitInterval), (r : ℝ) ≤ (s : ℝ) →
      σ (σ x y r) (σ x y s) t = σ x y (unitComb r s t) := by
  refine ⟨fun h x y r s t hrs ↦ ?_, fun h x y r s t hrs ↦ h x y r s t hrs.le⟩
  rcases hrs.lt_or_eq with hlt | heq
  · exact h x y r s t hlt
  · obtain rfl : r = s := Subtype.ext heq; simp

theorem IsConsistent.apply_of_le {σ : GeodesicBicombing X} (h : σ.IsConsistent)
    {x y : X} {r s : unitInterval} (hrs : (r : ℝ) ≤ (s : ℝ)) (t : unitInterval) :
    σ (σ x y r) (σ x y s) t = σ x y (unitComb r s t) :=
  isConsistent_iff_le.1 h x y r s t hrs

/-- A geodesic bicombing $\sigma$ is *reversible* if $\sigma(x, y, t) = \sigma(y, x, 1 - t)$. -/
def IsReversible (σ : GeodesicBicombing X) : Prop :=
  ∀ (x y : X) (t : unitInterval), σ x y t = σ y x (unitInterval.symm t)

theorem isReversible_def (σ : GeodesicBicombing X) :
    σ.IsReversible = ∀ (x y : X) (t : unitInterval), σ x y t = σ y x (unitInterval.symm t) := by
  rfl

@[grind =] theorem isReversible_iff {σ : GeodesicBicombing X} :
    σ.IsReversible ↔ ∀ (x y : X) (t : unitInterval), σ x y t = σ y x (unitInterval.symm t) := by
  rfl

theorem IsConsistent.apply_of_isReversible {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hrev : σ.IsReversible) (x y : X) (r s t : unitInterval) :
    σ (σ x y r) (σ x y s) t = σ x y (unitComb r s t) := by
  rcases le_total (r : ℝ) (s : ℝ) with hrs | hsr
  · exact hcons.apply_of_le hrs t
  · rw [hrev (σ x y r) (σ x y s) t, hcons.apply_of_le hsr (unitInterval.symm t), unitComb_symm]

/-- Every convex geodesic bicombing is conical. -/
theorem IsConvexBicombing.isConical {σ : GeodesicBicombing X} (h : σ.IsConvexBicombing) :
    σ.IsConical := fun a b c d t ↦ by
  simpa using isConvexBicombing_iff_unitComb.1 h a b c d 0 1 t

/-- Every consistent conical geodesic bicombing is convex. -/
theorem IsConical.isConvexBicombing_of_isConsistent {σ : GeodesicBicombing X}
    (hcon : σ.IsConical) (hcons : σ.IsConsistent) : σ.IsConvexBicombing := by
  rw [isConvexBicombing_iff_unitComb]
  intro a b c d r s t
  rcases le_total (r : ℝ) (s : ℝ) with hrs | hsr
  · rw [← hcons.apply_of_le (x := a) (y := b) hrs t,
      ← hcons.apply_of_le (x := c) (y := d) hrs t]
    exact hcon (σ a b r) (σ a b s) (σ c d r) (σ c d s) t
  · rw [← unitComb_symm s r t, ← hcons.apply_of_le (x := a) (y := b) hsr (unitInterval.symm t),
      ← hcons.apply_of_le (x := c) (y := d) hsr (unitInterval.symm t)]
    simpa [unitInterval.coe_symm_eq, sub_sub_cancel, add_comm] using
      hcon (σ a b s) (σ a b r) (σ c d s) (σ c d r) (unitInterval.symm t)

/-- Heterogeneous two-parameter distance estimate for a conical bicombing. -/
theorem IsConical.dist_hetero {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (a b c d : X) (s t : unitInterval) :
    dist (σ a b s) (σ c d t) ≤
      (1 - (s : ℝ)) * dist a c + (s : ℝ) * dist b d + |(t : ℝ) - (s : ℝ)| * dist c d :=
  (dist_triangle _ (σ c d s) _).trans <|
    add_le_add (hcon a b c d s) (σ.dist_apply_eq c d s t).le

/-- Any conical geodesic bicombing is jointly continuous on $X \times X \times [0, 1]$. -/
theorem IsConical.continuous_uncurry {σ : GeodesicBicombing X} (hcon : σ.IsConical) :
    Continuous (fun p : X × X × unitInterval ↦ σ p.1 p.2.1 p.2.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨a, b, s⟩ ε hε
  have hpos : 0 < 2 + dist a b := by positivity
  refine ⟨ε / (2 + dist a b), div_pos hε hpos, fun ⟨c, d, t⟩ hlt ↦ ?_⟩
  have hca : dist c a ≤ dist (c, d, t) (a, b, s) := le_max_left _ _
  have hdb : dist d b ≤ dist (c, d, t) (a, b, s) := (le_max_left _ _).trans (le_max_right _ _)
  have hts : |(s : ℝ) - (t : ℝ)| ≤ dist (c, d, t) (a, b, s) := by
    have hts' : dist t s ≤ dist (c, d, t) (a, b, s) := (le_max_right _ _).trans (le_max_right _ _)
    rwa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hts'
  calc
    dist (σ c d t) (σ a b s)
      ≤ (1 - (t : ℝ)) * dist c a + (t : ℝ) * dist d b + |(s : ℝ) - (t : ℝ)| * dist a b :=
        hcon.dist_hetero c d a b t s
    _ ≤ 1 * dist (c, d, t) (a, b, s) + 1 * dist (c, d, t) (a, b, s) +
          dist (c, d, t) (a, b, s) * dist a b := by
      gcongr
      · exact unitInterval.one_sub_le_one t
      · exact t.2.2
    _ = (2 + dist a b) * dist (c, d, t) (a, b, s) := by ring
    _ < (2 + dist a b) * (ε / (2 + dist a b)) := by gcongr
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- Convert a conical `GeodesicBicombing` into a `Metric.ConicalBicombing`. -/
def IsConical.toMetricConicalBicombing {σ : GeodesicBicombing X} (h : σ.IsConical) :
    Metric.ConicalBicombing X where
  toFun x y t := σ x y (Set.projIcc 0 1 zero_le_one t)
  apply_zero' x y := by simp
  apply_one' x y := by simp
  dist_apply_eq' hs ht := (σ.isGeodesicSegment _ _).dist_eq _ hs _ ht
  dist_conical' {_ _ _ _ t} ht := by
    rw [Set.projIcc_of_mem zero_le_one ht]; exact h _ _ _ _ ⟨t, ht⟩

@[simp, grind =] theorem IsConical.toMetricConicalBicombing_apply {σ : GeodesicBicombing X}
    (h : σ.IsConical) (x y : X) (t : ℝ) :
    h.toMetricConicalBicombing x y t = σ x y (Set.projIcc 0 1 zero_le_one t) := by rfl

/-- Restrict a `Metric.ConicalBicombing X` to `unitInterval` as a `GeodesicBicombing X`. -/
def ofMetricConicalBicombing (σ : Metric.ConicalBicombing X) : GeodesicBicombing X where
  toFun x y t := σ x y t
  apply_zero' := σ.apply_zero
  apply_one' := σ.apply_one
  dist_apply_eq' _ _ s t := by rw [σ.dist_apply_eq s.2 t.2, abs_sub_comm]

@[simp, grind =] theorem ofMetricConicalBicombing_apply (σ : Metric.ConicalBicombing X)
    (x y : X) (t : unitInterval) : ofMetricConicalBicombing σ x y t = σ x y t := by rfl

theorem isConical_ofMetricConicalBicombing (σ : Metric.ConicalBicombing X) :
    (ofMetricConicalBicombing σ).IsConical := fun _ _ _ _ t ↦ σ.dist_conical t.2

end Properties

end GeodesicBicombing

/-! ### Linear Geodesic Bicombing on Normed Spaces and Convex Subsets -/

/-- The canonical linear geodesic bicombing $\sigma(x, y, t) = (1 - t)x + ty$ on a real normed
space $E$. -/
def normedBicombing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    GeodesicBicombing E where
  toFun x y t := (1 - (t : ℝ)) • x + (t : ℝ) • y
  apply_zero' _ _ := by simp
  apply_one' _ _ := by simp
  dist_apply_eq' x y s t := by
    rw [dist_eq_norm, dist_comm x y, dist_eq_norm,
      (by module : ((1 - (s : ℝ)) • x + (s : ℝ) • y) - ((1 - (t : ℝ)) • x + (t : ℝ) • y) =
        ((s : ℝ) - (t : ℝ)) • (y - x)),
      norm_smul, Real.norm_eq_abs, abs_sub_comm]

@[simp, grind =] theorem normedBicombing_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (t : unitInterval) :
    normedBicombing E x y t = (1 - (t : ℝ)) • x + (t : ℝ) • y := by rfl

theorem isReversible_normedBicombing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (normedBicombing E).IsReversible := fun _ _ _ ↦ by
  simp only [normedBicombing_apply, unitInterval.coe_symm_eq]; module

theorem isConsistent_normedBicombing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (normedBicombing E).IsConsistent := fun _ _ _ _ _ _ ↦ by
  simp only [normedBicombing_apply, coe_unitComb]; module

theorem isConical_normedBicombing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (normedBicombing E).IsConical := fun a b c d t ↦ by
  simp only [normedBicombing_apply, dist_eq_norm]
  rw [(by module : ((1 - (t : ℝ)) • a + (t : ℝ) • b) - ((1 - (t : ℝ)) • c + (t : ℝ) • d) =
    (1 - (t : ℝ)) • (a - c) + (t : ℝ) • (b - d))]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (unitInterval.one_sub_nonneg t),
    Real.norm_of_nonneg t.2.1]

theorem isConvexBicombing_normedBicombing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (normedBicombing E).IsConvexBicombing :=
  (isConical_normedBicombing E).isConvexBicombing_of_isConsistent (isConsistent_normedBicombing E)

/-- The canonical linear geodesic bicombing $\sigma(x, y, t) = (1 - t)x + ty$ restricted to a
convex subset $S$ of a real normed space $E$. -/
def convexSubsetBicombing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) : GeodesicBicombing S where
  toFun x y t := ⟨(1 - (t : ℝ)) • (x : E) + (t : ℝ) • (y : E),
    hS x.2 y.2 (unitInterval.one_sub_nonneg t) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩
  apply_zero' _ _ := by ext; simp
  apply_one' _ _ := by ext; simp
  dist_apply_eq' x y s t := (normedBicombing E).dist_apply_eq x y s t

@[simp, norm_cast, grind =] theorem coe_convexSubsetBicombing_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) (x y : S)
    (t : unitInterval) :
    ((convexSubsetBicombing hS x y t : S) : E) = (1 - (t : ℝ)) • (x : E) + (t : ℝ) • (y : E) := by
  rfl

theorem isReversible_convexSubsetBicombing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) : (convexSubsetBicombing hS).IsReversible :=
  fun x y t ↦ Subtype.ext (isReversible_normedBicombing E x y t)

theorem isConsistent_convexSubsetBicombing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) : (convexSubsetBicombing hS).IsConsistent :=
  fun x y r s t hrs ↦ Subtype.ext (isConsistent_normedBicombing E x y r s t hrs)

theorem isConical_convexSubsetBicombing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) : (convexSubsetBicombing hS).IsConical :=
  fun a b c d t ↦ isConical_normedBicombing E a b c d t

theorem isConvexBicombing_convexSubsetBicombing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) :
    (convexSubsetBicombing hS).IsConvexBicombing :=
  (isConical_convexSubsetBicombing hS).isConvexBicombing_of_isConsistent
    (isConsistent_convexSubsetBicombing hS)

/-! ### $\sigma$-Convex Sets, Convex Hulls, and Closed Convex Hulls -/

namespace GeodesicBicombing

section Convexity

variable {X : Type*} [MetricSpace X]

/-- A subset $C \subseteq X$ is *$\sigma$-convex* if $\sigma(x, y, t) \in C$ for all $x, y \in C$
and $t \in [0, 1]$. -/
def IsConvexSet (σ : GeodesicBicombing X) (C : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ (t : unitInterval), σ x y t ∈ C

theorem isConvexSet_def (σ : GeodesicBicombing X) (C : Set X) :
    σ.IsConvexSet C = (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ (t : unitInterval), σ x y t ∈ C) := by rfl

@[grind =] theorem isConvexSet_iff {σ : GeodesicBicombing X} {C : Set X} :
    σ.IsConvexSet C ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ (t : unitInterval), σ x y t ∈ C := by rfl

@[simp] theorem isConvexSet_empty (σ : GeodesicBicombing X) : σ.IsConvexSet ∅ := fun _ hx ↦ hx.elim

@[simp] theorem isConvexSet_univ (σ : GeodesicBicombing X) : σ.IsConvexSet Set.univ :=
  fun _ _ _ _ _ ↦ mem_univ _

@[simp] theorem isConvexSet_singleton (σ : GeodesicBicombing X) (x : X) : σ.IsConvexSet {x} := by
  intro a ha b hb t; rw [mem_singleton_iff] at ha hb ⊢; rw [ha, hb, σ.apply_self]

theorem IsConvexSet.inter {σ : GeodesicBicombing X} {C₁ C₂ : Set X}
    (h₁ : σ.IsConvexSet C₁) (h₂ : σ.IsConvexSet C₂) : σ.IsConvexSet (C₁ ∩ C₂) :=
  fun _ hx _ hy t ↦ ⟨h₁ hx.1 hy.1 t, h₂ hx.2 hy.2 t⟩

theorem isConvexSet_sInter {σ : GeodesicBicombing X} {ℱ : Set (Set X)}
    (h : ∀ C ∈ ℱ, σ.IsConvexSet C) : σ.IsConvexSet (⋂₀ ℱ) :=
  fun _ hx _ hy t C hC ↦ h C hC (hx C hC) (hy C hC) t

theorem isConvexSet_iInter {σ : GeodesicBicombing X} {ι : Sort*} {C : ι → Set X}
    (h : ∀ i, σ.IsConvexSet (C i)) : σ.IsConvexSet (⋂ i, C i) :=
  fun _ hx _ hy t ↦ mem_iInter.2 fun i ↦ h i (mem_iInter.1 hx i) (mem_iInter.1 hy i) t

/-- Under a conical bicombing, every closed metric ball is $\sigma$-convex. -/
theorem IsConical.isConvexSet_closedBall {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (p : X) (r : ℝ) : σ.IsConvexSet (Metric.closedBall p r) := by
  intro x hx y hy t
  rw [Metric.mem_closedBall] at hx hy ⊢
  have hle := hcon x y p p t
  rw [σ.apply_self] at hle
  nlinarith [t.2.1, unitInterval.one_sub_nonneg t]

/-- Under a conical bicombing, the closure of a $\sigma$-convex set is $\sigma$-convex. -/
theorem IsConical.isConvexSet_closure {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {C : Set X} (hC : σ.IsConvexSet C) : σ.IsConvexSet (closure C) := by
  intro x hx y hy t
  rw [Metric.mem_closure_iff] at hx hy ⊢
  intro ε hε
  obtain ⟨x', hx', hxx'⟩ := hx ε hε
  obtain ⟨y', hy', hyy'⟩ := hy ε hε
  refine ⟨σ x' y' t, hC hx' hy' t, ?_⟩
  have hle := hcon x y x' y' t
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
  · obtain rfl : t = 0 := Subtype.ext ht0.symm; simpa using hxx'
  · nlinarith [unitInterval.one_sub_nonneg t]

/-- The *$\sigma$-convex hull* $\mathrm{co}(A)$ is the intersection of all $\sigma$-convex sets
containing $A$. -/
def convexHull (σ : GeodesicBicombing X) (A : Set X) : Set X :=
  ⋂₀ {C : Set X | σ.IsConvexSet C ∧ A ⊆ C}

theorem convexHull_def (σ : GeodesicBicombing X) (A : Set X) :
    σ.convexHull A = ⋂₀ {C : Set X | σ.IsConvexSet C ∧ A ⊆ C} := by rfl

theorem mem_convexHull_iff {σ : GeodesicBicombing X} {A : Set X} {x : X} :
    x ∈ σ.convexHull A ↔ ∀ C : Set X, σ.IsConvexSet C → A ⊆ C → x ∈ C := by simp [convexHull]

theorem subset_convexHull (σ : GeodesicBicombing X) (A : Set X) : A ⊆ σ.convexHull A :=
  subset_sInter fun _ hC ↦ hC.2

theorem isConvexSet_convexHull (σ : GeodesicBicombing X) (A : Set X) :
    σ.IsConvexSet (σ.convexHull A) := σ.isConvexSet_sInter fun _ hC ↦ hC.1

theorem convexHull_min {σ : GeodesicBicombing X} {A C : Set X} (hAC : A ⊆ C)
    (hC : σ.IsConvexSet C) : σ.convexHull A ⊆ C := sInter_subset_of_mem ⟨hC, hAC⟩

theorem convexHull_mono {σ : GeodesicBicombing X} {A B : Set X} (hAB : A ⊆ B) :
    σ.convexHull A ⊆ σ.convexHull B :=
  convexHull_min (hAB.trans (σ.subset_convexHull B)) (σ.isConvexSet_convexHull B)

theorem IsConvexSet.convexHull_eq {σ : GeodesicBicombing X} {C : Set X} (hC : σ.IsConvexSet C) :
    σ.convexHull C = C := Subset.antisymm (convexHull_min Subset.rfl hC) (σ.subset_convexHull C)

@[simp] theorem convexHull_idempotent (σ : GeodesicBicombing X) (A : Set X) :
    σ.convexHull (σ.convexHull A) = σ.convexHull A := (σ.isConvexSet_convexHull A).convexHull_eq

@[simp] theorem convexHull_empty (σ : GeodesicBicombing X) : σ.convexHull ∅ = ∅ :=
  (σ.isConvexSet_empty).convexHull_eq

@[simp] theorem convexHull_nonempty_iff {σ : GeodesicBicombing X} {A : Set X} :
    (σ.convexHull A).Nonempty ↔ A.Nonempty := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (σ.subset_convexHull A)⟩
  rcases A.eq_empty_or_nonempty with rfl | hne <;> simp_all

@[simp] theorem convexHull_singleton (σ : GeodesicBicombing X) (x : X) : σ.convexHull {x} = {x} :=
  (σ.isConvexSet_singleton x).convexHull_eq

/-- The *closed $\sigma$-convex hull* $\overline{\mathrm{co}}(A)$ is the intersection of all closed
$\sigma$-convex sets containing $A$. -/
def closedConvexHull (σ : GeodesicBicombing X) (A : Set X) : Set X :=
  ⋂₀ {C : Set X | IsClosed C ∧ σ.IsConvexSet C ∧ A ⊆ C}

theorem closedConvexHull_def (σ : GeodesicBicombing X) (A : Set X) :
    σ.closedConvexHull A = ⋂₀ {C : Set X | IsClosed C ∧ σ.IsConvexSet C ∧ A ⊆ C} := by rfl

theorem mem_closedConvexHull_iff {σ : GeodesicBicombing X} {A : Set X} {x : X} :
    x ∈ σ.closedConvexHull A ↔
      ∀ C : Set X, IsClosed C → σ.IsConvexSet C → A ⊆ C → x ∈ C := by simp [closedConvexHull]

theorem subset_closedConvexHull (σ : GeodesicBicombing X) (A : Set X) :
    A ⊆ σ.closedConvexHull A := subset_sInter fun _ hC ↦ hC.2.2

theorem isClosed_closedConvexHull (σ : GeodesicBicombing X) (A : Set X) :
    IsClosed (σ.closedConvexHull A) := isClosed_sInter fun _ hC ↦ hC.1

theorem isConvexSet_closedConvexHull (σ : GeodesicBicombing X) (A : Set X) :
    σ.IsConvexSet (σ.closedConvexHull A) := σ.isConvexSet_sInter fun _ hC ↦ hC.2.1

theorem closedConvexHull_min {σ : GeodesicBicombing X} {A C : Set X} (hAC : A ⊆ C)
    (hC_closed : IsClosed C) (hC_conv : σ.IsConvexSet C) : σ.closedConvexHull A ⊆ C :=
  sInter_subset_of_mem ⟨hC_closed, hC_conv, hAC⟩

theorem convexHull_subset_closedConvexHull (σ : GeodesicBicombing X) (A : Set X) :
    σ.convexHull A ⊆ σ.closedConvexHull A :=
  convexHull_min (σ.subset_closedConvexHull A) (σ.isConvexSet_closedConvexHull A)

theorem closure_subset_closedConvexHull (σ : GeodesicBicombing X) (A : Set X) :
    closure A ⊆ σ.closedConvexHull A :=
  closure_minimal (σ.subset_closedConvexHull A) (σ.isClosed_closedConvexHull A)

theorem closedConvexHull_mono {σ : GeodesicBicombing X} {A B : Set X} (hAB : A ⊆ B) :
    σ.closedConvexHull A ⊆ σ.closedConvexHull B :=
  closedConvexHull_min (hAB.trans (σ.subset_closedConvexHull B))
    (σ.isClosed_closedConvexHull B) (σ.isConvexSet_closedConvexHull B)

theorem IsConvexSet.closedConvexHull_eq {σ : GeodesicBicombing X} {C : Set X}
    (hC : σ.IsConvexSet C) (hclosed : IsClosed C) : σ.closedConvexHull C = C :=
  Subset.antisymm (closedConvexHull_min Subset.rfl hclosed hC) (σ.subset_closedConvexHull C)

@[simp] theorem closedConvexHull_idempotent (σ : GeodesicBicombing X) (A : Set X) :
    σ.closedConvexHull (σ.closedConvexHull A) = σ.closedConvexHull A :=
  (σ.isConvexSet_closedConvexHull A).closedConvexHull_eq (σ.isClosed_closedConvexHull A)

@[simp] theorem closedConvexHull_convexHull (σ : GeodesicBicombing X) (A : Set X) :
    σ.closedConvexHull (σ.convexHull A) = σ.closedConvexHull A :=
  Subset.antisymm
    (closedConvexHull_min (σ.convexHull_subset_closedConvexHull A)
      (σ.isClosed_closedConvexHull A) (σ.isConvexSet_closedConvexHull A))
    (closedConvexHull_mono (σ.subset_convexHull A))

@[simp] theorem closedConvexHull_closure (σ : GeodesicBicombing X) (A : Set X) :
    σ.closedConvexHull (closure A) = σ.closedConvexHull A :=
  Subset.antisymm
    (closedConvexHull_min (σ.closure_subset_closedConvexHull A)
      (σ.isClosed_closedConvexHull A) (σ.isConvexSet_closedConvexHull A))
    (closedConvexHull_mono subset_closure)

@[simp] theorem closedConvexHull_empty (σ : GeodesicBicombing X) : σ.closedConvexHull ∅ = ∅ :=
  (σ.isConvexSet_empty).closedConvexHull_eq isClosed_empty

@[simp] theorem closedConvexHull_nonempty_iff {σ : GeodesicBicombing X} {A : Set X} :
    (σ.closedConvexHull A).Nonempty ↔ A.Nonempty := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (σ.subset_closedConvexHull A)⟩
  rcases A.eq_empty_or_nonempty with rfl | hne <;> simp_all

@[simp] theorem closedConvexHull_singleton (σ : GeodesicBicombing X) (x : X) :
    σ.closedConvexHull {x} = {x} :=
  (σ.isConvexSet_singleton x).closedConvexHull_eq isClosed_singleton

/-- Under a conical bicombing, $\overline{\mathrm{co}}(A) = \overline{\mathrm{co}(A)}$. -/
theorem IsConical.closedConvexHull_eq_closure_convexHull {σ : GeodesicBicombing X}
    (hcon : σ.IsConical) (A : Set X) :
    σ.closedConvexHull A = closure (σ.convexHull A) :=
  Subset.antisymm
    (closedConvexHull_min ((σ.subset_convexHull A).trans subset_closure) isClosed_closure
      (hcon.isConvexSet_closure (σ.isConvexSet_convexHull A)))
    (closure_minimal (σ.convexHull_subset_closedConvexHull A) (σ.isClosed_closedConvexHull A))

theorem IsConical.closedConvexHull_eq_closure {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {A : Set X} (hA : σ.IsConvexSet A) : σ.closedConvexHull A = closure A := by
  rw [hcon.closedConvexHull_eq_closure_convexHull, hA.convexHull_eq]

theorem IsConical.closedConvexHull_subset_closedBall {σ : GeodesicBicombing X}
    (hcon : σ.IsConical) {A : Set X} {p : X} {r : ℝ} (hA : A ⊆ Metric.closedBall p r) :
    σ.closedConvexHull A ⊆ Metric.closedBall p r :=
  closedConvexHull_min hA Metric.isClosed_closedBall (hcon.isConvexSet_closedBall p r)

/-- Under a conical bicombing, any pairwise distance bound $D$ on $A$ persists on
$\overline{\mathrm{co}}(A)$. -/
theorem IsConical.dist_le_of_mem_closedConvexHull {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {A : Set X} {D : ℝ} (hD : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D)
    {x y : X} (hx : x ∈ σ.closedConvexHull A) (hy : y ∈ σ.closedConvexHull A) : dist x y ≤ D := by
  have hxa : ∀ a ∈ A, dist a x ≤ D := fun a ha ↦ by
    have hmem := hcon.closedConvexHull_subset_closedBall
      (fun b hb ↦ Metric.mem_closedBall.2 (hD b hb a ha)) hx
    rwa [Metric.mem_closedBall, dist_comm] at hmem
  have hyx := hcon.closedConvexHull_subset_closedBall
    (fun a ha ↦ Metric.mem_closedBall.2 (hxa a ha)) hy
  rwa [Metric.mem_closedBall, dist_comm] at hyx

/-- Under a conical bicombing, the closed $\sigma$-convex hull of a bounded set is bounded. -/
theorem IsConical.isBounded_closedConvexHull {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {A : Set X} (hA : Bornology.IsBounded A) : Bornology.IsBounded (σ.closedConvexHull A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, _⟩
  · simp
  · obtain ⟨r, hr⟩ := hA.subset_closedBall p
    exact Metric.isBounded_closedBall.subset (hcon.closedConvexHull_subset_closedBall hr)

theorem IsConical.diam_closedConvexHull_eq {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {A : Set X} (hA : Bornology.IsBounded A) :
    Metric.diam (σ.closedConvexHull A) = Metric.diam A :=
  le_antisymm
    (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun _ hx _ hy ↦
      hcon.dist_le_of_mem_closedConvexHull
        (fun _ ha _ hb ↦ Metric.dist_le_diam_of_mem hA ha hb) hx hy)
    (Metric.diam_mono (σ.subset_closedConvexHull A) (hcon.isBounded_closedConvexHull hA))

theorem IsConical.diam_closedConvexHull_le {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {A : Set X} (hA : Bornology.IsBounded A) :
    Metric.diam (σ.closedConvexHull A) ≤ Metric.diam A := (hcon.diam_closedConvexHull_eq hA).le

end Convexity

end GeodesicBicombing

/-! ### Alignment with Linear Convexity on Normed Spaces -/

/-- On a real normed space, `(normedBicombing E).IsConvexSet` coincides with `Convex ℝ`. -/
theorem isConvexSet_normedBicombing_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} : (normedBicombing E).IsConvexSet C ↔ Convex ℝ C := by
  refine ⟨fun hC x hx y hy a b ha hb hab ↦ ?_, fun hC x hx y hy t ↦
    hC hx hy (unitInterval.one_sub_nonneg t) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩
  let t : unitInterval := ⟨b, hb, by linarith⟩
  have ha_eq : a = 1 - (t : ℝ) := by change a = 1 - b; linarith
  rw [ha_eq]; exact hC hx hy t

/-- On a convex subset $S \subseteq E$, `(convexSubsetBicombing hS).IsConvexSet C` holds iff the
image of $C$ in $E$ is convex. -/
theorem isConvexSet_convexSubsetBicombing_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {C : Set S} :
    (convexSubsetBicombing hS).IsConvexSet C ↔ Convex ℝ ((Subtype.val : S → E) '' C) := by
  constructor
  · rintro hC _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    let t : unitInterval := ⟨b, hb, by linarith⟩
    have ha_eq : a = 1 - (t : ℝ) := by change a = 1 - b; linarith
    exact ⟨convexSubsetBicombing hS x y t, hC hx hy t,
      by rw [coe_convexSubsetBicombing_apply, ha_eq]⟩
  · intro hC x hx y hy t
    refine Subtype.val_injective.mem_set_image.1 ?_
    rw [coe_convexSubsetBicombing_apply]
    exact hC (mem_image_of_mem Subtype.val hx) (mem_image_of_mem Subtype.val hy)
      (unitInterval.one_sub_nonneg t) t.2.1 (sub_add_cancel 1 (t : ℝ))

theorem convexHull_normedBicombing_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : (normedBicombing E).convexHull A = _root_.convexHull ℝ A :=
  Subset.antisymm
    (GeodesicBicombing.convexHull_min (subset_convexHull ℝ A)
      (isConvexSet_normedBicombing_iff.2 (convex_convexHull ℝ A)))
    (convexHull_min ((normedBicombing E).subset_convexHull A)
      (isConvexSet_normedBicombing_iff.1 ((normedBicombing E).isConvexSet_convexHull A)))

/-- On a real normed space, `(normedBicombing E).closedConvexHull A` equals
`closure (_root_.convexHull ℝ A)`. -/
theorem closedConvexHull_normedBicombing_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : (normedBicombing E).closedConvexHull A = closure (_root_.convexHull ℝ A) := by
  rw [(isConical_normedBicombing E).closedConvexHull_eq_closure_convexHull,
    convexHull_normedBicombing_eq]

/-! ### Hyperspaces $CB(X)$ and $CK(X)$ -/

/-- The hyperspace $CB(X)$ of nonempty, closed, bounded, $\sigma$-convex subsets of a metric space
$X$ equipped with a geodesic bicombing $\sigma$. -/
structure ConvexClosedBoundeds {X : Type*} [MetricSpace X] (σ : GeodesicBicombing X)
    extends Metric.ClosedBoundeds X where
  /-- The underlying carrier is $\sigma$-convex. -/
  isConvexSet' : σ.IsConvexSet carrier

namespace ConvexClosedBoundeds

variable {X : Type*} [MetricSpace X] {σ : GeodesicBicombing X}

instance instSetLike : SetLike (ConvexClosedBoundeds σ) X where
  coe A := A.carrier
  coe_injective A B h := by obtain ⟨⟨_, _⟩, _⟩ := A; obtain ⟨⟨_, _⟩, _⟩ := B; congr

instance instPartialOrder : PartialOrder (ConvexClosedBoundeds σ) :=
  .ofSetLike (ConvexClosedBoundeds σ)

@[ext] protected theorem ext {A B : ConvexClosedBoundeds σ} (h : (A : Set X) = B) : A = B :=
  SetLike.ext' h

@[simp] theorem coe_toClosedBoundeds (A : ConvexClosedBoundeds σ) :
    (A.toClosedBoundeds : Set X) = (A : Set X) := by rfl

@[simp] theorem mem_toClosedBoundeds {A : ConvexClosedBoundeds σ} {x : X} :
    x ∈ A.toClosedBoundeds ↔ x ∈ A := by rfl

theorem toClosedBoundeds_injective :
    Function.Injective (ConvexClosedBoundeds.toClosedBoundeds (σ := σ)) :=
  fun _ _ h ↦ ConvexClosedBoundeds.ext
    (congrArg (SetLike.coe : Metric.ClosedBoundeds X → Set X) h)

@[simp] theorem coe_mk (A : Metric.ClosedBoundeds X) (h : σ.IsConvexSet A) :
    ((mk A h : ConvexClosedBoundeds σ) : Set X) = (A : Set X) := by rfl

theorem carrier_eq_coe (A : ConvexClosedBoundeds σ) : A.carrier = (A : Set X) := by rfl

theorem mem_coe {A : ConvexClosedBoundeds σ} {x : X} : x ∈ (A : Set X) ↔ x ∈ A := by rfl

theorem isClosedBounded (A : ConvexClosedBoundeds σ) : Metric.IsClosedBounded (A : Set X) :=
  A.isClosedBounded'

theorem nonempty (A : ConvexClosedBoundeds σ) : (A : Set X).Nonempty := A.toClosedBoundeds.nonempty
theorem isClosed (A : ConvexClosedBoundeds σ) : IsClosed (A : Set X) := A.toClosedBoundeds.isClosed
theorem isBounded (A : ConvexClosedBoundeds σ) : Bornology.IsBounded (A : Set X) :=
  A.toClosedBoundeds.isBounded
theorem isConvexSet (A : ConvexClosedBoundeds σ) : σ.IsConvexSet (A : Set X) := A.isConvexSet'

theorem hausdorffEDist_ne_top (A B : ConvexClosedBoundeds σ) :
    Metric.hausdorffEDist (A : Set X) B ≠ ⊤ :=
  A.toClosedBoundeds.hausdorffEDist_ne_top B.toClosedBoundeds

/-- Hausdorff metric space structure on $CB(X)$. -/
instance instMetricSpace : MetricSpace (ConvexClosedBoundeds σ) where
  dist A B := Metric.hausdorffDist (A : Set X) B
  dist_self _ := by exact Metric.hausdorffDist_self_zero
  dist_comm _ _ := by exact Metric.hausdorffDist_comm
  dist_triangle A B _ := by exact Metric.hausdorffDist_triangle (A.hausdorffEDist_ne_top B)
  edist A B := Metric.hausdorffEDist (A : Set X) B
  edist_dist A B := by
    rw [Metric.hausdorffDist, ENNReal.ofReal_toReal (A.hausdorffEDist_ne_top B)]
  eq_of_dist_eq_zero {A B} h := by
    exact ConvexClosedBoundeds.ext <|
      (A.isClosed.hausdorffDist_zero_iff_eq B.isClosed (A.hausdorffEDist_ne_top B)).1 h

theorem dist_eq {A B : ConvexClosedBoundeds σ} :
    dist A B = Metric.hausdorffDist (A : Set X) B := by rfl

theorem edist_eq {A B : ConvexClosedBoundeds σ} :
    edist A B = Metric.hausdorffEDist (A : Set X) B := by rfl

theorem dist_eq_max_sSup_infDist (A B : ConvexClosedBoundeds σ) :
    dist A B =
      max (sSup ((fun a ↦ Metric.infDist a (B : Set X)) '' (A : Set X)))
        (sSup ((fun b ↦ Metric.infDist b (A : Set X)) '' (B : Set X))) :=
  Metric.ClosedBoundeds.dist_eq_max_sSup_infDist A.toClosedBoundeds B.toClosedBoundeds

theorem infDist_le_dist_of_mem {A B : ConvexClosedBoundeds σ} {x : X} (hx : x ∈ A) :
    Metric.infDist x (B : Set X) ≤ dist A B :=
  Metric.ClosedBoundeds.infDist_le_dist_of_mem (s := A.toClosedBoundeds) (t := B.toClosedBoundeds)
    hx

theorem exists_dist_lt_of_dist_lt {A B : ConvexClosedBoundeds σ} {x : X} {r : ℝ}
    (hx : x ∈ A) (h : dist A B < r) : ∃ y ∈ B, dist x y < r :=
  Metric.ClosedBoundeds.exists_dist_lt_of_dist_lt (s := A.toClosedBoundeds)
    (t := B.toClosedBoundeds) hx h

theorem mem_iff_infDist_zero (A : ConvexClosedBoundeds σ) {x : X} :
    x ∈ A ↔ Metric.infDist x (A : Set X) = 0 := A.toClosedBoundeds.mem_iff_infDist_zero

theorem isometry_toClosedBoundeds :
    Isometry (ConvexClosedBoundeds.toClosedBoundeds (σ := σ)) := by intro _ _; rfl

/-- The singleton $\{x\}$ as an element of $CB(X)$. -/
def singleton (x : X) : ConvexClosedBoundeds σ :=
  ⟨Metric.ClosedBoundeds.singleton x, σ.isConvexSet_singleton x⟩

theorem singleton_def (x : X) :
    singleton (σ := σ) x = ⟨Metric.ClosedBoundeds.singleton x, σ.isConvexSet_singleton x⟩ := by rfl

@[simp, grind =] theorem coe_singleton (x : X) :
    ((singleton (σ := σ) x : ConvexClosedBoundeds σ) : Set X) = {x} := by rfl

@[simp] theorem toClosedBoundeds_singleton (x : X) :
    (singleton (σ := σ) x).toClosedBoundeds = Metric.ClosedBoundeds.singleton x := by rfl

@[simp, grind =] theorem mem_singleton {x y : X} : x ∈ singleton (σ := σ) y ↔ x = y := by rfl

theorem singleton_injective : Function.Injective (singleton (σ := σ)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg SetLike.coe h)

@[simp] theorem singleton_inj {x y : X} : singleton (σ := σ) x = singleton (σ := σ) y ↔ x = y :=
  singleton_injective.eq_iff

@[simp] theorem dist_singleton (x y : X) :
    dist (singleton (σ := σ) x) (singleton (σ := σ) y) = dist x y :=
  Metric.ClosedBoundeds.dist_singleton x y

theorem isometry_singleton : Isometry (singleton (σ := σ)) :=
  fun _ _ ↦ Metric.hausdorffEDist_singleton

instance instNonempty [Nonempty X] : Nonempty (ConvexClosedBoundeds σ) :=
  ⟨singleton (Classical.arbitrary X)⟩

instance instNontrivial [Nontrivial X] : Nontrivial (ConvexClosedBoundeds σ) :=
  singleton_injective.nontrivial

/-- Package $\overline{\mathrm{co}}(Z)$ of a nonempty bounded set $Z$ under a conical bicombing as
an element of $CB(X)$. -/
def ofClosedConvexHull (hcon : σ.IsConical) {Z : Set X} (hZne : Z.Nonempty)
    (hZbdd : Bornology.IsBounded Z) : ConvexClosedBoundeds σ :=
  ⟨⟨σ.closedConvexHull Z,
      ⟨hZne.mono (σ.subset_closedConvexHull Z), σ.isClosed_closedConvexHull Z,
        hcon.isBounded_closedConvexHull hZbdd⟩⟩,
    σ.isConvexSet_closedConvexHull Z⟩

@[simp, grind =] theorem coe_ofClosedConvexHull (hcon : σ.IsConical) {Z : Set X}
    (hZne : Z.Nonempty) (hZbdd : Bornology.IsBounded Z) :
    ((ofClosedConvexHull hcon hZne hZbdd : ConvexClosedBoundeds σ) : Set X) =
      σ.closedConvexHull Z := by rfl

@[simp, grind =] theorem mem_ofClosedConvexHull {hcon : σ.IsConical} {Z : Set X}
    {hZne : Z.Nonempty} {hZbdd : Bornology.IsBounded Z} {x : X} :
    x ∈ ofClosedConvexHull hcon hZne hZbdd ↔ x ∈ σ.closedConvexHull Z := by rfl

end ConvexClosedBoundeds

/-- The hyperspace $CK(X)$ of nonempty, compact, $\sigma$-convex subsets of a metric space $X$
equipped with a geodesic bicombing $\sigma$. -/
structure ConvexNonemptyCompacts {X : Type*} [MetricSpace X] (σ : GeodesicBicombing X)
    extends TopologicalSpace.NonemptyCompacts X where
  /-- The underlying carrier is $\sigma$-convex. -/
  isConvexSet' : σ.IsConvexSet carrier

namespace ConvexNonemptyCompacts

variable {X : Type*} [MetricSpace X] {σ : GeodesicBicombing X}

instance instSetLike : SetLike (ConvexNonemptyCompacts σ) X where
  coe A := A.carrier
  coe_injective A B h := by obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := A; obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := B; congr

instance instPartialOrder : PartialOrder (ConvexNonemptyCompacts σ) :=
  .ofSetLike (ConvexNonemptyCompacts σ)

@[ext] protected theorem ext {A B : ConvexNonemptyCompacts σ} (h : (A : Set X) = B) : A = B :=
  SetLike.ext' h

@[simp] theorem coe_toNonemptyCompacts (A : ConvexNonemptyCompacts σ) :
    (A.toNonemptyCompacts : Set X) = (A : Set X) := by rfl

@[simp] theorem mem_toNonemptyCompacts {A : ConvexNonemptyCompacts σ} {x : X} :
    x ∈ A.toNonemptyCompacts ↔ x ∈ A := by rfl

theorem toNonemptyCompacts_injective :
    Function.Injective (ConvexNonemptyCompacts.toNonemptyCompacts (σ := σ)) :=
  fun _ _ h ↦ ConvexNonemptyCompacts.ext
    (congrArg (SetLike.coe : TopologicalSpace.NonemptyCompacts X → Set X) h)

@[simp] theorem coe_mk (A : TopologicalSpace.NonemptyCompacts X) (h : σ.IsConvexSet A) :
    ((mk A h : ConvexNonemptyCompacts σ) : Set X) = (A : Set X) := by rfl

theorem carrier_eq_coe (A : ConvexNonemptyCompacts σ) : A.carrier = (A : Set X) := by rfl

theorem mem_coe {A : ConvexNonemptyCompacts σ} {x : X} : x ∈ (A : Set X) ↔ x ∈ A := by rfl

theorem nonempty (A : ConvexNonemptyCompacts σ) : (A : Set X).Nonempty :=
  A.toNonemptyCompacts.nonempty
theorem isCompact (A : ConvexNonemptyCompacts σ) : IsCompact (A : Set X) :=
  A.toNonemptyCompacts.isCompact
theorem isClosed (A : ConvexNonemptyCompacts σ) : IsClosed (A : Set X) := A.isCompact.isClosed
theorem isBounded (A : ConvexNonemptyCompacts σ) : Bornology.IsBounded (A : Set X) :=
  A.isCompact.isBounded
theorem isConvexSet (A : ConvexNonemptyCompacts σ) : σ.IsConvexSet (A : Set X) := A.isConvexSet'

theorem hausdorffEDist_ne_top (A B : ConvexNonemptyCompacts σ) :
    Metric.hausdorffEDist (A : Set X) B ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty A.isBounded B.isBounded

/-- Hausdorff metric space structure on $CK(X)$. -/
instance instMetricSpace : MetricSpace (ConvexNonemptyCompacts σ) where
  dist A B := Metric.hausdorffDist (A : Set X) B
  dist_self _ := by exact Metric.hausdorffDist_self_zero
  dist_comm _ _ := by exact Metric.hausdorffDist_comm
  dist_triangle A B _ := by exact Metric.hausdorffDist_triangle (A.hausdorffEDist_ne_top B)
  edist A B := Metric.hausdorffEDist (A : Set X) B
  edist_dist A B := by
    rw [Metric.hausdorffDist, ENNReal.ofReal_toReal (A.hausdorffEDist_ne_top B)]
  eq_of_dist_eq_zero {A B} h := by
    exact ConvexNonemptyCompacts.ext <|
      (A.isClosed.hausdorffDist_zero_iff_eq B.isClosed (A.hausdorffEDist_ne_top B)).1 h

theorem dist_eq {A B : ConvexNonemptyCompacts σ} :
    dist A B = Metric.hausdorffDist (A : Set X) B := by rfl

theorem edist_eq {A B : ConvexNonemptyCompacts σ} :
    edist A B = Metric.hausdorffEDist (A : Set X) B := by rfl

theorem isometry_toNonemptyCompacts :
    Isometry (ConvexNonemptyCompacts.toNonemptyCompacts (σ := σ)) := by intro _ _; rfl

/-- Canonical inclusion $CK(X) \hookrightarrow CB(X)$. -/
def toConvexClosedBoundeds (A : ConvexNonemptyCompacts σ) : ConvexClosedBoundeds σ :=
  ⟨A.toNonemptyCompacts.toClosedBoundeds, A.isConvexSet⟩

theorem toConvexClosedBoundeds_def (A : ConvexNonemptyCompacts σ) :
    A.toConvexClosedBoundeds = ⟨A.toNonemptyCompacts.toClosedBoundeds, A.isConvexSet⟩ := by rfl

@[simp] theorem coe_toConvexClosedBoundeds (A : ConvexNonemptyCompacts σ) :
    (A.toConvexClosedBoundeds : Set X) = (A : Set X) := by rfl

@[simp] theorem mem_toConvexClosedBoundeds {A : ConvexNonemptyCompacts σ} {x : X} :
    x ∈ A.toConvexClosedBoundeds ↔ x ∈ A := by rfl

theorem toConvexClosedBoundeds_injective :
    Function.Injective (toConvexClosedBoundeds (σ := σ)) :=
  fun _ _ h ↦ ConvexNonemptyCompacts.ext
    (congrArg (SetLike.coe : ConvexClosedBoundeds σ → Set X) h)

theorem isometry_toConvexClosedBoundeds :
    Isometry (toConvexClosedBoundeds (σ := σ)) := by intro _ _; rfl

/-- The singleton $\{x\}$ as an element of $CK(X)$. -/
def singleton (x : X) : ConvexNonemptyCompacts σ :=
  ⟨⟨⟨{x}, isCompact_singleton⟩, singleton_nonempty x⟩, σ.isConvexSet_singleton x⟩

theorem singleton_def (x : X) :
    singleton (σ := σ) x =
      ⟨⟨⟨{x}, isCompact_singleton⟩, singleton_nonempty x⟩, σ.isConvexSet_singleton x⟩ := by rfl

@[simp, grind =] theorem coe_singleton (x : X) :
    ((singleton (σ := σ) x : ConvexNonemptyCompacts σ) : Set X) = {x} := by rfl

@[simp, grind =] theorem mem_singleton {x y : X} : x ∈ singleton (σ := σ) y ↔ x = y := by rfl

theorem singleton_injective : Function.Injective (singleton (σ := σ)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg SetLike.coe h)

@[simp] theorem singleton_inj {x y : X} : singleton (σ := σ) x = singleton (σ := σ) y ↔ x = y :=
  singleton_injective.eq_iff

@[simp] theorem dist_singleton (x y : X) :
    dist (singleton (σ := σ) x) (singleton (σ := σ) y) = dist x y := by
  rw [dist_eq, coe_singleton, coe_singleton, Metric.hausdorffDist_singleton]

theorem isometry_singleton : Isometry (singleton (σ := σ)) :=
  fun _ _ ↦ Metric.hausdorffEDist_singleton

instance instNonempty [Nonempty X] : Nonempty (ConvexNonemptyCompacts σ) :=
  ⟨singleton (Classical.arbitrary X)⟩

instance instNontrivial [Nontrivial X] : Nontrivial (ConvexNonemptyCompacts σ) :=
  singleton_injective.nontrivial

end ConvexNonemptyCompacts

/-! ### Closed $\varepsilon$-Thickenings, Nonexpansive Hulls, and Hausdorff Distance Identities -/

namespace GeodesicBicombing

section Cthickening

variable {X : Type*} [MetricSpace X]

/-- Under a conical bicombing, point-to-set distance to a $\sigma$-convex set $B$ satisfies
$d(\sigma(x_1, x_2, t), B) \le (1 - t)\, d(x_1, B) + t\, d(x_2, B)$. -/
theorem IsConical.infDist_apply_le {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {B : Set X} (hB : σ.IsConvexSet B) (x₁ x₂ : X) (t : unitInterval) :
    Metric.infDist (σ x₁ x₂ t) B ≤
      (1 - (t : ℝ)) * Metric.infDist x₁ B + (t : ℝ) * Metric.infDist x₂ B := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨b₁, hb₁, hxb₁⟩ := (Metric.infDist_lt_iff hBne).1
      (lt_add_of_pos_right (Metric.infDist x₁ B) hδ)
    obtain ⟨b₂, hb₂, hxb₂⟩ := (Metric.infDist_lt_iff hBne).1
      (lt_add_of_pos_right (Metric.infDist x₂ B) hδ)
    calc
      Metric.infDist (σ x₁ x₂ t) B
        ≤ dist (σ x₁ x₂ t) (σ b₁ b₂ t) := Metric.infDist_le_dist_of_mem (hB hb₁ hb₂ t)
      _ ≤ (1 - (t : ℝ)) * dist x₁ b₁ + (t : ℝ) * dist x₂ b₂ := hcon x₁ x₂ b₁ b₂ t
      _ ≤ (1 - (t : ℝ)) * (Metric.infDist x₁ B + δ) +
            (t : ℝ) * (Metric.infDist x₂ B + δ) := by
        gcongr
        · exact unitInterval.one_sub_nonneg t
        · exact t.2.1
      _ = (1 - (t : ℝ)) * Metric.infDist x₁ B + (t : ℝ) * Metric.infDist x₂ B + δ := by ring

/-- Under a conical bicombing, the closed $\varepsilon$-neighborhood `Metric.cthickening ε B` of
any $\sigma$-convex set $B$ is $\sigma$-convex. -/
theorem IsConical.isConvexSet_cthickening {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (ε : ℝ) {B : Set X} (hB : σ.IsConvexSet B) : σ.IsConvexSet (Metric.cthickening ε B) := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  · rw [← Metric.cthickening_max_zero ε B]
    set r : ℝ := max 0 ε
    have hr : 0 ≤ r := le_max_left 0 ε
    intro x₁ hx₁ x₂ hx₂ t
    rw [Metric.mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le
      (Metric.infEDist_ne_top hBne) hr, ← Metric.infDist] at hx₁ hx₂ ⊢
    calc
      Metric.infDist (σ x₁ x₂ t) B
        ≤ (1 - (t : ℝ)) * Metric.infDist x₁ B + (t : ℝ) * Metric.infDist x₂ B :=
          hcon.infDist_apply_le hB x₁ x₂ t
      _ ≤ (1 - (t : ℝ)) * r + (t : ℝ) * r := by
        gcongr
        · exact unitInterval.one_sub_nonneg t
        · exact t.2.1
      _ = r := by ring

end Cthickening

end GeodesicBicombing

section HausdorffLemmas

variable {X : Type*} [MetricSpace X]

/-- Taking the closed $\sigma$-convex hull of $Z$ under a conical bicombing preserves the supremum
of extended point-to-set distances to any $\sigma$-convex set $C$. -/
theorem iSup_infEDist_closedConvexHull_eq {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (Z : Set X) {C : Set X} (hC : σ.IsConvexSet C) :
    (⨆ z ∈ σ.closedConvexHull Z, Metric.infEDist z C) = ⨆ z ∈ Z, Metric.infEDist z C := by
  refine le_antisymm ?_ (iSup_le_iSup_of_subset (σ.subset_closedConvexHull Z))
  set R : ℝ≥0∞ := ⨆ z ∈ Z, Metric.infEDist z C
  rcases eq_or_ne R ⊤ with htop | hfin
  · exact htop ▸ le_top
  · have hZ_sub : Z ⊆ Metric.cthickening R.toReal C := fun z hz ↦ by
      rw [Metric.mem_cthickening_iff, ENNReal.ofReal_toReal hfin]
      exact le_iSup₂ (f := fun y _ ↦ Metric.infEDist y C) z hz
    have hhull_sub : σ.closedConvexHull Z ⊆ Metric.cthickening R.toReal C :=
      GeodesicBicombing.closedConvexHull_min hZ_sub Metric.isClosed_cthickening
        (hcon.isConvexSet_cthickening R.toReal hC)
    refine iSup₂_le fun z hz ↦ ?_
    have hmem := hhull_sub hz
    rwa [Metric.mem_cthickening_iff, ENNReal.ofReal_toReal hfin] at hmem

private lemma toReal_iSup₂_infEDist_eq_sSup_of_bounded {Z C : Set X} (hZne : Z.Nonempty)
    (hZbdd : Bornology.IsBounded Z) (hCne : C.Nonempty) :
    (⨆ z ∈ Z, Metric.infEDist z C).toReal = sSup ((fun z ↦ Metric.infDist z C) '' Z) := by
  obtain ⟨z₀, hz₀⟩ := hZne
  obtain ⟨c₀, hc₀⟩ := hCne
  obtain ⟨r, hr⟩ := hZbdd.subset_closedBall c₀
  have hfin : (⨆ z ∈ Z, Metric.infEDist z C) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := r)) (iSup₂_le fun z hz ↦ ?_)
    exact (Metric.infEDist_le_edist_of_mem hc₀).trans <|
      (edist_dist z c₀).trans_le (ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 (hr hz)))
  set S : Set ℝ := (fun z ↦ Metric.infDist z C) '' Z
  have hle_sup : ∀ z ∈ Z, Metric.infEDist z C ≤ ⨆ y ∈ Z, Metric.infEDist y C :=
    fun z hz ↦ le_iSup₂ (f := fun y _ ↦ Metric.infEDist y C) z hz
  have hbdd : BddAbove S := ⟨(⨆ y ∈ Z, Metric.infEDist y C).toReal, fun _ ⟨z, hz, hzeq⟩ ↦
    hzeq ▸ ENNReal.toReal_mono hfin (hle_sup z hz)⟩
  have hS_le : sSup S ≤ (⨆ z ∈ Z, Metric.infEDist z C).toReal :=
    csSup_le ⟨Metric.infDist z₀ C, z₀, hz₀, rfl⟩ fun _ ⟨z, hz, hzeq⟩ ↦
      hzeq ▸ ENNReal.toReal_mono hfin (hle_sup z hz)
  have hS_nonneg : 0 ≤ sSup S := Metric.infDist_nonneg.trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal hS_nonneg <| iSup₂_le fun z hz ↦ ?_) hS_le
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨c₀, hc₀⟩)]
  exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨z, hz, rfl⟩)

/-- Real-valued directed-distance identity: for any nonempty bounded set $Z$ and nonempty
$\sigma$-convex set $C$ under a conical bicombing,
$\sup_{z \in \overline{\mathrm{co}}(Z)} d(z, C) = \sup_{z \in Z} d(z, C)$. -/
theorem sSup_infDist_closedConvexHull_eq {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {Z C : Set X} (hZne : Z.Nonempty) (hZbdd : Bornology.IsBounded Z)
    (hCne : C.Nonempty) (hC : σ.IsConvexSet C) :
    sSup ((fun z ↦ Metric.infDist z C) '' σ.closedConvexHull Z) =
      sSup ((fun z ↦ Metric.infDist z C) '' Z) := by
  rw [← toReal_iSup₂_infEDist_eq_sSup_of_bounded (hZne.mono (σ.subset_closedConvexHull Z))
    (hcon.isBounded_closedConvexHull hZbdd) hCne,
    ← toReal_iSup₂_infEDist_eq_sSup_of_bounded hZne hZbdd hCne,
    iSup_infEDist_closedConvexHull_eq hcon Z hC]

/-- Extended Hausdorff distance between closed $\sigma$-convex hulls does not exceed the extended
Hausdorff distance between the original sets, for arbitrary $A, B \subseteq X$. -/
theorem hausdorffEDist_closedConvexHull_le {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B : Set X) :
    Metric.hausdorffEDist (σ.closedConvexHull A) (σ.closedConvexHull B) ≤
      Metric.hausdorffEDist A B := by
  rw [Metric.hausdorffEDist_def, Metric.hausdorffEDist_def,
    iSup_infEDist_closedConvexHull_eq hcon A (σ.isConvexSet_closedConvexHull B),
    iSup_infEDist_closedConvexHull_eq hcon B (σ.isConvexSet_closedConvexHull A)]
  exact sup_le_sup (iSup₂_mono fun _ _ ↦ Metric.infEDist_anti (σ.subset_closedConvexHull B))
    (iSup₂_mono fun _ _ ↦ Metric.infEDist_anti (σ.subset_closedConvexHull A))

/-- Real Hausdorff distance between closed $\sigma$-convex hulls does not exceed the Hausdorff
distance between the original nonempty bounded sets. -/
theorem hausdorffDist_closedConvexHull_le {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist (σ.closedConvexHull A) (σ.closedConvexHull B) ≤
      Metric.hausdorffDist A B :=
  ENNReal.toReal_mono
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd)
    (hausdorffEDist_closedConvexHull_le hcon A B)

/-- The closed $\sigma$-convex hull operator $\overline{\mathrm{co}} : B(X) \to CB(X)$ induced by a
conical bicombing. -/
def closedConvexHullMap {σ : GeodesicBicombing X} (hcon : σ.IsConical) :
    Metric.ClosedBoundeds X → ConvexClosedBoundeds σ :=
  fun A ↦ ConvexClosedBoundeds.ofClosedConvexHull hcon A.nonempty A.isBounded

theorem closedConvexHullMap_def {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A : Metric.ClosedBoundeds X) :
    closedConvexHullMap hcon A =
      ConvexClosedBoundeds.ofClosedConvexHull hcon A.nonempty A.isBounded := by rfl

@[simp, grind =] theorem coe_closedConvexHullMap {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A : Metric.ClosedBoundeds X) :
    ((closedConvexHullMap hcon A : ConvexClosedBoundeds σ) : Set X) =
      σ.closedConvexHull A := by rfl

@[simp] theorem closedConvexHullMap_toClosedBoundeds {σ : GeodesicBicombing X}
    (hcon : σ.IsConical) (A : ConvexClosedBoundeds σ) :
    closedConvexHullMap hcon A.toClosedBoundeds = A :=
  ConvexClosedBoundeds.ext (A.isConvexSet.closedConvexHull_eq A.isClosed)

/-- Under a conical bicombing, the closed $\sigma$-convex hull map
$\overline{\mathrm{co}} : B(X) \to CB(X)$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_closedConvexHullMap {σ : GeodesicBicombing X} (hcon : σ.IsConical) :
    LipschitzWith 1 (closedConvexHullMap hcon) :=
  LipschitzWith.of_edist_le fun A B ↦ hausdorffEDist_closedConvexHull_le hcon A B

/-- One-sided equivalence between the infimum of positive closed-thickening radii and the supremum
of extended point-to-set distances:
$\inf\{\varepsilon > 0 : B \subseteq N_\varepsilon(A)\} = \sup_{b \in B} d(b, A)$. -/
theorem iInf_cthickening_eq_iSup_infEDist (A B : Set X) :
    (⨅ (ε : ℝ) (_ : 0 < ε) (_ : B ⊆ Metric.cthickening ε A), ENNReal.ofReal ε) =
      ⨆ b ∈ B, Metric.infEDist b A := by
  set R : ℝ≥0∞ := ⨆ b ∈ B, Metric.infEDist b A
  refine le_antisymm ?_ (le_iInf₂ fun ε _ ↦ le_iInf fun hBA ↦ iSup₂_le fun b hb ↦ hBA hb)
  rcases eq_or_ne R ⊤ with htop | hfin
  · exact htop ▸ le_top
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    set ε : ℝ := R.toReal + (η : ℝ)
    have hε_pos : 0 < ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.2 hη)
    have hBA : B ⊆ Metric.cthickening ε A := fun b hb ↦ by
      rw [Metric.mem_cthickening_iff]
      exact (le_iSup₂ (f := fun y _ ↦ Metric.infEDist y A) b hb).trans <|
        (ENNReal.ofReal_toReal hfin).symm.trans_le
          (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right η.2))
    calc
      (⨅ (r : ℝ) (_ : 0 < r) (_ : B ⊆ Metric.cthickening r A), ENNReal.ofReal r)
        ≤ ENNReal.ofReal ε := iInf₂_le_of_le ε hε_pos (iInf_le _ hBA)
      _ = ENNReal.ofReal R.toReal + ENNReal.ofReal (η : ℝ) :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg η.2
      _ = R + η := by rw [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_coe_nnreal]

/-- Equivalence of the two-sided closed-thickening infimum and the minimax formula in extended
reals, valid for arbitrary subsets $A, B \subseteq X$. -/
theorem hausdorffEDist_eq_iInf_cthickening (A B : Set X) :
    (⨅ (ε : ℝ) (_ : 0 < ε) (_ : A ⊆ Metric.cthickening ε B ∧ B ⊆ Metric.cthickening ε A),
        ENNReal.ofReal ε) =
      max (⨆ a ∈ A, Metric.infEDist a B) (⨆ b ∈ B, Metric.infEDist b A) := by
  set M : ℝ≥0∞ := max (⨆ a ∈ A, Metric.infEDist a B) (⨆ b ∈ B, Metric.infEDist b A)
  refine le_antisymm ?_ (le_iInf₂ fun ε _ ↦ le_iInf fun h ↦ max_le
    (iSup₂_le fun a ha ↦ h.1 ha) (iSup₂_le fun b hb ↦ h.2 hb))
  rcases eq_or_ne M ⊤ with htop | hfin
  · exact htop ▸ le_top
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    set ε : ℝ := M.toReal + (η : ℝ)
    have hε_pos : 0 < ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.2 hη)
    have hM_le : M ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right η.2)
    have hAB : A ⊆ Metric.cthickening ε B ∧ B ⊆ Metric.cthickening ε A :=
      ⟨fun a ha ↦ ((le_iSup₂ (f := fun x _ ↦ Metric.infEDist x B) a ha).trans
        (le_max_left _ _)).trans hM_le,
       fun b hb ↦ ((le_iSup₂ (f := fun y _ ↦ Metric.infEDist y A) b hb).trans
        (le_max_right _ _)).trans hM_le⟩
    calc
      (⨅ (r : ℝ) (_ : 0 < r) (_ : A ⊆ Metric.cthickening r B ∧ B ⊆ Metric.cthickening r A),
          ENNReal.ofReal r)
        ≤ ENNReal.ofReal ε := iInf₂_le_of_le ε hε_pos (iInf_le _ hAB)
      _ = ENNReal.ofReal M.toReal + ENNReal.ofReal (η : ℝ) :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg η.2
      _ = M + η := by rw [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_coe_nnreal]

/-- Extended Hausdorff distance equals the infimum of positive closed-thickening radii for
arbitrary $A, B \subseteq X$. -/
theorem hausdorffEDist_eq_iInf_cthickening' (A B : Set X) :
    Metric.hausdorffEDist A B =
      ⨅ (ε : ℝ) (_ : 0 < ε) (_ : A ⊆ Metric.cthickening ε B ∧ B ⊆ Metric.cthickening ε A),
        ENNReal.ofReal ε := by
  rw [hausdorffEDist_eq_iInf_cthickening, Metric.hausdorffEDist_def]

/-- Minimax representation of real Hausdorff distance for nonempty bounded subsets $A, B$. -/
theorem hausdorffDist_eq_max_sSup_infDist {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist A B =
      max (sSup ((fun a ↦ Metric.infDist a B) '' A))
        (sSup ((fun b ↦ Metric.infDist b A) '' B)) := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd
  rw [Metric.hausdorffDist, Metric.hausdorffEDist_def] at *
  have hfin1 : ⨆ a ∈ A, Metric.infEDist a B ≠ ⊤ := ne_top_of_le_ne_top hfin le_sup_left
  have hfin2 : ⨆ b ∈ B, Metric.infEDist b A ≠ ⊤ := ne_top_of_le_ne_top hfin le_sup_right
  rw [ENNReal.toReal_max hfin1 hfin2,
    toReal_iSup₂_infEDist_eq_sSup_of_bounded hAne hAbdd hBne,
    toReal_iSup₂_infEDist_eq_sSup_of_bounded hBne hBbdd hAne]

/-- Real Hausdorff distance between nonempty bounded subsets $A, B \subseteq X$ equals the infimum
of positive closed-thickening radii. -/
theorem hausdorffDist_eq_sInf_cthickening {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist A B =
      sInf {ε : ℝ | 0 < ε ∧ A ⊆ Metric.cthickening ε B ∧ B ⊆ Metric.cthickening ε A} := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd
  set S : Set ℝ := {ε : ℝ | 0 < ε ∧ A ⊆ Metric.cthickening ε B ∧ B ⊆ Metric.cthickening ε A}
  have hmem_add : ∀ δ : ℝ, 0 < δ → Metric.hausdorffDist A B + δ ∈ S := fun δ hδ ↦ by
    have hpos : 0 < Metric.hausdorffDist A B + δ :=
      add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg hδ
    refine ⟨hpos, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [Metric.mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le
        (Metric.infEDist_ne_top hBne) hpos.le, ← Metric.infDist]
      exact (Metric.infDist_le_hausdorffDist_of_mem ha hfin).trans (le_add_of_nonneg_right hδ.le)
    · rw [Metric.mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le
        (Metric.infEDist_ne_top hAne) hpos.le, ← Metric.infDist, Metric.hausdorffDist_comm]
      have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
      exact (Metric.infDist_le_hausdorffDist_of_mem hb hfin').trans (le_add_of_nonneg_right hδ.le)
  have hSne : S.Nonempty := ⟨Metric.hausdorffDist A B + 1, hmem_add 1 one_pos⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hε ↦ hε.1.le⟩
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ ↦ csInf_le hSbdd (hmem_add δ hδ))
  refine le_csInf hSne fun ε ⟨hε, hAB, hBA⟩ ↦
    Metric.hausdorffDist_le_of_infDist hε.le (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · have hmem := hAB ha
    rwa [Metric.mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le
      (Metric.infEDist_ne_top hBne) hε.le, ← Metric.infDist] at hmem
  · have hmem := hBA hb
    rwa [Metric.mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le
      (Metric.infEDist_ne_top hAne) hε.le, ← Metric.infDist] at hmem

/-- On `Metric.ClosedBoundeds X`, the Hausdorff distance equals the infimum of positive
closed-thickening radii. -/
theorem dist_closedBoundeds_eq_sInf_cthickening (A B : Metric.ClosedBoundeds X) :
    dist A B =
      sInf {ε : ℝ | 0 < ε ∧ (A : Set X) ⊆ Metric.cthickening ε B ∧
        (B : Set X) ⊆ Metric.cthickening ε A} :=
  hausdorffDist_eq_sInf_cthickening A.nonempty B.nonempty A.isBounded B.isBounded

/-- Equivalence of the closed-thickening infimum and the minimax formula on
`Metric.ClosedBoundeds X`. -/
theorem sInf_cthickening_eq_max_sSup_infDist (A B : Metric.ClosedBoundeds X) :
    sInf {ε : ℝ | 0 < ε ∧ (A : Set X) ⊆ Metric.cthickening ε B ∧
        (B : Set X) ⊆ Metric.cthickening ε A} =
      max (sSup ((fun a ↦ Metric.infDist a B) '' (A : Set X)))
        (sSup ((fun b ↦ Metric.infDist b A) '' (B : Set X))) := by
  rw [← dist_closedBoundeds_eq_sInf_cthickening, Metric.ClosedBoundeds.dist_eq_max_sSup_infDist]

end HausdorffLemmas

end Papers.arxiv_2106_12681
