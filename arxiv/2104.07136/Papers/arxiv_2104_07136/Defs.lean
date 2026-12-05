module

/- Source paper attribution (adapted work):
   Adapted from: Alirio Gómez Gómez and Pedro L. Kaufmann,
   "On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$",
   arXiv:2104.07136 (2021-04-14), https://arxiv.org/abs/2104.07136.
   Copyright (c) 2021 Alirio Gómez Gómez and Pedro L. Kaufmann, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2104_07136.VCDimension

/-!
# $\ell_\infty^d$ Balls, Degenerate Balls, and Rectangular Hulls

Foundational geometric carriers and concept classes for Alirio Gómez Gómez and Pedro L. Kaufmann,
*On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$*
(`arxiv.tex`, arXiv:2104.07136).

## Main declarations

- `Papers.arxiv_2104_07136.LinftySpace`: the space $\ell_\infty^d$, modeled as
  `PiLp ⊤ (fun _ : Fin d ↦ ℝ)`.
- `Papers.arxiv_2104_07136.linftyBallClass`: the concept class $\mathcal{C}_d$ of closed balls
  in $\ell_\infty^d$ (equivalently, axis-parallel closed cubes), with membership, cube, product-of-
  intervals, topological/convexity properties, and radius-convention invariance for `vcDim`.
- `Papers.arxiv_2104_07136.IsClosedUnboundedInterval`,
  `Papers.arxiv_2104_07136.IsDegenerateBall`,
  `Papers.arxiv_2104_07136.degenerateBallClass`,
  `Papers.arxiv_2104_07136.degenerateBallClassContaining`,
  `Papers.arxiv_2104_07136.degenerateBallZeroClass`: closed unbounded intervals in $\mathbb{R}$
  (closed left rays, closed right rays, and $\mathbb{R}$), degenerate $\ell_\infty^d$ balls
  $\mathcal{D}_d$, and containing subclasses $\mathcal{D}_d^F$ and $\mathcal{D}_d^0$, together
  with closure and coordinate-permutation invariance APIs.
- `Papers.arxiv_2104_07136.rectHull`: the rectangular hull $\Box\text{-}\mathrm{hull}(S)$ of
  $S \subseteq \ell_\infty^d$, with interval characterizations for compact/bounded/finite sets,
  $\mathcal{D}_d^F$ preservation, and shattering obstructions.

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 1 (Introduction): `LinftySpace`, `linftyBallClass` ($\mathcal{C}_d$),
  `IsClosedUnboundedInterval`, `IsDegenerateBall`, `degenerateBallClass` ($\mathcal{D}_d$),
  `degenerateBallClassContaining` ($\mathcal{D}_d^F$),
  `degenerateBallZeroClass` ($\mathcal{D}_d^0$).
- Section 2 (Proof of main results): `rectHull` ($\Box\text{-}\mathrm{hull}(S)$),
  `degenerateBallClassContaining_closure`,
  `degenerateBallClassContaining_closure_rectHull`,
  `not_shattersSet_degenerateBallClass_of_mem_rectHull_sdiff`, and permutation invariance
  (`shattersSet_linftyBallClass_congrLeft`, `shattersSet_degenerateBallClass_congrLeft`,
  `shattersSet_degenerateBallZeroClass_congrLeft`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. $\ell_\infty^d$ Space and Closed Cubes (`linftyBallClass`) -/

section LinftyBalls

/-- The $d$-dimensional real vector space equipped with the $\ell_\infty$ norm,
modeled as `PiLp ⊤ (fun _ : Fin d ↦ ℝ)`. -/
abbrev LinftySpace (d : ℕ) := PiLp ⊤ (fun _ : Fin d ↦ ℝ)

/-- Concept class $\mathcal{C}_d$ of closed balls in $\ell_\infty^d$ with nonnegative radius. -/
def linftyBallClass (d : ℕ) : Set (Set (LinftySpace d)) :=
  { C | ∃ (c : LinftySpace d) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C }

/-- Definitional expansion of `linftyBallClass`. -/
lemma linftyBallClass_def (d : ℕ) :
    linftyBallClass d =
      { C | ∃ (c : LinftySpace d) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C } :=
  rfl

/-- Membership characterization for `linftyBallClass`. -/
@[simp, grind =]
theorem mem_linftyBallClass_iff {d : ℕ} {C : Set (LinftySpace d)} :
    C ∈ linftyBallClass d ↔ ∃ (c : LinftySpace d) (r : ℝ), 0 ≤ r ∧ Metric.closedBall c r = C :=
  Iff.rfl

/-- Every closed ball in $\ell_\infty^d$ of nonnegative radius belongs to `linftyBallClass d`. -/
theorem closedBall_mem_linftyBallClass {d : ℕ} (c : LinftySpace d) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall c r ∈ linftyBallClass d :=
  ⟨c, r, hr, rfl⟩

/-- The concept class `linftyBallClass d` is nonempty for every dimension `d`. -/
theorem linftyBallClass_nonempty (d : ℕ) : (linftyBallClass d).Nonempty :=
  ⟨Metric.closedBall 0 0, closedBall_mem_linftyBallClass 0 le_rfl⟩

/-- Coordinatewise absolute-difference characterization of closed balls in $\ell_\infty^d$ for
nonnegative radii `0 ≤ r`. -/
theorem mem_closedBall_linfty_iff {d : ℕ} {c x : LinftySpace d} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔ ∀ i : Fin d, |x i - c i| ≤ r := by
  rw [Metric.mem_closedBall, PiLp.dist_eq_iSup]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hr]
  · have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [ciSup_le_iff (Finite.bddAbove_range _)]
    simp_rw [Real.dist_eq]

/-- Coordinatewise interval characterization of closed balls in $\ell_\infty^d$ for nonnegative
radii `0 ≤ r`. -/
theorem mem_closedBall_linfty_iff_Icc {d : ℕ} {c x : LinftySpace d} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔ ∀ i : Fin d, x i ∈ Set.Icc (c i - r) (c i + r) := by
  rw [mem_closedBall_linfty_iff hr]
  refine forall_congr' fun i ↦ ?_
  rw [abs_sub_le_iff, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Equivalence between `linftyBallClass d` and axis-parallel closed cubes
$\prod_{i=1}^d [c_i - r, c_i + r]$ with $r \ge 0$. -/
theorem mem_linftyBallClass_iff_cube {d : ℕ} {C : Set (LinftySpace d)} :
    C ∈ linftyBallClass d ↔
      ∃ (c : Fin d → ℝ) (r : ℝ), 0 ≤ r ∧ C = { x | ∀ i, x i ∈ Set.Icc (c i - r) (c i + r) } := by
  constructor
  · rintro ⟨c, r, hr, rfl⟩
    refine ⟨fun i ↦ c i, r, hr, ?_⟩
    ext x
    exact mem_closedBall_linfty_iff_Icc hr
  · rintro ⟨c, r, hr, rfl⟩
    refine ⟨WithLp.toLp ⊤ c, r, hr, ?_⟩
    ext x
    rw [mem_closedBall_linfty_iff_Icc hr]
    simp

/-- Product-of-intervals characterization of `linftyBallClass d`: a set belongs to
`linftyBallClass d` iff it is a box $\prod_{i=1}^d [a_i, b_i]$ with common side length
$b_i - a_i = s \ge 0$. -/
theorem mem_linftyBallClass_iff_prod_Icc {d : ℕ} {C : Set (LinftySpace d)} :
    C ∈ linftyBallClass d ↔
      ∃ (a b : Fin d → ℝ) (s : ℝ),
        0 ≤ s ∧ (∀ i, b i - a i = s) ∧ C = { x | ∀ i, x i ∈ Set.Icc (a i) (b i) } := by
  rw [mem_linftyBallClass_iff_cube]
  constructor
  · rintro ⟨c, r, hr, rfl⟩
    refine ⟨fun i ↦ c i - r, fun i ↦ c i + r, 2 * r, by linarith, fun i ↦ by ring, rfl⟩
  · rintro ⟨a, b, s, hs, hlen, rfl⟩
    refine ⟨fun i ↦ (a i + b i) / 2, s / 2, by linarith, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    refine forall_congr' fun i ↦ ?_
    have hi := hlen i
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every member of `linftyBallClass d` is closed. -/
theorem isClosed_of_mem_linftyBallClass {d : ℕ} {C : Set (LinftySpace d)}
    (hC : C ∈ linftyBallClass d) : IsClosed C := by
  obtain ⟨c, r, _, rfl⟩ := hC
  exact Metric.isClosed_closedBall

/-- Every member of `linftyBallClass d` is convex over `ℝ`. -/
theorem convex_of_mem_linftyBallClass {d : ℕ} {C : Set (LinftySpace d)}
    (hC : C ∈ linftyBallClass d) : Convex ℝ C := by
  obtain ⟨c, r, _, rfl⟩ := hC
  exact convex_closedBall c r

/-- Every member of `linftyBallClass d` is nonempty. -/
theorem nonempty_of_mem_linftyBallClass {d : ℕ} {C : Set (LinftySpace d)}
    (hC : C ∈ linftyBallClass d) : C.Nonempty := by
  obtain ⟨c, r, hr, rfl⟩ := hC
  exact Metric.nonempty_closedBall.mpr hr

/-- Every member of `linftyBallClass d` is bounded. -/
theorem isBounded_of_mem_linftyBallClass {d : ℕ} {C : Set (LinftySpace d)}
    (hC : C ∈ linftyBallClass d) : Bornology.IsBounded C := by
  obtain ⟨c, r, _, rfl⟩ := hC
  exact Metric.isBounded_closedBall

/-- Radius-convention invariance: restricting closed balls in $\ell_\infty^d$ to strictly positive
radii `0 < r` leaves `vcDim` unchanged. -/
theorem vcDim_linftyBallClass_eq_pos (d : ℕ) :
    vcDim (linftyBallClass d) =
      vcDim { C : Set (LinftySpace d) |
        ∃ (c : LinftySpace d) (r : ℝ), 0 < r ∧ Metric.closedBall c r = C } := by
  classical
  let 𝒞pos : Set (Set (LinftySpace d)) :=
    { C | ∃ (c : LinftySpace d) (r : ℝ), 0 < r ∧ Metric.closedBall c r = C }
  refine le_antisymm ?_ (vcDim_mono fun C ⟨c, r, hr, hC⟩ ↦ ⟨c, r, hr.le, hC⟩)
  rw [vcDim_def]
  refine sSup_le ?_
  rintro _ ⟨n, ⟨S, rfl, hS⟩, rfl⟩
  suffices ShattersSet 𝒞pos (S : Set (LinftySpace d)) from card_le_vcDim_of_shattersSet this
  intro T hT
  obtain ⟨C, ⟨c, r, hr, rfl⟩, hSC⟩ := hS hT
  rcases lt_or_eq_of_le hr with hpos | rfl
  · exact ⟨Metric.closedBall c r, ⟨c, r, hpos, rfl⟩, hSC⟩
  · let S' : Finset (LinftySpace d) := S.erase c
    rcases S'.eq_empty_or_nonempty with hS' | hS'
    · have h_all : ∀ x ∈ S, x = c := fun x hxS ↦ by
        by_contra hxne
        have hmem : x ∈ S' := Finset.mem_erase.mpr ⟨hxne, hxS⟩
        rw [hS'] at hmem
        exact Finset.notMem_empty x hmem
      refine ⟨Metric.closedBall c 1, ⟨c, 1, zero_lt_one, rfl⟩, ?_⟩
      rw [← hSC]
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Metric.mem_closedBall, dist_le_zero]
      exact ⟨fun ⟨hxS, _⟩ ↦ ⟨hxS, h_all x hxS⟩, fun ⟨hxS, hxc⟩ ↦ ⟨hxS, by simp [hxc]⟩⟩
    · let dists : Finset ℝ := S'.image (fun x ↦ dist x c)
      have hd_ne : dists.Nonempty := hS'.image _
      let δ : ℝ := dists.min' hd_ne
      have hδ_pos : 0 < δ := by
        obtain ⟨x, hxS', hx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
        have hne : x ≠ c := (Finset.mem_erase.mp hxS').1
        dsimp [δ]
        rw [← hx_eq]
        exact dist_pos.mpr hne
      refine ⟨Metric.closedBall c (δ / 2), ⟨c, δ / 2, half_pos hδ_pos, rfl⟩, ?_⟩
      rw [← hSC]
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Metric.mem_closedBall, dist_le_zero]
      constructor
      · rintro ⟨hxS, hx_le⟩
        refine ⟨hxS, ?_⟩
        by_contra hxne
        have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxne, hxS⟩
        have hδ_le : δ ≤ dist x c := Finset.min'_le dists _ (Finset.mem_image_of_mem _ hxS')
        linarith
      · rintro ⟨hxS, rfl⟩
        exact ⟨hxS, by simp [(half_pos hδ_pos).le]⟩

/-- Radius-convention invariance for `1 ≤ d`: allowing arbitrary real radii `r : ℝ` (including
negative radii giving `∅`) leaves `vcDim` unchanged. -/
theorem vcDim_linftyBallClass_eq_unrestricted {d : ℕ} (hd : 1 ≤ d) :
    vcDim (linftyBallClass d) =
      vcDim { C : Set (LinftySpace d) |
        ∃ (c : LinftySpace d) (r : ℝ), Metric.closedBall c r = C } := by
  classical
  refine le_antisymm (vcDim_mono fun C ⟨c, r, _, hC⟩ ↦ ⟨c, r, hC⟩) ?_
  rw [vcDim_def]
  refine sSup_le ?_
  rintro _ ⟨n, ⟨S, rfl, hS⟩, rfl⟩
  suffices ShattersSet (linftyBallClass d) (S : Set (LinftySpace d)) from
    card_le_vcDim_of_shattersSet this
  intro T hT
  obtain ⟨C, ⟨c, r, rfl⟩, hSC⟩ := hS hT
  rcases le_or_gt 0 r with hr_nn | hr_neg
  · exact ⟨Metric.closedBall c r, ⟨c, r, hr_nn, rfl⟩, hSC⟩
  · have h_empty : Metric.closedBall c r = ∅ := Metric.closedBall_eq_empty.mpr hr_neg
    rw [h_empty, Set.inter_empty] at hSC
    let i₀ : Fin d := ⟨0, hd⟩
    let M : ℝ := 1 + ∑ x ∈ S, |x i₀|
    let c' : LinftySpace d := WithLp.toLp ⊤ (fun _ ↦ M)
    refine ⟨Metric.closedBall c' 0, ⟨c', 0, le_rfl, rfl⟩, ?_⟩
    rw [← hSC]
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Metric.mem_closedBall, dist_le_zero,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hxS hxeq
    have h1 : |x i₀| ≤ ∑ y ∈ S, |y i₀| :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg (y i₀)) hxS
    have h2 : x i₀ = M := congrArg (fun v : LinftySpace d ↦ v i₀) hxeq
    have hsum_nn : 0 ≤ ∑ y ∈ S, |y i₀| := Finset.sum_nonneg fun y _ ↦ abs_nonneg (y i₀)
    have h3 : M ≤ |x i₀| := by
      rw [h2]
      exact le_abs_self M
    linarith

end LinftyBalls

/-! ### 2. Closed Unbounded Intervals and Degenerate Balls
($\mathcal{D}_d$, $\mathcal{D}_d^F$, $\mathcal{D}_d^0$) -/

section DegenerateBalls

/-- A subset $I \subseteq \mathbb{R}$ is a closed unbounded interval if it is closed,
order-connected, and unbounded from below or above. -/
def IsClosedUnboundedInterval (I : Set ℝ) : Prop :=
  IsClosed I ∧ Set.OrdConnected I ∧ (¬ BddBelow I ∨ ¬ BddAbove I)

/-- Definitional expansion of `IsClosedUnboundedInterval`. -/
lemma isClosedUnboundedInterval_def (I : Set ℝ) :
    IsClosedUnboundedInterval I =
      (IsClosed I ∧ Set.OrdConnected I ∧ (¬ BddBelow I ∨ ¬ BddAbove I)) :=
  rfl

/-- Classification of closed unbounded intervals in $\mathbb{R}$ as closed left half-rays
$(-\infty, a]$, closed right half-rays $[a, \infty)$, or $\mathbb{R}$. -/
theorem isClosedUnboundedInterval_iff {I : Set ℝ} :
    IsClosedUnboundedInterval I ↔
      (∃ a : ℝ, I = Set.Iic a) ∨ (∃ a : ℝ, I = Set.Ici a) ∨ I = Set.univ := by
  constructor
  · rintro ⟨hcl, hord, hunb⟩
    have hpre : IsPreconnected I := isPreconnected_iff_ordConnected.mpr hord
    by_cases hbb : BddBelow I <;> by_cases hba : BddAbove I
    · exact absurd hbb (hunb.elim id fun h ↦ absurd hba h)
    · refine Or.inr (Or.inl ⟨sInf I, Set.Subset.antisymm (fun x hx ↦ csInf_le hbb hx) ?_⟩)
      have hne : I.Nonempty := nonempty_of_not_bddAbove hba
      intro x hx
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
      · exact hcl.csInf_mem hne hbb
      · exact hpre.Ioi_csInf_subset hbb hba hlt
    · refine Or.inl ⟨sSup I, Set.Subset.antisymm (fun x hx ↦ le_csSup hba hx) ?_⟩
      have hne : I.Nonempty := nonempty_of_not_bddBelow hbb
      intro x hx
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
      · exact hcl.csSup_mem hne hba
      · exact hpre.Iio_csSup_subset hbb hba hlt
    · exact Or.inr (Or.inr (hpre.eq_univ_of_unbounded hbb hba))
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl)
    · exact ⟨isClosed_Iic, Set.ordConnected_Iic, Or.inl (not_bddBelow_Iic a)⟩
    · exact ⟨isClosed_Ici, Set.ordConnected_Ici, Or.inr (not_bddAbove_Ici a)⟩
    · exact ⟨isClosed_univ, Set.ordConnected_univ,
        Or.inl (not_bddBelow_iff.mpr fun x ↦ ⟨x - 1, Set.mem_univ _, by linarith⟩)⟩

/-- Every closed left half-ray $(-\infty, a]$ is a closed unbounded interval. -/
@[simp]
theorem isClosedUnboundedInterval_Iic (a : ℝ) : IsClosedUnboundedInterval (Set.Iic a) :=
  isClosedUnboundedInterval_iff.mpr (Or.inl ⟨a, rfl⟩)

/-- Every closed right half-ray $[a, \infty)$ is a closed unbounded interval. -/
@[simp]
theorem isClosedUnboundedInterval_Ici (a : ℝ) : IsClosedUnboundedInterval (Set.Ici a) :=
  isClosedUnboundedInterval_iff.mpr (Or.inr (Or.inl ⟨a, rfl⟩))

/-- The whole real line $\mathbb{R}$ is a closed unbounded interval. -/
@[simp]
theorem isClosedUnboundedInterval_univ : IsClosedUnboundedInterval (Set.univ : Set ℝ) :=
  isClosedUnboundedInterval_iff.mpr (Or.inr (Or.inr rfl))

/-- A closed unbounded interval is closed. -/
theorem IsClosedUnboundedInterval.isClosed {I : Set ℝ} (h : IsClosedUnboundedInterval I) :
    IsClosed I :=
  h.1

/-- A closed unbounded interval is order-connected. -/
theorem IsClosedUnboundedInterval.ordConnected {I : Set ℝ} (h : IsClosedUnboundedInterval I) :
    Set.OrdConnected I :=
  h.2.1

/-- A closed unbounded interval is convex over `ℝ`. -/
theorem IsClosedUnboundedInterval.convex {I : Set ℝ} (h : IsClosedUnboundedInterval I) :
    Convex ℝ I :=
  h.ordConnected.convex

/-- A closed unbounded interval is nonempty. -/
theorem IsClosedUnboundedInterval.nonempty {I : Set ℝ} (h : IsClosedUnboundedInterval I) :
    I.Nonempty := by
  rcases h.2.2 with hnb | hna
  · exact nonempty_of_not_bddBelow hnb
  · exact nonempty_of_not_bddAbove hna

/-- A subset $D \subseteq \ell_\infty^d$ is a (closed) degenerate ball if it is a Cartesian
product $\prod_{i=1}^d I_i$ of closed unbounded intervals $I_i \subseteq \mathbb{R}$. -/
def IsDegenerateBall {d : ℕ} (D : Set (LinftySpace d)) : Prop :=
  ∃ I : Fin d → Set ℝ, (∀ i, IsClosedUnboundedInterval (I i)) ∧ D = { x | ∀ i, x i ∈ I i }

/-- Definitional expansion of `IsDegenerateBall`. -/
lemma isDegenerateBall_def {d : ℕ} (D : Set (LinftySpace d)) :
    IsDegenerateBall D =
      (∃ I : Fin d → Set ℝ, (∀ i, IsClosedUnboundedInterval (I i)) ∧ D = { x | ∀ i, x i ∈ I i }) :=
  rfl

/-- Explicit product characterization of `IsDegenerateBall`. -/
theorem isDegenerateBall_iff {d : ℕ} {D : Set (LinftySpace d)} :
    IsDegenerateBall D ↔
      ∃ I : Fin d → Set ℝ, (∀ i, IsClosedUnboundedInterval (I i)) ∧ D = { x | ∀ i, x i ∈ I i } :=
  Iff.rfl

/-- Any Cartesian product of closed unbounded intervals is a degenerate ball. -/
theorem isDegenerateBall_pi {d : ℕ} {I : Fin d → Set ℝ}
    (hI : ∀ i, IsClosedUnboundedInterval (I i)) :
    IsDegenerateBall { x : LinftySpace d | ∀ i, x i ∈ I i } :=
  ⟨I, hI, rfl⟩

/-- Concept class $\mathcal{D}_d$ of all closed degenerate balls in $\ell_\infty^d$. -/
def degenerateBallClass (d : ℕ) : Set (Set (LinftySpace d)) :=
  { D | IsDegenerateBall D }

/-- Definitional expansion of `degenerateBallClass`. -/
lemma degenerateBallClass_def (d : ℕ) :
    degenerateBallClass d = { D | IsDegenerateBall D } :=
  rfl

/-- Membership characterization for `degenerateBallClass`. -/
@[simp, grind =]
theorem mem_degenerateBallClass_iff {d : ℕ} {D : Set (LinftySpace d)} :
    D ∈ degenerateBallClass d ↔ IsDegenerateBall D :=
  Iff.rfl

/-- Concept class $\mathcal{D}_d^F$ of closed degenerate balls in $\ell_\infty^d$ containing $F$. -/
def degenerateBallClassContaining (d : ℕ) (F : Set (LinftySpace d)) : Set (Set (LinftySpace d)) :=
  { D ∈ degenerateBallClass d | F ⊆ D }

/-- Definitional expansion of `degenerateBallClassContaining`. -/
lemma degenerateBallClassContaining_def (d : ℕ) (F : Set (LinftySpace d)) :
    degenerateBallClassContaining d F = { D ∈ degenerateBallClass d | F ⊆ D } :=
  rfl

/-- Membership characterization for `degenerateBallClassContaining`. -/
@[simp, grind =]
theorem mem_degenerateBallClassContaining_iff {d : ℕ} {F D : Set (LinftySpace d)} :
    D ∈ degenerateBallClassContaining d F ↔ IsDegenerateBall D ∧ F ⊆ D :=
  Iff.rfl

/-- Concept class $\mathcal{D}_d^0$ of closed degenerate balls in $\ell_\infty^d$ containing the
origin `0`. -/
def degenerateBallZeroClass (d : ℕ) : Set (Set (LinftySpace d)) :=
  degenerateBallClassContaining d {(0 : LinftySpace d)}

/-- Definitional expansion of `degenerateBallZeroClass`. -/
theorem degenerateBallZeroClass_def (d : ℕ) :
    degenerateBallZeroClass d = degenerateBallClassContaining d {(0 : LinftySpace d)} :=
  rfl

/-- Membership characterization for `degenerateBallZeroClass`. -/
@[simp, grind =]
theorem mem_degenerateBallZeroClass_iff {d : ℕ} {D : Set (LinftySpace d)} :
    D ∈ degenerateBallZeroClass d ↔ IsDegenerateBall D ∧ (0 : LinftySpace d) ∈ D := by
  rw [degenerateBallZeroClass_def, mem_degenerateBallClassContaining_iff, Set.singleton_subset_iff]

/-- Setting $F = \emptyset$ recovers $\mathcal{D}_d^\emptyset = \mathcal{D}_d$. -/
@[simp]
theorem degenerateBallClassContaining_empty (d : ℕ) :
    degenerateBallClassContaining d ∅ = degenerateBallClass d := by
  ext D
  simp

/-- Inclusion $\mathcal{D}_d^F \subseteq \mathcal{D}_d$. -/
theorem degenerateBallClassContaining_subset (d : ℕ) (F : Set (LinftySpace d)) :
    degenerateBallClassContaining d F ⊆ degenerateBallClass d :=
  fun _ hD ↦ hD.1

/-- Inclusion $\mathcal{D}_d^0 \subseteq \mathcal{D}_d$. -/
theorem degenerateBallZeroClass_subset (d : ℕ) :
    degenerateBallZeroClass d ⊆ degenerateBallClass d :=
  degenerateBallClassContaining_subset d {(0 : LinftySpace d)}

/-- Contravariant monotonicity of `degenerateBallClassContaining` in the contained set `F`. -/
theorem degenerateBallClassContaining_anti {d : ℕ} {F₁ F₂ : Set (LinftySpace d)} (hF : F₁ ⊆ F₂) :
    degenerateBallClassContaining d F₂ ⊆ degenerateBallClassContaining d F₁ :=
  fun _ ⟨hD, hF₂⟩ ↦ ⟨hD, hF.trans hF₂⟩

/-- The ambient space `Set.univ` belongs to `degenerateBallClass d`. -/
theorem univ_mem_degenerateBallClass (d : ℕ) :
    (Set.univ : Set (LinftySpace d)) ∈ degenerateBallClass d :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ isClosedUnboundedInterval_univ, by ext; simp⟩

/-- The concept class `degenerateBallClass d` is nonempty for every dimension `d`. -/
theorem degenerateBallClass_nonempty (d : ℕ) : (degenerateBallClass d).Nonempty :=
  ⟨Set.univ, univ_mem_degenerateBallClass d⟩

private lemma isBounded_coord_image {d : ℕ} {F : Set (LinftySpace d)} (hF : Bornology.IsBounded F)
    (i : Fin d) : Bornology.IsBounded ((fun s : LinftySpace d ↦ s i) '' F) := by
  obtain ⟨C, hC⟩ := hF.exists_norm_le
  refine Metric.isBounded_iff.mpr ⟨C + C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hx' : |x i| ≤ C := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans (hC x hx)
  have hy' : |y i| ≤ C := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y i).trans (hC y hy)
  rw [Real.dist_eq]
  exact (abs_sub (x i) (y i)).trans (add_le_add hx' hy')

/-- Every bounded subset $F \subseteq \ell_\infty^d$ is contained in a degenerate ball
(specifically, a product of closed right half-rays). -/
theorem degenerateBallClassContaining_nonempty_of_isBounded {d : ℕ} {F : Set (LinftySpace d)}
    (hF : Bornology.IsBounded F) : (degenerateBallClassContaining d F).Nonempty := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [degenerateBallClassContaining_empty]
    exact degenerateBallClass_nonempty d
  · let a : Fin d → ℝ := fun i ↦ sInf ((fun s : LinftySpace d ↦ s i) '' F)
    refine ⟨{ x | ∀ i, x i ∈ Set.Ici (a i) },
      ⟨fun i ↦ Set.Ici (a i), fun i ↦ isClosedUnboundedInterval_Ici (a i), rfl⟩, ?_⟩
    intro x hx i
    exact csInf_le (isBounded_coord_image hF i).bddBelow ⟨x, hx, rfl⟩

/-- The concept class `degenerateBallZeroClass d` is nonempty for every dimension `d`. -/
theorem degenerateBallZeroClass_nonempty (d : ℕ) : (degenerateBallZeroClass d).Nonempty :=
  degenerateBallClassContaining_nonempty_of_isBounded Bornology.isBounded_singleton

/-- Every degenerate ball in $\ell_\infty^d$ is closed. -/
theorem isClosed_of_mem_degenerateBallClass {d : ℕ} {D : Set (LinftySpace d)}
    (hD : D ∈ degenerateBallClass d) : IsClosed D := by
  obtain ⟨I, hI, rfl⟩ := hD
  have heq : { x : LinftySpace d | ∀ i, x i ∈ I i } =
      ⋂ i : Fin d, (fun x : LinftySpace d ↦ x i) ⁻¹' I i := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ (hI i).isClosed.preimage (PiLp.continuous_apply ⊤ _ i)

/-- Every degenerate ball in $\ell_\infty^d$ is convex over `ℝ`. -/
theorem convex_of_mem_degenerateBallClass {d : ℕ} {D : Set (LinftySpace d)}
    (hD : D ∈ degenerateBallClass d) : Convex ℝ D := by
  obtain ⟨I, hI, rfl⟩ := hD
  let π : Fin d → LinftySpace d →ₗ[ℝ] ℝ := fun i ↦ PiLp.projₗ ⊤ (𝕜 := ℝ) _ i
  have heq : { x : LinftySpace d | ∀ i, x i ∈ I i } = ⋂ i : Fin d, π i ⁻¹' I i := by
    ext x
    simp [π, PiLp.projₗ]
  rw [heq]
  exact convex_iInter fun i ↦ (hI i).convex.linear_preimage (π i)

/-- Every degenerate ball in $\ell_\infty^d$ is nonempty. -/
theorem nonempty_of_mem_degenerateBallClass {d : ℕ} {D : Set (LinftySpace d)}
    (hD : D ∈ degenerateBallClass d) : D.Nonempty := by
  classical
  obtain ⟨I, hI, rfl⟩ := hD
  let x : Fin d → ℝ := fun i ↦ (hI i).nonempty.some
  refine ⟨WithLp.toLp ⊤ x, fun i ↦ ?_⟩
  rw [PiLp.toLp_apply]
  exact (hI i).nonempty.some_mem

/-- Taking the closure of $F$ does not change the class $\mathcal{D}_d^F$ of closed degenerate
balls containing $F$. -/
theorem degenerateBallClassContaining_closure (d : ℕ) (F : Set (LinftySpace d)) :
    degenerateBallClassContaining d (closure F) = degenerateBallClassContaining d F := by
  refine Set.Subset.antisymm (degenerateBallClassContaining_anti subset_closure) ?_
  intro D ⟨hD, hFD⟩
  exact ⟨hD, closure_minimal hFD (isClosed_of_mem_degenerateBallClass hD)⟩

/-- No set shattered by $\mathcal{D}_d^0$ can contain the origin `0`. -/
theorem zero_notMem_of_shattersSet_degenerateBallZeroClass {d : ℕ} {S : Set (LinftySpace d)}
    (hS : ShattersSet (degenerateBallZeroClass d) S) : (0 : LinftySpace d) ∉ S := by
  intro h0S
  obtain ⟨D, hD, hSD⟩ := hS (Set.empty_subset S)
  have h0D : (0 : LinftySpace d) ∈ D := (mem_degenerateBallZeroClass_iff.mp hD).2
  have h0_empty : (0 : LinftySpace d) ∈ (∅ : Set (LinftySpace d)) := hSD ▸ ⟨h0S, h0D⟩
  exact Set.notMem_empty _ h0_empty

/-! #### Coordinate-Permutation Invariance -/

private lemma shattersSet_congrLeft_of_image {d : ℕ} (𝒞 : Set (Set (LinftySpace d)))
    (e : Fin d ≃ Fin d)
    (him : ∀ C ∈ 𝒞, LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' C ∈ 𝒞)
    (hsym : ∀ C ∈ 𝒞, LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e.symm '' C ∈ 𝒞)
    (S : Set (LinftySpace d)) :
    ShattersSet 𝒞 (LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' S) ↔ ShattersSet 𝒞 S := by
  let T := LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e
  have h𝒞 : Set.image T '' 𝒞 = 𝒞 := by
    refine Set.Subset.antisymm (fun _ ⟨C, hC, hEq⟩ ↦ hEq ▸ him C hC) fun C hC ↦ ?_
    refine ⟨T.symm '' C, ?_, ?_⟩
    · rw [LinearIsometryEquiv.piLpCongrLeft_symm]
      exact hsym C hC
    · ext x
      simp only [Set.mem_image]
      refine ⟨?_, fun hx ↦ ⟨T.symm x, ⟨x, hx, rfl⟩, T.apply_symm_apply x⟩⟩
      rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      simpa using hb
  have h := shattersSet_image_iff_of_injective T.injective 𝒞 S
  rwa [h𝒞] at h

private lemma image_mem_linftyBallClass_congrLeft {d : ℕ} (e : Fin d ≃ Fin d)
    {C : Set (LinftySpace d)} (hC : C ∈ linftyBallClass d) :
    LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' C ∈ linftyBallClass d := by
  obtain ⟨c, r, hr, rfl⟩ := hC
  rw [(LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e).image_closedBall c r]
  exact closedBall_mem_linftyBallClass _ hr

/-- Shattering by $\mathcal{C}_d$ is invariant under coordinate permutations
`LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e`. -/
theorem shattersSet_linftyBallClass_congrLeft {d : ℕ} (e : Fin d ≃ Fin d)
    (S : Set (LinftySpace d)) :
    ShattersSet (linftyBallClass d) (LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' S) ↔
      ShattersSet (linftyBallClass d) S :=
  shattersSet_congrLeft_of_image (linftyBallClass d) e
    (fun _ hC ↦ image_mem_linftyBallClass_congrLeft e hC)
    (fun _ hC ↦ image_mem_linftyBallClass_congrLeft e.symm hC) S

private lemma image_mem_degenerateBallClass_congrLeft {d : ℕ} (e : Fin d ≃ Fin d)
    {D : Set (LinftySpace d)} (hD : D ∈ degenerateBallClass d) :
    LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' D ∈ degenerateBallClass d := by
  obtain ⟨I, hI, rfl⟩ := hD
  refine ⟨fun j ↦ I (e.symm j), fun j ↦ hI (e.symm j), ?_⟩
  ext y
  let T := LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e
  have him : y ∈ T '' { x : LinftySpace d | ∀ i, x i ∈ I i } ↔
      T.symm y ∈ { x : LinftySpace d | ∀ i, x i ∈ I i } := by
    refine ⟨?_, fun hy ↦ ⟨T.symm y, hy, T.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    simpa [T] using hx
  rw [him]
  simp only [Set.mem_ofPred_eq, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm, T]
  exact Equiv.forall_congr e fun i ↦ by rw [e.symm_apply_apply]

/-- Shattering by $\mathcal{D}_d$ is invariant under coordinate permutations
`LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e`. -/
theorem shattersSet_degenerateBallClass_congrLeft {d : ℕ} (e : Fin d ≃ Fin d)
    (S : Set (LinftySpace d)) :
    ShattersSet (degenerateBallClass d) (LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' S) ↔
      ShattersSet (degenerateBallClass d) S :=
  shattersSet_congrLeft_of_image (degenerateBallClass d) e
    (fun _ hD ↦ image_mem_degenerateBallClass_congrLeft e hD)
    (fun _ hD ↦ image_mem_degenerateBallClass_congrLeft e.symm hD) S

private lemma image_mem_degenerateBallZeroClass_congrLeft {d : ℕ} (e : Fin d ≃ Fin d)
    {D : Set (LinftySpace d)} (hD : D ∈ degenerateBallZeroClass d) :
    LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' D ∈ degenerateBallZeroClass d := by
  obtain ⟨hDdeg, h0⟩ := mem_degenerateBallZeroClass_iff.mp hD
  exact mem_degenerateBallZeroClass_iff.mpr
    ⟨image_mem_degenerateBallClass_congrLeft e hDdeg, ⟨0, h0, map_zero _⟩⟩

/-- Shattering by $\mathcal{D}_d^0$ is invariant under coordinate permutations
`LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e`. -/
theorem shattersSet_degenerateBallZeroClass_congrLeft {d : ℕ} (e : Fin d ≃ Fin d)
    (S : Set (LinftySpace d)) :
    ShattersSet (degenerateBallZeroClass d) (LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e '' S) ↔
      ShattersSet (degenerateBallZeroClass d) S :=
  shattersSet_congrLeft_of_image (degenerateBallZeroClass d) e
    (fun _ hD ↦ image_mem_degenerateBallZeroClass_congrLeft e hD)
    (fun _ hD ↦ image_mem_degenerateBallZeroClass_congrLeft e.symm hD) S

end DegenerateBalls

/-! ### 3. Rectangular Hulls (`rectHull`) -/

section RectHull

/-- The rectangular hull $\Box\text{-}\mathrm{hull}(S)$ of a subset $S \subseteq \ell_\infty^d$,
defined as the product of the real convex hulls of its coordinate projections. -/
noncomputable def rectHull {d : ℕ} (S : Set (LinftySpace d)) : Set (LinftySpace d) :=
  { x | ∀ i : Fin d, x i ∈ convexHull ℝ ((fun s : LinftySpace d ↦ s i) '' S) }

/-- Definitional expansion of `rectHull`. -/
lemma rectHull_def {d : ℕ} (S : Set (LinftySpace d)) :
    rectHull S =
      { x | ∀ i : Fin d, x i ∈ convexHull ℝ ((fun s : LinftySpace d ↦ s i) '' S) } :=
  rfl

/-- Membership characterization for `rectHull`. -/
@[simp, grind =]
theorem mem_rectHull_iff {d : ℕ} {S : Set (LinftySpace d)} {x : LinftySpace d} :
    x ∈ rectHull S ↔ ∀ i : Fin d, x i ∈ convexHull ℝ ((fun s : LinftySpace d ↦ s i) '' S) :=
  Iff.rfl

/-- Every set is contained in its rectangular hull. -/
theorem subset_rectHull {d : ℕ} (S : Set (LinftySpace d)) : S ⊆ rectHull S :=
  fun x hx i ↦ subset_convexHull ℝ ((fun s : LinftySpace d ↦ s i) '' S) ⟨x, hx, rfl⟩

/-- Monotonicity of `rectHull` under set inclusion. -/
@[gcongr]
theorem rectHull_mono {d : ℕ} {S T : Set (LinftySpace d)} (hST : S ⊆ T) :
    rectHull S ⊆ rectHull T :=
  fun _ hx i ↦ convexHull_mono (Set.image_mono hST) (hx i)

private lemma convexHull_eq_Icc_of_isCompact_real {A : Set ℝ} (hAne : A.Nonempty)
    (hAcmp : IsCompact A) : convexHull ℝ A = Set.Icc (sInf A) (sSup A) := by
  have hAcl : IsClosed A := hAcmp.isClosed
  have hAbdd : Bornology.IsBounded A := hAcmp.isBounded
  refine Set.Subset.antisymm (convexHull_min
    (subset_Icc_csInf_csSup hAbdd.bddBelow hAbdd.bddAbove) (convex_Icc _ _)) ?_
  have hinf : sInf A ∈ convexHull ℝ A := subset_convexHull ℝ A (hAcl.csInf_mem hAne hAbdd.bddBelow)
  have hsup : sSup A ∈ convexHull ℝ A := subset_convexHull ℝ A (hAcl.csSup_mem hAne hAbdd.bddAbove)
  exact (convex_convexHull ℝ A).ordConnected.out hinf hsup

private lemma closure_convexHull_eq_Icc_of_bdd_real {A : Set ℝ} (hAne : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) :
    closure (convexHull ℝ A) = Set.Icc (sInf A) (sSup A) := by
  have hbb := hAbdd.bddBelow
  have hba := hAbdd.bddAbove
  refine Set.Subset.antisymm
    (closure_minimal (convexHull_min (subset_Icc_csInf_csSup hbb hba) (convex_Icc _ _))
      isClosed_Icc) ?_
  have hle : sInf A ≤ sSup A := by
    obtain ⟨a, ha⟩ := hAne
    exact (csInf_le hbb ha).trans (le_csSup hba ha)
  rcases eq_or_lt_of_le hle with heq | hlt
  · intro x hx
    have hxeq : x = sInf A := le_antisymm (heq ▸ hx.2) hx.1
    subst hxeq
    obtain ⟨a, ha⟩ := hAne
    have haeq : a = sInf A := le_antisymm ((le_csSup hba ha).trans heq.symm.le) (csInf_le hbb ha)
    exact subset_closure (subset_convexHull ℝ A (haeq ▸ ha))
  · have hIoo : Set.Ioo (sInf A) (sSup A) ⊆ convexHull ℝ A := by
      intro y hy
      obtain ⟨a, ha, hay⟩ := (isGLB_lt_iff (isGLB_csInf hAne hbb)).mp hy.1
      obtain ⟨b, hb, hyb⟩ := (lt_isLUB_iff (isLUB_csSup hAne hba)).mp hy.2
      exact (convex_convexHull ℝ A).ordConnected.out
        (subset_convexHull ℝ A ha) (subset_convexHull ℝ A hb) ⟨hay.le, hyb.le⟩
    rw [← closure_Ioo hlt.ne]
    exact closure_mono hIoo

/-- For every nonempty compact subset $S \subseteq \ell_\infty^d$, `rectHull S` is the closed box
$\prod_{i=1}^d [\inf \pi_i(S), \sup \pi_i(S)]$. -/
theorem rectHull_eq_pi_Icc_of_isCompact {d : ℕ} {S : Set (LinftySpace d)} (hSne : S.Nonempty)
    (hScmp : IsCompact S) :
    rectHull S =
      { x | ∀ i : Fin d, x i ∈ Set.Icc
        (sInf ((fun s : LinftySpace d ↦ s i) '' S))
        (sSup ((fun s : LinftySpace d ↦ s i) '' S)) } := by
  ext x
  simp only [mem_rectHull_iff, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  rw [convexHull_eq_Icc_of_isCompact_real (hSne.image _)
    (hScmp.image (PiLp.continuous_apply ⊤ _ i))]

/-- For every nonempty bounded subset $F \subseteq \ell_\infty^d$, `closure (rectHull F)` is the
closed box $\prod_{i=1}^d [\inf \pi_i(F), \sup \pi_i(F)]$. -/
theorem closure_rectHull_eq_pi_Icc_of_isBounded {d : ℕ} {F : Set (LinftySpace d)}
    (hFne : F.Nonempty) (hFbdd : Bornology.IsBounded F) :
    closure (rectHull F) =
      { x | ∀ i : Fin d, x i ∈ Set.Icc
        (sInf ((fun s : LinftySpace d ↦ s i) '' F))
        (sSup ((fun s : LinftySpace d ↦ s i) '' F)) } := by
  let h := PiLp.homeomorph ⊤ (fun _ : Fin d ↦ ℝ)
  let A : Fin d → Set ℝ := fun i ↦ convexHull ℝ ((fun s : LinftySpace d ↦ s i) '' F)
  have hrect : rectHull F = h ⁻¹' Set.pi Set.univ A := by
    ext x
    simp only [mem_rectHull_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [hrect, ← h.preimage_closure, closure_pi_set]
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  change x i ∈ closure (A i) ↔ _
  rw [closure_convexHull_eq_Icc_of_bdd_real (hFne.image _) (isBounded_coord_image hFbdd i)]

/-- For every nonempty finite subset $S \subseteq \ell_\infty^d$, `rectHull S` is the closed box
$\prod_{i=1}^d [\inf \pi_i(S), \sup \pi_i(S)]$. -/
theorem rectHull_finset_eq_pi_Icc {d : ℕ} {S : Finset (LinftySpace d)} (hS : S.Nonempty) :
    rectHull (S : Set (LinftySpace d)) =
      { x | ∀ i : Fin d, x i ∈ Set.Icc
        (sInf ((fun s : LinftySpace d ↦ s i) '' (S : Set (LinftySpace d))))
        (sSup ((fun s : LinftySpace d ↦ s i) '' (S : Set (LinftySpace d)))) } :=
  rectHull_eq_pi_Icc_of_isCompact hS S.finite_toSet.isCompact

/-- Every degenerate ball containing $S$ also contains `rectHull S`. -/
theorem rectHull_subset_of_mem_degenerateBallClass {d : ℕ} {D S : Set (LinftySpace d)}
    (hD : D ∈ degenerateBallClass d) (hSD : S ⊆ D) : rectHull S ⊆ D := by
  obtain ⟨I, hI, rfl⟩ := hD
  intro x hx i
  refine convexHull_min ?_ (hI i).convex (hx i)
  rintro _ ⟨s, hs, rfl⟩
  exact hSD hs i

/-- The rectangular hull `rectHull S` is convex over `ℝ`. -/
theorem convex_rectHull {d : ℕ} (S : Set (LinftySpace d)) : Convex ℝ (rectHull S) := by
  let π : Fin d → LinftySpace d →ₗ[ℝ] ℝ := fun i ↦ PiLp.projₗ ⊤ (𝕜 := ℝ) _ i
  have heq : rectHull S =
      ⋂ i : Fin d, π i ⁻¹' convexHull ℝ ((fun s : LinftySpace d ↦ s i) '' S) := by
    ext x
    simp [π, PiLp.projₗ]
  rw [heq]
  exact convex_iInter fun i ↦ (convex_convexHull ℝ _).linear_preimage (π i)

/-- Replacing $F$ by `rectHull F` preserves the class $\mathcal{D}_d^F$. -/
theorem degenerateBallClassContaining_rectHull (d : ℕ) (F : Set (LinftySpace d)) :
    degenerateBallClassContaining d (rectHull F) = degenerateBallClassContaining d F := by
  refine Set.Subset.antisymm (degenerateBallClassContaining_anti (subset_rectHull F)) ?_
  intro D ⟨hD, hFD⟩
  exact ⟨hD, rectHull_subset_of_mem_degenerateBallClass hD hFD⟩

/-- Replacing $F$ by `closure (rectHull F)` preserves the class $\mathcal{D}_d^F$. -/
theorem degenerateBallClassContaining_closure_rectHull (d : ℕ) (F : Set (LinftySpace d)) :
    degenerateBallClassContaining d (closure (rectHull F)) = degenerateBallClassContaining d F := by
  rw [degenerateBallClassContaining_closure, degenerateBallClassContaining_rectHull]

/-- If $x \in S$ lies in `rectHull (S \ {x})`, then `S` cannot be shattered by
$\mathcal{D}_d$. -/
theorem not_shattersSet_degenerateBallClass_of_mem_rectHull_sdiff {d : ℕ}
    {S : Set (LinftySpace d)} {x : LinftySpace d} (hxS : x ∈ S)
    (hxHull : x ∈ rectHull (S \ {x})) :
    ¬ ShattersSet (degenerateBallClass d) S := by
  intro hS
  obtain ⟨D, hD, hSD⟩ := hS Set.sdiff_subset
  have hsub : S \ {x} ⊆ D := by
    rw [← hSD]
    exact Set.inter_subset_right
  have hxD : x ∈ D := rectHull_subset_of_mem_degenerateBallClass hD hsub hxHull
  have hxSD : x ∈ S ∩ D := ⟨hxS, hxD⟩
  rw [hSD] at hxSD
  exact hxSD.2 (Set.mem_singleton x)

/-- If $x \in S$ lies in `rectHull (S \ {x})`, then `S` cannot be shattered by
$\mathcal{D}_d^F$. -/
theorem not_shattersSet_degenerateBallClassContaining_of_mem_rectHull_sdiff {d : ℕ}
    (F : Set (LinftySpace d)) {S : Set (LinftySpace d)} {x : LinftySpace d} (hxS : x ∈ S)
    (hxHull : x ∈ rectHull (S \ {x})) :
    ¬ ShattersSet (degenerateBallClassContaining d F) S :=
  fun hS ↦ not_shattersSet_degenerateBallClass_of_mem_rectHull_sdiff hxS hxHull
    (hS.mono_left (degenerateBallClassContaining_subset d F))

/-- If $x \in S$ lies in `rectHull (S \ {x})`, then `S` cannot be shattered by
$\mathcal{D}_d^0$. -/
theorem not_shattersSet_degenerateBallZeroClass_of_mem_rectHull_sdiff {d : ℕ}
    {S : Set (LinftySpace d)} {x : LinftySpace d} (hxS : x ∈ S)
    (hxHull : x ∈ rectHull (S \ {x})) :
    ¬ ShattersSet (degenerateBallZeroClass d) S :=
  not_shattersSet_degenerateBallClassContaining_of_mem_rectHull_sdiff {(0 : LinftySpace d)}
    hxS hxHull

end RectHull

end Papers.arxiv_2104_07136
