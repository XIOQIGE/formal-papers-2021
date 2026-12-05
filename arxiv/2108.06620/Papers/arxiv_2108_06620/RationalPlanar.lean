module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.PointGroups
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Rational Planar Framework Certification and Computable Symmetry Counts

This module provides sound, kernel-decidable rational-coordinate certificates for constructing and
verifying the concrete planar bar-joint frameworks appearing throughout `arXiv:2108.06620v1`
(Figures 2--4 and 6--11, Examples 1--5):

* `ratPoint`: embeds rational coordinate pairs `(x, y) : ℚ × ℚ` into `Plane`.
* `graphOfBoolAdj`: constructs a decidable `SimpleGraph (Fin n)` from a symmetric irreflexive
  `Bool` adjacency table, with computable formulas `card_edgeSet_graphOfBoolAdj`,
  `freedomNumber_graphOfBoolAdj`, and `fixedEdgeCount_graphOfBoolAdj`.
* `checkPlanarRational` and `isPlanarFramework_of_checkPlanarRational`: certifies injectivity,
  2D affine span (`affineSpan ℝ (Set.range p) = ⊤`), and strict non-crossing of open bar segments
  (`IsNonCrossingBars G p`) via exact rational orientation (`cross2Q`) and collinear interval
  separation (`dotSubQ`).
* Exact rational point-group actions `dihedralRatAct1`, `dihedralRatAct2`, `dihedralRatAct4`
  matching `dihedralPlaneRep` for $\mathcal{C}_s$, $\mathcal{C}_{2v}$, and $\mathcal{C}_{4v}$,
  reducing `IsEquivariantConfig` on rational frameworks to decidable finite equality.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry

/-! ### Rational points in the Euclidean plane -/

/-- Embeds a rational coordinate pair `(x, y) : ℚ × ℚ` into `Plane = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ratPoint (q : ℚ × ℚ) : Plane :=
  !₂[(q.1 : ℝ), (q.2 : ℝ)]

@[simp]
theorem ratPoint_apply_zero (q : ℚ × ℚ) : ratPoint q 0 = (q.1 : ℝ) := by rfl

@[simp]
theorem ratPoint_apply_one (q : ℚ × ℚ) : ratPoint q 1 = (q.2 : ℝ) := by rfl

theorem ratPoint_injective : Function.Injective ratPoint := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx : (x₁ : ℝ) = (x₂ : ℝ) := congr_arg (· 0) h
  have hy : (y₁ : ℝ) = (y₂ : ℝ) := congr_arg (· 1) h
  exact Prod.ext (Rat.cast_injective hx) (Rat.cast_injective hy)

@[simp]
theorem ratPoint_inj {q₁ q₂ : ℚ × ℚ} : ratPoint q₁ = ratPoint q₂ ↔ q₁ = q₂ :=
  ratPoint_injective.eq_iff

/-! ### Decidable finite graphs and computable bar/unshifted-bar counts -/

/-- Simple graph on `Fin n` defined by a symmetric irreflexive `Bool` adjacency function. -/
def graphOfBoolAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false) :
    SimpleGraph (Fin n) where
  Adj i j := adj i j = true
  symm := ⟨fun i j h ↦ by rwa [hsym j i]⟩
  loopless := ⟨fun i h ↦ by rw [hdiag i] at h; cases h⟩

instance instDecidableRelGraphOfBoolAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false) :
    DecidableRel (graphOfBoolAdj adj hsym hdiag).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (adj i j = true))

@[simp]
theorem graphOfBoolAdj_adj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false) (i j : Fin n) :
    (graphOfBoolAdj adj hsym hdiag).Adj i j ↔ adj i j = true := by rfl

/-- Computable upper-triangular Finset of edges `{ (i, j) | i < j ∧ adj i j }` bijecting with
`(graphOfBoolAdj adj hsym hdiag).edgeSet`. -/
def upperEdgeFinset {n : ℕ} (adj : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ decide (p.1 < p.2) && adj p.1 p.2

private def upperEdgeToEdgeSet {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false)
    (p : upperEdgeFinset adj) : (graphOfBoolAdj adj hsym hdiag).edgeSet :=
  ⟨s(p.1.1, p.1.2), by
    have hp := (Finset.mem_filter.mp p.2).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact (graphOfBoolAdj adj hsym hdiag).mem_edgeSet.mpr hp.2⟩

private theorem bijective_upperEdgeToEdgeSet {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false) :
    Function.Bijective (upperEdgeToEdgeSet adj hsym hdiag) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have hs : (s(i₁, j₁) : Sym2 (Fin n)) = s(i₂, j₂) := congr_arg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (lt_asymm h1.1 h2.1)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : adj u v = true := (graphOfBoolAdj adj hsym hdiag).mem_edgeSet.mp he
      have hne : u ≠ v := ((graphOfBoolAdj adj hsym hdiag).mem_edgeSet.mp he).ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨(u, v), ?_⟩, rfl⟩
        simp [upperEdgeFinset, hlt, hadj]
      · refine ⟨⟨(v, u), ?_⟩, Subtype.ext Sym2.eq_swap⟩
        simp [upperEdgeFinset, hgt, hsym v u, hadj]

theorem card_edgeSet_graphOfBoolAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false) :
    Nat.card (graphOfBoolAdj adj hsym hdiag).edgeSet = (upperEdgeFinset adj).card := by
  rw [Nat.card_congr (Equiv.ofBijective _ (bijective_upperEdgeToEdgeSet adj hsym hdiag)).symm,
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem freedomNumber_graphOfBoolAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false) :
    freedomNumber (graphOfBoolAdj adj hsym hdiag) =
      2 * (n : ℤ) - ((upperEdgeFinset adj).card : ℤ) - 3 := by
  rw [freedomNumber_def, card_edgeSet_graphOfBoolAdj, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem fixedEdgeCount_graphOfBoolAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false)
    {Γ : Type*} [Group Γ] [MulAction Γ (Fin n)]
    (hG : IsGraphSymmetry Γ (graphOfBoolAdj adj hsym hdiag)) (g : Γ) :
    fixedEdgeCount hG g =
      ((upperEdgeFinset adj).filter fun p ↦
        (decide (g • p.1 = p.1) && decide (g • p.2 = p.2)) ||
        (decide (g • p.1 = p.2) && decide (g • p.2 = p.1))).card := by
  let G := graphOfBoolAdj adj hsym hdiag
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  rw [fixedEdgeCount_eq_card_filter, eq_comm]
  refine Finset.card_bij
    (fun p hp ↦ upperEdgeToEdgeSet adj hsym hdiag ⟨p, (Finset.mem_filter.mp hp).1⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases p with ⟨i, j⟩
    change smulEdge hG g ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩
    rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff]
    simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hp.2
  · exact congr_arg Subtype.val ((bijective_upperEdgeToEdgeSet adj hsym hdiag).1 heq)
  · obtain ⟨⟨p, hp_mem⟩, rfl⟩ := (bijective_upperEdgeToEdgeSet adj hsym hdiag).2 e
    refine ⟨p, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨hp_mem, ?_⟩
    rcases p with ⟨i, j⟩
    change smulEdge hG g ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩ at he
    rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff] at he
    simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using he

/-! ### Exact rational planar non-crossing and affine-span certification -/

/-- Signed 2D rational cross product $(b - a) \times (c - a)$. -/
def cross2Q (a b c : ℚ × ℚ) : ℚ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Rational dot product $(a - b) \cdot (c - d)$. -/
def dotSubQ (a b c d : ℚ × ℚ) : ℚ :=
  (a.1 - b.1) * (c.1 - d.1) + (a.2 - b.2) * (c.2 - d.2)

/-- Decidable certificate that `ratPoint c` does not lie on
`openSegment ℝ (ratPoint a) (ratPoint b)`. -/
def notOnOpenSegQ (a b c : ℚ × ℚ) : Bool :=
  decide (cross2Q a b c ≠ 0 ∨ 0 ≤ dotSubQ c a c b)

/-- Strict/weak half-plane separation of `c, d` across the line through `a, b`. -/
def sepLineQ (a b c d : ℚ × ℚ) : Bool :=
  let s1 := cross2Q a b c
  let s2 := cross2Q a b d
  decide ((0 ≤ s1 ∧ 0 ≤ s2 ∧ (0 < s1 ∨ 0 < s2)) ∨
          (s1 ≤ 0 ∧ s2 ≤ 0 ∧ (s1 < 0 ∨ s2 < 0)))

/-- Decidable certificate that `openSegment ℝ (ratPoint a) (ratPoint b)` and
`openSegment ℝ (ratPoint c) (ratPoint d)` are disjoint (for `a ≠ b`). -/
def disjointOpenSegQ (a b c d : ℚ × ℚ) : Bool :=
  sepLineQ a b c d || sepLineQ c d a b ||
    decide (cross2Q a b c = 0 ∧ cross2Q a b d = 0 ∧
      ((dotSubQ c a b a ≤ 0 ∧ dotSubQ d a b a ≤ 0) ∨
       (0 ≤ dotSubQ c b b a ∧ 0 ≤ dotSubQ d b b a)))

/-- Combined decidable check certifying `IsPlanarFramework` on `Fin n`. -/
def checkPlanarRational {n : ℕ} (adj : Fin n → Fin n → Bool) (q : Fin n → ℚ × ℚ)
    (i₀ i₁ i₂ : Fin n) : Bool :=
  decide (∀ i j : Fin n, i ≠ j → q i ≠ q j) &&
  decide (cross2Q (q i₀) (q i₁) (q i₂) ≠ 0) &&
  decide (∀ i j k : Fin n, i < j → adj i j = true → notOnOpenSegQ (q i) (q j) (q k) = true) &&
  decide (∀ i₁ j₁ i₂ j₂ : Fin n, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
    adj i₁ j₁ = true → adj i₂ j₂ = true →
    disjointOpenSegQ (q i₁) (q j₁) (q i₂) (q j₂) = true)

private theorem mem_openSegment_ratPoint {a b : ℚ × ℚ} {x : Plane}
    (hx : x ∈ openSegment ℝ (ratPoint a) (ratPoint b)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      x 0 = (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) ∧
      x 1 = (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨t, ht0, ht1, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply_module]

private theorem not_mem_openSegment_of_notOnOpenSegQ {a b c : ℚ × ℚ} (hab : a ≠ b)
    (h : notOnOpenSegQ a b c = true) :
    ratPoint c ∉ openSegment ℝ (ratPoint a) (ratPoint b) := by
  intro hmem
  obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSegment_ratPoint hmem
  simp only [ratPoint_apply_zero, ratPoint_apply_one] at hx0 hx1
  have hcrossR : ((cross2Q a b c : ℚ) : ℝ) = 0 := by
    simp only [cross2Q, Rat.cast_sub, Rat.cast_mul]
    rw [hx0, hx1]; ring
  have hcross : cross2Q a b c = 0 := Rat.cast_eq_zero.mp hcrossR
  have hsq_pos : 0 < ((b.1 : ℝ) - (a.1 : ℝ)) ^ 2 + ((b.2 : ℝ) - (a.2 : ℝ)) ^ 2 := by
    by_contra hle
    have h1 : (b.1 : ℝ) - (a.1 : ℝ) = 0 := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - (a.1 : ℝ)), sq_nonneg ((b.2 : ℝ) - (a.2 : ℝ))]
    have h2 : (b.2 : ℝ) - (a.2 : ℝ) = 0 := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - (a.1 : ℝ)), sq_nonneg ((b.2 : ℝ) - (a.2 : ℝ))]
    exact hab (Prod.ext (Rat.cast_injective (sub_eq_zero.mp h1)).symm
      (Rat.cast_injective (sub_eq_zero.mp h2)).symm)
  have hdotR : ((dotSubQ c a c b : ℚ) : ℝ) < 0 := by
    have heq : ((dotSubQ c a c b : ℚ) : ℝ) =
        -t * (1 - t) * (((b.1 : ℝ) - (a.1 : ℝ)) ^ 2 + ((b.2 : ℝ) - (a.2 : ℝ)) ^ 2) := by
      simp only [dotSubQ, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
      rw [hx0, hx1]; ring
    rw [heq]
    have ht_pos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    nlinarith [mul_pos ht_pos hsq_pos]
  have hdot : ¬ (0 ≤ dotSubQ c a c b) := fun hge ↦
    not_lt_of_ge (by exact_mod_cast hge : (0 : ℝ) ≤ (dotSubQ c a c b : ℝ)) hdotR
  simp only [notOnOpenSegQ, decide_eq_true_eq] at h
  exact h.elim (fun hne ↦ hne hcross) hdot

private theorem not_sepLineQ_of_inter {a b c d : ℚ × ℚ} {x : Plane}
    (hab : x ∈ openSegment ℝ (ratPoint a) (ratPoint b))
    (hcd : x ∈ openSegment ℝ (ratPoint c) (ratPoint d)) :
    sepLineQ a b c d = false := by
  by_contra htrue
  have hs : sepLineQ a b c d = true := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨t, _, _, htx0, htx1⟩ := mem_openSegment_ratPoint hab
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSegment_ratPoint hcd
  have hL_ab : ((b.1 : ℝ) - a.1) * (x 1 - a.2) - ((b.2 : ℝ) - a.2) * (x 0 - a.1) = 0 := by
    rw [htx0, htx1]; ring
  have hL_cd : ((b.1 : ℝ) - a.1) * (x 1 - a.2) - ((b.2 : ℝ) - a.2) * (x 0 - a.1) =
      (1 - s) * (cross2Q a b c : ℝ) + s * (cross2Q a b d : ℝ) := by
    simp only [cross2Q, Rat.cast_sub, Rat.cast_mul]
    rw [hsx0, hsx1]; ring
  have hzero : (1 - s) * (cross2Q a b c : ℝ) + s * (cross2Q a b d : ℝ) = 0 :=
    hL_cd.symm.trans hL_ab
  simp only [sepLineQ, decide_eq_true_eq] at hs
  rcases hs with ⟨h1, h2, hpos⟩ | ⟨h1, h2, hneg⟩
  · have h1R : (0 : ℝ) ≤ cross2Q a b c := by exact_mod_cast h1
    have h2R : (0 : ℝ) ≤ cross2Q a b d := by exact_mod_cast h2
    rcases hpos with hp1 | hp2
    · have hp1R : (0 : ℝ) < cross2Q a b c := by exact_mod_cast hp1
      nlinarith
    · have hp2R : (0 : ℝ) < cross2Q a b d := by exact_mod_cast hp2
      nlinarith
  · have h1R : (cross2Q a b c : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2R : (cross2Q a b d : ℝ) ≤ 0 := by exact_mod_cast h2
    rcases hneg with hn1 | hn2
    · have hn1R : (cross2Q a b c : ℝ) < 0 := by exact_mod_cast hn1
      nlinarith
    · have hn2R : (cross2Q a b d : ℝ) < 0 := by exact_mod_cast hn2
      nlinarith

private theorem disjoint_openSegment_of_disjointOpenSegQ {a b c d : ℚ × ℚ} (hab_ne : a ≠ b)
    (h : disjointOpenSegQ a b c d = true) :
    Disjoint (openSegment ℝ (ratPoint a) (ratPoint b))
      (openSegment ℝ (ratPoint c) (ratPoint d)) := by
  rw [Set.disjoint_left]
  intro x hxab hxcd
  have h1 := not_sepLineQ_of_inter hxab hxcd
  have h2 := not_sepLineQ_of_inter hxcd hxab
  simp only [disjointOpenSegQ, h1, h2, Bool.false_or, decide_eq_true_eq] at h
  rcases h with ⟨_, _, hcol⟩
  obtain ⟨t, ht0, ht1, htx0, htx1⟩ := mem_openSegment_ratPoint hxab
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSegment_ratPoint hxcd
  have hsq_pos : 0 < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
    by_contra hle
    have hx : (b.1 : ℝ) - a.1 = 0 := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
    have hy : (b.2 : ℝ) - a.2 = 0 := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
    exact hab_ne (Prod.ext (Rat.cast_injective (sub_eq_zero.mp hx)).symm
      (Rat.cast_injective (sub_eq_zero.mp hy)).symm)
  rcases hcol with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · have hcR : (dotSubQ c a b a : ℝ) ≤ 0 := by exact_mod_cast hc
    have hdR : (dotSubQ d a b a : ℝ) ≤ 0 := by exact_mod_cast hd
    have hpos : (x 0 - a.1) * ((b.1 : ℝ) - a.1) + (x 1 - a.2) * ((b.2 : ℝ) - a.2) =
        t * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) := by
      rw [htx0, htx1]; ring
    have hle : (x 0 - a.1) * ((b.1 : ℝ) - a.1) + (x 1 - a.2) * ((b.2 : ℝ) - a.2) =
        (1 - s) * (dotSubQ c a b a : ℝ) + s * (dotSubQ d a b a : ℝ) := by
      simp only [dotSubQ, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
      rw [hsx0, hsx1]; ring
    nlinarith [mul_pos ht0 hsq_pos]
  · have hcR : (0 : ℝ) ≤ dotSubQ c b b a := by exact_mod_cast hc
    have hdR : (0 : ℝ) ≤ dotSubQ d b b a := by exact_mod_cast hd
    have hneg : (x 0 - b.1) * ((b.1 : ℝ) - a.1) + (x 1 - b.2) * ((b.2 : ℝ) - a.2) =
        -(1 - t) * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) := by
      rw [htx0, htx1]; ring
    have hge : (x 0 - b.1) * ((b.1 : ℝ) - a.1) + (x 1 - b.2) * ((b.2 : ℝ) - a.2) =
        (1 - s) * (dotSubQ c b b a : ℝ) + s * (dotSubQ d b b a : ℝ) := by
      simp only [dotSubQ, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
      rw [hsx0, hsx1]; ring
    have h1t : 0 < 1 - t := by linarith
    nlinarith [mul_pos h1t hsq_pos]

private theorem affineSpan_eq_top_of_cross2Q_ne_zero {n : ℕ} (q : Fin n → ℚ × ℚ)
    {i₀ i₁ i₂ : Fin n} (hcross : cross2Q (q i₀) (q i₁) (q i₂) ≠ 0) :
    affineSpan ℝ (Set.range fun i ↦ ratPoint (q i)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  set p : Fin n → Plane := fun i ↦ ratPoint (q i)
  have hdet : (cross2Q (q i₀) (q i₁) (q i₂) : ℝ) ≠ 0 := by exact_mod_cast hcross
  set D : ℝ := (cross2Q (q i₀) (q i₁) (q i₂) : ℝ)
  set α : ℝ := ((w 0 - (q i₀).1) * ((q i₂).2 - (q i₀).2) -
    (w 1 - (q i₀).2) * ((q i₂).1 - (q i₀).1)) / D
  set β : ℝ := (((q i₁).1 - (q i₀).1) * (w 1 - (q i₀).2) -
    ((q i₁).2 - (q i₀).2) * (w 0 - (q i₀).1)) / D
  let idx : Fin 3 → Fin n := ![i₀, i₁, i₂]
  let wts : Fin 3 → ℝ := ![1 - α - β, α, β]
  have hw_sum : ∑ k : Fin 3, wts k = 1 := by
    simp [wts, Fin.sum_univ_three]; ring
  have hw_eq : Finset.univ.affineCombination ℝ (p ∘ idx) wts = w := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (p i₀)]
    ext c
    have hc0 : (p (idx 0) -ᵥ p i₀) c = 0 := by simp [idx]
    have hc1 : (p (idx 1) -ᵥ p i₀) c = p i₁ c - p i₀ c := rfl
    have hc2 : (p (idx 2) -ᵥ p i₀) c = p i₂ c - p i₀ c := rfl
    have hw0 : wts 0 = 1 - α - β := rfl
    have hw1 : wts 1 = α := rfl
    have hw2 : wts 2 = β := rfl
    simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Function.comp_apply,
      vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1, hc2, hw0, hw1, hw2]
    have hfin2 : c = 0 ∨ c = 1 := by clear * -; decide +revert
    rcases hfin2 with rfl | rfl
    · simp only [p, ratPoint_apply_zero, α, β]
      field_simp [hdet]
      simp only [D, cross2Q, Rat.cast_sub, Rat.cast_mul]; ring
    · simp only [p, ratPoint_apply_one, α, β]
      field_simp [hdet]
      simp only [D, cross2Q, Rat.cast_sub, Rat.cast_mul]; ring
  rw [← hw_eq]
  exact affineSpan_mono ℝ (Set.range_comp_subset_range idx p)
    (affineCombination_mem_affineSpan hw_sum (p ∘ idx))

/-- Soundness of `checkPlanarRational`: if `checkPlanarRational adj q i₀ i₁ i₂ = true`, then
`(graphOfBoolAdj adj hsym hdiag, fun i ↦ ratPoint (q i))` is a valid planar framework. -/
theorem isPlanarFramework_of_checkPlanarRational {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hdiag : ∀ i, adj i i = false)
    (q : Fin n → ℚ × ℚ) {i₀ i₁ i₂ : Fin n}
    (hcheck : checkPlanarRational adj q i₀ i₁ i₂ = true) :
    IsPlanarFramework (graphOfBoolAdj adj hsym hdiag) (fun i ↦ ratPoint (q i)) := by
  simp only [checkPlanarRational, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hinjQ, hcross⟩, hvtx⟩, hedge⟩
  have hinj : Function.Injective (fun i ↦ ratPoint (q i)) := fun i j hij ↦ by
    by_contra hne; exact hinjQ i j hne (ratPoint_injective hij)
  rw [isPlanarFramework_iff]
  refine ⟨hinj, affineSpan_eq_top_of_cross2Q_ne_zero q hcross, ?_⟩
  rw [isNonCrossingBars_iff]
  have ordEdge : ∀ u v : Fin n, adj u v = true →
      ∃ a b : Fin n, a < b ∧ adj a b = true ∧ (s(u, v) : Sym2 (Fin n)) = s(a, b) ∧
        openSegment ℝ (ratPoint (q u)) (ratPoint (q v)) =
          openSegment ℝ (ratPoint (q a)) (ratPoint (q b)) := by
    intro u v huv
    have hne : u ≠ v := fun h ↦ by subst h; rw [hdiag u] at huv; cases huv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨u, v, hlt, huv, rfl, rfl⟩
    · exact ⟨v, u, hgt, by rwa [hsym v u], Sym2.eq_swap, openSegment_symm ℝ _ _⟩
  refine ⟨fun {u₁ v₁ u₂ v₂} h₁ h₂ hne_sym ↦ ?_, fun ⦃u v⦄ k huv ↦ ?_⟩
  · obtain ⟨a₁, b₁, hlt₁, hadj₁, hs₁, hseg₁⟩ := ordEdge u₁ v₁ h₁
    obtain ⟨a₂, b₂, hlt₂, hadj₂, hs₂, hseg₂⟩ := ordEdge u₂ v₂ h₂
    have hne_pair : (a₁, b₁) ≠ (a₂, b₂) := fun hp ↦ by
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact hne_sym (hs₁.trans hs₂.symm)
    rw [hseg₁, hseg₂]
    exact disjoint_openSegment_of_disjointOpenSegQ (hinjQ a₁ b₁ hlt₁.ne)
      (hedge a₁ b₁ a₂ b₂ hlt₁ hlt₂ hne_pair hadj₁ hadj₂)
  · obtain ⟨a, b, hlt, hadj, _, hseg⟩ := ordEdge u v huv
    rw [hseg]
    exact not_mem_openSegment_of_notOnOpenSegQ (hinjQ a b hlt.ne) (hvtx a b k hlt hadj)

/-! ### Rational dihedral actions for $\mathcal{C}_s$, $\mathcal{C}_{2v}$, $\mathcal{C}_{4v}$ -/

/-- Builds a `MulAction Γ α` from a map `act` satisfying decidable identity and associativity laws.
-/
@[instance_reducible]
def mulActionOfChecked {Γ α : Type*} [Group Γ] (act : Γ → α → α)
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)) :
    MulAction Γ α where
  smul := act
  one_smul := hone
  mul_smul := hmul

/-- Rational plane action of $\mathcal{C}_s = \mathrm{DihedralGroup}\,1$ (vertical mirror $x = 0$).
-/
def dihedralRatAct1 : DihedralGroup 1 → ℚ × ℚ → ℚ × ℚ
  | DihedralGroup.r _, (x, y) => (x, y)
  | DihedralGroup.sr _, (x, y) => (-x, y)

/-- Rational plane action of $\mathcal{C}_{2v} = \mathrm{DihedralGroup}\,2$. -/
def dihedralRatAct2 : DihedralGroup 2 → ℚ × ℚ → ℚ × ℚ
  | DihedralGroup.r i, (x, y) => if i = 0 then (x, y) else (-x, -y)
  | DihedralGroup.sr i, (x, y) => if i = 0 then (-x, y) else (x, -y)

/-- Rational plane action of $\mathcal{C}_{4v} = \mathrm{DihedralGroup}\,4$. -/
def dihedralRatAct4 : DihedralGroup 4 → ℚ × ℚ → ℚ × ℚ
  | DihedralGroup.r i, (x, y) =>
      if i = 0 then (x, y) else if i = 1 then (-y, x) else if i = 2 then (-x, -y) else (y, -x)
  | DihedralGroup.sr i, (x, y) =>
      if i = 0 then (-x, y) else if i = 1 then (y, x) else if i = 2 then (x, -y) else (-y, -x)

theorem dihedralPlaneRep_one_ratPoint (g : DihedralGroup 1) (xy : ℚ × ℚ) :
    dihedralPlaneRep 1 g (ratPoint xy) = ratPoint (dihedralRatAct1 g xy) := by
  rcases xy with ⟨x, y⟩
  have h0 : dihedralAngle 1 0 = 0 := by rw [dihedralAngle_def, ZMod.val_zero]; simp
  cases g with
  | r i =>
    rw [Subsingleton.elim i 0, dihedralPlaneRep_r, h0]
    ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp [dihedralRatAct1]
  | sr i =>
    rw [Subsingleton.elim i 0, dihedralPlaneRep_sr, h0]
    ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp [dihedralRatAct1]

theorem dihedralPlaneRep_two_ratPoint (g : DihedralGroup 2) (xy : ℚ × ℚ) :
    dihedralPlaneRep 2 g (ratPoint xy) = ratPoint (dihedralRatAct2 g xy) := by
  rcases xy with ⟨x, y⟩
  have h0 : dihedralAngle 2 0 = 0 := by rw [dihedralAngle_def, ZMod.val_zero]; simp
  have h1 : dihedralAngle 2 1 = Real.pi := by
    rw [dihedralAngle_def]; change 2 * Real.pi * ((1 : ℕ) : ℝ) / 2 = Real.pi; ring
  cases g with
  | r i =>
    rcases (by decide +revert : i = 0 ∨ i = 1) with rfl | rfl
    · rw [dihedralPlaneRep_r, h0]
      ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp [dihedralRatAct2]
    · rw [dihedralPlaneRep_r, h1]
      ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp [dihedralRatAct2]
  | sr i =>
    rcases (by decide +revert : i = 0 ∨ i = 1) with rfl | rfl
    · rw [dihedralPlaneRep_sr, h0]
      ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp [dihedralRatAct2]
    · rw [dihedralPlaneRep_sr, h1]
      ext c; rcases (by decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp [dihedralRatAct2]

theorem dihedralPlaneRep_four_ratPoint (g : DihedralGroup 4) (xy : ℚ × ℚ) :
    dihedralPlaneRep 4 g (ratPoint xy) = ratPoint (dihedralRatAct4 g xy) := by
  rcases xy with ⟨x, y⟩
  have h0 : dihedralAngle 4 0 = 0 := by rw [dihedralAngle_def, ZMod.val_zero]; simp
  have h1 : dihedralAngle 4 1 = Real.pi / 2 := by
    rw [dihedralAngle_def]; change 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 = Real.pi / 2; ring
  have h2 : dihedralAngle 4 2 = Real.pi := by
    rw [dihedralAngle_def]; change 2 * Real.pi * ((2 : ℕ) : ℝ) / 4 = Real.pi; ring
  have h3 : dihedralAngle 4 3 = Real.pi / 2 + Real.pi := by
    rw [dihedralAngle_def]; change 2 * Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi / 2 + Real.pi; ring
  cases g with
  | r i =>
    rcases (by clear * -; decide +revert : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl
    · rw [dihedralPlaneRep_r, h0, show dihedralRatAct4 (DihedralGroup.r 0) (x, y) = (x, y) from rfl]
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    · rw [dihedralPlaneRep_r, h1,
        show dihedralRatAct4 (DihedralGroup.r 1) (x, y) = (-y, x) from rfl]
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    · rw [dihedralPlaneRep_r, h2,
        show dihedralRatAct4 (DihedralGroup.r 2) (x, y) = (-x, -y) from rfl]
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    · rw [dihedralPlaneRep_r, h3,
        show dihedralRatAct4 (DihedralGroup.r 3) (x, y) = (y, -x) from rfl]
      ext c
      rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        simp [Real.cos_add_pi, Real.sin_add_pi]
  | sr i =>
    rcases (by clear * -; decide +revert : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl
    · rw [dihedralPlaneRep_sr, h0,
        show dihedralRatAct4 (DihedralGroup.sr 0) (x, y) = (-x, y) from rfl]
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    · rw [dihedralPlaneRep_sr, h1,
        show dihedralRatAct4 (DihedralGroup.sr 1) (x, y) = (y, x) from rfl]
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    · rw [dihedralPlaneRep_sr, h2,
        show dihedralRatAct4 (DihedralGroup.sr 2) (x, y) = (x, -y) from rfl]
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    · rw [dihedralPlaneRep_sr, h3,
        show dihedralRatAct4 (DihedralGroup.sr 3) (x, y) = (-y, -x) from rfl]
      ext c
      rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        simp [Real.cos_add_pi, Real.sin_add_pi]

theorem isEquivariantConfig_dihedral_one {n : ℕ} [MulAction (DihedralGroup 1) (Fin n)]
    (q : Fin n → ℚ × ℚ)
    (h : ∀ g : DihedralGroup 1, ∀ i : Fin n, q (g • i) = dihedralRatAct1 g (q i)) :
    IsEquivariantConfig (dihedralPlaneRep 1) (fun i ↦ ratPoint (q i)) := by
  rw [isEquivariantConfig_iff]
  intro g i
  rw [dihedralPlaneRep_one_ratPoint, h g i]

theorem isEquivariantConfig_dihedral_two {n : ℕ} [MulAction (DihedralGroup 2) (Fin n)]
    (q : Fin n → ℚ × ℚ)
    (h : ∀ g : DihedralGroup 2, ∀ i : Fin n, q (g • i) = dihedralRatAct2 g (q i)) :
    IsEquivariantConfig (dihedralPlaneRep 2) (fun i ↦ ratPoint (q i)) := by
  rw [isEquivariantConfig_iff]
  intro g i
  rw [dihedralPlaneRep_two_ratPoint, h g i]

theorem isEquivariantConfig_dihedral_four {n : ℕ} [MulAction (DihedralGroup 4) (Fin n)]
    (q : Fin n → ℚ × ℚ)
    (h : ∀ g : DihedralGroup 4, ∀ i : Fin n, q (g • i) = dihedralRatAct4 g (q i)) :
    IsEquivariantConfig (dihedralPlaneRep 4) (fun i ↦ ratPoint (q i)) := by
  rw [isEquivariantConfig_iff]
  intro g i
  rw [dihedralPlaneRep_four_ratPoint, h g i]

end Papers.arxiv_2108_06620
