module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Coordinate Lines, ACL Predicates, and Weak Derivatives

Defines standard coordinate-line parametrizations `coordUnit` and `coordLine`, the coordinatewise
Absolutely Continuous on Lines predicates `IsACLAlong` and `IsACL`, and proves that an
`IsACLAlong` map whose classical directional derivative agrees a.e. along lines with a locally
integrable candidate is weakly differentiable (`hasWeakLineDerivOn_of_isACLAlong`).

## Main declarations

- `Papers.arxiv_2106_15449.coordUnit`, `Papers.arxiv_2106_15449.coordLine`,
  `Papers.arxiv_2106_15449.coordLine_eq_orthogonalLineEquiv`.
- `Papers.arxiv_2106_15449.IsACLAlong`, `Papers.arxiv_2106_15449.IsACL`,
  `Papers.arxiv_2106_15449.IsACLAlong.lipschitzWith_comp`,
  `Papers.arxiv_2106_15449.IsACL.lipschitzWith_comp`.
- `Papers.arxiv_2106_15449.exists_finset_Ioo_cover_of_isCompact_subset_isOpen`,
  `Papers.arxiv_2106_15449.exists_finset_Ioo_cover_testFunction_coordLine`,
  `Papers.arxiv_2106_15449.integral_lineDeriv_smul_eq_neg_integral_smul_of_coordLine_ibp`,
  `Papers.arxiv_2106_15449.hasWeakLineDerivOn_of_isACLAlong`.

## Source correspondence

Infrastructure supporting Sections 3 and 4 of `main.tex`
(`arXiv:2106.15449v1`), specifically Lemma 3.3, Proposition 3.4,
Proposition 3.5, and Theorem 1.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15449

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Coordinate line parametrization and ACL predicates -/

section CoordLine

variable {n : ℕ}

/-- The `j`-th standard unit coordinate vector in `EuclideanSpace ℝ (Fin n)`. -/
def coordUnit (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j (1 : ℝ)

/-- Definitional equation for `Papers.«arxiv-2106.15449».coordUnit`. -/
theorem coordUnit_def (j : Fin n) :
    coordUnit j = EuclideanSpace.single j (1 : ℝ) := by
  unfold coordUnit; rfl

@[simp, grind =]
theorem coordUnit_apply (j i : Fin n) :
    coordUnit j i = if i = j then 1 else 0 := by
  simp [coordUnit, PiLp.single_apply]

/-- Every standard coordinate vector has Euclidean norm `1`. -/
@[simp]
theorem norm_coordUnit (j : Fin n) : ‖coordUnit j‖ = 1 := by
  rw [coordUnit, PiLp.norm_single, norm_one]

@[simp, grind =]
theorem inner_coordUnit_left (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪coordUnit j, x⟫_ℝ = x j := by
  simpa [coordUnit] using EuclideanSpace.inner_single_left j (1 : ℝ) x

@[simp, grind =]
theorem inner_coordUnit_right (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, coordUnit j⟫_ℝ = x j := by
  simpa [coordUnit] using EuclideanSpace.inner_single_right j (1 : ℝ) x

/-- Parametrization of the line parallel to `coordUnit j` passing through `y : (ℝ ∙ coordUnit j)ᗮ`
at height `t : ℝ`. -/
def coordLine (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (y : EuclideanSpace ℝ (Fin n)) + t • coordUnit j

/-- Definitional equation for `Papers.«arxiv-2106.15449».coordLine`. -/
theorem coordLine_def (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) (t : ℝ) :
    coordLine j y t = (y : EuclideanSpace ℝ (Fin n)) + t • coordUnit j := by
  unfold coordLine; rfl

/-- `coordLine j y t` agrees with `TauCeti.orthogonalLineEquiv` at `(y, t)`. -/
theorem coordLine_eq_orthogonalLineEquiv (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) (t : ℝ) :
    coordLine j y t = TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j) (y, t) := by
  rw [coordLine_def, TauCeti.orthogonalLineEquiv_apply]

/-- The coordinate-line parametrization `t ↦ coordLine j y t` is continuous. -/
@[fun_prop]
theorem continuous_coordLine (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) :
    Continuous (coordLine j y) := by
  have h : coordLine j y = fun t ↦ (y : EuclideanSpace ℝ (Fin n)) + t • coordUnit j :=
    funext (coordLine_def j y)
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- The coordinate-line parametrization `t ↦ coordLine j y t` has derivative `coordUnit j`. -/
theorem hasDerivAt_coordLine (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) (t : ℝ) :
    HasDerivAt (coordLine j y) (coordUnit j) t := by
  have h : coordLine j y = fun s ↦ (y : EuclideanSpace ℝ (Fin n)) + s • coordUnit j :=
    funext (coordLine_def j y)
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (coordUnit j)).const_add
    (y : EuclideanSpace ℝ (Fin n))

/-- Shifting the parameter of `coordLine j y` by `h` translates by `h • coordUnit j`. -/
theorem coordLine_add (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) (t h : ℝ) :
    coordLine j y (t + h) = coordLine j y t + h • coordUnit j := by
  simp only [coordLine_def, add_smul, add_assoc]

/-- The `j`-th coordinate of `coordLine j y t` is `t`. -/
@[simp, grind =]
theorem coordLine_apply_self (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) (t : ℝ) :
    coordLine j y t j = t := by
  rw [← inner_coordUnit_left, coordLine_def, TauCeti.inner_add_smul _ (norm_coordUnit j)]

/-- For `i ≠ j`, the `i`-th coordinate of `coordLine j y t` agrees with `y i`. -/
theorem coordLine_apply_of_ne (j : Fin n) (y : (ℝ ∙ coordUnit j)ᗮ) (t : ℝ) {i : Fin n}
    (hij : i ≠ j) : coordLine j y t i = (y : EuclideanSpace ℝ (Fin n)) i := by
  rw [coordLine_def]
  simp [hij]

/-- The slice `{t : ℝ | coordLine j y t ∈ Ω}` of an open set `Ω` is open in `ℝ`. -/
theorem isOpen_preimage_coordLine (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n)
    (y : (ℝ ∙ coordUnit j)ᗮ) :
    IsOpen {t : ℝ | coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))} :=
  Ω.isOpen.preimage (continuous_coordLine j y)

/-- Reconstructing `x` from its orthogonal-line coordinates along `coordUnit j`. -/
theorem coordLine_orthogonalLineEquiv_symm (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordLine j ((TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)).symm x).1
      ((TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)).symm x).2 = x := by
  rw [coordLine_eq_orthogonalLineEquiv]
  exact (TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)).apply_symm_apply x

end CoordLine

section ACLDef

variable {n : ℕ} {β : Type*} [PseudoMetricSpace β]

/-- A function `f` is **absolutely continuous along the `j`-th coordinate lines** on `Ω` if for
almost every transverse point `y : (ℝ ∙ coordUnit j)ᗮ`, `t ↦ f (coordLine j y t)` is absolutely
continuous on every compact interval `[a, b]` whose image under `coordLine j y` lies in `Ω`. -/
def IsACLAlong (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → β) : Prop :=
  ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
    (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
    AbsolutelyContinuousOnInterval (fun t ↦ f (coordLine j y t)) a b

/-- Definitional equation for `Papers.«arxiv-2106.15449».IsACLAlong`. -/
theorem isACLAlong_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → β) :
    IsACLAlong Ω j f = (∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      AbsolutelyContinuousOnInterval (fun t ↦ f (coordLine j y t)) a b) := by
  unfold IsACLAlong; rfl

@[simp, grind =]
theorem isACLAlong_iff (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → β) :
    IsACLAlong Ω j f ↔ ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      AbsolutelyContinuousOnInterval (fun t ↦ f (coordLine j y t)) a b := by
  unfold IsACLAlong; rfl

/-- A function `f` is **absolutely continuous on lines** (`ACL`) on `Ω` if it is absolutely
continuous along every coordinate direction `j : Fin n`. -/
def IsACL (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → β) : Prop :=
  ∀ j : Fin n, IsACLAlong Ω j f

/-- Definitional equation for `Papers.«arxiv-2106.15449».IsACL`. -/
theorem isACL_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → β) :
    IsACL Ω f = (∀ j : Fin n, IsACLAlong Ω j f) := by
  unfold IsACL; rfl

@[simp, grind =]
theorem isACL_iff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → β) :
    IsACL Ω f ↔ ∀ j : Fin n, IsACLAlong Ω j f := by
  unfold IsACL; rfl

/-- `IsACLAlong` is antitone in the open domain `Ω`. -/
theorem IsACLAlong.mono {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω' ≤ Ω) {j : Fin n}
    {f : EuclideanSpace ℝ (Fin n) → β} (hf : IsACLAlong Ω j f) : IsACLAlong Ω' j f := by
  rw [isACLAlong_iff] at hf ⊢
  filter_upwards [hf] with y hy a b hab hsub
  exact hy a b hab fun t ht ↦ hΩ (hsub t ht)

/-- `IsACL` is antitone in the open domain `Ω`. -/
theorem IsACL.mono {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω' ≤ Ω)
    {f : EuclideanSpace ℝ (Fin n) → β} (hf : IsACL Ω f) : IsACL Ω' f :=
  fun j ↦ (hf j).mono hΩ


/-- Post-composing an `IsACLAlong` function with a Lipschitz map preserves `IsACLAlong`. -/
theorem IsACLAlong.lipschitzWith_comp {γ : Type*} [PseudoMetricSpace γ]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n} {f : EuclideanSpace ℝ (Fin n) → β}
    (hf : IsACLAlong Ω j f) {g : β → γ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    IsACLAlong Ω j (g ∘ f) := by
  rw [isACLAlong_iff] at hf ⊢
  filter_upwards [hf] with y hy a b hab hsub
  exact hg.comp_absolutelyContinuousOnInterval (hy a b hab hsub)

/-- Post-composing an `IsACL` function with a Lipschitz map preserves `IsACL`. -/
theorem IsACL.lipschitzWith_comp {γ : Type*} [PseudoMetricSpace γ]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → β}
    (hf : IsACL Ω f) {g : β → γ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    IsACL Ω (g ∘ f) :=
  fun j ↦ (hf j).lipschitzWith_comp hg

end ACLDef

/-! ### Weak differentiability from ACL and coordinate-line integration by parts -/

section WeakDerivOfACL

/-- Any compact subset `K` of an open set `S ⊆ ℝ` is covered by finitely many open intervals
`(a_k, b_k)` whose closures `[a_k, b_k]` are pairwise disjoint and contained in `S`. -/
theorem exists_finset_Ioo_cover_of_isCompact_subset_isOpen {S K : Set ℝ}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ I : Finset (ℝ × ℝ),
      (∀ p ∈ I, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ S) ∧
      (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      K ⊆ ⋃ p ∈ I, Ioo p.1 p.2 := by
  classical
  have hopen_comp : ∀ t : K, IsOpen (connectedComponentIn S t.1) := fun _ ↦ hS.connectedComponentIn
  have hcov : K ⊆ ⋃ t : K, connectedComponentIn S t.1 := fun t ht ↦
    mem_iUnion.2 ⟨⟨t, ht⟩, mem_connectedComponentIn (hKS ht)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun t : K ↦ connectedComponentIn S t.1) hopen_comp hcov
  let compSet : Finset (Set ℝ) := T.image fun t : K ↦ connectedComponentIn S t.1
  have hcomp_open : ∀ C ∈ compSet, IsOpen C := by
    intro C hC
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hC
    exact hS.connectedComponentIn
  have hcomp_sub : ∀ C ∈ compSet, C ⊆ S := by
    intro C hC
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hC
    exact connectedComponentIn_subset S t.1
  have hcomp_ord : ∀ C ∈ compSet, C.OrdConnected := by
    intro C hC
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hC
    exact isPreconnected_connectedComponentIn.ordConnected
  have hcomp_disj : ∀ C₁ ∈ compSet, ∀ C₂ ∈ compSet, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.1 hC₁
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.1 hC₂
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
    exact (connectedComponentIn_eq hx₁).trans (connectedComponentIn_eq hx₂).symm
  have hK_cov : K ⊆ ⋃ C ∈ compSet, C := by
    intro t ht
    obtain ⟨u, huT, htu⟩ := mem_iUnion₂.1 (hT ht)
    exact mem_iUnion₂.2 ⟨connectedComponentIn S u.1, Finset.mem_image_of_mem _ huT, htu⟩
  have hKC_compact : ∀ C ∈ compSet, IsCompact (K ∩ C) := by
    intro C hC
    have heq : K ∩ C = K \ ⋃ C' ∈ compSet.erase C, C' := by
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff, mem_iUnion₂, Finset.mem_erase]
      refine ⟨fun ⟨hxK, hxC⟩ ↦ ⟨hxK, fun ⟨C', ⟨hC'ne, hC'mem⟩, hxC'⟩ ↦
        (Set.disjoint_left.1 (hcomp_disj C hC C' hC'mem hC'ne.symm) hxC) hxC'⟩, ?_⟩
      rintro ⟨hxK, hnot⟩
      refine ⟨hxK, ?_⟩
      obtain ⟨C', hC'mem, hxC'⟩ := mem_iUnion₂.1 (hK_cov hxK)
      by_cases hC'C : C' = C
      · exact hC'C ▸ hxC'
      · exact False.elim (hnot ⟨C', ⟨hC'C, hC'mem⟩, hxC'⟩)
    rw [heq]
    exact hK.diff (isOpen_biUnion fun C' hC' ↦ hcomp_open C' (Finset.mem_of_mem_erase hC'))
  let compPos : Finset (Set ℝ) := compSet.filter fun C ↦ (K ∩ C).Nonempty
  have hpair_aux : ∀ C : Set ℝ, ∃ p : ℝ × ℝ,
      C ∈ compPos →
        p.1 < p.2 ∧ Icc p.1 p.2 ⊆ C ∧ K ∩ C ⊆ Ioo p.1 p.2 := by
    intro C
    by_cases hC : C ∈ compPos
    · have hCmem : C ∈ compSet := (Finset.mem_filter.1 hC).1
      have hne : (K ∩ C).Nonempty := (Finset.mem_filter.1 hC).2
      have hcomp := hKC_compact C hCmem
      obtain ⟨m, hm⟩ := hcomp.exists_isLeast hne
      obtain ⟨M, hM⟩ := hcomp.exists_isGreatest hne
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 (hcomp_open C hCmem) m hm.1.2
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 (hcomp_open C hCmem) M hM.1.2
      let a := m - r₁ / 2
      let b := M + r₂ / 2
      have haC : a ∈ C := by
        refine hball₁ ?_
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp [a]
        rw [show m - r₁ / 2 - m = -(r₁ / 2) by ring, abs_neg, abs_of_pos (half_pos hr₁)]
        exact half_lt_self hr₁
      have hbC : b ∈ C := by
        refine hball₂ ?_
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp [b]
        rw [show M + r₂ / 2 - M = r₂ / 2 by ring, abs_of_pos (half_pos hr₂)]
        exact half_lt_self hr₂
      have hmM : m ≤ M := hm.2 hM.1
      have hab : a < b := by dsimp [a, b]; linarith
      refine ⟨(a, b), fun _ ↦ ⟨hab, (hcomp_ord C hCmem).out haC hbC, fun x hx ↦ ?_⟩⟩
      exact ⟨by dsimp [a]; linarith [hm.2 hx], by dsimp [b]; linarith [hM.2 hx]⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hC⟩
  choose pair hpair using hpair_aux
  refine ⟨compPos.image pair, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hlt, hsubC, _⟩ := hpair C hC
    exact ⟨hlt, hsubC.trans (hcomp_sub C (Finset.mem_filter.1 hC).1)⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.1 hp₂
    have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg pair h)
    have hdisj := hcomp_disj C₁ (Finset.mem_filter.1 hC₁).1 C₂ (Finset.mem_filter.1 hC₂).1 hCne
    exact hdisj.mono (hpair C₁ hC₁).2.1 (hpair C₂ hC₂).2.1
  · intro t ht
    obtain ⟨C, hCmem, htC⟩ := mem_iUnion₂.1 (hK_cov ht)
    have hCpos : C ∈ compPos := Finset.mem_filter.2 ⟨hCmem, ⟨t, ht, htC⟩⟩
    exact mem_iUnion₂.2 ⟨pair C, Finset.mem_image_of_mem _ hCpos, (hpair C hCpos).2.2 ⟨ht, htC⟩⟩

/-- For a test function `φ : 𝓓(Ω, ℝ)` and any coordinate line `coordLine j y`, the compact
slice `{t | coordLine j y t ∈ tsupport φ}` is covered by finitely many open intervals `(a_k, b_k)`
whose closures `[a_k, b_k]` are pairwise disjoint and mapped into `Ω` by `coordLine j y`. -/
theorem exists_finset_Ioo_cover_testFunction_coordLine {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) (j : Fin n)
    (y : (ℝ ∙ coordUnit j)ᗮ) :
    ∃ I : Finset (ℝ × ℝ),
      (∀ p ∈ I, p.1 < p.2 ∧
        ∀ t ∈ Icc p.1 p.2, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      {t : ℝ | coordLine j y t ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)} ⊆
        ⋃ p ∈ I, Ioo p.1 p.2 := by
  let S : Set ℝ := {t : ℝ | coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  let K : Set ℝ := {t : ℝ | coordLine j y t ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)}
  have hS : IsOpen S := isOpen_preimage_coordLine Ω j y
  have hK_closed : IsClosed K :=
    (isClosed_tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)).preimage (continuous_coordLine j y)
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let M : ℝ := max R 0
  have hK_sub_Icc : K ⊆ Icc (-M) M := by
    intro t ht
    have hnorm : ‖coordLine j y t‖ ≤ M :=
      (mem_closedBall_zero_iff.1 (hR ht)).trans (le_max_left R 0)
    have hsq : t ^ 2 ≤ M ^ 2 := by
      have hpyth := TauCeti.norm_add_smul_sq (coordUnit j) (norm_coordUnit j) y t
      rw [← coordLine_def] at hpyth
      have hsq_norm : ‖coordLine j y t‖ ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (coordLine j y t), le_max_right R 0]) hnorm
      linarith [sq_nonneg ‖y‖]
    exact abs_le_of_sq_le_sq' hsq (le_max_right R 0)
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed hK_sub_Icc
  have hKS : K ⊆ S := fun _ ht ↦ φ.tsupport_subset ht
  exact exists_finset_Ioo_cover_of_isCompact_subset_isOpen hS hK hKS

/-- **Coordinate-line integration by parts via Fubini slicing.**
For normed-space-valued locally integrable functions `u, u' : EuclideanSpace ℝ (Fin n) → F` and a
test function `φ : 𝓓(Ω, ℝ)`, if the 1D integration-by-parts identity holds on every compact
interval in `Ω` along almost every coordinate line `coordLine j y` at whose endpoints `φ` vanishes,
then the `n`-dimensional weak-derivative pairing holds for `φ`. -/
theorem integral_lineDeriv_smul_eq_neg_integral_smul_of_coordLine_ibp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u u' : EuclideanSpace ℝ (Fin n) → F}
    (hu : LocallyIntegrableOn u Ω volume) (hu' : LocallyIntegrableOn u' Ω volume)
    (j : Fin n) (φ : 𝓓(Ω, ℝ))
    (hibp : ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y a) = 0 →
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y b) = 0 →
      ∫ t in a..b, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
          (coordLine j y t) (coordUnit j) • u (coordLine j y t) =
        -∫ t in a..b, (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) •
          u' (coordLine j y t)) :
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • u x ∂volume =
      -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u' x ∂volume := by
  let e := coordUnit j
  let he := norm_coordUnit j
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hΦ := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hL_int : Integrable
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e • u x) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ e
  have hR_int : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u' x) volume :=
    φ.integrable_smul hu'
  have hL_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (Φ p) e • u (Φ p))
      (volume.prod volume) :=
    hΦ.integrable_comp_of_integrable hL_int
  have hR_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) (Φ p) • u' (Φ p))
      (volume.prod volume) :=
    hΦ.integrable_comp_of_integrable hR_int
  rw [← hΦ.integral_comp Φ.toHomeomorph.measurableEmbedding
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e • u x),
    ← hΦ.integral_comp Φ.toHomeomorph.measurableEmbedding
      (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u' x),
    integral_prod _ hL_prod, integral_prod _ hR_prod, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hL_prod.prod_right_ae, hR_prod.prod_right_ae, hibp] with y hyL hyR hy_ibp
  simp only [Φ, e, ← coordLine_eq_orthogonalLineEquiv] at hyL hyR ⊢
  obtain ⟨I, hI_sub, hI_disj, hI_cov⟩ := exists_finset_Ioo_cover_testFunction_coordLine φ j y
  let U : Set ℝ := ⋃ p ∈ I, Ioc p.1 p.2
  have hnotU : ∀ t ∉ U, t ∉ ⋃ p ∈ I, Ioo p.1 p.2 := fun t htU hmem ↦ by
    obtain ⟨p, hpI, htp⟩ := mem_iUnion₂.1 hmem
    exact htU (mem_iUnion₂.2 ⟨p, hpI, Ioo_subset_Ioc_self htp⟩)
  have hL_eq : ∫ t : ℝ, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (coordLine j y t) (coordUnit j) • u (coordLine j y t) =
      ∫ t in U, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (coordLine j y t) (coordUnit j) • u (coordLine j y t) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have ht_not : coordLine j y t ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      fun hmem ↦ hnotU t ht (hI_cov hmem)
    rw [TauCeti.lineDeriv_of_notMem_tsupport ht_not (coordUnit j), zero_smul]
  have hR_eq : ∫ t : ℝ, (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) •
        u' (coordLine j y t) =
      ∫ t in U, (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) •
        u' (coordLine j y t) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have ht_not : coordLine j y t ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      fun hmem ↦ hnotU t ht (hI_cov hmem)
    rw [image_eq_zero_of_notMem_tsupport ht_not, zero_smul]
  have hI_disj_Ioc : (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Ioc p.1 p.2) :=
    hI_disj.mono fun _ ↦ Ioc_subset_Icc_self
  rw [hL_eq, hR_eq,
    integral_biUnion_finset I (fun _ _ ↦ measurableSet_Ioc) hI_disj_Ioc
      (fun p _ ↦ hyL.integrableOn),
    integral_biUnion_finset I (fun _ _ ↦ measurableSet_Ioc) hI_disj_Ioc
      (fun p _ ↦ hyR.integrableOn),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hp_lt, hp_sub⟩ := hI_sub p hp
  have hp_endpt : ∀ x ∈ ({p.1, p.2} : Set ℝ), x ∉ ⋃ q ∈ I, Ioo q.1 q.2 := by
    intro x hx hmem
    obtain ⟨q, hqI, hxq⟩ := mem_iUnion₂.1 hmem
    by_cases hpq : p = q
    · subst hpq
      rcases hx with rfl | rfl
      · exact hxq.1.ne rfl
      · exact hxq.2.ne rfl
    · have hdisj_pq := hI_disj hp hqI hpq
      have hxIcc_p : x ∈ Icc p.1 p.2 := by
        rcases hx with rfl | rfl
        · exact left_mem_Icc.2 hp_lt.le
        · exact right_mem_Icc.2 hp_lt.le
      exact Set.disjoint_left.1 hdisj_pq hxIcc_p (Ioo_subset_Icc_self hxq)
  have hφa : (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y p.1) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hp_endpt p.1 (mem_insert _ _) (hI_cov hmem)
  have hφb : (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y p.2) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hp_endpt p.2 (mem_insert_of_mem _ rfl) (hI_cov hmem)
  rw [← intervalIntegral.integral_of_le hp_lt.le, ← intervalIntegral.integral_of_le hp_lt.le]
  exact hy_ibp p.1 p.2 hp_lt.le hp_sub hφa hφb

/-- **ACL + a.e. partial derivative implies weak directional derivative.**
If `u` and `u'` are locally integrable on `Ω`, `u` is ACL along `coordUnit j`, and the
classical derivative `deriv (fun s ↦ u (coordLine j y s))` agrees with `u' (coordLine j y ·)`
almost everywhere on `{t | coordLine j y t ∈ Ω}` for almost every `y : (ℝ ∙ coordUnit j)ᗮ`, then
`u'` is the weak derivative of `u` in direction `coordUnit j` on `Ω`. -/
theorem hasWeakLineDerivOn_of_isACLAlong {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {j : Fin n} {u u' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hu' : LocallyIntegrableOn u' Ω volume)
    (hacl : IsACLAlong Ω j u)
    (hderiv : ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume,
      ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))},
        deriv (fun s ↦ u (coordLine j y s)) t = u' (coordLine j y t)) :
    TauCeti.HasWeakLineDerivOn volume Ω u u' (coordUnit j) := by
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
  refine integral_lineDeriv_smul_eq_neg_integral_smul_of_coordLine_ibp hu hu' j φ ?_
  rw [isACLAlong_iff] at hacl
  filter_upwards [hacl, hderiv] with y hy_ac hy_deriv a b hab hsub hφa hφb
  have hφ_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t)) := by
    have hline : ContDiff ℝ 1 (coordLine j y) := by
      have h : coordLine j y = fun t ↦ (y : EuclideanSpace ℝ (Fin n)) + t • coordUnit j :=
        funext (coordLine_def j y)
      rw [h]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (φ.contDiff.of_le (by simp)).comp hline
  have hφ_ac : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t)) a b :=
    hφ_c1.contDiffOn.absolutelyContinuousOnInterval
  have hφ_deriv : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y s)) t =
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) (coordUnit j) := by
    intro t
    have h1 := ((φ.contDiff.differentiable (by simp) (coordLine j y t)).hasFDerivAt.comp t
      (hasDerivAt_coordLine j y t).hasFDerivAt).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at h1
    have h2 := ((φ.contDiff.differentiable (by simp) (coordLine j y t)).hasFDerivAt.hasLineDerivAt
      (coordUnit j)).lineDeriv
    exact h1.deriv.trans h2.symm
  have hibp := (hy_ac a b hab hsub).integral_mul_deriv_eq_deriv_mul hφ_ac
  simp only [hφa, hφb, mul_zero, sub_self, zero_sub] at hibp
  have hIoc_sub : Ioc a b ⊆ {t : ℝ | coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))} :=
    fun t ht ↦ hsub t (Ioc_subset_Icc_self ht)
  have h_ae_Ioc : ∀ᵐ t ∂volume, t ∈ Ι a b →
      deriv (fun s ↦ u (coordLine j y s)) t *
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) =
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) * u' (coordLine j y t) := by
    have hres := (ae_restrict_iff' measurableSet_Ioc).1
      (ae_restrict_of_ae_restrict_of_subset hIoc_sub hy_deriv)
    filter_upwards [hres] with t ht htIoc
    rw [uIoc_of_le hab] at htIoc
    rw [ht htIoc, mul_comm]
  have hL : ∫ t in a..b, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (coordLine j y t) (coordUnit j) • u (coordLine j y t) =
      ∫ t in a..b, u (coordLine j y t) *
        deriv (fun s ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y s)) t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [smul_eq_mul, hφ_deriv t, mul_comm]
  have hR : ∫ t in a..b, deriv (fun s ↦ u (coordLine j y s)) t *
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) =
      ∫ t in a..b, (φ : EuclideanSpace ℝ (Fin n) → ℝ) (coordLine j y t) •
        u' (coordLine j y t) := by
    simpa only [smul_eq_mul] using intervalIntegral.integral_congr_ae h_ae_Ioc
  rw [hL, hibp, hR]

end WeakDerivOfACL

end Papers.arxiv_2106_15449
