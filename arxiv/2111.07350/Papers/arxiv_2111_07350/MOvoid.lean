module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2111_07350.EllipticQuadricCounting
public import Papers.arxiv_2111_07350.SolutionCount

/-!
# $m$-Ovoids of Elliptic Quadrics $Q^-(2r+1, q)$: Definition, Size, and Tangent Sections

This module develops the foundational theory of $m$-ovoids of elliptic quadrics $Q^-(2r+1, q)$
on top of `Papers.arxiv_2111_07350.EllipticQuadricCounting` and
`Papers.arxiv_2111_07350.SolutionCount`:

1. **Lines on a quadric**:
   `Papers.arxiv_2111_07350.IsQuadricLine`, its point cardinality
   `Papers.arxiv_2111_07350.ncard_isQuadricLine`, and its relation
   `Papers.arxiv_2111_07350.IsQuadricLine.mem_quadricLinesThrough_iff` to
   `Papers.arxiv_2111_07350.quadricLinesThrough`.
2. **$m$-ovoids and structural properties**:
   `Papers.arxiv_2111_07350.IsMOvoid`, parameter uniqueness
   `Papers.arxiv_2111_07350.IsMOvoid.eq_of_isMOvoid`, empty and full-quadric ovoids
   `Papers.arxiv_2111_07350.isMOvoid_empty` and
   `Papers.arxiv_2111_07350.isMOvoid_projectiveQuadric`, rank-`0` degeneration
   `Papers.arxiv_2111_07350.IsMOvoid.eq_empty_and_zero_of_rank_zero`, parameter bounds
   `Papers.arxiv_2111_07350.IsMOvoid.one_le_of_mem` and
   `Papers.arxiv_2111_07350.IsMOvoid.le_generatorPointCard`, and complementation
   `Papers.arxiv_2111_07350.IsMOvoid.sdiff`.
3. **Point cardinality and triviality characterizations**:
   `Papers.arxiv_2111_07350.IsMOvoid.ncard_eq` ($|\mathcal{O}| = m (q^{r+1} + 1)$),
   `Papers.arxiv_2111_07350.IsMOvoid.eq_empty_iff_zero`,
   `Papers.arxiv_2111_07350.IsMOvoid.eq_quadric_iff_generatorPointCard`, and
   `Papers.arxiv_2111_07350.IsMOvoid.nontrivial_iff`.
4. **Tangent hyperplane intersection formula**:
   `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem`,
   `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_of_isMOvoid_of_notMem`, and
   `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_of_isMOvoid`.
5. **Concrete witness**:
   `Papers.arxiv_2111_07350.isMOvoid_witness_stdEllipticQuadricForm_zmod_two` on
   `stdEllipticQuadricForm (K := ZMod 2) 1 1 1`.

## Main declarations

- `Papers.arxiv_2111_07350.IsQuadricLine`, `Papers.arxiv_2111_07350.isQuadricLine_def`,
  `Papers.arxiv_2111_07350.isQuadricLine_iff`, `Papers.arxiv_2111_07350.ncard_isQuadricLine`,
  `Papers.arxiv_2111_07350.IsQuadricLine.mem_quadricLinesThrough_iff`.
- `Papers.arxiv_2111_07350.IsMOvoid`, `Papers.arxiv_2111_07350.isMOvoid_def`,
  `Papers.arxiv_2111_07350.isMOvoid_iff`, `Papers.arxiv_2111_07350.IsMOvoid.eq_of_isMOvoid`,
  `Papers.arxiv_2111_07350.isMOvoid_empty`,
  `Papers.arxiv_2111_07350.IsMOvoid.eq_empty_and_zero_of_rank_zero`,
  `Papers.arxiv_2111_07350.IsMOvoid.one_le_of_mem`,
  `Papers.arxiv_2111_07350.isMOvoid_projectiveQuadric`,
  `Papers.arxiv_2111_07350.IsMOvoid.le_generatorPointCard`,
  `Papers.arxiv_2111_07350.IsMOvoid.sdiff`.
- `Papers.arxiv_2111_07350.IsMOvoid.ncard_eq`,
  `Papers.arxiv_2111_07350.IsMOvoid.eq_empty_iff_zero`,
  `Papers.arxiv_2111_07350.IsMOvoid.eq_quadric_iff_generatorPointCard`,
  `Papers.arxiv_2111_07350.IsMOvoid.nontrivial_iff`.
- `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem`,
  `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_of_isMOvoid_of_notMem`,
  `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_of_isMOvoid`.
- `Papers.arxiv_2111_07350.isMOvoid_witness_stdEllipticQuadricForm_zmod_two`.

## Source correspondence

- `text12.tex` (`\label{sect:intro}`, lines 20–30;
  `\label{sect:prelim}`, lines 161–168):
  - Definition of lines and $m$-ovoids, triviality, and complementation:
    `IsQuadricLine`, `IsMOvoid`, `isMOvoid_empty`, `isMOvoid_projectiveQuadric`,
    `IsMOvoid.sdiff`, `IsMOvoid.nontrivial_iff`.
  - Point cardinality $|\mathcal{O}| = m(q^{r+1} + 1)$: `IsMOvoid.ncard_eq`.
  - Tangent hyperplane intersection formula `\eqref{eq:ovoid-point}`:
    `ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem`,
    `ncard_pointPolarHyperplane_inter_of_isMOvoid_of_notMem`,
    `ncard_pointPolarHyperplane_inter_of_isMOvoid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_07350

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### 1. Lines on a quadric -/

section QuadricLine

section ArbitraryField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A projective subspace `ℓ : Subspace K V` is a *line on `projectiveQuadric Q`* if its
underlying vector subspace has dimension `2` and every projective point of `ℓ` lies on
`projectiveQuadric Q`. -/
def IsQuadricLine (Q : QuadraticForm K V) (ℓ : Projectivization.Subspace K V) : Prop :=
  Module.finrank K ℓ.submodule = 2 ∧ (ℓ : Set (ℙ K V)) ⊆ projectiveQuadric Q

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsQuadricLine`. -/
theorem isQuadricLine_def (Q : QuadraticForm K V) (ℓ : Projectivization.Subspace K V) :
    IsQuadricLine Q ℓ =
      (Module.finrank K ℓ.submodule = 2 ∧ (ℓ : Set (ℙ K V)) ⊆ projectiveQuadric Q) := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsQuadricLine`. -/
@[simp, grind =]
theorem isQuadricLine_iff {Q : QuadraticForm K V} {ℓ : Projectivization.Subspace K V} :
    IsQuadricLine Q ℓ ↔
      Module.finrank K ℓ.submodule = 2 ∧ (ℓ : Set (ℙ K V)) ⊆ projectiveQuadric Q := Iff.rfl

/-- A projective subspace `ℓ` belongs to `quadricLinesThrough Q P` if and only if `ℓ` is a line
on `projectiveQuadric Q` passing through `P`. -/
theorem IsQuadricLine.mem_quadricLinesThrough_iff {Q : QuadraticForm K V} {P : ℙ K V}
    {ℓ : Projectivization.Subspace K V} :
    ℓ ∈ quadricLinesThrough Q P ↔ IsQuadricLine Q ℓ ∧ P ∈ ℓ := by
  rw [Papers.arxiv_2111_07350.mem_quadricLinesThrough_iff, isQuadricLine_iff]
  tauto

end ArbitraryField

/-- Over a finite field `F`, any line `ℓ` on `projectiveQuadric Q` contains `Nat.card F + 1`
projective points. -/
theorem ncard_isQuadricLine {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {ℓ : Projectivization.Subspace F V} (hℓ : IsQuadricLine Q ℓ) :
    (ℓ : Set (ℙ F V)).ncard = Nat.card F + 1 := by
  have : Module.Finite F ℓ.submodule :=
    Module.finite_of_finrank_pos (by rw [hℓ.1]; omega)
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [← Nat.card_coe_set_eq, Subspace.card_eq_pow_finrank_sub_one_div, hℓ.1]
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1)
  have hdvd : Nat.card F - 1 ∣ Nat.card F ^ 2 - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 2
  rw [Nat.mul_div_cancel' hdvd]
  have h1 : 1 ≤ Nat.card F := by omega
  have h2 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow 2 (Nat.card F) h1
  zify [h1, h2]
  ring

end QuadricLine

/-! ### 2. $m$-Ovoid definition and structural API -/

section MOvoidStructural

private lemma exists_isQuadricGenerator {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} {Q : QuadraticForm K V} (hQ : IsEllipticQuadricForm r Q) :
    ∃ G : Projectivization.Subspace K V, IsQuadricGenerator Q G := by
  obtain ⟨W, hWTI, hWdim⟩ := hQ.exists_totallyIsotropic
  refine ⟨W.projectivization, ?_⟩
  rw [isQuadricGenerator_iff, maximal_isTotallyIsotropic_iff_finrank_eq hQ,
    Subspace.submodule.apply_symm_apply]
  exact ⟨hWTI, hWdim⟩

/-- A subset `O ⊆ ℙ K V` is an *$m$-ovoid* of `projectiveQuadric Q` if `O ⊆ projectiveQuadric Q`
and every generator `G` of `Q` meets `O` in exactly `m` points
(`((G : Set (ℙ K V)) ∩ O).ncard = m`). -/
def IsMOvoid {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (O : Set (ℙ K V)) (m : ℕ) : Prop :=
  O ⊆ projectiveQuadric Q ∧
    ∀ G : Projectivization.Subspace K V, IsQuadricGenerator Q G → ((G : Set (ℙ K V)) ∩ O).ncard = m

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsMOvoid`. -/
theorem isMOvoid_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (O : Set (ℙ K V)) (m : ℕ) :
    IsMOvoid Q O m =
      (O ⊆ projectiveQuadric Q ∧
        ∀ G : Projectivization.Subspace K V, IsQuadricGenerator Q G →
          ((G : Set (ℙ K V)) ∩ O).ncard = m) := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsMOvoid`. -/
@[simp, grind =]
theorem isMOvoid_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {O : Set (ℙ K V)} {m : ℕ} :
    IsMOvoid Q O m ↔
      O ⊆ projectiveQuadric Q ∧
        ∀ G : Projectivization.Subspace K V, IsQuadricGenerator Q G →
          ((G : Set (ℙ K V)) ∩ O).ncard = m := Iff.rfl

/-- Uniqueness of the parameter `m`: if `Q` is an elliptic quadric form of rank `r` and `O` is
both an `m₁`-ovoid and an `m₂`-ovoid of `Q`, then `m₁ = m₂`. -/
theorem IsMOvoid.eq_of_isMOvoid {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} {Q : QuadraticForm K V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ K V)} {m₁ m₂ : ℕ} (hO₁ : IsMOvoid Q O m₁) (hO₂ : IsMOvoid Q O m₂) :
    m₁ = m₂ := by
  obtain ⟨G, hG⟩ := exists_isQuadricGenerator hQ
  exact (hO₁.2 G hG).symm.trans (hO₂.2 G hG)

/-- The empty set `∅` is a `0`-ovoid of every quadratic form `Q`. -/
theorem isMOvoid_empty {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : IsMOvoid Q ∅ 0 :=
  ⟨Set.empty_subset _, fun _ _ ↦ by simp⟩

/-- When `Q` is an elliptic quadric form of rank `0`, any `m`-ovoid `O` of `Q` satisfies
`O = ∅` and `m = 0`. -/
theorem IsMOvoid.eq_empty_and_zero_of_rank_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (hQ : IsEllipticQuadricForm 0 Q)
    {O : Set (ℙ K V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    O = ∅ ∧ m = 0 := by
  have han : Q.Anisotropic := (isEllipticQuadricForm_zero_iff.mp hQ).2.2
  have hQempty : projectiveQuadric Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦
    P.rep_ne_zero (han P.rep (mem_projectiveQuadric_iff_rep.mp hP))
  have hOempty : O = ∅ := Set.eq_empty_of_subset hO.1 hQempty
  obtain ⟨G, hG⟩ := exists_isQuadricGenerator hQ
  have hGm : ((G : Set (ℙ K V)) ∩ O).ncard = m := hO.2 G hG
  rw [hOempty, Set.inter_empty, Set.ncard_empty] at hGm
  exact ⟨hOempty, hGm.symm⟩

section FiniteFieldOvoid

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- If `O` is a nonempty `m`-ovoid of a finite elliptic quadric `Q` of rank `r`, then `1 ≤ m`. -/
theorem IsMOvoid.one_le_of_mem {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) {P : ℙ F V} (hPO : P ∈ O) :
    1 ≤ m := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have hP_ti : Q.IsTotallyIsotropic P.submodule := by
    rw [P.submodule_eq]
    exact QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr
      (mem_projectiveQuadric_iff_rep.mp (hO.1 hPO))
  obtain ⟨W, hPW, hWTI, hWdim⟩ := isTotallyIsotropic_exists_le_finrank_eq hQ hP_ti
  let G : Projectivization.Subspace F V := W.projectivization
  have hG : IsQuadricGenerator Q G := by
    rw [isQuadricGenerator_iff, maximal_isTotallyIsotropic_iff_finrank_eq hQ,
      Subspace.submodule.apply_symm_apply]
    exact ⟨hWTI, hWdim⟩
  have hPG : P ∈ G := (Submodule.mem_projectivization_iff_submodule_le W P).mpr hPW
  rw [← hO.2 G hG]
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨P, hPG, hPO⟩)

/-- The entire quadric `projectiveQuadric Q` is a `generatorPointCard (Nat.card F) r`-ovoid of `Q`.
-/
theorem isMOvoid_projectiveQuadric {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) :
    IsMOvoid Q (projectiveQuadric Q) (generatorPointCard (Nat.card F) r) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  refine ⟨Set.Subset.rfl, fun G hG ↦ ?_⟩
  obtain ⟨hGsub, hGdim⟩ := (isQuadricGenerator_iff_subset_and_finrank hQ).mp hG
  have hinter : (G : Set (ℙ F V)) ∩ projectiveQuadric Q = (G : Set (ℙ F V)) :=
    Set.inter_eq_left.mpr hGsub
  have : Module.Finite F G.submodule := inferInstance
  rw [hinter, ← Nat.card_coe_set_eq, Subspace.card_eq_pow_finrank_sub_one_div, hGdim,
    generatorPointCard_def]

/-- For any `m`-ovoid `O` of a finite elliptic quadric `Q` of rank `r`, `m` is at most the
generator point count `generatorPointCard (Nat.card F) r`. -/
theorem IsMOvoid.le_generatorPointCard {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    m ≤ generatorPointCard (Nat.card F) r := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  obtain ⟨G, hG⟩ := exists_isQuadricGenerator hQ
  have h1 := hO.2 G hG
  have h2 := (isMOvoid_projectiveQuadric hQ).2 G hG
  rw [← h1, ← h2]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ hO.1) (Set.toFinite _)

/-- Complementation: if `O` is an `m`-ovoid of a finite elliptic quadric `Q` of rank `r`, then
`projectiveQuadric Q \ O` is a `(generatorPointCard (Nat.card F) r - m)`-ovoid of `Q`. -/
theorem IsMOvoid.sdiff {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    IsMOvoid Q (projectiveQuadric Q \ O) (generatorPointCard (Nat.card F) r - m) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  refine ⟨Set.sdiff_subset, fun G hG ↦ ?_⟩
  have hGm : ((G : Set (ℙ F V)) ∩ O).ncard = m := hO.2 G hG
  have hGQ : ((G : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      generatorPointCard (Nat.card F) r :=
    (isMOvoid_projectiveQuadric hQ).2 G hG
  have hset : (G : Set (ℙ F V)) ∩ (projectiveQuadric Q \ O) =
      ((G : Set (ℙ F V)) ∩ projectiveQuadric Q) \ ((G : Set (ℙ F V)) ∩ O) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsub : (G : Set (ℙ F V)) ∩ O ⊆ (G : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    Set.inter_subset_inter_right _ hO.1
  rw [hset, Set.ncard_sdiff hsub (Set.toFinite _), hGQ, hGm]

end FiniteFieldOvoid

end MOvoidStructural

/-! ### 3. Point cardinality and triviality characterizations -/

section PointCardinality

private lemma finite_subspace_of_finite {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite (Projectivization.Subspace F V) := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinSub : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  exact Finite.of_injective Subspace.submodule Subspace.submodule.injective

private lemma double_count_ncard {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {dA dB : ℕ}
    (hA : ∀ a ∈ A, {b ∈ B | R a b}.ncard = dA)
    (hB : ∀ b ∈ B, {a ∈ A | R a b}.ncard = dB) :
    A.ncard * dA = B.ncard * dB := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hL : A.ncard * dA = ∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, if R a b then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card' A, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hset : ({b ∈ B | R a b}).toFinset = B.toFinset.filter (fun b ↦ R a b) := by
      ext b; simp
    rw [← Finset.card_filter, ← hset, ← Set.ncard_eq_toFinset_card' _]
    exact (hA a (Set.mem_toFinset.mp ha)).symm
  have hR : B.ncard * dB = ∑ b ∈ B.toFinset, ∑ a ∈ A.toFinset, if R a b then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card' B, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hset : ({a ∈ A | R a b}).toFinset = A.toFinset.filter (fun a ↦ R a b) := by
      ext a; simp
    rw [← Finset.card_filter, ← hset, ← Set.ncard_eq_toFinset_card' _]
    exact (hB b (Set.mem_toFinset.mp hb)).symm
  rw [hL, hR, Finset.sum_comm]

private lemma ellipticGeneratorCard_pos (q k : ℕ) : 0 < ellipticGeneratorCard q k := by
  rw [ellipticGeneratorCard_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

private lemma generatorPointCard_mul_eq_ellipticQuadricCard {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    generatorPointCard q r * (q ^ (r + 1) + 1) = ellipticQuadricCard q r := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
  rw [← mul_assoc, mul_generatorPointCard hq r, sub_one_mul_ellipticQuadricCard q r]

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Point count of an $m$-ovoid**: any `m`-ovoid `O` of a finite elliptic quadric `Q` of rank `r`
over `F` satisfies `O.ncard = m * (Nat.card F ^ (r + 1) + 1)`. -/
theorem IsMOvoid.ncard_eq {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    O.ncard = m * (Nat.card F ^ (r + 1) + 1) := by
  cases r with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hO.eq_empty_and_zero_of_rank_zero hQ
    simp
  | succ r' =>
    have : FiniteDimensional F V := hQ.finiteDimensional
    have : Finite V := Module.finite_of_finite F
    have : Finite (ℙ F V) := Quotient.finite _
    have : Finite (Projectivization.Subspace F V) := finite_subspace_of_finite
    let q := Nat.card F
    let B : Set (Projectivization.Subspace F V) :=
      {G : Projectivization.Subspace F V | IsQuadricGenerator Q G}
    have hO_deg : ∀ P ∈ O, {G ∈ B | P ∈ G}.ncard = ellipticGeneratorCard q r' := fun P hP ↦ by
      have hset : {G ∈ B | P ∈ G} =
          {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ P ∈ G} := by
        ext G; rfl
      rw [hset]
      simpa using ncard_isQuadricGenerator_through_point hQ (Nat.succ_pos r') (hO.1 hP)
    have hB_deg : ∀ G ∈ B, {P ∈ O | P ∈ G}.ncard = m := fun G hG ↦ by
      have hset : {P ∈ O | P ∈ G} = (G : Set (ℙ F V)) ∩ O := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
        exact and_comm
      rw [hset]
      exact hO.2 G hG
    have hdc := double_count_ncard O B (fun P G ↦ P ∈ G) hO_deg hB_deg
    rw [show B.ncard = ellipticGeneratorCard q (r' + 1) from ncard_isQuadricGenerator hQ,
      ellipticGeneratorCard_succ q r',
      mul_comm (ellipticGeneratorCard q r') (q ^ (r' + 2) + 1),
      mul_right_comm _ (ellipticGeneratorCard q r') m,
      mul_comm (q ^ (r' + 2) + 1) m, show r' + 2 = r' + 1 + 1 from rfl] at hdc
    exact Nat.eq_of_mul_eq_mul_right (ellipticGeneratorCard_pos q r') hdc

/-- An `m`-ovoid `O` of a finite elliptic quadric `Q` of rank `r` is empty if and only if
`m = 0`. -/
theorem IsMOvoid.eq_empty_iff_zero {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    O = ∅ ↔ m = 0 := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  rw [← Set.ncard_eq_zero (Set.toFinite O), hO.ncard_eq hQ, mul_eq_zero,
    or_iff_left (Nat.succ_ne_zero _)]

/-- An `m`-ovoid `O` of a finite elliptic quadric `Q` of rank `r` equals `projectiveQuadric Q` if
and only if `m = generatorPointCard (Nat.card F) r`. -/
theorem IsMOvoid.eq_quadric_iff_generatorPointCard {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    O = projectiveQuadric Q ↔ m = generatorPointCard (Nat.card F) r := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    exact hO.eq_of_isMOvoid hQ (isMOvoid_projectiveQuadric hQ)
  · subst h
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hcard : O.ncard = (projectiveQuadric Q).ncard := by
      rw [hO.ncard_eq hQ, ncard_projectiveQuadric hQ,
        generatorPointCard_mul_eq_ellipticQuadricCard hq r]
    exact Set.eq_of_subset_of_ncard_le hO.1 hcard.ge (Set.toFinite _)

/-- An `m`-ovoid `O` of a finite elliptic quadric `Q` of rank `r` is nontrivial
(`O.Nonempty ∧ O ≠ projectiveQuadric Q`) if and only if
`0 < m ∧ m < generatorPointCard (Nat.card F) r`. -/
theorem IsMOvoid.nontrivial_iff {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    (O.Nonempty ∧ O ≠ projectiveQuadric Q) ↔
      0 < m ∧ m < generatorPointCard (Nat.card F) r := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ne_eq, hO.eq_empty_iff_zero hQ,
    hO.eq_quadric_iff_generatorPointCard hQ, Nat.pos_iff_ne_zero]
  exact and_congr Iff.rfl
    ⟨fun hne ↦ lt_of_le_of_ne (hO.le_generatorPointCard hQ) hne, fun hlt ↦ hlt.ne⟩

end PointCardinality

/-! ### 4. Tangent hyperplane intersection formula -/

section TangentHyperplaneIntersection

private lemma coe_span_singleton_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (P : ℙ K V) : (Subspace.span {P} : Set (ℙ K V)) = {P} := by
  ext R
  refine ⟨fun hR ↦ ?_, fun hR ↦ by subst hR; exact Subspace.subset_span _ rfl⟩
  have hle : R.submodule ≤ P.submodule := by
    simpa [Subspace.submodule_span_singleton] using submodule_le_of_mem hR
  exact submodule_injective
    (Submodule.eq_of_le_of_finrank_eq hle (R.finrank_submodule.trans P.finrank_submodule.symm))

private lemma ncard_pointPolarHyperplane_inter_rank_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 1 Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {P₀ : ℙ F V} (hP₀Q : P₀ ∈ projectiveQuadric Q) :
    ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard =
      @ite ℕ (P₀ ∈ O) (Classical.propDecidable _)
        ((m - 1) * (Nat.card F ^ 1 + 1) + 1) (m * (Nat.card F ^ 1 + 1)) := by
  classical
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have h1 : ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = 1 := by
    simpa using ncard_pointPolarHyperplane_inter_projectiveQuadric hQ (le_refl 1) hP₀Q
  have hP₀H : P₀ ∈ pointPolarHyperplane Q P₀ :=
    mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀Q)
  have hsub_sing : ({P₀} : Set (ℙ F V)) ⊆
      (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    Set.singleton_subset_iff.mpr ⟨hP₀H, hP₀Q⟩
  have hHQ : (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q = {P₀} :=
    (Set.eq_of_subset_of_ncard_le hsub_sing (by rw [h1, Set.ncard_singleton])
      (Set.toFinite _)).symm
  have hHO_sub : (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O ⊆ {P₀} :=
    hHQ ▸ Set.inter_subset_inter_right _ hO.1
  have hG : IsQuadricGenerator Q (Subspace.span {P₀}) := by
    rw [isQuadricGenerator_iff_subset_and_finrank hQ, coe_span_singleton_eq,
      Subspace.submodule_span_singleton, P₀.finrank_submodule]
    exact ⟨Set.singleton_subset_iff.mpr hP₀Q, rfl⟩
  have hm : ({P₀} ∩ O).ncard = m := by
    have hGm := hO.2 (Subspace.span {P₀}) hG
    rwa [coe_span_singleton_eq] at hGm
  by_cases hP₀O : P₀ ∈ O
  · have hm1 : m = 1 := by
      have hinter : ({P₀} ∩ O : Set (ℙ F V)) = {P₀} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hP₀O)
      rw [← hm, hinter, Set.ncard_singleton]
    have hHO : (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O = {P₀} :=
      Set.Subset.antisymm hHO_sub (Set.singleton_subset_iff.mpr ⟨hP₀H, hP₀O⟩)
    simp only [hP₀O, ↓reduceIte]
    rw [hm1, hHO, Set.ncard_singleton]
    simp
  · have hm0 : m = 0 := by
      have hinter : ({P₀} ∩ O : Set (ℙ F V)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ hP₀O (hP.1 ▸ hP.2)
      rw [← hm, hinter, Set.ncard_empty]
    have hHO : (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ hP₀O (hHO_sub hP ▸ hP.2)
    simp only [hP₀O, ↓reduceIte]
    rw [hm0, hHO, Set.ncard_empty, zero_mul]

private lemma ncard_pointPolarHyperplane_inter_sdiff_self_of_ge_two
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {P₀ : ℙ F V} (hP₀Q : P₀ ∈ projectiveQuadric Q) :
    (((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O) \ {P₀}).ncard =
      @ite ℕ (P₀ ∈ O) (Classical.propDecidable _) (m - 1) m * (Nat.card F ^ r + 1) := by
  classical
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have : Finite (Projectivization.Subspace F V) := finite_subspace_of_finite
  let q := Nat.card F
  let A : Set (ℙ F V) := ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O) \ {P₀}
  let B : Set (Projectivization.Subspace F V) :=
    {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ P₀ ∈ G}
  have hA_deg : ∀ P ∈ A, {G ∈ B | P ∈ G}.ncard = ellipticGeneratorCard q (r - 2) :=
      fun P hP ↦ by
    obtain ⟨⟨hPH, hPO⟩, hPne⟩ := hP
    have hP_ne : P₀ ≠ P := Ne.symm (Set.mem_singleton_iff.not.mp hPne)
    have hℓ : joinLine P₀ P ∈ quadricLinesThrough Q P₀ :=
      mem_quadricLinesThrough_iff.mpr
        ⟨finrank_submodule_joinLine_eq_two_iff.mpr hP_ne, mem_joinLine_left P₀ P,
          (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀Q (hO.1 hPO)).mpr
            (mem_pointPolarHyperplane_iff.mp hPH)⟩
    have hset : {G ∈ B | P ∈ G} =
        {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ joinLine P₀ P ≤ G} := by
      ext G
      simp only [B, Set.mem_ofPred_eq, joinLine_le_iff, and_assoc]
    rw [hset]
    exact ncard_isQuadricGenerator_through_line hQ hr hP₀Q hℓ
  have hB_deg : ∀ G ∈ B, {P ∈ A | P ∈ G}.ncard =
      @ite ℕ (P₀ ∈ O) (Classical.propDecidable _) (m - 1) m := fun G hG ↦ by
    obtain ⟨hGgen, hP₀G⟩ := hG
    have hGti : Q.IsTotallyIsotropic G.submodule := hGgen.prop
    have hset : {P ∈ A | P ∈ G} = ((G : Set (ℙ F V)) ∩ O) \ {P₀} := by
      ext P
      simp only [A, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨⟨_, hPO⟩, hPne⟩, hPG⟩ ↦ ⟨⟨hPG, hPO⟩, hPne⟩,
        fun ⟨⟨hPG, hPO⟩, hPne⟩ ↦ ⟨⟨⟨?_, hPO⟩, hPne⟩, hPG⟩⟩
      exact mem_pointPolarHyperplane_iff.mpr fun u hu v hv ↦
        hGti.polar_eq_zero (submodule_le_of_mem hP₀G hu) (submodule_le_of_mem hPG hv)
    rw [hset]
    by_cases hP₀O : P₀ ∈ O
    · simp only [hP₀O, ↓reduceIte]
      have hsub : ({P₀} : Set (ℙ F V)) ⊆ (G : Set (ℙ F V)) ∩ O :=
        Set.singleton_subset_iff.mpr ⟨hP₀G, hP₀O⟩
      have hs := Set.ncard_sdiff hsub (Set.toFinite _)
      rw [Set.ncard_singleton, hO.2 G hGgen] at hs
      omega
    · simp only [hP₀O, ↓reduceIte]
      have hdiff : ((G : Set (ℙ F V)) ∩ O) \ {P₀} = (G : Set (ℙ F V)) ∩ O :=
        Set.sdiff_singleton_eq_self (fun h ↦ hP₀O h.2)
      rw [hdiff, hO.2 G hGgen]
  have hdc := double_count_ncard A B (fun P G ↦ P ∈ G) hA_deg hB_deg
  have hB_card : B.ncard = ellipticGeneratorCard q (r - 1) :=
    ncard_isQuadricGenerator_through_point hQ (by omega) hP₀Q
  have hgen_succ : ellipticGeneratorCard q (r - 1) =
      ellipticGeneratorCard q (r - 2) * (q ^ r + 1) := by
    have hr1 : r - 1 = (r - 2) + 1 := by omega
    have hr2 : (r - 2) + 2 = r := by omega
    rw [hr1, ellipticGeneratorCard_succ, hr2]
  rw [hB_card, hgen_succ, mul_comm (ellipticGeneratorCard q (r - 2)) (q ^ r + 1),
    mul_right_comm _ (ellipticGeneratorCard q (r - 2)) _, mul_comm (q ^ r + 1) _] at hdc
  exact Nat.eq_of_mul_eq_mul_right (ellipticGeneratorCard_pos q (r - 2)) hdc

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Tangent hyperplane intersection count at a point of an $m$-ovoid**: if `O` is an `m`-ovoid
of a finite elliptic quadric `Q` of rank `r ≥ 1` and `P₀ ∈ O`, then
`((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard = (m - 1) * (Nat.card F ^ r + 1) + 1`. -/
theorem ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ O) :
    ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard =
      (m - 1) * (Nat.card F ^ r + 1) + 1 := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have h := ncard_pointPolarHyperplane_inter_rank_one hQ hO hP₀Q
    simpa only [hP₀, ↓reduceIte] using h
  · have hdiff := ncard_pointPolarHyperplane_inter_sdiff_self_of_ge_two hQ hr2 hO hP₀Q
    simp only [hP₀, ↓reduceIte] at hdiff
    have hP₀H : P₀ ∈ pointPolarHyperplane Q P₀ :=
      mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀Q)
    have hsub : ({P₀} : Set (ℙ F V)) ⊆ (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O :=
      Set.singleton_subset_iff.mpr ⟨hP₀H, hP₀⟩
    have hs := Set.ncard_sdiff hsub (Set.toFinite _)
    have hpos : 1 ≤ ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨P₀, hP₀H, hP₀⟩)
    rw [Set.ncard_singleton, hdiff] at hs
    omega

/-- **Tangent hyperplane intersection count at a quadric point outside an $m$-ovoid**: if `O` is
an `m`-ovoid of a finite elliptic quadric `Q` of rank `r ≥ 1` and `P₀ ∈ projectiveQuadric Q \ O`,
then `((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard = m * (Nat.card F ^ r + 1)`. -/
theorem ncard_pointPolarHyperplane_inter_of_isMOvoid_of_notMem
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {P₀ : ℙ F V} (hP₀Q : P₀ ∈ projectiveQuadric Q) (hP₀O : P₀ ∉ O) :
    ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard =
      m * (Nat.card F ^ r + 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have h := ncard_pointPolarHyperplane_inter_rank_one hQ hO hP₀Q
    simpa only [hP₀O, ↓reduceIte] using h
  · have hdiff := ncard_pointPolarHyperplane_inter_sdiff_self_of_ge_two hQ hr2 hO hP₀Q
    simp only [hP₀O, ↓reduceIte] at hdiff
    have hsame : ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O) \ {P₀} =
        (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O :=
      Set.sdiff_singleton_eq_self (fun h ↦ hP₀O h.2)
    rwa [hsame] at hdiff

/-- **Combined tangent hyperplane intersection formula**: for any `m`-ovoid `O` of a finite
elliptic quadric `Q` of rank `r ≥ 1` and any point `P₀ ∈ projectiveQuadric Q`,
`((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard` equals
`(m - 1) * (Nat.card F ^ r + 1) + 1` if `P₀ ∈ O` and `m * (Nat.card F ^ r + 1)` if `P₀ ∉ O`. -/
theorem ncard_pointPolarHyperplane_inter_of_isMOvoid
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {P₀ : ℙ F V} (hP₀Q : P₀ ∈ projectiveQuadric Q) :
    ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O).ncard =
      @ite ℕ (P₀ ∈ O) (Classical.propDecidable _)
        ((m - 1) * (Nat.card F ^ r + 1) + 1) (m * (Nat.card F ^ r + 1)) := by
  classical
  by_cases hP₀O : P₀ ∈ O
  · simp only [hP₀O, ↓reduceIte]
    exact ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem hQ hr hO hP₀O
  · simp only [hP₀O, ↓reduceIte]
    exact ncard_pointPolarHyperplane_inter_of_isMOvoid_of_notMem hQ hr hO hP₀Q hP₀O

end TangentHyperplaneIntersection

/-! ### 5. Concrete witness on $Q^-(3, 2)$ -/

section Witness

/-- Concrete rank-`1` witness on `stdEllipticQuadricForm (K := ZMod 2) 1 1 1` verifying `IsMOvoid`
for the empty `0`-ovoid and the full `1`-ovoid, their point counts `0` and `5`, and the tangent
hyperplane intersection counts at a point of the quadric. -/
theorem isMOvoid_witness_stdEllipticQuadricForm_zmod_two :
    ∃ P₀ ∈ projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 1 1 1),
      IsMOvoid (stdEllipticQuadricForm (K := ZMod 2) 1 1 1) ∅ 0 ∧
      IsMOvoid (stdEllipticQuadricForm (K := ZMod 2) 1 1 1)
        (projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 1 1 1)) 1 ∧
      (∅ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))).ncard = 0 ∧
      (projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 1 1 1)).ncard = 5 ∧
      ((pointPolarHyperplane (stdEllipticQuadricForm (K := ZMod 2) 1 1 1) P₀ :
        Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩ ∅).ncard = 0 ∧
      ((pointPolarHyperplane (stdEllipticQuadricForm (K := ZMod 2) 1 1 1) P₀ :
        Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩
        projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 1 1 1)).ncard = 1 := by
  let Q := stdEllipticQuadricForm (K := ZMod 2) 1 1 1
  have hQ : IsEllipticQuadricForm 1 Q := isEllipticQuadricForm_stdEllipticQuadricForm_zmod_two
  let P₀ : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
    mk (ZMod 2) ![1, 0, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  have hP₀Q : P₀ ∈ projectiveQuadric Q := by
    rw [mk_mem_projectiveQuadric_iff, stdEllipticQuadricForm_apply]
    decide
  have hO₀ : IsMOvoid Q ∅ 0 := isMOvoid_empty Q
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hg : generatorPointCard (Nat.card (ZMod 2)) 1 = 1 := by
    rw [hq, generatorPointCard_def]
    decide
  have hO₁ : IsMOvoid Q (projectiveQuadric Q) 1 := by
    have h := isMOvoid_projectiveQuadric hQ
    rwa [hg] at h
  have hcard0 : (∅ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))).ncard = 0 := by simp
  have hcard1 : (projectiveQuadric Q).ncard = 5 := by
    rw [hO₁.ncard_eq hQ, hq]
    norm_num
  have htan0 : ((pointPolarHyperplane Q P₀ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩ ∅).ncard = 0 := by
    rw [ncard_pointPolarHyperplane_inter_of_isMOvoid_of_notMem hQ (le_refl 1) hO₀ hP₀Q (by simp),
      zero_mul]
  have htan1 : ((pointPolarHyperplane Q P₀ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩
      projectiveQuadric Q).ncard = 1 := by
    rw [ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem hQ (le_refl 1) hO₁ hP₀Q, hq]
    norm_num
  exact ⟨P₀, hP₀Q, hO₀, hO₁, hcard0, hcard1, htan0, htan1⟩

end Witness

end Papers.arxiv_2111_07350
