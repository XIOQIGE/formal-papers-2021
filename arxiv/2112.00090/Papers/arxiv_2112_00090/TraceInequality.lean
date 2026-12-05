module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Máté Matolcsi, Mihály Weiner, "A rigidity
   property of complete systems of mutually unbiased bases", arXiv:2112.00090 (v1),
   https://arxiv.org/abs/2112.00090, DOI: https://doi.org/10.1142/S1230161221500128. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Mutually Unbiased Bases, Orthogonality Graphs, and the Spectral Trace-Rank Inequality

Foundational definitions and the spectral trace-rank inequality for Hermitian matrices, formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2112_00090.AreUnbiased`, `Papers.arxiv_2112_00090.IsMutuallyUnbiased`,
  `Papers.arxiv_2112_00090.IsCompleteMUB`: mutually unbiased orthonormal bases and complete
  systems of `d + 1` mutually unbiased bases in `ℂ^d`.
- `Papers.arxiv_2112_00090.toOrthonormalBasis`: canonical `OrthonormalBasis` equivalence on `ℂ^d`
  for an orthonormal family of `d` vectors.
- `Papers.arxiv_2112_00090.orthogonalityGraph`,
  `Papers.arxiv_2112_00090.orthogonalityGraphOnRange`,
  `Papers.arxiv_2112_00090.orthogonalityGraphIsoRange`,
  `Papers.arxiv_2112_00090.orthogonalityEdgeCount`: the orthogonality simple graph and its edge
  count.
- `Papers.arxiv_2112_00090.trace_re_sq_le_rank_mul_trace_mul_self`,
  `Papers.arxiv_2112_00090.trace_re_sq_eq_rank_mul_trace_mul_self_iff`,
  `Papers.arxiv_2112_00090.trace_sq_eq_rank_mul_trace_mul_self_iff`,
  `Papers.arxiv_2112_00090.trace_sq_eq_rank_mul_trace_mul_self_iff_complex`: the spectral
  trace-rank inequality `(Tr A)^2 ≤ rk(A) * Tr(A^2)` and its equality characterization in terms of
  `IsStarProjection`.

## Source correspondence

- `main.tex` (`arXiv:2112.00090v1`):
  - Section 1 (Introduction): `AreUnbiased`, `IsMutuallyUnbiased`, `IsCompleteMUB`,
    `toOrthonormalBasis`.
  - Section 2: `orthogonalityGraph`, `orthogonalityGraphOnRange`, `orthogonalityGraphIsoRange`,
    `orthogonalityEdgeCount`.
  - Section 2: `trace_re_sq_le_rank_mul_trace_mul_self`,
    `trace_re_sq_eq_rank_mul_trace_mul_self_iff`, `trace_sq_eq_rank_mul_trace_mul_self_iff`,
    `trace_sq_eq_rank_mul_trace_mul_self_iff_complex`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2112_00090

/-- Two `d`-tuples of vectors in `ℂ^d` form unbiased orthonormal bases if both tuples are
orthonormal and every cross inner product has modulus `1 / √d`. -/
def AreUnbiased {d : ℕ} (e f : Fin d → EuclideanSpace ℂ (Fin d)) : Prop :=
  Orthonormal ℂ e ∧ Orthonormal ℂ f ∧
    ∀ j k : Fin d, ‖inner ℂ (e j) (f k)‖ = 1 / Real.sqrt d

theorem areUnbiased_def {d : ℕ} (e f : Fin d → EuclideanSpace ℂ (Fin d)) :
    AreUnbiased e f = (Orthonormal ℂ e ∧ Orthonormal ℂ f ∧
      ∀ j k : Fin d, ‖inner ℂ (e j) (f k)‖ = 1 / Real.sqrt d) := by
  rfl

@[simp]
theorem areUnbiased_iff {d : ℕ} (e f : Fin d → EuclideanSpace ℂ (Fin d)) :
    AreUnbiased e f ↔ Orthonormal ℂ e ∧ Orthonormal ℂ f ∧
      ∀ j k : Fin d, ‖inner ℂ (e j) (f k)‖ = 1 / Real.sqrt d := by
  rfl

theorem areUnbiased_iff_sq {d : ℕ} (hd : 0 < d) (e f : Fin d → EuclideanSpace ℂ (Fin d)) :
    AreUnbiased e f ↔ Orthonormal ℂ e ∧ Orthonormal ℂ f ∧
      ∀ j k : Fin d, ‖inner ℂ (e j) (f k)‖ ^ 2 = (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [areUnbiased_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun j k ↦ ?_
  have h1 : 0 ≤ ‖inner ℂ (e j) (f k)‖ := norm_nonneg _
  have h2 : 0 ≤ 1 / Real.sqrt d := by positivity
  rw [← sq_eq_sq₀ h1 h2, one_div, inv_pow, Real.sq_sqrt hd_pos.le]

theorem AreUnbiased.symm {d : ℕ} {e f : Fin d → EuclideanSpace ℂ (Fin d)}
    (h : AreUnbiased e f) : AreUnbiased f e := by
  rw [areUnbiased_iff] at h ⊢
  refine ⟨h.2.1, h.1, fun j k ↦ ?_⟩
  rw [← inner_conj_symm, Complex.norm_conj]
  exact h.2.2 k j

/-- A collection of `m` families of `d` vectors in `ℂ^d` is pairwise mutually unbiased if each
family is orthonormal and any two distinct families are unbiased. -/
def IsMutuallyUnbiased {d m : ℕ} (B : Fin m → Fin d → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ a : Fin m, Orthonormal ℂ (B a)) ∧
    Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (B a₁ j) (B a₂ k)‖ = 1 / Real.sqrt d)

theorem isMutuallyUnbiased_def {d m : ℕ} (B : Fin m → Fin d → EuclideanSpace ℂ (Fin d)) :
    IsMutuallyUnbiased B = ((∀ a : Fin m, Orthonormal ℂ (B a)) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (B a₁ j) (B a₂ k)‖ = 1 / Real.sqrt d)) := by
  rfl

@[simp]
theorem isMutuallyUnbiased_iff {d m : ℕ} (B : Fin m → Fin d → EuclideanSpace ℂ (Fin d)) :
    IsMutuallyUnbiased B ↔ (∀ a : Fin m, Orthonormal ℂ (B a)) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (B a₁ j) (B a₂ k)‖ = 1 / Real.sqrt d) := by
  rfl

/-- A collection of `d + 1` families of `d` vectors in `ℂ^d` forms a complete system of
mutually unbiased bases if each family is orthonormal and any two distinct families are
unbiased. -/
def IsCompleteMUB {d : ℕ} (B : Fin (d + 1) → Fin d → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ a : Fin (d + 1), Orthonormal ℂ (B a)) ∧
    Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (B a₁ j) (B a₂ k)‖ = 1 / Real.sqrt d)

theorem isCompleteMUB_def {d : ℕ} (B : Fin (d + 1) → Fin d → EuclideanSpace ℂ (Fin d)) :
    IsCompleteMUB B = ((∀ a : Fin (d + 1), Orthonormal ℂ (B a)) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (B a₁ j) (B a₂ k)‖ = 1 / Real.sqrt d)) := by
  rfl

@[simp]
theorem isCompleteMUB_iff {d : ℕ} (B : Fin (d + 1) → Fin d → EuclideanSpace ℂ (Fin d)) :
    IsCompleteMUB B ↔ (∀ a : Fin (d + 1), Orthonormal ℂ (B a)) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (B a₁ j) (B a₂ k)‖ = 1 / Real.sqrt d) := by
  rfl

theorem isCompleteMUB_iff_isMutuallyUnbiased {d : ℕ}
    (B : Fin (d + 1) → Fin d → EuclideanSpace ℂ (Fin d)) :
    IsCompleteMUB B ↔ IsMutuallyUnbiased B :=
  Iff.rfl

theorem isCompleteMUB_iff_sq {d : ℕ} (hd : 0 < d)
    (B : Fin (d + 1) → Fin d → EuclideanSpace ℂ (Fin d)) :
    IsCompleteMUB B ↔ (∀ a : Fin (d + 1), Orthonormal ℂ (B a)) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin d, ‖inner ℂ (B a₁ j) (B a₂ k)‖ ^ 2 = (d : ℝ)⁻¹) := by
  rw [isCompleteMUB_iff]
  refine and_congr_right fun horth ↦ ⟨fun h a₁ a₂ ha ↦ ?_, fun h a₁ a₂ ha ↦ ?_⟩
  · exact (areUnbiased_iff_sq hd (B a₁) (B a₂)).mp
      ((areUnbiased_iff (B a₁) (B a₂)).mpr ⟨horth a₁, horth a₂, h ha⟩) |>.2.2
  · exact (areUnbiased_iff (B a₁) (B a₂)).mp
      ((areUnbiased_iff_sq hd (B a₁) (B a₂)).mpr ⟨horth a₁, horth a₂, h ha⟩) |>.2.2

/-- Any orthonormal family of `d` vectors in `ℂ^d` spans `ℂ^d` and therefore yields an
`OrthonormalBasis`. -/
noncomputable def toOrthonormalBasis {d : ℕ} (e : Fin d → EuclideanSpace ℂ (Fin d))
    (he : Orthonormal ℂ e) : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range e)) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by
      rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
    exact (Submodule.eq_top_of_finrank_eq hfin).ge
  OrthonormalBasis.mk he hsp

@[simp]
theorem toOrthonormalBasis_apply {d : ℕ} (e : Fin d → EuclideanSpace ℂ (Fin d))
    (he : Orthonormal ℂ e) (k : Fin d) :
    toOrthonormalBasis e he k = e k := by
  dsimp [toOrthonormalBasis]
  exact congr_fun (OrthonormalBasis.coe_mk he _) k

/-- The orthogonality simple graph on `Fin n` associated with `b : Fin n → ℂ^d`, connecting
distinct indices `j ≠ k` iff `⟪b j, b k⟫ = 0`. -/
def orthogonalityGraph {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    SimpleGraph (Fin n) where
  Adj j k := j ≠ k ∧ inner ℂ (b j) (b k) = 0
  symm.symm _ _ h := ⟨h.1.symm, inner_eq_zero_symm.mp h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem orthogonalityGraph_adj {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) (j k : Fin n) :
    (orthogonalityGraph b).Adj j k ↔ j ≠ k ∧ inner ℂ (b j) (b k) = 0 := by
  rfl

/-- The orthogonality simple graph on `Set.range b ⊆ ℂ^d`, connecting distinct vectors `u ≠ v`
iff `⟪u, v⟫ = 0`. -/
def orthogonalityGraphOnRange {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    SimpleGraph (Set.range b) where
  Adj u v := u ≠ v ∧ inner ℂ (u : EuclideanSpace ℂ (Fin d)) (v : EuclideanSpace ℂ (Fin d)) = 0
  symm.symm _ _ h := ⟨h.1.symm, inner_eq_zero_symm.mp h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem orthogonalityGraphOnRange_adj {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d))
    (u v : Set.range b) :
    (orthogonalityGraphOnRange b).Adj u v ↔
      u ≠ v ∧ inner ℂ (u : EuclideanSpace ℂ (Fin d)) (v : EuclideanSpace ℂ (Fin d)) = 0 := by
  rfl

/-- When `b : Fin n → ℂ^d` is injective, `orthogonalityGraph b` is canonically isomorphic to
`orthogonalityGraphOnRange b`. -/
noncomputable def orthogonalityGraphIsoRange {d n : ℕ}
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : Function.Injective b) :
    orthogonalityGraph b ≃g orthogonalityGraphOnRange b where
  toEquiv := Equiv.ofInjective b hb
  map_rel_iff' := by
    simp [Subtype.ext_iff, hb.eq_iff]

@[simp]
theorem orthogonalityGraphIsoRange_apply {d n : ℕ}
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : Function.Injective b) (j : Fin n) :
    (orthogonalityGraphIsoRange b hb j : EuclideanSpace ℂ (Fin d)) = b j := by
  rfl

/-- The number of edges of the orthogonality graph `orthogonalityGraph b`. -/
noncomputable def orthogonalityEdgeCount {d n : ℕ}
    (b : Fin n → EuclideanSpace ℂ (Fin d)) : ℕ :=
  Nat.card (orthogonalityGraph b).edgeSet

theorem orthogonalityEdgeCount_def {d n : ℕ}
    (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    orthogonalityEdgeCount b = Nat.card (orthogonalityGraph b).edgeSet := by
  rfl

theorem orthogonalityEdgeCount_eq_card_edgeFinset {d n : ℕ}
    (b : Fin n → EuclideanSpace ℂ (Fin d)) [Fintype (orthogonalityGraph b).edgeSet] :
    orthogonalityEdgeCount b = #(orthogonalityGraph b).edgeFinset := by
  rw [orthogonalityEdgeCount_def, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

private lemma isHermitian_diagonal_ofReal {m : Type*} [DecidableEq m] (f : m → ℝ) :
    (Matrix.diagonal (Complex.ofReal ∘ f)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Function.comp_apply]
  split_ifs with hij hji hji
  · subst hij; simp
  · exact False.elim (hji hij.symm)
  · exact False.elim (hij hji.symm)
  · simp

private lemma unitary_conj_mul_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (D₁ D₂ : Matrix m m ℂ) :
    ((U : Matrix m m ℂ) * D₁ * star (U : Matrix m m ℂ)) *
        ((U : Matrix m m ℂ) * D₂ * star (U : Matrix m m ℂ)) =
      (U : Matrix m m ℂ) * (D₁ * D₂) * star (U : Matrix m m ℂ) := by
  calc
    ((U : Matrix m m ℂ) * D₁ * star (U : Matrix m m ℂ)) *
        ((U : Matrix m m ℂ) * D₂ * star (U : Matrix m m ℂ))
      = (U : Matrix m m ℂ) * D₁ * (star (U : Matrix m m ℂ) * (U : Matrix m m ℂ)) *
          D₂ * star (U : Matrix m m ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix m m ℂ) * (D₁ * D₂) * star (U : Matrix m m ℂ) := by
          rw [Unitary.coe_star_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private lemma trace_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (D : Matrix m m ℂ) :
    Matrix.trace ((U : Matrix m m ℂ) * D * star (U : Matrix m m ℂ)) = Matrix.trace D := by
  rw [Matrix.trace_mul_comm ((U : Matrix m m ℂ) * D) (star (U : Matrix m m ℂ)),
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

private lemma trace_of_isHermitian_eq_sum {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    Matrix.trace A = ∑ i : m, (hA.eigenvalues i : ℂ) :=
  hA.trace_eq_sum_eigenvalues

private lemma trace_mul_self_of_isHermitian_eq_sum {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    Matrix.trace (A * A) = ∑ i : m, ((hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_lhs => rw [hspec, unitary_conj_mul_unitary_conj, trace_unitary_conj]
  rw [Matrix.diagonal_mul_diagonal]
  simp [sq]

private lemma sum_sub_sq_eq {m : Type*} (S : Finset m) (μ : m → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (μ i - μ j) ^ 2 =
      2 * ((S.card : ℝ) * ∑ i ∈ S, μ i ^ 2 - (∑ i ∈ S, μ i) ^ 2) := by
  have hsub : ∀ i j : m, (μ i - μ j) ^ 2 = μ i ^ 2 - 2 * (μ i * μ j) + μ j ^ 2 := fun i j ↦ by
    ring
  simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmid : ∑ i ∈ S, ∑ j ∈ S, 2 * (μ i * μ j) = 2 * (∑ i ∈ S, μ i) ^ 2 := by
    have h1 : ∀ i : m, ∑ j ∈ S, 2 * (μ i * μ j) = (2 * μ i) * ∑ j ∈ S, μ j := fun i ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hmid, ← Finset.mul_sum]
  ring

private lemma sq_sum_le_card_mul_sum_sq_real {m : Type*} (S : Finset m) (μ : m → ℝ) :
    (∑ i ∈ S, μ i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, μ i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (μ i - μ j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith [sum_sub_sq_eq S μ]

private lemma sq_sum_eq_card_mul_sum_sq_iff {m : Type*} (S : Finset m) (μ : m → ℝ) :
    (∑ i ∈ S, μ i) ^ 2 = (S.card : ℝ) * ∑ i ∈ S, μ i ^ 2 ↔
      ∀ i ∈ S, ∀ j ∈ S, μ i = μ j := by
  have hid := sum_sub_sq_eq S μ
  constructor
  · intro heq i hi j hj
    have hzero : ∑ x ∈ S, ∑ y ∈ S, (μ x - μ y) ^ 2 = 0 := by linarith
    have h1 : ∀ x ∈ S, ∑ y ∈ S, (μ x - μ y) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ sq_nonneg _).mp hzero
    have h2 : ∀ y ∈ S, (μ i - μ y) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg _).mp (h1 i hi)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h2 j hj))
  · intro hconst
    have hzero : ∑ i ∈ S, ∑ j ∈ S, (μ i - μ j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hconst i hi j hj, sub_self, sq, mul_zero]
    linarith

/-- **Spectral trace-rank inequality**: for any Hermitian matrix `A`,
`(Tr A)^2 ≤ rk(A) * Tr(A^2)`. -/
theorem trace_re_sq_le_rank_mul_trace_mul_self {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (Matrix.trace A).re ^ 2 ≤ (A.rank : ℝ) * (Matrix.trace (A * A)).re := by
  classical
  set μ : m → ℝ := hA.eigenvalues
  set S : Finset m := Finset.univ.filter (fun i ↦ μ i ≠ 0)
  have htr1 : (Matrix.trace A).re = ∑ i ∈ S, μ i := by
    rw [trace_of_isHermitian_eq_sum hA]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact (Finset.sum_filter_ne_zero (s := Finset.univ) (f := μ)).symm
  have htr2 : (Matrix.trace (A * A)).re = ∑ i ∈ S, μ i ^ 2 := by
    rw [trace_mul_self_of_isHermitian_eq_sum hA]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i ↦ μ i ≠ 0)
      (f := fun i ↦ μ i ^ 2) fun i _ hsq h0 ↦ hsq (by simp [h0])).symm
  have hrk : A.rank = S.card := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [htr1, htr2, hrk]
  exact sq_sum_le_card_mul_sum_sq_real S μ

/-- **Equality case of the spectral trace-rank inequality**: for a Hermitian matrix `A`,
`(Tr A)^2 = rk(A) * Tr(A^2)` holds iff `A` is a real scalar multiple of an orthogonal
projection (`IsStarProjection`). -/
theorem trace_re_sq_eq_rank_mul_trace_mul_self_iff {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (Matrix.trace A).re ^ 2 = (A.rank : ℝ) * (Matrix.trace (A * A)).re ↔
      ∃ (c : ℝ) (P : Matrix m m ℂ), IsStarProjection P ∧ A = (c : ℂ) • P := by
  classical
  set μ : m → ℝ := hA.eigenvalues
  set S : Finset m := Finset.univ.filter (fun i ↦ μ i ≠ 0)
  have htr1 : (Matrix.trace A).re = ∑ i ∈ S, μ i := by
    rw [trace_of_isHermitian_eq_sum hA]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact (Finset.sum_filter_ne_zero (s := Finset.univ) (f := μ)).symm
  have htr2 : (Matrix.trace (A * A)).re = ∑ i ∈ S, μ i ^ 2 := by
    rw [trace_mul_self_of_isHermitian_eq_sum hA]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i ↦ μ i ≠ 0)
      (f := fun i ↦ μ i ^ 2) fun i _ hsq h0 ↦ hsq (by simp [h0])).symm
  have hrk : A.rank = S.card := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [htr1, htr2, hrk, sq_sum_eq_card_mul_sum_sq_iff]
  constructor
  · intro hconst
    rcases S.eq_empty_or_nonempty with hS | ⟨i₀, hi₀⟩
    · refine ⟨0, 0, ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩, ?_⟩
      have hμ0 : μ = 0 := by
        ext i
        by_contra hi
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hS] at hiS
        exact Finset.notMem_empty i hiS
      have hA0 : A = 0 := hA.eigenvalues_eq_zero_iff.mp hμ0
      rw [hA0, smul_zero]
    · let c : ℝ := μ i₀
      let p : m → ℝ := fun i ↦ if i ∈ S then 1 else 0
      set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
      let Dp : Matrix m m ℂ := Matrix.diagonal (Complex.ofReal ∘ p)
      let P : Matrix m m ℂ := U * Dp * star U
      refine ⟨c, P, ⟨?_, ?_⟩, ?_⟩
      · change P * P = P
        rw [unitary_conj_mul_unitary_conj]
        have hDp2 : Dp * Dp = Dp := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          simp only [Function.comp_apply, p]
          split_ifs <;> simp
        rw [hDp2]
      · change Pᴴ = P
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        have hDp : Dpᴴ = Dp := isHermitian_diagonal_ofReal p
        have hUstar : (star U)ᴴ = U := by
          change (Uᴴ)ᴴ = U
          exact Matrix.conjTranspose_conjTranspose U
        rw [hUstar, hDp, ← Matrix.mul_assoc]
        rfl
      · have hspec := hA.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hspec
        have hdiag : Matrix.diagonal (RCLike.ofReal ∘ μ) = (c : ℂ) • Dp := by
          rw [← Matrix.diagonal_smul]
          congr 1
          ext i
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, p]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte, Complex.ofReal_one, mul_one, hconst i hi i₀ hi₀]
            rfl
          · have hμi : μ i = 0 := by
              by_contra hne
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp only [hi, ↓reduceIte, Complex.ofReal_zero, mul_zero, hμi, Complex.ofReal_zero]
            rfl
        rw [hspec, hdiag, Matrix.mul_smul, Matrix.smul_mul]
  · rintro ⟨c, P, hP, rfl⟩
    have hP2 : P * P = P := hP.isIdempotentElem.eq
    by_cases hc : c = 0
    · subst hc
      intro i hi j hj
      exfalso
      have h0 : ((0 : ℝ) : ℂ) • P = 0 := by simp
      have heig : hA.eigenvalues = 0 := hA.eigenvalues_eq_zero_iff.mpr h0
      exact (Finset.mem_filter.mp hi).2 (congr_fun heig i)
    · have hspec := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
      set D : Matrix m m ℂ := Matrix.diagonal (RCLike.ofReal ∘ μ)
      have hA2 : ((c : ℂ) • P) * ((c : ℂ) • P) = (c : ℂ) • ((c : ℂ) • P) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hP2, smul_smul]
      have h1 : (U * D * star U) * (U * D * star U) = (c : ℂ) • (U * D * star U) := by
        simpa only [← hspec] using hA2
      rw [unitary_conj_mul_unitary_conj, ← Matrix.smul_mul, ← Matrix.mul_smul] at h1
      have h2 := congr_arg (fun M ↦ star U * M * U) h1
      have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
      have hD2 : D * D = (c : ℂ) • D := by
        calc
          D * D = (star U * U) * (D * D) * (star U * U) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
          _ = star U * (U * (D * D) * star U) * U := by simp only [Matrix.mul_assoc]
          _ = star U * (U * ((c : ℂ) • D) * star U) * U := by rw [h2]
          _ = (star U * U) * ((c : ℂ) • D) * (star U * U) := by simp only [Matrix.mul_assoc]
          _ = (c : ℂ) • D := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      have hpt : ∀ i : m, μ i ^ 2 = c * μ i := by
        intro i
        have hcell := congr_arg (fun M ↦ M i i) hD2
        dsimp [D] at hcell
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
          Function.comp_apply] at hcell
        exact Complex.ofReal_injective (by push_cast; linear_combination hcell)
      intro i hi j hj
      have hi0 : μ i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hj0 : μ j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hic : μ i = c := mul_right_cancel₀ hi0 (by linear_combination hpt i)
      have hjc : μ j = c := mul_right_cancel₀ hj0 (by linear_combination hpt j)
      exact hic.trans hjc.symm

/-- Complex-trace variant of the spectral trace-rank equality characterization. -/
theorem trace_sq_eq_rank_mul_trace_mul_self_iff {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    Matrix.trace A ^ 2 = (A.rank : ℂ) * Matrix.trace (A * A) ↔
      ∃ (c : ℝ) (P : Matrix m m ℂ), IsStarProjection P ∧ A = (c : ℂ) • P := by
  classical
  have him1 : (Matrix.trace A).im = 0 := by
    rw [trace_of_isHermitian_eq_sum hA]
    simp
  have him2 : (Matrix.trace (A * A)).im = 0 := by
    rw [trace_mul_self_of_isHermitian_eq_sum hA]
    simp [sq]
  have h1 : Matrix.trace A = ((Matrix.trace A).re : ℂ) := Complex.ext rfl him1
  have h2 : Matrix.trace (A * A) = ((Matrix.trace (A * A)).re : ℂ) := Complex.ext rfl him2
  rw [← trace_re_sq_eq_rank_mul_trace_mul_self_iff hA]
  conv_lhs => rw [h1, h2]
  exact_mod_cast Iff.rfl

/-- Complex-scalar variant of the spectral trace-rank equality characterization. -/
theorem trace_sq_eq_rank_mul_trace_mul_self_iff_complex {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    Matrix.trace A ^ 2 = (A.rank : ℂ) * Matrix.trace (A * A) ↔
      ∃ (c : ℂ) (P : Matrix m m ℂ), IsStarProjection P ∧ A = c • P := by
  rw [trace_sq_eq_rank_mul_trace_mul_self_iff hA]
  constructor
  · rintro ⟨c, P, hP, rfl⟩
    exact ⟨(c : ℂ), P, hP, rfl⟩
  · rintro ⟨c, P, hP, rfl⟩
    by_cases hP0 : P = 0
    · subst hP0
      exact ⟨0, 0, ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩, by simp⟩
    · have hPs : Pᴴ = P := Matrix.isHermitian_iff_isSelfAdjoint.mpr hP.isSelfAdjoint
      have hherm : (c • P)ᴴ = c • P := hA.eq
      rw [Matrix.conjTranspose_smul, hPs] at hherm
      have hdiff : (star c - c) • P = 0 := by
        rw [sub_smul, hherm, sub_self]
      have hstar : star c = c := by
        rcases Function.ne_iff.mp hP0 with ⟨i, hi⟩
        rcases Function.ne_iff.mp hi with ⟨j, hij⟩
        have hcell := congr_arg (fun M : Matrix m m ℂ ↦ M i j) hdiff
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hcell
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcell).resolve_right hij)
      have him : c.im = 0 := by
        have hre := congr_arg Complex.im hstar
        simp only [RCLike.star_def, Complex.conj_im] at hre
        linarith
      have hc : c = (c.re : ℂ) := Complex.ext rfl him
      exact ⟨c.re, P, hP, congrArg (· • P) hc⟩

end Papers.arxiv_2112_00090
