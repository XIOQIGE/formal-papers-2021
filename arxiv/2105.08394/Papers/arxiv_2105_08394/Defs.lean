module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "The slice rank of a direct
   sum", arXiv:2105.08394 (v2), https://arxiv.org/abs/2105.08394. Original paper copyright (c)
   2021 W. T. Gowers, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.SliceRank
public import Mathlib.Data.Fintype.Pi

/-!
# Core Tensor Direct Sums, Block Decompositions, and Slice-Rank Bridges (`arXiv:2105.08394v2`)

This module defines the paper-wide multilinear and coordinate constructions for W. T. Gowers,
*The slice rank of a direct sum* (`arXiv:2105.08394v2`), stated on canonical
`PiTensorProduct` and coordinate-array carriers from `Mathlib` and `PaperLib`:

1. Binary and indexed coordinate direct sums (`coordDirectSum`, `coordIndexedDirectSum`) and
   diagonal tensors (`IsDiagonalTensor`).
2. Binary and multi-block module-theoretic tensor direct sums, block projections, block
   decomposition $T = \sum_\alpha T^\alpha$, and block upper-triangularity (`tensorDirectSum`,
   `multiBlockComp`, `multiBlockIncl`, `sum_multiBlockIncl_comp`, `IsBlockUpperTriangular`),
   together with bridges to `PiTensorProduct.piFunEquiv`.
3. Curried 3-tensor equivalence with `Fin 3`-indexed coordinate arrays (`threeTensorEquiv` and
   `hasCoordSliceRankAtMost_threeTensorEquiv_iff`).
4. Coordinate Kronecker products and powers (`coordKronecker`, `coordKroneckerPow`) and
   block-support / block-slice / partial-block-slice constructions from Section 4.

All declarations reside in `namespace Papers.arxiv_2105_08394` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08394.coordDirectSum`, `Papers.arxiv_2105_08394.coordIndexedDirectSum`,
  `Papers.arxiv_2105_08394.IsDiagonalTensor`.
* `Papers.arxiv_2105_08394.tensorDirectSum`, `Papers.arxiv_2105_08394.multiBlockComp`,
  `Papers.arxiv_2105_08394.multiBlockIncl`, `Papers.arxiv_2105_08394.sum_multiBlockIncl_comp`,
  `Papers.arxiv_2105_08394.IsBlockUpperTriangular`.
* `Papers.arxiv_2105_08394.coordSliceRank_coordDirectSum_eq_sliceRank_tensorDirectSum`,
  `Papers.arxiv_2105_08394.threeTensorEquiv`.
* `Papers.arxiv_2105_08394.coordKronecker`, `Papers.arxiv_2105_08394.coordKroneckerPow`,
  `Papers.arxiv_2105_08394.blockSupport`, `Papers.arxiv_2105_08394.coordBlockSlice`,
  `Papers.arxiv_2105_08394.coordBlockSubsetRestrict`,
  `Papers.arxiv_2105_08394.IsPartialBlockSliceSet`, `Papers.arxiv_2105_08394.IsMaximalBlock`.

## Source correspondence

* `main.tex` (`arXiv:2105.08394v2`):
  - Section 1, lines 111–133: diagonal tensors (``), binary and $m$-fold direct
    sums (``).
  - Section 2, lines 163–173, 187, 216–234: coordinate/tensor-product identification, block
    projections $T^\alpha$, and block upper-triangular tensors (``,
    ``).
  - Section 3, lines 376–384: curried 3-tensor coordinate slice-rank bridge (``).
  - Section 4, lines 857–872: Kronecker tensor products/powers, block support, block slices,
    partial block slices, and maximal blocks.

## Formalization Notes

None.
-/

public section

open PiTensorProduct
open scoped TensorProduct

namespace Papers.arxiv_2105_08394

/-! ### Coordinate direct sums and diagonal tensors -/

section CoordDirectSum

/-- Direct sum $T_1 \oplus T_2$ of two coordinate tensors $T_k : (\prod_i X_k(i)) \to R$, taking
value $T_1(x)$ when all coordinates lie in $X_1$, $T_2(x)$ when all lie in $X_2$, and $0$
otherwise. -/
noncomputable def coordDirectSum {R ι : Type*} [Zero R] {X₁ X₂ : ι → Type*}
    (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) (x : ∀ i, X₁ i ⊕ X₂ i) : R := by
  classical
  exact if h₁ : ∃ x₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (x₁ i) then T₁ h₁.choose
    else if h₂ : ∃ x₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (x₂ i) then T₂ h₂.choose
    else 0

theorem coordDirectSum_def {R ι : Type*} [Zero R] {X₁ X₂ : ι → Type*}
    (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) :
    coordDirectSum T₁ T₂ = fun x ↦ by
      classical
      exact if h₁ : ∃ x₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (x₁ i) then T₁ h₁.choose
        else if h₂ : ∃ x₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (x₂ i) then T₂ h₂.choose
        else 0 := by rfl

@[simp]
theorem coordDirectSum_inl {R ι : Type*} [Zero R] {X₁ X₂ : ι → Type*}
    (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) (x₁ : ∀ i, X₁ i) :
    coordDirectSum T₁ T₂ (fun i ↦ Sum.inl (x₁ i)) = T₁ x₁ := by
  classical
  have h₁ : ∃ y₁ : ∀ i, X₁ i, (fun i ↦ (Sum.inl (x₁ i) : X₁ i ⊕ X₂ i)) = fun i ↦ Sum.inl (y₁ i) :=
    ⟨x₁, rfl⟩
  have heq : h₁.choose = x₁ := funext fun i ↦ Sum.inl.inj (congrFun h₁.choose_spec i).symm
  simp [coordDirectSum, h₁, heq]

@[simp]
theorem coordDirectSum_inr {R ι : Type*} [Zero R] [Nonempty ι] {X₁ X₂ : ι → Type*}
    (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) (x₂ : ∀ i, X₂ i) :
    coordDirectSum T₁ T₂ (fun i ↦ Sum.inr (x₂ i)) = T₂ x₂ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hn₁ : ¬ ∃ y₁ : ∀ i, X₁ i,
      (fun i ↦ (Sum.inr (x₂ i) : X₁ i ⊕ X₂ i)) = fun i ↦ Sum.inl (y₁ i) := by
    rintro ⟨y₁, hy₁⟩
    exact Sum.inr_ne_inl (congrFun hy₁ i₀)
  have h₂ : ∃ y₂ : ∀ i, X₂ i, (fun i ↦ (Sum.inr (x₂ i) : X₁ i ⊕ X₂ i)) = fun i ↦ Sum.inr (y₂ i) :=
    ⟨x₂, rfl⟩
  have heq : h₂.choose = x₂ := funext fun i ↦ Sum.inr.inj (congrFun h₂.choose_spec i).symm
  simp [coordDirectSum, hn₁, h₂, heq]

theorem coordDirectSum_eq_zero_of_mixed {R ι : Type*} [Zero R] {X₁ X₂ : ι → Type*}
    (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) {x : ∀ i, X₁ i ⊕ X₂ i} {i₁ i₂ : ι}
    {a : X₁ i₁} {b : X₂ i₂} (ha : x i₁ = Sum.inl a) (hb : x i₂ = Sum.inr b) :
    coordDirectSum T₁ T₂ x = 0 := by
  classical
  have hn₁ : ¬ ∃ y₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (y₁ i) := by
    rintro ⟨y₁, hy₁⟩
    have := hb.symm.trans (congrFun hy₁ i₂)
    exact Sum.inr_ne_inl this
  have hn₂ : ¬ ∃ y₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (y₂ i) := by
    rintro ⟨y₂, hy₂⟩
    have := ha.symm.trans (congrFun hy₂ i₁)
    exact Sum.inl_ne_inr this
  simp [coordDirectSum, hn₁, hn₂]

/-- Zero-extension of a single block tensor $T_q : (\prod_i X_q(i)) \to R$ to the sigma-indexed
disjoint union $\prod_i \sum_{q'} X_{q'}(i)$. -/
noncomputable def coordBlockLift {R ι κ : Type*} [Zero R] {X : κ → ι → Type*} (q : κ)
    (Tq : (∀ i, X q i) → R) (x : ∀ i, Σ q' : κ, X q' i) : R := by
  classical
  exact if h : ∃ y : ∀ i, X q i, x = fun i ↦ ⟨q, y i⟩ then Tq h.choose else 0

theorem coordBlockLift_def {R ι κ : Type*} [Zero R] {X : κ → ι → Type*} (q : κ)
    (Tq : (∀ i, X q i) → R) :
    coordBlockLift q Tq = fun x ↦ by
      classical
      exact if h : ∃ y : ∀ i, X q i, x = fun i ↦ ⟨q, y i⟩ then Tq h.choose else 0 := by rfl

@[simp]
theorem coordBlockLift_same {R ι κ : Type*} [Zero R] {X : κ → ι → Type*} (q : κ)
    (Tq : (∀ i, X q i) → R) (y : ∀ i, X q i) :
    coordBlockLift q Tq (fun i ↦ ⟨q, y i⟩) = Tq y := by
  classical
  have h : ∃ z : ∀ i, X q i, (fun i ↦ (⟨q, y i⟩ : Σ q' : κ, X q' i)) = fun i ↦ ⟨q, z i⟩ :=
    ⟨y, rfl⟩
  have heq : h.choose = y := funext fun i ↦
    eq_of_heq (Sigma.mk.inj_iff.mp (congrFun h.choose_spec i).symm).2
  simp [coordBlockLift, h, heq]

theorem coordBlockLift_of_ne {R ι κ : Type*} [Zero R] {X : κ → ι → Type*} {q : κ}
    (Tq : (∀ i, X q i) → R) {x : ∀ i, Σ q' : κ, X q' i} {i₀ : ι} (hne : (x i₀).1 ≠ q) :
    coordBlockLift q Tq x = 0 := by
  classical
  have hn : ¬ ∃ y : ∀ i, X q i, x = fun i ↦ ⟨q, y i⟩ := by
    rintro ⟨y, hy⟩
    exact hne (congrArg Sigma.fst (congrFun hy i₀))
  simp [coordBlockLift, hn]

/-- Indexed $m$-fold direct sum $\bigoplus_{q \in \kappa} T_q$ of coordinate tensors on
$\prod_i \sum_{q \in \kappa} X_q(i)$. -/
noncomputable def coordIndexedDirectSum {R ι κ : Type*} [AddCommMonoid R] [Fintype κ]
    {X : κ → ι → Type*} (T : ∀ q : κ, (∀ i, X q i) → R) (x : ∀ i, Σ q : κ, X q i) : R :=
  ∑ q : κ, coordBlockLift q (T q) x

theorem coordIndexedDirectSum_def {R ι κ : Type*} [AddCommMonoid R] [Fintype κ]
    {X : κ → ι → Type*} (T : ∀ q : κ, (∀ i, X q i) → R) :
    coordIndexedDirectSum T = fun x ↦ ∑ q : κ, coordBlockLift q (T q) x := by rfl

@[simp]
theorem coordIndexedDirectSum_same {R ι κ : Type*} [AddCommMonoid R] [Fintype κ] [Nonempty ι]
    {X : κ → ι → Type*} (T : ∀ q : κ, (∀ i, X q i) → R) (q : κ) (y : ∀ i, X q i) :
    coordIndexedDirectSum T (fun i ↦ ⟨q, y i⟩) = T q y := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [coordIndexedDirectSum, Finset.sum_eq_single q]
  · exact coordBlockLift_same q (T q) y
  · intro q' _ hq'
    exact coordBlockLift_of_ne (T q') (i₀ := i₀) (Ne.symm hq')
  · intro habs; exact absurd (Finset.mem_univ q) habs

theorem coordIndexedDirectSum_of_mixed {R ι κ : Type*} [AddCommMonoid R] [Fintype κ]
    {X : κ → ι → Type*} (T : ∀ q : κ, (∀ i, X q i) → R) {x : ∀ i, Σ q : κ, X q i}
    {i₁ i₂ : ι} (hne : (x i₁).1 ≠ (x i₂).1) :
    coordIndexedDirectSum T x = 0 := by
  classical
  rw [coordIndexedDirectSum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases h₁ : (x i₁).1 = q
  · exact coordBlockLift_of_ne (T q) (i₀ := i₂) (fun h₂ ↦ hne (h₁.trans h₂.symm))
  · exact coordBlockLift_of_ne (T q) (i₀ := i₁) h₁

/-- Predicate asserting that $T : (\iota \to X) \to R$ is a diagonal tensor, i.e., $T(x) = 0$
whenever not all coordinates of $x$ are equal. -/
def IsDiagonalTensor {R ι X : Type*} [Zero R] (T : (ι → X) → R) : Prop :=
  ∀ x : ι → X, ¬ (∀ i j : ι, x i = x j) → T x = 0

theorem isDiagonalTensor_def {R ι X : Type*} [Zero R] (T : (ι → X) → R) :
    IsDiagonalTensor T = (∀ x : ι → X, ¬ (∀ i j : ι, x i = x j) → T x = 0) := by rfl

@[simp, grind =]
theorem isDiagonalTensor_iff {R ι X : Type*} [Zero R] {T : (ι → X) → R} :
    IsDiagonalTensor T ↔ ∀ x : ι → X, T x ≠ 0 → ∀ i j : ι, x i = x j := by
  classical
  simp only [IsDiagonalTensor, not_imp_comm]

end CoordDirectSum

/-! ### Module-theoretic direct sums, block components, and `piFunEquiv` bridges -/

section ModuleDirectSum

/-- Direct sum $T_1 \oplus T_2 \in \bigotimes_i (V_1(i) \times V_2(i))$ of two module tensors
$T_1 \in \bigotimes_i V_1(i)$ and $T_2 \in \bigotimes_i V_2(i)$. -/
noncomputable def tensorDirectSum {R ι : Type*} [CommSemiring R] {V₁ V₂ : ι → Type*}
    [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    [∀ i, AddCommMonoid (V₂ i)] [∀ i, Module R (V₂ i)]
    (T₁ : ⨂[R] i, V₁ i) (T₂ : ⨂[R] i, V₂ i) : ⨂[R] i, (V₁ i × V₂ i) :=
  PiTensorProduct.map (fun i ↦ LinearMap.inl R (V₁ i) (V₂ i)) T₁ +
    PiTensorProduct.map (fun i ↦ LinearMap.inr R (V₁ i) (V₂ i)) T₂

theorem tensorDirectSum_def {R ι : Type*} [CommSemiring R] {V₁ V₂ : ι → Type*}
    [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    [∀ i, AddCommMonoid (V₂ i)] [∀ i, Module R (V₂ i)]
    (T₁ : ⨂[R] i, V₁ i) (T₂ : ⨂[R] i, V₂ i) :
    tensorDirectSum T₁ T₂ =
      PiTensorProduct.map (fun i ↦ LinearMap.inl R (V₁ i) (V₂ i)) T₁ +
        PiTensorProduct.map (fun i ↦ LinearMap.inr R (V₁ i) (V₂ i)) T₂ := by rfl

/-- Upper bound $\sigma(T_1 \oplus T_2) \le \sigma(T_1) + \sigma(T_2)$ by subadditivity and
slotwise linearity. -/
theorem sliceRank_tensorDirectSum_le {R ι : Type*} [CommSemiring R] [Nonempty ι]
    {V₁ V₂ : ι → Type*} [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    [∀ i, AddCommMonoid (V₂ i)] [∀ i, Module R (V₂ i)]
    (T₁ : ⨂[R] i, V₁ i) (T₂ : ⨂[R] i, V₂ i) :
    sliceRank R (fun i ↦ V₁ i × V₂ i) (tensorDirectSum T₁ T₂) ≤
      sliceRank R V₁ T₁ + sliceRank R V₂ T₂ := by
  rw [tensorDirectSum_def]
  exact (sliceRank_add_le _ _).trans (Nat.add_le_add
    (sliceRank_map_le (fun i ↦ LinearMap.inl R (V₁ i) (V₂ i)) T₁)
    (sliceRank_map_le (fun i ↦ LinearMap.inr R (V₁ i) (V₂ i)) T₂))

/-- Projection onto component $T^\alpha \in \bigotimes_i V(i, \alpha(i))$ of a tensor in
$\bigotimes_i \prod_{c \in \kappa} V(i, c)$. -/
noncomputable def multiBlockComp {R ι κ : Type*} [CommSemiring R]
    (V : ∀ (_ : ι) (_ : κ), Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (α : ι → κ) : (⨂[R] i, ∀ c : κ, V i c) →ₗ[R] (⨂[R] i, V i (α i)) :=
  PiTensorProduct.map (fun i ↦ LinearMap.proj (α i))

theorem multiBlockComp_def {R ι κ : Type*} [CommSemiring R]
    (V : ∀ (_ : ι) (_ : κ), Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (α : ι → κ) :
    multiBlockComp (R := R) V α = PiTensorProduct.map (fun i ↦ LinearMap.proj (α i)) := by rfl

@[simp]
theorem multiBlockComp_tprod {R ι κ : Type*} [CommSemiring R]
    (V : ∀ (_ : ι) (_ : κ), Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (α : ι → κ) (v : ∀ (i : ι) (c : κ), V i c) :
    multiBlockComp (R := R) V α (⨂ₜ[R] i, v i) = ⨂ₜ[R] i, v i (α i) :=
  PiTensorProduct.map_tprod _ _

/-- Inclusion of block $\bigotimes_i V(i, \alpha(i))$ into
$\bigotimes_i \prod_{c \in \kappa} V(i, c)$. -/
noncomputable def multiBlockIncl {R ι κ : Type*} [CommSemiring R]
    (V : ∀ (_ : ι) (_ : κ), Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (α : ι → κ) : (⨂[R] i, V i (α i)) →ₗ[R] (⨂[R] i, ∀ c : κ, V i c) :=
  let _ : DecidableEq κ := Classical.decEq κ
  PiTensorProduct.map (fun i ↦ LinearMap.single R (V i) (α i))

@[simp]
theorem multiBlockComp_multiBlockIncl_self {R ι κ : Type*} [CommSemiring R]
    (V : ∀ (_ : ι) (_ : κ), Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (α : ι → κ) (S : ⨂[R] i, V i (α i)) :
    multiBlockComp (R := R) V α (multiBlockIncl (R := R) V α S) = S := by
  classical
  induction S using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, multiBlockIncl, multiBlockComp,
      show PiTensorProduct.tprod R v = ⨂ₜ[R] i, v i from rfl,
      PiTensorProduct.map_tprod, LinearMap.proj_apply, LinearMap.coe_single, Pi.single_eq_same]
  | add x y hx hy => simp [map_add, hx, hy]

theorem multiBlockComp_multiBlockIncl_of_ne {R ι κ : Type*} [CommSemiring R]
    (V : ∀ (_ : ι) (_ : κ), Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    {α β : ι → κ} (hne : α ≠ β) (S : ⨂[R] i, V i (α i)) :
    multiBlockComp (R := R) V β (multiBlockIncl (R := R) V α S) = 0 := by
  classical
  have ⟨i₀, hi₀⟩ : ∃ i, α i ≠ β i := Function.ne_iff.mp hne
  induction S using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, map_smul]
    have ht : (⨂ₜ[R] i, (Pi.single (α i) (v i) : ∀ c, V i c) (β i)) = 0 :=
      (PiTensorProduct.tprod R).map_coord_zero i₀ (Pi.single_eq_of_ne hi₀.symm _)
    simpa [multiBlockIncl, multiBlockComp,
      show PiTensorProduct.tprod R v = ⨂ₜ[R] i, v i from rfl] using congrArg (r • ·) ht
  | add x y hx hy => simp [map_add, hx, hy]

/-- Block decomposition identity $T = \sum_{\alpha : \iota \to \kappa} T^\alpha$ in
$\bigotimes_{i \in \iota} \prod_{c \in \kappa} V(i, c)$. -/
theorem sum_multiBlockIncl_comp {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (V : ∀ (_ : ι) (_ : κ), Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (T : ⨂[R] i, ∀ c : κ, V i c) :
    (let _ : DecidableEq ι := Classical.decEq ι; ∑ α : ι → κ,
      multiBlockIncl (R := R) V α (multiBlockComp (R := R) V α T)) = T := by
  classical
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, ← Finset.smul_sum]
    refine congrArg (r • ·) ?_
    have hv : v = fun i ↦ ∑ c ∈ (Finset.univ : Finset κ), Pi.single c (v i c) := by
      ext i c'; simp [Finset.sum_apply]
    have hms := (PiTensorProduct.tprod R (s := fun i ↦ ∀ c, V i c)).map_sum_finset
      (fun i (c : κ) ↦ (Pi.single c (v i c) : ∀ c', V i c')) (fun _ ↦ Finset.univ)
    rw [← hv] at hms
    have huniv : (Fintype.piFinset fun _ : ι ↦ (Finset.univ : Finset κ)) = Finset.univ := by
      ext α; simp
    conv_rhs => rw [hms, huniv]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [multiBlockIncl, multiBlockComp]
  | add x y hx hy => simp [map_add, Finset.sum_add_distrib, hx, hy]

/-- Linear equivalence `(∀ c : Fin 2, W c) ≃ₗ[R] W 0 × W 1` bridging 2-block indexed families with
binary module products. -/
def finTwoPiLinearEquivProd (R : Type*) [Semiring R] (W : Fin 2 → Type*)
    [∀ c, AddCommMonoid (W c)] [∀ c, Module R (W c)] :
    (∀ c : Fin 2, W c) ≃ₗ[R] W 0 × W 1 where
  toFun f := (f 0, f 1)
  invFun p | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext ⟨_ | ⟨_ | _, _⟩, _⟩ <;> first | rfl | omega
  right_inv _ := rfl

@[simp]
theorem finTwoPiLinearEquivProd_apply (R : Type*) [Semiring R] (W : Fin 2 → Type*)
    [∀ c, AddCommMonoid (W c)] [∀ c, Module R (W c)] (f : ∀ c : Fin 2, W c) :
    finTwoPiLinearEquivProd R W f = (f 0, f 1) := by rfl

/-- Predicate asserting that
$T \in \bigotimes_{i : \mathrm{Fin}\ d} \prod_{c : \mathrm{Fin}\ k} V(i, c)$ is block upper
triangular, i.e., $T^\alpha = 0$ whenever $\alpha$ is not monotone. -/
def IsBlockUpperTriangular {R : Type*} [CommSemiring R] {d k : ℕ}
    (V : Fin d → Fin k → Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (T : ⨂[R] i : Fin d, ∀ c : Fin k, V i c) : Prop :=
  ∀ α : Fin d → Fin k, ¬ Monotone α → multiBlockComp (R := R) V α T = 0

theorem isBlockUpperTriangular_def {R : Type*} [CommSemiring R] {d k : ℕ}
    (V : Fin d → Fin k → Type*) [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    (T : ⨂[R] i : Fin d, ∀ c : Fin k, V i c) :
    IsBlockUpperTriangular V T =
      (∀ α : Fin d → Fin k, ¬ Monotone α → multiBlockComp (R := R) V α T = 0) := by rfl

@[simp, grind =]
theorem isBlockUpperTriangular_iff {R : Type*} [CommSemiring R] {d k : ℕ}
    {V : Fin d → Fin k → Type*} [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)]
    {T : ⨂[R] i : Fin d, ∀ c : Fin k, V i c} :
    IsBlockUpperTriangular V T ↔
      ∀ α : Fin d → Fin k, ¬ Monotone α → multiBlockComp (R := R) V α T = 0 := Iff.rfl

/-- Linear equivalence decomposing functions on a binary disjoint union `A ⊕ B → R` into
`(A → R) × (B → R)`. -/
def sumFunLinearEquivProd (R A B : Type*) [Semiring R] :
    (A ⊕ B → R) ≃ₗ[R] (A → R) × (B → R) where
  toFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  invFun pq := Sum.elim pq.1 pq.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext (a | b) <;> rfl
  right_inv _ := Prod.ext rfl rfl

@[simp]
theorem sumFunLinearEquivProd_symm_inl {R A B : Type*} [Semiring R] (f : A → R) (g : B → R)
    (a : A) : (sumFunLinearEquivProd R A B).symm (f, g) (Sum.inl a) = f a := by rfl

@[simp]
theorem sumFunLinearEquivProd_symm_inr {R A B : Type*} [Semiring R] (f : A → R) (g : B → R)
    (b : B) : (sumFunLinearEquivProd R A B).symm (f, g) (Sum.inr b) = g b := by rfl

private lemma coordDirectSum_add_zero_zero {R ι : Type*} [AddCommMonoid R] [Nonempty ι]
    {X₁ X₂ : ι → Type*} (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) :
    coordDirectSum T₁ 0 + coordDirectSum 0 T₂ = coordDirectSum T₁ T₂ := by
  classical
  ext x
  by_cases h₁ : ∃ x₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (x₁ i)
  · rcases h₁ with ⟨x₁, rfl⟩; simp [Pi.add_apply]
  · by_cases h₂ : ∃ x₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (x₂ i)
    · rcases h₂ with ⟨x₂, rfl⟩; simp [Pi.add_apply]
    · simp [Pi.add_apply, coordDirectSum, h₁, h₂]

private def extractInl {A B : Type*} : ∀ s : A ⊕ B, (∀ b, s ≠ Sum.inr b) → A
  | Sum.inl a, _ => a
  | Sum.inr b, hs => absurd rfl (hs b)

private lemma sum_inl_extractInl {A B : Type*} :
    ∀ (s : A ⊕ B) (hs : ∀ b, s ≠ Sum.inr b), Sum.inl (extractInl s hs) = s
  | Sum.inl _, _ => rfl
  | Sum.inr b, hs => absurd rfl (hs b)

private def extractInr {A B : Type*} : ∀ s : A ⊕ B, (∀ a, s ≠ Sum.inl a) → B
  | Sum.inl a, hs => absurd rfl (hs a)
  | Sum.inr b, _ => b

private lemma sum_inr_extractInr {A B : Type*} :
    ∀ (s : A ⊕ B) (hs : ∀ a, s ≠ Sum.inl a), Sum.inr (extractInr s hs) = s
  | Sum.inl a, hs => absurd rfl (hs a)
  | Sum.inr _, _ => rfl

/-- Under `piFunEquiv`, `coordDirectSum T₁ T₂` corresponds to `tensorDirectSum` of the inverse
images of `T₁` and `T₂`. -/
theorem piFunEquiv_congr_tensorDirectSum {R ι : Type*} [CommSemiring R] [Finite ι] [Nonempty ι]
    {X₁ X₂ : ι → Type*} [∀ i, Finite (X₁ i)] [∀ i, Finite (X₂ i)]
    (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) :
    piFunEquiv (R := R) (fun i ↦ X₁ i ⊕ X₂ i)
      (PiTensorProduct.congr (fun i ↦ (sumFunLinearEquivProd R (X₁ i) (X₂ i)).symm)
        (tensorDirectSum ((piFunEquiv (R := R) X₁).symm T₁)
          ((piFunEquiv (R := R) X₂).symm T₂))) =
      coordDirectSum T₁ T₂ := by
  classical
  cases nonempty_fintype ι
  have hleft : ∀ S : ⨂[R] i, (X₁ i → R),
      piFunEquiv (R := R) (fun i ↦ X₁ i ⊕ X₂ i)
        (PiTensorProduct.congr (fun i ↦ (sumFunLinearEquivProd R (X₁ i) (X₂ i)).symm)
          (PiTensorProduct.map (fun i ↦ LinearMap.inl R (X₁ i → R) (X₂ i → R)) S)) =
        coordDirectSum (piFunEquiv (R := R) X₁ S) 0 := by
    intro S
    induction S using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      ext x
      simp only [map_smul, Pi.smul_apply, smul_eq_mul,
        show PiTensorProduct.tprod R f = ⨂ₜ[R] i, f i from rfl,
        PiTensorProduct.map_tprod, congr_tprod, piFunEquiv_tprod_apply, LinearMap.inl_apply]
      by_cases h₁ : ∃ x₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (x₁ i)
      · rcases h₁ with ⟨x₁, rfl⟩; simp
      · have hnot_all_inl : ∃ i₀ : ι, ∃ b : X₂ i₀, x i₀ = Sum.inr b := by
          by_contra hcontra; push Not at hcontra
          exact h₁ ⟨fun i ↦ extractInl (x i) (hcontra i),
            funext fun i ↦ (sum_inl_extractInl (x i) (hcontra i)).symm⟩
        rcases hnot_all_inl with ⟨i₀, b, hxi₀⟩
        have hprod : ∏ i : ι, (sumFunLinearEquivProd R (X₁ i) (X₂ i)).symm (f i, 0) (x i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hxi₀]; simp)
        rw [hprod, mul_zero]
        by_cases h₂ : ∃ x₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (x₂ i)
        · rcases h₂ with ⟨x₂, rfl⟩; simp
        · simp [coordDirectSum, h₁, h₂]
    | add u v hu hv =>
      ext x; simp only [map_add, Pi.add_apply, hu, hv]
      by_cases h₁ : ∃ x₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (x₁ i)
      · rcases h₁ with ⟨x₁, rfl⟩; simp
      · by_cases h₂ : ∃ x₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (x₂ i)
        · rcases h₂ with ⟨x₂, rfl⟩; simp
        · simp [coordDirectSum, h₁, h₂]
  have hright : ∀ S : ⨂[R] i, (X₂ i → R),
      piFunEquiv (R := R) (fun i ↦ X₁ i ⊕ X₂ i)
        (PiTensorProduct.congr (fun i ↦ (sumFunLinearEquivProd R (X₁ i) (X₂ i)).symm)
          (PiTensorProduct.map (fun i ↦ LinearMap.inr R (X₁ i → R) (X₂ i → R)) S)) =
        coordDirectSum 0 (piFunEquiv (R := R) X₂ S) := by
    intro S
    induction S using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      ext x
      simp only [map_smul, Pi.smul_apply, smul_eq_mul,
        show PiTensorProduct.tprod R f = ⨂ₜ[R] i, f i from rfl,
        PiTensorProduct.map_tprod, congr_tprod, piFunEquiv_tprod_apply, LinearMap.inr_apply]
      by_cases h₂ : ∃ x₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (x₂ i)
      · rcases h₂ with ⟨x₂, rfl⟩; simp
      · have hnot_all_inr : ∃ i₀ : ι, ∃ a : X₁ i₀, x i₀ = Sum.inl a := by
          by_contra hcontra; push Not at hcontra
          exact h₂ ⟨fun i ↦ extractInr (x i) (hcontra i),
            funext fun i ↦ (sum_inr_extractInr (x i) (hcontra i)).symm⟩
        rcases hnot_all_inr with ⟨i₀, a, hxi₀⟩
        have hprod : ∏ i : ι, (sumFunLinearEquivProd R (X₁ i) (X₂ i)).symm (0, f i) (x i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hxi₀]; simp)
        rw [hprod, mul_zero]
        by_cases h₁ : ∃ x₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (x₁ i)
        · rcases h₁ with ⟨x₁, rfl⟩; simp
        · simp [coordDirectSum, h₁, h₂]
    | add u v hu hv =>
      ext x; simp only [map_add, Pi.add_apply, hu, hv]
      by_cases h₁ : ∃ x₁ : ∀ i, X₁ i, x = fun i ↦ Sum.inl (x₁ i)
      · rcases h₁ with ⟨x₁, rfl⟩; simp
      · by_cases h₂ : ∃ x₂ : ∀ i, X₂ i, x = fun i ↦ Sum.inr (x₂ i)
        · rcases h₂ with ⟨x₂, rfl⟩; simp
        · simp [coordDirectSum, h₁, h₂]
  rw [tensorDirectSum_def, map_add, map_add, hleft, hright,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact coordDirectSum_add_zero_zero T₁ T₂

/-- Coordinate slice rank of `coordDirectSum T₁ T₂` agrees with the module slice rank of
`tensorDirectSum` of the corresponding tensors. -/
theorem coordSliceRank_coordDirectSum_eq_sliceRank_tensorDirectSum {R ι : Type*} [CommSemiring R]
    [Finite ι] [Nonempty ι] {X₁ X₂ : ι → Type*} [∀ i, Finite (X₁ i)] [∀ i, Finite (X₂ i)]
    (T₁ : (∀ i, X₁ i) → R) (T₂ : (∀ i, X₂ i) → R) :
    coordSliceRank R (fun i ↦ X₁ i ⊕ X₂ i) (coordDirectSum T₁ T₂) =
      sliceRank R (fun i ↦ (X₁ i → R) × (X₂ i → R))
        (tensorDirectSum ((piFunEquiv (R := R) X₁).symm T₁)
          ((piFunEquiv (R := R) X₂).symm T₂)) := by
  rw [← piFunEquiv_congr_tensorDirectSum T₁ T₂, coordSliceRank_piFunEquiv, sliceRank_congr]

end ModuleDirectSum

/-! ### Curried 3-tensor coordinate slice-rank bridge -/

section ThreeTensorBridge

universe u

/-- Canonical family of coordinate types `Fin 3 → Type u` associated with `(X, Y, Z)`. -/
abbrev threeSlotFamily (X Y Z : Type u) : Fin 3 → Type u :=
  Fin.cases X (Fin.cases Y (Fin.cases Z finZeroElim))

/-- Linear equivalence between curried 3-tensors `X → Y → Z → R` and `Fin 3`-indexed coordinate
arrays `(∀ i : Fin 3, threeSlotFamily X Y Z i) → R`. -/
def threeTensorEquiv (R : Type*) [Semiring R] (X Y Z : Type u) :
    (X → Y → Z → R) ≃ₗ[R] ((∀ i : Fin 3, threeSlotFamily X Y Z i) → R) where
  toFun T p := T (p 0) (p 1) (p 2)
  invFun F x y z := F (Fin.cases x (Fin.cases y (Fin.cases z finZeroElim)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv F := funext fun p ↦ congrArg F (funext fun i ↦ by
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | rfl | omega)

@[simp]
theorem threeTensorEquiv_apply (R : Type*) [Semiring R] {X Y Z : Type u}
    (T : X → Y → Z → R) (p : ∀ i : Fin 3, threeSlotFamily X Y Z i) :
    threeTensorEquiv R X Y Z T p = T (p 0) (p 1) (p 2) := by rfl

@[simp]
theorem threeTensorEquiv_symm_apply (R : Type*) [Semiring R] {X Y Z : Type u}
    (F : (∀ i : Fin 3, threeSlotFamily X Y Z i) → R) (x : X) (y : Y) (z : Z) :
    (threeTensorEquiv R X Y Z).symm F x y z =
      F (Fin.cases x (Fin.cases y (Fin.cases z finZeroElim))) := by rfl

/-- Characterization of `HasCoordSliceRankAtMost` for curried 3-tensors via explicit `(r, s, t)`
three-way slice decompositions. -/
theorem hasCoordSliceRankAtMost_threeTensorEquiv_iff {R : Type*} [CommSemiring R]
    {X Y Z : Type u} {m : ℕ} {T : X → Y → Z → R} :
    HasCoordSliceRankAtMost R (threeSlotFamily X Y Z) m (threeTensorEquiv R X Y Z T) ↔
      ∃ (r s t : ℕ), r + s + t ≤ m ∧
        ∃ (a : Fin r → X → R) (b : Fin r → Y → Z → R)
          (c : Fin s → Y → R) (d : Fin s → X → Z → R)
          (e : Fin t → Z → R) (f : Fin t → X → Y → R),
          ∀ x y z, T x y z = (∑ i, a i x * b i y z) + (∑ j, c j y * d j x z) +
            (∑ k, e k z * f k x y) := by
  rw [hasCoordSliceRankAtMost_iff_sum_le]
  constructor
  · rintro ⟨cnt, hcnt, u, v, hT⟩
    refine ⟨cnt 0, cnt 1, cnt 2, ?_,
      u 0, fun i y z ↦ v 0 i (fun k ↦ by
        rcases k with ⟨⟨_ | _ | _ | _, hk⟩, hne⟩
        · exact absurd rfl hne
        · exact y
        · exact z
        · omega),
      u 1, fun j x z ↦ v 1 j (fun k ↦ by
        rcases k with ⟨⟨_ | _ | _ | _, hk⟩, hne⟩
        · exact x
        · exact absurd rfl hne
        · exact z
        · omega),
      u 2, fun k x y ↦ v 2 k (fun q ↦ by
        rcases q with ⟨⟨_ | _ | _ | _, hq⟩, hne⟩
        · exact x
        · exact y
        · exact absurd rfl hne
        · omega), fun x y z ↦ ?_⟩
    · simpa [Fin.sum_univ_three, add_assoc] using hcnt
    · let p : ∀ i : Fin 3, threeSlotFamily X Y Z i :=
        Fin.cases x (Fin.cases y (Fin.cases z finZeroElim))
      have hp := congrFun hT p
      rw [threeTensorEquiv_apply, Fin.sum_univ_three] at hp
      change T x y z = _ + _ + _ at hp
      rw [hp]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ congrArg (u 0 i x * v 0 i ·) (funext fun k ↦ ?_)
          rcases k with ⟨k, hne⟩; fin_cases k
          · exact absurd rfl hne
          · rfl
          · rfl
        · refine Finset.sum_congr rfl fun j _ ↦ congrArg (u 1 j y * v 1 j ·) (funext fun k ↦ ?_)
          rcases k with ⟨k, hne⟩; fin_cases k
          · rfl
          · exact absurd rfl hne
          · rfl
      · refine Finset.sum_congr rfl fun k _ ↦ congrArg (u 2 k z * v 2 k ·) (funext fun q ↦ ?_)
        rcases q with ⟨q, hne⟩; fin_cases q
        · rfl
        · rfl
        · exact absurd rfl hne
  · rintro ⟨r, s, t, hrst, a, b, c, d, e, f, hT⟩
    let cnt : Fin 3 → ℕ := ![r, s, t]
    refine ⟨cnt, by simpa [cnt, Fin.sum_univ_three, add_assoc] using hrst,
      fun i ↦ Fin.cases a (Fin.cases c (Fin.cases e finZeroElim)) i,
      fun i ↦ Fin.cases
        (fun idx (w : ∀ k : ({(0 : Fin 3)}ᶜ : Set (Fin 3)), threeSlotFamily X Y Z k.1) ↦
          b idx (w ⟨1, by decide⟩) (w ⟨2, by decide⟩))
        (Fin.cases
          (fun idx (w : ∀ k : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), threeSlotFamily X Y Z k.1) ↦
            d idx (w ⟨0, by decide⟩) (w ⟨2, by decide⟩))
          (Fin.cases
            (fun idx (w : ∀ k : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), threeSlotFamily X Y Z k.1) ↦
              f idx (w ⟨0, by decide⟩) (w ⟨1, by decide⟩))
            finZeroElim)) i, ?_⟩
    ext p
    rw [threeTensorEquiv_apply, hT (p 0) (p 1) (p 2)]
    simp only [Fin.sum_univ_three]
    rfl

end ThreeTensorBridge

/-! ### Coordinate Kronecker products, powers, and Section 4 block-slice constructions -/

section KroneckerAndBlockSlices

/-- Coordinate Kronecker (outer) product $S \boxtimes T$ of two $\iota$-tensors $S$ and $T$. -/
def coordKronecker {R ι : Type*} [Mul R] {X Y : ι → Type*}
    (S : (∀ i, X i) → R) (T : (∀ i, Y i) → R) (p : ∀ i, X i × Y i) : R :=
  S (fun i ↦ (p i).1) * T (fun i ↦ (p i).2)

theorem coordKronecker_def {R ι : Type*} [Mul R] {X Y : ι → Type*}
    (S : (∀ i, X i) → R) (T : (∀ i, Y i) → R) :
    coordKronecker S T = fun p ↦ S (fun i ↦ (p i).1) * T (fun i ↦ (p i).2) := by rfl

@[simp]
theorem coordKronecker_apply {R ι : Type*} [Mul R] {X Y : ι → Type*}
    (S : (∀ i, X i) → R) (T : (∀ i, Y i) → R) (p : ∀ i, X i × Y i) :
    coordKronecker S T p = S (fun i ↦ (p i).1) * T (fun i ↦ (p i).2) := by rfl

/-- The $n$-fold Kronecker tensor power
$T^{\boxtimes n} : (\iota \to (\mathrm{Fin}\ n \to X)) \to R$. -/
def coordKroneckerPow {R ι : Type*} [CommSemiring R] {X : ι → Type*} (n : ℕ)
    (T : (∀ i, X i) → R) (p : ∀ i, Fin n → X i) : R :=
  ∏ q : Fin n, T (fun i ↦ p i q)

theorem coordKroneckerPow_def {R ι : Type*} [CommSemiring R] {X : ι → Type*} (n : ℕ)
    (T : (∀ i, X i) → R) :
    coordKroneckerPow n T = fun p ↦ ∏ q : Fin n, T (fun i ↦ p i q) := by rfl

@[simp]
theorem coordKroneckerPow_apply {R ι : Type*} [CommSemiring R] {X : ι → Type*} (n : ℕ)
    (T : (∀ i, X i) → R) (p : ∀ i, Fin n → X i) :
    coordKroneckerPow n T p = ∏ q : Fin n, T (fun i ↦ p i q) := by rfl

/-- Block support of a coordinate tensor $T$ over partitioned coordinate sets
$\sum_{b \in \kappa(i)} X(i, b)$: the set of block multi-indices $b$ on which $T$ is not
identically zero. -/
def blockSupport {R ι : Type*} [Zero R] {κ : ι → Type*} {X : ∀ i, κ i → Type*}
    (T : (∀ i, Σ b : κ i, X i b) → R) : Set (∀ i, κ i) :=
  {b | ∃ y : ∀ i, X i (b i), T (fun i ↦ ⟨b i, y i⟩) ≠ 0}

theorem blockSupport_def {R ι : Type*} [Zero R] {κ : ι → Type*} {X : ∀ i, κ i → Type*}
    (T : (∀ i, Σ b : κ i, X i b) → R) :
    blockSupport T = {b | ∃ y : ∀ i, X i (b i), T (fun i ↦ ⟨b i, y i⟩) ≠ 0} := by rfl

@[simp, grind =]
theorem mem_blockSupport_iff {R ι : Type*} [Zero R] {κ : ι → Type*} {X : ∀ i, κ i → Type*}
    {T : (∀ i, Σ b : κ i, X i b) → R} {b : ∀ i, κ i} :
    b ∈ blockSupport T ↔ ∃ y : ∀ i, X i (b i), T (fun i ↦ ⟨b i, y i⟩) ≠ 0 := Iff.rfl

/-- Zero-extended restriction of $T$ to a union of blocks $B \subseteq \prod_i \kappa(i)$. -/
noncomputable def coordBlockSubsetRestrict {R ι : Type*} [Zero R] {κ : ι → Type*}
    {X : ∀ i, κ i → Type*} (B : Set (∀ i, κ i))
    (T : (∀ i, Σ b : κ i, X i b) → R) (x : ∀ i, Σ b : κ i, X i b) : R := by
  classical
  exact if (fun i ↦ (x i).1) ∈ B then T x else 0

theorem coordBlockSubsetRestrict_def {R ι : Type*} [Zero R] {κ : ι → Type*}
    {X : ∀ i, κ i → Type*} (B : Set (∀ i, κ i)) (T : (∀ i, Σ b : κ i, X i b) → R) :
    coordBlockSubsetRestrict B T = fun x ↦ by
      classical
      exact if (fun i ↦ (x i).1) ∈ B then T x else 0 := by rfl

@[simp]
theorem coordBlockSubsetRestrict_of_mem {R ι : Type*} [Zero R] {κ : ι → Type*}
    {X : ∀ i, κ i → Type*} {B : Set (∀ i, κ i)} (T : (∀ i, Σ b : κ i, X i b) → R)
    {x : ∀ i, Σ b : κ i, X i b} (hx : (fun i ↦ (x i).1) ∈ B) :
    coordBlockSubsetRestrict B T x = T x := by
  classical
  simp [coordBlockSubsetRestrict, hx]

@[simp]
theorem coordBlockSubsetRestrict_of_notMem {R ι : Type*} [Zero R] {κ : ι → Type*}
    {X : ∀ i, κ i → Type*} {B : Set (∀ i, κ i)} (T : (∀ i, Σ b : κ i, X i b) → R)
    {x : ∀ i, Σ b : κ i, X i b} (hx : (fun i ↦ (x i).1) ∉ B) :
    coordBlockSubsetRestrict B T x = 0 := by
  classical
  simp [coordBlockSubsetRestrict, hx]

/-- Block slice of $T$ fixing slot $h \in \iota$ to block $b_0 \in \kappa(h)$. -/
noncomputable def coordBlockSlice {R ι : Type*} [Zero R] {κ : ι → Type*}
    {X : ∀ i, κ i → Type*} (h : ι) (b₀ : κ h)
    (T : (∀ i, Σ b : κ i, X i b) → R) : (∀ i, Σ b : κ i, X i b) → R :=
  coordBlockSubsetRestrict {b | b h = b₀} T

theorem coordBlockSlice_def {R ι : Type*} [Zero R] {κ : ι → Type*} {X : ∀ i, κ i → Type*}
    (h : ι) (b₀ : κ h) (T : (∀ i, Σ b : κ i, X i b) → R) :
    coordBlockSlice h b₀ T = coordBlockSubsetRestrict {b | b h = b₀} T := by rfl

/-- Predicate asserting that a set of block indices $B \subseteq \prod_i \kappa(i)$ lies inside a
single coordinate block slice $\{b \mid b(h) = b_0\}$. -/
def IsPartialBlockSliceSet {ι : Type*} {κ : ι → Type*} (B : Set (∀ i, κ i)) : Prop :=
  ∃ (h : ι) (b₀ : κ h), B ⊆ {b | b h = b₀}

theorem isPartialBlockSliceSet_def {ι : Type*} {κ : ι → Type*} (B : Set (∀ i, κ i)) :
    IsPartialBlockSliceSet B = (∃ (h : ι) (b₀ : κ h), B ⊆ {b | b h = b₀}) := by rfl

@[simp, grind =]
theorem isPartialBlockSliceSet_iff {ι : Type*} {κ : ι → Type*} {B : Set (∀ i, κ i)} :
    IsPartialBlockSliceSet B ↔ ∃ (h : ι) (b₀ : κ h), ∀ b ∈ B, b h = b₀ := Iff.rfl

/-- Predicate asserting that $b \in \prod_i \kappa(i)$ is a maximal block of `blockSupport T` with
respect to the coordinatewise product order. -/
def IsMaximalBlock {R ι : Type*} [Zero R] {κ : ι → Type*} [∀ i, Preorder (κ i)]
    {X : ∀ i, κ i → Type*} (T : (∀ i, Σ b : κ i, X i b) → R) (b : ∀ i, κ i) : Prop :=
  Maximal (· ∈ blockSupport T) b

theorem isMaximalBlock_def {R ι : Type*} [Zero R] {κ : ι → Type*} [∀ i, Preorder (κ i)]
    {X : ∀ i, κ i → Type*} (T : (∀ i, Σ b : κ i, X i b) → R) (b : ∀ i, κ i) :
    IsMaximalBlock T b = Maximal (· ∈ blockSupport T) b := by rfl

@[simp, grind =]
theorem isMaximalBlock_iff {R ι : Type*} [Zero R] {κ : ι → Type*} [∀ i, Preorder (κ i)]
    {X : ∀ i, κ i → Type*} {T : (∀ i, Σ b : κ i, X i b) → R} {b : ∀ i, κ i} :
    IsMaximalBlock T b ↔ Maximal (· ∈ blockSupport T) b := Iff.rfl

end KroneckerAndBlockSlices

end Papers.arxiv_2105_08394
