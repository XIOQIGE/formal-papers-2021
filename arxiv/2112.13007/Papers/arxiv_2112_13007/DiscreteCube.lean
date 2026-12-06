module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Centered Discrete Cube and Discrete Neumann Laplacian

This module formalizes the lattice domain and discrete Neumann Laplacian of Section 1.2 of Mueller
and Neuman (*The Effective Radius of Self Repelling Elastic Manifolds*, `arXiv:2112.13007`):

1. **Discrete cube $S_N^d = [-N, N]^d \cap \mathbb{Z}^d$**: `cube1D`, `cube`, `CubePoint`, and
   canonical bijections `cube1DEquivFin` and `cubeEquivFinPi` onto `Fin (2 * N + 1)` and
   `Fin d → Fin (2 * N + 1)`.
2. **Vector-valued fields, Dirichlet energy, and discrete Neumann Laplacian**: `FieldSpace`,
   `fieldInner` $(\mathbf{f}, \mathbf{g})$, `AreNeighbors`, `neighborPairs` $\mathcal{N}_{N,d}$,
   `dirichletBilin` $H(\mathbf{f}, \mathbf{g})$, `dirichletEnergy` $H(\mathbf{f})$,
   `neumannLaplacian` $\Delta_{N,d,D}$, and `boundaryExtend` $\mathbf{f}_{\mathrm{ext}}$, together
   with summation by parts $H(\mathbf{f}, \mathbf{g}) = -(\mathbf{f}, \Delta \mathbf{g})$,
   self-adjointness, the boundary-extended neighbor representation, and the coordinate-step
   decomposition of $H(\mathbf{f}, \mathbf{g})$.

## Main declarations

* `Papers.arxiv_2112_13007.cube1D`, `Papers.arxiv_2112_13007.cube`,
  `Papers.arxiv_2112_13007.CubePoint`, `Papers.arxiv_2112_13007.cube1DEquivFin`,
  `Papers.arxiv_2112_13007.cubeEquivFinPi`: centered discrete cube $S_N^d$ and index
  equivalences.
* `Papers.arxiv_2112_13007.FieldSpace`, `Papers.arxiv_2112_13007.fieldInner`,
  `Papers.arxiv_2112_13007.neighborPairs`, `Papers.arxiv_2112_13007.dirichletBilin`,
  `Papers.arxiv_2112_13007.dirichletEnergy`, `Papers.arxiv_2112_13007.neumannLaplacian`,
  `Papers.arxiv_2112_13007.boundaryExtend`,
  `Papers.arxiv_2112_13007.dirichletBilin_eq_neg_fieldInner_neumannLaplacian`,
  `Papers.arxiv_2112_13007.neumannLaplacian_eq_extended_sum`,
  `Papers.arxiv_2112_13007.dirichletBilin_eq_sum_coord_steps`: field inner product,
  Dirichlet energy, discrete Neumann Laplacian, summation by parts, and coordinate-step expansion.

## Source correspondence

* Section 1.2 (Setup, `main.tex` lines 161--203): `cube`, `cube1D`, `CubePoint`, `neighborPairs`,
  `dirichletBilin`, `dirichletEnergy`, `fieldInner`, `neumannLaplacian`, `boundaryExtend`,
  `neumannLaplacian_eq_extended_sum`, `dirichletBilin_eq_neg_fieldInner_neumannLaplacian`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-! ### 1. Discrete Cube $S_N^d = [-N, N]^d \cap \mathbb{Z}^d$ -/

section DiscreteCube

/-- The 1D discrete interval `S_N^1 = {-N, ..., N} ⊆ ℤ`. -/
@[expose] def cube1D (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional unfolding of `cube1D`. -/
theorem cube1D_def (N : ℕ) : cube1D N = Finset.Icc (-(N : ℤ)) (N : ℤ) :=
  rfl

/-- Membership in `cube1D N`. -/
@[simp, grind =]
theorem mem_cube1D_iff (N : ℕ) (n : ℤ) : n ∈ cube1D N ↔ -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) :=
  Finset.mem_Icc

/-- Cardinality of `cube1D N`: `|S_N^1| = 2 N + 1`. -/
@[simp]
theorem card_cube1D (N : ℕ) : (cube1D N).card = 2 * N + 1 := by
  rw [cube1D_def, Int.card_Icc]
  omega

/-- The `d`-dimensional discrete cube `S_N^d = [-N, N]^d ∩ ℤ^d`. -/
@[expose] def cube (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ cube1D N

/-- Definitional unfolding of `cube`. -/
theorem cube_def (d N : ℕ) : cube d N = Fintype.piFinset fun _ ↦ cube1D N :=
  rfl

/-- Membership in `cube d N`. -/
@[simp, grind =]
theorem mem_cube_iff (d N : ℕ) (x : Fin d → ℤ) :
    x ∈ cube d N ↔ ∀ i : Fin d, -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ) := by
  simp [cube_def]

/-- Cardinality of `cube d N`: `|S_N^d| = (2 N + 1)^d`. -/
@[simp]
theorem card_cube (d N : ℕ) : (cube d N).card = (2 * N + 1) ^ d := by
  rw [cube_def, Fintype.card_piFinset]
  simp

/-- A lattice site `x ∈ S_N^d`. -/
abbrev CubePoint (d N : ℕ) : Type :=
  {x : Fin d → ℤ // x ∈ cube d N}

/-- Cardinality of `CubePoint d N`. -/
theorem card_cubePoint (d N : ℕ) : Fintype.card (CubePoint d N) = (2 * N + 1) ^ d := by
  rw [Fintype.card_coe, card_cube]

/-- The origin `0 = (0, ..., 0) ∈ S_N^d`. -/
@[expose] def CubePoint.zero (d N : ℕ) : CubePoint d N :=
  ⟨fun _ ↦ 0, (mem_cube_iff d N _).mpr fun _ ↦ ⟨by omega, by omega⟩⟩

/-- Definitional unfolding of `CubePoint.zero`. -/
theorem CubePoint.zero_def (d N : ℕ) :
    CubePoint.zero d N =
      ⟨fun _ ↦ 0, (mem_cube_iff d N _).mpr fun _ ↦ ⟨by omega, by omega⟩⟩ :=
  rfl

/-- Coordinate value of `CubePoint.zero`. -/
@[simp, grind =]
theorem CubePoint.zero_val (d N : ℕ) (i : Fin d) : (CubePoint.zero d N).1 i = 0 :=
  rfl

instance (d N : ℕ) : Inhabited (CubePoint d N) :=
  ⟨CubePoint.zero d N⟩

/-- Project a lattice site `x ∈ S_N^d` onto its `i`-th coordinate in `S_N^1`. -/
@[expose] def CubePoint.coord {d N : ℕ} (x : CubePoint d N) (i : Fin d) : {n : ℤ // n ∈ cube1D N} :=
  ⟨x.1 i, (mem_cube1D_iff N (x.1 i)).mpr ((mem_cube_iff d N x.1).mp x.2 i)⟩

/-- Definitional unfolding of `CubePoint.coord`. -/
theorem CubePoint.coord_def {d N : ℕ} (x : CubePoint d N) (i : Fin d) :
    x.coord i = ⟨x.1 i, (mem_cube1D_iff N (x.1 i)).mpr ((mem_cube_iff d N x.1).mp x.2 i)⟩ :=
  rfl

/-- Value of `CubePoint.coord`. -/
@[simp, grind =]
theorem CubePoint.coord_val {d N : ℕ} (x : CubePoint d N) (i : Fin d) : (x.coord i).1 = x.1 i :=
  rfl

/-- Canonical bijection between `S_N^1 = {-N, ..., N}` and `Fin (2 * N + 1)` via `n ↦ n + N`. -/
@[expose] def cube1DEquivFin (N : ℕ) : {n : ℤ // n ∈ cube1D N} ≃ Fin (2 * N + 1) where
  toFun n :=
    ⟨(n.1 + (N : ℤ)).toNat, by
      obtain ⟨hn1, hn2⟩ := (mem_cube1D_iff N n.1).mp n.2
      omega⟩
  invFun j :=
    ⟨(j.1 : ℤ) - (N : ℤ), (mem_cube1D_iff N _).mpr ⟨by omega, by omega⟩⟩
  left_inv n := by
    ext
    obtain ⟨hn1, hn2⟩ := (mem_cube1D_iff N n.1).mp n.2
    simp only
    omega
  right_inv j := by
    ext
    simp only
    omega

/-- Forward formula for `cube1DEquivFin`. -/
@[simp, grind =]
theorem cube1DEquivFin_apply_val (N : ℕ) (n : {n : ℤ // n ∈ cube1D N}) :
    (cube1DEquivFin N n).1 = (n.1 + (N : ℤ)).toNat :=
  rfl

/-- Inverse formula for `cube1DEquivFin`. -/
@[simp, grind =]
theorem cube1DEquivFin_symm_apply_val (N : ℕ) (j : Fin (2 * N + 1)) :
    ((cube1DEquivFin N).symm j).1 = (j.1 : ℤ) - (N : ℤ) :=
  rfl

/-- Canonical bijection between `S_N^d` and `Fin d → Fin (2 * N + 1)`. -/
@[expose] def cubeEquivFinPi (d N : ℕ) : CubePoint d N ≃ (Fin d → Fin (2 * N + 1)) where
  toFun x i := cube1DEquivFin N (x.coord i)
  invFun p :=
    ⟨fun i ↦ ((cube1DEquivFin N).symm (p i)).1,
      (mem_cube_iff d N _).mpr fun i ↦ (mem_cube1D_iff N _).mp ((cube1DEquivFin N).symm (p i)).2⟩
  left_inv x := by
    ext i
    simp
  right_inv p := by
    ext i
    simp

/-- Forward formula for `cubeEquivFinPi`. -/
@[simp, grind =]
theorem cubeEquivFinPi_apply (d N : ℕ) (x : CubePoint d N) (i : Fin d) :
    cubeEquivFinPi d N x i = cube1DEquivFin N (x.coord i) :=
  rfl

/-- Inverse formula for `cubeEquivFinPi`. -/
@[simp, grind =]
theorem cubeEquivFinPi_symm_apply (d N : ℕ) (p : Fin d → Fin (2 * N + 1)) (i : Fin d) :
    ((cubeEquivFinPi d N).symm p).1 i = ((cube1DEquivFin N).symm (p i)).1 :=
  rfl

end DiscreteCube

/-! ### 2. Field Space, Inner Product, Dirichlet Energy, and Neumann Laplacian -/

section FieldAndLaplacian

/-- The space of `ℝ^D`-valued fields `f : S_N^d → ℝ^D` with the Euclidean norm/inner product on
`ℝ^D`. -/
abbrev FieldSpace (d D N : ℕ) : Type :=
  CubePoint d N → EuclideanSpace ℝ (Fin D)

/-- The `L²(S_N^d; ℝ^D)` inner product `(f, g) = ∑_{x ∈ S_N^d} f(x) · g(x)`. -/
@[expose] def fieldInner {d D N : ℕ} (f g : FieldSpace d D N) : ℝ :=
  ∑ x : CubePoint d N, @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x) (g x)

/-- Definitional unfolding of `fieldInner`. -/
theorem fieldInner_def {d D N : ℕ} (f g : FieldSpace d D N) :
    fieldInner f g = ∑ x : CubePoint d N, @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x) (g x) :=
  rfl

/-- Symmetry of `fieldInner`. -/
theorem fieldInner_comm {d D N : ℕ} (f g : FieldSpace d D N) :
    fieldInner f g = fieldInner g f := by
  simp only [fieldInner_def]
  exact Finset.sum_congr rfl fun x _ ↦ (real_inner_comm (f x) (g x)).symm

/-- Nonnegativity of `fieldInner f f`. -/
theorem fieldInner_self_nonneg {d D N : ℕ} (f : FieldSpace d D N) :
    0 ≤ fieldInner f f :=
  Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

/-- Nearest-neighbor relation `x ~ y` on `S_N^d`. -/
@[expose] def AreNeighbors {d N : ℕ} (x y : CubePoint d N) : Prop :=
  ∃ i : Fin d, (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j

/-- Definitional unfolding of `AreNeighbors`. -/
theorem areNeighbors_def {d N : ℕ} (x y : CubePoint d N) :
    AreNeighbors x y ↔
      ∃ i : Fin d, (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j :=
  Iff.rfl

instance instDecidableRelAreNeighbors {d N : ℕ} : DecidableRel (@AreNeighbors d N) :=
  fun x y ↦ decidable_of_iff
    (∃ i : Fin d, (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j)
    (areNeighbors_def x y).symm

/-- Symmetry of `AreNeighbors`. -/
theorem areNeighbors_comm {d N : ℕ} (x y : CubePoint d N) :
    AreNeighbors x y ↔ AreNeighbors y x := by
  simp only [areNeighbors_def]
  constructor <;> rintro ⟨i, hi, hj⟩ <;> exact ⟨i, hi.symm, fun j hji ↦ (hj j hji).symm⟩

/-- Irreflexivity of `AreNeighbors`. -/
theorem areNeighbors_irrefl {d N : ℕ} (x : CubePoint d N) : ¬ AreNeighbors x x := by
  rintro ⟨i, hi | hi, _⟩ <;> omega

/-- Nearest-neighbor predicate lifted to unordered pairs `Sym2 (CubePoint d N)`. -/
@[expose] def AreNeighborsSym2 {d N : ℕ} (e : Sym2 (CubePoint d N)) : Prop :=
  Sym2.lift ⟨@AreNeighbors d N, fun x y ↦ propext (areNeighbors_comm x y)⟩ e

/-- Definitional unfolding of `AreNeighborsSym2`. -/
theorem areNeighborsSym2_def {d N : ℕ} (e : Sym2 (CubePoint d N)) :
    AreNeighborsSym2 e =
      Sym2.lift ⟨@AreNeighbors d N, fun x y ↦ propext (areNeighbors_comm x y)⟩ e :=
  rfl

/-- Evaluation of `AreNeighborsSym2` on `s(x, y)`. -/
@[simp, grind =]
theorem areNeighborsSym2_mk {d N : ℕ} (x y : CubePoint d N) :
    AreNeighborsSym2 s(x, y) ↔ AreNeighbors x y :=
  Iff.rfl

instance instDecidablePredAreNeighborsSym2 {d N : ℕ} :
    DecidablePred (@AreNeighborsSym2 d N) :=
  fun e ↦ Quot.recOnSubsingleton e (motive := fun e ↦ Decidable (AreNeighborsSym2 e)) fun p ↦
    instDecidableRelAreNeighbors p.1 p.2

/-- The finite set `𝒩_{N,d}` of unordered nearest-neighbor pairs in `S_N^d`. -/
@[expose] def neighborPairs (d N : ℕ) : Finset (Sym2 (CubePoint d N)) :=
  Finset.univ.filter (@AreNeighborsSym2 d N)

/-- Definitional unfolding of `neighborPairs`. -/
theorem neighborPairs_def (d N : ℕ) :
    neighborPairs d N = Finset.univ.filter (@AreNeighborsSym2 d N) :=
  rfl

/-- Membership of `s(x, y)` in `neighborPairs d N`. -/
@[simp, grind =]
theorem mem_neighborPairs_iff {d N : ℕ} (x y : CubePoint d N) :
    s(x, y) ∈ neighborPairs d N ↔ AreNeighbors x y := by
  simp [neighborPairs_def]

/-- The Dirichlet bilinear form `H(f, g) = ∑_{{x, y} ∈ 𝒩_{N,d}} (f(x) - f(y)) · (g(x) - g(y))`. -/
@[expose] def dirichletBilin {d D N : ℕ} (f g : FieldSpace d D N) : ℝ :=
  ∑ e ∈ neighborPairs d N,
    Sym2.lift ⟨fun x y ↦ @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x - f y) (g x - g y),
      fun x y ↦ by
        dsimp only
        rw [← neg_sub (f x) (f y), ← neg_sub (g x) (g y), inner_neg_neg]⟩ e

/-- Definitional unfolding of `dirichletBilin`. -/
theorem dirichletBilin_def {d D N : ℕ} (f g : FieldSpace d D N) :
    dirichletBilin f g =
      ∑ e ∈ neighborPairs d N,
        Sym2.lift ⟨fun x y ↦ @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x - f y) (g x - g y),
          fun x y ↦ by
            dsimp only
            rw [← neg_sub (f x) (f y), ← neg_sub (g x) (g y), inner_neg_neg]⟩ e :=
  rfl

private lemma sum_sym2_fiber {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset (Sym2 α)) (hnd : ∀ x : α, s(x, x) ∉ s) (ψ : Sym2 α → ℝ) :
    (∑ p : α × α, if s(p.1, p.2) ∈ s then ψ s(p.1, p.2) else 0) = 2 * ∑ e ∈ s, ψ e := by
  have hpart :
      (∑ p : α × α, if s(p.1, p.2) ∈ s then ψ s(p.1, p.2) else 0) =
        ∑ e ∈ s, ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ s(p.1, p.2) = e), ψ e := by
    rw [← Finset.sum_filter]
    have hdisj :
        (s : Set (Sym2 α)).PairwiseDisjoint
          (fun e ↦ Finset.univ.filter (fun p : α × α ↦ s(p.1, p.2) = e)) := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
      rw [Finset.mem_filter] at hp1 hp2
      exact hp1.2.symm.trans hp2.2
    have hunion :
        Finset.univ.filter (fun p : α × α ↦ s(p.1, p.2) ∈ s) =
          s.biUnion (fun e ↦ Finset.univ.filter (fun p : α × α ↦ s(p.1, p.2) = e)) := by
      ext p
      simp
    rw [hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by
      rintro rfl
      exact hnd x he
    have hfib :
        Finset.univ.filter (fun p : α × α ↦ s(p.1, p.2) = s(x, y)) =
          ({(x, y), (y, x)} : Finset _) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hp_ne : (x, y) ≠ (y, x) := fun h ↦ hxy (Prod.mk.inj h).1
    rw [hfib, Finset.sum_pair hp_ne, ← two_mul]

/-- Twice `dirichletBilin f g` equals the sum over all ordered nearest-neighbor pairs `(x, y)`. -/
theorem two_mul_dirichletBilin_eq_sum_neighbors {d D N : ℕ} (f g : FieldSpace d D N) :
    2 * dirichletBilin f g =
      ∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x - f y) (g x - g y) := by
  let φ : CubePoint d N → CubePoint d N → ℝ :=
    fun x y ↦ @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x - f y) (g x - g y)
  have hsym : ∀ x y, φ x y = φ y x := fun x y ↦ by
    dsimp [φ]
    rw [← neg_sub (f x) (f y), ← neg_sub (g x) (g y), inner_neg_neg]
  have hnd : ∀ x : CubePoint d N, s(x, x) ∉ neighborPairs d N :=
    fun x hx ↦ areNeighbors_irrefl x ((mem_neighborPairs_iff x x).mp hx)
  have hsum := sum_sym2_fiber (neighborPairs d N) hnd (Sym2.lift ⟨φ, hsym⟩)
  rw [← dirichletBilin_def] at hsum
  rw [← hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun y _ ↦ ?_
  · ext y
    simp
  · rfl

/-- The Dirichlet energy `H(f) = H(f, f)`. -/
@[expose] def dirichletEnergy {d D N : ℕ} (f : FieldSpace d D N) : ℝ :=
  dirichletBilin f f

/-- Definitional unfolding of `dirichletEnergy`. -/
theorem dirichletEnergy_def {d D N : ℕ} (f : FieldSpace d D N) :
    dirichletEnergy f = dirichletBilin f f :=
  rfl

/-- Nonnegativity of `dirichletEnergy f`. -/
theorem dirichletEnergy_nonneg {d D N : ℕ} (f : FieldSpace d D N) :
    0 ≤ dirichletEnergy f := by
  have h2 : 0 ≤ 2 * dirichletEnergy f := by
    rw [dirichletEnergy_def, two_mul_dirichletBilin_eq_sum_neighbors]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
  linarith

/-- The discrete Neumann Laplacian `Δ = Δ_{N,d,D}` on `S_N^d`:
`(Δ g)(x) = ∑_{y ∈ S_N^d, y ~ x} (g(y) - g(x))`. -/
@[expose] def neumannLaplacian {d D N : ℕ} (g : FieldSpace d D N) (x : CubePoint d N) :
    EuclideanSpace ℝ (Fin D) :=
  ∑ y ∈ Finset.univ.filter (AreNeighbors x), (g y - g x)

/-- Definitional unfolding of `neumannLaplacian`. -/
theorem neumannLaplacian_def {d D N : ℕ} (g : FieldSpace d D N) :
    neumannLaplacian g = fun x ↦ ∑ y ∈ Finset.univ.filter (AreNeighbors x), (g y - g x) :=
  rfl

/-- Pointwise evaluation of `neumannLaplacian`. -/
@[simp, grind =]
theorem neumannLaplacian_apply {d D N : ℕ} (g : FieldSpace d D N) (x : CubePoint d N) :
    neumannLaplacian g x = ∑ y ∈ Finset.univ.filter (AreNeighbors x), (g y - g x) :=
  rfl

/-- Boundary-extended field on `ℤ^d` (reflecting across faces of `S_N^d`, i.e.,
`g_ext(x ± e_i) = g(x)` when `x ± e_i ∉ S_N^d`), matching Section 1.2 of the paper. -/
@[expose] def boundaryExtend {d D N : ℕ} (g : FieldSpace d D N) (z : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin D) :=
  if hz : z ∈ cube d N then g ⟨z, hz⟩
  else if hnbr : ∃ x : CubePoint d N,
      ∃ i : Fin d, (x.1 i + 1 = z i ∨ z i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = z j then
    g hnbr.choose
  else 0

/-- Definitional unfolding of `boundaryExtend`. -/
theorem boundaryExtend_def {d D N : ℕ} (g : FieldSpace d D N) (z : Fin d → ℤ) :
    boundaryExtend g z =
      if hz : z ∈ cube d N then g ⟨z, hz⟩
      else if hnbr : ∃ x : CubePoint d N,
          ∃ i : Fin d, (x.1 i + 1 = z i ∨ z i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = z j then
        g hnbr.choose
      else 0 :=
  rfl

/-- On `S_N^d`, `boundaryExtend g` agrees with `g`. -/
@[simp]
theorem boundaryExtend_of_mem {d D N : ℕ} (g : FieldSpace d D N) (x : CubePoint d N) :
    boundaryExtend g x.1 = g x := by
  rw [boundaryExtend_def, dite_eq_left x.2]

private lemma boundaryExtend_step_eq_self {d D N : ℕ} (g : FieldSpace d D N)
    (x : CubePoint d N) (i : Fin d) (δ : ℤ) (hδ : δ = 1 ∨ δ = -1)
    (hout : Function.update x.1 i (x.1 i + δ) ∉ cube d N) :
    boundaryExtend g (Function.update x.1 i (x.1 i + δ)) = g x := by
  let z := Function.update x.1 i (x.1 i + δ)
  have hex : ∃ x' : CubePoint d N,
      ∃ i' : Fin d, (x'.1 i' + 1 = z i' ∨ z i' + 1 = x'.1 i') ∧
        ∀ j : Fin d, j ≠ i' → x'.1 j = z j := by
    refine ⟨x, i, ?_, fun j hji ↦ by simp [z, hji]⟩
    rcases hδ with rfl | rfl
    · left; simp [z]
    · right; simp [z]
  rw [boundaryExtend_def]
  change (if hz : z ∈ cube d N then g ⟨z, hz⟩
    else if hnbr : ∃ x' : CubePoint d N,
        ∃ i' : Fin d, (x'.1 i' + 1 = z i' ∨ z i' + 1 = x'.1 i') ∧
          ∀ j : Fin d, j ≠ i' → x'.1 j = z j then
      g hnbr.choose
    else 0) = g x
  rw [dite_eq_right (fun hz ↦ absurd hz hout), dite_eq_left hex]
  congr 1
  obtain ⟨i', hi', hj'⟩ := hex.choose_spec
  have hi_eq : i' = i := by
    by_contra hne
    have h1 : hex.choose.1 i = z i := hj' i (Ne.symm hne)
    exfalso
    apply hout
    rw [mem_cube_iff]
    intro k
    by_cases hki : k = i
    · subst hki
      have hc := (mem_cube_iff d N hex.choose.1).mp hex.choose.2 k
      change -(N : ℤ) ≤ z k ∧ z k ≤ (N : ℤ)
      rw [← h1]
      exact hc
    · have hx_b := (mem_cube_iff d N x.1).mp x.2 k
      change -(N : ℤ) ≤ z k ∧ z k ≤ (N : ℤ)
      simpa [z, hki] using hx_b
  subst hi_eq
  ext j
  by_cases hji : j = i'
  · subst hji
    have hz : z j = x.1 j + δ := by simp [z]
    obtain ⟨hx1, hx2⟩ := (mem_cube_iff d N x.1).mp x.2 j
    obtain ⟨hc1, hc2⟩ := (mem_cube_iff d N hex.choose.1).mp hex.choose.2 j
    have hout_j : ¬ (-(N : ℤ) ≤ x.1 j + δ ∧ x.1 j + δ ≤ (N : ℤ)) := by
      intro hok
      apply hout
      rw [mem_cube_iff]
      intro k
      by_cases hkj : k = j
      · subst hkj; simpa [z] using hok
      · simpa [z, hkj] using (mem_cube_iff d N x.1).mp x.2 k
    rcases hi' with h | h <;> rcases hδ with rfl | rfl <;> omega
  · exact (hj' j hji).trans (by simp [z, hji])

/-- Neighbor-sum representation of `neumannLaplacian` via `boundaryExtend`, corresponding to
equation `(1.2)` of the paper (`(Δ g)(x) = (∑_{y ~ x} g_ext(y)) - 2d · g(x)`). -/
theorem neumannLaplacian_eq_extended_sum {d D N : ℕ} (g : FieldSpace d D N) (x : CubePoint d N) :
    neumannLaplacian g x =
      (∑ i : Fin d,
        (boundaryExtend g (Function.update x.1 i (x.1 i + 1)) +
          boundaryExtend g (Function.update x.1 i (x.1 i - 1)))) -
        (2 * d : ℝ) • g x := by
  have hx_b := (mem_cube_iff d N x.1).mp x.2
  have hsplit :
      (∑ i : Fin d,
        (boundaryExtend g (Function.update x.1 i (x.1 i + 1)) +
          boundaryExtend g (Function.update x.1 i (x.1 i - 1)))) - (2 * d : ℝ) • g x =
      ∑ i : Fin d,
        ((boundaryExtend g (Function.update x.1 i (x.1 i + 1)) - g x) +
          (boundaryExtend g (Function.update x.1 i (x.1 i - 1)) - g x)) := by
    have h2d : (2 * d : ℝ) • g x = (d : ℝ) • g x + (d : ℝ) • g x := by
      rw [← add_smul]
      congr 1
      ring
    rw [h2d]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    module
  rw [hsplit, neumannLaplacian_apply]
  have hfiber :
      Finset.univ.filter (AreNeighbors x) =
        Finset.univ.biUnion fun i : Fin d ↦
          Finset.univ.filter (fun y : CubePoint d N ↦
            (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j) := by
    ext y
    simp [areNeighbors_def]
  have hdisj :
      ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
        (fun i : Fin d ↦ Finset.univ.filter (fun y : CubePoint d N ↦
          (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j)) := by
    intro i _ i' _ hii'
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    rw [Finset.mem_filter] at hy1 hy2
    have h1 := hy1.2.2 i' hii'.symm
    rcases hy2.2.1 with h | h <;> omega
  rw [hfiber, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hup_mem : Function.update x.1 i (x.1 i + 1) ∈ cube d N ↔ x.1 i < (N : ℤ) := by
    rw [mem_cube_iff]
    constructor
    · intro h; have := h i; simp at this; omega
    · intro h j
      by_cases hji : j = i
      · subst hji; simp; obtain ⟨h1, h2⟩ := hx_b j; omega
      · simp [hji, hx_b j]
  have hdn_mem : Function.update x.1 i (x.1 i - 1) ∈ cube d N ↔ -(N : ℤ) < x.1 i := by
    rw [mem_cube_iff]
    constructor
    · intro h; have := h i; simp at this; omega
    · intro h j
      by_cases hji : j = i
      · subst hji; simp; obtain ⟨h1, h2⟩ := hx_b j; omega
      · simp [hji, hx_b j]
  let S_i := Finset.univ.filter (fun y : CubePoint d N ↦
    (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j)
  by_cases hup : x.1 i < (N : ℤ) <;> by_cases hdn : -(N : ℤ) < x.1 i
  · let y_up : CubePoint d N := ⟨Function.update x.1 i (x.1 i + 1), hup_mem.mpr hup⟩
    let y_dn : CubePoint d N := ⟨Function.update x.1 i (x.1 i - 1), hdn_mem.mpr hdn⟩
    have hS : S_i = {y_up, y_dn} := by
      ext y
      simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, funext_iff]
      constructor
      · rintro ⟨hi | hi, hj⟩
        · left; intro j; by_cases hji : j = i
          · subst hji; simp [y_up]; omega
          · simp [y_up, hji, (hj j hji).symm]
        · right; intro j; by_cases hji : j = i
          · subst hji; simp [y_dn]; omega
          · simp [y_dn, hji, (hj j hji).symm]
      · rintro (hy | hy)
        · refine ⟨Or.inl ?_, fun j hji ↦ ?_⟩
          · have := hy i; simp [y_up] at this; omega
          · have := hy j; simp [y_up, hji] at this; exact this.symm
        · refine ⟨Or.inr ?_, fun j hji ↦ ?_⟩
          · have := hy i; simp [y_dn] at this; omega
          · have := hy j; simp [y_dn, hji] at this; exact this.symm
    have hne : y_up ≠ y_dn := by
      intro h
      have := congrFun (congrArg Subtype.val h) i
      simp [y_up, y_dn] at this
      omega
    have h1 : boundaryExtend g (Function.update x.1 i (x.1 i + 1)) = g y_up :=
      boundaryExtend_of_mem g y_up
    have h2 : boundaryExtend g (Function.update x.1 i (x.1 i - 1)) = g y_dn :=
      boundaryExtend_of_mem g y_dn
    change ∑ y ∈ S_i, (g y - g x) = _
    rw [hS, Finset.sum_pair hne, h1, h2]
  · let y_up : CubePoint d N := ⟨Function.update x.1 i (x.1 i + 1), hup_mem.mpr hup⟩
    have hS : S_i = {y_up} := by
      ext y
      simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Subtype.ext_iff, funext_iff]
      constructor
      · rintro ⟨hi | hi, hj⟩
        · intro j; by_cases hji : j = i
          · subst hji; simp [y_up]; omega
          · simp [y_up, hji, (hj j hji).symm]
        · exfalso; obtain ⟨hy1, hy2⟩ := (mem_cube_iff d N y.1).mp y.2 i; omega
      · intro hy
        refine ⟨Or.inl ?_, fun j hji ↦ ?_⟩
        · have := hy i; simp [y_up] at this; omega
        · have := hy j; simp [y_up, hji] at this; exact this.symm
    have h1 : boundaryExtend g (Function.update x.1 i (x.1 i + 1)) = g y_up :=
      boundaryExtend_of_mem g y_up
    have h2 : boundaryExtend g (Function.update x.1 i (x.1 i - 1)) = g x := by
      have hout : Function.update x.1 i (x.1 i + (-1)) ∉ cube d N := by
        rw [show x.1 i + (-1) = x.1 i - 1 by ring, hdn_mem]; exact hdn
      simpa [sub_eq_add_neg] using
        boundaryExtend_step_eq_self g x i (-1) (Or.inr rfl) hout
    change ∑ y ∈ S_i, (g y - g x) = _
    rw [hS, Finset.sum_singleton, h1, h2, sub_self, add_zero]
  · let y_dn : CubePoint d N := ⟨Function.update x.1 i (x.1 i - 1), hdn_mem.mpr hdn⟩
    have hS : S_i = {y_dn} := by
      ext y
      simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Subtype.ext_iff, funext_iff]
      constructor
      · rintro ⟨hi | hi, hj⟩
        · exfalso; obtain ⟨hy1, hy2⟩ := (mem_cube_iff d N y.1).mp y.2 i; omega
        · intro j; by_cases hji : j = i
          · subst hji; simp [y_dn]; omega
          · simp [y_dn, hji, (hj j hji).symm]
      · intro hy
        refine ⟨Or.inr ?_, fun j hji ↦ ?_⟩
        · have := hy i; simp [y_dn] at this; omega
        · have := hy j; simp [y_dn, hji] at this; exact this.symm
    have h1 : boundaryExtend g (Function.update x.1 i (x.1 i + 1)) = g x :=
      boundaryExtend_step_eq_self g x i 1 (Or.inl rfl) (mt hup_mem.mp hup)
    have h2 : boundaryExtend g (Function.update x.1 i (x.1 i - 1)) = g y_dn :=
      boundaryExtend_of_mem g y_dn
    change ∑ y ∈ S_i, (g y - g x) = _
    rw [hS, Finset.sum_singleton, h1, h2, sub_self, zero_add]
  · have hS : S_i = ∅ := by
      ext y
      simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hi | hi, _⟩ <;> obtain ⟨hy1, hy2⟩ := (mem_cube_iff d N y.1).mp y.2 i <;> omega
    have h1 : boundaryExtend g (Function.update x.1 i (x.1 i + 1)) = g x :=
      boundaryExtend_step_eq_self g x i 1 (Or.inl rfl) (mt hup_mem.mp hup)
    have h2 : boundaryExtend g (Function.update x.1 i (x.1 i - 1)) = g x := by
      have hout : Function.update x.1 i (x.1 i + (-1)) ∉ cube d N := by
        rw [show x.1 i + (-1) = x.1 i - 1 by ring, hdn_mem]; exact hdn
      simpa [sub_eq_add_neg] using
        boundaryExtend_step_eq_self g x i (-1) (Or.inr rfl) hout
    change ∑ y ∈ S_i, (g y - g x) = _
    rw [hS, Finset.sum_empty, h1, h2, sub_self, add_zero]

/-- **Discrete summation by parts**: `H(f, g) = -(f, Δ g)`. -/
theorem dirichletBilin_eq_neg_fieldInner_neumannLaplacian {d D N : ℕ}
    (f g : FieldSpace d D N) :
    dirichletBilin f g = -fieldInner f (neumannLaplacian g) := by
  have h2 := two_mul_dirichletBilin_eq_sum_neighbors f g
  have hswap :
      (∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f y) (g x - g y)) =
      -(∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x) (g x - g y)) := by
    have h1 :
        (∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f y) (g x - g y)) =
        ∑ p : CubePoint d N × CubePoint d N,
          if AreNeighbors p.1 p.2 then @inner ℝ _ _ (f p.2) (g p.1 - g p.2) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
    have h2' :
        (∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x) (g x - g y)) =
        ∑ p : CubePoint d N × CubePoint d N,
          if AreNeighbors p.1 p.2 then @inner ℝ _ _ (f p.1) (g p.1 - g p.2) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
    rw [h1, h2', ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p _ ↦ ⟨(p.2, p.1), Finset.mem_univ _, rfl⟩) fun p _ ↦ ?_
    simp only [areNeighbors_comm p.1 p.2]
    split_ifs
    · rw [← inner_neg_right, neg_sub]
    · simp
  have hexp :
      (∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x - f y) (g x - g y)) =
      (∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x) (g x - g y)) -
      (∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f y) (g x - g y)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ inner_sub_left (f x) (f y) (g x - g y)
  have hlap :
      fieldInner f (neumannLaplacian g) =
        -(∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x),
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x) (g x - g y)) := by
    rw [fieldInner_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [neumannLaplacian_apply, inner_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← inner_neg_right, neg_sub]
  linarith

/-- Self-adjointness of `neumannLaplacian`: `(f, Δ g) = (Δ f, g)`. -/
theorem fieldInner_neumannLaplacian_comm {d D N : ℕ} (f g : FieldSpace d D N) :
    fieldInner f (neumannLaplacian g) = fieldInner (neumannLaplacian f) g := by
  have h1 := dirichletBilin_eq_neg_fieldInner_neumannLaplacian f g
  have h2 := dirichletBilin_eq_neg_fieldInner_neumannLaplacian g f
  have hsym : dirichletBilin f g = dirichletBilin g f := by
    simp only [dirichletBilin_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk]
      exact (real_inner_comm (f x - f y) (g x - g y)).symm
  rw [fieldInner_comm (neumannLaplacian f) g]
  linarith

private lemma update_add_one_mem_cube {d N : ℕ} (x : CubePoint d N) (i : Fin d)
    (hup : x.1 i < (N : ℤ)) :
    Function.update x.1 i (x.1 i + 1) ∈ cube d N := by
  rw [mem_cube_iff]
  intro j
  by_cases hji : j = i
  · subst hji; simp; obtain ⟨h1, h2⟩ := (mem_cube_iff d N x.1).mp x.2 j; omega
  · simp [hji, (mem_cube_iff d N x.1).mp x.2 j]

private lemma update_sub_one_mem_cube {d N : ℕ} (x : CubePoint d N) (i : Fin d)
    (hdn : -(N : ℤ) < x.1 i) :
    Function.update x.1 i (x.1 i - 1) ∈ cube d N := by
  rw [mem_cube_iff]
  intro j
  by_cases hji : j = i
  · subst hji; simp; obtain ⟨h1, h2⟩ := (mem_cube_iff d N x.1).mp x.2 j; omega
  · simp [hji, (mem_cube_iff d N x.1).mp x.2 j]

/-- Coordinate-step decomposition of `dirichletBilin`: summing over unordered neighbor pairs equals
summing over coordinate directions `i : Fin d` and forward steps in `Fin (2 * N)`. -/
theorem dirichletBilin_eq_sum_coord_steps {d D N : ℕ} (f g : FieldSpace d D N) :
    dirichletBilin f g =
      ∑ i : Fin d, ∑ p : Fin d → Fin (2 * N + 1),
        if h : (p i).1 < 2 * N then
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (f ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩)) -
              f ((cubeEquivFinPi d N).symm p))
            (g ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩)) -
              g ((cubeEquivFinPi d N).symm p))
        else 0 := by
  let ψ : CubePoint d N → CubePoint d N → ℝ :=
    fun x y ↦ @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (f x - f y) (g x - g y)
  have hsym : ∀ x y, ψ x y = ψ y x := fun x y ↦ by
    dsimp [ψ]
    rw [← neg_sub (f x) (f y), ← neg_sub (g x) (g y), inner_neg_neg]
  have h2 := two_mul_dirichletBilin_eq_sum_neighbors f g
  have h1 :
      (∑ x : CubePoint d N, ∑ y ∈ Finset.univ.filter (AreNeighbors x), ψ x y) =
      ∑ x : CubePoint d N, ∑ i : Fin d,
        ((if hup : x.1 i < (N : ℤ) then
            ψ x ⟨Function.update x.1 i (x.1 i + 1), update_add_one_mem_cube x i hup⟩
          else 0) +
         (if hdn : -(N : ℤ) < x.1 i then
            ψ x ⟨Function.update x.1 i (x.1 i - 1), update_sub_one_mem_cube x i hdn⟩
          else 0)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfiber :
        Finset.univ.filter (AreNeighbors x) =
          Finset.univ.biUnion fun i : Fin d ↦
            Finset.univ.filter (fun y : CubePoint d N ↦
              (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j) := by
      ext y; simp [areNeighbors_def]
    have hdisj :
        ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
          (fun i : Fin d ↦ Finset.univ.filter (fun y : CubePoint d N ↦
            (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j)) := by
      intro i _ i' _ hii'
      refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      rw [Finset.mem_filter] at hy1 hy2
      have h1 := hy1.2.2 i' hii'.symm
      rcases hy2.2.1 with h | h <;> omega
    rw [hfiber, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hx1, hx2⟩ := (mem_cube_iff d N x.1).mp x.2 i
    by_cases hup : x.1 i < (N : ℤ) <;> by_cases hdn : -(N : ℤ) < x.1 i
    · let y1 : CubePoint d N :=
        ⟨Function.update x.1 i (x.1 i + 1), update_add_one_mem_cube x i hup⟩
      let y2 : CubePoint d N :=
        ⟨Function.update x.1 i (x.1 i - 1), update_sub_one_mem_cube x i hdn⟩
      have hS :
          Finset.univ.filter (fun y : CubePoint d N ↦
            (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j) =
          {y1, y2} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff, funext_iff]
        constructor
        · rintro ⟨hi | hi, hj⟩
          · left; intro j; by_cases hji : j = i
            · subst hji; simp [y1]; omega
            · simp [y1, hji, (hj j hji).symm]
          · right; intro j; by_cases hji : j = i
            · subst hji; simp [y2]; omega
            · simp [y2, hji, (hj j hji).symm]
        · rintro (hy | hy)
          · refine ⟨Or.inl ?_, fun j hji ↦ ?_⟩
            · have := hy i; simp [y1] at this; omega
            · have := hy j; simp [y1, hji] at this; exact this.symm
          · refine ⟨Or.inr ?_, fun j hji ↦ ?_⟩
            · have := hy i; simp [y2] at this; omega
            · have := hy j; simp [y2, hji] at this; exact this.symm
      have hne : y1 ≠ y2 := by
        intro h; have := congrFun (congrArg Subtype.val h) i; simp [y1, y2] at this; omega
      rw [hS, Finset.sum_pair hne, dite_eq_left hup, dite_eq_left hdn]
    · let y1 : CubePoint d N :=
        ⟨Function.update x.1 i (x.1 i + 1), update_add_one_mem_cube x i hup⟩
      have hS :
          Finset.univ.filter (fun y : CubePoint d N ↦
            (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j) =
          {y1} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Subtype.ext_iff, funext_iff]
        constructor
        · rintro ⟨hi | hi, hj⟩
          · intro j; by_cases hji : j = i
            · subst hji; simp [y1]; omega
            · simp [y1, hji, (hj j hji).symm]
          · exfalso; obtain ⟨hy1, hy2⟩ := (mem_cube_iff d N y.1).mp y.2 i; omega
        · intro hy; refine ⟨Or.inl ?_, fun j hji ↦ ?_⟩
          · have := hy i; simp [y1] at this; omega
          · have := hy j; simp [y1, hji] at this; exact this.symm
      rw [hS, Finset.sum_singleton, dite_eq_left hup, dite_eq_right hdn, add_zero]
    · let y2 : CubePoint d N :=
        ⟨Function.update x.1 i (x.1 i - 1), update_sub_one_mem_cube x i hdn⟩
      have hS :
          Finset.univ.filter (fun y : CubePoint d N ↦
            (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j) =
          {y2} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Subtype.ext_iff, funext_iff]
        constructor
        · rintro ⟨hi | hi, hj⟩
          · exfalso; obtain ⟨hy1, hy2⟩ := (mem_cube_iff d N y.1).mp y.2 i; omega
          · intro j; by_cases hji : j = i
            · subst hji; simp [y2]; omega
            · simp [y2, hji, (hj j hji).symm]
        · intro hy; refine ⟨Or.inr ?_, fun j hji ↦ ?_⟩
          · have := hy i; simp [y2] at this; omega
          · have := hy j; simp [y2, hji] at this; exact this.symm
      rw [hS, Finset.sum_singleton, dite_eq_right hup, dite_eq_left hdn, zero_add]
    · have hS :
          Finset.univ.filter (fun y : CubePoint d N ↦
            (x.1 i + 1 = y.1 i ∨ y.1 i + 1 = x.1 i) ∧ ∀ j : Fin d, j ≠ i → x.1 j = y.1 j) =
          ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hi | hi, _⟩ <;> obtain ⟨hy1, hy2⟩ := (mem_cube_iff d N y.1).mp y.2 i <;> omega
      rw [hS, Finset.sum_empty, dite_eq_right hup, dite_eq_right hdn, add_zero]
  have hreidx :
      (∑ x : CubePoint d N, ∑ i : Fin d,
        ((if hup : x.1 i < (N : ℤ) then
            ψ x ⟨Function.update x.1 i (x.1 i + 1), update_add_one_mem_cube x i hup⟩
          else 0) +
         (if hdn : -(N : ℤ) < x.1 i then
            ψ x ⟨Function.update x.1 i (x.1 i - 1), update_sub_one_mem_cube x i hdn⟩
          else 0))) =
      2 * ∑ i : Fin d, ∑ p : Fin d → Fin (2 * N + 1),
        if h : (p i).1 < 2 * N then
          ψ ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩))
            ((cubeEquivFinPi d N).symm p)
        else 0 := by
    rw [Finset.sum_comm]
    have hval_eq : ∀ (x : CubePoint d N) (j : Fin d),
        (cubeEquivFinPi d N x j).1 = (x.1 j + (N : ℤ)).toNat := fun _ _ ↦ rfl
    have hswap_i : ∀ i : Fin d,
        (∑ x : CubePoint d N,
          if hdn : -(N : ℤ) < x.1 i then
            ψ x ⟨Function.update x.1 i (x.1 i - 1), update_sub_one_mem_cube x i hdn⟩
          else 0) =
        ∑ p : Fin d → Fin (2 * N + 1),
          if h : (p i).1 < 2 * N then
            ψ ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩))
              ((cubeEquivFinPi d N).symm p)
          else 0 := by
      intro i
      refine Finset.sum_bij (fun x _ ↦
        if h : -(N : ℤ) < x.1 i then
          Function.update (cubeEquivFinPi d N x) i ⟨(x.1 i + (N : ℤ) - 1).toNat, by
            obtain ⟨h1, h2⟩ := (mem_cube_iff d N x.1).mp x.2 i; omega⟩
        else Function.update (cubeEquivFinPi d N x) i ⟨2 * N, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro x₁ _ x₂ _ heq
        by_cases h1 : -(N : ℤ) < x₁.1 i <;> by_cases h2 : -(N : ℤ) < x₂.1 i
        · rw [dite_eq_left h1, dite_eq_left h2] at heq
          ext j
          by_cases hji : j = i
          · subst hji
            have hv := congrArg Fin.val (congrFun heq j)
            simp only [Function.update_self] at hv
            obtain ⟨hb1a, hb1b⟩ := (mem_cube_iff d N x₁.1).mp x₁.2 j
            obtain ⟨hb2a, hb2b⟩ := (mem_cube_iff d N x₂.1).mp x₂.2 j
            omega
          · have hv := congrArg Fin.val (congrFun heq j)
            simp only [Function.update_of_ne hji, hval_eq] at hv
            obtain ⟨hb1a, hb1b⟩ := (mem_cube_iff d N x₁.1).mp x₁.2 j
            obtain ⟨hb2a, hb2b⟩ := (mem_cube_iff d N x₂.1).mp x₂.2 j
            omega
        · exfalso
          rw [dite_eq_left h1, dite_eq_right h2] at heq
          have hv := congrArg Fin.val (congrFun heq i)
          simp only [Function.update_self] at hv
          obtain ⟨hb1a, hb1b⟩ := (mem_cube_iff d N x₁.1).mp x₁.2 i
          omega
        · exfalso
          rw [dite_eq_right h1, dite_eq_left h2] at heq
          have hv := congrArg Fin.val (congrFun heq i)
          simp only [Function.update_self] at hv
          obtain ⟨hb2a, hb2b⟩ := (mem_cube_iff d N x₂.1).mp x₂.2 i
          omega
        · rw [dite_eq_right h1, dite_eq_right h2] at heq
          ext j
          by_cases hji : j = i
          · subst hji
            obtain ⟨hb1a, hb1b⟩ := (mem_cube_iff d N x₁.1).mp x₁.2 j
            obtain ⟨hb2a, hb2b⟩ := (mem_cube_iff d N x₂.1).mp x₂.2 j
            omega
          · have hv := congrArg Fin.val (congrFun heq j)
            simp only [Function.update_of_ne hji, hval_eq] at hv
            obtain ⟨hb1a, hb1b⟩ := (mem_cube_iff d N x₁.1).mp x₁.2 j
            obtain ⟨hb2a, hb2b⟩ := (mem_cube_iff d N x₂.1).mp x₂.2 j
            omega
      · intro p _
        by_cases hp : (p i).1 < 2 * N
        · let x : CubePoint d N :=
            (cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩)
          have hplt := (p i).isLt
          have hx : -(N : ℤ) < x.1 i := by
            simp only [x, cubeEquivFinPi_symm_apply, Function.update_self,
              cube1DEquivFin_symm_apply_val]
            omega
          refine ⟨x, Finset.mem_univ _, ?_⟩
          rw [dite_eq_left hx]
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [x, Function.update_self, cubeEquivFinPi_symm_apply,
              cube1DEquivFin_symm_apply_val]
            omega
          · have hplt_j := (p j).isLt
            simp only [x, Function.update_of_ne hji, hval_eq, cubeEquivFinPi_symm_apply,
              cube1DEquivFin_symm_apply_val]
            omega
        · let x : CubePoint d N :=
            (cubeEquivFinPi d N).symm (Function.update p i ⟨0, by omega⟩)
          have hplt := (p i).isLt
          have hpi_eq : (p i).1 = 2 * N := by omega
          have hx : ¬ (-(N : ℤ) < x.1 i) := by
            simp only [x, cubeEquivFinPi_symm_apply, Function.update_self,
              cube1DEquivFin_symm_apply_val]
            omega
          refine ⟨x, Finset.mem_univ _, ?_⟩
          rw [dite_eq_right hx]
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, hpi_eq]
          · have hplt_j := (p j).isLt
            simp only [x, Function.update_of_ne hji, hval_eq, cubeEquivFinPi_symm_apply,
              cube1DEquivFin_symm_apply_val]
            omega
      · intro x _
        by_cases hx : -(N : ℤ) < x.1 i
        · obtain ⟨hb1, hb2⟩ := (mem_cube_iff d N x.1).mp x.2 i
          have hp :
              (Function.update (cubeEquivFinPi d N x) i ⟨(x.1 i + (N : ℤ) - 1).toNat, by
                omega⟩ i).1 < 2 * N := by
            simp only [Function.update_self]
            omega
          rw [dite_eq_left hx, dite_eq_left hx, dite_eq_left hp]
          have h1 :
              (cubeEquivFinPi d N).symm
                (Function.update
                  (Function.update (cubeEquivFinPi d N x) i ⟨(x.1 i + (N : ℤ) - 1).toNat, by
                    omega⟩) i
                  ⟨(Function.update (cubeEquivFinPi d N x) i ⟨(x.1 i + (N : ℤ) - 1).toNat, by
                    omega⟩ i).1 + 1, by omega⟩) =
              x := by
            ext j
            by_cases hji : j = i
            · subst hji
              simp only [Function.update_self, cubeEquivFinPi_symm_apply,
                cube1DEquivFin_symm_apply_val]
              omega
            · simp only [Function.update_of_ne hji, cubeEquivFinPi_symm_apply,
                cubeEquivFinPi_apply, cube1DEquivFin_symm_apply_val,
                cube1DEquivFin_apply_val, CubePoint.coord_val]
              obtain ⟨hbj1, hbj2⟩ := (mem_cube_iff d N x.1).mp x.2 j
              omega
          have h2' :
              (cubeEquivFinPi d N).symm
                (Function.update (cubeEquivFinPi d N x) i ⟨(x.1 i + (N : ℤ) - 1).toNat, by
                  omega⟩) =
              ⟨Function.update x.1 i (x.1 i - 1), update_sub_one_mem_cube x i hx⟩ := by
            ext j
            by_cases hji : j = i
            · subst hji
              simp only [Function.update_self, cubeEquivFinPi_symm_apply,
                cube1DEquivFin_symm_apply_val]
              omega
            · simp only [Function.update_of_ne hji, cubeEquivFinPi_symm_apply,
                cubeEquivFinPi_apply, cube1DEquivFin_symm_apply_val,
                cube1DEquivFin_apply_val, CubePoint.coord_val]
              obtain ⟨hbj1, hbj2⟩ := (mem_cube_iff d N x.1).mp x.2 j
              omega
          rw [h1, h2']
        · have hp :
              ¬ (Function.update (cubeEquivFinPi d N x) i ⟨2 * N, by omega⟩ i).1 < 2 * N := by
            simp only [Function.update_self]
            omega
          rw [dite_eq_right hx, dite_eq_right hx, dite_eq_right hp]
    have hup_i : ∀ i : Fin d,
        (∑ x : CubePoint d N,
          if hup : x.1 i < (N : ℤ) then
            ψ x ⟨Function.update x.1 i (x.1 i + 1), update_add_one_mem_cube x i hup⟩
          else 0) =
        ∑ p : Fin d → Fin (2 * N + 1),
          if h : (p i).1 < 2 * N then
            ψ ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩))
              ((cubeEquivFinPi d N).symm p)
          else 0 := by
      intro i
      rw [← (cubeEquivFinPi d N).symm.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hplt := (p i).isLt
      have hcond : ((cubeEquivFinPi d N).symm p).1 i < (N : ℤ) ↔ (p i).1 < 2 * N := by
        simp only [cubeEquivFinPi_symm_apply, cube1DEquivFin_symm_apply_val]
        omega
      by_cases hp : (p i).1 < 2 * N
      · rw [dite_eq_left (hcond.mpr hp), dite_eq_left hp, hsym]
        congr 1
        ext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      · rw [dite_eq_right (mt hcond.mp hp), dite_eq_right hp]
    simp_rw [Finset.sum_add_distrib]
    rw [two_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hup_i i)
      (Finset.sum_congr rfl fun i _ ↦ hswap_i i)
  linarith

end FieldAndLaplacian

end Papers.arxiv_2112_13007
